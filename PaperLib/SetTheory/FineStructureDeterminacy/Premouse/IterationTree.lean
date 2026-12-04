module

public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.Basic

/-!
# Iteration Trees and Iteration Strategies

Foundations (under standard Lean axioms) for normal $k$-maximal iteration trees on canonical
$\lambda$-indexed premice, restriction stability, iteration strategies,
$(\omega, \Theta)$-iterability, mice, and the reflexive base case of comparison:
1. **Iteration trees (`PaperLib.ZFSet.IterationTree`)**: bundled ordinal-length iteration trees
   with trivial length-$1$ trees (`PaperLib.ZFSet.IterationTree.trivial`), degenerate length-$0$
   trees (`PaperLib.ZFSet.IterationTree.zero`), initial-segment restrictions
   (`PaperLib.ZFSet.IterationTree.restrict`), model-drop absence
   (`PaperLib.ZFSet.IterationTree.HasNoModelDropBetween`), powerset measurement
   (`PaperLib.ZFSet.IterationTree.MeasuresPowersetFrom`), successor-step laws
   (`PaperLib.ZFSet.IterationTree.IsNormalMaximalStepPred`,
   `PaperLib.ZFSet.IterationTree.IsNormalMaximalStep`), limit-stage direct limits
   (`PaperLib.ZFSet.IterationTree.IsLimitStageTail`, `PaperLib.ZFSet.IterationTree.IsLimitStage`),
   normal $k$-maximal trees (`PaperLib.ZFSet.IterationTree.IsNormalMaximal`) with restriction
   stability and length-$1$ trivialization, non-dropping branches
   (`PaperLib.ZFSet.IterationTree.HasNoDropAlong`), and strategy-conforming play
   (`PaperLib.ZFSet.IterationTree.IsPlayedAccordingTo`).
2. **Iteration strategies and mice (`PaperLib.ZFSet.Premouse`)**: winning iteration strategies
   (`PaperLib.ZFSet.Premouse.IsWinningIterationStrategy`), $(\omega, \Theta)$-iterability
   (`PaperLib.ZFSet.Premouse.IsIterable`), mice (`PaperLib.ZFSet.Premouse.IsMouse`),
   antitonicity in iteration length, passive $J_1$ base cases, terminal non-dropping branches
   (`PaperLib.ZFSet.Premouse.HasTerminalNonDroppingBranch`), and the reflexive comparison theorem
   (`PaperLib.ZFSet.Premouse.exists_comparison_trees_self`) proved under standard Lean axioms.

## Main declarations

* `PaperLib.ZFSet.IterationTree`, `PaperLib.ZFSet.IterationStrategy`,
  `PaperLib.ZFSet.IterationTree.trivial`, `PaperLib.ZFSet.IterationTree.trivial_length`,
  `PaperLib.ZFSet.IterationTree.trivial_treeOrder`,
  `PaperLib.ZFSet.IterationTree.trivial_model_zero`,
  `PaperLib.ZFSet.IterationTree.trivial_model_of_ne_zero`,
  `PaperLib.ZFSet.IterationTree.trivial_model`,
  `PaperLib.ZFSet.IterationTree.trivial_baseModel`,
  `PaperLib.ZFSet.IterationTree.trivial_extenderLength`,
  `PaperLib.ZFSet.IterationTree.trivial_degree_zero`,
  `PaperLib.ZFSet.IterationTree.trivial_degree_of_ne_zero`,
  `PaperLib.ZFSet.IterationTree.trivial_degree`,
  `PaperLib.ZFSet.IterationTree.trivial_branchEmbedding_zero_zero`,
  `PaperLib.ZFSet.IterationTree.trivial_branchEmbedding_of_ne`,
  `PaperLib.ZFSet.IterationTree.trivial_branchEmbedding`,
  `PaperLib.ZFSet.IterationTree.zero`, `PaperLib.ZFSet.IterationTree.zero_length`,
  `PaperLib.ZFSet.IterationTree.zero_treeOrder`, `PaperLib.ZFSet.IterationTree.zero_model`,
  `PaperLib.ZFSet.IterationTree.zero_baseModel`,
  `PaperLib.ZFSet.IterationTree.zero_extenderLength`,
  `PaperLib.ZFSet.IterationTree.zero_degree`,
  `PaperLib.ZFSet.IterationTree.zero_branchEmbedding`,
  `PaperLib.ZFSet.IterationTree.instNontrivial`,
  `PaperLib.ZFSet.IterationTree.restrict`, `PaperLib.ZFSet.IterationTree.restrict_length`,
  `PaperLib.ZFSet.IterationTree.restrict_treeOrder`,
  `PaperLib.ZFSet.IterationTree.mem_restrict_treeOrder_iff`,
  `PaperLib.ZFSet.IterationTree.restrict_model_of_lt`,
  `PaperLib.ZFSet.IterationTree.restrict_model_of_le`,
  `PaperLib.ZFSet.IterationTree.restrict_model`,
  `PaperLib.ZFSet.IterationTree.restrict_baseModel_of_lt`,
  `PaperLib.ZFSet.IterationTree.restrict_baseModel_of_le`,
  `PaperLib.ZFSet.IterationTree.restrict_baseModel`,
  `PaperLib.ZFSet.IterationTree.restrict_extenderLength_of_lt`,
  `PaperLib.ZFSet.IterationTree.restrict_extenderLength_of_le`,
  `PaperLib.ZFSet.IterationTree.restrict_extenderLength`,
  `PaperLib.ZFSet.IterationTree.restrict_degree_of_lt`,
  `PaperLib.ZFSet.IterationTree.restrict_degree_of_le`,
  `PaperLib.ZFSet.IterationTree.restrict_degree`,
  `PaperLib.ZFSet.IterationTree.restrict_branchEmbedding_self`,
  `PaperLib.ZFSet.IterationTree.restrict_branchEmbedding_of_mem`,
  `PaperLib.ZFSet.IterationTree.restrict_branchEmbedding_of_not`,
  `PaperLib.ZFSet.IterationTree.restrict_branchEmbedding`,
  `PaperLib.ZFSet.IterationTree.restrict_restrict`.
* `PaperLib.ZFSet.IterationTree.HasNoModelDropBetween`,
  `PaperLib.ZFSet.IterationTree.hasNoModelDropBetween_iff`,
  `PaperLib.ZFSet.IterationTree.MeasuresPowersetFrom`,
  `PaperLib.ZFSet.IterationTree.measuresPowersetFrom_iff`,
  `PaperLib.ZFSet.IterationTree.IsNormalMaximalStepPred`,
  `PaperLib.ZFSet.IterationTree.IsNormalMaximalStep`,
  `PaperLib.ZFSet.IterationTree.IsLimitStageTail`,
  `PaperLib.ZFSet.IterationTree.IsLimitStage`,
  `PaperLib.ZFSet.IterationTree.IsNormalMaximal`,
  `PaperLib.ZFSet.IterationTree.not_isNormalMaximal_zero`,
  `PaperLib.ZFSet.IterationTree.IsNormalMaximal.restrict_eq_self`,
  `PaperLib.ZFSet.IterationTree.IsNormalMaximal.eq_trivial_of_length_eq_one`,
  `PaperLib.ZFSet.IterationTree.IsNormalMaximal.restrict`,
  `PaperLib.ZFSet.IterationTree.isNormalMaximal_trivial`,
  `PaperLib.ZFSet.IterationTree.HasNoDropAlong`,
  `PaperLib.ZFSet.IterationTree.hasNoDropAlong_iff`,
  `PaperLib.ZFSet.IterationTree.IsPlayedAccordingTo`,
  `PaperLib.ZFSet.IterationTree.isPlayedAccordingTo_iff`,
  `PaperLib.ZFSet.IterationTree.isPlayedAccordingTo_trivial`,
  `PaperLib.ZFSet.IterationTree.IsPlayedAccordingTo.restrict`.
* `PaperLib.ZFSet.Premouse.IsWinningIterationStrategy`,
  `PaperLib.ZFSet.Premouse.isWinningIterationStrategy_iff`,
  `PaperLib.ZFSet.Premouse.IsWinningIterationStrategy.mono`,
  `PaperLib.ZFSet.Premouse.IsIterable`, `PaperLib.ZFSet.Premouse.isIterable_def`,
  `PaperLib.ZFSet.Premouse.isIterable_iff`, `PaperLib.ZFSet.Premouse.IsIterable.mono`,
  `PaperLib.ZFSet.Premouse.IsMouse`, `PaperLib.ZFSet.Premouse.isMouse_def`,
  `PaperLib.ZFSet.Premouse.isMouse_iff`,
  `PaperLib.ZFSet.Premouse.isWinningIterationStrategy_passive_one`,
  `PaperLib.ZFSet.Premouse.isIterable_passive_one`,
  `PaperLib.ZFSet.Premouse.isMouse_passive_one`,
  `PaperLib.ZFSet.Premouse.HasTerminalNonDroppingBranch`,
  `PaperLib.ZFSet.Premouse.hasTerminalNonDroppingBranch_iff`,
  `PaperLib.ZFSet.Premouse.hasTerminalNonDroppingBranch_trivial`,
  `PaperLib.ZFSet.Premouse.not_hasTerminalNonDroppingBranch_zero`,
  `PaperLib.ZFSet.Premouse.exists_comparison_trees_self`.

## References

* D. A. Martin and J. R. Steel, *Iteration trees*, J. Amer. Math. Soc. (1994),
  DOI `10.1090/s0894-0347-1994-1224594-7`.
* W. J. Mitchell and J. R. Steel, *Fine Structure and Iteration Trees*, Lecture Notes in Logic,
  Springer-Verlag, Berlin, 1994, DOI `10.1007/978-3-662-21903-4`.
* J. R. Steel, *The Core Model Iterability Problem*, Lecture Notes in Logic,
  Springer-Verlag, Berlin, 1996, DOI `10.1007/978-3-662-22485-4`.
* M. Zeman, *Inner Models and Large Cardinals*, De Gruyter, Berlin, 2002,
  DOI `10.1515/9783110857818`.
-/

public section

universe u

open scoped Cardinal Ordinal
open Cardinal Order Ordinal

namespace PaperLib.ZFSet

open _root_.ZFSet (Premouse)

/-- **Mitchell–Steel Iteration Tree** $\mathcal{T}$ of ordinal length `length`, carrying the tree
order, iterated models, base initial segments, extender lengths, fine-structural degrees, and
branch embeddings. -/
@[ext]
structure IterationTree : Type (u + 1) where
  /-- Ordinal length $\theta$ of the iteration tree. -/
  length : Ordinal.{u}
  /-- Strict tree order $<_T$ on $[0, \theta)$. -/
  treeOrder : Set (Ordinal.{u} × Ordinal.{u})
  /-- Iterated models $\xi \mapsto \mathcal{M}_\xi$. -/
  model : Ordinal.{u} → Premouse.{u}
  /-- Base initial segments $\xi \mapsto \mathcal{M}^*_\xi$. -/
  baseModel : Ordinal.{u} → Premouse.{u}
  /-- Extender length index $\xi \mapsto \mathrm{lh}(E_\xi)$. -/
  extenderLength : Ordinal.{u} → Ordinal.{u}
  /-- Fine-structural degree $d(\xi)$ at stage $\xi$. -/
  degree : Ordinal.{u} → ℕ
  /-- Branch embeddings $i^{\mathcal{T}}_{\zeta, \xi}$. -/
  branchEmbedding : Ordinal.{u} → Ordinal.{u} → _root_.ZFSet.{u} → _root_.ZFSet.{u}

/-- Player II strategy $\Sigma$ in the iteration game $\mathcal{G}_\omega(\mathcal{M}_0, \Theta)$,
selecting a cofinal branch for each limit-length iteration tree. -/
abbrev IterationStrategy : Type (u + 1) := IterationTree.{u} → Set Ordinal.{u}

namespace IterationTree

/-- Trivial length-$1$ iteration tree rooted at `M₀` at degree `k`. -/
noncomputable def trivial (k : ℕ) (M₀ : Premouse.{u}) : IterationTree.{u} where
  length := 1
  treeOrder := ∅
  model := fun ξ ↦ by classical exact if ξ = 0 then M₀ else Premouse.passive 0
  baseModel := fun _ ↦ Premouse.passive 0
  extenderLength := fun _ ↦ 0
  degree := fun ξ ↦ by classical exact if ξ = 0 then k else 0
  branchEmbedding := fun ζ ξ ↦ by classical exact if ζ = 0 ∧ ξ = 0 then id else fun _ ↦ ∅

/-- Length of the trivial tree `trivial k M₀` is `1`. -/
@[simp] theorem trivial_length (k : ℕ) (M₀ : Premouse.{u}) :
    (trivial k M₀).length = 1 := by rfl

/-- Tree order of the trivial tree `trivial k M₀` is empty. -/
@[simp] theorem trivial_treeOrder (k : ℕ) (M₀ : Premouse.{u}) :
    (trivial k M₀).treeOrder = ∅ := by rfl

/-- Root model of the trivial tree `trivial k M₀` at stage `0`. -/
@[simp] theorem trivial_model_zero (k : ℕ) (M₀ : Premouse.{u}) :
    (trivial k M₀).model 0 = M₀ := by
  dsimp only [trivial]
  exact ite_eq_left rfl

/-- Model of the trivial tree `trivial k M₀` at any stage `ξ ≠ 0` is passive $J_0$. -/
@[simp] theorem trivial_model_of_ne_zero (k : ℕ) (M₀ : Premouse.{u}) {ξ : Ordinal.{u}}
    (h : ξ ≠ 0) : (trivial k M₀).model ξ = Premouse.passive 0 := by
  dsimp only [trivial]
  exact ite_eq_right h

/-- Piecewise model evaluation for `trivial k M₀`. -/
theorem trivial_model (k : ℕ) (M₀ : Premouse.{u}) (ξ : Ordinal.{u}) [Decidable (ξ = 0)] :
    (trivial k M₀).model ξ = if ξ = 0 then M₀ else Premouse.passive 0 := by
  by_cases h : ξ = 0
  · rw [ite_eq_left h, h, trivial_model_zero]
  · rw [ite_eq_right h, trivial_model_of_ne_zero k M₀ h]

/-- Base model of the trivial tree `trivial k M₀` is constantly passive $J_0$. -/
@[simp] theorem trivial_baseModel (k : ℕ) (M₀ : Premouse.{u}) (ξ : Ordinal.{u}) :
    (trivial k M₀).baseModel ξ = Premouse.passive 0 := by rfl

/-- Extender length of the trivial tree `trivial k M₀` is constantly `0`. -/
@[simp] theorem trivial_extenderLength (k : ℕ) (M₀ : Premouse.{u}) (ξ : Ordinal.{u}) :
    (trivial k M₀).extenderLength ξ = 0 := by rfl

/-- Root degree of the trivial tree `trivial k M₀` at stage `0`. -/
@[simp] theorem trivial_degree_zero (k : ℕ) (M₀ : Premouse.{u}) :
    (trivial k M₀).degree 0 = k := by
  dsimp only [trivial]
  exact ite_eq_left rfl

/-- Degree of the trivial tree `trivial k M₀` at any stage `ξ ≠ 0` is `0`. -/
@[simp] theorem trivial_degree_of_ne_zero (k : ℕ) (M₀ : Premouse.{u}) {ξ : Ordinal.{u}}
    (h : ξ ≠ 0) : (trivial k M₀).degree ξ = 0 := by
  dsimp only [trivial]
  exact ite_eq_right h

/-- Piecewise degree evaluation for `trivial k M₀`. -/
theorem trivial_degree (k : ℕ) (M₀ : Premouse.{u}) (ξ : Ordinal.{u}) [Decidable (ξ = 0)] :
    (trivial k M₀).degree ξ = if ξ = 0 then k else 0 := by
  by_cases h : ξ = 0
  · rw [ite_eq_left h, h, trivial_degree_zero]
  · rw [ite_eq_right h, trivial_degree_of_ne_zero k M₀ h]

/-- Branch embedding of `trivial k M₀` at `(0, 0)` is the identity. -/
@[simp] theorem trivial_branchEmbedding_zero_zero (k : ℕ) (M₀ : Premouse.{u}) :
    (trivial k M₀).branchEmbedding 0 0 = id := by
  dsimp only [trivial]
  exact ite_eq_left ⟨rfl, rfl⟩

/-- Branch embedding of `trivial k M₀` off `(0, 0)` is the constant empty-set map. -/
@[simp] theorem trivial_branchEmbedding_of_ne (k : ℕ) (M₀ : Premouse.{u}) {ζ ξ : Ordinal.{u}}
    (h : ¬ (ζ = 0 ∧ ξ = 0)) : (trivial k M₀).branchEmbedding ζ ξ = fun _ ↦ ∅ := by
  dsimp only [trivial]
  exact ite_eq_right h

/-- Piecewise branch-embedding evaluation for `trivial k M₀`. -/
theorem trivial_branchEmbedding (k : ℕ) (M₀ : Premouse.{u}) (ζ ξ : Ordinal.{u})
    [Decidable (ζ = 0 ∧ ξ = 0)] :
    (trivial k M₀).branchEmbedding ζ ξ = if ζ = 0 ∧ ξ = 0 then id else fun _ ↦ ∅ := by
  by_cases h : ζ = 0 ∧ ξ = 0
  · rw [ite_eq_left h]
    rcases h with ⟨rfl, rfl⟩
    exact trivial_branchEmbedding_zero_zero k M₀
  · rw [ite_eq_right h, trivial_branchEmbedding_of_ne k M₀ h]

/-- Degenerate length-$0$ iteration tree. -/
@[expose] def zero : IterationTree.{u} where
  length := 0
  treeOrder := ∅
  model := fun _ ↦ Premouse.passive 0
  baseModel := fun _ ↦ Premouse.passive 0
  extenderLength := fun _ ↦ 0
  degree := fun _ ↦ 0
  branchEmbedding := fun _ _ _ ↦ ∅

/-- Length of the degenerate tree `zero` is `0`. -/
@[simp] theorem zero_length : zero.{u}.length = 0 := rfl

/-- Tree order of the degenerate tree `zero` is empty. -/
@[simp] theorem zero_treeOrder : zero.{u}.treeOrder = ∅ := rfl

/-- Model of the degenerate tree `zero` is constantly passive $J_0$. -/
@[simp] theorem zero_model (ξ : Ordinal.{u}) : zero.{u}.model ξ = Premouse.passive 0 := rfl

/-- Base model of the degenerate tree `zero` is constantly passive $J_0$. -/
@[simp] theorem zero_baseModel (ξ : Ordinal.{u}) :
    zero.{u}.baseModel ξ = Premouse.passive 0 := rfl

/-- Extender length of the degenerate tree `zero` is constantly `0`. -/
@[simp] theorem zero_extenderLength (ξ : Ordinal.{u}) : zero.{u}.extenderLength ξ = 0 := rfl

/-- Degree of the degenerate tree `zero` is constantly `0`. -/
@[simp] theorem zero_degree (ξ : Ordinal.{u}) : zero.{u}.degree ξ = 0 := rfl

/-- Branch embedding of the degenerate tree `zero` is constantly the empty-set map. -/
@[simp] theorem zero_branchEmbedding (ζ ξ : Ordinal.{u}) :
    zero.{u}.branchEmbedding ζ ξ = fun _ ↦ ∅ := rfl

/-- Non-vacuity: `IterationTree` is nontrivial, witnessed by length $0$ and length $1$. -/
instance instNontrivial : Nontrivial IterationTree.{u} :=
  ⟨⟨zero, trivial 0 (Premouse.passive 0), fun h ↦ zero_ne_one (congrArg IterationTree.length h)⟩⟩

/-- Restriction $\mathcal{T} \upharpoonright \eta$ of an iteration tree to length $\eta$. -/
noncomputable def restrict (T : IterationTree.{u}) (η : Ordinal.{u}) : IterationTree.{u} where
  length := η
  treeOrder := {p ∈ T.treeOrder | p.2 < η}
  model := fun ξ ↦ by classical exact if ξ < η then T.model ξ else Premouse.passive 0
  baseModel := fun ξ ↦ by classical exact if ξ + 1 < η then T.baseModel ξ else Premouse.passive 0
  extenderLength := fun ξ ↦ by classical exact if ξ + 1 < η then T.extenderLength ξ else 0
  degree := fun ξ ↦ by classical exact if ξ < η then T.degree ξ else 0
  branchEmbedding := fun ζ ξ ↦ by
    classical exact if (ζ = ξ ∧ ξ < η) ∨ ((ζ, ξ) ∈ T.treeOrder ∧ ξ < η)
      then T.branchEmbedding ζ ξ else fun _ ↦ ∅

/-- Length of `T.restrict η` is `η`. -/
@[simp] theorem restrict_length (T : IterationTree.{u}) (η : Ordinal.{u}) :
    (T.restrict η).length = η := by rfl

/-- Tree order of `T.restrict η` keeps pairs of `T.treeOrder` with second coordinate `< η`. -/
@[simp] theorem restrict_treeOrder (T : IterationTree.{u}) (η : Ordinal.{u}) :
    (T.restrict η).treeOrder = {p ∈ T.treeOrder | p.2 < η} := by rfl

/-- Membership characterization for `(T.restrict η).treeOrder`. -/
theorem mem_restrict_treeOrder_iff {T : IterationTree.{u}} {η : Ordinal.{u}}
    {p : Ordinal.{u} × Ordinal.{u}} :
    p ∈ (T.restrict η).treeOrder ↔ p ∈ T.treeOrder ∧ p.2 < η := by rfl

/-- Restricted model agrees with `T.model` below `η`. -/
@[simp] theorem restrict_model_of_lt (T : IterationTree.{u}) {η ξ : Ordinal.{u}} (h : ξ < η) :
    (T.restrict η).model ξ = T.model ξ := by
  classical
  have h1 : (T.restrict η).model ξ = if ξ < η then T.model ξ else Premouse.passive 0 := rfl
  exact h1.trans (ite_eq_left h)

/-- Restricted model defaults to passive $J_0$ at or above `η`. -/
@[simp] theorem restrict_model_of_le (T : IterationTree.{u}) {η ξ : Ordinal.{u}} (h : η ≤ ξ) :
    (T.restrict η).model ξ = Premouse.passive 0 := by
  classical
  have h1 : (T.restrict η).model ξ = if ξ < η then T.model ξ else Premouse.passive 0 := rfl
  exact h1.trans (ite_eq_right (not_lt_of_ge h))

/-- Piecewise model evaluation for `T.restrict η`. -/
theorem restrict_model (T : IterationTree.{u}) (η ξ : Ordinal.{u}) [Decidable (ξ < η)] :
    (T.restrict η).model ξ = if ξ < η then T.model ξ else Premouse.passive 0 := by
  by_cases h : ξ < η
  · rw [ite_eq_left h, restrict_model_of_lt T h]
  · rw [ite_eq_right h, restrict_model_of_le T (le_of_not_gt h)]

/-- Restricted base model agrees with `T.baseModel` whenever `ξ + 1 < η`. -/
@[simp] theorem restrict_baseModel_of_lt (T : IterationTree.{u}) {η ξ : Ordinal.{u}}
    (h : ξ + 1 < η) : (T.restrict η).baseModel ξ = T.baseModel ξ := by
  classical
  have h1 : (T.restrict η).baseModel ξ =
      if ξ + 1 < η then T.baseModel ξ else Premouse.passive 0 := rfl
  exact h1.trans (ite_eq_left h)

/-- Restricted base model defaults to passive $J_0$ whenever `η ≤ ξ + 1`. -/
@[simp] theorem restrict_baseModel_of_le (T : IterationTree.{u}) {η ξ : Ordinal.{u}}
    (h : η ≤ ξ + 1) : (T.restrict η).baseModel ξ = Premouse.passive 0 := by
  classical
  have h1 : (T.restrict η).baseModel ξ =
      if ξ + 1 < η then T.baseModel ξ else Premouse.passive 0 := rfl
  exact h1.trans (ite_eq_right (not_lt_of_ge h))

/-- Piecewise base-model evaluation for `T.restrict η`. -/
theorem restrict_baseModel (T : IterationTree.{u}) (η ξ : Ordinal.{u}) [Decidable (ξ + 1 < η)] :
    (T.restrict η).baseModel ξ = if ξ + 1 < η then T.baseModel ξ else Premouse.passive 0 := by
  by_cases h : ξ + 1 < η
  · rw [ite_eq_left h, restrict_baseModel_of_lt T h]
  · rw [ite_eq_right h, restrict_baseModel_of_le T (le_of_not_gt h)]

/-- Restricted extender length agrees with `T.extenderLength` whenever `ξ + 1 < η`. -/
@[simp] theorem restrict_extenderLength_of_lt (T : IterationTree.{u}) {η ξ : Ordinal.{u}}
    (h : ξ + 1 < η) : (T.restrict η).extenderLength ξ = T.extenderLength ξ := by
  classical
  have h1 : (T.restrict η).extenderLength ξ =
      if ξ + 1 < η then T.extenderLength ξ else 0 := rfl
  exact h1.trans (ite_eq_left h)

/-- Restricted extender length defaults to `0` whenever `η ≤ ξ + 1`. -/
@[simp] theorem restrict_extenderLength_of_le (T : IterationTree.{u}) {η ξ : Ordinal.{u}}
    (h : η ≤ ξ + 1) : (T.restrict η).extenderLength ξ = 0 := by
  classical
  have h1 : (T.restrict η).extenderLength ξ =
      if ξ + 1 < η then T.extenderLength ξ else 0 := rfl
  exact h1.trans (ite_eq_right (not_lt_of_ge h))

/-- Piecewise extender-length evaluation for `T.restrict η`. -/
theorem restrict_extenderLength (T : IterationTree.{u}) (η ξ : Ordinal.{u})
    [Decidable (ξ + 1 < η)] :
    (T.restrict η).extenderLength ξ = if ξ + 1 < η then T.extenderLength ξ else 0 := by
  by_cases h : ξ + 1 < η
  · rw [ite_eq_left h, restrict_extenderLength_of_lt T h]
  · rw [ite_eq_right h, restrict_extenderLength_of_le T (le_of_not_gt h)]

/-- Restricted degree agrees with `T.degree` below `η`. -/
@[simp] theorem restrict_degree_of_lt (T : IterationTree.{u}) {η ξ : Ordinal.{u}} (h : ξ < η) :
    (T.restrict η).degree ξ = T.degree ξ := by
  classical
  have h1 : (T.restrict η).degree ξ = if ξ < η then T.degree ξ else 0 := rfl
  exact h1.trans (ite_eq_left h)

/-- Restricted degree defaults to `0` at or above `η`. -/
@[simp] theorem restrict_degree_of_le (T : IterationTree.{u}) {η ξ : Ordinal.{u}} (h : η ≤ ξ) :
    (T.restrict η).degree ξ = 0 := by
  classical
  have h1 : (T.restrict η).degree ξ = if ξ < η then T.degree ξ else 0 := rfl
  exact h1.trans (ite_eq_right (not_lt_of_ge h))

/-- Piecewise degree evaluation for `T.restrict η`. -/
theorem restrict_degree (T : IterationTree.{u}) (η ξ : Ordinal.{u}) [Decidable (ξ < η)] :
    (T.restrict η).degree ξ = if ξ < η then T.degree ξ else 0 := by
  by_cases h : ξ < η
  · rw [ite_eq_left h, restrict_degree_of_lt T h]
  · rw [ite_eq_right h, restrict_degree_of_le T (le_of_not_gt h)]

/-- Diagonal branch embedding of `T.restrict η` agrees with `T.branchEmbedding` below `η`. -/
@[simp] theorem restrict_branchEmbedding_self (T : IterationTree.{u}) {η ξ : Ordinal.{u}}
    (h : ξ < η) : (T.restrict η).branchEmbedding ξ ξ = T.branchEmbedding ξ ξ := by
  dsimp only [restrict]
  exact ite_eq_left (.inl ⟨rfl, h⟩)

/-- Branch embedding of `T.restrict η` agrees with `T.branchEmbedding` on pairs in `T.treeOrder`
with target `< η`. -/
@[simp] theorem restrict_branchEmbedding_of_mem (T : IterationTree.{u}) {η ζ ξ : Ordinal.{u}}
    (hmem : (ζ, ξ) ∈ T.treeOrder) (h : ξ < η) :
    (T.restrict η).branchEmbedding ζ ξ = T.branchEmbedding ζ ξ := by
  dsimp only [restrict]
  exact ite_eq_left (.inr ⟨hmem, h⟩)

/-- Branch embedding of `T.restrict η` defaults to the constant empty-set map outside the
restricted diagonal and tree order. -/
@[simp] theorem restrict_branchEmbedding_of_not (T : IterationTree.{u}) {η ζ ξ : Ordinal.{u}}
    (h : ¬ ((ζ = ξ ∧ ξ < η) ∨ ((ζ, ξ) ∈ T.treeOrder ∧ ξ < η))) :
    (T.restrict η).branchEmbedding ζ ξ = fun _ ↦ ∅ := by
  classical
  have h1 : (T.restrict η).branchEmbedding ζ ξ =
      if (ζ = ξ ∧ ξ < η) ∨ ((ζ, ξ) ∈ T.treeOrder ∧ ξ < η)
        then T.branchEmbedding ζ ξ else fun _ ↦ ∅ := rfl
  exact h1.trans (ite_eq_right h)

/-- Piecewise branch-embedding evaluation for `T.restrict η`. -/
theorem restrict_branchEmbedding (T : IterationTree.{u}) (η ζ ξ : Ordinal.{u})
    [Decidable ((ζ = ξ ∧ ξ < η) ∨ ((ζ, ξ) ∈ T.treeOrder ∧ ξ < η))] :
    (T.restrict η).branchEmbedding ζ ξ =
      if (ζ = ξ ∧ ξ < η) ∨ ((ζ, ξ) ∈ T.treeOrder ∧ ξ < η)
        then T.branchEmbedding ζ ξ else fun _ ↦ ∅ := by
  by_cases h : (ζ = ξ ∧ ξ < η) ∨ ((ζ, ξ) ∈ T.treeOrder ∧ ξ < η)
  · rw [ite_eq_left h]
    rcases h with ⟨rfl, hξ⟩ | ⟨hmem, hξ⟩
    · exact restrict_branchEmbedding_self T hξ
    · exact restrict_branchEmbedding_of_mem T hmem hξ
  · rw [ite_eq_right h, restrict_branchEmbedding_of_not T h]

/-- Iterated restriction law: restricting to `η₁` and then `η₂ ≤ η₁` equals `T.restrict η₂`. -/
@[simp] theorem restrict_restrict (T : IterationTree.{u}) {η₁ η₂ : Ordinal.{u}} (h : η₂ ≤ η₁) :
    (T.restrict η₁).restrict η₂ = T.restrict η₂ := by
  refine IterationTree.ext rfl ?_ ?_ ?_ ?_ ?_ ?_
  · ext ⟨a, b⟩
    simp only [mem_restrict_treeOrder_iff]
    exact ⟨fun ⟨⟨hab, _⟩, hb2⟩ ↦ ⟨hab, hb2⟩, fun ⟨hab, hb2⟩ ↦ ⟨⟨hab, hb2.trans_le h⟩, hb2⟩⟩
  · funext ξ
    by_cases hξ : ξ < η₂
    · rw [restrict_model_of_lt _ hξ, restrict_model_of_lt _ (hξ.trans_le h),
        restrict_model_of_lt _ hξ]
    · rw [restrict_model_of_le _ (le_of_not_gt hξ), restrict_model_of_le _ (le_of_not_gt hξ)]
  · funext ξ
    by_cases hξ : ξ + 1 < η₂
    · rw [restrict_baseModel_of_lt _ hξ, restrict_baseModel_of_lt _ (hξ.trans_le h),
        restrict_baseModel_of_lt _ hξ]
    · rw [restrict_baseModel_of_le _ (le_of_not_gt hξ),
        restrict_baseModel_of_le _ (le_of_not_gt hξ)]
  · funext ξ
    by_cases hξ : ξ + 1 < η₂
    · rw [restrict_extenderLength_of_lt _ hξ, restrict_extenderLength_of_lt _ (hξ.trans_le h),
        restrict_extenderLength_of_lt _ hξ]
    · rw [restrict_extenderLength_of_le _ (le_of_not_gt hξ),
        restrict_extenderLength_of_le _ (le_of_not_gt hξ)]
  · funext ξ
    by_cases hξ : ξ < η₂
    · rw [restrict_degree_of_lt _ hξ, restrict_degree_of_lt _ (hξ.trans_le h),
        restrict_degree_of_lt _ hξ]
    · rw [restrict_degree_of_le _ (le_of_not_gt hξ), restrict_degree_of_le _ (le_of_not_gt hξ)]
  · funext ζ ξ
    by_cases hcond : (ζ = ξ ∧ ξ < η₂) ∨ ((ζ, ξ) ∈ T.treeOrder ∧ ξ < η₂)
    · rcases hcond with ⟨rfl, hξ⟩ | ⟨hmem, hξ⟩
      · rw [restrict_branchEmbedding_self _ hξ, restrict_branchEmbedding_self _ (hξ.trans_le h),
          restrict_branchEmbedding_self _ hξ]
      · rw [restrict_branchEmbedding_of_mem _ (mem_restrict_treeOrder_iff.mpr ⟨hmem, hξ.trans_le h⟩)
            hξ,
          restrict_branchEmbedding_of_mem _ hmem (hξ.trans_le h),
          restrict_branchEmbedding_of_mem _ hmem hξ]
    · have hcond' :
          ¬ ((ζ = ξ ∧ ξ < η₂) ∨ ((ζ, ξ) ∈ (T.restrict η₁).treeOrder ∧ ξ < η₂)) := by
        rintro (h1 | ⟨hmem, hξ⟩)
        · exact hcond (.inl h1)
        · exact hcond (.inr ⟨(mem_restrict_treeOrder_iff.mp hmem).1, hξ⟩)
      rw [restrict_branchEmbedding_of_not _ hcond', restrict_branchEmbedding_of_not _ hcond]

/-- Absence of model drops along the tree interval $[\alpha, \beta]_T$. -/
def HasNoModelDropBetween (T : IterationTree.{u}) (α β : Ordinal.{u}) : Prop :=
  ∀ η pred, (α = pred ∨ (α, pred) ∈ T.treeOrder) → (pred, η + 1) ∈ T.treeOrder →
    (∀ δ, (δ, η + 1) ∈ T.treeOrder ↔ δ = pred ∨ (δ, pred) ∈ T.treeOrder) →
    (η + 1 = β ∨ (η + 1, β) ∈ T.treeOrder) → T.baseModel η = T.model pred

/-- Unfolding equivalence for `IterationTree.HasNoModelDropBetween`. -/
theorem hasNoModelDropBetween_iff {T : IterationTree.{u}} {α β : Ordinal.{u}} :
    T.HasNoModelDropBetween α β ↔
      ∀ η pred, (α = pred ∨ (α, pred) ∈ T.treeOrder) → (pred, η + 1) ∈ T.treeOrder →
        (∀ δ, (δ, η + 1) ∈ T.treeOrder ↔ δ = pred ∨ (δ, pred) ∈ T.treeOrder) →
        (η + 1 = β ∨ (η + 1, β) ∈ T.treeOrder) → T.baseModel η = T.model pred := by rfl

/-- Predicate asserting that initial segment `N ◁eq M` has `𝒫(κ) ∩ N ⊆ EHost`, so an extender on
`EHost` with critical point `κ` is total on `N`. -/
def MeasuresPowersetFrom (N M EHost : Premouse.{u}) (κ : Ordinal.{u}) : Prop :=
  N.IsInitialSegment M ∧ ∀ X ∈ N.universeSet, X ⊆ κ.toZFSet → X ∈ EHost.universeSet

/-- Unfolding equivalence for `IterationTree.MeasuresPowersetFrom`. -/
theorem measuresPowersetFrom_iff {N M EHost : Premouse.{u}} {κ : Ordinal.{u}} :
    MeasuresPowersetFrom N M EHost κ ↔
      N.IsInitialSegment M ∧ ∀ X ∈ N.universeSet, X ⊆ κ.toZFSet → X ∈ EHost.universeSet := by
  rfl

/-- Successor-predecessor witness relation at $\xi + 1 < \theta$ in a normal $k$-maximal
iteration tree on a $\lambda$-indexed premouse (Zeman 2002, §6.1, Def. 6.1.1; cf.
Mitchell–Steel 1994, §5), where `lambdaAt ξ = iStep (critAt ξ)` represents
$\lambda(E_\xi) = i_{E_\xi}(\kappa_\xi)$ and predecessor selection tests `critAt ξ < lambdaAt ζ`.
-/
structure IsNormalMaximalStepPred (T : IterationTree.{u})
    (critAt lambdaAt : Ordinal.{u} → Ordinal.{u}) (ξ ζ : Ordinal.{u})
    (iStep : _root_.ZFSet.{u} → _root_.ZFSet.{u}) : Prop where
  /-- Tree predecessor `ζ` does not exceed `ξ`. -/
  pred_le : ζ ≤ ξ
  /-- `ζ` lies strictly below `ξ + 1` in `T.treeOrder`. -/
  pred_mem_treeOrder : (ζ, ξ + 1) ∈ T.treeOrder
  /-- `ζ` is the immediate predecessor of `ξ + 1` in `T.treeOrder`. -/
  treeOrder_pred_iff : ∀ δ, (δ, ξ + 1) ∈ T.treeOrder ↔ δ = ζ ∨ (δ, ζ) ∈ T.treeOrder
  /-- Normal predecessor selection: `critAt ξ < lambdaAt ζ`. -/
  crit_lt_pred_lambda : critAt ξ < lambdaAt ζ
  /-- `ζ` is minimal among stages `η` with `critAt ξ < lambdaAt η`. -/
  pred_minimal : ∀ η < ζ, ¬ critAt ξ < lambdaAt η
  /-- Base initial segment `T.baseModel ξ` of `T.model ζ` measures `𝒫(critAt ξ)` from
  `(T.model ξ).cutback (T.extenderLength ξ)`. -/
  measuresPowerset :
    MeasuresPowersetFrom (T.baseModel ξ) (T.model ζ)
      ((T.model ξ).cutback (T.extenderLength ξ)) (critAt ξ)
  /-- `T.baseModel ξ` is the largest initial segment of `T.model ζ` measuring `𝒫(critAt ξ)`
  from `(T.model ξ).cutback (T.extenderLength ξ)`. -/
  baseModel_maximal :
    ∀ N : Premouse.{u},
      MeasuresPowersetFrom N (T.model ζ) ((T.model ξ).cutback (T.extenderLength ξ)) (critAt ξ) →
      N.IsInitialSegment (T.baseModel ξ)
  /-- Non-dropping degree monotonicity: if `T.baseModel ξ = T.model ζ`, then
  `T.degree (ξ + 1) ≤ T.degree ζ`. -/
  degree_le_of_eq : T.baseModel ξ = T.model ζ → T.degree (ξ + 1) ≤ T.degree ζ
  /-- Critical point `critAt ξ` lies strictly below the `T.degree (ξ + 1)`-th projectum of
  `T.baseModel ξ`. -/
  crit_lt_projectum : critAt ξ < (T.baseModel ξ).projectum (T.degree (ξ + 1))
  /-- Maximality of `T.degree (ξ + 1)` in the non-dropping case `T.baseModel ξ = T.model ζ`. -/
  degree_maximal_noDrop :
    ∀ r : ℕ, T.degree (ξ + 1) < r → T.baseModel ξ = T.model ζ →
      T.degree ζ < r ∨ (T.baseModel ξ).projectum r ≤ critAt ξ
  /-- Maximality of `T.degree (ξ + 1)` in the dropping case `T.baseModel ξ ≠ T.model ζ`. -/
  degree_maximal_drop :
    ∀ r : ℕ, T.degree (ξ + 1) < r → T.baseModel ξ ≠ T.model ζ →
      (T.baseModel ξ).projectum r ≤ critAt ξ
  /-- `T.model (ξ + 1)` is the degree-`T.degree (ξ + 1)` extender ultrapower of `T.baseModel ξ`
  by `(T.model ξ).extenderAt (T.extenderLength ξ)` via `iStep`. -/
  isExtenderUlt :
    Premouse.IsExtenderUlt (T.baseModel ξ) ((T.model ξ).extenderAt (T.extenderLength ξ))
      (T.degree (ξ + 1)) (critAt ξ) (lambdaAt ξ) (T.model (ξ + 1)) iStep
  /-- `iStep` sends `critAt ξ` to `lambdaAt ξ` ($\lambda(E_\xi) = i_{E_\xi}(\kappa_\xi)$). -/
  iStep_crit : iStep (critAt ξ).toZFSet = (lambdaAt ξ).toZFSet
  /-- In the non-dropping case, the branch embedding from `ζ` to `ξ + 1` equals `iStep`. -/
  branchEmbedding_eq_of_eq :
    T.baseModel ξ = T.model ζ → T.branchEmbedding ζ (ξ + 1) = iStep
  /-- In the non-dropping case, branch embeddings commute with `iStep` along non-dropping
  intervals ending at `ζ`. -/
  branchEmbedding_comp_of_eq :
    T.baseModel ξ = T.model ζ → ∀ α, (α, ζ) ∈ T.treeOrder → T.HasNoModelDropBetween α ζ →
      ∀ x ∈ (T.model α).universeSet,
        T.branchEmbedding α (ξ + 1) x = iStep (T.branchEmbedding α ζ x)

/-- Successor-step law at $\xi + 1 < \theta$ in a normal $k$-maximal iteration tree on a
$\lambda$-indexed premouse (Zeman 2002, §6.1, Def. 6.1.1; cf. Mitchell–Steel 1994, §5), where
`lambdaAt ξ = iStep (critAt ξ)` is $\lambda(E_\xi) = i_{E_\xi}(\kappa_\xi)$ and normal
predecessor selection checks `critAt ξ < lambdaAt ζ`. -/
structure IsNormalMaximalStep (T : IterationTree.{u})
    (critAt lambdaAt : Ordinal.{u} → Ordinal.{u}) (ξ : Ordinal.{u}) : Prop where
  /-- Extender length index does not exceed the height of `T.model ξ`. -/
  extenderLength_le : T.extenderLength ξ ≤ (T.model ξ).height
  /-- The applied extender at index `T.extenderLength ξ` in `T.model ξ` is nonempty. -/
  extenderAt_ne_empty : (T.model ξ).extenderAt (T.extenderLength ξ) ≠ ∅
  /-- Critical point `critAt ξ` is strictly below `lambdaAt ξ`. -/
  crit_lt_lambda : critAt ξ < lambdaAt ξ
  /-- $\lambda$-index `lambdaAt ξ` is strictly below `T.extenderLength ξ`. -/
  lambda_lt_extenderLength : lambdaAt ξ < T.extenderLength ξ
  /-- `T.model (ξ + 1)` agrees with `T.model ξ` on extender indices `< T.extenderLength ξ`. -/
  extenderAt_agree_lt :
    ∀ γ < T.extenderLength ξ, (T.model (ξ + 1)).extenderAt γ = (T.model ξ).extenderAt γ
  /-- `T.model (ξ + 1)` is passive at `T.extenderLength ξ`. -/
  extenderAt_succ_eq_empty : (T.model (ξ + 1)).extenderAt (T.extenderLength ξ) = ∅
  /-- Existence of a least predecessor `ζ` and ultrapower map `iStep` satisfying the normal
  maximal successor predecessor law. -/
  exists_pred :
    ∃ (ζ : Ordinal.{u}) (iStep : _root_.ZFSet.{u} → _root_.ZFSet.{u}),
      T.IsNormalMaximalStepPred critAt lambdaAt ξ ζ iStep

/-- Non-dropping direct-limit tail witness from stage `ξ₀` to a limit stage `lam`. -/
structure IsLimitStageTail (T : IterationTree.{u}) (lam ξ₀ : Ordinal.{u}) : Prop where
  /-- Tail base `ξ₀` lies strictly below `lam` in `T.treeOrder`. -/
  mem_treeOrder : (ξ₀, lam) ∈ T.treeOrder
  /-- No model drops occur on the tree interval `[ξ₀, lam]_T`. -/
  hasNoModelDropBetween : T.HasNoModelDropBetween ξ₀ lam
  /-- Fine-structural degrees stabilize along `[ξ₀, lam]_T`. -/
  degree_eq :
    ∀ ξ, (ξ₀ = ξ ∨ (ξ₀, ξ) ∈ T.treeOrder) → (ξ, lam) ∈ T.treeOrder →
      T.degree ξ = T.degree lam
  /-- Top-extender passivity stabilizes along `[ξ₀, lam]_T`. -/
  extenderAt_height_empty_iff :
    ∀ ξ, (ξ₀ = ξ ∨ (ξ₀, ξ) ∈ T.treeOrder) → (ξ, lam) ∈ T.treeOrder →
      ((T.model ξ).extenderAt (T.model ξ).height = ∅ ↔
        (T.model lam).extenderAt (T.model lam).height = ∅)
  /-- Branch embeddings along the tail are fine-structural embeddings of the stabilized degree. -/
  isFineStructuralEmbedding :
    ∀ ξ, (ξ₀ = ξ ∨ (ξ₀, ξ) ∈ T.treeOrder) → (ξ, lam) ∈ T.treeOrder →
      Premouse.IsFineStructuralEmbedding (T.degree ξ) (T.model ξ) (T.model lam)
        (T.branchEmbedding ξ lam)
  /-- Branch embeddings commute along `[ξ₀, lam]_T`. -/
  branchEmbedding_comp :
    ∀ ξ, (ξ₀ = ξ ∨ (ξ₀, ξ) ∈ T.treeOrder) → (ξ, lam) ∈ T.treeOrder →
      ∀ θ, (ξ, θ) ∈ T.treeOrder → (θ, lam) ∈ T.treeOrder →
        ∀ x ∈ (T.model ξ).universeSet,
          T.branchEmbedding θ lam (T.branchEmbedding ξ θ x) = T.branchEmbedding ξ lam x
  /-- Every element of `(T.model lam).universeSet` lies in the range of some tail branch
  embedding. -/
  surjective :
    ∀ y ∈ (T.model lam).universeSet, ∃ ξ,
      (ξ₀ = ξ ∨ (ξ₀, ξ) ∈ T.treeOrder) ∧ (ξ, lam) ∈ T.treeOrder ∧
      ∃ x ∈ (T.model ξ).universeSet, T.branchEmbedding ξ lam x = y

/-- Limit-stage direct-limit law at a limit ordinal `lam < T.length`. -/
structure IsLimitStage (T : IterationTree.{u}) (lam : Ordinal.{u}) : Prop where
  /-- Predecessors of `lam` in `T.treeOrder` are cofinal in `lam`. -/
  cofinal : ∀ α < lam, ∃ ξ, α ≤ ξ ∧ (ξ, lam) ∈ T.treeOrder
  /-- Existence of a non-dropping direct-limit tail `[ξ₀, lam)_T`. -/
  exists_tail : ∃ ξ₀ : Ordinal.{u}, T.IsLimitStageTail lam ξ₀

/-- Normal $k$-maximal iteration tree of positive ordinal length on a $k$-sound premouse `M₀`. -/
structure IsNormalMaximal (k : ℕ) (M₀ : Premouse.{u}) (T : IterationTree.{u}) : Prop where
  /-- Length `T.length` is strictly positive. -/
  length_pos : 0 < T.length
  /-- Root premouse `M₀` is $k$-sound. -/
  isKSound_root : M₀.IsKSound k
  /-- Stage `0` model equals `M₀`. -/
  model_zero : T.model 0 = M₀
  /-- Stage `0` degree equals `k`. -/
  degree_zero : T.degree 0 = k
  /-- All tree-order pairs satisfy `p.1 < p.2 < T.length`. -/
  treeOrder_lt : ∀ p ∈ T.treeOrder, p.1 < p.2 ∧ p.2 < T.length
  /-- Models and degrees are normalized to `Premouse.passive 0` and `0` for `T.length ≤ ξ`. -/
  model_degree_outOfBounds :
    ∀ ξ, T.length ≤ ξ → T.model ξ = Premouse.passive 0 ∧ T.degree ξ = 0
  /-- Base models and extender lengths are normalized to `Premouse.passive 0` and `0` for
  `T.length ≤ ξ + 1`. -/
  baseModel_extenderLength_outOfBounds :
    ∀ ξ, T.length ≤ ξ + 1 → T.baseModel ξ = Premouse.passive 0 ∧ T.extenderLength ξ = 0
  /-- Out-of-bounds branch embeddings equal the constant empty-set map. -/
  branchEmbedding_outOfBounds :
    ∀ ζ ξ, ¬ ((ζ = ξ ∧ ξ < T.length) ∨ (ζ, ξ) ∈ T.treeOrder) →
      T.branchEmbedding ζ ξ = fun _ ↦ ∅
  /-- Diagonal branch embeddings equal `id` and every stage model is sound at its degree. -/
  branchEmbedding_self_and_isKSound :
    ∀ ξ < T.length, T.branchEmbedding ξ ξ = id ∧ (T.model ξ).IsKSound (T.degree ξ)
  /-- Transitivity of the tree order. -/
  treeOrder_trans : ∀ {a b c}, (a, b) ∈ T.treeOrder → (b, c) ∈ T.treeOrder → (a, c) ∈ T.treeOrder
  /-- Linear comparability below any node in the tree order. -/
  treeOrder_lin :
    ∀ {a b c}, (a, c) ∈ T.treeOrder → (b, c) ∈ T.treeOrder →
      a = b ∨ (a, b) ∈ T.treeOrder ∨ (b, a) ∈ T.treeOrder
  /-- Root `0` lies strictly below every positive stage `< T.length`. -/
  zero_lt_treeOrder : ∀ ξ, 0 < ξ → ξ < T.length → (0, ξ) ∈ T.treeOrder
  /-- Extender lengths are strictly increasing along active successor stages. -/
  extenderLength_strictMono :
    ∀ ξ θ, ξ < θ → θ + 1 < T.length → T.extenderLength ξ < T.extenderLength θ
  /-- Existence of critical-point and $\lambda$-index witnesses for every successor step
  `ξ + 1 < T.length`. -/
  exists_steps :
    ∃ (critAt lambdaAt : Ordinal.{u} → Ordinal.{u}),
      ∀ ξ, ξ + 1 < T.length → T.IsNormalMaximalStep critAt lambdaAt ξ
  /-- Direct-limit law at every limit stage `lam < T.length`. -/
  limit_stages : ∀ lam < T.length, Order.IsSuccLimit lam → T.IsLimitStage lam

/-- Sharpness witness: the length-$0$ tree is never a normal maximal iteration tree. -/
@[simp] theorem not_isNormalMaximal_zero (k : ℕ) (M₀ : Premouse.{u}) :
    ¬ zero.{u}.IsNormalMaximal k M₀ := fun h ↦
  lt_irrefl 0 (zero_length ▸ h.length_pos)

private lemma not_isNormalMaximal_trivial_baseModel_passive_one (k : ℕ) (M₀ : Premouse.{u}) :
    ¬ ({ trivial k M₀ with baseModel := fun _ ↦ Premouse.passive 1 } :
      IterationTree.{u}).IsNormalMaximal k M₀ := by
  intro h
  have hle : ({ trivial k M₀ with baseModel := fun _ ↦ Premouse.passive 1 } :
      IterationTree.{u}).length ≤ 0 + 1 := by
    change (trivial k M₀).length ≤ 0 + 1
    rw [trivial_length, zero_add]
  have hbase := (h.baseModel_extenderLength_outOfBounds 0 hle).1
  change Premouse.passive 1 = Premouse.passive 0 at hbase
  have hht := congrArg Premouse.height hbase
  rw [Premouse.passive_height, Premouse.passive_height] at hht
  exact zero_ne_one hht.symm

private lemma hasNoModelDropBetween_restrict_iff {T : IterationTree.{u}}
    (hord : ∀ p ∈ T.treeOrder, p.1 < p.2) {η α β : Ordinal.{u}} (hβη : β < η) :
    (T.restrict η).HasNoModelDropBetween α β ↔ T.HasNoModelDropBetween α β := by
  constructor
  · intro h γ pred hαp hsucc himm hβ
    have hγ1 : γ + 1 < η := by
      rcases hβ with heq | hmem
      · exact heq ▸ hβη
      · exact (hord _ hmem).trans hβη
    have hpred : pred < η := (hord _ hsucc).trans hγ1
    have hαp' : α = pred ∨ (α, pred) ∈ (T.restrict η).treeOrder := by
      rcases hαp with rfl | hmem
      · exact .inl rfl
      · exact .inr (mem_restrict_treeOrder_iff.mpr ⟨hmem, hpred⟩)
    have hsucc' : (pred, γ + 1) ∈ (T.restrict η).treeOrder :=
      mem_restrict_treeOrder_iff.mpr ⟨hsucc, hγ1⟩
    have himm' : ∀ δ, (δ, γ + 1) ∈ (T.restrict η).treeOrder ↔
        δ = pred ∨ (δ, pred) ∈ (T.restrict η).treeOrder := fun δ ↦ by
      rw [mem_restrict_treeOrder_iff, and_iff_left hγ1,
        mem_restrict_treeOrder_iff, and_iff_left hpred]
      exact himm δ
    have hβ' : γ + 1 = β ∨ (γ + 1, β) ∈ (T.restrict η).treeOrder := by
      rcases hβ with rfl | hmem
      · exact .inl rfl
      · exact .inr (mem_restrict_treeOrder_iff.mpr ⟨hmem, hβη⟩)
    have heq := h γ pred hαp' hsucc' himm' hβ'
    rwa [restrict_baseModel_of_lt _ hγ1, restrict_model_of_lt _ hpred] at heq
  · intro h γ pred hαp' hsucc' himm' hβ'
    obtain ⟨hsucc, hγ1⟩ := mem_restrict_treeOrder_iff.mp hsucc'
    have hpred : pred < η := (hord _ hsucc).trans hγ1
    have hαp : α = pred ∨ (α, pred) ∈ T.treeOrder := by
      rcases hαp' with rfl | hmem
      · exact .inl rfl
      · exact .inr (mem_restrict_treeOrder_iff.mp hmem).1
    have himm : ∀ δ, (δ, γ + 1) ∈ T.treeOrder ↔ δ = pred ∨ (δ, pred) ∈ T.treeOrder := fun δ ↦ by
      have hδ := himm' δ
      rw [mem_restrict_treeOrder_iff, and_iff_left hγ1,
        mem_restrict_treeOrder_iff, and_iff_left hpred] at hδ
      exact hδ
    have hβ : γ + 1 = β ∨ (γ + 1, β) ∈ T.treeOrder := by
      rcases hβ' with rfl | hmem
      · exact .inl rfl
      · exact .inr (mem_restrict_treeOrder_iff.mp hmem).1
    rw [restrict_baseModel_of_lt _ hγ1, restrict_model_of_lt _ hpred]
    exact h γ pred hαp hsucc himm hβ

/-- Every normal $k$-maximal iteration tree equals its restriction to its own length. -/
theorem IsNormalMaximal.restrict_eq_self {k : ℕ} {M₀ : Premouse.{u}} {T : IterationTree.{u}}
    (hT : T.IsNormalMaximal k M₀) : T.restrict T.length = T := by
  refine IterationTree.ext rfl ?_ ?_ ?_ ?_ ?_ ?_
  · ext p
    exact ⟨fun hp ↦ (mem_restrict_treeOrder_iff.mp hp).1,
      fun hp ↦ mem_restrict_treeOrder_iff.mpr ⟨hp, (hT.treeOrder_lt p hp).2⟩⟩
  · funext ξ
    by_cases h : ξ < T.length
    · exact restrict_model_of_lt T h
    · exact (restrict_model_of_le T (le_of_not_gt h)).trans
        (hT.model_degree_outOfBounds ξ (le_of_not_gt h)).1.symm
  · funext ξ
    by_cases h : ξ + 1 < T.length
    · exact restrict_baseModel_of_lt T h
    · exact (restrict_baseModel_of_le T (le_of_not_gt h)).trans
        (hT.baseModel_extenderLength_outOfBounds ξ (le_of_not_gt h)).1.symm
  · funext ξ
    by_cases h : ξ + 1 < T.length
    · exact restrict_extenderLength_of_lt T h
    · exact (restrict_extenderLength_of_le T (le_of_not_gt h)).trans
        (hT.baseModel_extenderLength_outOfBounds ξ (le_of_not_gt h)).2.symm
  · funext ξ
    by_cases h : ξ < T.length
    · exact restrict_degree_of_lt T h
    · exact (restrict_degree_of_le T (le_of_not_gt h)).trans
        (hT.model_degree_outOfBounds ξ (le_of_not_gt h)).2.symm
  · funext ζ ξ
    by_cases h : (ζ = ξ ∧ ξ < T.length) ∨ (ζ, ξ) ∈ T.treeOrder
    · rcases h with ⟨rfl, hξ⟩ | hmem
      · exact restrict_branchEmbedding_self T hξ
      · exact restrict_branchEmbedding_of_mem T hmem (hT.treeOrder_lt _ hmem).2
    · have hnot : ¬ ((ζ = ξ ∧ ξ < T.length) ∨ ((ζ, ξ) ∈ T.treeOrder ∧ ξ < T.length)) := by
        rintro (h1 | ⟨h2, _⟩)
        · exact h (.inl h1)
        · exact h (.inr h2)
      exact (restrict_branchEmbedding_of_not T hnot).trans
        (hT.branchEmbedding_outOfBounds ζ ξ h).symm

/-- Every normal $k$-maximal iteration tree of length $1$ equals `trivial k M₀`. -/
theorem IsNormalMaximal.eq_trivial_of_length_eq_one {k : ℕ} {M₀ : Premouse.{u}}
    {T : IterationTree.{u}} (hT : T.IsNormalMaximal k M₀) (hlen : T.length = 1) :
    T = trivial k M₀ := by
  refine IterationTree.ext (hlen.trans (trivial_length k M₀).symm) ?_ ?_ ?_ ?_ ?_ ?_
  · ext ⟨a, b⟩
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ by rw [trivial_treeOrder] at hmem; exact hmem.elim⟩
    have ⟨hlt1, hlt2⟩ := hT.treeOrder_lt _ hmem
    rw [hlen, Order.lt_one_iff] at hlt2
    subst hlt2
    exact (not_lt_of_ge zero_le hlt1).elim
  · funext ξ
    by_cases h : ξ = 0
    · subst h
      exact hT.model_zero.trans (trivial_model_zero k M₀).symm
    · have hle : T.length ≤ ξ :=
        le_of_not_gt fun hlt ↦ h (Order.lt_one_iff.mp (hlen ▸ hlt))
      exact (hT.model_degree_outOfBounds ξ hle).1.trans
        (trivial_model_of_ne_zero k M₀ h).symm
  · funext ξ
    have hle : T.length ≤ ξ + 1 :=
      hlen ▸ (le_add_left le_rfl : (1 : Ordinal.{u}) ≤ ξ + 1)
    exact (hT.baseModel_extenderLength_outOfBounds ξ hle).1.trans
      (trivial_baseModel k M₀ ξ).symm
  · funext ξ
    have hle : T.length ≤ ξ + 1 :=
      hlen ▸ (le_add_left le_rfl : (1 : Ordinal.{u}) ≤ ξ + 1)
    exact (hT.baseModel_extenderLength_outOfBounds ξ hle).2.trans
      (trivial_extenderLength k M₀ ξ).symm
  · funext ξ
    by_cases h : ξ = 0
    · subst h
      exact hT.degree_zero.trans (trivial_degree_zero k M₀).symm
    · have hle : T.length ≤ ξ :=
        le_of_not_gt fun hlt ↦ h (Order.lt_one_iff.mp (hlen ▸ hlt))
      exact (hT.model_degree_outOfBounds ξ hle).2.trans
        (trivial_degree_of_ne_zero k M₀ h).symm
  · funext ζ ξ
    by_cases h : ζ = 0 ∧ ξ = 0
    · rcases h with ⟨rfl, rfl⟩
      exact (hT.branchEmbedding_self_and_isKSound 0 hT.length_pos).1.trans
        (trivial_branchEmbedding_zero_zero k M₀).symm
    · have hnot : ¬ ((ζ = ξ ∧ ξ < T.length) ∨ (ζ, ξ) ∈ T.treeOrder) := by
        rintro (⟨rfl, hξ⟩ | hmem)
        · exact h ⟨Order.lt_one_iff.mp (hlen ▸ hξ), Order.lt_one_iff.mp (hlen ▸ hξ)⟩
        · have ⟨hlt1, hlt2⟩ := hT.treeOrder_lt _ hmem
          rw [hlen, Order.lt_one_iff] at hlt2
          subst hlt2
          exact not_lt_of_ge zero_le hlt1
      exact (hT.branchEmbedding_outOfBounds ζ ξ hnot).trans
        (trivial_branchEmbedding_of_ne k M₀ h).symm

/-- Normal $k$-maximality is preserved by restricting to any positive ordinal length `0 < η ≤
T.length`. -/
theorem IsNormalMaximal.restrict {k : ℕ} {M₀ : Premouse.{u}} {T : IterationTree.{u}}
    (hT : T.IsNormalMaximal k M₀) {η : Ordinal.{u}} (hη0 : 0 < η) (hηle : η ≤ T.length) :
    (T.restrict η).IsNormalMaximal k M₀ where
  length_pos := hη0
  isKSound_root := hT.isKSound_root
  model_zero := (restrict_model_of_lt T hη0).trans hT.model_zero
  degree_zero := (restrict_degree_of_lt T hη0).trans hT.degree_zero
  treeOrder_lt p hp := by
    obtain ⟨hpT, hp2⟩ := mem_restrict_treeOrder_iff.mp hp
    exact ⟨(hT.treeOrder_lt p hpT).1, hp2⟩
  model_degree_outOfBounds ξ hξ := by
    rw [restrict_length] at hξ
    exact ⟨restrict_model_of_le T hξ, restrict_degree_of_le T hξ⟩
  baseModel_extenderLength_outOfBounds ξ hξ := by
    rw [restrict_length] at hξ
    exact ⟨restrict_baseModel_of_le T hξ, restrict_extenderLength_of_le T hξ⟩
  branchEmbedding_outOfBounds ζ ξ hnot := by
    rw [restrict_length] at hnot
    refine restrict_branchEmbedding_of_not T ?_
    rintro (h1 | ⟨hmem, hξ⟩)
    · exact hnot (.inl h1)
    · exact hnot (.inr (mem_restrict_treeOrder_iff.mpr ⟨hmem, hξ⟩))
  branchEmbedding_self_and_isKSound ξ hξ := by
    rw [restrict_length] at hξ
    have hξT : ξ < T.length := hξ.trans_le hηle
    refine ⟨(restrict_branchEmbedding_self T hξ).trans
        (hT.branchEmbedding_self_and_isKSound ξ hξT).1, ?_⟩
    rw [restrict_model_of_lt T hξ, restrict_degree_of_lt T hξ]
    exact (hT.branchEmbedding_self_and_isKSound ξ hξT).2
  treeOrder_trans hab hbc := by
    obtain ⟨habT, _⟩ := mem_restrict_treeOrder_iff.mp hab
    obtain ⟨hbcT, hcη⟩ := mem_restrict_treeOrder_iff.mp hbc
    exact mem_restrict_treeOrder_iff.mpr ⟨hT.treeOrder_trans habT hbcT, hcη⟩
  treeOrder_lin hac hbc := by
    obtain ⟨hacT, hcη⟩ := mem_restrict_treeOrder_iff.mp hac
    obtain ⟨hbcT, _⟩ := mem_restrict_treeOrder_iff.mp hbc
    have haη : _ < η := (hT.treeOrder_lt _ hacT).1.trans hcη
    have hbη : _ < η := (hT.treeOrder_lt _ hbcT).1.trans hcη
    rcases hT.treeOrder_lin hacT hbcT with rfl | habT | hbaT
    · exact .inl rfl
    · exact .inr (.inl (mem_restrict_treeOrder_iff.mpr ⟨habT, hbη⟩))
    · exact .inr (.inr (mem_restrict_treeOrder_iff.mpr ⟨hbaT, haη⟩))
  zero_lt_treeOrder ξ h0 hξ := by
    rw [restrict_length] at hξ
    exact mem_restrict_treeOrder_iff.mpr ⟨hT.zero_lt_treeOrder ξ h0 (hξ.trans_le hηle), hξ⟩
  extenderLength_strictMono ξ θ hξθ hθη := by
    rw [restrict_length] at hθη
    have hξ1 : ξ + 1 < η := (Order.add_one_le_of_lt hξθ).trans_lt ((lt_add_one θ).trans hθη)
    rw [restrict_extenderLength_of_lt T hξ1, restrict_extenderLength_of_lt T hθη]
    exact hT.extenderLength_strictMono ξ θ hξθ (hθη.trans_le hηle)
  exists_steps := by
    obtain ⟨critAt, lambdaAt, hsteps⟩ := hT.exists_steps
    refine ⟨critAt, lambdaAt, fun ξ hξ ↦ ?_⟩
    rw [restrict_length] at hξ
    have hξ1 : ξ < η := (lt_add_one ξ).trans hξ
    have hstep := hsteps ξ (hξ.trans_le hηle)
    refine
      { extenderLength_le := by
          rw [restrict_extenderLength_of_lt T hξ, restrict_model_of_lt T hξ1]
          exact hstep.extenderLength_le
        extenderAt_ne_empty := by
          rw [restrict_model_of_lt T hξ1, restrict_extenderLength_of_lt T hξ]
          exact hstep.extenderAt_ne_empty
        crit_lt_lambda := hstep.crit_lt_lambda
        lambda_lt_extenderLength := by
          rw [restrict_extenderLength_of_lt T hξ]
          exact hstep.lambda_lt_extenderLength
        extenderAt_agree_lt := fun γ hγ ↦ by
          rw [restrict_extenderLength_of_lt T hξ] at hγ
          rw [restrict_model_of_lt T hξ, restrict_model_of_lt T hξ1]
          exact hstep.extenderAt_agree_lt γ hγ
        extenderAt_succ_eq_empty := by
          rw [restrict_model_of_lt T hξ, restrict_extenderLength_of_lt T hξ]
          exact hstep.extenderAt_succ_eq_empty
        exists_pred := ?_ }
    obtain ⟨ζ, iStep, hpred⟩ := hstep.exists_pred
    have hζ1 : ζ < η := hpred.pred_le.trans_lt hξ1
    refine ⟨ζ, iStep,
      { pred_le := hpred.pred_le
        pred_mem_treeOrder := mem_restrict_treeOrder_iff.mpr ⟨hpred.pred_mem_treeOrder, hξ⟩
        treeOrder_pred_iff := fun δ ↦ by
          rw [mem_restrict_treeOrder_iff, and_iff_left hξ,
            mem_restrict_treeOrder_iff, and_iff_left hζ1]
          exact hpred.treeOrder_pred_iff δ
        crit_lt_pred_lambda := hpred.crit_lt_pred_lambda
        pred_minimal := hpred.pred_minimal
        measuresPowerset := by
          rw [restrict_baseModel_of_lt T hξ, restrict_model_of_lt T hζ1,
            restrict_model_of_lt T hξ1, restrict_extenderLength_of_lt T hξ]
          exact hpred.measuresPowerset
        baseModel_maximal := fun N hN ↦ by
          rw [restrict_model_of_lt T hζ1, restrict_model_of_lt T hξ1,
            restrict_extenderLength_of_lt T hξ] at hN
          rw [restrict_baseModel_of_lt T hξ]
          exact hpred.baseModel_maximal N hN
        degree_le_of_eq := fun heq ↦ by
          rw [restrict_baseModel_of_lt T hξ, restrict_model_of_lt T hζ1] at heq
          rw [restrict_degree_of_lt T hξ, restrict_degree_of_lt T hζ1]
          exact hpred.degree_le_of_eq heq
        crit_lt_projectum := by
          rw [restrict_baseModel_of_lt T hξ, restrict_degree_of_lt T hξ]
          exact hpred.crit_lt_projectum
        degree_maximal_noDrop := fun r hr heq ↦ by
          rw [restrict_degree_of_lt T hξ] at hr
          rw [restrict_baseModel_of_lt T hξ, restrict_model_of_lt T hζ1] at heq
          rw [restrict_baseModel_of_lt T hξ, restrict_degree_of_lt T hζ1]
          exact hpred.degree_maximal_noDrop r hr heq
        degree_maximal_drop := fun r hr hne ↦ by
          rw [restrict_degree_of_lt T hξ] at hr
          rw [restrict_baseModel_of_lt T hξ, restrict_model_of_lt T hζ1] at hne
          rw [restrict_baseModel_of_lt T hξ]
          exact hpred.degree_maximal_drop r hr hne
        isExtenderUlt := by
          rw [restrict_baseModel_of_lt T hξ, restrict_model_of_lt T hξ1,
            restrict_extenderLength_of_lt T hξ, restrict_degree_of_lt T hξ,
            restrict_model_of_lt T hξ]
          exact hpred.isExtenderUlt
        iStep_crit := hpred.iStep_crit
        branchEmbedding_eq_of_eq := fun heq ↦ by
          rw [restrict_baseModel_of_lt T hξ, restrict_model_of_lt T hζ1] at heq
          rw [restrict_branchEmbedding_of_mem T hpred.pred_mem_treeOrder hξ]
          exact hpred.branchEmbedding_eq_of_eq heq
        branchEmbedding_comp_of_eq := fun heq α hαζ hnodrop x hx ↦ by
          rw [restrict_baseModel_of_lt T hξ, restrict_model_of_lt T hζ1] at heq
          obtain ⟨hαζT, _⟩ := mem_restrict_treeOrder_iff.mp hαζ
          have hαη : α < η := (hT.treeOrder_lt _ hαζT).1.trans hζ1
          have hαξ1T : (α, ξ + 1) ∈ T.treeOrder :=
            hT.treeOrder_trans hαζT hpred.pred_mem_treeOrder
          have hnodropT : T.HasNoModelDropBetween α ζ :=
            (hasNoModelDropBetween_restrict_iff (fun p hp ↦ (hT.treeOrder_lt p hp).1)
              hζ1).mp hnodrop
          rw [restrict_model_of_lt T hαη] at hx
          rw [restrict_branchEmbedding_of_mem T hαξ1T hξ,
            restrict_branchEmbedding_of_mem T hαζT hζ1]
          exact hpred.branchEmbedding_comp_of_eq heq α hαζT hnodropT x hx }⟩
  limit_stages lam hlam hlim := by
    rw [restrict_length] at hlam
    have hstage := hT.limit_stages lam (hlam.trans_le hηle) hlim
    refine
      { cofinal := fun α hα ↦ by
          obtain ⟨ξ, hαξ, hmem⟩ := hstage.cofinal α hα
          exact ⟨ξ, hαξ, mem_restrict_treeOrder_iff.mpr ⟨hmem, hlam⟩⟩
        exists_tail := ?_ }
    obtain ⟨ξ₀, htail⟩ := hstage.exists_tail
    refine ⟨ξ₀,
      { mem_treeOrder := mem_restrict_treeOrder_iff.mpr ⟨htail.mem_treeOrder, hlam⟩
        hasNoModelDropBetween :=
          (hasNoModelDropBetween_restrict_iff (fun p hp ↦ (hT.treeOrder_lt p hp).1)
            hlam).mpr htail.hasNoModelDropBetween
        degree_eq := fun ξ hξ₀ hξlam ↦ by
          have hξ₀T : ξ₀ = ξ ∨ (ξ₀, ξ) ∈ T.treeOrder :=
            hξ₀.imp_right fun h ↦ (mem_restrict_treeOrder_iff.mp h).1
          obtain ⟨hξlamT, _⟩ := mem_restrict_treeOrder_iff.mp hξlam
          have hξη : ξ < η := (hT.treeOrder_lt _ hξlamT).1.trans hlam
          rw [restrict_degree_of_lt T hξη, restrict_degree_of_lt T hlam]
          exact htail.degree_eq ξ hξ₀T hξlamT
        extenderAt_height_empty_iff := fun ξ hξ₀ hξlam ↦ by
          have hξ₀T : ξ₀ = ξ ∨ (ξ₀, ξ) ∈ T.treeOrder :=
            hξ₀.imp_right fun h ↦ (mem_restrict_treeOrder_iff.mp h).1
          obtain ⟨hξlamT, _⟩ := mem_restrict_treeOrder_iff.mp hξlam
          have hξη : ξ < η := (hT.treeOrder_lt _ hξlamT).1.trans hlam
          rw [restrict_model_of_lt T hξη, restrict_model_of_lt T hlam]
          exact htail.extenderAt_height_empty_iff ξ hξ₀T hξlamT
        isFineStructuralEmbedding := fun ξ hξ₀ hξlam ↦ by
          have hξ₀T : ξ₀ = ξ ∨ (ξ₀, ξ) ∈ T.treeOrder :=
            hξ₀.imp_right fun h ↦ (mem_restrict_treeOrder_iff.mp h).1
          obtain ⟨hξlamT, _⟩ := mem_restrict_treeOrder_iff.mp hξlam
          have hξη : ξ < η := (hT.treeOrder_lt _ hξlamT).1.trans hlam
          rw [restrict_degree_of_lt T hξη, restrict_model_of_lt T hξη,
            restrict_model_of_lt T hlam, restrict_branchEmbedding_of_mem T hξlamT hlam]
          exact htail.isFineStructuralEmbedding ξ hξ₀T hξlamT
        branchEmbedding_comp := fun ξ hξ₀ hξlam θ hξθ hθlam x hx ↦ by
          have hξ₀T : ξ₀ = ξ ∨ (ξ₀, ξ) ∈ T.treeOrder :=
            hξ₀.imp_right fun h ↦ (mem_restrict_treeOrder_iff.mp h).1
          obtain ⟨hξlamT, _⟩ := mem_restrict_treeOrder_iff.mp hξlam
          obtain ⟨hξθT, hθη⟩ := mem_restrict_treeOrder_iff.mp hξθ
          obtain ⟨hθlamT, _⟩ := mem_restrict_treeOrder_iff.mp hθlam
          have hξη : ξ < η := (hT.treeOrder_lt _ hξlamT).1.trans hlam
          rw [restrict_model_of_lt T hξη] at hx
          rw [restrict_branchEmbedding_of_mem T hθlamT hlam,
            restrict_branchEmbedding_of_mem T hξθT hθη,
            restrict_branchEmbedding_of_mem T hξlamT hlam]
          exact htail.branchEmbedding_comp ξ hξ₀T hξlamT θ hξθT hθlamT x hx
        surjective := fun y hy ↦ by
          rw [restrict_model_of_lt T hlam] at hy
          obtain ⟨ξ, hξ₀T, hξlamT, x, hx, hEq⟩ := htail.surjective y hy
          have hξη : ξ < η := (hT.treeOrder_lt _ hξlamT).1.trans hlam
          exact ⟨ξ, hξ₀T.imp_right fun h ↦ mem_restrict_treeOrder_iff.mpr ⟨h, hξη⟩,
            mem_restrict_treeOrder_iff.mpr ⟨hξlamT, hlam⟩, x,
            by rwa [restrict_model_of_lt T hξη],
            by rwa [restrict_branchEmbedding_of_mem T hξlamT hlam]⟩ }⟩

/-- Base case (under standard Lean axioms): `trivial k M₀` is normal $k$-maximal whenever `M₀` is
$k$-sound. -/
theorem isNormalMaximal_trivial {k : ℕ} {M₀ : Premouse.{u}} (hM : M₀.IsKSound k) :
    (trivial k M₀).IsNormalMaximal k M₀ where
  length_pos := by rw [trivial_length]; exact zero_lt_one
  isKSound_root := hM
  model_zero := trivial_model_zero k M₀
  degree_zero := trivial_degree_zero k M₀
  treeOrder_lt _ h := by rw [trivial_treeOrder] at h; exact h.elim
  model_degree_outOfBounds ξ hξ := by
    have hne : ξ ≠ 0 := by
      rintro rfl
      rw [trivial_length] at hξ
      exact not_lt_of_ge hξ zero_lt_one
    exact ⟨trivial_model_of_ne_zero k M₀ hne, trivial_degree_of_ne_zero k M₀ hne⟩
  baseModel_extenderLength_outOfBounds ξ _ :=
    ⟨trivial_baseModel k M₀ ξ, trivial_extenderLength k M₀ ξ⟩
  branchEmbedding_outOfBounds ζ ξ hnot := by
    have hne : ¬ (ζ = 0 ∧ ξ = 0) := by
      rintro ⟨rfl, rfl⟩
      exact hnot (.inl ⟨rfl, by rw [trivial_length]; exact zero_lt_one⟩)
    exact trivial_branchEmbedding_of_ne k M₀ hne
  branchEmbedding_self_and_isKSound ξ hξ := by
    rw [trivial_length] at hξ
    obtain rfl : ξ = 0 := Order.lt_one_iff.mp hξ
    rw [trivial_branchEmbedding_zero_zero, trivial_model_zero, trivial_degree_zero]
    exact ⟨rfl, hM⟩
  treeOrder_trans h _ := by rw [trivial_treeOrder] at h; exact h.elim
  treeOrder_lin h _ := by rw [trivial_treeOrder] at h; exact h.elim
  zero_lt_treeOrder ξ h0 h1 := by
    rw [trivial_length] at h1
    obtain rfl : ξ = 0 := Order.lt_one_iff.mp h1
    exact (lt_irrefl (0 : Ordinal.{u}) h0).elim
  extenderLength_strictMono _ _ _ hη := by
    rw [trivial_length] at hη
    exact (not_lt_of_ge (le_add_left le_rfl) hη).elim
  exists_steps := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ hξ ↦ by
    rw [trivial_length] at hξ
    exact (not_lt_of_ge (le_add_left le_rfl) hξ).elim⟩
  limit_stages lam hlam hlim := by
    rw [trivial_length] at hlam
    obtain rfl : lam = 0 := Order.lt_one_iff.mp hlam
    exact (Ordinal.not_isSuccLimit_zero hlim).elim

/-- Absence of model or degree drops along $[0, \xi]_T$ with a total fine-structural branch
embedding $i^{\mathcal{T}}_{0,\xi} : \mathcal{M}_0 \to \mathcal{M}_\xi$. -/
def HasNoDropAlong (T : IterationTree.{u}) (ξ : Ordinal.{u}) : Prop :=
  ξ < T.length ∧ (ξ = 0 ∨ (0, ξ) ∈ T.treeOrder) ∧ T.HasNoModelDropBetween 0 ξ ∧
  (∀ η, (η = 0 ∨ (0, η) ∈ T.treeOrder) → (η = ξ ∨ (η, ξ) ∈ T.treeOrder) →
    T.degree η = T.degree 0) ∧
  Premouse.IsFineStructuralEmbedding (T.degree 0) (T.model 0) (T.model ξ) (T.branchEmbedding 0 ξ)

/-- Unfolding equivalence for `IterationTree.HasNoDropAlong`. -/
theorem hasNoDropAlong_iff {T : IterationTree.{u}} {ξ : Ordinal.{u}} :
    T.HasNoDropAlong ξ ↔
      ξ < T.length ∧ (ξ = 0 ∨ (0, ξ) ∈ T.treeOrder) ∧ T.HasNoModelDropBetween 0 ξ ∧
      (∀ η, (η = 0 ∨ (0, η) ∈ T.treeOrder) → (η = ξ ∨ (η, ξ) ∈ T.treeOrder) →
        T.degree η = T.degree 0) ∧
      Premouse.IsFineStructuralEmbedding (T.degree 0) (T.model 0) (T.model ξ)
        (T.branchEmbedding 0 ξ) := by rfl

/-- `T` is played according to iteration strategy `strat` at every limit stage `< T.length`. -/
def IsPlayedAccordingTo (T : IterationTree.{u}) (strat : IterationStrategy.{u}) : Prop :=
  ∀ lam < T.length, Order.IsSuccLimit lam →
    {ξ : Ordinal.{u} | (ξ, lam) ∈ T.treeOrder} = strat (T.restrict lam)

/-- Unfolding equivalence for `IterationTree.IsPlayedAccordingTo`. -/
theorem isPlayedAccordingTo_iff {T : IterationTree.{u}} {strat : IterationStrategy.{u}} :
    T.IsPlayedAccordingTo strat ↔
      ∀ lam < T.length, Order.IsSuccLimit lam →
        {ξ : Ordinal.{u} | (ξ, lam) ∈ T.treeOrder} = strat (T.restrict lam) := by rfl

/-- The trivial length-$1$ tree is played according to every iteration strategy. -/
theorem isPlayedAccordingTo_trivial (k : ℕ) (M₀ : Premouse.{u}) (strat : IterationStrategy.{u}) :
    (trivial k M₀).IsPlayedAccordingTo strat := fun lam hlam hlim ↦ by
  rw [trivial_length] at hlam
  obtain rfl : lam = 0 := Order.lt_one_iff.mp hlam
  exact (Ordinal.not_isSuccLimit_zero hlim).elim

/-- Strategy conformance is preserved under restriction to any initial length `η ≤ T.length`. -/
theorem IsPlayedAccordingTo.restrict {T : IterationTree.{u}} {strat : IterationStrategy.{u}}
    (hplay : T.IsPlayedAccordingTo strat) {η : Ordinal.{u}} (hη : η ≤ T.length) :
    (T.restrict η).IsPlayedAccordingTo strat := fun lam hlam hlim ↦ by
  rw [restrict_length] at hlam
  rw [restrict_restrict T hlam.le]
  have hset : {ξ : Ordinal.{u} | (ξ, lam) ∈ (T.restrict η).treeOrder} =
      {ξ : Ordinal.{u} | (ξ, lam) ∈ T.treeOrder} := by
    ext ξ
    exact mem_restrict_treeOrder_iff.trans (and_iff_left hlam)
  exact hset.trans (hplay lam (hlam.trans_le hη) hlim)

end IterationTree

namespace Premouse

/-- Winning iteration strategy $\Sigma$ for Player II in $\mathcal{G}_\omega(\mathcal{M}_0, \Theta)$
ensuring well-founded successor ultrapowers and limit branches of length $< \Theta$. -/
def IsWinningIterationStrategy (M₀ : Premouse.{u}) (Θ : Ordinal.{u})
    (strat : IterationStrategy.{u}) : Prop :=
  M₀.IsPremouse ∧
  ∀ (k : ℕ), M₀.IsKSound k →
    (∀ (T : IterationTree.{u}) (ξ γ : Ordinal.{u}),
      T.IsNormalMaximal k M₀ → T.IsPlayedAccordingTo strat →
      T.length = ξ + 1 → ξ + 1 < Θ → γ ≤ (T.model ξ).height → (T.model ξ).extenderAt γ ≠ ∅ →
      (∀ η < ξ, T.extenderLength η < γ) →
      ∃ T' : IterationTree.{u}, T'.IsNormalMaximal k M₀ ∧
        T'.length = ξ + 2 ∧ T'.restrict (ξ + 1) = T ∧ T'.extenderLength ξ = γ) ∧
    ∀ (T : IterationTree.{u}) (lam : Ordinal.{u}),
      T.IsNormalMaximal k M₀ → T.IsPlayedAccordingTo strat →
      Order.IsSuccLimit lam → T.length = lam → lam < Θ →
      ∃ T' : IterationTree.{u}, T'.IsNormalMaximal k M₀ ∧
        T'.length = lam + 1 ∧ T'.restrict lam = T ∧
        {ξ : Ordinal.{u} | (ξ, lam) ∈ T'.treeOrder} = strat T

/-- Unfolding equivalence for `PaperLib.ZFSet.Premouse.IsWinningIterationStrategy`. -/
theorem isWinningIterationStrategy_iff {M₀ : Premouse.{u}} {Θ : Ordinal.{u}}
    {strat : IterationStrategy.{u}} :
    IsWinningIterationStrategy M₀ Θ strat ↔
      M₀.IsPremouse ∧
      ∀ (k : ℕ), M₀.IsKSound k →
        (∀ (T : IterationTree.{u}) (ξ γ : Ordinal.{u}),
          T.IsNormalMaximal k M₀ → T.IsPlayedAccordingTo strat →
          T.length = ξ + 1 → ξ + 1 < Θ → γ ≤ (T.model ξ).height →
          (T.model ξ).extenderAt γ ≠ ∅ → (∀ η < ξ, T.extenderLength η < γ) →
          ∃ T' : IterationTree.{u}, T'.IsNormalMaximal k M₀ ∧
            T'.length = ξ + 2 ∧ T'.restrict (ξ + 1) = T ∧ T'.extenderLength ξ = γ) ∧
        ∀ (T : IterationTree.{u}) (lam : Ordinal.{u}),
          T.IsNormalMaximal k M₀ → T.IsPlayedAccordingTo strat →
          Order.IsSuccLimit lam → T.length = lam → lam < Θ →
          ∃ T' : IterationTree.{u}, T'.IsNormalMaximal k M₀ ∧
            T'.length = lam + 1 ∧ T'.restrict lam = T ∧
            {ξ : Ordinal.{u} | (ξ, lam) ∈ T'.treeOrder} = strat T := by rfl

/-- $(\omega, \Theta)$-iterability of a premouse `M₀`. -/
def IsIterable (M₀ : Premouse.{u}) (Θ : Ordinal.{u}) : Prop :=
  ∃ strat : IterationStrategy.{u}, IsWinningIterationStrategy M₀ Θ strat

/-- Definitional equality for `PaperLib.ZFSet.Premouse.IsIterable`. -/
theorem isIterable_def (M₀ : Premouse.{u}) (Θ : Ordinal.{u}) :
    IsIterable M₀ Θ = (∃ strat : IterationStrategy.{u}, IsWinningIterationStrategy M₀ Θ strat) :=
  by rfl

/-- Equivalence characterization for `PaperLib.ZFSet.Premouse.IsIterable`. -/
@[grind =] theorem isIterable_iff {M₀ : Premouse.{u}} {Θ : Ordinal.{u}} :
    IsIterable M₀ Θ ↔ ∃ strat : IterationStrategy.{u}, IsWinningIterationStrategy M₀ Θ strat :=
  by rfl

/-- Mitchell–Steel mouse: an $(\omega, \omega_1 + 1)$-iterable premouse. -/
def IsMouse (M₀ : Premouse.{u}) : Prop :=
  IsIterable M₀ ((ℵ₁ : Cardinal.{u}).ord + 1)

/-- Definitional equality for `PaperLib.ZFSet.Premouse.IsMouse`. -/
theorem isMouse_def (M₀ : Premouse.{u}) :
    IsMouse M₀ = IsIterable M₀ ((ℵ₁ : Cardinal.{u}).ord + 1) := by rfl

/-- Equivalence characterization for `PaperLib.ZFSet.Premouse.IsMouse`. -/
@[grind =] theorem isMouse_iff {M₀ : Premouse.{u}} :
    IsMouse M₀ ↔ IsIterable M₀ ((ℵ₁ : Cardinal.{u}).ord + 1) := by rfl

/-- Antitonicity of `IsWinningIterationStrategy` in the iteration length bound. -/
theorem IsWinningIterationStrategy.mono {M₀ : Premouse.{u}} {Θ₁ Θ₂ : Ordinal.{u}}
    (hle : Θ₁ ≤ Θ₂) {strat : IterationStrategy.{u}}
    (h : IsWinningIterationStrategy M₀ Θ₂ strat) :
    IsWinningIterationStrategy M₀ Θ₁ strat :=
  let ⟨hm, hstrat⟩ := h
  ⟨hm, fun k hk ↦
    let ⟨hsucc, hlim⟩ := hstrat k hk
    ⟨fun T ξ γ hT hp hlen hlt ↦ hsucc T ξ γ hT hp hlen (hlt.trans_le hle),
     fun T lam hT hp hlimT hlen hlt ↦ hlim T lam hT hp hlimT hlen (hlt.trans_le hle)⟩⟩

/-- Antitonicity of `IsIterable` in the iteration length bound. -/
theorem IsIterable.mono {M₀ : Premouse.{u}} {Θ₁ Θ₂ : Ordinal.{u}} (hle : Θ₁ ≤ Θ₂)
    (h : IsIterable M₀ Θ₂) : IsIterable M₀ Θ₁ :=
  let ⟨strat, hstrat⟩ := h; ⟨strat, hstrat.mono hle⟩

private lemma length_eq_one_of_isNormalMaximal_passive {k : ℕ} {α : Ordinal.{u}}
    {T : IterationTree.{u}}
    (hT : T.IsNormalMaximal k (_root_.ZFSet.Premouse.passive.{u} α)) : T.length = 1 := by
  have hge1 : 1 ≤ T.length :=
    le_of_not_gt fun hlt ↦ lt_irrefl 0 (Order.lt_one_iff.mp hlt ▸ hT.length_pos)
  refine le_antisymm ?_ hge1
  by_contra! hgt
  obtain ⟨_, _, hstep⟩ := hT.exists_steps
  have hne := (hstep 0 (by rw [zero_add]; exact hgt)).extenderAt_ne_empty
  rw [hT.model_zero, _root_.ZFSet.Premouse.passive_extenderAt] at hne
  exact hne rfl

/-- Base case (under standard Lean axioms): the empty-branch strategy wins on passive $J_1$ for
every length $\Theta$. -/
@[simp] theorem isWinningIterationStrategy_passive_one (Θ : Ordinal.{u}) :
    IsWinningIterationStrategy (_root_.ZFSet.Premouse.passive.{u} 1) Θ (fun _ ↦ ∅) := by
  refine ⟨_root_.ZFSet.Premouse.isPremouse_passive_one, fun k _ ↦
    ⟨fun T ξ γ hT _ hlen _ _ hne _ ↦ ?_, fun T lam hT _ hlim hlen _ ↦ ?_⟩⟩
  · have hlen1 := length_eq_one_of_isNormalMaximal_passive hT
    have hξ0 : ξ = 0 := by
      have h1 : Order.succ ξ = Order.succ (0 : Ordinal.{u}) := by
        rw [Order.succ_eq_add_one, Order.succ_eq_add_one, zero_add]
        exact hlen.symm.trans hlen1
      exact Order.succ_injective h1
    subst hξ0
    rw [hT.model_zero, _root_.ZFSet.Premouse.passive_extenderAt] at hne
    exact (hne rfl).elim
  · have hlam1 : lam = 1 := hlen.symm.trans (length_eq_one_of_isNormalMaximal_passive hT)
    have hlt := (hlam1 ▸ hlim).succ_lt zero_lt_one
    rw [Order.succ_eq_add_one, zero_add] at hlt
    exact (lt_irrefl (1 : Ordinal.{u}) hlt).elim

/-- Base case (under standard Lean axioms): passive $J_1$ is $(\omega, \Theta)$-iterable for every
ordinal $\Theta$. -/
theorem isIterable_passive_one (Θ : Ordinal.{u}) :
    IsIterable (_root_.ZFSet.Premouse.passive.{u} 1) Θ :=
  ⟨fun _ ↦ ∅, isWinningIterationStrategy_passive_one Θ⟩

/-- Base case (under standard Lean axioms): passive $J_1$ is a mouse. -/
theorem isMouse_passive_one : IsMouse (_root_.ZFSet.Premouse.passive.{u} 1) :=
  isIterable_passive_one _

/-- Terminal non-dropping branch predicate for comparison trees. -/
def HasTerminalNonDroppingBranch (k : ℕ) (θ : Ordinal.{u}) (M : Premouse.{u})
    (T : IterationTree.{u}) (ξ : Ordinal.{u}) (MInf : Premouse.{u}) : Prop :=
  T.length = ξ + 1 ∧ ξ + 1 < θ ∧ T.model ξ = MInf ∧ T.HasNoDropAlong ξ ∧
  _root_.ZFSet.Premouse.IsFineStructuralEmbedding k M MInf (T.branchEmbedding 0 ξ)

/-- Unfolding equivalence for `PaperLib.ZFSet.Premouse.HasTerminalNonDroppingBranch`. -/
theorem hasTerminalNonDroppingBranch_iff {k : ℕ} {θ : Ordinal.{u}} {M : Premouse.{u}}
    {T : IterationTree.{u}} {ξ : Ordinal.{u}} {MInf : Premouse.{u}} :
    HasTerminalNonDroppingBranch k θ M T ξ MInf ↔
      T.length = ξ + 1 ∧ ξ + 1 < θ ∧ T.model ξ = MInf ∧ T.HasNoDropAlong ξ ∧
      _root_.ZFSet.Premouse.IsFineStructuralEmbedding k M MInf (T.branchEmbedding 0 ξ) := by rfl

/-- Base case (under standard Lean axioms): the trivial length-$1$ tree on `M` has a terminal
non-dropping branch whenever `1 < θ`. -/
theorem hasTerminalNonDroppingBranch_trivial {k : ℕ} {θ : Ordinal.{u}} (hθ : 1 < θ)
    (M : Premouse.{u}) :
    HasTerminalNonDroppingBranch k θ M (IterationTree.trivial k M) 0 M := by
  refine ⟨by rw [IterationTree.trivial_length, zero_add],
    by rw [zero_add]; exact hθ,
    IterationTree.trivial_model_zero k M,
    ⟨zero_lt_one, .inl rfl, fun _ _ _ h ↦ h.elim, fun η h0 _ ↦ ?_, ?_⟩, ?_⟩
  · rcases h0 with rfl | h
    · rfl
    · exact h.elim
  · rw [IterationTree.trivial_degree_zero, IterationTree.trivial_model_zero,
      IterationTree.trivial_branchEmbedding_zero_zero]
    exact _root_.ZFSet.Premouse.isFineStructuralEmbedding_id k M
  · rw [IterationTree.trivial_branchEmbedding_zero_zero]
    exact _root_.ZFSet.Premouse.isFineStructuralEmbedding_id k M

/-- Sharpness witness: the length-$0$ tree has no terminal non-dropping branch. -/
theorem not_hasTerminalNonDroppingBranch_zero (k : ℕ) (θ : Ordinal.{u}) (M : Premouse.{u})
    (ξ : Ordinal.{u}) (MInf : Premouse.{u}) :
    ¬ HasTerminalNonDroppingBranch k θ M IterationTree.zero.{u} ξ MInf := fun ⟨hlen, _⟩ ↦
  ((zero_le : (0 : Ordinal.{u}) ≤ ξ).trans_lt (lt_add_one ξ)).ne'
    (hlen.symm.trans IterationTree.zero_length)

/-- **Reflexive Base Case of Comparison** (under standard Lean axioms): every $k$-sound premouse
$\mathcal{M}$ compares with itself via trivial length-$1$ iteration trees played according to any
iteration strategies $\Sigma_1, \Sigma_2$. -/
theorem exists_comparison_trees_self {k : ℕ} {θ : Ordinal.{u}} (hθ : 1 < θ)
    {M : Premouse.{u}} (hM : M.IsKSound k) (strat₁ strat₂ : IterationStrategy.{u}) :
    ∃ (T U : IterationTree.{u}) (ξ η : Ordinal.{u}) (MInf NInf : Premouse.{u}),
      T.IsNormalMaximal k M ∧ T.IsPlayedAccordingTo strat₁ ∧
      T.length = ξ + 1 ∧ ξ + 1 < θ ∧ T.model ξ = MInf ∧
      U.IsNormalMaximal k M ∧ U.IsPlayedAccordingTo strat₂ ∧
      U.length = η + 1 ∧ η + 1 < θ ∧ U.model η = NInf ∧
      ((MInf.IsInitialSegment NInf ∧ T.HasNoDropAlong ξ ∧
          _root_.ZFSet.Premouse.IsFineStructuralEmbedding k M MInf (T.branchEmbedding 0 ξ)) ∨
        (NInf.IsInitialSegment MInf ∧ U.HasNoDropAlong η ∧
          _root_.ZFSet.Premouse.IsFineStructuralEmbedding k M NInf (U.branchEmbedding 0 η))) := by
  have htriv := IterationTree.isNormalMaximal_trivial hM
  obtain ⟨hlen, hlt, hmod, hnodrop, hemb⟩ :=
    hasTerminalNonDroppingBranch_trivial (k := k) hθ M
  exact ⟨IterationTree.trivial k M, IterationTree.trivial k M, 0, 0, M, M,
    htriv, IterationTree.isPlayedAccordingTo_trivial k M strat₁, hlen, hlt, hmod,
    htriv, IterationTree.isPlayedAccordingTo_trivial k M strat₂, hlen, hlt, hmod,
    .inl ⟨.inr (.inr rfl), hnodrop, hemb⟩⟩

end Premouse

end PaperLib.ZFSet
