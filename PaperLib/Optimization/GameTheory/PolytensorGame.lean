module

public import CslibFrontier.GameTheory.Congestion.Basic
public import PaperLib.Optimization.GameTheory.WellSupportedNash

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polytensor Identical-Interest Games and Congestion Embeddings

This module develops hypergraphical (polytensor) strategic-form games, local and global
identical-interest polytensor games, bounded-arity hyperedge families, and their bidirectional
embedding with `Cslib.GameTheory.CongestionGame` (Rosenthal congestion games).

## Main definitions

- `PaperLib.GameTheory.polytensorGame`: general local hypergraphical `PayoffGame` over a
  hyperedge family `E : Finset (Finset ι)`.
- `PaperLib.GameTheory.localIdenticalPolytensorGame`,
  `PaperLib.GameTheory.globalIdenticalPolytensorGame`,
  `PaperLib.GameTheory.totalPolytensorPotential`: local/global identical-interest polytensor
  games and their shared exact potential.
- `PaperLib.GameTheory.IsBoundedArity`: hyperedge arity bound `∀ S ∈ E, S.card ≤ c`.
- `PaperLib.GameTheory.PolytensorFacility`,
  `PaperLib.GameTheory.polytensorCongestionGame`: canonical congestion-game embedding of a
  local identical-interest polytensor game.
- `PaperLib.GameTheory.congestionHyperedges`,
  `PaperLib.GameTheory.congestionTensorWeight`: bounded-user converse embedding from a
  congestion game into a local identical-interest polytensor game.

## Main results

- `PaperLib.GameTheory.isExactPotential_localIdenticalPolytensor`: exact potential theorem for
  local identical-interest polytensor games.
- `PaperLib.GameTheory.isPayoffApproxMixedNash_localIdenticalPolytensor_iff_global`,
  `PaperLib.GameTheory.isPayoffWellSupportedApproxNash_localIdenticalPolytensor_iff_global`:
  strategic equivalence between local and global identical-interest polytensor games.
- `PaperLib.GameTheory.payoff_polytensorCongestionGame_eq`,
  `PaperLib.GameTheory.isPayoffApproxMixedNash_polytensorCongestion_iff`,
  `PaperLib.GameTheory.isPayoffWellSupportedApproxNash_polytensorCongestion_iff`: exact payoff
  and equilibrium equivalence with the canonical congestion embedding.
- `PaperLib.GameTheory.exists_isBoundedArity_localIdenticalPolytensor_of_congestion`: every
  finite congestion game with at most `c` potential users per resource is a `c`-bounded-arity
  local identical-interest polytensor game.

## References

- Y. Babichenko and A. Rubinstein, *Settling the Complexity of Nash Equilibrium in Congestion
  Games*, SIAM Journal on Computing, 2026, doi:10.1137/21m1430042.
- C. H. Papadimitriou and T. Roughgarden, *Computing Correlated Equilibria in Multi-Player
  Games*, Journal of the ACM 55(3), 2008, doi:10.1145/1379759.1379762.
- R. W. Rosenthal, *A Class of Games Possessing Pure-Strategy Nash Equilibria*, International
  Journal of Game Theory 2(1), 65–67, 1973, doi:10.1007/BF01737559.
-/

public section

namespace PaperLib.GameTheory

open Finset Function Cslib.GameTheory

/-! ### 1. Hypergraphical polytensor games and bounded arity -/

section PolytensorDefs

variable {ι : Type*} {A : ι → Type*}

/-- General local hypergraphical (polytensor) payoff game over hyperedge family
`E : Finset (Finset ι)` and local payoffs `u : ι → ∀ S : Finset ι, (∀ j : S, A j) → ℝ`. -/
@[expose]
def polytensorGame [DecidableEq ι] (E : Finset (Finset ι))
    (u : ι → ∀ S : Finset ι, (∀ j : S, A j) → ℝ) : PayoffGame ι A where
  payoff i a := ∑ S ∈ E with i ∈ S, u i S (fun j : S ↦ a j)

/-- Pointwise payoff evaluation of `polytensorGame`. -/
theorem polytensorGame_payoff [DecidableEq ι] (E : Finset (Finset ι))
    (u : ι → ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (i : ι) (a : ∀ j, A j) :
    (polytensorGame E u).payoff i a = ∑ S ∈ E with i ∈ S, u i S (fun j : S ↦ a j) := rfl

/-- Local identical-interest polytensor game: each player `i` receives the sum of shared hyperedge
utilities `w S` across all hyperedges `S ∈ E` containing `i`. -/
@[expose]
def localIdenticalPolytensorGame [DecidableEq ι] (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) : PayoffGame ι A :=
  polytensorGame E (fun _ ↦ w)

/-- Pointwise payoff evaluation of `localIdenticalPolytensorGame`. -/
theorem localIdenticalPolytensorGame_payoff [DecidableEq ι] (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (i : ι) (a : ∀ j, A j) :
    (localIdenticalPolytensorGame E w).payoff i a =
      ∑ S ∈ E with i ∈ S, w S (fun j : S ↦ a j) := rfl

/-- Total identical-interest polytensor potential $\Phi(a) = \sum_{S \in E} w_S(a_S)$. -/
@[expose]
def totalPolytensorPotential (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (a : ∀ j, A j) : ℝ :=
  ∑ S ∈ E, w S (fun j : S ↦ a j)

/-- Sum formula for `totalPolytensorPotential`. -/
theorem totalPolytensorPotential_eq_sum (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (a : ∀ j, A j) :
    totalPolytensorPotential E w a = ∑ S ∈ E, w S (fun j : S ↦ a j) := rfl

/-- Global identical-interest polytensor game: every player receives the sum of all hyperedge
utilities in `E`. -/
@[expose]
def globalIdenticalPolytensorGame (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) : PayoffGame ι A where
  payoff _ a := totalPolytensorPotential E w a

/-- Pointwise payoff evaluation of `globalIdenticalPolytensorGame`. -/
theorem globalIdenticalPolytensorGame_payoff (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (i : ι) (a : ∀ j, A j) :
    (globalIdenticalPolytensorGame E w).payoff i a = totalPolytensorPotential E w a := rfl

/-- Hyperedge family `E : Finset (Finset ι)` has bounded arity `c` (`c`-polytensor) if every
hyperedge `S ∈ E` satisfies `S.card ≤ c`. -/
def IsBoundedArity (c : ℕ) (E : Finset (Finset ι)) : Prop :=
  ∀ S ∈ E, S.card ≤ c

theorem isBoundedArity_iff {c : ℕ} {E : Finset (Finset ι)} :
    IsBoundedArity c E ↔ ∀ S ∈ E, S.card ≤ c := Iff.rfl

/-- Monotonicity of `IsBoundedArity` in the arity bound `c`. -/
@[gcongr]
theorem IsBoundedArity.mono {c d : ℕ} {E : Finset (Finset ι)} (h : IsBoundedArity c E)
    (hcd : c ≤ d) : IsBoundedArity d E :=
  fun S hS ↦ (h S hS).trans hcd

/-- Hereditary closure of `IsBoundedArity` under hyperedge subsets. -/
theorem IsBoundedArity.subset {c : ℕ} {E E' : Finset (Finset ι)} (h : IsBoundedArity c E)
    (hsub : E' ⊆ E) : IsBoundedArity c E' :=
  fun S hS ↦ h S (hsub hS)

end PolytensorDefs

/-! ### 2. Exact potentiality and strategic equivalence (local vs. global) -/

section PotentialEquivalence

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

private lemma restrict_update_eq_of_notMem {S : Finset ι} {a : ∀ j, A j} {i : ι} (hi : i ∉ S)
    (y : A i) : (fun j : S ↦ update a i y j) = fun j : S ↦ a j := by
  funext j; exact update_of_ne (ne_of_mem_of_not_mem j.2 hi) y a

/-- Unilateral update invariance of the non-incident interaction sum separating global and local
identical-interest polytensor payoffs. -/
theorem global_sub_localIdenticalPolytensor_update (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (a : ∀ j, A j) (i : ι) (y : A i) :
    (globalIdenticalPolytensorGame E w).payoff i (update a i y) -
        (localIdenticalPolytensorGame E w).payoff i (update a i y) =
      (globalIdenticalPolytensorGame E w).payoff i a -
        (localIdenticalPolytensorGame E w).payoff i a := by
  have hdiff (x : ∀ j, A j) :
      (globalIdenticalPolytensorGame E w).payoff i x -
          (localIdenticalPolytensorGame E w).payoff i x =
        ∑ S ∈ E with i ∉ S, w S (fun j : S ↦ x j) := by
    rw [globalIdenticalPolytensorGame_payoff, totalPolytensorPotential,
      localIdenticalPolytensorGame_payoff, sum_filter, sum_filter, ← sum_sub_distrib]
    exact sum_congr rfl fun S _ ↦ by by_cases hi : i ∈ S <;> simp [hi]
  rw [hdiff, hdiff]
  exact sum_congr rfl fun S hS ↦ by
    rw [restrict_update_eq_of_notMem (mem_filter.mp hS).2 y]

/-- Player `i`'s unilateral payoff difference in the local identical-interest polytensor game
equals that in the global identical-interest game. -/
theorem localIdenticalPolytensor_update_sub_eq (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (a : ∀ j, A j) (i : ι) (y : A i) :
    (localIdenticalPolytensorGame E w).payoff i (update a i y) -
        (localIdenticalPolytensorGame E w).payoff i a =
      (globalIdenticalPolytensorGame E w).payoff i (update a i y) -
        (globalIdenticalPolytensorGame E w).payoff i a := by
  linarith [global_sub_localIdenticalPolytensor_update E w a i y]

/-- **Exact potential theorem**: `-totalPolytensorPotential E w` is an exact cost potential for
`(localIdenticalPolytensorGame E w).toCostGame`. -/
theorem isExactPotential_localIdenticalPolytensor (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) :
    (localIdenticalPolytensorGame E w).toCostGame.IsExactPotential
      (fun a ↦ -totalPolytensorPotential E w a) := by
  intro a i y
  simp only [PayoffGame.toCostGame_cost]
  have h := localIdenticalPolytensor_update_sub_eq E w a i y
  simp only [globalIdenticalPolytensorGame_payoff] at h
  linarith

/-- Pure-strategy Nash equilibrium equivalence between local and global identical-interest
polytensor games. -/
theorem isPureNash_localIdenticalPolytensor_iff_global (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (a : ∀ j, A j) :
    (localIdenticalPolytensorGame E w).IsPureNash a ↔
      (globalIdenticalPolytensorGame E w).IsPureNash a := by
  refine forall₂_congr fun i y ↦ ?_
  have heq := localIdenticalPolytensor_update_sub_eq E w a i y
  constructor <;> intro h <;> linarith

section MixedEquivalence

variable [Fintype ι] [∀ j, Fintype (A j)]

/-- Mixed deviation-payoff difference equality between local and global identical-interest
polytensor games. -/
theorem deviationPayoff_localIdenticalPolytensor_sub_eq (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (p : ∀ j, A j → ℝ) (i : ι) (a b : A i) :
    deviationPayoff (localIdenticalPolytensorGame E w) p i b -
        deviationPayoff (localIdenticalPolytensorGame E w) p i a =
      deviationPayoff (globalIdenticalPolytensorGame E w) p i b -
        deviationPayoff (globalIdenticalPolytensorGame E w) p i a := by
  simp only [deviationPayoff_eq_sum, ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun s _ ↦ congrArg (productWeight p s * ·) ?_
  have h := localIdenticalPolytensor_update_sub_eq E w (update s i a) i b
  simpa only [update_idem] using h

/-- Mixed expected-payoff unilateral difference equality between local and global
identical-interest polytensor games. -/
theorem deviationPayoff_sub_expectedPayoff_localIdenticalPolytensor (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) {p : ∀ j, A j → ℝ} (i : ι)
    (hp : IsMixedStrategy (p i)) (b : A i) :
    deviationPayoff (localIdenticalPolytensorGame E w) p i b -
        expectedPayoff (localIdenticalPolytensorGame E w) p i =
      deviationPayoff (globalIdenticalPolytensorGame E w) p i b -
        expectedPayoff (globalIdenticalPolytensorGame E w) p i := by
  have hexp (G : PayoffGame ι A) :
      expectedPayoff G p i = ∑ a : A i, p i a * deviationPayoff G p i a := by
    have h := G.toCostGame.sum_mul_deviationCost_eq_expectedCost p hp.sum_eq_one
    simp only [expectedCost_toCostGame, deviationCost_toCostGame, mul_neg, sum_neg_distrib,
      neg_inj] at h
    exact h.symm
  have hconst (G : PayoffGame ι A) :
      deviationPayoff G p i b = ∑ a : A i, p i a * deviationPayoff G p i b := by
    rw [← sum_mul, hp.sum_eq_one, one_mul]
  rw [hexp, hexp, hconst (localIdenticalPolytensorGame E w),
    hconst (globalIdenticalPolytensorGame E w), ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← mul_sub, ← mul_sub, deviationPayoff_localIdenticalPolytensor_sub_eq]

/-- Mixed Nash equilibrium equivalence between local and global identical-interest polytensor
games. -/
theorem isMixedNash_localIdenticalPolytensor_iff_global (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (p : ∀ j, A j → ℝ) :
    (localIdenticalPolytensorGame E w).toCostGame.IsMixedNash p ↔
      (globalIdenticalPolytensorGame E w).toCostGame.IsMixedNash p := by
  refine and_congr_right fun hp ↦ forall₂_congr fun i b ↦ ?_
  simp only [expectedCost_toCostGame, deviationCost_toCostGame]
  have heq := deviationPayoff_sub_expectedPayoff_localIdenticalPolytensor E w i (hp i) b
  constructor <;> intro h <;> linarith

/-- Approximate mixed Nash equilibrium equivalence between local and global identical-interest
polytensor games. -/
theorem isPayoffApproxMixedNash_localIdenticalPolytensor_iff_global (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (ε : ℝ) (p : ∀ j, A j → ℝ) :
    IsPayoffApproxMixedNash (localIdenticalPolytensorGame E w) ε p ↔
      IsPayoffApproxMixedNash (globalIdenticalPolytensorGame E w) ε p := by
  rw [isPayoffApproxMixedNash_iff_toCostGame, isPayoffApproxMixedNash_iff_toCostGame]
  refine and_congr_right fun hp ↦ forall₂_congr fun i b ↦ ?_
  simp only [expectedCost_toCostGame, deviationCost_toCostGame]
  have heq := deviationPayoff_sub_expectedPayoff_localIdenticalPolytensor E w i (hp i) b
  constructor <;> intro h <;> linarith

/-- Well-supported approximate Nash equilibrium equivalence between local and global
identical-interest polytensor games. -/
theorem isPayoffWellSupportedApproxNash_localIdenticalPolytensor_iff_global (E : Finset (Finset ι))
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (ε : ℝ) (p : ∀ j, A j → ℝ) :
    IsPayoffWellSupportedApproxNash (localIdenticalPolytensorGame E w) ε p ↔
      IsPayoffWellSupportedApproxNash (globalIdenticalPolytensorGame E w) ε p := by
  rw [isPayoffWellSupportedApproxNash_iff_toCostGame,
    isPayoffWellSupportedApproxNash_iff_toCostGame,
    isWellSupportedApproxNash_iff, isWellSupportedApproxNash_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun i a b ↦ imp_congr_right fun _ ↦ ?_
  simp only [deviationCost_toCostGame]
  have heq := deviationPayoff_localIdenticalPolytensor_sub_eq E w p i a b
  constructor <;> intro h <;> linarith

end MixedEquivalence

end PotentialEquivalence

/-! ### 3. Canonical congestion embedding and bounded-user converse -/

section CongestionEmbedding

variable {ι : Type*} {E : Finset (Finset ι)} {A : ι → Type*}

/-- Facility in the canonical congestion embedding of a polytensor game: a hyperedge `edge ∈ E`
paired with a local action profile `profile : ∀ j : edge.1, A j`. -/
structure PolytensorFacility {ι : Type*} (E : Finset (Finset ι)) (A : ι → Type*) where
  /-- The underlying player interaction hyperedge `S ∈ E`. -/
  edge : E
  /-- The local action profile assigned to the players in `edge`. -/
  profile : ∀ j : edge.1, A j

/-- Extensionality for `PolytensorFacility`. -/
@[ext]
theorem PolytensorFacility.ext {f g : PolytensorFacility E A} (hedge : f.edge = g.edge)
    (hprof : ∀ (j : ι) (hf : j ∈ f.edge.1) (hg : j ∈ g.edge.1),
      f.profile ⟨j, hf⟩ = g.profile ⟨j, hg⟩) : f = g := by
  rcases f with ⟨ef, pf⟩; rcases g with ⟨eg, pg⟩
  dsimp only at hedge hprof; subst hedge
  congr 1; funext j; exact hprof j.1 j.2 j.2

/-- Explicit equivalence between `PolytensorFacility E A` and `Σ S : E, (∀ j : S.1, A j)`. -/
@[expose, simps]
def polytensorFacilityEquivSigma (E : Finset (Finset ι)) (A : ι → Type*) :
    PolytensorFacility E A ≃ Σ S : E, (∀ j : S.1, A j) where
  toFun f := ⟨f.edge, f.profile⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqPolytensorFacility [DecidableEq ι] (E : Finset (Finset ι))
    (A : ι → Type*) [∀ i, DecidableEq (A i)] : DecidableEq (PolytensorFacility E A) :=
  Equiv.decidableEq (polytensorFacilityEquivSigma E A)

instance instFintypePolytensorFacility [DecidableEq ι] (E : Finset (Finset ι)) (A : ι → Type*)
    [∀ i, Fintype (A i)] : Fintype (PolytensorFacility E A) :=
  Fintype.ofEquiv (Σ S : E, (∀ j : S.1, A j)) (polytensorFacilityEquivSigma E A).symm

/-- Canonical `Cslib.GameTheory.CongestionGame` embedding of a local identical-interest
polytensor game (cost-minimization form with negated hyperedge utilities `-w S x`). -/
def polytensorCongestionGame [DecidableEq ι] (E : Finset (Finset ι)) (A : ι → Type*)
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) :
    CongestionGame ι A (PolytensorFacility E A) where
  resources i b :=
    Finset.univ.filter fun f ↦ if hi : i ∈ f.edge.1 then f.profile ⟨i, hi⟩ = b else False
  latency f k := if k = f.edge.1.card then -w f.edge.1 f.profile else 0

variable [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Membership characterization for resources in `polytensorCongestionGame`. -/
theorem mem_polytensorCongestionGame_resources_iff
    {w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ} {i : ι} {b : A i}
    {f : PolytensorFacility E A} :
    f ∈ (polytensorCongestionGame E A w).resources i b ↔
      ∃ hi : i ∈ f.edge.1, f.profile ⟨i, hi⟩ = b := by
  simp only [polytensorCongestionGame, mem_filter, mem_univ, true_and]
  split_ifs with hi
  · exact ⟨fun h ↦ ⟨hi, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨h, _⟩ ↦ hi h⟩

variable [Fintype ι]

/-- The set of players who can potentially use facility `f` in `polytensorCongestionGame` is
exactly `f.edge.1`. -/
theorem polytensorCongestionGame_potentialUsers_eq (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ)
    (f : PolytensorFacility E A) :
    (Finset.univ.filter fun i ↦ ∃ b : A i, f ∈ (polytensorCongestionGame E A w).resources i b) =
      f.edge.1 := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_polytensorCongestionGame_resources_iff]
  exact ⟨fun ⟨_, hi, _⟩ ↦ hi, fun hi ↦ ⟨f.profile ⟨i, hi⟩, hi, rfl⟩⟩

/-- In a `c`-bounded-arity polytensor game, every facility in `polytensorCongestionGame` has at
most `c` potential users. -/
theorem polytensorCongestionGame_potentialUsers_card_le {c : ℕ}
    (hE : IsBoundedArity c E) (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ)
    (f : PolytensorFacility E A) :
    (Finset.univ.filter fun i ↦
      ∃ b : A i, f ∈ (polytensorCongestionGame E A w).resources i b).card ≤ c := by
  rw [polytensorCongestionGame_potentialUsers_eq]; exact hE f.edge.1 f.edge.2

/-- Facility `f` reaches full load `f.edge.1.card` under profile `a` iff `f.profile` matches `a` on
`f.edge.1`. -/
theorem load_polytensorCongestionGame_eq_card_iff (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ)
    (a : ∀ j, A j) (f : PolytensorFacility E A) :
    (polytensorCongestionGame E A w).load a f = f.edge.1.card ↔
      f.profile = fun j : f.edge.1 ↦ a j := by
  have hsub : (Finset.univ.filter fun j ↦
      f ∈ (polytensorCongestionGame E A w).resources j (a j)) ⊆ f.edge.1 :=
    fun j hj ↦ (mem_polytensorCongestionGame_resources_iff.mp (mem_filter.mp hj).2).1
  rw [CongestionGame.load]
  constructor
  · intro hcard
    have heq := eq_of_subset_of_card_le hsub (by omega)
    funext j
    have hj : j.1 ∈ Finset.univ.filter fun k ↦
        f ∈ (polytensorCongestionGame E A w).resources k (a k) := heq.symm ▸ j.2
    obtain ⟨_, hp⟩ := mem_polytensorCongestionGame_resources_iff.mp (mem_filter.mp hj).2
    exact hp
  · intro hprof
    have heq : (Finset.univ.filter fun j ↦
        f ∈ (polytensorCongestionGame E A w).resources j (a j)) = f.edge.1 := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_polytensorCongestionGame_resources_iff]
      exact ⟨fun ⟨hj, _⟩ ↦ hj, fun hj ↦ ⟨hj, by rw [hprof]⟩⟩
    rw [heq]

/-- **Exact cost-game identity**: `(polytensorCongestionGame E A w).toCostGame` agrees identically
with `(localIdenticalPolytensorGame E w).toCostGame`. -/
theorem toCostGame_polytensorCongestionGame (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) :
    (polytensorCongestionGame E A w).toCostGame =
      (localIdenticalPolytensorGame E w).toCostGame := by
  have hcost : ∀ i a, (polytensorCongestionGame E A w).toCostGame.cost i a =
      (localIdenticalPolytensorGame E w).toCostGame.cost i a := by
    intro i a
    rw [CongestionGame.toCostGame_cost, PayoffGame.toCostGame_cost,
      localIdenticalPolytensorGame_payoff, ← sum_neg_distrib]
    have hsum_active :
        ∑ f ∈ (polytensorCongestionGame E A w).resources i (a i),
            (polytensorCongestionGame E A w).latency f
              ((polytensorCongestionGame E A w).load a f) =
          ∑ f ∈ (polytensorCongestionGame E A w).resources i (a i) with
              f.profile = fun j : f.edge.1 ↦ a j, -w f.edge.1 f.profile := by
      rw [sum_filter]
      refine sum_congr rfl fun f _ ↦ ?_
      change (if (polytensorCongestionGame E A w).load a f = f.edge.1.card
          then -w f.edge.1 f.profile else 0) = _
      simp only [load_polytensorCongestionGame_eq_card_iff]
    rw [hsum_active]
    symm
    refine sum_bij (fun S hS ↦ ⟨⟨S, (mem_filter.mp hS).1⟩, fun j ↦ a j⟩) ?_ ?_ ?_ ?_
    · intro S hS
      refine mem_filter.mpr ⟨mem_polytensorCongestionGame_resources_iff.mpr
        ⟨(mem_filter.mp hS).2, rfl⟩, rfl⟩
    · intro S₁ _ S₂ _ heq
      exact congrArg (fun f : PolytensorFacility E A ↦ f.edge.1) heq
    · intro f hf
      obtain ⟨hres, hprof⟩ := mem_filter.mp hf
      obtain ⟨hi, _⟩ := mem_polytensorCongestionGame_resources_iff.mp hres
      refine ⟨f.edge.1, mem_filter.mpr ⟨f.edge.2, hi⟩, ?_⟩
      exact PolytensorFacility.ext rfl fun j hj _ ↦ (congrFun hprof ⟨j, hj⟩).symm
    · intro S _; rfl
  cases h1 : (polytensorCongestionGame E A w).toCostGame
  cases h2 : (localIdenticalPolytensorGame E w).toCostGame
  congr 1
  funext i a
  have := hcost i a
  rw [h1, h2] at this
  exact this

/-- Pure Nash equilibrium equivalence between a local identical-interest polytensor game and its
canonical congestion embedding. -/
theorem isPureNash_polytensorCongestion_iff (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ)
    (a : ∀ j, A j) :
    (polytensorCongestionGame E A w).toCostGame.IsPureNash a ↔
      (localIdenticalPolytensorGame E w).IsPureNash a := by
  rw [toCostGame_polytensorCongestionGame, PayoffGame.isPureNash_toCostGame_iff]

/-- Mixed Nash equilibrium equivalence between a local identical-interest polytensor game and its
canonical congestion embedding. -/
theorem isMixedNash_polytensorCongestion_iff (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ)
    (p : ∀ j, A j → ℝ) :
    (polytensorCongestionGame E A w).toCostGame.IsMixedNash p ↔
      (localIdenticalPolytensorGame E w).toCostGame.IsMixedNash p := by
  rw [toCostGame_polytensorCongestionGame]

/-- Approximate mixed Nash equilibrium equivalence between a local identical-interest polytensor
game and its canonical congestion embedding. -/
theorem isPayoffApproxMixedNash_polytensorCongestion_iff (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ)
    (ε : ℝ) (p : ∀ j, A j → ℝ) :
    (polytensorCongestionGame E A w).toCostGame.IsApproxMixedNash ε p ↔
      IsPayoffApproxMixedNash (localIdenticalPolytensorGame E w) ε p := by
  rw [toCostGame_polytensorCongestionGame, isPayoffApproxMixedNash_iff_toCostGame]

/-- Well-supported approximate Nash equilibrium equivalence between a local identical-interest
polytensor game and its canonical congestion embedding. -/
theorem isPayoffWellSupportedApproxNash_polytensorCongestion_iff
    (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ) (ε : ℝ) (p : ∀ j, A j → ℝ) :
    IsWellSupportedApproxNash (polytensorCongestionGame E A w).toCostGame ε p ↔
      IsPayoffWellSupportedApproxNash (localIdenticalPolytensorGame E w) ε p := by
  rw [toCostGame_polytensorCongestionGame, isPayoffWellSupportedApproxNash_iff_toCostGame]

end CongestionEmbedding

/-! ### 4. Bounded-user converse: congestion games as local identical-interest polytensor games -/

section BoundedUserConverse

variable {ι : Type*} {A : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq E]

/-- Potential users of resource `e` in a `CongestionGame`: all players having some action using `e`.
-/
noncomputable def congestionPotentialUsers (C : CongestionGame ι A E) (e : E) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ b : A i, e ∈ C.resources i b

/-- The hyperedge family induced by a congestion game, collecting each resource's potential-user
set. -/
noncomputable def congestionHyperedges [DecidableEq ι] [Fintype E] (C : CongestionGame ι A E) :
    Finset (Finset ι) :=
  Finset.univ.image (congestionPotentialUsers C)

/-- Local load of resource `e` induced by a restricted profile `x : ∀ j : S, A j` on `S`. -/
def congestionLocalLoad (C : CongestionGame ι A E) (e : E) (S : Finset ι)
    (x : ∀ j : S, A j) : ℕ :=
  (Finset.univ.filter fun j : S ↦ e ∈ C.resources j.1 (x j)).card

/-- Local Rosenthal-potential tensor weight on hyperedge `S` for a congestion game `C`. -/
noncomputable def congestionTensorWeight [DecidableEq ι] [Fintype E] (C : CongestionGame ι A E)
    (S : Finset ι) (x : ∀ j : S, A j) : ℝ :=
  ∑ e ∈ Finset.univ with congestionPotentialUsers C e = S,
    -∑ k ∈ Finset.range (congestionLocalLoad C e S x), C.latency e (k + 1)

/-- For any global profile `a`, the local load of `e` on `congestionPotentialUsers C e` agrees
with `C.load a e`. -/
theorem congestionLocalLoad_eq_load (C : CongestionGame ι A E) (e : E) (a : ∀ i, A i) :
    congestionLocalLoad C e (congestionPotentialUsers C e) (fun j ↦ a j) = C.load a e := by
  classical
  rw [congestionLocalLoad, CongestionGame.load]
  refine Finset.card_bij (fun (j : congestionPotentialUsers C e) _ ↦ j.1) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ j.1, (mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h; exact Subtype.ext h
  · intro i hi
    have huse : e ∈ C.resources i (a i) := (mem_filter.mp hi).2
    have hpot : i ∈ congestionPotentialUsers C e := by
      simp only [congestionPotentialUsers, mem_filter, mem_univ, true_and]
      exact ⟨a i, huse⟩
    exact ⟨⟨i, hpot⟩, mem_filter.mpr ⟨mem_univ _, huse⟩, rfl⟩

/-- The total polytensor potential of `(congestionHyperedges C, congestionTensorWeight C)` equals
`-C.rosenthalPotential`. -/
theorem totalPolytensorPotential_congestion_eq [DecidableEq ι] [Fintype E]
    (C : CongestionGame ι A E) (a : ∀ i, A i) :
    totalPolytensorPotential (congestionHyperedges C) (congestionTensorWeight C) a =
      -C.rosenthalPotential a := by
  rw [totalPolytensorPotential, CongestionGame.rosenthalPotential_def, ← sum_neg_distrib]
  simp only [congestionTensorWeight, congestionHyperedges]
  rw [← sum_fiberwise_of_maps_to (g := congestionPotentialUsers C)
    (fun e _ ↦ mem_image_of_mem _ (mem_univ e))]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun e he ↦ ?_
  have hS : congestionPotentialUsers C e = S := (mem_filter.mp he).2
  subst hS
  rw [congestionLocalLoad_eq_load]

/-- Unilateral payoff differences of `localIdenticalPolytensorGame (congestionHyperedges C)
(congestionTensorWeight C)` equal negated unilateral cost differences of `C.toCostGame`. -/
theorem localIdenticalPolytensor_congestion_update_sub_eq [DecidableEq ι] [Fintype E]
    (C : CongestionGame ι A E) (a : ∀ j, A j) (i : ι) (b : A i) :
    (localIdenticalPolytensorGame (congestionHyperedges C) (congestionTensorWeight C)).payoff i
        (update a i b) -
      (localIdenticalPolytensorGame (congestionHyperedges C) (congestionTensorWeight C)).payoff i
        a =
      -(C.toCostGame.cost i (update a i b) - C.toCostGame.cost i a) := by
  rw [localIdenticalPolytensor_update_sub_eq, globalIdenticalPolytensorGame_payoff,
    globalIdenticalPolytensorGame_payoff, totalPolytensorPotential_congestion_eq,
    totalPolytensorPotential_congestion_eq]
  have hpot := C.isExactPotential_rosenthalPotential a i b
  linarith

/-- **Bounded-user converse**: every finite congestion game `C` in which each resource has at most
`c` potential users is strategically equivalent (same pure Nash, mixed Nash, `ε`-Nash, and
well-supported `ε`-Nash equilibria) to a `c`-bounded-arity local identical-interest polytensor
game. -/
theorem exists_isBoundedArity_localIdenticalPolytensor_of_congestion [DecidableEq ι] [Finite E]
    [∀ j, Fintype (A j)] (C : CongestionGame ι A E) {c : ℕ}
    (hc : ∀ e : E, (congestionPotentialUsers C e).card ≤ c) :
    ∃ (E_hyp : Finset (Finset ι)) (w : ∀ S : Finset ι, (∀ j : S, A j) → ℝ),
      IsBoundedArity c E_hyp ∧
      (∀ a, (localIdenticalPolytensorGame E_hyp w).IsPureNash a ↔ C.toCostGame.IsPureNash a) ∧
      (∀ ε p, IsPayoffApproxMixedNash (localIdenticalPolytensorGame E_hyp w) ε p ↔
        C.toCostGame.IsApproxMixedNash ε p) ∧
      (∀ ε p, IsPayoffWellSupportedApproxNash (localIdenticalPolytensorGame E_hyp w) ε p ↔
        IsWellSupportedApproxNash C.toCostGame ε p) := by
  have : Fintype E := Fintype.ofFinite E
  refine ⟨congestionHyperedges C, congestionTensorWeight C, ?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨e, _, rfl⟩ := mem_image.mp hS
    exact hc e
  · intro a
    rw [PayoffGame.IsPureNash, CostGame.IsPureNash]
    refine forall₂_congr fun i b ↦ ?_
    have h := localIdenticalPolytensor_congestion_update_sub_eq C a i b
    constructor <;> intro hle <;> linarith
  · intro ε p
    rw [isPayoffApproxMixedNash_localIdenticalPolytensor_iff_global,
      isPayoffApproxMixedNash_iff_toCostGame]
    refine and_congr_right fun hp ↦ forall₂_congr fun i b ↦ ?_
    have hdiff :
        (globalIdenticalPolytensorGame (congestionHyperedges C)
            (congestionTensorWeight C)).toCostGame.deviationCost p i b -
          (globalIdenticalPolytensorGame (congestionHyperedges C)
            (congestionTensorWeight C)).toCostGame.expectedCost p i =
        C.toCostGame.deviationCost p i b - C.toCostGame.expectedCost p i := by
      rw [← CostGame.sum_mul_deviationCost_eq_expectedCost _ p (hp i).sum_eq_one,
        ← CostGame.sum_mul_deviationCost_eq_expectedCost _ p (hp i).sum_eq_one]
      have h1 : ∀ G : CostGame ι A,
          G.deviationCost p i b - ∑ a : A i, p i a * G.deviationCost p i a =
            ∑ a : A i, p i a * (G.deviationCost p i b - G.deviationCost p i a) := fun G ↦ by
        have hconst : G.deviationCost p i b = ∑ a : A i, p i a * G.deviationCost p i b := by
          rw [← sum_mul, (hp i).sum_eq_one, one_mul]
        calc G.deviationCost p i b - ∑ a : A i, p i a * G.deviationCost p i a
            = (∑ a : A i, p i a * G.deviationCost p i b) -
                ∑ a : A i, p i a * G.deviationCost p i a := by rw [← hconst]
          _ = ∑ a : A i, p i a * (G.deviationCost p i b - G.deviationCost p i a) := by
              rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
      rw [h1, h1]
      refine sum_congr rfl fun a _ ↦ congrArg (p i a * ·) ?_
      simp only [CostGame.deviationCost_def, PayoffGame.toCostGame_cost, ← sum_sub_distrib,
        ← mul_sub]
      refine sum_congr rfl fun s _ ↦ congrArg (productWeight p s * ·) ?_
      have hupd := localIdenticalPolytensor_congestion_update_sub_eq C (update s i a) i b
      rw [localIdenticalPolytensor_update_sub_eq] at hupd
      simp only [update_idem] at hupd
      linarith
    constructor <;> intro hle <;> linarith
  · intro ε p
    rw [isPayoffWellSupportedApproxNash_localIdenticalPolytensor_iff_global,
      isPayoffWellSupportedApproxNash_iff_toCostGame,
      isWellSupportedApproxNash_iff, isWellSupportedApproxNash_iff]
    refine and_congr_right fun _ ↦ forall₃_congr fun i a b ↦ imp_congr_right fun _ ↦ ?_
    have hdiff :
        (globalIdenticalPolytensorGame (congestionHyperedges C)
            (congestionTensorWeight C)).toCostGame.deviationCost p i a -
          (globalIdenticalPolytensorGame (congestionHyperedges C)
            (congestionTensorWeight C)).toCostGame.deviationCost p i b =
        C.toCostGame.deviationCost p i a - C.toCostGame.deviationCost p i b := by
      simp only [CostGame.deviationCost_def, PayoffGame.toCostGame_cost, ← sum_sub_distrib,
        ← mul_sub]
      refine sum_congr rfl fun s _ ↦ congrArg (productWeight p s * ·) ?_
      have hupd := localIdenticalPolytensor_congestion_update_sub_eq C (update s i b) i a
      rw [localIdenticalPolytensor_update_sub_eq] at hupd
      simp only [update_idem] at hupd
      linarith
    constructor <;> intro hle <;> linarith

end BoundedUserConverse

/-! ### 5. Non-degeneracy witnesses -/

/-- Nontrivial arity separation: a 2-player matching hyperedge has bounded arity `2` but not `1`,
and its canonical congestion embedding admits a pure Nash equilibrium. -/
example :
    let E : Finset (Finset (Fin 2)) := {Finset.univ}
    let w : ∀ S : Finset (Fin 2), (∀ _ : S, Bool) → ℝ :=
      fun _ x ↦ if ∀ j, x j = true then 1 else 0
    IsBoundedArity 2 E ∧ ¬ IsBoundedArity 1 E ∧
      (polytensorCongestionGame E (fun _ ↦ Bool) w).toCostGame.IsPureNash (fun _ ↦ true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rw [mem_singleton.mp hS]; decide
  · intro h
    have := h Finset.univ (mem_singleton_self _)
    simp at this
  · rw [isPureNash_polytensorCongestion_iff]
    intro i b
    simp only [localIdenticalPolytensorGame_payoff]
    refine sum_le_sum fun S hS ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (fun _ ↦ trivial) h2
    · exact zero_le_one
    · exact le_rfl

end PaperLib.GameTheory
