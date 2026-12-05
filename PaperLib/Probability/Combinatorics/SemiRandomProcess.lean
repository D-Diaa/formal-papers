module

public import PaperLib.Probability.CentralLimitTheorem.MultinomialLocal
public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TauCeti.Probability.Distributions.Multinomial.Marginal

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The Semi-Random Graph Process: Strategies, Square Laws, and Clique Upper Bounds

Formalization of the semi-random graph process on a finite nonempty vertex set $V$: strategies and
finite-horizon laws (`SemiRandomStrategy`, `semiRandomPMF`, `semiRandomMeasure`), trajectory graphs
and vertex counts (`trajectoryGraph`, `squareCount`, `circleCount`), strategy-independent square
laws, predictable filtration bounds, finite-$n$ expected clique-count bounds (`cliqueFinsetCount`),
and a finite `Fin 3` witness.

## Main declarations

- `ProbabilityTheory.unifProb`, `ProbabilityTheory.multinomialCellProbability_uniformSimplex`,
  `ProbabilityTheory.prefixTraj`.
- `SimpleGraph.SemiRandomStrategy`, `SimpleGraph.semiRandomPMF`, `SimpleGraph.semiRandomMeasure`,
  `SimpleGraph.trajectoryGraph`, `SimpleGraph.squareCount`, `SimpleGraph.circleCount`,
  `SimpleGraph.card_edgeFinset_induce_le_sum_squareCount`, `SimpleGraph.card_edgeFinset_le`,
  `SimpleGraph.degree_le_squareCount_add_circleCount`.
- `SimpleGraph.map_squares_semiRandomPMF`, `SimpleGraph.iIndepFun_squares_semiRandomMeasure`,
  `SimpleGraph.hasLaw_squareCounts_multinomialMeasure`,
  `SimpleGraph.hasLaw_squareCount_semiRandomMeasure`,
  `SimpleGraph.semiRandomPMF_prob_forall_mem_le`,
  `SimpleGraph.semiRandomMeasure_real_card_predictable_ge_le`.
- `SimpleGraph.cliqueFinsetCount`, `SimpleGraph.integral_cliqueFinsetCount_semiRandomMeasure_le`,
  `SimpleGraph.semiRandomMeasure_real_not_cliqueFree_le`,
  `SimpleGraph.exists_nontrivial_semiRandom_fin_three_witness`.
-/

@[expose] public section

/-! ### 1. Uniform Vertex Probability and Trajectory Prefix Helpers -/

namespace ProbabilityTheory

open Convexity

/-- The uniform vertex probability `1 / Fintype.card V` as an element of `unitInterval`. -/
noncomputable def unifProb (V : Type*) [Fintype V] [Nonempty V] : unitInterval :=
  ⟨(Fintype.card V : ℝ)⁻¹, by positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := V))⟩

/-- Definitional unfolding of `ProbabilityTheory.unifProb`. -/
lemma unifProb_def (V : Type*) [Fintype V] [Nonempty V] :
    (unifProb V : ℝ) = (Fintype.card V : ℝ)⁻¹ := rfl

/-- Real coercion of `ProbabilityTheory.unifProb`. -/
@[simp, grind =] lemma coe_unifProb (V : Type*) [Fintype V] [Nonempty V] :
    (unifProb V : ℝ) = (Fintype.card V : ℝ)⁻¹ := rfl

/-- Positivity of `ProbabilityTheory.unifProb`. -/
lemma unifProb_pos (V : Type*) [Fintype V] [Nonempty V] : 0 < (unifProb V : ℝ) :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- The binomial cell probability under `TauCeti.Probability.uniformSimplex V` equals
`ProbabilityTheory.unifProb V`. -/
@[simp, grind =] lemma multinomialCellProbability_uniformSimplex (V : Type*) [Fintype V]
    [Nonempty V] (v : V) :
    (TauCeti.Probability.uniformSimplex V).multinomialCellProbability v = unifProb V := by
  ext; simp [StdSimplex.coe_multinomialCellProbability, coe_unifProb]

/-- The prefix of a `t`-round trajectory `ω` strictly before round `s : Fin t`. -/
def prefixTraj {V : Type*} {t : ℕ} (ω : Fin t → V × V) (s : Fin t) : Fin s.1 → V × V :=
  fun j ↦ ω ⟨j.1, j.isLt.trans s.isLt⟩

/-- Definitional unfolding of `ProbabilityTheory.prefixTraj`. -/
lemma prefixTraj_def {V : Type*} {t : ℕ} (ω : Fin t → V × V) (s : Fin t) :
    prefixTraj ω s = fun j ↦ ω ⟨j.1, j.isLt.trans s.isLt⟩ := rfl

/-- Evaluation of `ProbabilityTheory.prefixTraj` at index `j`. -/
@[simp, grind =] lemma prefixTraj_apply {V : Type*} {t : ℕ} (ω : Fin t → V × V) (s : Fin t)
    (j : Fin s.1) : prefixTraj ω s j = ω ⟨j.1, j.isLt.trans s.isLt⟩ := rfl

/-- Extending a trajectory by `Fin.snoc` does not alter prefixes strictly before `s.castSucc`. -/
@[grind =] lemma prefixTraj_snoc_castSucc {V : Type*} {t : ℕ} (h : Fin t → V × V)
    (x : V × V) (s : Fin t) : prefixTraj (Fin.snoc h x) s.castSucc = prefixTraj h s :=
  funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ V × V) x h ⟨j.1, j.isLt.trans s.isLt⟩

/-- Extending a trajectory `h` by `Fin.snoc` has prefix `h` at `Fin.last t`. -/
@[grind =] lemma prefixTraj_snoc_last {V : Type*} {t : ℕ} (h : Fin t → V × V) (x : V × V) :
    prefixTraj (Fin.snoc h x) (Fin.last t) = h :=
  funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ V × V) x h j

/-- Prefix before `s.castSucc` equals prefix of `Fin.init ω` before `s`. -/
@[simp, grind =] lemma prefixTraj_castSucc {V : Type*} {t : ℕ} (ω : Fin (t + 1) → V × V)
    (s : Fin t) : prefixTraj ω s.castSucc = prefixTraj (Fin.init ω) s := by
  conv_lhs => rw [← Fin.snoc_init_self ω]; exact prefixTraj_snoc_castSucc _ _ s

/-- Prefix before `Fin.last t` equals `Fin.init ω`. -/
@[simp, grind =] lemma prefixTraj_last_eq_init {V : Type*} {t : ℕ} (ω : Fin (t + 1) → V × V) :
    prefixTraj ω (Fin.last t) = Fin.init ω := by
  conv_lhs => rw [← Fin.snoc_init_self ω]; exact prefixTraj_snoc_last _ _

end ProbabilityTheory

namespace SimpleGraph

open Convexity MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset NNReal unitInterval ProbabilityTheory

/-! ### 2. Semi-Random Strategies, Trajectories, Graphs, and Deterministic Counts -/

section SemiRandomProcessDefs

/-- A randomized online strategy in the semi-random graph process on vertex set `V`. -/
@[ext] structure SemiRandomStrategy (V : Type*) where
  /-- Distribution over circle choices at round `s` given history `h` and square `u`. -/
  move : (s : ℕ) → (Fin s → V × V) → V → PMF V

/-- Deterministic semi-random strategy selecting circle `f s h u` with probability `1`. -/
noncomputable def SemiRandomStrategy.deterministic {V : Type*}
    (f : (s : ℕ) → (Fin s → V × V) → V → V) : SemiRandomStrategy V where
  move s h u := PMF.pure (f s h u)

/-- Definitional unfolding of `SimpleGraph.SemiRandomStrategy.deterministic`. -/
lemma SemiRandomStrategy.deterministic_def {V : Type*}
    (f : (s : ℕ) → (Fin s → V × V) → V → V) :
    SemiRandomStrategy.deterministic f = ⟨fun s h u ↦ PMF.pure (f s h u)⟩ := rfl

/-- Evaluation of the move distribution of a deterministic strategy. -/
@[simp, grind =] lemma SemiRandomStrategy.deterministic_move {V : Type*}
    (f : (s : ℕ) → (Fin s → V × V) → V → V) (s : ℕ) (h : Fin s → V × V) (u : V) :
    (SemiRandomStrategy.deterministic f).move s h u = PMF.pure (f s h u) := rfl

/-- The `t`-round trajectory distribution of the semi-random process on `V` under strategy `S`. -/
noncomputable def semiRandomPMF {V : Type*} [Fintype V] [Nonempty V]
    (S : SemiRandomStrategy V) : (t : ℕ) → PMF (Fin t → V × V)
  | 0 => PMF.pure Fin.elim0
  | t + 1 => (semiRandomPMF S t).bind fun h ↦ (uniformPMF V).bind fun u ↦
      (S.move t h u).bind fun v ↦ PMF.pure (Fin.snoc h (u, v))

/-- Base step of `SimpleGraph.semiRandomPMF` at horizon `0`. -/
@[simp, grind =] lemma semiRandomPMF_zero {V : Type*} [Fintype V] [Nonempty V]
    (S : SemiRandomStrategy V) : semiRandomPMF S 0 = PMF.pure Fin.elim0 := rfl

/-- Recursive step of `SimpleGraph.semiRandomPMF` at horizon `t + 1`. -/
lemma semiRandomPMF_succ {V : Type*} [Fintype V] [Nonempty V] (S : SemiRandomStrategy V)
    (t : ℕ) : semiRandomPMF S (t + 1) = (semiRandomPMF S t).bind fun h ↦
      (uniformPMF V).bind fun u ↦ (S.move t h u).bind fun v ↦ PMF.pure (Fin.snoc h (u, v)) := rfl

private lemma eq_snoc_iff {V : Type*} {t : ℕ} (ω : Fin (t + 1) → V × V)
    (h : Fin t → V × V) (u v : V) :
    ω = Fin.snoc h (u, v) ↔ Fin.init ω = h ∧ (ω (Fin.last t)).1 = u ∧
      (ω (Fin.last t)).2 = v :=
  ⟨by rintro rfl; simp, by rintro ⟨rfl, rfl, rfl⟩; rw [Prod.mk.eta, Fin.snoc_init_self]⟩

/-- Exact point mass of `SimpleGraph.semiRandomPMF S (t + 1)` at a trajectory `ω`. -/
@[simp] lemma semiRandomPMF_succ_apply {V : Type*} [Fintype V] [Nonempty V]
    (S : SemiRandomStrategy V) {t : ℕ} (ω : Fin (t + 1) → V × V) :
    semiRandomPMF S (t + 1) ω = semiRandomPMF S t (Fin.init ω) * (Fintype.card V : ℝ≥0∞)⁻¹ *
      S.move t (Fin.init ω) (ω (Fin.last t)).1 (ω (Fin.last t)).2 := by
  classical
  rw [semiRandomPMF_succ]; simp only [PMF.bind_apply, uniformPMF_apply]
  have hv (h : Fin t → V × V) (u : V) :
      (∑' v : V, S.move t h u v * (PMF.pure (Fin.snoc h (u, v))) ω) = S.move t h u
        (ω (Fin.last t)).2 * if Fin.init ω = h ∧ (ω (Fin.last t)).1 = u then 1 else 0 := by
    rw [tsum_eq_single (ω (Fin.last t)).2]; · simp only [PMF.pure_apply, eq_snoc_iff, and_true]
    · intro v hvne; simp only [PMF.pure_apply, eq_snoc_iff]
      simp [show ¬ (Fin.init ω = h ∧ (ω (Fin.last t)).1 = u ∧ (ω (Fin.last t)).2 = v) from
        fun ⟨_, _, h3⟩ ↦ hvne h3.symm]
  have hu (h : Fin t → V × V) :
      (∑' u : V, (Fintype.card V : ℝ≥0∞)⁻¹ * (S.move t h u (ω (Fin.last t)).2 *
          if Fin.init ω = h ∧ (ω (Fin.last t)).1 = u then 1 else 0)) = (Fintype.card V : ℝ≥0∞)⁻¹ *
        S.move t h (ω (Fin.last t)).1 (ω (Fin.last t)).2 * if Fin.init ω = h then 1 else 0 := by
    rw [tsum_eq_single (ω (Fin.last t)).1]; · by_cases hh : Fin.init ω = h <;> simp [hh]
    · intro u hune
      simp [show ¬ (Fin.init ω = h ∧ (ω (Fin.last t)).1 = u) from fun hc ↦ hune hc.2.symm]
  simp_rw [hv, hu]; rw [tsum_eq_single (Fin.init ω)]; · simp [mul_assoc]
  · intro h hhne; simp [hhne.symm]

/-- Marginal of `SimpleGraph.semiRandomPMF S (t + 1)` on `Fin.init` equals `semiRandomPMF S t`. -/
@[simp] lemma semiRandomPMF_init {V : Type*} [Fintype V] [Nonempty V] (S : SemiRandomStrategy V)
    (t : ℕ) : (semiRandomPMF S (t + 1)).map Fin.init = semiRandomPMF S t := by
  classical
  ext h; rw [PMF.map_apply, ← (Fin.snocEquiv (fun _ ↦ V × V)).tsum_eq]
  simp only [Fin.snocEquiv_apply]; rw [tsum_prod', tsum_comm]; simp only [Fin.init_snoc]
  rw [tsum_eq_single h]
  · rw [show (∑' x : V × V, if h = h then semiRandomPMF S (t + 1) (Fin.snoc h x) else 0) =
        ∑' x : V × V, semiRandomPMF S (t + 1) (Fin.snoc h x) from tsum_congr fun _ ↦ by simp]
    simp_rw [semiRandomPMF_succ_apply, Fin.init_snoc, Fin.snoc_last]; rw [tsum_prod']
    simp_rw [mul_assoc, ENNReal.tsum_mul_left, PMF.tsum_coe]
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := V)))
      (ENNReal.natCast_ne_top _)]
  · intro h' hh'; simp [hh'.symm]

/-- Joint marginal of `semiRandomPMF S (t + 1)` on `(Fin.init ω, (ω (Fin.last t)).1)` equals the
product of `semiRandomPMF S t` and `uniformPMF V`. -/
lemma semiRandomPMF_init_last {V : Type*} [Fintype V] [Nonempty V] (S : SemiRandomStrategy V)
    (t : ℕ) (h : Fin t → V × V) (u : V) :
    ((semiRandomPMF S (t + 1)).map (fun ω ↦ (Fin.init ω, (ω (Fin.last t)).1))) (h, u) =
      semiRandomPMF S t h * uniformPMF V u := by
  classical
  rw [PMF.map_apply, ← (Fin.snocEquiv (fun _ ↦ V × V)).tsum_eq]
  simp only [Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last]
  rw [tsum_prod', tsum_comm, tsum_eq_single h]
  · rw [tsum_prod', tsum_eq_single u]
    · simp only [ite_true, semiRandomPMF_succ_apply, Fin.init_snoc, Fin.snoc_last, mul_assoc,
        ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, uniformPMF_apply]
    · intro u' hu'; simp [hu'.symm]
  · intro h' hh'; simp [hh'.symm]

/-- Marginal of `semiRandomPMF S (t + 1)` on `(ω (Fin.last t)).1` is `uniformPMF V`. -/
@[simp] lemma semiRandomPMF_last {V : Type*} [Fintype V] [Nonempty V] (S : SemiRandomStrategy V)
    (t : ℕ) : (semiRandomPMF S (t + 1)).map (fun ω ↦ (ω (Fin.last t)).1) = uniformPMF V := by
  classical
  ext u
  rw [show (fun ω : Fin (t + 1) → V × V ↦ (ω (Fin.last t)).1) =
      Prod.snd ∘ (fun ω ↦ (Fin.init ω, (ω (Fin.last t)).1)) from rfl, ← PMF.map_comp,
    PMF.map_apply, tsum_prod']
  calc
    ∑' h : Fin t → V × V, ∑' u' : V, (if u = u' then ((semiRandomPMF S (t + 1)).map
          (fun ω ↦ (Fin.init ω, (ω (Fin.last t)).1))) (h, u') else 0)
      = ∑' h : Fin t → V × V, semiRandomPMF S t h * uniformPMF V u := tsum_congr fun h ↦ by
        rw [tsum_eq_single u]; · rw [ite_eq_left rfl, semiRandomPMF_init_last]
        · intro u' hu'; simp [hu'.symm]
    _ = uniformPMF V u := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma sum_fin_snoc {V M : Type*} [Fintype V] [AddCommMonoid M] {t : ℕ}
    (f : (Fin (t + 1) → V × V) → M) :
    ∑ ω : Fin (t + 1) → V × V, f ω =
      ∑ h : Fin t → V × V, ∑ u : V, ∑ v : V, f (Fin.snoc h (u, v)) := by
  rw [← (Fin.snocEquiv (fun _ ↦ V × V)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ ↦ Fintype.sum_prod_type _

/-- Characterization of the support of `semiRandomPMF` for a deterministic strategy. -/
lemma mem_support_semiRandomPMF_deterministic_iff {V : Type*} [Fintype V] [Nonempty V]
    (f : (s : ℕ) → (Fin s → V × V) → V → V) {t : ℕ} (ω : Fin t → V × V) :
    ω ∈ (semiRandomPMF (SemiRandomStrategy.deterministic f) t).support ↔
      ∀ s : Fin t, (ω s).2 = f s.1 (prefixTraj ω s) (ω s).1 := by
  classical
  induction t with
  | zero => have hω : ω = Fin.elim0 := Subsingleton.elim _ _; subst hω; simp
  | succ t ih =>
    rw [PMF.mem_support_iff, semiRandomPMF_succ_apply, mul_ne_zero_iff, mul_ne_zero_iff,
      and_iff_left (by simp : ((Fintype.card V : ℝ≥0∞)⁻¹) ≠ 0), ← PMF.mem_support_iff,
      ih (Fin.init ω), SemiRandomStrategy.deterministic_move, PMF.pure_apply]
    have hpure : (if (ω (Fin.last t)).2 = f t (Fin.init ω) (ω (Fin.last t)).1
        then (1 : ℝ≥0∞) else 0) ≠ 0 ↔
        (ω (Fin.last t)).2 = f t (Fin.init ω) (ω (Fin.last t)).1 := by
      split_ifs with h <;> simp [h]
    rw [hpure, Fin.forall_fin_succ', prefixTraj_last_eq_init]
    simp [Fin.init, prefixTraj_castSucc, and_comm]

/-- The `t`-round probability measure on `Fin t → V × V` induced by `SimpleGraph.semiRandomPMF`. -/
noncomputable def semiRandomMeasure {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    (S : SemiRandomStrategy V) (t : ℕ) : Measure (Fin t → V × V) := (semiRandomPMF S t).toMeasure

/-- Definitional unfolding of `SimpleGraph.semiRandomMeasure`. -/
lemma semiRandomMeasure_def {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    (S : SemiRandomStrategy V) (t : ℕ) :
    semiRandomMeasure S t = (semiRandomPMF S t).toMeasure := rfl

/-- `SimpleGraph.semiRandomMeasure S t` is a probability measure. -/
instance instIsProbabilityMeasureSemiRandomMeasure {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] (S : SemiRandomStrategy V) (t : ℕ) :
    IsProbabilityMeasure (semiRandomMeasure S t) := PMF.toMeasure.isProbabilityMeasure _

/-- Measure-level prefix marginal: pushing `semiRandomMeasure S (t + 1)` forward by `Fin.init`. -/
@[simp] lemma semiRandomMeasure_init {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    (S : SemiRandomStrategy V) (t : ℕ) :
    (semiRandomMeasure S (t + 1)).map Fin.init = semiRandomMeasure S t := by
  have hm : Measurable (Fin.init : (Fin (t + 1) → V × V) → (Fin t → V × V)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  rw [semiRandomMeasure_def, PMF.toMeasure_map _ _ hm, semiRandomPMF_init, ← semiRandomMeasure_def]

/-- Measure-level final-square marginal: the final square under `semiRandomMeasure S (t + 1)` is
uniform on `V`. -/
@[simp] lemma semiRandomMeasure_last {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    (S : SemiRandomStrategy V) (t : ℕ) :
    (semiRandomMeasure S (t + 1)).map (fun ω ↦ (ω (Fin.last t)).1) = (uniformPMF V).toMeasure := by
  have hm : Measurable (fun ω : Fin (t + 1) → V × V ↦ (ω (Fin.last t)).1) :=
    measurable_fst.comp (measurable_pi_apply (Fin.last t))
  rw [semiRandomMeasure_def, PMF.toMeasure_map _ _ hm, semiRandomPMF_last]

/-- The simple graph on `V` formed by the edges of a `t`-round trajectory `ω`, ignoring loops
and parallel edges. -/
def trajectoryGraph {V : Type*} {t : ℕ} (ω : Fin t → V × V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ s : Fin t, ω s = (x, y) ∨ ω s = (y, x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hs ↦ hs.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `SimpleGraph.trajectoryGraph`. -/
@[simp, grind =] lemma trajectoryGraph_adj {V : Type*} {t : ℕ} (ω : Fin t → V × V) (x y : V) :
    (trajectoryGraph ω).Adj x y ↔ x ≠ y ∧ ∃ s : Fin t, ω s = (x, y) ∨ ω s = (y, x) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.trajectoryGraph`. -/
instance instDecidableRelTrajectoryGraphAdj {V : Type*} [DecidableEq V] {t : ℕ}
    (ω : Fin t → V × V) : DecidableRel (trajectoryGraph ω).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ∃ s : Fin t, ω s = (x, y) ∨ ω s = (y, x)))

/-- At horizon `0`, `SimpleGraph.trajectoryGraph` is the empty graph `⊥`. -/
@[simp, grind =] lemma trajectoryGraph_zero {V : Type*} (ω : Fin 0 → V × V) :
    trajectoryGraph ω = ⊥ := by ext x y; simp

/-- Extending a trajectory by `(u, v)` adds at most the edge `SimpleGraph.edge u v`. -/
lemma trajectoryGraph_snoc {V : Type*} {t : ℕ} (h : Fin t → V × V) (u v : V) :
    trajectoryGraph (Fin.snoc h (u, v)) = trajectoryGraph h ⊔ SimpleGraph.edge u v := by
  ext x y; simp only [trajectoryGraph_adj, sup_adj, edge_adj, Fin.exists_fin_succ']; constructor
  · rintro ⟨hne, ⟨s, hs⟩ | hlast⟩; · exact Or.inl ⟨hne, s, by simpa using hs⟩
    · refine Or.inr ⟨?_, hne⟩
      rcases (by simpa using hlast : (u, v) = (x, y) ∨ (u, v) = (y, x)) with h1 | h2
      · obtain ⟨hx, hy⟩ := Prod.ext_iff.mp h1; exact Or.inl ⟨hx.symm, hy.symm⟩
      · obtain ⟨hy, hx⟩ := Prod.ext_iff.mp h2; exact Or.inr ⟨hx.symm, hy.symm⟩
  · rintro (⟨hne, s, hs⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
    · exact ⟨hne, Or.inl ⟨s, by simpa using hs⟩⟩
    · exact ⟨hne, Or.inr (Or.inl (by simp [h1, h2]))⟩
    · exact ⟨hne, Or.inr (Or.inr (by simp [h1, h2]))⟩

/-- Truncating the final step decreases `SimpleGraph.trajectoryGraph`. -/
lemma trajectoryGraph_init_le {V : Type*} {t : ℕ} (ω : Fin (t + 1) → V × V) :
    trajectoryGraph (Fin.init ω) ≤ trajectoryGraph ω := by
  conv_rhs => rw [← Fin.snoc_init_self ω, trajectoryGraph_snoc]
  exact le_sup_left

/-- Any strict prefix `prefixTraj ω s` yields a subgraph of `trajectoryGraph ω`. -/
lemma trajectoryGraph_prefixTraj_le {V : Type*} {t : ℕ} (ω : Fin t → V × V) (s : Fin t) :
    trajectoryGraph (prefixTraj ω s) ≤ trajectoryGraph ω :=
  fun _ _ ⟨hne, j, hj⟩ ↦ ⟨hne, ⟨j.1, j.isLt.trans s.isLt⟩, hj⟩

/-- Number of squares landing on vertex `v` in a `t`-round trajectory `ω`. -/
def squareCount {V : Type*} [DecidableEq V] {t : ℕ} (ω : Fin t → V × V) (v : V) : ℕ :=
  #{s : Fin t | (ω s).1 = v}

/-- Definitional unfolding of `SimpleGraph.squareCount`. -/
lemma squareCount_def {V : Type*} [DecidableEq V] {t : ℕ} (ω : Fin t → V × V) (v : V) :
    squareCount ω v = #{s : Fin t | (ω s).1 = v} := rfl

/-- At horizon `0`, every vertex has square count `0`. -/
@[simp, grind =] lemma squareCount_zero {V : Type*} [DecidableEq V] (ω : Fin 0 → V × V) (v : V) :
    squareCount ω v = 0 := by simp [squareCount_def]

/-- Recurrence for `SimpleGraph.squareCount` under `Fin.snoc`. -/
lemma squareCount_snoc {V : Type*} [DecidableEq V] {t : ℕ} (h : Fin t → V × V) (u v w : V) :
    squareCount (Fin.snoc h (u, v)) w = squareCount h w + if u = w then 1 else 0 := by
  simp only [squareCount_def, Finset.card_filter, Fin.sum_univ_castSucc]; congr 1
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [Fin.snoc_castSucc (α := fun _ ↦ V × V)]
  · rw [Fin.snoc_last (α := fun _ ↦ V × V)]

/-- The sum of square counts over all vertices equals the horizon `t`. -/
lemma sum_squareCount_eq {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} (ω : Fin t → V × V) :
    ∑ v : V, squareCount ω v = t := by
  simp_rw [squareCount_def]; rw [← Finset.card_eq_sum_card_fiberwise
    (f := fun s : Fin t ↦ (ω s).1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Any strict prefix square count `c < squareCount ω u` is realized at some step `s`. -/
lemma exists_prefixTraj_squareCount_eq {V : Type*} [DecidableEq V] {t : ℕ}
    (ω : Fin t → V × V) {u : V} {c : ℕ} (hc : c < squareCount ω u) :
    ∃ s : Fin t, (ω s).1 = u ∧ squareCount (prefixTraj ω s) u = c := by
  induction t with
  | zero => simp at hc
  | succ t ih =>
    have hrec : squareCount ω u =
        squareCount (Fin.init ω) u + if (ω (Fin.last t)).1 = u then 1 else 0 := by
      conv_lhs => rw [← Fin.snoc_init_self ω]
      exact squareCount_snoc (Fin.init ω) (ω (Fin.last t)).1 (ω (Fin.last t)).2 u
    rw [hrec] at hc
    by_cases hlt : c < squareCount (Fin.init ω) u
    · obtain ⟨s, hs1, hs2⟩ := ih (Fin.init ω) hlt
      exact ⟨s.castSucc, hs1, by simpa [prefixTraj_castSucc] using hs2⟩
    · have hlast : (ω (Fin.last t)).1 = u := by by_contra hne; simp [hne] at hc; omega
      exact ⟨Fin.last t, hlast, by simp [prefixTraj_last_eq_init]; simp [hlast] at hc; omega⟩

/-- Number of circles placed on vertex `v` in a `t`-round trajectory `ω`. -/
def circleCount {V : Type*} [DecidableEq V] {t : ℕ} (ω : Fin t → V × V) (v : V) : ℕ :=
  #{s : Fin t | (ω s).2 = v}

/-- Definitional unfolding of `SimpleGraph.circleCount`. -/
lemma circleCount_def {V : Type*} [DecidableEq V] {t : ℕ} (ω : Fin t → V × V) (v : V) :
    circleCount ω v = #{s : Fin t | (ω s).2 = v} := rfl

/-- At horizon `0`, every vertex has circle count `0`. -/
@[simp, grind =] lemma circleCount_zero {V : Type*} [DecidableEq V] (ω : Fin 0 → V × V) (v : V) :
    circleCount ω v = 0 := by simp [circleCount_def]

/-- The sum of circle counts over all vertices equals the horizon `t`. -/
lemma sum_circleCount_eq {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} (ω : Fin t → V × V) :
    ∑ v : V, circleCount ω v = t := by
  simp_rw [circleCount_def]; rw [← Finset.card_eq_sum_card_fiberwise
    (f := fun s : Fin t ↦ (ω s).2) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Deterministic induced edge-count bound: the number of edges in `(trajectoryGraph ω).induce S`
is at most the total number of squares landing inside `S`. -/
lemma card_edgeFinset_induce_le_sum_squareCount {V : Type*} [DecidableEq V] {t : ℕ}
    (ω : Fin t → V × V) (S : Finset V) :
    #((trajectoryGraph ω).induce (S : Set V)).edgeFinset ≤ ∑ v ∈ S, squareCount ω v := by
  classical
  rw [show ∑ v ∈ S, squareCount ω v = #{s : Fin t | (ω s).1 ∈ S} by
    simp_rw [squareCount_def, Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hs : (ω s).1 ∈ S <;> simp [hs]]
  have hsub : ((trajectoryGraph ω).induce (S : Set V)).edgeFinset.image
      (Sym2.map (Subtype.val : ↥(S : Set V) → V)) ⊆
      ({s : Fin t | (ω s).1 ∈ S} : Finset (Fin t)).image (fun s ↦ s((ω s).1, (ω s).2)) := by
    intro e he; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he; rw [mem_edgeFinset] at he₀
    induction e₀ using Sym2.ind with | _ x y =>
    obtain ⟨_, s, hs⟩ := (trajectoryGraph_adj ω x.1 y.1).mp (SimpleGraph.induce_adj.mp he₀)
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hs.elim (fun h ↦ h ▸ x.2) (fun h ↦ h ▸ y.2)⟩, ?_⟩
    rcases hs with hs | hs <;> simp [hs, Sym2.eq_swap]
  exact (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm.trans_le
    ((Finset.card_le_card hsub).trans Finset.card_image_le)

/-- Deterministic total edge-count bound: `trajectoryGraph ω` has at most `t` edges. -/
lemma card_edgeFinset_le {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} (ω : Fin t → V × V) :
    #(trajectoryGraph ω).edgeFinset ≤ t := by
  classical
  have hsub : (trajectoryGraph ω).edgeFinset ⊆
      (Finset.univ : Finset (Fin t)).image (fun s ↦ s((ω s).1, (ω s).2)) := by
    intro e he; rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ x y =>
    obtain ⟨_, s, hs⟩ := (trajectoryGraph_adj ω x y).mp he
    refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩
    rcases hs with hs | hs <;> simp [hs, Sym2.eq_swap]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Deterministic degree bound: the degree of `v` in `trajectoryGraph ω` is at most
`squareCount ω v + circleCount ω v`. -/
lemma degree_le_squareCount_add_circleCount {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    (ω : Fin t → V × V) (v : V) :
    (trajectoryGraph ω).degree v ≤ squareCount ω v + circleCount ω v := by
  classical
  let f : Fin t → V := fun s ↦ if (ω s).1 = v then (ω s).2 else (ω s).1
  let F₁ : Finset (Fin t) := Finset.univ.filter fun s ↦ (ω s).1 = v
  let F₂ : Finset (Fin t) := Finset.univ.filter fun s ↦ (ω s).2 = v
  have hsub : (trajectoryGraph ω).neighborFinset v ⊆ (F₁ ∪ F₂).image f := by
    intro w hw; rw [mem_neighborFinset] at hw
    obtain ⟨hne, s, hs⟩ := (trajectoryGraph_adj ω v w).mp hw
    refine Finset.mem_image.mpr ⟨s, Finset.mem_union.mpr ?_, ?_⟩
    · rcases hs with hs | hs
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs]⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs]⟩)
    · rcases hs with hs | hs <;> simp [f, hs, hne.symm]
  exact ((card_neighborFinset_eq_degree _ _).symm.trans_le
    ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans (Finset.card_union_le F₁ F₂)

end SemiRandomProcessDefs

/-! ### 3. Strategy-Independent Laws of the Arriving Squares -/

section SquareLaws

private lemma map_squares_semiRandomPMF_apply {V : Type*} [Fintype V] [Nonempty V]
    (S : SemiRandomStrategy V) : ∀ (t : ℕ) (uSeq : Fin t → V),
      ((semiRandomPMF S t).map (fun ω s ↦ (ω s).1)) uSeq = ((Fintype.card V : ℝ≥0∞)⁻¹) ^ t
  | 0, uSeq => by
    classical
    have hu : uSeq = Fin.elim0 := Subsingleton.elim _ _; subst hu
    rw [PMF.map_apply, tsum_eq_single (Fin.elim0 : Fin 0 → V × V)]
    · simp [show (Fin.elim0 : Fin 0 → V) = (fun s : Fin 0 ↦ (Fin.elim0 s : V × V).1) from
        Subsingleton.elim _ _]
    · intro ω hω; exact absurd (Subsingleton.elim ω Fin.elim0) hω
  | t + 1, uSeq => by
    classical
    rw [PMF.map_apply, ← (Fin.snocEquiv (fun _ ↦ V × V)).tsum_eq]
    simp_rw [show ∀ x : (V × V) × (Fin t → V × V),
      Fin.snocEquiv (fun _ ↦ V × V) x = Fin.snoc x.2 x.1 from fun _ ↦ rfl]
    have hcond (h : Fin t → V × V) (u v : V) :
        (uSeq = fun s ↦ (Fin.snoc (α := fun _ ↦ V × V) h (u, v) s).1) ↔
          (Fin.init uSeq = fun s ↦ (h s).1) ∧ uSeq (Fin.last t) = u := by
      rw [← Fin.snoc_init_self uSeq]; refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨hinit, hlast⟩ ↦ ?_⟩
      · funext s; simpa using congrArg (fun f : Fin (t + 1) → V ↦ f s.castSucc) heq
      · simpa using congrArg (fun f : Fin (t + 1) → V ↦ f (Fin.last t)) heq
      · funext s; cases s using Fin.lastCases with
        | cast s => simpa using congrArg (fun f : Fin t → V ↦ f s) hinit
        | last => simpa using hlast
    rw [tsum_prod', tsum_comm]
    have hinner (h : Fin t → V × V) :
        (∑' x : V × V, if uSeq = fun s ↦ (Fin.snoc (α := fun _ ↦ V × V) h x s).1
            then semiRandomPMF S (t + 1) (Fin.snoc h x) else 0) =
          (if Fin.init uSeq = fun s ↦ (h s).1 then semiRandomPMF S t h else 0) *
            (Fintype.card V : ℝ≥0∞)⁻¹ := by
      rw [tsum_prod']; simp_rw [hcond]; rw [tsum_eq_single (uSeq (Fin.last t))]
      · by_cases hinit : Fin.init uSeq = fun s ↦ (h s).1
        · simp only [hinit, true_and, ite_true, semiRandomPMF_succ_apply, Fin.init_snoc,
            Fin.snoc_last, tsum_fintype]
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [(tsum_fintype _).symm.trans (S.move t h (uSeq (Fin.last t))).tsum_coe, mul_one]
        · simp [hinit]
      · intro u' hu'; simp [hu'.symm]
    simp_rw [hinner, ENNReal.tsum_mul_right]
    have ih := map_squares_semiRandomPMF_apply S t (Fin.init uSeq); rw [PMF.map_apply] at ih
    rw [show (∑' i : Fin t → V × V,
        if Fin.init uSeq = fun s ↦ (i s).1 then semiRandomPMF S t i else 0) =
        ((Fintype.card V : ℝ≥0∞)⁻¹) ^ t from by convert ih, pow_succ]

/-- Regardless of player strategy, the sequence of arriving squares `(ω s).1` has the uniform
distribution on `Fin t → V`. -/
lemma map_squares_semiRandomPMF {V : Type*} [Fintype V] [Nonempty V]
    (S : SemiRandomStrategy V) (t : ℕ) :
    (semiRandomPMF S t).map (fun ω s ↦ (ω s).1) = uniformPMF (Fin t → V) := by
  ext uSeq; rw [map_squares_semiRandomPMF_apply, uniformPMF_apply, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]

/-- Measure-level pushforward of `semiRandomMeasure S t` onto the sequence of squares equals the
product of `t` independent uniform vertex measures. -/
lemma map_squares_semiRandomMeasure {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (S : SemiRandomStrategy V) (t : ℕ) :
    (semiRandomMeasure S t).map (fun ω s ↦ (ω s).1) =
      Measure.pi (fun _ : Fin t ↦ (uniformPMF V).toMeasure) := by
  refine Measure.ext_of_singleton fun uSeq ↦ ?_
  have hmeas : Measurable (fun ω : Fin t → V × V ↦ fun s ↦ (ω s).1) :=
    measurable_pi_iff.mpr fun s ↦ measurable_fst.comp (measurable_pi_apply s)
  rw [semiRandomMeasure_def, PMF.toMeasure_map _ _ hmeas, map_squares_semiRandomPMF,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformPMF_apply,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  rw [show ({uSeq} : Set (Fin t → V)) = Set.univ.pi (fun s ↦ {uSeq s}) by
    ext x; simp [funext_iff], Measure.pi_pi]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Each arriving square `(ω s).1` is uniformly distributed on `V` under `semiRandomMeasure S t`. -/
lemma hasLaw_square_semiRandomMeasure {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (S : SemiRandomStrategy V) {t : ℕ} (s : Fin t) :
    HasLaw (fun ω : Fin t → V × V ↦ (ω s).1) (uniformPMF V).toMeasure
      (semiRandomMeasure S t) := by
  refine ⟨(measurable_fst.comp (measurable_pi_apply s)).aemeasurable, ?_⟩
  have hmeas_all : Measurable (fun ω : Fin t → V × V ↦ fun j ↦ (ω j).1) :=
    measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  rw [show (fun ω : Fin t → V × V ↦ (ω s).1) =
      (Function.eval s) ∘ (fun ω : Fin t → V × V ↦ fun j ↦ (ω j).1) from rfl,
    ← Measure.map_map (measurable_pi_apply s) hmeas_all, map_squares_semiRandomMeasure,
    (measurePreserving_eval (fun _ : Fin t ↦ (uniformPMF V).toMeasure) s).map_eq]

/-- Regardless of player strategy, the arriving squares `fun s ω ↦ (ω s).1` are mutually
independent under `semiRandomMeasure S t`. -/
theorem iIndepFun_squares_semiRandomMeasure {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (S : SemiRandomStrategy V) (t : ℕ) :
    iIndepFun (fun (s : Fin t) (ω : Fin t → V × V) ↦ (ω s).1) (semiRandomMeasure S t) := by
  have hmeas (s : Fin t) : AEMeasurable (fun ω : Fin t → V × V ↦ (ω s).1)
      (semiRandomMeasure S t) := (measurable_fst.comp (measurable_pi_apply s)).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas, map_squares_semiRandomMeasure]
  congr 1; funext s; exact (hasLaw_square_semiRandomMeasure S s).map_eq.symm

private def countFinset {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (S : Finset α) (k : α → ℕ) (J : Finset ι) : Finset (ι → Option α) :=
  Finset.univ.filter fun f ↦ (∀ i, i ∉ J → f i = none) ∧
    (∀ i ∈ J, ∃ a ∈ S, f i = some a) ∧ (∀ a ∈ S, #{i ∈ J | f i = some a} = k a)

private lemma mem_countFinset {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {S : Finset α} {k : α → ℕ} {J : Finset ι} {f : ι → Option α} :
    f ∈ countFinset S k J ↔ (∀ i, i ∉ J → f i = none) ∧
      (∀ i ∈ J, ∃ a ∈ S, f i = some a) ∧ (∀ a ∈ S, #{i ∈ J | f i = some a} = k a) := by
  simp [countFinset]

private lemma card_countFinset_eq_multinomial {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] [DecidableEq α] (S : Finset α) (k : α → ℕ) :
    ∀ (J : Finset ι), ∑ a ∈ S, k a = #J → #(countFinset S k J) = Nat.multinomial S k := by
  induction S using Finset.induction_on with
  | empty =>
    intro J hsum; have hJ : J = ∅ := Finset.card_eq_zero.mp (by simpa using hsum.symm); subst hJ
    rw [show countFinset ∅ k (∅ : Finset ι) = {fun _ ↦ none} by
        ext f; simp [mem_countFinset, funext_iff], Finset.card_singleton, Nat.multinomial_empty]
  | insert a S ha ih =>
    intro J hsum; rw [Finset.sum_insert ha] at hsum
    let Φ (f : ι → Option α) : Finset ι := J.filter fun i ↦ f i = some a
    rw [Finset.card_eq_sum_card_fiberwise (f := Φ) (t := J.powersetCard (k a)) fun f hf ↦ by
      rw [Finset.mem_coe, mem_countFinset] at hf
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
        hf.2.2 a (Finset.mem_insert_self a S)⟩]
    have hfiber : ∀ T ∈ J.powersetCard (k a),
        #{f ∈ countFinset (insert a S) k J | Φ f = T} = Nat.multinomial S k := by
      intro T hT; obtain ⟨hTJ, hTcard⟩ := Finset.mem_powersetCard.mp hT
      rw [← ih (J \ T) (by rw [Finset.card_sdiff_of_subset hTJ, hTcard]; omega)]; symm
      refine Finset.card_bij (fun g _ i ↦ if i ∈ T then some a else g i) ?_ ?_ ?_
      · intro g hg; rw [mem_countFinset] at hg
        have hnotT {i : ι} (hiJ : i ∈ J) (hfi : (if i ∈ T then some a else g i) = some a) :
            i ∈ T := by
          by_contra hiT; simp only [ite_eq_right hiT] at hfi
          obtain ⟨b, hbS, hgb⟩ := hg.2.1 i (Finset.mem_sdiff.mpr ⟨hiJ, hiT⟩)
          exact ha ((Option.some.inj (hgb.symm.trans hfi)) ▸ hbS)
        refine Finset.mem_filter.mpr ⟨mem_countFinset.mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i hiJ; rw [ite_eq_right (fun hiT ↦ hiJ (hTJ hiT))]; exact hg.1 i (by simp [hiJ])
        · intro i hiJ; by_cases hiT : i ∈ T
          · exact ⟨a, Finset.mem_insert_self a S, ite_eq_left hiT⟩
          · obtain ⟨b, hbS, hgb⟩ := hg.2.1 i (Finset.mem_sdiff.mpr ⟨hiJ, hiT⟩)
            exact ⟨b, Finset.mem_insert_of_mem hbS, by simp [hiT, hgb]⟩
        · intro b hb; rcases Finset.mem_insert.mp hb with rfl | hbS
          · rw [← hTcard]; congr 1; ext i; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hiJ, hfi⟩ ↦ hnotT hiJ hfi, fun hiT ↦ ⟨hTJ hiT, by simp [hiT]⟩⟩
          · have hba : b ≠ a := fun h ↦ ha (h ▸ hbS)
            rw [← hg.2.2 b hbS]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_sdiff]
            by_cases hiT : i ∈ T <;> simp [hiT, hba.symm]
        · ext i; simp only [Φ, Finset.mem_filter]
          exact ⟨fun ⟨hiJ, hfi⟩ ↦ hnotT hiJ hfi, fun hiT ↦ ⟨hTJ hiT, by simp [hiT]⟩⟩
      · intro g₁ hg₁ g₂ hg₂ heq; ext i; by_cases hiT : i ∈ T
        · rw [(mem_countFinset.mp hg₁).1 i (fun h ↦ (Finset.mem_sdiff.mp h).2 hiT),
            (mem_countFinset.mp hg₂).1 i (fun h ↦ (Finset.mem_sdiff.mp h).2 hiT)]
        · have hfun := congrFun heq i; simp only [ite_eq_right hiT] at hfun; rw [hfun]
      · intro f hf; obtain ⟨hf_mem, hfΦ⟩ := Finset.mem_filter.mp hf; rw [mem_countFinset] at hf_mem
        have hfa_of {i : ι} (hiT : i ∈ T) : f i = some a := by
          have hiΦ : i ∈ Φ f := by rw [hfΦ]; exact hiT
          exact (Finset.mem_filter.mp hiΦ).2
        refine ⟨fun i ↦ if i ∈ T then none else f i, mem_countFinset.mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i hi; by_cases hiT : i ∈ T; · simp [hiT]
          · simp [hiT, hf_mem.1 i (fun hiJ ↦ hi (Finset.mem_sdiff.mpr ⟨hiJ, hiT⟩))]
        · intro i hi; obtain ⟨hiJ, hiT⟩ := Finset.mem_sdiff.mp hi
          obtain ⟨b, hb, hfb⟩ := hf_mem.2.1 i hiJ
          rcases Finset.mem_insert.mp hb with rfl | hbS
          · exact absurd (hfΦ ▸ Finset.mem_filter.mpr ⟨hiJ, hfb⟩) hiT
          · exact ⟨b, hbS, by simp [hiT, hfb]⟩
        · intro b hbS; have hba : b ≠ a := fun h ↦ ha (h ▸ hbS)
          rw [← hf_mem.2.2 b (Finset.mem_insert_of_mem hbS)]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          by_cases hiT : i ∈ T <;> simp [hiT, hfa_of, hba.symm]
        · ext i; by_cases hiT : i ∈ T <;> simp [hiT, hfa_of]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
      Nat.multinomial_insert ha, hsum]

/-- Under `semiRandomMeasure S t`, the square-count vector `fun ω v ↦ squareCount ω v` has
law `TauCeti.Probability.multinomialMeasure t (TauCeti.Probability.uniformSimplex V)`. -/
theorem hasLaw_squareCounts_multinomialMeasure {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (S : SemiRandomStrategy V) (t : ℕ) :
    HasLaw (fun ω : Fin t → V × V ↦ fun v : V ↦ squareCount ω v)
      (TauCeti.Probability.multinomialMeasure t (TauCeti.Probability.uniformSimplex V))
      (semiRandomMeasure S t) := by
  have hmeas : Measurable (fun ω : Fin t → V × V ↦ fun v : V ↦ squareCount ω v) :=
    measurable_of_finite _
  refine ⟨hmeas.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  have hmeas_sq : Measurable (fun ω : Fin t → V × V ↦ fun s : Fin t ↦ (ω s).1) :=
    measurable_pi_iff.mpr fun s ↦ measurable_fst.comp (measurable_pi_apply s)
  rw [Measure.map_apply hmeas (measurableSet_singleton k),
    show (fun ω : Fin t → V × V ↦ fun v : V ↦ squareCount ω v) =
      (fun uSeq : Fin t → V ↦ fun v : V ↦ #{s : Fin t | uSeq s = v}) ∘
        (fun ω : Fin t → V × V ↦ fun s : Fin t ↦ (ω s).1) from rfl, Set.preimage_comp,
    ← Measure.map_apply hmeas_sq (Set.toFinite _).measurableSet, semiRandomMeasure_def,
    PMF.toMeasure_map _ _ hmeas_sq, map_squares_semiRandomPMF, PMF.toMeasure_apply_fintype,
    TauCeti.Probability.multinomialMeasure_singleton]
  have hpow_prod :
      (∏ v : V, ((TauCeti.Probability.uniformSimplex V).weights v : ℝ≥0∞) ^ k v) =
        ((Fintype.card V : ℝ≥0∞)⁻¹) ^ (∑ v : V, k v) := by
    simp [Finset.prod_pow_eq_pow_sum]
  by_cases hsum : ∑ v : V, k v = t
  · rw [ite_eq_left hsum, TauCeti.Probability.multinomialWeight_def, hpow_prod, hsum]
    have hcard_eq : #(Finset.univ.filter fun uSeq : Fin t → V ↦
          (fun v : V ↦ #{s : Fin t | uSeq s = v}) = k) = Nat.multinomial Finset.univ k := by
      rw [← card_countFinset_eq_multinomial (Finset.univ : Finset V) k
        (Finset.univ : Finset (Fin t)) (by simpa using hsum)]
      refine Finset.card_bij (fun uSeq _ s ↦ some (uSeq s)) ?_ ?_ ?_
      · intro uSeq huSeq; rw [mem_countFinset]
        refine ⟨fun _ h ↦ absurd (Finset.mem_univ _) h, fun s _ ↦ ⟨uSeq s, Finset.mem_univ _, rfl⟩,
          fun v _ ↦ ?_⟩
        rw [← congrFun (Finset.mem_filter.mp huSeq).2 v]; simp only [Option.some.injEq]
      · intro u₁ _ u₂ _ heq; ext s; exact Option.some.inj (congrFun heq s)
      · intro f hf; rw [mem_countFinset] at hf
        have hex (s : Fin t) : ∃ v : V, f s = some v := by
          obtain ⟨v, _, hv⟩ := hf.2.1 s (Finset.mem_univ _); exact ⟨v, hv⟩
        refine ⟨fun s ↦ (hex s).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          funext fun v ↦ ?_⟩, funext fun s ↦ (hex s).choose_spec.symm⟩
        rw [← hf.2.2 v (Finset.mem_univ _)]; congr 1; ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hs ↦ hs ▸ (hex s).choose_spec,
          fun hs ↦ Option.some.inj ((hex s).choose_spec.symm.trans hs)⟩
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, uniformPMF_apply,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_eq]
  · rw [ite_eq_right hsum]; refine Finset.sum_eq_zero fun uSeq _ ↦ ?_
    have hne : (fun v : V ↦ #{s : Fin t | uSeq s = v}) ≠ k := fun heq ↦ hsum <| by
      rw [← heq]; simpa [squareCount_def] using sum_squareCount_eq (fun s ↦ (uSeq s, uSeq s))
    simp [hne]

/-- Pushforward of `semiRandomMeasure S t` by the square-count vector equals
`TauCeti.Probability.multinomialMeasure t (TauCeti.Probability.uniformSimplex V)`. -/
lemma map_squareCounts_semiRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (S : SemiRandomStrategy V) (t : ℕ) :
    (semiRandomMeasure S t).map (fun ω v ↦ squareCount ω v) =
      TauCeti.Probability.multinomialMeasure t (TauCeti.Probability.uniformSimplex V) :=
  (hasLaw_squareCounts_multinomialMeasure S t).map_eq

/-- Regardless of player strategy, for every vertex `v : V`, `squareCount ω v` has the binomial
law `Bin(t, unifProb V)` under `semiRandomMeasure S t`. -/
theorem hasLaw_squareCount_semiRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (S : SemiRandomStrategy V) (t : ℕ) (v : V) :
    HasLaw (fun ω : Fin t → V × V ↦ squareCount ω v) Bin(t, unifProb V)
      (semiRandomMeasure S t) := by
  have heval : HasLaw (fun k : V → ℕ ↦ k v) Bin(t, unifProb V)
      (TauCeti.Probability.multinomialMeasure t (TauCeti.Probability.uniformSimplex V)) :=
    ⟨(measurable_pi_apply v).aemeasurable, by
      rw [TauCeti.Probability.map_eval_multinomialMeasure,
        multinomialCellProbability_uniformSimplex]⟩
  exact heval.comp (hasLaw_squareCounts_multinomialMeasure S t)

end SquareLaws

/-! ### 4. Predictable Filtration Upper Bound -/

section PredictableBound

/-- Predictable filtration upper bound (PMF outer-measure form): for any `T : Finset (Fin t)` and
predictable vertex-finset family `A` with `#(A s h) ≤ L`, the probability that
`(ω s).1 ∈ A s (prefixTraj ω s)` for every `s ∈ T` is at most
`((L : ℝ≥0∞) / Fintype.card V) ^ #T`. -/
theorem semiRandomPMF_prob_forall_mem_le {V : Type*} [Fintype V] [Nonempty V]
    (S : SemiRandomStrategy V) :
    ∀ (t : ℕ) (T : Finset (Fin t)) (A : (s : Fin t) → (Fin s.1 → V × V) → Finset V) (L : ℕ),
      (∀ s h, #(A s h) ≤ L) →
      (semiRandomPMF S t).toOuterMeasure {ω | ∀ s ∈ T, (ω s).1 ∈ A s (prefixTraj ω s)} ≤
        ((L : ℝ≥0∞) / Fintype.card V) ^ #T
  | 0, T, _, _, _ => by
    have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun s _ ↦ Fin.elim0 s
    subst hT; simp only [Finset.card_empty, pow_zero]
    exact (semiRandomPMF S 0).toOuterMeasure.mono (Set.subset_univ _) |>.trans_eq
      ((semiRandomPMF S 0).toOuterMeasure_apply_eq_one_iff _ |>.mpr (Set.subset_univ _))
  | t + 1, T, A, L, hAL => by
    classical
    let T' : Finset (Fin t) := T.preimage Fin.castSucc (Fin.castSucc_injective t).injOn
    let A' : (s : Fin t) → (Fin s.1 → V × V) → Finset V := fun s h ↦ A s.castSucc h
    have hAL' : ∀ s h, #(A' s h) ≤ L := fun s h ↦ hAL s.castSucc h
    by_cases hlast : Fin.last t ∈ T
    · have hT : T = insert (Fin.last t) (T'.map Fin.castSuccEmb) := by
        ext s; cases s using Fin.lastCases with
        | cast s => simp [T', Fin.castSucc_ne_last]
        | last => simp [hlast, Fin.castSucc_ne_last]
      rw [show #T = #T' + 1 by
        rw [hT, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map],
        pow_succ]
      let E' : Set (Fin t → V × V) := {h | ∀ s ∈ T', (h s).1 ∈ A' s (prefixTraj h s)}
      have hcalc : (semiRandomPMF S (t + 1)).toOuterMeasure
            {ω | ∀ s ∈ T, (ω s).1 ∈ A s (prefixTraj ω s)} =
          ∑ h : Fin t → V × V, if h ∈ E' then
            semiRandomPMF S t h * ((#(A (Fin.last t) h) : ℝ≥0∞) / Fintype.card V) else 0 := by
        rw [PMF.toOuterMeasure_apply_fintype, sum_fin_snoc]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hmem_iff (u v : V) :
            (Fin.snoc h (u, v) ∈ {ω | ∀ s ∈ T, (ω s).1 ∈ A s (prefixTraj ω s)}) ↔
              (h ∈ E' ∧ u ∈ A (Fin.last t) h) := by
          simp only [Set.mem_ofPred_eq, E', A']; rw [hT, Finset.forall_mem_insert]
          simp only [Fin.snoc_last, prefixTraj_snoc_last, Finset.forall_mem_map,
            Fin.castSuccEmb_apply, Fin.snoc_castSucc, prefixTraj_snoc_castSucc]; exact and_comm
        by_cases hh : h ∈ E'
        · simp only [hh, ite_true, Set.indicator_apply, hmem_iff, true_and]
          have hmove (u : V) : ∑ v : V, S.move t h u v = 1 :=
            (tsum_fintype _).symm.trans (S.move t h u).tsum_coe
          rw [← show (∑ u : V, (if u ∈ A (Fin.last t) h then
                semiRandomPMF S t h * (Fintype.card V : ℝ≥0∞)⁻¹ else 0)) =
              semiRandomPMF S t h * ((#(A (Fin.last t) h) : ℝ≥0∞) / Fintype.card V) by
            have hfilt : (Finset.univ.filter fun u : V ↦ u ∈ A (Fin.last t) h) =
                A (Fin.last t) h := by ext u; simp
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hu : u ∈ A (Fin.last t) h
          · simp only [hu, ite_true, semiRandomPMF_succ_apply, Fin.init_snoc, Fin.snoc_last]
            simp_rw [mul_assoc, ← Finset.mul_sum, hmove, mul_one]
          · simp [hu]
        · simp [hh, hmem_iff]
      calc
        (semiRandomPMF S (t + 1)).toOuterMeasure {ω | ∀ s ∈ T, (ω s).1 ∈ A s (prefixTraj ω s)}
          ≤ ∑ h : Fin t → V × V, (if h ∈ E' then semiRandomPMF S t h else 0) *
              ((L : ℝ≥0∞) / Fintype.card V) := by
            rw [hcalc]; refine Finset.sum_le_sum fun h _ ↦ ?_; split_ifs with hh
            · exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right
                (Nat.cast_le.mpr (hAL (Fin.last t) h)) _) bot_le
            · simp
        _ = (semiRandomPMF S t).toOuterMeasure E' * ((L : ℝ≥0∞) / Fintype.card V) := by
            rw [← Finset.sum_mul, PMF.toOuterMeasure_apply_fintype]; congr 1
            exact Finset.sum_congr rfl fun h _ ↦ by by_cases hh : h ∈ E' <;> simp [hh]
        _ ≤ ((L : ℝ≥0∞) / Fintype.card V) ^ #T' * ((L : ℝ≥0∞) / Fintype.card V) :=
            mul_le_mul_of_nonneg_right (semiRandomPMF_prob_forall_mem_le S t T' A' L hAL') bot_le
    · have hT : T = T'.map Fin.castSuccEmb := by ext s; cases s using Fin.lastCases with
        | cast s => simp [T']
        | last => simp [hlast, Fin.castSucc_ne_last]
      rw [show #T = #T' by rw [hT, Finset.card_map]]
      rw [show {ω : Fin (t + 1) → V × V | ∀ s ∈ T, (ω s).1 ∈ A s (prefixTraj ω s)} =
          Fin.init ⁻¹' {h : Fin t → V × V | ∀ s ∈ T', (h s).1 ∈ A' s (prefixTraj h s)} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, A']
        rw [hT, Finset.forall_mem_map]; simp [Fin.init, prefixTraj_castSucc],
        ← PMF.toOuterMeasure_map_apply, semiRandomPMF_init]
      exact semiRandomPMF_prob_forall_mem_le S t T' A' L hAL'

/-- Predictable filtration upper bound (real measure form): for any `T : Finset (Fin t)` and
predictable vertex-finset family `A` with `#(A s h) ≤ L`, the probability that
`(ω s).1 ∈ A s (prefixTraj ω s)` for every `s ∈ T` is at most `((L : ℝ) / Fintype.card V) ^ #T`. -/
lemma semiRandomMeasure_real_forall_mem_le {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (S : SemiRandomStrategy V) {t : ℕ}
    (T : Finset (Fin t)) (A : (s : Fin t) → (Fin s.1 → V × V) → Finset V) (L : ℕ)
    (hAL : ∀ s h, #(A s h) ≤ L) :
    (semiRandomMeasure S t).real {ω | ∀ s ∈ T, (ω s).1 ∈ A s (prefixTraj ω s)} ≤
      ((L : ℝ) / Fintype.card V) ^ #T := by
  rw [measureReal_def, semiRandomMeasure_def, PMF.toMeasure_apply_eq_toOuterMeasure]
  refine (ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top L)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
    (semiRandomPMF_prob_forall_mem_le S t T A L hAL)).trans_eq ?_
  simp [ENNReal.toReal_pow, ENNReal.toReal_div]

/-- Predictable exceedance upper bound: for any `m : ℕ` and predictable vertex-finset family `A`
with `#(A s h) ≤ L`, the probability that at least `m` squares satisfy
`(ω s).1 ∈ A s (prefixTraj ω s)` is at most `(t.choose m : ℝ) * ((L : ℝ) / Fintype.card V) ^ m`. -/
theorem semiRandomMeasure_real_card_predictable_ge_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] (S : SemiRandomStrategy V)
    {t : ℕ} (A : (s : Fin t) → (Fin s.1 → V × V) → Finset V) (L m : ℕ)
    (hAL : ∀ s h, #(A s h) ≤ L) :
    (semiRandomMeasure S t).real {ω | m ≤ #{s : Fin t | (ω s).1 ∈ A s (prefixTraj ω s)}} ≤
      (t.choose m : ℝ) * ((L : ℝ) / Fintype.card V) ^ m := by
  let K : Finset (Finset (Fin t)) := (Finset.univ : Finset (Fin t)).powersetCard m
  have hsub : {ω : Fin t → V × V | m ≤ #{s : Fin t | (ω s).1 ∈ A s (prefixTraj ω s)}} ⊆
      ⋃ T ∈ K, {ω : Fin t → V × V | ∀ s ∈ T, (ω s).1 ∈ A s (prefixTraj ω s)} := fun ω hω ↦ by
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hω
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩)
      fun s hs ↦ (Finset.mem_filter.mp (hTsub hs)).2
  calc
    (semiRandomMeasure S t).real {ω | m ≤ #{s : Fin t | (ω s).1 ∈ A s (prefixTraj ω s)}}
      ≤ (semiRandomMeasure S t).real (⋃ T ∈ K, {ω | ∀ s ∈ T, (ω s).1 ∈ A s (prefixTraj ω s)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ T ∈ K, (semiRandomMeasure S t).real {ω | ∀ s ∈ T, (ω s).1 ∈ A s (prefixTraj ω s)} :=
        measureReal_biUnion_finset_le K _
    _ ≤ ∑ _T ∈ K, ((L : ℝ) / Fintype.card V) ^ m := Finset.sum_le_sum fun T hT ↦ by
        simpa [(Finset.mem_powersetCard.mp hT).2] using
          semiRandomMeasure_real_forall_mem_le S T A L hAL
    _ = (t.choose m : ℝ) * ((L : ℝ) / Fintype.card V) ^ m := by simp [K, Finset.card_powersetCard]

end PredictableBound

/-! ### 5. General Finite-n Expected Clique-Count Upper Bound -/

section ExpectedCliques

/-- The number of `r`-cliques in a simple graph `G`. -/
noncomputable def cliqueFinsetCount {V : Type*} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  (G.cliqueSet r).ncard

/-- Definitional unfolding of `SimpleGraph.cliqueFinsetCount`. -/
lemma cliqueFinsetCount_def {V : Type*} (r : ℕ) (G : SimpleGraph V) :
    cliqueFinsetCount r G = (G.cliqueSet r).ncard := rfl

/-- Identification of `SimpleGraph.cliqueFinsetCount` with `#(G.cliqueFinset r)`. -/
lemma cliqueFinsetCount_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueFinsetCount r G = #(G.cliqueFinset r) := by
  rw [cliqueFinsetCount_def, ← G.coe_cliqueFinset r, Set.ncard_coe_finset]

/-- Identification of `SimpleGraph.cliqueFinsetCount` with the filtered count of `r`-cliques. -/
lemma cliqueFinsetCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueFinsetCount r G = #{S : Finset V | #S = r ∧ G.IsClique (S : Set V)} := by
  rw [cliqueFinsetCount_eq_card_cliqueFinset]; congr 1; ext S
  simp [mem_cliqueFinset_iff, isNClique_iff, and_comm]

/-- Monotonicity of `SimpleGraph.cliqueFinsetCount` under subgraph inclusion. -/
lemma cliqueFinsetCount_mono {V : Type*} [Finite V] {r : ℕ} {G H : SimpleGraph V} (h : G ≤ H) :
    cliqueFinsetCount r G ≤ cliqueFinsetCount r H :=
  Set.ncard_le_ncard (cliqueSet_mono h) (Set.toFinite _)

/-- The empty graph `⊥` has zero `r`-cliques for every `1 < r`. -/
@[simp, grind =] lemma cliqueFinsetCount_bot {V : Type*} {r : ℕ} (hr : 1 < r) :
    cliqueFinsetCount r (⊥ : SimpleGraph V) = 0 := by
  simp [cliqueFinsetCount_def, cliqueSet_bot hr]

/-- The number of `2`-cliques equals the number of edges. -/
lemma cliqueFinsetCount_two_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : cliqueFinsetCount 2 G = #G.edgeFinset := by
  classical
  rw [cliqueFinsetCount_eq_card_cliqueFinset]; symm
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he; rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at he; rw [mem_cliqueFinset_iff, Sym2.toFinset_mk_eq]
    exact ⟨by simpa [isClique_pair] using fun _ ↦ he, Finset.card_pair he.ne⟩
  · intro e₁ he₁ e₂ he₂ heq; rw [mem_edgeFinset] at he₁ he₂
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have hne₁ : a₁ ≠ b₁ := G.not_isDiag_of_mem_edgeSet he₁
    simp only [Sym2.toFinset_mk_eq, Finset.ext_iff, Finset.mem_insert,
      Finset.mem_singleton] at heq
    rcases (heq a₁).mp (Or.inl rfl) with rfl | rfl
    · rcases (heq b₁).mp (Or.inr rfl) with rfl | rfl
      · exact absurd rfl hne₁
      · rfl
    · rcases (heq b₁).mp (Or.inr rfl) with rfl | rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne₁
  · intro S hS; rw [mem_cliqueFinset_iff, isNClique_iff] at hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
    exact ⟨s(a, b), mem_edgeFinset.mpr (isClique_pair.mp (by simpa using hS.1) hab),
      Sym2.toFinset_mk_eq⟩

private lemma cliqueFinsetCount_sup_edge_le {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    cliqueFinsetCount (r + 1) (G ⊔ SimpleGraph.edge u v) ≤
      cliqueFinsetCount (r + 1) G + #{C : Finset V | G.IsNClique r C ∧ u ∈ C} := by
  classical
  rw [cliqueFinsetCount_eq_card_cliqueFinset, cliqueFinsetCount_eq_card_cliqueFinset]
  let A := ((G ⊔ SimpleGraph.edge u v).cliqueFinset (r + 1)).filter (fun C ↦ G.IsNClique (r + 1) C)
  let B := ((G ⊔ SimpleGraph.edge u v).cliqueFinset (r + 1)).filter
    (fun C ↦ ¬ G.IsNClique (r + 1) C)
  have hsplit : #((G ⊔ SimpleGraph.edge u v).cliqueFinset (r + 1)) = #A + #B :=
    (Finset.card_filter_add_card_filter_not (s := (G ⊔ SimpleGraph.edge u v).cliqueFinset (r + 1))
      (fun C ↦ G.IsNClique (r + 1) C)).symm
  have hA : #A ≤ #(G.cliqueFinset (r + 1)) :=
    Finset.card_le_card fun C hC ↦ mem_cliqueFinset_iff.mpr (Finset.mem_filter.mp hC).2
  have hu_mem : ∀ C ∈ B, u ∈ C := fun C hC ↦ by
    have hC' := Finset.mem_filter.mp hC; have hNC := mem_cliqueFinset_iff.mp hC'.1; by_contra huC
    exact hC'.2 ⟨(sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr huC)) ▸
      hNC.isClique.sdiff_of_sup_edge, hNC.card_eq⟩
  have hv_mem : ∀ C ∈ B, v ∈ C := fun C hC ↦ by
    have hC' := Finset.mem_filter.mp hC
    have hNC : (G ⊔ SimpleGraph.edge v u).IsNClique (r + 1) C := by
      simpa [edge_comm] using mem_cliqueFinset_iff.mp hC'.1
    by_contra hvC
    exact hC'.2 ⟨(sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hvC)) ▸
      hNC.isClique.sdiff_of_sup_edge, hNC.card_eq⟩
  have hB : #B ≤ #{C : Finset V | G.IsNClique r C ∧ u ∈ C} := by
    by_cases hBne : B.Nonempty
    · have hne : u ≠ v := by
        rintro rfl; obtain ⟨C, hC⟩ := hBne; have hC' := Finset.mem_filter.mp hC
        exact hC'.2 (by simpa [sup_edge_self] using mem_cliqueFinset_iff.mp hC'.1)
      refine Finset.card_le_card_of_injOn (fun C ↦ C.erase v) (fun C hC ↦ ?_)
        (fun C₁ hC₁ C₂ hC₂ heq ↦ by dsimp only at heq; rw [← Finset.insert_erase
          (hv_mem C₁ hC₁), ← Finset.insert_erase (hv_mem C₂ hC₂), heq])
      have hNC : (G ⊔ SimpleGraph.edge v u).IsNClique (r + 1) C := by
        simpa [edge_comm] using mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hC).1
      have hEr := hNC.erase_of_sup_edge_of_mem (hv_mem C hC)
      simp only [Nat.add_sub_cancel] at hEr
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hEr, Finset.mem_erase.mpr ⟨hne, hu_mem C hC⟩⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.card_empty]; exact Nat.zero_le _
  omega

private lemma sum_card_clique_mem_eq {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, #{C : Finset V | G.IsNClique r C ∧ u ∈ C} = r * cliqueFinsetCount r G := by
  classical
  rw [cliqueFinsetCount_eq_card_cliqueFinset]
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have h1 (C : Finset V) : (∑ u : V, if G.IsNClique r C ∧ u ∈ C then (1 : ℕ) else 0) =
      if G.IsNClique r C then #C else 0 := by by_cases hC : G.IsNClique r C <;> simp [hC]
  simp_rw [h1, ← Finset.sum_filter]
  have hcl : (∑ C ∈ (Finset.univ.filter fun C : Finset V ↦ G.IsNClique r C), #C) =
      ∑ _C ∈ G.cliqueFinset r, r :=
    Finset.sum_congr (by ext C; simp) fun C hC ↦ (mem_cliqueFinset_iff.mp hC).card_eq
  rw [hcl, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma add_mul_pow_pred_le_succ_pow (r t : ℕ) (hr : 2 ≤ r) :
    (t : ℝ) ^ r + (r : ℝ) * (t : ℝ) ^ (r - 1) ≤ ((t + 1 : ℕ) : ℝ) ^ r := by
  have hsub : ({r - 1, r} : Finset ℕ) ⊆ Finset.range (r + 1) := by
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hj']; exact Finset.mem_range.mpr (by omega)
  rw [show ((t + 1 : ℕ) : ℝ) ^ r = ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (t : ℝ) ^ j by
    rw [Nat.cast_add, Nat.cast_one, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
  rw [Finset.sum_pair (by omega : r - 1 ≠ r), Nat.choose_self, Nat.cast_one, one_mul,
    show r.choose (r - 1) = r from by
      rw [← Nat.choose_symm (by omega : r - 1 ≤ r), Nat.sub_sub_self (by omega),
        Nat.choose_one_right]]
  ring_nf; rfl

private lemma sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, (p a).toReal = 1 := by
  have h : ∑ a : α, p a = 1 := (tsum_fintype _).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, h, ENNReal.toReal_one]

/-- General finite-$n$ expected clique-count upper bound: for all `r ≥ 2`, `t : ℕ`, and any
semi-random strategy `S`, the expected number of `r`-cliques in `trajectoryGraph ω` under
`semiRandomMeasure S t` is at most `(t : ℝ) ^ (r - 1) / (Fintype.card V : ℝ) ^ (r - 2)`. -/
theorem integral_cliqueFinsetCount_semiRandomMeasure_le {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {r : ℕ} (hr : 2 ≤ r) (t : ℕ)
    (S : SemiRandomStrategy V) :
    ∫ ω, (cliqueFinsetCount r (trajectoryGraph ω) : ℝ) ∂(semiRandomMeasure S t) ≤
      (t : ℝ) ^ (r - 1) / (Fintype.card V : ℝ) ^ (r - 2) := by
  classical
  induction r, hr using Nat.le_induction generalizing t S with
  | base =>
    simp only [Nat.sub_self, pow_zero, div_one, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    have hle : ∀ ω : Fin t → V × V, (cliqueFinsetCount 2 (trajectoryGraph ω) : ℝ) ≤ (t : ℝ) := by
      intro ω; rw [cliqueFinsetCount_two_eq_card_edgeFinset]; exact_mod_cast card_edgeFinset_le ω
    exact (integral_mono Integrable.of_finite (integrable_const _) hle).trans (by simp)
  | succ r hr ih =>
    induction t with
    | zero =>
      simp_rw [show ∀ ω : Fin 0 → V × V, (cliqueFinsetCount (r + 1) (trajectoryGraph ω) : ℝ) = 0
        from fun ω ↦ by simp [trajectoryGraph_zero, cliqueFinsetCount_bot (by omega : 1 < r + 1)]]
      rw [integral_zero]
      exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
    | succ t iht =>
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hinner (h : Fin t → V × V) :
          (∑ u : V, (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (S.move t h u v).toReal *
              (cliqueFinsetCount (r + 1) (trajectoryGraph (Fin.snoc h (u, v))) : ℝ)) ≤
            (cliqueFinsetCount (r + 1) (trajectoryGraph h) : ℝ) +
              ((r : ℝ) / Fintype.card V) * (cliqueFinsetCount r (trajectoryGraph h) : ℝ) :=
        calc
          ∑ u : V, (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (S.move t h u v).toReal *
              (cliqueFinsetCount (r + 1) (trajectoryGraph (Fin.snoc h (u, v))) : ℝ)
            ≤ ∑ u : V, (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (S.move t h u v).toReal *
                ((cliqueFinsetCount (r + 1) (trajectoryGraph h) : ℝ) +
                  (#{C : Finset V | (trajectoryGraph h).IsNClique r C ∧ u ∈ C} : ℝ)) :=
              Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦
                mul_le_mul_of_nonneg_left (by
                  rw [trajectoryGraph_snoc]
                  exact_mod_cast cliqueFinsetCount_sup_edge_le r (trajectoryGraph h) u v)
                  ENNReal.toReal_nonneg) (by positivity)
          _ = ∑ u : V, (Fintype.card V : ℝ)⁻¹ *
                ((cliqueFinsetCount (r + 1) (trajectoryGraph h) : ℝ) +
                  (#{C : Finset V | (trajectoryGraph h).IsNClique r C ∧ u ∈ C} : ℝ)) :=
              Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]
          _ = (cliqueFinsetCount (r + 1) (trajectoryGraph h) : ℝ) + (Fintype.card V : ℝ)⁻¹ *
                ∑ u : V, (#{C : Finset V | (trajectoryGraph h).IsNClique r C ∧ u ∈ C} : ℝ) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]
              rw [← mul_assoc, inv_mul_cancel₀ hVpos.ne', one_mul]
          _ = _ := by
              rw [show ∑ u : V, (#{C : Finset V | (trajectoryGraph h).IsNClique r C ∧ u ∈ C} :
                ℝ) = (r : ℝ) * (cliqueFinsetCount r (trajectoryGraph h) : ℝ) by
                  exact_mod_cast sum_card_clique_mem_eq r (trajectoryGraph h), div_eq_mul_inv]; ring
      have hstep : ∫ ω, (cliqueFinsetCount (r + 1) (trajectoryGraph ω) : ℝ)
            ∂(semiRandomMeasure S (t + 1)) ≤
          ∫ h, (cliqueFinsetCount (r + 1) (trajectoryGraph h) : ℝ) ∂(semiRandomMeasure S t) +
            ((r : ℝ) / Fintype.card V) *
              ∫ h, (cliqueFinsetCount r (trajectoryGraph h) : ℝ) ∂(semiRandomMeasure S t) := by
        rw [semiRandomMeasure_def, PMF.integral_eq_sum]; simp_rw [smul_eq_mul]; rw [sum_fin_snoc]
        calc
          ∑ h : Fin t → V × V, ∑ u : V, ∑ v : V,
              (semiRandomPMF S (t + 1) (Fin.snoc h (u, v))).toReal *
                (cliqueFinsetCount (r + 1) (trajectoryGraph (Fin.snoc h (u, v))) : ℝ)
            = ∑ h : Fin t → V × V, (semiRandomPMF S t h).toReal * ∑ u : V, (Fintype.card V : ℝ)⁻¹ *
                ∑ v : V, (S.move t h u v).toReal *
                  (cliqueFinsetCount (r + 1) (trajectoryGraph (Fin.snoc h (u, v))) : ℝ) := by
              refine Finset.sum_congr rfl fun h _ ↦ ?_; simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              rw [semiRandomPMF_succ_apply, Fin.init_snoc, Fin.snoc_last, ENNReal.toReal_mul,
                ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]; ring
          _ ≤ ∑ h : Fin t → V × V, (semiRandomPMF S t h).toReal *
                ((cliqueFinsetCount (r + 1) (trajectoryGraph h) : ℝ) +
                  ((r : ℝ) / Fintype.card V) * (cliqueFinsetCount r (trajectoryGraph h) : ℝ)) :=
              Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hinner h) ENNReal.toReal_nonneg
          _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, semiRandomMeasure_def, PMF.integral_eq_sum,
                smul_eq_mul]
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
      have hpow_V : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (r - 2) =
          (Fintype.card V : ℝ) ^ (r - 1) := by rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
      calc
        ∫ ω, (cliqueFinsetCount (r + 1) (trajectoryGraph ω) : ℝ) ∂(semiRandomMeasure S (t + 1))
          ≤ (t : ℝ) ^ ((r + 1) - 1) / (Fintype.card V : ℝ) ^ ((r + 1) - 2) +
              ((r : ℝ) / Fintype.card V) * ((t : ℝ) ^ (r - 1) / (Fintype.card V : ℝ) ^ (r - 2)) :=
            hstep.trans (add_le_add iht (mul_le_mul_of_nonneg_left (ih t S) (by positivity)))
        _ = ((t : ℝ) ^ r + (r : ℝ) * (t : ℝ) ^ (r - 1)) / (Fintype.card V : ℝ) ^ (r - 1) := by
            simp only [Nat.add_sub_cancel, show r + 1 - 2 = r - 1 by omega]
            rw [div_mul_div_comm, hpow_V, ← add_div]
        _ ≤ ((t + 1 : ℕ) : ℝ) ^ ((r + 1) - 1) / (Fintype.card V : ℝ) ^ ((r + 1) - 2) := by
            simp only [Nat.add_sub_cancel, show r + 1 - 2 = r - 1 by omega]
            exact div_le_div_of_nonneg_right (add_mul_pow_pred_le_succ_pow r t hr) (by positivity)

/-- Markov clique-containment upper bound: for `r ≥ 2`, `t : ℕ`, and any strategy `S`,
the probability that `trajectoryGraph ω` contains an `r`-clique is at most
`(t : ℝ) ^ (r - 1) / (Fintype.card V : ℝ) ^ (r - 2)`. -/
theorem semiRandomMeasure_real_not_cliqueFree_le {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {r : ℕ} (hr : 2 ≤ r) (t : ℕ)
    (S : SemiRandomStrategy V) :
    (semiRandomMeasure S t).real {ω | ¬ (trajectoryGraph ω).CliqueFree r} ≤
      (t : ℝ) ^ (r - 1) / (Fintype.card V : ℝ) ^ (r - 2) := by
  classical
  let E : Set (Fin t → V × V) := {ω | ¬ (trajectoryGraph ω).CliqueFree r}
  have hle : ∀ ω : Fin t → V × V,
      E.indicator (1 : (Fin t → V × V) → ℝ) ω ≤ (cliqueFinsetCount r (trajectoryGraph ω) : ℝ) := by
    intro ω; by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, Pi.one_apply]
      rw [cliqueFinsetCount_eq_card_cliqueFinset]
      exact_mod_cast Finset.card_pos.mpr
        (by rw [Finset.nonempty_iff_ne_empty, ne_eq, cliqueFinset_eq_empty_iff]; exact hω)
    · simp only [Set.indicator_of_notMem hω]; exact Nat.cast_nonneg _
  calc
    (semiRandomMeasure S t).real E =
        ∫ ω, E.indicator (1 : (Fin t → V × V) → ℝ) ω ∂(semiRandomMeasure S t) :=
      (integral_indicator_one (Set.toFinite E).measurableSet).symm
    _ ≤ ∫ ω, (cliqueFinsetCount r (trajectoryGraph ω) : ℝ) ∂(semiRandomMeasure S t) :=
      integral_mono Integrable.of_finite Integrable.of_finite hle
    _ ≤ (t : ℝ) ^ (r - 1) / (Fintype.card V : ℝ) ^ (r - 2) :=
      integral_cliqueFinsetCount_semiRandomMeasure_le hr t S

end ExpectedCliques

/-! ### 6. Non-Vacuity Witness on `Fin 3` -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 3` at horizon `t = 2` for the deterministic cyclic-shift
strategy `fun _ _ u ↦ u + 1`. -/
theorem exists_nontrivial_semiRandom_fin_three_witness :
    let S : SemiRandomStrategy (Fin 3) := SemiRandomStrategy.deterministic fun _ _ u ↦ u + 1
    let ω : Fin 2 → Fin 3 × Fin 3 := ![((0 : Fin 3), (1 : Fin 3)), ((2 : Fin 3), (0 : Fin 3))]
    Nontrivial (Fin 3) ∧ IsProbabilityMeasure (semiRandomMeasure S 2) ∧
      semiRandomPMF S 2 ω = (9 : ℝ≥0∞)⁻¹ ∧ squareCount ω 0 = 1 ∧ circleCount ω 0 = 1 ∧
      (trajectoryGraph ω).degree 0 = 2 ∧ #(trajectoryGraph ω).edgeFinset = 2 ∧
      (trajectoryGraph ω).CliqueFree 3 ∧
      (∫ ω', (cliqueFinsetCount 3 (trajectoryGraph ω') : ℝ) ∂(semiRandomMeasure S 2)) ≤
        (2 : ℝ) ^ 2 / 3 := by
  intro S ω
  have hpmf : semiRandomPMF S 2 ω = (9 : ℝ≥0∞)⁻¹ := by
    rw [semiRandomPMF_succ_apply, semiRandomPMF_succ_apply, show semiRandomPMF S 0
        (Fin.init (Fin.init ω)) = 1 by rw [show Fin.init (Fin.init ω) = Fin.elim0 from
          Subsingleton.elim _ _, semiRandomPMF_zero, PMF.pure_apply, ite_eq_left rfl],
      show S.move 0 (Fin.init (Fin.init ω)) (Fin.init ω (Fin.last 0)).1
        (Fin.init ω (Fin.last 0)).2 = 1 by
        rw [SemiRandomStrategy.deterministic_move, PMF.pure_apply, ite_eq_left (by decide)],
      show S.move 1 (Fin.init ω) (ω (Fin.last 1)).1 (ω (Fin.last 1)).2 = 1 by
        rw [SemiRandomStrategy.deterministic_move, PMF.pure_apply, ite_eq_left (by decide)],
      Fintype.card_fin]
    simp only [mul_one, one_mul, Nat.cast_ofNat]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hfree : (trajectoryGraph ω).CliqueFree 3 := fun C hC ↦ by
    have hCuniv := Finset.eq_univ_of_card C (by simpa [Fintype.card_fin] using hC.card_eq)
    have hadj : (trajectoryGraph ω).Adj (1 : Fin 3) 2 :=
      hC.isClique (by simp [hCuniv]) (by simp [hCuniv]) (by decide)
    revert hadj; decide
  have hint := integral_cliqueFinsetCount_semiRandomMeasure_le (V := Fin 3) (r := 3) (by decide) 2 S
  simp only [Fintype.card_fin, Nat.reduceSub, pow_one] at hint
  exact ⟨inferInstance, inferInstance, hpmf, by decide, by decide, by decide, by decide, hfree,
    hint⟩

end Witnesses

end SimpleGraph
