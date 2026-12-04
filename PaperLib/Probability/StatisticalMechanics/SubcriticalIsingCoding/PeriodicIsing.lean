module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.StatisticalMechanics.SubcriticalIsingCoding.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.StatisticalMechanics.IsingSpecification
import PaperLib.Probability.StatisticalMechanics.SubcriticalIsingCoding.BaseCases
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-!
# Periodic Graph Ising DLR Existence and Subcritical Finitary Coding

This module unifies infinite-volume ferromagnetic Ising phase transitions and subcritical finitary
factor-of-i.i.d. codings on connected locally finite $\mathbb{Z}^d$-periodic simple graphs
($d \ge 2$), covering both the nearest-neighbor integer lattice $\mathbb{G}_d$ and its line graph
$L(\mathbb{G}_d)$ as canonical instances:

1. **Periodic lattice graph actions and graph-distance cone disjointness**:
   `PaperLib.ProbabilityTheory.PeriodicGraphAction`,
   `PaperLib.ProbabilityTheory.SatisfiesGraphConeDisjoint`, and
   `PaperLib.ProbabilityTheory.IsActionTransInvariant`.
2. **Unconditional infinite-volume Ising DLR existence (standard Lean axioms)**:
   `PaperLib.ProbabilityTheory.exists_isIsingDLRMeasure` on every countable locally finite simple
   graph for all $\beta, h \in \mathbb{R}$, proved via weak-$*$ compactness from
   `PaperLib.Probability.StatisticalMechanics.IsingSpecification`.
3. **Canonical periodic actions on $\mathbb{G}_d$ and $L(\mathbb{G}_d)$ (standard Lean axioms)**:
   `PaperLib.ProbabilityTheory.intLatticePeriodicAction`,
   `PaperLib.ProbabilityTheory.intLatticeLineGraphPeriodicAction`,
   `PaperLib.ProbabilityTheory.connected_intLatticeGraph_lineGraph`, and
   `PaperLib.ProbabilityTheory.intBondDist_le_two_mul_lineGraph_dist`.
4. **Published periodic-graph Ising phase-transition and subcritical finitary coding pillar**:
   `PaperLib.ProbabilityTheory.subcritical_periodic_ising_finitary_coding`.
5. **Infinite-temperature base case and hypothesis-sharpness witnesses (standard Lean axioms)**:
   `PaperLib.ProbabilityTheory.exists_zero_beta_periodic_finitary_coding`,
   `PaperLib.ProbabilityTheory.isingDLRBetaC_bot_eq_top`,
   `PaperLib.ProbabilityTheory.not_periodic_betaC_lt_top_of_disconnected`, and
   `PaperLib.ProbabilityTheory.not_periodic_betaC_lt_top_dim_zero`.

## Main definitions

- `PaperLib.ProbabilityTheory.PeriodicGraphAction`: free cocompact $\mathbb{Z}^d$-action by graph
  automorphisms on a simple graph $G$.
- `PaperLib.ProbabilityTheory.SatisfiesGraphConeDisjoint`: linear cone disjointness with respect to
  graph distance $d_G$.
- `PaperLib.ProbabilityTheory.IsActionTransInvariant`: invariance of a random field under a
  `PeriodicGraphAction`.
- `PaperLib.ProbabilityTheory.intLatticePeriodicAction`: canonical $\mathbb{Z}^d$-action on
  $\mathbb{G}_d$.
- `PaperLib.ProbabilityTheory.intLatticeLineGraphPeriodicAction`: canonical $\mathbb{Z}^d$-action
  on $L(\mathbb{G}_d)$.

## Main results

- `PaperLib.ProbabilityTheory.exists_isIsingDLRMeasure` (standard Lean axioms).
- `PaperLib.ProbabilityTheory.connected_intLatticeGraph_lineGraph`,
  `PaperLib.ProbabilityTheory.intBondDist_le_two_mul_lineGraph_dist` (standard Lean axioms).
- `PaperLib.ProbabilityTheory.subcritical_periodic_ising_finitary_coding` (published megatheorem).
- `PaperLib.ProbabilityTheory.exists_zero_beta_periodic_finitary_coding`,
  `PaperLib.ProbabilityTheory.isingDLRBetaC_bot_eq_top`,
  `PaperLib.ProbabilityTheory.not_periodic_betaC_lt_top_of_disconnected`,
  `PaperLib.ProbabilityTheory.not_periodic_betaC_lt_top_dim_zero` (standard Lean axioms).

## References

- R. Peierls (1936), "On Ising's model of ferromagnetism",
  *Math. Proc. Cambridge Philos. Soc.* **32**, no. 3, 477–481
  (DOI: `10.1017/S0305004100019174`).
- J. L. Lebowitz and A. Martin-Löf (1972), "On the uniqueness of the equilibrium state for Ising
  spin systems", *Comm. Math. Phys.* **25**, no. 4, 276–282 (DOI: `10.1007/BF01877686`).
- F. Martinelli and E. Olivieri (1994), "Approach to equilibrium of Glauber dynamics in the one
  phase region. I. The attractive case", *Comm. Math. Phys.* **161**, no. 3, 447–486
  (DOI: `10.1007/BF02101929`).
- J. van den Berg and J. E. Steif (1999), "On the existence and nonexistence of finitary codings
  for a class of random fields", *Ann. Probab.* **27**, no. 3, 1501–1522
  (DOI: `10.1214/aop/1022677456`).
- H.-O. Georgii (2011), *Gibbs Measures and Phase Transitions*, 2nd ed., Walter de Gruyter
  (DOI: `10.1515/9783110250329`).
- H. Duminil-Copin and V. Tassion (2016), "A new proof of the sharpness of the phase transition
  for Bernoulli percolation and the Ising model", *Comm. Math. Phys.* **343**, no. 2, 725–745
  (DOI: `10.1007/s00220-015-2480-z`).
- S. Friedli and Y. Velenik (2017), *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press (DOI: `10.1017/9781316882603`).
- H. Duminil-Copin, A. Raoufi, and V. Tassion (2019), "Sharp phase transition for the
  random-cluster and Potts models via decision trees", *Ann. of Math.* (2) **189**, no. 1, 75–99
  (DOI: `10.4007/annals.2019.189.1.2`).
- Y. Spinka (2020), "Finitary codings for spatial mixing Markov random fields",
  *Ann. Probab.* **48**, no. 3, 1557–1591 (DOI: `10.1214/19-AOP1405`).
- J. Ding, J. Song, and R. Sun (2023), "A new correlation inequality for Ising models with
  external fields", *Probab. Theory Related Fields* **186**, no. 1–2, 477–492
  (DOI: `10.1007/s00440-022-01132-1`).
-/

public section

open Combinatorics.Grid MeasureTheory ProbabilityTheory
open scoped ENNReal PaperLib.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Periodic Lattice Graph Actions and Cone Disjointness -/

section PeriodicDefinitions

/-- A free, cocompact $\mathbb{Z}^d$-action by graph automorphisms on a simple graph $G$, modeling
a $\mathbb{Z}^d$-periodic lattice graph with a finite fundamental domain of orbit
representatives. -/
@[ext]
structure PeriodicGraphAction (d : ℕ) {V : Type*} (G : SimpleGraph V) where
  /-- Lattice translation automorphism `act z : G ≃g G` for each `z ∈ ℤ^d`. -/
  act : (Fin d → ℤ) → (G ≃g G)
  /-- Action of `0 ∈ ℤ^d` is the identity map on vertices. -/
  act_zero : ∀ v : V, act 0 v = v
  /-- Additivity of the lattice translation action. -/
  act_add : ∀ (z₁ z₂ : Fin d → ℤ) (v : V), act (z₁ + z₂) v = act z₁ (act z₂ v)
  /-- Freeness of the lattice translation action on vertices. -/
  act_free : ∀ (z : Fin d → ℤ) (v : V), act z v = v → z = 0
  /-- Finite fundamental domain of orbit representatives. -/
  fundamentalDomain : Finset V
  /-- Every vertex lies in the $\mathbb{Z}^d$-orbit of `fundamentalDomain`. -/
  exists_orbit_rep : ∀ v : V, ∃ z : Fin d → ℤ, ∃ u ∈ fundamentalDomain, act z u = v

/-- **Graph-distance linear cone disjointness**: $c > 0$, and `exploredPrefix seq u k` is disjoint
from `exploredPrefix seq v k` whenever $k < c \cdot d_G(u, v)$. -/
def SatisfiesGraphConeDisjoint {V I : Type*} [DecidableEq I] (G : SimpleGraph V)
    (seq : V → ℕ → I) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (u v : V) (k : ℕ), (k : ℝ) < c * (G.dist u v : ℝ) →
    Disjoint (exploredPrefix seq u k) (exploredPrefix seq v k)

/-- Definitional unfolding of `SatisfiesGraphConeDisjoint`. -/
lemma satisfiesGraphConeDisjoint_def {V I : Type*} [DecidableEq I] (G : SimpleGraph V)
    (seq : V → ℕ → I) (c : ℝ) :
    SatisfiesGraphConeDisjoint G seq c ↔
      0 < c ∧ ∀ (u v : V) (k : ℕ), (k : ℝ) < c * (G.dist u v : ℝ) →
        Disjoint (exploredPrefix seq u k) (exploredPrefix seq v k) := Iff.rfl

/-- **Action translation invariance** of a random field $Y : V \to \Omega \to \alpha$ under a
`PeriodicGraphAction` $A$ and measure $\mu$. -/
def IsActionTransInvariant {d : ℕ} {V Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {G : SimpleGraph V} (A : PeriodicGraphAction d G) (μ : Measure Ω) (Y : V → Ω → α) : Prop :=
  ∀ z : Fin d → ℤ,
    Measure.map (fun ω (v : V) ↦ Y (A.act z v) ω) μ =
      Measure.map (fun ω (v : V) ↦ Y v ω) μ

/-- Definitional unfolding of `IsActionTransInvariant`. -/
lemma isActionTransInvariant_def {d : ℕ} {V Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {G : SimpleGraph V} (A : PeriodicGraphAction d G) (μ : Measure Ω) (Y : V → Ω → α) :
    IsActionTransInvariant A μ Y ↔
      ∀ z : Fin d → ℤ,
        Measure.map (fun ω (v : V) ↦ Y (A.act z v) ω) μ =
          Measure.map (fun ω (v : V) ↦ Y v ω) μ := Iff.rfl

/-- Every vertex type carrying a `PeriodicGraphAction` is countable. -/
theorem PeriodicGraphAction.countable_vertices {d : ℕ} {V : Type*} {G : SimpleGraph V}
    (A : PeriodicGraphAction d G) : Countable V := by
  let f : (Fin d → ℤ) × A.fundamentalDomain → V := fun p ↦ A.act p.1 p.2.1
  have hsurj : Function.Surjective f := fun v ↦ by
    obtain ⟨z, u, hu, hzu⟩ := A.exists_orbit_rep v
    exact ⟨(z, ⟨u, hu⟩), hzu⟩
  exact hsurj.countable

end PeriodicDefinitions

/-! ### Section 2: Unconditional Infinite-Volume Ising DLR Existence -/

section DLRExistence

private lemma mem_iff_updateCoord_mem_of_spinComplement {V : Type*} {v : V} {A : Set (V → Bool)}
    (hA : MeasurableSet[spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v] A) :
    ∀ (ω : V → Bool) (b : Bool), updateCoord ω v b ∈ A ↔ ω ∈ A := by
  have hle : spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v ≤
      { MeasurableSet' := fun S ↦ ∀ (ω : V → Bool) (b : Bool), updateCoord ω v b ∈ S ↔ ω ∈ S
        measurableSet_empty := fun _ _ ↦ Iff.rfl
        measurableSet_compl := fun S hS ω b ↦ not_congr (hS ω b)
        measurableSet_iUnion := fun f hf ω b ↦ by
          simp only [Set.mem_iUnion]
          exact exists_congr fun n ↦ hf n ω b } := by
    rw [spinComplementMeasurableSpace_def]
    refine iSup₂_le fun u hu S hS ↦ ?_
    rcases hS with ⟨t, _, rfl⟩
    intro ω b
    have huv : u ≠ v := hu
    simp [updateCoord_of_ne huv]
  exact hle A hA

private lemma isingSiteField_graphAdjInteraction_eq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (h : ℝ) (v : V) (ω : V → Bool) :
    isingSiteField (graphAdjInteraction G) (fun _ ↦ h) v ω =
      h + isingGraphNeighborSum G v ω := by
  rw [isingSiteField_apply, isingGraphNeighborSum_def]
  congr 1
  rw [tsum_eq_sum (s := G.neighborFinset v)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hne : w ≠ v := (G.ne_of_adj hadj).symm
    simp [hne, hadj]
  · intro w hw
    have hnot : ¬ G.Adj v w := by simpa [SimpleGraph.mem_neighborFinset] using hw
    by_cases hne : w = v <;> simp [hne, hnot]

private lemma isingSiteKernel_real_singleton_eq_isingGraphCondProb {V : Type*} [Countable V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (β h : ℝ) (v : V)
    (ω : V → Bool) (b : Bool) :
    (isingSiteKernel β (graphAdjInteraction G) (fun _ ↦ h) v ω).real {b} =
      isingGraphCondProb G β h v ω b := by
  rw [isingSiteKernel_apply, latticeGibbsMeasure_real_apply (fun _ ↦ (Real.exp_pos _).le) {b}]
  simp only [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg]
  rw [isingSiteField_graphAdjInteraction_eq, isingGraphCondProb_def]
  cases b <;> simp only [Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
    Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)),
    add_zero, zero_add, isingSpin_true, isingSpin_false] <;> ring_nf

/-- **Unconditional Infinite-Volume Ising DLR Existence (standard Lean axioms)**: for every
countable locally finite simple graph $G$ and all $\beta, h \in \mathbb{R}$, there exists an
infinite-volume Ising DLR probability measure $\mu \in \mathcal{G}_{\mathrm{DLR}}(G, \beta, h)$. -/
theorem exists_isIsingDLRMeasure {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (β h : ℝ) :
    ∃ μ : Measure (V → Bool), IsIsingDLRMeasure G β h μ := by
  classical
  obtain ⟨μ, _, hvol⟩ := exists_isVolDLRCompatible_ising β
    (J := graphAdjInteraction G) (graphAdjInteraction_symm G)
    (graphAdjInteraction_summable_of_locallyFinite G) (fun _ ↦ h) (fun _ ↦ true)
  refine ⟨(μ : Measure (V → Bool)), ?_⟩
  rw [isIsingDLRMeasure_def]
  refine ⟨inferInstance, fun v b A hA ↦ ?_⟩
  have hA_meas : MeasurableSet A :=
    (spinComplementMeasurableSpace_le (fun u ↦ measurable_pi_apply u) v) A hA
  have hE_meas : MeasurableSet (A ∩ {ω : V → Bool | ω v = b}) :=
    hA_meas.inter
      (show MeasurableSet ((fun ω : V → Bool ↦ ω v) ⁻¹' {b}) from
        (measurable_pi_apply v) (measurableSet_singleton b))
  have hsite : IsSiteDLRCompatible (isingSiteKernel β (graphAdjInteraction G) (fun _ ↦ h))
      (μ : Measure (V → Bool)) := by
    have h1 := hvol.isSiteDLRCompatible_inducedSiteKernel
    have hkeq : inducedSiteKernel (isingVolKernel β (graphAdjInteraction G) (fun _ ↦ h)) =
        isingSiteKernel β (graphAdjInteraction G) (fun _ ↦ h) :=
      funext fun i ↦ inducedSiteKernel_isingVolKernel_eq β (graphAdjInteraction G) (fun _ ↦ h) i
    rwa [hkeq] at h1
  have hreal := isSiteDLRCompatible_iff_forall_measurableSet_real.mp hsite v
    (A ∩ {ω : V → Bool | ω v = b}) hE_meas
  rw [hreal, ← integral_indicator hA_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω]
    have hset : {x : Bool | updateCoord ω v x ∈ A ∩ {τ : V → Bool | τ v = b}} = {b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_singleton_iff, updateCoord_same,
        mem_iff_updateCoord_mem_of_spinComplement hA ω x, hω, true_and]
    rw [hset, isingSiteKernel_real_singleton_eq_isingGraphCondProb]
  · rw [Set.indicator_of_notMem hω]
    have hset : {x : Bool | updateCoord ω v x ∈ A ∩ {τ : V → Bool | τ v = b}} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
        mem_iff_updateCoord_mem_of_spinComplement hA ω x]
      exact fun hmem ↦ hω hmem.1
    rw [hset, measureReal_empty]

end DLRExistence

/-! ### Section 3: Canonical Periodic Actions on $\mathbb{G}_d$ and $L(\mathbb{G}_d)$ -/

section LatticeInstances

/-- Canonical free cocompact $\mathbb{Z}^d$-action on the integer lattice graph
`SimpleGraph.intLatticeGraph d` by lattice translations, with fundamental domain `{0}`. -/
def intLatticePeriodicAction (d : ℕ) : PeriodicGraphAction d (SimpleGraph.intLatticeGraph d) where
  act z := SimpleGraph.intLatticeTranslateIso z
  act_zero v := by simp only [SimpleGraph.intLatticeTranslateIso_apply, add_zero]
  act_add z₁ z₂ v := by
    change v + (z₁ + z₂) = (v + z₂) + z₁
    abel
  act_free z v hv := by
    change v + z = v at hv
    ext i
    have hi := congrFun hv i
    simp only [Pi.add_apply] at hi
    simp only [Pi.zero_apply]
    omega
  fundamentalDomain := {0}
  exists_orbit_rep v := ⟨v, 0, Finset.mem_singleton_self 0, by
    simp only [SimpleGraph.intLatticeTranslateIso_apply, zero_add]⟩

/-- Evaluation of `intLatticePeriodicAction d` at translation `z` and vertex `v`. -/
@[simp]
lemma intLatticePeriodicAction_act (d : ℕ) (z v : Fin d → ℤ) :
    (intLatticePeriodicAction d).act z v = v + z := by
  simp only [intLatticePeriodicAction, SimpleGraph.intLatticeTranslateIso_apply]

private lemma mem_edgeSet_map_add_iff {d : ℕ} (z : Fin d → ℤ) (e : Sym2 (Fin d → ℤ)) :
    Sym2.map (· + z) e ∈ (SimpleGraph.intLatticeGraph d).edgeSet ↔
      e ∈ (SimpleGraph.intLatticeGraph d).edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(u + z, v + z) ∈ (SimpleGraph.intLatticeGraph d).edgeSet ↔
      s(u, v) ∈ (SimpleGraph.intLatticeGraph d).edgeSet
    simp [SimpleGraph.mem_edgeSet, SimpleGraph.intLatticeGraph_adj]

private def intLatticeLineGraphTranslateIso {d : ℕ} (z : Fin d → ℤ) :
    (SimpleGraph.intLatticeGraph d).lineGraph ≃g (SimpleGraph.intLatticeGraph d).lineGraph where
  toFun e := ⟨Sym2.map (· + z) e.1, (mem_edgeSet_map_add_iff z e.1).mpr e.2⟩
  invFun e := ⟨Sym2.map (· + (-z)) e.1, (mem_edgeSet_map_add_iff (-z) e.1).mpr e.2⟩
  left_inv e := by
    apply Subtype.ext
    dsimp only
    rw [Sym2.map_map]
    have hid : ((· + (-z)) ∘ (· + z)) = id := funext fun u ↦ by simp
    rw [hid, Sym2.map_id]
    rfl
  right_inv e := by
    apply Subtype.ext
    dsimp only
    rw [Sym2.map_map]
    have hid : ((· + z) ∘ (· + (-z))) = id := funext fun u ↦ by simp
    rw [hid, Sym2.map_id]
    rfl
  map_rel_iff' := by
    intro e₁ e₂
    simp only [SimpleGraph.lineGraph_adj_iff_exists, ne_eq]
    constructor
    · rintro ⟨hne, w, hw1, hw2⟩
      refine ⟨fun h ↦ hne (by rw [h]), w - z, ?_, ?_⟩
      · rcases Sym2.mem_map.mp hw1 with ⟨u, hu, huw⟩
        have : u = w - z := eq_sub_of_add_eq huw
        rwa [← this]
      · rcases Sym2.mem_map.mp hw2 with ⟨u, hu, huw⟩
        have : u = w - z := eq_sub_of_add_eq huw
        rwa [← this]
    · rintro ⟨hne, w, hw1, hw2⟩
      refine ⟨fun h ↦ hne ?_, w + z,
        Sym2.mem_map.mpr ⟨w, hw1, rfl⟩, Sym2.mem_map.mpr ⟨w, hw2, rfl⟩⟩
      apply Subtype.ext
      have h' := congrArg (fun x : (SimpleGraph.intLatticeGraph d).edgeSet ↦
        Sym2.map (· + (-z)) x.1) h
      change Sym2.map (· + (-z)) (Sym2.map (· + z) e₁.1) =
        Sym2.map (· + (-z)) (Sym2.map (· + z) e₂.1) at h'
      rw [Sym2.map_map, Sym2.map_map] at h'
      have hid : ((· + (-z)) ∘ (· + z)) = id := funext fun u ↦ by simp
      simpa [hid] using h'

private lemma intAxisEdge_mem_edgeSet {d : ℕ} (i : Fin d) :
    s((0 : Fin d → ℤ), intAxisPoint d i 1) ∈ (SimpleGraph.intLatticeGraph d).edgeSet := by
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.intLatticeGraph_adj]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma exists_axis_translate_of_adj {d : ℕ} {u v : Fin d → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph d).Adj u v) :
    ∃ (z : Fin d → ℤ) (i : Fin d),
      s(u, v) = Sym2.map (· + z) s((0 : Fin d → ℤ), intAxisPoint d i 1) := by
  rw [SimpleGraph.intLatticeGraph_adj] at hadj
  have hex : ∃ i : Fin d, |u i - v i| = 1 ∧ ∀ j : Fin d, j ≠ i → u j = v j := by
    have hnat : ∑ i : Fin d, (u i - v i).natAbs = 1 := by
      have hcast : ((∑ i : Fin d, (u i - v i).natAbs : ℕ) : ℤ) = 1 := by
        simpa only [Nat.cast_sum, Int.natCast_natAbs] using hadj
      exact_mod_cast hcast
    obtain ⟨i, hi_mem, hi_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin d, (u i - v i).natAbs ≠ 0)
    have hsplit : (u i - v i).natAbs +
        ∑ j ∈ Finset.univ.erase i, (u j - v j).natAbs = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ (u j - v j).natAbs) hi_mem]
      exact hnat
    have hi1 : (u i - v i).natAbs = 1 := by omega
    have hsum0 : ∑ j ∈ Finset.univ.erase i, (u j - v j).natAbs = 0 := by omega
    refine ⟨i, by rw [← Int.natCast_natAbs, hi1]; rfl, fun j hji ↦ ?_⟩
    have hj0 : (u j - v j).natAbs = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hj0)
  obtain ⟨i, hi1, hrest⟩ := hex
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hi1 with hpos | hneg
  · refine ⟨v, i, ?_⟩
    change s(u, v) = s((0 : Fin d → ℤ) + v, intAxisPoint d i 1 + v)
    rw [zero_add, Sym2.eq_swap]
    have hu : intAxisPoint d i 1 + v = u := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji, hrest j hji]
    rw [hu]
  · refine ⟨u, i, ?_⟩
    change s(u, v) = s((0 : Fin d → ℤ) + u, intAxisPoint d i 1 + u)
    rw [zero_add]
    have hv : intAxisPoint d i 1 + u = v := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji, hrest j hji]
    rw [hv]

/-- Canonical free cocompact $\mathbb{Z}^d$-action on the line graph
`(SimpleGraph.intLatticeGraph d).lineGraph`, with $d$-element fundamental domain
`{s(0, e_i) | i : Fin d}`. -/
noncomputable def intLatticeLineGraphPeriodicAction (d : ℕ) :
    PeriodicGraphAction d (SimpleGraph.intLatticeGraph d).lineGraph where
  act z := intLatticeLineGraphTranslateIso z
  act_zero e := by
    apply Subtype.ext
    change Sym2.map (· + 0) e.1 = e.1
    have hid : (fun u : Fin d → ℤ ↦ u + 0) = id := funext add_zero
    rw [hid, Sym2.map_id]
    rfl
  act_add z₁ z₂ e := by
    apply Subtype.ext
    change Sym2.map (· + (z₁ + z₂)) e.1 = Sym2.map (· + z₁) (Sym2.map (· + z₂) e.1)
    rw [Sym2.map_map]
    congr 1
    ext u i
    simp [Pi.add_apply]
    abel
  act_free z e he := by
    have hval : Sym2.map (· + z) e.1 = e.1 := congrArg Subtype.val he
    have hsum := congrArg intBondEndpointSum hval
    induction heq : e.1 using Sym2.ind with
    | _ u v =>
      rw [heq] at hsum
      change intBondEndpointSum s(u + z, v + z) = intBondEndpointSum s(u, v) at hsum
      rw [intBondEndpointSum_mk, intBondEndpointSum_mk] at hsum
      ext i
      have hi := congrFun hsum i
      simp only [Pi.add_apply] at hi
      simp only [Pi.zero_apply]
      omega
  fundamentalDomain :=
    Finset.univ.image fun i : Fin d ↦
      (⟨s((0 : Fin d → ℤ), intAxisPoint d i 1), intAxisEdge_mem_edgeSet i⟩ :
        (SimpleGraph.intLatticeGraph d).edgeSet)
  exists_orbit_rep e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨z, i, hzi⟩ := exists_axis_translate_of_adj he
      refine ⟨z, ⟨s(0, intAxisPoint d i 1), intAxisEdge_mem_edgeSet i⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      apply Subtype.ext
      exact hzi.symm

/-- Evaluation of `intLatticeLineGraphPeriodicAction d` on an edge. -/
@[simp]
lemma intLatticeLineGraphPeriodicAction_act_val (d : ℕ) (z : Fin d → ℤ)
    (e : (SimpleGraph.intLatticeGraph d).edgeSet) :
    ((intLatticeLineGraphPeriodicAction d).act z e).1 = Sym2.map (· + z) e.1 := by rfl

private lemma lineGraph_reachable_of_mem {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {v : V} (hv1 : v ∈ e₁.1) (hv2 : v ∈ e₂.1) :
    G.lineGraph.Reachable e₁ e₂ := by
  by_cases h : e₁ = e₂
  · rw [h]
  · exact SimpleGraph.Adj.reachable
      (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h, v, hv1, hv2⟩)

private lemma lineGraph_reachable_of_walk {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {e₁ e₂ : G.edgeSet} (hu : u ∈ e₁.1) (hv : v ∈ e₂.1) :
    G.lineGraph.Reachable e₁ e₂ := by
  induction p generalizing e₁ with
  | nil => exact lineGraph_reachable_of_mem hu hv
  | @cons a b c hab q ih =>
    let e_ab : G.edgeSet := ⟨s(a, b), hab⟩
    have h1 : G.lineGraph.Reachable e₁ e_ab :=
      lineGraph_reachable_of_mem hu (Sym2.mem_mk_left a b)
    have h2 : G.lineGraph.Reachable e_ab e₂ := ih (Sym2.mem_mk_right a b) hv
    exact h1.trans h2

/-- For every integer dimension $d \ge 1$, the line graph
`(SimpleGraph.intLatticeGraph d).lineGraph` is connected. -/
theorem connected_intLatticeGraph_lineGraph {d : ℕ} (hd : 1 ≤ d) :
    (SimpleGraph.intLatticeGraph d).lineGraph.Connected := by
  have hpre : (SimpleGraph.intLatticeGraph d).lineGraph.Preconnected := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        obtain ⟨p⟩ := (SimpleGraph.connected_intLatticeGraph d) u₁ u₂
        exact lineGraph_reachable_of_walk p (Sym2.mem_mk_left u₁ v₁) (Sym2.mem_mk_left u₂ v₂)
  exact @SimpleGraph.Connected.mk _ _ hpre
    ⟨⟨s(0, intAxisPoint d ⟨0, hd⟩ 1), intAxisEdge_mem_edgeSet ⟨0, hd⟩⟩⟩

private lemma intL1Dist_eq_one_of_intLatticeGraph_adj {d : ℕ} {u v : Fin d → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph d).Adj u v) : intL1Dist u v = 1 := by
  rw [SimpleGraph.intLatticeGraph_adj] at hadj
  have hcast : (intL1Dist u v : ℤ) = 1 := by
    rw [intL1Dist_def, intL1Norm_def, Nat.cast_sum]
    simpa only [Int.natCast_natAbs, Pi.sub_apply] using hadj
  exact_mod_cast hcast

private lemma intBondDist_le_two_of_lineGraph_adj {d : ℕ}
    {e₁ e₂ : (SimpleGraph.intLatticeGraph d).edgeSet}
    (hadj : (SimpleGraph.intLatticeGraph d).lineGraph.Adj e₁ e₂) :
    intBondDist e₁.1 e₂.1 ≤ 2 := by
  obtain ⟨_, w, hw1, hw2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  obtain ⟨u₁, hu₁⟩ := Sym2.mem_iff_exists.mp hw1
  obtain ⟨u₂, hu₂⟩ := Sym2.mem_iff_exists.mp hw2
  have hadj1 : (SimpleGraph.intLatticeGraph d).Adj w u₁ := by
    have hmem := e₁.2
    rw [hu₁] at hmem
    exact hmem
  have hadj2 : (SimpleGraph.intLatticeGraph d).Adj w u₂ := by
    have hmem := e₂.2
    rw [hu₂] at hmem
    exact hmem
  have hd1 : intL1Dist u₁ w = 1 := intL1Dist_eq_one_of_intLatticeGraph_adj hadj1.symm
  have hd2 : intL1Dist w u₂ = 1 := intL1Dist_eq_one_of_intLatticeGraph_adj hadj2
  rw [hu₁, hu₂, intBondDist_def, intBondEndpointSum_mk, intBondEndpointSum_mk,
    intL1Dist_add_left]
  exact (intL1Dist_triangle u₁ w u₂).trans (by omega)

private lemma intBondDist_le_two_mul_walk_length {d : ℕ}
    {e₁ e₂ : (SimpleGraph.intLatticeGraph d).edgeSet}
    (p : (SimpleGraph.intLatticeGraph d).lineGraph.Walk e₁ e₂) :
    intBondDist e₁.1 e₂.1 ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep := intBondDist_le_two_of_lineGraph_adj hab
    have htri : intBondDist a.1 c.1 ≤ intBondDist a.1 b.1 + intBondDist b.1 c.1 := by
      rw [intBondDist_def, intBondDist_def, intBondDist_def]
      exact intL1Dist_triangle _ _ _
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- The endpoint-sum bond distance `intBondDist` on $E(\mathbb{G}_d)$ is bounded by twice the
line-graph distance on $L(\mathbb{G}_d)$. -/
theorem intBondDist_le_two_mul_lineGraph_dist {d : ℕ} (hd : 1 ≤ d)
    (e₁ e₂ : (SimpleGraph.intLatticeGraph d).edgeSet) :
    intBondDist e₁.1 e₂.1 ≤ 2 * (SimpleGraph.intLatticeGraph d).lineGraph.dist e₁ e₂ := by
  obtain ⟨p, hp⟩ := (connected_intLatticeGraph_lineGraph hd e₁ e₂).exists_walk_length_eq_dist
  rw [← hp]
  exact intBondDist_le_two_mul_walk_length p

end LatticeInstances

/-! ### Section 4: Published Periodic-Graph Ising Megatheorem -/

section Megatheorem

/-- **Periodic Graph Ising Phase Transition and Subcritical Finitary Coding**: for every integer
dimension $d \ge 2$, every connected locally finite simple graph $G = (V, E)$, and every free
cocompact $\mathbb{Z}^d$-action $A$ by graph automorphisms on $G$:
1. $\beta_c(G) < +\infty$;
2. for every supercritical $\beta \in \mathbb{R}$ with $(\beta : \mathrm{EReal}) > \beta_c(G)$,
   there exist two distinct zero-field infinite-volume Ising DLR measures $\mu_1 \ne \mu_2$ in
   $\mathcal{G}_{\mathrm{DLR}}(G, \beta, 0)$;
3. for every subcritical $\beta \in \mathbb{R}$ with $0 \le \beta < \beta_c(G)$, every external
   field $h \in \mathbb{R}$, and every $\mu \in \mathcal{G}_{\mathrm{DLR}}(G, \beta, h)$, $\mu$
   admits an $A$-translation-invariant finitary factor-of-i.i.d. coding on
   $\mathbb{N} \to \mathrm{Fin}\,n$ ($n \ge 1$) with stretched-exponential lookback tails and
   graph-distance linear cone disjointness.

References: R. Peierls, *Math. Proc. Cambridge Philos. Soc.* **32** (1936), no. 3, 477–481
(DOI: `10.1017/S0305004100019174`); J. L. Lebowitz and A. Martin-Löf, *Comm. Math. Phys.* **25**
(1972), no. 4, 276–282 (DOI: `10.1007/BF01877686`); F. Martinelli and E. Olivieri,
*Comm. Math. Phys.* **161** (1994), no. 3, 447–486 (DOI: `10.1007/BF02101929`);
J. van den Berg and J. E. Steif, *Ann. Probab.* **27** (1999), no. 3, 1501–1522
(DOI: `10.1214/aop/1022677456`); H. Duminil-Copin and V. Tassion, *Comm. Math. Phys.* **343**
(2016), no. 2, 725–745 (DOI: `10.1007/s00220-015-2480-z`); H. Duminil-Copin, A. Raoufi, and
V. Tassion, *Ann. of Math.* (2) **189** (2019), no. 1, 75–99 (DOI: `10.4007/annals.2019.189.1.2`);
Y. Spinka, *Ann. Probab.* **48** (2020), no. 3, 1557–1591 (DOI: `10.1214/19-AOP1405`);
J. Ding, J. Song, and R. Sun, *Probab. Theory Related Fields* **186** (2023), no. 1–2, 477–492
(DOI: `10.1007/s00440-022-01132-1`). -/
megatheorem subcritical_periodic_ising_finitary_coding {d : ℕ} {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hd : 2 ≤ d) (hconn : G.Connected) (A : PeriodicGraphAction d G) :
    isingDLRBetaC G < ⊤ ∧
    (∀ β : ℝ, isingDLRBetaC G < (β : EReal) →
      ∃ μ₁ μ₂ : Measure (V → Bool),
        IsIsingDLRMeasure G β 0 μ₁ ∧
        IsIsingDLRMeasure G β 0 μ₂ ∧
        μ₁ ≠ μ₂) ∧
    (∀ (β : ℝ), 0 ≤ β → (β : EReal) < isingDLRBetaC G →
      ∀ (h : ℝ) (μ : Measure (V → Bool)),
        IsIsingDLRMeasure G β h μ →
        ∃ (n : ℕ) (_hn : 1 ≤ n) (p : PMF (Fin n))
          (decode : V → (ℕ → Fin n) → Bool)
          (seq : V → ℕ → ℕ)
          (c₀ ε₀ ε₁ α : ℝ),
          (∀ v : V, Measurable (decode v)) ∧
          SatisfiesStretchedExpLookback (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure)
            (fun i x ↦ x i) decode seq c₀ ε₀ ε₁ ∧
          SatisfiesGraphConeDisjoint G seq α ∧
          IsActionTransInvariant A (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) decode ∧
          Measure.map (fun (x : ℕ → Fin n) (v : V) ↦ decode v x)
            (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) = μ)

end Megatheorem

/-! ### Section 5: Base Case and Hypothesis-Sharpness Witnesses (Standard Lean Axioms) -/

section BaseCasesAndSharpness

private lemma map_fairCoin_periodic_eq_bernoulliHomMeasure {V : Type*} (ι : V → ℕ)
    (hι_inj : Function.Injective ι) :
    let p : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
      (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)
    let ν : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    Measure.map (fun (x : ℕ → Fin 2) (v : V) ↦ decide (x (ι v) = 1)) ν =
      bernoulliHomMeasure V fairHalfUnit := by
  classical
  intro p ν
  let decode : V → (ℕ → Fin 2) → Bool := fun v x ↦ decide (x (ι v) = 1)
  have hdec_meas : Measurable (fun (x : ℕ → Fin 2) (v : V) ↦ decode v x) :=
    Measurable.of_eval fun v ↦
      (measurable_of_finite (fun a : Fin 2 ↦ decide (a = 1))).comp (measurable_pi_apply (ι v))
  have : IsProbabilityMeasure (Measure.map (fun x v ↦ decode v x) ν) :=
    (Measure.isProbabilityMeasure_map_iff hdec_meas.aemeasurable).mpr inferInstance
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  refine ext_of_generate_finite
    (squareCylinders fun _ : V ↦ {s : Set Bool | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (fun _ ↦ Set.mem_ofPred.mpr MeasurableSet.univ)) ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨F, t, _, rfl⟩
  have hcyl_meas : MeasurableSet ((F : Set V).pi t) :=
    MeasurableSet.pi F.countable_toSet fun v _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  rw [Measure.map_apply hdec_meas hcyl_meas,
    Measure.infinitePi_pi _ (fun v _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)]
  let f1 : Fin 2 → Bool := fun a ↦ decide (a = 1)
  have hpre : (fun (x : ℕ → Fin 2) (v : V) ↦ decode v x) ⁻¹' ((F : Set V).pi t) =
      ((F.image ι : Finset ℕ) : Set ℕ).pi
        (fun m ↦ if hm : ∃ v ∈ F, ι v = m then f1 ⁻¹' (t hm.choose) else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro hx m ⟨v, hvF, rfl⟩
      have hex : ∃ u ∈ F, ι u = ι v := ⟨v, hvF, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), hι_inj hex.choose_spec.2]
      exact hx v hvF
    · intro hx v hvF
      have hex : ∃ u ∈ F, ι u = ι v := ⟨v, hvF, rfl⟩
      have hm := hx (ι v) ⟨v, hvF, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), hι_inj hex.choose_spec.2] at hm
      exact hm
  rw [hpre, Measure.infinitePi_pi _ (fun m _ ↦ DiscreteMeasurableSpace.forall_measurableSet _),
    Finset.prod_image (fun u _ v _ huv ↦ hι_inj huv)]
  refine Finset.prod_congr rfl fun v hvF ↦ ?_
  have hex : ∃ u ∈ F, ι u = ι v := ⟨v, hvF, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex), hι_inj hex.choose_spec.2]
  have hp_half : ∀ a : Fin 2, p.toMeasure {a} = (1 / 2 : ℝ≥0∞) := fun a ↦ by
    rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)]
    simp [p]
  have hfair : (unitInterval.toNNReal fairHalfUnit : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    have hcoe : unitInterval.toNNReal fairHalfUnit = (1 / 2 : NNReal) := by
      ext; simp [fairHalfUnit_def]
    simp [hcoe]
  have hsymm :
      (unitInterval.toNNReal (unitInterval.symm fairHalfUnit) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    have hcoe : unitInterval.toNNReal (unitInterval.symm fairHalfUnit) = (1 / 2 : NNReal) := by
      ext; simp [fairHalfUnit_def, unitInterval.coe_symm_eq]; norm_num
    simp [hcoe]
  by_cases ht : true ∈ t v <;> by_cases hf : false ∈ t v
  · have htv : t v = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [htv, Set.preimage_univ, measure_univ, measure_univ]
  · have htv : t v = {true} := by ext b; cases b <;> simp [ht, hf]
    have hf1 : f1 ⁻¹' {true} = {(1 : Fin 2)} := by ext a; fin_cases a <;> simp [f1]
    rw [htv, hf1, hp_half 1, bernoulliMeasure_apply_of_mem_of_notMem fairHalfUnit
      (measurableSet_singleton true) rfl (by simp), hfair]
  · have htv : t v = {false} := by ext b; cases b <;> simp [ht, hf]
    have hf1 : f1 ⁻¹' {false} = {(0 : Fin 2)} := by ext a; fin_cases a <;> simp [f1]
    rw [htv, hf1, hp_half 0, bernoulliMeasure_apply_of_notMem_of_mem fairHalfUnit
      (measurableSet_singleton false) (by simp) rfl, hsymm]
  · have htv : t v = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [htv]

/-- **Infinite-temperature ($\beta = 0$) base case on arbitrary periodic graphs (standard Lean
axioms)**: for every $d \in \mathbb{N}$, every locally finite graph $G$ carrying a
`PeriodicGraphAction d G`, every $h \in \mathbb{R}$, and every
$\mu \in \mathcal{G}_{\mathrm{DLR}}(G, 0, h)$, there exists an explicit $2$-letter
$A$-translation-invariant finitary factor-of-i.i.d. coding with stretched-exponential lookback
tails and graph-distance linear cone disjointness. -/
theorem exists_zero_beta_periodic_finitary_coding {d : ℕ} {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (A : PeriodicGraphAction d G) (h : ℝ) (μ : Measure (V → Bool))
    (hμ : IsIsingDLRMeasure G 0 h μ) :
    ∃ (n : ℕ) (_hn : 1 ≤ n) (p : PMF (Fin n))
      (decode : V → (ℕ → Fin n) → Bool)
      (seq : V → ℕ → ℕ)
      (c₀ ε₀ ε₁ α : ℝ),
      (∀ v : V, Measurable (decode v)) ∧
      SatisfiesStretchedExpLookback (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure)
        (fun i x ↦ x i) decode seq c₀ ε₀ ε₁ ∧
      SatisfiesGraphConeDisjoint G seq α ∧
      IsActionTransInvariant A (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) decode ∧
      Measure.map (fun (x : ℕ → Fin n) (v : V) ↦ decode v x)
        (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) = μ := by
  have _ : Countable V := A.countable_vertices
  have hμ_eq := eq_bernoulliHomMeasure_of_isIsingDLRMeasure_zero_beta hμ
  obtain ⟨ι, hι_inj⟩ := Countable.exists_injective_nat V
  let p : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)
  let decode : V → (ℕ → Fin 2) → Bool := fun v x ↦ decide (x (ι v) = 1)
  let seq : V → ℕ → ℕ := fun v _ ↦ ι v
  refine ⟨2, by omega, p, decode, seq, 1, 1, 1, 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (measurable_of_finite (fun a : Fin 2 ↦ decide (a = 1))).comp (measurable_pi_apply (ι v))
  · rw [satisfiesStretchedExpLookback_def]
    refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun v k hk ↦ ?_⟩
    have hdet : ∀ x : ℕ → Fin 2,
        DeterminesOnFinset (exploredPrefix seq v k) (decode v) x := fun x ↦ by
      rw [determinesOnFinset_iff]
      intro x' hx'
      have hmem : ι v ∈ exploredPrefix seq v k := mem_exploredPrefix.mpr ⟨0, hk, rfl⟩
      simp [decode, hx' (ι v) hmem]
    have hempty : {x : ℕ → Fin 2 |
        ¬ DeterminesOnFinset (exploredPrefix seq v k) (decode v) x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (hdet x)
    rw [hempty, measureReal_empty]
    positivity
  · rw [satisfiesGraphConeDisjoint_def]
    refine ⟨zero_lt_one, fun u v k hk ↦ ?_⟩
    have hne : u ≠ v := by
      rintro rfl
      simp only [SimpleGraph.dist_self, Nat.cast_zero, mul_zero] at hk
      exact not_lt_of_ge (Nat.cast_nonneg k) hk
    rw [Finset.disjoint_left]
    intro m hmu hmv
    obtain ⟨_, _, rfl⟩ := mem_exploredPrefix.mp hmu
    obtain ⟨_, _, heq⟩ := mem_exploredPrefix.mp hmv
    exact hne (hι_inj heq.symm)
  · rw [isActionTransInvariant_def]
    intro z
    have h1 := map_fairCoin_periodic_eq_bernoulliHomMeasure (ι ∘ A.act z)
      (hι_inj.comp (A.act z).injective)
    have h2 := map_fairCoin_periodic_eq_bernoulliHomMeasure ι hι_inj
    exact h1.trans h2.symm
  · exact (map_fairCoin_periodic_eq_bernoulliHomMeasure ι hι_inj).trans hμ_eq.symm

private theorem isingDLRBetaC_eq_top_of_eq_bot {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G = ⊥) : isingDLRBetaC G = ⊤ := by
  classical
  rw [isingDLRBetaC_def, eq_top_iff]
  refine le_sSup fun β _ _ h μ₁ μ₂ hμ₁ hμ₂ ↦ ?_
  rw [isIsingDLRMeasure_def] at hμ₁ hμ₂
  have _ : IsProbabilityMeasure μ₁ := hμ₁.1
  have _ : IsProbabilityMeasure μ₂ := hμ₂.1
  refine ext_of_generate_finite
    (squareCylinders fun _ : V ↦ {s : Set Bool | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (fun _ ↦ Set.mem_ofPred.mpr MeasurableSet.univ)) ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨F, t, _, rfl⟩
  have hcyl : ∀ (S : Finset V), μ₁ ((S : Set V).pi t) = μ₂ ((S : Set V).pi t) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [measure_univ]
    | @insert v S hv ih =>
      let A : Set (V → Bool) := (S : Set V).pi t
      have hA_eq : μ₁ A = μ₂ A := ih
      have hA_comp :
          MeasurableSet[spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v] A := by
        have hAe : A = ⋂ u : S, (fun ω : V → Bool ↦ ω u.1) ⁻¹' t u.1 := by ext ω; simp [A]
        rw [hAe]
        refine MeasurableSet.iInter fun u ↦ ?_
        have hne : u.1 ≠ v := fun heq ↦ hv (heq ▸ u.2)
        exact measurable_spinComplement_eval (fun x (ω : V → Bool) ↦ ω x) hne
          (DiscreteMeasurableSpace.forall_measurableSet (t u.1))
      have hsplit : (↑(insert v S) : Set V).pi t = A ∩ {ω : V → Bool | ω v ∈ t v} := by
        ext ω
        simp only [Finset.coe_insert, Set.mem_pi, Set.mem_insert_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq, A, Finset.mem_coe]
        exact ⟨fun h1 ↦ ⟨fun u hu ↦ h1 u (Or.inr hu), h1 v (Or.inl rfl)⟩,
          fun ⟨h1, h2⟩ u hu ↦ hu.elim (fun huv ↦ huv ▸ h2) (h1 u)⟩
      have hq_const : ∀ (b : Bool) (ω : V → Bool),
          isingGraphCondProb G β h v ω b =
            Real.exp (isingSpin b * β * h) / (Real.exp (β * h) + Real.exp (-(β * h))) := by
        intro b ω
        rw [isingGraphCondProb_def, isingGraphNeighborSum_def]
        have hempty : G.neighborFinset v = ∅ := by
          ext w
          simp [hG]
        rw [hempty]
        simp
      have hdlr_eq : ∀ b : Bool,
          μ₁.real (A ∩ {ω : V → Bool | ω v = b}) = μ₂.real (A ∩ {ω : V → Bool | ω v = b}) := by
        intro b
        rw [hμ₁.2 v b A hA_comp, hμ₂.2 v b A hA_comp]
        simp_rw [hq_const, setIntegral_const, smul_eq_mul, measureReal_def, hA_eq]
      have hreal_eq : μ₁.real (A ∩ {ω : V → Bool | ω v ∈ t v}) =
          μ₂.real (A ∩ {ω : V → Bool | ω v ∈ t v}) := by
        by_cases ht : true ∈ t v <;> by_cases hf : false ∈ t v
        · have htv : t v = Set.univ := by ext b; cases b <;> simp [ht, hf]
          simp [htv, measureReal_def, hA_eq]
        · have htv : t v = {true} := by ext b; cases b <;> simp [ht, hf]
          simpa [htv] using hdlr_eq true
        · have htv : t v = {false} := by ext b; cases b <;> simp [ht, hf]
          simpa [htv] using hdlr_eq false
        · have htv : t v = ∅ := by ext b; cases b <;> simp [ht, hf]
          simp [htv]
      rw [hsplit]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp hreal_eq
  exact hcyl F

/-- On any edgeless simple graph `⊥ : SimpleGraph V`, every Ising DLR measure at `(β, h)` is
uniquely determined (product of i.i.d. single-site Boltzmann laws), hence
`isingDLRBetaC (⊥ : SimpleGraph V) = ⊤` (standard Lean axioms). -/
theorem isingDLRBetaC_bot_eq_top {V : Type*} [(⊥ : SimpleGraph V).LocallyFinite] :
    isingDLRBetaC (⊥ : SimpleGraph V) = ⊤ :=
  isingDLRBetaC_eq_top_of_eq_bot rfl

/-- **Sharpness of connectedness (standard Lean axioms)**: the edgeless graph on $\mathbb{Z}^2$ is
locally finite and admits a free cocompact $\mathbb{Z}^2$-action with $d = 2$, yet fails
$\beta_c(G) < \top$. -/
theorem not_periodic_betaC_lt_top_of_disconnected :
    ∃ (G : SimpleGraph (Fin 2 → ℤ)) (_ : G.LocallyFinite) (_ : PeriodicGraphAction 2 G),
      ¬ isingDLRBetaC G < ⊤ := by
  let G : SimpleGraph (Fin 2 → ℤ) := ⊥
  let hfin : G.LocallyFinite := fun v ↦ by
    have hempty : IsEmpty (G.neighborSet v) := ⟨fun w ↦ w.2⟩
    exact Fintype.ofIsEmpty
  let A : PeriodicGraphAction 2 G :=
    { act := fun z ↦
        { toFun := fun v ↦ v + z
          invFun := fun v ↦ v - z
          left_inv := fun v ↦ add_sub_cancel_right v z
          right_inv := fun v ↦ sub_add_cancel v z
          map_rel_iff' := by intro _ _; rfl }
      act_zero := fun v ↦ add_zero v
      act_add := fun z₁ z₂ v ↦ by change v + (z₁ + z₂) = (v + z₂) + z₁; abel
      act_free := fun z v hv ↦ by
        change v + z = v at hv
        ext i
        have hi := congrFun hv i
        simp only [Pi.add_apply] at hi
        simp only [Pi.zero_apply]
        omega
      fundamentalDomain := {0}
      exists_orbit_rep := fun v ↦ ⟨v, 0, Finset.mem_singleton_self 0, zero_add v⟩ }
  refine ⟨G, hfin, A, ?_⟩
  rw [@isingDLRBetaC_bot_eq_top (Fin 2 → ℤ) hfin]
  exact lt_irrefl ⊤

/-- **Sharpness of $d \ge 2$ (standard Lean axioms)**: the zero-dimensional integer lattice
$\mathbb{G}_0$ is connected and locally finite and admits a free cocompact $\mathbb{Z}^0$-action,
yet fails $\beta_c(\mathbb{G}_0) < \top$. -/
theorem not_periodic_betaC_lt_top_dim_zero :
    (SimpleGraph.intLatticeGraph 0).Connected ∧
      Nonempty (PeriodicGraphAction 0 (SimpleGraph.intLatticeGraph 0)) ∧
      ¬ isingDLRBetaC (SimpleGraph.intLatticeGraph 0) < ⊤ := by
  have hbot : SimpleGraph.intLatticeGraph 0 = ⊥ := by
    ext u v
    simp [SimpleGraph.intLatticeGraph_adj]
  refine ⟨SimpleGraph.connected_intLatticeGraph 0, ⟨intLatticePeriodicAction 0⟩, ?_⟩
  rw [isingDLRBetaC_eq_top_of_eq_bot hbot]
  exact lt_irrefl ⊤

end BaseCasesAndSharpness

end PaperLib.ProbabilityTheory
