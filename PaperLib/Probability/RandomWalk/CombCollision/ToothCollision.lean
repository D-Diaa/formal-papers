module

public import PaperLib.Probability.RandomWalk.CombCollision.NeighborSums

import PaperLib.Probability.RandomWalk.CombCollision.HorizontalWalk
import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
import TauCeti.Probability.MarkovChain.Product.Basic
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Same-Tooth Collision Lower Bounds on Comb Graphs

Defines `SimpleGraph.SameHorizCollision` for pairs of discrete-time trajectories and proves
uniform lower bounds on the probability that two independent simple random walks starting on the
same tooth (with the same walk parity) collide before either walk changes its horizontal
coordinate, on both `SimpleGraph.combGraph f` and `SimpleGraph.halfCombGraph f`:

1. **Same-horizontal collision event**: `SimpleGraph.SameHorizCollision coordX ω₁ ω₂` holds when
   the trajectories collide at some time `n` while keeping their horizontal coordinates constant on
   `[0, n]`. Such collisions occur strictly before `horizMeetTime coordX 1 ω₁ ω₂` and before box
   exit (`exists_lt_horizMeetTime_one`, `exists_lt_min_exitTime`).
2. **Tooth collision lower bound**: Combining Gambler's Ruin on a finite tooth, a discrete
   intermediate-value parity argument, and the strong Markov property at the first
   collision-or-backbone hitting time of the product chain, any same-parity pair `u, u'` sharing
   horizontal coordinate `x₀` satisfies `ℙ(SameHorizCollision) ≥ 1 / (4 * max 1 (f x₀))`
   (`SimpleGraph.combGraph_sameHorizCollision_ge`,
   `SimpleGraph.halfCombGraph_sameHorizCollision_ge`).

## Main declarations

* `SimpleGraph.SameHorizCollision`, `SimpleGraph.sameHorizCollision_def`,
  `SimpleGraph.measurableSet_sameHorizCollision`.
* `SimpleGraph.SameHorizCollision.exists_lt_horizMeetTime_one`,
  `SimpleGraph.SameHorizCollision.exists_lt_min_exitTime`.
* `SimpleGraph.combGraph_sameHorizCollision_ge`,
  `SimpleGraph.halfCombGraph_sameHorizCollision_ge`.
-/

public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set TauCeti.Probability
open scoped BigOperators ENNReal Finset

namespace SimpleGraph

/-! ### 1. Same-Horizontal Collision Event and Stopping-Time Inclusions -/

section SameHorizCollision

/-- Two trajectories `ω₁, ω₂ : ℕ → S` experience a **same-horizontal collision** with respect to
`coordX : S → ℤ` if there exists `n : ℕ` such that neither trajectory changes its horizontal
coordinate on `{0, …, n}` and `ω₁ n = ω₂ n`. -/
def SameHorizCollision {S : Type*} (coordX : S → ℤ) (ω₁ ω₂ : ℕ → S) : Prop :=
  ∃ n : ℕ, (∀ j ≤ n, coordX (ω₁ j) = coordX (ω₁ 0) ∧ coordX (ω₂ j) = coordX (ω₂ 0)) ∧
    ω₁ n = ω₂ n

/-- Definitional unfolding of `SimpleGraph.SameHorizCollision`. -/
theorem sameHorizCollision_def {S : Type*} (coordX : S → ℤ) (ω₁ ω₂ : ℕ → S) :
    SameHorizCollision coordX ω₁ ω₂ ↔
      ∃ n : ℕ, (∀ j ≤ n, coordX (ω₁ j) = coordX (ω₁ 0) ∧ coordX (ω₂ j) = coordX (ω₂ 0)) ∧
        ω₁ n = ω₂ n := Iff.rfl

private lemma sameHorizCollision_symm {S : Type*} {coordX : S → ℤ} {ω₁ ω₂ : ℕ → S}
    (h : SameHorizCollision coordX ω₁ ω₂) : SameHorizCollision coordX ω₂ ω₁ := by
  obtain ⟨n, hconst, heq⟩ := h
  exact ⟨n, fun j hj ↦ ⟨(hconst j hj).2, (hconst j hj).1⟩, heq.symm⟩

/-- On a countable measurable state space with measurable singletons, `SameHorizCollision` defines
a measurable subset of `(ℕ → S) × (ℕ → S)`. -/
theorem measurableSet_sameHorizCollision {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (coordX : S → ℤ) :
    MeasurableSet {p : (ℕ → S) × (ℕ → S) | SameHorizCollision coordX p.1 p.2} := by
  classical
  have hm_pair : ∀ (g : S × S → Bool) (f₁ f₂ : ((ℕ → S) × (ℕ → S)) → S),
      Measurable f₁ → Measurable f₂ → MeasurableSet {p | g (f₁ p, f₂ p) = true} :=
    fun g f₁ f₂ hf₁ hf₂ ↦
      (measurableSet_singleton true).preimage ((measurable_of_countable g).comp (hf₁.prodMk hf₂))
  have hset : {p : (ℕ → S) × (ℕ → S) | SameHorizCollision coordX p.1 p.2} =
      ⋃ n : ℕ, (⋂ j ∈ Finset.range (n + 1),
        ({p | decide (coordX (p.1 j) = coordX (p.1 0)) = true} ∩
         {p | decide (coordX (p.2 j) = coordX (p.2 0)) = true})) ∩
      {p | decide (p.1 n = p.2 n) = true} := by
    ext p; simp [sameHorizCollision_def]
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦
    (Finset.measurableSet_biInter _ fun j _ ↦
      (hm_pair (fun q ↦ decide (coordX q.1 = coordX q.2)) _ _ (by fun_prop) (by fun_prop)).inter
      (hm_pair (fun q ↦ decide (coordX q.1 = coordX q.2)) _ _ (by fun_prop) (by fun_prop))).inter
    (hm_pair (fun q ↦ decide (q.1 = q.2)) _ _ (by fun_prop) (by fun_prop))

/-- Any `SameHorizCollision` occurs at a finite time `n` strictly smaller than the first horizontal
meeting time `horizMeetTime coordX 1 ω₁ ω₂`. -/
theorem SameHorizCollision.exists_lt_horizMeetTime_one {S : Type*} {coordX : S → ℤ}
    {ω₁ ω₂ : ℕ → S} (h : SameHorizCollision coordX ω₁ ω₂) :
    ∃ n : ℕ, (n : WithTop ℕ) < horizMeetTime coordX 1 ω₁ ω₂ ∧ ω₁ n = ω₂ n := by
  obtain ⟨n, hconst, heq⟩ := h
  refine ⟨n, ?_, heq⟩
  have hcnt : ∀ k ≤ n, horizMeetCount coordX ω₁ ω₂ k = 0 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 := hconst k (by omega); have hk2 := hconst (k + 1) hk
      have hnot : ¬ HorizMeetStep coordX (ω₁ k, ω₂ k) (ω₁ (k + 1), ω₂ (k + 1)) := by
        rw [horizMeetStep_def]
        rintro ⟨_, hmov | hmov⟩
        · exact hmov (hk2.1.trans hk1.1.symm)
        · exact hmov (hk2.2.trans hk1.2.symm)
      rw [horizMeetCount_succ, ih (by omega), ite_eq_right hnot]
  by_contra! hle
  have h1 := (horizMeetTime_le_iff_le_horizMeetCount coordX ω₁ ω₂ 1 n).mp hle
  rw [hcnt n le_rfl] at h1; omega

/-- If both trajectories start strictly inside the horizontal box of radius `R ≥ 1`, any
`SameHorizCollision` occurs strictly before either trajectory exits that box. -/
theorem SameHorizCollision.exists_lt_min_exitTime {S : Type*} {coordX : S → ℤ} {R : ℕ}
    {ω₁ ω₂ : ℕ → S} (hR : 1 ≤ R) (h1 : (coordX (ω₁ 0)).natAbs < R)
    (h2 : (coordX (ω₂ 0)).natAbs < R) (h : SameHorizCollision coordX ω₁ ω₂) :
    ∃ n : ℕ, (n : WithTop ℕ) < min (exitTime coordX R ω₁) (exitTime coordX R ω₂) ∧
      ω₁ n = ω₂ n := by
  obtain ⟨n, hconst, heq⟩ := h
  refine ⟨n, lt_min ?_ ?_, heq⟩ <;> by_contra! hle
  · obtain ⟨j, hjn, hjR⟩ := (exitTime_le_iff coordX hR ω₁ n).mp hle
    rw [(hconst j hjn).1] at hjR; omega
  · obtain ⟨j, hjn, hjR⟩ := (exitTime_le_iff coordX hR ω₂ n).mp hle
    rw [(hconst j hjn).2] at hjR; omega

end SameHorizCollision

/-! ### 2. Abstract Tooth-Collision Lower Bound via Gambler's Ruin and Strong Markov -/

section AbstractToothBound

private structure ToothWalkSpec {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : SimpleGraph S) [G.LocallyFinite]
    (coordX coordY : S → ℤ) (toothHeight : ℤ → ℕ) : Prop where
  ext_coord : ∀ {u v : S}, coordX u = coordX v → coordY u = coordY v → u = v
  deg_pos : ∀ u : S, 0 < G.degree u
  deg_le_four : ∀ u : S, G.degree u ≤ 4
  coordY_natAbs_le : ∀ u : S, (coordY u).natAbs ≤ toothHeight (coordX u)
  adj_step : ∀ {u v : S}, G.Adj u v →
    (coordX v = coordX u ∧ (coordY v - coordY u).natAbs = 1) ∨
      (coordY u = 0 ∧ coordY v = 0 ∧ (coordX v - coordX u).natAbs = 1)
  even_coordY_of_sameWalkParity : ∀ {u u' : S},
    G.SameWalkParity u u' → coordX u = coordX u' → coordY u' = 0 → Even (coordY u)
  exists_tooth_step : ∀ {u u' : S},
    coordX u = coordX u' → coordY u' = 0 → coordY u ≠ 0 → 2 ≤ toothHeight (coordX u) →
    ∃ v₁ : S, coordX v₁ = coordX u ∧ coordY v₁ = (if 0 < coordY u then 1 else -1) ∧ G.Adj u' v₁
  tooth_interior_harmonic : ∀ (x₀ s : ℤ) (φ : S → ℝ) (w : S),
    (s = 1 ∨ s = -1) → coordX w = x₀ → 1 ≤ s * coordY w → s * coordY w < (toothHeight x₀ : ℤ) →
    (∀ z : S, coordX z = x₀ → 0 ≤ s * coordY z →
      φ z = ((s * coordY z : ℤ) : ℝ) / (toothHeight x₀ : ℝ)) →
    ∑ z ∈ G.neighborFinset w, G.srwMatrix w z * φ z = φ w
  ae_exit_ball : ∀ R : ℕ, 1 ≤ R → ∀ u : S,
    ∀ᵐ ω ∂pathLaw G.srwMatrix u, ∃ n : ℕ, R ≤ (coordX (ω n)).natAbs

private lemma countable_measurableSet' {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (A : Set α) : MeasurableSet A :=
  A.to_countable.measurableSet

private lemma measurableSet_piLE_of_prefix {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} {E : Set (ℕ → α)}
    (hE : ∀ x y : ℕ → α, (∀ k ≤ n, x k = y k) → (x ∈ E ↔ y ∈ E)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ α) n] E := by
  rw [Filtration.piLE_eq_comap_prefix n]
  refine ⟨{w : Fin (n + 1) → α | ∃ y ∈ E, ∀ i : Fin (n + 1), y i.1 = w i},
    countable_measurableSet' _, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hyE, hyx⟩ ↦ (hE y x fun k hk ↦ hyx ⟨k, Nat.lt_succ_of_le hk⟩).mp hyE,
    fun hxE ↦ ⟨x, hxE, fun _ ↦ rfl⟩⟩

private lemma measurableSet_stopped_of_prefix {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {τ : (ℕ → α) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) τ)
    {A : Set (ℕ → α)} (hfin : ∀ x ∈ A, τ x ≠ ⊤)
    (hpre : ∀ (i : ℕ) (x y : ℕ → α), (∀ k ≤ i, x k = y k) →
      (x ∈ A ∧ τ x = (i : WithTop ℕ) ↔ y ∈ A ∧ τ y = (i : WithTop ℕ))) :
    MeasurableSet[hτ.measurableSpace] A := by
  have hunion : A = ⋃ i : ℕ, A ∩ {x | τ x = (i : WithTop ℕ)} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hxA ↦ ?_, fun ⟨_, hxA, _⟩ ↦ hxA⟩
    cases hτx : τ x with
    | top => exact absurd hτx (hfin x hxA)
    | coe i => exact ⟨i, hxA, rfl⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun i ↦ (hτ.measurableSet_inter_eq_iff A i).mpr ?_
  exact measurableSet_piLE_of_prefix (hpre i)

private lemma sameWalkParity_adj_step {V : Type*} {G : SimpleGraph V} {u u' v v' : V}
    (hpar : G.SameWalkParity u u') (h1 : G.Adj u v) (h2 : G.Adj u' v') :
    G.SameWalkParity v v' := by
  obtain ⟨w, hw⟩ := hpar
  refine ⟨(Walk.cons h1.symm w).append (Walk.cons h2 Walk.nil), ?_⟩
  simpa [Walk.length_append, Walk.length_cons, Nat.add_assoc] using hw.add even_two

private lemma integral_transitionKernelOfMatrix_srwMatrix {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, 0 < G.degree v) (φ : V → ℝ) (hφ_nn : ∀ v, 0 ≤ φ v)
    (hφ_bdd : ∃ M : ℝ, ∀ v, φ v ≤ M) (u : V) :
    ∫ v, φ v ∂(transitionKernelOfMatrix G.srwMatrix u) =
      ∑ v ∈ G.neighborFinset u, G.srwMatrix u v * φ v := by
  have hst := G.isStochasticMatrix_srwMatrix hdeg
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  obtain ⟨M, hM⟩ := hφ_bdd
  have hint : Integrable φ (transitionKernelOfMatrix G.srwMatrix u) :=
    Integrable.of_bound (measurable_of_countable φ).aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall fun v ↦
        (Real.norm_of_nonneg (hφ_nn v)).symm ▸ (hM v).trans (le_max_left M 0))
  have hlin : ENNReal.ofReal (∫ v, φ v ∂(transitionKernelOfMatrix G.srwMatrix u)) =
      ENNReal.ofReal (∑ v ∈ G.neighborFinset u, G.srwMatrix u v * φ v) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hφ_nn),
      lintegral_countable']
    simp_rw [transitionKernelOfMatrix_apply_singleton, ← ENNReal.ofReal_mul (hφ_nn _),
      mul_comm (φ _)]
    rw [tsum_eq_sum (s := G.neighborFinset u) fun v hv ↦ by
      rw [G.srwMatrix_of_not_adj (by rwa [← G.mem_neighborFinset]), zero_mul, ENNReal.ofReal_zero]]
    exact (ENNReal.ofReal_sum_of_nonneg fun v _ ↦
      mul_nonneg (G.srwMatrix_nonneg u v) (hφ_nn v)).symm
  simpa [ENNReal.toReal_ofReal (integral_nonneg hφ_nn), ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.srwMatrix_nonneg u v) (hφ_nn v))] using
    congrArg ENNReal.toReal hlin

private def validPathSet {V : Type*} (G : SimpleGraph V) (u : V) : Set (ℕ → V) :=
  {ω | ω 0 = u ∧ ∀ k : ℕ, G.Adj (ω k) (ω (k + 1))}

private lemma measurableSet_validPathSet {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (u : V) :
    MeasurableSet (validPathSet G u) := by
  rw [show validPathSet G u = ((fun ω : ℕ → V ↦ ω 0) ⁻¹' {u}) ∩
      ⋂ k : ℕ, (fun ω : ℕ → V ↦ (ω k, ω (k + 1))) ⁻¹' {ab : V × V | G.Adj ab.1 ab.2} by
    ext ω; simp [validPathSet]]
  exact ((measurableSet_singleton u).preimage (measurable_pi_apply 0)).inter
    (MeasurableSet.iInter fun k ↦ (countable_measurableSet' _).preimage
      ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))))

private lemma ae_validPath_srwMatrix {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    [IsMarkovKernel (transitionKernelOfMatrix G.srwMatrix)] (u : V) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac u) (transitionKernelOfMatrix G.srwMatrix),
      ω ∈ validPathSet G u := by
  let κ := transitionKernelOfMatrix G.srwMatrix
  have hstep_all : ∀ᵐ ω ∂markovChainLaw (Measure.dirac u) κ, ∀ k : ℕ, G.Adj (ω k) (ω (k + 1)) := by
    rw [ae_all_iff]; intro k
    let E : Set (V × V) := {ab | G.Adj ab.1 ab.2}
    have hE : MeasurableSet E := countable_measurableSet' E
    have hlaw : ((markovChainLaw (Measure.dirac u) κ).map fun ω ↦ (ω k, ω (k + 1))) Eᶜ = 0 := by
      rw [markovChainLaw_map_pair_succ, Measure.compProd_apply hE.compl]
      refine (lintegral_eq_zero_iff (measurable_of_countable _)).mpr
        (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.zero_apply]; rw [← setLIntegral_one, lintegral_countable', tsum_eq_zero_iff]
      intro y; rw [one_mul, Measure.restrict_apply (measurableSet_singleton y)]
      by_cases hy : y ∈ Prod.mk x ⁻¹' Eᶜ
      · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hy),
          transitionKernelOfMatrix_apply_singleton, G.srwMatrix_of_not_adj hy, ENNReal.ofReal_zero]
      · rw [(Set.disjoint_singleton_left.mpr hy).inter_eq, measure_empty]
    rw [Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
      hE.compl] at hlaw
    exact ae_iff.mpr hlaw
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ u, hstep_all] with ω h0 hs
  exact ⟨h0, hs⟩

private lemma discrete_ivt_even_zero :
    ∀ (N : ℕ) (D : ℕ → ℤ),
      Even (D 0) →
      (∀ t < N, D (t + 1) - D t = -2 ∨ D (t + 1) - D t = 0 ∨ D (t + 1) - D t = 2) →
      0 ≤ D 0 → D N ≤ 0 → ∃ t ≤ N, D t = 0
  | 0, D, _, _, h0, hN => ⟨0, le_rfl, by omega⟩
  | m + 1, D, hev0, hstep, h0, hN => by
    by_cases hm : D m ≤ 0
    · obtain ⟨t, htm, ht0⟩ :=
        discrete_ivt_even_zero m D hev0 (fun t ht ↦ hstep t (by omega)) h0 hm
      exact ⟨t, by omega, ht0⟩
    · have hall : ∀ k ≤ m, Even (D k) := fun k hk ↦ by
        induction k with
        | zero => exact hev0
        | succ k ih =>
          obtain ⟨r, hr⟩ := ih (by omega)
          rcases hstep k (by omega) with hs | hs | hs
          · exact ⟨r - 1, by omega⟩
          · exact ⟨r, by omega⟩
          · exact ⟨r + 1, by omega⟩
      obtain ⟨r, hr⟩ := hall m le_rfl
      have hd := hstep m (Nat.lt_succ_self m)
      exact ⟨m + 1, le_rfl, by omega⟩

private lemma tooth_gamblerRuin_hitBeforeProb {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    [IsMarkovKernel (transitionKernelOfMatrix G.srwMatrix)]
    {coordX coordY : S → ℤ} {toothHeight : ℤ → ℕ}
    (hs : ToothWalkSpec G coordX coordY toothHeight) {x₀ s : ℤ} {v₁ : S}
    (hs_cases : s = 1 ∨ s = -1) (hh_ge2 : 2 ≤ toothHeight x₀)
    (hv₁x : coordX v₁ = x₀) (hv₁y : coordY v₁ = s) :
    (transitionKernelOfMatrix G.srwMatrix).ennrealHitBeforeProb
        {w | coordX w = x₀ ∧ coordY w = s * (toothHeight x₀ : ℤ)}
        {w | ¬ (coordX w = x₀ ∧ 1 ≤ s * coordY w)} v₁ =
      ENNReal.ofReal (1 / (toothHeight x₀ : ℝ)) := by
  have hst := G.isStochasticMatrix_srwMatrix hs.deg_pos
  let κ := transitionKernelOfMatrix G.srwMatrix
  set h : ℕ := toothHeight x₀
  have hs_sq : s * s = 1 := by rcases hs_cases with h1 | h1 <;> simp [h1]
  let B : Set S := {w | coordX w = x₀ ∧ coordY w = s * (h : ℤ)}
  let C : Set S := {w | ¬ (coordX w = x₀ ∧ 1 ≤ s * coordY w)}
  have hB : MeasurableSet B := countable_measurableSet' B
  have hC : MeasurableSet C := countable_measurableSet' C
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun w ⟨hwx, hwy⟩ hwC ↦ hwC ⟨hwx, by
    rw [hwy, ← mul_assoc, hs_sq, one_mul]; omega⟩
  have hhit_BC : ∀ w : S,
      markovChainLaw (Measure.dirac w) κ
        {ω | hittingAfter (fun k ω ↦ ω k) (B ∪ C) 0 ω ≠ ⊤} = 1 := fun w ↦ by
    rw [← prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top (hB.union hC) 0)]
    refine ae_iff.mp ?_
    have hexit : ∀ᵐ ω ∂markovChainLaw (Measure.dirac w) κ,
        ∃ n : ℕ, x₀.natAbs + 1 ≤ (coordX (ω n)).natAbs := by
      simpa [pathLaw_eq_markovChainLaw hst w] using hs.ae_exit_ball (x₀.natAbs + 1) (by omega) w
    filter_upwards [hexit] with ω ⟨n, hn⟩
    have hnC : ω n ∈ B ∪ C := Or.inr fun ⟨hxn, _⟩ ↦ by rw [hxn] at hn; omega
    exact ne_top_of_le_ne_top (WithTop.natCast_ne_top n)
      (hittingAfter_le_of_mem (Nat.zero_le n) hnC)
  let φ : S → ℝ := fun z ↦
    if coordX z = x₀ ∧ 0 ≤ s * coordY z then ((s * coordY z : ℤ) : ℝ) / (h : ℝ) else 0
  have hφ_nn : ∀ z : S, 0 ≤ φ z := fun z ↦ by
    dsimp [φ]; split_ifs with hz
    · have : (0 : ℝ) ≤ ((s * coordY z : ℤ) : ℝ) := by exact_mod_cast hz.2
      positivity
    · exact le_rfl
  have hsy_le_h : ∀ z : S, coordX z = x₀ → s * coordY z ≤ (h : ℤ) := fun z hzx ↦ by
    have habs := hs.coordY_natAbs_le z
    rw [hzx] at habs; change (coordY z).natAbs ≤ h at habs
    rcases hs_cases with rfl | rfl <;> omega
  have hφ_le1 : ∀ z : S, φ z ≤ 1 := fun z ↦ by
    dsimp [φ]; split_ifs with hz
    · rw [div_le_one (by exact_mod_cast (by omega : 0 < h))]; exact_mod_cast hsy_le_h z hz.1
    · exact zero_le_one
  have hφ_eq : φ v₁ = κ.hitBeforeProb B C v₁ := by
    refine κ.eq_hitBeforeProb_of_bounded hB hC hBC hhit_BC (measurable_of_countable φ)
      ⟨1, fun z ↦ by rw [abs_of_nonneg (hφ_nn z)]; exact hφ_le1 z⟩
      (fun z ⟨hzx, hzy⟩ ↦ ?_) (fun z hzC ↦ ?_) (fun z hzBC ↦ ?_) v₁
    · have hge0 : 0 ≤ s * coordY z := by rw [hzy, ← mul_assoc, hs_sq, one_mul]; omega
      dsimp [φ]; rw [ite_eq_left ⟨hzx, hge0⟩, hzy, ← mul_assoc, hs_sq, one_mul, Int.cast_natCast,
        div_self (Nat.cast_ne_zero.mpr (by omega))]
    · dsimp [φ]; split_ifs with hz
      · have hsy0 : s * coordY z = 0 := by
          have : ¬ (1 ≤ s * coordY z) := fun h1 ↦ hzC ⟨hz.1, h1⟩
          omega
        simp [hsy0]
      · rfl
    · have hz_notC : ¬ (z ∈ C) := fun hc ↦ hzBC (Or.inr hc)
      have hz_notB : ¬ (z ∈ B) := fun hb ↦ hzBC (Or.inl hb)
      dsimp [C] at hz_notC; push Not at hz_notC
      have hsy_lt : s * coordY z < (h : ℤ) :=
        lt_of_le_of_ne (hsy_le_h z hz_notC.1) fun heq ↦ hz_notB ⟨hz_notC.1, by
          rw [← one_mul (coordY z), ← hs_sq, mul_assoc, heq]⟩
      rw [integral_transitionKernelOfMatrix_srwMatrix G hs.deg_pos φ hφ_nn ⟨1, hφ_le1⟩ z]
      exact (hs.tooth_interior_harmonic x₀ s φ z hs_cases hz_notC.1 hz_notC.2 hsy_lt
        fun w hwx hw0 ↦ ite_eq_left ⟨hwx, hw0⟩).symm
  have hsv₁ : s * coordY v₁ = 1 := hv₁y ▸ hs_sq
  rw [κ.ennrealHitBeforeProb_eq_ofReal_hitBeforeProb, ← hφ_eq]
  dsimp [φ]; rw [ite_eq_left ⟨hv₁x, by omega⟩, hsv₁, Int.cast_one]

private lemma tooth_trajectory_collision {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    {coordX coordY : S → ℤ} {toothHeight : ℤ → ℕ}
    (hs : ToothWalkSpec G coordX coordY toothHeight) {u u' : S} {s : ℤ} {T : ℕ}
    {ω ω' : ℕ → S} (hx : coordX u = coordX u') (hy'0 : coordY u' = 0) (hy_ne : coordY u ≠ 0)
    (hev_y₀ : Even (coordY u)) (hs_cases : s = 1 ∨ s = -1) (hsy₀_ge : 2 ≤ s * coordY u)
    (hω : ω ∈ validPathSet G u) (hω' : ω' ∈ validPathSet G u')
    (hω'_stay : ∀ t ≤ T, coordX (ω' t) = coordX u)
    (hω'_pos : ∀ t, 1 ≤ t → t ≤ T → 1 ≤ s * coordY (ω' t))
    (hω'_tip : s * coordY (ω' T) = (toothHeight (coordX u) : ℤ)) :
    SameHorizCollision coordX ω ω' := by
  obtain ⟨hω0, hωadj⟩ := hω; obtain ⟨hω'0, hω'adj⟩ := hω'
  set x₀ : ℤ := coordX u; set h : ℕ := toothHeight x₀
  let D : ℕ → ℤ := fun t ↦ s * coordY (ω t) - s * coordY (ω' t)
  have hD0_ge : 0 ≤ D 0 := by dsimp [D]; rw [hω0, hω'0, hy'0, mul_zero, sub_zero]; omega
  have hD0_ev : Even (D 0) := by
    dsimp [D]; rw [hω0, hω'0, hy'0, mul_zero, sub_zero]
    obtain ⟨r, hr⟩ := hev_y₀; exact ⟨s * r, by rw [hr]; ring⟩
  have hstay_of_no0 : ∀ K, (∀ t < K, coordY (ω t) ≠ 0) → ∀ t ≤ K, coordX (ω t) = x₀ := by
    intro K hno t ht
    induction t with
    | zero => rw [hω0]
    | succ t ih =>
      rcases hs.adj_step (hωadj t) with ⟨hxt, _⟩ | ⟨hy0, _, _⟩
      · exact hxt.trans (ih (by omega))
      · exact absurd hy0 (hno t (by omega))
  have hN_exists : ∃ N : ℕ, N ≤ T ∧ (∀ t ≤ N, coordX (ω t) = x₀) ∧ D N ≤ 0 := by
    classical
    by_cases hex0 : ∃ t ≤ T, coordY (ω t) = 0
    · let S₀ := Nat.find hex0; have hS₀_spec := Nat.find_spec hex0
      have hS₀_pos : 1 ≤ S₀ := by
        by_contra! h0; exact hy_ne (hω0 ▸ (by omega : S₀ = 0) ▸ hS₀_spec.2)
      refine ⟨S₀, hS₀_spec.1, hstay_of_no0 S₀ fun t ht h0 ↦
        Nat.find_min hex0 ht ⟨ht.le.trans hS₀_spec.1, h0⟩, ?_⟩
      have h1 := hω'_pos S₀ hS₀_pos hS₀_spec.1
      dsimp [D]; rw [hS₀_spec.2, mul_zero]; omega
    · push Not at hex0
      have hω_stay := hstay_of_no0 T fun t ht ↦ hex0 t (by omega)
      refine ⟨T, le_rfl, hω_stay, ?_⟩
      have habs := hs.coordY_natAbs_le (ω T)
      rw [hω_stay T le_rfl] at habs; change (coordY (ω T)).natAbs ≤ h at habs
      have hle_h : s * coordY (ω T) ≤ (h : ℤ) := by rcases hs_cases with rfl | rfl <;> omega
      dsimp [D]; rw [hω'_tip]; omega
  obtain ⟨N, hNT, hω_stay, hDN⟩ := hN_exists
  have hD_step : ∀ t < N, D (t + 1) - D t = -2 ∨ D (t + 1) - D t = 0 ∨ D (t + 1) - D t = 2 := by
    intro t ht
    have hy_step : ∀ (z : ℕ → S), (∀ k, G.Adj (z k) (z (k + 1))) →
        coordX (z (t + 1)) = coordX (z t) →
        s * coordY (z (t + 1)) - s * coordY (z t) = 1 ∨
          s * coordY (z (t + 1)) - s * coordY (z t) = -1 := fun z hz hxz ↦ by
      have hyz : (coordY (z (t + 1)) - coordY (z t)).natAbs = 1 := by
        rcases hs.adj_step (hz t) with ⟨_, hy⟩ | ⟨_, _, hx'⟩
        · exact hy
        · rw [hxz, sub_self, Int.natAbs_zero] at hx'; omega
      rcases hs_cases with rfl | rfl <;> omega
    have hd1 := hy_step ω hωadj ((hω_stay (t + 1) (by omega)).trans (hω_stay t (by omega)).symm)
    have hd2 := hy_step ω' hω'adj
      ((hω'_stay (t + 1) (by omega)).trans (hω'_stay t (by omega)).symm)
    dsimp [D]; rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> omega
  obtain ⟨t, htN, ht0⟩ := discrete_ivt_even_zero N D hD0_ev hD_step hD0_ge hDN
  refine ⟨t, fun j hj ↦ ⟨(hω_stay j (hj.trans htN)).trans (hω0 ▸ rfl),
    (hω'_stay j ((hj.trans htN).trans hNT)).trans (hω'0 ▸ hx)⟩, ?_⟩
  refine hs.ext_coord ((hω_stay t htN).trans (hω'_stay t (htN.trans hNT)).symm) ?_
  dsimp [D] at ht0; rcases hs_cases with rfl | rfl <;> omega

private lemma toothWalkSpec_sameHorizCollision_case_backbone_right {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    [IsMarkovKernel (transitionKernelOfMatrix G.srwMatrix)]
    {coordX coordY : S → ℤ} {toothHeight : ℤ → ℕ}
    (hs : ToothWalkSpec G coordX coordY toothHeight) {u u' : S}
    (hpar : G.SameWalkParity u u') (hx : coordX u = coordX u')
    (hy'0 : coordY u' = 0) (hy_ne : coordY u ≠ 0) :
    ENNReal.ofReal ((1 : ℝ) / (4 * (max 1 (toothHeight (coordX u)) : ℝ))) ≤
      ((markovChainLaw (Measure.dirac u) (transitionKernelOfMatrix G.srwMatrix)).prod
        (markovChainLaw (Measure.dirac u') (transitionKernelOfMatrix G.srwMatrix)))
        {p | SameHorizCollision coordX p.1 p.2} := by
  let κ := transitionKernelOfMatrix G.srwMatrix
  set x₀ : ℤ := coordX u; set y₀ : ℤ := coordY u; set h : ℕ := toothHeight x₀
  have hev_y₀ : Even y₀ := hs.even_coordY_of_sameWalkParity hpar hx hy'0
  have hh_ge2 : 2 ≤ h :=
    (by obtain ⟨r, hr⟩ := hev_y₀; omega : 2 ≤ y₀.natAbs).trans (hs.coordY_natAbs_le u)
  set s : ℤ := if 0 < y₀ then 1 else -1
  have hs_cases : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hs_sq : s * s = 1 := by rcases hs_cases with h1 | h1 <;> simp [h1]
  have hsy₀_ge : 2 ≤ s * y₀ := by dsimp [s]; split_ifs <;> (obtain ⟨r, hr⟩ := hev_y₀; omega)
  obtain ⟨v₁, hv₁x, hv₁y, hadj₁⟩ := hs.exists_tooth_step hx hy'0 hy_ne hh_ge2
  let B : Set S := {w | coordX w = x₀ ∧ coordY w = s * (h : ℤ)}
  let C : Set S := {w | ¬ (coordX w = x₀ ∧ 1 ≤ s * coordY w)}
  have hB : MeasurableSet B := countable_measurableSet' B
  have hC : MeasurableSet C := countable_measurableSet' C
  have hprob_v₁ : κ.ennrealHitBeforeProb B C v₁ = ENNReal.ofReal (1 / (h : ℝ)) :=
    tooth_gamblerRuin_hitBeforeProb hs hs_cases hh_ge2 hv₁x hv₁y
  let A₁ : Set (ℕ → S) := {ω' | ω' 0 = u' ∧ ω' 1 = v₁}
  have hτ1 : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (fun _ ↦ (1 : WithTop ℕ)) :=
    isStoppingTime_const _ 1
  have hA₁_meas : MeasurableSet[hτ1.measurableSpace] A₁ := by
    rw [IsStoppingTime.measurableSpace_const]
    exact measurableSet_piLE_of_prefix fun x y hxy ↦ by simp [A₁, hxy 0 (by omega), hxy 1 le_rfl]
  have hA₁_prob : markovChainLaw (Measure.dirac u') κ A₁ = κ u' {v₁} := by
    have hpre : A₁ = (fun (x : ℕ → S) (i : Fin 2) ↦ x i.1) ⁻¹' {![u', v₁]} := by
      ext ω'; simp only [A₁, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        funext_iff, Fin.forall_fin_two]; rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      markovChainLaw_map_prefix_apply_singleton (Measure.dirac u') κ 1 ![u', v₁]]
    simp
  have hκ_ge : ENNReal.ofReal (1 / 4 : ℝ) ≤ κ u' {v₁} := by
    rw [transitionKernelOfMatrix_apply_singleton, G.srwMatrix_of_adj hadj₁]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div]
    exact inv_anti₀ (Nat.cast_pos.mpr (hs.deg_pos u')) (Nat.cast_le.mpr (hs.deg_le_four u'))
  let E₂ : Set (ℕ → S) := (A₁ ∩ {ω' | shift S ω' ∈ hitBeforeEvent B C}) ∩ validPathSet G u'
  have hE₂_prob : ENNReal.ofReal ((1 : ℝ) / (4 * (max 1 (toothHeight (coordX u)) : ℝ))) ≤
      markovChainLaw (Measure.dirac u') κ E₂ := by
    have hsmul := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
      (Measure.dirac u') κ hτ1 hA₁_meas (y := v₁) fun ω' ⟨hω', _⟩ ↦ hω'.2
    rw [show stoppedValue (fun n ↦ (shift S)^[n]) (fun _ ↦ (1 : WithTop ℕ)) = shift S from rfl,
      show A₁ ∩ {ω' : ℕ → S | ((1 : WithTop ℕ) ≠ ⊤)} = A₁ by ext ω'; simp] at hsmul
    have hshift_meas : Measurable (shift S) := by simpa using measurable_shift_iterate (α := S) 1
    have happ := congrArg (fun μ ↦ μ (hitBeforeEvent B C)) hsmul
    rw [Measure.map_apply hshift_meas (measurableSet_hitBeforeEvent hB hC),
      Measure.restrict_apply ((measurableSet_hitBeforeEvent hB hC).preimage hshift_meas),
      Set.inter_comm, smul_apply, smul_eq_mul,
      ← κ.ennrealHitBeforeProb_def B C v₁, hprob_v₁, hA₁_prob] at happ
    have heq_meas : markovChainLaw (Measure.dirac u') κ E₂ =
        markovChainLaw (Measure.dirac u') κ (A₁ ∩ shift S ⁻¹' hitBeforeEvent B C) := by
      refine measure_congr ?_
      filter_upwards [ae_validPath_srwMatrix G u'] with ω' hω'
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω'⟩⟩
    rw [heq_meas, happ]
    have hmax_eq : max (1 : ℝ) (h : ℝ) = (h : ℝ) := max_eq_right (Nat.one_le_cast.mpr (by omega))
    change ENNReal.ofReal (1 / (4 * max (1 : ℝ) (h : ℝ))) ≤ _
    rw [hmax_eq, show (1 : ℝ) / (4 * (h : ℝ)) = (1 / 4 : ℝ) * (1 / (h : ℝ)) by ring,
      ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right hκ_ge zero_le
  have hE₁_prob : markovChainLaw (Measure.dirac u) κ (validPathSet G u) = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_validPathSet G u)).mp
      (ae_iff.mp (ae_validPath_srwMatrix G u))
  have hsub_coll : validPathSet G u ×ˢ E₂ ⊆
      {p : (ℕ → S) × (ℕ → S) | SameHorizCollision coordX p.1 p.2} := by
    rintro ⟨ω, ω'⟩ ⟨hω, ⟨_, hhit⟩, hω'⟩
    change shift S ω' ∈ hitBeforeEvent B C at hhit
    rw [mem_hitBeforeEvent_iff] at hhit
    cases hmB : hittingAfter (fun k z ↦ z k) B 0 (shift S ω') with
    | top => rw [hmB] at hhit; exact absurd hhit not_top_lt
    | coe m =>
      rw [hmB] at hhit
      have hm_memB : (shift S ω') m ∈ B := by
        have hm' := hittingAfter_mem_set_of_ne_top (u := fun k (z : ℕ → S) ↦ z k) (s := B) (n := 0)
          (ω := shift S ω') (by simp [hmB])
        rwa [show (hittingAfter (fun k (z : ℕ → S) ↦ z k) B 0 (shift S ω')).untopA = m by
          rw [hmB]; rfl] at hm'
      have hnotC : ∀ j ≤ m, (shift S ω') j ∉ C := fun j hjm hjC ↦
        not_lt_of_ge ((hittingAfter_le_iff (i := m)).mpr ⟨j, ⟨Nat.zero_le j, hjm⟩, hjC⟩) hhit
      refine tooth_trajectory_collision hs hx hy'0 hy_ne hev_y₀ hs_cases hsy₀_ge hω hω'
        (T := m + 1) (fun t ht ↦ ?_) (fun t ht1 htT ↦ ?_) ?_
      · rcases eq_or_ne t 0 with rfl | ht0
        · rw [hω'.1, ← hx]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
          have hj := hnotC j (by omega); dsimp [C] at hj; push Not at hj
          simpa [shift_apply] using hj.1
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        have hj := hnotC j (by omega); dsimp [C] at hj; push Not at hj
        simpa [shift_apply] using hj.2
      · have hyT : coordY (ω' (m + 1)) = s * (h : ℤ) := by simpa [shift_apply] using hm_memB.2
        rw [hyT, ← mul_assoc, hs_sq, one_mul]
  calc ENNReal.ofReal ((1 : ℝ) / (4 * (max 1 (toothHeight (coordX u)) : ℝ)))
      ≤ 1 * markovChainLaw (Measure.dirac u') κ E₂ := by rw [one_mul]; exact hE₂_prob
    _ = ((markovChainLaw (Measure.dirac u) κ).prod
          (markovChainLaw (Measure.dirac u') κ)) (validPathSet G u ×ˢ E₂) := by
        rw [Measure.prod_prod, hE₁_prob]
    _ ≤ ((markovChainLaw (Measure.dirac u) κ).prod
          (markovChainLaw (Measure.dirac u') κ)) {p | SameHorizCollision coordX p.1 p.2} :=
        measure_mono hsub_coll

private lemma toothWalkSpec_sameHorizCollision_boundary {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    [IsMarkovKernel (transitionKernelOfMatrix G.srwMatrix)]
    {coordX coordY : S → ℤ} {toothHeight : ℤ → ℕ}
    (hs : ToothWalkSpec G coordX coordY toothHeight) {u u' : S}
    (hpar : G.SameWalkParity u u') (hx : coordX u = coordX u')
    (hbdry : u = u' ∨ coordY u = 0 ∨ coordY u' = 0) :
    ENNReal.ofReal ((1 : ℝ) / (4 * (max 1 (toothHeight (coordX u)) : ℝ))) ≤
      ((markovChainLaw (Measure.dirac u) (transitionKernelOfMatrix G.srwMatrix)).prod
        (markovChainLaw (Measure.dirac u') (transitionKernelOfMatrix G.srwMatrix)))
        {p | SameHorizCollision coordX p.1 p.2} := by
  let κ := transitionKernelOfMatrix G.srwMatrix
  by_cases heq : u = u'
  · subst heq
    have hu0 : markovChainLaw (Measure.dirac u) κ (validPathSet G u) = 1 :=
      (prob_compl_eq_zero_iff (measurableSet_validPathSet G u)).mp
        (ae_iff.mp (ae_validPath_srwMatrix G u))
    have hprob1 : ((markovChainLaw (Measure.dirac u) κ).prod
        (markovChainLaw (Measure.dirac u) κ)) {p | SameHorizCollision coordX p.1 p.2} = 1 :=
      le_antisymm prob_le_one <| by
        calc (1 : ℝ≥0∞)
            = ((markovChainLaw (Measure.dirac u) κ).prod
                (markovChainLaw (Measure.dirac u) κ)) (validPathSet G u ×ˢ validPathSet G u) := by
              rw [Measure.prod_prod, hu0, mul_one]
          _ ≤ ((markovChainLaw (Measure.dirac u) κ).prod
                (markovChainLaw (Measure.dirac u) κ)) {p | SameHorizCollision coordX p.1 p.2} :=
            measure_mono fun p ⟨hp1, hp2⟩ ↦ ⟨0, fun j hj ↦ by
              obtain rfl : j = 0 := by omega
              exact ⟨rfl, rfl⟩, hp1.1.trans hp2.1.symm⟩
    rw [hprob1]
    have hge1 : (1 : ℝ) ≤ max (1 : ℝ) (toothHeight (coordX u) : ℝ) := le_max_left _ _
    exact ENNReal.ofReal_le_one.mpr ((div_le_one (by positivity)).mpr (by linarith))
  · rcases hbdry with h1 | hy0 | hy'0
    · exact absurd h1 heq
    · have hy'ne : coordY u' ≠ 0 := fun h0 ↦ heq (hs.ext_coord hx (hy0.trans h0.symm))
      have hswap := toothWalkSpec_sameHorizCollision_case_backbone_right hs hpar.symm hx.symm hy0
        hy'ne
      rw [← hx] at hswap
      refine hswap.trans ?_
      rw [← Measure.prod_swap (μ := markovChainLaw (Measure.dirac u') κ),
        Measure.map_apply measurable_swap (measurableSet_sameHorizCollision coordX)]
      exact measure_mono fun _ hp ↦ sameHorizCollision_symm hp
    · exact toothWalkSpec_sameHorizCollision_case_backbone_right hs hpar hx hy'0
        fun h0 ↦ heq (hs.ext_coord hx (h0.trans hy'0.symm))

private lemma hittingAfter_zero_eq_coe_congr {α : Type*} {D : Set α} {i : ℕ} {w₁ w₂ : ℕ → α}
    (hw : ∀ k ≤ i, w₁ k = w₂ k) :
    hittingAfter (fun k w ↦ w k) D 0 w₁ = (i : WithTop ℕ) ↔
      hittingAfter (fun k w ↦ w k) D 0 w₂ = (i : WithTop ℕ) := by
  have hle_iff : ∀ r ≤ i, hittingAfter (fun k w ↦ w k) D 0 w₁ ≤ (r : WithTop ℕ) ↔
      hittingAfter (fun k w ↦ w k) D 0 w₂ ≤ (r : WithTop ℕ) := fun r hr ↦ by
    change hittingAfter (fun k w ↦ w k) D 0 w₁ ≤ WithTop.some r ↔
      hittingAfter (fun k w ↦ w k) D 0 w₂ ≤ WithTop.some r
    rw [hittingAfter_le_iff (i := r), hittingAfter_le_iff (i := r)]
    exact ⟨fun ⟨j, ⟨_, hjr⟩, hjD⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjr⟩, hw j (hjr.trans hr) ▸ hjD⟩,
      fun ⟨j, ⟨_, hjr⟩, hjD⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjr⟩, (hw j (hjr.trans hr)).symm ▸ hjD⟩⟩
  have heq_iff : ∀ z : ℕ → α, hittingAfter (fun k w ↦ w k) D 0 z = (i : WithTop ℕ) ↔
      hittingAfter (fun k w ↦ w k) D 0 z ≤ (i : WithTop ℕ) ∧
        ∀ r < i, ¬ (hittingAfter (fun k w ↦ w k) D 0 z ≤ (r : WithTop ℕ)) := fun z ↦ by
    refine ⟨fun hz ↦ ⟨hz.le, fun r hri hle ↦ ?_⟩, fun ⟨hlei, hmin⟩ ↦ le_antisymm hlei ?_⟩
    · rw [hz] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
    · by_contra! hlt
      cases hηz : hittingAfter (fun k w ↦ w k) D 0 z with
      | top => simp [hηz] at hlt
      | coe r => exact hmin r (Nat.cast_lt.mp (hηz ▸ hlt)) hηz.le
  rw [heq_iff w₁, heq_iff w₂, hle_iff i le_rfl]
  exact and_congr_right' (forall₂_congr fun r hri ↦ not_congr (hle_iff r hri.le))

private lemma toothWalkSpec_stopped_stay_prob {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    [IsMarkovKernel (transitionKernelOfMatrix G.srwMatrix)]
    {coordX coordY : S → ℤ} {toothHeight : ℤ → ℕ}
    (hs : ToothWalkSpec G coordX coordY toothHeight) {u u' : S}
    (hpar : G.SameWalkParity u u') (hx : coordX u = coordX u') :
    let D : Set (S × S) := {q | q.1 = q.2 ∨ coordY q.1 = 0 ∨ coordY q.2 = 0}
    let η : (ℕ → S × S) → WithTop ℕ := hittingAfter (fun k w ↦ w k) D 0
    let hη : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × S)) η :=
      Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) (countable_measurableSet' D)
    let A : Set (ℕ → S × S) := {w | η w ≠ ⊤ ∧ ∀ j : ℕ, (j : WithTop ℕ) ≤ η w →
      coordX (w j).1 = coordX u ∧ coordX (w j).2 = coordX u ∧
        G.SameWalkParity (w j).1 (w j).2}
    MeasurableSet[hη.measurableSpace] A ∧
      markovChainLaw (Measure.dirac (u, u'))
        (transitionKernelOfMatrix G.srwMatrix ∥ₖ transitionKernelOfMatrix G.srwMatrix) A = 1 := by
  intro D η hη A
  have hst := G.isStochasticMatrix_srwMatrix hs.deg_pos
  let κ := transitionKernelOfMatrix G.srwMatrix
  set x₀ : ℤ := coordX u
  have hA_meas : MeasurableSet[hη.measurableSpace] A := by
    refine measurableSet_stopped_of_prefix hη (fun _ hw ↦ hw.1) fun i w₁ w₂ hw ↦ ?_
    have himp : ∀ (z₁ z₂ : ℕ → S × S), (∀ k ≤ i, z₁ k = z₂ k) →
        z₁ ∈ A ∧ η z₁ = (i : WithTop ℕ) → z₂ ∈ A ∧ η z₂ = (i : WithTop ℕ) :=
      fun z₁ z₂ hz ⟨⟨_, hzA⟩, hη₁⟩ ↦ by
        have hη₂ : η z₂ = (i : WithTop ℕ) := (hittingAfter_zero_eq_coe_congr (D := D) hz).mp hη₁
        refine ⟨⟨by rw [hη₂]; exact WithTop.natCast_ne_top i, fun j hj ↦ ?_⟩, hη₂⟩
        rw [hη₂] at hj; have hji : j ≤ i := Nat.cast_le.mp hj
        rw [← hz j hji]; exact hzA j (by rw [hη₁]; exact Nat.cast_le.mpr hji)
    exact ⟨himp w₁ w₂ hw, himp w₂ w₁ (fun k hk ↦ (hw k hk).symm)⟩
  refine ⟨hA_meas, ?_⟩
  have hA_amb : MeasurableSet A := hη.measurableSpace_le _ hA_meas
  rw [← prob_compl_eq_zero_iff hA_amb]
  let E_ex : Set (ℕ → S) := {ω₁ | ∃ n : ℕ, x₀.natAbs + 1 ≤ (coordX (ω₁ n)).natAbs}
  have hm_ex : MeasurableSet E_ex := by
    rw [show E_ex = ⋃ n : ℕ, (fun ω₁ : ℕ → S ↦ ω₁ n) ⁻¹' {s | x₀.natAbs + 1 ≤ (coordX s).natAbs} by
      ext ω₁; simp [E_ex]]
    exact MeasurableSet.iUnion fun n ↦
      (countable_measurableSet' _).preimage (measurable_pi_apply n)
  have hp1 : markovChainLaw (Measure.dirac u) κ (validPathSet G u ∩ E_ex) = 1 := by
    rw [← prob_compl_eq_zero_iff ((measurableSet_validPathSet G u).inter hm_ex)]
    have h3 : ∀ᵐ ω₁ ∂markovChainLaw (Measure.dirac u) κ, ω₁ ∈ E_ex := by
      rw [← pathLaw_eq_markovChainLaw hst u]
      exact hs.ae_exit_ball (x₀.natAbs + 1) (by omega) u
    exact ae_iff.mp ((ae_validPath_srwMatrix G u).and h3)
  have hp2 : markovChainLaw (Measure.dirac u') κ (validPathSet G u') = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_validPathSet G u')).mp
      (ae_iff.mp (ae_validPath_srwMatrix G u'))
  let P_pair := (markovChainLaw (Measure.dirac u) κ).prod (markovChainLaw (Measure.dirac u') κ)
  have hrect_null : P_pair (((validPathSet G u ∩ E_ex) ×ˢ validPathSet G u')ᶜ) = 0 :=
    (prob_compl_eq_zero_iff (((measurableSet_validPathSet G u).inter hm_ex).prod
      (measurableSet_validPathSet G u'))).mpr (by rw [Measure.prod_prod, hp1, hp2, mul_one])
  have hzip : Measurable (fun p : (ℕ → S) × (ℕ → S) ↦ fun n ↦ (p.1 n, p.2 n)) := by fun_prop
  rw [show markovChainLaw (Measure.dirac (u, u')) (κ ∥ₖ κ) =
      P_pair.map (fun p n ↦ (p.1 n, p.2 n)) by
        dsimp [P_pair]; rw [← Measure.dirac_prod_dirac, Measure.markovChainLaw_parallelComp],
    Measure.map_apply hzip hA_amb.compl]
  refine measure_mono_null (fun p hp_notA ↦ ?_) hrect_null
  by_contra hmem; rw [Set.notMem_compl_iff] at hmem
  obtain ⟨⟨⟨h10, h1adj⟩, ⟨n_ex, hn_ex⟩⟩, ⟨h20, h2adj⟩⟩ := hmem
  apply hp_notA
  let w : ℕ → S × S := fun n ↦ (p.1 n, p.2 n)
  have hη_ne_top : η w ≠ ⊤ := fun htop ↦ by
    have hnotD : ∀ k : ℕ, w k ∉ D := fun k hkD ↦ by
      have hle : η w ≤ (k : WithTop ℕ) :=
        hittingAfter_le_of_mem (u := fun j (z : ℕ → S × S) ↦ z j) (Nat.zero_le k) hkD
      rw [htop] at hle; simp at hle
    have hstay1 : ∀ k : ℕ, coordX (p.1 k) = x₀ := fun k ↦ by
      induction k with
      | zero => rw [h10]
      | succ k ih =>
        rcases hs.adj_step (h1adj k) with ⟨hxk, _⟩ | ⟨hy0, _, _⟩
        · exact hxk.trans ih
        · exact absurd hy0 fun h0 ↦ hnotD k (Or.inr (Or.inl h0))
    rw [hstay1 n_ex] at hn_ex; omega
  refine ⟨hη_ne_top, ?_⟩
  cases hηw : η w with
  | top => exact absurd hηw hη_ne_top
  | coe m =>
    intro j hj; have hjm : j ≤ m := Nat.cast_le.mp hj
    induction j with
    | zero =>
      change coordX (p.1 0) = x₀ ∧ coordX (p.2 0) = x₀ ∧ G.SameWalkParity (p.1 0) (p.2 0)
      rw [h10, h20]; exact ⟨rfl, hx.symm, hpar⟩
    | succ j ih =>
      obtain ⟨hxj1, hxj2, hpj⟩ := ih (Nat.cast_le.mpr (by omega)) (by omega)
      have hj_notD : w j ∉ D := fun hjD ↦ by
        have hle : η w ≤ (j : WithTop ℕ) :=
          hittingAfter_le_of_mem (u := fun k (z : ℕ → S × S) ↦ z k) (Nat.zero_le j) hjD
        rw [hηw] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
      have hstep1 : coordX (p.1 (j + 1)) = coordX (p.1 j) := by
        rcases hs.adj_step (h1adj j) with ⟨hx', _⟩ | ⟨hy0, _, _⟩
        · exact hx'
        · exact absurd hy0 fun h0 ↦ hj_notD (Or.inr (Or.inl h0))
      have hstep2 : coordX (p.2 (j + 1)) = coordX (p.2 j) := by
        rcases hs.adj_step (h2adj j) with ⟨hx', _⟩ | ⟨hy0, _, _⟩
        · exact hx'
        · exact absurd hy0 fun h0 ↦ hj_notD (Or.inr (Or.inr h0))
      exact ⟨hstep1.trans hxj1, hstep2.trans hxj2, sameWalkParity_adj_step hpj (h1adj j) (h2adj j)⟩

private lemma toothWalkSpec_sameHorizCollision_ge {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {G : SimpleGraph S} [G.LocallyFinite]
    {coordX coordY : S → ℤ} {toothHeight : ℤ → ℕ}
    (hs : ToothWalkSpec G coordX coordY toothHeight) (u u' : S)
    (hpar : G.SameWalkParity u u') (hx : coordX u = coordX u') :
    (1 : ℝ) / (4 * (max 1 (toothHeight (coordX u)) : ℝ)) ≤
      ((pathLaw G.srwMatrix u).prod (pathLaw G.srwMatrix u')).real
        {p | SameHorizCollision coordX p.1 p.2} := by
  have hst := G.isStochasticMatrix_srwMatrix hs.deg_pos
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  let κ := transitionKernelOfMatrix G.srwMatrix
  rw [pathLaw_eq_markovChainLaw hst u, pathLaw_eq_markovChainLaw hst u']
  let P := markovChainLaw (Measure.dirac (u, u')) (κ ∥ₖ κ)
  let unpair : (ℕ → S × S) → (ℕ → S) × (ℕ → S) := fun w ↦ (fun k ↦ (w k).1, fun k ↦ (w k).2)
  let B_coll : Set (ℕ → S × S) := unpair ⁻¹' {p | SameHorizCollision coordX p.1 p.2}
  have hB_coll_meas : MeasurableSet B_coll :=
    (measurableSet_sameHorizCollision coordX).preimage (by fun_prop)
  have hpair_eq_P : ∀ a b : S,
      ((markovChainLaw (Measure.dirac a) κ).prod (markovChainLaw (Measure.dirac b) κ))
        {p | SameHorizCollision coordX p.1 p.2} =
      markovChainLaw (Measure.dirac (a, b)) (κ ∥ₖ κ) B_coll := fun a b ↦ by
    have hzip : Measurable (fun p : (ℕ → S) × (ℕ → S) ↦ fun n ↦ (p.1 n, p.2 n)) := by fun_prop
    rw [show {p : (ℕ → S) × (ℕ → S) | SameHorizCollision coordX p.1 p.2} =
        (fun p : (ℕ → S) × (ℕ → S) ↦ fun n ↦ (p.1 n, p.2 n)) ⁻¹' B_coll from rfl,
      ← Measure.map_apply hzip hB_coll_meas,
      ← Measure.markovChainLaw_parallelComp (Measure.dirac a) (Measure.dirac b) κ κ,
      Measure.dirac_prod_dirac]
  set x₀ : ℤ := coordX u
  set c : ℝ := (1 : ℝ) / (4 * (max 1 (toothHeight x₀) : ℝ))
  let D_stop : Set (S × S) := {q | q.1 = q.2 ∨ coordY q.1 = 0 ∨ coordY q.2 = 0}
  let η : (ℕ → S × S) → WithTop ℕ := hittingAfter (fun k w ↦ w k) D_stop 0
  let hη : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × S)) η :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) (countable_measurableSet' D_stop)
  let A : Set (ℕ → S × S) := {w | η w ≠ ⊤ ∧ ∀ j : ℕ, (j : WithTop ℕ) ≤ η w →
    coordX (w j).1 = x₀ ∧ coordX (w j).2 = x₀ ∧ G.SameWalkParity (w j).1 (w j).2}
  obtain ⟨hA_meas, hA_prob⟩ := toothWalkSpec_stopped_stay_prob hs hpar hx
  change P A = 1 at hA_prob
  have hsub_B : A ∩ {w | η w ≠ ⊤} ∩
      stoppedValue (fun n ↦ (shift (S × S))^[n]) η ⁻¹' B_coll ⊆ B_coll := by
    rintro w ⟨⟨⟨hηfin, hwA⟩, _⟩, hw_shift⟩
    cases hηw : η w with
    | top => exact absurd hηw hηfin
    | coe m =>
      rw [Set.mem_preimage, stoppedValue_of_eq hηw] at hw_shift
      obtain ⟨r, hconst_r, heq_r⟩ := hw_shift
      dsimp only [unpair] at hconst_r heq_r
      simp only [shift_iterate_apply] at hconst_r heq_r
      have hw0 := hwA 0 (by simp); have hwm := hwA m (by simp [hηw])
      refine ⟨r + m, fun j hj ↦ ?_, heq_r⟩
      by_cases hjm : j ≤ m
      · have hwj := hwA j (by rw [hηw]; exact WithTop.coe_le_coe.mpr hjm)
        exact ⟨hwj.1.trans hw0.1.symm, hwj.2.1.trans hw0.2.1.symm⟩
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + m := ⟨j - m, by omega⟩
        have hcr := hconst_r i (by omega); rw [Nat.zero_add] at hcr
        exact ⟨hcr.1.trans (hwm.1.trans hw0.1.symm), hcr.2.trans (hwm.2.1.trans hw0.2.1.symm)⟩
  have hSM := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
    (Measure.dirac (u, u')) (κ ∥ₖ κ) hη hA_meas hB_coll_meas
  have hcond_ge : ∀ w ∈ A ∩ {w | η w ≠ ⊤},
      ENNReal.ofReal c ≤
        markovChainLaw (Measure.dirac (stoppedValue (fun n z ↦ z n) η w)) (κ ∥ₖ κ) B_coll := by
    rintro w ⟨⟨hηfin, hwA⟩, _⟩
    cases hηw : η w with
    | top => exact absurd hηw hηfin
    | coe m =>
      rw [stoppedValue_of_eq hηw, ← Prod.eta (w m), ← hpair_eq_P (w m).1 (w m).2]
      have hwm := hwA m (by simp [hηw])
      have hmD : w m ∈ D_stop := by
        have hm' := hittingAfter_mem_set_of_ne_top (u := fun k (z : ℕ → S × S) ↦ z k)
          (s := D_stop) (n := 0) (ω := w) hηfin
        rwa [show (η w).untopA = m by rw [hηw]; rfl] at hm'
      simpa [c, hwm.1] using
        toothWalkSpec_sameHorizCollision_boundary hs hwm.2.2 (hwm.1.trans hwm.2.1.symm) hmD
  have hA_fin_eq : A ∩ {w | η w ≠ ⊤} = A := Set.inter_eq_left.mpr fun _ hw ↦ hw.1
  have hP_ge : ENNReal.ofReal c ≤ P B_coll := by
    calc ENNReal.ofReal c
        = ∫⁻ _ in A ∩ {w | η w ≠ ⊤}, ENNReal.ofReal c ∂P := by
          rw [MeasureTheory.setLIntegral_const, hA_fin_eq, hA_prob, mul_one]
      _ ≤ ∫⁻ w in A ∩ {w | η w ≠ ⊤},
            markovChainLaw (Measure.dirac (stoppedValue (fun n z ↦ z n) η w))
              (κ ∥ₖ κ) B_coll ∂P :=
          setLIntegral_mono'
            ((hη.measurableSpace_le _ hA_meas).inter
              ((measurableSet_singleton ⊤).preimage hη.measurable').compl) hcond_ge
      _ = P (A ∩ {w | η w ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift (S × S))^[n]) η ⁻¹' B_coll) :=
          hSM.symm
      _ ≤ P B_coll := measure_mono hsub_B
  rw [Measure.real, hpair_eq_P u u']
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top P B_coll) hP_ge)

end AbstractToothBound

/-! ### 3. Instantiation on `combGraph` and `halfCombGraph` -/

section Instantiations

private lemma combGraph_toothWalkSpec (f : ℤ → ℕ) :
    ToothWalkSpec (combGraph f) (fun v ↦ v.1.1) (fun v ↦ v.1.2) f where
  ext_coord hx hy := Subtype.ext (Prod.ext hx hy)
  deg_pos := combGraph_degree_pos f
  deg_le_four := combGraph_degree_le f
  coordY_natAbs_le u := by have h1 := u.2.1; have h2 := u.2.2; omega
  adj_step hadj := (combGraph_adj.mp hadj).imp (fun ⟨hx, _⟩ ↦ ⟨hx.symm, by omega⟩)
    (fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv, by omega⟩)
  even_coordY_of_sameWalkParity {u u'} hpar hx hy'0 := by
    obtain ⟨k, hk⟩ := (combGraph_sameWalkParity_iff f u u').mp hpar
    exact ⟨k - u'.1.1, by omega⟩
  exists_tooth_step {u u'} hx hy'0 _ hh2 := by
    set s : ℤ := if 0 < u.1.2 then 1 else -1
    exact ⟨⟨(u.1.1, s), by dsimp [s]; split_ifs <;> omega, by dsimp [s]; split_ifs <;> omega⟩,
      rfl, rfl, combGraph_adj.mpr (Or.inl ⟨hx.symm, by dsimp [s]; rw [hy'0]; split_ifs <;> omega⟩)⟩
  tooth_interior_harmonic x₀ s φ w hs_cases hwx h1 hlt hφ := by
    subst hwx; rw [sum_srwMatrix_combGraph φ w]
    rcases hs_cases with rfl | rfl
    · simp only [one_mul] at h1 hlt hφ
      rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left hlt,
        hφ ⟨(w.1.1, w.1.2 + 1), by dsimp; omega, by dsimp; omega⟩ rfl (by dsimp; omega),
        hφ ⟨(w.1.1, w.1.2 - 1), by dsimp; omega, by dsimp; omega⟩ rfl (by dsimp; omega),
        hφ w rfl (by omega)]; dsimp only; push_cast; ring
    · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
        hφ ⟨(w.1.1, w.1.2 + 1), by dsimp; omega, by dsimp; omega⟩ rfl (by dsimp; omega),
        hφ ⟨(w.1.1, w.1.2 - 1), by dsimp; omega, by dsimp; omega⟩ rfl (by dsimp; omega),
        hφ w rfl (by omega)]; dsimp only; push_cast; ring
  ae_exit_ball _ hR u := combGraph_ae_exit_ball f hR u

private lemma halfCombGraph_toothWalkSpec (f : ℕ → ℕ) :
    ToothWalkSpec (halfCombGraph f) (fun v ↦ (v.1.1 : ℤ)) (fun v ↦ (v.1.2 : ℤ))
      (fun x ↦ f x.toNat) where
  ext_coord hx hy := Subtype.ext (Prod.ext (Int.ofNat.inj hx) (Int.ofNat.inj hy))
  deg_pos := halfCombGraph_degree_pos f
  deg_le_four u := (halfCombGraph_degree_le f u).trans (by omega)
  coordY_natAbs_le u := by simpa using u.2
  adj_step hadj := (halfCombGraph_adj.mp hadj).imp
    (fun ⟨hx, _⟩ ↦ ⟨congrArg Int.ofNat hx.symm, by omega⟩)
    (fun ⟨hu, hv, _⟩ ↦ ⟨congrArg Int.ofNat hu, congrArg Int.ofNat hv, by omega⟩)
  even_coordY_of_sameWalkParity {u u'} hpar hx hy'0 := by
    obtain ⟨k, hk⟩ := (halfCombGraph_sameWalkParity_iff f u u').mp hpar
    exact ⟨(k : ℤ) - (u'.1.1 : ℤ), by omega⟩
  exists_tooth_step {u u'} hx hy'0 hy_ne hh2 := by
    have hu2_ne : u.1.2 ≠ 0 := fun h0 ↦ hy_ne (by simp [h0])
    have hy_pos : (0 : ℤ) < (u.1.2 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hu2_ne
    have hf2 : 2 ≤ f u.1.1 := by simpa using hh2
    have hu'2 : u'.1.2 = 0 := by omega
    exact ⟨⟨(u.1.1, 1), by dsimp; omega⟩, rfl, (ite_eq_left hy_pos).symm,
      halfCombGraph_adj.mpr (Or.inl ⟨(Int.ofNat.inj hx).symm, Or.inl (by dsimp; omega)⟩)⟩
  tooth_interior_harmonic x₀ s φ w hs_cases hwx h1 hlt hφ := by
    subst hwx; rcases hs_cases with rfl | rfl
    · simp only [one_mul, Int.toNat_natCast] at h1 hlt hφ
      have hlt' : w.1.2 < f w.1.1 := Int.ofNat_lt.mp hlt
      rw [sum_srwMatrix_halfCombGraph φ w, ite_eq_right (by omega), dite_eq_left hlt',
        hφ ⟨(w.1.1, w.1.2 + 1), hlt'⟩ rfl (by dsimp; omega),
        hφ ⟨(w.1.1, w.1.2 - 1), by dsimp; omega⟩ rfl (by dsimp; omega),
        hφ w rfl (by omega)]; dsimp only
      have h1' : ((w.1.2 - 1 : ℕ) : ℤ) = (w.1.2 : ℤ) - 1 := by omega
      rw [show (((w.1.2 - 1 : ℕ) : ℤ) : ℝ) = (w.1.2 : ℝ) - 1 by
        simpa using congrArg (Int.cast : ℤ → ℝ) h1']; push_cast; ring
    · omega
  ae_exit_ball _ hR u := by simpa using halfCombGraph_ae_exit_ball f hR u

/-- **Same-tooth collision lower bound on `combGraph f`**: if `u` and `u'` have the same walk
parity and the same horizontal coordinate `x₀ = u.1.1 = u'.1.1`, two independent simple random
walks started at `u` and `u'` experience a `SameHorizCollision` with probability at least
`1 / (4 * max 1 (f x₀))`. -/
theorem combGraph_sameHorizCollision_ge (f : ℤ → ℕ) (u u' : CombVertex f)
    (hpar : (combGraph f).SameWalkParity u u') (hx : u.1.1 = u'.1.1) :
    (1 : ℝ) / (4 * (max 1 (f u.1.1) : ℝ)) ≤
      ((pathLaw (combGraph f).srwMatrix u).prod
        (pathLaw (combGraph f).srwMatrix u')).real
        {p | SameHorizCollision (fun v ↦ v.1.1) p.1 p.2} :=
  toothWalkSpec_sameHorizCollision_ge (combGraph_toothWalkSpec f) u u' hpar hx

/-- **Same-tooth collision lower bound on `halfCombGraph f`**: if `u` and `u'` have the same walk
parity and the same horizontal coordinate `x₀ = u.1.1 = u'.1.1`, two independent simple random
walks started at `u` and `u'` experience a `SameHorizCollision` with probability at least
`1 / (4 * max 1 (f x₀))`. -/
theorem halfCombGraph_sameHorizCollision_ge (f : ℕ → ℕ) (u u' : HalfCombVertex f)
    (hpar : (halfCombGraph f).SameWalkParity u u') (hx : u.1.1 = u'.1.1) :
    (1 : ℝ) / (4 * (max 1 (f u.1.1) : ℝ)) ≤
      ((pathLaw (halfCombGraph f).srwMatrix u).prod
        (pathLaw (halfCombGraph f).srwMatrix u')).real
        {p | SameHorizCollision (fun v ↦ (v.1.1 : ℤ)) p.1 p.2} := by
  simpa using toothWalkSpec_sameHorizCollision_ge (halfCombGraph_toothWalkSpec f) u u' hpar
    (congrArg Int.ofNat hx)

end Instantiations

end SimpleGraph
