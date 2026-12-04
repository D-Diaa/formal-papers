module

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.CycleFlux

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.Probability.MarkovChain.Unichain

/-!
# Finite-State CTMC Stationary Uniqueness and Lyapunov Drift Tail Bounds

Stationary existence, strict positivity, and uniqueness for finite-state irreducible continuous-time
Markov jump generators, together with the discrete/continuous Lyapunov drift tail bound of
Bertsimas–Gamarnik–Tsitsiklis (2001) and Wang–Maguluri–Srikant (2021) on real-valued
(not necessarily nonnegative) Lyapunov functions.

## Main declarations

* `ProbabilityTheory.isIrreducibleGenerator_jumpRateMatrix_iff`: characterization of generator
  irreducibility for `ProbabilityTheory.jumpRateMatrix q`.
* `ProbabilityTheory.existsUnique_isJumpInvariant_of_irreducible`,
  `ProbabilityTheory.existsUnique_isJumpInvariant_of_reachable`: existence and uniqueness of a
  stationary probability measure for finite irreducible Markov jump kernels.
* `ProbabilityTheory.IsJumpInvariant.measureReal_singleton_pos_of_irreducible`: every state has
  strictly positive stationary mass under irreducibility.
* `ProbabilityTheory.IsJumpInvariant.measureReal_apply_equiv_eq`: invariance of the unique
  stationary measure under off-diagonal rate-preserving permutations.
* `ProbabilityTheory.IsJumpInvariant.measureReal_ge_add_two_mul_le_of_drift`,
  `ProbabilityTheory.lyapunovDriftTailBound`, `ProbabilityTheory.lyapunovDriftTailBound_univ`,
  `ProbabilityTheory.lyapunovDriftTailBound_real`: Lyapunov drift tail bounds on finite-state
  stationary distributions, including lower-bounded / shifted Lyapunov functions.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace ProbabilityTheory

/-! ### 1. Stationary existence, positivity, and uniqueness for irreducible jump kernels -/

section StationaryUniqueness

variable {S : Type*} [Fintype S]

/-- `jumpRateMatrix q` is an irreducible Markov generator if and only if `q` has nonnegative
off-diagonal entries and every pair of states is joined by positive off-diagonal jumps. -/
theorem isIrreducibleGenerator_jumpRateMatrix_iff (q : S → S → ℝ) :
    (jumpRateMatrix q).IsIrreducibleGenerator ↔
      HasNonnegOffDiag q ∧
        ∀ u v : S, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < q a b) u v := by
  rw [Matrix.isIrreducibleGenerator_iff, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  refine and_congr Iff.rfl (forall₂_congr fun u v ↦ ?_)
  have hrel : (fun a b : S ↦ a ≠ b ∧ 0 < jumpRateMatrix q a b) =
      fun a b : S ↦ a ≠ b ∧ 0 < q a b := by
    ext a b
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, jumpRateMatrix_of_ne q hab]
  rw [hrel]

private lemma uniformizedChain_isStochastic_of_irreducible [DecidableEq S] [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    IsStochasticMatrix (Matrix.uniformizedChain Q (1 + Matrix.maxDepartureRate Q)) := by
  have hΛ : 0 < 1 + Matrix.maxDepartureRate Q := by
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  refine Matrix.isStochasticMatrix_uniformizedChain hQ hΛ fun i ↦ ?_
  linarith [Matrix.departureRate_le_maxDepartureRate Q i]

private lemma uniformizedChain_isIrreducible_of_irreducible [DecidableEq S] [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : Q.IsIrreducibleGenerator) :
    (Matrix.uniformizedChain Q (1 + Matrix.maxDepartureRate Q)).IsIrreducible := by
  set Λ : ℝ := 1 + Matrix.maxDepartureRate Q
  have hΛ : 0 < Λ := by
    dsimp only [Λ]; linarith [Matrix.maxDepartureRate_nonneg hQ.isMarkovGenerator.isMetzler]
  have hStoch : IsStochasticMatrix (Matrix.uniformizedChain Q Λ) :=
    uniformizedChain_isStochastic_of_irreducible hQ.isMarkovGenerator
  have hdiag : ∀ i : S, 0 < Matrix.uniformizedChain Q Λ i i := fun i ↦ by
    have hdep : Matrix.departureRate Q i ≤ Matrix.maxDepartureRate Q :=
      Matrix.departureRate_le_maxDepartureRate Q i
    rw [Matrix.uniformizedChain_diag, hQ.isMarkovGenerator.diag_eq_neg_departureRate i]
    have hlt : Matrix.departureRate Q i < Λ := by dsimp only [Λ]; linarith
    have hdiv : Matrix.departureRate Q i / Λ < 1 := (div_lt_one hΛ).mpr hlt
    linarith [show Λ⁻¹ * -Matrix.departureRate Q i = -(Matrix.departureRate Q i / Λ) by ring]
  refine (Matrix.isIrreducible_iff_forall_hasAccess hStoch.nonneg).mpr fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact ⟨1, le_rfl, by simpa using hdiag u⟩
  · have hreach := hQ.reachable u v
    induction hreach with
    | refl => exact absurd rfl huv
    | @tail b c _ hbc ih =>
      have hpos_bc : 0 < Matrix.uniformizedChain Q Λ b c := by
        rw [Matrix.uniformizedChain_of_ne Q Λ hbc.1]
        exact mul_pos (inv_pos.mpr hΛ) hbc.2
      by_cases hub : u = b
      · subst hub; exact Matrix.hasAccess_of_pos hpos_bc
      · exact (ih hub).trans hStoch.nonneg (Matrix.hasAccess_of_pos hpos_bc)

variable [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- On a nonempty finite measurable space with measurable singletons, every irreducible CTMC jump
generator admits a unique invariant probability measure. -/
theorem existsUnique_isJumpInvariant_of_irreducible (q : S → S → ℝ)
    (hq : (jumpRateMatrix q).IsIrreducibleGenerator) :
    ∃! μ : Measure S, IsProbabilityMeasure μ ∧ IsJumpInvariant μ q := by
  classical
  set Q : Matrix S S ℝ := jumpRateMatrix q
  set Λ : ℝ := 1 + Matrix.maxDepartureRate Q
  set P : Matrix S S ℝ := Matrix.uniformizedChain Q Λ
  have hΛ : 0 < Λ := by
    dsimp only [Λ]; linarith [Matrix.maxDepartureRate_nonneg hq.isMarkovGenerator.isMetzler]
  have hStoch : IsStochasticMatrix P :=
    uniformizedChain_isStochastic_of_irreducible hq.isMarkovGenerator
  have hUnichain : P.IsUnichain :=
    (uniformizedChain_isIrreducible_of_irreducible hq).isUnichain hStoch
  have hπ_prob : IsProbDist Q.stationaryWeight :=
    isProbDist_iff.mpr ⟨fun j ↦ (Matrix.stationaryWeight_pos hq j).le,
      Matrix.sum_stationaryWeight_eq_one hq⟩
  let μ₀ : Measure S := hπ_prob.toPMF.toMeasure
  have hμ₀_real : ∀ x : S, μ₀.real {x} = Q.stationaryWeight x := fun x ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      hπ_prob.toReal_toPMF_apply]
  have hμ₀_inv : IsJumpInvariant μ₀ q := by
    rw [isJumpInvariant_iff_vecMul_jumpRateMatrix]
    have hfun : (fun x : S ↦ μ₀.real {x}) = Q.stationaryWeight := funext hμ₀_real
    rw [hfun]; exact Matrix.stationaryWeight_vecMul_eq_zero hq
  refine ⟨μ₀, ⟨inferInstance, hμ₀_inv⟩, fun μ ⟨hprob, hinv⟩ ↦ ?_⟩
  have hμ_vec : (fun x : S ↦ μ.real {x}) ᵥ* Q = 0 :=
    isJumpInvariant_iff_vecMul_jumpRateMatrix.mp hinv
  have hμ_stat : IsStationaryMeasure P (fun x : S ↦ μ.real {x}) :=
    (Matrix.isStationaryMeasure_uniformizedChain_iff Q hΛ.ne' _).mpr hμ_vec
  have hμ_prob : IsProbDist (fun x : S ↦ μ.real {x}) := by
    refine isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, ?_⟩
    simp_rw [Measure.real_def]
    rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}),
      ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
    simp [Set.iUnion_of_singleton]
  have hstat_eq : (fun x : S ↦ μ.real {x}) = Q.stationaryWeight := by
    have h1 := hUnichain.eq_stationary hμ_prob hμ_stat
    have h2 := hUnichain.eq_stationary hπ_prob
      ((Matrix.isStationaryMeasure_uniformizedChain_iff Q hΛ.ne' _).mpr
        (Matrix.stationaryWeight_vecMul_eq_zero hq))
    exact h1.trans h2.symm
  refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
  have hx := congrFun hstat_eq x
  rw [← hμ₀_real x] at hx
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {x}) (measure_ne_top μ₀ {x})).mp hx

/-- Existence and uniqueness of the stationary probability measure in terms of `HasNonnegOffDiag`
and finite-chain reachability by positive off-diagonal transitions. -/
theorem existsUnique_isJumpInvariant_of_reachable (q : S → S → ℝ) (hq : HasNonnegOffDiag q)
    (hreach : ∀ u v : S, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < q a b) u v) :
    ∃! μ : Measure S, IsProbabilityMeasure μ ∧ IsJumpInvariant μ q :=
  existsUnique_isJumpInvariant_of_irreducible q
    ((isIrreducibleGenerator_jumpRateMatrix_iff q).mpr ⟨hq, hreach⟩)

/-- Any two invariant probability measures for the same irreducible jump rate kernel coincide. -/
theorem IsJumpInvariant.eq_of_irreducible {q : S → S → ℝ}
    (hq : (jumpRateMatrix q).IsIrreducibleGenerator) {μ₁ μ₂ : Measure S}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsJumpInvariant μ₁ q) (h₂ : IsJumpInvariant μ₂ q) : μ₁ = μ₂ := by
  obtain ⟨μ₀, _, huniq⟩ := existsUnique_isJumpInvariant_of_irreducible q hq
  exact (huniq μ₁ ⟨‹_›, h₁⟩).trans (huniq μ₂ ⟨‹_›, h₂⟩).symm

/-- Every state receives strictly positive probability mass under the invariant probability measure
of an irreducible finite-state Markov jump generator. -/
theorem IsJumpInvariant.measureReal_singleton_pos_of_irreducible {q : S → S → ℝ}
    (hq : (jumpRateMatrix q).IsIrreducibleGenerator) {μ : Measure S} [IsProbabilityMeasure μ]
    (hμ : IsJumpInvariant μ q) (x : S) : 0 < μ.real {x} := by
  classical
  have hpi : IsProbDist (jumpRateMatrix q).stationaryWeight :=
    isProbDist_iff.mpr ⟨fun j ↦ (Matrix.stationaryWeight_pos hq j).le,
      Matrix.sum_stationaryWeight_eq_one hq⟩
  let μ₀ : Measure S := hpi.toPMF.toMeasure
  have hμ₀_inv : IsJumpInvariant μ₀ q := by
    rw [isJumpInvariant_iff_vecMul_jumpRateMatrix]
    have hfun : (fun j : S ↦ μ₀.real {j}) = (jumpRateMatrix q).stationaryWeight :=
      funext fun j ↦ by
        rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j),
          hpi.toReal_toPMF_apply]
    rw [hfun]; exact Matrix.stationaryWeight_vecMul_eq_zero hq
  have heq : μ = μ₀ := hμ.eq_of_irreducible hq hμ₀_inv
  rw [heq, Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    hpi.toReal_toPMF_apply]
  exact Matrix.stationaryWeight_pos hq x

omit [Nonempty S] in
/-- Pushing forward a jump-invariant measure along a state-space bijection preserves jump
invariance for the transported rate kernel. -/
theorem IsJumpInvariant.measure_map_equiv {q q₁ : S → S → ℝ} {μ : Measure S} [IsFiniteMeasure μ]
    (hμ : IsJumpInvariant μ q) (e : Equiv.Perm S)
    (he : ∀ ⦃x y : S⦄, x ≠ y → q₁ (e x) (e y) = q x y) :
    IsJumpInvariant (μ.map e) q₁ := by
  intro g
  have hmeas_e : Measurable e := Measurable.of_discrete
  have hint : Integrable (jumpGenerator q₁ g) (μ.map e) := Integrable.of_finite
  rw [integral_map hmeas_e.aemeasurable hint.aestronglyMeasurable]
  have hfun : (fun x : S ↦ jumpGenerator q₁ g (e x)) = jumpGenerator q (g ∘ e) := by
    ext x
    rw [jumpGenerator_apply, jumpGenerator_apply,
      ← Equiv.sum_comp e (fun y ↦ q₁ (e x) y * (g y - g (e x)))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [he hxy]; rfl
  rw [hfun]; exact hμ (g ∘ e)

/-- Any state-space permutation preserving all off-diagonal jump rates preserves the unique
stationary probability mass of every state. -/
theorem IsJumpInvariant.measureReal_apply_equiv_eq {q : S → S → ℝ}
    (hq : (jumpRateMatrix q).IsIrreducibleGenerator) {μ : Measure S} [IsProbabilityMeasure μ]
    (hμ : IsJumpInvariant μ q) (e : Equiv.Perm S)
    (he : ∀ ⦃x y : S⦄, x ≠ y → q (e x) (e y) = q x y) (x : S) :
    μ.real {e x} = μ.real {x} := by
  have hmeas_e : Measurable e := Measurable.of_discrete
  have : IsProbabilityMeasure (μ.map e) :=
    ⟨by rw [Measure.map_apply hmeas_e MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap_inv : IsJumpInvariant (μ.map e) q := hμ.measure_map_equiv e he
  have hmap_eq : μ.map e = μ := hmap_inv.eq_of_irreducible hq hμ
  have hpre : (e ⁻¹' ({e x} : Set S)) = {x} := by
    ext y; simp [e.apply_eq_iff_eq]
  calc μ.real {e x}
      = (μ.map e).real {e x} := by rw [hmap_eq]
    _ = μ.real (e ⁻¹' ({e x} : Set S)) := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply hmeas_e (measurableSet_singleton _)]
    _ = μ.real {x} := by rw [hpre]

end StationaryUniqueness

/-! ### 2. Lyapunov drift tail bound (Bertsimas–Gamarnik–Tsitsiklis / Wang–Maguluri–Srikant) -/

section LyapunovDriftTailBound

private lemma max_zero_sub_max_zero_le {a b : ℝ} :
    max a 0 - max b 0 ≤ max (a - b) 0 := by
  simp only [max_def]; split_ifs <;> linarith

private lemma jumpGenerator_tail_test_low {S : Type*} [Fintype S] {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) {V : S → ℝ} {νmax t : ℝ} (hν : 0 ≤ νmax)
    (hstep : ∀ ⦃x y : S⦄, x ≠ y → 0 < q x y → |V y - V x| ≤ νmax)
    {s : S} (hlow : V s ≤ t) :
    jumpGenerator q (fun u ↦ max (V u - (t + νmax)) 0) s = 0 := by
  rw [jumpGenerator_apply]
  have hgs : max (V s - (t + νmax)) 0 = 0 := max_eq_right (by linarith)
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hsy : s = y
  · subst hsy; simp
  · rcases lt_or_eq_of_le (hq hsy) with hpos | h0
    · have hdiff := (abs_le.mp (hstep hsy hpos)).2
      have hgy : max (V y - (t + νmax)) 0 = 0 := max_eq_right (by linarith)
      rw [hgy, hgs, sub_self, mul_zero]
    · rw [← h0, zero_mul]

private lemma jumpGenerator_tail_test_mid {S : Type*} [Fintype S] {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) {V : S → ℝ} {B νmax qmax t : ℝ} (hν : 0 ≤ νmax) (hBt : B ≤ t)
    (hstep : ∀ ⦃x y : S⦄, x ≠ y → 0 < q x y → |V y - V x| ≤ νmax)
    (hup : ∀ (s : S) (A : Finset S),
      B < V s → (∀ s' ∈ A, V s < V s') → ∑ s' ∈ A, q s s' ≤ qmax)
    {s : S} (hts : t < V s) :
    jumpGenerator q (fun u ↦ max (V u - (t + νmax)) 0) s ≤ qmax * νmax := by
  classical
  let g : S → ℝ := fun u ↦ max (V u - (t + νmax)) 0
  let A : Finset S := Finset.univ.filter (fun y : S ↦ V s < V y)
  have hBs : B < V s := lt_of_le_of_lt hBt hts
  have hterm : ∀ y : S, q s y * (g y - g s) ≤ if y ∈ A then q s y * νmax else 0 := by
    intro y
    by_cases hsy : s = y
    · subst hsy
      have hsA : s ∉ A := by simp [A]
      simp [hsA]
    · rcases lt_or_eq_of_le (hq hsy) with hpos | h0
      · by_cases hyA : y ∈ A
        · simp only [hyA, ↓reduceIte]
          have hdiff := (abs_le.mp (hstep hsy hpos)).2
          have hgd : g y - g s ≤ νmax := by
            refine max_zero_sub_max_zero_le.trans ?_
            have : V y - (t + νmax) - (V s - (t + νmax)) = V y - V s := by ring
            rw [this]
            exact max_le hdiff hν
          exact mul_le_mul_of_nonneg_left hgd hpos.le
        · simp only [hyA, ↓reduceIte]
          have hVy : V y ≤ V s := not_lt.mp (by simpa [A] using hyA)
          have hgd : g y - g s ≤ 0 :=
            sub_nonpos.mpr (max_le_max_right 0 (sub_le_sub_right hVy _))
          exact mul_nonpos_of_nonneg_of_nonpos hpos.le hgd
      · by_cases hyA : y ∈ A <;> simp [← h0, hyA]
  calc jumpGenerator q g s
      = ∑ y : S, q s y * (g y - g s) := rfl
    _ ≤ ∑ y : S, (if y ∈ A then q s y * νmax else 0) := Finset.sum_le_sum fun y _ ↦ hterm y
    _ = (∑ y ∈ A, q s y) * νmax := by
        simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_mul]
    _ ≤ qmax * νmax := mul_le_mul_of_nonneg_right
        (hup s A hBs fun y hy ↦ (Finset.mem_filter.mp hy).2) hν

private lemma jumpGenerator_tail_test_high {S : Type*} [Fintype S] {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) {V : S → ℝ} {νmax t : ℝ} (hν : 0 ≤ νmax)
    (hstep : ∀ ⦃x y : S⦄, x ≠ y → 0 < q x y → |V y - V x| ≤ νmax)
    {s : S} (hhigh : t + 2 * νmax ≤ V s) :
    jumpGenerator q (fun u ↦ max (V u - (t + νmax)) 0) s = jumpGenerator q V s := by
  rw [jumpGenerator_apply, jumpGenerator_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hsy : s = y
  · subst hsy; simp
  · rcases lt_or_eq_of_le (hq hsy) with hpos | h0
    · have hdiff := (abs_le.mp (hstep hsy hpos)).1
      have hgs : max (V s - (t + νmax)) 0 = V s - (t + νmax) := max_eq_left (by linarith)
      have hgy : max (V y - (t + νmax)) 0 = V y - (t + νmax) := max_eq_left (by linarith)
      rw [hgy, hgs]; ring
    · rw [← h0, zero_mul, zero_mul]

private lemma tail_step_ineq {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ] {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q) {V : S → ℝ} {E : Set S}
    {B γ δ νmax qmax t : ℝ} (hγ : 0 < γ) (hδ : 0 ≤ δ) (hν : 0 ≤ νmax) (hqm : 0 ≤ qmax)
    (hBt : B ≤ t) (hstep : ∀ ⦃x y : S⦄, x ≠ y → 0 < q x y → |V y - V x| ≤ νmax)
    (hup : ∀ (s : S) (A : Finset S),
      B < V s → (∀ s' ∈ A, V s < V s') → ∑ s' ∈ A, q s s' ≤ qmax)
    (hdrift_in : ∀ s ∈ E, B ≤ V s → jumpGenerator q V s ≤ -γ)
    (hdrift_out : ∀ s ∉ E, B ≤ V s → jumpGenerator q V s ≤ δ) :
    μ.real {s : S | t + 2 * νmax ≤ V s} ≤
      (qmax * νmax / (qmax * νmax + γ)) * μ.real {s : S | t ≤ V s} +
        ((δ + γ) / (qmax * νmax + γ)) * μ.real Eᶜ := by
  classical
  let g : S → ℝ := fun u ↦ max (V u - (t + νmax)) 0
  have hzero : ∑ s : S, μ.real {s} * jumpGenerator q g s = 0 := isJumpInvariant_iff_sum.mp hμ g
  let sMid : Finset S := Finset.univ.filter (fun s : S ↦ ¬ V s ≤ t ∧ V s < t + 2 * νmax)
  let sHighIn : Finset S :=
    Finset.univ.filter (fun s : S ↦ ¬ V s ≤ t ∧ t + 2 * νmax ≤ V s ∧ s ∈ E)
  let sHighOut : Finset S :=
    Finset.univ.filter (fun s : S ↦ ¬ V s ≤ t ∧ t + 2 * νmax ≤ V s ∧ s ∉ E)
  let sHigh : Finset S := Finset.univ.filter (fun s : S ↦ ¬ V s ≤ t ∧ t + 2 * νmax ≤ V s)
  let sBase : Finset S := Finset.univ.filter (fun s : S ↦ t ≤ V s)
  have hsum_le : (0 : ℝ) ≤
      (qmax * νmax) * (∑ s ∈ sMid, μ.real {s}) - γ * (∑ s ∈ sHighIn, μ.real {s}) +
        δ * (∑ s ∈ sHighOut, μ.real {s}) := by
    have hpt : ∀ s : S, μ.real {s} * jumpGenerator q g s ≤
        (if s ∈ sMid then μ.real {s} * (qmax * νmax) else 0) +
          (if s ∈ sHighIn then μ.real {s} * (-γ) else 0) +
          (if s ∈ sHighOut then μ.real {s} * δ else 0) := fun s ↦ by
      by_cases hlow : V s ≤ t
      · have hgen := jumpGenerator_tail_test_low hq hν hstep hlow
        have hm1 : s ∉ sMid := by simp [sMid, hlow]
        have hm2 : s ∉ sHighIn := by simp [sHighIn, hlow]
        have hm3 : s ∉ sHighOut := by simp [sHighOut, hlow]
        change μ.real {s} * jumpGenerator q g s ≤ _
        rw [hgen, mul_zero]
        simp [hm1, hm2, hm3]
      · by_cases hmid : V s < t + 2 * νmax
        · have hts : t < V s := lt_of_not_ge hlow
          have hgen := jumpGenerator_tail_test_mid hq hν hBt hstep hup hts
          have hm1 : s ∈ sMid := by simp [sMid, hts, hmid]
          have hm2 : s ∉ sHighIn := by simp [sHighIn, hmid]
          have hm3 : s ∉ sHighOut := by simp [sHighOut, hmid]
          simp only [hm1, hm2, hm3, ↓reduceIte, add_zero]
          exact mul_le_mul_of_nonneg_left hgen measureReal_nonneg
        · have hge : t + 2 * νmax ≤ V s := le_of_not_gt hmid
          have hts : t < V s := lt_of_not_ge hlow
          have hVgeB : B ≤ V s := hBt.trans (le_trans (by linarith) hge)
          have hgen_eq := jumpGenerator_tail_test_high hq hν hstep hge
          have hm1 : s ∉ sMid := by simp [sMid, hmid]
          by_cases hsE : s ∈ E
          · have hgen : jumpGenerator q g s ≤ -γ := by
              change jumpGenerator q (fun u ↦ max (V u - (t + νmax)) 0) s ≤ -γ
              rw [hgen_eq]; exact hdrift_in s hsE hVgeB
            have hm2 : s ∈ sHighIn := by simp [sHighIn, hts, hge, hsE]
            have hm3 : s ∉ sHighOut := by simp [sHighOut, hsE]
            simp only [hm1, hm2, hm3, ↓reduceIte, zero_add, add_zero]
            exact mul_le_mul_of_nonneg_left hgen measureReal_nonneg
          · have hgen : jumpGenerator q g s ≤ δ := by
              change jumpGenerator q (fun u ↦ max (V u - (t + νmax)) 0) s ≤ δ
              rw [hgen_eq]; exact hdrift_out s hsE hVgeB
            have hm2 : s ∉ sHighIn := by simp [sHighIn, hsE]
            have hm3 : s ∈ sHighOut := by simp [sHighOut, hts, hge, hsE]
            simp only [hm1, hm2, hm3, ↓reduceIte, zero_add]
            exact mul_le_mul_of_nonneg_left hgen measureReal_nonneg
    have hS := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hpt s
    rw [hzero] at hS
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.sum_mul] at hS
    linarith
  have hsum_finset_eq : ∀ (p : S → Prop) [DecidablePred p],
      ∑ s ∈ Finset.univ.filter p, μ.real {s} = μ.real {s : S | p s} := fun p _ ↦ by
    have hset : {s : S | p s} = ⋃ s ∈ Finset.univ.filter p, ({s} : Set S) := by
      ext x; simp
    rw [hset, Measure.real_def,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum fun a _ ↦ measure_ne_top μ {a}]
    rfl
  have hsplit_high : (∑ s ∈ sHighIn, μ.real {s}) + ∑ s ∈ sHighOut, μ.real {s} =
      ∑ s ∈ sHigh, μ.real {s} := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2.2 h₁.2.2)]
    congr 1; ext s
    dsimp only [sHighIn, sHighOut, sHigh]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hmid_le : ∑ s ∈ sMid, μ.real {s} ≤
      (∑ s ∈ sBase, μ.real {s}) - ∑ s ∈ sHigh, μ.real {s} := by
    have hdisj : Disjoint sMid sHigh :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ not_le.mpr h₁.2 h₂.2
    have hsub : sMid ∪ sHigh ⊆ sBase := fun s hs ↦ by
      simp only [Finset.mem_union, sMid, sHigh, sBase, Finset.mem_filter, Finset.mem_univ,
        true_and] at hs ⊢
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (lt_of_not_ge h1).le
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : S ↦ μ.real {s}) hsub
      fun _ _ _ ↦ measureReal_nonneg
    rw [Finset.sum_union hdisj] at hle
    linarith
  have hout_le : ∑ s ∈ sHighOut, μ.real {s} ≤ μ.real Eᶜ := by
    have hEc : Eᶜ = {s : S | s ∉ E} := rfl
    rw [hEc, ← hsum_finset_eq (fun s ↦ s ∉ E)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : S ↦ μ.real {s})
      (fun s hs ↦ by
        simp only [sHighOut, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2.2)
      fun _ _ _ ↦ measureReal_nonneg
  have hden : 0 < qmax * νmax + γ := by positivity
  have hgamma_eq : γ * ∑ s ∈ sHighIn, μ.real {s} =
      γ * ∑ s ∈ sHigh, μ.real {s} - γ * ∑ s ∈ sHighOut, μ.real {s} := by
    rw [← hsplit_high]; ring
  have hcomb : (qmax * νmax + γ) * ∑ s ∈ sHigh, μ.real {s} ≤
      (qmax * νmax) * ∑ s ∈ sBase, μ.real {s} + (δ + γ) * μ.real Eᶜ := by
    have h1 := mul_le_mul_of_nonneg_left hmid_le (mul_nonneg hqm hν)
    have h2 := mul_le_mul_of_nonneg_left hout_le (add_nonneg hδ hγ.le)
    linarith
  rcases hν.eq_or_lt with rfl | hν_pos
  · simp only [mul_zero, zero_mul, add_zero, zero_add, zero_div]
    have hsub_Ec : {s : S | t ≤ V s} ⊆ Eᶜ := fun s hs hsE ↦ by
      have hVgeB : B ≤ V s := hBt.trans hs
      have h0 : jumpGenerator q V s = 0 := by
        rw [jumpGenerator_apply]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hsy : s = y
        · subst hsy; simp
        · rcases lt_or_eq_of_le (hq hsy) with hpos | h0
          · have habs := hstep hsy hpos
            rw [abs_nonpos_iff, sub_eq_zero] at habs
            rw [habs, sub_self, mul_zero]
          · rw [← h0, zero_mul]
      have hle := hdrift_in s hsE hVgeB
      linarith
    have hle1 : μ.real {s : S | t ≤ V s} ≤ μ.real Eᶜ := measureReal_mono hsub_Ec
    have hge1 : 1 ≤ (δ + γ) / γ := by
      rw [le_div_iff₀ hγ]; linarith
    nlinarith [measureReal_nonneg (μ := μ) (s := Eᶜ)]
  · have hhigh_eq : ∑ s ∈ sHigh, μ.real {s} = μ.real {s : S | t + 2 * νmax ≤ V s} := by
      rw [hsum_finset_eq (fun s ↦ ¬ V s ≤ t ∧ t + 2 * νmax ≤ V s)]
      congr 1; ext s
      simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro hge; linarith
    rw [hhigh_eq, hsum_finset_eq (fun s ↦ t ≤ V s)] at hcomb
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden,
      mul_comm _ (qmax * νmax + γ)]
    exact hcomb

private lemma geom_iter {p : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hstep : ∀ k : ℕ, p (k + 1) ≤ a * p k + b) (k : ℕ) :
    p k ≤ a ^ k * p 0 + b / (1 - a) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg hb (sub_pos.mpr ha1).le)
  | succ k ih =>
    have h1 : p (k + 1) ≤ a * (a ^ k * p 0 + b / (1 - a)) + b :=
      (hstep k).trans (add_le_add (mul_le_mul_of_nonneg_left ih ha) le_rfl)
    have h2 : a * (a ^ k * p 0 + b / (1 - a)) + b = a ^ (k + 1) * p 0 + b / (1 - a) := by
      have hne : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
      field_simp [hne]; ring
    exact h1.trans_eq h2

/-- **Lyapunov drift tail bound** (Bertsimas–Gamarnik–Tsitsiklis 2001; Wang–Maguluri–Srikant
2021) for a finite-state CTMC stationary measure `μ`: requires no nonnegativity assumption on `V`
or positivity assumption on `B`, and restricts the upward jump-rate bound to `{s | B < V s}`. -/
theorem IsJumpInvariant.measureReal_ge_add_two_mul_le_of_drift {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ]
    {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q)
    {V : S → ℝ} {E : Set S} {B γ δ νmax qmax : ℝ}
    (hγ : 0 < γ) (hδ : 0 ≤ δ) (hν : 0 ≤ νmax) (hqm : 0 ≤ qmax)
    (hstep : ∀ ⦃x y : S⦄, x ≠ y → 0 < q x y → |V y - V x| ≤ νmax)
    (hup : ∀ (s : S) (A : Finset S),
      B < V s → (∀ s' ∈ A, V s < V s') → ∑ s' ∈ A, q s s' ≤ qmax)
    (hdrift_in : ∀ s ∈ E, B ≤ V s → jumpGenerator q V s ≤ -γ)
    (hdrift_out : ∀ s ∉ E, B ≤ V s → jumpGenerator q V s ≤ δ) (k : ℕ) :
    μ.real {s : S | B + 2 * νmax * k ≤ V s} ≤
      (qmax * νmax / (qmax * νmax + γ)) ^ k * μ.real Set.univ + (δ / γ + 1) * μ.real Eᶜ := by
  let a : ℝ := qmax * νmax / (qmax * νmax + γ)
  let b : ℝ := (δ + γ) / (qmax * νmax + γ) * μ.real Eᶜ
  have hden : 0 < qmax * νmax + γ := by positivity
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg hqm hν) hden.le
  have ha1 : a < 1 := (div_lt_one hden).mpr (by linarith)
  have hb0 : 0 ≤ b := mul_nonneg (div_nonneg (add_nonneg hδ hγ.le) hden.le) measureReal_nonneg
  let p : ℕ → ℝ := fun j ↦ μ.real {s : S | B + 2 * νmax * j ≤ V s}
  have hrec : ∀ j : ℕ, p (j + 1) ≤ a * p j + b := fun j ↦ by
    have heq : {s : S | B + 2 * νmax * (j + 1 : ℕ) ≤ V s} =
        {s : S | (B + 2 * νmax * j) + 2 * νmax ≤ V s} := by
      ext s
      simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
      constructor <;> intro h <;> linarith
    change μ.real {s : S | B + 2 * νmax * (j + 1 : ℕ) ≤ V s} ≤ a * p j + b
    rw [heq]
    exact tail_step_ineq hq hμ hγ hδ hν hqm (by nlinarith) hstep hup hdrift_in hdrift_out
  have hgeom := geom_iter ha0 ha1 hb0 hrec k
  have hp0 : p 0 ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have h1a : 1 - a = γ / (qmax * νmax + γ) := by
    dsimp only [a]; field_simp [hden.ne']; ring
  have hbdiv : b / (1 - a) = (δ / γ + 1) * μ.real Eᶜ := by
    dsimp only [b]; rw [h1a]; field_simp [hden.ne', hγ.ne']
  calc μ.real {s : S | B + 2 * νmax * k ≤ V s}
      = p k := rfl
    _ ≤ a ^ k * p 0 + b / (1 - a) := hgeom
    _ ≤ a ^ k * μ.real Set.univ + (δ / γ + 1) * μ.real Eᶜ := by
        rw [hbdiv]
        exact add_le_add (mul_le_mul_of_nonneg_left hp0 (pow_nonneg ha0 k)) le_rfl

/-- Probability-measure specialization of `IsJumpInvariant.measureReal_ge_add_two_mul_le_of_drift`
(Wang–Maguluri–Srikant 2021, Lemma 1 / Appendix Lemma `TailBound`). -/
theorem lyapunovDriftTailBound {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure S} [IsProbabilityMeasure μ]
    {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q)
    {V : S → ℝ} {E : Set S} {B γ δ νmax qmax : ℝ}
    (hγ : 0 < γ) (hδ : 0 ≤ δ) (hν : 0 ≤ νmax) (hqm : 0 ≤ qmax)
    (hstep : ∀ ⦃x y : S⦄, x ≠ y → 0 < q x y → |V y - V x| ≤ νmax)
    (hup : ∀ (s : S) (A : Finset S),
      B < V s → (∀ s' ∈ A, V s < V s') → ∑ s' ∈ A, q s s' ≤ qmax)
    (hdrift_in : ∀ s ∈ E, B ≤ V s → jumpGenerator q V s ≤ -γ)
    (hdrift_out : ∀ s ∉ E, B ≤ V s → jumpGenerator q V s ≤ δ) (k : ℕ) :
    μ.real {s : S | B + 2 * νmax * k ≤ V s} ≤
      (qmax * νmax / (qmax * νmax + γ)) ^ k + (δ / γ + 1) * μ.real Eᶜ := by
  have huniv : μ.real Set.univ = 1 := by simp [Measure.real_def]
  simpa [huniv] using
    hμ.measureReal_ge_add_two_mul_le_of_drift hq hγ hδ hν hqm hstep hup hdrift_in hdrift_out k

/-- Full-space specialization of `lyapunovDriftTailBound` (`E = Set.univ`, zero exception term). -/
theorem lyapunovDriftTailBound_univ {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure S} [IsProbabilityMeasure μ]
    {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q)
    {V : S → ℝ} {B γ νmax qmax : ℝ}
    (hγ : 0 < γ) (hν : 0 ≤ νmax) (hqm : 0 ≤ qmax)
    (hstep : ∀ ⦃x y : S⦄, x ≠ y → 0 < q x y → |V y - V x| ≤ νmax)
    (hup : ∀ (s : S) (A : Finset S),
      B < V s → (∀ s' ∈ A, V s < V s') → ∑ s' ∈ A, q s s' ≤ qmax)
    (hdrift : ∀ s : S, B ≤ V s → jumpGenerator q V s ≤ -γ) (k : ℕ) :
    μ.real {s : S | B + 2 * νmax * k ≤ V s} ≤ (qmax * νmax / (qmax * νmax + γ)) ^ k := by
  simpa using lyapunovDriftTailBound hq hμ hγ le_rfl hν hqm hstep hup
    (fun s _ hs ↦ hdrift s hs) (fun s hs _ ↦ False.elim (hs (Set.mem_univ s))) k

/-- Real-threshold specialization using `k = Nat.floor r` (`0 ≤ r`). -/
theorem lyapunovDriftTailBound_real {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure S} [IsProbabilityMeasure μ]
    {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q)
    {V : S → ℝ} {E : Set S} {B γ δ νmax qmax : ℝ}
    (hγ : 0 < γ) (hδ : 0 ≤ δ) (hν : 0 ≤ νmax) (hqm : 0 ≤ qmax)
    (hstep : ∀ ⦃x y : S⦄, x ≠ y → 0 < q x y → |V y - V x| ≤ νmax)
    (hup : ∀ (s : S) (A : Finset S),
      B < V s → (∀ s' ∈ A, V s < V s') → ∑ s' ∈ A, q s s' ≤ qmax)
    (hdrift_in : ∀ s ∈ E, B ≤ V s → jumpGenerator q V s ≤ -γ)
    (hdrift_out : ∀ s ∉ E, B ≤ V s → jumpGenerator q V s ≤ δ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {s : S | B + 2 * νmax * r ≤ V s} ≤
      (qmax * νmax / (qmax * νmax + γ)) ^ (Nat.floor r) + (δ / γ + 1) * μ.real Eᶜ := by
  have hk : ((Nat.floor r : ℕ) : ℝ) ≤ r := Nat.floor_le hr
  have hsub : {s : S | B + 2 * νmax * r ≤ V s} ⊆
      {s : S | B + 2 * νmax * (Nat.floor r : ℕ) ≤ V s} := fun s hs ↦ by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    have hmul : 2 * νmax * (Nat.floor r : ℕ) ≤ 2 * νmax * r :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    linarith
  exact (measureReal_mono hsub).trans
    (lyapunovDriftTailBound hq hμ hγ hδ hν hqm hstep hup hdrift_in hdrift_out (Nat.floor r))

end LyapunovDriftTailBound

/-! ### 3. Concrete finite-state birth–death and drift-failure witnesses -/

section Witnesses

/-- Four-state birth–death jump kernel on `Fin 4` with birth rate `1` and death rate `4`,
whose unique stationary distribution is `(64/85, 16/85, 4/85, 1/85)`. -/
@[expose] def birthDeathFinFourKernel (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 1 => 1
  | 1, 0 => 4
  | 1, 2 => 1
  | 2, 1 => 4
  | 2, 3 => 1
  | 3, 2 => 4
  | _, _ => 0

@[simp, grind =] theorem birthDeathFinFourKernel_apply (i j : Fin 4) :
    birthDeathFinFourKernel i j = match i, j with
      | 0, 1 => 1 | 1, 0 => 4 | 1, 2 => 1 | 2, 1 => 4 | 2, 3 => 1 | 3, 2 => 4 | _, _ => 0 := rfl

private lemma hasNonnegOffDiag_birthDeathFinFour :
    HasNonnegOffDiag birthDeathFinFourKernel := by
  intro x y _; fin_cases x <;> fin_cases y <;> norm_num [birthDeathFinFourKernel]

private lemma isIrreducible_birthDeathFinFour :
    (jumpRateMatrix birthDeathFinFourKernel).IsIrreducibleGenerator := by
  rw [isIrreducibleGenerator_jumpRateMatrix_iff]
  refine ⟨hasNonnegOffDiag_birthDeathFinFour, fun u v ↦ ?_⟩
  have h01 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < birthDeathFinFourKernel a b) 0 1 :=
    Relation.ReflTransGen.single ⟨by decide, by norm_num⟩
  have h12 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < birthDeathFinFourKernel a b) 1 2 :=
    Relation.ReflTransGen.single ⟨by decide, by norm_num⟩
  have h23 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < birthDeathFinFourKernel a b) 2 3 :=
    Relation.ReflTransGen.single ⟨by decide, by norm_num⟩
  have h10 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < birthDeathFinFourKernel a b) 1 0 :=
    Relation.ReflTransGen.single ⟨by decide, by norm_num⟩
  have h21 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < birthDeathFinFourKernel a b) 2 1 :=
    Relation.ReflTransGen.single ⟨by decide, by norm_num⟩
  have h32 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < birthDeathFinFourKernel a b) 3 2 :=
    Relation.ReflTransGen.single ⟨by decide, by norm_num⟩
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact h10
  · exact Relation.ReflTransGen.refl
  · exact h12
  · exact h12.trans h23
  · exact h21.trans h10
  · exact h21
  · exact Relation.ReflTransGen.refl
  · exact h23
  · exact (h32.trans h21).trans h10
  · exact h32.trans h21
  · exact h32
  · exact Relation.ReflTransGen.refl

/-- Positive witness on `Fin 4` (`Nontrivial`): `birthDeathFinFourKernel` has a unique invariant
probability measure `(64/85, 16/85, 4/85, 1/85)` and satisfies the Lyapunov drift tail bound on
the nonempty tail set `{s : Fin 4 | 2 ≤ (s : ℝ) - 1} = {3}` (mass `1/85 ≤ 1/4`) using the
signed (`V 0 = -1 < 0`, `B = 0`) Lyapunov function `V s = (s : ℝ) - 1`. -/
theorem witness_birthDeathFinFour :
    Nontrivial (Fin 4) ∧
    (∃! μ : Measure (Fin 4),
      IsProbabilityMeasure μ ∧ IsJumpInvariant μ birthDeathFinFourKernel) ∧
    ∀ μ : Measure (Fin 4),
      IsProbabilityMeasure μ → IsJumpInvariant μ birthDeathFinFourKernel →
      μ.real {0} = 64 / 85 ∧ μ.real {1} = 16 / 85 ∧
        μ.real {2} = 4 / 85 ∧ μ.real {3} = 1 / 85 ∧
      μ.real {s : Fin 4 | (0 : ℝ) + 2 * 1 * 1 ≤ (s : ℝ) - 1} = 1 / 85 ∧
      μ.real {s : Fin 4 | (0 : ℝ) + 2 * 1 * 1 ≤ (s : ℝ) - 1} ≤
        (1 * 1 / (1 * 1 + 3 : ℝ)) ^ 1 := by
  refine ⟨inferInstance,
    existsUnique_isJumpInvariant_of_irreducible birthDeathFinFourKernel
      isIrreducible_birthDeathFinFour, fun μ hprob hinv ↦ ?_⟩
  let pi : Fin 4 → ℝ := ![64 / 85, 16 / 85, 4 / 85, 1 / 85]
  have hpi_prob : IsProbDist pi := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [pi], by norm_num [Fin.sum_univ_four, pi]⟩
  let μ₀ : Measure (Fin 4) := hpi_prob.toPMF.toMeasure
  have hμ₀_real : ∀ i : Fin 4, μ₀.real {i} = pi i := fun i ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      hpi_prob.toReal_toPMF_apply]
  have hμ₀_inv : IsJumpInvariant μ₀ birthDeathFinFourKernel := by
    rw [isJumpInvariant_iff_sum]
    intro g
    simp_rw [hμ₀_real, jumpGenerator_apply, Fin.sum_univ_four]
    norm_num [pi, birthDeathFinFourKernel]; ring
  have heq : μ = μ₀ := hinv.eq_of_irreducible isIrreducible_birthDeathFinFour hμ₀_inv
  rw [heq]
  have htail := lyapunovDriftTailBound_univ hasNonnegOffDiag_birthDeathFinFour hμ₀_inv
    (V := fun s : Fin 4 ↦ (s : ℝ) - 1) (B := 0) (γ := 3) (νmax := 1) (qmax := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x y hxy hpos ↦ by
      fin_cases x <;> fin_cases y
      · exact False.elim (hxy rfl)
      · norm_num
      · norm_num [birthDeathFinFourKernel] at hpos
      · norm_num [birthDeathFinFourKernel] at hpos
      · norm_num
      · exact False.elim (hxy rfl)
      · norm_num
      · norm_num [birthDeathFinFourKernel] at hpos
      · norm_num [birthDeathFinFourKernel] at hpos
      · norm_num
      · exact False.elim (hxy rfl)
      · norm_num
      · norm_num [birthDeathFinFourKernel] at hpos
      · norm_num [birthDeathFinFourKernel] at hpos
      · norm_num
      · exact False.elim (hxy rfl))
    (fun s A _ hA ↦ by
      fin_cases s
      · refine (Finset.sum_le_univ_sum_of_nonneg fun y ↦ by
          fin_cases y <;> norm_num [birthDeathFinFourKernel]).trans ?_
        norm_num [Fin.sum_univ_four, birthDeathFinFourKernel]
      · have hle : ∑ s' ∈ A, birthDeathFinFourKernel 1 s' ≤
            ∑ s' ∈ A, (if s' = 2 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hlt := hA y hy
          fin_cases y
          · norm_num at hlt
          · exact False.elim (lt_irrefl _ hlt)
          · norm_num [birthDeathFinFourKernel]
          · norm_num [birthDeathFinFourKernel]
        refine hle.trans ((Finset.sum_le_univ_sum_of_nonneg fun y ↦ by
          split_ifs <;> norm_num).trans ?_)
        norm_num [Fin.sum_univ_four]
      · have hle : ∑ s' ∈ A, birthDeathFinFourKernel 2 s' ≤
            ∑ s' ∈ A, (if s' = 3 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hlt := hA y hy
          fin_cases y
          · norm_num at hlt
          · norm_num at hlt
          · exact False.elim (lt_irrefl _ hlt)
          · norm_num [birthDeathFinFourKernel]
        refine hle.trans ((Finset.sum_le_univ_sum_of_nonneg fun y ↦ by
          split_ifs <;> norm_num).trans ?_)
        norm_num [Fin.sum_univ_four]
      · have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
          have := hA y hy; fin_cases y <;> norm_num at this
        simp [hA0])
    (fun s hs ↦ by
      fin_cases s
      · exfalso; norm_num at hs
      · norm_num [jumpGenerator_apply, Fin.sum_univ_four, birthDeathFinFourKernel]
      · norm_num [jumpGenerator_apply, Fin.sum_univ_four, birthDeathFinFourKernel]
      · norm_num [jumpGenerator_apply, Fin.sum_univ_four, birthDeathFinFourKernel]) 1
  have hset_eq : {s : Fin 4 | (0 : ℝ) + 2 * 1 * 1 ≤ (s : ℝ) - 1} = {3} := by
    ext s; fin_cases s <;> norm_num
  have hmass : μ₀.real {s : Fin 4 | (0 : ℝ) + 2 * 1 * 1 ≤ (s : ℝ) - 1} = 1 / 85 := by
    rw [hset_eq, hμ₀_real 3]
    norm_num [pi]
  exact ⟨by simpa [pi] using hμ₀_real 0, by simpa [pi] using hμ₀_real 1,
    by simpa [pi] using hμ₀_real 2, by simpa [pi] using hμ₀_real 3,
    hmass, by simpa using htail⟩

private def birthDeathFinThreeKernel (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 1 => 1
  | 1, 0 => 4
  | 1, 2 => 1
  | 2, 1 => 4
  | _, _ => 0

private lemma hasNonnegOffDiag_birthDeathFinThree :
    HasNonnegOffDiag birthDeathFinThreeKernel := by
  intro x y _; fin_cases x <;> fin_cases y <;> norm_num [birthDeathFinThreeKernel]

/-- Sharpness witness: on `Fin 3` with birth rate `4` and death rate `1`, the stationary mass at
`{s : Fin 3 | 2 ≤ (s : ℝ)} = {2}` is `16/21 > 1/4`, showing the drift condition
`jumpGenerator q V ≤ -γ` cannot be dropped. -/
theorem witness_drift_failure_fin_three :
    ∃ (μ : Measure (Fin 3)) (q : Fin 3 → Fin 3 → ℝ),
      IsProbabilityMeasure μ ∧ HasNonnegOffDiag q ∧ IsJumpInvariant μ q ∧
      (1 * 1 / (1 * 1 + 3 : ℝ)) ^ 1 < μ.real {s : Fin 3 | (0 : ℝ) + 2 * 1 * 1 ≤ (s : ℝ)} := by
  let q : Fin 3 → Fin 3 → ℝ := fun i j ↦ birthDeathFinThreeKernel (2 - i) (2 - j)
  let pi : Fin 3 → ℝ := ![1 / 21, 4 / 21, 16 / 21]
  have hpi_prob : IsProbDist pi := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [pi], by norm_num [Fin.sum_univ_three, pi]⟩
  let μ : Measure (Fin 3) := hpi_prob.toPMF.toMeasure
  have hμ_real : ∀ i : Fin 3, μ.real {i} = pi i := fun i ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      hpi_prob.toReal_toPMF_apply]
  refine ⟨μ, q, inferInstance,
    fun x y hxy ↦ hasNonnegOffDiag_birthDeathFinThree (by
      intro h; apply hxy; fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff]),
    fun g ↦ ?_, ?_⟩
  · rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, hμ_real, jumpGenerator_apply, Fin.sum_univ_three]
    norm_num [pi, q, birthDeathFinThreeKernel]; ring
  · have hset : {s : Fin 3 | (0 : ℝ) + 2 * 1 * 1 ≤ (s : ℝ)} = {2} := by
      ext s; fin_cases s <;> norm_num
    rw [hset, hμ_real 2]
    norm_num [pi]

end Witnesses

end ProbabilityTheory

end
