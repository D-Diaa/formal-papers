module

public import PaperLib.Analysis.PDE.CubeHarmonic
public import PaperLib.Probability.RandomWalk.BoxExitCoupling

import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

/-!
# Boundary-Layer Estimates and Multilinear Tent Interpolation for Box Exits

This module establishes the stopping-time Dynkin formulas, nested-box strong Markov decomposition,
discrete martingale boundary-layer exit bound, multilinear tent interpolation, and continuous
exterior-Newtonian-barrier Dirichlet boundary-layer estimate used to prove the uniform box Harnack
inequality for symmetric box-step random walks on `ℤ^d` (`d ≥ 3`).

## Main declarations

- `ProbabilityTheory.integral_stoppedPos_step`, `ProbabilityTheory.tendsto_integral_stoppedPos`,
  `ProbabilityTheory.integral_exit_strong_markov_box`: stopped Dynkin identity, dominated
  convergence at `boxExitTime`, and countable strong Markov decomposition on nested `ℓ_∞` boxes.
- `ProbabilityTheory.abs_exit_expectation_sub_le_boundary`: discrete boundary-layer exit estimate
  from `Λ_{R_n} \ Λ_{R_n - s}` via linear and quadratic martingales on a corner-safe box.
- `ProbabilityTheory.toEuclid`, `ProbabilityTheory.tentInterp`,
  `ProbabilityTheory.continuous_tentInterp`, `ProbabilityTheory.tentInterp_bounds`: Euclidean
  lattice embedding and continuous multilinear tent interpolation on cubes.
- `ProbabilityTheory.abs_cubeDirichletSolution_sub_le_boundary`: continuous Dirichlet
  boundary-layer estimate on `openCube d R_n` via an exterior Newtonian kernel barrier.
-/

public section
noncomputable section

open MeasureTheory Filter Set Combinatorics.Grid Metric Topology Function TauCeti.Probability
open InnerProductSpace
open scoped ENNReal NNReal Finset

namespace ProbabilityTheory

/-! ### Stopping-Time Dynkin Formula and Countable Strong Markov Decomposition -/

section StoppingDynkin

private lemma ae_step_intLInfNorm_eq {d m : ℕ} {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ]
    (hμ : IsSymmetricBoxStep d m μ) (u : Fin d → ℤ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)),
      ∀ k : ℕ, intLInfNorm (ω (k + 1) - ω k) = m := by
  let κ := Measure.additiveWalk μ; rw [ae_all_iff]; intro k; rw [ae_iff]
  have hmp : Measurable fun ω : ℕ → (Fin d → ℤ) ↦ (ω k, ω (k + 1)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  let S : Set ((Fin d → ℤ) × (Fin d → ℤ)) := {p | intLInfNorm (p.2 - p.1) ≠ m}
  change markovChainLaw (Measure.dirac u) κ ((fun ω ↦ (ω k, ω (k + 1))) ⁻¹' S) = 0
  rw [← Measure.map_apply hmp MeasurableSet.of_discrete,
    markovChainLaw_map_pair_succ (Measure.dirac u) κ k,
    Measure.compProd_apply MeasurableSet.of_discrete]
  refine (lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left MeasurableSet.of_discrete)).mpr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change (Measure.additiveWalk μ x) (Prod.mk x ⁻¹' S) = 0
  rw [Measure.additiveWalk_apply' μ x MeasurableSet.of_discrete, show (fun z ↦ x + z) ⁻¹'
      (Prod.mk x ⁻¹' S) = {z | intLInfNorm z ≠ m} by ext z; simp [S]]
  exact hμ.measure_intLInfNorm_ne

private lemma measurable_eval_boxExitTime_toNat {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {B : Set V} (hB : MeasurableSet B) :
    Measurable fun ω : ℕ → V ↦ ω (boxExitTime B ω).toNat := by
  have ht : Measurable fun ω : ℕ → V ↦ (boxExitTime B ω).toNat :=
    (measurable_of_countable ENat.toNat).comp (measurable_boxExitTime hB)
  intro s _; rw [show (fun ω : ℕ → V ↦ ω (boxExitTime B ω).toNat) ⁻¹' s =
      ⋃ k : ℕ, ((fun ω : ℕ → V ↦ (boxExitTime B ω).toNat) ⁻¹' {k} ∩
        ((fun ω : ℕ → V ↦ ω k) ⁻¹' s)) by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦
    ((measurableSet_singleton k).preimage ht).inter
      (MeasurableSet.of_discrete.preimage (measurable_pi_apply k))

/-- Measurability of the strict survival event `{ω | k < boxExitTime B ω}`. -/
theorem measurableSet_lt_boxExitTime {V : Type*} [MeasurableSpace V]
    {B : Set V} (hB : MeasurableSet B) (k : ℕ) :
    MeasurableSet {ω : ℕ → V | (k : ℕ∞) < boxExitTime B ω} := by
  rw [show {ω : ℕ → V | (k : ℕ∞) < boxExitTime B ω} =
      {ω : ℕ → V | ((k + 1 : ℕ) : ℕ∞) ≤ boxExitTime B ω} by
    ext ω; simp only [Set.mem_ofPred_eq, lt_boxExitTime_iff, le_boxExitTime_iff]
    exact ⟨fun h j hj ↦ h j (Nat.lt_succ_iff.mp hj), fun h j hj ↦ h j (Nat.lt_succ_of_le hj)⟩]
  exact measurableSet_le_boxExitTime hB (k + 1)

private lemma boxExitTime_le_of_subset {V : Type*} {U B : Set V} (hUB : U ⊆ B) (ω : ℕ → V) :
    boxExitTime U ω ≤ boxExitTime B ω := by
  cases h : boxExitTime B ω with
  | top => exact le_top
  | coe t =>
    obtain ⟨k, hkt, hkout⟩ := (boxExitTime_le_iff B ω t).mp h.le
    exact (boxExitTime_le_iff U ω t).mpr ⟨k, hkt, fun hmem ↦ hkout (hUB hmem)⟩

/-- When `boxExitTime B ω < ⊤`, the trajectory at `(boxExitTime B ω).toNat` lies outside `B`. -/
theorem notMem_at_boxExitTime {V : Type*} {B : Set V} {ω : ℕ → V}
    (hlt : boxExitTime B ω < ⊤) : ω (boxExitTime B ω).toNat ∉ B := by
  set t : ℕ := (boxExitTime B ω).toNat
  have ht_coe : boxExitTime B ω = (t : ℕ∞) := (ENat.natCast_toNat hlt.ne).symm
  obtain ⟨k, hkt, hkout⟩ := (boxExitTime_le_iff B ω t).mp ht_coe.le
  have hkeq : k = t := by
    by_contra hne; exact hkout ((le_boxExitTime_iff B ω t).mp ht_coe.symm.le k (by omega))
  exact hkeq ▸ hkout

/-- Almost-sure `ℓ_∞` overshoot bound `R_bd + m` for stopped and exit positions upon leaving any
subset `U ⊆ {x | intLInfNorm x ≤ R_bd}` under a symmetric box-step walk of radius `m`. -/
theorem ae_stoppedPos_and_exit_norm_le {d m R_bd : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {U : Set (Fin d → ℤ)}
    (hU : U ⊆ {x : Fin d → ℤ | intLInfNorm x ≤ R_bd}) {u : Fin d → ℤ} (hu : intLInfNorm u ≤ R_bd) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)),
      (∀ j : ℕ, intLInfNorm (stoppedPos U j ω) ≤ R_bd + m) ∧
        intLInfNorm (ω (boxExitTime U ω).toNat) ≤ R_bd + m := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (Measure.additiveWalk μ) u,
    ae_step_intLInfNorm_eq hμ u] with ω h0 hstep
  have hnorm (t : ℕ) (ht : (t : ℕ∞) ≤ boxExitTime U ω) : intLInfNorm (ω t) ≤ R_bd + m := by
    cases t with
    | zero => rw [h0]; exact hu.trans (Nat.le_add_right R_bd m)
    | succ r =>
      have hr : ω r ∈ U := (le_boxExitTime_iff U ω (r + 1)).mp ht r (Nat.lt_succ_self r)
      rw [show ω (r + 1) = ω r + (ω (r + 1) - ω r) by abel]
      exact (intLInfNorm_add_le _ _).trans (Nat.add_le_add (hU hr) (hstep r).le)
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [stoppedPos_def]
    have hne : min (boxExitTime U ω) (j : ℕ∞) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top j))
    exact hnorm _ ((ENat.natCast_toNat hne).symm ▸ min_le_left _ _)
  · cases hτ : boxExitTime U ω with
    | top => simp only [ENat.toNat_top, h0]; exact hu.trans (Nat.le_add_right R_bd m)
    | coe t => simp only [ENat.toNat_natCast]; exact hnorm t hτ.symm.le

/-- Integrability of `ψ (stoppedPos U j ω)` when `ψ` is bounded on `Λ_{R_bd + m}`. -/
theorem integrable_comp_stoppedPos {d m R_bd : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {U : Set (Fin d → ℤ)}
    (hU : U ⊆ {x : Fin d → ℤ | intLInfNorm x ≤ R_bd}) {u : Fin d → ℤ} (hu : intLInfNorm u ≤ R_bd)
    {ψ : (Fin d → ℤ) → ℝ} {K : ℝ} (hψ : ∀ x, intLInfNorm x ≤ R_bd + m → |ψ x| ≤ K) (j : ℕ) :
    Integrable (fun ω ↦ ψ (stoppedPos U j ω))
      (markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) :=
  Integrable.of_bound
    ((Measurable.of_discrete (f := ψ)).comp
      (measurable_stoppedPos MeasurableSet.of_discrete j)).aestronglyMeasurable K
    ((ae_stoppedPos_and_exit_norm_le hμ hU hu).mono fun _ hω ↦ by
      rw [Real.norm_eq_abs]; exact hψ _ (hω.1 j))

/-- Integrability of `ψ (ω (boxExitTime U ω).toNat)` when `ψ` is bounded on `Λ_{R_bd + m}`. -/
theorem integrable_comp_exit {d m R_bd : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {U : Set (Fin d → ℤ)}
    (hU : U ⊆ {x : Fin d → ℤ | intLInfNorm x ≤ R_bd}) {u : Fin d → ℤ} (hu : intLInfNorm u ≤ R_bd)
    {ψ : (Fin d → ℤ) → ℝ} {K : ℝ} (hψ : ∀ x, intLInfNorm x ≤ R_bd + m → |ψ x| ≤ K) :
    Integrable (fun ω ↦ ψ (ω (boxExitTime U ω).toNat))
      (markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) :=
  Integrable.of_bound
    ((Measurable.of_discrete (f := ψ)).comp
      (measurable_eval_boxExitTime_toNat MeasurableSet.of_discrete)).aestronglyMeasurable K
    ((ae_stoppedPos_and_exit_norm_le hμ hU hu).mono fun _ hω ↦ by
      rw [Real.norm_eq_abs]; exact hψ _ hω.2)

/-- One-step Dynkin formula for stopped trajectories of a symmetric box-step random walk. -/
theorem integral_stoppedPos_step {d m R_bd : ℕ} {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {U : Set (Fin d → ℤ)}
    (hU : U ⊆ {x : Fin d → ℤ | intLInfNorm x ≤ R_bd}) {u : Fin d → ℤ} (hu : intLInfNorm u ≤ R_bd)
    {ψ : (Fin d → ℤ) → ℝ} {K : ℝ} (hψ : ∀ x, intLInfNorm x ≤ R_bd + m → |ψ x| ≤ K) (k : ℕ) :
    ∫ ω, ψ (stoppedPos U (k + 1) ω)
        ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) -
      ∫ ω, ψ (stoppedPos U k ω)
        ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) =
      ∫ ω, ({ω' : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime U ω'}).indicator
        (fun ω' ↦ ∫ y, (ψ (ω' k + y) - ψ (ω' k)) ∂μ) ω
        ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) := by
  classical
  let κ := Measure.additiveWalk μ
  let P := markovChainLaw (Measure.dirac u) κ
  have hint_st (j : ℕ) : Integrable (fun ω ↦ ψ (stoppedPos U j ω)) P :=
    integrable_comp_stoppedPos hμ hU hu hψ j
  change ∫ ω, ψ (stoppedPos U (k + 1) ω) ∂P - ∫ ω, ψ (stoppedPos U k ω) ∂P = _
  rw [← integral_sub (hint_st (k + 1)) (hint_st k)]
  let stay : (Fin (k + 1) → Fin d → ℤ) → Prop := fun w ↦ ∀ j : Fin (k + 1), w j ∈ U
  let g : (Fin (k + 1) → Fin d → ℤ) × (Fin d → ℤ) → ℝ :=
    fun p ↦ if stay p.1 then ψ p.2 - ψ (p.1 (Fin.last k)) else 0
  let πk : (ℕ → Fin d → ℤ) → (Fin (k + 1) → Fin d → ℤ) := fun ω j ↦ ω j.1
  have hπk : Measurable πk := by fun_prop
  have hpm : Measurable fun ω : ℕ → (Fin d → ℤ) ↦ (πk ω, ω (k + 1)) :=
    hπk.prodMk (measurable_pi_apply (k + 1))
  have hstay_iff (ω : ℕ → (Fin d → ℤ)) : stay (πk ω) ↔ (k : ℕ∞) < boxExitTime U ω := by
    rw [lt_boxExitTime_iff]
    exact ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h j ↦ h j.1 (Nat.lt_succ_iff.mp j.2)⟩
  have hdiff_eq (ω : ℕ → (Fin d → ℤ)) :
      ψ (stoppedPos U (k + 1) ω) - ψ (stoppedPos U k ω) = g (πk ω, ω (k + 1)) := by
    dsimp only [g]
    by_cases h : (k : ℕ∞) < boxExitTime U ω
    · have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ boxExitTime U ω :=
        (le_boxExitTime_iff U ω (k + 1)).mpr fun j hj ↦
          (lt_boxExitTime_iff U ω k).mp h j (Nat.lt_succ_iff.mp hj)
      rw [ite_eq_left ((hstay_iff ω).mpr h), stoppedPos_eq_of_le_boxExitTime U hsucc,
        stoppedPos_eq_of_lt U h]; simp [πk]
    · have hle : boxExitTime U ω ≤ (k : ℕ∞) := le_of_not_gt h
      rw [ite_eq_right (mt (hstay_iff ω).mp h),
        stoppedPos_eq_of_le U (hle.trans (by exact_mod_cast Nat.le_succ k)),
        stoppedPos_eq_of_le U hle, sub_self]
  let ηk : Kernel (Fin (k + 1) → Fin d → ℤ) (Fin d → ℤ) :=
    κ.comap (fun w : Fin (k + 1) → Fin d → ℤ ↦ w (Fin.last k)) (measurable_pi_apply _)
  have hint_cp : Integrable g ((P.map πk) ⊗ₘ ηk) := by
    rw [← markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac u) κ k]
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hpm.aemeasurable).mpr
      (((hint_st (k + 1)).sub (hint_st k)).congr (Filter.Eventually.of_forall hdiff_eq))
  calc ∫ ω, (ψ (stoppedPos U (k + 1) ω) - ψ (stoppedPos U k ω)) ∂P
      = ∫ p, g p ∂((P.map πk) ⊗ₘ ηk) := by
        simp_rw [hdiff_eq]
        rw [← markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac u) κ k,
          integral_map hpm.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    _ = ∫ w, ∫ y, g (w, y) ∂(ηk w) ∂(P.map πk) := Measure.integral_compProd hint_cp
    _ = ∫ w, (if stay w then ∫ y, (ψ (w (Fin.last k) + y) - ψ (w (Fin.last k))) ∂μ else 0)
          ∂(P.map πk) :=
        integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
          simp only [ηk, Kernel.comap_apply, g]
          by_cases hw : stay w
          · simp only [ite_eq_left hw, κ, Measure.additiveWalk_apply]
            exact integral_map Measurable.of_discrete.aemeasurable
              Measurable.of_discrete.aestronglyMeasurable
          · simp [hw])
    _ = ∫ ω, ({ω' : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime U ω'}).indicator
          (fun ω' ↦ ∫ y, (ψ (ω' k + y) - ψ (ω' k)) ∂μ) ω ∂P := by
        rw [integral_map hπk.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, πk, Fin.val_last]
        by_cases h : (k : ℕ∞) < boxExitTime U ω
        · rw [ite_eq_left ((hstay_iff ω).mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt (hstay_iff ω).mp h), ite_eq_right h]

/-- Dominated convergence of stopped expectations `∫ ψ (stoppedPos U N ω)` to the exit expectation
`∫ ψ (ω (boxExitTime U ω).toNat)` as `N → ∞`. -/
theorem tendsto_integral_stoppedPos {d m R_bd : ℕ} [NeZero d] (hm : 1 ≤ m)
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ)
    {U : Set (Fin d → ℤ)} (hU : U ⊆ {x : Fin d → ℤ | intLInfNorm x ≤ R_bd}) {u : Fin d → ℤ}
    (hu : intLInfNorm u ≤ R_bd) {ψ : (Fin d → ℤ) → ℝ} {K : ℝ}
    (hψ : ∀ x, intLInfNorm x ≤ R_bd + m → |ψ x| ≤ K) :
    Tendsto (fun N : ℕ ↦ ∫ ω, ψ (stoppedPos U N ω)
        ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ))) atTop
      (𝓝 (∫ ω, ψ (ω (boxExitTime U ω).toNat)
        ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)))) := by
  let P := markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)
  have hfin : ∀ᵐ ω ∂P, boxExitTime U ω < ⊤ :=
    (ae_boxExitTime_lt_top hm hμ hu).mono fun ω hω ↦
      lt_of_le_of_lt (boxExitTime_le_of_subset hU ω) hω
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ K)
    (fun N ↦ ((Measurable.of_discrete (f := ψ)).comp
      (measurable_stoppedPos MeasurableSet.of_discrete N)).aestronglyMeasurable)
    (integrable_const K)
    (fun N ↦ (ae_stoppedPos_and_exit_norm_le hμ hU hu).mono fun _ hω ↦ by
      rw [Real.norm_eq_abs]; exact hψ _ (hω.1 N)) ?_
  filter_upwards [hfin] with ω hlt
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (boxExitTime U ω).toNat] with N hN
  rw [stoppedPos_eq_of_le U (by rw [← ENat.natCast_toNat hlt.ne]; exact_mod_cast hN)]

/-- Countable strong Markov decomposition of the outer-box exit expectation at the inner-box exit
time for nested `ℓ_∞` boxes `Λ_{R_in} ⊆ Λ_{R_out}`. -/
theorem integral_exit_strong_markov_box {d m R_in R_out : ℕ} [NeZero d] (hm : 1 ≤ m)
    (hR : R_in ≤ R_out) {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ]
    (hμ : IsSymmetricBoxStep d m μ) {f : (Fin d → ℤ) → ℝ} {M : ℝ}
    (hf0 : ∀ w, 0 ≤ f w) (hfM : ∀ w, intLInfNorm w ≤ R_out + m → f w ≤ M)
    {u : Fin d → ℤ} (hu : intLInfNorm u ≤ R_in) :
    let B_in : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ R_in}
    let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ R_out}
    let P (x : Fin d → ℤ) := markovChainLaw (Measure.dirac x) (Measure.additiveWalk μ)
    let E (x : Fin d → ℤ) := ∫ ω, f (ω (boxExitTime B ω).toNat) ∂(P x)
    E u = ∫ ω, E (ω (boxExitTime B_in ω).toNat) ∂(P u) := by
  classical
  let B_in : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ R_in}
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ R_out}
  let κ := Measure.additiveWalk μ; let P (x : Fin d → ℤ) := markovChainLaw (Measure.dirac x) κ
  let g (ω : ℕ → (Fin d → ℤ)) : ℝ := f (ω (boxExitTime B ω).toNat)
  let E (x : Fin d → ℤ) : ℝ := ∫ ω, g ω ∂(P x); have hsub : B_in ⊆ B := fun _ hx ↦ hx.trans hR
  have hmeas_g : Measurable g :=
    (Measurable.of_discrete (f := f)).comp
      (measurable_eval_boxExitTime_toNat MeasurableSet.of_discrete)
  have hint_g (x : Fin d → ℤ) (hx : intLInfNorm x ≤ R_out) : Integrable g (P x) :=
    integrable_comp_exit hμ (fun _ h ↦ h) hx fun w hw ↦ by
      rw [abs_of_nonneg (hf0 w)]; exact hfM w hw
  have hint_E_out : Integrable (fun ω ↦ E (ω (boxExitTime B_in ω).toNat)) (P u) :=
    integrable_comp_exit (K := M) hμ (fun _ h ↦ h) hu fun x hx ↦ by
      by_cases hle : intLInfNorm x ≤ R_out
      · rw [abs_of_nonneg (integral_nonneg fun _ ↦ hf0 _)]
        exact (integral_mono_ae (hint_g x hle) (integrable_const M)
          ((ae_stoppedPos_and_exit_norm_le hμ (fun _ h ↦ h) hle).mono fun _ hω ↦
            hfM _ hω.2)).trans_eq (by rw [integral_const]; simp [Measure.real])
      · have h0 : E x = f x := by
          have hae : ∀ᵐ ω' ∂(P x), g ω' = f x :=
            (markovChainLaw_dirac_ae_apply_zero κ x).mono fun ω' h0' ↦ by
              have hτ0 : boxExitTime B ω' = 0 :=
                le_antisymm ((boxExitTime_le_iff B ω' 0).mpr ⟨0, le_rfl, h0' ▸ hle⟩) bot_le
              simp [g, hτ0, h0']
          dsimp only [E]; rw [integral_congr_ae hae, integral_const]; simp [Measure.real]
        rw [h0, abs_of_nonneg (hf0 x)]; exact hfM x (hx.trans (Nat.add_le_add_right hR m))
  let S (k : ℕ) : Set (ℕ → Fin d → ℤ) := {ω | boxExitTime B_in ω = (k : ℕ∞)}
  have hS_meas (k : ℕ) : MeasurableSet (S k) :=
    (measurableSet_singleton (k : ℕ∞)).preimage (measurable_boxExitTime MeasurableSet.of_discrete)
  have hS_disj : Pairwise (Disjoint on S) := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne (Nat.cast_injective (h1.symm.trans h2))
  have hS_cover : (⋃ k : ℕ, S k) =ᵐ[P u] Set.univ :=
    (ae_boxExitTime_lt_top hm hμ hu).mono fun ω hlt ↦
      ⟨fun _ ↦ Set.mem_univ _, fun _ ↦
        Set.mem_iUnion.mpr ⟨(boxExitTime B_in ω).toNat, (ENat.natCast_toNat hlt.ne).symm⟩⟩
  have hpiece (k : ℕ) : ∫ ω in S k, g ω ∂(P u) =
      ∫ ω in S k, E (ω (boxExitTime B_in ω).toNat) ∂(P u) := by
    let T (z : Fin d → ℤ) : Set (ℕ → Fin d → ℤ) := S k ∩ {ω | ω k = z}
    have hT_meas (z : Fin d → ℤ) : MeasurableSet (T z) :=
      (hS_meas k).inter ((measurableSet_singleton z).preimage (measurable_pi_apply k))
    have hT_disj : Pairwise (Disjoint on T) := fun _ _ hne ↦ Set.disjoint_left.mpr
      fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
    have hcell (z : Fin d → ℤ) : ∫ ω in T z, g ω ∂(P u) = (P u).real (T z) * E z := by
      let A : Set (Fin (k + 1) → Fin d → ℤ) :=
        {w | (∀ j : Fin (k + 1), j.1 < k → w j ∈ B_in) ∧ w (Fin.last k) = z ∧ z ∉ B_in}
      have hT_pre : T z = (fun (ω : ℕ → (Fin d → ℤ)) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' A := by
        ext ω
        simp only [T, S, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Fin.val_last]
        refine ⟨fun ⟨hσ, hwk⟩ ↦ ?_, fun ⟨hall, hwk, hzout⟩ ↦
          ⟨le_antisymm ((boxExitTime_le_iff B_in ω k).mpr ⟨k, le_rfl, hwk ▸ hzout⟩)
            ((le_boxExitTime_iff B_in ω k).mpr fun j hj ↦ hall ⟨j, Nat.lt_succ_of_lt hj⟩ hj), hwk⟩⟩
        have hnm := notMem_at_boxExitTime (hσ ▸ ENat.natCast_lt_top k)
        rw [hσ, ENat.toNat_natCast] at hnm
        exact ⟨fun j hj ↦ (le_boxExitTime_iff B_in ω k).mp hσ.symm.le j.1 hj, hwk, hwk ▸ hnm⟩
      have hshift_eq : ((P u).restrict (T z)).map (shift (Fin d → ℤ))^[k] =
          (P u (T z)) • P z := by
        rw [hT_pre, Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac u) κ k
          MeasurableSet.of_discrete, ← hT_pre, show ((P u).restrict (T z)).map (fun ω ↦ ω k) =
            (P u (T z)) • Measure.dirac z by
              ext s hs
              rw [Measure.map_apply (measurable_pi_apply k) hs, Measure.restrict_apply
                (hs.preimage (measurable_pi_apply k)), smul_apply, smul_eq_mul,
                Measure.dirac_apply' _ hs]
              by_cases hzs : z ∈ s
              · rw [Set.indicator_of_mem hzs, Pi.one_apply, mul_one]; congr 1; ext ω
                simp only [Set.mem_inter_iff, Set.mem_preimage, T, Set.mem_ofPred_eq]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2 ▸ hzs, h⟩⟩
              · rw [Set.indicator_of_notMem hzs, mul_zero,
                  show (fun ω : ℕ → Fin d → ℤ ↦ ω k) ⁻¹' s ∩ T z = ∅ by
                    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, T, Set.mem_ofPred_eq,
                      Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, _, h2⟩; exact hzs (h2 ▸ h1),
                  measure_empty],
          Measure.markovChainLaw_eq_comp, Measure.comp_smul, ← Measure.markovChainLaw_eq_comp]
      have hae_shift : ∀ᵐ ω ∂((P u).restrict (T z)), g ω = g ((shift (Fin d → ℤ))^[k] ω) := by
        filter_upwards [ae_restrict_of_ae (ae_boxExitTime_lt_top hm hμ (hu.trans hR)),
          ae_restrict_mem (hT_meas z)] with ω hlt hωT
        have hallB : ∀ j < k, ω j ∈ B :=
          fun j hj ↦ hsub ((le_boxExitTime_iff B_in ω k).mp hωT.1.symm.le j hj)
        cases hτ : boxExitTime B ω with
        | top => exact absurd hτ hlt.ne
        | coe t =>
          have hkt : k ≤ t := by
            have := (le_boxExitTime_iff B ω k).mpr hallB; rw [hτ] at this; exact_mod_cast this
          have hτs : boxExitTime B ((shift (Fin d → ℤ))^[k] ω) = ((t - k : ℕ) : ℕ∞) :=
            le_antisymm (by
              obtain ⟨r, hrt, hrout⟩ := (boxExitTime_le_iff B ω t).mp hτ.le
              have hkr : k ≤ r := by by_contra hlt'; exact hrout (hallB r (by omega))
              exact (boxExitTime_le_iff B _ (t - k)).mpr ⟨r - k, by omega, by
                simpa [shift_iterate_apply, Nat.sub_add_cancel hkr] using hrout⟩)
              ((le_boxExitTime_iff B _ (t - k)).mpr fun j hj ↦ by
                simpa [shift_iterate_apply] using
                  (le_boxExitTime_iff B ω t).mp hτ.symm.le (j + k) (by omega))
          simp only [g, hτ, hτs, ENat.toNat_natCast, shift_iterate_apply, Nat.sub_add_cancel hkt]
      rw [integral_congr_ae hae_shift,
        ← integral_map (measurable_shift_iterate k).aemeasurable hmeas_g.aestronglyMeasurable,
        hshift_eq, integral_smul_measure, smul_eq_mul, measureReal_def]
    rw [show S k = ⋃ z : Fin d → ℤ, T z by ext ω; simp [T],
      integral_iUnion hT_meas hT_disj (hint_g u (hu.trans hR)).integrableOn,
      integral_iUnion hT_meas hT_disj hint_E_out.integrableOn]
    refine tsum_congr fun z ↦ ?_
    have hcongr : ∫ ω in T z, E (ω (boxExitTime B_in ω).toNat) ∂(P u) = ∫ _ in T z, E z ∂(P u) :=
      setIntegral_congr_fun (hT_meas z) fun ω hω ↦ by
        have h1 : boxExitTime B_in ω = (k : ℕ∞) := hω.1; have h2 : ω k = z := hω.2
        simp only [h1, ENat.toNat_natCast, h2]
    rw [hcell z, hcongr, setIntegral_const, smul_eq_mul]
  change ∫ ω, g ω ∂(P u) = ∫ ω, E (ω (boxExitTime B_in ω).toNat) ∂(P u)
  rw [← setIntegral_univ (f := g), ← setIntegral_congr_set hS_cover,
    integral_iUnion hS_meas hS_disj (hint_g u (hu.trans hR)).integrableOn,
    tsum_congr hpiece, ← integral_iUnion hS_meas hS_disj hint_E_out.integrableOn,
    setIntegral_congr_set hS_cover, setIntegral_univ]

end StoppingDynkin

/-! ### Step A: Discrete Boundary-Layer Exit Estimate -/

section DiscreteBoundaryLayer

/-- Discrete boundary-layer exit estimate: for `z₀` in the boundary shell
`R_n - s < intLInfNorm z₀ ≤ R_n` with nearest face projection `z`, the box-exit expectation
`𝔼_{z₀}[f(X_τ)]` differs from `f z` by at most the local oscillation `osc` at scale `r` plus
explicit normal-escape and tangential-drift error terms. -/
theorem abs_exit_expectation_sub_le_boundary {d m R_n s r L₁ : ℕ} [NeZero d] (hm : 1 ≤ m)
    (hsL : s ≤ L₁) (hLR : L₁ ≤ R_n) (hrsm : s + m < r) {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {f : (Fin d → ℤ) → ℝ} {M osc : ℝ}
    (hM : 0 ≤ M) (hosc0 : 0 ≤ osc) (hf0 : ∀ w, 0 ≤ f w)
    (hfM : ∀ w, intLInfNorm w ≤ R_n + m → f w ≤ M) {z₀ z : Fin d → ℤ}
    (hz₀_hi : intLInfNorm z₀ ≤ R_n) (hz₀_lo : R_n - s < intLInfNorm z₀)
    {j : Fin d} (hj : (z₀ j).natAbs = intLInfNorm z₀)
    (hz_eq : z = Function.update z₀ j (if 0 ≤ z₀ j then (R_n : ℤ) else -(R_n : ℤ)))
    (hosc : ∀ w, intLInfNorm (w - z) ≤ r → |f w - f z| ≤ osc) :
    let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ R_n}
    let P := markovChainLaw (Measure.dirac z₀) (Measure.additiveWalk μ)
    |∫ x, f (x (boxExitTime B x).toNat) ∂P - f z| ≤
      osc + M * (((s : ℝ) + (m : ℝ)) / ((L₁ : ℝ) + (m : ℝ)) +
        (d : ℝ) * ((L₁ : ℝ) + 2 * (m : ℝ)) * ((s : ℝ) + (m : ℝ)) /
          (((r - s - m : ℕ) : ℝ) ^ 2)) := by
  classical
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ R_n}
  let P := markovChainLaw (Measure.dirac z₀) (Measure.additiveWalk μ)
  let sgn : ℤ := if 0 ≤ z₀ j then 1 else -1
  have hsgn_sq : (sgn : ℝ) ^ 2 = 1 := by by_cases h : 0 ≤ z₀ j <;> simp [sgn, h]
  have hsgn_abs : ∀ a : ℤ, (sgn * a).natAbs = a.natAbs := fun a ↦ by
    by_cases h : 0 ≤ z₀ j <;> simp [sgn, h]
  have hsgn_z₀ : sgn * z₀ j = (intLInfNorm z₀ : ℤ) := by
    rw [← hj]; by_cases h : 0 ≤ z₀ j
    · simp only [sgn, ite_eq_left h, one_mul]; exact (Int.natAbs_of_nonneg h).symm
    · simp only [sgn, ite_eq_right h, neg_one_mul]; omega
  let r' : ℕ := r - s - m
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr (by omega)
  let U : Set (Fin d → ℤ) :=
    {x | intLInfNorm x ≤ R_n ∧ (R_n : ℤ) - (L₁ : ℤ) ≤ sgn * x j ∧ intLInfNorm (x - z₀) ≤ r'}
  have hU_sub : U ⊆ B := fun _ hx ↦ hx.1
  have hzz₀ : intLInfNorm (z₀ - z) ≤ s := intLInfNorm_le_iff.mpr fun k ↦ by
    by_cases hk : k = j
    · subst hk; rw [hz_eq]; simp only [Pi.sub_apply, Function.update_self]
      by_cases h : 0 ≤ z₀ k <;> simp only [h, ↓reduceIte] <;> omega
    · rw [hz_eq]; simp [Function.update_of_ne hk]
  have hz_norm : intLInfNorm z = R_n := le_antisymm
    (intLInfNorm_le_iff.mpr fun k ↦ by
      by_cases hk : k = j
      · subst hk; rw [hz_eq]; by_cases h : 0 ≤ z₀ k <;> simp [h]
      · rw [hz_eq, Function.update_of_ne hk]; exact (natAbs_le_intLInfNorm z₀ k).trans hz₀_hi)
    (by have h1 := natAbs_le_intLInfNorm z j
        have h2 : (z j).natAbs = R_n := by rw [hz_eq]; by_cases h : 0 ≤ z₀ j <;> simp [h]
        omega)
  let Y (x : Fin d → ℤ) : ℝ := (R_n : ℝ) + (m : ℝ) - (sgn : ℝ) * (x j : ℝ)
  let W (x : Fin d → ℤ) : ℝ := ∑ i : Fin d, ((x i : ℝ) - (z₀ i : ℝ)) ^ 2
  have hY_ae : ∀ᵐ ω ∂P,
      (∀ k : ℕ, 0 ≤ Y (stoppedPos U k ω) ∧ Y (stoppedPos U k ω) ≤ (L₁ : ℝ) + 2 * (m : ℝ)) ∧
        (0 ≤ Y (ω (boxExitTime U ω).toNat) ∧
          Y (ω (boxExitTime U ω).toNat) ≤ (L₁ : ℝ) + 2 * (m : ℝ)) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (Measure.additiveWalk μ) z₀,
      ae_step_intLInfNorm_eq hμ z₀] with ω h0 hstep
    have hbd (t : ℕ) (ht : (t : ℕ∞) ≤ boxExitTime U ω) :
        0 ≤ Y (ω t) ∧ Y (ω t) ≤ (L₁ : ℝ) + 2 * (m : ℝ) := by
      cases t with
      | zero =>
        rw [h0]; dsimp only [Y]
        have hsz : (sgn : ℝ) * (z₀ j : ℝ) = (intLInfNorm z₀ : ℝ) := by exact_mod_cast hsgn_z₀
        have h1 : (intLInfNorm z₀ : ℝ) ≤ R_n := by exact_mod_cast hz₀_hi
        have h2 : (R_n : ℝ) - (s : ℝ) ≤ intLInfNorm z₀ := by
          have : ((R_n - s : ℕ) : ℝ) ≤ (intLInfNorm z₀ : ℝ) := by
            exact_mod_cast (by omega : R_n - s ≤ intLInfNorm z₀)
          rw [Nat.cast_sub (hsL.trans hLR)] at this; exact this
        have h3 : (s : ℝ) ≤ L₁ := by exact_mod_cast hsL
        rw [hsz]; constructor <;> linarith
      | succ k =>
        have hk : ω k ∈ U := (le_boxExitTime_iff U ω (k + 1)).mp ht k (Nat.lt_succ_self k)
        have hsj_lo : (R_n : ℤ) - (L₁ : ℤ) ≤ sgn * ω k j := hk.2.1
        have hsj_hi : sgn * ω k j ≤ (R_n : ℤ) := by
          have : (sgn * ω k j).natAbs ≤ R_n := by
            rw [hsgn_abs]; exact (natAbs_le_intLInfNorm (ω k) j).trans hk.1
          omega
        have hdiff_j : (sgn * ω (k + 1) j - sgn * ω k j).natAbs ≤ m := by
          rw [← mul_sub, hsgn_abs]
          exact (natAbs_le_intLInfNorm (ω (k + 1) - ω k) j).trans (hstep k).le
        dsimp only [Y]
        have hlo_r : (R_n : ℝ) - (L₁ : ℝ) - (m : ℝ) ≤ (sgn : ℝ) * (ω (k + 1) j : ℝ) := by
          exact_mod_cast (by omega : (R_n : ℤ) - (L₁ : ℤ) - (m : ℤ) ≤ sgn * ω (k + 1) j)
        have hhi_r : (sgn : ℝ) * (ω (k + 1) j : ℝ) ≤ (R_n : ℝ) + (m : ℝ) := by
          exact_mod_cast (by omega : sgn * ω (k + 1) j ≤ (R_n : ℤ) + (m : ℤ))
        constructor <;> linarith
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [stoppedPos_def]
      have hne : min (boxExitTime U ω) (k : ℕ∞) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top k))
      exact hbd _ ((ENat.natCast_toNat hne).symm ▸ min_le_left _ _)
    · cases hτ : boxExitTime U ω with
      | top => simp only [ENat.toNat_top]; exact hbd 0 bot_le
      | coe t => simp only [ENat.toNat_natCast]; exact hbd t hτ.symm.le
  have hY_bound (x : Fin d → ℤ) (hx : intLInfNorm x ≤ R_n + m) :
      |Y x| ≤ 2 * (R_n : ℝ) + 2 * (m : ℝ) := by
    have h1 : (sgn * x j).natAbs ≤ R_n + m := by
      rw [hsgn_abs]; exact (natAbs_le_intLInfNorm x j).trans hx
    dsimp only [Y]
    exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ :
      |(R_n : ℤ) + (m : ℤ) - sgn * x j| ≤ 2 * (R_n : ℤ) + 2 * (m : ℤ))
  have hW_bound (x : Fin d → ℤ) (hx : intLInfNorm x ≤ R_n + m) :
      |W x| ≤ (d : ℝ) * (2 * (R_n : ℝ) + (m : ℝ)) ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ i : Fin d, ((x i : ℝ) - (z₀ i : ℝ)) ^ 2
        ≤ ∑ _i : Fin d, (2 * (R_n : ℝ) + (m : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hxi := (natAbs_le_intLInfNorm x i).trans hx
          have hz0i := (natAbs_le_intLInfNorm z₀ i).trans hz₀_hi
          have habs : |(x i : ℝ) - (z₀ i : ℝ)| ≤ 2 * (R_n : ℝ) + (m : ℝ) := by
            exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ :
              |x i - z₀ i| ≤ 2 * (R_n : ℤ) + (m : ℤ))
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (d : ℝ) * (2 * (R_n : ℝ) + (m : ℝ)) ^ 2 := by simp
  have hY_mart (N : ℕ) : ∫ ω, Y (stoppedPos U N ω) ∂P = Y z₀ := by
    induction N with
    | zero =>
      simp only [stoppedPos_zero]
      rw [integral_congr_ae ((markovChainLaw_dirac_ae_apply_zero _ z₀).mono fun ω h0 ↦ by rw [h0]),
        integral_const]; simp [Measure.real]
    | succ N ih =>
      have hstep := integral_stoppedPos_step hμ hU_sub hz₀_hi hY_bound N
      have hzero (x : Fin d → ℤ) : ∫ y, (Y (x + y) - Y x) ∂μ = 0 := by
        rw [show (fun y : Fin d → ℤ ↦ Y (x + y) - Y x) = fun y ↦ -(sgn : ℝ) * (y j : ℝ) by
          funext y; dsimp only [Y]; simp only [Pi.add_apply, Int.cast_add]; ring,
          integral_const_mul, integral_coord_eq_zero hμ j, mul_zero]
      simp only [hzero, Set.indicator_zero, integral_zero, sub_eq_zero] at hstep
      exact hstep.trans ih
  have hY_z₀_le : Y z₀ ≤ (s : ℝ) + (m : ℝ) := by
    dsimp only [Y]
    have hsz : (sgn : ℝ) * (z₀ j : ℝ) = (intLInfNorm z₀ : ℝ) := by exact_mod_cast hsgn_z₀
    have h1 : (R_n : ℝ) - (intLInfNorm z₀ : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (by omega : (R_n : ℤ) - (intLInfNorm z₀ : ℤ) ≤ (s : ℤ))
    linarith
  have hY_sq_step (k : ℕ) :
      ∫ ω, Y (stoppedPos U (k + 1) ω) ^ 2 ∂P - ∫ ω, Y (stoppedPos U k ω) ^ 2 ∂P =
        coordSecondMoment μ * P.real {ω | (k : ℕ∞) < boxExitTime U ω} := by
    have hstep := integral_stoppedPos_step hμ hU_sub hz₀_hi (fun x hx ↦ by
      have hb := hY_bound x hx; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (Y x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2) k
    have hdrift (x : Fin d → ℤ) : ∫ y, (Y (x + y) ^ 2 - Y x ^ 2) ∂μ = coordSecondMoment μ := by
      rw [show (fun y : Fin d → ℤ ↦ Y (x + y) ^ 2 - Y x ^ 2) =
          fun y ↦ (-2 * (sgn : ℝ) * Y x) * (y j : ℝ) + (y j : ℝ) ^ 2 by
            funext y; dsimp only [Y]; simp only [Pi.add_apply, Int.cast_add]
            linear_combination ((y j : ℝ) ^ 2) * hsgn_sq,
        integral_add ((hμ.integrable_coord j).const_mul _) (hμ.integrable_coord_sq j),
        integral_const_mul, integral_coord_eq_zero hμ j, mul_zero, zero_add,
        integral_coord_sq_eq_coordSecondMoment hμ j]
    simpa only [hdrift, integral_indicator_const _
      (measurableSet_lt_boxExitTime MeasurableSet.of_discrete k), smul_eq_mul, mul_comm] using hstep
  have hW_step (k : ℕ) :
      ∫ ω, W (stoppedPos U (k + 1) ω) ∂P - ∫ ω, W (stoppedPos U k ω) ∂P =
        ((d : ℝ) * coordSecondMoment μ) * P.real {ω | (k : ℕ∞) < boxExitTime U ω} := by
    have hstep := integral_stoppedPos_step hμ hU_sub hz₀_hi hW_bound k
    have hdrift (x : Fin d → ℤ) : ∫ y, (W (x + y) - W x) ∂μ = (d : ℝ) * coordSecondMoment μ := by
      rw [show (fun y : Fin d → ℤ ↦ W (x + y) - W x) =
          fun y ↦ ∑ i : Fin d, ((2 * ((x i : ℝ) - (z₀ i : ℝ))) * (y i : ℝ) + (y i : ℝ) ^ 2) by
            funext y; dsimp only [W]; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring,
        integral_finsetSum Finset.univ (f := fun (i : Fin d) (y : Fin d → ℤ) ↦
          (2 * ((x i : ℝ) - (z₀ i : ℝ))) * (y i : ℝ) + (y i : ℝ) ^ 2)
          fun i _ ↦ ((hμ.integrable_coord i).const_mul _).add (hμ.integrable_coord_sq i)]
      simp only [integral_add ((hμ.integrable_coord _).const_mul _) (hμ.integrable_coord_sq _),
        integral_const_mul, integral_coord_eq_zero hμ, mul_zero, zero_add,
        integral_coord_sq_eq_coordSecondMoment hμ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simpa only [hdrift, integral_indicator_const _
      (measurableSet_lt_boxExitTime MeasurableSet.of_discrete k), smul_eq_mul, mul_comm] using hstep
  have hY_exit_le : ∫ ω, Y (ω (boxExitTime U ω).toNat) ∂P ≤ (s : ℝ) + (m : ℝ) := by
    have hconst : Tendsto (fun N : ℕ ↦ ∫ ω, Y (stoppedPos U N ω) ∂P) atTop (𝓝 (Y z₀)) := by
      simp_rw [hY_mart]; exact tendsto_const_nhds
    exact (tendsto_nhds_unique (tendsto_integral_stoppedPos hm hμ hU_sub hz₀_hi hY_bound)
      hconst).le.trans hY_z₀_le
  have hW_exit_le : ∫ ω, W (ω (boxExitTime U ω).toNat) ∂P ≤
      (d : ℝ) * ((L₁ : ℝ) + 2 * (m : ℝ)) * ((s : ℝ) + (m : ℝ)) := by
    refine le_of_tendsto (tendsto_integral_stoppedPos hm hμ hU_sub hz₀_hi hW_bound)
      (Filter.Eventually.of_forall fun N ↦ ?_)
    have htele_W : ((d : ℝ) * coordSecondMoment μ) *
        ∑ k ∈ Finset.range N, P.real {ω | (k : ℕ∞) < boxExitTime U ω} =
        ∫ ω, W (stoppedPos U N ω) ∂P - ∫ ω, W (stoppedPos U 0 ω) ∂P := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ (hW_step k).symm]
      exact Finset.sum_range_sub (fun k ↦ ∫ ω, W (stoppedPos U k ω) ∂P) N
    have hW0 : ∫ ω, W (stoppedPos U 0 ω) ∂P = 0 := by
      simp only [stoppedPos_zero]
      rw [integral_congr_ae ((markovChainLaw_dirac_ae_apply_zero _ z₀).mono fun ω h0 ↦ by
        simp [W, h0] : ∀ᵐ ω ∂P, W (ω 0) = 0), integral_zero]
    have htele_Y : coordSecondMoment μ *
        ∑ k ∈ Finset.range N, P.real {ω | (k : ℕ∞) < boxExitTime U ω} =
        ∫ ω, Y (stoppedPos U N ω) ^ 2 ∂P - ∫ ω, Y (stoppedPos U 0 ω) ^ 2 ∂P := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ (hY_sq_step k).symm]
      exact Finset.sum_range_sub (fun k ↦ ∫ ω, Y (stoppedPos U k ω) ^ 2 ∂P) N
    have hYN_sq_le : ∫ ω, Y (stoppedPos U N ω) ^ 2 ∂P ≤
        ((L₁ : ℝ) + 2 * (m : ℝ)) * ((s : ℝ) + (m : ℝ)) :=
      calc ∫ ω, Y (stoppedPos U N ω) ^ 2 ∂P
          ≤ ∫ ω, ((L₁ : ℝ) + 2 * (m : ℝ)) * Y (stoppedPos U N ω) ∂P :=
            integral_mono_ae
              (integrable_comp_stoppedPos hμ hU_sub hz₀_hi (fun x hx ↦ by
                have hb := hY_bound x hx; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (Y x)]
                exact pow_le_pow_left₀ (abs_nonneg _) hb 2) N)
              ((integrable_comp_stoppedPos hμ hU_sub hz₀_hi hY_bound N).const_mul _)
              (hY_ae.mono fun ω hω ↦ by
                change Y (stoppedPos U N ω) ^ 2 ≤ ((L₁ : ℝ) + 2 * (m : ℝ)) * Y (stoppedPos U N ω)
                rw [sq]; exact mul_le_mul_of_nonneg_right (hω.1 N).2 (hω.1 N).1)
        _ = ((L₁ : ℝ) + 2 * (m : ℝ)) * Y z₀ := by rw [integral_const_mul, hY_mart N]
        _ ≤ ((L₁ : ℝ) + 2 * (m : ℝ)) * ((s : ℝ) + (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hY_z₀_le (by positivity)
    have hY0_nn : 0 ≤ ∫ ω, Y (stoppedPos U 0 ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show ∫ ω, W (stoppedPos U N ω) ∂P = (d : ℝ) * (coordSecondMoment μ *
          ∑ k ∈ Finset.range N, P.real {ω | (k : ℕ∞) < boxExitTime U ω}) by
        rw [← mul_assoc, htele_W, hW0, sub_zero], htele_Y, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
  let E₁ : Set (ℕ → Fin d → ℤ) :=
    (fun ω : ℕ → Fin d → ℤ ↦ ω (boxExitTime U ω).toNat) ⁻¹' {x | sgn * x j < (R_n : ℤ) - (L₁ : ℤ)}
  let E₂ : Set (ℕ → Fin d → ℤ) :=
    (fun ω : ℕ → Fin d → ℤ ↦ ω (boxExitTime U ω).toNat) ⁻¹' {x | r' < intLInfNorm (x - z₀)}
  have hE₁_meas : MeasurableSet E₁ :=
    MeasurableSet.of_discrete.preimage (measurable_eval_boxExitTime_toNat MeasurableSet.of_discrete)
  have hE₂_meas : MeasurableSet E₂ :=
    MeasurableSet.of_discrete.preimage (measurable_eval_boxExitTime_toNat MeasurableSet.of_discrete)
  have hPE₁ : P.real E₁ ≤ ((s : ℝ) + (m : ℝ)) / ((L₁ : ℝ) + (m : ℝ)) := by
    have hmul : ((L₁ : ℝ) + (m : ℝ)) * P.real E₁ ≤ ∫ ω, Y (ω (boxExitTime U ω).toNat) ∂P :=
      (by rw [integral_indicator_const _ hE₁_meas, smul_eq_mul, mul_comm] :
        ((L₁ : ℝ) + (m : ℝ)) * P.real E₁ =
          ∫ ω, E₁.indicator (fun _ ↦ (L₁ : ℝ) + (m : ℝ)) ω ∂P).trans_le
        (integral_mono_ae ((integrable_const _).indicator hE₁_meas)
          (integrable_comp_exit hμ hU_sub hz₀_hi hY_bound)
          (hY_ae.mono fun ω hω ↦ by
            by_cases h1 : ω ∈ E₁
            · rw [Set.indicator_of_mem h1]
              simp only [E₁, Set.mem_preimage, Set.mem_ofPred_eq] at h1; dsimp only [Y]
              exact_mod_cast (by omega : (L₁ : ℤ) + (m : ℤ) ≤
                (R_n : ℤ) + (m : ℤ) - sgn * ω (boxExitTime U ω).toNat j)
            · rw [Set.indicator_of_notMem h1]; exact hω.2.1))
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hPE₂ : P.real E₂ ≤
      (d : ℝ) * ((L₁ : ℝ) + 2 * (m : ℝ)) * ((s : ℝ) + (m : ℝ)) / ((r' : ℝ) ^ 2) := by
    have hmul : ((r' : ℝ) ^ 2) * P.real E₂ ≤ ∫ ω, W (ω (boxExitTime U ω).toNat) ∂P :=
      (by rw [integral_indicator_const _ hE₂_meas, smul_eq_mul, mul_comm] :
        ((r' : ℝ) ^ 2) * P.real E₂ = ∫ ω, E₂.indicator (fun _ ↦ (r' : ℝ) ^ 2) ω ∂P).trans_le
        (integral_mono_ae ((integrable_const _).indicator hE₂_meas)
          (integrable_comp_exit hμ hU_sub hz₀_hi hW_bound)
          (Filter.Eventually.of_forall fun ω ↦ by
            by_cases h2 : ω ∈ E₂
            · rw [Set.indicator_of_mem h2]
              simp only [E₂, Set.mem_preimage, Set.mem_ofPred_eq] at h2
              obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_intLInfNorm
                (Nat.pos_of_ne_zero (NeZero.ne d)) (ω (boxExitTime U ω).toNat - z₀)
              have habs : (r' : ℝ) ≤ |(ω (boxExitTime U ω).toNat i₀ : ℝ) - (z₀ i₀ : ℝ)| := by
                rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
                exact_mod_cast (by rw [← Pi.sub_apply, hi₀]; omega : r' ≤ _)
              have hle : (r' : ℝ) ^ 2 ≤ ((ω (boxExitTime U ω).toNat i₀ : ℝ) - (z₀ i₀ : ℝ)) ^ 2 := by
                rw [← sq_abs ((ω (boxExitTime U ω).toNat i₀ : ℝ) - (z₀ i₀ : ℝ))]
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) habs 2
              exact hle.trans (Finset.single_le_sum (f := fun i : Fin d ↦
                ((ω (boxExitTime U ω).toNat i : ℝ) - (z₀ i : ℝ)) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
            · rw [Set.indicator_of_notMem h2]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hint_f : Integrable (fun ω ↦ f (ω (boxExitTime B ω).toNat)) P :=
    integrable_comp_exit hμ (fun _ h ↦ h) hz₀_hi fun w hw ↦ by
      rw [abs_of_nonneg (hf0 w)]; exact hfM w hw
  have hfz_le : f z ≤ M := hfM z (by rw [hz_norm]; exact Nat.le_add_right R_n m)
  have hfinU : ∀ᵐ ω ∂P, boxExitTime U ω < ⊤ :=
    (ae_boxExitTime_lt_top hm hμ hz₀_hi).mono fun ω hω ↦
      lt_of_le_of_lt (boxExitTime_le_of_subset hU_sub ω) hω
  have hpt : ∀ᵐ ω ∂P, |f (ω (boxExitTime B ω).toNat) - f z| ≤
      osc + (E₁.indicator (fun _ ↦ M) ω + E₂.indicator (fun _ ↦ M) ω) := by
    filter_upwards [ae_stoppedPos_and_exit_norm_le hμ (fun _ h ↦ h) hz₀_hi, hfinU] with ω hnorm hlt
    have hf_le : f (ω (boxExitTime B ω).toNat) ≤ M := hfM _ hnorm.2
    have hdiff_le_M : |f (ω (boxExitTime B ω).toNat) - f z| ≤ M :=
      abs_le.mpr ⟨by linarith [hf0 (ω (boxExitTime B ω).toNat)], by linarith [hf0 z]⟩
    by_cases h1 : ω ∈ E₁
    · rw [Set.indicator_of_mem h1]
      linarith [Set.indicator_nonneg (s := E₂) (f := fun _ ↦ M) (fun _ _ ↦ hM) ω]
    · by_cases h2 : ω ∈ E₂
      · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1, zero_add]; linarith
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, add_zero]
        simp only [E₁, E₂, Set.mem_preimage, Set.mem_ofPred_eq] at h1 h2; push Not at h1 h2
        have hnotB : ω (boxExitTime U ω).toNat ∉ B :=
          fun hmemB ↦ notMem_at_boxExitTime hlt ⟨hmemB, h1, h2⟩
        have hτ_eq : boxExitTime B ω = boxExitTime U ω :=
          le_antisymm ((ENat.natCast_toNat hlt.ne).symm ▸
            (boxExitTime_le_iff B ω _).mpr ⟨_, le_rfl, hnotB⟩) (boxExitTime_le_of_subset hU_sub ω)
        rw [hτ_eq]; refine hosc _ ?_
        rw [show ω (boxExitTime U ω).toNat - z =
            (ω (boxExitTime U ω).toNat - z₀) + (z₀ - z) by abel]
        exact (intLInfNorm_add_le _ _).trans (by omega)
  have hint_ind : Integrable (fun ω ↦ E₁.indicator (fun _ ↦ M) ω + E₂.indicator (fun _ ↦ M) ω) P :=
    ((integrable_const M).indicator hE₁_meas).add ((integrable_const M).indicator hE₂_meas)
  calc |∫ ω, f (ω (boxExitTime B ω).toNat) ∂P - f z|
      = |∫ ω, (f (ω (boxExitTime B ω).toNat) - f z) ∂P| := by
        rw [integral_sub hint_f (integrable_const _), integral_const]; simp [Measure.real]
    _ ≤ ∫ ω, |f (ω (boxExitTime B ω).toNat) - f z| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (osc + (E₁.indicator (fun _ ↦ M) ω + E₂.indicator (fun _ ↦ M) ω)) ∂P :=
        integral_mono_ae (hint_f.sub (integrable_const _)).abs ((integrable_const _).add hint_ind)
          hpt
    _ = osc + M * (P.real E₁ + P.real E₂) := by
        rw [integral_add (integrable_const osc) hint_ind,
          integral_add ((integrable_const M).indicator hE₁_meas)
            ((integrable_const M).indicator hE₂_meas),
          integral_const, integral_indicator_const _ hE₁_meas, integral_indicator_const _ hE₂_meas]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]; ring
    _ ≤ osc + M * (((s : ℝ) + (m : ℝ)) / ((L₁ : ℝ) + (m : ℝ)) +
          (d : ℝ) * ((L₁ : ℝ) + 2 * (m : ℝ)) * ((s : ℝ) + (m : ℝ)) / ((r' : ℝ) ^ 2)) := by
        linarith [mul_le_mul_of_nonneg_left (add_le_add hPE₁ hPE₂) hM]

end DiscreteBoundaryLayer

/-! ### Steps B & C: Multilinear Tent Interpolation and Continuous Exterior-Ball Barrier -/

section ContinuousInterpolationBarrier

/-- Canonical embedding of `x : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def toEuclid {d : ℕ} (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (x i : ℝ))

/-- Definitional expansion of `toEuclid`. -/
theorem toEuclid_def {d : ℕ} (x : Fin d → ℤ) :
    toEuclid x = WithLp.toLp 2 (fun i : Fin d ↦ (x i : ℝ)) := by rfl

@[simp, grind =]
theorem toEuclid_apply {d : ℕ} (x : Fin d → ℤ) (i : Fin d) : toEuclid x i = (x i : ℝ) := by rfl

/-- Additivity of `toEuclid`. -/
theorem toEuclid_add {d : ℕ} (x y : Fin d → ℤ) :
    toEuclid (x + y) = toEuclid x + toEuclid y := by ext i; simp [toEuclid_apply]

/-- Euclidean norm bound `‖toEuclid x‖ ≤ √d * intLInfNorm x` for lattice vectors. -/
theorem norm_toEuclid_le {d : ℕ} (x : Fin d → ℤ) :
    ‖toEuclid x‖ ≤ Real.sqrt (d : ℝ) * (intLInfNorm x : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, ‖toEuclid x i‖ ^ 2
      ≤ ∑ _i : Fin d, (intLInfNorm x : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, toEuclid_apply, ← Int.cast_abs, ← Int.natCast_natAbs,
          Int.cast_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast natAbs_le_intLInfNorm x i) 2
    _ = (d : ℝ) * (intLInfNorm x : ℝ) ^ 2 := by simp

private abbrev hat (t : ℝ) : ℝ := max 0 (1 - |t|)

private lemma sum_hat_Icc {R_n : ℕ} {t : ℝ} (ht : |t| ≤ (R_n : ℝ)) :
    ∑ k ∈ Finset.Icc (-(R_n + 2 : ℤ)) (R_n + 2 : ℤ), hat (t - (k : ℝ)) = 1 := by
  set a : ℤ := ⌊t⌋
  have ha_le : (a : ℝ) ≤ t := Int.floor_le t; have ha_lt : t < (a : ℝ) + 1 := Int.lt_floor_add_one t
  have ha_lo : -(R_n + 2 : ℤ) ≤ a := by
    have : -(R_n : ℤ) ≤ a := Int.le_floor.mpr (by exact_mod_cast (abs_le.mp ht).1); omega
  have ha_hi : a + 1 ≤ (R_n + 2 : ℤ) := by
    have : a ≤ (R_n : ℤ) := Int.floor_le_iff.mpr (by have := (abs_le.mp ht).2; push_cast; linarith)
    omega
  have hsub : ({a, a + 1} : Finset ℤ) ⊆ Finset.Icc (-(R_n + 2 : ℤ)) (R_n + 2 : ℤ) :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨ha_lo, by omega⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by omega, ha_hi⟩)⟩
  rw [← Finset.sum_subset hsub fun k _ hk ↦ by
    have hka : k ≠ a := fun h ↦ hk (by simp [h])
    have hka1 : k ≠ a + 1 := fun h ↦ hk (by simp [h])
    refine max_eq_left ?_
    rcases lt_or_gt_of_ne hka with hlt | hgt
    · have : (k : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ a - 1)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (a : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : a + 2 ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith]
  rw [Finset.sum_pair (by omega : a ≠ a + 1)]
  dsimp only [hat]
  rw [abs_of_nonneg (by linarith), Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- Multilinear tent interpolation on `EuclideanSpace ℝ (Fin d)` of `f : (Fin d → ℤ) → ℝ` over
`[-R_n - 2, R_n + 2]^d`. -/
def tentInterp (d R_n : ℕ) (f : (Fin d → ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ w ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(R_n + 2 : ℤ)) (R_n + 2 : ℤ)),
    (∏ i : Fin d, max 0 (1 - |x i - (w i : ℝ)|)) * f w

/-- Definitional expansion of `tentInterp`. -/
theorem tentInterp_def (d R_n : ℕ) (f : (Fin d → ℤ) → ℝ) :
    tentInterp d R_n f = fun x ↦
      ∑ w ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(R_n + 2 : ℤ)) (R_n + 2 : ℤ)),
        (∏ i : Fin d, max 0 (1 - |x i - (w i : ℝ)|)) * f w := by rfl

@[simp, grind =]
theorem tentInterp_apply (d R_n : ℕ) (f : (Fin d → ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tentInterp d R_n f x =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(R_n + 2 : ℤ)) (R_n + 2 : ℤ)),
        (∏ i : Fin d, max 0 (1 - |x i - (w i : ℝ)|)) * f w := by rfl

/-- Continuity of the multilinear tent interpolation `tentInterp d R_n f`. -/
theorem continuous_tentInterp (d R_n : ℕ) (f : (Fin d → ℤ) → ℝ) :
    Continuous (tentInterp d R_n f) :=
  continuous_finsetSum _ fun _ _ ↦
    (continuous_finsetProd _ fun i _ ↦ continuous_const.max (continuous_const.sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).abs)).mul
      continuous_const

private lemma sum_tentWeights_eq_one {d R_n : ℕ} (hR : 1 ≤ R_n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure (openCube d (R_n : ℝ))) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(R_n + 2 : ℤ)) (R_n + 2 : ℤ)),
      ∏ i : Fin d, hat (x i - (w i : ℝ)) = 1 := by
  have hRpos : (0 : ℝ) < R_n := Nat.cast_pos.mpr (by omega)
  rw [Finset.sum_prod_piFinset (s := Finset.Icc (-(R_n + 2 : ℤ)) (R_n + 2 : ℤ))
    (g := fun (i : Fin d) (k : ℤ) ↦ hat (x i - (k : ℝ)))]
  exact Finset.prod_eq_one fun i _ ↦
    sum_hat_Icc ((mem_closure_openCube_iff hRpos).mp hx i)

/-- Nonnegativity and upper bound `[0, M]` for `tentInterp d R_n f` on the closed cube. -/
theorem tentInterp_bounds {d R_n : ℕ} (hR : 1 ≤ R_n) {f : (Fin d → ℤ) → ℝ} {M : ℝ}
    (hf0 : ∀ w, 0 ≤ f w) (hfM : ∀ w, intLInfNorm w ≤ R_n + 2 → f w ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure (openCube d (R_n : ℝ))) :
    0 ≤ tentInterp d R_n f x ∧ tentInterp d R_n f x ≤ M :=
  ⟨Finset.sum_nonneg fun w _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ le_max_left _ _) (hf0 w),
    (Finset.sum_le_sum (f := fun w ↦ (∏ i : Fin d, hat (x i - (w i : ℝ))) * f w)
      (g := fun w ↦ (∏ i : Fin d, hat (x i - (w i : ℝ))) * M) fun w hw ↦
        mul_le_mul_of_nonneg_left (hfM w (intLInfNorm_le_iff.mpr fun i ↦ by
          have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw i); omega))
          (Finset.prod_nonneg fun _ _ ↦ le_max_left _ _)).trans_eq
      (by rw [← Finset.sum_mul, sum_tentWeights_eq_one hR hx, one_mul])⟩

private lemma abs_tentInterp_sub_le {d R_n r : ℕ} (hR : 1 ≤ R_n) {f : (Fin d → ℤ) → ℝ} {osc : ℝ}
    {z : Fin d → ℤ} (hosc : ∀ w, intLInfNorm (w - z) ≤ r → |f w - f z| ≤ osc)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure (openCube d (R_n : ℝ)))
    (hxz : ∀ i : Fin d, |x i - (z i : ℝ)| ≤ (r : ℝ) / 2) (hr2 : 2 ≤ r) :
    |tentInterp d R_n f x - f z| ≤ osc := by
  have hsum1 := sum_tentWeights_eq_one hR hx
  let P_box := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(R_n + 2 : ℤ)) (R_n + 2 : ℤ))
  have hrew : tentInterp d R_n f x - f z =
      ∑ w ∈ P_box, (∏ i : Fin d, hat (x i - (w i : ℝ))) * (f w - f z) :=
    calc tentInterp d R_n f x - f z
        = ∑ w ∈ P_box, (∏ i : Fin d, hat (x i - (w i : ℝ))) * f w -
            (∑ w ∈ P_box, ∏ i : Fin d, hat (x i - (w i : ℝ))) * f z := by
          dsimp only [tentInterp, P_box]; rw [hsum1, one_mul]
      _ = ∑ w ∈ P_box, (∏ i : Fin d, hat (x i - (w i : ℝ))) * (f w - f z) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]
  calc |∑ w ∈ P_box, (∏ i : Fin d, hat (x i - (w i : ℝ))) * (f w - f z)|
      ≤ ∑ w ∈ P_box, |(∏ i : Fin d, hat (x i - (w i : ℝ))) * (f w - f z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ P_box, (∏ i : Fin d, hat (x i - (w i : ℝ))) * osc := Finset.sum_le_sum fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ le_max_left _ _)]
        by_cases hprod : ∏ i : Fin d, hat (x i - (w i : ℝ)) = 0
        · simp [hprod]
        · refine mul_le_mul_of_nonneg_left (hosc w (intLInfNorm_le_iff.mpr fun i ↦ ?_))
            (Finset.prod_nonneg fun _ _ ↦ le_max_left _ _)
          have hne : hat (x i - (w i : ℝ)) ≠ 0 :=
            fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          have hlt1 : |x i - (w i : ℝ)| < 1 := by
            by_contra hge; push Not at hge; exact hne (max_eq_left (by linarith))
          have htri : |(w i : ℝ) - (z i : ℝ)| ≤ (r : ℝ) := by
            have h1 : |(w i : ℝ) - (z i : ℝ)| ≤ |x i - (z i : ℝ)| + |x i - (w i : ℝ)| := by
              rw [show (w i : ℝ) - (z i : ℝ) = (x i - (z i : ℝ)) - (x i - (w i : ℝ)) by ring]
              exact abs_sub _ _
            have h2 := hxz i; have h3 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
            linarith
          have htri' : (((w i - z i).natAbs : ℕ) : ℝ) ≤ (r : ℝ) := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]; exact htri
          exact_mod_cast htri'
    _ = osc := by rw [← Finset.sum_mul, hsum1, one_mul]

private lemma one_sub_inv_rpow_le {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    1 - (1 + t) ^ (-(k : ℝ)) ≤ (k : ℝ) * t := by
  have h1t : 0 < 1 + t := by linarith
  rw [Real.rpow_neg h1t.le, Real.rpow_natCast, ← inv_pow]
  suffices h : 1 - (k : ℝ) * t ≤ (1 + t)⁻¹ ^ k by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    exact ((le_mul_inv_iff₀ h1t).mpr (by
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)])).trans
      (mul_le_mul_of_nonneg_right ih (by positivity))

/-- Continuous Dirichlet boundary-layer estimate on `openCube d R_n` (`d ≥ 3`) via an exterior
Newtonian kernel barrier centered at distance `r / 8` outside the boundary face containing `z`. -/
theorem abs_cubeDirichletSolution_sub_le_boundary {d R_n s r : ℕ} (hd : 3 ≤ d)
    (hR : 1 ≤ R_n) (hr8 : 8 ≤ r) {f : (Fin d → ℤ) → ℝ} {M osc : ℝ} (hM : 0 ≤ M) (hosc0 : 0 ≤ osc)
    (hf0 : ∀ w, 0 ≤ f w) (hfM : ∀ w, intLInfNorm w ≤ R_n + 2 → f w ≤ M)
    {z₀ z : Fin d → ℤ} (hz₀_hi : intLInfNorm z₀ ≤ R_n) (hz_norm : intLInfNorm z = R_n)
    (hzz₀ : intLInfNorm (z₀ - z) ≤ s) {j : Fin d} (hz_j : (z j).natAbs = R_n)
    (hosc : ∀ w, intLInfNorm (w - z) ≤ r → |f w - f z| ≤ osc) :
    let R : ℝ := (R_n : ℝ)
    let H := cubeDirichletSolution d R (tentInterp d R_n f)
    |H (toEuclid z₀) - f z| ≤
      osc + 12 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) * M * ((s : ℝ) / (r : ℝ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
      have := congrFun (congrArg (WithLp.ofLp (p := 2)) h) ⟨0, by omega⟩; simp at this⟩⟩
  let R : ℝ := (R_n : ℝ); have hRpos : 0 < R := Nat.cast_pos.mpr (by omega)
  let g := tentInterp d R_n f; let H := cubeDirichletSolution d R g
  have hg_cont : ContinuousOn g (frontier (openCube d R)) :=
    (continuous_tentInterp d R_n f).continuousOn
  have hH_harm := harmonicOnNhd_cubeDirichletSolution hg_cont
  have hH_cont := continuousOn_cubeDirichletSolution hRpos hg_cont
  have hH_fr := eqOn_frontier_cubeDirichletSolution (by omega) hRpos hg_cont
  let ρ₀ : ℝ := (r : ℝ) / 8; have hρ₀_pos : 0 < ρ₀ := by positivity
  let sgnR : ℝ := if 0 ≤ z j then 1 else -1
  have hz_j_eq : sgnR * (z j : ℝ) = R := by
    by_cases h : 0 ≤ z j
    · simp only [sgnR, ite_eq_left h, one_mul, R]; exact_mod_cast (by omega : (z j : ℤ) = (R_n : ℤ))
    · simp only [sgnR, ite_eq_right h, neg_one_mul, R]
      exact_mod_cast (by omega : -(z j : ℤ) = (R_n : ℤ))
  let z_ext : EuclideanSpace ℝ (Fin d) :=
    toEuclid z + (sgnR * ρ₀) • EuclideanSpace.single j (1 : ℝ)
  have hdist_ge_ρ₀ : ∀ x ∈ closure (openCube d R), ρ₀ ≤ ‖x - z_ext‖ := fun x hx ↦ by
    have hx_j : |x j| ≤ R := (mem_closure_openCube_iff hRpos).mp hx j
    have hcoord : ρ₀ ≤ |(x - z_ext) j| := by
      rw [show (x - z_ext) j = x j - ((z j : ℝ) + sgnR * ρ₀) by simp [z_ext, toEuclid_apply]]
      by_cases h : 0 ≤ z j
      · have hzj : (z j : ℝ) = R := by simpa [sgnR, h] using hz_j_eq
        simp only [sgnR, ite_eq_left h, one_mul, hzj]
        rw [abs_of_nonpos (by linarith [(abs_le.mp hx_j).2])]; linarith [(abs_le.mp hx_j).2]
      · have hzj : (z j : ℝ) = -R := by
          have := hz_j_eq; simp only [sgnR, ite_eq_right h, neg_one_mul] at this; linarith
        simp only [sgnR, ite_eq_right h, neg_one_mul, hzj]
        rw [abs_of_nonneg (by linarith [(abs_le.mp hx_j).1])]; linarith [(abs_le.mp hx_j).1]
    exact hcoord.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z_ext) j)
  have hne_zext : ∀ x ∈ closure (openCube d R), x ≠ z_ext := fun x hx heq ↦ by
    have := hdist_ge_ρ₀ x hx; rw [heq, sub_self, norm_zero] at this; linarith
  let c_N : ℝ := (d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc_N_pos : 0 < c_N := by
    have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
    have hv := TauCeti.volume_real_unitBall_pos d
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
  let B_bar (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    1 - (c_N * ρ₀ ^ ((d - 2 : ℕ) : ℝ)) * TauCeti.newtonianKernel d (x - z_ext)
  have hB_bar_eq (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ z_ext) :
      B_bar x = 1 - (‖x - z_ext‖ / ρ₀) ^ (-((d - 2 : ℕ) : ℝ)) := by
    have hnorm : 0 < ‖x - z_ext‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hexp : (2 - (d : ℝ)) = -((d - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
    dsimp only [B_bar]
    rw [TauCeti.newtonianKernel_def, show (d : ℝ) * ((d : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) = c_N from rfl,
      hexp, Real.div_rpow hnorm.le hρ₀_pos.le, Real.rpow_neg hρ₀_pos.le, div_inv_eq_mul]
    field_simp [hc_N_pos.ne']
  have hB_harm : HarmonicOnNhd B_bar (openCube d R) :=
    (harmonicOnNhd_const 1).sub
      (((TauCeti.harmonicOnNhd_newtonianKernel_sub d z_ext).mono fun x hx ↦
        Set.mem_compl_singleton_iff.mpr (hne_zext x (subset_closure hx))).const_smul
          (c := c_N * ρ₀ ^ ((d - 2 : ℕ) : ℝ)))
  have hB_cont : ContinuousOn B_bar (closure (openCube d R)) :=
    continuousOn_const.sub (continuousOn_const.mul fun x hx ↦
      (TauCeti.harmonicAt_newtonianKernel_sub d (hne_zext x hx)).1.continuousAt.continuousWithinAt)
  have hB_nonneg : ∀ x ∈ closure (openCube d R), 0 ≤ B_bar x := fun x hx ↦ by
    rw [hB_bar_eq x (hne_zext x hx)]
    have hpos : 0 < ‖x - z_ext‖ / ρ₀ :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_zext x hx))) hρ₀_pos
    have hle1 : (‖x - z_ext‖ / ρ₀) ^ (-((d - 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hpos _)]
      exact Real.one_le_rpow ((one_le_div hρ₀_pos).mpr (hdist_ge_ρ₀ x hx)) (Nat.cast_nonneg _)
    linarith
  have hzz_ext_norm : ‖z_ext - toEuclid z‖ = ρ₀ := by
    rw [show z_ext - toEuclid z = (sgnR * ρ₀) • EuclideanSpace.single j (1 : ℝ) by
      dsimp only [z_ext]; abel, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_mul,
      show |sgnR| = 1 by by_cases h : 0 ≤ z j <;> simp [sgnR, h], one_mul, abs_of_pos hρ₀_pos]
  have hB_far : ∀ x ∈ frontier (openCube d R),
      (∃ i : Fin d, (r : ℝ) / 2 < |x i - (z i : ℝ)|) → (2 / 3 : ℝ) ≤ B_bar x := by
    intro x hx ⟨i, hi⟩; have hxcl := frontier_subset_closure hx
    rw [hB_bar_eq x (hne_zext x hxcl)]
    have hcoord_le : |x i - (z i : ℝ)| ≤ ‖x - toEuclid z‖ := by
      simpa only [PiLp.sub_apply, toEuclid_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (x - toEuclid z) i
    have hxz_norm : (r : ℝ) / 2 < ‖x - toEuclid z‖ := lt_of_lt_of_le hi hcoord_le
    have hnorm3 : 3 * ρ₀ ≤ ‖x - z_ext‖ := by
      have htri : ‖x - toEuclid z‖ ≤ ‖x - z_ext‖ + ‖z_ext - toEuclid z‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - z_ext) (z_ext - toEuclid z)
      dsimp only [ρ₀] at hzz_ext_norm ⊢; linarith
    have hd1 : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 2)
    have h3_le : (3 : ℝ) ≤ (‖x - z_ext‖ / ρ₀) ^ ((d - 2 : ℕ) : ℝ) :=
      calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
        _ ≤ (3 : ℝ) ^ ((d - 2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1
        _ ≤ (‖x - z_ext‖ / ρ₀) ^ ((d - 2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow (by norm_num) ((le_div_iff₀ hρ₀_pos).mpr hnorm3) (Nat.cast_nonneg _)
    have hinv_le : (‖x - z_ext‖ / ρ₀) ^ (-((d - 2 : ℕ) : ℝ)) ≤ 1 / 3 := by
      rw [Real.rpow_neg (by positivity), one_div]; exact inv_anti₀ (by norm_num) h3_le
    linarith
  let U_bar (x : EuclideanSpace ℝ (Fin d)) : ℝ := osc + (3 / 2 : ℝ) * M * B_bar x
  have hU_harm : HarmonicOnNhd U_bar (openCube d R) :=
    (harmonicOnNhd_const osc).add (hB_harm.const_smul (c := (3 / 2 : ℝ) * M))
  have hU_cont : ContinuousOn U_bar (closure (openCube d R)) :=
    continuousOn_const.add (continuousOn_const.mul hB_cont)
  have hfr_abs (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ frontier (openCube d R)) :
      |H x - f z| ≤ U_bar x := by
    change |cubeDirichletSolution d R g x - f z| ≤ U_bar x; rw [hH_fr hx]
    have hxcl := frontier_subset_closure hx
    by_cases hnear : ∀ i : Fin d, |x i - (z i : ℝ)| ≤ (r : ℝ) / 2
    · have := abs_tentInterp_sub_le hR hosc hxcl hnear (by omega)
      have : 0 ≤ (3 / 2 : ℝ) * M * B_bar x := by have := hB_nonneg x hxcl; positivity
      dsimp only [U_bar]; linarith
    · push Not at hnear
      have hg_bd := tentInterp_bounds hR hf0 hfM hxcl; have hfz_bd := hfM z (by omega)
      have hdiff_M : |g x - f z| ≤ M := abs_le.mpr ⟨by linarith [hf0 z], by linarith [hf0 z]⟩
      have := hB_far x hx hnear; dsimp only [U_bar]; nlinarith
  have hupper : ∀ x ∈ closure (openCube d R), H x - f z ≤ U_bar x :=
    TauCeti.SubharmonicOn.le_of_le_frontier (isOpen_openCube d R)
      (isBounded_openCube d R) (hH_harm.sub (harmonicOnNhd_const (f z))).subharmonicOn
      (hH_cont.sub continuousOn_const) hU_harm hU_cont fun x hx ↦ (abs_le.mp (hfr_abs x hx)).2
  have hlower : ∀ x ∈ closure (openCube d R), -(H x - f z) ≤ U_bar x :=
    TauCeti.SubharmonicOn.le_of_le_frontier (isOpen_openCube d R)
      (isBounded_openCube d R)
      (hH_harm.sub (harmonicOnNhd_const (f z))).neg.subharmonicOn
      (hH_cont.sub continuousOn_const).neg hU_harm hU_cont fun x hx ↦ by
        linarith [(abs_le.mp (hfr_abs x hx)).1]
  have hz₀_cl : toEuclid z₀ ∈ closure (openCube d R) :=
    (mem_closure_openCube_iff hRpos).mpr fun i ↦ by
      rw [toEuclid_apply, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      dsimp only [R]; exact_mod_cast (natAbs_le_intLInfNorm z₀ i).trans hz₀_hi
  have habs_z₀ : |H (toEuclid z₀) - f z| ≤ U_bar (toEuclid z₀) :=
    abs_le.mpr ⟨by linarith [hlower _ hz₀_cl], hupper _ hz₀_cl⟩
  have hB_z₀ : B_bar (toEuclid z₀) ≤
      8 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) * ((s : ℝ) / (r : ℝ)) := by
    rw [hB_bar_eq _ (hne_zext _ hz₀_cl)]
    have hnorm_z₀ : ‖toEuclid z₀ - z_ext‖ ≤ ρ₀ + Real.sqrt (d : ℝ) * (s : ℝ) := by
      have h1 : ‖toEuclid z₀ - toEuclid z‖ ≤ Real.sqrt (d : ℝ) * (s : ℝ) := by
        rw [show toEuclid z₀ - toEuclid z = toEuclid (z₀ - z) by ext i; simp [toEuclid_apply]]
        exact (norm_toEuclid_le _).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hzz₀) (Real.sqrt_nonneg _))
      have h2 : ‖toEuclid z - z_ext‖ = ρ₀ := by rw [norm_sub_rev]; exact hzz_ext_norm
      have htri : ‖toEuclid z₀ - z_ext‖ ≤ ‖toEuclid z₀ - toEuclid z‖ + ‖toEuclid z - z_ext‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (toEuclid z₀ - toEuclid z) (toEuclid z - z_ext)
      linarith
    have hdiv_le : ‖toEuclid z₀ - z_ext‖ / ρ₀ ≤
        1 + 8 * Real.sqrt (d : ℝ) * ((s : ℝ) / (r : ℝ)) := by
      rw [div_le_iff₀ hρ₀_pos]; have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      exact hnorm_z₀.trans_eq (by dsimp only [ρ₀]; field_simp)
    have hmon : (1 + 8 * Real.sqrt (d : ℝ) * ((s : ℝ) / (r : ℝ))) ^ (-((d - 2 : ℕ) : ℝ)) ≤
        (‖toEuclid z₀ - z_ext‖ / ρ₀) ^ (-((d - 2 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr
        (sub_ne_zero.mpr (hne_zext _ hz₀_cl))) hρ₀_pos) _)
        (Real.rpow_le_rpow (by positivity) hdiv_le (Nat.cast_nonneg _))
    linarith [one_sub_inv_rpow_le (k := d - 2)
      (t := 8 * Real.sqrt (d : ℝ) * ((s : ℝ) / (r : ℝ))) (by positivity)]
  calc |H (toEuclid z₀) - f z| ≤ osc + (3 / 2 : ℝ) * M * B_bar (toEuclid z₀) := habs_z₀
    _ ≤ osc + 12 * ((d - 2 : ℕ) : ℝ) * Real.sqrt (d : ℝ) * M * ((s : ℝ) / (r : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hB_z₀ (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * M)]

end ContinuousInterpolationBarrier

end ProbabilityTheory
