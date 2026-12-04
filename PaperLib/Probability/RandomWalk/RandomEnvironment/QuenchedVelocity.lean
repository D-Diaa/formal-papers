module

public import PaperLib.Dynamics.Ergodic.SkewShiftMixing
public import PaperLib.Probability.RandomWalk.RandomEnvironment.Basic
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.RandomWalk.RandomEnvironment.DirectionalTransience
import PaperLib.Probability.RandomWalk.RandomEnvironment.NonBallistic
import Mathlib.Dynamics.Ergodic.Function

/-!
# Holmes–Salisbury Pathwise Velocity Theorem and Ergodic Quenched Rigidity

Establishes Holmes and Salisbury's theorem on the almost-sure existence of a pathwise limiting
velocity for arbitrary nearest-neighbor random walks in i.i.d. random environments on
$\mathbb{Z}^d$ without ellipticity assumptions under standard Lean axioms, together with its
i.i.d. and annealed corollaries, one-step Markov decomposition, ergodic rigidity of
$\sigma(\omega)$-measurable quenched velocities, unit-ball speed bound, and dimension-zero
boundary guard:

1. **Speed bound, boundary guard, and one-step ergodic rigidity**:
   - `ProbabilityTheory.RWRE.norm_le_one_of_hasLimitingVelocity`: deterministic norm bound
     `‖v‖ ≤ 1` for the limiting velocity of any nearest-neighbor trajectory started at the origin.
   - `ProbabilityTheory.RWRE.not_exists_prob_infinitePi_pathwiseVelocity_zero`: emptiness of i.i.d.
     nearest-neighbor environment laws in dimension $d = 0$.
   - `ProbabilityTheory.RWRE.consPath`, `ProbabilityTheory.RWRE.quenchedPathLaw_eq_sum_step`:
     one-step Markov shift decomposition of `quenchedPathLaw ω` along
     `coordShift (· + stepVec d e)`.
   - `ProbabilityTheory.RWRE.deterministicVelocity_of_hasQuenchedVelocity_of_step_pos` and
     `ProbabilityTheory.RWRE.not_hasQuenchedVelocity_of_step_pos_of_two_annealed_velocities`:
     rigidity showing that whenever at least one step direction `e₀` has positive local probability
     `ν`-a.e. (in particular, for every elliptic i.i.d. RWRE), any $\sigma(\omega)$-measurable
     quenched velocity (`HasQuenchedVelocity`) is automatically deterministic
     (`HasDeterministicQuenchedVelocity` and `HasDeterministicAnnealedVelocity`) and therefore
     incompatible with any two-point annealed velocity support.
2. **Holmes–Salisbury pathwise velocity theorem**:
   - `ProbabilityTheory.RWRE.holmesSalisbury_quenchedVelocity`: for every dimension $d \ge 1$
     (`[NeZero d]`) and every probability law $\nu$ on local nearest-neighbor environments
     `LocalEnv d`, the i.i.d. product environment law `Measure.infinitePi (fun _ : Site d ↦ ν)`
     satisfies `HasPathwiseLimitingVelocity`.
3. **Product, abstract i.i.d., and annealed corollaries**:
   - `ProbabilityTheory.RWRE.hasPathwiseLimitingVelocity_infinitePi_of_prob`: automatic discharge of
     `[NeZero d]` from `[IsProbabilityMeasure ν]` via `neZero_of_measure_localEnv`.
   - `ProbabilityTheory.RWRE.hasPathwiseLimitingVelocity_of_iid`: transfer to any abstract
     probability space `(Ω, P)` carrying an independent and identically distributed random
     environment `ω : Site d → Ω → LocalEnv d`.
   - `ProbabilityTheory.RWRE.ae_exists_hasLimitingVelocity_annealedPathLaw_infinitePi` and
     `ProbabilityTheory.RWRE.ae_exists_hasLimitingVelocity_annealedPathLaw_of_iid`: annealed
     almost-sure existence of a limiting velocity `X_n / n → v` on trajectory space.

## Main declarations

- `ProbabilityTheory.RWRE.norm_le_one_of_hasLimitingVelocity`,
  `ProbabilityTheory.RWRE.not_exists_prob_infinitePi_pathwiseVelocity_zero`,
  `ProbabilityTheory.RWRE.consPath`,
  `ProbabilityTheory.RWRE.quenchedPathLaw_eq_sum_step`,
  `ProbabilityTheory.RWRE.deterministicVelocity_of_hasQuenchedVelocity_of_step_pos`,
  `ProbabilityTheory.RWRE.not_hasQuenchedVelocity_of_step_pos_of_two_annealed_velocities`
- `ProbabilityTheory.RWRE.holmesSalisbury_quenchedVelocity`,
  `ProbabilityTheory.RWRE.hasPathwiseLimitingVelocity_infinitePi_of_prob`,
  `ProbabilityTheory.RWRE.hasPathwiseLimitingVelocity_of_iid`,
  `ProbabilityTheory.RWRE.ae_exists_hasLimitingVelocity_annealedPathLaw_infinitePi`,
  `ProbabilityTheory.RWRE.ae_exists_hasLimitingVelocity_annealedPathLaw_of_iid`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Topology

namespace ProbabilityTheory.RWRE

/-! ### 1. Speed Bound, Boundary Guard, and One-Step Ergodic Rigidity (under standard Lean axioms)-/

/-- Every nearest-neighbor trajectory `x : ℕ → Site d` started at `x 0 = 0` that takes only unit
steps `x (k + 1) = x k + stepVec d (e k)` satisfies `‖v‖ ≤ 1` for any limiting velocity `v`. -/
theorem norm_le_one_of_hasLimitingVelocity {d : ℕ} {x : ℕ → Site d}
    {v : EuclideanSpace ℝ (Fin d)} (hx0 : x 0 = 0)
    (hstep : ∀ k : ℕ, ∃ e : Step d, x (k + 1) = x k + stepVec d e)
    (hv : HasLimitingVelocity x v) :
    ‖v‖ ≤ 1 := by
  have hdisp : ∀ n : ℕ, ‖latticeToEuclidean d (x n)‖ ≤ n := by
    intro n
    induction n with
    | zero => simp [hx0]
    | succ n ih =>
      obtain ⟨e, he⟩ := hstep n
      calc
        ‖latticeToEuclidean d (x (n + 1))‖
          = ‖latticeToEuclidean d (x n) + latticeToEuclidean d (stepVec d e)‖ := by
            rw [he, latticeToEuclidean_add]
        _ ≤ ‖latticeToEuclidean d (x n)‖ + ‖latticeToEuclidean d (stepVec d e)‖ :=
            norm_add_le _ _
        _ ≤ (n : ℝ) + 1 := by linarith [norm_latticeToEuclidean_stepVec d e]
        _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  refine le_of_tendsto (Filter.Tendsto.norm ((hasLimitingVelocity_iff _ _).mp hv)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_le_iff₀ hn_pos,
    mul_one]
  exact hdisp n

/-- Dimension-$0$ boundary guard: there is no probability measure `ν` on `LocalEnv 0`, showing that
`[NeZero d]` is automatic whenever a single-site probability law `ν` is inhabited. -/
theorem not_exists_prob_infinitePi_pathwiseVelocity_zero :
    ¬ ∃ ν : Measure (LocalEnv 0), IsProbabilityMeasure ν ∧
      HasPathwiseLimitingVelocity (Measure.infinitePi fun _ : Site 0 ↦ ν) := by
  rintro ⟨ν, hν, -⟩
  exact not_exists_isProbabilityMeasure_localEnv_zero ν hν

/-- Trajectory prepending an initial step `stepVec d e` from `0` to a shifted trajectory `y`. -/
def consPath {d : ℕ} (e : Step d) (y : ℕ → Site d) : ℕ → Site d
  | 0 => 0
  | k + 1 => stepVec d e + y k

/-- `consPath e` starts at the origin `0`. -/
@[simp] theorem consPath_zero {d : ℕ} (e : Step d) (y : ℕ → Site d) : consPath e y 0 = 0 := (rfl)

/-- At time `k + 1`, `consPath e y` equals `stepVec d e + y k`. -/
@[simp] theorem consPath_succ {d : ℕ} (e : Step d) (y : ℕ → Site d) (k : ℕ) :
    consPath e y (k + 1) = stepVec d e + y k := (rfl)

/-- Prepending a step via `consPath e` is measurable on path space. -/
@[fun_prop] theorem measurable_consPath {d : ℕ} (e : Step d) :
    Measurable (consPath e : (ℕ → Site d) → ℕ → Site d) := by
  have : MeasurableAdd₂ (Site d) := ⟨Measurable.of_discrete⟩
  refine measurable_pi_iff.2 fun n ↦ ?_
  cases n with
  | zero => exact measurable_const
  | succ k =>
    have hk : Measurable (fun y : ℕ → Site d ↦ y k) := measurable_pi_apply k
    exact hk.const_add (stepVec d e)

/-- Limiting velocity is invariant under prepending a single step `consPath e`. -/
theorem hasLimitingVelocity_of_consPath {d : ℕ} (e : Step d) {y : ℕ → Site d}
    {v : EuclideanSpace ℝ (Fin d)} (hy : HasLimitingVelocity (consPath e y) v) :
    HasLimitingVelocity y v := by
  rw [hasLimitingVelocity_iff] at hy ⊢
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ •
      latticeToEuclidean d (stepVec d e + y n)) atTop (𝓝 v) :=
    hy.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hscale : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_succ, mul_add, inv_mul_cancel₀ hn0, mul_one]
    simpa only [add_zero] using (tendsto_const_nhds.add hinv).congr' hev.symm
  have hmul := hscale.smul h1
  rw [one_smul] at hmul
  have herr : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • latticeToEuclidean d (stepVec d e)) atTop (𝓝 0) := by
    simpa only [zero_smul] using hinv.smul_const (latticeToEuclidean d (stepVec d e))
  have hsub := hmul.sub herr
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn1, mul_one, latticeToEuclidean_add, smul_add,
    add_sub_cancel_left]

/-- **One-step Markov decomposition of `quenchedPathLaw`**: conditioning on the first step `e` from
the origin decomposes `quenchedPathLaw ω` into shifted quenched path laws pushed forward along
`consPath e`. -/
theorem quenchedPathLaw_eq_sum_step {d : ℕ} (ω : Env d) :
    quenchedPathLaw ω = ∑ e : Step d, ((ω 0 : Measure (Step d)) {e}) •
      (quenchedPathLaw (coordShift (· + stepVec d e) ω)).map (consPath e) := by
  symm
  let M : Measure (ℕ → Site d) := ∑ e : Step d, ((ω 0 : Measure (Step d)) {e}) •
      (quenchedPathLaw (coordShift (· + stepVec d e) ω)).map (consPath e)
  have : IsProbabilityMeasure M := ⟨by
    simp only [M, sum_apply, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_consPath _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one, sum_measure_singleton, Finset.coe_univ]⟩
  have hlaw : HasLaw (fun x n ↦ x n) (quenchedPathLaw ω) M := by
    rw [quenchedPathLaw_def, TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (Measure.dirac (0 : Site d)) (rwreKernel ω) (fun n ↦ (measurable_pi_apply n).aemeasurable)]
    intro n w
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
      (fun k ↦ (measurable_pi_apply k).aemeasurable) w]
    simp only [M, sum_apply, smul_apply, smul_eq_mul]
    have hmeas_cyl (k : ℕ) (u : Fin (k + 1) → Site d) :
        MeasurableSet {x : ℕ → Site d | ∀ i : Fin (k + 1), x i.1 = u i} := by
      have hset : {x : ℕ → Site d | ∀ i : Fin (k + 1), x i.1 = u i} =
          ⋂ i : Fin (k + 1), (fun x : ℕ → Site d ↦ x i.1) ⁻¹' {u i} := by ext x; simp
      rw [hset]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton (u i))
    cases n with
    | zero =>
      have h0 : ∀ e : Step d, ((quenchedPathLaw (coordShift (· + stepVec d e) ω)).map (consPath e))
          {x : ℕ → Site d | ∀ i : Fin 1, x i.1 = w i} = Measure.dirac (0 : Site d) {w 0} := by
        intro e
        rw [Measure.map_apply (measurable_consPath e) (hmeas_cyl 0 w)]
        by_cases hw0 : w 0 = 0
        · have huniv : consPath e ⁻¹' {x : ℕ → Site d | ∀ i : Fin 1, x i.1 = w i} = Set.univ := by
            ext y; simp [Fin.forall_fin_one, consPath, hw0]
          rw [huniv, measure_univ, hw0]; simp
        · have hemp : consPath e ⁻¹' {x : ℕ → Site d | ∀ i : Fin 1, x i.1 = w i} = ∅ := by
            ext y; simp [Fin.forall_fin_one, consPath, Ne.symm hw0]
          rw [hemp, measure_empty, Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hw0))]
      simp_rw [h0, ← Finset.sum_mul, sum_measure_singleton, Finset.coe_univ, measure_univ,
        one_mul, Fin.prod_univ_zero, mul_one]
    | succ m =>
      by_cases hw0 : w 0 = 0
      · rw [Measure.dirac_apply_of_mem (Set.mem_singleton_iff.mpr hw0.symm), one_mul,
          Fin.prod_univ_succ, Fin.castSucc_zero, hw0, rwreKernel_apply_singleton, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [zero_add, Measure.map_apply (measurable_consPath e) (hmeas_cyl (m + 1) w)]
        let w' : Fin (m + 1) → Site d := fun j ↦ w j.succ - stepVec d e
        have hpre : consPath e ⁻¹' {x : ℕ → Site d | ∀ i : Fin (m + 2), x i.1 = w i} =
            {y : ℕ → Site d | ∀ j : Fin (m + 1), y j.1 = w' j} := by
          ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, w']
          refine ⟨fun h j ↦ eq_sub_of_add_eq' (h j.succ), fun h i ↦ ?_⟩
          refine Fin.cases hw0.symm (fun j ↦ ?_) i
          simp [consPath, h j]
        have hpref := quenchedPathLaw_prefixLaw_singleton (coordShift (· + stepVec d e) ω) m w'
        rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
          (fun k ↦ (measurable_pi_apply k).aemeasurable) w'] at hpref
        rw [hpre, hpref]
        have h1eq : Fin.succ (0 : Fin (m + 1)) = 1 := rfl
        rw [h1eq]
        by_cases hw1 : stepVec d e = w 1
        · simp only [hw1, ↓reduceIte]
          have hw'0 : w' 0 = 0 := by dsimp [w']; rw [← hw1, sub_self]
          rw [Measure.dirac_apply_of_mem (Set.mem_singleton_iff.mpr hw'0.symm), one_mul]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← stepLaw_apply_singleton_eq_rwreKernel, ← stepLaw_apply_singleton_eq_rwreKernel,
            coordShift_apply]
          dsimp [w']; rw [← hw1, sub_add_cancel]; congr 2; abel
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw1, zero_mul]
          have hw'0 : w' 0 ≠ 0 := fun h0 ↦ hw1 (eq_of_sub_eq_zero h0).symm
          rw [Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hw'0)),
            zero_mul, mul_zero]
      · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hw0)), zero_mul]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [Measure.map_apply (measurable_consPath e) (hmeas_cyl (m + 1) w)]
        have hemp : consPath e ⁻¹' {x : ℕ → Site d | ∀ i : Fin (m + 2), x i.1 = w i} = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; exact hw0 (h 0).symm
        rw [hemp, measure_empty, mul_zero]
  simpa using hlaw.map_eq

/-- **Ergodic rigidity of $\sigma(\omega)$-measurable quenched velocities**: if an i.i.d. product
environment law `Q = Measure.infinitePi (fun _ ↦ ν)` assigns positive probability `ν`-almost
everywhere to at least one step direction `e₀` (in particular, if `ν` is elliptic) and satisfies
`HasQuenchedVelocity Q` (i.e. the limiting velocity depends only on the environment `ω` and not on
the trajectory `x`), then `Q` automatically has a **deterministic** quenched and annealed limiting
velocity. -/
theorem deterministicVelocity_of_hasQuenchedVelocity_of_step_pos {d : ℕ}
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] (e₀ : Step d)
    (hpos : ∀ᵐ (μ : LocalEnv d) ∂ν, (μ : Measure (Step d)) {e₀} ≠ 0)
    (hQ : HasQuenchedVelocity (Measure.infinitePi fun _ : Site d ↦ ν)) :
    ∃ v : EuclideanSpace ℝ (Fin d),
      HasDeterministicQuenchedVelocity (Measure.infinitePi fun _ : Site d ↦ ν) v ∧
      HasDeterministicAnnealedVelocity (Measure.infinitePi fun _ : Site d ↦ ν) v := by
  let Q : Measure (Env d) := Measure.infinitePi fun _ : Site d ↦ ν
  let σ : Env d → Env d := coordShift (· + stepVec d e₀)
  have hσ_erg : Ergodic σ Q := by
    refine ergodic_coordShift_add_infinitePi ν (a := stepVec d e₀) fun n hn hzero ↦ ?_
    have hc := congrFun hzero e₀.1
    change n • stepVec d e₀ e₀.1 = 0 at hc
    rw [nsmul_eq_mul, stepVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc
    cases hb : e₀.2 <;> simp [hb] at hc <;> omega
  have hQ_pos : ∀ᵐ ω ∂Q, (ω 0 : Measure (Step d)) {e₀} ≠ 0 := by
    have hmap : Q.map (fun ω : Env d ↦ ω 0) = ν := Measure.infinitePi_map_eval _ 0
    have hm0 : AEMeasurable (fun ω : Env d ↦ ω 0) Q := (measurable_pi_apply 0).aemeasurable
    have hmeas : MeasurableSet {μ : LocalEnv d | (μ : Measure (Step d)) {e₀} ≠ 0} :=
      (((Measure.measurable_coe (measurableSet_singleton e₀)).comp measurable_subtype_coe)
        (measurableSet_singleton 0)).compl
    rw [← hmap] at hpos
    exact (ae_map_iff hm0 hmeas).mp hpos
  have hV : ∀ᵐ ω ∂Q, ∀ᵐ x ∂quenchedPathLaw ω, HasLimitingVelocity x (quenchedVelocity ω) :=
    (hasQuenchedVelocity_iff_ae_quenchedVelocity Q).mp hQ
  have hVσ := hσ_erg.toMeasurePreserving.quasiMeasurePreserving.ae hV
  have hinv : quenchedVelocity ∘ σ =ᵐ[Q] quenchedVelocity := by
    filter_upwards [hV, hVσ, hQ_pos] with ω hω hωσ hω_pos
    have hcompl_zero : quenchedPathLaw ω {x | ¬ HasLimitingVelocity x (quenchedVelocity ω)} = 0 :=
      ae_iff.mp hω
    rw [quenchedPathLaw_eq_sum_step ω, sum_apply, Finset.sum_eq_zero_iff] at hcompl_zero
    have he₀ := hcompl_zero e₀ (Finset.mem_univ e₀)
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at he₀
    have hmap_zero := he₀.resolve_left hω_pos
    have hms : MeasurableSet {x : ℕ → Site d | ¬ HasLimitingVelocity x (quenchedVelocity ω)} :=
      (measurableSet_hasLimitingVelocity _).compl
    rw [Measure.map_apply (measurable_consPath e₀) hms] at hmap_zero
    have hae_cons : ∀ᵐ y ∂quenchedPathLaw (σ ω),
        HasLimitingVelocity (consPath e₀ y) (quenchedVelocity ω) :=
      ae_iff.mpr hmap_zero
    have hae_y : ∀ᵐ y ∂quenchedPathLaw (σ ω), HasLimitingVelocity y (quenchedVelocity ω) :=
      hae_cons.mono fun _ hy ↦ hasLimitingVelocity_of_consPath e₀ hy
    exact quenchedVelocity_eq_of_ae_hasLimitingVelocity hae_y
  obtain ⟨v, hv⟩ :=
    hσ_erg.ae_eq_const_of_ae_eq_comp_ae measurable_quenchedVelocity.aestronglyMeasurable hinv
  have hdet : HasDeterministicQuenchedVelocity Q v := by
    rw [hasDeterministicQuenchedVelocity_iff]
    filter_upwards [hV, hv] with ω hω hωv
    dsimp [Function.const] at hωv
    rwa [← hωv]
  exact ⟨v, hdet, (hasDeterministicAnnealedVelocity_iff_quenched Q v).mpr hdet⟩

/-- **Incompatibility of $\sigma(\omega)$-measurable `HasQuenchedVelocity` with multi-point annealed
velocity support**: if `ν`-almost every local environment assigns positive mass to at least one step
`e₀` and two distinct vectors `v₁ ≠ v₂` both occur as trajectory limiting velocities with nonzero
annealed probability, then `HasQuenchedVelocity (Measure.infinitePi fun _ ↦ ν)` is false. -/
theorem not_hasQuenchedVelocity_of_step_pos_of_two_annealed_velocities {d : ℕ}
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] (e₀ : Step d)
    (hpos : ∀ᵐ (μ : LocalEnv d) ∂ν, (μ : Measure (Step d)) {e₀} ≠ 0)
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (hne : v₁ ≠ v₂)
    (hv₁ : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | HasLimitingVelocity x v₁} ≠ 0)
    (hv₂ : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | HasLimitingVelocity x v₂} ≠ 0) :
    ¬ HasQuenchedVelocity (Measure.infinitePi fun _ : Site d ↦ ν) := by
  intro hQ
  obtain ⟨v, -, hdet⟩ := deterministicVelocity_of_hasQuenchedVelocity_of_step_pos ν e₀ hpos hQ
  rw [hasDeterministicAnnealedVelocity_iff] at hdet
  by_cases hvv₁ : v = v₁
  · subst hvv₁
    have hnot : ∀ᵐ x ∂annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν),
        ¬ HasLimitingVelocity x v₂ :=
      hdet.mono fun _ hx₁ hx₂ ↦ hne (hx₁.unique hx₂)
    exact hv₂ (by simpa only [Classical.not_not] using ae_iff.mp hnot)
  · have hnot : ∀ᵐ x ∂annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν),
        ¬ HasLimitingVelocity x v₁ :=
      hdet.mono fun _ hx hx₁ ↦ hvv₁ (hx.unique hx₁)
    exact hv₁ (by simpa only [Classical.not_not] using ae_iff.mp hnot)

/-! ### 2. Holmes–Salisbury Pathwise Velocity Existence -/

private theorem measurable_coord_div {d : ℕ} (i : Fin d) (n : ℕ) :
    Measurable fun x : ℕ → Site d ↦ (n : ℝ)⁻¹ * (x n i : ℝ) :=
  ((Measurable.of_discrete (f := fun z : Site d ↦ (z i : ℝ))).comp
    (measurable_pi_apply n)).const_mul _

private theorem measurableSet_tendsto_coord_div {d : ℕ} (i : Fin d) (v : ℝ) :
    MeasurableSet
      {x : ℕ → Site d | Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 v)} := by
  have hset :
      {x : ℕ → Site d | Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 v)} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
          {x : ℕ → Site d | dist ((n : ℝ)⁻¹ * (x n i : ℝ)) v < ((k : ℝ) + 1)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.tendsto_atTop, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn ↦ (hN n hn).trans (by simpa only [one_div] using hk)⟩
  rw [hset]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact ((continuous_id.dist continuous_const).measurable.comp
    (measurable_coord_div i n)) measurableSet_Iio

private theorem measurableSet_eventually_coord_div_le {d : ℕ} (i : Fin d) (ε : ℝ) :
    MeasurableSet {x : ℕ → Site d | ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (x n i : ℝ) ≤ ε} := by
  have hset : {x : ℕ → Site d | ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (x n i : ℝ) ≤ ε} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {x : ℕ → Site d | (n : ℝ)⁻¹ * (x n i : ℝ) ≤ ε} := by
    ext x; simp [Filter.eventually_atTop]
  rw [hset]
  refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ ?_
  exact (measurable_coord_div i n) measurableSet_Iic

private theorem ae_exists_coord_velocity {d : ℕ} [NeZero d] (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν),
      ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 c) := by
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let P := annealedPathLaw Q
  obtain ⟨v_pos, -, hv_pos⟩ := exists_velocity_on_coordTransient i ν
  have hub_pos : ∀ᵐ x ∂P, ∀ k : ℕ, ¬ Tendsto (fun n : ℕ ↦ x n i) atTop atTop →
      ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (x n i : ℝ) ≤ ((k : ℝ) + 1)⁻¹ :=
    ae_all_iff.mpr fun k ↦ ae_eventually_coord_div_le_of_not_tendsto_atTop i ν (by positivity)
  let ν' : Measure (LocalEnv d) := ν.map (flipLocalEnv i)
  have : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_flipLocalEnv i).aemeasurable).mpr
      inferInstance
  have hmap_flip : P.map (flipPath i) = annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν') :=
    map_flipPath_annealedPathLaw_infinitePi i ν
  obtain ⟨v_neg, -, hv_neg_map⟩ := exists_velocity_on_coordTransient i ν'
  have hmeas_tr_imp : MeasurableSet {y : ℕ → Site d | Tendsto (fun n : ℕ ↦ y n i) atTop atTop →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (y n i : ℝ)) atTop (𝓝 v_neg)} := by
    have heq : {y : ℕ → Site d | Tendsto (fun n : ℕ ↦ y n i) atTop atTop →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (y n i : ℝ)) atTop (𝓝 v_neg)} =
        {y | Tendsto (fun n : ℕ ↦ y n i) atTop atTop}ᶜ ∪
          {y | Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (y n i : ℝ)) atTop (𝓝 v_neg)} := by
      ext y; simp [imp_iff_not_or]
    rw [heq]
    exact (measurableSet_coordTransient i).compl.union (measurableSet_tendsto_coord_div i v_neg)
  rw [← hmap_flip] at hv_neg_map
  have hv_neg := (ae_map_iff (measurable_flipPath i).aemeasurable hmeas_tr_imp).mp hv_neg_map
  have hub_neg : ∀ᵐ x ∂P, ∀ k : ℕ, ¬ Tendsto (fun n : ℕ ↦ flipPath i x n i) atTop atTop →
      ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (flipPath i x n i : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hub_map := ae_eventually_coord_div_le_of_not_tendsto_atTop i ν'
      (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
    rw [← hmap_flip] at hub_map
    have hmeas_ub : MeasurableSet {y : ℕ → Site d | ¬ Tendsto (fun n : ℕ ↦ y n i) atTop atTop →
        ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (y n i : ℝ) ≤ ((k : ℝ) + 1)⁻¹} := by
      have heq : {y : ℕ → Site d | ¬ Tendsto (fun n : ℕ ↦ y n i) atTop atTop →
            ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (y n i : ℝ) ≤ ((k : ℝ) + 1)⁻¹} =
          {y | Tendsto (fun n : ℕ ↦ y n i) atTop atTop} ∪
            {y | ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * (y n i : ℝ) ≤ ((k : ℝ) + 1)⁻¹} := by
        ext y; simp [imp_iff_not_or]
      rw [heq]
      exact (measurableSet_coordTransient i).union (measurableSet_eventually_coord_div_le i _)
    exact (ae_map_iff (measurable_flipPath i).aemeasurable hmeas_ub).mp hub_map
  filter_upwards [hv_pos, hub_pos, hv_neg, hub_neg] with x hvp hubp hvn hubn
  by_cases htr_pos : Tendsto (fun n : ℕ ↦ x n i) atTop atTop
  · exact ⟨v_pos, hvp htr_pos⟩
  · by_cases htr_neg : Tendsto (fun n : ℕ ↦ flipPath i x n i) atTop atTop
    · exact ⟨-v_neg, (hvn htr_neg).neg.congr fun n ↦ by simp⟩
    · refine ⟨0, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hk_inv : ((k : ℝ) + 1)⁻¹ < ε := by simpa only [one_div] using hk
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hubp k htr_pos).and (hubn k htr_neg))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hN n hn
      simp only [flipPath_apply_self, Int.cast_neg, mul_neg] at h2
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, h1⟩) hk_inv

/-- **Holmes–Salisbury Limiting Velocity Theorem** (Holmes and Salisbury, *Canad. J. Math.* 66(5),
2014, pp. 1050–1077): for every dimension $d \ge 1$ and every single-site probability
measure $\nu$ on local nearest-neighbor transition laws `LocalEnv d`, the i.i.d. product environment
law $Q = \nu^{\otimes \mathbb{Z}^d}$ satisfies `HasPathwiseLimitingVelocity`: for $Q$-almost every
environment $\omega$ and $P^\omega$-almost every trajectory $x$, there exists a (possibly
trajectory- and environment-dependent) vector $v \in \mathbb{R}^d$ such that $n^{-1} X_n \to v$.

Crucially, no ellipticity or irreducibility condition on $\nu$ is required: for each coordinate
axis $i$, combining the Sznitman–Zerner half-space renewal strong law on $\{X_n \cdot e_i \to
+\infty\}$, Zerner's multiscale visit-diameter upper bound on $\{\neg(X_n \cdot e_i \to +\infty)\}$,
and lattice reflection equivariance yields almost-sure convergence of $(X_n \cdot e_i) / n$. -/
theorem holmesSalisbury_quenchedVelocity (d : ℕ) [NeZero d]
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] :
    HasPathwiseLimitingVelocity (Measure.infinitePi fun _ : Site d ↦ ν) := by
  rw [hasPathwiseLimitingVelocity_iff_annealed]
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ ae_exists_coord_velocity i ν] with x hx
  choose c hc using hx
  refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm c, ?_⟩
  rw [hasLimitingVelocity_iff]
  have hpi : Tendsto (fun n : ℕ ↦ fun i : Fin d ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 c) :=
    tendsto_pi_nhds.mpr hc
  exact (((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto c).comp hpi).congr fun n ↦ by
    ext i; simp

/-! ### 3. Product, Abstract I.I.D., and Annealed Corollaries -/

/-- Pathwise limiting velocity existence for any probability law `ν` on `LocalEnv d`, automatically
deducing `NeZero d` from `[IsProbabilityMeasure ν]`. -/
theorem hasPathwiseLimitingVelocity_infinitePi_of_prob {d : ℕ}
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] :
    HasPathwiseLimitingVelocity (Measure.infinitePi fun _ : Site d ↦ ν) := by
  have : NeZero d := neZero_of_measure_localEnv ν
  exact holmesSalisbury_quenchedVelocity d ν

/-- Pathwise limiting velocity existence for any i.i.d. random environment
`ω : Site d → Ω → LocalEnv d` defined on an abstract probability space `(Ω, P)`. -/
theorem hasPathwiseLimitingVelocity_of_iid {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : Site d → Ω → LocalEnv d}
    (hindep : iIndepFun ω P) (hident : ∀ x : Site d, IdentDistrib (ω x) (ω 0) P P) :
    HasPathwiseLimitingVelocity (P.map fun s x ↦ ω x s) := by
  have haemeas : ∀ x : Site d, AEMeasurable (ω x) P := fun x ↦ (hident x).aemeasurable_fst
  have hlaw : P.map (fun s x ↦ ω x s) = Measure.infinitePi (fun _ : Site d ↦ P.map (ω 0)) := by
    rw [hindep.map_fun_eq_infinitePi_map₀' haemeas]
    exact congrArg Measure.infinitePi (funext fun x ↦ (hident x).map_eq)
  rw [hlaw]
  have : IsProbabilityMeasure (P.map (ω 0)) :=
    (Measure.isProbabilityMeasure_map_iff (haemeas 0)).mpr inferInstance
  exact hasPathwiseLimitingVelocity_infinitePi_of_prob (P.map (ω 0))

/-- Annealed path-space consequence of `holmesSalisbury_quenchedVelocity`: under the annealed path
law of any i.i.d. product environment `Measure.infinitePi (fun _ ↦ ν)`, almost every trajectory
admits a limiting velocity in `EuclideanSpace ℝ (Fin d)`. -/
theorem ae_exists_hasLimitingVelocity_annealedPathLaw_infinitePi {d : ℕ}
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν),
      ∃ v : EuclideanSpace ℝ (Fin d), HasLimitingVelocity x v :=
  (hasPathwiseLimitingVelocity_iff_annealed _).mp (hasPathwiseLimitingVelocity_infinitePi_of_prob ν)

/-- Annealed path-space consequence of `hasPathwiseLimitingVelocity_of_iid` for an i.i.d. random
environment `ω : Site d → Ω → LocalEnv d` on `(Ω, P)`. -/
theorem ae_exists_hasLimitingVelocity_annealedPathLaw_of_iid {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ω : Site d → Ω → LocalEnv d}
    (hindep : iIndepFun ω P) (hident : ∀ x : Site d, IdentDistrib (ω x) (ω 0) P P) :
    ∀ᵐ x ∂annealedPathLaw (P.map fun s x ↦ ω x s),
      ∃ v : EuclideanSpace ℝ (Fin d), HasLimitingVelocity x v :=
  (hasPathwiseLimitingVelocity_iff_annealed _).mp (hasPathwiseLimitingVelocity_of_iid hindep hident)

end ProbabilityTheory.RWRE

end

end
