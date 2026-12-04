module

public import PaperLib.Probability.StatisticalMechanics.PottsSpinGlass.Defs

import PaperLib.Probability.StatisticalMechanics.PottsSpinGlass.ThermodynamicLimit
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Potts Spin Glass Ground-State Energy Limits and Greedy Lower Bound

Zero-temperature (ground-state) thermodynamic limit theorems, state-count monotonicity, and the
sequential greedy ground-state lower bound at $\kappa = 2$ for the mean-field $\kappa$-state Potts
spin glass:

1. **Variational ground-state limits**
   (`ProbabilityTheory.exists_limit_pottsGroundStateEnergy`,
   `ProbabilityTheory.exists_limit_balancedPottsGroundStateEnergy`): existence of the
   thermodynamic limits of both the unconstrained ground-state energy density
   `pottsGroundStateEnergy N κ` as $N \to \infty$ and the balanced ground-state energy density
   `balancedPottsGroundStateEnergy m κ` as $m \to \infty$, characterized variationally as
   $\inf_{\beta > 0} \beta^{-1} F(\beta)$ from the finite-temperature free-energy limits.
2. **State-count monotonicity** (`ProbabilityTheory.pottsGroundStateEnergy_mono`): monotonicity of
   the finite-$N$ quenched ground-state energy density in the number of spin states $\kappa$.
3. **Sequential greedy lower bound at $\kappa = 2$**
   (`ProbabilityTheory.two_div_three_sqrt_pi_le_limit_pottsGroundStateEnergy_two`): recursive
   sign-alignment construction yielding the asymptotic lower bound $\frac{2}{3\sqrt{\pi}}$ on the
   $2$-state Potts ground-state energy limit.

## Main declarations (`namespace ProbabilityTheory`)

- `exists_limit_pottsGroundStateEnergy`
- `exists_limit_balancedPottsGroundStateEnergy`
- `pottsGroundStateEnergy_mono`
- `two_div_three_sqrt_pi_le_limit_pottsGroundStateEnergy_two`

Zero-temperature variational limits from quenched free-energy limits and the sequential greedy
ground-state lower bound for Sherrington–Kirkpatrick and $2$-state Potts spin glasses following
D. Panchenko, *The Sherrington–Kirkpatrick Model* (Springer, 2013) and J.-C. Mourrat, *Free energy
upper bounds for Potts spin glasses* (sequential greedy construction for Sherrington–Kirkpatrick
and $2$-state Potts spin glasses), with companion exposition:
- `\label{potts-gse:sec-overview}`: section overview.
- `\label{potts-gse:thm-variational-limits}`: `exists_limit_pottsGroundStateEnergy`,
  `exists_limit_balancedPottsGroundStateEnergy`.
- `\label{potts-gse:prop-monotonicity}`: `pottsGroundStateEnergy_mono`.
- `\label{potts-gse:thm-greedy-lower-bound}`:
  `two_div_three_sqrt_pi_le_limit_pottsGroundStateEnergy_two`.
-/

public section

open Filter Finset MeasureTheory PaperLib.ProbabilityTheory Real Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### Variational Ground-State Limits from Free-Energy Limits -/

section VariationalLimits

private lemma pottsFreeEnergyOn_nonneg {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (hs : S.Nonempty) (β : ℝ) : 0 ≤ pottsFreeEnergyOn S pottsHamiltonian β := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pottsFreeEnergyOn_def]
  · obtain ⟨σ₀, hσ₀⟩ := hs
    have hint_Z : Integrable (fun g ↦ Real.log (pottsPartitionOn S pottsHamiltonian β g))
        (skCouplingMeasure N) :=
      integrable_log_pottsPartitionOn S pottsHamiltonian
        (fun (σ : Fin N → Fin κ) (p : Fin N × Fin N) ↦
          (Real.sqrt (N : ℝ))⁻¹ * (if σ p.1 = σ p.2 then 1 else 0))
        (fun g σ ↦ by
          rw [pottsHamiltonian_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring) β
    have hmono : ∫ g, β * pottsHamiltonian g σ₀ ∂skCouplingMeasure N ≤
        ∫ g, Real.log (pottsPartitionOn S pottsHamiltonian β g) ∂skCouplingMeasure N :=
      integral_mono ((integrable_pottsHamiltonian σ₀).const_mul β) hint_Z fun g ↦ by
        rw [pottsPartitionOn_def]
        exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
          (Finset.single_le_sum (f := fun σ ↦ Real.exp (β * pottsHamiltonian g σ))
            (fun _ _ ↦ (Real.exp_pos _).le) hσ₀))
    rw [integral_const_mul, integral_pottsHamiltonian, mul_zero] at hmono
    rw [pottsFreeEnergyOn_def]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) hmono

private lemma tendsto_pottsGroundStateEnergyOn_sInf {κ : ℕ} [NeZero κ]
    (N_of : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ k → 0 < N_of k)
    (S : ∀ k : ℕ, Finset (Fin (N_of k) → Fin κ)) (hs : ∀ k : ℕ, (S k).Nonempty)
    (hcard : ∀ k : ℕ, (S k).card ≤ κ ^ N_of k) (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, 0 < β →
      Filter.Tendsto (fun k ↦ pottsFreeEnergyOn (S k) pottsHamiltonian β)
        Filter.atTop (nhds (F β))) :
    Filter.Tendsto (fun k ↦ pottsGroundStateEnergyOn (S k) (hs k) pottsHamiltonian)
      Filter.atTop (nhds (sInf (Set.range fun β : {β : ℝ // 0 < β} ↦ β.1⁻¹ * F β.1))) := by
  let E : {β : ℝ // 0 < β} → ℝ := fun β ↦ β.1⁻¹ * F β.1
  let G : ℝ := sInf (Set.range E)
  have hκ_pos : 0 < κ := NeZero.pos κ
  have hbdd : BddBelow (Set.range E) := ⟨0, by
    rintro _ ⟨β, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr β.2.le) (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (hF β.1 β.2) fun k ↦ pottsFreeEnergyOn_nonneg (S k) (hs k) β.1)⟩
  have hne : (Set.range E).Nonempty := ⟨E ⟨1, one_pos⟩, ⟨1, one_pos⟩, rfl⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨y₀, ⟨β₀, rfl⟩, hβ₀_lt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right G (half_pos hε))
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp ((hF β₀.1 β₀.2).const_mul β₀.1⁻¹)
    (ε / 2) (half_pos hε)
  let β₁ : ℝ := 2 * (Real.log κ + 1) / ε
  have hlogκ_nn : 0 ≤ Real.log κ := Real.log_nonneg (Nat.one_le_cast.mpr hκ_pos)
  have hβ₁_pos : 0 < β₁ := by dsimp [β₁]; positivity
  have hlogκ_div : Real.log κ / β₁ < ε / 2 := by
    have heq : Real.log κ / β₁ = (Real.log κ / (Real.log κ + 1)) * (ε / 2) := by
      dsimp [β₁]; field_simp [hε.ne', (by positivity : (Real.log κ + 1) ≠ 0)]
    have hlt1 : Real.log κ / (Real.log κ + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    rw [heq]; nlinarith [half_pos hε]
  have hG_le : G ≤ E ⟨β₁, hβ₁_pos⟩ := csInf_le hbdd ⟨⟨β₁, hβ₁_pos⟩, rfl⟩
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp ((hF β₁ hβ₁_pos).const_mul β₁⁻¹)
    (ε / 2) (half_pos hε)
  refine ⟨max (max K₁ K₂) 1, fun k hk ↦ ?_⟩
  have hk_pos : 0 < N_of k := hN_pos k ((le_max_right _ _).trans hk)
  have hk_real : (0 : ℝ) < N_of k := Nat.cast_pos.mpr hk_pos
  have hup : pottsGroundStateEnergyOn (S k) (hs k) pottsHamiltonian < G + ε := by
    have hdist := hK₁ k ((le_max_left K₁ K₂).trans ((le_max_left _ _).trans hk))
    rw [Real.dist_eq, abs_lt] at hdist
    have hsand := pottsGroundStateEnergyOn_le_div_freeEnergyOn hk_pos (S k) (hs k)
      pottsHamiltonian (fun σ _ ↦ integrable_pottsHamiltonian σ) β₀.2
    rw [div_eq_inv_mul] at hsand; linarith
  have hlow : G - ε < pottsGroundStateEnergyOn (S k) (hs k) pottsHamiltonian := by
    have hdist := hK₂ k ((le_max_right K₁ K₂).trans ((le_max_left _ _).trans hk))
    rw [Real.dist_eq, abs_lt] at hdist
    have hsand := div_freeEnergyOn_le_pottsGroundStateEnergyOn_add hk_pos (S k) (hs k)
      pottsHamiltonian (fun σ _ ↦ integrable_pottsHamiltonian σ) hβ₁_pos
    have hcard_pos : (0 : ℝ) < (S k).card := Nat.cast_pos.mpr (hs k).card_pos
    have hlog_le : Real.log ((S k).card : ℝ) ≤ (N_of k : ℝ) * Real.log κ :=
      (Real.log_le_log hcard_pos (by exact_mod_cast hcard k)).trans_eq
        (Real.log_pow (κ : ℝ) (N_of k))
    have hterm_le : Real.log ((S k).card : ℝ) / ((N_of k : ℝ) * β₁) ≤ Real.log κ / β₁ :=
      (div_le_div_of_nonneg_right hlog_le (by positivity)).trans_eq
        (by field_simp [hk_real.ne', hβ₁_pos.ne'])
    rw [div_eq_inv_mul] at hsand; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_pottsGroundStateEnergy_of_tendsto_freeEnergy (κ : ℕ) [NeZero κ]
    (F : ℝ → ℝ) (hF : ∀ β : ℝ, 0 < β →
      Filter.Tendsto (fun N : ℕ ↦ pottsFreeEnergy N κ β) Filter.atTop (nhds (F β))) :
    Filter.Tendsto (fun N : ℕ ↦ pottsGroundStateEnergy N κ) Filter.atTop
      (nhds (sInf (Set.range fun β : {β : ℝ // 0 < β} ↦ β.1⁻¹ * F β.1))) := by
  simpa only [pottsGroundStateEnergy_def] using tendsto_pottsGroundStateEnergyOn_sInf
    (fun N ↦ N) (fun k hk ↦ hk) (fun N ↦ (Finset.univ : Finset (Fin N → Fin κ)))
    (fun _ ↦ Finset.univ_nonempty) (fun N ↦ by simp) F
    (fun β hβ ↦ by simpa only [pottsFreeEnergy_eq_pottsFreeEnergyOn] using hF β hβ)

private lemma tendsto_balancedPottsGroundStateEnergy_of_tendsto_freeEnergy (κ : ℕ) [NeZero κ]
    (F : ℝ → ℝ) (hF : ∀ β : ℝ, 0 < β →
      Filter.Tendsto (fun m : ℕ ↦ balancedPottsFreeEnergy (m * κ) κ β)
        Filter.atTop (nhds (F β))) :
    Filter.Tendsto (fun m : ℕ ↦ balancedPottsGroundStateEnergy m κ) Filter.atTop
      (nhds (sInf (Set.range fun β : {β : ℝ // 0 < β} ↦ β.1⁻¹ * F β.1))) := by
  simpa only [balancedPottsGroundStateEnergy_def] using tendsto_pottsGroundStateEnergyOn_sInf
    (fun m ↦ m * κ) (fun m hm ↦ Nat.mul_pos hm (NeZero.pos κ))
    (fun m ↦ pottsBalancedConfigs (m * κ) κ)
    (fun m ↦ nonempty_pottsBalancedConfigs_mul m (NeZero.pos κ))
    (fun m ↦ (Finset.card_le_univ _).trans_eq (by simp)) F
    (fun β hβ ↦ by simpa only [balancedPottsFreeEnergy_def] using hF β hβ)

/-- For every positive number of states `κ` (`[NeZero κ]`), the unconstrained quenched ground-state
energy density `pottsGroundStateEnergy N κ` converges as `N → ∞` to a finite thermodynamic limit. -/
theorem exists_limit_pottsGroundStateEnergy (κ : ℕ) [NeZero κ] :
    ∃ G : ℝ, Filter.Tendsto (fun N : ℕ ↦ pottsGroundStateEnergy N κ) Filter.atTop (nhds G) :=
  ⟨_, tendsto_pottsGroundStateEnergy_of_tendsto_freeEnergy κ
    (fun β ↦ (exists_limit_pottsFreeEnergy (NeZero.pos κ) β).choose)
    (fun β _ ↦ (exists_limit_pottsFreeEnergy (NeZero.pos κ) β).choose_spec)⟩

/-- For every positive number of states `κ` (`[NeZero κ]`), the balanced-sector quenched
ground-state energy density `balancedPottsGroundStateEnergy m κ` along system sizes `m * κ`
converges as `m → ∞` to a finite thermodynamic limit. -/
theorem exists_limit_balancedPottsGroundStateEnergy (κ : ℕ) [NeZero κ] :
    ∃ G : ℝ,
      Filter.Tendsto (fun m : ℕ ↦ balancedPottsGroundStateEnergy m κ) Filter.atTop (nhds G) :=
  ⟨_, tendsto_balancedPottsGroundStateEnergy_of_tendsto_freeEnergy κ
    (fun β ↦ (exists_limit_balancedPottsFreeEnergy (NeZero.pos κ) β).choose)
    (fun β _ ↦ (exists_limit_balancedPottsFreeEnergy (NeZero.pos κ) β).choose_spec)⟩

end VariationalLimits

/-! ### State-Count Monotonicity -/

section StateCountMonotonicity

/-- Monotonicity of the finite-`N` quenched ground-state energy density in the number of spin
states: for every `N : ℕ` and positive state counts `κ₁ ≤ κ₂`,
`pottsGroundStateEnergy N κ₁ ≤ pottsGroundStateEnergy N κ₂`. -/
theorem pottsGroundStateEnergy_mono (N : ℕ) {κ₁ κ₂ : ℕ} [NeZero κ₁] [NeZero κ₂] (hκ : κ₁ ≤ κ₂) :
    pottsGroundStateEnergy N κ₁ ≤ pottsGroundStateEnergy N κ₂ := by
  let ι : (Fin N → Fin κ₁) → (Fin N → Fin κ₂) := fun σ i ↦ Fin.castLE hκ (σ i)
  have hsup : ∀ g : Fin N × Fin N → ℝ,
      (Finset.univ : Finset (Fin N → Fin κ₁)).sup' Finset.univ_nonempty (pottsHamiltonian g) ≤
      (Finset.univ : Finset (Fin N → Fin κ₂)).sup' Finset.univ_nonempty (pottsHamiltonian g) :=
    fun g ↦ Finset.sup'_le Finset.univ_nonempty _ fun σ _ ↦ by
      have hH : pottsHamiltonian g (ι σ) = pottsHamiltonian g σ := by
        simp only [pottsHamiltonian_def, ι, Fin.castLE_inj]
      rw [← hH]; exact Finset.le_sup' (pottsHamiltonian g) (Finset.mem_univ (ι σ))
  rw [pottsGroundStateEnergy_def, pottsGroundStateEnergy_def, pottsGroundStateEnergyOn_def,
    pottsGroundStateEnergyOn_def]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_sup'_pottsHamiltonian _ _)
    (integrable_sup'_pottsHamiltonian _ _) hsup) (inv_nonneg.mpr (Nat.cast_nonneg N))

end StateCountMonotonicity

/-! ### Sequential Greedy Lower Bound at $\kappa = 2$ -/

section GreedyLowerBound

private lemma integral_abs_linearField {α : Type*} [Fintype α] (w : α → ℝ) :
    ∫ g : α → ℝ, |∑ q : α, w q * g q| ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1) =
      Real.sqrt (2 * (∑ q : α, w q ^ 2) / Real.pi) := by
  classical
  let μ₀ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  let hmp (q : α) := measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) q
  have hind : iIndepFun (fun (q : α) (g : α → ℝ) ↦ g q) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord (q : α) : HasGaussianLaw (fun g : α → ℝ ↦ g q) μ₀ := by
    refine ⟨(hmp q).measurable.aemeasurable, ?_⟩
    change IsGaussian (μ₀.map (Function.eval q))
    rw [(hmp q).map_eq]; infer_instance
  let L : (α → ℝ) →L[ℝ] ℝ :=
    { toFun := fun g ↦ ∑ q : α, w q * g q
      map_add' := fun g₁ g₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by simp [Finset.mul_sum, mul_left_comm]
      cont := continuous_finsetSum Finset.univ fun q _ ↦
        continuous_const.mul (continuous_apply q) }
  have hgauss : HasGaussianLaw (fun g : α → ℝ ↦ L g) μ₀ := (hind.hasGaussianLaw hcoord).map_fun L
  have hmeas_eval (q : α) : Integrable (fun g : α → ℝ ↦ g q) μ₀ :=
    (hmp q).integrable_comp_of_integrable ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  have hmean : μ₀[fun g : α → ℝ ↦ L g] = 0 := by
    change ∫ g : α → ℝ, ∑ q : α, w q * g q ∂μ₀ = 0
    rw [integral_finsetSum Finset.univ fun q _ ↦ (hmeas_eval q).const_mul (w q)]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [integral_const_mul]
    have h0 : ∫ g : α → ℝ, g q ∂μ₀ = ∫ x : ℝ, x ∂(μ₀.map (Function.eval q)) :=
      (integral_map (hmp q).measurable.aemeasurable
        (continuous_id.aestronglyMeasurable : AEStronglyMeasurable id _)).symm
    rw [h0, (hmp q).map_eq, integral_id_gaussianReal, mul_zero]
  have hmem (q : α) : MemLp (fun g : α → ℝ ↦ g q) 2 μ₀ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (hmp q)
  have hcov (q r : α) : cov[fun g : α → ℝ ↦ g q, fun g : α → ℝ ↦ g r; μ₀] =
      if q = r then 1 else 0 := by
    by_cases hqr : q = r
    · subst hqr; simp only [↓reduceIte, covariance_self (hmem q).aemeasurable]
      have hv := variance_map (μ := μ₀) aemeasurable_id (hmp q).measurable.aemeasurable
      change Var[id; μ₀.map (Function.eval q)] = Var[fun g : α → ℝ ↦ g q; μ₀] at hv
      rw [← hv, (hmp q).map_eq, variance_id_gaussianReal, NNReal.coe_one]
    · simp only [hqr, ↓reduceIte]
      exact (hind.indepFun hqr).covariance_eq_zero (hmem q) (hmem r)
  have hvar : Var[fun g : α → ℝ ↦ L g; μ₀] = ∑ q : α, w q ^ 2 := by
    change Var[fun g : α → ℝ ↦ ∑ q : α, w q * g q; μ₀] = _
    rw [variance_fun_sum fun q ↦ (hmem q).const_mul (w q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single q (fun r _ hrq ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, hcov q r,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hrq)), mul_zero, mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ q) hm), covariance_const_mul_left,
      covariance_const_mul_right, hcov q q, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    ring
  let v : ℝ≥0 := ⟨∑ q : α, w q ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  have hmap : μ₀.map (fun g : α → ℝ ↦ L g) = gaussianReal 0 v := by
    have hm := hgauss.map_eq_gaussianReal
    rw [hmean, hvar] at hm
    refine hm.trans (congrArg (gaussianReal 0) (NNReal.eq ?_))
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; rfl
  have hint_map : ∫ g : α → ℝ, |L g| ∂μ₀ = ∫ x : ℝ, |x| ∂(μ₀.map (fun g : α → ℝ ↦ L g)) :=
    (integral_map L.continuous.aemeasurable continuous_abs.aestronglyMeasurable).symm
  change ∫ g : α → ℝ, |L g| ∂μ₀ = _
  rw [hint_map, hmap, TauCeti.Probability.integral_abs_gaussianReal]; rfl

private noncomputable def greedyColorsPrefix (N : ℕ) (g : Fin N × Fin N → ℝ) :
    (k : ℕ) → Fin k → Fin 2
  | 0 => Fin.elim0
  | k + 1 =>
    let prev := greedyColorsPrefix N g k
    let next : Fin 2 :=
      if hk : k < N then
        let field := ∑ j : Fin k,
          (g (⟨k, hk⟩, ⟨j.1, lt_trans j.2 hk⟩) + g (⟨j.1, lt_trans j.2 hk⟩, ⟨k, hk⟩)) *
            (if prev j = 0 then (1 : ℝ) else -1)
        if 0 ≤ field then 0 else 1
      else 0
    Fin.snoc prev next

private lemma greedyColorsPrefix_castSucc (N : ℕ) (g : Fin N × Fin N → ℝ)
    (k : ℕ) (i : Fin k) :
    greedyColorsPrefix N g (k + 1) i.castSucc = greedyColorsPrefix N g k i := by
  simp [greedyColorsPrefix, Fin.snoc_castSucc]

private lemma greedyColorsPrefix_castLE (N : ℕ) (g : Fin N × Fin N → ℝ) :
    ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin k₁),
      greedyColorsPrefix N g k₂ (Fin.castLE hk i) = greedyColorsPrefix N g k₁ i
  | k₁, 0, hk, i => by obtain rfl : k₁ = 0 := Nat.le_zero.mp hk; exact i.elim0
  | k₁, k₂ + 1, hk, i => by
    rcases hk.eq_or_lt with rfl | hlt
    · simp
    · have hk12 : k₁ ≤ k₂ := Nat.lt_succ_iff.mp hlt
      have heq : Fin.castLE hk i = (Fin.castLE hk12 i).castSucc := by ext; rfl
      rw [heq, greedyColorsPrefix_castSucc, greedyColorsPrefix_castLE N g hk12 i]

private lemma greedyColorsPrefix_last (N : ℕ) (g : Fin N × Fin N → ℝ) (k : ℕ) (hk : k < N) :
    greedyColorsPrefix N g (k + 1) (Fin.last k) =
      if 0 ≤ ∑ j : Fin k,
          (g (⟨k, hk⟩, ⟨j.1, lt_trans j.2 hk⟩) + g (⟨j.1, lt_trans j.2 hk⟩, ⟨k, hk⟩)) *
            (if greedyColorsPrefix N g k j = 0 then (1 : ℝ) else -1) then 0 else 1 := by
  simp [greedyColorsPrefix, hk]

private lemma greedyColorsPrefix_congr_lt (N : ℕ) (g₁ g₂ : Fin N × Fin N → ℝ) :
    ∀ k : ℕ, (∀ p : Fin N × Fin N, p.1.1 < k → p.2.1 < k → g₁ p = g₂ p) →
      greedyColorsPrefix N g₁ k = greedyColorsPrefix N g₂ k
  | 0, _ => funext fun i ↦ i.elim0
  | k + 1, h => by
    have hprev : greedyColorsPrefix N g₁ k = greedyColorsPrefix N g₂ k :=
      greedyColorsPrefix_congr_lt N g₁ g₂ k fun p h1 h2 ↦
        h p (lt_trans h1 (Nat.lt_succ_self k)) (lt_trans h2 (Nat.lt_succ_self k))
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · by_cases hk : k < N
      · rw [greedyColorsPrefix_last N g₁ k hk, greedyColorsPrefix_last N g₂ k hk]
        have hfield : (∑ j : Fin k,
            (g₁ (⟨k, hk⟩, ⟨j.1, lt_trans j.2 hk⟩) + g₁ (⟨j.1, lt_trans j.2 hk⟩, ⟨k, hk⟩)) *
              (if greedyColorsPrefix N g₁ k j = 0 then (1 : ℝ) else -1)) =
            ∑ j : Fin k,
            (g₂ (⟨k, hk⟩, ⟨j.1, lt_trans j.2 hk⟩) + g₂ (⟨j.1, lt_trans j.2 hk⟩, ⟨k, hk⟩)) *
              (if greedyColorsPrefix N g₂ k j = 0 then (1 : ℝ) else -1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hprev, h (_, _) (Nat.lt_succ_self k) (lt_trans j.2 (Nat.lt_succ_self k)),
            h (_, _) (lt_trans j.2 (Nat.lt_succ_self k)) (Nat.lt_succ_self k)]
        rw [hfield]
      · simp [greedyColorsPrefix, hk]
    · simp only [greedyColorsPrefix_castSucc, hprev]

private lemma measurable_greedyColorsPrefix (N : ℕ) :
    ∀ k : ℕ, Measurable (fun g : Fin N × Fin N → ℝ ↦ greedyColorsPrefix N g k)
  | 0 => by
    have hconst : (fun g : Fin N × Fin N → ℝ ↦ greedyColorsPrefix N g 0) = fun _ ↦ Fin.elim0 :=
      funext fun g ↦ funext fun i ↦ i.elim0
    rw [hconst]; exact measurable_const
  | k + 1 => by
    have hprev := measurable_greedyColorsPrefix N k
    rw [measurable_pi_iff]; intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · by_cases hk : k < N
      · simp_rw [greedyColorsPrefix_last N _ k hk]
        have hfield : Measurable (fun g : Fin N × Fin N → ℝ ↦ ∑ j : Fin k,
            (g (⟨k, hk⟩, ⟨j.1, lt_trans j.2 hk⟩) + g (⟨j.1, lt_trans j.2 hk⟩, ⟨k, hk⟩)) *
              (if greedyColorsPrefix N g k j = 0 then (1 : ℝ) else -1)) := by
          refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
          refine ((measurable_pi_apply ((⟨k, hk⟩, ⟨j.1, lt_trans j.2 hk⟩) : Fin N × Fin N)).add
            (measurable_pi_apply ((⟨j.1, lt_trans j.2 hk⟩, ⟨k, hk⟩) : Fin N × Fin N))).mul ?_
          exact (Measurable.of_discrete (f := fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else -1)).comp
            ((measurable_pi_apply j).comp hprev)
        exact Measurable.ite (measurableSet_le measurable_const hfield)
          measurable_const measurable_const
      · simp_rw [show ∀ g : Fin N × Fin N → ℝ,
          greedyColorsPrefix N g (k + 1) (Fin.last k) = 0 from fun g ↦ by
            simp [greedyColorsPrefix, hk]]
        exact measurable_const
    · simp_rw [greedyColorsPrefix_castSucc]; exact (measurable_pi_apply j).comp hprev

private lemma skSpin_indicator (a b : Fin 2) :
    (if a = b then (1 : ℝ) else 0) =
      (1 + (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1)) / 2 := by
  fin_cases a <;> fin_cases b <;> norm_num

private lemma sum_sum_symm_decomp {N : ℕ} (A : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, A i j) =
      (∑ i : Fin N, A i i) + ∑ k : Fin N, ∑ j : Fin k.1,
        (A k ⟨j.1, lt_trans j.2 k.2⟩ + A ⟨j.1, lt_trans j.2 k.2⟩ k) := by
  have hsplit1 (i : Fin N) : (∑ j : Fin N, A i j) =
      A i i + (∑ j ∈ Finset.univ.filter (· < i), A i j) +
        ∑ j ∈ Finset.univ.filter (i < ·), A i j := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ≤ i) (A i)).symm
    have hlt_le : (Finset.univ.filter fun j : Fin N ↦ j ≤ i) =
        insert i (Finset.univ.filter fun j : Fin N ↦ j < i) := by
      ext j; simp [le_iff_lt_or_eq, or_comm]
    have hnot : (Finset.univ.filter fun j : Fin N ↦ ¬ j ≤ i) =
        Finset.univ.filter fun j : Fin N ↦ i < j := by ext j; simp
    rw [hlt_le, Finset.sum_insert (by simp), hnot] at hpart; linarith
  simp_rw [hsplit1, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), A i j) =
      ∑ k : Fin N, ∑ j ∈ Finset.univ.filter (· < k), A j k := by
    have h1 : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), A i j) =
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2), A p.1 p.2 := by
      symm; rw [Finset.sum_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    have h2 : (∑ k : Fin N, ∑ j ∈ Finset.univ.filter (· < k), A j k) =
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.2 < p.1), A p.2 p.1 := by
      symm; rw [Finset.sum_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_filter _ _).symm
    rw [h1, h2]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa using hp)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa using hq, rfl⟩) (fun p _ ↦ rfl)
  have hfin (k : Fin N) : (∑ j ∈ Finset.univ.filter (· < k), (A k j + A j k)) =
      ∑ j : Fin k.1, (A k ⟨j.1, lt_trans j.2 k.2⟩ + A ⟨j.1, lt_trans j.2 k.2⟩ k) :=
    Finset.sum_bij (fun (j : Fin N) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, lt_trans j.2 k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun j _ ↦ by simp only [Fin.eta])
  rw [add_assoc, hswap, ← Finset.sum_add_distrib]
  congr 1; simp_rw [← Finset.sum_add_distrib, hfin]

private lemma pottsHamiltonian_greedyColorsPrefix {N : ℕ} (g : Fin N × Fin N → ℝ) :
    pottsHamiltonian g (greedyColorsPrefix N g N) =
      (2 * Real.sqrt (N : ℝ))⁻¹ *
        ((∑ p : Fin N × Fin N, g p) + (∑ i : Fin N, g (i, i)) +
          ∑ k : Fin N, |∑ j : Fin k.1,
            (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
              (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)|) := by
  let σ : Fin N → Fin 2 := greedyColorsPrefix N g N
  let τ : Fin N → ℝ := fun i ↦ if σ i = 0 then 1 else -1
  have hτ_sq (i : Fin N) : τ i * τ i = 1 := by dsimp [τ]; split_ifs <;> norm_num
  have hσ_eq (k : Fin N) (j : Fin k.1) :
      greedyColorsPrefix N g k.1 j = σ ⟨j.1, lt_trans j.2 k.2⟩ :=
    (greedyColorsPrefix_castLE N g k.2.le j).symm
  have hτ_abs (k : Fin N) :
      τ k * (∑ j : Fin k.1, (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
        (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)) =
      |∑ j : Fin k.1, (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
        (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)| := by
    have hk_eq : σ k = greedyColorsPrefix N g (k.1 + 1) (Fin.last k.1) := by
      have hk_idx : σ k = σ (Fin.castLE (Nat.succ_le_of_lt k.2) (Fin.last k.1)) :=
        congrArg σ (Fin.ext rfl)
      rw [hk_idx]; dsimp only [σ]
      exact greedyColorsPrefix_castLE N g (k₁ := k.1 + 1) (Nat.succ_le_of_lt k.2) (Fin.last k.1)
    have hτk : τ k = if 0 ≤ ∑ j : Fin k.1,
        (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
          (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1) then 1 else -1 := by
      dsimp [τ]; rw [hk_eq, greedyColorsPrefix_last N g k.1 k.2]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
      · rfl
    rw [hτk]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hpotts : pottsHamiltonian g σ =
      (2 * Real.sqrt (N : ℝ))⁻¹ *
        ((∑ p : Fin N × Fin N, g p) + ∑ i : Fin N, ∑ j : Fin N, g (i, j) * (τ i * τ j)) := by
    rw [pottsHamiltonian_def]
    have hsplit : (∑ p : Fin N × Fin N, g p * (if σ p.1 = σ p.2 then (1 : ℝ) else 0)) =
        (∑ p : Fin N × Fin N, g p + ∑ i : Fin N, ∑ j : Fin N, g (i, j) * (τ i * τ j)) / 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [skSpin_indicator, show ∀ i j : Fin N,
        g (i, j) * ((1 + (if σ i = 0 then (1 : ℝ) else -1) *
          (if σ j = 0 then (1 : ℝ) else -1)) / 2) =
          (g (i, j) + g (i, j) * (τ i * τ j)) / 2 from fun i j ↦ by dsimp [τ]; ring,
        ← Finset.sum_div, Finset.sum_add_distrib]
    rw [hsplit]; ring
  rw [hpotts, sum_sum_symm_decomp (fun i j ↦ g (i, j) * (τ i * τ j))]
  have hdiag : (∑ i : Fin N, g (i, i) * (τ i * τ i)) = ∑ i : Fin N, g (i, i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hτ_sq i, mul_one]
  have hoff : (∑ k : Fin N, ∑ j : Fin k.1,
      (g (k, ⟨j.1, lt_trans j.2 k.2⟩) * (τ k * τ ⟨j.1, lt_trans j.2 k.2⟩) +
        g (⟨j.1, lt_trans j.2 k.2⟩, k) * (τ ⟨j.1, lt_trans j.2 k.2⟩ * τ k))) =
      ∑ k : Fin N, |∑ j : Fin k.1,
        (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
          (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)| := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hτ_abs k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [τ]; rw [hσ_eq k j]; ring
  rw [hdiag, hoff, add_assoc]

private lemma integrable_abs_greedyStep {N : ℕ} (k : Fin N) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦
      |∑ j : Fin k.1, (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
        (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)|)
      (skCouplingMeasure N) := by
  have hmeas : Measurable (fun g : Fin N × Fin N → ℝ ↦
      |∑ j : Fin k.1, (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
        (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)|) := by
    refine continuous_abs.measurable.comp (Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_)
    refine ((measurable_pi_apply ((k, ⟨j.1, lt_trans j.2 k.2⟩) : Fin N × Fin N)).add
      (measurable_pi_apply ((⟨j.1, lt_trans j.2 k.2⟩, k) : Fin N × Fin N))).mul ?_
    exact (Measurable.of_discrete (f := fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else -1)).comp
      ((measurable_pi_apply j).comp (measurable_greedyColorsPrefix N k.1))
  have hdom : Integrable (fun g : Fin N × Fin N → ℝ ↦
      ∑ j : Fin k.1, (|g (k, ⟨j.1, lt_trans j.2 k.2⟩)| + |g (⟨j.1, lt_trans j.2 k.2⟩, k)|))
      (skCouplingMeasure N) :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_eval_skCouplingMeasure N (k, ⟨j.1, lt_trans j.2 k.2⟩)).norm.add
        (integrable_eval_skCouplingMeasure N (⟨j.1, lt_trans j.2 k.2⟩, k)).norm
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, show |(if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)| = 1 by
    split_ifs <;> norm_num, mul_one]
  exact abs_add_le _ _

private lemma integral_abs_greedyStep {N : ℕ} (k : Fin N) :
    ∫ g : Fin N × Fin N → ℝ,
      |∑ j : Fin k.1,
        (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
          (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)|
      ∂skCouplingMeasure N = 2 * Real.sqrt (k.1 : ℝ) / Real.sqrt Real.pi := by
  let Q : Fin N × Fin N → Prop := fun p ↦ (p.1 = k ∧ p.2 < k) ∨ (p.2 = k ∧ p.1 < k)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) Q
  let μQ : Measure ({p : Fin N × Fin N // Q p} → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μnotQ : Measure ({p : Fin N × Fin N // ¬ Q p} → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hmp : MeasurePreserving e (skCouplingMeasure N) (μQ.prod μnotQ) := by
    rw [skCouplingMeasure_def]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) Q
  let F : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    |∑ j : Fin k.1, (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
      (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)|
  have hF_prod : Integrable (fun z : ({p // Q p} → ℝ) × ({p // ¬ Q p} → ℝ) ↦ F (e.symm z))
      (μQ.prod μnotQ) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_abs_greedyStep k)
  have hF_eq : ∫ g, F g ∂skCouplingMeasure N =
      ∫ gnotQ : {p // ¬ Q p} → ℝ, ∫ gQ : {p // Q p} → ℝ,
        F (e.symm (gQ, gnotQ)) ∂μQ ∂μnotQ := by
    rw [← hmp.symm.integral_comp' F, integral_prod_symm _ hF_prod]
  let eQ : Fin k.1 ⊕ Fin k.1 ≃ {p : Fin N × Fin N // Q p} :=
    { toFun := fun x ↦ match x with
        | Sum.inl j => ⟨(k, ⟨j.1, lt_trans j.2 k.2⟩), Or.inl ⟨rfl, j.2⟩⟩
        | Sum.inr j => ⟨(⟨j.1, lt_trans j.2 k.2⟩, k), Or.inr ⟨rfl, j.2⟩⟩
      invFun := fun p ↦
        if h1 : p.1.1 = k then
          Sum.inl ⟨p.1.2.1, by
            rcases p.2 with ⟨_, h2⟩ | ⟨_, hlt⟩
            · exact h2
            · exact absurd (congrArg Fin.val h1) (Fin.lt_def.mp hlt).ne⟩
        else
          Sum.inr ⟨p.1.1.1, by
            rcases p.2 with ⟨h2, _⟩ | ⟨_, hlt⟩
            · exact absurd h2 h1
            · exact hlt⟩
      left_inv := fun x ↦ by
        rcases x with j | j
        · simp
        · simp [show (⟨j.1, lt_trans j.2 k.2⟩ : Fin N) ≠ k from
            fun h ↦ j.2.ne (congrArg Fin.val h)]
      right_inv := fun p ↦ by
        rcases p with ⟨⟨i, j⟩, hp⟩
        by_cases h1 : i = k
        · subst h1; rcases hp with ⟨_, _⟩ | ⟨_, hlt⟩
          · simp
          · exact absurd rfl (Fin.lt_def.mp hlt).ne
        · simp only [h1, ↓reduceDIte]
          rcases hp with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact absurd h2 h1
          · exact Subtype.ext (Prod.ext rfl h2.symm) }
  have hinner : ∀ gnotQ : {p // ¬ Q p} → ℝ,
      (∫ gQ : {p // Q p} → ℝ, F (e.symm (gQ, gnotQ)) ∂μQ) =
        2 * Real.sqrt (k.1 : ℝ) / Real.sqrt Real.pi := fun gnotQ ↦ by
    let g0 : Fin N × Fin N → ℝ := e.symm (0, gnotQ)
    let c : Fin k.1 → ℝ := fun j ↦ if greedyColorsPrefix N g0 k.1 j = 0 then 1 else -1
    have hc_sq : ∀ j : Fin k.1, c j ^ 2 = 1 := fun j ↦ by dsimp [c]; split_ifs <;> norm_num
    let w : {p : Fin N × Fin N // Q p} → ℝ := fun p ↦ match eQ.symm p with
      | Sum.inl j => c j
      | Sum.inr j => c j
    have hw_sq : ∀ p : {p : Fin N × Fin N // Q p}, w p ^ 2 = 1 := fun p ↦ by
      dsimp [w]; rcases eQ.symm p with j | j <;> exact hc_sq j
    have hcongr_pref : ∀ gQ : {p // Q p} → ℝ,
        greedyColorsPrefix N (e.symm (gQ, gnotQ)) k.1 = greedyColorsPrefix N g0 k.1 := fun gQ ↦ by
      refine greedyColorsPrefix_congr_lt N _ _ k.1 fun p hp1 hp2 ↦ ?_
      have hnQ : ¬ Q p := by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hp1.ne (congrArg Fin.val h1)
        · exact hp2.ne (congrArg Fin.val h2)
      change (Equiv.piEquivPiSubtypeProd Q (fun _ ↦ ℝ)).symm (gQ, gnotQ) p =
        (Equiv.piEquivPiSubtypeProd Q (fun _ ↦ ℝ)).symm (0, gnotQ) p
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hnQ]
    have hsum_eq : ∀ gQ : {p // Q p} → ℝ,
        F (e.symm (gQ, gnotQ)) = |∑ p : {p // Q p}, w p * gQ p| := fun gQ ↦ by
      dsimp only [F]; congr 1
      simp_rw [show ∀ j : Fin k.1,
        (if greedyColorsPrefix N (e.symm (gQ, gnotQ)) k.1 j = 0 then (1 : ℝ) else -1) = c j from
        fun j ↦ by rw [hcongr_pref gQ]]
      rw [(Fintype.sum_equiv eQ.symm (fun p : {p // Q p} ↦ w p * gQ p)
        (fun x : Fin k.1 ⊕ Fin k.1 ↦ w (eQ x) * gQ (eQ x))
        (fun p ↦ by simp)).trans (Fintype.sum_sum_type _)]
      have hL : (∑ j : Fin k.1, w (eQ (Sum.inl j)) * gQ (eQ (Sum.inl j))) =
          ∑ j : Fin k.1, gQ (eQ (Sum.inl j)) * c j :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; rw [eQ.symm_apply_apply]; ring
      have hR : (∑ j : Fin k.1, w (eQ (Sum.inr j)) * gQ (eQ (Sum.inr j))) =
          ∑ j : Fin k.1, gQ (eQ (Sum.inr j)) * c j :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; rw [eQ.symm_apply_apply]; ring
      have hge1 : ∀ j : Fin k.1,
          (e.symm (gQ, gnotQ)) (k, ⟨j.1, lt_trans j.2 k.2⟩) = gQ (eQ (Sum.inl j)) := fun j ↦ by
        change (Equiv.piEquivPiSubtypeProd Q (fun _ ↦ ℝ)).symm (gQ, gnotQ)
          (eQ (Sum.inl j)).1 = _
        rw [Equiv.piEquivPiSubtypeProd_symm_apply]
        split_ifs with h
        · exact congrArg gQ (Subtype.ext rfl)
        · exact absurd (eQ (Sum.inl j)).2 h
      have hge2 : ∀ j : Fin k.1,
          (e.symm (gQ, gnotQ)) (⟨j.1, lt_trans j.2 k.2⟩, k) = gQ (eQ (Sum.inr j)) := fun j ↦ by
        change (Equiv.piEquivPiSubtypeProd Q (fun _ ↦ ℝ)).symm (gQ, gnotQ)
          (eQ (Sum.inr j)).1 = _
        rw [Equiv.piEquivPiSubtypeProd_symm_apply]
        split_ifs with h
        · exact congrArg gQ (Subtype.ext rfl)
        · exact absurd (eQ (Sum.inr j)).2 h
      simp_rw [hL, hR, hge1, hge2, ← Finset.sum_add_distrib, add_mul]
    simp_rw [hsum_eq]; rw [integral_abs_linearField w]
    have hcard : (∑ p : {p : Fin N × Fin N // Q p}, w p ^ 2) = 2 * (k.1 : ℝ) := by
      simp_rw [hw_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hc : Fintype.card {p : Fin N × Fin N // Q p} = k.1 + k.1 := by
        simpa [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr eQ.symm)
      rw [hc, Nat.cast_add]; ring
    rw [hcard, show 2 * (2 * (k.1 : ℝ)) / Real.pi = 4 * ((k.1 : ℝ) / Real.pi) by ring,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_div (Nat.cast_nonneg k.1)]
    ring
  rw [hF_eq]; simp_rw [hinner, integral_const, probReal_univ, one_smul]

private lemma sum_sqrt_range_ge (N : ℕ) (hN : 1 ≤ N) :
    (2 / 3 : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.sqrt ((N - 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range N, Real.sqrt (k : ℝ) := by
  have hstep (k : ℕ) :
      2 * (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.sqrt (k : ℝ)) ≤
        3 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    let a : ℝ := Real.sqrt (k : ℝ); let b : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _; have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have ha2 : a ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hb2 : b ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hdiff : b ^ 2 - a ^ 2 = 1 := by rw [hb2, ha2]; push_cast; ring
    have hid : 3 * b * (b ^ 2 - a ^ 2) - 2 * (b ^ 3 - a ^ 3) = (b - a) ^ 2 * (b + 2 * a) := by
      ring
    have hpos : 0 ≤ (b - a) ^ 2 * (b + 2 * a) := by positivity
    rw [hdiff, mul_one] at hid
    rw [← ha2, ← hb2, Real.sqrt_sq ha_nn, Real.sqrt_sq hb_nn]; linarith
  have htele :
      (∑ k ∈ Finset.range (N - 1),
        2 * (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.sqrt (k : ℝ))) =
        2 * (((N - 1 : ℕ) : ℝ) * Real.sqrt ((N - 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) * Real.sqrt (k : ℝ))]; simp
  have hsum_le : 2 * (((N - 1 : ℕ) : ℝ) * Real.sqrt ((N - 1 : ℕ) : ℝ)) ≤
      3 * ∑ k ∈ Finset.range (N - 1), Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    rw [← htele, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hstep k
  have hsum_eq : ∑ k ∈ Finset.range N, Real.sqrt (k : ℝ) =
      ∑ k ∈ Finset.range (N - 1), Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Nat.succ_sub_one, Finset.sum_range_succ']; simp
  rw [hsum_eq]; linarith

/-- Sequential greedy lower bound for the `2`-state Potts spin glass ground-state energy limit: if
`pottsGroundStateEnergy N 2` converges to `G` as `N → ∞`, then `2 / (3 * Real.sqrt Real.pi) ≤ G`. -/
theorem two_div_three_sqrt_pi_le_limit_pottsGroundStateEnergy_two {G : ℝ}
    (hG : Filter.Tendsto (fun N : ℕ ↦ pottsGroundStateEnergy N 2) Filter.atTop (nhds G)) :
    2 / (3 * Real.sqrt Real.pi) ≤ G := by
  let L : ℕ → ℝ := fun N ↦ (2 / (3 * Real.sqrt Real.pi)) *
    ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)))
  have hL_tend : Filter.Tendsto L Filter.atTop (nhds (2 / (3 * Real.sqrt Real.pi))) := by
    have hratio : Filter.Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - (N : ℝ)⁻¹) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine hinv.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      dsimp only; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hN0]
    have hmul := hratio.mul (Real.continuous_sqrt.tendsto 1 |>.comp hratio)
    simpa [L, Real.sqrt_one] using hmul.const_mul (2 / (3 * Real.sqrt Real.pi))
  refine le_of_tendsto_of_tendsto' hL_tend hG fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [L, pottsGroundStateEnergy_def, pottsGroundStateEnergyOn_def]
  · have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_real
    have hgreedy_int : Integrable (fun g : Fin N × Fin N → ℝ ↦
        pottsHamiltonian g (greedyColorsPrefix N g N)) (skCouplingMeasure N) := by
      have hmeas : Measurable (fun g : Fin N × Fin N → ℝ ↦
          pottsHamiltonian g (greedyColorsPrefix N g N)) := by
        simp_rw [pottsHamiltonian_def]
        refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun p _ ↦ ?_)
        exact (measurable_pi_apply p).mul ((Measurable.of_discrete (f := fun σ : Fin N → Fin 2 ↦
          if σ p.1 = σ p.2 then (1 : ℝ) else 0)).comp (measurable_greedyColorsPrefix N N))
      have hdom : Integrable (fun g : Fin N × Fin N → ℝ ↦
          (Real.sqrt (N : ℝ))⁻¹ * ∑ p : Fin N × Fin N, |g p|) (skCouplingMeasure N) :=
        (integrable_finsetSum Finset.univ fun p _ ↦
          (integrable_eval_skCouplingMeasure N p).norm).const_mul _
      refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun g ↦ ?_)
      rw [Real.norm_eq_abs, pottsHamiltonian_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun p _ ↦ ?_)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      rw [abs_mul]; split_ifs <;> simp
    have hlow_gse :
        (N : ℝ)⁻¹ * ∫ g, pottsHamiltonian g (greedyColorsPrefix N g N) ∂skCouplingMeasure N ≤
          pottsGroundStateEnergy N 2 := by
      rw [pottsGroundStateEnergy_def, pottsGroundStateEnergyOn_def]
      refine mul_le_mul_of_nonneg_left (integral_mono hgreedy_int
        (integrable_sup'_pottsHamiltonian _ _) fun g ↦ Finset.le_sup' (pottsHamiltonian g)
          (Finset.mem_univ _)) (inv_nonneg.mpr hN_real.le)
    have hE_greedy :
        ∫ g, pottsHamiltonian g (greedyColorsPrefix N g N) ∂skCouplingMeasure N =
          (Real.sqrt (N : ℝ) * Real.sqrt Real.pi)⁻¹ *
            ∑ k ∈ Finset.range N, Real.sqrt (k : ℝ) := by
      simp_rw [pottsHamiltonian_greedyColorsPrefix]
      let f1 : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ ∑ p : Fin N × Fin N, g p
      let f2 : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ ∑ i : Fin N, g (i, i)
      let f3 : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ ∑ k : Fin N,
        |∑ j : Fin k.1, (g (k, ⟨j.1, lt_trans j.2 k.2⟩) + g (⟨j.1, lt_trans j.2 k.2⟩, k)) *
          (if greedyColorsPrefix N g k.1 j = 0 then (1 : ℝ) else -1)|
      have h1 : Integrable f1 (skCouplingMeasure N) :=
        integrable_finsetSum Finset.univ fun p _ ↦ integrable_eval_skCouplingMeasure N p
      have h2 : Integrable f2 (skCouplingMeasure N) :=
        integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_skCouplingMeasure N (i, i)
      have h3 : Integrable f3 (skCouplingMeasure N) :=
        integrable_finsetSum Finset.univ fun k _ ↦ integrable_abs_greedyStep k
      rw [integral_const_mul, integral_add (f := fun g ↦ f1 g + f2 g) (g := f3) (h1.add h2) h3,
        integral_add (f := f1) (g := f2) h1 h2]
      dsimp only [f1, f2, f3]
      rw [integral_finsetSum Finset.univ fun p _ ↦ integrable_eval_skCouplingMeasure N p,
        integral_finsetSum Finset.univ fun i _ ↦ integrable_eval_skCouplingMeasure N (i, i),
        integral_finsetSum Finset.univ fun k _ ↦ integrable_abs_greedyStep k]
      simp_rw [integral_eval_skCouplingMeasure, Finset.sum_const_zero, zero_add,
        integral_abs_greedyStep, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          2 * Real.sqrt (k : ℝ) / Real.sqrt Real.pi), ← Finset.sum_div, ← Finset.mul_sum]
      field_simp [hsqrt_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    have hbound_sum := sum_sqrt_range_ge N hN
    have hmain_ge : L N ≤ (N : ℝ)⁻¹ *
        ∫ g, pottsHamiltonian g (greedyColorsPrefix N g N) ∂skCouplingMeasure N := by
      rw [hE_greedy]
      have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hmul :
          (N : ℝ)⁻¹ * ((Real.sqrt (N : ℝ) * Real.sqrt Real.pi)⁻¹ *
            ((2 / 3 : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.sqrt ((N - 1 : ℕ) : ℝ))) ≤
          (N : ℝ)⁻¹ * ((Real.sqrt (N : ℝ) * Real.sqrt Real.pi)⁻¹ *
            ∑ k ∈ Finset.range N, Real.sqrt (k : ℝ)) := by gcongr
      refine le_trans ?_ hmul
      dsimp [L]; rw [Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [hN_real.ne', hsqrt_pos.ne', hsqrt_pi_pos.ne']; exact le_rfl
    exact hmain_ge.trans hlow_gse

end GreedyLowerBound

end ProbabilityTheory
