module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiFunctional

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Volume Potts Spin Glass, Two-Color SK Bridge, and Color-Constrained Free Energy

This module develops the finite-volume mean-field $\kappa$-color Potts spin glass under standard
i.i.d. Gaussian disorder `ProbabilityTheory.skCouplingMeasure N`:

1. **Potts Hamiltonian, partition function, free energy, and biased free energy**: color-permutation
   invariance, Gaussian disorder centering, integrability of log-partition functionals, infinite-
   temperature and unit-volume formulas, uniform-weight Gibbs entropy lower bound $\log \kappa \le
   F_N(\beta)$, monotonicity in the number of colors $\kappa$, and the ferromagnetic-bias extension
   $F_N(\beta, \gamma)$.
2. **Exact $\kappa = 2$ Sherrington–Kirkpatrick bridge**: equivalence `Bool ≃ Fin 2`, the Kronecker
   delta identity $\mathbf{1}_{\{\sigma_i = \sigma_j\}} = (\sigma_i \sigma_j + 1)/2$ for Ising
   spins, cancellation of the centered disorder shift, and exact equality
   $F_N^{(2)}(\beta) = F_N^{\mathrm{SK}}(\beta / \sqrt{2}, 0)$.
3. **Color-proportion simplex and constrained free energy**: empirical color proportions,
   compactness and finite $\ell^\infty$-covering of the color simplex $\mathscr{D}_\kappa$,
   constructive eventual nonemptiness and finite-size emptiness witness for
   $\Sigma_N(d, \varepsilon)$, and zero-temperature ground-state sandwich bounds on
   $F_N(\beta, d, \varepsilon)$.

## Main declarations

* `PaperLib.ProbabilityTheory.pottsHamiltonian`, `PaperLib.ProbabilityTheory.pottsPartition`,
  `PaperLib.ProbabilityTheory.pottsFreeEnergy`,
  `PaperLib.ProbabilityTheory.pottsBiasedPartition`,
  `PaperLib.ProbabilityTheory.pottsBiasedFreeEnergy`.
* `PaperLib.ProbabilityTheory.pottsFreeEnergy_mono_colors`,
  `PaperLib.ProbabilityTheory.log_le_pottsFreeEnergy`.
* `PaperLib.ProbabilityTheory.boolEquivFinTwo`,
  `PaperLib.ProbabilityTheory.pottsFreeEnergy_two_eq_ising_sum`,
  `PaperLib.ProbabilityTheory.pottsFreeEnergy_two_eq_skQuenchedFreeEnergy`.
* `PaperLib.ProbabilityTheory.pottsColorProp`, `PaperLib.ProbabilityTheory.pottsColorSimplex`,
  `PaperLib.ProbabilityTheory.uniformColorProp`,
  `PaperLib.ProbabilityTheory.pottsConstrainedConfigs`,
  `PaperLib.ProbabilityTheory.pottsConstrainedPartition`,
  `PaperLib.ProbabilityTheory.pottsConstrainedFreeEnergy`.
* `PaperLib.ProbabilityTheory.eventually_pottsConstrainedConfigs_nonempty`,
  `PaperLib.ProbabilityTheory.pottsConstrainedConfigs_one_two_uniform_quarter_eq_empty`,
  `PaperLib.ProbabilityTheory.pottsConstrainedFreeEnergy_ge_groundState`,
  `PaperLib.ProbabilityTheory.pottsConstrainedFreeEnergy_le_groundState_add`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Potts Hamiltonian, partition function, free energy, and biased free energy -/

section PottsModel

private lemma memLp_eval_two_skCoupling (N : ℕ) (p : Fin N × Fin N) :
    MemLp (fun g : Fin N × Fin N → ℝ ↦ g p) 2 (skCouplingMeasure N) := by
  rw [skCouplingMeasure_def]
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p)

private lemma integrable_eval_skCoupling (N : ℕ) (p : Fin N × Fin N) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ g p) (skCouplingMeasure N) :=
  (memLp_eval_two_skCoupling N p).integrable one_le_two

private lemma integral_eval_skCoupling (N : ℕ) (p : Fin N × Fin N) :
    (∫ g, g p ∂skCouplingMeasure N) = 0 := by
  have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p
  rw [skCouplingMeasure_def]
  simpa [hmp.map_eq, integral_id_gaussianReal] using
    (integral_map (μ := Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
      hmp.measurable.aemeasurable (f := id) aestronglyMeasurable_id).symm

/-- The finite-volume $\kappa$-color Potts spin-glass Hamiltonian
$H_N(g, \sigma) = N^{-1/2} \sum_{i, j} g_{ij} \mathbf{1}_{\{\sigma_i = \sigma_j\}}$ on
`Fin N → Fin κ`. -/
noncomputable def pottsHamiltonian {N κ : ℕ} (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Fin κ) : ℝ :=
  (Real.sqrt (N : ℝ))⁻¹ * ∑ p : Fin N × Fin N, g p * (if σ p.1 = σ p.2 then 1 else 0)

/-- Definitional expansion of `pottsHamiltonian`. -/
theorem pottsHamiltonian_def {N κ : ℕ} (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) :
    pottsHamiltonian g σ =
      (Real.sqrt (N : ℝ))⁻¹ * ∑ p : Fin N × Fin N, g p * (if σ p.1 = σ p.2 then 1 else 0) := by
  rfl

/-- Under zero coupling disorder `g = 0`, `pottsHamiltonian` vanishes identically. -/
@[simp, grind =] theorem pottsHamiltonian_zero_coupling {N κ : ℕ} (σ : Fin N → Fin κ) :
    pottsHamiltonian (0 : Fin N × Fin N → ℝ) σ = 0 := by simp [pottsHamiltonian_def]

/-- At system size `N = 0`, `pottsHamiltonian` vanishes identically. -/
@[simp, grind =] theorem pottsHamiltonian_zero_size {κ : ℕ} (g : Fin 0 × Fin 0 → ℝ)
    (σ : Fin 0 → Fin κ) : pottsHamiltonian g σ = 0 := by simp [pottsHamiltonian_def]

/-- Color-permutation invariance of `pottsHamiltonian` under any bijection `τ : Fin κ ≃ Fin κ`. -/
@[simp, grind =] theorem pottsHamiltonian_comp_equiv {N κ : ℕ} (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Fin κ) (τ : Fin κ ≃ Fin κ) :
    pottsHamiltonian g (τ ∘ σ) = pottsHamiltonian g σ := by
  simp [pottsHamiltonian_def, τ.injective.eq_iff]

private lemma abs_pottsHamiltonian_le {N κ : ℕ} (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) :
    |pottsHamiltonian g σ| ≤ (Real.sqrt (N : ℝ))⁻¹ * ∑ p : Fin N × Fin N, |g p| := by
  rw [pottsHamiltonian_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  by_cases h : σ p.1 = σ p.2 <;> simp [h]

private lemma continuous_pottsHamiltonian {N κ : ℕ} (σ : Fin N → Fin κ) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ pottsHamiltonian g σ) := by
  simp_rw [pottsHamiltonian_def]
  fun_prop

/-- Integrability of `g ↦ pottsHamiltonian g σ` under `skCouplingMeasure N`. -/
theorem integrable_pottsHamiltonian {N κ : ℕ} (σ : Fin N → Fin κ) :
    Integrable (fun g ↦ pottsHamiltonian g σ) (skCouplingMeasure N) := by
  simp_rw [pottsHamiltonian_def]
  exact (integrable_finsetSum _ fun p _ ↦ (integrable_eval_skCoupling N p).mul_const _).const_mul _

/-- The Potts Hamiltonian $H_N(g, \sigma)$ has mean zero under `skCouplingMeasure N` for every
configuration `σ : Fin N → Fin κ`. -/
theorem integral_pottsHamiltonian {N κ : ℕ} (σ : Fin N → Fin κ) :
    (∫ g, pottsHamiltonian g σ ∂skCouplingMeasure N) = 0 := by
  simp_rw [pottsHamiltonian_def]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦
    (integrable_eval_skCoupling N p).mul_const _,
    Finset.sum_eq_zero fun p _ ↦ by
      rw [integral_mul_const, integral_eval_skCoupling, zero_mul],
    mul_zero]

/-- The finite-volume Potts spin-glass partition function
$Z_N(\beta; g) = \sum_{\sigma \in \{0, \dots, \kappa - 1\}^N} \exp(\beta H_N(g, \sigma))$. -/
noncomputable def pottsPartition (N κ : ℕ) (β : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → Fin κ, Real.exp (β * pottsHamiltonian g σ)

/-- Definitional expansion of `pottsPartition`. -/
theorem pottsPartition_def (N κ : ℕ) (β : ℝ) (g : Fin N × Fin N → ℝ) :
    pottsPartition N κ β g = ∑ σ : Fin N → Fin κ, Real.exp (β * pottsHamiltonian g σ) := by rfl

/-- At system size `N = 0`, `pottsPartition` equals `1`. -/
@[simp, grind =] theorem pottsPartition_zero_size (κ : ℕ) (β : ℝ) (g : Fin 0 × Fin 0 → ℝ) :
    pottsPartition 0 κ β g = 1 := by simp [pottsPartition_def]

/-- Strict positivity of `pottsPartition` whenever `1 ≤ κ`. -/
theorem pottsPartition_pos {N κ : ℕ} (hκ : 1 ≤ κ) (β : ℝ) (g : Fin N × Fin N → ℝ) :
    0 < pottsPartition N κ β g := by
  have hne : Nonempty (Fin N → Fin κ) := ⟨fun _ ↦ ⟨0, hκ⟩⟩
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- At infinite temperature ($\beta = 0$), `pottsPartition N κ 0 g` equals $\kappa^N$. -/
@[simp, grind =] theorem pottsPartition_zero_temp (N κ : ℕ) (g : Fin N × Fin N → ℝ) :
    pottsPartition N κ 0 g = (κ : ℝ) ^ N := by simp [pottsPartition_def]

/-- Representation of `pottsPartition` as `Real.exp` of `Finset.logSumExp` over all spin
configurations when `1 ≤ κ`. -/
theorem pottsPartition_eq_exp_logSumExp {N κ : ℕ} (hκ : 1 ≤ κ) (β : ℝ)
    (g : Fin N × Fin N → ℝ) :
    pottsPartition N κ β g =
      Real.exp (Finset.univ.logSumExp fun σ : Fin N → Fin κ ↦ β * pottsHamiltonian g σ) := by
  have hne : Nonempty (Fin N → Fin κ) := ⟨fun _ ↦ ⟨0, hκ⟩⟩
  rw [Finset.exp_logSumExp Finset.univ_nonempty, pottsPartition_def]

/-- Monotonicity of `pottsPartition` in the number of colors: if $\kappa_1 \le \kappa_2$, embedding
`Fin κ₁` into `Fin κ₂` yields `pottsPartition N κ₁ β g ≤ pottsPartition N κ₂ β g`. -/
theorem pottsPartition_le_of_le {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) (N : ℕ) (β : ℝ)
    (g : Fin N × Fin N → ℝ) :
    pottsPartition N κ₁ β g ≤ pottsPartition N κ₂ β g := by
  let emb : (Fin N → Fin κ₁) ↪ (Fin N → Fin κ₂) :=
    ⟨fun σ i ↦ Fin.castLE hκ (σ i),
      fun _ _ h ↦ funext fun i ↦ Fin.castLE_injective hκ (congrFun h i)⟩
  have hemb (σ : Fin N → Fin κ₁) (i : Fin N) : emb σ i = Fin.castLE hκ (σ i) := rfl
  have hH (σ : Fin N → Fin κ₁) : pottsHamiltonian g (emb σ) = pottsHamiltonian g σ := by
    simp [pottsHamiltonian_def, hemb]
  rw [pottsPartition_def, pottsPartition_def]
  simp_rw [← hH]
  rw [← Finset.sum_map Finset.univ emb (fun τ ↦ Real.exp (β * pottsHamiltonian g τ))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Real.exp_nonneg _

/-- The finite-volume quenched Potts spin-glass free energy per spin
$F_N(\beta) = N^{-1} \mathbb{E} \log Z_N(\beta; g)$. -/
noncomputable def pottsFreeEnergy (N κ : ℕ) (β : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ g, Real.log (pottsPartition N κ β g) ∂skCouplingMeasure N

/-- Definitional expansion of `pottsFreeEnergy`. -/
theorem pottsFreeEnergy_def (N κ : ℕ) (β : ℝ) :
    pottsFreeEnergy N κ β =
      (N : ℝ)⁻¹ * ∫ g, Real.log (pottsPartition N κ β g) ∂skCouplingMeasure N := by rfl

/-- At system size `N = 0`, the totalized Potts free energy vanishes. -/
@[simp, grind =] theorem pottsFreeEnergy_zero_size (κ : ℕ) (β : ℝ) :
    pottsFreeEnergy 0 κ β = 0 := by simp [pottsFreeEnergy_def]

private lemma integrable_log_sum_exp_pottsHamiltonian_add {N κ : ℕ}
    (s : Finset (Fin N → Fin κ)) (β : ℝ) (b : (Fin N → Fin κ) → ℝ) :
    Integrable (fun g ↦ Real.log (∑ σ ∈ s, Real.exp (β * pottsHamiltonian g σ + b σ)))
      (skCouplingMeasure N) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · let B : ℝ := s.sup' hs (fun σ ↦ |b σ|)
    let C (g : Fin N × Fin N → ℝ) : ℝ :=
      |β| * ((Real.sqrt (N : ℝ))⁻¹ * ∑ p : Fin N × Fin N, |g p|) + B
    have hcont : Continuous (fun g ↦
        Real.log (∑ σ ∈ s, Real.exp (β * pottsHamiltonian g σ + b σ))) := by
      refine Continuous.log ?_ (fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs).ne')
      simp_rw [pottsHamiltonian_def]
      fun_prop
    have hdom : Integrable (fun g ↦ Real.log (s.card : ℝ) + C g) (skCouplingMeasure N) := by
      refine (integrable_const _).add (((integrable_finsetSum _ fun p _ ↦ ?_).const_mul _
        |>.const_mul _).add (integrable_const _))
      simpa [Real.norm_eq_abs] using (integrable_eval_skCoupling N p).norm
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    have hterm {σ : Fin N → Fin κ} (hσ : σ ∈ s) :
        |β * pottsHamiltonian g σ + b σ| ≤ C g := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_pottsHamiltonian_le g σ) (abs_nonneg β))
        (Finset.le_sup' (f := fun τ ↦ |b τ|) hσ)
    have hlog_card_nn : 0 ≤ Real.log (s.card : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hs.card_pos)
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩
    · obtain ⟨σ₀, hσ₀⟩ := hs
      have hlo : Real.exp (-C g) ≤ ∑ σ ∈ s, Real.exp (β * pottsHamiltonian g σ + b σ) :=
        (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm hσ₀))).trans
          (Finset.single_le_sum (f := fun σ ↦ Real.exp (β * pottsHamiltonian g σ + b σ))
            (fun _ _ ↦ Real.exp_nonneg _) hσ₀)
      have h1 := Real.log_le_log (Real.exp_pos (-C g)) hlo
      rw [Real.log_exp] at h1
      linarith
    · have hup : ∑ σ ∈ s, Real.exp (β * pottsHamiltonian g σ + b σ) ≤
          (s.card : ℝ) * Real.exp (C g) :=
        (Finset.sum_le_sum fun σ hσ ↦
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm hσ))).trans_eq (by simp)
      have hpos : 0 < ∑ σ ∈ s, Real.exp (β * pottsHamiltonian g σ + b σ) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
      exact (Real.log_le_log hpos hup).trans_eq
        (by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp])

/-- Integrability of `g ↦ Real.log (pottsPartition N κ β g)` under `skCouplingMeasure N` for all
`N, κ : ℕ` and `β : ℝ`. -/
theorem integrable_log_pottsPartition (N κ : ℕ) (β : ℝ) :
    Integrable (fun g ↦ Real.log (pottsPartition N κ β g)) (skCouplingMeasure N) := by
  simpa only [pottsPartition_def, add_zero] using
    integrable_log_sum_exp_pottsHamiltonian_add (Finset.univ : Finset (Fin N → Fin κ)) β
      (fun _ ↦ 0)

/-- At infinite temperature ($\beta = 0$), `pottsFreeEnergy N κ 0 = Real.log κ` whenever
`1 ≤ N` and `1 ≤ κ`. -/
theorem pottsFreeEnergy_zero_temp {N κ : ℕ} (hN : 1 ≤ N) (hκ : 1 ≤ κ) :
    pottsFreeEnergy N κ 0 = Real.log κ := by
  have hne : (Finset.univ : Finset (Fin N → Fin κ)).Nonempty :=
    @Finset.univ_nonempty _ _ ⟨fun _ ↦ ⟨0, hκ⟩⟩
  rw [pottsFreeEnergy_def]
  simp_rw [pottsPartition_eq_exp_logSumExp hκ 0, zero_mul, Real.log_exp,
    Finset.logSumExp_const hne 0, zero_add]
  rw [integral_const, probReal_univ, one_smul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- At unit volume (`N = 1`), `pottsFreeEnergy 1 κ β = Real.log κ` for every `1 ≤ κ` and `β : ℝ`. -/
theorem pottsFreeEnergy_one_size {κ : ℕ} (hκ : 1 ≤ κ) (β : ℝ) :
    pottsFreeEnergy 1 κ β = Real.log κ := by
  have hH (g : Fin 1 × Fin 1 → ℝ) (σ : Fin 1 → Fin κ) : pottsHamiltonian g σ = g (0, 0) := by
    rw [pottsHamiltonian_def, Fintype.sum_prod_type]; simp
  have hlog (g : Fin 1 × Fin 1 → ℝ) :
      Real.log (pottsPartition 1 κ β g) = Real.log κ + β * g (0, 0) := by
    have hZ : pottsPartition 1 κ β g = (κ : ℝ) * Real.exp (β * g (0, 0)) := by
      rw [pottsPartition_def]; simp [hH]
    rw [hZ, Real.log_mul (Nat.cast_pos.mpr hκ).ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [pottsFreeEnergy_def, Nat.cast_one, inv_one, one_mul]
  simp_rw [hlog]
  rw [integral_add (integrable_const _) ((integrable_eval_skCoupling 1 (0, 0)).const_mul β),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_eval_skCoupling 1 (0, 0), mul_zero, add_zero]

/-- **Uniform-weight Gibbs entropy lower bound**: for `1 ≤ N`, `1 ≤ κ`, and any `β : ℝ`,
`Real.log κ ≤ pottsFreeEnergy N κ β`. -/
theorem log_le_pottsFreeEnergy {N κ : ℕ} (hN : 1 ≤ N) (hκ : 1 ≤ κ) (β : ℝ) :
    Real.log κ ≤ pottsFreeEnergy N κ β := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hκpos : (0 : ℝ) < κ := Nat.cast_pos.mpr hκ
  let p : (Fin N → Fin κ) → ℝ := fun _ ↦ ((κ : ℝ) ^ N)⁻¹
  have hp : (Finset.univ : Finset (Fin N → Fin κ)).IsSimplexWeightOn p := by
    refine ⟨fun _ _ ↦ by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero N hκpos.ne')]
  have hent : ∑ σ : Fin N → Fin κ, p σ * Real.log (p σ) = -((N : ℝ) * Real.log κ) := by
    calc ∑ σ : Fin N → Fin κ, p σ * Real.log (p σ)
        = (∑ σ : Fin N → Fin κ, p σ) * Real.log (((κ : ℝ) ^ N)⁻¹) := by
            dsimp only [p]; rw [← Finset.sum_mul]
      _ = -((N : ℝ) * Real.log κ) := by rw [hp.2, one_mul, Real.log_inv, Real.log_pow]
  have hpt (g : Fin N × Fin N → ℝ) :
      (∑ σ : Fin N → Fin κ, p σ * (β * pottsHamiltonian g σ)) + (N : ℝ) * Real.log κ ≤
        Real.log (pottsPartition N κ β g) := by
    have hvar := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp
      (fun σ : Fin N → Fin κ ↦ β * pottsHamiltonian g σ)
    rwa [hent, sub_neg_eq_add, Finset.logSumExp_def, ← pottsPartition_def] at hvar
  have hint_sum : Integrable (fun g ↦
      ∑ σ : Fin N → Fin κ, p σ * (β * pottsHamiltonian g σ)) (skCouplingMeasure N) :=
    integrable_finsetSum _ fun σ _ ↦
      ((integrable_pottsHamiltonian σ).const_mul β).const_mul (p σ)
  have hmono := integral_mono (hint_sum.add (integrable_const _))
    (integrable_log_pottsPartition N κ β) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add hint_sum (integrable_const _), integral_finsetSum _ fun σ _ ↦
      ((integrable_pottsHamiltonian σ).const_mul β).const_mul (p σ),
    integral_const, probReal_univ, one_smul] at hmono
  simp_rw [integral_const_mul, integral_pottsHamiltonian, mul_zero, Finset.sum_const_zero,
    zero_add] at hmono
  rw [pottsFreeEnergy_def]
  exact (le_inv_mul_iff₀ hNpos).mpr (by linarith)

/-- Nonnegativity of `pottsFreeEnergy N κ β` whenever `1 ≤ κ`. -/
theorem pottsFreeEnergy_nonneg (N : ℕ) {κ : ℕ} (hκ : 1 ≤ κ) (β : ℝ) :
    0 ≤ pottsFreeEnergy N κ β := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (Real.log_nonneg (Nat.one_le_cast.mpr hκ)).trans (log_le_pottsFreeEnergy hN hκ β)

/-- Color-monotonicity of the Potts free energy: if $1 \le \kappa_1 \le \kappa_2$, then
`pottsFreeEnergy N κ₁ β ≤ pottsFreeEnergy N κ₂ β`. -/
theorem pottsFreeEnergy_mono_colors {κ₁ κ₂ : ℕ} (h1 : 1 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (N : ℕ) (β : ℝ) :
    pottsFreeEnergy N κ₁ β ≤ pottsFreeEnergy N κ₂ β := by
  rw [pottsFreeEnergy_def, pottsFreeEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact integral_mono (integrable_log_pottsPartition N κ₁ β)
    (integrable_log_pottsPartition N κ₂ β) fun g ↦
      Real.log_le_log (pottsPartition_pos h1 β g) (pottsPartition_le_of_le hκ N β g)

/-- The Potts spin-glass partition function with ferromagnetic color-coincidence bias $\gamma$:
$Z_N(\beta, \gamma; g) = \sum_{\sigma} \exp(\beta H_N(g, \sigma) + \frac{\beta \gamma}{N}
\sum_{i, j} \mathbf{1}_{\{\sigma_i = \sigma_j\}})$. -/
noncomputable def pottsBiasedPartition (N κ : ℕ) (β γ : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → Fin κ, Real.exp (β * pottsHamiltonian g σ +
    (β * γ / (N : ℝ)) * ∑ p : Fin N × Fin N, (if σ p.1 = σ p.2 then (1 : ℝ) else 0))

/-- Definitional expansion of `pottsBiasedPartition`. -/
theorem pottsBiasedPartition_def (N κ : ℕ) (β γ : ℝ) (g : Fin N × Fin N → ℝ) :
    pottsBiasedPartition N κ β γ g = ∑ σ : Fin N → Fin κ, Real.exp (β * pottsHamiltonian g σ +
      (β * γ / (N : ℝ)) * ∑ p : Fin N × Fin N, (if σ p.1 = σ p.2 then (1 : ℝ) else 0)) := by
  rfl

/-- The quenched Potts free energy per spin with color-coincidence bias $\gamma$:
$F_N(\beta, \gamma) = N^{-1} \mathbb{E} \log Z_N(\beta, \gamma; g)$. -/
noncomputable def pottsBiasedFreeEnergy (N κ : ℕ) (β γ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ g, Real.log (pottsBiasedPartition N κ β γ g) ∂skCouplingMeasure N

/-- Definitional expansion of `pottsBiasedFreeEnergy`. -/
theorem pottsBiasedFreeEnergy_def (N κ : ℕ) (β γ : ℝ) :
    pottsBiasedFreeEnergy N κ β γ =
      (N : ℝ)⁻¹ * ∫ g, Real.log (pottsBiasedPartition N κ β γ g) ∂skCouplingMeasure N := by rfl

/-- Strict positivity of `pottsBiasedPartition` whenever `1 ≤ κ`. -/
theorem pottsBiasedPartition_pos {N κ : ℕ} (hκ : 1 ≤ κ) (β γ : ℝ) (g : Fin N × Fin N → ℝ) :
    0 < pottsBiasedPartition N κ β γ g := by
  have hne : Nonempty (Fin N → Fin κ) := ⟨fun _ ↦ ⟨0, hκ⟩⟩
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Integrability of `g ↦ Real.log (pottsBiasedPartition N κ β γ g)` under `skCouplingMeasure N`
for all `N, κ : ℕ` and `β, γ : ℝ`. -/
theorem integrable_log_pottsBiasedPartition (N κ : ℕ) (β γ : ℝ) :
    Integrable (fun g ↦ Real.log (pottsBiasedPartition N κ β γ g)) (skCouplingMeasure N) :=
  integrable_log_sum_exp_pottsHamiltonian_add (Finset.univ : Finset (Fin N → Fin κ)) β
    (fun σ ↦ (β * γ / (N : ℝ)) * ∑ p : Fin N × Fin N, (if σ p.1 = σ p.2 then (1 : ℝ) else 0))

/-- At zero bias $\gamma = 0$, `pottsBiasedPartition` reduces to `pottsPartition`. -/
@[simp, grind =] theorem pottsBiasedPartition_zero_bias (N κ : ℕ) (β : ℝ)
    (g : Fin N × Fin N → ℝ) : pottsBiasedPartition N κ β 0 g = pottsPartition N κ β g := by
  simp [pottsBiasedPartition_def, pottsPartition_def]

/-- At zero bias $\gamma = 0$, `pottsBiasedFreeEnergy` reduces to `pottsFreeEnergy`. -/
@[simp, grind =] theorem pottsBiasedFreeEnergy_zero_bias (N κ : ℕ) (β : ℝ) :
    pottsBiasedFreeEnergy N κ β 0 = pottsFreeEnergy N κ β := by
  simp [pottsBiasedFreeEnergy_def, pottsFreeEnergy_def]

/-- At infinite temperature ($\beta = 0$), `pottsBiasedFreeEnergy N κ 0 γ = Real.log κ` whenever
`1 ≤ N` and `1 ≤ κ`. -/
theorem pottsBiasedFreeEnergy_zero_temp {N κ : ℕ} (hN : 1 ≤ N) (hκ : 1 ≤ κ) (γ : ℝ) :
    pottsBiasedFreeEnergy N κ 0 γ = Real.log κ := by
  have h0 (g : Fin N × Fin N → ℝ) : pottsBiasedPartition N κ 0 γ g = pottsPartition N κ 0 g := by
    simp [pottsBiasedPartition_def]
  simp_rw [pottsBiasedFreeEnergy_def, h0, ← pottsFreeEnergy_def]
  exact pottsFreeEnergy_zero_temp hN hκ

end PottsModel

/-! ### Exact $\kappa = 2$ Sherrington–Kirkpatrick bridge -/

section TwoColorSKBridge

/-- Canonical bijection `Bool ≃ Fin 2` mapping `false ↦ 0` and `true ↦ 1`. -/
@[expose] def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation `boolEquivFinTwo false = 0`. -/
@[simp, grind =] theorem boolEquivFinTwo_false : boolEquivFinTwo false = 0 := rfl

/-- Evaluation `boolEquivFinTwo true = 1`. -/
@[simp, grind =] theorem boolEquivFinTwo_true : boolEquivFinTwo true = 1 := rfl

/-- Inverse evaluation `boolEquivFinTwo.symm 0 = false`. -/
@[simp, grind =] theorem boolEquivFinTwo_symm_zero : boolEquivFinTwo.symm 0 = false := rfl

/-- Inverse evaluation `boolEquivFinTwo.symm 1 = true`. -/
@[simp, grind =] theorem boolEquivFinTwo_symm_one : boolEquivFinTwo.symm 1 = true := rfl

/-- Two-color Kronecker delta identity in terms of $\pm 1$ Ising spins:
$\mathbf{1}_{\{b_1 = b_2\}} = (s(b_1) s(b_2) + 1) / 2$. -/
theorem ite_boolEquivFinTwo_eq (b₁ b₂ : Bool) :
    (if boolEquivFinTwo b₁ = boolEquivFinTwo b₂ then (1 : ℝ) else 0) =
      (isingSpin b₁ * isingSpin b₂ + 1) / 2 := by
  cases b₁ <;> cases b₂ <;> norm_num

private lemma coeff_two_color_eq_sk (N : ℕ) (β : ℝ) :
    β / (2 * Real.sqrt (N : ℝ)) = (β / Real.sqrt 2) * (Real.sqrt (2 * (N : ℝ)))⁻¹ := by
  rw [Real.sqrt_mul zero_le_two (N : ℝ)]
  nth_rw 1 [← Real.mul_self_sqrt zero_le_two]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma ising_sum_eq_skPartition (N : ℕ) (β : ℝ) (g : Fin N × Fin N → ℝ) :
    (∑ σ : Fin N → Bool, Real.exp ((β / (2 * Real.sqrt (N : ℝ))) *
      ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2))) =
        skPartition N (β / Real.sqrt 2) 0 g := by
  rw [skPartition_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [zero_mul, add_zero, skHamiltonian_def, ← mul_assoc, ← coeff_two_color_eq_sk]

/-- **Two-color Potts to Ising spin-glass free energy identity**: for all `N : ℕ` and `β : ℝ`, the
$\kappa = 2$ Potts free energy equals the quenched log-partition integral over $\pm 1$ Ising spins
at effective coupling scale $\beta / (2 \sqrt{N})$. -/
theorem pottsFreeEnergy_two_eq_ising_sum (N : ℕ) (β : ℝ) :
    pottsFreeEnergy N 2 β = (N : ℝ)⁻¹ * ∫ g, Real.log (∑ σ : Fin N → Bool,
      Real.exp ((β / (2 * Real.sqrt (N : ℝ))) *
        ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2)))
          ∂skCouplingMeasure N := by
  let shift (g : Fin N × Fin N → ℝ) : ℝ :=
    (β / (2 * Real.sqrt (N : ℝ))) * ∑ p : Fin N × Fin N, g p
  have hH (g : Fin N × Fin N → ℝ) (σ : Fin N → Bool) :
      β * pottsHamiltonian g (boolEquivFinTwo ∘ σ) =
        shift g + (β / (2 * Real.sqrt (N : ℝ))) *
          ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2) := by
    rw [pottsHamiltonian_def]
    simp_rw [Function.comp_apply, ite_boolEquivFinTwo_eq]
    have hsplit : (∑ p : Fin N × Fin N, g p * ((isingSpin (σ p.1) * isingSpin (σ p.2) + 1) / 2)) =
        2⁻¹ * (∑ p : Fin N × Fin N, g p) +
          2⁻¹ * ∑ p : Fin N × Fin N, g p * isingSpin (σ p.1) * isingSpin (σ p.2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsplit]
    dsimp only [shift]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hZ (g : Fin N × Fin N → ℝ) :
      Real.log (pottsPartition N 2 β g) =
        shift g + Real.log (skPartition N (β / Real.sqrt 2) 0 g) := by
    have heqv : pottsPartition N 2 β g =
        ∑ σ : Fin N → Bool, Real.exp (β * pottsHamiltonian g (boolEquivFinTwo ∘ σ)) := by
      rw [pottsPartition_def]
      exact ((Equiv.arrowCongr (Equiv.refl (Fin N)) boolEquivFinTwo).sum_comp
        (fun τ : Fin N → Fin 2 ↦ Real.exp (β * pottsHamiltonian g τ))).symm
    have hfac : pottsPartition N 2 β g =
        Real.exp (shift g) * skPartition N (β / Real.sqrt 2) 0 g := by
      rw [heqv, ← ising_sum_eq_skPartition]
      simp_rw [hH, Real.exp_add, ← Finset.mul_sum]
    rw [hfac, Real.log_mul (Real.exp_ne_zero _) (skPartition_pos N _ 0 g).ne', Real.log_exp]
  have hint_shift : Integrable shift (skCouplingMeasure N) :=
    (integrable_finsetSum _ fun p _ ↦ integrable_eval_skCoupling N p).const_mul _
  have hint_zero : (∫ g, shift g ∂skCouplingMeasure N) = 0 := by
    dsimp only [shift]
    rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ integrable_eval_skCoupling N p]
    simp [integral_eval_skCoupling]
  rw [pottsFreeEnergy_def]
  simp_rw [hZ, ising_sum_eq_skPartition]
  rw [integral_add hint_shift (integrable_log_skPartition N (β / Real.sqrt 2) 0),
    hint_zero, zero_add]

/-- **Exact bridge to `skQuenchedFreeEnergy`**: for all `N : ℕ` and `β : ℝ`,
`pottsFreeEnergy N 2 β = skQuenchedFreeEnergy N (β / Real.sqrt 2) 0`. -/
theorem pottsFreeEnergy_two_eq_skQuenchedFreeEnergy (N : ℕ) (β : ℝ) :
    pottsFreeEnergy N 2 β = skQuenchedFreeEnergy N (β / Real.sqrt 2) 0 := by
  rw [pottsFreeEnergy_two_eq_ising_sum, skQuenchedFreeEnergy_def]
  simp_rw [ising_sum_eq_skPartition]

end TwoColorSKBridge

/-! ### Color-proportion simplex and constrained free energy -/

section ColorConstrained

/-- Empirical proportion $N^{-1} \sum_{i=1}^N \mathbf{1}_{\{\sigma_i = k\}}$ of sites assigned
color `k` under configuration `σ : Fin N → Fin κ`. -/
noncomputable def pottsColorProp {N κ : ℕ} (σ : Fin N → Fin κ) (k : Fin κ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (if σ i = k then (1 : ℝ) else 0)

/-- Definitional expansion of `pottsColorProp`. -/
theorem pottsColorProp_def {N κ : ℕ} (σ : Fin N → Fin κ) (k : Fin κ) :
    pottsColorProp σ k = (N : ℝ)⁻¹ * ∑ i : Fin N, (if σ i = k then (1 : ℝ) else 0) := by rfl

/-- Nonnegativity of empirical color proportions `pottsColorProp σ k`. -/
theorem pottsColorProp_nonneg {N κ : ℕ} (σ : Fin N → Fin κ) (k : Fin κ) :
    0 ≤ pottsColorProp σ k := by
  rw [pottsColorProp_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases h : σ i = k <;> simp [h]

/-- Every empirical color proportion `pottsColorProp σ k` is bounded above by `1`. -/
theorem pottsColorProp_le_one {N κ : ℕ} (σ : Fin N → Fin κ) (k : Fin κ) :
    pottsColorProp σ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pottsColorProp_def]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [pottsColorProp_def, inv_mul_le_iff₀ hNpos, mul_one]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
    by_cases h : σ i = k <;> simp [h]

/-- For `1 ≤ N`, the empirical color proportions `pottsColorProp σ k` sum over `k : Fin κ`
to `1`. -/
theorem sum_pottsColorProp {N κ : ℕ} (hN : 1 ≤ N) (σ : Fin N → Fin κ) :
    ∑ k : Fin κ, pottsColorProp σ k = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hite (i : Fin N) : (∑ k : Fin κ, if σ i = k then (1 : ℝ) else 0) = 1 := by simp
  simp_rw [pottsColorProp_def, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [hite]; simp [hNne]

/-- The $\kappa$-color probability simplex
$\mathscr{D}_\kappa = \{d \in [0, 1]^\kappa \mid \sum_{k} d_k = 1\}$. -/
@[expose] def pottsColorSimplex (κ : ℕ) : Set (Fin κ → ℝ) :=
  {d | (∀ k, d k ∈ Set.Icc 0 1) ∧ ∑ k, d k = 1}

/-- Definitional expansion of `pottsColorSimplex`. -/
theorem pottsColorSimplex_def (κ : ℕ) :
    pottsColorSimplex κ = {d | (∀ k, d k ∈ Set.Icc 0 1) ∧ ∑ k, d k = 1} := rfl

/-- Membership characterization for `pottsColorSimplex κ`. -/
@[grind =] theorem mem_pottsColorSimplex_iff {κ : ℕ} {d : Fin κ → ℝ} :
    d ∈ pottsColorSimplex κ ↔ (∀ k, d k ∈ Set.Icc 0 1) ∧ ∑ k, d k = 1 := Iff.rfl

/-- For `1 ≤ N`, the empirical color proportion vector `pottsColorProp σ` belongs to
`pottsColorSimplex κ`. -/
theorem pottsColorProp_mem_pottsColorSimplex {N κ : ℕ} (hN : 1 ≤ N) (σ : Fin N → Fin κ) :
    pottsColorProp σ ∈ pottsColorSimplex κ :=
  ⟨fun k ↦ ⟨pottsColorProp_nonneg σ k, pottsColorProp_le_one σ k⟩, sum_pottsColorProp hN σ⟩

/-- Compactness of the color probability simplex `pottsColorSimplex κ` in `Fin κ → ℝ`. -/
theorem isCompact_pottsColorSimplex (κ : ℕ) : IsCompact (pottsColorSimplex κ) := by
  have heq : pottsColorSimplex κ =
      (Set.pi Set.univ fun _ : Fin κ ↦ Set.Icc (0 : ℝ) 1) ∩
        {d : Fin κ → ℝ | ∑ k, d k = 1} := by
    ext d; simp [mem_pottsColorSimplex_iff, Set.mem_Icc, Pi.le_def, forall_and]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

/-- The uniform color proportion vector $(1/\kappa, \dots, 1/\kappa) \in \mathbb{R}^\kappa$. -/
noncomputable def uniformColorProp (κ : ℕ) : Fin κ → ℝ := fun _ ↦ (κ : ℝ)⁻¹

/-- Definitional expansion of `uniformColorProp`. -/
theorem uniformColorProp_def (κ : ℕ) : uniformColorProp κ = fun _ ↦ (κ : ℝ)⁻¹ := by rfl

/-- Coordinate evaluation of `uniformColorProp`. -/
@[simp, grind =] theorem uniformColorProp_apply (κ : ℕ) (k : Fin κ) :
    uniformColorProp κ k = (κ : ℝ)⁻¹ := by rfl

/-- For `1 ≤ κ`, `uniformColorProp κ` lies in `pottsColorSimplex κ`. -/
theorem uniformColorProp_mem_pottsColorSimplex {κ : ℕ} (hκ : 1 ≤ κ) :
    uniformColorProp κ ∈ pottsColorSimplex κ := by
  have hκ1 : (1 : ℝ) ≤ κ := Nat.one_le_cast.mpr hκ
  have hκpos : (0 : ℝ) < κ := lt_of_lt_of_le zero_lt_one hκ1
  refine ⟨fun _ ↦ ⟨inv_nonneg.mpr hκpos.le, inv_le_one_of_one_le₀ hκ1⟩, ?_⟩; simp [hκpos.ne']

/-- Nonemptiness of `pottsColorSimplex κ` whenever `1 ≤ κ`. -/
theorem pottsColorSimplex_nonempty {κ : ℕ} (hκ : 1 ≤ κ) : (pottsColorSimplex κ).Nonempty :=
  ⟨uniformColorProp κ, uniformColorProp_mem_pottsColorSimplex hκ⟩

/-- Negative membership witness: the zero vector never belongs to `pottsColorSimplex κ`. -/
theorem zero_notMem_pottsColorSimplex (κ : ℕ) : (0 : Fin κ → ℝ) ∉ pottsColorSimplex κ := by
  intro h; have hsum := h.2; simp at hsum

/-- Finite set $\Sigma_N(d, \varepsilon)$ of spin configurations `σ : Fin N → Fin κ` whose empirical
color proportions lie within $\ell^\infty$-distance $\varepsilon$ of $d$. -/
noncomputable def pottsConstrainedConfigs (N : ℕ) {κ : ℕ} (d : Fin κ → ℝ) (ε : ℝ) :
    Finset (Fin N → Fin κ) :=
  Finset.univ.filter fun σ ↦ ∀ k : Fin κ, |pottsColorProp σ k - d k| ≤ ε

/-- Definitional expansion of `pottsConstrainedConfigs`. -/
theorem pottsConstrainedConfigs_def (N : ℕ) {κ : ℕ} (d : Fin κ → ℝ) (ε : ℝ) :
    pottsConstrainedConfigs N d ε =
      Finset.univ.filter fun σ ↦ ∀ k : Fin κ, |pottsColorProp σ k - d k| ≤ ε := by rfl

/-- Membership characterization for `pottsConstrainedConfigs N d ε`. -/
@[grind =] theorem mem_pottsConstrainedConfigs_iff {N κ : ℕ} {d : Fin κ → ℝ} {ε : ℝ}
    {σ : Fin N → Fin κ} :
    σ ∈ pottsConstrainedConfigs N d ε ↔ ∀ k : Fin κ, |pottsColorProp σ k - d k| ≤ ε := by
  simp [pottsConstrainedConfigs_def]

/-- Monotonicity of `pottsConstrainedConfigs N d ε` in the tolerance radius `ε`. -/
theorem pottsConstrainedConfigs_mono (N : ℕ) {κ : ℕ} (d : Fin κ → ℝ) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : pottsConstrainedConfigs N d ε₁ ⊆ pottsConstrainedConfigs N d ε₂ := by
  intro σ hσ; rw [mem_pottsConstrainedConfigs_iff] at hσ ⊢; exact fun k ↦ (hσ k).trans hε

/-- Compactness of `pottsColorSimplex κ` yields a finite subset `s` of `pottsColorSimplex κ` whose
closed $\ell^\infty$-balls of radius `ε > 0` cover `pottsColorSimplex κ`. -/
theorem exists_finset_pottsColorSimplex_cover {κ : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (Fin κ → ℝ), (∀ d ∈ s, d ∈ pottsColorSimplex κ) ∧
      ∀ p ∈ pottsColorSimplex κ, ∃ d ∈ s, ∀ k : Fin κ, |p k - d k| ≤ ε := by
  classical
  obtain ⟨t, hcov⟩ := (isCompact_pottsColorSimplex κ).elim_finite_subcover
    (fun d : pottsColorSimplex κ ↦ Metric.ball d.1 ε) (fun _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self hε⟩)
  refine ⟨t.image Subtype.val, ?_, fun p hp ↦ ?_⟩
  · intro d hd
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
    exact x.2
  · obtain ⟨x, hxt, hp_ball⟩ := Set.mem_iUnion₂.mp (hcov hp)
    refine ⟨x.1, Finset.mem_image_of_mem _ hxt, fun k ↦ ?_⟩
    exact (Real.dist_eq (p k) (x.1 k)).symm.trans_le
      ((dist_le_pi_dist p x.1 k).trans (Metric.mem_ball.mp hp_ball).le)

/-- **Simplex covering of the full configuration space**: for `1 ≤ N`, any finite $\ell^\infty$
$\varepsilon$-net `s` of `pottsColorSimplex κ` covers `Finset.univ` by the union of
`pottsConstrainedConfigs N d ε` over `d ∈ s`. -/
theorem univ_eq_biUnion_pottsConstrainedConfigs {N κ : ℕ} (hN : 1 ≤ N)
    (s : Finset (Fin κ → ℝ)) (ε : ℝ)
    (hcov : ∀ p ∈ pottsColorSimplex κ, ∃ d ∈ s, ∀ k : Fin κ, |p k - d k| ≤ ε) :
    (Finset.univ : Finset (Fin N → Fin κ)) =
      s.biUnion (fun d ↦ pottsConstrainedConfigs N d ε) := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_biUnion, mem_pottsConstrainedConfigs_iff, true_iff]
  exact hcov (pottsColorProp σ) (pottsColorProp_mem_pottsColorSimplex hN σ)

private lemma exists_config_card_eq :
    ∀ {κ N : ℕ} (w : Fin κ → ℕ), ∑ k : Fin κ, w k = N →
      ∃ σ : Fin N → Fin κ, ∀ k : Fin κ,
        (Finset.univ.filter fun i : Fin N ↦ σ i = k).card = w k
  | 0, N, w, hw => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hw; subst hw
      exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k⟩
  | κ + 1, N, w, hw => by
      rw [Fin.sum_univ_castSucc] at hw
      set M := ∑ j : Fin κ, w j.castSucc
      have hMN : M ≤ N := by omega
      obtain ⟨σ₀, hσ₀⟩ := exists_config_card_eq (fun j : Fin κ ↦ w j.castSucc) rfl
      let σ : Fin N → Fin (κ + 1) := fun i ↦
        if hi : i.1 < M then (σ₀ ⟨i.1, hi⟩).castSucc else Fin.last κ
      refine ⟨σ, fun k ↦ k.lastCases ?_ (fun j ↦ ?_)⟩
      · have hfilt : (Finset.univ.filter fun i : Fin N ↦ σ i = Fin.last κ) =
            Finset.univ.filter fun i : Fin N ↦ ¬ i.1 < M := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ]
          split_ifs with hi <;> simp [Fin.castSucc_ne_last, hi]
        have hlt_eq : (Finset.univ.filter fun i : Fin N ↦ i.1 < M) =
            Finset.univ.map (Fin.castLEEmb hMN) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
        have hlt_card : (Finset.univ.filter fun i : Fin N ↦ i.1 < M).card = M := by
          rw [hlt_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have htot := Finset.card_filter_add_card_filter_not (p := fun i : Fin N ↦ i.1 < M)
          (s := (Finset.univ : Finset (Fin N)))
        rw [Finset.card_univ, Fintype.card_fin, hlt_card] at htot
        rw [hfilt]; omega
      · have hmap : (Finset.univ.filter fun i : Fin N ↦ σ i = j.castSucc) =
            (Finset.univ.filter fun u : Fin M ↦ σ₀ u = j).map (Fin.castLEEmb hMN) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castLEEmb_apply, σ]
          refine ⟨fun hi ↦ ?_, ?_⟩
          · split_ifs at hi with hlt
            · exact ⟨⟨i.1, hlt⟩, Fin.castSucc_inj.mp hi, Fin.ext rfl⟩
            · exact ((Fin.castSucc_ne_last j).symm hi).elim
          · rintro ⟨u, hu, rfl⟩; simp [u.2, hu]
        rw [hmap, Finset.card_map, hσ₀ j]

/-- **Eventual nonemptiness of `pottsConstrainedConfigs`**: for `1 ≤ κ`, every target proportion
`d ∈ pottsColorSimplex κ`, and every tolerance `0 < ε`, the constrained configuration set
`pottsConstrainedConfigs N d ε` is nonempty for all sufficiently large `N`. -/
theorem eventually_pottsConstrainedConfigs_nonempty {κ : ℕ} (hκ : 1 ≤ κ) {d : Fin κ → ℝ}
    (hd : d ∈ pottsColorSimplex κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (pottsConstrainedConfigs N d ε).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : κ ≠ 0)
  rw [Filter.eventually_atTop]
  refine ⟨max 1 ⌈((m + 1 : ℕ) : ℝ) / ε⌉₊, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hceil : ((m + 1 : ℕ) : ℝ) / ε ≤ N :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  have hbound : ((m + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNpos]
    have hmul := (div_le_iff₀ hε).mp hceil
    linarith
  set S : ℕ := ∑ j : Fin m, ⌊(N : ℝ) * d j.castSucc⌋₊
  have hS_real : (S : ℝ) ≤ ∑ j : Fin m, (N : ℝ) * d j.castSucc := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg hNpos.le (hd.1 j.castSucc).1)
  have hsum_d : (∑ j : Fin m, (N : ℝ) * d j.castSucc) + (N : ℝ) * d (Fin.last m) = N := by
    rw [← Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) ↦ (N : ℝ) * d k),
      ← Finset.mul_sum, hd.2, mul_one]
  have hS_le_N : S ≤ N := by
    have hle : (S : ℝ) ≤ (N : ℝ) :=
      hS_real.trans (by linarith [mul_nonneg hNpos.le (hd.1 (Fin.last m)).1])
    exact Nat.cast_le.mp hle
  let w : Fin (m + 1) → ℕ :=
    Fin.lastCases (N - S) (fun j ↦ ⌊(N : ℝ) * d j.castSucc⌋₊)
  have hw_sum : ∑ k : Fin (m + 1), w k = N := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last]
    change S + (N - S) = N
    omega
  obtain ⟨σ, hσ⟩ := exists_config_card_eq w hw_sum
  refine ⟨σ, mem_pottsConstrainedConfigs_iff.mpr fun k ↦ ?_⟩
  have hprop (l : Fin (m + 1)) : pottsColorProp σ l = (N : ℝ)⁻¹ * (w l : ℝ) := by
    rw [pottsColorProp_def, ← hσ l, Finset.card_filter]
    simp
  rw [hprop k]
  refine k.lastCases ?_ (fun j ↦ ?_)
  · simp only [w, Fin.lastCases_last]
    have hdiff : ((N - S : ℕ) : ℝ) - (N : ℝ) * d (Fin.last m) =
        ∑ j : Fin m, ((N : ℝ) * d j.castSucc - (⌊(N : ℝ) * d j.castSucc⌋₊ : ℝ)) := by
      rw [Nat.cast_sub hS_le_N, Finset.sum_sub_distrib, ← Nat.cast_sum]
      change (N : ℝ) - (S : ℝ) - (N : ℝ) * d (Fin.last m) =
        (∑ j : Fin m, (N : ℝ) * d j.castSucc) - (S : ℝ)
      linarith
    have hdiff_nn : 0 ≤ ((N - S : ℕ) : ℝ) - (N : ℝ) * d (Fin.last m) := by
      rw [hdiff]
      exact Finset.sum_nonneg fun j _ ↦
        sub_nonneg.mpr (Nat.floor_le (mul_nonneg hNpos.le (hd.1 j.castSucc).1))
    have hdiff_le : ((N - S : ℕ) : ℝ) - (N : ℝ) * d (Fin.last m) ≤ (m + 1 : ℕ) := by
      rw [hdiff]
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ ?_).trans ?_
      · linarith [Nat.lt_floor_add_one ((N : ℝ) * d j.castSucc)]
      · simp
    have hrew : (N : ℝ)⁻¹ * ((N - S : ℕ) : ℝ) - d (Fin.last m) =
        (((N - S : ℕ) : ℝ) - (N : ℝ) * d (Fin.last m)) / (N : ℝ) := by
      field_simp [hNpos.ne']
    rw [hrew, abs_of_nonneg (div_nonneg hdiff_nn hNpos.le)]
    exact (div_le_div_of_nonneg_right hdiff_le hNpos.le).trans hbound
  · simp only [w, Fin.lastCases_castSucc]
    have hfl_le : (⌊(N : ℝ) * d j.castSucc⌋₊ : ℝ) ≤ (N : ℝ) * d j.castSucc :=
      Nat.floor_le (mul_nonneg hNpos.le (hd.1 j.castSucc).1)
    have hlt_fl : (N : ℝ) * d j.castSucc - 1 ≤ (⌊(N : ℝ) * d j.castSucc⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) * d j.castSucc)]
    have hrew : (N : ℝ)⁻¹ * (⌊(N : ℝ) * d j.castSucc⌋₊ : ℝ) - d j.castSucc =
        ((⌊(N : ℝ) * d j.castSucc⌋₊ : ℝ) - (N : ℝ) * d j.castSucc) / (N : ℝ) := by
      field_simp [hNpos.ne']
    have habs : |(⌊(N : ℝ) * d j.castSucc⌋₊ : ℝ) - (N : ℝ) * d j.castSucc| ≤ (m + 1 : ℕ) := by
      have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hrew, abs_div, abs_of_pos hNpos]
    exact (div_le_div_of_nonneg_right habs hNpos.le).trans hbound

/-- **Finite-volume emptiness boundary witness**: at `N = 1`, `κ = 2`, target
`uniformColorProp 2 = (1/2, 1/2)`, and tolerance `ε = 1/4`,
`pottsConstrainedConfigs 1 (uniformColorProp 2) (1 / 4) = ∅`. -/
theorem pottsConstrainedConfigs_one_two_uniform_quarter_eq_empty :
    pottsConstrainedConfigs 1 (uniformColorProp 2) (1 / 4) = ∅ := by
  ext σ
  simp only [mem_pottsConstrainedConfigs_iff, Finset.notMem_empty, iff_false]
  intro h
  have h0 := h 0
  rw [pottsColorProp_def, uniformColorProp_apply] at h0
  simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] at h0
  by_cases hσ : σ 0 = 0 <;> simp [hσ] at h0 <;> norm_num at h0

/-- The color-constrained Potts partition function
$Z_N(\beta, d, \varepsilon; g) = \sum_{\sigma \in \Sigma_N(d, \varepsilon)}
\exp(\beta H_N(g, \sigma))$. -/
noncomputable def pottsConstrainedPartition (N : ℕ) {κ : ℕ} (β : ℝ) (d : Fin κ → ℝ) (ε : ℝ)
    (g : Fin N × Fin N → ℝ) : ℝ :=
  ∑ σ ∈ pottsConstrainedConfigs N d ε, Real.exp (β * pottsHamiltonian g σ)

/-- Definitional expansion of `pottsConstrainedPartition`. -/
theorem pottsConstrainedPartition_def (N : ℕ) {κ : ℕ} (β : ℝ) (d : Fin κ → ℝ) (ε : ℝ)
    (g : Fin N × Fin N → ℝ) :
    pottsConstrainedPartition N β d ε g =
      ∑ σ ∈ pottsConstrainedConfigs N d ε, Real.exp (β * pottsHamiltonian g σ) := by rfl

/-- The color-constrained quenched Potts free energy per spin
$F_N(\beta, d, \varepsilon) = N^{-1} \mathbb{E} \log Z_N(\beta, d, \varepsilon; g)$. -/
noncomputable def pottsConstrainedFreeEnergy (N : ℕ) {κ : ℕ} (β : ℝ) (d : Fin κ → ℝ)
    (ε : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ g, Real.log (pottsConstrainedPartition N β d ε g) ∂skCouplingMeasure N

/-- Definitional expansion of `pottsConstrainedFreeEnergy`. -/
theorem pottsConstrainedFreeEnergy_def (N : ℕ) {κ : ℕ} (β : ℝ) (d : Fin κ → ℝ) (ε : ℝ) :
    pottsConstrainedFreeEnergy N β d ε =
      (N : ℝ)⁻¹ * ∫ g, Real.log (pottsConstrainedPartition N β d ε g) ∂skCouplingMeasure N := by
  rfl

/-- When `pottsConstrainedConfigs N d ε = ∅`, `pottsConstrainedPartition` vanishes. -/
@[simp, grind =] theorem pottsConstrainedPartition_of_eq_empty {N κ : ℕ} (β : ℝ)
    {d : Fin κ → ℝ} {ε : ℝ} (h : pottsConstrainedConfigs N d ε = ∅)
    (g : Fin N × Fin N → ℝ) : pottsConstrainedPartition N β d ε g = 0 := by
  simp [pottsConstrainedPartition_def, h]

/-- When `pottsConstrainedConfigs N d ε = ∅`, `pottsConstrainedFreeEnergy` vanishes via
`Real.log 0 = 0`. -/
@[simp, grind =] theorem pottsConstrainedFreeEnergy_of_eq_empty {N κ : ℕ} (β : ℝ)
    {d : Fin κ → ℝ} {ε : ℝ} (h : pottsConstrainedConfigs N d ε = ∅) :
    pottsConstrainedFreeEnergy N β d ε = 0 := by simp [pottsConstrainedFreeEnergy_def, h]

/-- Strict positivity of `pottsConstrainedPartition` whenever `pottsConstrainedConfigs N d ε` is
nonempty. -/
theorem pottsConstrainedPartition_pos_of_nonempty {N κ : ℕ} (β : ℝ) {d : Fin κ → ℝ} {ε : ℝ}
    (hs : (pottsConstrainedConfigs N d ε).Nonempty) (g : Fin N × Fin N → ℝ) :
    0 < pottsConstrainedPartition N β d ε g := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs

/-- Integrability of `g ↦ Real.log (pottsConstrainedPartition N β d ε g)` under
`skCouplingMeasure N` for all `N, κ, β, d, ε`. -/
theorem integrable_log_pottsConstrainedPartition (N : ℕ) {κ : ℕ} (β : ℝ) (d : Fin κ → ℝ)
    (ε : ℝ) :
    Integrable (fun g ↦ Real.log (pottsConstrainedPartition N β d ε g)) (skCouplingMeasure N) := by
  simpa only [pottsConstrainedPartition_def, add_zero] using
    integrable_log_sum_exp_pottsHamiltonian_add (pottsConstrainedConfigs N d ε) β (fun _ ↦ 0)

/-- Whenever `pottsConstrainedConfigs N d ε` is nonempty, the constrained free energy is bounded
above by the unconstrained Potts free energy `pottsFreeEnergy N κ β`. -/
theorem pottsConstrainedFreeEnergy_le_pottsFreeEnergy {N κ : ℕ} (β : ℝ) {d : Fin κ → ℝ}
    {ε : ℝ} (hs : (pottsConstrainedConfigs N d ε).Nonempty) :
    pottsConstrainedFreeEnergy N β d ε ≤ pottsFreeEnergy N κ β := by
  rw [pottsConstrainedFreeEnergy_def, pottsFreeEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine integral_mono (integrable_log_pottsConstrainedPartition N β d ε)
    (integrable_log_pottsPartition N κ β) fun g ↦
      Real.log_le_log (pottsConstrainedPartition_pos_of_nonempty β hs g) ?_
  rw [pottsConstrainedPartition_def, pottsPartition_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Real.exp_nonneg _

/-- Monotonicity of `pottsConstrainedFreeEnergy` in the tolerance radius when the smaller
configuration set is nonempty. -/
theorem pottsConstrainedFreeEnergy_mono_eps {N κ : ℕ} (β : ℝ) {d : Fin κ → ℝ}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (hs : (pottsConstrainedConfigs N d ε₁).Nonempty) :
    pottsConstrainedFreeEnergy N β d ε₁ ≤ pottsConstrainedFreeEnergy N β d ε₂ := by
  rw [pottsConstrainedFreeEnergy_def, pottsConstrainedFreeEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine integral_mono (integrable_log_pottsConstrainedPartition N β d ε₁)
    (integrable_log_pottsConstrainedPartition N β d ε₂) fun g ↦
      Real.log_le_log (pottsConstrainedPartition_pos_of_nonempty β hs g) ?_
  rw [pottsConstrainedPartition_def, pottsConstrainedPartition_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (pottsConstrainedConfigs_mono N d hε)
    fun _ _ _ ↦ Real.exp_nonneg _

private lemma continuous_sup'_pottsHamiltonian {N κ : ℕ} (s : Finset (Fin N → Fin κ))
    (hs : s.Nonempty) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ s.sup' hs (fun σ ↦ pottsHamiltonian g σ)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton σ => simpa only [Finset.sup'_singleton] using continuous_pottsHamiltonian σ
  | cons σ t hσ ht ih => simp_rw [Finset.sup'_cons ht]; exact (continuous_pottsHamiltonian σ).sup ih

/-- Integrability of the finite-set ground-state maximum `g ↦ s.sup' hs (pottsHamiltonian g)`
under `skCouplingMeasure N`. -/
theorem integrable_sup'_pottsHamiltonian {N κ : ℕ} (s : Finset (Fin N → Fin κ))
    (hs : s.Nonempty) :
    Integrable (fun g ↦ s.sup' hs (fun σ ↦ pottsHamiltonian g σ)) (skCouplingMeasure N) := by
  have hdom : Integrable (fun g : Fin N × Fin N → ℝ ↦
      (Real.sqrt (N : ℝ))⁻¹ * ∑ p : Fin N × Fin N, |g p|) (skCouplingMeasure N) := by
    refine (integrable_finsetSum _ fun p _ ↦ ?_).const_mul _
    simpa [Real.norm_eq_abs] using (integrable_eval_skCoupling N p).norm
  refine hdom.mono' (continuous_sup'_pottsHamiltonian s hs).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_, ?_⟩
  · obtain ⟨σ₀, hσ₀⟩ := hs
    exact (neg_le_of_abs_le (abs_pottsHamiltonian_le g σ₀)).trans
      (Finset.le_sup' (f := fun σ ↦ pottsHamiltonian g σ) hσ₀)
  · exact Finset.sup'_le hs _ fun σ _ ↦ (le_abs_self _).trans (abs_pottsHamiltonian_le g σ)

private lemma mul_sup'_eq_sup'_mul {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {β : ℝ} (hβ : 0 ≤ β) (f : ι → ℝ) :
    β * s.sup' hs f = s.sup' hs (fun i ↦ β * f i) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hβ)
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · obtain ⟨i₀, hi₀⟩ := hs
    simpa using Finset.le_sup' (f := fun _ ↦ (0 : ℝ)) hi₀
  · rw [← le_div_iff₀' hβ_pos]
    exact Finset.sup'_le hs f fun i hi ↦
      (le_div_iff₀' hβ_pos).mpr (Finset.le_sup' (f := fun j ↦ β * f j) hi)

/-- **Zero-temperature ground-state lower bound on `pottsConstrainedFreeEnergy`**: for `1 ≤ N`,
`0 ≤ β`, and nonempty `pottsConstrainedConfigs N d ε`,
$\frac{\beta}{N} \mathbb{E} \max_{\sigma \in \Sigma_N(d, \varepsilon)} H_N(\sigma) \le
F_N(\beta, d, \varepsilon)$. -/
theorem pottsConstrainedFreeEnergy_ge_groundState {N κ : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {d : Fin κ → ℝ} {ε : ℝ} (hs : (pottsConstrainedConfigs N d ε).Nonempty) :
    (β / (N : ℝ)) * (∫ g, (pottsConstrainedConfigs N d ε).sup' hs
      (fun σ ↦ pottsHamiltonian g σ) ∂skCouplingMeasure N) ≤
        pottsConstrainedFreeEnergy N β d ε := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpt (g : Fin N × Fin N → ℝ) :
      β * (pottsConstrainedConfigs N d ε).sup' hs (fun σ ↦ pottsHamiltonian g σ) ≤
        Real.log (pottsConstrainedPartition N β d ε g) := by
    rw [mul_sup'_eq_sup'_mul hs hβ, pottsConstrainedPartition_def, ← Finset.logSumExp_def]
    exact Finset.sup'_le_logSumExp hs _
  have hmono := integral_mono
    ((integrable_sup'_pottsHamiltonian (pottsConstrainedConfigs N d ε) hs).const_mul β)
    (integrable_log_pottsConstrainedPartition N β d ε) hpt
  rw [integral_const_mul] at hmono
  rw [pottsConstrainedFreeEnergy_def, div_mul_eq_mul_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hNpos.le)

/-- **Zero-temperature ground-state upper bound on `pottsConstrainedFreeEnergy`**: for `1 ≤ N`,
`0 ≤ β`, and nonempty `pottsConstrainedConfigs N d ε`,
$F_N(\beta, d, \varepsilon) \le \frac{\beta}{N} \mathbb{E}
\max_{\sigma \in \Sigma_N(d, \varepsilon)} H_N(\sigma) +
\frac{\log |\Sigma_N(d, \varepsilon)|}{N}$. -/
theorem pottsConstrainedFreeEnergy_le_groundState_add {N κ : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {d : Fin κ → ℝ} {ε : ℝ} (hs : (pottsConstrainedConfigs N d ε).Nonempty) :
    pottsConstrainedFreeEnergy N β d ε ≤
      (β / (N : ℝ)) * (∫ g, (pottsConstrainedConfigs N d ε).sup' hs
        (fun σ ↦ pottsHamiltonian g σ) ∂skCouplingMeasure N) +
        Real.log ((pottsConstrainedConfigs N d ε).card : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint_sup :=
    (integrable_sup'_pottsHamiltonian (pottsConstrainedConfigs N d ε) hs).const_mul β
  have hpt (g : Fin N × Fin N → ℝ) :
      Real.log (pottsConstrainedPartition N β d ε g) ≤
        β * (pottsConstrainedConfigs N d ε).sup' hs (fun σ ↦ pottsHamiltonian g σ) +
          Real.log ((pottsConstrainedConfigs N d ε).card : ℝ) := by
    rw [mul_sup'_eq_sup'_mul hs hβ, pottsConstrainedPartition_def, ← Finset.logSumExp_def]
    exact Finset.logSumExp_le_sup'_add_log_card hs _
  have hmono := integral_mono (integrable_log_pottsConstrainedPartition N β d ε)
    (hint_sup.add (integrable_const _)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add hint_sup (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hmono
  rw [pottsConstrainedFreeEnergy_def]
  exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hNpos.le)).trans_eq
    (by field_simp [hNpos.ne'])

end ColorConstrained

end PaperLib.ProbabilityTheory
