module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.StatisticalMechanics.PottsSpinGlass.Model
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Potts Spin Glass Model: Balanced/Exact Sectors, Overlaps, and Gibbs Measures

Extended finite-volume definitions and identities for the mean-field $\kappa$-state Potts spin
glass on `Fin N → Fin κ` with independent standard Gaussian couplings on `Fin N × Fin N`, building
on `PaperLib.Probability.StatisticalMechanics.PottsSpinGlass.Model`:

1. **Gaussian coupling ensemble** (`ProbabilityTheory.skCouplingMeasure` via
   `PaperLib.Probability.StatisticalMechanics.PottsSpinGlass.Model`): coordinate moments and
   $L^2$ orthonormality.
2. **Balanced and zero-tolerance exact color-proportion sectors**
   (`ProbabilityTheory.pottsBalancedConfigs`, `PaperLib.ProbabilityTheory.pottsColorProp`,
   `PaperLib.ProbabilityTheory.pottsConstrainedConfigs`): balanced configurations ($N / \kappa$
   spins per state), equivalence with zero-tolerance `pottsConstrainedConfigs` at uniform
   proportions, nonemptiness when $\kappa \mid N$, and concrete `Fin 2` witnesses.
3. **Overlap matrices** (`ProbabilityTheory.pottsOverlap`): $\kappa \times \kappa$ empirical
   overlap matrices $R(\sigma, \tau)$, entrywise nonnegativity, transpose symmetry, and row,
   column, and total marginal sum identities on unconstrained and balanced sectors.
4. **Sector partition functions, free energies, and shift invariance**
   (`ProbabilityTheory.pottsPartitionOn`, `ProbabilityTheory.pottsFreeEnergyOn`,
   `ProbabilityTheory.balancedPottsPartition`, `ProbabilityTheory.balancedPottsFreeEnergy`,
   and bridges to `PaperLib.ProbabilityTheory.pottsConstrainedPartition` /
   `PaperLib.ProbabilityTheory.pottsConstrainedFreeEnergy` at `ε = 0`): positivity and logarithmic
   integrability of sector partition functions, bridge lemmas to upstream
   `pottsPartition`/`pottsFreeEnergy`, and shift invariance of quenched free energies.
5. **Ground-state energies, Gibbs weights, and zero-temperature limits**
   (`ProbabilityTheory.pottsGroundStateEnergyOn`, `ProbabilityTheory.pottsGroundStateEnergy`,
   `ProbabilityTheory.balancedPottsGroundStateEnergy`, `ProbabilityTheory.pottsGroundStateSet`,
   `ProbabilityTheory.pottsGibbsWeight`, `ProbabilityTheory.pottsGibbsExpect`): quenched
   ground-state energy sandwich bounds, finite- and infinite-$\beta$ Gibbs–Boltzmann weights and
   disorder-averaged quenched Gibbs expectations on `ℝ≥0∞`, measurability, and $\beta \to \infty$
   convergence.

## Main declarations (`namespace ProbabilityTheory`)

- **Coupling ensemble (`skCouplingMeasure`)**: `integral_eval_skCouplingMeasure`,
  `memLp_eval_two_skCouplingMeasure`, `integrable_eval_skCouplingMeasure`,
  `integral_eval_mul_skCouplingMeasure`.
- **Balanced and zero-tolerance sectors**: `mem_pottsConstrainedConfigs_zero_iff`,
  `pottsBalancedConfigs`, `pottsBalancedConfigs_def`, `mem_pottsBalancedConfigs_iff`,
  `pottsBalancedConfigs_eq_pottsConstrainedConfigs_zero`, `nonempty_pottsBalancedConfigs_mul`,
  `pottsColorProp_eq_of_mem_balanced`, `exists_mem_pottsBalancedConfigs_fin2`,
  `exists_not_mem_pottsBalancedConfigs_fin2`.
- **Overlap matrix**: `pottsOverlap`, `pottsOverlap_def`, `pottsOverlap_apply`,
  `pottsOverlap_nonneg`, `pottsOverlap_transpose`, `sum_row_pottsOverlap`, `sum_col_pottsOverlap`,
  `sum_sum_pottsOverlap`, `sum_row_pottsOverlap_of_mem_balanced`,
  `sum_col_pottsOverlap_of_mem_balanced`.
- **Sector partition functions and free energies**:
  `pottsPartitionOn`, `pottsPartitionOn_def`, `pottsPartitionOn_pos`, `pottsFreeEnergyOn`,
  `pottsFreeEnergyOn_def`, `pottsPartition_eq_pottsPartitionOn`, `balancedPottsPartition`,
  `balancedPottsPartition_def`, `pottsFreeEnergy_eq_pottsFreeEnergyOn`,
  `balancedPottsFreeEnergy`, `balancedPottsFreeEnergy_def`,
  `pottsConstrainedPartition_zero_eq_pottsPartitionOn`,
  `pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn`,
  `integrable_log_pottsPartitionOn`, `pottsFreeEnergyOn_add_shift`.
- **Ground states and Gibbs weights**: `pottsGroundStateEnergyOn`, `pottsGroundStateEnergyOn_def`,
  `pottsGroundStateEnergy`, `pottsGroundStateEnergy_def`, `balancedPottsGroundStateEnergy`,
  `balancedPottsGroundStateEnergy_def`,
  `pottsGroundStateEnergyOn_le_div_freeEnergyOn`,
  `div_freeEnergyOn_le_pottsGroundStateEnergyOn_add`, `pottsGroundStateSet`,
  `pottsGroundStateSet_def`, `pottsGibbsWeight`, `pottsGibbsWeight_def`,
  `pottsGibbsWeight_ne_top`, `pottsGibbsWeight_top_of_eq`, `pottsGibbsWeight_top_of_lt`,
  `pottsGibbsWeight_nonneg`, `sum_pottsGibbsWeight`, `pottsGibbsWeight_le_one`,
  `measurable_pottsGibbsWeight`, `pottsGibbsExpect`, `pottsGibbsExpect_def`,
  `tendsto_pottsGibbsWeight_nhds_top`, `tendsto_pottsGibbsWeight_atTop`,
  `tendsto_pottsGibbsExpect_nhds_top`, `tendsto_pottsGibbsExpect_atTop`.

Standard mean-field Potts spin glass carriers and thermodynamic identities following D. Panchenko,
*The Sherrington–Kirkpatrick Model* (Springer, 2013) and E. Bates and Y. Sohn, *Free energy in
multi-species mixed p-spin spherical and Potts spin glasses*, Commun. Math. Phys. 405 (2024),
corollaries and companion exposition:
- `\label{potts-defs:sec-overview}`: section overview and coupling space.
- `\label{potts-defs:def-configs-overlaps}`: `pottsBalancedConfigs`, `pottsOverlap`.
- `\label{potts-defs:prop-coupling-overlap}`: `integral_eval_skCouplingMeasure`,
  `memLp_eval_two_skCouplingMeasure`, `integrable_eval_skCouplingMeasure`,
  `integral_eval_mul_skCouplingMeasure`, `mem_pottsConstrainedConfigs_zero_iff`,
  `pottsBalancedConfigs_eq_pottsConstrainedConfigs_zero`, `nonempty_pottsBalancedConfigs_mul`,
  `pottsColorProp_eq_of_mem_balanced`, `exists_mem_pottsBalancedConfigs_fin2`,
  `exists_not_mem_pottsBalancedConfigs_fin2`, `pottsOverlap_nonneg`, `pottsOverlap_transpose`,
  `sum_row_pottsOverlap`, `sum_col_pottsOverlap`, `sum_sum_pottsOverlap`,
  `sum_row_pottsOverlap_of_mem_balanced`, `sum_col_pottsOverlap_of_mem_balanced`.
- `\label{potts-defs:def-hamiltonians-free-energy}`: `pottsPartitionOn`,
  `pottsFreeEnergyOn`, `balancedPottsPartition`,
  `balancedPottsFreeEnergy`, `pottsGroundStateEnergyOn`,
  `pottsGroundStateEnergy`, `balancedPottsGroundStateEnergy`.
- `\label{potts-defs:prop-hamiltonian-shift}`:
  `pottsPartition_eq_pottsPartitionOn`, `pottsFreeEnergy_eq_pottsFreeEnergyOn`,
  `pottsConstrainedPartition_zero_eq_pottsPartitionOn`,
  `pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn`,
  `pottsPartitionOn_pos`, `integrable_log_pottsPartitionOn`,
  `pottsFreeEnergyOn_add_shift`.
- `\label{potts-defs:def-gibbs-weights}`: `pottsGroundStateSet`, `pottsGibbsWeight`,
  `pottsGibbsExpect`.
- `\label{potts-defs:thm-zero-temp-gibbs}`:
  `pottsGroundStateEnergyOn_le_div_freeEnergyOn`,
  `div_freeEnergyOn_le_pottsGroundStateEnergyOn_add`, `pottsGibbsWeight_nonneg`,
  `sum_pottsGibbsWeight`, `pottsGibbsWeight_le_one`, `measurable_pottsGibbsWeight`,
  `tendsto_pottsGibbsWeight_nhds_top`, `tendsto_pottsGibbsWeight_atTop`,
  `tendsto_pottsGibbsExpect_nhds_top`, `tendsto_pottsGibbsExpect_atTop`.
-/

@[expose] public section

open Filter Matrix MeasureTheory PaperLib.ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Gaussian coupling measure and linear disorder fields -/

section CouplingMeasure

/-- Every coordinate coupling `g p` has mean zero under `skCouplingMeasure N`. -/
theorem integral_eval_skCouplingMeasure (N : ℕ) (p : Fin N × Fin N) :
    ∫ g, g p ∂skCouplingMeasure N = 0 := by
  rw [skCouplingMeasure_def, integral_eval]; exact integral_id_gaussianReal

/-- Every coordinate coupling `g p` belongs to $L^2$ under `skCouplingMeasure N`. -/
theorem memLp_eval_two_skCouplingMeasure (N : ℕ) (p : Fin N × Fin N) :
    MemLp (fun g : Fin N × Fin N → ℝ ↦ g p) 2 (skCouplingMeasure N) := by
  rw [skCouplingMeasure_def]
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p)

/-- Every coordinate coupling `g p` is integrable under `skCouplingMeasure N`. -/
theorem integrable_eval_skCouplingMeasure (N : ℕ) (p : Fin N × Fin N) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ g p) (skCouplingMeasure N) :=
  (memLp_eval_two_skCouplingMeasure N p).integrable one_le_two

/-- Coordinate couplings under `skCouplingMeasure N` are orthonormal in $L^2$. -/
theorem integral_eval_mul_skCouplingMeasure (N : ℕ) (p q : Fin N × Fin N) :
    ∫ g, g p * g q ∂skCouplingMeasure N = if p = q then 1 else 0 := by
  rcases eq_or_ne p q with rfl | hpq
  · simp only [↓reduceIte]; rw [skCouplingMeasure_def]
    have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p
    have heq : ∫ g, g p * g p ∂Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) =
        ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by
      calc
        ∫ g, g p * g p ∂Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
          = ∫ g, (fun x : ℝ ↦ x ^ 2) (g p)
              ∂Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) :=
            integral_congr_ae (Eventually.of_forall fun g ↦ by simp [sq])
        _ = ∫ x : ℝ, x ^ 2 ∂Measure.map (Function.eval p)
              (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) :=
            (integral_map hmp.measurable.aemeasurable
              (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable).symm
        _ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by rw [hmp.map_eq]
    rw [heq, TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  · simp only [hpq, ↓reduceIte]
    have hind : IndepFun (fun g : Fin N × Fin N → ℝ ↦ g p)
        (fun g : Fin N × Fin N → ℝ ↦ g q) (skCouplingMeasure N) := by
      rw [skCouplingMeasure_def]
      exact (iIndepFun_pi (μ := fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
        (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).indepFun hpq
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind
      (integrable_eval_skCouplingMeasure N p).aestronglyMeasurable
      (integrable_eval_skCouplingMeasure N q).aestronglyMeasurable,
      integral_eval_skCouplingMeasure N p, integral_eval_skCouplingMeasure N q, mul_zero]

private lemma integrable_pottsLinearField {N : ℕ} (w : Fin N × Fin N → ℝ) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ ∑ p : Fin N × Fin N, g p * w p)
      (skCouplingMeasure N) :=
  integrable_finsetSum Finset.univ fun p _ ↦
    (integrable_eval_skCouplingMeasure N p).mul_const (w p)

private lemma integral_pottsLinearField {N : ℕ} (w : Fin N × Fin N → ℝ) :
    ∫ g : Fin N × Fin N → ℝ, (∑ p : Fin N × Fin N, g p * w p) ∂skCouplingMeasure N = 0 := by
  rw [integral_finsetSum Finset.univ fun p _ ↦
    (integrable_eval_skCouplingMeasure N p).mul_const (w p)]
  simp [integral_mul_const, integral_eval_skCouplingMeasure]

end CouplingMeasure

/-! ### Spin configurations, magnetizations, and balanced sectors -/

section Configurations

/-- Exact-sector membership characterization for zero-tolerance `pottsConstrainedConfigs N d 0`. -/
lemma mem_pottsConstrainedConfigs_zero_iff {N κ : ℕ} {d : Fin κ → ℝ} {σ : Fin N → Fin κ} :
    σ ∈ pottsConstrainedConfigs N d 0 ↔ pottsColorProp σ = d := by
  rw [mem_pottsConstrainedConfigs_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [abs_nonpos_iff, sub_eq_zero]

/-- Finite set of balanced Potts configurations `σ : Fin N → Fin κ` (`card * κ = N`). -/
def pottsBalancedConfigs (N κ : ℕ) : Finset (Fin N → Fin κ) :=
  Finset.univ.filter fun σ ↦ ∀ a : Fin κ, (Finset.univ.filter fun i ↦ σ i = a).card * κ = N

/-- Definitional expansion of `pottsBalancedConfigs`. -/
lemma pottsBalancedConfigs_def (N κ : ℕ) : pottsBalancedConfigs N κ =
    Finset.univ.filter fun σ ↦ ∀ a : Fin κ, (Finset.univ.filter fun i ↦ σ i = a).card * κ = N :=
  rfl

/-- Membership characterization for `pottsBalancedConfigs`. -/
@[simp, grind =]
lemma mem_pottsBalancedConfigs_iff {N κ : ℕ} {σ : Fin N → Fin κ} : σ ∈ pottsBalancedConfigs N κ ↔
    ∀ a : Fin κ, (Finset.univ.filter fun i ↦ σ i = a).card * κ = N := by
  rw [pottsBalancedConfigs_def, Finset.mem_filter, and_iff_right (Finset.mem_univ σ)]

/-- Whenever `0 < N` and `0 < κ`, `pottsBalancedConfigs N κ` coincides with the zero-tolerance
uniform-color constrained sector `pottsConstrainedConfigs N (uniformColorProp κ) 0`. -/
theorem pottsBalancedConfigs_eq_pottsConstrainedConfigs_zero {N κ : ℕ} (hN : 0 < N)
    (hκ : 0 < κ) :
    pottsBalancedConfigs N κ = pottsConstrainedConfigs N (uniformColorProp κ) 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  ext σ
  rw [mem_pottsBalancedConfigs_iff, mem_pottsConstrainedConfigs_zero_iff, funext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [pottsColorProp_def, Finset.sum_boole, uniformColorProp_apply]
  constructor
  · intro hbal
    have hbal_r : ((Finset.univ.filter fun i ↦ σ i = a).card : ℝ) * (κ : ℝ) = (N : ℝ) := by
      exact_mod_cast hbal
    rw [← mul_one ((N : ℝ)⁻¹ * _), ← mul_inv_cancel₀ hκ0, ← mul_assoc, mul_assoc (N : ℝ)⁻¹,
      hbal_r, inv_mul_cancel₀ hN0, one_mul]
  · intro hprop
    have hprop_r : ((Finset.univ.filter fun i ↦ σ i = a).card : ℝ) * (κ : ℝ) = (N : ℝ) := by
      have h1 := congrArg (fun x : ℝ ↦ (N : ℝ) * (κ : ℝ) * x) hprop
      have hL : (N : ℝ) * (κ : ℝ) * ((N : ℝ)⁻¹ *
          ((Finset.univ.filter fun i ↦ σ i = a).card : ℝ)) =
          ((Finset.univ.filter fun i ↦ σ i = a).card : ℝ) * (κ : ℝ) := by
        field_simp [hN0]
      have hR : (N : ℝ) * (κ : ℝ) * (κ : ℝ)⁻¹ = (N : ℝ) := by field_simp [hκ0]
      linarith
    exact_mod_cast hprop_r

/-- Whenever `0 < κ`, `pottsBalancedConfigs (m * κ) κ` is nonempty. -/
theorem nonempty_pottsBalancedConfigs_mul (m : ℕ) {κ : ℕ} (hκ : 0 < κ) :
    (pottsBalancedConfigs (m * κ) κ).Nonempty := by
  let σ : Fin (m * κ) → Fin κ := fun i ↦ ⟨i.1 % κ, Nat.mod_lt i.1 hκ⟩
  refine ⟨σ, mem_pottsBalancedConfigs_iff.mpr fun a ↦ ?_⟩
  have hbij : Finset.univ.filter (fun i : Fin (m * κ) ↦ σ i = a) = Finset.univ.map
      ⟨fun q : Fin m ↦ finProdFinEquiv (q, a),
        fun q₁ q₂ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hi ↦ ?_, ?_⟩
    · obtain ⟨⟨q, r⟩, rfl⟩ := finProdFinEquiv.surjective i
      have hr : r = a := Fin.ext <| by
        have hmod : (q.1 * κ + r.1) % κ = r.1 := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
        have hi' : (q.1 * κ + r.1) % κ = a.1 := by simpa [σ, finProdFinEquiv, Fin.ext_iff] using hi
        exact hmod.symm.trans hi'
      subst hr; exact ⟨q, rfl⟩
    · rintro ⟨q, rfl⟩; ext; simp [σ, finProdFinEquiv, Nat.mod_eq_of_lt a.2]
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- Every balanced configuration (`0 < N`, `0 < κ`) has empirical color proportion `(κ : ℝ)⁻¹`. -/
theorem pottsColorProp_eq_of_mem_balanced {N κ : ℕ} (hN : 0 < N) (hκ : 0 < κ)
    {σ : Fin N → Fin κ} (hσ : σ ∈ pottsBalancedConfigs N κ) (a : Fin κ) :
    pottsColorProp σ a = (κ : ℝ)⁻¹ := by
  rw [pottsBalancedConfigs_eq_pottsConstrainedConfigs_zero hN hκ,
    mem_pottsConstrainedConfigs_zero_iff] at hσ
  rw [hσ, uniformColorProp_apply]

/-- Positive non-vacuity witness: `id ∈ pottsBalancedConfigs 2 2`. -/
theorem exists_mem_pottsBalancedConfigs_fin2 :
    ∃ σ : Fin 2 → Fin 2, σ ∈ pottsBalancedConfigs 2 2 := ⟨id, by decide⟩

/-- Negative separation witness: `(fun _ ↦ 0) ∉ pottsBalancedConfigs 2 2`. -/
theorem exists_not_mem_pottsBalancedConfigs_fin2 :
    ∃ σ : Fin 2 → Fin 2, σ ∉ pottsBalancedConfigs 2 2 := ⟨fun _ ↦ 0, by decide⟩

end Configurations

/-! ### Overlap matrices -/

section Overlap

/-- The $\kappa \times \kappa$ empirical overlap matrix $R(\sigma, \tau)$ with entries
$R(\sigma, \tau)_{a, b} = N^{-1} \#\{i \mid \sigma_i = a \wedge \tau_i = b\}$. -/
noncomputable def pottsOverlap {N κ : ℕ} (σ τ : Fin N → Fin κ) : Matrix (Fin κ) (Fin κ) ℝ :=
  Matrix.of fun a b ↦ (N : ℝ)⁻¹ * ((Finset.univ.filter fun i ↦ σ i = a ∧ τ i = b).card : ℝ)

/-- Definitional expansion of `pottsOverlap`. -/
lemma pottsOverlap_def {N κ : ℕ} (σ τ : Fin N → Fin κ) : pottsOverlap σ τ =
    Matrix.of fun a b ↦ (N : ℝ)⁻¹ * ((Finset.univ.filter fun i ↦ σ i = a ∧ τ i = b).card : ℝ) :=
  rfl

/-- Pointwise entry evaluation of `pottsOverlap`. -/
@[simp]
lemma pottsOverlap_apply {N κ : ℕ} (σ τ : Fin N → Fin κ) (a b : Fin κ) : pottsOverlap σ τ a b =
    (N : ℝ)⁻¹ * ((Finset.univ.filter fun i ↦ σ i = a ∧ τ i = b).card : ℝ) := rfl

/-- Every entry of `pottsOverlap σ τ` is nonnegative. -/
theorem pottsOverlap_nonneg {N κ : ℕ} (σ τ : Fin N → Fin κ) (a b : Fin κ) :
    0 ≤ pottsOverlap σ τ a b := by rw [pottsOverlap_apply]; positivity

/-- Transposing `pottsOverlap σ τ` swaps `σ` and `τ`. -/
theorem pottsOverlap_transpose {N κ : ℕ} (σ τ : Fin N → Fin κ) :
    (pottsOverlap σ τ)ᵀ = pottsOverlap τ σ := by
  ext a b
  have hcard : (Finset.univ.filter fun i : Fin N ↦ σ i = b ∧ τ i = a).card =
      (Finset.univ.filter fun i : Fin N ↦ τ i = a ∧ σ i = b).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  simp only [Matrix.transpose_apply, pottsOverlap_apply, hcard]

/-- Summing row `a` of `pottsOverlap σ τ` yields `pottsColorProp σ a`. -/
theorem sum_row_pottsOverlap {N κ : ℕ} (σ τ : Fin N → Fin κ) (a : Fin κ) :
    ∑ b : Fin κ, pottsOverlap σ τ a b = pottsColorProp σ a := by
  simp_rw [pottsOverlap_apply, ← Finset.mul_sum, pottsColorProp_def, Finset.sum_boole]; congr 1
  have hfilt : ∀ b : Fin κ, (Finset.univ.filter fun i : Fin N ↦ σ i = a ∧ τ i = b) =
      (Finset.univ.filter fun i : Fin N ↦ σ i = a).filter fun i ↦ τ i = b :=
    fun b ↦ by ext i; simp
  simp_rw [hfilt]
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := τ)
    (s := Finset.univ.filter fun i : Fin N ↦ σ i = a) (t := Finset.univ)
    fun i _ ↦ Finset.mem_univ (τ i)).symm

/-- Summing column `b` of `pottsOverlap σ τ` yields `pottsColorProp τ b`. -/
theorem sum_col_pottsOverlap {N κ : ℕ} (σ τ : Fin N → Fin κ) (b : Fin κ) :
    ∑ a : Fin κ, pottsOverlap σ τ a b = pottsColorProp τ b := by
  have htr : ∑ a : Fin κ, pottsOverlap σ τ a b = ∑ a : Fin κ, pottsOverlap τ σ b a :=
    Finset.sum_congr rfl fun a _ ↦ by rw [← pottsOverlap_transpose σ τ, Matrix.transpose_apply]
  exact htr.trans (sum_row_pottsOverlap τ σ b)

/-- For `0 < N`, all entries of `pottsOverlap σ τ` sum to `1`. -/
theorem sum_sum_pottsOverlap {N κ : ℕ} (hN : 0 < N) (σ τ : Fin N → Fin κ) :
    ∑ a : Fin κ, ∑ b : Fin κ, pottsOverlap σ τ a b = 1 := by
  simp_rw [sum_row_pottsOverlap, sum_pottsColorProp hN σ]

/-- When `σ ∈ pottsBalancedConfigs N κ` (`0 < N`, `0 < κ`), every row of `pottsOverlap σ τ` sums to
`(κ : ℝ)⁻¹`. -/
theorem sum_row_pottsOverlap_of_mem_balanced {N κ : ℕ} (hN : 0 < N) (hκ : 0 < κ)
    {σ : Fin N → Fin κ} (hσ : σ ∈ pottsBalancedConfigs N κ) (τ : Fin N → Fin κ) (a : Fin κ) :
    ∑ b : Fin κ, pottsOverlap σ τ a b = (κ : ℝ)⁻¹ := by
  rw [sum_row_pottsOverlap, pottsColorProp_eq_of_mem_balanced hN hκ hσ a]

/-- When `τ ∈ pottsBalancedConfigs N κ` (`0 < N`, `0 < κ`), every column of `pottsOverlap σ τ`
sums to `(κ : ℝ)⁻¹`. -/
theorem sum_col_pottsOverlap_of_mem_balanced {N κ : ℕ} (hN : 0 < N) (hκ : 0 < κ)
    (σ : Fin N → Fin κ) {τ : Fin N → Fin κ} (hτ : τ ∈ pottsBalancedConfigs N κ) (b : Fin κ) :
    ∑ a : Fin κ, pottsOverlap σ τ a b = (κ : ℝ)⁻¹ := by
  rw [sum_col_pottsOverlap, pottsColorProp_eq_of_mem_balanced hN hκ hτ b]

end Overlap

/-! ### Hamiltonian helpers -/

section Hamiltonians

private lemma pottsHamiltonian_eq_linearField {N κ : ℕ} (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Fin κ) : pottsHamiltonian g σ =
    ∑ p : Fin N × Fin N, g p * ((Real.sqrt (N : ℝ))⁻¹ * (if σ p.1 = σ p.2 then 1 else 0)) := by
  rw [pottsHamiltonian_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring

end Hamiltonians

/-! ### Partition functions and quenched free energies -/

section PartitionAndFreeEnergy

/-- Partition function $\sum_{\sigma \in S} \exp(\beta H(g, \sigma))$ on `S`. -/
noncomputable def pottsPartitionOn {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ) (β : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  ∑ σ ∈ S, Real.exp (β * H g σ)

/-- Definitional expansion of `pottsPartitionOn`. -/
lemma pottsPartitionOn_def {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ) (β : ℝ) (g : Fin N × Fin N → ℝ) :
    pottsPartitionOn S H β g = ∑ σ ∈ S, Real.exp (β * H g σ) := rfl

/-- On any nonempty finite subset `S`, `pottsPartitionOn S H β g` is strictly positive. -/
theorem pottsPartitionOn_pos {N κ : ℕ} {S : Finset (Fin N → Fin κ)} (hs : S.Nonempty)
    (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ) (β : ℝ) (g : Fin N × Fin N → ℝ) :
    0 < pottsPartitionOn S H β g :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs

/-- Quenched free energy density $N^{-1} \mathbb{E}[\log Z_S(\beta, g)]$ on `S`. -/
noncomputable def pottsFreeEnergyOn {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ) (β : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ g, Real.log (pottsPartitionOn S H β g) ∂skCouplingMeasure N

/-- Definitional expansion of `pottsFreeEnergyOn`. -/
lemma pottsFreeEnergyOn_def {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ) (β : ℝ) : pottsFreeEnergyOn S H β =
    (N : ℝ)⁻¹ * ∫ g, Real.log (pottsPartitionOn S H β g) ∂skCouplingMeasure N := rfl

/-- Bridge expressing `pottsPartition N κ β g` as
`pottsPartitionOn Finset.univ pottsHamiltonian`. -/
lemma pottsPartition_eq_pottsPartitionOn (N κ : ℕ) (β : ℝ) (g : Fin N × Fin N → ℝ) :
    pottsPartition N κ β g =
      pottsPartitionOn (Finset.univ : Finset (Fin N → Fin κ)) pottsHamiltonian β g := by
  rw [pottsPartition_def, pottsPartitionOn_def]

/-- Balanced-sector uncentered Potts partition function on `pottsBalancedConfigs N κ`. -/
noncomputable def balancedPottsPartition (N κ : ℕ) (β : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  pottsPartitionOn (pottsBalancedConfigs N κ) pottsHamiltonian β g

/-- Definitional expansion of `balancedPottsPartition`. -/
lemma balancedPottsPartition_def (N κ : ℕ) (β : ℝ) (g : Fin N × Fin N → ℝ) :
    balancedPottsPartition N κ β g =
      pottsPartitionOn (pottsBalancedConfigs N κ) pottsHamiltonian β g := rfl

/-- Bridge expressing `pottsFreeEnergy N κ β` as
`pottsFreeEnergyOn Finset.univ pottsHamiltonian`. -/
lemma pottsFreeEnergy_eq_pottsFreeEnergyOn (N κ : ℕ) (β : ℝ) : pottsFreeEnergy N κ β =
    pottsFreeEnergyOn (Finset.univ : Finset (Fin N → Fin κ)) pottsHamiltonian β := by
  rw [pottsFreeEnergy_def, pottsFreeEnergyOn_def]
  simp_rw [pottsPartition_eq_pottsPartitionOn]

/-- Balanced-sector quenched free energy density of the uncentered Potts model. -/
noncomputable def balancedPottsFreeEnergy (N κ : ℕ) (β : ℝ) : ℝ :=
  pottsFreeEnergyOn (pottsBalancedConfigs N κ) pottsHamiltonian β

/-- Definitional expansion of `balancedPottsFreeEnergy`. -/
lemma balancedPottsFreeEnergy_def (N κ : ℕ) (β : ℝ) : balancedPottsFreeEnergy N κ β =
    pottsFreeEnergyOn (pottsBalancedConfigs N κ) pottsHamiltonian β := rfl

/-- Bridge expressing `pottsConstrainedPartition N β d 0 g` as
`pottsPartitionOn (pottsConstrainedConfigs N d 0) pottsHamiltonian β g`. -/
lemma pottsConstrainedPartition_zero_eq_pottsPartitionOn (N : ℕ) {κ : ℕ} (β : ℝ)
    (d : Fin κ → ℝ) (g : Fin N × Fin N → ℝ) :
    pottsConstrainedPartition N β d 0 g =
      pottsPartitionOn (pottsConstrainedConfigs N d 0) pottsHamiltonian β g := by
  rw [pottsConstrainedPartition_def, pottsPartitionOn_def]

/-- Bridge expressing `pottsConstrainedFreeEnergy N β d 0` as
`pottsFreeEnergyOn (pottsConstrainedConfigs N d 0) pottsHamiltonian β`. -/
lemma pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn (N : ℕ) {κ : ℕ} (β : ℝ)
    (d : Fin κ → ℝ) :
    pottsConstrainedFreeEnergy N β d 0 =
      pottsFreeEnergyOn (pottsConstrainedConfigs N d 0) pottsHamiltonian β := by
  rw [pottsConstrainedFreeEnergy_def, pottsFreeEnergyOn_def]
  simp_rw [pottsConstrainedPartition_zero_eq_pottsPartitionOn]

/-- Logarithmic integrability of `pottsPartitionOn S H β` for linear disorder Hamiltonians. -/
theorem integrable_log_pottsPartitionOn {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ)
    (w : (Fin N → Fin κ) → Fin N × Fin N → ℝ)
    (hH : ∀ g σ, H g σ = ∑ p : Fin N × Fin N, g p * w σ p) (β : ℝ) :
    Integrable (fun g ↦ Real.log (pottsPartitionOn S H β g)) (skCouplingMeasure N) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨σ₀, hσ₀⟩
  · simp [pottsPartitionOn_def]
  · have hs : S.Nonempty := ⟨σ₀, hσ₀⟩
    have hmeas_H : ∀ σ : Fin N → Fin κ, Measurable (fun g ↦ H g σ) := fun σ ↦ by
      simp_rw [hH]
      exact Finset.measurable_fun_sum Finset.univ fun p _ ↦ (measurable_pi_apply p).mul_const _
    have hdom : Integrable
        (fun g ↦ Real.log S.card + ∑ τ ∈ S, |β * H g τ|) (skCouplingMeasure N) :=
      (integrable_const _).add <| integrable_finsetSum S fun τ _ ↦
        (by simp_rw [hH]; exact (integrable_pottsLinearField (w τ)).const_mul β :
          Integrable (fun g ↦ β * H g τ) (skCouplingMeasure N)).norm
    refine hdom.mono' (Real.measurable_log.comp
        (Finset.measurable_fun_sum S fun σ _ ↦ (hmeas_H σ).const_mul β |>.exp)).aestronglyMeasurable
      (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hZpos : 0 < pottsPartitionOn S H β g := pottsPartitionOn_pos hs H β g
    have hle_sum : ∀ σ ∈ S, |β * H g σ| ≤ ∑ τ ∈ S, |β * H g τ| := fun σ hσ ↦
      Finset.single_le_sum (f := fun τ ↦ |β * H g τ|) (fun _ _ ↦ abs_nonneg _) hσ
    have hlogS : 0 ≤ Real.log S.card :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Finset.Nonempty.card_pos hs))
    refine ⟨?_, ?_⟩
    · have hlow : β * H g σ₀ ≤ Real.log (pottsPartitionOn S H β g) :=
        (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
          (Finset.single_le_sum (f := fun σ ↦ Real.exp (β * H g σ))
            (fun _ _ ↦ (Real.exp_pos _).le) hσ₀))
      linarith [neg_abs_le (β * H g σ₀), hle_sum σ₀ hσ₀]
    · have hupZ : pottsPartitionOn S H β g ≤ (S.card : ℝ) * Real.exp (∑ τ ∈ S, |β * H g τ|) :=
        (Finset.sum_le_sum (g := fun _ ↦ Real.exp (∑ τ ∈ S, |β * H g τ|)) fun σ hσ ↦
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hle_sum σ hσ))).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
      have hup := (Real.log_le_log hZpos hupZ).trans_eq
        ((Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne').trans (by rw [Real.log_exp]))
      linarith

/-- Adding a zero-mean integrable configuration-independent random shift `c g` to a Hamiltonian
leaves `pottsFreeEnergyOn S · β` invariant. -/
theorem pottsFreeEnergyOn_add_shift {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (H₁ H₂ : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ)
    (c : (Fin N × Fin N → ℝ) → ℝ) (β : ℝ) (hshift : ∀ g σ, H₁ g σ = H₂ g σ + c g)
    (hc_int : Integrable c (skCouplingMeasure N))
    (hc_mean : ∫ g, c g ∂skCouplingMeasure N = 0)
    (hH₂ : Integrable (fun g ↦ Real.log (pottsPartitionOn S H₂ β g)) (skCouplingMeasure N)) :
    pottsFreeEnergyOn S H₁ β = pottsFreeEnergyOn S H₂ β := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [pottsFreeEnergyOn_def, pottsPartitionOn_def]
  · have hlog : ∀ g : Fin N × Fin N → ℝ, Real.log (pottsPartitionOn S H₁ β g) =
        β * c g + Real.log (pottsPartitionOn S H₂ β g) := fun g ↦ by
      have hpart : pottsPartitionOn S H₁ β g = Real.exp (β * c g) * pottsPartitionOn S H₂ β g := by
        simp_rw [pottsPartitionOn_def, hshift, mul_add, Real.exp_add, Finset.mul_sum,
          mul_comm (Real.exp (β * c g))]
      rw [hpart, Real.log_mul (Real.exp_pos _).ne' (pottsPartitionOn_pos hs H₂ β g).ne',
        Real.log_exp]
    rw [pottsFreeEnergyOn_def, pottsFreeEnergyOn_def]; simp_rw [hlog]
    rw [integral_add (hc_int.const_mul β) hH₂, integral_const_mul, hc_mean, mul_zero, zero_add]

end PartitionAndFreeEnergy

/-! ### Ground-state energies, Gibbs weights, and zero-temperature limits -/

section GroundStateAndGibbs

/-- Quenched ground-state energy density $N^{-1} \mathbb{E}[\max_{\sigma \in S} H(g, \sigma)]$ on
nonempty `S`. -/
noncomputable def pottsGroundStateEnergyOn {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (hs : S.Nonempty) (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ g, S.sup' hs (H g) ∂skCouplingMeasure N

/-- Definitional expansion of `pottsGroundStateEnergyOn`. -/
lemma pottsGroundStateEnergyOn_def {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (hs : S.Nonempty) (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ) :
    pottsGroundStateEnergyOn S hs H =
      (N : ℝ)⁻¹ * ∫ g, S.sup' hs (H g) ∂skCouplingMeasure N := rfl

/-- Quenched ground-state energy density of `pottsHamiltonian` on `Fin N → Fin κ`. -/
noncomputable def pottsGroundStateEnergy (N κ : ℕ) [NeZero κ] : ℝ :=
  pottsGroundStateEnergyOn (Finset.univ : Finset (Fin N → Fin κ)) Finset.univ_nonempty
    pottsHamiltonian

/-- Definitional expansion of `pottsGroundStateEnergy`. -/
lemma pottsGroundStateEnergy_def (N κ : ℕ) [NeZero κ] : pottsGroundStateEnergy N κ =
    pottsGroundStateEnergyOn (Finset.univ : Finset (Fin N → Fin κ)) Finset.univ_nonempty
      pottsHamiltonian := rfl

/-- Balanced-sector quenched ground-state energy density on `pottsBalancedConfigs (m * κ) κ`. -/
noncomputable def balancedPottsGroundStateEnergy (m κ : ℕ) [NeZero κ] : ℝ :=
  pottsGroundStateEnergyOn (pottsBalancedConfigs (m * κ) κ)
    (nonempty_pottsBalancedConfigs_mul m (NeZero.pos κ)) pottsHamiltonian

/-- Definitional expansion of `balancedPottsGroundStateEnergy`. -/
lemma balancedPottsGroundStateEnergy_def (m κ : ℕ) [NeZero κ] : balancedPottsGroundStateEnergy m κ =
    pottsGroundStateEnergyOn (pottsBalancedConfigs (m * κ) κ)
      (nonempty_pottsBalancedConfigs_mul m (NeZero.pos κ)) pottsHamiltonian := rfl

private lemma sup'_const_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {β : ℝ} (hβ : 0 ≤ β) (f : ι → ℝ) : s.sup' hs (fun x ↦ β * f x) = β * s.sup' hs f := by
  refine le_antisymm (s.sup'_le hs _ fun x hx ↦ mul_le_mul_of_nonneg_left (s.le_sup' f hx) hβ) ?_
  obtain ⟨x₀, hx₀, hmax⟩ := s.exists_mem_eq_sup' hs f
  simpa only [hmax] using s.le_sup' (fun x ↦ β * f x) hx₀

private lemma integrable_sup'_of_integrable {N κ : ℕ} (S : Finset (Fin N → Fin κ))
    (hs : S.Nonempty) (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ)
    (hH : ∀ σ ∈ S, Integrable (fun g ↦ H g σ) (skCouplingMeasure N)) :
    Integrable (fun g ↦ S.sup' hs (H g)) (skCouplingMeasure N) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hH a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun g ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (H g)) =
        fun g ↦ H g a ⊔ t.sup' hne (H g) from funext fun g ↦ Finset.sup'_cons hne _]
    exact (hH a (Finset.mem_cons_self a t)).sup (ih fun σ hσ ↦ hH σ (Finset.mem_cons_of_mem hσ))

private lemma integrable_log_pottsPartitionOn_of_integrable {N κ : ℕ}
    (S : Finset (Fin N → Fin κ)) (hs : S.Nonempty)
    (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ)
    (hH : ∀ σ ∈ S, Integrable (fun g ↦ H g σ) (skCouplingMeasure N))
    {β : ℝ} (hβ : 0 < β) :
    Integrable (fun g ↦ Real.log (pottsPartitionOn S H β g)) (skCouplingMeasure N) := by
  have hae : AEStronglyMeasurable
      (fun g ↦ Real.log (pottsPartitionOn S H β g)) (skCouplingMeasure N) :=
    (Real.measurable_log.comp_aemeasurable (Finset.aemeasurable_fun_sum S fun σ hσ ↦
      (hH σ hσ).aestronglyMeasurable.aemeasurable.const_mul β |>.exp)).aestronglyMeasurable
  have hdom : Integrable
      (fun g ↦ |β * S.sup' hs (H g)| + Real.log S.card) (skCouplingMeasure N) :=
    ((integrable_sup'_of_integrable S hs H hH).const_mul β).norm.add (integrable_const _)
  refine hdom.mono' hae (Eventually.of_forall fun g ↦ ?_)
  have hsup_mul : S.sup' hs (fun σ ↦ β * H g σ) = β * S.sup' hs (H g) :=
    sup'_const_mul S hs hβ.le (H g)
  have hlow : β * S.sup' hs (H g) ≤ Real.log (pottsPartitionOn S H β g) := by
    rw [pottsPartitionOn_def, ← hsup_mul, ← Finset.logSumExp_def]
    exact Finset.sup'_le_logSumExp hs fun σ ↦ β * H g σ
  have hup : Real.log (pottsPartitionOn S H β g) ≤ β * S.sup' hs (H g) + Real.log S.card := by
    rw [pottsPartitionOn_def, ← Finset.logSumExp_def, ← hsup_mul]
    exact Finset.logSumExp_le_sup'_add_log_card hs fun σ ↦ β * H g σ
  have hlogS : 0 ≤ Real.log S.card :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Finset.Nonempty.card_pos hs))
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (β * S.sup' hs (H g))],
    by linarith [le_abs_self (β * S.sup' hs (H g))]⟩

/-- Lower bound `pottsGroundStateEnergyOn S hs H ≤ pottsFreeEnergyOn S H β / β` for `0 < N`,
`0 < β`. -/
theorem pottsGroundStateEnergyOn_le_div_freeEnergyOn {N κ : ℕ} (hN : 0 < N)
    (S : Finset (Fin N → Fin κ)) (hs : S.Nonempty)
    (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ)
    (hH : ∀ σ ∈ S, Integrable (fun g ↦ H g σ) (skCouplingMeasure N))
    {β : ℝ} (hβ : 0 < β) : pottsGroundStateEnergyOn S hs H ≤ pottsFreeEnergyOn S H β / β := by
  have hN_nonneg : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_pos.mpr hN).le
  have hint := integral_mono ((integrable_sup'_of_integrable S hs H hH).const_mul β)
    (integrable_log_pottsPartitionOn_of_integrable S hs H hH hβ) fun g ↦ by
      rw [pottsPartitionOn_def, ← sup'_const_mul S hs hβ.le (H g), ← Finset.logSumExp_def]
      exact Finset.sup'_le_logSumExp hs fun σ ↦ β * H g σ
  rw [integral_const_mul] at hint
  rw [pottsGroundStateEnergyOn_def, pottsFreeEnergyOn_def, le_div_iff₀ hβ]
  exact (mul_le_mul_of_nonneg_left hint hN_nonneg).trans_eq' (by ring)

/-- Upper bound
`pottsFreeEnergyOn S H β / β ≤ pottsGroundStateEnergyOn S hs H + Real.log S.card / ((N : ℝ) * β)`
for `0 < N`, `0 < β`. -/
theorem div_freeEnergyOn_le_pottsGroundStateEnergyOn_add {N κ : ℕ} (hN : 0 < N)
    (S : Finset (Fin N → Fin κ)) (hs : S.Nonempty)
    (H : (Fin N × Fin N → ℝ) → (Fin N → Fin κ) → ℝ)
    (hH : ∀ σ ∈ S, Integrable (fun g ↦ H g σ) (skCouplingMeasure N))
    {β : ℝ} (hβ : 0 < β) : pottsFreeEnergyOn S H β / β ≤
      pottsGroundStateEnergyOn S hs H + Real.log S.card / ((N : ℝ) * β) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsup_int := integrable_sup'_of_integrable S hs H hH
  have hint := integral_mono (integrable_log_pottsPartitionOn_of_integrable S hs H hH hβ)
    ((hsup_int.const_mul β).add (integrable_const _)) fun g ↦ by
      dsimp only [Pi.add_apply]
      rw [pottsPartitionOn_def, ← Finset.logSumExp_def, ← sup'_const_mul S hs hβ.le (H g)]
      exact Finset.logSumExp_le_sup'_add_log_card hs fun σ ↦ β * H g σ
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (hsup_int.const_mul β) (integrable_const (Real.log S.card)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint
  rw [pottsGroundStateEnergyOn_def, pottsFreeEnergyOn_def, div_le_iff₀ hβ]
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
  field_simp [hNpos.ne', hβ.ne']

/-- Set of ground-state configurations maximizing `pottsHamiltonian g` on `Fin N → Fin κ`. -/
noncomputable def pottsGroundStateSet {N κ : ℕ} [NeZero κ] (g : Fin N × Fin N → ℝ) :
    Set (Fin N → Fin κ) :=
  {τ | pottsHamiltonian g τ =
    (Finset.univ : Finset (Fin N → Fin κ)).sup' Finset.univ_nonempty (pottsHamiltonian g)}

/-- Definitional expansion of `pottsGroundStateSet`. -/
lemma pottsGroundStateSet_def {N κ : ℕ} [NeZero κ] (g : Fin N × Fin N → ℝ) :
    (pottsGroundStateSet g : Set (Fin N → Fin κ)) = {τ | pottsHamiltonian g τ =
      (Finset.univ : Finset (Fin N → Fin κ)).sup' Finset.univ_nonempty (pottsHamiltonian g)} :=
  rfl

private lemma indicator_pottsGroundStateSet_eq {N κ : ℕ} [NeZero κ]
    (F : (Fin N × Fin N → ℝ) → ℝ) (σ : Fin N → Fin κ) :
    (fun g : Fin N × Fin N → ℝ ↦
      Set.indicator (pottsGroundStateSet (N := N) (κ := κ) g) (fun _ ↦ F g) σ) =
      Set.indicator {g : Fin N × Fin N → ℝ | σ ∈ pottsGroundStateSet (N := N) (κ := κ) g} F := by
  ext g; by_cases hσ : σ ∈ pottsGroundStateSet (N := N) (κ := κ) g
  · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (show g ∈ _ from hσ)]
  · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem (show g ∉ _ from hσ)]

private lemma ncard_pottsGroundStateSet_eq {N κ : ℕ} [NeZero κ] (g : Fin N × Fin N → ℝ)
    [DecidablePred fun τ : Fin N → Fin κ ↦ τ ∈ pottsGroundStateSet (N := N) (κ := κ) g] :
    Set.ncard (pottsGroundStateSet (N := N) (κ := κ) g) =
      (Finset.univ.filter fun τ : Fin N → Fin κ ↦
        τ ∈ pottsGroundStateSet (N := N) (κ := κ) g).card := by
  have hs : ((Finset.univ.filter fun τ : Fin N → Fin κ ↦
      τ ∈ pottsGroundStateSet (N := N) (κ := κ) g : Finset (Fin N → Fin κ)) :
      Set (Fin N → Fin κ)) = pottsGroundStateSet (N := N) (κ := κ) g := by ext τ; simp
  conv_lhs => rw [← hs]
  rw [Set.ncard_coe_finset]

/-- Gibbs–Boltzmann probability weight of `σ : Fin N → Fin κ` at inverse temperature `β : ℝ≥0∞`
under disorder `g : Fin N × Fin N → ℝ` (uniform over `pottsGroundStateSet g` when `β = ⊤`). -/
noncomputable def pottsGibbsWeight (N κ : ℕ) [NeZero κ] (β : ℝ≥0∞)
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) : ℝ :=
  if β = ⊤ then Set.indicator (pottsGroundStateSet (N := N) (κ := κ) g)
      (fun _ ↦ (Set.ncard (pottsGroundStateSet (N := N) (κ := κ) g) : ℝ)⁻¹) σ
  else (Finset.univ : Finset (Fin N → Fin κ)).softmax (fun τ ↦ β.toReal * pottsHamiltonian g τ) σ

/-- Definitional expansion of `pottsGibbsWeight`. -/
lemma pottsGibbsWeight_def (N κ : ℕ) [NeZero κ] (β : ℝ≥0∞) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Fin κ) : pottsGibbsWeight N κ β g σ = if β = ⊤ then
      Set.indicator (pottsGroundStateSet (N := N) (κ := κ) g)
        (fun _ ↦ (Set.ncard (pottsGroundStateSet (N := N) (κ := κ) g) : ℝ)⁻¹) σ
    else (Finset.univ : Finset (Fin N → Fin κ)).softmax
      (fun τ ↦ β.toReal * pottsHamiltonian g τ) σ := rfl

private lemma pottsGibbsWeight_top {N κ : ℕ} [NeZero κ]
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) : pottsGibbsWeight N κ ⊤ g σ =
    Set.indicator (pottsGroundStateSet (N := N) (κ := κ) g)
      (fun _ ↦ (Set.ncard (pottsGroundStateSet (N := N) (κ := κ) g) : ℝ)⁻¹) σ := by
  rw [pottsGibbsWeight_def]; simp only [↓reduceIte]

/-- Evaluation of `pottsGibbsWeight` at finite inverse temperature `β ≠ ⊤`. -/
lemma pottsGibbsWeight_ne_top {N κ : ℕ} [NeZero κ] {β : ℝ≥0∞} (hβ : β ≠ ⊤)
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) : pottsGibbsWeight N κ β g σ =
    (Finset.univ : Finset (Fin N → Fin κ)).softmax (fun τ ↦ β.toReal * pottsHamiltonian g τ) σ := by
  rw [pottsGibbsWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hβ]

/-- Evaluation of `pottsGibbsWeight` at `β = ⊤` on a ground-state maximizer. -/
lemma pottsGibbsWeight_top_of_eq {N κ : ℕ} [NeZero κ] (g : Fin N × Fin N → ℝ) {σ : Fin N → Fin κ}
    (hmax : pottsHamiltonian g σ =
      (Finset.univ : Finset (Fin N → Fin κ)).sup' Finset.univ_nonempty (pottsHamiltonian g)) :
    pottsGibbsWeight N κ ⊤ g σ = (Set.ncard (pottsGroundStateSet (N := N) (κ := κ) g) : ℝ)⁻¹ := by
  rw [pottsGibbsWeight_top, Set.indicator_of_mem (show σ ∈ pottsGroundStateSet g from hmax)]

/-- Evaluation of `pottsGibbsWeight` at `β = ⊤` on a strictly sub-optimal configuration. -/
lemma pottsGibbsWeight_top_of_lt {N κ : ℕ} [NeZero κ] (g : Fin N × Fin N → ℝ) {σ : Fin N → Fin κ}
    (hlt : pottsHamiltonian g σ <
      (Finset.univ : Finset (Fin N → Fin κ)).sup' Finset.univ_nonempty (pottsHamiltonian g)) :
    pottsGibbsWeight N κ ⊤ g σ = 0 := by
  rw [pottsGibbsWeight_top, Set.indicator_of_notMem (show σ ∉ pottsGroundStateSet g from hlt.ne)]

/-- Gibbs weights are nonnegative for all `β : ℝ≥0∞`, `g`, and `σ`. -/
theorem pottsGibbsWeight_nonneg (N κ : ℕ) [NeZero κ] (β : ℝ≥0∞)
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) : 0 ≤ pottsGibbsWeight N κ β g σ := by
  by_cases hβ : β = ⊤
  · subst hβ; rw [pottsGibbsWeight_top]
    by_cases hσ : σ ∈ pottsGroundStateSet (N := N) (κ := κ) g
    · rw [Set.indicator_of_mem hσ]; positivity
    · rw [Set.indicator_of_notMem hσ]
  · rw [pottsGibbsWeight_ne_top hβ]; exact Finset.softmax_nonneg Finset.univ _ σ

/-- Gibbs weights sum to `1` over `Fin N → Fin κ` for every `β : ℝ≥0∞` and `g`. -/
theorem sum_pottsGibbsWeight (N κ : ℕ) [NeZero κ] (β : ℝ≥0∞) (g : Fin N × Fin N → ℝ) :
    ∑ σ : Fin N → Fin κ, pottsGibbsWeight N κ β g σ = 1 := by
  by_cases hβ : β = ⊤
  · subst hβ
    classical
    simp_rw [pottsGibbsWeight_top]
    let s₀ : Finset (Fin N → Fin κ) :=
      Finset.univ.filter (· ∈ pottsGroundStateSet (N := N) (κ := κ) g)
    have hncard : Set.ncard (pottsGroundStateSet (N := N) (κ := κ) g) = s₀.card :=
      ncard_pottsGroundStateSet_eq g
    have hpos : 0 < s₀.card := by
      obtain ⟨σ₀, hσ₀, hmax⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty (α := Fin N → Fin κ)) (pottsHamiltonian g)
      exact Finset.card_pos.mpr ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hmax.symm⟩⟩
    have hsum : (∑ σ : Fin N → Fin κ, Set.indicator (pottsGroundStateSet (N := N) (κ := κ) g)
        (fun _ ↦ (Set.ncard (pottsGroundStateSet (N := N) (κ := κ) g) : ℝ)⁻¹) σ) =
        ∑ _ ∈ s₀, (s₀.card : ℝ)⁻¹ := by
      rw [← Finset.sum_subset (Finset.subset_univ s₀) fun σ _ hσ ↦
        Set.indicator_of_notMem (by simpa [s₀] using hσ) _]
      exact Finset.sum_congr rfl fun σ hσ ↦ by
        rw [Set.indicator_of_mem (by simpa [s₀] using hσ), hncard]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]
  · simp_rw [pottsGibbsWeight_ne_top hβ]; exact Finset.sum_softmax Finset.univ_nonempty _

/-- Every Gibbs weight is at most `1`. -/
theorem pottsGibbsWeight_le_one (N κ : ℕ) [NeZero κ] (β : ℝ≥0∞)
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) : pottsGibbsWeight N κ β g σ ≤ 1 :=
  (Finset.single_le_sum (fun τ _ ↦ pottsGibbsWeight_nonneg N κ β g τ)
    (Finset.mem_univ σ)).trans_eq (sum_pottsGibbsWeight N κ β g)

/-- For fixed `N, κ, β, σ`, `g ↦ pottsGibbsWeight N κ β g σ` is measurable. -/
theorem measurable_pottsGibbsWeight (N κ : ℕ) [NeZero κ] (β : ℝ≥0∞) (σ : Fin N → Fin κ) :
    Measurable (fun g : Fin N × Fin N → ℝ ↦ pottsGibbsWeight N κ β g σ) := by
  have hH : ∀ τ : Fin N → Fin κ, Measurable (fun g : Fin N × Fin N → ℝ ↦ pottsHamiltonian g τ) :=
    fun τ ↦ by
      simp_rw [pottsHamiltonian_eq_linearField]
      exact Finset.measurable_fun_sum Finset.univ fun p _ ↦ (measurable_pi_apply p).mul_const _
  by_cases hβ : β = ⊤
  · subst hβ
    classical
    simp_rw [pottsGibbsWeight_top]
    have hM : Measurable (fun g : Fin N × Fin N → ℝ ↦
        (Finset.univ : Finset (Fin N → Fin κ)).sup' Finset.univ_nonempty (pottsHamiltonian g)) := by
      suffices h : ∀ (s : Finset (Fin N → Fin κ)) (hs : s.Nonempty),
          Measurable (fun g : Fin N × Fin N → ℝ ↦ s.sup' hs (pottsHamiltonian g)) from
        h Finset.univ Finset.univ_nonempty
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hH a
      | cons a t hat hne ih =>
        rw [show (fun g : Fin N × Fin N → ℝ ↦
            (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (pottsHamiltonian g)) =
            fun g ↦ pottsHamiltonian g a ⊔ t.sup' hne (pottsHamiltonian g) from
          funext fun g ↦ Finset.sup'_cons hne _]
        exact (hH a).sup ih
    have hset : ∀ τ : Fin N → Fin κ,
        MeasurableSet {g : Fin N × Fin N → ℝ | τ ∈ pottsGroundStateSet (N := N) (κ := κ) g} :=
      fun τ ↦ measurableSet_eq_fun (hH τ) hM
    have hcard_meas : Measurable (fun g : Fin N × Fin N → ℝ ↦
        (Set.ncard (pottsGroundStateSet (N := N) (κ := κ) g) : ℝ)) := by
      rw [show (fun g : Fin N × Fin N → ℝ ↦
          (Set.ncard (pottsGroundStateSet (N := N) (κ := κ) g) : ℝ)) = fun g ↦ ∑ τ : Fin N → Fin κ,
            Set.indicator {g' | τ ∈ pottsGroundStateSet (N := N) (κ := κ) g'} (fun _ ↦ (1 : ℝ)) g
        from funext fun g ↦ by
          rw [ncard_pottsGroundStateSet_eq g, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases hτ : τ ∈ pottsGroundStateSet (N := N) (κ := κ) g
          · rw [Set.indicator_of_mem (show g ∈ _ from hτ)]; simp [hτ]
          · rw [Set.indicator_of_notMem (show g ∉ _ from hτ)]; simp [hτ]]
      exact Finset.measurable_fun_sum Finset.univ fun τ _ ↦ measurable_const.indicator (hset τ)
    rw [indicator_pottsGroundStateSet_eq]; exact hcard_meas.inv.indicator (hset σ)
  · simp_rw [pottsGibbsWeight_ne_top hβ, Finset.softmax_apply]
    exact ((hH σ).const_mul β.toReal).exp.div
      (Finset.measurable_fun_sum Finset.univ fun τ _ ↦ ((hH τ).const_mul β.toReal).exp)

/-- Disorder-averaged quenched Gibbs expectation
`∫ g, ∑ σ, f σ * pottsGibbsWeight N κ β g σ ∂skCouplingMeasure N` at inverse temperature
`β : ℝ≥0∞`. -/
noncomputable def pottsGibbsExpect (N κ : ℕ) [NeZero κ] (β : ℝ≥0∞)
    (f : (Fin N → Fin κ) → ℝ) : ℝ :=
  ∫ g, ∑ σ, f σ * pottsGibbsWeight N κ β g σ ∂skCouplingMeasure N

/-- Definitional expansion of `pottsGibbsExpect`. -/
lemma pottsGibbsExpect_def (N κ : ℕ) [NeZero κ] (β : ℝ≥0∞) (f : (Fin N → Fin κ) → ℝ) :
    pottsGibbsExpect N κ β f =
      ∫ g, ∑ σ, f σ * pottsGibbsWeight N κ β g σ ∂skCouplingMeasure N :=
  rfl

private lemma tendsto_pottsGibbsWeight_real_atTop (N κ : ℕ) [NeZero κ]
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) :
    Filter.Tendsto (fun r : ℝ ↦
        (Finset.univ : Finset (Fin N → Fin κ)).softmax (fun τ ↦ r * pottsHamiltonian g τ) σ)
      Filter.atTop (nhds (pottsGibbsWeight N κ ⊤ g σ)) := by
  let U : Finset (Fin N → Fin κ) := Finset.univ; have hU : U.Nonempty := Finset.univ_nonempty
  let Hneg : (Fin N → Fin κ) → ℝ := fun τ ↦ -pottsHamiltonian g τ
  simp_rw [show ∀ r : ℝ, (fun τ ↦ r * pottsHamiltonian g τ) = fun τ ↦ -(r * Hneg τ) from
    fun r ↦ by ext τ; simp [Hneg]]
  have hinf : U.inf' hU Hneg = -U.sup' hU (pottsHamiltonian g) := by
    refine le_antisymm ?_ (U.le_inf' hU _ fun τ hτ ↦ neg_le_neg (U.le_sup' (pottsHamiltonian g) hτ))
    obtain ⟨σ₀, hσ₀, hmax⟩ := U.exists_mem_eq_sup' hU (pottsHamiltonian g)
    have hle : U.inf' hU Hneg ≤ Hneg σ₀ := U.inf'_le Hneg hσ₀
    simp only [Hneg] at hle; rw [← hmax] at hle; exact hle
  rcases (U.le_sup' (pottsHamiltonian g) (Finset.mem_univ σ)).eq_or_lt with hmax | hlt
  · rw [pottsGibbsWeight_top_of_eq g hmax]
    have ht := Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' hU Hneg
      (by dsimp [Hneg]; rw [hinf, hmax])
    rwa [show {τ ∈ (U : Set (Fin N → Fin κ)) | Hneg τ = U.inf' hU Hneg} =
        pottsGroundStateSet (N := N) (κ := κ) g from by
      ext τ; rw [pottsGroundStateSet_def]; simp [U, Hneg, hinf]] at ht
  · rw [pottsGibbsWeight_top_of_lt g hlt]
    exact Finset.tendsto_softmax_neg_mul_atTop_of_gt hU Hneg (by rw [hinf]; exact neg_lt_neg hlt)

/-- As `β → ⊤` in `ℝ≥0∞`, `pottsGibbsWeight N κ β g σ` converges to
`pottsGibbsWeight N κ ⊤ g σ`. -/
theorem tendsto_pottsGibbsWeight_nhds_top (N κ : ℕ) [NeZero κ]
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) :
    Filter.Tendsto (fun β : ℝ≥0∞ ↦ pottsGibbsWeight N κ β g σ)
      (nhds ⊤) (nhds (pottsGibbsWeight N κ ⊤ g σ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_pottsGibbsWeight_real_atTop N κ g σ)) ε hε)
  let M : ℝ := max R 0 + 1; have hM : 0 < M := by positivity
  filter_upwards [eventually_gt_nhds (ENNReal.ofReal_lt_top (r := M))] with β hβ
  by_cases htop : β = ⊤
  · simpa [htop] using hε
  · rw [pottsGibbsWeight_ne_top htop]
    have hMlt : M < β.toReal := by
      simpa [ENNReal.toReal_ofReal hM.le] using ENNReal.toReal_strict_mono htop hβ
    exact hR β.toReal (by linarith [le_max_left R 0])

/-- Zero-temperature convergence of Gibbs weights along `Filter.atTop` in `ℝ`. -/
theorem tendsto_pottsGibbsWeight_atTop (N κ : ℕ) [NeZero κ]
    (g : Fin N × Fin N → ℝ) (σ : Fin N → Fin κ) :
    Filter.Tendsto (fun β : ℝ ↦ pottsGibbsWeight N κ (ENNReal.ofReal β) g σ)
      Filter.atTop (nhds (pottsGibbsWeight N κ ⊤ g σ)) :=
  (tendsto_pottsGibbsWeight_nhds_top N κ g σ).comp ENNReal.tendsto_ofReal_atTop

/-- As `β → ⊤` in `ℝ≥0∞`, `pottsGibbsExpect N κ β f` converges to `pottsGibbsExpect N κ ⊤ f`. -/
theorem tendsto_pottsGibbsExpect_nhds_top (N κ : ℕ) [NeZero κ] (f : (Fin N → Fin κ) → ℝ) :
    Filter.Tendsto (fun β : ℝ≥0∞ ↦ pottsGibbsExpect N κ β f)
      (nhds ⊤) (nhds (pottsGibbsExpect N κ ⊤ f)) := by
  simp_rw [pottsGibbsExpect_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun (β : ℝ≥0∞) (g : Fin N × Fin N → ℝ) ↦
      ∑ σ : Fin N → Fin κ, f σ * pottsGibbsWeight N κ β g σ)
    (f := fun g : Fin N × Fin N → ℝ ↦ ∑ σ : Fin N → Fin κ, f σ * pottsGibbsWeight N κ ⊤ g σ)
    (fun _ : Fin N × Fin N → ℝ ↦ ∑ σ : Fin N → Fin κ, |f σ|)
    (Eventually.of_forall fun β ↦ (Finset.measurable_fun_sum Finset.univ fun σ _ ↦
      measurable_const.mul (measurable_pottsGibbsWeight N κ β σ)).aestronglyMeasurable)
    (Eventually.of_forall fun β ↦ Eventually.of_forall fun g ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pottsGibbsWeight_nonneg N κ β g σ)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pottsGibbsWeight_le_one N κ β g σ)))
    (integrable_const _) (Eventually.of_forall fun g ↦ tendsto_finsetSum Finset.univ fun σ _ ↦
      (tendsto_pottsGibbsWeight_nhds_top N κ g σ).const_mul (f σ))

/-- Zero-temperature convergence of disorder-averaged quenched Gibbs expectations along
`Filter.atTop` in `ℝ`. -/
theorem tendsto_pottsGibbsExpect_atTop (N κ : ℕ) [NeZero κ] (f : (Fin N → Fin κ) → ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ pottsGibbsExpect N κ (ENNReal.ofReal β) f)
      Filter.atTop (nhds (pottsGibbsExpect N κ ⊤ f)) :=
  (tendsto_pottsGibbsExpect_nhds_top N κ f).comp ENNReal.tendsto_ofReal_atTop

end GroundStateAndGibbs

end ProbabilityTheory
