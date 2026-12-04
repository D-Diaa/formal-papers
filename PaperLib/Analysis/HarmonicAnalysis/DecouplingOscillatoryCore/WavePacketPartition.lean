module

public import PaperLib.Analysis.PDE.DispersiveDivergence.FractalMaximalKernel
public import PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.WavePacketBasis

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Schrödinger Wave-Packet Orthogonality and Dispersive $L^2$ Energy

This module develops $L^2$ wave-packet orthogonality and dispersive $L^2$ energy conservation
on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.schrodingerWavePacket_l2_bessel`,
  `schrodingerWavePacket_l2_orthogonality`: $\ell^2$ Bessel inequality and finite-sum
  almost-orthogonality bounds with dimension-explicit constants.
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.`
  `fourierDispersiveOp_l2_fixed_time_eq`, `fourierDispersiveOp_l2_fixed_time_le`,
  `fourierDispersiveOp_l2_spacetime_le`: fixed-time Plancherel identity and spacetime $L^2$ energy
  bounds for `PaperLib.DispersiveDivergence.fourierDispersiveOp`.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. (2)
  182 (2015), 351–389.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. (2) 189 (2019), 837–861.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology PaperLib
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

open PaperLib.DispersiveDivergence

section BesselAndOrthogonality

private lemma continuous_finset_prod' {ι E : Type*} [TopologicalSpace E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_schrodingerFreqPartition {n : ℕ} (R : ℝ) (θ : Fin n → ℤ) :
    Continuous (schrodingerFreqPartition n R θ) := by
  rw [show schrodingerFreqPartition n R θ = fun ξ ↦ ∏ i : Fin n,
      schrodingerUnitBump1D ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R)
    from funext (schrodingerFreqPartition_apply n R θ)]
  refine continuous_finset_prod' Finset.univ fun i _ ↦
    contDiff_schrodingerUnitBump1D.continuous.comp
      (((PiLp.continuous_apply 2 _ i).sub continuous_const).div_const _)

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show (-Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Bessel inequality for the Schrödinger wave-packet decomposition:
$\sum_{\theta \in \Theta_R} \sum_{v \in \mathbb{Z}^n} \|g_{\theta, v}\|_{L^2}^2 \le
  \|g\|_{L^2}^2$. -/
theorem schrodingerWavePacket_l2_bessel {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) :
    ∑ θ ∈ schrodingerCapGrid n R, ∑' v : Fin n → ℤ,
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 ≤
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hL : 0 < (2 * schrodingerCapScale R) ^ n := by positivity [schrodingerCapScale_pos hR0]
  have hg_sq : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) volume := by
    simpa using hg.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hcap_le : ∀ θ : Fin n → ℤ, ∑' v : Fin n → ℤ,
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 ≤
      ∫ ξ : EuclideanSpace ℝ (Fin n), (schrodingerFreqPartition n R θ ξ) * ‖g ξ‖ ^ 2 := fun θ ↦ by
    have hpt : ∀ v : Fin n → ℤ, ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 =
        ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 *
          ∫ ξ, (schrodingerEnlargedFreqCutoff n R θ ξ) ^ 2 := fun v ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [schrodingerWavePacket_apply, norm_mul, norm_mul, norm_exp_neg_I_mul_ofReal,
        mul_one, Complex.norm_real,
        Real.norm_of_nonneg (schrodingerEnlargedFreqCutoff_nonneg θ ξ), mul_pow]
    simp_rw [hpt, tsum_mul_right, schrodingerWavePacket_cap_parseval hR0 θ hg]
    calc (((2 * schrodingerCapScale R) ^ n)⁻¹ *
          ∫ ξ, ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ ^ 2) *
          ∫ ξ, (schrodingerEnlargedFreqCutoff n R θ ξ) ^ 2
        ≤ (((2 * schrodingerCapScale R) ^ n)⁻¹ *
            ∫ ξ, ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ ^ 2) *
            (2 * schrodingerCapScale R) ^ n :=
          mul_le_mul_of_nonneg_left (integral_enlargedFreqCutoff_sq_le hR0 θ)
            (mul_nonneg (inv_nonneg.mpr hL.le) (integral_nonneg fun _ ↦ sq_nonneg _))
      _ = ∫ ξ, ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ ^ 2 := by field_simp [hL.ne']
      _ ≤ ∫ ξ, (schrodingerFreqPartition n R θ ξ) * ‖g ξ‖ ^ 2 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (hg_sq.bdd_mul (continuous_schrodingerFreqPartition R θ).aestronglyMeasurable
              (ae_of_all _ fun ξ ↦ by
                rw [Real.norm_of_nonneg (schrodingerFreqPartition_nonneg θ ξ)]
                exact schrodingerFreqPartition_le_one θ ξ)) (ae_of_all _ fun ξ ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (schrodingerFreqPartition_nonneg θ ξ),
            mul_pow, sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (schrodingerFreqPartition_nonneg θ ξ)
              (schrodingerFreqPartition_le_one θ ξ)) (sq_nonneg _)
  have hint_g : ∀ θ ∈ schrodingerCapGrid n R,
      Integrable (fun ξ ↦ schrodingerFreqPartition n R θ ξ * ‖g ξ‖ ^ 2) volume := fun θ _ ↦
    hg_sq.bdd_mul (continuous_schrodingerFreqPartition R θ).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (schrodingerFreqPartition_nonneg θ ξ)]
        exact schrodingerFreqPartition_le_one θ ξ)
  calc ∑ θ ∈ schrodingerCapGrid n R, ∑' v : Fin n → ℤ,
        ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2
      ≤ ∑ θ ∈ schrodingerCapGrid n R, ∫ ξ, schrodingerFreqPartition n R θ ξ * ‖g ξ‖ ^ 2 :=
        Finset.sum_le_sum fun θ _ ↦ hcap_le θ
    _ = ∫ ξ, ∑ θ ∈ schrodingerCapGrid n R, schrodingerFreqPartition n R θ ξ * ‖g ξ‖ ^ 2 :=
        (integral_finsetSum _ hint_g).symm
    _ ≤ ∫ ξ, ‖g ξ‖ ^ 2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ξ ↦ Finset.sum_nonneg fun θ _ ↦
          mul_nonneg (schrodingerFreqPartition_nonneg θ ξ) (sq_nonneg _)) hg_sq
          (ae_of_all _ fun ξ ↦ ?_)
        dsimp only; rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (sum_schrodingerFreqPartition_le_one hR ξ)

/-- Finite-sum $L^2(\mathbb{R}^n)$ almost-orthogonality of Schrödinger wave packets:
$\|\sum_{(\theta, v) \in S} g_{\theta, v}\|_{L^2}^2 \le (8/3)^n \sum_{(\theta, v) \in S}
  \|g_{\theta, v}\|_{L^2}^2$. -/
theorem schrodingerWavePacket_l2_orthogonality {n : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (S : Finset ((Fin n → ℤ) × (Fin n → ℤ))) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖∑ p ∈ S, schrodingerWavePacket R g p.1 p.2 ξ‖ ^ 2 ≤
      (8 / 3 : ℝ) ^ n * ∑ p ∈ S,
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖schrodingerWavePacket R g p.1 p.2 ξ‖ ^ 2 := by
  let Sθ := S.image Prod.fst
  let Sv : (Fin n → ℤ) → Finset (Fin n → ℤ) := fun θ ↦ (S.filter (·.1 = θ)).image Prod.snd
  have hsplit : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ∑ p ∈ S, schrodingerWavePacket R g p.1 p.2 ξ =
        ∑ θ ∈ Sθ, ∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ := fun ξ ↦ by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := S) (t := Sθ) (g := Prod.fst)
      (fun (p : (Fin n → ℤ) × (Fin n → ℤ)) hp ↦ Finset.mem_image_of_mem _ hp)
      (fun p ↦ schrodingerWavePacket R g p.1 p.2 ξ)).symm
    refine h1.trans (Finset.sum_congr rfl fun θ _ ↦ ?_)
    have hinj : ∀ p₁ ∈ S.filter (fun p ↦ p.1 = θ), ∀ p₂ ∈ S.filter (fun p ↦ p.1 = θ),
        p₁.2 = p₂.2 → p₁ = p₂ := fun p₁ h1 p₂ h2 hsnd ↦ by
      rw [Finset.mem_filter] at h1 h2; exact Prod.ext (h1.2.trans h2.2.symm) hsnd
    refine ((Finset.sum_image (f := fun v ↦ schrodingerWavePacket R g θ v ξ)
      (fun p₁ h1 p₂ h2 h ↦ hinj p₁ h1 p₂ h2 h)).trans ?_).symm
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖∑ p ∈ S, schrodingerWavePacket R g p.1 p.2 ξ‖ ^ 2 ≤
        (2 : ℝ) ^ n * ∑ θ ∈ Sθ, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2 := fun ξ ↦ by
    rw [hsplit ξ]
    let A := Sθ.filter fun θ ↦ schrodingerEnlargedFreqCutoff n R θ ξ ≠ 0
    have hsub : ∑ θ ∈ Sθ, ∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ =
        ∑ θ ∈ A, ∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun θ hθ hnot ↦ ?_).symm
      have h0 : schrodingerEnlargedFreqCutoff n R θ ξ = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hθ, hne⟩)
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [schrodingerWavePacket_apply, h0, Complex.ofReal_zero, mul_zero]
    rw [hsub]
    have hcs : (∑ θ ∈ A, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖) ^ 2 ≤
        (A.card : ℝ) * ∑ θ ∈ A, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ))
        (fun θ ↦ ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖)
    calc ‖∑ θ ∈ A, ∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2
        ≤ (∑ θ ∈ A, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (A.card : ℝ) * ∑ θ ∈ A, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2 := hcs
      _ ≤ (2 : ℝ) ^ n * ∑ θ ∈ Sθ, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2 :=
          mul_le_mul (by exact_mod_cast card_filter_enlargedFreqCutoff_ne_zero_le hR Sθ ξ)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hcap : ∀ θ : Fin n → ℤ,
      ∫ ξ, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2 ≤
        (4 / 3 : ℝ) ^ n * ∑ v ∈ Sv θ, ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 := fun θ ↦ by
    have hlb : ∀ v : Fin n → ℤ,
        (3 / 4 : ℝ) ^ n * (2 * schrodingerCapScale R) ^ n *
            ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 ≤
          ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 := fun v ↦ by
      have hint : Integrable (fun ξ ↦ ‖schrodingerWavePacket R g θ v ξ‖ ^ 2) volume := by
        simpa using (memLp_schrodingerWavePacket hR g θ v).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top
      have hcap_m : MeasurableSet (schrodingerCap n R θ) := by
        rw [show schrodingerCap n R θ = ⋂ i : Fin n,
            {ξ : EuclideanSpace ℝ (Fin n) | |ξ i - schrodingerCapCenter n R θ i| ≤
              (3 / 4 : ℝ) * schrodingerCapScale R} from by ext ξ; simp [mem_schrodingerCap_iff]]
        exact MeasurableSet.iInter fun i ↦ (isClosed_le (continuous_abs.comp
          ((PiLp.continuous_apply 2 _ i).sub continuous_const)) continuous_const).measurableSet
      calc (3 / 4 : ℝ) ^ n * (2 * schrodingerCapScale R) ^ n *
              ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2
          = ∫ ξ in schrodingerCap n R θ, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 := by
            have hsc : 0 ≤ (3 / 4 : ℝ) ^ n * (2 * schrodingerCapScale R) ^ n := by
              have := schrodingerCapScale_pos hR; positivity
            rw [setIntegral_const, smul_eq_mul, Measure.real, volume_schrodingerCap hR θ,
              ENNReal.toReal_ofReal hsc]
        _ = ∫ ξ in schrodingerCap n R θ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 := by
            refine setIntegral_congr_fun hcap_m fun ξ hξ ↦ ?_
            rw [schrodingerWavePacket_apply, norm_mul, norm_mul, norm_exp_neg_I_mul_ofReal,
              mul_one, Complex.norm_real,
              Real.norm_of_nonneg (schrodingerEnlargedFreqCutoff_nonneg θ ξ),
              schrodingerEnlargedFreqCutoff_eq_one_of_mem hR hξ, mul_one]
        _ ≤ ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 :=
            setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)
    calc ∫ ξ, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2
        ≤ (2 * schrodingerCapScale R) ^ n * ∑ v ∈ Sv θ, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 :=
          schrodingerWavePacket_cap_finset_sum_le hR g θ (Sv θ)
      _ = ∑ v ∈ Sv θ, (2 * schrodingerCapScale R) ^ n * ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 :=
          Finset.mul_sum _ _ _
      _ = ∑ v ∈ Sv θ, (4 / 3 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n * (2 * schrodingerCapScale R) ^ n *
            ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          calc (2 * schrodingerCapScale R) ^ n * ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2
              = ((4 / 3 : ℝ) * (3 / 4)) ^ n * (2 * schrodingerCapScale R) ^ n *
                  ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 := by norm_num
            _ = (4 / 3 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n * (2 * schrodingerCapScale R) ^ n *
                  ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2) := by rw [mul_pow]; ring
      _ = (4 / 3 : ℝ) ^ n * ∑ v ∈ Sv θ,
            ((3 / 4 : ℝ) ^ n * (2 * schrodingerCapScale R) ^ n *
              ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 / 3 : ℝ) ^ n * ∑ v ∈ Sv θ, ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hlb v) (by positivity)
  have hint_lhs : Integrable (fun ξ ↦ ‖∑ p ∈ S,
    schrodingerWavePacket R g p.1 p.2 ξ‖ ^ 2) volume := by
    simpa using (memLp_finsetSum S fun p _ ↦
      memLp_schrodingerWavePacket hR g p.1 p.2).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top
  have hint_cap : ∀ θ ∈ Sθ,
      Integrable (fun ξ ↦ ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2) volume := fun θ _ ↦ by
    simpa using (memLp_finsetSum (Sv θ) fun v _ ↦
      memLp_schrodingerWavePacket hR g θ v).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top
  have hsum_rhs : ∑ θ ∈ Sθ, ∑ v ∈ Sv θ, ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 =
      ∑ p ∈ S, ∫ ξ, ‖schrodingerWavePacket R g p.1 p.2 ξ‖ ^ 2 := by
    refine Eq.trans (Finset.sum_congr rfl fun θ _ ↦ ?_) (Finset.sum_fiberwise_of_maps_to
      (s := S) (t := Sθ) (g := Prod.fst) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
      fun p ↦ ∫ ξ, ‖schrodingerWavePacket R g p.1 p.2 ξ‖ ^ 2)
    have hinj : ∀ p₁ ∈ S.filter (fun p ↦ p.1 = θ), ∀ p₂ ∈ S.filter (fun p ↦ p.1 = θ),
        p₁.2 = p₂.2 → p₁ = p₂ := fun p₁ h1 p₂ h2 hsnd ↦ by
      rw [Finset.mem_filter] at h1 h2; exact Prod.ext (h1.2.trans h2.2.symm) hsnd
    refine (Finset.sum_image (f := fun v ↦ ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2)
      (fun p₁ h1 p₂ h2 h ↦ hinj p₁ h1 p₂ h2 h)).trans ?_
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  calc ∫ ξ, ‖∑ p ∈ S, schrodingerWavePacket R g p.1 p.2 ξ‖ ^ 2
      ≤ ∫ ξ, (2 : ℝ) ^ n * ∑ θ ∈ Sθ, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2 :=
        integral_mono hint_lhs ((integrable_finsetSum Sθ hint_cap).const_mul ((2 : ℝ) ^ n)) hpt
    _ = (2 : ℝ) ^ n * ∑ θ ∈ Sθ, ∫ ξ, ‖∑ v ∈ Sv θ, schrodingerWavePacket R g θ v ξ‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum Sθ hint_cap]
    _ ≤ (2 : ℝ) ^ n * ∑ θ ∈ Sθ,
          ((4 / 3 : ℝ) ^ n * ∑ v ∈ Sv θ, ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ ↦ hcap θ) (by positivity)
    _ = (8 / 3 : ℝ) ^ n * ∑ p ∈ S, ∫ ξ, ‖schrodingerWavePacket R g p.1 p.2 ξ‖ ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow, hsum_rhs]; norm_num

end BesselAndOrthogonality

section DispersiveL2Energy

private lemma coeFn_fourierInv_of_integrable {n : ℕ}
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) (hvf : v =ᵐ[volume] f) :
    ((𝓕⁻ v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕⁻ v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    hf.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply v hf hvf φ

/-- Fixed-time Plancherel identity for `PaperLib.DispersiveDivergence.fourierDispersiveOp` on
$L^1 \cap L^2(\mathbb{R}^n)$:
$\|e^{i t \psi(|D|)} g\|_{L^2}^2 = (2\pi)^{-n} \|g\|_{L^2}^2$. -/
theorem fourierDispersiveOp_l2_fixed_time_eq {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ) (t : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖fourierDispersiveOp ψ t g x‖ ^ 2 =
      ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 := by
  let h_tw : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    Complex.exp (Complex.I * ↑(t * ψ ‖ξ‖)) * g ξ
  have htw_exp_aesm : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (Complex.I * ↑(t * ψ ‖ξ‖))) volume :=
    (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
        (hψ.comp continuous_norm.measurable))))).aestronglyMeasurable
  have htw_aesm : AEStronglyMeasurable h_tw volume := htw_exp_aesm.mul hg1.aestronglyMeasurable
  have htw_int : Integrable h_tw volume :=
    hg1.bdd_mul (c := 1) htw_exp_aesm
      (ae_of_all _ fun ξ ↦ by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  have htw_mem : MemLp h_tw 2 volume := by
    refine hg2.of_le_mul (c := 1) htw_aesm (ae_of_all _ fun ξ ↦ ?_)
    rw [one_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hdisp_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      fourierDispersiveOp ψ t g x =
        ((2 * Real.pi) ^ n : ℝ)⁻¹ * 𝓕⁻ h_tw ((2 * Real.pi)⁻¹ • x) := fun x ↦ by
    rw [fourierDispersiveOp_apply, Real.fourierInv_eq',
      ← Complex.real_smul]
    congr 1; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
      have hin : inner ℝ ξ ((2 * Real.pi)⁻¹ • x) = (2 * Real.pi)⁻¹ * inner ℝ x ξ := by
        rw [real_inner_smul_right, real_inner_comm]
      dsimp only; rw [smul_eq_mul, hin]
      calc Complex.exp (Complex.I * ↑(⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖)) * g ξ
          = Complex.exp (2 * Real.pi * Complex.I * ((2 * Real.pi)⁻¹ * ⟪x, ξ⟫_ℝ)) *
              (Complex.exp (Complex.I * ↑(t * ψ ‖ξ‖)) * g ξ) := by
            rw [← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast
            have hpi : (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹ = 1 :=
              mul_inv_cancel₀ (mul_ne_zero two_ne_zero
                (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            calc Complex.I * (↑⟪x, ξ⟫_ℝ + (t : ℂ) * ↑(ψ ‖ξ‖))
                = Complex.I * (1 * ↑⟪x, ξ⟫_ℝ) + Complex.I * ((t : ℂ) * ↑(ψ ‖ξ‖)) := by ring
              _ = Complex.I * ((2 * ↑Real.pi * (2 * ↑Real.pi)⁻¹) * ↑⟪x, ξ⟫_ℝ) +
                    Complex.I * ((t : ℂ) * ↑(ψ ‖ξ‖)) := by rw [hpi]
              _ = 2 * ↑Real.pi * Complex.I * ((2 * ↑Real.pi)⁻¹ * ↑⟪x, ξ⟫_ℝ) +
                    Complex.I * ((t : ℂ) * ↑(ψ ‖ξ‖)) := by ring
        _ = Complex.exp (↑(2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, ξ⟫_ℝ)) * Complex.I) * h_tw ξ := by
            congr 2; push_cast; ring)
  have hinv_ae : ((𝓕⁻ (htw_mem.toLp h_tw) : Lp ℂ 2 volume) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕⁻ h_tw :=
    coeFn_fourierInv_of_integrable (htw_mem.toLp h_tw) htw_int htw_mem.coeFn_toLp
  have hinv_norm_sq : ∫ y : EuclideanSpace ℝ (Fin n), ‖𝓕⁻ h_tw y‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 := by
    have hnorm_eq : ‖(𝓕⁻ (htw_mem.toLp h_tw) : Lp ℂ 2 volume)‖ ^ 2 = ‖htw_mem.toLp h_tw‖ ^ 2 := by
      change ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm (htw_mem.toLp h_tw)‖ ^ 2 = _
      rw [(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm.norm_map]
    calc ∫ y, ‖𝓕⁻ h_tw y‖ ^ 2
        = ∫ y, ‖((𝓕⁻ (htw_mem.toLp h_tw) : Lp ℂ 2 volume) :
            EuclideanSpace ℝ (Fin n) → ℂ) y‖ ^ 2 :=
          integral_congr_ae (hinv_ae.symm.mono fun y hy ↦ congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hy)
      _ = ‖(𝓕⁻ (htw_mem.toLp h_tw) : Lp ℂ 2 volume)‖ ^ 2 := (lp_norm_sq_eq_integral _).symm
      _ = ‖htw_mem.toLp h_tw‖ ^ 2 := hnorm_eq
      _ = ∫ ξ, ‖(htw_mem.toLp h_tw : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 :=
          lp_norm_sq_eq_integral _
      _ = ∫ ξ, ‖h_tw ξ‖ ^ 2 :=
          integral_congr_ae (htw_mem.coeFn_toLp.mono fun ξ hξ ↦ congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hξ)
      _ = ∫ ξ, ‖g ξ‖ ^ 2 := integral_congr_ae (ae_of_all _ fun ξ ↦ by
          dsimp only [h_tw]
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hsm : Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • x) volume =
      ENNReal.ofReal ((2 * Real.pi) ^ n) • volume := by
    have h1 := Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (inv_ne_zero (by positivity : 2 * Real.pi ≠ 0))
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv,
      abs_of_pos (pow_pos (by positivity : 0 < 2 * Real.pi) n)] at h1
    exact h1
  have hmap_int : ∫ x : EuclideanSpace ℝ (Fin n), ‖𝓕⁻ h_tw ((2 * Real.pi)⁻¹ • x)‖ ^ 2 =
      (2 * Real.pi) ^ n * ∫ y : EuclideanSpace ℝ (Fin n), ‖𝓕⁻ h_tw y‖ ^ 2 := by
    have haesm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕⁻ h_tw y‖ ^ 2)
        (Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • x) volume) := by
      rw [hsm]
      exact (htw_int.continuous_fourierInv.norm.pow 2).aestronglyMeasurable.smul_measure _
    rw [← integral_map (by fun_prop) haesm, hsm, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  calc ∫ x, ‖fourierDispersiveOp ψ t g x‖ ^ 2
      = ∫ x, (((2 * Real.pi) ^ n)⁻¹) ^ 2 * ‖𝓕⁻ h_tw ((2 * Real.pi)⁻¹ • x)‖ ^ 2 := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [hdisp_eq x, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), mul_pow]
    _ = (((2 * Real.pi) ^ n)⁻¹) ^ 2 * ∫ x, ‖𝓕⁻ h_tw ((2 * Real.pi)⁻¹ • x)‖ ^ 2 :=
          integral_const_mul _ _
    _ = (((2 * Real.pi) ^ n)⁻¹) ^ 2 *
          ((2 * Real.pi) ^ n * ∫ ξ, ‖g ξ‖ ^ 2) := by
          rw [hmap_int, hinv_norm_sq]
    _ = ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ, ‖g ξ‖ ^ 2 := by
          have hne : (2 * Real.pi) ^ n ≠ 0 := by positivity [Real.pi_pos]
          field_simp [hne]

/-- Fixed-time $L^2$ conservation bound for
`PaperLib.DispersiveDivergence.fourierDispersiveOp`. -/
theorem fourierDispersiveOp_l2_fixed_time_le {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ) (t : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖fourierDispersiveOp ψ t g x‖ ^ 2 ≤
      ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 :=
  (fourierDispersiveOp_l2_fixed_time_eq hψ t hg1 hg2).le

/-- Spacetime $L^2([-R, R] \times \mathbb{R}^n)$ dispersive energy bound for
`PaperLib.DispersiveDivergence.fourierDispersiveOp`. -/
theorem fourierDispersiveOp_l2_spacetime_le {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {R : ℝ} (hR : 0 ≤ R) {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫ t in Set.Icc (-R) R,
        ∫ x : EuclideanSpace ℝ (Fin n), ‖fourierDispersiveOp ψ t g x‖ ^ 2 ≤
      (2 * R) * ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 := by
  have hconst : ∫ t in Set.Icc (-R) R,
      ∫ x : EuclideanSpace ℝ (Fin n), ‖fourierDispersiveOp ψ t g x‖ ^ 2 =
      ∫ _ in Set.Icc (-R) R, ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ, ‖g ξ‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦
      fourierDispersiveOp_l2_fixed_time_eq hψ t hg1 hg2
  rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  exact le_of_eq (by ring)

end DispersiveL2Energy

end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

end

