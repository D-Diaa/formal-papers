module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinConc
public import PaperLib.Probability.SpinGlassConformalKPZ.GenPerturbedGG
public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiGenericContinuity
public import PaperLib.Probability.SpinGlassConformalKPZ.TalagrandPositivity
public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianInterp

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Truncation Stability, Perturbation Bounds, and Quantitative Talagrand Positivity

Provides shared analytical ingredients for the mixed $p$-spin Parisi formula:
1. Perturbation log-partition sandwich bounds (`integral_log_sum_exp_add_pert_bounds`) for general
   base Hamiltonians on finite state spaces.
2. Quantitative Talagrand positivity (`exists_fin_ghirlandaGuerra_talagrand_pos`).
3. Uniform truncation stability of `parisiFunctional` and `parisiVariationalInf`
   (`tendsto_parisiFunctional_trunc_uniform` and `tendsto_parisiVariationalInf_trunc`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Perturbation log-partition sandwich bounds for general base energies -/

section GenPertSandwich

private lemma measurePreserving_neg_pertCoupling' (N P : ℕ) :
    MeasurePreserving (fun z : PertSpinIdx N P → ℝ ↦ -z)
      (pertCouplingMeasure N P) (pertCouplingMeasure N P) := by
  have h1 : ∀ _ : PertSpinIdx N P,
      MeasurePreserving (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) := fun _ ↦
    ⟨measurable_neg, by simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have heq : (fun z : PertSpinIdx N P → ℝ ↦ -z) = fun z i ↦ -z i := rfl
  rw [pertCouplingMeasure_def, heq]
  exact measurePreserving_pi _ _ h1

private lemma abs_pertTermField_le' {N P : ℕ} (p : Fin P) (z : PertSpinIdx N P → ℝ)
    (σ : Fin N → Bool) :
    |pertTermField p z σ| ≤ (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
      ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩| := by
  rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : |∏ j : Fin (p.1 + 1), isingSpin (σ (α j))| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun j _ ↦ abs_isingSpin _
  rw [abs_mul, hprod, mul_one]

private lemma integrable_log_sum_exp_add_pert {N P : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (b : S → ℝ) (restr : S → Fin N → Bool) (s : ℝ) (u : Fin P → ℝ) :
    Integrable (fun z : PertSpinIdx N P → ℝ ↦
      Real.log (∑ σ : S, Real.exp (b σ + pertHamiltonian s u z (restr σ))))
      (pertCouplingMeasure N P) := by
  have hZ_pos (z : PertSpinIdx N P → ℝ) :
      0 < ∑ σ : S, Real.exp (b σ + pertHamiltonian s u z (restr σ)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hpart_cont : Continuous (fun z : PertSpinIdx N P → ℝ ↦
      ∑ σ : S, Real.exp (b σ + pertHamiltonian s u z (restr σ))) := by
    refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
    refine continuous_const.add ?_
    rw [show (fun z ↦ pertHamiltonian s u z (restr σ)) =
        fun z ↦ s * ∑ p : Fin P, pertWeight p.1 * u p * pertTermField p z (restr σ) by rfl]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      continuous_const.mul (continuous_pertTermField p (restr σ)))
  have hcont : Continuous (fun z : PertSpinIdx N P → ℝ ↦
      Real.log (∑ σ : S, Real.exp (b σ + pertHamiltonian s u z (restr σ)))) :=
    Continuous.log hpart_cont fun z ↦ (hZ_pos z).ne'
  let B₀ : ℝ := ∑ σ : S, |b σ|
  let C (z : PertSpinIdx N P → ℝ) : ℝ :=
    B₀ + |s| * ∑ p : Fin P, pertWeight p.1 * |u p| *
      ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩|)
  have hz_int (idx : PertSpinIdx N P) :
      Integrable (fun z : PertSpinIdx N P → ℝ ↦ |z idx|) (pertCouplingMeasure N P) := by
    have hmp := measurePreserving_eval (fun _ : PertSpinIdx N P ↦ gaussianReal 0 1) idx
    have h2 : MemLp (fun z : PertSpinIdx N P → ℝ ↦ z idx) 2 (pertCouplingMeasure N P) := by
      rw [pertCouplingMeasure_def]
      exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving hmp
    simpa [Real.norm_eq_abs] using (h2.integrable one_le_two).norm
  have hdom : Integrable (fun z ↦ Real.log (Fintype.card S : ℝ) + C z)
      (pertCouplingMeasure N P) :=
    (integrable_const _).add ((integrable_const B₀).add
      ((integrable_finsetSum Finset.univ fun p _ ↦
        ((integrable_finsetSum Finset.univ fun α _ ↦
          hz_int ⟨p, α⟩).const_mul _).const_mul _).const_mul _))
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hterm (σ : S) : |b σ + pertHamiltonian s u z (restr σ)| ≤ C z := by
    have hb : |b σ| ≤ B₀ := Finset.single_le_sum (fun τ _ ↦ abs_nonneg (b τ)) (Finset.mem_univ σ)
    have hp : |pertHamiltonian s u z (restr σ)| ≤ |s| * ∑ p : Fin P, pertWeight p.1 * |u p| *
        ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩|) := by
      rw [pertHamiltonian_def, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pertWeight_nonneg p.1)]
      exact mul_le_mul_of_nonneg_left (abs_pertTermField_le' p z (restr σ))
        (mul_nonneg (pertWeight_nonneg p.1) (abs_nonneg (u p)))
    exact (abs_add_le _ _).trans (add_le_add hb hp)
  obtain ⟨σ₀⟩ := ‹Nonempty S›
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo : Real.exp (-C z) ≤ ∑ σ : S, Real.exp (b σ + pertHamiltonian s u z (restr σ)) :=
      (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm σ₀))).trans
        (Finset.single_le_sum (f := fun σ : S ↦ Real.exp (b σ + pertHamiltonian s u z (restr σ)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀))
    have h1 := Real.log_le_log (Real.exp_pos (-C z)) hlo
    rw [Real.log_exp] at h1
    have hc0 : 0 ≤ Real.log (Fintype.card S : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    linarith
  · have hup : (∑ σ : S, Real.exp (b σ + pertHamiltonian s u z (restr σ))) ≤
        (Fintype.card S : ℝ) * Real.exp (C z) :=
      (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))).trans_eq (by simp)
    exact (Real.log_le_log (hZ_pos z) hup).trans_eq (by
      rw [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _), Real.log_exp])

private lemma integral_exp_pertHamiltonian_le' {N P : ℕ} (hN : 1 ≤ N) (s : ℝ)
    {u : Fin P → ℝ} (hu : ∀ p : Fin P, u p ∈ Set.Icc (1 : ℝ) 2) (σ : Fin N → Bool) :
    (∫ z, Real.exp (pertHamiltonian s u z σ) ∂pertCouplingMeasure N P) ≤
      Real.exp (2 / 3 * s ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c (idx : PertSpinIdx N P) : ℝ :=
    s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
      (∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j)))
  have hexp_eq : (fun z : PertSpinIdx N P → ℝ ↦ Real.exp (pertHamiltonian s u z σ)) =
      fun z ↦ ∏ idx : PertSpinIdx N P, Real.exp (c idx * z idx) := by
    ext z
    rw [pertHamiltonian_def, Finset.mul_sum, Real.exp_sum]
    have hprod_p (p : Fin P) :
        Real.exp (s * (pertWeight p.1 * u p * pertTermField p z σ)) =
          ∏ α : Fin (p.1 + 1) → Fin N, Real.exp (c ⟨p, α⟩ * z ⟨p, α⟩) := by
      rw [pertTermField_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      dsimp only [c]; ring_nf
    simp_rw [hprod_p]
    exact (Fintype.prod_sigma (f := fun idx : PertSpinIdx N P ↦
      Real.exp (c idx * z idx))).symm
  have hmgf (t : ℝ) :
      (∫ x : ℝ, Real.exp (t * x) ∂gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  have hpi : (∫ z : PertSpinIdx N P → ℝ,
      ∏ idx : PertSpinIdx N P, Real.exp (c idx * z idx) ∂pertCouplingMeasure N P) =
      ∏ idx : PertSpinIdx N P, Real.exp (c idx ^ 2 / 2) := by
    rw [pertCouplingMeasure_def,
      integral_fintype_prod_eq_prod (f := fun idx (x : ℝ) ↦ Real.exp (c idx * x))]
    exact Finset.prod_congr rfl fun idx _ ↦ hmgf (c idx)
  have hc_sum : ∑ idx : PertSpinIdx N P, c idx ^ 2 / 2 ≤ 2 / 3 * s ^ 2 := by
    have hspin_sq (p : Fin P) (α : Fin (p.1 + 1) → Fin N) :
        (∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      cases σ (α j) <;> simp [isingSpin_true, isingSpin_false]
    have hsq_term (p : Fin P) (α : Fin (p.1 + 1) → Fin N) :
        c ⟨p, α⟩ ^ 2 / 2 =
          (s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2) * ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
      dsimp only [c]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hspin_sq p α, mul_one, inv_pow,
        Real.sq_sqrt (pow_nonneg hNpos.le _)]
      ring
    calc ∑ idx : PertSpinIdx N P, c idx ^ 2 / 2
        = ∑ p : Fin P, ∑ α : Fin (p.1 + 1) → Fin N, c ⟨p, α⟩ ^ 2 / 2 := Fintype.sum_sigma _
      _ = ∑ p : Fin P, (s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2) *
            ((N : ℝ) ^ (p.1 + 1))⁻¹ * (Fintype.card (Fin (p.1 + 1) → Fin N) : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp_rw [hsq_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = ∑ p : Fin P, s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
          rw [mul_assoc, inv_mul_cancel₀ (pow_pos hNpos _).ne', mul_one]
      _ ≤ ∑ p : Fin P, s ^ 2 * pertWeight p.1 ^ 2 * 4 / 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hu2 : u p ^ 2 ≤ 4 := by
            have h1 := (hu p).1; have h2 := (hu p).2; nlinarith
          have hnn : 0 ≤ s ^ 2 * pertWeight p.1 ^ 2 := by positivity
          nlinarith
      _ = 2 * s ^ 2 * ∑ p : Fin P, pertWeight p.1 ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ 2 * s ^ 2 * (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_pertWeight_sq_le P) (by positivity)
      _ = 2 / 3 * s ^ 2 := by ring
  rw [hexp_eq, hpi, ← Real.exp_sum]
  exact Real.exp_le_exp.mpr hc_sum

/-- For any base energy `b : S → ℝ` on a finite nonempty state space `S` with Ising projection
`restr`, adding `pertHamiltonian s u z (restr σ)` shifts `E_z log ∑ exp(...)` by at least `0` and
at most `(2 / 3) * s ^ 2` when `u ∈ [1, 2]^P`. -/
theorem integral_log_sum_exp_add_pert_bounds {N P : ℕ} (hN : 1 ≤ N) {S : Type*}
    [Fintype S] [Nonempty S] (b : S → ℝ) (restr : S → Fin N → Bool) (s : ℝ)
    {u : Fin P → ℝ} (hu : ∀ p : Fin P, u p ∈ Set.Icc (1 : ℝ) 2) :
    0 ≤ (∫ z, Real.log (∑ σ : S, Real.exp (b σ + pertHamiltonian s u z (restr σ)))
        ∂pertCouplingMeasure N P) - Real.log (∑ σ : S, Real.exp (b σ)) ∧
      (∫ z, Real.log (∑ σ : S, Real.exp (b σ + pertHamiltonian s u z (restr σ)))
        ∂pertCouplingMeasure N P) - Real.log (∑ σ : S, Real.exp (b σ)) ≤ 2 / 3 * s ^ 2 := by
  let Z0 : ℝ := ∑ σ : S, Real.exp (b σ)
  have hZ0_pos : 0 < Z0 := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let Z (z : PertSpinIdx N P → ℝ) : ℝ :=
    ∑ σ : S, Real.exp (b σ + pertHamiltonian s u z (restr σ))
  have hZ_pos (z : PertSpinIdx N P → ℝ) : 0 < Z z :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hint_log : Integrable (fun z ↦ Real.log (Z z)) (pertCouplingMeasure N P) :=
    integrable_log_sum_exp_add_pert b restr s u
  constructor
  · have htwo (z : PertSpinIdx N P → ℝ) :
        2 * Real.log Z0 ≤ Real.log (Z z) + Real.log (Z (-z)) := by
      let f1 (σ : S) : ℝ := Real.exp ((b σ + pertHamiltonian s u z (restr σ)) / 2)
      let f2 (σ : S) : ℝ := Real.exp ((b σ - pertHamiltonian s u z (restr σ)) / 2)
      have hid : Z0 = ∑ σ : S, f1 σ * f2 σ :=
        Finset.sum_congr rfl fun σ _ ↦ by
          dsimp only [f1, f2]; rw [← Real.exp_add]; congr 1; ring
      have hf1 : ∑ σ : S, f1 σ ^ 2 = Z z :=
        Finset.sum_congr rfl fun σ _ ↦ by
          dsimp only [f1, Z]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hf2 : ∑ σ : S, f2 σ ^ 2 = Z (-z) :=
        Finset.sum_congr rfl fun σ _ ↦ by
          dsimp only [f2, Z]; rw [← Real.exp_nat_mul, pertHamiltonian_neg]; congr 1; ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) f1 f2
      rw [← hid, hf1, hf2] at hcs
      have hlog := Real.log_le_log (sq_pos_of_pos hZ0_pos) hcs
      rwa [Real.log_pow, Real.log_mul (hZ_pos z).ne' (hZ_pos (-z)).ne', Nat.cast_ofNat] at hlog
    have hmp := measurePreserving_neg_pertCoupling' N P
    let negE : (PertSpinIdx N P → ℝ) ≃ᵐ (PertSpinIdx N P → ℝ) :=
      ⟨Equiv.neg _, measurable_neg, measurable_neg⟩
    have hint_neg : Integrable (fun z ↦ Real.log (Z (-z))) (pertCouplingMeasure N P) :=
      hmp.integrable_comp_of_integrable hint_log
    have hneg : (∫ z, Real.log (Z (-z)) ∂pertCouplingMeasure N P) =
        ∫ z, Real.log (Z z) ∂pertCouplingMeasure N P :=
      hmp.integral_comp negE.measurableEmbedding (fun z ↦ Real.log (Z z))
    have hmono := integral_mono (integrable_const (2 * Real.log Z0))
      (hint_log.add hint_neg) htwo
    rw [integral_const, probReal_univ, one_smul] at hmono
    have hadd : (∫ x, ((fun z ↦ Real.log (Z z)) + fun z ↦ Real.log (Z (-z))) x
          ∂pertCouplingMeasure N P) =
        (∫ z, Real.log (Z z) ∂pertCouplingMeasure N P) +
          ∫ z, Real.log (Z (-z)) ∂pertCouplingMeasure N P :=
      integral_add hint_log hint_neg
    rw [hadd, hneg, ← two_mul] at hmono
    linarith [le_of_mul_le_mul_left hmono two_pos]
  · let c : ℝ := Z0 * Real.exp (2 / 3 * s ^ 2)
    have hc_pos : 0 < c := mul_pos hZ0_pos (Real.exp_pos _)
    have hexp_int (σ : S) :
        Integrable (fun z : PertSpinIdx N P → ℝ ↦
          Real.exp (pertHamiltonian s u z (restr σ))) (pertCouplingMeasure N P) := by
      have heq : (fun z : PertSpinIdx N P → ℝ ↦ Real.exp (pertHamiltonian s u z (restr σ))) =
          fun z ↦ ∏ idx : PertSpinIdx N P,
            Real.exp ((s * pertWeight idx.1.1 * u idx.1 *
              (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
              ∏ j : Fin (idx.1.1 + 1), isingSpin ((restr σ) (idx.2 j))) * z idx) := by
        ext z
        rw [pertHamiltonian_def, Finset.mul_sum, Real.exp_sum]
        have hprod_p (p : Fin P) :
            Real.exp (s * (pertWeight p.1 * u p * pertTermField p z (restr σ))) =
              ∏ α : Fin (p.1 + 1) → Fin N,
                Real.exp ((s * pertWeight p.1 * u p *
                  (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
                  ∏ j : Fin (p.1 + 1), isingSpin ((restr σ) (α j))) * z ⟨p, α⟩) := by
          rw [pertTermField_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
            Finset.mul_sum, Real.exp_sum]
          exact Finset.prod_congr rfl fun α _ ↦ by ring_nf
        simp_rw [hprod_p]
        exact (Fintype.prod_sigma (f := fun idx : PertSpinIdx N P ↦
          Real.exp ((s * pertWeight idx.1.1 * u idx.1 *
            (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
            ∏ j : Fin (idx.1.1 + 1), isingSpin ((restr σ) (idx.2 j))) * z idx))).symm
      rw [heq, pertCouplingMeasure_def]
      exact Integrable.fintype_prod (μ := fun _ : PertSpinIdx N P ↦ gaussianReal 0 1) fun idx ↦
        integrable_exp_mul_gaussianReal _
    have hZ_split : Z = fun z ↦ ∑ σ : S, Real.exp (b σ) *
        Real.exp (pertHamiltonian s u z (restr σ)) := by
      ext z; exact Finset.sum_congr rfl fun σ _ ↦ Real.exp_add _ _
    have hZ_int : Integrable Z (pertCouplingMeasure N P) := by
      rw [hZ_split]
      exact integrable_finsetSum Finset.univ fun σ _ ↦ (hexp_int σ).const_mul _
    have hEZ_le : (∫ z, Z z ∂pertCouplingMeasure N P) ≤ c := by
      rw [hZ_split, integral_finsetSum Finset.univ fun σ _ ↦ (hexp_int σ).const_mul _]
      calc ∑ σ : S, ∫ z, Real.exp (b σ) * Real.exp (pertHamiltonian s u z (restr σ))
              ∂pertCouplingMeasure N P
          = ∑ σ : S, Real.exp (b σ) *
              ∫ z, Real.exp (pertHamiltonian s u z (restr σ)) ∂pertCouplingMeasure N P :=
            Finset.sum_congr rfl fun σ _ ↦ integral_const_mul _ _
        _ ≤ ∑ σ : S, Real.exp (b σ) * Real.exp (2 / 3 * s ^ 2) :=
            Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
              (integral_exp_pertHamiltonian_le' hN s hu (restr σ)) (Real.exp_pos _).le
        _ = c := (Finset.sum_mul _ _ _).symm
    have hpt (z : PertSpinIdx N P → ℝ) :
        Real.log (Z z) ≤ Real.log c + (Z z / c - 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hZ_pos z) hc_pos)
      rw [Real.log_div (hZ_pos z).ne' hc_pos.ne'] at h1
      linarith
    have hint_rhs : Integrable (fun z ↦ Real.log c + (Z z / c - 1)) (pertCouplingMeasure N P) :=
      (integrable_const _).add ((hZ_int.div_const c).sub (integrable_const 1))
    have hmono := integral_mono hint_log hint_rhs hpt
    rw [integral_add (f := fun _ ↦ Real.log c) (g := fun z ↦ Z z / c - 1)
        (integrable_const _) ((hZ_int.div_const c).sub (integrable_const 1)),
      integral_sub (f := fun z ↦ Z z / c) (g := fun _ ↦ (1 : ℝ))
        (hZ_int.div_const c) (integrable_const 1),
      integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul,
      integral_div] at hmono
    have hdiv_le : (∫ z, Z z ∂pertCouplingMeasure N P) / c - 1 ≤ 0 := by
      linarith [div_le_one_of_le₀ hEZ_le hc_pos.le]
    have hlogc : Real.log c = Real.log Z0 + 2 / 3 * s ^ 2 := by
      dsimp only [c]
      rw [Real.log_mul hZ0_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    linarith

end GenPertSandwich

/-! ### Quantitative Talagrand positivity for approximate Ghirlanda–Guerra laws -/

section QuantitativeTalagrandPositivity

open BoundedContinuousFunction

private lemma continuous_ghirlandaGuerraDefect (n : ℕ)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Continuous (fun μ : ProbabilityMeasure OverlapArray ↦ ghirlandaGuerraDefect n μ Ψ f) := by
  let g_prod (k : ℕ) : OverlapArray →ᵇ ℝ :=
    mkOfCompact ⟨fun Q ↦ Ψ (overlapPrincipal n Q) * f (Q (0, k)), by fun_prop⟩
  let g_psi : OverlapArray →ᵇ ℝ := mkOfCompact ⟨fun Q ↦ Ψ (overlapPrincipal n Q), by fun_prop⟩
  let g_f : OverlapArray →ᵇ ℝ := mkOfCompact ⟨fun Q ↦ f (Q (0, 1)), by fun_prop⟩
  have hcont_prod (k : ℕ) :
      Continuous fun μ : ProbabilityMeasure OverlapArray ↦
        ∫ Q, Ψ (overlapPrincipal n Q) * f (Q (0, k)) ∂(μ : Measure OverlapArray) := by
    simpa [g_prod] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g_prod k)
  have hcont_psi :
      Continuous fun μ : ProbabilityMeasure OverlapArray ↦
        ∫ Q, Ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray) := by
    simpa [g_psi] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction g_psi
  have hcont_f :
      Continuous fun μ : ProbabilityMeasure OverlapArray ↦
        ∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray) := by
    simpa [g_f] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction g_f
  simp_rw [ghirlandaGuerraDefect_def]
  exact ((hcont_prod n).sub ((continuous_const.mul hcont_psi).mul hcont_f)).sub
    (continuous_const.mul (continuous_finsetSum (Finset.Ico 1 n) fun ℓ _ ↦ hcont_prod ℓ))

/-- **Quantitative Talagrand Positivity**: for any `ε > 0`, there exist finitely many continuous
Ghirlanda–Guerra test pairs `(n_i, Ψ_i, f_i)` and a threshold `δ > 0` such that any exchangeable
replica overlap law whose Ghirlanda–Guerra defects on those pairs are strictly bounded by `δ`
assigns mass strictly less than `ε` to `{Q | Q(0, 1) ≤ -ε}`. -/
theorem exists_fin_ghirlandaGuerra_talagrand_pos {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (n : Fin m → ℕ)
      (Ψ : ∀ i : Fin m, C(Fin (n i) × Fin (n i) → Set.Icc (-1 : ℝ) 1, ℝ))
      (f : Fin m → C(Set.Icc (-1 : ℝ) 1, ℝ)) (δ : ℝ),
      (∀ i, 2 ≤ n i) ∧ 0 < δ ∧
      ∀ (μ : ProbabilityMeasure OverlapArray), IsReplicaOverlapLaw μ →
        (∀ i : Fin m, |ghirlandaGuerraDefect (n i) μ (Ψ i) (f i)| < δ) →
        (μ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ -ε} < ε := by
  let S : Set OverlapArray := {Q | overlapCoord 0 1 Q ≤ -ε}
  have hS_closed : IsClosed S :=
    (isClosed_Iic (a := -ε)).preimage (continuous_overlapCoord 0 1)
  let K : Set (ProbabilityMeasure OverlapArray) :=
    {μ | IsReplicaOverlapLaw μ ∧ ε ≤ (μ : Measure OverlapArray).real S}
  let _ : PolishSpace (ProbabilityMeasure OverlapArray) :=
    polishSpace_probabilityMeasure_overlapArray
  have hK_seq : IsSeqClosed K := by
    intro μs μ hmem hlim
    refine ⟨isReplicaOverlapLaw_of_tendsto hlim (fun k ↦ (hmem k).1), ?_⟩
    have hle_meas : ∀ k, ENNReal.ofReal ε ≤ (μs k : Measure OverlapArray) S := fun k ↦
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (hmem k).2
    have hlim_sup :
        ENNReal.ofReal ε ≤ limsup (fun k ↦ (μs k : Measure OverlapArray) S) atTop := by
      calc ENNReal.ofReal ε
          = limsup (fun _ : ℕ ↦ ENNReal.ofReal ε) atTop := (limsup_const _).symm
        _ ≤ limsup (fun k ↦ (μs k : Measure OverlapArray) S) atTop :=
            limsup_le_limsup (Eventually.of_forall hle_meas)
    have hμ_ge : ENNReal.ofReal ε ≤ (μ : Measure OverlapArray) S :=
      hlim_sup.trans (limsup_measure_closed_le_of_tendsto_overlapArray hlim hS_closed)
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hμ_ge
  have hK_compact : IsCompact K := hK_seq.isClosed.isCompact
  let Idx := Σ n : {k : ℕ // 2 ≤ k},
    C(Fin n.1 × Fin n.1 → Set.Icc (-1 : ℝ) 1, ℝ) × C(Set.Icc (-1 : ℝ) 1, ℝ)
  let U : Idx → Set (ProbabilityMeasure OverlapArray) := fun p ↦
    {μ | 0 < |ghirlandaGuerraDefect p.1.1 μ p.2.1 p.2.2|}
  have hU_open (p : Idx) : IsOpen (U p) :=
    isOpen_lt continuous_const (continuous_ghirlandaGuerraDefect p.1.1 p.2.1 p.2.2).abs
  have hcover : K ⊆ ⋃ p : Idx, U p := by
    intro μ hμ
    by_contra hnot
    simp only [mem_iUnion, U, mem_ofPred_eq, not_exists, not_lt] at hnot
    have hgg : SatisfiesGhirlandaGuerra μ := by
      rw [satisfiesGhirlandaGuerra_iff_continuous]
      intro n hn ψ g
      have h0 := hnot ⟨⟨n, hn⟩, ψ, g⟩
      exact abs_nonpos_iff.mp h0
    have hae := ae_nonneg_overlapCoord_zero_one μ hμ.1 hgg
    have hnull : (μ : Measure OverlapArray) S = 0 := by
      refine measure_mono_null (fun Q hQ ↦ ?_) (ae_iff.mp hae)
      simp only [S, mem_ofPred_eq, not_le] at hQ ⊢
      linarith
    have hreal : (μ : Measure OverlapArray).real S = 0 := by
      simp [Measure.real_def, hnull]
    linarith [hμ.2]
  obtain ⟨T, hT⟩ := hK_compact.elim_finite_subcover U hU_open hcover
  by_cases hKne : K.Nonempty
  · let F : ProbabilityMeasure OverlapArray → ℝ := fun μ ↦
      ∑ p ∈ T, |ghirlandaGuerraDefect p.1.1 μ p.2.1 p.2.2|
    have hF_cont : Continuous F :=
      continuous_finsetSum T fun p _ ↦ (continuous_ghirlandaGuerraDefect p.1.1 p.2.1 p.2.2).abs
    obtain ⟨μ₀, hμ₀K, hmin⟩ := hK_compact.exists_isMinOn hKne hF_cont.continuousOn
    have hF_pos : 0 < F μ₀ := by
      obtain ⟨p, hpT, hpU⟩ := mem_iUnion₂.mp (hT hμ₀K)
      have hsub : |ghirlandaGuerraDefect p.1.1 μ₀ p.2.1 p.2.2| ≤ F μ₀ :=
        Finset.single_le_sum (f := fun q ↦ |ghirlandaGuerraDefect q.1.1 μ₀ q.2.1 q.2.2|)
          (fun _ _ ↦ abs_nonneg _) hpT
      exact lt_of_lt_of_le hpU hsub
    let e := T.equivFin
    let δ : ℝ := F μ₀ / ((T.card : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    refine ⟨T.card, fun i ↦ (e.symm i).1.1.1, fun i ↦ (e.symm i).1.2.1,
      fun i ↦ (e.symm i).1.2.2, δ, fun i ↦ (e.symm i).1.1.2, hδ, fun μ hrep hlt ↦ ?_⟩
    by_contra hge
    rw [not_lt] at hge
    have hμK : μ ∈ K := ⟨hrep, hge⟩
    have hF_ge : F μ₀ ≤ F μ := hmin hμK
    have hF_lt : F μ < F μ₀ := by
      have hsum_eq : F μ =
          ∑ i : Fin T.card, |ghirlandaGuerraDefect (e.symm i).1.1.1 μ
            (e.symm i).1.2.1 (e.symm i).1.2.2| := by
        dsimp only [F]
        rw [← Finset.sum_attach T (fun p ↦ |ghirlandaGuerraDefect p.1.1 μ p.2.1 p.2.2|)]
        exact (Equiv.sum_comp e.symm (fun p : T ↦
          |ghirlandaGuerraDefect p.1.1.1 μ p.1.2.1 p.1.2.2|)).symm
      rw [hsum_eq]
      calc ∑ i : Fin T.card,
            |ghirlandaGuerraDefect (e.symm i).1.1.1 μ (e.symm i).1.2.1 (e.symm i).1.2.2|
          ≤ ∑ _i : Fin T.card, δ := Finset.sum_le_sum fun i _ ↦ (hlt i).le
        _ = (T.card : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ < ((T.card : ℝ) + 1) * δ := by nlinarith
        _ = F μ₀ := by dsimp only [δ]; field_simp
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, 1,
      fun i ↦ Fin.elim0 i, zero_lt_one, fun μ hrep _ ↦ ?_⟩
    by_contra hge
    rw [not_lt] at hge
    have hμK : μ ∈ K := ⟨hrep, hge⟩
    rw [hKne] at hμK
    exact hμK

end QuantitativeTalagrandPositivity

/-! ### Uniform truncation stability of `parisiFunctional` and `parisiVariationalInf` -/

section ParisiTruncStability

private lemma quadratic_remainder_le_of_hasParisiBounds {M : ℝ} {f : ℝ → ℝ}
    (hf : HasParisiBounds M f) (x h : ℝ) :
    |f (x + h) - f x - deriv f x * h| ≤ h ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t * h) - f x - deriv f x * (t * h)
  have hf1 : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  have hderiv (t : ℝ) : HasDerivAt g ((deriv f (x + t * h) - deriv f x) * h) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s * h) h t := by
      simpa using ((hasDerivAt_id' t).mul_const h).const_add x
    have hf_comp : HasDerivAt (fun s : ℝ ↦ f (x + s * h)) (deriv f (x + t * h) * h) t :=
      (hf1 (x + t * h)).hasDerivAt.comp t hlin
    have hl : HasDerivAt (fun s : ℝ ↦ deriv f x * (s * h)) (deriv f x * h) t := by
      simpa using ((hasDerivAt_id' t).mul_const h).const_mul (deriv f x)
    exact ((hf_comp.sub_const (f x)).sub hl).congr_deriv (by ring)
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(deriv f (x + t * h) - deriv f x) * h‖ ≤ h ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |deriv f (x + t * h) - deriv f x| ≤ |t * h| := by
      simpa [add_sub_cancel_left] using hf.deriv_lipschitz_one (x + t * h) x
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have h2 : |t * h| ≤ |h| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg h) ht1
    calc |deriv f (x + t * h) - deriv f x| * |h|
        ≤ |h| * |h| := mul_le_mul_of_nonneg_right (h1.trans h2) (abs_nonneg h)
      _ = h ^ 2 := by rw [← sq, sq_abs]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbd (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = f (x + h) - f x - deriv f x * h := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmv
  exact hmv

lemma abs_parisiStepOp_sub_self_leGen {α v V M : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv0 : 0 ≤ v) (hvV : v ≤ V) {f : ℝ → ℝ} (hf : HasParisiBounds M f) (x : ℝ) :
    |parisiStepOp α v f x - f x| ≤ (1 + parisiCovBound V / 2) * v := by
  have h0_bound : |parisiStepOp 0 v f x - f x| ≤ v := by
    rw [parisiStepOp_zero_left]
    let γ : Measure ℝ := gaussianReal 0 1
    have hcont_f : Continuous f := (hf.contDiff.differentiable (by decide)).continuous
    have hint_f : Integrable (fun z : ℝ ↦ f (x + z * √v)) γ := by
      have hdom : Integrable (fun z : ℝ ↦ |f x| + √v * |z|) γ :=
        (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
      refine hdom.mono' (hcont_f.comp
        (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : |f (x + z * √v) - f x| ≤ |z * √v| := by
        simpa [add_sub_cancel_left] using hf.lipschitz_one (x + z * √v) x
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at h1
      calc |f (x + z * √v)|
          = |(f (x + z * √v) - f x) + f x| := by ring_nf
        _ ≤ |f (x + z * √v) - f x| + |f x| := abs_add_le _ _
        _ ≤ √v * |z| + |f x| := by linarith [h1]
        _ = |f x| + √v * |z| := add_comm _ _
    have hint_id : Integrable (fun z : ℝ ↦ z) γ :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
    have hint_z : Integrable (fun z : ℝ ↦ deriv f x * (z * √v)) γ :=
      (hint_id.const_mul (deriv f x * √v)).congr (ae_of_all _ fun z ↦ by ring)
    have hiz : (∫ z : ℝ, deriv f x * (z * √v) ∂γ) = 0 := by
      have heq : (fun z : ℝ ↦ deriv f x * (z * √v)) = fun z ↦ (deriv f x * √v) * z := by
        ext z; ring
      rw [heq, integral_const_mul, integral_id_gaussianReal, mul_zero]
    have hfc : (∫ _z : ℝ, f x ∂γ) = f x := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hexpr : (∫ z : ℝ, f (x + z * √v) ∂γ) - f x =
        ∫ z : ℝ, (f (x + z * √v) - f x - deriv f x * (z * √v)) ∂γ := by
      calc (∫ z : ℝ, f (x + z * √v) ∂γ) - f x
          = (∫ z : ℝ, (f (x + z * √v) - f x) ∂γ) - ∫ z : ℝ, deriv f x * (z * √v) ∂γ := by
            rw [integral_sub hint_f (integrable_const _), hfc, hiz, sub_zero]
        _ = ∫ z : ℝ, (f (x + z * √v) - f x - deriv f x * (z * √v)) ∂γ :=
            (integral_sub (hint_f.sub (integrable_const _)) hint_z).symm
    rw [hexpr]
    have hint_rem : Integrable (fun z : ℝ ↦ f (x + z * √v) - f x - deriv f x * (z * √v)) γ :=
      (hint_f.sub (integrable_const _)).sub hint_z
    have hint_sq : Integrable (fun z : ℝ ↦ v * z ^ 2) γ :=
      ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq).const_mul v
    calc |∫ z : ℝ, (f (x + z * √v) - f x - deriv f x * (z * √v)) ∂γ|
        ≤ ∫ z : ℝ, |f (x + z * √v) - f x - deriv f x * (z * √v)| ∂γ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z : ℝ ↦ f (x + z * √v) - f x - deriv f x * (z * √v))
      _ ≤ ∫ z : ℝ, v * z ^ 2 ∂γ := by
          refine integral_mono hint_rem.abs hint_sq fun z ↦ ?_
          have hq := quadratic_remainder_le_of_hasParisiBounds hf x (z * √v)
          have hsq : (z * √v) ^ 2 = v * z ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hv0]; ring
          rwa [hsq] at hq
      _ = v * ∫ z : ℝ, z ^ 2 ∂γ := integral_const_mul _ _
      _ = v := by
          have hz2 : ∫ z : ℝ, z ^ 2 ∂γ = 1 := by
            simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
          rw [hz2, mul_one]
  have hab := parisiStepOp_alpha_bounds (α₁ := 0) (α₂ := α) (v := v) (V := V) le_rfl hα0 hα1
    hv0 hvV hf.lipschitz_one x
  have hdiff : |parisiStepOp α v f x - parisiStepOp 0 v f x| ≤ (parisiCovBound V / 2) * v := by
    rw [abs_of_nonneg hab.1]
    have hle1 : (parisiCovBound V / 2) * (α - 0) * v ≤ (parisiCovBound V / 2) * 1 * v := by
      have hcb := parisiCovBound_nonneg V
      gcongr; linarith
    exact hab.2.trans (by linarith)
  calc |parisiStepOp α v f x - f x|
      ≤ |parisiStepOp α v f x - parisiStepOp 0 v f x| + |parisiStepOp 0 v f x - f x| := by
        simpa using abs_add_le (parisiStepOp α v f x - parisiStepOp 0 v f x)
          (parisiStepOp 0 v f x - f x)
    _ ≤ (parisiCovBound V / 2) * v + v := add_le_add hdiff h0_bound
    _ = (1 + parisiCovBound V / 2) * v := by ring

private lemma pSpinCovDeriv_sub_trunc_mono {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (M : ℕ)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    pSpinCovDeriv β q₂ - pSpinCovDeriv (pSpinTruncWeights M β) q₂ ≥
      pSpinCovDeriv β q₁ - pSpinCovDeriv (pSpinTruncWeights M β) q₁ := by
  have h1 : |q₁| ≤ 1 := abs_le.mpr ⟨by linarith, hq₁₂.trans hq₂⟩
  have h2 : |q₂| ≤ 1 := abs_le.mpr ⟨by linarith, hq₂⟩
  have hβM := isAdmissiblePSpinWeights_pSpinTruncWeights M hβ
  rw [pSpinCovDeriv_def, pSpinCovDeriv_def, pSpinCovDeriv_def, pSpinCovDeriv_def,
    ← (hβ.summable_covDeriv h2).tsum_sub (hβM.summable_covDeriv h2),
    ← (hβ.summable_covDeriv h1).tsum_sub (hβM.summable_covDeriv h1)]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    ((hβ.summable_covDeriv h1).sub (hβM.summable_covDeriv h1))
    ((hβ.summable_covDeriv h2).sub (hβM.summable_covDeriv h2))
  rw [pSpinTruncWeights_def]
  by_cases hk : k + 2 < M + 2
  · simp [hk]
  · simp only [hk, ↓reduceIte, zero_pow (Nat.succ_ne_zero 1), mul_zero, zero_mul, sub_zero]
    gcongr

lemma abs_parisiInit_trunc_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (M : ℕ)
    (ζ : ParisiMeasure) (x : ℝ) :
    |parisiInit β ζ x - parisiInit (pSpinTruncWeights M β) ζ x| ≤
      (1 + parisiCovBound (pSpinCovDeriv β 1) / 2) *
        (pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1) := by
  have hβM := isAdmissiblePSpinWeights_pSpinTruncWeights M hβ
  let C : ℝ := 1 + parisiCovBound (pSpinCovDeriv β 1) / 2
  have hC : 0 ≤ C := by positivity [parisiCovBound_nonneg (pSpinCovDeriv β 1)]
  have hback (n m : ℕ) (hm : m ≤ 2 ^ n) (y : ℝ) :
      |parisiDyadicBackward β ζ n m y - parisiDyadicBackward (pSpinTruncWeights M β) ζ n m y| ≤
        C * ((pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) -
          (pSpinCovDeriv (pSpinTruncWeights M β) 1 -
            pSpinCovDeriv (pSpinTruncWeights M β) (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))) := by
    induction m generalizing y with
    | zero => simp
    | succ m ih =>
      have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
      set r : ℕ := 2 ^ n - 1 - m
      have hrSucc : r + 1 = 2 ^ n - m := by omega
      have hrEq : 2 ^ n - (m + 1) = r := by omega
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let α : ℝ := parisiCDF ζ qR
      let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
      let vM : ℝ :=
        pSpinCovDeriv (pSpinTruncWeights M β) qNext - pSpinCovDeriv (pSpinTruncWeights M β) qR
      let Δv : ℝ := v - vM
      have hqR0 : 0 ≤ qR := by positivity
      have hqLe : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
      have hqNext1 : qNext ≤ 1 := by
        dsimp only [qNext]
        rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
      have hv0 : 0 ≤ v := sub_nonneg.mpr
        (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqLe.trans hqNext1⟩ ⟨hqR0.trans hqLe, hqNext1⟩ hqLe)
      have hvM0 : 0 ≤ vM := sub_nonneg.mpr
        (monotoneOn_pSpinCovDeriv hβM ⟨hqR0, hqLe.trans hqNext1⟩ ⟨hqR0.trans hqLe, hqNext1⟩ hqLe)
      have hΔv0 : 0 ≤ Δv := by
        dsimp only [Δv, v, vM]
        linarith [pSpinCovDeriv_sub_trunc_mono hβ M hqR0 hqLe hqNext1]
      have hΔv_le : Δv ≤ pSpinCovDeriv β 1 := by
        have h1 := monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqLe, hqNext1⟩ ⟨zero_le_one, le_rfl⟩
          hqNext1
        have h2 := pSpinCovDeriv_nonneg (β := β) hqR0
        dsimp only [Δv, v]; linarith
      have hα0 : 0 ≤ α := parisiCDF_nonnegGen ζ qR
      have hα1 : α ≤ 1 := parisiCDF_le_oneGen ζ qR
      let f := parisiDyadicBackward β ζ n m
      let fM := parisiDyadicBackward (pSpinTruncWeights M β) ζ n m
      have hstep1 : parisiDyadicBackward β ζ n (m + 1) y = parisiStepOp α v f y :=
        congrFun (parisiDyadicBackward_succ_lt β ζ n m hlt) y
      have hstep2 : parisiDyadicBackward (pSpinTruncWeights M β) ζ n (m + 1) y =
          parisiStepOp α vM fM y :=
        congrFun (parisiDyadicBackward_succ_lt (pSpinTruncWeights M β) ζ n m hlt) y
      rw [hstep1, hstep2]
      let gM := parisiStepOp α vM fM
      have hgM_bnd := hasParisiBounds_parisiDyadicBackward hβM ζ n (m + 1) hm
      have hgM_eq : parisiDyadicBackward (pSpinTruncWeights M β) ζ n (m + 1) = gM :=
        parisiDyadicBackward_succ_lt (pSpinTruncWeights M β) ζ n m hlt
      rw [hgM_eq] at hgM_bnd
      have hsemi : parisiStepOp α v fM y = parisiStepOp α Δv gM y := by
        have hv_eq : v = Δv + vM := by dsimp only [Δv]; ring
        rw [hv_eq]
        exact (parisiStepOp_semigroupGen hα0 hΔv0 hvM0
          (fun a b ↦ parisiDyadicBackward_lipschitz_one _ _ _ _ a b) y).symm
      let B₀ : ℝ := C * ((pSpinCovDeriv β 1 - pSpinCovDeriv β qNext) -
        (pSpinCovDeriv (pSpinTruncWeights M β) 1 - pSpinCovDeriv (pSpinTruncWeights M β) qNext))
      have hB₀_ih : ∀ z, |f z - fM z| ≤ B₀ := fun z ↦ by
        have h1 := ih hlt.le z
        have hqN_eq : (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) = qNext := by
          dsimp only [qNext]; rw [hrSucc]
        rwa [hqN_eq] at h1
      have hterm1 : |parisiStepOp α v f y - parisiStepOp α v fM y| ≤ B₀ :=
        abs_parisiStepOp_sub_leGen hα0
          (fun a b ↦ parisiDyadicBackward_lipschitz_one _ _ _ _ a b)
          (fun a b ↦ parisiDyadicBackward_lipschitz_one _ _ _ _ a b) hB₀_ih y
      have hterm2 : |parisiStepOp α Δv gM y - gM y| ≤ C * Δv :=
        abs_parisiStepOp_sub_self_leGen hα0 hα1 hΔv0 hΔv_le hgM_bnd y
      have hqR_eq : (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) = qR := by
        dsimp only [qR]; rw [hrEq]
      rw [hqR_eq]
      calc |parisiStepOp α v f y - gM y|
          ≤ |parisiStepOp α v f y - parisiStepOp α v fM y| + |parisiStepOp α v fM y - gM y| := by
            simpa using abs_add_le (parisiStepOp α v f y - parisiStepOp α v fM y)
              (parisiStepOp α v fM y - gM y)
        _ ≤ B₀ + C * Δv := by
            rw [← hsemi] at hterm2
            exact add_le_add hterm1 hterm2
        _ = C * ((pSpinCovDeriv β 1 - pSpinCovDeriv β qR) -
              (pSpinCovDeriv (pSpinTruncWeights M β) 1 -
                pSpinCovDeriv (pSpinTruncWeights M β) qR)) := by
            dsimp only [B₀, Δv, v, vM]; ring
  have hzero (β' : ℕ → ℝ) : pSpinCovDeriv β' 0 = 0 := by
    rw [pSpinCovDeriv_def]; simp
  have hdyad (n : ℕ) :
      |parisiDyadicInit β ζ n x - parisiDyadicInit (pSpinTruncWeights M β) ζ n x| ≤
        C * (pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1) := by
    have h1 := hback n (2 ^ n) le_rfl x
    simpa only [parisiDyadicInit_def, Nat.sub_self, Nat.cast_zero, zero_div, hzero, sub_zero]
      using h1
  exact le_of_tendsto ((tendsto_parisiDyadicInitGen hβ ζ x).sub
    (tendsto_parisiDyadicInitGen hβM ζ x)).abs (Eventually.of_forall hdyad)

private lemma abs_pSpinCovTheta_trunc_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (M : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |pSpinCovTheta β q - pSpinCovTheta (pSpinTruncWeights M β) q| ≤
      2 * (pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1) := by
  have hβM := isAdmissiblePSpinWeights_pSpinTruncWeights M hβ
  have hq : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hderiv :
      |pSpinCovDeriv β q - pSpinCovDeriv (pSpinTruncWeights M β) q| ≤
        pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1 := by
    have hnn : 0 ≤ pSpinCovDeriv β q - pSpinCovDeriv (pSpinTruncWeights M β) q := by
      have h0 : pSpinCovDeriv β 0 - pSpinCovDeriv (pSpinTruncWeights M β) 0 = 0 := by
        simp [pSpinCovDeriv_def]
      simpa [h0] using pSpinCovDeriv_sub_trunc_mono hβ M le_rfl hq0 hq1
    rw [abs_of_nonneg hnn]
    exact pSpinCovDeriv_sub_trunc_mono hβ M hq0 hq1 le_rfl
  have hser :
      |pSpinCovSeries β q - pSpinCovSeries (pSpinTruncWeights M β) q| ≤
        pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1 := by
    rw [pSpinCovSeries_def, pSpinCovSeries_def, pSpinCovDeriv_def, pSpinCovDeriv_def,
      ← (hβ.summable_covSeries hq).tsum_sub (hβM.summable_covSeries hq),
      ← (hβ.summable_covDeriv h1).tsum_sub (hβM.summable_covDeriv h1)]
    have hnn : 0 ≤ ∑' k : ℕ, (β (k + 2) ^ 2 * q ^ (k + 2) -
        pSpinTruncWeights M β (k + 2) ^ 2 * q ^ (k + 2)) := by
      refine tsum_nonneg fun k ↦ ?_
      rw [pSpinTruncWeights_def]
      by_cases hk : k + 2 < M + 2
      · simp only [hk, ↓reduceIte, sub_self, le_refl]
      · simp only [hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, sub_zero]
        positivity
    rw [abs_of_nonneg hnn]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((hβ.summable_covSeries hq).sub (hβM.summable_covSeries hq))
      ((hβ.summable_covDeriv h1).sub (hβM.summable_covDeriv h1))
    rw [pSpinTruncWeights_def]
    by_cases hk : k + 2 < M + 2
    · simp [hk]
    · simp only [hk, ↓reduceIte, zero_pow (Nat.succ_ne_zero 1), zero_mul, sub_zero, mul_zero,
        one_pow, mul_one]
      have hpow : q ^ (k + 2) ≤ 1 := pow_le_one₀ hq0 hq1
      have hcoef : β (k + 2) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) * β (k + 2) ^ 2 := by
        have hk1 : (1 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
        nlinarith [sq_nonneg (β (k + 2))]
      exact (mul_le_of_le_one_right (sq_nonneg _) hpow).trans hcoef
  rw [pSpinCovTheta_def, pSpinCovTheta_def]
  have heq : q * pSpinCovDeriv β q - pSpinCovSeries β q -
      (q * pSpinCovDeriv (pSpinTruncWeights M β) q - pSpinCovSeries (pSpinTruncWeights M β) q) =
      q * (pSpinCovDeriv β q - pSpinCovDeriv (pSpinTruncWeights M β) q) -
        (pSpinCovSeries β q - pSpinCovSeries (pSpinTruncWeights M β) q) := by ring
  rw [heq]
  calc |q * (pSpinCovDeriv β q - pSpinCovDeriv (pSpinTruncWeights M β) q) -
        (pSpinCovSeries β q - pSpinCovSeries (pSpinTruncWeights M β) q)|
      ≤ |q * (pSpinCovDeriv β q - pSpinCovDeriv (pSpinTruncWeights M β) q)| +
          |pSpinCovSeries β q - pSpinCovSeries (pSpinTruncWeights M β) q| :=
        abs_sub _ _
    _ = |q| * |pSpinCovDeriv β q - pSpinCovDeriv (pSpinTruncWeights M β) q| +
          |pSpinCovSeries β q - pSpinCovSeries (pSpinTruncWeights M β) q| := by
        rw [abs_mul]
    _ ≤ 1 * (pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1) +
          (pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1) := by
        refine add_le_add ?_ hser
        rw [abs_of_nonneg hq0]
        exact mul_le_mul hq1 hderiv (abs_nonneg _) zero_le_one
    _ = 2 * (pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1) := by ring

theorem abs_parisiFunctional_trunc_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (M : ℕ)
    (h : ℝ) (ζ : ParisiMeasure) :
    |parisiFunctional β h ζ - parisiFunctional (pSpinTruncWeights M β) h ζ| ≤
      (3 + parisiCovBound (pSpinCovDeriv β 1) / 2) *
        (pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1) := by
  have hβM := isAdmissiblePSpinWeights_pSpinTruncWeights M hβ
  rw [parisiFunctional_def, parisiFunctional_def,
    integral_Icc_mul_parisiCDF_eq hβ ζ, integral_Icc_mul_parisiCDF_eq hβM ζ]
  have h1 := abs_parisiInit_trunc_sub_le hβ M ζ h
  let g₁ (q : Set.Icc (0 : ℝ) 1) : ℝ := pSpinCovTheta β 1 - pSpinCovTheta β (q : ℝ)
  let g₂ (q : Set.Icc (0 : ℝ) 1) : ℝ :=
    pSpinCovTheta (pSpinTruncWeights M β) 1 - pSpinCovTheta (pSpinTruncWeights M β) (q : ℝ)
  have hcont (β' : ℕ → ℝ) (hβ' : IsAdmissiblePSpinWeights β') :
      Continuous (fun q : Set.Icc (0 : ℝ) 1 ↦ pSpinCovTheta β' 1 - pSpinCovTheta β' (q : ℝ)) := by
    refine continuous_const.sub ?_
    have hθ_on : ContinuousOn (pSpinCovTheta β') (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_id.mul (continuousOn_pSpinCovDeriv hβ')).sub (continuousOn_pSpinCovSeries hβ')
    exact continuousOn_iff_continuous_domRestrict.mp
      (hθ_on.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have hi1 : Integrable g₁ (ζ : Measure (Set.Icc (0 : ℝ) 1)) :=
    (BoundedContinuousFunction.mkOfCompact ⟨g₁, hcont β hβ⟩).integrable _
  have hi2 : Integrable g₂ (ζ : Measure (Set.Icc (0 : ℝ) 1)) :=
    (BoundedContinuousFunction.mkOfCompact ⟨g₂, hcont _ hβM⟩).integrable _
  let D : ℝ := pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1
  have hD0 : 0 ≤ D := by
    have h0 : pSpinCovDeriv β 0 - pSpinCovDeriv (pSpinTruncWeights M β) 0 = 0 := by
      simp [pSpinCovDeriv_def]
    simpa [D, h0] using pSpinCovDeriv_sub_trunc_mono hβ M le_rfl zero_le_one le_rfl
  have hint_sub : |∫ q, g₁ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) -
      ∫ q, g₂ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))| ≤ 4 * D := by
    rw [← integral_sub hi1 hi2]
    calc |∫ q : Set.Icc (0 : ℝ) 1, (g₁ q - g₂ q) ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))|
        ≤ ∫ q : Set.Icc (0 : ℝ) 1, |g₁ q - g₂ q| ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun q : Set.Icc (0 : ℝ) 1 ↦ g₁ q - g₂ q)
      _ ≤ ∫ _q : Set.Icc (0 : ℝ) 1, 4 * D ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
          refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun q ↦ ?_
          have hq1 := abs_pSpinCovTheta_trunc_sub_le hβ M zero_le_one le_rfl
          have hqq := abs_pSpinCovTheta_trunc_sub_le hβ M q.2.1 q.2.2
          have heq : g₁ q - g₂ q =
              (pSpinCovTheta β 1 - pSpinCovTheta (pSpinTruncWeights M β) 1) -
                (pSpinCovTheta β (q : ℝ) - pSpinCovTheta (pSpinTruncWeights M β) (q : ℝ)) := by
            dsimp only [g₁, g₂]; ring
          rw [heq]
          exact (abs_sub _ _).trans (by linarith)
      _ = 4 * D := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have heq : parisiInit β ζ h - (1 / 2 : ℝ) * ∫ q, g₁ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) -
      (parisiInit (pSpinTruncWeights M β) ζ h -
        (1 / 2 : ℝ) * ∫ q, g₂ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) =
      (parisiInit β ζ h - parisiInit (pSpinTruncWeights M β) ζ h) -
        (1 / 2 : ℝ) * (∫ q, g₁ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) -
          ∫ q, g₂ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) := by ring
  rw [heq]
  calc |(parisiInit β ζ h - parisiInit (pSpinTruncWeights M β) ζ h) -
        (1 / 2 : ℝ) * (∫ q, g₁ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) -
          ∫ q, g₂ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)))|
      ≤ |parisiInit β ζ h - parisiInit (pSpinTruncWeights M β) ζ h| +
          |(1 / 2 : ℝ) * (∫ q, g₁ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) -
            ∫ q, g₂ q ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)))| := abs_sub _ _
    _ ≤ (1 + parisiCovBound (pSpinCovDeriv β 1) / 2) * D + (1 / 2 : ℝ) * (4 * D) := by
        refine add_le_add h1 ?_
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left hint_sub (by norm_num)
    _ = (3 + parisiCovBound (pSpinCovDeriv β 1) / 2) * D := by ring

theorem tendsto_pSpinCovDeriv_pSpinTruncWeights {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    Tendsto (fun M ↦ pSpinCovDeriv (pSpinTruncWeights M β) 1) atTop (𝓝 (pSpinCovDeriv β 1)) := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hsum := hβ.summable_covDeriv h1
  have heq (M : ℕ) : pSpinCovDeriv (pSpinTruncWeights M β) 1 =
      ∑ k ∈ Finset.range M, ((k + 2 : ℕ) : ℝ) * β (k + 2) ^ 2 * (1 : ℝ) ^ (k + 1) := by
    rw [pSpinCovDeriv_def]
    refine (tsum_eq_sum fun k hk ↦ ?_).trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [Finset.mem_range, not_lt] at hk
      simp [pSpinTruncWeights_def, show ¬ k + 2 < M + 2 by omega]
    · rw [Finset.mem_range] at hk
      simp [pSpinTruncWeights_def, show k + 2 < M + 2 by omega]
  simp_rw [heq]
  rw [pSpinCovDeriv_def]
  exact hsum.hasSum.tendsto_sum_nat

theorem tendsto_parisiFunctional_trunc_uniform {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ (h : ℝ) (ζ : ParisiMeasure),
      |parisiFunctional β h ζ - parisiFunctional (pSpinTruncWeights M β) h ζ| < ε := by
  intro ε hε
  let C : ℝ := 3 + parisiCovBound (pSpinCovDeriv β 1) / 2
  have hC : 0 < C := by positivity [parisiCovBound_nonneg (pSpinCovDeriv β 1)]
  have ht : Tendsto (fun M ↦ C * (pSpinCovDeriv β 1 -
      pSpinCovDeriv (pSpinTruncWeights M β) 1)) atTop (𝓝 0) := by
    have h0 : C * (pSpinCovDeriv β 1 - pSpinCovDeriv β 1) = 0 := by ring
    rw [← h0]
    exact ((tendsto_const_nhds (x := pSpinCovDeriv β 1)).sub
      (tendsto_pSpinCovDeriv_pSpinTruncWeights hβ)).const_mul C
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp ht) ε hε
  refine ⟨M₀, fun M hM h ζ ↦ (abs_parisiFunctional_trunc_sub_le hβ M h ζ).trans_lt ?_⟩
  have hm := hM₀ M hM
  rw [Real.dist_eq, sub_zero] at hm
  exact (le_abs_self _).trans_lt hm

theorem tendsto_parisiVariationalInf_trunc {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) :
    Tendsto (fun M ↦ parisiVariationalInf (pSpinTruncWeights M β) h) atTop
      (𝓝 (parisiVariationalInf β h)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let C : ℝ := 3 + parisiCovBound (pSpinCovDeriv β 1) / 2
  have ht : Tendsto (fun M ↦ C * (pSpinCovDeriv β 1 -
      pSpinCovDeriv (pSpinTruncWeights M β) 1)) atTop (𝓝 0) := by
    have h0 : C * (pSpinCovDeriv β 1 - pSpinCovDeriv β 1) = 0 := by ring
    rw [← h0]
    exact ((tendsto_const_nhds (x := pSpinCovDeriv β 1)).sub
      (tendsto_pSpinCovDeriv_pSpinTruncWeights hβ)).const_mul C
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp ht) ε hε
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hβM := isAdmissiblePSpinWeights_pSpinTruncWeights M hβ
  have hbdd1 : BddBelow (Set.range (parisiFunctional β h)) := by
    simpa only [Set.image_univ] using
      (isCompact_univ.image (continuous_parisiFunctionalGen hβ h)).bddBelow
  have hbdd2 : BddBelow (Set.range (parisiFunctional (pSpinTruncWeights M β) h)) := by
    simpa only [Set.image_univ] using
      (isCompact_univ.image (continuous_parisiFunctionalGen hβM h)).bddBelow
  have hne1 : (Set.range (parisiFunctional β h)).Nonempty :=
    ⟨_, parisiDiracZero, rfl⟩
  have hne2 : (Set.range (parisiFunctional (pSpinTruncWeights M β) h)).Nonempty :=
    ⟨_, parisiDiracZero, rfl⟩
  let δ : ℝ := C * (pSpinCovDeriv β 1 - pSpinCovDeriv (pSpinTruncWeights M β) 1)
  have hδ_lt : δ < ε := by
    have hm := hM₀ M hM
    rw [Real.dist_eq, sub_zero] at hm
    exact (le_abs_self _).trans_lt hm
  have hdiff : ∀ ζ, |parisiFunctional β h ζ - parisiFunctional (pSpinTruncWeights M β) h ζ| ≤ δ :=
    fun ζ ↦ abs_parisiFunctional_trunc_sub_le hβ M h ζ
  have h1 : parisiVariationalInf β h - δ ≤ parisiVariationalInf (pSpinTruncWeights M β) h := by
    rw [parisiVariationalInf_def, parisiVariationalInf_def]
    refine le_csInf hne2 ?_
    rintro _ ⟨ζ, rfl⟩
    have hle : sInf (Set.range (parisiFunctional β h)) ≤ parisiFunctional β h ζ :=
      csInf_le hbdd1 ⟨ζ, rfl⟩
    linarith [(abs_le.mp (hdiff ζ)).2]
  have h2 : parisiVariationalInf (pSpinTruncWeights M β) h - δ ≤ parisiVariationalInf β h := by
    rw [parisiVariationalInf_def, parisiVariationalInf_def]
    refine le_csInf hne1 ?_
    rintro _ ⟨ζ, rfl⟩
    have hle : sInf (Set.range (parisiFunctional (pSpinTruncWeights M β) h)) ≤
        parisiFunctional (pSpinTruncWeights M β) h ζ := csInf_le hbdd2 ⟨ζ, rfl⟩
    linarith [(abs_le.mp (hdiff ζ)).1]
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hδ_lt

end ParisiTruncStability

end ProbabilityTheory
