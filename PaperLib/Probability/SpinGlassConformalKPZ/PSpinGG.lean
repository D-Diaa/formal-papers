module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinVar
import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedGG
import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedCavity
import PaperLib.Probability.SpinGlassConformalKPZ.TalagrandPositivity
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform Asymptotic GG and Uniform Talagrand Positivity for Generalized Extended $p$-Spin

Proves:
1. `eventually_forall_integral_abs_ghirlandaGuerraDefect_pspinExt_lt`: uniform asymptotic
   Ghirlanda–Guerra identities for `pspinExtOverlapLawAt`, uniform in `m ≤ N`, `K`, `β_eff`
   with `pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ`, and any `(A, w, F₀)`.
2. `uniform_integral_pspinExtOverlapLawAt_neg_lt` and
   `uniform_integral_pspinExtOverlapLawAt_negPart_lt`: uniform Talagrand positivity for
   `pspinExtOverlapLawAt` via second-level weak-* compactness and
   `TalagrandPositivity.ae_nonneg_overlapCoord_zero_one`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped NNReal Topology ENNReal

namespace ProbabilityTheory

section PSpinAsymptoticGG

private lemma pspinExtTermVar_nonneg_gg {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    0 ≤ pspinExtTermVar N m K β_eff w F₀ u p q := by
  rw [pspinExtTermVar_def]
  exact Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _) (sq_nonneg _)

private lemma pspinPertTermField_abs_le_B_gg {N : ℕ} (p : Fin N)
    (z : PertSpinIdx N N → ℝ) (σ : Fin N → Bool) :
    |pertTermField p z σ| ≤
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩| := by
  rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [abs_mul, Finset.abs_prod]
  simp [abs_isingSpin]

private lemma memLp_pspinExtFieldBound_gg (N m K : ℕ) (p : Fin N) :
    MemLp (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|)
      2 (pspinExtXZMeasure N m K) := by
  have hz_mem (α : Fin (p.1 + 1) → Fin N) :
      MemLp (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        |q.2 ⟨p, α⟩|) 2 (pspinExtXZMeasure N m K) := by
    have hz : MemLp (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|) 2
        (pertCouplingMeasure N N) := by
      have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
      have h2 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm
      rw [pertCouplingMeasure_def]
      simpa [Function.comp_def, Real.norm_eq_abs] using h2.comp_measurePreserving hmp
    rw [pspinExtXZMeasure_def]
    exact hz.comp_measurePreserving measurePreserving_snd
  have hsum := memLp_finsetSum' (Finset.univ : Finset (Fin (p.1 + 1) → Fin N))
    fun α _ ↦ hz_mem α
  have hsum' :
      MemLp (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) 2 (pspinExtXZMeasure N m K) := by
    rw [show (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) =
        ∑ α : Fin (p.1 + 1) → Fin N, fun q ↦ |q.2 ⟨p, α⟩| by ext q; simp]
    exact hsum
  exact hsum'.const_mul _

private lemma pspinExtTermVar_le_bound_sq_gg {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    pspinExtTermVar N m K β_eff w F₀ u p q ≤
      ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) ^ 2 := by
  set B : ℝ := (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
    ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|
  set wt : (Fin (N + m) → Bool) → ℝ := fun σ ↦
    pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ
  set M : ℝ := pspinExtTermMean N m K β_eff w F₀ u p q
  have hM : ∑ σ : Fin (N + m) → Bool,
      wt σ * pertTermField p q.2 (pertExtSpinRestr σ) = M := rfl
  have hwt1 : ∑ σ : Fin (N + m) → Bool, wt σ = 1 := sum_pspinExtWeight _ _ hw0 hw1 _ _ _ _ _
  have hexp : pspinExtTermVar N m K β_eff w F₀ u p q =
      (∑ σ : Fin (N + m) → Bool,
        wt σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) - M ^ 2 := by
    rw [pspinExtTermVar_def]
    calc ∑ σ : Fin (N + m) → Bool, wt σ * (pertTermField p q.2 (pertExtSpinRestr σ) - M) ^ 2
        = ∑ σ, (wt σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2 -
            2 * M * (wt σ * pertTermField p q.2 (pertExtSpinRestr σ)) + M ^ 2 * wt σ) :=
          Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = (∑ σ, wt σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) -
            2 * M * (∑ σ, wt σ * pertTermField p q.2 (pertExtSpinRestr σ)) +
            M ^ 2 * ∑ σ, wt σ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ σ, wt σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) - M ^ 2 := by
          rw [hM, hwt1]; ring
  calc pspinExtTermVar N m K β_eff w F₀ u p q
      ≤ ∑ σ : Fin (N + m) → Bool, wt σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2 := by
        rw [hexp]; linarith [sq_nonneg M]
    _ ≤ ∑ σ : Fin (N + m) → Bool, wt σ * B ^ 2 := by
        refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
          (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (pspinPertTermField_abs_le_B_gg p q.2 (pertExtSpinRestr σ)) 2
    _ = B ^ 2 := by rw [← Finset.sum_mul, hwt1, one_mul]

private lemma pspinExtTermMean_abs_le_B0_gg {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    |pspinExtTermMean N m K β_eff w F₀ u p q| ≤
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩| := by
  rw [pspinExtTermMean_def]
  calc |∑ σ : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
            pertTermField p q.2 (pertExtSpinRestr σ)|
      ≤ ∑ σ : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
            |pertTermField p q.2 (pertExtSpinRestr σ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [abs_mul, abs_of_nonneg (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
    _ ≤ ∑ σ : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
            ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
              ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (pspinPertTermField_abs_le_B_gg p q.2 (pertExtSpinRestr σ))
            (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
    _ = (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩| := by
        rw [← Finset.sum_mul, sum_pspinExtWeight _ _ hw0 hw1, one_mul]

private lemma continuous_pspinExtWeight_u_gg (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (s : ℝ)
    (gx : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) (σ : Fin (N + m) → Bool) :
    Continuous (fun u : Fin N → ℝ ↦ pspinExtWeight β_eff w F₀ s u gx z σ) := by
  have hnum (τ : Fin (N + m) → Bool) : Continuous (fun u : Fin N → ℝ ↦
      ∑ k : A, w k * Real.exp (canonHamiltonianK β_eff τ gx + F₀ τ k +
        pertHamiltonian s u z (pertExtSpinRestr τ))) := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
    refine Real.continuous_exp.comp (continuous_const.add ?_)
    simp_rw [pertHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun q _ ↦
      (continuous_const.mul (continuous_apply q)).mul continuous_const)
  refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun u ↦ ?_
  exact (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u gx z).ne'

private lemma continuous_pspinExtTermMean_slice_gg (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦ pspinExtTermMean N m K β_eff w F₀ u p q) := by
  simp_rw [pspinExtTermMean_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_pspinExtWeight_u_gg N m K β_eff w hw0 hw1 F₀ (pertScale N)
      q.1 q.2 σ).mul continuous_const

private lemma continuous_pspinExtTermVar_slice_gg (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦ pspinExtTermVar N m K β_eff w F₀ u p q) := by
  simp_rw [pspinExtTermVar_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_pspinExtWeight_u_gg N m K β_eff w hw0 hw1 F₀ (pertScale N) q.1 q.2 σ).mul
      ((continuous_const.sub
        (continuous_pspinExtTermMean_slice_gg N m K β_eff w hw0 hw1 F₀ p q)).pow 2)

private lemma aesm_pspinExtTermVar_slice_gg (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (p : Fin N) (u : Fin N → ℝ) :
    AEStronglyMeasurable (fun q ↦ pspinExtTermVar N m K β_eff w F₀ u p q)
      (pspinExtXZMeasure N m K) := by
  have hcont : Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      pspinExtTermVar N m K β_eff w F₀ u p q) := by
    simp_rw [pspinExtTermVar_def]
    exact continuous_finsetSum Finset.univ fun σ _ ↦
      (continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u σ).mul
        ((((continuous_pertTermField p (pertExtSpinRestr σ)).comp continuous_snd).sub
          (continuous_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p)).pow 2)
  exact hcont.aestronglyMeasurable

lemma integral_abs_ghirlandaGuerraDefect_pspinExt_monomial_le {N m K : ℕ} (hNm : m ≤ N)
    {n : ℕ} (hn : 1 ≤ n) {Cβ : ℝ} {β_eff : ℕ → ℝ}
    (hβ : pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) {k : ℕ} (hk : k < N) :
    ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
        (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N ≤
      ‖Ψ‖ / (n : ℝ) * (2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)) +
        4 * Real.sqrt (2 * Cβ + 3) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8)) := by
  let fk : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ (x : ℝ) ^ (k + 1), by continuity⟩
  have hw_pos : 0 < pertWeight k := by
    change 0 < ((2 : ℝ) ^ (k + 1))⁻¹
    positivity
  let M : ℝ := ‖Ψ‖
  have hM0 : 0 ≤ M := norm_nonneg Ψ
  have hN : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le k)) hk
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hCβ_nn : 0 ≤ Cβ := le_trans (pSpinCovSeries_one_nonneg _) hβ
  let p : Fin N := ⟨k, hk⟩
  set c : ℝ := pertScale N * pertWeight k
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos hNpos _) hw_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2n_pos : 0 < c ^ 2 * (n : ℝ) := by positivity
  have hgg_cont : Continuous (fun u : Fin N → ℝ ↦
      |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk|) :=
    ((continuous_ghirlandaGuerraDefect_measure Ψ fk).comp
      (continuous_pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀)).abs
  have hgg_bnd (u : Fin N → ℝ) :
      |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk| ≤
        3 * M := by
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn
      (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u)
      Ψ.continuous (fun B ↦ ContinuousMap.norm_coe_le_norm Ψ B)
      fk.continuous (continuous_const (y := (0 : ℝ))) (δ := 1)
      fun x ↦ by
        change |(x : ℝ) ^ (k + 1) - 0| ≤ 1
        rw [sub_zero, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr x.2)
    rw [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
    linarith
  have hgg_int : Integrable (fun u ↦
      |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk|)
      (pertParamMeasure N) :=
    Integrable.of_bound hgg_cont.aestronglyMeasurable (3 * M)
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hgg_bnd u)
  let Vfun : (Fin N → ℝ) → ℝ := fun u ↦
    ∫ q, Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q) ∂pspinExtXZMeasure N m K
  let Ffun : (Fin N → ℝ) → ℝ := fun u ↦
    ∫ q, |pspinExtTermMean N m K β_eff w F₀ u p q -
      ∫ q', pspinExtTermMean N m K β_eff w F₀ u p q' ∂pspinExtXZMeasure N m K|
      ∂pspinExtXZMeasure N m K
  have hpt_u : ∀ᵐ u ∂pertParamMeasure N,
      c ^ 2 * (n : ℝ) *
          |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk| ≤
        M * (c * Vfun u + c * Ffun u) := by
    filter_upwards [ae_pertParamMeasure_mem N] with u hu
    have hu1 : 1 ≤ u p := (hu p).1
    have hmon := abs_ghirlandaGuerraDefect_pspinExt_monomial_le hN m K hn β_eff w hw0 hw1 F₀ p
      (by linarith) Ψ.continuous.measurable (fun B ↦ ContinuousMap.norm_coe_le_norm Ψ B) hM0
    have hle_lhs :
        c * (n : ℝ) *
            |ghirlandaGuerraDefect n
              (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk| ≤
          pertScale N * pertWeight p.1 * u p * (n : ℝ) *
            |ghirlandaGuerraDefect n
              (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk| := by
      have : c * (n : ℝ) ≤ pertScale N * pertWeight p.1 * u p * (n : ℝ) := by
        change pertScale N * pertWeight k * (n : ℝ) ≤
          pertScale N * pertWeight k * u p * (n : ℝ)
        nlinarith [hc_pos, hn_pos]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (hle_lhs.trans hmon) hc_pos.le
    calc c ^ 2 * (n : ℝ) *
          |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk|
        = c * (c * (n : ℝ) *
            |ghirlandaGuerraDefect n
              (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk|) := by
          ring
      _ ≤ c * (M * (Vfun u + Ffun u)) := hmul
      _ = M * (c * Vfun u + c * Ffun u) := by ring
  let B0 : ((IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ := fun q ↦
    (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB_mem : MemLp B0 2 (pspinExtXZMeasure N m K) := memLp_pspinExtFieldBound_gg N m K p
  have hB_sq_int : Integrable (fun q ↦ B0 q ^ 2) (pspinExtXZMeasure N m K) := hB_mem.integrable_sq
  have hB0_int : Integrable B0 (pspinExtXZMeasure N m K) := hB_mem.integrable one_le_two
  have hsqrt_le_bd (u' : Fin N → ℝ) (q' : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
      Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u' p q') ≤ B0 q' ^ 2 / 4 + 1 := by
    have hsq : Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u' p q') ≤
        pspinExtTermVar N m K β_eff w F₀ u' p q' / 4 + 1 := by
      nlinarith [sq_nonneg (Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u' p q') - 2),
        Real.mul_self_sqrt (pspinExtTermVar_nonneg_gg β_eff w hw0 hw1 F₀ u' p q')]
    exact hsq.trans (add_le_add (div_le_div_of_nonneg_right
      (pspinExtTermVar_le_bound_sq_gg β_eff w hw0 hw1 F₀ u' p q') (by norm_num)) le_rfl)
  have hV_int : Integrable Vfun (pertParamMeasure N) := by
    have hcont : Continuous Vfun := continuous_of_dominated
      (F := fun u q ↦ Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q))
      (fun u ↦ Real.continuous_sqrt.comp_aestronglyMeasurable
        (aesm_pspinExtTermVar_slice_gg N m K β_eff w hw0 hw1 F₀ p u))
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hsqrt_le_bd u q)
      ((hB_sq_int.div_const 4).add (integrable_const 1))
      (.of_forall fun q ↦
        (continuous_pspinExtTermVar_slice_gg N m K β_eff w hw0 hw1 F₀ p q).sqrt)
    exact Integrable.of_bound hcont.aestronglyMeasurable
      (∫ q, (B0 q ^ 2 / 4 + 1) ∂pspinExtXZMeasure N m K) (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
        refine integral_mono ?_ ((hB_sq_int.div_const 4).add (integrable_const 1)) fun q ↦
          hsqrt_le_bd u q
        exact ((hB_sq_int.div_const 4).add (integrable_const 1)).mono'
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            (aesm_pspinExtTermVar_slice_gg N m K β_eff w hw0 hw1 F₀ p u))
          (.of_forall fun q' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact hsqrt_le_bd u q'))
  have hF_int : Integrable Ffun (pertParamMeasure N) := by
    let E_m : (Fin N → ℝ) → ℝ :=
      fun u ↦ ∫ q', pspinExtTermMean N m K β_eff w F₀ u p q' ∂pspinExtXZMeasure N m K
    have hE_cont : Continuous E_m := continuous_of_dominated
      (F := fun u q ↦ pspinExtTermMean N m K β_eff w F₀ u p q)
      (fun u ↦ (continuous_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p).aestronglyMeasurable)
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact pspinExtTermMean_abs_le_B0_gg β_eff w hw0 hw1 F₀ u p q)
      hB0_int (.of_forall (continuous_pspinExtTermMean_slice_gg N m K β_eff w hw0 hw1 F₀ p))
    have hE_bdd (u : Fin N → ℝ) : |E_m u| ≤ ∫ q', B0 q' ∂pspinExtXZMeasure N m K := by
      have h1 :
          |E_m u| ≤
            ∫ q', |pspinExtTermMean N m K β_eff w F₀ u p q'| ∂pspinExtXZMeasure N m K := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun q' ↦ pspinExtTermMean N m K β_eff w F₀ u p q')
      exact h1.trans (integral_mono
        (integrable_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p).abs hB0_int
        (pspinExtTermMean_abs_le_B0_gg β_eff w hw0 hw1 F₀ u p))
    have hF_cont : Continuous Ffun := continuous_of_dominated
      (F := fun u q ↦ |pspinExtTermMean N m K β_eff w F₀ u p q - E_m u|)
      (fun u ↦ continuous_abs.comp_aestronglyMeasurable
        (((continuous_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p).aestronglyMeasurable).sub
          aestronglyMeasurable_const))
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        exact (abs_sub _ _).trans
          (add_le_add (pspinExtTermMean_abs_le_B0_gg β_eff w hw0 hw1 F₀ u p q) (hE_bdd u)))
      (hB0_int.add (integrable_const _))
      (.of_forall fun q ↦
        ((continuous_pspinExtTermMean_slice_gg N m K β_eff w hw0 hw1 F₀ p q).sub hE_cont).abs)
    exact Integrable.of_bound hF_cont.aestronglyMeasurable
      (2 * ∫ q', B0 q' ∂pspinExtXZMeasure N m K)
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        calc Ffun u
            ≤ ∫ q, (B0 q + ∫ q', B0 q' ∂pspinExtXZMeasure N m K)
                ∂pspinExtXZMeasure N m K :=
              integral_mono ((integrable_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p).sub
                  (integrable_const _)).abs
                (hB0_int.add (integrable_const _)) fun q ↦
                (abs_sub _ _).trans
                  (add_le_add (pspinExtTermMean_abs_le_B0_gg β_eff w hw0 hw1 F₀ u p q) (hE_bdd u))
          _ = 2 * ∫ q', B0 q' ∂pspinExtXZMeasure N m K := by
              rw [integral_add hB0_int (integrable_const _), integral_const,
                probReal_univ, one_smul]; ring)
  have hint_le := integral_mono_ae (hgg_int.const_mul (c ^ 2 * (n : ℝ)))
    (((hV_int.const_mul c).add (hF_int.const_mul c)).const_mul M) hpt_u
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_const_mul, integral_const_mul,
    integral_add (hV_int.const_mul c) (hF_int.const_mul c),
    integral_const_mul, integral_const_mul] at hint_le
  have hV_bd : ∫ u, Vfun u ∂pertParamMeasure N ≤ 2 :=
    PaperLib.ProbabilityTheory.integral_integral_sqrt_pspinExtTermVar_le
      hN m K β_eff w hw0 hw1 F₀ p
  have hF_bd : c * ∫ u, Ffun u ∂pertParamMeasure N ≤
      4 * Real.sqrt ((2 * Cβ + 3) * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * c ^ 2 :=
    PaperLib.ProbabilityTheory.integral_integral_abs_pspinExtTermMean_sub_le
      hN hNm hβ w hw0 hw1 F₀ p
  have hcomb : c ^ 2 * (n : ℝ) *
      ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk|
        ∂pertParamMeasure N ≤
      M * (2 * c + 4 * Real.sqrt ((2 * Cβ + 3) * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * c ^ 2) :=
    hint_le.trans (mul_le_mul_of_nonneg_left (by nlinarith [hc_pos]) hM0)
  have hsqrt_split : Real.sqrt ((2 * Cβ + 3) * (N : ℝ)) =
      Real.sqrt (2 * Cβ + 3) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by positivity)]
    nth_rw 2 [Real.sqrt_eq_rpow]
  have hc_eq : c = pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8) := by
    have hs : pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) := rfl
    dsimp only [c]; rw [hs]; ring
  calc ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ fk|
          ∂pertParamMeasure N
      ≤ M * (2 * c + 4 * Real.sqrt ((2 * Cβ + 3) * (N : ℝ)) *
            (N : ℝ) ^ ((1 : ℝ) / 8) +
          24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * c ^ 2) / (c ^ 2 * (n : ℝ)) := by
        refine (le_div_iff₀ hc2n_pos).mpr ?_
        rw [mul_comm _ (c ^ 2 * (n : ℝ))]
        exact hcomb
    _ = M / (n : ℝ) * (2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)) +
          4 * Real.sqrt (2 * Cβ + 3) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)) +
          24 * (N : ℝ) ^ (-(1 : ℝ) / 8)) := by
        rw [hc_eq, hsqrt_split]
        have hN38 : (N : ℝ) ^ ((3 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have hN18 : (N : ℝ) ^ ((1 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have hmul_pow : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 8) =
            (N : ℝ) ^ ((5 : ℝ) / 8) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have hsq38 : ((N : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have h58_34 : (N : ℝ) ^ ((5 : ℝ) / 8) =
            (N : ℝ) ^ ((3 : ℝ) / 4) * ((N : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by
          rw [← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]; congr 1; norm_num
        rw [mul_assoc 4, mul_assoc (Real.sqrt _), hmul_pow, h58_34, ← hsq38]
        field_simp [hw_pos.ne', hN38, hN18, hn_pos.ne']

lemma eventually_forall_integral_abs_ghirlandaGuerraDefect_pspinExt_monomial_lt.{u} {n : ℕ}
    (hn : 1 ≤ n) (Cβ : ℝ) (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, k < N₀ ∧
      ∀ N ≥ N₀, ∀ m ≤ N, ∀ K : ℕ, ∀ β_eff : ℕ → ℝ,
        pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ →
        ∀ {A : Type u} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
          (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ),
          ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N < ε := by
  have hw_pos : 0 < pertWeight k := by
    change 0 < ((2 : ℝ) ^ (k + 1))⁻¹
    positivity
  let rhs (N : ℕ) : ℝ :=
    ‖Ψ‖ / (n : ℝ) * (2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)) +
      4 * Real.sqrt (2 * Cβ + 3) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)) +
      24 * (N : ℝ) ^ (-(1 : ℝ) / 8))
  have htend_rhs : Tendsto rhs atTop (𝓝 0) := by
    have hN_cast : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((3 : ℝ) / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hN_cast
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hN_cast
    have h3 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
      have h3' := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hN_cast
      exact h3'.congr fun N ↦ by simp only [Function.comp_apply, neg_div]
    have ht1 : Tendsto (fun N : ℕ ↦ 2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (h1.const_mul_atTop hw_pos)
    have ht2 : Tendsto (fun N : ℕ ↦
        4 * Real.sqrt (2 * Cβ + 3) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (h2.const_mul_atTop (sq_pos_of_pos hw_pos))
    have ht3 : Tendsto (fun N : ℕ ↦ 24 * (N : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
      simpa using h3.const_mul 24
    simpa [rhs] using ((ht1.add ht2).add ht3).const_mul (‖Ψ‖ / (n : ℝ))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_rhs) ε hε
  refine ⟨max N₁ (k + 1), by omega, fun N hN m hm K β_eff hβ A _ w hw0 hw1 F₀ ↦ ?_⟩
  have hle := integral_abs_ghirlandaGuerraDefect_pspinExt_monomial_le hm hn hβ w hw0 hw1 F₀ Ψ
    (k := k) ((Nat.lt_succ_self k).trans_le ((le_max_right _ _).trans hN))
  have hlt : rhs N < ε := by
    have h0 := hN₁ N ((le_max_left _ _).trans hN)
    rw [Real.dist_eq, sub_zero] at h0
    exact (le_abs_self (rhs N)).trans_lt h0
  exact hle.trans_lt hlt

lemma eventually_forall_integral_abs_ghirlandaGuerraDefect_pspinExt_poly_lt.{u} {n : ℕ}
    (hn : 1 ≤ n) (Cβ : ℝ) (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
    (P : Polynomial ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N, ∀ K : ℕ, ∀ β_eff : ℕ → ℝ,
      pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ →
      ∀ {A : Type u} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
        (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ),
        ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
          (fun x ↦ P.eval (x : ℝ))| ∂pertParamMeasure N < ε := by
  have hP_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ P.eval (x : ℝ)) :=
    P.continuous.comp continuous_subtype_val
  have hP_eq (μ : ProbabilityMeasure OverlapArray) :
      ghirlandaGuerraDefect n μ Ψ (fun x ↦ P.eval (x : ℝ)) =
        ∑ k ∈ Finset.range P.natDegree,
          P.coeff (k + 1) * ghirlandaGuerraDefect n μ Ψ (fun x ↦ (x : ℝ) ^ (k + 1)) := by
    have hdecomp : (fun x : Set.Icc (-1 : ℝ) 1 ↦ P.eval (x : ℝ)) =
        fun x : Set.Icc (-1 : ℝ) 1 ↦ P.coeff 0 +
          ∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) * (x : ℝ) ^ (k + 1) := by
      ext x
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
      ring
    have htail_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
        ∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) * (x : ℝ) ^ (k + 1)) :=
      continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_subtype_val.pow (k + 1))
    rw [hdecomp, ghirlandaGuerraDefect_add μ Ψ.continuous continuous_const htail_cont,
      ghirlandaGuerraDefect_const hn μ Ψ.continuous (P.coeff 0), zero_add]
    clear hdecomp htail_cont
    induction Finset.range P.natDegree using Finset.induction with
    | empty => simp [ghirlandaGuerraDefect_const hn μ Ψ.continuous 0]
    | @insert k s hk ih =>
      have hsum_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
          ∑ j ∈ s, P.coeff (j + 1) * (x : ℝ) ^ (j + 1)) :=
        continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_subtype_val.pow (j + 1))
      have hk_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
          P.coeff (k + 1) * (x : ℝ) ^ (k + 1)) :=
        continuous_const.mul (continuous_subtype_val.pow (k + 1))
      have hfn_eq : (fun x : Set.Icc (-1 : ℝ) 1 ↦
          ∑ j ∈ insert k s, P.coeff (j + 1) * (x : ℝ) ^ (j + 1)) =
          fun x : Set.Icc (-1 : ℝ) 1 ↦ P.coeff (k + 1) * (x : ℝ) ^ (k + 1) +
            ∑ j ∈ s, P.coeff (j + 1) * (x : ℝ) ^ (j + 1) :=
        funext fun x ↦ Finset.sum_insert hk
      rw [hfn_eq, ghirlandaGuerraDefect_add μ Ψ.continuous hk_cont hsum_cont,
        ghirlandaGuerraDefect_const_mul, ih, Finset.sum_insert hk]
  have hpt_bound (N m K : ℕ) (β_eff : ℕ → ℝ) {A : Type u} [Fintype A] (w : A → ℝ)
      (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
      (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) :
      |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
          (fun x ↦ P.eval (x : ℝ))| ≤
        ∑ k ∈ Finset.range P.natDegree,
          |P.coeff (k + 1)| *
            |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| := by
    rw [hP_eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
  have hint_mono (N m K : ℕ) (β_eff : ℕ → ℝ) {A : Type u} [Fintype A] (w : A → ℝ)
      (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
      (F₀ : (Fin (N + m) → Bool) → A → ℝ) :
      ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
          (fun x ↦ P.eval (x : ℝ))| ∂pertParamMeasure N ≤
        ∑ k ∈ Finset.range P.natDegree,
          |P.coeff (k + 1)| *
            ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N := by
    have hcont_P : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
          (fun x ↦ P.eval (x : ℝ))|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ ⟨fun x ↦ P.eval (x : ℝ), hP_cont⟩).comp
        (continuous_pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀)).abs
    have hcont_k (k : ℕ) : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
          (fun x ↦ (x : ℝ) ^ (k + 1))|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ
        ⟨fun x ↦ (x : ℝ) ^ (k + 1), continuous_subtype_val.pow (k + 1)⟩).comp
        (continuous_pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀)).abs
    have hbdd_P (u : Fin N → ℝ) :
        |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ P.eval (x : ℝ))| ≤
          3 * ‖Ψ‖ * ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
      have h0 := ghirlandaGuerraDefect_abs_sub_le hn
        (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u)
        Ψ.continuous (fun B ↦ ContinuousMap.norm_coe_le_norm Ψ B)
        hP_cont continuous_const
        (δ := ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) fun x ↦ by
          rw [sub_zero]
          exact ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) x
      rw [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
      exact h0
    have hbdd_k (k : ℕ) (u : Fin N → ℝ) :
        |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ (x : ℝ) ^ (k + 1))| ≤ 3 * ‖Ψ‖ := by
      have hk_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ (k + 1)) :=
        continuous_subtype_val.pow (k + 1)
      have h0 := ghirlandaGuerraDefect_abs_sub_le hn
        (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u)
        Ψ.continuous (fun B ↦ ContinuousMap.norm_coe_le_norm Ψ B)
        hk_cont continuous_const (δ := 1) fun x ↦ by
          rw [sub_zero, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr x.2)
      rw [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
      linarith
    have hIntP : Integrable (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
          (fun x ↦ P.eval (x : ℝ))|)
        (pertParamMeasure N) :=
      Integrable.of_bound hcont_P.aestronglyMeasurable _ (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hbdd_P u)
    have hIntk (k : ℕ) : Integrable (fun u : Fin N → ℝ ↦
        |P.coeff (k + 1)| *
          |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ (x : ℝ) ^ (k + 1))|) (pertParamMeasure N) :=
      (Integrable.of_bound (hcont_k k).aestronglyMeasurable (3 * ‖Ψ‖) (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hbdd_k k u)).const_mul _
    calc ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ P.eval (x : ℝ))| ∂pertParamMeasure N
        ≤ ∫ u, ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
            |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N :=
          integral_mono hIntP (integrable_finsetSum _ fun k _ ↦ hIntk k)
            (hpt_bound N m K β_eff w hw0 hw1 F₀)
      _ = ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
            ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N := by
          rw [integral_finsetSum _ fun k _ ↦ hIntk k]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  let δ_k (k : ℕ) : ℝ := ε / (((P.natDegree : ℝ) + 1) * (|P.coeff (k + 1)| + 1))
  have hδ_pos (k : ℕ) : 0 < δ_k k := by positivity
  have hNk (k : ℕ) :
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N, ∀ K : ℕ, ∀ β_eff : ℕ → ℝ,
        pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ →
        ∀ {A : Type u} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
          (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ),
          ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N < δ_k k := by
    obtain ⟨N₀, _, hbd⟩ :=
      eventually_forall_integral_abs_ghirlandaGuerraDefect_pspinExt_monomial_lt.{u}
        hn Cβ Ψ k (hδ_pos k)
    exact ⟨N₀, hbd⟩
  choose N_k hN_k using hNk
  refine ⟨(Finset.range P.natDegree).sup N_k,
    fun N hN m hm K β_eff hβ A _ w hw0 hw1 F₀ ↦ ?_⟩
  have hsum_lt :
      ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
          ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N ≤
        ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * ε := by
    calc ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
            ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N
        ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| * δ_k k := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hNk_le : N_k k ≤ N := (Finset.le_sup hk).trans hN
          exact (hN_k k N hNk_le m hm K β_eff hβ w hw0 hw1 F₀).le
      _ ≤ ∑ _k ∈ Finset.range P.natDegree, ε / ((P.natDegree : ℝ) + 1) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [δ_k]
          have hdiv : |P.coeff (k + 1)| / (|P.coeff (k + 1)| + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          calc |P.coeff (k + 1)| *
                (ε / (((P.natDegree : ℝ) + 1) * (|P.coeff (k + 1)| + 1)))
              = (|P.coeff (k + 1)| / (|P.coeff (k + 1)| + 1)) *
                  (ε / ((P.natDegree : ℝ) + 1)) := by
                have h1 : (P.natDegree : ℝ) + 1 ≠ 0 := by positivity
                have h2 : |P.coeff (k + 1)| + 1 ≠ 0 := by positivity
                field_simp [h1, h2]
            _ ≤ 1 * (ε / ((P.natDegree : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right hdiv (by positivity)
            _ = ε / ((P.natDegree : ℝ) + 1) := one_mul _
      _ = ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * ε := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hfrac_lt : ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * ε < ε := by
    have h1 : (P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  exact (hint_mono N m K β_eff w hw0 hw1 F₀).trans_lt (hsum_lt.trans_lt hfrac_lt)

theorem eventually_forall_integral_abs_ghirlandaGuerraDefect_pspinExt_lt.{u}
    {n : ℕ} (hn : 1 ≤ n)
    (Cβ : ℝ) (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N, ∀ K : ℕ, ∀ β_eff : ℕ → ℝ,
      pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ →
      ∀ {A : Type u} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
        (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ),
        ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ f|
          ∂pertParamMeasure N < ε := by
  have hM : 0 ≤ ‖Ψ‖ := norm_nonneg Ψ
  set δ : ℝ := ε / (6 * (‖Ψ‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-1 : ℝ) 1 f δ hδ
  have hP_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ P.eval (x : ℝ)) :=
    P.continuous.comp continuous_subtype_val
  have hfg (x : Set.Icc (-1 : ℝ) 1) : |f x - P.eval (x : ℝ)| ≤ δ := by
    have h1 := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - f) x
    simpa [abs_sub_comm] using h1.trans hP.le
  obtain ⟨N₀, hN₀⟩ :=
    eventually_forall_integral_abs_ghirlandaGuerraDefect_pspinExt_poly_lt.{u}
      hn Cβ Ψ P (half_pos hε)
  refine ⟨N₀, fun N hN m hm K β_eff hβ A _ w hw0 hw1 F₀ ↦ ?_⟩
  have hpt (u : Fin N → ℝ) :
      |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ f| ≤
        3 * ‖Ψ‖ * δ +
          |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ P.eval (x : ℝ))| := by
    have hsub := ghirlandaGuerraDefect_abs_sub_le hn
      (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u)
      Ψ.continuous (fun B ↦ ContinuousMap.norm_coe_le_norm Ψ B)
      f.continuous hP_cont hfg
    calc |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ f|
        ≤ |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ f -
            ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
              (fun x ↦ P.eval (x : ℝ))| +
          |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ P.eval (x : ℝ))| := by
          simpa using abs_add_le
            (ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ f -
              ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
                (fun x ↦ P.eval (x : ℝ)))
            (ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
              (fun x ↦ P.eval (x : ℝ)))
      _ ≤ 3 * ‖Ψ‖ * δ + _ := add_le_add hsub le_rfl
  have hInt_f : Integrable (fun u : Fin N → ℝ ↦
      |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ f|)
      (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ f|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ f).comp
        (continuous_pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀)).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable (3 * ‖Ψ‖ * ‖f‖)
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn
      (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u)
      Ψ.continuous (fun B ↦ ContinuousMap.norm_coe_le_norm Ψ B)
      f.continuous continuous_const (δ := ‖f‖) fun x ↦ by
        rw [sub_zero]; exact ContinuousMap.norm_coe_le_norm f x
    rwa [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
  have hInt_P : Integrable (fun u : Fin N → ℝ ↦
      |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
        (fun x ↦ P.eval (x : ℝ))|) (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
          (fun x ↦ P.eval (x : ℝ))|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ
        ⟨fun x ↦ P.eval (x : ℝ), hP_cont⟩).comp
        (continuous_pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀)).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (3 * ‖Ψ‖ * ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn
      (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u)
      Ψ.continuous (fun B ↦ ContinuousMap.norm_coe_le_norm Ψ B)
      hP_cont continuous_const
      (δ := ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) fun x ↦ by
        rw [sub_zero]
        exact ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) x
    rwa [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
  have hmono := integral_mono hInt_f ((integrable_const (3 * ‖Ψ‖ * δ)).add hInt_P) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const _) hInt_P, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hmono
  have h3δ : 3 * ‖Ψ‖ * δ < ε / 2 := by
    have hlt : ‖Ψ‖ < ‖Ψ‖ + 1 := by linarith
    dsimp only [δ]
    calc 3 * ‖Ψ‖ * (ε / (6 * (‖Ψ‖ + 1)))
        < 3 * (‖Ψ‖ + 1) * (ε / (6 * (‖Ψ‖ + 1))) := by gcongr
      _ = ε / 2 := by field_simp [show (‖Ψ‖ + 1 : ℝ) ≠ 0 by linarith]; ring
  have hP_lt := hN₀ N hN m hm K β_eff hβ w hw0 hw1 F₀
  linarith

end PSpinAsymptoticGG

section PSpinUniformPositivity

private lemma continuous_abs_integral_eval_zero_one
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Continuous (fun μ : ProbabilityMeasure OverlapArray ↦
      |∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)|) := by
  let g : C(OverlapArray, ℝ) :=
    ⟨fun Q ↦ f (Q (0, 1)), f.continuous.comp (continuous_apply (0, 1))⟩
  let gb : OverlapArray →ᵇ ℝ := mkOfCompact g
  have hcont : Continuous (fun μ : ProbabilityMeasure OverlapArray ↦
      ∫ Q, gb Q ∂(μ : Measure OverlapArray)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction gb
  exact hcont.abs

/-- **Uniform Talagrand Positivity** for `pspinExtOverlapLawAt`: for any continuous test function
`f : C([-1, 1], ℝ)` vanishing on `[0, 1]`, the average `∫ u, |∫ Q, f (Q_{0,1}) dμ_u| du` is
uniformly `< ε` for all sufficiently large `N` (independent of `m ≤ N`, `K`, `β_eff` with
`pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ`, and any finite `(A, w, F₀)`). -/
theorem uniform_integral_pspinExtOverlapLawAt_neg_lt.{u} (Cβ : ℝ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hf0 : ∀ x : Set.Icc (-1 : ℝ) 1, 0 ≤ (x : ℝ) → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N, ∀ K : ℕ, ∀ β_eff : ℕ → ℝ,
      pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ →
      ∀ {A : Type u} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
        (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ),
        ∫ u, |∫ Q, f (Q (0, 1))
            ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)|
          ∂pertParamMeasure N < ε := by
  by_contra hnot
  push Not at hnot
  let thresh {n : ℕ} (hn : 1 ≤ n)
      (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
      (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) {δ : ℝ} (hδ : 0 < δ) : ℕ :=
    Classical.choose
      (eventually_forall_integral_abs_ghirlandaGuerraDefect_pspinExt_lt.{u} hn Cβ Ψ g hδ)
  have hthresh_spec {n : ℕ} (hn : 1 ≤ n)
      (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
      (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
      ∀ N ≥ thresh hn Ψ g hδ, ∀ m ≤ N, ∀ K : ℕ, ∀ β_eff : ℕ → ℝ,
        pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ →
        ∀ {A : Type u} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
          (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ),
          ∫ u, |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ g|
            ∂pertParamMeasure N < δ :=
    Classical.choose_spec
      (eventually_forall_integral_abs_ghirlandaGuerraDefect_pspinExt_lt.{u} hn Cβ Ψ g hδ)
  have hS_we_closed :
      IsClosed {μ : ProbabilityMeasure OverlapArray | IsWeaklyExchangeable μ} := by
    have heq : {μ : ProbabilityMeasure OverlapArray | IsWeaklyExchangeable μ} =
        ⋂ (τ : Equiv.Perm ℕ), ⋂ (_ : Set.Finite {k : ℕ | τ k ≠ k}),
          {μ : ProbabilityMeasure OverlapArray | μ.map (permOverlap τ) = μ} := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, isWeaklyExchangeable_iff]
    rw [heq]
    exact isClosed_iInter fun τ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (ProbabilityMeasure.continuous_map (continuous_permOverlap τ)) continuous_id
  have hex_Λ (r : ℕ) :
      ∃ Λ : ProbabilityMeasure (ProbabilityMeasure OverlapArray),
        ε ≤ (∫ μ, |∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)|
            ∂(Λ : Measure (ProbabilityMeasure OverlapArray))) ∧
        (∀ᵐ μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray)), IsWeaklyExchangeable μ) ∧
        (Λ : Measure (ProbabilityMeasure OverlapArray))
          ({μ : ProbabilityMeasure OverlapArray |
            (μ : Measure OverlapArray) psdOverlapCone = 1}) = 1 ∧
        (Λ : Measure (ProbabilityMeasure OverlapArray))
          ({μ : ProbabilityMeasure OverlapArray |
            (μ : Measure OverlapArray) unitPsdOverlapCone = 1}) = 1 ∧
        (∀ {n : ℕ} (hn : 1 ≤ n)
          (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
          (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) {δ : ℝ} (hδ : 0 < δ),
          thresh hn Ψ g hδ ≤ r →
            ∫ μ, |ghirlandaGuerraDefect n μ Ψ g|
              ∂(Λ : Measure (ProbabilityMeasure OverlapArray)) < δ) := by
    obtain ⟨N, hNr, m, hm, K, β_eff, hβ, A, hfin, w, hw0, hw1, F₀, hge⟩ :=
      hnot (max r 1)
    have hN1 : 1 ≤ N := le_trans (le_max_right r 1) hNr
    have hNr' : r ≤ N := le_trans (le_max_left r 1) hNr
    let law : (Fin N → ℝ) → ProbabilityMeasure OverlapArray :=
      pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀
    have hlaw_cont : Continuous law :=
      continuous_pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀
    let Λ : ProbabilityMeasure (ProbabilityMeasure OverlapArray) :=
      ⟨(pertParamMeasure N).map law,
        ⟨by rw [Measure.map_apply hlaw_cont.measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩⟩
    have hΛ_int {F : ProbabilityMeasure OverlapArray → ℝ} (hFc : Continuous F) :
        (∫ μ, F μ ∂(Λ : Measure (ProbabilityMeasure OverlapArray))) =
          ∫ u, F (law u) ∂pertParamMeasure N :=
      integral_map hlaw_cont.measurable.aemeasurable hFc.aestronglyMeasurable
    have hmap_eq_one {S : Set (ProbabilityMeasure OverlapArray)}
        (hSm : MeasurableSet S) (hSall : ∀ u : Fin N → ℝ, law u ∈ S) :
        (Λ : Measure (ProbabilityMeasure OverlapArray)) S = 1 := by
      change (pertParamMeasure N).map law S = 1
      rw [Measure.map_apply hlaw_cont.measurable hSm]
      have hpre : law ⁻¹' S = Set.univ := by
        ext u; simp [hSall u]
      rw [hpre, measure_univ]
    refine ⟨Λ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hΛ_int (continuous_abs_integral_eval_zero_one f)]
      exact hge
    · refine (mem_ae_iff_prob_eq_one hS_we_closed.measurableSet).mpr ?_
      exact hmap_eq_one hS_we_closed.measurableSet fun u ↦
        (isReplicaOverlapLaw_iff.mp
          (isReplicaOverlapLaw_pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u)).1
    · exact hmap_eq_one (isClosed_prob_eq_one_of_isClosed isClosed_psdOverlapCone).measurableSet
        fun u ↦ (isReplicaOverlapLaw_iff.mp
          (isReplicaOverlapLaw_pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u)).2
    · exact hmap_eq_one
        (isClosed_prob_eq_one_of_isClosed isClosed_unitPsdOverlapCone).measurableSet
        fun u ↦ pspinExtOverlapLawAt_unitPsdOverlapCone_eq_one hN1 m K β_eff w hw0 hw1 F₀ u
    · intro n hn Ψ g δ hδ htr
      rw [hΛ_int (continuous_ghirlandaGuerraDefect_measure Ψ g).abs]
      exact hthresh_spec hn Ψ g hδ N (htr.trans hNr') m hm K β_eff hβ w hw0 hw1 F₀
  choose Λs hΛs_ge hΛs_we hΛs_psd hΛs_unit hΛs_gg using hex_Λ
  obtain ⟨Λ_lim, -, φ, hφ_mono, hΛ_lim⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ : IsCompact
      (Set.univ : Set (ProbabilityMeasure (ProbabilityMeasure OverlapArray))))
      (fun r ↦ Set.mem_univ (Λs r))
  let F_f : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦ |∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)|,
      continuous_abs_integral_eval_zero_one f⟩
  let F_fb : ProbabilityMeasure OverlapArray →ᵇ ℝ := mkOfCompact F_f
  have hΛ_ge :
      ε ≤ ∫ μ, F_f μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)) := by
    have hF_lim :
        Tendsto
          (fun k ↦ ∫ μ, F_fb μ ∂(Λs (φ k) : Measure (ProbabilityMeasure OverlapArray)))
          atTop
          (𝓝 (∫ μ, F_fb μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛ_lim) F_fb
    exact ge_of_tendsto hF_lim (.of_forall fun k ↦ hΛs_ge (φ k))
  have hae_exch : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      IsWeaklyExchangeable μ :=
    ae_isWeaklyExchangeable_of_tendsto hΛ_lim fun k ↦ hΛs_we (φ k)
  have hae_psd : ∀ᵐ (μ : ProbabilityMeasure OverlapArray)
      ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      (μ : Measure OverlapArray) psdOverlapCone = 1 :=
    ae_measure_closed_eq_one_of_tendsto hΛ_lim isClosed_psdOverlapCone fun k ↦
      hΛs_psd (φ k)
  have hae_gg : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      SatisfiesGhirlandaGuerra μ := by
    refine ae_satisfiesGhirlandaGuerra_of_tendsto hΛ_lim fun n hn Ψ g ↦ ?_
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop (thresh hn Ψ g hδ)
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hnonneg : 0 ≤ ∫ μ, |ghirlandaGuerraDefect n μ Ψ g|
        ∂(Λs (φ k) : Measure (ProbabilityMeasure OverlapArray)) :=
      integral_nonneg fun _ ↦ abs_nonneg _
    dsimp only [Function.comp_apply]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hΛs_gg (φ k) hn Ψ g hδ (hk₀ k hk)
  have hae_zero : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      F_f μ = 0 := by
    filter_upwards [hae_exch, hae_psd, hae_gg] with μ hexch hpsd hgg
    have hrep : IsReplicaOverlapLaw μ := isReplicaOverlapLaw_iff.mpr ⟨hexch, hpsd⟩
    have hQ : ∀ᵐ Q ∂(μ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q :=
      ae_nonneg_overlapCoord_zero_one μ hrep hgg
    have hQ0 : ∀ᵐ Q ∂(μ : Measure OverlapArray), f (Q (0, 1)) = 0 := by
      filter_upwards [hQ] with Q hQ0
      rw [overlapCoord_apply] at hQ0
      exact hf0 (Q (0, 1)) hQ0
    have hint0 : ∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray) = 0 := by
      rw [integral_congr_ae hQ0, integral_zero]
    change |∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)| = 0
    rw [hint0, abs_zero]
  have hΛ_zero :
      (∫ μ, F_f μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray))) = 0 := by
    change ∫ μ, F_fb μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)) = 0
    have hae_zero' : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
        F_fb μ = 0 := hae_zero
    rw [integral_congr_ae hae_zero', integral_zero]
  linarith

/-- Convenient specialization of `uniform_integral_pspinExtOverlapLawAt_neg_lt` to the
negative-part function `x ↦ max 0 (-x)` on `[-1, 1]`. -/
theorem uniform_integral_pspinExtOverlapLawAt_negPart_lt.{u} (Cβ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N, ∀ K : ℕ, ∀ β_eff : ℕ → ℝ,
      pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ →
      ∀ {A : Type u} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
        (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ),
        ∫ u, ∫ Q, max 0 (-(Q (0, 1) : ℝ))
            ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)
          ∂pertParamMeasure N < ε := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ max 0 (-(x : ℝ)), continuous_const.max continuous_subtype_val.neg⟩
  have hf0 : ∀ x : Set.Icc (-1 : ℝ) 1, 0 ≤ (x : ℝ) → f x = 0 := fun x hx ↦ by
    change max 0 (-(x : ℝ)) = 0
    exact max_eq_left (neg_nonpos.mpr hx)
  obtain ⟨N₀, hN₀⟩ := uniform_integral_pspinExtOverlapLawAt_neg_lt.{u} Cβ f hf0 hε
  refine ⟨N₀, fun N hN m hm K β_eff hβ A _ w hw0 hw1 F₀ ↦ ?_⟩
  have hlt := hN₀ N hN m hm K β_eff hβ w hw0 hw1 F₀
  refine (le_of_eq ?_).trans_lt hlt
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have hnn : 0 ≤ ∫ Q, f (Q (0, 1))
      ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray) :=
    integral_nonneg fun Q ↦ le_max_left 0 _
  exact (abs_of_nonneg hnn).symm

end PSpinUniformPositivity

end ProbabilityTheory
