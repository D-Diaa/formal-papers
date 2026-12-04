module

public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalGapEngine
public import PaperLib.Probability.RandomMatrixUniversality.GueEigenvalueDensity
public import PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit

import all PaperLib.Probability.RandomMatrixUniversality.DeterminantalGapEngine
import all PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Soft-Edge Joint Airy Convergence and Anti-Concentration for the Complex GUE

Pure-proof under standard Lean axioms of joint `k`-point soft-edge gap-probability convergence and
uniform boundary
anti-concentration for the complex Gaussian Unitary Ensemble `gaussianEnsemble 2 (n + 1)` under
`gaussianMatrixMeasure (n + 1)`.

Combines:
* `GueEigenvalueDensity`: exact Dumitriu--Edelman Hermite determinantal eigenvalue density for the
  complex GUE,
* `DeterminantalCorrelation`: affine rescaling of orthonormal determinantal ensembles,
* `DeterminantalGapEngine`: abstract DCT convergence and uniform boundary anti-concentration for
  determinantal joint `k`-point gap probabilities, and
* `HermiteEdgeLimit`: pointwise convergence of the edge-rescaled Hermite kernel to the Airy kernel
  together with its uniform exponential right-tail diagonal bound.

## Main declarations

* `ProbabilityTheory.gueEdgeOrtho`: edge-rescaled orthonormal Hermite system of size `N`.
* `ProbabilityTheory.memLp_gueEdgeOrtho`, `ProbabilityTheory.orthonormal_gueEdgeOrtho`,
  `ProbabilityTheory.gramKernel_gueEdgeOrtho_eq`: `L²`, orthonormality, and kernel identification
  `gramKernel (gueEdgeOrtho N) = rescaledHermiteKernel N`.
* `ProbabilityTheory.gueEdgeGapProb`, `ProbabilityTheory.gue_edgeGapProb_eq_detGapProb`,
  `ProbabilityTheory.gueEdgeGapProb_eq_detGapProb`: exact equality between GUE joint `k`-point
  edge gap probabilities and `detGapProb (gueEdgeOrtho N) s`.
* `ProbabilityTheory.exists_tendsto_gue_edgeGapProb`: convergence of `gueEdgeGapProb s n` as
  `n → ∞` for every `k ≥ 1` and `s : Fin k → ℝ`.
* `ProbabilityTheory.gue_edgeGapProb_anticonc`: uniform boundary anti-concentration
  `gueEdgeGapProb (s + 2 δ) n - gueEdgeGapProb (s - 2 δ) n ≤ ε` eventually as `n → ∞`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Edge-rescaled orthonormal Hermite system -/

/-- Edge-rescaled orthonormal Hermite system of size `N` adapted to the GUE soft edge
`x_N(u) = √(2 N) + u / (√2 N^{1/6})`. -/
def gueEdgeOrtho (N : ℕ) : Fin N → ℝ → ℝ :=
  rescaleOrtho (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)
    (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) (Real.sqrt (2 * (N : ℝ)))

private lemma gueEdgeAlpha_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact mul_pos (Real.sqrt_pos.mpr two_pos) (Real.rpow_pos_of_pos hN_pos _)

/-- Each edge-rescaled Hermite function belongs to `L²(ℝ)` for `1 ≤ N`. -/
theorem memLp_gueEdgeOrtho {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    MemLp (gueEdgeOrtho N j) 2 volume :=
  memLp_rescaleOrtho (fun i : Fin N ↦ TauCeti.memLp_two_hermiteFunction i.val)
    (gueEdgeAlpha_pos hN) (Real.sqrt (2 * (N : ℝ))) j

/-- The edge-rescaled Hermite system `gueEdgeOrtho N` is orthonormal in `L²(ℝ)` for `1 ≤ N`. -/
theorem orthonormal_gueEdgeOrtho {N : ℕ} (hN : 1 ≤ N) (j k : Fin N) :
    ∫ u : ℝ, gueEdgeOrtho N j u * gueEdgeOrtho N k u = if j = k then 1 else 0 := by
  have hortho : ∀ a b : Fin N,
      ∫ x : ℝ, TauCeti.hermiteFunction a.val x * TauCeti.hermiteFunction b.val x =
        if a = b then 1 else 0 := fun a b ↦ by
    rw [TauCeti.integral_hermiteFunction_mul_hermiteFunction]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      simp [hab, hne]
  exact integral_rescaleOrtho_mul hortho (gueEdgeAlpha_pos hN) (Real.sqrt (2 * (N : ℝ))) j k

/-- The Gram kernel of `gueEdgeOrtho N` equals `rescaledHermiteKernel N` for `1 ≤ N`. -/
theorem gramKernel_gueEdgeOrtho_eq {N : ℕ} (hN : 1 ≤ N) (u v : ℝ) :
    gramKernel (gueEdgeOrtho N) u v = rescaledHermiteKernel N u v := by
  unfold gueEdgeOrtho
  rw [gramKernel_rescaleOrtho _ (gueEdgeAlpha_pos hN), gramKernel_apply]
  change (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ *
      (∑ j : Fin N,
        TauCeti.hermiteFunction j.val
          (Real.sqrt (2 * (N : ℝ)) + (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * u) *
        TauCeti.hermiteFunction j.val
          (Real.sqrt (2 * (N : ℝ)) + (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * v)) =
    (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) *
      (∑ j ∈ Finset.range N,
        TauCeti.hermiteFunction j (gueEdgeScale N u) *
        TauCeti.hermiteFunction j (gueEdgeScale N v))
  have hscale (w : ℝ) :
      Real.sqrt (2 * (N : ℝ)) + (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * w =
        gueEdgeScale N w := by
    change Real.sqrt (2 * (N : ℝ)) + (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ * w =
      Real.sqrt (2 * (N : ℝ)) + w / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))
    ring
  simp_rw [hscale, one_div]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j ↦
    TauCeti.hermiteFunction j (gueEdgeScale N u) * TauCeti.hermiteFunction j (gueEdgeScale N v)) N

/-! ### Exact equality between GUE edge gap probability and `detGapProb` -/

/-- Joint `k`-point upper-edge gap probability of the `(n + 1) × (n + 1)` complex GUE
`gaussianEnsemble 2 (n + 1)` under `gaussianMatrixMeasure (n + 1)`. -/
def gueEdgeGapProb {k : ℕ} (s : Fin k → ℝ) (n : ℕ) : ℝ :=
  (gaussianMatrixMeasure (n + 1)).real {g | ∀ r : Fin k,
    ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
      ((if hr : r.val < n + 1 then
          (isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues₀
            ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
        else 0) - 2) ≤ s r}

/-- Definitional expansion of `ProbabilityTheory.gueEdgeGapProb`. -/
theorem gueEdgeGapProb_def {k : ℕ} (s : Fin k → ℝ) (n : ℕ) :
    gueEdgeGapProb s n =
      (gaussianMatrixMeasure (n + 1)).real {g | ∀ r : Fin k,
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < n + 1 then
              (isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues₀
                ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
            else 0) - 2) ≤ s r} := by
  rfl

private lemma measurableSet_detGapEvent {N k : ℕ} (s : Fin k → ℝ) :
    MeasurableSet (detGapEvent (N := N) s) := by
  have hset : detGapEvent (N := N) s =
      ⋂ r : Fin k, (fun x : Fin N → ℝ ↦
        ∑ i : Fin N, (Set.Ioi (s r)).indicator (1 : ℝ → ℝ) (x i)) ⁻¹' Set.Iic (r.val : ℝ) := by
    ext x
    change (∀ r : Fin k, upperCount x (s r) ≤ r.val) ↔ _
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    refine forall_congr' fun r ↦ ?_
    have hsum : ∑ i : Fin N, (Set.Ioi (s r)).indicator (1 : ℝ → ℝ) (x i) =
        (upperCount x (s r) : ℝ) := by
      change _ = ((Finset.univ.filter fun i : Fin N ↦ s r < x i).card : ℝ)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ s r < x i)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ s r < x i),
          (Set.Ioi (s r)).indicator (1 : ℝ → ℝ) (x i) =
          ((Finset.univ.filter fun i : Fin N ↦ s r < x i).card : ℝ) := by
        have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ s r < x i),
            (Set.Ioi (s r)).indicator (1 : ℝ → ℝ) (x i) = 1 := fun i hi ↦
          Set.indicator_of_mem (Finset.mem_filter.mp hi).2 _
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ s r < x i),
          (Set.Ioi (s r)).indicator (1 : ℝ → ℝ) (x i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hi).2 _
      rw [h1, h0, add_zero]
    rw [hsum, Nat.cast_le]
  rw [hset]
  exact MeasurableSet.iInter fun r ↦ (Finset.measurable_sum _ fun i _ ↦
    (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply i)) measurableSet_Iic

private lemma affine_edge_rescale_eq {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) *
        (Real.sqrt ((N : ℝ) / 2) * lam - Real.sqrt (2 * (N : ℝ))) =
      (N : ℝ) ^ ((2 : ℝ) / 3) * (lam - 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_nonneg : (0 : ℝ) ≤ N := hN_pos.le
  have hsqrtN : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (N : ℝ)
  have hrpow : (N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hsqrtN, ← Real.rpow_add hN_pos]
    norm_num
  have h1 : Real.sqrt 2 * Real.sqrt ((N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul two_pos.le, mul_div_cancel₀ _ two_ne_zero]
  have h2 : Real.sqrt 2 * Real.sqrt (2 * (N : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul two_pos.le, ← mul_assoc, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * 2),
      show Real.sqrt (2 * 2) = 2 by rw [← sq, Real.sqrt_sq two_pos.le]]
  calc (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) *
        (Real.sqrt ((N : ℝ) / 2) * lam - Real.sqrt (2 * (N : ℝ)))
      = (N : ℝ) ^ ((1 : ℝ) / 6) * (Real.sqrt 2 * Real.sqrt ((N : ℝ) / 2)) * lam -
          (N : ℝ) ^ ((1 : ℝ) / 6) * (Real.sqrt 2 * Real.sqrt (2 * (N : ℝ))) := by ring
    _ = (N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (N : ℝ) * lam -
          2 * ((N : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (N : ℝ)) := by rw [h1, h2]; ring
    _ = (N : ℝ) ^ ((2 : ℝ) / 3) * (lam - 2) := by rw [hrpow]; ring

/-- **Exact determinantal formula for finite-`N` GUE joint `k`-point edge gap probabilities**:
for `1 ≤ k ≤ N`, the probability that the top `k` edge-rescaled eigenvalues of
`gaussianEnsemble 2 N` satisfy `N^{2/3} (λ_r - 2) ≤ s r` equals `detGapProb (gueEdgeOrtho N) s`. -/
theorem gue_edgeGapProb_eq_detGapProb {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (s : Fin k → ℝ) :
    (gaussianMatrixMeasure N).real {g | ∀ r : Fin k,
      (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
          ⟨r.val, by simpa [Fintype.card_fin] using lt_of_lt_of_le r.isLt hkN⟩ - 2) ≤ s r} =
      detGapProb (gueEdgeOrtho N) s := by
  have hN : 1 ≤ N := hk.trans hkN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let α : ℝ := Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)
  let β : ℝ := Real.sqrt (2 * (N : ℝ))
  have hα : 0 < α := gueEdgeAlpha_pos hN
  let ψ : Fin N → ℝ → ℝ := fun j ↦ TauCeti.hermiteFunction j.val
  let E_x : Set (Fin N → ℝ) := {x | (fun i ↦ α * (x i - β)) ∈ detGapEvent s}
  have hE_x_meas : MeasurableSet E_x :=
    (measurableSet_detGapEvent s).preimage
      (measurable_pi_iff.mpr fun i ↦
        measurable_const.mul ((measurable_pi_apply i).sub measurable_const))
  have hE_x_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), x ∘ σ ∈ E_x ↔ x ∈ E_x := by
    intro σ x
    change (∀ r : Fin k, upperCount ((fun i ↦ α * (x i - β)) ∘ σ) (s r) ≤ r.val) ↔
      (∀ r : Fin k, upperCount (fun i ↦ α * (x i - β)) (s r) ≤ r.val)
    simp_rw [upperCount_comp_perm]
  have hevent :
      {g : Fin N × Fin N → ℝ | ∀ r : Fin k,
        (N : ℝ) ^ ((2 : ℝ) / 3) *
          ((isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
            ⟨r.val, by simpa [Fintype.card_fin] using lt_of_lt_of_le r.isLt hkN⟩ - 2) ≤ s r} =
      {g : Fin N × Fin N → ℝ | (fun i : Fin N ↦
        Real.sqrt ((N : ℝ) / 2) *
          (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)) ∈ E_x} := by
    ext g
    set hH := isHermitian_gaussianEnsemble 2 N g
    let u : Fin N → ℝ := fun i ↦
      (N : ℝ) ^ ((2 : ℝ) / 3) * (hH.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) - 2)
    have hu_anti : Antitone u := fun i j hij ↦ by
      have hlam : hH.eigenvalues₀ (finCongr (Fintype.card_fin N).symm j) ≤
          hH.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) :=
        hH.eigenvalues₀_antitone (by exact hij)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hlam 2)
        (Real.rpow_nonneg hN_pos.le _)
    have hres_eq : (fun i : Fin N ↦ α * (Real.sqrt ((N : ℝ) / 2) *
        hH.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) - β)) = u :=
      funext fun i ↦ affine_edge_rescale_eq hN _
    simp only [Set.mem_ofPred_eq, E_x, hres_eq]
    change (∀ r : Fin k, u ⟨r.val, lt_of_lt_of_le r.isLt hkN⟩ ≤ s r) ↔
      (∀ r : Fin k, upperCount u (s r) ≤ r.val)
    refine forall_congr' fun r ↦ ?_
    exact antitone_le_iff_upperCount_le hu_anti ⟨r.val, lt_of_lt_of_le r.isLt hkN⟩ (s r)
  rw [hevent, Measure.real,
    measure_gue_rescaled_eigenvalues_eq_detDensity N hN hE_x_meas hE_x_symm]
  have hlint :
      ∫⁻ x in E_x, ENNReal.ofReal (detDensity ψ x) ∂volume =
        ∫⁻ u : Fin N → ℝ,
          ENNReal.ofReal ((detGapEvent s).indicator (detDensity (gueEdgeOrtho N)) u) ∂volume := by
    rw [← lintegral_indicator hE_x_meas]
    have h1 :
        ∫⁻ x : Fin N → ℝ, E_x.indicator (fun y ↦ ENNReal.ofReal (detDensity ψ y)) x ∂volume =
          ∫⁻ x : Fin N → ℝ, (detGapEvent s).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (fun i ↦ α * (x i - β)) * ENNReal.ofReal (detDensity ψ x) ∂volume := by
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : (fun i ↦ α * (x i - β)) ∈ detGapEvent s
      · rw [Set.indicator_of_mem (show x ∈ E_x from hx), Set.indicator_of_mem hx, one_mul]
      · rw [Set.indicator_of_notMem (show x ∉ E_x from hx), Set.indicator_of_notMem hx, zero_mul]
    rw [h1, lintegral_comp_affine_mul_detDensity ψ hα β]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ detGapEvent s
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, one_mul]; rfl
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, zero_mul, ENNReal.ofReal_zero]
  rw [hlint]
  have hint : Integrable ((detGapEvent s).indicator (detDensity (gueEdgeOrtho N))) volume :=
    (integrable_detDensity (memLp_gueEdgeOrtho hN)).indicator (measurableSet_detGapEvent s)
  change (∫⁻ u : Fin N → ℝ,
      ENNReal.ofReal ((detGapEvent s).indicator (detDensity (gueEdgeOrtho N)) u) ∂volume).toReal =
    ∫ u : Fin N → ℝ, (detGapEvent s).indicator (detDensity (gueEdgeOrtho N)) u ∂volume
  exact (integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun u ↦ Set.indicator_nonneg (fun y _ ↦ detDensity_nonneg _ y) u)
    hint.aestronglyMeasurable).symm

/-- For `1 ≤ k ≤ n + 1`, `gueEdgeGapProb s n` equals `detGapProb (gueEdgeOrtho (n + 1)) s`. -/
theorem gueEdgeGapProb_eq_detGapProb {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1) (s : Fin k → ℝ) :
    gueEdgeGapProb s n = detGapProb (gueEdgeOrtho (n + 1)) s := by
  rw [gueEdgeGapProb_def, ← gue_edgeGapProb_eq_detGapProb hk hkn s]
  congr 2
  ext g
  refine forall_congr' fun r ↦ ?_
  have hr : r.val < n + 1 := lt_of_lt_of_le r.isLt hkn
  rw [dite_eq_left hr, Nat.cast_add, Nat.cast_one]

/-! ### Soft-edge Airy limit and uniform boundary anti-concentration -/

/-- **Soft-edge joint Airy convergence for the complex GUE**: for every `k ≥ 1` and threshold
vector `s : Fin k → ℝ`, the joint `k`-point upper-edge gap probability `gueEdgeGapProb s n`
converges to a finite limit as `n → ∞`. -/
theorem exists_tendsto_gue_edgeGapProb {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    ∃ L : ℝ, Tendsto (gueEdgeGapProb s) atTop (𝓝 L) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let a : ℝ := Finset.univ.inf' hne s - 1
  have hs_gt : ∀ r : Fin k, a < s r := fun r ↦ by
    have hle : Finset.univ.inf' hne s ≤ s r := Finset.inf'_le s (Finset.mem_univ r)
    linarith
  obtain ⟨C, hC, c, hc, N₀, hbound⟩ := exists_exp_bound_rescaledHermiteKernel_diag a
  have hg_int : IntegrableOn (fun u : ℝ ↦ C * Real.exp (-c * u)) (Set.Ioi a) volume :=
    (integrableOn_exp_mul_Ioi (a := -c) (by linarith) a).const_mul C
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, a < u →
      gramKernel (gueEdgeOrtho (n + 1)) u u ≤ C * Real.exp (-c * u) := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn u hu
    rw [gramKernel_gueEdgeOrtho_eq (Nat.succ_pos n)]
    exact (hbound (n + 1) (hn.trans (Nat.le_succ n)) u hu.le).2
  have hconv : ∀ u v : ℝ, a < u → a < v →
      Tendsto (fun n : ℕ ↦ gramKernel (gueEdgeOrtho (n + 1)) u v) atTop
        (𝓝 (airyEdgeKernel u v)) := fun u v _ _ ↦ by
    have hEq : (fun n : ℕ ↦ gramKernel (gueEdgeOrtho (n + 1)) u v) =
        fun n : ℕ ↦ rescaledHermiteKernel (n + 1) u v :=
      funext fun n ↦ gramKernel_gueEdgeOrtho_eq (Nat.succ_pos n) u v
    rw [hEq]
    exact (tendsto_rescaledHermiteKernel u v).comp (tendsto_add_atTop_nat 1)
  obtain ⟨L, hL⟩ := tendsto_detGapProb_of_kernel_tendsto
    (N := fun n : ℕ ↦ n + 1) (φ := fun n : ℕ ↦ gueEdgeOrtho (n + 1))
    (fun n j ↦ memLp_gueEdgeOrtho (Nat.succ_pos n) j)
    (fun n j l ↦ orthonormal_gueEdgeOrtho (Nat.succ_pos n) j l)
    hg_int hdom hconv hk s hs_gt
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact (gueEdgeGapProb_eq_detGapProb hk (hn.trans (Nat.le_succ n)) s).symm

/-- **Uniform boundary anti-concentration for the complex GUE soft edge**: for every `k ≥ 1`,
`s : Fin k → ℝ`, and `ε > 0`, there exists `δ > 0` such that eventually as `n → ∞`,
`gueEdgeGapProb (fun r ↦ s r + 2 * δ) n - gueEdgeGapProb (fun r ↦ s r - 2 * δ) n ≤ ε`. -/
theorem gue_edgeGapProb_anticonc {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      gueEdgeGapProb (fun r ↦ s r + 2 * δ) n - gueEdgeGapProb (fun r ↦ s r - 2 * δ) n ≤ ε := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let a : ℝ := Finset.univ.inf' hne s - 1
  obtain ⟨C, hC, c, hc, N₀, hbound⟩ := exists_exp_bound_rescaledHermiteKernel_diag a
  let M : ℝ := C * Real.exp (-c * a)
  have hM_pos : 0 < M := mul_pos hC (Real.exp_pos _)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let δ : ℝ := min (1 / 2) (ε / (4 * (k : ℝ) * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have h2δ_le_one : 2 * δ ≤ 1 := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hδ_eps : (k : ℝ) * (4 * δ * M) ≤ ε := by
    have hle : δ ≤ ε / (4 * (k : ℝ) * M) := min_le_right _ _
    have hmul : 4 * (k : ℝ) * M * δ ≤ ε := by
      have hpos : 0 < 4 * (k : ℝ) * M := by positivity
      exact (le_div_iff₀' hpos).mp hle
    linarith
  refine ⟨δ, hδ_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max N₀ k)] with n hn
  have hn_N₀ : N₀ ≤ n + 1 := ((le_max_left N₀ k).trans hn).trans (Nat.le_succ n)
  have hkn : k ≤ n + 1 := ((le_max_right N₀ k).trans hn).trans (Nat.le_succ n)
  rw [gueEdgeGapProb_eq_detGapProb hk hkn, gueEdgeGapProb_eq_detGapProb hk hkn]
  have hstep := (detGapProb_sub_le_sum_integral_diag
    (memLp_gueEdgeOrtho (Nat.succ_pos n)) (orthonormal_gueEdgeOrtho (Nat.succ_pos n))
    s (show 0 ≤ 2 * δ by linarith)).2
  refine hstep.trans ?_
  have hterm : ∀ r : Fin k,
      ∫ u in Set.Ioc (s r - 2 * δ) (s r + 2 * δ),
        gramKernel (gueEdgeOrtho (n + 1)) u u ≤ 4 * δ * M := fun r ↦ by
    have hsub_a : ∀ u ∈ Set.Ioc (s r - 2 * δ) (s r + 2 * δ), a ≤ u := fun u hu ↦ by
      have hsr : Finset.univ.inf' hne s ≤ s r := Finset.inf'_le s (Finset.mem_univ r)
      linarith [hu.1]
    have hle_M : ∀ u ∈ Set.Ioc (s r - 2 * δ) (s r + 2 * δ),
        gramKernel (gueEdgeOrtho (n + 1)) u u ≤ M := fun u hu ↦ by
      rw [gramKernel_gueEdgeOrtho_eq (Nat.succ_pos n)]
      have hb := (hbound (n + 1) hn_N₀ u (hsub_a u hu)).2
      have hexp : Real.exp (-c * u) ≤ Real.exp (-c * a) :=
        Real.exp_le_exp.mpr (by nlinarith [hsub_a u hu])
      exact hb.trans (mul_le_mul_of_nonneg_left hexp hC.le)
    have hcont_K : Continuous (fun u : ℝ ↦ gramKernel (gueEdgeOrtho (n + 1)) u u) := by
      have hEq : (fun u : ℝ ↦ gramKernel (gueEdgeOrtho (n + 1)) u u) =
          fun u : ℝ ↦ (1 / (Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))) *
            ∑ j ∈ Finset.range (n + 1),
              TauCeti.hermiteFunction j (gueEdgeScale (n + 1) u) *
              TauCeti.hermiteFunction j (gueEdgeScale (n + 1) u) := by
        funext u
        rw [gramKernel_gueEdgeOrtho_eq (Nat.succ_pos n)]
        rfl
      rw [hEq]
      have hgsc : Continuous (gueEdgeScale (n + 1)) := by
        change Continuous (fun u : ℝ ↦
          Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) +
            u / (Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)))
        fun_prop
      have hterm_cont (j : ℕ) : Continuous (fun u : ℝ ↦
          TauCeti.hermiteFunction j (gueEdgeScale (n + 1) u) *
            TauCeti.hermiteFunction j (gueEdgeScale (n + 1) u)) :=
        ((TauCeti.continuous_hermiteFunction j).comp hgsc).mul
          ((TauCeti.continuous_hermiteFunction j).comp hgsc)
      fun_prop
    have hint_K : IntegrableOn (fun u : ℝ ↦ gramKernel (gueEdgeOrtho (n + 1)) u u)
        (Set.Ioc (s r - 2 * δ) (s r + 2 * δ)) volume :=
      hcont_K.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint_M : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioc (s r - 2 * δ) (s r + 2 * δ)) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    calc ∫ u in Set.Ioc (s r - 2 * δ) (s r + 2 * δ),
          gramKernel (gueEdgeOrtho (n + 1)) u u
        ≤ ∫ _ in Set.Ioc (s r - 2 * δ) (s r + 2 * δ), M :=
          setIntegral_mono_on hint_K hint_M measurableSet_Ioc hle_M
      _ = 4 * δ * M := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
  calc ∑ r : Fin k, ∫ u in Set.Ioc (s r - 2 * δ) (s r + 2 * δ),
        gramKernel (gueEdgeOrtho (n + 1)) u u
      ≤ ∑ _ : Fin k, (4 * δ * M) := Finset.sum_le_sum fun r _ ↦ hterm r
    _ = (k : ℝ) * (4 * δ * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ε := hδ_eps

end ProbabilityTheory
