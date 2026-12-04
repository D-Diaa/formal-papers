module

public import PaperLib.Analysis.PDE.DispersiveDivergence.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Universal Sobolev Singularity Divergence Lower Bound

Universal lower bound on the maximal Hausdorff dimension of pointwise divergence sets for
radial-phase dispersive evolutions on Bessel-potential Sobolev spaces
$H^s(\mathbb{R}^n)$ with $0 < s < n / 2$:
$$\mathfrak{d}^{\mathrm{phys}}_{\psi, n}(s) \ge n - 2s.$$

This bound is independent of the radial dispersion symbol $\psi$ and arises from the
$t = 0$ failure of convergence of the Gaussian-regularized Fourier inversion integral on a
compact self-similar product Cantor set $K \subseteq \mathbb{R}^n$ of prescribed Hausdorff
dimension $\beta \in (0, n - 2s)$ and upper Minkowski tube-volume decay
$\mathrm{vol}(\{x : \mathrm{dist}(x, K) < r\}) \le C r^{n - \beta}$, via the
Bessel-potential convolution of the $L^2 \cap L^1$ distance singularity
$h(x) = \mathrm{dist}(x, K)^{-s} \mathbf{1}_{0 < \mathrm{dist}(x, K) < 1}$.

## Main declarations

* `PaperLib.DispersiveDivergence.exists_compact_dimH_and_tubeVolume_euc`: existence of a nonempty
  compact set $K \subseteq \mathbb{R}^n$ with exact Hausdorff dimension $\beta \in (0, n)$
  and uniform upper Minkowski tube-volume bound $O(r^{n - \beta})$ for $r \in (0, 1]$.
* `PaperLib.DispersiveDivergence.sub_two_mul_le_dispersiveDivergenceDim`: universal lower bound
  `ENNReal.ofReal ((n : ℝ) - 2 * s) ≤ dispersiveDivergenceDim ψ n s` for $n \ge 1$ and
  $0 < s < n / 2$, proved under standard Lean axioms.

## References

* L. Carleson, *Some analytic problems related to statistical mechanics*, Lecture Notes in Math.
  **779**, Springer, 1980, pp. 5–45, DOI `10.1007/bfb0087666`.
* P. Sjölin, *Regularity of solutions to the Schrödinger equation*, Duke Math. J. **55** (1987),
  no. 3, 699–715, DOI `10.1215/s0012-7094-87-05535-9`.
* J. A. Barceló, J. Bennett, A. Carbery, and K. M. Rogers, *On the dimension of divergence sets
  of dispersive equations*, Math. Ann. **349** (2011), no. 3, 599–622,
  DOI `10.1007/s00208-010-0529-z`.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011, DOI `10.1007/978-3-642-15564-2`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, DOI `10.1515/9781400883899`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace
open scoped BesselPotentialSpace

namespace PaperLib.DispersiveDivergence

open BesselPotentialSpace

/-! ### Section 1: Self-Similar Product Cantor Sets and Tube-Volume Bounds -/

private lemma ofReal_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    ((∫ a, g a ∂μ : ℝ) : ℂ) = ∫ a, (g a : ℂ) ∂μ :=
  (integral_ofReal (𝕜 := ℂ)).symm

private lemma tendsto_ofReal_mul_inv_rpow {C α : ℝ} (hα : 0 < α) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C * (((k + 1 : ℕ) : ℝ)⁻¹) ^ α)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h0 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹) ^ α) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hα.ne'] using
      ((Real.continuous_rpow_const hα.le).tendsto 0).comp hinv
  simpa [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using h0.const_mul C)

private lemma exists_pow_le_and_lt_pow {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hr₀ : 0 < r) (hr₁ : r < 1) : ∃ m : ℕ, ρ ^ (m + 1) ≤ r ∧ r < ρ ^ m := by
  classical
  have hex : ∃ k : ℕ, ρ ^ k ≤ r :=
    let ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).eventually
      (gt_mem_nhds hr₀)).exists
    ⟨k, hk.le⟩
  set k := Nat.find hex with hk_eq
  have hk : ρ ^ k ≤ r := Nat.find_spec hex
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) fun h0 ↦ by
    rw [h0, pow_zero] at hk; linarith
  exact ⟨m, by rwa [hm] at hk, not_le.mp (Nat.find_min hex (by rw [← hk_eq, hm]; omega))⟩

private def cantorEval (ρ : ℝ) (s : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, if s k then (1 - ρ) * ρ ^ k else 0

private lemma summable_cantorTerm {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : ℕ → Bool) :
    Summable (fun k : ℕ ↦ if s k then (1 - ρ) * ρ ^ k else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun k ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ₀ k)])
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (1 - ρ))

private lemma cantorEval_mem_Icc {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : ℕ → Bool) :
    cantorEval ρ s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun _ ↦ by split_ifs <;> positivity, ?_⟩
  have h1 : (∑' k : ℕ, (1 - ρ) * ρ ^ k) = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ₀ hρ₁,
      mul_inv_cancel₀ (sub_pos.mpr hρ₁).ne']
  rw [← h1]
  exact (summable_cantorTerm hρ₀ hρ₁ s).tsum_le_tsum (fun k ↦ by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ₀ k)])
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (1 - ρ))

private lemma cantorEval_split {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : ℕ → Bool) (m : ℕ) :
    cantorEval ρ s =
      (∑ i ∈ Finset.range m, if s i then (1 - ρ) * ρ ^ i else 0) +
        ρ ^ m * cantorEval ρ (fun k ↦ s (k + m)) := by
  rw [cantorEval, ← (summable_cantorTerm hρ₀ hρ₁ s).sum_add_tsum_nat_add m]
  congr 1; rw [cantorEval, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_; split_ifs <;> [rw [pow_add]; simp]; ring

private lemma cantorEval_mem_dyadic_Icc {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (s : ℕ → Bool) (m : ℕ) :
    cantorEval ρ s ∈
      Icc (∑ j : Fin m, if s j.1 then (1 - ρ) * ρ ^ j.1 else 0)
        ((∑ j : Fin m, if s j.1 then (1 - ρ) * ρ ^ j.1 else 0) + ρ ^ m) := by
  rw [cantorEval_split hρ₀ hρ₁ s m,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ if s i then (1 - ρ) * ρ ^ i else 0) m]
  have hmem := cantorEval_mem_Icc hρ₀ hρ₁ (fun k ↦ s (k + m))
  exact ⟨le_add_of_nonneg_right (mul_nonneg (pow_nonneg hρ₀ m) hmem.1),
    add_le_add le_rfl (mul_le_of_le_one_right (pow_nonneg hρ₀ m) hmem.2)⟩

private lemma gap_le_abs_sub_cantorEval {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2)
    {s₁ s₂ : ℕ → Bool} {k : ℕ} (hp : ∀ i < k, s₁ i = s₂ i) (hne : s₁ k ≠ s₂ k) :
    (1 - 2 * ρ) * ρ ^ k ≤ |cantorEval ρ s₁ - cantorEval ρ s₂| := by
  have hρ₁ : ρ < 1 := by linarith
  have hord : ∀ {a b : ℕ → Bool}, (∀ i < k, a i = b i) → a k = false → b k = true →
      (1 - 2 * ρ) * ρ ^ k ≤ cantorEval ρ b - cantorEval ρ a := fun {a b} hab ha hb ↦ by
    have hpre : (∑ i ∈ Finset.range k, if a i then (1 - ρ) * ρ ^ i else 0) =
        ∑ i ∈ Finset.range k, if b i then (1 - ρ) * ρ ^ i else 0 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hab i (Finset.mem_range.mp hi)]
    rw [cantorEval_split hρ₀.le hρ₁ a (k + 1), cantorEval_split hρ₀.le hρ₁ b (k + 1),
      Finset.sum_range_succ, Finset.sum_range_succ, ha, hb, hpre]
    have hpa : ρ ^ (k + 1) * cantorEval ρ (fun j ↦ a (j + (k + 1))) ≤ ρ * ρ ^ k := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (by positivity)
        (cantorEval_mem_Icc hρ₀.le hρ₁ (fun j ↦ a (j + (k + 1)))).2
    have hpb : 0 ≤ ρ ^ (k + 1) * cantorEval ρ (fun j ↦ b (j + (k + 1))) :=
      mul_nonneg (pow_nonneg hρ₀.le (k + 1))
        (cantorEval_mem_Icc hρ₀.le hρ₁ (fun j ↦ b (j + (k + 1)))).1
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith
  cases h₁ : s₁ k <;> cases h₂ : s₂ k
  · exact absurd (h₁.trans h₂.symm) hne
  · rw [abs_sub_comm]; exact (hord hp h₁ h₂).trans (le_abs_self _)
  · exact (hord (fun i hi ↦ (hp i hi).symm) h₂ h₁).trans (le_abs_self _)
  · exact absurd (h₁.trans h₂.symm) hne

private lemma continuous_cantorEval {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Continuous (cantorEval ρ) :=
  continuous_tsum (fun k ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (1 - ρ) * ρ ^ k else 0)).comp (continuous_apply k))
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (1 - ρ)) fun k s ↦ by
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      split_ifs <;> [exact le_rfl; exact mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ₀ k)]

private def bernoulliBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_bernoulliBool : IsProbabilityMeasure bernoulliBool := by
  refine ⟨?_⟩
  simp only [bernoulliBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one, ENNReal.add_halves]

private lemma bernoulliBool_singleton (b : Bool) : bernoulliBool {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [bernoulliBool, one_div]

private lemma cantorProd_ball_bound (n : ℕ) {ρ β : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2)
    (hβ0 : 0 < β) (hpow_eq : ∀ m : ℕ, (ρ ^ m) ^ β = (((2 : ℝ) ^ m) ^ n)⁻¹) :
    let Φ : (Fin n → ℕ → Bool) → (Fin n → ℝ) := fun s i ↦ cantorEval ρ (s i)
    let _ : IsProbabilityMeasure bernoulliBool := isProbabilityMeasure_bernoulliBool
    let μ : Measure (Fin n → ℝ) :=
      (Measure.pi fun _ : Fin n ↦ Measure.infinitePi fun _ : ℕ ↦ bernoulliBool).map Φ
    μ (Set.range Φ) = 1 ∧ μ (Set.range Φ)ᶜ = 0 ∧
      ∀ x ∈ Set.range Φ, ∀ r : ℝ, 0 < r →
        μ (closedBall x r) ≤ ENNReal.ofReal (((2 : ℝ) ^ n / (1 - 2 * ρ) ^ β) * r ^ β) := by
  intro Φ _ μ
  have hρ₁ : ρ < 1 := by linarith
  have h12ρ : 0 < 1 - 2 * ρ := by linarith
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦
    (continuous_cantorEval hρ₀.le hρ₁).comp (continuous_apply i)
  have hS_closed : IsClosed (Set.range Φ) := (isCompact_range hΦ_cont).isClosed
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦
      Measure.infinitePi fun _ : ℕ ↦ bernoulliBool) := inferInstance
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hΦ_cont.measurable.aemeasurable).mpr inferInstance
  have hμS : μ (Set.range Φ) = 1 := by
    rw [Measure.map_apply hΦ_cont.measurable hS_closed.measurableSet,
      show Φ ⁻¹' Set.range Φ = univ from eq_univ_iff_forall.mpr fun s ↦ ⟨s, rfl⟩, measure_univ]
  refine ⟨hμS, by rw [measure_compl hS_closed.measurableSet (measure_ne_top μ _), measure_univ,
    hμS, tsub_self], ?_⟩
  rintro _ ⟨s, rfl⟩ r hr0
  by_cases hr_lt : r < 1 - 2 * ρ
  · obtain ⟨m, hm_le, hm_lt⟩ :=
      exists_pow_le_and_lt_pow hρ₀ hρ₁ (div_pos hr0 h12ρ) ((div_lt_one h12ρ).mpr hr_lt)
    let cyl : Set (Fin n → ℕ → Bool) :=
      Set.univ.pi fun i : Fin n ↦ Set.pi (Finset.range m) fun k ↦ {s i k}
    have hsub : Φ ⁻¹' closedBall (Φ s) r ⊆ cyl := by
      intro t ht i _ k hk; rw [mem_singleton_iff]; by_contra hne; classical
      have hex : ∃ j : ℕ, j < m ∧ t i j ≠ s i j := ⟨k, Finset.mem_range.mp hk, hne⟩
      have hspec := Nat.find_spec hex
      have hsep := gap_le_abs_sub_cantorEval hρ₀ hρ
        (fun j hj ↦ by by_contra h'; exact Nat.find_min hex hj ⟨hj.trans hspec.1, h'⟩) hspec.2
      have hpow_le : ρ ^ m ≤ ρ ^ Nat.find hex := pow_le_pow_of_le_one hρ₀.le hρ₁.le hspec.1.le
      have hdist : |cantorEval ρ (t i) - cantorEval ρ (s i)| ≤ r := by
        simpa [Real.dist_eq, Φ] using
          (dist_le_pi_dist (Φ t) (Φ s) i).trans (Metric.mem_closedBall.mp ht)
      have hr_lt' : r < (1 - 2 * ρ) * ρ ^ m :=
        ((div_lt_iff₀ h12ρ).mp hm_lt).trans_eq (mul_comm _ _)
      nlinarith
    have hcyl_meas : (Measure.pi fun _ : Fin n ↦ Measure.infinitePi fun _ : ℕ ↦ bernoulliBool)
        cyl = (((2 : ℝ≥0∞) ^ m) ^ n)⁻¹ := by
      dsimp only [cyl]; rw [Measure.pi_pi]
      have h1 : ∀ i : Fin n, (Measure.infinitePi fun _ : ℕ ↦ bernoulliBool)
          (Set.pi (Finset.range m) fun k ↦ {s i k}) = ((2 : ℝ≥0∞) ^ m)⁻¹ := fun i ↦ by
        rw [Measure.infinitePi_pi (fun _ : ℕ ↦ bernoulliBool) (fun k _ ↦ measurableSet_singleton _)]
        simp_rw [bernoulliBool_singleton, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
      simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
    rw [Measure.map_apply hΦ_cont.measurable measurableSet_closedBall]
    refine (measure_mono hsub).trans (hcyl_meas.trans_le ?_)
    have hpow_r : (((2 : ℝ) ^ (m + 1)) ^ n)⁻¹ ≤ (r / (1 - 2 * ρ)) ^ β :=
      hpow_eq (m + 1) ▸ Real.rpow_le_rpow (by positivity) hm_le hβ0.le
    rw [Real.div_rpow hr0.le h12ρ.le, pow_succ', mul_pow, mul_inv] at hpow_r
    have hle_real : (((2 : ℝ) ^ m) ^ n)⁻¹ ≤ (2 : ℝ) ^ n / (1 - 2 * ρ) ^ β * r ^ β := by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc (((2 : ℝ) ^ m) ^ n)⁻¹
          = (2 : ℝ) ^ n * (((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ m) ^ n)⁻¹) := by field_simp [h2n_pos.ne']
        _ ≤ (2 : ℝ) ^ n * (r ^ β / (1 - 2 * ρ) ^ β) := mul_le_mul_of_nonneg_left hpow_r h2n_pos.le
        _ = (2 : ℝ) ^ n / (1 - 2 * ρ) ^ β * r ^ β := by ring
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hle_real)
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  · push Not at hr_lt
    have h1 : (1 : ℝ) ≤ r ^ β / (1 - 2 * ρ) ^ β := by
      rw [← Real.div_rpow hr0.le h12ρ.le]
      exact Real.one_le_rpow ((one_le_div h12ρ).mpr hr_lt) hβ0.le
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
    exact ((measure_mono (subset_univ _)).trans_eq measure_univ).trans
      (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal (by
        calc (1 : ℝ) ≤ (2 : ℝ) ^ n * (r ^ β / (1 - 2 * ρ) ^ β) := by nlinarith
          _ = (2 : ℝ) ^ n / (1 - 2 * ρ) ^ β * r ^ β := by ring)))

private lemma dimH_cantorProd_pi (n : ℕ) {ρ β : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2)
    (hβ0 : 0 < β) (hpow_eq : ∀ m : ℕ, (ρ ^ m) ^ β = (((2 : ℝ) ^ m) ^ n)⁻¹) :
    dimH (Set.range (fun s : Fin n → ℕ → Bool ↦ fun i : Fin n ↦ cantorEval ρ (s i))) =
      ENNReal.ofReal β := by
  have hρ₁ : ρ < 1 := by linarith
  have h12ρ : 0 < 1 - 2 * ρ := by linarith
  let Φ : (Fin n → ℕ → Bool) → (Fin n → ℝ) := fun s i ↦ cantorEval ρ (s i)
  let S : Set (Fin n → ℝ) := Set.range Φ
  have : IsProbabilityMeasure bernoulliBool := isProbabilityMeasure_bernoulliBool
  let μ : Measure (Fin n → ℝ) :=
    (Measure.pi fun _ : Fin n ↦ Measure.infinitePi fun _ : ℕ ↦ bernoulliBool).map Φ
  obtain ⟨hμS, hμSc, hball⟩ := cantorProd_ball_bound n hρ₀ hρ hβ0 hpow_eq
  let C_F : ℝ := (2 : ℝ) ^ n / (1 - 2 * ρ) ^ β
  have hCF_pos : 0 < C_F := by positivity
  let β_nn : ℝ≥0 := ⟨β, hβ0.le⟩
  have hβ_eq : ENNReal.ofReal β = (β_nn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hβ0.le
  have hlower : ENNReal.ofReal β ≤ dimH S := by
    have hμH_ge : (ENNReal.ofReal C_F)⁻¹ ≤ μH[β] S := by
      rw [Measure.hausdorffMeasure_apply]
      refine le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one ?_
      refine le_iInf fun t ↦ le_iInf fun ht_cov ↦ le_iInf fun ht_diam ↦ ?_
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C_F *
          ∑' j, ⨆ _ : (t j).Nonempty, Metric.ediam (t j) ^ β := by
        rw [← hμS]
        refine (measure_mono ht_cov).trans ((measure_iUnion_le t).trans ?_)
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun j ↦ ?_
        by_cases hj : (t j ∩ S).Nonempty
        · obtain ⟨x, hxt, hxS⟩ := hj
          rw [ciSup_pos ⟨x, hxt⟩]
          rcases eq_or_lt_of_le (zero_le : 0 ≤ Metric.ediam (t j)) with hd0 | hd_pos
          · have hμ0 : μ (t j) = 0 := le_antisymm (ge_of_tendsto'
              (tendsto_ofReal_mul_inv_rpow (C := C_F) hβ0) fun k ↦
                (measure_mono fun y hy ↦ by
                  have hr0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
                  rw [Metric.mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff hr0.le, ← edist_dist]
                  exact (Metric.edist_le_ediam_of_mem hy hxt).trans (hd0 ▸ zero_le)).trans
                  (hball x hxS _ (by positivity))) zero_le
            rw [hμ0]; exact zero_le
          · have hd_lt_top : Metric.ediam (t j) ≠ ⊤ := ((ht_diam j).trans_lt ENNReal.one_lt_top).ne
            set r : ℝ := (Metric.ediam (t j)).toReal
            have hr0 : 0 < r := ENNReal.toReal_pos hd_pos.ne' hd_lt_top
            have hr_eq : ENNReal.ofReal r = Metric.ediam (t j) := ENNReal.ofReal_toReal hd_lt_top
            have hsub : t j ⊆ closedBall x r := fun y hy ↦ by
              rw [Metric.mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff hr0.le, ← edist_dist, hr_eq]
              exact Metric.edist_le_ediam_of_mem hy hxt
            refine (measure_mono hsub).trans ((hball x hxS r hr0).trans ?_)
            rw [ENNReal.ofReal_mul hCF_pos.le, ← ENNReal.ofReal_rpow_of_pos hr0, hr_eq]
        · have hsub : t j ⊆ Sᶜ := fun y hy hyS ↦ hj ⟨y, hy, hyS⟩
          rw [le_antisymm ((measure_mono hsub).trans hμSc.le) zero_le]; exact zero_le
      calc (ENNReal.ofReal C_F)⁻¹ = (ENNReal.ofReal C_F)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (ENNReal.ofReal C_F)⁻¹ * (ENNReal.ofReal C_F *
              ∑' j, ⨆ _ : (t j).Nonempty, Metric.ediam (t j) ^ β) := by gcongr
        _ = ∑' j, ⨆ _ : (t j).Nonempty, Metric.ediam (t j) ^ β := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hCF_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
    rw [hβ_eq]; refine le_dimH_of_hausdorffMeasure_ne_zero (d := β_nn) ?_
    change μH[β] S ≠ 0
    exact (lt_of_lt_of_le (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top) hμH_ge).ne'
  have hupper : dimH S ≤ ENNReal.ofReal β := by
    have hμH_le : μH[β] S ≤ 1 := by
      rw [Measure.hausdorffMeasure_apply]
      refine iSup₂_le fun r hr ↦ ?_
      have ht : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (ρ ^ m)) atTop (𝓝 0) := by
        simpa [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp
            (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁)
      obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hr)).exists
      let eW := Fintype.equivFin (Fin n → Fin m → Bool)
      let N : ℕ := Fintype.card (Fin n → Fin m → Bool)
      let leftEnd : (Fin n → Fin m → Bool) → Fin n → ℝ :=
        fun W i ↦ ∑ j : Fin m, if W i j then (1 - ρ) * ρ ^ j.1 else 0
      let box : (Fin n → Fin m → Bool) → Set (Fin n → ℝ) :=
        fun W ↦ Set.univ.pi fun i ↦ Icc (leftEnd W i) (leftEnd W i + ρ ^ m)
      let t : ℕ → Set (Fin n → ℝ) := fun k ↦ if hk : k < N then box (eW.symm ⟨k, hk⟩) else ∅
      have hcov : S ⊆ ⋃ k : ℕ, t k := by
        rintro _ ⟨s, rfl⟩
        let W : Fin n → Fin m → Bool := fun i j ↦ s i j.1
        refine mem_iUnion.mpr ⟨(eW W).1, ?_⟩
        have hlt : (eW W).1 < N := (eW W).2
        simp only [t, hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
        exact fun i _ ↦ cantorEval_mem_dyadic_Icc hρ₀.le hρ₁ (s i) m
      have hdiam_box : ∀ W, Metric.ediam (box W) ≤ ENNReal.ofReal (ρ ^ m) := fun W ↦ by
        refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
        rw [dist_pi_le_iff (pow_nonneg hρ₀.le m)]
        intro i; rw [Real.dist_eq, abs_sub_le_iff]
        exact ⟨by linarith [(hx i (mem_univ i)).2, (hy i (mem_univ i)).1],
          by linarith [(hy i (mem_univ i)).2, (hx i (mem_univ i)).1]⟩
      have hdiam : ∀ k : ℕ, Metric.ediam (t k) ≤ r := fun k ↦ by
        dsimp only [t]; split_ifs with hk; · exact (hdiam_box _).trans hm.le
        · simp
      refine iInf_le_of_le t (iInf_le_of_le hcov (iInf_le_of_le hdiam ?_))
      rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
        have hge : ¬ k < N := by simpa [Finset.mem_range] using hk
        simp [t, hge]]
      have hterm : ∀ k ∈ Finset.range N,
          (⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ β) ≤ ENNReal.ofReal ((ρ ^ m) ^ β) :=
        fun k hk ↦ iSup_le fun _ ↦ by
          have hk' : k < N := Finset.mem_range.mp hk
          rw [← ENNReal.ofReal_rpow_of_pos (pow_pos hρ₀ m)]
          exact ENNReal.rpow_le_rpow (by simp only [t, hk', ↓reduceDIte]; exact hdiam_box _) hβ0.le
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hpow_eq m,
        show (N : ℝ≥0∞) = ENNReal.ofReal (((2 : ℝ) ^ m) ^ n) by
          simp [N, Fintype.card_pi, ENNReal.ofReal_pow, Nat.cast_pow],
        ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel₀ (by positivity : (((2 : ℝ) ^ m) ^ n) ≠ 0), ENNReal.ofReal_one]
    rw [hβ_eq]; refine dimH_le_of_hausdorffMeasure_ne_top (d := β_nn) ?_
    change μH[β] S ≠ ⊤; exact (hμH_le.trans_lt ENNReal.one_lt_top).ne
  exact le_antisymm hupper hlower

private lemma volume_euc_coordBox {n : ℕ} (a b : Fin n → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (a i) (b i)} =
      ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (a i) (b i)} =
      e ⁻¹' (Set.univ.pi fun i ↦ Icc (a i) (b i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  rw [hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
    (Set.univ.pi fun i ↦ Icc (a i) (b i)) = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Real.volume_Icc

private lemma tubeVolume_cantorProd_euc {n : ℕ} {ρ β : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2)
    (hβ0 : 0 < β) (hpow_eq : ∀ m : ℕ, (ρ ^ m) ^ β = (((2 : ℝ) ^ m) ^ n)⁻¹) :
    ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      volume {x : EuclideanSpace ℝ (Fin n) |
          Metric.infDist x {y | ∀ i, y i ∈ Set.range (cantorEval ρ)} < r} ≤
        ENNReal.ofReal ((ρ⁻¹ + 2) ^ n * r ^ ((n : ℝ) - β)) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i, y i ∈ Set.range (cantorEval ρ)}
  have hρ₁ : ρ < 1 := by linarith
  have hK_ne : K.Nonempty := ⟨0, fun _ ↦ ⟨fun _ ↦ false, by simp [cantorEval]⟩⟩
  have hρ_inv_gt : (2 : ℝ) < ρ⁻¹ := (lt_inv_comm₀ two_pos hρ₀).mpr (by simpa [one_div] using hρ)
  intro r ⟨hr0, hr1⟩
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt1
  · have hsub : {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x K < 1} ⊆
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (-1 : ℝ) (ρ⁻¹ + 1)} := by
      intro x hx; obtain ⟨y, hyK, hxy⟩ := (Metric.infDist_lt_iff hK_ne).mp hx; intro i
      have hcoord : |x i - y i| ≤ dist x y := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) i
      obtain ⟨s, hs⟩ := hyK i
      have hyi := hs ▸ cantorEval_mem_Icc hρ₀.le hρ₁ s
      have habs := abs_sub_le_iff.mp (hcoord.trans hxy.le)
      exact ⟨by linarith [hyi.1, habs.2], by linarith [hyi.2, habs.1]⟩
    refine (measure_mono hsub).trans ?_
    rw [volume_euc_coordBox]
    simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.one_rpow, mul_one]
    rw [← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  · obtain ⟨m, hm_le, hm_lt⟩ := exists_pow_le_and_lt_pow hρ₀ hρ₁ hr0 hr_lt1
    let leftEnd : (Fin n → Fin m → Bool) → Fin n → ℝ :=
      fun W i ↦ ∑ j : Fin m, if W i j then (1 - ρ) * ρ ^ j.1 else 0
    let box : (Fin n → Fin m → Bool) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun W ↦ {x | ∀ i, x i ∈ Icc (leftEnd W i - r) (leftEnd W i + (ρ⁻¹ + 1) * r)}
    have hsub : {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x K < r} ⊆
        ⋃ W : Fin n → Fin m → Bool, box W := by
      intro x hx; obtain ⟨y, hyK, hxy⟩ := (Metric.infDist_lt_iff hK_ne).mp hx
      choose s hs using fun i : Fin n ↦ hyK i
      refine mem_iUnion.mpr ⟨fun i j ↦ s i j.1, fun i ↦ ?_⟩
      have hy_mem := cantorEval_mem_dyadic_Icc hρ₀.le hρ₁ (s i) m
      rw [hs i] at hy_mem
      have hcoord : |x i - y i| ≤ dist x y := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) i
      have habs := abs_sub_le_iff.mp (hcoord.trans hxy.le)
      have hρm_le : ρ ^ m ≤ ρ⁻¹ * r := by
        have h1 : ρ * ρ ^ m ≤ r := by simpa [pow_succ'] using hm_le
        calc ρ ^ m = ρ⁻¹ * (ρ * ρ ^ m) := by field_simp [hρ₀.ne']
          _ ≤ ρ⁻¹ * r := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ₀.le)
      exact ⟨by linarith [hy_mem.1, habs.2], by linarith [hy_mem.2, habs.1]⟩
    have hbox_vol : ∀ W : Fin n → Fin m → Bool,
        volume (box W) = ENNReal.ofReal (((ρ⁻¹ + 2) * r) ^ n) := fun W ↦ by
      rw [volume_euc_coordBox]
      simp only [show ∀ i : Fin n, leftEnd W i + (ρ⁻¹ + 1) * r - (leftEnd W i - r) =
        (ρ⁻¹ + 2) * r by intro _; ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by positivity)]
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le volume box).trans ?_)
    simp_rw [hbox_vol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card (Fin n → Fin m → Bool) : ℝ≥0∞) = ENNReal.ofReal (((2 : ℝ) ^ m) ^ n) by
        simp [Fintype.card_pi, ENNReal.ofReal_pow, Nat.cast_pow],
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2mn_le : ((2 : ℝ) ^ m) ^ n ≤ r ^ (-β) := by
      rw [Real.rpow_neg hr0.le]
      exact (le_inv_comm₀ (Real.rpow_pos_of_pos hr0 β)
        (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m) ^ n)).mp
        (hpow_eq m ▸ Real.rpow_le_rpow hr0.le hm_lt.le hβ0.le)
    calc ((2 : ℝ) ^ m) ^ n * ((ρ⁻¹ + 2) * r) ^ n
        ≤ r ^ (-β) * ((ρ⁻¹ + 2) ^ n * r ^ n) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2mn_le (by positivity)
      _ = (ρ⁻¹ + 2) ^ n * (r ^ (n : ℝ) * r ^ (-β)) := by rw [Real.rpow_natCast]; ring
      _ = (ρ⁻¹ + 2) ^ n * r ^ ((n : ℝ) - β) := by rw [← Real.rpow_add hr0, sub_eq_add_neg]

/-- For every dimension $n \in \mathbb{N}$ and target Hausdorff dimension $\beta \in (0, n)$,
there exists a nonempty compact subset $K \subseteq \mathbb{R}^n$ with exact Hausdorff dimension
$\dim_{\mathrm{H}}(K) = \beta$ and uniform upper Minkowski tube-volume bound
$\mathrm{vol}(\{x \in \mathbb{R}^n : \mathrm{dist}(x, K) < r\}) \le C r^{n - \beta}$
for all $r \in (0, 1]$. -/
theorem exists_compact_dimH_and_tubeVolume_euc {n : ℕ} {β : ℝ}
    (hβ0 : 0 < β) (hβ : β < (n : ℝ)) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K ∧ K.Nonempty ∧ dimH K = ENNReal.ofReal β ∧
        ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Ioc (0 : ℝ) 1,
          volume {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x K < r} ≤
            ENNReal.ofReal (C * r ^ ((n : ℝ) - β)) := by
  let ρ : ℝ := (2 : ℝ) ^ (-(n : ℝ) / β)
  have hρ₀ : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ_lt : ρ < 1 / 2 := by
    calc ρ = (2 : ℝ) ^ (-(n : ℝ) / β) := rfl
      _ < (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_iff₀ hβ0).mpr (by linarith))
      _ = 1 / 2 := by norm_num
  have hpow_eq : ∀ m : ℕ, (ρ ^ m) ^ β = (((2 : ℝ) ^ m) ^ n)⁻¹ := fun m ↦ by
    dsimp only [ρ]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / β)) m, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le,
      show -(n : ℝ) / β * (m : ℝ) * β = -((m * n : ℕ) : ℝ) by push_cast; field_simp [hβ0.ne'],
      Real.rpow_neg two_pos.le, Real.rpow_natCast, pow_mul]
  let S : Set (Fin n → ℝ) :=
    Set.range (fun s : Fin n → ℕ → Bool ↦ fun i : Fin n ↦ cantorEval ρ (s i))
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.range (cantorEval ρ)}
  have hK_eq : K = e '' S := by
    ext x; constructor
    · intro hx; choose s hs using fun i : Fin n ↦ hx i
      exact ⟨e.symm x, ⟨s, funext fun i ↦ hs i⟩, e.apply_symm_apply x⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩ i; exact ⟨s i, rfl⟩
  have hK_comp : IsCompact K := hK_eq ▸ (isCompact_range (continuous_pi fun i ↦
    (continuous_cantorEval hρ₀.le (by linarith)).comp (continuous_apply i))).image e.continuous
  have hdimK : dimH K = ENNReal.ofReal β := by
    have hdimS : dimH S = ENNReal.ofReal β := dimH_cantorProd_pi n hρ₀ hρ_lt hβ0 hpow_eq
    rw [hK_eq, ← hdimS]
    refine le_antisymm (e.toContinuousLinearMap.lipschitzWith.dimH_image_le S) ?_
    have hS_img : S = e.symm '' (e '' S) := by ext y; simp
    conv_lhs => rw [hS_img]
    exact e.symm.toContinuousLinearMap.lipschitzWith.dimH_image_le (e '' S)
  refine ⟨K, hK_comp, ⟨0, fun _ ↦ ⟨fun _ ↦ false, by simp [cantorEval]⟩⟩, hdimK,
    (ρ⁻¹ + 2) ^ n, by positivity, tubeVolume_cantorProd_euc hρ₀ hρ_lt hβ0 hpow_eq⟩

/-! ### Section 2: `L² ∩ L¹` Distance Singularity on `K` -/

private def distSingularity {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < Metric.infDist x K ∧ Metric.infDist x K < 1 then (Metric.infDist x K) ^ (-s) else 0

private lemma distSingularity_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ distSingularity K s x := by
  dsimp only [distSingularity]
  split_ifs with h
  · exact Real.rpow_nonneg h.1.le (-s)
  · exact le_rfl

private lemma measurable_distSingularity {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    Measurable (distSingularity K s) := by
  have hd := (Metric.continuous_infDist_pt (s := K)).measurable
  exact Measurable.ite
    ((measurableSet_lt measurable_const hd).inter (measurableSet_lt hd measurable_const))
    (hd.pow_const (-s)) measurable_const

private lemma volume_eq_zero_of_tubeVolume {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {α C : ℝ} (hα : 0 < α)
    (htube : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      volume {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x K < r} ≤
        ENNReal.ofReal (C * r ^ α)) :
    volume K = 0 :=
  le_antisymm (ge_of_tendsto' (tendsto_ofReal_mul_inv_rpow (C := C) hα) fun k ↦ by
    have hr0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
    exact (measure_mono fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hx, hr0]).trans
      (htube _ ⟨hr0, inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)⟩)) zero_le

private lemma memLp_two_distSingularity {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {s α C : ℝ} (hs0 : 0 < s) (hC : 0 < C) (h2s : 2 * s < α)
    (htube : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      volume {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x K < r} ≤
        ENNReal.ofReal (C * r ^ α)) :
    MemLp (distSingularity K s) 2 volume := by
  have hd_meas := (Metric.continuous_infDist_pt (s := K)).measurable
  have hmeas : AEStronglyMeasurable (distSingularity K s) volume :=
    (measurable_distSingularity K s).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ⟨hmeas.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg ‖distSingularity K s x‖)]
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | ((2 : ℝ) ^ (k + 1))⁻¹ ≤ Metric.infDist x K ∧ Metric.infDist x K < ((2 : ℝ) ^ k)⁻¹}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (measurableSet_le measurable_const hd_meas).inter (measurableSet_lt hd_meas measurable_const)
  have hsupp : ∀ x, x ∉ ⋃ k : ℕ, A k → ENNReal.ofReal (‖distSingularity K s x‖ ^ 2) = 0 := by
    intro x hx
    have hnot : ¬ (0 < Metric.infDist x K ∧ Metric.infDist x K < 1) := by
      rintro ⟨hd0, hd1⟩
      obtain ⟨k, hk_le, hk_lt⟩ := exists_pow_le_and_lt_pow (ρ := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) hd0 hd1
      exact hx (mem_iUnion.mpr ⟨k, by simpa [one_div, inv_pow] using hk_le,
        by simpa [one_div, inv_pow] using hk_lt⟩)
    simp [distSingularity, hnot]
  have hint_eq : (∫⁻ x, ENNReal.ofReal (‖distSingularity K s x‖ ^ 2) ∂volume) =
      ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (‖distSingularity K s x‖ ^ 2) ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.iUnion hA_meas)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ ⋃ k : ℕ, A k
    · simp [hx]
    · rw [Set.indicator_of_notMem hx, hsupp x hx]
  rw [hint_eq]
  refine (lintegral_iUnion_le A _).trans_lt ?_
  let q : ℝ := (2 : ℝ) ^ (2 * s - α)
  have hq1 : q < 1 := by
    simpa [q, Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : 2 * s - α < 0)
  have hterm : ∀ k : ℕ,
      (∫⁻ x in A k, ENNReal.ofReal (‖distSingularity K s x‖ ^ 2) ∂volume) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (2 * s) * q ^ k) := fun k ↦ by
    have hpt : ∀ x ∈ A k, ENNReal.ofReal (‖distSingularity K s x‖ ^ 2) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (2 * s)) := fun x hx ↦ by
      have hd0 : 0 < Metric.infDist x K := lt_of_lt_of_le (by positivity) hx.1
      have hd1 : Metric.infDist x K < 1 :=
        lt_of_lt_of_le hx.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
      have hval : ‖distSingularity K s x‖ ^ 2 = (Metric.infDist x K) ^ (-(2 * s)) := by
        simp only [distSingularity, hd0, hd1, and_self, ↓reduceIte,
          Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; congr 1; push_cast; ring
      rw [hval]
      refine ENNReal.ofReal_le_ofReal <|
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)).trans_eq ?_
      rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    refine (setLIntegral_mono' (hA_meas k) hpt).trans ?_
    rw [setLIntegral_const]
    have hvol : volume (A k) ≤ ENNReal.ofReal (C * (((2 : ℝ) ^ k)⁻¹) ^ α) :=
      (measure_mono fun (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ A k) ↦ hx.2).trans
        (htube _ ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩)
    calc ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (2 * s)) * volume (A k)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (2 * s)) *
            ENNReal.ofReal (C * (((2 : ℝ) ^ k)⁻¹) ^ α) := by gcongr
      _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (2 * s) * (C * (((2 : ℝ) ^ k)⁻¹) ^ α)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ (2 * s) * q ^ k) := by
            congr 1
            have h1 : ((2 : ℝ) ^ (k + 1)) ^ (2 * s) =
                (2 : ℝ) ^ (2 * s) * ((2 : ℝ) ^ (2 * s)) ^ k := by
              rw [pow_succ', Real.mul_rpow two_pos.le (by positivity),
                ← Real.rpow_natCast ((2 : ℝ) ^ (2 * s)) k, ← Real.rpow_natCast (2 : ℝ) k,
                ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ)]
            have h2 : (((2 : ℝ) ^ k)⁻¹) ^ α = ((2 : ℝ) ^ (-α)) ^ k := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k,
                ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
                ← Real.rpow_neg two_pos.le, ← Real.rpow_mul two_pos.le]
              congr 1; ring
            have h3 : ((2 : ℝ) ^ (2 * s)) ^ k * ((2 : ℝ) ^ (-α)) ^ k = q ^ k := by
              rw [← mul_pow, ← Real.rpow_add two_pos, ← sub_eq_add_neg]
            rw [h1, h2]
            calc (2 : ℝ) ^ (2 * s) * ((2 : ℝ) ^ (2 * s)) ^ k * (C * ((2 : ℝ) ^ (-α)) ^ k)
                = C * (2 : ℝ) ^ (2 * s) * (((2 : ℝ) ^ (2 * s)) ^ k * ((2 : ℝ) ^ (-α)) ^ k) := by
                  ring
              _ = C * (2 : ℝ) ^ (2 * s) * q ^ k := by rw [h3]
  refine (tsum_le_tsum hterm).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one (by positivity) hq1).mul_left _)]
  exact ENNReal.ofReal_lt_top

private lemma integrable_distSingularity {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {s α C : ℝ} (hs0 : 0 < s) (hC : 0 < C) (h2s : 2 * s < α)
    (htube : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      volume {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x K < r} ≤
        ENNReal.ofReal (C * r ^ α)) :
    Integrable (distSingularity K s) volume := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | Metric.infDist x K < 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt (Metric.continuous_infDist_pt (s := K)).measurable measurable_const
  have hS_fin : volume S < ⊤ := (htube 1 ⟨zero_lt_one, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
  have hintOn : IntegrableOn (distSingularity K s) S volume :=
    ((memLp_two_distSingularity hs0 hC h2s htube).restrict S).integrable one_le_two
  rw [← integrable_indicator_iff hS_meas] at hintOn
  refine hintOn.congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simp [hx]
  · have hx' : ¬ (Metric.infDist x K < 1) := hx
    simp [hx, distSingularity, hx']

/-! ### Section 3: `n`-Dimensional Gaussian Fourier Integral and Bessel-Gaussian Kernel -/

private lemma integrable_exp_neg_mul_norm_sq_euc {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖ξ‖ ^ 2)) volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e.symm volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm e
  rw [← hmp.integrable_comp_emb e.symm.measurableEmbedding]
  have hfact : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖ξ‖ ^ 2)) ∘ e.symm =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * (x i) ^ 2) := by
    ext x; simp only [Function.comp_apply]
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
  rw [hfact]
  exact Integrable.fintype_prod (μ := fun _ : Fin n ↦ (volume : Measure ℝ))
    fun _ ↦ integrable_exp_neg_mul_sq ha

private lemma integral_gaussian_euc_fourier {n : ℕ} {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (-(a : ℂ) * (‖ξ‖ ^ 2 : ℂ)) * Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ))) =
      (((Real.pi / a) ^ ((n : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2 / (4 * a))) : ℝ) : ℂ) := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e.symm volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm e
  rw [← hmp.integral_comp' (g := fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-(a : ℂ) * (‖ξ‖ ^ 2 : ℂ)) * Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ)))]
  have hfact : ∀ x : Fin n → ℝ,
      Complex.exp (-(a : ℂ) * (‖e.symm x‖ ^ 2 : ℂ)) *
          Complex.exp (Complex.I * (⟪z, e.symm x⟫_ℝ : ℂ)) =
        ∏ i : Fin n, (Complex.exp (Complex.I * (z i : ℂ) * (x i : ℂ)) *
          Complex.exp (-(a : ℂ) * (x i : ℂ) ^ 2)) := fun x ↦ by
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, mul_comm]
    congr 1
    · congr 1; rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [e, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul,
        MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply, WithLp.ofLp_toLp]; ring
    · congr 1; rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
  simp_rw [hfact]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (i : Fin n) (u : ℝ) ↦
      Complex.exp (Complex.I * (z i : ℂ) * (u : ℂ)) * Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2))]
  have h1d : ∀ i : Fin n,
      (∫ u : ℝ, Complex.exp (Complex.I * (z i : ℂ) * (u : ℂ)) *
          Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2)) =
        (((Real.pi / a) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-((z i : ℂ) ^ 2) / (4 * (a : ℂ))) := fun i ↦ by
    rw [fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha) (z i : ℂ)]
    congr 1; rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]; norm_num
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum]
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 : ℝ) / 2 * (n : ℝ) = (n : ℝ) / 2 by ring, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private def besselGaussianKernel (n : ℕ) (s : ℝ) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.Gamma (s / 2))⁻¹ *
    ∫ t in Ioi (0 : ℝ),
      t ^ (s / 2 - 1) * Real.exp (-t) *
        (Real.pi / ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t)) ^ ((n : ℝ) / 2) *
        Real.exp (-(‖z‖ ^ 2 /
          (4 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t))))

private lemma besselGaussianKernel_nonneg {n : ℕ} {s : ℝ} (hs0 : 0 < s) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ besselGaussianKernel n s N z :=
  mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs0)).le) <|
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by have : 0 < t := ht; positivity

private lemma integrableOn_besselGaussianIntegrand {n : ℕ} {s : ℝ} (hs0 : 0 < s) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun t : ℝ ↦
      t ^ (s / 2 - 1) * Real.exp (-t) *
        (Real.pi / ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t)) ^ ((n : ℝ) / 2) *
        Real.exp (-(‖z‖ ^ 2 /
          (4 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t))))) (Ioi 0) volume := by
  let M : ℝ := (Real.pi * ((N + 1 : ℕ) : ℝ) ^ 2) ^ ((n : ℝ) / 2)
  refine ((Real.GammaIntegral_convergent (half_pos hs0)).const_mul M).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  have hdiv_le : Real.pi / ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t) ≤
      Real.pi * ((N + 1 : ℕ) : ℝ) ^ 2 :=
    (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by linarith [show (0 : ℝ) ≤ ((2 * Real.pi)⁻¹) ^ 2 * t by positivity])).trans_eq
      (div_inv_eq_mul _ _)
  have hpow_le : (Real.pi / ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t)) ^
      ((n : ℝ) / 2) ≤ M := Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
  have hexp_le : Real.exp (-(‖z‖ ^ 2 /
      (4 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ ‖z‖ ^ 2 /
      (4 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t)) by positivity])
  rw [Real.norm_of_nonneg (by positivity)]
  calc t ^ (s / 2 - 1) * Real.exp (-t) *
          (Real.pi / ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t)) ^ ((n : ℝ) / 2) *
          Real.exp (-(‖z‖ ^ 2 /
            (4 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t))))
      ≤ t ^ (s / 2 - 1) * Real.exp (-t) * M * 1 := by gcongr
    _ = M * (Real.exp (-t) * t ^ (s / 2 - 1)) := by ring

private lemma integral_besselGaussian_eq_kernel {n : ℕ} {s : ℝ} (hs0 : 0 < s) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ : EuclideanSpace ℝ (Fin n),
        ((dispersiveGaussianCutoff (N + 1) ξ *
            (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ))) =
      (besselGaussianKernel n s N z : ℂ) := by
  have hsub : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) =
        (Real.Gamma (s / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ),
            t ^ (s / 2 - 1) * Real.exp (-((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) * t)) := fun ξ ↦ by
    have hr : 0 < 1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by positivity
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hs0) hr, one_div, Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le, ← neg_div, mul_comm ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2)),
      ← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos (half_pos hs0)).ne', one_mul]
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℂ := fun ξ t ↦
    ((t ^ (s / 2 - 1) * Real.exp (-t) : ℝ) : ℂ) *
      (Complex.exp (-(((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t : ℝ) : ℂ) *
          (‖ξ‖ ^ 2 : ℂ)) *
        Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ)))
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ((dispersiveGaussianCutoff (N + 1) ξ *
          (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ)) =
      ((Real.Gamma (s / 2))⁻¹ : ℂ) * ∫ t in Ioi (0 : ℝ), F ξ t := fun ξ ↦ by
    rw [hsub ξ, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, ofReal_integral,
      mul_left_comm ((dispersiveGaussianCutoff (N + 1) ξ : ℂ)), mul_assoc, mul_assoc,
      ← integral_mul_const, ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; dsimp only [F]
    rw [dispersiveGaussianCutoff_apply, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_exp]
    have hnorm : ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = ((2 * Real.pi)⁻¹) ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hexp_id :
        Complex.exp ((-(‖ξ‖ ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((-((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) * t) : ℝ) : ℂ) =
        Complex.exp ((-t : ℝ) : ℂ) *
          Complex.exp (-(((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t : ℝ) : ℂ) *
            (‖ξ‖ ^ 2 : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hnorm]; congr 1; push_cast; ring
    calc Complex.exp ((-(‖ξ‖ ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) *
            (((t ^ (s / 2 - 1) : ℝ) : ℂ) *
              Complex.exp ((-((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) * t) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ)))
        = ((t ^ (s / 2 - 1) : ℝ) : ℂ) *
            (Complex.exp ((-(‖ξ‖ ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) *
              Complex.exp ((-((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) * t) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ)) := by ring
      _ = ((t ^ (s / 2 - 1) : ℝ) : ℂ) * Complex.exp ((-t : ℝ) : ℂ) *
            (Complex.exp (-(((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t : ℝ) : ℂ) *
                (‖ξ‖ ^ 2 : ℂ)) *
              Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ))) := by rw [hexp_id]; ring
  simp_rw [hpt, integral_const_mul]
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ((integrable_exp_neg_mul_norm_sq_euc (a := (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹)
        (by positivity)).mul_prod (Real.GammaIntegral_convergent (half_pos hs0))).mono'
      (Measurable.aestronglyMeasurable (by dsimp only [Function.uncurry, F]; fun_prop)) ?_
    refine (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)).mono
      fun ⟨ξ, t⟩ ht ↦ ?_
    have ht0 : 0 < t := ht; dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_exp_ofReal]
    have hexp_le : Real.exp (-((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t) *
          ‖ξ‖ ^ 2) ≤ Real.exp (-((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) * ‖ξ‖ ^ 2) :=
      Real.exp_le_exp.mpr
        (by nlinarith [sq_nonneg ‖ξ‖, show (0 : ℝ) ≤ ((2 * Real.pi)⁻¹) ^ 2 * t by positivity])
    calc t ^ (s / 2 - 1) * Real.exp (-t) *
            Real.exp (-((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((2 * Real.pi)⁻¹) ^ 2 * t) * ‖ξ‖ ^ 2)
        ≤ t ^ (s / 2 - 1) * Real.exp (-t) *
            Real.exp (-((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = Real.exp (-((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) * ‖ξ‖ ^ 2) *
            (Real.exp (-t) * t ^ (s / 2 - 1)) := by ring
  rw [MeasureTheory.integral_integral_swap hF_int]
  dsimp only [besselGaussianKernel]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, ofReal_integral]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht; dsimp only [F]
  rw [integral_const_mul, integral_gaussian_euc_fourier (by positivity) z, ← Complex.ofReal_mul]
  congr 1; ring

private lemma besselGaussianKernel_lower_bound {n : ℕ} {s : ℝ} (hs0 : 0 < s) :
    ∃ c_ker : ℝ, 0 < c_ker ∧
      ∀ (N : ℕ) (z : EuclideanSpace ℝ (Fin n)),
        (((N + 1 : ℕ) : ℝ))⁻¹ ≤ ‖z‖ → ‖z‖ ≤ 1 →
          c_ker * ‖z‖ ^ (s - (n : ℝ)) ≤ besselGaussianKernel n s N z := by
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc0 : 0 < c := by positivity
  let c_ker : ℝ := (Real.Gamma (s / 2))⁻¹ * min 1 ((2 : ℝ) ^ (s / 2 - 1)) * Real.exp (-2) *
    (Real.pi / (1 + 2 * c ^ 2)) ^ ((n : ℝ) / 2) * Real.exp (-(1 / (4 * c ^ 2)))
  have hc_ker_pos : 0 < c_ker := by
    have : 0 < min 1 ((2 : ℝ) ^ (s / 2 - 1)) := lt_min zero_lt_one (by positivity)
    have : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs0)
    positivity
  refine ⟨c_ker, hc_ker_pos, fun N z hz_lo hz_hi ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_lo
  have hsub : Icc (‖z‖ ^ 2) (2 * ‖z‖ ^ 2) ⊆ Ioi (0 : ℝ) := fun _ ht ↦
    lt_of_lt_of_le (sq_pos_of_pos hz0) ht.1
  have hmono := setIntegral_mono_set (integrableOn_besselGaussianIntegrand hs0 N z)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by have : 0 < t := ht; positivity)
    (Filter.Eventually.of_forall hsub)
  dsimp only [besselGaussianKernel]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmono
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs0)).le))
  let L : ℝ := min 1 ((2 : ℝ) ^ (s / 2 - 1)) * Real.exp (-2) *
    (Real.pi / (1 + 2 * c ^ 2)) ^ ((n : ℝ) / 2) * Real.exp (-(1 / (4 * c ^ 2))) *
    ‖z‖ ^ (s - 2 - (n : ℝ))
  have hpt : ∀ t ∈ Icc (‖z‖ ^ 2) (2 * ‖z‖ ^ 2),
      L ≤ t ^ (s / 2 - 1) * Real.exp (-t) *
        (Real.pi / ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + c ^ 2 * t)) ^ ((n : ℝ) / 2) *
        Real.exp (-(‖z‖ ^ 2 / (4 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + c ^ 2 * t)))) := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hz0) ht.1
    have h1 : min 1 ((2 : ℝ) ^ (s / 2 - 1)) * ‖z‖ ^ (s - 2) ≤ t ^ (s / 2 - 1) := by
      rw [show t = (t / ‖z‖ ^ 2) * ‖z‖ ^ 2 by field_simp [hz0.ne'],
        Real.mul_rpow (by positivity) (sq_nonneg _),
        show (‖z‖ ^ 2) ^ (s / 2 - 1) = ‖z‖ ^ (s - 2) by
          rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz0.le]; congr 1; push_cast; ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz0.le _)
      rcases le_or_gt 0 (s / 2 - 1) with hpos | hneg
      · exact (min_le_left _ _).trans
          (Real.one_le_rpow ((one_le_div (sq_pos_of_pos hz0)).mpr ht.1) hpos)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by positivity)
          ((div_le_iff₀ (sq_pos_of_pos hz0)).mpr ht.2) hneg.le)
    have h2 : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith [ht.2, hz_hi])
    have ha_lo : c ^ 2 * ‖z‖ ^ 2 ≤ (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + c ^ 2 * t := by
      have : (0 : ℝ) ≤ (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
      nlinarith [ht.1, sq_nonneg c]
    have ha_hi : (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + c ^ 2 * t ≤ (1 + 2 * c ^ 2) * ‖z‖ ^ 2 := by
      have hNsq : (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ‖z‖ ^ 2 :=
        inv_pow ((N + 1 : ℕ) : ℝ) 2 ▸ pow_le_pow_left₀ (by positivity) hz_lo 2
      nlinarith [ht.2, sq_nonneg c]
    have h3 : (Real.pi / (1 + 2 * c ^ 2)) ^ ((n : ℝ) / 2) * ‖z‖ ^ (-(n : ℝ)) ≤
        (Real.pi / ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + c ^ 2 * t)) ^ ((n : ℝ) / 2) := by
      rw [show (Real.pi / (1 + 2 * c ^ 2)) ^ ((n : ℝ) / 2) * ‖z‖ ^ (-(n : ℝ)) =
            (Real.pi / ((1 + 2 * c ^ 2) * ‖z‖ ^ 2)) ^ ((n : ℝ) / 2) by
          rw [div_mul_eq_div_div, div_eq_mul_inv (Real.pi / (1 + 2 * c ^ 2)),
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (sq_nonneg _),
            ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz0.le, ← Real.rpow_neg hz0.le]
          congr 2; push_cast; ring]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ha_hi) (by positivity)
    have h4 : Real.exp (-(1 / (4 * c ^ 2))) ≤
        Real.exp (-(‖z‖ ^ 2 / (4 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + c ^ 2 * t)))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      calc ‖z‖ ^ 2 / (4 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + c ^ 2 * t))
          ≤ ‖z‖ ^ 2 / (4 * (c ^ 2 * ‖z‖ ^ 2)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        _ = 1 / (4 * c ^ 2) := by field_simp [hz0.ne', hc0.ne']
    have _hmin0 : 0 ≤ min 1 ((2 : ℝ) ^ (s / 2 - 1)) := le_min zero_le_one (by positivity)
    calc L = (min 1 ((2 : ℝ) ^ (s / 2 - 1)) * ‖z‖ ^ (s - 2)) * Real.exp (-2) *
              ((Real.pi / (1 + 2 * c ^ 2)) ^ ((n : ℝ) / 2) * ‖z‖ ^ (-(n : ℝ))) *
              Real.exp (-(1 / (4 * c ^ 2))) := by
            dsimp only [L]; rw [sub_eq_add_neg (s - 2), Real.rpow_add hz0]; ring
      _ ≤ t ^ (s / 2 - 1) * Real.exp (-t) *
            (Real.pi / ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + c ^ 2 * t)) ^ ((n : ℝ) / 2) *
            Real.exp (-(‖z‖ ^ 2 / (4 * ((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ + c ^ 2 * t)))) := by gcongr
  have hle_int := setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    ((integrableOn_besselGaussianIntegrand hs0 N z).mono_set hsub) measurableSet_Icc hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by nlinarith [sq_nonneg ‖z‖])] at hle_int
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle_int
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs0)).le))
  dsimp only [c_ker, L]
  rw [show ‖z‖ ^ (s - (n : ℝ)) = (2 * ‖z‖ ^ 2 - ‖z‖ ^ 2) * ‖z‖ ^ (s - 2 - (n : ℝ)) by
    rw [show 2 * ‖z‖ ^ 2 - ‖z‖ ^ 2 = ‖z‖ ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
      ← Real.rpow_add hz0]; congr 1; ring]
  ring

/-! ### Section 4: Convolution Representation and Universal Divergence Lower Bound -/

private lemma smoothRadialDispersiveOp_zero_re_eq_convolution {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    (ψ : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (hh_int : Integrable h volume)
    (hh₂ℂ : MemLp (fun y ↦ (h y : ℂ)) 2 volume)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ besselGaussianKernel n s N (x - y) * h y)
        volume ∧
      (smoothRadialDispersiveOp ψ (N + 1) 0
          (physFourierCLE n s (ofLp s (hh₂ℂ.toLp (fun y ↦ (h y : ℂ))))) x).re =
        ((2 * Real.pi) ^ n)⁻¹ *
          ∫ y : EuclideanSpace ℝ (Fin n), besselGaussianKernel n s N (x - y) * h y := by
  let hℂ : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (h y : ℂ)
  let f : DispersiveSobolevSpace n s := physFourierCLE n s (ofLp s (hh₂ℂ.toLp hℂ))
  have hh₁ℂ : Integrable hℂ volume := hh_int.ofReal
  have hf_ae : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          Complex.exp (-(Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) * hℂ y := by
    have h1 := physFourierCLE_apply_ae (ofLp s (hh₂ℂ.toLp hℂ))
    rw [toLp_ofLp] at h1
    have h3 := (Measure.quasiMeasurePreserving_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).ae_eq_comp
      (hh₁ℂ.coeFn_fourier_toLp hh₂ℂ)
    filter_upwards [h1, h3] with ξ e1 e3
    rw [e1]; dsimp only [Function.comp_apply] at e3; rw [e3, Real.fourier_eq]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_smul_right]
    congr 2; push_cast; field_simp [Real.pi_ne_zero]
  let gN : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    dispersiveGaussianCutoff (N + 1) ξ * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2)
  have hgN_cont : Continuous gN :=
    (by simp_rw [dispersiveGaussianCutoff_apply]; fun_prop :
      Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        dispersiveGaussianCutoff (N + 1) ξ).mul
      ((continuous_const.add ((continuous_const_smul _).norm.pow 2)).rpow_const fun ξ ↦
        Or.inl (show (1 : ℝ) + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 ≠ 0 by positivity))
  have hgN_int : Integrable gN volume := by
    refine (integrable_exp_neg_mul_norm_sq_euc (a := (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      (by positivity)).mono' hgN_cont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [gN]
    rw [dispersiveGaussianCutoff_apply, Real.norm_of_nonneg (by positivity),
      show -(‖ξ‖ ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2) = -((((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) * ‖ξ‖ ^ 2 by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le <|
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖(2 * Real.pi)⁻¹ • ξ‖])
        (by linarith)
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ := fun ξ y ↦
    (gN ξ : ℂ) * Complex.exp (Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ)) * hℂ y
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (hgN_int.mul_prod hh_int.norm).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (hgN_cont.comp continuous_fst)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.sub continuous_snd).inner continuous_fst))))).aestronglyMeasurable.mul
        hh₁ℂ.aestronglyMeasurable.comp_snd
    · refine ae_of_all _ fun ⟨ξ, y⟩ ↦ ?_
      dsimp only [Function.uncurry, G, hℂ]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
          dsimp only [gN]; rw [dispersiveGaussianCutoff_apply]; positivity),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  have hconv_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      besselGaussianKernel n s N (x - y) * h y) volume := by
    refine (Complex.reCLM.integrable_comp hG_int.integral_prod_right).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.uncurry]
    have hinner : (∫ ξ, G ξ y) = (besselGaussianKernel n s N (x - y) : ℂ) * hℂ y := by
      dsimp only [G]; rw [integral_mul_const, integral_besselGaussian_eq_kernel hs0 N (x - y)]
    rw [Complex.reCLM_apply, hinner]; simp [hℂ]
  refine ⟨hconv_int, ?_⟩
  change (smoothRadialDispersiveOp ψ (N + 1) 0 f x).re = _
  rw [smoothRadialDispersiveOp_apply]
  have h_int_eq : (∫ ξ : EuclideanSpace ℝ (Fin n),
        (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + 0 * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) =
      ∫ ξ : EuclideanSpace ℝ (Fin n), ∫ y : EuclideanSpace ℝ (Fin n), G ξ y := by
    refine integral_congr_ae (hf_ae.mono fun ξ hξ ↦ ?_)
    dsimp only at hξ ⊢
    rw [hξ, zero_mul, add_zero, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [G, gN]; rw [Complex.ofReal_mul, inner_sub_left]
    rw [show Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * Complex.exp (-(Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  rw [h_int_eq, MeasureTheory.integral_integral_swap hG_int]
  have hswap : (∫ y : EuclideanSpace ℝ (Fin n), ∫ ξ : EuclideanSpace ℝ (Fin n), G ξ y) =
      ((∫ y : EuclideanSpace ℝ (Fin n), besselGaussianKernel n s N (x - y) * h y : ℝ) : ℂ) := by
    rw [ofReal_integral]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only [G]
    rw [integral_mul_const, integral_besselGaussian_eq_kernel hs0 N (x - y), ← Complex.ofReal_mul]
  rw [hswap, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma dyadic_annulus_volume_real {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    volume.real {y : EuclideanSpace ℝ (Fin n) |
        ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ‖y - x‖ ∧ ‖y - x‖ < ((2 : ℝ) ^ k)⁻¹} =
      (1 - ((2 : ℝ) ^ n)⁻¹) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (((2 : ℝ) ^ k) ^ n)⁻¹ := by
  have hset : {y : EuclideanSpace ℝ (Fin n) |
        ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ‖y - x‖ ∧ ‖y - x‖ < ((2 : ℝ) ^ k)⁻¹} =
      Metric.ball x (((2 : ℝ) ^ k)⁻¹) \ Metric.ball x (((2 : ℝ) ^ (k + 1))⁻¹) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, not_lt, and_comm]
  have hsub : Metric.ball x (((2 : ℝ) ^ (k + 1))⁻¹) ⊆ Metric.ball x (((2 : ℝ) ^ k)⁻¹) :=
    Metric.ball_subset_ball
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_succ k)))
  rw [hset, Measure.real_def,
    measure_sdiff hsub measurableSet_ball.nullMeasurableSet (measure_ball_lt_top (x := x)).ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ball_lt_top (x := x)).ne,
    Measure.addHaar_ball_of_pos volume x (by positivity),
    Measure.addHaar_ball_of_pos volume x (by positivity), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), inv_pow, inv_pow, pow_succ', mul_pow, mul_inv,
    ← Measure.real_def]
  ring

private lemma exists_radialDispersiveDivergenceSet_dimH_ge {n : ℕ} (hn : 1 ≤ n)
    (ψ : ℝ → ℝ) {s β : ℝ} (hs0 : 0 < s) (hβ0 : 0 < β) (hβ : β < (n : ℝ) - 2 * s) :
    ∃ f : DispersiveSobolevSpace n s,
      ENNReal.ofReal β ≤ dimH (radialDispersiveDivergenceSet ψ f) := by
  obtain ⟨K, hK_comp, hK_ne, hK_dim, C, hC, htube⟩ :=
    exists_compact_dimH_and_tubeVolume_euc hβ0 (by linarith : β < (n : ℝ))
  have hK_vol : volume K = 0 := volume_eq_zero_of_tubeVolume (by linarith : 0 < (n : ℝ) - β) htube
  let h : EuclideanSpace ℝ (Fin n) → ℝ := distSingularity K s
  have hh_lp : MemLp h 2 volume := memLp_two_distSingularity hs0 hC (by linarith) htube
  have hh_int : Integrable h volume := integrable_distSingularity hs0 hC (by linarith) htube
  have hh₂ℂ : MemLp (fun y ↦ (h y : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hh_lp
  let f : DispersiveSobolevSpace n s :=
    physFourierCLE n s (ofLp s (hh₂ℂ.toLp (fun y ↦ (h y : ℂ))))
  refine ⟨f, hK_dim ▸ dimH_mono fun x hxK ↦ ?_⟩
  rw [mem_radialDispersiveDivergenceSet_iff]
  rintro ⟨v, hv, -, -⟩
  have hre_tend : Tendsto (fun N : ℕ ↦ (smoothRadialDispersiveOp ψ (N + 1) 0 f x).re)
      atTop (𝓝 v.re) := (Complex.continuous_re.tendsto v).comp hv
  obtain ⟨c_ker, hc_ker_pos, hker_lb⟩ := besselGaussianKernel_lower_bound (n := n) hs0
  let c_ann : ℝ := (1 - ((2 : ℝ) ^ n)⁻¹) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hc_ann_pos : 0 < c_ann := mul_pos
    (by linarith [inv_anti₀ two_pos (by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hn)])
    (by rw [Measure.real_def]
        exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, by simp⟩).ne'
          (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n)))).ne)
  let c_step : ℝ := ((2 * Real.pi) ^ n)⁻¹ * (c_ker * c_ann)
  have hc_step_pos : 0 < c_step := by positivity
  have h_lb : ∀ M N : ℕ, 2 ^ M ≤ N + 1 →
      c_step * (M : ℝ) ≤ (smoothRadialDispersiveOp ψ (N + 1) 0 f x).re := fun M N hMN ↦ by
    have hconv := smoothRadialDispersiveOp_zero_re_eq_convolution hs0 ψ h hh_int hh₂ℂ N x
    rw [hconv.2]
    let E : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
      {y | ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ‖y - x‖ ∧ ‖y - x‖ < ((2 : ℝ) ^ k)⁻¹}
    have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
      (measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable).inter
        (measurableSet_lt (continuous_id.sub continuous_const).norm.measurable measurable_const)
    have hE_disj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) E := by
      intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro y hyi hyj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hyi.1, hyj.2, inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (i + 1))
          (pow_le_pow_right₀ one_le_two hlt)]
      · linarith [hyj.1, hyi.2, inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))
          (pow_le_pow_right₀ one_le_two hgt)]
    have h_shell : ∀ k ∈ Finset.range M,
        c_ker * c_ann ≤ ∫ y in E k, besselGaussianKernel n s N (x - y) * h y := fun k hk ↦ by
      have hkM : k + 1 ≤ M := Finset.mem_range.mp hk
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦
          c_ker * ((2 : ℝ) ^ k) ^ n) (E k) volume :=
        integrableOn_const ((measure_mono fun y hy ↦ by
          simpa [Metric.mem_ball, dist_eq_norm] using hy.2).trans_lt
          (measure_ball_lt_top (x := x))).ne
      have hae_le : ∀ᵐ y ∂volume.restrict (E k),
          c_ker * ((2 : ℝ) ^ k) ^ n ≤ besselGaussianKernel n s N (x - y) * h y := by
        have hae_notK : ∀ᵐ y ∂volume.restrict (E k), y ∉ K :=
          ae_restrict_of_ae (by rw [ae_iff]; simpa using hK_vol)
        filter_upwards [ae_restrict_mem (hE_meas k), hae_notK] with y hyE hyK
        have hyx_pos : 0 < ‖y - x‖ := lt_of_lt_of_le (by positivity) hyE.1
        have hker := hker_lb N (x - y)
          (by rw [norm_sub_rev]
              exact (inv_anti₀ (by positivity)
                ((pow_le_pow_right₀ one_le_two hkM).trans (by exact_mod_cast hMN))).trans hyE.1)
          (by rw [norm_sub_rev]
              exact hyE.2.le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
        rw [norm_sub_rev] at hker
        have hd_pos : 0 < Metric.infDist y K :=
          lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
            hyK ((hK_comp.isClosed.mem_iff_infDist_zero hK_ne).mpr h0.symm)
        have hd_le : Metric.infDist y K ≤ ‖y - x‖ := by
          simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxK
        have hd_lt1 : Metric.infDist y K < 1 :=
          lt_of_le_of_lt hd_le (hyE.2.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
        have hh_ge : ‖y - x‖ ^ (-s) ≤ h y := by
          dsimp only [h, distSingularity]
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hd_pos, hd_lt1⟩ hnot]
          exact Real.rpow_le_rpow_of_nonpos hd_pos hd_le (by linarith)
        have hpow_ge : ((2 : ℝ) ^ k) ^ n ≤ ‖y - x‖ ^ (-(n : ℝ)) := by
          refine le_trans (le_of_eq ?_)
            (Real.rpow_le_rpow_of_nonpos hyx_pos hyE.2.le (neg_nonpos.mpr (Nat.cast_nonneg n)))
          rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
            Real.rpow_natCast]
        calc c_ker * ((2 : ℝ) ^ k) ^ n
            ≤ c_ker * ‖y - x‖ ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_left hpow_ge hc_ker_pos.le
          _ = (c_ker * ‖y - x‖ ^ (s - (n : ℝ))) * ‖y - x‖ ^ (-s) := by
              rw [mul_assoc, ← Real.rpow_add hyx_pos]; congr 2; ring
          _ ≤ besselGaussianKernel n s N (x - y) * h y :=
              mul_le_mul hker hh_ge (by positivity) (besselGaussianKernel_nonneg hs0 N (x - y))
      have hint_mono := integral_mono_ae hconst_int hconv.1.integrableOn hae_le
      rw [setIntegral_const, smul_eq_mul, dyadic_annulus_volume_real x k] at hint_mono
      refine le_trans (le_of_eq ?_) hint_mono
      dsimp only [c_ann]
      field_simp [(pow_pos (pow_pos (two_pos (α := ℝ)) k) n).ne']
    have hsum_le : (M : ℝ) * (c_ker * c_ann) ≤
        ∫ y : EuclideanSpace ℝ (Fin n), besselGaussianKernel n s N (x - y) * h y := by
      have hsum1 : (M : ℝ) * (c_ker * c_ann) ≤
          ∑ k ∈ Finset.range M, ∫ y in E k, besselGaussianKernel n s N (x - y) * h y := by
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum h_shell
      refine hsum1.trans ?_
      rw [← integral_biUnion_finset (Finset.range M) (fun k _ ↦ hE_meas k) hE_disj
        (fun k _ ↦ hconv.1.integrableOn)]
      exact setIntegral_le_integral hconv.1 (ae_of_all _ fun y ↦
        mul_nonneg (besselGaussianKernel_nonneg hs0 N (x - y)) (distSingularity_nonneg K s y))
    calc c_step * (M : ℝ)
        = ((2 * Real.pi) ^ n)⁻¹ * ((M : ℝ) * (c_ker * c_ann)) := by dsimp only [c_step]; ring
      _ ≤ ((2 * Real.pi) ^ n)⁻¹ *
            ∫ y : EuclideanSpace ℝ (Fin n), besselGaussianKernel n s N (x - y) * h y :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt ((v.re + 1) / c_step)
  have hM_gt : v.re + 1 < c_step * (M : ℝ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hc_step_pos).mp hM
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hre_tend.eventually (gt_mem_nhds (show v.re < v.re + 1 by linarith)))
  let N : ℕ := max N₀ (2 ^ M)
  linarith [hN₀ N (le_max_left _ _),
    h_lb M N (le_trans (le_max_right N₀ (2 ^ M)) (Nat.le_succ N))]

/-- **Universal Sobolev singularity divergence lower bound**: for every radial dispersion symbol
$\psi : \mathbb{R} \to \mathbb{R}$, dimension $n \ge 1$, and Sobolev regularity
$0 < s < n / 2$,
$$n - 2s \le \mathfrak{d}^{\mathrm{phys}}_{\psi, n}(s).$$ -/
theorem sub_two_mul_le_dispersiveDivergenceDim (ψ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs : s < (n : ℝ) / 2) :
    ENNReal.ofReal ((n : ℝ) - 2 * s) ≤ dispersiveDivergenceDim ψ n s := by
  rw [dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim,
    radialDispersiveDivergenceDim_def]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ : ℝ := min (ε : ℝ) (((n : ℝ) - 2 * s) / 2)
  have hδ0 : 0 < δ := lt_min (by exact_mod_cast hε) (by linarith)
  let β : ℝ := ((n : ℝ) - 2 * s) - δ
  have hβ0 : 0 < β := by
    have : δ ≤ ((n : ℝ) - 2 * s) / 2 := min_le_right _ _
    dsimp only [β]; linarith
  obtain ⟨f, hf⟩ := exists_radialDispersiveDivergenceSet_dimH_ge hn ψ hs0 hβ0 (sub_lt_self _ hδ0)
  calc ENNReal.ofReal ((n : ℝ) - 2 * s)
      = ENNReal.ofReal (β + δ) := by dsimp only [β]; ring_nf
    _ = ENNReal.ofReal β + ENNReal.ofReal δ := ENNReal.ofReal_add hβ0.le hδ0.le
    _ ≤ ENNReal.ofReal β + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    _ ≤ (⨆ f : DispersiveSobolevSpace n s,
          dimH (radialDispersiveDivergenceSet ψ f)) + (ε : ℝ≥0∞) :=
        add_le_add (le_iSup_of_le f hf) le_rfl

end PaperLib.DispersiveDivergence

end
