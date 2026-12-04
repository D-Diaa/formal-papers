module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiMinimizer
public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiOptimality

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Envelope Theorem (Differentiability of `parisiVariationalInf` in `β_p^2`)

Proves under standard Lean axioms that for any admissible mixed $p$-spin weight sequence `β` with
`0 < pSpinCovSeries β 1`, any `p ≥ 2`, any external field `h : ℝ`, and the unique Parisi
minimizer `ζ₀` of `parisiFunctional β h`:
1. Minimizers `ζ_t` of the `β_p^2 ↦ t` updated Parisi functional converge weak-$*$ to `ζ₀` as
   `t → (β p)^2` within `[0, ∞)`.
2. `HasDerivWithinAt (fun t ↦ parisiVariationalInf (Function.update β p (Real.sqrt t)) h)
     ((1 / 2 : ℝ) * (1 - ∫ q, q^p ∂ζ₀)) (Set.Ici 0) ((β p)^2)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section EnvelopeHelpers

private lemma pSpinCovSecondDeriv_update_abs {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovSecondDeriv (Function.update β p (Real.sqrt ((β p) ^ 2))) s =
      pSpinCovSecondDeriv β s := by
  rw [pSpinCovSecondDeriv_update hβ hp _ hs, Real.sq_sqrt (sq_nonneg _), sub_self, mul_zero,
    zero_mul, add_zero]

private lemma pSpinCovDeriv_update_abs' {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovDeriv (Function.update β p (Real.sqrt ((β p) ^ 2))) s = pSpinCovDeriv β s := by
  rw [pSpinCovDeriv_update hβ hp _ hs, Real.sq_sqrt (sq_nonneg _), sub_self, mul_zero, zero_mul,
    add_zero]

lemma parisiInit_update_sq_eq {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) (x : ℝ) :
    parisiInit (Function.update β p (Real.sqrt ((β p) ^ 2))) ζ x = parisiInit β ζ x := by
  let β' := Function.update β p (Real.sqrt ((β p) ^ 2))
  have hβ' := isAdmissiblePSpinWeights_update hβ p (Real.sqrt ((β p) ^ 2))
  have hcov_eq : ∀ q ∈ Set.Icc (0 : ℝ) 1, pSpinCovDeriv β' q = pSpinCovDeriv β q :=
    fun q hq ↦ pSpinCovDeriv_update_abs' hβ hp (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)
  have hdyadic : ∀ n : ℕ, parisiDyadicInit β' ζ n x = parisiDyadicInit β ζ n x :=
    fun n ↦ by
      have hback : ∀ m ≤ 2 ^ n,
          parisiDyadicBackward β' ζ n m = parisiDyadicBackward β ζ n m := fun m ↦ by
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
          ext y
          simp only [parisiDyadicBackward_succ_lt _ ζ n m hlt]
          set r := 2 ^ n - 1 - m
          have hr0 : 0 ≤ (r : ℝ) / (2 : ℝ) ^ n := by positivity
          have hr1 : (r : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r ≤ 2 ^ n)
          have hrn0 : 0 ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
          have hrn1 : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
          rw [ih hlt.le, hcov_eq _ ⟨hrn0, hrn1⟩, hcov_eq _ ⟨hr0, hr1⟩]
      simpa only [parisiDyadicInit_def] using congrFun (hback (2 ^ n) le_rfl) x
  have h1 := (tendsto_parisiDyadicInitGen hβ' ζ x).congr hdyadic
  exact tendsto_nhds_unique h1 (tendsto_parisiDyadicInitGen hβ ζ x)

lemma parisiFunctional_update_sq_eq {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (h : ℝ) (ζ : ParisiMeasure) :
    parisiFunctional (Function.update β p (Real.sqrt ((β p) ^ 2))) h ζ =
      parisiFunctional β h ζ := by
  let β' := Function.update β p (Real.sqrt ((β p) ^ 2))
  rw [parisiFunctional_def, parisiFunctional_def, parisiInit_update_sq_eq hβ hp ζ h]
  congr 2
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [pSpinCovSecondDeriv_update_abs hβ hp (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)]

lemma parisiVariationalInf_update_sq_eq {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (h : ℝ) :
    parisiVariationalInf (Function.update β p (Real.sqrt ((β p) ^ 2))) h =
      parisiVariationalInf β h := by
  rw [parisiVariationalInf_def, parisiVariationalInf_def]
  congr 1; ext y
  simp only [Set.mem_range, parisiFunctional_update_sq_eq hβ hp h]

lemma parisiFunctional_update_sub_eq {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (h : ℝ) (ζ : ParisiMeasure) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    parisiFunctional (Function.update β p (Real.sqrt t₁)) h ζ -
        parisiFunctional (Function.update β p (Real.sqrt t₂)) h ζ =
      (parisiInit (Function.update β p (Real.sqrt t₁)) ζ h -
        parisiInit (Function.update β p (Real.sqrt t₂)) ζ h) -
        (1 / 2 : ℝ) * ((p : ℝ) - 1) * (t₁ - t₂) *
          (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p
            ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) := by
  let β₁ := Function.update β p (Real.sqrt t₁)
  let β₂ := Function.update β p (Real.sqrt t₂)
  have h1 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₁)
  have h2 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₂)
  let μ := (ζ : Measure (Set.Icc (0 : ℝ) 1))
  rw [parisiFunctional_def, parisiFunctional_def, integral_Icc_mul_parisiCDF_eq h1 ζ,
    integral_Icc_mul_parisiCDF_eq h2 ζ]
  have hI1 : Integrable
      (fun q : Set.Icc (0 : ℝ) 1 ↦ pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) μ :=
    ((continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp
      (((continuousOn_id.mul (continuousOn_pSpinCovDeriv h1)).sub
        (continuousOn_pSpinCovSeries h1)).mono
          (Set.Icc_subset_Icc (by norm_num) le_rfl)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hI2 : Integrable
      (fun q : Set.Icc (0 : ℝ) 1 ↦ pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) μ :=
    ((continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp
      (((continuousOn_id.mul (continuousOn_pSpinCovDeriv h2)).sub
        (continuousOn_pSpinCovSeries h2)).mono
          (Set.Icc_subset_Icc (by norm_num) le_rfl)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hpt : (fun q : Set.Icc (0 : ℝ) 1 ↦
      (pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) -
        (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ))) =
      fun q : Set.Icc (0 : ℝ) 1 ↦ ((p : ℝ) - 1) * (t₁ - t₂) * (1 - (q : ℝ) ^ p) := by
    ext q
    have hq1 : |(q : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [q.2.1], q.2.2⟩
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [pSpinCovTheta_update hβ hp (Real.sqrt t₁) (by norm_num),
      pSpinCovTheta_update hβ hp (Real.sqrt t₂) (by norm_num),
      pSpinCovTheta_update hβ hp (Real.sqrt t₁) hq1,
      pSpinCovTheta_update hβ hp (Real.sqrt t₂) hq1,
      Real.sq_sqrt ht₁, Real.sq_sqrt ht₂, hcast]
    simp only [one_pow, mul_one]
    ring
  have hp_int : Integrable (fun q : Set.Icc (0 : ℝ) 1 ↦ (q : ℝ) ^ p) μ :=
    (continuous_subtype_val.pow p).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint :
      ∫ q : Set.Icc (0 : ℝ) 1, (pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) ∂μ -
        ∫ q : Set.Icc (0 : ℝ) 1, (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) ∂μ =
      ((p : ℝ) - 1) * (t₁ - t₂) *
        (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p ∂μ) := by
    rw [← integral_sub hI1 hI2, hpt, integral_const_mul,
      integral_sub (integrable_const (1 : ℝ)) hp_int]
    simp [μ]
  have hsub : (parisiInit β₁ ζ h -
        (1 / 2 : ℝ) * ∫ q, (pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) ∂μ) -
      (parisiInit β₂ ζ h -
        (1 / 2 : ℝ) * ∫ q, (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) ∂μ) =
      (parisiInit β₁ ζ h - parisiInit β₂ ζ h) - (1 / 2 : ℝ) *
        (∫ q, (pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) ∂μ -
          ∫ q, (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) ∂μ) := by ring
  change (parisiInit β₁ ζ h -
      (1 / 2 : ℝ) * ∫ q, (pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) ∂μ) -
    (parisiInit β₂ ζ h -
      (1 / 2 : ℝ) * ∫ q, (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) ∂μ) = _
  rw [hsub, hint]
  ring

private lemma le_parisiFunctional_of_isMinimizer {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) {ζ₀ : ParisiMeasure}
    (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h) :
    ∀ ζ : ParisiMeasure,
      parisiFunctional β h ζ₀ ≤ parisiFunctional β h ζ := fun ζ ↦ by
  rw [hζ₀, parisiVariationalInf_def]
  have hbdd : BddBelow (Set.range (parisiFunctional β h)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.bddBelow_image (continuous_parisiFunctionalGen hβ h).continuousOn
  exact csInf_le hbdd ⟨ζ, rfl⟩

lemma tendsto_parisiMinimizer_update {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) {p : ℕ} (hp : 2 ≤ p) (h : ℝ)
    {ζ₀ : ParisiMeasure} (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h)
    (ζf : ℝ → ParisiMeasure)
    (hζf : ∀ t ≥ 0, parisiFunctional (Function.update β p (Real.sqrt t)) h (ζf t) =
      parisiVariationalInf (Function.update β p (Real.sqrt t)) h) :
    Tendsto ζf (𝓝[Set.Ici 0] ((β p) ^ 2)) (𝓝 ζ₀) := by
  let t₀ := (β p) ^ 2
  have ht₀ : 0 ≤ t₀ := sq_nonneg (β p)
  rw [tendsto_nhds]
  intro U hU hζ₀U
  let F : Set ParisiMeasure := Uᶜ
  by_cases hF : F.Nonempty
  · have hFc : IsCompact F := hU.isClosed_compl.isCompact
    obtain ⟨ζ₁, hζ₁F, hmin₁⟩ :=
      hFc.exists_isMinOn hF (continuous_parisiFunctionalGen hβ h).continuousOn
    obtain ⟨_, _, huniq⟩ := existsUnique_parisiMinimizer_pure hβ hpos h
    have hne : ζ₁ ≠ ζ₀ := fun heq ↦ hζ₁F (heq ▸ hζ₀U)
    have hne_val : parisiFunctional β h ζ₁ ≠ parisiVariationalInf β h := fun heq ↦
      hne ((huniq ζ₁ heq).trans (huniq ζ₀ hζ₀).symm)
    have hle_val : parisiVariationalInf β h ≤ parisiFunctional β h ζ₁ :=
      hζ₀ ▸ le_parisiFunctional_of_isMinimizer hβ h hζ₀ ζ₁
    have hlt_val : parisiVariationalInf β h < parisiFunctional β h ζ₁ :=
      lt_of_le_of_ne hle_val hne_val.symm
    let η : ℝ := parisiFunctional β h ζ₁ - parisiVariationalInf β h
    have hη : 0 < η := sub_pos.mpr hlt_val
    let δ : ℝ := η / (2 * (p : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hdt : |t - t₀| < δ := by simpa [Real.dist_eq] using ht.1
    have ht0 : 0 ≤ t := ht.2
    have hF_bd : |parisiFunctional β h (ζf t) -
        parisiVariationalInf (Function.update β p (Real.sqrt t)) h| ≤
        (p : ℝ) * |t - t₀| := by
      rw [← parisiFunctional_update_sq_eq hβ hp h (ζf t), ← hζf t ht0]
      simpa only [abs_sub_comm t₀ t] using
        abs_parisiFunctional_update_sub_le hβ hp h (ζf t) ht₀ ht0
    have hV_bd : |parisiVariationalInf (Function.update β p (Real.sqrt t)) h -
        parisiVariationalInf β h| ≤ (p : ℝ) * |t - t₀| := by
      rw [← parisiVariationalInf_update_sq_eq hβ hp h]
      exact abs_parisiVariationalInf_update_sub_le hβ hp h ht0 ht₀
    have htri := abs_sub_le (parisiFunctional β h (ζf t))
      (parisiVariationalInf (Function.update β p (Real.sqrt t)) h)
      (parisiVariationalInf β h)
    have hgap : parisiFunctional β h (ζf t) - parisiVariationalInf β h < η := by
      calc parisiFunctional β h (ζf t) - parisiVariationalInf β h
          ≤ |parisiFunctional β h (ζf t) - parisiVariationalInf β h| := le_abs_self _
        _ ≤ (p : ℝ) * |t - t₀| + (p : ℝ) * |t - t₀| := by linarith
        _ = (2 * (p : ℝ)) * |t - t₀| := by ring
        _ ≤ (2 * (p : ℝ)) * δ := by gcongr
        _ < (2 * (p : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
        _ = η := by dsimp only [δ]; field_simp
    by_contra hnot
    have hle_min : parisiFunctional β h ζ₁ ≤ parisiFunctional β h (ζf t) := hmin₁ hnot
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hF
    have hU_univ : U = Set.univ := by rw [← compl_compl U]; simp [F, hF]
    simp [hU_univ]

end EnvelopeHelpers

section EnvelopeDerivative

/-- **Envelope theorem for the Parisi variational infimum**: for every admissible `β` with
`0 < pSpinCovSeries β 1`, every `p ≥ 2`, `h : ℝ`, and any Parisi minimizer `ζ₀` of
`parisiFunctional β h`, the map `t ↦ parisiVariationalInf (Function.update β p (Real.sqrt t)) h`
has derivative within `Set.Ici 0` at `(β p) ^ 2` equal to
`(1 / 2 : ℝ) * (1 - ∫ q, q ^ p ∂ζ₀)`. -/
theorem hasDerivWithinAt_parisiVariationalInf_update_sq {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1)
    {p : ℕ} (hp : 2 ≤ p) (h : ℝ) {ζ₀ : ParisiMeasure}
    (hζ₀ : parisiFunctional β h ζ₀ = parisiVariationalInf β h) :
    HasDerivWithinAt
      (fun t : ℝ ↦ parisiVariationalInf (Function.update β p (Real.sqrt t)) h)
      ((1 / 2 : ℝ) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p
        ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))))
      (Set.Ici 0) ((β p) ^ 2) := by
  let t₀ := (β p) ^ 2
  have ht₀ : 0 ≤ t₀ := sq_nonneg (β p)
  let I₀ : ℝ :=
    ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))
  let L_val : ℝ := (1 / 2 : ℝ) * (1 - I₀)
  let c : ℝ := (1 / 2 : ℝ) * (p : ℝ) * (1 - I₀)
  let V : ℝ → ℝ := fun t ↦ parisiVariationalInf (Function.update β p (Real.sqrt t)) h
  let ζf : ℝ → ParisiMeasure := fun t ↦
    if ht : 0 ≤ t then
      Classical.choose
        (exists_parisiMinimizer (isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)) h)
    else ζ₀
  have hζf : ∀ t ≥ 0, parisiFunctional (Function.update β p (Real.sqrt t)) h (ζf t) = V t :=
    fun t ht ↦ by
      dsimp only [ζf, V]; simp only [ht, ↓reduceDIte]
      exact Classical.choose_spec
        (exists_parisiMinimizer (isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)) h)
  have hζf_lim : Tendsto ζf (𝓝[Set.Ici 0] t₀) (𝓝 ζ₀) :=
    tendsto_parisiMinimizer_update hβ hpos hp h hζ₀ ζf hζf
  have hmin₀ : ∀ ζ : ParisiMeasure, parisiFunctional β h ζ₀ ≤ parisiFunctional β h ζ :=
    le_parisiFunctional_of_isMinimizer hβ h hζ₀
  have hdt_lim := tendsto_parisiDyadicDt_of_isMin hβ hpos hp hmin₀ (h := h)
  have h_all_eps : ∀ ε > 0, ∃ δ > 0, ∀ t ≥ 0, |t - t₀| < δ →
      |V t - V t₀ - L_val * (t - t₀)| ≤ ε * |t - t₀| := fun ε hε ↦ by
    obtain ⟨S, hS, δ₁, hδ₁, n₁, hn₁⟩ :=
      parisiDyadicDt_weak_stability hβ hp ζ₀ ht₀ (by positivity : 0 < ε / 4)
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hdt_lim (ε / 4) (by positivity)
    let n₀ := max n₁ n₂
    have hmvt_zeta : ∀ ζ' ∈ S, ∀ t ≥ 0, |t - t₀| < δ₁ →
        |(parisiInit (Function.update β p (Real.sqrt t)) ζ' h -
          parisiInit (Function.update β p (Real.sqrt t₀)) ζ' h) - (t - t₀) * c| ≤
          (ε / 2) * |t - t₀| := fun ζ' hζ' t ht htd ↦ by
      have hbd_n : ∀ n ≥ n₀,
          |(parisiDyadicInit (Function.update β p (Real.sqrt t)) ζ' n h -
            parisiDyadicInit (Function.update β p (Real.sqrt t₀)) ζ' n h) - (t - t₀) * c| ≤
            (ε / 2) * |t - t₀| := fun n hn ↦ by
        let g : ℝ → ℝ := fun s ↦
          parisiDyadicInit (Function.update β p (Real.sqrt s)) ζ' n h - (s - t₀) * c
        let g' : ℝ → ℝ := fun s ↦ parisiDyadicDt β p ζ' s n (2 ^ n) h - c
        let J : Set ℝ := Set.Icc (min t t₀) (max t t₀)
        have hJ_sub : J ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ (le_min ht ht₀).trans hs.1
        have hderiv : ∀ s ∈ J, HasDerivWithinAt g (g' s) J s := fun s hs ↦ by
          have hd1 := (hasDerivWithinAt_parisiDyadicBackward hβ hp ζ' n (2 ^ n) le_rfl
            (hJ_sub hs) h).mono hJ_sub
          have hd2 :=
            (((hasDerivAt_id s).sub (hasDerivAt_const s t₀)).mul_const c).hasDerivWithinAt
              (s := J)
          convert hd1.sub hd2 using 1
          · ext u; simp only [g, parisiDyadicInit_def, Pi.sub_apply, id_eq]
          · dsimp only [g']; ring
        have hnorm_bd : ∀ s ∈ J, ‖g' s‖ ≤ ε / 2 := fun s hs ↦ by
          rw [Real.norm_eq_abs]
          have hst : |s - t₀| ≤ |t - t₀| := by
            rw [abs_le]
            rcases le_total t t₀ with hle | hle
            · have hs1 : t ≤ s := by simpa [min_eq_left hle] using hs.1
              have hs2 : s ≤ t₀ := by simpa [max_eq_right hle] using hs.2
              have hab : |t - t₀| = -(t - t₀) := abs_of_nonpos (sub_nonpos.mpr hle)
              rw [hab]; constructor <;> linarith
            · have hs1 : t₀ ≤ s := by simpa [min_eq_right hle] using hs.1
              have hs2 : s ≤ t := by simpa [max_eq_left hle] using hs.2
              have hab : |t - t₀| = t - t₀ := abs_of_nonneg (sub_nonneg.mpr hle)
              rw [hab]; constructor <;> linarith
          have h1 := hn₁ ζ' hζ' s (hJ_sub hs) (hst.trans_lt htd) n
            (le_trans (le_max_left _ _) hn) h
          have h2 : |parisiDyadicDt β p ζ₀ t₀ n (2 ^ n) h - c| < ε / 4 := by
            simpa [Real.dist_eq, c, I₀] using hn₂ n (le_trans (le_max_right _ _) hn)
          exact (abs_sub_le (parisiDyadicDt β p ζ' s n (2 ^ n) h)
            (parisiDyadicDt β p ζ₀ t₀ n (2 ^ n) h) c).trans (by linarith)
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm_bd
          (convex_Icc _ _) (⟨min_le_right _ _, le_max_right _ _⟩ : t₀ ∈ J)
          (⟨min_le_left _ _, le_max_left _ _⟩ : t ∈ J)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
        have hgeq : g t - g t₀ =
            (parisiDyadicInit (Function.update β p (Real.sqrt t)) ζ' n h -
              parisiDyadicInit (Function.update β p (Real.sqrt t₀)) ζ' n h) -
              (t - t₀) * c := by
          dsimp only [g]; ring
        rwa [hgeq] at hmv
      have hlim_init : Tendsto (fun n : ℕ ↦
          |(parisiDyadicInit (Function.update β p (Real.sqrt t)) ζ' n h -
            parisiDyadicInit (Function.update β p (Real.sqrt t₀)) ζ' n h) - (t - t₀) * c|)
          atTop
          (𝓝 |(parisiInit (Function.update β p (Real.sqrt t)) ζ' h -
            parisiInit (Function.update β p (Real.sqrt t₀)) ζ' h) - (t - t₀) * c|) :=
        (((tendsto_parisiDyadicInitGen
            (isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)) ζ' h).sub
          (tendsto_parisiDyadicInitGen
            (isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₀)) ζ' h)).sub_const
          ((t - t₀) * c)).abs
      exact le_of_tendsto hlim_init (eventually_atTop.mpr ⟨n₀, hbd_n⟩)
    let g_pow : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun q ↦ (q : ℝ) ^ p, continuous_subtype_val.pow p⟩
    have hpow_cont : Continuous (fun ζ : ParisiMeasure ↦
        ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction g_pow
    have hpow_lim : Tendsto (fun t ↦
        ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p ∂(ζf t : Measure (Set.Icc (0 : ℝ) 1)))
        (𝓝[Set.Ici 0] t₀) (𝓝 I₀) :=
      hpow_cont.continuousAt.tendsto.comp hζf_lim
    have hS_ev : ∀ᶠ t in 𝓝[Set.Ici 0] t₀, ζf t ∈ S := hζf_lim.eventually hS
    have hpow_ev : ∀ᶠ t in 𝓝[Set.Ici 0] t₀,
        |∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p
            ∂(ζf t : Measure (Set.Icc (0 : ℝ) 1)) - I₀| <
          ε / ((p : ℝ) + 1) := by
      have hball : Metric.ball I₀ (ε / ((p : ℝ) + 1)) ∈ 𝓝 I₀ :=
        Metric.ball_mem_nhds _ (by positivity)
      filter_upwards [hpow_lim.eventually hball] with t ht
      simpa [Real.dist_eq] using ht
    obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hS_ev.and hpow_ev)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht htd ↦ ?_⟩
    have htd1 : |t - t₀| < δ₁ := htd.trans_le (min_le_left _ _)
    have htd2 : |t - t₀| < δ₂ := htd.trans_le (min_le_right _ _)
    have hmem2 := hδ₂_prop ⟨by simpa [Real.dist_eq] using htd2, ht⟩
    have hzeta0 := hmvt_zeta ζ₀ (mem_of_mem_nhds hS) t ht htd1
    have hzetat := hmvt_zeta (ζf t) hmem2.1 t ht htd1
    have hpow_err : |∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p
        ∂(ζf t : Measure (Set.Icc (0 : ℝ) 1)) - I₀| < ε / ((p : ℝ) + 1) := hmem2.2
    have hle_const (ζ : ParisiMeasure) :
        V t₀ ≤ parisiFunctional (Function.update β p (Real.sqrt t₀)) h ζ := by
      dsimp only [V]
      rw [parisiFunctional_update_sq_eq hβ hp h ζ, parisiVariationalInf_update_sq_eq hβ hp h,
        ← hζ₀]
      exact le_parisiFunctional_of_isMinimizer hβ h hζ₀ ζ
    have hle_t : V t ≤ parisiFunctional (Function.update β p (Real.sqrt t)) h ζ₀ := by
      dsimp only [V]
      have hbdd :
          BddBelow (Set.range (parisiFunctional (Function.update β p (Real.sqrt t)) h)) := by
        rw [← Set.image_univ]
        exact isCompact_univ.bddBelow_image
          (continuous_parisiFunctionalGen
            (isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)) h).continuousOn
      rw [parisiVariationalInf_def]
      exact csInf_le hbdd ⟨ζ₀, rfl⟩
    have hV_t0_eq : V t₀ = parisiFunctional (Function.update β p (Real.sqrt t₀)) h ζ₀ := by
      dsimp only [V]
      rw [parisiFunctional_update_sq_eq hβ hp h ζ₀,
        parisiVariationalInf_update_sq_eq hβ hp h, hζ₀]
    have h_up : V t - V t₀ - L_val * (t - t₀) ≤ ε * |t - t₀| := by
      have hF0 := parisiFunctional_update_sub_eq hβ hp h ζ₀ ht ht₀
      have halg : (parisiFunctional (Function.update β p (Real.sqrt t)) h ζ₀ -
          parisiFunctional (Function.update β p (Real.sqrt t₀)) h ζ₀) - L_val * (t - t₀) =
          (parisiInit (Function.update β p (Real.sqrt t)) ζ₀ h -
            parisiInit (Function.update β p (Real.sqrt t₀)) ζ₀ h) - (t - t₀) * c := by
        rw [hF0]; dsimp only [L_val, c, I₀]; ring
      have hle_bd : V t - V t₀ - L_val * (t - t₀) ≤
          (parisiFunctional (Function.update β p (Real.sqrt t)) h ζ₀ -
            parisiFunctional (Function.update β p (Real.sqrt t₀)) h ζ₀) -
            L_val * (t - t₀) := by
        linarith [hle_t, hV_t0_eq]
      calc V t - V t₀ - L_val * (t - t₀)
          ≤ (parisiInit (Function.update β p (Real.sqrt t)) ζ₀ h -
              parisiInit (Function.update β p (Real.sqrt t₀)) ζ₀ h) - (t - t₀) * c := by
            linarith [hle_bd, halg]
        _ ≤ |(parisiInit (Function.update β p (Real.sqrt t)) ζ₀ h -
              parisiInit (Function.update β p (Real.sqrt t₀)) ζ₀ h) - (t - t₀) * c| :=
            le_abs_self _
        _ ≤ (ε / 2) * |t - t₀| := hzeta0
        _ ≤ ε * |t - t₀| := by gcongr; linarith
    have h_lo : -(V t - V t₀ - L_val * (t - t₀)) ≤ ε * |t - t₀| := by
      have hFt := parisiFunctional_update_sub_eq hβ hp h (ζf t) ht ht₀
      let I_t : ℝ :=
        ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p ∂(ζf t : Measure (Set.Icc (0 : ℝ) 1))
      have halg : L_val * (t - t₀) -
          (parisiFunctional (Function.update β p (Real.sqrt t)) h (ζf t) -
            parisiFunctional (Function.update β p (Real.sqrt t₀)) h (ζf t)) =
          -((parisiInit (Function.update β p (Real.sqrt t)) (ζf t) h -
              parisiInit (Function.update β p (Real.sqrt t₀)) (ζf t) h) - (t - t₀) * c) +
            (1 / 2 : ℝ) * ((p : ℝ) - 1) * (t - t₀) * (I₀ - I_t) := by
        rw [hFt]; dsimp only [L_val, c, I₀, I_t]; ring
      have hle_bd : -(V t - V t₀ - L_val * (t - t₀)) ≤
          L_val * (t - t₀) -
            (parisiFunctional (Function.update β p (Real.sqrt t)) h (ζf t) -
              parisiFunctional (Function.update β p (Real.sqrt t₀)) h (ζf t)) := by
        linarith [hζf t ht, hle_const (ζf t)]
      have hp1 : 0 ≤ (p : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        linarith
      have h_pow_term : |(1 / 2 : ℝ) * ((p : ℝ) - 1) * (t - t₀) * (I₀ - I_t)| ≤
          (ε / 2) * |t - t₀| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg hp1, abs_sub_comm I₀ I_t]
        have hlt_p : (p : ℝ) - 1 < (p : ℝ) + 1 := by linarith
        calc (1 / 2 : ℝ) * ((p : ℝ) - 1) * |t - t₀| * |I_t - I₀|
            ≤ (1 / 2 : ℝ) * ((p : ℝ) + 1) * |t - t₀| * (ε / ((p : ℝ) + 1)) := by
              gcongr
          _ = (ε / 2) * |t - t₀| := by
              have hne : (p : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hne]
      calc -(V t - V t₀ - L_val * (t - t₀))
          ≤ -((parisiInit (Function.update β p (Real.sqrt t)) (ζf t) h -
              parisiInit (Function.update β p (Real.sqrt t₀)) (ζf t) h) - (t - t₀) * c) +
              (1 / 2 : ℝ) * ((p : ℝ) - 1) * (t - t₀) * (I₀ - I_t) := by
            linarith [hle_bd, halg]
        _ ≤ |(parisiInit (Function.update β p (Real.sqrt t)) (ζf t) h -
              parisiInit (Function.update β p (Real.sqrt t₀)) (ζf t) h) - (t - t₀) * c| +
              |(1 / 2 : ℝ) * ((p : ℝ) - 1) * (t - t₀) * (I₀ - I_t)| :=
            add_le_add (neg_le_abs _) (le_abs_self _)
        _ ≤ (ε / 2) * |t - t₀| + (ε / 2) * |t - t₀| := add_le_add hzetat h_pow_term
        _ = ε * |t - t₀| := by ring
    exact abs_le.mpr ⟨by linarith, h_up⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbd⟩ := h_all_eps (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
  have hmem0 : t ∈ Set.Ici (0 : ℝ) := ht.1
  have hne : t ≠ t₀ := ht.2
  have hdist : |t - t₀| < δ := by simpa [Real.dist_eq] using htd
  have hpos_d : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [Real.dist_eq, slope_def_field]
  have hfac : (V t - V t₀) / (t - t₀) - L_val =
      (V t - V t₀ - L_val * (t - t₀)) / (t - t₀) := by
    field_simp [sub_ne_zero.mpr hne]
  rw [hfac, abs_div]
  calc |V t - V t₀ - L_val * (t - t₀)| / |t - t₀|
      ≤ ((ε / 2) * |t - t₀|) / |t - t₀| :=
        div_le_div_of_nonneg_right (hbd t hmem0 hdist) hpos_d.le
    _ = ε / 2 := mul_div_cancel_right₀ _ hpos_d.ne'
    _ < ε := half_lt_self hε

end EnvelopeDerivative

end ProbabilityTheory
