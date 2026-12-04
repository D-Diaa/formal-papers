module

public import PaperLib.Probability.RandomWalk.LaplaceTransform
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.Asymptotics.SlowDivergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Discrete

/-!
# Stone's Spectral Radius Theorem and Centredness Criterion on Free Abelian Groups

This module proves Stone's theorem identifying the spectral radius $\lambda(\mathbb{Z}^k, \omega)$
with the minimum of the Laplace transform $\varphi_\omega(\xi)$ on
$\mathrm{Multiplicative}(\mathrm{Fin}\ k \to \mathbb{Z})$, establishes the centredness
characterization under finite exponential moments, and supplies concrete `[Nontrivial]` witnesses:

1. **Stone's spectral radius theorem**:
   `PMF.spectralRadius_le_toReal_laplaceTransform` and
   `PMF.spectralRadius_eq_toReal_laplaceTransform_laplaceMinimizer` proving
   $\lambda(\mathbb{Z}^k, \omega) = \varphi_\omega(\xi)$ under standard Lean axioms via a modified
   Poincaré-series Fatou argument combined with an invariant mean from
   `TauCeti.Amenable.of_commGroup`, along with $\lambda(\mathbb{Z}^k, \omega) = 1 \iff \xi = 0$.
2. **Centredness characterization**:
   `PMF.laplaceMinimizer_eq_zero_of_centered`,
   `PMF.hasDerivAt_toReal_laplaceTransform_single_zero`, and
   `PMF.spectralRadius_eq_one_iff_centered_of_expMoment`.
3. **Non-degenerate `[Nontrivial]` witnesses on `Multiplicative (Fin 1 → ℤ)`**:
   symmetric nearest-neighbor walk (`laplaceMinimizer = 0`, `spectralRadius = 1`) and biased
   $(3/4, 1/4)$ nearest-neighbor walk (`laplaceMinimizer ≠ 0`, `spectralRadius = √3 / 2 < 1`).

## Main declarations

- `PMF.spectralRadius_le_toReal_laplaceTransform`,
  `PMF.spectralRadius_eq_toReal_laplaceTransform_laplaceMinimizer`,
  `PMF.spectralRadius_eq_one_iff_laplaceTransform_eq_one`,
  `PMF.spectralRadius_eq_one_iff_laplaceMinimizer_eq_zero`,
  `PMF.spectralRadius_expTilt_laplaceMinimizer`.
- `PMF.laplaceMinimizer_eq_zero_of_centered`,
  `PMF.hasDerivAt_toReal_laplaceTransform_single_zero`,
  `PMF.spectralRadius_eq_one_iff_centered_of_expMoment`.
- `PMF.finOneSymmetricWalk`, `PMF.isNonDegenerate_finOneSymmetricWalk`,
  `PMF.laplaceMinimizer_finOneSymmetricWalk`, `PMF.spectralRadius_finOneSymmetricWalk`,
  `PMF.finOneBiasedWalk`, `PMF.isNonDegenerate_finOneBiasedWalk`,
  `PMF.laplaceMinimizer_finOneBiasedWalk`, `PMF.spectralRadius_finOneBiasedWalk`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BoundedContinuousFunction ENNReal Finset Pointwise

namespace PMF

section StoneSpectralRadius

variable {k : ℕ}

private lemma tendsto_finset_sum_nhds {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun y ↦ ∑ i ∈ s, f i y) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Upper bound: for any parameter `v` with finite Laplace transform,
`ω.spectralRadius ≤ (laplaceTransform ω v).toReal`. -/
theorem spectralRadius_le_toReal_laplaceTransform (ω : PMF (Multiplicative (Fin k → ℤ)))
    {v : Fin k → ℝ} (hv : laplaceTransform ω v ≠ ⊤) :
    ω.spectralRadius ≤ (laplaceTransform ω v).toReal := by
  have hsum : Summable (fun m : Multiplicative (Fin k → ℤ) ↦ (ω m).toReal * expChar v m) :=
    (laplaceTransform_lt_top_iff_summable ω v).mp hv.lt_top
  have htilt := ω.spectralRadius_expTilt (expChar_pos v) hsum
  have hle1 : (ω.expTilt (expChar v) (expChar_pos v) hsum).spectralRadius ≤ 1 :=
    spectralRadius_le_one _
  have hZpos : 0 < expTiltNorm ω (expChar v) := expTiltNorm_pos ω (expChar_pos v) hsum
  rw [htilt, div_le_one hZpos] at hle1
  rwa [expTiltNorm_expChar_eq_toReal_laplaceTransform ω hv] at hle1

private lemma exists_modified_poincare_factor {k : ℕ}
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate) :
    ∃ c : ℕ → ℝ,
      (∀ n, 0 < c n) ∧
      (∀ r : ℕ, Tendsto (fun n : ℕ ↦ c n / c (n + r)) atTop (𝓝 1)) ∧
      (∀ r : ℕ, Tendsto (fun n : ℕ ↦ c (n - r) / c n) atTop (𝓝 1)) ∧
      (∀ t : ℝ, ω.spectralRadius < t →
        Summable (fun n : ℕ ↦ (ω.mulConvPow n 1).toReal / c n * t⁻¹ ^ n)) ∧
      Tendsto (fun t : ℝ ↦ ∑' n : ℕ, (ω.mulConvPow n 1).toReal / c n * t⁻¹ ^ n)
        (𝓝[>] ω.spectralRadius) atTop := by
  have hρ0 : 0 < ω.spectralRadius := ω.spectralRadius_pos_of_isNonDegenerate hω
  have ha : ∀ n : ℕ, 0 ≤ (ω.mulConvPow n 1).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hbd : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((ω.mulConvPow n 1).toReal) ^ ((n : ℝ)⁻¹)) :=
    ω.isBoundedUnder_returnProb_rpow_inv
  obtain ⟨c, hc_pos, _, hc_add, hc_sub, hc_conv, _, hc_tend⟩ :=
    Asymptotics.exists_slowly_diverging_antitone_seq ha hρ0 hbd (by rfl)
  exact ⟨c, hc_pos, hc_add, hc_sub, hc_conv, hc_tend⟩

private lemma summable_poincare_at_gt {k : ℕ}
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate)
    {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hc_add : ∀ r : ℕ, Tendsto (fun n : ℕ ↦ c n / c (n + r)) atTop (𝓝 1))
    (hc_conv : ∀ t : ℝ, ω.spectralRadius < t →
      Summable (fun n : ℕ ↦ (ω.mulConvPow n 1).toReal / c n * t⁻¹ ^ n))
    (g : Multiplicative (Fin k → ℤ)) {t : ℝ} (ht : ω.spectralRadius < t) :
    Summable (fun n : ℕ ↦ (ω.mulConvPow n g).toReal / c n * t⁻¹ ^ n) := by
  have ht0 : 0 < t := (ω.spectralRadius_pos_of_isNonDegenerate hω).trans ht
  obtain ⟨r, _, hr_pos⟩ := hω.exists_pos_toReal_mulConvPow g⁻¹
  have hconv_r := hc_add r
  have hbdd : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, c (n + r) / c n ≤ M := by
    have hinv : Tendsto (fun n : ℕ ↦ c (n + r) / c n) atTop (𝓝 1) := by
      simpa using (hconv_r.inv₀ one_ne_zero).congr fun n ↦ by rw [inv_div]
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (hinv.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    let S := Finset.range (N + 1)
    let M : ℝ := max 2 (S.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun n ↦ c (n + r) / c n)
    refine ⟨M, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).le.trans (le_max_left _ _)
    · have hmem : n ∈ S := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun m ↦ c (m + r) / c m) hmem).trans (le_max_right _ _)
  rcases hbdd with ⟨M, _, hM⟩
  have hconst : Summable (fun n : ℕ ↦
      (M * t ^ r / (ω.mulConvPow r g⁻¹).toReal) *
        ((ω.mulConvPow (n + r) 1).toReal / c (n + r) * t⁻¹ ^ (n + r))) :=
    ((summable_nat_add_iff r).mpr (hc_conv t ht)).mul_left _
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (div_nonneg ENNReal.toReal_nonneg (hc_pos n).le) (by positivity))
    (fun n ↦ ?_) hconst
  have hsuper := ω.toReal_mul_le_mulConvPow_add n r g g⁻¹
  rw [mul_inv_cancel] at hsuper
  have hdiv : (ω.mulConvPow n g).toReal ≤
      (ω.mulConvPow (n + r) 1).toReal / (ω.mulConvPow r g⁻¹).toReal :=
    (le_div_iff₀ hr_pos).mpr hsuper
  have hpow : t⁻¹ ^ n = t ^ r * t⁻¹ ^ (n + r) := by
    rw [pow_add, mul_comm (t⁻¹ ^ n), ← mul_assoc, inv_pow t r,
      mul_inv_cancel₀ (pow_ne_zero r ht0.ne'), one_mul]
  calc (ω.mulConvPow n g).toReal / c n * t⁻¹ ^ n
      ≤ ((ω.mulConvPow (n + r) 1).toReal / (ω.mulConvPow r g⁻¹).toReal) / c n *
          (t ^ r * t⁻¹ ^ (n + r)) := by
        rw [← hpow]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiv (hc_pos n).le)
          (by positivity)
    _ = (c (n + r) / c n) * (t ^ r / (ω.mulConvPow r g⁻¹).toReal) *
          ((ω.mulConvPow (n + r) 1).toReal / c (n + r) * t⁻¹ ^ (n + r)) := by
        have hcn : c n ≠ 0 := (hc_pos n).ne'
        have hcr : c (n + r) ≠ 0 := (hc_pos (n + r)).ne'
        have hr0 : (ω.mulConvPow r g⁻¹).toReal ≠ 0 := hr_pos.ne'
        field_simp
    _ ≤ (M * t ^ r / (ω.mulConvPow r g⁻¹).toReal) *
          ((ω.mulConvPow (n + r) 1).toReal / c (n + r) * t⁻¹ ^ (n + r)) := by
        have hcr_pos : 0 ≤ (ω.mulConvPow (n + r) 1).toReal / c (n + r) * t⁻¹ ^ (n + r) :=
          mul_nonneg (div_nonneg ENNReal.toReal_nonneg (hc_pos _).le) (by positivity)
        have htr_pos : 0 ≤ t ^ r / (ω.mulConvPow r g⁻¹).toReal :=
          div_nonneg (pow_nonneg ht0.le r) hr_pos.le
        have h1 : (c (n + r) / c n) * (t ^ r / (ω.mulConvPow r g⁻¹).toReal) ≤
            M * (t ^ r / (ω.mulConvPow r g⁻¹).toReal) :=
          mul_le_mul_of_nonneg_right (hM n) htr_pos
        have h2 : M * (t ^ r / (ω.mulConvPow r g⁻¹).toReal) =
            M * t ^ r / (ω.mulConvPow r g⁻¹).toReal := by ring
        rw [h2] at h1
        exact mul_le_mul_of_nonneg_right h1 hcr_pos

private lemma poincare_ratio_bounds {k : ℕ}
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate)
    {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hc_add : ∀ r : ℕ, Tendsto (fun n : ℕ ↦ c n / c (n + r)) atTop (𝓝 1))
    (hc_conv : ∀ t : ℝ, ω.spectralRadius < t →
      Summable (fun n : ℕ ↦ (ω.mulConvPow n 1).toReal / c n * t⁻¹ ^ n))
    (g : Multiplicative (Fin k → ℤ)) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ᶠ t in 𝓝[>] ω.spectralRadius,
        m ≤ (∑' n : ℕ, (ω.mulConvPow n g).toReal / c n * t⁻¹ ^ n) /
            (∑' n : ℕ, (ω.mulConvPow n 1).toReal / c n * t⁻¹ ^ n) ∧
        (∑' n : ℕ, (ω.mulConvPow n g).toReal / c n * t⁻¹ ^ n) /
            (∑' n : ℕ, (ω.mulConvPow n 1).toReal / c n * t⁻¹ ^ n) ≤ M := by
  have hρ0 : 0 < ω.spectralRadius := ω.spectralRadius_pos_of_isNonDegenerate hω
  let ζ : Multiplicative (Fin k → ℤ) → ℝ → ℝ :=
    fun x t ↦ ∑' n : ℕ, (ω.mulConvPow n x).toReal / c n * t⁻¹ ^ n
  have hζ_one_pos (t : ℝ) (ht : ω.spectralRadius < t) : 0 < ζ 1 t := by
    have h0 : 0 < (ω.mulConvPow 0 1).toReal / c 0 * t⁻¹ ^ 0 := by
      have hc0 : 0 < c 0 := hc_pos 0
      simp [hc0]
    exact lt_of_lt_of_le h0 ((hc_conv t ht).le_tsum 0 fun n _ ↦
      mul_nonneg (div_nonneg ENNReal.toReal_nonneg (hc_pos n).le)
        (pow_nonneg (inv_nonneg.mpr (hρ0.trans ht).le) n))
  have hlower (a b : Multiplicative (Fin k → ℤ)) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] ω.spectralRadius, δ * ζ b t ≤ ζ a t := by
    obtain ⟨r, _, hr_pos⟩ := hω.exists_pos_toReal_mulConvPow (a * b⁻¹)
    have hinf : ∃ η > 0, ∀ n : ℕ, η ≤ c n / c (n + r) := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hc_add r).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      let S := Finset.range (N + 1)
      let η : ℝ := min (1 / 2) (S.inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        fun n ↦ c n / c (n + r))
      have hη_pos : 0 < η := by
        rw [lt_min_iff]
        refine ⟨by norm_num, (Finset.lt_inf'_iff _).mpr fun n _ ↦ div_pos (hc_pos n) (hc_pos _)⟩
      refine ⟨η, hη_pos, fun n ↦ ?_⟩
      by_cases hn : N ≤ n
      · exact (min_le_left _ _).trans (hN n hn).le
      · have hmem : n ∈ S := Finset.mem_range.mpr (by omega)
        exact (min_le_right _ _).trans (Finset.inf'_le (fun m ↦ c m / c (m + r)) hmem)
    obtain ⟨η, hη_pos, hη⟩ := hinf
    let δ0 : ℝ := ((ω.mulConvPow r (a * b⁻¹)).toReal * η / ((ω.spectralRadius + 1) ^ r))
    have hδ0_pos : 0 < δ0 := by positivity
    let δ : ℝ := δ0 / 2
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, ?_⟩
    have hlt1 : ∀ᶠ t in 𝓝[>] ω.spectralRadius, t < ω.spectralRadius + 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds (lt_add_one _))
    filter_upwards [self_mem_nhdsWithin, hlt1] with t htρ ht1
    have ht0 : 0 < t := hρ0.trans htρ
    have hterm (n : ℕ) :
        δ0 * ((ω.mulConvPow n b).toReal / c n * t⁻¹ ^ n) ≤
          (ω.mulConvPow (n + r) a).toReal / c (n + r) * t⁻¹ ^ (n + r) := by
      have hsuper := ω.toReal_mul_le_mulConvPow_add_target n r a b
      have hcn_pos : 0 < c n := hc_pos n
      have hcr_pos : 0 < c (n + r) := hc_pos (n + r)
      have htr : t ^ r ≤ (ω.spectralRadius + 1) ^ r := pow_le_pow_left₀ ht0.le ht1.le r
      have hpow : t⁻¹ ^ n = t ^ r * t⁻¹ ^ (n + r) := by
        rw [pow_add, mul_comm (t⁻¹ ^ n), ← mul_assoc, inv_pow t r,
          mul_inv_cancel₀ (pow_ne_zero r ht0.ne'), one_mul]
      calc δ0 * ((ω.mulConvPow n b).toReal / c n * t⁻¹ ^ n)
          = (δ0 * t ^ r) * ((ω.mulConvPow n b).toReal / c n) * t⁻¹ ^ (n + r) := by
            rw [hpow]; ring
        _ ≤ ((ω.mulConvPow r (a * b⁻¹)).toReal * η) *
              ((ω.mulConvPow n b).toReal / c n) * t⁻¹ ^ (n + r) := by
            have hle_coef : δ0 * t ^ r ≤ (ω.mulConvPow r (a * b⁻¹)).toReal * η := by
              dsimp [δ0]
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              exact mul_le_mul_of_nonneg_left htr (mul_nonneg ENNReal.toReal_nonneg hη_pos.le)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle_coef (div_nonneg ENNReal.toReal_nonneg hcn_pos.le))
              (by positivity)
        _ = ((ω.mulConvPow r (a * b⁻¹)).toReal * (ω.mulConvPow n b).toReal) *
              (η / c n) * t⁻¹ ^ (n + r) := by ring
        _ ≤ (ω.mulConvPow (n + r) a).toReal * (1 / c (n + r)) * t⁻¹ ^ (n + r) := by
            have hηc : η / c n ≤ 1 / c (n + r) := by
              rw [div_le_div_iff₀ hcn_pos hcr_pos, one_mul]
              exact (le_div_iff₀ hcr_pos).mp (hη n)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hsuper hηc (div_nonneg hη_pos.le hcn_pos.le) ENNReal.toReal_nonneg)
              (by positivity)
        _ = (ω.mulConvPow (n + r) a).toReal / c (n + r) * t⁻¹ ^ (n + r) := by ring
    have hsum_b := summable_poincare_at_gt hω hc_pos hc_add hc_conv b htρ
    have hsum_a := summable_poincare_at_gt hω hc_pos hc_add hc_conv a htρ
    have hsum_shift :
        Summable (fun n ↦ (ω.mulConvPow (n + r) a).toReal / c (n + r) * t⁻¹ ^ (n + r)) :=
      (summable_nat_add_iff r).mpr hsum_a
    have hle_tail :
        δ0 * ζ b t ≤ ∑' n, (ω.mulConvPow (n + r) a).toReal / c (n + r) * t⁻¹ ^ (n + r) := by
      rw [← tsum_mul_left]
      exact (hsum_b.mul_left δ0).tsum_le_tsum hterm hsum_shift
    have htail_le :
        ∑' n, (ω.mulConvPow (n + r) a).toReal / c (n + r) * t⁻¹ ^ (n + r) ≤ ζ a t := by
      have hsplit := hsum_a.sum_add_tsum_nat_add r
      have hnonneg : 0 ≤ ∑ n ∈ Finset.range r, (ω.mulConvPow n a).toReal / c n * t⁻¹ ^ n :=
        Finset.sum_nonneg fun n _ ↦
          mul_nonneg (div_nonneg ENNReal.toReal_nonneg (hc_pos n).le) (by positivity)
      linarith
    have hδ_le : δ * ζ b t ≤ δ0 * ζ b t := by
      have hnn : 0 ≤ ζ b t := tsum_nonneg fun n ↦
        mul_nonneg (div_nonneg ENNReal.toReal_nonneg (hc_pos n).le) (by positivity)
      exact mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) hnn
    exact hδ_le.trans (hle_tail.trans htail_le)
  obtain ⟨m, hm_pos, hm_ev⟩ := hlower g 1
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := hlower 1 g
  refine ⟨min m δ⁻¹, max (min m δ⁻¹) δ⁻¹, lt_min hm_pos (inv_pos.mpr hδ_pos),
    le_max_left _ _, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hm_ev, hδ_ev] with t htρ hmt hdt
  have h1pos : 0 < ζ 1 t := hζ_one_pos t htρ
  constructor
  · exact (min_le_left _ _).trans ((le_div_iff₀ h1pos).mpr hmt)
  · exact ((div_le_iff₀ h1pos).mpr ((le_inv_mul_iff₀ hδ_pos).mpr hdt)).trans (le_max_right _ _)

private lemma exists_poincare_limit_function {k : ℕ}
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate) :
    ∃ H : Multiplicative (Fin k → ℤ) → ℝ,
      (∀ g, 0 < H g) ∧
      (∀ g, Summable (fun s : Multiplicative (Fin k → ℤ) ↦ (ω s).toReal * H (s⁻¹ * g))) ∧
      (∀ g, ∑' s : Multiplicative (Fin k → ℤ), (ω s).toReal * H (s⁻¹ * g) ≤
        ω.spectralRadius * H g) ∧
      (∀ γ : Multiplicative (Fin k → ℤ),
        ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ g : Multiplicative (Fin k → ℤ),
          m ≤ H (γ * g) / H g ∧ H (γ * g) / H g ≤ M) := by
  classical
  obtain ⟨c, hc_pos, hc_add, hc_sub, hc_conv, hc_tend⟩ := exists_modified_poincare_factor hω
  have hρ0 : 0 < ω.spectralRadius := ω.spectralRadius_pos_of_isNonDegenerate hω
  let ζ : Multiplicative (Fin k → ℤ) → ℝ → ℝ :=
    fun x t ↦ ∑' n : ℕ, (ω.mulConvPow n x).toReal / c n * t⁻¹ ^ n
  let Q : Multiplicative (Fin k → ℤ) → ℝ → ℝ := fun x t ↦ ζ x t / ζ 1 t
  have hbounds (g : Multiplicative (Fin k → ℤ)) :=
    poincare_ratio_bounds hω hc_pos hc_add hc_conv g
  choose m_low M_high hm_pos hm_le h_ev using hbounds
  let tseq : ℕ → ℝ := fun n ↦ ω.spectralRadius + 1 / ((n : ℝ) + 1)
  have htseq_gt (n : ℕ) : ω.spectralRadius < tseq n := by
    dsimp [tseq]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have htseq_lim : Tendsto tseq atTop (𝓝[>] ω.spectralRadius) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall htseq_gt)
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp
    simpa [tseq] using tendsto_const_nhds.add h0
  have h_ev' (g : Multiplicative (Fin k → ℤ)) :
      ∀ᶠ n : ℕ in atTop, Q g (tseq n) ∈ Set.Icc (m_low g) (M_high g) :=
    htseq_lim.eventually (h_ev g)
  have h_cnt : Countable (Multiplicative (Fin k → ℤ)) := by
    have : Countable (Fin k → ℤ) := inferInstance
    exact Countable.of_equiv (Fin k → ℤ) Multiplicative.ofAdd
  let K : Type := Π g : Multiplicative (Fin k → ℤ), Set.Icc (m_low g) (M_high g)
  have : CompactSpace K := Pi.compactSpace
  have : FirstCountableTopology K := inferInstance
  let clamp : (Multiplicative (Fin k → ℤ)) → ℝ → ℝ :=
    fun g x ↦ max (m_low g) (min (M_high g) x)
  let seqK : ℕ → K := fun n g ↦
    ⟨clamp g (Q g (tseq n)),
      ⟨le_max_left _ _, max_le (hm_le g) (min_le_left _ _)⟩⟩
  obtain ⟨L, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq seqK
  let H : Multiplicative (Fin k → ℤ) → ℝ := fun g ↦ (L g).1
  have hH_pos (g : Multiplicative (Fin k → ℤ)) : 0 < H g :=
    lt_of_lt_of_le (hm_pos g) (L g).2.1
  have hH_lim (g : Multiplicative (Fin k → ℤ)) :
      Tendsto (fun n ↦ Q g (tseq (φ n))) atTop (𝓝 (H g)) := by
    have hcoord : Tendsto (fun n ↦ (seqK (φ n) g).1) atTop (𝓝 (H g)) :=
      continuous_subtype_val.tendsto _ |>.comp ((continuous_apply g).tendsto L |>.comp hφ_lim)
    refine hcoord.congr' ?_
    have hev_g : ∀ᶠ n in atTop, Q g (tseq (φ n)) ∈ Set.Icc (m_low g) (M_high g) :=
      hφ_mono.tendsto_atTop.eventually (h_ev' g)
    filter_upwards [hev_g] with n hn
    dsimp [seqK, clamp]
    rw [min_eq_right hn.2, max_eq_right hn.1]
  have hζ_one_tend : Tendsto (fun n ↦ ζ 1 (tseq (φ n))) atTop atTop :=
    hc_tend.comp (htseq_lim.comp hφ_mono.tendsto_atTop)
  have h_fatou (g : Multiplicative (Fin k → ℤ)) :
      ∀ F : Finset (Multiplicative (Fin k → ℤ)),
        ∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g) ≤ ω.spectralRadius * H g := by
    intro F
    have hF_lim :
        Tendsto (fun n ↦ ∑ s ∈ F, (ω s).toReal * Q (s⁻¹ * g) (tseq (φ n))) atTop
          (𝓝 (∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g))) :=
      tendsto_finset_sum_nhds F fun s _ ↦ tendsto_const_nhds.mul (hH_lim (s⁻¹ * g))
    have h_upper (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
        (1 - ε) * (∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g)) ≤ ω.spectralRadius * H g := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hc_sub 1).eventually (lt_mem_nhds (by linarith : 1 - ε < 1)))
      have hN' : ∀ n : ℕ, N ≤ n → 1 - ε ≤ c n / c (n + 1) := by
        intro n hn
        have h1 := (hN (n + 1) (by omega)).le
        simpa [Nat.add_sub_cancel] using h1
      let C_tail (s : Multiplicative (Fin k → ℤ)) : ℝ :=
        ∑ m ∈ Finset.range N, (ω.mulConvPow m (s⁻¹ * g)).toReal / c m * ω.spectralRadius⁻¹ ^ m
      have h_ineq (t : ℝ) (ht : ω.spectralRadius < t) :
          (1 - ε) * (∑ s ∈ F, (ω s).toReal * ζ (s⁻¹ * g) t) -
            (1 - ε) * (∑ s ∈ F, (ω s).toReal * C_tail s) ≤ t * ζ g t := by
        have ht0 : 0 < t := hρ0.trans ht
        have hterm (m : ℕ) :
            (1 - ε) * (∑ s ∈ F, (ω s).toReal *
                ((ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N))) ≤
              t * ((ω.mulConvPow (m + N + 1) g).toReal / c (m + N + 1) * t⁻¹ ^ (m + N + 1)) := by
          have hpow : t * t⁻¹ ^ (m + N + 1) = t⁻¹ ^ (m + N) := by
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
          have hconv_step :
              ∑ s ∈ F, (ω s).toReal * (ω.mulConvPow (m + N) (s⁻¹ * g)).toReal ≤
                (ω.mulConvPow (m + N + 1) g).toReal := by
            rw [toReal_mulConvPow_succ_left]
            exact (ω.summable_toReal_mulConv (ω.mulConvPow (m + N)) g).sum_le_tsum F
              fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          have hc_le : (1 - ε) / c (m + N) ≤ 1 / c (m + N + 1) := by
            rw [div_le_div_iff₀ (hc_pos (m + N)) (hc_pos (m + N + 1)), one_mul]
            exact (le_div_iff₀ (hc_pos (m + N + 1))).mp (hN' (m + N) (Nat.le_add_left N m))
          have hfactor :
              (1 - ε) * (∑ s ∈ F, (ω s).toReal *
                  ((ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N))) =
                ((1 - ε) / c (m + N)) *
                  (∑ s ∈ F, (ω s).toReal * (ω.mulConvPow (m + N) (s⁻¹ * g)).toReal) *
                    t⁻¹ ^ (m + N) := by
            have hsw : ∀ s ∈ F, (ω s).toReal *
                  ((ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N)) =
                ((ω s).toReal * (ω.mulConvPow (m + N) (s⁻¹ * g)).toReal) *
                  (t⁻¹ ^ (m + N) / c (m + N)) := fun s _ ↦ by ring
            rw [Finset.sum_congr rfl hsw, ← Finset.sum_mul]
            ring
          calc (1 - ε) * (∑ s ∈ F, (ω s).toReal *
                  ((ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N)))
              = ((1 - ε) / c (m + N)) *
                  (∑ s ∈ F, (ω s).toReal * (ω.mulConvPow (m + N) (s⁻¹ * g)).toReal) *
                    t⁻¹ ^ (m + N) := hfactor
            _ ≤ (1 / c (m + N + 1)) * (ω.mulConvPow (m + N + 1) g).toReal * t⁻¹ ^ (m + N) := by
                have hnonneg2 :
                    0 ≤ ∑ s ∈ F, (ω s).toReal * (ω.mulConvPow (m + N) (s⁻¹ * g)).toReal :=
                  Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hc_le hconv_step hnonneg2
                    (one_div_nonneg.mpr (hc_pos (m + N + 1)).le))
                  (pow_nonneg (inv_nonneg.mpr ht0.le) _)
            _ = t * ((ω.mulConvPow (m + N + 1) g).toReal / c (m + N + 1) * t⁻¹ ^ (m + N + 1)) := by
                rw [← hpow]; ring
        have hsum_s (s : Multiplicative (Fin k → ℤ)) :
            Summable (fun m : ℕ ↦
              (ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N)) :=
          (summable_nat_add_iff N).mpr
            (summable_poincare_at_gt hω hc_pos hc_add hc_conv (s⁻¹ * g) ht)
        have hsum_lhs : Summable (fun m : ℕ ↦
            (1 - ε) * (∑ s ∈ F, (ω s).toReal *
              ((ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N)))) :=
          (summable_sum fun s _ ↦ (hsum_s s).mul_left _).mul_left _
        have hsum_rhs : Summable (fun m : ℕ ↦
            t * ((ω.mulConvPow (m + N + 1) g).toReal / c (m + N + 1) * t⁻¹ ^ (m + N + 1))) :=
          ((summable_nat_add_iff (N + 1)).mpr
            (summable_poincare_at_gt hω hc_pos hc_add hc_conv g ht)).mul_left _
        have htsum_le := hsum_lhs.tsum_le_tsum hterm hsum_rhs
        have hlhs_eq :
            ∑' m : ℕ, (1 - ε) * (∑ s ∈ F, (ω s).toReal *
              ((ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N))) =
              (1 - ε) * (∑ s ∈ F, (ω s).toReal *
                ∑' m : ℕ, (ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N)) := by
          rw [tsum_mul_left, Summable.tsum_finsetSum fun s _ ↦ (hsum_s s).mul_left _]
          congr 1
          exact Finset.sum_congr rfl fun s _ ↦ tsum_mul_left
        have hrhs_le :
            ∑' m : ℕ,
                t * ((ω.mulConvPow (m + N + 1) g).toReal / c (m + N + 1) * t⁻¹ ^ (m + N + 1)) ≤
              t * ζ g t := by
          rw [tsum_mul_left]
          refine mul_le_mul_of_nonneg_left ?_ ht0.le
          have hsplit :=
            (summable_poincare_at_gt hω hc_pos hc_add hc_conv g ht).sum_add_tsum_nat_add (N + 1)
          have hnn : 0 ≤ ∑ m ∈ Finset.range (N + 1), (ω.mulConvPow m g).toReal / c m * t⁻¹ ^ m :=
            Finset.sum_nonneg fun m _ ↦
              mul_nonneg (div_nonneg ENNReal.toReal_nonneg (hc_pos m).le) (by positivity)
          have htail_eq :
              ∑' m : ℕ,
                  (ω.mulConvPow (m + N + 1) g).toReal / c (m + N + 1) * t⁻¹ ^ (m + N + 1) =
                ∑' i : ℕ,
                  (ω.mulConvPow (i + (N + 1)) g).toReal / c (i + (N + 1)) * t⁻¹ ^ (i + (N + 1)) :=
            tsum_congr fun m ↦ by rw [Nat.add_assoc]
          change _ ≤ ∑' i : ℕ, (ω.mulConvPow i g).toReal / c i * t⁻¹ ^ i
          rw [htail_eq, ← hsplit]
          exact le_add_of_nonneg_left hnn
        have htail_diff (s : Multiplicative (Fin k → ℤ)) :
            ζ (s⁻¹ * g) t - C_tail s ≤
              ∑' m : ℕ, (ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N) := by
          have hsplit :=
            (summable_poincare_at_gt hω hc_pos hc_add hc_conv (s⁻¹ * g) ht).sum_add_tsum_nat_add N
          have hfin_le :
              ∑ m ∈ Finset.range N,
                  (ω.mulConvPow m (s⁻¹ * g)).toReal / c m * t⁻¹ ^ m ≤ C_tail s := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have htinv : t⁻¹ ^ m ≤ ω.spectralRadius⁻¹ ^ m :=
              pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ ht0 hρ0).mpr ht.le) m
            exact mul_le_mul_of_nonneg_left htinv (div_nonneg ENNReal.toReal_nonneg (hc_pos m).le)
          rw [sub_le_iff_le_add',
            show ζ (s⁻¹ * g) t = ∑' n : ℕ, (ω.mulConvPow n (s⁻¹ * g)).toReal / c n * t⁻¹ ^ n
              from rfl,
            ← hsplit]
          exact add_le_add_left hfin_le _
        have hfin_ineq :
            (1 - ε) * (∑ s ∈ F, (ω s).toReal * ζ (s⁻¹ * g) t) -
              (1 - ε) * (∑ s ∈ F, (ω s).toReal * C_tail s) ≤
              (1 - ε) * (∑ s ∈ F, (ω s).toReal *
                ∑' m : ℕ, (ω.mulConvPow (m + N) (s⁻¹ * g)).toReal / c (m + N) * t⁻¹ ^ (m + N)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by linarith)
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (htail_diff s) ENNReal.toReal_nonneg
        exact hfin_ineq.trans ((hlhs_eq ▸ htsum_le).trans hrhs_le)
      have h_ev_ineq : ∀ᶠ n in atTop,
          (1 - ε) * (∑ s ∈ F, (ω s).toReal * Q (s⁻¹ * g) (tseq (φ n))) -
            ((1 - ε) * (∑ s ∈ F, (ω s).toReal * C_tail s)) / ζ 1 (tseq (φ n)) ≤
              tseq (φ n) * Q g (tseq (φ n)) := by
        filter_upwards with n
        have ht := htseq_gt (φ n)
        have hζpos : 0 < ζ 1 (tseq (φ n)) := by
          have h0 : 0 < (ω.mulConvPow 0 1).toReal / c 0 * (tseq (φ n))⁻¹ ^ 0 := by
            have hc0 : 0 < c 0 := hc_pos 0
            simp [hc0]
          exact lt_of_lt_of_le h0 ((hc_conv _ ht).le_tsum 0 fun m _ ↦
            mul_nonneg (div_nonneg ENNReal.toReal_nonneg (hc_pos m).le)
              (pow_nonneg (inv_nonneg.mpr (hρ0.trans ht).le) m))
        have hdiv := div_le_div_of_nonneg_right (h_ineq (tseq (φ n)) ht) hζpos.le
        simpa [Q, Finset.mul_sum, Finset.sum_div, sub_div, mul_div_assoc'] using hdiv
      have hconst_lim :
          Tendsto (fun n ↦ ((1 - ε) * (∑ s ∈ F, (ω s).toReal * C_tail s)) / ζ 1 (tseq (φ n)))
            atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hζ_one_tend
      have hlhs_lim :
          Tendsto (fun n ↦
            (1 - ε) * (∑ s ∈ F, (ω s).toReal * Q (s⁻¹ * g) (tseq (φ n))) -
              ((1 - ε) * (∑ s ∈ F, (ω s).toReal * C_tail s)) / ζ 1 (tseq (φ n)))
            atTop (𝓝 ((1 - ε) * (∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g)) - 0)) :=
        (tendsto_const_nhds.mul hF_lim).sub hconst_lim
      have hrhs_lim :
          Tendsto (fun n ↦ tseq (φ n) * Q g (tseq (φ n))) atTop (𝓝 (ω.spectralRadius * H g)) := by
        have ht_lim : Tendsto (fun n ↦ tseq (φ n)) atTop (𝓝 ω.spectralRadius) :=
          (htseq_lim.mono_right nhdsWithin_le_nhds).comp hφ_mono.tendsto_atTop
        exact ht_lim.mul (hH_lim g)
      simpa using le_of_tendsto_of_tendsto hlhs_lim hrhs_lim h_ev_ineq
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := min (ε / (1 + ∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g))) (1 / 2)
    have hδ_pos : 0 < δ := by
      have hnn : 0 ≤ ∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g) :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le
      positivity
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hu := h_upper δ hδ_pos hδ_lt1
    have hδ_sum : δ * (∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g)) ≤ ε := by
      have hnn : 0 ≤ ∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g) :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le
      calc δ * (∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g))
          ≤ (ε / (1 + ∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g))) *
              (∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hnn
        _ ≤ ε := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
            nlinarith
    linarith
  have h_summable (g : Multiplicative (Fin k → ℤ)) :
      Summable (fun s : Multiplicative (Fin k → ℤ) ↦ (ω s).toReal * H (s⁻¹ * g)) :=
    summable_of_sum_le (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le) (h_fatou g)
  have h_tsum_le (g : Multiplicative (Fin k → ℤ)) :
      ∑' s : Multiplicative (Fin k → ℤ), (ω s).toReal * H (s⁻¹ * g) ≤ ω.spectralRadius * H g :=
    Real.tsum_le_of_sum_le (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le) (h_fatou g)
  have h_iter (r : ℕ) (g : Multiplicative (Fin k → ℤ)) :
      Summable (fun s : Multiplicative (Fin k → ℤ) ↦ (ω.mulConvPow r s).toReal * H (s⁻¹ * g)) ∧
      ∑' s : Multiplicative (Fin k → ℤ), (ω.mulConvPow r s).toReal * H (s⁻¹ * g) ≤
        ω.spectralRadius ^ r * H g := by
    induction r generalizing g with
    | zero =>
      have heq :
          (fun s : Multiplicative (Fin k → ℤ) ↦ (ω.mulConvPow 0 s).toReal * H (s⁻¹ * g)) =
            fun s ↦ if s = 1 then H g else 0 := by
        funext s
        by_cases hs : s = 1
        · subst hs; simp
        · simp [mulConvPow_zero, PMF.pure_apply, hs]
      rw [heq]
      have hsupp : Function.HasFiniteSupport (fun s : Multiplicative (Fin k → ℤ) ↦
          if s = 1 then H g else 0) :=
        (Set.finite_singleton (1 : Multiplicative (Fin k → ℤ))).subset fun s hs ↦ by
          by_contra hne
          simp only [Set.mem_singleton_iff] at hne
          exact hs (by simp [hne])
      exact ⟨summable_of_hasFiniteSupport hsupp, by simp⟩
    | succ r ih =>
      have h_fatou_r (F : Finset (Multiplicative (Fin k → ℤ))) :
          ∑ u ∈ F, (ω.mulConvPow (r + 1) u).toReal * H (u⁻¹ * g) ≤
            ω.spectralRadius ^ (r + 1) * H g := by
        have heq_u (u : Multiplicative (Fin k → ℤ)) :
            (ω.mulConvPow (r + 1) u).toReal * H (u⁻¹ * g) =
              ∑' s : Multiplicative (Fin k → ℤ),
                (ω s).toReal * ((ω.mulConvPow r (s⁻¹ * u)).toReal * H (u⁻¹ * g)) := by
          rw [toReal_mulConvPow_succ_left, ← tsum_mul_right]
          exact tsum_congr fun s ↦ mul_assoc _ _ _
        have h_enn :
            ∑' u : Multiplicative (Fin k → ℤ),
              ENNReal.ofReal ((ω.mulConvPow (r + 1) u).toReal * H (u⁻¹ * g)) ≤
              ENNReal.ofReal (ω.spectralRadius ^ (r + 1) * H g) := by
          have h_step_enn (u : Multiplicative (Fin k → ℤ)) :
              ENNReal.ofReal ((ω.mulConvPow (r + 1) u).toReal * H (u⁻¹ * g)) =
                ∑' s : Multiplicative (Fin k → ℤ),
                  ENNReal.ofReal
                    ((ω s).toReal * ((ω.mulConvPow r (s⁻¹ * u)).toReal * H (u⁻¹ * g))) := by
            rw [heq_u u, ENNReal.ofReal_tsum_of_nonneg]
            · intro s
              exact mul_nonneg ENNReal.toReal_nonneg
                (mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le)
            · have hsum_s : Summable (fun s ↦
                  (ω s).toReal * (ω.mulConvPow r (s⁻¹ * u)).toReal * H (u⁻¹ * g)) :=
                (ω.summable_toReal_mulConv (ω.mulConvPow r) u).mul_right (H (u⁻¹ * g))
              exact hsum_s.congr fun s ↦ mul_assoc _ _ _
          simp_rw [h_step_enn]
          rw [tsum_comm]
          have h_inner (s : Multiplicative (Fin k → ℤ)) :
              (∑' u : Multiplicative (Fin k → ℤ),
                ENNReal.ofReal
                  ((ω s).toReal * ((ω.mulConvPow r (s⁻¹ * u)).toReal * H (u⁻¹ * g)))) ≤
                ENNReal.ofReal ((ω s).toReal * (ω.spectralRadius ^ r * H (s⁻¹ * g))) := by
            let es : Multiplicative (Fin k → ℤ) ≃ Multiplicative (Fin k → ℤ) := Equiv.mulLeft s
            rw [← Equiv.tsum_eq es]
            have hrew (t : Multiplicative (Fin k → ℤ)) :
                ENNReal.ofReal ((ω s).toReal *
                    ((ω.mulConvPow r (s⁻¹ * (s * t))).toReal * H ((s * t)⁻¹ * g))) =
                  ENNReal.ofReal
                    ((ω s).toReal * ((ω.mulConvPow r t).toReal * H (t⁻¹ * (s⁻¹ * g)))) := by
              rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]
            have hrew' :
                (fun t : Multiplicative (Fin k → ℤ) ↦ ENNReal.ofReal ((ω s).toReal *
                    ((ω.mulConvPow r (s⁻¹ * (es t))).toReal * H ((es t)⁻¹ * g)))) =
                  fun t ↦ ENNReal.ofReal
                    ((ω s).toReal * ((ω.mulConvPow r t).toReal * H (t⁻¹ * (s⁻¹ * g)))) :=
              funext hrew
            rw [hrew']
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun t ↦ mul_nonneg ENNReal.toReal_nonneg
                (mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le))
              ((ih (s⁻¹ * g)).1.mul_left _), tsum_mul_left]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (ih (s⁻¹ * g)).2 ENNReal.toReal_nonneg)
          calc ∑' s, ∑' u, ENNReal.ofReal
                  ((ω s).toReal * ((ω.mulConvPow r (s⁻¹ * u)).toReal * H (u⁻¹ * g)))
              ≤ ∑' s, ENNReal.ofReal ((ω s).toReal * (ω.spectralRadius ^ r * H (s⁻¹ * g))) :=
                tsum_le_tsum h_inner
            _ = ENNReal.ofReal (∑' s, (ω s).toReal * (ω.spectralRadius ^ r * H (s⁻¹ * g))) := by
                rw [ENNReal.ofReal_tsum_of_nonneg
                  (fun s ↦ mul_nonneg ENNReal.toReal_nonneg
                    (mul_nonneg (pow_nonneg hρ0.le r) (hH_pos _).le))]
                have : (fun s ↦ (ω s).toReal * (ω.spectralRadius ^ r * H (s⁻¹ * g))) =
                    fun s ↦ ω.spectralRadius ^ r * ((ω s).toReal * H (s⁻¹ * g)) := by
                  funext s; ring
                rw [this]
                exact (h_summable g).mul_left _
            _ ≤ ENNReal.ofReal (ω.spectralRadius ^ (r + 1) * H g) := by
                have heq_sum :
                    ∑' s, (ω s).toReal * (ω.spectralRadius ^ r * H (s⁻¹ * g)) =
                      ω.spectralRadius ^ r * ∑' s, (ω s).toReal * H (s⁻¹ * g) := by
                  have : (fun s ↦ (ω s).toReal * (ω.spectralRadius ^ r * H (s⁻¹ * g))) =
                      fun s ↦ ω.spectralRadius ^ r * ((ω s).toReal * H (s⁻¹ * g)) := by
                    funext s; ring
                  rw [this, tsum_mul_left]
                rw [heq_sum]
                refine ENNReal.ofReal_le_ofReal ?_
                calc ω.spectralRadius ^ r * ∑' s, (ω s).toReal * H (s⁻¹ * g)
                    ≤ ω.spectralRadius ^ r * (ω.spectralRadius * H g) :=
                      mul_le_mul_of_nonneg_left (h_tsum_le g) (pow_nonneg hρ0.le r)
                  _ = ω.spectralRadius ^ (r + 1) * H g := by rw [pow_succ]; ring
        have hF_enn :
            ENNReal.ofReal (∑ u ∈ F, (ω.mulConvPow (r + 1) u).toReal * H (u⁻¹ * g)) ≤
              ENNReal.ofReal (ω.spectralRadius ^ (r + 1) * H g) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          · exact (sum_le_tsum F).trans h_enn
          · intro u _; exact mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le
        have hr_nn : 0 ≤ ω.spectralRadius ^ (r + 1) * H g :=
          mul_nonneg (pow_nonneg hρ0.le _) (hH_pos _).le
        exact (ENNReal.ofReal_le_ofReal_iff hr_nn).mp hF_enn
      refine ⟨summable_of_sum_le (fun u ↦ mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le) h_fatou_r,
        Real.tsum_le_of_sum_le (fun u ↦ mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le) h_fatou_r⟩
  have h_ratio_H (γ : Multiplicative (Fin k → ℤ)) :
      ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ g : Multiplicative (Fin k → ℤ),
        m ≤ H (γ * g) / H g ∧ H (γ * g) / H g ≤ M := by
    obtain ⟨r₁, _, hr₁⟩ := hω.exists_pos_toReal_mulConvPow γ⁻¹
    obtain ⟨r₂, _, hr₂⟩ := hω.exists_pos_toReal_mulConvPow γ
    let M : ℝ := ω.spectralRadius ^ r₁ / (ω.mulConvPow r₁ γ⁻¹).toReal
    let m : ℝ := min M ((ω.mulConvPow r₂ γ).toReal / ω.spectralRadius ^ r₂)
    have hM_pos : 0 < M := div_pos (pow_pos hρ0 r₁) hr₁
    have hm_pos : 0 < m := lt_min hM_pos (div_pos hr₂ (pow_pos hρ0 r₂))
    refine ⟨m, M, hm_pos, min_le_left _ _, fun g ↦ ?_⟩
    have h1 : (ω.mulConvPow r₁ γ⁻¹).toReal * H (γ * g) ≤ ω.spectralRadius ^ r₁ * H g := by
      have hle := (h_iter r₁ g).1.le_tsum γ⁻¹
        (fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le)
      rw [inv_inv] at hle
      exact hle.trans (h_iter r₁ g).2
    have h2 : (ω.mulConvPow r₂ γ).toReal * H g ≤ ω.spectralRadius ^ r₂ * H (γ * g) := by
      have hle := (h_iter r₂ (γ * g)).1.le_tsum γ
        (fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le)
      rw [inv_mul_cancel_left] at hle
      exact hle.trans (h_iter r₂ (γ * g)).2
    have h_upper : H (γ * g) / H g ≤ M := by
      rw [div_le_iff₀ (hH_pos g)]
      dsimp [M]
      rw [div_mul_eq_mul_div, le_div_iff₀ hr₁]
      linarith
    have h_lower : m ≤ H (γ * g) / H g := by
      refine (min_le_right _ _).trans ?_
      rw [le_div_iff₀ (hH_pos g), div_mul_eq_mul_div, div_le_iff₀ (pow_pos hρ0 r₂)]
      linarith
    exact ⟨h_lower, h_upper⟩
  exact ⟨H, hH_pos, h_summable, h_tsum_le, h_ratio_H⟩

/-- **Stone's Spectral Radius Theorem**: for any non-degenerate random walk `ω` on
`Multiplicative (Fin k → ℤ)`, the spectral radius equals `(laplaceTransform ω ξ).toReal` where
`ξ = laplaceMinimizer ω hω` is the unique minimizer of the Laplace transform. -/
theorem spectralRadius_eq_toReal_laplaceTransform_laplaceMinimizer
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate) :
    ω.spectralRadius = (laplaceTransform ω (laplaceMinimizer ω hω)).toReal := by
  refine le_antisymm
    (spectralRadius_le_toReal_laplaceTransform ω (laplaceTransform_laplaceMinimizer_ne_top ω hω))
    ?_
  obtain ⟨H, hH_pos, h_sum, h_tsum, h_ratio⟩ := exists_poincare_limit_function hω
  let _ : TopologicalSpace (Multiplicative (Fin k → ℤ)) := ⊥
  have _ : DiscreteTopology (Multiplicative (Fin k → ℤ)) := ⟨rfl⟩
  have _ : IsTopologicalGroup (Multiplicative (Fin k → ℤ)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  obtain ⟨m, hm_inv⟩ :=
    TauCeti.Amenable.exists_isLeftInvariant (G := Multiplicative (Fin k → ℤ))
  let m0 : ((Multiplicative (Fin k → ℤ)) →ᵇ ℝ) →ₚ[ℝ] ℝ :=
    (TauCeti.Mean.boundedContinuousFunctionEquiv (Multiplicative (Fin k → ℤ)) m).1
  have hm0_one : m0 1 = 1 :=
    (TauCeti.Mean.boundedContinuousFunctionEquiv (Multiplicative (Fin k → ℤ)) m).2
  have hm0_inv : ∀ (γ : Multiplicative (Fin k → ℤ)) (f : (Multiplicative (Fin k → ℤ)) →ᵇ ℝ),
      m0 (f.compContinuous (ContinuousMap.mulLeft γ⁻¹)) = m0 f :=
    (TauCeti.Mean.isLeftInvariant_iff_boundedContinuousFunction m).mp hm_inv
  have hm0_const (c : ℝ) : m0 (BoundedContinuousFunction.const _ c) = c := by
    have h : BoundedContinuousFunction.const (Multiplicative (Fin k → ℤ)) c = c • (1 : _ →ᵇ ℝ) := by
      ext g; simp
    rw [h, map_smul, hm0_one, smul_eq_mul, mul_one]
  let mkB (f : Multiplicative (Fin k → ℤ) → ℝ) (C : ℝ) (hC : ∀ g, ‖f g‖ ≤ C) :
      (Multiplicative (Fin k → ℤ)) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C hC
  have hlog_bd (γ : Multiplicative (Fin k → ℤ)) :
      ∃ C : ℝ, ∀ g : Multiplicative (Fin k → ℤ),
        ‖Real.log (H (γ * g) / H g)‖ ≤ C := by
    obtain ⟨a, b, ha, _, hab⟩ := h_ratio γ
    refine ⟨max |Real.log a| |Real.log b|, fun g ↦ ?_⟩
    have h1 : Real.log a ≤ Real.log (H (γ * g) / H g) := Real.log_le_log ha (hab g).1
    have h2 : Real.log (H (γ * g) / H g) ≤ Real.log b :=
      Real.log_le_log (div_pos (hH_pos _) (hH_pos _)) (hab g).2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) h1),
      le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
  let logF (γ : Multiplicative (Fin k → ℤ)) : (Multiplicative (Fin k → ℤ)) →ᵇ ℝ :=
    mkB (fun g ↦ Real.log (H (γ * g) / H g)) (Classical.choose (hlog_bd γ))
      (Classical.choose_spec (hlog_bd γ))
  let hfun : Multiplicative (Fin k → ℤ) → ℝ := fun γ ↦ Real.exp (m0 (logF γ))
  have hh_pos (γ : Multiplicative (Fin k → ℤ)) : 0 < hfun γ := Real.exp_pos _
  have hh_mul (a b : Multiplicative (Fin k → ℤ)) : hfun (a * b) = hfun a * hfun b := by
    dsimp [hfun]
    rw [← Real.exp_add]
    congr 1
    have hshift : m0 ((logF a).compContinuous (ContinuousMap.mulLeft b)) = m0 (logF a) := by
      have := hm0_inv b⁻¹ (logF a)
      simpa using this
    rw [← hshift, ← map_add]
    congr 1
    ext g
    simp only [FunLike.coe_add, Pi.add_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mulLeft, logF, mkB,
      BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
    have hpos1 : 0 < H (a * (b * g)) / H (b * g) := div_pos (hH_pos _) (hH_pos _)
    have hpos2 : 0 < H (b * g) / H g := div_pos (hH_pos _) (hH_pos _)
    rw [← Real.log_mul hpos1.ne' hpos2.ne', mul_assoc a b g]
    congr 1
    have hHne : H (b * g) ≠ 0 := (hH_pos _).ne'
    field_simp
  have hh_one : hfun 1 = 1 := by
    dsimp [hfun]
    have h0 : logF 1 = 0 := by
      ext g
      simp [logF, mkB]
    rw [h0, map_zero, Real.exp_zero]
  let h : Multiplicative (Fin k → ℤ) →* ℝ :=
    { toFun := hfun
      map_one' := hh_one
      map_mul' := hh_mul }
  have h_ratio_bd (γ : Multiplicative (Fin k → ℤ)) :
      ∃ C : ℝ, ∀ g : Multiplicative (Fin k → ℤ), ‖H (γ * g) / H g‖ ≤ C := by
    obtain ⟨_, b, _, _, hab⟩ := h_ratio γ
    exact ⟨max |b| 1, fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (hH_pos _) (hH_pos _))]
      exact (hab g).2.trans (le_trans (le_abs_self _) (le_max_left _ _))⟩
  let ratioF (γ : Multiplicative (Fin k → ℤ)) : (Multiplicative (Fin k → ℤ)) →ᵇ ℝ :=
    mkB (fun g ↦ H (γ * g) / H g) (Classical.choose (h_ratio_bd γ))
      (Classical.choose_spec (h_ratio_bd γ))
  have hjensen (s : Multiplicative (Fin k → ℤ)) : h s⁻¹ ≤ m0 (ratioF s⁻¹) := by
    set c0 : ℝ := m0 (logF s⁻¹)
    have hpt :
        Real.exp c0 • (1 + logF s⁻¹ - BoundedContinuousFunction.const _ c0) ≤ ratioF s⁻¹ := by
      intro g
      change Real.exp c0 * (1 + (logF s⁻¹ g) - c0) ≤ ratioF s⁻¹ g
      simp only [logF, ratioF, mkB, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      have hpos : 0 < H (s⁻¹ * g) / H g := div_pos (hH_pos _) (hH_pos _)
      have hlin := Real.add_one_le_exp (Real.log (H (s⁻¹ * g) / H g) - c0)
      have hexp :
          Real.exp c0 * Real.exp (Real.log (H (s⁻¹ * g) / H g) - c0) = H (s⁻¹ * g) / H g := by
        rw [← Real.exp_add, add_sub_cancel, Real.exp_log hpos]
      have h_ineq : Real.exp c0 * (1 + Real.log (H (s⁻¹ * g) / H g) - c0) ≤
          Real.exp c0 * Real.exp (Real.log (H (s⁻¹ * g) / H g) - c0) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos c0).le
        linarith
      exact h_ineq.trans_eq hexp
    have hm := OrderHomClass.mono m0 hpt
    rw [map_smul, map_sub, map_add, hm0_one, hm0_const, smul_eq_mul] at hm
    simpa [h, hfun, c0] using hm
  have hsum_h : ∀ F : Finset (Multiplicative (Fin k → ℤ)),
      ∑ s ∈ F, (ω s).toReal * h s⁻¹ ≤ ω.spectralRadius := by
    intro F
    have hpt_F :
        ∑ s ∈ F, (ω s).toReal • ratioF s⁻¹ ≤
          BoundedContinuousFunction.const (Multiplicative (Fin k → ℤ)) ω.spectralRadius := by
      intro g
      change (∑ s ∈ F, (ω s).toReal • ratioF s⁻¹) g ≤
        BoundedContinuousFunction.const (Multiplicative (Fin k → ℤ)) ω.spectralRadius g
      have hsum_eval :
          (∑ s ∈ F, (ω s).toReal • ratioF s⁻¹) g = ∑ s ∈ F, (ω s).toReal * ratioF s⁻¹ g := by
        simp [smul_eq_mul]
      rw [hsum_eval, BoundedContinuousFunction.const_apply]
      simp only [ratioF, mkB, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      have h_le : ∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g) ≤ ω.spectralRadius * H g :=
        ((h_sum g).sum_le_tsum F fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (hH_pos _).le).trans
          (h_tsum g)
      calc ∑ s ∈ F, (ω s).toReal * (H (s⁻¹ * g) / H g)
          = (∑ s ∈ F, (ω s).toReal * H (s⁻¹ * g)) / H g := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ (ω.spectralRadius * H g) / H g := div_le_div_of_nonneg_right h_le (hH_pos g).le
        _ = ω.spectralRadius := mul_div_cancel_right₀ _ (hH_pos g).ne'
    have hm_F := OrderHomClass.mono m0 hpt_F
    rw [hm0_const] at hm_F
    have hsum_eq : ∑ s ∈ F, (ω s).toReal * m0 (ratioF s⁻¹) =
        m0 (∑ s ∈ F, (ω s).toReal • ratioF s⁻¹) := by
      simp [map_sum, map_smul, smul_eq_mul]
    calc ∑ s ∈ F, (ω s).toReal * h s⁻¹
        ≤ ∑ s ∈ F, (ω s).toReal * m0 (ratioF s⁻¹) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hjensen s) ENNReal.toReal_nonneg
      _ = m0 (∑ s ∈ F, (ω s).toReal • ratioF s⁻¹) := hsum_eq
      _ ≤ ω.spectralRadius := hm_F
  have hsum_real : Summable (fun s : Multiplicative (Fin k → ℤ) ↦ (ω s).toReal * h s⁻¹) :=
    summable_of_sum_le (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (hh_pos _).le) hsum_h
  have htsum_le : ∑' s : Multiplicative (Fin k → ℤ), (ω s).toReal * h s⁻¹ ≤ ω.spectralRadius :=
    Real.tsum_le_of_sum_le (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (hh_pos _).le) hsum_h
  let v : Fin k → ℝ := fun i ↦ -Real.log (h (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))
  have hexpChar_eq (s : Multiplicative (Fin k → ℤ)) : expChar v s = h s⁻¹ := by
    let cvec : Fin k → ℤ := Multiplicative.toAdd s
    have hs_eq : s = ∏ i : Fin k, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ (cvec i) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      ext j
      simp only [Finset.sum_apply, toAdd_zpow, zsmul_eq_mul, toAdd_ofAdd]
      rw [Finset.sum_eq_single j]
      · simp [cvec]
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hh_s : h s = ∏ i : Fin k, (h (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))) ^ (cvec i) := by
      conv_lhs => rw [hs_eq]
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_zpow]
    have h_inv : h s⁻¹ = (h s)⁻¹ := map_inv h s
    have hlog_eq : -Real.log (h s) = ∑ i : Fin k, v i * ((cvec i : ℤ) : ℝ) := by
      rw [hh_s]
      have hprod_pos : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          h (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ (cvec i) ≠ 0 := fun i _ ↦
        (zpow_ne_zero (cvec i) (hh_pos _).ne')
      rw [Real.log_prod hprod_pos, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_zpow]
      dsimp [v]
      ring
    have h_exp_eq : (h s)⁻¹ = Real.exp (-Real.log (h s)) := by
      rw [Real.exp_neg, Real.exp_log (show 0 < h s from hh_pos s)]
    rw [h_inv, h_exp_eq, hlog_eq, expChar_def]
  have hsum_v : Summable (fun s : Multiplicative (Fin k → ℤ) ↦ (ω s).toReal * expChar v s) := by
    simpa only [hexpChar_eq] using hsum_real
  have hv_ne_top : laplaceTransform ω v ≠ ⊤ :=
    ((laplaceTransform_lt_top_iff_summable ω v).mpr hsum_v).ne
  have hmin_le :
      (laplaceTransform ω (laplaceMinimizer ω hω)).toReal ≤ (laplaceTransform ω v).toReal :=
    ENNReal.toReal_mono hv_ne_top (laplaceTransform_laplaceMinimizer_le ω hω v)
  have hv_le : (laplaceTransform ω v).toReal ≤ ω.spectralRadius := by
    rw [toReal_laplaceTransform_eq_tsum ω hv_ne_top]
    simpa only [hexpChar_eq] using htsum_le
  exact hmin_le.trans hv_le

/-- Characterization of unit spectral radius via the minimum of the Laplace transform:
`ω.spectralRadius = 1 ↔ laplaceTransform ω (laplaceMinimizer ω hω) = 1`. -/
theorem spectralRadius_eq_one_iff_laplaceTransform_eq_one
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate) :
    ω.spectralRadius = 1 ↔ laplaceTransform ω (laplaceMinimizer ω hω) = 1 := by
  rw [spectralRadius_eq_toReal_laplaceTransform_laplaceMinimizer hω]
  have hne : laplaceTransform ω (laplaceMinimizer ω hω) ≠ ⊤ :=
    laplaceTransform_laplaceMinimizer_ne_top ω hω
  constructor
  · intro h1
    rw [← ENNReal.ofReal_toReal hne, h1, ENNReal.ofReal_one]
  · intro h1
    rw [h1, ENNReal.toReal_one]

/-- Characterization of unit spectral radius via vanishing of the Laplace minimizer:
`ω.spectralRadius = 1 ↔ laplaceMinimizer ω hω = 0`. -/
theorem spectralRadius_eq_one_iff_laplaceMinimizer_eq_zero
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate) :
    ω.spectralRadius = 1 ↔ laplaceMinimizer ω hω = 0 :=
  (spectralRadius_eq_one_iff_laplaceTransform_eq_one hω).trans
    (laplaceTransform_laplaceMinimizer_eq_one_iff_eq_zero hω)

/-- Exponentially tilting a non-degenerate walk on `Multiplicative (Fin k → ℤ)` by its Laplace
minimizer produces a walk of spectral radius `1`. -/
theorem spectralRadius_expTilt_laplaceMinimizer
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate) :
    (ω.expTilt (expChar (laplaceMinimizer ω hω))
      (expChar_pos (laplaceMinimizer ω hω))
      (summable_toReal_mul_expChar_laplaceMinimizer ω hω)).spectralRadius = 1 := by
  rw [spectralRadius_expTilt,
    expTiltNorm_expChar_eq_toReal_laplaceTransform ω
      (laplaceTransform_laplaceMinimizer_ne_top ω hω),
    ← spectralRadius_eq_toReal_laplaceTransform_laplaceMinimizer hω]
  exact div_self (spectralRadius_pos_of_isNonDegenerate hω).ne'

end StoneSpectralRadius

section Centredness

variable {k : ℕ}

/-- If a non-degenerate walk `ω` on `Multiplicative (Fin k → ℤ)` has finite first moments and is
centred (`∑' m, m_i * ω(m) = 0` for all `i`), then its Laplace minimizer is `0`. -/
theorem laplaceMinimizer_eq_zero_of_centered
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate)
    (hsum : ∀ i : Fin k,
      Summable (fun m : Multiplicative (Fin k → ℤ) ↦
        ((Multiplicative.toAdd m i : ℤ) : ℝ) * (ω m).toReal))
    (hzero : ∀ i : Fin k,
      ∑' m : Multiplicative (Fin k → ℤ),
        ((Multiplicative.toAdd m i : ℤ) : ℝ) * (ω m).toReal = 0) :
    laplaceMinimizer ω hω = 0 := by
  symm
  refine eq_laplaceMinimizer_of_le hω fun v ↦ ?_
  rw [laplaceTransform_zero]
  by_cases hv : laplaceTransform ω v = ⊤
  · rw [hv]; exact le_top
  · have hsum_v : Summable (fun m : Multiplicative (Fin k → ℤ) ↦ (ω m).toReal * expChar v m) :=
      (laplaceTransform_lt_top_iff_summable ω v).mp (lt_top_iff_ne_top.mpr hv)
    have hsum_lin : Summable (fun m : Multiplicative (Fin k → ℤ) ↦
        (ω m).toReal * (1 + ∑ i : Fin k, v i * ((Multiplicative.toAdd m i : ℤ) : ℝ))) := by
      have hterm :
          (fun m : Multiplicative (Fin k → ℤ) ↦
            (ω m).toReal * (1 + ∑ i : Fin k, v i * ((Multiplicative.toAdd m i : ℤ) : ℝ))) =
          fun m ↦ (ω m).toReal + ∑ i : Fin k,
            v i * (((Multiplicative.toAdd m i : ℤ) : ℝ) * (ω m).toReal) := by
        funext m
        rw [mul_add, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hterm]
      exact ω.summable_toReal.add (summable_sum fun i _ ↦ (hsum i).mul_left (v i))
    have hle_pt (m : Multiplicative (Fin k → ℤ)) :
        (ω m).toReal * (1 + ∑ i : Fin k, v i * ((Multiplicative.toAdd m i : ℤ) : ℝ)) ≤
          (ω m).toReal * expChar v m := by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have h1 := Real.add_one_le_exp (∑ i : Fin k, v i * ((Multiplicative.toAdd m i : ℤ) : ℝ))
      rw [add_comm] at h1
      exact h1
    have htsum_ge : 1 ≤ ∑' m : Multiplicative (Fin k → ℤ), (ω m).toReal * expChar v m := by
      have hlin_val :
          ∑' m : Multiplicative (Fin k → ℤ),
            (ω m).toReal * (1 + ∑ i : Fin k, v i * ((Multiplicative.toAdd m i : ℤ) : ℝ)) = 1 := by
        have hterm :
            (fun m : Multiplicative (Fin k → ℤ) ↦
              (ω m).toReal * (1 + ∑ i : Fin k, v i * ((Multiplicative.toAdd m i : ℤ) : ℝ))) =
            fun m ↦ (ω m).toReal + ∑ i : Fin k,
              v i * (((Multiplicative.toAdd m i : ℤ) : ℝ) * (ω m).toReal) := by
          funext m
          rw [mul_add, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hterm, ω.summable_toReal.tsum_add
          (summable_sum fun i _ ↦ (hsum i).mul_left (v i)),
          tsum_toReal_eq_one, Summable.tsum_finsetSum fun i _ ↦ (hsum i).mul_left (v i)]
        simp_rw [tsum_mul_left, hzero, mul_zero, Finset.sum_const_zero, add_zero]
      exact hlin_val ▸ hsum_lin.tsum_le_tsum hle_pt hsum_v
    rw [← ENNReal.ofReal_toReal hv, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by rwa [toReal_laplaceTransform_eq_tsum ω hv])

/-- Differentiability of `t ↦ (laplaceTransform ω (Pi.single i t)).toReal` at `t = 0` under a
finite exponential moment `∑' m, exp (c * ∑ i, |m_i|) * ω(m) < ∞` (`c > 0`), with derivative equal
to the `i`-th mean displacement `∑' m, m_i * ω(m)`. -/
theorem hasDerivAt_toReal_laplaceTransform_single_zero
    {ω : PMF (Multiplicative (Fin k → ℤ))} {c : ℝ} (hc : 0 < c)
    (hexp : Summable (fun m : Multiplicative (Fin k → ℤ) ↦
      Real.exp (c * ∑ i : Fin k, |((Multiplicative.toAdd m i : ℤ) : ℝ)|) * (ω m).toReal))
    (i : Fin k) :
    Summable (fun m : Multiplicative (Fin k → ℤ) ↦
      ((Multiplicative.toAdd m i : ℤ) : ℝ) * (ω m).toReal) ∧
    HasDerivAt (fun t : ℝ ↦ (laplaceTransform ω (Pi.single i t)).toReal)
      (∑' m : Multiplicative (Fin k → ℤ),
        ((Multiplicative.toAdd m i : ℤ) : ℝ) * (ω m).toReal) 0 := by
  classical
  let a (m : Multiplicative (Fin k → ℤ)) : ℝ := ((Multiplicative.toAdd m i : ℤ) : ℝ)
  let L1 (m : Multiplicative (Fin k → ℤ)) : ℝ :=
    ∑ j : Fin k, |((Multiplicative.toAdd m j : ℤ) : ℝ)|
  have ha_le_L1 (m : Multiplicative (Fin k → ℤ)) : |a m| ≤ L1 m :=
    Finset.single_le_sum (f := fun j : Fin k ↦ |((Multiplicative.toAdd m j : ℤ) : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hbound_first (m : Multiplicative (Fin k → ℤ)) :
      ‖a m * (ω m).toReal‖ ≤ (2 / c) * (Real.exp (c * L1 m) * (ω m).toReal) := by
    have h1 : |a m| ≤ (2 / c) * Real.exp (c * L1 m) := by
      have h_lin : c * |a m| ≤ Real.exp (c * L1 m) := by
        calc c * |a m| ≤ c * L1 m := mul_le_mul_of_nonneg_left (ha_le_L1 m) hc.le
          _ ≤ c * L1 m + 1 := by linarith
          _ ≤ Real.exp (c * L1 m) := Real.add_one_le_exp _
      calc |a m| = (1 / c) * (c * |a m|) := by field_simp
        _ ≤ (1 / c) * Real.exp (c * L1 m) := mul_le_mul_of_nonneg_left h_lin (by positivity)
        _ ≤ (2 / c) * Real.exp (c * L1 m) := by
            gcongr
            norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc |a m| * (ω m).toReal ≤ ((2 / c) * Real.exp (c * L1 m)) * (ω m).toReal :=
          mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
      _ = (2 / c) * (Real.exp (c * L1 m) * (ω m).toReal) := by ring
  have hsum_first : Summable (fun m : Multiplicative (Fin k → ℤ) ↦ a m * (ω m).toReal) :=
    Summable.of_norm_bounded (hexp.mul_left (2 / c)) hbound_first
  let r : ℝ := c / 2
  have hr_pos : 0 < r := by positivity
  let s : Set ℝ := Metric.ball 0 r
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_conn : IsPreconnected s := (convex_ball (0 : ℝ) r).isPreconnected
  have h0_mem : (0 : ℝ) ∈ s := Metric.mem_ball_self hr_pos
  let g (m : Multiplicative (Fin k → ℤ)) (t : ℝ) : ℝ := Real.exp (t * a m) * (ω m).toReal
  let g' (m : Multiplicative (Fin k → ℤ)) (t : ℝ) : ℝ := a m * Real.exp (t * a m) * (ω m).toReal
  have hg_deriv (m : Multiplicative (Fin k → ℤ)) (t : ℝ) (_ : t ∈ s) :
      HasDerivAt (g m) (g' m t) t := by
    have hmul : HasDerivAt (fun z : ℝ ↦ z * a m) (a m) t := by
      simpa using (hasDerivAt_id t).mul_const (a m)
    have hexp_d : HasDerivAt (fun z : ℝ ↦ Real.exp (z * a m)) (Real.exp (t * a m) * a m) t :=
      Real.hasDerivAt_exp _ |>.comp t hmul
    convert hexp_d.mul_const (ω m).toReal using 1
    ring
  let u (m : Multiplicative (Fin k → ℤ)) : ℝ := (2 / c) * (Real.exp (c * L1 m) * (ω m).toReal)
  have hu : Summable u := hexp.mul_left (2 / c)
  have hg'_bd (m : Multiplicative (Fin k → ℤ)) (t : ℝ) (ht : t ∈ s) :
      ‖g' m t‖ ≤ u m := by
    have ht_abs : |t| < r := by simpa [s, Metric.mem_ball, Real.dist_eq] using ht
    have hta_le : t * a m ≤ (c / 2) * L1 m := by
      calc t * a m ≤ |t * a m| := le_abs_self _
        _ = |t| * |a m| := abs_mul _ _
        _ ≤ r * L1 m := mul_le_mul ht_abs.le (ha_le_L1 m) (abs_nonneg _) hr_pos.le
        _ = (c / 2) * L1 m := rfl
    have h_a_exp : |a m| * Real.exp (t * a m) ≤ (2 / c) * Real.exp (c * L1 m) := by
      have hhalf : (c / 2) * |a m| ≤ Real.exp ((c / 2) * L1 m) := by
        calc (c / 2) * |a m| ≤ (c / 2) * L1 m := mul_le_mul_of_nonneg_left (ha_le_L1 m) hr_pos.le
          _ ≤ (c / 2) * L1 m + 1 := by linarith
          _ ≤ Real.exp ((c / 2) * L1 m) := Real.add_one_le_exp _
      have ha_le : |a m| ≤ (2 / c) * Real.exp ((c / 2) * L1 m) := by
        calc |a m| = (2 / c) * ((c / 2) * |a m|) := by field_simp
          _ ≤ (2 / c) * Real.exp ((c / 2) * L1 m) := mul_le_mul_of_nonneg_left hhalf (by positivity)
      calc |a m| * Real.exp (t * a m)
          ≤ ((2 / c) * Real.exp ((c / 2) * L1 m)) * Real.exp ((c / 2) * L1 m) :=
            mul_le_mul ha_le (Real.exp_le_exp.mpr hta_le) (Real.exp_pos _).le (by positivity)
        _ = (2 / c) * (Real.exp ((c / 2) * L1 m) * Real.exp ((c / 2) * L1 m)) := by ring
        _ = (2 / c) * Real.exp (c * L1 m) := by
            rw [← Real.exp_add]
            congr 2
            ring
    rw [Real.norm_eq_abs]
    have habs_g' : |g' m t| = |a m| * Real.exp (t * a m) * (ω m).toReal := by
      dsimp [g']
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg ENNReal.toReal_nonneg]
    rw [habs_g']
    dsimp [u]
    calc |a m| * Real.exp (t * a m) * (ω m).toReal
        ≤ ((2 / c) * Real.exp (c * L1 m)) * (ω m).toReal :=
          mul_le_mul_of_nonneg_right h_a_exp ENNReal.toReal_nonneg
      _ = (2 / c) * (Real.exp (c * L1 m) * (ω m).toReal) := by ring
  have hg0 : Summable (fun m ↦ g m 0) := by
    simpa [g] using ω.summable_toReal
  have htsum_deriv : HasDerivAt (fun z : ℝ ↦ ∑' m, g m z) (∑' m, g' m 0) 0 :=
    hasDerivAt_tsum_of_isPreconnected hu hs_open hs_conn hg_deriv hg'_bd h0_mem hg0 h0_mem
  have hev_eq : (fun z : ℝ ↦ (laplaceTransform ω (Pi.single i z)).toReal) =ᶠ[𝓝 0]
      fun z : ℝ ↦ ∑' m, g m z := by
    filter_upwards [hs_open.mem_nhds h0_mem] with z hz
    have hsum_z : Summable (fun m : Multiplicative (Fin k → ℤ) ↦ g m z) :=
      summable_of_summable_hasDerivAt_of_isPreconnected hu hs_open hs_conn hg_deriv hg'_bd
        h0_mem hg0 hz
    have hsingle (m : Multiplicative (Fin k → ℤ)) :
        (ω m).toReal * expChar (Pi.single i z) m = g m z := by
      rw [expChar_def, Finset.sum_eq_single i]
      · simp [g, a, mul_comm]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hsum_lap : Summable (fun m ↦ (ω m).toReal * expChar (Pi.single i z) m) :=
      hsum_z.congr fun m ↦ (hsingle m).symm
    have hlt_top : laplaceTransform ω (Pi.single i z) ≠ ⊤ :=
      ((laplaceTransform_lt_top_iff_summable ω _).mpr hsum_lap).ne
    rw [toReal_laplaceTransform_eq_tsum ω hlt_top]
    exact tsum_congr hsingle
  have hderiv_at0 : HasDerivAt (fun z : ℝ ↦ (laplaceTransform ω (Pi.single i z)).toReal)
      (∑' m, g' m 0) 0 :=
    htsum_deriv.congr_of_eventuallyEq hev_eq
  have hg'0 : (∑' m, g' m 0) = ∑' m, a m * (ω m).toReal := by
    refine tsum_congr fun m ↦ ?_
    simp [g', a]
  rw [hg'0] at hderiv_at0
  exact ⟨hsum_first, hderiv_at0⟩

/-- **Centredness characterization of unit spectral radius on `Multiplicative (Fin k → ℤ)`**:
for a non-degenerate walk `ω` with a finite exponential moment of order `c > 0`,
`ω.spectralRadius = 1 ↔ ∀ i : Fin k, ∑' m, m_i * (ω m).toReal = 0`. -/
theorem spectralRadius_eq_one_iff_centered_of_expMoment
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate)
    {c : ℝ} (hc : 0 < c)
    (hexp : Summable (fun m : Multiplicative (Fin k → ℤ) ↦
      Real.exp (c * ∑ i : Fin k, |((Multiplicative.toAdd m i : ℤ) : ℝ)|) * (ω m).toReal)) :
    ω.spectralRadius = 1 ↔
      ∀ i : Fin k, ∑' m : Multiplicative (Fin k → ℤ),
        ((Multiplicative.toAdd m i : ℤ) : ℝ) * (ω m).toReal = 0 := by
  classical
  have h_deriv (i : Fin k) := hasDerivAt_toReal_laplaceTransform_single_zero hc hexp i
  constructor
  · intro h1 i
    have hmin0 : laplaceMinimizer ω hω = 0 :=
      (spectralRadius_eq_one_iff_laplaceMinimizer_eq_zero hω).mp h1
    have hmin_isMin : IsMinOn (fun t : ℝ ↦ (laplaceTransform ω (Pi.single i t)).toReal)
        (Metric.ball (0 : ℝ) (c / 2)) 0 := by
      intro t ht
      have ht_fin : laplaceTransform ω (Pi.single i t) ≠ ⊤ := by
        let a (m : Multiplicative (Fin k → ℤ)) : ℝ := ((Multiplicative.toAdd m i : ℤ) : ℝ)
        let L1 (m : Multiplicative (Fin k → ℤ)) : ℝ :=
          ∑ j : Fin k, |((Multiplicative.toAdd m j : ℤ) : ℝ)|
        have ha_le : ∀ m, |a m| ≤ L1 m := fun m ↦
          Finset.single_le_sum (f := fun j : Fin k ↦ |((Multiplicative.toAdd m j : ℤ) : ℝ)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have ht_abs : |t| < c / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have hsum_t : Summable (fun m ↦ (ω m).toReal * expChar (Pi.single i t) m) := by
          refine Summable.of_nonneg_of_le
            (fun m ↦ mul_nonneg ENNReal.toReal_nonneg (expChar_pos _ _).le) (fun m ↦ ?_) hexp
          have hsingle : expChar (Pi.single i t) m = Real.exp (t * a m) := by
            rw [expChar_def, Finset.sum_eq_single i]
            · simp [a]
            · intro j _ hji; simp [Pi.single_eq_of_ne hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hsingle, mul_comm]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
          calc t * a m ≤ |t * a m| := le_abs_self _
            _ = |t| * |a m| := abs_mul _ _
            _ ≤ c * L1 m := mul_le_mul (by linarith) (ha_le m) (abs_nonneg _) hc.le
        exact ((laplaceTransform_lt_top_iff_summable ω _).mpr hsum_t).ne
      have hle := laplaceTransform_laplaceMinimizer_le ω hω (Pi.single i t)
      rw [hmin0, laplaceTransform_zero] at hle
      simpa using ENNReal.toReal_mono ht_fin hle
    have hlocal : IsLocalMin (fun t : ℝ ↦ (laplaceTransform ω (Pi.single i t)).toReal) 0 :=
      hmin_isMin.isLocalMin (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    exact (h_deriv i).2.deriv.symm.trans hlocal.deriv_eq_zero
  · intro hzero
    rw [spectralRadius_eq_one_iff_laplaceMinimizer_eq_zero hω]
    exact laplaceMinimizer_eq_zero_of_centered hω (fun i ↦ (h_deriv i).1) hzero

end Centredness

section ConcreteWitnesses

/-- Symmetric nearest-neighbor random walk on `Multiplicative (Fin 1 → ℤ)` supported at `± e₀`
with probability `1/2` each. -/
def finOneSymmetricWalk : PMF (Multiplicative (Fin 1 → ℤ)) :=
  PMF.ofFinset
    (fun x : Multiplicative (Fin 1 → ℤ) ↦
      if x = Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) ∨
          x = Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) then
        (2⁻¹ : ℝ≥0∞)
      else 0)
    {Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ),
      Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ)}
    (by
      have hne : Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) ≠
          Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) := by
        intro h
        have h0 := congrArg (fun x : Multiplicative (Fin 1 → ℤ) ↦ Multiplicative.toAdd x 0) h
        simp at h0
      rw [Finset.sum_pair hne]
      simp [ENNReal.inv_two_add_inv_two])
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2])

private lemma toReal_finOneSymmetricWalk_apply (x : Multiplicative (Fin 1 → ℤ)) :
    (finOneSymmetricWalk x).toReal =
      if x = Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) ∨
          x = Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) then
        (1 / 2 : ℝ)
      else 0 := by
  simp only [finOneSymmetricWalk, PMF.ofFinset_apply]
  split_ifs <;> norm_num

private lemma isNonDegenerate_of_finOne_generators {ω : PMF (Multiplicative (Fin 1 → ℤ))}
    (hpos : Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) ∈ ω.support)
    (hneg : Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) ∈ ω.support) :
    ω.IsNonDegenerate := by
  rw [isNonDegenerate_iff, Subsemigroup.eq_top_iff']
  intro x
  let k : ℤ := Multiplicative.toAdd x 0
  have hxk : x = Multiplicative.ofAdd (fun _ : Fin 1 ↦ k) := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i
    rfl
  rw [hxk]
  induction k using Int.induction_on with
  | zero =>
    have h0 : Multiplicative.ofAdd (fun _ : Fin 1 ↦ (0 : ℤ)) =
        Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) *
          Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) := by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i
      simp
    rw [h0]
    exact (Subsemigroup.closure ω.support).mul_mem
      (Subsemigroup.subset_closure hpos) (Subsemigroup.subset_closure hneg)
  | succ n ih =>
    have hs : Multiplicative.ofAdd (fun _ : Fin 1 ↦ (n : ℤ) + 1) =
        Multiplicative.ofAdd (fun _ : Fin 1 ↦ (n : ℤ)) *
          Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) := by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i
      simp
    rw [hs]
    exact (Subsemigroup.closure ω.support).mul_mem ih (Subsemigroup.subset_closure hpos)
  | pred n ih =>
    have hp : Multiplicative.ofAdd (fun _ : Fin 1 ↦ -(n : ℤ) - 1) =
        Multiplicative.ofAdd (fun _ : Fin 1 ↦ -(n : ℤ)) *
          Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) := by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i
      simp [sub_eq_add_neg]
    rw [hp]
    exact (Subsemigroup.closure ω.support).mul_mem ih (Subsemigroup.subset_closure hneg)

/-- `PMF.finOneSymmetricWalk` is non-degenerate on `Multiplicative (Fin 1 → ℤ)`. -/
theorem isNonDegenerate_finOneSymmetricWalk : finOneSymmetricWalk.IsNonDegenerate := by
  refine isNonDegenerate_of_finOne_generators ?_ ?_
  · rw [← PMF.toReal_apply_pos_iff, toReal_finOneSymmetricWalk_apply]
    simp
  · rw [← PMF.toReal_apply_pos_iff, toReal_finOneSymmetricWalk_apply]
    split_ifs with h
    · norm_num
    · exact absurd (Or.inr rfl) h

/-- Positive witness: `finOneSymmetricWalk` has Laplace minimizer `0`. -/
theorem laplaceMinimizer_finOneSymmetricWalk :
    laplaceMinimizer finOneSymmetricWalk isNonDegenerate_finOneSymmetricWalk = 0 := by
  refine laplaceMinimizer_eq_zero_of_centered isNonDegenerate_finOneSymmetricWalk ?_ ?_
  · intro i
    refine summable_of_hasFiniteSupport ?_
    refine ({Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ),
      Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ)} :
        Finset (Multiplicative (Fin 1 → ℤ))).finite_toSet.subset ?_
    intro x hx
    by_contra hmem
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have h0 : (finOneSymmetricWalk x).toReal = 0 := by
      simp [toReal_finOneSymmetricWalk_apply, hmem.1, hmem.2]
    simp [h0] at hx
  · intro i
    fin_cases i
    have hne : Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) ≠
        Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) := by
      intro h
      have h0 := congrArg (fun x : Multiplicative (Fin 1 → ℤ) ↦ Multiplicative.toAdd x 0) h
      simp at h0
    rw [tsum_eq_sum (s := {Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ),
        Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ)})]
    · rw [Finset.sum_pair hne, toReal_finOneSymmetricWalk_apply, toReal_finOneSymmetricWalk_apply]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd (Or.inr rfl) h2
      · exact absurd (Or.inl rfl) h1
      · exact absurd (Or.inl rfl) h1
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [toReal_finOneSymmetricWalk_apply, hx.1, hx.2]

/-- Positive witness: `finOneSymmetricWalk` has spectral radius `1`. -/
theorem spectralRadius_finOneSymmetricWalk :
    finOneSymmetricWalk.spectralRadius = 1 :=
  (spectralRadius_eq_one_iff_laplaceMinimizer_eq_zero isNonDegenerate_finOneSymmetricWalk).mpr
    laplaceMinimizer_finOneSymmetricWalk

/-- Biased nearest-neighbor random walk on `Multiplicative (Fin 1 → ℤ)` stepping `+e₀` with
probability `3/4` and `-e₀` with probability `1/4`. -/
def finOneBiasedWalk : PMF (Multiplicative (Fin 1 → ℤ)) :=
  PMF.ofFinset
    (fun x : Multiplicative (Fin 1 → ℤ) ↦
      if x = Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) then ((3 : ℝ≥0∞) / 4)
      else if x = Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) then ((1 : ℝ≥0∞) / 4)
      else 0)
    {Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ),
      Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ)}
    (by
      have hne : Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) ≠
          Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) := by
        intro h
        have h0 := congrArg (fun x : Multiplicative (Fin 1 → ℤ) ↦ Multiplicative.toAdd x 0) h
        simp at h0
      rw [Finset.sum_pair hne]
      simp only [↓reduceIte, hne.symm]
      rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
      exact ENNReal.div_self (by norm_num) (by norm_num))
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2])

private lemma toReal_finOneBiasedWalk_apply (x : Multiplicative (Fin 1 → ℤ)) :
    (finOneBiasedWalk x).toReal =
      if x = Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) then (3 / 4 : ℝ)
      else if x = Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) then (1 / 4 : ℝ)
      else 0 := by
  simp only [finOneBiasedWalk, PMF.ofFinset_apply]
  split_ifs <;> norm_num

/-- `PMF.finOneBiasedWalk` is non-degenerate on `Multiplicative (Fin 1 → ℤ)`. -/
theorem isNonDegenerate_finOneBiasedWalk : finOneBiasedWalk.IsNonDegenerate := by
  have hne : Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) ≠
      Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) := by
    intro h
    have h0 := congrArg (fun x : Multiplicative (Fin 1 → ℤ) ↦ Multiplicative.toAdd x 0) h
    simp at h0
  refine isNonDegenerate_of_finOne_generators ?_ ?_
  · rw [← PMF.toReal_apply_pos_iff, toReal_finOneBiasedWalk_apply]
    simp
  · rw [← PMF.toReal_apply_pos_iff, toReal_finOneBiasedWalk_apply]
    split_ifs with h1 h2
    · exact absurd h1 hne
    · norm_num
    · exact absurd rfl h2

private lemma laplaceTransform_finOneBiasedWalk_eq (v : Fin 1 → ℝ) :
    laplaceTransform finOneBiasedWalk v =
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.exp (v 0) + (1 / 4 : ℝ) * Real.exp (-v 0)) := by
  have hne : Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) ≠
      Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ) := by
    intro h
    have h0 := congrArg (fun x : Multiplicative (Fin 1 → ℤ) ↦ Multiplicative.toAdd x 0) h
    simp at h0
  rw [laplaceTransform_def,
    tsum_eq_sum (s := {Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ),
      Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ)})]
  · rw [Finset.sum_pair hne]
    have hval1 : finOneBiasedWalk (Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ)) =
        ENNReal.ofReal (3 / 4 : ℝ) := by
      simp only [finOneBiasedWalk, PMF.ofFinset_apply, ↓reduceIte]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have hval2 : finOneBiasedWalk (Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ)) =
        ENNReal.ofReal (1 / 4 : ℝ) := by
      simp only [finOneBiasedWalk, PMF.ofFinset_apply, hne.symm, ↓reduceIte]
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div]
    have h1 : ENNReal.ofReal
          (expChar v (Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ))) *
        finOneBiasedWalk (Multiplicative.ofAdd (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ)) =
        ENNReal.ofReal ((3 / 4 : ℝ) * Real.exp (v 0)) := by
      rw [hval1, ← ENNReal.ofReal_mul (expChar_pos _ _).le, mul_comm, expChar_def]
      simp
    have h2 : ENNReal.ofReal
          (expChar v (Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ))) *
        finOneBiasedWalk (Multiplicative.ofAdd (Pi.single 0 (-1 : ℤ) : Fin 1 → ℤ)) =
        ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-v 0)) := by
      rw [hval2, ← ENNReal.ofReal_mul (expChar_pos _ _).le, mul_comm, expChar_def]
      simp
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [finOneBiasedWalk, PMF.ofFinset_apply, hx.1, hx.2]

private lemma exp_half_log_one_third :
    Real.exp ((2⁻¹ : ℝ) * Real.log (1 / 3)) = 1 / Real.sqrt 3 := by
  have hhalf : (2⁻¹ : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 3),
    ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Sharp negative/biased witness: `finOneBiasedWalk` has nonzero Laplace minimizer
`fun _ ↦ (2⁻¹ : ℝ) * Real.log (1 / 3)`. -/
theorem laplaceMinimizer_finOneBiasedWalk :
    laplaceMinimizer finOneBiasedWalk isNonDegenerate_finOneBiasedWalk =
      fun _ ↦ (2⁻¹ : ℝ) * Real.log (1 / 3) := by
  symm
  refine eq_laplaceMinimizer_of_le isNonDegenerate_finOneBiasedWalk fun v ↦ ?_
  rw [laplaceTransform_finOneBiasedWalk_eq, laplaceTransform_finOneBiasedWalk_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_pos : Real.exp ((2⁻¹ : ℝ) * Real.log (1 / 3)) = 1 / Real.sqrt 3 :=
    exp_half_log_one_third
  have hexp_neg : Real.exp (-((2⁻¹ : ℝ) * Real.log (1 / 3))) = Real.sqrt 3 := by
    rw [Real.exp_neg, hexp_pos, one_div, inv_inv]
  have hlhs : (3 / 4 : ℝ) * Real.exp ((2⁻¹ : ℝ) * Real.log (1 / 3)) +
      (1 / 4 : ℝ) * Real.exp (-((2⁻¹ : ℝ) * Real.log (1 / 3))) = Real.sqrt 3 / 2 := by
    rw [hexp_pos, hexp_neg]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne0 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith
  rw [hlhs]
  have hpos_rhs : 0 < (3 / 4 : ℝ) * Real.exp (v 0) + (1 / 4 : ℝ) * Real.exp (-v 0) := by positivity
  have hmul : (Real.sqrt 3 / 2) ^ 2 ≤
      ((3 / 4 : ℝ) * Real.exp (v 0) + (1 / 4 : ℝ) * Real.exp (-v 0)) ^ 2 := by
    have hid : Real.exp (v 0) * Real.exp (-v 0) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hexp_sq :
        ((3 / 4 : ℝ) * Real.exp (v 0) + (1 / 4 : ℝ) * Real.exp (-v 0)) ^ 2 -
          (Real.sqrt 3 / 2) ^ 2 =
        ((3 / 4 : ℝ) * Real.exp (v 0) - (1 / 4 : ℝ) * Real.exp (-v 0)) ^ 2 := by
      rw [div_pow, hsq3]
      linear_combination (3 / 4 : ℝ) * hid
    nlinarith [sq_nonneg ((3 / 4 : ℝ) * Real.exp (v 0) - (1 / 4 : ℝ) * Real.exp (-v 0))]
  exact le_of_sq_le_sq hmul hpos_rhs.le

/-- Sharp witness: `finOneBiasedWalk` has spectral radius `Real.sqrt 3 / 2 < 1`. -/
theorem spectralRadius_finOneBiasedWalk :
    finOneBiasedWalk.spectralRadius = Real.sqrt 3 / 2 ∧
      finOneBiasedWalk.spectralRadius < 1 := by
  have hsr : finOneBiasedWalk.spectralRadius = Real.sqrt 3 / 2 := by
    rw [spectralRadius_eq_toReal_laplaceTransform_laplaceMinimizer isNonDegenerate_finOneBiasedWalk,
      laplaceMinimizer_finOneBiasedWalk, laplaceTransform_finOneBiasedWalk_eq]
    have hexp_pos : Real.exp ((2⁻¹ : ℝ) * Real.log (1 / 3)) = 1 / Real.sqrt 3 :=
      exp_half_log_one_third
    have hexp_neg : Real.exp (-((2⁻¹ : ℝ) * Real.log (1 / 3))) = Real.sqrt 3 := by
      rw [Real.exp_neg, hexp_pos, one_div, inv_inv]
    rw [hexp_pos, hexp_neg, ENNReal.toReal_ofReal (by positivity)]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne0 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith
  have hlt : Real.sqrt 3 / 2 < 1 := by
    have hsq3 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  exact ⟨hsr, hsr ▸ hlt⟩

end ConcreteWitnesses

end PMF
