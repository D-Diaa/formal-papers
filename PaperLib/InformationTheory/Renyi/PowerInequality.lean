module

public import PaperLib.InformationTheory.Renyi.ShannonStamLieb

import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Supercritical and Min-Entropy Rényi Entropy Power Inequalities

Unconditional Euclidean Rényi entropy power inequalities on any finite-dimensional real inner
product space `E` across the supercritical and min-entropy orders $\alpha \in [1, \infty]$
(Bobkov–Chistyakov 2015, Ram–Sason 2016), together with the uniform-ball sharpness bound showing
that any universal constant at $\alpha = \infty$ satisfies $c \le 1 / 2 < 1$.

## Main declarations

- `renyiEPIConst`: explicit dimension-free and summand-count-free Bobkov–Chistyakov constant
  $c(1) = 1$, $c(\alpha) = e^{-1} \alpha^{1 / (\alpha - 1)}$ for $1 < \alpha < \infty$,
  $c(\infty) = e^{-1}$, and $c(\alpha) = 0$ for $\alpha < 1$, satisfying $c(\alpha) \ge e^{-1}$
  for $\alpha \ge 1$ and $c(\alpha) < 1$ for $\alpha > 1$.
- `exp_neg_one_le_renyiEPIConst`, `renyiEPIConst_pos`, `renyiEPIConst_lt_one`,
  `renyiEPIConst_le_one`: sharp range bounds on `renyiEPIConst`.
- `conv_withDensity_withDensity`: continuous binary convolution density formula.
- `diffRenyiEntropyPowerMeasure_ne_top_of_one_lt`: finiteness $N_\alpha(\mu) < \infty$ for every
  Borel probability measure $\mu$ on `E` and every order $\alpha > 1$.
- `renyiEPIConst_mul_sum_le_piMeasureConv`, `renyiEPIConst_mul_sum_le_of_iIndepFun`:
  unconditional Rényi entropy power inequality
  $c(\alpha) \sum_{i \in \iota} N_\alpha(\mu_i) \le N_\alpha(\mathrm{piMeasureConv}\,\mu)$ for all
  $\alpha \in [1, \infty]$.
- `closedUnitBallUniformMeasure`,
  `isProbabilityMeasure_closedUnitBallUniformMeasure`,
  `diffRenyiEntropyPowerMeasure_top_closedUnitBallUniformMeasure`,
  `diffRenyiEntropyPowerMeasure_top_conv_closedUnitBallUniformMeasure`,
  `exists_probMeasure_conv_diffRenyiEntropyPowerMeasure_top_eq_self`,
  `le_one_half_of_forall_mul_add_diffRenyiEntropyPowerMeasure_top_le_conv`: uniform probability
  measure on the closed unit ball on any nonzero finite-dimensional inner product space `E`, exact
  min-entropy self-convolution invariance $N_\infty(\mu_0 \mathbin{\ast} \mu_0) = N_\infty(\mu_0)$,
  and universal constant upper bound $c \le 1 / 2 < 1$.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped Convolution ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

/-! ### The Bobkov–Chistyakov Rényi Entropy Power Inequality Constant -/

section RenyiEPIConst

/-- Explicit dimension-free and summand-count-free **Bobkov–Chistyakov Rényi entropy power
inequality constant** for orders $\alpha \in [1, \infty]$:
$$c(\alpha) = \begin{cases}
  0, & \alpha < 1, \\
  1, & \alpha = 1, \\
  e^{-1} \alpha^{\frac{1}{\alpha - 1}}, & 1 < \alpha < \infty, \\
  e^{-1}, & \alpha = \infty.
\end{cases}$$ -/
def renyiEPIConst (α : ℝ≥0∞) : ℝ :=
  if α < 1 then 0
  else if α = 1 then 1
  else if α = ⊤ then (Real.exp 1)⁻¹
  else α.toReal ^ (1 / (α.toReal - 1)) / Real.exp 1

/-- Unfolding lemma for `renyiEPIConst`. -/
theorem renyiEPIConst_def (α : ℝ≥0∞) :
    renyiEPIConst α =
      if α < 1 then 0
      else if α = 1 then 1
      else if α = ⊤ then (Real.exp 1)⁻¹
      else α.toReal ^ (1 / (α.toReal - 1)) / Real.exp 1 := rfl

@[simp]
theorem renyiEPIConst_of_lt_one {α : ℝ≥0∞} (hα : α < 1) :
    renyiEPIConst α = 0 := by
  simp [renyiEPIConst_def, hα]

@[simp]
theorem renyiEPIConst_one : renyiEPIConst 1 = 1 := by
  simp [renyiEPIConst_def]

@[simp]
theorem renyiEPIConst_top : renyiEPIConst ⊤ = (Real.exp 1)⁻¹ := by
  simp [renyiEPIConst_def]

theorem renyiEPIConst_of_one_lt_of_ne_top {α : ℝ≥0∞} (h1 : 1 < α) (htop : α ≠ ⊤) :
    renyiEPIConst α = α.toReal ^ (1 / (α.toReal - 1)) / Real.exp 1 := by
  have hnot_lt : ¬ α < 1 := not_lt.mpr h1.le
  have hne1 : α ≠ 1 := h1.ne'
  simp [renyiEPIConst_def, hnot_lt, hne1, htop]

/-- Universal lower bound $e^{-1} \le c(\alpha)$ for every $\alpha \in [1, \infty]$. -/
theorem exp_neg_one_le_renyiEPIConst {α : ℝ≥0∞} (hα : 1 ≤ α) :
    (Real.exp 1)⁻¹ ≤ renyiEPIConst α := by
  rcases eq_or_lt_of_le hα with rfl | h1
  · rw [renyiEPIConst_one]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
  · by_cases htop : α = ⊤
    · subst htop; simp
    · rw [renyiEPIConst_of_one_lt_of_ne_top h1 htop, ← one_div]
      have ha1 : 1 < α.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr h1
      refine div_le_div_of_nonneg_right ?_ (Real.exp_pos 1).le
      exact Real.one_le_rpow ha1.le (div_nonneg zero_le_one (sub_pos.mpr ha1).le)

/-- Strict positivity $0 < c(\alpha)$ for every $\alpha \in [1, \infty]$. -/
theorem renyiEPIConst_pos {α : ℝ≥0∞} (hα : 1 ≤ α) :
    0 < renyiEPIConst α :=
  (inv_pos.mpr (Real.exp_pos 1)).trans_le (exp_neg_one_le_renyiEPIConst hα)

/-- Nonnegativity $0 \le c(\alpha)$ for all $\alpha \in [0, \infty]$. -/
theorem renyiEPIConst_nonneg (α : ℝ≥0∞) : 0 ≤ renyiEPIConst α := by
  by_cases hα : α < 1
  · simp [hα]
  · exact (renyiEPIConst_pos (not_lt.mp hα)).le

/-- Strict sub-unity $c(\alpha) < 1$ for every $\alpha \in (1, \infty]$. -/
theorem renyiEPIConst_lt_one {α : ℝ≥0∞} (hα : 1 < α) :
    renyiEPIConst α < 1 := by
  by_cases htop : α = ⊤
  · subst htop
    rw [renyiEPIConst_top]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)
  · rw [renyiEPIConst_of_one_lt_of_ne_top hα htop, div_lt_one (Real.exp_pos 1)]
    have ha1 : 1 < α.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hα
    have hapos : 0 < α.toReal := zero_lt_one.trans ha1
    rw [Real.rpow_def_of_pos hapos, Real.exp_lt_exp, mul_one_div,
      div_lt_one (sub_pos.mpr ha1)]
    exact Real.log_lt_sub_one_of_pos hapos ha1.ne'

/-- Upper bound $c(\alpha) \le 1$ for all $\alpha \in [0, \infty]$. -/
theorem renyiEPIConst_le_one (α : ℝ≥0∞) : renyiEPIConst α ≤ 1 := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · simp [hlt]
  · simp
  · exact (renyiEPIConst_lt_one hgt).le

end RenyiEPIConst

/-! ### Supercritical and Min-Entropy Rényi Entropy Power Inequality ($\alpha \in [1, \infty]$) -/

section SupercriticalEPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Elementary convexity bound $e^{-t} \le (1 - t)^{1 - t}$ for $t < 1$, used to bound
Beckner's sharp Young constant in the Bobkov–Chistyakov weight-optimization step. -/
private lemma exp_neg_le_one_sub_rpow_one_sub {t : ℝ} (ht1 : t < 1) :
    Real.exp (-t) ≤ (1 - t) ^ (1 - t) := by
  have hpos : 0 < 1 - t := sub_pos.mpr ht1
  rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_right hlog hpos.le
  have hsimp : ((1 - t)⁻¹ - 1) * (1 - t) = t := by field_simp [hpos.ne']; ring
  linarith

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.mul_rpow (hf a (Finset.mem_cons_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))]

private lemma ennreal_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hz : z ≤ 0) (hxy : x ≤ y) :
    y ^ z ≤ x ^ z := by
  rw [← neg_neg z, ENNReal.rpow_neg y, ENNReal.rpow_neg x]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxy (neg_nonneg.mpr hz))

/-- **Continuous binary convolution density formula**: convolving `volume.withDensity F₁` with
`volume.withDensity F₂` (when `SFinite (volume.withDensity F₂)`) gives
`volume.withDensity (fun z ↦ ∫⁻ u, F₁ u * F₂ (z - u))`. -/
theorem conv_withDensity_withDensity {F₁ F₂ : E → ℝ≥0∞} (hF₁ : Measurable F₁)
    (hF₂ : Measurable F₂) [SFinite (volume.withDensity F₂)] :
    (volume.withDensity F₁) ∗ (volume.withDensity F₂) =
      volume.withDensity fun z ↦ ∫⁻ u, F₁ u * F₂ (z - u) := by
  rw [conv_withDensity_left hF₁ (volume.withDensity F₂)]
  congr 1; ext z
  rw [lintegral_withDensity_eq_lintegral_mul volume hF₂ (g := fun y ↦ F₁ (z - y))
    (hF₁.comp (measurable_const.sub measurable_id))]
  dsimp only [Pi.mul_apply]
  rw [← lintegral_sub_left_eq_self (fun u ↦ F₂ u * F₁ (z - u)) z]
  congr 1; ext u; rw [sub_sub_cancel, mul_comm]

/-- For every Borel probability measure $\mu$ on `E` and every supercritical order $\alpha > 1$,
the Rényi entropy power $N_\alpha(\mu)$ is strictly finite ($N_\alpha(\mu) \ne \infty$). -/
theorem diffRenyiEntropyPowerMeasure_ne_top_of_one_lt {α : ℝ≥0∞} (hα : 1 < α) (μ : Measure E)
    [IsProbabilityMeasure μ] :
    diffRenyiEntropyPowerMeasure α μ ≠ ⊤ := by
  by_cases hd : Module.finrank ℝ E = 0
  · simp [diffRenyiEntropyPowerMeasure_def, hd]
  by_cases hac : μ ≪ volume
  · set F := μ.rnDeriv volume
    have hF_meas : Measurable F := μ.measurable_rnDeriv volume
    have hF_int : ∫⁻ x, F x = 1 := by
      have hw := Measure.withDensity_rnDeriv_eq μ volume hac
      have hu : (volume.withDensity F) univ = 1 := by rw [hw]; exact measure_univ
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    by_cases htop : α = ⊤
    · subst htop
      rw [diffRenyiEntropyPowerMeasure_top_of_ac hd hac]
      have hexp : -2 / (Module.finrank ℝ E : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) hd_pos
      intro heq
      rw [ENNReal.rpow_eq_top_iff] at heq
      rcases heq with ⟨hess0, _⟩ | ⟨_, hpos⟩
      · have hae0 : F =ᵐ[volume] 0 := by
          filter_upwards [ENNReal.ae_le_essSup F] with x hx
          exact nonpos_iff_eq_zero.mp (hx.trans_eq hess0)
        have h0 : ∫⁻ x, F x = 0 := by rw [lintegral_congr_ae hae0]; simp
        exact zero_ne_one (h0.symm.trans hF_int)
      · linarith
    · have h0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
      have h1 : α ≠ 1 := hα.ne'
      rw [diffRenyiEntropyPowerMeasure_of_ne_of_ac hd h0 h1 htop hac]
      have ha1 : 1 < α.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hα
      have hexp : 2 / ((Module.finrank ℝ E : ℝ) * (1 - α.toReal)) < 0 :=
        div_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg hd_pos (sub_neg.mpr ha1))
      intro heq
      rw [ENNReal.rpow_eq_top_iff] at heq
      rcases heq with ⟨hlint0, _⟩ | ⟨_, hpos⟩
      · have hae_rpow : ∀ᵐ x ∂volume, F x ^ α.toReal = 0 :=
          (lintegral_eq_zero_iff (hF_meas.pow_const α.toReal)).mp hlint0
        have hae0 : F =ᵐ[volume] 0 := by
          filter_upwards [hae_rpow] with x hx
          rcases ENNReal.rpow_eq_zero_iff.mp hx with ⟨hx0, _⟩ | ⟨_, hneg⟩
          · exact hx0
          · linarith
        have h0' : ∫⁻ x, F x = 0 := by rw [lintegral_congr_ae hae0]; simp
        exact zero_ne_one (h0'.symm.trans hF_int)
      · linarith
  · simp [diffRenyiEntropyPowerMeasure_of_not_ac α hac]

private lemma weight_div_sum_lt_one {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℝ}
    (hw_pos : ∀ i, 0 < w i) (i : Fin k) :
    w i / ∑ j, w j < 1 := by
  have hW_pos : 0 < ∑ j, w j :=
    Finset.sum_pos (fun j _ ↦ hw_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [div_lt_one hW_pos]
  let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hij : j ≠ i := by
    intro heq
    have hmod : (i.val + 1) % k = i.val := congrArg Fin.val heq
    have hlt : i.val + 1 < k ∨ i.val + 1 = k := by omega
    rcases hlt with h1 | h2
    · rw [Nat.mod_eq_of_lt h1] at hmod; omega
    · rw [h2, Nat.mod_self] at hmod; omega
  have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ ↦ (hw_pos l).le)
  rw [Finset.sum_pair hij.symm] at hle
  linarith [hw_pos j]

private lemma normalized_weights_props {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℝ}
    (hw_pos : ∀ i, 0 < w i) (W : ℝ) (hW : W = ∑ j, w j)
    (θ : Fin k → ℝ) (hθ : ∀ i, θ i = w i / W) :
    0 < W ∧ (∀ i, 0 < θ i) ∧ (∑ i, θ i = 1) ∧ (∀ i, θ i < 1) := by
  subst hW
  simp_rw [hθ]
  have hW_pos : 0 < ∑ j, w j :=
    Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨hW_pos, fun i ↦ div_pos (hw_pos i) hW_pos, ?_, weight_div_sum_lt_one hk hw_pos⟩
  rw [← Finset.sum_div]
  exact div_self hW_pos.ne'

private lemma becknerYoung_prod_bound_top (d : ℕ) {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℝ}
    (hw_pos : ∀ i, 0 < w i) :
    (∏ i, becknerYoungConst (1 / (1 - w i / ∑ j, w j))) ^ d *
        ∏ i, w i ^ (-(d : ℝ) * (w i / ∑ j, w j) / 2) ≤
      ((Real.exp 1)⁻¹ * ∑ j, w j) ^ (-(d : ℝ) / 2) := by
  set W : ℝ := ∑ j, w j
  set θ : Fin k → ℝ := fun i ↦ w i / W
  obtain ⟨hW_pos, hθ_pos, hθ_sum, hθ_lt_one⟩ :=
    normalized_weights_props hk hw_pos W rfl θ (fun _ ↦ rfl)
  set c : Fin k → ℝ := fun i ↦ 1 - θ i
  have hc_pos : ∀ i, 0 < c i := fun i ↦ sub_pos.mpr (hθ_lt_one i)
  have hc_lt_one : ∀ i, c i < 1 := fun i ↦ sub_lt_self 1 (hθ_pos i)
  set p : Fin k → ℝ := fun i ↦ 1 / c i
  have hp_gt_one : ∀ i, 1 < p i := fun i ↦ one_lt_one_div (hc_pos i) (hc_lt_one i)
  have hfactor : ∀ i, becknerYoungConst (p i) ^ d * w i ^ (-(d : ℝ) * θ i / 2) ≤
      (Real.exp (-θ i) * W ^ (θ i)) ^ (-(d : ℝ) / 2) := fun i ↦ by
    have hby : becknerYoungConst (p i) = Real.sqrt (θ i ^ θ i / c i ^ c i) := by
      have h1 : 1 - c i = θ i := by simp [c]
      simpa [p, h1] using becknerYoungConst_one_div (hc_pos i) (hc_lt_one i)
    have hθ_rpow_pos : 0 < θ i ^ θ i := Real.rpow_pos_of_pos (hθ_pos i) _
    have hc_rpow_pos : 0 < c i ^ c i := Real.rpow_pos_of_pos (hc_pos i) _
    have hw_decomp : w i = θ i * W := by simp [θ, div_mul_cancel₀ _ hW_pos.ne']
    have hbd_eq : becknerYoungConst (p i) ^ d * w i ^ (-(d : ℝ) * θ i / 2) =
        (c i ^ c i * W ^ θ i) ^ (-(d : ℝ) / 2) := by
      rw [hby, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d,
        ← Real.rpow_mul (div_pos hθ_rpow_pos hc_rpow_pos).le,
        show (1 / 2 : ℝ) * (d : ℝ) = -(-(d : ℝ) / 2) by ring,
        Real.rpow_neg (div_pos hθ_rpow_pos hc_rpow_pos).le,
        ← Real.inv_rpow (div_pos hθ_rpow_pos hc_rpow_pos).le, inv_div,
        Real.div_rpow hc_rpow_pos.le hθ_rpow_pos.le,
        hw_decomp, Real.mul_rpow (hθ_pos i).le hW_pos.le]
      have hexp2 : (θ i) ^ (-(d : ℝ) * θ i / 2) = (θ i ^ θ i) ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_mul (hθ_pos i).le]; congr 1; ring
      rw [hexp2, Real.mul_rpow hc_rpow_pos.le (Real.rpow_pos_of_pos hW_pos _).le,
        ← Real.rpow_mul hW_pos.le]
      have hne : (θ i ^ θ i) ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hθ_rpow_pos _).ne'
      have hexpW : W ^ (-(d : ℝ) * θ i / 2) = W ^ (θ i * (-(d : ℝ) / 2)) := by congr 1; ring
      rw [hexpW]
      field_simp [hne]
    rw [hbd_eq]
    have hexp_le : Real.exp (-θ i) * W ^ θ i ≤ c i ^ c i * W ^ θ i :=
      mul_le_mul_of_nonneg_right (exp_neg_le_one_sub_rpow_one_sub (hθ_lt_one i))
        (Real.rpow_pos_of_pos hW_pos _).le
    exact Real.rpow_le_rpow_of_nonpos
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hW_pos _))
      hexp_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) zero_le_two)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hprod_le : ∏ i, (becknerYoungConst (p i) ^ d * w i ^ (-(d : ℝ) * θ i / 2)) ≤
      ∏ i, (Real.exp (-θ i) * W ^ θ i) ^ (-(d : ℝ) / 2) := by
    gcongr
    · exact fun i _ ↦ mul_nonneg (pow_nonneg (becknerYoungConst_pos (hp_gt_one i)).le d)
        (Real.rpow_nonneg (hw_pos i).le _)
    · exact hfactor _
  refine hprod_le.trans_eq ?_
  rw [← finset_prod_rpow Finset.univ _ _ (fun i _ ↦ mul_nonneg (Real.exp_nonneg _)
    (Real.rpow_nonneg hW_pos.le _))]
  congr 1
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hW_prod : ∏ i : Fin k, W ^ θ i = W := by
    have h : ∀ s : Finset (Fin k), ∏ i ∈ s, W ^ θ i = W ^ (∑ i ∈ s, θ i) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, Real.rpow_add hW_pos, ih]
    rw [h Finset.univ, hθ_sum, Real.rpow_one]
  have hsum_neg : ∑ i : Fin k, -θ i = -1 := by rw [Finset.sum_neg_distrib, hθ_sum]
  rw [hsum_neg, Real.exp_neg, hW_prod]

/-- Core min-entropy ($\alpha = \infty$) Rényi entropy power inequality for $k \ge 2$ probability
measures with strictly positive min-entropy powers. -/
private lemma renyiEPIConst_top_mul_sum_le_piMeasureConv_fin_pos
    (hd : Module.finrank ℝ E ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (ν : Fin k → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (hpos : ∀ i, 0 < diffRenyiEntropyPowerMeasure ⊤ (ν i)) :
    ENNReal.ofReal (renyiEPIConst ⊤) * ∑ i, diffRenyiEntropyPowerMeasure ⊤ (ν i) ≤
      diffRenyiEntropyPowerMeasure ⊤ (piMeasureConv ν) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hac : ∀ i, ν i ≪ volume := fun i ↦ by
    by_contra hnot
    exact (hpos i).ne' (diffRenyiEntropyPowerMeasure_of_not_ac ⊤ hnot)
  set f : Fin k → E → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal (((ν i).rnDeriv volume x).toReal)
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦
    ((ν i).measurable_rnDeriv volume).ennreal_toReal.ennreal_ofReal
  have hf_ae : ∀ i, f i =ᵐ[volume] (ν i).rnDeriv volume := fun i ↦ by
    filter_upwards [(ν i).rnDeriv_lt_top volume] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hν_eq : ∀ i, ν i = volume.withDensity (f i) := fun i ↦ by
    rw [withDensity_congr_ae (hf_ae i), Measure.withDensity_rnDeriv_eq (ν i) volume (hac i)]
  have hf_int : ∀ i, ∫⁻ x, f i x = 1 := fun i ↦ by
    have hu : (volume.withDensity (f i)) univ = 1 := by rw [← hν_eq i]; exact measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  set w : Fin k → ℝ := fun i ↦ (diffRenyiEntropyPowerMeasure ⊤ (ν i)).toReal
  have hw_top : ∀ i, diffRenyiEntropyPowerMeasure ⊤ (ν i) ≠ ⊤ := fun i ↦
    diffRenyiEntropyPowerMeasure_ne_top_of_one_lt (by simp) (ν i)
  have hw_pos : ∀ i, 0 < w i := fun i ↦ ENNReal.toReal_pos (hpos i).ne' (hw_top i)
  have hw_ofReal : ∀ i, ENNReal.ofReal (w i) = diffRenyiEntropyPowerMeasure ⊤ (ν i) := fun i ↦
    ENNReal.ofReal_toReal (hw_top i)
  set W : ℝ := ∑ i, w i
  set θ : Fin k → ℝ := fun i ↦ w i / W
  obtain ⟨hW_pos, hθ_pos, hθ_sum, hθ_lt_one⟩ :=
    normalized_weights_props hk hw_pos W rfl θ (fun _ ↦ rfl)
  set c : Fin k → ℝ := fun i ↦ 1 - θ i
  set p : Fin k → ℝ := fun i ↦ 1 / c i
  have hp_gt_one : ∀ i, 1 < p i := fun i ↦
    one_lt_one_div (sub_pos.mpr (hθ_lt_one i)) (sub_lt_self 1 (hθ_pos i))
  have hp_sum : ∑ i, (1 / p i) = (k : ℝ) - 1 := by
    have h1 : ∀ i, 1 / p i = 1 - θ i := fun i ↦ one_div_one_div (c i)
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hθ_sum]
  have hM_eq : ∀ i, essSup (f i) volume = ENNReal.ofReal (w i ^ (-(d : ℝ) / 2)) := fun i ↦ by
    have htop_eq := diffRenyiEntropyPowerMeasure_top_of_ac hd (hac i)
    rw [← essSup_congr_ae (hf_ae i), ← hw_ofReal i] at htop_eq
    have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ (-(d : ℝ) / 2)) htop_eq
    rw [← ENNReal.rpow_mul,
      show (-2 / (d : ℝ)) * (-(d : ℝ) / 2) = 1 by field_simp [hd_pos.ne'],
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (hw_pos i)] at hpow
    exact hpow.symm
  have hLp_bound : ∀ i, (∫⁻ x, f i x ^ p i) ^ (1 / p i) ≤
      ENNReal.ofReal (w i ^ (-(d : ℝ) * θ i / 2)) := fun i ↦ by
    set M := essSup (f i) volume
    have hp_sub_pos : 0 < p i - 1 := sub_pos.mpr (hp_gt_one i)
    have hae : ∀ᵐ x ∂volume, f i x ^ p i ≤ f i x * M ^ (p i - 1) := by
      filter_upwards [ENNReal.ae_le_essSup (f i)] with x hx
      calc f i x ^ p i
          = f i x ^ ((1 : ℝ) + (p i - 1)) := by congr 1; ring
        _ = f i x * f i x ^ (p i - 1) := by
            rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp_sub_pos.le, ENNReal.rpow_one]
        _ ≤ f i x * M ^ (p i - 1) := by gcongr
    have hlint : ∫⁻ x, f i x ^ p i ≤ M ^ (p i - 1) := by
      calc ∫⁻ x, f i x ^ p i ≤ ∫⁻ x, f i x * M ^ (p i - 1) := lintegral_mono_ae hae
        _ = (∫⁻ x, f i x) * M ^ (p i - 1) := lintegral_mul_const _ (hf_meas i)
        _ = M ^ (p i - 1) := by rw [hf_int i, one_mul]
    have hp_inv_nn : 0 ≤ 1 / p i := div_nonneg zero_le_one (zero_lt_one.trans (hp_gt_one i)).le
    calc (∫⁻ x, f i x ^ p i) ^ (1 / p i)
        ≤ (M ^ (p i - 1)) ^ (1 / p i) := ENNReal.rpow_le_rpow hlint hp_inv_nn
      _ = M ^ (θ i) := by
          rw [← ENNReal.rpow_mul]
          congr 1
          have hp_ne : p i ≠ 0 := (zero_lt_one.trans (hp_gt_one i)).ne'
          have hci : 1 / p i = 1 - θ i := one_div_one_div (c i)
          calc (p i - 1) * (1 / p i) = 1 - 1 / p i := by field_simp [hp_ne]
            _ = θ i := by linarith [hci]
      _ = ENNReal.ofReal (w i ^ (-(d : ℝ) * θ i / 2)) := by
          dsimp only [M]
          rw [hM_eq i, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hw_pos i) _),
            ← Real.rpow_mul (hw_pos i).le]
          congr 2; ring
  have hprod_bound : (∏ i, becknerYoungConst (p i)) ^ d * ∏ i, w i ^ (-(d : ℝ) * θ i / 2) ≤
      ((Real.exp 1)⁻¹ * W) ^ (-(d : ℝ) / 2) :=
    becknerYoung_prod_bound_top d hk hw_pos
  have hconv_eq : piMeasureConv ν = volume.withDensity (MeasureTheory.iteratedConv volume f) := by
    have hν_fun : ν = fun i ↦ volume.withDensity (f i) := funext hν_eq
    have : ∀ i, SigmaFinite (volume.withDensity (f i)) := fun i ↦ by
      rw [← hν_eq i]; infer_instance
    rw [hν_fun]
    exact piMeasureConv_withDensity_eq_iteratedConv (ν := volume) (by omega) hf_meas
  have hG_meas : Measurable (MeasureTheory.iteratedConv volume f) :=
    Measurable.iteratedConv (μ := volume) hf_meas
  have hpt : ∀ z : E, MeasureTheory.iteratedConv volume f z ≤
      ENNReal.ofReal (((Real.exp 1)⁻¹ * W) ^ (-(d : ℝ) / 2)) := fun z ↦ by
    calc MeasureTheory.iteratedConv volume f z
        ≤ ENNReal.ofReal ((∏ i, becknerYoungConst (p i)) ^ d) *
            ∏ i, (∫⁻ x, f i x ^ p i) ^ (1 / p i) :=
          iteratedConv_le_becknerYoungConst (μ := volume) hk hp_gt_one hp_sum hf_meas z
      _ ≤ ENNReal.ofReal ((∏ i, becknerYoungConst (p i)) ^ d) *
            ∏ i, ENNReal.ofReal (w i ^ (-(d : ℝ) * θ i / 2)) := by
          gcongr; exact hLp_bound _
      _ = ENNReal.ofReal ((∏ i, becknerYoungConst (p i)) ^ d *
            ∏ i, w i ^ (-(d : ℝ) * θ i / 2)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hw_pos i).le _),
            ← ENNReal.ofReal_mul (pow_nonneg (Finset.prod_nonneg fun i _ ↦
              (becknerYoungConst_pos (hp_gt_one i)).le) d)]
      _ ≤ ENNReal.ofReal (((Real.exp 1)⁻¹ * W) ^ (-(d : ℝ) / 2)) :=
          ENNReal.ofReal_le_ofReal hprod_bound
  have hac_conv : piMeasureConv ν ≪ volume := hconv_eq ▸ withDensity_absolutelyContinuous _ _
  have hrn_conv : (piMeasureConv ν).rnDeriv volume =ᵐ[volume]
      MeasureTheory.iteratedConv volume f :=
    hconv_eq ▸ Measure.rnDeriv_withDensity volume hG_meas
  have hess_le : essSup ((piMeasureConv ν).rnDeriv volume) volume ≤
      ENNReal.ofReal (((Real.exp 1)⁻¹ * W) ^ (-(d : ℝ) / 2)) := by
    rw [essSup_congr_ae hrn_conv]
    exact essSup_le_of_ae_le _ (ae_of_all _ hpt)
  rw [diffRenyiEntropyPowerMeasure_top_of_ac hd hac_conv]
  have hcW_pos : 0 < (Real.exp 1)⁻¹ * W := mul_pos (inv_pos.mpr (Real.exp_pos 1)) hW_pos
  have hrpow_le := ennreal_rpow_le_rpow_of_nonpos
    (show -2 / (d : ℝ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le) hess_le
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hcW_pos _), ← Real.rpow_mul hcW_pos.le,
    show (-(d : ℝ) / 2) * (-2 / (d : ℝ)) = 1 by field_simp [hd_pos.ne'],
    Real.rpow_one] at hrpow_le
  refine le_trans ?_ hrpow_le
  rw [renyiEPIConst_top, ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos 1).le),
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hw_pos i).le)]
  simp_rw [hw_ofReal]
  exact le_rfl

private lemma holderConjugate_div_sub_one_props {r : ℝ} (hr : 1 < r)
    (r' : ℝ) (hr'_def : r' = r / (r - 1)) :
    0 < r ∧ 0 < r - 1 ∧ 1 < r' ∧ 0 < r' ∧ r.HolderConjugate r' := by
  subst hr'_def
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr
  have hr' : 1 < r / (r - 1) := (one_lt_div hr_sub_pos).mpr (by linarith)
  refine ⟨hr_pos, hr_sub_pos, hr', zero_lt_one.trans hr', Real.holderConjugate_iff.mpr ⟨hr, ?_⟩⟩
  field_simp [hr_sub_pos.ne', hr_pos.ne']
  ring

private lemma lintegral_rpow_le_of_holder_one_lt {f : E → ℝ≥0∞} (hf_meas : Measurable f)
    (hf_int : ∫⁻ x, f x = 1) {r θ : ℝ} (hr : 1 < r) (hθ_pos : 0 < θ) (hθ_lt_one : θ < 1) :
    (∫⁻ x, f x ^ (1 / (1 - θ / (r / (r - 1))))) ^
        (1 / (1 / (1 - θ / (r / (r - 1))))) ≤
      (∫⁻ x, f x ^ r) ^ (θ / r) := by
  set r' : ℝ := r / (r - 1)
  obtain ⟨hr_pos, hr_sub_pos, hr', hr'_pos, hrr'⟩ := holderConjugate_div_sub_one_props hr r' rfl
  set t : ℝ := θ / r'
  have ht_pos : 0 < t := div_pos hθ_pos hr'_pos
  have ht_lt_one : t < 1 := (div_lt_one hr'_pos).mpr (hθ_lt_one.trans hr')
  set c : ℝ := 1 - t
  have hc_pos : 0 < c := sub_pos.mpr ht_lt_one
  have hc_lt_one : c < 1 := sub_lt_self 1 ht_pos
  set p : ℝ := 1 / c
  have hp_gt_one : 1 < p := one_lt_one_div hc_pos hc_lt_one
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt_one
  set β : ℝ := p * θ / r
  have hβ_pos : 0 < β := div_pos (mul_pos hp_pos hθ_pos) hr_pos
  have hpi_eq : p * c = 1 := one_div_mul_cancel hc_pos.ne'
  have hcr : c * r = r - θ * (r - 1) := by
    dsimp only [c, t, r']; field_simp [hr_pos.ne', hr_sub_pos.ne']
  have hrel_mul : p * θ * (r - 1) = (p - 1) * r := by
    have h1_mul : p * (c * r) = r := by rw [← mul_assoc, hpi_eq, one_mul]
    rw [hcr] at h1_mul; linarith
  have hβ_eq : β = (p - 1) / (r - 1) := by
    dsimp only [β]
    rw [div_eq_div_iff hr_pos.ne' hr_sub_pos.ne']
    exact hrel_mul
  have hβ_lt_one : β < 1 := by
    rw [hβ_eq, div_lt_one hr_sub_pos]
    have hconj := hrr'.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at hconj
    have ht_lt_inv : t < 1 / r' := div_lt_div_of_pos_right hθ_lt_one hr'_pos
    have hc_gt : 1 / r < c := by dsimp only [c]; linarith
    have hrc_gt : 1 < c * r := (div_lt_iff₀ hr_pos).mp hc_gt
    have hp_lt_r : p < r := (div_lt_iff₀ hc_pos).mpr (by linarith)
    linarith
  set αi : ℝ := 1 - β
  have hαi_pos : 0 < αi := sub_pos.mpr hβ_lt_one
  set u : ℝ := 1 / αi
  set v : ℝ := 1 / β
  have hu_gt_one : 1 < u := one_lt_one_div hαi_pos (sub_lt_self 1 hβ_pos)
  have huv : u.HolderConjugate v := Real.holderConjugate_iff.mpr ⟨hu_gt_one, by
    dsimp only [u, v, αi]; field_simp [hαi_pos.ne', hβ_pos.ne']; ring⟩
  have hsplit : ∀ x, f x ^ p = f x ^ αi * f x ^ (β * r) := fun x ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hαi_pos.le (mul_pos hβ_pos hr_pos).le]
    congr 1
    rw [show αi = 1 - β from rfl, hβ_eq]
    field_simp [hr_sub_pos.ne']; ring
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume huv
    (f := fun x ↦ f x ^ αi) (g := fun x ↦ f x ^ (β * r))
    (hf_meas.pow_const αi).aemeasurable (hf_meas.pow_const (β * r)).aemeasurable
  have hsimp1 : ∀ x, (f x ^ αi) ^ u = f x := fun x ↦ by
    rw [← ENNReal.rpow_mul, show αi * u = 1 from mul_one_div_cancel hαi_pos.ne', ENNReal.rpow_one]
  have hsimp2 : ∀ x, (f x ^ (β * r)) ^ v = f x ^ r := fun x ↦ by
    rw [← ENNReal.rpow_mul, show β * r * v = r by dsimp only [v]; field_simp [hβ_pos.ne']]
  simp_rw [Pi.mul_apply, ← hsplit, hsimp1, hsimp2,
    show 1 / u = αi from one_div_one_div αi,
    show 1 / v = β from one_div_one_div β,
    hf_int, ENNReal.one_rpow, one_mul] at hhol
  calc (∫⁻ x, f x ^ p) ^ (1 / p)
      ≤ ((∫⁻ x, f x ^ r) ^ β) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hhol (div_nonneg zero_le_one hp_pos.le)
    _ = (∫⁻ x, f x ^ r) ^ (θ / r) := by
        rw [← ENNReal.rpow_mul]; congr 1
        dsimp only [β]; field_simp [hp_pos.ne']

private lemma becknerYoung_prod_bound_finite {d : ℕ} (hd : 0 < (d : ℝ)) {α : ℝ≥0∞}
    (h1 : 1 < α) (htop : α ≠ ⊤) {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℝ} (hw_pos : ∀ i, 0 < w i) :
    (becknerYoungConst (α.toReal / (α.toReal - 1)) *
        ∏ i, becknerYoungConst (1 / (1 - (w i / ∑ j, w j) / (α.toReal / (α.toReal - 1))))) ^ d *
      ∏ i, w i ^ (-(d : ℝ) * ((w i / ∑ j, w j) / (α.toReal / (α.toReal - 1))) / 2) ≤
      (renyiEPIConst α * ∑ j, w j) ^ (-(d : ℝ) / (2 * (α.toReal / (α.toReal - 1)))) := by
  set r : ℝ := α.toReal
  have hr : 1 < r := by simpa [r] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr h1
  set r' : ℝ := r / (r - 1)
  obtain ⟨hr_pos, hr_sub_pos, hr', hr'_pos, hrr'⟩ := holderConjugate_div_sub_one_props hr r' rfl
  set W : ℝ := ∑ j, w j
  set θ : Fin k → ℝ := fun i ↦ w i / W
  obtain ⟨hW_pos, hθ_pos, hθ_sum, hθ_lt_one⟩ :=
    normalized_weights_props hk hw_pos W rfl θ (fun _ ↦ rfl)
  set t : Fin k → ℝ := fun i ↦ θ i / r'
  have ht_pos : ∀ i, 0 < t i := fun i ↦ div_pos (hθ_pos i) hr'_pos
  have ht_lt_one : ∀ i, t i < 1 := fun i ↦ (div_lt_one hr'_pos).mpr ((hθ_lt_one i).trans hr')
  have ht_sum : ∑ i, t i = 1 / r' := by simp only [t, ← Finset.sum_div, hθ_sum]
  set c : Fin k → ℝ := fun i ↦ 1 - t i
  have hc_pos : ∀ i, 0 < c i := fun i ↦ sub_pos.mpr (ht_lt_one i)
  have hc_lt_one : ∀ i, c i < 1 := fun i ↦ sub_lt_self 1 (ht_pos i)
  set p : Fin k → ℝ := fun i ↦ 1 / c i
  have hp_gt_one : ∀ i, 1 < p i := fun i ↦ one_lt_one_div (hc_pos i) (hc_lt_one i)
  have hfactor : ∀ i, becknerYoungConst (p i) ^ d * w i ^ (-(d : ℝ) * t i / 2) ≤
      ((1 / r') ^ t i / (Real.exp (-t i) * W ^ t i)) ^ ((d : ℝ) / 2) := fun i ↦ by
    have hby : becknerYoungConst (p i) = Real.sqrt (t i ^ t i / c i ^ c i) := by
      have h1_sub : 1 - c i = t i := by simp [c]
      simpa [p, h1_sub] using becknerYoungConst_one_div (hc_pos i) (hc_lt_one i)
    have ht_rpow_pos : 0 < t i ^ t i := Real.rpow_pos_of_pos (ht_pos i) _
    have hc_rpow_pos : 0 < c i ^ c i := Real.rpow_pos_of_pos (hc_pos i) _
    have hθ_rpow_pos : 0 < θ i ^ t i := Real.rpow_pos_of_pos (hθ_pos i) _
    have hr'_inv_pos : 0 < 1 / r' := one_div_pos.mpr hr'_pos
    have hw_decomp : w i = θ i * W := by simp [θ, div_mul_cancel₀ _ hW_pos.ne']
    have ht_decomp : t i ^ t i = θ i ^ t i * (1 / r') ^ t i := by
      rw [show t i ^ t i = (θ i * (1 / r')) ^ t i from
        congrArg (· ^ t i) (by simp [t, div_eq_mul_inv])]
      exact Real.mul_rpow (hθ_pos i).le hr'_inv_pos.le
    have hbd_eq : becknerYoungConst (p i) ^ d * w i ^ (-(d : ℝ) * t i / 2) =
        ((1 / r') ^ t i / (c i ^ c i * W ^ t i)) ^ ((d : ℝ) / 2) := by
      rw [hby, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d,
        ← Real.rpow_mul (div_pos ht_rpow_pos hc_rpow_pos).le,
        show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring,
        Real.div_rpow ht_rpow_pos.le hc_rpow_pos.le,
        ht_decomp, Real.mul_rpow hθ_rpow_pos.le (Real.rpow_pos_of_pos hr'_inv_pos _).le,
        hw_decomp, Real.mul_rpow (hθ_pos i).le hW_pos.le]
      have hθ_neg : θ i ^ (-(d : ℝ) * t i / 2) = ((θ i ^ t i) ^ ((d : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hθ_rpow_pos.le, ← Real.rpow_mul (hθ_pos i).le]; congr 1; ring
      have hW_neg : W ^ (-(d : ℝ) * t i / 2) = ((W ^ t i) ^ ((d : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg (Real.rpow_pos_of_pos hW_pos _).le, ← Real.rpow_mul hW_pos.le]
        congr 1; ring
      rw [hθ_neg, hW_neg,
        Real.div_rpow (Real.rpow_pos_of_pos hr'_inv_pos _).le
          (mul_pos hc_rpow_pos (Real.rpow_pos_of_pos hW_pos _)).le,
        Real.mul_rpow hc_rpow_pos.le (Real.rpow_pos_of_pos hW_pos _).le]
      have hne1 : (θ i ^ t i) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hθ_rpow_pos _).ne'
      have hne2 : (c i ^ c i) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc_rpow_pos _).ne'
      have hne3 : (W ^ t i) ^ ((d : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hW_pos _) _).ne'
      field_simp [hne1, hne2, hne3]
    rw [hbd_eq]
    refine Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hr'_inv_pos.le _)
      (mul_nonneg hc_rpow_pos.le (Real.rpow_nonneg hW_pos.le _))) ?_ (div_nonneg hd.le zero_le_two)
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hr'_inv_pos.le _)
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hW_pos _))
      (mul_le_mul_of_nonneg_right (exp_neg_le_one_sub_rpow_one_sub (ht_lt_one i))
        (Real.rpow_pos_of_pos hW_pos _).le)
  rw [mul_pow, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hr'_inv_pos : 0 < 1 / r' := one_div_pos.mpr hr'_pos
  have hr'_inv_lt_one : 1 / r' < 1 := (div_lt_one hr'_pos).mpr hr'
  have hby_r' : becknerYoungConst r' ^ d =
      ((1 / r) ^ (1 / r) / (1 / r') ^ (1 / r')) ^ ((d : ℝ) / 2) := by
    have hconj := hrr'.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at hconj
    have hsub : 1 - 1 / r' = 1 / r := by linarith
    have h1_by : becknerYoungConst r' = Real.sqrt ((1 / r) ^ (1 / r) / (1 / r') ^ (1 / r')) := by
      have h := becknerYoungConst_one_div hr'_inv_pos hr'_inv_lt_one
      rwa [one_div_one_div, hsub] at h
    rw [h1_by, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d,
      ← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hr_pos) _)
        (Real.rpow_pos_of_pos hr'_inv_pos _)).le]
    congr 1; ring
  have hprod_le : ∏ i, (becknerYoungConst (p i) ^ d * w i ^ (-(d : ℝ) * t i / 2)) ≤
      ∏ i, ((1 / r') ^ t i / (Real.exp (-t i) * W ^ t i)) ^ ((d : ℝ) / 2) := by
    gcongr
    · exact fun i _ ↦ mul_nonneg (pow_nonneg (becknerYoungConst_pos (hp_gt_one i)).le d)
        (Real.rpow_nonneg (hw_pos i).le _)
    · exact hfactor _
  refine (mul_le_mul_of_nonneg_left hprod_le
    (pow_nonneg (becknerYoungConst_pos hr').le d)).trans_eq ?_
  rw [hby_r', ← finset_prod_rpow Finset.univ _ _ (fun i _ ↦ div_nonneg
    (Real.rpow_nonneg hr'_inv_pos.le _)
    (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hW_pos.le _))),
    ← Real.mul_rpow (div_nonneg (Real.rpow_nonneg (one_div_pos.mpr hr_pos).le _)
      (Real.rpow_nonneg hr'_inv_pos.le _))
      (Finset.prod_nonneg fun i _ ↦ div_nonneg (Real.rpow_nonneg hr'_inv_pos.le _)
        (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hW_pos.le _)))]
  have hrpow_sum : ∀ {base : ℝ}, 0 < base → ∏ i : Fin k, base ^ t i = base ^ (1 / r') := by
    intro base hbase
    have h : ∀ s : Finset (Fin k), ∏ i ∈ s, base ^ t i = base ^ (∑ i ∈ s, t i) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, Real.rpow_add hbase, ih]
    rw [h Finset.univ, ht_sum]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hrpow_sum hr'_inv_pos,
    hrpow_sum hW_pos, ← Real.exp_sum, Finset.sum_neg_distrib, ht_sum]
  have hcancel_r' : ((1 / r) ^ (1 / r) / (1 / r') ^ (1 / r')) *
      ((1 / r') ^ (1 / r') / (Real.exp (-(1 / r')) * W ^ (1 / r'))) =
      (1 / r) ^ (1 / r) / (Real.exp (-(1 / r')) * W ^ (1 / r')) := by
    have hne : (1 / r') ^ (1 / r') ≠ 0 := (Real.rpow_pos_of_pos hr'_inv_pos _).ne'
    have hne2 : Real.exp (-(1 / r')) * W ^ (1 / r') ≠ 0 :=
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hW_pos _)).ne'
    field_simp [hne, hne2]
  rw [hcancel_r', renyiEPIConst_of_one_lt_of_ne_top h1 htop]
  have hbase_eq : (1 / r) ^ (1 / r) / (Real.exp (-(1 / r')) * W ^ (1 / r')) =
      (r ^ (1 / (r - 1)) / Real.exp 1 * W) ^ (-(1 / r')) := by
    have hr_rpow : (1 / r) ^ (1 / r) = (r ^ (1 / (r - 1))) ^ (-(1 / r')) := by
      rw [one_div, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, ← Real.rpow_mul hr_pos.le]
      congr 1; dsimp only [r']; field_simp [hr_pos.ne', hr_sub_pos.ne']
    have hexp_rpow : (Real.exp (-(1 / r')))⁻¹ = ((Real.exp 1)⁻¹) ^ (-(1 / r')) := by
      rw [Real.inv_rpow (Real.exp_pos 1).le, ← Real.rpow_neg (Real.exp_pos 1).le, neg_neg,
        Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul, ← Real.exp_neg, neg_neg]
    have hW_rpow : (W ^ (1 / r'))⁻¹ = W ^ (-(1 / r')) := (Real.rpow_neg hW_pos.le (1 / r')).symm
    rw [div_eq_mul_inv, mul_inv, hr_rpow, hexp_rpow, hW_rpow, ← mul_assoc,
      ← Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (inv_nonneg.mpr (Real.exp_pos 1).le),
      ← Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hr_pos.le _)
        (inv_nonneg.mpr (Real.exp_pos 1).le)) hW_pos.le, ← div_eq_mul_inv]
  rw [hbase_eq, ← Real.rpow_mul (mul_nonneg (div_nonneg (Real.rpow_nonneg hr_pos.le _)
    (Real.exp_pos 1).le) hW_pos.le)]
  congr 1; ring

/-- Core finite supercritical ($1 < \alpha < \infty$) Rényi entropy power inequality for $k \ge 2$
probability measures with strictly positive order-$\alpha$ entropy powers. -/
private lemma renyiEPIConst_mul_sum_le_piMeasureConv_fin_pos
    (hd : Module.finrank ℝ E ≠ 0) {α : ℝ≥0∞} (h1 : 1 < α) (htop : α ≠ ⊤)
    {k : ℕ} (hk : 2 ≤ k) (ν : Fin k → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (hpos : ∀ i, 0 < diffRenyiEntropyPowerMeasure α (ν i)) :
    ENNReal.ofReal (renyiEPIConst α) * ∑ i, diffRenyiEntropyPowerMeasure α (ν i) ≤
      diffRenyiEntropyPowerMeasure α (piMeasureConv ν) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have h0 : α ≠ 0 := (zero_lt_one.trans h1).ne'
  set r : ℝ := α.toReal
  have hr : 1 < r := by simpa [r] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr h1
  set r' : ℝ := r / (r - 1)
  obtain ⟨hr_pos, hr_sub_pos, hr', hr'_pos, hrr'⟩ := holderConjugate_div_sub_one_props hr r' rfl
  have hac : ∀ i, ν i ≪ volume := fun i ↦ by
    by_contra hnot
    exact (hpos i).ne' (diffRenyiEntropyPowerMeasure_of_not_ac α hnot)
  set f : Fin k → E → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal (((ν i).rnDeriv volume x).toReal)
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦
    ((ν i).measurable_rnDeriv volume).ennreal_toReal.ennreal_ofReal
  have hf_ae : ∀ i, f i =ᵐ[volume] (ν i).rnDeriv volume := fun i ↦ by
    filter_upwards [(ν i).rnDeriv_lt_top volume] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hν_eq : ∀ i, ν i = volume.withDensity (f i) := fun i ↦ by
    rw [withDensity_congr_ae (hf_ae i), Measure.withDensity_rnDeriv_eq (ν i) volume (hac i)]
  have hf_int : ∀ i, ∫⁻ x, f i x = 1 := fun i ↦ by
    have hu : (volume.withDensity (f i)) univ = 1 := by rw [← hν_eq i]; exact measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  set w : Fin k → ℝ := fun i ↦ (diffRenyiEntropyPowerMeasure α (ν i)).toReal
  have hw_top : ∀ i, diffRenyiEntropyPowerMeasure α (ν i) ≠ ⊤ := fun i ↦
    diffRenyiEntropyPowerMeasure_ne_top_of_one_lt h1 (ν i)
  have hw_pos : ∀ i, 0 < w i := fun i ↦ ENNReal.toReal_pos (hpos i).ne' (hw_top i)
  have hw_ofReal : ∀ i, ENNReal.ofReal (w i) = diffRenyiEntropyPowerMeasure α (ν i) := fun i ↦
    ENNReal.ofReal_toReal (hw_top i)
  set W : ℝ := ∑ i, w i
  set θ : Fin k → ℝ := fun i ↦ w i / W
  obtain ⟨hW_pos, hθ_pos, hθ_sum, hθ_lt_one⟩ :=
    normalized_weights_props hk hw_pos W rfl θ (fun _ ↦ rfl)
  set t : Fin k → ℝ := fun i ↦ θ i / r'
  have ht_pos : ∀ i, 0 < t i := fun i ↦ div_pos (hθ_pos i) hr'_pos
  have ht_lt_one : ∀ i, t i < 1 := fun i ↦ (div_lt_one hr'_pos).mpr ((hθ_lt_one i).trans hr')
  have ht_sum : ∑ i, t i = 1 / r' := by simp only [t, ← Finset.sum_div, hθ_sum]
  set p : Fin k → ℝ := fun i ↦ 1 / (1 - t i)
  have hp_gt_one : ∀ i, 1 < p i := fun i ↦
    one_lt_one_div (sub_pos.mpr (ht_lt_one i)) (sub_lt_self 1 (ht_pos i))
  have hp_sum : ∑ i, (1 / p i) = (k : ℝ) - 1 + 1 / r := by
    have h1_div : ∀ i, 1 / p i = 1 - t i := fun i ↦ one_div_one_div (1 - t i)
    simp_rw [h1_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ht_sum]
    have hconj := hrr'.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at hconj; linarith
  have hLr_eq : ∀ i, ∫⁻ x, f i x ^ r = ENNReal.ofReal (w i ^ ((d : ℝ) * (1 - r) / 2)) := fun i ↦ by
    have hne_eq := diffRenyiEntropyPowerMeasure_of_ne_of_ac hd h0 h1.ne' htop (hac i)
    have hlint_congr : ∫⁻ x, ((ν i).rnDeriv volume x) ^ r = ∫⁻ x, f i x ^ r :=
      lintegral_congr_ae ((hf_ae i).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hlint_congr, ← hw_ofReal i] at hne_eq
    have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ ((d : ℝ) * (1 - r) / 2)) hne_eq
    rw [← ENNReal.rpow_mul,
      show (2 / ((d : ℝ) * (1 - r))) * ((d : ℝ) * (1 - r) / 2) = 1 by
        field_simp [hd_pos.ne', (sub_neg.mpr hr).ne],
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (hw_pos i)] at hpow
    exact hpow.symm
  have hLp_bound : ∀ i, (∫⁻ x, f i x ^ p i) ^ (1 / p i) ≤
      ENNReal.ofReal (w i ^ (-(d : ℝ) * t i / 2)) := fun i ↦ by
    refine (lintegral_rpow_le_of_holder_one_lt (hf_meas i) (hf_int i) hr
      (hθ_pos i) (hθ_lt_one i)).trans_eq ?_
    rw [hLr_eq i, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hw_pos i) _),
      ← Real.rpow_mul (hw_pos i).le]
    congr 2; dsimp only [t, r']; field_simp [hr_pos.ne', hr_sub_pos.ne']; ring
  have hconst_bound : (becknerYoungConst r' * ∏ i, becknerYoungConst (p i)) ^ d *
      ∏ i, w i ^ (-(d : ℝ) * t i / 2) ≤
      (renyiEPIConst α * W) ^ (-(d : ℝ) / (2 * r')) :=
    becknerYoung_prod_bound_finite hd_pos h1 htop hk hw_pos
  have hconv_eq : piMeasureConv ν = volume.withDensity (MeasureTheory.iteratedConv volume f) := by
    have hν_fun : ν = fun i ↦ volume.withDensity (f i) := funext hν_eq
    have : ∀ i, SigmaFinite (volume.withDensity (f i)) := fun i ↦ by
      rw [← hν_eq i]; infer_instance
    rw [hν_fun]
    exact piMeasureConv_withDensity_eq_iteratedConv (ν := volume) (by omega) hf_meas
  have hG_meas : Measurable (MeasureTheory.iteratedConv volume f) :=
    Measurable.iteratedConv (μ := volume) hf_meas
  have hyoung : (∫⁻ z, MeasureTheory.iteratedConv volume f z ^ r) ^ (1 / r) ≤
      ENNReal.ofReal ((renyiEPIConst α * W) ^ (-(d : ℝ) / (2 * r'))) := by
    calc (∫⁻ z, MeasureTheory.iteratedConv volume f z ^ r) ^ (1 / r)
        ≤ ENNReal.ofReal ((becknerYoungConst r' * ∏ i, becknerYoungConst (p i)) ^ d) *
            ∏ i, (∫⁻ x, f i x ^ p i) ^ (1 / p i) :=
          lintegral_rpow_iteratedConv_le_becknerYoungConst (μ := volume) hk hp_gt_one hr hrr'
            hp_sum hf_meas
      _ ≤ ENNReal.ofReal ((becknerYoungConst r' * ∏ i, becknerYoungConst (p i)) ^ d) *
            ∏ i, ENNReal.ofReal (w i ^ (-(d : ℝ) * t i / 2)) := by
          gcongr; exact hLp_bound _
      _ = ENNReal.ofReal ((becknerYoungConst r' * ∏ i, becknerYoungConst (p i)) ^ d *
            ∏ i, w i ^ (-(d : ℝ) * t i / 2)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hw_pos i).le _),
            ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (becknerYoungConst_pos hr').le
              (Finset.prod_nonneg fun i _ ↦ (becknerYoungConst_pos (hp_gt_one i)).le)) d)]
      _ ≤ ENNReal.ofReal ((renyiEPIConst α * W) ^ (-(d : ℝ) / (2 * r'))) :=
          ENNReal.ofReal_le_ofReal hconst_bound
  have hac_conv : piMeasureConv ν ≪ volume := hconv_eq ▸ withDensity_absolutelyContinuous _ _
  have hrn_conv : (piMeasureConv ν).rnDeriv volume =ᵐ[volume]
      MeasureTheory.iteratedConv volume f :=
    hconv_eq ▸ Measure.rnDeriv_withDensity volume hG_meas
  have hlint_congr : ∫⁻ z, ((piMeasureConv ν).rnDeriv volume z) ^ r =
      ∫⁻ z, MeasureTheory.iteratedConv volume f z ^ r :=
    lintegral_congr_ae (hrn_conv.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [diffRenyiEntropyPowerMeasure_of_ne_of_ac hd h0 h1.ne' htop hac_conv, hlint_congr]
  have hcW_pos : 0 < renyiEPIConst α * W := mul_pos (renyiEPIConst_pos h1.le) hW_pos
  have hexp_neg : -2 * r' / (d : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le
  have hrpow_le := ennreal_rpow_le_rpow_of_nonpos hexp_neg hyoung
  rw [← ENNReal.rpow_mul,
    show (1 / r) * (-2 * r' / (d : ℝ)) = 2 / ((d : ℝ) * (1 - r)) by
      dsimp only [r']; field_simp [hr_pos.ne', hr_sub_pos.ne', hd_pos.ne', (sub_neg.mpr hr).ne]
      ring,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hcW_pos _),
    ← Real.rpow_mul hcW_pos.le,
    show (-(d : ℝ) / (2 * r')) * (-2 * r' / (d : ℝ)) = 1 by field_simp [hd_pos.ne', hr'_pos.ne'],
    Real.rpow_one] at hrpow_le
  refine le_trans ?_ hrpow_le
  rw [ENNReal.ofReal_mul (renyiEPIConst_nonneg α),
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hw_pos i).le)]
  simp_rw [hw_ofReal]
  exact le_rfl

/-- **Unconditional supercritical and min-entropy Rényi entropy power inequality**
(Bobkov–Chistyakov 2015, Ram–Sason 2016): for every finite family of Borel probability measures
$(\mu_i)_{i \in \iota}$ on `E` and every order $\alpha \in [1, \infty]$,
$$c(\alpha) \sum_{i \in \iota} N_\alpha(\mu_i) \le N_\alpha(\mathrm{piMeasureConv}\,\mu),$$
with $c(\alpha) = \mathrm{renyiEPIConst}(\alpha) \ge e^{-1}$ independent of $\dim_{\mathbb{R}} E$
and $|\iota|$. -/
theorem renyiEPIConst_mul_sum_le_piMeasureConv {ι : Type*} [Fintype ι] {α : ℝ≥0∞} (hα : 1 ≤ α)
    (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] :
    ENNReal.ofReal (renyiEPIConst α) * ∑ i, diffRenyiEntropyPowerMeasure α (μ i) ≤
      diffRenyiEntropyPowerMeasure α (piMeasureConv μ) := by
  rcases eq_or_lt_of_le hα with rfl | h1
  · simp only [renyiEPIConst_one, ENNReal.ofReal_one, one_mul]
    exact sum_diffRenyiEntropyPowerMeasure_one_le_piMeasureConv μ
  by_cases hd : Module.finrank ℝ E = 0
  · simp [diffRenyiEntropyPowerMeasure_def, hd]
  classical
  set S : Finset ι := Finset.univ.filter fun i ↦ 0 < diffRenyiEntropyPowerMeasure α (μ i)
  have hsum_eq : ∑ i, diffRenyiEntropyPowerMeasure α (μ i) =
      ∑ i ∈ S, diffRenyiEntropyPowerMeasure α (μ i) := by
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro i _ hiS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hiS
    exact hiS
  rw [hsum_eq]
  rcases Nat.lt_trichotomy S.card 1 with hcard0 | hcard1 | hcard2
  · rw [Nat.lt_one_iff, Finset.card_eq_zero] at hcard0
    simp [hcard0]
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
    rw [hi₀, Finset.sum_singleton]
    calc ENNReal.ofReal (renyiEPIConst α) * diffRenyiEntropyPowerMeasure α (μ i₀)
        ≤ 1 * diffRenyiEntropyPowerMeasure α (μ i₀) := by
          gcongr
          exact ENNReal.ofReal_le_one.mpr (renyiEPIConst_le_one α)
      _ = diffRenyiEntropyPowerMeasure α (μ i₀) := one_mul _
      _ ≤ diffRenyiEntropyPowerMeasure α (piMeasureConv μ) :=
          diffRenyiEntropyPowerMeasure_le_piMeasureConv (Or.inr h1.le) i₀
  · have hcompl := piMeasureConv_finset_compl S (μ := μ)
    have hmono : diffRenyiEntropyPowerMeasure α (piMeasureConv fun i : S ↦ μ i) ≤
        diffRenyiEntropyPowerMeasure α (piMeasureConv μ) := by
      rw [hcompl]
      exact diffRenyiEntropyPowerMeasure_le_conv_right (Or.inr h1.le) _ _
    let e : Fin S.card ≃ S := S.equivFin.symm
    have hequiv : piMeasureConv (fun j : Fin S.card ↦ μ (e j)) =
        piMeasureConv (fun i : S ↦ μ i) :=
      piMeasureConv_equiv e (μ := fun i : S ↦ μ i)
    have hsum_fin : ∑ j : Fin S.card, diffRenyiEntropyPowerMeasure α (μ (e j)) =
        ∑ i ∈ S, diffRenyiEntropyPowerMeasure α (μ i) := by
      rw [Fintype.sum_equiv e _ (fun x : S ↦ diffRenyiEntropyPowerMeasure α (μ x)) (fun _ ↦ rfl),
        Finset.sum_coe_sort S (fun i ↦ diffRenyiEntropyPowerMeasure α (μ i))]
    have hpos_fin : ∀ j : Fin S.card, 0 < diffRenyiEntropyPowerMeasure α (μ (e j)) := fun j ↦
      (Finset.mem_filter.mp (e j).prop).2
    rw [← hsum_fin]
    refine le_trans ?_ (hequiv ▸ hmono)
    by_cases htop : α = ⊤
    · subst htop
      exact renyiEPIConst_top_mul_sum_le_piMeasureConv_fin_pos hd hcard2 _ hpos_fin
    · exact renyiEPIConst_mul_sum_le_piMeasureConv_fin_pos hd h1 htop hcard2 _ hpos_fin

/-- **Mutually independent random-vector form of the supercritical and min-entropy Rényi entropy
power inequality**: for mutually independent `E`-valued random vectors $(X_i)_{i \in \iota}$ on a
probability space $(\Omega, P)$ and every order $\alpha \in [1, \infty]$,
$$c(\alpha) \sum_{i \in \iota} N_\alpha(P.\mathrm{map}\,(X_i)) \le
  N_\alpha\Bigl(P.\mathrm{map}\,\Bigl(\sum_{i \in \iota} X_i\Bigr)\Bigr).$$ -/
theorem renyiEPIConst_mul_sum_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {α : ℝ≥0∞} (hα : 1 ≤ α)
    {X : ι → Ω → E} (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) :
    ENNReal.ofReal (renyiEPIConst α) *
        ∑ i, diffRenyiEntropyPowerMeasure α (P.map (X i)) ≤
      diffRenyiEntropyPowerMeasure α (P.map fun ω ↦ ∑ i, X i ω) := by
  have hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (P.map (X i)) P :=
    fun i ↦ ⟨hX i, rfl⟩
  rw [(hasLaw_sum_of_iIndepFun hIndep hLaw).map_eq]
  exact renyiEPIConst_mul_sum_le_piMeasureConv hα _

variable (E) in
/-- The **uniform probability measure on the closed unit ball** $\overline{B}(0, 1) \subseteq E$
with density $\mathrm{vol}(\overline{B}(0, 1))^{-1} \mathbf{1}_{\overline{B}(0, 1)}$ with respect to
Lebesgue `volume`. -/
def closedUnitBallUniformMeasure : Measure E :=
  volume.withDensity ((Metric.closedBall (0 : E) 1).indicator fun _ ↦
    (volume (Metric.closedBall (0 : E) 1))⁻¹)

variable (E) in
theorem closedUnitBallUniformMeasure_def :
    closedUnitBallUniformMeasure E =
      volume.withDensity ((Metric.closedBall (0 : E) 1).indicator fun _ ↦
        (volume (Metric.closedBall (0 : E) 1))⁻¹) := rfl

private lemma volume_closedUnitBall_pos_and_ne_top :
    0 < volume (Metric.closedBall (0 : E) 1) ∧ volume (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
  ⟨(Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
    (measure_mono Metric.ball_subset_closedBall),
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne⟩

/-- `closedUnitBallUniformMeasure E` is a Borel probability measure on `E`. -/
theorem isProbabilityMeasure_closedUnitBallUniformMeasure :
    IsProbabilityMeasure (closedUnitBallUniformMeasure E) := by
  obtain ⟨hV_pos, hV_top⟩ := volume_closedUnitBall_pos_and_ne_top (E := E)
  refine ⟨?_⟩
  rw [closedUnitBallUniformMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_indicator Metric.isClosed_closedBall.measurableSet,
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.inv_mul_cancel hV_pos.ne' hV_top

/-- `IsProbabilityMeasure` instance for `closedUnitBallUniformMeasure E`. -/
instance instIsProbabilityMeasureClosedUnitBallUniformMeasure :
    IsProbabilityMeasure (closedUnitBallUniformMeasure E) :=
  isProbabilityMeasure_closedUnitBallUniformMeasure

/-- Exact min-entropy power of `closedUnitBallUniformMeasure E` on any nonzero finite-dimensional
real inner product space:
$N_\infty(\mu_0) = \mathrm{vol}(\overline{B}(0, 1))^{2 / \dim_{\mathbb{R}} E}$. -/
theorem diffRenyiEntropyPowerMeasure_top_closedUnitBallUniformMeasure
    (hd : Module.finrank ℝ E ≠ 0) :
    diffRenyiEntropyPowerMeasure ⊤ (closedUnitBallUniformMeasure E) =
      volume (Metric.closedBall (0 : E) 1) ^ (2 / (Module.finrank ℝ E : ℝ)) := by
  set B : Set E := Metric.closedBall (0 : E) 1
  set V : ℝ≥0∞ := volume B
  obtain ⟨hV_pos, _⟩ := volume_closedUnitBall_pos_and_ne_top (E := E)
  set f : E → ℝ≥0∞ := B.indicator fun _ ↦ V⁻¹
  have hf_meas : Measurable f := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hess_f : essSup f volume = V⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ B <;> simp [f, hx]
    · by_contra! hlt
      have hsub : B ⊆ {x : E | essSup f volume < f x} := fun x hx ↦ by simp [f, hx, hlt]
      exact hV_pos.ne' (measure_mono_null hsub meas_essSup_lt)
  have hac0 : closedUnitBallUniformMeasure E ≪ volume := by
    rw [closedUnitBallUniformMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hrn0 : (closedUnitBallUniformMeasure E).rnDeriv volume =ᵐ[volume] f := by
    rw [closedUnitBallUniformMeasure_def]; exact Measure.rnDeriv_withDensity volume hf_meas
  rw [diffRenyiEntropyPowerMeasure_top_of_ac hd hac0, essSup_congr_ae hrn0, hess_f,
    ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  congr 1; ring

/-- Strict positivity $0 < N_\infty(\mu_0)$ for `closedUnitBallUniformMeasure E` when
$\dim_{\mathbb{R}} E \ne 0$. -/
theorem diffRenyiEntropyPowerMeasure_top_closedUnitBallUniformMeasure_pos
    (hd : Module.finrank ℝ E ≠ 0) :
    0 < diffRenyiEntropyPowerMeasure ⊤ (closedUnitBallUniformMeasure E) := by
  obtain ⟨hV_pos, hV_top⟩ := volume_closedUnitBall_pos_and_ne_top (E := E)
  rw [diffRenyiEntropyPowerMeasure_top_closedUnitBallUniformMeasure hd]
  exact ENNReal.rpow_pos hV_pos hV_top

/-- Finiteness $N_\infty(\mu_0) \ne \top$ for `closedUnitBallUniformMeasure E` when
$\dim_{\mathbb{R}} E \ne 0$. -/
theorem diffRenyiEntropyPowerMeasure_top_closedUnitBallUniformMeasure_ne_top
    (hd : Module.finrank ℝ E ≠ 0) :
    diffRenyiEntropyPowerMeasure ⊤ (closedUnitBallUniformMeasure E) ≠ ⊤ := by
  obtain ⟨_, hV_top⟩ := volume_closedUnitBall_pos_and_ne_top (E := E)
  rw [diffRenyiEntropyPowerMeasure_top_closedUnitBallUniformMeasure hd]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hV_top

/-- **Exact self-convolution min-entropy power invariance on the closed unit ball**: for any nonzero
finite-dimensional real inner product space `E`, the uniform probability measure
$\mu_0 = \mathrm{closedUnitBallUniformMeasure}\,E$ satisfies
$$N_\infty(\mu_0 \mathbin{\ast} \mu_0) = N_\infty(\mu_0).$$ -/
theorem diffRenyiEntropyPowerMeasure_top_conv_closedUnitBallUniformMeasure
    (hd : Module.finrank ℝ E ≠ 0) :
    diffRenyiEntropyPowerMeasure ⊤
        (closedUnitBallUniformMeasure E ∗ closedUnitBallUniformMeasure E) =
      diffRenyiEntropyPowerMeasure ⊤ (closedUnitBallUniformMeasure E) := by
  set B : Set E := Metric.closedBall (0 : E) 1
  set V : ℝ≥0∞ := volume B
  obtain ⟨hV_pos, hV_top⟩ := volume_closedUnitBall_pos_and_ne_top (E := E)
  set f : E → ℝ≥0∞ := B.indicator fun _ ↦ V⁻¹
  have hf_meas : Measurable f := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hVinv_pos : 0 < V⁻¹ := ENNReal.inv_pos.mpr hV_top
  have hVinv_top : V⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hV_pos.ne'
  set μ₀ : Measure E := closedUnitBallUniformMeasure E
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  refine le_antisymm ?_ (diffRenyiEntropyPowerMeasure_le_conv_right (Or.inr le_top) μ₀ μ₀)
  set g : E → ℝ≥0∞ := fun z ↦ ∫⁻ y, f y * f (z - y)
  have hconv_eq : μ₀ ∗ μ₀ = volume.withDensity g := by
    rw [show μ₀ = volume.withDensity f from rfl]
    exact conv_withDensity_withDensity hf_meas hf_meas
  have hg_meas : Measurable g :=
    ((hf_meas.comp measurable_snd).mul
      (hf_meas.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
  have hac_conv : μ₀ ∗ μ₀ ≪ volume := hconv_eq ▸ withDensity_absolutelyContinuous _ _
  have hrn_conv : (μ₀ ∗ μ₀).rnDeriv volume =ᵐ[volume] g :=
    hconv_eq ▸ Measure.rnDeriv_withDensity volume hg_meas
  have hess_ge : V⁻¹ ≤ essSup g volume := by
    by_contra! hlt
    set m := (essSup g volume).toReal
    have hm_lt : m < V⁻¹.toReal :=
      (ENNReal.toReal_lt_toReal (lt_of_lt_of_le hlt hVinv_top.lt_top.le).ne hVinv_top).mpr hlt
    have hVinv_real_pos : 0 < V⁻¹.toReal := ENNReal.toReal_pos hVinv_pos.ne' hVinv_top
    have hcont : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ Module.finrank ℝ E * V⁻¹.toReal) 0 := by
      fun_prop
    have hm_lt' : m < (1 - (0 : ℝ)) ^ Module.finrank ℝ E * V⁻¹.toReal := by simpa using hm_lt
    have hev := hcont.eventually (lt_mem_nhds hm_lt')
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_gt : m < (1 - δ) ^ Module.finrank ℝ E * V⁻¹.toReal := by
      refine hball (y := δ) ?_
      rw [Real.dist_0_eq_abs, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hgz_ge : ∀ z ∈ Metric.closedBall (0 : E) δ,
        ENNReal.ofReal ((1 - δ) ^ Module.finrank ℝ E) * V⁻¹ ≤ g z := fun z hz ↦ by
      have hsub_ball : Metric.closedBall (0 : E) (1 - δ) ⊆ B :=
        Metric.closedBall_subset_closedBall (by linarith)
      have hzy : ∀ y ∈ Metric.closedBall (0 : E) (1 - δ), z - y ∈ B := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hz hy ⊢
        calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
          _ ≤ δ + (1 - δ) := add_le_add hz hy
          _ = 1 := by ring
      have hpt : ∀ y, (Metric.closedBall (0 : E) (1 - δ)).indicator (fun _ ↦ V⁻¹ * V⁻¹) y ≤
          f y * f (z - y) := fun y ↦ by
        by_cases hy : y ∈ Metric.closedBall (0 : E) (1 - δ)
        · simp [f, hy, hsub_ball hy, hzy y hy]
        · simp [hy]
      calc ENNReal.ofReal ((1 - δ) ^ Module.finrank ℝ E) * V⁻¹
          = V⁻¹ * V⁻¹ * (ENNReal.ofReal (|1 - δ| ^ Module.finrank ℝ E) * V) := by
              rw [abs_of_pos (sub_pos.mpr hδ_lt_one)]
              calc ENNReal.ofReal ((1 - δ) ^ Module.finrank ℝ E) * V⁻¹
                  = ENNReal.ofReal ((1 - δ) ^ Module.finrank ℝ E) * (V⁻¹ * (V⁻¹ * V)) := by
                      rw [ENNReal.inv_mul_cancel hV_pos.ne' hV_top, mul_one]
                _ = V⁻¹ * V⁻¹ * (ENNReal.ofReal ((1 - δ) ^ Module.finrank ℝ E) * V) := by ring
        _ = V⁻¹ * V⁻¹ * volume (Metric.closedBall (0 : E) (1 - δ)) := by
              have hsmul : Metric.closedBall (0 : E) (1 - δ) = (1 - δ) • B := by
                ext u
                rw [mem_smul_set_iff_inv_smul_mem₀ (sub_pos.mpr hδ_lt_one).ne']
                simp only [B, Metric.mem_closedBall, dist_zero_right, norm_smul,
                  Real.norm_eq_abs, abs_inv, abs_of_pos (sub_pos.mpr hδ_lt_one)]
                exact ⟨fun hu ↦ (inv_mul_le_iff₀ (sub_pos.mpr hδ_lt_one)).mpr (by linarith),
                  fun hu ↦ by
                    have := (inv_mul_le_iff₀ (sub_pos.mpr hδ_lt_one)).mp hu; linarith⟩
              rw [hsmul, Measure.addHaar_smul volume (1 - δ) B, abs_pow]
        _ = ∫⁻ y, (Metric.closedBall (0 : E) (1 - δ)).indicator (fun _ ↦ V⁻¹ * V⁻¹) y := by
              rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const,
                Measure.restrict_apply MeasurableSet.univ, univ_inter]
        _ ≤ g z := lintegral_mono hpt
    have hstrict : ∀ z ∈ Metric.closedBall (0 : E) δ, essSup g volume < g z := fun z hz ↦ by
      refine lt_of_lt_of_le ?_ (hgz_ge z hz)
      have htop_ess : essSup g volume ≠ ⊤ := (lt_of_lt_of_le hlt hVinv_top.lt_top.le).ne
      rw [← ENNReal.ofReal_toReal htop_ess, ← ENNReal.ofReal_toReal hVinv_top,
        ← ENNReal.ofReal_mul (pow_nonneg (sub_pos.mpr hδ_lt_one).le _)]
      exact ENNReal.ofReal_lt_ofReal_iff (mul_pos (pow_pos (sub_pos.mpr hδ_lt_one) _)
        hVinv_real_pos) |>.mpr hδ_gt
    have hpos_δ : 0 < volume (Metric.closedBall (0 : E) δ) :=
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hδ_pos⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hnull : volume {z : E | essSup g volume < g z} = 0 := by
      simpa only [not_le] using ae_iff.mp (ENNReal.ae_le_essSup g)
    exact hpos_δ.ne' (measure_mono_null (fun z hz ↦ hstrict z hz) hnull)
  rw [diffRenyiEntropyPowerMeasure_top_of_ac hd hac_conv, essSup_congr_ae hrn_conv,
    diffRenyiEntropyPowerMeasure_top_closedUnitBallUniformMeasure hd,
    show V ^ (2 / (Module.finrank ℝ E : ℝ)) = V⁻¹ ^ (-2 / (Module.finrank ℝ E : ℝ)) by
      rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]; congr 1; ring]
  exact ennreal_rpow_le_rpow_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le) hess_ge

/-- **Sharpness witness at $\alpha = \infty$ on any nonzero finite-dimensional inner product
space**: there exists a Borel probability measure $\mu_0$ on `E` (namely
`closedUnitBallUniformMeasure E`) satisfying $0 < N_\infty(\mu_0) < \infty$ and
$N_\infty(\mu_0 \mathbin{\ast} \mu_0) = N_\infty(\mu_0)$. -/
theorem exists_probMeasure_conv_diffRenyiEntropyPowerMeasure_top_eq_self
    (hd : Module.finrank ℝ E ≠ 0) :
    ∃ μ₀ : Measure E, IsProbabilityMeasure μ₀ ∧
      0 < diffRenyiEntropyPowerMeasure ⊤ μ₀ ∧
      diffRenyiEntropyPowerMeasure ⊤ μ₀ ≠ ⊤ ∧
      diffRenyiEntropyPowerMeasure ⊤ (μ₀ ∗ μ₀) = diffRenyiEntropyPowerMeasure ⊤ μ₀ :=
  ⟨closedUnitBallUniformMeasure E, isProbabilityMeasure_closedUnitBallUniformMeasure,
    diffRenyiEntropyPowerMeasure_top_closedUnitBallUniformMeasure_pos hd,
    diffRenyiEntropyPowerMeasure_top_closedUnitBallUniformMeasure_ne_top hd,
    diffRenyiEntropyPowerMeasure_top_conv_closedUnitBallUniformMeasure hd⟩

/-- Any universal constant $c \in \mathbb{R}$ valid for binary convolution at $\alpha = \infty$ on a
nonzero finite-dimensional real inner product space `E` satisfies $c \le 1 / 2$. -/
theorem le_one_half_of_forall_mul_add_diffRenyiEntropyPowerMeasure_top_le_conv
    (hd : Module.finrank ℝ E ≠ 0) {c : ℝ}
    (hc : ∀ μ ν : Measure E, [IsProbabilityMeasure μ] → [IsProbabilityMeasure ν] →
      ENNReal.ofReal c * (diffRenyiEntropyPowerMeasure ⊤ μ + diffRenyiEntropyPowerMeasure ⊤ ν) ≤
        diffRenyiEntropyPowerMeasure ⊤ (μ ∗ ν)) :
    c ≤ 1 / 2 := by
  by_contra! hgt
  obtain ⟨μ₀, hprob, hpos, htop, heq⟩ :=
    exists_probMeasure_conv_diffRenyiEntropyPowerMeasure_top_eq_self (E := E) hd
  have hinst := hc μ₀ μ₀
  rw [heq, ← two_mul, ← mul_assoc] at hinst
  have hc_pos : 0 < c := (by norm_num : (0 : ℝ) < 1 / 2).trans hgt
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hc_pos.le] at hinst
  have h1 : ENNReal.ofReal (c * 2) ≤ 1 := by
    have hmul : ENNReal.ofReal (c * 2) * diffRenyiEntropyPowerMeasure ⊤ μ₀ ≤
        1 * diffRenyiEntropyPowerMeasure ⊤ μ₀ := by simpa only [one_mul] using hinst
    exact (ENNReal.mul_le_mul_iff_left hpos.ne' htop).mp hmul
  have hlt1 : 1 < ENNReal.ofReal (c * 2) := by
    rw [ENNReal.one_lt_ofReal]; linarith
  exact not_le_of_gt hlt1 h1

end SupercriticalEPI

end InformationTheory
end

