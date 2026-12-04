module

public import PaperLib.InformationTheory.Renyi.EntropyPower

/-!
# Spatial Dilation and Scalar Rescaling of Differential Rényi Entropy Power

Spatial dilation and nonzero scalar rescaling identities for extended differential Rényi entropy
$h_\alpha \in [-\infty, +\infty]$ and variance-homogeneous Rényi entropy power
$N_\alpha = \exp\bigl(\frac{2}{d} h_\alpha\bigr) \in [0, \infty]$ across the full extended order
range $\alpha \in [0, \infty]$ on any finite-dimensional real inner product space `E`, in both
Lebesgue-density and Borel-measure pushforward forms.

## Main declarations

- `InformationTheory.extendedDiffRenyiEntropy_dilateDensity`,
  `InformationTheory.varianceRenyiEntropyPower_dilateDensity`: dilation scaling laws for
  `dilateDensity a f` ($a > 0$) across $\alpha \in [0, \infty]$.
- `InformationTheory.extendedDiffRenyiEntropy_scale`,
  `InformationTheory.varianceRenyiEntropyPower_scale`: density rescaling laws under
  $x \mapsto |c|^{-d} f(c^{-1} x)$ ($c \ne 0$) across $\alpha \in [0, \infty]$.
- `InformationTheory.diffRenyiEntropyMeasure_map_smul`,
  `InformationTheory.diffRenyiEntropyPowerMeasure_map_smul`,
  `InformationTheory.diffRenyiEntropyMeasure_map_smul_withDensity`,
  `InformationTheory.diffRenyiEntropyPowerMeasure_map_smul_withDensity`: measure-pushforward
  rescaling identities $h_\alpha((x \mapsto c \cdot x)_* \mu) = h_\alpha(\mu) + d \log |c|$ and
  $N_\alpha((x \mapsto c \cdot x)_* \mu) = c^2 N_\alpha(\mu)$ for $c \ne 0$ across
  $\alpha \in [0, \infty]$.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

section Scaling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma ereal_mul_add_coe {c r : ℝ} (z : EReal) :
    (c : EReal) * (z + (r : EReal)) = (c : EReal) * z + ((c * r : ℝ) : EReal) := by
  induction z with
  | bot =>
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · rw [EReal.bot_add, EReal.coe_mul_bot_of_neg hneg, EReal.top_add_coe]
    · simp
    · rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hpos, EReal.bot_add]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]
  | top =>
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · rw [EReal.top_add_coe, EReal.coe_mul_top_of_neg hneg, EReal.bot_add]
    · simp
    · rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hpos, EReal.top_add_coe]

private lemma map_smul_volume {a : ℝ} (ha : 0 < a) :
    Measure.map (fun x : E ↦ a • x) (volume : Measure E) =
      ENNReal.ofReal (a⁻¹ ^ Module.finrank ℝ E) • (volume : Measure E) := by
  ext s hs
  have hpre : (fun x : E ↦ a • x) ⁻¹' s = a⁻¹ • s := by
    ext x; simp [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ha.ne')]
  rw [Measure.map_apply (measurable_const_smul a) hs, hpre, Measure.addHaar_smul volume a⁻¹ s,
    abs_of_pos (pow_pos (inv_pos.mpr ha) _), smul_apply, smul_eq_mul]

private lemma lintegral_comp_smul_pos {a : ℝ} (ha : 0 < a) (H : E → ℝ≥0∞) :
    (∫⁻ x : E, H (a • x)) = ENNReal.ofReal (a⁻¹ ^ Module.finrank ℝ E) * ∫⁻ y : E, H y := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero a ha.ne').toMeasurableEquiv
  have he : (e : E → E) = fun x ↦ a • x := rfl
  have hmap : Measure.map e (volume : Measure E) =
      ENNReal.ofReal (a⁻¹ ^ Module.finrank ℝ E) • (volume : Measure E) := by
    rw [he]; exact map_smul_volume ha
  change (∫⁻ x : E, H (e x)) = _
  rw [← lintegral_map_equiv H e, hmap, lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_comp_smul_ne_zero {c : ℝ} (hc : c ≠ 0) (H : E → ℝ≥0∞) :
    (∫⁻ x : E, H (c • x)) = ENNReal.ofReal (|c|⁻¹ ^ Module.finrank ℝ E) * ∫⁻ y : E, H y := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc).toMeasurableEquiv
  have he : (e : E → E) = fun x ↦ c • x := rfl
  have hmap : Measure.map e (volume : Measure E) =
      ENNReal.ofReal (|c|⁻¹ ^ Module.finrank ℝ E) • (volume : Measure E) := by
    ext s hs
    have hpre : (e : E → E) ⁻¹' s = c⁻¹ • s := by
      ext x; rw [he]; simp [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc)]
    rw [Measure.map_apply e.measurable hs, hpre, Measure.addHaar_smul volume c⁻¹ s,
      abs_pow, abs_inv, smul_apply, smul_eq_mul]
  change (∫⁻ x : E, H (e x)) = _
  rw [← lintegral_map_equiv H e, hmap, lintegral_smul_measure, smul_eq_mul]

private lemma map_smul_withDensity_ofReal {c : ℝ} (hc : c ≠ 0) (f : E → ℝ) :
    Measure.map (fun x : E ↦ c • x) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity fun y : E ↦
        ENNReal.ofReal ((|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • y)) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_smul c) hs,
    withDensity_apply _ (hs.preimage (measurable_const_smul c)), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage (measurable_const_smul c)), ← lintegral_indicator hs]
  have hind : ((fun x : E ↦ c • x) ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (f x)) =
      fun x ↦ s.indicator (fun y ↦ ENNReal.ofReal (f (c⁻¹ • y))) (c • x) := by
    ext x
    by_cases hx : c • x ∈ s <;> simp [hx, inv_smul_smul₀ hc]
  rw [hind, lintegral_comp_smul_ne_zero hc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, indicator_of_mem hy, inv_pow,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (abs_nonneg c) _))]
  · simp [hy]

private lemma lintegral_ofReal_add_mul_eq_top_iff {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1) (u : E → ℝ) (c : ℝ) :
    (∫⁻ y : E, ENNReal.ofReal (u y + c * f y)) = ⊤ ↔
      (∫⁻ y : E, ENNReal.ofReal (u y)) = ⊤ := by
  have hf_lint : ∫⁻ y : E, ENNReal.ofReal (f y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf0), hf_one,
      ENNReal.ofReal_one]
  have hbound_shift : ∀ r : ℝ, (∫⁻ y : E, ENNReal.ofReal (r * f y)) ≠ ⊤ := fun r ↦ by
    refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal |r| * ∫⁻ y, ENNReal.ofReal (f y)) ?_ ?_)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (abs_nonneg r)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self r) (hf0 y))
    · rw [hf_lint, mul_one]; exact ENNReal.ofReal_lt_top
  constructor <;> intro htop
  · by_contra hne
    refine htop.not_lt (lt_of_le_of_lt (lintegral_mono fun y ↦ ENNReal.ofReal_add_le) ?_)
    rw [lintegral_add_right' _ (hf_int.const_mul c).aemeasurable.ennreal_ofReal]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne,
      lt_top_iff_ne_top.mpr (hbound_shift c)⟩
  · by_contra hne
    have hle : ∀ y : E, ENNReal.ofReal (u y) ≤
        ENNReal.ofReal (u y + c * f y) + ENNReal.ofReal ((-c) * f y) := fun y ↦ by
      simpa using ENNReal.ofReal_add_le (p := u y + c * f y) (q := (-c) * f y)
    refine htop.not_lt (lt_of_le_of_lt (lintegral_mono hle) ?_)
    rw [lintegral_add_right' _ (hf_int.const_mul (-c)).aemeasurable.ennreal_ofReal]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne,
      lt_top_iff_ne_top.mpr (hbound_shift (-c))⟩

private lemma extendedDiffRenyiEntropy_one_dilateDensity {a : ℝ} (ha : 0 < a)
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : AEMeasurable f volume)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1) :
    extendedDiffRenyiEntropy 1 (dilateDensity a f) =
      extendedDiffRenyiEntropy 1 f +
        ((-(Module.finrank ℝ E : ℝ) * Real.log a : ℝ) : EReal) := by
  let d := Module.finrank ℝ E
  set g : E → ℝ := dilateDensity a f
  have hg0 : ∀ x, 0 ≤ g x := dilateDensity_nonneg a hf0
  have hgm : AEMeasurable g volume :=
    (isProbabilityDensity_dilateDensity ha.ne' ⟨hf0, hf_int, hf_one⟩).integrable.aemeasurable
  set μf := volume.withDensity fun y ↦ ENNReal.ofReal (f y)
  set μg := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hacf : μf ≪ volume := withDensity_absolutelyContinuous _ _
  have hacg : μg ≪ volume := withDensity_absolutelyContinuous _ _
  have hrnf : (fun y ↦ (μf.rnDeriv volume y).toReal) =ᵐ[volume] f := by
    filter_upwards [Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal] with y hy
    rw [hy, ENNReal.toReal_ofReal (hf0 y)]
  have hrng : (fun x ↦ (μg.rnDeriv volume x).toReal) =ᵐ[volume] g := by
    filter_upwards [Measure.rnDeriv_withDensity₀ volume hgm.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hg0 x)]
  have hpt_id : ∀ y : E, a ^ d * f y * Real.log (a ^ d * f y) =
      a ^ d * (f y * Real.log (f y)) + (a ^ d * ((d : ℝ) * Real.log a)) * f y := fun y ↦ by
    rcases eq_or_lt_of_le (hf0 y) with hy0 | hypos
    · simp [← hy0]
    · rw [Real.log_mul (pow_pos ha d).ne' hypos.ne', Real.log_pow]; ring
  have hcov_pos : (∫⁻ x : E, ENNReal.ofReal (g x * Real.log (g x))) =
      ∫⁻ y : E, ENNReal.ofReal (f y * Real.log (f y) + ((d : ℝ) * Real.log a) * f y) := by
    have hrew : (fun x : E ↦ ENNReal.ofReal (g x * Real.log (g x))) =
        fun x ↦ ENNReal.ofReal (a ^ d * f (a • x) * Real.log (a ^ d * f (a • x))) :=
      funext fun x ↦ by dsimp only [g]; rw [dilateDensity_of_pos ha]
    rw [hrew, lintegral_comp_smul_pos ha (fun y ↦ ENNReal.ofReal (a ^ d * f y *
      Real.log (a ^ d * f y))), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) d), hpt_id y]
    congr 1
    have hcancel : a⁻¹ ^ d * a ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
    linear_combination ((f y * Real.log (f y)) + ((d : ℝ) * Real.log a) * f y) * hcancel
  have hcov_neg : (∫⁻ x : E, ENNReal.ofReal (-(g x * Real.log (g x)))) =
      ∫⁻ y : E, ENNReal.ofReal (-(f y * Real.log (f y)) + (-((d : ℝ) * Real.log a)) * f y) := by
    have hrew : (fun x : E ↦ ENNReal.ofReal (-(g x * Real.log (g x)))) =
        fun x ↦ ENNReal.ofReal (-(a ^ d * f (a • x) * Real.log (a ^ d * f (a • x)))) :=
      funext fun x ↦ by dsimp only [g]; rw [dilateDensity_of_pos ha]
    rw [hrew, lintegral_comp_smul_pos ha (fun y ↦ ENNReal.ofReal (-(a ^ d * f y *
      Real.log (a ^ d * f y)))), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) d), hpt_id y]
    congr 1
    have hcancel : a⁻¹ ^ d * a ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
    linear_combination (-(f y * Real.log (f y)) - ((d : ℝ) * Real.log a) * f y) * hcancel
  have hpos_top_iff : (∫⁻ x : E, ENNReal.ofReal (g x * Real.log (g x))) = ⊤ ↔
      (∫⁻ y : E, ENNReal.ofReal (f y * Real.log (f y))) = ⊤ :=
    hcov_pos ▸ lintegral_ofReal_add_mul_eq_top_iff hf0 hf_int hf_one
      (fun y ↦ f y * Real.log (f y)) ((d : ℝ) * Real.log a)
  have hneg_top_iff : (∫⁻ x : E, ENNReal.ofReal (-(g x * Real.log (g x)))) = ⊤ ↔
      (∫⁻ y : E, ENNReal.ofReal (-(f y * Real.log (f y)))) = ⊤ :=
    hcov_neg ▸ lintegral_ofReal_add_mul_eq_top_iff hf0 hf_int hf_one
      (fun y ↦ -(f y * Real.log (f y))) (-((d : ℝ) * Real.log a))
  have hrnf_pos : (∫⁻ y, ENNReal.ofReal
      ((μf.rnDeriv volume y).toReal * Real.log (μf.rnDeriv volume y).toReal)) =
      ∫⁻ y, ENNReal.ofReal (f y * Real.log (f y)) :=
    lintegral_congr_ae (hrnf.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  have hrng_pos : (∫⁻ x, ENNReal.ofReal
      ((μg.rnDeriv volume x).toReal * Real.log (μg.rnDeriv volume x).toReal)) =
      ∫⁻ x, ENNReal.ofReal (g x * Real.log (g x)) :=
    lintegral_congr_ae (hrng.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hrnf_neg : (∫⁻ y, ENNReal.ofReal
      (-((μf.rnDeriv volume y).toReal * Real.log (μf.rnDeriv volume y).toReal))) =
      ∫⁻ y, ENNReal.ofReal (-(f y * Real.log (f y))) :=
    lintegral_congr_ae (hrnf.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  have hrng_neg : (∫⁻ x, ENNReal.ofReal
      (-((μg.rnDeriv volume x).toReal * Real.log (μg.rnDeriv volume x).toReal))) =
      ∫⁻ x, ENNReal.ofReal (-(g x * Real.log (g x))) :=
    lintegral_congr_ae (hrng.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  by_cases hb_top : TauCeti.boltzmannEntropy volume μf = ⊤
  · have hftop : (∫⁻ y, ENNReal.ofReal (f y * Real.log (f y))) = ⊤ := by
      rw [← hrnf_pos]; exact (TauCeti.boltzmannEntropy_eq_top_iff.mp hb_top) hacf
    have hg_btop : TauCeti.boltzmannEntropy volume μg = ⊤ :=
      TauCeti.boltzmannEntropy_eq_top_iff.mpr fun _ ↦ hrng_pos.trans (hpos_top_iff.mpr hftop)
    rw [extendedDiffRenyiEntropy_one, extendedDiffRenyiEntropy_one, hb_top, hg_btop,
      EReal.neg_top, EReal.bot_add]
  by_cases hb_bot : TauCeti.boltzmannEntropy volume μf = ⊥
  · obtain ⟨_, hf_pne, hf_ntop⟩ := TauCeti.boltzmannEntropy_eq_bot_iff.mp hb_bot
    have hg_bbot : TauCeti.boltzmannEntropy volume μg = ⊥ :=
      TauCeti.boltzmannEntropy_eq_bot_iff.mpr ⟨hacg,
        fun h ↦ hf_pne (hrnf_pos.trans (hpos_top_iff.mp (hrng_pos.symm.trans h))),
        hrng_neg.trans (hneg_top_iff.mpr (hrnf_neg.symm.trans hf_ntop))⟩
    rw [extendedDiffRenyiEntropy_one, extendedDiffRenyiEntropy_one, hb_bot, hg_bbot,
      EReal.neg_bot, EReal.top_add_coe]
  · have hint_f : Integrable (fun y ↦ f y * Real.log (f y)) volume :=
      ((TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hacf).mpr
        ⟨hb_top, hb_bot⟩).congr (hrnf.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
    have hg_not_top : TauCeti.boltzmannEntropy volume μg ≠ ⊤ := fun h ↦
      hb_top (TauCeti.boltzmannEntropy_eq_top_iff.mpr fun _ ↦
        hrnf_pos.trans (hpos_top_iff.mp (hrng_pos.symm.trans
          ((TauCeti.boltzmannEntropy_eq_top_iff.mp h) hacg))))
    have hg_not_bot : TauCeti.boltzmannEntropy volume μg ≠ ⊥ := fun h ↦ by
      obtain ⟨_, _, hg_ntop⟩ := TauCeti.boltzmannEntropy_eq_bot_iff.mp h
      exact hb_bot (TauCeti.boltzmannEntropy_eq_bot_iff.mpr
        ⟨hacf, fun ht ↦ hb_top (TauCeti.boltzmannEntropy_eq_top_iff.mpr fun _ ↦ ht),
          hrnf_neg.trans (hneg_top_iff.mp (hrng_neg.symm.trans hg_ntop))⟩)
    have hint_g : Integrable (fun x ↦ g x * Real.log (g x)) volume :=
      ((TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hacg).mpr
        ⟨hg_not_top, hg_not_bot⟩).congr (hrng.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hg0) hgm hint_g,
      extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall hf0) hfm hint_f,
      ← EReal.coe_add]
    congr 1
    rw [shannonDiffEntropy_def, shannonDiffEntropy_def]
    have hint_eq : (∫ x : E, g x * Real.log (g x)) =
        (∫ y : E, f y * Real.log (f y)) + (d : ℝ) * Real.log a := by
      have hrew : (fun x : E ↦ g x * Real.log (g x)) =
          fun x : E ↦ a ^ d * f (a • x) * Real.log (a ^ d * f (a • x)) :=
        funext fun x ↦ by dsimp only [g]; rw [dilateDensity_of_pos ha]
      rw [hrew, Measure.integral_comp_smul_of_nonneg volume
        (fun y : E ↦ a ^ d * f y * Real.log (a ^ d * f y)) a (hR := ha.le), smul_eq_mul,
        show (fun y : E ↦ a ^ d * f y * Real.log (a ^ d * f y)) =
          fun y : E ↦ a ^ d * (f y * Real.log (f y)) + (a ^ d * ((d : ℝ) * Real.log a)) * f y
          from funext hpt_id,
        integral_add (hint_f.const_mul _) (hf_int.const_mul _), integral_const_mul,
        integral_const_mul, hf_one, mul_one]
      dsimp only [d]
      field_simp [pow_ne_zero (Module.finrank ℝ E) ha.ne']
    linarith

/-- Dilation scaling law for `extendedDiffRenyiEntropy`: for $a > 0$,
$h_\alpha(\mathrm{dilateDensity}\,a\,f) = h_\alpha(f) - d \log a$ across $\alpha \in [0, \infty]$
(requiring unit mass at $\alpha = 1$). -/
theorem extendedDiffRenyiEntropy_dilateDensity {a : ℝ} (ha : 0 < a) (α : ℝ≥0∞)
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : AEMeasurable f volume)
    (hmass : α = 1 → Integrable f volume ∧ ∫ x, f x = 1) :
    extendedDiffRenyiEntropy α (dilateDensity a f) =
      extendedDiffRenyiEntropy α f +
        ((-(Module.finrank ℝ E : ℝ) * Real.log a : ℝ) : EReal) := by
  let d := Module.finrank ℝ E
  by_cases h0 : α = 0
  · subst h0
    simp only [extendedDiffRenyiEntropy_zero]
    have hset : {x : E | 0 < dilateDensity a f x} = a⁻¹ • {x : E | 0 < f x} := by
      ext x
      rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ha.ne'), inv_inv]
      change 0 < dilateDensity a f x ↔ 0 < f (a • x)
      rw [dilateDensity_of_pos ha, mul_pos_iff_of_pos_left (pow_pos ha d)]
    rw [hset, Measure.addHaar_smul volume a⁻¹ {x : E | 0 < f x},
      abs_of_pos (pow_pos (inv_pos.mpr ha) d),
      ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (pow_pos (inv_pos.mpr ha) d),
      Real.log_pow, Real.log_inv, mul_neg, ← neg_mul, add_comm]
  by_cases h1 : α = 1
  · subst h1
    obtain ⟨hf_int, hf_one⟩ := hmass rfl
    exact extendedDiffRenyiEntropy_one_dilateDensity ha hf0 hfm hf_int hf_one
  by_cases htop : α = ⊤
  · subst htop
    simp only [extendedDiffRenyiEntropy_top]
    have hess : essSup (fun x : E ↦ ENNReal.ofReal (dilateDensity a f x)) volume =
        ENNReal.ofReal (a ^ d) * essSup (fun y : E ↦ ENNReal.ofReal (f y)) volume := by
      have hrew : (fun x : E ↦ ENNReal.ofReal (dilateDensity a f x)) =
          fun x ↦ ENNReal.ofReal (a ^ d) * ENNReal.ofReal (f (a • x)) :=
        funext fun x ↦ by
          rw [dilateDensity_of_pos ha, ENNReal.ofReal_mul (pow_nonneg ha.le d)]
      rw [hrew, ENNReal.essSup_const_mul]
      congr 1
      have hmap := map_smul_volume (E := E) ha
      have hc0 : ENNReal.ofReal (a⁻¹ ^ Module.finrank ℝ E) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr ha) _)).ne'
      have hmeas_smul : AEMeasurable (fun y : E ↦ ENNReal.ofReal (f y))
          (Measure.map (fun x : E ↦ a • x) (volume : Measure E)) := by
        rw [hmap]
        exact hfm.ennreal_ofReal.mono_ac Measure.smul_absolutelyContinuous
      exact (essSup_map_measure hmeas_smul (measurable_const_smul a).aemeasurable).symm.trans
        (by rw [hmap, essSup_ennreal_smul_measure hc0])
    rw [hess, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (pow_pos ha d), Real.log_pow,
      add_comm]
    induction hlog : ENNReal.log (essSup (fun y : E ↦ ENNReal.ofReal (f y)) volume) with
    | bot => rw [EReal.bot_add, EReal.neg_bot, EReal.top_add_coe]
    | coe r =>
      dsimp only [d]
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]
      congr 1; ring
    | top => rw [EReal.top_add_coe, EReal.neg_top, EReal.bot_add]
  · rw [extendedDiffRenyiEntropy_of_ne h0 h1 htop, extendedDiffRenyiEntropy_of_ne h0 h1 htop]
    have ha_pos : 0 < α.toReal := ENNReal.toReal_pos h0 htop
    have ha_ne1 : 1 - α.toReal ≠ 0 := by
      intro hsub
      have hto : α.toReal = 1 := by linarith
      exact h1 ((ENNReal.ofReal_toReal htop).symm.trans (by simp [hto]))
    have hlint : (∫⁻ x : E, ENNReal.ofReal (dilateDensity a f x) ^ α.toReal) =
        ENNReal.ofReal (a ^ ((d : ℝ) * (α.toReal - 1))) *
          ∫⁻ y : E, ENNReal.ofReal (f y) ^ α.toReal := by
      have hrew : (fun x : E ↦ ENNReal.ofReal (dilateDensity a f x) ^ α.toReal) =
          fun x ↦ ENNReal.ofReal ((a ^ d) ^ α.toReal) * (ENNReal.ofReal (f (a • x)) ^ α.toReal) :=
        funext fun x ↦ by
          rw [dilateDensity_of_pos ha, ENNReal.ofReal_mul (pow_nonneg ha.le d),
            ENNReal.mul_rpow_of_nonneg _ _ ha_pos.le,
            ENNReal.ofReal_rpow_of_pos (pow_pos ha d)]
      rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_comp_smul_pos ha (fun y ↦ ENNReal.ofReal (f y) ^ α.toReal), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg ha.le d) _)]
      congr 2
      dsimp only [d]
      rw [← Real.rpow_natCast a, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a⁻¹,
        Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
      congr 1; ring
    rw [hlint, ENNReal.log_mul_add,
      ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos ha _), Real.log_rpow ha, add_comm,
      ereal_mul_add_coe]
    congr 2
    field_simp [ha_ne1]
    ring

/-- Dilation scaling law for `varianceRenyiEntropyPower`: for $a > 0$,
$N_\alpha(\mathrm{dilateDensity}\,a\,f) = a^{-2} N_\alpha(f)$ across $\alpha \in [0, \infty]$. -/
theorem varianceRenyiEntropyPower_dilateDensity {a : ℝ} (ha : 0 < a) (α : ℝ≥0∞)
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : AEMeasurable f volume)
    (hmass : α = 1 → Integrable f volume ∧ ∫ x, f x = 1) :
    varianceRenyiEntropyPower α (dilateDensity a f) =
      ENNReal.ofReal (a⁻¹ ^ 2) * varianceRenyiEntropyPower α f := by
  by_cases hd : Module.finrank ℝ E = 0
  · simp [varianceRenyiEntropyPower_def, hd]
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [varianceRenyiEntropyPower_def, varianceRenyiEntropyPower_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hd, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
    extendedDiffRenyiEntropy_dilateDensity ha α hf0 hfm hmass, ereal_mul_add_coe, EReal.exp_add,
    mul_comm (EReal.exp _), EReal.exp_coe]
  congr 2
  have hexp : 2 / (Module.finrank ℝ E : ℝ) * (-(Module.finrank ℝ E : ℝ) * Real.log a) =
      Real.log (a⁻¹ ^ 2) := by
    rw [Real.log_pow, Real.log_inv]
    field_simp [hd_ne]
    ring
  rw [hexp, Real.exp_log (pow_pos (inv_pos.mpr ha) 2)]

/-- Rescaling law for `extendedDiffRenyiEntropy` under $X \mapsto c X$ ($c \ne 0$): for density
$g(x) = |c|^{-d} f(c^{-1} x)$, $h_\alpha(g) = h_\alpha(f) + d \log |c|$ across
$\alpha \in [0, \infty]$ (requiring unit mass at $\alpha = 1$). -/
theorem extendedDiffRenyiEntropy_scale {c : ℝ} (hc : c ≠ 0) (α : ℝ≥0∞)
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : AEMeasurable f volume)
    (hmass : α = 1 → Integrable f volume ∧ ∫ x, f x = 1) :
    extendedDiffRenyiEntropy α (fun x ↦ (|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • x)) =
      extendedDiffRenyiEntropy α f +
        (((Module.finrank ℝ E : ℝ) * Real.log |c| : ℝ) : EReal) := by
  by_cases hc_gt : 0 < c
  · have hrew : (fun x : E ↦ (|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • x)) =
        dilateDensity c⁻¹ f := funext fun x ↦ by
      rw [dilateDensity_of_pos (inv_pos.mpr hc_gt), abs_of_pos hc_gt, inv_pow]
    rw [hrew, extendedDiffRenyiEntropy_dilateDensity (inv_pos.mpr hc_gt) α hf0 hfm hmass,
      Real.log_inv, abs_of_pos hc_gt, mul_neg, neg_mul, neg_neg]
  · have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_gt) hc
    let negEquiv : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hfm_neg : AEMeasurable (f ∘ negEquiv) volume :=
      hfm.comp_quasiMeasurePreserving negEquiv.measurePreserving.quasiMeasurePreserving
    have hmass_neg : α = 1 → Integrable (f ∘ negEquiv) volume ∧ ∫ x, (f ∘ negEquiv) x = 1 := by
      intro h1
      obtain ⟨hfi, hfone⟩ := hmass h1
      refine ⟨negEquiv.measurePreserving.integrable_comp_of_integrable hfi, ?_⟩
      exact (negEquiv.measurePreserving.integral_comp
        negEquiv.toHomeomorph.measurableEmbedding f).trans hfone
    have hrew : (fun x : E ↦ (|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • x)) =
        dilateDensity (-c)⁻¹ (f ∘ negEquiv) := funext fun x ↦ by
      have hpos : 0 < (-c)⁻¹ := inv_pos.mpr (neg_pos.mpr hc_neg)
      rw [dilateDensity_of_pos hpos, abs_of_neg hc_neg, inv_pow]
      congr 1
      change f (c⁻¹ • x) = f (-((-c)⁻¹ • x))
      rw [inv_neg, neg_smul, neg_neg]
    rw [hrew, extendedDiffRenyiEntropy_dilateDensity (f := f ∘ negEquiv)
      (inv_pos.mpr (neg_pos.mpr hc_neg)) α (fun _ ↦ hf0 _) hfm_neg hmass_neg,
      extendedDiffRenyiEntropy_comp_linearIsometryEquiv α hfm negEquiv,
      Real.log_inv, abs_of_neg hc_neg, mul_neg, neg_mul, neg_neg]

/-- Rescaling law for $X \mapsto c X$ ($c \ne 0$): for density $g(x) = |c|^{-d} f(c^{-1} x)$,
$N_\alpha(g) = c^2 N_\alpha(f)$ across $\alpha \in [0, \infty]$. -/
theorem varianceRenyiEntropyPower_scale {c : ℝ} (hc : c ≠ 0) (α : ℝ≥0∞)
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : AEMeasurable f volume)
    (hmass : α = 1 → Integrable f volume ∧ ∫ x, f x = 1) :
    varianceRenyiEntropyPower α (fun x ↦ (|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • x)) =
      ENNReal.ofReal (c ^ 2) * varianceRenyiEntropyPower α f := by
  by_cases hc_gt : 0 < c
  · have hrew : (fun x : E ↦ (|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • x)) =
        dilateDensity c⁻¹ f := funext fun x ↦ by
      rw [dilateDensity_of_pos (inv_pos.mpr hc_gt), abs_of_pos hc_gt, inv_pow]
    rw [hrew, varianceRenyiEntropyPower_dilateDensity (inv_pos.mpr hc_gt) α hf0 hfm hmass, inv_inv]
  · have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_gt) hc
    let negEquiv : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hfm_neg : AEMeasurable (f ∘ negEquiv) volume :=
      hfm.comp_quasiMeasurePreserving negEquiv.measurePreserving.quasiMeasurePreserving
    have hmass_neg : α = 1 → Integrable (f ∘ negEquiv) volume ∧ ∫ x, (f ∘ negEquiv) x = 1 := by
      intro h1
      obtain ⟨hfi, hfone⟩ := hmass h1
      refine ⟨negEquiv.measurePreserving.integrable_comp_of_integrable hfi, ?_⟩
      exact (negEquiv.measurePreserving.integral_comp
        negEquiv.toHomeomorph.measurableEmbedding f).trans hfone
    have hrew : (fun x : E ↦ (|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • x)) =
        dilateDensity (-c)⁻¹ (f ∘ negEquiv) := funext fun x ↦ by
      have hpos : 0 < (-c)⁻¹ := inv_pos.mpr (neg_pos.mpr hc_neg)
      rw [dilateDensity_of_pos hpos, abs_of_neg hc_neg, inv_pow]
      congr 1
      change f (c⁻¹ • x) = f (-((-c)⁻¹ • x))
      rw [inv_neg, neg_smul, neg_neg]
    rw [hrew, varianceRenyiEntropyPower_dilateDensity (f := f ∘ negEquiv)
      (inv_pos.mpr (neg_pos.mpr hc_neg)) α (fun _ ↦ hf0 _) hfm_neg hmass_neg,
      varianceRenyiEntropyPower_comp_linearIsometryEquiv α hfm negEquiv, inv_inv, neg_sq]

/-- Measure-pushforward rescaling law for `diffRenyiEntropyMeasure`: for every Borel probability
measure $\mu$ on `E`, nonzero scalar $c \ne 0$, and $\alpha \in [0, \infty]$,
$$h_\alpha((x \mapsto c \cdot x)_* \mu) = h_\alpha(\mu) + \dim_{\mathbb{R}} E \cdot \log |c|.$$ -/
theorem diffRenyiEntropyMeasure_map_smul {c : ℝ} (hc : c ≠ 0) (α : ℝ≥0∞)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    diffRenyiEntropyMeasure α (Measure.map (fun x ↦ c • x) μ) =
      diffRenyiEntropyMeasure α μ +
        (((Module.finrank ℝ E : ℝ) * Real.log |c| : ℝ) : EReal) := by
  by_cases hac : μ ≪ volume
  · set f : E → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
    have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
    have hfm : Measurable f := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
    have hof_f : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] μ.rnDeriv volume :=
      (Measure.rnDeriv_lt_top μ volume).mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne
    have hμ_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) = μ := by
      rw [withDensity_congr_ae hof_f, Measure.withDensity_rnDeriv_eq μ volume hac]
    have hf_lint : ∫⁻ x : E, ENNReal.ofReal (f x) = 1 := by
      rw [lintegral_congr_ae hof_f, Measure.lintegral_rnDeriv hac, measure_univ]
    have hf_int : Integrable f volume := by
      refine ⟨hfm.aestronglyMeasurable, ?_⟩
      simp [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0), hf_lint]
    have hf_one : ∫ x : E, f x = 1 :=
      ENNReal.ofReal_eq_one.mp
        ((ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf0)).trans hf_lint)
    have hgm : Measurable fun y : E ↦ (|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • y) :=
      (hfm.comp (measurable_const_smul c⁻¹)).const_mul _
    rw [← hμ_eq, map_smul_withDensity_ofReal hc f,
      diffRenyiEntropyMeasure_withDensity_ofReal α hgm.aemeasurable,
      diffRenyiEntropyMeasure_withDensity_ofReal α hfm.aemeasurable]
    exact extendedDiffRenyiEntropy_scale hc α hf0 hfm.aemeasurable fun _ ↦ ⟨hf_int, hf_one⟩
  · have hnot_map : ¬ Measure.map (fun x : E ↦ c • x) μ ≪ volume := fun hmap_ac ↦ by
      have hback : Measure.map (fun y : E ↦ c⁻¹ • y) (Measure.map (fun x : E ↦ c • x) μ) ≪
          Measure.map (fun y : E ↦ c⁻¹ • y) volume :=
        (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc)).toMeasurableEquiv.measurableEmbedding
          |>.absolutelyContinuous_map hmap_ac
      have hid : (fun y : E ↦ c⁻¹ • y) ∘ (fun x : E ↦ c • x) = id := by
        ext x; simp [inv_smul_smul₀ hc]
      rw [Measure.map_map (measurable_const_smul c⁻¹) (measurable_const_smul c), hid,
        Measure.map_id] at hback
      have hvol_smul : Measure.map (fun y : E ↦ c⁻¹ • y) (volume : Measure E) =
          ENNReal.ofReal (|c| ^ Module.finrank ℝ E) • (volume : Measure E) := by
        ext s hs
        have hpre : (fun y : E ↦ c⁻¹ • y) ⁻¹' s = c • s := by
          ext y; simp [mem_smul_set_iff_inv_smul_mem₀ hc]
        rw [Measure.map_apply (measurable_const_smul c⁻¹) hs, hpre,
          Measure.addHaar_smul volume c s, abs_pow, smul_apply, smul_eq_mul]
      exact hac (hback.trans (by rw [hvol_smul]; exact Measure.smul_absolutelyContinuous))
    rw [diffRenyiEntropyMeasure_of_not_ac α hnot_map, diffRenyiEntropyMeasure_of_not_ac α hac,
      EReal.bot_add]

/-- Measure-pushforward rescaling law for `diffRenyiEntropyPowerMeasure`: for every Borel
probability measure $\mu$ on `E`, nonzero scalar $c \ne 0$, and $\alpha \in [0, \infty]$,
$$N_\alpha((x \mapsto c \cdot x)_* \mu) = c^2 N_\alpha(\mu).$$ -/
theorem diffRenyiEntropyPowerMeasure_map_smul {c : ℝ} (hc : c ≠ 0) (α : ℝ≥0∞)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    diffRenyiEntropyPowerMeasure α (Measure.map (fun x ↦ c • x) μ) =
      ENNReal.ofReal (c ^ 2) * diffRenyiEntropyPowerMeasure α μ := by
  by_cases hd : Module.finrank ℝ E = 0
  · simp [diffRenyiEntropyPowerMeasure_def, hd]
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [diffRenyiEntropyPowerMeasure_def, diffRenyiEntropyPowerMeasure_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hd, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
    diffRenyiEntropyMeasure_map_smul hc α μ, ereal_mul_add_coe, EReal.exp_add,
    mul_comm (EReal.exp _), EReal.exp_coe]
  congr 2
  have hexp : 2 / (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * Real.log |c|) =
      Real.log (c ^ 2) := by
    rw [← sq_abs c, Real.log_pow]
    field_simp [hd_ne]
    push_cast
    ring
  rw [hexp, Real.exp_log (sq_pos_of_ne_zero hc)]

/-- Measure-pushforward rescaling of `diffRenyiEntropyMeasure` for $\mu = f\,\mathrm{vol}_E$ of a
probability density $f$ (`IsProbabilityDensity f`) and $c \ne 0$. -/
theorem diffRenyiEntropyMeasure_map_smul_withDensity {c : ℝ} (hc : c ≠ 0) (α : ℝ≥0∞)
    {f : E → ℝ} (hf : IsProbabilityDensity f) :
    diffRenyiEntropyMeasure α
        (Measure.map (fun x ↦ c • x) (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) =
      diffRenyiEntropyMeasure α (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) +
        (((Module.finrank ℝ E : ℝ) * Real.log |c| : ℝ) : EReal) := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hf.isProbabilityMeasure_withDensity
  exact diffRenyiEntropyMeasure_map_smul hc α _

/-- Measure-pushforward rescaling of `diffRenyiEntropyPowerMeasure` for $\mu = f\,\mathrm{vol}_E$
of a probability density $f$ (`IsProbabilityDensity f`) and $c \ne 0$. -/
theorem diffRenyiEntropyPowerMeasure_map_smul_withDensity {c : ℝ} (hc : c ≠ 0) (α : ℝ≥0∞)
    {f : E → ℝ} (hf : IsProbabilityDensity f) :
    diffRenyiEntropyPowerMeasure α
        (Measure.map (fun x ↦ c • x) (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) =
      ENNReal.ofReal (c ^ 2) *
        diffRenyiEntropyPowerMeasure α (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hf.isProbabilityMeasure_withDensity
  exact diffRenyiEntropyPowerMeasure_map_smul hc α _

end Scaling

end InformationTheory
end
