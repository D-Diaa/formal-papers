module

public import PaperLib.InformationTheory.Renyi.Differential
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Extended Differential Rényi Entropy and Variance-Homogeneous Entropy Power

Extended Euclidean differential Rényi entropy $h_\alpha \in [-\infty, +\infty]$ (`EReal`) and
variance-homogeneous Rényi entropy power $N_\alpha = \exp\bigl(\frac{2}{d} h_\alpha\bigr) \in
[0, \infty]$ (`ℝ≥0∞`) across the full extended order range $\alpha \in [0, \infty]$ (`ℝ≥0∞`) on any
finite-dimensional real inner product space `E`, in both density form
(`extendedDiffRenyiEntropy`, `varianceRenyiEntropyPower`) and Borel-measure form
(`diffRenyiEntropyMeasure`, `diffRenyiEntropyPowerMeasure`).

## Main declarations

- `extendedDiffRenyiEntropy`, `diffRenyiEntropyMeasure`, `varianceRenyiEntropyPower`,
  `diffRenyiEntropyPowerMeasure`: extended differential Rényi entropy and variance-homogeneous
  entropy power across $\alpha \in [0, \infty]$.
- `diffRenyiEntropyMeasure_withDensity_ofReal`, `diffRenyiEntropyPowerMeasure_withDensity_ofReal`,
  `extendedDiffRenyiEntropy_max_zero`, `varianceRenyiEntropyPower_max_zero`,
  `extendedDiffRenyiEntropy_congr_ae_posPart`, `varianceRenyiEntropyPower_congr_ae_posPart`,
  `extendedDiffRenyiEntropy_congr_ae`, `varianceRenyiEntropyPower_congr_ae`: agreement of measure
  and density forms and almost-everywhere positive-part invariance.
- `varianceRenyiEntropyPower_zero_eq`, `varianceRenyiEntropyPower_top_eq`,
  `varianceRenyiEntropyPower_of_ne`, `extendedDiffRenyiEntropy_one_of_integrable`,
  `extendedDiffRenyiEntropy_ofReal_eq_renyiDiffEntropy`: explicit representations at
  $\alpha = 0, 1, \infty$ and $\alpha \in (0, 1) \cup (1, \infty)$.
- `extendedDiffRenyiEntropy_comp_linearIsometryEquiv`,
  `varianceRenyiEntropyPower_comp_linearIsometryEquiv`,
  `diffRenyiEntropyMeasure_map_linearIsometryEquiv`,
  `diffRenyiEntropyPowerMeasure_map_linearIsometryEquiv`,
  `extendedDiffRenyiEntropy_comp_add_right`, `varianceRenyiEntropyPower_comp_add_right`,
  `diffRenyiEntropyMeasure_map_add_right`, `diffRenyiEntropyPowerMeasure_map_add_right`:
  linear-isometry and translation invariance in both density and measure forms across all
  $\alpha \in [0, \infty]$.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

section Definitions
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Extended Euclidean differential Rényi entropy $h_\alpha(f) \in [-\infty, +\infty]$ (`EReal`) of
order $\alpha \in [0, \infty]$ for a real-valued function $f : E \to \mathbb{R}$:
- $\alpha = 0$: $\log \mathrm{vol}(\{x \mid 0 < f(x)\})$;
- $\alpha = 1$: $-\int f \log f$ via `-TauCeti.boltzmannEntropy` of `volume.withDensity f`;
- $\alpha = \infty$: $-\log \|\max(f, 0)\|_{L^\infty(\mathrm{vol})}$;
- $\alpha \in (0, 1) \cup (1, \infty)$: $(1 - \alpha)^{-1} \log \int \max(f, 0)^\alpha$. -/
def extendedDiffRenyiEntropy (α : ℝ≥0∞) (f : E → ℝ) : EReal :=
  if α = 0 then ENNReal.log (volume {x : E | 0 < f x})
  else if α = 1 then
    -TauCeti.boltzmannEntropy volume (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
  else if α = ⊤ then -ENNReal.log (essSup (fun x : E ↦ ENNReal.ofReal (f x)) volume)
  else (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ x : E, ENNReal.ofReal (f x) ^ α.toReal)

theorem extendedDiffRenyiEntropy_def (α : ℝ≥0∞) (f : E → ℝ) :
    extendedDiffRenyiEntropy α f =
      if α = 0 then ENNReal.log (volume {x : E | 0 < f x})
      else if α = 1 then
        -TauCeti.boltzmannEntropy volume (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      else if α = ⊤ then -ENNReal.log (essSup (fun x : E ↦ ENNReal.ofReal (f x)) volume)
      else (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ x : E, ENNReal.ofReal (f x) ^ α.toReal) := rfl

@[simp] theorem extendedDiffRenyiEntropy_zero (f : E → ℝ) :
    extendedDiffRenyiEntropy 0 f = ENNReal.log (volume {x : E | 0 < f x}) := by
  simp [extendedDiffRenyiEntropy]

@[simp] theorem extendedDiffRenyiEntropy_one (f : E → ℝ) :
    extendedDiffRenyiEntropy 1 f =
      -TauCeti.boltzmannEntropy volume (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  simp [extendedDiffRenyiEntropy]

@[simp] theorem extendedDiffRenyiEntropy_top (f : E → ℝ) :
    extendedDiffRenyiEntropy ⊤ f =
      -ENNReal.log (essSup (fun x : E ↦ ENNReal.ofReal (f x)) volume) := by
  simp [extendedDiffRenyiEntropy]

theorem extendedDiffRenyiEntropy_of_ne {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ⊤)
    (f : E → ℝ) :
    extendedDiffRenyiEntropy α f =
      (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ x : E, ENNReal.ofReal (f x) ^ α.toReal) := by
  simp [extendedDiffRenyiEntropy, h0, h1, htop]

/-- Variance-homogeneous Euclidean Rényi entropy power
$N_\alpha(f) = \exp\bigl(\frac{2}{\dim_{\mathbb{R}} E} h_\alpha(f)\bigr) \in [0, \infty]$, guarded
to return `0` when $\dim_{\mathbb{R}} E = 0$. -/
def varianceRenyiEntropyPower (α : ℝ≥0∞) (f : E → ℝ) : ℝ≥0∞ :=
  if Module.finrank ℝ E = 0 then 0
  else EReal.exp (((2 / (Module.finrank ℝ E : ℝ) : ℝ) : EReal) * extendedDiffRenyiEntropy α f)

theorem varianceRenyiEntropyPower_def (α : ℝ≥0∞) (f : E → ℝ) :
    varianceRenyiEntropyPower α f =
      if Module.finrank ℝ E = 0 then 0
      else EReal.exp
        (((2 / (Module.finrank ℝ E : ℝ) : ℝ) : EReal) * extendedDiffRenyiEntropy α f) := rfl

/-- Measure-level extended differential Rényi entropy $h_\alpha(\mu) \in [-\infty, +\infty]$
(`EReal`) of a Borel measure $\mu$ on $E$: equals `⊥` ($-\infty$) if $\mu$ is not absolutely
continuous with respect to Lebesgue `volume`, and otherwise evaluates the order-$\alpha$ Rényi
entropy of its Radon–Nikodym derivative $\frac{d\mu}{d\mathrm{vol}}$. -/
def diffRenyiEntropyMeasure (α : ℝ≥0∞) (μ : Measure E) : EReal :=
  @ite EReal (μ ≪ volume) (Classical.propDecidable _)
    (if α = 0 then ENNReal.log (volume {x : E | 0 < μ.rnDeriv volume x})
    else if α = 1 then -TauCeti.boltzmannEntropy volume μ
    else if α = ⊤ then -ENNReal.log (essSup (μ.rnDeriv volume) volume)
    else (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ x : E, (μ.rnDeriv volume x) ^ α.toReal))
    ⊥

theorem diffRenyiEntropyMeasure_def (α : ℝ≥0∞) (μ : Measure E) :
    diffRenyiEntropyMeasure α μ =
      @ite EReal (μ ≪ volume) (Classical.propDecidable _)
        (if α = 0 then ENNReal.log (volume {x : E | 0 < μ.rnDeriv volume x})
        else if α = 1 then -TauCeti.boltzmannEntropy volume μ
        else if α = ⊤ then -ENNReal.log (essSup (μ.rnDeriv volume) volume)
        else (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
          ENNReal.log (∫⁻ x : E, (μ.rnDeriv volume x) ^ α.toReal))
        ⊥ := rfl

theorem diffRenyiEntropyMeasure_of_not_ac (α : ℝ≥0∞) {μ : Measure E} (h : ¬ μ ≪ volume) :
    diffRenyiEntropyMeasure α μ = ⊥ := by
  rw [diffRenyiEntropyMeasure_def, ite_eq_right h]

theorem diffRenyiEntropyMeasure_of_ac (α : ℝ≥0∞) {μ : Measure E} (h : μ ≪ volume) :
    diffRenyiEntropyMeasure α μ =
      if α = 0 then ENNReal.log (volume {x : E | 0 < μ.rnDeriv volume x})
      else if α = 1 then -TauCeti.boltzmannEntropy volume μ
      else if α = ⊤ then -ENNReal.log (essSup (μ.rnDeriv volume) volume)
      else (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ x : E, (μ.rnDeriv volume x) ^ α.toReal) := by
  rw [diffRenyiEntropyMeasure_def, ite_eq_left h]

/-- Measure-level variance-homogeneous Euclidean Rényi entropy power
$N_\alpha(\mu) = \exp\bigl(\frac{2}{\dim_{\mathbb{R}} E} h_\alpha(\mu)\bigr) \in [0, \infty]$,
guarded to return `0` when $\dim_{\mathbb{R}} E = 0$ (and automatically `0` when $\neg\,\mu \ll
\mathrm{vol}$). -/
def diffRenyiEntropyPowerMeasure (α : ℝ≥0∞) (μ : Measure E) : ℝ≥0∞ :=
  if Module.finrank ℝ E = 0 then 0
  else EReal.exp (((2 / (Module.finrank ℝ E : ℝ) : ℝ) : EReal) * diffRenyiEntropyMeasure α μ)

theorem diffRenyiEntropyPowerMeasure_def (α : ℝ≥0∞) (μ : Measure E) :
    diffRenyiEntropyPowerMeasure α μ =
      if Module.finrank ℝ E = 0 then 0
      else EReal.exp
        (((2 / (Module.finrank ℝ E : ℝ) : ℝ) : EReal) * diffRenyiEntropyMeasure α μ) := rfl

theorem diffRenyiEntropyPowerMeasure_of_not_ac (α : ℝ≥0∞) {μ : Measure E} (h : ¬ μ ≪ volume) :
    diffRenyiEntropyPowerMeasure α μ = 0 := by
  rw [diffRenyiEntropyPowerMeasure_def, diffRenyiEntropyMeasure_of_not_ac α h]
  split_ifs with hd
  · rfl
  · have hpos : (0 : ℝ) < 2 / (Module.finrank ℝ E : ℝ) :=
      div_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
    rw [EReal.coe_mul_bot_of_pos hpos, EReal.exp_bot]

end Definitions

section BasicIdentities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-! ### `EReal` Multiplication Helpers and Closed-Form Entropy-Power Identities -/

private lemma ereal_pos_mul_assoc {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (z : EReal) :
    (c₁ : EReal) * ((c₂ : EReal) * z) = ((c₁ * c₂ : ℝ) : EReal) * z := by
  induction z with
  | bot =>
    rcases lt_trichotomy c₂ 0 with hneg | rfl | hpos
    · rw [EReal.coe_mul_bot_of_neg hneg, EReal.coe_mul_top_of_pos hc₁,
        EReal.coe_mul_bot_of_neg (mul_neg_of_pos_of_neg hc₁ hneg)]
    · simp
    · rw [EReal.coe_mul_bot_of_pos hpos, EReal.coe_mul_bot_of_pos hc₁,
        EReal.coe_mul_bot_of_pos (mul_pos hc₁ hpos)]
  | coe r => simp [← EReal.coe_mul, mul_assoc]
  | top =>
    rcases lt_trichotomy c₂ 0 with hneg | rfl | hpos
    · rw [EReal.coe_mul_top_of_neg hneg, EReal.coe_mul_bot_of_pos hc₁,
        EReal.coe_mul_top_of_neg (mul_neg_of_pos_of_neg hc₁ hneg)]
    · simp
    · rw [EReal.coe_mul_top_of_pos hpos, EReal.coe_mul_top_of_pos hc₁,
        EReal.coe_mul_top_of_pos (mul_pos hc₁ hpos)]

private lemma ereal_pos_mul_neg {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * (-z) = ((-c : ℝ) : EReal) * z := by
  have h : (-z) = ((-1 : ℝ) : EReal) * z := by
    induction z <;> simp
  rw [h, ereal_pos_mul_assoc hc]
  simp

/-- At $\alpha = 0$ in positive dimension $d$,
$N_0(f) = \mathrm{vol}(\{x \mid 0 < f(x)\})^{2/d}$. -/
theorem varianceRenyiEntropyPower_zero_eq (hd : Module.finrank ℝ E ≠ 0) (f : E → ℝ) :
    varianceRenyiEntropyPower 0 f =
      (volume {x : E | 0 < f x}) ^ (2 / (Module.finrank ℝ E : ℝ)) := by
  rw [varianceRenyiEntropyPower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
    extendedDiffRenyiEntropy_zero, ← ENNReal.rpow_eq_exp_mul_log]

/-- At $\alpha = \infty$ in positive dimension $d$,
$N_\infty(f) = \|\max(f, 0)\|_{L^\infty}^{-2/d}$. -/
theorem varianceRenyiEntropyPower_top_eq (hd : Module.finrank ℝ E ≠ 0) (f : E → ℝ) :
    varianceRenyiEntropyPower ⊤ f =
      (essSup (fun x : E ↦ ENNReal.ofReal (f x)) volume) ^ (-2 / (Module.finrank ℝ E : ℝ)) := by
  have hc : (0 : ℝ) < 2 / (Module.finrank ℝ E : ℝ) :=
    div_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
  rw [varianceRenyiEntropyPower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
    extendedDiffRenyiEntropy_top, ereal_pos_mul_neg hc, neg_div', ← ENNReal.rpow_eq_exp_mul_log]

/-- For $\alpha \in (0, 1) \cup (1, \infty)$ in positive dimension $d$,
$N_\alpha(f) = \bigl(\int \max(f, 0)^\alpha\bigr)^{\frac{2}{d(1 - \alpha)}}$. -/
theorem varianceRenyiEntropyPower_of_ne (hd : Module.finrank ℝ E ≠ 0) {α : ℝ≥0∞}
    (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ⊤) (f : E → ℝ) :
    varianceRenyiEntropyPower α f =
      (∫⁻ x : E, ENNReal.ofReal (f x) ^ α.toReal) ^
        (2 / ((Module.finrank ℝ E : ℝ) * (1 - α.toReal))) := by
  have hc : (0 : ℝ) < 2 / (Module.finrank ℝ E : ℝ) :=
    div_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
  have hexp : 2 / (Module.finrank ℝ E : ℝ) * (1 - α.toReal)⁻¹ =
      2 / ((Module.finrank ℝ E : ℝ) * (1 - α.toReal)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [varianceRenyiEntropyPower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
    extendedDiffRenyiEntropy_of_ne h0 h1 htop, ereal_pos_mul_assoc hc, hexp,
    ← ENNReal.rpow_eq_exp_mul_log]

/-- Measure-level closed form at $\alpha = 0$ for $\mu \ll \mathrm{vol}$ and $d \ne 0$. -/
theorem diffRenyiEntropyPowerMeasure_zero_of_ac (hd : Module.finrank ℝ E ≠ 0) {μ : Measure E}
    (hac : μ ≪ volume) :
    diffRenyiEntropyPowerMeasure 0 μ =
      (volume {x : E | 0 < μ.rnDeriv volume x}) ^ (2 / (Module.finrank ℝ E : ℝ)) := by
  rw [diffRenyiEntropyPowerMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
    diffRenyiEntropyMeasure_of_ac 0 hac]
  simp [← ENNReal.rpow_eq_exp_mul_log]

/-- Measure-level closed form at $\alpha = \infty$ for $\mu \ll \mathrm{vol}$ and $d \ne 0$. -/
theorem diffRenyiEntropyPowerMeasure_top_of_ac (hd : Module.finrank ℝ E ≠ 0) {μ : Measure E}
    (hac : μ ≪ volume) :
    diffRenyiEntropyPowerMeasure ⊤ μ =
      (essSup (μ.rnDeriv volume) volume) ^ (-2 / (Module.finrank ℝ E : ℝ)) := by
  have hc : (0 : ℝ) < 2 / (Module.finrank ℝ E : ℝ) :=
    div_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
  rw [diffRenyiEntropyPowerMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
    diffRenyiEntropyMeasure_of_ac ⊤ hac]
  simp only [ENNReal.top_ne_zero, ENNReal.top_ne_one, ↓reduceIte]
  rw [ereal_pos_mul_neg hc, neg_div', ← ENNReal.rpow_eq_exp_mul_log]

/-- Measure-level closed form for $\alpha \in (0, 1) \cup (1, \infty)$ when $\mu \ll \mathrm{vol}$
and $d \ne 0$. -/
theorem diffRenyiEntropyPowerMeasure_of_ne_of_ac (hd : Module.finrank ℝ E ≠ 0) {α : ℝ≥0∞}
    (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ⊤) {μ : Measure E} (hac : μ ≪ volume) :
    diffRenyiEntropyPowerMeasure α μ =
      (∫⁻ x : E, (μ.rnDeriv volume x) ^ α.toReal) ^
        (2 / ((Module.finrank ℝ E : ℝ) * (1 - α.toReal))) := by
  have hc : (0 : ℝ) < 2 / (Module.finrank ℝ E : ℝ) :=
    div_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
  have hexp : 2 / (Module.finrank ℝ E : ℝ) * (1 - α.toReal)⁻¹ =
      2 / ((Module.finrank ℝ E : ℝ) * (1 - α.toReal)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [diffRenyiEntropyPowerMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
    diffRenyiEntropyMeasure_of_ac α hac]
  simp only [h0, h1, htop, ↓reduceIte]
  rw [ereal_pos_mul_assoc hc, hexp, ← ENNReal.rpow_eq_exp_mul_log]

/-! ### `volume`-a.e. Invariance and `renyiDiffEntropy` Compatibility -/

/-- `extendedDiffRenyiEntropy` depends on $f$ only through its positive part $\max(f, 0)$. -/
@[simp] theorem extendedDiffRenyiEntropy_max_zero (α : ℝ≥0∞) (f : E → ℝ) :
    extendedDiffRenyiEntropy α (fun x ↦ max (f x) 0) = extendedDiffRenyiEntropy α f := by
  have hpos : {x : E | 0 < max (f x) 0} = {x : E | 0 < f x} := by
    ext x; simp [lt_max_iff]
  have hof : ∀ x : E, ENNReal.ofReal (max (f x) 0) = ENNReal.ofReal (f x) := fun x ↦ by
    simp [ENNReal.ofReal_max]
  simp only [extendedDiffRenyiEntropy_def, hpos, hof]

/-- `varianceRenyiEntropyPower` depends on $f$ only through its positive part $\max(f, 0)$. -/
@[simp] theorem varianceRenyiEntropyPower_max_zero (α : ℝ≥0∞) (f : E → ℝ) :
    varianceRenyiEntropyPower α (fun x ↦ max (f x) 0) = varianceRenyiEntropyPower α f := by
  simp only [varianceRenyiEntropyPower_def, extendedDiffRenyiEntropy_max_zero]

/-- Almost-everywhere equal functions have identical `extendedDiffRenyiEntropy` for every
$\alpha \in [0, \infty]$. -/
theorem extendedDiffRenyiEntropy_congr_ae (α : ℝ≥0∞) {f g : E → ℝ} (hfg : f =ᵐ[volume] g) :
    extendedDiffRenyiEntropy α f = extendedDiffRenyiEntropy α g := by
  have hof : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] fun x ↦ ENNReal.ofReal (g x) :=
    hfg.mono fun x hx ↦ congrArg ENNReal.ofReal hx
  by_cases h0 : α = 0
  · subst h0
    simp only [extendedDiffRenyiEntropy_zero]
    congr 1
    refine measure_congr (hfg.mono fun x hx ↦ ?_)
    change (0 < f x) ↔ (0 < g x)
    rw [hx]
  by_cases h1 : α = 1
  · subst h1
    simp only [extendedDiffRenyiEntropy_one, withDensity_congr_ae hof]
  by_cases htop : α = ⊤
  · subst htop
    simp only [extendedDiffRenyiEntropy_top, essSup_congr_ae hof]
  · simp only [extendedDiffRenyiEntropy_of_ne h0 h1 htop]
    congr 2
    refine lintegral_congr_ae (hof.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]

/-- Almost-everywhere equal functions have identical `varianceRenyiEntropyPower` for every
$\alpha \in [0, \infty]$. -/
theorem varianceRenyiEntropyPower_congr_ae (α : ℝ≥0∞) {f g : E → ℝ} (hfg : f =ᵐ[volume] g) :
    varianceRenyiEntropyPower α f = varianceRenyiEntropyPower α g := by
  simp only [varianceRenyiEntropyPower_def, extendedDiffRenyiEntropy_congr_ae α hfg]

/-- Functions whose positive parts $\max(f, 0)$ and $\max(g, 0)$ agree `volume`-almost everywhere
have identical `extendedDiffRenyiEntropy` across all $\alpha \in [0, \infty]$. -/
theorem extendedDiffRenyiEntropy_congr_ae_posPart (α : ℝ≥0∞) {f g : E → ℝ}
    (hfg : (fun x ↦ max (f x) 0) =ᵐ[volume] fun x ↦ max (g x) 0) :
    extendedDiffRenyiEntropy α f = extendedDiffRenyiEntropy α g := by
  rw [← extendedDiffRenyiEntropy_max_zero α f, ← extendedDiffRenyiEntropy_max_zero α g]
  exact extendedDiffRenyiEntropy_congr_ae α hfg

/-- Functions whose positive parts $\max(f, 0)$ and $\max(g, 0)$ agree `volume`-almost everywhere
have identical `varianceRenyiEntropyPower` across all $\alpha \in [0, \infty]$. -/
theorem varianceRenyiEntropyPower_congr_ae_posPart (α : ℝ≥0∞) {f g : E → ℝ}
    (hfg : (fun x ↦ max (f x) 0) =ᵐ[volume] fun x ↦ max (g x) 0) :
    varianceRenyiEntropyPower α f = varianceRenyiEntropyPower α g := by
  simp only [varianceRenyiEntropyPower_def, extendedDiffRenyiEntropy_congr_ae_posPart α hfg]

/-- For $a > 0$, $a \ne 1$, $f \ge 0$, and $0 < \int f^a < \infty$,
`extendedDiffRenyiEntropy (ENNReal.ofReal a) f` agrees with `renyiDiffEntropy a f`. -/
theorem extendedDiffRenyiEntropy_ofReal_eq_renyiDiffEntropy {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hint : Integrable (fun x ↦ (f x) ^ a) volume)
    (hpos : 0 < ∫ x, (f x) ^ a) :
    extendedDiffRenyiEntropy (ENNReal.ofReal a) f = ((renyiDiffEntropy a f : ℝ) : EReal) := by
  have h0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have h1 : ENNReal.ofReal a ≠ 1 := by
    intro h
    exact ha1 (by simpa [ha.le] using congrArg ENNReal.toReal h)
  have htop : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlint : (∫⁻ x : E, ENNReal.ofReal (f x) ^ a) = ENNReal.ofReal (∫ x : E, (f x) ^ a) := by
    have hfun : (fun x : E ↦ ENNReal.ofReal (f x) ^ a) =
        fun x : E ↦ ENNReal.ofReal ((f x) ^ a) :=
      funext fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hf0 x) ha.le
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf0 x) a)]
  rw [extendedDiffRenyiEntropy_of_ne h0 h1 htop, ENNReal.toReal_ofReal ha.le, hlint,
    ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, renyiDiffEntropy_of_ne_one ha1]

end BasicIdentities

section Properties
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-! ### Agreement of Measure and Density Forms & `shannonDiffEntropy` Compatibility -/

/-- For every `volume`-a.e. measurable function $f : E \to \mathbb{R}$ and every $\alpha \in
[0, \infty]$, `diffRenyiEntropyMeasure` of `volume.withDensity (ENNReal.ofReal ∘ f)` coincides
with `extendedDiffRenyiEntropy α f`. -/
theorem diffRenyiEntropyMeasure_withDensity_ofReal (α : ℝ≥0∞) {f : E → ℝ}
    (hf : AEMeasurable f volume) :
    diffRenyiEntropyMeasure α (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      extendedDiffRenyiEntropy α f := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity₀ volume hf.ennreal_ofReal
  rw [diffRenyiEntropyMeasure_of_ac α hac, extendedDiffRenyiEntropy_def]
  split_ifs with h0 h1 htop
  · congr 1
    refine measure_congr (hrn.mono fun x hx ↦ ?_)
    change (0 < μ.rnDeriv volume x) ↔ (0 < f x)
    rw [hx, ENNReal.ofReal_pos]
  · rfl
  · rw [essSup_congr_ae hrn]
  · congr 2
    refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]

/-- For every `volume`-a.e. measurable function $f : E \to \mathbb{R}$ and every $\alpha \in
[0, \infty]$, `diffRenyiEntropyPowerMeasure` of `volume.withDensity (ENNReal.ofReal ∘ f)`
coincides with `varianceRenyiEntropyPower α f`. -/
theorem diffRenyiEntropyPowerMeasure_withDensity_ofReal (α : ℝ≥0∞) {f : E → ℝ}
    (hf : AEMeasurable f volume) :
    diffRenyiEntropyPowerMeasure α (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      varianceRenyiEntropyPower α f := by
  simp only [diffRenyiEntropyPowerMeasure_def, varianceRenyiEntropyPower_def,
    diffRenyiEntropyMeasure_withDensity_ofReal α hf]

/-- Conversely, for any $\sigma$-finite $\mu \ll \mathrm{vol}$, `diffRenyiEntropyMeasure α μ`
coincides with `extendedDiffRenyiEntropy α (fun x ↦ (μ.rnDeriv volume x).toReal)`. -/
theorem diffRenyiEntropyMeasure_eq_extendedDiffRenyiEntropy_rnDeriv (α : ℝ≥0∞) {μ : Measure E}
    [SigmaFinite μ] (hac : μ ≪ volume) :
    diffRenyiEntropyMeasure α μ =
      extendedDiffRenyiEntropy α (fun x ↦ (μ.rnDeriv volume x).toReal) := by
  have hmeas : Measurable fun x : E ↦ (μ.rnDeriv volume x).toReal :=
    (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hlt : ∀ᵐ x ∂volume, μ.rnDeriv volume x < ⊤ := Measure.rnDeriv_lt_top μ volume
  have hae : (fun x ↦ ENNReal.ofReal (μ.rnDeriv volume x).toReal) =ᵐ[volume] μ.rnDeriv volume :=
    hlt.mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne
  have hμ : volume.withDensity (fun x ↦ ENNReal.ofReal (μ.rnDeriv volume x).toReal) = μ := by
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq μ volume hac]
  rw [← diffRenyiEntropyMeasure_withDensity_ofReal α hmeas.aemeasurable, hμ]

/-- For any $\sigma$-finite $\mu \ll \mathrm{vol}$, `diffRenyiEntropyPowerMeasure α μ` coincides
with `varianceRenyiEntropyPower α (fun x ↦ (μ.rnDeriv volume x).toReal)`. -/
theorem diffRenyiEntropyPowerMeasure_eq_varianceRenyiEntropyPower_rnDeriv (α : ℝ≥0∞)
    {μ : Measure E} [SigmaFinite μ] (hac : μ ≪ volume) :
    diffRenyiEntropyPowerMeasure α μ =
      varianceRenyiEntropyPower α (fun x ↦ (μ.rnDeriv volume x).toReal) := by
  simp only [diffRenyiEntropyPowerMeasure_def, varianceRenyiEntropyPower_def,
    diffRenyiEntropyMeasure_eq_extendedDiffRenyiEntropy_rnDeriv α hac]

/-- When $f \ge 0$ is a.e. measurable and $f \log f$ is Lebesgue-integrable,
`extendedDiffRenyiEntropy 1 f` equals `shannonDiffEntropy f` (`-∫ x, f x * log (f x)`). -/
theorem extendedDiffRenyiEntropy_one_of_integrable {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f)
    (hfm : AEMeasurable f volume)
    (hint : Integrable (fun x : E ↦ f x * Real.log (f x)) volume) :
    extendedDiffRenyiEntropy 1 f = ((shannonDiffEntropy f : ℝ) : EReal) := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hrn : (fun x ↦ (μ.rnDeriv volume x).toReal) =ᵐ[volume] f := by
    filter_upwards [Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal, hf0] with x hx hfx
    rw [hx, ENNReal.toReal_ofReal hfx]
  have hint_rn : Integrable
      (fun x ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal) volume := by
    refine hint.congr (hrn.symm.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
  rw [extendedDiffRenyiEntropy_one, TauCeti.boltzmannEntropy_of_integrable hac hint_rn]
  have hint_eq : (∫ x, (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal) =
      ∫ x, f x * Real.log (f x) := by
    refine integral_congr_ae (hrn.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
  rw [hint_eq, ← EReal.coe_neg, shannonDiffEntropy_def]

/-- Under integrability of $f \log f$ and positive dimension, `varianceRenyiEntropyPower 1 f`
coincides with `ENNReal.ofReal (shannonEntropyPower f)`. -/
theorem varianceRenyiEntropyPower_one_of_integrable (hd : Module.finrank ℝ E ≠ 0) {f : E → ℝ}
    (hf0 : 0 ≤ᵐ[volume] f) (hfm : AEMeasurable f volume)
    (hint : Integrable (fun x : E ↦ f x * Real.log (f x)) volume) :
    varianceRenyiEntropyPower 1 f = ENNReal.ofReal (shannonEntropyPower f) := by
  rw [varianceRenyiEntropyPower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd,
    extendedDiffRenyiEntropy_one_of_integrable hf0 hfm hint, ← EReal.coe_mul, EReal.exp_coe,
    shannonEntropyPower_of_finrank_pos (Nat.pos_of_ne_zero hd)]

/-! ### Linear-Isometry Invariance, Spatial Dilation, and Scalar Rescaling -/

/-- Linear-isometry invariance of `extendedDiffRenyiEntropy` across all $\alpha \in [0, \infty]$. -/
theorem extendedDiffRenyiEntropy_comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (α : ℝ≥0∞) {f : E → ℝ} (hf : AEMeasurable f volume) (e : F ≃ₗᵢ[ℝ] E) :
    extendedDiffRenyiEntropy α (f ∘ e) = extendedDiffRenyiEntropy α f := by
  have hmp : MeasurePreserving e (volume : Measure F) (volume : Measure E) := e.measurePreserving
  have hfe : AEMeasurable (f ∘ e) volume :=
    hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  by_cases h0 : α = 0
  · subst h0
    simp only [extendedDiffRenyiEntropy_zero]
    congr 1
    exact hmp.measure_preimage_emb e.toHomeomorph.measurableEmbedding {x : E | 0 < f x}
  by_cases h1 : α = 1
  · subst h1
    simp only [extendedDiffRenyiEntropy_one]
    congr 1
    have hnnE : (fun x : E ↦ ENNReal.ofReal (f x)) = fun x ↦ ((f x).toNNReal : ℝ≥0∞) := rfl
    have hnnF : (fun x : F ↦ ENNReal.ofReal ((f ∘ e) x)) =
        fun x ↦ (((f ∘ e) x).toNNReal : ℝ≥0∞) := rfl
    rw [hnnE, hnnF, TauCeti.boltzmannEntropy_withDensity hfe.real_toNNReal,
      TauCeti.boltzmannEntropy_withDensity hf.real_toNNReal]
    have hpos : (∫⁻ a : F, ENNReal.ofReal
        (((f (e a)).toNNReal : ℝ) * Real.log ((f (e a)).toNNReal : ℝ)) ∂volume) =
        ∫⁻ a : E, ENNReal.ofReal (((f a).toNNReal : ℝ) * Real.log ((f a).toNNReal : ℝ)) ∂volume :=
      (hmp.lintegral_map_equiv
        (fun y : E ↦ ENNReal.ofReal (((f y).toNNReal : ℝ) * Real.log ((f y).toNNReal : ℝ)))
        e.toHomeomorph.toMeasurableEquiv).symm
    have hneg : (∫⁻ a : F, ENNReal.ofReal
        (-(((f (e a)).toNNReal : ℝ) * Real.log ((f (e a)).toNNReal : ℝ))) ∂volume) =
        ∫⁻ a : E, ENNReal.ofReal
          (-(((f a).toNNReal : ℝ) * Real.log ((f a).toNNReal : ℝ))) ∂volume :=
      (hmp.lintegral_map_equiv
        (fun y : E ↦ ENNReal.ofReal (-(((f y).toNNReal : ℝ) * Real.log ((f y).toNNReal : ℝ))))
        e.toHomeomorph.toMeasurableEquiv).symm
    by_cases htop_pos : ∫⁻ y : E, ENNReal.ofReal
        (((f y).toNNReal : ℝ) * Real.log ((f y).toNNReal : ℝ)) ∂volume = ∞
    · rw [TauCeti.potentialEnergy_eq_top_iff.mpr
          (by simpa [Function.comp_apply] using hpos.trans htop_pos),
        TauCeti.potentialEnergy_eq_top_iff.mpr htop_pos]
    · have htop_posF : (∫⁻ x : F, ENNReal.ofReal
          ((((f ∘ e) x).toNNReal : ℝ) * Real.log (((f ∘ e) x).toNNReal : ℝ)) ∂volume) ≠ ∞ := by
        simpa [Function.comp_apply] using hpos.trans_ne htop_pos
      rw [TauCeti.potentialEnergy_of_lintegral_ne_top htop_posF,
        TauCeti.potentialEnergy_of_lintegral_ne_top htop_pos]
      simp only [Function.comp_apply, hpos, hneg]
  by_cases htop : α = ⊤
  · subst htop
    simp only [extendedDiffRenyiEntropy_top]
    congr 2
    change essSup ((fun x : E ↦ ENNReal.ofReal (f x)) ∘ e) volume =
      essSup (fun x : E ↦ ENNReal.ofReal (f x)) volume
    have hmap : Measure.map e (volume : Measure F) = (volume : Measure E) := hmp.map_eq
    rw [← hmap, essSup_map_measure (by simpa [hmap] using hf.ennreal_ofReal)
      e.continuous.aemeasurable]
  · simp only [extendedDiffRenyiEntropy_of_ne h0 h1 htop]
    congr 2
    exact (hmp.lintegral_map_equiv (fun y : E ↦ ENNReal.ofReal (f y) ^ α.toReal)
      e.toHomeomorph.toMeasurableEquiv).symm

/-- Linear-isometry invariance of `varianceRenyiEntropyPower` across all
$\alpha \in [0, \infty]$. -/
theorem varianceRenyiEntropyPower_comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (α : ℝ≥0∞) {f : E → ℝ} (hf : AEMeasurable f volume) (e : F ≃ₗᵢ[ℝ] E) :
    varianceRenyiEntropyPower α (f ∘ e) = varianceRenyiEntropyPower α f := by
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq
  simp only [varianceRenyiEntropyPower_def, hdim,
    extendedDiffRenyiEntropy_comp_linearIsometryEquiv α hf e]

private lemma haveLebesgueDecomposition_map_measurableEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (e : E ≃ᵐ F) (hmp : MeasurePreserving e (volume : Measure E) (volume : Measure F))
    {μ : Measure E} (h : μ.HaveLebesgueDecomposition volume) :
    (Measure.map e μ).HaveLebesgueDecomposition volume := by
  obtain ⟨⟨s, g⟩, hg, hs, hμ⟩ := h.lebesgue_decomposition
  dsimp only at hg hs hμ
  refine ⟨⟨Measure.map e s, g ∘ e.symm⟩, hg.comp e.symm.measurable, ?_, ?_⟩
  · rw [← hmp.map_eq]
    exact e.measurableEmbedding.mutuallySingular_map hs
  · dsimp only
    rw [hμ, Measure.map_add _ _ e.measurable]
    congr 1
    ext t ht
    rw [e.measurableEmbedding.map_apply, withDensity_apply _ (e.measurable ht),
      withDensity_apply _ ht, ← hmp.map_eq,
      setLIntegral_map ht (hg.comp e.symm.measurable) e.measurable]
    simp [Function.comp_apply]

private lemma rnDeriv_map_measurableEquiv_of_ac {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (e : E ≃ᵐ F) (hmp : MeasurePreserving e (volume : Measure E) (volume : Measure F))
    {μ : Measure E} (hac : μ ≪ volume) :
    (fun x ↦ (Measure.map e μ).rnDeriv volume (e x)) =ᵐ[volume] μ.rnDeriv volume := by
  have hac_map : Measure.map e μ ≪ volume := by
    rw [← hmp.map_eq]
    exact e.measurableEmbedding.absolutelyContinuous_map hac
  have hmp_symm : MeasurePreserving e.symm (volume : Measure F) (volume : Measure E) :=
    hmp.symm e
  by_cases hld : μ.HaveLebesgueDecomposition volume
  · have : μ.HaveLebesgueDecomposition volume := hld
    have : (Measure.map e μ).HaveLebesgueDecomposition volume :=
      haveLebesgueDecomposition_map_measurableEquiv e hmp hld
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((Measure.measurable_rnDeriv _ _).comp e.measurable)
      (Measure.measurable_rnDeriv _ _) fun s hs _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv hac s]
    have hs_eq : s = e ⁻¹' (e '' s) := by rw [e.injective.preimage_image]
    have hms_img : MeasurableSet (e '' s) := e.measurableEmbedding.measurableSet_image.mpr hs
    rw [hs_eq, ← setLIntegral_map hms_img (Measure.measurable_rnDeriv _ _) e.measurable,
      hmp.map_eq, Measure.setLIntegral_rnDeriv hac_map (e '' s),
      e.measurableEmbedding.map_apply, ← hs_eq]
  · have hld_map : ¬ (Measure.map e μ).HaveLebesgueDecomposition volume := fun hm ↦ by
      have hback := haveLebesgueDecomposition_map_measurableEquiv e.symm hmp_symm hm
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
        Measure.map_id] at hback
      exact hld hback
    rw [Measure.rnDeriv_of_not_haveLebesgueDecomposition hld,
      Measure.rnDeriv_of_not_haveLebesgueDecomposition hld_map]
    rfl

private lemma diffRenyiEntropyMeasure_map_measurableEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (α : ℝ≥0∞) (e : E ≃ᵐ F)
    (hmp : MeasurePreserving e (volume : Measure E) (volume : Measure F)) (μ : Measure E) :
    diffRenyiEntropyMeasure α (Measure.map e μ) = diffRenyiEntropyMeasure α μ := by
  have hmp_symm : MeasurePreserving e.symm (volume : Measure F) (volume : Measure E) :=
    hmp.symm e
  have hac_iff : Measure.map e μ ≪ volume ↔ μ ≪ volume := by
    constructor
    · intro hm
      have hb : Measure.map e.symm (Measure.map e μ) ≪ Measure.map e.symm volume :=
        e.symm.measurableEmbedding.absolutelyContinuous_map hm
      simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
        hmp_symm.map_eq] using hb
    · intro hm
      rw [← hmp.map_eq]
      exact e.measurableEmbedding.absolutelyContinuous_map hm
  by_cases hac : μ ≪ volume
  · have hac_map : Measure.map e μ ≪ volume := hac_iff.mpr hac
    have hrn := rnDeriv_map_measurableEquiv_of_ac e hmp hac
    rw [diffRenyiEntropyMeasure_of_ac α hac_map, diffRenyiEntropyMeasure_of_ac α hac]
    split_ifs with h0 h1 htop
    · congr 1
      have hmeas_set : MeasurableSet {y : F | 0 < (Measure.map e μ).rnDeriv volume y} :=
        measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
      rw [← hmp.measure_preimage hmeas_set.nullMeasurableSet]
      refine measure_congr (hrn.mono fun x hx ↦ ?_)
      dsimp only at hx
      change (0 < (Measure.map e μ).rnDeriv volume (e x)) ↔ 0 < μ.rnDeriv volume x
      rw [hx]
    · congr 1
      rw [TauCeti.boltzmannEntropy_def, TauCeti.boltzmannEntropy_def,
        TauCeti.internalEnergy_of_absolutelyContinuous hac_map,
        TauCeti.internalEnergy_of_absolutelyContinuous hac]
      let U : ℝ → ℝ := fun r ↦ r * Real.log r
      have hpos : (∫⁻ y : F, ENNReal.ofReal (U ((Measure.map e μ).rnDeriv volume y).toReal)) =
          ∫⁻ x : E, ENNReal.ofReal (U (μ.rnDeriv volume x).toReal) := by
        refine (hmp.lintegral_map_equiv
          (fun y : F ↦ ENNReal.ofReal (U ((Measure.map e μ).rnDeriv volume y).toReal)) e).trans ?_
        refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx]
      have hneg : (∫⁻ y : F, ENNReal.ofReal (-U ((Measure.map e μ).rnDeriv volume y).toReal)) =
          ∫⁻ x : E, ENNReal.ofReal (-U (μ.rnDeriv volume x).toReal) := by
        refine (hmp.lintegral_map_equiv
          (fun y : F ↦ ENNReal.ofReal (-U ((Measure.map e μ).rnDeriv volume y).toReal)) e).trans ?_
        refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx]
      by_cases ht : (∫⁻ x : E, ENNReal.ofReal (U (μ.rnDeriv volume x).toReal)) = ⊤
      · rw [TauCeti.potentialEnergy_eq_top_iff.mpr (hpos.trans ht),
          TauCeti.potentialEnergy_eq_top_iff.mpr ht]
      · rw [TauCeti.potentialEnergy_of_lintegral_ne_top (hpos.trans_ne ht),
          TauCeti.potentialEnergy_of_lintegral_ne_top ht, hpos, hneg]
    · congr 2
      have hess1 : essSup ((Measure.map e μ).rnDeriv volume) (Measure.map e volume) =
          essSup (((Measure.map e μ).rnDeriv volume) ∘ e) volume :=
        essSup_map_measure
          (by rw [hmp.map_eq]; exact (Measure.measurable_rnDeriv _ _).aemeasurable)
          e.measurable.aemeasurable
      rw [hmp.map_eq] at hess1
      exact hess1.trans (essSup_congr_ae hrn)
    · congr 2
      refine (hmp.lintegral_map_equiv
        (fun y : F ↦ ((Measure.map e μ).rnDeriv volume y) ^ α.toReal) e).trans ?_
      refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx]
  · rw [diffRenyiEntropyMeasure_of_not_ac α (hac_iff.not.mpr hac),
      diffRenyiEntropyMeasure_of_not_ac α hac]

/-- Measure-level linear-isometry invariance of `diffRenyiEntropyMeasure`: for every linear
isometry equivalence $e : E \simeq_{\ell_i} F$, every Borel measure $\mu$ on `E`, and every
$\alpha \in [0, \infty]$, $h_\alpha(e_* \mu) = h_\alpha(\mu)$. -/
theorem diffRenyiEntropyMeasure_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (α : ℝ≥0∞) (e : E ≃ₗᵢ[ℝ] F) (μ : Measure E) :
    diffRenyiEntropyMeasure α (Measure.map e μ) = diffRenyiEntropyMeasure α μ :=
  diffRenyiEntropyMeasure_map_measurableEquiv α e.toHomeomorph.toMeasurableEquiv
    e.measurePreserving μ

/-- Measure-level linear-isometry invariance of `diffRenyiEntropyPowerMeasure`: for every linear
isometry equivalence $e : E \simeq_{\ell_i} F$, every Borel measure $\mu$ on `E`, and every
$\alpha \in [0, \infty]$, $N_\alpha(e_* \mu) = N_\alpha(\mu)$. -/
theorem diffRenyiEntropyPowerMeasure_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (α : ℝ≥0∞) (e : E ≃ₗᵢ[ℝ] F) (μ : Measure E) :
    diffRenyiEntropyPowerMeasure α (Measure.map e μ) = diffRenyiEntropyPowerMeasure α μ := by
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := e.symm.toLinearEquiv.finrank_eq
  simp only [diffRenyiEntropyPowerMeasure_def, hdim,
    diffRenyiEntropyMeasure_map_linearIsometryEquiv α e μ]

/-- Measure-level translation invariance of `diffRenyiEntropyMeasure`: for every shift $v \in E$,
every Borel measure $\mu$ on `E`, and every $\alpha \in [0, \infty]$,
$h_\alpha((x \mapsto x + v)_* \mu) = h_\alpha(\mu)$. -/
theorem diffRenyiEntropyMeasure_map_add_right (α : ℝ≥0∞) (v : E) (μ : Measure E) :
    diffRenyiEntropyMeasure α (Measure.map (fun x ↦ x + v) μ) = diffRenyiEntropyMeasure α μ :=
  diffRenyiEntropyMeasure_map_measurableEquiv α (Homeomorph.addRight v).toMeasurableEquiv
    (measurePreserving_add_right volume v) μ

/-- Measure-level translation invariance of `diffRenyiEntropyPowerMeasure`: for every shift
$v \in E$, every Borel measure $\mu$ on `E`, and every $\alpha \in [0, \infty]$,
$N_\alpha((x \mapsto x + v)_* \mu) = N_\alpha(\mu)$. -/
theorem diffRenyiEntropyPowerMeasure_map_add_right (α : ℝ≥0∞) (v : E) (μ : Measure E) :
    diffRenyiEntropyPowerMeasure α (Measure.map (fun x ↦ x + v) μ) =
      diffRenyiEntropyPowerMeasure α μ := by
  simp only [diffRenyiEntropyPowerMeasure_def, diffRenyiEntropyMeasure_map_add_right α v μ]

/-- Density-level translation invariance of `extendedDiffRenyiEntropy`: for every a.e.-measurable
$f : E \to \mathbb{R}$, shift $v \in E$, and $\alpha \in [0, \infty]$,
$h_\alpha(x \mapsto f(x + v)) = h_\alpha(f)$. -/
theorem extendedDiffRenyiEntropy_comp_add_right (α : ℝ≥0∞) {f : E → ℝ}
    (hf : AEMeasurable f volume) (v : E) :
    extendedDiffRenyiEntropy α (fun x ↦ f (x + v)) = extendedDiffRenyiEntropy α f := by
  have hf_shift : AEMeasurable (fun x : E ↦ f (x + v)) volume :=
    hf.comp_quasiMeasurePreserving (measurePreserving_add_right volume v).quasiMeasurePreserving
  have hmap_wd : Measure.map (fun x : E ↦ x + (-v))
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (f (y + v)) := by
    ext s hs
    have hmeas_add : Measurable fun x : E ↦ x + (-v) := measurable_add_const (-v)
    rw [Measure.map_apply hmeas_add hs, withDensity_apply _ (hs.preimage hmeas_add),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage hmeas_add),
      ← lintegral_indicator hs]
    have hind : ((fun x : E ↦ x + (-v)) ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (f x)) =
        fun x ↦ s.indicator (fun y ↦ ENNReal.ofReal (f (y + v))) (x + (-v)) := by
      ext x
      by_cases hx : x + (-v) ∈ s <;> simp [hx]
    rw [hind]
    exact (measurePreserving_add_right volume (-v)).lintegral_comp_emb
      (Homeomorph.addRight (-v)).measurableEmbedding _
  rw [← diffRenyiEntropyMeasure_withDensity_ofReal α hf_shift, ← hmap_wd,
    diffRenyiEntropyMeasure_map_add_right α (-v),
    diffRenyiEntropyMeasure_withDensity_ofReal α hf]

/-- Density-level translation invariance of `varianceRenyiEntropyPower`: for every a.e.-measurable
$f : E \to \mathbb{R}$, shift $v \in E$, and $\alpha \in [0, \infty]$,
$N_\alpha(x \mapsto f(x + v)) = N_\alpha(f)$. -/
theorem varianceRenyiEntropyPower_comp_add_right (α : ℝ≥0∞) {f : E → ℝ}
    (hf : AEMeasurable f volume) (v : E) :
    varianceRenyiEntropyPower α (fun x ↦ f (x + v)) = varianceRenyiEntropyPower α f := by
  simp only [varianceRenyiEntropyPower_def, extendedDiffRenyiEntropy_comp_add_right α hf v]

end Properties

end InformationTheory
end

