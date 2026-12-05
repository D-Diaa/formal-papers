module

public import PaperLib.Analysis.Complex.PoissonKernelUHP
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay

/-!
# Upper Half-Plane Bloch, Little Bloch, $\mathrm{BMOA}$, and $\mathrm{VMOA}$ Spaces

This module defines the upper half-plane Bloch space $B(\mathbb{H})$, little Bloch space
$B_0(\mathbb{H})$, and the spaces $\mathrm{BMOA}(\mathbb{H})$ and $\mathrm{VMOA}(\mathbb{H})$ of
holomorphic functions on $\mathbb{H} = \{z \in \mathbb{C} : 0 < \mathrm{Im}\, z\}$ whose derivative
induces a Carleson (respectively, vanishing Carleson) energy measure
$\|\Phi'(z)\|^2\,\mathrm{Im}\,z\,dx\,dy$.

## Main declarations

- `Complex.IsBlochUHP`, `Complex.IsLittleBlochUHP`, `Complex.carlesonEnergyUHP`,
  `Complex.carlesonEnergyUHP_eq_setLIntegral_prod`, `Complex.IsBMOAUHP`, `Complex.IsVMOAUHP`.
- `Complex.norm_deriv_sq_le_carlesonEnergyUHP`: Cauchy/Bergman mean-value inequality on
  $\mathbb{H}$.
- `Complex.IsBMOAUHP.isBlochUHP`, `Complex.IsVMOAUHP.isLittleBlochUHP`,
  `Complex.IsVMOAUHP.mem_bmoa_inter_littleBloch`: continuous inclusions
  $\mathrm{BMOA}(\mathbb{H}) \subseteq B(\mathbb{H})$ and
  $\mathrm{VMOA}(\mathbb{H}) \subseteq \mathrm{BMOA}(\mathbb{H}) \cap B_0(\mathbb{H})$.
- `Complex.carlesonEnergyUHP_le_of_bounded_im`, `Complex.isBMOAUHP_of_bounded_im`,
  `Complex.lintegral_logDeriv_sq_mul_im_le_of_bounded_im`: holomorphic functions on $\mathbb{H}$
  with bounded imaginary part lie in $\mathrm{BMOA}(\mathbb{H})$ with explicit constant $92 M^2$.
- `Complex.IsBlochUHP.add`, `Complex.IsBlochUHP.const_mul`, `Complex.IsLittleBlochUHP.add`,
  `Complex.IsLittleBlochUHP.const_mul`, `Complex.IsBMOAUHP.add`, `Complex.IsBMOAUHP.const_mul`,
  `Complex.IsVMOAUHP.add`, `Complex.IsVMOAUHP.const_mul`: linear-subspace closure.
- `Complex.isVMOAUHP_const`, `Complex.isBMOAUHP_log`, `Complex.not_isLittleBlochUHP_log`,
  `Complex.not_isVMOAUHP_log`, `Complex.not_isBlochUHP_id`, `Complex.not_isBMOAUHP_id`: canonical
  positive and negative witnesses.
-/

open MeasureTheory Filter Topology Set Metric InnerProductSpace
open scoped ENNReal NNReal Real

namespace Complex

open PaperLib.Analysis.Complex

@[expose] public section

/-- A holomorphic function $\Phi$ on $\{z \in \mathbb{C} : 0 < \mathrm{Im}\,z\}$ is a Bloch
function ($\Phi \in B(\mathbb{H})$) if $\sup_{z \in \mathbb{H}} (\mathrm{Im}\,z)\|\Phi'(z)\| <
\infty$. -/
def IsBlochUHP (Φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} ∧ ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im * ‖deriv Φ z‖ ≤ M

lemma isBlochUHP_def (Φ : ℂ → ℂ) :
    IsBlochUHP Φ = (DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} ∧
      ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im * ‖deriv Φ z‖ ≤ M) := rfl

@[simp, grind =]
lemma isBlochUHP_iff {Φ : ℂ → ℂ} :
    IsBlochUHP Φ ↔ DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} ∧
      ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im * ‖deriv Φ z‖ ≤ M := Iff.rfl

/-- A Bloch function $\Phi \in B(\mathbb{H})$ belongs to the little Bloch space $B_0(\mathbb{H})$
if $\lim_{\mathrm{Im}\,z \to 0^+} (\mathrm{Im}\,z)\|\Phi'(z)\| = 0$ uniformly in
$\mathrm{Re}\,z$. -/
def IsLittleBlochUHP (Φ : ℂ → ℂ) : Prop :=
  IsBlochUHP Φ ∧ ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, 0 < z.im → z.im < δ → z.im * ‖deriv Φ z‖ < ε

lemma isLittleBlochUHP_def (Φ : ℂ → ℂ) :
    IsLittleBlochUHP Φ = (IsBlochUHP Φ ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, 0 < z.im → z.im < δ → z.im * ‖deriv Φ z‖ < ε) := rfl

@[simp, grind =]
lemma isLittleBlochUHP_iff {Φ : ℂ → ℂ} :
    IsLittleBlochUHP Φ ↔ IsBlochUHP Φ ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, 0 < z.im → z.im < δ → z.im * ‖deriv Φ z‖ < ε := Iff.rfl

/-- Carleson tent energy $\iint_{Q([a,b])} \|\Phi'(z)\|^2\,\mathrm{Im}\,z\,dA(z)$ of $\Phi$ over
`PaperLib.Analysis.Complex.carlesonTent a b`. -/
noncomputable def carlesonEnergyUHP (Φ : ℂ → ℂ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in carlesonTent a b, ENNReal.ofReal (‖deriv Φ z‖ ^ 2 * z.im)

lemma carlesonEnergyUHP_def (Φ : ℂ → ℂ) (a b : ℝ) :
    carlesonEnergyUHP Φ a b =
      ∫⁻ z in carlesonTent a b, ENNReal.ofReal (‖deriv Φ z‖ ^ 2 * z.im) := rfl

/-- A holomorphic function $\Phi$ on $\mathbb{H}$ belongs to $\mathrm{BMOA}(\mathbb{H})$ if the
measure $\|\Phi'(z)\|^2\,\mathrm{Im}\,z\,dx\,dy$ satisfies a uniform Carleson tent bound over all
nondegenerate intervals $[a, b] \subset \mathbb{R}$. -/
def IsBMOAUHP (Φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a < b → carlesonEnergyUHP Φ a b ≤ ENNReal.ofReal (C * (b - a))

lemma isBMOAUHP_def (Φ : ℂ → ℂ) :
    IsBMOAUHP Φ = (DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a b : ℝ, a < b → carlesonEnergyUHP Φ a b ≤ ENNReal.ofReal (C * (b - a))) := rfl

@[simp, grind =]
lemma isBMOAUHP_iff {Φ : ℂ → ℂ} :
    IsBMOAUHP Φ ↔ DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a b : ℝ, a < b → carlesonEnergyUHP Φ a b ≤ ENNReal.ofReal (C * (b - a)) := Iff.rfl

/-- A function $\Phi \in \mathrm{BMOA}(\mathbb{H})$ belongs to $\mathrm{VMOA}(\mathbb{H})$ if its
Carleson tent energy ratio vanishes uniformly as $b - a \to 0^+$. -/
def IsVMOAUHP (Φ : ℂ → ℂ) : Prop :=
  IsBMOAUHP Φ ∧ ∀ ε > 0, ∃ δ > 0, ∀ a b : ℝ, a < b → b - a < δ →
    carlesonEnergyUHP Φ a b ≤ ENNReal.ofReal (ε * (b - a))

lemma isVMOAUHP_def (Φ : ℂ → ℂ) :
    IsVMOAUHP Φ = (IsBMOAUHP Φ ∧ ∀ ε > 0, ∃ δ > 0, ∀ a b : ℝ, a < b → b - a < δ →
      carlesonEnergyUHP Φ a b ≤ ENNReal.ofReal (ε * (b - a))) := rfl

@[simp, grind =]
lemma isVMOAUHP_iff {Φ : ℂ → ℂ} :
    IsVMOAUHP Φ ↔ IsBMOAUHP Φ ∧ ∀ ε > 0, ∃ δ > 0, ∀ a b : ℝ, a < b → b - a < δ →
      carlesonEnergyUHP Φ a b ≤ ENNReal.ofReal (ε * (b - a)) := Iff.rfl

end

public section

private lemma isOpen_uhp : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

/-- Tonelli product representation of `Complex.carlesonEnergyUHP` over
$[a, b] \times (0, b - a]$. -/
theorem carlesonEnergyUHP_eq_setLIntegral_prod (Φ : ℂ → ℂ) (a b : ℝ) :
    carlesonEnergyUHP Φ a b = ∫⁻ y in Ioc 0 (b - a), ∫⁻ x in Icc a b,
      ENNReal.ofReal (‖deriv Φ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * y) := by
  rw [carlesonEnergyUHP_def]
  have hmp : MeasurePreserving measurableEquivRealProd.symm
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) volume := by
    rw [← Measure.volume_eq_prod]; exact volume_preserving_equiv_real_prod.symm
  have hpre : measurableEquivRealProd.symm ⁻¹' carlesonTent a b =
      Icc a b ×ˢ Ioc 0 (b - a) := by
    ext ⟨x, y⟩; simp [mem_carlesonTent, measurableEquivRealProd_symm_apply, and_assoc]
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (‖deriv Φ (measurableEquivRealProd.symm p)‖ ^ 2 *
        (measurableEquivRealProd.symm p).im)) :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_deriv Φ).comp measurableEquivRealProd.symm.measurable).norm.pow_const 2).mul
        (Complex.continuous_im.measurable.comp measurableEquivRealProd.symm.measurable))
  rw [← hmp.setLIntegral_comp_preimage_emb measurableEquivRealProd.symm.measurableEmbedding,
    hpre, setLIntegral_prod_symm _ hf_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun y _ ↦
    setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [(Complex.ext (by simp) (by simp) : measurableEquivRealProd.symm (x, y) = x + y * I)]; simp

/-- Cauchy/Bergman mean-value inequality on the upper half-plane: for any holomorphic function
$\Phi$ on $\{z \in \mathbb{C} : 0 < \mathrm{Im}\, z\}$ and any point $z$ with $0 < \mathrm{Im}\,z$,
$(\mathrm{Im}\,z)^3 \|\Phi'(z)\|^2 \le \frac{32}{\pi} \iint_{Q([x - y, x + y])}
\|\Phi'(w)\|^2\,\mathrm{Im}\,w\,dA(w)$ where $z = x + iy$. -/
theorem norm_deriv_sq_le_carlesonEnergyUHP {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im}) {z : ℂ} (hz : 0 < z.im) :
    ENNReal.ofReal (z.im ^ 3 * ‖deriv Φ z‖ ^ 2) ≤
      ENNReal.ofReal (32 / Real.pi) * carlesonEnergyUHP Φ (z.re - z.im) (z.re + z.im) := by
  set r : ℝ := z.im / 2 with hr_def
  have hr : 0 < r := half_pos hz
  have hsub_uhp : closedBall z r ⊆ {w : ℂ | 0 < w.im} := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    have him := abs_le.mp ((by simp : |w.im - z.im| = |(w - z).im|).trans_le
      ((abs_im_le_norm (w - z)).trans hw))
    change 0 < w.im; linarith [him.1]
  have hd_harm : HarmonicOnNhd (deriv Φ) (closedBall z r) := fun w hw ↦
    ((hΦ.analyticOnNhd isOpen_uhp).deriv w (hsub_uhp hw)).harmonicAt
  have hmvi := hd_harm.measureReal_ball_mul_norm_sq_le_setIntegral (μ := volume)
  have hvol : (volume : Measure ℂ).real (ball z r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
  rw [hvol] at hmvi
  have hint_ball : IntegrableOn (fun w : ℂ ↦ ‖deriv Φ w‖ ^ 2) (ball z r) :=
    ((hd_harm.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hball_tent : ball z r ⊆ carlesonTent (z.re - z.im) (z.re + z.im) := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have hre := abs_le.mp ((by simp : |w.re - z.re| = |(w - z).re|).trans_le
      ((abs_re_le_norm (w - z)).trans hw.le))
    have him := abs_le.mp ((by simp : |w.im - z.im| = |(w - z).im|).trans_le
      ((abs_im_le_norm (w - z)).trans hw.le))
    rw [mem_carlesonTent]
    exact ⟨by linarith [hre.1, hr_def], by linarith [hre.2, hr_def],
      by linarith [him.1, hr_def], by linarith [him.2, hr_def]⟩
  have hw_im : ∀ w ∈ ball z r, r ≤ w.im := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have him := abs_le.mp ((by simp : |w.im - z.im| = |(w - z).im|).trans_le
      ((abs_im_le_norm (w - z)).trans hw.le))
    linarith [him.1, hr_def]
  have hreal_bound : z.im ^ 3 * ‖deriv Φ z‖ ^ 2 ≤
      (32 / Real.pi) * (r * ∫ w in ball z r, ‖deriv Φ w‖ ^ 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnonneg : 0 ≤ ∫ w in ball z r, ‖deriv Φ w‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    calc z.im ^ 3 * ‖deriv Φ z‖ ^ 2
        = (8 / Real.pi) * (r * ((Real.pi * r ^ 2) * ‖deriv Φ z‖ ^ 2)) := by
            rw [hr_def]; field_simp; ring
      _ ≤ (8 / Real.pi) * (r * ∫ w in ball z r, ‖deriv Φ w‖ ^ 2) := by gcongr
      _ ≤ (32 / Real.pi) * (r * ∫ w in ball z r, ‖deriv Φ w‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by gcongr; norm_num) (mul_nonneg hr.le hnonneg)
  calc ENNReal.ofReal (z.im ^ 3 * ‖deriv Φ z‖ ^ 2)
      ≤ ENNReal.ofReal ((32 / Real.pi) * (r * ∫ w in ball z r, ‖deriv Φ w‖ ^ 2)) :=
        ENNReal.ofReal_le_ofReal hreal_bound
    _ = ENNReal.ofReal (32 / Real.pi) *
          ∫⁻ w in ball z r, ENNReal.ofReal r * ENNReal.ofReal (‖deriv Φ w‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hr.le,
          ofReal_integral_eq_lintegral_ofReal hint_ball (ae_of_all _ fun _ ↦ sq_nonneg _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (32 / Real.pi) *
          ∫⁻ w in ball z r, ENNReal.ofReal (‖deriv Φ w‖ ^ 2 * w.im) :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball fun w hw ↦ by
          rw [← ENNReal.ofReal_mul hr.le]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hw_im w hw, sq_nonneg ‖deriv Φ w‖]))
          zero_le
    _ ≤ ENNReal.ofReal (32 / Real.pi) * carlesonEnergyUHP Φ (z.re - z.im) (z.re + z.im) := by
        rw [carlesonEnergyUHP_def]
        exact mul_le_mul_of_nonneg_left (lintegral_mono_set hball_tent) zero_le

private lemma im_mul_norm_deriv_sq_le_of_tent_bound {Φ : ℂ → ℂ} {z : ℂ} {K : ℝ}
    (hΦ : DifferentiableOn ℂ Φ {w : ℂ | 0 < w.im}) (hz : 0 < z.im) (hK : 0 ≤ K)
    (htent : carlesonEnergyUHP Φ (z.re - z.im) (z.re + z.im) ≤
      ENNReal.ofReal (K * (z.re + z.im - (z.re - z.im)))) :
    (z.im * ‖deriv Φ z‖) ^ 2 ≤ (64 / Real.pi) * K := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [(by ring : z.re + z.im - (z.re - z.im) = 2 * z.im)] at htent
  have hcomb : ENNReal.ofReal (z.im ^ 3 * ‖deriv Φ z‖ ^ 2) ≤
      ENNReal.ofReal ((64 / Real.pi) * K * z.im) :=
    ((norm_deriv_sq_le_carlesonEnergyUHP hΦ hz).trans
      (mul_le_mul_of_nonneg_left htent zero_le)).trans_eq
      (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  exact le_of_mul_le_mul_left (a := z.im)
    (by calc z.im * (z.im * ‖deriv Φ z‖) ^ 2 = z.im ^ 3 * ‖deriv Φ z‖ ^ 2 := by ring
          _ ≤ (64 / Real.pi) * K * z.im := hreal
          _ = z.im * ((64 / Real.pi) * K) := by ring) hz

/-- Every function in $\mathrm{BMOA}(\mathbb{H})$ is a Bloch function on $\mathbb{H}$
($\mathrm{BMOA}(\mathbb{H}) \subseteq B(\mathbb{H})$). -/
theorem IsBMOAUHP.isBlochUHP {Φ : ℂ → ℂ} (h : IsBMOAUHP Φ) : IsBlochUHP Φ := by
  rcases h with ⟨hΦ, C, hC0, hC⟩
  exact ⟨hΦ, Real.sqrt ((64 / Real.pi) * C), fun z hz ↦ Real.le_sqrt_of_sq_le
    (im_mul_norm_deriv_sq_le_of_tent_bound hΦ hz hC0 (hC _ _ (by linarith)))⟩

/-- Every function in $\mathrm{VMOA}(\mathbb{H})$ belongs to the little Bloch space
$B_0(\mathbb{H})$. -/
theorem IsVMOAUHP.isLittleBlochUHP {Φ : ℂ → ℂ} (h : IsVMOAUHP Φ) : IsLittleBlochUHP Φ := by
  refine ⟨h.1.isBlochUHP, fun ε hε ↦ ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  set η : ℝ := Real.pi * ε ^ 2 / 128
  obtain ⟨δ, hδ, hδ_car⟩ := h.2 η (by positivity)
  refine ⟨δ / 2, half_pos hδ, fun z hz hzδ ↦ ?_⟩
  have hsq : (z.im * ‖deriv Φ z‖) ^ 2 ≤ ε ^ 2 / 2 :=
    (im_mul_norm_deriv_sq_le_of_tent_bound h.1.1 hz (by positivity)
      (hδ_car _ _ (by linarith) (by linarith))).trans_eq (by dsimp [η]; field_simp; ring)
  nlinarith [norm_nonneg (deriv Φ z), sq_pos_of_pos hε]

/-- Inclusion $\mathrm{VMOA}(\mathbb{H}) \subseteq \mathrm{BMOA}(\mathbb{H}) \cap
B_0(\mathbb{H})$. -/
theorem IsVMOAUHP.mem_bmoa_inter_littleBloch {Φ : ℂ → ℂ} (h : IsVMOAUHP Φ) :
    IsBMOAUHP Φ ∧ IsLittleBlochUHP Φ := ⟨h.1, h.isLittleBlochUHP⟩

private lemma ibp_twice_zero_boundary {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {A B : ℝ}
    (hf : ∀ t ∈ Set.uIcc A B, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Set.uIcc A B, HasDerivAt f₁ (f₂ t) t)
    (hg : ∀ t ∈ Set.uIcc A B, HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t ∈ Set.uIcc A B, HasDerivAt g₁ (g₂ t) t)
    (hf₂_cont : ContinuousOn f₂ (Set.uIcc A B)) (hg₂_cont : ContinuousOn g₂ (Set.uIcc A B)) :
    ∫ t in A..B, f₂ t * g t =
      (f₁ B * g B - f₁ A * g A) - (f B * g₁ B - f A * g₁ A) + ∫ t in A..B, f t * g₂ t := by
  have hf₁_i : IntervalIntegrable f₁ volume A B :=
    ContinuousOn.intervalIntegrable fun t ht ↦ (hf₁ t ht).continuousAt.continuousWithinAt
  have hg₁_i : IntervalIntegrable g₁ volume A B :=
    ContinuousOn.intervalIntegrable fun t ht ↦ (hg₁ t ht).continuousAt.continuousWithinAt
  have s1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hf₁ hg₁_i
    hf₂_cont.intervalIntegrable
  have s2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg₁ hf hg₂_cont.intervalIntegrable
    hf₁_i
  have c1 : (∫ t in A..B, f₂ t * g t) = ∫ t in A..B, g t * f₂ t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have c2 : (∫ t in A..B, g₂ t * f t) = ∫ t in A..B, f t * g₂ t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  linarith [c1, c2, s1, s2]

private noncomputable def cutoffX (c R x : ℝ) : ℝ := (1 - ((x - c) / R) ^ 2) ^ 2

private noncomputable def cutoffX1 (c R x : ℝ) : ℝ := -4 * (x - c) * (R ^ 2 - (x - c) ^ 2) / R ^ 4

private noncomputable def cutoffX2 (c R x : ℝ) : ℝ := (12 * (x - c) ^ 2 - 4 * R ^ 2) / R ^ 4

private lemma hasDerivAt_cutoffX (c R : ℝ) (hR : R ≠ 0) (x : ℝ) :
    HasDerivAt (cutoffX c R) (cutoffX1 c R x) x ∧
    HasDerivAt (cutoffX1 c R) (cutoffX2 c R x) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - c) 1 x := (hasDerivAt_id x).sub_const c
  have hd1 := (((hsub.div_const R).fun_pow 2).const_sub 1).fun_pow 2
  have hd2 := (hsub.const_mul (-4 * R ^ 2 / R ^ 4)).fun_add
    ((hsub.fun_pow 3).const_mul (4 / R ^ 4))
  have hp : cutoffX1 c R = fun t ↦ -4 * R ^ 2 / R ^ 4 * (t - c) + 4 / R ^ 4 * (t - c) ^ 3 := by
    ext t; dsimp [cutoffX1]; field_simp; ring
  exact ⟨(by change HasDerivAt (fun t : ℝ ↦ (1 - ((t - c) / R) ^ 2) ^ 2) _ x
             exact hd1.congr_deriv (by dsimp [cutoffX1]; field_simp; ring)),
    hp ▸ hd2.congr_deriv (by dsimp [cutoffX2]; field_simp; ring)⟩

private lemma cutoffX_props (c R : ℝ) (hR : 0 < R) :
    cutoffX c R (c - R) = 0 ∧ cutoffX c R (c + R) = 0 ∧
    cutoffX1 c R (c - R) = 0 ∧ cutoffX1 c R (c + R) = 0 ∧
    Continuous (cutoffX c R) ∧ Continuous (cutoffX2 c R) ∧ (∀ x, 0 ≤ cutoffX c R x) ∧
    (∀ x ∈ Icc (c - R) (c + R), cutoffX c R x ≤ 1) ∧
    (∀ x ∈ Icc (c - R) (c + R), |cutoffX2 c R x| ≤ 8 / R ^ 2) := by
  have hR0 : R ≠ 0 := hR.ne'
  refine ⟨by dsimp [cutoffX]; field_simp; ring, by dsimp [cutoffX]; field_simp; ring,
    by dsimp [cutoffX1]; field_simp; ring, by dsimp [cutoffX1]; field_simp; ring,
    by unfold cutoffX; fun_prop, by unfold cutoffX2; fun_prop, fun _ ↦ sq_nonneg _,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have habs : |x - c| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : ((x - c) / R) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), ← sq_abs]; nlinarith [abs_nonneg (x - c)]
    dsimp [cutoffX]; nlinarith [sq_nonneg ((x - c) / R)]
  · have habs : |x - c| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : (x - c) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x - c)]
    rw [(by field_simp : 8 / R ^ 2 = (8 * R ^ 2) / R ^ 4), abs_le]; dsimp [cutoffX2]
    exact ⟨(neg_div (R ^ 4) (8 * R ^ 2)).symm.trans_le
      (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x - c)]) (by positivity)),
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)⟩

private noncomputable def cutoffY (H y : ℝ) : ℝ := y * (1 - (y / H) ^ 2) ^ 2

private noncomputable def cutoffY1 (H y : ℝ) : ℝ := (H ^ 4 - 6 * H ^ 2 * y ^ 2 + 5 * y ^ 4) / H ^ 4

private noncomputable def cutoffY2 (H y : ℝ) : ℝ := (-12 * H ^ 2 * y + 20 * y ^ 3) / H ^ 4

private lemma hasDerivAt_cutoffY (H : ℝ) (hH : H ≠ 0) (y : ℝ) :
    HasDerivAt (cutoffY H) (cutoffY1 H y) y ∧ HasDerivAt (cutoffY1 H) (cutoffY2 H y) y := by
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 y := hasDerivAt_id y
  have hd1 := (hid.fun_sub ((hid.fun_pow 3).const_mul (2 / H ^ 2))).fun_add
    ((hid.fun_pow 5).const_mul (1 / H ^ 4))
  have hd2 := ((hasDerivAt_const y (1 : ℝ)).fun_sub
    ((hid.fun_pow 2).const_mul (6 / H ^ 2))).fun_add ((hid.fun_pow 4).const_mul (5 / H ^ 4))
  have hp1 : cutoffY H = fun s ↦ s - 2 / H ^ 2 * s ^ 3 + 1 / H ^ 4 * s ^ 5 := by
    ext s; dsimp [cutoffY]; field_simp; ring
  have hp2 : cutoffY1 H = fun s ↦ 1 - 6 / H ^ 2 * s ^ 2 + 5 / H ^ 4 * s ^ 4 := by
    ext s; dsimp [cutoffY1]; field_simp
  exact ⟨hp1 ▸ hd1.congr_deriv (by dsimp [cutoffY1]; field_simp; ring),
    hp2 ▸ hd2.congr_deriv (by dsimp [cutoffY2]; field_simp; ring)⟩

private lemma cutoffY_props (H : ℝ) (hH : 0 < H) :
    cutoffY H 0 = 0 ∧ cutoffY H H = 0 ∧ cutoffY1 H 0 = 1 ∧ cutoffY1 H H = 0 ∧
    Continuous (cutoffY H) ∧ Continuous (cutoffY2 H) ∧ (∀ y, 0 ≤ y → 0 ≤ cutoffY H y) ∧
    (∀ y ∈ Icc 0 H, cutoffY H y ≤ H) ∧ (∀ y ∈ Icc 0 H, |cutoffY2 H y| ≤ 12 / H) := by
  have hH0 : H ≠ 0 := hH.ne'
  refine ⟨by simp [cutoffY], by dsimp [cutoffY]; field_simp; ring,
    by dsimp [cutoffY1]; field_simp; ring, by dsimp [cutoffY1]; field_simp; ring,
    by unfold cutoffY; fun_prop, by unfold cutoffY2; fun_prop,
    fun y hy ↦ mul_nonneg hy (sq_nonneg _), fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 : (y / H) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith [hy.1, hy.2]
    have h4 : (1 - (y / H) ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y / H)]
    dsimp [cutoffY]; nlinarith [hy.1, hy.2, h4]
  · have hy3 : y ^ 3 ≤ H ^ 2 * y :=
      (by ring : y ^ 3 = y ^ 2 * y).trans_le
        (mul_le_mul_of_nonneg_right (by nlinarith [hy.1, hy.2]) hy.1)
    rw [(by field_simp : 12 / H = (12 * H ^ 3) / H ^ 4), abs_le]; dsimp [cutoffY2]
    exact ⟨(neg_div (H ^ 4) (12 * H ^ 3)).symm.trans_le (div_le_div_of_nonneg_right
      (by nlinarith [pow_nonneg hy.1 3, hy.2, sq_nonneg H]) (by positivity)),
      div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hy.1 3, hy.2, sq_nonneg H])
        (by positivity)⟩

private lemma hasDerivAt_holo_slice {f : ℂ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * I)).im)
      (deriv f ((x : ℂ) + (y : ℂ) * I)).im x ∧
    HasDerivAt (fun s : ℝ ↦ (f ((x : ℂ) + (s : ℂ) * I)).im)
      (deriv f ((x : ℂ) + (y : ℂ) * I)).re y ∧
    HasDerivAt (fun s : ℝ ↦ (f ((x : ℂ) + (s : ℂ) * I)).re)
      (-(deriv f ((x : ℂ) + (y : ℂ) * I)).im) y := by
  have hcx := hf.hasDerivAt.scomp x ((hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I))
  have hcy := hf.hasDerivAt.scomp y
    ((((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)).congr_deriv (one_mul I))
  exact ⟨(Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hcx).congr_deriv (by simp),
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hcy).congr_deriv (by simp [smul_eq_mul, mul_im]),
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcy).congr_deriv (by simp [smul_eq_mul, mul_re])⟩

private noncomputable def holoImSq (g : ℂ → ℂ) (x y : ℝ) : ℝ := (g ((x : ℂ) + (y : ℂ) * I)).im ^ 2

private noncomputable def holoImSqX (g : ℂ → ℂ) (x y : ℝ) : ℝ :=
  2 * (g ((x : ℂ) + (y : ℂ) * I)).im * (deriv g ((x : ℂ) + (y : ℂ) * I)).im

private noncomputable def holoImSqXX (g : ℂ → ℂ) (x y : ℝ) : ℝ :=
  2 * (deriv g ((x : ℂ) + (y : ℂ) * I)).im ^ 2 +
    2 * (g ((x : ℂ) + (y : ℂ) * I)).im * (deriv (deriv g) ((x : ℂ) + (y : ℂ) * I)).im

private noncomputable def holoImSqY (g : ℂ → ℂ) (x y : ℝ) : ℝ :=
  2 * (g ((x : ℂ) + (y : ℂ) * I)).im * (deriv g ((x : ℂ) + (y : ℂ) * I)).re

private noncomputable def holoImSqYY (g : ℂ → ℂ) (x y : ℝ) : ℝ :=
  2 * (deriv g ((x : ℂ) + (y : ℂ) * I)).re ^ 2 -
    2 * (g ((x : ℂ) + (y : ℂ) * I)).im * (deriv (deriv g) ((x : ℂ) + (y : ℂ) * I)).im

private lemma holoImSq_deriv_and_lap {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {x y : ℝ} (hz : (x : ℂ) + (y : ℂ) * I ∈ U) :
    HasDerivAt (fun t ↦ holoImSq g t y) (holoImSqX g x y) x ∧
    HasDerivAt (fun t ↦ holoImSqX g t y) (holoImSqXX g x y) x ∧
    HasDerivAt (fun s ↦ holoImSq g x s) (holoImSqY g x y) y ∧
    HasDerivAt (fun s ↦ holoImSqY g x s) (holoImSqYY g x y) y ∧
    holoImSqXX g x y + holoImSqYY g x y = 2 * ‖deriv g ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
  have hs0 := hasDerivAt_holo_slice (hg.differentiableAt (hU.mem_nhds hz))
  have hs1 := hasDerivAt_holo_slice ((hg.deriv hU).differentiableAt (hU.mem_nhds hz))
  have hns : (deriv g ((x : ℂ) + (y : ℂ) * I)).re ^ 2 +
      (deriv g ((x : ℂ) + (y : ℂ) * I)).im ^ 2 = ‖deriv g ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  refine ⟨(hs0.1.fun_pow 2).congr_deriv (by dsimp [holoImSqX]; ring),
    ((hs0.1.const_mul 2).fun_mul hs1.1).congr_deriv (by dsimp [holoImSqXX]; ring),
    (hs0.2.1.fun_pow 2).congr_deriv (by dsimp [holoImSqY]; ring),
    ((hs0.2.1.const_mul 2).fun_mul hs1.2.2).congr_deriv (by dsimp [holoImSqYY]; ring), ?_⟩
  dsimp [holoImSqXX, holoImSqYY]; linarith [hns]

private lemma continuousOn_holoImSq {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {Sx Sy : Set ℝ}
    (hsub : ∀ p : ℝ × ℝ, p ∈ Sx ×ˢ Sy → (p.1 : ℂ) + (p.2 : ℂ) * I ∈ U) :
    ContinuousOn (fun p : ℝ × ℝ ↦ holoImSq g p.1 p.2) (Sx ×ˢ Sy) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ holoImSqXX g p.1 p.2) (Sx ×ˢ Sy) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ holoImSqYY g p.1 p.2) (Sx ×ˢ Sy) := by
  have hg1 : DifferentiableOn ℂ (deriv g) U := hg.deriv hU
  have hg2 : DifferentiableOn ℂ (deriv (deriv g)) U := hg1.deriv hU
  have hγ : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  have hv := Complex.continuous_im.comp_continuousOn (hg.continuousOn.comp hγ.continuousOn hsub)
  have hvx := Complex.continuous_im.comp_continuousOn (hg1.continuousOn.comp hγ.continuousOn hsub)
  have hvy := Complex.continuous_re.comp_continuousOn (hg1.continuousOn.comp hγ.continuousOn hsub)
  have hvxx := Complex.continuous_im.comp_continuousOn (hg2.continuousOn.comp hγ.continuousOn hsub)
  exact ⟨hv.pow 2,
    (continuousOn_const.mul (hvx.pow 2)).add ((continuousOn_const.mul hv).mul hvxx),
    (continuousOn_const.mul (hvy.pow 2)).sub ((continuousOn_const.mul hv).mul hvxx)⟩

private lemma continuousOn_uncurry_mul (A B : ℝ → ℝ → ℝ) {S : Set (ℝ × ℝ)}
    (hA : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2) S)
    (hB : Continuous (fun p : ℝ × ℝ ↦ B p.1 p.2)) :
    ContinuousOn (Function.uncurry fun x y ↦ A x y * B x y) S := hA.mul hB.continuousOn

private lemma continuousOn_slice_fst {F : ℝ × ℝ → ℝ} {Sx Sy : Set ℝ}
    (hF : ContinuousOn F (Sx ×ˢ Sy)) {y : ℝ} (hy : y ∈ Sy) : ContinuousOn (fun x ↦ F (x, y)) Sx :=
  hF.comp (by fun_prop : Continuous fun x : ℝ ↦ (x, y)).continuousOn fun x hx ↦ ⟨hx, hy⟩

private lemma continuousOn_slice_snd {F : ℝ × ℝ → ℝ} {Sx Sy : Set ℝ}
    (hF : ContinuousOn F (Sx ×ˢ Sy)) {x : ℝ} (hx : x ∈ Sx) : ContinuousOn (fun y ↦ F (x, y)) Sy :=
  hF.comp (by fun_prop : Continuous fun y : ℝ ↦ (x, y)).continuousOn fun y hy ↦ ⟨hx, hy⟩

private lemma integrableOn_rect_uIoc {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hcont : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d)) :
    IntegrableOn F.uncurry (Set.uIoc a b ×ˢ Set.uIoc c d) volume ∧
    IntervalIntegrable (fun y ↦ ∫ x in a..b, F x y) volume c d ∧
    IntervalIntegrable (fun x ↦ ∫ y in c..d, F x y) volume a b := by
  have hsub : Set.uIoc a b ×ˢ Set.uIoc c d ⊆ Icc a b ×ˢ Icc c d := by
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hint : IntegrableOn F.uncurry (Set.uIoc a b ×ˢ Set.uIoc c d) volume :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hp : Integrable F.uncurry ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) :=
    by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
       simpa [IntegrableOn, Set.uIoc_of_le hab, Set.uIoc_of_le hcd] using hint
  refine ⟨hint, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    simp_rw [intervalIntegral.integral_of_le hab]; exact hp.integral_prod_right
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    simp_rw [intervalIntegral.integral_of_le hcd]; exact hp.integral_prod_left

private lemma double_intervalIntegral_le_of_le {F : ℝ → ℝ → ℝ} {a b c d B : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hcont : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d))
    (hB : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, F x y ≤ B) :
    (∫ y in c..d, ∫ x in a..b, F x y) ≤ B * (b - a) * (d - c) := by
  have hint_y := (integrableOn_rect_uIoc hab hcd hcont).2.1
  have h1 : (∫ y in c..d, ∫ x in a..b, F x y) ≤ ∫ _ in c..d, (B * (b - a)) := by
    refine intervalIntegral.integral_mono_on hcd hint_y intervalIntegrable_const fun y hy ↦ ?_
    have hi_x : IntervalIntegrable (fun x ↦ F x y) volume a b :=
      ContinuousOn.intervalIntegrable (Set.uIcc_of_le hab ▸ continuousOn_slice_fst hcont hy)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hab hi_x intervalIntegrable_const fun x hx ↦ hB x hx y hy
  exact h1.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)

private lemma intervalIntegral_mul_right {f : ℝ → ℝ} {a b C : ℝ} :
    (∫ t in a..b, f t * C) = C * ∫ t in a..b, f t := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

private lemma weighted_holo_energy_le {g : ℂ → ℂ} {M c R H : ℝ} (hR : 0 < R) (hH : 0 < H)
    (hg_open : ∃ U : Set ℂ, IsOpen U ∧ (Icc (c - R) (c + R) ×ℂ Icc 0 H) ⊆ U ∧
      DifferentiableOn ℂ g U)
    (hIm : ∀ x ∈ Icc (c - R) (c + R), ∀ y ∈ Icc 0 H, |(g ((x : ℂ) + (y : ℂ) * I)).im| ≤ M) :
    (∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
      2 * ‖deriv g ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (cutoffX c R x * cutoffY H y)) ≤
      M ^ 2 * (8 / R ^ 2 * H) * (2 * R) * H +
        (M ^ 2 * (2 * R) + M ^ 2 * (12 / H) * (2 * R) * H) := by
  rcases hg_open with ⟨U, hU, hsubU, hg⟩
  have hle_x : c - R ≤ c + R := by linarith
  have huIcc_x : Set.uIcc (c - R) (c + R) = Icc (c - R) (c + R) := Set.uIcc_of_le hle_x
  have huIcc_y : Set.uIcc (0 : ℝ) H = Icc 0 H := Set.uIcc_of_le hH.le
  have hmemU : ∀ x ∈ Icc (c - R) (c + R), ∀ y ∈ Icc 0 H, (x : ℂ) + (y : ℂ) * I ∈ U :=
    fun x hx y hy ↦ hsubU (mem_reProdIm.mpr ⟨by simpa using hx, by simpa using hy⟩)
  have hu_le : ∀ x ∈ Icc (c - R) (c + R), ∀ y ∈ Icc 0 H, holoImSq g x y ≤ M ^ 2 :=
    fun x hx y hy ↦ by
      have hb := hIm x hx y hy; dsimp [holoImSq]
      nlinarith [sq_abs (g ((x : ℂ) + (y : ℂ) * I)).im, abs_nonneg (g ((x : ℂ) + (y : ℂ) * I)).im]
  obtain ⟨hψ_l, hψ_r, hψ1_l, hψ1_r, hψ_c, hψ2_c, hψ_nn, hψ_le1, hψ2_bd⟩ := cutoffX_props c R hR
  obtain ⟨hχ_0, hχ_H, hχ1_0, hχ1_H, hχ_c, hχ2_c, hχ_nn, hχ_leH, hχ2_bd⟩ := cutoffY_props H hH
  obtain ⟨hu_cont, huxx_cont, huyy_cont⟩ := continuousOn_holoImSq hU hg
    (Sx := Icc (c - R) (c + R)) (Sy := Icc 0 H) fun p hp ↦ hmemU p.1 hp.1 p.2 hp.2
  have hψχ_c : Continuous (fun p : ℝ × ℝ ↦ cutoffX c R p.1 * cutoffY H p.2) := by
    have := hψ_c; have := hχ_c; fun_prop
  have hψ2χ_c : Continuous (fun p : ℝ × ℝ ↦ cutoffX2 c R p.1 * cutoffY H p.2) := by
    have := hψ2_c; have := hχ_c; fun_prop
  have hψχ2_c : Continuous (fun p : ℝ × ℝ ↦ cutoffX c R p.1 * cutoffY2 H p.2) := by
    have := hψ_c; have := hχ2_c; fun_prop
  have huxx_prod := continuousOn_uncurry_mul (holoImSqXX g)
    (fun x y ↦ cutoffX c R x * cutoffY H y) huxx_cont hψχ_c
  have huyy_prod := continuousOn_uncurry_mul (holoImSqYY g)
    (fun x y ↦ cutoffX c R x * cutoffY H y) huyy_cont hψχ_c
  have huχ2_prod := continuousOn_uncurry_mul (holoImSq g)
    (fun x y ↦ cutoffX c R x * cutoffY2 H y) hu_cont hψχ2_c
  obtain ⟨_, hint_uxx_y, _⟩ := integrableOn_rect_uIoc hle_x hH.le huxx_prod
  obtain ⟨hint_uyy, hint_uyy_y, _⟩ := integrableOn_rect_uIoc hle_x hH.le huyy_prod
  obtain ⟨hint_uχ2, _, hint_uχ2_x⟩ := integrableOn_rect_uIoc hle_x hH.le huχ2_prod
  have hsum_lap : (∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
      2 * ‖deriv g ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (cutoffX c R x * cutoffY H y)) =
      (∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
        holoImSqXX g x y * (cutoffX c R x * cutoffY H y)) +
        ∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
          holoImSqYY g x y * (cutoffX c R x * cutoffY H y) := by
    rw [← intervalIntegral.integral_add hint_uxx_y hint_uyy_y]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [huIcc_y] at hy
    have hi1 : IntervalIntegrable (fun x ↦ holoImSqXX g x y * (cutoffX c R x * cutoffY H y))
        volume (c - R) (c + R) :=
      ContinuousOn.intervalIntegrable (huIcc_x ▸ continuousOn_slice_fst huxx_prod hy)
    have hi2 : IntervalIntegrable (fun x ↦ holoImSqYY g x y * (cutoffX c R x * cutoffY H y))
        volume (c - R) (c + R) :=
      ContinuousOn.intervalIntegrable (huIcc_x ▸ continuousOn_slice_fst huyy_prod hy)
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [← add_mul, (holoImSq_deriv_and_lap hU hg (hmemU x (huIcc_x ▸ hx) y hy)).2.2.2.2]
  have h_uxx_bd : (∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
      holoImSqXX g x y * (cutoffX c R x * cutoffY H y)) ≤
      M ^ 2 * (8 / R ^ 2 * H) * (2 * R) * H := by
    have heval : (∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
        holoImSqXX g x y * (cutoffX c R x * cutoffY H y)) =
        ∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
          holoImSq g x y * (cutoffX2 c R x * cutoffY H y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [huIcc_y] at hy
      have hstep := ibp_twice_zero_boundary
        (fun x hx ↦ (holoImSq_deriv_and_lap hU hg (hmemU x (huIcc_x ▸ hx) y hy)).1)
        (fun x hx ↦ (holoImSq_deriv_and_lap hU hg (hmemU x (huIcc_x ▸ hx) y hy)).2.1)
        (fun x _ ↦ (hasDerivAt_cutoffX c R hR.ne' x).1)
        (fun x _ ↦ (hasDerivAt_cutoffX c R hR.ne' x).2)
        (huIcc_x ▸ continuousOn_slice_fst huxx_cont hy) hψ2_c.continuousOn
      simp_rw [← mul_assoc]
      rw [intervalIntegral_mul_right, intervalIntegral_mul_right, hstep, hψ_l, hψ_r, hψ1_l, hψ1_r]
      ring
    rw [heval]
    refine (double_intervalIntegral_le_of_le (B := M ^ 2 * (8 / R ^ 2 * H)) hle_x hH.le
      (continuousOn_uncurry_mul (holoImSq g) (fun x y ↦ cutoffX2 c R x * cutoffY H y)
        hu_cont hψ2χ_c) fun x hx y hy ↦ ?_).trans_eq (by ring)
    have h4 : cutoffX2 c R x * cutoffY H y ≤ (8 / R ^ 2) * H :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hχ_nn y hy.1)).trans
        (mul_le_mul (hψ2_bd x hx) (hχ_leH y hy) (hχ_nn y hy.1) (by positivity))
    exact (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hu_le x hx y hy) (by positivity))
  have h_uyy_bd : (∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
      holoImSqYY g x y * (cutoffX c R x * cutoffY H y)) ≤
      M ^ 2 * (2 * R) + M ^ 2 * (12 / H) * (2 * R) * H := by
    have hcongr : (∫ x in (c - R)..(c + R), ∫ y in (0 : ℝ)..H,
        holoImSqYY g x y * (cutoffX c R x * cutoffY H y)) =
        ∫ x in (c - R)..(c + R), (holoImSq g x 0 * cutoffX c R x +
          ∫ y in (0 : ℝ)..H, holoImSq g x y * (cutoffX c R x * cutoffY2 H y)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [huIcc_x] at hx
      have hstep := ibp_twice_zero_boundary
        (fun y hy ↦ (holoImSq_deriv_and_lap hU hg (hmemU x hx y (huIcc_y ▸ hy))).2.2.1)
        (fun y hy ↦ (holoImSq_deriv_and_lap hU hg (hmemU x hx y (huIcc_y ▸ hy))).2.2.2.1)
        (fun y _ ↦ (hasDerivAt_cutoffY H hH.ne' y).1)
        (fun y _ ↦ (hasDerivAt_cutoffY H hH.ne' y).2)
        (huIcc_y ▸ continuousOn_slice_snd huyy_cont hx) hχ2_c.continuousOn
      simp_rw [mul_left_comm _ (cutoffX c R x)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hstep,
        hχ_0, hχ_H, hχ1_0, hχ1_H]; ring
    have hu0_int : IntervalIntegrable (fun x ↦ holoImSq g x 0 * cutoffX c R x)
        volume (c - R) (c + R) :=
      ContinuousOn.intervalIntegrable (huIcc_x ▸
        (continuousOn_slice_fst hu_cont (left_mem_Icc.mpr hH.le)).mul hψ_c.continuousOn)
    have hu0_bd : (∫ x in (c - R)..(c + R), holoImSq g x 0 * cutoffX c R x) ≤ M ^ 2 * (2 * R) := by
      have h1 : (∫ x in (c - R)..(c + R), holoImSq g x 0 * cutoffX c R x) ≤
          ∫ _ in (c - R)..(c + R), M ^ 2 :=
        intervalIntegral.integral_mono_on hle_x hu0_int intervalIntegrable_const fun x hx ↦
          (mul_le_of_le_one_right (sq_nonneg _) (hψ_le1 x hx)).trans
            (hu_le x hx 0 (left_mem_Icc.mpr hH.le))
      exact h1.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    have hbd : (∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
        holoImSq g x y * (cutoffX c R x * cutoffY2 H y)) ≤ M ^ 2 * (12 / H) * (2 * R) * H := by
      refine (double_intervalIntegral_le_of_le (B := M ^ 2 * (12 / H)) hle_x hH.le huχ2_prod
        fun x hx y hy ↦ ?_).trans_eq (by ring)
      have h4 : cutoffX c R x * cutoffY2 H y ≤ 12 / H :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (hψ_nn x)).trans
          ((mul_le_mul (hψ_le1 x hx) (hχ2_bd y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      exact (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hu_le x hx y hy) (by positivity))
    rw [← intervalIntegral_intervalIntegral_swap hint_uyy, hcongr,
      intervalIntegral.integral_add hu0_int hint_uχ2_x,
      intervalIntegral_intervalIntegral_swap hint_uχ2]
    exact add_le_add hu0_bd hbd
  rw [hsum_lap]
  exact add_le_add h_uxx_bd h_uyy_bd

private lemma shifted_tent_energy_le {Φ : ℂ → ℂ} {M : ℝ}
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im}) (hIm : ∀ z : ℂ, 0 < z.im → |(Φ z).im| ≤ M)
    {a b : ℝ} (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y in Ioc 0 (b - a), ∫⁻ x in Icc a b,
      ENNReal.ofReal (‖deriv Φ ((x : ℂ) + ((y + ε : ℝ) : ℂ) * I)‖ ^ 2 * y) ≤
      ENNReal.ofReal (92 * M ^ 2 * (b - a)) := by
  set L : ℝ := b - a with hL_def; have hL : 0 < L := sub_pos.mpr hab
  set c : ℝ := (a + b) / 2 with hc_def
  set R : ℝ := 3 * L / 2 with hR_def; have hR : 0 < R := by positivity
  set H : ℝ := 2 * L with hH_def; have hH : 0 < H := by positivity
  have hle_x : c - R ≤ c + R := by linarith
  set U : Set ℂ := {z : ℂ | -ε < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_im
  set Φε : ℂ → ℂ := fun z ↦ Φ (z + (ε : ℂ) * I)
  have hshift_uhp : ∀ z ∈ U, 0 < (z + (ε : ℂ) * I).im := fun z hz ↦ by
    change -ε < z.im at hz
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]
    linarith
  have hΦε_diff : DifferentiableOn ℂ Φε U :=
    hΦ.comp (differentiable_id.add (differentiable_const _)).differentiableOn hshift_uhp
  have hΦε_c1 : ContinuousOn (deriv Φε) U := (hΦε_diff.deriv hU_open).continuousOn
  have hsubU : (Icc (c - R) (c + R) ×ℂ Icc 0 H) ⊆ U := fun z hz ↦ by
    rw [mem_reProdIm] at hz; change -ε < z.im; linarith [hz.2.1]
  have hderiv_shift : ∀ z ∈ U, deriv Φε z = deriv Φ (z + (ε : ℂ) * I) := fun z hz ↦ by
    have hd := (hΦ.differentiableAt (isOpen_uhp.mem_nhds (hshift_uhp z hz))).hasDerivAt
    have hc : HasDerivAt Φε (deriv Φ (z + (ε : ℂ) * I) * 1) z :=
      hd.comp z ((hasDerivAt_id z).add_const ((ε : ℂ) * I))
    simpa using hc.deriv
  have hγ_mem : ∀ x y : ℝ, 0 ≤ y → (x : ℂ) + (y : ℂ) * I ∈ U := fun x y hy ↦ by
    change -ε < ((x : ℂ) + (y : ℂ) * I).im
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]
    linarith
  have h_weighted_L : (∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
      2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (cutoffX c R x * cutoffY H y)) ≤
      (245 / 3) * M ^ 2 * L :=
    (weighted_holo_energy_le (g := Φε) (M := M) hR hH ⟨U, hU_open, hsubU, hΦε_diff⟩
      fun x _ y hy ↦ hIm _ (hshift_uhp _ (hγ_mem x y hy.1))).trans_eq
      (by rw [hR_def, hH_def]; field_simp; ring)
  obtain ⟨_, _, _, _, hψ_c, _, hψ_nn, _, _⟩ := cutoffX_props c R hR
  obtain ⟨_, _, _, _, hχ_c, _, hχ_nn, _, _⟩ := cutoffY_props H hH
  have hab_sub : Icc a b ⊆ Icc (c - R) (c + R) := fun x hx ↦
    ⟨by linarith [hx.1, hc_def, hR_def, hL_def], by linarith [hx.2, hc_def, hR_def, hL_def]⟩
  have hL_sub : Ioc 0 L ⊆ Ioc 0 H := fun y hy ↦ ⟨hy.1, hy.2.trans (by linarith [hH_def])⟩
  have hψ_lower : ∀ x ∈ Icc a b, (64 / 81 : ℝ) ≤ cutoffX c R x := fun x hx ↦ by
    have habs : |x - c| ≤ L / 2 := abs_le.mpr
      ⟨by linarith [hx.1, hc_def, hL_def], by linarith [hx.2, hc_def, hL_def]⟩
    have hq : ((x - c) / R) ^ 2 ≤ 1 / 9 := by
      rw [hR_def, div_pow, ← sq_abs, div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) habs 2]
    dsimp [cutoffX]; nlinarith
  have hχ_lower : ∀ y ∈ Icc 0 L, (9 / 16 : ℝ) * y ≤ cutoffY H y := fun y hy ↦ by
    have hq : (y / H) ^ 2 ≤ 1 / 4 := by
      rw [hH_def, div_pow, div_le_iff₀ (by positivity)]; nlinarith [hy.1, hy.2]
    have h2 : (9 / 16 : ℝ) ≤ (1 - (y / H) ^ 2) ^ 2 := by nlinarith
    dsimp [cutoffY]; nlinarith [hy.1, h2]
  have h_sub_tent : ∀ y ∈ Ioc 0 L,
      ∫⁻ x in Icc a b, ENNReal.ofReal (‖deriv Φ ((x : ℂ) + ((y + ε : ℝ) : ℂ) * I)‖ ^ 2 * y) ≤
        ENNReal.ofReal ((81 / 72) * ∫ x in (c - R)..(c + R),
          2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (cutoffX c R x * cutoffY H y)) := by
    intro y hy; have hy0 : 0 ≤ y := hy.1.le
    have hx_c1 : Continuous (fun x : ℝ ↦ deriv Φε ((x : ℂ) + (y : ℂ) * I)) :=
      hΦε_c1.comp_continuous (continuous_ofReal.add continuous_const) fun x ↦ hγ_mem x y hy0
    have hint_ab : IntegrableOn
        (fun x : ℝ ↦ ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * y) (Icc a b) volume :=
      ((hx_c1.norm.pow 2).mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    have hshift_eq : ∀ x : ℝ,
        deriv Φ ((x : ℂ) + ((y + ε : ℝ) : ℂ) * I) = deriv Φε ((x : ℂ) + (y : ℂ) * I) := fun x ↦ by
      rw [hderiv_shift _ (hγ_mem x y hy0)]; congr 1; push_cast; ring
    simp_rw [hshift_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ab
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) hy0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_big : IntegrableOn (fun x : ℝ ↦ 2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 *
        (cutoffX c R x * cutoffY H y)) (Icc (c - R) (c + R)) volume :=
      ((continuous_const.mul (hx_c1.norm.pow 2)).mul
        (hψ_c.mul continuous_const)).continuousOn.integrableOn_compact isCompact_Icc
    have hmono1 : ∫ x in Icc a b, ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * y ≤
        ∫ x in Icc a b, (81 / 72) * (2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 *
          (cutoffX c R x * cutoffY H y)) := by
      refine setIntegral_mono_on hint_ab ((hint_big.mono_set hab_sub).const_mul _)
        measurableSet_Icc fun x hx ↦ ?_
      have hprod : (36 / 81 : ℝ) * y ≤ cutoffX c R x * cutoffY H y :=
        (by ring : (36 / 81 : ℝ) * y = (64 / 81) * ((9 / 16) * y)).trans_le
          (mul_le_mul (hψ_lower x hx) (hχ_lower y ⟨hy0, hy.2⟩) (by positivity) (hψ_nn x))
      nlinarith [sq_nonneg ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖, hprod]
    have hmono2 := setIntegral_mono_set hint_big
      (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (mul_nonneg (hψ_nn x) (hχ_nn y hy0)))
      hab_sub.eventuallySubset
    rw [integral_const_mul] at hmono1
    rw [intervalIntegral.integral_of_le hle_x, setIntegral_congr_set Ioc_ae_eq_Icc]
    exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by positivity))
  have hγ_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  have hψχ_c : Continuous (fun p : ℝ × ℝ ↦ cutoffX c R p.1 * cutoffY H p.2) := by
    have := hψ_c; have := hχ_c; fun_prop
  have hd_sub : MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
      (Icc (c - R) (c + R) ×ˢ Icc 0 H) U := fun p hp ↦ hγ_mem p.1 p.2 hp.2.1
  have hd_cont_2d : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * ‖deriv Φε ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2)
      (Icc (c - R) (c + R) ×ˢ Icc 0 H) :=
    continuousOn_const.mul ((hΦε_c1.comp hγ_cont.continuousOn hd_sub).norm.pow 2)
  have hbig_int_y : IntegrableOn (fun y : ℝ ↦ ∫ x in (c - R)..(c + R),
      2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (cutoffX c R x * cutoffY H y))
      (Ioc 0 H) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le).mp
      (integrableOn_rect_uIoc hle_x hH.le (continuousOn_uncurry_mul
        (fun x y : ℝ ↦ 2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2)
        (fun x y ↦ cutoffX c R x * cutoffY H y) hd_cont_2d hψχ_c)).2.1
  have hbig_nn_y : ∀ y ∈ Ioc 0 H, 0 ≤ ∫ x in (c - R)..(c + R),
      2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (cutoffX c R x * cutoffY H y) := fun y hy ↦
    intervalIntegral.integral_nonneg hle_x fun x _ ↦
      mul_nonneg (by positivity) (mul_nonneg (hψ_nn x) (hχ_nn y hy.1.le))
  calc ∫⁻ y in Ioc 0 L, ∫⁻ x in Icc a b,
        ENNReal.ofReal (‖deriv Φ ((x : ℂ) + ((y + ε : ℝ) : ℂ) * I)‖ ^ 2 * y)
      ≤ ∫⁻ y in Ioc 0 L, ENNReal.ofReal ((81 / 72) * ∫ x in (c - R)..(c + R),
          2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (cutoffX c R x * cutoffY H y)) :=
        setLIntegral_mono' measurableSet_Ioc h_sub_tent
    _ = ENNReal.ofReal (∫ y in Ioc 0 L, (81 / 72) * ∫ x in (c - R)..(c + R),
          2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (cutoffX c R x * cutoffY H y)) := by
        rw [ofReal_integral_eq_lintegral_ofReal ((hbig_int_y.mono_set hL_sub).const_mul _)
          ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦
            mul_nonneg (by positivity) (hbig_nn_y y (hL_sub hy)))]
    _ ≤ ENNReal.ofReal ((81 / 72) * ∫ y in (0 : ℝ)..H, ∫ x in (c - R)..(c + R),
          2 * ‖deriv Φε ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * (cutoffX c R x * cutoffY H y)) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hH.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (setIntegral_mono_set hbig_int_y
          ((ae_restrict_mem measurableSet_Ioc).mono hbig_nn_y) hL_sub.eventuallySubset)
          (by positivity))
    _ ≤ ENNReal.ofReal (92 * M ^ 2 * (b - a)) := ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left h_weighted_L (by positivity)).trans
          (by nlinarith [sq_nonneg M, hL, hL_def]))

/-- Explicit Carleson tent energy bound for holomorphic functions on $\mathbb{H}$ with bounded
imaginary part: if $|\mathrm{Im}\,\Phi(z)| \le M$ on $\mathbb{H}$ and $a < b$, then
`carlesonEnergyUHP Φ a b ≤ ENNReal.ofReal (92 * M ^ 2 * (b - a))`. -/
theorem carlesonEnergyUHP_le_of_bounded_im {Φ : ℂ → ℂ} {M : ℝ}
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im})
    (hIm : ∀ z : ℂ, 0 < z.im → |(Φ z).im| ≤ M) {a b : ℝ} (hab : a < b) :
    carlesonEnergyUHP Φ a b ≤ ENNReal.ofReal (92 * M ^ 2 * (b - a)) := by
  rw [carlesonEnergyUHP_eq_setLIntegral_prod]
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp [εSeq]; positivity
  have hε_tendsto : Tendsto εSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F : ℕ → ℝ → ℝ≥0∞ := fun n y ↦
    ∫⁻ x in Icc a b, ENNReal.ofReal (‖deriv Φ ((x : ℂ) + ((y + εSeq n : ℝ) : ℂ) * I)‖ ^ 2 * y)
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ by
    have hmap : Measurable (fun p : ℝ × ℝ ↦ ((p.2 : ℂ) + ((p.1 + εSeq n : ℝ) : ℂ) * I)) := by
      fun_prop
    exact (ENNReal.measurable_ofReal.comp
      ((((measurable_deriv Φ).comp hmap).norm.pow_const 2).mul
        measurable_fst)).lintegral_prod_right'
  have hpoint : ∀ y ∈ Ioc 0 (b - a),
      ∫⁻ x in Icc a b, ENNReal.ofReal (‖deriv Φ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * y) ≤
        liminf (fun n ↦ F n y) atTop := fun y hy ↦ by
    let g : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
      ENNReal.ofReal (‖deriv Φ ((x : ℂ) + ((y + εSeq n : ℝ) : ℂ) * I)‖ ^ 2 * y)
    have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ by
      have hm : Measurable (fun x : ℝ ↦ (x : ℂ) + ((y + εSeq n : ℝ) : ℂ) * I) := by fun_prop
      exact ENNReal.measurable_ofReal.comp
        ((((measurable_deriv Φ).comp hm).norm.pow_const 2).mul measurable_const)
    have hlim_x : ∀ x : ℝ, ENNReal.ofReal (‖deriv Φ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 * y) =
        liminf (fun n ↦ g n x) atTop := fun x ↦ by
      have hz_uhp : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy.1]
      have hd_cont : ContinuousAt (deriv Φ) ((x : ℂ) + (y : ℂ) * I) :=
        ((hΦ.deriv isOpen_uhp).continuousOn).continuousAt (isOpen_uhp.mem_nhds hz_uhp)
      have h1 : Tendsto (fun n : ℕ ↦ y + εSeq n) atTop (𝓝 y) := by
        simpa using tendsto_const_nhds.add hε_tendsto
      have hcurve : Tendsto (fun n : ℕ ↦ (x : ℂ) + ((y + εSeq n : ℝ) : ℂ) * I)
          atTop (𝓝 ((x : ℂ) + (y : ℂ) * I)) :=
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto y).comp h1 |>.mul_const I)
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((continuous_norm.tendsto _).comp (hd_cont.tendsto.comp hcurve)).pow 2).mul_const y)
          ).liminf_eq.symm
    exact (setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ hlim_x x).trans_le
      (lintegral_liminf_le hg_meas)
  exact (setLIntegral_mono' measurableSet_Ioc hpoint).trans
    ((lintegral_liminf_le hF_meas).trans (liminf_le_of_frequently_le'
      (Frequently.of_forall fun n ↦ shifted_tent_energy_le hΦ hIm hab (hε_pos n))))

/-- Every holomorphic function $\Phi$ on $\mathbb{H}$ with bounded imaginary part
($|\mathrm{Im}\,\Phi(z)| \le M$ for all $z \in \mathbb{H}$) belongs to
$\mathrm{BMOA}(\mathbb{H})$. -/
theorem isBMOAUHP_of_bounded_im {Φ : ℂ → ℂ} {M : ℝ}
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im}) (hM : 0 ≤ M)
    (hIm : ∀ z : ℂ, 0 < z.im → |(Φ z).im| ≤ M) : IsBMOAUHP Φ :=
  ⟨hΦ, 92 * M ^ 2, mul_nonneg (by norm_num) (pow_nonneg hM 2),
    fun a b hab ↦ carlesonEnergyUHP_le_of_bounded_im hΦ hIm hab⟩

private lemma measurableSet_carlesonTent (a b : ℝ) : MeasurableSet (carlesonTent a b) := by
  rw [(by ext z; simp [mem_carlesonTent, mem_reProdIm, and_assoc] :
    carlesonTent a b = Icc a b ×ℂ Ioc 0 (b - a))]
  exact (measurableSet_Icc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ioc.preimage Complex.continuous_im.measurable)

/-- If $\Phi$ is holomorphic on $\mathbb{H}$ with $|\mathrm{Im}\,\Phi(z)| \le M$ and
$\exp(\Phi(z)) = F'(z)$ on $\mathbb{H}$, then the Carleson tent integral of
$|F''(z) / F'(z)|^2\,\mathrm{Im}\,z$ equals `carlesonEnergyUHP Φ a b` and is bounded by
`92 * M ^ 2 * (b - a)` for every `a < b`. -/
theorem lintegral_logDeriv_sq_mul_im_le_of_bounded_im {Φ F : ℂ → ℂ} {M a b : ℝ}
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im})
    (hexp : ∀ z : ℂ, 0 < z.im → exp (Φ z) = deriv F z)
    (hIm : ∀ z : ℂ, 0 < z.im → |(Φ z).im| ≤ M) (hab : a < b) :
    ∫⁻ z in carlesonTent a b,
      ENNReal.ofReal (‖deriv (deriv F) z / deriv F z‖ ^ 2 * z.im) = carlesonEnergyUHP Φ a b ∧
    ∫⁻ z in carlesonTent a b,
      ENNReal.ofReal (‖deriv (deriv F) z / deriv F z‖ ^ 2 * z.im) ≤
      ENNReal.ofReal (92 * M ^ 2 * (b - a)) := by
  have hcongr : ∫⁻ z in carlesonTent a b,
      ENNReal.ofReal (‖deriv (deriv F) z / deriv F z‖ ^ 2 * z.im) = carlesonEnergyUHP Φ a b := by
    rw [carlesonEnergyUHP_def]
    refine setLIntegral_congr_fun (measurableSet_carlesonTent a b) fun z hz ↦ ?_
    have hz_uhp : 0 < z.im := (mem_carlesonTent.mp hz).2.2.1
    have h_eq : (exp ∘ Φ) =ᶠ[𝓝 z] deriv F :=
      Filter.eventually_of_mem (isOpen_uhp.mem_nhds hz_uhp) hexp
    have hd : HasDerivAt (exp ∘ Φ) (exp (Φ z) * deriv Φ z) z :=
      (hasDerivAt_exp (Φ z)).comp z (hΦ.differentiableAt (isOpen_uhp.mem_nhds hz_uhp)).hasDerivAt
    have hne : deriv F z ≠ 0 := hexp z hz_uhp ▸ exp_ne_zero (Φ z)
    rw [← h_eq.deriv_eq, hd.deriv, hexp z hz_uhp, mul_div_cancel_left₀ (deriv Φ z) hne]
  exact ⟨hcongr, hcongr.trans_le (carlesonEnergyUHP_le_of_bounded_im hΦ hIm hab)⟩

private lemma carlesonEnergyUHP_add_le_of_bounds {Φ Ψ : ℂ → ℂ} {K₁ K₂ a b : ℝ}
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im})
    (hΨ : DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.im})
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hab : a < b)
    (hb₁ : carlesonEnergyUHP Φ a b ≤ ENNReal.ofReal (K₁ * (b - a)))
    (hb₂ : carlesonEnergyUHP Ψ a b ≤ ENNReal.ofReal (K₂ * (b - a))) :
    carlesonEnergyUHP (fun z ↦ Φ z + Ψ z) a b ≤ ENNReal.ofReal ((2 * K₁ + 2 * K₂) * (b - a)) := by
  have hsub : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hmΦ : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖deriv Φ z‖ ^ 2 * z.im)) :=
    ENNReal.measurable_ofReal.comp (((measurable_deriv Φ).norm.pow_const 2).mul
      Complex.continuous_im.measurable)
  have hmΨ : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖deriv Ψ z‖ ^ 2 * z.im)) :=
    ENNReal.measurable_ofReal.comp (((measurable_deriv Ψ).norm.pow_const 2).mul
      Complex.continuous_im.measurable)
  have hadd : carlesonEnergyUHP (fun z ↦ Φ z + Ψ z) a b ≤
      2 * carlesonEnergyUHP Φ a b + 2 * carlesonEnergyUHP Ψ a b := by
    rw [carlesonEnergyUHP_def, carlesonEnergyUHP_def, carlesonEnergyUHP_def,
      ← lintegral_const_mul 2 hmΦ, ← lintegral_const_mul 2 hmΨ,
      ← lintegral_add_left (hmΦ.const_mul 2)]
    refine setLIntegral_mono' (measurableSet_carlesonTent a b) fun z hz ↦ ?_
    have hz_uhp : 0 < z.im := (mem_carlesonTent.mp hz).2.2.1
    have hderiv : deriv (fun w ↦ Φ w + Ψ w) z = deriv Φ z + deriv Ψ z :=
      deriv_add (hΦ.differentiableAt (isOpen_uhp.mem_nhds hz_uhp))
        (hΨ.differentiableAt (isOpen_uhp.mem_nhds hz_uhp))
    have hsq : ‖deriv (fun w ↦ Φ w + Ψ w) z‖ ^ 2 * z.im ≤
        2 * (‖deriv Φ z‖ ^ 2 * z.im) + 2 * (‖deriv Ψ z‖ ^ 2 * z.im) := by
      rw [hderiv]
      have hp := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (deriv Φ z) (deriv Ψ z)) 2
      nlinarith [sq_nonneg (‖deriv Φ z‖ - ‖deriv Ψ z‖), hz_uhp, hp]
    rw [(by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hsq
  refine (hadd.trans (add_le_add (mul_le_mul_of_nonneg_left hb₁ zero_le)
    (mul_le_mul_of_nonneg_left hb₂ zero_le))).trans_eq ?_
  rw [(by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma carlesonEnergyUHP_const_mul (Φ : ℂ → ℂ) (c : ℂ) (a b : ℝ) :
    carlesonEnergyUHP (fun z ↦ c * Φ z) a b =
      ENNReal.ofReal (‖c‖ ^ 2) * carlesonEnergyUHP Φ a b := by
  rw [carlesonEnergyUHP_def, carlesonEnergyUHP_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (measurableSet_carlesonTent a b) fun z hz ↦ ?_
  have hz_im : 0 ≤ z.im := (mem_carlesonTent.mp hz).2.2.1.le
  rw [deriv_const_mul_field, norm_mul, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- The upper half-plane Bloch space $B(\mathbb{H})$ is closed under pointwise addition. -/
theorem IsBlochUHP.add {Φ Ψ : ℂ → ℂ} (hΦ : IsBlochUHP Φ) (hΨ : IsBlochUHP Ψ) :
    IsBlochUHP (fun z ↦ Φ z + Ψ z) := by
  rcases hΦ with ⟨hdΦ, M₁, hM₁⟩; rcases hΨ with ⟨hdΨ, M₂, hM₂⟩
  refine ⟨hdΦ.add hdΨ, M₁ + M₂, fun z hz ↦ ?_⟩
  have hd : deriv (fun w ↦ Φ w + Ψ w) z = deriv Φ z + deriv Ψ z :=
    deriv_add (hdΦ.differentiableAt (isOpen_uhp.mem_nhds hz))
      (hdΨ.differentiableAt (isOpen_uhp.mem_nhds hz))
  rw [hd]; exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hz.le).trans
    ((mul_add _ _ _).trans_le (add_le_add (hM₁ z hz) (hM₂ z hz)))

/-- The upper half-plane Bloch space $B(\mathbb{H})$ is closed under scalar multiplication. -/
theorem IsBlochUHP.const_mul {Φ : ℂ → ℂ} (hΦ : IsBlochUHP Φ) (c : ℂ) :
    IsBlochUHP (fun z ↦ c * Φ z) := by
  rcases hΦ with ⟨hdΦ, M, hM⟩
  refine ⟨hdΦ.const_mul c, ‖c‖ * max M 0, fun z hz ↦ ?_⟩
  rw [deriv_const_mul_field, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_left M 0)) (norm_nonneg c)

/-- The upper half-plane little Bloch space $B_0(\mathbb{H})$ is closed under pointwise
addition. -/
theorem IsLittleBlochUHP.add {Φ Ψ : ℂ → ℂ} (hΦ : IsLittleBlochUHP Φ) (hΨ : IsLittleBlochUHP Ψ) :
    IsLittleBlochUHP (fun z ↦ Φ z + Ψ z) := by
  refine ⟨hΦ.1.add hΨ.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hΦ.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hΨ.2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hzδ ↦ ?_⟩
  have hd : deriv (fun w ↦ Φ w + Ψ w) z = deriv Φ z + deriv Ψ z :=
    deriv_add (hΦ.1.1.differentiableAt (isOpen_uhp.mem_nhds hz))
      (hΨ.1.1.differentiableAt (isOpen_uhp.mem_nhds hz))
  rw [hd]; exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) hz.le).trans_lt
    ((mul_add _ _ _).trans_lt (add_lt_add (hb₁ z hz (hzδ.trans_le (min_le_left _ _)))
      (hb₂ z hz (hzδ.trans_le (min_le_right _ _)))))).trans_eq (add_halves ε)

/-- The upper half-plane little Bloch space $B_0(\mathbb{H})$ is closed under scalar
multiplication. -/
theorem IsLittleBlochUHP.const_mul {Φ : ℂ → ℂ} (hΦ : IsLittleBlochUHP Φ) (c : ℂ) :
    IsLittleBlochUHP (fun z ↦ c * Φ z) := by
  refine ⟨hΦ.1.const_mul c, fun ε hε ↦ ?_⟩
  by_cases hc : c = 0
  · exact ⟨1, zero_lt_one, fun z _ _ ↦ by simp [hc, hε]⟩
  · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨δ, hδ, hb⟩ := hΦ.2 (ε / ‖c‖) (div_pos hε hcn)
    refine ⟨δ, hδ, fun z hz hzδ ↦ ?_⟩
    rw [deriv_const_mul_field, norm_mul, mul_left_comm]
    exact (mul_lt_mul_of_pos_left (hb z hz hzδ) hcn).trans_eq (mul_div_cancel₀ ε hcn.ne')

/-- The space $\mathrm{BMOA}(\mathbb{H})$ is closed under pointwise addition. -/
theorem IsBMOAUHP.add {Φ Ψ : ℂ → ℂ} (hΦ : IsBMOAUHP Φ) (hΨ : IsBMOAUHP Ψ) :
    IsBMOAUHP (fun z ↦ Φ z + Ψ z) := by
  rcases hΦ with ⟨hdΦ, C₁, hC₁0, hC₁⟩; rcases hΨ with ⟨hdΨ, C₂, hC₂0, hC₂⟩
  exact ⟨hdΦ.add hdΨ, 2 * C₁ + 2 * C₂, by positivity, fun a b hab ↦
    carlesonEnergyUHP_add_le_of_bounds hdΦ hdΨ hC₁0 hC₂0 hab (hC₁ a b hab) (hC₂ a b hab)⟩

/-- The space $\mathrm{BMOA}(\mathbb{H})$ is closed under scalar multiplication. -/
theorem IsBMOAUHP.const_mul {Φ : ℂ → ℂ} (hΦ : IsBMOAUHP Φ) (c : ℂ) :
    IsBMOAUHP (fun z ↦ c * Φ z) := by
  rcases hΦ with ⟨hdΦ, C, hC0, hC⟩
  refine ⟨hdΦ.const_mul c, ‖c‖ ^ 2 * C, by positivity, fun a b hab ↦ ?_⟩
  rw [carlesonEnergyUHP_const_mul]
  exact (mul_le_mul_of_nonneg_left (hC a b hab) zero_le).trans_eq
    (by rw [← ENNReal.ofReal_mul (by positivity), mul_assoc])

/-- The space $\mathrm{VMOA}(\mathbb{H})$ is closed under pointwise addition. -/
theorem IsVMOAUHP.add {Φ Ψ : ℂ → ℂ} (hΦ : IsVMOAUHP Φ) (hΨ : IsVMOAUHP Ψ) :
    IsVMOAUHP (fun z ↦ Φ z + Ψ z) := by
  refine ⟨hΦ.1.add hΨ.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hΦ.2 (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hΨ.2 (ε / 4) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a b hab habδ ↦ ?_⟩
  exact (carlesonEnergyUHP_add_le_of_bounds hΦ.1.1 hΨ.1.1 (by positivity) (by positivity) hab
    (hb₁ a b hab (habδ.trans_le (min_le_left _ _)))
    (hb₂ a b hab (habδ.trans_le (min_le_right _ _)))).trans_eq (by congr 1; ring)

/-- The space $\mathrm{VMOA}(\mathbb{H})$ is closed under scalar multiplication. -/
theorem IsVMOAUHP.const_mul {Φ : ℂ → ℂ} (hΦ : IsVMOAUHP Φ) (c : ℂ) :
    IsVMOAUHP (fun z ↦ c * Φ z) := by
  refine ⟨hΦ.1.const_mul c, fun ε hε ↦ ?_⟩
  by_cases hc : c = 0
  · refine ⟨1, zero_lt_one, fun a b _ _ ↦ ?_⟩
    rw [(by ext; simp [hc] : (fun z : ℂ ↦ c * Φ z) = fun _ ↦ 0), carlesonEnergyUHP_def]; simp
  · have hcn2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    obtain ⟨δ, hδ, hb⟩ := hΦ.2 (ε / ‖c‖ ^ 2) (div_pos hε hcn2)
    refine ⟨δ, hδ, fun a b hab habδ ↦ ?_⟩
    rw [carlesonEnergyUHP_const_mul]
    exact (mul_le_mul_of_nonneg_left (hb a b hab habδ) zero_le).trans_eq
      (by rw [← ENNReal.ofReal_mul hcn2.le]; congr 1; field_simp)

/-- Every constant function on $\mathbb{H}$ belongs to $\mathrm{VMOA}(\mathbb{H})$. -/
theorem isVMOAUHP_const (c : ℂ) : IsVMOAUHP (fun _ ↦ c) := by
  have h0 : ∀ a b : ℝ, carlesonEnergyUHP (fun _ ↦ c) a b = 0 := fun a b ↦ by
    rw [carlesonEnergyUHP_def]; simp
  exact ⟨⟨differentiableOn_const c, 0, le_rfl, fun a b _ ↦ by simp [h0 a b]⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun a b _ _ ↦ by simp [h0 a b]⟩⟩

/-- The principal branch `Complex.log` belongs to $\mathrm{BMOA}(\mathbb{H})$ (its imaginary part
$\arg z$ is bounded by $\pi$ on $\mathbb{H}$). -/
theorem isBMOAUHP_log : IsBMOAUHP Complex.log :=
  isBMOAUHP_of_bounded_im (fun _ hz ↦
    (differentiableAt_log (mem_slitPlane_iff.mpr (Or.inr hz.ne'))).differentiableWithinAt)
    Real.pi_pos.le fun z _ ↦ log_im z ▸ abs_arg_le_pi z

/-- The principal branch `Complex.log` does not belong to $B_0(\mathbb{H})$. -/
theorem not_isLittleBlochUHP_log : ¬ IsLittleBlochUHP Complex.log := by
  rintro ⟨_, hlittle⟩; obtain ⟨δ, hδ, hb⟩ := hlittle (1 / 2) (by norm_num)
  set y : ℝ := min (δ / 2) 1
  have hy_pos : 0 < y := lt_min (half_pos hδ) zero_lt_one
  have hy_lt : y < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  set z : ℂ := (y : ℂ) * I; have hz_im : z.im = y := by simp [z]
  have hval : z.im * ‖deriv Complex.log z‖ = 1 := by
    rw [deriv_log (mem_slitPlane_iff.mpr (Or.inr (hz_im ▸ hy_pos.ne'))), norm_inv, hz_im,
      (by simp [z, abs_of_pos hy_pos] : ‖z‖ = y), mul_inv_cancel₀ hy_pos.ne']
  linarith [hb z (hz_im ▸ hy_pos) (hz_im ▸ hy_lt)]

/-- The principal branch `Complex.log` does not belong to $\mathrm{VMOA}(\mathbb{H})$. -/
theorem not_isVMOAUHP_log : ¬ IsVMOAUHP Complex.log :=
  mt IsVMOAUHP.isLittleBlochUHP not_isLittleBlochUHP_log

/-- The identity map $z \mapsto z$ does not belong to $B(\mathbb{H})$. -/
theorem not_isBlochUHP_id : ¬ IsBlochUHP id := by
  rintro ⟨_, M, hM⟩; set y : ℝ := max M 0 + 1; have hy_pos : 0 < y := by positivity
  set z : ℂ := (y : ℂ) * I; have hz_im : z.im = y := by simp [z]
  have hbound := hM z (hz_im ▸ hy_pos)
  rw [deriv_id, norm_one, mul_one, hz_im] at hbound; linarith [le_max_left M 0]

/-- The identity map $z \mapsto z$ does not belong to $\mathrm{BMOA}(\mathbb{H})$. -/
theorem not_isBMOAUHP_id : ¬ IsBMOAUHP id := mt IsBMOAUHP.isBlochUHP not_isBlochUHP_id

end
end Complex
