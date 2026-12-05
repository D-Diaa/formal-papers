module

public import PaperLib.Probability.Diffusion.AdditiveNoise
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entrance-to-Absorption Diffusions, Avatar Comparison Bounds, and Feller Hitting-Time Moments

General 1D entrance-to-absorption diffusion theory on a compact interval $[a, b]$ ($a < b$) for
diffusions with generator $(\mathcal{L}_{b, 2} f)(x) = b(x) f'(x) + f''(x)$ up to the hitting time
$\tau$ of $b$ from $a$: entrance scales, upper/lower avatar sets, and boundary drift-ratio
extensions; stopped Itô–Dynkin and $L^2$ isometry/Fatou calculus; avatar mean and sharp factor-$2$
Chebyshev tail bounds via $\gamma(x) = \int_a^x (\psi'(u))^3\,\mathrm{d}u$; exact Feller mean and
variance potentials; and pathwise additive-noise drift comparison with separating witnesses.

## Main declarations

* `HasContinuousSecondDerivOn`, `IsEntranceScaleOn`, `upperAvatarSet`, `lowerAvatarSet`,
  `exists_continuousOn_avatarDriftRatio`.
* `IsEntranceAbsorptionDiffusion`, `.stopped_dynkin_integral_eq`,
  `.dynkin_hitting_integral_eq_of_nonneg`, `.dynkin_hitting_integral_eq_of_integrable`,
  `.stopped_ito_sq_integral_eq`, `.ito_hitting_sq_integral_le`.
* `.integrable_hittingTime_and_integral_le`, `.integral_hittingTime_ge`,
  `.integral_hittingTime_le_of_upperAvatar`, `.integral_hittingTime_le_of_scale`,
  `.integral_hittingTime_ge_of_lowerAvatar`, `.integral_hittingTime_ge_of_scale`,
  `.probReal_hittingTime_gt_le_of_upperAvatar`, `.probReal_hittingTime_gt_mul_le_of_upperAvatar`,
  `.probReal_hittingTime_gt_mul_le_of_scale`, `.probReal_hittingTime_lt_le_of_lowerAvatar`,
  `.probReal_hittingTime_lt_mul_le_of_lowerAvatar`, `.probReal_hittingTime_lt_mul_le_of_scale`.
* `.integral_hittingTime_eq_of_potential`, `.integral_sq_hittingTime_sub_le_of_potential`,
  `.probReal_hittingTime_gt_add_le_of_potential`, `.probReal_hittingTime_sub_ge_le_of_potential`.
* `le_of_solvesPathwiseAdditiveSDE_left`, `le_of_solvesPathwiseAdditiveSDE_right`,
  `hittingTime_le_of_le_path`, `probReal_gt_mono_of_ae_le`, `probReal_lt_mono_of_ae_le`,
  `isEntranceScaleOn_cubic`, `isEntranceScaleOn_bessel3`, `not_isEntranceScaleOn_id`,
  `not_hasContinuousSecondDerivOn_abs`, `not_mem_upperAvatarSet_half_mul_cubic`,
  `not_mem_lowerAvatarSet_two_mul_cubic`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

section ScaleAndAvatars

/-- $f : \mathbb{R} \to \mathbb{R}$ is $C^2$ along $s$ with ambient `HasDerivAt` at every point. -/
def HasContinuousSecondDerivOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ s, HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
    ContinuousOn (deriv (deriv f)) s

@[simp, grind =] lemma hasContinuousSecondDerivOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    HasContinuousSecondDerivOn s f ↔
      (∀ x ∈ s, HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
        ContinuousOn (deriv (deriv f)) s := Iff.rfl

namespace HasContinuousSecondDerivOn
variable {s : Set ℝ} {f : ℝ → ℝ}
protected lemma hasDerivAt (hf : HasContinuousSecondDerivOn s f) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x := (hf.1 x hx).1

protected lemma hasDerivAt_deriv (hf : HasContinuousSecondDerivOn s f) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := (hf.1 x hx).2

protected lemma continuousOn (hf : HasContinuousSecondDerivOn s f) : ContinuousOn f s :=
  fun _ hx ↦ (hf.hasDerivAt hx).continuousAt.continuousWithinAt

protected lemma continuousOn_deriv (hf : HasContinuousSecondDerivOn s f) :
    ContinuousOn (deriv f) s := fun _ hx ↦ (hf.hasDerivAt_deriv hx).continuousAt.continuousWithinAt

protected lemma continuousOn_deriv_deriv (hf : HasContinuousSecondDerivOn s f) :
    ContinuousOn (deriv (deriv f)) s := hf.2

/-- Every globally $C^2$ function satisfies `HasContinuousSecondDerivOn` on any set $s$. -/
theorem of_contDiff (hf : ContDiff ℝ 2 f) (s : Set ℝ) : HasContinuousSecondDerivOn s f :=
  ⟨fun x _ ↦ ⟨(hf.differentiable two_ne_zero x).hasDerivAt,
    (hf.differentiable_deriv_two x).hasDerivAt⟩,
    ((contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f)).2.2.continuous_deriv
      le_rfl).continuousOn⟩

/-- Closure of `HasContinuousSecondDerivOn` under scalar multiplication. -/
theorem const_mul (hf : HasContinuousSecondDerivOn s f) (c : ℝ) :
    HasContinuousSecondDerivOn s (fun x ↦ c * f x) := by
  have h1 : deriv (fun x ↦ c * f x) = fun x ↦ c * deriv f x :=
    funext fun _ ↦ deriv_const_mul_field c
  have h2 : deriv (deriv (fun x ↦ c * f x)) = fun x ↦ c * deriv (deriv f) x := by
    rw [h1]; exact funext fun _ ↦ deriv_const_mul_field c
  exact ⟨fun x hx ↦ ⟨by simpa [h1] using (hf.hasDerivAt hx).const_mul c,
    by rw [h2, h1]; exact (hf.hasDerivAt_deriv hx).const_mul c⟩, h2 ▸ hf.2.const_mul c⟩

/-- Closure of `HasContinuousSecondDerivOn` under negation. -/
theorem neg (hf : HasContinuousSecondDerivOn s f) : HasContinuousSecondDerivOn s (-f) :=
  (show (fun x ↦ (-1 : ℝ) * f x) = -f by ext x; simp) ▸ hf.const_mul (-1)
end HasContinuousSecondDerivOn

/-- Entrance-to-absorption scale $\varphi$ on $[a, b]$ ($a < b$): $C^2$ on $[a, b]$,
$\varphi(a) = 0$, $\varphi' > 0$ on $(a, b)$, and $\varphi'(a) = 0$. -/
def IsEntranceScaleOn (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  a < b ∧ HasContinuousSecondDerivOn (Icc a b) φ ∧ φ a = 0 ∧
    (∀ x ∈ Ioo a b, 0 < deriv φ x) ∧ deriv φ a = 0

@[simp, grind =] lemma isEntranceScaleOn_iff {a b : ℝ} {φ : ℝ → ℝ} :
    IsEntranceScaleOn a b φ ↔
      a < b ∧ HasContinuousSecondDerivOn (Icc a b) φ ∧ φ a = 0 ∧
        (∀ x ∈ Ioo a b, 0 < deriv φ x) ∧ deriv φ a = 0 := Iff.rfl

namespace IsEntranceScaleOn
variable {a b : ℝ} {φ : ℝ → ℝ}
protected lemma lt (hφ : IsEntranceScaleOn a b φ) : a < b := hφ.1

protected lemma hasContinuousSecondDerivOn (hφ : IsEntranceScaleOn a b φ) :
    HasContinuousSecondDerivOn (Icc a b) φ := hφ.2.1

protected lemma apply_left (hφ : IsEntranceScaleOn a b φ) : φ a = 0 := hφ.2.2.1

protected lemma deriv_pos_of_mem_Ioo (hφ : IsEntranceScaleOn a b φ) {x : ℝ} (hx : x ∈ Ioo a b) :
    0 < deriv φ x := hφ.2.2.2.1 x hx

protected lemma deriv_left (hφ : IsEntranceScaleOn a b φ) : deriv φ a = 0 := hφ.2.2.2.2

/-- Constructor for `IsEntranceScaleOn` from global `ContDiff ℝ 2`. -/
theorem of_contDiff (hab : a < b) (hφ : ContDiff ℝ 2 φ) (ha : φ a = 0)
    (hpos : ∀ x ∈ Ioo a b, 0 < deriv φ x) (hda : deriv φ a = 0) :
    IsEntranceScaleOn a b φ :=
  ⟨hab, HasContinuousSecondDerivOn.of_contDiff hφ (Icc a b), ha, hpos, hda⟩

/-- Nonnegativity of $\varphi'$ across $[a, b]$. -/
theorem deriv_nonneg (hφ : IsEntranceScaleOn a b φ) {x : ℝ} (hx : x ∈ Icc a b) : 0 ≤ deriv φ x := by
  have : (𝓝[Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hφ.lt.ne])
  exact ge_of_tendsto
    ((hφ.hasContinuousSecondDerivOn.continuousOn_deriv x hx).mono_left
      (nhdsWithin_mono x Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall fun _ hy ↦ (hφ.deriv_pos_of_mem_Ioo hy).le)

/-- Strict monotonicity of an entrance scale function on $[a, b]$. -/
theorem strictMonoOn (hφ : IsEntranceScaleOn a b φ) : StrictMonoOn φ (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hφ.hasContinuousSecondDerivOn.continuousOn
    fun _ hx ↦ by rw [interior_Icc] at hx; exact hφ.deriv_pos_of_mem_Ioo hx

/-- Strict positivity $\varphi(b) > 0$ at the right absorbing endpoint. -/
theorem apply_right_pos (hφ : IsEntranceScaleOn a b φ) : 0 < φ b := by
  simpa [hφ.apply_left] using hφ.strictMonoOn ⟨le_rfl, hφ.lt.le⟩ ⟨hφ.lt.le, le_rfl⟩ hφ.lt

/-- Strict positivity of $\int_a^b (\varphi'(x))^3\,\mathrm{d}x$. -/
theorem integral_deriv_cubed_pos (hφ : IsEntranceScaleOn a b φ) :
    0 < ∫ x in a..b, (deriv φ x) ^ 3 :=
  intervalIntegral.integral_pos hφ.lt (hφ.hasContinuousSecondDerivOn.continuousOn_deriv.pow 3)
    (fun _ hx ↦ pow_nonneg (hφ.deriv_nonneg ⟨hx.1.le, hx.2⟩) 3)
    ⟨(a + b) / 2, ⟨by linarith [hφ.lt], by linarith [hφ.lt]⟩,
      pow_pos (hφ.deriv_pos_of_mem_Ioo ⟨by linarith [hφ.lt], by linarith [hφ.lt]⟩) 3⟩
end IsEntranceScaleOn

/-- Upper avatar class $\Psi_+(\varphi)$ on $[a, b]$: entrance scales with $\varphi' \le \psi'$. -/
def upperAvatarSet (a b : ℝ) (φ : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {ψ | IsEntranceScaleOn a b ψ ∧ ∀ x ∈ Icc a b, deriv φ x ≤ deriv ψ x}

@[simp, grind =] lemma mem_upperAvatarSet_iff {a b : ℝ} {φ ψ : ℝ → ℝ} :
    ψ ∈ upperAvatarSet a b φ ↔
      IsEntranceScaleOn a b ψ ∧ ∀ x ∈ Icc a b, deriv φ x ≤ deriv ψ x := Iff.rfl

lemma self_mem_upperAvatarSet {a b : ℝ} {φ : ℝ → ℝ} (hφ : IsEntranceScaleOn a b φ) :
    φ ∈ upperAvatarSet a b φ := ⟨hφ, fun _ _ ↦ le_rfl⟩

/-- Lower avatar class $\Psi_-(\varphi)$ on $[a, b]$: entrance scales with $\psi' \le \varphi'$. -/
def lowerAvatarSet (a b : ℝ) (φ : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {ψ | IsEntranceScaleOn a b ψ ∧ ∀ x ∈ Icc a b, deriv ψ x ≤ deriv φ x}

@[simp, grind =] lemma mem_lowerAvatarSet_iff {a b : ℝ} {φ ψ : ℝ → ℝ} :
    ψ ∈ lowerAvatarSet a b φ ↔
      IsEntranceScaleOn a b ψ ∧ ∀ x ∈ Icc a b, deriv ψ x ≤ deriv φ x := Iff.rfl

lemma self_mem_lowerAvatarSet {a b : ℝ} {φ : ℝ → ℝ} (hφ : IsEntranceScaleOn a b φ) :
    φ ∈ lowerAvatarSet a b φ := ⟨hφ, fun _ _ ↦ le_rfl⟩

/-- Continuous boundary extension of $x \mapsto \mathrm{drift}(x)\,\psi'(x) = \psi'(x)/\varphi'(x)$
to $[a, b]$ whenever $\varphi''(a) \ne 0$ and at $b$ either $\varphi'(b) \ne 0$ or
$\psi'(b) = 0$ with $\varphi''(b) \ne 0$. -/
theorem exists_continuousOn_avatarDriftRatio {a b : ℝ} {drift φ ψ : ℝ → ℝ}
    (hφ : IsEntranceScaleOn a b φ) (hψ : IsEntranceScaleOn a b ψ)
    (hdrift : ∀ x ∈ Ioo a b, drift x * deriv φ x = 1)
    (hφa : deriv (deriv φ) a ≠ 0)
    (hφb : deriv φ b ≠ 0 ∨ (deriv ψ b = 0 ∧ deriv (deriv φ) b ≠ 0)) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Icc a b) ∧ ∀ x ∈ Ioo a b, r x = drift x * deriv ψ x := by
  classical
  let r : ℝ → ℝ := fun x ↦ if x = a then deriv (deriv ψ) a / deriv (deriv φ) a
    else if x = b then
      (if deriv φ b = 0 then deriv (deriv ψ) b / deriv (deriv φ) b else deriv ψ b / deriv φ b)
    else deriv ψ x / deriv φ x
  have hend : ∀ {c : ℝ}, c ∈ Icc a b → deriv ψ c = 0 → deriv φ c = 0 → deriv (deriv φ) c ≠ 0 →
      r c = deriv (deriv ψ) c / deriv (deriv φ) c →
      (∀ᶠ y in 𝓝[≠] c, deriv ψ y / deriv φ y = r y) → ContinuousWithinAt r (Icc a b) c := by
    intro c hc hψ0 hφ0 hφc hrc hev
    have hsl : ∀ {g : ℝ → ℝ}, HasContinuousSecondDerivOn (Icc a b) g →
        Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv g (c + t) - deriv g c)) (𝓝[≠] 0)
          (𝓝 (deriv (deriv g) c)) := fun hg ↦ by
      simpa [smul_eq_mul] using (hg.hasDerivAt_deriv hc).tendsto_slope_zero
    have hsub : Tendsto (fun y : ℝ ↦ y - c) (𝓝[≠] c) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa [sub_self] using ((continuous_sub_right c).tendsto c).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hy ↦ sub_ne_zero.mpr hy⟩
    refine (continuousAt_iff_punctured_nhds.mpr (hrc ▸
      ((((hsl hψ.hasContinuousSecondDerivOn).div (hsl hφ.hasContinuousSecondDerivOn) hφc).comp
        hsub).congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
          simp [Function.comp_apply, hψ0, hφ0,
            mul_div_mul_left _ _ (inv_ne_zero (sub_ne_zero.mpr hy))])).congr'
        hev)).continuousWithinAt
  refine ⟨r, fun x hx ↦ ?_, fun x hx ↦ by
    simp [r, hx.1.ne', hx.2.ne, eq_inv_of_mul_eq_one_left (hdrift x hx), div_eq_inv_mul]⟩
  by_cases hxa : x = a
  · subst hxa; refine hend hx hψ.deriv_left hφ.deriv_left hφa (by simp [r]) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hφ.lt)] with y h1 h2
    simp [r, mem_compl_singleton_iff.mp h1, (mem_Iio.mp h2).ne]
  · by_cases hxb : x = b
    · subst x
      by_cases hdb : deriv φ b = 0
      · rcases hφb with hne | ⟨hψb, hφ''b⟩
        · exact absurd hdb hne
        · refine hend hx hψb hdb hφ''b (by simp [r, hφ.lt.ne', hdb]) ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hφ.lt)] with y h1 h2
          simp [r, (mem_Ioi.mp h2).ne', mem_compl_singleton_iff.mp h1]
      · exact (((hψ.hasContinuousSecondDerivOn.hasDerivAt_deriv hx).continuousAt.div
          (hφ.hasContinuousSecondDerivOn.hasDerivAt_deriv hx).continuousAt hdb).congr
          (Filter.Eventually.mono (Ioi_mem_nhds hφ.lt) fun y hy ↦ by
            by_cases hyb : y = b
            · subst y; simp [r, hφ.lt.ne', hdb]
            · simp [r, (mem_Ioi.mp hy).ne', hyb])).continuousWithinAt
    · have hax := lt_of_le_of_ne hx.1 (Ne.symm hxa); have hxb' := lt_of_le_of_ne hx.2 hxb
      exact (((hψ.hasContinuousSecondDerivOn.hasDerivAt_deriv hx).continuousAt.div
        (hφ.hasContinuousSecondDerivOn.hasDerivAt_deriv hx).continuousAt
        (hφ.deriv_pos_of_mem_Ioo ⟨hax, hxb'⟩).ne').congr (Filter.Eventually.mono
          (Ioo_mem_nhds hax hxb') fun y hy ↦ by simp [r, hy.1.ne', hy.2.ne])).continuousWithinAt

private lemma hasContinuousSecondDerivOn_cubeIntegral {a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsEntranceScaleOn a b ψ) :
    ∃ γ : ℝ → ℝ, HasContinuousSecondDerivOn (Icc a b) γ ∧
      γ a = 0 ∧ γ b = ∫ u in a..b, (deriv ψ u) ^ 3 ∧
      ∀ x ∈ Icc a b, deriv γ x = (deriv ψ x) ^ 3 ∧
        deriv (deriv γ) x = 3 * deriv (deriv ψ) x * (deriv ψ x) ^ 2 := by
  let d : ℝ → ℝ := fun u ↦
    if u < a then deriv ψ a + deriv (deriv ψ) a * (u - a)
    else if b < u then deriv ψ b + deriv (deriv ψ) b * (u - b)
    else deriv ψ u
  let g : ℝ → ℝ := fun u ↦ (d u) ^ 3
  let γ : ℝ → ℝ := fun x ↦ ∫ u in a..x, g u
  have hd_eq : ∀ {u : ℝ}, u ∈ Icc a b → d u = deriv ψ u := fun hu ↦ by
    simp only [d, not_lt.mpr hu.1, not_lt.mpr hu.2, ↓reduceIte]
  have haff_a : Continuous (fun y : ℝ ↦ deriv ψ a + deriv (deriv ψ) a * (y - a)) := by fun_prop
  have haff_b : Continuous (fun y : ℝ ↦ deriv ψ b + deriv (deriv ψ) b * (y - b)) := by fun_prop
  have hd_cont : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hua : u < a
    · exact (haff_a.continuousAt.congr (Filter.Eventually.mono (Iio_mem_nhds hua) fun y hy ↦ by
        simp [d, mem_Iio.mp hy]))
    · by_cases hbu : b < u
      · exact (haff_b.continuousAt.congr (Filter.Eventually.mono (Ioi_mem_nhds hbu) fun y hy ↦ by
          have hyb := mem_Ioi.mp hy
          simp [d, not_lt.mpr (hψ.lt.le.trans hyb.le), hyb]))
      · have hu_mem : u ∈ Icc a b := ⟨not_lt.mp hua, not_lt.mp hbu⟩
        have hsplit : 𝓝 u = 𝓝[<] u ⊔ 𝓝[≥] u := by
          rw [← nhdsWithin_union]; simp [Set.Iio_union_Ici]
        have hsplit2 : 𝓝 u = 𝓝[≤] u ⊔ 𝓝[>] u := by
          rw [← nhdsWithin_union]; simp [Set.Iic_union_Ioi]
        rcases hu_mem.1.eq_or_lt with hua_eq | hau
        · subst u; rw [ContinuousAt, hsplit, tendsto_sup, hd_eq ⟨le_rfl, hψ.lt.le⟩]
          refine ⟨?_, ?_⟩
          · refine (show Tendsto (fun y : ℝ ↦ deriv ψ a + deriv (deriv ψ) a * (y - a))
                (𝓝[<] a) (𝓝 (deriv ψ a)) by
              simpa [sub_self] using (haff_a.tendsto a).mono_left nhdsWithin_le_nhds)
              |>.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by simp [d, mem_Iio.mp hy])
          · have hmem : Icc a b ∈ 𝓝[≥] a := by
              filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (Iio_mem_nhds hψ.lt)] with y h1 h2
              exact ⟨h1, (mem_Iio.mp h2).le⟩
            have hle : 𝓝[≥] a ≤ 𝓝[Icc a b] a :=
              le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem)
            exact ((hψ.hasContinuousSecondDerivOn.continuousOn_deriv a
              ⟨le_rfl, hψ.lt.le⟩).mono_left hle).congr'
              (Filter.Eventually.mono hmem fun y hy ↦ (hd_eq hy).symm)
        · rcases hu_mem.2.eq_or_lt with hub_eq | hub
          · subst u; rw [ContinuousAt, hsplit2, tendsto_sup, hd_eq ⟨hψ.lt.le, le_rfl⟩]
            refine ⟨?_, ?_⟩
            · have hmem : Icc a b ∈ 𝓝[≤] b := by
                filter_upwards [self_mem_nhdsWithin,
                  nhdsWithin_le_nhds (Ioi_mem_nhds hψ.lt)] with y h1 h2
                exact ⟨(mem_Ioi.mp h2).le, h1⟩
              have hle : 𝓝[≤] b ≤ 𝓝[Icc a b] b :=
                le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem)
              exact ((hψ.hasContinuousSecondDerivOn.continuousOn_deriv b
                ⟨hψ.lt.le, le_rfl⟩).mono_left hle).congr'
                (Filter.Eventually.mono hmem fun y hy ↦ (hd_eq hy).symm)
            · refine (show Tendsto (fun y : ℝ ↦ deriv ψ b + deriv (deriv ψ) b * (y - b))
                  (𝓝[>] b) (𝓝 (deriv ψ b)) by
                simpa [sub_self] using (haff_b.tendsto b).mono_left nhdsWithin_le_nhds)
                |>.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
                  have hyb := mem_Ioi.mp hy
                  simp [d, not_lt.mpr (hψ.lt.le.trans hyb.le), hyb])
          · exact (hψ.hasContinuousSecondDerivOn.hasDerivAt_deriv hu_mem).continuousAt.congr
              (Filter.Eventually.mono (Ioo_mem_nhds hau hub) fun y hy ↦
                (hd_eq (Ioo_subset_Icc_self hy)).symm)
  have hγ_deriv : ∀ x : ℝ, HasDerivAt γ (g x) x := fun x ↦
    ((hd_cont.pow 3).integral_hasStrictDerivAt a x).hasDerivAt
  have hderiv_γ : deriv γ = g := funext fun x ↦ (hγ_deriv x).deriv
  have hd_deriv : ∀ x ∈ Icc a b, HasDerivAt d (deriv (deriv ψ) x) x := by
    intro x hx
    have hdx := hψ.hasContinuousSecondDerivOn.hasDerivAt_deriv hx
    have hsplit : ∀ c : ℝ, 𝓝[≠] c = 𝓝[<] c ⊔ 𝓝[>] c := fun c ↦ by
      rw [← nhdsWithin_union]; congr 1; ext u; exact ne_iff_lt_or_gt
    rcases hx.1.eq_or_lt with hxa | hax
    · subst x; rw [hasDerivAt_iff_tendsto_slope, hsplit]; refine tendsto_sup.mpr ⟨?_, ?_⟩
      · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ by
          have hua := mem_Iio.mp hu
          have hne : u - a ≠ 0 := sub_ne_zero.mpr hua.ne
          rw [slope_def_field, hd_eq ⟨le_rfl, hψ.lt.le⟩]
          simp only [d, hua, ↓reduceIte, add_sub_cancel_left]
          exact (mul_div_cancel_right₀ _ hne).symm)
      · refine ((hasDerivAt_iff_tendsto_slope.mp hdx).mono_left
          (nhdsWithin_mono a fun _ h ↦ (mem_Ioi.mp h).ne')).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hψ.lt)] with u h1 h2
        simp [slope, hd_eq ⟨(mem_Ioi.mp h1).le, (mem_Iio.mp h2).le⟩, hd_eq ⟨le_rfl, hψ.lt.le⟩]
    · rcases hx.2.eq_or_lt with hxb | hxb
      · subst x; rw [hasDerivAt_iff_tendsto_slope, hsplit]; refine tendsto_sup.mpr ⟨?_, ?_⟩
        · refine ((hasDerivAt_iff_tendsto_slope.mp hdx).mono_left
            (nhdsWithin_mono b fun _ h ↦ (mem_Iio.mp h).ne)).congr' ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hψ.lt)] with u h1 h2
          simp [slope, hd_eq ⟨(mem_Ioi.mp h2).le, (mem_Iio.mp h1).le⟩, hd_eq ⟨hψ.lt.le, le_rfl⟩]
        · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ by
            have hub := mem_Ioi.mp hu
            have hne : u - b ≠ 0 := sub_ne_zero.mpr hub.ne'
            rw [slope_def_field, hd_eq ⟨hψ.lt.le, le_rfl⟩]
            simp only [d, not_lt.mpr (hψ.lt.le.trans hub.le), hub, ↓reduceIte, add_sub_cancel_left]
            exact (mul_div_cancel_right₀ _ hne).symm)
      · exact hdx.congr_of_eventuallyEq (Filter.Eventually.mono (Ioo_mem_nhds hax hxb)
          fun u hu ↦ hd_eq (Ioo_subset_Icc_self hu))
  have hg_deriv : ∀ x ∈ Icc a b, HasDerivAt g (3 * deriv (deriv ψ) x * (deriv ψ x) ^ 2) x :=
    fun x hx ↦ ((hd_deriv x hx).fun_pow 3).congr_deriv (by rw [hd_eq hx]; ring)
  have hγ_d : ∀ x ∈ Icc a b, deriv γ x = (deriv ψ x) ^ 3 ∧
      deriv (deriv γ) x = 3 * deriv (deriv ψ) x * (deriv ψ x) ^ 2 := fun x hx ↦
    ⟨by rw [hderiv_γ]; simp [g, hd_eq hx], by rw [hderiv_γ]; exact (hg_deriv x hx).deriv⟩
  exact ⟨γ, ⟨fun x hx ↦ ⟨by rw [hderiv_γ]; exact hγ_deriv x,
      by rw [hderiv_γ, (hg_deriv x hx).deriv]; exact hg_deriv x hx⟩,
    ((hψ.hasContinuousSecondDerivOn.continuousOn_deriv_deriv.const_mul 3).mul
      (hψ.hasContinuousSecondDerivOn.continuousOn_deriv.pow 2)).congr fun x hx ↦ (hγ_d x hx).2⟩,
    intervalIntegral.integral_same, intervalIntegral.integral_congr fun _ hu ↦ by
      rw [uIcc_of_le hψ.lt.le] at hu; simp [g, hd_eq hu], hγ_d⟩

private lemma avatar_ratio_ge {a b c₀ : ℝ} {drift φ ψ r : ℝ → ℝ}
    (hφ : IsEntranceScaleOn a b φ) (hdrift : ∀ x ∈ Ioo a b, drift x * deriv φ x = 1)
    (hr_cont : ContinuousOn r (Icc a b)) (hr_eq : ∀ x ∈ Ioo a b, r x = drift x * deriv ψ x)
    (hψ_lb : ∀ x ∈ Icc a b, c₀ * deriv φ x ≤ deriv ψ x) : ∀ x ∈ Icc a b, c₀ ≤ r x := fun x hx ↦ by
  have : (𝓝[Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hφ.lt.ne])
  refine ge_of_tendsto ((hr_cont x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  have hd : 0 ≤ drift y := ((eq_inv_of_mul_eq_one_left (hdrift y hy)) ▸
    inv_pos.mpr (hφ.deriv_pos_of_mem_Ioo hy)).le
  have h := mul_le_mul_of_nonneg_left (hψ_lb y (Ioo_subset_Icc_self hy)) hd
  rw [← hr_eq y hy, mul_left_comm, hdrift y hy, mul_one] at h; exact h

private lemma avatar_ratio_le_one {a b : ℝ} {drift φ ψ r : ℝ → ℝ}
    (hφ : IsEntranceScaleOn a b φ) (hdrift : ∀ x ∈ Ioo a b, drift x * deriv φ x = 1)
    (hr_cont : ContinuousOn r (Icc a b)) (hr_eq : ∀ x ∈ Ioo a b, r x = drift x * deriv ψ x)
    (hψ_ub : ∀ x ∈ Icc a b, deriv ψ x ≤ deriv φ x) : ∀ x ∈ Icc a b, r x ≤ 1 := fun x hx ↦ by
  have : (𝓝[Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hφ.lt.ne])
  refine le_of_tendsto ((hr_cont x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  rw [hr_eq y hy, ← hdrift y hy]
  exact mul_le_mul_of_nonneg_left (hψ_ub y (Ioo_subset_Icc_self hy))
    ((eq_inv_of_mul_eq_one_left (hdrift y hy)) ▸ inv_pos.mpr (hφ.deriv_pos_of_mem_Ioo hy)).le

end ScaleAndAvatars

section EntranceAbsorptionDiffusion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Entrance-to-absorption diffusion on $[a, b]$ ($a < b$) with drift `drift` and variance $2$
(generator $\mathcal{L}_{\mathrm{drift}, 2} f = \mathrm{drift} \cdot f' + f''$), started at $a$ and
absorbed at $b$ at the a.s. finite hitting time $\tau$, via the stopped Itô formula. -/
def IsEntranceAbsorptionDiffusion (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (a b : ℝ) (drift : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) : Prop :=
  a < b ∧ ∃ (hB : IsFilteredPreBrownianReal ℱ B P),
    (∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) ∧ Adapted ℱ X ∧ Measurable τ ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧ (∀ᵐ ω ∂P, X 0 ω = a) ∧
    (∀ᵐ ω ∂P, X (τ ω) ω = b) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → X t ω ∈ Icc a b) ∧
    ∀ (f Lf : ℝ → ℝ), HasContinuousSecondDerivOn (Icc a b) f → ContinuousOn Lf (Icc a b) →
      (∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x) →
      let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ τ ω then √2 * deriv f (X s ω) else 0
      BrownianIntegrable ℱ P H ∧ ∀ T : ℝ≥0, ∀ᵐ ω ∂P, f (X (min T (τ ω)) ω) - f a -
        (∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)) = hB.itoIntegral H T ω

@[simp, grind =] lemma isEntranceAbsorptionDiffusion_iff {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {a b : ℝ} {drift : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} :
    IsEntranceAbsorptionDiffusion P ℱ B a b drift X τ ↔
      a < b ∧ ∃ (hB : IsFilteredPreBrownianReal ℱ B P),
        (∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) ∧ Adapted ℱ X ∧ Measurable τ ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧ (∀ᵐ ω ∂P, X 0 ω = a) ∧
        (∀ᵐ ω ∂P, X (τ ω) ω = b) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → X t ω ∈ Icc a b) ∧
        ∀ (f Lf : ℝ → ℝ), HasContinuousSecondDerivOn (Icc a b) f → ContinuousOn Lf (Icc a b) →
          (∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x) →
          let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ τ ω then √2 * deriv f (X s ω) else 0
          BrownianIntegrable ℱ P H ∧ ∀ T : ℝ≥0, ∀ᵐ ω ∂P, f (X (min T (τ ω)) ω) - f a -
            (∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)) =
              hB.itoIntegral H T ω := Iff.rfl

namespace IsEntranceAbsorptionDiffusion
variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {a b : ℝ} {drift : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}

private lemma continuousOn_comp_path {g : ℝ → ℝ} {t : ℝ≥0} {ω : Ω}
    (hg : ContinuousOn g (Icc a b)) (hcont : Continuous (fun s ↦ X s ω))
    (hmem : ∀ s : ℝ≥0, s ≤ τ ω → X s ω ∈ Icc a b) (ht : t ≤ τ ω) :
    ContinuousOn (fun s : ℝ ↦ g (X s.toNNReal ω)) (Icc 0 (t : ℝ)) :=
  hg.comp (hcont.comp continuous_real_toNNReal).continuousOn fun _ hs ↦
    hmem _ ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)

private lemma tendsto_stopped_driftIntegral (Lf : ℝ → ℝ) (ω : Ω) :
    Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..((min (n : ℝ≥0) (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω))
      atTop (𝓝 (∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω))) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (τ ω)
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
    rw [min_eq_right (hN.trans (Nat.cast_le.mpr hn))]

private lemma intervalIntegral_mono_stopping {g : ℝ → ℝ} {t₁ t₂ : ℝ≥0} {ω : Ω}
    (hg : ContinuousOn g (Icc a b)) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hcont : Continuous (fun t ↦ X t ω)) (hmem : ∀ t : ℝ≥0, t ≤ τ ω → X t ω ∈ Icc a b)
    (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ τ ω) :
    ∫ s in (0 : ℝ)..(t₁ : ℝ), g (X s.toNNReal ω) ≤
      ∫ s in (0 : ℝ)..(t₂ : ℝ), g (X s.toNNReal ω) := by
  have hle : (t₁ : ℝ) ≤ (t₂ : ℝ) := NNReal.coe_le_coe.mpr ht12
  have hc := continuousOn_comp_path (X := X) (τ := τ) hg hcont hmem ht2
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc (μ := volume) t₁.coe_nonneg)
    ((hc.mono (Icc_subset_Icc_left t₁.coe_nonneg)).intervalIntegrable_of_Icc (μ := volume) hle)
  linarith [intervalIntegral.integral_nonneg (μ := volume) hle fun _ hs ↦
    hg_nn _ (hmem _ ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht2))]

private lemma driftIntegral_bounds {Lf : ℝ → ℝ} {ω : Ω}
    (hLf : ContinuousOn Lf (Icc a b)) (hcont : Continuous (fun t ↦ X t ω))
    (hmem : ∀ t : ℝ≥0, t ≤ τ ω → X t ω ∈ Icc a b) :
    (∀ {c : ℝ}, (∀ x ∈ Icc a b, c ≤ Lf x) →
      c * (τ ω : ℝ) ≤ ∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω)) ∧
    (∀ {c : ℝ}, (∀ x ∈ Icc a b, Lf x ≤ c) →
      ∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω) ≤ c * (τ ω : ℝ)) := by
  have hint := (continuousOn_comp_path (X := X) (τ := τ) hLf hcont hmem
    le_rfl).intervalIntegrable_of_Icc (μ := volume) (τ ω).coe_nonneg
  have hmx : ∀ s ∈ Icc (0 : ℝ) (τ ω : ℝ), X s.toNNReal ω ∈ Icc a b :=
    fun _ hs ↦ hmem _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  exact ⟨fun h ↦ by
      simpa [mul_comm] using intervalIntegral.integral_mono_on (τ ω).coe_nonneg
        intervalIntegrable_const hint fun s hs ↦ h _ (hmx s hs),
    fun h ↦ by
      simpa [mul_comm] using intervalIntegral.integral_mono_on (τ ω).coe_nonneg
        hint intervalIntegrable_const fun s hs ↦ h _ (hmx s hs)⟩

private lemma integral_timeMeasure_stopped_sq {g : ℝ≥0 → ℝ} (T t₀ : ℝ≥0) :
    ∫ t : ℝ≥0, (if t ≤ t₀ then √2 * g t else 0) ^ 2 ∂(timeMeasure T) =
      2 * ∫ s in (0 : ℝ)..((min T t₀ : ℝ≥0) : ℝ), (g s.toNNReal) ^ 2 := by
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T) = volume.restrict (Ioc 0 (T : ℝ)) := by
    ext s hs; rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
      timeMeasure_apply T (NNReal.continuous_coe.measurable hs), Measure.restrict_apply hs]
    congr 1; ext x
    exact ⟨fun ⟨_, ⟨h1, h2⟩, ht⟩ ↦ ht ▸ ⟨h1, h2.1, h2.2⟩, fun ⟨h1, h2, h3⟩ ↦
      ⟨x.toNNReal, ⟨by simpa [Real.coe_toNNReal x h2.le] using h1, Real.toNNReal_pos.mpr h2,
        Real.toNNReal_le_iff_le_coe.mpr h3⟩, Real.coe_toNNReal x h2.le⟩⟩
  let h : ℝ → ℝ := (Iic (t₀ : ℝ)).indicator fun s ↦ 2 * (g s.toNNReal) ^ 2
  have hcomp : (fun t : ℝ≥0 ↦ (if t ≤ t₀ then √2 * g t else 0) ^ 2) =
      fun t : ℝ≥0 ↦ h (t : ℝ) := by
    ext t; by_cases ht : t ≤ t₀
    · simp [ht, NNReal.coe_le_coe.mpr ht, h, mul_pow, Real.sq_sqrt zero_le_two]
    · simp [ht, show ¬ (t : ℝ) ≤ (t₀ : ℝ) from fun hc ↦ ht (NNReal.coe_le_coe.mp hc), h]
  have hinter : Iic (t₀ : ℝ) ∩ Ioc (0 : ℝ) (T : ℝ) = Ioc (0 : ℝ) ((min T t₀ : ℝ≥0) : ℝ) := by
    ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc, NNReal.coe_min, le_min_iff]; tauto
  rw [hcomp, ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map, hmap,
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hinter,
    ← intervalIntegral.integral_of_le (min T t₀).coe_nonneg, intervalIntegral.integral_const_mul]

private lemma integrable_of_lintegral_le {f : Ω → ℝ} {B : ℝ}
    (hf_m : AEStronglyMeasurable f P) (hf_nn : 0 ≤ᵐ[P] f) (hB : 0 ≤ B)
    (hl : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal B) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ B := by
  have hint : Integrable f P := ⟨hf_m, by
    rw [HasFiniteIntegral, lintegral_congr_ae (hf_nn.mono fun _ h ↦ Real.eNorm_eq_ofReal h)]
    exact hl.trans_lt ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hf_nn] at hl
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hB).mp hl⟩

private lemma probReal_le_of_sq_markov [IsProbabilityMeasure P]
    {E : Set Ω} {Z : Ω → ℝ} {δ V : ℝ} (hδ : 0 < δ)
    (hZ_int : Integrable (fun ω ↦ (Z ω) ^ 2) P) (hZ_le : ∫ ω, (Z ω) ^ 2 ∂P ≤ V)
    (hbound : ∀ᵐ ω ∂P, ω ∈ E → δ ^ 2 ≤ (Z ω) ^ 2) : P.real E ≤ V / δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hmk : ENNReal.ofReal (δ ^ 2) * P {ω | δ ^ 2 ≤ (Z ω) ^ 2} ≤
      ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ 2) ∂P := by
    simpa [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] using
      mul_meas_ge_le_lintegral₀ (hZ_int.aemeasurable.ennreal_ofReal) (ENNReal.ofReal (δ ^ 2))
  have hmul : ENNReal.ofReal (δ ^ 2 * P.real E) ≤ ENNReal.ofReal V := by
    rw [ENNReal.ofReal_mul hδ2.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P E)]
    exact (mul_le_mul_of_nonneg_left (measure_mono_ae
      (show E ≤ᵐ[P] {ω | δ ^ 2 ≤ (Z ω) ^ 2} from hbound)) bot_le).trans (hmk.trans
      ((ofReal_integral_eq_lintegral_ofReal hZ_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm ▸ ENNReal.ofReal_le_ofReal hZ_le))
  exact (le_div_iff₀ hδ2).mpr <| by
    linarith [(ENNReal.ofReal_le_ofReal_iff ((integral_nonneg fun _ ↦ sq_nonneg _).trans hZ_le)).mp
      hmul]

variable (hX : IsEntranceAbsorptionDiffusion P ℱ B a b drift X τ)
include hX

protected lemma lt : a < b := hX.1

protected lemma isFilteredPreBrownianReal : IsFilteredPreBrownianReal ℱ B P := hX.2.choose

protected lemma isProbabilityMeasure : IsProbabilityMeasure P :=
  (hX.isFilteredPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure

protected lemma ae_continuous_brownian : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := hX.2.choose_spec.1

protected lemma adapted : Adapted ℱ X := hX.2.choose_spec.2.1

protected lemma measurable_hittingTime : Measurable τ := hX.2.choose_spec.2.2.1

protected lemma ae_continuous : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.2.choose_spec.2.2.2.1

protected lemma ae_apply_zero : ∀ᵐ ω ∂P, X 0 ω = a := hX.2.choose_spec.2.2.2.2.1

protected lemma ae_apply_hittingTime : ∀ᵐ ω ∂P, X (τ ω) ω = b := hX.2.choose_spec.2.2.2.2.2.1

protected lemma ae_mem_Icc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → X t ω ∈ Icc a b :=
  hX.2.choose_spec.2.2.2.2.2.2.1

private lemma integrable_comp_stopped {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (T : ℝ≥0) :
    Integrable (fun ω ↦ f (X (min T (τ ω)) ω)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let σ : Ω → ℝ≥0 := fun ω ↦ min T (τ ω)
  let q : ℕ → ℕ → ℝ≥0 := fun n m ↦ (m : ℝ≥0) / ((n : ℝ≥0) + 1)
  have happrox : ∀ n, Measurable (fun ω ↦ X (q n ⌊((n : ℝ) + 1) * (σ ω : ℝ)⌋₊) ω) := fun n s hs ↦ by
    rw [show (fun ω ↦ X (q n ⌊((n : ℝ) + 1) * (σ ω : ℝ)⌋₊) ω) ⁻¹' s =
        ⋃ m : ℕ, {ω | ⌊((n : ℝ) + 1) * (σ ω : ℝ)⌋₊ = m} ∩ (X (q n m)) ⁻¹' s by ext; simp]
    exact MeasurableSet.iUnion fun m ↦ ((Nat.floor_mono.measurable.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp (measurable_const.min hX.measurable_hittingTime))))
      (measurableSet_singleton m)).inter (((hX.adapted (q n m)).mono (ℱ.le _) le_rfl) hs)
  have haeX : AEMeasurable (fun ω ↦ X (σ ω) ω) P := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (happrox n).aemeasurable) ?_
    filter_upwards [hX.ae_continuous] with ω hω
    have hlo : Tendsto (fun n : ℕ ↦ (σ ω : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (σ ω : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (σ ω : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine hω.continuousAt.tendsto.comp (NNReal.tendsto_coe.mp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)))
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [q, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [sub_div' hn.ne', div_le_div_iff_of_pos_right hn]
      linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) * (σ ω : ℝ))]
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [q, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [div_le_iff₀ hn]; linarith [Nat.floor_le (a := ((n : ℝ) + 1) * (σ ω : ℝ)) (by positivity)]
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX.lt.le) hf.norm
  exact Integrable.of_bound (((hf.comp_continuous (continuous_const.max
      (continuous_const.min continuous_id)) fun x ↦ ⟨le_max_left a _, max_le hX.lt.le
      (min_le_left b x)⟩).measurable.comp_aemeasurable haeX).aestronglyMeasurable.congr
      (hX.ae_mem_Icc.mono fun _ hω ↦ by
        have hx := hω _ (min_le_right T _); simp [σ, min_eq_right hx.2, max_eq_right hx.1]))
    ‖f x₀‖ (hX.ae_mem_Icc.mono fun _ hω ↦ hx₀ (hω _ (min_le_right T _)))

private lemma integrable_and_stopped_dynkin {f Lf : ℝ → ℝ}
    (hf : HasContinuousSecondDerivOn (Icc a b) f) (hLf : ContinuousOn Lf (Icc a b))
    (hgen : ∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x) (T : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)) P ∧
      (∫ ω, f (X (min T (τ ω)) ω) ∂P) - f a =
        ∫ ω, (∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨hH, hito⟩ := hX.2.choose_spec.2.2.2.2.2.2.2 f Lf hf hLf hgen
  have hM := (hX.isFilteredPreBrownianReal.memLp_itoIntegral hX.ae_continuous_brownian hH
    T).integrable one_le_two
  have hf_int := hX.integrable_comp_stopped hf.continuousOn T
  have h1 : Integrable (fun ω ↦ f (X (min T (τ ω)) ω) - f a) P := hf_int.sub (integrable_const _)
  have hae : (fun ω ↦ ∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)) =ᵐ[P]
      fun ω ↦ (f (X (min T (τ ω)) ω) - f a) - hX.isFilteredPreBrownianReal.itoIntegral
        (fun s ω ↦ if s ≤ τ ω then √2 * deriv f (X s ω) else 0) T ω :=
    (hito T).mono fun _ hω ↦ by linarith
  refine ⟨(h1.sub hM).congr (hae.symm.mono fun _ h ↦ h), ?_⟩
  rw [integral_congr_ae hae, integral_sub h1 hM, integral_sub hf_int (integrable_const _),
    integral_const,
    hX.isFilteredPreBrownianReal.integral_itoIntegral_eq_zero hX.ae_continuous_brownian hH T]; simp

/-- Stopped Dynkin expectation identity at any deterministic horizon $T \ge 0$. -/
theorem stopped_dynkin_integral_eq {f Lf : ℝ → ℝ}
    (hf : HasContinuousSecondDerivOn (Icc a b) f) (hLf : ContinuousOn Lf (Icc a b))
    (hgen : ∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x) (T : ℝ≥0) :
    (∫ ω, f (X (min T (τ ω)) ω) ∂P) - f a =
      ∫ ω, (∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)) ∂P :=
  (hX.integrable_and_stopped_dynkin hf hLf hgen T).2

private lemma tendsto_integral_comp_stopped {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, f (X (min (n : ℝ≥0) (τ ω)) ω) ∂P) atTop (𝓝 (f b)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX.lt.le) hf.norm
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f x₀‖)
    (fun n ↦ (hX.integrable_comp_stopped hf (n : ℝ≥0)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ hX.ae_mem_Icc.mono fun _ hω ↦ hx₀ (hω _ (min_le_right _ _)))
    (hX.ae_apply_hittingTime.mono fun ω hω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (τ ω)
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
        rw [min_eq_right (hN.trans (Nat.cast_le.mpr hn)), hω])
  rwa [integral_const, probReal_univ, one_smul] at hlim

/-- Full hitting-time Dynkin expectation identity for nonnegative generator actions $L_f \ge 0$. -/
theorem dynkin_hitting_integral_eq_of_nonneg {f Lf : ℝ → ℝ}
    (hf : HasContinuousSecondDerivOn (Icc a b) f) (hLf : ContinuousOn Lf (Icc a b))
    (hgen : ∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x)
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ Lf x) :
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω)) P ∧
      f b - f a = ∫ ω, (∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω)) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let g : ℕ → Ω → ℝ := fun n ω ↦
    ∫ s in (0 : ℝ)..((min (n : ℝ≥0) (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)
  let G : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω)
  have hg_int : ∀ n, Integrable (g n) P :=
    fun n ↦ (hX.integrable_and_stopped_dynkin hf hLf hgen (n : ℝ≥0)).1
  have hnn : ∀ t : Ω → ℝ≥0, (∀ ω, t ω ≤ τ ω) →
      0 ≤ᵐ[P] fun ω ↦ ∫ s in (0 : ℝ)..(t ω : ℝ), Lf (X s.toNNReal ω) := fun t ht ↦
    hX.ae_mem_Icc.mono fun _ hmem ↦ intervalIntegral.integral_nonneg (t _).coe_nonneg fun _ hs ↦
      hnonneg _ (hmem _ ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (ht _)))
  have hlim_g : Tendsto (fun n : ℕ ↦ ∫ ω, g n ω ∂P) atTop (𝓝 (f b - f a)) := by
    have : (fun n : ℕ ↦ ∫ ω, g n ω ∂P) =
        fun n : ℕ ↦ (∫ ω, f (X (min (n : ℝ≥0) (τ ω)) ω) ∂P) - f a :=
      funext fun n ↦ (hX.stopped_dynkin_integral_eq hf hLf hgen (n : ℝ≥0)).symm
    exact this ▸ (hX.tendsto_integral_comp_stopped hf.continuousOn).sub tendsto_const_nhds
  have hG_lint : ∫⁻ ω, ENNReal.ofReal (G ω) ∂P = ENNReal.ofReal (f b - f a) := by
    have hlint := lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hg_int n).aemeasurable.ennreal_ofReal)
      ((hX.ae_continuous.and hX.ae_mem_Icc).mono fun _ h _ _ hmn ↦
        ENNReal.ofReal_le_ofReal (intervalIntegral_mono_stopping hLf hnonneg h.1 h.2
          (min_le_min_right _ (Nat.cast_le.mpr hmn)) (min_le_right _ _)))
      (Eventually.of_forall fun ω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_stopped_driftIntegral (X := X) (τ := τ) Lf ω))
    have heq : (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g n ω) ∂P) =
        fun n ↦ ENNReal.ofReal (∫ ω, g n ω ∂P) :=
      funext fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hg_int n)
        (hnn _ fun _ ↦ min_le_right _ _)).symm
    rw [heq] at hlint
    exact tendsto_nhds_unique hlint (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_g)
  have hfb_nn : 0 ≤ f b - f a := ge_of_tendsto' hlim_g
    fun n ↦ integral_nonneg_of_ae (hnn _ fun _ ↦ min_le_right _ _)
  have hG_nn := hnn τ fun _ ↦ le_rfl
  obtain ⟨hG_int, _⟩ := integrable_of_lintegral_le
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hg_int n).aestronglyMeasurable)
      (Eventually.of_forall (tendsto_stopped_driftIntegral (X := X) (τ := τ) Lf)))
    hG_nn hfb_nn hG_lint.le
  have hof := ofReal_integral_eq_lintegral_ofReal hG_int hG_nn; rw [hG_lint] at hof
  exact ⟨hG_int, ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hG_nn) hfb_nn).mp hof).symm⟩

/-- Full hitting-time Dynkin expectation identity for any continuous $L_f$ when $\tau \in L^1$. -/
theorem dynkin_hitting_integral_eq_of_integrable
    (hτ_int : Integrable (fun ω ↦ (τ ω : ℝ)) P) {f Lf : ℝ → ℝ}
    (hf : HasContinuousSecondDerivOn (Icc a b) f) (hLf : ContinuousOn Lf (Icc a b))
    (hgen : ∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x) :
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω)) P ∧
      f b - f a = ∫ ω, (∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω)) ∂P := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX.lt.le) hLf.norm
  let g : ℕ → Ω → ℝ := fun n ω ↦
    ∫ s in (0 : ℝ)..((min (n : ℝ≥0) (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)
  have hg_m : ∀ n, AEStronglyMeasurable (g n) P :=
    fun n ↦ (hX.integrable_and_stopped_dynkin hf hLf hgen (n : ℝ≥0)).1.aestronglyMeasurable
  have hnorm_b : ∀ (t : Ω → ℝ≥0), (∀ ω, t ω ≤ τ ω) → ∀ᵐ ω ∂P,
      ‖∫ s in (0 : ℝ)..(t ω : ℝ), Lf (X s.toNNReal ω)‖ ≤ ‖Lf x₀‖ * (τ ω : ℝ) := fun t ht ↦
    hX.ae_mem_Icc.mono fun ω hω ↦ by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖Lf x₀‖)
        (f := fun s : ℝ ↦ Lf (X s.toNNReal ω)) (a := (0 : ℝ)) (b := (t ω : ℝ)) fun _ hs ↦ by
          rw [uIoc_of_le (t ω).coe_nonneg] at hs
          exact hx₀ (hω _ ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (ht ω)))
      rw [sub_zero, abs_of_nonneg (t ω).coe_nonneg] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ht ω)) (norm_nonneg _))
  refine ⟨(hτ_int.const_mul ‖Lf x₀‖).mono' (aestronglyMeasurable_of_tendsto_ae atTop hg_m
      (Eventually.of_forall (tendsto_stopped_driftIntegral (X := X) (τ := τ) Lf)))
      (hnorm_b τ fun _ ↦ le_rfl),
    tendsto_nhds_unique ?_ (tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Lf x₀‖ * (τ ω : ℝ))
      hg_m (hτ_int.const_mul ‖Lf x₀‖) (fun n ↦ hnorm_b _ fun _ ↦ min_le_right _ _)
      (Eventually.of_forall (tendsto_stopped_driftIntegral (X := X) (τ := τ) Lf)))⟩
  have : (fun n : ℕ ↦ ∫ ω, g n ω ∂P) = fun n : ℕ ↦ (∫ ω, f (X (min (n : ℝ≥0) (τ ω)) ω) ∂P) - f a :=
    funext fun n ↦ (hX.stopped_dynkin_integral_eq hf hLf hgen (n : ℝ≥0)).symm
  exact this ▸ (hX.tendsto_integral_comp_stopped hf.continuousOn).sub tendsto_const_nhds

private lemma integrable_stopped_deriv_sq {f Lf : ℝ → ℝ}
    (hf : HasContinuousSecondDerivOn (Icc a b) f) (hLf : ContinuousOn Lf (Icc a b))
    (hgen : ∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x) (T : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ),
      (deriv f (X s.toNNReal ω)) ^ 2) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [show (fun ω ↦ ∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ), (deriv f (X s.toNNReal ω)) ^ 2) =
      fun ω ↦ (1 / 2 : ℝ) * ∫ t : ℝ≥0,
        (if t ≤ τ ω then √2 * deriv f (X t ω) else 0) ^ 2 ∂(timeMeasure T) by
    ext ω; rw [integral_timeMeasure_stopped_sq T (τ ω)]; ring]
  exact (((hX.2.choose_spec.2.2.2.2.2.2.2 f Lf hf hLf hgen).1.memLp_timeMeasure
    T).integrable_sq.integral_prod_right).const_mul (1 / 2 : ℝ)

/-- Stopped Itô-isometry second-moment identity at any horizon $T \ge 0$ (sharp factor $2$). -/
theorem stopped_ito_sq_integral_eq {f Lf : ℝ → ℝ}
    (hf : HasContinuousSecondDerivOn (Icc a b) f) (hLf : ContinuousOn Lf (Icc a b))
    (hgen : ∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x) (T : ℝ≥0) :
    ∫ ω, (f (X (min T (τ ω)) ω) - f a -
        ∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)) ^ 2 ∂P =
      2 * ∫ ω, (∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ),
        (deriv f (X s.toNNReal ω)) ^ 2) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨hH, hito⟩ := hX.2.choose_spec.2.2.2.2.2.2.2 f Lf hf hLf hgen
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦
      (if p.1 ≤ τ p.2 then √2 * deriv f (X p.1 p.2) else 0) ^ 2) ((timeMeasure T).prod P) :=
    (hH.memLp_timeMeasure T).integrable_sq
  rw [integral_congr_ae ((hito T).mono fun _ hω ↦ by rw [hω]),
    hX.isFilteredPreBrownianReal.integral_sq_itoIntegral hX.ae_continuous_brownian hH T,
    integral_prod_symm _ hint]
  simp_rw [integral_timeMeasure_stopped_sq T]; exact integral_const_mul 2 _

/-- Full hitting-time $L^2$ Fatou bound: uniform $\mathbb{E}[\int_0^{T \wedge \tau} (f'(X_s))^2\,
\mathrm{d}s] \le V$ implies the compensated hitting-time residual lies in $L^2$ with
second moment $\le 2 V$. -/
theorem ito_hitting_sq_integral_le {f Lf : ℝ → ℝ}
    (hf : HasContinuousSecondDerivOn (Icc a b) f) (hLf : ContinuousOn Lf (Icc a b))
    (hgen : ∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x)
    {V : ℝ} (hV_nonneg : 0 ≤ V)
    (hV : ∀ T : ℝ≥0, ∫ ω, (∫ s in (0 : ℝ)..((min T (τ ω) : ℝ≥0) : ℝ),
      (deriv f (X s.toNNReal ω)) ^ 2) ∂P ≤ V) :
    Integrable (fun ω ↦ (f b - f a - ∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω)) ^ 2) P ∧
      ∫ ω, (f b - f a - ∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω)) ^ 2 ∂P ≤ 2 * V := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨hH, hito⟩ := hX.2.choose_spec.2.2.2.2.2.2.2 f Lf hf hLf hgen
  let Z : ℕ → Ω → ℝ := fun n ω ↦ f (X (min (n : ℝ≥0) (τ ω)) ω) - f a -
    ∫ s in (0 : ℝ)..((min (n : ℝ≥0) (τ ω) : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)
  have hZ_int : ∀ n, Integrable (fun ω ↦ (Z n ω) ^ 2) P := fun n ↦
    (hX.isFilteredPreBrownianReal.memLp_itoIntegral hX.ae_continuous_brownian hH
      (n : ℝ≥0)).integrable_sq.congr ((hito (n : ℝ≥0)).mono fun _ hω ↦ by dsimp only [Z]; rw [hω])
  have hZ_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Z n ω) ^ 2) atTop
      (𝓝 ((f b - f a - ∫ s in (0 : ℝ)..(τ ω : ℝ), Lf (X s.toNNReal ω)) ^ 2)) :=
    hX.ae_apply_hittingTime.mono fun ω hω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (τ ω)
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
        dsimp only [Z]; rw [min_eq_right (hN.trans (Nat.cast_le.mpr hn)), hω]
  refine integrable_of_lintegral_le
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hZ_int n).aestronglyMeasurable) hZ_lim)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (by positivity) ?_
  rw [lintegral_congr_ae (hZ_lim.mono fun _ hω ↦
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq.symm)]
  refine (lintegral_liminf_le' fun n ↦ (hZ_int n).aemeasurable.ennreal_ofReal).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently)
  rw [← ofReal_integral_eq_lintegral_ofReal (hZ_int n) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    have hsq := hX.stopped_ito_sq_integral_eq hf hLf hgen (n : ℝ≥0)
    have hle := hV (n : ℝ≥0); dsimp only [Z] at hsq ⊢; linarith)

/-- General mean hitting-time upper bound from $L_f \ge c > 0$ on $[a, b]$. -/
theorem integrable_hittingTime_and_integral_le {f Lf : ℝ → ℝ}
    (hf : HasContinuousSecondDerivOn (Icc a b) f) (hLf : ContinuousOn Lf (Icc a b))
    (hgen : ∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ x ∈ Icc a b, c ≤ Lf x) :
    Integrable (fun ω ↦ (τ ω : ℝ)) P ∧ ∫ ω, (τ ω : ℝ) ∂P ≤ (f b - f a) / c := by
  obtain ⟨hG_int, hG_eq⟩ := hX.dynkin_hitting_integral_eq_of_nonneg hf hLf hgen
    fun x hx ↦ hc.le.trans (hbound x hx)
  have hle_ae := (hX.ae_continuous.and hX.ae_mem_Icc).mono fun _ h ↦
    (driftIntegral_bounds hLf h.1 h.2).1 hbound
  have hτ_int : Integrable (fun ω ↦ (τ ω : ℝ)) P := (hG_int.div_const c).mono'
    (NNReal.continuous_coe.measurable.comp hX.measurable_hittingTime).aestronglyMeasurable
    (hle_ae.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (τ ω).coe_nonneg, le_div_iff₀ hc]; linarith)
  have hle := integral_mono_ae (hτ_int.const_mul c) hG_int hle_ae
  rw [integral_const_mul, ← hG_eq] at hle
  exact ⟨hτ_int, (le_div_iff₀ hc).mpr (by linarith)⟩

/-- General mean hitting-time lower bound from $L_f \le c$ ($c > 0$) when $\tau \in L^1$. -/
theorem integral_hittingTime_ge (hτ_int : Integrable (fun ω ↦ (τ ω : ℝ)) P) {f Lf : ℝ → ℝ}
    (hf : HasContinuousSecondDerivOn (Icc a b) f) (hLf : ContinuousOn Lf (Icc a b))
    (hgen : ∀ x ∈ Ioo a b, Lf x = diffusionGenerator drift (fun _ ↦ 2) f x)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ x ∈ Icc a b, Lf x ≤ c) :
    (f b - f a) / c ≤ ∫ ω, (τ ω : ℝ) ∂P := by
  obtain ⟨hG_int, hG_eq⟩ := hX.dynkin_hitting_integral_eq_of_integrable hτ_int hf hLf hgen
  have := integral_mono_ae hG_int (hτ_int.const_mul c) ((hX.ae_continuous.and hX.ae_mem_Icc).mono
    fun _ h ↦ (driftIntegral_bounds hLf h.1 h.2).2 hbound)
  rw [← hG_eq, integral_const_mul] at this; exact (div_le_iff₀ hc).mpr (by linarith)

private lemma ito_hitting_sq_le_of_avatar {ψ r : ℝ → ℝ} (hψ : IsEntranceScaleOn a b ψ)
    (hr_cont : ContinuousOn r (Icc a b)) (hr_eq : ∀ x ∈ Ioo a b, r x = drift x * deriv ψ x)
    {c₃ : ℝ} (hc₃ : 0 < c₃) (hbound : ∀ x ∈ Icc a b, c₃ ≤ r x + 3 * deriv (deriv ψ) x) :
    Integrable (fun ω ↦ (ψ b - ψ a - ∫ s in (0 : ℝ)..(τ ω : ℝ),
        (r (X s.toNNReal ω) + deriv (deriv ψ) (X s.toNNReal ω))) ^ 2) P ∧
      ∫ ω, (ψ b - ψ a - ∫ s in (0 : ℝ)..(τ ω : ℝ),
          (r (X s.toNNReal ω) + deriv (deriv ψ) (X s.toNNReal ω))) ^ 2 ∂P ≤
        2 * ((∫ u in a..b, (deriv ψ u) ^ 3) / c₃) := by
  obtain ⟨γ, hγ_c2, hγa, hγb, hγ_d⟩ := hasContinuousSecondDerivOn_cubeIntegral hψ
  let Lψ : ℝ → ℝ := fun x ↦ r x + deriv (deriv ψ) x
  have hLψ_c : ContinuousOn Lψ (Icc a b) :=
    hr_cont.add hψ.hasContinuousSecondDerivOn.continuousOn_deriv_deriv
  have hLψ_g : ∀ x ∈ Ioo a b, Lψ x = diffusionGenerator drift (fun _ ↦ 2) ψ x := fun x hx ↦ by
    simp only [Lψ, diffusionGenerator_apply, hr_eq x hx]; ring
  let Lγ : ℝ → ℝ := fun x ↦ (r x + 3 * deriv (deriv ψ) x) * (deriv ψ x) ^ 2
  have hLγ_c : ContinuousOn Lγ (Icc a b) :=
    (hr_cont.add (hψ.hasContinuousSecondDerivOn.continuousOn_deriv_deriv.const_mul 3)).mul
      (hψ.hasContinuousSecondDerivOn.continuousOn_deriv.pow 2)
  have hLγ_nn : ∀ x ∈ Icc a b, 0 ≤ Lγ x := fun x hx ↦
    mul_nonneg (hc₃.le.trans (hbound x hx)) (sq_nonneg _)
  obtain ⟨hG_int, hG_eq⟩ := hX.dynkin_hitting_integral_eq_of_nonneg hγ_c2 hLγ_c (fun x hx ↦ by
    obtain ⟨hd1, hd2⟩ := hγ_d x (Ioo_subset_Icc_self hx)
    simp only [Lγ, diffusionGenerator_apply, hr_eq x hx, hd1, hd2]; ring) hLγ_nn
  refine hX.ito_hitting_sq_integral_le hψ.hasContinuousSecondDerivOn hLψ_c hLψ_g
    (div_nonneg hψ.integral_deriv_cubed_pos.le hc₃.le) fun T ↦ (le_div_iff₀ hc₃).mpr ?_
  have hint_le := integral_mono_ae ((hX.integrable_stopped_deriv_sq hψ.hasContinuousSecondDerivOn
      hLψ_c hLψ_g T).const_mul c₃) hG_int
    ((hX.ae_continuous.and hX.ae_mem_Icc).mono fun ω h ↦ by
      let t : ℝ≥0 := min T (τ ω); have ht : t ≤ τ ω := min_le_right _ _
      refine (le_trans (by
        dsimp only; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on t.coe_nonneg
          ((continuousOn_comp_path (X := X) (τ := τ)
            ((hψ.hasContinuousSecondDerivOn.continuousOn_deriv.pow 2).const_mul c₃) h.1 h.2
              ht).intervalIntegrable_of_Icc (μ := volume) t.coe_nonneg)
          ((continuousOn_comp_path (X := X) (τ := τ) hLγ_c h.1 h.2
            ht).intervalIntegrable_of_Icc (μ := volume) t.coe_nonneg) fun _ hs ↦
              mul_le_mul_of_nonneg_right
                (hbound _ (h.2 _ ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht))) (sq_nonneg _))
        (intervalIntegral_mono_stopping hLγ_c hLγ_nn h.1 h.2 ht le_rfl)))
  rw [integral_const_mul, ← hG_eq, hγa, sub_zero, hγb] at hint_le; linarith

section AvatarBounds
variable {φ : ℝ → ℝ} (hφ : IsEntranceScaleOn a b φ)
  (hdrift : ∀ x ∈ Ioo a b, drift x * deriv φ x = 1)
include hφ hdrift

/-- Upper avatar mean hitting-time bound: $\mathbb{E}[\tau] \le \psi(b) / (1 + m)$. -/
theorem integral_hittingTime_le_of_upperAvatar {ψ r : ℝ → ℝ} (hψ : ψ ∈ upperAvatarSet a b φ)
    (hr_cont : ContinuousOn r (Icc a b)) (hr_eq : ∀ x ∈ Ioo a b, r x = drift x * deriv ψ x)
    {m : ℝ} (hm : 0 < 1 + m) (hψ'' : ∀ x ∈ Icc a b, m ≤ deriv (deriv ψ) x) :
    Integrable (fun ω ↦ (τ ω : ℝ)) P ∧ ∫ ω, (τ ω : ℝ) ∂P ≤ ψ b / (1 + m) := by
  have hr_ge := avatar_ratio_ge (c₀ := 1) hφ hdrift hr_cont hr_eq
    fun x hx ↦ by simpa using hψ.2 x hx
  simpa [hψ.1.apply_left] using hX.integrable_hittingTime_and_integral_le
    hψ.1.hasContinuousSecondDerivOn
    (hr_cont.add hψ.1.hasContinuousSecondDerivOn.continuousOn_deriv_deriv)
    (fun x hx ↦ by simp only [Pi.add_apply, diffusionGenerator_apply, hr_eq x hx]; ring)
    hm fun x hx ↦ add_le_add (hr_ge x hx) (hψ'' x hx)

/-- Entrance-scale mean hitting-time upper bound: $\mathbb{E}[\tau] \le \varphi(b) / (1 + m)$. -/
theorem integral_hittingTime_le_of_scale {m : ℝ} (hm : 0 < 1 + m)
    (hφ'' : ∀ x ∈ Icc a b, m ≤ deriv (deriv φ) x) :
    Integrable (fun ω ↦ (τ ω : ℝ)) P ∧ ∫ ω, (τ ω : ℝ) ∂P ≤ φ b / (1 + m) :=
  hX.integral_hittingTime_le_of_upperAvatar hφ hdrift (self_mem_upperAvatarSet hφ)
    continuousOn_const (fun x hx ↦ (hdrift x hx).symm) hm hφ''

/-- Lower avatar mean hitting-time bound: $\psi(b) / (1 + M) \le \mathbb{E}[\tau]$. -/
theorem integral_hittingTime_ge_of_lowerAvatar (hτ_int : Integrable (fun ω ↦ (τ ω : ℝ)) P)
    {ψ r : ℝ → ℝ} (hψ : ψ ∈ lowerAvatarSet a b φ) (hr_cont : ContinuousOn r (Icc a b))
    (hr_eq : ∀ x ∈ Ioo a b, r x = drift x * deriv ψ x)
    {M : ℝ} (hM : 0 < 1 + M) (hψ'' : ∀ x ∈ Icc a b, deriv (deriv ψ) x ≤ M) :
    ψ b / (1 + M) ≤ ∫ ω, (τ ω : ℝ) ∂P := by
  have hr_le := avatar_ratio_le_one hφ hdrift hr_cont hr_eq hψ.2
  simpa [hψ.1.apply_left] using hX.integral_hittingTime_ge hτ_int hψ.1.hasContinuousSecondDerivOn
    (hr_cont.add hψ.1.hasContinuousSecondDerivOn.continuousOn_deriv_deriv)
    (fun x hx ↦ by simp only [Pi.add_apply, diffusionGenerator_apply, hr_eq x hx]; ring)
    hM fun x hx ↦ add_le_add (hr_le x hx) (hψ'' x hx)

/-- Entrance-scale mean hitting-time lower bound: $\varphi(b) / (1 + M) \le \mathbb{E}[\tau]$. -/
theorem integral_hittingTime_ge_of_scale (hτ_int : Integrable (fun ω ↦ (τ ω : ℝ)) P)
    {M : ℝ} (hM : 0 < 1 + M) (hφ'' : ∀ x ∈ Icc a b, deriv (deriv φ) x ≤ M) :
    φ b / (1 + M) ≤ ∫ ω, (τ ω : ℝ) ∂P :=
  hX.integral_hittingTime_ge_of_lowerAvatar hφ hdrift hτ_int (self_mem_lowerAvatarSet hφ)
    continuousOn_const (fun x hx ↦ (hdrift x hx).symm) hM hφ''

/-- Upper avatar Chebyshev upper-tail concentration bound with the sharp factor $2$. -/
theorem probReal_hittingTime_gt_le_of_upperAvatar {ψ r : ℝ → ℝ} (hψ : ψ ∈ upperAvatarSet a b φ)
    (hr_cont : ContinuousOn r (Icc a b)) (hr_eq : ∀ x ∈ Ioo a b, r x = drift x * deriv ψ x)
    {m : ℝ} (hm3 : 0 < 1 + 3 * m) (hψ'' : ∀ x ∈ Icc a b, m ≤ deriv (deriv ψ) x)
    {t : ℝ} (ht : ψ b / (1 + m) < t) :
    P.real {ω | t < (τ ω : ℝ)} ≤
      (2 * ∫ u in a..b, (deriv ψ u) ^ 3) / ((1 + 3 * m) * ((1 + m) * t - ψ b) ^ 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm1 : 0 < 1 + m := by by_cases h : 0 ≤ m <;> linarith
  have hδ : 0 < (1 + m) * t - ψ b := by linarith [(div_lt_iff₀ hm1).mp ht]
  have hr_ge := avatar_ratio_ge (c₀ := 1) hφ hdrift hr_cont hr_eq
    fun x hx ↦ by simpa using hψ.2 x hx
  obtain ⟨hZ_int, hZ_le⟩ := hX.ito_hitting_sq_le_of_avatar hψ.1 hr_cont hr_eq hm3 fun x hx ↦ by
    linarith [hr_ge x hx, hψ'' x hx]
  refine (probReal_le_of_sq_markov (P := P) (E := {ω | t < (τ ω : ℝ)}) hδ hZ_int hZ_le
    ?_).trans_eq (by field_simp [hm3.ne', hδ.ne'])
  filter_upwards [hX.ae_continuous, hX.ae_mem_Icc] with ω hcont hmem hgt
  have hmono := (driftIntegral_bounds
    (hr_cont.add hψ.1.hasContinuousSecondDerivOn.continuousOn_deriv_deriv) hcont hmem).1
    (fun x hx ↦ add_le_add (hr_ge x hx) (hψ'' x hx))
  have hZ_neg : (1 + m) * t - ψ b ≤ -(ψ b - ψ a -
      ∫ s in (0 : ℝ)..(τ ω : ℝ), (r (X s.toNNReal ω) + deriv (deriv ψ) (X s.toNNReal ω))) := by
    rw [hψ.1.apply_left, sub_zero]; simp only [Pi.add_apply] at hmono
    linarith [mul_lt_mul_of_pos_left (show t < (τ ω : ℝ) from hgt) hm1]
  exact (pow_le_pow_left₀ hδ.le hZ_neg 2).trans_eq (neg_sq _)

/-- Multiplicative upper-tail form of `probReal_hittingTime_gt_le_of_upperAvatar` for $r > 0$. -/
theorem probReal_hittingTime_gt_mul_le_of_upperAvatar {ψ ratio : ℝ → ℝ}
    (hψ : ψ ∈ upperAvatarSet a b φ) (hr_cont : ContinuousOn ratio (Icc a b))
    (hr_eq : ∀ x ∈ Ioo a b, ratio x = drift x * deriv ψ x)
    {m : ℝ} (hm3 : 0 < 1 + 3 * m) (hψ'' : ∀ x ∈ Icc a b, m ≤ deriv (deriv ψ) x)
    {r : ℝ} (hr : 0 < r) :
    P.real {ω | ψ b / (1 + m) * (1 + r) < (τ ω : ℝ)} ≤
      (2 * ∫ u in a..b, (deriv ψ u) ^ 3) / (r ^ 2 * (ψ b) ^ 2 * (1 + 3 * m)) := by
  have hm1 : 0 < 1 + m := by by_cases h : 0 ≤ m <;> linarith
  exact (hX.probReal_hittingTime_gt_le_of_upperAvatar hφ hdrift hψ hr_cont hr_eq hm3 hψ''
    (by have := div_pos hψ.1.apply_right_pos hm1; nlinarith)).trans_eq
    (by congr 1; field_simp [hm1.ne']; ring)

/-- Entrance-scale upper-tail concentration bound with the sharp factor $2$. -/
theorem probReal_hittingTime_gt_mul_le_of_scale {m : ℝ} (hm3 : 0 < 1 + 3 * m)
    (hφ'' : ∀ x ∈ Icc a b, m ≤ deriv (deriv φ) x) {r : ℝ} (hr : 0 < r) :
    P.real {ω | φ b / (1 + m) * (1 + r) < (τ ω : ℝ)} ≤
      (2 * ∫ u in a..b, (deriv φ u) ^ 3) / (r ^ 2 * (φ b) ^ 2 * (1 + 3 * m)) :=
  hX.probReal_hittingTime_gt_mul_le_of_upperAvatar hφ hdrift (self_mem_upperAvatarSet hφ)
    continuousOn_const (fun x hx ↦ (hdrift x hx).symm) hm3 hφ'' hr

/-- Lower avatar Chebyshev lower-tail concentration bound with the sharp factor $2$. -/
theorem probReal_hittingTime_lt_le_of_lowerAvatar {ψ r : ℝ → ℝ} (hψ : ψ ∈ lowerAvatarSet a b φ)
    {c₀ : ℝ} (hψ_lb : ∀ x ∈ Icc a b, c₀ * deriv φ x ≤ deriv ψ x)
    (hr_cont : ContinuousOn r (Icc a b)) (hr_eq : ∀ x ∈ Ioo a b, r x = drift x * deriv ψ x)
    {m M : ℝ} (hM : 0 < 1 + M) (hm3 : 0 < c₀ + 3 * m)
    (hψ''_lb : ∀ x ∈ Icc a b, m ≤ deriv (deriv ψ) x)
    (hψ''_ub : ∀ x ∈ Icc a b, deriv (deriv ψ) x ≤ M) {t : ℝ} (ht_lt : t < ψ b / (1 + M)) :
    P.real {ω | (τ ω : ℝ) < t} ≤
      (2 * ∫ u in a..b, (deriv ψ u) ^ 3) / ((c₀ + 3 * m) * (ψ b - (1 + M) * t) ^ 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hδ : 0 < ψ b - (1 + M) * t := by linarith [(lt_div_iff₀ hM).mp ht_lt]
  have hr_le := avatar_ratio_le_one hφ hdrift hr_cont hr_eq hψ.2
  have hr_ge := avatar_ratio_ge hφ hdrift hr_cont hr_eq hψ_lb
  obtain ⟨hZ_int, hZ_le⟩ := hX.ito_hitting_sq_le_of_avatar hψ.1 hr_cont hr_eq hm3 fun x hx ↦ by
    linarith [hr_ge x hx, hψ''_lb x hx]
  refine (probReal_le_of_sq_markov (P := P) (E := {ω | (τ ω : ℝ) < t}) hδ hZ_int hZ_le
    ?_).trans_eq (by field_simp [hm3.ne', hδ.ne'])
  filter_upwards [hX.ae_continuous, hX.ae_mem_Icc] with ω hcont hmem hlt
  have hmono := (driftIntegral_bounds
    (hr_cont.add hψ.1.hasContinuousSecondDerivOn.continuousOn_deriv_deriv) hcont hmem).2
    (fun x hx ↦ add_le_add (hr_le x hx) (hψ''_ub x hx))
  have hZ_pos : ψ b - (1 + M) * t ≤ ψ b - ψ a -
      ∫ s in (0 : ℝ)..(τ ω : ℝ), (r (X s.toNNReal ω) + deriv (deriv ψ) (X s.toNNReal ω)) := by
    rw [hψ.1.apply_left, sub_zero]; simp only [Pi.add_apply] at hmono
    linarith [mul_lt_mul_of_pos_left (show (τ ω : ℝ) < t from hlt) hM]
  exact pow_le_pow_left₀ hδ.le hZ_pos 2

/-- Multiplicative lower-tail form of `probReal_hittingTime_lt_le_of_lowerAvatar` for $r > 0$. -/
theorem probReal_hittingTime_lt_mul_le_of_lowerAvatar {ψ ratio : ℝ → ℝ}
    (hψ : ψ ∈ lowerAvatarSet a b φ) {c₀ : ℝ} (hψ_lb : ∀ x ∈ Icc a b, c₀ * deriv φ x ≤ deriv ψ x)
    (hr_cont : ContinuousOn ratio (Icc a b))
    (hr_eq : ∀ x ∈ Ioo a b, ratio x = drift x * deriv ψ x)
    {m M : ℝ} (hM : 0 < 1 + M) (hm3 : 0 < c₀ + 3 * m)
    (hψ''_lb : ∀ x ∈ Icc a b, m ≤ deriv (deriv ψ) x)
    (hψ''_ub : ∀ x ∈ Icc a b, deriv (deriv ψ) x ≤ M) {r : ℝ} (hr : 0 < r) :
    P.real {ω | (τ ω : ℝ) < ψ b / (1 + M) * (1 - r)} ≤
      (2 * ∫ u in a..b, (deriv ψ u) ^ 3) / (r ^ 2 * (ψ b) ^ 2 * (c₀ + 3 * m)) :=
  (hX.probReal_hittingTime_lt_le_of_lowerAvatar hφ hdrift hψ hψ_lb hr_cont hr_eq hM hm3 hψ''_lb
    hψ''_ub (by have := div_pos hψ.1.apply_right_pos hM; nlinarith)).trans_eq
    (by congr 1; field_simp [hM.ne']; ring)

/-- Entrance-scale lower-tail concentration bound with the sharp factor $2$. -/
theorem probReal_hittingTime_lt_mul_le_of_scale {m M : ℝ} (hM : 0 < 1 + M) (hm3 : 0 < 1 + 3 * m)
    (hφ''_lb : ∀ x ∈ Icc a b, m ≤ deriv (deriv φ) x)
    (hφ''_ub : ∀ x ∈ Icc a b, deriv (deriv φ) x ≤ M) {r : ℝ} (hr : 0 < r) :
    P.real {ω | (τ ω : ℝ) < φ b / (1 + M) * (1 - r)} ≤
      (2 * ∫ u in a..b, (deriv φ u) ^ 3) / (r ^ 2 * (φ b) ^ 2 * (1 + 3 * m)) :=
  hX.probReal_hittingTime_lt_mul_le_of_lowerAvatar hφ hdrift (self_mem_lowerAvatarSet hφ)
    (c₀ := 1) (fun _ _ ↦ by simp) continuousOn_const (fun x hx ↦ (hdrift x hx).symm)
    hM hm3 hφ''_lb hφ''_ub hr

end AvatarBounds

section FellerPotentials
variable {u : ℝ → ℝ} (hu : HasContinuousSecondDerivOn (Icc a b) u) (hub : u b = 0)
  (hgen_u : ∀ x ∈ Ioo a b, diffusionGenerator drift (fun _ ↦ 2) u x = -1)
include hu hub hgen_u

/-- Exact Feller mean hitting-time potential identity: $\mathbb{E}[\tau] = u(a)$. -/
theorem integral_hittingTime_eq_of_potential :
    Integrable (fun ω ↦ (τ ω : ℝ)) P ∧ ∫ ω, (τ ω : ℝ) ∂P = u a := by
  obtain ⟨hint, heq⟩ := hX.dynkin_hitting_integral_eq_of_nonneg hu.neg continuousOn_const
    (fun x hx ↦ by rw [diffusionGenerator_neg, hgen_u x hx]; ring) fun _ _ ↦ zero_le_one
  have hsimp : (fun ω ↦ ∫ s in (0 : ℝ)..(τ ω : ℝ), (1 : ℝ)) = fun ω ↦ (τ ω : ℝ) := by ext ω; simp
  rw [hsimp] at hint heq; exact ⟨hint, by simpa [hub] using heq.symm⟩

section VariancePotential
variable {w : ℝ → ℝ} (hw : HasContinuousSecondDerivOn (Icc a b) w) (hwb : w b = 0)
  (hgen_w : ∀ x ∈ Ioo a b, diffusionGenerator drift (fun _ ↦ 2) w x = -(deriv u x) ^ 2)
include hw hwb hgen_w

/-- Exact Feller variance potential bound: $\mathbb{E}[(\tau - u(a))^2] \le 2 w(a)$. -/
theorem integral_sq_hittingTime_sub_le_of_potential :
    Integrable (fun ω ↦ ((τ ω : ℝ) - u a) ^ 2) P ∧
      ∫ ω, ((τ ω : ℝ) - u a) ^ 2 ∂P ≤ 2 * w a := by
  have hdu2 : ContinuousOn (fun x ↦ (deriv u x) ^ 2) (Icc a b) := hu.continuousOn_deriv.pow 2
  obtain ⟨hG_int, hG_eq⟩ := hX.dynkin_hitting_integral_eq_of_nonneg hw.neg hdu2
    (fun x hx ↦ by rw [diffusionGenerator_neg, hgen_w x hx]; ring) fun _ _ ↦ sq_nonneg _
  have hwa : w a = ∫ ω, (∫ s in (0 : ℝ)..(τ ω : ℝ), (deriv u (X s.toNNReal ω)) ^ 2) ∂P := by
    simpa [hwb] using hG_eq
  have hres := hX.ito_hitting_sq_integral_le hu continuousOn_const (fun x hx ↦ (hgen_u x hx).symm)
    (hwa ▸ integral_nonneg fun ω ↦
      intervalIntegral.integral_nonneg (τ ω).coe_nonneg fun _ _ ↦ sq_nonneg _)
    fun T ↦ hwa.symm ▸ integral_mono_ae
      (hX.integrable_stopped_deriv_sq hu continuousOn_const (fun x hx ↦ (hgen_u x hx).symm) T)
      hG_int ((hX.ae_continuous.and hX.ae_mem_Icc).mono fun _ h ↦
        intervalIntegral_mono_stopping hdu2 (fun _ _ ↦ sq_nonneg _) h.1 h.2
          (min_le_right _ _) le_rfl)
  rwa [show (fun ω ↦ (u b - u a - ∫ s in (0 : ℝ)..(τ ω : ℝ), (-1 : ℝ)) ^ 2) =
      fun ω ↦ ((τ ω : ℝ) - u a) ^ 2 by ext ω; rw [hub]; simp; ring] at hres

/-- Two-sided Chebyshev deviation bound from Feller mean and variance potentials. -/
theorem probReal_hittingTime_sub_ge_le_of_potential {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |(τ ω : ℝ) - u a|} ≤ 2 * w a / ε ^ 2 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨hint, hle⟩ :=
    hX.integral_sq_hittingTime_sub_le_of_potential hu hub hgen_u hw hwb hgen_w
  exact probReal_le_of_sq_markov (P := P) (E := {ω | ε ≤ |(τ ω : ℝ) - u a|}) hε hint hle
    (Eventually.of_forall fun _ hω ↦ by simpa [sq_abs] using pow_le_pow_left₀ hε.le hω 2)

/-- One-sided upper-tail Chebyshev bound from Feller mean and variance potentials. -/
theorem probReal_hittingTime_gt_add_le_of_potential {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | u a + ε < (τ ω : ℝ)} ≤ 2 * w a / ε ^ 2 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsub : {ω | u a + ε < (τ ω : ℝ)} ⊆ {ω | ε ≤ |(τ ω : ℝ) - u a|} := fun ω hω ↦
    (by linarith [show u a + ε < (τ ω : ℝ) from hω] : ε ≤ (τ ω : ℝ) - u a).trans (le_abs_self _)
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans
    (hX.probReal_hittingTime_sub_ge_le_of_potential hu hub hgen_u hw hwb hgen_w hε)

end VariancePotential
end FellerPotentials
end IsEntranceAbsorptionDiffusion
end EntranceAbsorptionDiffusion

section PathwiseComparison

private lemma le_of_solvesPathwiseAdditiveSDE_aux {b₁ b₂ : ℝ → ℝ} {K : ℝ}
    (hb₁_cont : Continuous b₁) (hb₂_cont : Continuous b₂)
    (hbound : ∀ x y, y < x → b₁ x - b₂ y ≤ K * (x - y))
    {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) {w Y₁ Y₂ : ℝ≥0 → ℝ}
    (hY₁ : SolvesPathwiseAdditiveSDE b₁ y₁ w Y₁)
    (hY₂ : SolvesPathwiseAdditiveSDE b₂ y₂ w Y₂) (t : ℝ≥0) : Y₁ t ≤ Y₂ t := by
  let g : ℝ → ℝ := fun s ↦ b₁ (Y₁ s.toNNReal) - b₂ (Y₂ s.toNNReal)
  have hg_cont : Continuous g := (hb₁_cont.comp (hY₁.continuous.comp continuous_real_toNNReal)).sub
    (hb₂_cont.comp (hY₂.continuous.comp continuous_real_toNNReal))
  let D : ℝ → ℝ := fun r ↦ (y₁ - y₂) + ∫ s in (0 : ℝ)..r, g s
  have hD_eq : ∀ r : ℝ, 0 ≤ r → D r = Y₁ r.toNNReal - Y₂ r.toNNReal := fun r hr ↦ by
    have h1 := hY₁.eq_at r.toNNReal; have h2 := hY₂.eq_at r.toNNReal
    rw [Real.coe_toNNReal r hr] at h1 h2
    have hsub := intervalIntegral.integral_sub
      ((hb₁_cont.comp (hY₁.continuous.comp continuous_real_toNNReal)).intervalIntegrable
        (μ := volume) 0 r)
      ((hb₂_cont.comp (hY₂.continuous.comp continuous_real_toNNReal)).intervalIntegrable
        (μ := volume) 0 r)
    simp only [Function.comp_apply] at hsub; dsimp only [D, g]; linarith
  by_contra! hgt
  let v : ℝ → ℝ := fun r ↦ Real.exp (-(K + 1) * r) * D r
  have hv_deriv : ∀ r, HasDerivAt v (Real.exp (-(K + 1) * r) * (g r - (K + 1) * D r)) r := fun r ↦
    ((((hasDerivAt_id r).const_mul (-(K + 1))).exp).mul
      ((hg_cont.integral_hasStrictDerivAt 0 r).hasDerivAt.const_add (y₁ - y₂))).congr_deriv
      (by simp; ring)
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr t.coe_nonneg)
    (continuous_iff_continuousAt.mpr fun r ↦ (hv_deriv r).continuousAt).continuousOn
  have hv_t₀ : 0 < v t₀ := (mul_pos (Real.exp_pos _) (by
    have := hD_eq (t : ℝ) t.coe_nonneg; simp only [Real.toNNReal_coe] at this; linarith)).trans_le
      (hmax ⟨t.coe_nonneg, le_rfl⟩)
  have hDt₀ : 0 < D t₀ := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hv_t₀
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by
    have hv0 : v 0 ≤ 0 := by simp [v, D]; linarith
    linarith [h0.symm ▸ hv_t₀]
  have hv'_nn : 0 ≤ Real.exp (-(K + 1) * t₀) * (g t₀ - (K + 1) * D t₀) := by
    refine ge_of_tendsto (hv_deriv t₀).tendsto_slope_zero_left ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr ht₀_pos))] with s hs0 hst
    simp only [smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.mpr (mem_Iio.mp hs0)).le
      (sub_nonpos.mpr (hmax ⟨by linarith [mem_Ioi.mp hst], by linarith [mem_Iio.mp hs0, ht₀.2]⟩))
  have hg_le : g t₀ ≤ K * D t₀ := by
    rw [hD_eq t₀ ht₀.1]; exact hbound _ _ (by linarith [hD_eq t₀ ht₀.1])
  linarith [mul_neg_of_pos_of_neg (Real.exp_pos (-(K + 1) * t₀)) (show g t₀ - (K + 1) * D t₀ < 0 by
    linarith)]

private lemma continuous_of_lipschitz_bound {b : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ K * |y₁ - y₂|) : Continuous b :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun z₁ z₂ ↦ by
    rw [Real.coe_toNNReal K hK, Real.dist_eq, Real.dist_eq]; exact hb z₁ z₂).continuous

/-- Pathwise additive-noise drift comparison (left Lipschitz drift): $b_1 \le b_2$ with $b_1$
$K$-Lipschitz ($K \ge 0$), $b_2$ continuous, and $y_1 \le y_2$ implies $Y_1(t) \le Y_2(t)$. -/
theorem le_of_solvesPathwiseAdditiveSDE_left {b₁ b₂ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb₁ : ∀ y₁ y₂, |b₁ y₁ - b₁ y₂| ≤ K * |y₁ - y₂|) (hb₂_cont : Continuous b₂)
    (hb_le : ∀ x, b₁ x ≤ b₂ x) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) {w Y₁ Y₂ : ℝ≥0 → ℝ}
    (hY₁ : SolvesPathwiseAdditiveSDE b₁ y₁ w Y₁) (hY₂ : SolvesPathwiseAdditiveSDE b₂ y₂ w Y₂)
    (t : ℝ≥0) : Y₁ t ≤ Y₂ t :=
  le_of_solvesPathwiseAdditiveSDE_aux (continuous_of_lipschitz_bound hK hb₁) hb₂_cont
    (fun x y hxy ↦ (sub_le_sub_left (hb_le y) _).trans
      ((le_abs_self _).trans ((hb₁ x y).trans_eq (by rw [abs_of_pos (sub_pos.mpr hxy)]))))
    hy hY₁ hY₂ t

/-- Pathwise additive-noise drift comparison (right Lipschitz drift): $b_1 \le b_2$ with $b_1$
continuous, $b_2$ $K$-Lipschitz ($K \ge 0$), and $y_1 \le y_2$ implies $Y_1(t) \le Y_2(t)$. -/
theorem le_of_solvesPathwiseAdditiveSDE_right {b₁ b₂ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb₁_cont : Continuous b₁) (hb₂ : ∀ y₁ y₂, |b₂ y₁ - b₂ y₂| ≤ K * |y₁ - y₂|)
    (hb_le : ∀ x, b₁ x ≤ b₂ x) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) {w Y₁ Y₂ : ℝ≥0 → ℝ}
    (hY₁ : SolvesPathwiseAdditiveSDE b₁ y₁ w Y₁) (hY₂ : SolvesPathwiseAdditiveSDE b₂ y₂ w Y₂)
    (t : ℝ≥0) : Y₁ t ≤ Y₂ t :=
  le_of_solvesPathwiseAdditiveSDE_aux hb₁_cont (continuous_of_lipschitz_bound hK hb₂)
    (fun x y hxy ↦ (sub_le_sub_right (hb_le x) _).trans
      ((le_abs_self _).trans ((hb₂ x y).trans_eq (by rw [abs_of_pos (sub_pos.mpr hxy)]))))
    hy hY₁ hY₂ t

/-- Pathwise hitting-time monotonicity from pathwise ordering $Y_1 \le Y_2$. -/
theorem hittingTime_le_of_le_path {Y₁ Y₂ : ℝ≥0 → ℝ} {b : ℝ} {τ₁ τ₂ : ℝ≥0}
    (hle : ∀ t : ℝ≥0, Y₁ t ≤ Y₂ t) (hreach : b ≤ Y₁ τ₁)
    (hbefore : ∀ s : ℝ≥0, s < τ₂ → Y₂ s < b) : τ₂ ≤ τ₁ := by
  by_contra! hlt; linarith [hbefore τ₁ hlt, hle τ₁]

/-- Upper-tail probability monotonicity under almost-sure ordering $\tau_1 \le \tau_2$. -/
theorem probReal_gt_mono_of_ae_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {τ₁ τ₂ : Ω → ℝ≥0} (hle : τ₁ ≤ᵐ[P] τ₂) (t : ℝ) :
    P.real {ω | t < (τ₁ ω : ℝ)} ≤ P.real {ω | t < (τ₂ ω : ℝ)} :=
  ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono_ae (hle.mono fun _ hω hlt ↦ hlt.trans_le (NNReal.coe_le_coe.mpr hω)))

/-- Lower-tail probability antitonicity under almost-sure ordering $\tau_1 \le \tau_2$. -/
theorem probReal_lt_mono_of_ae_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {τ₁ τ₂ : Ω → ℝ≥0} (hle : τ₁ ≤ᵐ[P] τ₂) (t : ℝ) :
    P.real {ω | (τ₂ ω : ℝ) < t} ≤ P.real {ω | (τ₁ ω : ℝ) < t} :=
  ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono_ae (hle.mono fun _ hω hlt ↦ (NNReal.coe_le_coe.mpr hω).trans_lt hlt))

end PathwiseComparison

section Witnesses

/-- Positive witness for `IsEntranceScaleOn`: $\varphi(x) = 3 x^2 - 2 x^3$ on $[0, 1]$. -/
theorem isEntranceScaleOn_cubic :
    IsEntranceScaleOn 0 1 (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 - 2 * y ^ 3) (6 * x * (1 - x)) x := fun x ↦
    (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv
      (by ring)
  refine IsEntranceScaleOn.of_contDiff zero_lt_one (by fun_prop) (by norm_num) (fun x hx ↦ ?_)
    (by rw [(hd 0).deriv]; norm_num)
  rw [(hd x).deriv]; exact mul_pos (mul_pos (by norm_num) hx.1) (sub_pos.mpr hx.2)

/-- Positive witness for `IsEntranceScaleOn` with regular absorbing right endpoint
($\varphi'(b) \ne 0$): the 3D Bessel scale $\varphi(x) = x^2 / 4$ on $[0, \pi]$. -/
theorem isEntranceScaleOn_bessel3 :
    IsEntranceScaleOn 0 Real.pi (fun x : ℝ ↦ x ^ 2 / 4) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 4) (x / 2) x := fun x ↦
    ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring)
  refine IsEntranceScaleOn.of_contDiff Real.pi_pos (by fun_prop) (by norm_num) (fun x hx ↦ ?_)
    (by rw [(hd 0).deriv]; norm_num)
  rw [(hd x).deriv]; exact half_pos hx.1

/-- Separating negative witness for `HasContinuousSecondDerivOn`: `abs` is not differentiable at
$0 \in [-1, 1]$. -/
theorem not_hasContinuousSecondDerivOn_abs :
    ¬ HasContinuousSecondDerivOn (Icc (-1 : ℝ) 1) abs := by
  intro h
  have hd := h.hasDerivAt (x := (0 : ℝ)) ⟨by norm_num, by norm_num⟩
  have h1 : deriv (abs : ℝ → ℝ) 0 = (1 : ℝ) := by
    rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))]
    exact ((hasDerivWithinAt_id (0 : ℝ) (Ici (0 : ℝ))).congr
      (fun _ hx ↦ abs_of_nonneg hx) abs_zero).derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
  have h2 : deriv (abs : ℝ → ℝ) 0 = (-1 : ℝ) := by
    rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))]
    exact (((hasDerivWithinAt_id (0 : ℝ) (Iic (0 : ℝ))).neg).congr
      (fun _ hx ↦ abs_of_nonpos hx) (by simp)).derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))
  linarith

/-- Separating negative witness for `IsEntranceScaleOn`: $\mathrm{id}'(0) = 1 \ne 0$. -/
theorem not_isEntranceScaleOn_id : ¬ IsEntranceScaleOn 0 1 id := fun h ↦ by
  have := h.deriv_left; simp at this

private lemma isEntranceScaleOn_const_mul {a b c : ℝ} {φ : ℝ → ℝ} (hφ : IsEntranceScaleOn a b φ)
    (hc : 0 < c) : IsEntranceScaleOn a b (fun x ↦ c * φ x) :=
  ⟨hφ.lt, hφ.hasContinuousSecondDerivOn.const_mul c, by dsimp only; rw [hφ.apply_left, mul_zero],
    fun _ hx ↦ by rw [deriv_const_mul_field]; exact mul_pos hc (hφ.deriv_pos_of_mem_Ioo hx),
    by rw [deriv_const_mul_field, hφ.deriv_left, mul_zero]⟩

/-- Positive witness for `upperAvatarSet`: scaling the cubic scale by $2$. -/
theorem mem_upperAvatarSet_two_mul_cubic :
    (fun x : ℝ ↦ 2 * (3 * x ^ 2 - 2 * x ^ 3)) ∈
      upperAvatarSet 0 1 (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) :=
  ⟨isEntranceScaleOn_const_mul isEntranceScaleOn_cubic zero_lt_two,
    fun _ hx ↦ by rw [deriv_const_mul_field]; linarith [isEntranceScaleOn_cubic.deriv_nonneg hx]⟩

/-- Separating negative witness for `upperAvatarSet`: scaling the cubic scale by $1/2$ fails
$\varphi'(1/2) \le \psi'(1/2)$. -/
theorem not_mem_upperAvatarSet_half_mul_cubic :
    (fun x : ℝ ↦ (1 / 2 : ℝ) * (3 * x ^ 2 - 2 * x ^ 3)) ∉
      upperAvatarSet 0 1 (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) := by
  intro h
  have hle := h.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [deriv_const_mul_field] at hle
  have hpos := isEntranceScaleOn_cubic.deriv_pos_of_mem_Ioo (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  linarith

/-- Positive witness for `lowerAvatarSet`: scaling the cubic scale by $1/2$. -/
theorem mem_lowerAvatarSet_half_mul_cubic :
    (fun x : ℝ ↦ (1 / 2 : ℝ) * (3 * x ^ 2 - 2 * x ^ 3)) ∈
      lowerAvatarSet 0 1 (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) :=
  ⟨isEntranceScaleOn_const_mul isEntranceScaleOn_cubic (by norm_num),
    fun _ hx ↦ by rw [deriv_const_mul_field]; linarith [isEntranceScaleOn_cubic.deriv_nonneg hx]⟩

/-- Separating negative witness for `lowerAvatarSet`: scaling the cubic scale by $2$ fails
$\psi'(1/2) \le \varphi'(1/2)$. -/
theorem not_mem_lowerAvatarSet_two_mul_cubic :
    (fun x : ℝ ↦ 2 * (3 * x ^ 2 - 2 * x ^ 3)) ∉
      lowerAvatarSet 0 1 (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) := by
  intro h
  have hle := h.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [deriv_const_mul_field] at hle
  have hpos := isEntranceScaleOn_cubic.deriv_pos_of_mem_Ioo (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  linarith

/-- Separating negative witness for `IsEntranceAbsorptionDiffusion`: constant process at $1$. -/
theorem not_isEntranceAbsorptionDiffusion_const_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (drift : ℝ → ℝ) (τ : Ω → ℝ≥0) :
    ¬ IsEntranceAbsorptionDiffusion P ℱ B 0 1 drift (fun _ _ ↦ 1) τ := by
  intro hX; obtain ⟨_, h0⟩ := hX.ae_apply_zero.exists; norm_num at h0

end Witnesses

end ProbabilityTheory
