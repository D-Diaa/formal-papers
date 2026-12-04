module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.Defs
public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Fréchet Schwartz Spaces on Elementary Abelian Lie Groups and Continuity of Translation

This module establishes translation continuity on Euclidean Schwartz spaces `𝓢(E, F)` and constructs
the Fréchet Schwartz space `SchwartzBruhat.ElementarySchwartzMap sig` on every canonical model
elementary abelian Lie group `SchwartzBruhat.ElementaryAbelianGroup sig`
$$\mathbb{R}^m \times (\mathbb{R}/\mathbb{Z})^n \times \mathbb{Z}^r \times
  \prod_{i < \ell} (\mathbb{Z}/(d_i + 2)\mathbb{Z}),$$
together with its locally convex Fréchet, Baire, and barrelled topology, canonical bridges to
`𝓢(EuclideanSpace ℝ (Fin m), ℂ)` and `TauCeti.UnitAddTorus.smoothFunctions (Fin n)`, and joint
continuity of group translation.

## Main declarations

- `SchwartzBruhat.seminorm_compSubConstCLM_le`, `SchwartzBruhat.tendsto_compSubConstCLM_nhds_zero`,
  `SchwartzBruhat.continuous_compSubConstCLM`: quantitative binomial shift bound, orbit continuity
  at `0`, and joint continuity of translation on `𝓢(E, F)`.
- `SchwartzBruhat.ElementarySchwartzMap`: Schwartz space on `ElementaryAbelianGroup sig`, with
  `FunLike`, `ContinuousMapClass`, `AddCommGroup`, `Module ℂ`, `Module ℝ`, `IsScalarTower ℝ ℂ`.
- `SchwartzBruhat.ElementarySchwartzMap.seminorm`,
  `SchwartzBruhat.ElementarySchwartzMap.seminormFamily`,
  `SchwartzBruhat.ElementarySchwartzMap.withSeminorms`,
  `SchwartzBruhat.ElementarySchwartzMap.evalCLM`: countable defining seminorm family and Fréchet,
  complete, Hausdorff, Baire, and barrelled instances.
- `SchwartzBruhat.ElementarySchwartzMap.euclideanCLE`,
  `SchwartzBruhat.ElementarySchwartzMap.torusLinearEquiv`,
  `SchwartzBruhat.ElementarySchwartzMap.baseElem`: canonical identifications for pure Euclidean and
  torus signatures and a nontrivial Gaussian witness for every signature.
- `SchwartzBruhat.ElementarySchwartzMap.translateCLM`,
  `SchwartzBruhat.ElementarySchwartzMap.seminorm_translateCLM_le`,
  `SchwartzBruhat.ElementarySchwartzMap.tendsto_translateCLM_nhds_zero`,
  `SchwartzBruhat.ElementarySchwartzMap.continuous_translate`: translation operators, quantitative
  polynomial-scale seminorm bound, orbit continuity at `0`, and joint continuity of translation.
-/

noncomputable section

open Filter Set Topology
open scoped BoundedContinuousFunction ContDiff SchwartzMap Uniformity

/-! ### Shared MVT + tail bound for orbit continuity -/

private lemma tail_div_le_half {C₁ ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    let R := max 2 (2 * ((2 ^ (k + 1) + 1) * C₁ + 1) / ε)
    0 < R ∧ (2 ^ (k + 1) + 1) * C₁ / R ≤ ε / 2 := by
  intro R
  have hR_pos : 0 < R := lt_of_lt_of_le two_pos (le_max_left _ _)
  refine ⟨hR_pos, ?_⟩
  rw [div_le_iff₀ hR_pos]
  have hR_ge : 2 * ((2 ^ (k + 1) + 1) * C₁ + 1) / ε ≤ R := le_max_right _ _
  have := (div_le_iff₀ hε).mp hR_ge
  linarith

private lemma mvt_iteratedFDeriv_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) {D : ℝ} (n : ℕ)
    (hD : ∀ z, ‖iteratedFDeriv ℝ (n + 1) g z‖ ≤ D) (x a : E) :
    ‖iteratedFDeriv ℝ n g (x - a) - iteratedFDeriv ℝ n g x‖ ≤ D * ‖a‖ := by
  have hdiff : ∀ z ∈ (Set.univ : Set E), DifferentiableAt ℝ (iteratedFDeriv ℝ n g) z := fun z _ ↦
    ((hg.iteratedFDeriv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt
  have hfderiv : ∀ z ∈ (Set.univ : Set E), ‖fderiv ℝ (iteratedFDeriv ℝ n g) z‖ ≤ D := fun z _ ↦ by
    rw [norm_fderiv_iteratedFDeriv]; exact hD z
  simpa [sub_sub_cancel_left, norm_neg] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv
      (Set.mem_univ x) (Set.mem_univ (x - a))

private lemma weighted_sub_le_half_eps {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g)
    {k n : ℕ} {C₁ D ε W W' : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hW0 : 0 ≤ W) {x a : E}
    (ha_le : ‖a‖ < min 1 ((ε / 2) / ((max 2 (2 * ((2 ^ (k + 1) + 1) * C₁ + 1) / ε)) ^ k * D + 1)))
    (hW_doub : max 2 (2 * ((2 ^ (k + 1) + 1) * C₁ + 1) / ε) < W → W ≤ 2 * W')
    (hC_shift : W' ^ (k + 1) * ‖iteratedFDeriv ℝ n g (x - a)‖ ≤ C₁)
    (hC_here : W ^ (k + 1) * ‖iteratedFDeriv ℝ n g x‖ ≤ C₁)
    (hD_bound : ∀ z, ‖iteratedFDeriv ℝ (n + 1) g z‖ ≤ D) :
    W ^ k * ‖iteratedFDeriv ℝ n g (x - a) - iteratedFDeriv ℝ n g x‖ ≤ ε / 2 := by
  set R : ℝ := max 2 (2 * ((2 ^ (k + 1) + 1) * C₁ + 1) / ε)
  obtain ⟨hR_pos, htail⟩ := tail_div_le_half (C₁ := C₁) hε k
  by_cases hW : W ≤ R
  · have hmvt := mvt_iteratedFDeriv_sub_le hg n hD_bound x a
    calc W ^ k * ‖iteratedFDeriv ℝ n g (x - a) - iteratedFDeriv ℝ n g x‖
        ≤ R ^ k * (D * ‖a‖) := by gcongr
      _ = (R ^ k * D) * ‖a‖ := by ring
      _ ≤ (R ^ k * D + 1) * min 1 ((ε / 2) / (R ^ k * D + 1)) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) ha_le.le (norm_nonneg a) (by positivity)
      _ ≤ (R ^ k * D + 1) * ((ε / 2) / (R ^ k * D + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  · push Not at hW
    have hW_le : W ≤ 2 * W' := hW_doub hW
    have h1 : W ^ k * ‖iteratedFDeriv ℝ n g (x - a)‖ ≤ 2 ^ (k + 1) * C₁ / R := by
      rw [le_div_iff₀ hR_pos]
      calc W ^ k * ‖iteratedFDeriv ℝ n g (x - a)‖ * R
          ≤ W ^ k * ‖iteratedFDeriv ℝ n g (x - a)‖ * W := by gcongr
        _ = W ^ (k + 1) * ‖iteratedFDeriv ℝ n g (x - a)‖ := by rw [pow_succ]; ring
        _ ≤ (2 * W') ^ (k + 1) * ‖iteratedFDeriv ℝ n g (x - a)‖ := by gcongr
        _ = 2 ^ (k + 1) * (W' ^ (k + 1) * ‖iteratedFDeriv ℝ n g (x - a)‖) := by rw [mul_pow]; ring
        _ ≤ 2 ^ (k + 1) * C₁ := by gcongr
    have h2 : W ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C₁ / R := by
      rw [le_div_iff₀ hR_pos]
      calc W ^ k * ‖iteratedFDeriv ℝ n g x‖ * R
          ≤ W ^ k * ‖iteratedFDeriv ℝ n g x‖ * W := by gcongr
        _ = W ^ (k + 1) * ‖iteratedFDeriv ℝ n g x‖ := by rw [pow_succ]; ring
        _ ≤ C₁ := hC_here
    calc W ^ k * ‖iteratedFDeriv ℝ n g (x - a) - iteratedFDeriv ℝ n g x‖
        ≤ W ^ k * (‖iteratedFDeriv ℝ n g (x - a)‖ + ‖iteratedFDeriv ℝ n g x‖) := by
          gcongr; exact norm_sub_le _ _
      _ = W ^ k * ‖iteratedFDeriv ℝ n g (x - a)‖ + W ^ k * ‖iteratedFDeriv ℝ n g x‖ := by ring
      _ ≤ 2 ^ (k + 1) * C₁ / R + C₁ / R := add_le_add h1 h2
      _ = (2 ^ (k + 1) + 1) * C₁ / R := by ring
      _ ≤ ε / 2 := htail

@[expose] public section

/-! ### Standalone Euclidean Schwartz translation continuity -/

namespace SchwartzBruhat

section TranslationContinuity

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- Quantitative binomial seminorm bound for translation on Euclidean Schwartz space `𝓢(E, F)`:
translating by `a` controls the `(k, n)` seminorm in terms of `‖a‖ ^ (k - i)` and the `(i, n)`
seminorms for `0 ≤ i ≤ k`. -/
theorem seminorm_compSubConstCLM_le (f : 𝓢(E, F)) (a : E) (k n : ℕ) :
    SchwartzMap.seminorm 𝕜 k n (f.compSubConstCLM 𝕜 a) ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖a‖ ^ (k - i) * SchwartzMap.seminorm 𝕜 i n f := by
  refine SchwartzMap.seminorm_le_bound 𝕜 k n _
    (Finset.sum_nonneg fun i _ ↦ by positivity) fun x ↦ ?_
  have hderiv :
      iteratedFDeriv ℝ n (⇑(f.compSubConstCLM 𝕜 a)) x = iteratedFDeriv ℝ n f (x - a) :=
    iteratedFDeriv_comp_sub n a x
  rw [hderiv]
  have hnorm : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
    simpa [sub_add_cancel] using norm_add_le (x - a) a
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a)‖
      ≤ (‖x - a‖ + ‖a‖) ^ k * ‖iteratedFDeriv ℝ n f (x - a)‖ := by gcongr
    _ = (∑ i ∈ Finset.range (k + 1), ‖x - a‖ ^ i * ‖a‖ ^ (k - i) * (k.choose i : ℝ)) *
          ‖iteratedFDeriv ℝ n f (x - a)‖ := by rw [add_pow]
    _ = ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖a‖ ^ (k - i) *
            (‖x - a‖ ^ i * ‖iteratedFDeriv ℝ n f (x - a)‖) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖a‖ ^ (k - i) * SchwartzMap.seminorm 𝕜 i n f :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm 𝕜 i n f (x - a)) (by positivity)

/-- Orbit continuity at `0` for translation on `𝓢(E, F)`: `a ↦ f.compSubConstCLM 𝕜 a` tends to `f`
as `a → 0`, without finite-dimensionality assumptions on `E`. -/
theorem tendsto_compSubConstCLM_nhds_zero (f : 𝓢(E, F)) :
    Tendsto (fun a : E ↦ f.compSubConstCLM 𝕜 a) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms 𝕜 E F).tendsto_nhds]
  intro ⟨k, n⟩ ε hε
  let C₁ : ℝ := SchwartzMap.seminorm 𝕜 (k + 1) n f
  let D : ℝ := SchwartzMap.seminorm 𝕜 0 (n + 1) f
  let R : ℝ := max 2 (2 * ((2 ^ (k + 1) + 1) * C₁ + 1) / ε)
  have hD : 0 ≤ D := apply_nonneg _ _
  have hR_pos : 0 < R := lt_of_lt_of_le two_pos (le_max_left _ _)
  let δ : ℝ := min 1 ((ε / 2) / (R ^ k * D + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun a ha ↦ ?_⟩
  rw [dist_zero_right] at ha
  have ha1 : ‖a‖ ≤ 1 := ha.le.trans (min_le_left _ _)
  have hbound : SchwartzMap.seminorm 𝕜 k n (f.compSubConstCLM 𝕜 a - f) ≤ ε / 2 := by
    refine SchwartzMap.seminorm_le_bound 𝕜 k n _ (by linarith) fun x ↦ ?_
    have h1 : ContDiffAt ℝ n (⇑(f.compSubConstCLM 𝕜 a)) x :=
      ((f.compSubConstCLM 𝕜 a).smooth ⊤).contDiffAt.of_le (mod_cast le_top)
    have h2 : ContDiffAt ℝ n (⇑f) x := (f.smooth ⊤).contDiffAt.of_le (mod_cast le_top)
    have hsub :
        iteratedFDeriv ℝ n (⇑(f.compSubConstCLM 𝕜 a - f)) x =
          iteratedFDeriv ℝ n f (x - a) - iteratedFDeriv ℝ n f x := by
      change iteratedFDeriv ℝ n (⇑(f.compSubConstCLM 𝕜 a) - ⇑f) x = _
      rw [iteratedFDeriv_sub_apply h1 h2]
      change iteratedFDeriv ℝ n (fun z ↦ f (z - a)) x - _ = _
      rw [iteratedFDeriv_comp_sub]
    rw [hsub]
    refine weighted_sub_le_half_eps (f.smooth ⊤) hD hε (norm_nonneg x)
      ha (fun hx ↦ ?_) (SchwartzMap.le_seminorm 𝕜 (k + 1) n f (x - a))
      (SchwartzMap.le_seminorm 𝕜 (k + 1) n f x)
      (SchwartzMap.norm_iteratedFDeriv_le_seminorm 𝕜 f (n + 1))
    have htri : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - a) a
    have h2R : (2 : ℝ) ≤ R := le_max_left _ _
    linarith
  exact hbound.trans_lt (half_lt_self hε)

/-- Joint continuity of translation `(a, f) ↦ f.compSubConstCLM 𝕜 a` on `E × 𝓢(E, F)`. -/
theorem continuous_compSubConstCLM :
    Continuous (fun p : E × 𝓢(E, F) ↦ p.2.compSubConstCLM 𝕜 p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, f₀⟩
  rw [ContinuousAt, (schwartz_withSeminorms 𝕜 E F).tendsto_nhds]
  intro ⟨k, n⟩ ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let f₁ : 𝓢(E, F) := f₀.compSubConstCLM 𝕜 a₀
  have hsub_tendsto : Tendsto (fun p : E × 𝓢(E, F) ↦ p.1 - a₀) (𝓝 (a₀, f₀)) (𝓝 0) := by
    have h : Continuous (fun p : E × 𝓢(E, F) ↦ p.1 - a₀) := continuous_fst.sub continuous_const
    simpa [sub_self] using h.tendsto (a₀, f₀)
  have horb : ∀ᶠ p : E × 𝓢(E, F) in 𝓝 (a₀, f₀),
      SchwartzMap.seminorm 𝕜 k n (f₁.compSubConstCLM 𝕜 (p.1 - a₀) - f₁) < ε / 2 :=
    ((schwartz_withSeminorms 𝕜 E F).tendsto_nhds _ _).mp
      ((tendsto_compSubConstCLM_nhds_zero (𝕜 := 𝕜) f₁).comp hsub_tendsto) (k, n) (ε / 2) hε2
  have hball : ∀ᶠ p : E × 𝓢(E, F) in 𝓝 (a₀, f₀), ‖p.1‖ ≤ ‖a₀‖ + 1 :=
    ((continuous_norm.comp continuous_fst).tendsto (a₀, f₀)).eventually
      (Iic_mem_nhds (lt_add_one ‖a₀‖))
  have hsum_cont :
      Continuous (fun p : E × 𝓢(E, F) ↦
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (‖a₀‖ + 1) ^ (k - i) * SchwartzMap.seminorm 𝕜 i n (p.2 - f₀)) := by
    refine Finset.induction_on (Finset.range (k + 1)) (by simp [continuous_const])
      fun i s hi hs ↦ ?_
    have hterm : Continuous (fun p : E × 𝓢(E, F) ↦
        (k.choose i : ℝ) * (‖a₀‖ + 1) ^ (k - i) * SchwartzMap.seminorm 𝕜 i n (p.2 - f₀)) :=
      continuous_const.mul
        (((schwartz_withSeminorms 𝕜 E F).continuous_seminorm (i, n)).comp
          (continuous_snd.sub continuous_const))
    exact (hterm.add hs).congr fun p ↦ by rw [Pi.add_apply, Finset.sum_insert hi]
  have hsum_lim :
      Tendsto (fun p : E × 𝓢(E, F) ↦
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (‖a₀‖ + 1) ^ (k - i) * SchwartzMap.seminorm 𝕜 i n (p.2 - f₀))
        (𝓝 (a₀, f₀)) (𝓝 0) := by
    simpa [sub_self, map_zero] using hsum_cont.tendsto (a₀, f₀)
  have hsmall : ∀ᶠ p : E × 𝓢(E, F) in 𝓝 (a₀, f₀),
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (‖a₀‖ + 1) ^ (k - i) * SchwartzMap.seminorm 𝕜 i n (p.2 - f₀) < ε / 2 :=
    hsum_lim.eventually (Iio_mem_nhds hε2)
  filter_upwards [horb, hball, hsmall] with p hp_orb hp_ball hp_small
  have hdecomp :
      p.2.compSubConstCLM 𝕜 p.1 - f₀.compSubConstCLM 𝕜 a₀ =
        (p.2 - f₀).compSubConstCLM 𝕜 p.1 + (f₁.compSubConstCLM 𝕜 (p.1 - a₀) - f₁) := by
    have hcomp : f₁.compSubConstCLM 𝕜 (p.1 - a₀) = f₀.compSubConstCLM 𝕜 p.1 := by
      dsimp only [f₁]; rw [SchwartzMap.compSubConstCLM_comp, add_sub_cancel]
    rw [hcomp, map_sub]; dsimp only [f₁]; abel
  rw [hdecomp]
  have hfirst : SchwartzMap.seminorm 𝕜 k n ((p.2 - f₀).compSubConstCLM 𝕜 p.1) < ε / 2 :=
    (seminorm_compSubConstCLM_le (𝕜 := 𝕜) (p.2 - f₀) p.1 k n).trans_lt
      ((Finset.sum_le_sum fun i _ ↦ by gcongr).trans_lt hp_small)
  calc SchwartzMap.seminorm 𝕜 k n
          ((p.2 - f₀).compSubConstCLM 𝕜 p.1 + (f₁.compSubConstCLM 𝕜 (p.1 - a₀) - f₁))
      ≤ SchwartzMap.seminorm 𝕜 k n ((p.2 - f₀).compSubConstCLM 𝕜 p.1) +
          SchwartzMap.seminorm 𝕜 k n (f₁.compSubConstCLM 𝕜 (p.1 - a₀) - f₁) :=
        map_add_le_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfirst hp_orb
    _ = ε := add_halves ε

end TranslationContinuity

/-! ### Fréchet Schwartz space on `ElementaryAbelianGroup sig` -/

/-- The Schwartz space on the canonical model elementary abelian Lie group
`ElementaryAbelianGroup sig`: smooth along the universal cover `ConnectedCover sig` on every
discrete coset `d : DiscreteFactor sig`, with all derivatives decaying faster than every power of
`1 + ‖w.1‖ + ‖d.1‖`. -/
@[ext]
structure ElementarySchwartzMap (sig : ElementaryLieSignature) where
  /-- The underlying complex-valued function on `ElementaryAbelianGroup sig`. -/
  toFun : ElementaryAbelianGroup sig → ℂ
  /-- Smoothness along the Euclidean universal cover on each discrete coset. -/
  smooth' : ∀ d : DiscreteFactor sig,
    ContDiff ℝ ∞ (fun w : ConnectedCover sig ↦ toFun (coverSlice sig d w))
  /-- Rapid polynomial decay of all derivatives on every discrete coset. -/
  decay' : ∀ k j : ℕ, ∃ C : ℝ, ∀ (d : DiscreteFactor sig) (w : ConnectedCover sig),
    (1 + ‖w.1‖ + ‖d.1‖) ^ k *
      ‖iteratedFDeriv ℝ j (fun u ↦ toFun (coverSlice sig d u)) w‖ ≤ C

namespace ElementarySchwartzMap

section Basic

variable {sig : ElementaryLieSignature}

/-- `FunLike` coercion of `ElementarySchwartzMap sig` to functions
`ElementaryAbelianGroup sig → ℂ`. -/
instance instFunLike : FunLike (ElementarySchwartzMap sig) (ElementaryAbelianGroup sig) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem mk_apply (toFun : ElementaryAbelianGroup sig → ℂ)
    (smooth' : ∀ d : DiscreteFactor sig,
      ContDiff ℝ ∞ (fun w : ConnectedCover sig ↦ toFun (coverSlice sig d w)))
    (decay' : ∀ k j : ℕ, ∃ C : ℝ, ∀ (d : DiscreteFactor sig) (w : ConnectedCover sig),
      (1 + ‖w.1‖ + ‖d.1‖) ^ k *
        ‖iteratedFDeriv ℝ j (fun u ↦ toFun (coverSlice sig d u)) w‖ ≤ C)
    (a : ElementaryAbelianGroup sig) :
    (⟨toFun, smooth', decay'⟩ : ElementarySchwartzMap sig) a = toFun a := rfl

/-- Smoothness of an `ElementarySchwartzMap` along any coset of the connected cover. -/
theorem smooth (f : ElementarySchwartzMap sig) (d : DiscreteFactor sig) :
    ContDiff ℝ ∞ (fun w : ConnectedCover sig ↦ f (coverSlice sig d w)) :=
  f.smooth' d

/-- Nonnegative rapid-decay constant for `f : ElementarySchwartzMap sig`. -/
theorem decay (f : ElementarySchwartzMap sig) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : DiscreteFactor sig) (w : ConnectedCover sig),
      (1 + ‖w.1‖ + ‖d.1‖) ^ k *
        ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.decay' k j
  exact ⟨max C 0, le_max_right _ _, fun d w ↦ (hC d w).trans (le_max_left _ _)⟩

private lemma isOpenQuotientMap_torusCover (n : ℕ) :
    IsOpenQuotientMap
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (fun i : Fin n ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin n))) :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.comp
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isOpenQuotientMap

private lemma isOpenQuotientMap_connectedCover (sig : ElementaryLieSignature) :
    IsOpenQuotientMap
      (fun w : ConnectedCover sig ↦
        (w.1, (fun i : Fin sig.torusDim ↦ (w.2 i : UnitAddCircle) :
          UnitAddTorus (Fin sig.torusDim)))) :=
  IsOpenQuotientMap.prodMap IsOpenQuotientMap.id (isOpenQuotientMap_torusCover sig.torusDim)

/-- Every `f : ElementarySchwartzMap sig` is continuous on `ElementaryAbelianGroup sig`. -/
@[fun_prop]
theorem continuous (f : ElementarySchwartzMap sig) : Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀, d₀⟩
  have hslice : Continuous
      (fun p : EuclideanSpace ℝ (Fin sig.realDim) × UnitAddTorus (Fin sig.torusDim) ↦
        f (p.1, p.2, d₀)) :=
    (isOpenQuotientMap_connectedCover sig).isQuotientMap.continuous_iff.mpr (f.smooth d₀).continuous
  have hev : (fun a : ElementaryAbelianGroup sig ↦ f a) =ᶠ[𝓝 (x₀, t₀, d₀)]
      fun a ↦ f (a.1, a.2.1, d₀) := by
    have hopen : IsOpen
        ((Set.univ : Set (EuclideanSpace ℝ (Fin sig.realDim))) ×ˢ
          ((Set.univ : Set (UnitAddTorus (Fin sig.torusDim))) ×ˢ {d₀})) :=
      isOpen_univ.prod (isOpen_univ.prod (isOpen_discrete _))
    filter_upwards [hopen.mem_nhds ⟨trivial, trivial, rfl⟩] with a ha
    have hd : a.2.2 = d₀ := ha.2.2
    rw [← hd]
  have hproj : Continuous
      (fun a : ElementaryAbelianGroup sig ↦ (a.1, a.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact (hslice.comp hproj).continuousAt.congr hev.symm

/-- `ContinuousMapClass` instance for `ElementarySchwartzMap sig`. -/
instance instContinuousMapClass :
    ContinuousMapClass (ElementarySchwartzMap sig) (ElementaryAbelianGroup sig) ℂ where
  map_continuous f := f.continuous

end Basic

/-! ### Vector space structure -/

section Algebra

variable {sig : ElementaryLieSignature}

/-- Zero element of `ElementarySchwartzMap sig`. -/
instance instZero : Zero (ElementarySchwartzMap sig) where
  zero :=
    { toFun := 0
      smooth' := fun _ ↦ contDiff_const
      decay' := fun _ _ ↦ ⟨0, fun _ _ ↦ by
        change _ * ‖iteratedFDeriv ℝ _ (fun _ : ConnectedCover sig ↦ (0 : ℂ)) _‖ ≤ 0; simp⟩ }

@[simp, grind =]
theorem zero_apply (a : ElementaryAbelianGroup sig) :
    (0 : ElementarySchwartzMap sig) a = 0 := rfl

/-- Pointwise addition of `ElementarySchwartzMap sig`. -/
instance instAdd : Add (ElementarySchwartzMap sig) where
  add f g :=
    { toFun := fun a ↦ f a + g a
      smooth' := fun d ↦ (f.smooth d).add (g.smooth d)
      decay' := fun k j ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' k j
        obtain ⟨Cg, hCg⟩ := g.decay' k j
        refine ⟨Cf + Cg, fun d w ↦ ?_⟩
        have hadd := iteratedFDeriv_add_apply
          ((f.smooth d).contDiffAt.of_le (mod_cast le_top))
          ((g.smooth d).contDiffAt.of_le (mod_cast le_top)) (x := w) (i := j)
        change (1 + ‖w.1‖ + ‖d.1‖) ^ k *
          ‖iteratedFDeriv ℝ j ((fun u ↦ f (coverSlice sig d u)) +
            fun u ↦ g (coverSlice sig d u)) w‖ ≤ _
        rw [hadd]
        calc (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w +
                  iteratedFDeriv ℝ j (fun u ↦ g (coverSlice sig d u)) w‖
            ≤ (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                (‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ +
                  ‖iteratedFDeriv ℝ j (fun u ↦ g (coverSlice sig d u)) w‖) := by
              gcongr; exact norm_add_le _ _
          _ = (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ +
              (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ g (coverSlice sig d u)) w‖ := by ring
          _ ≤ Cf + Cg := add_le_add (hCf d w) (hCg d w) }

@[simp, grind =]
theorem add_apply (f g : ElementarySchwartzMap sig) (a : ElementaryAbelianGroup sig) :
    (f + g) a = f a + g a := rfl

/-- Pointwise negation of `ElementarySchwartzMap sig`. -/
instance instNeg : Neg (ElementarySchwartzMap sig) where
  neg f :=
    { toFun := fun a ↦ -f a
      smooth' := fun d ↦ (f.smooth d).neg
      decay' := fun k j ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' k j
        refine ⟨Cf, fun d w ↦ ?_⟩
        have hneg : iteratedFDeriv ℝ j (fun u ↦ -f (coverSlice sig d u)) w =
            -iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w :=
          iteratedFDeriv_neg_apply (f := fun u ↦ f (coverSlice sig d u))
        rw [hneg, norm_neg]; exact hCf d w }

@[simp, grind =]
theorem neg_apply (f : ElementarySchwartzMap sig) (a : ElementaryAbelianGroup sig) :
    (-f) a = -f a := rfl

/-- Pointwise subtraction of `ElementarySchwartzMap sig`. -/
instance instSub : Sub (ElementarySchwartzMap sig) where
  sub f g :=
    { toFun := fun a ↦ f a - g a
      smooth' := fun d ↦ (f.smooth d).sub (g.smooth d)
      decay' := fun k j ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' k j
        obtain ⟨Cg, hCg⟩ := g.decay' k j
        refine ⟨Cf + Cg, fun d w ↦ ?_⟩
        have hsub := iteratedFDeriv_sub_apply
          ((f.smooth d).contDiffAt.of_le (mod_cast le_top))
          ((g.smooth d).contDiffAt.of_le (mod_cast le_top)) (x := w) (i := j)
        change (1 + ‖w.1‖ + ‖d.1‖) ^ k *
          ‖iteratedFDeriv ℝ j ((fun u ↦ f (coverSlice sig d u)) -
            fun u ↦ g (coverSlice sig d u)) w‖ ≤ _
        rw [hsub]
        calc (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w -
                  iteratedFDeriv ℝ j (fun u ↦ g (coverSlice sig d u)) w‖
            ≤ (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                (‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ +
                  ‖iteratedFDeriv ℝ j (fun u ↦ g (coverSlice sig d u)) w‖) := by
              gcongr; exact norm_sub_le _ _
          _ = (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ +
              (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ g (coverSlice sig d u)) w‖ := by ring
          _ ≤ Cf + Cg := add_le_add (hCf d w) (hCg d w) }

@[simp, grind =]
theorem sub_apply (f g : ElementarySchwartzMap sig) (a : ElementaryAbelianGroup sig) :
    (f - g) a = f a - g a := rfl

/-- Complex scalar multiplication on `ElementarySchwartzMap sig`. -/
instance instSMulComplex : SMul ℂ (ElementarySchwartzMap sig) where
  smul c f :=
    { toFun := fun a ↦ c • f a
      smooth' := fun d ↦ (f.smooth d).const_smul c
      decay' := fun k j ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' k j
        refine ⟨‖c‖ * Cf, fun d w ↦ ?_⟩
        have hsmul := iteratedFDeriv_const_smul_apply
          ((f.smooth d).contDiffAt.of_le (mod_cast le_top)) (a := c) (x := w) (i := j)
        change (1 + ‖w.1‖ + ‖d.1‖) ^ k *
          ‖iteratedFDeriv ℝ j (c • fun u ↦ f (coverSlice sig d u)) w‖ ≤ _
        rw [hsmul, norm_smul]
        calc (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                (‖c‖ * ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖)
            = ‖c‖ * ((1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖) := by ring
          _ ≤ ‖c‖ * Cf := mul_le_mul_of_nonneg_left (hCf d w) (norm_nonneg c) }

@[simp, grind =]
theorem smul_apply (c : ℂ) (f : ElementarySchwartzMap sig) (a : ElementaryAbelianGroup sig) :
    (c • f) a = c • f a := rfl

/-- Real scalar multiplication on `ElementarySchwartzMap sig`. -/
instance instSMulReal : SMul ℝ (ElementarySchwartzMap sig) where
  smul r f :=
    { toFun := fun a ↦ r • f a
      smooth' := fun d ↦ (f.smooth d).const_smul r
      decay' := fun k j ↦ by
        obtain ⟨Cf, hCf⟩ := f.decay' k j
        refine ⟨‖r‖ * Cf, fun d w ↦ ?_⟩
        have hsmul := iteratedFDeriv_const_smul_apply
          ((f.smooth d).contDiffAt.of_le (mod_cast le_top)) (a := r) (x := w) (i := j)
        change (1 + ‖w.1‖ + ‖d.1‖) ^ k *
          ‖iteratedFDeriv ℝ j (r • fun u ↦ f (coverSlice sig d u)) w‖ ≤ _
        rw [hsmul, norm_smul]
        calc (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                (‖r‖ * ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖)
            = ‖r‖ * ((1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖) := by ring
          _ ≤ ‖r‖ * Cf := mul_le_mul_of_nonneg_left (hCf d w) (norm_nonneg r) }

@[simp, grind =]
theorem real_smul_apply (r : ℝ) (f : ElementarySchwartzMap sig) (a : ElementaryAbelianGroup sig) :
    (r • f) a = r • f a := rfl

/-- Additive commutative group structure on `ElementarySchwartzMap sig`. -/
instance instAddCommGroup : AddCommGroup (ElementarySchwartzMap sig) where
  add_assoc f g h := by ext a; exact add_assoc _ _ _
  zero_add f := by ext a; exact zero_add _
  add_zero f := by ext a; exact add_zero _
  add_comm f g := by ext a; exact add_comm _ _
  sub_eq_add_neg f g := by ext a; exact sub_eq_add_neg _ _
  neg_add_cancel f := by ext a; exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex vector space structure on `ElementarySchwartzMap sig`. -/
instance instModuleComplex : Module ℂ (ElementarySchwartzMap sig) where
  one_smul f := by ext a; exact one_smul ℂ (f a)
  mul_smul c₁ c₂ f := by ext a; exact mul_smul c₁ c₂ (f a)
  smul_zero c := by ext a; exact smul_zero c
  smul_add c f g := by ext a; exact smul_add c (f a) (g a)
  add_smul c₁ c₂ f := by ext a; exact add_smul c₁ c₂ (f a)
  zero_smul f := by ext a; exact zero_smul ℂ (f a)

/-- Real vector space structure on `ElementarySchwartzMap sig`. -/
instance instModuleReal : Module ℝ (ElementarySchwartzMap sig) where
  one_smul f := by ext a; exact one_smul ℝ (f a)
  mul_smul r₁ r₂ f := by ext a; exact mul_smul r₁ r₂ (f a)
  smul_zero r := by ext a; exact smul_zero r
  smul_add r f g := by ext a; exact smul_add r (f a) (g a)
  add_smul r₁ r₂ f := by ext a; exact add_smul r₁ r₂ (f a)
  zero_smul f := by ext a; exact zero_smul ℝ (f a)

/-- Compatibility of real and complex scalar multiplication on `ElementarySchwartzMap sig`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (ElementarySchwartzMap sig) where
  smul_assoc r c f := by ext a; exact smul_assoc r c (f a)

end Algebra

/-! ### Defining seminorms and Fréchet topology -/

section Seminorms

/-- Range of weighted derivative norms for `f : ElementarySchwartzMap sig` is bounded above. -/
theorem bddAbove_seminorm_range (sig : ElementaryLieSignature) (k j : ℕ)
    (f : ElementarySchwartzMap sig) :
    BddAbove (Set.range fun p : DiscreteFactor sig × ConnectedCover sig ↦
      (1 + ‖p.2.1‖ + ‖p.1.1‖) ^ k *
        ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig p.1 u)) p.2‖) := by
  obtain ⟨C, hC⟩ := f.decay' k j
  exact ⟨C, by rintro _ ⟨⟨d, w⟩, rfl⟩; exact hC d w⟩

/-- The `(k, j)` Schwartz seminorm on `ElementarySchwartzMap sig`, given by the supremum over
`(d, w)` of `(1 + ‖w.1‖ + ‖d.1‖) ^ k * ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖`. -/
def seminorm (sig : ElementaryLieSignature) (k j : ℕ) :
    Seminorm ℂ (ElementarySchwartzMap sig) :=
  Seminorm.ofSMulLE
    (fun f ↦ sSup (Set.range fun p : DiscreteFactor sig × ConnectedCover sig ↦
      (1 + ‖p.2.1‖ + ‖p.1.1‖) ^ k *
        ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig p.1 u)) p.2‖))
    (le_antisymm
      (Real.sSup_le (by
        rintro _ ⟨⟨d, w⟩, rfl⟩
        change _ * ‖iteratedFDeriv ℝ j (fun _ : ConnectedCover sig ↦ (0 : ℂ)) _‖ ≤ 0; simp) le_rfl)
      (Real.sSup_nonneg (by rintro _ ⟨⟨d, w⟩, rfl⟩; positivity)))
    (fun f g ↦ Real.sSup_le (by
        rintro _ ⟨⟨d, w⟩, rfl⟩
        have hadd := iteratedFDeriv_add_apply
          ((f.smooth d).contDiffAt.of_le (mod_cast le_top))
          ((g.smooth d).contDiffAt.of_le (mod_cast le_top)) (x := w) (i := j)
        change (1 + ‖w.1‖ + ‖d.1‖) ^ k *
          ‖iteratedFDeriv ℝ j ((fun u ↦ f (coverSlice sig d u)) +
            fun u ↦ g (coverSlice sig d u)) w‖ ≤ _
        rw [hadd]
        calc (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w +
                  iteratedFDeriv ℝ j (fun u ↦ g (coverSlice sig d u)) w‖
            ≤ (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                (‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ +
                  ‖iteratedFDeriv ℝ j (fun u ↦ g (coverSlice sig d u)) w‖) := by
              gcongr; exact norm_add_le _ _
          _ = (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ +
              (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ g (coverSlice sig d u)) w‖ := by ring
          _ ≤ _ := add_le_add
              (le_csSup (bddAbove_seminorm_range sig k j f) ⟨(d, w), rfl⟩)
              (le_csSup (bddAbove_seminorm_range sig k j g) ⟨(d, w), rfl⟩))
      (add_nonneg
        (Real.sSup_nonneg (by rintro _ ⟨⟨d, w⟩, rfl⟩; positivity))
        (Real.sSup_nonneg (by rintro _ ⟨⟨d, w⟩, rfl⟩; positivity))))
    (fun c f ↦ Real.sSup_le (by
        rintro _ ⟨⟨d, w⟩, rfl⟩
        have hsmul := iteratedFDeriv_const_smul_apply
          ((f.smooth d).contDiffAt.of_le (mod_cast le_top)) (a := c) (x := w) (i := j)
        change (1 + ‖w.1‖ + ‖d.1‖) ^ k *
          ‖iteratedFDeriv ℝ j (c • fun u ↦ f (coverSlice sig d u)) w‖ ≤ _
        rw [hsmul, norm_smul]
        calc (1 + ‖w.1‖ + ‖d.1‖) ^ k *
                (‖c‖ * ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖)
            = ‖c‖ * ((1 + ‖w.1‖ + ‖d.1‖) ^ k *
                ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (le_csSup (bddAbove_seminorm_range sig k j f) ⟨(d, w), rfl⟩) (norm_nonneg c))
      (mul_nonneg (norm_nonneg c)
        (Real.sSup_nonneg (by rintro _ ⟨⟨d, w⟩, rfl⟩; positivity))))

/-- Definitional formula for `ElementarySchwartzMap.seminorm` as a supremum over `(d, w)`. -/
theorem seminorm_def (sig : ElementaryLieSignature) (k j : ℕ) (f : ElementarySchwartzMap sig) :
    seminorm sig k j f =
      sSup (Set.range fun p : DiscreteFactor sig × ConnectedCover sig ↦
        (1 + ‖p.2.1‖ + ‖p.1.1‖) ^ k *
          ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig p.1 u)) p.2‖) := rfl

/-- Pointwise control of weighted iterated derivatives by `ElementarySchwartzMap.seminorm`. -/
theorem le_seminorm (sig : ElementaryLieSignature) (k j : ℕ) (f : ElementarySchwartzMap sig)
    (d : DiscreteFactor sig) (w : ConnectedCover sig) :
    (1 + ‖w.1‖ + ‖d.1‖) ^ k *
      ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ ≤ seminorm sig k j f :=
  le_csSup (bddAbove_seminorm_range sig k j f) ⟨(d, w), rfl⟩

/-- Upper bound criterion for `ElementarySchwartzMap.seminorm`. -/
theorem seminorm_le_bound (sig : ElementaryLieSignature) (k j : ℕ)
    (f : ElementarySchwartzMap sig) {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ (d : DiscreteFactor sig) (w : ConnectedCover sig),
      (1 + ‖w.1‖ + ‖d.1‖) ^ k *
        ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ ≤ M) :
    seminorm sig k j f ≤ M :=
  Real.sSup_le (by rintro _ ⟨⟨d, w⟩, rfl⟩; exact hM d w) hMp

private lemma exists_coverSlice_eq (sig : ElementaryLieSignature) (a : ElementaryAbelianGroup sig) :
    ∃ y : EuclideanSpace ℝ (Fin sig.torusDim), coverSlice sig a.2.2 (a.1, y) = a := by
  obtain ⟨y₀, hy₀⟩ := TauCeti.UnitAddTorus.surjective_coe a.2.1
  refine ⟨(EuclideanSpace.equiv (Fin sig.torusDim) ℝ).symm y₀, ?_⟩
  ext i
  · rfl
  · exact congr_fun hy₀ i
  · rfl
  · rfl

/-- Pointwise evaluation is bounded by the `(0, 0)` seminorm. -/
theorem norm_apply_le_seminorm (sig : ElementaryLieSignature) (f : ElementarySchwartzMap sig)
    (a : ElementaryAbelianGroup sig) :
    ‖f a‖ ≤ seminorm sig 0 0 f := by
  obtain ⟨y, hy⟩ := exists_coverSlice_eq sig a
  simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero, hy] using
    le_seminorm sig 0 0 f a.2.2 (a.1, y)

/-- The countable defining seminorm family on `ElementarySchwartzMap sig` indexed by `ℕ × ℕ`. -/
def seminormFamily (sig : ElementaryLieSignature) :
    SeminormFamily ℂ (ElementarySchwartzMap sig) (ℕ × ℕ) :=
  fun p ↦ seminorm sig p.1 p.2

@[simp, grind =]
theorem seminormFamily_apply (sig : ElementaryLieSignature) (p : ℕ × ℕ)
    (f : ElementarySchwartzMap sig) :
    seminormFamily sig p f = seminorm sig p.1 p.2 f := rfl

end Seminorms

section Topology

variable (sig : ElementaryLieSignature)

/-- Locally convex topology on `ElementarySchwartzMap sig` generated by `seminormFamily sig`. -/
instance instTopologicalSpace : TopologicalSpace (ElementarySchwartzMap sig) :=
  (seminormFamily sig).moduleFilterBasis.topology

/-- `ElementarySchwartzMap sig` carries the `WithSeminorms` topology of `seminormFamily sig`. -/
theorem withSeminorms : WithSeminorms (seminormFamily sig) := ⟨rfl⟩

/-- `ElementarySchwartzMap sig` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ElementarySchwartzMap sig) :=
  (withSeminorms sig).isTopologicalAddGroup

/-- Complex scalar multiplication on `ElementarySchwartzMap sig` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (ElementarySchwartzMap sig) :=
  (withSeminorms sig).continuousSMul

/-- Real scalar multiplication on `ElementarySchwartzMap sig` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ElementarySchwartzMap sig) where
  continuous_smul := by
    have h : (fun p : ℝ × ElementarySchwartzMap sig ↦ p.1 • p.2) =
        fun p ↦ (algebraMap ℝ ℂ p.1) • p.2 := by
      ext ⟨r, f⟩ a; simp
    rw [h]
    exact continuous_smul.comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)

/-- `ElementarySchwartzMap sig` is a real locally convex space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ElementarySchwartzMap sig) :=
  (withSeminorms sig).toLocallyConvexSpace

/-- `ElementarySchwartzMap sig` is polynormable over `ℂ`. -/
instance instPolynormableSpace : PolynormableSpace ℂ (ElementarySchwartzMap sig) :=
  (withSeminorms sig).toPolynormableSpace

/-- Translation-invariant uniformity on `ElementarySchwartzMap sig`. -/
instance instUniformSpace : UniformSpace (ElementarySchwartzMap sig) :=
  IsTopologicalAddGroup.rightUniformSpace (ElementarySchwartzMap sig)

/-- `ElementarySchwartzMap sig` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (ElementarySchwartzMap sig) :=
  isUniformAddGroup_of_addCommGroup

/-- Continuous evaluation functional `f ↦ f a` on `ElementarySchwartzMap sig`. -/
def evalCLM {sig : ElementaryLieSignature} (a : ElementaryAbelianGroup sig) :
    ElementarySchwartzMap sig →L[ℂ] ℂ where
  toFun f := f a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    let L : ElementarySchwartzMap sig →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms sig) L
      ⟨{(0, 0)}, 1, fun f ↦ by
        simpa [L, Seminorm.comp_apply, Finset.sup_singleton] using
          norm_apply_le_seminorm sig f a⟩

@[simp, grind =]
theorem evalCLM_apply {sig : ElementaryLieSignature} (a : ElementaryAbelianGroup sig)
    (f : ElementarySchwartzMap sig) :
    evalCLM a f = f a := rfl

/-- `ElementarySchwartzMap sig` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (ElementarySchwartzMap sig) := by
  refine ⟨fun f g hfg ↦ ?_⟩
  have hex : ∃ a : ElementaryAbelianGroup sig, f a ≠ g a := by
    by_contra h; push Not at h; exact hfg (DFunLike.ext f g h)
  obtain ⟨a, ha⟩ := hex
  obtain ⟨u, v, hu, hv, hfu, hgv, huv⟩ := t2_separation ha
  exact ⟨evalCLM a ⁻¹' u, evalCLM a ⁻¹' v, hu.preimage (evalCLM a).continuous,
    hv.preimage (evalCLM a).continuous, hfu, hgv, huv.preimage (evalCLM a)⟩

private def weightedDerivBCF (sig : ElementaryLieSignature) (k j : ℕ)
    (f : ElementarySchwartzMap sig) :
    (DiscreteFactor sig × ConnectedCover sig) →ᵇ
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ConnectedCover sig) ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ (1 + ‖p.2.1‖ + ‖p.1.1‖) ^ k •
        iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig p.1 u)) p.2, by
      rw [continuous_iff_continuousAt]
      rintro ⟨d₀, w₀⟩
      have hslice : Continuous
          (fun w : ConnectedCover sig ↦
            (1 + ‖w.1‖ + ‖d₀.1‖) ^ k •
              iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d₀ u)) w) :=
        (((continuous_const.add (continuous_norm.comp continuous_fst)).add continuous_const).pow k
          ).smul ((f.smooth d₀).continuous_iteratedFDeriv (mod_cast le_top))
      have hev :
          (fun p : DiscreteFactor sig × ConnectedCover sig ↦
            (1 + ‖p.2.1‖ + ‖p.1.1‖) ^ k •
              iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig p.1 u)) p.2) =ᶠ[𝓝 (d₀, w₀)]
          fun p ↦ (1 + ‖p.2.1‖ + ‖d₀.1‖) ^ k •
            iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d₀ u)) p.2 := by
        filter_upwards [((isOpen_discrete ({d₀} : Set (DiscreteFactor sig))).prod
          isOpen_univ).mem_nhds ⟨rfl, trivial⟩] with p hp
        have hd : p.1 = d₀ := hp.1
        rw [hd]
      exact (hslice.comp continuous_snd).continuousAt.congr hev.symm⟩
    (2 * seminorm sig k j f) fun p q ↦ by
      rw [dist_eq_norm]
      change ‖(1 + ‖p.2.1‖ + ‖p.1.1‖) ^ k •
          iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig p.1 u)) p.2 -
        (1 + ‖q.2.1‖ + ‖q.1.1‖) ^ k •
          iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig q.1 u)) q.2‖ ≤ _
      have hpt : ∀ r : DiscreteFactor sig × ConnectedCover sig,
          ‖(1 + ‖r.2.1‖ + ‖r.1.1‖) ^ k •
            iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig r.1 u)) r.2‖ ≤
              seminorm sig k j f := fun r ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact le_seminorm sig k j f r.1 r.2
      exact (norm_sub_le _ _).trans (by linarith [hpt p, hpt q])

private lemma norm_weightedDerivBCF (sig : ElementaryLieSignature) (k j : ℕ)
    (f : ElementarySchwartzMap sig) :
    ‖weightedDerivBCF sig k j f‖ = seminorm sig k j f := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
    rintro ⟨d, w⟩
    change ‖(1 + ‖w.1‖ + ‖d.1‖) ^ k •
      iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w‖ ≤ seminorm sig k j f
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact le_seminorm sig k j f d w
  · refine seminorm_le_bound sig k j f (norm_nonneg _) fun d w ↦ ?_
    have h := (weightedDerivBCF sig k j f).norm_coe_le_norm (d, w)
    simpa [weightedDerivBCF, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖w.1‖ + ‖d.1‖) k)] using h

private def weightedDerivPiLM (sig : ElementaryLieSignature) :
    ElementarySchwartzMap sig →ₗ[ℂ]
      ∀ kj : ℕ × ℕ,
        (DiscreteFactor sig × ConnectedCover sig) →ᵇ
          ContinuousMultilinearMap ℝ (fun _ : Fin kj.2 ↦ ConnectedCover sig) ℂ where
  toFun f kj := weightedDerivBCF sig kj.1 kj.2 f
  map_add' f g := funext fun ⟨k, j⟩ ↦ by
    ext ⟨d, w⟩ v
    have hadd := iteratedFDeriv_add_apply ((f.smooth d).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth d).contDiffAt.of_le (mod_cast le_top)) (x := w) (i := j)
    change ((1 + ‖w.1‖ + ‖d.1‖) ^ k •
        iteratedFDeriv ℝ j ((fun u ↦ f (coverSlice sig d u)) +
          fun u ↦ g (coverSlice sig d u)) w) v = _
    rw [hadd, smul_add, _root_.add_apply]; rfl
  map_smul' c f := funext fun ⟨k, j⟩ ↦ by
    ext ⟨d, w⟩ v
    have hsmul := iteratedFDeriv_const_smul_apply
      ((f.smooth d).contDiffAt.of_le (mod_cast le_top)) (a := c) (x := w) (i := j)
    change ((1 + ‖w.1‖ + ‖d.1‖) ^ k •
        iteratedFDeriv ℝ j (c • fun u ↦ f (coverSlice sig d u)) w) v = _
    rw [hsmul, smul_comm, _root_.smul_apply]; rfl

private lemma isUniformInducing_weightedDerivPiLM (sig : ElementaryLieSignature) :
    IsUniformInducing (weightedDerivPiLM sig) := by
  have hpi := (withSeminorms_pi (𝕜 := ℂ)
    (E := fun kj : ℕ × ℕ ↦
      (DiscreteFactor sig × ConnectedCover sig) →ᵇ
        ContinuousMultilinearMap ℝ (fun _ : Fin kj.2 ↦ ConnectedCover sig) ℂ)
    fun kj ↦ norm_withSeminorms ℂ _).congr_equiv (Equiv.sigmaPUnit (ℕ × ℕ)).symm
  have hind := withSeminorms sig
  have hnhds : 𝓝 (0 : ElementarySchwartzMap sig) =
      (𝓝 (0 : ∀ kj : ℕ × ℕ,
        (DiscreteFactor sig × ConnectedCover sig) →ᵇ
          ContinuousMultilinearMap ℝ (fun _ : Fin kj.2 ↦ ConnectedCover sig) ℂ)).comap
        (weightedDerivPiLM sig) := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hind,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine iInf_congr fun ⟨k, j⟩ ↦ ?_
    rw [Filter.comap_comap]; congr 1; ext f; exact (norm_weightedDerivBCF sig k j f).symm
  rw [isUniformInducing_iff_uniformSpace]; apply UniformSpace.ext
  change Filter.comap (Prod.map (weightedDerivPiLM sig) (weightedDerivPiLM sig)) (𝓤 _) =
    𝓤 (ElementarySchwartzMap sig)
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1; funext ⟨f, g⟩; exact (map_sub (weightedDerivPiLM sig) g f).symm

/-- `ElementarySchwartzMap sig` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (ElementarySchwartzMap sig) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have hne : l.NeBot := hl.1
  have huni := isUniformInducing_weightedDerivPiLM sig
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (k j : ℕ) :
      TendstoUniformly (fun f : ElementarySchwartzMap sig ↦ ⇑(weightedDerivBCF sig k j f))
        (g (k, j)) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg (k, j))
  have hderiv (d : DiscreteFactor sig) (j : ℕ) :
      TendstoUniformly
        (fun f : ElementarySchwartzMap sig ↦
          iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)))
        (fun w ↦ g (0, j) (d, w)) l :=
    (tendstoUniformly_congr (Eventually.of_forall fun f ↦ by
      ext w v
      change ((1 + ‖w.1‖ + ‖d.1‖) ^ 0 •
        iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w) v = _
      simp)).1 ((hunif 0 j).comp (fun w : ConnectedCover sig ↦ (d, w)))
  let hCover (d : DiscreteFactor sig) (w : ConnectedCover sig) : ℂ := (g (0, 0) (d, w)).curry0
  have hlimCover (d : DiscreteFactor sig) (w : ConnectedCover sig) :
      Tendsto (fun f : ElementarySchwartzMap sig ↦ f (coverSlice sig d w)) l (𝓝 (hCover d w)) := by
    simpa [Function.comp_def, hCover] using
      ((continuousMultilinearCurryFin0 ℝ (ConnectedCover sig) ℂ).continuous.tendsto _).comp
        ((hderiv d 0).tendsto_at w)
  let h : ElementaryAbelianGroup sig → ℂ := fun a ↦
    hCover a.2.2 (a.1, (exists_coverSlice_eq sig a).choose)
  have hh_slice (d : DiscreteFactor sig) (w : ConnectedCover sig) :
      h (coverSlice sig d w) = hCover d w := by
    let a := coverSlice sig d w
    have ha : coverSlice sig a.2.2 (a.1, (exists_coverSlice_eq sig a).choose) = a :=
      (exists_coverSlice_eq sig a).choose_spec
    have h1 : Tendsto (fun f : ElementarySchwartzMap sig ↦ f a) l
        (𝓝 (hCover a.2.2 (a.1, (exists_coverSlice_eq sig a).choose))) := by
      simpa only [ha] using hlimCover a.2.2 (a.1, (exists_coverSlice_eq sig a).choose)
    exact tendsto_nhds_unique h1 (hlimCover d w)
  have hp (d : DiscreteFactor sig) :
      HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun w ↦ h (coverSlice sig d w))
        (fun w j ↦ g (0, j) (d, w)) :=
    .of_tendstoLocallyUniformly (fun f ↦ (f.smooth d).ftaylorSeries)
      (fun m _ ↦ (hderiv d m).tendstoLocallyUniformly)
      (fun w ↦ by simpa only [hh_slice d w] using hlimCover d w)
  have hweight (k j : ℕ) (d : DiscreteFactor sig) (w : ConnectedCover sig) :
      (1 + ‖w.1‖ + ‖d.1‖) ^ k •
        iteratedFDeriv ℝ j (fun u ↦ h (coverSlice sig d u)) w = g (k, j) (d, w) := by
    rw [← (hp d).eq_iteratedFDeriv (mod_cast le_top) w]
    exact tendsto_nhds_unique
      (((hderiv d j).tendsto_at w).const_smul ((1 + ‖w.1‖ + ‖d.1‖) ^ k))
      ((hunif k j).tendsto_at (d, w))
  let f₀ : ElementarySchwartzMap sig :=
    { toFun := h
      smooth' := fun d ↦ (hp d).contDiff
      decay' := fun k j ↦ ⟨‖g (k, j)‖, fun d w ↦ by
        have hle := (g (k, j)).norm_coe_le_norm (d, w)
        rwa [← hweight k j d w, norm_smul, Real.norm_of_nonneg (by positivity)] at hle⟩ }
  have hf₀ : weightedDerivPiLM sig f₀ = g := funext fun ⟨k, j⟩ ↦ by
    ext ⟨d, w⟩ : 1; exact hweight k j d w
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 (hf₀ ▸ hg)⟩

/-- `ElementarySchwartzMap sig` is a complex Fréchet space. -/
instance instIsFrechetSpace : IsFrechetSpace ℂ (ElementarySchwartzMap sig) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms sig)

/-- `ElementarySchwartzMap sig` is a Baire space. -/
instance instBaireSpace : BaireSpace (ElementarySchwartzMap sig) :=
  IsFrechetSpace.baireSpace (𝕜 := ℂ)

/-- `ElementarySchwartzMap sig` is a complex barrelled space. -/
instance instBarrelledSpace : BarrelledSpace ℂ (ElementarySchwartzMap sig) :=
  IsFrechetSpace.barrelledSpace

end Topology

/-! ### Canonical bridges and nontrivial witnesses -/

section Bridges

private lemma eq_zero_of_fin_zero {α : Type*} [Zero α] {n : ℕ} (hn : n = 0)
    (v : Fin n → α) : v = 0 :=
  funext fun i ↦ Fin.elim0 (hn ▸ i)

private lemma euclidean_eq_zero_of_dim_zero {n : ℕ} (hn : n = 0)
    (v : EuclideanSpace ℝ (Fin n)) : v = 0 := by
  ext i; exact Fin.elim0 (hn ▸ i)

private lemma discreteFactor_eq_zero {sig : ElementaryLieSignature}
    (hr : sig.freeRank = 0) (ht : sig.torsionLen = 0) (d : DiscreteFactor sig) : d = 0 := by
  ext i
  · exact Fin.elim0 (hr ▸ i)
  · exact Fin.elim0 (ht ▸ i)

private def euclideanCoverLIE (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] ConnectedCover (.euclidean m) where
  toFun x := (x, 0)
  invFun w := w.1
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm
  left_inv _ := rfl
  right_inv w := Prod.ext rfl (euclidean_eq_zero_of_dim_zero rfl w.2).symm
  norm_map' x := by
    change max ‖x‖
      ‖(0 : EuclideanSpace ℝ (Fin (ElementaryLieSignature.euclidean m).torusDim))‖ = ‖x‖
    rw [norm_zero, max_eq_left (norm_nonneg x)]

private lemma coverSlice_euclidean_eq (m : ℕ) (d : DiscreteFactor (.euclidean m))
    (w : ConnectedCover (.euclidean m)) :
    coverSlice (.euclidean m) d w = (w.1, 0, 0) :=
  Prod.ext rfl (Prod.ext (eq_zero_of_fin_zero rfl _) (discreteFactor_eq_zero rfl rfl d))

private lemma euclidean_toSchwartz_le (m : ℕ) (f : ElementarySchwartzMap (.euclidean m))
    (k j : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun u : EuclideanSpace ℝ (Fin m) ↦ f (u, 0, 0)) x‖ ≤
      seminorm (.euclidean m) k j f := by
  have hcomp : (fun u : EuclideanSpace ℝ (Fin m) ↦ f (u, 0, 0)) =
      (fun w ↦ f (coverSlice (.euclidean m) 0 w)) ∘ (euclideanCoverLIE m) := funext fun u ↦ by
    change f (u, 0, 0) = f (coverSlice (.euclidean m) 0 (u, 0))
    rw [coverSlice_euclidean_eq]
  rw [hcomp, (euclideanCoverLIE m).norm_iteratedFDeriv_comp_right]
  have hle := le_seminorm (.euclidean m) k j f 0 (euclideanCoverLIE m x)
  have hwt : ‖x‖ ^ k ≤
      (1 + ‖(euclideanCoverLIE m x).1‖ + ‖(0 : DiscreteFactor (.euclidean m)).1‖) ^ k := by
    have hx : ‖x‖ ≤ 1 + ‖(euclideanCoverLIE m x).1‖ + ‖(0 : DiscreteFactor (.euclidean m)).1‖ := by
      change ‖x‖ ≤ 1 + ‖x‖ + ‖(0 : Fin (ElementaryLieSignature.euclidean m).freeRank → ℤ)‖
      linarith [norm_nonneg (0 : Fin (ElementaryLieSignature.euclidean m).freeRank → ℤ)]
    exact pow_le_pow_left₀ (norm_nonneg x) hx k
  exact (mul_le_mul_of_nonneg_right hwt (norm_nonneg _)).trans hle

private lemma schwartz_toEuclidean_le (m : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (k j : ℕ) (d : DiscreteFactor (.euclidean m)) (w : ConnectedCover (.euclidean m)) :
    (1 + ‖w.1‖ + ‖d.1‖) ^ k *
      ‖iteratedFDeriv ℝ j (fun u : ConnectedCover (.euclidean m) ↦
        g (coverSlice (.euclidean m) d u).1) w‖ ≤
      2 ^ k * (Finset.Iic (k, j)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) g := by
  have hcomp :
      (fun u : ConnectedCover (.euclidean m) ↦ g (coverSlice (.euclidean m) d u).1) =
        (⇑g) ∘ (euclideanCoverLIE m).symm := rfl
  rw [hcomp, (euclideanCoverLIE m).symm.norm_iteratedFDeriv_comp_right]
  have hd0 : ‖d.1‖ = 0 := by
    have h0 : d.1 = (0 : Fin (ElementaryLieSignature.euclidean m).freeRank → ℤ) :=
      eq_zero_of_fin_zero rfl d.1
    rw [h0, norm_zero]
  rw [hd0, add_zero]
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, j)) le_rfl le_rfl g w.1

/-- Canonical continuous linear equivalence between `ElementarySchwartzMap (.euclidean m)` and
Mathlib's Euclidean Schwartz space `𝓢(EuclideanSpace ℝ (Fin m), ℂ)`. -/
def euclideanCLE (m : ℕ) :
    ElementarySchwartzMap (.euclidean m) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), ℂ) where
  toFun f :=
    { toFun := fun x ↦ f (x, 0, 0)
      smooth' := by
        have hcomp : (fun u : EuclideanSpace ℝ (Fin m) ↦ f (u, 0, 0)) =
            (fun w ↦ f (coverSlice (.euclidean m) 0 w)) ∘ (euclideanCoverLIE m) := funext fun u ↦ by
          change f (u, 0, 0) = f (coverSlice (.euclidean m) 0 (u, 0))
          rw [coverSlice_euclidean_eq]
        rw [hcomp]
        exact (f.smooth 0).comp (euclideanCoverLIE m).toContinuousLinearEquiv.contDiff
      decay' := fun k j ↦ ⟨seminorm (.euclidean m) k j f, by
        intro x; exact euclidean_toSchwartz_le m f k j x⟩ }
  invFun g :=
    { toFun := fun a ↦ g a.1
      smooth' := fun _ ↦ by
        exact (g.smooth ⊤).comp (euclideanCoverLIE m).symm.toContinuousLinearEquiv.contDiff
      decay' := fun k j ↦
        ⟨2 ^ k * (Finset.Iic (k, j)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) g, by
          intro d w; exact schwartz_toEuclidean_le m g k j d w⟩ }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  left_inv f := by
    ext a
    exact congrArg f (Prod.ext rfl (Prod.ext (eq_zero_of_fin_zero rfl _)
      (discreteFactor_eq_zero rfl rfl a.2.2)).symm)
  right_inv g := by ext x; rfl
  continuous_toFun := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms (.euclidean m))
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ)
      ({ toFun := fun f ↦
          { toFun := fun x ↦ f (x, 0, 0)
            smooth' := by
              have hcomp : (fun u : EuclideanSpace ℝ (Fin m) ↦ f (u, 0, 0)) =
                  (fun w ↦ f (coverSlice (.euclidean m) 0 w)) ∘ (euclideanCoverLIE m) :=
                funext fun u ↦ by
                  change f (u, 0, 0) = f (coverSlice (.euclidean m) 0 (u, 0))
                  rw [coverSlice_euclidean_eq]
              rw [hcomp]
              exact (f.smooth 0).comp (euclideanCoverLIE m).toContinuousLinearEquiv.contDiff
            decay' := fun k j ↦ ⟨seminorm (.euclidean m) k j f, euclidean_toSchwartz_le m f k j⟩ }
         map_add' := fun _ _ ↦ by ext x; rfl
         map_smul' := fun _ _ ↦ by ext x; rfl } :
        ElementarySchwartzMap (.euclidean m) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
      fun ⟨k, j⟩ ↦ ⟨{(k, j)}, 1, fun f ↦ by
        simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul,
          SchwartzMap.schwartzSeminormFamily_apply, seminormFamily_apply]
        exact SchwartzMap.seminorm_le_bound ℂ k j _ (apply_nonneg _ _)
          (euclidean_toSchwartz_le m f k j)⟩
  continuous_invFun := by
    refine WithSeminorms.continuous_of_isBounded
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ) (withSeminorms (.euclidean m))
      ({ toFun := fun g ↦
          { toFun := fun a ↦ g a.1
            smooth' := fun _ ↦
              (g.smooth ⊤).comp (euclideanCoverLIE m).symm.toContinuousLinearEquiv.contDiff
            decay' := fun k j ↦
              ⟨2 ^ k * (Finset.Iic (k, j)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) g,
                schwartz_toEuclidean_le m g k j⟩ }
         map_add' := fun _ _ ↦ by ext a; rfl
         map_smul' := fun _ _ ↦ by ext a; rfl } :
        𝓢(EuclideanSpace ℝ (Fin m), ℂ) →ₗ[ℂ] ElementarySchwartzMap (.euclidean m))
      fun ⟨k, j⟩ ↦ ⟨Finset.Iic (k, j), ⟨2 ^ k, by positivity⟩, fun g ↦ by
        simp only [Seminorm.comp_apply, seminormFamily_apply]
        exact seminorm_le_bound (.euclidean m) k j _ (by positivity)
          (schwartz_toEuclidean_le m g k j)⟩

@[simp, grind =]
theorem euclideanCLE_apply (m : ℕ) (f : ElementarySchwartzMap (.euclidean m))
    (x : EuclideanSpace ℝ (Fin m)) :
    euclideanCLE m f x = f (x, 0, 0) := rfl

@[simp, grind =]
theorem euclideanCLE_symm_apply (m : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (a : ElementaryAbelianGroup (.euclidean m)) :
    (euclideanCLE m).symm g a = g a.1 := rfl

private def torusCoverCLM (n : ℕ) : ConnectedCover (.torus n) →L[ℝ] (Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin n)))

private def torusLiftCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ConnectedCover (.torus n) :=
  (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin n))).comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap

/-- Canonical complex linear equivalence between `ElementarySchwartzMap (.torus n)` and TauCeti's
space of smooth functions on the unit torus `TauCeti.UnitAddTorus.smoothFunctions (Fin n)`. -/
def torusLinearEquiv (n : ℕ) :
    ElementarySchwartzMap (.torus n) ≃ₗ[ℂ] TauCeti.UnitAddTorus.smoothFunctions (Fin n) where
  toFun f :=
    ⟨fun t ↦ f (0, t, 0), by
      rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
      have hcomp :
          (fun y : Fin n → ℝ ↦ f (0, (fun i ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin n)), 0)) =
            (fun w : ConnectedCover (.torus n) ↦ f (coverSlice (.torus n) 0 w)) ∘
              (torusLiftCLM n) := funext fun y ↦ rfl
      exact hcomp ▸ (f.smooth 0).comp (torusLiftCLM n).contDiff⟩
  invFun g :=
    { toFun := fun a ↦ g.1 a.2.1
      smooth' := fun d ↦ by
        have hg := TauCeti.UnitAddTorus.mem_smoothFunctions.1 g.2
        have hcomp :
            (fun w : ConnectedCover (.torus n) ↦ g.1 (coverSlice (.torus n) d w).2.1) =
              (fun y : Fin n → ℝ ↦ g.1 fun i ↦ (y i : UnitAddCircle)) ∘ (torusCoverCLM n) :=
          funext fun w ↦ rfl
        exact hcomp ▸ hg.comp (torusCoverCLM n).contDiff
      decay' := fun k j ↦ by
        obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound g.2 j
        refine ⟨M * ‖torusCoverCLM n‖ ^ j, fun d w ↦ ?_⟩
        have hw0 : ‖w.1‖ = 0 := by
          have h0 : w.1 = (0 : EuclideanSpace ℝ (Fin (ElementaryLieSignature.torus n).realDim)) :=
            euclidean_eq_zero_of_dim_zero rfl w.1
          rw [h0, norm_zero]
        have hd0 : ‖d.1‖ = 0 := by
          have h0 : d.1 = (0 : Fin (ElementaryLieSignature.torus n).freeRank → ℤ) :=
            eq_zero_of_fin_zero rfl d.1
          rw [h0, norm_zero]
        rw [hw0, hd0, add_zero, add_zero, one_pow, one_mul]
        have hg := TauCeti.UnitAddTorus.mem_smoothFunctions.1 g.2
        have hcomp :
            (fun u : ConnectedCover (.torus n) ↦ g.1 (coverSlice (.torus n) d u).2.1) =
              (fun y : Fin n → ℝ ↦ g.1 fun i ↦ (y i : UnitAddCircle)) ∘ (torusCoverCLM n) :=
          funext fun u ↦ rfl
        rw [hcomp, (torusCoverCLM n).iteratedFDeriv_comp_right hg w (mod_cast le_top)]
        calc ‖(iteratedFDeriv ℝ j (fun y : Fin n → ℝ ↦ g.1 fun i ↦ (y i : UnitAddCircle))
                  (torusCoverCLM n w)).compContinuousLinearMap (fun _ ↦ torusCoverCLM n)‖
            ≤ ‖iteratedFDeriv ℝ j (fun y : Fin n → ℝ ↦ g.1 fun i ↦ (y i : UnitAddCircle))
                  (torusCoverCLM n w)‖ * ∏ _i : Fin j, ‖torusCoverCLM n‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ = ‖iteratedFDeriv ℝ j (fun y : Fin n → ℝ ↦ g.1 fun i ↦ (y i : UnitAddCircle))
                  (torusCoverCLM n w)‖ * ‖torusCoverCLM n‖ ^ j := by simp
          _ ≤ M * ‖torusCoverCLM n‖ ^ j := by
              gcongr; exact hM.norm_iteratedFDeriv_le le_rfl (torusCoverCLM n w) }
  map_add' _ _ := by ext t; rfl
  map_smul' _ _ := by ext t; rfl
  left_inv f := by
    ext a
    exact congrArg f (Prod.ext (euclidean_eq_zero_of_dim_zero rfl a.1).symm
      (Prod.ext rfl (discreteFactor_eq_zero rfl rfl a.2.2).symm))
  right_inv g := by ext t; rfl

@[simp, grind =]
theorem torusLinearEquiv_apply (n : ℕ) (f : ElementarySchwartzMap (.torus n))
    (t : UnitAddTorus (Fin n)) :
    (torusLinearEquiv n f : UnitAddTorus (Fin n) → ℂ) t = f (0, t, 0) := rfl

@[simp, grind =]
theorem torusLinearEquiv_symm_apply (n : ℕ) (g : TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (a : ElementaryAbelianGroup (.torus n)) :
    (torusLinearEquiv n).symm g a = g.1 a.2.1 := rfl

/-- Canonical nonzero Schwartz function on `ElementaryAbelianGroup sig`: supported on the zero
discrete coset `d = 0`, constant `1` on the torus factor, and equal to the standard Gaussian
`x ↦ exp (-‖x‖²)` on the Euclidean factor. -/
def baseElem (sig : ElementaryLieSignature) : ElementarySchwartzMap sig := by
  classical
  let g : 𝓢(EuclideanSpace ℝ (Fin sig.realDim), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin sig.realDim)) (b := 1) (by norm_num)
  refine
    { toFun := fun a ↦ if a.2.2 = 0 then g a.1 else 0
      smooth' := fun d ↦ ?_
      decay' := fun k j ↦ ?_ }
  · by_cases hd : d = 0
    · subst hd
      let fstCLM : ConnectedCover sig →L[ℝ] EuclideanSpace ℝ (Fin sig.realDim) :=
        ContinuousLinearMap.fst ℝ _ _
      have hcomp :
          (fun w : ConnectedCover sig ↦
            if (coverSlice sig 0 w).2.2 = 0 then g (coverSlice sig 0 w).1 else 0) =
          (⇑g) ∘ fstCLM := funext fun w ↦ by simp [fstCLM]
      exact hcomp ▸ (g.smooth ⊤).comp fstCLM.contDiff
    · simpa [hd] using
        (contDiff_const : ContDiff ℝ ∞ fun _ : ConnectedCover sig ↦ (0 : ℂ))
  · refine ⟨2 ^ k * (Finset.Iic (k, j)).sup
        (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) g, fun d w ↦ ?_⟩
    by_cases hd : d = 0
    · subst hd
      let fstCLM : ConnectedCover sig →L[ℝ] EuclideanSpace ℝ (Fin sig.realDim) :=
        ContinuousLinearMap.fst ℝ _ _
      have hfst_norm : ‖fstCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
          rw [one_mul]; exact le_max_left ‖u.1‖ ‖u.2‖
      have hcomp :
          (fun u : ConnectedCover sig ↦
            if (coverSlice sig 0 u).2.2 = 0 then g (coverSlice sig 0 u).1 else 0) =
          (⇑g) ∘ fstCLM := funext fun u ↦ by simp [fstCLM]
      rw [hcomp, fstCLM.iteratedFDeriv_comp_right (g.smooth ⊤) w (mod_cast le_top)]
      have hnorm :
          ‖(iteratedFDeriv ℝ j (⇑g) w.1).compContinuousLinearMap (fun _ ↦ fstCLM)‖ ≤
            ‖iteratedFDeriv ℝ j (⇑g) w.1‖ := by
        calc _ ≤ ‖iteratedFDeriv ℝ j (⇑g) w.1‖ * ∏ _i : Fin j, ‖fstCLM‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖iteratedFDeriv ℝ j (⇑g) w.1‖ * ∏ _i : Fin j, (1 : ℝ) := by gcongr
          _ = ‖iteratedFDeriv ℝ j (⇑g) w.1‖ := by simp
      have hwt : (1 + ‖w.1‖ + ‖(0 : DiscreteFactor sig).1‖) ^ k = (1 + ‖w.1‖) ^ k := by simp
      rw [hwt]
      exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans
        (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, j)) le_rfl le_rfl g w.1)
    · have hzero :
          (fun u : ConnectedCover sig ↦
            if (coverSlice sig d u).2.2 = 0 then g (coverSlice sig d u).1 else 0) =
          fun _ ↦ (0 : ℂ) := funext fun u ↦ by simp [hd]
      rw [hzero]
      have h0 : iteratedFDeriv ℝ j (fun _ : ConnectedCover sig ↦ (0 : ℂ)) w = 0 := by simp
      rw [h0, norm_zero, mul_zero]; positivity

/-- The canonical witness `baseElem sig` evaluates to `1` at `0`. -/
@[simp, grind =]
theorem baseElem_zero (sig : ElementaryLieSignature) : baseElem sig 0 = 1 := by
  classical
  simp [baseElem, SchwartzMap.gaussian_apply]

/-- `ElementarySchwartzMap sig` is nontrivial for every signature `sig`. -/
instance instNontrivial (sig : ElementaryLieSignature) : Nontrivial (ElementarySchwartzMap sig) :=
  ⟨⟨baseElem sig, 0, fun h ↦ by
    have h0 := congrArg (fun f : ElementarySchwartzMap sig ↦ f 0) h
    simp at h0⟩⟩

end Bridges

/-! ### Continuity of translation on `ElementarySchwartzMap sig` -/

section Translation

private lemma coverSlice_sub_eq (sig : ElementaryLieSignature) (a : ElementaryAbelianGroup sig) :
    ∃ w₀ : ConnectedCover sig, w₀.1 = a.1 ∧
      ∀ (d : DiscreteFactor sig) (w : ConnectedCover sig),
        coverSlice sig d w - a = coverSlice sig (d - a.2.2) (w - w₀) := by
  obtain ⟨y₀, hy₀⟩ := exists_coverSlice_eq sig a
  refine ⟨(a.1, y₀), rfl, fun d w ↦ ?_⟩
  ext i
  · rfl
  · have hty : (y₀ i : UnitAddCircle) = a.2.1 i := by
      simpa using congrArg (fun p : ElementaryAbelianGroup sig ↦ p.2.1 i) hy₀
    change (w.2 i : UnitAddCircle) - a.2.1 i = ((w.2 i - y₀ i : ℝ) : UnitAddCircle)
    rw [← hty, QuotientAddGroup.mk_sub]
  · rfl
  · rfl

private lemma translate_pointwise_bound {sig : ElementaryLieSignature}
    (a : ElementaryAbelianGroup sig) (f : ElementarySchwartzMap sig) (k j : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (haB : polyScale a ≤ B)
    (d : DiscreteFactor sig) (w : ConnectedCover sig) :
    (1 + ‖w.1‖ + ‖d.1‖) ^ k *
      ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u - a)) w‖ ≤
      (1 + B) ^ k * seminorm sig k j f := by
  obtain ⟨w₀, hw₀, hslice⟩ := coverSlice_sub_eq sig a
  have heq : (fun u : ConnectedCover sig ↦ f (coverSlice sig d u - a)) =
      fun u ↦ f (coverSlice sig (d - a.2.2) (u - w₀)) := funext fun u ↦ by rw [hslice d u]
  rw [heq, iteratedFDeriv_comp_sub (f := fun u ↦ f (coverSlice sig (d - a.2.2) u)) j w₀ w]
  have hx : ‖w.1‖ ≤ ‖(w - w₀).1‖ + ‖a.1‖ := by
    rw [← hw₀]; simpa [sub_add_cancel] using norm_add_le (w.1 - w₀.1) w₀.1
  have hd : ‖d.1‖ ≤ ‖(d - a.2.2).1‖ + ‖a.2.2.1‖ := by
    simpa [sub_add_cancel] using norm_add_le (d.1 - a.2.2.1) a.2.2.1
  have hpeetre : 1 + ‖w.1‖ + ‖d.1‖ ≤ (1 + B) * (1 + ‖(w - w₀).1‖ + ‖(d - a.2.2).1‖) := by
    have hnonneg : 0 ≤ B * (‖(w - w₀).1‖ + ‖(d - a.2.2).1‖) := mul_nonneg hB (by positivity)
    rw [polyScale_def] at haB
    linarith
  calc (1 + ‖w.1‖ + ‖d.1‖) ^ k *
          ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig (d - a.2.2) u)) (w - w₀)‖
      ≤ ((1 + B) * (1 + ‖(w - w₀).1‖ + ‖(d - a.2.2).1‖)) ^ k *
          ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig (d - a.2.2) u)) (w - w₀)‖ := by gcongr
    _ = (1 + B) ^ k * ((1 + ‖(w - w₀).1‖ + ‖(d - a.2.2).1‖) ^ k *
          ‖iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig (d - a.2.2) u)) (w - w₀)‖) := by
        rw [mul_pow]; ring
    _ ≤ (1 + B) ^ k * seminorm sig k j f :=
        mul_le_mul_of_nonneg_left (le_seminorm sig k j f (d - a.2.2) (w - w₀))
          (pow_nonneg (add_nonneg zero_le_one hB) k)

/-- Translation by `a : ElementaryAbelianGroup sig` as a continuous `ℂ`-linear operator
`f ↦ (b ↦ f (b - a))` on `ElementarySchwartzMap sig`. -/
def translateCLM {sig : ElementaryLieSignature} (a : ElementaryAbelianGroup sig) :
    ElementarySchwartzMap sig →L[ℂ] ElementarySchwartzMap sig where
  toFun f :=
    { toFun := fun b ↦ f (b - a)
      smooth' := fun d ↦ by
        obtain ⟨w₀, -, hslice⟩ := coverSlice_sub_eq sig a
        have heq : (fun u : ConnectedCover sig ↦ f (coverSlice sig d u - a)) =
            fun u ↦ f (coverSlice sig (d - a.2.2) (u - w₀)) := funext fun u ↦ by rw [hslice d u]
        rw [heq]; exact (f.smooth (d - a.2.2)).comp (contDiff_id.sub contDiff_const)
      decay' := fun k j ↦
        ⟨(1 + polyScale a) ^ k * seminorm sig k j f, by
          intro d w; exact translate_pointwise_bound a f k j (polyScale_nonneg a) le_rfl d w⟩ }
  map_add' _ _ := by ext b; rfl
  map_smul' _ _ := by ext b; rfl
  cont := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms sig) (withSeminorms sig)
      ({ toFun := fun f ↦
          { toFun := fun b ↦ f (b - a)
            smooth' := fun d ↦ by
              obtain ⟨w₀, -, hslice⟩ := coverSlice_sub_eq sig a
              have heq : (fun u : ConnectedCover sig ↦ f (coverSlice sig d u - a)) =
                  fun u ↦ f (coverSlice sig (d - a.2.2) (u - w₀)) :=
                funext fun u ↦ by rw [hslice d u]
              rw [heq]; exact (f.smooth (d - a.2.2)).comp (contDiff_id.sub contDiff_const)
            decay' := fun k j ↦
              ⟨(1 + polyScale a) ^ k * seminorm sig k j f,
                translate_pointwise_bound a f k j (polyScale_nonneg a) le_rfl⟩ }
         map_add' := fun _ _ ↦ by ext b; rfl
         map_smul' := fun _ _ ↦ by ext b; rfl } :
        ElementarySchwartzMap sig →ₗ[ℂ] ElementarySchwartzMap sig)
      fun ⟨k, j⟩ ↦ ⟨{(k, j)}, ⟨(1 + polyScale a) ^ k,
        pow_nonneg (add_nonneg zero_le_one (polyScale_nonneg a)) k⟩, fun f ↦ by
        simp only [Seminorm.comp_apply, Finset.sup_singleton, seminormFamily_apply]
        exact seminorm_le_bound sig k j _
          (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (polyScale_nonneg a)) k)
            (apply_nonneg _ _))
          (translate_pointwise_bound a f k j (polyScale_nonneg a) le_rfl)⟩

@[simp, grind =]
theorem translateCLM_apply {sig : ElementaryLieSignature} (a : ElementaryAbelianGroup sig)
    (f : ElementarySchwartzMap sig) (b : ElementaryAbelianGroup sig) :
    translateCLM a f b = f (b - a) := rfl

@[simp]
theorem translateCLM_zero (sig : ElementaryLieSignature) :
    translateCLM (0 : ElementaryAbelianGroup sig) = ContinuousLinearMap.id ℂ _ := by
  ext f b
  exact congrArg f (sub_zero b)

/-- Translation on `ElementarySchwartzMap sig` is an additive group representation. -/
theorem translateCLM_add {sig : ElementaryLieSignature} (a b : ElementaryAbelianGroup sig) :
    translateCLM (a + b) = (translateCLM a).comp (translateCLM b) := by
  ext f c
  exact congrArg f (sub_add_eq_sub_sub c a b)

/-- Quantitative Peetre-type seminorm bound for translation on `ElementarySchwartzMap sig`:
whenever `polyScale a ≤ B`,
`seminorm sig k j (translateCLM a f) ≤ (1 + B) ^ k * seminorm sig k j f`. -/
theorem seminorm_translateCLM_le {sig : ElementaryLieSignature} (a : ElementaryAbelianGroup sig)
    (f : ElementarySchwartzMap sig) (k j : ℕ) {B : ℝ} (haB : polyScale a ≤ B) :
    seminorm sig k j (translateCLM a f) ≤ (1 + B) ^ k * seminorm sig k j f :=
  have hB : 0 ≤ B := (polyScale_nonneg a).trans haB
  seminorm_le_bound sig k j _
    (mul_nonneg (pow_nonneg (add_nonneg zero_le_one hB) k) (apply_nonneg _ _))
    (translate_pointwise_bound a f k j hB haB)

private lemma coverProj_image_ball_mem_nhds_zero (sig : ElementaryLieSignature) {δ : ℝ}
    (hδ : 0 < δ) :
    coverProj sig '' Metric.ball (0 : ConnectedCover sig) δ ∈
      𝓝 (0 : ElementaryAbelianGroup sig) := by
  let U_torus : Set (UnitAddTorus (Fin sig.torusDim)) :=
    (fun y : EuclideanSpace ℝ (Fin sig.torusDim) ↦
      (fun i : Fin sig.torusDim ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin sig.torusDim))) ''
      Metric.ball 0 δ
  have hU_open : IsOpen U_torus :=
    (isOpenQuotientMap_torusCover sig.torusDim).isOpenMap _ Metric.isOpen_ball
  have hU_zero : (0 : UnitAddTorus (Fin sig.torusDim)) ∈ U_torus :=
    ⟨0, Metric.mem_ball_self hδ, by ext i; simp⟩
  have hW_mem :
      (Metric.ball (0 : EuclideanSpace ℝ (Fin sig.realDim)) δ ×ˢ
        (U_torus ×ˢ ({(0 : DiscreteFactor sig)} : Set (DiscreteFactor sig)))) ∈
      𝓝 (0 : ElementaryAbelianGroup sig) :=
    (Metric.isOpen_ball.prod (hU_open.prod (isOpen_discrete _))).mem_nhds
      ⟨Metric.mem_ball_self hδ, hU_zero, rfl⟩
  refine Filter.mem_of_superset hW_mem ?_
  rintro ⟨x, t, d⟩ ⟨hx, ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨(x, y), ?_, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hx hy ⊢
  exact max_lt hx hy

/-- Orbit continuity at `0` for translation on `ElementarySchwartzMap sig`: `a ↦ translateCLM a f`
tends to `f` as `a → 0`. -/
theorem tendsto_translateCLM_nhds_zero {sig : ElementaryLieSignature}
    (f : ElementarySchwartzMap sig) :
    Tendsto (fun a : ElementaryAbelianGroup sig ↦ translateCLM a f) (𝓝 0) (𝓝 f) := by
  rw [(withSeminorms sig).tendsto_nhds]
  intro ⟨k, j⟩ ε hε
  let C₁ : ℝ := seminorm sig (k + 1) j f
  let D : ℝ := seminorm sig 0 (j + 1) f
  let R : ℝ := max 2 (2 * ((2 ^ (k + 1) + 1) * C₁ + 1) / ε)
  have hD : 0 ≤ D := apply_nonneg _ _
  have hR_pos : 0 < R := lt_of_lt_of_le two_pos (le_max_left _ _)
  let δ : ℝ := min 1 ((ε / 2) / (R ^ k * D + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [coverProj_image_ball_mem_nhds_zero sig hδ_pos] with a ha
  obtain ⟨w₀, hw₀_ball, rfl⟩ := ha
  rw [Metric.mem_ball, dist_zero_right] at hw₀_ball
  have hw₀_fst_le1 : ‖w₀.1‖ ≤ 1 :=
    (le_max_left ‖w₀.1‖ ‖w₀.2‖).trans (hw₀_ball.le.trans (min_le_left _ _))
  have hbound : seminorm sig k j (translateCLM (coverProj sig w₀) f - f) ≤ ε / 2 := by
    refine seminorm_le_bound sig k j _ (by linarith) fun d w ↦ ?_
    have hslice_sub : ∀ u : ConnectedCover sig,
        coverSlice sig d u - coverProj sig w₀ = coverSlice sig d (u - w₀) := fun u ↦ by
      ext i
      · rfl
      · change (u.2 i : UnitAddCircle) - (w₀.2 i : UnitAddCircle) =
          ((u.2 i - w₀.2 i : ℝ) : UnitAddCircle)
        rw [QuotientAddGroup.mk_sub]
      · simp
      · simp
    have hsub_deriv :
        iteratedFDeriv ℝ j
            (fun u ↦ (translateCLM (coverProj sig w₀) f - f) (coverSlice sig d u)) w =
          iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) (w - w₀) -
            iteratedFDeriv ℝ j (fun u ↦ f (coverSlice sig d u)) w := by
      have h1 : ContDiffAt ℝ j
          (fun u ↦ (translateCLM (coverProj sig w₀) f) (coverSlice sig d u)) w :=
        ((translateCLM (coverProj sig w₀) f).smooth d).contDiffAt.of_le (mod_cast le_top)
      have h2 : ContDiffAt ℝ j (fun u ↦ f (coverSlice sig d u)) w :=
        (f.smooth d).contDiffAt.of_le (mod_cast le_top)
      change iteratedFDeriv ℝ j
          ((fun u ↦ (translateCLM (coverProj sig w₀) f) (coverSlice sig d u)) -
            (fun u ↦ f (coverSlice sig d u))) w = _
      rw [iteratedFDeriv_sub_apply h1 h2]
      have hshift :
          (fun u ↦ (translateCLM (coverProj sig w₀) f) (coverSlice sig d u)) =
            fun u ↦ f (coverSlice sig d (u - w₀)) := funext fun u ↦ by
        rw [translateCLM_apply, hslice_sub u]
      rw [hshift, iteratedFDeriv_comp_sub (f := fun u ↦ f (coverSlice sig d u)) j w₀ w]
    rw [hsub_deriv]
    refine weighted_sub_le_half_eps (f.smooth d) hD hε (by positivity)
      hw₀_ball (fun _ ↦ ?_) (le_seminorm sig (k + 1) j f d (w - w₀))
      (le_seminorm sig (k + 1) j f d w) fun z ↦ by
        simpa [pow_zero, one_mul] using le_seminorm sig 0 (j + 1) f d z
    have htri : ‖w.1‖ ≤ ‖(w - w₀).1‖ + ‖w₀.1‖ := by
      simpa [sub_add_cancel] using norm_add_le (w.1 - w₀.1) w₀.1
    linarith [norm_nonneg (w - w₀).1, norm_nonneg d.1]
  exact hbound.trans_lt (half_lt_self hε)

/-- Joint continuity of the translation action `(a, f) ↦ translateCLM a f` on
`ElementaryAbelianGroup sig × ElementarySchwartzMap sig`. -/
theorem continuous_translate (sig : ElementaryLieSignature) :
    Continuous (fun p : ElementaryAbelianGroup sig × ElementarySchwartzMap sig ↦
      translateCLM p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, f₀⟩
  rw [ContinuousAt, (withSeminorms sig).tendsto_nhds]
  intro ⟨k, j⟩ ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let f₁ : ElementarySchwartzMap sig := translateCLM a₀ f₀
  have hsub_tendsto :
      Tendsto (fun p : ElementaryAbelianGroup sig × ElementarySchwartzMap sig ↦ p.1 - a₀)
        (𝓝 (a₀, f₀)) (𝓝 0) := by
    have h : Continuous (fun p : ElementaryAbelianGroup sig × ElementarySchwartzMap sig ↦
        p.1 - a₀) := continuous_fst.sub continuous_const
    simpa [sub_self] using h.tendsto (a₀, f₀)
  have horb : ∀ᶠ p : ElementaryAbelianGroup sig × ElementarySchwartzMap sig in 𝓝 (a₀, f₀),
      seminorm sig k j (translateCLM (p.1 - a₀) f₁ - f₁) < ε / 2 :=
    ((withSeminorms sig).tendsto_nhds _ _).mp
      ((tendsto_translateCLM_nhds_zero f₁).comp hsub_tendsto) (k, j) (ε / 2) hε2
  have hpoly_cont : Continuous (fun a : ElementaryAbelianGroup sig ↦ polyScale a) := by
    change Continuous fun a : ElementaryAbelianGroup sig ↦ ‖a.1‖ + ‖a.2.2.1‖
    exact (continuous_norm.comp continuous_fst).add
      ((continuous_of_discreteTopology (f := fun d : DiscreteFactor sig ↦ ‖d.1‖)).comp
        (continuous_snd.comp continuous_snd))
  have hball : ∀ᶠ p : ElementaryAbelianGroup sig × ElementarySchwartzMap sig in 𝓝 (a₀, f₀),
      polyScale p.1 ≤ polyScale a₀ + 1 :=
    ((hpoly_cont.comp continuous_fst).tendsto (a₀, f₀)).eventually
      (Iic_mem_nhds (lt_add_one (polyScale a₀)))
  let B : ℝ := polyScale a₀ + 1
  have hsmall : ∀ᶠ p : ElementaryAbelianGroup sig × ElementarySchwartzMap sig in 𝓝 (a₀, f₀),
      (1 + B) ^ k * seminorm sig k j (p.2 - f₀) < ε / 2 := by
    have hsem : Continuous (fun p : ElementaryAbelianGroup sig × ElementarySchwartzMap sig ↦
        seminorm sig k j (p.2 - f₀)) :=
      ((withSeminorms sig).continuous_seminorm (k, j)).comp
        (continuous_snd.sub continuous_const)
    have hlim :
        Tendsto (fun p : ElementaryAbelianGroup sig × ElementarySchwartzMap sig ↦
          (1 + B) ^ k * seminorm sig k j (p.2 - f₀)) (𝓝 (a₀, f₀)) (𝓝 0) := by
      simpa [sub_self, map_zero, mul_zero] using (hsem.tendsto (a₀, f₀)).const_mul ((1 + B) ^ k)
    exact hlim.eventually (Iio_mem_nhds hε2)
  filter_upwards [horb, hball, hsmall] with p hp_orb hp_ball hp_small
  have hdecomp :
      translateCLM p.1 p.2 - translateCLM a₀ f₀ =
        translateCLM p.1 (p.2 - f₀) + (translateCLM (p.1 - a₀) f₁ - f₁) := by
    have hcomp : translateCLM (p.1 - a₀) f₁ = translateCLM p.1 f₀ := by
      dsimp only [f₁]
      change ((translateCLM (p.1 - a₀)).comp (translateCLM a₀)) f₀ = _
      rw [← translateCLM_add, sub_add_cancel]
    rw [hcomp, map_sub]; dsimp only [f₁]; abel
  rw [hdecomp]
  have hfirst : seminorm sig k j (translateCLM p.1 (p.2 - f₀)) < ε / 2 :=
    (seminorm_translateCLM_le p.1 (p.2 - f₀) k j hp_ball).trans_lt hp_small
  calc seminorm sig k j (translateCLM p.1 (p.2 - f₀) + (translateCLM (p.1 - a₀) f₁ - f₁))
      ≤ seminorm sig k j (translateCLM p.1 (p.2 - f₀)) +
          seminorm sig k j (translateCLM (p.1 - a₀) f₁ - f₁) :=
        map_add_le_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfirst hp_orb
    _ = ε := add_halves ε

end Translation

end ElementarySchwartzMap

end SchwartzBruhat

end
