module

public import PaperLib.MeasureTheory.Integral.IntegralGeometry.ChordFrame
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import PaperLib.MeasureTheory.Integral.IntegralGeometry.Kernels
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Planar Two-Point Blaschke--Petkantschin Change of Variables and Disk Chord Formula

Canonical open chord parameter domain `PaperLib.MeasureTheory.planarChordParamDomain` and
relative-lever-arm weighted Borel measure `PaperLib.MeasureTheory.planarChordMeasure` on
$\mathbb{R}^4$; the planar two-point Blaschke--Petkantschin change of variables for nonnegative
Borel/almost-everywhere measurable functions and Banach-space-valued Bochner-integrable functions,
together with the pushforward identity $(\Phi|_U)_* \nu = \lambda_4$; and the closed-ball
Blaschke--Petkantschin decoupling formula on $\overline{B}(0, R) \times \overline{B}(0, R)$
recovering the squared disk area $(\pi R^2)^2$.

## Main definitions

- `PaperLib.MeasureTheory.planarChordParamDomain`,
  `PaperLib.MeasureTheory.planarChordMeasure`: canonical open chord parameter domain
  $(0, \infty) \times (0, 2\pi) \times \mathbb{R} \times \mathbb{R}$ and weighted measure
  $\mathrm{d}\nu = |t_1 - t_2|\,\mathrm{d}\lambda_4|_U$.

## Main results

- `PaperLib.MeasureTheory.lintegral_planar_blaschke_petkantschin`,
  `PaperLib.MeasureTheory.lintegral_planar_blaschke_petkantschin_aemeasurable`,
  `PaperLib.MeasureTheory.lintegral_planarChordMeasure`,
  `PaperLib.MeasureTheory.map_planarChordMapTuple_planarChordMeasure`,
  `PaperLib.MeasureTheory.measurePreserving_planarChordMapTuple`: nonnegative Borel and
  `volume`-a.e. measurable planar two-point Blaschke--Petkantschin formulas and exact pushforward
  measure identity.
- `PaperLib.MeasureTheory.integrableOn_planar_blaschke_petkantschin_iff`,
  `PaperLib.MeasureTheory.integral_planar_blaschke_petkantschin`: Banach-space Bochner
  integrability equivalence and iterated Blaschke--Petkantschin integral identity.
- `PaperLib.MeasureTheory.setLIntegral_closedBall_prod_blaschke_petkantschin`,
  `PaperLib.MeasureTheory.setLIntegral_closedBall_prod_blaschke_petkantschin_aemeasurable`,
  `PaperLib.MeasureTheory.setIntegral_closedBall_prod_blaschke_petkantschin`,
  `PaperLib.MeasureTheory.volume_closedBall_prod_closedBall_fin_two`: closed-ball
  Blaschke--Petkantschin decoupling formulas and squared disk area $(\pi R^2)^2$.

## References

- L. A. Santaló, *Integral Geometry and Geometric Probability*, 2nd ed., Cambridge Mathematical
  Library, Cambridge University Press, 2004, `doi:10.1017/cbo9780511617331`.
- R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Probability and Its Applications,
  Springer-Verlag, 2008, `doi:10.1007/978-3-540-78859-1`.
-/

public section

section BlaschkePetkantschinSection

open MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-! ### Chord Parameter Domain and Blaschke--Petkantschin Weighted Measure -/

/-- Canonical open chord parameter domain
$U = (0, \infty) \times (0, 2\pi) \times \mathbb{R} \times \mathbb{R} \subseteq \mathbb{R}^4$. -/
noncomputable def planarChordParamDomain : Set (ℝ × ℝ × ℝ × ℝ) :=
  Set.Ioi 0 ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ (Set.univ ×ˢ Set.univ))

lemma planarChordParamDomain_def :
    planarChordParamDomain =
      Set.Ioi 0 ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ (Set.univ ×ˢ Set.univ)) := by
  unfold planarChordParamDomain; rfl

/-- Membership in `planarChordParamDomain` holds iff `0 < ρ` and `γ ∈ (0, 2π)`. -/
@[simp, grind =] theorem mem_planarChordParamDomain_iff (q : ℝ × ℝ × ℝ × ℝ) :
    q ∈ planarChordParamDomain ↔ 0 < q.1 ∧ q.2.1 ∈ Set.Ioo 0 (2 * Real.pi) := by
  simp [planarChordParamDomain_def]

/-- `planarChordParamDomain` is an open subset of `ℝ⁴`. -/
theorem isOpen_planarChordParamDomain : IsOpen planarChordParamDomain :=
  isOpen_Ioi.prod (isOpen_Ioo.prod (isOpen_univ.prod isOpen_univ))

/-- `planarChordParamDomain` is Borel measurable in `ℝ⁴`. -/
@[measurability] theorem measurableSet_planarChordParamDomain :
    MeasurableSet planarChordParamDomain :=
  isOpen_planarChordParamDomain.measurableSet

/-- Blaschke--Petkantschin weighted Borel measure $\nu$ on $\mathbb{R}^4$ with density
$(\rho, \gamma, t_1, t_2) \mapsto |t_1 - t_2|$ relative to four-dimensional Lebesgue measure
restricted to `planarChordParamDomain`. -/
noncomputable def planarChordMeasure : Measure (ℝ × ℝ × ℝ × ℝ) :=
  (volume.restrict planarChordParamDomain).withDensity
    (fun q ↦ ENNReal.ofReal |q.2.2.1 - q.2.2.2|)

lemma planarChordMeasure_def :
    planarChordMeasure =
      (volume.restrict planarChordParamDomain).withDensity
        (fun q ↦ ENNReal.ofReal |q.2.2.1 - q.2.2.2|) := by
  unfold planarChordMeasure; rfl

/-- `planarChordMeasure` is $\sigma$-finite. -/
instance instSigmaFinitePlanarChordMeasure : SigmaFinite planarChordMeasure := by
  rw [planarChordMeasure_def]
  infer_instance

private lemma measurable_chordLeverDensity :
    Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ ENNReal.ofReal |q.2.2.1 - q.2.2.2| := by
  fun_prop

/-- Evaluation of `planarChordMeasure` on a measurable set `s ⊆ ℝ⁴`. -/
theorem planarChordMeasure_apply {s : Set (ℝ × ℝ × ℝ × ℝ)} (hs : MeasurableSet s) :
    planarChordMeasure s =
      ∫⁻ q in planarChordParamDomain ∩ s, ENNReal.ofReal |q.2.2.1 - q.2.2.2| := by
  rw [planarChordMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs, Set.inter_comm]

/-- Lebesgue integration against `planarChordMeasure` equals the $|t_1 - t_2|$-weighted set
Lebesgue integral over `planarChordParamDomain`. -/
theorem lintegral_planarChordMeasure_eq_setLIntegral (g : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q, g q ∂planarChordMeasure =
      ∫⁻ q in planarChordParamDomain, ENNReal.ofReal |q.2.2.1 - q.2.2.2| * g q := by
  rw [planarChordMeasure_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_chordLeverDensity
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- Iterated Tonelli expansion of the Lebesgue integral against `planarChordMeasure` for any Borel
measurable integrand `g : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞`. -/
theorem lintegral_planarChordMeasure {g : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂planarChordMeasure =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
        ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ENNReal.ofReal |t₁ - t₂| * g (ρ, γ, t₁, t₂) := by
  let h : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal |q.2.2.1 - q.2.2.2| * g q
  have hh : Measurable h := measurable_chordLeverDensity.mul hg
  rw [lintegral_planarChordMeasure_eq_setLIntegral, planarChordParamDomain_def]
  change ∫⁻ q in Set.Ioi 0 ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ (Set.univ ×ˢ Set.univ)), h q = _
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ × ℝ), setLIntegral_prod h hh.aemeasurable.restrict]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
  have hh₁ : Measurable fun r₁ : ℝ × ℝ × ℝ ↦ h (ρ, r₁) :=
    hh.comp (continuous_const.prodMk continuous_id).measurable
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), setLIntegral_prod _ hh₁.aemeasurable.restrict]
  refine setLIntegral_congr_fun measurableSet_Ioo fun γ _ ↦ ?_
  have hh₂ : Measurable fun r₂ : ℝ × ℝ ↦ h (ρ, γ, r₂) :=
    hh₁.comp (continuous_const.prodMk continuous_id).measurable
  rw [Set.univ_prod_univ, Measure.restrict_univ, Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ hh₂.aemeasurable]

/-- Iterated Tonelli expansion of the Lebesgue integral against `planarChordMeasure` for any
integrand `g` almost everywhere measurable on `planarChordParamDomain`. -/
theorem lintegral_planarChordMeasure_aemeasurable {g : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict planarChordParamDomain)) :
    ∫⁻ q, g q ∂planarChordMeasure =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
        ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ENNReal.ofReal |t₁ - t₂| * g (ρ, γ, t₁, t₂) := by
  let g₀ := hg.mk g
  have hae : (fun q : ℝ × ℝ × ℝ × ℝ ↦ ENNReal.ofReal |q.2.2.1 - q.2.2.2| * g q) =ᵐ[
      volume.restrict planarChordParamDomain]
      fun q ↦ ENNReal.ofReal |q.2.2.1 - q.2.2.2| * g₀ q :=
    hg.ae_eq_mk.mono fun _ hq ↦ by dsimp only; rw [hq]
  have hlhs : ∫⁻ q, g q ∂planarChordMeasure = ∫⁻ q, g₀ q ∂planarChordMeasure := by
    rw [lintegral_planarChordMeasure_eq_setLIntegral, lintegral_planarChordMeasure_eq_setLIntegral]
    exact lintegral_congr_ae hae
  rw [hlhs, lintegral_planarChordMeasure hg.measurable_mk]
  rw [planarChordParamDomain_def, Measure.volume_eq_prod ℝ (ℝ × ℝ × ℝ),
    ← Measure.prod_restrict] at hae
  refine lintegral_congr_ae ((Measure.ae_ae_of_ae_prod hae).mono fun ρ hρ ↦ ?_)
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.prod_restrict] at hρ
  refine lintegral_congr_ae ((Measure.ae_ae_of_ae_prod hρ).mono fun γ hγ ↦ ?_)
  rw [Set.univ_prod_univ, Measure.restrict_univ, Measure.volume_eq_prod ℝ ℝ] at hγ
  exact (lintegral_congr_ae
    ((Measure.ae_ae_of_ae_prod hγ).mono fun t₁ ht₁ ↦ lintegral_congr_ae ht₁)).symm

/-! ### Nonnegative Borel Blaschke--Petkantschin Formula and Pushforward Measure -/

private lemma planarChordFrame_pair_eq_planarChordMap (ρ γ t₁ t₂ : ℝ) :
    (planarChordFrame γ (ρ, t₁), planarChordFrame γ (ρ, t₂)) = planarChordMap ρ γ t₁ t₂ :=
  Prod.ext (planarChordMap_fst ρ γ t₁ t₂).symm (planarChordMap_snd ρ γ t₁ t₂).symm

private lemma continuous_planarChordMap_uncurry :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ planarChordMap q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ ↦ planarChordMap q.1 q.2.1 q.2.2.1 q.2.2.2) =
      planarChordMapTuple :=
    funext fun ⟨_, _, _, _⟩ ↦ (planarChordMapTuple_mk _ _ _ _).symm
  rw [heq]
  exact continuous_planarChordMapTuple

private lemma lintegral_abs_sub_mul_eq_add_Ioi (t₁ : ℝ) (φ : ℝ → ℝ≥0∞) :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * φ (t₁ + r)) +
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * φ (t₁ - r)) =
      ∫⁻ t₂ : ℝ, ENNReal.ofReal |t₁ - t₂| * φ t₂ := by
  let ψ : ℝ → ℝ≥0∞ := fun t₂ ↦ ENNReal.ofReal |t₁ - t₂| * φ t₂
  have hpos : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * φ (t₁ + r) =
      ∫⁻ t₂ in Set.Ioi t₁, ψ t₂ := by
    have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * φ (t₁ + r) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ψ (t₁ + r) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      dsimp only [ψ]
      rw [show t₁ - (t₁ + r) = -r by ring, abs_neg, abs_of_pos hr]
    have himg : (t₁ + ·) '' Set.Ioi (0 : ℝ) = Set.Ioi t₁ := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨r, hr, h⟩ ↦ by linarith, fun hu ↦ ⟨u - t₁, sub_pos.mpr hu, add_sub_cancel _ _⟩⟩
    rw [hcongr, (measurePreserving_add_left volume t₁).setLIntegral_comp_emb
      (measurableEmbedding_addLeft t₁) ψ (Set.Ioi 0), himg]
  have hneg : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * φ (t₁ - r) =
      ∫⁻ t₂ in Set.Iio t₁, ψ t₂ := by
    have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * φ (t₁ - r) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ψ (t₁ - r) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      dsimp only [ψ]
      rw [show t₁ - (t₁ - r) = r by ring, abs_of_pos hr]
    have himg : (t₁ - ·) '' Set.Ioi (0 : ℝ) = Set.Iio t₁ := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨r, hr, h⟩ ↦ by linarith, fun hu ↦ ⟨t₁ - u, sub_pos.mpr hu, sub_sub_cancel _ _⟩⟩
    rw [hcongr, (Measure.measurePreserving_sub_left volume t₁).setLIntegral_comp_emb
      (measurableEmbedding_subLeft t₁) ψ (Set.Ioi 0), himg]
  rw [hpos, hneg, setLIntegral_congr Iio_ae_eq_Iic, ← Set.compl_Ioi,
    lintegral_add_compl ψ measurableSet_Ioi]

private lemma setLIntegral_Iio_planarChordMap_eq_Ioi
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ρ in Set.Iio (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
      ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * f (planarChordMap ρ γ t₁ (t₁ + r))) =
    ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
      ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * f (planarChordMap ρ γ t₁ (t₁ - r)) := by
  let G : ℝ → ℝ≥0∞ := fun ρ ↦ ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
    ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r * f (planarChordMap ρ γ t₁ (t₁ + r))
  have himg_neg : Neg.neg '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by simp
  have hrefl_rho : ∫⁻ ρ in Set.Iio (0 : ℝ), G ρ = ∫⁻ ρ in Set.Ioi (0 : ℝ), G (-ρ) := by
    rw [← himg_neg, ← (Measure.measurePreserving_neg volume).setLIntegral_comp_emb
      measurableEmbedding_neg G (Set.Ioi 0)]
  change ∫⁻ ρ in Set.Iio (0 : ℝ), G ρ = _
  rw [hrefl_rho]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
  let hγ : ℝ → ℝ≥0∞ := fun γ ↦ ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ),
    ENNReal.ofReal r * f (planarChordMap ρ γ (-t₁) (-(t₁ + r)))
  have hhγ_shift : G (-ρ) = ∫⁻ γ in Set.Ioo 0 (2 * Real.pi), hγ (γ + Real.pi) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun γ _ ↦ ?_
    congr 1; ext t₁; congr 1; ext r
    rw [planarChordMap_neg_rho]
  have hhγ_meas : Measurable hγ := by
    have hm_in : Measurable (Function.uncurry fun (p : ℝ × ℝ) (r : ℝ) ↦
        ENNReal.ofReal r * f (planarChordMap ρ p.1 (-p.2) (-(p.2 + r)))) :=
      (ENNReal.measurable_ofReal.comp continuous_snd.measurable).mul
        (hf.comp (continuous_planarChordMap_uncurry.comp
          (continuous_const.prodMk ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).neg.prodMk
              ((continuous_snd.comp continuous_fst).add continuous_snd).neg)))).measurable)
    have hm_mid : Measurable (Function.uncurry fun (γ : ℝ) (t₁ : ℝ) ↦
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal r * f (planarChordMap ρ γ (-t₁) (-(t₁ + r)))) :=
      hm_in.lintegral_prod_right
    exact hm_mid.lintegral_prod_right
  have hhγ_per : Function.Periodic hγ (2 * Real.pi) := fun γ ↦ by
    dsimp only [hγ]
    congr 1; ext t₁; congr 1; ext r
    rw [planarChordMap_add_two_pi]
  rw [hhγ_shift, setLIntegral_Ioo_two_pi_add_right hhγ_meas hhγ_per Real.pi]
  refine setLIntegral_congr_fun measurableSet_Ioo fun γ _ ↦ ?_
  let kt : ℝ → ℝ≥0∞ := fun t₁ ↦ ∫⁻ r in Set.Ioi (0 : ℝ),
    ENNReal.ofReal r * f (planarChordMap ρ γ t₁ (t₁ - r))
  have hkt : hγ γ = ∫⁻ t₁ : ℝ, kt (-t₁) := by
    dsimp only [hγ, kt]
    congr 1; ext t₁; congr 1; ext r
    rw [show -(t₁ + r) = -t₁ - r by ring]
  rw [hkt, lintegral_neg_eq_self kt]

/-- Planar two-point Blaschke--Petkantschin change of variables for nonnegative Borel measurable
functions $f : \mathbb{R}^2 \times \mathbb{R}^2 \to [0, \infty]$. -/
theorem lintegral_planar_blaschke_petkantschin
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
        ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ENNReal.ofReal |t₁ - t₂| * f (planarChordMap ρ γ t₁ t₂) := by
  -- Step 1: Translation shear `y = x + z` and Tonelli swap on `ℝ² × ℝ²`.
  have hshear_meas : Measurable (Function.uncurry
      fun x z : EuclideanSpace ℝ (Fin 2) ↦ f (x, x + z)) :=
    hf.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd)).measurable
  have hstep1 : ∫⁻ p, f p =
      ∫⁻ z : EuclideanSpace ℝ (Fin 2), ∫⁻ x : EuclideanSpace ℝ (Fin 2), f (x, x + z) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
    calc ∫⁻ x : EuclideanSpace ℝ (Fin 2), ∫⁻ y : EuclideanSpace ℝ (Fin 2), f (x, y)
        = ∫⁻ x : EuclideanSpace ℝ (Fin 2), ∫⁻ z : EuclideanSpace ℝ (Fin 2), f (x, x + z) := by
          congr 1; ext x
          exact (lintegral_add_left_eq_self (fun y ↦ f (x, y)) x).symm
      _ = ∫⁻ z : EuclideanSpace ℝ (Fin 2), ∫⁻ x : EuclideanSpace ℝ (Fin 2), f (x, x + z) :=
          lintegral_lintegral_swap hshear_meas.aemeasurable
  -- Step 2: Tangent-aligned planar polar coordinates on `z`.
  have hg_meas : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), f (x, x + z) := hshear_meas.lintegral_prod_left
  have hstep2 : ∫⁻ p, f p =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
        ENNReal.ofReal r * ∫⁻ x : EuclideanSpace ℝ (Fin 2), f (x, x + r • polarOrthVec γ) := by
    rw [hstep1, lintegral_euclideanSpace_fin_two_polarOrthVec hg_meas]
  -- Step 3: Orthogonal frame rotation `x = planarChordFrame γ (ρ, t₁)` and Tonelli reordering.
  let K : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun ρ γ t₁ r ↦
    ENNReal.ofReal r * f (planarChordMap ρ γ t₁ (t₁ + r))
  have hK_cont_arg : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦
      planarChordMap q.1 q.2.1 q.2.2.1 (q.2.2.1 + q.2.2.2) :=
    continuous_planarChordMap_uncurry.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).add
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  have hK_meas : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    (ENNReal.measurable_ofReal.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).measurable).mul
      (hf.comp hK_cont_arg.measurable)
  have hrot : ∀ r γ : ℝ,
      ENNReal.ofReal r * (∫⁻ x : EuclideanSpace ℝ (Fin 2), f (x, x + r • polarOrthVec γ)) =
        ∫⁻ ρ : ℝ, ∫⁻ t₁ : ℝ, K ρ γ t₁ r := fun r γ ↦ by
    have hx_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
        f (x, x + r • polarOrthVec γ) :=
      hf.comp (continuous_id.prodMk (continuous_id.add continuous_const)).measurable
    rw [← (measurePreserving_planarChordFrame γ).lintegral_comp hx_meas]
    have hcomp_meas : Measurable fun a : ℝ × ℝ ↦
        f (planarChordFrame γ a, planarChordFrame γ a + r • polarOrthVec γ) :=
      hx_meas.comp (continuous_planarChordFrame γ).measurable
    rw [← lintegral_const_mul (ENNReal.ofReal r) hcomp_meas]
    have hpair_meas : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal r * f (planarChordMap p.1 γ p.2 (p.2 + r)) :=
      measurable_const.mul (hf.comp (hK_cont_arg.comp (continuous_fst.prodMk
        (continuous_const.prodMk (continuous_snd.prodMk continuous_const)))).measurable)
    have hpt : (fun p : ℝ × ℝ ↦ ENNReal.ofReal r *
        f (planarChordFrame γ p, planarChordFrame γ p + r • polarOrthVec γ)) =
        fun p : ℝ × ℝ ↦ ENNReal.ofReal r * f (planarChordMap p.1 γ p.2 (p.2 + r)) := by
      ext ⟨ρ, t₁⟩
      rw [planarChordFrame_add_polarOrthVec, planarChordFrame_pair_eq_planarChordMap]
    rw [hpt, Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ hpair_meas.aemeasurable]
  have hstep3 : ∫⁻ p, f p =
      ∫⁻ ρ : ℝ, ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
        ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), K ρ γ t₁ r := by
    rw [hstep2]
    simp_rw [hrot]
    have hm1 : Measurable (Function.uncurry fun r γ : ℝ ↦ ∫⁻ ρ : ℝ, ∫⁻ t₁ : ℝ, K ρ γ t₁ r) := by
      have hm_t : Measurable (Function.uncurry fun (q : (ℝ × ℝ) × ℝ) (t₁ : ℝ) ↦
          K q.2 q.1.2 t₁ q.1.1) :=
        hK_meas.comp (((continuous_snd.comp continuous_fst).prodMk
          (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.prodMk
              (continuous_fst.comp (continuous_fst.comp continuous_fst))))))).measurable
      have hm_mid : Measurable (Function.uncurry fun (p : ℝ × ℝ) (ρ : ℝ) ↦
          ∫⁻ t₁ : ℝ, K ρ p.2 t₁ p.1) := hm_t.lintegral_prod_right
      exact hm_mid.lintegral_prod_right
    have hm_r_t : ∀ ρ γ : ℝ, Measurable (Function.uncurry fun r t₁ : ℝ ↦ K ρ γ t₁ r) :=
      fun ρ γ ↦ hK_meas.comp (continuous_const.prodMk
        (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))).measurable
    have hm_r_rho : ∀ γ : ℝ, Measurable (Function.uncurry fun r ρ : ℝ ↦
        ∫⁻ t₁ : ℝ, K ρ γ t₁ r) := fun γ ↦ by
      have hm_t : Measurable (Function.uncurry fun (p : ℝ × ℝ) (t₁ : ℝ) ↦ K p.2 γ t₁ p.1) :=
        hK_meas.comp (((continuous_snd.comp continuous_fst).prodMk
          (continuous_const.prodMk (continuous_snd.prodMk
            (continuous_fst.comp continuous_fst))))).measurable
      exact hm_t.lintegral_prod_right
    have hm_gamma_rho : Measurable (Function.uncurry fun γ ρ : ℝ ↦
        ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), K ρ γ t₁ r) := by
      have hm_r : Measurable (Function.uncurry fun (q : (ℝ × ℝ) × ℝ) (r : ℝ) ↦
          K q.1.2 q.1.1 q.2 r) :=
        hK_meas.comp ((((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
          (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))))).measurable
      have hm_t : Measurable (Function.uncurry fun (p : ℝ × ℝ) (t₁ : ℝ) ↦
          ∫⁻ r in Set.Ioi (0 : ℝ), K p.2 p.1 t₁ r) := hm_r.lintegral_prod_right
      exact hm_t.lintegral_prod_right
    rw [lintegral_lintegral_swap hm1.aemeasurable]
    trans ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
        ∫⁻ ρ : ℝ, ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), K ρ γ t₁ r
    · refine setLIntegral_congr_fun measurableSet_Ioo fun γ _ ↦ ?_
      rw [lintegral_lintegral_swap (hm_r_rho γ).aemeasurable]
      congr 1; ext ρ
      exact lintegral_lintegral_swap (hm_r_t ρ γ).aemeasurable
    · exact lintegral_lintegral_swap hm_gamma_rho.aemeasurable
  -- Step 4: Half-line reflection on `ρ < 0` and chord unfolding on `(t₁, ∞) ∪ (-∞, t₁)`.
  let G : ℝ → ℝ≥0∞ := fun ρ ↦ ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
    ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), K ρ γ t₁ r
  have hcompl : ∫⁻ ρ in (Set.Ioi (0 : ℝ))ᶜ, G ρ = ∫⁻ ρ in Set.Iio (0 : ℝ), G ρ := by
    rw [Set.compl_Ioi]
    exact setLIntegral_congr Iio_ae_eq_Iic.symm
  rw [hstep3]
  change ∫⁻ ρ : ℝ, G ρ = _
  rw [← lintegral_add_compl G measurableSet_Ioi, hcompl,
    setLIntegral_Iio_planarChordMap_eq_Ioi hf]
  have hm_pos_t : ∀ ρ γ : ℝ, Measurable fun t₁ : ℝ ↦
      ∫⁻ r in Set.Ioi (0 : ℝ), K ρ γ t₁ r := fun ρ γ ↦ by
    have hm : Measurable (Function.uncurry fun t₁ r : ℝ ↦ K ρ γ t₁ r) :=
      hK_meas.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).measurable
    exact hm.lintegral_prod_right
  have hm_pos_g : ∀ ρ : ℝ, Measurable fun γ : ℝ ↦
      ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), K ρ γ t₁ r := fun ρ ↦ by
    have hm : Measurable (Function.uncurry fun (p : ℝ × ℝ) (r : ℝ) ↦ K ρ p.1 p.2 r) :=
      hK_meas.comp (continuous_const.prodMk
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).measurable
    have hm_t : Measurable (Function.uncurry fun γ t₁ : ℝ ↦
        ∫⁻ r in Set.Ioi (0 : ℝ), K ρ γ t₁ r) := hm.lintegral_prod_right
    exact hm_t.lintegral_prod_right
  have hm_pos_r : Measurable G := by
    have hm : Measurable (Function.uncurry fun (q : (ℝ × ℝ) × ℝ) (r : ℝ) ↦
        K q.1.1 q.1.2 q.2 r) :=
      hK_meas.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).measurable
    have hm1' : Measurable (Function.uncurry fun (p : ℝ × ℝ) (t₁ : ℝ) ↦
        ∫⁻ r in Set.Ioi (0 : ℝ), K p.1 p.2 t₁ r) := hm.lintegral_prod_right
    have hm2' : Measurable (Function.uncurry fun ρ γ : ℝ ↦
        ∫⁻ t₁ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), K ρ γ t₁ r) := hm1'.lintegral_prod_right
    exact hm2'.lintegral_prod_right
  rw [← lintegral_add_left hm_pos_r]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
  rw [← lintegral_add_left (hm_pos_g ρ)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun γ _ ↦ ?_
  rw [← lintegral_add_left (hm_pos_t ρ γ)]
  congr 1; ext t₁
  exact lintegral_abs_sub_mul_eq_add_Ioi t₁ (fun t₂ ↦ f (planarChordMap ρ γ t₁ t₂))

/-- Exact pushforward measure identity $(\Phi|_U)_* \nu = \lambda_4$: `planarChordMeasure` pushed
forward along `planarChordMapTuple` equals four-dimensional Lebesgue measure on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem map_planarChordMapTuple_planarChordMeasure :
    planarChordMeasure.map planarChordMapTuple = volume := by
  ext B hB
  rw [Measure.map_apply measurable_planarChordMapTuple hB]
  let indB : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := B.indicator 1
  have hindB : Measurable indB := measurable_one.indicator hB
  have h1 : planarChordMeasure (planarChordMapTuple ⁻¹' B) =
      ∫⁻ q, (indB ∘ planarChordMapTuple) q ∂planarChordMeasure := by
    rw [← lintegral_indicator_one (hB.preimage measurable_planarChordMapTuple)]
    rfl
  rw [h1, lintegral_planarChordMeasure (hindB.comp measurable_planarChordMapTuple)]
  simp_rw [Function.comp_apply, planarChordMapTuple_mk]
  rw [← lintegral_planar_blaschke_petkantschin hindB, lintegral_indicator_one hB]

/-- `planarChordMapTuple` is measure-preserving from `planarChordMeasure` to `volume` on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_planarChordMapTuple :
    MeasurePreserving planarChordMapTuple planarChordMeasure volume :=
  ⟨measurable_planarChordMapTuple, map_planarChordMapTuple_planarChordMeasure⟩

private lemma volume_chordDiag_eq_zero :
    volume {q : ℝ × ℝ × ℝ × ℝ | q.2.2.1 = q.2.2.2} = 0 := by
  have h2 : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have hslice : ∀ t₁ : ℝ, volume (Prod.mk t₁ ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun t₁ ↦ by
      have heq : Prod.mk t₁ ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {t₁} := by
        ext t₂; simp [eq_comm]
      rw [heq, measure_singleton]
    simp_rw [hslice]
    simp
  have hset : {q : ℝ × ℝ × ℝ × ℝ | q.2.2.1 = q.2.2.2} =
      Set.univ ×ˢ (Set.univ ×ˢ {p : ℝ × ℝ | p.1 = p.2}) := by
    ext ⟨_, _, _, _⟩; simp
  rw [hset, Measure.volume_eq_prod ℝ (ℝ × ℝ × ℝ), Measure.prod_prod,
    Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_prod, h2, mul_zero, mul_zero]

/-- `planarChordMapTuple` is quasi-measure-preserving from unweighted Lebesgue measure restricted to
`planarChordParamDomain` onto four-dimensional Lebesgue measure on `ℝ² × ℝ²`. -/
theorem quasiMeasurePreserving_planarChordMapTuple :
    QuasiMeasurePreserving planarChordMapTuple
      (volume.restrict planarChordParamDomain) volume := by
  have hne : ∀ᵐ q : ℝ × ℝ × ℝ × ℝ ∂volume.restrict planarChordParamDomain,
      ENNReal.ofReal |q.2.2.1 - q.2.2.2| ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    have hset : {q : ℝ × ℝ × ℝ × ℝ | ¬ENNReal.ofReal |q.2.2.1 - q.2.2.2| ≠ 0} =
        {q : ℝ × ℝ × ℝ × ℝ | q.2.2.1 = q.2.2.2} := by
      ext q
      simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero]
    rw [hset]
    exact volume_chordDiag_eq_zero
  have hac : volume.restrict planarChordParamDomain ≪ planarChordMeasure := by
    rw [planarChordMeasure_def]
    exact withDensity_absolutelyContinuous' measurable_chordLeverDensity.aemeasurable hne
  exact measurePreserving_planarChordMapTuple.quasiMeasurePreserving.mono_left hac

/-- Lebesgue integral of $f \circ \Phi$ against `planarChordMeasure` equals $\int_{\mathbb{R}^2
\times \mathbb{R}^2} f$ for every `volume`-almost everywhere measurable $f$. -/
theorem lintegral_planarChordMapTuple_planarChordMeasure
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    ∫⁻ q, f (planarChordMapTuple q) ∂planarChordMeasure = ∫⁻ p, f p :=
  measurePreserving_planarChordMapTuple.lintegral_comp' hf

/-- Planar two-point Blaschke--Petkantschin change of variables for `volume`-almost everywhere
measurable functions $f : \mathbb{R}^2 \times \mathbb{R}^2 \to [0, \infty]$. -/
theorem lintegral_planar_blaschke_petkantschin_aemeasurable
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    ∫⁻ p, f p =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
        ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, ENNReal.ofReal |t₁ - t₂| * f (planarChordMap ρ γ t₁ t₂) := by
  rw [← lintegral_planarChordMapTuple_planarChordMeasure hf]
  simpa only [Function.comp_apply, planarChordMapTuple_mk] using
    lintegral_planarChordMeasure_aemeasurable (g := f ∘ planarChordMapTuple)
      (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_planarChordMapTuple)

/-! ### Bochner-Integrable Banach-Space Blaschke--Petkantschin Formula -/

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any `volume`-almost everywhere strongly measurable function
$f : \mathbb{R}^2 \times \mathbb{R}^2 \to E$ into a real normed vector space $E$, Bochner
integrability of $f$ on $\mathbb{R}^2 \times \mathbb{R}^2$ is equivalent to Bochner integrability of
$(\rho, \gamma, t_1, t_2) \mapsto |t_1 - t_2| \cdot f(\Phi(\rho, \gamma, t_1, t_2))$ on
`planarChordParamDomain`. -/
theorem integrableOn_planar_blaschke_petkantschin_iff
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E}
    (hf : AEStronglyMeasurable f volume) :
    Integrable f volume ↔
      IntegrableOn (fun q : ℝ × ℝ × ℝ × ℝ ↦ |q.2.2.1 - q.2.2.2| • f (planarChordMapTuple q))
        planarChordParamDomain volume := by
  rw [← measurePreserving_planarChordMapTuple.integrable_comp hf, planarChordMeasure_def,
    integrable_withDensity_iff_integrable_smul' measurable_chordLeverDensity
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Planar two-point Blaschke--Petkantschin change of variables for Bochner-integrable functions
$f : \mathbb{R}^2 \times \mathbb{R}^2 \to E$ into a real normed vector space $E$. -/
theorem integral_planar_blaschke_petkantschin
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E}
    (hf : Integrable f volume) :
    ∫ p, f p =
      ∫ ρ in Set.Ioi (0 : ℝ), ∫ γ in Set.Ioo 0 (2 * Real.pi),
        ∫ t₁ : ℝ, ∫ t₂ : ℝ, |t₁ - t₂| • f (planarChordMap ρ γ t₁ t₂) := by
  let F : ℝ × ℝ × ℝ × ℝ → E := fun q ↦ |q.2.2.1 - q.2.2.2| • f (planarChordMapTuple q)
  have hF : IntegrableOn F planarChordParamDomain volume :=
    (integrableOn_planar_blaschke_petkantschin_iff hf.aestronglyMeasurable).mp hf
  have hstep1 : ∫ p, f p = ∫ q in planarChordParamDomain, F q := by
    calc ∫ p, f p
        = ∫ p, f p ∂(planarChordMeasure.map planarChordMapTuple) := by
          rw [map_planarChordMapTuple_planarChordMeasure]
      _ = ∫ q, f (planarChordMapTuple q) ∂planarChordMeasure :=
          integral_map measurable_planarChordMapTuple.aemeasurable
            (by rw [map_planarChordMapTuple_planarChordMeasure]; exact hf.aestronglyMeasurable)
      _ = ∫ q in planarChordParamDomain,
            (ENNReal.ofReal |q.2.2.1 - q.2.2.2|).toReal • f (planarChordMapTuple q) := by
          rw [planarChordMeasure_def]
          exact integral_withDensity_eq_integral_toReal_smul measurable_chordLeverDensity
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _
      _ = ∫ q in planarChordParamDomain, F q := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
          dsimp only [F]
          rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hstep1]
  rw [planarChordParamDomain_def] at hF ⊢
  have hF₁ : IntegrableOn F
      (Set.Ioi 0 ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ (Set.univ ×ˢ Set.univ)))
      (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ × ℝ), setIntegral_prod F hF₁]
  have hae₁ : ∀ᵐ ρ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      IntegrableOn (fun r₁ : ℝ × ℝ × ℝ ↦ F (ρ, r₁))
        (Set.Ioo 0 (2 * Real.pi) ×ˢ (Set.univ ×ˢ Set.univ)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hF₁
    simpa only [IntegrableOn, Measure.volume_eq_prod] using hF₁.prod_right_ae
  refine integral_congr_ae (hae₁.mono fun ρ hρ ↦ ?_)
  dsimp only
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), setIntegral_prod _ hρ]
  have hae₂ : ∀ᵐ γ ∂volume.restrict (Set.Ioo 0 (2 * Real.pi)),
      Integrable (fun r₂ : ℝ × ℝ ↦ F (ρ, γ, r₂)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hρ
    simpa only [Set.univ_prod_univ, Measure.restrict_univ, Measure.volume_eq_prod]
      using hρ.prod_right_ae
  refine integral_congr_ae (hae₂.mono fun γ hγ ↦ ?_)
  dsimp only
  rw [Set.univ_prod_univ, Measure.restrict_univ, Measure.volume_eq_prod ℝ ℝ, integral_prod _ hγ]
  simp only [F, planarChordMapTuple_mk]

end Bochner

/-! ### Closed-Ball Blaschke--Petkantschin Formula and Squared Disk Area -/

private lemma planarChordMap_mem_closedBall_prod_iff_Icc {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    (γ t₁ t₂ : ℝ) :
    planarChordMap ρ γ t₁ t₂ ∈ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R ↔
      ρ ≤ R ∧ t₁ ∈ Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)) ∧
        t₂ ∈ Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)) := by
  rw [planarChordMap_mem_closedBall_prod_iff hρ hR, abs_le, abs_le]
  rfl

/-- Closed-ball Blaschke--Petkantschin decoupling formula on
$\overline{B}(0, R) \times \overline{B}(0, R)$ ($R \ge 0$) for nonnegative functions `f` almost
everywhere measurable on the product closed disk. -/
theorem setLIntegral_closedBall_prod_blaschke_petkantschin_aemeasurable {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R))) :
    ∫⁻ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, f p =
      ∫⁻ ρ in Set.Icc 0 R, ∫⁻ γ in Set.Icc 0 (2 * Real.pi),
        ∫⁻ t₁ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
          ∫⁻ t₂ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
            ENNReal.ofReal |t₁ - t₂| * f (planarChordMap ρ γ t₁ t₂) := by
  let B₂ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
  have hB₂ : MeasurableSet B₂ := measurableSet_closedBall.prod measurableSet_closedBall
  rw [← lintegral_indicator hB₂ f,
    lintegral_planar_blaschke_petkantschin_aemeasurable ((aemeasurable_indicator_iff hB₂).mpr hf)]
  let J : ℝ → ℝ≥0∞ := fun ρ ↦ ∫⁻ γ in Set.Icc 0 (2 * Real.pi),
    ∫⁻ t₁ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
      ∫⁻ t₂ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
        ENNReal.ofReal |t₁ - t₂| * f (planarChordMap ρ γ t₁ t₂)
  have houter : (∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
      ∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ,
        ENNReal.ofReal |t₁ - t₂| * B₂.indicator f (planarChordMap ρ γ t₁ t₂)) =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), (Set.Iic R).indicator J ρ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    by_cases hρR : ρ ≤ R
    · rw [Set.indicator_of_mem hρR]
      dsimp only [J]
      rw [setLIntegral_congr Ioo_ae_eq_Icc]
      refine setLIntegral_congr_fun measurableSet_Icc fun γ _ ↦ ?_
      set L : ℝ := √(R ^ 2 - ρ ^ 2)
      have ht₁_eq : (fun t₁ : ℝ ↦ ∫⁻ t₂ : ℝ,
          ENNReal.ofReal |t₁ - t₂| * B₂.indicator f (planarChordMap ρ γ t₁ t₂)) =
          (Set.Icc (-L) L).indicator (fun t₁ ↦ ∫⁻ t₂ in Set.Icc (-L) L,
            ENNReal.ofReal |t₁ - t₂| * f (planarChordMap ρ γ t₁ t₂)) := by
        ext t₁
        by_cases ht₁ : t₁ ∈ Set.Icc (-L) L
        · rw [Set.indicator_of_mem ht₁, ← lintegral_indicator measurableSet_Icc]
          congr 1; ext t₂
          by_cases ht₂ : t₂ ∈ Set.Icc (-L) L
          · have hmem : planarChordMap ρ γ t₁ t₂ ∈ B₂ :=
              (planarChordMap_mem_closedBall_prod_iff_Icc (le_of_lt hρ) hR γ t₁ t₂).mpr
                ⟨hρR, ht₁, ht₂⟩
            rw [Set.indicator_of_mem ht₂, Set.indicator_of_mem hmem]
          · have hnot : planarChordMap ρ γ t₁ t₂ ∉ B₂ := fun hm ↦ ht₂
              ((planarChordMap_mem_closedBall_prod_iff_Icc (le_of_lt hρ) hR γ t₁ t₂).mp hm).2.2
            rw [Set.indicator_of_notMem ht₂, Set.indicator_of_notMem hnot, mul_zero]
        · rw [Set.indicator_of_notMem ht₁]
          have hzero : ∀ t₂ : ℝ,
              ENNReal.ofReal |t₁ - t₂| * B₂.indicator f (planarChordMap ρ γ t₁ t₂) = 0 :=
            fun t₂ ↦ by
              have hnot : planarChordMap ρ γ t₁ t₂ ∉ B₂ := fun hm ↦ ht₁
                ((planarChordMap_mem_closedBall_prod_iff_Icc (le_of_lt hρ) hR γ t₁ t₂).mp hm).2.1
              simp [Set.indicator_of_notMem hnot]
          simp [hzero]
      rw [ht₁_eq, lintegral_indicator measurableSet_Icc]
    · rw [Set.indicator_of_notMem hρR]
      have hzero_all : ∀ γ t₁ t₂ : ℝ,
          ENNReal.ofReal |t₁ - t₂| * B₂.indicator f (planarChordMap ρ γ t₁ t₂) = 0 :=
        fun γ t₁ t₂ ↦ by
          have hnot : planarChordMap ρ γ t₁ t₂ ∉ B₂ := fun hm ↦ hρR
            ((planarChordMap_mem_closedBall_prod_iff_Icc (le_of_lt hρ) hR γ t₁ t₂).mp hm).1
          simp [Set.indicator_of_notMem hnot]
      simp [hzero_all]
  rw [houter, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Set.Iic R ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 R by
      ext x; simp [Set.mem_Ioc, and_comm],
    setLIntegral_congr Ioc_ae_eq_Icc]

/-- Closed-ball Blaschke--Petkantschin decoupling formula on
$\overline{B}(0, R) \times \overline{B}(0, R)$ ($R \ge 0$) for nonnegative Borel measurable
functions $f : \mathbb{R}^2 \times \mathbb{R}^2 \to [0, \infty]$. -/
theorem setLIntegral_closedBall_prod_blaschke_petkantschin {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, f p =
      ∫⁻ ρ in Set.Icc 0 R, ∫⁻ γ in Set.Icc 0 (2 * Real.pi),
        ∫⁻ t₁ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
          ∫⁻ t₂ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
            ENNReal.ofReal |t₁ - t₂| * f (planarChordMap ρ γ t₁ t₂) :=
  setLIntegral_closedBall_prod_blaschke_petkantschin_aemeasurable hR hf.aemeasurable.restrict

/-- Closed-ball Blaschke--Petkantschin decoupling formula on
$\overline{B}(0, R) \times \overline{B}(0, R)$ ($R \ge 0$) for Bochner-integrable functions
$f : \mathbb{R}^2 \times \mathbb{R}^2 \to E$ into a real normed vector space $E$. -/
theorem setIntegral_closedBall_prod_blaschke_petkantschin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E}
    (hf : IntegrableOn f
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) volume) :
    ∫ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, f p =
      ∫ ρ in Set.Icc 0 R, ∫ γ in Set.Icc 0 (2 * Real.pi),
        ∫ t₁ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
          ∫ t₂ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
            |t₁ - t₂| • f (planarChordMap ρ γ t₁ t₂) := by
  let B₂ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
  have hB₂ : MeasurableSet B₂ := measurableSet_closedBall.prod measurableSet_closedBall
  rw [← integral_indicator hB₂,
    integral_planar_blaschke_petkantschin ((integrable_indicator_iff hB₂).mpr hf)]
  let J : ℝ → E := fun ρ ↦ ∫ γ in Set.Icc 0 (2 * Real.pi),
    ∫ t₁ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
      ∫ t₂ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
        |t₁ - t₂| • f (planarChordMap ρ γ t₁ t₂)
  have houter : (∫ ρ in Set.Ioi (0 : ℝ), ∫ γ in Set.Ioo 0 (2 * Real.pi),
      ∫ t₁ : ℝ, ∫ t₂ : ℝ,
        |t₁ - t₂| • B₂.indicator f (planarChordMap ρ γ t₁ t₂)) =
      ∫ ρ in Set.Ioi (0 : ℝ), (Set.Iic R).indicator J ρ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    by_cases hρR : ρ ≤ R
    · rw [Set.indicator_of_mem hρR]
      dsimp only [J]
      rw [setIntegral_congr_set Ioo_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun γ _ ↦ ?_
      set L : ℝ := √(R ^ 2 - ρ ^ 2)
      have ht₁_eq : (fun t₁ : ℝ ↦ ∫ t₂ : ℝ,
          |t₁ - t₂| • B₂.indicator f (planarChordMap ρ γ t₁ t₂)) =
          (Set.Icc (-L) L).indicator (fun t₁ ↦ ∫ t₂ in Set.Icc (-L) L,
            |t₁ - t₂| • f (planarChordMap ρ γ t₁ t₂)) := by
        ext t₁
        by_cases ht₁ : t₁ ∈ Set.Icc (-L) L
        · rw [Set.indicator_of_mem ht₁, ← integral_indicator measurableSet_Icc]
          congr 1; ext t₂
          by_cases ht₂ : t₂ ∈ Set.Icc (-L) L
          · have hmem : planarChordMap ρ γ t₁ t₂ ∈ B₂ :=
              (planarChordMap_mem_closedBall_prod_iff_Icc (le_of_lt hρ) hR γ t₁ t₂).mpr
                ⟨hρR, ht₁, ht₂⟩
            rw [Set.indicator_of_mem ht₂, Set.indicator_of_mem hmem]
          · have hnot : planarChordMap ρ γ t₁ t₂ ∉ B₂ := fun hm ↦ ht₂
              ((planarChordMap_mem_closedBall_prod_iff_Icc (le_of_lt hρ) hR γ t₁ t₂).mp hm).2.2
            rw [Set.indicator_of_notMem ht₂, Set.indicator_of_notMem hnot, smul_zero]
        · rw [Set.indicator_of_notMem ht₁]
          have hzero : ∀ t₂ : ℝ,
              |t₁ - t₂| • B₂.indicator f (planarChordMap ρ γ t₁ t₂) = 0 :=
            fun t₂ ↦ by
              have hnot : planarChordMap ρ γ t₁ t₂ ∉ B₂ := fun hm ↦ ht₁
                ((planarChordMap_mem_closedBall_prod_iff_Icc (le_of_lt hρ) hR γ t₁ t₂).mp hm).2.1
              simp [Set.indicator_of_notMem hnot]
          simp [hzero]
      rw [ht₁_eq, integral_indicator measurableSet_Icc]
    · rw [Set.indicator_of_notMem hρR]
      have hzero_all : ∀ γ t₁ t₂ : ℝ,
          |t₁ - t₂| • B₂.indicator f (planarChordMap ρ γ t₁ t₂) = 0 :=
        fun γ t₁ t₂ ↦ by
          have hnot : planarChordMap ρ γ t₁ t₂ ∉ B₂ := fun hm ↦ hρR
            ((planarChordMap_mem_closedBall_prod_iff_Icc (le_of_lt hρ) hR γ t₁ t₂).mp hm).1
          simp [Set.indicator_of_notMem hnot]
      simp [hzero_all]
  rw [houter, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Set.Iic R ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 R by
      ext x; simp [Set.mem_Ioc, and_comm],
    setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Four-dimensional Lebesgue volume of $\overline{B}(0, R) \times \overline{B}(0, R)$ in
$\mathbb{R}^2 \times \mathbb{R}^2$ ($R \ge 0$) equals $(\pi R^2)^2$, recovered directly from the
closed-ball Blaschke--Petkantschin formula, the symmetric box distance integral, and the
semicircular $3/2$-moment. -/
theorem volume_closedBall_prod_closedBall_fin_two {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) =
      ENNReal.ofReal ((Real.pi * R ^ 2) ^ 2) := by
  rw [← setLIntegral_one, setLIntegral_closedBall_prod_blaschke_petkantschin hR measurable_const]
  have hinner : ∫⁻ ρ in Set.Icc 0 R, ∫⁻ γ in Set.Icc 0 (2 * Real.pi),
      ∫⁻ t₁ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
        ∫⁻ t₂ in Set.Icc (-√(R ^ 2 - ρ ^ 2)) (√(R ^ 2 - ρ ^ 2)),
          ENNReal.ofReal |t₁ - t₂| * 1 =
      ∫⁻ ρ in Set.Icc 0 R,
        ENNReal.ofReal ((16 * Real.pi / 3) * (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2)) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun ρ hρ ↦ ?_
    simp_rw [mul_one]
    have hsub_nn : 0 ≤ R ^ 2 - ρ ^ 2 :=
      sub_nonneg.mpr ((sq_le_sq₀ hρ.1 hR).mpr hρ.2)
    have hpow : √(R ^ 2 - ρ ^ 2) ^ 3 = (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hsub_nn]
      norm_num
    rw [setLIntegral_congr_fun measurableSet_Icc fun _ _ ↦
      setLIntegral_Icc_abs_sub_Icc (Real.sqrt_nonneg _),
      setLIntegral_const, Real.volume_Icc, sub_zero, hpow,
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hsub_nn _))]
    congr 1
    ring
  have hint : IntegrableOn
      (fun ρ : ℝ ↦ (16 * Real.pi / 3) * (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2)) (Set.Icc 0 R) :=
    (continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
      (by fun_prop : Continuous fun ρ : ℝ ↦ R ^ 2 - ρ ^ 2))).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 R)]
      fun ρ : ℝ ↦ (16 * Real.pi / 3) * (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2) := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun ρ hρ ↦ ?_
    have hsub_nn : 0 ≤ R ^ 2 - ρ ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hρ.1 hR).mpr hρ.2)
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hsub_nn _)
  rw [hinner, ← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    setIntegral_Icc_sub_sq_rpow_three_halves hR]
  congr 1
  ring

/-- Two-dimensional Lebesgue area of the closed disk $\overline{B}(0, R)$ in
`EuclideanSpace ℝ (Fin 2)` ($R \ge 0$) equals $\pi R^2$, deduced directly from
`volume_closedBall_prod_closedBall_fin_two`. -/
theorem volume_closedBall_zero_fin_two {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hsq : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.pi * R ^ 2) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
      sq, ← Measure.prod_prod, ← Measure.volume_eq_prod,
      volume_closedBall_prod_closedBall_fin_two hR, ← ENNReal.ofReal_pow (by positivity)]
  have hinv := congrArg (fun x : ℝ≥0∞ ↦ x ^ ((2 : ℝ)⁻¹)) hsq
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero,
    ENNReal.rpow_one, ENNReal.rpow_one] at hinv

end PaperLib.MeasureTheory

end BlaschkePetkantschinSection
