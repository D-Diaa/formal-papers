/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import PaperLib.Analysis.PDE.NonlocalPorousMedium.TailSpace

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Analysis.FractionalSobolev.Embedding
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Multiplicative Fractional Sobolev Inequalities and Cutoff Localization

For fractional order `0 < s < 1` on `EuclideanSpace ℝ (Fin n)`, this module develops (under
standard Lean axioms) the local and zero-exterior Gagliardo fractional Sobolev spaces `W^{s,2}(U)`
and `W^{s,2}_0(U)`, their exact Fourier--Gagliardo identification with
`PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin n)) s`, the homogeneous full-space Gagliardo
critical Sobolev inequality, parabolic multiplicative fractional Sobolev embeddings in both
full-space and zero-exterior `U`-restricted forms (`L^2`-in-time-sup and `L^1`-in-time-sup
regimes), interior product-cutoff localization bounds, and a general sharpness counterexample for
strictly interior `K_ρ(x₀) × K_ρ(x₀)` Gagliardo energies (`n ≥ 2`, `0 < s < 1`, and
`0 < s < 1 / 2` for `MemFracSobolevZero`).

## Main declarations

* `PaperLib.PDE.gagliardoEnergyOn`, `PaperLib.PDE.MemFracSobolevOn`,
  `PaperLib.PDE.MemFracSobolevZero`:
  Gagliardo double `lintegral` energy on `U × U`, local fractional Sobolev predicate `W^{s,2}(U)`,
  zero-exterior predicate `W^{s,2}_0(U)`, and `1`-Lipschitz level-truncation contractions.
* `PaperLib.PDE.gagliardoEnergyOn_univ_eq_gagliardoLIntegral`,
  `PaperLib.PDE.exists_realFracSobolev_of_memFracSobolevOn_univ`,
  `PaperLib.PDE.exists_lintegral_critExp_le_gagliardoEnergyOn_univ`:
  Fourier--Gagliardo bridge to `PaperLib.RealFracSobolev` and homogeneous fractional Sobolev
  inequality (`n ≥ 2`, `0 < s < 1`).
* `PaperLib.PDE.exists_parabolic_multiplicative_sobolev_l2`,
  `PaperLib.PDE.exists_parabolic_multiplicative_sobolev_l2_toReal`,
  `PaperLib.PDE.exists_parabolic_multiplicative_sobolev_l2_of_memFracSobolevZero`,
  `PaperLib.PDE.exists_parabolic_multiplicative_sobolev_l2_of_memFracSobolevZero_toReal`,
  `PaperLib.PDE.exists_parabolic_multiplicative_sobolev_l1`,
  `PaperLib.PDE.exists_parabolic_multiplicative_sobolev_l1_toReal`,
  `PaperLib.PDE.exists_parabolic_multiplicative_sobolev_l1_of_memFracSobolevZero`,
  `PaperLib.PDE.exists_parabolic_multiplicative_sobolev_l1_of_memFracSobolevZero_toReal`:
  parabolic multiplicative fractional Sobolev inequalities (`2(n + 2s)/n` and `2(n + s)/n`) in
  full-space and `MemFracSobolevZero s U` / `U`-restricted forms (`ℝ≥0∞` and `toReal`).
* `PaperLib.PDE.exists_gagliardoEnergyOn_univ_mul_cutoff_le`,
  `PaperLib.PDE.exists_gagliardoEnergyOn_univ_mul_cutoff_le_gagliardoEnergyOn`:
  product-with-cutoff full-space Gagliardo localization estimates (sharp `min (ψ x ^ 2) (ψ y ^ 2)`
  form and `gagliardoEnergyOn s K v` corollary).
* `PaperLib.PDE.gagliardoEnergyOn_indicator_openCube_eq_zero`,
  `PaperLib.PDE.gagliardoEnergyOn_univ_indicator_openCube_lt_top`,
  `PaperLib.PDE.memFracSobolevZero_indicator_openCube`,
  `PaperLib.PDE.restricted_gagliardo_counterexample`:
  general sharpness counterexample on `openCube x₀ ρ` (`n ≥ 2`, `0 < s < 1`, `x₀ ∈ ℝ^n`,
  `ρ > 0`; and `MemFracSobolevZero` membership for `0 < s < 1 / 2`) refuting strictly interior
  `K × K` Sobolev and parabolic multiplicative inequalities without exterior or lower-order terms.

## References

* E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*,
  Bull. Sci. Math. **136** (2012), 521–573, doi:10.1016/j.bulsci.2011.12.004.
* M. Cozzi, *Regularity results and Harnack inequalities for minimizers and solutions of nonlocal
  problems: A unified approach via fractional De Giorgi classes*, J. Funct. Anal. **272** (2017),
  4762–4837, doi:10.1016/j.jfa.2017.02.016.
* A. Di Castro, T. Kuusi, G. Palatucci, *Local behavior of fractional p-minimizers*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire **33** (2016), 1279–1299,
  doi:10.1016/j.anihpc.2015.04.003.
* C. Bucur, E. Valdinoci, *Nonlocal Diffusion and Applications*, Springer, 2016,
  doi:10.1007/978-3-319-28739-3.
* J. L. Vázquez, *The Porous Medium Equation*, Oxford University Press, 2006,
  doi:10.1093/acprof:oso/9780198569039.001.0001.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

/-! ### 1. Gagliardo Energy and Fractional Sobolev Predicates on `EuclideanSpace ℝ (Fin n)` -/

section GagliardoOn

/-- The local Gagliardo double `lintegral` energy of order `s : ℝ` on
`U : Set (EuclideanSpace ℝ (Fin n))`:
`∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ (n + 2 * s))`. -/
def gagliardoEnergyOn {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))

@[simp, grind =]
theorem gagliardoEnergyOn_empty {n : ℕ} (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoEnergyOn s (∅ : Set (EuclideanSpace ℝ (Fin n))) f = 0 := by simp [gagliardoEnergyOn]

@[simp, grind =]
theorem gagliardoEnergyOn_zero {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    gagliardoEnergyOn s U (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by simp [gagliardoEnergyOn]

@[simp]
theorem gagliardoEnergyOn_const {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) :
    gagliardoEnergyOn s U (fun _ ↦ c) = 0 := by simp [gagliardoEnergyOn]

@[simp, grind =]
theorem gagliardoEnergyOn_neg {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoEnergyOn s U (-f) = gagliardoEnergyOn s U f := by
  simp only [gagliardoEnergyOn, Pi.neg_apply]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
    rw [show (-f x - -f y) ^ 2 = (f x - f y) ^ 2 by ring]

/-- Set monotonicity of `gagliardoEnergyOn`. -/
theorem gagliardoEnergyOn_mono_set {n : ℕ} {s : ℝ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hUV : U ⊆ V) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoEnergyOn s U f ≤ gagliardoEnergyOn s V f :=
  (lintegral_mono_set hUV).trans (lintegral_mono fun _ ↦ lintegral_mono_set hUV)

/-- Almost-everywhere congruence of `gagliardoEnergyOn` on `volume.restrict U`. -/
theorem gagliardoEnergyOn_congr_ae {n : ℕ} {s : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hfg : f =ᵐ[volume.restrict U] g) :
    gagliardoEnergyOn s U f = gagliardoEnergyOn s U g :=
  lintegral_congr_ae (hfg.mono fun _ hx ↦
    lintegral_congr_ae (hfg.mono fun _ hy ↦ by dsimp only; rw [hx, hy]))

/-- Homogeneous quadratic scaling of `gagliardoEnergyOn`. -/
theorem gagliardoEnergyOn_const_smul {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoEnergyOn s U (c • f) = ENNReal.ofReal (c ^ 2) * gagliardoEnergyOn s U f := by
  simp only [gagliardoEnergyOn, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ x y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ((c * f x - c * f y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) =
        ENNReal.ofReal (c ^ 2) *
          ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := fun x y ↦ by
    rw [show (c * f x - c * f y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) =
      c ^ 2 * ((f x - f y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) by ring,
      ENNReal.ofReal_mul (sq_nonneg c)]
  simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Pointwise `1`-Lipschitz post-composition contracts `gagliardoEnergyOn`. -/
theorem gagliardoEnergyOn_lipschitz_comp_le {n : ℕ} {s : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : ℝ → ℝ} (hg : ∀ a b, |g a - g b| ≤ |a - b|) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoEnergyOn s U (fun x ↦ g (f x)) ≤ gagliardoEnergyOn s U f := by
  refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  rw [← sq_abs, ← sq_abs (f x - f y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hg (f x) (f y)) 2

/-- Positive-part level truncation `x ↦ max (f x - k) 0` contracts `gagliardoEnergyOn`. -/
theorem gagliardoEnergyOn_posPart_sub_le {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoEnergyOn s U (fun x ↦ max (f x - k) 0) ≤ gagliardoEnergyOn s U f :=
  gagliardoEnergyOn_lipschitz_comp_le (g := fun r ↦ max (r - k) 0)
    (fun a b ↦ by
      simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (a - k) (b - k) 0) f

/-- Negative-part level truncation `x ↦ max (k - f x) 0` contracts `gagliardoEnergyOn`. -/
theorem gagliardoEnergyOn_negPart_sub_le {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    gagliardoEnergyOn s U (fun x ↦ max (k - f x) 0) ≤ gagliardoEnergyOn s U f :=
  gagliardoEnergyOn_lipschitz_comp_le (g := fun r ↦ max (k - r) 0)
    (fun a b ↦ by
      have h := abs_max_sub_max_le_abs (k - a) (k - b) 0
      rwa [show (k - a) - (k - b) = -(a - b) by ring, abs_neg] at h) f

/-- Local fractional Sobolev membership `f ∈ W^{s,2}(U)` on `EuclideanSpace ℝ (Fin n)`:
`f ∈ L²(U)` together with finite local Gagliardo energy `gagliardoEnergyOn s U f < ⊤`. -/
def MemFracSobolevOn {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp f 2 (volume.restrict U) ∧ gagliardoEnergyOn s U f < ⊤

/-- Characterization of `MemFracSobolevOn s U f`. -/
@[grind =]
theorem memFracSobolevOn_iff {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemFracSobolevOn s U f ↔ MemLp f 2 (volume.restrict U) ∧ gagliardoEnergyOn s U f < ⊤ := by rfl

/-- The zero function belongs to `MemFracSobolevOn s U`. -/
theorem MemFracSobolevOn.zero {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    MemFracSobolevOn s U (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨MemLp.zero, by simp⟩

/-- Negation preserves `MemFracSobolevOn`. -/
theorem MemFracSobolevOn.neg {n : ℕ} {s : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemFracSobolevOn s U f) :
    MemFracSobolevOn s U (-f) :=
  ⟨hf.1.neg, by simpa using hf.2⟩

/-- Scalar multiplication preserves `MemFracSobolevOn`. -/
theorem MemFracSobolevOn.const_smul {n : ℕ} {s : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemFracSobolevOn s U f) :
    MemFracSobolevOn s U (c • f) :=
  ⟨hf.1.const_smul c,
    (gagliardoEnergyOn_const_smul s U c f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-- Almost-everywhere congruence of `MemFracSobolevOn` on `volume.restrict U`. -/
theorem MemFracSobolevOn.congr_ae {n : ℕ} {s : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemFracSobolevOn s U f)
    (hfg : f =ᵐ[volume.restrict U] g) : MemFracSobolevOn s U g :=
  ⟨hf.1.ae_eq hfg, (gagliardoEnergyOn_congr_ae hfg).symm.trans_lt hf.2⟩

/-- Restriction to a subset preserves `MemFracSobolevOn`. -/
theorem MemFracSobolevOn.mono_set {n : ℕ} {s : ℝ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hVU : V ⊆ U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemFracSobolevOn s U f) :
    MemFracSobolevOn s V f :=
  ⟨hf.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    (gagliardoEnergyOn_mono_set hVU f).trans_lt hf.2⟩

/-- Positive-part truncation at level `k` preserves `MemFracSobolevOn` on finite-measure sets. -/
theorem MemFracSobolevOn.posPart_sub_of_measure_lt_top {n : ℕ} {s : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_fin : volume U < ⊤) (k : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemFracSobolevOn s U f) :
    MemFracSobolevOn s U (fun x ↦ max (f x - k) 0) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hU_fin]⟩
  have hsub : MemLp (fun x ↦ f x - k) 2 (volume.restrict U) := hf.1.sub (memLp_const k)
  refine ⟨hsub.mono ((continuous_id.max continuous_const).comp_aestronglyMeasurable
    hsub.aestronglyMeasurable) (.of_forall fun x ↦ ?_),
    (gagliardoEnergyOn_posPart_sub_le s U k f).trans_lt hf.2⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right (f x - k) 0)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- Negative-part truncation at level `k` preserves `MemFracSobolevOn` on finite-measure sets. -/
theorem MemFracSobolevOn.negPart_sub_of_measure_lt_top {n : ℕ} {s : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_fin : volume U < ⊤) (k : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemFracSobolevOn s U f) :
    MemFracSobolevOn s U (fun x ↦ max (k - f x) 0) := by
  simpa only [Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub] using
    hf.neg.posPart_sub_of_measure_lt_top hU_fin (-k)

/-- Zero-exterior fractional Sobolev membership `f ∈ W^{s,2}_0(U)` on `EuclideanSpace ℝ (Fin n)`:
`f ∈ W^{s,2}(ℝⁿ)` and `f = 0` almost everywhere outside `U`. -/
def MemFracSobolevZero {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemFracSobolevOn s Set.univ f ∧ (∀ᵐ x ∂volume, x ∉ U → f x = 0)

/-- Characterization of `MemFracSobolevZero s U f`. -/
@[grind =]
theorem memFracSobolevZero_iff {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemFracSobolevZero s U f ↔
      MemFracSobolevOn s Set.univ f ∧ (∀ᵐ x ∂volume, x ∉ U → f x = 0) := by rfl

/-- The zero function belongs to `MemFracSobolevZero s U`. -/
theorem MemFracSobolevZero.zero {n : ℕ} (s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    MemFracSobolevZero s U (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨MemFracSobolevOn.zero s Set.univ, .of_forall fun _ _ ↦ rfl⟩

/-- Zero-exterior membership implies local fractional Sobolev membership on `U`. -/
theorem MemFracSobolevZero.memFracSobolevOn {n : ℕ} {s : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemFracSobolevZero s U f) :
    MemFracSobolevOn s U f :=
  hf.1.mono_set (subset_univ U)

/-- Enlarging `U` preserves `MemFracSobolevZero`. -/
theorem MemFracSobolevZero.mono_set {n : ℕ} {s : ℝ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hUV : U ⊆ V) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemFracSobolevZero s U f) :
    MemFracSobolevZero s V f :=
  ⟨hf.1, hf.2.mono fun _ hx hxV ↦ hx fun hxU ↦ hxV (hUV hxU)⟩

/-- Almost-everywhere congruence of `MemFracSobolevZero` on `volume`. -/
theorem MemFracSobolevZero.congr_ae {n : ℕ} {s : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemFracSobolevZero s U f) (hfg : f =ᵐ[volume] g) :
    MemFracSobolevZero s U g :=
  ⟨hf.1.congr_ae (by simpa using hfg),
    (hf.2.and hfg).mono fun _ ⟨hx, heq⟩ hxU ↦ heq.symm.trans (hx hxU)⟩

end GagliardoOn

/-! ### 2. Bridge to `RealFracSobolev` and Homogeneous Critical Sobolev Inequality -/

section RealFracSobolevBridge

/-- Tonelli and translation identification of `gagliardoEnergyOn s Set.univ` with
`TauCeti.RealFracSobolev.gagliardoLIntegral` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`, `0 < s`). -/
theorem gagliardoEnergyOn_univ_eq_gagliardoLIntegral {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs₀ : 0 < s)
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    gagliardoEnergyOn s Set.univ v = TauCeti.RealFracSobolev.gagliardoLIntegral s v := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n)) (by omega)
  set α : ℝ := (n : ℝ) + 2 * s
  have hα_pos : 0 < α := by positivity
  set g : EuclideanSpace ℝ (Fin n) → ℝ := (Lp.aestronglyMeasurable v).mk v
  have hvg : (v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] g :=
    (Lp.aestronglyMeasurable v).ae_eq_mk
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  rw [gagliardoEnergyOn_congr_ae (by simpa using hvg), gagliardoEnergyOn,
    TauCeti.RealFracSobolev.gagliardoLIntegral_def, hfin]
  simp only [Measure.restrict_univ]
  have hzero_ae : ∀ᵐ h : EuclideanSpace ℝ (Fin n) ∂volume, h ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  have hshift : ∀ x : EuclideanSpace ℝ (Fin n),
      (∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))) =
        ∫⁻ h : EuclideanSpace ℝ (Fin n), ‖h‖ₑ ^ (-α) * ‖g (x + h) - g x‖ₑ ^ 2 := fun x ↦ by
    rw [← (measurePreserving_add_left volume x).lintegral_comp_emb
      (MeasurableEquiv.addLeft x).measurableEmbedding]
    refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
    dsimp only
    change ENNReal.ofReal ((g x - g (x + h)) ^ 2 / ‖x - (x + h)‖ ^ α) = _
    rw [show x - (x + h) = -h by abel, norm_neg, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg h),
      ENNReal.ofReal_mul (sq_nonneg _), mul_comm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hh),
      show (g x - g (x + h)) ^ 2 = |g (x + h) - g x| ^ 2 by rw [sq_abs]; ring,
      ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  simp_rw [hshift]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun x h : EuclideanSpace ℝ (Fin n) ↦
        ‖h‖ₑ ^ (-α) * ‖g (x + h) - g x‖ₑ ^ 2) (volume.prod volume) :=
    ((measurable_snd.eNorm.pow_const (-α)).mul
      (((hg_meas.comp measurable_add).sub (hg_meas.comp measurable_fst)).eNorm.pow_const
        2)).aemeasurable
  rw [lintegral_lintegral_swap hmeas_prod]
  refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
  dsimp only
  have hne_top : ‖h‖ₑ ^ (-α) ≠ ⊤ := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hh)]
    exact ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hne_top]
  congr 1; refine lintegral_congr_ae ?_
  filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hvg,
    hvg] with x hxh hx
  have hxh' : v (x + h) = g (x + h) := hxh
  rw [hxh', hx]

/-- Bridge from `MemFracSobolevOn s Set.univ` to `PaperLib.RealFracSobolev`: for `n ≥ 1` and
`0 < s < 1`, every `f` with `MemFracSobolevOn s Set.univ f` agrees almost everywhere with an
element `u : PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin n)) s` whose `gagliardoLIntegral`
equals `gagliardoEnergyOn s Set.univ f`. -/
theorem exists_realFracSobolev_of_memFracSobolevOn_univ {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemFracSobolevOn s Set.univ f) :
    ∃ u : PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin n)) s,
      (u.toLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f ∧
        TauCeti.RealFracSobolev.gagliardoLIntegral s u.toLp = gagliardoEnergyOn s Set.univ f := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
      (by rw [finrank_euclideanSpace_fin]; omega)
  have hf_lp : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    simpa only [Measure.restrict_univ] using hf.1
  set v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := hf_lp.toLp f
  have hvf : (v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f := hf_lp.coeFn_toLp
  have hv_gag : TauCeti.RealFracSobolev.gagliardoLIntegral s v =
      gagliardoEnergyOn s Set.univ f := by
    rw [← gagliardoEnergyOn_univ_eq_gagliardoLIntegral hn hs₀ v,
      gagliardoEnergyOn_congr_ae (by simpa using hvf)]
  refine ⟨⟨v, ?_⟩, hvf, hv_gag⟩
  rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier hs₀.le]
  set F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := 𝓕 (Complex.ofRealCLM.compLp v)
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs₀.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  have hfour_eq := TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ v
  rw [hv_gag] at hfour_eq
  have hfour_lt :
      (∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) *
        ‖F ξ‖ₑ ^ 2) < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top
      (TauCeti.RealFracSobolev.gagliardoConst_pos
        (E := EuclideanSpace ℝ (Fin n)) s).ne'] at hfour_eq
    exact hf.2.ne hfour_eq
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
      ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
  simp_rw [hpt]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfour_lt.ne

/-- **Homogeneous fractional Sobolev inequality**: for `n ≥ 2` and `0 < s < 1`, there exists
`C > 0` depending only on `n` and `s` such that every `f` with `MemFracSobolevOn s Set.univ f`
satisfies
`(∫⁻ x, ENNReal.ofReal (|f x| ^ (2 * n / (n - 2 * s)))) ^ ((n - 2 * s) / n) ≤
  ENNReal.ofReal C * gagliardoEnergyOn s Set.univ f`. -/
theorem exists_lintegral_critExp_le_gagliardoEnergyOn_univ {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemFracSobolevOn s Set.univ f →
      (∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * s)))) ^
          (((n : ℝ) - 2 * s) / (n : ℝ)) ≤
        ENNReal.ofReal C * gagliardoEnergyOn s Set.univ f := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n)) (by omega)
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_pos : 0 < (n : ℝ) - 2 * s := by linarith
  have hN : 2 * s < (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by rw [hfin]; linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    PaperLib.RealFracSobolev.exists_eLpNorm_critExp_le_fracSeminormSq
      (E := EuclideanSpace ℝ (Fin n)) hs₀ hN
  set cg : ℝ := (TauCeti.RealFracSobolev.gagliardoConst (EuclideanSpace ℝ (Fin n)) s).toReal
  have hcg_ne_top : TauCeti.RealFracSobolev.gagliardoConst (EuclideanSpace ℝ (Fin n)) s ≠ ⊤ :=
    TauCeti.RealFracSobolev.gagliardoConst_ne_top hs₀ hs₁
  have hcg_pos : 0 < cg :=
    ENNReal.toReal_pos (TauCeti.RealFracSobolev.gagliardoConst_pos s).ne' hcg_ne_top
  refine ⟨C₀ / cg, div_pos hC₀_pos hcg_pos, fun f hf ↦ ?_⟩
  obtain ⟨u, huf, hugag⟩ := exists_realFracSobolev_of_memFracSobolevOn_univ (by omega) hs₀ hs₁ hf
  set q : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2 * s)
  have hq_pos : 0 < q := by positivity
  have hq_crit : PaperLib.RealFracSobolev.critExpENN (EuclideanSpace ℝ (Fin n)) s =
      ENNReal.ofReal q := by
    rw [PaperLib.RealFracSobolev.critExpENN_def, PaperLib.RealFracSobolev.critExp_def, hfin]
  have hmem_q : MemLp u.toLp (ENNReal.ofReal q) volume := by
    rw [← hq_crit]; exact PaperLib.RealFracSobolev.memLp_critExp hs₀ hN u
  have hlint_eq : (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|f x| ^ q)) ^
        (((n : ℝ) - 2 * s) / (n : ℝ)) =
      (eLpNorm u.toLp (ENNReal.ofReal q) volume) ^ (2 : ℝ) := by
    have hcongr : (∫⁻ x, ENNReal.ofReal (|f x| ^ q)) = ∫⁻ x, ‖u.toLp x‖ₑ ^ q :=
      lintegral_congr_ae (huf.mono fun x hx ↦ by
        dsimp only
        rw [← hx, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le])
    rw [hcongr, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable u.toLp),
      ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul]
    congr 1; simp only [q]; field_simp [hn_pos.ne', hsub_pos.ne']
  rw [hlint_eq, ← ENNReal.ofReal_toReal
    (ENNReal.rpow_ne_top_of_nonneg zero_le_two hmem_q.eLpNorm_ne_top),
    ← ENNReal.toReal_rpow, Real.rpow_two, ← hq_crit, ← hugag,
    TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u,
    ← ENNReal.ofReal_toReal hcg_ne_top, ← ENNReal.ofReal_mul hcg_pos.le,
    ← ENNReal.ofReal_mul (div_pos hC₀_pos hcg_pos).le]
  exact ENNReal.ofReal_le_ofReal
    ((hC₀ u).trans_eq (by field_simp [hcg_pos.ne']))

end RealFracSobolevBridge

/-! ### 3. Parabolic Multiplicative Fractional Sobolev Inequalities -/

section ParabolicMultiplicative

/-- Spatial Hölder + homogeneous Sobolev bound for weight exponent `r > 0`. -/
private theorem exists_spatial_multiplicative_lintegral_le {n : ℕ} (hn : 2 ≤ n) {s r : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr : 0 < r) :
    ∃ C > 0, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, MemFracSobolevOn s Set.univ g →
      (∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|g x| ^ (2 + 2 * r * s / (n : ℝ)))) ≤
        ENNReal.ofReal C * gagliardoEnergyOn s Set.univ g *
          (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|g x| ^ r)) ^
            (2 * s / (n : ℝ)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_pos : 0 < (n : ℝ) - 2 * s := by linarith
  obtain ⟨C, hC_pos, hC⟩ := exists_lintegral_critExp_le_gagliardoEnergyOn_univ hn hs₀ hs₁
  refine ⟨C, hC_pos, fun g hg ↦ ?_⟩
  have hg_lp : MemLp g 2 volume := by simpa only [Measure.restrict_univ] using hg.1
  have hg_norm : AEMeasurable (fun x ↦ ENNReal.ofReal |g x|) volume := by
    simpa only [Real.norm_eq_abs] using hg_lp.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
  set q₁ : ℝ := (n : ℝ) / (2 * s)
  set q₂ : ℝ := (n : ℝ) / ((n : ℝ) - 2 * s)
  have hconj : q₁.HolderConjugate q₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (by positivity)).mpr (by linarith), ?_⟩
    simp only [q₁, q₂]
    field_simp [hn_pos.ne', (by positivity : (2 * s) ≠ 0), hsub_pos.ne']
    ring
  have hsplit : ∀ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|g x| ^ (2 + 2 * r * s / (n : ℝ))) =
        ((fun x ↦ ENNReal.ofReal |g x| ^ (2 * r * s / (n : ℝ))) *
          (fun x ↦ ENNReal.ofReal |g x| ^ (2 : ℝ))) x := fun x ↦ by
    rw [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_two, add_comm,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
  simp_rw [hsplit]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (hg_norm.pow_const (2 * r * s / (n : ℝ))) (hg_norm.pow_const (2 : ℝ))
  have hf1_eq : (∫⁻ x, (ENNReal.ofReal |g x| ^ (2 * r * s / (n : ℝ))) ^ q₁) ^ (1 / q₁) =
      (∫⁻ x, ENNReal.ofReal (|g x| ^ r)) ^ (2 * s / (n : ℝ)) := by
    rw [show 1 / q₁ = 2 * s / (n : ℝ) by simp only [q₁, one_div, inv_div]]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_mul, show (2 * r * s / (n : ℝ)) * q₁ = r by
      simp only [q₁]; field_simp [hn_pos.ne', hs₀.ne'],
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  have hf2_eq : (∫⁻ x, (ENNReal.ofReal |g x| ^ (2 : ℝ)) ^ q₂) ^ (1 / q₂) =
      (∫⁻ x, ENNReal.ofReal (|g x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * s)))) ^
        (((n : ℝ) - 2 * s) / (n : ℝ)) := by
    rw [show 1 / q₂ = ((n : ℝ) - 2 * s) / (n : ℝ) by simp only [q₂, one_div, inv_div]]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * q₂ = 2 * (n : ℝ) / ((n : ℝ) - 2 * s) by
      simp only [q₂]; ring, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
  refine hhold.trans ?_
  rw [hf1_eq, hf2_eq, mul_comm]
  gcongr; exact hC g hg

/-- Measurability of `t ↦ gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))` for measurable `f`. -/
private theorem measurable_gagliardoEnergyOn_slice {n : ℕ} (s : ℝ)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun t : ℝ ↦
      gagliardoEnergyOn s Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ f (x, t)) := by
  simp only [gagliardoEnergyOn, Measure.restrict_univ]
  have hK : Measurable fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((f (p.1.2, p.1.1) - f (p.2, p.1.1)) ^ 2 /
        ‖p.1.2 - p.2‖ ^ ((n : ℝ) + 2 * s)) :=
    ((((hf.comp (measurable_fst.snd.prodMk measurable_fst.fst)).sub
      (hf.comp (measurable_snd.prodMk measurable_fst.fst))).pow_const 2).div
      ((measurable_fst.snd.sub measurable_snd).norm.pow_const _)).ennreal_ofReal
  exact hK.lintegral_prod_right'.lintegral_prod_right'

/-- Unified parabolic multiplicative helper for weight exponent `r > 0`. -/
private theorem exists_parabolic_multiplicative_aux {n : ℕ} (hn : 2 ≤ n) {s r : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr : 0 < r) :
    ∃ C > 0, ∀ {I : Set ℝ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      Measurable f →
      (∀ᵐ t ∂volume.restrict I, MemFracSobolevOn s Set.univ (fun x ↦ f (x, t))) →
      (∫⁻ t in I, ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (x, t)| ^ (2 + 2 * r * s / (n : ℝ)))) ≤
        ENNReal.ofReal C *
          (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))) *
          (essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|f (x, t)| ^ r))
            (volume.restrict I)) ^ (2 * s / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_spatial_multiplicative_lintegral_le hn hs₀ hs₁ hr
  refine ⟨C, hC_pos, fun {I f} hf_meas hf_slice ↦ ?_⟩
  set M_ess : ℝ≥0∞ :=
    essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|f (x, t)| ^ r))
      (volume.restrict I)
  have hslice_le : ∀ᵐ t ∂volume.restrict I,
      (∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (x, t)| ^ (2 + 2 * r * s / (n : ℝ)))) ≤
        gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t)) *
          (ENNReal.ofReal C * M_ess ^ (2 * s / (n : ℝ))) := by
    filter_upwards [hf_slice, ENNReal.ae_le_essSup
      (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|f (x, t)| ^ r))] with t ht ht_ess
    refine (hC _ ht).trans ?_
    rw [mul_comm (ENNReal.ofReal C) _, mul_assoc]
    gcongr
  refine (lintegral_mono_ae hslice_le).trans_eq ?_
  rw [lintegral_mul_const _ (measurable_gagliardoEnergyOn_slice s hf_meas)]; ring

private theorem setLIntegral_rpow_eq_univ_of_ae_zero_outside {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U) {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_zero : ∀ᵐ x ∂volume, x ∉ U → g x = 0) :
    (∫⁻ x in U, ENNReal.ofReal (|g x| ^ r)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|g x| ^ r) := by
  have hae : (fun x ↦ ENNReal.ofReal (|g x| ^ r)) =ᵐ[volume.restrict Uᶜ] 0 := by
    filter_upwards [ae_restrict_mem hU.compl, ae_restrict_of_ae hg_zero] with x hxU hx
    simp [hx hxU, Real.zero_rpow hr.ne']
  have hcompl : (∫⁻ x in Uᶜ, ENNReal.ofReal (|g x| ^ r)) = 0 := by
    simp [lintegral_congr_ae hae]
  conv_rhs => rw [← lintegral_add_compl (fun x ↦ ENNReal.ofReal (|g x| ^ r)) hU]
  rw [hcompl, add_zero]

/-- **Parabolic multiplicative fractional Sobolev inequality (`L²`-in-time-sup)**: for `n ≥ 2` and
`0 < s < 1`, there exists `C > 0` depending only on `n` and `s` such that for any measurable
`I : Set ℝ` and measurable `f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ` whose spatial slices belong to
`MemFracSobolevOn s Set.univ` almost everywhere on `I`,
`∫⁻ t in I, ∫⁻ x, |f(x,t)|^{2(n+2s)/n} ≤ C * (∫⁻ t in I, [f(·,t)]_{W^{s,2}}²) *
  (essSup_{t ∈ I} ∫⁻ x, |f(x,t)|²)^{2s/n}`. -/
theorem exists_parabolic_multiplicative_sobolev_l2 {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {I : Set ℝ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      MeasurableSet I → Measurable f →
      (∀ᵐ t ∂volume.restrict I, MemFracSobolevOn s Set.univ (fun x ↦ f (x, t))) →
      (∫⁻ t in I, ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + 2 * s) / (n : ℝ)))) ≤
        ENNReal.ofReal C *
          (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))) *
          (essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|f (x, t)| ^ 2))
            (volume.restrict I)) ^ (2 * s / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_parabolic_multiplicative_aux hn hs₀ hs₁ zero_lt_two
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : 2 * ((n : ℝ) + 2 * s) / (n : ℝ) = 2 + 2 * 2 * s / (n : ℝ) := by field_simp [hn_ne]
  refine ⟨C, hC_pos, fun {I f} hI hf hslice ↦ ?_⟩
  rw [← lintegral_indicator hI]
  simpa only [lintegral_indicator hI, hexp, Real.rpow_two] using hC hf hslice

private theorem toReal_parabolic_bound {A G E : ℝ≥0∞} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hle : A ≤ ENNReal.ofReal C * G * E ^ β) (hG : G < ⊤) (hE : E < ⊤) :
    A < ⊤ ∧ A.toReal ≤ C * G.toReal * E.toReal ^ β := by
  have hrhs_lt : ENNReal.ofReal C * G * E ^ β < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG)
      (ENNReal.rpow_ne_top_of_nonneg hβ hE.ne).lt_top
  refine ⟨hle.trans_lt hrhs_lt, ?_⟩
  have htr := ENNReal.toReal_mono hrhs_lt.ne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow]
    at htr

/-- Real-valued (`toReal`) corollary of `exists_parabolic_multiplicative_sobolev_l2` when the time
Gagliardo integral and `L^∞_t L²_x` essential supremum are finite. -/
theorem exists_parabolic_multiplicative_sobolev_l2_toReal {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {I : Set ℝ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      MeasurableSet I → Measurable f →
      (∀ᵐ t ∂volume.restrict I, MemFracSobolevOn s Set.univ (fun x ↦ f (x, t))) →
      (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))) < ⊤ →
      essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|f (x, t)| ^ 2))
        (volume.restrict I) < ⊤ →
      (∫⁻ t in I, ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + 2 * s) / (n : ℝ)))) < ⊤ ∧
      (∫⁻ t in I, ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + 2 * s) / (n : ℝ)))).toReal ≤
        C * (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))).toReal *
          (essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|f (x, t)| ^ 2))
            (volume.restrict I)).toReal ^ (2 * s / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_parabolic_multiplicative_sobolev_l2 hn hs₀ hs₁
  exact ⟨C, hC_pos, fun hI hf hslice hG hE ↦
    toReal_parabolic_bound hC_pos.le (by positivity) (hC hI hf hslice) hG hE⟩

/-- **`U`-restricted parabolic multiplicative fractional Sobolev inequality (`L²`-in-time-sup)**:
for `n ≥ 2`, `0 < s < 1`, measurable `U : Set (EuclideanSpace ℝ (Fin n))`, measurable `I : Set ℝ`,
and measurable `f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ` whose spatial slices belong to
`MemFracSobolevZero s U` almost everywhere on `I`,
`∫⁻ t in I, ∫⁻ x in U, |f(x,t)|^{2(n+2s)/n} ≤ C * (∫⁻ t in I, [f(·,t)]_{W^{s,2}(ℝⁿ)}²) *
  (essSup_{t ∈ I} ∫⁻ x in U, |f(x,t)|²)^{2s/n}`. -/
theorem exists_parabolic_multiplicative_sobolev_l2_of_memFracSobolevZero {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {U : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
      {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      MeasurableSet U → MeasurableSet I → Measurable f →
      (∀ᵐ t ∂volume.restrict I, MemFracSobolevZero s U (fun x ↦ f (x, t))) →
      (∫⁻ t in I, ∫⁻ x in U,
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + 2 * s) / (n : ℝ)))) ≤
        ENNReal.ofReal C *
          (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))) *
          (essSup (fun t ↦ ∫⁻ x in U, ENNReal.ofReal (|f (x, t)| ^ 2))
            (volume.restrict I)) ^ (2 * s / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_parabolic_multiplicative_sobolev_l2 hn hs₀ hs₁
  refine ⟨C, hC_pos, fun {U I f} hU hI hf hslice ↦ ?_⟩
  have hbound := hC hI hf (hslice.mono fun _ ht ↦ ht.1)
  have hess : essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (|f (x, t)| ^ 2))
        (volume.restrict I) =
      essSup (fun t ↦ ∫⁻ x in U, ENNReal.ofReal (|f (x, t)| ^ 2)) (volume.restrict I) := by
    refine essSup_congr_ae (hslice.mono fun t ht ↦ ?_)
    simpa only [Real.rpow_two] using
      (setLIntegral_rpow_eq_univ_of_ae_zero_outside hU zero_lt_two ht.2).symm
  exact (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _).trans (by rwa [hess] at hbound)

/-- Real-valued (`toReal`) corollary of
`exists_parabolic_multiplicative_sobolev_l2_of_memFracSobolevZero` when the time Gagliardo
integral and `L^∞_t L²_x(U)` essential supremum are finite. -/
theorem exists_parabolic_multiplicative_sobolev_l2_of_memFracSobolevZero_toReal {n : ℕ}
    (hn : 2 ≤ n) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {U : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
      {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      MeasurableSet U → MeasurableSet I → Measurable f →
      (∀ᵐ t ∂volume.restrict I, MemFracSobolevZero s U (fun x ↦ f (x, t))) →
      (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))) < ⊤ →
      essSup (fun t ↦ ∫⁻ x in U, ENNReal.ofReal (|f (x, t)| ^ 2)) (volume.restrict I) < ⊤ →
      (∫⁻ t in I, ∫⁻ x in U,
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + 2 * s) / (n : ℝ)))) < ⊤ ∧
      (∫⁻ t in I, ∫⁻ x in U,
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + 2 * s) / (n : ℝ)))).toReal ≤
        C * (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))).toReal *
          (essSup (fun t ↦ ∫⁻ x in U, ENNReal.ofReal (|f (x, t)| ^ 2))
            (volume.restrict I)).toReal ^ (2 * s / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_parabolic_multiplicative_sobolev_l2_of_memFracSobolevZero hn hs₀ hs₁
  exact ⟨C, hC_pos, fun hU hI hf hslice hG hE ↦
    toReal_parabolic_bound hC_pos.le (by positivity) (hC hU hI hf hslice) hG hE⟩

/-- **Parabolic multiplicative fractional Sobolev inequality (`L¹`-in-time-sup)**: for `n ≥ 2` and
`0 < s < 1`, there exists `C > 0` depending only on `n` and `s` such that for any measurable
`I : Set ℝ` and measurable `f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ` whose spatial slices belong to
`MemFracSobolevOn s Set.univ` almost everywhere on `I`,
`∫⁻ t in I, ∫⁻ x, |f(x,t)|^{2(n+s)/n} ≤ C * (∫⁻ t in I, [f(·,t)]_{W^{s,2}}²) *
  (essSup_{t ∈ I} ∫⁻ x, |f(x,t)|)^{2s/n}`. -/
theorem exists_parabolic_multiplicative_sobolev_l1 {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {I : Set ℝ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      MeasurableSet I → Measurable f →
      (∀ᵐ t ∂volume.restrict I, MemFracSobolevOn s Set.univ (fun x ↦ f (x, t))) →
      (∫⁻ t in I, ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + s) / (n : ℝ)))) ≤
        ENNReal.ofReal C *
          (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))) *
          (essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |f (x, t)|)
            (volume.restrict I)) ^ (2 * s / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_parabolic_multiplicative_aux hn hs₀ hs₁ zero_lt_one
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : 2 * ((n : ℝ) + s) / (n : ℝ) = 2 + 2 * 1 * s / (n : ℝ) := by field_simp [hn_ne]
  refine ⟨C, hC_pos, fun {I f} hI hf hslice ↦ ?_⟩
  rw [← lintegral_indicator hI]
  simpa only [lintegral_indicator hI, hexp, Real.rpow_one] using hC hf hslice

/-- Real-valued (`toReal`) corollary of `exists_parabolic_multiplicative_sobolev_l1` when the time
Gagliardo integral and `L^∞_t L¹_x` essential supremum are finite. -/
theorem exists_parabolic_multiplicative_sobolev_l1_toReal {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {I : Set ℝ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      MeasurableSet I → Measurable f →
      (∀ᵐ t ∂volume.restrict I, MemFracSobolevOn s Set.univ (fun x ↦ f (x, t))) →
      (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))) < ⊤ →
      essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |f (x, t)|)
        (volume.restrict I) < ⊤ →
      (∫⁻ t in I, ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + s) / (n : ℝ)))) < ⊤ ∧
      (∫⁻ t in I, ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + s) / (n : ℝ)))).toReal ≤
        C * (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))).toReal *
          (essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |f (x, t)|)
            (volume.restrict I)).toReal ^ (2 * s / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_parabolic_multiplicative_sobolev_l1 hn hs₀ hs₁
  exact ⟨C, hC_pos, fun hI hf hslice hG hE ↦
    toReal_parabolic_bound hC_pos.le (by positivity) (hC hI hf hslice) hG hE⟩

/-- **`U`-restricted parabolic multiplicative fractional Sobolev inequality (`L¹`-in-time-sup)**:
for `n ≥ 2`, `0 < s < 1`, measurable `U : Set (EuclideanSpace ℝ (Fin n))`, measurable `I : Set ℝ`,
and measurable `f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ` whose spatial slices belong to
`MemFracSobolevZero s U` almost everywhere on `I`,
`∫⁻ t in I, ∫⁻ x in U, |f(x,t)|^{2(n+s)/n} ≤ C * (∫⁻ t in I, [f(·,t)]_{W^{s,2}(ℝⁿ)}²) *
  (essSup_{t ∈ I} ∫⁻ x in U, |f(x,t)|)^{2s/n}`. -/
theorem exists_parabolic_multiplicative_sobolev_l1_of_memFracSobolevZero {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {U : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
      {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      MeasurableSet U → MeasurableSet I → Measurable f →
      (∀ᵐ t ∂volume.restrict I, MemFracSobolevZero s U (fun x ↦ f (x, t))) →
      (∫⁻ t in I, ∫⁻ x in U,
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + s) / (n : ℝ)))) ≤
        ENNReal.ofReal C *
          (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))) *
          (essSup (fun t ↦ ∫⁻ x in U, ENNReal.ofReal |f (x, t)|)
            (volume.restrict I)) ^ (2 * s / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_parabolic_multiplicative_sobolev_l1 hn hs₀ hs₁
  refine ⟨C, hC_pos, fun {U I f} hU hI hf hslice ↦ ?_⟩
  have hbound := hC hI hf (hslice.mono fun _ ht ↦ ht.1)
  have hess : essSup (fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |f (x, t)|)
        (volume.restrict I) =
      essSup (fun t ↦ ∫⁻ x in U, ENNReal.ofReal |f (x, t)|) (volume.restrict I) := by
    refine essSup_congr_ae (hslice.mono fun t ht ↦ ?_)
    simpa only [Real.rpow_one] using
      (setLIntegral_rpow_eq_univ_of_ae_zero_outside hU zero_lt_one ht.2).symm
  exact (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _).trans (by rwa [hess] at hbound)

/-- Real-valued (`toReal`) corollary of
`exists_parabolic_multiplicative_sobolev_l1_of_memFracSobolevZero` when the time Gagliardo
integral and `L^∞_t L¹_x(U)` essential supremum are finite. -/
theorem exists_parabolic_multiplicative_sobolev_l1_of_memFracSobolevZero_toReal {n : ℕ}
    (hn : 2 ≤ n) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {U : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
      {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      MeasurableSet U → MeasurableSet I → Measurable f →
      (∀ᵐ t ∂volume.restrict I, MemFracSobolevZero s U (fun x ↦ f (x, t))) →
      (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))) < ⊤ →
      essSup (fun t ↦ ∫⁻ x in U, ENNReal.ofReal |f (x, t)|) (volume.restrict I) < ⊤ →
      (∫⁻ t in I, ∫⁻ x in U,
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + s) / (n : ℝ)))) < ⊤ ∧
      (∫⁻ t in I, ∫⁻ x in U,
        ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + s) / (n : ℝ)))).toReal ≤
        C * (∫⁻ t in I, gagliardoEnergyOn s Set.univ (fun x ↦ f (x, t))).toReal *
          (essSup (fun t ↦ ∫⁻ x in U, ENNReal.ofReal |f (x, t)|)
            (volume.restrict I)).toReal ^ (2 * s / (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_parabolic_multiplicative_sobolev_l1_of_memFracSobolevZero hn hs₀ hs₁
  exact ⟨C, hC_pos, fun hU hI hf hslice hG hE ↦
    toReal_parabolic_bound hC_pos.le (by positivity) (hC hU hI hf hslice) hG hE⟩

end ParabolicMultiplicative

/-! ### 4. Product-with-Cutoff Full-Space Gagliardo Localization -/

section CutoffGagliardo

/-- Exterior power-kernel scaling bound on `(ball x δ)ᶜ` for `n ≥ 1`, `0 < s`, and `0 < δ`. -/
private theorem setLIntegral_compl_ball_rpow_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs₀ : 0 < s) :
    ∃ C_ext > 0, ∀ (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ}, 0 < δ →
      (∫⁻ y in (ball x δ)ᶜ, ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s))) ≤
        ENNReal.ofReal (C_ext * δ ^ (-(2 * s))) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n)) (by omega)
  have hint_compl : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-((n : ℝ) + 2 * s)))
      (closedBall 0 (1 / 2))ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := EuclideanSpace ℝ (Fin n)) (mu := volume)
      (s := -((n : ℝ) + 2 * s)) (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by rw [hfin]; linarith)
  set I₀ : ℝ≥0∞ := ∫⁻ z in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
    ‖z‖ₑ ^ (-((n : ℝ) + 2 * s))
  have hI₀_lt : I₀ < ⊤ := by
    refine (lintegral_mono_set
      (compl_subset_compl.mpr (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)))).trans_lt ?_
    have heq : (∫⁻ z in (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))ᶜ,
        ‖z‖ₑ ^ (-((n : ℝ) + 2 * s))) =
        ENNReal.ofReal (∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))ᶜ,
          ‖z‖ ^ (-((n : ℝ) + 2 * s))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_compl
        (.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
      refine setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun z hz ↦ ?_
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (by linarith)]
    rw [heq]; exact ENNReal.ofReal_lt_top
  refine ⟨I₀.toReal + 1, by positivity, fun x {δ} hδ ↦ ?_⟩
  have hshift : (∫⁻ y in (ball x δ)ᶜ, ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s))) =
      ∫⁻ z in (ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ, ‖z‖ₑ ^ (-((n : ℝ) + 2 * s)) := by
    rw [← (measurePreserving_add_right volume x).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight x).measurableEmbedding,
      show (fun z : EuclideanSpace ℝ (Fin n) ↦ z + x) ⁻¹' (ball x δ)ᶜ = (ball 0 δ)ᶜ by
        ext z; simp [mem_ball, dist_eq_norm]]
    exact lintegral_congr fun z ↦ by rw [show x - (z + x) = -z by abel, eNorm_neg]
  rw [hshift]
  have hmeas_ind : Measurable
      ((ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ.indicator fun z ↦ ‖z‖ₑ ^ (-((n : ℝ) + 2 * s))) :=
    (measurable_id.eNorm.pow_const _).indicator isOpen_ball.measurableSet.compl
  have hscale := lintegral_map hmeas_ind (measurable_const_smul δ)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
  rw [Measure.map_addHaar_smul volume hδ.ne', hfin, lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr (pow_pos hδ _)), ← Real.rpow_natCast, ← Real.rpow_neg hδ.le,
    smul_eq_mul, lintegral_indicator isOpen_ball.measurableSet.compl] at hscale
  have hind_eq : (fun w : EuclideanSpace ℝ (Fin n) ↦
      ((ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ.indicator
        fun z ↦ ‖z‖ₑ ^ (-((n : ℝ) + 2 * s))) (δ • w)) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
        (fun w ↦ ENNReal.ofReal (δ ^ (-((n : ℝ) + 2 * s))) * ‖w‖ₑ ^ (-((n : ℝ) + 2 * s))) := by
    ext w
    have hmem : δ • w ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ ↔ w ∈ (ball 0 1)ᶜ := by
      simp only [mem_compl_iff, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.le]
      exact not_congr (mul_lt_iff_lt_one_right hδ)
    by_cases hw : w ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ
    · have hw0 : w ≠ 0 := fun h0 ↦ by subst h0; simp [mem_ball] at hw
      rw [indicator_of_mem (hmem.mpr hw), indicator_of_mem hw, eNorm_smul,
        Real.eNorm_eq_ofReal hδ.le,
        ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr hδ).ne' (eNorm_ne_zero.mpr hw0),
        ENNReal.ofReal_rpow_of_pos hδ]
    · rw [indicator_of_notMem (mt hmem.mp hw), indicator_of_notMem hw]
  have hmul_eq : ENNReal.ofReal (δ ^ (n : ℝ)) *
      (ENNReal.ofReal (δ ^ (-(n : ℝ))) *
        ∫⁻ z in (ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ, ‖z‖ₑ ^ (-((n : ℝ) + 2 * s))) =
      ∫⁻ z in (ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ, ‖z‖ₑ ^ (-((n : ℝ) + 2 * s)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
      ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [← hmul_eq, hscale, hind_eq, lintegral_indicator isOpen_ball.measurableSet.compl,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ← Real.rpow_add hδ,
    show (n : ℝ) + -((n : ℝ) + 2 * s) = -(2 * s) by ring, mul_comm]
  change I₀ * ENNReal.ofReal (δ ^ (-(2 * s))) ≤ _
  nth_rw 1 [← ENNReal.ofReal_toReal hI₀_lt.ne]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Pointwise algebraic identity bounding `(v x * ψ x - v y * ψ y) ^ 2` with the sharp
`min (ψ x ^ 2) (ψ y ^ 2)` coefficient. -/
private theorem mul_cutoff_sub_sq_le {vx vy ψx ψy : ℝ} :
    (vx * ψx - vy * ψy) ^ 2 ≤
      2 * (min (ψx ^ 2) (ψy ^ 2) * (vx - vy) ^ 2) +
        2 * (vx ^ 2 + vy ^ 2) * (ψx - ψy) ^ 2 := by
  rcases le_total (ψx ^ 2) (ψy ^ 2) with hle | hle
  · rw [min_eq_left hle, show vx * ψx - vy * ψy = ψx * (vx - vy) + vy * (ψx - ψy) by ring]
    nlinarith [sq_nonneg (ψx * (vx - vy) - vy * (ψx - ψy)), sq_nonneg vx, sq_nonneg (ψx - ψy)]
  · rw [min_eq_right hle, show vx * ψx - vy * ψy = ψy * (vx - vy) + vx * (ψx - ψy) by ring]
    nlinarith [sq_nonneg (ψy * (vx - vy) - vx * (ψx - ψy)), sq_nonneg vy, sq_nonneg (ψx - ψy)]

/-- Pointwise bound on the product-cutoff Gagliardo kernel for `x, y ∈ K`. -/
private theorem cutoff_kernel_le_on_interior {n : ℕ} {s L : ℝ}
    {v ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖) (x y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal ((v x * ψ x - v y * ψ y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) ≤
      2 * ENNReal.ofReal (min (ψ x ^ 2) (ψ y ^ 2) * (v x - v y) ^ 2 /
          ‖x - y‖ ^ ((n : ℝ) + 2 * s)) +
        (ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (v x ^ 2) *
            ‖x - y‖ₑ ^ (2 - ((n : ℝ) + 2 * s)) +
          ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (v y ^ 2) *
            ‖y - x‖ₑ ^ (2 - ((n : ℝ) + 2 * s))) := by
  set α : ℝ := (n : ℝ) + 2 * s
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero]
    exact zero_le
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hmin_nn : 0 ≤ min (ψ x ^ 2) (ψ y ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
    have hlip_sq : (ψ x - ψ y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
      rw [← sq_abs (ψ x - ψ y), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψ_lip x y) 2
    have hnum : (v x * ψ x - v y * ψ y) ^ 2 ≤
        2 * (min (ψ x ^ 2) (ψ y ^ 2) * (v x - v y) ^ 2) +
          (2 * L ^ 2 * v x ^ 2 * ‖x - y‖ ^ 2 + 2 * L ^ 2 * v y ^ 2 * ‖x - y‖ ^ 2) := by
      have h1 := mul_cutoff_sub_sq_le (vx := v x) (vy := v y) (ψx := ψ x) (ψy := ψ y)
      have h2 : 2 * (v x ^ 2 + v y ^ 2) * (ψ x - ψ y) ^ 2 ≤
          2 * (v x ^ 2 + v y ^ 2) * (L ^ 2 * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hlip_sq (by positivity)
      linarith
    have hrpow : ENNReal.ofReal (‖x - y‖ ^ 2 / ‖x - y‖ ^ α) = ‖x - y‖ₑ ^ (2 - α) := by
      rw [div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos,
        ← sub_eq_add_neg, ← ofReal_norm, ← ENNReal.ofReal_rpow_of_pos hpos]
    have hH_eq : ∀ z, ENNReal.ofReal (2 * L ^ 2 * v z ^ 2 * ‖x - y‖ ^ 2 / ‖x - y‖ ^ α) =
        ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (v z ^ 2) * ‖x - y‖ₑ ^ (2 - α) := fun z ↦ by
      rw [show 2 * L ^ 2 * v z ^ 2 * ‖x - y‖ ^ 2 / ‖x - y‖ ^ α =
        (2 * L ^ 2) * v z ^ 2 * (‖x - y‖ ^ 2 / ‖x - y‖ ^ α) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hrpow]
    rw [eNorm_sub_rev y x]
    calc ENNReal.ofReal ((v x * ψ x - v y * ψ y) ^ 2 / ‖x - y‖ ^ α)
        ≤ ENNReal.ofReal ((2 * (min (ψ x ^ 2) (ψ y ^ 2) * (v x - v y) ^ 2) +
            (2 * L ^ 2 * v x ^ 2 * ‖x - y‖ ^ 2 + 2 * L ^ 2 * v y ^ 2 * ‖x - y‖ ^ 2)) /
            ‖x - y‖ ^ α) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hnum (by positivity))
      _ = 2 * ENNReal.ofReal (min (ψ x ^ 2) (ψ y ^ 2) * (v x - v y) ^ 2 / ‖x - y‖ ^ α) +
            (ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (v x ^ 2) * ‖x - y‖ₑ ^ (2 - α) +
              ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (v y ^ 2) * ‖x - y‖ₑ ^ (2 - α)) := by
          rw [add_div, add_div, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity), hH_eq x, hH_eq y,
            mul_div_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- Symmetric decomposition of a double integral over `α × α` across `K` and `Kᶜ` when the kernel
is symmetric and vanishes on `Kᶜ × Kᶜ`. -/
private theorem double_lintegral_split_compl {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {K : Set α} (hK : MeasurableSet K) {G : α → α → ℝ≥0∞}
    (hG_meas : Measurable (Function.uncurry G)) (hG_symm : ∀ x y, G x y = G y x)
    (hG_compl : ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, G x y = 0) :
    (∫⁻ x, ∫⁻ y, G x y ∂μ ∂μ) =
      (∫⁻ x in K, ∫⁻ y in K, G x y ∂μ ∂μ) +
        ((∫⁻ x in K, ∫⁻ y in Kᶜ, G x y ∂μ ∂μ) + (∫⁻ x in K, ∫⁻ y in Kᶜ, G x y ∂μ ∂μ)) := by
  have hin : ∀ x, (∫⁻ y, G x y ∂μ) = (∫⁻ y in K, G x y ∂μ) + (∫⁻ y in Kᶜ, G x y ∂μ) :=
    fun x ↦ (lintegral_add_compl (fun y ↦ G x y) hK).symm
  simp_rw [hin]
  rw [← lintegral_add_compl _ hK]
  have hm1 : Measurable fun x ↦ ∫⁻ y in K, G x y ∂μ := hG_meas.lintegral_prod_right'
  rw [lintegral_add_left hm1, lintegral_add_left hm1]
  have hp4 : (∫⁻ x in Kᶜ, ∫⁻ y in Kᶜ, G x y ∂μ ∂μ) = 0 :=
    setLIntegral_eq_zero hK.compl fun x hx ↦
      setLIntegral_eq_zero hK.compl fun y hy ↦ hG_compl x hx y hy
  have hp3 : (∫⁻ x in Kᶜ, ∫⁻ y in K, G x y ∂μ ∂μ) = ∫⁻ x in K, ∫⁻ y in Kᶜ, G x y ∂μ ∂μ := by
    rw [lintegral_lintegral_swap hG_meas.aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ hG_symm y x
  rw [hp3, hp4]; abel

/-- Abstract double-`lintegral` bound for `G ≤ 2 * M + (H + swap H)` on a SFinite measure. -/
private theorem double_lintegral_le_two_add_swap {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SFinite ν] {G M H : α → α → ℝ≥0∞} {B : ℝ≥0∞}
    (hM : Measurable (Function.uncurry M)) (hH : Measurable (Function.uncurry H))
    (hle : ∀ x y, G x y ≤ 2 * M x y + (H x y + H y x))
    (hH_bound : (∫⁻ x, ∫⁻ y, H x y ∂ν ∂ν) ≤ B) :
    (∫⁻ x, ∫⁻ y, G x y ∂ν ∂ν) ≤ 2 * (∫⁻ x, ∫⁻ y, M x y ∂ν ∂ν) + (B + B) := by
  have hin : ∀ x, (∫⁻ y, (2 * M x y + (H x y + H y x)) ∂ν) =
      2 * (∫⁻ y, M x y ∂ν) + ((∫⁻ y, H x y ∂ν) + (∫⁻ y, H y x ∂ν)) := fun x ↦ by
    have hm_x : Measurable fun y ↦ 2 * M x y :=
      (hM.comp measurable_prodMk_left).const_mul 2
    have hh_x : Measurable fun y ↦ H x y := hH.comp measurable_prodMk_left
    rw [lintegral_add_left hm_x, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_add_left hh_x]
  have hswap : (∫⁻ x, ∫⁻ y, H y x ∂ν ∂ν) = ∫⁻ x, ∫⁻ y, H x y ∂ν ∂ν :=
    lintegral_lintegral_swap (hH.comp measurable_swap).aemeasurable
  calc (∫⁻ x, ∫⁻ y, G x y ∂ν ∂ν)
      ≤ ∫⁻ x, ∫⁻ y, (2 * M x y + (H x y + H y x)) ∂ν ∂ν :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hle x y
    _ = 2 * (∫⁻ x, ∫⁻ y, M x y ∂ν ∂ν) +
          ((∫⁻ x, ∫⁻ y, H x y ∂ν ∂ν) + (∫⁻ x, ∫⁻ y, H y x ∂ν ∂ν)) := by
        have hm2 : Measurable fun x ↦ 2 * ∫⁻ y, M x y ∂ν :=
          hM.lintegral_prod_right'.const_mul 2
        have hh1 : Measurable fun x ↦ ∫⁻ y, H x y ∂ν := hH.lintegral_prod_right'
        simp_rw [hin]
        rw [lintegral_add_left hm2, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_add_left hh1]
    _ ≤ 2 * (∫⁻ x, ∫⁻ y, M x y ∂ν ∂ν) + (B + B) := by
        rw [hswap]; exact add_le_add_right (add_le_add hH_bound hH_bound) _

/-- Exterior `K × Kᶜ` Gagliardo bound for a product `v * ψ` with `0 ≤ ψ ≤ 1` and `δ`-separated
support `tsupport ψ ⊆ K₀ ⊆ K`. -/
private theorem cutoff_exterior_lintegral_le {n : ℕ} {s δ C_ext : ℝ}
    {K₀ K : Set (EuclideanSpace ℝ (Fin n))} {v ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : MeasurableSet K) (hψ_bdd : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (htsupp : tsupport ψ ⊆ K₀) (hK₀K : K₀ ⊆ K)
    (hsep : ∀ x ∈ K₀, ∀ y ∉ K, δ ≤ ‖x - y‖) (hδ : 0 < δ)
    (hC_ext : ∀ x : EuclideanSpace ℝ (Fin n), 0 < δ →
      (∫⁻ y in (ball x δ)ᶜ, ‖x - y‖ₑ ^ (-((n : ℝ) + 2 * s))) ≤
        ENNReal.ofReal (C_ext * δ ^ (-(2 * s)))) (hs₀ : 0 < s) :
    (∫⁻ x in K, ∫⁻ y in Kᶜ,
        ENNReal.ofReal ((v x * ψ x - v y * ψ y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))) ≤
      ENNReal.ofReal (C_ext * δ ^ (-(2 * s))) * ∫⁻ x in K, ENNReal.ofReal (v x ^ 2) := by
  set α : ℝ := (n : ℝ) + 2 * s
  have hψ_zero : ∀ x ∉ K₀, ψ x = 0 := fun x hxK₀ ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hxK₀ (htsupp hmem)
  have hin_bound : ∀ x ∈ K,
      (∫⁻ y in Kᶜ, ENNReal.ofReal ((v x * ψ x - v y * ψ y) ^ 2 / ‖x - y‖ ^ α)) ≤
        ENNReal.ofReal (C_ext * δ ^ (-(2 * s))) * ENNReal.ofReal (v x ^ 2) := fun x _ ↦ by
    by_cases hxK₀ : x ∈ K₀
    · have hsub : Kᶜ ⊆ (ball x δ)ᶜ := fun y hyK hyB ↦
        not_le_of_gt (by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hyB) (hsep x hxK₀ y hyK)
      have hpt : ∀ y ∈ Kᶜ,
          ENNReal.ofReal ((v x * ψ x - v y * ψ y) ^ 2 / ‖x - y‖ ^ α) ≤
            ENNReal.ofReal (v x ^ 2) * ‖x - y‖ₑ ^ (-α) := fun y hyK ↦ by
        rw [hψ_zero y (fun hy0 ↦ hyK (hK₀K hy0)), mul_zero, sub_zero]
        by_cases hxy : x = y
        · subst hxy; simp [Real.zero_rpow (by dsimp [α]; positivity : α ≠ 0)]
        · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          have hw_le : (v x * ψ x) ^ 2 ≤ v x ^ 2 := by
            rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _)
              (by nlinarith [(hψ_bdd x).1, (hψ_bdd x).2])
          rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le, ENNReal.ofReal_mul (sq_nonneg _),
            ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
          gcongr
      calc (∫⁻ y in Kᶜ, ENNReal.ofReal ((v x * ψ x - v y * ψ y) ^ 2 / ‖x - y‖ ^ α))
          ≤ ∫⁻ y in (ball x δ)ᶜ, ENNReal.ofReal (v x ^ 2) * ‖x - y‖ₑ ^ (-α) :=
            (setLIntegral_mono (by fun_prop) hpt).trans (lintegral_mono_set hsub)
        _ = ENNReal.ofReal (v x ^ 2) * ∫⁻ y in (ball x δ)ᶜ, ‖x - y‖ₑ ^ (-α) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (C_ext * δ ^ (-(2 * s))) * ENNReal.ofReal (v x ^ 2) := by
            rw [mul_comm]; have h := hC_ext x hδ; gcongr
    · rw [setLIntegral_eq_zero hK.compl fun y hyK ↦ by
        simp [hψ_zero x hxK₀, hψ_zero y (fun hy0 ↦ hyK (hK₀K hy0))]]
      exact zero_le
  exact (setLIntegral_mono_ae' hK (.of_forall hin_bound)).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

/-- **Product-with-cutoff Gagliardo seminorm estimate**: for `n ≥ 1` and `0 < s < 1`, there exists
`C > 0` depending only on `n` and `s` such that for any measurable `K`, `v`, `ψ` with `0 ≤ ψ ≤ 1`,
`|ψ x - ψ y| ≤ L * ‖x - y‖`, `tsupport ψ ⊆ K₀ ⊆ K`, `δ`-separation `∀ x ∈ K₀, ∀ y ∉ K, δ ≤ ‖x - y‖`
(`δ > 0`), and `K ⊆ Metric.ball x₀ R` (`R > 0`),
`gagliardoEnergyOn s Set.univ (fun x ↦ v x * ψ x) ≤
  2 * ∫⁻ x in K, ∫⁻ y in K, min(ψ x², ψ y²) (v x - v y)² / ‖x - y‖^{n+2s} +
  C * (L² R^{2-2s} + δ^{-2s}) * ∫⁻ x in K, v x²`. -/
theorem exists_gagliardoEnergyOn_univ_mul_cutoff_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {R δ L : ℝ}
      {K₀ K : Set (EuclideanSpace ℝ (Fin n))} {v ψ : EuclideanSpace ℝ (Fin n) → ℝ},
      MeasurableSet K → Measurable v → Measurable ψ →
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      0 ≤ L → (∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖) →
      tsupport ψ ⊆ K₀ → K₀ ⊆ K →
      (∀ x ∈ K₀, ∀ y ∉ K, δ ≤ ‖x - y‖) → 0 < δ →
      K ⊆ Metric.ball x₀ R → 0 < R →
      gagliardoEnergyOn s Set.univ (fun x ↦ v x * ψ x) ≤
        2 * (∫⁻ x in K, ∫⁻ y in K,
          ENNReal.ofReal
            (min (ψ x ^ 2) (ψ y ^ 2) * (v x - v y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))) +
        ENNReal.ofReal (C * (L ^ 2 * R ^ (2 - 2 * s) + δ ^ (-(2 * s)))) *
          ∫⁻ x in K, ENNReal.ofReal (v x ^ 2) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨C_ext, hC_ext_pos, hC_ext⟩ := setLIntegral_compl_ball_rpow_le (n := n) hn hs₀
  set C_ball : ℝ := (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
    ((2 : ℝ) ^ (2 - 2 * s) / (2 - 2 * s))
  have hC_ball_nn : 0 ≤ C_ball :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)
      (div_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith))
  set C : ℝ := 4 * C_ball + 2 * C_ext + 1
  refine ⟨C, by positivity,
    fun {x₀ R δ L K₀ K v ψ} hK hv hψ hψ_bdd hL hψ_lip htsupp hK₀K hsep hδ hKB hR ↦ ?_⟩
  set α : ℝ := (n : ℝ) + 2 * s
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v x * ψ x
  have hw_compl : ∀ x ∈ Kᶜ, w x = 0 := fun x hxK ↦ by
    have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hK₀K (htsupp hm))
    simp [w, h0]
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x y ↦ ENNReal.ofReal ((w x - w y) ^ 2 / ‖x - y‖ ^ α)
  have hG_symm : ∀ x y, G x y = G y x := fun x y ↦ by
    dsimp only [G]; rw [show (w x - w y) ^ 2 = (w y - w x) ^ 2 by ring, norm_sub_rev]
  have hG_meas : Measurable (Function.uncurry G) :=
    (((((hv.mul hψ).comp measurable_fst).sub ((hv.mul hψ).comp measurable_snd)).pow_const 2).div
      ((measurable_fst.sub measurable_snd).norm.pow_const α)).ennreal_ofReal
  dsimp only [gagliardoEnergyOn]; simp only [Measure.restrict_univ]
  change (∫⁻ x, ∫⁻ y, G x y) ≤ _
  rw [double_lintegral_split_compl hK hG_meas hG_symm fun x hx y hy ↦ by
    simp [G, hw_compl x hx, hw_compl y hy]]
  set Iv : ℝ≥0∞ := ∫⁻ x in K, ENNReal.ofReal (v x ^ 2)
  set J_min : ℝ≥0∞ := ∫⁻ x in K, ∫⁻ y in K,
    ENNReal.ofReal (min (ψ x ^ 2) (ψ y ^ 2) * (v x - v y) ^ 2 / ‖x - y‖ ^ α)
  have hp2 : (∫⁻ x in K, ∫⁻ y in Kᶜ, G x y) ≤ ENNReal.ofReal (C_ext * δ ^ (-(2 * s))) * Iv :=
    cutoff_exterior_lintegral_le hK hψ_bdd htsupp hK₀K hsep hδ (fun x hd ↦ hC_ext x hd) hs₀
  have hball_int : ∀ x ∈ K, (∫⁻ y in K, ‖x - y‖ₑ ^ (2 - α)) ≤
      ENNReal.ofReal (C_ball * R ^ (2 - 2 * s)) := fun x hxK ↦ by
    have hsub_cb : K ⊆ closedBall x (2 * R) := fun y hyK ↦ by
      rw [mem_closedBall]
      linarith [dist_triangle y x₀ x, dist_comm x₀ x, mem_ball.mp (hKB hxK), mem_ball.mp (hKB hyK)]
    refine (lintegral_mono_set hsub_cb).trans_eq ?_
    rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow (mu := volume)
      (by rw [hfin]; dsimp only [α]; linarith) (by positivity) x, hfin,
      show (n : ℝ) + (2 - α) = 2 - 2 * s by dsimp only [α]; ring]
    congr 1; rw [Real.mul_rpow zero_le_two hR.le]; dsimp only [C_ball]; ring
  have hp1 : (∫⁻ x in K, ∫⁻ y in K, G x y) ≤
      2 * J_min + ENNReal.ofReal (4 * C_ball * L ^ 2 * R ^ (2 - 2 * s)) * Iv := by
    set H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (v x ^ 2) * ‖x - y‖ₑ ^ (2 - α)
    have hH_meas : Measurable (Function.uncurry H) :=
      ((((hv.comp measurable_fst).pow_const 2).ennreal_ofReal.const_mul _).mul
        ((measurable_fst.sub measurable_snd).eNorm.pow_const _))
    have hin_H : ∀ x ∈ K, (∫⁻ y in K, H x y) ≤
        ENNReal.ofReal (2 * C_ball * L ^ 2 * R ^ (2 - 2 * s)) * ENNReal.ofReal (v x ^ 2) :=
      fun x hxK ↦ by
        dsimp only [H]
        rw [lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        refine (mul_le_mul_right (hball_int x hxK) _).trans_eq ?_
        rw [mul_right_comm (ENNReal.ofReal (2 * L ^ 2)), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    have hH_int : (∫⁻ x in K, ∫⁻ y in K, H x y) ≤
        ENNReal.ofReal (2 * C_ball * L ^ 2 * R ^ (2 - 2 * s)) * Iv :=
      (setLIntegral_mono_ae' hK (.of_forall hin_H)).trans_eq
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    set M_ker : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal (min (ψ x ^ 2) (ψ y ^ 2) * (v x - v y) ^ 2 / ‖x - y‖ ^ α)
    have hM_meas : Measurable (Function.uncurry M_ker) :=
      (((((hψ.comp measurable_fst).pow_const 2).min ((hψ.comp measurable_snd).pow_const 2)).mul
        (((hv.comp measurable_fst).sub (hv.comp measurable_snd)).pow_const 2)).div
        ((measurable_fst.sub measurable_snd).norm.pow_const α)).ennreal_ofReal
    refine (double_lintegral_le_two_add_swap (volume.restrict K) hM_meas hH_meas
      (cutoff_kernel_le_on_interior hψ_lip) hH_int).trans_eq ?_
    change 2 * J_min + _ = _
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; congr 1; ring
  have hcoeff_le : 4 * C_ball * L ^ 2 * R ^ (2 - 2 * s) + 2 * (C_ext * δ ^ (-(2 * s))) ≤
      C * (L ^ 2 * R ^ (2 - 2 * s) + δ ^ (-(2 * s))) := by
    have h1 : 0 ≤ L ^ 2 * R ^ (2 - 2 * s) :=
      mul_nonneg (pow_nonneg hL 2) (Real.rpow_nonneg hR.le _)
    have h2 : 0 ≤ δ ^ (-(2 * s)) := Real.rpow_nonneg hδ.le _
    dsimp only [C]; nlinarith
  calc (∫⁻ x in K, ∫⁻ y in K, G x y) +
        ((∫⁻ x in K, ∫⁻ y in Kᶜ, G x y) + (∫⁻ x in K, ∫⁻ y in Kᶜ, G x y))
      ≤ (2 * J_min + ENNReal.ofReal (4 * C_ball * L ^ 2 * R ^ (2 - 2 * s)) * Iv) +
        (ENNReal.ofReal (C_ext * δ ^ (-(2 * s))) * Iv +
          ENNReal.ofReal (C_ext * δ ^ (-(2 * s))) * Iv) := add_le_add hp1 (add_le_add hp2 hp2)
    _ = 2 * J_min +
          ENNReal.ofReal (4 * C_ball * L ^ 2 * R ^ (2 - 2 * s) + 2 * (C_ext * δ ^ (-(2 * s)))) *
            Iv := by
        rw [add_assoc, ← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; congr 1; ring
    _ ≤ 2 * J_min + ENNReal.ofReal (C * (L ^ 2 * R ^ (2 - 2 * s) + δ ^ (-(2 * s)))) * Iv := by
        have h := ENNReal.ofReal_le_ofReal hcoeff_le; gcongr

/-- Corollary of `exists_gagliardoEnergyOn_univ_mul_cutoff_le` bounding the weighted interior term
by `2 * gagliardoEnergyOn s K v` via `min (ψ x ^ 2) (ψ y ^ 2) ≤ 1`, and recording
`MemFracSobolevZero s K (fun x ↦ v x * ψ x)` whenever `MemFracSobolevOn s K v`. -/
theorem exists_gagliardoEnergyOn_univ_mul_cutoff_le_gagliardoEnergyOn {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {R δ L : ℝ}
      {K₀ K : Set (EuclideanSpace ℝ (Fin n))} {v ψ : EuclideanSpace ℝ (Fin n) → ℝ},
      MeasurableSet K → Measurable v → Measurable ψ →
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      0 ≤ L → (∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖) →
      tsupport ψ ⊆ K₀ → K₀ ⊆ K →
      (∀ x ∈ K₀, ∀ y ∉ K, δ ≤ ‖x - y‖) → 0 < δ →
      K ⊆ Metric.ball x₀ R → 0 < R →
      gagliardoEnergyOn s Set.univ (fun x ↦ v x * ψ x) ≤
        2 * gagliardoEnergyOn s K v +
          ENNReal.ofReal (C * (L ^ 2 * R ^ (2 - 2 * s) + δ ^ (-(2 * s)))) *
            ∫⁻ x in K, ENNReal.ofReal (v x ^ 2) ∧
        (MemFracSobolevOn s K v → MemFracSobolevZero s K (fun x ↦ v x * ψ x)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_gagliardoEnergyOn_univ_mul_cutoff_le hn hs₀ hs₁
  refine ⟨C, hC_pos,
    fun {x₀ R δ L K₀ K v ψ} hK hv hψ hψ_bdd hL hψ_lip htsupp hK₀K hsep hδ hKB hR ↦ ?_⟩
  have hmain := hC hK hv hψ hψ_bdd hL hψ_lip htsupp hK₀K hsep hδ hKB hR
  have hmin_le : (∫⁻ x in K, ∫⁻ y in K,
      ENNReal.ofReal (min (ψ x ^ 2) (ψ y ^ 2) * (v x - v y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))) ≤
      gagliardoEnergyOn s K v := by
    dsimp only [gagliardoEnergyOn]
    refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    have hψ1 : min (ψ x ^ 2) (ψ y ^ 2) ≤ 1 :=
      (min_le_left _ _).trans (by nlinarith [(hψ_bdd x).1, (hψ_bdd x).2])
    exact mul_le_of_le_one_left (sq_nonneg _) hψ1
  have hbound : gagliardoEnergyOn s Set.univ (fun x ↦ v x * ψ x) ≤
      2 * gagliardoEnergyOn s K v +
        ENNReal.ofReal (C * (L ^ 2 * R ^ (2 - 2 * s) + δ ^ (-(2 * s)))) *
          ∫⁻ x in K, ENNReal.ofReal (v x ^ 2) :=
    hmain.trans (by gcongr)
  refine ⟨hbound, fun hv_sob ↦ ?_⟩
  have hψ_zero : ∀ x ∉ K, ψ x = 0 := fun x hxK ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hxK (hK₀K (htsupp hmem))
  have hw_ind : (fun x ↦ v x * ψ x) = K.indicator (fun x ↦ v x * ψ x) := by
    ext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hψ_zero x hx, mul_zero]
  have hw_lp_K : MemLp (fun x ↦ v x * ψ x) 2 (volume.restrict K) := by
    refine hv_sob.1.mono (hv.mul hψ).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_bdd x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hψ_bdd x).2
  have hw_lp : MemLp (fun x ↦ v x * ψ x) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ, hw_ind]
    exact (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hw_lp_K
  have hv2_lt : (∫⁻ x in K, ENNReal.ofReal (v x ^ 2)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hv_sob.1.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hgag_lt : gagliardoEnergyOn s Set.univ (fun x ↦ v x * ψ x) < ⊤ :=
    hbound.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hv_sob.2,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv2_lt⟩)
  exact ⟨⟨hw_lp, hgag_lt⟩, .of_forall fun x hxK ↦ by dsimp only; rw [hψ_zero x hxK, mul_zero]⟩

end CutoffGagliardo

/-! ### 5. Counterexample for Restricted `K × K` Gagliardo Energy and Non-Vacuity Witnesses -/

section CounterexampleAndWitnesses

/-- For any `s : ℝ`, `x₀ : EuclideanSpace ℝ (Fin n)`, and `ρ : ℝ`, the strictly interior
Gagliardo energy of the cube indicator `1_{K_ρ(x₀)}` on `K = openCube x₀ ρ` vanishes because
`1_K` is constant `1` on `K`. -/
theorem gagliardoEnergyOn_indicator_openCube_eq_zero {n : ℕ} (s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    gagliardoEnergyOn s (openCube x₀ ρ) ((openCube x₀ ρ).indicator (fun _ ↦ (1 : ℝ))) = 0 := by
  refine setLIntegral_eq_zero (measurableSet_openCube x₀ ρ) fun x hx ↦
    setLIntegral_eq_zero (measurableSet_openCube x₀ ρ) fun y hy ↦ ?_
  simp [indicator_of_mem hx, indicator_of_mem hy]

private theorem setLIntegral_openCube_coord_rpow_lt_top {m : ℕ} {s : ℝ}
    (hs_half : s < 1 / 2) (x₀ : EuclideanSpace ℝ (Fin (m + 1))) {ρ : ℝ} (hρ : 0 < ρ)
    (i : Fin (m + 1)) :
    (∫⁻ x in openCube x₀ ρ,
      ENNReal.ofReal ((ρ - (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s))) +
        ENNReal.ofReal ((ρ + (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s)))) < ⊤ := by
  set e : ℝ × (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  set S₁ : Set ℝ := Ioo (x₀.ofLp i - ρ) (x₀.ofLp i + ρ)
  set S₂ : Set (Fin m → ℝ) :=
    Set.univ.pi (fun k : Fin m ↦
      Ioo (x₀.ofLp (i.succAbove k) - ρ) (x₀.ofLp (i.succAbove k) + ρ))
  have hpre : e ⁻¹' openCube x₀ ρ ⊆ S₁ ×ˢ S₂ := by
    rintro ⟨a, u'⟩ hmem
    rw [mem_preimage, mem_openCube_iff] at hmem
    refine ⟨?_, fun k _ ↦ ?_⟩
    · have hi := abs_sub_lt_iff.mp (by simpa [e] using hmem.2 i)
      exact ⟨by linarith [hi.1, hi.2], by linarith [hi.1, hi.2]⟩
    · have hk := abs_sub_lt_iff.mp (by simpa [e] using hmem.2 (i.succAbove k))
      exact ⟨by linarith [hk.1, hk.2], by linarith [hk.1, hk.2]⟩
  set g : ℝ → ℝ≥0∞ := fun a ↦
    ENNReal.ofReal ((ρ - (a - x₀.ofLp i)) ^ (-(2 * s))) +
      ENNReal.ofReal ((ρ + (a - x₀.ofLp i)) ^ (-(2 * s)))
  have hg_meas : Measurable g := by fun_prop
  have he_app : (fun p : ℝ × (Fin m → ℝ) ↦
      ENNReal.ofReal ((ρ - ((e p).ofLp i - x₀.ofLp i)) ^ (-(2 * s))) +
        ENNReal.ofReal ((ρ + ((e p).ofLp i - x₀.ofLp i)) ^ (-(2 * s)))) = fun p ↦ g p.1 := by
    ext ⟨a, u'⟩; simp [e, g]
  have h1d_cb : ∀ c : ℝ, S₁ ⊆ closedBall c (2 * ρ) →
      (∫⁻ a in S₁, ‖c - a‖ₑ ^ (-(2 * s))) < ⊤ := fun c hsub ↦ by
    refine (lintegral_mono_set hsub).trans_lt ?_
    rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow (mu := volume)
      (by simp; linarith) (by positivity) c]
    exact ENNReal.ofReal_lt_top
  have h1d : (∫⁻ a in S₁, g a) < ⊤ := by
    have hplus : (∫⁻ a in S₁, ENNReal.ofReal ((ρ - (a - x₀.ofLp i)) ^ (-(2 * s)))) < ⊤ := by
      have hcongr : (∫⁻ a in S₁, ENNReal.ofReal ((ρ - (a - x₀.ofLp i)) ^ (-(2 * s)))) =
          ∫⁻ a in S₁, ‖(x₀.ofLp i + ρ) - a‖ₑ ^ (-(2 * s)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun a ha ↦ by
          have hpos : 0 < x₀.ofLp i + ρ - a := by linarith [ha.2]
          rw [show ρ - (a - x₀.ofLp i) = x₀.ofLp i + ρ - a by ring,
            ← ENNReal.ofReal_rpow_of_pos hpos, Real.eNorm_eq_ofReal hpos.le]
      rw [hcongr]
      exact h1d_cb _ fun a ha ↦ by
        rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ha.1, ha.2]
    have hminus : (∫⁻ a in S₁, ENNReal.ofReal ((ρ + (a - x₀.ofLp i)) ^ (-(2 * s)))) < ⊤ := by
      have hcongr : (∫⁻ a in S₁, ENNReal.ofReal ((ρ + (a - x₀.ofLp i)) ^ (-(2 * s)))) =
          ∫⁻ a in S₁, ‖(x₀.ofLp i - ρ) - a‖ₑ ^ (-(2 * s)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun a ha ↦ by
          have hpos : 0 < ρ + (a - x₀.ofLp i) := by linarith [ha.1]
          rw [← ENNReal.ofReal_rpow_of_pos hpos, Real.eNorm_eq_ofReal_abs,
            show (x₀.ofLp i - ρ) - a = -(ρ + (a - x₀.ofLp i)) by ring, abs_neg,
            abs_of_pos hpos]
      rw [hcongr]
      exact h1d_cb _ fun a ha ↦ by
        rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ha.1, ha.2]
    rw [lintegral_add_left (by fun_prop)]
    exact ENNReal.add_lt_top.mpr ⟨hplus, hminus⟩
  have hvol_S₂ : volume S₂ < ⊤ := by
    rw [show S₂ = Set.univ.pi _ from rfl, Real.volume_pi_Ioo]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding, he_app]
  refine (lintegral_mono_set hpre).trans_lt ?_
  rw [show (volume : Measure (ℝ × (Fin m → ℝ))).restrict (S₁ ×ˢ S₂) =
      (volume.restrict S₁).prod (volume.restrict S₂) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict],
    lintegral_prod (fun z : ℝ × (Fin m → ℝ) ↦ g z.1) (hg_meas.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, lintegral_mul_const _ hg_meas]
  exact ENNReal.mul_lt_top h1d hvol_S₂

/-- For `1 ≤ n`, `0 < s < 1 / 2`, any center `x₀ : EuclideanSpace ℝ (Fin n)`, and any
half-sidelength `ρ > 0`, the full-space Gagliardo energy of the cube indicator `1_{K_ρ(x₀)}` on
`EuclideanSpace ℝ (Fin n)` is finite. -/
theorem gagliardoEnergyOn_univ_indicator_openCube_lt_top {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs_half : s < 1 / 2) (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    gagliardoEnergyOn s Set.univ ((openCube x₀ ρ).indicator (fun _ ↦ (1 : ℝ))) < ⊤ := by
  revert x₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro x₀
  set K : Set (EuclideanSpace ℝ (Fin (m + 1))) := openCube x₀ ρ
  have hK_meas : MeasurableSet K := measurableSet_openCube x₀ ρ
  set χ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := K.indicator (fun _ ↦ 1)
  have hχ_meas : Measurable χ := measurable_const.indicator hK_meas
  set α : ℝ := ((m + 1 : ℕ) : ℝ) + 2 * s
  set G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ :=
    fun x y ↦ ENNReal.ofReal ((χ x - χ y) ^ 2 / ‖x - y‖ ^ α)
  have hG_meas : Measurable (Function.uncurry G) :=
    ((((hχ_meas.comp measurable_fst).sub (hχ_meas.comp measurable_snd)).pow_const 2).div
      ((measurable_fst.sub measurable_snd).norm.pow_const α)).ennreal_ofReal
  have hG_symm : ∀ x y, G x y = G y x := fun x y ↦ by
    dsimp only [G]; rw [show (χ x - χ y) ^ 2 = (χ y - χ x) ^ 2 by ring, norm_sub_rev]
  dsimp only [gagliardoEnergyOn]; simp only [Measure.restrict_univ]
  change (∫⁻ x, ∫⁻ y, G x y) < ⊤
  rw [double_lintegral_split_compl hK_meas hG_meas hG_symm fun x hx y hy ↦ by
      have hx' : x ∉ K := hx; have hy' : y ∉ K := hy; simp [G, χ, hx', hy'],
    setLIntegral_eq_zero hK_meas fun x hx ↦
      setLIntegral_eq_zero hK_meas fun y hy ↦ by simp [G, χ, hx, hy],
    zero_add]
  obtain ⟨C_ext, hC_ext_pos, hC_ext⟩ :=
    setLIntegral_compl_ball_rpow_le (n := m + 1) (by omega) hs₀
  set d : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ρ - |x.ofLp i - x₀.ofLp i|)
  have hcross_le : ∀ x ∈ K, (∫⁻ y in Kᶜ, G x y) ≤
      ENNReal.ofReal C_ext *
        ∑ i : Fin (m + 1),
          (ENNReal.ofReal ((ρ - (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s))) +
            ENNReal.ofReal ((ρ + (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s)))) := fun x hxK ↦ by
    have hd_pos : 0 < d x := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      sub_pos.mpr ((mem_openCube_iff.mp hxK).2 i)
    have hball_sub : ball x (d x) ⊆ K := fun y hy ↦ mem_openCube_iff.mpr ⟨hρ, fun i ↦ by
      have hdist : |y.ofLp i - x.ofLp i| < d x := by
        calc |y.ofLp i - x.ofLp i| = ‖(y - x).ofLp i‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
          _ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
          _ < d x := by rwa [mem_ball, dist_eq_norm] at hy
      have hdi : d x ≤ ρ - |x.ofLp i - x₀.ofLp i| := Finset.inf'_le _ (Finset.mem_univ i)
      have htri : |y.ofLp i - x₀.ofLp i| ≤ |y.ofLp i - x.ofLp i| + |x.ofLp i - x₀.ofLp i| := by
        simpa [show (y.ofLp i - x.ofLp i) + (x.ofLp i - x₀.ofLp i) = y.ofLp i - x₀.ofLp i by ring]
          using abs_add_le (y.ofLp i - x.ofLp i) (x.ofLp i - x₀.ofLp i)
      linarith⟩
    have hpt : ∀ y ∈ Kᶜ, G x y ≤ ‖x - y‖ₑ ^ (-α) := fun y hyK ↦ by
      have hy' : y ∉ K := hyK; dsimp only [G, χ]
      rw [indicator_of_mem hxK, indicator_of_notMem hy', sub_zero, one_pow, one_div]
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy' (h ▸ hxK))
      rw [← Real.rpow_neg hpos.le, ← ofReal_norm, ← ENNReal.ofReal_rpow_of_pos hpos]
    have h1 : (∫⁻ y in Kᶜ, G x y) ≤ ENNReal.ofReal (C_ext * (d x) ^ (-(2 * s))) :=
      (setLIntegral_mono (by fun_prop) hpt).trans
        ((lintegral_mono_set (compl_subset_compl.mpr hball_sub)).trans (hC_ext x hd_pos))
    have hd_rpow : ENNReal.ofReal ((d x) ^ (-(2 * s))) ≤
        ∑ i : Fin (m + 1),
          (ENNReal.ofReal ((ρ - (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s))) +
            ENNReal.ofReal ((ρ + (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s)))) := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i ↦ ρ - |x.ofLp i - x₀.ofLp i|)
      have hterm : ENNReal.ofReal ((d x) ^ (-(2 * s))) ≤
          ENNReal.ofReal ((ρ - (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s))) +
            ENNReal.ofReal ((ρ + (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s))) := by
        rw [show d x = ρ - |x.ofLp i - x₀.ofLp i| from hi]
        rcases le_total 0 (x.ofLp i - x₀.ofLp i) with hsign | hsign
        · rw [abs_of_nonneg hsign]; exact le_self_add
        · rw [abs_of_nonpos hsign, sub_neg_eq_add]; exact le_add_self
      exact hterm.trans (Finset.single_le_sum (f := fun j : Fin (m + 1) ↦
        ENNReal.ofReal ((ρ - (x.ofLp j - x₀.ofLp j)) ^ (-(2 * s))) +
          ENNReal.ofReal ((ρ + (x.ofLp j - x₀.ofLp j)) ^ (-(2 * s))))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i))
    calc (∫⁻ y in Kᶜ, G x y)
        ≤ ENNReal.ofReal C_ext * ENNReal.ofReal ((d x) ^ (-(2 * s))) := by
          rwa [ENNReal.ofReal_mul hC_ext_pos.le] at h1
      _ ≤ _ := by gcongr
  have hsum_lt : (∫⁻ x in K, ∑ i : Fin (m + 1),
      (ENNReal.ofReal ((ρ - (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s))) +
        ENNReal.ofReal ((ρ + (x.ofLp i - x₀.ofLp i)) ^ (-(2 * s))))) < ⊤ := by
    rw [MeasureTheory.lintegral_finsetSum _ fun i _ ↦ by fun_prop]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦
      setLIntegral_openCube_coord_rpow_lt_top hs_half x₀ hρ i
  have hcross_lt : (∫⁻ x in K, ∫⁻ y in Kᶜ, G x y) < ⊤ :=
    (setLIntegral_mono_ae' hK_meas (.of_forall hcross_le)).trans_lt
      ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum_lt))
  exact ENNReal.add_lt_top.mpr ⟨hcross_lt, hcross_lt⟩

/-- For `1 ≤ n`, `0 < s < 1 / 2`, `x₀ : EuclideanSpace ℝ (Fin n)`, and `0 < ρ`, the cube
indicator `1_{K_ρ(x₀)}` belongs to `MemFracSobolevZero s (openCube x₀ ρ)`. -/
theorem memFracSobolevZero_indicator_openCube {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs₀ : 0 < s)
    (hs_half : s < 1 / 2) (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    MemFracSobolevZero s (openCube x₀ ρ) ((openCube x₀ ρ).indicator (fun _ ↦ (1 : ℝ))) := by
  have hK_meas : MeasurableSet (openCube x₀ ρ) := measurableSet_openCube x₀ ρ
  refine ⟨⟨?_, gagliardoEnergyOn_univ_indicator_openCube_lt_top hn hs₀ hs_half x₀ hρ⟩,
    .of_forall fun x hxK ↦ indicator_of_notMem hxK _⟩
  rw [Measure.restrict_univ, memLp_indicator_iff_restrict hK_meas.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (openCube x₀ ρ)) :=
    ⟨by simp [volume_openCube_of_pos x₀ hρ]⟩
  exact memLp_const 1

/-- **Counterexample for strictly interior `K × K` Gagliardo energy**:
for any `n ≥ 2`, `0 < s < 1`, `x₀ : EuclideanSpace ℝ (Fin n)`, `ρ > 0`, and measurable `I ⊆ ℝ`
with `0 < volume I`, let `K = openCube x₀ ρ`, `χ = 1_K`, and `f = 1_{K × I}`. Then:
* for `0 < s < 1 / 2`, `χ` (and every `t ∈ I` slice of `f`) belongs to `MemFracSobolevZero s K`;
* `gagliardoEnergyOn s K χ = 0` and `gagliardoEnergyOn s K (fun x ↦ f (x, t)) = 0` for all `t`;
* the spatial `L^p(K)` and space-time `L^p(I × K)` integrals equal `(2 * ρ) ^ n > 0` and
  `volume I * (2 * ρ) ^ n > 0` for all `p > 0`;
* consequently no real constant `C ∈ ℝ` satisfies the literal `K × K` spatial critical Sobolev
  inequality or the literal `K × K` `L²`-sup and `L¹`-sup parabolic multiplicative inequalities. -/
theorem restricted_gagliardo_counterexample {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    {I : Set ℝ} (hI : MeasurableSet I) (hI_pos : 0 < volume I) :
    let K : Set (EuclideanSpace ℝ (Fin n)) := openCube x₀ ρ
    let χ : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator (fun _ ↦ 1)
    let f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := (K ×ˢ I).indicator (fun _ ↦ 1)
    (s < 1 / 2 → MemFracSobolevZero s K χ) ∧
      gagliardoEnergyOn s K χ = 0 ∧
      (∀ t : ℝ, gagliardoEnergyOn s K (fun x ↦ f (x, t)) = 0) ∧
      (∀ p : ℝ, 0 < p →
        (∫⁻ x in K, ENNReal.ofReal (|χ x| ^ p)) = ENNReal.ofReal ((2 * ρ) ^ n)) ∧
      (∀ p : ℝ, 0 < p →
        (∫⁻ t in I, ∫⁻ x in K, ENNReal.ofReal (|f (x, t)| ^ p)) =
          volume I * ENNReal.ofReal ((2 * ρ) ^ n)) ∧
      (¬ ∃ C : ℝ,
        (∫⁻ x in K, ENNReal.ofReal (|χ x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * s)))) ≤
          ENNReal.ofReal C * gagliardoEnergyOn s K χ) ∧
      (¬ ∃ C : ℝ,
        (∫⁻ t in I, ∫⁻ x in K,
          ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + 2 * s) / (n : ℝ)))) ≤
          ENNReal.ofReal C * (∫⁻ t in I, gagliardoEnergyOn s K (fun x ↦ f (x, t))) *
            (essSup (fun t ↦ ∫⁻ x in K, ENNReal.ofReal (|f (x, t)| ^ 2))
              (volume.restrict I)) ^ (2 * s / (n : ℝ))) ∧
      (¬ ∃ C : ℝ,
        (∫⁻ t in I, ∫⁻ x in K,
          ENNReal.ofReal (|f (x, t)| ^ (2 * ((n : ℝ) + s) / (n : ℝ)))) ≤
          ENNReal.ofReal C * (∫⁻ t in I, gagliardoEnergyOn s K (fun x ↦ f (x, t))) *
            (essSup (fun t ↦ ∫⁻ x in K, ENNReal.ofReal |f (x, t)|)
              (volume.restrict I)) ^ (2 * s / (n : ℝ))) := by
  intro K χ f
  have hK_meas : MeasurableSet K := measurableSet_openCube x₀ ρ
  have hvol_K : volume K = ENNReal.ofReal ((2 * ρ) ^ n) := volume_openCube_of_pos x₀ hρ
  have hvol_K_pos : 0 < volume K := by rw [hvol_K]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hgag_χ : gagliardoEnergyOn s K χ = 0 := gagliardoEnergyOn_indicator_openCube_eq_zero s x₀ ρ
  have hgag_f : ∀ t : ℝ, gagliardoEnergyOn s K (fun x ↦ f (x, t)) = 0 := fun t ↦
    setLIntegral_eq_zero hK_meas fun x hx ↦ setLIntegral_eq_zero hK_meas fun y hy ↦ by
      by_cases ht : t ∈ I <;> simp [f, hx, hy, ht]
  have hsp_eq : ∀ p : ℝ, 0 < p →
      (∫⁻ x in K, ENNReal.ofReal (|χ x| ^ p)) = ENNReal.ofReal ((2 * ρ) ^ n) := fun p _ ↦ by
    have hcongr : (∫⁻ x in K, ENNReal.ofReal (|χ x| ^ p)) = ∫⁻ _ in K, (1 : ℝ≥0∞) :=
      setLIntegral_congr_fun hK_meas fun x hx ↦ by simp [χ, hx]
    rw [hcongr, lintegral_const, Measure.restrict_apply_univ, hvol_K, one_mul]
  have hpar_eq : ∀ p : ℝ, 0 < p →
      (∫⁻ t in I, ∫⁻ x in K, ENNReal.ofReal (|f (x, t)| ^ p)) =
        volume I * ENNReal.ofReal ((2 * ρ) ^ n) := fun p _ ↦ by
    have hin : ∀ t ∈ I, (∫⁻ x in K, ENNReal.ofReal (|f (x, t)| ^ p)) =
        ENNReal.ofReal ((2 * ρ) ^ n) := fun t ht ↦ by
      have hcongr : (∫⁻ x in K, ENNReal.ofReal (|f (x, t)| ^ p)) = ∫⁻ _ in K, (1 : ℝ≥0∞) :=
        setLIntegral_congr_fun hK_meas fun x hx ↦ by simp [f, hx, ht]
      rw [hcongr, lintegral_const, Measure.restrict_apply_univ, hvol_K, one_mul]
    rw [setLIntegral_congr_fun hI hin, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  refine ⟨fun hs_half ↦ memFracSobolevZero_indicator_openCube (by omega) hs₀ hs_half x₀ hρ,
    hgag_χ, hgag_f, hsp_eq, hpar_eq, ?_, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have hns : 0 < (n : ℝ) - 2 * s := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [hs₁]
    rw [hsp_eq _ (div_pos (by positivity) hns), hgag_χ, mul_zero] at hC
    exact absurd hC (not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
  · rintro ⟨C, hC⟩
    rw [hpar_eq _ (by positivity)] at hC
    simp only [hgag_f, lintegral_zero, mul_zero, zero_mul] at hC
    exact absurd hC (not_le_of_gt (ENNReal.mul_pos hI_pos.ne' (hvol_K ▸ hvol_K_pos.ne')))
  · rintro ⟨C, hC⟩
    rw [hpar_eq _ (by positivity)] at hC
    simp only [hgag_f, lintegral_zero, mul_zero, zero_mul] at hC
    exact absurd hC (not_le_of_gt (ENNReal.mul_pos hI_pos.ne' (hvol_K ▸ hvol_K_pos.ne')))

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exists a non-null function
belonging to `MemFracSobolevZero (1 / 4) (Metric.ball 0 1)` (hence also `MemFracSobolevOn`). -/
private theorem exists_memFracSobolevZero_witness :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      MemFracSobolevZero (1 / 4) (Metric.ball 0 1) f ∧
        MemFracSobolevOn (1 / 4) (Metric.ball 0 1) f ∧
        ¬ (f =ᵐ[volume] 0) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨u, hu_ne, -, hu_zero, -⟩ :=
    PaperLib.RealFracSobolev.exists_nonzero_supported_in_open
      (E := EuclideanSpace ℝ (Fin 2)) (s := 1 / 4) isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
  have hgag : gagliardoEnergyOn (1 / 4) Set.univ u.toLp < ⊤ := by
    rw [gagliardoEnergyOn_univ_eq_gagliardoLIntegral (by omega) (by norm_num),
      TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq (by norm_num) (by norm_num)]
    exact ENNReal.mul_lt_top
      (TauCeti.RealFracSobolev.gagliardoConst_ne_top (by norm_num) (by norm_num)).lt_top
      ENNReal.ofReal_lt_top
  have hm0 : MemFracSobolevZero (1 / 4) (Metric.ball 0 1) u.toLp :=
    ⟨⟨by simpa only [Measure.restrict_univ] using Lp.memLp u.toLp, hgag⟩, hu_zero⟩
  refine ⟨u.toLp, hm0, hm0.memFracSobolevOn, fun hae ↦ hu_ne ?_⟩
  exact PaperLib.RealFracSobolev.ext (Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 volume).symm))

/-- Negative non-vacuity witness for `MemFracSobolevOn` on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_not_memFracSobolevOn_witness :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ¬ MemFracSobolevOn (1 / 4) Set.univ f := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  rcases (memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).mp
      (by simpa only [Measure.restrict_univ] using h.1) with h1 | hfin
  · exact one_ne_zero h1
  · exact (by simp : ¬ (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)) hfin

/-- Negative non-vacuity witness for `MemFracSobolevZero` on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_not_memFracSobolevZero_witness :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ¬ MemFracSobolevZero (1 / 4) (Metric.ball 0 1) f :=
  let ⟨f, hf⟩ := exists_not_memFracSobolevOn_witness
  ⟨f, fun h ↦ hf h.1⟩

end CounterexampleAndWitnesses

end PaperLib.PDE
