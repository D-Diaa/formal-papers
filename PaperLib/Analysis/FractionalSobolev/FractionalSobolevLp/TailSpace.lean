/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalSobolev.PoissonKernel
public import PaperLib.Analysis.PDE.NonlocalPorousMedium.PowerNonlinearity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional `L^{p-1}_{sp}` Tail Spaces, Tail Functionals, and Parabolic Tail Spaces

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E`
equipped with Lebesgue measure `volume`, exponent `1 < p < ∞`, and fractional order `s > 0`,
this module develops the spatial nonlocal tail space `L^{p-1}_{sp}(E)`, the exterior fractional
tail functional `fracTail`, and the parabolic space-time tail space
`L^∞_{\mathrm{loc}}(I; L^{p-1}_{sp}(E))`:

1. **Spatial fractional tail space (`MemTailLpSp p s f`)**:
   consists of a.e. strongly measurable functions `f : E → ℝ` such that
   `x ↦ |f x| ^ (p - 1) / (1 + ‖x‖ ^ (N + s * p))` is Lebesgue integrable on `E`. We establish
   `L^{p-1}_{\mathrm{loc}}(E)` integrability (`1 < p`, `0 < s`), a.e. congruence invariance,
   vector-space closure (`0`, `-f`, `c • f`, `f + g`, `f - g`), inclusion of essentially bounded
   functions, and the signed power bridge `MemTailLpSp.memWeightedLs_porosityPhi` mapping
   `f ∈ L^{p-1}_{sp}(E)` to `porosityPhi (p - 1) ∘ f ∈ L_{sp / 2}(E)`
   (`TauCeti.RealFracSobolev.MemWeightedLs`).
2. **Fractional tail functional (`fracTail p s f x₀ r`)**:
   defined as `(r ^ (s * p) * ∫ x in (ball x₀ r)ᶜ, |f x| ^ (p - 1) / ‖x - x₀‖ ^ (N + s * p))`
   raised to the power `1 / (p - 1)`. We prove nonnegativity, exact `(p - 1)`-power recovery,
   exterior tail integrability for all `f ∈ L^{p-1}_{sp}(E)` (`0 < r`, `1 < p`, `0 < s`), and the
   converse characterization of `MemTailLpSp` from local `(p - 1)`-integrability on a ball together
   with exterior `(ball x₀ r)ᶜ` tail integrability.
3. **Parabolic tail functional and space (`parabolicFracTail`, `MemParabolicTailLpSp`)**:
   time-essential supremum of `fracTail` over `I ⊆ ℝ` and membership in
   `L^∞_{\mathrm{loc}}(I; L^{p-1}_{sp}(E))`, with time-domain monotonicity, space-time a.e.
   congruence invariance via Tonelli/Fubini on `Set.univ ×ˢ I`, inner-regularity extraction of
   a.e. time-slice `MemTailLpSp` membership on measurable (or open) time domains `I ⊆ ℝ`,
   compact-slice essential supremum finiteness, and construction from time-continuous spatially
   bounded families.
4. **Domain-authentic positive and negative witnesses**:
   nontrivial spatial inhabitants (`exists_ne_zero_memTailLpSp`), continuous functions in
   `L^{p-1}_{\mathrm{loc}}(E) \ L^{p-1}_{sp}(E)` (`exists_locallyIntegrable_rpow_not_memTailLpSp`),
   and genuine time-exponential parabolic witnesses (`exists_memParabolicTailLpSp_exp`).

## Main declarations

* `PaperLib.FractionalSobolev.MemTailLpSp`, `PaperLib.FractionalSobolev.memTailLpSp_def`,
  `PaperLib.FractionalSobolev.memTailLpSp_iff`,
  `PaperLib.FractionalSobolev.MemTailLpSp.locallyIntegrable_rpow`,
  `PaperLib.FractionalSobolev.MemTailLpSp.add`,
  `PaperLib.FractionalSobolev.MemTailLpSp.of_bounded`,
  `PaperLib.FractionalSobolev.MemTailLpSp.memWeightedLs_porosityPhi`:
  spatial fractional tail space `L^{p-1}_{sp}(E)`, closure properties, and signed power bridge to
  `TauCeti.RealFracSobolev.MemWeightedLs`.
* `PaperLib.FractionalSobolev.fracTail`, `PaperLib.FractionalSobolev.fracTail_def`,
  `PaperLib.FractionalSobolev.fracTail_nonneg`,
  `PaperLib.FractionalSobolev.fracTail_rpow_sub_one`,
  `PaperLib.FractionalSobolev.integrableOn_tail_of_memTailLpSp`,
  `PaperLib.FractionalSobolev.memTailLpSp_of_integrableOn_ball_compl`:
  exterior fractional tail functional and ball-complement equivalence with `MemTailLpSp`.
* `PaperLib.FractionalSobolev.parabolicFracTail`,
  `PaperLib.FractionalSobolev.parabolicFracTail_def`,
  `PaperLib.FractionalSobolev.MemParabolicTailLpSp`,
  `PaperLib.FractionalSobolev.memParabolicTailLpSp_def`,
  `PaperLib.FractionalSobolev.memParabolicTailLpSp_iff`,
  `PaperLib.FractionalSobolev.MemParabolicTailLpSp.mono_set`,
  `PaperLib.FractionalSobolev.MemParabolicTailLpSp.congr_ae`,
  `PaperLib.FractionalSobolev.MemParabolicTailLpSp.ae_memTailLpSp`,
  `PaperLib.FractionalSobolev.MemParabolicTailLpSp.ae_memTailLpSp_of_isOpen`,
  `PaperLib.FractionalSobolev.MemParabolicTailLpSp.essSup_weighted_lt_top`,
  `PaperLib.FractionalSobolev.MemParabolicTailLpSp.of_continuousOn_time_bounded`:
  parabolic tail functional and `L^∞_{\mathrm{loc}}(I; L^{p-1}_{sp}(E))` API.
* `PaperLib.FractionalSobolev.exists_ne_zero_memTailLpSp`,
  `PaperLib.FractionalSobolev.exists_locallyIntegrable_rpow_not_memTailLpSp`,
  `PaperLib.FractionalSobolev.exists_memParabolicTailLpSp_exp`:
  positive and negative non-vacuity witnesses.

## References

* A. Di Castro, T. Kuusi, and G. Palatucci, *Nonlocal Harnack inequalities*, J. Funct. Anal.
  (2014), `doi:10.1016/j.jfa.2014.05.023`.
* A. Di Castro, T. Kuusi, and G. Palatucci, *Local behavior of fractional p-minimizers*, Ann.
  Inst. H. Poincaré C Anal. Non Linéaire (2015), `doi:10.1016/j.anihpc.2015.04.003`.
* M. Strömqvist, *Harnack's inequality for parabolic nonlocal equations*, Ann. Inst. H. Poincaré C
  Anal. Non Linéaire (2019), `doi:10.1016/j.anihpc.2019.03.003`.
* C. Bucur and E. Valdinoci, *Nonlocal Diffusion and Applications*, Springer (2016),
  `doi:10.1007/978-3-319-28739-3`.
* G. Leoni, *A First Course in Fractional Sobolev Spaces*, American Mathematical Society (2023),
  `doi:10.1090/gsm/229`.
-/

public section

noncomputable section

namespace PaperLib.FractionalSobolev

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Real Topology

section WeightHelpers

private theorem one_le_one_add_norm_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E) (γ : ℝ) :
    1 ≤ 1 + ‖x‖ ^ γ :=
  le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) γ)

private theorem pos_one_add_norm_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E) (γ : ℝ) :
    0 < 1 + ‖x‖ ^ γ :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_norm_rpow x γ)

private theorem add_rpow_le_two_rpow_mul {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have hmax : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have hm_nn : 0 ≤ max a b := ha.trans (le_max_left a b)
  calc (a + b) ^ m
      ≤ (2 * max a b) ^ m := Real.rpow_le_rpow (add_nonneg ha hb) hmax hm
    _ = 2 ^ m * (max a b) ^ m := Real.mul_rpow zero_le_two hm_nn
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two m)
        rcases max_choice a b with h | h
        · rw [h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb m)
        · rw [h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha m)

end WeightHelpers

/-! ### 1. Spatial Fractional Tail Space `L^{p-1}_{sp}(E)` -/

section SpatialTailSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem aestronglyMeasurable_weighted_tail {p s : ℝ} (hp : 1 < p)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable
      (fun x : E ↦ |f x| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))) volume := by
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  have hm_nn : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  have hnum : AEStronglyMeasurable (fun x : E ↦ |f x| ^ (p - 1)) volume :=
    ((Real.continuous_rpow_const hm_nn).comp continuous_abs).comp_aestronglyMeasurable hf
  have hden : Measurable (fun x : E ↦ (1 + ‖x‖ ^ γ)⁻¹) :=
    (measurable_const.add (measurable_norm.pow_const γ)).inv
  exact (hnum.mul hden.aestronglyMeasurable).congr
    (.of_forall fun x ↦ (div_eq_mul_inv (|f x| ^ (p - 1)) _).symm)

/-- Membership in the spatial fractional tail space `L^{p-1}_{sp}(E)`: `f : E → ℝ` is a.e.
strongly measurable with respect to Lebesgue measure `volume` and
`x ↦ |f x| ^ (p - 1) / (1 + ‖x‖ ^ (dim E + s * p))` is Lebesgue integrable on `E`. -/
def MemTailLpSp (p s : ℝ) (f : E → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧
    Integrable
      (fun x : E ↦ |f x| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))) volume

/-- Definitional expansion of `MemTailLpSp`. -/
theorem memTailLpSp_def (p s : ℝ) (f : E → ℝ) :
    MemTailLpSp p s f ↔
      AEStronglyMeasurable f volume ∧
        Integrable
          (fun x : E ↦ |f x| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)))
          volume :=
  Iff.rfl

@[grind =]
theorem memTailLpSp_iff {p s : ℝ} {f : E → ℝ} :
    MemTailLpSp p s f ↔
      AEStronglyMeasurable f volume ∧
        Integrable
          (fun x : E ↦ |f x| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)))
          volume :=
  Iff.rfl

/-- Underlying a.e. strong measurability of a function in `L^{p-1}_{sp}(E)`. -/
theorem MemTailLpSp.aestronglyMeasurable {p s : ℝ} {f : E → ℝ} (hf : MemTailLpSp p s f) :
    AEStronglyMeasurable f volume :=
  hf.1

/-- Global `(1 + ‖x‖ ^ (dim E + s * p))⁻¹`-weighted `(p - 1)`-power integrability of a function in
`L^{p-1}_{sp}(E)`. -/
theorem MemTailLpSp.integrable_weighted {p s : ℝ} {f : E → ℝ} (hf : MemTailLpSp p s f) :
    Integrable
      (fun x : E ↦ |f x| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))) volume :=
  hf.2

/-- Bridge to the weighted `L_s` tail space via `PaperLib.PDE.porosityPhi`: for `1 < p` and
`0 < s`, every `f ∈ L^{p-1}_{sp}(E)` maps under
`x ↦ porosityPhi (p - 1) (f x) = |f x| ^ (p - 2) * f x`
into `TauCeti.RealFracSobolev.MemWeightedLs (s * p / 2)`. -/
theorem MemTailLpSp.memWeightedLs_porosityPhi {p s : ℝ} (hp : 1 < p) (hs : 0 < s) {f : E → ℝ}
    (hf : MemTailLpSp p s f) :
    TauCeti.RealFracSobolev.MemWeightedLs (s * p / 2)
      (fun x : E ↦ PaperLib.PDE.porosityPhi (p - 1) (f x)) := by
  have hm : 0 < p - 1 := sub_pos.mpr hp
  have hexp : (Module.finrank ℝ E : ℝ) + 2 * (s * p / 2) = (Module.finrank ℝ E : ℝ) + s * p := by
    ring
  have hmeas_phi : AEStronglyMeasurable
      (fun x : E ↦ PaperLib.PDE.porosityPhi (p - 1) (f x)) volume :=
    (PaperLib.PDE.continuous_porosityPhi hm).comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [TauCeti.RealFracSobolev.memWeightedLs_iff, hexp]
  refine ⟨hmeas_phi, ?_⟩
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hw : Continuous (fun x : E ↦ (1 + ‖x‖ ^ γ)⁻¹) :=
    (continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hγ_nn)).inv₀
      fun x ↦ (pos_one_add_norm_rpow x γ).ne'
  have hmeas_div : AEStronglyMeasurable
      (fun x : E ↦ PaperLib.PDE.porosityPhi (p - 1) (f x) / (1 + ‖x‖ ^ γ)) volume :=
    (hmeas_phi.mul hw.aestronglyMeasurable).congr
      (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  refine hf.integrable_weighted.mono' hmeas_div (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, PaperLib.PDE.abs_porosityPhi hm,
    abs_of_pos (pos_one_add_norm_rpow x γ)]

/-- Every `f ∈ L^{p-1}_{sp}(E)` (`1 < p`, `0 < s`) has locally integrable `(p - 1)`-th power
`x ↦ |f x| ^ (p - 1)` on `E`. -/
theorem MemTailLpSp.locallyIntegrable_rpow {p s : ℝ} (hp : 1 < p) (hs : 0 < s) {f : E → ℝ}
    (hf : MemTailLpSp p s f) :
    LocallyIntegrable (fun x : E ↦ |f x| ^ (p - 1)) volume := by
  have hm : 0 < p - 1 := sub_pos.mpr hp
  have hs2 : 0 < s * p / 2 := by positivity
  have hloc := (hf.memWeightedLs_porosityPhi hp hs).locallyIntegrable hs2
  rw [locallyIntegrable_iff]
  intro K hK
  exact (hloc.integrableOn_isCompact hK).norm.congr
    (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, PaperLib.PDE.abs_porosityPhi hm])

/-- Almost-everywhere congruence invariance of `MemTailLpSp`. -/
theorem MemTailLpSp.congr_ae {p s : ℝ} {f g : E → ℝ} (hf : MemTailLpSp p s f)
    (hfg : f =ᵐ[volume] g) : MemTailLpSp p s g :=
  ⟨hf.1.congr hfg, hf.2.congr (hfg.mono fun x hx ↦ by dsimp only; rw [hx])⟩

private theorem integrable_inv_one_add_norm_rpow_sp {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    Integrable (fun x : E ↦ 1 / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))) volume := by
  have hs2 : 0 < s * p / 2 := by positivity
  have h1 := TauCeti.RealFracSobolev.memWeightedLs_const (E := E) hs2 1
  have hexp : (Module.finrank ℝ E : ℝ) + 2 * (s * p / 2) = (Module.finrank ℝ E : ℝ) + s * p := by
    ring
  simpa only [TauCeti.RealFracSobolev.memWeightedLs_iff, hexp] using h1.integrable_weighted

/-- The zero function belongs to `L^{p-1}_{sp}(E)` for `1 < p`. -/
theorem MemTailLpSp.zero {p : ℝ} (hp : 1 < p) (s : ℝ) : MemTailLpSp p s (0 : E → ℝ) := by
  have hm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  exact ⟨aestronglyMeasurable_zero, by simp [Real.zero_rpow hm]⟩

theorem memTailLpSp_zero {p : ℝ} (hp : 1 < p) (s : ℝ) : MemTailLpSp p s (0 : E → ℝ) :=
  MemTailLpSp.zero hp s

/-- Closure of `L^{p-1}_{sp}(E)` under pointwise negation. -/
theorem MemTailLpSp.neg {p s : ℝ} {f : E → ℝ} (hf : MemTailLpSp p s f) :
    MemTailLpSp p s (-f) :=
  ⟨hf.1.neg, hf.2.congr (.of_forall fun x ↦ by simp)⟩

theorem memTailLpSp_neg_iff {p s : ℝ} {f : E → ℝ} :
    MemTailLpSp p s (-f) ↔ MemTailLpSp p s f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, MemTailLpSp.neg⟩

/-- Closure of `L^{p-1}_{sp}(E)` under scalar multiplication. -/
theorem MemTailLpSp.smul {p s : ℝ} (c : ℝ) {f : E → ℝ} (hf : MemTailLpSp p s f) :
    MemTailLpSp p s (c • f) := by
  refine ⟨hf.1.const_smul c, (hf.2.const_mul (|c| ^ (p - 1))).congr (.of_forall fun x ↦ ?_)⟩
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f x)), mul_div_assoc]

/-- Closure of `L^{p-1}_{sp}(E)` under pointwise addition (`1 < p`). -/
theorem MemTailLpSp.add {p s : ℝ} (hp : 1 < p) {f g : E → ℝ} (hf : MemTailLpSp p s f)
    (hg : MemTailLpSp p s g) : MemTailLpSp p s (f + g) := by
  have hm : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  refine ⟨hf.1.add hg.1, ?_⟩
  have hdom : Integrable
      (fun x : E ↦ 2 ^ (p - 1) *
        (|f x| ^ (p - 1) / (1 + ‖x‖ ^ γ) + |g x| ^ (p - 1) / (1 + ‖x‖ ^ γ))) volume :=
    (hf.2.add hg.2).const_mul (2 ^ (p - 1))
  refine hdom.mono' (aestronglyMeasurable_weighted_tail hp (hf.1.add hg.1)) (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  have hpos := pos_one_add_norm_rpow x γ
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hpos.le)]
  have htri : |f x + g x| ^ (p - 1) ≤ 2 ^ (p - 1) * (|f x| ^ (p - 1) + |g x| ^ (p - 1)) :=
    (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (f x) (g x)) hm).trans
      (add_rpow_le_two_rpow_mul hm (abs_nonneg _) (abs_nonneg _))
  calc |f x + g x| ^ (p - 1) / (1 + ‖x‖ ^ γ)
      ≤ (2 ^ (p - 1) * (|f x| ^ (p - 1) + |g x| ^ (p - 1))) / (1 + ‖x‖ ^ γ) :=
        div_le_div_of_nonneg_right htri hpos.le
    _ = 2 ^ (p - 1) *
          (|f x| ^ (p - 1) / (1 + ‖x‖ ^ γ) + |g x| ^ (p - 1) / (1 + ‖x‖ ^ γ)) := by
        rw [mul_div_assoc, add_div]

/-- Closure of `L^{p-1}_{sp}(E)` under pointwise subtraction (`1 < p`). -/
theorem MemTailLpSp.sub {p s : ℝ} (hp : 1 < p) {f g : E → ℝ} (hf : MemTailLpSp p s f)
    (hg : MemTailLpSp p s g) : MemTailLpSp p s (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hp hg.neg

/-- Every essentially bounded a.e. strongly measurable function belongs to `L^{p-1}_{sp}(E)`
for `1 < p` and `0 < s`. -/
theorem MemTailLpSp.of_bounded {p s : ℝ} (hp : 1 < p) (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hf_bdd : ∀ᵐ x ∂volume, |f x| ≤ C) :
    MemTailLpSp p s f := by
  have hm : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  set M : ℝ := max C 0
  refine ⟨hf_meas, ?_⟩
  refine ((integrable_inv_one_add_norm_rpow_sp (E := E) hp hs).const_mul (M ^ (p - 1))).mono'
    (aestronglyMeasurable_weighted_tail hp hf_meas) ?_
  filter_upwards [hf_bdd] with x hx
  have hpos := pos_one_add_norm_rpow x γ
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hpos.le)]
  have hxM : |f x| ^ (p - 1) ≤ M ^ (p - 1) :=
    Real.rpow_le_rpow (abs_nonneg _) (hx.trans (le_max_left C 0)) hm
  calc |f x| ^ (p - 1) / (1 + ‖x‖ ^ γ)
      ≤ M ^ (p - 1) / (1 + ‖x‖ ^ γ) := div_le_div_of_nonneg_right hxM hpos.le
    _ = M ^ (p - 1) * (1 / (1 + ‖x‖ ^ γ)) := by ring

/-- Every constant function belongs to `L^{p-1}_{sp}(E)` for `1 < p` and `0 < s`. -/
theorem memTailLpSp_const {p s : ℝ} (hp : 1 < p) (hs : 0 < s) (c : ℝ) :
    MemTailLpSp (E := E) p s (fun _ ↦ c) :=
  MemTailLpSp.of_bounded hp hs aestronglyMeasurable_const (.of_forall fun _ ↦ le_rfl)

end SpatialTailSpace

/-! ### 2. Exterior Fractional Tail Functional `fracTail` -/

section FracTailFunctional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exterior fractional tail functional `Tail(f; x₀, r)` on `E`:
`(r ^ (s * p) * ∫ x in (ball x₀ r)ᶜ, |f x| ^ (p - 1) / ‖x - x₀‖ ^ (dim E + s * p)) ^ (1 / (p - 1))`.
-/
def fracTail (p s : ℝ) (f : E → ℝ) (x₀ : E) (r : ℝ) : ℝ :=
  (r ^ (s * p) *
    ∫ x in (Metric.ball x₀ r)ᶜ,
      |f x| ^ (p - 1) / ‖x - x₀‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) ^ (1 / (p - 1))

/-- Definitional formula for `fracTail`. -/
theorem fracTail_def (p s : ℝ) (f : E → ℝ) (x₀ : E) (r : ℝ) :
    fracTail p s f x₀ r =
      (r ^ (s * p) *
        ∫ x in (Metric.ball x₀ r)ᶜ,
          |f x| ^ (p - 1) / ‖x - x₀‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) ^ (1 / (p - 1)) := by
  rfl

/-- Nonnegativity of `fracTail` for `0 ≤ r`. -/
theorem fracTail_nonneg (p s : ℝ) (f : E → ℝ) (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ fracTail p s f x₀ r := by
  rw [fracTail_def]
  refine Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr _) ?_) _
  exact integral_nonneg fun x ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

@[simp]
theorem fracTail_zero {p : ℝ} (hp : 1 < p) (s : ℝ) (x₀ : E) (r : ℝ) :
    fracTail p s (0 : E → ℝ) x₀ r = 0 := by
  have hm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [fracTail_def]
  simp [Real.zero_rpow hm, Real.zero_rpow (inv_ne_zero hm)]

/-- Raising `fracTail p s f x₀ r` to the power `p - 1` (`1 < p`, `0 ≤ r`) recovers the unrooted
scaled exterior integral. -/
theorem fracTail_rpow_sub_one {p s : ℝ} (hp : 1 < p) {f : E → ℝ} {x₀ : E} {r : ℝ} (hr : 0 ≤ r)
    (hint : IntegrableOn
      (fun x : E ↦ |f x| ^ (p - 1) / ‖x - x₀‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball x₀ r)ᶜ volume) :
    (fracTail p s f x₀ r) ^ (p - 1) =
      r ^ (s * p) *
        ∫ x in (Metric.ball x₀ r)ᶜ,
          |f x| ^ (p - 1) / ‖x - x₀‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) := by
  have hm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hnn : ∀ x : E, 0 ≤ |f x| ^ (p - 1) / ‖x - x₀‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) :=
    fun _ ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_nn : 0 ≤ ∫ x in (Metric.ball x₀ r)ᶜ,
      |f x| ^ (p - 1) / ‖x - x₀‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg hnn),
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]
    exact ENNReal.toReal_nonneg
  have hbase : 0 ≤ r ^ (s * p) *
      ∫ x in (Metric.ball x₀ r)ᶜ,
        |f x| ^ (p - 1) / ‖x - x₀‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) :=
    mul_nonneg (Real.rpow_nonneg hr _) hint_nn
  rw [fracTail_def, ← Real.rpow_mul hbase, one_div_mul_cancel hm, Real.rpow_one]

/-- For `0 < r`, `1 < p`, `0 < s`, and `f ∈ L^{p-1}_{sp}(E)`, the exterior tail integrand
`x ↦ |f x| ^ (p - 1) / ‖x - x₀‖ ^ (dim E + s * p)` is Lebesgue integrable on `(ball x₀ r)ᶜ`. -/
theorem integrableOn_tail_of_memTailLpSp {p s : ℝ} (hp : 1 < p) (hs : 0 < s) {f : E → ℝ}
    (hf : MemTailLpSp p s f) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IntegrableOn
      (fun x : E ↦ |f x| ^ (p - 1) / ‖x - x₀‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball x₀ r)ᶜ volume := by
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hm_nn : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  have hr1 : 0 < min r 1 := lt_min hr zero_lt_one
  set K : ℝ := (min r 1) ^ (-γ) + (1 + (‖x₀‖ + 1) / min r 1) ^ γ
  have hmeas_num : AEStronglyMeasurable (fun x : E ↦ |f x| ^ (p - 1)) volume :=
    ((Real.continuous_rpow_const hm_nn).comp continuous_abs).comp_aestronglyMeasurable hf.1
  have hmeas_den : Measurable (fun x : E ↦ (‖x - x₀‖ ^ γ)⁻¹) :=
    ((measurable_id.sub measurable_const).norm.pow_const γ).inv
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ |f x| ^ (p - 1) / ‖x - x₀‖ ^ γ) (volume.restrict (Metric.ball x₀ r)ᶜ) :=
    ((hmeas_num.mul hmeas_den.aestronglyMeasurable).congr
      (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)).restrict
  refine (hf.integrable_weighted.const_mul K).integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
  have hxr : r ≤ ‖x - x₀‖ := by
    by_contra hlt
    push Not at hlt
    exact hx (by rwa [Metric.mem_ball, dist_eq_norm])
  have hx_min : min r 1 ≤ ‖x - x₀‖ := (min_le_left r 1).trans hxr
  have hdx_pos : 0 < ‖x - x₀‖ := hr1.trans_le hx_min
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity))]
  have hbound_w : 1 + ‖x‖ ^ γ ≤ K * ‖x - x₀‖ ^ γ := by
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add x x₀
    have h1_le : 1 ≤ ‖x - x₀‖ / min r 1 := (one_le_div hr1).mpr hx_min
    have hx_lin : ‖x‖ ≤ (1 + (‖x₀‖ + 1) / min r 1) * ‖x - x₀‖ := by
      have h0 : ‖x₀‖ ≤ ((‖x₀‖ + 1) / min r 1) * ‖x - x₀‖ := by
        calc ‖x₀‖ ≤ (‖x₀‖ + 1) * 1 := by linarith
          _ ≤ (‖x₀‖ + 1) * (‖x - x₀‖ / min r 1) :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = ((‖x₀‖ + 1) / min r 1) * ‖x - x₀‖ := by ring
      linarith
    have hx_pow : ‖x‖ ^ γ ≤ (1 + (‖x₀‖ + 1) / min r 1) ^ γ * ‖x - x₀‖ ^ γ :=
      (Real.rpow_le_rpow (norm_nonneg x) hx_lin hγ_pos.le).trans_eq
        (Real.mul_rpow (by positivity) hdx_pos.le)
    have h1_pow : (1 : ℝ) ≤ (min r 1) ^ (-γ) * ‖x - x₀‖ ^ γ := by
      calc (1 : ℝ) = (min r 1) ^ (-γ) * (min r 1) ^ γ := by
            rw [← Real.rpow_add hr1, neg_add_cancel, Real.rpow_zero]
        _ ≤ (min r 1) ^ (-γ) * ‖x - x₀‖ ^ γ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr1.le hx_min hγ_pos.le) (by positivity)
    dsimp only [K]
    linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hdx_pos γ)
    (pos_one_add_norm_rpow x γ)]
  calc |f x| ^ (p - 1) * (1 + ‖x‖ ^ γ)
      ≤ |f x| ^ (p - 1) * (K * ‖x - x₀‖ ^ γ) :=
        mul_le_mul_of_nonneg_left hbound_w (Real.rpow_nonneg (abs_nonneg _) _)
    _ = K * |f x| ^ (p - 1) * ‖x - x₀‖ ^ γ := by ring

/-- Converse ball-complement characterization of `MemTailLpSp`: if `f : E → ℝ` is a.e. strongly
measurable, `|f| ^ (p - 1)` is integrable on `ball x₀ r` (`0 < r`), and the exterior tail
`|f x| ^ (p - 1) / ‖x - x₀‖ ^ (dim E + s * p)` is integrable on `(ball x₀ r)ᶜ` (`1 < p`, `0 < s`),
then `f ∈ L^{p-1}_{sp}(E)`. -/
theorem memTailLpSp_of_integrableOn_ball_compl {p s : ℝ} (hp : 1 < p) (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hball : IntegrableOn (fun x : E ↦ |f x| ^ (p - 1)) (Metric.ball x₀ r) volume)
    (hcompl : IntegrableOn
      (fun x : E ↦ |f x| ^ (p - 1) / ‖x - x₀‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball x₀ r)ᶜ volume) :
    MemTailLpSp p s f := by
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hmeas_w := aestronglyMeasurable_weighted_tail (s := s) hp hf_meas
  refine ⟨hf_meas, ?_⟩
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball x₀ r)]
  refine IntegrableOn.union ?_ ?_
  · refine hball.mono' hmeas_w.restrict ?_
    filter_upwards with x
    have hpos := pos_one_add_norm_rpow x γ
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hpos.le)]
    exact div_le_self (Real.rpow_nonneg (abs_nonneg _) _) (one_le_one_add_norm_rpow x γ)
  · set C : ℝ := 2 ^ γ * (1 + ‖x₀‖ ^ γ)
    refine (hcompl.const_mul C).mono' hmeas_w.restrict ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
    have hxr : r ≤ ‖x - x₀‖ := by
      by_contra hlt
      push Not at hlt
      exact hx (by rwa [Metric.mem_ball, dist_eq_norm])
    have hdx_pos : 0 < ‖x - x₀‖ := hr.trans_le hxr
    have hpos := pos_one_add_norm_rpow x γ
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hpos.le),
      ← mul_div_assoc, div_le_div_iff₀ hpos (Real.rpow_pos_of_pos hdx_pos γ)]
    have hbound : ‖x - x₀‖ ^ γ ≤ C * (1 + ‖x‖ ^ γ) := by
      calc ‖x - x₀‖ ^ γ
          ≤ (‖x‖ + ‖x₀‖) ^ γ :=
            Real.rpow_le_rpow hdx_pos.le (norm_sub_le x x₀) hγ_pos.le
        _ ≤ 2 ^ γ * (‖x‖ ^ γ + ‖x₀‖ ^ γ) :=
            add_rpow_le_two_rpow_mul hγ_pos.le (norm_nonneg x) (norm_nonneg x₀)
        _ ≤ C * (1 + ‖x‖ ^ γ) := by
            dsimp only [C]
            have h1 : ‖x‖ ^ γ + ‖x₀‖ ^ γ ≤ (1 + ‖x₀‖ ^ γ) * (1 + ‖x‖ ^ γ) := by
              nlinarith [Real.rpow_nonneg (norm_nonneg x) γ, Real.rpow_nonneg (norm_nonneg x₀) γ]
            calc 2 ^ γ * (‖x‖ ^ γ + ‖x₀‖ ^ γ)
                ≤ 2 ^ γ * ((1 + ‖x₀‖ ^ γ) * (1 + ‖x‖ ^ γ)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 2 ^ γ * (1 + ‖x₀‖ ^ γ) * (1 + ‖x‖ ^ γ) := by ring
    calc |f x| ^ (p - 1) * ‖x - x₀‖ ^ γ
        ≤ |f x| ^ (p - 1) * (C * (1 + ‖x‖ ^ γ)) :=
          mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (abs_nonneg _) _)
      _ = C * |f x| ^ (p - 1) * (1 + ‖x‖ ^ γ) := by ring

end FracTailFunctional

/-! ### 3. Parabolic Fractional Tail Functional and Space `L^∞_loc(I; L^{p-1}_{sp}(E))` -/

section ParabolicTailSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Space-time parabolic fractional tail functional `Tail_∞(u; x₀, r, I)`:
the `volume.restrict I`-essential supremum of `t ↦ fracTail p s (u · t) x₀ r`. -/
def parabolicFracTail (p s : ℝ) (u : E → ℝ → ℝ) (x₀ : E) (r : ℝ) (I : Set ℝ) : ℝ :=
  (essSup (fun t : ℝ ↦ ENNReal.ofReal (fracTail p s (fun x ↦ u x t) x₀ r))
    (volume.restrict I)).toReal

/-- Definitional formula for `parabolicFracTail`. -/
theorem parabolicFracTail_def (p s : ℝ) (u : E → ℝ → ℝ) (x₀ : E) (r : ℝ) (I : Set ℝ) :
    parabolicFracTail p s u x₀ r I =
      (essSup (fun t : ℝ ↦ ENNReal.ofReal (fracTail p s (fun x ↦ u x t) x₀ r))
        (volume.restrict I)).toReal := by
  rfl

/-- Nonnegativity of `parabolicFracTail`. -/
theorem parabolicFracTail_nonneg (p s : ℝ) (u : E → ℝ → ℝ) (x₀ : E) (r : ℝ) (I : Set ℝ) :
    0 ≤ parabolicFracTail p s u x₀ r I :=
  ENNReal.toReal_nonneg

@[simp]
theorem parabolicFracTail_zero {p : ℝ} (hp : 1 < p) (s : ℝ) (x₀ : E) (r : ℝ) (I : Set ℝ) :
    parabolicFracTail p s (fun _ _ ↦ 0) x₀ r I = 0 := by
  rw [parabolicFracTail_def]
  simp only [show (fun x : E ↦ (0 : ℝ)) = 0 from rfl, fracTail_zero hp, ENNReal.ofReal_zero]
  have h0 : essSup (fun _ : ℝ ↦ (0 : ℝ≥0∞)) (volume.restrict I) = 0 :=
    ENNReal.essSup_eq_zero_iff.mpr (.of_forall fun _ ↦ rfl)
  rw [h0, ENNReal.toReal_zero]

/-- Membership in the parabolic space-time tail space `L^∞_{\mathrm{loc}}(I; L^{p-1}_{sp}(E))`:
`Function.uncurry u` is a.e. strongly measurable on `Set.univ ×ˢ I`, almost every time slice in `I`
is spatially a.e. strongly measurable on `E`, and on every compact `K ⊆ I` the essential supremum
of the weighted spatial `(p - 1)`-moment is finite. -/
def MemParabolicTailLpSp (p s : ℝ) (I : Set ℝ) (u : E → ℝ → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Set.univ ×ˢ I)) ∧
    (∀ᵐ t ∂volume.restrict I, AEStronglyMeasurable (fun x ↦ u x t) volume) ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ I →
      essSup
        (fun t : ℝ ↦
          ∫⁻ x : E,
            ENNReal.ofReal
              (|u x t| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))))
        (volume.restrict K) < ⊤

/-- Definitional expansion of `MemParabolicTailLpSp`. -/
theorem memParabolicTailLpSp_def (p s : ℝ) (I : Set ℝ) (u : E → ℝ → ℝ) :
    MemParabolicTailLpSp p s I u ↔
      AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Set.univ ×ˢ I)) ∧
        (∀ᵐ t ∂volume.restrict I, AEStronglyMeasurable (fun x ↦ u x t) volume) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ I →
          essSup
            (fun t : ℝ ↦
              ∫⁻ x : E,
                ENNReal.ofReal
                  (|u x t| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))))
            (volume.restrict K) < ⊤ :=
  Iff.rfl

@[grind =]
theorem memParabolicTailLpSp_iff {p s : ℝ} {I : Set ℝ} {u : E → ℝ → ℝ} :
    MemParabolicTailLpSp p s I u ↔
      AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Set.univ ×ˢ I)) ∧
        (∀ᵐ t ∂volume.restrict I, AEStronglyMeasurable (fun x ↦ u x t) volume) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ I →
          essSup
            (fun t : ℝ ↦
              ∫⁻ x : E,
                ENNReal.ofReal
                  (|u x t| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))))
            (volume.restrict K) < ⊤ :=
  Iff.rfl

/-- Restriction of `MemParabolicTailLpSp` to a subset `J ⊆ I`. -/
theorem MemParabolicTailLpSp.mono_set {p s : ℝ} {I J : Set ℝ} {u : E → ℝ → ℝ}
    (hu : MemParabolicTailLpSp p s I u) (hJI : J ⊆ I) :
    MemParabolicTailLpSp p s J u :=
  ⟨hu.1.mono_set (Set.prod_mono Subset.rfl hJI),
    ae_restrict_of_ae_restrict_of_subset hJI hu.2.1,
    fun K hK hKJ ↦ hu.2.2 K hK (hKJ.trans hJI)⟩

/-- Space-time almost-everywhere congruence invariance of `MemParabolicTailLpSp` via Fubini on
`volume.restrict (Set.univ ×ˢ I) = volume.prod (volume.restrict I)`. -/
theorem MemParabolicTailLpSp.congr_ae {p s : ℝ} {I : Set ℝ} {u v : E → ℝ → ℝ}
    (hu : MemParabolicTailLpSp p s I u)
    (huv : Function.uncurry u =ᵐ[volume.restrict (Set.univ ×ˢ I)] Function.uncurry v) :
    MemParabolicTailLpSp p s I v := by
  let _inst : MeasureSpace E := ⟨volume⟩
  have hprod_eq : (volume : Measure (E × ℝ)).restrict (Set.univ ×ˢ I) =
      (volume : Measure E).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod E ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have huv_prod : Function.uncurry u =ᵐ[(volume : Measure E).prod (volume.restrict I)]
      Function.uncurry v := by
    rwa [← hprod_eq]
  have huv_swap :
      (Function.uncurry u ∘ Prod.swap) =ᵐ[(volume.restrict I).prod (volume : Measure E)]
        (Function.uncurry v ∘ Prod.swap) := by
    have hq : QuasiMeasurePreserving Prod.swap
        ((volume.restrict I).prod (volume : Measure E))
        ((volume : Measure E).prod (volume.restrict I)) :=
      ⟨measurable_swap.aemeasurable, by rw [Measure.prod_swap]⟩
    exact hq.ae_eq_comp huv_prod
  have hae_slices : ∀ᵐ t ∂volume.restrict I,
      (fun x : E ↦ u x t) =ᵐ[volume] (fun x : E ↦ v x t) :=
    Measure.ae_ae_of_ae_prod huv_swap
  refine ⟨hu.1.congr huv, ?_, ?_⟩
  · filter_upwards [hu.2.1, hae_slices] with t ht hslice
    exact ht.congr hslice
  · intro K hK hKI
    have hae_K : ∀ᵐ t ∂volume.restrict K,
        (fun x : E ↦ u x t) =ᵐ[volume] (fun x : E ↦ v x t) :=
      ae_restrict_of_ae_restrict_of_subset hKI hae_slices
    have heq_lint :
        (fun t : ℝ ↦ ∫⁻ x : E,
          ENNReal.ofReal
            (|u x t| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)))) =ᵐ[
          volume.restrict K]
        (fun t : ℝ ↦ ∫⁻ x : E,
          ENNReal.ofReal
            (|v x t| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)))) := by
      filter_upwards [hae_K] with t hslice
      exact lintegral_congr_ae (hslice.mono fun x (hx : u x t = v x t) ↦ by dsimp only; rw [hx])
    rw [← essSup_congr_ae heq_lint]
    exact hu.2.2 K hK hKI

/-- Compact-set essential supremum bound for `u ∈ L^∞_{\mathrm{loc}}(I; L^{p-1}_{sp}(E))`. -/
theorem MemParabolicTailLpSp.essSup_weighted_lt_top {p s : ℝ} {I : Set ℝ} {u : E → ℝ → ℝ}
    (hu : MemParabolicTailLpSp p s I u) {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) :
    essSup
      (fun t : ℝ ↦
        ∫⁻ x : E,
          ENNReal.ofReal (|u x t| ^ (p - 1) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))))
      (volume.restrict K) < ⊤ :=
  hu.2.2 K hK hKI

/-- For `1 < p`, any measurable time domain `I ⊆ ℝ` (such as an interval or open set), and
`u ∈ L^∞_{\mathrm{loc}}(I; L^{p-1}_{sp}(E))`, almost every `t ∈ I` satisfies
`MemTailLpSp p s (fun x ↦ u x t)`. -/
theorem MemParabolicTailLpSp.ae_memTailLpSp {p s : ℝ} (hp : 1 < p) {I : Set ℝ}
    (hI : MeasurableSet I) {u : E → ℝ → ℝ} (hu : MemParabolicTailLpSp p s I u) :
    ∀ᵐ t ∂volume.restrict I, MemTailLpSp p s (fun x ↦ u x t) := by
  let _inst : MeasureSpace E := ⟨volume⟩
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  set F : ℝ → ℝ≥0∞ := fun t ↦
    ∫⁻ x : E, ENNReal.ofReal (|u x t| ^ (p - 1) / (1 + ‖x‖ ^ γ))
  have hprod_eq : (volume : Measure (E × ℝ)).restrict (Set.univ ×ˢ I) =
      (volume : Measure E).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod E ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hu_prod : AEStronglyMeasurable (Function.uncurry u)
      ((volume : Measure E).prod (volume.restrict I)) := by
    have h1 := hu.1
    rw [← hprod_eq]
    exact h1
  let v := hu_prod.mk (Function.uncurry u)
  have hv_meas : Measurable v := hu_prod.stronglyMeasurable_mk.measurable
  have hv_ae : Function.uncurry u =ᵐ[(volume : Measure E).prod (volume.restrict I)] v :=
    hu_prod.ae_eq_mk
  have hv_swap_ae :
      (Function.uncurry u ∘ Prod.swap) =ᵐ[(volume.restrict I).prod (volume : Measure E)]
        (v ∘ Prod.swap) := by
    have hq : QuasiMeasurePreserving Prod.swap
        ((volume.restrict I).prod (volume : Measure E))
        ((volume : Measure E).prod (volume.restrict I)) :=
      ⟨measurable_swap.aemeasurable, by rw [Measure.prod_swap]⟩
    exact hq.ae_eq_comp hv_ae
  have hv_slices : ∀ᵐ t ∂volume.restrict I,
      (fun x : E ↦ u x t) =ᵐ[volume] (fun x : E ↦ v (x, t)) :=
    Measure.ae_ae_of_ae_prod hv_swap_ae
  let G : ℝ × E → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (|v (w.2, w.1)| ^ (p - 1) / (1 + ‖w.2‖ ^ γ))
  have hG_meas : Measurable G := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((continuous_abs.measurable.comp (hv_meas.comp measurable_swap)).pow_const _).div
      (measurable_const.add (measurable_snd.norm.pow_const γ))
  let M : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ x : E, G (t, x)
  have hM_meas : Measurable M := hG_meas.lintegral_prod_right'
  have hFM_ae : F =ᵐ[volume.restrict I] M := by
    filter_upwards [hv_slices] with t ht
    exact lintegral_congr_ae (ht.mono fun x (hx : u x t = v (x, t)) ↦ by
      dsimp only [G]; rw [hx])
  set N : Set ℝ := {t : ℝ | F t ≠ M t} ∩ I
  have hN_zero : volume N = 0 := by
    have hFM_not : (volume.restrict I) {t : ℝ | F t ≠ M t} = 0 := ae_iff.mp hFM_ae
    rwa [Measure.restrict_apply' hI] at hFM_not
  obtain ⟨N₀, hNN₀, hN₀_meas, hN₀_zero⟩ := exists_measurable_superset_of_null hN_zero
  set S : Set ℝ := ({t : ℝ | M t = ⊤} ∩ I) \ N₀
  have hS_meas : MeasurableSet S :=
    ((hM_meas (measurableSet_singleton ⊤)).inter hI).diff hN₀_meas
  have hS_zero : volume S = 0 := by
    by_contra hS_ne
    have hS_pos : 0 < volume S := pos_iff_ne_zero.mpr hS_ne
    obtain ⟨K, hKS, hK_comp, hK_pos⟩ := hS_meas.exists_lt_isCompact hS_pos
    have hKI : K ⊆ I := fun t ht ↦ (hKS ht).1.2
    have htop_K : ∀ t ∈ K, F t = ⊤ := fun t ht ↦ by
      have htS := hKS ht
      have hFM_t : F t = M t := by
        by_contra hne
        exact htS.2 (hNN₀ ⟨hne, htS.1.2⟩)
      exact hFM_t.trans htS.1.1
    have htop_ae : ∀ᵐ t ∂volume.restrict K, (⊤ : ℝ≥0∞) ≤ F t :=
      (ae_restrict_mem hK_comp.isClosed.measurableSet).mono fun t ht ↦ (htop_K t ht).ge
    have hne_zero_K : volume.restrict K ≠ 0 := by
      intro h0
      have hK0 : volume K = 0 := by
        simpa [Measure.restrict_apply_self] using congrArg (fun μ : Measure ℝ ↦ μ K) h0
      exact hK_pos.ne' hK0
    have hess_top : essSup F (volume.restrict K) = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞) = essSup (fun _ : ℝ ↦ (⊤ : ℝ≥0∞)) (volume.restrict K) :=
            (essSup_const ⊤ hne_zero_K).symm
        _ ≤ essSup F (volume.restrict K) := essSup_mono_ae htop_ae
    exact (hu.essSup_weighted_lt_top hK_comp hKI).ne hess_top
  have hbad_sub : {t : ℝ | ¬ F t < ⊤} ∩ I ⊆ S ∪ N₀ := by
    intro t ⟨ht_top, htI⟩
    by_cases htN : t ∈ N₀
    · exact Or.inr htN
    · refine Or.inl ⟨⟨?_, htI⟩, htN⟩
      have hFM_t : F t = M t := by
        by_contra hne
        exact htN (hNN₀ ⟨hne, htI⟩)
      exact hFM_t.symm.trans (top_unique (not_lt.mp ht_top))
  have hbad_zero : (volume.restrict I) {t : ℝ | ¬ F t < ⊤} = 0 := by
    rw [Measure.restrict_apply' hI]
    exact measure_mono_null hbad_sub (measure_union_null hS_zero hN₀_zero)
  have hae_fin : ∀ᵐ t ∂volume.restrict I, F t < ⊤ := ae_iff.mpr hbad_zero
  filter_upwards [hu.2.1, hae_fin] with t ht_meas ht_fin
  refine ⟨ht_meas, ?_⟩
  have hmeas_w := aestronglyMeasurable_weighted_tail (s := s) hp ht_meas
  have hnn : ∀ᵐ x : E ∂volume, 0 ≤ |u x t| ^ (p - 1) / (1 + ‖x‖ ^ γ) :=
    .of_forall fun x ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (pos_one_add_norm_rpow x γ).le
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas_w hnn).mp ht_fin.ne

/-- Specialization of `MemParabolicTailLpSp.ae_memTailLpSp` to open time domains `I ⊆ ℝ`. -/
theorem MemParabolicTailLpSp.ae_memTailLpSp_of_isOpen {p s : ℝ} (hp : 1 < p) {I : Set ℝ}
    (hI : IsOpen I) {u : E → ℝ → ℝ} (hu : MemParabolicTailLpSp p s I u) :
    ∀ᵐ t ∂volume.restrict I, MemTailLpSp p s (fun x ↦ u x t) :=
  hu.ae_memTailLpSp hp hI.measurableSet

/-- Every space-time family `u : E → ℝ → ℝ` that is jointly a.e. strongly measurable on
`Set.univ ×ˢ I`, slicewise a.e. strongly measurable on `E`, and bounded in magnitude on `E × K`
by `g t` for a function `g : ℝ → ℝ` continuous on `I` belongs to
`L^∞_{\mathrm{loc}}(I; L^{p-1}_{sp}(E))` (`1 < p`, `0 < s`). -/
theorem MemParabolicTailLpSp.of_continuousOn_time_bounded {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    {I : Set ℝ} {u : E → ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Set.univ ×ˢ I)))
    (hu_slice : ∀ᵐ t ∂volume.restrict I, AEStronglyMeasurable (fun x ↦ u x t) volume)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g I)
    (hu_bdd : ∀ t ∈ I, ∀ᵐ x : E ∂volume, |u x t| ≤ g t) :
    MemParabolicTailLpSp p s I u := by
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  have hm_nn : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  have hint_w := integrable_inv_one_add_norm_rpow_sp (E := E) hp hs
  set W : ℝ := ∫ x : E, 1 / (1 + ‖x‖ ^ γ)
  refine ⟨hu_meas, hu_slice, fun K hK hKI ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp
  obtain ⟨t₀, ht₀K, ht₀_max⟩ := hK.exists_isMaxOn hK_ne (hg_cont.mono hKI)
  set M : ℝ := max (g t₀) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hae_K : ∀ᵐ t ∂volume.restrict K,
      (∫⁻ x : E, ENNReal.ofReal (|u x t| ^ (p - 1) / (1 + ‖x‖ ^ γ))) ≤
        ENNReal.ofReal (M ^ (p - 1) * W) := by
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with t htK
    have htI : t ∈ I := hKI htK
    have hgt_le : g t ≤ M := (ht₀_max htK).trans (le_max_left _ _)
    have hpt : ∀ᵐ x : E ∂volume,
        ENNReal.ofReal (|u x t| ^ (p - 1) / (1 + ‖x‖ ^ γ)) ≤
          ENNReal.ofReal (M ^ (p - 1) * (1 / (1 + ‖x‖ ^ γ))) := by
      filter_upwards [hu_bdd t htI] with x hx
      have hpos := pos_one_add_norm_rpow x γ
      have hxM : |u x t| ^ (p - 1) ≤ M ^ (p - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) (hx.trans hgt_le) hm_nn
      refine ENNReal.ofReal_le_ofReal ?_
      calc |u x t| ^ (p - 1) / (1 + ‖x‖ ^ γ)
          ≤ M ^ (p - 1) / (1 + ‖x‖ ^ γ) := div_le_div_of_nonneg_right hxM hpos.le
        _ = M ^ (p - 1) * (1 / (1 + ‖x‖ ^ γ)) := by ring
    calc (∫⁻ x : E, ENNReal.ofReal (|u x t| ^ (p - 1) / (1 + ‖x‖ ^ γ)))
        ≤ ∫⁻ x : E, ENNReal.ofReal (M ^ (p - 1) * (1 / (1 + ‖x‖ ^ γ))) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (∫ x : E, M ^ (p - 1) * (1 / (1 + ‖x‖ ^ γ))) :=
          (ofReal_integral_eq_lintegral_ofReal (hint_w.const_mul (M ^ (p - 1)))
            (.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg hM_nn _)
              (div_nonneg zero_le_one (pos_one_add_norm_rpow x γ).le))).symm
      _ = ENNReal.ofReal (M ^ (p - 1) * W) := by rw [integral_const_mul]
  exact (essSup_le_of_ae_le _ hae_K).trans_lt ENNReal.ofReal_lt_top

end ParabolicTailSpace

/-! ### 4. Positive and Negative Non-Vacuity Witnesses -/

section NonVacuityWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive non-vacuity witness: for every `1 < p` and `0 < s`, there exists a nonzero function
`f : E → ℝ` (`f ≠ 0`) belonging to `L^{p-1}_{sp}(E)`. -/
theorem exists_ne_zero_memTailLpSp [Nonempty E] {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    ∃ f : E → ℝ, f ≠ 0 ∧ MemTailLpSp p s f := by
  let x₀ : E := Classical.arbitrary E
  exact ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h x₀), memTailLpSp_const hp hs 1⟩

/-- Negative sharpness witness: on any nontrivial finite-dimensional real inner product space `E`,
for `1 < p` and `0 < s`, the polynomial growth function
`f x = (1 + ‖x‖ ^ (dim E + s * p)) ^ (1 / (p - 1))` has locally integrable `(p - 1)`-th power on `E`
yet does not belong to `MemTailLpSp p s`. -/
theorem exists_locallyIntegrable_rpow_not_memTailLpSp [Nontrivial E] {p s : ℝ} (hp : 1 < p)
    (hs : 0 < s) :
    ∃ f : E → ℝ, AEStronglyMeasurable f volume ∧
      LocallyIntegrable (fun x : E ↦ |f x| ^ (p - 1)) volume ∧ ¬ MemTailLpSp p s f := by
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hm_pos : 0 < p - 1 := sub_pos.mpr hp
  let f : E → ℝ := fun x ↦ (1 + ‖x‖ ^ γ) ^ (1 / (p - 1))
  have hf_cont : Continuous f :=
    (continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hγ_nn)).rpow_const
      fun _ ↦ Or.inr (one_div_nonneg.mpr hm_pos.le)
  have hrpow_cont : Continuous (fun x : E ↦ |f x| ^ (p - 1)) :=
    (Real.continuous_rpow_const hm_pos.le).comp (continuous_abs.comp hf_cont)
  refine ⟨f, hf_cont.aestronglyMeasurable, hrpow_cont.locallyIntegrable, fun hf_mem ↦ ?_⟩
  have hdiv_one : ∀ x : E, |f x| ^ (p - 1) / (1 + ‖x‖ ^ γ) = 1 := fun x ↦ by
    have hpos := pos_one_add_norm_rpow x γ
    dsimp only [f]
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_mul hpos.le,
      one_div_mul_cancel hm_pos.ne', Real.rpow_one, div_self hpos.ne']
  have hint_one : Integrable (fun _ : E ↦ (1 : ℝ)) volume :=
    hf_mem.integrable_weighted.congr (.of_forall hdiv_one)
  rcases integrable_const_iff.mp hint_one with h0 | hfin
  · norm_num at h0
  · exact hfin.measure_univ_lt_top.ne
      (measure_univ_of_isAddLeftInvariant (μ := (volume : Measure E)))

/-- Positive parabolic witness: for `1 < p`, `0 < s`, and any `I : Set ℝ`, the unbounded-in-time
exponentially growing family `u x t = Real.exp t` belongs to `MemParabolicTailLpSp p s I`
(while `t ↦ Real.exp t` is unbounded on `I = Set.univ`, illustrating local-in-time `L^∞_loc`
generality). -/
theorem exists_memParabolicTailLpSp_exp {p s : ℝ} (hp : 1 < p) (hs : 0 < s) (I : Set ℝ) :
    ∃ u : E → ℝ → ℝ, (∀ x t, u x t = Real.exp t) ∧ MemParabolicTailLpSp p s I u := by
  let u : E → ℝ → ℝ := fun _ t ↦ Real.exp t
  have hu_cont : Continuous (Function.uncurry u) := Real.continuous_exp.comp continuous_snd
  refine ⟨u, fun _ _ ↦ rfl, ?_⟩
  exact MemParabolicTailLpSp.of_continuousOn_time_bounded hp hs
    hu_cont.aestronglyMeasurable.restrict
    (.of_forall fun _ ↦ aestronglyMeasurable_const)
    Real.continuous_exp.continuousOn
    (fun t _ ↦ .of_forall fun _ ↦ (abs_of_pos (Real.exp_pos t)).le)

end NonVacuityWitnesses

end PaperLib.FractionalSobolev
