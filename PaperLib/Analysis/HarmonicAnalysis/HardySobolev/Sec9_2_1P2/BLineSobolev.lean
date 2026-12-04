module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.Weights
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# $b$-Line Sobolev Jet Space and Mellin--Sobolev Isometric Equivalence

This module constructs the vertical-line Sobolev jet space $H^N(b + i\mathbb{R})$ modeled as a
closed subspace of the weighted $L^2$ jet Hilbert space
$\bigoplus_{k=0}^N L^2(\mathbb{R}, \binom{N}{k}(2\pi)^{-1}\,dy)$ and proves that the Mellin
transform of logarithmic moments yields a $\mathbb{C}$-linear isometric equivalence
$W_b^{2N,2}(\mathbb{R}_{>0}) \simeq_{\mathrm{isom}} H^N(b + i\mathbb{R})$:

1. **Ambient weighted jet Hilbert space and vertical measure rescaling**:
   Defines `SobolevJetAmbient N` together with the linear rescaling bijections
   `scaleVerticalLp` and `unscaleVerticalLp` between `Lp ℂ 2 mellinVerticalMeasure` and
   `Lp ℂ 2 (ENNReal.ofReal c • mellinVerticalMeasure)` for `c > 0`, satisfying
   `‖scaleVerticalLp c hc f‖ ^ 2 = c * ‖f‖ ^ 2`.
2. **Weak $s$-derivative Sobolev jet space**:
   Defines the distributional $s$-derivative condition `IsWeakSDerivJet` on `SobolevJetAmbient N`,
   packages its solutions as the closed $\mathbb{C}$-submodule `BLineSobolevSpace N`, and equips
   `BLineSobolevSpace N` with its `CompleteSpace` instance.
3. **Forward Mellin jet isometry**:
   Constructs `mellinJetₗᵢ b N : BLineSpace b (2 * N) →ₗᵢ[ℂ] SobolevJetAmbient N` via the
   binomial norm identity `norm_sq_bLineSpace_eq_sum` and Mellin--Plancherel unitarity, and
   verifies via Fourier--Schwartz duality that its image lies in `BLineSobolevSpace N`.
4. **Surjectivity, isometric equivalence, and nontriviality**:
   Proves `surjective_mellinJet_bLineSobolevSpace` by Fourier--Schwartz testing and
   `MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq`, upgrades the map to the isometric
   equivalence `mellinBLineEquiv b N : BLineSpace b (2 * N) ≃ₗᵢ[ℂ] BLineSobolevSpace N`, links
   components on $L^1 \cap L^2$ back to pointwise Mellin integrals, and supplies concrete
   `Nontrivial` instances via `Set.indicator (Set.Icc (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℂ))`.

## Main declarations

* `MeasureTheory.HardySobolev.SobolevJetAmbient`,
  `MeasureTheory.HardySobolev.scaleVerticalLp`,
  `MeasureTheory.HardySobolev.unscaleVerticalLp`,
  `MeasureTheory.HardySobolev.coeFn_scaleVerticalLp`,
  `MeasureTheory.HardySobolev.coeFn_unscaleVerticalLp`,
  `MeasureTheory.HardySobolev.norm_scaleVerticalLp_sq`,
  `MeasureTheory.HardySobolev.scaleVerticalLp_unscaleVerticalLp`,
  `MeasureTheory.HardySobolev.unscaleVerticalLp_scaleVerticalLp`.
* `MeasureTheory.HardySobolev.IsWeakSDerivJet`,
  `MeasureTheory.HardySobolev.BLineSobolevSpace`,
  `MeasureTheory.HardySobolev.isClosed_bLineSobolevSpace`,
  `MeasureTheory.HardySobolev.instCompleteSpaceBLineSobolevSpace`.
* `MeasureTheory.HardySobolev.mellinJetₗᵢ`,
  `MeasureTheory.HardySobolev.norm_mellinJet_sq`,
  `MeasureTheory.HardySobolev.mellinJetₗᵢ_mem_bLineSobolevSpace`.
* `MeasureTheory.HardySobolev.surjective_mellinJet_bLineSobolevSpace`,
  `MeasureTheory.HardySobolev.mellinBLineEquiv`,
  `MeasureTheory.HardySobolev.coe_mellinBLineEquiv`,
  `MeasureTheory.HardySobolev.coeFn_mellinBLineEquiv_component`,
  `MeasureTheory.HardySobolev.coeFn_mellinBLineEquiv_component_toLp`,
  `MeasureTheory.HardySobolev.norm_sq_mellinBLineEquiv`,
  `MeasureTheory.HardySobolev.inner_mellinBLineEquiv`,
  `MeasureTheory.HardySobolev.exists_ne_zero_bLineSpace`,
  `MeasureTheory.HardySobolev.instNontrivialBLineSpace`,
  `MeasureTheory.HardySobolev.instNontrivialBLineSobolevSpace`.

## Source correspondence

Constructs the $b$-line Sobolev jet space $H^N(b + i\mathbb{R})$ and proves the unitary
Mellin--Sobolev equivalence
$W_b^{2N,2}(\mathbb{R}_{>0}) \simeq_{\mathrm{isom}} H^N(b + i\mathbb{R})$ for even integer
Sobolev order $2N$.
-/

public section

open Filter MeasureTheory Set Topology SchwartzMap
open scoped ENNReal InnerProductSpace BigOperators FourierTransform LineDeriv

namespace MeasureTheory.HardySobolev

/-! ### 1. Ambient weighted jet Hilbert space and vertical measure rescaling -/

section AmbientAndScale

/-- Ambient weighted $L^2$ jet Hilbert space
$\bigoplus_{k=0}^N L^2(\mathbb{R}, \binom{N}{k}(2\pi)^{-1}\,dy)$ on a vertical line. -/
abbrev SobolevJetAmbient (N : ℕ) : Type :=
  PiLp 2 (fun k : Fin (N + 1) ↦
    Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure))

private lemma ofReal_pos_ne_zero {c : ℝ} (hc : 0 < c) : ENNReal.ofReal c ≠ 0 :=
  (ENNReal.ofReal_pos.mpr hc).ne'

/-- Almost-everywhere predicates under `ENNReal.ofReal c • mellinVerticalMeasure` for `c > 0`
coincide with Lebesgue almost-everywhere predicates on `ℝ`. -/
theorem ae_smul_mellinVerticalMeasure_iff {c : ℝ} (hc : 0 < c) {p : ℝ → Prop} :
    (∀ᵐ y ∂(ENNReal.ofReal c • mellinVerticalMeasure), p y) ↔ ∀ᵐ y ∂volume, p y := by
  rw [Measure.ae_ennreal_smul_measure_iff (ofReal_pos_ne_zero hc), ae_mellinVerticalMeasure_iff]

private lemma eLpNorm_two_smul_mellinVerticalMeasure {c : ℝ} (hc : 0 < c) (g : ℝ → ℂ) :
    eLpNorm g 2 (ENNReal.ofReal c • mellinVerticalMeasure) =
      ENNReal.ofReal (Real.sqrt c) * eLpNorm g 2 mellinVerticalMeasure := by
  rw [eLpNorm_smul_measure_of_ne_zero (ofReal_pos_ne_zero hc), Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg hc.le (by positivity), smul_eq_mul]
  congr 2
  norm_num

private lemma memLp_two_smul_mellinVerticalMeasure_iff {c : ℝ} (hc : 0 < c) {g : ℝ → ℂ} :
    MemLp g 2 (ENNReal.ofReal c • mellinVerticalMeasure) ↔ MemLp g 2 mellinVerticalMeasure := by
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsqrt0 : ENNReal.ofReal (Real.sqrt c) ≠ 0 := (ENNReal.ofReal_pos.mpr hsqrt_pos).ne'
  rw [memLp_iff, memLp_iff, eLpNorm_two_smul_mellinVerticalMeasure hc, ENNReal.mul_lt_top_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨ENNReal.ofReal_lt_top, h⟩⟩
  rcases h with ⟨_, hb⟩ | ha | hb
  · exact hb
  · exact absurd ha hsqrt0
  · exact hb ▸ ENNReal.zero_lt_top

private lemma memLp_smul_of_Lp (c : ℝ) (hc : 0 < c) (f : Lp ℂ 2 mellinVerticalMeasure) :
    MemLp (f : ℝ → ℂ) 2 (ENNReal.ofReal c • mellinVerticalMeasure) :=
  (memLp_two_smul_mellinVerticalMeasure_iff hc).mpr (Lp.memLp f)

private lemma memLp_of_smul_Lp (c : ℝ) (hc : 0 < c)
    (f : Lp ℂ 2 (ENNReal.ofReal c • mellinVerticalMeasure)) :
    MemLp (f : ℝ → ℂ) 2 mellinVerticalMeasure :=
  (memLp_two_smul_mellinVerticalMeasure_iff hc).mp (Lp.memLp f)

/-- Identity map on functions viewing `Lp ℂ 2 mellinVerticalMeasure` inside
`Lp ℂ 2 (ENNReal.ofReal c • mellinVerticalMeasure)` for `c > 0`, scaling norms by `Real.sqrt c`. -/
noncomputable def scaleVerticalLp (c : ℝ) (hc : 0 < c) :
    Lp ℂ 2 mellinVerticalMeasure →ₗ[ℂ] Lp ℂ 2 (ENNReal.ofReal c • mellinVerticalMeasure) where
  toFun f := (memLp_smul_of_Lp c hc f).toLp (f : ℝ → ℂ)
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact (Measure.ae_ennreal_smul_measure_iff (ofReal_pos_ne_zero hc)).mpr (Lp.coeFn_add f g)
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact (Measure.ae_ennreal_smul_measure_iff (ofReal_pos_ne_zero hc)).mpr (Lp.coeFn_smul a f)

/-- Inverse of `scaleVerticalLp c hc`, viewing `Lp ℂ 2 (ENNReal.ofReal c • mellinVerticalMeasure)`
inside `Lp ℂ 2 mellinVerticalMeasure` for `c > 0`. -/
noncomputable def unscaleVerticalLp (c : ℝ) (hc : 0 < c) :
    Lp ℂ 2 (ENNReal.ofReal c • mellinVerticalMeasure) →ₗ[ℂ] Lp ℂ 2 mellinVerticalMeasure where
  toFun f := (memLp_of_smul_Lp c hc f).toLp (f : ℝ → ℂ)
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact (Measure.ae_ennreal_smul_measure_iff (ofReal_pos_ne_zero hc)).mp (Lp.coeFn_add f g)
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact (Measure.ae_ennreal_smul_measure_iff (ofReal_pos_ne_zero hc)).mp (Lp.coeFn_smul a f)

/-- Almost-everywhere representative of `scaleVerticalLp c hc f` under Lebesgue measure. -/
theorem coeFn_scaleVerticalLp (c : ℝ) (hc : 0 < c) (f : Lp ℂ 2 mellinVerticalMeasure) :
    (scaleVerticalLp c hc f : ℝ → ℂ) =ᵐ[volume] f :=
  (ae_smul_mellinVerticalMeasure_iff hc).mp (MemLp.coeFn_toLp (memLp_smul_of_Lp c hc f))

/-- Almost-everywhere representative of `unscaleVerticalLp c hc f` under Lebesgue measure. -/
theorem coeFn_unscaleVerticalLp (c : ℝ) (hc : 0 < c)
    (f : Lp ℂ 2 (ENNReal.ofReal c • mellinVerticalMeasure)) :
    (unscaleVerticalLp c hc f : ℝ → ℂ) =ᵐ[volume] f :=
  ae_mellinVerticalMeasure_iff.mp (MemLp.coeFn_toLp (memLp_of_smul_Lp c hc f))

/-- Norm scaling of `scaleVerticalLp c hc`: `‖scaleVerticalLp c hc f‖ = Real.sqrt c * ‖f‖`. -/
theorem norm_scaleVerticalLp (c : ℝ) (hc : 0 < c) (f : Lp ℂ 2 mellinVerticalMeasure) :
    ‖scaleVerticalLp c hc f‖ = Real.sqrt c * ‖f‖ := by
  change ‖(memLp_smul_of_Lp c hc f).toLp (f : ℝ → ℂ)‖ = Real.sqrt c * ‖f‖
  rw [Lp.norm_toLp, eLpNorm_two_smul_mellinVerticalMeasure hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg c), Lp.norm_def]

/-- Squared-norm scaling of `scaleVerticalLp c hc`: `‖scaleVerticalLp c hc f‖ ^ 2 = c * ‖f‖ ^ 2`. -/
theorem norm_scaleVerticalLp_sq (c : ℝ) (hc : 0 < c) (f : Lp ℂ 2 mellinVerticalMeasure) :
    ‖scaleVerticalLp c hc f‖ ^ 2 = c * ‖f‖ ^ 2 := by
  rw [norm_scaleVerticalLp c hc f, mul_pow, Real.sq_sqrt hc.le]

/-- `scaleVerticalLp c hc` is a left inverse to `unscaleVerticalLp c hc`. -/
@[simp]
theorem scaleVerticalLp_unscaleVerticalLp (c : ℝ) (hc : 0 < c)
    (f : Lp ℂ 2 (ENNReal.ofReal c • mellinVerticalMeasure)) :
    scaleVerticalLp c hc (unscaleVerticalLp c hc f) = f := by
  refine Lp.ext ((ae_smul_mellinVerticalMeasure_iff hc).mpr ?_)
  exact (coeFn_scaleVerticalLp c hc (unscaleVerticalLp c hc f)).trans
    (coeFn_unscaleVerticalLp c hc f)

/-- `unscaleVerticalLp c hc` is a left inverse to `scaleVerticalLp c hc`. -/
@[simp]
theorem unscaleVerticalLp_scaleVerticalLp (c : ℝ) (hc : 0 < c)
    (f : Lp ℂ 2 mellinVerticalMeasure) :
    unscaleVerticalLp c hc (scaleVerticalLp c hc f) = f := by
  refine Lp.ext (ae_mellinVerticalMeasure_iff.mpr ?_)
  exact (coeFn_unscaleVerticalLp c hc (scaleVerticalLp c hc f)).trans
    (coeFn_scaleVerticalLp c hc f)

end AmbientAndScale

/-! ### 2. Weak $s$-derivative Sobolev jet space -/

section SobolevSpace

private lemma choose_pos_real {N : ℕ} (k : Fin (N + 1)) : 0 < (Nat.choose N k : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt))

/-- Weak $s$-derivative jet condition along $s = b + iy$: component `k` is the weak
$(-i \partial_y)^k$-derivative of component `0` against every Schwartz test function `ψ`. -/
def IsWeakSDerivJet {N : ℕ} (Φ : SobolevJetAmbient N) : Prop :=
  ∀ (k : Fin (N + 1)) (ψ : 𝓢(ℝ, ℂ)),
    ∫ y : ℝ, (Φ.ofLp k : ℝ → ℂ) y * ψ y =
      Complex.I ^ (k : ℕ) *
        ∫ y : ℝ, (Φ.ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y * iteratedDeriv (k : ℕ) ψ y

private lemma coeFn_iterate_derivCLM (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    ⇑((SchwartzMap.derivCLM ℂ ℂ)^[k] ψ) = iteratedDeriv k (ψ : ℝ → ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext y
    rw [Function.iterate_succ_apply', SchwartzMap.derivCLM_apply, ih, iteratedDeriv_succ]

private lemma memLp_component_volume {N : ℕ} (Φ : SobolevJetAmbient N) (k : Fin (N + 1)) :
    MemLp (Φ.ofLp k : ℝ → ℂ) 2 volume :=
  memLp_two_mellinVerticalMeasure_iff.mp
    ((memLp_two_smul_mellinVerticalMeasure_iff (choose_pos_real k)).mp (Lp.memLp (Φ.ofLp k)))

private lemma integrable_component_mul_schwartz {N : ℕ} (Φ : SobolevJetAmbient N)
    (k : Fin (N + 1)) (η : 𝓢(ℝ, ℂ)) :
    Integrable (fun y : ℝ ↦ (Φ.ofLp k : ℝ → ℂ) y * η y) volume :=
  (memLp_component_volume Φ k).integrable_mul (η.memLp 2 volume)

private lemma integrable_component_mul_iteratedDeriv {N : ℕ} (Φ : SobolevJetAmbient N)
    (j : Fin (N + 1)) (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun y : ℝ ↦ (Φ.ofLp j : ℝ → ℂ) y * iteratedDeriv k (ψ : ℝ → ℂ) y) volume := by
  simpa only [← coeFn_iterate_derivCLM k ψ] using
    integrable_component_mul_schwartz Φ j ((SchwartzMap.derivCLM ℂ ℂ)^[k] ψ)

/-- The $b$-line Sobolev space $H^N(b + i\mathbb{R})$ as a $\mathbb{C}$-submodule of
`SobolevJetAmbient N` cut out by `IsWeakSDerivJet`. -/
def BLineSobolevSpace (N : ℕ) : Submodule ℂ (SobolevJetAmbient N) where
  carrier := { Φ : SobolevJetAmbient N | IsWeakSDerivJet Φ }
  zero_mem' := fun k ψ ↦ by
    have h0 : ∀ j : Fin (N + 1),
        (((0 : SobolevJetAmbient N).ofLp j :
          Lp ℂ 2 (ENNReal.ofReal (Nat.choose N j : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
          0 := fun j ↦
      (ae_smul_mellinVerticalMeasure_iff (choose_pos_real j)).mp (Lp.coeFn_zero ℂ 2 _)
    have hlhs : ∫ y : ℝ, ((0 : SobolevJetAmbient N).ofLp k : ℝ → ℂ) y * ψ y = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero ℝ ℂ)
      filter_upwards [h0 k] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    have hrhs : ∫ y : ℝ, ((0 : SobolevJetAmbient N).ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y *
        iteratedDeriv (k : ℕ) ψ y = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero ℝ ℂ)
      filter_upwards [h0 ⟨0, Nat.zero_lt_succ N⟩] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    rw [hlhs, hrhs, mul_zero]
  add_mem' := fun {Φ Ψ} hΦ hΨ k ψ ↦ by
    have hadd : ∀ j : Fin (N + 1),
        (((Φ + Ψ).ofLp j :
          Lp ℂ 2 (ENNReal.ofReal (Nat.choose N j : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
          (Φ.ofLp j : ℝ → ℂ) + (Ψ.ofLp j : ℝ → ℂ) := fun j ↦
      (ae_smul_mellinVerticalMeasure_iff (choose_pos_real j)).mp
        (Lp.coeFn_add (Φ.ofLp j) (Ψ.ofLp j))
    have hlhs : ∫ y : ℝ, ((Φ + Ψ).ofLp k : ℝ → ℂ) y * ψ y =
        (∫ y : ℝ, (Φ.ofLp k : ℝ → ℂ) y * ψ y) + ∫ y : ℝ, (Ψ.ofLp k : ℝ → ℂ) y * ψ y := by
      rw [← integral_add (integrable_component_mul_schwartz Φ k ψ)
        (integrable_component_mul_schwartz Ψ k ψ)]
      refine integral_congr_ae ?_
      filter_upwards [hadd k] with y hy
      rw [hy, Pi.add_apply, add_mul]
    have hrhs : ∫ y : ℝ, ((Φ + Ψ).ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y *
          iteratedDeriv (k : ℕ) ψ y =
        (∫ y : ℝ, (Φ.ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y * iteratedDeriv (k : ℕ) ψ y) +
          ∫ y : ℝ, (Ψ.ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y * iteratedDeriv (k : ℕ) ψ y := by
      rw [← integral_add (integrable_component_mul_iteratedDeriv Φ ⟨0, Nat.zero_lt_succ N⟩ k ψ)
        (integrable_component_mul_iteratedDeriv Ψ ⟨0, Nat.zero_lt_succ N⟩ k ψ)]
      refine integral_congr_ae ?_
      filter_upwards [hadd ⟨0, Nat.zero_lt_succ N⟩] with y hy
      rw [hy, Pi.add_apply, add_mul]
    rw [hlhs, hrhs, mul_add, hΦ k ψ, hΨ k ψ]
  smul_mem' := fun c {Φ} hΦ k ψ ↦ by
    have hsmul : ∀ j : Fin (N + 1),
        (((c • Φ).ofLp j :
          Lp ℂ 2 (ENNReal.ofReal (Nat.choose N j : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
          c • (Φ.ofLp j : ℝ → ℂ) := fun j ↦
      (ae_smul_mellinVerticalMeasure_iff (choose_pos_real j)).mp (Lp.coeFn_smul c (Φ.ofLp j))
    have hlhs : ∫ y : ℝ, ((c • Φ).ofLp k : ℝ → ℂ) y * ψ y =
        c * ∫ y : ℝ, (Φ.ofLp k : ℝ → ℂ) y * ψ y := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hsmul k] with y hy
      rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hrhs : ∫ y : ℝ, ((c • Φ).ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y *
          iteratedDeriv (k : ℕ) ψ y =
        c * ∫ y : ℝ, (Φ.ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y *
          iteratedDeriv (k : ℕ) ψ y := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hsmul ⟨0, Nat.zero_lt_succ N⟩] with y hy
      rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hlhs, hrhs, hΦ k ψ]
    ring

/-- Membership characterization of `BLineSobolevSpace`. -/
@[simp]
theorem mem_bLineSobolevSpace_iff {N : ℕ} {Φ : SobolevJetAmbient N} :
    Φ ∈ BLineSobolevSpace N ↔ IsWeakSDerivJet Φ := by rfl

private lemma integral_smul_mellinVerticalMeasure {c : ℝ} (hc : 0 < c) (f : ℝ → ℂ) :
    ∫ y : ℝ, f y ∂(ENNReal.ofReal c • mellinVerticalMeasure) =
      (c * (2 * Real.pi)⁻¹) • ∫ y : ℝ, f y ∂volume := by
  rw [mellinVerticalMeasure_def, smul_smul, ← ENNReal.ofReal_mul hc.le, integral_smul_measure,
    ENNReal.toReal_ofReal (mul_nonneg hc.le (inv_nonneg.mpr Real.two_pi_pos.le))]

private lemma continuous_component_pair_schwartz (N : ℕ) (k : Fin (N + 1)) (η : 𝓢(ℝ, ℂ)) :
    Continuous (fun Φ : SobolevJetAmbient N ↦ ∫ y : ℝ, (Φ.ofLp k : ℝ → ℂ) y * η y) := by
  let c : ℝ := (Nat.choose N k : ℝ)
  have hc : 0 < c := choose_pos_real k
  let μ : Measure ℝ := ENNReal.ofReal c • mellinVerticalMeasure
  have hη_conj_vol : MemLp (fun y : ℝ ↦ starRingEnd ℂ (η y)) 2 volume :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (η.memLp 2 volume)
  have hη_conj_μ : MemLp (fun y : ℝ ↦ starRingEnd ℂ (η y)) 2 μ :=
    (memLp_two_smul_mellinVerticalMeasure_iff hc).mpr
      (memLp_two_mellinVerticalMeasure_iff.mpr hη_conj_vol)
  let uη : Lp ℂ 2 μ := hη_conj_μ.toLp (fun y : ℝ ↦ starRingEnd ℂ (η y))
  have hfactor : ∀ Φ : SobolevJetAmbient N,
      ∫ y : ℝ, (Φ.ofLp k : ℝ → ℂ) y * η y =
        (2 * Real.pi / c) • ⟪uη, Φ.ofLp k⟫_ℂ := fun Φ ↦ by
    have hinner : ⟪uη, Φ.ofLp k⟫_ℂ =
        (c * (2 * Real.pi)⁻¹) • ∫ y : ℝ, (Φ.ofLp k : ℝ → ℂ) y * η y := by
      rw [L2.inner_def]
      have hae : (fun y : ℝ ↦ ⟪(uη : ℝ → ℂ) y, (Φ.ofLp k : ℝ → ℂ) y⟫_ℂ) =ᵐ[μ]
          fun y : ℝ ↦ (Φ.ofLp k : ℝ → ℂ) y * η y := by
        filter_upwards [hη_conj_μ.coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [integral_congr_ae hae]
      exact integral_smul_mellinVerticalMeasure hc (fun y ↦ (Φ.ofLp k : ℝ → ℂ) y * η y)
    rw [hinner, smul_smul]
    have hprod : (2 * Real.pi / c) * (c * (2 * Real.pi)⁻¹) = 1 := by
      field_simp [hc.ne', Real.two_pi_pos.ne']
    rw [hprod, one_smul]
  have hcont : Continuous (fun Φ : SobolevJetAmbient N ↦
      (2 * Real.pi / c) • ⟪uη, Φ.ofLp k⟫_ℂ) :=
    (continuous_const.inner (PiLp.continuous_apply 2 _ k)).const_smul (2 * Real.pi / c)
  exact hcont.congr (fun Φ ↦ (hfactor Φ).symm)

/-- `BLineSobolevSpace N` is closed in `SobolevJetAmbient N`. -/
theorem isClosed_bLineSobolevSpace (N : ℕ) :
    IsClosed (BLineSobolevSpace N : Set (SobolevJetAmbient N)) := by
  have heq : (BLineSobolevSpace N : Set (SobolevJetAmbient N)) =
      ⋂ (k : Fin (N + 1)), ⋂ (ψ : 𝓢(ℝ, ℂ)),
        { Φ : SobolevJetAmbient N |
          ∫ y : ℝ, (Φ.ofLp k : ℝ → ℂ) y * ψ y =
            Complex.I ^ (k : ℕ) *
              ∫ y : ℝ, (Φ.ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y *
                iteratedDeriv (k : ℕ) ψ y } := by
    ext Φ
    simp only [SetLike.mem_coe, mem_bLineSobolevSpace_iff, IsWeakSDerivJet, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun ψ ↦ isClosed_eq ?_ ?_
  · exact continuous_component_pair_schwartz N k ψ
  · have hcont : Continuous (fun Φ : SobolevJetAmbient N ↦
        ∫ y : ℝ, (Φ.ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y *
          ((SchwartzMap.derivCLM ℂ ℂ)^[(k : ℕ)] ψ) y) :=
      continuous_component_pair_schwartz N ⟨0, Nat.zero_lt_succ N⟩
        ((SchwartzMap.derivCLM ℂ ℂ)^[(k : ℕ)] ψ)
    refine continuous_const.mul (hcont.congr fun Φ ↦ ?_)
    simp only [coeFn_iterate_derivCLM]

/-- `BLineSobolevSpace N` is a complete Hilbert space. -/
instance instCompleteSpaceBLineSobolevSpace (N : ℕ) : CompleteSpace (BLineSobolevSpace N) :=
  (isClosed_bLineSobolevSpace N).completeSpace_coe

end SobolevSpace

/-! ### 3. Fourier--Schwartz duality bridge and forward Mellin jet isometry -/

section ForwardIsometry

private noncomputable def twoPiEquiv : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')

private lemma twoPiEquiv_apply (ξ : ℝ) : twoPiEquiv ξ = 2 * Real.pi * ξ := by
  change (2 * Real.pi : ℝ) • ξ = 2 * Real.pi * ξ
  exact smul_eq_mul _ _

private noncomputable def scaleTwoPiSchwartz (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ twoPiEquiv ψ

private noncomputable def unscaleTwoPiSchwartz (η : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ twoPiEquiv.symm η

private lemma scaleTwoPiSchwartz_apply (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    scaleTwoPiSchwartz ψ ξ = ψ (2 * Real.pi * ξ) := by
  simp [scaleTwoPiSchwartz, twoPiEquiv_apply]

private lemma scaleTwoPiSchwartz_unscaleTwoPiSchwartz (η : 𝓢(ℝ, ℂ)) :
    scaleTwoPiSchwartz (unscaleTwoPiSchwartz η) = η := by
  ext ξ
  simp [scaleTwoPiSchwartz, unscaleTwoPiSchwartz]

private lemma lineDerivOp_one_eq_derivCLM (φ : 𝓢(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} φ = SchwartzMap.derivCLM ℂ ℂ φ := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.derivCLM_apply,
    fderiv_apply_one_eq_deriv]

private lemma derivCLM_scaleTwoPiSchwartz (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.derivCLM ℂ ℂ (scaleTwoPiSchwartz φ) =
      (2 * Real.pi : ℝ) • scaleTwoPiSchwartz (SchwartzMap.derivCLM ℂ ℂ φ) := by
  rw [← lineDerivOp_one_eq_derivCLM, scaleTwoPiSchwartz,
    SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    show twoPiEquiv 1 = (2 * Real.pi : ℝ) • (1 : ℝ) by rw [twoPiEquiv_apply, mul_one, smul_eq_mul,
      mul_one],
    LineDeriv.lineDerivOp_left_smul, ContinuousLinearMap.map_smul_of_tower,
    lineDerivOp_one_eq_derivCLM]
  rfl

private lemma iterate_derivCLM_scaleTwoPiSchwartz (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    (SchwartzMap.derivCLM ℂ ℂ)^[k] (scaleTwoPiSchwartz ψ) =
      ((2 * Real.pi : ℝ) ^ k) • scaleTwoPiSchwartz ((SchwartzMap.derivCLM ℂ ℂ)^[k] ψ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ContinuousLinearMap.map_smul_of_tower,
      derivCLM_scaleTwoPiSchwartz, smul_smul, ← pow_succ, Function.iterate_succ_apply']

private lemma fourier_iterate_derivCLM_apply (k : ℕ) (η : 𝓢(ℝ, ℂ)) (x : ℝ) :
    𝓕 ((SchwartzMap.derivCLM ℂ ℂ)^[k] η) x =
      (2 * Real.pi * Complex.I * (x : ℂ)) ^ k * 𝓕 η x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← lineDerivOp_one_eq_derivCLM,
      SchwartzMap.fourier_lineDerivOp_apply, ih]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul, pow_succ]
    ring

private lemma fourier_scaleTwoPiSchwartz_iterate_derivCLM_apply (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Complex.I ^ k * 𝓕 (scaleTwoPiSchwartz ((SchwartzMap.derivCLM ℂ ℂ)^[k] ψ)) x =
      (((-x) ^ k : ℝ) : ℂ) * 𝓕 (scaleTwoPiSchwartz ψ) x := by
  have h2pi_ne : (2 * Real.pi : ℝ) ^ k ≠ 0 := pow_ne_zero k Real.two_pi_pos.ne'
  have hscale : scaleTwoPiSchwartz ((SchwartzMap.derivCLM ℂ ℂ)^[k] ψ) =
      (((2 * Real.pi : ℝ) ^ k)⁻¹ : ℝ) •
        (SchwartzMap.derivCLM ℂ ℂ)^[k] (scaleTwoPiSchwartz ψ) := by
    rw [iterate_derivCLM_scaleTwoPiSchwartz, smul_smul, inv_mul_cancel₀ h2pi_ne, one_smul]
  rw [hscale, FourierTransform.fourier_smul, smul_apply,
    fourier_iterate_derivCLM_apply, Complex.real_smul]
  push_cast
  calc
    Complex.I ^ k * (((2 * (Real.pi : ℂ)) ^ k)⁻¹ *
        ((2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ k * 𝓕 (scaleTwoPiSchwartz ψ) x))
      = (Complex.I ^ k * ((2 * (Real.pi : ℂ)) ^ k)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I * x) ^ k) *
          𝓕 (scaleTwoPiSchwartz ψ) x := by ring
    _ = ((- (x : ℂ)) ^ k) * 𝓕 (scaleTwoPiSchwartz ψ) x := by
      congr 1
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ k =
          (2 * (Real.pi : ℂ)) ^ k * (Complex.I * (x : ℂ)) ^ k by rw [mul_assoc, mul_pow]]
      calc
        Complex.I ^ k * ((2 * (Real.pi : ℂ)) ^ k)⁻¹ *
            ((2 * (Real.pi : ℂ)) ^ k * (Complex.I * (x : ℂ)) ^ k)
          = Complex.I ^ k * (((2 * (Real.pi : ℂ)) ^ k)⁻¹ * (2 * (Real.pi : ℂ)) ^ k) *
              (Complex.I * (x : ℂ)) ^ k := by ring
        _ = Complex.I ^ k * (Complex.I * (x : ℂ)) ^ k := by
            rw [inv_mul_cancel₀ (pow_ne_zero k (by simp [Real.pi_ne_zero])), mul_one]
        _ = (Complex.I * (Complex.I * (x : ℂ))) ^ k := by rw [← mul_pow]
        _ = (-(x : ℂ)) ^ k := by rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

private lemma integral_mellinVerticalScale_fourier_mul_schwartz
    (g : Lp ℂ 2 (volume : Measure ℝ)) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ y : ℝ, (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) y * ψ y =
      (2 * Real.pi : ℂ) * ∫ x : ℝ, (g : ℝ → ℂ) x * 𝓕 (scaleTwoPiSchwartz ψ) x := by
  have hcov : ∫ ξ : ℝ, (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) (2 * Real.pi * ξ) *
        ψ (2 * Real.pi * ξ) =
      (2 * Real.pi)⁻¹ • ∫ y : ℝ, (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) y * ψ y := by
    have h := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) y * ψ y) (2 * Real.pi)
    rwa [abs_of_pos (inv_pos.mpr Real.two_pi_pos)] at h
  have hlhs : ∫ y : ℝ, (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) y * ψ y =
      (2 * Real.pi : ℂ) * ∫ ξ : ℝ, (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) (2 * Real.pi * ξ) *
        ψ (2 * Real.pi * ξ) := by
    rw [hcov, Complex.real_smul, ← mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'), one_mul]
  rw [hlhs]
  congr 1
  have hscale : (fun ξ : ℝ ↦ (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) (2 * Real.pi * ξ)) =ᵐ[volume]
      ((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
    have hsymm := coeFn_mellinVerticalScaleL2ₗᵢ_symm (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g))
    rw [LinearIsometryEquiv.symm_apply_apply] at hsymm
    exact hsymm.symm
  have h1 : ∫ ξ : ℝ, (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) (2 * Real.pi * ξ) *
        ψ (2 * Real.pi * ξ) =
      ∫ ξ : ℝ, scaleTwoPiSchwartz ψ ξ • ((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hscale] with ξ hξ
    rw [hξ, scaleTwoPiSchwartz_apply, smul_eq_mul, mul_comm]
  rw [h1, ← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

private lemma I_pow_mul_integral_mellinVerticalScale_fourier_iteratedDeriv
    (g : Lp ℂ 2 (volume : Measure ℝ)) (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    Complex.I ^ k *
        ∫ y : ℝ, (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) y * iteratedDeriv k (ψ : ℝ → ℂ) y =
      (2 * Real.pi : ℂ) *
        ∫ x : ℝ, (((-x) ^ k : ℝ) • (g : ℝ → ℂ) x) * 𝓕 (scaleTwoPiSchwartz ψ) x := by
  have h1 : ∫ y : ℝ, (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) y * iteratedDeriv k (ψ : ℝ → ℂ) y =
      ∫ y : ℝ, (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 g) : ℝ → ℂ) y *
        ((SchwartzMap.derivCLM ℂ ℂ)^[k] ψ) y := by
    simp only [coeFn_iterate_derivCLM]
  rw [h1, integral_mellinVerticalScale_fourier_mul_schwartz g ((SchwartzMap.derivCLM ℂ ℂ)^[k] ψ),
    mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_left_comm, fourier_scaleTwoPiSchwartz_iterate_derivCLM_apply, Complex.real_smul]
  ring

private lemma mellinLogPullback_log_pow_smul (b : ℝ) (k : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • f t) x =
      ((-x) ^ k : ℝ) • mellinLogPullback b f x := by
  rw [mellinLogPullback_apply, mellinLogPullback_apply, Real.log_exp, smul_comm]

/-- Forward Mellin jet linear isometry `BLineSpace b (2 * N) →ₗᵢ[ℂ] SobolevJetAmbient N`, sending
`u` to the rescaled Mellin--Plancherel jet of its logarithmic moments `(log t)^k • u`. -/
noncomputable def mellinJetₗᵢ (b : ℝ) (N : ℕ) :
    BLineSpace b (2 * (N : ℝ)) →ₗᵢ[ℂ] SobolevJetAmbient N where
  toFun u :=
    WithLp.toLp 2 (fun k : Fin (N + 1) ↦
      scaleVerticalLp (Nat.choose N k : ℝ) (choose_pos_real k)
        (mellinPlancherelₗᵢ ℂ b
          ((memLp_log_pow_smul_mellinMeasure u k).toLp
            (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t))))
  map_add' u v := by
    ext1 k
    simp only [WithLp.ofLp_add, Pi.add_apply, ← map_add]
    congr 2
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_bLineMeasure_iff_mellinMeasure b (2 * (N : ℝ))).mp (Lp.coeFn_add u v)]
      with t ht
    rw [ht, Pi.add_apply, Pi.add_apply, smul_add]
  map_smul' c u := by
    ext1 k
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, ← map_smul]
    congr 2
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_bLineMeasure_iff_mellinMeasure b (2 * (N : ℝ))).mp (Lp.coeFn_smul c u)]
      with t ht
    rw [ht, Pi.smul_apply, Pi.smul_apply, smul_comm]
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, norm_scaleVerticalLp_sq,
      norm_mellinPlancherelₗᵢ]
    exact (norm_sq_bLineSpace_eq_sum u).symm

/-- Componentwise definitional evaluation of `mellinJetₗᵢ`. -/
theorem mellinJetₗᵢ_ofLp (b : ℝ) (N : ℕ) (u : BLineSpace b (2 * (N : ℝ))) (k : Fin (N + 1)) :
    (mellinJetₗᵢ b N u).ofLp k =
      scaleVerticalLp (Nat.choose N k : ℝ)
        (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)))
        (mellinPlancherelₗᵢ ℂ b
          ((memLp_log_pow_smul_mellinMeasure u k).toLp
            (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t))) := by rfl

/-- Squared-norm preservation of `mellinJetₗᵢ`. -/
theorem norm_mellinJet_sq (b : ℝ) (N : ℕ) (u : BLineSpace b (2 * (N : ℝ))) :
    ‖mellinJetₗᵢ b N u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [(mellinJetₗᵢ b N).norm_map u]

/-- The image of `mellinJetₗᵢ b N` lies in `BLineSobolevSpace N`. -/
theorem mellinJetₗᵢ_mem_bLineSobolevSpace (b : ℝ) (N : ℕ) (u : BLineSpace b (2 * (N : ℝ))) :
    mellinJetₗᵢ b N u ∈ BLineSobolevSpace N := by
  intro k ψ
  let uk : Fin (N + 1) → Lp ℂ 2 (mellinMeasure b) := fun j ↦
    (memLp_log_pow_smul_mellinMeasure u j).toLp
      (fun t : ℝ ↦ ((Real.log t) ^ (j : ℕ) : ℝ) • (u : ℝ → ℂ) t)
  let gk : Fin (N + 1) → Lp ℂ 2 (volume : Measure ℝ) := fun j ↦
    mellinLogPullbackL2ₗᵢ ℂ b (uk j)
  have hcomp : ∀ j : Fin (N + 1),
      ((mellinJetₗᵢ b N u).ofLp j : ℝ → ℂ) =ᵐ[volume]
        (mellinVerticalScaleL2ₗᵢ ℂ (𝓕 (gk j)) : ℝ → ℂ) := fun j ↦ by
    have hpl : mellinPlancherelₗᵢ ℂ b (uk j) = mellinVerticalScaleL2ₗᵢ ℂ (𝓕 (gk j)) := by
      rw [mellinPlancherelₗᵢ_def]
      rfl
    rw [mellinJetₗᵢ_ofLp]
    change ((scaleVerticalLp (Nat.choose N j : ℝ) (choose_pos_real j)
        (mellinPlancherelₗᵢ ℂ b (uk j))) : ℝ → ℂ) =ᵐ[volume] _
    rw [hpl]
    exact coeFn_scaleVerticalLp (Nat.choose N j : ℝ) (choose_pos_real j) _
  have hlhs : ∫ y : ℝ, ((mellinJetₗᵢ b N u).ofLp k : ℝ → ℂ) y * ψ y =
      (2 * Real.pi : ℂ) * ∫ x : ℝ, (gk k : ℝ → ℂ) x * 𝓕 (scaleTwoPiSchwartz ψ) x := by
    rw [← integral_mellinVerticalScale_fourier_mul_schwartz (gk k) ψ]
    refine integral_congr_ae ?_
    filter_upwards [hcomp k] with y hy
    rw [hy]
  have hrhs : Complex.I ^ (k : ℕ) *
        ∫ y : ℝ, ((mellinJetₗᵢ b N u).ofLp ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) y *
          iteratedDeriv (k : ℕ) ψ y =
      (2 * Real.pi : ℂ) *
        ∫ x : ℝ, (((-x) ^ (k : ℕ) : ℝ) • (gk ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) x) *
          𝓕 (scaleTwoPiSchwartz ψ) x := by
    rw [← I_pow_mul_integral_mellinVerticalScale_fourier_iteratedDeriv
      (gk ⟨0, Nat.zero_lt_succ N⟩) k ψ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hcomp ⟨0, Nat.zero_lt_succ N⟩] with y hy
    rw [hy]
  have hgk_ae : (gk k : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ((-x) ^ (k : ℕ) : ℝ) • (gk ⟨0, Nat.zero_lt_succ N⟩ : ℝ → ℂ) x := by
    have hgk_toLp : ∀ j : Fin (N + 1),
        (gk j : ℝ → ℂ) =ᵐ[volume]
          mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ (j : ℕ) : ℝ) • (u : ℝ → ℂ) t) :=
      fun j ↦ by
        dsimp only [gk, uk]
        rw [mellinLogPullbackL2ₗᵢ_toLp]
        exact MemLp.coeFn_toLp _
    filter_upwards [hgk_toLp k, hgk_toLp ⟨0, Nat.zero_lt_succ N⟩] with x hxk hx0
    rw [hxk, hx0, mellinLogPullback_log_pow_smul]
    simp only [pow_zero, one_smul]
  rw [hlhs, hrhs]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hgk_ae] with x hx
  rw [hx]

end ForwardIsometry

/-! ### 4. Surjectivity, isometric equivalence, and nontriviality -/

section EquivalenceAndNontriviality

/-- Surjectivity of `mellinJetₗᵢ b N` onto `BLineSobolevSpace N`. -/
theorem surjective_mellinJet_bLineSobolevSpace (b : ℝ) (N : ℕ)
    {Φ : SobolevJetAmbient N} (hΦ : Φ ∈ BLineSobolevSpace N) :
    ∃ u : BLineSpace b (2 * (N : ℝ)), mellinJetₗᵢ b N u = Φ := by
  let k0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  let Fk : Fin (N + 1) → Lp ℂ 2 mellinVerticalMeasure := fun k ↦
    unscaleVerticalLp (Nat.choose N k : ℝ) (choose_pos_real k) (Φ.ofLp k)
  let gk : Fin (N + 1) → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((mellinVerticalScaleL2ₗᵢ ℂ).symm (Fk k))
  have hFk_eq : ∀ k : Fin (N + 1), mellinVerticalScaleL2ₗᵢ ℂ (𝓕 (gk k)) = Fk k := fun k ↦ by
    change mellinVerticalScaleL2ₗᵢ ℂ
        (Lp.fourierTransformₗᵢ ℝ ℂ
          ((Lp.fourierTransformₗᵢ ℝ ℂ).symm ((mellinVerticalScaleL2ₗᵢ ℂ).symm (Fk k)))) = Fk k
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have hgk_ae : ∀ k : Fin (N + 1),
      (gk k : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ ((-x) ^ (k : ℕ) : ℝ) • (gk k0 : ℝ → ℂ) x := fun k ↦ by
    have hloc : LocallyIntegrable
        (fun x : ℝ ↦ ((-x) ^ (k : ℕ) : ℝ) • (gk k0 : ℝ → ℂ) x) volume :=
      LocallyIntegrable.continuous_smul (by fun_prop)
        ((Lp.memLp (gk k0)).locallyIntegrable one_le_two)
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (gk k) hloc fun η ↦ ?_
    let ψ : 𝓢(ℝ, ℂ) := unscaleTwoPiSchwartz (𝓕⁻ η)
    have hFψ : 𝓕 (scaleTwoPiSchwartz ψ) = η := by
      dsimp only [ψ]
      rw [scaleTwoPiSchwartz_unscaleTwoPiSchwartz, FourierTransform.fourier_fourierInv_eq]
    have hpair := hΦ k ψ
    have hlhs : ∫ y : ℝ, (Φ.ofLp k : ℝ → ℂ) y * ψ y =
        (2 * Real.pi : ℂ) * ∫ x : ℝ, (gk k : ℝ → ℂ) x * η x := by
      rw [← hFψ, ← integral_mellinVerticalScale_fourier_mul_schwartz (gk k) ψ, hFk_eq k]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_unscaleVerticalLp (Nat.choose N k : ℝ) (choose_pos_real k)
        (Φ.ofLp k)] with y hy
      rw [hy]
    have hrhs : Complex.I ^ (k : ℕ) *
          ∫ y : ℝ, (Φ.ofLp k0 : ℝ → ℂ) y * iteratedDeriv (k : ℕ) ψ y =
        (2 * Real.pi : ℂ) *
          ∫ x : ℝ, (((-x) ^ (k : ℕ) : ℝ) • (gk k0 : ℝ → ℂ) x) * η x := by
      rw [← hFψ, ← I_pow_mul_integral_mellinVerticalScale_fourier_iteratedDeriv
        (gk k0) k ψ, hFk_eq k0]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [coeFn_unscaleVerticalLp (Nat.choose N k0 : ℝ) (choose_pos_real k0)
        (Φ.ofLp k0)] with y hy
      rw [hy]
    rw [hlhs, hrhs] at hpair
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have heq := mul_left_cancel₀ h2pi hpair
    rw [Lp.toTemperedDistribution_apply]
    calc
      ∫ x : ℝ, η x • (gk k : ℝ → ℂ) x
        = ∫ x : ℝ, (gk k : ℝ → ℂ) x * η x :=
          integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
      _ = ∫ x : ℝ, (((-x) ^ (k : ℕ) : ℝ) • (gk k0 : ℝ → ℂ) x) * η x := heq
      _ = ∫ x : ℝ, η x • (((-x) ^ (k : ℕ) : ℝ) • (gk k0 : ℝ → ℂ) x) :=
          integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  let v0 : Lp ℂ 2 (mellinMeasure b) := (mellinLogPullbackL2ₗᵢ ℂ b).symm (gk k0)
  have hv0_pull : mellinLogPullback b (v0 : ℝ → ℂ) =ᵐ[volume] (gk k0 : ℝ → ℂ) := by
    have h := (coeFn_mellinLogPullbackL2ₗᵢ b v0).symm
    rwa [show mellinLogPullbackL2ₗᵢ ℂ b v0 = gk k0 from
      LinearIsometryEquiv.apply_symm_apply _ _] at h
  have hv0_pull_k : ∀ k : Fin (N + 1),
      mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (v0 : ℝ → ℂ) t) =ᵐ[volume]
        (gk k : ℝ → ℂ) := fun k ↦ by
    filter_upwards [hv0_pull, hgk_ae k] with x hx0 hxk
    rw [mellinLogPullback_log_pow_smul, hx0, hxk]
  have hv0_mem_k : ∀ k : Fin (N + 1),
      MemLp (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (v0 : ℝ → ℂ) t) 2 (mellinMeasure b) :=
    fun k ↦ memLp_two_mellinMeasure_iff_mellinLogPullback.mpr
      ((Lp.memLp (gk k)).ae_eq (hv0_pull_k k).symm)
  have hu_mem : MemLp (v0 : ℝ → ℂ) 2 (bLineMeasure b (2 * (N : ℝ))) :=
    memLp_bLineMeasure_two_mul_nat_iff.mpr hv0_mem_k
  let u : BLineSpace b (2 * (N : ℝ)) := hu_mem.toLp (v0 : ℝ → ℂ)
  refine ⟨u, ?_⟩
  ext1 k
  rw [mellinJetₗᵢ_ofLp]
  have hu_ae : (u : ℝ → ℂ) =ᵐ[mellinMeasure b] (v0 : ℝ → ℂ) :=
    (ae_bLineMeasure_iff_mellinMeasure b (2 * (N : ℝ))).mp hu_mem.coeFn_toLp
  have huk_eq : (memLp_log_pow_smul_mellinMeasure u k).toLp
        (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t) =
      (hv0_mem_k k).toLp (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (v0 : ℝ → ℂ) t) := by
    rw [MemLp.toLp_eq_toLp_iff]
    filter_upwards [hu_ae] with t ht
    rw [ht]
  have hlog_eq : mellinLogPullbackL2ₗᵢ ℂ b
        ((memLp_log_pow_smul_mellinMeasure u k).toLp
          (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t)) = gk k := by
    rw [huk_eq, mellinLogPullbackL2ₗᵢ_toLp]
    exact Lp.ext ((MemLp.coeFn_toLp _).trans (hv0_pull_k k))
  have hpl_eq : mellinPlancherelₗᵢ ℂ b
        ((memLp_log_pow_smul_mellinMeasure u k).toLp
          (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t)) = Fk k := by
    rw [mellinPlancherelₗᵢ_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      hlog_eq]
    exact hFk_eq k
  rw [hpl_eq]
  exact scaleVerticalLp_unscaleVerticalLp (Nat.choose N k : ℝ) (choose_pos_real k) (Φ.ofLp k)

private noncomputable def mellinJetToSobolevₗᵢ (b : ℝ) (N : ℕ) :
    BLineSpace b (2 * (N : ℝ)) →ₗᵢ[ℂ] BLineSobolevSpace N where
  toFun u := ⟨mellinJetₗᵢ b N u, mellinJetₗᵢ_mem_bLineSobolevSpace b N u⟩
  map_add' u v := Subtype.ext ((mellinJetₗᵢ b N).map_add u v)
  map_smul' c u := Subtype.ext ((mellinJetₗᵢ b N).map_smul c u)
  norm_map' u := (mellinJetₗᵢ b N).norm_map u

/-- **Unitary Mellin--Sobolev isometric equivalence**
$W_b^{2N,2}(\mathbb{R}_{>0}) \simeq_{\mathrm{isom}} H^N(b + i\mathbb{R})$ between the $b$-line
weighted $L^2$ space of even integer order $2N$ and the vertical-line Sobolev jet space. -/
noncomputable def mellinBLineEquiv (b : ℝ) (N : ℕ) :
    BLineSpace b (2 * (N : ℝ)) ≃ₗᵢ[ℂ] BLineSobolevSpace N :=
  LinearIsometryEquiv.ofSurjective (mellinJetToSobolevₗᵢ b N) fun x ↦
    let ⟨u, hu⟩ := surjective_mellinJet_bLineSobolevSpace b N x.2
    ⟨u, Subtype.ext hu⟩

/-- Ambient coercion of `mellinBLineEquiv b N u` coincides with `mellinJetₗᵢ b N u`. -/
@[simp]
theorem coe_mellinBLineEquiv (b : ℝ) (N : ℕ) (u : BLineSpace b (2 * (N : ℝ))) :
    (mellinBLineEquiv b N u : SobolevJetAmbient N) = mellinJetₗᵢ b N u := by rfl

/-- Lebesgue almost-everywhere identification of the `k`-th component of `mellinBLineEquiv b N u`
with the Mellin--Plancherel transform of `(log t)^k • u`. -/
theorem coeFn_mellinBLineEquiv_component (b : ℝ) (N : ℕ) (u : BLineSpace b (2 * (N : ℝ)))
    (k : Fin (N + 1)) :
    (((mellinBLineEquiv b N u : SobolevJetAmbient N).ofLp k :
        Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
      (mellinPlancherelₗᵢ ℂ b
        ((memLp_log_pow_smul_mellinMeasure u k).toLp
          (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t)) : ℝ → ℂ) := by
  rw [coe_mellinBLineEquiv, mellinJetₗᵢ_ofLp]
  exact coeFn_scaleVerticalLp (Nat.choose N k : ℝ) (choose_pos_real k) _

/-- On $L^1 \cap L^2$, the `k`-th component of `mellinBLineEquiv b N (hf.toLp f)` agrees
Lebesgue-almost everywhere with the vertical Mellin integral of `(log t)^k • f`. -/
theorem coeFn_mellinBLineEquiv_component_toLp {b : ℝ} {N : ℕ} {f : ℝ → ℂ}
    (hf : MemLp f 2 (bLineMeasure b (2 * (N : ℝ)))) (k : Fin (N + 1))
    (hmc : MellinConvergent (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t) b) :
    (((mellinBLineEquiv b N (hf.toLp f) : SobolevJetAmbient N).ofLp k :
        Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ mellin (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t)
        ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have hfk : MemLp (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t) 2 (mellinMeasure b) :=
    (memLp_bLineMeasure_two_mul_nat_iff.mp hf) k
  have htoLp_eq : (memLp_log_pow_smul_mellinMeasure (hf.toLp f) k).toLp
        (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (hf.toLp f : ℝ → ℂ) t) =
      hfk.toLp (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t) := by
    rw [MemLp.toLp_eq_toLp_iff]
    filter_upwards [(ae_bLineMeasure_iff_mellinMeasure b (2 * (N : ℝ))).mp hf.coeFn_toLp]
      with t ht
    rw [ht]
  refine (coeFn_mellinBLineEquiv_component b N (hf.toLp f) k).trans ?_
  rw [htoLp_eq]
  exact coeFn_mellinPlancherelₗᵢ_toLp hmc hfk

/-- Squared-norm preservation of `mellinBLineEquiv`. -/
theorem norm_sq_mellinBLineEquiv (b : ℝ) (N : ℕ) (u : BLineSpace b (2 * (N : ℝ))) :
    ‖mellinBLineEquiv b N u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [(mellinBLineEquiv b N).norm_map u]

/-- Inner-product preservation of `mellinBLineEquiv`. -/
theorem inner_mellinBLineEquiv (b : ℝ) (N : ℕ) (u v : BLineSpace b (2 * (N : ℝ))) :
    ⟪mellinBLineEquiv b N u, mellinBLineEquiv b N v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (mellinBLineEquiv b N).inner_map_map u v

private lemma bLineMeasure_Icc_half_one_lt_top (b s : ℝ) :
    bLineMeasure b s (Set.Icc (1 / 2 : ℝ) 1) < ⊤ := by
  let E : Set ℝ := Set.Icc (1 / 2 : ℝ) 1
  have hE_sub : E ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦
    Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp ht).1])
  have hmb : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * b - 1))) :=
    (measurable_id.pow_const (2 * b - 1)).ennreal_ofReal
  have hml : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((1 + (Real.log t) ^ 2) ^ (s / 2))) :=
    ((measurable_const.add (Real.measurable_log.pow_const 2)).pow_const (s / 2)).ennreal_ofReal
  have hmeas : bLineMeasure b s E =
      ∫⁻ t in E, ENNReal.ofReal (t ^ (2 * b - 1) * (1 + (Real.log t) ^ 2) ^ (s / 2)) ∂volume := by
    rw [bLineMeasure_eq_withDensity_mellinMeasure, mellinMeasure_def, ← withDensity_mul _ hmb hml,
      withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict_of_subset hE_sub]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have ht0 : 0 < t := hE_sub ht
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
  let w : ℝ → ℝ := fun t ↦ t ^ (2 * b - 1) * (1 + (Real.log t) ^ 2) ^ (s / 2)
  have hw_cont : ContinuousOn w E := by
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (hE_sub ht).ne'
    · refine ContinuousOn.rpow_const ?_ (fun t _ ↦ Or.inl (by positivity))
      exact continuousOn_const.add
        ((Real.continuousOn_log.mono fun t ht ↦ (hE_sub ht).ne').pow 2)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hle : bLineMeasure b s E ≤ ENNReal.ofReal C * volume E := by
    rw [hmeas]
    calc
      ∫⁻ t in E, ENNReal.ofReal (w t) ∂volume
        ≤ ∫⁻ _ in E, ENNReal.ofReal C ∂volume := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          exact (le_abs_self (w t)).trans (by simpa [Real.norm_eq_abs] using hC t ht)
      _ = ENNReal.ofReal C * volume E := by rw [setLIntegral_const]
  refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private lemma bLineMeasure_Icc_half_one_ne_zero (b s : ℝ) :
    bLineMeasure b s (Set.Icc (1 / 2 : ℝ) 1) ≠ 0 := by
  intro h0
  have hae : ∀ᵐ t ∂bLineMeasure b s, t ∉ Set.Icc (1 / 2 : ℝ) 1 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using h0
  rw [ae_bLineMeasure_iff, ae_iff] at hae
  have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦
    Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp ht).1])
  have hvol : volume (Set.Icc (1 / 2 : ℝ) 1) = 0 := by
    have h1 : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Icc (1 / 2 : ℝ) 1) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using hae
    rwa [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub] at h1
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
  linarith

/-- Explicit nonzero witness in `BLineSpace b s`, given by the indicator of `[1 / 2, 1]`. -/
theorem exists_ne_zero_bLineSpace (b s : ℝ) : ∃ u : BLineSpace b s, u ≠ 0 := by
  let E : Set ℝ := Set.Icc (1 / 2 : ℝ) 1
  have hf : MemLp (E.indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (bLineMeasure b s) :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr (bLineMeasure_Icc_half_one_lt_top b s).ne)
  refine ⟨hf.toLp (E.indicator (fun _ : ℝ ↦ (1 : ℂ))), fun h0 ↦ ?_⟩
  have hae : E.indicator (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[bLineMeasure b s] 0 := by
    refine hf.coeFn_toLp.symm.trans ?_
    rw [h0]
    exact Lp.coeFn_zero ℂ 2 (bLineMeasure b s)
  have hnot : ∀ᵐ t ∂bLineMeasure b s, t ∉ E := by
    filter_upwards [hae] with t ht htE
    rw [Set.indicator_of_mem htE, Pi.zero_apply] at ht
    exact one_ne_zero ht
  rw [ae_iff] at hnot
  exact bLineMeasure_Icc_half_one_ne_zero b s
    (by simpa only [not_not, Set.ofPred_mem_eq] using hnot)

/-- `BLineSpace b s` is nontrivial for all `b s : ℝ`. -/
instance instNontrivialBLineSpace (b s : ℝ) : Nontrivial (BLineSpace b s) :=
  let ⟨u, hu⟩ := exists_ne_zero_bLineSpace b s
  ⟨⟨u, 0, hu⟩⟩

/-- `BLineSobolevSpace N` is nontrivial for every `N : ℕ`. -/
instance instNontrivialBLineSobolevSpace (N : ℕ) : Nontrivial (BLineSobolevSpace N) :=
  let ⟨u, hu⟩ := exists_ne_zero_bLineSpace 0 (2 * (N : ℝ))
  ⟨⟨mellinBLineEquiv 0 N u, 0, fun h ↦
    hu ((mellinBLineEquiv 0 N).injective (by simpa only [map_zero] using h))⟩⟩

end EquivalenceAndNontriviality

end MeasureTheory.HardySobolev
