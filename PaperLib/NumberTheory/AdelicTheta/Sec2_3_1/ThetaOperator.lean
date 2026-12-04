/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_3_1.SSchwartz
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SAdelicGroup
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Norm

/-!
# The $S$-Local Adelic $\theta$-Function Operator $\Phi_{F, S}$

For a number field $F$ and a finite set $S$ of finite places of $F$, this module defines and
establishes the analytic estimates for the $S$-local adelic $\theta$-function operator
$$
  \Phi_{F, S} : \mathcal{S}(A_{F, S}) \longrightarrow C(\mathrm{GL}_1(A_{F, S})),
  \qquad
  \Phi_{F, S}(f)(g) := \sum_{\xi \in \mathcal{O}_{F, S}^\times} f(\xi g).
$$

## Main declarations

- `NumberField.AdelicTheta.sLocalThetaTerm`, `NumberField.AdelicTheta.sLocalThetaFun`,
  `NumberField.AdelicTheta.sLocalTheta`: the $\mathbb{C}$-linear $S$-local $\theta$-function
  operator valued in $C(\mathrm{GL}_1(A_{F, S}), \mathbb{C})$.
- `NumberField.AdelicTheta.summable_norm_sLocalThetaTerm`,
  `NumberField.AdelicTheta.tendstoUniformlyOn_sLocalTheta_of_isCompact`,
  `NumberField.AdelicTheta.continuous_sLocalThetaFun`,
  `NumberField.AdelicTheta.sLocalTheta_sUnit_mul`,
  `NumberField.AdelicTheta.sLocalThetaQuot`: absolute and uniform convergence on compact subsets,
  continuity, and $\mathcal{O}_{F, S}^\times$-invariance (descent to $J_{F, S}$).
- `NumberField.AdelicTheta.exists_const_norm_sLocalTheta_le_pow_inv`,
  `NumberField.AdelicTheta.exists_const_norm_sLocalTheta_le_eventually`: rapid decay as
  $|g|_{F, S} \to +\infty$ for any $f \in \mathcal{S}(A_{F, S})$ and any $N \in \mathbb{N}$.
- `NumberField.AdelicTheta.sLocalThetaDecaySeminorm`,
  `NumberField.AdelicTheta.continuous_sLocalThetaDecaySeminorm`,
  `NumberField.AdelicTheta.exists_const_norm_sLocalTheta_le_on_bounded`,
  `NumberField.AdelicTheta.exists_const_threshold_norm_sLocalTheta_le_on_bounded`: uniform rapid
  decay over any von Neumann bounded subset $B \subseteq \mathcal{S}(A_{F, S})$ (both on
  $|g|_{F, S} \ge 1$ and on $|g|_{F, S} > T_{B, N}$).
-/

public section
noncomputable section

open Bornology Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields
  Topology
open scoped NNReal Pointwise SchwartzMap

namespace NumberField.AdelicTheta

open NumberField.AdelicTheta.SUnitDecay
  (SFiniteAdeleRing SAdeleRing SIdeleGroup sIdeleInfiniteCoord sIdeleFiniteCoord
   coe_sIdeleInfiniteCoord coe_sIdeleFiniteCoord continuous_sIdeleInfiniteCoord
   continuous_sIdeleFiniteCoord)
open scoped NumberField.AdelicTheta.SUnitDecay

variable {F : Type*} [Field F] [NumberField F]

/-! ### Terms and local lower bounds on compact sets -/

section BasicBounds

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Single summand $f(\xi g)$ of the $S$-local adelic $\theta$-series. -/
def sLocalThetaTerm (f : SAdeleSchwartz F S)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S) : ℂ :=
  f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)

@[simp, grind =]
theorem sLocalThetaTerm_apply (f : SAdeleSchwartz F S)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S) :
    sLocalThetaTerm F S f ξ g =
      f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S) :=
  (rfl)

/-- The $S$-local $\theta$-function as a bare function on $\mathrm{GL}_1(A_{F, S})$:
$\Phi_{F, S}(f)(g) = \sum_{\xi \in \mathcal{O}_{F, S}^\times} f(\xi g)$. -/
def sLocalThetaFun (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) : ℂ :=
  ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F, sLocalThetaTerm F S f ξ g

/-- Defining formula for `sLocalThetaFun F S`. -/
theorem sLocalThetaFun_def (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    sLocalThetaFun F S f g =
      ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F, sLocalThetaTerm F S f ξ g :=
  (rfl)

/-- Every summand `g ↦ f(ξ g)` is continuous on $\mathrm{GL}_1(A_{F, S})$. -/
@[continuity, fun_prop]
theorem continuous_sLocalThetaTerm (f : SAdeleSchwartz F S)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    Continuous (sLocalThetaTerm F S f ξ) :=
  (continuous_sAdeleSchwartz F S f).comp
    (Units.continuous_val.comp (continuous_const.mul continuous_id))

/-- On any compact subset $K \subseteq \mathrm{GL}_1(A_{F, S})$, the local norms at all infinite
places and all finite places in $S$ admit uniform strictly positive lower bounds. -/
theorem exists_pos_lower_bounds_on_isCompact {K : Set (SIdeleGroup F S)} (hK : IsCompact K) :
    ∃ (c_inf c_fin : ℝ), 0 < c_inf ∧ 0 < c_fin ∧
      ∀ g ∈ K, (∀ w : InfinitePlace F, c_inf ≤ ‖(sIdeleInfiniteCoord w g : w.Completion)‖) ∧
        (∀ v : S, c_fin ≤ ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖) := by
  by_cases hne : K.Nonempty
  · have hinf_each (w : InfinitePlace F) :
        ∃ cw : ℝ, 0 < cw ∧ ∀ g ∈ K, cw ≤ ‖(sIdeleInfiniteCoord w g : w.Completion)‖ := by
      have hcont : Continuous fun g : SIdeleGroup F S ↦
          ‖(sIdeleInfiniteCoord w g : w.Completion)‖ :=
        continuous_norm.comp (Units.continuous_val.comp (continuous_sIdeleInfiniteCoord w))
      obtain ⟨g₀, _, hg₀⟩ := hK.exists_isMinOn hne hcont.continuousOn
      exact ⟨‖(sIdeleInfiniteCoord w g₀ : w.Completion)‖,
        norm_pos_iff.mpr (sIdeleInfiniteCoord w g₀).ne_zero, fun g hg ↦ hg₀ hg⟩
    choose cw hcw_pos hcw using hinf_each
    have hfin_each (v : S) :
        ∃ cv : ℝ, 0 < cv ∧ ∀ g ∈ K, cv ≤ ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ := by
      have hcont : Continuous fun g : SIdeleGroup F S ↦
          ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ :=
        continuous_norm.comp (Units.continuous_val.comp (continuous_sIdeleFiniteCoord v))
      obtain ⟨g₀, _, hg₀⟩ := hK.exists_isMinOn hne hcont.continuousOn
      exact ⟨‖(sIdeleFiniteCoord v g₀ : v.1.adicCompletion F)‖,
        norm_pos_iff.mpr (sIdeleFiniteCoord v g₀).ne_zero, fun g hg ↦ hg₀ hg⟩
    choose cv hcv_pos hcv using hfin_each
    let finMap : Option S → ℝ := fun i ↦ i.elim 1 cv
    refine ⟨Finset.univ.inf' Finset.univ_nonempty cw,
      Finset.univ.inf' Finset.univ_nonempty finMap, ?_, ?_,
      fun g hg ↦ ⟨fun w ↦ ?_, fun v ↦ ?_⟩⟩
    · rw [Finset.lt_inf'_iff]
      exact fun w _ ↦ hcw_pos w
    · rw [Finset.lt_inf'_iff]
      rintro (_ | v) _
      · exact one_pos
      · exact hcv_pos v
    · exact (Finset.inf'_le cw (Finset.mem_univ w)).trans (hcw w g hg)
    · exact (Finset.inf'_le finMap (Finset.mem_univ (some v))).trans (hcv v g hg)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, 1, one_pos, one_pos, fun _ h ↦ False.elim h⟩

/-- Every nonzero algebraic integer `y ∈ 𝓞 F` has mixed-space norm at least `1`. -/
theorem one_le_norm_mixedEmbedding_of_ne_zero (y : 𝓞 F) (hy : y ≠ 0) :
    1 ≤ ‖mixedEmbedding F (y : F)‖ := by
  have hyF : (y : F) ≠ 0 := fun h ↦ hy (RingOfIntegers.coe_eq_zero_iff.mp h)
  have hnorm_pos : 0 < ‖mixedEmbedding F (y : F)‖ :=
    norm_pos_iff.mpr fun h0 ↦
      hyF ((mixedEmbedding F).injective (h0.trans (map_zero (mixedEmbedding F)).symm))
  have hint_ne : Algebra.norm ℤ y ≠ 0 := by
    intro h0
    have hq0 : Algebra.norm ℚ (y : F) = 0 := by
      rw [← Algebra.coe_norm_int, h0, Int.cast_zero]
    exact hyF (Algebra.norm_eq_zero_iff.mp hq0)
  have hone_le_abs : (1 : ℝ) ≤ (|Algebra.norm ℚ (y : F)| : ℚ) := by
    have hq : (1 : ℚ) ≤ |Algebra.norm ℚ (y : F)| := by
      rw [← Algebra.coe_norm_int, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hint_ne
    exact_mod_cast hq
  have hprod_le : mixedEmbedding.norm (mixedEmbedding F (y : F)) ≤
      ‖mixedEmbedding F (y : F)‖ ^ Module.finrank ℚ F := by
    rw [mixedEmbedding.norm_apply]
    calc ∏ w : InfinitePlace F, normAtPlace w (mixedEmbedding F (y : F)) ^ w.mult
        ≤ ∏ w : InfinitePlace F, ‖mixedEmbedding F (y : F)‖ ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (normAtPlace_nonneg _ _) _) ?_
          intro w _
          refine pow_le_pow_left₀ (normAtPlace_nonneg _ _) ?_ _
          rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
          exact Finset.le_sup' (f := fun w' ↦ normAtPlace w' (mixedEmbedding F (y : F)))
            (Finset.mem_univ w)
      _ = ‖mixedEmbedding F (y : F)‖ ^ (∑ w : InfinitePlace F, w.mult) :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ = ‖mixedEmbedding F (y : F)‖ ^ Module.finrank ℚ F := by rw [sum_mult_eq]
  have hnorm_eq : mixedEmbedding.norm (mixedEmbedding F (y : F)) =
      ((|Algebra.norm ℚ (y : F)| : ℚ) : ℝ) := by
    rw [mixedEmbedding.norm_apply]
    simp_rw [mixedEmbedding.normAtPlace_apply]
    exact InfinitePlace.prod_eq_abs_norm (y : F)
  rw [hnorm_eq] at hprod_le
  have hpow_ge_one : (1 : ℝ) ≤ ‖mixedEmbedding F (y : F)‖ ^ Module.finrank ℚ F :=
    hone_le_abs.trans hprod_le
  by_contra hlt
  push Not at hlt
  have hpow_lt : ‖mixedEmbedding F (y : F)‖ ^ Module.finrank ℚ F < 1 :=
    pow_lt_one₀ hnorm_pos.le hlt (Module.finrank_pos (R := ℚ) (M := F)).ne'
  exact not_lt_of_ge hpow_ge_one hpow_lt

/-- Bounded-denominator $S$-units are bounded away from `0` in `mixedSpace F`. -/
theorem exists_pos_le_norm_mixedEmbedding_of_sUnit {R : S → ℝ} (hR : ∀ v : S, 0 ≤ R v) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        (∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤ R v) →
        δ ≤ ‖mixedEmbedding F ((ξ : Fˣ) : F)‖ := by
  obtain ⟨d, hd0, hd⟩ := exists_integer_mul_mem_ringOfIntegers_of_sUnit F S hR
  have hd_ne : (d : F) ≠ 0 := fun h ↦ hd0 (RingOfIntegers.coe_eq_zero_iff.mp h)
  have hd_pos : 0 < ‖mixedEmbedding F (d : F)‖ :=
    norm_pos_iff.mpr fun h0 ↦
      hd_ne ((mixedEmbedding F).injective (h0.trans (map_zero (mixedEmbedding F)).symm))
  refine ⟨‖mixedEmbedding F (d : F)‖⁻¹, inv_pos.mpr hd_pos, fun ξ hξ ↦ ?_⟩
  obtain ⟨y, hy⟩ := hd ξ hξ
  have hy_ne : y ≠ 0 := by
    intro h0
    have hy0 : (y : F) = 0 := by simp [h0]
    exact mul_ne_zero hd_ne (ξ : Fˣ).ne_zero (hy.symm.trans hy0)
  have hone : 1 ≤ ‖mixedEmbedding F (y : F)‖ := one_le_norm_mixedEmbedding_of_ne_zero F y hy_ne
  have hmul : ‖mixedEmbedding F (y : F)‖ ≤
      ‖mixedEmbedding F (d : F)‖ * ‖mixedEmbedding F ((ξ : Fˣ) : F)‖ := by
    rw [hy, map_mul]
    exact norm_mul_le _ _
  have h1 : 1 ≤ ‖mixedEmbedding F (d : F)‖ * ‖mixedEmbedding F ((ξ : Fˣ) : F)‖ := hone.trans hmul
  rw [inv_le_iff_one_le_mul₀ hd_pos, mul_comm]
  exact h1

/-- Uniform termwise bound for a pure tensor $f_\infty \otimes f_f$ on any region where the local
norms satisfy $c_{\inf} \le \|g_w\|$ and $c_{\mathrm{fin}} \le \|g_v\|$. -/
theorem norm_sLocalThetaTerm_pureTensor_le
    (f_inf : ArchSchwartz F) (f_fin : SFiniteSchwartz F S)
    {M R c_inf c_fin : ℝ} (hc_inf : 0 < c_inf) (hc_fin : 0 < c_fin)
    (hf_bound : ∀ x : SFiniteAdeleRing F S, ‖f_fin.1 x‖ ≤ M)
    (hf_supp : ∀ x : SFiniteAdeleRing F S, f_fin.1 x ≠ 0 → ∀ v : S, ‖x v‖ ≤ R)
    (k : ℕ) (g : SIdeleGroup F S)
    (hg_inf : ∀ w : InfinitePlace F, c_inf ≤ ‖(sIdeleInfiniteCoord w g : w.Completion)‖)
    (hg_fin : ∀ v : S, c_fin ≤ ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ‖sLocalThetaTerm F S (pureTensor F S f_inf f_fin) ξ g‖ ≤
      if ∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤
          R / c_fin
      then M * (c_inf ^ k)⁻¹ * SchwartzMap.seminorm ℂ k 0 f_inf *
          (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ k)⁻¹
      else 0 := by
  have hval : sLocalThetaTerm F S (pureTensor F S f_inf f_fin) ξ g =
      f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace F
          (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).1)) *
        f_fin.1 (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).2) := by
    rw [sLocalThetaTerm_apply, coe_pureTensor, archSchwartzEval_apply,
      InfiniteAdeleRing.homeomorphMixedSpace_apply]
  split_ifs with hξ
  · rw [hval, norm_mul]
    have hinf_eq :
        (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).1) =
          (g : SAdeleRing F S).1 * algebraMap F (InfiniteAdeleRing F) ((ξ : Fˣ) : F) :=
      funext fun w ↦ by
        change ((sUnitEmbedding F S ξ : SAdeleRing F S).1 w) * ((g : SAdeleRing F S).1 w) = _
        rw [mul_comm, coe_sUnitEmbedding, SUnitDecay.sAdeleRingAlgebraMap_fst]
        rfl
    have hnorm_ge : c_inf * ‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ≤
        ‖InfiniteAdeleRing.ringEquiv_mixedSpace F
          (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).1)‖ := by
      rw [hinf_eq, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
      exact mul_norm_le_norm_ringEquiv_mixedSpace_mul F (g : SAdeleRing F S).1
        (algebraMap F (InfiniteAdeleRing F) ((ξ : Fˣ) : F))
        fun w ↦ by simpa only [coe_sIdeleInfiniteCoord] using hg_inf w
    have hξ_pos : 0 < ‖mixedEmbedding F ((ξ : Fˣ) : F)‖ :=
      norm_mixedEmbedding_sUnit_pos F S ξ
    have hprod_pos : 0 < c_inf * ‖mixedEmbedding F ((ξ : Fˣ) : F)‖ := mul_pos hc_inf hξ_pos
    have hpow_le : (c_inf * ‖mixedEmbedding F ((ξ : Fˣ) : F)‖) ^ k ≤
        ‖InfiniteAdeleRing.ringEquiv_mixedSpace F
          (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).1)‖ ^ k :=
      pow_le_pow_left₀ hprod_pos.le hnorm_ge k
    have harch : ‖f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace F
          (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).1))‖ *
        (c_inf * ‖mixedEmbedding F ((ξ : Fˣ) : F)‖) ^ k ≤
        SchwartzMap.seminorm ℂ k 0 f_inf :=
      (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)).trans
        (norm_archSchwartz_mul_norm_pow_le F f_inf k _)
    have harch' : ‖f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace F
          (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).1))‖ ≤
        (c_inf ^ k)⁻¹ * SchwartzMap.seminorm ℂ k 0 f_inf *
          (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ k)⁻¹ := by
      have hpos_pow : 0 < (c_inf * ‖mixedEmbedding F ((ξ : Fˣ) : F)‖) ^ k :=
        pow_pos hprod_pos k
      have hdiv := (le_div_iff₀ hpos_pow).mpr harch
      calc ‖f_inf _‖
          ≤ SchwartzMap.seminorm ℂ k 0 f_inf /
              (c_inf * ‖mixedEmbedding F ((ξ : Fˣ) : F)‖) ^ k := hdiv
        _ = (c_inf ^ k)⁻¹ * SchwartzMap.seminorm ℂ k 0 f_inf *
              (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ k)⁻¹ := by
            rw [mul_pow, div_eq_mul_inv, mul_inv]
            ring
    calc ‖f_inf _‖ * ‖f_fin.1 _‖
        ≤ ((c_inf ^ k)⁻¹ * SchwartzMap.seminorm ℂ k 0 f_inf *
            (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ k)⁻¹) * M :=
          mul_le_mul harch' (hf_bound _) (norm_nonneg _) (by positivity)
      _ = M * (c_inf ^ k)⁻¹ * SchwartzMap.seminorm ℂ k 0 f_inf *
            (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ k)⁻¹ := by ring
  · have hzero :
        f_fin.1 (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).2) = 0 := by
      by_contra hne
      apply hξ
      intro v
      have hle : ‖(((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).2 v)‖ ≤ R :=
        hf_supp _ hne v
      have hmul_eq : (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).2 v) =
          (sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F) *
            (sIdeleFiniteCoord v g : v.1.adicCompletion F) := by
        rw [coe_sIdeleFiniteCoord, coe_sIdeleFiniteCoord]
        rfl
      rw [hmul_eq, norm_mul] at hle
      have hle2 : ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ * c_fin ≤
          R := (mul_le_mul_of_nonneg_left (hg_fin v) (norm_nonneg _)).trans hle
      exact (le_div_iff₀ hc_fin).mpr hle2
    rw [hval, hzero, mul_zero, norm_zero]

/-- The indicator majorant over bounded-denominator $S$-units is summable whenever the exponent
exceeds `[F : ℚ]`. -/
theorem summable_ite_inv_norm_mixedEmbedding_pow_of_sUnit {R : ℝ} (hR : 0 ≤ R)
    {r : ℕ} (hr : Module.finrank ℚ F < r) :
    Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      if ∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤ R
      then (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ r)⁻¹
      else 0 := by
  classical
  let s : Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
    {ξ | ∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤ R}
  have hsub : Summable (fun ξ : s ↦ (‖mixedEmbedding F ((ξ.1 : Fˣ) : F)‖ ^ r)⁻¹) :=
    summable_inv_norm_mixedEmbedding_pow_of_sUnit F S (R := fun _ : S ↦ R) (fun _ ↦ hR) hr
  have hind : Summable (s.indicator fun ξ ↦ (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ r)⁻¹) :=
    (summable_subtype_iff_indicator (s := s)).mp hsub
  refine hind.congr fun ξ ↦ ?_
  simp [Set.indicator, s]

end BasicBounds

/-! ### Convergence, continuity, and $S$-unit invariance -/

section ConvergenceAndOperator

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Uniform summable majorant on a compact subset $K \subseteq \mathrm{GL}_1(A_{F, S})$ for any
$f \in \mathcal{S}(A_{F, S})$. -/
theorem exists_summable_majorant_on_isCompact (f : SAdeleSchwartz F S)
    {K : Set (SIdeleGroup F S)} (hK : IsCompact K) :
    ∃ u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ, Summable u ∧
      ∀ ξ (g : SIdeleGroup F S), g ∈ K → ‖sLocalThetaTerm F S f ξ g‖ ≤ u ξ := by
  obtain ⟨m, f_inf, f_fin, hf⟩ := exists_finset_sum_pureTensor F S f
  obtain ⟨c_inf, c_fin, hc_inf, hc_fin, hK_bd⟩ := exists_pos_lower_bounds_on_isCompact F S hK
  have hpure (j : Fin m) :
      ∃ uj : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ, Summable uj ∧
        ∀ ξ (g : SIdeleGroup F S), g ∈ K →
          ‖sLocalThetaTerm F S (pureTensor F S (f_inf j) (f_fin j)) ξ g‖ ≤ uj ξ := by
    classical
    obtain ⟨M, R, _, hR, hf_bound, hf_supp⟩ :=
      exists_bound_and_radius_of_mem_sFiniteSchwartz F S (f_fin j)
    let r : ℕ := Module.finrank ℚ F + 1
    let C : ℝ := M * (c_inf ^ r)⁻¹ * SchwartzMap.seminorm ℂ r 0 (f_inf j)
    refine ⟨fun ξ ↦ C *
      (if ∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤
          R / c_fin
        then (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ r)⁻¹
        else 0), ?_, fun ξ g hg ↦ ?_⟩
    · exact (summable_ite_inv_norm_mixedEmbedding_pow_of_sUnit F S (div_nonneg hR hc_fin.le)
        (Nat.lt_succ_self _)).mul_left C
    · have hle := norm_sLocalThetaTerm_pureTensor_le F S (f_inf j) (f_fin j)
        hc_inf hc_fin hf_bound hf_supp r g (hK_bd g hg).1 (hK_bd g hg).2 ξ
      simpa only [C, mul_ite, mul_zero] using hle
  choose u hu_sum hu_le using hpure
  refine ⟨fun ξ ↦ ∑ j : Fin m, u j ξ, summable_sum fun j _ ↦ hu_sum j, fun ξ g hg ↦ ?_⟩
  have hterm_eq : sLocalThetaTerm F S f ξ g =
      ∑ j : Fin m, sLocalThetaTerm F S (pureTensor F S (f_inf j) (f_fin j)) ξ g := by
    rw [hf]
    simp [sLocalThetaTerm]
  rw [hterm_eq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hu_le j ξ g hg)

/-- For every $f \in \mathcal{S}(A_{F, S})$ and every $g \in \mathrm{GL}_1(A_{F, S})$, the
$S$-local $\theta$-series converges absolutely. -/
theorem summable_norm_sLocalThetaTerm (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      ‖sLocalThetaTerm F S f ξ g‖ := by
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_majorant_on_isCompact F S f isCompact_singleton
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ hu_le ξ g rfl) hu_sum

/-- For every $f \in \mathcal{S}(A_{F, S})$ and $g \in \mathrm{GL}_1(A_{F, S})$, the
$\theta$-series is summable in $\mathbb{C}$. -/
theorem summable_sLocalThetaTerm (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      sLocalThetaTerm F S f ξ g :=
  (summable_norm_sLocalThetaTerm F S f g).of_norm

/-- For every $f \in \mathcal{S}(A_{F, S})$, the finite partial sums of the $S$-local
$\theta$-series converge uniformly on every compact subset
$K \subseteq \mathrm{GL}_1(A_{F, S})$. -/
theorem tendstoUniformlyOn_sLocalTheta_of_isCompact (f : SAdeleSchwartz F S)
    {K : Set (SIdeleGroup F S)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (t : Finset ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) (g : SIdeleGroup F S) ↦
        ∑ ξ ∈ t, sLocalThetaTerm F S f ξ g)
      (sLocalThetaFun F S f) atTop K := by
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_majorant_on_isCompact F S f hK
  exact tendstoUniformlyOn_tsum hu_sum hu_le

/-- For every $f \in \mathcal{S}(A_{F, S})$, the sum $\Phi_{F, S}(f)$ is continuous on
$\mathrm{GL}_1(A_{F, S})$. -/
@[continuity, fun_prop]
theorem continuous_sLocalThetaFun (f : SAdeleSchwartz F S) :
    Continuous (sLocalThetaFun F S f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g₀
  have hunif := tendstoUniformlyOn_sLocalTheta_of_isCompact F S f hK_comp
  have hcont_on : ContinuousOn (sLocalThetaFun F S f) K :=
    hunif.continuousOn <| (Eventually.of_forall fun t ↦
      (continuous_finsetSum t fun ξ _ ↦ continuous_sLocalThetaTerm F S f ξ).continuousOn).frequently
  exact hcont_on.continuousAt hK_nhds

/-- $\Phi_{F, S}(f)$ is left-invariant under the discrete subgroup
$\mathcal{O}_{F, S}^\times \subseteq \mathrm{GL}_1(A_{F, S})$. -/
theorem sLocalThetaFun_sUnit_mul (f : SAdeleSchwartz F S)
    (η : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S) :
    sLocalThetaFun F S f (sUnitEmbedding F S η * g) = sLocalThetaFun F S f g := by
  unfold sLocalThetaFun sLocalThetaTerm
  have hcongr : (fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      f ((sUnitEmbedding F S ξ * (sUnitEmbedding F S η * g) : SIdeleGroup F S) :
        SAdeleRing F S)) =
      fun ξ ↦ f ((sUnitEmbedding F S (ξ * η) * g : SIdeleGroup F S) : SAdeleRing F S) := by
    funext ξ
    rw [map_mul, mul_assoc]
  rw [hcongr]
  exact (Equiv.mulRight η).tsum_eq fun ξ ↦
    f ((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S)

/-- Additivity of $\Phi_{F, S}$ on $\mathcal{S}(A_{F, S})$. -/
theorem sLocalThetaFun_add (f₁ f₂ : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    sLocalThetaFun F S (f₁ + f₂) g = sLocalThetaFun F S f₁ g + sLocalThetaFun F S f₂ g := by
  unfold sLocalThetaFun
  have hterm : (fun ξ ↦ sLocalThetaTerm F S (f₁ + f₂) ξ g) =
      fun ξ ↦ sLocalThetaTerm F S f₁ ξ g + sLocalThetaTerm F S f₂ ξ g := by
    funext ξ
    simp only [sLocalThetaTerm_apply, SAdeleSchwartz.add_apply]
  rw [hterm]
  exact (summable_sLocalThetaTerm F S f₁ g).tsum_add (summable_sLocalThetaTerm F S f₂ g)

/-- $\mathbb{C}$-homogeneity of $\Phi_{F, S}$ on $\mathcal{S}(A_{F, S})$. -/
theorem sLocalThetaFun_smul (c : ℂ) (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    sLocalThetaFun F S (c • f) g = c * sLocalThetaFun F S f g := by
  unfold sLocalThetaFun
  have hterm : (fun ξ ↦ sLocalThetaTerm F S (c • f) ξ g) =
      fun ξ ↦ c * sLocalThetaTerm F S f ξ g := by
    funext ξ
    simp only [sLocalThetaTerm_apply, SAdeleSchwartz.smul_apply]
  rw [hterm, tsum_mul_left]

/-- The $S$-local adelic $\theta$-function operator
$\Phi_{F, S} : \mathcal{S}(A_{F, S}) \to_{\mathbb{C}} C(\mathrm{GL}_1(A_{F, S}), \mathbb{C})$. -/
def sLocalTheta : SAdeleSchwartz F S →ₗ[ℂ] C(SIdeleGroup F S, ℂ) where
  toFun f := ⟨sLocalThetaFun F S f, continuous_sLocalThetaFun F S f⟩
  map_add' f₁ f₂ := ContinuousMap.ext fun g ↦ sLocalThetaFun_add F S f₁ f₂ g
  map_smul' c f := ContinuousMap.ext fun g ↦ sLocalThetaFun_smul F S c f g

@[simp, grind =]
theorem sLocalTheta_apply (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    sLocalTheta F S f g = sLocalThetaFun F S f g :=
  (rfl)

/-- Left-invariance of `sLocalTheta F S f` under $\mathcal{O}_{F, S}^\times$. -/
theorem sLocalTheta_sUnit_mul (f : SAdeleSchwartz F S)
    (η : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S) :
    sLocalTheta F S f (sUnitEmbedding F S η * g) = sLocalTheta F S f g :=
  sLocalThetaFun_sUnit_mul F S f η g

/-- Left-invariance of `sLocalTheta F S f` under any element of `sUnitSubgroup F S`. -/
theorem sLocalTheta_mem_sUnitSubgroup_mul (f : SAdeleSchwartz F S)
    {u : SIdeleGroup F S} (hu : u ∈ sUnitSubgroup F S) (g : SIdeleGroup F S) :
    sLocalTheta F S f (u * g) = sLocalTheta F S f g := by
  rcases SUnitDecay.mem_sUnitSubgroup_iff.mp hu with ⟨η, rfl⟩
  exact sLocalTheta_sUnit_mul F S f η g

/-- The $S$-local $\theta$-function descended to the $S$-idele class group
$J_{F, S} = \mathrm{GL}_1(A_{F, S}) / \mathcal{O}_{F, S}^\times$. -/
def sLocalThetaQuot : SAdeleSchwartz F S →ₗ[ℂ] C(SIdeleClassGroup F S, ℂ) where
  toFun f :=
    { toFun := Quotient.lift (sLocalTheta F S f) fun g₁ g₂ h ↦ by
        have hrel : g₁⁻¹ * g₂ ∈ sUnitSubgroup F S := (QuotientGroup.leftRel_apply).mp h
        have hmul : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        rw [hmul, mul_comm g₁, sLocalTheta_mem_sUnitSubgroup_mul F S f hrel]
      continuous_toFun := (sLocalTheta F S f).continuous.quotient_lift _ }
  map_add' f₁ f₂ := ContinuousMap.ext fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change sLocalTheta F S (f₁ + f₂) g = sLocalTheta F S f₁ g + sLocalTheta F S f₂ g
    simp
  map_smul' c f := ContinuousMap.ext fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change sLocalTheta F S (c • f) g = c * sLocalTheta F S f g
    simp

@[simp, grind =]
theorem sLocalThetaQuot_mk (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    sLocalThetaQuot F S f (QuotientGroup.mk g) = sLocalTheta F S f g :=
  (rfl)

end ConvergenceAndOperator

/-! ### Rapid decay estimates -/

section RapidDecay

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Core seminorm estimate on pure tensors: for every $N \in \mathbb{N}$ and every nonarchimedean
factor $f_f \in \mathcal{S}(A_{F, S_f})$, there exists a constant $C \ge 0$ (depending only on
$F, S, N, f_f$) such that for all $f_\infty \in \mathcal{S}(A_{F, \infty})$ and all
$g \in \mathrm{GL}_1(A_{F, S})$ with $|g|_{F, S} \ge 1$,
$$
  |g|_{F, S}^N \, |\Phi_{F, S}(f_\infty \otimes f_f)(g)|
    \le C \cdot \mathrm{seminorm}_{k, 0}(f_\infty)
$$
with $k = [F:\mathbb{Q}] \cdot N + ([F:\mathbb{Q}] + 1)$. -/
theorem exists_const_pureTensor_decay_bound (N : ℕ) (f_fin : SFiniteSchwartz F S) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f_inf : ArchSchwartz F) (g : SIdeleGroup F S),
        1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ) →
        ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N *
            ‖sLocalTheta F S (pureTensor F S f_inf f_fin) g‖ ≤
          C * SchwartzMap.seminorm ℂ
            (Module.finrank ℚ F * N + (Module.finrank ℚ F + 1)) 0 f_inf := by
  classical
  obtain ⟨E, hE_comp, _, hE_cov⟩ := exists_isCompact_sIdeleNormOne_fundamentalSet F S
  obtain ⟨c_inf, c_fin, hc_inf, hc_fin, hE_bd⟩ := exists_pos_lower_bounds_on_isCompact F S hE_comp
  obtain ⟨M, R, hM, hR, hf_bound, hf_supp⟩ :=
    exists_bound_and_radius_of_mem_sFiniteSchwartz F S f_fin
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_le_norm_mixedEmbedding_of_sUnit F S (R := fun _ : S ↦ R / c_fin)
      (fun _ ↦ div_nonneg hR hc_fin.le)
  let d : ℕ := Module.finrank ℚ F
  let k : ℕ := d * N + (d + 1)
  have hd_pos : 0 < d := Module.finrank_pos (R := ℚ) (M := F)
  have hsum_base :
      Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
        if ∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤
            R / c_fin
        then (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d + 1))⁻¹
        else 0 :=
    summable_ite_inv_norm_mixedEmbedding_pow_of_sUnit F S (div_nonneg hR hc_fin.le)
      (Nat.lt_succ_self d)
  let S₀ : ℝ := ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
    if ∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤ R / c_fin
    then (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d + 1))⁻¹
    else 0
  let C : ℝ := M * (c_inf ^ k)⁻¹ * (δ ^ (d * N))⁻¹ * S₀
  refine ⟨C, by positivity, fun f_inf g hg1 ↦ ?_⟩
  obtain ⟨ξ₀, e, heE, hξ₀⟩ := exists_sUnit_mul_mem_section_mul_fundamentalSet F S
    (sIdeleNormBalancedSection F S) (sIdeleNorm_sIdeleNormBalancedSection F S) hE_cov g
  set t : ℝ := ((sIdeleNorm F S g : ℝ≥0) : ℝ)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one hg1
  have hθ_eq : sLocalTheta F S (pureTensor F S f_inf f_fin) g =
      sLocalTheta F S (pureTensor F S f_inf f_fin)
        (sIdeleNormBalancedSection F S (sIdeleNorm F S g) * e) := by
    rw [← hξ₀, sLocalTheta_sUnit_mul]
  rw [hθ_eq]
  set g' : SIdeleGroup F S := sIdeleNormBalancedSection F S (sIdeleNorm F S g) * e
  set r : ℝ := t ^ (d : ℝ)⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht_pos _
  have hg'_inf : ∀ w : InfinitePlace F,
      c_inf * r ≤ ‖(sIdeleInfiniteCoord w g' : w.Completion)‖ := by
    intro w
    have hmul_w : (sIdeleInfiniteCoord w g' : w.Completion) =
        (sIdeleInfiniteCoord w (sIdeleNormBalancedSection F S (sIdeleNorm F S g)) : w.Completion) *
          (sIdeleInfiniteCoord w e : w.Completion) := by
      simp [g']
    rw [hmul_w, norm_mul, coe_sIdeleInfiniteCoord_sIdeleNormBalancedSection,
      InfinitePlace.Completion.norm_ofReal, abs_of_pos hr_pos, mul_comm c_inf]
    exact mul_le_mul_of_nonneg_left ((hE_bd e heE).1 w) hr_pos.le
  have hg'_fin : ∀ v : S, c_fin ≤ ‖(sIdeleFiniteCoord v g' : v.1.adicCompletion F)‖ := by
    intro v
    have hmul_v : sIdeleFiniteCoord v g' = sIdeleFiniteCoord v e := by
      simp [g']
    rw [hmul_v]
    exact (hE_bd e heE).2 v
  have hterm (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
      ‖sLocalThetaTerm F S (pureTensor F S f_inf f_fin) ξ g'‖ ≤
        (M * (c_inf ^ k)⁻¹ * (r ^ k)⁻¹ * (δ ^ (d * N))⁻¹ *
          SchwartzMap.seminorm ℂ k 0 f_inf) *
          (if ∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤
              R / c_fin
          then (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d + 1))⁻¹
          else 0) := by
    have hle := norm_sLocalThetaTerm_pureTensor_le F S f_inf f_fin
      (mul_pos hc_inf hr_pos) hc_fin hf_bound hf_supp k g' hg'_inf hg'_fin ξ
    refine hle.trans ?_
    split_ifs with hξ
    · have hδ_le : δ ≤ ‖mixedEmbedding F ((ξ : Fˣ) : F)‖ := hδ ξ hξ
      have hξ_pos : 0 < ‖mixedEmbedding F ((ξ : Fˣ) : F)‖ := norm_mixedEmbedding_sUnit_pos F S ξ
      have hpow_split : (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ k)⁻¹ =
          (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d * N))⁻¹ *
            (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d + 1))⁻¹ := by
        simp only [k, pow_add, mul_inv]
      have hδ_inv : (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d * N))⁻¹ ≤ (δ ^ (d * N))⁻¹ :=
        inv_anti₀ (pow_pos hδ_pos _) (pow_le_pow_left₀ hδ_pos.le hδ_le _)
      have hmul_inv : ((c_inf * r) ^ k)⁻¹ = (c_inf ^ k)⁻¹ * (r ^ k)⁻¹ := by
        rw [mul_pow, mul_inv]
      rw [hmul_inv, hpow_split]
      have hfac_nonneg : 0 ≤ M * ((c_inf ^ k)⁻¹ * (r ^ k)⁻¹) *
          SchwartzMap.seminorm ℂ k 0 f_inf *
          (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d + 1))⁻¹ := by positivity
      calc M * ((c_inf ^ k)⁻¹ * (r ^ k)⁻¹) * SchwartzMap.seminorm ℂ k 0 f_inf *
              ((‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d * N))⁻¹ *
                (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d + 1))⁻¹)
          = (M * ((c_inf ^ k)⁻¹ * (r ^ k)⁻¹) * SchwartzMap.seminorm ℂ k 0 f_inf *
              (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d + 1))⁻¹) *
              (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d * N))⁻¹ := by ring
        _ ≤ (M * ((c_inf ^ k)⁻¹ * (r ^ k)⁻¹) * SchwartzMap.seminorm ℂ k 0 f_inf *
              (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d + 1))⁻¹) * (δ ^ (d * N))⁻¹ :=
            mul_le_mul_of_nonneg_left hδ_inv hfac_nonneg
        _ = M * (c_inf ^ k)⁻¹ * (r ^ k)⁻¹ * (δ ^ (d * N))⁻¹ *
              SchwartzMap.seminorm ℂ k 0 f_inf *
              (‖mixedEmbedding F ((ξ : Fˣ) : F)‖ ^ (d + 1))⁻¹ := by ring
    · simp
  have hsum_norm : ‖sLocalTheta F S (pureTensor F S f_inf f_fin) g'‖ ≤
      (M * (c_inf ^ k)⁻¹ * (r ^ k)⁻¹ * (δ ^ (d * N))⁻¹ *
        SchwartzMap.seminorm ℂ k 0 f_inf) * S₀ := by
    have h1 := norm_tsum_le_tsum_norm (summable_norm_sLocalThetaTerm F S
      (pureTensor F S f_inf f_fin) g')
    have h2 := (summable_norm_sLocalThetaTerm F S (pureTensor F S f_inf f_fin) g').tsum_le_tsum
      hterm (hsum_base.mul_left _)
    rw [tsum_mul_left] at h2
    exact h1.trans h2
  have ht_pow : t ^ N ≤ r ^ k := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hrd : r ^ d = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, inv_mul_cancel₀ hd_ne, Real.rpow_one]
    have h1 : r ^ (d * N) = t ^ N := by
      rw [pow_mul, hrd]
    have h2 : 1 ≤ r ^ (d + 1) :=
      one_le_pow₀ (Real.one_le_rpow hg1 (inv_nonneg.mpr (Nat.cast_nonneg d)))
    calc t ^ N = t ^ N * 1 := (mul_one _).symm
      _ ≤ t ^ N * r ^ (d + 1) := mul_le_mul_of_nonneg_left h2 (pow_nonneg ht_pos.le N)
      _ = r ^ k := by rw [← h1, ← pow_add]
  have ht_mul_le : t ^ N * (r ^ k)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos hr_pos k)]
    exact ht_pow
  calc t ^ N * ‖sLocalTheta F S (pureTensor F S f_inf f_fin) g'‖
      ≤ t ^ N * ((M * (c_inf ^ k)⁻¹ * (r ^ k)⁻¹ * (δ ^ (d * N))⁻¹ *
          SchwartzMap.seminorm ℂ k 0 f_inf) * S₀) :=
        mul_le_mul_of_nonneg_left hsum_norm (pow_nonneg ht_pos.le N)
    _ = (t ^ N * (r ^ k)⁻¹) * (C * SchwartzMap.seminorm ℂ k 0 f_inf) := by
        simp only [C]; ring
    _ ≤ 1 * (C * SchwartzMap.seminorm ℂ k 0 f_inf) :=
        mul_le_mul_of_nonneg_right ht_mul_le (by positivity)
    _ = C * SchwartzMap.seminorm ℂ k 0 f_inf := one_mul _

/-- Rapid decay (global form on $|g|_{F, S} \ge 1$): for every
$f \in \mathcal{S}(A_{F, S})$ and every $N \in \mathbb{N}$, there exists $C_N > 0$ such that
$\|\Phi_{F, S}(f)(g)\| \le C_N |g|_{F, S}^{-N}$ whenever $|g|_{F, S} \ge 1$. -/
theorem exists_const_norm_sLocalTheta_le_pow_inv (f : SAdeleSchwartz F S) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : SIdeleGroup F S, 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ) →
      ‖sLocalTheta F S f g‖ ≤ C * (((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N)⁻¹ := by
  obtain ⟨m, f_inf, f_fin, hf⟩ := exists_finset_sum_pureTensor F S f
  have hpure (j : Fin m) :
      ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ g : SIdeleGroup F S, 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ) →
        ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N *
          ‖sLocalTheta F S (pureTensor F S (f_inf j) (f_fin j)) g‖ ≤ Cj := by
    obtain ⟨C, hC, hbd⟩ := exists_const_pureTensor_decay_bound F S N (f_fin j)
    refine ⟨C * SchwartzMap.seminorm ℂ (Module.finrank ℚ F * N + (Module.finrank ℚ F + 1)) 0
      (f_inf j), by positivity, fun g hg ↦ hbd (f_inf j) g hg⟩
  choose Cj hCj_nonneg hCj using hpure
  let C : ℝ := 1 + ∑ j : Fin m, Cj j
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ j : Fin m, Cj j := Finset.sum_nonneg fun j _ ↦ hCj_nonneg j
    linarith
  refine ⟨C, hC_pos, fun g hg ↦ ?_⟩
  have ht_pos : 0 < ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N :=
    pow_pos (lt_of_lt_of_le zero_lt_one hg) N
  rw [← div_eq_mul_inv, le_div_iff₀ ht_pos, mul_comm]
  have hsum_eq : sLocalTheta F S f g =
      ∑ j : Fin m, sLocalTheta F S (pureTensor F S (f_inf j) (f_fin j)) g := by
    rw [hf, map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  have hle : ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N * ‖sLocalTheta F S f g‖ ≤ ∑ j : Fin m, Cj j := by
    rw [hsum_eq]
    calc ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N *
            ‖∑ j : Fin m, sLocalTheta F S (pureTensor F S (f_inf j) (f_fin j)) g‖
        ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N *
            ∑ j : Fin m, ‖sLocalTheta F S (pureTensor F S (f_inf j) (f_fin j)) g‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht_pos.le
      _ = ∑ j : Fin m, ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N *
            ‖sLocalTheta F S (pureTensor F S (f_inf j) (f_fin j)) g‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin m, Cj j := Finset.sum_le_sum fun j _ ↦ hCj j g hg
  linarith

/-- Rapid decay (asymptotic form as $|g|_{F, S} \to +\infty$): for every
$f \in \mathcal{S}(A_{F, S})$ and every $N \in \mathbb{N}$, there exists $C_N > 0$ such that
$\|\Phi_{F, S}(f)(g)\| \le C_N |g|_{F, S}^{-N}$ eventually as $|g|_{F, S} \to +\infty$. -/
theorem exists_const_norm_sLocalTheta_le_eventually (f : SAdeleSchwartz F S) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ g : SIdeleGroup F S in Filter.comap (fun g ↦ ((sIdeleNorm F S g : ℝ≥0) : ℝ)) atTop,
        ‖sLocalTheta F S f g‖ ≤ C * (((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N)⁻¹ := by
  obtain ⟨C, hC, hbd⟩ := exists_const_norm_sLocalTheta_le_pow_inv F S f N
  refine ⟨C, hC, Filter.eventually_comap.mpr ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht g hg
  subst hg
  exact hbd g ht

/-- Boundedness of the weighted values $|g|_{F, S}^N \|\Phi_{F, S}(f)(g)\|$ on
$|g|_{F, S} \ge 1$. -/
theorem bddAbove_sLocalTheta_weighted (f : SAdeleSchwartz F S) (N : ℕ) :
    BddAbove (Set.range fun g : {g : SIdeleGroup F S // 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ)} ↦
      ((sIdeleNorm F S g.1 : ℝ≥0) : ℝ) ^ N * ‖sLocalTheta F S f g.1‖) := by
  obtain ⟨C, _, hC⟩ := exists_const_norm_sLocalTheta_le_pow_inv F S f N
  refine ⟨C, ?_⟩
  rintro _ ⟨g, rfl⟩
  have ht_pos : 0 < ((sIdeleNorm F S g.1 : ℝ≥0) : ℝ) ^ N :=
    pow_pos (lt_of_lt_of_le zero_lt_one g.2) N
  have h := hC g.1 g.2
  rw [← div_eq_mul_inv, le_div_iff₀ ht_pos, mul_comm] at h
  exact h

/-- The $N$-th rapid-decay $\mathbb{C}$-seminorm on $\mathcal{S}(A_{F, S})$:
$$
  q_N(f) := \sup_{|g|_{F, S} \ge 1} |g|_{F, S}^N \, |\Phi_{F, S}(f)(g)|.
$$ -/
def sLocalThetaDecaySeminorm (N : ℕ) : Seminorm ℂ (SAdeleSchwartz F S) where
  toFun f := ⨆ g : {g : SIdeleGroup F S // 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ)},
    ((sIdeleNorm F S g.1 : ℝ≥0) : ℝ) ^ N * ‖sLocalTheta F S f g.1‖
  map_zero' := by
    have hne : Nonempty {g : SIdeleGroup F S // 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ)} :=
      ⟨⟨1, by simp⟩⟩
    simp [map_zero]
  add_le' f₁ f₂ := by
    have hne : Nonempty {g : SIdeleGroup F S // 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ)} :=
      ⟨⟨1, by simp⟩⟩
    refine ciSup_le fun g ↦ ?_
    have h1 := le_ciSup (bddAbove_sLocalTheta_weighted F S f₁ N) g
    have h2 := le_ciSup (bddAbove_sLocalTheta_weighted F S f₂ N) g
    have htri : ‖sLocalTheta F S (f₁ + f₂) g.1‖ ≤
        ‖sLocalTheta F S f₁ g.1‖ + ‖sLocalTheta F S f₂ g.1‖ := by
      rw [map_add, ContinuousMap.add_apply]
      exact norm_add_le _ _
    have hmul := mul_le_mul_of_nonneg_left htri
      (pow_nonneg (coe_sIdeleNorm_pos F S g.1).le N)
    rw [mul_add] at hmul
    exact hmul.trans (add_le_add h1 h2)
  neg' f := by
    congr 1
    funext g
    rw [map_neg, ContinuousMap.neg_apply, norm_neg]
  smul' c f := by
    have hfun : (fun g : {g : SIdeleGroup F S // 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ)} ↦
        ((sIdeleNorm F S g.1 : ℝ≥0) : ℝ) ^ N * ‖sLocalTheta F S (c • f) g.1‖) =
        fun g ↦ ‖c‖ * (((sIdeleNorm F S g.1 : ℝ≥0) : ℝ) ^ N * ‖sLocalTheta F S f g.1‖) := by
      funext g
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, norm_mul]
      ring
    rw [hfun]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

/-- Pointwise bound by `sLocalThetaDecaySeminorm F S N`. -/
theorem mul_norm_sLocalTheta_le_decaySeminorm (N : ℕ) (f : SAdeleSchwartz F S)
    {g : SIdeleGroup F S} (hg : 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ)) :
    ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N * ‖sLocalTheta F S f g‖ ≤
      sLocalThetaDecaySeminorm F S N f :=
  le_ciSup (bddAbove_sLocalTheta_weighted F S f N) ⟨g, hg⟩

/-- Each rapid-decay seminorm `sLocalThetaDecaySeminorm F S N` is continuous on
$\mathcal{S}(A_{F, S})$ equipped with its locally convex inductive-limit topology. -/
@[continuity, fun_prop]
theorem continuous_sLocalThetaDecaySeminorm (N : ℕ) :
    Continuous (sLocalThetaDecaySeminorm F S N) := by
  rw [continuous_seminorm_sAdeleSchwartz_iff]
  intro f_fin
  obtain ⟨C, hC, hbd⟩ := exists_const_pureTensor_decay_bound F S N f_fin
  refine continuous_seminorm_of_le_schwartzSeminorm F
    (k := Module.finrank ℚ F * N + (Module.finrank ℚ F + 1)) hC fun f_inf ↦ ?_
  rw [Seminorm.comp_apply, pureTensorLinearMap_apply]
  change (⨆ g : {g : SIdeleGroup F S // 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ)},
    ((sIdeleNorm F S g.1 : ℝ≥0) : ℝ) ^ N *
      ‖sLocalTheta F S (pureTensor F S f_inf f_fin) g.1‖) ≤ _
  have hne : Nonempty {g : SIdeleGroup F S // 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ)} :=
    ⟨⟨1, by simp⟩⟩
  exact ciSup_le fun g ↦ hbd f_inf g.1 g.2

/-- Uniform rapid decay on $|g|_{F, S} \ge 1$: for every von Neumann bounded subset
$B \subseteq \mathcal{S}(A_{F, S})$ and every $N \in \mathbb{N}$, there exists a uniform constant
$C_{B, N} > 0$ such that
$$
  \|\Phi_{F, S}(f)(g)\| \le C_{B, N} \, |g|_{F, S}^{-N}
$$
for all $f \in B$ and all $g \in \mathrm{GL}_1(A_{F, S})$ with $|g|_{F, S} \ge 1$. -/
theorem exists_const_norm_sLocalTheta_le_on_bounded
    {B : Set (SAdeleSchwartz F S)} (hB : IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ B, ∀ g : SIdeleGroup F S,
      1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ) →
      ‖sLocalTheta F S f g‖ ≤ C * (((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N)⁻¹ := by
  obtain ⟨C, hC_pos, hC⟩ := bddAbove_image_of_isVonNBounded_of_continuous_seminorm F S hB
    (continuous_sLocalThetaDecaySeminorm F S N)
  refine ⟨C, hC_pos, fun f hf g hg ↦ ?_⟩
  have ht_pos : 0 < ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N :=
    pow_pos (lt_of_lt_of_le zero_lt_one hg) N
  rw [← div_eq_mul_inv, le_div_iff₀ ht_pos, mul_comm]
  exact (mul_norm_sLocalTheta_le_decaySeminorm F S N f hg).trans (hC f hf)

/-- Uniform rapid decay beyond a threshold: for every von Neumann bounded subset
$B \subseteq \mathcal{S}(A_{F, S})$ and every $N \in \mathbb{N}$, there exist $C_{B, N} > 0$ and
$T_{B, N} > 0$ such that
$$
  \|\Phi_{F, S}(f)(g)\| \le C_{B, N} \, |g|_{F, S}^{-N}
$$
for all $f \in B$ and all $g \in \mathrm{GL}_1(A_{F, S})$ with $|g|_{F, S} > T_{B, N}$. -/
theorem exists_const_threshold_norm_sLocalTheta_le_on_bounded
    {B : Set (SAdeleSchwartz F S)} (hB : IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ f ∈ B, ∀ g : SIdeleGroup F S,
      T < ((sIdeleNorm F S g : ℝ≥0) : ℝ) →
      ‖sLocalTheta F S f g‖ ≤ C * (((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N)⁻¹ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_norm_sLocalTheta_le_on_bounded F S hB N
  exact ⟨C, 1, hC_pos, one_pos, fun f hf g hg ↦ hC f hf g hg.le⟩

end RapidDecay

end NumberField.AdelicTheta
