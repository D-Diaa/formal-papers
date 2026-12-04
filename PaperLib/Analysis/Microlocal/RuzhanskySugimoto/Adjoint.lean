module

public import PaperLib.Analysis.Microlocal.RuzhanskySugimoto.CotlarStein
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Integrable

/-!
# Parameterized Adjoint FIOs, Kohn–Nirenberg Identity Base Case, and Zero-Phase Sharpness

This module establishes the parameterized adjoint and integrated FIO $L^2$-boundedness proposition
`Microlocal.exists_fioAdjoint_L2_bound_Icc`, verifies the identity under standard Lean axioms base
case
`Microlocal.fioOscillatoryOp_neg_inner_one` for $\phi(y, \xi) = -\langle y, \xi \rangle$ and
$A \equiv 1$, and provides sharpness under standard Lean axioms witnesses showing that the global
phase
non-degeneracy hypothesis cannot be dropped (`\phi \equiv 0`).

## Main declarations

* `Microlocal.exists_fioAdjoint_L2_bound_Icc`: uniform $L^2$ operator-norm bound on `[0, T]` for
  parameterized adjoint FIOs `K^*(t, s)`, their adjoints `K(t, s)`, operator-norm continuity of
  `s ↦ K(t, s)` on `[0, T]`, and the integrated FIO bound for `∫ s in 0..t, K(t, s) (u s)`.
* `Microlocal.fioOscillatoryOp_neg_inner_one`: identity operator recovery for
  `φ(y, ξ) = -⟪y, ξ⟫_ℝ`, `A ≡ 1`.
* `Microlocal.not_fio_nondegeneracy_zero_phase`,
  `Microlocal.exists_testFunction_not_memLp_fioFourierSlice_zero_phase`,
  `Microlocal.not_bddAbove_fioOscillatoryOp_zero_phase_cutoff`: sharpness in Lean with standard
  axioms witnesses at
  `φ ≡ 0` for `0 < n`.
-/

public section

open scoped SchwartzMap FourierTransform RealInnerProductSpace InnerProductSpace ContDiff
  Distributions ENNReal NNReal
open MeasureTheory Real ContinuousLinearMap Metric Set Filter TauCeti TopologicalSpace

noncomputable section

namespace Microlocal

/-! ### Parameterized adjoint and integrated FIO $L^2$ bounds on `[0, T]` -/

section ParameterizedAdjoint

private lemma denseRange_testFunction_ambientToLp_two (n : ℕ) :
    DenseRange (TestFunction.ambientToLp 2 (volume : Measure (CoordinateSpace n)) :
      𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) →L[ℝ]
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) := by
  refine fun f ↦ (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε ↦ ?_
  obtain ⟨g, hgc, hfg, hg, _⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.half_pos hε.ne').ne'
  let M : ℝ≥0∞ := volume (cthickening (1 : ℝ) (tsupport g)) ^ (1 / (2 : ℝ))
  have hM : M ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hgc.isCompact.cthickening.measure_ne_top
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hM (ENNReal.half_pos hε.ne').ne'
  obtain ⟨ψ, hψK, hψ⟩ := hg.exists_testFunction_dist_le (Ω := ⊤) hgc.isCompact subset_rfl
    one_pos (subset_univ _) (NNReal.coe_pos.2 hη)
  refine ⟨_, mem_range_self ψ, ?_⟩
  have hsub_lp : eLpNorm (g - (ψ : CoordinateSpace n → ℂ)) 2 volume ≤ ε / 2 := by
    refine (eLpNorm_sub_le_of_dist_bdd volume (by norm_num)
      isClosed_cthickening.measurableSet.nullMeasurableSet η.coe_nonneg
      (hg.sub ψ.continuous).aestronglyMeasurable (fun x ↦ ?_)
      (fun x hx ↦ self_subset_cthickening _ (subset_tsupport _ hx))
      (fun x hx ↦ hψK (subset_tsupport _ hx))).trans ?_
    · rw [dist_comm]
      exact hψ x
    · rw [ENNReal.ofReal_coe_nnreal]
      exact hηε.le
  rw [Metric.mem_closedEBall', TestFunction.ambientToLp_apply, Lp.edist_def,
    ← ENNReal.add_halves ε]
  have hψ_mem : MemLp (ψ : CoordinateSpace n → ℂ) 2 (volume : Measure (CoordinateSpace n)) :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hae : (f : CoordinateSpace n → ℂ) - (hψ_mem.toLp ψ : CoordinateSpace n → ℂ) =ᵐ[volume]
      ((f : CoordinateSpace n → ℂ) - g) + (g - (ψ : CoordinateSpace n → ℂ)) := by
    filter_upwards [MemLp.coeFn_toLp hψ_mem] with x hx
    simp [hx]
  rw [eLpNorm_congr_ae hae]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hfg hsub_lp)

private lemma mixedDeriv_comp_fst {n : ℕ} (f : CoordinateSpace n → ℂ)
    (α β : List (Fin n)) (y ξ : CoordinateSpace n) :
    TauCeti.mixedDeriv α β (fun p : CoordinateSpace n × CoordinateSpace n ↦ f p.1) y ξ =
      if β = [] then TauCeti.coordinateDeriv α f y else 0 := by
  split_ifs with hβ
  · subst hβ
    simp [TauCeti.mixedDeriv_def, TauCeti.coordinateDeriv_nil]
  · simp only [TauCeti.mixedDeriv_def]
    have hconst : (fun y' : CoordinateSpace n ↦
        TauCeti.coordinateDeriv β (fun _ ↦ f y') ξ) = 0 := by
      ext y'
      exact congrFun (TauCeti.coordinateDeriv_const _ hβ) ξ
    rw [hconst, TauCeti.coordinateDeriv_zero, Pi.zero_apply]

private lemma neg_phase_nondegeneracy_fst {n : ℕ} {C : ℝ}
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hnd : ∀ x y ξ, C * ‖x - y‖ ≤
      ‖fderiv ℝ (fun η ↦ φ (x, η)) ξ - fderiv ℝ (fun η ↦ φ (y, η)) ξ‖) :
    ∀ x y ξ, C * ‖x - y‖ ≤
      ‖fderiv ℝ (fun η ↦ (-φ) (x, η)) ξ - fderiv ℝ (fun η ↦ (-φ) (y, η)) ξ‖ := by
  intro x y ξ
  have heq (z : CoordinateSpace n) : fderiv ℝ (fun η ↦ (-φ) (z, η)) ξ =
      -fderiv ℝ (fun η ↦ φ (z, η)) ξ :=
    fderiv_neg
  rw [heq x, heq y, neg_sub_neg]
  exact (hnd x y ξ).trans_eq (norm_sub_rev _ _)

private lemma neg_phase_nondegeneracy_snd {n : ℕ} {C : ℝ}
    {φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hnd : ∀ y ξ η, C * ‖ξ - η‖ ≤
      ‖fderiv ℝ (fun z ↦ φ (z, ξ)) y - fderiv ℝ (fun z ↦ φ (z, η)) y‖) :
    ∀ y ξ η, C * ‖ξ - η‖ ≤
      ‖fderiv ℝ (fun z ↦ (-φ) (z, ξ)) y - fderiv ℝ (fun z ↦ (-φ) (z, η)) y‖ := by
  intro y ξ η
  have heq (ζ : CoordinateSpace n) : fderiv ℝ (fun z ↦ (-φ) (z, ζ)) y =
      -fderiv ℝ (fun z ↦ φ (z, ζ)) y :=
    fderiv_neg
  rw [heq ξ, heq η, neg_sub_neg]
  exact (hnd y ξ η).trans_eq (norm_sub_rev _ _)

/-- **Parameterized adjoint and integrated FIO $L^2$-boundedness on `[0, T]`**
(cf. Ruzhansky–Sugimoto 2006 / `Prop-L2`):
for families of smooth real phases `φ t` (`t ∈ [0, T]`) satisfying uniform global non-degeneracy
and derivative bounds, and smooth amplitudes `A t s y` (`t, s ∈ [0, T]`) with uniform `y`-bounds up
to order `2n + 1` and uniform $C^{2n+1}$-continuity in `s ∈ [0, T]`, there exist bounded
$L^2(\mathbb{R}^n)$ operators `Kstar t s` (realizing `fioOscillatoryOp (-φ t) (fun p ↦ A t s p.1)`
and `K t s = (Kstar t s)†` with uniform operator-norm bound `‖K^*(t,s)‖, ‖K(t,s)‖ ≤ C' * M_A`,
operator-norm continuity `s ↦ K(t, s)` on `[0, T]`, and integrated $L^2$ bound
`‖∫ s in 0..t, K(t, s) (u s)‖ ≤ t * (C' * M_A) * M_u` for every strongly measurable `u` bounded by
`M_u` on `[0, T]`. -/
theorem exists_fioAdjoint_L2_bound_Icc (n : ℕ) {C C_φ : ℝ} (hC : 0 < C) (hCφ : 0 ≤ C_φ) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ (T M_A : ℝ), 0 ≤ T → 0 ≤ M_A →
        ∀ (φ : ℝ → CoordinateSpace n × CoordinateSpace n → ℝ)
          (A : ℝ → ℝ → CoordinateSpace n → ℂ),
          (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (φ t)) →
          (∀ t ∈ Icc 0 T, ∀ x y ξ, C * ‖x - y‖ ≤
            ‖fderiv ℝ (fun η ↦ φ t (x, η)) ξ - fderiv ℝ (fun η ↦ φ t (y, η)) ξ‖) →
          (∀ t ∈ Icc 0 T, ∀ y ξ η, C * ‖ξ - η‖ ≤
            ‖fderiv ℝ (fun z ↦ φ t (z, ξ)) y - fderiv ℝ (fun z ↦ φ t (z, η)) y‖) →
          (∀ t ∈ Icc 0 T, ∀ (α : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
            1 ≤ α.length → α.length ≤ 2 * n + 2 →
              ‖TauCeti.mixedDeriv α [j] (φ t) y ξ‖ ≤ C_φ) →
          (∀ t ∈ Icc 0 T, ∀ (β : List (Fin n)) (j : Fin n) (y ξ : CoordinateSpace n),
            1 ≤ β.length → β.length ≤ 2 * n + 2 →
              ‖TauCeti.mixedDeriv [j] β (φ t) y ξ‖ ≤ C_φ) →
          (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ContDiff ℝ ∞ (A t s)) →
          (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ (α : List (Fin n)) (y : CoordinateSpace n),
            α.length ≤ 2 * n + 1 → ‖TauCeti.coordinateDeriv α (A t s) y‖ ≤ M_A) →
          (∀ t ∈ Icc 0 T, ∀ ε > 0, ∃ δ > 0, ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T,
            |s₁ - s₂| < δ → ∀ (α : List (Fin n)) (y : CoordinateSpace n),
              α.length ≤ 2 * n + 1 →
                ‖TauCeti.coordinateDeriv α (A t s₁) y -
                  TauCeti.coordinateDeriv α (A t s₂) y‖ ≤ ε) →
          ∃ Kstar K : ℝ → ℝ →
              Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
                Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
            (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
              K t s = adjoint (Kstar t s) ∧
              ‖Kstar t s‖ ≤ C' * M_A ∧
              ‖K t s‖ ≤ C' * M_A ∧
              ∀ u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ),
                Kstar t s (TestFunction.ambientToLp 2 volume u) =ᵐ[volume]
                  fioOscillatoryOp (-φ t) (fun p ↦ A t s p.1) u) ∧
            (∀ t ∈ Icc 0 T, ContinuousOn (fun s ↦ K t s) (Icc 0 T)) ∧
            (∀ (u : ℝ → Lp ℂ 2 (volume : Measure (CoordinateSpace n))) (M_u : ℝ),
              AEStronglyMeasurable u (volume.restrict (Icc 0 T)) →
              (∀ s ∈ Icc 0 T, ‖u s‖ ≤ M_u) →
              ∀ t ∈ Icc 0 T,
                IntervalIntegrable (fun s ↦ K t s (u s)) volume 0 t ∧
                ‖∫ s in (0 : ℝ)..t, K t s (u s)‖ ≤ t * (C' * M_A) * M_u) := by
  obtain ⟨C', hC'0, hL2⟩ := exists_fioOscillatoryOp_L2_bound n hC hCφ
  refine ⟨C', hC'0, fun T M_A hT hMA φ A hφ_sm hnd1 hnd2 hφ1 hφ2 hA_sm hA_bd hA_cont ↦ ?_⟩
  have hKstar_exists (t s : ℝ) :
      ∃ S : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
          Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
        t ∈ Icc 0 T → s ∈ Icc 0 T →
          ‖S‖ ≤ C' * M_A ∧
          ∀ u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ),
            S (TestFunction.ambientToLp 2 volume u) =ᵐ[volume]
              fioOscillatoryOp (-φ t) (fun p ↦ A t s p.1) u := by
    by_cases hts : t ∈ Icc 0 T ∧ s ∈ Icc 0 T
    · obtain ⟨S, hSn, hS⟩ := hL2 (-φ t) (fun p ↦ A t s p.1) M_A hMA
        (hφ_sm t hts.1).neg ((hA_sm t hts.1 s hts.2).comp contDiff_fst)
        (neg_phase_nondegeneracy_fst (hnd1 t hts.1))
        (neg_phase_nondegeneracy_snd (hnd2 t hts.1))
        (fun α β y ξ hα _ ↦ by
          rw [mixedDeriv_comp_fst]
          split_ifs
          · exact hA_bd t hts.1 s hts.2 α y hα
          · simp [hMA])
        (fun α j y ξ hα1 hα2 ↦ by
          simpa [TauCeti.mixedDeriv_neg] using hφ1 t hts.1 α j y ξ hα1 hα2)
        (fun β j y ξ hβ1 hβ2 ↦ by
          simpa [TauCeti.mixedDeriv_neg] using hφ2 t hts.1 β j y ξ hβ1 hβ2)
      exact ⟨S, fun _ _ ↦ ⟨hSn, hS⟩⟩
    · exact ⟨0, fun ht hs ↦ absurd ⟨ht, hs⟩ hts⟩
  let Kstar : ℝ → ℝ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    fun t s ↦ (hKstar_exists t s).choose
  let K : ℝ → ℝ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    fun t s ↦ adjoint (Kstar t s)
  have hKstar_spec (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) :=
    (hKstar_exists t s).choose_spec ht hs
  have hK_cont (t : ℝ) (ht : t ∈ Icc 0 T) : ContinuousOn (fun s ↦ K t s) (Icc 0 T) := by
    refine Metric.continuousOn_iff.2 fun s₁ hs₁ ε hε ↦ ?_
    let ε' : ℝ := ε / (2 * max 1 C')
    have hε' : 0 < ε' := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hAδ⟩ := hA_cont t ht ε' hε'
    refine ⟨δ, hδ, fun s₂ hs₂ hs12 ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm] at hs12
    have hneg_φ : ContDiff ℝ ∞ (-φ t) := (hφ_sm t ht).neg
    have hA_diff_sm : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (A t s₂ - A t s₁) p.1) :=
      ((hA_sm t ht s₂ hs₂).sub (hA_sm t ht s₁ hs₁)).comp contDiff_fst
    obtain ⟨D, hDn, hD⟩ := hL2 (-φ t) (fun p ↦ (A t s₂ - A t s₁) p.1) ε' hε'.le
      hneg_φ hA_diff_sm
      (neg_phase_nondegeneracy_fst (hnd1 t ht))
      (neg_phase_nondegeneracy_snd (hnd2 t ht))
      (fun α β y ξ hα _ ↦ by
        rw [mixedDeriv_comp_fst]
        split_ifs
        · rw [sub_eq_add_neg, TauCeti.coordinateDeriv_add α (f := A t s₂) (g := -A t s₁)
              ((hA_sm t ht s₂ hs₂).of_le (WithTop.coe_le_coe.2 le_top))
              ((hA_sm t ht s₁ hs₁).neg.of_le (WithTop.coe_le_coe.2 le_top)),
            TauCeti.coordinateDeriv_neg, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
          exact norm_sub_rev (TauCeti.coordinateDeriv α (A t s₁) y) _ ▸
            hAδ s₁ hs₁ s₂ hs₂ hs12 α y hα
        · simp [hε'.le])
      (fun α j y ξ hα1 hα2 ↦ by
        simpa [TauCeti.mixedDeriv_neg] using hφ1 t ht α j y ξ hα1 hα2)
      (fun β j y ξ hβ1 hβ2 ↦ by
        simpa [TauCeti.mixedDeriv_neg] using hφ2 t ht β j y ξ hβ1 hβ2)
    have hdiff_eq : Kstar t s₂ - Kstar t s₁ = D := by
      refine ContinuousLinearMap.ext fun f ↦
        congrFun ((denseRange_testFunction_ambientToLp_two n).equalizer
          (Kstar t s₂ - Kstar t s₁).continuous D.continuous (funext fun u ↦ Lp.ext ?_)) f
      have hu2 := (hKstar_spec t ht s₂ hs₂).2 u
      have hu1 := (hKstar_spec t ht s₁ hs₁).2 u
      have huD := hD u
      have hi1 : Integrable (fioFourierSlice (-φ t) (fun p ↦ A t s₁ p.1) u) :=
        integrable_fioFourierSlice hC hCφ hMA hneg_φ
          ((hA_sm t ht s₁ hs₁).comp contDiff_fst)
          (neg_phase_nondegeneracy_snd (hnd2 t ht))
          (fun α y ξ hα ↦ by
            change ‖TauCeti.mixedDeriv α []
              (fun p : CoordinateSpace n × CoordinateSpace n ↦ A t s₁ p.1) y ξ‖ ≤ M_A
            rw [mixedDeriv_comp_fst]
            simp only [↓reduceIte]
            exact hA_bd t ht s₁ hs₁ α y hα)
          (fun α j y ξ hα1 hα2 ↦ by
            simpa [TauCeti.mixedDeriv_neg] using hφ1 t ht α j y ξ hα1 hα2) u
      have hi2 : Integrable (fioFourierSlice (-φ t) (fun p ↦ A t s₂ p.1) u) :=
        integrable_fioFourierSlice hC hCφ hMA hneg_φ
          ((hA_sm t ht s₂ hs₂).comp contDiff_fst)
          (neg_phase_nondegeneracy_snd (hnd2 t ht))
          (fun α y ξ hα ↦ by
            change ‖TauCeti.mixedDeriv α []
              (fun p : CoordinateSpace n × CoordinateSpace n ↦ A t s₂ p.1) y ξ‖ ≤ M_A
            rw [mixedDeriv_comp_fst]
            simp only [↓reduceIte]
            exact hA_bd t ht s₂ hs₂ α y hα)
          (fun α j y ξ hα1 hα2 ↦ by
            simpa [TauCeti.mixedDeriv_neg] using hφ1 t ht α j y ξ hα1 hα2) u
      have hsub_ae := Lp.coeFn_sub (Kstar t s₂ (TestFunction.ambientToLp 2 volume u))
        (Kstar t s₁ (TestFunction.ambientToLp 2 volume u))
      filter_upwards [hsub_ae, hu2, hu1, huD] with x hx hx2 hx1 hxD
      simp only [Function.comp_apply, sub_apply]
      dsimp only [Kstar] at hx ⊢
      rw [hx, Pi.sub_apply, hx2, hx1, hxD,
        show (fun p : CoordinateSpace n × CoordinateSpace n ↦ (A t s₂ - A t s₁) p.1) =
            (fun p ↦ A t s₂ p.1) - (fun p ↦ A t s₁ p.1) by ext; simp]
      exact (fioOscillatoryOp_sub_amp ((hA_sm t ht s₂ hs₂).continuous.comp continuous_fst)
        ((hA_sm t ht s₁ hs₁).continuous.comp continuous_fst) hneg_φ.continuous hi2 hi1 x).symm
    have hKdist : dist (K t s₂) (K t s₁) = ‖Kstar t s₂ - Kstar t s₁‖ := by
      rw [dist_eq_norm]
      change ‖adjoint (Kstar t s₂) - adjoint (Kstar t s₁)‖ = _
      rw [← map_sub]
      exact LinearIsometryEquiv.norm_map _ _
    rw [hKdist, hdiff_eq]
    refine hDn.trans_lt ?_
    calc C' * ε' ≤ max 1 C' * (ε / (2 * max 1 C')) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hε'.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  refine ⟨Kstar, K, fun t ht s hs ↦ ?_, hK_cont, fun u M_u hu_meas hu_bd t ht ↦ ?_⟩
  · exact ⟨rfl, (hKstar_spec t ht s hs).1,
      (LinearIsometryEquiv.norm_map _ _).trans_le (hKstar_spec t ht s hs).1,
      (hKstar_spec t ht s hs).2⟩
  · have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hK_meas : AEStronglyMeasurable (fun s ↦ K t s) (volume.restrict (Icc 0 t)) :=
      ((hK_cont t ht).mono hsub).aestronglyMeasurable measurableSet_Icc
    have hu_meas_t : AEStronglyMeasurable u (volume.restrict (Icc 0 t)) :=
      hu_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hKu_meas : AEStronglyMeasurable (fun s ↦ K t s (u s)) (volume.restrict (Icc 0 t)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂ hK_meas hu_meas_t
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hMu0 : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bd 0 h0_mem)
    have hKu_bd : ∀ s ∈ Icc 0 t, ‖K t s (u s)‖ ≤ (C' * M_A) * M_u := fun s hs ↦ by
      have hKn : ‖K t s‖ ≤ C' * M_A :=
        (LinearIsometryEquiv.norm_map _ _).trans_le (hKstar_spec t ht s (hsub hs)).1
      exact ((K t s).le_opNorm (u s)).trans (mul_le_mul hKn (hu_bd s (hsub hs)) (norm_nonneg _)
        (mul_nonneg hC'0 hMA))
    have hint : IntervalIntegrable (fun s ↦ K t s (u s)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact IntegrableOn.of_bound measure_Icc_lt_top hKu_meas ((C' * M_A) * M_u)
        (ae_restrict_of_forall_mem measurableSet_Icc hKu_bd)
    refine ⟨hint, ?_⟩
    calc ‖∫ s in (0 : ℝ)..t, K t s (u s)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖K t s (u s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (C' * M_A) * M_u :=
          intervalIntegral.integral_mono_on ht.1 hint.norm intervalIntegrable_const
            fun s hs ↦ hKu_bd s hs
      _ = t * (C' * M_A) * M_u := by
          simp [intervalIntegral.integral_const, smul_eq_mul]; ring

end ParameterizedAdjoint

/-! ### Base case $\phi(y, \xi) = -\langle y, \xi \rangle$, $A \equiv 1$ and zero-phase sharpness -/

section BaseCaseAndSharpness

/-- **Kohn–Nirenberg / Fourier inversion base case** (under standard Lean axioms):
for `φ(y, ξ) = -⟪y, ξ⟫_ℝ` and `A ≡ 1`, `fioOscillatoryOp φ A u` recovers `u` pointwise for every
smooth compactly supported test function `u ∈ 𝓓(ℝⁿ; ℂ)`. -/
theorem fioOscillatoryOp_neg_inner_one {n : ℕ} (u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ))
    (x : CoordinateSpace n) :
    fioOscillatoryOp (fun p : CoordinateSpace n × CoordinateSpace n ↦ -⟪p.1, p.2⟫_ℝ)
      (fun _ ↦ 1) u x = u x := by
  have hslice (ξ : CoordinateSpace n) :
      fioFourierSlice (fun p : CoordinateSpace n × CoordinateSpace n ↦ -⟪p.1, p.2⟫_ℝ)
        (fun _ ↦ 1) u ξ = 𝓕 (u : CoordinateSpace n → ℂ) ((2 * π)⁻¹ • ξ) := by
    rw [fioFourierSlice_def, Real.fourier_eq]
    congr 1 with y
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_one]
    congr 2
    simp [inner_smul_right]
    field_simp
  rw [fioOscillatoryOp_def]
  simp_rw [hslice]
  have hfun : (fun ξ : CoordinateSpace n ↦
      Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * 𝓕 (u : CoordinateSpace n → ℂ) ((2 * π)⁻¹ • ξ)) =
      fun ξ ↦ (fun ζ : CoordinateSpace n ↦
        𝐞 ⟪ζ, x⟫_ℝ • 𝓕 (u : CoordinateSpace n → ℂ) ζ) ((2 * π)⁻¹ • ξ) := by
    ext ξ
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 2
    simp [inner_smul_left, real_inner_comm]
    field_simp
  have hcov := Measure.integral_comp_inv_smul volume
    (fun ζ : CoordinateSpace n ↦ 𝐞 ⟪ζ, x⟫_ℝ • 𝓕 (u : CoordinateSpace n → ℂ) ζ) (2 * π)
  simp only [finrank_euclideanSpace_fin] at hcov
  rw [abs_of_pos (pow_pos two_pi_pos n)] at hcov
  rw [hfun, hcov, ← smul_assoc, smul_eq_mul,
    inv_mul_cancel₀ (pow_ne_zero n two_pi_pos.ne'), one_smul, ← Real.fourierInv_eq]
  exact congrFun (u.continuous.fourierInv_fourier_eq
    (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)
    (u.contDiff.integrable_fourier_of_hasCompactSupport u.hasCompactSupport)) x

/-- **Sharpness of global phase non-degeneracy (`φ ≡ 0`)**: in any positive dimension `0 < n`,
no constant `C > 0` satisfies the global phase non-degeneracy inequality for the zero phase. -/
theorem not_fio_nondegeneracy_zero_phase {n : ℕ} (hn : 0 < n) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ x y ξ : CoordinateSpace n, C * ‖x - y‖ ≤
        ‖fderiv ℝ (fun η ↦ (0 : CoordinateSpace n × CoordinateSpace n → ℝ) (x, η)) ξ -
          fderiv ℝ (fun η ↦ (0 : CoordinateSpace n × CoordinateSpace n → ℝ) (y, η)) ξ‖ := by
  rintro ⟨C, hC, h⟩
  have h0 := h (EuclideanSpace.single ⟨0, hn⟩ 1) 0 0
  simp only [Pi.zero_apply, sub_zero, PiLp.norm_single, norm_one, mul_one,
    fderiv_const_apply, norm_zero] at h0
  exact absurd h0 hC.not_ge

/-- **Failure of slice $L^p$ decay (`φ ≡ 0`, `A ≡ 1`)**: in any positive dimension `0 < n`, there
is a smooth compactly supported test function `u` whose zero-phase slice `fioFourierSlice 0 1 u`
is a nonzero constant and therefore fails to lie in `Lᵖ(ℝⁿ)` for every `0 < p < ∞` (in
particular `L¹` and `L²`). -/
theorem exists_testFunction_not_memLp_fioFourierSlice_zero_phase {n : ℕ} (hn : 0 < n) :
    ∃ u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ),
      ∀ {p : ℝ≥0∞}, p ≠ 0 → p ≠ ⊤ →
        ¬ MemLp (fioFourierSlice (0 : CoordinateSpace n × CoordinateSpace n → ℝ) 1 u) p volume := by
  let χ : ContDiffBump (0 : CoordinateSpace n) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) :=
    ⟨fun y ↦ (χ y : ℂ), Complex.ofRealCLM.contDiff.comp χ.contDiff,
      χ.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩
  refine ⟨u, fun {p} hp0 hp_top hmem ↦ ?_⟩
  have hconst : fioFourierSlice (0 : CoordinateSpace n × CoordinateSpace n → ℝ) 1 u =
      fun _ ↦ ((∫ y, χ y : ℝ) : ℂ) := by
    ext ξ
    simp only [fioFourierSlice_def, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul, Pi.one_apply, mul_one]
    exact integral_ofReal
  have hne : (((∫ y, χ y : ℝ) : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_eq_zero] using χ.integral_pos.ne'
  rw [hconst] at hmem
  have : Nontrivial (CoordinateSpace n) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0,
      ne_of_apply_ne (fun v ↦ v ⟨0, hn⟩) (by simp)⟩⟩
  have huniv : volume (univ : Set (CoordinateSpace n)) = ⊤ :=
    measure_univ_of_isAddLeftInvariant volume
  have he_top : eLpNorm (fun _ : CoordinateSpace n ↦ ((∫ y, χ y : ℝ) : ℂ)) p volume = ⊤ := by
    rw [eLpNorm_const' _ hp0 hp_top, huniv, ENNReal.top_rpow_of_pos
      (by simp [ENNReal.toReal_pos hp0 hp_top]), ENNReal.mul_top (by simp [hne])]
  exact hmem.eLpNorm_ne_top he_top

/-- **Failure of uniform $L^2$ boundedness (`φ ≡ 0`)**: in any positive dimension `0 < n`, there
exist a fixed nonzero test function `u` and a family of smooth amplitudes `A R (y, ξ) = χ(R⁻¹ • ξ)`
(`R ≥ 1`) with uniformly bounded mixed derivatives of all orders `|α|, |β| ≤ 2n + 1`, such that the
$L^2$ norms of `fioOscillatoryOp 0 (A R) u` are unbounded above as `R → ∞`. -/
theorem not_bddAbove_fioOscillatoryOp_zero_phase_cutoff {n : ℕ} (hn : 0 < n) :
    ∃ (u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ))
      (A : ℝ → CoordinateSpace n × CoordinateSpace n → ℂ) (M : ℝ),
      0 ≤ M ∧
      (∀ R ≥ 1, ContDiff ℝ ∞ (A R)) ∧
      (∀ R ≥ 1, ∀ (α β : List (Fin n)) (y ξ : CoordinateSpace n),
        α.length ≤ 2 * n + 1 → β.length ≤ 2 * n + 1 →
          ‖TauCeti.mixedDeriv α β (A R) y ξ‖ ≤ M) ∧
      ¬ BddAbove (Set.range fun R : {R : ℝ // 1 ≤ R} ↦
        (eLpNorm (fioOscillatoryOp (0 : CoordinateSpace n × CoordinateSpace n → ℝ) (A R.1) u)
          2 volume).toReal) := by
  let χ : ContDiffBump (0 : CoordinateSpace n) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) :=
    ⟨fun y ↦ (χ y : ℂ), Complex.ofRealCLM.contDiff.comp χ.contDiff,
      χ.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩
  let g : CoordinateSpace n → ℂ := fun ξ ↦ (χ ξ : ℂ)
  have hg_sm : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hg_cpt : HasCompactSupport g := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  let A : ℝ → CoordinateSpace n × CoordinateSpace n → ℂ := fun R p ↦ g (R⁻¹ • p.2)
  have hg_bds : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ i ≤ k, ∀ ξ, ‖iteratedFDeriv ℝ i g ξ‖ ≤ Ck := fun k ↦
    hg_cpt.exists_bound_iteratedFDeriv hg_sm k
  let M : ℝ := ∑ k ∈ Finset.range (2 * n + 2), (hg_bds k).choose
  refine ⟨u, A, M, Finset.sum_nonneg fun k _ ↦ (hg_bds k).choose_spec.1,
    fun R _ ↦ hg_sm.comp (contDiff_snd.const_smul R⁻¹), fun R hR α β y ξ hα hβ ↦ ?_, ?_⟩
  · rcases eq_or_ne α [] with rfl | hα_ne
    · rw [TauCeti.mixedDeriv_nil_comp_snd (fun ξ ↦ g (R⁻¹ • ξ)) β y ξ]
      have hle := TauCeti.norm_coordinateDeriv_le β
        ((hg_sm.comp (contDiff_id.const_smul R⁻¹)).of_le (WithTop.coe_le_coe.2 le_top)) ξ
      have hsc : ‖iteratedFDeriv ℝ β.length (fun ξ ↦ g (R⁻¹ • ξ)) ξ‖ ≤
          ‖R⁻¹‖ ^ β.length * ‖iteratedFDeriv ℝ β.length g (R⁻¹ • ξ)‖ := by
        rw [congrFun (iteratedFDeriv_comp_const_smul R⁻¹
          (hg_sm.of_le (WithTop.coe_le_coe.2 le_top)) (i := β.length)) ξ, norm_smul, norm_pow]
      have hRinv : ‖R⁻¹‖ ^ β.length ≤ 1 := by
        rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
      have hmem_range : β.length ∈ Finset.range (2 * n + 2) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le hβ)
      have hCk := ((hg_bds β.length).choose_spec.2 β.length le_rfl (R⁻¹ • ξ)).trans
        (Finset.single_le_sum (fun k _ ↦ (hg_bds k).choose_spec.1) hmem_range)
      exact hle.trans (hsc.trans ((mul_le_of_le_one_left (norm_nonneg _) hRinv).trans hCk))
    · rw [TauCeti.mixedDeriv_comp_snd (fun ξ ↦ g (R⁻¹ • ξ)) hα_ne β y ξ, norm_zero]
      exact Finset.sum_nonneg fun k _ ↦ (hg_bds k).choose_spec.1
  · let c_u : ℂ := ((∫ y, χ y : ℝ) : ℂ)
    have hcu_ne : c_u ≠ 0 := by simpa [c_u, Complex.ofReal_eq_zero] using χ.integral_pos.ne'
    let gS : 𝓢(CoordinateSpace n, ℂ) := hg_cpt.toSchwartzMap hg_sm
    have hgS_coe : ⇑gS = g := funext (hg_cpt.toSchwartzMap_toFun hg_sm)
    have hnorm_g : 0 < ‖gS.toLp 2 volume‖ := by
      rw [norm_pos_iff]
      intro h0
      have hae : (gS : CoordinateSpace n → ℂ) =ᵐ[volume] 0 := by
        filter_upwards [gS.coeFn_toLp 2 volume,
          Lp.coeFn_zero ℂ 2 (volume : Measure (CoordinateSpace n))] with x hx hz
        rw [← hx, h0, hz]
      have hfun := (gS.continuous.ae_eq_iff_eq volume continuous_const).1 hae
      have h00 := congrFun hfun 0
      rw [hgS_coe] at h00
      have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
      simp only [g, hχ0, Complex.ofReal_one] at h00
      exact one_ne_zero h00
    have hmem_Fg : MemLp (𝓕⁻ g) 2 volume := by
      rw [← hgS_coe, ← SchwartzMap.fourierInv_coe]
      exact (𝓕⁻ gS).memLp 2
    have he_g : eLpNorm (𝓕⁻ g) 2 volume = ENNReal.ofReal ‖gS.toLp 2 volume‖ := by
      rw [← SchwartzMap.norm_fourierInv_toL2_eq gS,
        SchwartzMap.norm_toLp (f := 𝓕⁻ gS) (p := 2) (μ := volume),
        SchwartzMap.fourierInv_coe, hgS_coe, ENNReal.ofReal_toReal hmem_Fg.eLpNorm_ne_top]
    have hslice (R : ℝ) (ξ : CoordinateSpace n) :
        fioFourierSlice (0 : CoordinateSpace n × CoordinateSpace n → ℝ) (A R) u ξ =
          c_u * g (R⁻¹ • ξ) := by
      simp only [fioFourierSlice_def, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, one_mul, A]
      change (∫ y : CoordinateSpace n, g (R⁻¹ • ξ) * (χ y : ℂ)) = _
      rw [integral_const_mul, mul_comm]
      dsimp only [c_u]
      congr 1
      exact integral_ofReal
    have hop_eq (R : ℝ) (hR : 1 ≤ R) :
        fioOscillatoryOp (0 : CoordinateSpace n × CoordinateSpace n → ℝ) (A R) u =
          c_u • 𝓕⁻ (fun ζ : CoordinateSpace n ↦ g (((2 * π)⁻¹ * R)⁻¹ • ζ)) := by
      ext x
      rw [fioOscillatoryOp_def, Pi.smul_apply, smul_eq_mul]
      simp_rw [hslice R]
      have hpull : (∫ ξ : CoordinateSpace n,
          Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * (c_u * g (R⁻¹ • ξ))) =
          c_u * ∫ ξ : CoordinateSpace n, Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * g (R⁻¹ • ξ) := by
        rw [← integral_const_mul]
        congr 1 with ξ
        ring
      have hfun : (fun ξ : CoordinateSpace n ↦
          Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * g (R⁻¹ • ξ)) =
          fun ξ ↦ (fun ζ : CoordinateSpace n ↦
            𝐞 ⟪ζ, x⟫_ℝ • g (((2 * π)⁻¹ * R)⁻¹ • ζ)) ((2 * π)⁻¹ • ξ) := by
        ext ξ
        dsimp only
        rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        have hR0 : R ≠ 0 := by linarith
        congr 2
        · simp [inner_smul_left, real_inner_comm]
          field_simp
        · rw [smul_smul]
          congr 1
          field_simp
      have hcov := Measure.integral_comp_inv_smul volume
        (fun ζ : CoordinateSpace n ↦ 𝐞 ⟪ζ, x⟫_ℝ • g (((2 * π)⁻¹ * R)⁻¹ • ζ)) (2 * π)
      simp only [finrank_euclideanSpace_fin] at hcov
      rw [abs_of_pos (pow_pos two_pi_pos n)] at hcov
      rw [hpull, hfun, hcov]
      simp only [Complex.real_smul, ← Real.fourierInv_eq]
      have hne : ((2 * (π : ℂ)) ^ n) ≠ 0 :=
        pow_ne_zero n (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_pos.ne'))
      push_cast
      field_simp [hne]
    have hnorm_val (R : ℝ) (hR : 1 ≤ R) :
        (eLpNorm (fioOscillatoryOp (0 : CoordinateSpace n × CoordinateSpace n → ℝ) (A R) u)
          2 volume).toReal =
          ‖c_u‖ * ((2 * π)⁻¹ ^ ((n : ℝ) / 2) * ‖gS.toLp 2 volume‖) * R ^ ((n : ℝ) / 2) := by
      have hRpos : 0 < (2 * π)⁻¹ * R := mul_pos (inv_pos.2 two_pi_pos) (by linarith)
      rw [hop_eq R hR, eLpNorm_const_smul,
        TauCeti.eLpNorm_fourierInv_comp_inv_smul g hRpos 2, he_g]
      simp only [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat, ENNReal.toReal_mul,
        ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hRpos.le _)]
      have hexp : (n : ℝ) - (n : ℝ) / 2 = (n : ℝ) / 2 := by ring
      rw [hexp, Real.mul_rpow (inv_pos.2 two_pi_pos).le (by linarith)]
      ring
    rintro ⟨B, hB⟩
    let c : ℝ := ‖c_u‖ * ((2 * π)⁻¹ ^ ((n : ℝ) / 2) * ‖gS.toLp 2 volume‖)
    have hc_pos : 0 < c := by
      have : 0 < ‖c_u‖ := norm_pos_iff.2 hcu_ne
      positivity
    let R₀ : ℝ := max 1 ((max B 0 / c + 1) ^ ((2 : ℝ) / (n : ℝ)))
    have hR₀ : 1 ≤ R₀ := le_max_left _ _
    have hmem : (eLpNorm (fioOscillatoryOp (0 : CoordinateSpace n × CoordinateSpace n → ℝ)
        (A R₀) u) 2 volume).toReal ≤ B := hB ⟨⟨R₀, hR₀⟩, rfl⟩
    rw [hnorm_val R₀ hR₀] at hmem
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hbase : 0 ≤ max B 0 / c + 1 := by positivity
    have hpow : max B 0 / c + 1 ≤ R₀ ^ ((n : ℝ) / 2) := by
      have h1 : ((max B 0 / c + 1) ^ ((2 : ℝ) / (n : ℝ))) ^ ((n : ℝ) / 2) ≤
          R₀ ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (le_max_right 1 _) (by positivity)
      rw [← Real.rpow_mul hbase, div_mul_div_cancel₀ hn_pos.ne',
        div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at h1
      exact h1
    have hlt : B < c * R₀ ^ ((n : ℝ) / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hpow hc_pos.le
      have h2 : c * (max B 0 / c + 1) = max B 0 + c := by field_simp
      linarith [le_max_left B 0]
    exact hlt.not_ge hmem

end BaseCaseAndSharpness

end Microlocal

end
