module

public import PaperLib.Analysis.PDE.AlmgrenWeissMonotonicity

import PaperLib.Analysis.PDE.CaffarelliSilvestre.MinPrinciple
import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Weyl Harmonicity, Schwarz Reflection, Mean-Value Bounds, and Energy Growth for Signorini

Analytical foundations under standard Lean axioms for localized distributional solutions `v` of the
zero-obstacle Signorini thin-obstacle problem (`a = 0`) on `B_R(0) ⊆ ℝ^{N+1}`:

* `PaperLib.Analysis.PDE.harmonicOnNhd_sdiff_thinCoincidenceSet`: Weyl harmonicity outside the
  thin coincidence set.
* `PaperLib.Analysis.PDE.harmonicOnNhd_oddReflect_ball`: Schwarz odd reflection across
  `{x_{N+1} = 0}` on Euclidean balls centered in `{x_{N+1} ≥ 0}`.
* `PaperLib.Analysis.PDE.abs_le_setAverage_ball_of_solvesLocalizedThinObstacle`: subharmonic ball
  mean-value bound for `|v|`.
* `PaperLib.Analysis.PDE.monotoneOn_sphereHeightEnergy_div_pow_of_frequency_ge`: monotonicity of
  `ρ ↦ H(ρ, w; 0) / ρ^{N + 3}` from the minimal Almgren frequency lower bound `N(ρ, w; 0) ≥ 3 / 2`.

## References

* I. Athanasopoulos, L. A. Caffarelli, *Optimal regularity of lower dimensional obstacle problems*,
  Zap. Nauchn. Sem. POMI **310** (2004), 10–26; J. Math. Sci. **132** (2006), 274–284
  (`10.1007/s10958-005-0496-1`).
* I. Athanasopoulos, L. A. Caffarelli, S. Salsa, *The structure of the free boundary for lower
  dimensional obstacle problems*, Amer. J. Math. **130** (2008), 485–498
  (`10.1353/ajm.2008.0016`).
* A. Petrosyan, H. Shahgholian, N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, AMS GSM **136**, 2012 (`10.1090/gsm/136`), Chapter 9.
-/

public section
noncomputable section
namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped _root_.ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Weyl Harmonicity Off the Coincidence Set and Schwarz Odd Reflection -/
section WeylAndSchwarz

private lemma partialDeriv_reflectVertical_thinEmbed {N : ℕ} {φ : 𝔼[N + 1] → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x' : 𝔼[N]) :
    partialDeriv (Fin.last N) (fun x ↦ φ (CaffarelliSilvestre.reflectVertical x))
        (CaffarelliSilvestre.thinEmbed x') =
      -partialDeriv (Fin.last N) φ (CaffarelliSilvestre.thinEmbed x') := by
  have hd : HasFDerivAt (fun x ↦ φ (CaffarelliSilvestre.reflectVertical x))
      ((fderiv ℝ φ (CaffarelliSilvestre.thinEmbed x')).comp
        (CaffarelliSilvestre.reflectVerticalLIE (N := N)).toContinuousLinearMap)
      (CaffarelliSilvestre.thinEmbed x') := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ (CaffarelliSilvestre.thinEmbed x'))
        (CaffarelliSilvestre.reflectVerticalLIE (CaffarelliSilvestre.thinEmbed x')) := by
      simpa [CaffarelliSilvestre.reflectVerticalLIE_apply,
        CaffarelliSilvestre.reflectVertical_thinEmbed]
        using (hφ.differentiable (by simp) (CaffarelliSilvestre.thinEmbed x')).hasFDerivAt
    have h2 : HasFDerivAt (CaffarelliSilvestre.reflectVerticalLIE (N := N))
        (CaffarelliSilvestre.reflectVerticalLIE (N := N)).toContinuousLinearMap
        (CaffarelliSilvestre.thinEmbed x') :=
      (CaffarelliSilvestre.reflectVerticalLIE (N := N)).toContinuousLinearMap.hasFDerivAt
    exact h1.comp (CaffarelliSilvestre.thinEmbed x') h2
  rw [partialDeriv_apply, partialDeriv_apply, hd.fderiv]
  have hsingle : CaffarelliSilvestre.reflectVertical (EuclideanSpace.single (Fin.last N) (1 : ℝ)) =
      -EuclideanSpace.single (Fin.last N) (1 : ℝ) := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [CaffarelliSilvestre.reflectVertical_def, CaffarelliSilvestre.verticalCoord_def]
    · simp [CaffarelliSilvestre.reflectVertical_def, CaffarelliSilvestre.horizontalProj_def,
        Fin.castSucc_ne_last]
  change (fderiv ℝ φ (CaffarelliSilvestre.thinEmbed x'))
      (CaffarelliSilvestre.reflectVertical (EuclideanSpace.single (Fin.last N) (1 : ℝ))) = _
  rw [hsingle, map_neg]

private lemma isDistributionalLaHarmonic_zero_of_harmonicOnNhd {N : ℕ}
    {U : Set (𝔼[N + 1])} (hU : IsOpen U) {u : 𝔼[N + 1] → ℝ} (hu : HarmonicOnNhd u U) :
    CaffarelliSilvestre.IsNeumannDistributionalLaHarmonic 0 U u := by
  intro φ hφ
  let Ω : Opens (𝔼[N + 1]) := ⟨U, hU⟩
  let ψ : 𝓓(Ω, ℝ) := ⟨φ, hφ.1, hφ.2.1, hφ.2.2.1⟩
  have hweak := (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := Ω)
    hu.contDiffOn.continuousOn).mp hu
  have hcongr : (fun x ↦ u x * CaffarelliSilvestre.caffarelliSilvestreOp 0 φ x) =
      fun x ↦ Δ (ψ : 𝔼[N + 1] → ℝ) x • u x := funext fun x ↦ by
    rw [CaffarelliSilvestre.caffarelliSilvestreOp_zero_eq_laplacian
      ((hφ.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt), smul_eq_mul, mul_comm]
    rfl
  rw [hcongr]
  exact ⟨TauCeti.integrable_laplacian_smul_of_locallyIntegrableOn hweak.locallyIntegrableOn ψ,
    hweak.integral_laplacian_smul_eq_zero ψ⟩

/-- Any localized distributional solution of the zero-obstacle Signorini problem on `B_R(0)` is
classically harmonic on `B_R(0) \ thinCoincidenceSet 0 v`. -/
theorem harmonicOnNhd_sdiff_thinCoincidenceSet {N : ℕ} {R : ℝ} {v : 𝔼[N + 1] → ℝ}
    (hv : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R) 0 v) :
    HarmonicOnNhd v (ball 0 R \ CaffarelliSilvestre.thinCoincidenceSet 0 v) := by
  set U : Set (𝔼[N + 1]) := ball 0 R \ CaffarelliSilvestre.thinCoincidenceSet 0 v
  have hv_cont : ContinuousOn v (ball 0 R) := hv.1.1.mono subset_closure
  have hU_open : IsOpen U :=
    CaffarelliSilvestre.isOpen_sdiff_thinCoincidenceSet isOpen_ball continuousOn_const hv_cont
  have hU_symm : ∀ x ∈ U, CaffarelliSilvestre.reflectVertical x ∈ U := fun x hx ↦ by
    have hxb : CaffarelliSilvestre.reflectVertical x ∈ ball 0 R :=
      CaffarelliSilvestre.isVerticallySymmetricSet_ball R x hx.1
    refine ⟨hxb, fun hc ↦ hx.2 ?_⟩
    rw [CaffarelliSilvestre.mem_thinCoincidenceSet_iff] at hc ⊢
    exact ⟨by simpa [hv.1.2.2.1 x hx.1] using hc.1,
      by simpa [CaffarelliSilvestre.verticalCoord_reflectVertical] using hc.2⟩
  let Ω : Opens (𝔼[N + 1]) := ⟨U, hU_open⟩
  refine (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := Ω)
    (hv_cont.mono sdiff_subset)).mpr ?_
  have hv_loc : LocallyIntegrableOn v Ω volume :=
    (hv_cont.mono sdiff_subset).locallyIntegrableOn hU_open.measurableSet
  refine (TauCeti.weaklyHarmonicOn_iff (μ := volume) (Ω := Ω)).mpr ⟨hv_loc, fun φ ↦ ?_⟩
  let ref := CaffarelliSilvestre.reflectVerticalLIE (N := N)
  have href_eq : ∀ y, ref y = CaffarelliSilvestre.reflectVertical y := fun _ ↦ rfl
  have href_inv : ∀ y, ref (ref y) = y := CaffarelliSilvestre.reflectVertical_reflectVertical
  have hφ_ref_cd : ContDiff ℝ ∞ (fun x ↦ (φ : 𝔼[N + 1] → ℝ) (ref x)) :=
    φ.contDiff.comp ref.contDiff
  have hφ_ref_tsupp : tsupport (fun x ↦ (φ : 𝔼[N + 1] → ℝ) (ref x)) =
      ref ⁻¹' tsupport (φ : 𝔼[N + 1] → ℝ) := by
    have hsupp : Function.support (fun x ↦ (φ : 𝔼[N + 1] → ℝ) (ref x)) =
        ref.toHomeomorph ⁻¹' Function.support (φ : 𝔼[N + 1] → ℝ) := rfl
    rw [tsupport, tsupport, hsupp, ← ref.toHomeomorph.preimage_closure]; rfl
  have hφ_ref_supp : tsupport (fun x ↦ (φ : 𝔼[N + 1] → ℝ) (ref x)) ⊆ U := by
    rw [hφ_ref_tsupp]
    intro x hx
    have hmem : ref x ∈ U := φ.tsupport_subset hx
    simpa [href_eq, href_inv] using hU_symm (ref x) hmem
  have hφ_ref_cs : HasCompactSupport (fun x ↦ (φ : 𝔼[N + 1] → ℝ) (ref x)) := by
    rw [HasCompactSupport, hφ_ref_tsupp]
    exact ref.toHomeomorph.isCompact_preimage.mpr φ.hasCompactSupport
  let φe : 𝔼[N + 1] → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ((φ : 𝔼[N + 1] → ℝ) x + (φ : 𝔼[N + 1] → ℝ) (ref x))
  let φo : 𝔼[N + 1] → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ((φ : 𝔼[N + 1] → ℝ) x - (φ : 𝔼[N + 1] → ℝ) (ref x))
  have hφe_cd : ContDiff ℝ ∞ φe := contDiff_const.mul (φ.contDiff.add hφ_ref_cd)
  have hφo_cd : ContDiff ℝ ∞ φo := contDiff_const.mul (φ.contDiff.sub hφ_ref_cd)
  have hφe_cs : HasCompactSupport φe := (φ.hasCompactSupport.add hφ_ref_cs).mul_left
  have hφo_cs : HasCompactSupport φo := (φ.hasCompactSupport.sub hφ_ref_cs).mul_left
  have hφe_supp : tsupport φe ⊆ U :=
    (tsupport_mul_subset_right).trans ((tsupport_add _ _).trans (union_subset φ.tsupport_subset
      hφ_ref_supp))
  have hφo_supp : tsupport φo ⊆ U :=
    (tsupport_mul_subset_right).trans ((tsupport_sub _ _).trans (union_subset φ.tsupport_subset
      hφ_ref_supp))
  have hφe_test : CaffarelliSilvestre.IsVerticallyNeumannTestFun U φe := by
    refine ⟨hφe_cd, hφe_cs, hφe_supp, fun x' ↦ ?_⟩
    have h1 := (φ.contDiff.differentiable (by simp) (CaffarelliSilvestre.thinEmbed x')).hasFDerivAt
    have h2 := (hφ_ref_cd.differentiable (by simp) (CaffarelliSilvestre.thinEmbed x')).hasFDerivAt
    have h3 : HasFDerivAt φe ((1 / 2 : ℝ) • (fderiv ℝ (φ : 𝔼[N + 1] → ℝ)
        (CaffarelliSilvestre.thinEmbed x') +
        fderiv ℝ (fun x ↦ (φ : 𝔼[N + 1] → ℝ) (ref x)) (CaffarelliSilvestre.thinEmbed x')))
        (CaffarelliSilvestre.thinEmbed x') :=
      (h1.add h2).const_mul (1 / 2 : ℝ)
    rw [partialDeriv_apply, h3.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul]
    rw [← partialDeriv_apply, ← partialDeriv_apply]
    change (1 / 2 : ℝ) * (partialDeriv (Fin.last N) (φ : 𝔼[N + 1] → ℝ)
        (CaffarelliSilvestre.thinEmbed x') +
      partialDeriv (Fin.last N) (fun x ↦ (φ : 𝔼[N + 1] → ℝ)
        (CaffarelliSilvestre.reflectVertical x)) (CaffarelliSilvestre.thinEmbed x')) = 0
    rw [partialDeriv_reflectVertical_thinEmbed φ.contDiff x']; ring
  have h_even_zero : ∫ x, Δ φe x * v x = 0 := by
    have h := (hv.2 φe hφe_test).2
    have hcongr : (fun x ↦ Δ φe x * v x) =
        fun x ↦ v x * CaffarelliSilvestre.caffarelliSilvestreOp 0 φe x := funext fun x ↦ by
      rw [CaffarelliSilvestre.caffarelliSilvestreOp_zero_eq_laplacian
        ((hφe_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt), mul_comm]
    rw [hcongr, h]
  have h_odd_zero : ∫ x, Δ φo x * v x = 0 := by
    have hφo_odd : ∀ x, φo (ref x) = -φo x := fun x ↦ by
      dsimp only [φo]; rw [href_inv x]; ring
    have hΔ_odd : ∀ x, Δ φo (ref x) = -Δ φo x := fun x ↦ by
      have h1 := congr_fun (TauCeti.laplacian_comp_linearIsometryEquiv_right ref φo) x
      have h2 : φo ∘ ref = -φo := funext hφo_odd
      rw [h2, InnerProductSpace.laplacian_neg] at h1
      simpa using h1.symm
    have hmp := ref.measurePreserving
    have hchange := hmp.integral_comp ref.toHomeomorph.measurableEmbedding (fun x ↦ Δ φo x * v x)
    have hpoint : ∀ x, Δ φo (ref x) * v (ref x) = -(Δ φo x * v x) := fun x ↦ by
      by_cases hx : x ∈ tsupport φo
      · have hxb : x ∈ ball (0 : 𝔼[N + 1]) R := (hφo_supp hx).1
        rw [hΔ_odd x, href_eq x, hv.1.2.2.1 x hxb]; ring
      · have htsupp_ref : tsupport φo = ref.toHomeomorph ⁻¹' tsupport φo := by
          rw [tsupport, ref.toHomeomorph.preimage_closure]
          congr 1; ext y; simp [Function.mem_support, hφo_odd y]
        have hnot_ref : ref x ∉ tsupport φo := fun hmem ↦ hx (by
          rw [htsupp_ref]; exact hmem)
        have h0 : Δ φo x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (TauCeti.tsupport_laplacian_subset _ hm)
        have h0' : Δ φo (ref x) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hnot_ref (TauCeti.tsupport_laplacian_subset _ hm)
        rw [h0, h0']; ring
    simp_rw [hpoint, integral_neg] at hchange
    linarith
  let ψe : 𝓓(Ω, ℝ) := ⟨φe, hφe_cd, hφe_cs, hφe_supp⟩
  let ψo : 𝓓(Ω, ℝ) := ⟨φo, hφo_cd, hφo_cs, hφo_supp⟩
  have hie : Integrable (fun x ↦ Δ φe x * v x) volume :=
    TauCeti.integrable_laplacian_smul_of_locallyIntegrableOn hv_loc ψe
  have hio : Integrable (fun x ↦ Δ φo x * v x) volume :=
    TauCeti.integrable_laplacian_smul_of_locallyIntegrableOn hv_loc ψo
  have hsum : (fun x ↦ Δ (φ : 𝔼[N + 1] → ℝ) x • v x) =
      fun x ↦ Δ φe x * v x + Δ φo x * v x := funext fun x ↦ by
    have hadd : (φ : 𝔼[N + 1] → ℝ) = φe + φo := funext fun y ↦ by dsimp [φe, φo]; ring
    have hlap := ((hφe_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := x)).laplacian_add
      ((hφo_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := x))
    rw [hadd, hlap, smul_eq_mul]; ring
  rw [hsum, integral_add hie hio, h_even_zero, h_odd_zero, add_zero]

private lemma norm_reflectVertical_sub_le {N : ℕ} {c z : 𝔼[N + 1]}
    (hc : 0 ≤ CaffarelliSilvestre.verticalCoord c)
    (hz : CaffarelliSilvestre.verticalCoord z ≤ 0) :
    ‖CaffarelliSilvestre.reflectVertical z - c‖ ≤ ‖z - c‖ := by
  have hsq : ‖CaffarelliSilvestre.reflectVertical z - c‖ ^ 2 ≤ ‖z - c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    have hhor : ∑ i : Fin N, ‖(CaffarelliSilvestre.reflectVertical z - c) i.castSucc‖ ^ 2 =
        ∑ i : Fin N, ‖(z - c) i.castSucc‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [CaffarelliSilvestre.reflectVertical_def]
    rw [hhor]
    have hlast : ‖(CaffarelliSilvestre.reflectVertical z - c) (Fin.last N)‖ ^ 2 ≤
        ‖(z - c) (Fin.last N)‖ ^ 2 := by
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hrv : (CaffarelliSilvestre.reflectVertical z) (Fin.last N) =
          -CaffarelliSilvestre.verticalCoord z := by
        simpa [CaffarelliSilvestre.verticalCoord_def] using
          CaffarelliSilvestre.verticalCoord_reflectVertical z
      rw [hrv, ← CaffarelliSilvestre.verticalCoord_def, ← CaffarelliSilvestre.verticalCoord_def]
      nlinarith
    linarith
  nlinarith [norm_nonneg (CaffarelliSilvestre.reflectVertical z - c), norm_nonneg (z - c)]

/-- **Schwarz odd reflection principle on Euclidean balls**: if `c_{N+1} ≥ 0` and `v` is continuous
on `ball c ρ`, harmonic on `ball c ρ \ {x_{N+1} = 0}`, and vanishes on `ball c ρ ∩ {x_{N+1} = 0}`,
then its vertical odd reflection across `{x_{N+1} = 0}` is harmonic on all of `ball c ρ`. -/
theorem harmonicOnNhd_oddReflect_ball {N : ℕ} {c : 𝔼[N + 1]}
    (hc : 0 ≤ CaffarelliSilvestre.verticalCoord c) {ρ : ℝ} {v : 𝔼[N + 1] → ℝ}
    (hv_cont : ContinuousOn v (ball c ρ))
    (hv_harm : HarmonicOnNhd v (ball c ρ \ CaffarelliSilvestre.thinHyperplane N))
    (hv_zero : ∀ x ∈ ball c ρ, CaffarelliSilvestre.verticalCoord x = 0 → v x = 0) :
    HarmonicOnNhd (fun x ↦ if 0 ≤ CaffarelliSilvestre.verticalCoord x then v x
      else -v (CaffarelliSilvestre.reflectVertical x)) (ball c ρ) := by
  let w : 𝔼[N + 1] → ℝ := fun x ↦
    if 0 ≤ CaffarelliSilvestre.verticalCoord x then v x
    else -v (CaffarelliSilvestre.reflectVertical x)
  have hw_cont : ContinuousOn w (ball c ρ) := by
    intro x hx
    have hmem_ref : CaffarelliSilvestre.verticalCoord x ≤ 0 →
        CaffarelliSilvestre.reflectVertical x ∈ ball c ρ := fun hxle ↦ by
      rw [mem_ball_iff_norm] at hx ⊢
      exact (norm_reflectVertical_sub_le hc hxle).trans_lt hx
    rcases lt_trichotomy (CaffarelliSilvestre.verticalCoord x) 0 with hneg | hzero | hpos
    · have hopen : IsOpen {y : 𝔼[N + 1] | CaffarelliSilvestre.verticalCoord y < 0} :=
        isOpen_lt CaffarelliSilvestre.continuous_verticalCoord continuous_const
      have href_cont : ContinuousWithinAt
          (fun y ↦ -v (CaffarelliSilvestre.reflectVertical y)) (ball c ρ) x := by
        have hv_at : ContinuousAt v (CaffarelliSilvestre.reflectVertical x) :=
          hv_cont.continuousAt (isOpen_ball.mem_nhds (hmem_ref hneg.le))
        exact (hv_at.comp (CaffarelliSilvestre.reflectVerticalLIE (N := N)).continuous.continuousAt
          ).neg.continuousWithinAt
      refine href_cont.congr_of_eventuallyEq ?_ (by simp [w, hneg.not_ge])
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hneg)] with y hy
      simp [w, hy.not_ge]
    · have hv_at : ContinuousAt v x := hv_cont.continuousAt (isOpen_ball.mem_nhds hx)
      have hrv_x : CaffarelliSilvestre.reflectVertical x = x := by
        rw [CaffarelliSilvestre.reflectVertical_def, hzero, neg_zero, ← hzero,
          CaffarelliSilvestre.splitVec_horizontalProj_verticalCoord]
      have hneg_at : ContinuousAt (fun y ↦ -v (CaffarelliSilvestre.reflectVertical y)) x := by
        have h1 : ContinuousAt v (CaffarelliSilvestre.reflectVertical x) := hrv_x.symm ▸ hv_at
        exact (h1.comp
          (CaffarelliSilvestre.reflectVerticalLIE (N := N)).continuous.continuousAt).neg
      have hwx : w x = 0 := by simp [w, hzero, hv_zero x hx hzero]
      rw [ContinuousWithinAt, hwx, Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhds.mp hv_at ε hε
      have h2 := Metric.tendsto_nhds.mp hneg_at ε hε
      filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with y ⟨hy1, hy2⟩
      simp only [hv_zero x hx hzero, hrv_x, neg_zero, dist_zero_right] at hy1 hy2
      simp only [dist_zero_right, w]
      by_cases hy : 0 ≤ CaffarelliSilvestre.verticalCoord y
      · simp only [hy, ↓reduceIte]; exact hy1
      · simp only [hy, ↓reduceIte]; exact hy2
    · have hopen : IsOpen {y : 𝔼[N + 1] | 0 < CaffarelliSilvestre.verticalCoord y} :=
        isOpen_lt continuous_const CaffarelliSilvestre.continuous_verticalCoord
      refine ((hv_cont.continuousAt
        (isOpen_ball.mem_nhds hx)).continuousWithinAt).congr_of_eventuallyEq
        ?_ (by simp [w, hpos.le])
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hpos)] with y hy
      simp [w, hy.le]
  intro x hx
  rcases lt_trichotomy (CaffarelliSilvestre.verticalCoord x) 0 with hneg | hzero | hpos
  · have hopen : IsOpen {y : 𝔼[N + 1] | CaffarelliSilvestre.verticalCoord y < 0} :=
      isOpen_lt CaffarelliSilvestre.continuous_verticalCoord continuous_const
    have href_mem : CaffarelliSilvestre.reflectVertical x ∈
        ball c ρ \ CaffarelliSilvestre.thinHyperplane N := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_iff_norm] at hx ⊢
        exact (norm_reflectVertical_sub_le hc hneg.le).trans_lt hx
      · simp [CaffarelliSilvestre.mem_thinHyperplane_iff, hneg.ne]
    have hhref : HarmonicAt (fun y ↦ -v (CaffarelliSilvestre.reflectVertical y)) x :=
      ((TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff
        (CaffarelliSilvestre.reflectVerticalLIE (N := N))).mpr (hv_harm _ href_mem)).neg
    refine (harmonicAt_congr_nhds ?_).mpr hhref
    filter_upwards [hopen.mem_nhds hneg] with y hy
    simp [hy.not_ge]
  · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
    set r₀ := ε / 2
    have hr₀_pos : 0 < r₀ := half_pos hε_pos
    have hcb_sub : closedBall x r₀ ⊆ ball c ρ :=
      (closedBall_subset_ball (half_lt_self hε_pos)).trans hε_sub
    obtain ⟨h, hh_harm, hh_cont, hh_eq⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
        (hw_cont.mono (sphere_subset_closedBall.trans hcb_sub))
    have href_x : CaffarelliSilvestre.reflectVertical x = x := by
      rw [CaffarelliSilvestre.reflectVertical_def, hzero, neg_zero, ← hzero,
        CaffarelliSilvestre.splitVec_horizontalProj_verticalCoord]
    have hball_symm : ∀ y ∈ ball x r₀, CaffarelliSilvestre.reflectVertical y ∈ ball x r₀ :=
      fun y hy ↦ by
        rw [mem_ball_iff_norm] at hy ⊢
        have h1 : CaffarelliSilvestre.reflectVertical y - x =
            CaffarelliSilvestre.reflectVertical (y - x) := by
          rw [CaffarelliSilvestre.reflectVertical_sub, href_x]
        rw [h1, CaffarelliSilvestre.norm_reflectVertical]; exact hy
    have hsph_symm : ∀ y ∈ sphere x r₀, CaffarelliSilvestre.reflectVertical y ∈ sphere x r₀ :=
      fun y hy ↦ by
        rw [mem_sphere_iff_norm] at hy ⊢
        have h1 : CaffarelliSilvestre.reflectVertical y - x =
            CaffarelliSilvestre.reflectVertical (y - x) := by
          rw [CaffarelliSilvestre.reflectVertical_sub, href_x]
        rw [h1, CaffarelliSilvestre.norm_reflectVertical]; exact hy
    have hw_odd : ∀ y ∈ closedBall x r₀, w (CaffarelliSilvestre.reflectVertical y) = -w y := by
      intro y hy
      rcases lt_trichotomy (CaffarelliSilvestre.verticalCoord y) 0 with hyn | hyz | hyp
      · simp [w, hyn.not_ge, hyn.le]
      · have hy_ball : y ∈ ball c ρ := hcb_sub hy
        have hry_eq : CaffarelliSilvestre.reflectVertical y = y := by
          rw [CaffarelliSilvestre.reflectVertical_def, hyz, neg_zero, ← hyz,
            CaffarelliSilvestre.splitVec_horizontalProj_verticalCoord]
        simp [w, hyz, hry_eq, hv_zero y hy_ball hyz]
      · simp [w, hyp.not_ge, hyp.le, CaffarelliSilvestre.reflectVertical_reflectVertical]
    let href : 𝔼[N + 1] → ℝ := fun y ↦ -h (CaffarelliSilvestre.reflectVertical y)
    have hhref_harm : HarmonicOnNhd href (ball x r₀) := fun y hy ↦
      ((TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff
        (CaffarelliSilvestre.reflectVerticalLIE (N := N))).mpr (hh_harm _ (hball_symm y hy))).neg
    have hhref_cont : ContinuousOn href (closedBall x r₀) := by
      refine (hh_cont.comp (CaffarelliSilvestre.reflectVerticalLIE (N := N)).continuous.continuousOn
        fun y hy ↦ ?_).neg
      rw [mem_closedBall_iff_norm] at hy ⊢
      change ‖CaffarelliSilvestre.reflectVertical y - x‖ ≤ r₀
      have h1 : CaffarelliSilvestre.reflectVertical y - x =
          CaffarelliSilvestre.reflectVertical (y - x) := by
        rw [CaffarelliSilvestre.reflectVertical_sub, href_x]
      rw [h1, CaffarelliSilvestre.norm_reflectVertical]; exact hy
    have hh_odd : ∀ y ∈ closedBall x r₀, h (CaffarelliSilvestre.reflectVertical y) = -h y := by
      have hle1 := TauCeti.SubharmonicOn.le_of_le_sphere hhref_harm.subharmonicOn hhref_cont
        hh_harm hh_cont fun y hy ↦ by
          dsimp only [href]
          rw [hh_eq (hsph_symm y hy), hh_eq hy, hw_odd y (sphere_subset_closedBall hy), neg_neg]
      have hle2 := TauCeti.SubharmonicOn.le_of_le_sphere hh_harm.subharmonicOn hh_cont
        hhref_harm hhref_cont fun y hy ↦ by
          dsimp only [href]
          rw [hh_eq (hsph_symm y hy), hh_eq hy, hw_odd y (sphere_subset_closedBall hy), neg_neg]
      intro y hy
      have h1 := hle1 y hy
      have h2 := hle2 y hy
      dsimp only [href] at h1 h2; linarith
    have hh_zero : ∀ y ∈ closedBall x r₀, CaffarelliSilvestre.verticalCoord y = 0 → h y = 0 := by
      intro y hy hyz
      have hry : CaffarelliSilvestre.reflectVertical y = y := by
        rw [CaffarelliSilvestre.reflectVertical_def, hyz, neg_zero, ← hyz,
          CaffarelliSilvestre.splitVec_horizontalProj_verticalCoord]
      have h1 := hh_odd y hy; rw [hry] at h1; linarith
    set Upos : Set (𝔼[N + 1]) := {y ∈ ball x r₀ | 0 < CaffarelliSilvestre.verticalCoord y}
    have hUpos_open : IsOpen Upos :=
      isOpen_ball.inter (isOpen_lt continuous_const CaffarelliSilvestre.continuous_verticalCoord)
    have hUpos_bdd : Bornology.IsBounded Upos := isBounded_ball.subset fun _ hy ↦ hy.1
    have hUpos_clos : closure Upos ⊆ closedBall x r₀ :=
      closure_minimal (fun _ hy ↦ ball_subset_closedBall hy.1) isClosed_closedBall
    have hw_harm_pos : HarmonicOnNhd w Upos := fun y hy ↦ by
      have hopen : IsOpen {z : 𝔼[N + 1] | 0 < CaffarelliSilvestre.verticalCoord z} :=
        isOpen_lt continuous_const CaffarelliSilvestre.continuous_verticalCoord
      refine (harmonicAt_congr_nhds ?_).mpr (hv_harm y ⟨hcb_sub (ball_subset_closedBall hy.1), by
        simp [CaffarelliSilvestre.mem_thinHyperplane_iff, hy.2.ne']⟩)
      filter_upwards [hopen.mem_nhds hy.2] with z hz; simp [w, hz.le]
    have hfr_eq : ∀ y ∈ frontier Upos, w y = h y := fun y hy ↦ by
      have hy_cb : y ∈ closedBall x r₀ := hUpos_clos hy.1
      have hy_not : y ∉ Upos := by have h2 := hy.2; rwa [hUpos_open.interior_eq] at h2
      have hy_nn : 0 ≤ CaffarelliSilvestre.verticalCoord y := by
        have hcl : closure Upos ⊆ {z : 𝔼[N + 1] | 0 ≤ CaffarelliSilvestre.verticalCoord z} :=
          closure_minimal (fun _ hz ↦ hz.2.le)
            (isClosed_le continuous_const CaffarelliSilvestre.continuous_verticalCoord)
        exact hcl hy.1
      by_cases hyb : y ∈ ball x r₀
      · have hy0 : CaffarelliSilvestre.verticalCoord y = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ hy_not ⟨hyb, hpos⟩) hy_nn
        rw [hh_zero y hy_cb hy0]; simp [w, hy0, hv_zero y (hcb_sub hy_cb) hy0]
      · have hys : y ∈ sphere x r₀ := by
          rw [mem_sphere_iff_norm]
          exact le_antisymm (mem_closedBall_iff_norm.mp hy_cb)
            (not_lt.mp (mt mem_ball_iff_norm.mpr hyb))
        exact (hh_eq hys).symm
    have hUpos_sub : Upos ⊆ ball x r₀ := fun _ hy ↦ hy.1
    have hle_pos := TauCeti.SubharmonicOn.le_of_le_frontier hUpos_open hUpos_bdd
      hw_harm_pos.subharmonicOn (hw_cont.mono (hUpos_clos.trans hcb_sub))
      (hh_harm.mono hUpos_sub) (hh_cont.mono hUpos_clos) fun y hy ↦ (hfr_eq y hy).le
    have hge_pos := TauCeti.SubharmonicOn.le_of_le_frontier hUpos_open hUpos_bdd
      (hh_harm.mono hUpos_sub).subharmonicOn (hh_cont.mono hUpos_clos)
      hw_harm_pos (hw_cont.mono (hUpos_clos.trans hcb_sub)) fun y hy ↦ (hfr_eq y hy).ge
    have hw_eq_h : ∀ y ∈ ball x r₀, w y = h y := fun y hy ↦ by
      rcases lt_trichotomy (CaffarelliSilvestre.verticalCoord y) 0 with hyn | hyz | hyp
      · have hry : CaffarelliSilvestre.reflectVertical y ∈ Upos :=
          ⟨hball_symm y hy, by rw [CaffarelliSilvestre.verticalCoord_reflectVertical]; linarith⟩
        have heq_r : w (CaffarelliSilvestre.reflectVertical y) =
            h (CaffarelliSilvestre.reflectVertical y) :=
          le_antisymm (hle_pos _ (subset_closure hry)) (hge_pos _ (subset_closure hry))
        rw [hw_odd y (ball_subset_closedBall hy), hh_odd y (ball_subset_closedBall hy)] at heq_r
        linarith
      · rw [hh_zero y (ball_subset_closedBall hy) hyz]
        simp [w, hyz, hv_zero y (hcb_sub (ball_subset_closedBall hy)) hyz]
      · exact le_antisymm (hle_pos y (subset_closure ⟨hy, hyp⟩))
          (hge_pos y (subset_closure ⟨hy, hyp⟩))
    refine (harmonicAt_congr_nhds ?_).mpr (hh_harm x (mem_ball_self hr₀_pos))
    filter_upwards [ball_mem_nhds x hr₀_pos] with y hy
    exact hw_eq_h y hy
  · have hopen : IsOpen {y : 𝔼[N + 1] | 0 < CaffarelliSilvestre.verticalCoord y} :=
      isOpen_lt continuous_const CaffarelliSilvestre.continuous_verticalCoord
    refine (harmonicAt_congr_nhds ?_).mpr (hv_harm x ⟨hx, by
      simp [CaffarelliSilvestre.mem_thinHyperplane_iff, hpos.ne']⟩)
    filter_upwards [hopen.mem_nhds hpos] with y hy
    simp [hy.le]

end WeylAndSchwarz

/-! ### 2. Subharmonic Ball Mean-Value Bound for `|v|` -/
section SubharmonicMeanValue

private lemma abs_le_average_toSphere_of_solvesLocalizedThinObstacle {N : ℕ} {R : ℝ}
    {v : 𝔼[N + 1] → ℝ} (hv : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R) 0 v)
    {y : 𝔼[N + 1]} {t : ℝ} (ht : 0 < t) (hcb : closedBall y t ⊆ ball 0 R) :
    |v y| ≤ ⨍ θ : sphere (0 : 𝔼[N + 1]) 1, |v (y + t • θ.1)| ∂volume.toSphere := by
  have hv_cont : ContinuousOn v (closedBall y t) :=
    hv.1.1.mono (hcb.trans subset_closure)
  obtain ⟨h, hh_harm, hh_cont, hh_eq⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hv_cont.abs.mono sphere_subset_closedBall)
  have hh_nn : ∀ z ∈ closedBall y t, 0 ≤ h z :=
    TauCeti.SubharmonicOn.le_of_le_sphere (harmonicOnNhd_const (0 : ℝ)).subharmonicOn
      continuousOn_const hh_harm hh_cont fun z hz ↦ by rw [hh_eq hz]; exact abs_nonneg _
  have hneg_le : -h y ≤ v y := by
    have hh_dist : CaffarelliSilvestre.IsNeumannDistributionalLaHarmonic 0 (ball y t) (-h) :=
      isDistributionalLaHarmonic_zero_of_harmonicOnNhd isOpen_ball hh_harm.neg
    have hv_sup : CaffarelliSilvestre.IsNeumannDistributionalLaSupersol 0 (ball y t) v :=
      hv.1.2.2.2.mono (ball_subset_closedBall.trans hcb)
    exact CaffarelliSilvestre.le_on_of_isDistributionalLaHarmonic_of_supersol
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) isOpen_ball isBounded_ball
      (by rw [closure_ball y ht.ne']; exact hh_cont.neg)
      (by rw [closure_ball y ht.ne']; exact hv_cont)
      hh_dist hv_sup (fun z hz ↦ by
        rw [frontier_ball y ht.ne'] at hz
        change -h z ≤ v z; rw [hh_eq hz]; exact neg_abs_le (v z))
      (mem_ball_self ht)
  have hle_pos : v y ≤ h y := by
    by_cases hyc : y ∈ CaffarelliSilvestre.thinCoincidenceSet 0 v
    · have hv0 : v y = 0 := (CaffarelliSilvestre.mem_thinCoincidenceSet_iff.mp hyc).1
      rw [hv0]; exact hh_nn y (mem_closedBall_self ht.le)
    · set V : Set (𝔼[N + 1]) := ball y t \ CaffarelliSilvestre.thinCoincidenceSet 0 v
      have hV_open : IsOpen V :=
        CaffarelliSilvestre.isOpen_sdiff_thinCoincidenceSet isOpen_ball continuousOn_const
          (hv_cont.mono ball_subset_closedBall)
      have hV_bdd : Bornology.IsBounded V := isBounded_ball.subset sdiff_subset
      have hV_clos : closure V ⊆ closedBall y t :=
        closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
      have hv_harm_V : HarmonicOnNhd v V :=
        (harmonicOnNhd_sdiff_thinCoincidenceSet hv).mono fun z hz ↦
          ⟨hcb (ball_subset_closedBall hz.1), hz.2⟩
      have hfr : ∀ z ∈ frontier V, v z ≤ h z := fun z hz ↦ by
        have hz_cb := hV_clos hz.1
        have hz_not : z ∉ V := by have h2 := hz.2; rwa [hV_open.interior_eq] at h2
        by_cases hzb : z ∈ ball y t
        · have hzc : z ∈ CaffarelliSilvestre.thinCoincidenceSet 0 v := by
            by_contra hnot; exact hz_not ⟨hzb, hnot⟩
          rw [(CaffarelliSilvestre.mem_thinCoincidenceSet_iff.mp hzc).1]
          exact hh_nn z hz_cb
        · have hzs : z ∈ sphere y t := by
            rw [mem_sphere_iff_norm]
            exact le_antisymm (mem_closedBall_iff_norm.mp hz_cb)
              (not_lt.mp (mt mem_ball_iff_norm.mpr hzb))
          rw [hh_eq hzs]; exact le_abs_self (v z)
      exact TauCeti.SubharmonicOn.le_of_le_frontier hV_open hV_bdd hv_harm_V.subharmonicOn
        (hv_cont.mono hV_clos) (hh_harm.mono sdiff_subset) (hh_cont.mono hV_clos) hfr y
        (subset_closure ⟨mem_ball_self ht, hyc⟩)
  have habs_le_hy : |v y| ≤ h y := abs_le.mpr ⟨hneg_le, hle_pos⟩
  have havg_s : ∀ s ∈ Ioo 0 t,
      h y = ⨍ θ : sphere (0 : 𝔼[N + 1]) 1, h (y + s • θ.1) ∂volume.toSphere := fun s hs ↦
    ((hh_harm.mono (closedBall_subset_ball hs.2)).average_toSphere_eq (μ := volume) hs.1.le).symm
  have htend : Tendsto (fun s : ℝ ↦
      ⨍ θ : sphere (0 : 𝔼[N + 1]) 1, h (y + s • θ.1) ∂volume.toSphere) (𝓝[<] t)
      (𝓝 (⨍ θ : sphere (0 : 𝔼[N + 1]) 1, h (y + t • θ.1) ∂volume.toSphere)) := by
    have hcont_avg : ContinuousOn (fun s : ℝ ↦
        ⨍ θ : sphere (0 : 𝔼[N + 1]) 1, h (y + s • θ.1) ∂volume.toSphere) (Icc 0 t) := by
      simp_rw [average_eq, smul_eq_mul]
      have hcomp : ContinuousOn (fun z : 𝔼[N + 1] ↦ h (y + z)) (closedBall 0 t) :=
        hh_cont.comp (continuous_const.add continuous_id).continuousOn fun z hz ↦ by
          simpa [mem_closedBall_iff_norm] using mem_closedBall_zero_iff.mp hz
      exact continuousOn_const.mul hcomp.integral_toSphere_smul
    have hle : 𝓝[<] t ≤ 𝓝[Icc 0 t] t :=
      nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT ht) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
    exact (hcont_avg t ⟨ht.le, le_rfl⟩).mono_left hle
  have hhy_eq : h y = ⨍ θ : sphere (0 : 𝔼[N + 1]) 1, h (y + t • θ.1) ∂volume.toSphere := by
    have hconst : Tendsto (fun s : ℝ ↦
        ⨍ θ : sphere (0 : 𝔼[N + 1]) 1, h (y + s • θ.1) ∂volume.toSphere) (𝓝[<] t) (𝓝 (h y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      exact havg_s s hs
    exact tendsto_nhds_unique hconst htend
  have hcongr : (⨍ θ : sphere (0 : 𝔼[N + 1]) 1, h (y + t • θ.1) ∂volume.toSphere) =
      ⨍ θ : sphere (0 : 𝔼[N + 1]) 1, |v (y + t • θ.1)| ∂volume.toSphere := by
    refine average_congr (Eventually.of_forall fun θ ↦ hh_eq ?_)
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
      mem_sphere_zero_iff_norm.mp θ.2, mul_one]
  exact habs_le_hy.trans_eq (hhy_eq.trans hcongr)

/-- Subharmonic ball mean-value inequality for `|v|`: for any localized Signorini solution `v` on
`ball 0 R` and any closed ball `closedBall y ρ ⊆ ball 0 R` (`ρ > 0`),
`|v y| ≤ ⨍ x in ball y ρ, |v x|`. -/
theorem abs_le_setAverage_ball_of_solvesLocalizedThinObstacle {N : ℕ} {R : ℝ}
    {v : 𝔼[N + 1] → ℝ} (hv : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R) 0 v)
    {y : 𝔼[N + 1]} {ρ : ℝ} (hρ : 0 < ρ) (hcb : closedBall y ρ ⊆ ball 0 R) :
    |v y| ≤ ⨍ x in ball y ρ, |v x| := by
  have hv_cont : ContinuousOn (fun z : 𝔼[N + 1] ↦ |v (y + z)|) (closedBall 0 ρ) := by
    refine (hv.1.1.mono (hcb.trans subset_closure)).abs.comp
      (continuous_const.add continuous_id).continuousOn fun z hz ↦ ?_
    simpa [mem_closedBall_iff_norm] using mem_closedBall_zero_iff.mp hz
  have hint_ball : IntegrableOn (fun z : 𝔼[N + 1] ↦ |v (y + z)|) (ball 0 ρ) volume :=
    (hv_cont.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
  have hshift : ∫ x in ball y ρ, |v x| = ∫ z in ball (0 : 𝔼[N + 1]) ρ, |v (y + z)| := by
    have hmp := measurePreserving_add_left (volume : Measure (𝔼[N + 1])) y
    have hpre : (y + ·) ⁻¹' ball y ρ = ball 0 ρ := by rw [preimage_add_ball, sub_self]
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft y), hpre]
  have hvol_eq : volume.real (ball y ρ) = volume.real (ball (0 : 𝔼[N + 1]) ρ) := by
    simp [Measure.real_def, Measure.addHaar_ball_center]
  have hvol_pos : 0 < volume.real (ball (0 : 𝔼[N + 1]) ρ) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hρ).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, hvol_eq, hshift,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball]
  have hsph_pos : 0 < (volume : Measure (𝔼[N + 1])).toSphere.real univ := by
    have hmul := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
      (μ := (volume : Measure (𝔼[N + 1]))) (R := ρ)
    have h1 : 0 < (∫ s in Ioo 0 ρ, s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1)) *
        (volume : Measure (𝔼[N + 1])).toSphere.real univ := hmul.symm ▸ hvol_pos
    have h2 : 0 ≤ ∫ s in Ioo 0 ρ, s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦ pow_nonneg hs.1.le _
    nlinarith
  have hpt : ∀ s ∈ Ioo 0 ρ, |v y| * (s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) *
      (volume : Measure (𝔼[N + 1])).toSphere.real univ) ≤
      s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) •
        ∫ θ : sphere (0 : 𝔼[N + 1]) 1, |v (y + s • θ.1)| ∂volume.toSphere := by
    intro s hs
    have h1 := abs_le_average_toSphere_of_solvesLocalizedThinObstacle hv hs.1
      ((closedBall_subset_closedBall hs.2.le).trans hcb)
    rw [average_eq, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hsph_pos] at h1
    rw [smul_eq_mul]
    have hpow : 0 ≤ s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) := pow_nonneg hs.1.le _
    calc |v y| * (s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) *
            (volume : Measure (𝔼[N + 1])).toSphere.real univ)
        = s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) *
            (|v y| * (volume : Measure (𝔼[N + 1])).toSphere.real univ) := by ring
      _ ≤ s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) *
            ∫ θ : sphere (0 : 𝔼[N + 1]) 1, |v (y + s • θ.1)| ∂volume.toSphere :=
          mul_le_mul_of_nonneg_left h1 hpow
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ |v y| * (s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) *
      (volume : Measure (𝔼[N + 1])).toSphere.real univ)) (Ioo 0 ρ) := by
    refine ((continuousOn_const.mul ((continuous_pow _).continuousOn.mul
      continuousOn_const)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) •
      ∫ θ : sphere (0 : 𝔼[N + 1]) 1, |v (y + s • θ.1)| ∂volume.toSphere) (Ioo 0 ρ) := by
    refine (((continuous_pow _).continuousOn.smul
      hv_cont.integral_toSphere_smul).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hint_le := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hpt
  have hlhs_eq : ∫ s in Ioo 0 ρ, |v y| * (s ^ (Module.finrank ℝ (𝔼[N + 1]) - 1) *
      (volume : Measure (𝔼[N + 1])).toSphere.real univ) =
      |v y| * volume.real (ball (0 : 𝔼[N + 1]) ρ) := by
    rw [integral_const_mul, integral_mul_const,
      TauCeti.integral_Ioo_pow_mul_toSphere_real_univ]
  rw [hlhs_eq] at hint_le
  rw [inv_mul_eq_div, le_div_iff₀ hvol_pos]
  exact hint_le

end SubharmonicMeanValue

/-! ### 3. Height-Energy Growth Monotonicity from `N ≥ 3/2` -/
section HeightMonotonicity

private lemma gradient_apply_single {n : ℕ} (f : 𝔼[n] → ℝ) (x : 𝔼[n]) (i : Fin n) :
    (∇ f x).ofLp i = fderiv ℝ f x (PiLp.single 2 i (1 : ℝ)) := by
  have h1 : ⟪∇ f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left
  rw [EuclideanSpace.inner_single_right] at h1; simpa using h1

private lemma volume_thinHyperplane_eq_zero (N : ℕ) :
    volume (CaffarelliSilvestre.thinHyperplane N) = 0 := by
  have heq : CaffarelliSilvestre.thinHyperplane N =
      (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).toLinearMap :
        Set (𝔼[N + 1])) := by
    ext x; simp [CaffarelliSilvestre.mem_thinHyperplane_iff,
      CaffarelliSilvestre.verticalCoord_def]
  rw [heq]
  exact Measure.addHaar_submodule volume _ fun htop ↦ by
    have hm : EuclideanSpace.single (Fin.last N) (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).toLinearMap :=
      htop ▸ Submodule.mem_top
    simp at hm

private lemma continuousOn_laplacian_of_contDiffOn {n : ℕ} {U : Set (𝔼[n])} (hU : IsOpen U)
    {f : 𝔼[n] → ℝ} (hf : ContDiffOn ℝ 2 f U) : ContinuousOn (Δ f) U := fun x hx ↦ by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).fderiv_right_succ
  have hsum : Δ f =ᶠ[𝓝 x] fun y ↦ ∑ i : Fin n,
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ i)) y
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    filter_upwards [hfd.eventually (by simp)] with y hy
    exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
      (EuclideanSpace.basisFun (Fin n) ℝ) (hy.differentiableAt one_ne_zero)
  have hc : ContinuousAt (fun y ↦ ∑ i : Fin n,
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ i)) y
        (EuclideanSpace.basisFun (Fin n) ℝ i)) x := by
    have hsum_fn : ContinuousAt (∑ i : Fin n, fun y ↦
        fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ i)) y
          (EuclideanSpace.basisFun (Fin n) ℝ i)) x :=
      Finset.sum_induction _ (fun g ↦ ContinuousAt g x) (fun _ _ h1 h2 ↦ h1.add h2)
        continuousAt_const fun i _ ↦
          ((hfd.clm_apply contDiffAt_const).continuousAt_fderiv one_ne_zero).clm_apply
            continuousAt_const
    exact hsum_fn.congr (Eventually.of_forall fun y ↦ Finset.sum_apply y _ _)
  exact (hc.congr hsum.symm).continuousWithinAt

private lemma continuousOn_ball_integral_of_integrableOn {N : ℕ} {r₂ : ℝ} (hr₂ : 0 ≤ r₂)
    {g : 𝔼[N + 1] → ℝ} (hg : IntegrableOn g (ball 0 r₂) volume) :
    ContinuousOn (fun t : ℝ ↦ ∫ x in ball (0 : 𝔼[N + 1]) t, g x) (Icc 0 r₂) := by
  let φ : ℝ → ℝ := fun s ↦ s ^ N *
    ∫ θ : sphere (0 : 𝔼[N + 1]) 1, g (s • θ.1) ∂volume.toSphere
  have hφ_int : IntegrableOn φ (uIcc 0 r₂) volume := by
    rw [uIcc_of_le hr₂, integrableOn_Icc_iff_integrableOn_Ioo]
    simpa [φ] using TauCeti.integrableOn_polar_Ioo (Nat.succ_pos N) hg
  have hprim := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := r₂) hφ_int
  rw [uIcc_of_le hr₂] at hprim
  refine hprim.congr fun t ht ↦ ?_
  have hpolar := TauCeti.setIntegral_ball_eq_polar (Nat.succ_pos N)
    (hg.mono_set (ball_subset_ball ht.2))
  rw [Nat.succ_sub_one] at hpolar
  dsimp only
  rw [hpolar, intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma laplacian_eq_zero_of_eventuallyEq_zero {n : ℕ} {f : 𝔼[n] → ℝ} {x : 𝔼[n]}
    (hf : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ)) : Δ f x = 0 := by
  have heq_fd : fderiv ℝ f =ᶠ[𝓝 x] fun _ ↦ (0 : 𝔼[n] →L[ℝ] ℝ) := by
    filter_upwards [hf.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq, fderiv_const_apply]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (differentiableAt_const _).congr_of_eventuallyEq heq_fd
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin n) ℝ i)) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [heq_fd] with y hy; simp [hy]
  rw [hi.fderiv_eq, fderiv_const_apply]; simp

private lemma laplacian_comp_real {n : ℕ} {Ψ : ℝ → ℝ} {w : 𝔼[n] → ℝ} {x : 𝔼[n]}
    (hΨ : ContDiffAt ℝ 2 Ψ (w x)) (hw : ContDiffAt ℝ 2 w x) :
    Δ (Ψ ∘ w) x = deriv (deriv Ψ) (w x) * ‖∇ w x‖ ^ 2 + deriv Ψ (w x) * Δ w x := by
  have hfd_w : ContDiffAt ℝ 1 (fderiv ℝ w) x := hw.fderiv_right_succ
  have hfd_Ψw : ContDiffAt ℝ 1 (fderiv ℝ (Ψ ∘ w)) x := (hΨ.comp x hw).fderiv_right_succ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
      (hfd_Ψw.differentiableAt one_ne_zero),
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
      (hfd_w.differentiableAt one_ne_zero),
    EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq_nhds : (fun y ↦ fderiv ℝ (Ψ ∘ w) y (EuclideanSpace.basisFun (Fin n) ℝ i)) =ᶠ[𝓝 x]
      fun y ↦ deriv Ψ (w y) * fderiv ℝ w y (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    have hΨ_ev := hΨ.eventually (by simp)
    have hw_ev := hw.eventually (by simp)
    have hcont_w : ContinuousAt w x := hw.continuousAt
    filter_upwards [hw_ev, hcont_w.eventually hΨ_ev] with y hwy hΨy
    have hd1 := (hΨy.differentiableAt (by norm_num)).hasDerivAt
    have hd2 := (hwy.differentiableAt (by norm_num)).hasFDerivAt
    rw [(hd1.comp_hasFDerivAt y hd2).fderiv]; simp [smul_eq_mul]
  have hd_dΨ : HasFDerivAt (fun y ↦ deriv Ψ (w y))
      (deriv (deriv Ψ) (w x) • fderiv ℝ w x) x := by
    have hΨ1 : ContDiffAt ℝ 1 (deriv Ψ) (w x) :=
      hΨ.fderiv_right_succ.clm_apply contDiffAt_const
    exact (hΨ1.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x
      (hw.differentiableAt (by norm_num)).hasFDerivAt
  have hd_dw : HasFDerivAt (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin n) ℝ i))
      (fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin n) ℝ i)) x) x :=
    ((hfd_w.clm_apply contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt
  have hprod := hd_dΨ.mul hd_dw
  rw [heq_nhds.fderiv_eq]
  change (fderiv ℝ ((fun y ↦ deriv Ψ (w y)) *
      fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin n) ℝ i)) x)
    (EuclideanSpace.basisFun (Fin n) ℝ i) = _
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.basisFun_apply]
  rw [gradient_apply_single w x i]; ring

private lemma green_laplacian_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {f : 𝔼[n] → ℝ}
    (hf : ContDiffOn ℝ 2 f (ball 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    ∫ x in ball (0 : 𝔼[n]) r, Δ f x =
      r ^ (n - 1) *
        ∫ θ : sphere (0 : 𝔼[n]) 1, ⟪∇ f (r • θ.1), θ.1⟫_ℝ ∂volume.toSphere := by
  let R' : ℝ := (r + R) / 2
  have hR'R : R' < R := by dsimp [R']; linarith [hr.2]
  have hrR' : r ∈ Ioo 0 R' := ⟨hr.1, by dsimp [R']; linarith [hr.2]⟩
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) (ball 0 R) :=
    (hf.fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr fun y hy ↦
      (fderivWithin_of_isOpen isOpen_ball hy).symm
  let d : Fin n → 𝔼[n] → ℝ := fun i x ↦
    fderiv ℝ (fun y ↦ fderiv ℝ f y (PiLp.single 2 i 1)) x (PiLp.single 2 i 1)
  have hd_lp : ∀ i : Fin n, MemLp (d i) 2 (volume.restrict (ball 0 R')) := fun i ↦ by
    have hcd1 : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ f y (PiLp.single 2 i 1)) (ball 0 R) :=
      hfd.clm_apply contDiffOn_const
    have hcont : ContinuousOn (d i) (closedBall 0 R') := fun x hx ↦
      (((hcd1.contDiffAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball hR'R hx))).continuousAt_fderiv one_ne_zero |>.clm_apply
        continuousAt_const).continuousWithinAt)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔼[n]) R').exists_bound_of_continuousOn hcont
    have hm : Measure.restrict volume (ball (0 : 𝔼[n]) R') univ < ⊤ := by
      simpa using measure_ball_lt_top (x := (0 : 𝔼[n])) (r := R')
    have : IsFiniteMeasure (volume.restrict (ball (0 : 𝔼[n]) R')) := ⟨hm⟩
    exact MemLp.of_bound
      ((hcont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) C
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦
        hC x (ball_subset_closedBall hx)))
  have hd_wd : ∀ i : Fin n,
      TauCeti.HasWeakLineDerivOn volume ⟨ball 0 R', isOpen_ball⟩
        (fun x ↦ fderiv ℝ f x (PiLp.single 2 i 1)) (d i) (PiLp.single 2 i 1) := fun i ↦ by
    have hcd1 : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ f y (PiLp.single 2 i 1)) (ball 0 R') :=
      (hfd.clm_apply contDiffOn_const).mono (ball_subset_ball hR'R.le)
    exact ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      (Ω := ⟨ball 0 R', isOpen_ball⟩) hcd1).hasWeakLineDerivOn
      (PiLp.single 2 i (1 : ℝ))).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by
        simp only [innerSL_apply_apply, inner_gradient_left]; rfl)
  have hgreen := local_green_coord_ball hn (f := fun _ : 𝔼[n] ↦ (1 : ℝ)) (v := f) (d := d)
    contDiffOn_const ((hf.mono (ball_subset_ball hR'R.le)).of_le one_le_two) hd_lp hd_wd hrR'
  have hlhs : ∫ x in ball (0 : 𝔼[n]) r, (⟪∇ (fun _ : 𝔼[n] ↦ (1 : ℝ)) x, ∇ f x⟫_ℝ +
      1 * ∑ i : Fin n, d i x) = ∫ x in ball (0 : 𝔼[n]) r, Δ f x := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hgrad0 : ∇ (fun _ : 𝔼[n] ↦ (1 : ℝ)) x = 0 := by simp [gradient]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hfd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hr.2.le hx))).differentiableAt
        one_ne_zero
    have hlap : ∑ i : Fin n, d i x = Δ f x := by
      simpa [d, EuclideanSpace.basisFun_apply] using
        (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
          hdiff).symm
    rw [hgrad0, inner_zero_left, zero_add, one_mul, hlap]
  rw [hlhs, setIntegral_sphere_zero_eq_toSphere hn hr.1] at hgreen
  rw [hgreen]
  simp_rw [one_mul, real_inner_smul_left, real_inner_comm]
  rw [MeasureTheory.integral_const_mul]
  field_simp [hr.1.ne']

private lemma hasDerivAt_sphere_integral_of_contDiffOn {n : ℕ} {R : ℝ} {f : 𝔼[n] → ℝ}
    (hf : ContDiffOn ℝ 1 f (ball 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ θ : sphere (0 : 𝔼[n]) 1, f (t • θ.1) ∂volume.toSphere)
      (∫ θ : sphere (0 : 𝔼[n]) 1, ⟪∇ f (r • θ.1), θ.1⟫_ℝ ∂volume.toSphere) r := by
  let δ : ℝ := min (r / 2) ((R - r) / 2)
  have hδ : 0 < δ := lt_min (half_pos hr.1) (half_pos (sub_pos.mpr hr.2))
  have hcb_sub : closedBall (0 : 𝔼[n]) (r + δ) ⊆ ball 0 R :=
    closedBall_subset_ball (by dsimp [δ]; linarith [min_le_right (r / 2) ((R - r) / 2)])
  have hgrad_cont : ContinuousOn (∇ f) (closedBall 0 (r + δ)) := by
    have hfd : ContinuousOn (fderiv ℝ f) (ball 0 R) :=
      (hf.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr fun x hx ↦
        (fderivWithin_of_isOpen isOpen_ball hx).symm
    exact ((InnerProductSpace.toDual ℝ (𝔼[n])).symm.continuous.comp_continuousOn hfd).mono hcb_sub
  obtain ⟨Bg, hBg⟩ := (isCompact_closedBall (0 : 𝔼[n]) (r + δ)).exists_bound_of_continuousOn
    hgrad_cont
  have hmem_cb : ∀ t ∈ closedBall r δ, ∀ θ : sphere (0 : 𝔼[n]) 1,
      t • θ.1 ∈ closedBall (0 : 𝔼[n]) (r + δ) := fun t ht θ ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp θ.2, mul_one,
      Real.norm_eq_abs]
    have hdist : |t - r| ≤ δ := by simpa [Real.dist_eq] using mem_closedBall.mp ht
    have ht_pos : 0 ≤ t := by
      have : r - δ ≤ t := by linarith [(abs_le.mp hdist).1]
      linarith [min_le_left (r / 2) ((R - r) / 2)]
    rw [abs_of_nonneg ht_pos]; linarith [(abs_le.mp hdist).2]
  have hF_cont : ∀ t ∈ closedBall r δ,
      Continuous (fun θ : sphere (0 : 𝔼[n]) 1 ↦ f (t • θ.1)) := fun t ht ↦
    (hf.continuousOn.mono hcb_sub).comp_continuous
      (continuous_subtype_val.const_smul t) (hmem_cb t ht)
  have hF'_cont : Continuous (fun θ : sphere (0 : 𝔼[n]) 1 ↦ ⟪∇ f (r • θ.1), θ.1⟫_ℝ) :=
    (hgrad_cont.comp_continuous (continuous_subtype_val.const_smul r)
      (hmem_cb r (mem_closedBall_self hδ.le))).inner continuous_subtype_val
  have hF_meas : ∀ᶠ t in 𝓝 r,
      AEStronglyMeasurable (fun θ : sphere (0 : 𝔼[n]) 1 ↦ f (t • θ.1)) volume.toSphere := by
    filter_upwards [closedBall_mem_nhds r hδ] with t ht
    exact (hF_cont t ht).aestronglyMeasurable
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (𝔼[n])).toSphere)
    (F := fun t (θ : sphere (0 : 𝔼[n]) 1) ↦ f (t • θ.1))
    (F' := fun t (θ : sphere (0 : 𝔼[n]) 1) ↦ ⟪∇ f (t • θ.1), θ.1⟫_ℝ)
    (bound := fun _ ↦ max Bg 0)
    (closedBall_mem_nhds r hδ) hF_meas
    ((hF_cont r (mem_closedBall_self hδ.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hF'_cont.aestronglyMeasurable
    (Eventually.of_forall fun θ t ht ↦ by
      calc ‖⟪∇ f (t • θ.1), θ.1⟫_ℝ‖ ≤ ‖∇ f (t • θ.1)‖ * ‖θ.1‖ := norm_inner_le_norm _ _
        _ = ‖∇ f (t • θ.1)‖ := by rw [mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        _ ≤ max Bg 0 := (hBg _ (hmem_cb t ht θ)).trans (le_max_left _ _))
    (integrable_const _)
    (Eventually.of_forall fun θ t ht ↦ by
      have hf_at : HasFDerivAt f (fderiv ℝ f (t • θ.1)) (t • θ.1) :=
        ((hf.contDiffAt (isOpen_ball.mem_nhds (hcb_sub (hmem_cb t ht θ)))).differentiableAt
          one_ne_zero).hasFDerivAt
      have hray : HasDerivAt (fun s : ℝ ↦ s • θ.1) θ.1 t := by
        simpa using (hasDerivAt_id t).smul_const θ.1
      exact (hf_at.comp_hasDerivAt t hray).congr_deriv (by rw [inner_gradient_left]))
  exact hder.2

private lemma countable_of_forall_isolated {A : Set ℝ}
    (hA : ∀ t ∈ A, ∃ δ > 0, ∀ s ∈ A, |s - t| < δ → s = t) : A.Countable := by
  have hex : ∀ t : A, ∃ q : ℚ × ℚ, (q.1 : ℝ) < t.1 ∧ t.1 < (q.2 : ℝ) ∧
      ∀ s ∈ A, (q.1 : ℝ) < s → s < (q.2 : ℝ) → s = t.1 := fun t ↦ by
    obtain ⟨δ, hδ, hδA⟩ := hA t.1 t.2
    obtain ⟨q1, _, hq1_r⟩ := exists_rat_btwn (sub_lt_self t.1 hδ)
    obtain ⟨q2, hq2_l, _⟩ := exists_rat_btwn (lt_add_of_pos_right t.1 hδ)
    exact ⟨(q1, q2), hq1_r, hq2_l, fun s hs h1 h2 ↦
      hδA s hs (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  choose g hg1 hg2 hg3 using hex
  have hinj : Function.Injective g := fun t1 t2 heq ↦ Subtype.ext <| by
    have h1 := hg1 t2; have h2 := hg2 t2
    rw [← heq] at h1 h2
    exact (hg3 t1 t2.1 t2.2 h1 h2).symm
  exact Set.countable_coe_iff.mp (hinj.countable)

private lemma volume_eq_zero_of_eq_zero_and_grad_ne_zero {N : ℕ} {U : Set (𝔼[N + 1])}
    (hU : IsOpen U) {w : 𝔼[N + 1] → ℝ} (hw : ContDiffOn ℝ 1 w U) :
    volume {x ∈ U | w x = 0 ∧ ∇ w x ≠ 0} = 0 := by
  have hsub : {x ∈ U | w x = 0 ∧ ∇ w x ≠ 0} ⊆
      ⋃ i : Fin (N + 1), {x ∈ U | w x = 0 ∧ fderiv ℝ w x (PiLp.single 2 i 1) ≠ 0} := by
    intro x ⟨hxU, hwx, hgx⟩
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_and, not_not] at hnot
    apply hgx
    ext i
    rw [gradient_apply_single, hnot i hxU hwx]; simp
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  set S : Set (𝔼[N + 1]) := {x ∈ U | w x = 0 ∧ fderiv ℝ w x (PiLp.single 2 i 1) ≠ 0}
  have hS_meas : MeasurableSet S := by
    have hdw_cont : ContinuousOn (fun x ↦ fderiv ℝ w x (PiLp.single 2 i 1)) U :=
      ((hw.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
        (fderivWithin_of_isOpen hU hx).symm).clm_apply continuousOn_const
    have h1_open : IsOpen (U ∩ w ⁻¹' ({0}ᶜ)) :=
      hw.continuousOn.isOpen_inter_preimage hU isOpen_ne
    have h2_open : IsOpen (U ∩ (fun x ↦ fderiv ℝ w x (PiLp.single 2 i 1)) ⁻¹' ({0}ᶜ)) :=
      hdw_cont.isOpen_inter_preimage hU isOpen_ne
    have hSeq : S = (U \ (U ∩ w ⁻¹' ({0}ᶜ))) ∩
        (U ∩ (fun x ↦ fderiv ℝ w x (PiLp.single 2 i 1)) ⁻¹' ({0}ᶜ)) := by
      ext x; simp only [S, mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_compl_iff,
        mem_singleton_iff]; tauto
    rw [hSeq]
    exact (hU.measurableSet.diff h1_open.measurableSet).inter h2_open.measurableSet
  let e : 𝔼[N + 1] ≃ᵐ ℝ × (Fin N → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (N + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) i)
  have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (N + 1)))
  have hpre : e ⁻¹' (e '' S) = S := e.preimage_image S
  have him_meas : MeasurableSet (e '' S) := e.measurableSet_image.mpr hS_meas
  rw [← hpre, hmp.measure_preimage him_meas.nullMeasurableSet, Measure.prod_apply_symm him_meas]
  have hslice_zero : ∀ y : Fin N → ℝ, volume {t : ℝ | (t, y) ∈ e '' S} = 0 := fun y ↦ by
    have hcount : {t : ℝ | (t, y) ∈ e '' S}.Countable := by
      refine countable_of_forall_isolated fun t ht ↦ ?_
      have hmemS : e.symm (t, y) ∈ S := by
        obtain ⟨x₀, hx₀S, hx₀eq⟩ := ht
        rw [← hx₀eq, e.symm_apply_apply]; exact hx₀S
      obtain ⟨hxU, hwx, hdw⟩ := hmemS
      let γ : ℝ → 𝔼[N + 1] := fun s ↦ e.symm (s, y)
      have hγ_eq : ∀ s : ℝ, γ s = γ t + (s - t) • PiLp.single 2 i (1 : ℝ) := fun s ↦ by
        ext j
        change (i.insertNth (α := fun _ ↦ ℝ) s y) j =
          (i.insertNth (α := fun _ ↦ ℝ) t y) j +
            (s - t) * (PiLp.single 2 i (1 : ℝ) : 𝔼[N + 1]).ofLp j
        refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
        · simp
        · simp [Fin.succAbove_ne]
      have hγ_deriv : HasDerivAt γ (PiLp.single 2 i (1 : ℝ)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ γ t + (s - t) • PiLp.single 2 i (1 : ℝ))
            (PiLp.single 2 i (1 : ℝ)) t := by
          simpa using (((hasDerivAt_id t).sub_const t).smul_const
            (PiLp.single 2 i (1 : ℝ))).const_add (γ t)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
      have hcomp : HasDerivAt (w ∘ γ) (fderiv ℝ w (γ t) (PiLp.single 2 i (1 : ℝ))) t :=
        ((hw.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
          t hγ_deriv
      have hne_ev : ∀ᶠ s in 𝓝[≠] t, w (γ s) ≠ 0 := by
        have htend := hasDerivAt_iff_tendsto_slope.mp hcomp
        filter_upwards [htend.eventually_ne hdw, self_mem_nhdsWithin] with s hs _
        intro hzero
        apply hs
        rw [slope_def_field, Function.comp_apply, hzero]
        change (0 - w (e.symm (t, y))) / (s - t) = 0
        rw [hwx, sub_self, zero_div]
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_ev
      obtain ⟨δ, hδ, hδ_prop⟩ := hne_ev
      refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
      by_contra hst
      have hs_memS : γ s ∈ S := by
        obtain ⟨x₀, hx₀S, hx₀eq⟩ := hs
        change e.symm (s, y) ∈ S
        rw [← hx₀eq, e.symm_apply_apply]; exact hx₀S
      exact hδ_prop (by simpa [Real.dist_eq] using hdist) hst hs_memS.2.1
    exact hcount.measure_zero volume
  have hzero_fn : (fun y : Fin N → ℝ ↦ volume ((fun t ↦ (t, y)) ⁻¹' (e '' S))) = fun _ ↦ 0 :=
    funext fun y ↦ hslice_zero y
  rw [hzero_fn, lintegral_zero]

private def cutoffG (k : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * ((k : ℝ) + 1) * s ^ 2 - 1)

private def cutoffPhi (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, cutoffG k s

private def cutoffPsi (k : ℕ) (t : ℝ) : ℝ :=
  2 * ∫ s in (0 : ℝ)..t, cutoffPhi k s

private lemma cutoffG_bounds (k : ℕ) (s : ℝ) : 0 ≤ cutoffG k s ∧ cutoffG k s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma cutoffG_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (s : ℝ) :
    cutoffG k₁ s ≤ cutoffG k₂ s := by
  refine Real.smoothTransition.monotone ?_
  have h1 : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  nlinarith [sq_nonneg s]

private lemma cutoffG_zero_of_le (k : ℕ) {s : ℝ} (hs : 2 * ((k : ℝ) + 1) * s ^ 2 ≤ 1) :
    cutoffG k s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma cutoffG_continuous (k : ℕ) : Continuous (cutoffG k) :=
  Real.smoothTransition.continuous.comp
    ((continuous_const.mul (continuous_pow 2)).sub continuous_const)

private lemma hasDerivAt_cutoffPhi (k : ℕ) (t : ℝ) :
    HasDerivAt (cutoffPhi k) (cutoffG k t) t :=
  intervalIntegral.integral_hasDerivAt_right ((cutoffG_continuous k).intervalIntegrable 0 t)
    ((cutoffG_continuous k).stronglyMeasurableAtFilter volume (𝓝 t))
    (cutoffG_continuous k).continuousAt

private lemma cutoffPhi_continuous (k : ℕ) : Continuous (cutoffPhi k) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cutoffPhi k t).continuousAt

private lemma cutoffPhi_odd (k : ℕ) (s : ℝ) : cutoffPhi k (-s) = -cutoffPhi k s := by
  simp only [cutoffPhi]
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) (cutoffG k)
  have heven : ∀ u : ℝ, cutoffG k (-u) = cutoffG k u := fun u ↦ by simp [cutoffG]
  simp_rw [heven, neg_zero] at h1
  rw [intervalIntegral.integral_symm (-s) 0]
  linarith

private lemma cutoffPhi_abs_le (k : ℕ) (s : ℝ) : |cutoffPhi k s| ≤ |s| := by
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ cutoffPhi k u ∧ cutoffPhi k u ≤ u := fun u hu ↦
    ⟨intervalIntegral.integral_nonneg hu fun v _ ↦ (cutoffG_bounds k v).1,
      (intervalIntegral.integral_mono_on hu ((cutoffG_continuous k).intervalIntegrable 0 u)
        intervalIntegrable_const fun v _ ↦ (cutoffG_bounds k v).2).trans_eq (by simp)⟩
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg (hnn s hs).1, abs_of_nonneg hs]; exact (hnn s hs).2
  · rw [← abs_neg, ← cutoffPhi_odd k s, abs_of_nonneg (hnn (-s) (neg_nonneg.mpr hs)).1,
      abs_of_nonpos hs]
    exact (hnn (-s) (neg_nonneg.mpr hs)).2

private lemma hasDerivAt_cutoffPsi (k : ℕ) (t : ℝ) :
    HasDerivAt (cutoffPsi k) (2 * cutoffPhi k t) t :=
  (intervalIntegral.integral_hasDerivAt_right ((cutoffPhi_continuous k).intervalIntegrable 0 t)
    ((cutoffPhi_continuous k).stronglyMeasurableAtFilter volume (𝓝 t))
    (cutoffPhi_continuous k).continuousAt).const_mul 2

private lemma cutoffPsi_contDiff (k : ℕ) : ContDiff ℝ 2 (cutoffPsi k) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_cutoffPsi k t).differentiableAt, by simp, ?_⟩
  have hderiv1 : deriv (cutoffPsi k) = fun t ↦ 2 * cutoffPhi k t :=
    funext fun t ↦ (hasDerivAt_cutoffPsi k t).deriv
  rw [hderiv1, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ ((hasDerivAt_cutoffPhi k t).const_mul 2).differentiableAt, ?_⟩
  have hderiv2 : deriv (fun t ↦ 2 * cutoffPhi k t) = fun t ↦ 2 * cutoffG k t :=
    funext fun t ↦ ((hasDerivAt_cutoffPhi k t).const_mul 2).deriv
  rw [hderiv2]
  exact continuous_const.mul (cutoffG_continuous k)

private lemma cutoffPsi_zero_of_le (k : ℕ) {t : ℝ} (ht : 2 * ((k : ℝ) + 1) * t ^ 2 ≤ 1) :
    cutoffPsi k t = 0 := by
  have hΦ0 : ∀ s ∈ uIcc (0 : ℝ) t, cutoffPhi k s = 0 := fun s hs ↦ by
    have hsq : s ^ 2 ≤ t ^ 2 := by
      rcases le_total 0 t with ht0 | ht0
      · rw [uIcc_of_le ht0] at hs; nlinarith [hs.1, hs.2]
      · rw [uIcc_of_ge ht0] at hs; nlinarith [hs.1, hs.2]
    have hg0 : ∀ u ∈ uIcc (0 : ℝ) s, cutoffG k u = 0 := fun u hu ↦ by
      have husq : u ^ 2 ≤ s ^ 2 := by
        rcases le_total 0 s with hs0 | hs0
        · rw [uIcc_of_le hs0] at hu; nlinarith [hu.1, hu.2]
        · rw [uIcc_of_ge hs0] at hu; nlinarith [hu.1, hu.2]
      refine cutoffG_zero_of_le k ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      nlinarith
    simp only [cutoffPhi]
    rw [intervalIntegral.integral_congr hg0, intervalIntegral.integral_zero]
  simp only [cutoffPsi]
  rw [intervalIntegral.integral_congr hΦ0, intervalIntegral.integral_zero, mul_zero]

private lemma cutoffPsi_bounds (k : ℕ) (t : ℝ) :
    0 ≤ cutoffPsi k t ∧ cutoffPsi k t ≤ t ^ 2 := by
  have hΨ_even : ∀ s : ℝ, cutoffPsi k (-s) = cutoffPsi k s := fun s ↦ by
    simp only [cutoffPsi]
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) (cutoffPhi k)
    simp_rw [cutoffPhi_odd k, neg_zero, intervalIntegral.integral_neg] at h1
    rw [intervalIntegral.integral_symm (-s) 0]
    linarith
  have hnn : ∀ s : ℝ, 0 ≤ s → 0 ≤ cutoffPsi k s ∧ cutoffPsi k s ≤ s ^ 2 := fun s hs ↦ by
    refine ⟨mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hs fun u hu ↦
        intervalIntegral.integral_nonneg hu.1 fun v _ ↦ (cutoffG_bounds k v).1), ?_⟩
    calc cutoffPsi k s = 2 * ∫ u in (0 : ℝ)..s, cutoffPhi k u := rfl
      _ ≤ 2 * ∫ u in (0 : ℝ)..s, u := mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hs ((cutoffPhi_continuous k).intervalIntegrable 0 s)
            (continuous_id.intervalIntegrable 0 s) fun u hu ↦ by
              have hle := cutoffPhi_abs_le k u
              rw [abs_of_nonneg hu.1] at hle
              exact (le_abs_self _).trans hle) zero_le_two
      _ = s ^ 2 := by simp [integral_id]; ring
  rcases le_total 0 t with ht | ht
  · exact hnn t ht
  · simpa [hΨ_even t, neg_sq] using hnn (-t) (neg_nonneg.mpr ht)

private lemma tendsto_cutoffG (s : ℝ) :
    Tendsto (fun k : ℕ ↦ cutoffG k s) atTop (𝓝 (if s = 0 then 0 else 1)) := by
  by_cases hs : s = 0
  · simp [hs, cutoffG, Real.smoothTransition.zero_of_nonpos]
  · simp only [hs, ↓reduceIte]
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / s ^ 2)
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    refine Real.smoothTransition.one_of_one_le ?_
    have hk' : 1 / s ^ 2 < (k : ℝ) := hK.trans_le (Nat.cast_le.mpr hk)
    have hmul : 1 < (k : ℝ) * s ^ 2 := (div_lt_iff₀ hs2).mp hk'
    nlinarith

private lemma tendsto_cutoffPsi (t : ℝ) :
    Tendsto (fun k : ℕ ↦ cutoffPsi k t) atTop (𝓝 (t ^ 2)) := by
  have hΦ_lim : ∀ s : ℝ, Tendsto (fun k : ℕ ↦ cutoffPhi k s) atTop (𝓝 s) := fun s ↦ by
    have h1 : Tendsto (fun k : ℕ ↦ ∫ u in (0 : ℝ)..s, cutoffG k u) atTop
        (𝓝 (∫ _ in (0 : ℝ)..s, (1 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (1 : ℝ)) (Eventually.of_forall fun k ↦
          (cutoffG_continuous k).aestronglyMeasurable)
        (Eventually.of_forall fun k ↦ Eventually.of_forall fun u _ ↦ by
          rw [Real.norm_of_nonneg (cutoffG_bounds k u).1]; exact (cutoffG_bounds k u).2)
        intervalIntegrable_const ?_
      have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hne0] with u hu _
      simpa [hu] using tendsto_cutoffG u
    simpa [cutoffPhi] using h1
  have h2 : Tendsto (fun k : ℕ ↦ 2 * ∫ s in (0 : ℝ)..t, cutoffPhi k s) atTop
      (𝓝 (2 * ∫ s in (0 : ℝ)..t, s)) := by
    refine Tendsto.const_mul 2 ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ |s|)
      (Eventually.of_forall fun k ↦ (cutoffPhi_continuous k).aestronglyMeasurable)
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun s _ ↦ by
        rw [Real.norm_eq_abs]; exact cutoffPhi_abs_le k s)
      (continuous_abs.intervalIntegrable 0 t)
      (Eventually.of_forall fun s _ ↦ hΦ_lim s)
  have hval : 2 * ∫ s in (0 : ℝ)..t, s = t ^ 2 := by simp [integral_id]; ring
  rw [← hval]
  exact h2

/-- If `w` is a localized Signorini solution on `ball 0 R₁` (`R₁ > 0`) whose Almgren frequency
satisfies `3 / 2 ≤ almgrenFrequency w 0 ρ` for all `ρ ∈ Ioo 0 R₁`, then
`ρ ↦ sphereHeightEnergy w 0 ρ / ρ ^ (N + 3)` is monotone nondecreasing on `Ioo 0 R₁`. -/
theorem monotoneOn_sphereHeightEnergy_div_pow_of_frequency_ge {N : ℕ} {R₁ : ℝ} (hR₁ : 0 < R₁)
    {w : 𝔼[N + 1] → ℝ}
    (hw : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R₁) 0 w)
    (hfreq : ∀ ρ ∈ Ioo 0 R₁, (3 / 2 : ℝ) ≤ almgrenFrequency w 0 ρ) :
    MonotoneOn (fun ρ : ℝ ↦ sphereHeightEnergy w 0 ρ / ρ ^ (N + 3)) (Ioo 0 R₁) := by
  have hw_cont : ContinuousOn w (ball 0 R₁) := hw.1.1.mono subset_closure
  have hw_harm : HarmonicOnNhd w (ball 0 R₁ \ CaffarelliSilvestre.thinCoincidenceSet 0 w) :=
    harmonicOnNhd_sdiff_thinCoincidenceSet hw
  have hfk_cd : ∀ k : ℕ, ContDiffOn ℝ 2 (fun x ↦ cutoffPsi k (w x)) (ball 0 R₁) := fun k x hx ↦ by
    by_cases hwx : w x = 0
    · have hlt : 2 * ((k : ℝ) + 1) * w x ^ 2 < 1 := by simp [hwx]
      have hev : ∀ᶠ y in 𝓝 x, cutoffPsi k (w y) = 0 := by
        have hcont : ContinuousAt (fun y ↦ 2 * ((k : ℝ) + 1) * w y ^ 2) x :=
          continuousAt_const.mul ((hw_cont.continuousAt (isOpen_ball.mem_nhds hx)).pow 2)
        filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with y hy
        exact cutoffPsi_zero_of_le k hy.le
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hnotc : x ∉ CaffarelliSilvestre.thinCoincidenceSet 0 w := fun hc ↦
        hwx (CaffarelliSilvestre.mem_thinCoincidenceSet_iff.mp hc).1
      exact ((cutoffPsi_contDiff k).contDiffAt.comp x (hw_harm x ⟨hx, hnotc⟩).1).contDiffWithinAt
  have hfk_lap : ∀ (k : ℕ) {x : 𝔼[N + 1]}, x ∈ ball 0 R₁ →
      Δ (fun y ↦ cutoffPsi k (w y)) x = 2 * cutoffG k (w x) * ‖∇ w x‖ ^ 2 := fun k x hx ↦ by
    by_cases hwx : w x = 0
    · have hlt : 2 * ((k : ℝ) + 1) * w x ^ 2 < 1 := by simp [hwx]
      have hev : (fun y ↦ cutoffPsi k (w y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        have hcont : ContinuousAt (fun y ↦ 2 * ((k : ℝ) + 1) * w y ^ 2) x :=
          continuousAt_const.mul ((hw_cont.continuousAt (isOpen_ball.mem_nhds hx)).pow 2)
        filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with y hy
        exact cutoffPsi_zero_of_le k hy.le
      rw [laplacian_eq_zero_of_eventuallyEq_zero hev, hwx,
        cutoffG_zero_of_le k (by norm_num), mul_zero, zero_mul]
    · have hnotc : x ∉ CaffarelliSilvestre.thinCoincidenceSet 0 w := fun hc ↦
        hwx (CaffarelliSilvestre.mem_thinCoincidenceSet_iff.mp hc).1
      have hharm : HarmonicAt w x := hw_harm x ⟨hx, hnotc⟩
      have hlap := laplacian_comp_real (Ψ := cutoffPsi k) (cutoffPsi_contDiff k).contDiffAt hharm.1
      have hd1 : deriv (cutoffPsi k) = fun t ↦ 2 * cutoffPhi k t :=
        funext fun t ↦ (hasDerivAt_cutoffPsi k t).deriv
      have hd2 : deriv (deriv (cutoffPsi k)) (w x) = 2 * cutoffG k (w x) := by
        rw [hd1]; exact ((hasDerivAt_cutoffPhi k (w x)).const_mul 2).deriv
      have hΔw : Δ w x = 0 := hharm.2.self_of_nhds
      change Δ (cutoffPsi k ∘ w) x = _
      rw [hlap, hd2, hΔw, mul_zero, add_zero]
  have hgk_int : ∀ (k : ℕ) {r₂ : ℝ}, 0 ≤ r₂ → r₂ < R₁ →
      IntegrableOn (fun x ↦ cutoffG k (w x) * ‖∇ w x‖ ^ 2) (ball 0 r₂) volume :=
    fun k {r₂} _ hr₂R ↦ by
      have hlap_cont := continuousOn_laplacian_of_contDiffOn isOpen_ball (hfk_cd k)
      have hcont : ContinuousOn (fun x ↦ cutoffG k (w x) * ‖∇ w x‖ ^ 2) (closedBall 0 r₂) :=
        ((continuousOn_const (c := (1 / 2 : ℝ))).mul
          (hlap_cont.mono (closedBall_subset_ball hr₂R))).congr fun x hx ↦ by
          simp only [Pi.mul_apply]; rw [hfk_lap k (closedBall_subset_ball hr₂R hx)]; ring
      exact (hcont.integrableOn_compact (isCompact_closedBall 0 r₂)).mono_set ball_subset_closedBall
  have hgk_ball_cont : ∀ (k : ℕ) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ < R₁ →
      ContinuousOn (fun t : ℝ ↦ (2 / t ^ N) *
        ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2) (Icc r₁ r₂) :=
    fun k {r₁ r₂} hr₁ hle hr₂R ↦
      (continuousOn_const.div (continuous_pow N).continuousOn
        fun t (ht : t ∈ Icc r₁ r₂) ↦ (pow_pos (lt_of_lt_of_le hr₁ ht.1) N).ne').mul
        ((continuousOn_ball_integral_of_integrableOn (le_trans hr₁.le hle)
          (hgk_int k (le_trans hr₁.le hle) hr₂R)).mono (Icc_subset_Icc hr₁.le le_rfl))
  -- Fundamental integral identity for the smoothed height `S k`.
  let S : ℕ → ℝ → ℝ := fun k t ↦
    ∫ θ : sphere (0 : 𝔼[N + 1]) 1, cutoffPsi k (w (t • θ.1)) ∂volume.toSphere
  have hS_diff : ∀ (k : ℕ) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ < R₁ →
      S k r₂ - S k r₁ =
        ∫ t in r₁..r₂, (2 / t ^ N) *
          ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2 := by
    intro k r₁ r₂ hr₁ hle hr₂
    have hderiv : ∀ t ∈ uIcc r₁ r₂, HasDerivAt (S k)
        ((2 / t ^ N) * ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2) t := by
      intro t ht
      rw [uIcc_of_le hle] at ht
      have ht_mem : t ∈ Ioo 0 R₁ := ⟨lt_of_lt_of_le hr₁ ht.1, lt_of_le_of_lt ht.2 hr₂⟩
      have h1 := hasDerivAt_sphere_integral_of_contDiffOn ((hfk_cd k).of_le one_le_two) ht_mem
      have h2 := green_laplacian_ball (Nat.succ_pos N) (hfk_cd k) ht_mem
      rw [Nat.succ_sub_one] at h2
      have hlap_int : ∫ x in ball (0 : 𝔼[N + 1]) t, Δ (fun y ↦ cutoffPsi k (w y)) x =
          2 * ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
        rw [hfk_lap k (ball_subset_ball ht_mem.2.le hx)]; ring
      rw [hlap_int] at h2
      refine h1.congr_deriv ?_
      have htn : t ^ N ≠ 0 := (pow_pos ht_mem.1 N).ne'
      field_simp [htn]
      linarith
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hgk_ball_cont k hr₁ hle hr₂).intervalIntegrable_of_Icc hle)).symm
  -- Null set where `w = 0` yet `∇ w ≠ 0`.
  have hw_open_c1 : ContDiffOn ℝ 1 w (ball 0 R₁ \ CaffarelliSilvestre.thinHyperplane N) := by
    refine (hw_harm.contDiffOn.of_le one_le_two).mono fun x hx ↦ ⟨hx.1, fun hc ↦ hx.2 ?_⟩
    exact CaffarelliSilvestre.mem_thinHyperplane_iff.mpr
      (CaffarelliSilvestre.mem_thinCoincidenceSet_iff.mp hc).2
  have hbad_zero : volume (CaffarelliSilvestre.thinHyperplane N ∪
      {x ∈ ball 0 R₁ \ CaffarelliSilvestre.thinHyperplane N | w x = 0 ∧ ∇ w x ≠ 0}) = 0 :=
    measure_union_null (volume_thinHyperplane_eq_zero N)
      (volume_eq_zero_of_eq_zero_and_grad_ne_zero
        (isOpen_ball.sdiff CaffarelliSilvestre.isClosed_thinHyperplane) hw_open_c1)
  -- Step 1: Uniform integrability of `‖∇ w‖²` on `ball 0 r₂` for any `r₂ ∈ Ioo 0 R₁`.
  have hgrad_int : ∀ {r₂ : ℝ}, 0 < r₂ → r₂ < R₁ →
      IntegrableOn (fun x ↦ ‖∇ w x‖ ^ 2) (ball 0 r₂) volume := by
    intro r₂ hr₂ hr₂R
    let r₃ : ℝ := (r₂ + R₁) / 2
    have hr₂₃ : r₂ < r₃ := by dsimp [r₃]; linarith
    have hr₃R : r₃ < R₁ := by dsimp [r₃]; linarith
    have hM_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
        ∫ x in ball (0 : 𝔼[N + 1]) r₂, cutoffG k (w x) * ‖∇ w x‖ ^ 2 ≤ C := by
      let B : ℝ := ∫ θ : sphere (0 : 𝔼[N + 1]) 1, w (r₃ • θ.1) ^ 2 ∂volume.toSphere
      have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
      have hden_pos : 0 < (r₃ - r₂) * (2 / r₃ ^ N) := by
        have : 0 < r₃ - r₂ := sub_pos.mpr hr₂₃
        have : 0 < r₃ := lt_trans hr₂ hr₂₃
        positivity
      refine ⟨B / ((r₃ - r₂) * (2 / r₃ ^ N)), div_nonneg hB_nn hden_pos.le, fun k ↦ ?_⟩
      have hdiff := hS_diff k hr₂ hr₂₃.le hr₃R
      have hSr₂_nn : 0 ≤ S k r₂ :=
        integral_nonneg fun θ ↦ (cutoffPsi_bounds k (w (r₂ • θ.1))).1
      have hSr₃_le : S k r₃ ≤ B := by
        have hcont1 : Continuous (fun θ : sphere (0 : 𝔼[N + 1]) 1 ↦ cutoffPsi k (w (r₃ • θ.1))) :=
          (hfk_cd k).continuousOn.comp_continuous (continuous_subtype_val.const_smul r₃) fun θ ↦ by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (lt_trans hr₂ hr₂₃).le,
              mem_sphere_zero_iff_norm.mp θ.2, mul_one]; exact hr₃R
        have hcont2 : Continuous (fun θ : sphere (0 : 𝔼[N + 1]) 1 ↦ w (r₃ • θ.1) ^ 2) :=
          (hw_cont.pow 2).comp_continuous (continuous_subtype_val.const_smul r₃) fun θ ↦ by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (lt_trans hr₂ hr₂₃).le,
              mem_sphere_zero_iff_norm.mp θ.2, mul_one]; exact hr₃R
        exact integral_mono
          (hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun θ ↦ (cutoffPsi_bounds k _).2
      have hI_le : (r₃ - r₂) * ((2 / r₃ ^ N) *
          ∫ x in ball (0 : 𝔼[N + 1]) r₂, cutoffG k (w x) * ‖∇ w x‖ ^ 2) ≤ S k r₃ - S k r₂ := by
        rw [hdiff]
        have hconst_int : (r₃ - r₂) * ((2 / r₃ ^ N) *
            ∫ x in ball (0 : 𝔼[N + 1]) r₂, cutoffG k (w x) * ‖∇ w x‖ ^ 2) =
            ∫ _ in r₂..r₃, (2 / r₃ ^ N) *
              ∫ x in ball (0 : 𝔼[N + 1]) r₂, cutoffG k (w x) * ‖∇ w x‖ ^ 2 := by
          simp; ring
        rw [hconst_int]
        have hint_r₃ := hgk_int k (lt_trans hr₂ hr₂₃).le hr₃R
        refine intervalIntegral.integral_mono_on hr₂₃.le intervalIntegrable_const
          ((hgk_ball_cont k hr₂ hr₂₃.le hr₃R).intervalIntegrable_of_Icc hr₂₃.le) fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_lt_of_le hr₂ ht.1
        have hmono_int : ∫ x in ball (0 : 𝔼[N + 1]) r₂, cutoffG k (w x) * ‖∇ w x‖ ^ 2 ≤
            ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2 :=
          setIntegral_mono_set (hint_r₃.mono_set (ball_subset_ball ht.2))
            (Eventually.of_forall fun x ↦ mul_nonneg (cutoffG_bounds k _).1 (sq_nonneg _))
            (Eventually.of_forall (ball_subset_ball ht.1))
        have hcoeff : 2 / r₃ ^ N ≤ 2 / t ^ N :=
          div_le_div_of_nonneg_left zero_le_two (pow_pos ht_pos N)
            (pow_le_pow_left₀ ht_pos.le ht.2 N)
        exact mul_le_mul hcoeff hmono_int
          (setIntegral_nonneg measurableSet_ball fun x _ ↦
            mul_nonneg (cutoffG_bounds k _).1 (sq_nonneg _))
          (div_nonneg zero_le_two (pow_nonneg ht_pos.le N))
      rw [le_div_iff₀ hden_pos]
      nlinarith
    obtain ⟨C, _, hC⟩ := hM_bound
    have hae_grad : ∀ᵐ x ∂(volume.restrict (ball (0 : 𝔼[N + 1]) r₂)),
        w x ≠ 0 ∨ ∇ w x = 0 := by
      refine (ae_restrict_iff' measurableSet_ball).mpr ?_
      filter_upwards [compl_mem_ae_iff.mpr hbad_zero] with x hx hxball
      by_contra hnot
      push Not at hnot
      apply hx
      by_cases hxh : x ∈ CaffarelliSilvestre.thinHyperplane N
      · exact Or.inl hxh
      · exact Or.inr ⟨⟨ball_subset_ball hr₂R.le hxball, hxh⟩, hnot.1, hnot.2⟩
    have hae_meas : AEStronglyMeasurable (fun x ↦ ‖∇ w x‖ ^ 2)
        (volume.restrict (ball (0 : 𝔼[N + 1]) r₂)) := by
      have hcont_on : ContinuousOn (fun x ↦ ‖∇ w x‖ ^ 2)
          (ball 0 r₂ \ CaffarelliSilvestre.thinHyperplane N) := by
        have hopen : IsOpen (ball 0 R₁ \ CaffarelliSilvestre.thinHyperplane N) :=
          isOpen_ball.sdiff CaffarelliSilvestre.isClosed_thinHyperplane
        have hfd : ContinuousOn (fderiv ℝ w) (ball 0 R₁ \ CaffarelliSilvestre.thinHyperplane N) :=
          (hw_open_c1.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).congr fun x hx ↦
            (fderivWithin_of_isOpen hopen hx).symm
        exact (((InnerProductSpace.toDual ℝ (𝔼[N + 1])).symm.continuous.comp_continuousOn
          hfd).norm.pow 2).mono (sdiff_subset_sdiff (ball_subset_ball hr₂R.le) Subset.rfl)
      have hmeas_s : MeasurableSet (ball (0 : 𝔼[N + 1]) r₂ \
          CaffarelliSilvestre.thinHyperplane N) :=
        measurableSet_ball.diff CaffarelliSilvestre.isClosed_thinHyperplane.measurableSet
      have h1 := hcont_on.aestronglyMeasurable (μ := volume) hmeas_s
      have hrestrict_eq : volume.restrict (ball (0 : 𝔼[N + 1]) r₂ \
          CaffarelliSilvestre.thinHyperplane N) = volume.restrict (ball (0 : 𝔼[N + 1]) r₂) := by
        refine Measure.restrict_congr_set ?_
        rw [ae_eq_set]
        exact ⟨measure_mono_null (fun x hx ↦ False.elim (hx.2 hx.1.1)) measure_empty,
          measure_mono_null (fun x hx ↦ by by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩)
            (volume_thinHyperplane_eq_zero N)⟩
      rwa [hrestrict_eq] at h1
    refine ⟨hae_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hsup_ae : (fun x ↦ ENNReal.ofReal (‖∇ w x‖ ^ 2)) =ᵐ[volume.restrict (ball 0 r₂)]
        fun x ↦ ⨆ k : ℕ, ENNReal.ofReal (cutoffG k (w x) * ‖∇ w x‖ ^ 2) := by
      filter_upwards [hae_grad] with x hx
      rcases hx with hwx | hgx
      · have h0 : Tendsto (fun k : ℕ ↦ cutoffG k (w x)) atTop (𝓝 1) := by
          simpa [hwx] using tendsto_cutoffG (w x)
        have h1 : Tendsto (fun k : ℕ ↦ cutoffG k (w x) * ‖∇ w x‖ ^ 2) atTop
            (𝓝 (‖∇ w x‖ ^ 2)) := by simpa using h0.mul_const (‖∇ w x‖ ^ 2)
        have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (cutoffG k (w x) * ‖∇ w x‖ ^ 2)) atTop
            (𝓝 (ENNReal.ofReal (‖∇ w x‖ ^ 2))) :=
          (ENNReal.continuous_ofReal.tendsto (‖∇ w x‖ ^ 2)).comp h1
        have hmono : Monotone (fun k : ℕ ↦ ENNReal.ofReal (cutoffG k (w x) * ‖∇ w x‖ ^ 2)) :=
          fun k₁ k₂ hk ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (cutoffG_mono hk _) (sq_nonneg _))
        exact (tendsto_nhds_unique (tendsto_atTop_iSup hmono) htend).symm
      · simp [hgx]
    rw [lintegral_congr_ae hsup_ae]
    have hm_k : ∀ k : ℕ, AEMeasurable (fun x ↦ ENNReal.ofReal (cutoffG k (w x) * ‖∇ w x‖ ^ 2))
        (volume.restrict (ball 0 r₂)) := fun k ↦
      ((cutoffG_continuous k).comp_continuousOn (hw_cont.mono (ball_subset_ball hr₂R.le))
        |>.aestronglyMeasurable measurableSet_ball |>.mul hae_meas).aemeasurable.ennreal_ofReal
    have hmono_fn : ∀ᵐ x ∂(volume.restrict (ball 0 r₂)),
        Monotone (fun k : ℕ ↦ ENNReal.ofReal (cutoffG k (w x) * ‖∇ w x‖ ^ 2)) :=
      Eventually.of_forall fun x k₁ k₂ hk ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (cutoffG_mono hk _) (sq_nonneg _))
    rw [lintegral_iSup' hm_k hmono_fn]
    refine lt_of_le_of_lt (iSup_le fun k ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    rw [← ofReal_integral_eq_lintegral_ofReal (hgk_int k hr₂.le hr₂R)
      (Eventually.of_forall fun x ↦ mul_nonneg (cutoffG_bounds k _).1 (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hC k)
  -- Step 2: Pass `k → ∞` in `hS_diff` to get the exact integral identity for `h(r) = H(r) / r^N`.
  let h : ℝ → ℝ := fun ρ ↦ sphereHeightEnergy w 0 ρ / ρ ^ N
  have hh_eq_toSphere : ∀ {ρ : ℝ}, 0 < ρ →
      h ρ = ∫ θ : sphere (0 : 𝔼[N + 1]) 1, w (ρ • θ.1) ^ 2 ∂volume.toSphere := fun {ρ} hρ ↦ by
    dsimp only [h]
    rw [sphereHeightEnergy_def, setIntegral_sphere_zero_eq_toSphere (Nat.succ_pos N) hρ,
      Nat.succ_sub_one]
    field_simp [(pow_pos hρ N).ne']
  have hh_diff : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ < R₁ →
      h r₂ - h r₁ = ∫ t in r₁..r₂, (2 / t ^ N) * ballDirichletEnergy w 0 t := by
    intro r₁ r₂ hr₁ hle hr₂
    have hSk_lim : ∀ {ρ : ℝ}, 0 < ρ → ρ < R₁ → Tendsto (fun k ↦ S k ρ) atTop (𝓝 (h ρ)) := by
      intro ρ hρ hρR
      rw [hh_eq_toSphere hρ]
      have hray : Continuous (fun θ : sphere (0 : 𝔼[N + 1]) 1 ↦ ρ • θ.1) :=
        (continuous_const_smul ρ).comp continuous_subtype_val
      have hray_mem : ∀ θ : sphere (0 : 𝔼[N + 1]) 1, ρ • θ.1 ∈ ball (0 : 𝔼[N + 1]) R₁ := fun θ ↦ by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le,
          mem_sphere_zero_iff_norm.mp θ.2, mul_one]; exact hρR
      have hw_sq_cont : Continuous (fun θ : sphere (0 : 𝔼[N + 1]) 1 ↦ w (ρ • θ.1) ^ 2) :=
        (hw_cont.pow 2).comp_continuous hray hray_mem
      refine tendsto_integral_of_dominated_convergence (fun θ ↦ w (ρ • θ.1) ^ 2)
        (fun k ↦ ((hfk_cd k).continuousOn.comp_continuous hray hray_mem).aestronglyMeasurable)
        (hw_sq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun k ↦ Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (cutoffPsi_bounds k _).1]; exact (cutoffPsi_bounds k _).2)
        (Eventually.of_forall fun θ ↦ tendsto_cutoffPsi _)
    have hlhs_lim : Tendsto (fun k ↦ S k r₂ - S k r₁) atTop (𝓝 (h r₂ - h r₁)) :=
      (hSk_lim (lt_of_lt_of_le hr₁ hle) hr₂).sub (hSk_lim hr₁ (lt_of_le_of_lt hle hr₂))
    have hint_r₂ := hgrad_int (lt_of_lt_of_le hr₁ hle) hr₂
    have hrhs_pt : ∀ t ∈ Icc r₁ r₂, Tendsto (fun k : ℕ ↦ (2 / t ^ N) *
        ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2) atTop
        (𝓝 ((2 / t ^ N) * ballDirichletEnergy w 0 t)) := fun t ht ↦ by
      refine Tendsto.const_mul _ ?_
      rw [ballDirichletEnergy_def]
      have hint_t := hint_r₂.mono_set (ball_subset_ball ht.2)
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖∇ w x‖ ^ 2)
        (fun k ↦ ((cutoffG_continuous k).comp_continuousOn
          (hw_cont.mono (ball_subset_ball (lt_of_le_of_lt ht.2 hr₂).le))
            |>.aestronglyMeasurable measurableSet_ball).mul hint_t.aestronglyMeasurable)
        hint_t
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (cutoffG_bounds k _).1 (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) (cutoffG_bounds k _).2) ?_
      refine (ae_restrict_iff' measurableSet_ball).mpr ?_
      filter_upwards [compl_mem_ae_iff.mpr hbad_zero] with x hx hxt
      by_cases hwx : w x = 0
      · have hgx : ∇ w x = 0 := by
          by_contra hne
          apply hx
          by_cases hxh : x ∈ CaffarelliSilvestre.thinHyperplane N
          · exact Or.inl hxh
          · exact Or.inr ⟨⟨ball_subset_ball (lt_of_le_of_lt ht.2 hr₂).le hxt, hxh⟩, hwx, hne⟩
        simp [hgx]
      · simpa [hwx] using (tendsto_cutoffG (w x)).mul_const (‖∇ w x‖ ^ 2)
    have hrhs_lim : Tendsto (fun k : ℕ ↦ ∫ t in r₁..r₂, (2 / t ^ N) *
        ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2) atTop
        (𝓝 (∫ t in r₁..r₂, (2 / t ^ N) * ballDirichletEnergy w 0 t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (2 / r₁ ^ N) * ballDirichletEnergy w 0 r₂)
        (Eventually.of_forall fun k ↦
          ((hgk_ball_cont k hr₁ hle hr₂).mono
            (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
            measurableSet_uIoc)
        (Eventually.of_forall fun k ↦ Eventually.of_forall fun t ht ↦ ?_)
        intervalIntegrable_const
        (Eventually.of_forall fun t ht ↦ hrhs_pt t
          (Ioc_subset_Icc_self (by rwa [uIoc_of_le hle] at ht)))
      rw [uIoc_of_le hle] at ht
      have ht_pos : 0 < t := lt_trans hr₁ ht.1
      have hnn : 0 ≤ (2 / t ^ N) *
          ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2 :=
        mul_nonneg (div_nonneg zero_le_two (pow_nonneg ht_pos.le N))
          (setIntegral_nonneg measurableSet_ball fun x _ ↦
            mul_nonneg (cutoffG_bounds k _).1 (sq_nonneg _))
      rw [Real.norm_of_nonneg hnn]
      have h1 : 2 / t ^ N ≤ 2 / r₁ ^ N :=
        div_le_div_of_nonneg_left zero_le_two (pow_pos hr₁ N)
          (pow_le_pow_left₀ hr₁.le ht.1.le N)
      have h2 : ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2 ≤
          ballDirichletEnergy w 0 r₂ := by
        rw [ballDirichletEnergy_def]
        calc ∫ x in ball (0 : 𝔼[N + 1]) t, cutoffG k (w x) * ‖∇ w x‖ ^ 2
            ≤ ∫ x in ball (0 : 𝔼[N + 1]) t, ‖∇ w x‖ ^ 2 :=
              setIntegral_mono_on (hgk_int k ht_pos.le (lt_of_le_of_lt ht.2 hr₂))
                (hint_r₂.mono_set (ball_subset_ball ht.2)) measurableSet_ball
                fun x _ ↦ mul_le_of_le_one_left (sq_nonneg _) (cutoffG_bounds k _).2
          _ ≤ ∫ x in ball (0 : 𝔼[N + 1]) r₂, ‖∇ w x‖ ^ 2 :=
              setIntegral_mono_set hint_r₂ (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall (ball_subset_ball ht.2))
      exact mul_le_mul h1 h2
        (setIntegral_nonneg measurableSet_ball fun x _ ↦
          mul_nonneg (cutoffG_bounds k _).1 (sq_nonneg _))
        (div_nonneg zero_le_two (pow_nonneg hr₁.le N))
    exact tendsto_nhds_unique hlhs_lim
      (hrhs_lim.congr fun k ↦ (hS_diff k hr₁ hle hr₂).symm)
  -- Step 3: Differentiate `h(t) / t^3 = H(t) / t^{N+3}` on `Ioo 0 R₁`.
  have hD_cont : ContinuousOn (fun t : ℝ ↦ ballDirichletEnergy w 0 t) (Ioo 0 R₁) := by
    intro r hr
    let r₂ : ℝ := (r + R₁) / 2
    have hr₂ : r < r₂ := by dsimp [r₂]; linarith [hr.2]
    have hr₂R : r₂ < R₁ := by dsimp [r₂]; linarith [hr.2]
    have hbc := continuousOn_ball_integral_of_integrableOn (lt_trans hr.1 hr₂).le
      (hgrad_int (lt_trans hr.1 hr₂) hr₂R)
    exact (hbc.continuousAt (Icc_mem_nhds hr.1 hr₂)).continuousWithinAt
  have hh_hasDeriv : ∀ r ∈ Ioo 0 R₁,
      HasDerivAt h ((2 / r ^ N) * ballDirichletEnergy w 0 r) r := fun r hr ↦ by
    let r₁ : ℝ := r / 2
    let r₂ : ℝ := (r + R₁) / 2
    have hr₁_pos : 0 < r₁ := half_pos hr.1
    have hr₁r : r₁ < r := half_lt_self hr.1
    have hrr₂ : r < r₂ := by dsimp [r₂]; linarith [hr.2]
    have hr₂R : r₂ < R₁ := by dsimp [r₂]; linarith [hr.2]
    have hg_cont : ContinuousOn (fun t ↦ (2 / t ^ N) * ballDirichletEnergy w 0 t) (Icc r₁ r₂) :=
      (continuousOn_const.div (continuous_pow N).continuousOn
        fun t (ht : t ∈ Icc r₁ r₂) ↦ (pow_pos (lt_of_lt_of_le hr₁_pos ht.1) N).ne').mul
        (hD_cont.mono fun t ht ↦ ⟨lt_of_lt_of_le hr₁_pos ht.1, lt_of_le_of_lt ht.2 hr₂R⟩)
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Icc_subset_Icc le_rfl hrr₂.le)).intervalIntegrable_of_Icc hr₁r.le)
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr₁r, hrr₂⟩)
      (hg_cont.continuousAt (Icc_mem_nhds hr₁r hrr₂))
    refine (hftc.const_add (h r₁)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr₁r hrr₂] with t ht
    have heq := hh_diff hr₁_pos ht.1.le (lt_trans ht.2 hr₂R)
    linarith
  have hq_eq : EqOn (fun ρ : ℝ ↦ sphereHeightEnergy w 0 ρ / ρ ^ (N + 3))
      (fun ρ : ℝ ↦ h ρ / ρ ^ 3) (Ioo 0 R₁) := fun ρ _ ↦ by
    dsimp only [h]; rw [div_div, ← pow_add]
  refine (monotoneOn_of_deriv_nonneg (convex_Ioo 0 R₁) ?_ ?_ ?_).congr hq_eq.symm
  · refine ContinuousOn.div (fun ρ hρ ↦ (hh_hasDeriv ρ hρ).continuousAt.continuousWithinAt)
      (continuous_pow 3).continuousOn fun ρ hρ ↦ (pow_pos hρ.1 3).ne'
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    exact ((hh_hasDeriv ρ hρ).div (hasDerivAt_pow 3 ρ) (pow_pos hρ.1 3).ne').differentiableAt
      |>.differentiableWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    have hd := (hh_hasDeriv ρ hρ).div (hasDerivAt_pow 3 ρ) (pow_pos hρ.1 3).ne'
    change 0 ≤ deriv (h / fun x ↦ x ^ 3) ρ
    rw [hd.deriv]
    have hfr := hfreq ρ hρ
    rw [almgrenFrequency_def] at hfr
    have hH_pos : 0 < sphereHeightEnergy w 0 ρ := by
      have hH_nn : 0 ≤ sphereHeightEnergy w 0 ρ := sphereHeightEnergy_nonneg w 0 ρ
      rcases hH_nn.eq_or_lt with h0 | hpos
      · rw [← h0, div_zero] at hfr; linarith
      · exact hpos
    have h32 : (3 / 2 : ℝ) * sphereHeightEnergy w 0 ρ ≤ ρ * ballDirichletEnergy w 0 ρ :=
      (le_div_iff₀ hH_pos).mp hfr
    have hnum_nn : 0 ≤ (2 / ρ ^ N) * ballDirichletEnergy w 0 ρ * ρ ^ 3 -
        h ρ * (3 * ρ ^ 2) := by
      have hρN_pos : 0 < ρ ^ N := pow_pos hρ.1 N
      have hrew : (2 / ρ ^ N) * ballDirichletEnergy w 0 ρ * ρ ^ 3 - h ρ * (3 * ρ ^ 2) =
          (ρ ^ 2 / ρ ^ N) * (2 * (ρ * ballDirichletEnergy w 0 ρ) -
            3 * sphereHeightEnergy w 0 ρ) := by
        dsimp only [h]; field_simp [hρN_pos.ne']
      rw [hrew]
      exact mul_nonneg (div_nonneg (sq_nonneg _) hρN_pos.le) (by linarith)
    exact div_nonneg (by simpa using hnum_nn) (sq_nonneg _)

end HeightMonotonicity

end PaperLib.Analysis.PDE
