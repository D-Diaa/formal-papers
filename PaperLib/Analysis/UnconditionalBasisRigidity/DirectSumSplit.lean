module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.Fredholm.AnalyticResolvent
import PaperLib.Analysis.Fredholm.CalkinAlgebra
import PaperLib.Analysis.Normed.ComplexificationSpectrum
import PaperLib.Analysis.Spectral.HolomorphicProjection
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyFredholm
import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Edelstein–Wojtaszczyk Direct-Sum Splitting of Complemented Subspaces

This module proves the **Edelstein–Wojtaszczyk theorem** (1976, Theorem 3.5;
Lindenstrauss–Tzafriri I, Theorem 2.c.13) on complemented subspaces of direct sums of essentially
or totally incomparable Banach spaces over `ℝ` or `ℂ`:

1. **Fredholm resolvent and Riesz spectral splitting of essential idempotents**
   (`ContinuousLinearMap.exists_projection_commute_invertible_of_sq_sub_factor`): if `A : X →L[𝕜] X`
   satisfies `A - A * A = B ∘L C` where `id_X - S ∘L T` is Fredholm for all `T : X →L[𝕜] Y` and
   `S : Y →L[𝕜] X`, then an isolating circle `|λ - 1| = r` (`r ∈ (1/4, 3/4)`) avoids the spectrum
   of `A_ℂ`, and its conjugation-invariant Riesz projection yields an idempotent `Q : X →L[𝕜] X`
   commuting with `A` with `A` bijective on `Q.range` and `1 - A` bijective on `Q.ker`.
2. **Edelstein–Wojtaszczyk theorem under essential and total incomparability**
   (`Submodule.ClosedComplemented.exists_prod_equiv_of_isFredholm_id_sub_comp`,
   `Submodule.ClosedComplemented.exists_prod_equiv_of_no_embed`,
   `Submodule.ClosedComplemented.exists_prod_equiv_of_totallyIncomparable`,
   `ZeroAtInftyContinuousMap.exists_prod_equiv_of_closedComplemented_prod_lp`): every complemented
   closed subspace `W ≤ X × Y` splits as `W ≃L[𝕜] W₁ × W₂` with `W₁ ≤ X` and `W₂ ≤ Y` complemented.

## Main declarations

- `ContinuousLinearMap.exists_projection_commute_invertible_of_sq_sub_factor`
- `Submodule.ClosedComplemented.exists_prod_equiv_of_isFredholm_id_sub_comp`
- `Submodule.ClosedComplemented.exists_prod_equiv_of_no_embed`
- `Submodule.ClosedComplemented.exists_prod_equiv_of_totallyIncomparable`
- `ZeroAtInftyContinuousMap.exists_prod_equiv_of_closedComplemented_prod_lp`
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped BigOperators ENNReal Interval Real lp ZeroAtInfty

/-! ### Section 1: Spectral Splitting of Essential Idempotents
(`lem:ubr-fredholm-idempotent-lift`) -/

section SpectralIdempotentSplit

private lemma isFredholm_left_of_comm_comp {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {L R : X →L[𝕜] X} (hcomm : L.comp R = R.comp L) (hFred : (L.comp R).IsFredholm) :
    L.IsFredholm := by
  have hker_le : L.ker ≤ (R.comp L).ker := fun x hx ↦ by
    change R (L x) = 0; rw [show L x = 0 from hx, map_zero]
  have hker : FiniteDimensional 𝕜 L.ker := by
    have : FiniteDimensional 𝕜 (R.comp L).ker := (hcomm ▸ hFred).finite_ker
    exact Submodule.finiteDimensional_of_le hker_le
  let qmap : (X ⧸ (L.comp R).range) →ₗ[𝕜] (X ⧸ L.range) :=
    Submodule.mapQ (L.comp R).range L.range LinearMap.id (by rintro _ ⟨x, rfl⟩; exact ⟨R x, rfl⟩)
  have hcoker : FiniteDimensional 𝕜 (X ⧸ L.range) := by
    have : FiniteDimensional 𝕜 (X ⧸ (L.comp R).range) := hFred.finite_coker
    refine Module.Finite.of_surjective qmap fun y ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker L hker hcoker

private lemma exists_radius_sphere_subset_resolventSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hFred : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      (z • (1 : E →L[ℂ] E) - A).IsFredholm) :
    ∃ r : ℝ, 1 / 4 < r ∧ r < 3 / 4 ∧ Metric.sphere (1 : ℂ) r ⊆ _root_.resolventSet ℂ A := by
  let U : Set ℂ := ({(0 : ℂ), (1 : ℂ)})ᶜ
  have hU_open : IsOpen U := (Set.Finite.isClosed (by simp)).isOpen_compl
  have hU_conn : IsConnected U :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ)
      (Set.to_countable _)
  let T : ℂ → E →L[ℂ] E := fun z ↦ z • (1 : E →L[ℂ] E) - A
  have hDiff : DifferentiableOn ℂ T U :=
    ((differentiable_id.smul_const (1 : E →L[ℂ] E)).sub (differentiable_const A)).differentiableOn
  have hTFred : ∀ z ∈ U, (T z).IsFredholm := fun z hz ↦ by
    simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    exact hFred z hz.1 hz.2
  let z₀ : ℂ := ((‖A‖ + 2 : ℝ) : ℂ)
  have hz₀_norm : ‖z₀‖ = ‖A‖ + 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz₀U : z₀ ∈ U := by
    simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor <;> · intro h; have h1 := congrArg norm h
                      simp only [hz₀_norm, norm_zero, norm_one] at h1; linarith [norm_nonneg A]
  have hz₀_unit : IsUnit (T z₀) := by
    have h1le : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E)
    have hres : z₀ ∈ _root_.resolventSet ℂ A :=
      _root_.spectrum.mem_resolventSet_of_norm_lt_mul (by
        rw [hz₀_norm]; nlinarith [norm_nonneg A])
    rwa [_root_.resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one] at hres
  obtain ⟨_, _, _, hfin_comp, _⟩ :=
    (PaperLib.ContinuousLinearMap.analytic_fredholm_dichotomy hU_open hU_conn hDiff
      hTFred).resolve_left fun h ↦ h z₀ hz₀U (ContinuousLinearMap.isUnit_iff_bijective.mp hz₀_unit)
  let K : Set ℂ := Metric.closedBall (1 : ℂ) (3 / 4) \ Metric.ball (1 : ℂ) (1 / 4)
  have hKU : K ⊆ U := fun z ⟨hcb, hnb⟩ ↦ by
    simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun hz0 ↦ ?_, fun hz1 ↦ hnb (by rw [hz1]; exact Metric.mem_ball_self (by norm_num))⟩
    subst hz0; have hd := Metric.mem_closedBall.mp hcb
    simp only [dist_zero_left, norm_one] at hd; linarith
  have hrads_fin : ((fun z : ℂ ↦ dist z 1) ''
      (PaperLib.ContinuousLinearMap.fredholmSingularSet U T ∩ K)).Finite :=
    (hfin_comp K ((isCompact_closedBall _ _).diff Metric.isOpen_ball) hKU).image _
  obtain ⟨r, hrIoo, hr_not⟩ := ((Ioo_infinite (by norm_num : (1 / 4 : ℝ) < 3 / 4)).sdiff
    hrads_fin).nonempty
  refine ⟨r, hrIoo.1, hrIoo.2, fun z hz ↦ ?_⟩
  have hzK : z ∈ K := ⟨Metric.mem_closedBall.mpr ((Metric.mem_sphere.mp hz).trans_le hrIoo.2.le),
    fun hb ↦ not_lt_of_ge hrIoo.1.le
      ((Metric.mem_sphere.mp hz).symm.trans_lt (Metric.mem_ball.mp hb))⟩
  rw [_root_.resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr <| by
    by_contra hnbij; exact hr_not ⟨z, ⟨⟨hKU hzK, hnbij⟩, hzK⟩, Metric.mem_sphere.mp hz⟩

/-- Complex circle Riesz splitting along `|z - 1| = r` (`0 < r < 1`):
`Q := circleRieszProjection A 1 r` satisfies `Q * Q = Q`, `Q * A = A * Q`,
`0 ∉ spectrum ℂ (A|_{range Q})`, and `1 ∉ spectrum ℂ (A|_{ker Q})`. -/
private lemma complex_circle_splitting {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 1)
    (hres : Metric.sphere (1 : ℂ) r ⊆ _root_.resolventSet ℂ A) :
    let Q := ContinuousLinearMap.circleRieszProjection A 1 r
    Q * Q = Q ∧ Q * A = A * Q ∧
      (∀ (hQ : ∀ x ∈ Q.range, A x ∈ Q.range),
        IsUnit ((A.comp Q.range.subtypeL).codRestrict Q.range fun x ↦ hQ x x.2)) ∧
      (∀ (hK : ∀ x ∈ Q.ker, (1 - A) x ∈ Q.ker),
        IsUnit (((1 - A).comp Q.ker.subtypeL).codRestrict Q.ker fun x ↦ hK x x.2)) := by
  let Q := ContinuousLinearMap.circleRieszProjection A 1 r
  have hQ_idem : Q * Q = Q := ContinuousLinearMap.circleRieszProjection_mul_self hr0 hres
  have hQ_comm : Q * A = A * Q := ContinuousLinearMap.circleRieszProjection_mul_comm hr0 hres
  have hC : (A.toLinearMap.toPMap ⊤).IsSpectralCycle
      (_root_.spectrum ℂ A ∩ Metric.ball (1 : ℂ) r) (TauCeti.Contour.circleCycle 1 r) := by
    have hcl : Metric.closedBall (1 : ℂ) r ∩ _root_.spectrum ℂ A =
        _root_.spectrum ℂ A ∩ Metric.ball (1 : ℂ) r := by
      ext z; refine ⟨fun ⟨hcb, hsp⟩ ↦ ⟨hsp, Metric.mem_ball.mpr
        (lt_of_le_of_ne (Metric.mem_closedBall.mp hcb) fun heq ↦
          (_root_.spectrum.mem_iff.mp hsp) (hres (Metric.mem_sphere.mpr heq)))⟩,
        fun ⟨hsp, hb⟩ ↦ ⟨Metric.ball_subset_closedBall hb, hsp⟩⟩
    have hspec_closed : IsClosed (_root_.spectrum ℂ A) := _root_.spectrum.isClosed A
    have hsdiff : _root_.spectrum ℂ A \ (_root_.spectrum ℂ A ∩ Metric.ball (1 : ℂ) r) =
        _root_.spectrum ℂ A ∩ (Metric.ball (1 : ℂ) r)ᶜ := by ext z; simp [and_comm]
    refine ⟨?_, ?_, hcl ▸ (isCompact_closedBall (1 : ℂ) r).inter_right hspec_closed, ?_,
      fun w hw ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (Metric.mem_ball.mp hw.2), fun w hw ↦ ?_⟩
    · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hr0]
      exact fun z hz ↦ (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ _).mpr (hres hz)
    · rw [ContinuousLinearMap.spectrum_toPMap_top]; exact inter_subset_left
    · rw [ContinuousLinearMap.spectrum_toPMap_top, hsdiff]
      exact hspec_closed.inter Metric.isOpen_ball.isClosed_compl
    · rw [ContinuousLinearMap.spectrum_toPMap_top] at hw
      have hnot : w ∉ Metric.closedBall (1 : ℂ) r := fun hcb ↦ hw.2 (hcl ▸ ⟨hcb, hw.1⟩)
      exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr0.le
        (not_le.mp (by simpa [Metric.mem_closedBall] using hnot))
  have hQ_eq : Q = (A.toLinearMap.toPMap ⊤).rieszProjection (TauCeti.Contour.circleCycle 1 r) :=
    ContinuousLinearMap.circleRieszProjection_eq_rieszProjection hr0.le hres
  refine ⟨hQ_idem, hQ_comm, fun hQ ↦ ?_, fun hK ↦ ?_⟩
  · let P := (A.toLinearMap.toPMap ⊤).rieszProjection (TauCeti.Contour.circleCycle 1 r)
    have hQP_range : Q.range = P.range :=
      congrArg LinearMap.range (congrArg ContinuousLinearMap.toLinearMap hQ_eq)
    have hP_inv : ∀ x ∈ P.range, A x ∈ P.range := hQP_range ▸ hQ
    have hAM_eq : LinearPMap.spectralPartOnRange hC =
        (A.comp P.range.subtypeL).codRestrict P.range fun x ↦ hP_inv x x.2 :=
      ContinuousLinearMap.ext fun x ↦ Subtype.ext (LinearPMap.coe_spectralPartOnRange_apply hC x)
    have h0_not : (0 : ℂ) ∉ _root_.spectrum ℂ (LinearPMap.spectralPartOnRange hC) := by
      rw [LinearPMap.spectrum_spectralPartOnRange hC]; intro ⟨_, hb⟩
      have hd := Metric.mem_ball.mp hb; simp only [dist_zero_left, norm_one] at hd; linarith
    have hu0 : IsUnit (algebraMap ℂ _ (0 : ℂ) - LinearPMap.spectralPartOnRange hC) :=
      not_not.mp (_root_.spectrum.mem_iff.not.mp h0_not)
    rw [map_zero, zero_sub, hAM_eq] at hu0
    have hu : IsUnit ((A.comp P.range.subtypeL).codRestrict P.range fun x ↦ hP_inv x x.2) := by
      simpa only [neg_neg] using hu0.neg
    have htr : ∀ (M₁ M₂ : Submodule ℂ E) (hM : M₁ = M₂)
        (h₁ : ∀ x ∈ M₁, A x ∈ M₁) (h₂ : ∀ x ∈ M₂, A x ∈ M₂),
        IsUnit ((A.comp M₂.subtypeL).codRestrict M₂ fun x ↦ h₂ x x.2) →
        IsUnit ((A.comp M₁.subtypeL).codRestrict M₁ fun x ↦ h₁ x x.2) := by
      rintro M₁ _ rfl _ _ hu'; exact hu'
    exact htr Q.range P.range hQP_range hQ hP_inv hu
  · let P := (A.toLinearMap.toPMap ⊤).rieszProjection (TauCeti.Contour.circleCycle 1 r)
    let N := LinearMap.ker P.toLinearMap
    have hQP_ker : Q.ker = N :=
      congrArg LinearMap.ker (congrArg ContinuousLinearMap.toLinearMap hQ_eq)
    have hN_inv : ∀ x ∈ N, A x ∈ N := fun x hx ↦
      (LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet).apply_mem
        ⟨x, Submodule.mem_top⟩ hx
    let AN : N →L[ℂ] N := (A.comp N.subtypeL).codRestrict N fun x ↦ hN_inv x x.2
    have hpmap : AN.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
      refine LinearPMap.ext (by ext x; rw [LinearMap.toPMap_domain,
        LinearPMap.mem_spectralPartOnKer_domain]; simp) fun x _ hg ↦ Subtype.ext ?_
      exact (LinearPMap.coe_spectralPartOnKer_apply hC.isIn_resolventSet ⟨x, hg⟩).symm
    have h1_not : (1 : ℂ) ∉ _root_.spectrum ℂ AN := by
      rw [← ContinuousLinearMap.spectrum_toPMap_top AN, hpmap,
        LinearPMap.spectrum_spectralPartOnKer hC, ContinuousLinearMap.spectrum_toPMap_top]
      exact fun ⟨h1A, hnot⟩ ↦ hnot ⟨h1A, Metric.mem_ball_self hr0⟩
    have hu : IsUnit (algebraMap ℂ (N →L[ℂ] N) (1 : ℂ) - AN) :=
      not_not.mp (_root_.spectrum.mem_iff.not.mp h1_not)
    have hsub_eq : algebraMap ℂ (N →L[ℂ] N) (1 : ℂ) - AN =
        ((1 - A).comp N.subtypeL).codRestrict N (fun x ↦ N.sub_mem x.2 (hN_inv x x.2)) := by
      ext x; rw [map_one]; change ((1 - AN) x : E) = (1 - A) (x : E)
      rw [sub_apply, one_apply_eq_self, sub_apply, one_apply_eq_self, Submodule.coe_sub]; rfl
    rw [hsub_eq] at hu
    have htr : ∀ (K₁ K₂ : Submodule ℂ E) (hKeq : K₁ = K₂)
        (h₁ : ∀ x ∈ K₁, (1 - A) x ∈ K₁) (h₂ : ∀ x ∈ K₂, (1 - A) x ∈ K₂),
        IsUnit (((1 - A).comp K₂.subtypeL).codRestrict K₂ fun x ↦ h₂ x x.2) →
        IsUnit (((1 - A).comp K₁.subtypeL).codRestrict K₁ fun x ↦ h₁ x x.2) := by
      rintro K₁ _ rfl _ _ hu'; exact hu'
    exact htr Q.ker N hQP_ker hK (fun x hx ↦ N.sub_mem hx (hN_inv x hx)) hu

/-- Real-reflection conjugation invariance of `circleRieszProjection A.complexify 1 r`. -/
private lemma exists_real_projection_of_circle_complexify {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A : X →L[ℝ] X) {r : ℝ} (hr0 : 0 < r)
    (hres : Metric.sphere (1 : ℂ) r ⊆ _root_.resolventSet ℂ A.complexify) :
    ∃ Q : X →L[ℝ] X, Q.complexify = ContinuousLinearMap.circleRieszProjection A.complexify 1 r := by
  open TauCeti TauCeti.Complexification in
  let Ac := A.complexify
  let P₁ := ContinuousLinearMap.circleRieszProjection Ac 1 r
  let Q : X →L[ℝ] X :=
    (reCLM X).comp ((P₁.restrictScalars ℝ).comp (ofRealLI X).toContinuousLinearMap)
  refine ⟨Q, ?_⟩
  have him0 : ∀ x : X, (P₁ (ofReal x)).im = 0 := fun x ↦ by
    have hcont : ContinuousOn (fun z : ℂ ↦ _root_.resolvent Ac z) (Metric.sphere (1 : ℂ) r) := by
      intro z hz
      have hu : IsUnit (algebraMap ℂ _ z - Ac) := hres hz
      have hca : ContinuousAt Ring.inverse (algebraMap ℂ _ z - Ac) := by
        simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hu.unit
      exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) hca
        (((algebraMapCLM ℂ (Complexification X →L[ℂ] Complexification X)).continuous.sub
          continuous_const).continuousWithinAt)
    have hP₁x : P₁ (ofReal x) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ z in C((1 : ℂ), r), _root_.resolvent Ac z (ofReal x) := by
      dsimp only [P₁]
      rw [ContinuousLinearMap.circleRieszProjection_def, smul_apply,
        ← TauCeti.Contour.Cycle.integral_circleCycle, ← TauCeti.Contour.Cycle.integral_circleCycle]
      exact congrArg _ (TauCeti.Contour.Cycle.integral_comp_comm
        (fun _ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support
          (by simpa [abs_of_pos hr0] using hcont) hγ)
        (ContinuousLinearMap.apply ℂ (Complexification X) (ofReal x))).symm
    have hconj_res : ∀ z ∈ Metric.sphere (1 : ℂ) r,
        conj X (_root_.resolvent Ac z (ofReal x)) =
          _root_.resolvent Ac (starRingEnd ℂ z) (ofReal x) := fun z hz ↦ by
      have hz_bar : starRingEnd ℂ z ∈ Metric.sphere (1 : ℂ) r := by
        rw [Metric.mem_sphere, dist_eq_norm] at hz ⊢
        rwa [show starRingEnd ℂ z - 1 = starRingEnd ℂ (z - 1) by simp, Complex.norm_conj]
      have hu : IsUnit (algebraMap ℂ _ z - Ac) := hres hz
      have hu_bar : IsUnit (algebraMap ℂ _ (starRingEnd ℂ z) - Ac) := hres hz_bar
      apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu_bar).injective
      have hmul : ∀ {w : ℂ} (hw : IsUnit (algebraMap ℂ _ w - Ac)),
          (algebraMap ℂ _ w - Ac) (_root_.resolvent Ac w (ofReal x)) = ofReal x := fun hw ↦ by
        rw [_root_.spectrum.resolvent_eq hw]
        simpa only [IsUnit.unit_spec, mul_apply_eq_comp, one_apply_eq_self] using
          DFunLike.congr_fun hw.unit.mul_inv (ofReal x)
      have hcomm : (algebraMap ℂ _ (starRingEnd ℂ z) - Ac)
          (conj X (_root_.resolvent Ac z (ofReal x))) =
          conj X ((algebraMap ℂ _ z - Ac) (_root_.resolvent Ac z (ofReal x))) := by
        simp [Algebra.algebraMap_eq_smul_one, Ac, conj_complexify]
      rw [hmul hu_bar, hcomm, hmul hu, Complexification.conj_ofReal]
    let J : Complexification X →L[ℝ] Complexification X :=
      { toLinearMap :=
          { toFun := conj X, map_add' := map_add (conj X)
            map_smul' := fun c w ↦ by
              change conj X ((c : ℂ) • w) = (c : ℂ) • conj X w
              rw [(conj X).map_smulₛₗ, Complex.conj_ofReal] }
        cont := by simpa only [coe_conjCLE] using (conjCLE X).continuous }
    let g : ℝ → Complexification X := fun θ ↦
      deriv (circleMap (1 : ℂ) r) θ • _root_.resolvent Ac (circleMap (1 : ℂ) r θ) (ofReal x)
    have hg_cont : Continuous g := by
      have hd : Continuous (deriv (circleMap (1 : ℂ) r)) := by
        rw [funext (deriv_circleMap _ _)]; fun_prop
      exact hd.smul ((ContinuousLinearMap.apply ℂ _ (ofReal x)).continuous.comp
        (hcont.comp_continuous (continuous_circleMap _ _) fun θ ↦ by simp [abs_of_pos hr0]))
    have hJg : ∀ θ : ℝ, J (g θ) = -g (2 * Real.pi - θ) := fun θ ↦ by
      have hcm0 : starRingEnd ℂ (circleMap (0 : ℂ) r θ) =
          circleMap (0 : ℂ) r (2 * Real.pi - θ) := by
        simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
          Complex.conj_I, mul_neg]
        congr 1; rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
          show Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 by
            simpa [mul_assoc] using Complex.exp_two_pi_mul_I, one_div, Complex.exp_neg]
      have hcm : starRingEnd ℂ (circleMap (1 : ℂ) r θ) =
          circleMap (1 : ℂ) r (2 * Real.pi - θ) := by
        simpa only [circleMap, zero_add, map_add, map_one] using congrArg (1 + ·) hcm0
      have hder : starRingEnd ℂ (deriv (circleMap (1 : ℂ) r) θ) =
          -deriv (circleMap (1 : ℂ) r) (2 * Real.pi - θ) := by
        rw [deriv_circleMap, deriv_circleMap, map_mul, Complex.conj_I, mul_neg, hcm0]
      change conj X (deriv (circleMap (1 : ℂ) r) θ •
          _root_.resolvent Ac (circleMap (1 : ℂ) r θ) (ofReal x)) = -g (2 * Real.pi - θ)
      rw [(conj X).map_smulₛₗ, hder, hconj_res _ (by simp [abs_of_pos hr0]), hcm, neg_smul]
    have hJ_cint : conj X (∮ z in C((1 : ℂ), r), _root_.resolvent Ac z (ofReal x)) =
        -(∮ z in C((1 : ℂ), r), _root_.resolvent Ac z (ofReal x)) := by
      change J (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) = -(∫ θ in (0 : ℝ)..2 * Real.pi, g θ)
      rw [(J.intervalIntegral_comp_comm (hg_cont.intervalIntegrable _ _)).symm,
        show (fun θ ↦ J (g θ)) = fun θ ↦ -g (2 * Real.pi - θ) from funext hJg,
        intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left g (2 * Real.pi),
        sub_self, sub_zero]
    have hJ_P₁ : conj X (P₁ (ofReal x)) = P₁ (ofReal x) := by
      rw [hP₁x, (conj X).map_smulₛₗ, hJ_cint]
      have hc : starRingEnd ℂ ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) =
          -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
        rw [map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          mul_neg, inv_neg]
      rw [hc, neg_smul, smul_neg, neg_neg]
    have him_eq : -(P₁ (ofReal x)).im = (P₁ (ofReal x)).im := by
      simpa using congrArg Complexification.im hJ_P₁
    have h2 : (2 : ℝ) • (P₁ (ofReal x)).im = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr him_eq.symm
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hQ_ofReal : ∀ x : X, P₁ (ofReal x) = ofReal (Q x) := fun x ↦ by
    apply Complexification.ext <;> simp [Q, him0 x]
  ext z <;> · conv_rhs => rw [show z = ofReal z.re + Complex.I • ofReal z.im by
                apply Complexification.ext <;> simp]
              rw [map_add, map_smul, hQ_ofReal, hQ_ofReal]; simp

private lemma isClosed_range_of_idem {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (P : E →L[𝕜] E) (hP : P * P = P) :
    IsClosed (P.range : Set E) := by
  have heq : (P.range : Set E) = {x : E | P x = x} := by
    ext x; refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun hP y, fun hx ↦ ⟨x, hx⟩⟩
  exact heq ▸ isClosed_eq P.continuous continuous_id

private lemma isFredholm_complexify {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : X →L[ℝ] X} (hT : T.IsFredholm) : T.complexify.IsFredholm := by
  rw [TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one] at hT ⊢
  obtain ⟨S, hST, hTS⟩ := hT
  have h1c : (1 : X →L[ℝ] X).complexify = 1 := ContinuousLinearMap.complexify_id
  refine ⟨S.complexify, ?_, ?_⟩
  · have h1 := hST.complexify
    rwa [ContinuousLinearMap.complexify_sub, ContinuousLinearMap.complexify_comp, h1c] at h1
  · have h2 := hTS.complexify
    rwa [ContinuousLinearMap.complexify_sub, ContinuousLinearMap.complexify_comp, h1c] at h2

private lemma bijective_restrict_of_complexify {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X →L[ℝ] X} {M : Submodule ℝ X}
    {Mc : Submodule ℂ (TauCeti.Complexification X)}
    (hof : ∀ x ∈ M, TauCeti.Complexification.ofReal x ∈ Mc)
    (hre : ∀ z ∈ Mc, z.re ∈ M)
    (hM : ∀ x ∈ M, T x ∈ M) (hMc : ∀ z ∈ Mc, T.complexify z ∈ Mc)
    (hbij : Bijective ((T.complexify.comp Mc.subtypeL).codRestrict Mc fun z ↦ hMc z z.2)) :
    Bijective ((T.comp M.subtypeL).codRestrict M fun x ↦ hM x x.2) := by
  open TauCeti TauCeti.Complexification in
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
  · have h1 : T x₁.1 = T x₂.1 := congrArg Subtype.val hx
    have heqc := hbij.1 (Subtype.ext (by
      change T.complexify (ofReal x₁.1) = T.complexify (ofReal x₂.1)
      rw [ContinuousLinearMap.complexify_ofReal, ContinuousLinearMap.complexify_ofReal, h1]) :
      ((T.complexify.comp Mc.subtypeL).codRestrict Mc _ ⟨ofReal x₁.1, hof x₁.1 x₁.2⟩) =
      ((T.complexify.comp Mc.subtypeL).codRestrict Mc _ ⟨ofReal x₂.1, hof x₂.1 x₂.2⟩))
    exact Subtype.ext (by simpa using congrArg Complexification.re (congrArg Subtype.val heqc))
  · obtain ⟨z, hz⟩ := hbij.2 ⟨ofReal y.1, hof y.1 y.2⟩
    refine ⟨⟨z.1.re, hre z.1 z.2⟩, Subtype.ext ?_⟩
    have hz' : T.complexify z.1 = ofReal y.1 := congrArg Subtype.val hz
    change T z.1.re = y.1
    simpa using congrArg Complexification.re hz'

private lemma exists_projection_real_of_sq_sub_factor {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X →L[ℝ] X} {B : Y →L[ℝ] X} {C : X →L[ℝ] Y}
    (hABC : A - A * A = B.comp C)
    (hFred : ∀ (S : Y →L[ℝ] X) (T : X →L[ℝ] Y),
      (ContinuousLinearMap.id ℝ X - S.comp T).IsFredholm) :
    ∃ Q : X →L[ℝ] X, Q * Q = Q ∧ Q * A = A * Q ∧
      (∀ (hQ : ∀ x ∈ Q.range, A x ∈ Q.range),
        Bijective ((A.comp Q.range.subtypeL).codRestrict Q.range fun x ↦ hQ x x.2)) ∧
      (∀ (hK : ∀ x ∈ Q.ker, (1 - A) x ∈ Q.ker),
        Bijective (((1 - A).comp Q.ker.subtypeL).codRestrict Q.ker fun x ↦ hK x x.2)) := by
  open TauCeti TauCeti.Complexification in
  have h1c : (1 : X →L[ℝ] X).complexify = 1 := ContinuousLinearMap.complexify_id
  have hAc_fred : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      (z • (1 : Complexification X →L[ℂ] Complexification X) - A.complexify).IsFredholm := by
    intro z hz0 hz1
    by_cases hzim : z.im = 0
    · let r₀ : ℝ := z.re
      have hz_eq : z = (r₀ : ℂ) := by apply Complex.ext <;> simp [r₀, hzim]
      have hr0 : r₀ ≠ 0 := fun h ↦ hz0 (by rw [hz_eq, h]; simp)
      have hr1 : 1 - r₀ ≠ 0 := fun h ↦ hz1 (by
        rw [hz_eq, show r₀ = 1 by linarith]; simp)
      let μ : ℝ := r₀ * (1 - r₀)
      have hμ : μ ≠ 0 := mul_ne_zero hr0 hr1
      let L : X →L[ℝ] X := r₀ • 1 - A
      let R : X →L[ℝ] X := μ⁻¹ • ((1 - r₀) • 1 - A)
      have hcomm : L.comp R = R.comp L := by
        ext x; simp only [ContinuousLinearMap.comp_apply, L, R, sub_apply, smul_apply,
          one_apply_eq_self, map_sub, map_smul]; module
      have hprod : L.comp R = ContinuousLinearMap.id ℝ X - (μ⁻¹ • B).comp C := by
        have hpoly : (r₀ • (1 : X →L[ℝ] X) - A) * ((1 - r₀) • 1 - A) = μ • 1 - (A - A * A) := by
          ext x; simp only [sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
            map_sub, map_smul, μ]; module
        change L * R = 1 - (μ⁻¹ • B).comp C; dsimp [L, R]
        rw [mul_smul_comm, hpoly, hABC, smul_sub, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      have hLc : L.complexify = z • 1 - A.complexify := by
        dsimp [L]; rw [hz_eq, ContinuousLinearMap.complexify_sub,
          ContinuousLinearMap.complexify_smul, h1c]
      exact hLc ▸ isFredholm_complexify
        (isFredholm_left_of_comm_comp hcomm (hprod ▸ hFred (μ⁻¹ • B) C))
    · let a : ℝ := z.re; let b : ℝ := z.im
      let p₁ : ℝ := a ^ 2 + b ^ 2; let p₂ : ℝ := (1 - a) ^ 2 + b ^ 2
      let c₀ : ℝ := p₁ * p₂
      have hc₀ : 0 < c₀ := mul_pos (by dsimp [p₁]; positivity) (by dsimp [p₂]; positivity)
      let D : X →L[ℝ] X := A - A * A
      let q₁ : X →L[ℝ] X := p₁ • 1 - (2 * a) • A + A * A
      let q₂ : X →L[ℝ] X := p₂ • 1 - (2 * (1 - a)) • A + A * A
      let Rq : X →L[ℝ] X := c₀⁻¹ • q₂
      have hcomm : q₁.comp Rq = Rq.comp q₁ := by
        ext x; simp only [ContinuousLinearMap.comp_apply, Rq, q₁, q₂, add_apply, sub_apply,
          smul_apply, one_apply_eq_self, mul_apply_eq_comp, map_add, map_sub, map_smul]; module
      let γ : ℝ := 2 * (a * (1 - a) + b ^ 2)
      have hqprod : q₁ * q₂ = c₀ • 1 - γ • D + D * D := by
        dsimp [q₁, q₂, D, c₀, γ, p₁, p₂]; ext x
        simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
          map_add, map_sub, map_smul]; module
      let S : Y →L[ℝ] X := c₀⁻¹ • (γ • B - B.comp (C.comp B))
      have hprod : q₁.comp Rq = ContinuousLinearMap.id ℝ X - S.comp C := by
        change q₁ * (c₀⁻¹ • q₂) = 1 - S.comp C; rw [mul_smul_comm, hqprod]
        have hSC : S.comp C = c₀⁻¹ • (γ • D - D * D) := by
          ext x
          have hDx : B (C x) = D x := DFunLike.congr_fun hABC.symm x
          have hDDx : B (C (D x)) = (D * D) x := DFunLike.congr_fun hABC.symm (D x)
          simp only [S, ContinuousLinearMap.comp_apply, smul_apply, sub_apply, hDx, hDDx]
        rw [hSC]; ext x; simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
        rw [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hc₀.ne', one_smul]; module
      have hq₁c_fred : q₁.complexify.IsFredholm :=
        isFredholm_complexify (isFredholm_left_of_comm_comp hcomm (hprod ▸ hFred S C))
      let Lz : Complexification X →L[ℂ] Complexification X := z • 1 - A.complexify
      let Rz : Complexification X →L[ℂ] Complexification X := starRingEnd ℂ z • 1 - A.complexify
      have hLR_comm : Lz.comp Rz = Rz.comp Lz := by
        change Lz * Rz = Rz * Lz; dsimp [Lz, Rz]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_sub, smul_smul, mul_comm (starRingEnd ℂ z) z]; abel
      have hLR_eq : Lz.comp Rz = q₁.complexify := by
        have hzp : starRingEnd ℂ z * z = (p₁ : ℂ) := by
          apply Complex.ext <;> simp [p₁, a, b, pow_two]; ring
        have hzs : z + starRingEnd ℂ z = ((2 * a : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [a]; ring
        change Lz * Rz = q₁.complexify; dsimp [Lz, Rz, q₁]
        rw [ContinuousLinearMap.complexify_add, ContinuousLinearMap.complexify_sub,
          ContinuousLinearMap.complexify_smul, ContinuousLinearMap.complexify_smul, h1c,
          show (A * A).complexify = A.complexify * A.complexify from
            ContinuousLinearMap.complexify_comp A A]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_sub, smul_smul, hzp, ← hzs, add_smul]; abel
      exact isFredholm_left_of_comm_comp hLR_comm (hLR_eq.symm ▸ hq₁c_fred)
  obtain ⟨r, hr1, hr2, hres⟩ := exists_radius_sphere_subset_resolventSet A.complexify hAc_fred
  have hr0 : 0 < r := by linarith
  obtain ⟨Q, hQc⟩ := exists_real_projection_of_circle_complexify A hr0 hres
  obtain ⟨hP_idem, hP_comm, hP_range, hP_ker⟩ :=
    complex_circle_splitting A.complexify hr0 (by linarith) hres
  rw [← hQc] at hP_idem hP_comm hP_range hP_ker
  have hQ_idem : Q * Q = Q := (ContinuousLinearMap.complexifyₗᵢ X X).injective <| by
    rw [ContinuousLinearMap.complexifyₗᵢ_apply, ContinuousLinearMap.complexifyₗᵢ_apply]
    change (Q.comp Q).complexify = Q.complexify
    exact (ContinuousLinearMap.complexify_comp Q Q).trans hP_idem
  have hQ_comm : Q * A = A * Q := (ContinuousLinearMap.complexifyₗᵢ X X).injective <| by
    rw [ContinuousLinearMap.complexifyₗᵢ_apply, ContinuousLinearMap.complexifyₗᵢ_apply]
    change (Q.comp A).complexify = (A.comp Q).complexify
    exact ((ContinuousLinearMap.complexify_comp Q A).trans hP_comm).trans
      (ContinuousLinearMap.complexify_comp A Q).symm
  have : CompleteSpace Q.complexify.range :=
    (isClosed_range_of_idem Q.complexify hP_idem).completeSpace_coe
  have : CompleteSpace Q.complexify.ker := Q.complexify.isClosed_ker.completeSpace_coe
  refine ⟨Q, hQ_idem, hQ_comm, fun hQ ↦ ?_, fun hK ↦ ?_⟩
  · have hQc_inv : ∀ z ∈ Q.complexify.range, A.complexify z ∈ Q.complexify.range := by
      rintro _ ⟨w, rfl⟩; exact ⟨A.complexify w, DFunLike.congr_fun hP_comm w⟩
    have hofQ : ∀ x ∈ Q.range, ofReal x ∈ Q.complexify.range := by
      rintro x ⟨u, hu⟩
      refine ⟨ofReal u, ?_⟩
      change Q.complexify (ofReal u) = ofReal x
      rw [ContinuousLinearMap.complexify_ofReal, show Q u = x from hu]
    have hreQ : ∀ z ∈ Q.complexify.range, z.re ∈ Q.range := by
      rintro z ⟨w, hw⟩; exact ⟨w.re, by simpa using congrArg Complexification.re hw⟩
    exact bijective_restrict_of_complexify hofQ hreQ hQ hQc_inv
      (ContinuousLinearMap.isUnit_iff_bijective.mp (hP_range hQc_inv))
  · have hKc_inv : ∀ z ∈ Q.complexify.ker, (1 - A.complexify) z ∈ Q.complexify.ker := fun z hz ↦ by
      change Q.complexify ((1 - A.complexify) z) = 0
      rw [sub_apply, one_apply_eq_self, map_sub, show Q.complexify z = 0 from hz,
        ← mul_apply_eq_comp, hP_comm, mul_apply_eq_comp, show Q.complexify z = 0 from hz,
        map_zero, sub_self]
    have hsub : ((1 : X →L[ℝ] X) - A).complexify = 1 - A.complexify := by
      rw [ContinuousLinearMap.complexify_sub, h1c]
    have hKc_inv' : ∀ z ∈ Q.complexify.ker, ((1 : X →L[ℝ] X) - A).complexify z ∈ Q.complexify.ker :=
      fun z hz ↦ hsub.symm ▸ hKc_inv z hz
    have hbij_c : Bijective ((((1 : X →L[ℝ] X) - A).complexify.comp
        Q.complexify.ker.subtypeL).codRestrict Q.complexify.ker fun z ↦ hKc_inv' z z.2) := by
      have hfun : ((((1 : X →L[ℝ] X) - A).complexify.comp Q.complexify.ker.subtypeL).codRestrict
          Q.complexify.ker fun z ↦ hKc_inv' z z.2 : Q.complexify.ker → Q.complexify.ker) =
          (((1 - A.complexify).comp Q.complexify.ker.subtypeL).codRestrict
          Q.complexify.ker fun z ↦ hKc_inv z z.2) := by
        funext z; apply Subtype.ext
        change ((1 : X →L[ℝ] X) - A).complexify z.1 = (1 - A.complexify) z.1
        rw [hsub]
      rw [hfun]
      exact ContinuousLinearMap.isUnit_iff_bijective.mp (hP_ker hKc_inv)
    have hofK : ∀ x ∈ Q.ker, ofReal x ∈ Q.complexify.ker := fun x hx ↦ by
      change Q.complexify (ofReal x) = 0
      rw [ContinuousLinearMap.complexify_ofReal, show Q x = 0 from hx]; simp
    have hreK : ∀ z ∈ Q.complexify.ker, z.re ∈ Q.ker := fun z hz ↦ by
      change Q z.re = 0
      have hre := congrArg Complexification.re (show Q.complexify z = 0 from hz)
      rwa [ContinuousLinearMap.complexify_apply_re, Complexification.zero_re] at hre
    exact bijective_restrict_of_complexify hofK hreK hK hKc_inv' hbij_c

private lemma exists_projection_complex_of_sq_sub_factor {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A : X →L[ℂ] X} {B : Y →L[ℂ] X} {C : X →L[ℂ] Y}
    (hABC : A - A * A = B.comp C)
    (hFred : ∀ (S : Y →L[ℂ] X) (T : X →L[ℂ] Y),
      (ContinuousLinearMap.id ℂ X - S.comp T).IsFredholm) :
    ∃ Q : X →L[ℂ] X, Q * Q = Q ∧ Q * A = A * Q ∧
      (∀ (hQ : ∀ x ∈ Q.range, A x ∈ Q.range),
        Bijective ((A.comp Q.range.subtypeL).codRestrict Q.range fun x ↦ hQ x x.2)) ∧
      (∀ (hK : ∀ x ∈ Q.ker, (1 - A) x ∈ Q.ker),
        Bijective (((1 - A).comp Q.ker.subtypeL).codRestrict Q.ker fun x ↦ hK x x.2)) := by
  have hA_fred : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → (z • (1 : X →L[ℂ] X) - A).IsFredholm := fun z hz0 hz1 ↦ by
    let μ : ℂ := z * (1 - z)
    have hμ : μ ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hz1.symm)
    let L : X →L[ℂ] X := z • 1 - A; let R : X →L[ℂ] X := μ⁻¹ • ((1 - z) • 1 - A)
    have hcomm : L.comp R = R.comp L := by
      ext x; simp only [ContinuousLinearMap.comp_apply, L, R, sub_apply, smul_apply,
        one_apply_eq_self, map_sub, map_smul]; module
    have hprod : L.comp R = ContinuousLinearMap.id ℂ X - (μ⁻¹ • B).comp C := by
      have hpoly : (z • (1 : X →L[ℂ] X) - A) * ((1 - z) • 1 - A) = μ • 1 - (A - A * A) := by
        ext x; simp only [sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
          map_sub, map_smul, μ]; module
      change L * R = 1 - (μ⁻¹ • B).comp C; dsimp [L, R]
      rw [mul_smul_comm, hpoly, hABC, smul_sub, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    exact isFredholm_left_of_comm_comp hcomm (hprod ▸ hFred (μ⁻¹ • B) C)
  obtain ⟨r, hr1, hr2, hres⟩ := exists_radius_sphere_subset_resolventSet A hA_fred
  obtain ⟨hQ_idem, hQ_comm, hQ_range, hQ_ker⟩ :=
    complex_circle_splitting A (by linarith) (by linarith) hres
  let Q := ContinuousLinearMap.circleRieszProjection A 1 r
  have : CompleteSpace Q.range := (isClosed_range_of_idem Q hQ_idem).completeSpace_coe
  have : CompleteSpace Q.ker := Q.isClosed_ker.completeSpace_coe
  exact ⟨Q, hQ_idem, hQ_comm,
    fun hQ ↦ ContinuousLinearMap.isUnit_iff_bijective.mp (hQ_range hQ),
    fun hK ↦ ContinuousLinearMap.isUnit_iff_bijective.mp (hQ_ker hK)⟩

private lemma exists_projection_of_rclike_equiv {𝕜 𝔽 X Y : Type*} [RCLike 𝕜] [RCLike 𝔽]
    (σ : 𝕜 ≃+* 𝔽) (hnorm : ∀ c : 𝕜, ‖σ c‖ = ‖c‖)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hmodel : ∀ [NormedSpace 𝔽 X] [NormedSpace 𝔽 Y]
      {A' : X →L[𝔽] X} {B' : Y →L[𝔽] X} {C' : X →L[𝔽] Y},
      A' - A' * A' = B'.comp C' →
      (∀ (S' : Y →L[𝔽] X) (T' : X →L[𝔽] Y),
        (ContinuousLinearMap.id 𝔽 X - S'.comp T').IsFredholm) →
      ∃ Q' : X →L[𝔽] X, Q' * Q' = Q' ∧ Q' * A' = A' * Q' ∧
        (∀ (hQ' : ∀ x ∈ Q'.range, A' x ∈ Q'.range),
          Bijective ((A'.comp Q'.range.subtypeL).codRestrict Q'.range fun x ↦ hQ' x x.2)) ∧
        (∀ (hK' : ∀ x ∈ Q'.ker, (1 - A') x ∈ Q'.ker),
          Bijective (((1 - A').comp Q'.ker.subtypeL).codRestrict Q'.ker fun x ↦ hK' x x.2)))
    {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hABC : A - A * A = B.comp C)
    (hFred : ∀ (S : Y →L[𝕜] X) (T : X →L[𝕜] Y),
      (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm) :
    ∃ Q : X →L[𝕜] X, Q * Q = Q ∧ Q * A = A * Q ∧
      (∀ (hQ : ∀ x ∈ Q.range, A x ∈ Q.range),
        Bijective ((A.comp Q.range.subtypeL).codRestrict Q.range fun x ↦ hQ x x.2)) ∧
      (∀ (hK : ∀ x ∈ Q.ker, (1 - A) x ∈ Q.ker),
        Bijective (((1 - A).comp Q.ker.subtypeL).codRestrict Q.ker fun x ↦ hK x x.2)) := by
  have hnorm_symm : ∀ a : 𝔽, ‖σ.symm a‖ = ‖a‖ := fun a ↦ by
    simpa only [σ.apply_symm_apply] using (hnorm (σ.symm a)).symm
  let mX : Module 𝔽 X := Module.compHom X σ.symm.toRingHom
  let nX : NormedSpace 𝔽 X :=
    { norm_smul_le := fun a x ↦ by
        change ‖σ.symm a • x‖ ≤ ‖a‖ * ‖x‖; rw [norm_smul, hnorm_symm] }
  let mY : Module 𝔽 Y := Module.compHom Y σ.symm.toRingHom
  let nY : NormedSpace 𝔽 Y :=
    { norm_smul_le := fun a y ↦ by
        change ‖σ.symm a • y‖ ≤ ‖a‖ * ‖y‖; rw [norm_smul, hnorm_symm] }
  let toFXX (L : X →L[𝕜] X) : X →L[𝔽] X :=
    { toLinearMap := { toFun := L, map_add' := L.map_add,
                       map_smul' := fun a v ↦ L.map_smul (σ.symm a) v }
      cont := L.continuous }
  let toFYX (L : Y →L[𝕜] X) : Y →L[𝔽] X :=
    { toLinearMap := { toFun := L, map_add' := L.map_add,
                       map_smul' := fun a v ↦ L.map_smul (σ.symm a) v }
      cont := L.continuous }
  let toFXY (L : X →L[𝕜] Y) : X →L[𝔽] Y :=
    { toLinearMap := { toFun := L, map_add' := L.map_add,
                       map_smul' := fun a v ↦ L.map_smul (σ.symm a) v }
      cont := L.continuous }
  let fromFYX (L' : Y →L[𝔽] X) : Y →L[𝕜] X :=
    { toLinearMap := { toFun := L', map_add' := L'.map_add,
                       map_smul' := fun c v ↦ by
                         have h := L'.map_smul (σ c) v
                         change L' (σ.symm (σ c) • v) = σ.symm (σ c) • L' v at h
                         rwa [σ.symm_apply_apply] at h }
      cont := L'.continuous }
  let fromFXY (L' : X →L[𝔽] Y) : X →L[𝕜] Y :=
    { toLinearMap := { toFun := L', map_add' := L'.map_add,
                       map_smul' := fun c v ↦ by
                         have h := L'.map_smul (σ c) v
                         change L' (σ.symm (σ c) • v) = σ.symm (σ c) • L' v at h
                         rwa [σ.symm_apply_apply] at h }
      cont := L'.continuous }
  let fromFXX (L' : X →L[𝔽] X) : X →L[𝕜] X :=
    { toLinearMap := { toFun := L', map_add' := L'.map_add,
                       map_smul' := fun c v ↦ by
                         have h := L'.map_smul (σ c) v
                         change L' (σ.symm (σ c) • v) = σ.symm (σ c) • L' v at h
                         rwa [σ.symm_apply_apply] at h }
      cont := L'.continuous }
  have hFred' : ∀ (S' : Y →L[𝔽] X) (T' : X →L[𝔽] Y),
      (ContinuousLinearMap.id 𝔽 X - S'.comp T').IsFredholm := fun S' T' ↦ by
    have hF := hFred (fromFYX S') (fromFXY T')
    let U : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - (fromFYX S').comp (fromFXY T')
    let U' : X →L[𝔽] X := ContinuousLinearMap.id 𝔽 X - S'.comp T'
    have hker : FiniteDimensional 𝔽 U'.ker := by
      have : FiniteDimensional 𝕜 U.ker := hF.finite_ker
      refine Module.Finite.of_surjective
        ({ toFun := fun v ↦ ⟨v.1, v.2⟩, map_add' := fun _ _ ↦ rfl,
           map_smul' := fun c v ↦ Subtype.ext <| by
             change c • v.1 = σ.symm (σ c) • v.1; rw [σ.symm_apply_apply] } :
          U.ker →ₛₗ[σ.toRingHom] U'.ker) fun w ↦ ⟨⟨w.1, w.2⟩, rfl⟩
    have hcoker : FiniteDimensional 𝔽 (X ⧸ U'.range) := by
      have : FiniteDimensional 𝕜 (X ⧸ U.range) := hF.finite_coker
      refine Module.Finite.of_surjective
        ({ toFun := QuotientAddGroup.map U.range.toAddSubgroup U'.range.toAddSubgroup
             (AddMonoidHom.id X) fun _ hz ↦ hz,
           map_add' := map_add _,
           map_smul' := fun c q ↦ by
             obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective U.range q
             change Submodule.Quotient.mk (p := U'.range) (c • z) =
               Submodule.Quotient.mk (p := U'.range) (σ.symm (σ c) • z)
             rw [σ.symm_apply_apply] } :
          (X ⧸ U.range) →ₛₗ[σ.toRingHom] (X ⧸ U'.range)) fun q' ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U'.range q'
        exact ⟨Submodule.Quotient.mk (p := U.range) x, rfl⟩
    exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker U' hker hcoker
  have hABC' : toFXX A - toFXX A * toFXX A = (toFYX B).comp (toFXY C) := by
    ext x; exact DFunLike.congr_fun hABC x
  obtain ⟨Q', hQ'_idem, hQ'_comm, hQ'_range, hQ'_ker⟩ := hmodel hABC' hFred'
  refine ⟨fromFXX Q', by ext x; exact DFunLike.congr_fun hQ'_idem x,
    by ext x; exact DFunLike.congr_fun hQ'_comm x, fun hQ ↦ ?_, fun hK ↦ ?_⟩
  · obtain ⟨hinj, hsurj⟩ := hQ'_range hQ
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext (congrArg Subtype.val (hinj (Subtype.ext
      (congrArg Subtype.val h)))), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj ⟨y.1, y.2⟩; exact ⟨⟨x.1, x.2⟩, Subtype.ext (congrArg Subtype.val hx)⟩
  · obtain ⟨hinj, hsurj⟩ := hQ'_ker hK
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext (congrArg Subtype.val (hinj (Subtype.ext
      (congrArg Subtype.val h)))), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj ⟨y.1, y.2⟩; exact ⟨⟨x.1, x.2⟩, Subtype.ext (congrArg Subtype.val hx)⟩

/-- **Spectral Splitting of Essential Idempotents**: let `X` and `Y` be Banach spaces over `ℝ` or
`ℂ` (`[RCLike 𝕜]`, `Y` any normed space) such that `id_X - S ∘L T` is Fredholm for all bounded
operators `T : X →L[𝕜] Y` and `S : Y →L[𝕜] X`. If `A : X →L[𝕜] X`, `B : Y →L[𝕜] X`, and
`C : X →L[𝕜] Y` satisfy `A - A * A = B ∘L C`, then there exists a bounded idempotent
`Q : X →L[𝕜] X` (`Q * Q = Q`) commuting with `A` (`Q * A = A * Q`) such that `A` restricts to a
bijection on `Q.range` and `1 - A` restricts to a bijection on `Q.ker`. -/
theorem ContinuousLinearMap.exists_projection_commute_invertible_of_sq_sub_factor
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hABC : A - A * A = B.comp C)
    (hFred : ∀ (S : Y →L[𝕜] X) (T : X →L[𝕜] Y),
      (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm) :
    ∃ Q : X →L[𝕜] X, Q * Q = Q ∧ Q * A = A * Q ∧
      (∀ (hQ : ∀ x ∈ Q.range, A x ∈ Q.range),
        Bijective ((A.comp Q.range.subtypeL).codRestrict Q.range fun x ↦ hQ x x.2)) ∧
      (∀ (hK : ∀ x ∈ Q.ker, (1 - A) x ∈ Q.ker),
        Bijective (((1 - A).comp Q.ker.subtypeL).codRestrict Q.ker fun x ↦ hK x x.2)) := by
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · exact exists_projection_of_rclike_equiv (RCLike.realRingEquiv hI)
      (RCLike.realLinearIsometryEquiv hI).norm_map
      (fun [NormedSpace ℝ X] [NormedSpace ℝ Y] {_ _ _} hABC' hFred' ↦
        exists_projection_real_of_sq_sub_factor hABC' hFred') hABC hFred
  · exact exists_projection_of_rclike_equiv (RCLike.complexRingEquiv hI)
      (RCLike.complexLinearIsometryEquiv hI).norm_map
      (fun [NormedSpace ℂ X] [NormedSpace ℂ Y] {_ _ _} hABC' hFred' ↦
        exists_projection_complex_of_sq_sub_factor hABC' hFred') hABC hFred

end SpectralIdempotentSplit

/-! ### Section 2: Edelstein–Wojtaszczyk Direct-Sum Splitting
(`thm:ubr-edelstein-wojtaszczyk-split`) -/

section EdelsteinWojtaszczyk

/-- **Edelstein–Wojtaszczyk Theorem under Essential Incomparability** (1976, Theorem 3.5;
Lindenstrauss–Tzafriri I, Theorem 2.c.13): if `X` and `Y` are Banach spaces over `ℝ` or `ℂ` such
that `id_X - S ∘L T` is Fredholm for all bounded operators `T : X →L[𝕜] Y` and `S : Y →L[𝕜] X`,
then every complemented closed subspace `W ≤ X × Y` is continuously linearly isomorphic to
`W₁ × W₂` for complemented closed subspaces `W₁ ≤ X` and `W₂ ≤ Y`. -/
theorem Submodule.ClosedComplemented.exists_prod_equiv_of_isFredholm_id_sub_comp
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {W : Submodule 𝕜 (X × Y)} (hW : W.ClosedComplemented)
    (hFred : ∀ (S : Y →L[𝕜] X) (T : X →L[𝕜] Y),
      (ContinuousLinearMap.id 𝕜 X - S.comp T).IsFredholm) :
    ∃ (W₁ : Submodule 𝕜 X) (W₂ : Submodule 𝕜 Y),
      W₁.ClosedComplemented ∧ W₂.ClosedComplemented ∧ Nonempty (W ≃L[𝕜] W₁ × W₂) := by
  have : CompleteSpace W := (Submodule.ClosedComplemented.isClosed hW).completeSpace_coe
  obtain ⟨pW, hpW⟩ := hW
  let P : (X × Y) →L[𝕜] (X × Y) := W.subtypeL.comp pW
  have hP_idem : ∀ z : X × Y, P (P z) = P z := fun z ↦ congrArg Subtype.val (hpW (pW z))
  have hP_fix : ∀ z ∈ W, P z = z := fun z hz ↦ congrArg Subtype.val (hpW ⟨z, hz⟩)
  let fstL := ContinuousLinearMap.fst 𝕜 X Y; let sndL := ContinuousLinearMap.snd 𝕜 X Y
  let inlL := ContinuousLinearMap.inl 𝕜 X Y; let inrL := ContinuousLinearMap.inr 𝕜 X Y
  let A : X →L[𝕜] X := fstL.comp (P.comp inlL)
  let B : Y →L[𝕜] X := fstL.comp (P.comp inrL)
  let C : X →L[𝕜] Y := sndL.comp (P.comp inlL)
  have hABC : A - A * A = B.comp C := by
    ext x
    have h1 : (P (P (x, 0))).1 = A x := congrArg Prod.fst (hP_idem (x, 0))
    have hdecomp : P (x, 0) = (A x, C x) := Prod.ext rfl rfl
    have hsplit : (A x, C x) = inlL (A x) + inrL (C x) := by ext <;> simp [inlL, inrL]
    have h2 : (P (P (x, 0))).1 = A (A x) + B (C x) := by rw [hdecomp, hsplit, map_add]; rfl
    rw [h2] at h1; simp only [sub_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    exact sub_eq_of_eq_add' h1.symm
  obtain ⟨Q, hQ_idem, hQ_comm, hQ_range_bij, hQ_ker_bij⟩ :=
    ContinuousLinearMap.exists_projection_commute_invertible_of_sq_sub_factor hABC hFred
  let W₁ : Submodule 𝕜 X := Q.range; let X₀ : Submodule 𝕜 X := Q.ker
  have : CompleteSpace W₁ := (isClosed_range_of_idem Q hQ_idem).completeSpace_coe
  have : CompleteSpace X₀ := Q.isClosed_ker.completeSpace_coe
  have hW₁_compl : W₁.ClosedComplemented :=
    ⟨Q.codRestrict W₁ fun x ↦ ⟨x, rfl⟩, fun ⟨x, y, hy⟩ ↦ Subtype.ext <| by
      change Q x = x; rw [← hy]; exact DFunLike.congr_fun hQ_idem y⟩
  have hA_W₁ : ∀ x ∈ W₁, A x ∈ W₁ := by
    rintro _ ⟨u, rfl⟩; exact ⟨A u, DFunLike.congr_fun hQ_comm u⟩
  have hAW₁_bij := hQ_range_bij hA_W₁
  let α : W₁ ≃L[𝕜] W₁ := ContinuousLinearEquiv.ofBijective
    ((A.comp W₁.subtypeL).codRestrict W₁ fun x ↦ hA_W₁ x x.2)
    (LinearMap.ker_eq_bot.mpr hAW₁_bij.1) (LinearMap.range_eq_top.mpr hAW₁_bij.2)
  have h1A_X₀ : ∀ x ∈ X₀, (1 - A) x ∈ X₀ := fun x hx ↦ by
    change Q ((1 - A) x) = 0
    rw [sub_apply, one_apply_eq_self, map_sub, show Q x = 0 from hx,
      ← mul_apply_eq_comp, hQ_comm, mul_apply_eq_comp, show Q x = 0 from hx, map_zero, sub_self]
  have hB₀_bij := hQ_ker_bij h1A_X₀
  let β : X₀ ≃L[𝕜] X₀ := ContinuousLinearEquiv.ofBijective
    (((1 - A).comp X₀.subtypeL).codRestrict X₀ fun x ↦ h1A_X₀ x x.2)
    (LinearMap.ker_eq_bot.mpr hB₀_bij.1) (LinearMap.range_eq_top.mpr hB₀_bij.2)
  let pi₁ : W →L[𝕜] W₁ := (Q.codRestrict W₁ fun x ↦ ⟨x, rfl⟩).comp (fstL.comp W.subtypeL)
  let σ₁ : W₁ →L[𝕜] W := (pW.comp (inlL.comp W₁.subtypeL)).comp α.symm.toContinuousLinearMap
  have hpi₁_σ₁ : ∀ u : W₁, pi₁ (σ₁ u) = u := fun u ↦ Subtype.ext <| by
    change Q (A (α.symm u)) = u.1
    obtain ⟨v, hv⟩ := (α.symm u).2
    have hQv : Q (α.symm u) = (α.symm u : X) := by rw [← hv]; exact DFunLike.congr_fun hQ_idem v
    have hQA : Q (A (α.symm u)) = A (α.symm u) := by
      calc Q (A (α.symm u)) = (Q * A) (α.symm u) := rfl
        _ = (A * Q) (α.symm u) := by rw [hQ_comm]
        _ = A (α.symm u) := by change A (Q (α.symm u)) = _; rw [hQv]
    rw [hQA, show A (α.symm u) = (α (α.symm u) : X) from rfl, α.apply_symm_apply]
  let W₀ : Submodule 𝕜 W := pi₁.ker
  have : CompleteSpace W₀ := pi₁.isClosed_ker.completeSpace_coe
  let r₀ : W →L[𝕜] W₀ := (ContinuousLinearMap.id 𝕜 W - σ₁.comp pi₁).codRestrict W₀ fun w ↦ by
    change pi₁ (w - σ₁ (pi₁ w)) = 0; rw [map_sub, hpi₁_σ₁ (pi₁ w), sub_self]
  have hr₀_id : ∀ w₀ : W₀, r₀ w₀.1 = w₀ := fun w₀ ↦ Subtype.ext <| by
    change w₀.1 - σ₁ (pi₁ w₀.1) = w₀.1; rw [show pi₁ w₀.1 = 0 from w₀.2, map_zero, sub_zero]
  let eW_split : W ≃L[𝕜] W₁ × W₀ :=
    ContinuousLinearEquiv.equivOfInverse (pi₁.prod r₀) (σ₁.coprod W₀.subtypeL)
      (fun w ↦ by change σ₁ (pi₁ w) + (w - σ₁ (pi₁ w)) = w; abel)
      (fun ⟨u, w₀⟩ ↦ Prod.ext
        (by change pi₁ (σ₁ u + w₀.1) = u
            rw [map_add, hpi₁_σ₁ u, show pi₁ w₀.1 = 0 from w₀.2, add_zero])
        (Subtype.ext <| by
          change (σ₁ u + w₀.1) - σ₁ (pi₁ (σ₁ u + w₀.1)) = w₀.1
          rw [map_add, hpi₁_σ₁ u, show pi₁ w₀.1 = 0 from w₀.2, add_zero]; abel))
  let qX₀ : X →L[𝕜] X₀ := (1 - Q).codRestrict X₀ fun x ↦ by
    change Q (x - Q x) = 0; rw [map_sub, ← mul_apply_eq_comp, hQ_idem, sub_self]
  let Φ : Y →L[𝕜] X × Y :=
    (X₀.subtypeL.comp (β.symm.toContinuousLinearMap.comp (qX₀.comp B))).prod
      (ContinuousLinearMap.id 𝕜 Y)
  have hΦ_eq : ∀ w₀ : W₀, Φ w₀.1.1.2 = w₀.1.1 := by
    rintro ⟨⟨⟨x₀, y⟩, hxyW⟩, hx₀Q⟩
    have hx₀_mem : x₀ ∈ X₀ := congrArg Subtype.val hx₀Q
    have hsplit : (x₀, y) = inlL x₀ + inrL y := by ext <;> simp [inlL, inrL]
    have hfst : A x₀ + B y = x₀ := by
      have h1 := congrArg Prod.fst (hP_fix (x₀, y) hxyW)
      have h2 : (P (x₀, y)).1 = A x₀ + B y := by rw [hsplit, map_add]; rfl
      exact h2 ▸ h1
    have h1Ax₀ : (1 - A) x₀ = B y := by
      rw [sub_apply, one_apply_eq_self]; exact sub_eq_of_eq_add' hfst.symm
    have hBy_X₀ : qX₀ (B y) = β ⟨x₀, hx₀_mem⟩ := Subtype.ext <| by
      change (1 - Q) (B y) = (1 - A) x₀
      rw [← h1Ax₀, sub_apply, one_apply_eq_self, show Q ((1 - A) x₀) = 0 from h1A_X₀ x₀ hx₀_mem,
        sub_zero]
    ext
    · change (β.symm (qX₀ (B y)) : X) = x₀; rw [hBy_X₀, β.symm_apply_apply]
    · rfl
  let πY : W₀ →L[𝕜] Y := sndL.comp (W.subtypeL.comp W₀.subtypeL)
  let W₂ : Submodule 𝕜 Y := πY.range
  let S₂ : Y →L[𝕜] W₀ := (r₀.comp pW).comp Φ
  have hS₂_πY : ∀ w₀ : W₀, S₂ (πY w₀) = w₀ := fun w₀ ↦ by
    change r₀ (pW (Φ w₀.1.1.2)) = w₀; rw [hΦ_eq w₀, hpW w₀.1, hr₀_id w₀]
  have hπY_S₂ : ∀ y : W₂, (πY.codRestrict W₂ fun w₀ ↦ ⟨w₀, rfl⟩) (S₂ y.1) = y := by
    rintro ⟨_, w₀, rfl⟩; exact Subtype.ext (by change πY (S₂ (πY w₀)) = πY w₀; rw [hS₂_πY w₀])
  have hW₂_compl : W₂.ClosedComplemented :=
    ⟨(πY.codRestrict W₂ fun w₀ ↦ ⟨w₀, rfl⟩).comp S₂, hπY_S₂⟩
  have : CompleteSpace W₂ := (Submodule.ClosedComplemented.isClosed hW₂_compl).completeSpace_coe
  let eW₀_W₂ : W₀ ≃L[𝕜] W₂ := ContinuousLinearEquiv.equivOfInverse
    (πY.codRestrict W₂ fun w₀ ↦ ⟨w₀, rfl⟩) (S₂.comp W₂.subtypeL) hS₂_πY hπY_S₂
  exact ⟨W₁, W₂, hW₁_compl, hW₂_compl,
    ⟨eW_split.trans ((ContinuousLinearEquiv.refl 𝕜 W₁).prodCongr eW₀_W₂)⟩⟩

/-- **Edelstein–Wojtaszczyk Theorem under Bounded-Below Total Incomparability**: if `X` and `Y`
are Banach spaces over `ℝ` or `ℂ` such that no closed infinite-dimensional subspace `M ≤ X` admits
a bounded-below continuous linear operator `T : M →L[𝕜] Y` (`∃ c > 0, ∀ x : M, c * ‖x‖ ≤ ‖T x‖`),
then every complemented closed subspace `W ≤ X × Y` splits as `W ≃L[𝕜] W₁ × W₂` with `W₁ ≤ X` and
`W₂ ≤ Y` complemented. -/
theorem Submodule.ClosedComplemented.exists_prod_equiv_of_no_embed
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {W : Submodule 𝕜 (X × Y)} (hW : W.ClosedComplemented)
    (hno : ∀ (M : Submodule 𝕜 X), IsClosed (M : Set X) →
      ∀ (T : M →L[𝕜] Y) {c : ℝ}, 0 < c → (∀ x : M, c * ‖x‖ ≤ ‖T x‖) → Module.Finite 𝕜 M) :
    ∃ (W₁ : Submodule 𝕜 X) (W₂ : Submodule 𝕜 Y),
      W₁.ClosedComplemented ∧ W₂.ClosedComplemented ∧ Nonempty (W ≃L[𝕜] W₁ × W₂) := by
  refine hW.exists_prod_equiv_of_isFredholm_id_sub_comp fun S T ↦ ?_
  have hSS : PolydiscHardyFredholm.IsStrictlySingular (S.comp T) := by
    rw [PolydiscHardyFredholm.isStrictlySingular_iff]
    intro M hM_cl hM_inf ⟨c, hc, hbd⟩
    by_cases hS0 : ‖S‖ = 0
    · have hSne : S = 0 := norm_eq_zero.mp hS0
      have hM_ne : M ≠ ⊥ := fun hbot ↦ hM_inf (by subst hbot; infer_instance)
      obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
      have h1 := hbd ⟨x, hxM⟩
      simp only [hSne, ContinuousLinearMap.zero_comp, zero_apply, norm_zero] at h1
      linarith [mul_pos hc (norm_pos_iff.mpr fun h : (⟨x, hxM⟩ : M) = 0 ↦
        hx0 (congrArg Subtype.val h))]
    · have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS0)
      refine hM_inf (hno M hM_cl (T.comp M.subtypeL) (div_pos hc hSpos) fun x ↦ ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ hSpos, mul_comm _ ‖S‖]
      exact (hbd x).trans (S.le_opNorm (T x))
  exact (PolydiscHardyFredholm.isFredholm_and_index_zero_id_sub_of_isStrictlySingular hSS).1

/-- **Edelstein–Wojtaszczyk Theorem under Topological Total Incomparability**
(Lindenstrauss–Tzafriri I, Theorem 2.c.13): if `X` and `Y` are Banach spaces over `ℝ` or `ℂ` such
that no closed infinite-dimensional subspace `M ≤ X` admits a closed continuous linear embedding
`f : M →L[𝕜] Y`, then every complemented closed subspace `W ≤ X × Y` splits as `W ≃L[𝕜] W₁ × W₂`
with `W₁ ≤ X` and `W₂ ≤ Y` complemented. -/
theorem Submodule.ClosedComplemented.exists_prod_equiv_of_totallyIncomparable
    {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {W : Submodule 𝕜 (X × Y)} (hW : W.ClosedComplemented)
    (hno : ∀ (M : Submodule 𝕜 X), IsClosed (M : Set X) →
      ∀ (f : M →L[𝕜] Y), Topology.IsClosedEmbedding f → Module.Finite 𝕜 M) :
    ∃ (W₁ : Submodule 𝕜 X) (W₂ : Submodule 𝕜 Y),
      W₁.ClosedComplemented ∧ W₂.ClosedComplemented ∧ Nonempty (W ≃L[𝕜] W₁ × W₂) := by
  refine hW.exists_prod_equiv_of_no_embed fun M hM_cl T {c} hc hT ↦ ?_
  have : CompleteSpace M := hM_cl.completeSpace_coe
  refine hno M hM_cl T ((AntilipschitzWith.of_le_mul_dist (K := Real.toNNReal c⁻¹) fun x y ↦ ?_
    ).isClosedEmbedding T.uniformContinuous)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
  calc ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * ‖T (x - y)‖ := mul_le_mul_of_nonneg_left (hT (x - y)) (inv_nonneg.mpr hc.le)

/-- **Infinite-Dimensional Witness (`C₀(ℕ, 𝕜) × ℓ^p(ℕ, 𝕜)`, `1 ≤ p < ∞`)**: over `ℝ` or `ℂ`,
every complemented closed subspace `W` of `C₀(ℕ, 𝕜) × ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`) is continuously
linearly isomorphic to `W₁ × W₂` for complemented closed subspaces `W₁ ≤ C₀(ℕ, 𝕜)` and
`W₂ ≤ ℓ^p(ℕ, 𝕜)`. -/
theorem ZeroAtInftyContinuousMap.exists_prod_equiv_of_closedComplemented_prod_lp
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {W : Submodule 𝕜 (C₀(ℕ, 𝕜) × lp (fun _ : ℕ ↦ 𝕜) p)} (hW : W.ClosedComplemented) :
    ∃ (W₁ : Submodule 𝕜 C₀(ℕ, 𝕜)) (W₂ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)),
      W₁.ClosedComplemented ∧ W₂.ClosedComplemented ∧ Nonempty (W ≃L[𝕜] W₁ × W₂) :=
  hW.exists_prod_equiv_of_no_embed fun _ hM_cl T _ hc hT ↦
    ZeroAtInftyContinuousMap.moduleFinite_of_closed_of_embed_lp hp hM_cl T hc hT

end EdelsteinWojtaszczyk

end
