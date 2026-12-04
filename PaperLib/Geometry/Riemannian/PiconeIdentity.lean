/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.PiconeIdentity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ClosedNeighborhood
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Weighted $L^p$ Picone, Hardy, and CKN Identities on Boundaryless Riemannian Manifolds

Weighted $L^p$ ($1 < p$) vector-field and quotient Picone identities, weighted $L^p$ Hardy
inequalities, and scaling-optimized weighted $L^p$ Caffarelli–Kohn–Nirenberg (CKN) identities and
inequalities on boundaryless smooth Riemannian manifolds `(M, g)` against `riemannianVolume I M`,
together with a curved-manifold non-vacuity witness on the round unit 2-sphere `S² ⊂ ℝ³`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold

namespace MeasureTheory

/-! ### 1. Power Regularity and Chain Rule on Riemannian Manifolds -/

section PowerRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For `1 < p`, if `u : M → ℝ` is `C¹` on a charted manifold `M`, then `x ↦ |u x| ^ p` is `C¹`. -/
theorem contMDiff_abs_rpow_comp {p : ℝ} (hp : 1 < p) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) :
    ContMDiff I 𝓘(ℝ) 1 (fun x ↦ |u x| ^ p) :=
  (contDiff_abs_rpow hp).contMDiff.comp hu

/-- Chain rule for `|u| ^ p` on a Riemannian manifold for `1 < p`. -/
theorem mgradient_abs_rpow [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {p : ℝ} (hp : 1 < p) {u : M → ℝ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ) u x) :
    mgradient I (fun y ↦ |u y| ^ p) x = (p * |u x| ^ (p - 2) * u x) • mgradient I u x :=
  mgradient_comp_hasDerivAt (hasDerivAt_abs_rpow (u x) hp) hu

/-- If a tangent vector field `F` is `C¹` and nowhere vanishing on an open set `Ω`, then the
nonlinear flux `x ↦ ‖F x‖ ^ (p - 2) • F x` is `C¹` on `Ω` for every real exponent `p`. -/
theorem contMDiffOn_norm_rpow_sub_two_smul_of_ne [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (p : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {F : (x : M) → TangentSpace I x}
    (hF : ContMDiffOn I I.tangent 1 (T% F) Ω) (hF_ne : ∀ x ∈ Ω, F x ≠ 0) :
    ContMDiffOn I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)) Ω := by
  intro x hx
  have hFx : ContMDiffAt I I.tangent 1 (T% F) x := hF.contMDiffAt (hΩ.mem_nhds hx)
  have hsq : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ ‖F y‖ ^ 2) x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hFx hFx
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hrpow : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ ‖F y‖ ^ (p - 2)) x := by
    have hcd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (fun t : ℝ ↦ t ^ ((p - 2) / 2)) (‖F x‖ ^ 2) :=
      (Real.contDiffAt_rpow_const_of_ne
        (sq_pos_of_pos (norm_pos_iff.mpr (hF_ne x hx))).ne').contMDiffAt
    refine (hcd.comp x hsq).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    change ‖F y‖ ^ (p - 2) = (‖F y‖ ^ 2) ^ ((p - 2) / 2)
    rw [← Real.rpow_natCast ‖F y‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  exact (hrpow.smul_section hFx).contMDiffWithinAt

private lemma contDiff_one_norm_rpow_sub_two_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 1 (fun v : V ↦ ‖v‖ ^ (p - 2) • v) := by
  have hdual : ContDiff ℝ 1 (fun v : V ↦ p⁻¹ • (InnerProductSpace.toDual ℝ V).symm
      (fderiv ℝ (fun w : V ↦ ‖w‖ ^ p) v)) :=
    contDiff_const.smul ((InnerProductSpace.toDual ℝ V).symm.contDiff.comp
      ((TauCeti.contDiff_norm_rpow_of_lt (k := 2) (by exact_mod_cast hp)).fderiv_right
        (by norm_num)))
  rwa [show (fun v : V ↦ p⁻¹ • (InnerProductSpace.toDual ℝ V).symm
      (fderiv ℝ (fun w : V ↦ ‖w‖ ^ p) v)) = fun v : V ↦ ‖v‖ ^ (p - 2) • v from funext fun v ↦ by
    rw [fderiv_norm_rpow v (by linarith), map_smul,
      show innerSL ℝ v = InnerProductSpace.toDual ℝ V v from
        by ext w; simp [InnerProductSpace.toDual_apply_apply],
      LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel_left₀ (by linarith)]] at hdual

/-- If a tangent vector field `F` is `C¹` on an open set `Ω` and either `2 ≤ p` or `F` is nowhere
vanishing on `Ω`, then the nonlinear flux `x ↦ ‖F x‖ ^ (p - 2) • F x` is `C¹` on `Ω`. -/
theorem contMDiffOn_norm_rpow_sub_two_smul [FiniteDimensional ℝ E] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ} {Ω : Set M} (hΩ : IsOpen Ω) {F : (x : M) → TangentSpace I x}
    (hF : ContMDiffOn I I.tangent 1 (T% F) Ω) (hpF : 2 ≤ p ∨ ∀ x ∈ Ω, F x ≠ 0) :
    ContMDiffOn I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)) Ω := by
  rcases hpF with hp2 | hF_ne
  · rcases hp2.eq_or_lt with rfl | hp_gt
    · exact hF.congr fun y _ ↦ by simp
    · intro x hx
      let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
        simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
      let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
        TangentBundle.contMDiffVectorBundle
      obtain ⟨U, hU, hxU, e, he_frame, he_ortho⟩ :=
        TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E)
          (V := fun y : M ↦ TangentSpace I y) (n := 1) x
      let d := Module.finrank ℝ E
      let c : M → EuclideanSpace ℝ (Fin d) :=
        fun y ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ inner ℝ (e i y) (F y))
      have hc : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1 c (U ∩ Ω) :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff.contMDiff
          |>.comp_contMDiffOn (contMDiffOn_pi_module_iff.mpr fun i ↦
            ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
              (b := id) ((he_frame.contMDiffOn i).mono inter_subset_left)
              (hF.mono inter_subset_right))
      let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v ↦ ‖v‖ ^ (p - 2) • v
      have hΦc := (contDiff_one_norm_rpow_sub_two_smul hp_gt).contMDiff.comp_contMDiffOn hc
      have hsum : ContMDiffOn I I.tangent 1
          (T% (fun y ↦ ∑ i, ((Φ (c y)).ofLp i) • e i y)) (U ∩ Ω) :=
        ContMDiffOn.sum_section fun i _ ↦ by
          let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
          exact (pr.contDiff.contMDiff.comp_contMDiffOn hΦc).smul_section
            ((he_frame.contMDiffOn i).mono inter_subset_left)
      refine ((hsum.contMDiffAt ((hU.inter hΩ).mem_nhds ⟨hxU, hx⟩)).congr_of_eventuallyEq ?_)
        |>.contMDiffWithinAt
      filter_upwards [(hU.inter hΩ).mem_nhds ⟨hxU, hx⟩] with y hy
      apply congrArg (TotalSpace.mk' E y)
      let b : OrthonormalBasis (Fin d) ℝ (TangentSpace I y) :=
        OrthonormalBasis.mk (he_ortho y hy.1) (he_frame.generating hy.1)
      have hrepr : b.repr (F y) = c y := by ext i; simp [b, c, OrthonormalBasis.repr_apply_apply]
      have hnorm : ‖c y‖ = ‖F y‖ := by rw [← hrepr, b.repr.norm_map]
      symm
      calc ∑ i, ((Φ (c y)).ofLp i) • e i y
          = ‖F y‖ ^ (p - 2) • ∑ i, ((c y).ofLp i) • e i y := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
              simp only [Φ, hnorm, PiLp.smul_apply, smul_eq_mul, mul_smul]
        _ = ‖F y‖ ^ (p - 2) • F y := by
            rw [show ∑ i, ((c y).ofLp i) • e i y = F y from by
              simpa [b, hrepr] using b.sum_repr (F y)]
  · exact contMDiffOn_norm_rpow_sub_two_smul_of_ne p hΩ hF hF_ne

/-- Global version of `contMDiffOn_norm_rpow_sub_two_smul`. -/
theorem contMDiff_norm_rpow_sub_two_smul [FiniteDimensional ℝ E] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ} {F : (x : M) → TangentSpace I x} (hF : ContMDiff I I.tangent 1 (T% F))
    (hpF : 2 ≤ p ∨ ∀ x, F x ≠ 0) :
    ContMDiff I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)) :=
  contMDiffOn_univ.mp <|
    contMDiffOn_norm_rpow_sub_two_smul isOpen_univ hF.contMDiffOn (hpF.imp_right fun h x _ ↦ h x)

private lemma contMDiffOn_weighted_flux [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {Ω : Set M} {V : M → ℝ}
    (hV : ContMDiffOn I 𝓘(ℝ) 1 V Ω) {F : (x : M) → TangentSpace I x} {p : ℝ}
    (hFp : ContMDiffOn I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)) Ω) :
    ContMDiffOn I I.tangent 1 (T% (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y)) Ω :=
  (hV.smul_section hFp).congr fun y _ ↦
    congrArg (TotalSpace.mk' E y) (mul_smul (V y) (‖F y‖ ^ (p - 2)) (F y))

end PowerRegularity

/-! ### 2. Private Algebraic and Continuity Helpers -/

section PrivateHelpers

private lemma piconeResidual_smul_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ℝ} (hp : 1 < p) (X Y : V) (a : ℝ) :
    piconeResidual p X (a • Y) =
      (p - 1) * ‖Y‖ ^ p * |a| ^ p + ‖X‖ ^ p + p * |a| ^ (p - 2) * a * ‖Y‖ ^ (p - 2) * ⟪Y, X⟫_ℝ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [piconeResidual_def, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg a) (norm_nonneg Y), real_inner_smul_left]
  by_cases ha : a = 0
  · simp [ha, Real.zero_rpow hp0.ne']
  · by_cases hY : Y = 0
    · simp [hY, Real.zero_rpow hp0.ne']
    · rw [Real.mul_rpow (abs_nonneg a) (norm_nonneg Y)]; ring

private lemma rpow_ckn_optimize_lhs {p I₁ I₂ : ℝ} (hp : 1 < p) (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) :
    let κ₀ := (I₁ / I₂) ^ ((p - 1) / p)
    I₁ / (p * κ₀) + ((p - 1) / p) * κ₀ ^ (1 / (p - 1)) * I₂ =
      I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  intro κ₀
  have h1 : I₁ / κ₀ = I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) := by
    rw [show κ₀ = I₁ ^ ((p - 1) / p) / I₂ ^ ((p - 1) / p) from Real.div_rpow hI₁.le hI₂.le _,
      div_div_eq_mul_div, mul_comm, mul_div_assoc,
      show I₁ / I₁ ^ ((p - 1) / p) = I₁ ^ (1 / p) by
        rw [show (1 / p : ℝ) = 1 - (p - 1) / p by field_simp [hp0.ne']; ring,
          Real.rpow_sub hI₁, Real.rpow_one], mul_comm]
  have h2 : κ₀ ^ (1 / (p - 1)) * I₂ = I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) := by
    rw [show κ₀ ^ (1 / (p - 1)) = (I₁ / I₂) ^ (1 / p) by
        rw [← Real.rpow_mul (div_pos hI₁ hI₂).le]; congr 1; field_simp [hp0.ne', hp1.ne'],
      Real.div_rpow hI₁.le hI₂.le _, div_mul_eq_mul_div, mul_div_assoc,
      show I₂ / I₂ ^ (1 / p) = I₂ ^ ((p - 1) / p) by
        rw [show (p - 1) / p = 1 - 1 / p by field_simp [hp0.ne'],
          Real.rpow_sub hI₂, Real.rpow_one]]
  rw [← div_div, div_right_comm, h1, mul_assoc, h2]
  field_simp [hp0.ne']; ring

private lemma ckn_le_of_scaled_bound {p I₁ I₂ D : ℝ} (hp : 1 < p) (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂)
    (hbound : ∀ κ : ℝ, 0 < κ →
      (1 / p) * D ≤ I₁ / (p * κ) + ((p - 1) / p) * κ ^ (1 / (p - 1)) * I₂) :
    (1 / p) * D ≤ I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases hI₁.eq_or_lt with rfl | hI₁_pos
  · rw [Real.zero_rpow (one_div_ne_zero hp0.ne'), zero_mul]
    rcases hI₂.eq_or_lt with rfl | hI₂_pos
    · simpa using hbound 1 zero_lt_one
    · by_contra hgt; push Not at hgt
      set c : ℝ := ((1 / p) * D) / (2 * ((p - 1) / p) * I₂)
      have hc : 0 < c := div_pos hgt (by positivity)
      have hle := hbound (c ^ (p - 1)) (Real.rpow_pos_of_pos hc _)
      rw [zero_div, zero_add, ← Real.rpow_mul hc.le, mul_one_div_cancel hp1.ne',
        Real.rpow_one] at hle
      have : ((p - 1) / p) * c * I₂ = (1 / p) * D / 2 := by
        simp only [c]; field_simp [hp0.ne', hp1.ne', hI₂_pos.ne']
      linarith
  · rcases hI₂.eq_or_lt with rfl | hI₂_pos
    · rw [Real.zero_rpow (div_ne_zero hp1.ne' hp0.ne'), mul_zero]
      by_contra hgt; push Not at hgt
      have hD : 0 < D := pos_of_mul_pos_right hgt (by positivity)
      have hle := hbound (2 * I₁ / D) (div_pos (by positivity) hD)
      rw [mul_zero, add_zero] at hle
      have : I₁ / (p * (2 * I₁ / D)) = (1 / p) * D / 2 := by
        field_simp [hp0.ne', hI₁_pos.ne', hD.ne']
      linarith
    · have hle := hbound ((I₁ / I₂) ^ ((p - 1) / p))
        (Real.rpow_pos_of_pos (div_pos hI₁_pos hI₂_pos) _)
      rwa [rpow_ckn_optimize_lhs hp hI₁_pos hI₂_pos] at hle

end PrivateHelpers

/-! ### 3. Local Integration by Parts and Weighted $L^p$ Picone, Hardy, and CKN Identities -/

section BoundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_eq_zero_of_notMem_tsupport [IsManifold I 1 M] {u : M → ℝ} {x : M}
    (hx : x ∉ tsupport u) : mgradient I u x = 0 :=
  mgradient_eq_zero_iff.mpr
    ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans mvfderiv_zero)

private lemma tsupport_subset_of_vanish_grad [IsManifold I 1 M] {u g : M → ℝ}
    (hg : ∀ x, u x = 0 → mgradient I u x = 0 → g x = 0) : tsupport g ⊆ tsupport u :=
  closure_minimal (fun x hx ↦ by_contra fun hu ↦
    hx (hg x (image_eq_zero_of_notMem_tsupport hu) (mgradient_eq_zero_of_notMem_tsupport hu)))
    (isClosed_tsupport u)

private lemma hasCompactSupport_of_vanish_grad [IsManifold I 1 M] {u g : M → ℝ}
    (hsupp : HasCompactSupport u) (hg : ∀ x, u x = 0 → mgradient I u x = 0 → g x = 0) :
    HasCompactSupport g :=
  hsupp.of_isClosed_subset (isClosed_tsupport g) (tsupport_subset_of_vanish_grad hg)

private lemma divergence_congr_of_eventuallyEq [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {X Y : (x : M) → TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (heq : X =ᶠ[𝓝 x] Y) :
    divergence I X x = divergence I Y x := by
  rw [divergence_def, divergence_def,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hX hY Filter.univ_mem heq]

private lemma continuousOn_divergence_of_contMDiffOn [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiffOn I I.tangent 1 (T% X) Ω) : ContinuousOn (divergence I X) Ω := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  intro x hx
  obtain ⟨σ, hσ, hσ1, -, hσΩ, -⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset I hΩ (singleton_subset_iff.mpr hx)
  have hY : ContMDiff I I.tangent 1 (T% (σ • X)) :=
    ((hσ.of_le (by simp)).contMDiffOn (s := Ω)).smul_section_of_tsupport hΩ hσΩ hX
  have hY_cont : Continuous (divergence I (σ • X)) :=
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hY)).continuous
  have hdiv_ev : divergence I X =ᶠ[𝓝 x] divergence I (σ • X) := by
    filter_upwards [hΩ.mem_nhds hx,
      eventually_eventually_nhds.mpr (by simpa [nhdsSet_singleton] using hσ1)] with y hyΩ hσy
    exact divergence_congr_of_eventuallyEq
      ((hX.contMDiffAt (hΩ.mem_nhds hyΩ)).mdifferentiableAt one_ne_zero)
      ((hY y).mdifferentiableAt one_ne_zero)
      (hσy.mono fun z hz ↦ by change X z = σ z • X z; rw [hz, one_smul])
  exact (hY_cont.continuousAt.congr hdiv_ev.symm).continuousWithinAt

section IntegrableHelpers

variable [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma integrableOn_of_vanish_grad {Ω : Set M} (hΩ : IsOpen Ω) {u g : M → ℝ}
    (hg : ContinuousOn g Ω) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω)
    (hg0 : ∀ x, u x = 0 → mgradient I u x = 0 → g x = 0) :
    IntegrableOn g Ω (riemannianVolume I M) := by
  have hsubg : tsupport g ⊆ Ω := (tsupport_subset_of_vanish_grad (I := I) hg0).trans hsub
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact hg.continuousAt (hΩ.mem_nhds hx)
    · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsubg h)).symm
  exact (hcont.integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish_grad (I := I) hsupp hg0)).integrableOn

private lemma integrableOn_grad_rpow {Ω : Set M} (hΩ : IsOpen Ω) {V u : M → ℝ} {p : ℝ} (hp : 0 < p)
    (hV : ContinuousOn V Ω) (hu : ContMDiff I 𝓘(ℝ) 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) :
    IntegrableOn (fun x ↦ V x * ‖mgradient I u x‖ ^ p) Ω (riemannianVolume I M) :=
  integrableOn_of_vanish_grad (I := I) hΩ
    (hV.mul ((continuous_norm_mgradient hu).continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le))
    hsupp hsub fun _ _ hgx ↦ by simp [hgx, Real.zero_rpow hp.ne']

private lemma integrableOn_pot {Ω : Set M} (hΩ : IsOpen Ω) {V u : M → ℝ}
    {F : (x : M) → TangentSpace I x} {p : ℝ} (hp : 1 < p) (hV : ContinuousOn V Ω)
    (hFc : ContinuousOn (T% F) Ω) (hu : ContMDiff I 𝓘(ℝ) 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) :
    IntegrableOn (fun x ↦ (p - 1) * V x * ‖F x‖ ^ p * |u x| ^ p) Ω (riemannianVolume I M) :=
  integrableOn_of_vanish_grad (I := I) hΩ
    ((((continuousOn_const (c := p - 1)).mul hV).mul
      (((TauCeti.continuous_norm_bundle E
        (fun x : M ↦ TangentSpace I x)).comp_continuousOn hFc).rpow_const
        fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le)).mul
      (contMDiff_abs_rpow_comp hp hu).continuous.continuousOn)
    hsupp hsub fun _ hx _ ↦ by simp [hx, Real.zero_rpow (zero_lt_one.trans hp).ne']

end IntegrableHelpers

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Local integration by parts for the Riemannian divergence on an open subset.** -/
theorem setIntegral_riemannianVolume_mul_divergence {Ω : Set M} (hΩ : IsOpen Ω)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiffOn I I.tangent 1 (T% X) Ω)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, φ x * divergence I X x ∂riemannianVolume I M =
      -∫ x in Ω, inner ℝ (mgradient I φ x) (X x) ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨σ, hσ, hσ1, -, hσΩ, -⟩ := hφc.exists_contMDiff_one_nhds_tsupport_subset I hΩ hsub
  set Y : (x : M) → TangentSpace I x := σ • X
  have hY : ContMDiff I I.tangent 1 (T% Y) :=
    ((hσ.of_le (by simp)).contMDiffOn (s := Ω)).smul_section_of_tsupport hΩ hσΩ hX
  have hlhs : ∫ x in Ω, φ x * divergence I X x ∂riemannianVolume I M =
      ∫ x, φ x * divergence I Y x ∂riemannianVolume I M := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h), zero_mul]]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ tsupport φ
    · have hσx : ∀ᶠ y in 𝓝 x, σ y = 1 := mem_nhdsSet_iff_forall.mp hσ1 x hx
      rw [divergence_congr_of_eventuallyEq
        ((hX.contMDiffAt (hΩ.mem_nhds (hsub hx))).mdifferentiableAt one_ne_zero)
        ((hY x).mdifferentiableAt one_ne_zero)
        (hσx.mono fun y hy ↦ by change X y = σ y • X y; rw [hy, one_smul])]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hrhs : ∫ x in Ω, inner ℝ (mgradient I φ x) (X x) ∂riemannianVolume I M =
      ∫ x, mvfderiv I φ x (Y x) ∂riemannianVolume I M := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [mgradient_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h), inner_zero_left]]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [← inner_mgradient]
    by_cases hx : x ∈ tsupport φ
    · change inner ℝ (mgradient I φ x) (X x) = inner ℝ (mgradient I φ x) (σ x • X x)
      rw [mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hσ1 x hx), one_smul]
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, inner_zero_left, inner_zero_left]
  rw [hlhs, hrhs]; exact integral_mul_divergence hφ hφc hY

/-- **Weighted $L^p$ vector-field Picone identity on an open subset** `Ω` for `1 < p`. -/
theorem setIntegral_riemannianVolume_mul_norm_mgradient_rpow_add_eq_picone {p : ℝ} (hp : 1 < p)
    {Ω : Set M} (hΩ : IsOpen Ω) {V : M → ℝ} (hV : ContMDiffOn I 𝓘(ℝ) 1 V Ω)
    {F : (x : M) → TangentSpace I x}
    (hFp : ContMDiffOn I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)) Ω)
    (hFc : ContinuousOn (T% F) Ω) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, (V x * ‖mgradient I u x‖ ^ p + (p - 1) * V x * ‖F x‖ ^ p * |u x| ^ p)
        ∂riemannianVolume I M =
      (∫ x in Ω, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
          ∂riemannianVolume I M) +
        ∫ x in Ω, V x * piconeResidual p (mgradient I u x) (u x • F x)
          ∂riemannianVolume I M := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hp0 : 0 < p := zero_lt_one.trans hp
  set G : (x : M) → TangentSpace I x := fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y
  have hG : ContMDiffOn I I.tangent 1 (T% G) Ω := contMDiffOn_weighted_flux hV hFp
  have hφ_cd := contMDiff_abs_rpow_comp hp hu
  have hφ0 : ∀ y, u y = 0 → mgradient I u y = 0 → |u y| ^ p = 0 := fun _ hy _ ↦ by
    simp [hy, Real.zero_rpow hp0.ne']
  have hφ_supp := hasCompactSupport_of_vanish_grad (I := I) hsupp hφ0
  have hφ_sub := (tsupport_subset_of_vanish_grad (I := I) hφ0).trans hsub
  have hdiv_eq : ∫ x in Ω, divergence I G x * |u x| ^ p ∂riemannianVolume I M =
      -(∫ x in Ω, inner ℝ (mgradient I (fun y ↦ |u y| ^ p) x) (G x) ∂riemannianVolume I M) := by
    rw [setIntegral_congr_fun hΩ.measurableSet (fun _ _ ↦ mul_comm _ _),
      setIntegral_riemannianVolume_mul_divergence hΩ hG hφ_cd hφ_supp hφ_sub]
  have hpic_cont : ContinuousOn
      (fun x ↦ V x * piconeResidual p (mgradient I u x) (u x • F x)) Ω := by
    have hderiv_cont : Continuous (fun t : ℝ ↦ p * |t| ^ (p - 2) * t) :=
      ((contDiff_abs_rpow hp).continuous_deriv le_rfl).congr
        fun t ↦ (hasDerivAt_abs_rpow t hp).deriv
    have hFp_inner : ContinuousOn
        (fun x ↦ inner ℝ (‖F x‖ ^ (p - 2) • F x) (mgradient I u x)) Ω :=
      ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
        (v := fun x ↦ ‖F x‖ ^ (p - 2) • F x) (w := mgradient I u) hFp.continuousOn
        (contMDiff_mgradient (n := 0) (by simpa only [zero_add] using hu)).continuous.continuousOn
    have hpot_c : ContinuousOn (fun x ↦ (p - 1) * ‖F x‖ ^ p * |u x| ^ p) Ω :=
      ((continuousOn_const (c := p - 1)).mul
        (((TauCeti.continuous_norm_bundle E
          (fun x : M ↦ TangentSpace I x)).comp_continuousOn hFc).rpow_const
          fun _ _ ↦ Or.inr hp0.le)).mul hφ_cd.continuous.continuousOn
    have hgrad_c : ContinuousOn (fun x ↦ ‖mgradient I u x‖ ^ p) Ω :=
      (continuous_norm_mgradient hu).continuousOn.rpow_const fun _ _ ↦ Or.inr hp0.le
    exact (hV.continuousOn.mul ((hpot_c.add hgrad_c).add
      ((hderiv_cont.comp hu.continuous).continuousOn.mul hFp_inner))).congr fun x _ ↦ by
      simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, real_inner_smul_left]
      rw [piconeResidual_smul_right hp (mgradient I u x) (F x) (u x)]; ring
  have hint_cross := integrableOn_of_vanish_grad (I := I) hΩ
    (ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      (v := mgradient I (fun y ↦ |u y| ^ p)) (w := G)
      (contMDiff_mgradient (n := 0) (by simpa only [zero_add] using hφ_cd)).continuous.continuousOn
      hG.continuousOn) hφ_supp hφ_sub fun _ _ hgx ↦ by simp [hgx]
  have hint_pic := integrableOn_of_vanish_grad (I := I) hΩ hpic_cont hsupp hsub
    fun _ hux hgx ↦ by simp [hux, hgx, piconeResidual_def, Real.zero_rpow hp0.ne']
  rw [hdiv_eq, neg_add_eq_sub, ← integral_sub hint_pic hint_cross]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  rw [piconeResidual_smul_right hp (mgradient I u x) (F x) (u x),
    mgradient_abs_rpow hp ((hu x).mdifferentiableAt one_ne_zero)]
  simp only [G, real_inner_smul_left, real_inner_smul_right, real_inner_comm (mgradient I u x)]
  ring

/-- **Global weighted $L^p$ vector-field Picone identity** on `M` for `1 < p`. -/
theorem integral_riemannianVolume_mul_norm_mgradient_rpow_add_eq_picone {p : ℝ} (hp : 1 < p)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) 1 V) {F : (x : M) → TangentSpace I x}
    (hFp : ContMDiff I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)))
    (hFc : Continuous (T% F)) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hsupp : HasCompactSupport u) :
    ∫ x, (V x * ‖mgradient I u x‖ ^ p + (p - 1) * V x * ‖F x‖ ^ p * |u x| ^ p)
        ∂riemannianVolume I M =
      (∫ x, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
          ∂riemannianVolume I M) +
        ∫ x, V x * piconeResidual p (mgradient I u x) (u x • F x) ∂riemannianVolume I M := by
  simpa only [Measure.restrict_univ] using
    setIntegral_riemannianVolume_mul_norm_mgradient_rpow_add_eq_picone hp isOpen_univ
      hV.contMDiffOn hFp.contMDiffOn hFc.continuousOn hu hsupp (subset_univ _)

/-- Open-subset weighted $L^p$ vector-field Picone identity for `C¹` `F` when `2 ≤ p` or `F ≠ 0`. -/
theorem setIntegral_riemannianVolume_picone_of_contMDiffOn {p : ℝ} (hp : 1 < p)
    {Ω : Set M} (hΩ : IsOpen Ω) {V : M → ℝ} (hV : ContMDiffOn I 𝓘(ℝ) 1 V Ω)
    {F : (x : M) → TangentSpace I x} (hF : ContMDiffOn I I.tangent 1 (T% F) Ω)
    (hpF : 2 ≤ p ∨ ∀ x ∈ Ω, F x ≠ 0) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, (V x * ‖mgradient I u x‖ ^ p + (p - 1) * V x * ‖F x‖ ^ p * |u x| ^ p)
        ∂riemannianVolume I M =
      (∫ x in Ω, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
          ∂riemannianVolume I M) +
        ∫ x in Ω, V x * piconeResidual p (mgradient I u x) (u x • F x)
          ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact setIntegral_riemannianVolume_mul_norm_mgradient_rpow_add_eq_picone hp hΩ hV
    (contMDiffOn_norm_rpow_sub_two_smul hΩ hF hpF) hF.continuousOn hu hsupp hsub

/-- Global weighted $L^p$ vector-field Picone identity for `C¹` `F` when `2 ≤ p` or `F ≠ 0`. -/
theorem integral_riemannianVolume_picone_of_contMDiff {p : ℝ} (hp : 1 < p)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) 1 V) {F : (x : M) → TangentSpace I x}
    (hF : ContMDiff I I.tangent 1 (T% F)) (hpF : 2 ≤ p ∨ ∀ x, F x ≠ 0)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hsupp : HasCompactSupport u) :
    ∫ x, (V x * ‖mgradient I u x‖ ^ p + (p - 1) * V x * ‖F x‖ ^ p * |u x| ^ p)
        ∂riemannianVolume I M =
      (∫ x, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
          ∂riemannianVolume I M) +
        ∫ x, V x * piconeResidual p (mgradient I u x) (u x • F x) ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact integral_riemannianVolume_mul_norm_mgradient_rpow_add_eq_picone hp hV
    (contMDiff_norm_rpow_sub_two_smul hF hpF) hF.continuous hu hsupp

/-- **Weighted $L^p$ quotient Picone identity on an open subset** `Ω` for `1 < p`. -/
theorem setIntegral_riemannianVolume_mul_norm_mgradient_rpow_eq_picone {p : ℝ} (hp : 1 < p)
    {Ω : Set M} (hΩ : IsOpen Ω) {V : M → ℝ} (hV : ContMDiffOn I 𝓘(ℝ) 1 V Ω)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 2 f Ω) (hf_pos : ∀ x ∈ Ω, 0 < f x)
    (hgrad_ne : ∀ x ∈ Ω, mgradient I f x ≠ 0) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M =
      -(∫ x in Ω, (divergence I (fun y ↦ (V y * ‖mgradient I f y‖ ^ (p - 2)) • mgradient I f y) x /
          f x ^ (p - 1)) * |u x| ^ p ∂riemannianVolume I M) +
        ∫ x in Ω, V x * piconeResidual p (mgradient I u x) ((-(u x / f x)) • mgradient I f x)
          ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hgf : ContMDiffOn I I.tangent 1 (T% (mgradient I f)) Ω := fun x hx ↦
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hf.contMDiffAt (hΩ.mem_nhds hx))).contMDiffWithinAt
  have hf1 : ContMDiffOn I 𝓘(ℝ) 1 f Ω := hf.of_le (by norm_num)
  have hf_ne : ∀ x ∈ Ω, f x ≠ 0 := fun x hx ↦ (hf_pos x hx).ne'
  set F : (x : M) → TangentSpace I x := fun y ↦ (-(f y)⁻¹) • mgradient I f y
  have hF_cd : ContMDiffOn I I.tangent 1 (T% F) Ω := (hf1.inv₀ hf_ne).neg.smul_section hgf
  have hFp := contMDiffOn_norm_rpow_sub_two_smul_of_ne p hΩ hF_cd fun x hx ↦
    smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hf_ne x hx))) (hgrad_ne x hx)
  have hbase := setIntegral_riemannianVolume_mul_norm_mgradient_rpow_add_eq_picone
    hp hΩ hV hFp hF_cd.continuousOn hu hsupp hsub
  set H : (x : M) → TangentSpace I x :=
    fun y ↦ (V y * ‖mgradient I f y‖ ^ (p - 2)) • mgradient I f y
  have hH_cd : ContMDiffOn I I.tangent 1 (T% H) Ω :=
    contMDiffOn_weighted_flux hV (contMDiffOn_norm_rpow_sub_two_smul_of_ne p hΩ hgf hgrad_ne)
  have hGF_cd := contMDiffOn_weighted_flux hV hFp
  have hFn_eq : ∀ y ∈ Ω, ‖F y‖ = (f y)⁻¹ * ‖mgradient I f y‖ := fun y hy ↦ by
    simp only [F, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos (hf_pos y hy)]
  have hdiv_pt : ∀ x ∈ Ω, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x =
      (p - 1) * V x * ‖F x‖ ^ p - divergence I H x / f x ^ (p - 1) := fun x hx ↦ by
    have hfx := hf_pos x hx
    have hgfx : 0 < ‖mgradient I f x‖ := norm_pos_iff.mpr (hgrad_ne x hx)
    have hf_diff := (hf1.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero
    have hH_diff := (hH_cd.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero
    let g : M → ℝ := fun y ↦ -(f y ^ (-(p - 1)))
    have hg_deriv : HasDerivAt (fun t : ℝ ↦ -(t ^ (-(p - 1)))) ((p - 1) * f x ^ (-p)) (f x) := by
      convert (Real.hasDerivAt_rpow_const (p := -(p - 1)) (Or.inl hfx.ne')).fun_neg using 1
      rw [show -(p - 1) - 1 = -p by ring]; ring
    have hg_diff : MDifferentiableAt I 𝓘(ℝ) g x :=
      hg_deriv.differentiableAt.mdifferentiableAt.comp x hf_diff
    have hg_grad : mgradient I g x = ((p - 1) * f x ^ (-p)) • mgradient I f x :=
      mgradient_comp_hasDerivAt hg_deriv hf_diff
    have hvf_eq : (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) =ᶠ[𝓝 x] (g • H) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hfy := hf_pos y hy
      have hFpow : ‖F y‖ ^ (p - 2) * (f y)⁻¹ = f y ^ (-(p - 1)) * ‖mgradient I f y‖ ^ (p - 2) := by
        rw [hFn_eq y hy, Real.mul_rpow (inv_nonneg.mpr hfy.le) (norm_nonneg _),
          Real.inv_rpow hfy.le, ← Real.rpow_neg hfy.le]
        have hfcomb : f y ^ (-(p - 2)) * (f y)⁻¹ = f y ^ (-(p - 1)) := by
          rw [← Real.rpow_neg_one (f y), ← Real.rpow_add hfy]; congr 1; ring
        linear_combination ‖mgradient I f y‖ ^ (p - 2) * hfcomb
      change (V y * ‖F y‖ ^ (p - 2)) • ((-(f y)⁻¹) • mgradient I f y) =
        (-(f y ^ (-(p - 1)))) • ((V y * ‖mgradient I f y‖ ^ (p - 2)) • mgradient I f y)
      rw [smul_smul, smul_smul]; congr 1; linear_combination -V y * hFpow
    rw [divergence_congr_of_eventuallyEq
        ((hGF_cd.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
        (hg_diff.smul_section hH_diff) hvf_eq,
      divergence_smul_function I g H x hg_diff hH_diff, ← inner_mgradient, hg_grad]
    have hinner : inner ℝ (((p - 1) * f x ^ (-p)) • mgradient I f x) (H x) =
        (p - 1) * V x * ‖F x‖ ^ p := by
      simp only [H, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hgpow : ‖mgradient I f x‖ ^ (p - 2) * ‖mgradient I f x‖ ^ 2 = ‖mgradient I f x‖ ^ p := by
        rw [← Real.rpow_two ‖mgradient I f x‖, ← Real.rpow_add hgfx]; congr 1; ring
      rw [hFn_eq x hx, Real.mul_rpow (inv_nonneg.mpr hfx.le) hgfx.le, Real.inv_rpow hfx.le,
        ← Real.rpow_neg hfx.le]
      linear_combination (p - 1) * V x * f x ^ (-p) * hgpow
    rw [hinner]
    change -(f x ^ (-(p - 1))) * divergence I H x + (p - 1) * V x * ‖F x‖ ^ p = _
    rw [Real.rpow_neg hfx.le, neg_mul, ← div_eq_inv_mul]; ring
  have hint_grad := integrableOn_grad_rpow hΩ hp0 hV.continuousOn hu hsupp hsub
  have hint_pot := integrableOn_pot hΩ hp hV.continuousOn hF_cd.continuousOn hu hsupp hsub
  have hint_divH : IntegrableOn (fun x ↦ (divergence I H x / f x ^ (p - 1)) * |u x| ^ p) Ω
      (riemannianVolume I M) := integrableOn_of_vanish_grad (I := I) hΩ
    (((continuousOn_divergence_of_contMDiffOn hΩ hH_cd).div
      (hf1.continuousOn.rpow_const (p := p - 1) fun x hx ↦ Or.inl (hf_ne x hx))
      fun x hx ↦ (Real.rpow_pos_of_pos (hf_pos x hx) _).ne').mul
      (contMDiff_abs_rpow_comp hp hu).continuous.continuousOn) hsupp hsub
    fun _ hx _ ↦ by simp [hx, Real.zero_rpow hp0.ne']
  have hdiv_int : ∫ x in Ω, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
        ∂riemannianVolume I M =
      (∫ x in Ω, (p - 1) * V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M) -
        ∫ x in Ω, (divergence I H x / f x ^ (p - 1)) * |u x| ^ p ∂riemannianVolume I M := by
    rw [← integral_sub hint_pot hint_divH]
    exact setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by rw [hdiv_pt x hx]; ring
  have hpic_eq := setIntegral_congr_fun hΩ.measurableSet
    (f := fun x ↦ V x * piconeResidual p (mgradient I u x) (u x • F x))
    (g := fun x ↦ V x * piconeResidual p (mgradient I u x) ((-(u x / f x)) • mgradient I f x))
    (μ := riemannianVolume I M) fun _ _ ↦ by
      simp only [F, neg_smul, smul_neg, smul_smul, div_eq_mul_inv]
  rw [integral_add hint_grad hint_pot, hdiv_int, hpic_eq] at hbase; linarith

/-- **Weighted $L^p$ quotient Hardy inequality** on an open subset `Ω` for `1 < p`. -/
theorem setIntegral_riemannianVolume_mul_norm_mgradient_rpow_ge_hardy {p : ℝ} (hp : 1 < p)
    {Ω : Set M} (hΩ : IsOpen Ω) {V : M → ℝ} (hV : ContMDiffOn I 𝓘(ℝ) 1 V Ω)
    (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 2 f Ω)
    (hf_pos : ∀ x ∈ Ω, 0 < f x) (hgrad_ne : ∀ x ∈ Ω, mgradient I f x ≠ 0)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) :
    -(∫ x in Ω, (divergence I (fun y ↦ (V y * ‖mgradient I f y‖ ^ (p - 2)) • mgradient I f y) x /
        f x ^ (p - 1)) * |u x| ^ p ∂riemannianVolume I M) ≤
      ∫ x in Ω, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M := by
  rw [setIntegral_riemannianVolume_mul_norm_mgradient_rpow_eq_picone
    hp hΩ hV hf hf_pos hgrad_ne hu hsupp hsub]
  have : 0 ≤ ∫ x in Ω, V x * piconeResidual p (mgradient I u x) ((-(u x / f x)) • mgradient I f x)
      ∂riemannianVolume I M := setIntegral_nonneg hΩ.measurableSet fun x hx ↦
    mul_nonneg (hV_nonneg x hx) (piconeResidual_nonneg hp _ _)
  linarith

private lemma setIntegral_riemannianVolume_ckn_scaled_eq {p : ℝ} (hp : 1 < p) {Ω : Set M}
    (hΩ : IsOpen Ω) {V : M → ℝ} (hV : ContMDiffOn I 𝓘(ℝ) 1 V Ω)
    {F : (x : M) → TangentSpace I x}
    (hFp : ContMDiffOn I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)) Ω)
    (hFc : ContinuousOn (T% F) Ω) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) {κ : ℝ} (hκ : 0 < κ) :
    (∫ x in Ω, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M) / (p * κ) +
        ((p - 1) / p) * κ ^ (1 / (p - 1)) *
          (∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M) =
      (1 / p) * (∫ x in Ω, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
          ∂riemannianVolume I M) +
        (1 / (p * κ)) * ∫ x in Ω,
          V x * piconeResidual p (mgradient I u x) ((κ ^ (1 / (p - 1)) * u x) • F x)
            ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set c : ℝ := κ ^ (1 / (p - 1))
  have hc : 0 < c := Real.rpow_pos_of_pos hκ _
  have hc_pow : c ^ (p - 1) = κ := by
    rw [← Real.rpow_mul hκ.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  have hc_p : c ^ p = κ ^ (p / (p - 1)) := by rw [← Real.rpow_mul hκ.le]; congr 1; ring
  have hscaled : ∀ y, ‖c • F y‖ ^ (p - 2) • (c • F y) = κ • (‖F y‖ ^ (p - 2) • F y) := fun y ↦ by
    by_cases hFy : F y = 0
    · simp [hFy]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _),
        smul_smul, smul_smul]; congr 1
      have hc_comb : c ^ (p - 2) * c = κ := by
        rw [← Real.rpow_add_one hc.ne', show p - 2 + 1 = p - 1 by ring, hc_pow]
      linear_combination ‖F y‖ ^ (p - 2) * hc_comb
  have hFκ_p : ContMDiffOn I I.tangent 1 (T% (fun x ↦ ‖c • F x‖ ^ (p - 2) • (c • F x))) Ω :=
    (contMDiffOn_const (c := κ).smul_section hFp).congr fun x _ ↦
      congrArg (TotalSpace.mk' E x) (hscaled x)
  have hFκ_c : ContinuousOn (T% (fun x ↦ c • F x)) Ω :=
    (contMDiffOn_const (I := I) (I' := 𝓘(ℝ)) (n := 0) (c := c).smul_section
      ((contMDiffOn_zero_iff (I := I) (I' := I.tangent)).mpr hFc)).continuousOn
  have hpic := setIntegral_riemannianVolume_mul_norm_mgradient_rpow_add_eq_picone
    hp hΩ hV hFκ_p hFκ_c hu hsupp hsub
  have hint1 := integrableOn_grad_rpow hΩ hp0 hV.continuousOn hu hsupp hsub
  have hint2 := integrableOn_pot hΩ hp hV.continuousOn hFκ_c hu hsupp hsub
  have hI2_eq : ∫ x in Ω, (p - 1) * V x * ‖c • F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M =
      (p - 1) * κ ^ (p / (p - 1)) *
        ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _), hc_p]
      ring
  have hVF_cd := contMDiffOn_weighted_flux hV hFp
  have hdiv_eq : ∫ x in Ω, divergence I (fun y ↦ (V y * ‖c • F y‖ ^ (p - 2)) • (c • F y)) x *
        |u x| ^ p ∂riemannianVolume I M =
      κ * ∫ x in Ω, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
          ∂riemannianVolume I M := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hfun : (fun y ↦ (V y * ‖c • F y‖ ^ (p - 2)) • (c • F y)) =
        κ • (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) := funext fun y ↦ by
      change (V y * ‖c • F y‖ ^ (p - 2)) • (c • F y) = κ • ((V y * ‖F y‖ ^ (p - 2)) • F y)
      rw [mul_smul, hscaled y, smul_comm, mul_smul]
    rw [hfun, divergence_smul I κ _ x
      ((hVF_cd.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)]; ring
  have hrem_eq := setIntegral_congr_fun hΩ.measurableSet
    (f := fun x ↦ V x * piconeResidual p (mgradient I u x) (u x • (c • F x)))
    (g := fun x ↦ V x * piconeResidual p (mgradient I u x) ((c * u x) • F x))
    (μ := riemannianVolume I M) fun x _ ↦ by dsimp only; rw [smul_smul, mul_comm (u x) c]
  rw [integral_add hint1 hint2, hI2_eq, hdiv_eq, hrem_eq] at hpic
  have hκ_div : κ ^ (p / (p - 1)) / κ = c := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one κ, ← Real.rpow_add hκ]; congr 1
    field_simp [hp1.ne']; ring
  set I₁ := ∫ x in Ω, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M
  set I₂ := ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M
  set D := ∫ x in Ω, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
    ∂riemannianVolume I M
  set R := ∫ x in Ω, V x * piconeResidual p (mgradient I u x) ((c * u x) • F x)
    ∂riemannianVolume I M
  calc I₁ / (p * κ) + ((p - 1) / p) * c * I₂
      = (I₁ + (p - 1) * κ ^ (p / (p - 1)) * I₂) / (p * κ) := by
        rw [← hκ_div]; field_simp [hp0.ne', hκ.ne']
    _ = (κ * D + R) / (p * κ) := congrArg (· / (p * κ)) hpic
    _ = (1 / p) * D + (1 / (p * κ)) * R := by field_simp [hp0.ne', hκ.ne']

/-- **Scaling-optimized weighted $L^p$-CKN identity with explicit Picone residual** on `Ω`. -/
theorem setIntegral_riemannianVolume_ckn_eq_with_residual {p : ℝ} (hp : 1 < p) {Ω : Set M}
    (hΩ : IsOpen Ω) {V : M → ℝ} (hV : ContMDiffOn I 𝓘(ℝ) 1 V Ω)
    {F : (x : M) → TangentSpace I x}
    (hFp : ContMDiffOn I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)) Ω)
    (hFc : ContinuousOn (T% F) Ω) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω)
    (hI₁ : 0 < ∫ x in Ω, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M)
    (hI₂ : 0 < ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M) :
    let I₁ := ∫ x in Ω, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M
    let I₂ := ∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M
    let κ₀ := (I₁ / I₂) ^ ((p - 1) / p)
    I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) =
      (1 / p) * (∫ x in Ω, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
          ∂riemannianVolume I M) +
        (1 / (p * κ₀)) * ∫ x in Ω,
          V x * piconeResidual p (mgradient I u x) ((κ₀ ^ (1 / (p - 1)) * u x) • F x)
            ∂riemannianVolume I M :=
  (rpow_ckn_optimize_lhs hp hI₁ hI₂).symm.trans <|
    setIntegral_riemannianVolume_ckn_scaled_eq hp hΩ hV hFp hFc hu hsupp hsub
      (Real.rpow_pos_of_pos (div_pos hI₁ hI₂) _)

/-- **Unconditional weighted $L^p$-CKN inequality** on `Ω` for `1 < p` and `V ≥ 0`. -/
theorem setIntegral_riemannianVolume_ckn_le {p : ℝ} (hp : 1 < p) {Ω : Set M} (hΩ : IsOpen Ω)
    {V : M → ℝ} (hV : ContMDiffOn I 𝓘(ℝ) 1 V Ω) (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x)
    {F : (x : M) → TangentSpace I x}
    (hFp : ContMDiffOn I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)) Ω)
    (hFc : ContinuousOn (T% F) Ω) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    (1 / p) * (∫ x in Ω, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
        ∂riemannianVolume I M) ≤
      (∫ x in Ω, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M) ^ (1 / p) *
        (∫ x in Ω, V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ckn_le_of_scaled_bound hp (setIntegral_nonneg hΩ.measurableSet fun x hx ↦
      mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (norm_nonneg _) _))
    (setIntegral_nonneg hΩ.measurableSet fun x hx ↦
      mul_nonneg (mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (abs_nonneg _) _)) fun κ hκ ↦ ?_
  have hscaled := setIntegral_riemannianVolume_ckn_scaled_eq hp hΩ hV hFp hFc hu hsupp hsub hκ
  have : 0 ≤ (1 / (p * κ)) * ∫ x in Ω,
      V x * piconeResidual p (mgradient I u x) ((κ ^ (1 / (p - 1)) * u x) • F x)
        ∂riemannianVolume I M := mul_nonneg (by positivity) (setIntegral_nonneg hΩ.measurableSet
    fun x hx ↦ mul_nonneg (hV_nonneg x hx) (piconeResidual_nonneg hp _ _))
  linarith

/-- **Global scaling-optimized weighted $L^p$-CKN identity with explicit Picone residual**. -/
theorem integral_riemannianVolume_ckn_eq_with_residual {p : ℝ} (hp : 1 < p)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) 1 V) {F : (x : M) → TangentSpace I x}
    (hFp : ContMDiff I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)))
    (hFc : Continuous (T% F)) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hsupp : HasCompactSupport u)
    (hI₁ : 0 < ∫ x, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M)
    (hI₂ : 0 < ∫ x, V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M) :
    let I₁ := ∫ x, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M
    let I₂ := ∫ x, V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M
    let κ₀ := (I₁ / I₂) ^ ((p - 1) / p)
    I₁ ^ (1 / p) * I₂ ^ ((p - 1) / p) =
      (1 / p) * (∫ x, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
          ∂riemannianVolume I M) +
        (1 / (p * κ₀)) * ∫ x,
          V x * piconeResidual p (mgradient I u x) ((κ₀ ^ (1 / (p - 1)) * u x) • F x)
            ∂riemannianVolume I M := by
  simpa only [Measure.restrict_univ] using setIntegral_riemannianVolume_ckn_eq_with_residual
    hp isOpen_univ hV.contMDiffOn hFp.contMDiffOn hFc.continuousOn hu hsupp (subset_univ _)
    (by simpa only [Measure.restrict_univ] using hI₁)
    (by simpa only [Measure.restrict_univ] using hI₂)

/-- **Global unconditional weighted $L^p$-CKN inequality** on `M` for `1 < p` and `V ≥ 0`. -/
theorem integral_riemannianVolume_ckn_le {p : ℝ} (hp : 1 < p)
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) 1 V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {F : (x : M) → TangentSpace I x}
    (hFp : ContMDiff I I.tangent 1 (T% (fun x ↦ ‖F x‖ ^ (p - 2) • F x)))
    (hFc : Continuous (T% F)) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hsupp : HasCompactSupport u) :
    (1 / p) * (∫ x, divergence I (fun y ↦ (V y * ‖F y‖ ^ (p - 2)) • F y) x * |u x| ^ p
        ∂riemannianVolume I M) ≤
      (∫ x, V x * ‖mgradient I u x‖ ^ p ∂riemannianVolume I M) ^ (1 / p) *
        (∫ x, V x * ‖F x‖ ^ p * |u x| ^ p ∂riemannianVolume I M) ^ ((p - 1) / p) := by
  simpa only [Measure.restrict_univ] using setIntegral_riemannianVolume_ckn_le hp isOpen_univ
    hV.contMDiffOn (fun x _ ↦ hV_nonneg x) hFp.contMDiffOn hFc.continuousOn hu hsupp (subset_univ _)

end BoundarylessManifold

/-! ### 4. Concrete Non-Vacuity Witness on the Round Sphere -/

/-- Curved-manifold non-vacuity witness on the round unit 2-sphere `S² ⊂ ℝ³`:
for `2 ≤ p` and `a ∈ ℝ³`, instantiates `integral_riemannianVolume_picone_of_contMDiff` with
`V = 1`, height function `u(q) = ⟪a, q⟫`, and `F = ∇u`. -/
theorem integral_riemannianVolume_picone_witness {p : ℝ} (hp : 2 ≤ p)
    (a : EuclideanSpace ℝ (Fin 3)) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun q ↦ inner ℝ a (q : EuclideanSpace ℝ (Fin 3))
    let F : (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) q :=
      mgradient (𝓡 2) u
    ∫ q, (‖F q‖ ^ p + (p - 1) * ‖F q‖ ^ p * |u q| ^ p)
        ∂riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      (∫ q, divergence (𝓡 2) (fun y ↦ ‖F y‖ ^ (p - 2) • F y) q * |u q| ^ p
          ∂riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) +
        ∫ q, piconeResidual p (F q) (u q • F q)
          ∂riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun q ↦ inner ℝ a (q : EuclideanSpace ℝ (Fin 3))
  have hu2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 u := (innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hF : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (T% (mgradient (𝓡 2) u)) := by
    let _ : IsManifold (𝓡 2) ((1 : ℕ∞ω) + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      IsManifold.of_le (n := ∞) (by simp)
    exact contMDiff_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu2)
  simpa only [one_mul, mul_one] using integral_riemannianVolume_picone_of_contMDiff
    (I := 𝓡 2) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (by linarith : 1 < p)
    (V := fun _ ↦ (1 : ℝ)) contMDiff_const (F := mgradient (𝓡 2) u) hF (Or.inl hp)
    (hu2.of_le (by norm_num)) (HasCompactSupport.of_compactSpace u)

end MeasureTheory
