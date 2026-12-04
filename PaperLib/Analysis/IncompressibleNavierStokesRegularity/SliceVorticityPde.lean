module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.Convection
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.MollifiedPde
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Weak Vorticity Equation on Zero-Component Cylinders

Derives the conservative weak advection-diffusion PDE satisfied by the vertical vorticity
$\omega = \partial_0 v_1 - \partial_1 v_0$ on $Q(0, 3/4)$ when $v_2 = 0$ almost everywhere.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian RealInnerProductSpace Topology

/-! ### 1. Vertical vorticity and weak advection-diffusion PDE -/

/-- Vertical vorticity $\omega = H_{1,0} - H_{0,1} = \partial_{x_0} v_1 - \partial_{x_1} v_0$. -/
def vorticityComp (H : Spacetime3 → VelGrad3) (z : Spacetime3) : ℝ :=
  H z 1 0 - H z 0 1

@[simp, grind =] lemma vorticityComp_apply (H : Spacetime3 → VelGrad3) (z : Spacetime3) :
    vorticityComp H z = H z 1 0 - H z 0 1 := rfl

private lemma fderiv_slice_fst_symm {θ : Spacetime3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (x : Vec3) (t : ℝ) (u w : Vec3) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun x' ↦ θ (x', t)) y u) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun x' ↦ θ (x', t)) y w) x u := by
  have hθs : ContDiff ℝ ∞ (fun y ↦ θ (y, t)) :=
    hθ.comp (contDiff_id.prodMk contDiff_const)
  have hfd : ∀ v : Vec3, fderiv ℝ (fun y ↦ fderiv ℝ (fun x' ↦ θ (x', t)) y v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderiv ℝ (fderiv ℝ (fun x' ↦ θ (x', t))) x) := fun v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      ((hθs.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [hfd u, hfd w]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hθs.contDiffAt.isSymmSndFDerivAt (by simp)).eq w u

private lemma deriv_fderiv_slice_comm {θ : Spacetime3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (x : Vec3) (t : ℝ) (u : Vec3) :
    deriv (fun s ↦ fderiv ℝ (fun y ↦ θ (y, s)) x u) t =
      fderiv ℝ (fun y ↦ deriv (fun s ↦ θ (y, s)) t) x u := by
  have hdiff : ∀ z : Spacetime3, DifferentiableAt ℝ θ z := fun z ↦
    hθ.differentiable (by simp) z
  have hL : (fun s ↦ fderiv ℝ (fun y ↦ θ (y, s)) x u) =
      fun s ↦ fderiv ℝ θ (x, s) (u, 0) :=
    funext fun s ↦ fderiv_slice_fst (hdiff (x, s)) u
  have hR : (fun y ↦ deriv (fun s ↦ θ (y, s)) t) =
      fun y ↦ fderiv ℝ θ (y, t) (0, 1) :=
    funext fun y ↦ deriv_slice_snd (hdiff (y, t))
  have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ θ) := hθ.fderiv_right (m := ∞) (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ θ) (x, t) := hfd_cd.differentiable (by simp) _
  have h1 : fderiv ℝ (fun s ↦ fderiv ℝ θ (x, s) (u, 0)) t 1 =
      fderiv ℝ (fderiv ℝ θ) (x, t) (0, 1) (u, 0) := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (u, (0 : ℝ))).hasFDerivAt.comp t
      (hfd_diff.hasFDerivAt.comp t ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) t)))).fderiv
    change fderiv ℝ (fun s ↦ fderiv ℝ θ (x, s) (u, 0)) t = _ at hcomp
    rw [hcomp]; simp
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ θ (y, t) (0, 1)) x u =
      fderiv ℝ (fderiv ℝ θ) (x, t) (u, 0) (0, 1) := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((0 : Vec3), (1 : ℝ))).hasFDerivAt.comp x
      (hfd_diff.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) t x)))).fderiv
    change fderiv ℝ (fun y ↦ fderiv ℝ θ (y, t) (0, 1)) x = _ at hcomp
    rw [hcomp]; simp
  rw [hL, hR, ← fderiv_apply_one_eq_deriv, h1, h2]
  exact (hθ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (u, 0)

private lemma hasCompactSupport_fderiv_slice_fst {θ : Spacetime3 → ℝ} (hθ_cs : HasCompactSupport θ)
    (u : Vec3) :
    HasCompactSupport (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 u) := by
  refine hθ_cs.mono' fun z hz ↦ ?_
  by_contra hnot
  have h0 : θ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hsl : (fun x ↦ θ (x, z.2)) =ᶠ[𝓝 z.1] 0 :=
    (continuousAt_id.prodMk continuousAt_const).eventually h0
  exact hz (by simp [hsl.fderiv_eq])

private lemma tsupport_fderiv_slice_fst_sub {θ : Spacetime3 → ℝ} (u : Vec3) :
    tsupport (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 u) ⊆ tsupport θ := by
  intro z hz
  by_contra hnot
  have h0 : θ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hev : ∀ᶠ w in 𝓝 z, fderiv ℝ (fun x ↦ θ (x, w.2)) w.1 u = 0 := by
    obtain ⟨U, hU0, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp h0
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    have hsl : (fun x ↦ θ (x, w.2)) =ᶠ[𝓝 w.1] 0 :=
      Filter.Eventually.mono
        ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually (hU_open.mem_nhds hw))
        fun x hx ↦ hU0 _ hx
    rw [hsl.fderiv_eq]; simp
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz

private lemma contDiff_fderiv_slice_fst {θ : Spacetime3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (u : Vec3) :
    ContDiff ℝ ∞ (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 u) := by
  have heq : (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 u) =
      fun z ↦ fderiv ℝ θ z (u, 0) :=
    funext fun z ↦ fderiv_slice_fst (hθ.differentiable (by simp) z) u
  rw [heq]
  exact (hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_deriv_slice_snd {θ : Spacetime3 → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun z : Spacetime3 ↦ deriv (fun s ↦ θ (z.1, s)) z.2) := by
  have heq : (fun z : Spacetime3 ↦ deriv (fun s ↦ θ (z.1, s)) z.2) =
      fun z ↦ fderiv ℝ θ z (0, 1) :=
    funext fun z ↦ deriv_slice_snd (hθ.differentiable (by simp) z)
  rw [heq]
  exact (hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma tsupport_deriv_slice_snd_sub {θ : Spacetime3 → ℝ} :
    tsupport (fun z : Spacetime3 ↦ deriv (fun s ↦ θ (z.1, s)) z.2) ⊆ tsupport θ := by
  intro z hz
  by_contra hnot
  have h0 : θ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hev : ∀ᶠ w in 𝓝 z, deriv (fun s ↦ θ (w.1, s)) w.2 = 0 := by
    obtain ⟨U, hU0, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp h0
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    have hsl : (fun s ↦ θ (w.1, s)) =ᶠ[𝓝 w.2] 0 :=
      Filter.Eventually.mono
        ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually (hU_open.mem_nhds hw))
        fun s hs ↦ hU0 _ hs
    rw [hsl.deriv_eq]; simp
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz

private lemma hasWeakVelGradOn_coord_ibp {B : Set Vec3} (hB : IsOpen B)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hw : HasWeakVelGradOn B w G)
    (i j : Fin 3) {η : Vec3 → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ B) :
    ∫ x in B, w x i * fderiv ℝ η x (single j 1) = -∫ x in B, G x i j * η x := by
  have hcomp := congrArg (fun a : Vec3 ↦ a j) (hw.2.2 i η hη hη_cs hη_sub)
  let φ_tf : 𝓓(⟨B, hB⟩, ℝ) := ⟨η, hη, hη_cs, hη_sub⟩
  have hintL : IntegrableOn (fun x ↦ w x i • ∇ η x) B volume := by
    have hwi : LocallyIntegrableOn (fun x ↦ w x i) B volume := fun x hx ↦
      let ⟨s, hs, hi⟩ := hw.1 x hx; ⟨s, hs, (integrable_piLp_iff.mp hi) i⟩
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra hn
      exact hx (by simp [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hn (hη_sub hm)])).mpr
        (integrable_piLp_iff.mpr fun m ↦ ?_)
    have heq : (fun x ↦ (w x i • ∇ η x) m) =
        fun x ↦ lineDeriv ℝ (φ_tf : Vec3 → ℝ) x (single m 1) • w x i := funext fun x ↦ by
      change w x i * ∇ η x m = lineDeriv ℝ η x (single m 1) * w x i
      rw [((hη.differentiable (by simp)) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
        PiLp.inner_apply]; simp [mul_comm]
    rw [heq]
    exact TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (Ω := ⟨B, hB⟩) hwi φ_tf (single m 1)
  have hintR : IntegrableOn (fun x ↦ η x • WithLp.toLp 2 (G x i)) B volume := by
    have hGi : LocallyIntegrableOn (fun x ↦ WithLp.toLp 2 (G x i)) B volume := by
      intro x hx
      choose s hs hi using fun m ↦ hw.2.1 i m x hx
      exact ⟨⋂ m, s m, Filter.iInter_mem.mpr hs,
        integrable_piLp_iff.mpr fun m ↦ (hi m).mono_set (iInter_subset s m)⟩
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra hn
      exact hx (by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hn (hη_sub hm)])).mpr
        (φ_tf.integrable_smul hGi)
  rw [eval_integral_piLp (integrable_piLp_iff.mp hintL) j, PiLp.neg_apply,
    eval_integral_piLp (integrable_piLp_iff.mp hintR) j] at hcomp
  have hL' : ∫ x in B, (w x i • ∇ η x) j =
      ∫ x in B, w x i * fderiv ℝ η x (single j 1) :=
    setIntegral_congr_fun hB.measurableSet fun x _ ↦ by
      have hm : ∇ η x j = ⟪∇ η x, single j (1 : ℝ)⟫ := by rw [PiLp.inner_apply]; simp
      rw [PiLp.smul_apply, smul_eq_mul, hm, inner_gradient_left]
  have hR' : ∫ x in B, (η x • WithLp.toLp 2 (G x i)) j =
      ∫ x in B, G x i j * η x :=
    setIntegral_congr_fun hB.measurableSet fun x _ ↦ by simp [mul_comm]
  rw [hL', hR'] at hcomp; exact hcomp

private lemma weakVelGrad_hessian_swap {B : Set Vec3} (hB : IsOpen B)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hw : HasWeakVelGradOn B w G)
    (i j k : Fin 3) {η : Vec3 → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ B) :
    ∫ x in B, G x i j * fderiv ℝ η x (single k 1) =
      ∫ x in B, G x i k * fderiv ℝ η x (single j 1) := by
  have hgrad_sub : ∀ m : Fin 3, tsupport (fun x ↦ fderiv ℝ η x (single m 1)) ⊆ B :=
    fun m ↦ (tsupport_fderiv_apply_subset ℝ (single m 1)).trans hη_sub
  have hgrad_cs : ∀ m : Fin 3, HasCompactSupport (fun x ↦ fderiv ℝ η x (single m 1)) :=
    fun m ↦ hasCompactSupport_fderiv_apply hη_cs (single m 1)
  have hgrad_cd : ∀ m : Fin 3, ContDiff ℝ ∞ (fun x ↦ fderiv ℝ η x (single m 1)) :=
    fun m ↦ (hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hibp (a b : Fin 3) :
      ∫ x in B, G x i a * fderiv ℝ η x (single b 1) =
        -∫ x in B, w x i * fderiv ℝ (fun y ↦ fderiv ℝ η y (single b 1)) x (single a 1) := by
    have h := hasWeakVelGradOn_coord_ibp hB hw i a (hgrad_cd b) (hgrad_cs b) (hgrad_sub b)
    linarith
  rw [hibp j k, hibp k j]
  congr 1
  refine setIntegral_congr_fun hB.measurableSet fun x _ ↦ ?_
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ η y (single k 1)) x (single j 1) =
      fderiv ℝ (fderiv ℝ η) x (single j 1) (single k 1) := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (single k (1 : ℝ))).hasFDerivAt.comp x
      ((hη.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ fderiv ℝ η y (single k 1)) x = _ at hcomp
    rw [hcomp]; simp
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ η y (single j 1)) x (single k 1) =
      fderiv ℝ (fderiv ℝ η) x (single k 1) (single j 1) := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (single j (1 : ℝ))).hasFDerivAt.comp x
      ((hη.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ fderiv ℝ η y (single j 1)) x = _ at hcomp
    rw [hcomp]; simp
  rw [h1, h2, (hη.contDiffAt.isSymmSndFDerivAt (by simp)).eq (single j 1) (single k 1)]

private lemma integral_sq_pair_fderiv_eq {B : Set Vec3} (hB : IsOpen B)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hw : HasWeakVelGradOn B w G)
    (hw_lp : MemLp w 2 (volume.restrict B))
    (hG_lp : ∀ i j, MemLp (fun x ↦ G x i j) 2 (volume.restrict B))
    {η : Vec3 → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ B) :
    ∫ x in B, (w x 0 * G x 0 0 + w x 1 * G x 1 0) * fderiv ℝ η x (single 1 1) =
      ∫ x in B, (w x 0 * G x 0 1 + w x 1 * G x 1 1) * fderiv ℝ η x (single 0 1) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h22 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by rw [ENNReal.inv_two_add_inv_two]
  have hF := (hasWeakVelGradOn_iff_hasWeakFDerivOn hB).mp hw
  have hld (i j : Fin 3) : TauCeti.HasWeakLineDerivOn volume ⟨B, hB⟩
      (fun x ↦ w x i) (fun x ↦ G x i j) (single j 1) := by
    have h := (hF i).hasWeakLineDerivOn (single j 1)
    convert h using 1; ext x; rw [innerSL_apply_apply, PiLp.inner_apply]; simp
  have hwi (i : Fin 3) : MemLp (fun x ↦ w x i) 2 (volume.restrict B) :=
    (memLp_piLp_iff.mp hw_lp) i
  have hsq_ld (i j : Fin 3) : TauCeti.HasWeakLineDerivOn volume ⟨B, hB⟩
      (fun x ↦ w x i * w x i) (fun x ↦ 2 * (w x i * G x i j)) (single j 1) := by
    have h := (hld i j).bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
      (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h22 h22 h22
      (hld i j)
      (fun K _ hK ↦ (hwi i).mono_measure (Measure.restrict_mono hK le_rfl))
      (fun K _ hK ↦ (hG_lp i j).mono_measure (Measure.restrict_mono hK le_rfl))
      (fun K _ hK ↦ (hwi i).mono_measure (Measure.restrict_mono hK le_rfl))
      (fun K _ hK ↦ (hG_lp i j).mono_measure (Measure.restrict_mono hK le_rfl))
    convert h using 1
    · ext x; rfl
    · ext x
      simp only [ContinuousLinearMap.mul_apply']
      ring
  have hsum_ld (j : Fin 3) : TauCeti.HasWeakLineDerivOn volume ⟨B, hB⟩
      (fun x ↦ w x 0 * w x 0 + w x 1 * w x 1)
      (fun x ↦ 2 * (w x 0 * G x 0 j + w x 1 * G x 1 j)) (single j 1) := by
    convert (hsq_ld 0 j).add (hsq_ld 1 j) using 1
    ext x; dsimp only [Pi.add_apply]; ring
  have hstep (a b : Fin 3) :
      ∫ x in B, (w x 0 * G x 0 a + w x 1 * G x 1 a) * fderiv ℝ η x (single b 1) =
        -(2⁻¹) * ∫ x in B, (w x 0 * w x 0 + w x 1 * w x 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ η y (single b 1)) x (single a 1) := by
    let φ_fn : Vec3 → ℝ := fun y ↦ fderiv ℝ η y (single b 1)
    have hcd : ContDiff ℝ ∞ φ_fn := (hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hcs : HasCompactSupport φ_fn := hasCompactSupport_fderiv_apply hη_cs (single b 1)
    have hsub : tsupport φ_fn ⊆ B := (tsupport_fderiv_apply_subset ℝ (single b 1)).trans hη_sub
    let φ_tf : 𝓓(⟨B, hB⟩, ℝ) := ⟨φ_fn, hcd, hcs, hsub⟩
    have hibp := (hsum_ld a).integral_lineDeriv_smul_eq_neg_integral_smul φ_tf
    have hL_eq : ∫ x, lineDeriv ℝ (φ_tf : Vec3 → ℝ) x (single a 1) •
          (w x 0 * w x 0 + w x 1 * w x 1) =
        ∫ x in B, (w x 0 * w x 0 + w x 1 * w x 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ η y (single b 1)) x (single a 1) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : φ_fn =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hsub hm)
        change lineDeriv ℝ φ_fn x (single a 1) • (w x 0 * w x 0 + w x 1 * w x 1) = 0
        rw [((hcd.differentiable (by simp) x).lineDeriv_eq_fderiv), h0.fderiv_eq]; simp]
      refine setIntegral_congr_fun hB.measurableSet fun x _ ↦ ?_
      change lineDeriv ℝ φ_fn x (single a 1) * (w x 0 * w x 0 + w x 1 * w x 1) = _
      rw [((hcd.differentiable (by simp)) x).lineDeriv_eq_fderiv]; ring
    have hR_eq : ∫ x, (φ_tf : Vec3 → ℝ) x •
          (2 * (w x 0 * G x 0 a + w x 1 * G x 1 a)) =
        2 * ∫ x in B, (w x 0 * G x 0 a + w x 1 * G x 1 a) * fderiv ℝ η x (single b 1) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [φ_tf, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub hm)], ← integral_const_mul]
      refine setIntegral_congr_fun hB.measurableSet fun x _ ↦ ?_
      change fderiv ℝ η x (single b 1) * (2 * (w x 0 * G x 0 a + w x 1 * G x 1 a)) = _
      ring
    rw [hL_eq, hR_eq] at hibp
    linarith
  rw [hstep 0 1, hstep 1 0]
  congr 1
  refine setIntegral_congr_fun hB.measurableSet fun x _ ↦ ?_
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ η y (single 1 1)) x (single 0 1) =
      fderiv ℝ (fderiv ℝ η) x (single 0 1) (single 1 1) := by
    have hcomp :=
      ((ContinuousLinearMap.apply ℝ ℝ (single (1 : Fin 3) (1 : ℝ))).hasFDerivAt.comp x
        ((hη.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ fderiv ℝ η y (single 1 1)) x = _ at hcomp
    rw [hcomp]; simp
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ η y (single 0 1)) x (single 1 1) =
      fderiv ℝ (fderiv ℝ η) x (single 1 1) (single 0 1) := by
    have hcomp :=
      ((ContinuousLinearMap.apply ℝ ℝ (single (0 : Fin 3) (1 : ℝ))).hasFDerivAt.comp x
        ((hη.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ fderiv ℝ η y (single 0 1)) x = _ at hcomp
    rw [hcomp]; simp
  rw [h1, h2, (hη.contDiffAt.isSymmSndFDerivAt (by simp)).eq (single 0 1) (single 1 1)]

private lemma integrable_memLp_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : α → ℝ} (hf : MemLp f 2 μ) (hg_m : AEStronglyMeasurable g μ)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable (fun x ↦ f x * g x) μ :=
  ((hf.integrable one_le_two).norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg_m)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _))

/-- On $Q(0, 3/4)$, if $(v, q)$ is a suitable weak solution with $v_2 = 0$ a.e. and weak spatial
gradient $H$, then $\omega = H_{1,0} - H_{0,1}$ solves
$\int_{Q(0, 3/4)} \omega (\partial_t \theta + \Delta_x \theta + v_0 \partial_0 \theta +
v_1 \partial_1 \theta) = 0$ for every $\theta \in C_c^\infty(Q(0, 3/4))$. -/
theorem integral_vorticityComp_test_eq_zero {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0)
    {θ : Spacetime3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ parabolicCyl (0, 0) (3 / 4)) :
    ∫ z in parabolicCyl (0, 0) (3 / 4), vorticityComp H z *
      (deriv (fun s ↦ θ (z.1, s)) z.2 + Δ (fun x ↦ θ (x, z.2)) z.1 +
        v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
        v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1)) = 0 := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  have hB₃ : IsOpen B₃ := isOpen_euclidBall 0 (3 / 4)
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext z; simp [parabolicCyl_def, euclidBall_def, B₃, I₃, Q₃]
  have hQ₃_fin : volume Q₃ < ⊤ := volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have : IsFiniteMeasure (volume.restrict Q₃) := ⟨by simp [hQ₃_fin]⟩
  have : IsFiniteMeasure (volume.restrict B₃) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hv_m : AEStronglyMeasurable v (volume.restrict Q₃) := by
    rw [hQ₃_eq]; exact (isSuitableWeakSolutionOn_iff.mp hsw).2.2.1
  have hdiv : ∀ᵐ t ∂volume.restrict I₃, IsDistributionalDivFreeOn B₃ (fun x ↦ v (x, t)) :=
    (isSuitableWeakSolutionOn_iff.mp hsw).2.2.2.2.2.2.2.1
  have hprod : (volume : Measure Spacetime3).restrict Q₃ =
      (volume.restrict B₃).prod (volume.restrict I₃) := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hv2_prod : ∀ᵐ z ∂((volume.restrict B₃).prod (volume.restrict I₃)), v z 2 = 0 := by
    rwa [← hprod]
  have hv2_slice : ∀ᵐ t ∂volume.restrict I₃,
      (fun x ↦ v (x, t) 2) =ᵐ[volume.restrict B₃] 0 := by
    have hv2_swap : ∀ᵐ w ∂((volume.restrict I₃).prod (volume.restrict B₃)),
        v (w.2, w.1) 2 = 0 := by
      rw [← Measure.prod_swap (μ := volume.restrict I₃) (ν := volume.restrict B₃)] at hv2_prod
      exact ae_of_ae_map measurable_swap.aemeasurable hv2_prod
    exact (Measure.ae_ae_of_ae_prod hv2_swap).mono fun t ht ↦ ht
  have hH_prod : Integrable (fun z ↦ velGradNormSq (H z))
      ((volume.restrict B₃).prod (volume.restrict I₃)) := by rwa [IntegrableOn, hprod] at hH_int
  have hH_slice_int := ((integrable_prod_iff' hH_prod.aestronglyMeasurable).mp hH_prod).1
  have hv_bdd : HasSliceL2BoundOn v (0, 0) (3 / 4) :=
    ⟨_, hsw.2.2.2.2.2.2.2.2.choose_spec.choose_spec.1, by
      simpa only [zero_sub] using hslice.mono fun t ⟨hm, hle, _⟩ ↦ ⟨hm, hle⟩⟩
  have hv_103 : IntegrableOn (fun z ↦ ‖v z‖ ^ (10 / 3 : ℝ)) Q₃ volume :=
    integrableOn_parabolicCyl_norm_rpow_ten_div_three (by norm_num) hv_m hv_bdd hH_int (by
      simpa only [zero_sub] using hslice.mono fun t ⟨_, _, hw⟩ ↦ hw)
  have hv_2 : MemLp v 2 (volume.restrict Q₃) := by
    have hm103 : MemLp v (ENNReal.ofReal (10 / 3)) (volume.restrict Q₃) :=
      (integrable_norm_rpow_iff hv_m (by norm_num) ENNReal.ofReal_ne_top).mp
        (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact hv_103)
    simpa using hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 10 / 3))
  have hH_2 (i j : Fin 3) : MemLp (fun z ↦ H z i j) 2 (volume.restrict Q₃) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr (hH_int.mono' ?_ ?_)
    · exact ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hH_meas
    · exact (((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
        hH_meas).pow 2
    · filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hω_2 : MemLp (vorticityComp H) 2 (volume.restrict Q₃) := (hH_2 1 0).sub (hH_2 0 1)
  let d0 : Spacetime3 → ℝ := fun z ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1)
  let d1 : Spacetime3 → ℝ := fun z ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1)
  let ψ : Spacetime3 → Vec3 := fun z ↦ WithLp.toLp 2 ![d1 z, -d0 z, 0]
  have hd0_cd : ContDiff ℝ ∞ d0 := contDiff_fderiv_slice_fst hθ (single 0 1)
  have hd1_cd : ContDiff ℝ ∞ d1 := contDiff_fderiv_slice_fst hθ (single 1 1)
  have hd0_cs : HasCompactSupport d0 := hasCompactSupport_fderiv_slice_fst hθ_cs (single 0 1)
  have hd1_cs : HasCompactSupport d1 := hasCompactSupport_fderiv_slice_fst hθ_cs (single 1 1)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr
      fun j ↦ by fin_cases j; exacts [hd1_cd, hd0_cd.neg, contDiff_const])
  have hψ_cs : HasCompactSupport ψ := by
    refine hθ_cs.mono' fun z hz ↦ ?_
    by_contra hnot
    have h0 : θ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have h0s : (fun x ↦ θ (x, z.2)) =ᶠ[𝓝 z.1] 0 :=
      (continuousAt_id.prodMk continuousAt_const).eventually h0
    have hfd0 : fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 = 0 := h0s.fderiv_eq.trans (by simp)
    exact hz (by ext j; fin_cases j <;> simp [ψ, d0, d1, hfd0])
  have hψ_sub : tsupport ψ ⊆ B₃ ×ˢ I₃ := by
    have ht1 : tsupport d1 ⊆ Q₃ := (tsupport_fderiv_slice_fst_sub (single 1 1)).trans hθ_sub
    have ht0 : tsupport d0 ⊆ Q₃ := (tsupport_fderiv_slice_fst_sub (single 0 1)).trans hθ_sub
    intro z hz
    by_contra hnot
    have heq0 : ψ =ᶠ[𝓝 z] 0 := by
      have h1 : d1 =ᶠ[𝓝 z] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hnot (hQ₃_eq ▸ ht1 hm)
      have h0 : d0 =ᶠ[𝓝 z] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hnot (hQ₃_eq ▸ ht0 hm)
      filter_upwards [h1, h0] with w hw1 hw0
      ext j; fin_cases j <;> simp [ψ, hw1, hw0]
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq0) hz
  have hψ_div0 (z : Spacetime3) : spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0 := by
    rw [spatialDiv_apply, Fin.sum_univ_three]
    have hp0 : (fun y ↦ ψ (y, z.2) 0) = fun y ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) y (single 1 1) :=
      rfl
    have hp1 : (fun y ↦ ψ (y, z.2) 1) = fun y ↦ -fderiv ℝ (fun x ↦ θ (x, z.2)) y (single 0 1) :=
      rfl
    have hp2 : (fun y ↦ ψ (y, z.2) 2) = fun _ ↦ (0 : ℝ) := rfl
    have hneg : fderiv ℝ (fun y ↦ -fderiv ℝ (fun x ↦ θ (x, z.2)) y (single 0 1)) z.1 (single 1 1) =
        -fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) y (single 0 1)) z.1 (single 1 1) := by
      have hd : HasFDerivAt (fun y ↦ -fderiv ℝ (fun x ↦ θ (x, z.2)) y (single 0 1))
          (-fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) y (single 0 1)) z.1) z.1 :=
        ((((contDiff_slice_fst hθ z.2).fderiv_right (m := ∞) (by simp)).clm_apply
          contDiff_const).differentiable (by simp) z.1).hasFDerivAt.neg
      rw [hd.fderiv]; simp
    rw [hp0, hp1, hp2, hneg]; simp
    linarith [fderiv_slice_fst_symm hθ z.1 z.2 (single 0 1) (single 1 1)]
  have hmom_ψ := (hmom ψ hψ_cd hψ_cs hψ_sub).2
  simp_rw [hψ_div0, mul_zero, sub_zero] at hmom_ψ
  have hbound_bdd : ∀ (f : Spacetime3 → ℝ), Continuous f → HasCompactSupport f →
      ∃ C : ℝ, ∀ z, |f z| ≤ C := fun f hc hcs ↦ by
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc
    exact ⟨C, fun z ↦ by simpa [Real.norm_eq_abs] using hC z⟩
  have hint_prod (f g : Spacetime3 → ℝ) (hf : MemLp f 2 (volume.restrict Q₃))
      (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
      IntegrableOn (fun z ↦ f z * g z) Q₃ volume := by
    obtain ⟨C, hC⟩ := hbound_bdd g hg_cd.continuous hg_cs
    exact integrable_memLp_mul_bdd hf hg_cd.continuous.aestronglyMeasurable hC
  have hint_vv (i j : Fin 3) (g : Spacetime3 → ℝ) (hg_cd : ContDiff ℝ ∞ g)
      (hg_cs : HasCompactSupport g) :
      IntegrableOn (fun z ↦ v z i * v z j * g z) Q₃ volume := by
    obtain ⟨C, hC⟩ := hbound_bdd g hg_cd.continuous hg_cs
    have hvi : MemLp (fun z ↦ v z i) 2 (volume.restrict Q₃) := (memLp_piLp_iff.mp hv_2) i
    have hvj : MemLp (fun z ↦ v z j) 2 (volume.restrict Q₃) := (memLp_piLp_iff.mp hv_2) j
    have hij : IntegrableOn (fun z ↦ v z i * v z j) Q₃ volume := hvi.integrable_mul hvj
    exact (hij.norm.const_mul C).mono'
      ((hvi.aestronglyMeasurable.mul hvj.aestronglyMeasurable).mul
        hg_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _))
  have hdt_cd : ContDiff ℝ ∞ (timeDerivSpacetime ψ) := by
    have heq : timeDerivSpacetime ψ = fun z ↦ fderiv ℝ ψ z (0, 1) :=
      funext fun z ↦ deriv_slice_snd (hψ_cd.differentiable (by simp) z)
    rw [heq]; exact (hψ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdt_cs : HasCompactSupport (timeDerivSpacetime ψ) :=
    hψ_cs.mono' fun z hz ↦ by
      by_contra hnot
      have hev : (fun s ↦ ψ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
        (continuousAt_const.prodMk continuousAt_id).eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)
      exact hz (by simp [timeDerivSpacetime_apply, hev.deriv_eq])
  have hvg_cd (i j : Fin 3) : ContDiff ℝ ∞ (fun z ↦ spatialVelGrad ψ z i j) := by
    have heq : (fun z ↦ spatialVelGrad ψ z i j) =
        fun z ↦ fderiv ℝ (fun y ↦ ψ y i) z (single j 1, 0) :=
      funext fun z ↦ by
        have hcomp := fderiv_slice_fst
          (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψ_cd).differentiable (by simp) z) (single j 1)
        have hm : ∇ (fun x ↦ ψ (x, z.2) i) z.1 j =
            ⟪∇ (fun x ↦ ψ (x, z.2) i) z.1, single j (1 : ℝ)⟫ := by rw [PiLp.inner_apply]; simp
        rw [spatialVelGrad_apply, hm, inner_gradient_left]
        change fderiv ℝ (fun x ↦ (proj i : Vec3 →L[ℝ] ℝ) (ψ (x, z.2))) z.1 (single j 1) = _
        simp only [Function.comp_apply] at hcomp
        rw [hcomp]; rfl
    rw [heq]
    exact (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψ_cd).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const
  have hvg_cs (i j : Fin 3) : HasCompactSupport (fun z ↦ spatialVelGrad ψ z i j) :=
    hψ_cs.mono' fun z hz ↦ by
      by_contra hnot
      have h0 : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
        ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)).mono fun _ hy ↦ by
            dsimp only [Pi.zero_apply, id_eq] at hy
            simp [hy]
      have hm : ∇ (fun x ↦ ψ (x, z.2) i) z.1 j =
          ⟪∇ (fun x ↦ ψ (x, z.2) i) z.1, single j (1 : ℝ)⟫ := by rw [PiLp.inner_apply]; simp
      exact hz (by
        dsimp only
        rw [spatialVelGrad_apply, hm, inner_gradient_left]
        change fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 (single j 1) = 0
        rw [h0.fderiv_eq]; simp)
  have hint1 : IntegrableOn (fun z ↦ -⟪v z, timeDerivSpacetime ψ z⟫) Q₃ volume := by
    have heq : (fun z ↦ -⟪v z, timeDerivSpacetime ψ z⟫) =
        fun z ↦ -(∑ i : Fin 3, v z i * timeDerivSpacetime ψ z i) := funext fun z ↦ by
      rw [PiLp.inner_apply]; simp [mul_comm]
    rw [heq]
    have hterm (i : Fin 3) :=
      hint_prod (fun z ↦ v z i) (fun z ↦ timeDerivSpacetime ψ z i) ((memLp_piLp_iff.mp hv_2) i)
        ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hdt_cd)
        (hdt_cs.comp_left (g := fun u : Vec3 ↦ u i) rfl)
    have hsum : IntegrableOn (fun z ↦ ∑ i : Fin 3, v z i * timeDerivSpacetime ψ z i) Q₃ volume := by
      simp_rw [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    exact hsum.neg
  have hint2 : IntegrableOn (fun z ↦ velGradPairing (H z) (spatialVelGrad ψ z)) Q₃ volume := by
    have heq : (fun z ↦ velGradPairing (H z) (spatialVelGrad ψ z)) =
        fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, H z i j * spatialVelGrad ψ z i j :=
      funext fun z ↦ velGradPairing_apply _ _
    rw [heq]
    have hterm (i j : Fin 3) :=
      hint_prod (fun z ↦ H z i j) (fun z ↦ spatialVelGrad ψ z i j)
        (hH_2 i j) (hvg_cd i j) (hvg_cs i j)
    have hrow (i : Fin 3) : IntegrableOn
        (fun z ↦ ∑ j : Fin 3, H z i j * spatialVelGrad ψ z i j) Q₃ volume :=
      integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
    exact integrable_finsetSum Finset.univ fun i _ ↦ hrow i
  have hint3 : IntegrableOn (fun z ↦ convPairing (v z) (spatialVelGrad ψ z)) Q₃ volume := by
    have heq : (fun z ↦ convPairing (v z) (spatialVelGrad ψ z)) =
        fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, v z i * v z j * spatialVelGrad ψ z i j :=
      funext fun z ↦ convPairing_apply _ _
    rw [heq]
    have hterm (i j : Fin 3) :=
      hint_vv i j (fun z ↦ spatialVelGrad ψ z i j) (hvg_cd i j) (hvg_cs i j)
    have hrow (i : Fin 3) : IntegrableOn
        (fun z ↦ ∑ j : Fin 3, v z i * v z j * spatialVelGrad ψ z i j) Q₃ volume :=
      integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
    exact integrable_finsetSum Finset.univ fun i _ ↦ hrow i
  rw [← hQ₃_eq] at hmom_ψ
  have hmom_split : ∫ z in Q₃, ((-⟪v z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (H z) (spatialVelGrad ψ z)) -
      convPairing (v z) (spatialVelGrad ψ z)) =
      (∫ z in Q₃, -⟪v z, timeDerivSpacetime ψ z⟫) +
        (∫ z in Q₃, velGradPairing (H z) (spatialVelGrad ψ z)) -
        (∫ z in Q₃, convPairing (v z) (spatialVelGrad ψ z)) := by
    have h12 : IntegrableOn
        (fun z ↦ -⟪v z, timeDerivSpacetime ψ z⟫ + velGradPairing (H z) (spatialVelGrad ψ z))
        Q₃ volume := hint1.add hint2
    have h1 := integral_add hint1 hint2
    have h2 := integral_sub h12 hint3
    rw [h1] at h2
    exact h2
  rw [hmom_split] at hmom_ψ
  have hdt_θ_cd := contDiff_deriv_slice_snd hθ
  have hdt_θ_cs : HasCompactSupport (fun z : Spacetime3 ↦ deriv (fun s ↦ θ (z.1, s)) z.2) :=
    hθ_cs.mono' fun z hz ↦ by
      by_contra hnot
      have hsl : (fun s ↦ θ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
        (continuousAt_const.prodMk continuousAt_id).eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)
      exact hz (by simp [hsl.deriv_eq])
  have hdt_θ_sub : tsupport (fun z : Spacetime3 ↦ deriv (fun s ↦ θ (z.1, s)) z.2) ⊆ Q₃ :=
    tsupport_deriv_slice_snd_sub.trans hθ_sub
  have hint_ω_dt : IntegrableOn
      (fun z ↦ vorticityComp H z * deriv (fun s ↦ θ (z.1, s)) z.2) Q₃ volume :=
    hint_prod (vorticityComp H) _ hω_2 hdt_θ_cd hdt_θ_cs
  have hterm1 : ∫ z in Q₃, -⟪v z, timeDerivSpacetime ψ z⟫ =
      -∫ z in Q₃, vorticityComp H z * deriv (fun s ↦ θ (z.1, s)) z.2 := by
    have hint1_p : Integrable (fun z ↦ -⟪v z, timeDerivSpacetime ψ z⟫)
        ((volume.restrict B₃).prod (volume.restrict I₃)) := by rwa [IntegrableOn, hprod] at hint1
    have hintR_p : Integrable (fun z ↦ vorticityComp H z * deriv (fun s ↦ θ (z.1, s)) z.2)
        ((volume.restrict B₃).prod (volume.restrict I₃)) := by
      rwa [IntegrableOn, hprod] at hint_ω_dt
    rw [hprod, integral_prod_symm _ hint1_p, integral_prod_symm _ hintR_p, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hslice, hH_slice_int] with t ⟨hlp_v, _, hw⟩ hint_t
    have hH_sl := memLp_velGrad_of_hasWeakVelGradOn hw hint_t
    let η : Vec3 → ℝ := fun x ↦ deriv (fun s ↦ θ (x, s)) t
    have hη_cd : ContDiff ℝ ∞ η := hdt_θ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hη_cs : HasCompactSupport η := hasCompactSupport_slice_fst hdt_θ_cs t
    have hη_sub : tsupport η ⊆ B₃ := fun x hx ↦ by
      have hx' : (x, t) ∈ tsupport (fun z : Spacetime3 ↦ deriv (fun s ↦ θ (z.1, s)) z.2) := by
        by_contra hnot
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.Eventually.mono
            ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnot))
            fun _ h ↦ h)) hx
      have hmem : (x, t) ∈ B₃ ×ˢ I₃ := hQ₃_eq ▸ hdt_θ_sub hx'
      exact hmem.1
    have hev0 := hasWeakVelGradOn_coord_ibp hB₃ hw 0 1 hη_cd hη_cs hη_sub
    have hev1 := hasWeakVelGradOn_coord_ibp hB₃ hw 1 0 hη_cd hη_cs hη_sub
    have hpt : (fun x : Vec3 ↦ -⟪v (x, t), timeDerivSpacetime ψ (x, t)⟫) =
        fun x ↦ -(v (x, t) 0 * fderiv ℝ η x (single 1 1)) +
          v (x, t) 1 * fderiv ℝ η x (single 0 1) := funext fun x ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      have hψ_sl : ContDiff ℝ ∞ (fun s ↦ ψ (x, s)) :=
        hψ_cd.comp (contDiff_const.prodMk contDiff_id)
      have hd0_t : timeDerivSpacetime ψ (x, t) 0 = fderiv ℝ η x (single 1 1) := by
        have hd := (hψ_sl.differentiable (by simp) t).hasDerivAt
        have hc := ((proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd).deriv
        change (proj 0 : Vec3 →L[ℝ] ℝ) (deriv (fun s ↦ ψ (x, s)) t) = _
        rw [← hc]
        change deriv (fun s ↦ fderiv ℝ (fun y ↦ θ (y, s)) x (single 1 1)) t = _
        rw [deriv_fderiv_slice_comm hθ x t (single 1 1)]
      have hd1_t : timeDerivSpacetime ψ (x, t) 1 = -fderiv ℝ η x (single 0 1) := by
        have hd := (hψ_sl.differentiable (by simp) t).hasDerivAt
        have hc := ((proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd).deriv
        change (proj 1 : Vec3 →L[ℝ] ℝ) (deriv (fun s ↦ ψ (x, s)) t) = _
        rw [← hc]
        have hd0 : HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ θ (y, s)) x (single 0 1))
            (deriv (fun s ↦ fderiv ℝ (fun y ↦ θ (y, s)) x (single 0 1)) t) t :=
          ((hd0_cd.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable
            (by simp) t).hasDerivAt.deriv ▸
            ((hd0_cd.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable
              (by simp) t).hasDerivAt
        change deriv (fun s ↦ -fderiv ℝ (fun y ↦ θ (y, s)) x (single 0 1)) t = _
        rw [show (fun s ↦ -fderiv ℝ (fun y ↦ θ (y, s)) x (single 0 1)) =
            -(fun s ↦ fderiv ℝ (fun y ↦ θ (y, s)) x (single 0 1)) from rfl,
          hd0.neg.deriv, deriv_fderiv_slice_comm hθ x t (single 0 1)]
      have hd2_t : timeDerivSpacetime ψ (x, t) 2 = 0 := by
        have hd := (hψ_sl.differentiable (by simp) t).hasDerivAt
        have hc := ((proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd).deriv
        change (proj 2 : Vec3 →L[ℝ] ℝ) (deriv (fun s ↦ ψ (x, s)) t) = _
        rw [← hc]
        change deriv (fun _ : ℝ ↦ (0 : ℝ)) t = 0
        simp
      change -(timeDerivSpacetime ψ (x, t) 0 * v (x, t) 0 +
        timeDerivSpacetime ψ (x, t) 1 * v (x, t) 1 +
        timeDerivSpacetime ψ (x, t) 2 * v (x, t) 2) = _
      rw [hd0_t, hd1_t, hd2_t]; ring
    have hi0 : IntegrableOn (fun x ↦ v (x, t) 0 * fderiv ℝ η x (single 1 1)) B₃ volume := by
      obtain ⟨C, hC⟩ :=
        (hasCompactSupport_fderiv_apply hη_cs (single 1 1)).exists_bound_of_continuous
          ((hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      exact integrable_memLp_mul_bdd ((memLp_piLp_iff.mp hlp_v) 0) (by fun_prop)
        (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    have hi1 : IntegrableOn (fun x ↦ v (x, t) 1 * fderiv ℝ η x (single 0 1)) B₃ volume := by
      obtain ⟨C, hC⟩ :=
        (hasCompactSupport_fderiv_apply hη_cs (single 0 1)).exists_bound_of_continuous
          ((hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      exact integrable_memLp_mul_bdd ((memLp_piLp_iff.mp hlp_v) 1) (by fun_prop)
        (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    obtain ⟨Cη, hCη⟩ := hη_cs.exists_bound_of_continuous hη_cd.continuous
    have hiH0 : IntegrableOn (fun x ↦ H (x, t) 0 1 * η x) B₃ volume :=
      integrable_memLp_mul_bdd (hH_sl 0 1) hη_cd.continuous.aestronglyMeasurable
        (fun x ↦ by simpa [Real.norm_eq_abs] using hCη x)
    have hiH1 : IntegrableOn (fun x ↦ H (x, t) 1 0 * η x) B₃ volume :=
      integrable_memLp_mul_bdd (hH_sl 1 0) hη_cd.continuous.aestronglyMeasurable
        (fun x ↦ by simpa [Real.norm_eq_abs] using hCη x)
    have hptR : (fun x : Vec3 ↦ vorticityComp H (x, t) * η x) =
        fun x ↦ H (x, t) 1 0 * η x - H (x, t) 0 1 * η x := funext fun x ↦ by
      rw [vorticityComp_apply]; ring
    have hadd := integral_add hi0.neg hi1
    have hsub := integral_sub hiH1 hiH0
    have heqL : ∫ x in B₃, (-(v (x, t) 0 * fderiv ℝ η x (single 1 1)) +
          v (x, t) 1 * fderiv ℝ η x (single 0 1)) =
        -(∫ x in B₃, v (x, t) 0 * fderiv ℝ η x (single 1 1)) +
          (∫ x in B₃, v (x, t) 1 * fderiv ℝ η x (single 0 1)) := by
      dsimp only [Pi.add_apply, Pi.neg_apply] at hadd
      rw [hadd, integral_neg]
    have heqR : (∫ x in B₃, (H (x, t) 1 0 * η x - H (x, t) 0 1 * η x)) =
        (∫ x in B₃, H (x, t) 1 0 * η x) - (∫ x in B₃, H (x, t) 0 1 * η x) := hsub
    rw [hpt, heqL, hev0, hev1, hptR, heqR]
    ring
  have hlap_cd : ContDiff ℝ ∞ (fun z : Spacetime3 ↦ Δ (fun x ↦ θ (x, z.2)) z.1) := by
    have heq : (fun z : Spacetime3 ↦ Δ (fun x ↦ θ (x, z.2)) z.1) = fun z ↦
        ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ θ y (single j 1, 0)) z (single j 1, 0) := by
      ext z
      have hcd_sl : ContDiff ℝ ∞ (fun x ↦ θ (x, z.2)) :=
        hθ.comp (contDiff_id.prodMk contDiff_const)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        ((hcd_sl.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z.1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply]
      have hsub : (fun y ↦ fderiv ℝ (fun x ↦ θ (x, z.2)) y (single j 1)) =
          fun y ↦ fderiv ℝ θ (y, z.2) (single j 1, 0) :=
        funext fun y ↦ fderiv_slice_fst (hθ.differentiable (by simp) (y, z.2)) (single j 1)
      rw [hsub]
      exact fderiv_slice_fst
        (((hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
          (by simp) z) (single j 1)
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      (((hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const
  have hlap_cs : HasCompactSupport (fun z : Spacetime3 ↦ Δ (fun x ↦ θ (x, z.2)) z.1) :=
    hθ_cs.mono' fun z hz ↦ by
      by_contra hnot
      have h0 : (fun x ↦ θ (x, z.2)) =ᶠ[𝓝 z.1] 0 :=
        (continuousAt_id.prodMk continuousAt_const).eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)
      have h0d : fderiv ℝ (fun x ↦ θ (x, z.2)) =ᶠ[𝓝 z.1] 0 :=
        h0.fderiv.trans (Eventually.of_forall fun _ ↦ by simp)
      exact hz (by simp [TauCeti.laplacian_eq_traceL, h0d.fderiv_eq])
  have hint_ω_lap : IntegrableOn
      (fun z ↦ vorticityComp H z * Δ (fun x ↦ θ (x, z.2)) z.1) Q₃ volume :=
    hint_prod (vorticityComp H) _ hω_2 hlap_cd hlap_cs
  have hterm2 : ∫ z in Q₃, velGradPairing (H z) (spatialVelGrad ψ z) =
      -∫ z in Q₃, vorticityComp H z * Δ (fun x ↦ θ (x, z.2)) z.1 := by
    have hint2_p : Integrable (fun z ↦ velGradPairing (H z) (spatialVelGrad ψ z))
        ((volume.restrict B₃).prod (volume.restrict I₃)) := by rwa [IntegrableOn, hprod] at hint2
    have hintR_p : Integrable (fun z ↦ vorticityComp H z * Δ (fun x ↦ θ (x, z.2)) z.1)
        ((volume.restrict B₃).prod (volume.restrict I₃)) := by
      rwa [IntegrableOn, hprod] at hint_ω_lap
    rw [hprod, integral_prod_symm _ hint2_p, integral_prod_symm _ hintR_p, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hslice, hH_slice_int] with t ⟨_, _, hw⟩ hint_t
    have hH_sl := memLp_velGrad_of_hasWeakVelGradOn hw hint_t
    let θ_sl : Vec3 → ℝ := fun x ↦ θ (x, t)
    have hθ_sl_cd : ContDiff ℝ ∞ θ_sl := hθ.comp (contDiff_id.prodMk contDiff_const)
    have hθ_sl_cs : HasCompactSupport θ_sl := hasCompactSupport_slice_fst hθ_cs t
    have hθ_sl_sub : tsupport θ_sl ⊆ B₃ := fun x hx ↦ by
      have hx' : (x, t) ∈ tsupport θ := by
        by_contra hnot
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.Eventually.mono
            ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnot))
            fun _ h ↦ h)) hx
      have hmem : (x, t) ∈ B₃ ×ˢ I₃ := hQ₃_eq ▸ hθ_sub hx'
      exact hmem.1
    let d_sl : Fin 3 → Vec3 → ℝ := fun j x ↦ fderiv ℝ θ_sl x (single j 1)
    have hd_cd (j : Fin 3) : ContDiff ℝ ∞ (d_sl j) :=
      (hθ_sl_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hd_cs (j : Fin 3) : HasCompactSupport (d_sl j) :=
      hasCompactSupport_fderiv_apply hθ_sl_cs (single j 1)
    have hd_sub (j : Fin 3) : tsupport (d_sl j) ⊆ B₃ :=
      (tsupport_fderiv_apply_subset ℝ (single j 1)).trans hθ_sl_sub
    have hint_pair (i a j b : Fin 3) : IntegrableOn
        (fun x ↦ H (x, t) i a * fderiv ℝ (d_sl j) x (single b 1)) B₃ volume := by
      obtain ⟨C, hC⟩ :=
        (hasCompactSupport_fderiv_apply (hd_cs j) (single b 1)).exists_bound_of_continuous
          (((hd_cd j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      exact integrable_memLp_mul_bdd (hH_sl i a) (by fun_prop)
        (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    have hvg_eq (x : Vec3) : velGradPairing (H (x, t)) (spatialVelGrad ψ (x, t)) =
        ∑ j : Fin 3, (H (x, t) 0 j * fderiv ℝ (d_sl j) x (single 1 1) -
          H (x, t) 1 j * fderiv ℝ (d_sl j) x (single 0 1)) := by
      rw [velGradPairing_apply, Fin.sum_univ_three]
      have hrow0 (j : Fin 3) : spatialVelGrad ψ (x, t) 0 j = fderiv ℝ (d_sl j) x (single 1 1) := by
        have hm : ∇ (fun y ↦ ψ (y, t) 0) x j = ⟪∇ (fun y ↦ ψ (y, t) 0) x, single j (1 : ℝ)⟫ := by
          rw [PiLp.inner_apply]; simp
        rw [spatialVelGrad_apply, hm, inner_gradient_left]
        change fderiv ℝ (fun y ↦ fderiv ℝ θ_sl y (single 1 1)) x (single j 1) =
          fderiv ℝ (fun y ↦ fderiv ℝ θ_sl y (single j 1)) x (single 1 1)
        exact fderiv_slice_fst_symm hθ x t (single 1 1) (single j 1)
      have hrow1 (j : Fin 3) : spatialVelGrad ψ (x, t) 1 j = -fderiv ℝ (d_sl j) x (single 0 1) := by
        have hm : ∇ (fun y ↦ ψ (y, t) 1) x j = ⟪∇ (fun y ↦ ψ (y, t) 1) x, single j (1 : ℝ)⟫ := by
          rw [PiLp.inner_apply]; simp
        rw [spatialVelGrad_apply, hm, inner_gradient_left]
        have hneg : fderiv ℝ (fun y ↦ -fderiv ℝ θ_sl y (single 0 1)) x (single j 1) =
            -fderiv ℝ (fun y ↦ fderiv ℝ θ_sl y (single 0 1)) x (single j 1) := by
          have hd := ((hd_cd 0).differentiable (by simp) x).hasFDerivAt.neg
          change fderiv ℝ (-d_sl 0) x (single j 1) = _
          rw [hd.fderiv]; simp [d_sl]
        change fderiv ℝ (fun y ↦ -fderiv ℝ θ_sl y (single 0 1)) x (single j 1) = _
        rw [hneg, fderiv_slice_fst_symm hθ x t (single 0 1) (single j 1)]
      have hrow2 (j : Fin 3) : spatialVelGrad ψ (x, t) 2 j = 0 := by
        have hm : ∇ (fun y ↦ ψ (y, t) 2) x j = ⟪∇ (fun y ↦ ψ (y, t) 2) x, single j (1 : ℝ)⟫ := by
          rw [PiLp.inner_apply]; simp
        rw [spatialVelGrad_apply, hm, inner_gradient_left]
        change fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) x (single j 1) = 0; simp
      simp only [hrow0, hrow1, hrow2, mul_zero, Finset.sum_const_zero, add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hlap_eq (x : Vec3) : vorticityComp H (x, t) * Δ θ_sl x =
        ∑ j : Fin 3, (H (x, t) 1 0 * fderiv ℝ (d_sl j) x (single j 1) -
          H (x, t) 0 1 * fderiv ℝ (d_sl j) x (single j 1)) := by
      rw [vorticityComp_apply, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
        (EuclideanSpace.basisFun (Fin 3) ℝ)
        ((hθ_sl_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply]
      dsimp only [d_sl]
      ring
    have hL_eq : (fun x ↦ velGradPairing (H (x, t)) (spatialVelGrad ψ (x, t))) =
        fun x ↦ ∑ j : Fin 3, (H (x, t) 0 j * fderiv ℝ (d_sl j) x (single 1 1) -
          H (x, t) 1 j * fderiv ℝ (d_sl j) x (single 0 1)) := funext hvg_eq
    have hR_eq : (fun x ↦ vorticityComp H (x, t) * Δ θ_sl x) =
        fun x ↦ ∑ j : Fin 3, (H (x, t) 1 0 * fderiv ℝ (d_sl j) x (single j 1) -
          H (x, t) 0 1 * fderiv ℝ (d_sl j) x (single j 1)) := funext hlap_eq
    have hiL (j : Fin 3) : IntegrableOn
        (fun x ↦ H (x, t) 0 j * fderiv ℝ (d_sl j) x (single 1 1) -
          H (x, t) 1 j * fderiv ℝ (d_sl j) x (single 0 1)) B₃ volume :=
      (hint_pair 0 j j 1).sub (hint_pair 1 j j 0)
    have hiR (j : Fin 3) : IntegrableOn
        (fun x ↦ H (x, t) 1 0 * fderiv ℝ (d_sl j) x (single j 1) -
          H (x, t) 0 1 * fderiv ℝ (d_sl j) x (single j 1)) B₃ volume :=
      (hint_pair 1 0 j j).sub (hint_pair 0 1 j j)
    rw [hL_eq, hR_eq]
    rw [integral_finsetSum _ (fun j _ ↦ hiL j),
      integral_finsetSum _ (fun j _ ↦ hiR j),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sub (hint_pair 0 j j 1) (hint_pair 1 j j 0),
      integral_sub (hint_pair 1 0 j j) (hint_pair 0 1 j j),
      weakVelGrad_hessian_swap hB₃ hw 0 j 1 (hd_cd j) (hd_cs j) (hd_sub j),
      weakVelGrad_hessian_swap hB₃ hw 1 j 0 (hd_cd j) (hd_cs j) (hd_sub j)]
    ring
  have hconv_prod : IntegrableOn (fun z ↦ vorticityComp H z *
      (v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
       v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1))) Q₃ volume := by
    have heq : (fun z ↦ vorticityComp H z *
        (v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
         v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1))) =
        fun z ↦ (v z 0 * vorticityComp H z) * d0 z + (v z 1 * vorticityComp H z) * d1 z :=
      funext fun z ↦ by ring
    rw [heq]
    have hmul_int (i : Fin 3) (g : Spacetime3 → ℝ) (hg_cd : ContDiff ℝ ∞ g)
        (hg_cs : HasCompactSupport g) :
        IntegrableOn (fun z ↦ (v z i * vorticityComp H z) * g z) Q₃ volume := by
      obtain ⟨C, hC⟩ := hbound_bdd g hg_cd.continuous hg_cs
      have hvo := ((memLp_piLp_iff.mp hv_2) i).integrable_mul hω_2
      exact (hvo.norm.const_mul C).mono'
        ((((memLp_piLp_iff.mp hv_2) i).aestronglyMeasurable.mul hω_2.aestronglyMeasurable).mul
          hg_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _))
    exact (hmul_int 0 d0 hd0_cd hd0_cs).add (hmul_int 1 d1 hd1_cd hd1_cs)
  have hterm3 : ∫ z in Q₃, convPairing (v z) (spatialVelGrad ψ z) =
      ∫ z in Q₃, vorticityComp H z *
        (v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
         v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1)) := by
    have hint3_p : Integrable (fun z ↦ convPairing (v z) (spatialVelGrad ψ z))
        ((volume.restrict B₃).prod (volume.restrict I₃)) := by rwa [IntegrableOn, hprod] at hint3
    have hintR_p : Integrable (fun z ↦ vorticityComp H z *
        (v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
         v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1)))
        ((volume.restrict B₃).prod (volume.restrict I₃)) := by
      rwa [IntegrableOn, hprod] at hconv_prod
    rw [hprod, integral_prod_symm _ hint3_p, integral_prod_symm _ hintR_p]
    refine integral_congr_ae ?_
    filter_upwards [hdiv, hslice, hH_slice_int, hv2_slice] with t hdiv_t ⟨hlp_v, _, hw⟩
        hint_t hv2_t
    have hH_sl := memLp_velGrad_of_hasWeakVelGradOn hw hint_t
    let θ_sl : Vec3 → ℝ := fun x ↦ θ (x, t)
    have hθ_sl_cd : ContDiff ℝ ∞ θ_sl := hθ.comp (contDiff_id.prodMk contDiff_const)
    have hθ_sl_cs : HasCompactSupport θ_sl := hasCompactSupport_slice_fst hθ_cs t
    have hθ_sl_sub : tsupport θ_sl ⊆ B₃ := fun x hx ↦ by
      have hx' : (x, t) ∈ tsupport θ := by
        by_contra hnot
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.Eventually.mono
            ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnot))
            fun _ h ↦ h)) hx
      have hmem : (x, t) ∈ B₃ ×ˢ I₃ := hQ₃_eq ▸ hθ_sub hx'
      exact hmem.1
    let ψ_sl : Vec3 → Vec3 := fun x ↦ ψ (x, t)
    have hψ_sl_cd : ContDiff ℝ ∞ ψ_sl := hψ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hψ_sl_cs : HasCompactSupport ψ_sl := by
      refine hθ_sl_cs.mono' fun x hx ↦ ?_
      by_contra hnot
      have h0 : θ_sl =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hx (by
        ext j
        have hfd : fderiv ℝ (fun y ↦ θ (y, t)) x = 0 := by
          change fderiv ℝ θ_sl x = 0; rw [h0.fderiv_eq]; simp
        fin_cases j <;> simp [ψ_sl, ψ, d0, d1, hfd])
    have hψ_sl_sub : tsupport ψ_sl ⊆ B₃ := fun x hx ↦ by
      have hx' : (x, t) ∈ tsupport ψ := by
        by_contra hnot
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.Eventually.mono
            ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnot))
            fun _ h ↦ h)) hx
      exact (hQ₃_eq ▸ hψ_sub hx').1
    have hibp := integral_convPairing_eq_neg_integral_inner_convectiveForce hB₃ hdiv_t hw hlp_v
      hH_sl hψ_sl_cd hψ_sl_cs hψ_sl_sub
    have hconv_eq : (fun x ↦ convPairing (v (x, t)) (spatialVelGrad ψ (x, t))) =
        fun x ↦ convPairing (v (x, t)) (fun i j ↦ ∇ (fun y ↦ ψ_sl y i) x j) := rfl
    rw [hconv_eq, hibp]
    have hcf_ae : (fun x ↦ ⟪sliceConvectiveForce (fun y ↦ v (y, t)) (fun y ↦ H (y, t)) x,
          ψ_sl x⟫) =ᵐ[volume.restrict B₃]
        fun x ↦ (v (x, t) 0 * H (x, t) 0 0 + v (x, t) 1 * H (x, t) 1 0) *
            fderiv ℝ θ_sl x (single 1 1) -
          (v (x, t) 0 * H (x, t) 0 1 + v (x, t) 1 * H (x, t) 1 1) *
            fderiv ℝ θ_sl x (single 0 1) -
          vorticityComp H (x, t) * (v (x, t) 0 * fderiv ℝ θ_sl x (single 0 1) +
            v (x, t) 1 * fderiv ℝ θ_sl x (single 1 1)) := by
      filter_upwards [hv2_t] with x hx2
      dsimp only [Pi.zero_apply] at hx2
      have hψ0 : ψ_sl x 0 = fderiv ℝ θ_sl x (single 1 1) := rfl
      have hψ1 : ψ_sl x 1 = -fderiv ℝ θ_sl x (single 0 1) := rfl
      have hψ2 : ψ_sl x 2 = 0 := rfl
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, hψ0, hψ1, hψ2, zero_mul, add_zero,
        sliceConvectiveForce_apply, Fin.sum_univ_three, hx2]
      dsimp only [vorticityComp]
      ring
    have heq_sq := integral_sq_pair_fderiv_eq hB₃ hw hlp_v hH_sl hθ_sl_cd hθ_sl_cs hθ_sl_sub
    have hbi (i a b c : Fin 3) : IntegrableOn
        (fun x ↦ v (x, t) i * H (x, t) a b * fderiv ℝ θ_sl x (single c 1)) B₃ volume := by
      obtain ⟨C, hC⟩ :=
        (hasCompactSupport_fderiv_apply hθ_sl_cs (single c 1)).exists_bound_of_continuous
          ((hθ_sl_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      have hvh := ((memLp_piLp_iff.mp hlp_v) i).integrable_mul (hH_sl a b)
      exact (hvh.norm.const_mul C).mono'
        ((((memLp_piLp_iff.mp hlp_v) i).aestronglyMeasurable.mul
          (hH_sl a b).aestronglyMeasurable).mul (by fun_prop))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC x) (abs_nonneg _))
    have hI_A : IntegrableOn
        (fun x ↦ (v (x, t) 0 * H (x, t) 0 0 + v (x, t) 1 * H (x, t) 1 0) *
          fderiv ℝ θ_sl x (single 1 1)) B₃ volume := by
      have hadd := (hbi 0 0 0 1).add (hbi 1 1 0 1)
      convert hadd using 1; ext x; dsimp only [Pi.add_apply]; ring
    have hI_B : IntegrableOn
        (fun x ↦ (v (x, t) 0 * H (x, t) 0 1 + v (x, t) 1 * H (x, t) 1 1) *
          fderiv ℝ θ_sl x (single 0 1)) B₃ volume := by
      have hadd := (hbi 0 0 1 0).add (hbi 1 1 1 0)
      convert hadd using 1; ext x; dsimp only [Pi.add_apply]; ring
    have hI_C : IntegrableOn
        (fun x ↦ vorticityComp H (x, t) * (v (x, t) 0 * fderiv ℝ θ_sl x (single 0 1) +
          v (x, t) 1 * fderiv ℝ θ_sl x (single 1 1))) B₃ volume := by
      have hadd := ((hbi 0 1 0 0).sub (hbi 0 0 1 0)).add ((hbi 1 1 0 1).sub (hbi 1 0 1 1))
      convert hadd using 1; ext x; dsimp only [Pi.add_apply, Pi.sub_apply]
      rw [vorticityComp_apply]; ring
    have hsub1 : (∫ x in B₃, ((v (x, t) 0 * H (x, t) 0 0 + v (x, t) 1 * H (x, t) 1 0) *
          fderiv ℝ θ_sl x (single 1 1) -
        (v (x, t) 0 * H (x, t) 0 1 + v (x, t) 1 * H (x, t) 1 1) *
          fderiv ℝ θ_sl x (single 0 1))) =
      (∫ x in B₃, (v (x, t) 0 * H (x, t) 0 0 + v (x, t) 1 * H (x, t) 1 0) *
        fderiv ℝ θ_sl x (single 1 1)) -
      (∫ x in B₃, (v (x, t) 0 * H (x, t) 0 1 + v (x, t) 1 * H (x, t) 1 1) *
        fderiv ℝ θ_sl x (single 0 1)) := integral_sub hI_A hI_B
    have hsub2 : (∫ x in B₃, (((v (x, t) 0 * H (x, t) 0 0 + v (x, t) 1 * H (x, t) 1 0) *
            fderiv ℝ θ_sl x (single 1 1) -
          (v (x, t) 0 * H (x, t) 0 1 + v (x, t) 1 * H (x, t) 1 1) *
            fderiv ℝ θ_sl x (single 0 1)) -
          vorticityComp H (x, t) * (v (x, t) 0 * fderiv ℝ θ_sl x (single 0 1) +
            v (x, t) 1 * fderiv ℝ θ_sl x (single 1 1)))) =
      (∫ x in B₃, ((v (x, t) 0 * H (x, t) 0 0 + v (x, t) 1 * H (x, t) 1 0) *
            fderiv ℝ θ_sl x (single 1 1) -
          (v (x, t) 0 * H (x, t) 0 1 + v (x, t) 1 * H (x, t) 1 1) *
            fderiv ℝ θ_sl x (single 0 1))) -
      (∫ x in B₃, vorticityComp H (x, t) * (v (x, t) 0 * fderiv ℝ θ_sl x (single 0 1) +
        v (x, t) 1 * fderiv ℝ θ_sl x (single 1 1))) := integral_sub (hI_A.sub hI_B) hI_C
    rw [integral_congr_ae hcf_ae, hsub2, hsub1, heq_sq]
    ring
  have h12 := integral_add hint_ω_dt hint_ω_lap
  have h123 := integral_add (hint_ω_dt.add hint_ω_lap) hconv_prod
  have hpt : (fun z ↦ vorticityComp H z *
      (deriv (fun s ↦ θ (z.1, s)) z.2 + Δ (fun x ↦ θ (x, z.2)) z.1 +
        v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
        v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1))) =
      fun z ↦ (vorticityComp H z * deriv (fun s ↦ θ (z.1, s)) z.2 +
        vorticityComp H z * Δ (fun x ↦ θ (x, z.2)) z.1) +
        vorticityComp H z * (v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
          v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1)) := funext fun z ↦ by ring
  rw [hpt]
  dsimp only [Pi.add_apply] at h12 h123
  rw [h123, h12]
  have hmom' : (∫ z in Q₃, vorticityComp H z * deriv (fun s ↦ θ (z.1, s)) z.2) +
      (∫ z in Q₃, vorticityComp H z * Δ (fun x ↦ θ (x, z.2)) z.1) +
      (∫ z in Q₃, vorticityComp H z *
        (v z 0 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 0 1) +
         v z 1 * fderiv ℝ (fun x ↦ θ (x, z.2)) z.1 (single 1 1))) = 0 := by
    rw [hterm1, hterm2, hterm3] at hmom_ψ
    linarith [hmom_ψ]
  exact hmom'

end IncompressibleNavierStokes

end
