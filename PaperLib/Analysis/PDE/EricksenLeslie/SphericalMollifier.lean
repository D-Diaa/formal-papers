module

public import PaperLib.Analysis.PDE.EricksenLeslie.SobolevWirtinger
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Geodesic Spherical Mollification and $H^1(\mathbb{S}^2)$ Approximate Identity

Rotation-invariant $C^\infty$ spherical mollification on $(\mathbb{S}^2, dv_0)$ built from the
compactly supported bump kernel $\rho_\varepsilon(x, y) = \mathrm{expNegInvGlue}(1 - \|x - y\|^2
/ \varepsilon^2)$, together with Householder reflection symmetry, quadratic mass lower bounds
$M(\varepsilon) \ge c\,\varepsilon^2$, exact $\mathrm{SO}(3)$ Killing-commutation identities for
weak tangential gradients, and $L^2(\mathbb{S}^2)$ / $H^1(\mathbb{S}^2)$ strong approximation as
$\varepsilon \to 0^+$.

## Main definitions

- `PaperLib.EricksenLeslie.sphereMollKernel`: smooth rotation-invariant spherical bump kernel
  $\rho_\varepsilon(x, y)$.
- `PaperLib.EricksenLeslie.sphereMollMass`: total spherical mass $M(\varepsilon) =
  \int_{\mathbb{S}^2} \rho_\varepsilon(e_3, y)\,dv_0(y)$.
- `PaperLib.EricksenLeslie.sphereMollMap`: $0$-homogeneous spherical mollification
  $(M_\varepsilon f)(x) = M(\varepsilon)^{-1} \int_{\mathbb{S}^2}
  \rho_\varepsilon(x/\|x\|, y) f(y)\,dv_0(y)$.

## Main results

- `PaperLib.EricksenLeslie.integral_sphereMollKernel_eq_mass`: rotational invariance of the kernel
  mass on $\mathbb{S}^2$ via Householder reflections.
- `PaperLib.EricksenLeslie.sphereMollMass_ge`, `PaperLib.EricksenLeslie.sphereMollMass_pos`:
  quadratic lower bound $M(\varepsilon) \ge c\,\varepsilon^2$ for $\varepsilon \in (0, 1/2]$ and
  strict positivity for all $\varepsilon > 0$.
- `PaperLib.EricksenLeslie.contDiffOn_sphereMollMap`: $C^1$ regularity of `sphereMollMap ε f` on
  $\mathbb{R}^3 \setminus \{0\}$ for $f \in L^1(\mathbb{S}^2)$.
- `PaperLib.EricksenLeslie.norm_sq_sphereMollMap_le`,
  `PaperLib.EricksenLeslie.sphereMollMap_L2_contraction`: pointwise Jensen inequality and $L^2$
  contraction.
- `PaperLib.EricksenLeslie.sphereMollMap_tendsto_L2`: $L^2(\mathbb{S}^2)$ approximate identity for
  every $f \in L^2(\mathbb{S}^2; \mathbb{R}^3)$.
- `PaperLib.EricksenLeslie.sphereVecGrad_sphereMollMap_tendsto_L2`: strong $L^2(\mathbb{S}^2)$
  convergence $\nabla_{\mathbb{S}^2}(M_\varepsilon d) \to \nabla_{\mathbb{S}^2}^{\mathrm{wk}} d$
  for every $d \in H^1(\mathbb{S}^2; \mathbb{R}^3)$.

## References

- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer
  New York, 2010, doi:10.1007/978-0-387-70914-7.
- H. Brezis & L. Nirenberg, *Degree theory and BMO; part I: Compact manifolds without
  boundaries*, Selecta Math. (N.S.) **1** (1995), no. 2, 197–263, doi:10.1007/bf01671566.
- F. H. Lin & C. Y. Wang, *The Analysis of Harmonic Maps and Their Heat Flows*, World Scientific,
  2008, doi:10.1142/6679.
- R. Schoen & K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. **18** (1983), no. 2, 253–268, doi:10.4310/jdg/1214437663.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff

private noncomputable abbrev S2 := Metric.sphere (0 : Vec3) 1

private noncomputable abbrev W0 : Set Vec3 := ({(0 : Vec3)}ᶜ : Set Vec3)

/-! ### Piece B1: Spherical mollifier kernel, Householder symmetry, and mass lower bound -/

private noncomputable def mollProfile (ε t : ℝ) : ℝ :=
  expNegInvGlue (1 - (2 - 2 * t) / ε ^ 2)

/-- Smooth rotation-invariant spherical mollifier kernel
$\rho_\varepsilon(x, y) = \mathrm{expNegInvGlue}(1 - (2 - 2\langle x, y\rangle)/\varepsilon^2)$,
which equals $\mathrm{expNegInvGlue}(1 - \|x - y\|^2/\varepsilon^2)$ on $\mathbb{S}^2$. -/
noncomputable def sphereMollKernel (ε : ℝ) (x y : Vec3) : ℝ :=
  mollProfile ε ⟪x, y⟫

/-- Definitional unfolding of `sphereMollKernel`. -/
lemma sphereMollKernel_def (ε : ℝ) (x y : Vec3) :
    sphereMollKernel ε x y = expNegInvGlue (1 - (2 - 2 * ⟪x, y⟫) / ε ^ 2) := by rfl

private noncomputable abbrev mollKernel := sphereMollKernel

private noncomputable def mollKernelHom (ε : ℝ) (x y : Vec3) : ℝ :=
  mollKernel ε (‖x‖⁻¹ • x) y

/-- Total spherical mass $M(\varepsilon) = \int_{\mathbb{S}^2} \rho_\varepsilon(e_3, y)\,dv_0(y)$
of the spherical mollifier kernel at scale $\varepsilon$. -/
noncomputable def sphereMollMass (ε : ℝ) : ℝ :=
  ∫ y : Metric.sphere (0 : Vec3) 1, sphereMollKernel ε northPole y.1 ∂sphereMeasure2

/-- Definitional unfolding of `sphereMollMass`. -/
lemma sphereMollMass_def (ε : ℝ) :
    sphereMollMass ε =
      ∫ y : Metric.sphere (0 : Vec3) 1, sphereMollKernel ε northPole y.1 ∂sphereMeasure2 := by rfl

private noncomputable abbrev mollMass := sphereMollMass

private noncomputable def mollRaw (ε : ℝ) (f : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ∫ y : S2, mollKernel ε x y.1 • f y.1 ∂sphereMeasure2

/-- Zero-homogeneous geodesic spherical mollification
$(M_\varepsilon f)(x) = M(\varepsilon)^{-1} \int_{\mathbb{S}^2}
\rho_\varepsilon(x/\|x\|, y) f(y)\,dv_0(y)$ of a vector field $f : \mathbb{R}^3 \to \mathbb{R}^3$
on $\mathbb{S}^2$. -/
noncomputable def sphereMollMap (ε : ℝ) (f : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  (sphereMollMass ε)⁻¹ •
    ∫ y : Metric.sphere (0 : Vec3) 1,
      sphereMollKernel ε (‖x‖⁻¹ • x) y.1 • f y.1 ∂sphereMeasure2

/-- Definitional unfolding of `sphereMollMap`. -/
lemma sphereMollMap_def (ε : ℝ) (f : Vec3 → Vec3) (x : Vec3) :
    sphereMollMap ε f x =
      (sphereMollMass ε)⁻¹ •
        ∫ y : Metric.sphere (0 : Vec3) 1,
          sphereMollKernel ε (‖x‖⁻¹ • x) y.1 • f y.1 ∂sphereMeasure2 := by rfl

private noncomputable abbrev mollMap := sphereMollMap

private lemma mollProfile_nonneg (ε t : ℝ) : 0 ≤ mollProfile ε t :=
  expNegInvGlue.nonneg _

private lemma mollProfile_le_one (ε t : ℝ) : mollProfile ε t ≤ 1 := by
  unfold mollProfile expNegInvGlue
  split_ifs with h
  · norm_num
  · have hpos : 0 < 1 - (2 - 2 * t) / ε ^ 2 := not_le.mp h
    exact Real.exp_le_one_iff.mpr (by linarith [inv_pos.mpr hpos])

private lemma mollProfile_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollProfile ε) := by
  unfold mollProfile
  exact expNegInvGlue.contDiff.comp
    (contDiff_const.sub ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const _))

private lemma mollKernel_nonneg (ε : ℝ) (x y : Vec3) : 0 ≤ mollKernel ε x y :=
  mollProfile_nonneg ε ⟪x, y⟫

private lemma mollKernel_le_one (ε : ℝ) (x y : Vec3) : mollKernel ε x y ≤ 1 :=
  mollProfile_le_one ε ⟪x, y⟫

private lemma mollKernel_symm (ε : ℝ) (x y : Vec3) : mollKernel ε x y = mollKernel ε y x := by
  simp only [sphereMollKernel_def, real_inner_comm]

private lemma norm_sub_sq_on_sphere {x y : Vec3} (hx : x ∈ S2) (hy : y ∈ S2) :
    ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hy]
  ring

private lemma mollKernel_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {x y : Vec3}
    (hx : x ∈ S2) (hy : y ∈ S2) (hge : ε ≤ ‖x - y‖) : mollKernel ε x y = 0 := by
  rw [mollKernel, sphereMollKernel_def]
  apply expNegInvGlue.zero_of_nonpos
  rw [← norm_sub_sq_on_sphere hx hy]
  have h1 : ε ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
  have h2 : 1 ≤ ‖x - y‖ ^ 2 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε)).mpr h1
  linarith

private lemma mollKernel_ge_of_le {ε : ℝ} (hε : 0 < ε) {x y : Vec3}
    (hx : x ∈ S2) (hy : y ∈ S2) (hle : ‖x - y‖ ≤ ε / 2) :
    Real.exp (-(4 / 3 : ℝ)) ≤ mollKernel ε x y := by
  rw [mollKernel, sphereMollKernel_def]
  rw [← norm_sub_sq_on_sphere hx hy]
  have h1 : ‖x - y‖ ^ 2 ≤ ε ^ 2 / 4 := by nlinarith [norm_nonneg (x - y)]
  have h2 : ‖x - y‖ ^ 2 / ε ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hε)]
    linarith
  have h3 : (3 / 4 : ℝ) ≤ 1 - ‖x - y‖ ^ 2 / ε ^ 2 := by linarith
  have hmono := expNegInvGlue.monotone h3
  have heval : expNegInvGlue (3 / 4 : ℝ) = Real.exp (-(4 / 3 : ℝ)) := by
    unfold expNegInvGlue
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith)]
    norm_num
  linarith

private lemma mollKernel_cont_right (ε : ℝ) (x : Vec3) :
    Continuous (fun y : Vec3 ↦ mollKernel ε x y) :=
  (mollProfile_contDiff ε).continuous.comp (continuous_const.inner continuous_id)

private noncomputable def householderLIE (x : Vec3) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  if h : x = northPole then
    LinearIsometryEquiv.refl ℝ Vec3
  else
    let v : Vec3 := x - northPole
    have hv0 : v ≠ 0 := sub_ne_zero.mpr h
    have hv2 : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv0)).ne'
    let f : Vec3 →ₗ[ℝ] Vec3 :=
      { toFun := fun y ↦ y - (2 * ⟪v, y⟫ / ‖v‖ ^ 2) • v
        map_add' := fun y₁ y₂ ↦ by
          rw [inner_add_right, mul_add, add_div, add_smul]
          abel
        map_smul' := fun c y ↦ by
          simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]
          congr 2; ring }
    have hinv : ∀ y : Vec3, f (f y) = y := fun y ↦ by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hcalc : 2 * (⟪v, y⟫ - 2 * ⟪v, y⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * ⟪v, y⟫ / ‖v‖ ^ 2) := by field_simp [hv2]; ring
      rw [hcalc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ y : Vec3, ‖f y‖ = ‖y‖ := fun y ↦ by
      have hsq : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, norm_sub_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [real_inner_comm y v]
        field_simp [hv2]; ring
      nlinarith [norm_nonneg (f y), norm_nonneg y]
    { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
      norm_map' := hnorm }

private lemma householderLIE_northPole {x : Vec3} (hx : x ∈ S2) :
    householderLIE x northPole = x := by
  unfold householderLIE
  split_ifs with h
  · simpa using h.symm
  · change northPole - (2 * ⟪x - northPole, northPole⟫ / ‖x - northPole‖ ^ 2) • (x - northPole) = x
    have hv0 : x - northPole ≠ 0 := sub_ne_zero.mpr h
    have hv2 : ‖x - northPole‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv0)).ne'
    have hnp : northPole ∈ S2 := by
      rw [mem_sphere_zero_iff_norm, norm_northPole]
    have hsq : ‖x - northPole‖ ^ 2 = 2 - 2 * ⟪x, northPole⟫ :=
      norm_sub_sq_on_sphere hx hnp
    have h2ne : 2 - 2 * ⟪x, northPole⟫ ≠ 0 := by rw [← hsq]; exact hv2
    have hinn : ⟪x - northPole, northPole⟫ = ⟪x, northPole⟫ - 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_northPole, one_pow]
    have hcoeff : 2 * ⟪x - northPole, northPole⟫ / ‖x - northPole‖ ^ 2 = -1 := by
      rw [hinn, hsq, div_eq_iff h2ne]; ring
    rw [hcoeff, neg_one_smul, sub_neg_eq_add, add_sub_cancel]

private lemma measurePreserving_householder (x : Vec3) :
    MeasurePreserving
      (fun y : S2 ↦ (⟨householderLIE x y.1, by
        rw [mem_sphere_zero_iff_norm, (householderLIE x).norm_map,
          mem_sphere_zero_iff_norm.mp y.2]⟩ : S2))
      sphereMeasure2 sphereMeasure2 := by
  let R := householderLIE x
  have hmeas : Measurable (fun y : S2 ↦ (⟨R y.1, by
      rw [mem_sphere_zero_iff_norm, R.norm_map, mem_sphere_zero_iff_norm.mp y.2]⟩ : S2)) :=
    (Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _).measurable
  refine ⟨hmeas, ?_⟩
  have hmap := R.map_toSphere (μ := (volume : Measure Vec3))
  have hpres : Measure.map R (volume : Measure Vec3) = volume :=
    (R.measurePreserving).map_eq
  rw [hpres] at hmap
  rw [sphereMeasure2_def]
  exact hmap

private lemma integral_radial_sphere_eq {g : ℝ → ℝ} {x : Vec3} (hx : x ∈ S2) :
    (∫ y : S2, g ⟪x, y.1⟫ ∂sphereMeasure2) =
      ∫ y : S2, g ⟪northPole, y.1⟫ ∂sphereMeasure2 := by
  let R := householderLIE x
  let T : S2 → S2 := fun y ↦ ⟨R y.1, by
    rw [mem_sphere_zero_iff_norm, R.norm_map, mem_sphere_zero_iff_norm.mp y.2]⟩
  have hmp : MeasurePreserving T sphereMeasure2 sphereMeasure2 := measurePreserving_householder x
  have hT_emb : MeasurableEmbedding T := by
    let Tinv : S2 → S2 := fun y ↦ ⟨R.symm y.1, by
      rw [mem_sphere_zero_iff_norm, R.symm.norm_map, mem_sphere_zero_iff_norm.mp y.2]⟩
    exact (MeasurableEquiv.mk ⟨T, Tinv, fun y ↦ Subtype.ext (R.symm_apply_apply y.1),
      fun y ↦ Subtype.ext (R.apply_symm_apply y.1)⟩
      hmp.measurable
      (Continuous.subtype_mk (R.symm.continuous.comp continuous_subtype_val) _).measurable)
      |>.measurableEmbedding
  rw [← hmp.integral_comp hT_emb (fun y : S2 ↦ g ⟪x, y.1⟫)]
  congr 1; ext y
  change g ⟪x, R y.1⟫ = g ⟪northPole, y.1⟫
  have hRnp : R northPole = x := householderLIE_northPole hx
  rw [← hRnp, R.inner_map_map]

private lemma integral_mollKernel_eq_mollMass (ε : ℝ) {x : Vec3} (hx : x ∈ S2) :
    (∫ y : S2, mollKernel ε x y.1 ∂sphereMeasure2) = mollMass ε :=
  integral_radial_sphere_eq hx

private lemma mollMass_ge :
    ∃ c > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, c * ε ^ 2 ≤ mollMass ε := by
  let v0 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hv0_pos : 0 < v0 := by
    have hpos : 0 < volume (Metric.ball (0 : Vec3) 1) :=
      Metric.measure_ball_pos volume (0 : Vec3) one_pos
    have hlt : volume (Metric.ball (0 : Vec3) 1) < ⊤ := measure_ball_lt_top
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  refine ⟨Real.exp (-(4 / 3 : ℝ)) * (v0 / (2 * 32 ^ 3)), by positivity, fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  let c_pt : Vec3 := (1 + ε / 8) • northPole
  let ψ : Vec3 → ℝ := fun p ↦ max 0 (1 - 16 * ‖p - c_pt‖ / ε)
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.sub ((continuous_const.mul
      (continuous_id.sub continuous_const).norm).div_const _))
  have hψ_nn : ∀ p : Vec3, 0 ≤ ψ p := fun _ ↦ le_max_left _ _
  have hψ_le1 : ∀ p : Vec3, ψ p ≤ 1 := fun p ↦ max_le zero_le_one (by
    have : 0 ≤ 16 * ‖p - c_pt‖ / ε := by positivity
    linarith)
  have hψ_supp : HasCompactSupport ψ := by
    refine (isCompact_closedBall c_pt (ε / 16)).of_isClosed_subset (isClosed_tsupport ψ)
      (closure_minimal (fun p hp ↦ ?_) Metric.isClosed_closedBall)
    by_contra hnot
    apply hp
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    have h1 : 1 < 16 * ‖p - c_pt‖ / ε := by
      rw [one_lt_div hε0]; linarith
    simp only [ψ, max_eq_left_iff]; linarith
  have hψ_int : Integrable ψ (volume : Measure Vec3) :=
    hψ_cont.integrable_of_hasCompactSupport hψ_supp
  have hlow_int : (1 / 2 : ℝ) * ((ε / 32) ^ 3 * v0) ≤ ∫ p : Vec3, ψ p := by
    have hsub : Metric.ball c_pt (ε / 32) ⊆ Set.univ := Set.subset_univ _
    have hle1 : (∫ p in Metric.ball c_pt (ε / 32), ψ p) ≤ ∫ p : Vec3, ψ p := by
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set hψ_int.integrableOn (.of_forall hψ_nn) (.of_forall hsub)
    have hci : IntegrableOn (fun _ : Vec3 ↦ (1 / 2 : ℝ)) (Metric.ball c_pt (ε / 32)) volume :=
      integrableOn_const (by exact measure_ball_lt_top.ne)
    have hle2 : (∫ _ in Metric.ball c_pt (ε / 32), (1 / 2 : ℝ)) ≤
        ∫ p in Metric.ball c_pt (ε / 32), ψ p :=
      setIntegral_mono_on hci hψ_int.integrableOn Metric.isOpen_ball.measurableSet fun p hp ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hp
        have h1 : 16 * ‖p - c_pt‖ / ε ≤ 1 / 2 := by
          rw [div_le_iff₀ hε0]; linarith
        exact le_trans (by linarith) (le_max_right 0 _)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hle2
    have hvol : volume (Metric.ball c_pt (ε / 32)) =
        ENNReal.ofReal ((ε / 32) ^ 3) * volume (Metric.ball (0 : Vec3) 1) := by
      rw [Measure.addHaar_ball volume c_pt (by positivity : (0 : ℝ) ≤ ε / 32)]
      have hfin : Module.finrank ℝ Vec3 = 3 := by rw [finrank_euclideanSpace, Fintype.card_fin]
      rw [hfin, ENNReal.ofReal_pow (by positivity)]
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle2
    linarith
  have hfin : Module.finrank ℝ Vec3 = 3 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  let capSet : Set S2 := {u : S2 | ‖u.1 - northPole‖ ≤ ε / 2}
  have hcap_meas : MeasurableSet capSet :=
    (isClosed_le ((continuous_subtype_val.sub continuous_const).norm)
      continuous_const).measurableSet
  set capArea : ℝ := ∫ u : S2, capSet.indicator (fun _ ↦ (1 : ℝ)) u ∂sphereMeasure2
  have hup_int : (∫ p : Vec3, ψ p) ≤ ε * capArea := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi ψ hψ_int, ← sphereMeasure2_def, hfin]
    change (∫ u : S2, (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • ψ (r • u.1)) ∂sphereMeasure2) ≤
      ε * ∫ u : S2, capSet.indicator (fun _ ↦ (1 : ℝ)) u ∂sphereMeasure2
    rw [← integral_const_mul]
    have hprod_int := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere ψ hψ_int).1
    have hint_lhs : Integrable (fun u : S2 ↦ ∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • ψ (r • u.1))
        sphereMeasure2 := by
      have h1 : Integrable (fun u : S2 ↦ ∫ r : Set.Ioi (0 : ℝ), ψ ((r : ℝ) • u.1)
          ∂Measure.volumeIoiPow (Module.finrank ℝ Vec3 - 1)) sphereMeasure2 := by
        simpa [sphereMeasure2_def] using hprod_int.integral_prod_left
      refine h1.congr (.of_forall fun u ↦ ?_)
      dsimp only; rw [hfin]; exact TauCeti.integral_volumeIoiPow (3 - 1) (fun r : ℝ ↦ ψ (r • u.1))
    have hint_rhs : Integrable (fun u : S2 ↦ ε * capSet.indicator (fun _ ↦ (1 : ℝ)) u)
        sphereMeasure2 :=
      ((integrable_const (1 : ℝ)).indicator hcap_meas).const_mul ε
    refine integral_mono hint_lhs hint_rhs fun u ↦ ?_
    have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hnp : ‖northPole‖ = 1 := norm_northPole
    have hzero_of_outside : ∀ r : ℝ, 0 < r →
        (r < 1 ∨ 1 + ε / 4 < r ∨ ε / 2 < ‖u.1 - northPole‖) → ψ (r • u.1) = 0 := by
      intro r hr hcase
      have hge : ε / 16 ≤ ‖r • u.1 - c_pt‖ := by
        have hnorm_c : ‖c_pt‖ = 1 + ε / 8 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hnp, mul_one]
        have hnorm_ru : ‖r • u.1‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
        have hrad : |r - (1 + ε / 8)| ≤ ‖r • u.1 - c_pt‖ := by
          calc |r - (1 + ε / 8)| = |‖r • u.1‖ - ‖c_pt‖| := by rw [hnorm_ru, hnorm_c]
            _ ≤ ‖r • u.1 - c_pt‖ := abs_norm_sub_norm_le _ _
        rcases hcase with h1 | h2 | h3
        · have : (1 + ε / 8) - r ≤ |r - (1 + ε / 8)| := by
            rw [abs_of_neg (by linarith)]; linarith
          linarith
        · have : r - (1 + ε / 8) ≤ |r - (1 + ε / 8)| := by
            rw [abs_of_nonneg (by linarith)]
          linarith
        · by_contra hlt
          push Not at hlt
          have hrad_lt : |r - (1 + ε / 8)| < ε / 16 := lt_of_le_of_lt hrad hlt
          have hr_gt1 : 1 < r := by
            have := (abs_lt.mp hrad_lt).1; linarith
          have htri : ‖u.1 - northPole‖ ≤
              ‖r⁻¹ • (r • u.1 - c_pt)‖ + ‖(r⁻¹ * (1 + ε / 8) - 1) • northPole‖ := by
            have hid : u.1 - northPole =
                r⁻¹ • (r • u.1 - c_pt) + (r⁻¹ * (1 + ε / 8) - 1) • northPole := by
              simp only [c_pt, smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, sub_smul]
              abel
            rw [hid]; exact norm_add_le _ _
          have hterm1 : ‖r⁻¹ • (r • u.1 - c_pt)‖ < ε / 16 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
            have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_gt1.le
            nlinarith [norm_nonneg (r • u.1 - c_pt)]
          have hterm2 : ‖(r⁻¹ * (1 + ε / 8) - 1) • northPole‖ < ε / 16 := by
            rw [norm_smul, hnp, mul_one, Real.norm_eq_abs]
            have hrew : r⁻¹ * (1 + ε / 8) - 1 = ((1 + ε / 8) - r) / r := by
              field_simp [hr.ne']
            rw [hrew, abs_div, abs_of_pos hr, div_lt_iff₀ hr]
            have habs : |(1 + ε / 8) - r| < ε / 16 := by rwa [abs_sub_comm]
            nlinarith
          linarith
      have hdiv : 1 ≤ 16 * ‖r • u.1 - c_pt‖ / ε := by
        rw [one_le_div hε0]; linarith
      simp only [ψ, max_eq_left_iff]; linarith
    by_cases hcap : u ∈ capSet
    · rw [Set.indicator_of_mem hcap, mul_one]
      have hIcc_sub : Set.Icc (1 : ℝ) (1 + ε / 4) ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦
        Set.mem_Ioi.mpr (by linarith [hr.1])
      have hcut : (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • ψ (r • u.1)) =
          ∫ r in Set.Icc (1 : ℝ) (1 + ε / 4), r ^ 2 * ψ (r • u.1) := by
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hIcc_sub]
        · refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ by simp [smul_eq_mul]
        · intro r hr
          have hr0 : 0 < r := hr.1
          have hnot : r < 1 ∨ 1 + ε / 4 < r := by
            have hr2 := hr.2
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr2
            exact hr2
          have hz := hzero_of_outside r hr0 (by tauto)
          simp [hz]
      rw [hcut]
      have hcont_r : Continuous (fun r : ℝ ↦ r ^ 2 * ψ (r • u.1)) :=
        (continuous_pow 2).mul (hψ_cont.comp (continuous_id.smul continuous_const))
      have hbound : (∫ r in Set.Icc (1 : ℝ) (1 + ε / 4), r ^ 2 * ψ (r • u.1)) ≤
          ∫ _ in Set.Icc (1 : ℝ) (1 + ε / 4), (4 : ℝ) :=
        setIntegral_mono_on hcont_r.integrableOn_Icc (integrableOn_const (by simp))
          measurableSet_Icc fun r hr ↦ by
            have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
            have hle1 := hψ_le1 (r • u.1)
            nlinarith [hψ_nn (r • u.1)]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + ε / 4 - 1)] at hbound
      linarith
    · rw [Set.indicator_of_notMem hcap, mul_zero]
      have hcap_gt : ε / 2 < ‖u.1 - northPole‖ := not_le.mp hcap
      have hzero_all : EqOn (fun r : ℝ ↦ r ^ (3 - 1) • ψ (r • u.1)) 0 (Set.Ioi (0 : ℝ)) :=
        fun r hr ↦ by
          have hz := hzero_of_outside r hr (Or.inr (Or.inr hcap_gt))
          simp [hz]
      rw [setIntegral_congr_fun measurableSet_Ioi hzero_all]
      simp
  have hcap_le_mass : Real.exp (-(4 / 3 : ℝ)) * capArea ≤ mollMass ε := by
    change Real.exp (-(4 / 3 : ℝ)) *
        (∫ u : S2, capSet.indicator (fun _ ↦ (1 : ℝ)) u ∂sphereMeasure2) ≤ mollMass ε
    rw [← integral_const_mul]
    have hint1 : Integrable (fun u : S2 ↦ Real.exp (-(4 / 3 : ℝ)) *
        capSet.indicator (fun _ ↦ (1 : ℝ)) u) sphereMeasure2 :=
      ((integrable_const (1 : ℝ)).indicator hcap_meas).const_mul _
    have hint2 : Integrable (fun u : S2 ↦ mollKernel ε northPole u.1) sphereMeasure2 :=
      ((mollKernel_cont_right ε northPole).comp
        continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine integral_mono hint1 hint2 fun u ↦ ?_
    by_cases hmem : u ∈ capSet
    · rw [Set.indicator_of_mem hmem, mul_one]
      have hnp : northPole ∈ S2 := by rw [mem_sphere_zero_iff_norm, norm_northPole]
      have hcomm : ‖northPole - u.1‖ ≤ ε / 2 := by
        rw [norm_sub_rev]; exact hmem
      exact mollKernel_ge_of_le hε0 hnp u.2 hcomm
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      exact mollKernel_nonneg ε northPole u.1
  have hcap_lb : (v0 / (2 * 32 ^ 3)) * ε ^ 2 ≤ capArea := by
    have hpow : (1 / 2 : ℝ) * ((ε / 32) ^ 3 * v0) = ε * ((v0 / (2 * 32 ^ 3)) * ε ^ 2) := by ring
    exact le_of_mul_le_mul_left (by linarith) hε0
  have hexp_pos : 0 < Real.exp (-(4 / 3 : ℝ)) := Real.exp_pos _
  have hfinal := mul_le_mul_of_nonneg_left hcap_lb hexp_pos.le
  calc Real.exp (-(4 / 3 : ℝ)) * (v0 / (2 * 32 ^ 3)) * ε ^ 2
      = Real.exp (-(4 / 3 : ℝ)) * ((v0 / (2 * 32 ^ 3)) * ε ^ 2) := by ring
    _ ≤ Real.exp (-(4 / 3 : ℝ)) * capArea := hfinal
    _ ≤ mollMass ε := hcap_le_mass

private lemma mollMass_pos {ε : ℝ} (hε : 0 < ε) : 0 < mollMass ε := by
  by_cases h1 : ε < 1
  · obtain ⟨c, hc, hle⟩ := mollMass_ge
    exact lt_of_lt_of_le (by positivity) (hle ε ⟨hε, h1⟩)
  · push Not at h1
    have hmono : ∀ u : S2, mollKernel (1 / 2) northPole u.1 ≤ mollKernel ε northPole u.1 := by
      intro u
      rw [mollKernel, sphereMollKernel_def, sphereMollKernel_def]
      apply expNegInvGlue.monotone
      have hnp : northPole ∈ S2 := by rw [mem_sphere_zero_iff_norm, norm_northPole]
      rw [← norm_sub_sq_on_sphere hnp u.2]
      have hnn : 0 ≤ ‖northPole - u.1‖ ^ 2 := sq_nonneg _
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ε ^ 2 := by nlinarith
      have hdiv : ‖northPole - u.1‖ ^ 2 / ε ^ 2 ≤ ‖northPole - u.1‖ ^ 2 / (1 / 2 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hnn (by norm_num) hsq
      linarith
    have hint1 : Integrable (fun u : S2 ↦ mollKernel (1 / 2) northPole u.1) sphereMeasure2 :=
      ((mollKernel_cont_right (1 / 2) northPole).comp
        continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u : S2 ↦ mollKernel ε northPole u.1) sphereMeasure2 :=
      ((mollKernel_cont_right ε northPole).comp
        continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    obtain ⟨c, hc, hle⟩ := mollMass_ge
    exact lt_of_lt_of_le (by positivity : 0 < c * (1 / 2 : ℝ) ^ 2)
      ((hle (1 / 2) (by norm_num)).trans (integral_mono hint1 hint2 hmono))

/-! ### Piece B2: Smoothness (`ContDiffOn ℝ 1`) and exact Killing commutation -/

private lemma integrable_of_memLp2 {E : Type*} [NormedAddCommGroup E]
    {g : S2 → E} (hg : MemLp g 2 sphereMeasure2) : Integrable g sphereMeasure2 :=
  hg.integrable one_le_two

private lemma memLp_of_continuous_S2 {E : Type*} [NormedAddCommGroup E]
    {f : S2 → E} (hf : Continuous f) : MemLp f 2 sphereMeasure2 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (.of_forall fun x ↦ hC x (Set.mem_univ x))

private lemma integrable_norm_sq_of_memLp2 {E : Type*} [NormedAddCommGroup E]
    {f : S2 → E} (hf : MemLp f 2 sphereMeasure2) :
    Integrable (fun y : S2 ↦ ‖f y‖ ^ 2) sphereMeasure2 :=
  (hf.norm.integrable_mul hf.norm).congr (.of_forall fun _ ↦ (sq _).symm)

private lemma mollRaw_fderiv_aestronglyMeasurable (ε : ℝ) {f : Vec3 → Vec3}
    (hf : Integrable (fun y : S2 ↦ f y.1) sphereMeasure2) (x : Vec3) :
    AEStronglyMeasurable
      (fun y : S2 ↦ (deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1).smulRight (f y.1))
      sphereMeasure2 := by
  have hg'_cont : Continuous (deriv (mollProfile ε)) :=
    (mollProfile_contDiff ε).continuous_deriv (by simp)
  have hA : Continuous (fun y : S2 ↦
      ContinuousLinearMap.smulRightL ℝ Vec3 Vec3
        (deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1)) :=
    (ContinuousLinearMap.smulRightL ℝ Vec3 Vec3).continuous.comp
      ((hg'_cont.comp (continuous_const.inner continuous_subtype_val)).smul
        ((innerSL ℝ).continuous.comp continuous_subtype_val))
  have hbil : Continuous (fun p : (Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3) × Vec3 ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hbil.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)

private lemma mollRaw_fderiv_bound (ε : ℝ) (f : Vec3 → Vec3) (x₀ : Vec3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : S2) (x : Vec3), x ∈ Metric.ball x₀ 1 →
      ‖(deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1).smulRight (f y.1)‖ ≤ M * ‖f y.1‖ := by
  have hg'_cont : Continuous (deriv (mollProfile ε)) :=
    (mollProfile_contDiff ε).continuous_deriv (by simp)
  let R : ℝ := ‖x₀‖ + 1
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by dsimp [R]; linarith [norm_nonneg x₀]))
    hg'_cont.abs.continuousOn
  refine ⟨|deriv (mollProfile ε) t₀| + 1, by positivity, fun y x hx ↦ ?_⟩
  have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hx_le : ‖x‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have := norm_sub_norm_le x x₀
    dsimp [R]; linarith
  have hinn : ⟪x, y.1⟫ ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc]
    exact abs_le.mp (by
      calc |⟪x, y.1⟫| ≤ ‖x‖ * ‖y.1‖ := abs_real_inner_le_norm x y.1
        _ = ‖x‖ := by rw [hy, mul_one]
        _ ≤ R := hx_le)
  have hg'_le : |deriv (mollProfile ε) ⟪x, y.1⟫| ≤ |deriv (mollProfile ε) t₀| + 1 := by
    have hmax : |deriv (mollProfile ε) ⟪x, y.1⟫| ≤ |deriv (mollProfile ε) t₀| := ht₀ hinn
    linarith
  have hsr : ‖(deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1).smulRight (f y.1)‖ ≤
      ‖deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1‖ * ‖f y.1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖(deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1) w‖ * ‖f y.1‖
        ≤ (‖deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1‖ * ‖w‖) * ‖f y.1‖ :=
          mul_le_mul_of_nonneg_right
            ((deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1).le_opNorm w) (norm_nonneg _)
      _ = ‖deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1‖ * ‖f y.1‖ * ‖w‖ := by ring
  calc ‖(deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1).smulRight (f y.1)‖
      ≤ ‖deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1‖ * ‖f y.1‖ := hsr
    _ = |deriv (mollProfile ε) ⟪x, y.1⟫| * ‖innerSL ℝ y.1‖ * ‖f y.1‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (|deriv (mollProfile ε) t₀| + 1) * 1 * ‖f y.1‖ := by
        gcongr; rw [innerSL_apply_norm, hy]
    _ = (|deriv (mollProfile ε) t₀| + 1) * ‖f y.1‖ := by ring

private lemma hasFDerivAt_mollKernel_smul (ε : ℝ) (y v x : Vec3) :
    HasFDerivAt (fun z ↦ mollKernel ε z y • v)
      ((deriv (mollProfile ε) ⟪x, y⟫ • innerSL ℝ y).smulRight v) x := by
  have hi : HasFDerivAt (fun z : Vec3 ↦ ⟪z, y⟫) (innerSL ℝ y) x := by
    have hfun : (fun z : Vec3 ↦ ⟪z, y⟫) = fun z : Vec3 ↦ innerSL ℝ y z :=
      funext fun z ↦ real_inner_comm y z
    rw [hfun]
    exact (innerSL ℝ y).hasFDerivAt
  have hg_at : HasDerivAt (mollProfile ε) (deriv (mollProfile ε) ⟪x, y⟫) ⟪x, y⟫ :=
    ((mollProfile_contDiff ε).differentiable (by simp) ⟪x, y⟫).hasDerivAt
  exact (hg_at.comp_hasFDerivAt x hi).smul_const v

private lemma hasFDerivAt_mollRaw (ε : ℝ) {f : Vec3 → Vec3}
    (hf : Integrable (fun y : S2 ↦ f y.1) sphereMeasure2) (x₀ : Vec3) :
    HasFDerivAt (mollRaw ε f)
      (∫ y : S2, (deriv (mollProfile ε) ⟪x₀, y.1⟫ • innerSL ℝ y.1).smulRight (f y.1)
        ∂sphereMeasure2) x₀ := by
  obtain ⟨M, -, hM⟩ := mollRaw_fderiv_bound ε f x₀
  have hF_meas : ∀ x : Vec3, AEStronglyMeasurable (fun y : S2 ↦ mollKernel ε x y.1 • f y.1)
      sphereMeasure2 := fun x ↦
    ((mollKernel_cont_right ε x).comp continuous_subtype_val).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  have hF_int : Integrable (fun y : S2 ↦ mollKernel ε x₀ y.1 • f y.1) sphereMeasure2 := by
    refine hf.norm.mono' (hF_meas x₀) (.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mollKernel_nonneg ε x₀ y.1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mollKernel_le_one ε x₀ y.1)
  have hdiff : ∀ᵐ y : S2 ∂sphereMeasure2, ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun z ↦ mollKernel ε z y.1 • f y.1)
        ((deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1).smulRight (f y.1)) x :=
    .of_forall fun y x _ ↦ hasFDerivAt_mollKernel_smul ε y.1 (f y.1) x
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (E := Vec3) (H := Vec3)
    (F := fun x (y : S2) ↦ mollKernel ε x y.1 • f y.1)
    (F' := fun x (y : S2) ↦ (deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1).smulRight (f y.1))
    (bound := fun y : S2 ↦ M * ‖f y.1‖)
    (s := Metric.ball x₀ 1)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int (mollRaw_fderiv_aestronglyMeasurable ε hf x₀)
    (.of_forall hM) (hf.norm.const_mul M) hdiff
  exact hres

private lemma contDiff_mollRaw (ε : ℝ) {f : Vec3 → Vec3}
    (hf : Integrable (fun y : S2 ↦ f y.1) sphereMeasure2) :
    ContDiff ℝ 1 (mollRaw ε f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_mollRaw ε hf x).differentiableAt, ?_⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  have hg'_cont : Continuous (deriv (mollProfile ε)) :=
    (mollProfile_contDiff ε).continuous_deriv (by simp)
  obtain ⟨M, -, hM⟩ := mollRaw_fderiv_bound ε f x₀
  have hfeq : fderiv ℝ (mollRaw ε f) = fun x ↦
      ∫ y : S2, (deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1).smulRight (f y.1)
        ∂sphereMeasure2 :=
    funext fun x ↦ (hasFDerivAt_mollRaw ε hf x).fderiv
  rw [hfeq]
  refine continuousAt_of_dominated (bound := fun y : S2 ↦ M * ‖f y.1‖)
    (.of_forall fun x ↦ mollRaw_fderiv_aestronglyMeasurable ε hf x)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx ↦
      .of_forall fun y ↦ hM y x hx)
    (hf.norm.const_mul M)
    (.of_forall fun y ↦ ?_)
  have hc : Continuous (fun x : Vec3 ↦
      ContinuousLinearMap.smulRightL ℝ Vec3 Vec3
        (deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1) (f y.1)) :=
    ((ContinuousLinearMap.smulRightL ℝ Vec3 Vec3).continuous.comp
      ((hg'_cont.comp (continuous_id.inner continuous_const)).smul continuous_const)).clm_apply
      continuous_const
  exact hc.continuousAt

private lemma contDiffOn_mollMap (ε : ℝ) {f : Vec3 → Vec3}
    (hf : Integrable (fun y : S2 ↦ f y.1) sphereMeasure2) :
    ContDiffOn ℝ 1 (mollMap ε f) W0 := by
  have hnorm_cd : ContDiffOn ℝ 1 (fun x : Vec3 ↦ ‖x‖) W0 := fun x hx ↦
    (contDiffAt_norm (𝕜 := ℝ) hx).contDiffWithinAt
  have hunit_cd : ContDiffOn ℝ 1 (fun x : Vec3 ↦ ‖x‖⁻¹ • x) W0 :=
    (hnorm_cd.inv fun x hx ↦ norm_ne_zero_iff.mpr hx).smul contDiffOn_id
  exact ((contDiff_mollRaw ε hf).contDiffOn.comp hunit_cd (mapsTo_univ _ _)).const_smul
    (mollMass ε)⁻¹

private lemma fderiv_mollRaw_apply (ε : ℝ) {f : Vec3 → Vec3}
    (hf : Integrable (fun y : S2 ↦ f y.1) sphereMeasure2) (x v : Vec3) :
    fderiv ℝ (mollRaw ε f) x v =
      ∫ y : S2, (deriv (mollProfile ε) ⟪x, y.1⟫ * ⟪y.1, v⟫) • f y.1 ∂sphereMeasure2 := by
  rw [(hasFDerivAt_mollRaw ε hf x).fderiv]
  obtain ⟨M, -, hM⟩ := mollRaw_fderiv_bound ε f x
  have hint : Integrable (fun y : S2 ↦
      (deriv (mollProfile ε) ⟪x, y.1⟫ • innerSL ℝ y.1).smulRight (f y.1)) sphereMeasure2 :=
    (hf.norm.const_mul M).mono' (mollRaw_fderiv_aestronglyMeasurable ε hf x)
      (.of_forall fun y ↦ hM y x (Metric.mem_ball_self one_pos))
  rw [ContinuousLinearMap.integral_apply hint v]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]

private lemma memLp_coord_S2 {u : S2 → Vec3} (hu : MemLp u 2 sphereMeasure2) (α : Fin 3) :
    MemLp (fun y : S2 ↦ u y α) 2 sphereMeasure2 :=
  hu.norm.mono'
    ((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (.of_forall fun y ↦ PiLp.norm_apply_le (u y) α)

private lemma weakSphereGrad_killing_ibp {d : Vec3 → Vec3} (hd : MemSphereH1 d)
    (i j α : Fin 3) {φ : Vec3 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ y : S2, (y.1 i * weakSphereGrad d j y.1 α - y.1 j * weakSphereGrad d i y.1 α) * φ y.1
        ∂sphereMeasure2) =
      -(∫ y : S2, d y.1 α * killingDerivScalar i j φ y.1 ∂sphereMeasure2) := by
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd)
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 ↦ y i * φ y) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul hφ
  have hpj : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 ↦ y j * φ y) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.mul hφ
  have h1 := hw.2.2.2 j α (fun y ↦ y i * φ y) hpi
  have h2 := hw.2.2.2 i α (fun y ↦ y j * φ y) hpj
  have hlp_d : MemLp (fun y : S2 ↦ d y.1 α) 2 sphereMeasure2 := memLp_coord_S2 hw.1 α
  have hlp_G : ∀ k : Fin 3, MemLp (fun y : S2 ↦ weakSphereGrad d k y.1 α) 2 sphereMeasure2 :=
    fun k ↦ memLp_coord_S2 (hw.2.1 k) α
  have hlp_c : ∀ f : Vec3 → ℝ, Continuous f → MemLp (fun y : S2 ↦ f y.1) 2 sphereMeasure2 :=
    fun f hf ↦ memLp_of_continuous_S2 (hf.comp continuous_subtype_val)
  have hint_gj : Integrable (fun y : S2 ↦ weakSphereGrad d j y.1 α * (y.1 i * φ y.1))
      sphereMeasure2 := (hlp_G j).integrable_mul (hlp_c _ hpi.continuous)
  have hint_gi : Integrable (fun y : S2 ↦ weakSphereGrad d i y.1 α * (y.1 j * φ y.1))
      sphereMeasure2 := (hlp_G i).integrable_mul (hlp_c _ hpj.continuous)
  have hint_s1 : Integrable (fun y : S2 ↦ d y.1 α * sphereGrad (fun y ↦ y i * φ y) y.1 j)
      sphereMeasure2 :=
    hlp_d.integrable_mul (memLp_of_continuous_S2
      (continuous_sphereGrad_on_sphere isOpen_univ (subset_univ _)
        (hpi.of_le (by simp)).contDiffOn j))
  have hint_s2 : Integrable (fun y : S2 ↦ d y.1 α * sphereGrad (fun y ↦ y j * φ y) y.1 i)
      sphereMeasure2 :=
    hlp_d.integrable_mul (memLp_of_continuous_S2
      (continuous_sphereGrad_on_sphere isOpen_univ (subset_univ _)
        (hpj.of_le (by simp)).contDiffOn i))
  have hlhs_split :
      (∫ y : S2, (y.1 i * weakSphereGrad d j y.1 α - y.1 j * weakSphereGrad d i y.1 α) * φ y.1
          ∂sphereMeasure2) =
        (∫ y : S2, weakSphereGrad d j y.1 α * (y.1 i * φ y.1) ∂sphereMeasure2) -
        (∫ y : S2, weakSphereGrad d i y.1 α * (y.1 j * φ y.1) ∂sphereMeasure2) := by
    rw [← integral_sub hint_gj hint_gi]
    congr 1; ext y; ring
  have hcancel : (∫ y : S2, y.1 j * d y.1 α * (y.1 i * φ y.1) ∂sphereMeasure2) =
      ∫ y : S2, y.1 i * d y.1 α * (y.1 j * φ y.1) ∂sphereMeasure2 := by
    congr 1; ext y; ring
  rw [hlhs_split, h1, h2, hcancel]
  have hsub_eq :
      (-(∫ y : S2, d y.1 α * sphereGrad (fun y ↦ y i * φ y) y.1 j ∂sphereMeasure2) +
          2 * ∫ y : S2, y.1 i * d y.1 α * (y.1 j * φ y.1) ∂sphereMeasure2) -
        (-(∫ y : S2, d y.1 α * sphereGrad (fun y ↦ y j * φ y) y.1 i ∂sphereMeasure2) +
          2 * ∫ y : S2, y.1 i * d y.1 α * (y.1 j * φ y.1) ∂sphereMeasure2) =
      -((∫ y : S2, d y.1 α * sphereGrad (fun y ↦ y i * φ y) y.1 j ∂sphereMeasure2) -
        (∫ y : S2, d y.1 α * sphereGrad (fun y ↦ y j * φ y) y.1 i ∂sphereMeasure2)) := by ring
  rw [hsub_eq, ← integral_sub hint_s1 hint_s2]
  congr 1; congr 1; ext y
  have hsg1 := sphereGrad_mul (f := fun z : Vec3 ↦ z i)
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt (hφ.differentiable (by simp) y.1) j
  have hsg2 := sphereGrad_mul (f := fun z : Vec3 ↦ z j)
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt (hφ.differentiable (by simp) y.1) i
  rw [hsg1, hsg2, sphereGrad_coord, sphereGrad_coord, killingDerivScalar_apply]
  have hif : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [hif, sphereGrad_apply, sphereGrad_apply]
  ring

private lemma killingDeriv_mollMap {d : Vec3 → Vec3} (hd : MemSphereH1 d)
    (ε : ℝ) {z : Vec3} (hz : z ∈ S2) (i j : Fin 3) :
    z i • sphereVecGrad j (mollMap ε d) z - z j • sphereVecGrad i (mollMap ε d) z =
      mollMap ε (fun y ↦ y i • weakSphereGrad d j y - y j • weakSphereGrad d i y) z := by
  have hd_int : Integrable (fun y : S2 ↦ d y.1) sphereMeasure2 :=
    integrable_of_memLp2 ((isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd)).1
  have hm_eq : ∀ k : Fin 3, sphereVecGrad k (mollMap ε d) z =
      (mollMass ε)⁻¹ • sphereVecGrad k (mollRaw ε d) z := by
    intro k
    have hagree : EqOn (mollMap ε d) (fun x ↦ (mollMass ε)⁻¹ • mollRaw ε d x) S2 := fun x hx ↦ by
      simp only [sphereMollMap_def, mollRaw, mem_sphere_zero_iff_norm.mp hx, inv_one, one_smul]
    rw [sphereVecGrad_eq_of_eq_on_sphere isClosed_singleton.isOpen_compl sphere_subset_compl_zero
      (contDiffOn_mollMap ε hd_int) ((contDiff_mollRaw ε hd_int).const_smul _).contDiffOn hagree hz]
    ext α
    simp only [sphereVecGrad_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff_c : DifferentiableAt ℝ (fun x ↦ mollRaw ε d x α) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) α).differentiableAt.comp z
        (hasFDerivAt_mollRaw ε hd_int z).differentiableAt)
    have hsg := sphereGrad_mul (differentiableAt_const (mollMass ε)⁻¹) hdiff_c k (x := z)
    have hzero : sphereGrad (fun _ : Vec3 ↦ (mollMass ε)⁻¹) z k = 0 := by
      simp
    rw [hsg, hzero, mul_zero, add_zero]
  rw [hm_eq j, hm_eq i]
  ext α
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  simp only [sphereMollMap_def, hz_norm, inv_one, one_smul, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hrhs_eval :
      (∫ y : S2, mollKernel ε z y.1 •
          (y.1 i • weakSphereGrad d j y.1 - y.1 j • weakSphereGrad d i y.1) ∂sphereMeasure2) α =
        ∫ y : S2, (y.1 i * weakSphereGrad d j y.1 α - y.1 j * weakSphereGrad d i y.1 α) *
          mollKernel ε z y.1 ∂sphereMeasure2 := by
    have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd)
    have hcoord_int : ∀ a b : Fin 3,
        Integrable (fun y : S2 ↦ y.1 a • weakSphereGrad d b y.1) sphereMeasure2 := fun a b ↦ by
      refine (integrable_of_memLp2 (hw.2.1 b)).norm.mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
          continuous_subtype_val).aestronglyMeasurable.smul
          (hw.2.1 b).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have hle : |y.1 a| ≤ 1 := by
        have := PiLp.norm_apply_le y.1 a
        rwa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp y.2] at this
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    have hint_f : Integrable (fun y : S2 ↦ mollKernel ε z y.1 •
        (y.1 i • weakSphereGrad d j y.1 - y.1 j • weakSphereGrad d i y.1)) sphereMeasure2 := by
      have hsub := (hcoord_int i j).sub (hcoord_int j i)
      refine hsub.norm.mono'
        (((mollKernel_cont_right ε z).comp continuous_subtype_val).aestronglyMeasurable.smul
          hsub.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (mollKernel_nonneg ε z y.1)]
      exact mul_le_of_le_one_left (norm_nonneg _) (mollKernel_le_one ε z y.1)
    have heval := (EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm hint_f
    rw [show (∫ y : S2, mollKernel ε z y.1 •
          (y.1 i • weakSphereGrad d j y.1 - y.1 j • weakSphereGrad d i y.1) ∂sphereMeasure2) α =
        (EuclideanSpace.proj (𝕜 := ℝ) α) (∫ y : S2, mollKernel ε z y.1 •
          (y.1 i • weakSphereGrad d j y.1 - y.1 j • weakSphereGrad d i y.1) ∂sphereMeasure2)
      from rfl, ← heval]
    congr 1; ext y
    change (mollKernel ε z y.1 •
        (y.1 i • weakSphereGrad d j y.1 - y.1 j • weakSphereGrad d i y.1)) α = _
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [hrhs_eval]
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 ↦ mollKernel ε z y) :=
    (mollProfile_contDiff ε).comp (contDiff_const.inner ℝ contDiff_id)
  rw [weakSphereGrad_killing_ibp hd i j α hφ_cd]
  have hraw_kill :
      z i * sphereVecGrad j (mollRaw ε d) z α - z j * sphereVecGrad i (mollRaw ε d) z α =
        -(∫ y : S2, d y.1 α * killingDerivScalar i j (fun y ↦ mollKernel ε z y) y.1
          ∂sphereMeasure2) := by
    have hdiff_raw : DifferentiableAt ℝ (mollRaw ε d) z :=
      (hasFDerivAt_mollRaw ε hd_int z).differentiableAt
    have hcpd : ∀ k : Fin 3, coordPartialDeriv k (fun x ↦ mollRaw ε d x α) z =
        (fderiv ℝ (mollRaw ε d) z (EuclideanSpace.single k (1 : ℝ))) α := fun k ↦ by
      have hp : HasFDerivAt (fun x ↦ mollRaw ε d x α)
          ((EuclideanSpace.proj (𝕜 := ℝ) α).comp (fderiv ℝ (mollRaw ε d) z)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp z hdiff_raw.hasFDerivAt
      rw [coordPartialDeriv_apply, hp.fderiv]; rfl
    set v : Vec3 := z i • EuclideanSpace.single j (1 : ℝ) - z j • EuclideanSpace.single i (1 : ℝ)
    have hcomb :
        z i * sphereVecGrad j (mollRaw ε d) z α - z j * sphereVecGrad i (mollRaw ε d) z α =
          (fderiv ℝ (mollRaw ε d) z v) α := by
      rw [sphereVecGrad_apply, sphereVecGrad_apply, sphereGrad_apply, sphereGrad_apply]
      simp only [v, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hcpd j, hcpd i]
      ring
    rw [hcomb, fderiv_mollRaw_apply ε hd_int z v]
    have hg'_cont : Continuous (deriv (mollProfile ε)) :=
      (mollProfile_contDiff ε).continuous_deriv (by simp)
    obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := -(1 : ℝ)) (b := 1)).exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num)) hg'_cont.abs.continuousOn
    have hint_v : Integrable (fun y : S2 ↦
        (deriv (mollProfile ε) ⟪z, y.1⟫ * ⟪y.1, v⟫) • d y.1) sphereMeasure2 := by
      have hsc : Continuous (fun y : S2 ↦ deriv (mollProfile ε) ⟪z, y.1⟫ * ⟪y.1, v⟫) :=
        (hg'_cont.comp (continuous_const.inner continuous_subtype_val)).mul
          (continuous_subtype_val.inner continuous_const)
      refine (hd_int.norm.const_mul ((|deriv (mollProfile ε) t₀| + 1) * ‖v‖)).mono'
        (hsc.aestronglyMeasurable.smul hd_int.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
      have hinn : ⟪z, y.1⟫ ∈ Set.Icc (-(1 : ℝ)) 1 := by
        rw [Set.mem_Icc]
        exact abs_le.mp (by calc |⟪z, y.1⟫| ≤ ‖z‖ * ‖y.1‖ := abs_real_inner_le_norm z y.1
          _ = 1 := by rw [hz_norm, hy, mul_one])
      have hg'_le : |deriv (mollProfile ε) ⟪z, y.1⟫| ≤ |deriv (mollProfile ε) t₀| + 1 := by
        have hmax : |deriv (mollProfile ε) ⟪z, y.1⟫| ≤ |deriv (mollProfile ε) t₀| := ht₀ hinn
        linarith
      have hv_le : |⟪y.1, v⟫| ≤ ‖v‖ := by
        calc |⟪y.1, v⟫| ≤ ‖y.1‖ * ‖v‖ := abs_real_inner_le_norm y.1 v
          _ = ‖v‖ := by rw [hy, one_mul]
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      gcongr
    have heval := (EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm hint_v
    rw [show (∫ y : S2, (deriv (mollProfile ε) ⟪z, y.1⟫ * ⟪y.1, v⟫) • d y.1 ∂sphereMeasure2) α =
        (EuclideanSpace.proj (𝕜 := ℝ) α)
          (∫ y : S2, (deriv (mollProfile ε) ⟪z, y.1⟫ * ⟪y.1, v⟫) • d y.1 ∂sphereMeasure2)
      from rfl, ← heval, ← integral_neg]
    congr 1; ext y
    change ((deriv (mollProfile ε) ⟪z, y.1⟫ * ⟪y.1, v⟫) • d y.1) α = _
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hkill_ker : killingDerivScalar i j (fun w ↦ mollKernel ε z w) y.1 =
        deriv (mollProfile ε) ⟪z, y.1⟫ * (y.1 i * z j - y.1 j * z i) := by
      have hfd_ker : HasFDerivAt (fun w : Vec3 ↦ mollKernel ε z w)
          (deriv (mollProfile ε) ⟪z, y.1⟫ • innerSL ℝ z) y.1 := by
        have hg_at : HasDerivAt (mollProfile ε) (deriv (mollProfile ε) ⟪z, y.1⟫) ⟪z, y.1⟫ :=
          ((mollProfile_contDiff ε).differentiable (by simp) ⟪z, y.1⟫).hasDerivAt
        exact hg_at.comp_hasFDerivAt y.1 (innerSL ℝ z).hasFDerivAt
      have hcp_k : ∀ k : Fin 3, coordPartialDeriv k (fun w ↦ mollKernel ε z w) y.1 =
          deriv (mollProfile ε) ⟪z, y.1⟫ * z k := fun k ↦ by
        rw [coordPartialDeriv_apply, hfd_ker.fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul]
        congr 1
        simp [PiLp.inner_apply]
      rw [killingDerivScalar_apply, hcp_k i, hcp_k j]
      ring
    have hv_inn : ⟪y.1, v⟫ = z i * y.1 j - z j * y.1 i := by
      simp only [v, inner_sub_right, PiLp.inner_apply]
      simp
    rw [hkill_ker, hv_inn]
    ring
  calc z i * ((mollMass ε)⁻¹ * sphereVecGrad j (mollRaw ε d) z α) -
        z j * ((mollMass ε)⁻¹ * sphereVecGrad i (mollRaw ε d) z α)
      = (mollMass ε)⁻¹ *
          (z i * sphereVecGrad j (mollRaw ε d) z α - z j * sphereVecGrad i (mollRaw ε d) z α) := by
        ring
    _ = (mollMass ε)⁻¹ *
          -(∫ y : S2, d y.1 α * killingDerivScalar i j (fun y ↦ mollKernel ε z y) y.1
            ∂sphereMeasure2) := by rw [hraw_kill]

private lemma sphereVecGrad_mollMap {d : Vec3 → Vec3} (hd : MemSphereH1 d)
    (ε : ℝ) {z : Vec3} (hz : z ∈ S2) (k : Fin 3) :
    sphereVecGrad k (mollMap ε d) z =
      ∑ j : Fin 3, z j •
        mollMap ε (fun y ↦ y j • weakSphereGrad d k y - y k • weakSphereGrad d j y) z := by
  have hsum : ∑ j : Fin 3, z j •
      mollMap ε (fun y ↦ y j • weakSphereGrad d k y - y k • weakSphereGrad d j y) z =
      ∑ j : Fin 3, z j • (z j • sphereVecGrad k (mollMap ε d) z -
        z k • sphereVecGrad j (mollMap ε d) z) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [killingDeriv_mollMap hd ε hz j k]
  rw [hsum]
  ext α
  have hz2 := (mem_sphere_zero_one_three_iff z).mp hz
  have htan := sphereGrad_inner_self (fun x ↦ mollMap ε d x α) hz
  rw [PiLp.inner_apply] at htan
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at htan
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    sphereVecGrad_apply]
  linear_combination -(sphereGrad (fun x ↦ mollMap ε d x α) z k) * hz2 + z k * htan

/-! ### Piece B3: General $L^2(\mathbb{S}^2)$ approximate identity -/

private lemma norm_sq_mollMap_le {ε : ℝ} (hε : 0 < ε) {f : Vec3 → Vec3}
    (hf : MemLp (fun y : S2 ↦ f y.1) 2 sphereMeasure2) {x : Vec3} (hx : x ∈ S2) :
    ‖mollMap ε f x‖ ^ 2 ≤
      (mollMass ε)⁻¹ * ∫ y : S2, mollKernel ε x y.1 * ‖f y.1‖ ^ 2 ∂sphereMeasure2 := by
  have hm_pos : 0 < mollMass ε := mollMass_pos hε
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hf_int : Integrable (fun y : S2 ↦ f y.1) sphereMeasure2 := integrable_of_memLp2 hf
  have h1 : ‖mollMap ε f x‖ ≤
      (mollMass ε)⁻¹ * ∫ y : S2, mollKernel ε x y.1 * ‖f y.1‖ ∂sphereMeasure2 := by
    simp only [sphereMollMap_def, hx_norm, inv_one, one_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    gcongr
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1; ext y
    rw [norm_smul, Real.norm_of_nonneg (mollKernel_nonneg ε x y.1)]
  have hint_w : Integrable (fun y : S2 ↦ mollKernel ε x y.1) sphereMeasure2 :=
    ((mollKernel_cont_right ε x).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_w1 : Integrable (fun y : S2 ↦ mollKernel ε x y.1 * ‖f y.1‖) sphereMeasure2 :=
    hf_int.norm.mono'
      (((mollKernel_cont_right ε x).comp continuous_subtype_val).aestronglyMeasurable.mul
        hf_int.norm.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mollKernel_nonneg _ _ _) (norm_nonneg _))]
        exact mul_le_of_le_one_left (norm_nonneg _) (mollKernel_le_one _ _ _))
  have hint_w2 : Integrable (fun y : S2 ↦ mollKernel ε x y.1 * ‖f y.1‖ ^ 2) sphereMeasure2 :=
    (integrable_norm_sq_of_memLp2 hf).mono'
      (((mollKernel_cont_right ε x).comp continuous_subtype_val).aestronglyMeasurable.mul
        (integrable_norm_sq_of_memLp2 hf).aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mollKernel_nonneg _ _ _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (mollKernel_le_one _ _ _))
  set A : ℝ := ∫ y : S2, mollKernel ε x y.1 * ‖f y.1‖ ∂sphereMeasure2
  set B : ℝ := ∫ y : S2, mollKernel ε x y.1 * ‖f y.1‖ ^ 2 ∂sphereMeasure2
  have hcs : A ^ 2 ≤ mollMass ε * B := by
    let t : ℝ := A / mollMass ε
    have hnn : 0 ≤ ∫ y : S2, mollKernel ε x y.1 * (t - ‖f y.1‖) ^ 2 ∂sphereMeasure2 :=
      integral_nonneg fun y ↦ mul_nonneg (mollKernel_nonneg _ _ _) (sq_nonneg _)
    have hexp : (∫ y : S2, mollKernel ε x y.1 * (t - ‖f y.1‖) ^ 2 ∂sphereMeasure2) =
        t ^ 2 * mollMass ε - 2 * t * A + B := by
      have hterm : (fun y : S2 ↦ mollKernel ε x y.1 * (t - ‖f y.1‖) ^ 2) =
          fun y : S2 ↦ (t ^ 2 * mollKernel ε x y.1 - (2 * t) * (mollKernel ε x y.1 * ‖f y.1‖)) +
            mollKernel ε x y.1 * ‖f y.1‖ ^ 2 := funext fun y ↦ by ring
      have hi_t1 : Integrable (fun y : S2 ↦ t ^ 2 * mollKernel ε x y.1) sphereMeasure2 :=
        hint_w.const_mul (t ^ 2)
      have hi_t2 : Integrable (fun y : S2 ↦ (2 * t) * (mollKernel ε x y.1 * ‖f y.1‖))
          sphereMeasure2 := hint_w1.const_mul (2 * t)
      have hsub : Integrable (fun y : S2 ↦ t ^ 2 * mollKernel ε x y.1 -
          (2 * t) * (mollKernel ε x y.1 * ‖f y.1‖)) sphereMeasure2 := hi_t1.sub hi_t2
      rw [hterm, integral_add hsub hint_w2, integral_sub hi_t1 hi_t2,
        integral_const_mul, integral_const_mul, integral_mollKernel_eq_mollMass ε hx]
    rw [hexp] at hnn
    have hcalc : t ^ 2 * mollMass ε - 2 * t * A + B = B - A ^ 2 / mollMass ε := by
      dsimp [t]; field_simp [hm_pos.ne']; ring
    rw [hcalc] at hnn
    have hdiv : A ^ 2 / mollMass ε ≤ B := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hm_pos).mp hdiv
  have hA_nn : 0 ≤ A := integral_nonneg fun y ↦ mul_nonneg (mollKernel_nonneg _ _ _) (norm_nonneg _)
  have hsq : ‖mollMap ε f x‖ ^ 2 ≤ ((mollMass ε)⁻¹ * A) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ‖mollMap ε f x‖ ^ 2
      ≤ (mollMass ε)⁻¹ ^ 2 * A ^ 2 := by rw [mul_pow] at hsq; exact hsq
    _ ≤ (mollMass ε)⁻¹ ^ 2 * (mollMass ε * B) := by gcongr
    _ = (mollMass ε)⁻¹ * B := by field_simp [hm_pos.ne']

private lemma mollMap_L2_contraction {ε : ℝ} (hε : 0 < ε) {f : Vec3 → Vec3}
    (hf : MemLp (fun y : S2 ↦ f y.1) 2 sphereMeasure2) :
    (∫ x : S2, ‖mollMap ε f x.1‖ ^ 2 ∂sphereMeasure2) ≤
      ∫ y : S2, ‖f y.1‖ ^ 2 ∂sphereMeasure2 := by
  have hm_pos : 0 < mollMass ε := mollMass_pos hε
  have hf_int : Integrable (fun y : S2 ↦ f y.1) sphereMeasure2 := integrable_of_memLp2 hf
  have hcont_m : Continuous (fun x : S2 ↦ mollMap ε f x.1) :=
    (contDiffOn_mollMap ε hf_int).continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ sphere_subset_compl_zero x.2
  have hint_lhs : Integrable (fun x : S2 ↦ ‖mollMap ε f x.1‖ ^ 2) sphereMeasure2 :=
    (hcont_m.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod_int : Integrable (fun p : S2 × S2 ↦ mollKernel ε p.1.1 p.2.1 * ‖f p.2.1‖ ^ 2)
      (sphereMeasure2.prod sphereMeasure2) := by
    have hcont_k : Continuous (fun p : S2 × S2 ↦ mollKernel ε p.1.1 p.2.1) :=
      (mollProfile_contDiff ε).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd))
    have hdom : Integrable (fun p : S2 × S2 ↦ (1 : ℝ) * ‖f p.2.1‖ ^ 2)
        (sphereMeasure2.prod sphereMeasure2) :=
      (integrable_const (1 : ℝ)).mul_prod (integrable_norm_sq_of_memLp2 hf)
    refine hdom.mono' (hcont_k.aestronglyMeasurable.mul
      ((integrable_norm_sq_of_memLp2 hf).aestronglyMeasurable.comp_snd)) (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mollKernel_nonneg _ _ _) (sq_nonneg _)), one_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (mollKernel_le_one _ _ _)
  have hint_rhs : Integrable
      (fun x : S2 ↦ (mollMass ε)⁻¹ * ∫ y : S2, mollKernel ε x.1 y.1 * ‖f y.1‖ ^ 2 ∂sphereMeasure2)
      sphereMeasure2 :=
    hprod_int.integral_prod_left.const_mul _
  have hmono : (∫ x : S2, ‖mollMap ε f x.1‖ ^ 2 ∂sphereMeasure2) ≤
      ∫ x : S2, (mollMass ε)⁻¹ * ∫ y : S2, mollKernel ε x.1 y.1 * ‖f y.1‖ ^ 2 ∂sphereMeasure2
        ∂sphereMeasure2 :=
    integral_mono hint_lhs hint_rhs fun x ↦ norm_sq_mollMap_le hε hf x.2
  rw [integral_const_mul, integral_integral_swap hprod_int] at hmono
  have hinner : ∀ y : S2, (∫ x : S2, mollKernel ε x.1 y.1 * ‖f y.1‖ ^ 2 ∂sphereMeasure2) =
      mollMass ε * ‖f y.1‖ ^ 2 := fun y ↦ by
    rw [integral_mul_const]
    have hsym : (fun x : S2 ↦ mollKernel ε x.1 y.1) = fun x : S2 ↦ mollKernel ε y.1 x.1 :=
      funext fun x ↦ mollKernel_symm ε x.1 y.1
    rw [hsym, integral_mollKernel_eq_mollMass ε y.2]
  simp_rw [hinner, integral_const_mul] at hmono
  have hcancel : (mollMass ε)⁻¹ * (mollMass ε * ∫ y : S2, ‖f y.1‖ ^ 2 ∂sphereMeasure2) =
      ∫ y : S2, ‖f y.1‖ ^ 2 ∂sphereMeasure2 := by
    rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  rwa [hcancel] at hmono

private lemma mollMap_sub {ε : ℝ} {f g : Vec3 → Vec3}
    (hf : Integrable (fun y : S2 ↦ f y.1) sphereMeasure2)
    (hg : Integrable (fun y : S2 ↦ g y.1) sphereMeasure2) (x : Vec3) :
    mollMap ε (fun y ↦ f y - g y) x = mollMap ε f x - mollMap ε g x := by
  simp only [sphereMollMap_def, ← smul_sub]
  congr 1
  have h1 : Integrable (fun y : S2 ↦ mollKernel ε (‖x‖⁻¹ • x) y.1 • f y.1) sphereMeasure2 :=
    hf.norm.mono' (((mollKernel_cont_right ε _).comp
      continuous_subtype_val).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) (.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg (mollKernel_nonneg _ _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (mollKernel_le_one _ _ _))
  have h2 : Integrable (fun y : S2 ↦ mollKernel ε (‖x‖⁻¹ • x) y.1 • g y.1) sphereMeasure2 :=
    hg.norm.mono' (((mollKernel_cont_right ε _).comp
      continuous_subtype_val).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) (.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg (mollKernel_nonneg _ _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (mollKernel_le_one _ _ _))
  rw [← integral_sub h1 h2]
  congr 1; ext y; rw [smul_sub]

private lemma mollMap_cont_unif_bound {ε δ γ : ℝ} (hε0 : 0 < ε) (hε_lt : ε < δ)
    {ψ : S2 → Vec3} {ψE : Vec3 → Vec3} (hψE_eq : ∀ y : S2, ψE y.1 = ψ y)
    (hψE_c : Continuous (fun y : S2 ↦ ψE y.1))
    (hδ : ∀ ⦃a b : S2⦄, dist a b < δ → dist (ψ a) (ψ b) < γ) (x : S2) :
    ‖mollMap ε ψE x.1 - ψE x.1‖ ≤ γ := by
  have hm_pos : 0 < mollMass ε := mollMass_pos hε0
  have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hdiff_eq : mollMap ε ψE x.1 - ψE x.1 =
      (mollMass ε)⁻¹ • ∫ y : S2, mollKernel ε x.1 y.1 • (ψE y.1 - ψE x.1) ∂sphereMeasure2 := by
    have hint1 : Integrable (fun y : S2 ↦ mollKernel ε x.1 y.1 • ψE y.1) sphereMeasure2 :=
      (((mollKernel_cont_right ε x.1).comp continuous_subtype_val).smul
        hψE_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun y : S2 ↦ mollKernel ε x.1 y.1 • ψE x.1) sphereMeasure2 :=
      (((mollKernel_cont_right ε x.1).comp continuous_subtype_val).smul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hconst : (mollMass ε)⁻¹ • ∫ y : S2, mollKernel ε x.1 y.1 • ψE x.1 ∂sphereMeasure2 =
        ψE x.1 := by
      rw [integral_smul_const, integral_mollKernel_eq_mollMass ε x.2, smul_smul,
        inv_mul_cancel₀ hm_pos.ne', one_smul]
    conv_lhs => rw [← hconst]
    rw [mollMap, sphereMollMap_def, hx_norm, inv_one, one_smul, ← smul_sub,
      ← integral_sub hint1 hint2]
    congr 1
    exact integral_congr_ae (.of_forall fun y ↦ (smul_sub _ _ _).symm)
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  have hbound_int : (∫ y : S2, ‖mollKernel ε x.1 y.1 • (ψE y.1 - ψE x.1)‖ ∂sphereMeasure2) ≤
      γ * mollMass ε := by
    rw [← integral_mollKernel_eq_mollMass ε x.2, ← integral_const_mul]
    have hi1 : Integrable (fun y : S2 ↦ ‖mollKernel ε x.1 y.1 • (ψE y.1 - ψE x.1)‖)
        sphereMeasure2 :=
      ((((mollKernel_cont_right ε x.1).comp continuous_subtype_val).smul
        (hψE_c.sub continuous_const)).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun y : S2 ↦ γ * mollKernel ε x.1 y.1) sphereMeasure2 :=
      (((mollKernel_cont_right ε x.1).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul γ
    refine integral_mono hi1 hi2 fun y ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (mollKernel_nonneg ε x.1 y.1)]
    by_cases hlt : ‖x.1 - y.1‖ < ε
    · have hdist : dist y x < δ := by
        rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
        exact lt_trans hlt hε_lt
      have hnear : ‖ψE y.1 - ψE x.1‖ ≤ γ := by
        rw [hψE_eq y, hψE_eq x, ← dist_eq_norm]
        exact (hδ hdist).le
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnear (mollKernel_nonneg _ _ _)
    · push Not at hlt
      rw [mollKernel_eq_zero_of_ge hε0 x.2 y.2 hlt, zero_mul, mul_zero]
  calc (mollMass ε)⁻¹ * ‖∫ y : S2, mollKernel ε x.1 y.1 • (ψE y.1 - ψE x.1) ∂sphereMeasure2‖
      ≤ (mollMass ε)⁻¹ *
          ∫ y : S2, ‖mollKernel ε x.1 y.1 • (ψE y.1 - ψE x.1)‖ ∂sphereMeasure2 := by
        gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (mollMass ε)⁻¹ * (γ * mollMass ε) := by gcongr
    _ = γ := by field_simp [hm_pos.ne']

private lemma exists_continuous_L2_approx_S2 {f : Vec3 → Vec3}
    (hf : MemLp (fun y : S2 ↦ f y.1) 2 sphereMeasure2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : S2 → Vec3, Continuous ψ ∧ (∫ y : S2, ‖f y.1 - ψ y‖ ^ 2 ∂sphereMeasure2) ≤ δ := by
  have hf' : MemLp (fun y : S2 ↦ f y.1) (ENNReal.ofReal 2) sphereMeasure2 := by
    simpa [ENNReal.ofReal_ofNat] using hf
  obtain ⟨ψ, -, hψ_le, hψ_c, -⟩ := hf'.exists_hasCompactSupport_integral_rpow_sub_le two_pos hδ
  exact ⟨ψ, hψ_c, by simpa [Real.rpow_two] using hψ_le⟩

private lemma sq_le_three_mul_sq {d a b c : ℝ} (hd : 0 ≤ d) (h : d ≤ a + b + c) :
    d ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  have hsq := pow_le_pow_left₀ hd h 2
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma mollMap_three_way_bound {ε : ℝ} {f ψE : Vec3 → Vec3}
    (hf : MemLp (fun y : S2 ↦ f y.1) 2 sphereMeasure2)
    (hψE_c : Continuous (fun y : S2 ↦ ψE y.1)) :
    (∫ x : S2, ‖mollMap ε f x.1 - f x.1‖ ^ 2 ∂sphereMeasure2) ≤
      3 * (∫ x : S2, ‖mollMap ε (fun y ↦ f y - ψE y) x.1‖ ^ 2 ∂sphereMeasure2) +
      3 * (∫ x : S2, ‖mollMap ε ψE x.1 - ψE x.1‖ ^ 2 ∂sphereMeasure2) +
      3 * (∫ x : S2, ‖f x.1 - ψE x.1‖ ^ 2 ∂sphereMeasure2) := by
  have hψE_lp : MemLp (fun y : S2 ↦ ψE y.1) 2 sphereMeasure2 := memLp_of_continuous_S2 hψE_c
  have hf_int := integrable_of_memLp2 hf
  have hψE_int := integrable_of_memLp2 hψE_lp
  have hdiff_lp : MemLp (fun y : S2 ↦ f y.1 - ψE y.1) 2 sphereMeasure2 := hf.sub hψE_lp
  have hc_f : Continuous (fun x : S2 ↦ mollMap ε f x.1) :=
    (contDiffOn_mollMap ε hf_int).continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ sphere_subset_compl_zero x.2
  have hsub_int : Integrable (fun y : S2 ↦ f y.1 - ψE y.1) sphereMeasure2 := hf_int.sub hψE_int
  have hc_d : Continuous (fun x : S2 ↦ mollMap ε (fun y ↦ f y - ψE y) x.1) :=
    (contDiffOn_mollMap (f := fun y ↦ f y - ψE y) ε hsub_int).continuousOn.comp_continuous
      continuous_subtype_val fun x ↦ sphere_subset_compl_zero x.2
  have hc_ψ : Continuous (fun x : S2 ↦ mollMap ε ψE x.1) :=
    (contDiffOn_mollMap ε hψE_int).continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ sphere_subset_compl_zero x.2
  have hi1 : Integrable (fun x : S2 ↦ 3 * ‖mollMap ε (fun y ↦ f y - ψE y) x.1‖ ^ 2)
      sphereMeasure2 :=
    ((hc_d.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul 3
  have hi2 : Integrable (fun x : S2 ↦ 3 * ‖mollMap ε ψE x.1 - ψE x.1‖ ^ 2) sphereMeasure2 :=
    (((hc_ψ.sub hψE_c).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul 3
  have hi3 : Integrable (fun x : S2 ↦ 3 * ‖f x.1 - ψE x.1‖ ^ 2) sphereMeasure2 :=
    (integrable_norm_sq_of_memLp2 hdiff_lp).const_mul 3
  have hi12 : Integrable (fun x : S2 ↦
      3 * ‖mollMap ε (fun y ↦ f y - ψE y) x.1‖ ^ 2 + 3 * ‖mollMap ε ψE x.1 - ψE x.1‖ ^ 2)
      sphereMeasure2 := hi1.add hi2
  have hi : Integrable (fun x : S2 ↦
      (3 * ‖mollMap ε (fun y ↦ f y - ψE y) x.1‖ ^ 2 + 3 * ‖mollMap ε ψE x.1 - ψE x.1‖ ^ 2) +
        3 * ‖f x.1 - ψE x.1‖ ^ 2) sphereMeasure2 := hi12.add hi3
  have hint_tot : Integrable (fun x : S2 ↦ ‖mollMap ε f x.1 - f x.1‖ ^ 2) sphereMeasure2 :=
    integrable_norm_sq_of_memLp2 ((memLp_of_continuous_S2 hc_f).sub hf)
  have hle := integral_mono hint_tot hi fun x ↦ by
    have hsplit : mollMap ε f x.1 - f x.1 =
        mollMap ε (fun y ↦ f y - ψE y) x.1 + (mollMap ε ψE x.1 - ψE x.1) - (f x.1 - ψE x.1) := by
      rw [mollMap_sub hf_int hψE_int]; abel
    have htri : ‖mollMap ε f x.1 - f x.1‖ ≤
        ‖mollMap ε (fun y ↦ f y - ψE y) x.1‖ + ‖mollMap ε ψE x.1 - ψE x.1‖ +
          ‖f x.1 - ψE x.1‖ := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact sq_le_three_mul_sq (norm_nonneg _) htri
  rw [integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hle
  exact hle

private lemma mollMap_tendsto_L2 {f : Vec3 → Vec3}
    (hf : MemLp (fun y : S2 ↦ f y.1) 2 sphereMeasure2) :
    Tendsto (fun ε ↦ ∫ x : S2, ‖mollMap ε f x.1 - f x.1‖ ^ 2 ∂sphereMeasure2) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη9 : 0 < η / 9 := by positivity
  obtain ⟨ψ, hψ_c, hψ_sq⟩ := exists_continuous_L2_approx_S2 hf hη9
  obtain ⟨ψE, hψE_eq⟩ : ∃ ψE : Vec3 → Vec3, ∀ y : S2, ψE y.1 = ψ y :=
    ⟨Function.extend Subtype.val ψ (fun _ ↦ 0),
      fun y ↦ Subtype.val_injective.extend_apply ψ (fun _ ↦ 0) y⟩
  have hψE_c : Continuous (fun y : S2 ↦ ψE y.1) := by simpa [funext hψE_eq] using hψ_c
  have hψE_lp : MemLp (fun y : S2 ↦ ψE y.1) 2 sphereMeasure2 := memLp_of_continuous_S2 hψE_c
  have huc : UniformContinuous ψ := CompactSpace.uniformContinuous_of_continuous hψ_c
  obtain ⟨γ, hγ_pos, hγ2⟩ : ∃ γ > (0 : ℝ), γ ^ 2 = η / (9 * (4 * Real.pi + 1)) :=
    ⟨Real.sqrt (η / (9 * (4 * Real.pi + 1))), Real.sqrt_pos.mpr (by positivity),
      Real.sq_sqrt (by positivity)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc γ hγ_pos
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ_pos) fun ε hε ↦ ?_
  have hε0 : 0 < ε := hε.1
  have hε_lt : ε < δ := hε.2
  have hψ_unif : ∀ x : S2, ‖mollMap ε ψE x.1 - ψE x.1‖ ≤ γ :=
    mollMap_cont_unif_bound hε0 hε_lt hψE_eq hψE_c hδ
  have h3way := mollMap_three_way_bound (ε := ε) hf hψE_c
  have hterm1 : (∫ x : S2, ‖mollMap ε (fun y ↦ f y - ψE y) x.1‖ ^ 2 ∂sphereMeasure2) ≤ η / 9 :=
    (mollMap_L2_contraction hε0 (hf.sub hψE_lp)).trans (by simpa [hψE_eq] using hψ_sq)
  have hint_ψ_err : Integrable (fun x : S2 ↦ ‖mollMap ε ψE x.1 - ψE x.1‖ ^ 2) sphereMeasure2 := by
    have hc := (contDiffOn_mollMap ε (integrable_of_memLp2 hψE_lp)).continuousOn.comp_continuous
      continuous_subtype_val fun x ↦ sphere_subset_compl_zero x.2
    exact ((hc.sub hψE_c).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm2 : (∫ x : S2, ‖mollMap ε ψE x.1 - ψE x.1‖ ^ 2 ∂sphereMeasure2) ≤
      4 * Real.pi * γ ^ 2 := by
    have hle := integral_mono hint_ψ_err (integrable_const (γ ^ 2)) fun x ↦
      pow_le_pow_left₀ (norm_nonneg _) (hψ_unif x) 2
    rwa [integral_sphereMeasure2_const] at hle
  have hterm2' : 3 * (4 * Real.pi * γ ^ 2) < η / 3 := by
    rw [hγ2]
    have hpi : (0 : ℝ) < 4 * Real.pi + 1 := by positivity
    have hlt : 4 * Real.pi < 4 * Real.pi + 1 := by linarith
    have hmul : 3 * (4 * Real.pi * (η / (9 * (4 * Real.pi + 1)))) =
        (η / 3) * (4 * Real.pi / (4 * Real.pi + 1)) := by field_simp [hpi.ne']; ring
    rw [hmul]
    have hfrac : 4 * Real.pi / (4 * Real.pi + 1) < 1 := (div_lt_one hpi).mpr hlt
    nlinarith
  have hterm3 : (∫ x : S2, ‖f x.1 - ψE x.1‖ ^ 2 ∂sphereMeasure2) ≤ η / 9 := by
    simpa [hψE_eq] using hψ_sq
  have hnn : 0 ≤ ∫ x : S2, ‖mollMap ε f x.1 - f x.1‖ ^ 2 ∂sphereMeasure2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  change dist (∫ x : S2, ‖mollMap ε f x.1 - f x.1‖ ^ 2 ∂sphereMeasure2) 0 < η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private lemma sphereVecGrad_mollMap_tendsto_L2 {d : Vec3 → Vec3} (hd : MemSphereH1 d) (k : Fin 3) :
    Tendsto (fun ε ↦ ∫ x : S2, ‖sphereVecGrad k (mollMap ε d) x.1 - weakSphereGrad d k x.1‖ ^ 2
        ∂sphereMeasure2) (𝓝[>] 0) (𝓝 0) := by
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd)
  let K : Fin 3 → Vec3 → Vec3 := fun j y ↦ y j • weakSphereGrad d k y - y k • weakSphereGrad d j y
  have hcoord_lp : ∀ a b : Fin 3,
      MemLp (fun y : S2 ↦ y.1 a • weakSphereGrad d b y.1) 2 sphereMeasure2 := fun a b ↦ by
    refine (hw.2.1 b).norm.mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
        continuous_subtype_val).aestronglyMeasurable.smul
        (hw.2.1 b).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hle : |y.1 a| ≤ 1 := by
      have := PiLp.norm_apply_le y.1 a
      rwa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp y.2] at this
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  have hK_lp : ∀ j : Fin 3, MemLp (fun y : S2 ↦ K j y.1) 2 sphereMeasure2 :=
    fun j ↦ (hcoord_lp j k).sub (hcoord_lp k j)
  have hK_t : ∀ j : Fin 3, Tendsto
      (fun ε ↦ ∫ x : S2, ‖mollMap ε (K j) x.1 - K j x.1‖ ^ 2 ∂sphereMeasure2) (𝓝[>] 0) (𝓝 0) :=
    fun j ↦ mollMap_tendsto_L2 (hK_lp j)
  have hsum_t : Tendsto (fun ε ↦ 3 * ∑ j : Fin 3,
      ∫ x : S2, ‖mollMap ε (K j) x.1 - K j x.1‖ ^ 2 ∂sphereMeasure2) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Fin.sum_univ_three]
    have h1 := ((hK_t 0).add (hK_t 1)).add (hK_t 2)
    simpa using h1.const_mul 3
  refine squeeze_zero_norm'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_) hsum_t
  have hnn : 0 ≤ ∫ x : S2, ‖sphereVecGrad k (mollMap ε d) x.1 - weakSphereGrad d k x.1‖ ^ 2
      ∂sphereMeasure2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have hae_wg : ∀ᵐ x : S2 ∂sphereMeasure2,
      weakSphereGrad d k x.1 = ∑ j : Fin 3, x.1 j • K j x.1 := by
    filter_upwards [hw.2.2.1] with x hx
    ext α
    have hx2 := (mem_sphere_zero_one_three_iff x.1).mp x.2
    have htan : x.1 0 * weakSphereGrad d 0 x.1 α + x.1 1 * weakSphereGrad d 1 x.1 α +
        x.1 2 * weakSphereGrad d 2 x.1 α = 0 := by
      have h0 : (∑ i : Fin 3, x.1 i • weakSphereGrad d i x.1) α = 0 := by rw [hx]; rfl
      simpa [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h0
    simp only [K, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(weakSphereGrad d k x.1 α) * hx2 + x.1 k * htan
  have hd_int := integrable_of_memLp2 hw.1
  have hcont_svg : Continuous (fun x : S2 ↦ sphereVecGrad k (mollMap ε d) x.1) := by
    simp_rw [sphereVecGrad_def]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
    exact continuous_sphereGrad_on_sphere isClosed_singleton.isOpen_compl sphere_subset_compl_zero
      ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp (contDiffOn_mollMap ε hd_int)
        (mapsTo_univ _ _)) k
  have hint_lhs : Integrable
      (fun x : S2 ↦ ‖sphereVecGrad k (mollMap ε d) x.1 - weakSphereGrad d k x.1‖ ^ 2)
      sphereMeasure2 :=
    integrable_norm_sq_of_memLp2 ((memLp_of_continuous_S2 hcont_svg).sub (hw.2.1 k))
  have hint_K : ∀ j : Fin 3,
      Integrable (fun x : S2 ↦ ‖mollMap ε (K j) x.1 - K j x.1‖ ^ 2) sphereMeasure2 := fun j ↦ by
    have hc := (contDiffOn_mollMap ε (integrable_of_memLp2 (hK_lp j))).continuousOn.comp_continuous
      continuous_subtype_val fun x ↦ sphere_subset_compl_zero x.2
    exact integrable_norm_sq_of_memLp2 ((memLp_of_continuous_S2 hc).sub (hK_lp j))
  have hint_K01 : Integrable (fun x : S2 ↦
      ‖mollMap ε (K 0) x.1 - K 0 x.1‖ ^ 2 + ‖mollMap ε (K 1) x.1 - K 1 x.1‖ ^ 2) sphereMeasure2 :=
    (hint_K 0).add (hint_K 1)
  have hint_rhs : Integrable (fun x : S2 ↦ 3 * ∑ j : Fin 3, ‖mollMap ε (K j) x.1 - K j x.1‖ ^ 2)
      sphereMeasure2 := by
    simp_rw [Fin.sum_univ_three]
    exact (hint_K01.add (hint_K 2)).const_mul 3
  have hsum_int : 3 * ∑ j : Fin 3, ∫ x : S2, ‖mollMap ε (K j) x.1 - K j x.1‖ ^ 2 ∂sphereMeasure2 =
      ∫ x : S2, 3 * ∑ j : Fin 3, ‖mollMap ε (K j) x.1 - K j x.1‖ ^ 2 ∂sphereMeasure2 := by
    simp_rw [Fin.sum_univ_three]
    rw [integral_const_mul, integral_add hint_K01 (hint_K 2), integral_add (hint_K 0) (hint_K 1)]
  rw [hsum_int]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hae_wg] with x hx
  rw [sphereVecGrad_mollMap hd ε x.2 k, hx, ← Finset.sum_sub_distrib]
  have htri : ‖∑ j : Fin 3, (x.1 j • mollMap ε (K j) x.1 - x.1 j • K j x.1)‖ ≤
      ∑ j : Fin 3, ‖mollMap ε (K j) x.1 - K j x.1‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hle : |x.1 j| ≤ 1 := by
      have := PiLp.norm_apply_le x.1 j
      rwa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp x.2] at this
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  simp only [Fin.sum_univ_three] at hsq ⊢
  nlinarith [sq_nonneg (‖mollMap ε (K 0) x.1 - K 0 x.1‖ - ‖mollMap ε (K 1) x.1 - K 1 x.1‖),
    sq_nonneg (‖mollMap ε (K 0) x.1 - K 0 x.1‖ - ‖mollMap ε (K 2) x.1 - K 2 x.1‖),
    sq_nonneg (‖mollMap ε (K 1) x.1 - K 1 x.1‖ - ‖mollMap ε (K 2) x.1 - K 2 x.1‖)]

/-! ### Public API theorems for spherical mollification -/

/-- On the unit sphere $\mathbb{S}^2$, `sphereMollMap ε f x` simplifies without the radial
normalization factor. -/
theorem sphereMollMap_apply_of_mem_sphere (ε : ℝ) (f : Vec3 → Vec3) {x : Vec3}
    (hx : x ∈ Metric.sphere (0 : Vec3) 1) :
    sphereMollMap ε f x =
      (sphereMollMass ε)⁻¹ •
        ∫ y : Metric.sphere (0 : Vec3) 1, sphereMollKernel ε x y.1 • f y.1 ∂sphereMeasure2 := by
  rw [sphereMollMap_def, mem_sphere_zero_iff_norm.mp hx, inv_one, one_smul]

/-- The spherical mollifier kernel is pointwise nonnegative. -/
theorem sphereMollKernel_nonneg (ε : ℝ) (x y : Vec3) : 0 ≤ sphereMollKernel ε x y :=
  mollKernel_nonneg ε x y

/-- The spherical mollifier kernel is bounded above by $1$. -/
theorem sphereMollKernel_le_one (ε : ℝ) (x y : Vec3) : sphereMollKernel ε x y ≤ 1 :=
  mollKernel_le_one ε x y

/-- The spherical mollifier kernel is symmetric in its spatial arguments. -/
theorem sphereMollKernel_symm (ε : ℝ) (x y : Vec3) :
    sphereMollKernel ε x y = sphereMollKernel ε y x :=
  mollKernel_symm ε x y

/-- The spherical mollifier kernel vanishes on $\mathbb{S}^2$ whenever
$\|x - y\| \ge \varepsilon$. -/
theorem sphereMollKernel_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {x y : Vec3}
    (hx : x ∈ Metric.sphere (0 : Vec3) 1) (hy : y ∈ Metric.sphere (0 : Vec3) 1)
    (hge : ε ≤ ‖x - y‖) : sphereMollKernel ε x y = 0 :=
  mollKernel_eq_zero_of_ge hε hx hy hge

/-- For fixed $x \in \mathbb{R}^3$, $y \mapsto \rho_\varepsilon(x, y)$ is continuous. -/
@[fun_prop]
theorem sphereMollKernel_continuous_right (ε : ℝ) (x : Vec3) :
    Continuous (fun y : Vec3 ↦ sphereMollKernel ε x y) :=
  mollKernel_cont_right ε x

/-- Rotational invariance of the spherical mollifier mass: for every $x \in \mathbb{S}^2$,
$\int_{\mathbb{S}^2} \rho_\varepsilon(x, y)\,dv_0(y) = M(\varepsilon)$. -/
theorem integral_sphereMollKernel_eq_mass (ε : ℝ) {x : Vec3}
    (hx : x ∈ Metric.sphere (0 : Vec3) 1) :
    (∫ y : Metric.sphere (0 : Vec3) 1, sphereMollKernel ε x y.1 ∂sphereMeasure2) =
      sphereMollMass ε :=
  integral_mollKernel_eq_mollMass ε hx

/-- Quadratic lower bound on the spherical mollifier mass: there exists $c > 0$ such that
$c\,\varepsilon^2 \le M(\varepsilon)$ for all $\varepsilon \in (0, 1/2]$. -/
theorem sphereMollMass_ge :
    ∃ c > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) 1, c * ε ^ 2 ≤ sphereMollMass ε :=
  mollMass_ge

/-- Strict positivity of the spherical mollifier mass for every $\varepsilon > 0$. -/
theorem sphereMollMass_pos {ε : ℝ} (hε : 0 < ε) : 0 < sphereMollMass ε :=
  mollMass_pos hε

/-- For every integrable $f : \mathbb{S}^2 \to \mathbb{R}^3$, the spherical mollification
`sphereMollMap ε f` is $C^1$ on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem contDiffOn_sphereMollMap (ε : ℝ) {f : Vec3 → Vec3}
    (hf : Integrable (fun y : Metric.sphere (0 : Vec3) 1 ↦ f y.1) sphereMeasure2) :
    ContDiffOn ℝ 1 (sphereMollMap ε f) ({(0 : Vec3)}ᶜ : Set Vec3) :=
  contDiffOn_mollMap ε hf

/-- Pointwise Jensen inequality for spherical mollification on $\mathbb{S}^2$. -/
theorem norm_sq_sphereMollMap_le {ε : ℝ} (hε : 0 < ε) {f : Vec3 → Vec3}
    (hf : MemLp (fun y : Metric.sphere (0 : Vec3) 1 ↦ f y.1) 2 sphereMeasure2)
    {x : Vec3} (hx : x ∈ Metric.sphere (0 : Vec3) 1) :
    ‖sphereMollMap ε f x‖ ^ 2 ≤
      (sphereMollMass ε)⁻¹ *
        ∫ y : Metric.sphere (0 : Vec3) 1,
          sphereMollKernel ε x y.1 * ‖f y.1‖ ^ 2 ∂sphereMeasure2 :=
  norm_sq_mollMap_le hε hf hx

/-- Spherical mollification is an $L^2(\mathbb{S}^2)$ contraction. -/
theorem sphereMollMap_L2_contraction {ε : ℝ} (hε : 0 < ε) {f : Vec3 → Vec3}
    (hf : MemLp (fun y : Metric.sphere (0 : Vec3) 1 ↦ f y.1) 2 sphereMeasure2) :
    (∫ x : Metric.sphere (0 : Vec3) 1, ‖sphereMollMap ε f x.1‖ ^ 2 ∂sphereMeasure2) ≤
      ∫ y : Metric.sphere (0 : Vec3) 1, ‖f y.1‖ ^ 2 ∂sphereMeasure2 :=
  mollMap_L2_contraction hε hf

/-- Strong $L^2(\mathbb{S}^2)$ approximate identity for spherical mollification as
$\varepsilon \to 0^+$. -/
theorem sphereMollMap_tendsto_L2 {f : Vec3 → Vec3}
    (hf : MemLp (fun y : Metric.sphere (0 : Vec3) 1 ↦ f y.1) 2 sphereMeasure2) :
    Tendsto
      (fun ε ↦ ∫ x : Metric.sphere (0 : Vec3) 1,
        ‖sphereMollMap ε f x.1 - f x.1‖ ^ 2 ∂sphereMeasure2)
      (𝓝[>] 0) (𝓝 0) :=
  mollMap_tendsto_L2 hf

/-- Strong $L^2(\mathbb{S}^2)$ convergence of the classical tangential gradient of the spherical
mollification `sphereMollMap ε d` to the weak tangential gradient of $d \in H^1(\mathbb{S}^2)$. -/
theorem sphereVecGrad_sphereMollMap_tendsto_L2 {d : Vec3 → Vec3} (hd : MemSphereH1 d) (k : Fin 3) :
    Tendsto
      (fun ε ↦ ∫ x : Metric.sphere (0 : Vec3) 1,
        ‖sphereVecGrad k (sphereMollMap ε d) x.1 - weakSphereGrad d k x.1‖ ^ 2 ∂sphereMeasure2)
      (𝓝[>] 0) (𝓝 0) :=
  sphereVecGrad_mollMap_tendsto_L2 hd k

end PaperLib.EricksenLeslie
