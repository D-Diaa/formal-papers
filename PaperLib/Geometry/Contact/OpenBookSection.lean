module

public import PaperLib.Geometry.SymplecticContact.GirouxOpenBook
public import TauCeti.Geometry.Contact.Basic
import PaperLib.Geometry.Contact.DarbouxAtlas
import PaperLib.Geometry.Contact.OpenBookCollar
import PaperLib.Geometry.Contact.ReebRescale
import PaperLib.Geometry.Contact.UniformAtlas
import PaperLib.Geometry.Symplectic.Cohomology
import TauCeti.Geometry.Contact.Contactomorphism
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Symplectic.Manifold.Surface

/-!
# Open Book Decomposition from an Asymptotic Contact Section

This file completes the unconditional proof of Giroux's three-dimensional open book existence
theorem from the conformally Reeb-positive section constructed in `ReebRescale.lean` and
the radial binding collar constructed in `OpenBookCollar.lean`.

Given a closed connected cooriented contact three-manifold `(Y, α)` and a uniform strict symmetric
Darboux atlas `U`, `exists_conformal_reeb_positive_section` yields a smooth complex-valued map
`f : Y → ℂ` and a strictly positive smooth conformal factor `g : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯` such that
`β = g • α` is a contact form, `horizDet U f y > 0` on `{‖f y‖ < c₀}`, and `(π^* dθ)(R_β) > 0`
away from `f⁻¹(0)` for `π = pageProj f`.

## Main Results

* `PaperLib.Contact.exists_girouxCompatible_openBook_selfModelled`: constructs the compact
  boundaryless $C^\infty$ one-manifold binding `B = f⁻¹(0)` (modelled on `𝓡 1`), proves `Nonempty B`
  via the exactness obstruction for closed symplectic surfaces (`IsSymplectic.ne_mextDerivₗ`),
  verifies that `i_B^* β` is a contact one-form on `B`, attaches the oriented binding collar from
  `OpenBookCollar.lean`, and assembles `Contact.IsGirouxCompatible (𝓡 1) 𝓘(ℝ, E) β i_B π`.
* `PaperLib.Contact.giroux_exists_compatible_openBook_three_dim_direct`: transfers the result from
  the self-modelled copy `BoundarylessModel I Y` to any compact connected Hausdorff boundaryless
  $C^\infty$ contact three-manifold `(Y, α)` modelled on an arbitrary `ModelWithCorners ℝ E H`.

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414, Theorem 3.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  **109**, Cambridge University Press, 2008, Sections 4.4.2 and 7.3.
* J. B. Etnyre, *Lectures on open book decompositions and contact structures*, Clay Mathematics
  Proceedings **5**, 2006, pp. 103–141.
-/

public section

noncomputable section

open Filter Function Manifold Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.Contact

/-! ### 1. Nonemptiness of the Zero Locus via Symplectic Obstruction -/

section ZeroSetNonempty

private theorem complex_circle_im_zero_eq_pm {z₀ z : Circle}
    (him : (star (z₀ : ℂ) * (z : ℂ)).im = 0) :
    (z : ℂ) = (z₀ : ℂ) ∨ (z : ℂ) = -(z₀ : ℂ) := by
  set w : ℂ := star (z₀ : ℂ) * (z : ℂ)
  have hz₀_norm : ‖(z₀ : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z₀.2
  have hz_norm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_mul, norm_star, hz₀_norm, hz_norm, mul_one]
  have hre_sq : w.re ^ 2 = 1 := by
    have hsq := Complex.sq_norm w
    rw [hw_norm, one_pow, Complex.normSq_apply, him, mul_zero, add_zero] at hsq
    linarith
  have hz₀_mul : (z₀ : ℂ) * star (z₀ : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₀_norm]
    simp
  have hw_eq : (z : ℂ) = (z₀ : ℂ) * w := by
    dsimp only [w]
    rw [← mul_assoc, hz₀_mul, one_mul]
  rcases sq_eq_one_iff.mp hre_sq with hre1 | hre_neg1
  · left
    have hw1 : w = 1 := Complex.ext hre1 him
    rw [hw_eq, hw1, mul_one]
  · right
    have hwn1 : w = -1 := Complex.ext hre_neg1 (by simp [him])
    rw [hw_eq, hwn1, mul_neg, mul_one]

private theorem exists_zero_of_reeb_positive_section
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)
    {f : Y → ℂ} {g : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hg_pos : ∀ y : Y, 0 < g y)
    (hβ_contact : (SmoothForm.funSMulₗ g α).IsContactForm)
    (hReeb : ∀ y : Y, f y ≠ 0 →
      0 < circleAngularForm (pageProj f y)
        ![mfderiv 𝓘(ℝ, E) (𝓡 1) (pageProj f) y
          ((SmoothForm.funSMulₗ g α).reebVectorField y)]) :
    ∃ y : Y, f y = 0 := by
  by_contra hne
  push Not at hne
  set β := SmoothForm.funSMulₗ g α
  set π : Y → Circle := pageProj f
  have hπ : ContMDiff 𝓘(ℝ, E) (𝓡 1) ∞ π := by
    have hsub : {y : Y | f y ≠ 0} = Set.univ := Set.eq_univ_of_forall hne
    rw [← contMDiffOn_univ, ← hsub]
    exact contMDiffOn_pageProj hf
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  set z₀ : Circle := π y₀
  let L₀ : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star (z₀ : ℂ)))
  let g₁ : Y → ℝ := fun y ↦ L₀ (π y : ℂ)
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hcoe_cd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
    contMDiff_coe_sphere (m := ∞)
  have hg₁_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g₁ :=
    L₀.contDiff.contMDiff.comp (hcoe_cd.comp hπ)
  have hg₁_deriv : ∀ y : Y, g₁ y = 0 →
      ∃ s : ℝ, s ≠ 0 ∧ ∀ v : TangentSpace 𝓘(ℝ, E) y,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g₁ y v =
          s * circleAngularForm (π y) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π y v] := by
    intro y hy0
    have him : (star (z₀ : ℂ) * (π y : ℂ)).im = 0 := hy0
    have hpm := complex_circle_im_zero_eq_pm him
    have hcoe_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (π y) :=
      (hcoe_cd (π y)).mdifferentiableAt (by simp)
    have hπ_md : MDifferentiableAt 𝓘(ℝ, E) (𝓡 1) π y := (hπ y).mdifferentiableAt (by simp)
    have hL₀_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) (⇑L₀) (π y : ℂ) :=
      ((L₀.contDiff (n := ∞)).contMDiff (π y : ℂ)).mdifferentiableAt (by simp)
    let dw : TangentSpace 𝓘(ℝ, E) y → ℂ := fun v ↦
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (π y) (mfderiv 𝓘(ℝ, E) (𝓡 1) π y v)
    have hdg₁ : ∀ v : TangentSpace 𝓘(ℝ, E) y,
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g₁ y v : ℝ) = L₀ (dw v) := by
      intro v
      have h1 := congrArg (fun L ↦ L v) (mfderiv_comp y hL₀_md (hcoe_md.comp y hπ_md))
      have h2 := congrArg (fun L ↦ L v) (mfderiv_comp y hcoe_md hπ_md)
      have hL₀_d : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (⇑L₀) (π y : ℂ) = L₀ := by
        rw [mfderiv_eq_fderiv]; exact L₀.fderiv
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g₁ y v : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (⇑L₀) (π y : ℂ)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ((fun z : Circle ↦ (z : ℂ)) ∘ π) y v) at h1
      rw [hL₀_d, h2] at h1
      exact h1
    have hcircle_eq : ∀ v : TangentSpace 𝓘(ℝ, E) y,
        circleAngularForm (π y) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π y v] =
          (star (π y : ℂ) * dw v).im := by
      intro v
      rw [circleAngularForm_def, mpullback_apply]
      have hfin : (fun i : Fin 1 ↦
            mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (π y)
              (![mfderiv 𝓘(ℝ, E) (𝓡 1) π y v] i)) = ![dw v] := by
        ext i; fin_cases i; rfl
      rw [hfin, planeAngularForm_apply]
      simp only [Matrix.cons_val_zero, Complex.star_def, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    rcases hpm with hpos | hneg
    · refine ⟨1, one_ne_zero, fun v ↦ ?_⟩
      rw [one_mul, hdg₁ v, hcircle_eq v]
      change (star (z₀ : ℂ) * dw v).im = (star (π y : ℂ) * dw v).im
      rw [hpos]
    · refine ⟨-1, by norm_num, fun v ↦ ?_⟩
      rw [hdg₁ v, hcircle_eq v]
      change (star (z₀ : ℂ) * dw v).im = -1 * (star (π y : ℂ) * dw v).im
      simp only [hneg, star_neg, neg_mul, Complex.neg_im]
      ring
  have hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g₁ 0 := by
    rw [isRegularValue_iff]
    intro y hy0
    rw [isRegularPoint_iff]
    obtain ⟨s, hs0, hdg⟩ := hg₁_deriv y hy0
    have hr_pos : 0 < circleAngularForm (π y) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π y (β.reebVectorField y)] :=
      hReeb y (hne y)
    set dR : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g₁ y (β.reebVectorField y)
    have hdR_eq : dR =
        s * circleAngularForm (π y) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π y (β.reebVectorField y)] :=
      hdg (β.reebVectorField y)
    have hv_ne : dR ≠ 0 := by
      rw [hdR_eq]
      exact mul_ne_zero hs0 hr_pos.ne'
    intro t
    set tR : ℝ := t
    refine ⟨(tR / dR) • β.reebVectorField y, ?_⟩
    rw [map_smul]
    change (tR / dR) * dR = tR
    exact div_mul_cancel₀ tR hv_ne
  have hdim_F : Module.finrank ℝ E - Module.finrank ℝ ℝ = 2 := by
    rw [hdim, Module.finrank_self]
  let F := {y : Y // g₁ y = 0}
  let instChartF : ChartedSpace (Fin 2 → ℝ) F :=
    regularLevelChartedSpace (fun x _ ↦ (hg₁_cd x).of_le (by simp)) hreg hdim_F
  let _ := instChartF
  have instManF : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ F :=
    isManifold_regularLevel (by simp) (fun x _ ↦ hg₁_cd x) hreg hdim_F
  let _ := instManF
  have hι_emb : IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : F → Y) :=
    isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hg₁_cd x) hreg hdim_F
  have hι_cd : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : F → Y) := hι_emb.contMDiff
  have hF_closed : IsClosed {y : Y | g₁ y = 0} := isClosed_eq hg₁_cd.continuous continuous_const
  have instCompactF : CompactSpace F := isCompact_iff_compactSpace.mp hF_closed.isCompact
  have hF_ne : Nonempty F := by
    refine ⟨⟨y₀, ?_⟩⟩
    change (star (z₀ : ℂ) * (z₀ : ℂ)).im = 0
    have hz₀_norm : ‖(z₀ : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z₀.2
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₀_norm]
    simp
  let σ : SmoothForm 𝓘(ℝ, Fin 2 → ℝ) F ℝ 2 :=
    SmoothForm.mpullback (Subtype.val : F → Y) hι_cd (mextDerivₗ 𝓘(ℝ, E) 1 β)
  have hσ_symp : SmoothTwoForm.IsSymplectic σ := by
    have hfin2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    refine (SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two hfin2).mpr fun x ↦ ?_
    obtain ⟨s, hs0, hdg⟩ := hg₁_deriv x.1 x.2
    have hrange : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E) (Subtype.val : F → Y) x).range =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g₁ x.1).ker :=
      range_mfderiv_coe_regularLevel (fun y _ ↦ (hg₁_cd y).of_le (by simp)) hreg hdim_F x
    set r_pos : ℝ :=
      circleAngularForm (π x.1) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 (β.reebVectorField x.1)]
    have hr_pos : 0 < r_pos := hReeb x.1 (hne x.1)
    set c₁ : ℝ := circleAngularForm (π x.1) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 (chartX1 U x.1)] / r_pos
    set c₂ : ℝ := circleAngularForm (π x.1) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 (chartX2 U x.1)] / r_pos
    let w₁ : TangentSpace 𝓘(ℝ, E) x.1 := chartX1 U x.1 - c₁ • β.reebVectorField x.1
    let w₂ : TangentSpace 𝓘(ℝ, E) x.1 := chartX2 U x.1 - c₂ • β.reebVectorField x.1
    have hlin_ca : ∀ (a : ℝ) (u v : TangentSpace 𝓘(ℝ, E) x.1),
        circleAngularForm (π x.1) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 (u - a • v)] =
          circleAngularForm (π x.1) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 u] -
            a * circleAngularForm (π x.1) ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 v] := by
      intro a u v
      rw [map_sub, map_smul]
      have hsub : ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 u - a • mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 v] =
          Function.update ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 u] 0
            (mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 u - a • mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 v) := by
        ext i; fin_cases i; rfl
      rw [hsub, (circleAngularForm (π x.1)).map_update_sub,
        (circleAngularForm (π x.1)).map_update_smul, smul_eq_mul]
      have h1 : Function.update ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 u] 0
            (mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 u) = ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 u] := by
        ext i; fin_cases i; rfl
      have h2 : Function.update ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 u] 0
            (mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 v) = ![mfderiv 𝓘(ℝ, E) (𝓡 1) π x.1 v] := by
        ext i; fin_cases i; rfl
      rw [h1, h2]
    have hw₁_mem : w₁ ∈ (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E) (Subtype.val : F → Y) x).range := by
      rw [hrange, LinearMap.mem_ker]
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g₁ x.1 w₁ : ℝ) = 0
      rw [hdg w₁, hlin_ca]
      dsimp only [c₁]
      rw [div_mul_cancel₀ _ hr_pos.ne', sub_self, mul_zero]
      rfl
    have hw₂_mem : w₂ ∈ (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E) (Subtype.val : F → Y) x).range := by
      rw [hrange, LinearMap.mem_ker]
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g₁ x.1 w₂ : ℝ) = 0
      rw [hdg w₂, hlin_ca]
      dsimp only [c₂]
      rw [div_mul_cancel₀ _ hr_pos.ne', sub_self, mul_zero]
      rfl
    obtain ⟨u₁, hu₁⟩ := hw₁_mem
    obtain ⟨u₂, hu₂⟩ := hw₂_mem
    have hval : σ.1 x ![u₁, u₂] = g x.1 := by
      have hfin : (fun i : Fin 2 ↦
            mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E) (Subtype.val : F → Y) x (![u₁, u₂] i)) =
          ![w₁, w₂] := by
        ext i; fin_cases i
        · exact hu₁
        · exact hu₂
      have hbilin : ∀ u v : TangentSpace 𝓘(ℝ, E) x.1,
          mextDeriv β.1 x.1 ![u, v] = (mextDerivₗ 𝓘(ℝ, E) 1 β).bilinFormAt x.1 u v := fun u v ↦
        SmoothForm.mextDeriv_eq_bilinFormAt β x.1 u v
      have hpull : σ.1 x ![u₁, u₂] = mextDeriv β.1 x.1 ![w₁, w₂] := by
        dsimp only [σ]
        rw [SmoothForm.mpullback_apply, hfin]
        exact (SmoothBundleForm.eval₂_apply (mextDerivₗ 𝓘(ℝ, E) 1 β) x.1 w₁ w₂).symm.trans
          ((SmoothForm.bilinFormAt_apply (mextDerivₗ 𝓘(ℝ, E) 1 β) x.1 w₁ w₂).symm.trans
            (hbilin w₁ w₂).symm)
      rw [hpull]
      have hR_left : ∀ v : TangentSpace 𝓘(ℝ, E) x.1,
          (mextDerivₗ 𝓘(ℝ, E) 1 β).bilinFormAt x.1 (β.reebVectorField x.1) v = 0 := fun v ↦ by
        rw [← hbilin]
        exact hβ_contact.mextDeriv_reebVectorField_left x.1 v
      have hR_right : ∀ u : TangentSpace 𝓘(ℝ, E) x.1,
          (mextDerivₗ 𝓘(ℝ, E) 1 β).bilinFormAt x.1 u (β.reebVectorField x.1) = 0 := fun u ↦ by
        rw [← hbilin]
        exact hβ_contact.mextDeriv_reebVectorField_right x.1 u
      rw [hbilin]
      dsimp only [w₁, w₂]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hR_left, hR_right, mul_zero, sub_zero]
      rw [← hbilin, SmoothForm.coe_funSMulₗ g α,
        mextDeriv_fun_smul_apply ((g.contMDiff x.1).mdifferentiableAt (by simp))
          (α.mdifferentiableAt x.1),
        alpha_apply_chartX1 U x.1, alpha_apply_chartX2 U x.1,
        mextDeriv_alpha_chartX1_chartX2 U x.1]
      ring
    intro h0
    have hzero : σ.1 x ![u₁, u₂] = 0 := by rw [h0]; rfl
    linarith [hg_pos x.1]
  have hpull : σ = mextDerivₗ 𝓘(ℝ, Fin 2 → ℝ) 1 (SmoothForm.mpullback Subtype.val hι_cd β) :=
    (SmoothForm.mextDerivₗ_mpullback Subtype.val hι_cd 1 β).symm
  exact hσ_symp.ne_mextDerivₗ (n := 1) (by simp) (le_refl 1)
    (SmoothForm.mpullback Subtype.val hι_cd β) hpull

end ZeroSetNonempty

/-! ### 2. Open Book Decomposition on a Self-Modelled Contact Three-Manifold -/

section OpenBookSelfModelled

/-- A universe-preserving type copy used to install the `EuclideanSpace ℝ (Fin 1)` atlas (`𝓡 1`)
on the regular zero level `{y : Y // f y = 0}` without colliding with `regularLevelChartedSpace`. -/
private structure EuclideanBinding (α : Type*) where
  of ::
  val : α

private def euclideanBindingEquiv (α : Type*) : α ≃ EuclideanBinding α where
  toFun := EuclideanBinding.of
  invFun := EuclideanBinding.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- On a compact, connected, Hausdorff $C^\infty$ contact three-manifold `(Y, α)` modelled on the
vector space `𝓘(ℝ, E)`, there exist a compact boundaryless $C^\infty$ one-manifold `B` modelled on
`𝓡 1`, an open book `(i_B, π)`, and a strictly positive smooth conformal factor `g` such that
`SmoothForm.funSMulₗ g α` is Giroux-compatible with `(i_B, π)`. -/
theorem exists_girouxCompatible_openBook_selfModelled.{u₁, u₃}
    {E : Type u₁} {Y : Type u₃}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (hα : α.IsContactForm) :
    ∃ (B : Type u₃) (instTop : TopologicalSpace B),
      let _ := instTop
      ∃ (instT2 : T2Space B),
        let _ := instT2
        ∃ (instChart : ChartedSpace (EuclideanSpace ℝ (Fin 1)) B),
          let _ := instChart
          ∃ (instMan : IsManifold (𝓡 1) ∞ B),
            let _ := instMan
            ∃ (i_B : B → Y) (π : Y → Circle) (g : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯),
              (∀ y : Y, 0 < g y) ∧
                _root_.Contact.IsGirouxCompatible (𝓡 1) 𝓘(ℝ, E)
                  (SmoothForm.funSMulₗ g α) i_B π := by
  obtain ⟨U⟩ := exists_uniformContactAtlas hdim hα
  obtain ⟨c₀, f, g, hc₀, hf, hg_pos, hβ_contact, hΔ, hReeb⟩ :=
    exists_conformal_reeb_positive_section U hα
  set β := SmoothForm.funSMulₗ g α
  set π : Y → Circle := pageProj f
  -- Step 1: `0 : ℂ` is a regular value of `f`.
  have hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f 0 := by
    rw [isRegularValue_iff]
    intro y hy0
    rw [isRegularPoint_iff]
    have hΔ0 : horizDet U f y ≠ 0 := (hΔ y (by rw [hy0, norm_zero]; exact hc₀)).ne'
    intro w
    refine ⟨w.re • horizLift1 U f y + w.im • horizLift2 U f y, ?_⟩
    rw [map_add, map_smul, map_smul, mfderiv_horizLift1 U hf hΔ0, mfderiv_horizLift2 U hf hΔ0]
    change (w.re • (1 : ℂ) + w.im • Complex.I : ℂ) = (w : ℂ)
    simp only [Complex.real_smul, mul_one]
    exact Complex.re_add_im (w : ℂ)
  -- Step 2: Regular level `B₀ = f⁻¹(0)` modelled on `Fin 1 → ℝ`, transported to `𝓡 1` on `B`.
  have hdim_B : Module.finrank ℝ E - Module.finrank ℝ ℂ = 1 := by
    rw [hdim, Complex.finrank_real_complex]
  let B₀ := {y : Y // f y = 0}
  let instChartB₀ : ChartedSpace (Fin 1 → ℝ) B₀ :=
    regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hdim_B
  let _ := instChartB₀
  have instManB₀ : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ B₀ :=
    isManifold_regularLevel (by simp) (fun x _ ↦ hf x) hreg hdim_B
  let _ := instManB₀
  have hsub_emb : IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : B₀ → Y) :=
    isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hf x) hreg hdim_B
  -- Transport `B₀` to `B := EuclideanBinding B₀` with model `EuclideanSpace ℝ (Fin 1)`.
  let B : Type u₃ := EuclideanBinding B₀
  let eB : B₀ ≃ B := euclideanBindingEquiv B₀
  let instTopB : TopologicalSpace B := TopologicalSpace.coinduced eB inferInstance
  let _ := instTopB
  let hB : B₀ ≃ₜ B :=
    { toEquiv := eB
      continuous_toFun := continuous_coinduced_rng
      continuous_invFun := by
        rw [continuous_iff_coinduced_le]
        exact le_rfl }
  have instT2B : T2Space B := hB.symm.isEmbedding.t2Space
  let _ := instT2B
  let instChartB_fin : ChartedSpace (Fin 1 → ℝ) B := hB.symm.pullbackChartedSpace
  have instManB_fin : @IsManifold ℝ _ (Fin 1 → ℝ) _ _ (Fin 1 → ℝ) _ 𝓘(ℝ, Fin 1 → ℝ) ∞ B
      instTopB instChartB_fin :=
    hB.symm.pullback_isManifold 𝓘(ℝ, Fin 1 → ℝ) ∞
  let L : (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let Φ : (Fin 1 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℝ), 𝓡 1⟯ EuclideanSpace ℝ (Fin 1) := L.toDiffeomorph
  let instSing : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Fin 1 → ℝ) :=
    Φ.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let instChartB : ChartedSpace (EuclideanSpace ℝ (Fin 1)) B :=
    let _ := instChartB_fin
    let _ := instSing
    ChartedSpace.comp (EuclideanSpace ℝ (Fin 1)) (Fin 1 → ℝ) B
  have instManB : @IsManifold ℝ _ (EuclideanSpace ℝ (Fin 1)) _ _ (EuclideanSpace ℝ (Fin 1)) _
      (𝓡 1) ∞ B instTopB instChartB :=
    let _ := instChartB_fin
    let _ := instManB_fin
    Φ.isManifold_chartedSpaceComp B
  let _ := instChartB
  let _ := instManB
  have hchart_eq : ∀ p : B₀, ∀ᶠ q in 𝓝 p,
      chartAt (EuclideanSpace ℝ (Fin 1)) (hB p) (hB q) = L (chartAt (Fin 1 → ℝ) p q) := by
    intro p
    refine Filter.Eventually.of_forall fun q ↦ ?_
    change Φ.toHomeomorph.toOpenPartialHomeomorph
        ((@chartAt (Fin 1 → ℝ) _ B instTopB instChartB_fin (hB p)) (hB q)) =
      L (chartAt (Fin 1 → ℝ) p q)
    rw [Homeomorph.pullbackChartedSpace_chartAt]
    simp [Φ]
  let d : B₀ ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℝ), 𝓡 1⟯ B := hB.toDiffeomorphOfChartAt L hchart_eq ∞
  let i_B : B → Y := Subtype.val ∘ d.symm
  have hi_B_zero : ∀ b : B, f (i_B b) = 0 := fun b ↦ (d.symm b).2
  have hi_B_range : Set.range i_B = {y : Y | f y = 0} := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩; exact hi_B_zero b
    · intro hy; exact ⟨d ⟨y, hy⟩, by simp [i_B]⟩
  have hi_B_md : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ i_B := hsub_emb.contMDiff.comp d.symm.contMDiff
  have hi_B_inj_d : ∀ b : B, Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, E) i_B b) := by
    intro b
    rw [mfderiv_comp b ((hsub_emb.contMDiff (d.symm b)).mdifferentiableAt (by simp))
      ((d.symm.contMDiff b).mdifferentiableAt (by simp))]
    exact (hsub_emb.isImmersion.mfderiv_injective (by simp) (d.symm b)).comp
      (d.symm.isInvertible_mfderiv (by simp)).bijective.injective
  have hi_B_imm : IsImmersion (𝓡 1) 𝓘(ℝ, E) ∞ i_B := by
    refine TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun b ↦ ?_
    exact hi_B_md.contMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint
      isOpen_univ (mem_univ b) (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 1))
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)))
      (hi_B_inj_d b)
  have hi_B_emb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ i_B :=
    ⟨hi_B_imm, Topology.IsEmbedding.subtypeVal.comp d.symm.toHomeomorph.isEmbedding⟩
  have hi_B_range_mfderiv : ∀ b : B,
      (mfderiv (𝓡 1) 𝓘(ℝ, E) i_B b).range = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (i_B b)).ker := by
    intro b
    have hcomp := mfderiv_comp b ((hsub_emb.contMDiff (d.symm b)).mdifferentiableAt (by simp))
      ((d.symm.contMDiff b).mdifferentiableAt (by simp))
    have hsurj : Function.Surjective (mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) d.symm b) :=
      (d.symm.isInvertible_mfderiv (by simp)).bijective.surjective
    have hrg : (mfderiv (𝓡 1) 𝓘(ℝ, E) i_B b).range =
        (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) (Subtype.val : B₀ → Y) (d.symm b)).range := by
      ext v
      rw [LinearMap.mem_range, LinearMap.mem_range]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) d.symm b u, (congrArg (fun L ↦ L u) hcomp).symm⟩
      · rintro ⟨u₀, rfl⟩
        obtain ⟨u, rfl⟩ := hsurj u₀
        exact ⟨u, congrArg (fun L ↦ L u) hcomp⟩
    rw [hrg]
    exact range_mfderiv_coe_regularLevel (fun x _ ↦ (hf x).of_le (by simp)) hreg hdim_B (d.symm b)
  -- Step 3: Compactness, closedness, and nonemptiness of `B`.
  have hclosed_zero : IsClosed {y : Y | f y = 0} := isClosed_eq hf.continuous continuous_const
  have hclosed_range : IsClosed (Set.range i_B) := by rwa [hi_B_range]
  have instCompactB₀ : CompactSpace B₀ := isCompact_iff_compactSpace.mp hclosed_zero.isCompact
  have instCompactB : CompactSpace B := hB.compactSpace
  have instNonemptyB : Nonempty B := by
    obtain ⟨y, hy⟩ := exists_zero_of_reeb_positive_section hdim U hf hg_pos hβ_contact hReeb
    exact ⟨d ⟨y, hy⟩⟩
  have hdim_add : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 2 = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  -- Step 4: Smoothness and submersion property of `π = pageProj f` on `(Set.range i_B)ᶜ`.
  have hcompl : (Set.range i_B)ᶜ = {y : Y | f y ≠ 0} := by
    rw [hi_B_range]; rfl
  have hπ_cd : ContMDiffOn 𝓘(ℝ, E) (𝓡 1) ∞ π (Set.range i_B)ᶜ := by
    rw [hcompl]; exact contMDiffOn_pageProj hf
  have hπ_sub : ∀ y ∉ Set.range i_B, Surjective (mfderiv 𝓘(ℝ, E) (𝓡 1) π y) := by
    intro y hy
    have hy0 : f y ≠ 0 := by rwa [hi_B_range] at hy
    have hpos := hReeb y hy0
    set v₀ : TangentSpace (𝓡 1) (π y) := mfderiv 𝓘(ℝ, E) (𝓡 1) π y (β.reebVectorField y)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hzero : circleAngularForm (π y) ![v₀] = 0 := by
        rw [h0]; exact (circleAngularForm (π y)).map_coord_zero (0 : Fin 1) rfl
      linarith
    have hspan : Submodule.span ℝ ({v₀} : Set (TangentSpace (𝓡 1) (π y))) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have h1 : Module.finrank ℝ (TangentSpace (𝓡 1) (π y)) = 1 := by
        change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
        rw [finrank_euclideanSpace_fin]
      rw [h1, finrank_span_singleton hv₀_ne]
    intro w
    have hw : w ∈ Submodule.span ℝ ({v₀} : Set (TangentSpace (𝓡 1) (π y))) := by
      rw [hspan]; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨c • β.reebVectorField y, map_smul _ _ _⟩
  -- Step 5: Pullback `i_B^* β` is a contact one-form on the 1-manifold `B`.
  have hβ_pull_contact : (SmoothForm.mpullback i_B hi_B_md β).IsContactForm := by
    rw [SmoothForm.isContactForm_iff]
    intro b
    have hfin1 : Module.finrank ℝ (TangentSpace (𝓡 1) b) = 1 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
      rw [finrank_euclideanSpace_fin]
    have hnt : Nontrivial (TangentSpace (𝓡 1) b) := Module.nontrivial_of_finrank_eq_succ hfin1
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : TangentSpace (𝓡 1) b)
    have hpull_ne : (SmoothForm.mpullback i_B hi_B_md β).1 b ![u₀] ≠ 0 := by
      intro h0
      have hβ0 : β.1 (i_B b) ![mfderiv (𝓡 1) 𝓘(ℝ, E) i_B b u₀] = 0 := by
        have hfin : (fun i : Fin 1 ↦ mfderiv (𝓡 1) 𝓘(ℝ, E) i_B b (![u₀] i)) =
            ![mfderiv (𝓡 1) 𝓘(ℝ, E) i_B b u₀] := by ext i; fin_cases i; rfl
        rw [SmoothForm.mpullback_apply, hfin] at h0
        exact h0
      set v : TangentSpace 𝓘(ℝ, E) (i_B b) := mfderiv (𝓡 1) 𝓘(ℝ, E) i_B b u₀
      have hα0 : α.1 (i_B b) ![v] = 0 := by
        rw [SmoothForm.coe_funSMulₗ g α] at hβ0
        have hmul : g (i_B b) * α.1 (i_B b) ![v] = 0 := hβ0
        exact (mul_eq_zero.mp hmul).resolve_left (hg_pos (i_B b)).ne'
      have hker_f : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (i_B b) v = 0 := by
        have hv_mem : v ∈ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (i_B b)).ker := by
          rw [← hi_B_range_mfderiv b]
          exact ⟨u₀, rfl⟩
        exact hv_mem
      obtain ⟨a₁, a₂, hv_eq⟩ := mem_ker_alpha_eq_span_chartX1_chartX2 U (i_B b) hα0
      have hdf_eq : a₁ • dX1 U f (i_B b) + a₂ • dX2 U f (i_B b) = 0 := by
        have h := congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (i_B b)) hv_eq
        rw [hker_f, map_add, map_smul, map_smul,
          mfderiv_chartX1 U (hf (i_B b)), mfderiv_chartX2 U (hf (i_B b))] at h
        exact h.symm
      have hre : a₁ * (dX1 U f (i_B b)).re + a₂ * (dX2 U f (i_B b)).re = 0 := by
        have := congrArg Complex.re hdf_eq
        simpa [Complex.add_re, Complex.real_smul] using this
      have him : a₁ * (dX1 U f (i_B b)).im + a₂ * (dX2 U f (i_B b)).im = 0 := by
        have := congrArg Complex.im hdf_eq
        simpa [Complex.add_im, Complex.real_smul] using this
      have hΔb : horizDet U f (i_B b) ≠ 0 :=
        (hΔ (i_B b) (by rw [hi_B_zero b, norm_zero]; exact hc₀)).ne'
      have ha₁ : a₁ = 0 := by
        have hmul : horizDet U f (i_B b) * a₁ = 0 := by
          dsimp only [horizDet_def, cpxOmega_def]
          linear_combination (dX2 U f (i_B b)).im * hre - (dX2 U f (i_B b)).re * him
        exact (mul_eq_zero.mp hmul).resolve_left hΔb
      have ha₂ : a₂ = 0 := by
        have hmul : horizDet U f (i_B b) * a₂ = 0 := by
          dsimp only [horizDet_def, cpxOmega_def]
          linear_combination -(dX1 U f (i_B b)).im * hre + (dX1 U f (i_B b)).re * him
        exact (mul_eq_zero.mp hmul).resolve_left hΔb
      have hv0 : v = 0 := by rw [hv_eq, ha₁, ha₂, zero_smul, zero_smul, add_zero]
      exact hu₀ (hi_B_inj_d b (hv0.trans (map_zero _).symm))
    refine ⟨⟨u₀, hpull_ne⟩, fun u hu _ ↦ ?_⟩
    have hspan : Submodule.span ℝ ({u₀} : Set (TangentSpace (𝓡 1) b)) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [hfin1, finrank_span_singleton hu₀]
    have hu_mem : u ∈ Submodule.span ℝ ({u₀} : Set (TangentSpace (𝓡 1) b)) := by
      rw [hspan]; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_mem
    have hsm : ![c • u₀] = Function.update ![u₀] 0 (c • u₀) := by ext i; fin_cases i; rfl
    rw [hsm, ((SmoothForm.mpullback i_B hi_B_md β).1 b).map_update_smul, smul_eq_mul] at hu
    have h1 : Function.update ![u₀] 0 u₀ = ![u₀] := by ext i; fin_cases i; rfl
    rw [h1] at hu
    have hc : c = 0 := (mul_eq_zero.mp hu).resolve_right hpull_ne
    rw [hc, zero_smul]
  -- Step 6: Attach the radial binding collar and normal-disk positivity from `OpenBookCollar`.
  obtain ⟨r, ψ, hcollar, hpos_norm⟩ :=
    exists_openBookCollar_and_normal_pos U hc₀ hf hg_pos hΔ hi_B_emb hdim_add hi_B_zero
  -- Assemble all data for `Contact.IsGirouxCompatible`.
  refine ⟨B, instTopB, instT2B, instChartB, instManB, i_B, π, g, hg_pos, ?_⟩
  refine ⟨⟨hi_B_emb, instNonemptyB, instCompactB, hclosed_range, hdim_add, hπ_cd, hπ_sub,
      r, ψ, hcollar⟩, hβ_contact, ⟨hi_B_md, hβ_pull_contact⟩, ?_, r, ψ, hcollar, hpos_norm⟩
  intro y hy
  exact hReeb y (by rwa [hi_B_range] at hy)

end OpenBookSelfModelled

/-! ### 3. Boundaryless Transfer to General Model Spaces -/

section GirouxExistenceDirect

/-- **Direct unconditional proof of Giroux's three-dimensional open book existence theorem**
(E. Giroux, ICM 2002 Vol. II, pp. 405–414, Theorem 3): every compact, connected, Hausdorff,
boundaryless $C^\infty$ contact three-manifold `(Y, α)` admits a compact boundaryless $C^\infty$
one-manifold `B`, an open book decomposition `(i_B, π)` of `Y`, and a strictly positive smooth
conformal factor `g : C^∞⟮I, Y; ℝ⟯` such that `SmoothForm.funSMulₗ g α` is Giroux-compatible
with `(i_B, π)`. -/
theorem giroux_exists_compatible_openBook_three_dim_direct.{u₁, u₂, u₃}
    {E : Type u₁} {H : Type u₂} {Y : Type u₃}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    [BoundarylessManifold I Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) :
    ∃ (B : Type u₃) (instTop : TopologicalSpace B),
      let _ := instTop
      ∃ (instT2 : T2Space B),
        let _ := instT2
        ∃ (instChart : ChartedSpace (EuclideanSpace ℝ (Fin 1)) B),
          let _ := instChart
          ∃ (instMan : IsManifold (𝓡 1) ∞ B),
            let _ := instMan
            ∃ (i_B : B → Y) (π : Y → Circle) (g : C^∞⟮I, Y; ℝ⟯),
              (∀ y : Y, 0 < g y) ∧
                _root_.Contact.IsGirouxCompatible (𝓡 1) I (SmoothForm.funSMulₗ g α) i_B π := by
  let instChartY₀ : ChartedSpace E (BoundarylessModel I Y) :=
    BoundarylessModel.interiorChartedSpace I (M := Y)
  let _ := instChartY₀
  have instManY₀ : IsManifold 𝓘(ℝ, E) ∞ (BoundarylessModel I Y) :=
    BoundarylessModel.instIsManifoldInteriorChartedSpace I
  let _ := instManY₀
  let Φ : Y ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ BoundarylessModel I Y :=
    BoundarylessModel.interiorDiffeomorph I (M := Y) ∞
  have instCompactY₀ : CompactSpace (BoundarylessModel I Y) := Φ.toHomeomorph.compactSpace
  have instT2Y₀ : T2Space (BoundarylessModel I Y) := Φ.symm.toHomeomorph.isEmbedding.t2Space
  have instConnY₀ : ConnectedSpace (BoundarylessModel I Y) :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  let α₀ : SmoothForm 𝓘(ℝ, E) (BoundarylessModel I Y) ℝ 1 :=
    SmoothForm.mpullback Φ.symm Φ.symm.contMDiff α
  have hα₀ : α₀.IsContactForm := (Φ.symm.isContactForm_mpullback_iff α).mpr hα
  obtain ⟨B, instTop, instT2, instChart, instMan, i_B₀, π₀, g₀, hg₀_pos, hgi₀⟩ :=
    exists_girouxCompatible_openBook_selfModelled hdim hα₀
  let _ := instTop
  let _ := instT2
  let _ := instChart
  let _ := instMan
  let g : C^∞⟮I, Y; ℝ⟯ := ⟨fun y ↦ g₀ (Φ y), g₀.contMDiff.comp Φ.contMDiff⟩
  have hg_pos : ∀ y : Y, 0 < g y := fun y ↦ hg₀_pos (Φ y)
  have hstrict : Φ.symm.IsStrictContactomorphism
      (SmoothForm.funSMulₗ g₀ α₀) (SmoothForm.funSMulₗ g α) := by
    rw [Diffeomorph.isStrictContactomorphism_def]
    ext y₀ v
    simp only [SmoothForm.mpullback_apply, SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hΦ : g (Φ.symm y₀) = g₀ y₀ := by
      change g₀ (Φ (Φ.symm y₀)) = g₀ y₀
      rw [Φ.apply_symm_apply]
    rw [hΦ]
    dsimp only [α₀]
    rw [SmoothForm.mpullback_apply]
  have hgi := isGirouxCompatible_of_strictContactomorphism_boundaryless hgi₀ hstrict
  exact ⟨B, instTop, instT2, instChart, instMan, Φ.symm ∘ i_B₀, π₀ ∘ Φ.symm.symm, g, hg_pos, hgi⟩

end GirouxExistenceDirect

end PaperLib.Contact
