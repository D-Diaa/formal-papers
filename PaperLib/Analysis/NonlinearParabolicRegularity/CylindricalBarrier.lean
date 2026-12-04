module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothBoundaryBarrier

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Cylindrical Interface Barriers for Ancient Parabolic Comparison

Construction (under standard Lean axioms) of spatial barriers on an infinite smooth cylinder `D(Ω) =
ℝ × Ω` that
simultaneously dominate axial infinity (`|x₁ - a| → ∞`), satisfy a strictly negative inward normal
derivative on the lateral boundary `Γ(Ω) \ Γ_a(Ω)`, produce a strict one-sided axial derivative
jump along an interior interface `{x₁ = a}`, and blow up logarithmically at the codimension-2
corner ring `Γ_a(Ω) = Γ(Ω) ∩ {x₁ = a}` while maintaining a uniform elliptic drift bound
`Λ h + L_k h > 0` on `D(Ω) \ {x₁ = a}`.

## Main declarations

* `TauCeti.PDE.exists_drift_bound_of_hasLocalizedCylDrift`: uniform norm bound on
  `closure (cylDomain Ω)` for any localized `C¹` cylindrical drift on a smooth bounded domain.
* `TauCeti.PDE.exists_cylInterfaceBarrier`: unified cylindrical interface-corner barrier
  `(h, q, Λ)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open scoped ContDiff

section CylindricalLiftCalculus

variable {n : ℕ}

private def axialCLM (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj ⟨0, hn⟩

private def crossCLM (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
    (cylSplitEquiv hn).toContinuousLinearMap

private lemma axialCLM_apply (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    axialCLM hn x = axialCoord x := by
  simp [axialCLM, axialCoord_of_pos hn]

private lemma crossCLM_apply (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    crossCLM hn x = cylCrossProj x := by
  simp [crossCLM]

private lemma norm_single_one (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

private lemma axialCLM_single (hn : 0 < n) (i : Fin n) :
    axialCLM hn (EuclideanSpace.single i (1 : ℝ)) = if i = ⟨0, hn⟩ then 1 else 0 := by
  rw [axialCLM_apply, axialCoord_of_pos hn]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp
  · simp [hi, Ne.symm hi]

private lemma crossCLM_single_zero (hn : 0 < n) :
    crossCLM hn (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = 0 := by
  rw [crossCLM_apply]
  ext j
  rw [cylCrossProj_apply hn]
  have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [hne]

private lemma crossCLM_single_succ (hn : 0 < n) (j : Fin (n - 1)) :
    crossCLM hn (EuclideanSpace.single (⟨j.1 + 1, by omega⟩ : Fin n) (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
  rw [crossCLM_apply]
  ext k
  rw [cylCrossProj_apply hn]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hne : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦
      hkj (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hkj, hne]

private lemma fderiv_fderiv_comp_clm {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (g : G →L[ℝ] E) {x : G}
    (hf : ContDiffAt ℝ 2 f (g x)) (v w : G) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x v w = fderiv ℝ (fderiv ℝ f) (g x) (g v) (g w) := by
  have hf_ev : ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hfd_ev : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun z ↦ (fderiv ℝ f (g z)).comp g := by
    filter_upwards [g.continuous.continuousAt.preimage_mem_nhds hf_ev] with z hz
    exact (hz.hasFDerivAt.comp z g.hasFDerivAt).fderiv
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) (g x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let compR : (E →L[ℝ] ℝ) →L[ℝ] (G →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ G E ℝ).flip g
  have h2 : HasFDerivAt (fun z ↦ (fderiv ℝ f (g z)).comp g)
      (compR.comp ((fderiv ℝ (fderiv ℝ f) (g x)).comp g)) x :=
    (compR.hasFDerivAt.comp (g x) hf'.hasFDerivAt).comp x g.hasFDerivAt
  rw [hfd_ev.fderiv_eq, h2.fderiv]
  rfl

private lemma contDiffAt_comp_cylCrossProj (hn : 0 < n)
    {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {k : WithTop ℕ∞}
    (hρ : ContDiffAt ℝ k ρ (cylCrossProj x)) :
    ContDiffAt ℝ k (fun z ↦ ρ (cylCrossProj z)) x := by
  have heq : (fun z ↦ ρ (cylCrossProj z)) = ρ ∘ crossCLM hn :=
    funext fun z ↦ by simp [crossCLM_apply]
  have hρ' : ContDiffAt ℝ k ρ (crossCLM hn x) := by rwa [crossCLM_apply]
  rw [heq]
  exact hρ'.comp x (crossCLM hn).contDiff.contDiffAt

private lemma gradient_comp_cylCrossProj (hn : 0 < n)
    {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ : DifferentiableAt ℝ ρ (cylCrossProj x)) :
    gradient (fun z ↦ ρ (cylCrossProj z)) x = cylLiftNormal (gradient ρ (cylCrossProj x)) := by
  have heq : (fun z ↦ ρ (cylCrossProj z)) = ρ ∘ crossCLM hn :=
    funext fun z ↦ by simp [crossCLM_apply]
  have hρ' : HasFDerivAt ρ (fderiv ℝ ρ (cylCrossProj x)) (crossCLM hn x) := by
    rw [crossCLM_apply]; exact hρ.hasFDerivAt
  have hfd : HasFDerivAt (fun z ↦ ρ (cylCrossProj z))
      ((fderiv ℝ ρ (cylCrossProj x)).comp (crossCLM hn)) x := by
    rw [heq]
    exact hρ'.comp x (crossCLM hn).hasFDerivAt
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, ContinuousLinearMap.comp_apply,
    crossCLM_apply, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
  change inner ℝ (gradient ρ (cylCrossProj x)) (cylCrossProj v) =
    inner ℝ (cylLiftNormal (gradient ρ (cylCrossProj x))) v
  conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn v, cylLiftNormal_def]
  rw [inner_cylCoordInsert hn, zero_mul, add_zero]

private lemma laplacian_comp_cylCrossProj (hn : 0 < n)
    {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ContDiffAt ℝ 2 ρ (cylCrossProj x)) :
    Laplacian.laplacian (fun z ↦ ρ (cylCrossProj z)) x =
      Laplacian.laplacian ρ (cylCrossProj x) := by
  have heq : (fun z ↦ ρ (cylCrossProj z)) = ρ ∘ crossCLM hn :=
    funext fun z ↦ by simp [crossCLM_apply]
  rw [← sum_diag_hessianMatrix_eq_laplacian, ← sum_diag_hessianMatrix_eq_laplacian, heq]
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  have h0 : e 0 = ⟨0, hn⟩ := Fin.ext rfl
  have hs : ∀ j : Fin (n - 1), e j.succ = ⟨j.1 + 1, by omega⟩ := fun _ ↦ Fin.ext rfl
  have hρ' : ContDiffAt ℝ 2 ρ (crossCLM hn x) := by rwa [crossCLM_apply]
  have hhead : hessianMatrix (ρ ∘ crossCLM hn) x (e 0) (e 0) = 0 := by
    rw [hessianMatrix_apply, h0, fderiv_fderiv_comp_clm (crossCLM hn) hρ',
      crossCLM_single_zero hn, map_zero]
  rw [hhead, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessianMatrix_apply, hessianMatrix_apply, hs j, fderiv_fderiv_comp_clm (crossCLM hn) hρ',
    crossCLM_single_succ hn j, crossCLM_apply]

private lemma contDiffAt_comp_axialCoord (hn : 0 < n) {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {k : WithTop ℕ∞} (hg : ContDiffAt ℝ k g (axialCoord x)) :
    ContDiffAt ℝ k (fun z ↦ g (axialCoord z)) x := by
  have heq : (fun z ↦ g (axialCoord z)) = g ∘ axialCLM hn :=
    funext fun z ↦ by simp [axialCLM_apply]
  have hg' : ContDiffAt ℝ k g (axialCLM hn x) := by rwa [axialCLM_apply]
  rw [heq]
  exact hg'.comp x (axialCLM hn).contDiff.contDiffAt

private lemma gradient_comp_axialCoord (hn : 0 < n) {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (axialCoord x)) :
    gradient (fun z ↦ g (axialCoord z)) x =
      deriv g (axialCoord x) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  have heq : (fun z ↦ g (axialCoord z)) = g ∘ axialCLM hn :=
    funext fun z ↦ by simp [axialCLM_apply]
  have hg' : HasDerivAt g (deriv g (axialCoord x)) (axialCLM hn x) := by
    rw [axialCLM_apply]; exact hg.hasDerivAt
  have hfd : HasFDerivAt (fun z ↦ g (axialCoord z))
      (deriv g (axialCoord x) • axialCLM hn) x := by
    rw [heq]
    exact hg'.comp_hasFDerivAt x (axialCLM hn).hasFDerivAt
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, smul_apply, smul_eq_mul,
    axialCLM_apply, inner_smul_left, EuclideanSpace.inner_single_left]
  simp [axialCoord_of_pos hn]

private lemma toSpanSingleton_eq_smul_id (c : ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ c = c • ContinuousLinearMap.id ℝ ℝ := by
  ext; simp

private lemma laplacian_comp_axialCoord (hn : 0 < n) {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g (axialCoord x)) :
    Laplacian.laplacian (fun z ↦ g (axialCoord z)) x = deriv (deriv g) (axialCoord x) := by
  have heq : (fun z ↦ g (axialCoord z)) = g ∘ axialCLM hn :=
    funext fun z ↦ by simp [axialCLM_apply]
  rw [← sum_diag_hessianMatrix_eq_laplacian, heq]
  have hg' : ContDiffAt ℝ 2 g (axialCLM hn x) := by rwa [axialCLM_apply]
  have hterm : ∀ i : Fin n, hessianMatrix (g ∘ axialCLM hn) x i i =
      if i = ⟨0, hn⟩ then deriv (deriv g) (axialCoord x) else 0 := fun i ↦ by
    rw [hessianMatrix_apply, fderiv_fderiv_comp_clm (axialCLM hn) hg', axialCLM_single hn i]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp only [↓reduceIte, axialCLM_apply]
      have hfd_g : fderiv ℝ g =ᶠ[𝓝 (axialCoord x)]
          fun s ↦ deriv g s • ContinuousLinearMap.id ℝ ℝ := by
        filter_upwards [(hg.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp)]
          with s hs
        rw [hs.hasDerivAt.hasFDerivAt.fderiv, toSpanSingleton_eq_smul_id]
      have hgd : DifferentiableAt ℝ (deriv g) (axialCoord x) :=
        (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have h1 : HasFDerivAt (deriv g)
          (deriv (deriv g) (axialCoord x) • ContinuousLinearMap.id ℝ ℝ) (axialCoord x) := by
        simpa [toSpanSingleton_eq_smul_id] using hgd.hasDerivAt.hasFDerivAt
      have h2 := h1.smul_const (ContinuousLinearMap.id ℝ ℝ)
      rw [hfd_g.fderiv_eq, h2.fderiv]
      simp
    · simp [hi]
  simp_rw [hterm]
  simp

private lemma inner_single_zero_cylLiftNormal (hn : 0 < n)
    (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    inner ℝ (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) (cylLiftNormal ν') = 0 := by
  rw [EuclideanSpace.inner_single_left]
  have h0 : (cylLiftNormal ν') ⟨0, hn⟩ = 0 := by
    rw [← axialCoord_of_pos hn, axialCoord_cylLiftNormal]
  simp [h0]

private lemma inner_cylLiftNormal_right (hn : 0 < n)
    (w : EuclideanSpace ℝ (Fin (n - 1))) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (cylLiftNormal w) v = inner ℝ w (cylCrossProj v) := by
  conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn v, cylLiftNormal_def]
  rw [inner_cylCoordInsert hn, zero_mul, add_zero]

end CylindricalLiftCalculus

section DriftBound

variable {n : ℕ}

/-- For `n > 0` and a smooth bounded cross-section `Ω`, any localized `C¹` cylindrical drift field
`k` is uniformly bounded in norm on the entire closed cylinder `closure (cylDomain Ω)`. -/
theorem exists_drift_bound_of_hasLocalizedCylDrift (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k := by
  obtain ⟨hx₀_pos, hk_c1, hk_supp⟩ := hasLocalizedCylDrift_iff.mp hk
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    (cylSplitEquiv hn).symm '' (closure Ω ×ˢ Icc (-x₀) 0)
  have hK_compact : IsCompact K :=
    (hΩ.isCompact_closure.prod isCompact_Icc).image (cylSplitEquiv hn).symm.continuous
  obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn hk_c1.continuous.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun x hx ↦ ?_⟩
  by_cases hax : axialCoord x < -x₀ ∨ 0 < axialCoord x
  · rw [hk_supp x hx hax, norm_zero]
    exact le_max_right B 0
  · push Not at hax
    have hx_clΩ : cylCrossProj x ∈ closure Ω := by
      rwa [closure_cylDomain hn] at hx
    have hxK : x ∈ K := by
      refine ⟨(cylCrossProj x, axialCoord x), ⟨hx_clΩ, hax.1, hax.2⟩, ?_⟩
      simp [cylCoordInsert_cylCrossProj_axialCoord hn]
    exact (hB x hxK).trans (le_max_left B 0)

end DriftBound

section BarrierHelpers

variable {n : ℕ}

private def cornerPotential (A z : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log z - A * Real.sqrt z

private def cylBarrierQ (ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (axialCoord x - a) ^ 2 + (ρ (cylCrossProj x)) ^ 2

private def cylBarrierH (ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a A C₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (axialCoord x - a) ^ 2 + C₀ + Real.exp (-|axialCoord x - a|) - ρ (cylCrossProj x) +
    cornerPotential A (cylBarrierQ ρ a x)

private lemma contDiffAt_cornerPotential {A z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 2 (cornerPotential A) z :=
  (contDiffAt_const.mul (Real.contDiffAt_log.mpr hz.ne')).sub
    (contDiffAt_const.mul (Real.contDiffAt_sqrt hz.ne'))

private lemma hasDerivAt_cornerPotential {A z : ℝ} (hz : 0 < z) :
    HasDerivAt (cornerPotential A) (-(1 / (2 * z)) - A / (2 * Real.sqrt z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log t) (-(1 / 2 : ℝ) * z⁻¹) z :=
    (Real.hasDerivAt_log hz.ne').const_mul (-(1 / 2 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ A * Real.sqrt t) (A * (1 / (2 * Real.sqrt z))) z :=
    (Real.hasDerivAt_sqrt hz.ne').const_mul A
  refine (h1.fun_sub h2).congr_deriv ?_
  field_simp [hz.ne', (Real.sqrt_pos.mpr hz).ne']

private lemma deriv_deriv_cornerPotential {A z : ℝ} (hz : 0 < z) :
    deriv (deriv (cornerPotential A)) z = 1 / (2 * z ^ 2) + A / (4 * z * Real.sqrt z) := by
  have hev : deriv (cornerPotential A) =ᶠ[𝓝 z]
      fun t : ℝ ↦ -(1 / (2 * t)) - A / (2 * Real.sqrt t) := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    exact (hasDerivAt_cornerPotential ht).deriv
  have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * t))) (1 / (2 * z ^ 2)) z := by
    have hi : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz.ne'
    have hm : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t⁻¹) (-(1 / 2 : ℝ) * -(z ^ 2)⁻¹) z :=
      hi.const_mul (-(1 / 2 : ℝ))
    have hfun : (fun t : ℝ ↦ -(1 / (2 * t))) = fun t : ℝ ↦ -(1 / 2 : ℝ) * t⁻¹ := by
      ext t; ring
    rw [hfun]
    refine hm.congr_deriv ?_
    field_simp [hz.ne']
  have h2 : HasDerivAt (fun t : ℝ ↦ A / (2 * Real.sqrt t))
      (-(A / (4 * z * Real.sqrt z))) z := by
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt z)) z := Real.hasDerivAt_sqrt hz.ne'
    have hr_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
    have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t)⁻¹)
        (-(1 / (2 * Real.sqrt z)) / (Real.sqrt z) ^ 2) z := hsq.inv hr_pos.ne'
    have hm := hinv.const_mul (A / 2)
    have hfun : (fun t : ℝ ↦ A / (2 * Real.sqrt t)) = fun t : ℝ ↦ (A / 2) * (Real.sqrt t)⁻¹ := by
      ext t; ring
    rw [hfun]
    refine hm.congr_deriv ?_
    rw [Real.sq_sqrt hz.le]
    field_simp [hz.ne', hr_pos.ne']
    ring
  have hsub : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * t)) - A / (2 * Real.sqrt t))
      (1 / (2 * z ^ 2) + A / (4 * z * Real.sqrt z)) z := by
    simpa [sub_neg_eq_add] using h1.fun_sub h2
  rw [hev.deriv_eq, hsub.deriv]

private lemma exp_abs_axial_calc (hn : 0 < n) (a : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hne : axialCoord x ≠ a) :
    ContDiffAt ℝ 2 (fun z ↦ Real.exp (-|axialCoord z - a|)) x ∧
    ‖gradient (fun z ↦ Real.exp (-|axialCoord z - a|)) x‖ ≤ 1 ∧
    (∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      inner ℝ (gradient (fun z ↦ Real.exp (-|axialCoord z - a|)) x) (cylLiftNormal ν') = 0) ∧
    Laplacian.laplacian (fun z ↦ Real.exp (-|axialCoord z - a|)) x ≤ 1 := by
  have hs_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ axialCoord z - a) x :=
    contDiffAt_comp_axialCoord hn (contDiffAt_id.sub contDiffAt_const)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs_neg : axialCoord x - a < 0 := sub_neg.mpr hlt
    let g : ℝ → ℝ := fun t ↦ Real.exp (t - a)
    have hev : (fun z ↦ Real.exp (-|axialCoord z - a|)) =ᶠ[𝓝 x] fun z ↦ g (axialCoord z) := by
      filter_upwards [hs_cd.continuousAt.eventually (gt_mem_nhds hs_neg)] with z hz
      simp [g, abs_of_neg hz]
    have hg_cd : ContDiff ℝ ∞ g := Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)
    have hg_cyl_cd : ContDiffAt ℝ 2 (fun z ↦ g (axialCoord z)) x :=
      contDiffAt_comp_axialCoord hn (hg_cd.of_le (by simp)).contDiffAt
    have hcd : ContDiffAt ℝ 2 (fun z ↦ Real.exp (-|axialCoord z - a|)) x :=
      hg_cyl_cd.congr_of_eventuallyEq hev
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (t - a)) t := fun t ↦ by
      simpa using ((hasDerivAt_id t).sub_const a).exp
    have hgrad_eq : gradient (fun z ↦ Real.exp (-|axialCoord z - a|)) x =
        Real.exp (axialCoord x - a) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
      rw [gradient, hev.fderiv_eq]
      change gradient (fun z ↦ g (axialCoord z)) x = _
      rw [gradient_comp_axialCoord hn (hg_deriv _).differentiableAt, (hg_deriv _).deriv]
    have hexp_le1 : Real.exp (axialCoord x - a) ≤ 1 := Real.exp_le_one_iff.mpr hs_neg.le
    have hlap_eq : Laplacian.laplacian (fun z ↦ Real.exp (-|axialCoord z - a|)) x =
        Real.exp (axialCoord x - a) := by
      rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
        laplacian_comp_axialCoord hn (hg_cd.of_le (by simp)).contDiffAt]
      have hd_eq : deriv g = g := funext fun t ↦ (hg_deriv t).deriv
      rw [hd_eq, (hg_deriv _).deriv]
    refine ⟨hcd, ?_, ?_, by rw [hlap_eq]; exact hexp_le1⟩
    · rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        norm_single_one, mul_one]
      exact hexp_le1
    · intro ν'
      rw [hgrad_eq, inner_smul_left, inner_single_zero_cylLiftNormal hn, mul_zero]
  · have hs_pos : 0 < axialCoord x - a := sub_pos.mpr hgt
    let g : ℝ → ℝ := fun t ↦ Real.exp (a - t)
    have hev : (fun z ↦ Real.exp (-|axialCoord z - a|)) =ᶠ[𝓝 x] fun z ↦ g (axialCoord z) := by
      filter_upwards [hs_cd.continuousAt.eventually (lt_mem_nhds hs_pos)] with z hz
      simp [g, abs_of_pos hz]
    have hg_cd : ContDiff ℝ ∞ g := Real.contDiff_exp.comp (contDiff_const.sub contDiff_id)
    have hg_cyl_cd : ContDiffAt ℝ 2 (fun z ↦ g (axialCoord z)) x :=
      contDiffAt_comp_axialCoord hn (hg_cd.of_le (by simp)).contDiffAt
    have hcd : ContDiffAt ℝ 2 (fun z ↦ Real.exp (-|axialCoord z - a|)) x :=
      hg_cyl_cd.congr_of_eventuallyEq hev
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (-Real.exp (a - t)) t := fun t ↦ by
      simpa using ((hasDerivAt_id t).sub_const a).neg.exp
    have hgrad_eq : gradient (fun z ↦ Real.exp (-|axialCoord z - a|)) x =
        (-Real.exp (a - axialCoord x)) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
      rw [gradient, hev.fderiv_eq]
      change gradient (fun z ↦ g (axialCoord z)) x = _
      rw [gradient_comp_axialCoord hn (hg_deriv _).differentiableAt, (hg_deriv _).deriv]
    have hexp_le1 : Real.exp (a - axialCoord x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlap_eq : Laplacian.laplacian (fun z ↦ Real.exp (-|axialCoord z - a|)) x =
        Real.exp (a - axialCoord x) := by
      rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
        laplacian_comp_axialCoord hn (hg_cd.of_le (by simp)).contDiffAt]
      have hd_eq : deriv g = fun t ↦ -g t := funext fun t ↦ (hg_deriv t).deriv
      rw [hd_eq]
      have hd2 : HasDerivAt (fun t ↦ -g t) (Real.exp (a - axialCoord x)) (axialCoord x) := by
        simpa using (hg_deriv (axialCoord x)).fun_neg
      exact hd2.deriv
    refine ⟨hcd, ?_, ?_, by rw [hlap_eq]; exact hexp_le1⟩
    · rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _),
        norm_single_one, mul_one]
      exact hexp_le1
    · intro ν'
      rw [hgrad_eq, inner_smul_left, inner_single_zero_cylLiftNormal hn, mul_zero]

private lemma gradient_axial_sq (hn : 0 < n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z ↦ (axialCoord z - a) ^ 2) x =
      (2 * (axialCoord x - a)) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (axialCoord x - a)) (axialCoord x) := by
    simpa using ((hasDerivAt_id (axialCoord x)).sub_const a).fun_pow 2
  have := gradient_comp_axialCoord hn (g := fun t ↦ (t - a) ^ 2) (x := x) h1.differentiableAt
  rwa [h1.deriv] at this

private lemma laplacian_axial_sq (hn : 0 < n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun z ↦ (axialCoord z - a) ^ 2) x = 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (t - a)) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).sub_const a).fun_pow 2
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * (s - a)) 2 t := fun t ↦ by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul 2
  have hderiv : deriv (fun s : ℝ ↦ (s - a) ^ 2) = fun t ↦ 2 * (t - a) :=
    funext fun t ↦ (hd t).deriv
  have hderiv2 : deriv (fun s : ℝ ↦ 2 * (s - a)) = fun _ ↦ (2 : ℝ) :=
    funext fun t ↦ (hd2 t).deriv
  have hc : ContDiff ℝ 2 (fun s : ℝ ↦ (s - a) ^ 2) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
    rw [hderiv, contDiff_one_iff_deriv]
    exact ⟨fun t ↦ (hd2 t).differentiableAt, by rw [hderiv2]; exact continuous_const⟩
  rw [laplacian_comp_axialCoord hn hc.contDiffAt, hderiv, hderiv2]

private lemma gradient_cylBarrierQ (hn : 0 < n) {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (a : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hρ : ContDiffAt ℝ 2 ρ (cylCrossProj x)) :
    gradient (cylBarrierQ ρ a) x =
      cylCoordInsert ((2 * ρ (cylCrossProj x)) • gradient ρ (cylCrossProj x))
        (2 * (axialCoord x - a)) := by
  have hs_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ axialCoord z - a) x :=
    contDiffAt_comp_axialCoord hn (contDiffAt_id.sub contDiffAt_const)
  have hρ_cyl_cd : ContDiffAt ℝ 2 (fun z ↦ ρ (cylCrossProj z)) x :=
    contDiffAt_comp_cylCrossProj hn hρ
  have h1 : DifferentiableAt ℝ (fun z ↦ (axialCoord z - a) ^ 2) x :=
    (hs_cd.pow 2).differentiableAt (by decide)
  have h2 : DifferentiableAt ℝ (fun z ↦ (ρ (cylCrossProj z)) ^ 2) x :=
    (hρ_cyl_cd.pow 2).differentiableAt (by decide)
  have hgrad_ρ2 : gradient (fun z ↦ (ρ (cylCrossProj z)) ^ 2) x =
      (2 * ρ (cylCrossProj x)) • cylLiftNormal (gradient ρ (cylCrossProj x)) := by
    have hρ_diff : DifferentiableAt ℝ (fun z ↦ ρ (cylCrossProj z)) x :=
      hρ_cyl_cd.differentiableAt (by decide)
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ρ (cylCrossProj x)) (ρ (cylCrossProj x)) := by
      simpa using (hasDerivAt_id (ρ (cylCrossProj x))).fun_pow 2
    have hfd : HasFDerivAt (fun z ↦ (ρ (cylCrossProj z)) ^ 2)
        ((2 * ρ (cylCrossProj x)) • fderiv ℝ (fun z ↦ ρ (cylCrossProj z)) x) x := by
      simpa [Function.comp_def] using hsq.comp_hasFDerivAt x hρ_diff.hasFDerivAt
    have hg : gradient (fun z ↦ ρ (cylCrossProj z)) x =
        cylLiftNormal (gradient ρ (cylCrossProj x)) :=
      gradient_comp_cylCrossProj hn (hρ.differentiableAt (by decide))
    apply ext_inner_right ℝ; intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, smul_apply, smul_eq_mul,
      ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
    change (2 * ρ (cylCrossProj x)) * inner ℝ (gradient (fun z ↦ ρ (cylCrossProj z)) x) v = _
    rw [hg, inner_smul_left, RCLike.conj_to_real]
  have hfd : HasFDerivAt (cylBarrierQ ρ a)
      (fderiv ℝ (fun z ↦ (axialCoord z - a) ^ 2) x +
        fderiv ℝ (fun z ↦ (ρ (cylCrossProj z)) ^ 2) x) x :=
    h1.hasFDerivAt.fun_add h2.hasFDerivAt
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, add_apply,
    ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ),
    ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
  change inner ℝ (gradient (fun z ↦ (axialCoord z - a) ^ 2) x) v +
    inner ℝ (gradient (fun z ↦ (ρ (cylCrossProj z)) ^ 2) x) v = _
  rw [gradient_axial_sq hn a x, hgrad_ρ2, inner_smul_left, inner_smul_left,
    EuclideanSpace.inner_single_left, ← axialCoord_of_pos hn, inner_cylLiftNormal_right hn]
  conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn v]
  rw [inner_cylCoordInsert hn, inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring

private lemma laplacian_cylBarrierQ (hn : 0 < n) {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (a : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hρ : ContDiffAt ℝ 2 ρ (cylCrossProj x)) :
    Laplacian.laplacian (cylBarrierQ ρ a) x =
      2 + 2 * ‖gradient ρ (cylCrossProj x)‖ ^ 2 +
        2 * ρ (cylCrossProj x) * Laplacian.laplacian ρ (cylCrossProj x) := by
  have hs_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ axialCoord z - a) x :=
    contDiffAt_comp_axialCoord hn (contDiffAt_id.sub contDiffAt_const)
  have hρ_cyl_cd : ContDiffAt ℝ 2 (fun z ↦ ρ (cylCrossProj z)) x :=
    contDiffAt_comp_cylCrossProj hn hρ
  have hq_add : Laplacian.laplacian (cylBarrierQ ρ a) x =
      Laplacian.laplacian (fun z ↦ (axialCoord z - a) ^ 2) x +
        Laplacian.laplacian (fun z ↦ (ρ (cylCrossProj z)) ^ 2) x :=
    (hs_cd.pow 2).laplacian_add (hρ_cyl_cd.pow 2)
  have hρ2_lap : Laplacian.laplacian (fun z ↦ (ρ (cylCrossProj z)) ^ 2) x =
      2 * ‖gradient ρ (cylCrossProj x)‖ ^ 2 +
        2 * ρ (cylCrossProj x) * Laplacian.laplacian ρ (cylCrossProj x) := by
    have hsq_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) (ρ (cylCrossProj x)) := by fun_prop
    have hcomp := ContDiffAt.laplacian_comp (q := fun z ↦ ρ (cylCrossProj z)) hsq_cd hρ_cyl_cd
    have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := funext fun t ↦ by
      simp
    have hd2 : deriv (fun t : ℝ ↦ 2 * t) (ρ (cylCrossProj x)) = 2 := by
      simp
    have hgn : ‖gradient (fun z ↦ ρ (cylCrossProj z)) x‖ = ‖gradient ρ (cylCrossProj x)‖ := by
      rw [gradient_comp_cylCrossProj hn (hρ.differentiableAt (by decide)),
        norm_cylLiftNormal hn]
    have hlp : Laplacian.laplacian (fun z ↦ ρ (cylCrossProj z)) x =
        Laplacian.laplacian ρ (cylCrossProj x) := laplacian_comp_cylCrossProj hn hρ
    change Laplacian.laplacian ((fun t : ℝ ↦ t ^ 2) ∘ fun z ↦ ρ (cylCrossProj z)) x = _
    rw [hcomp, hd1, hd2, hgn, hlp]
  rw [hq_add, laplacian_axial_sq hn a x, hρ2_lap]
  ring

private lemma gradient_cornerPotential_comp_Q (hn : 0 < n)
    {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a A : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ContDiffAt ℝ 2 ρ (cylCrossProj x)) (hq_pos : 0 < cylBarrierQ ρ a x) :
    gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x =
      deriv (cornerPotential A) (cylBarrierQ ρ a x) • gradient (cylBarrierQ ρ a) x := by
  have hs_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ axialCoord z - a) x :=
    contDiffAt_comp_axialCoord hn (contDiffAt_id.sub contDiffAt_const)
  have hq_cd : ContDiffAt ℝ 2 (cylBarrierQ ρ a) x :=
    (hs_cd.pow 2).add ((contDiffAt_comp_cylCrossProj hn hρ).pow 2)
  have hFd : DifferentiableAt ℝ (cornerPotential A) (cylBarrierQ ρ a x) :=
    (hasDerivAt_cornerPotential hq_pos).differentiableAt
  have hfd : HasFDerivAt (fun z ↦ cornerPotential A (cylBarrierQ ρ a z))
      (deriv (cornerPotential A) (cylBarrierQ ρ a x) • fderiv ℝ (cylBarrierQ ρ a) x) x :=
    hFd.hasDerivAt.comp_hasFDerivAt x (hq_cd.differentiableAt (by decide)).hasFDerivAt
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, smul_apply, smul_eq_mul,
    ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
  change deriv (cornerPotential A) (cylBarrierQ ρ a x) * inner ℝ (gradient (cylBarrierQ ρ a) x) v =
    inner ℝ (deriv (cornerPotential A) (cylBarrierQ ρ a x) • gradient (cylBarrierQ ρ a) x) v
  rw [inner_smul_left, RCLike.conj_to_real]

private lemma cylBarrier_coercive {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a A R_ρ : ℝ}
    (hA_nonneg : 0 ≤ A) {x : EuclideanSpace ℝ (Fin n)}
    (hp_nonneg : 0 ≤ ρ (cylCrossProj x)) (hp_le : ρ (cylCrossProj x) ≤ R_ρ)
    (hq_pos : 0 < cylBarrierQ ρ a x) :
    (1 / 2 : ℝ) * (axialCoord x - a) ^ 2 + 1 ≤
      cylBarrierH ρ a A ((A + 2) * R_ρ + (A + 1) ^ 2 / 2 + 1) x := by
  set u := axialCoord x - a
  set p := ρ (cylCrossProj x)
  set r := Real.sqrt (cylBarrierQ ρ a x)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr_sq : r ^ 2 = u ^ 2 + p ^ 2 := Real.sq_sqrt hq_pos.le
  have hlog_eq : -(1 / 2 : ℝ) * Real.log (cylBarrierQ ρ a x) = -Real.log r := by
    rw [show cylBarrierQ ρ a x = r ^ 2 from (Real.sq_sqrt hq_pos.le).symm, Real.log_pow]
    ring
  have hlog_ge : -r ≤ -Real.log r := by
    have := Real.log_le_sub_one_of_pos hr_pos
    linarith
  have hr_le : r ≤ |u| + p := by
    have hsq_le : r ^ 2 ≤ (|u| + p) ^ 2 := by
      rw [hr_sq]
      have : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith [abs_nonneg u, hp_nonneg]
    nlinarith [hr_pos, abs_nonneg u, hp_nonneg]
  have hquad : (A + 1) * |u| ≤ (1 / 2 : ℝ) * u ^ 2 + (A + 1) ^ 2 / 2 := by
    have : 0 ≤ (|u| - (A + 1)) ^ 2 := sq_nonneg _
    have habs : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith
  have hexp_pos : 0 < Real.exp (-|u|) := Real.exp_pos _
  dsimp [cylBarrierH, cornerPotential]
  rw [hlog_eq]
  nlinarith [hlog_ge, hr_le, hquad, hp_le, hexp_pos, hA_nonneg]

private lemma cylBarrier_Fq_bound (hn : 0 < n) {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a C₁ M_ρ C₂ r₁ M_k : ℝ} (hC₁_nonneg : 0 ≤ C₁) (hM_ρ_ge : 1 ≤ M_ρ)
    (hC₂_nonneg : 0 ≤ C₂) (hr₁_pos : 0 < r₁) (hM_k_nonneg : 0 ≤ M_k)
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ContDiffAt ℝ 2 ρ (cylCrossProj x)) (hq_pos : 0 < cylBarrierQ ρ a x)
    (hp_nonneg : 0 ≤ ρ (cylCrossProj x))
    (hC₁_err : |1 - ‖gradient ρ (cylCrossProj x)‖ ^ 2| ≤ C₁ * ρ (cylCrossProj x))
    (hM_ρ_le : ‖gradient ρ (cylCrossProj x)‖ ≤ M_ρ)
    (hC₂_le : |Laplacian.laplacian ρ (cylCrossProj x)| ≤ C₂)
    (hr₁ : ρ (cylCrossProj x) ≤ r₁ → (1 / 2 : ℝ) ≤ ‖gradient ρ (cylCrossProj x)‖)
    (hM_k_le : ‖k x‖ ≤ M_k) :
    let A := 4 * (C₁ + C₂ + M_k * M_ρ)
    Laplacian.laplacian (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x -
      inner ℝ (k x) (gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x) ≤
      (C₁ + C₂ + M_k * M_ρ) / r₁ + A * (C₂ + M_k * M_ρ) := by
  intro A
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  set u := axialCoord x - a
  set p := ρ (cylCrossProj x)
  set g := ‖gradient ρ (cylCrossProj x)‖
  set l := Laplacian.laplacian ρ (cylCrossProj x)
  set r := Real.sqrt (cylBarrierQ ρ a x)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr_sq : r ^ 2 = cylBarrierQ ρ a x := Real.sq_sqrt hq_pos.le
  have hq_def : cylBarrierQ ρ a x = u ^ 2 + p ^ 2 := rfl
  have hp_le_r : p ≤ r := by
    have : p ^ 2 ≤ r ^ 2 := by rw [hr_sq, hq_def]; nlinarith [sq_nonneg u]
    nlinarith [hp_nonneg, hr_pos]
  have hg_nonneg : 0 ≤ g := norm_nonneg _
  have hgrad_q_sq : ‖gradient (cylBarrierQ ρ a) x‖ ^ 2 = 4 * (u ^ 2 + p ^ 2 * g ^ 2) := by
    rw [gradient_cylBarrierQ hn a hρ, norm_cylCoordInsert_sq hn, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos two_pos, abs_of_nonneg hp_nonneg]
    ring
  have hq_cd : ContDiffAt ℝ 2 (cylBarrierQ ρ a) x :=
    ((contDiffAt_comp_axialCoord hn (contDiffAt_id.sub contDiffAt_const)).pow 2).add
      ((contDiffAt_comp_cylCrossProj hn hρ).pow 2)
  have hlap_Fq : Laplacian.laplacian (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x =
      (u ^ 2 - p ^ 2) * (1 - g ^ 2) / (cylBarrierQ ρ a x) ^ 2 - (p * l) / cylBarrierQ ρ a x -
        A * (u ^ 2 * g ^ 2 + p ^ 2) / (cylBarrierQ ρ a x * r) - A * (p * l) / r := by
    have hcomp := (contDiffAt_cornerPotential (A := A) hq_pos).laplacian_comp hq_cd
    change Laplacian.laplacian (cornerPotential A ∘ cylBarrierQ ρ a) x = _
    rw [hcomp, (hasDerivAt_cornerPotential hq_pos).deriv, deriv_deriv_cornerPotential hq_pos,
      hgrad_q_sq, laplacian_cylBarrierQ hn a hρ]
    change (1 / (2 * cylBarrierQ ρ a x ^ 2) + A / (4 * cylBarrierQ ρ a x * r)) *
        (4 * (u ^ 2 + p ^ 2 * g ^ 2)) +
      (-(1 / (2 * cylBarrierQ ρ a x)) - A / (2 * r)) * (2 + 2 * g ^ 2 + 2 * p * l) = _
    field_simp [hq_pos.ne', hr_pos.ne']
    rw [hq_def]
    ring
  have ht1 : (u ^ 2 - p ^ 2) * (1 - g ^ 2) / (cylBarrierQ ρ a x) ^ 2 ≤ C₁ / r := by
    have hnum : |(u ^ 2 - p ^ 2) * (1 - g ^ 2)| ≤ cylBarrierQ ρ a x * (C₁ * p) := by
      rw [abs_mul]
      have habs1 : |u ^ 2 - p ^ 2| ≤ cylBarrierQ ρ a x := by
        rw [hq_def, abs_le]; constructor <;> nlinarith only [sq_nonneg u, sq_nonneg p]
      exact mul_le_mul habs1 hC₁_err (abs_nonneg _) hq_pos.le
    have hle1 : (u ^ 2 - p ^ 2) * (1 - g ^ 2) / (cylBarrierQ ρ a x) ^ 2 ≤
        C₁ * p / cylBarrierQ ρ a x := by
      have h1 : (u ^ 2 - p ^ 2) * (1 - g ^ 2) ≤ cylBarrierQ ρ a x * (C₁ * p) :=
        (le_abs_self _).trans hnum
      rw [div_le_div_iff₀ (sq_pos_of_pos hq_pos) hq_pos]
      nlinarith only [h1, hq_pos]
    have hle2 : C₁ * p / cylBarrierQ ρ a x ≤ C₁ / r := by
      rw [← hr_sq, div_le_div_iff₀ (sq_pos_of_pos hr_pos) hr_pos, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le_r hC₁_nonneg) hr_pos.le
    exact hle1.trans hle2
  have hpl_le : -(p * l) ≤ r * C₂ := by
    have hpl : |p * l| ≤ r * C₂ := by
      rw [abs_mul, abs_of_nonneg hp_nonneg]
      exact mul_le_mul hp_le_r hC₂_le (abs_nonneg _) hr_pos.le
    linarith only [neg_abs_le (p * l), hpl]
  have ht2 : -(p * l) / cylBarrierQ ρ a x ≤ C₂ / r := by
    rw [← hr_sq, div_le_div_iff₀ (sq_pos_of_pos hr_pos) hr_pos]
    nlinarith only [hr_pos, hpl_le]
  have ht4 : -(A * (p * l) / r) ≤ A * C₂ := by
    rw [← neg_div, div_le_iff₀ hr_pos]
    nlinarith only [hA_nonneg, hpl_le]
  have hdrift_Fq : -inner ℝ (k x)
      (gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x) ≤
      M_k * M_ρ / r + A * (M_k * M_ρ) := by
    have h1 := neg_le_abs (inner ℝ (k x)
      (gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x))
    have h2 := abs_real_inner_le_norm (k x)
      (gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x)
    have hgn_q : ‖gradient (cylBarrierQ ρ a) x‖ ≤ 2 * M_ρ * r := by
      have hsq : ‖gradient (cylBarrierQ ρ a) x‖ ^ 2 ≤ (2 * M_ρ * r) ^ 2 := by
        rw [hgrad_q_sq, mul_pow, mul_pow, hr_sq, hq_def]
        have h1M : 1 ≤ M_ρ ^ 2 := by nlinarith only [hM_ρ_ge]
        have hgM : g ^ 2 ≤ M_ρ ^ 2 := by nlinarith only [hg_nonneg, hM_ρ_le]
        have huM : u ^ 2 ≤ M_ρ ^ 2 * u ^ 2 := by nlinarith only [h1M, sq_nonneg u]
        have hpM : p ^ 2 * g ^ 2 ≤ M_ρ ^ 2 * p ^ 2 := by nlinarith only [hgM, sq_nonneg p]
        linarith only [huM, hpM]
      have hpos : 0 ≤ 2 * M_ρ * r := by positivity
      nlinarith only [hsq, norm_nonneg (gradient (cylBarrierQ ρ a) x), hpos]
    have hdF_abs : |deriv (cornerPotential A) (cylBarrierQ ρ a x)| =
        1 / (2 * cylBarrierQ ρ a x) + A / (2 * r) := by
      rw [(hasDerivAt_cornerPotential hq_pos).deriv]
      have hneg : -(1 / (2 * cylBarrierQ ρ a x)) - A / (2 * r) ≤ 0 := by
        have h1 : 0 ≤ 1 / (2 * cylBarrierQ ρ a x) := by positivity
        have h2 : 0 ≤ A / (2 * r) := by positivity
        linarith only [h1, h2]
      rw [abs_of_nonpos hneg]; ring
    have hgn_Fq : ‖gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x‖ ≤
        M_ρ / r + A * M_ρ := by
      rw [gradient_cornerPotential_comp_Q hn hρ hq_pos, norm_smul, Real.norm_eq_abs, hdF_abs]
      have hle := mul_le_mul_of_nonneg_left hgn_q
        (by positivity : 0 ≤ 1 / (2 * cylBarrierQ ρ a x) + A / (2 * r))
      have heq : (1 / (2 * cylBarrierQ ρ a x) + A / (2 * r)) * (2 * M_ρ * r) =
          M_ρ / r + A * M_ρ := by
        rw [← hr_sq]; field_simp [hr_pos.ne']
      linarith only [hle, heq]
    have hprod : ‖k x‖ * ‖gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x‖ ≤
        M_k * (M_ρ / r + A * M_ρ) :=
      mul_le_mul hM_k_le hgn_Fq (norm_nonneg _) hM_k_nonneg
    have heq2 : M_k * (M_ρ / r + A * M_ρ) = M_k * M_ρ / r + A * (M_k * M_ρ) := by ring
    linarith only [h1, h2, hprod, heq2]
  have hcomb : Laplacian.laplacian (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x -
      inner ℝ (k x) (gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x) ≤
      (C₁ + C₂ + M_k * M_ρ) / r - A * (u ^ 2 * g ^ 2 + p ^ 2) / (cylBarrierQ ρ a x * r) +
        A * (C₂ + M_k * M_ρ) := by
    rw [hlap_Fq]
    rw [neg_div] at ht2
    have hadd_div : (C₁ + C₂ + M_k * M_ρ) / r = C₁ / r + C₂ / r + M_k * M_ρ / r := by ring
    have hmul_A : A * (C₂ + M_k * M_ρ) = A * C₂ + A * (M_k * M_ρ) := by ring
    linarith only [ht1, ht2, ht4, hdrift_Fq, hadd_div, hmul_A]
  by_cases hr_le1 : r ≤ r₁
  · have hg_ge : (1 / 2 : ℝ) ≤ g := hr₁ (hp_le_r.trans hr_le1)
    have hnum_ge : cylBarrierQ ρ a x / 4 ≤ u ^ 2 * g ^ 2 + p ^ 2 := by
      rw [hq_def]
      have hg2 : (1 / 4 : ℝ) ≤ g ^ 2 := by nlinarith only [hg_ge]
      nlinarith only [hg2, sq_nonneg u, sq_nonneg p]
    have hterm_ge : 1 / (4 * r) ≤ (u ^ 2 * g ^ 2 + p ^ 2) / (cylBarrierQ ρ a x * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hnum_ge, hr_pos, hq_pos]
    have hcancel : (C₁ + C₂ + M_k * M_ρ) / r -
        A * (u ^ 2 * g ^ 2 + p ^ 2) / (cylBarrierQ ρ a x * r) ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left hterm_ge hA_nonneg
      have h2 : A * (1 / (4 * r)) = (C₁ + C₂ + M_k * M_ρ) / r := by dsimp [A]; ring
      have h3 : A * ((u ^ 2 * g ^ 2 + p ^ 2) / (cylBarrierQ ρ a x * r)) =
          A * (u ^ 2 * g ^ 2 + p ^ 2) / (cylBarrierQ ρ a x * r) := by ring
      linarith only [h1, h2, h3]
    have hpos_r1 : 0 ≤ (C₁ + C₂ + M_k * M_ρ) / r₁ := by positivity
    linarith only [hcomb, hcancel, hpos_r1]
  · push Not at hr_le1
    have hdiv_le : (C₁ + C₂ + M_k * M_ρ) / r ≤ (C₁ + C₂ + M_k * M_ρ) / r₁ :=
      div_le_div_of_nonneg_left (by positivity) hr₁_pos hr_le1.le
    have hneg_term : 0 ≤ A * (u ^ 2 * g ^ 2 + p ^ 2) / (cylBarrierQ ρ a x * r) := by positivity
    linarith only [hcomb, hdiv_le, hneg_term]

private lemma cylBarrier_split_grad_lap (hn : 0 < n)
    {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a A C₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ContDiffAt ℝ 2 ρ (cylCrossProj x)) (hne : axialCoord x ≠ a) :
    ContDiffAt ℝ 2 (cylBarrierH ρ a A C₀) x ∧
    Laplacian.laplacian (cylBarrierH ρ a A C₀) x =
      2 + Laplacian.laplacian (fun z ↦ Real.exp (-|axialCoord z - a|)) x -
        Laplacian.laplacian ρ (cylCrossProj x) +
        Laplacian.laplacian (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x ∧
    gradient (cylBarrierH ρ a A C₀) x =
      gradient (fun z ↦ (axialCoord z - a) ^ 2) x +
        gradient (fun z ↦ Real.exp (-|axialCoord z - a|)) x -
        cylLiftNormal (gradient ρ (cylCrossProj x)) +
        gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x := by
  have hq_pos : 0 < cylBarrierQ ρ a x := by
    have hs_ne : axialCoord x - a ≠ 0 := sub_ne_zero.mpr hne
    dsimp [cylBarrierQ]; positivity
  have hs_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ axialCoord z - a) x :=
    contDiffAt_comp_axialCoord hn (contDiffAt_id.sub contDiffAt_const)
  have h1_cd : ContDiffAt ℝ 2 (fun z ↦ (axialCoord z - a) ^ 2) x := hs_cd.pow 2
  have h2_cd : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) ↦ C₀) x := contDiffAt_const
  have h3_cd : ContDiffAt ℝ 2 (fun z ↦ Real.exp (-|axialCoord z - a|)) x :=
    (exp_abs_axial_calc hn a hne).1
  have h4_cd : ContDiffAt ℝ 2 (fun z ↦ ρ (cylCrossProj z)) x :=
    contDiffAt_comp_cylCrossProj hn hρ
  have hq_cd : ContDiffAt ℝ 2 (cylBarrierQ ρ a) x := h1_cd.add (h4_cd.pow 2)
  have h5_cd : ContDiffAt ℝ 2 (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x :=
    (contDiffAt_cornerPotential hq_pos).comp x hq_cd
  have hh_cd : ContDiffAt ℝ 2 (cylBarrierH ρ a A C₀) x :=
    (((h1_cd.add h2_cd).add h3_cd).sub h4_cd).add h5_cd
  refine ⟨hh_cd, ?_, ?_⟩
  · have ha1 := (((h1_cd.add h2_cd).add h3_cd).sub h4_cd).laplacian_add h5_cd
    have ha2 := ((h1_cd.add h2_cd).add h3_cd).laplacian_sub h4_cd
    have ha3 := (h1_cd.add h2_cd).laplacian_add h3_cd
    have ha4 := h1_cd.laplacian_add h2_cd
    have hlap_h : Laplacian.laplacian (cylBarrierH ρ a A C₀) x =
        Laplacian.laplacian (fun z ↦ (axialCoord z - a) ^ 2) x +
          Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ C₀) x +
          Laplacian.laplacian (fun z ↦ Real.exp (-|axialCoord z - a|)) x -
          Laplacian.laplacian (fun z ↦ ρ (cylCrossProj z)) x +
          Laplacian.laplacian (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x := by
      change Laplacian.laplacian
        ((fun z : EuclideanSpace ℝ (Fin n) ↦
            (axialCoord z - a) ^ 2 + C₀ + Real.exp (-|axialCoord z - a|) - ρ (cylCrossProj z)) +
          fun z : EuclideanSpace ℝ (Fin n) ↦ cornerPotential A (cylBarrierQ ρ a z)) x = _
      rw [ha1]
      change Laplacian.laplacian
        ((fun z : EuclideanSpace ℝ (Fin n) ↦
            (axialCoord z - a) ^ 2 + C₀ + Real.exp (-|axialCoord z - a|)) -
          fun z : EuclideanSpace ℝ (Fin n) ↦ ρ (cylCrossProj z)) x + _ = _
      rw [ha2]
      change Laplacian.laplacian
        ((fun z : EuclideanSpace ℝ (Fin n) ↦ (axialCoord z - a) ^ 2 + C₀) +
          fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-|axialCoord z - a|)) x - _ + _ = _
      rw [ha3]
      change Laplacian.laplacian
        ((fun z : EuclideanSpace ℝ (Fin n) ↦ (axialCoord z - a) ^ 2) +
          fun _ : EuclideanSpace ℝ (Fin n) ↦ C₀) x + _ - _ + _ = _
      rw [ha4]
    rw [hlap_h, laplacian_axial_sq hn a x, InnerProductSpace.laplacian_const, Pi.zero_apply,
      add_zero, laplacian_comp_cylCrossProj hn hρ]
  · have hd1 := h1_cd.differentiableAt (by decide)
    have hd3 := h3_cd.differentiableAt (by decide)
    have hd4 := h4_cd.differentiableAt (by decide)
    have hd5 := h5_cd.differentiableAt (by decide)
    have hfd : HasFDerivAt (cylBarrierH ρ a A C₀)
        (fderiv ℝ (fun z ↦ (axialCoord z - a) ^ 2) x +
          fderiv ℝ (fun z ↦ Real.exp (-|axialCoord z - a|)) x -
          fderiv ℝ (fun z ↦ ρ (cylCrossProj z)) x +
          fderiv ℝ (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x) x :=
      (((hd1.hasFDerivAt.add_const C₀).fun_add hd3.hasFDerivAt).fun_sub
        hd4.hasFDerivAt).fun_add hd5.hasFDerivAt
    apply ext_inner_right ℝ; intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv]
    simp only [add_apply, sub_apply, inner_add_left, inner_sub_left]
    simp only [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
    rw [← gradient_comp_cylCrossProj hn (hρ.differentiableAt (by decide))]
    rfl

private lemma cylBarrier_interface_derivs (hn : 0 < n)
    {ρ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a A C₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hax : axialCoord x = a) (hρ_pos : 0 < ρ (cylCrossProj x)) :
    HasDerivWithinAt (fun s : ℝ ↦ cylBarrierH ρ a A C₀ (x + cylCoordInsert 0 s)) 1 (Iic 0) 0 ∧
    HasDerivWithinAt (fun s : ℝ ↦ cylBarrierH ρ a A C₀ (x + cylCoordInsert 0 s))
      (-1) (Ici 0) 0 := by
  have hshift_ax : ∀ s : ℝ, axialCoord (x + cylCoordInsert 0 s) - a = s := fun s ↦ by
    simp [axialCoord_add, axialCoord_cylCoordInsert hn, hax]
  have hshift_cross : ∀ s : ℝ, ρ (cylCrossProj (x + cylCoordInsert 0 s)) =
      ρ (cylCrossProj x) := fun s ↦ by
    simp [cylCrossProj_add, cylCrossProj_cylCoordInsert hn]
  have hfun_eq : (fun s : ℝ ↦ cylBarrierH ρ a A C₀ (x + cylCoordInsert 0 s)) =
      fun s : ℝ ↦ (s ^ 2 + C₀ - ρ (cylCrossProj x) +
        cornerPotential A (s ^ 2 + (ρ (cylCrossProj x)) ^ 2)) + Real.exp (-|s|) := by
    ext s
    simp only [cylBarrierH, cylBarrierQ, hshift_ax s, hshift_cross s]
    ring
  rw [hfun_eq]
  have hsmooth_part : HasDerivAt
      (fun s : ℝ ↦ s ^ 2 + C₀ - ρ (cylCrossProj x) +
        cornerPotential A (s ^ 2 + (ρ (cylCrossProj x)) ^ 2)) 0 0 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
    have hq_line : HasDerivAt (fun s : ℝ ↦ s ^ 2 + (ρ (cylCrossProj x)) ^ 2) 0 0 :=
      hsq.add_const _
    have hFq_line : HasDerivAt (fun s : ℝ ↦ cornerPotential A (s ^ 2 + (ρ (cylCrossProj x)) ^ 2))
        0 0 := by
      have h0_pos : 0 < (0 : ℝ) ^ 2 + (ρ (cylCrossProj x)) ^ 2 := by positivity
      simpa [Function.comp_def] using (hasDerivAt_cornerPotential (A := A) h0_pos).comp 0 hq_line
    simpa using ((hsq.add_const C₀).sub_const (ρ (cylCrossProj x))).fun_add hFq_line
  constructor
  · have hexp_left : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-|s|)) 1 (Iic 0) 0 := by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp s) 1 (Iic 0) 0 := by
        simpa using (Real.hasDerivAt_exp (0 : ℝ)).hasDerivWithinAt
      exact h1.congr (fun s hs ↦ by simp [abs_of_nonpos hs]) (by simp)
    simpa using hsmooth_part.hasDerivWithinAt.fun_add hexp_left
  · have hexp_right : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-|s|)) (-1) (Ici 0) 0 := by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-1) (Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).hasDerivWithinAt
      exact h1.congr (fun s hs ↦ by simp [abs_of_nonneg hs]) (by simp)
    simpa using hsmooth_part.hasDerivWithinAt.fun_add hexp_right

end BarrierHelpers

section BarrierConstruction

variable {n : ℕ}

/-- **Unified cylindrical interface-corner barrier**: for any smooth bounded cross-section
`Ω ⊆ ℝⁿ⁻¹` (`n ≥ 2`), localized `C¹` drift `k`, and interface location `a : ℝ`, there exist a
continuous corner-distance function `q ≥ 0` on `closure (cylDomain Ω)` vanishing precisely on the
codimension-2 corner ring `Γ_a(Ω) = Γ(Ω) ∩ {x₁ = a}`, a continuous barrier `h` on
`{x ∈ closure (cylDomain Ω) | 0 < q x}`, and a rate `Λ > 0` such that:
1. `h` is coercive axially (`½(x₁ - a)² + 1 ≤ h`) and blows up to `+∞` as `q → 0⁺`;
2. `h` is `C²` on `D(Ω) \ {x₁ = a}` with `0 < Λ h + L_k h`;
3. `h` is `C¹` on `Γ(Ω) \ Γ_a(Ω)` with inward normal derivative `⟪∇h, cylLiftNormal ν'⟫ = -1`;
4. along `{x₁ = a} ∩ D(Ω)`, `s ↦ h(x + s e₁)` has left derivative `+1` on `Iic 0` and right
   derivative `-1` on `Ici 0`. -/
theorem exists_cylInterfaceBarrier (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) (a : ℝ) :
    ∃ (h q : EuclideanSpace ℝ (Fin n) → ℝ) (Λ : ℝ),
      0 < Λ ∧
      ContinuousOn q (closure (cylDomain Ω)) ∧
      (∀ x ∈ closure (cylDomain Ω), 0 ≤ q x) ∧
      (∀ x ∈ closure (cylDomain Ω),
        q x = 0 ↔ x ∈ cylLateralBoundary Ω ∧ axialCoord x = a) ∧
      ContinuousOn h {x ∈ closure (cylDomain Ω) | 0 < q x} ∧
      (∀ x ∈ closure (cylDomain Ω), 0 < q x →
        (1 / 2 : ℝ) * (axialCoord x - a) ^ 2 + 1 ≤ h x) ∧
      (∀ M : ℝ, ∃ δ > 0, ∀ x ∈ closure (cylDomain Ω), 0 < q x → q x < δ → M ≤ h x) ∧
      (∀ x ∈ cylDomain Ω, axialCoord x ≠ a →
        ContDiffAt ℝ 2 h x ∧ 0 < Λ * h x + stationaryDriftOp k h x) ∧
      (∀ x ∈ cylLateralBoundary Ω, axialCoord x ≠ a →
        ContDiffAt ℝ 1 h x ∧ ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
          HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
            inner ℝ (gradient h x) (cylLiftNormal ν') = -1) ∧
      (∀ x ∈ cylDomain Ω, axialCoord x = a →
        HasDerivWithinAt (fun s : ℝ ↦ h (x + cylCoordInsert 0 s)) 1 (Iic 0) 0 ∧
        HasDerivWithinAt (fun s : ℝ ↦ h (x + cylCoordInsert 0 s)) (-1) (Ici 0) 0) := by
  have hn_pos : 0 < n := by omega
  obtain ⟨ρ, U, C₁, R_ρ, M_ρ, C₂, r₁, hU_open, hU_sub, hρ_cd, hρ_pos, hρ_fr, hρ_nonneg,
    _, hρ_grad_eq, hC₁_nonneg, hC₁_err, hR_ρ_pos, hR_ρ_le, hM_ρ_ge, hM_ρ_le,
    hC₂_nonneg, hC₂_le, hr₁_pos, hr₁⟩ := exists_unitGradientDefiningFn hΩ
  obtain ⟨M_k, hM_k_nonneg, hM_k_le⟩ := exists_drift_bound_of_hasLocalizedCylDrift hn_pos hΩ hk
  obtain ⟨hx₀_pos, _, hk_supp⟩ := hasLocalizedCylDrift_iff.mp hk
  let A : ℝ := 4 * (C₁ + C₂ + M_k * M_ρ)
  have hA_nonneg : 0 ≤ A := by positivity
  let C₀ : ℝ := (A + 2) * R_ρ + (A + 1) ^ 2 / 2 + 1
  let C_tot : ℝ :=
    (2 + 2 * (x₀ + |a|) * M_k) + (1 + M_k) + (C₂ + M_k * M_ρ) +
      ((C₁ + C₂ + M_k * M_ρ) / r₁ + A * (C₂ + M_k * M_ρ))
  have hC_tot_nonneg : 0 ≤ C_tot := by positivity
  let Λ : ℝ := C_tot + 1
  have hcl_cross : ∀ x ∈ closure (cylDomain Ω), cylCrossProj x ∈ closure Ω := fun x hx ↦ by
    rwa [closure_cylDomain hn_pos] at hx
  have hρ_at : ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 2 ρ (cylCrossProj x) := fun x hx ↦
    hρ_cd.contDiffAt (hU_open.mem_nhds (hU_sub (hcl_cross x hx)))
  refine ⟨cylBarrierH ρ a A C₀, cylBarrierQ ρ a, Λ, by positivity, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- `ContinuousOn q`
    intro x hx
    have hs_c : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ axialCoord z - a) x :=
      continuous_axialCoord.continuousAt.sub continuousAt_const
    have hρ_c : ContinuousAt (fun z ↦ ρ (cylCrossProj z)) x :=
      (contDiffAt_comp_cylCrossProj hn_pos (hρ_at x hx)).continuousAt
    exact ((hs_c.pow 2).add (hρ_c.pow 2)).continuousWithinAt
  · -- `0 ≤ q`
    intro x _; dsimp [cylBarrierQ]; positivity
  · -- `q = 0 ↔ x ∈ Γ(Ω) ∧ x₁ = a`
    intro x hx
    have hx_clΩ := hcl_cross x hx
    constructor
    · intro hq0
      have hs0 : axialCoord x - a = 0 := by
        dsimp [cylBarrierQ] at hq0
        nlinarith [sq_nonneg (axialCoord x - a), sq_nonneg (ρ (cylCrossProj x))]
      have hρ0 : ρ (cylCrossProj x) = 0 := by
        dsimp [cylBarrierQ] at hq0
        nlinarith [sq_nonneg (axialCoord x - a), sq_nonneg (ρ (cylCrossProj x))]
      have hfr : cylCrossProj x ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]
        exact ⟨hx_clΩ, fun hmem ↦ (hρ_pos _ hmem).ne' hρ0⟩
      exact ⟨mem_cylLateralBoundary_iff.mpr ⟨hn_pos, hfr⟩, sub_eq_zero.mp hs0⟩
    · rintro ⟨hx_lat, hax⟩
      have hρ0 : ρ (cylCrossProj x) = 0 := hρ_fr _ (mem_cylLateralBoundary_iff.mp hx_lat).2
      simp [cylBarrierQ, hax, hρ0]
  · -- `ContinuousOn h` on `{0 < q}`
    intro x ⟨hx_cl, hq_pos⟩
    have hs_c : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ axialCoord z - a) x :=
      continuous_axialCoord.continuousAt.sub continuousAt_const
    have hρ_c : ContinuousAt (fun z ↦ ρ (cylCrossProj z)) x :=
      (contDiffAt_comp_cylCrossProj hn_pos (hρ_at x hx_cl)).continuousAt
    have hq_c : ContinuousAt (cylBarrierQ ρ a) x := (hs_c.pow 2).add (hρ_c.pow 2)
    have h1 : ContinuousAt
        (fun z ↦ (axialCoord z - a) ^ 2 + C₀ + Real.exp (-|axialCoord z - a|)) x :=
      ((hs_c.pow 2).add continuousAt_const).add
        (Real.continuous_exp.continuousAt.comp (continuous_abs.continuousAt.comp hs_c).neg)
    have h3 := (contDiffAt_cornerPotential (A := A) hq_pos).continuousAt.comp hq_c
    exact ((h1.sub hρ_c).add h3).continuousWithinAt
  · -- Axial coercivity
    intro x hx hq_pos
    exact cylBarrier_coercive hA_nonneg (hρ_nonneg _ (hcl_cross x hx))
      (hR_ρ_le _ (hcl_cross x hx)) hq_pos
  · -- Blow-up as `q → 0⁺`
    intro M
    refine ⟨min 1 (Real.exp (-2 * (M + R_ρ + A))), lt_min zero_lt_one (Real.exp_pos _),
      fun x hx hq_pos hq_lt ↦ ?_⟩
    have hq_le1 : cylBarrierQ ρ a x ≤ 1 := hq_lt.le.trans (min_le_left _ _)
    have hq_ltexp : cylBarrierQ ρ a x < Real.exp (-2 * (M + R_ρ + A)) :=
      hq_lt.trans_le (min_le_right _ _)
    have hlog_lt : Real.log (cylBarrierQ ρ a x) < -2 * (M + R_ρ + A) := by
      rw [← Real.log_exp (-2 * (M + R_ρ + A))]
      exact Real.log_lt_log hq_pos hq_ltexp
    have hsqrt_le1 : Real.sqrt (cylBarrierQ ρ a x) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq_le1
    have hp_le : ρ (cylCrossProj x) ≤ R_ρ := hR_ρ_le _ (hcl_cross x hx)
    have hC₀_ge : 0 ≤ C₀ := by positivity
    have hexp_pos : 0 < Real.exp (-|axialCoord x - a|) := Real.exp_pos _
    dsimp [cylBarrierH, cornerPotential]
    nlinarith [sq_nonneg (axialCoord x - a), hlog_lt, hsqrt_le1, hp_le, hC₀_ge,
      hexp_pos, hA_nonneg]
  · -- Interior `C²` and `0 < Λ h + L_k h`
    intro x hxΩ hne
    have hx_cl : x ∈ closure (cylDomain Ω) := subset_closure hxΩ
    have hx_clΩ := hcl_cross x hx_cl
    have hq_pos : 0 < cylBarrierQ ρ a x := by
      have : axialCoord x - a ≠ 0 := sub_ne_zero.mpr hne
      dsimp [cylBarrierQ]; positivity
    obtain ⟨hh_cd, hlap_h, hgrad_h⟩ := cylBarrier_split_grad_lap hn_pos (hρ_at x hx_cl) hne
    obtain ⟨_, h3_gnorm, _, h3_lap⟩ := exp_abs_axial_calc hn_pos a hne
    refine ⟨hh_cd, ?_⟩
    have hdrift_s2 : -inner ℝ (k x) (gradient (fun z ↦ (axialCoord z - a) ^ 2) x) ≤
        2 * (x₀ + |a|) * M_k := by
      by_cases hkx0 : k x = 0
      · rw [hkx0, inner_zero_left, neg_zero]; positivity
      · have hax_bds : -x₀ ≤ axialCoord x ∧ axialCoord x ≤ 0 := by
          by_contra hnot; push Not at hnot
          exact hkx0 (hk_supp x hx_cl (by
            by_cases h1 : -x₀ ≤ axialCoord x
            · exact Or.inr (hnot h1)
            · exact Or.inl (lt_of_not_ge h1)))
        have hs_abs : |axialCoord x - a| ≤ x₀ + |a| := by
          rw [abs_le]
          constructor <;> linarith [neg_abs_le a, le_abs_self a, hax_bds.1, hax_bds.2]
        have hgn : ‖gradient (fun z ↦ (axialCoord z - a) ^ 2) x‖ = 2 * |axialCoord x - a| := by
          rw [gradient_axial_sq hn_pos a x, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_pos two_pos, norm_single_one, mul_one]
        have hcs := neg_le_abs (inner ℝ (k x) (gradient (fun z ↦ (axialCoord z - a) ^ 2) x))
        have hcs2 := abs_real_inner_le_norm (k x) (gradient (fun z ↦ (axialCoord z - a) ^ 2) x)
        rw [hgn] at hcs2
        nlinarith [hcs, hcs2, hs_abs, hM_k_le x hx_cl, hM_k_nonneg, abs_nonneg (axialCoord x - a)]
    have hdrift_exp : -inner ℝ (k x) (gradient (fun z ↦ Real.exp (-|axialCoord z - a|)) x) ≤
        M_k := by
      have h1 := neg_le_abs (inner ℝ (k x) (gradient (fun z ↦ Real.exp (-|axialCoord z - a|)) x))
      have h2 := abs_real_inner_le_norm (k x)
        (gradient (fun z ↦ Real.exp (-|axialCoord z - a|)) x)
      nlinarith [h1, h2, h3_gnorm, hM_k_le x hx_cl, norm_nonneg (k x)]
    have hlap_ρ : -Laplacian.laplacian ρ (cylCrossProj x) ≤ C₂ := by
      linarith [neg_abs_le (Laplacian.laplacian ρ (cylCrossProj x)), hC₂_le _ hx_clΩ]
    have hdrift_ρ : inner ℝ (k x) (cylLiftNormal (gradient ρ (cylCrossProj x))) ≤ M_k * M_ρ := by
      have h1 := le_abs_self (inner ℝ (k x) (cylLiftNormal (gradient ρ (cylCrossProj x))))
      have h2 := abs_real_inner_le_norm (k x) (cylLiftNormal (gradient ρ (cylCrossProj x)))
      rw [norm_cylLiftNormal hn_pos] at h2
      nlinarith [h1, h2, hM_ρ_le _ hx_clΩ, hM_k_le x hx_cl, norm_nonneg (k x), hM_ρ_ge]
    have hbound_Fq := cylBarrier_Fq_bound hn_pos hC₁_nonneg hM_ρ_ge hC₂_nonneg hr₁_pos
      hM_k_nonneg (hρ_at x hx_cl) hq_pos (hρ_nonneg _ hx_clΩ) (hC₁_err _ hx_clΩ)
      (hM_ρ_le _ hx_clΩ) (hC₂_le _ hx_clΩ) (hr₁ _ hx_clΩ) (hM_k_le x hx_cl)
    have hstat_lb : -C_tot ≤ stationaryDriftOp k (cylBarrierH ρ a A C₀) x := by
      rw [stationaryDriftOp_apply, hlap_h, hgrad_h, inner_add_right, inner_sub_right,
        inner_add_right]
      dsimp [C_tot]
      linarith [hdrift_s2, h3_lap, hdrift_exp, hlap_ρ, hdrift_ρ, hbound_Fq]
    have hh_ge1 : 1 ≤ cylBarrierH ρ a A C₀ x := by
      have := cylBarrier_coercive hA_nonneg (hρ_nonneg _ hx_clΩ) (hR_ρ_le _ hx_clΩ) hq_pos
      nlinarith [sq_nonneg (axialCoord x - a)]
    dsimp [Λ]
    nlinarith [hstat_lb, hh_ge1, hC_tot_nonneg]
  · -- Lateral boundary `C¹` and inward normal derivative `= -1`
    intro x hx_lat hne
    have hx_fr : cylCrossProj x ∈ frontier Ω := (mem_cylLateralBoundary_iff.mp hx_lat).2
    have hx_cl : x ∈ closure (cylDomain Ω) := by
      rw [closure_cylDomain hn_pos]; exact hx_fr.1
    have hq_pos : 0 < cylBarrierQ ρ a x := by
      have : axialCoord x - a ≠ 0 := sub_ne_zero.mpr hne
      dsimp [cylBarrierQ]; positivity
    obtain ⟨hh_cd2, _, hgrad_h⟩ := cylBarrier_split_grad_lap hn_pos (hρ_at x hx_cl) hne
    refine ⟨hh_cd2.of_le one_le_two, fun ν' hν' ↦ ?_⟩
    have hρ0 : ρ (cylCrossProj x) = 0 := hρ_fr _ hx_fr
    have hin1 : inner ℝ (gradient (fun z ↦ (axialCoord z - a) ^ 2) x) (cylLiftNormal ν') = 0 := by
      rw [gradient_axial_sq hn_pos a x, inner_smul_left, inner_single_zero_cylLiftNormal hn_pos,
        mul_zero]
    have hin3 := (exp_abs_axial_calc hn_pos a hne).2.2.1 ν'
    have hin4 : inner ℝ (cylLiftNormal (gradient ρ (cylCrossProj x))) (cylLiftNormal ν') = 1 := by
      rw [hρ_grad_eq _ hx_fr ν' hν', cylLiftNormal_def, inner_cylCoordInsert hn_pos,
        real_inner_self_eq_norm_sq, (hasInwardUnitNormalAt_iff.mp hν').2.1]
      ring
    have hin5 : inner ℝ (gradient (fun z ↦ cornerPotential A (cylBarrierQ ρ a z)) x)
        (cylLiftNormal ν') = 0 := by
      rw [gradient_cornerPotential_comp_Q hn_pos (hρ_at x hx_cl) hq_pos, inner_smul_left,
        gradient_cylBarrierQ hn_pos a (hρ_at x hx_cl), hρ0, mul_zero, zero_smul,
        cylLiftNormal_def, inner_cylCoordInsert hn_pos]
      simp
    rw [hgrad_h, inner_add_left, inner_sub_left, inner_add_left, hin1, hin3, hin4, hin5]
    ring
  · -- Interface axial one-sided derivatives at `axialCoord x = a`
    intro x hxΩ hax
    exact cylBarrier_interface_derivs hn_pos hax (hρ_pos _ (mem_cylDomain_iff.mp hxΩ).2)

end BarrierConstruction

end TauCeti.PDE

end
