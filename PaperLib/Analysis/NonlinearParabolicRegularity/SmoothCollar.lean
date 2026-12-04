module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothBoundaryBarrier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smooth Boundary Collars and Inward Unit Normals

Under standard Lean axioms, geometric foundations for smooth bounded cross-sections
`Ω ⊆ EuclideanSpace ℝ (Fin (n - 1))` and unbounded cylinders `D(Ω) = ℝ × Ω`:

1. **Cylindrical gradient and Laplacian splitting** (`cylCrossProjCLM`, `gradient_comp_axialCoord`,
   `inner_grad_cylLiftNormal_comp_axialCoord`, `laplacian_comp_axialCoord`,
   `gradient_comp_cylCrossProj`, `inner_grad_cylLiftNormal_comp_cylCrossProj`,
   `laplacian_comp_cylCrossProj`).
2. **Inward unit normals from smooth defining charts** (re-exported from `SmoothBoundaryBarrier`,
   plus `inner_gradient_chart_of_hasInwardUnitNormalAt`).
3. **Global smooth collar function** (`exists_smooth_collar_function`): a smooth global function
   `d` with uniform `C²` bounds on `ℝᵐ`, vanishing on `frontier Ω` with strictly positive inward
   normal derivative on `frontier Ω`, positive values on an inner collar neighborhood, and uniform
   gradient lower bound on a thickening of `frontier Ω`.

## Main declarations

* `TauCeti.PDE.cylCrossProjCLM`, `TauCeti.PDE.gradient_comp_axialCoord`,
  `TauCeti.PDE.inner_grad_cylLiftNormal_comp_axialCoord`, `TauCeti.PDE.laplacian_comp_axialCoord`,
  `TauCeti.PDE.gradient_comp_cylCrossProj`,
  `TauCeti.PDE.inner_grad_cylLiftNormal_comp_cylCrossProj`,
  `TauCeti.PDE.laplacian_comp_cylCrossProj`.
* `TauCeti.PDE.exists_hasInwardUnitNormalAt`,
  `TauCeti.PDE.inner_gradient_chart_of_hasInwardUnitNormalAt`.
* `TauCeti.PDE.exists_smooth_collar_function`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open scoped ContDiff

/-! ### Cylindrical gradient and Laplacian splitting -/

section CylSplittingCalculus

variable {n : ℕ}

/-- Continuous linear map realizing `cylCrossProj` in positive dimension. -/
def cylCrossProjCLM (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
    (cylSplitEquiv hn).toContinuousLinearMap

/-- Applying `cylCrossProjCLM` agrees with `cylCrossProj`. -/
@[simp]
theorem cylCrossProjCLM_apply (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    cylCrossProjCLM hn x = cylCrossProj x := by
  simp [cylCrossProjCLM, cylSplitEquiv_apply]

/-- Gradient of an axial composition `x ↦ g (axialCoord x)`. -/
theorem gradient_comp_axialCoord (hn : 0 < n) {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (axialCoord x)) :
    gradient (fun y ↦ g (axialCoord y)) x =
      deriv g (axialCoord x) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hLx : L x = axialCoord x := (axialCoord_of_pos hn x).symm
  have hgL : DifferentiableAt ℝ g (L x) := by rwa [hLx]
  have hcomp : HasFDerivAt (g ∘ L) (deriv g (L x) • L) x :=
    hgL.hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ g (axialCoord y)) = g ∘ L :=
    funext fun y ↦ by simp [L, hn]
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, heq, hcomp.fderiv,
    inner_smul_left, EuclideanSpace.inner_single_left]
  simp [L, hn]

/-- The lateral normal derivative of an axial composition `x ↦ g (axialCoord x)` vanishes. -/
theorem inner_grad_cylLiftNormal_comp_axialCoord (hn : 0 < n) {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (axialCoord x))
    (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    inner ℝ (gradient (fun y ↦ g (axialCoord y)) x) (cylLiftNormal ν') = 0 := by
  rw [gradient_comp_axialCoord hn hg, inner_smul_left, EuclideanSpace.inner_single_left]
  have h0 : (cylLiftNormal ν') ⟨0, hn⟩ = 0 := by
    rw [← axialCoord_of_pos hn, axialCoord_cylLiftNormal]
  simp [h0]

/-- Laplacian of an axial composition `x ↦ g (axialCoord x)` for `C²` `g : ℝ → ℝ`. -/
theorem laplacian_comp_axialCoord (hn : 0 < n) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y ↦ g (axialCoord y)) x = deriv (deriv g) (axialCoord x) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hgd : Differentiable ℝ g := hg.differentiable (by decide)
  have hgd' : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp (hg : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g)).2.2.differentiable
      one_ne_zero
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (axialCoord y)) =
      fun y ↦ deriv g (L y) • L := by
    funext y
    have hcomp : HasFDerivAt (g ∘ L) (deriv g (L y) • L) y :=
      (hgd (L y)).hasDerivAt.comp_hasFDerivAt y L.hasFDerivAt
    rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ g (axialCoord z)) = g ∘ L from
      funext fun z ↦ by simp [L, hn], hcomp.fderiv]
  have hf2 : HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (axialCoord y)))
      ((deriv (deriv g) (L x) • L).smulRight L) x := by
    rw [hf1]
    exact ((hgd' (L x)).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt).smul_const L
  rw [← sum_diag_hessianMatrix_eq_laplacian]
  have hterm : ∀ i : Fin n, hessianMatrix (fun y ↦ g (axialCoord y)) x i i =
      if i = ⟨0, hn⟩ then deriv (deriv g) (axialCoord x) else 0 := fun i ↦ by
    rw [hessianMatrix_apply, hf2.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [L, hn]
    · simp [L, hi, Ne.symm hi]
  simp_rw [hterm]
  simp

/-- Gradient of a cross-sectional composition `x ↦ h (cylCrossProj x)`. -/
theorem gradient_comp_cylCrossProj (hn : 0 < n) {h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hh : DifferentiableAt ℝ h (cylCrossProj x)) :
    gradient (fun y ↦ h (cylCrossProj y)) x = cylLiftNormal (gradient h (cylCrossProj x)) := by
  let P := cylCrossProjCLM hn
  have hhP : DifferentiableAt ℝ h (P x) := by rwa [cylCrossProjCLM_apply]
  have hcomp : HasFDerivAt (h ∘ P) ((fderiv ℝ h (P x)).comp P) x :=
    hhP.hasFDerivAt.comp x P.hasFDerivAt
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ h (cylCrossProj y)) = h ∘ P :=
    funext fun y ↦ congrArg h (cylCrossProjCLM_apply hn y).symm
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, heq, hcomp.fderiv,
    ContinuousLinearMap.comp_apply]
  have hinner : inner ℝ (cylLiftNormal (gradient h (cylCrossProj x))) v =
      inner ℝ (gradient h (cylCrossProj x)) (cylCrossProj v) := by
    have hs := inner_cylCoordInsert hn (gradient h (cylCrossProj x)) (cylCrossProj v) 0
      (axialCoord v)
    rw [cylCoordInsert_cylCrossProj_axialCoord hn, ← cylLiftNormal_def, zero_mul, add_zero] at hs
    exact hs
  rw [hinner, gradient, InnerProductSpace.toDual_symm_apply, cylCrossProjCLM_apply,
    cylCrossProjCLM_apply]

/-- Lateral normal derivative of a cross-sectional composition `x ↦ h (cylCrossProj x)`. -/
theorem inner_grad_cylLiftNormal_comp_cylCrossProj (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hh : DifferentiableAt ℝ h (cylCrossProj x)) (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    inner ℝ (gradient (fun y ↦ h (cylCrossProj y)) x) (cylLiftNormal ν') =
      inner ℝ (gradient h (cylCrossProj x)) ν' := by
  rw [gradient_comp_cylCrossProj hn hh, cylLiftNormal_def, cylLiftNormal_def,
    inner_cylCoordInsert hn, mul_zero, add_zero]

/-- Laplacian of a cross-sectional composition `x ↦ h (cylCrossProj x)` for `C²` `h`. -/
theorem laplacian_comp_cylCrossProj (hn : 0 < n) {h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hh : ContDiff ℝ 2 h) (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y ↦ h (cylCrossProj y)) x =
      Laplacian.laplacian h (cylCrossProj x) := by
  let P := cylCrossProjCLM hn
  have hhd : Differentiable ℝ h := hh.differentiable (by decide)
  have hhd' : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ h (cylCrossProj y)) =
      fun y ↦ (fderiv ℝ h (P y)).comp P := by
    funext y
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ h (cylCrossProj z)) = h ∘ P :=
      funext fun z ↦ congrArg h (cylCrossProjCLM_apply hn z).symm
    rw [heq]
    exact ((hhd (P y)).hasFDerivAt.comp y P.hasFDerivAt).fderiv
  let compR : (EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (n - 1))) ℝ |>.flip P
  have hf2 : HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ h (cylCrossProj y)))
      (compR.comp ((fderiv ℝ (fderiv ℝ h) (P x)).comp P)) x := by
    rw [hf1]
    have hcomp1 : HasFDerivAt (fun y ↦ fderiv ℝ h (P y))
        ((fderiv ℝ (fderiv ℝ h) (P x)).comp P) x :=
      (hhd' (P x)).hasFDerivAt.comp x P.hasFDerivAt
    exact compR.hasFDerivAt.comp x hcomp1
  rw [← sum_diag_hessianMatrix_eq_laplacian, ← sum_diag_hessianMatrix_eq_laplacian]
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  have hP0 : P (EuclideanSpace.single (e 0) (1 : ℝ)) = 0 := by
    ext j
    have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ e 0 := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [e] at hv
    simp [P, cylCrossProjCLM_apply, cylCrossProj_apply hn, hne]
  have hPs : ∀ j : Fin (n - 1),
      P (EuclideanSpace.single (e j.succ) (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := by
    intro j; ext k
    rw [cylCrossProjCLM_apply, cylCrossProj_apply hn]
    have hval : e j.succ = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
    rw [hval]
    by_cases hjk : k = j
    · subst hjk; simp
    · have hne : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦ by
        apply hjk; ext; have := congrArg Fin.val h; dsimp at this; omega
      simp [EuclideanSpace.single, hne, hjk]
  have h0 : hessianMatrix (fun y ↦ h (cylCrossProj y)) x (e 0) (e 0) = 0 := by
    rw [hessianMatrix_apply, hf2.fderiv]
    simp [compR, hP0]
  have hs : ∀ j : Fin (n - 1),
      hessianMatrix (fun y ↦ h (cylCrossProj y)) x (e j.succ) (e j.succ) =
        hessianMatrix h (cylCrossProj x) j j := fun j ↦ by
    rw [hessianMatrix_apply, hessianMatrix_apply, hf2.fderiv]
    simp [compR, hPs j, P]
  rw [h0, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ hs j

end CylSplittingCalculus

/-! ### Inward unit normals from smooth defining charts -/

section InwardNormalCharts

variable {m : ℕ}

/-- Backward-compatibility alias for `exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain`. -/
theorem exists_hasInwardUnitNormalAt {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsSmoothBoundedDomain Ω) {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ frontier Ω) :
    ∃ ν' : EuclideanSpace ℝ (Fin m), HasInwardUnitNormalAt Ω ν' y₀ :=
  exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain hΩ hy₀

/-- On any smooth defining chart `(V, ψ)` around `y₀ ∈ frontier Ω`, `ψ y₀ = 0` and every inward
unit normal `ν'` satisfies `⟪∇ ψ y₀, ν'⟫ = -‖∇ ψ y₀‖`. -/
theorem inner_gradient_chart_of_hasInwardUnitNormalAt {Ω V : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsOpen Ω) {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {y₀ ν' : EuclideanSpace ℝ (Fin m)}
    (hV : IsOpen V) (hy₀V : y₀ ∈ V) (hψ : ContDiff ℝ ∞ ψ)
    (hchart : V ∩ Ω = V ∩ {x | ψ x < 0}) (hν' : HasInwardUnitNormalAt Ω ν' y₀) :
    ψ y₀ = 0 ∧ inner ℝ (gradient ψ y₀) ν' = -‖gradient ψ y₀‖ := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  obtain ⟨hy₀_fr, hν'_norm, _, _⟩ := hasInwardUnitNormalAt_iff.mp hν'
  refine ⟨chart_eq_zero_on_frontier hΩ hV hψ.continuous hchart hy₀V hy₀_fr, ?_⟩
  have hvec := neg_gradient_eq_norm_smul_of_chart hΩ hV hψ1 hchart hy₀V hν'
  have hgrad : gradient ψ y₀ = -‖gradient ψ y₀‖ • ν' := by
    rw [neg_smul, ← hvec, neg_neg]
  conv_lhs => rw [hgrad]
  rw [inner_smul_left, real_inner_self_eq_norm_sq, hν'_norm]
  simp

end InwardNormalCharts

/-! ### Global smooth collar function on a smooth bounded domain -/

section SmoothCollarFunction

variable {m : ℕ}

private lemma exists_thickening_closure_subset_of_isCompact {K W : Set (EuclideanSpace ℝ (Fin m))}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ ρ : ℝ, 0 < ρ ∧ closure (thickening ρ K) ⊆ W := by
  by_cases hKne : K.Nonempty
  · choose! r hr_pos hr_sub using fun (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ K) ↦
      Metric.isOpen_iff.mp hW y (hKW hy)
    obtain ⟨t, ht_cov⟩ := hK.elim_nhds_subcover'
      (fun y _ ↦ ball y (r y / 2)) (fun y hy ↦ ball_mem_nhds y (half_pos (hr_pos y hy)))
    obtain ⟨y₀, hy₀⟩ := hKne
    have ht_ne : t.Nonempty :=
      let ⟨z, hz, _⟩ := mem_iUnion₂.mp (ht_cov hy₀); ⟨z, hz⟩
    let δ : ℝ := t.inf' ht_ne fun z ↦ r z.1 / 2
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ half_pos (hr_pos z.1 z.2)
    refine ⟨δ / 2, half_pos hδ_pos, fun x hx ↦ ?_⟩
    have hx_cth : x ∈ cthickening (δ / 2) K := closure_thickening_subset_cthickening _ _ hx
    have hx_th : x ∈ thickening δ K :=
      cthickening_subset_thickening' hδ_pos (half_lt_self hδ_pos) K hx_cth
    obtain ⟨y, hyK, hxy⟩ := mem_thickening_iff.mp hx_th
    obtain ⟨z, hz_t, hy_ball⟩ := mem_iUnion₂.mp (ht_cov hyK)
    have hδ_le : δ ≤ r z.1 / 2 := Finset.inf'_le (fun w : K ↦ r w.1 / 2) hz_t
    have hx_ball : x ∈ ball z.1 (r z.1) := by
      rw [mem_ball] at hy_ball ⊢
      linarith [dist_triangle x y z.1]
    exact hr_sub z.1 z.2 hx_ball
  · rw [not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, ?_⟩
    simp [hKne]

private lemma exists_global_bounds_of_contDiff_hasCompactSupport
    {d : EuclideanSpace ℝ (Fin m) → ℝ} (hd : ContDiff ℝ ∞ d) (hsupp : HasCompactSupport d) :
    ∃ C_d C_g C_Δ : ℝ, 0 ≤ C_d ∧ 0 ≤ C_g ∧ 0 ≤ C_Δ ∧
      ∀ y : EuclideanSpace ℝ (Fin m),
        |d y| ≤ C_d ∧ ‖gradient d y‖ ≤ C_g ∧ |Laplacian.laplacian d y| ≤ C_Δ := by
  have hK : IsCompact (tsupport d) := hsupp
  have hcont_g : Continuous (gradient d) := (hd.of_le (by simp)).continuous_gradient one_ne_zero
  have hcont_Δ : Continuous (Laplacian.laplacian d) :=
    (hd.of_le (by simp) : ContDiff ℝ 2 d).continuous_laplacian
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hcont_g.continuousOn
  obtain ⟨M₃, hM₃⟩ := hK.exists_bound_of_continuousOn hcont_Δ.continuousOn
  refine ⟨max M₁ 0, max M₂ 0, max M₃ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun y ↦ ?_⟩
  by_cases hy : y ∈ tsupport d
  · exact ⟨(by simpa [Real.norm_eq_abs] using hM₁ y hy : |d y| ≤ M₁).trans (le_max_left _ _),
      (hM₂ y hy).trans (le_max_left _ _),
      (by simpa [Real.norm_eq_abs] using hM₃ y hy : |Laplacian.laplacian d y| ≤ M₃).trans
        (le_max_left _ _)⟩
  · have hev : d =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen (tsupport d)ᶜ := isClosed_tsupport d |>.isOpen_compl
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hd0 : d y = 0 := hev.self_of_nhds
    have hg0 : gradient d y = 0 := by
      rw [gradient, hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) y).fderiv, map_zero]
    have hΔ0 : Laplacian.laplacian d y = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
        InnerProductSpace.laplacian_const]; rfl
    rw [hd0, hg0, hΔ0, abs_zero, norm_zero]
    exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩

/-- Every smooth bounded domain `Ω` admits a smooth global collar function `d` that vanishes on
`frontier Ω`, has strictly positive inward normal derivative on `frontier Ω`, has uniformly bounded
value/gradient/Laplacian on `ℝᵐ`, is strictly positive on `W₀ ∩ Ω` with a uniform gradient lower
bound on an open neighborhood `W₀` containing `closure (thickening ρ (frontier Ω))`, and is bounded
away from `0` on `closure Ω ∩ frontier (thickening ρ (frontier Ω))`. -/
theorem exists_smooth_collar_function {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (d : EuclideanSpace ℝ (Fin m) → ℝ) (W₀ : Set (EuclideanSpace ℝ (Fin m)))
      (C_d C_g C_Δ c₁ ρ m₀ : ℝ),
      ContDiff ℝ ∞ d ∧ 0 ≤ C_d ∧ 0 ≤ C_g ∧ 0 ≤ C_Δ ∧ 0 < c₁ ∧ 0 < ρ ∧ 0 < m₀ ∧
      (∀ y : EuclideanSpace ℝ (Fin m),
        |d y| ≤ C_d ∧ ‖gradient d y‖ ≤ C_g ∧ |Laplacian.laplacian d y| ≤ C_Δ) ∧
      (∀ y ∈ frontier Ω, d y = 0 ∧
        ∀ ν' : EuclideanSpace ℝ (Fin m), HasInwardUnitNormalAt Ω ν' y →
          0 < inner ℝ (gradient d y) ν') ∧
      IsOpen W₀ ∧ frontier Ω ⊆ W₀ ∧ closure (thickening ρ (frontier Ω)) ⊆ W₀ ∧
      (∀ y ∈ W₀, c₁ / 2 ≤ ‖gradient d y‖) ∧
      (∀ y ∈ W₀ ∩ Ω, 0 < d y) ∧
      (∀ y ∈ closure Ω ∩ frontier (thickening ρ (frontier Ω)), m₀ ≤ d y) := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Local chart with positive radius where `closedBall y R ⊆ V` and `∇ψ ≠ 0` on `closedBall y R`.
  have hloc : ∀ y ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin m))) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (R : ℝ),
        IsOpen V ∧ y ∈ V ∧ ContDiff ℝ ∞ ψ ∧ ψ y = 0 ∧ V ∩ Ω = V ∩ {z | ψ z < 0} ∧
        0 < R ∧ closedBall y R ⊆ V ∧ ∀ z ∈ closedBall y R, gradient ψ z ≠ 0 := by
    intro y hy
    obtain ⟨V, ψ, hV, hyV, hψ, hψ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ).2.2 y hy
    have hgrad_cont : Continuous (gradient ψ) :=
      (hψ.of_le (by simp)).continuous_gradient one_ne_zero
    have hopen : IsOpen (V ∩ {z | gradient ψ z ≠ 0}) :=
      hV.inter (isOpen_ne.preimage hgrad_cont)
    obtain ⟨R₂, hR₂_pos, hR₂_sub⟩ := Metric.isOpen_iff.mp hopen y ⟨hyV, hgrad⟩
    refine ⟨V, ψ, R₂ / 2, hV, hyV, hψ, hψ0, hchart, half_pos hR₂_pos,
      fun z hz ↦ (hR₂_sub (closedBall_subset_ball (half_lt_self hR₂_pos) hz)).1,
      fun z hz ↦ (hR₂_sub (closedBall_subset_ball (half_lt_self hR₂_pos) hz)).2⟩
  choose! V_fn ψ_fn R_fn hV_open hy_memV hψ_cd hψ0 hchart hR_pos hcb_sub hgrad_nz using hloc
  obtain ⟨F, hF_cov⟩ := hfr_comp.elim_nhds_subcover'
    (fun y _ ↦ ball y (R_fn y / 2)) (fun y hy ↦ ball_mem_nhds y (half_pos (hR_pos y hy)))
  let χ : frontier Ω → ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) := fun i ↦
    ⟨R_fn i.1 / 2, R_fn i.1, half_pos (hR_pos i.1 i.2), half_lt_self (hR_pos i.1 i.2)⟩
  let bump : frontier Ω → EuclideanSpace ℝ (Fin m) → ℝ := fun i y ↦ χ i (y - i.1)
  have hbump_cd : ∀ i : frontier Ω, ContDiff ℝ ∞ (bump i) := fun i ↦
    (χ i).contDiff.comp (contDiff_id.sub contDiff_const)
  have hbump_nonneg : ∀ i y, 0 ≤ bump i y := fun i y ↦ (χ i).nonneg
  have hbump_one : ∀ i y, y ∈ closedBall i.1 (R_fn i.1 / 2) → bump i y = 1 := fun i y hy ↦ by
    apply (χ i).one_of_mem_closedBall
    simpa [mem_closedBall, dist_eq_norm, χ] using hy
  have hbump_pos : ∀ i y, y ∈ ball i.1 (R_fn i.1) → 0 < bump i y := fun i y hy ↦ by
    apply (χ i).pos_of_mem_ball
    simpa [mem_ball, dist_eq_norm, χ] using hy
  have hbump_zero : ∀ i y, R_fn i.1 ≤ dist y i.1 → bump i y = 0 := fun i y hy ↦ by
    apply (χ i).zero_of_le_dist
    simpa [dist_eq_norm, χ] using hy
  let d : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ -∑ i ∈ F, bump i y * ψ_fn i.1 y
  have hd_cd : ContDiff ℝ ∞ d :=
    (ContDiff.sum fun i _ ↦ (hbump_cd i).mul (hψ_cd i.1 i.2)).neg
  have hd_supp : HasCompactSupport d := by
    change HasCompactSupport (fun y ↦ -(∑ i ∈ F, bump i y * ψ_fn i.1 y))
    have hd_eq : (fun y ↦ -(∑ i ∈ F, bump i y * ψ_fn i.1 y)) =
        -(∑ i ∈ F, fun y ↦ bump i y * ψ_fn i.1 y) := by
      ext y; simp
    rw [hd_eq]
    refine HasCompactSupport.neg (HasCompactSupport.finset_sum fun i _ ↦ ?_)
    have hcb : HasCompactSupport (bump i) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall i.1 (R_fn i.1)) ?_
      intro y hy
      rw [Function.mem_support] at hy
      rw [mem_closedBall]
      by_contra! hgt
      exact hy (hbump_zero i y hgt.le)
    exact hcb.mul_right
  obtain ⟨C_d, C_g, C_Δ, hC_d, hC_g, hC_Δ, hbounds⟩ :=
    exists_global_bounds_of_contDiff_hasCompactSupport hd_cd hd_supp
  -- Termwise sign in `Ω`: each `-bump i y * ψ_fn i y ≥ 0`.
  have hterm_nonpos_Ω : ∀ i : frontier Ω, ∀ y ∈ Ω, bump i y * ψ_fn i.1 y ≤ 0 := fun i y hy ↦ by
    by_cases hdist : dist y i.1 < R_fn i.1
    · have hyV : y ∈ V_fn i.1 := hcb_sub i.1 i.2 (mem_closedBall.mpr hdist.le)
      have hmem : y ∈ V_fn i.1 ∩ Ω := ⟨hyV, hy⟩
      rw [hchart i.1 i.2] at hmem
      exact mul_nonpos_of_nonneg_of_nonpos (hbump_nonneg i y) hmem.2.le
    · rw [hbump_zero i y (not_lt.mp hdist), zero_mul]
  -- Boundary values and inward normal derivative on `frontier Ω`.
  have hd_fr : ∀ y ∈ frontier Ω, d y = 0 ∧
      ∀ ν' : EuclideanSpace ℝ (Fin m), HasInwardUnitNormalAt Ω ν' y →
        0 < inner ℝ (gradient d y) ν' := by
    intro y hy
    have hterm_zero : ∀ i ∈ F, bump i y * ψ_fn i.1 y = 0 := fun i _ ↦ by
      by_cases hdist : dist y i.1 < R_fn i.1
      · have hyV : y ∈ V_fn i.1 := hcb_sub i.1 i.2 (mem_closedBall.mpr hdist.le)
        obtain ⟨ν', hν'⟩ := exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain hΩ hy
        have hψy0 := (inner_gradient_chart_of_hasInwardUnitNormalAt hΩ.isOpen
          (hV_open i.1 i.2) hyV (hψ_cd i.1 i.2) (hchart i.1 i.2) hν').1
        rw [hψy0, mul_zero]
      · rw [hbump_zero i y (not_lt.mp hdist), zero_mul]
    refine ⟨by simp [d, Finset.sum_eq_zero hterm_zero], fun ν' hν' ↦ ?_⟩
    -- Compute `fderiv ℝ d y ν'` by summing termwise derivatives.
    have hterm_deriv : ∀ i ∈ F, ∃ L_i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ,
        HasFDerivAt (fun z ↦ bump i z * ψ_fn i.1 z) L_i y ∧
        L_i ν' ≤ 0 ∧ (y ∈ ball i.1 (R_fn i.1 / 2) → L_i ν' < 0) := by
      intro i _
      by_cases hdist : dist y i.1 ≤ R_fn i.1
      · have hyV : y ∈ V_fn i.1 := hcb_sub i.1 i.2 (mem_closedBall.mpr hdist)
        obtain ⟨hψy0, hinner_i⟩ := inner_gradient_chart_of_hasInwardUnitNormalAt hΩ.isOpen
          (hV_open i.1 i.2) hyV (hψ_cd i.1 i.2) (hchart i.1 i.2) hν'
        have hmul := ((hbump_cd i).differentiable (by simp) y).hasFDerivAt.mul
          ((hψ_cd i.1 i.2).differentiable (by simp) y).hasFDerivAt
        refine ⟨_, hmul, ?_, ?_⟩
        · simp only [hψy0, zero_smul, add_zero, smul_apply, smul_eq_mul]
          rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
          change bump i y * inner ℝ (gradient (ψ_fn i.1) y) ν' ≤ 0
          rw [hinner_i]
          exact mul_nonpos_of_nonneg_of_nonpos (hbump_nonneg i y) (neg_nonpos.mpr (norm_nonneg _))
        · intro hyb
          simp only [hψy0, zero_smul, add_zero, smul_apply, smul_eq_mul]
          rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
          change bump i y * inner ℝ (gradient (ψ_fn i.1) y) ν' < 0
          rw [hinner_i, hbump_one i y (ball_subset_closedBall hyb), one_mul]
          have hnz : gradient (ψ_fn i.1) y ≠ 0 := hgrad_nz i.1 i.2 y (mem_closedBall.mpr hdist)
          exact neg_neg_of_pos (norm_pos_iff.mpr hnz)
      · have hgt : R_fn i.1 < dist y i.1 := not_le.mp hdist
        have hev0 : (fun z ↦ bump i z * ψ_fn i.1 z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          have hopen : IsOpen {z | R_fn i.1 < dist z i.1} :=
            isOpen_lt continuous_const (continuous_id.dist continuous_const)
          filter_upwards [hopen.mem_nhds hgt] with z hz
          rw [hbump_zero i z (le_of_lt hz), zero_mul]
        refine ⟨0, (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev0, by simp, fun hyb ↦ ?_⟩
        exfalso
        have hlt : dist y i.1 < R_fn i.1 / 2 := mem_ball.mp hyb
        linarith [hR_pos i.1 i.2]
    choose! L_fn hL_deriv hL_nonpos hL_neg using hterm_deriv
    have hd_fderiv : HasFDerivAt d (-∑ i ∈ F, L_fn i) y :=
      (HasFDerivAt.fun_sum fun i hi ↦ hL_deriv i hi).neg
    have hinner_eq : inner ℝ (gradient d y) ν' = -∑ i ∈ F, L_fn i ν' := by
      rw [gradient, InnerProductSpace.toDual_symm_apply, hd_fderiv.fderiv]
      simp
    rw [hinner_eq, neg_pos]
    obtain ⟨i₀, hi₀F, hy_i₀⟩ := mem_iUnion₂.mp (hF_cov hy)
    have hsum_neg : ∑ i ∈ F, L_fn i ν' < 0 := by
      have hpos_sum : 0 < ∑ i ∈ F, (-L_fn i ν') :=
        Finset.sum_pos' (fun i hi ↦ neg_nonneg.mpr (hL_nonpos i hi))
          ⟨i₀, hi₀F, neg_pos.mpr (hL_neg i₀ hi₀F hy_i₀)⟩
      rw [Finset.sum_neg_distrib] at hpos_sum
      linarith
    exact hsum_neg
  -- Open cover `W_cov` where `d > 0` on `W_cov ∩ Ω`.
  let W_cov : Set (EuclideanSpace ℝ (Fin m)) := ⋃ i ∈ F, ball i.1 (R_fn i.1 / 2)
  have hW_cov_open : IsOpen W_cov := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hW_cov_pos : ∀ y ∈ W_cov ∩ Ω, 0 < d y := by
    rintro y ⟨hyW, hyΩ⟩
    obtain ⟨i₀, hi₀F, hy_i₀⟩ := mem_iUnion₂.mp hyW
    have hyV : y ∈ V_fn i₀.1 := hcb_sub i₀.1 i₀.2
      (closedBall_subset_closedBall (half_le_self (hR_pos i₀.1 i₀.2).le)
        (ball_subset_closedBall hy_i₀))
    have hmem : y ∈ V_fn i₀.1 ∩ Ω := ⟨hyV, hyΩ⟩
    rw [hchart i₀.1 i₀.2] at hmem
    have hterm_lt : bump i₀ y * ψ_fn i₀.1 y < 0 := by
      rw [hbump_one i₀ y (ball_subset_closedBall hy_i₀), one_mul]; exact hmem.2
    dsimp only [d]
    rw [neg_pos]
    have hpos : 0 < ∑ i ∈ F, -(bump i y * ψ_fn i.1 y) :=
      Finset.sum_pos' (fun i _ ↦ neg_nonneg.mpr (hterm_nonpos_Ω i y hyΩ))
        ⟨i₀, hi₀F, neg_pos.mpr hterm_lt⟩
    rw [Finset.sum_neg_distrib] at hpos
    linarith
  -- Uniform lower bound `c₁ > 0` for `‖∇ d‖` on `frontier Ω`.
  have hgrad_pos_fr : ∀ y ∈ frontier Ω, 0 < ‖gradient d y‖ := by
    intro y hy
    obtain ⟨ν', hν'⟩ := exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain hΩ hy
    have hpos := (hd_fr y hy).2 ν' hν'
    have hcs := real_inner_le_norm (gradient d y) ν'
    rw [(hasInwardUnitNormalAt_iff.mp hν').2.1, mul_one] at hcs
    linarith
  have hcont_gn : Continuous (fun y ↦ ‖gradient d y‖) :=
    ((hd_cd.of_le (by simp)).continuous_gradient one_ne_zero).norm
  have hc₁_ex : ∃ c₁ > 0, ∀ y ∈ frontier Ω, c₁ ≤ ‖gradient d y‖ := by
    by_cases hne : (frontier Ω).Nonempty
    · obtain ⟨y_min, hy_min, hmin⟩ := hfr_comp.exists_isMinOn hne hcont_gn.continuousOn
      exact ⟨‖gradient d y_min‖, hgrad_pos_fr y_min hy_min, fun y hy ↦ isMinOn_iff.mp hmin y hy⟩
    · exact ⟨1, zero_lt_one, fun y hy ↦ (hne ⟨y, hy⟩).elim⟩
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := hc₁_ex
  let W₀ : Set (EuclideanSpace ℝ (Fin m)) := W_cov ∩ {y | c₁ / 2 < ‖gradient d y‖}
  have hW₀_open : IsOpen W₀ := hW_cov_open.inter (isOpen_lt continuous_const hcont_gn)
  have hfr_sub_W₀ : frontier Ω ⊆ W₀ := fun y hy ↦
    ⟨hF_cov hy, by change c₁ / 2 < ‖gradient d y‖; linarith [hc₁_le y hy]⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_thickening_closure_subset_of_isCompact hfr_comp hW₀_open
    hfr_sub_W₀
  let S : Set (EuclideanSpace ℝ (Fin m)) := closure Ω ∩ frontier (thickening ρ (frontier Ω))
  have hS_comp : IsCompact S :=
    hΩ.isCompact_closure.of_isClosed_subset (isClosed_closure.inter isClosed_frontier)
      inter_subset_left
  have hS_pos : ∀ y ∈ S, 0 < d y := fun y hy ↦ by
    have hyW₀ : y ∈ W₀ := hρ_sub (frontier_subset_closure hy.2)
    have hy_not_fr : y ∉ frontier Ω := fun hfr ↦
      hy.2.2 (by rw [isOpen_thickening.interior_eq]; exact self_subset_thickening hρ_pos _ hfr)
    have hyΩ : y ∈ Ω := by
      have : y ∈ closure Ω \ frontier Ω := ⟨hy.1, hy_not_fr⟩
      rwa [closure_sdiff_frontier, hΩ.isOpen.interior_eq] at this
    exact hW_cov_pos y ⟨hyW₀.1, hyΩ⟩
  have hm₀_ex : ∃ m₀ > 0, ∀ y ∈ S, m₀ ≤ d y := by
    by_cases hne : S.Nonempty
    · obtain ⟨y_min, hy_min, hmin⟩ := hS_comp.exists_isMinOn hne hd_cd.continuous.continuousOn
      exact ⟨d y_min, hS_pos y_min hy_min, fun y hy ↦ isMinOn_iff.mp hmin y hy⟩
    · exact ⟨1, zero_lt_one, fun y hy ↦ (hne ⟨y, hy⟩).elim⟩
  obtain ⟨m₀, hm₀_pos, hm₀_le⟩ := hm₀_ex
  exact ⟨d, W₀, C_d, C_g, C_Δ, c₁, ρ, m₀, hd_cd, hC_d, hC_g, hC_Δ, hc₁_pos, hρ_pos, hm₀_pos,
    hbounds, hd_fr, hW₀_open, hfr_sub_W₀, hρ_sub, fun y hy ↦ hy.2.le,
    fun y hy ↦ hW_cov_pos y ⟨hy.1.1, hy.2⟩, hm₀_le⟩

end SmoothCollarFunction

end TauCeti.PDE

end
