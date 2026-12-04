/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# First- and Second-Order Feynman–Hellmann Perturbation Identities

First- and second-order Feynman–Hellmann eigenvalue derivative formulas and two-state spectral
splitting decomposition for $C^2$ one-parameter families of self-adjoint operators on complex
Hilbert spaces.

## Main declarations

* `LinearMap.IsSymmetric.HasReducedResolvent` and
  `LinearMap.IsSymmetric.HasTwoVecReducedResolvent`: reduced resolvents $(H - E I)^{-1}$ on the
  orthogonal complement of one or two eigenvectors.
* `LinearMap.IsSymmetric.feynmanHellmann_first`: first-order Feynman–Hellmann identity
  $E'(\theta) = \langle \psi(\theta), H'(\theta) \psi(\theta) \rangle$.
* `LinearMap.IsSymmetric.feynmanHellmann_second`: second-order Feynman–Hellmann identity
  $E''(\theta) = \langle \psi, H'' \psi \rangle - 2 \langle H' \psi, G^\perp(E) H' \psi \rangle$.
* `LinearMap.IsSymmetric.reducedResolvent_split_second_eigenvector`: spectral splitting
  $\langle v, G^\perp(E) v \rangle = -\frac{|\langle \Psi, v \rangle|^2}{E - \mathcal{E}} + \langle
  v, G^{\perp\perp}(E) v \rangle$.
* `LinearMap.IsSymmetric.feynmanHellmann_twoByTwo_witness`: concrete $2 \times 2$ witness.
-/

public section

noncomputable section

open Filter
open scoped InnerProductSpace Matrix Topology

namespace LinearMap

namespace IsSymmetric

section OrthogonalResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Reduced resolvent `G^⊥(E)` on `(ℂ ∙ ψ)ᗮ`, acting as `0` on `ℂ ∙ ψ` and inverting `(H - E I)`
on `(ℂ ∙ ψ)ᗮ`. -/
@[expose]
def HasReducedResolvent (H : E →L[ℂ] E) (E₀ : ℝ) (ψ : E) (R : E →L[ℂ] E) : Prop :=
  R ψ = 0 ∧
    (∀ w : E, ⟪ψ, R w⟫_ℂ = 0) ∧
    (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → (H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) (R w) = w) ∧
    (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → R ((H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) w) = w)

theorem hasReducedResolvent_def (H : E →L[ℂ] E) (E₀ : ℝ) (ψ : E) (R : E →L[ℂ] E) :
    HasReducedResolvent H E₀ ψ R =
      (R ψ = 0 ∧
        (∀ w : E, ⟪ψ, R w⟫_ℂ = 0) ∧
        (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → (H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) (R w) = w) ∧
        (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → R ((H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) w) = w)) :=
  rfl

@[simp]
theorem hasReducedResolvent_iff (H : E →L[ℂ] E) (E₀ : ℝ) (ψ : E) (R : E →L[ℂ] E) :
    HasReducedResolvent H E₀ ψ R ↔
      R ψ = 0 ∧
        (∀ w : E, ⟪ψ, R w⟫_ℂ = 0) ∧
        (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → (H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) (R w) = w) ∧
        (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → R ((H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) w) = w) :=
  Iff.rfl

/-- Two-vector reduced resolvent `G^{⊥⊥}(E)` on `(ℂ ∙ ψ ⊔ ℂ ∙ Ψ)ᗮ`, acting as `0` on `span{ψ, Ψ}`
and inverting `(H - E I)` on `(ℂ ∙ ψ ⊔ ℂ ∙ Ψ)ᗮ`. -/
@[expose]
def HasTwoVecReducedResolvent (H : E →L[ℂ] E) (E₀ : ℝ) (ψ Ψ : E) (R₂ : E →L[ℂ] E) : Prop :=
  R₂ ψ = 0 ∧
    R₂ Ψ = 0 ∧
    (∀ w : E, ⟪ψ, R₂ w⟫_ℂ = 0 ∧ ⟪Ψ, R₂ w⟫_ℂ = 0) ∧
    (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → ⟪Ψ, w⟫_ℂ = 0 →
      (H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) (R₂ w) = w) ∧
    (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → ⟪Ψ, w⟫_ℂ = 0 →
      R₂ ((H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) w) = w)

theorem hasTwoVecReducedResolvent_def (H : E →L[ℂ] E) (E₀ : ℝ) (ψ Ψ : E) (R₂ : E →L[ℂ] E) :
    HasTwoVecReducedResolvent H E₀ ψ Ψ R₂ =
      (R₂ ψ = 0 ∧
        R₂ Ψ = 0 ∧
        (∀ w : E, ⟪ψ, R₂ w⟫_ℂ = 0 ∧ ⟪Ψ, R₂ w⟫_ℂ = 0) ∧
        (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → ⟪Ψ, w⟫_ℂ = 0 →
          (H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) (R₂ w) = w) ∧
        (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → ⟪Ψ, w⟫_ℂ = 0 →
          R₂ ((H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) w) = w)) :=
  rfl

@[simp]
theorem hasTwoVecReducedResolvent_iff (H : E →L[ℂ] E) (E₀ : ℝ) (ψ Ψ : E) (R₂ : E →L[ℂ] E) :
    HasTwoVecReducedResolvent H E₀ ψ Ψ R₂ ↔
      R₂ ψ = 0 ∧
        R₂ Ψ = 0 ∧
        (∀ w : E, ⟪ψ, R₂ w⟫_ℂ = 0 ∧ ⟪Ψ, R₂ w⟫_ℂ = 0) ∧
        (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → ⟪Ψ, w⟫_ℂ = 0 →
          (H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) (R₂ w) = w) ∧
        (∀ w : E, ⟪ψ, w⟫_ℂ = 0 → ⟪Ψ, w⟫_ℂ = 0 →
          R₂ ((H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E) w) = w) :=
  Iff.rfl

private lemma isSelfAdjoint_of_hasDerivAt [CompleteSpace E] {H : ℝ → E →L[ℂ] E} {H' : E →L[ℂ] E}
    {θ : ℝ} (hH_sa : ∀ᶠ t in 𝓝 θ, IsSelfAdjoint (H t))
    (hH_deriv : HasDerivAt H H' θ) :
    IsSelfAdjoint H' := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine (ContinuousLinearMap.eq_adjoint_iff H' H' |>.mpr fun x y ↦ ?_).symm
  have hLx : HasDerivAt (fun t : ℝ ↦ H t x) (H' x) θ :=
    ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt θ hH_deriv
  have hRy : HasDerivAt (fun t : ℝ ↦ H t y) (H' y) θ :=
    ((ContinuousLinearMap.apply ℂ E y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt θ hH_deriv
  have hd_left : HasDerivAt (fun t : ℝ ↦ ⟪H t x, y⟫_ℂ) ⟪H' x, y⟫_ℂ θ :=
    (hLx.inner ℂ (hasDerivAt_const θ y)).congr_deriv (by simp)
  have hd_right : HasDerivAt (fun t : ℝ ↦ ⟪x, H t y⟫_ℂ) ⟪x, H' y⟫_ℂ θ :=
    ((hasDerivAt_const θ x).inner ℂ hRy).congr_deriv (by simp)
  have hev : (fun t : ℝ ↦ ⟪x, H t y⟫_ℂ) =ᶠ[𝓝 θ] fun t : ℝ ↦ ⟪H t x, y⟫_ℂ := by
    filter_upwards [hH_sa] with t ht
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ht.star_eq]
  exact (hd_left.congr_of_eventuallyEq hev).unique hd_right

private lemma hasDerivAt_clm_apply_real {H : ℝ → E →L[ℂ] E} {H' : E →L[ℂ] E}
    {ψ : ℝ → E} {ψ' : E} {θ : ℝ}
    (hH : HasDerivAt H H' θ) (hψ : HasDerivAt ψ ψ' θ) :
    HasDerivAt (fun t : ℝ ↦ H t (ψ t)) (H θ ψ' + H' (ψ θ)) θ := by
  let f : (E →L[ℂ] E) →L[ℝ] E →L[ℝ] E :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A.restrictScalars ℝ
        map_add' := fun A B ↦ by ext v; rfl
        map_smul' := fun c A ↦ by ext v; rfl }
      1
      fun A ↦ by
        rw [one_mul, ContinuousLinearMap.opNorm_le_iff (norm_nonneg A)]
        intro v
        exact ContinuousLinearMap.le_opNorm A v
  have hfH : HasDerivAt (fun t : ℝ ↦ (H t).restrictScalars ℝ) (H'.restrictScalars ℝ) θ :=
    f.hasFDerivAt.comp_hasDerivAt θ hH
  simpa [add_comm] using hfH.clm_apply hψ

/-- **First-Order Feynman–Hellmann Identity**:
If `H θ` is self-adjoint, `HasDerivAt H H' θ`, `HasDerivAt ψ ψ' θ`, `HasDerivAt E_eig E' θ`,
`‖ψ θ‖ = 1`, and `H t (ψ t) = (E_eig t : ℂ) • ψ t` near `θ`, then
`(E' : ℂ) = ⟪ψ θ, H' (ψ θ)⟫_ℂ` and `E' = RCLike.re ⟪ψ θ, H' (ψ θ)⟫_ℂ`. -/
theorem feynmanHellmann_first [CompleteSpace E] {H : ℝ → E →L[ℂ] E} {H' : E →L[ℂ] E}
    {ψ : ℝ → E} {ψ' : E} {E_eig : ℝ → ℝ} {E' : ℝ} {θ : ℝ}
    (hH_sa : IsSelfAdjoint (H θ))
    (hH_deriv : HasDerivAt H H' θ)
    (hψ_deriv : HasDerivAt ψ ψ' θ)
    (hE_deriv : HasDerivAt E_eig E' θ)
    (hnorm : ‖ψ θ‖ = 1)
    (heig : ∀ᶠ t in 𝓝 θ, H t (ψ t) = (E_eig t : ℂ) • ψ t) :
    (E' : ℂ) = ⟪ψ θ, H' (ψ θ)⟫_ℂ ∧ E' = RCLike.re ⟪ψ θ, H' (ψ θ)⟫_ℂ := by
  have heig0 : H θ (ψ θ) = (E_eig θ : ℂ) • ψ θ := heig.self_of_nhds
  have hprod : HasDerivAt (fun t : ℝ ↦ H t (ψ t)) (H θ ψ' + H' (ψ θ)) θ :=
    hasDerivAt_clm_apply_real hH_deriv hψ_deriv
  have hrhs : HasDerivAt (fun t : ℝ ↦ (E_eig t : ℂ) • ψ t)
      ((E_eig θ : ℂ) • ψ' + (E' : ℂ) • ψ θ) θ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hE_deriv).smul hψ_deriv
  have hderiv_eq : H θ ψ' + H' (ψ θ) = (E_eig θ : ℂ) • ψ' + (E' : ℂ) • ψ θ :=
    hprod.unique (hrhs.congr_of_eventuallyEq heig)
  have hinner := congrArg (fun v : E ↦ ⟪ψ θ, v⟫_ℂ) hderiv_eq
  simp only [inner_add_right, inner_smul_right] at hinner
  have hsym : ⟪ψ θ, H θ ψ'⟫_ℂ = (E_eig θ : ℂ) * ⟪ψ θ, ψ'⟫_ℂ := by
    have hadj : ⟪ψ θ, H θ ψ'⟫_ℂ = ⟪(ContinuousLinearMap.adjoint (H θ)) (ψ θ), ψ'⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (H θ) ψ' (ψ θ)).symm
    rw [hadj, ← ContinuousLinearMap.star_eq_adjoint, hH_sa.star_eq, heig0, inner_smul_left,
      Complex.conj_ofReal]
  have hpsi_norm : ⟪ψ θ, ψ θ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  rw [hsym, hpsi_norm, mul_one] at hinner
  have hC : (E' : ℂ) = ⟪ψ θ, H' (ψ θ)⟫_ℂ := (add_left_cancel hinner).symm
  refine ⟨hC, ?_⟩
  simp [← hC]

/-- **Second-Order Feynman–Hellmann Identity**:
Under $C^2$ parametrization near `θ` with self-adjoint `H t`, unit eigenfunction `ψ t`,
and reduced resolvent `R` of `H θ` at `E_eig θ` along `ψ θ`,
`(E'' : ℂ) = ⟪ψ θ, H'' θ (ψ θ)⟫_ℂ - 2 * ⟪H' θ (ψ θ), R (H' θ (ψ θ))⟫_ℂ` and
`E'' = RCLike.re ⟪ψ θ, H'' θ (ψ θ)⟫_ℂ - 2 * RCLike.re ⟪H' θ (ψ θ), R (H' θ (ψ θ))⟫_ℂ`. -/
theorem feynmanHellmann_second [CompleteSpace E] {H : ℝ → E →L[ℂ] E} {H' H'' : ℝ → E →L[ℂ] E}
    {ψ ψ' : ℝ → E} {ψ'' : E} {E_eig E' : ℝ → ℝ} {E'' : ℝ} {θ : ℝ}
    {R : E →L[ℂ] E}
    (hH_sa : ∀ᶠ t in 𝓝 θ, IsSelfAdjoint (H t))
    (hH_deriv : ∀ᶠ t in 𝓝 θ, HasDerivAt H (H' t) t)
    (hH'_deriv : HasDerivAt H' (H'' θ) θ)
    (hψ_deriv : ∀ᶠ t in 𝓝 θ, HasDerivAt ψ (ψ' t) t)
    (hψ'_deriv : HasDerivAt ψ' ψ'' θ)
    (hE_deriv : ∀ᶠ t in 𝓝 θ, HasDerivAt E_eig (E' t) t)
    (hE'_deriv : HasDerivAt E' E'' θ)
    (hnorm : ∀ᶠ t in 𝓝 θ, ‖ψ t‖ = 1)
    (heig : ∀ᶠ t in 𝓝 θ, H t (ψ t) = (E_eig t : ℂ) • ψ t)
    (hR : HasReducedResolvent (H θ) (E_eig θ) (ψ θ) R) :
    (E'' : ℂ) = ⟪ψ θ, H'' θ (ψ θ)⟫_ℂ - 2 * ⟪H' θ (ψ θ), R (H' θ (ψ θ))⟫_ℂ ∧
      E'' = RCLike.re ⟪ψ θ, H'' θ (ψ θ)⟫_ℂ - 2 * RCLike.re ⟪H' θ (ψ θ), R (H' θ (ψ θ))⟫_ℂ := by
  have _ := hψ'_deriv
  have hH0_sa : IsSelfAdjoint (H θ) := hH_sa.self_of_nhds
  have hH'0_sa : IsSelfAdjoint (H' θ) :=
    isSelfAdjoint_of_hasDerivAt hH_sa hH_deriv.self_of_nhds
  have hE1_ev : ∀ᶠ t in 𝓝 θ, (E' t : ℂ) = ⟪ψ t, H' t (ψ t)⟫_ℂ := by
    have hev_nhds : ∀ᶠ t in 𝓝 θ, ∀ᶠ s in 𝓝 t, H s (ψ s) = (E_eig s : ℂ) • ψ s :=
      eventually_eventually_nhds.mpr heig
    filter_upwards [hH_sa, hH_deriv, hψ_deriv, hE_deriv, hnorm, hev_nhds] with
      t ht_sa ht_H ht_ψ ht_E ht_norm ht_eig
    exact (feynmanHellmann_first ht_sa ht_H ht_ψ ht_E ht_norm ht_eig).1
  have hψ_d0 : HasDerivAt ψ (ψ' θ) θ := hψ_deriv.self_of_nhds
  have hclm : HasDerivAt (fun t : ℝ ↦ H' t (ψ t)) (H' θ (ψ' θ) + H'' θ (ψ θ)) θ :=
    hasDerivAt_clm_apply_real hH'_deriv hψ_d0
  have hd_inner : HasDerivAt (fun t : ℝ ↦ ⟪ψ t, H' t (ψ t)⟫_ℂ)
      (⟪ψ θ, H' θ (ψ' θ) + H'' θ (ψ θ)⟫_ℂ + ⟪ψ' θ, H' θ (ψ θ)⟫_ℂ) θ :=
    hψ_d0.inner ℂ hclm
  have hd_E' : HasDerivAt (fun t : ℝ ↦ (E' t : ℂ)) (E'' : ℂ) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hE'_deriv
  have hE2_raw : (E'' : ℂ) =
      ⟪ψ θ, H'' θ (ψ θ)⟫_ℂ + ⟪ψ θ, H' θ (ψ' θ)⟫_ℂ + ⟪ψ' θ, H' θ (ψ θ)⟫_ℂ := by
    have h1 := hd_E'.unique (hd_inner.congr_of_eventuallyEq hE1_ev)
    rw [inner_add_right] at h1
    linear_combination h1
  have hsym_H' : ⟪ψ θ, H' θ (ψ' θ)⟫_ℂ = ⟪H' θ (ψ θ), ψ' θ⟫_ℂ := by
    have hadj := ContinuousLinearMap.adjoint_inner_left (H' θ) (ψ' θ) (ψ θ)
    rw [← ContinuousLinearMap.star_eq_adjoint, hH'0_sa.star_eq] at hadj
    exact hadj.symm
  have hprod := hasDerivAt_clm_apply_real hH_deriv.self_of_nhds hψ_d0
  have hrhs := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hE_deriv.self_of_nhds).smul hψ_d0
  have hderiv_eq : H θ (ψ' θ) + H' θ (ψ θ) = (E_eig θ : ℂ) • ψ' θ + (E' θ : ℂ) • ψ θ :=
    hprod.unique (hrhs.congr_of_eventuallyEq heig)
  have hT_psi' : (H θ - (E_eig θ : ℂ) • ContinuousLinearMap.id ℂ E) (ψ' θ) =
      -(H' θ (ψ θ) - (E' θ : ℂ) • ψ θ) := by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    calc H θ (ψ' θ) - (E_eig θ : ℂ) • ψ' θ
        = (H θ (ψ' θ) + H' θ (ψ θ)) - (E_eig θ : ℂ) • ψ' θ - H' θ (ψ θ) := by abel
      _ = ((E_eig θ : ℂ) • ψ' θ + (E' θ : ℂ) • ψ θ) - (E_eig θ : ℂ) • ψ' θ -
            H' θ (ψ θ) := by rw [hderiv_eq]
      _ = -(H' θ (ψ θ) - (E' θ : ℂ) • ψ θ) := by abel
  have h1_norm : ∀ᶠ t in 𝓝 θ, ⟪ψ t, ψ t⟫_ℂ = (1 : ℂ) := by
    filter_upwards [hnorm] with t ht
    rw [inner_self_eq_norm_sq_to_K, ht]
    norm_num
  have hd_n :=
    (hψ_d0.inner ℂ hψ_d0).unique ((hasDerivAt_const θ (1 : ℂ)).congr_of_eventuallyEq h1_norm)
  have hre_zero : (⟪ψ θ, ψ' θ⟫_ℂ).re = 0 := by
    have hconj : ⟪ψ' θ, ψ θ⟫_ℂ = starRingEnd ℂ ⟪ψ θ, ψ' θ⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hconj, Complex.add_conj] at hd_n
    have hre0 : 2 * (⟪ψ θ, ψ' θ⟫_ℂ).re = 0 :=
      Complex.ofReal_eq_zero.mp (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using hd_n)
    linarith
  have hpsi_norm : ⟪ψ θ, ψ θ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm.self_of_nhds]
    norm_num
  have h_perp_rhs : ⟪ψ θ, H' θ (ψ θ) - (E' θ : ℂ) • ψ θ⟫_ℂ = 0 := by
    have hE10 := (feynmanHellmann_first hH0_sa hH_deriv.self_of_nhds hψ_d0 hE_deriv.self_of_nhds
      hnorm.self_of_nhds heig).1
    rw [inner_sub_right, inner_smul_right, hpsi_norm, mul_one, ← hE10, sub_self]
  have hR_rhs : R (H' θ (ψ θ) - (E' θ : ℂ) • ψ θ) = R (H' θ (ψ θ)) := by
    rw [map_sub, map_smul, hR.1, smul_zero, sub_zero]
  have hpsi'_decomp : ψ' θ = ⟪ψ θ, ψ' θ⟫_ℂ • ψ θ - R (H' θ (ψ θ)) := by
    set w : E := ψ' θ - ⟪ψ θ, ψ' θ⟫_ℂ • ψ θ
    have hw_perp : ⟪ψ θ, w⟫_ℂ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right]
      rw [hpsi_norm, mul_one, sub_self]
    have heig0 : H θ (ψ θ) = (E_eig θ : ℂ) • ψ θ := heig.self_of_nhds
    have hTw : (H θ - (E_eig θ : ℂ) • ContinuousLinearMap.id ℂ E) w =
        -(H' θ (ψ θ) - (E' θ : ℂ) • ψ θ) := by
      simp only [w, map_sub, map_smul, sub_apply, smul_apply, ContinuousLinearMap.id_apply, heig0,
        sub_self, smul_zero, sub_zero]
      exact hT_psi'
    have hRw := hR.2.2.2 w hw_perp
    rw [hTw, map_neg, hR_rhs] at hRw
    calc ψ' θ = ⟪ψ θ, ψ' θ⟫_ℂ • ψ θ + w := by dsimp [w]; abel
      _ = ⟪ψ θ, ψ' θ⟫_ℂ • ψ θ + (-R (H' θ (ψ θ))) := by rw [← hRw]
      _ = ⟪ψ θ, ψ' θ⟫_ℂ • ψ θ - R (H' θ (ψ θ)) := by abel
  have hterm1 : ⟪ψ θ, H' θ (ψ' θ)⟫_ℂ =
      ⟪ψ θ, ψ' θ⟫_ℂ * (E' θ : ℂ) - ⟪H' θ (ψ θ), R (H' θ (ψ θ))⟫_ℂ := by
    conv_lhs => rw [hsym_H', hpsi'_decomp, inner_sub_right, inner_smul_right]
    have h1 : ⟪H' θ (ψ θ), ψ θ⟫_ℂ = (E' θ : ℂ) := by
      have hE10 := (feynmanHellmann_first hH0_sa hH_deriv.self_of_nhds hψ_d0 hE_deriv.self_of_nhds
        hnorm.self_of_nhds heig).1
      rw [← inner_conj_symm, ← hE10, Complex.conj_ofReal]
    rw [h1, mul_comm]
  have hterm2 : ⟪ψ' θ, H' θ (ψ θ)⟫_ℂ =
      starRingEnd ℂ ⟪ψ θ, ψ' θ⟫_ℂ * (E' θ : ℂ) - ⟪R (H' θ (ψ θ)), H' θ (ψ θ)⟫_ℂ := by
    conv_lhs => rw [hpsi'_decomp, inner_sub_left, inner_smul_left]
    have hE10 := (feynmanHellmann_first hH0_sa hH_deriv.self_of_nhds hψ_d0 hE_deriv.self_of_nhds
      hnorm.self_of_nhds heig).1
    rw [← hE10]
  have hsum_orth : ⟪ψ θ, ψ' θ⟫_ℂ + starRingEnd ℂ ⟪ψ θ, ψ' θ⟫_ℂ = 0 := by
    rw [Complex.add_conj, hre_zero, mul_zero, Complex.ofReal_zero]
  have hres_symm : ⟪R (H' θ (ψ θ)), H' θ (ψ θ)⟫_ℂ = ⟪H' θ (ψ θ), R (H' θ (ψ θ))⟫_ℂ := by
    set u : E := H' θ (ψ θ) - (E' θ : ℂ) • ψ θ
    have hu_perp : ⟪ψ θ, u⟫_ℂ = 0 := h_perp_rhs
    have hRu : R u = R (H' θ (ψ θ)) := hR_rhs
    have hTRu : (H θ - (E_eig θ : ℂ) • ContinuousLinearMap.id ℂ E) (R u) = u := hR.2.2.1 u hu_perp
    have h_sa_diff : IsSelfAdjoint (H θ - (E_eig θ : ℂ) • ContinuousLinearMap.id ℂ E) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff']
      refine (ContinuousLinearMap.eq_adjoint_iff _ _ |>.mpr fun x y ↦ ?_).symm
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hH0_adj : ⟪H θ x, y⟫_ℂ = ⟪x, H θ y⟫_ℂ := by
        have := ContinuousLinearMap.adjoint_inner_right (H θ) x y
        rw [← ContinuousLinearMap.star_eq_adjoint, hH0_sa.star_eq] at this
        exact this.symm
      rw [hH0_adj]
    have hadj := ContinuousLinearMap.adjoint_inner_right
      (H θ - (E_eig θ : ℂ) • ContinuousLinearMap.id ℂ E) (R u) (R u)
    rw [← ContinuousLinearMap.star_eq_adjoint, h_sa_diff.star_eq, hTRu] at hadj
    have h1 : ⟪R (H' θ (ψ θ)), u⟫_ℂ = ⟪R (H' θ (ψ θ)), H' θ (ψ θ)⟫_ℂ := by
      simp only [u, inner_sub_right, inner_smul_right]
      have horth : ⟪R (H' θ (ψ θ)), ψ θ⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hR.2.1, map_zero]
      rw [horth, mul_zero, sub_zero]
    have h2 : ⟪u, R (H' θ (ψ θ))⟫_ℂ = ⟪H' θ (ψ θ), R (H' θ (ψ θ))⟫_ℂ := by
      simp only [u, inner_sub_left, inner_smul_left, hR.2.1, mul_zero, sub_zero]
    rw [hRu] at hadj
    rw [← h1, ← h2]
    exact hadj
  have hC : (E'' : ℂ) = ⟪ψ θ, H'' θ (ψ θ)⟫_ℂ - 2 * ⟪H' θ (ψ θ), R (H' θ (ψ θ))⟫_ℂ := by
    rw [hE2_raw, hterm1, hterm2, hres_symm]
    have hcancel :
        ⟪ψ θ, ψ' θ⟫_ℂ * (E' θ : ℂ) + starRingEnd ℂ ⟪ψ θ, ψ' θ⟫_ℂ * (E' θ : ℂ) = 0 := by
      rw [← add_mul, hsum_orth, zero_mul]
    linear_combination hcancel
  refine ⟨hC, ?_⟩
  have hre_eq := congrArg Complex.re hC
  simpa using hre_eq

/-- **Two-State Spectral Splitting of the Reduced Resolvent**:
If `ψ, Ψ` are orthonormal with `H Ψ = (mathcalE : ℂ) • Ψ` (`mathcalE ≠ E₀`), then for any
`v : E`,
`⟪v, R v⟫_ℂ = -((‖⟪Ψ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((E₀ - mathcalE : ℝ) : ℂ) + ⟪v, R₂ v⟫_ℂ`. -/
theorem reducedResolvent_split_second_eigenvector
    {H : E →L[ℂ] E} {E₀ mathcalE : ℝ} {ψ Ψ : E} {R R₂ : E →L[ℂ] E}
    (hne : mathcalE ≠ E₀)
    (hψ_norm : ‖ψ‖ = 1)
    (hΨ_norm : ‖Ψ‖ = 1)
    (hΨ_orth : ⟪ψ, Ψ⟫_ℂ = 0)
    (hΨ_eig : H Ψ = (mathcalE : ℂ) • Ψ)
    (hR : HasReducedResolvent H E₀ ψ R)
    (hR₂ : HasTwoVecReducedResolvent H E₀ ψ Ψ R₂)
    (v : E) :
    ⟪v, R v⟫_ℂ =
      -((‖⟪Ψ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((E₀ - mathcalE : ℝ) : ℂ) + ⟪v, R₂ v⟫_ℂ := by
  let T : E →L[ℂ] E := H - (E₀ : ℂ) • ContinuousLinearMap.id ℂ E
  have hTΨ : T Ψ = ((mathcalE - E₀ : ℝ) : ℂ) • Ψ := by
    simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, hΨ_eig]
    push_cast
    module
  have hRΨ : R Ψ = ((mathcalE - E₀ : ℝ) : ℂ)⁻¹ • Ψ := by
    have hnz : ((mathcalE - E₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    have h1 := hR.2.2.2 Ψ hΨ_orth
    rw [hTΨ, map_smul] at h1
    have h2 := congrArg (fun z : E ↦ ((mathcalE - E₀ : ℝ) : ℂ)⁻¹ • z) h1
    rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h2
    exact h2
  set c_ψ : ℂ := ⟪ψ, v⟫_ℂ
  set c_Ψ : ℂ := ⟪Ψ, v⟫_ℂ
  set w : E := v - c_ψ • ψ - c_Ψ • Ψ
  have hψ_inner : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ_norm]
    norm_num
  have hΨ_inner : ⟪Ψ, Ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΨ_norm]
    norm_num
  have hΨψ_orth : ⟪Ψ, ψ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hΨ_orth, map_zero]
  have hw_ψ : ⟪ψ, w⟫_ℂ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hψ_inner, hΨ_orth, mul_one, mul_zero, sub_zero]
    exact sub_self c_ψ
  have hw_Ψ : ⟪Ψ, w⟫_ℂ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hΨ_inner, hΨψ_orth, mul_one, mul_zero,
      sub_zero]
    exact sub_self c_Ψ
  have hRw_eq : R w = R₂ w := by
    have hTR : T (R w - R₂ w) = 0 := by
      rw [map_sub, hR.2.2.1 w hw_ψ, hR₂.2.2.2.1 w hw_ψ hw_Ψ, sub_self]
    have hperp : ⟪ψ, R w - R₂ w⟫_ℂ = 0 := by
      rw [inner_sub_right, hR.2.1 w, (hR₂.2.2.1 w).1, sub_zero]
    have hinv := hR.2.2.2 (R w - R₂ w) hperp
    rw [hTR, map_zero] at hinv
    exact sub_eq_zero.mp hinv.symm
  have hv_eq : v = c_ψ • ψ + c_Ψ • Ψ + w := by
    dsimp [w]
    module
  have hRv : R v = c_Ψ • (((mathcalE - E₀ : ℝ) : ℂ)⁻¹ • Ψ) + R₂ w := by
    conv_lhs => rw [hv_eq]
    rw [map_add, map_add, map_smul, map_smul, hR.1, smul_zero, zero_add, hRΨ, hRw_eq]
  have hR₂v : R₂ v = R₂ w := by
    conv_lhs => rw [hv_eq]
    rw [map_add, map_add, map_smul, map_smul, hR₂.1, hR₂.2.1, smul_zero, smul_zero, zero_add,
      zero_add]
  have hv_RΨ : ⟪v, Ψ⟫_ℂ = starRingEnd ℂ c_Ψ := by
    rw [← inner_conj_symm]
  have hv_R₂w : ⟪v, R₂ w⟫_ℂ = ⟪v, R₂ v⟫_ℂ := by rw [hR₂v]
  rw [hRv, inner_add_right, inner_smul_right, inner_smul_right, hv_RΨ, hv_R₂w]
  have hnorm_sq : ((‖c_Ψ‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ c_Ψ * c_Ψ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have hdenom : -((mathcalE - E₀ : ℝ) : ℂ) = ((E₀ - mathcalE : ℝ) : ℂ) := by
    push_cast; ring
  rw [hnorm_sq, ← hdenom]
  ring

/-- **Concrete $2 \times 2$ Feynman–Hellmann Witness**:
For $H(\theta) = \mathrm{diag}(\theta, -\theta)$ on $\mathbb{C}^2$ at $\theta = 1$,
$\psi(\theta) = e_0$ has $E(\theta) = \theta$ with $E'(1) = 1$, $E''(1) = 0$, and the reduced
resolvent $R = \mathrm{diag}(0, (1 - (-1))^{-1})$ satisfies `HasReducedResolvent` and both
Feynman–Hellmann identities. -/
theorem feynmanHellmann_twoByTwo_witness :
    let H : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun θ ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(θ : ℂ), (-θ : ℂ)])
    let H' : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun _ ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)])
    let H'' : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun _ ↦ 0
    let ψ : ℝ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℂ 0
    let R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(0 : ℂ), (-2 : ℂ)⁻¹])
    HasReducedResolvent (H 1) 1 (ψ 1) R ∧
      ((1 : ℝ) : ℂ) = ⟪ψ 1, H' 1 (ψ 1)⟫_ℂ ∧
      ((0 : ℝ) : ℂ) = ⟪ψ 1, H'' 1 (ψ 1)⟫_ℂ - 2 * ⟪H' 1 (ψ 1), R (H' 1 (ψ 1))⟫_ℂ := by
  intro H H' H'' ψ R
  have hR_eval : ∀ (v : EuclideanSpace ℂ (Fin 2)),
      R v = WithLp.toLp 2 ![0, (-2 : ℂ)⁻¹ * v 1] := fun v ↦ by
    ext j
    have h1 : (R v) j = (Matrix.diagonal ![(0 : ℂ), (-2 : ℂ)⁻¹] *ᵥ WithLp.ofLp v) j := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(0 : ℂ), (-2 : ℂ)⁻¹]) v) j = _
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toLpLin_apply (p := 2) (q := 2)]
    rw [h1]
    fin_cases j <;> simp [Matrix.mulVec_diagonal]
  have hH_eval : ∀ (v : EuclideanSpace ℂ (Fin 2)),
      H 1 v = WithLp.toLp 2 ![v 0, -v 1] := fun v ↦ by
    ext j
    have h1 : (H 1 v) j = (Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)] *ᵥ WithLp.ofLp v) j := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)]) v) j = _
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toLpLin_apply (p := 2) (q := 2)]
    rw [h1]
    fin_cases j <;> simp [Matrix.mulVec_diagonal]
  have hH'_eval : ∀ (v : EuclideanSpace ℂ (Fin 2)),
      H' 1 v = WithLp.toLp 2 ![v 0, -v 1] := fun v ↦ by
    ext j
    have h1 : (H' 1 v) j = (Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)] *ᵥ WithLp.ofLp v) j := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)]) v) j = _
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toLpLin_apply (p := 2) (q := 2)]
    rw [h1]
    fin_cases j <;> simp [Matrix.mulVec_diagonal]
  have hR : HasReducedResolvent (H 1) 1 (ψ 1) R := by
    refine ⟨?_, fun w ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · ext j; fin_cases j <;> simp [hR_eval, ψ, EuclideanSpace.basisFun_apply]
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, ψ, EuclideanSpace.basisFun_apply,
        RCLike.inner_apply, hR_eval]
      simp
    · have hw0 : w 0 = 0 := by
        simpa [PiLp.inner_apply, Fin.sum_univ_two, ψ, EuclideanSpace.basisFun_apply] using hw
      ext j; fin_cases j
      · simp [hH_eval, hR_eval, hw0]
      · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
          PiLp.smul_apply, hH_eval, hR_eval, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          smul_eq_mul]
        norm_num
        ring
    · have hw0 : w 0 = 0 := by
        simpa [PiLp.inner_apply, Fin.sum_univ_two, ψ, EuclideanSpace.basisFun_apply] using hw
      ext j; fin_cases j
      · simp only [hR_eval, WithLp.ofLp_toLp]
        change (WithLp.toLp 2 ![0, (-2 : ℂ)⁻¹ * ((H 1 - (1 : ℂ) • ContinuousLinearMap.id ℂ
          (EuclideanSpace ℂ (Fin 2))) w) 1]) 0 = w 0
        exact hw0.symm
      · simp only [hR_eval, sub_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
          PiLp.smul_apply, hH_eval, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          smul_eq_mul]
        norm_num
        ring
  refine ⟨hR, ?_, ?_⟩
  · simp [hH'_eval, ψ, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  · simp [hH'_eval, H'', hR_eval, ψ, EuclideanSpace.basisFun_apply, PiLp.inner_apply]

end OrthogonalResolvent

end IsSymmetric

end LinearMap

end
end
