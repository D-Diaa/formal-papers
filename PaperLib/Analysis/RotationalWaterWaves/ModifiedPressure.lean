module

public import PaperLib.Analysis.RotationalWaterWaves.StreamFormulation
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Constantin–Strauss Modified Pressure and Bochner–Laplacian Identities

This module introduces Euclidean planar fluid domains (`euclidFluidDomain`,
`closedEuclidFluidDomain`), relative kinetic energy density, Constantin–Strauss modified pressure,
physical stream pressure, and the upward unit free-surface normal on `EuclideanSpace ℝ (Fin 2)`, and
establishes the exact Bochner–Laplacian identities and subharmonic/superharmonic sign properties for
$C^3$ solutions of the vorticity equation $\Delta \Psi = -\gamma(\Psi)$.

## Main declarations

- `WaterWave.planarPoint`, `WaterWave.planarEquivProd`, `WaterWave.euclidFluidDomain`,
  `WaterWave.closedEuclidFluidDomain`, `WaterWave.isOpen_euclidFluidDomain`,
  `WaterWave.isClosed_closedEuclidFluidDomain`,
  `WaterWave.closure_euclidFluidDomain_eq_closedEuclidFluidDomain`,
  `WaterWave.isConnected_euclidFluidDomain`, `WaterWave.isPreconnected_euclidFluidDomain`.
- `WaterWave.relativeKineticEnergy`, `WaterWave.modifiedPressure`, `WaterWave.euclidStreamPressure`,
  `WaterWave.hessianHSNormSq`, `WaterWave.hessianHSNormSq_nonneg`, `WaterWave.surfaceNormal`,
  `WaterWave.norm_surfaceNormal`, `WaterWave.SatisfiesRayleighTaylorAt`.
- `WaterWave.contDiffOn_relativeKineticEnergy`, `WaterWave.contDiffOn_modifiedPressure`,
  `WaterWave.contDiffOn_euclidStreamPressure`, `WaterWave.laplacian_relativeKineticEnergy`,
  `WaterWave.laplacian_modifiedPressure`, `WaterWave.laplacian_euclidStreamPressure`,
  `WaterWave.laplacian_relativeKineticEnergy_nonneg`, `WaterWave.laplacian_modifiedPressure_nonpos`,
  `WaterWave.laplacian_relativeKineticEnergy_const_vorticity`,
  `WaterWave.laplacian_modifiedPressure_const_vorticity`.
-/

@[expose] public section
noncomputable section

namespace WaterWave

open Filter InnerProductSpace Laplacian Metric Set TauCeti
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Euclidean fluid domains, modified pressure, and upward surface normal -/

section Definitions
/-- Euclidean planar point $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Definitional formula for `planarPoint`. -/
lemma planarPoint_def (x y : ℝ) : planarPoint x y = WithLp.toLp 2 ![x, y] := rfl

/-- First coordinate of `planarPoint x y`. -/
@[simp, grind =] lemma planarPoint_zero (x y : ℝ) : planarPoint x y 0 = x := rfl

/-- Second coordinate of `planarPoint x y`. -/
@[simp, grind =] lemma planarPoint_one (x y : ℝ) : planarPoint x y 1 = y := rfl

/-- Decomposition of `planarPoint x y` along the standard Euclidean basis vectors. -/
theorem planarPoint_eq_single_add (x y : ℝ) :
    planarPoint x y = x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [planarPoint]

/-- Reconstructing a point in `EuclideanSpace ℝ (Fin 2)` from its coordinates via `planarPoint`. -/
@[simp] lemma planarPoint_coords (z : EuclideanSpace ℝ (Fin 2)) : planarPoint (z 0) (z 1) = z := by
  ext i; fin_cases i <;> rfl

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
def planarEquivProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ where
  toFun z := (z 0, z 1)
  invFun q := planarPoint q.1 q.2
  map_add' z w := by simp
  map_smul' r z := by simp
  left_inv z := planarPoint_coords z
  right_inv := fun ⟨_, _⟩ ↦ rfl
  continuous_toFun := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  continuous_invFun := by
    let s : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦
      q.1 • EuclideanSpace.single 0 1 + q.2 • EuclideanSpace.single 1 1
    have heq : (fun q : ℝ × ℝ ↦ planarPoint q.1 q.2) = s :=
      funext fun q ↦ planarPoint_eq_single_add q.1 q.2
    rw [heq]; fun_prop

/-- Pointwise evaluation of `planarEquivProd`. -/
@[simp, grind =] lemma planarEquivProd_apply (z : EuclideanSpace ℝ (Fin 2)) :
    planarEquivProd z = (z 0, z 1) := rfl

/-- Pointwise evaluation of `planarEquivProd.symm`. -/
@[simp, grind =] lemma planarEquivProd_symm_apply (q : ℝ × ℝ) :
    planarEquivProd.symm q = planarPoint q.1 q.2 := rfl

/-- Open Euclidean fluid domain $\Omega_{\mathrm{fluid}}(d, \eta) = \{-d < z_1 < \eta(z_0)\}$. -/
def euclidFluidDomain (d : ℝ) (η : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | -d < z 1 ∧ z 1 < η (z 0)}

/-- Definitional set formula for `euclidFluidDomain`. -/
lemma euclidFluidDomain_def (d : ℝ) (η : ℝ → ℝ) :
    euclidFluidDomain d η = {z | -d < z 1 ∧ z 1 < η (z 0)} := rfl

/-- Membership characterization of `euclidFluidDomain`. -/
@[simp, grind =] lemma mem_euclidFluidDomain {d : ℝ} {η : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ euclidFluidDomain d η ↔ -d < z 1 ∧ z 1 < η (z 0) := Iff.rfl

/-- Closed Euclidean fluid domain
$\overline{\Omega}_{\mathrm{fluid}}(d, \eta) = \{-d \le z_1 \le \eta(z_0)\}$. -/
def closedEuclidFluidDomain (d : ℝ) (η : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | -d ≤ z 1 ∧ z 1 ≤ η (z 0)}

/-- Definitional set formula for `closedEuclidFluidDomain`. -/
lemma closedEuclidFluidDomain_def (d : ℝ) (η : ℝ → ℝ) :
    closedEuclidFluidDomain d η = {z | -d ≤ z 1 ∧ z 1 ≤ η (z 0)} := rfl

/-- Membership characterization of `closedEuclidFluidDomain`. -/
@[simp, grind =] lemma mem_closedEuclidFluidDomain {d : ℝ} {η : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ closedEuclidFluidDomain d η ↔ -d ≤ z 1 ∧ z 1 ≤ η (z 0) := Iff.rfl

/-- Inclusion of the open Euclidean fluid domain in the closed Euclidean fluid domain. -/
theorem euclidFluidDomain_subset_closedEuclidFluidDomain (d : ℝ) (η : ℝ → ℝ) :
    euclidFluidDomain d η ⊆ closedEuclidFluidDomain d η := fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.le, h₂.le⟩

/-- Identification of `euclidFluidDomain` as the preimage of `fluidDomain` under
`planarEquivProd`. -/
lemma euclidFluidDomain_eq_preimage (d : ℝ) (η : ℝ → ℝ) :
    euclidFluidDomain d η = planarEquivProd ⁻¹' fluidDomain d η := by ext z; simp

/-- Identification of `closedEuclidFluidDomain` as the preimage of `closedFluidDomain` under
`planarEquivProd`. -/
lemma closedEuclidFluidDomain_eq_preimage (d : ℝ) (η : ℝ → ℝ) :
    closedEuclidFluidDomain d η = planarEquivProd ⁻¹' closedFluidDomain d η := by ext z; simp

/-- Openness of `euclidFluidDomain d η` for continuous $\eta$. -/
theorem isOpen_euclidFluidDomain {d : ℝ} {η : ℝ → ℝ} (hη : Continuous η) :
    IsOpen (euclidFluidDomain d η) := by
  rw [euclidFluidDomain_eq_preimage]
  exact (isOpen_fluidDomain hη).preimage planarEquivProd.continuous

/-- Closedness of `closedEuclidFluidDomain d η` for continuous $\eta$. -/
theorem isClosed_closedEuclidFluidDomain {d : ℝ} {η : ℝ → ℝ} (hη : Continuous η) :
    IsClosed (closedEuclidFluidDomain d η) := by
  rw [closedEuclidFluidDomain_eq_preimage]
  exact (isClosed_closedFluidDomain hη).preimage planarEquivProd.continuous

/-- Closure of `euclidFluidDomain d η` equals `closedEuclidFluidDomain d η` when $\eta$ is
continuous and strictly above $y = -d$. -/
theorem closure_euclidFluidDomain_eq_closedEuclidFluidDomain {d : ℝ} {η : ℝ → ℝ}
    (hη : Continuous η) (hd : ∀ x, -d < η x) :
    closure (euclidFluidDomain d η) = closedEuclidFluidDomain d η := by
  rw [euclidFluidDomain_eq_preimage, closedEuclidFluidDomain_eq_preimage,
    ← closure_fluidDomain_eq_closedFluidDomain hη hd]
  exact (planarEquivProd.toHomeomorph.preimage_closure (fluidDomain d η)).symm

/-- Connectedness of `euclidFluidDomain d η` when $\eta$ is continuous and $\eta > -d$. -/
theorem isConnected_euclidFluidDomain {d : ℝ} {η : ℝ → ℝ}
    (hη : Continuous η) (hd : ∀ x, -d < η x) : IsConnected (euclidFluidDomain d η) := by
  have himg : euclidFluidDomain d η = planarEquivProd.symm '' fluidDomain d η := by
    ext z; exact ⟨fun hz ↦ ⟨(z 0, z 1), hz, planarPoint_coords z⟩,
      by rintro ⟨⟨x, y⟩, hxy, rfl⟩; simpa⟩
  rw [himg]
  exact (isConnected_fluidDomain hη hd).image _ planarEquivProd.symm.continuous.continuousOn

/-- Preconnectedness of `euclidFluidDomain d η` when $\eta$ is continuous and $\eta > -d$. -/
theorem isPreconnected_euclidFluidDomain {d : ℝ} {η : ℝ → ℝ}
    (hη : Continuous η) (hd : ∀ x, -d < η x) : IsPreconnected (euclidFluidDomain d η) :=
  (isConnected_euclidFluidDomain hη hd).isPreconnected

/-- Kinetic energy density $K_{\mathrm{kin}}(\Psi, z) = \frac{1}{2}\|\nabla \Psi(z)\|^2$. -/
def relativeKineticEnergy (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖∇ Ψ z‖ ^ 2 / 2

/-- Definitional function formula for `relativeKineticEnergy`. -/
lemma relativeKineticEnergy_def (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    relativeKineticEnergy Ψ = fun z ↦ ‖∇ Ψ z‖ ^ 2 / 2 := rfl

/-- Pointwise evaluation of `relativeKineticEnergy`. -/
@[simp, grind =] lemma relativeKineticEnergy_apply (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : relativeKineticEnergy Ψ z = ‖∇ Ψ z‖ ^ 2 / 2 := rfl

/-- Constantin-Strauss modified pressure $\widetilde{P}_{\mathrm{mod}}(\Psi, d, g, Q, z) =
\frac{Q}{2} - \frac{1}{2}\|\nabla \Psi(z)\|^2 - g(z_1 + d)$. -/
def modifiedPressure (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (d g Q : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ := Q / 2 - ‖∇ Ψ z‖ ^ 2 / 2 - g * (z 1 + d)

/-- Definitional function formula for `modifiedPressure`. -/
lemma modifiedPressure_def (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (d g Q : ℝ) :
    modifiedPressure Ψ d g Q = fun z ↦ Q / 2 - ‖∇ Ψ z‖ ^ 2 / 2 - g * (z 1 + d) := rfl

/-- Pointwise evaluation of `modifiedPressure`. -/
@[simp, grind =] lemma modifiedPressure_apply (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (d g Q : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    modifiedPressure Ψ d g Q z = Q / 2 - ‖∇ Ψ z‖ ^ 2 / 2 - g * (z 1 + d) := rfl

/-- Physical stream pressure $P(\Psi, \Gamma, d, g, Q, z) =
\widetilde{P}_{\mathrm{mod}}(\Psi, d, g, Q, z) - \Gamma(\Psi(z)) + \Gamma(0)$ on $\mathbb{R}^2$. -/
def euclidStreamPressure (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (Γ : ℝ → ℝ) (d g Q : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ := modifiedPressure Ψ d g Q z - Γ (Ψ z) + Γ 0

/-- Definitional function formula for `euclidStreamPressure`. -/
lemma euclidStreamPressure_def (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (Γ : ℝ → ℝ) (d g Q : ℝ) :
    euclidStreamPressure Ψ Γ d g Q = fun z ↦ modifiedPressure Ψ d g Q z - Γ (Ψ z) + Γ 0 := rfl

/-- Pointwise evaluation of `euclidStreamPressure`. -/
@[simp, grind =] lemma euclidStreamPressure_apply (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (Γ : ℝ → ℝ)
    (d g Q : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    euclidStreamPressure Ψ Γ d g Q z = modifiedPressure Ψ d g Q z - Γ (Ψ z) + Γ 0 := rfl

/-- Squared Hilbert-Schmidt norm of the Euclidean Hessian $\|D^2 \Psi(z)\|_{\mathrm{HS}}^2$. -/
def hessianHSNormSq (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (fderiv ℝ (fderiv ℝ Ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2

/-- Definitional function formula for `hessianHSNormSq`. -/
lemma hessianHSNormSq_def (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    hessianHSNormSq Ψ = fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      (fderiv ℝ (fderiv ℝ Ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 := rfl

/-- Pointwise evaluation of `hessianHSNormSq`. -/
@[simp, grind =] lemma hessianHSNormSq_apply (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : hessianHSNormSq Ψ z = ∑ i : Fin 2, ∑ j : Fin 2,
      (fderiv ℝ (fderiv ℝ Ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 := rfl

/-- Nonnegativity of the squared Hilbert-Schmidt norm $\|D^2 \Psi(z)\|_{\mathrm{HS}}^2 \ge 0$. -/
theorem hessianHSNormSq_nonneg (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ hessianHSNormSq Ψ z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Upward unit normal $\nu_{\mathrm{surf}}(\eta, x) = (1 + \eta'(x)^2)^{-1/2}(-\eta'(x), 1)$. -/
def surfaceNormal (η : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (-deriv η x / Real.sqrt (1 + deriv η x ^ 2)) (1 / Real.sqrt (1 + deriv η x ^ 2))

/-- Definitional function formula for `surfaceNormal`. -/
lemma surfaceNormal_def (η : ℝ → ℝ) :
    surfaceNormal η = fun x ↦ planarPoint (-deriv η x / Real.sqrt (1 + deriv η x ^ 2))
      (1 / Real.sqrt (1 + deriv η x ^ 2)) := rfl

/-- Horizontal component of `surfaceNormal`. -/
@[simp, grind =] lemma surfaceNormal_zero (η : ℝ → ℝ) (x : ℝ) :
    surfaceNormal η x 0 = -deriv η x / Real.sqrt (1 + deriv η x ^ 2) := rfl

/-- Vertical component of `surfaceNormal`. -/
@[simp, grind =] lemma surfaceNormal_one (η : ℝ → ℝ) (x : ℝ) :
    surfaceNormal η x 1 = 1 / Real.sqrt (1 + deriv η x ^ 2) := rfl

/-- The upward surface normal $\nu_{\mathrm{surf}}(\eta, x)$ has unit Euclidean norm. -/
@[simp] theorem norm_surfaceNormal (η : ℝ → ℝ) (x : ℝ) : ‖surfaceNormal η x‖ = 1 := by
  have hpos : 0 < 1 + deriv η x ^ 2 := by positivity
  have hsq : ‖surfaceNormal η x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, surfaceNormal_zero, surfaceNormal_one,
      Real.norm_eq_abs, sq_abs, div_pow, neg_sq, one_pow, Real.sq_sqrt hpos.le]
    field_simp; ring
  nlinarith [norm_nonneg (surfaceNormal η x)]

/-- Strict Rayleigh-Taylor free-surface stability condition
$D P(x, \eta(x))(\nu_{\mathrm{surf}}(\eta, x)) < 0$. -/
def SatisfiesRayleighTaylorAt (P : EuclideanSpace ℝ (Fin 2) → ℝ) (η : ℝ → ℝ) (x : ℝ) : Prop :=
  fderiv ℝ P (planarPoint x (η x)) (surfaceNormal η x) < 0

/-- Definitional unfolding of `SatisfiesRayleighTaylorAt`. -/
@[simp, grind =] lemma satisfiesRayleighTaylorAt_iff {P : EuclideanSpace ℝ (Fin 2) → ℝ}
    {η : ℝ → ℝ} {x : ℝ} : SatisfiesRayleighTaylorAt P η x ↔
      fderiv ℝ P (planarPoint x (η x)) (surfaceNormal η x) < 0 := Iff.rfl
end Definitions

/-! ### Bochner-Laplacian identities, subharmonicity, and superharmonicity -/

section LaplacianIdentities
private lemma laplacian_directionalDeriv_eq_fderiv_laplacian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ψ : E → ℝ} {z : E} (hΨ3 : ContDiffAt ℝ 3 Ψ z) (v : E) :
    Δ (fun w ↦ fderiv ℝ Ψ w v) z = fderiv ℝ (Δ Ψ) z v := by
  set b := stdOrthonormalBasis ℝ E
  have hfd2 : ContDiffAt ℝ 2 (fderiv ℝ Ψ) z := hΨ3.fderiv_right (m := 2) (by norm_num)
  have hfdd_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Ψ)) z :=
    (hfd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm_fd : IsSymmSndFDerivAt ℝ (fderiv ℝ Ψ) z := hfd2.isSymmSndFDerivAt (by simp)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hΨ3.contDiffOn (m := 3) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hzV⟩
  have hev_symm : ∀ᶠ w in 𝓝 z, ∀ x₁ x₂ : E,
      fderiv ℝ (fderiv ℝ Ψ) w x₁ x₂ = fderiv ℝ (fderiv ℝ Ψ) w x₂ x₁ := by
    filter_upwards [hV_open.mem_nhds hzV] with w hw x₁ x₂
    exact (((hU_cd.mono hVU w hw).contDiffAt (hV_open.mem_nhds hw)).of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp) x₁ x₂
  have hswap23 : ∀ u₁ u₂ u₃ : E,
      fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) z u₁ u₂ u₃ =
        fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) z u₁ u₃ u₂ := by
    intro u₁ u₂ u₃
    let ev₂₃ := (ContinuousLinearMap.apply ℝ ℝ u₃).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u₂)
    let ev₃₂ := (ContinuousLinearMap.apply ℝ ℝ u₂).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u₃)
    have hd1 := ev₂₃.hasFDerivAt.comp z hfdd_diff.hasFDerivAt
    have hd2 := ev₃₂.hasFDerivAt.comp z hfdd_diff.hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L u₁)
      ((hd2.congr_of_eventuallyEq (hev_symm.mono fun w hw ↦ hw u₂ u₃)).unique hd1).symm
  have hswap12 : ∀ u₁ u₂ u₃ : E,
      fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) z u₁ u₂ u₃ =
        fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) z u₂ u₁ u₃ :=
    fun u₁ u₂ u₃ ↦ congrArg (fun L : E →L[ℝ] ℝ ↦ L u₃) (hsymm_fd u₁ u₂)
  let ev_v : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hlhs : Δ (fun w ↦ fderiv ℝ Ψ w v) z =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) z (b i) (b i) v := by
    change Δ (ev_v ∘ fderiv ℝ Ψ) z = _
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (ev_v ∘ fderiv ℝ Ψ) b) z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ev_v.iteratedFDeriv_comp_left hfd2 (by norm_num)]
    change ev_v (iteratedFDeriv ℝ 2 (fderiv ℝ Ψ) z ![b i, b i]) = _
    rw [iteratedFDeriv_two_apply]; rfl
  have hrhs : fderiv ℝ (Δ Ψ) z v =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) z v (b i) (b i) := by
    let tr : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := traceL
    have htr : Δ Ψ = tr ∘ fderiv ℝ (fderiv ℝ Ψ) := funext (laplacian_eq_traceL Ψ)
    have hd := tr.hasFDerivAt.comp z hfdd_diff.hasFDerivAt
    rw [htr, hd.fderiv, ContinuousLinearMap.comp_apply, traceL_apply]
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hswap23 (b i) (b i) v, hswap12 (b i) v (b i)]

private lemma contDiffAt_gradient_two {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hΨ3 : ContDiffAt ℝ 3 Ψ z) : ContDiffAt ℝ 2 (∇ Ψ) z :=
  (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    z (hΨ3.fderiv_right (m := 2) (by norm_num))

private lemma contDiffAt_affine_gravity (d g : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ g * (w 1 + d)) z := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact contDiffAt_const.mul (p1.contDiff.contDiffAt.add contDiffAt_const)

private lemma laplacian_affine_gravity (d g : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun w : EuclideanSpace ℝ (Fin 2) ↦ g * (w 1 + d)) z = 0 := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
  have h1 : Δ (p1 : EuclideanSpace ℝ (Fin 2) → ℝ) z = 0 := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (p1 : _ → ℝ) b) z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfd : fderiv ℝ (p1 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ p1 :=
      funext fun _ ↦ p1.fderiv
    rw [iteratedFDeriv_two_apply, hfd, fderiv_const_apply]; simp
  let hfn : EuclideanSpace ℝ (Fin 2) → ℝ := (p1 : _ → ℝ) + fun _ ↦ d
  have hfn_cd : ContDiffAt ℝ 2 hfn z := p1.contDiff.contDiffAt.add contDiffAt_const
  have h2 : Δ hfn z = 0 := by
    rw [ContDiffAt.laplacian_add p1.contDiff.contDiffAt contDiffAt_const, h1, laplacian_const,
      Pi.zero_apply, add_zero]
  have hsmul : (fun w : EuclideanSpace ℝ (Fin 2) ↦ g * (w 1 + d)) = g • hfn := by
    ext w; simp [hfn, p1]
  rw [hsmul, laplacian_smul g hfn_cd, h2, smul_zero]

private lemma contDiff_vorticityPrimitive {γ Γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hΓ : ∀ s, HasDerivAt Γ (γ s) s) : ContDiff ℝ 2 Γ := by
  change ContDiff ℝ ((1 : ℕ) + 1) Γ; rw [contDiff_succ_iff_deriv]
  exact ⟨fun s ↦ (hΓ s).differentiableAt, by simp, (funext fun s ↦ (hΓ s).deriv).symm ▸ hγ⟩

/-- If $\Psi \in C^3(\Omega)$ on an open set $\Omega \subseteq \mathbb{R}^2$, then
`relativeKineticEnergy Ψ` is $C^2$ on $\Omega$. -/
theorem contDiffOn_relativeKineticEnergy {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 3 Ψ Ω) :
    ContDiffOn ℝ 2 (relativeKineticEnergy Ψ) Ω := fun z hz ↦
  (((contDiffAt_gradient_two ((hΨ z hz).contDiffAt (hΩ.mem_nhds hz))).norm_sq ℝ).div_const
    2).contDiffWithinAt

/-- If $\Psi \in C^3(\Omega)$ on an open set $\Omega \subseteq \mathbb{R}^2$, then
`modifiedPressure Ψ d g Q` is $C^2$ on $\Omega$. -/
theorem contDiffOn_modifiedPressure {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {d g Q : ℝ} (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 3 Ψ Ω) :
    ContDiffOn ℝ 2 (modifiedPressure Ψ d g Q) Ω := fun z hz ↦
  ((contDiffAt_const.sub (((contDiffAt_gradient_two
    ((hΨ z hz).contDiffAt (hΩ.mem_nhds hz))).norm_sq ℝ).div_const 2)).sub
    (contDiffAt_affine_gravity d g z)).contDiffWithinAt

/-- If $\Psi \in C^3(\Omega)$ on an open set $\Omega \subseteq \mathbb{R}^2$ and $\Gamma' = \gamma$
with $\gamma \in C^1(\mathbb{R})$, then `euclidStreamPressure Ψ Γ d g Q` is $C^2$ on $\Omega$. -/
theorem contDiffOn_euclidStreamPressure {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {γ Γ : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {d g Q : ℝ} (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 3 Ψ Ω)
    (hγ : ContDiff ℝ 1 γ) (hΓ : ∀ s, HasDerivAt Γ (γ s) s) :
    ContDiffOn ℝ 2 (euclidStreamPressure Ψ Γ d g Q) Ω := fun z hz ↦ by
  have hΨ3 : ContDiffAt ℝ 3 Ψ z := (hΨ z hz).contDiffAt (hΩ.mem_nhds hz)
  have hmod := ((contDiffOn_modifiedPressure (d := d) (g := g) (Q := Q) hΩ hΨ) z hz).contDiffAt
    (hΩ.mem_nhds hz)
  exact ((hmod.sub ((contDiff_vorticityPrimitive hγ hΓ).contDiffAt.comp z
    (hΨ3.of_le (by norm_num)))).add contDiffAt_const).contDiffWithinAt

/-- Bochner-Laplacian identity for relative kinetic energy: on an open set $\Omega \subseteq
\mathbb{R}^2$ where $\Psi \in C^3(\Omega)$ solves $\Delta \Psi = -\gamma(\Psi)$ with $\gamma \in
C^1(\mathbb{R})$, $\Delta K_{\mathrm{kin}}(\Psi)(z) = \|D^2 \Psi(z)\|_{\mathrm{HS}}^2 -
\gamma'(\Psi(z))\|\nabla \Psi(z)\|^2$. -/
theorem laplacian_relativeKineticEnergy {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 3 Ψ Ω)
    (hγ : ContDiff ℝ 1 γ) (hlap : ∀ z ∈ Ω, Δ Ψ z = -γ (Ψ z))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ω) :
    Δ (relativeKineticEnergy Ψ) z = hessianHSNormSq Ψ z - deriv γ (Ψ z) * ‖∇ Ψ z‖ ^ 2 := by
  have hΨ3 : ContDiffAt ℝ 3 Ψ z := (hΨ z hz).contDiffAt (hΩ.mem_nhds hz)
  have hfd2 : ContDiffAt ℝ 2 (fderiv ℝ Ψ) z := hΨ3.fderiv_right (m := 2) (by norm_num)
  have hgrad2 : ContDiffAt ℝ 2 (∇ Ψ) z := contDiffAt_gradient_two hΨ3
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hboch := hgrad2.laplacian_norm_sq b
  have hb_apply : ∀ i : Fin 2, b i = EuclideanSpace.single i 1 :=
    fun i ↦ EuclideanSpace.basisFun_apply (Fin 2) ℝ i
  have hhs : (∑ i : Fin 2, ‖fderiv ℝ (∇ Ψ) z (b i)‖ ^ 2) = hessianHSNormSq Ψ z := by
    let L : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hgrad_fun : ∇ Ψ = L ∘ fderiv ℝ Ψ := rfl
    have hfd_grad := L.hasFDerivAt.comp z (hfd2.differentiableAt two_ne_zero).hasFDerivAt
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← b.sum_sq_inner_left (fderiv ℝ (∇ Ψ) z (b i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have happ : fderiv ℝ (∇ Ψ) z (b i) =
        (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (fderiv ℝ (fderiv ℝ Ψ) z (b i)) := by
      rw [hgrad_fun, hfd_grad.fderiv]; rfl
    rw [happ, ← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply, hb_apply i, hb_apply j]
  have hcomm_lap : ⟪∇ Ψ z, Δ (∇ Ψ) z⟫_ℝ = -deriv γ (Ψ z) * ‖∇ Ψ z‖ ^ 2 := by
    let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ Ψ z)
    have hℓ_lap : ℓ (Δ (∇ Ψ) z) = Δ (ℓ ∘ ∇ Ψ) z := (hgrad2.laplacian_CLM_comp_left (l := ℓ)).symm
    have hℓ_val : ℓ (Δ (∇ Ψ) z) = ⟪∇ Ψ z, Δ (∇ Ψ) z⟫_ℝ := toDual_apply_apply
    have hℓ_comp : ℓ ∘ ∇ Ψ = fun w ↦ fderiv ℝ Ψ w (∇ Ψ z) := by
      ext w
      change (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ Ψ z)) (∇ Ψ w) = fderiv ℝ Ψ w (∇ Ψ z)
      rw [toDual_apply_apply, real_inner_comm, inner_gradient_left]
    have hfd_lap_eq : fderiv ℝ (Δ Ψ) z (∇ Ψ z) = -deriv γ (Ψ z) * ‖∇ Ψ z‖ ^ 2 := by
      have hev_lap : Δ Ψ =ᶠ[𝓝 z] fun w ↦ -γ (Ψ w) := by
        filter_upwards [hΩ.mem_nhds hz] with w hw using hlap w hw
      have hd_rhs : HasFDerivAt (fun w ↦ -γ (Ψ w))
          ((-deriv γ (Ψ z)) • fderiv ℝ Ψ z) z :=
        (((hγ.differentiable one_ne_zero (Ψ z)).hasDerivAt).neg).comp_hasFDerivAt z
          (hΨ3.differentiableAt (by norm_num)).hasFDerivAt
      rw [hev_lap.fderiv_eq, hd_rhs.fderiv, smul_apply, smul_eq_mul,
        ← inner_gradient_left, real_inner_self_eq_norm_sq]
    rw [← hℓ_val, hℓ_lap, hℓ_comp, laplacian_directionalDeriv_eq_fderiv_laplacian hΨ3 (∇ Ψ z),
      hfd_lap_eq]
  have hdiv2 : relativeKineticEnergy Ψ = (2 : ℝ)⁻¹ • (fun w ↦ ‖∇ Ψ w‖ ^ 2) := by
    ext w; simp [relativeKineticEnergy_apply, div_eq_inv_mul]
  rw [hdiv2, laplacian_smul (2 : ℝ)⁻¹ (hgrad2.norm_sq ℝ), hboch, hhs, hcomm_lap, smul_eq_mul]
  ring

/-- Laplacian identity for Constantin-Strauss modified pressure:
$\Delta \widetilde{P}_{\mathrm{mod}}(\Psi, d, g, Q)(z) =
-\|D^2 \Psi(z)\|_{\mathrm{HS}}^2 + \gamma'(\Psi(z))\|\nabla \Psi(z)\|^2$. -/
theorem laplacian_modifiedPressure {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (d g Q : ℝ) (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 3 Ψ Ω)
    (hγ : ContDiff ℝ 1 γ) (hlap : ∀ z ∈ Ω, Δ Ψ z = -γ (Ψ z))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ω) :
    Δ (modifiedPressure Ψ d g Q) z = -hessianHSNormSq Ψ z + deriv γ (Ψ z) * ‖∇ Ψ z‖ ^ 2 := by
  have hΨ3 : ContDiffAt ℝ 3 Ψ z := (hΨ z hz).contDiffAt (hΩ.mem_nhds hz)
  have hkin_cd : ContDiffAt ℝ 2 (relativeKineticEnergy Ψ) z :=
    ((contDiffAt_gradient_two hΨ3).norm_sq ℝ).div_const 2
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := (fun _ ↦ Q / 2) - relativeKineticEnergy Ψ
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ g * (w 1 + d)
  have hf1_cd : ContDiffAt ℝ 2 f1 z := contDiffAt_const.sub hkin_cd
  have heq : modifiedPressure Ψ d g Q = f1 - f2 := rfl
  have hlap1 : Δ f1 z = -Δ (relativeKineticEnergy Ψ) z := by
    rw [ContDiffAt.laplacian_sub contDiffAt_const hkin_cd, laplacian_const, Pi.zero_apply, zero_sub]
  rw [heq, hf1_cd.laplacian_sub (contDiffAt_affine_gravity d g z), hlap1, laplacian_affine_gravity,
    laplacian_relativeKineticEnergy hΩ hΨ hγ hlap hz]; ring

/-- Nonlinear Poisson identity for the physical stream pressure:
$\Delta P(z) = \gamma(\Psi(z))^2 - \|D^2 \Psi(z)\|_{\mathrm{HS}}^2$ at every $z \in \Omega$. -/
theorem laplacian_euclidStreamPressure {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {γ Γ : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (d g Q : ℝ) (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 3 Ψ Ω)
    (hγ : ContDiff ℝ 1 γ) (hΓ : ∀ s, HasDerivAt Γ (γ s) s) (hlap : ∀ z ∈ Ω, Δ Ψ z = -γ (Ψ z))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ω) :
    Δ (euclidStreamPressure Ψ Γ d g Q) z = γ (Ψ z) ^ 2 - hessianHSNormSq Ψ z := by
  have hΨ3 : ContDiffAt ℝ 3 Ψ z := (hΨ z hz).contDiffAt (hΩ.mem_nhds hz)
  have hΨ2 : ContDiffAt ℝ 2 Ψ z := hΨ3.of_le (by norm_num)
  have hmod_cd : ContDiffAt ℝ 2 (modifiedPressure Ψ d g Q) z :=
    ((contDiffOn_modifiedPressure (d := d) (g := g) (Q := Q) hΩ hΨ) z hz).contDiffAt
      (hΩ.mem_nhds hz)
  have hΓ_cd : ContDiffAt ℝ 2 Γ (Ψ z) := (contDiff_vorticityPrimitive hγ hΓ).contDiffAt
  have hcomp_cd : ContDiffAt ℝ 2 (Γ ∘ Ψ) z := hΓ_cd.comp z hΨ2
  have hchain := hΓ_cd.laplacian_comp hΨ2
  rw [funext fun s ↦ (hΓ s).deriv, hlap z hz] at hchain
  let g1 : EuclideanSpace ℝ (Fin 2) → ℝ := modifiedPressure Ψ d g Q - (Γ ∘ Ψ)
  have hg1_cd : ContDiffAt ℝ 2 g1 z := hmod_cd.sub hcomp_cd
  have heq : euclidStreamPressure Ψ Γ d g Q = g1 + fun _ ↦ Γ 0 := rfl
  rw [heq, hg1_cd.laplacian_add contDiffAt_const, hmod_cd.laplacian_sub hcomp_cd,
    laplacian_const, Pi.zero_apply, laplacian_modifiedPressure d g Q hΩ hΨ hγ hlap hz, hchain]; ring

/-- Subharmonicity of relative kinetic energy when $\gamma'(\Psi(z)) \le 0$. -/
theorem laplacian_relativeKineticEnergy_nonneg {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 3 Ψ Ω)
    (hγ : ContDiff ℝ 1 γ) (hlap : ∀ z ∈ Ω, Δ Ψ z = -γ (Ψ z))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ω) (hγ' : deriv γ (Ψ z) ≤ 0) :
    0 ≤ Δ (relativeKineticEnergy Ψ) z := by
  rw [laplacian_relativeKineticEnergy hΩ hΨ hγ hlap hz]
  nlinarith [hessianHSNormSq_nonneg Ψ z, sq_nonneg ‖∇ Ψ z‖]

/-- Superharmonicity of Constantin-Strauss modified pressure when $\gamma'(\Psi(z)) \le 0$. -/
theorem laplacian_modifiedPressure_nonpos {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (d g Q : ℝ) (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 3 Ψ Ω)
    (hγ : ContDiff ℝ 1 γ) (hlap : ∀ z ∈ Ω, Δ Ψ z = -γ (Ψ z))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ω) (hγ' : deriv γ (Ψ z) ≤ 0) :
    Δ (modifiedPressure Ψ d g Q) z ≤ 0 := by
  rw [laplacian_modifiedPressure d g Q hΩ hΨ hγ hlap hz]
  nlinarith [hessianHSNormSq_nonneg Ψ z, sq_nonneg ‖∇ Ψ z‖]

/-- Unconditional subharmonicity of relative kinetic energy for constant vorticity
$\gamma \equiv \gamma_0$. -/
theorem laplacian_relativeKineticEnergy_const_vorticity {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 3 Ψ Ω)
    (hlap : ∀ z ∈ Ω, Δ Ψ z = -γ₀) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ω) :
    0 ≤ Δ (relativeKineticEnergy Ψ) z :=
  laplacian_relativeKineticEnergy_nonneg (γ := fun _ ↦ γ₀) hΩ hΨ contDiff_const hlap hz
    (by rw [deriv_const])

/-- Unconditional superharmonicity of Constantin-Strauss modified pressure for constant vorticity
$\gamma \equiv \gamma_0$. -/
theorem laplacian_modifiedPressure_const_vorticity {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} (d g Q : ℝ) (hΩ : IsOpen Ω)
    (hΨ : ContDiffOn ℝ 3 Ψ Ω) (hlap : ∀ z ∈ Ω, Δ Ψ z = -γ₀)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ω) :
    Δ (modifiedPressure Ψ d g Q) z ≤ 0 :=
  laplacian_modifiedPressure_nonpos (γ := fun _ ↦ γ₀) d g Q hΩ hΨ contDiff_const hlap hz
    (by rw [deriv_const])
end LaplacianIdentities

end WaterWave
end
