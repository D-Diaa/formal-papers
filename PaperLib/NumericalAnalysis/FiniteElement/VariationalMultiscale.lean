module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

/-!
# Variational Multiscale Projectors, Fine-Scale Green's Operators, and Galerkin Inverses

This module develops the abstract Hilbert-space and linear-algebraic foundations of the
variational multiscale (VMS) method and Galerkin inverse operators on real inner product and
module spaces:

1. **Energy-norm orthogonal projectors**: Given a symmetric coercive continuous bilinear form `a`
   on a real Hilbert space `V` and a complete subspace `V_bar`, `FiniteElement.energyProjector`
   constructs the bounded linear `a`-orthogonal projector `P_a : V →L[ℝ] V` onto `V_bar` via
   Lax–Milgram on the restricted bilinear form, together with Galerkin orthogonality,
   idempotence, energy Pythagoras identity, strict energy-norm best-approximation optimality,
   and identification of conforming Galerkin solutions as energy projections of exact solutions.
2. **Abstract fine-scale Green's operators and static condensation**: For linear operators
   `G : F →ₗ[ℝ] V`, `P : V →ₗ[ℝ] U`, `Pt : U →ₗ[ℝ] F`, and `M_inv : U →ₗ[ℝ] U`,
   `FiniteElement.fineScaleGreen` defines the Schur-complement-projected fine-scale Green's
   operator `G' = G - G ∘ₗ Pt ∘ₗ M_inv ∘ₗ P ∘ₗ G`, establishes the null-space identities
   `P ∘ₗ G' = 0` and `G' ∘ₗ Pt = 0`, proves Lagrange-multiplier elimination for constrained
   saddle-point systems, and develops the coupled fine-scale Green's elimination operator
   `FiniteElement.suyashGreenOperator` and fine-scale recovery identities.
3. **Discrete Galerkin inverse Green's operators**: Using `Matrix.galerkinStiffness`,
   `FiniteElement.galerkinInverseGreen` and `FiniteElement.galerkinGreenKernel` construct the
   discrete Galerkin solution map `(V →ₗ[ℝ] ℝ) →ₗ[ℝ] V` and two-point discrete Green's kernel
   `G_h(x, s)` on `Submodule.span ℝ (Set.range Φ)`, proving the discrete variational identity and
   kernel symmetry for symmetric bilinear forms.

## Main declarations

* `FiniteElement.energyProjector`, `FiniteElement.energyProjector_variational`,
  `FiniteElement.energyProjector_idempotent`, `FiniteElement.energyProjector_orthogonality`,
  `FiniteElement.energyProjector_pythagoras`, `FiniteElement.energyProjector_minimizes`,
  `FiniteElement.energyProjector_minimizes_strict`, `FiniteElement.galerkin_eq_energyProjector`.
* `FiniteElement.fineScaleGreen`, `FiniteElement.comp_fineScaleGreen_eq_zero`,
  `FiniteElement.fineScaleGreen_comp_eq_zero`, `FiniteElement.fineScaleGreen_eq_of_constrained`.
* `FiniteElement.suyashGreenOperator`, `FiniteElement.suyashGreenOperator_elim`,
  `FiniteElement.id_sub_suyashGreenOperator`, `FiniteElement.fineScale_recovery`.
* `FiniteElement.galerkinInverseGreen`, `FiniteElement.galerkinInverseGreen_mem_span`,
  `FiniteElement.galerkinInverseGreen_variational`, `FiniteElement.galerkinGreenKernel`,
  `FiniteElement.galerkinGreenKernel_symm`.
* `FiniteElement.exists_energyProjector_galerkinInverseGreen_witness`: non-degenerate witness
  on `EuclideanSpace ℝ (Fin 2)` with a non-diagonal symmetric positive definite bilinear form.
-/

public section

namespace FiniteElement

open Matrix

/-! ### Energy-Norm Orthogonal Projector -/

section EnergyProjector

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Restriction of a coercive continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ` to a submodule
`V_bar : Submodule ℝ V` remains coercive with the same coercivity constant `α > 0`. -/
theorem isCoercive_bilinearComp_subtypeL (a : V →L[ℝ] V →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) (V_bar : Submodule ℝ V) :
    IsCoercive (a.bilinearComp V_bar.subtypeL V_bar.subtypeL) :=
  ⟨α, hα, fun v ↦ by
    rw [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      mul_assoc, ← sq]
    exact ha v⟩

private noncomputable def energyProjectorRhs (a : V →L[ℝ] V →L[ℝ] ℝ)
    (hsym : ∀ u v, a u v = a v u) (V_bar : Submodule ℝ V) : V →L[ℝ] StrongDual ℝ V_bar :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (a.flip u).comp V_bar.subtypeL
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          Submodule.coe_subtypeL, Submodule.coe_subtype, hsym (v : V), map_add, add_apply]
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          Submodule.coe_subtypeL, Submodule.coe_subtype, hsym (v : V), map_smul, smul_apply,
          RingHom.id_apply] }
    (‖a.flip‖ * ‖V_bar.subtypeL‖) fun u ↦ by
      calc ‖(a.flip u).comp V_bar.subtypeL‖
          ≤ ‖a.flip u‖ * ‖V_bar.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖a.flip‖ * ‖u‖ * ‖V_bar.subtypeL‖ :=
            mul_le_mul_of_nonneg_right (a.flip.le_opNorm u) (norm_nonneg _)
        _ = ‖a.flip‖ * ‖V_bar.subtypeL‖ * ‖u‖ := by ring

/-- The **energy-norm orthogonal projector** `P_a : V →L[ℝ] V` onto a complete subspace
`V_bar : Submodule ℝ V` associated with a symmetric coercive continuous bilinear form `a`,
defined via Lax–Milgram on `a.bilinearComp V_bar.subtypeL V_bar.subtypeL`. -/
noncomputable def energyProjector (a : V →L[ℝ] V →L[ℝ] ℝ)
    (hsym : ∀ u v, a u v = a v u) {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] : V →L[ℝ] V :=
  V_bar.subtypeL.comp
    ((isCoercive_bilinearComp_subtypeL a hα ha V_bar).solutionOfFunctional.comp
      (energyProjectorRhs a hsym V_bar))

/-- Definitional unfolding of `FiniteElement.energyProjector`. -/
theorem energyProjector_def (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] (u : V) :
    energyProjector a hsym hα ha V_bar u =
      ((isCoercive_bilinearComp_subtypeL a hα ha V_bar).solutionOfFunctional
        ((a.flip u).comp V_bar.subtypeL) : V) := by
  simp [energyProjector, energyProjectorRhs]

/-- Evaluation formula for `FiniteElement.energyProjector`. -/
@[simp]
theorem energyProjector_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] (u : V) :
    energyProjector a hsym hα ha V_bar u =
      ((isCoercive_bilinearComp_subtypeL a hα ha V_bar).solutionOfFunctional
        ((a u).comp V_bar.subtypeL) : V) := by
  have hflip : (a.flip u).comp V_bar.subtypeL = (a u).comp V_bar.subtypeL :=
    ContinuousLinearMap.ext fun v ↦ hsym (v : V) u
  rw [energyProjector_def, hflip]

/-- The image of any vector under `FiniteElement.energyProjector` lies in `V_bar`. -/
theorem energyProjector_mem (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] (u : V) :
    energyProjector a hsym hα ha V_bar u ∈ V_bar := by
  rw [energyProjector_apply]
  exact Submodule.coe_mem _

/-- Defining variational characterization of `FiniteElement.energyProjector`:
`a v (P_a u) = a v u` for every `v ∈ V_bar`. -/
theorem energyProjector_variational (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] (u : V) {v : V} (hv : v ∈ V_bar) :
    a v (energyProjector a hsym hα ha V_bar u) = a v u := by
  let w : V_bar := ⟨v, hv⟩
  have hsol := (isCoercive_bilinearComp_subtypeL a hα ha V_bar).apply_solutionOfFunctional_eq
    ((a u).comp V_bar.subtypeL) w
  simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, ContinuousLinearMap.comp_apply, w] at hsol
  rw [energyProjector_apply, hsym v, hsol, hsym u]

/-- Uniqueness characterization: any `u_bar ∈ V_bar` satisfying `a v u_bar = a v u` for all
`v ∈ V_bar` coincides with `FiniteElement.energyProjector a hsym hα ha V_bar u`. -/
theorem energyProjector_eq_of_variational (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] {u u_bar : V} (hu_bar : u_bar ∈ V_bar)
    (hvar : ∀ v ∈ V_bar, a v u_bar = a v u) :
    u_bar = energyProjector a hsym hα ha V_bar u := by
  let w_bar : V_bar := ⟨u_bar, hu_bar⟩
  have heq := (isCoercive_bilinearComp_subtypeL a hα ha V_bar).eq_solutionOfFunctional
    (u := w_bar) (ℓ := (a u).comp V_bar.subtypeL) fun w ↦ by
      simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, ContinuousLinearMap.comp_apply, w_bar]
      rw [hsym u_bar (w : V), hvar (w : V) w.2, hsym (w : V) u]
  rw [energyProjector_apply]
  exact congr_arg Subtype.val heq

/-- `FiniteElement.energyProjector` acts as the identity on elements of `V_bar`. -/
theorem energyProjector_apply_of_mem (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] {u : V} (hu : u ∈ V_bar) :
    energyProjector a hsym hα ha V_bar u = u :=
  (energyProjector_eq_of_variational a hsym hα ha V_bar hu fun _ _ ↦ rfl).symm

/-- Idempotence of `FiniteElement.energyProjector`: `P_a (P_a u) = P_a u`. -/
theorem energyProjector_idempotent (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] (u : V) :
    energyProjector a hsym hα ha V_bar (energyProjector a hsym hα ha V_bar u) =
      energyProjector a hsym hα ha V_bar u :=
  energyProjector_apply_of_mem a hsym hα ha V_bar
    (energyProjector_mem a hsym hα ha V_bar u)

/-- Energy-norm Galerkin orthogonality: `a v (u - P_a u) = 0` for every `v ∈ V_bar`. -/
theorem energyProjector_orthogonality (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] (u : V) {v : V} (hv : v ∈ V_bar) :
    a v (u - energyProjector a hsym hα ha V_bar u) = 0 := by
  rw [map_sub, energyProjector_variational a hsym hα ha V_bar u hv, sub_self]

/-- Energy-norm Pythagoras identity: for every `v ∈ V_bar`,
`a (u - v) (u - v) = a (u - P_a u) (u - P_a u) + a (P_a u - v) (P_a u - v)`. -/
theorem energyProjector_pythagoras (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] (u : V) {v : V} (hv : v ∈ V_bar) :
    a (u - v) (u - v) =
      a (u - energyProjector a hsym hα ha V_bar u)
          (u - energyProjector a hsym hα ha V_bar u) +
        a (energyProjector a hsym hα ha V_bar u - v)
          (energyProjector a hsym hα ha V_bar u - v) := by
  set Pu := energyProjector a hsym hα ha V_bar u
  have hsplit : u - v = (u - Pu) + (Pu - v) := by abel
  have hdiff_mem : Pu - v ∈ V_bar :=
    V_bar.sub_mem (energyProjector_mem a hsym hα ha V_bar u) hv
  have horth₁ : a (Pu - v) (u - Pu) = 0 :=
    energyProjector_orthogonality a hsym hα ha V_bar u hdiff_mem
  have horth₂ : a (u - Pu) (Pu - v) = 0 := by
    rw [hsym, horth₁]
  rw [hsplit]
  simp only [map_add, add_apply, horth₁, horth₂]
  ring

/-- Energy-norm best-approximation property: `P_a u` minimizes `v ↦ a (u - v) (u - v)` over
`v ∈ V_bar`. -/
theorem energyProjector_minimizes (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] (u : V) {v : V} (hv : v ∈ V_bar) :
    a (u - energyProjector a hsym hα ha V_bar u) (u - energyProjector a hsym hα ha V_bar u) ≤
      a (u - v) (u - v) := by
  rw [energyProjector_pythagoras a hsym hα ha V_bar u hv]
  have hnonneg : 0 ≤
      a (energyProjector a hsym hα ha V_bar u - v) (energyProjector a hsym hα ha V_bar u - v) :=
    le_trans (by positivity) (ha _)
  exact le_add_of_nonneg_right hnonneg

/-- Strict energy-norm best-approximation property: for every `v ∈ V_bar` with `v ≠ P_a u`,
`a (u - P_a u) (u - P_a u) < a (u - v) (u - v)`. -/
theorem energyProjector_minimizes_strict (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] (u : V) {v : V} (hv : v ∈ V_bar)
    (hne : v ≠ energyProjector a hsym hα ha V_bar u) :
    a (u - energyProjector a hsym hα ha V_bar u) (u - energyProjector a hsym hα ha V_bar u) <
      a (u - v) (u - v) := by
  rw [energyProjector_pythagoras a hsym hα ha V_bar u hv]
  have hne' : energyProjector a hsym hα ha V_bar u - v ≠ 0 := sub_ne_zero.mpr hne.symm
  have hpos : 0 <
      a (energyProjector a hsym hα ha V_bar u - v) (energyProjector a hsym hα ha V_bar u - v) :=
    lt_of_lt_of_le (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hne'))) (ha _)
  exact lt_add_of_pos_right _ hpos

/-- Equivalence of conforming Galerkin approximation and energy-norm orthogonal projection: if
`u` solves `∀ v : V, a v u = ℓ v` and `u_h ∈ V_bar` solves `∀ v ∈ V_bar, a v u_h = ℓ v`, then
`u_h = P_a u`. -/
theorem galerkin_eq_energyProjector (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, a u v = a v u)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (V_bar : Submodule ℝ V) [CompleteSpace V_bar] {ℓ : V →ₗ[ℝ] ℝ} {u u_h : V}
    (hu : ∀ v : V, a v u = ℓ v) (hu_h_mem : u_h ∈ V_bar)
    (hu_h : ∀ v ∈ V_bar, a v u_h = ℓ v) :
    u_h = energyProjector a hsym hα ha V_bar u :=
  energyProjector_eq_of_variational a hsym hα ha V_bar hu_h_mem fun v hv ↦
    (hu_h v hv).trans (hu v).symm

end EnergyProjector

/-! ### Abstract Fine-Scale Green's Operator and Static Condensation -/

section FineScaleGreen

variable {F V U W : Type*}
  [AddCommGroup F] [Module ℝ F]
  [AddCommGroup V] [Module ℝ V]
  [AddCommGroup U] [Module ℝ U]
  [AddCommGroup W] [Module ℝ W]

/-- The **abstract fine-scale Green's operator**
`G' = G - G ∘ₗ Pt ∘ₗ M_inv ∘ₗ P ∘ₗ G : F →ₗ[ℝ] V` obtained by Schur-complement elimination of
coarse-scale constraints `P u' = 0` enforced via `Pt`. -/
@[expose] def fineScaleGreen (G : F →ₗ[ℝ] V) (P : V →ₗ[ℝ] U) (Pt : U →ₗ[ℝ] F)
    (M_inv : U →ₗ[ℝ] U) : F →ₗ[ℝ] V :=
  G - G ∘ₗ Pt ∘ₗ M_inv ∘ₗ P ∘ₗ G

/-- Definitional unfolding of `FiniteElement.fineScaleGreen`. -/
theorem fineScaleGreen_def (G : F →ₗ[ℝ] V) (P : V →ₗ[ℝ] U) (Pt : U →ₗ[ℝ] F)
    (M_inv : U →ₗ[ℝ] U) :
    fineScaleGreen G P Pt M_inv = G - G ∘ₗ Pt ∘ₗ M_inv ∘ₗ P ∘ₗ G :=
  rfl

/-- Evaluation formula for `FiniteElement.fineScaleGreen`. -/
@[simp]
theorem fineScaleGreen_apply (G : F →ₗ[ℝ] V) (P : V →ₗ[ℝ] U) (Pt : U →ₗ[ℝ] F)
    (M_inv : U →ₗ[ℝ] U) (f : F) :
    fineScaleGreen G P Pt M_inv f = G f - G (Pt (M_inv (P (G f)))) :=
  rfl

/-- Left-annihilation property: if `M_inv` is a right inverse to `P ∘ₗ G ∘ₗ Pt`, then
`P ∘ₗ fineScaleGreen G P Pt M_inv = 0`. -/
theorem comp_fineScaleGreen_eq_zero {G : F →ₗ[ℝ] V} {P : V →ₗ[ℝ] U} {Pt : U →ₗ[ℝ] F}
    {M_inv : U →ₗ[ℝ] U} (hright : P ∘ₗ G ∘ₗ Pt ∘ₗ M_inv = LinearMap.id) :
    P ∘ₗ fineScaleGreen G P Pt M_inv = 0 := by
  ext f
  simp only [LinearMap.comp_apply, fineScaleGreen_apply, map_sub, LinearMap.zero_apply]
  have hid := LinearMap.congr_fun hright (P (G f))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
  rw [hid, sub_self]

/-- Right-annihilation property: if `M_inv` is a left inverse to `P ∘ₗ G ∘ₗ Pt`, then
`fineScaleGreen G P Pt M_inv ∘ₗ Pt = 0`. -/
theorem fineScaleGreen_comp_eq_zero {G : F →ₗ[ℝ] V} {P : V →ₗ[ℝ] U} {Pt : U →ₗ[ℝ] F}
    {M_inv : U →ₗ[ℝ] U} (hleft : M_inv ∘ₗ P ∘ₗ G ∘ₗ Pt = LinearMap.id) :
    fineScaleGreen G P Pt M_inv ∘ₗ Pt = 0 := by
  ext μ
  simp only [LinearMap.comp_apply, fineScaleGreen_apply, LinearMap.zero_apply]
  have hid := LinearMap.congr_fun hleft μ
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
  rw [hid, sub_self]

/-- Lagrange multiplier elimination for constrained saddle-point systems: if `L u' + Pt lam = r`,
`P u' = 0`, `G ∘ₗ L = LinearMap.id`, and `M_inv ∘ₗ P ∘ₗ G ∘ₗ Pt = LinearMap.id`, then
`lam = M_inv (P (G r))` and `u' = fineScaleGreen G P Pt M_inv r`. -/
theorem fineScaleGreen_eq_of_constrained {L : V →ₗ[ℝ] F} {G : F →ₗ[ℝ] V} {P : V →ₗ[ℝ] U}
    {Pt : U →ₗ[ℝ] F} {M_inv : U →ₗ[ℝ] U} (hGL : G ∘ₗ L = LinearMap.id)
    (hleft : M_inv ∘ₗ P ∘ₗ G ∘ₗ Pt = LinearMap.id) {u' : V} {lam : U} {r : F}
    (hsys : L u' + Pt lam = r) (hcon : P u' = 0) :
    lam = M_inv (P (G r)) ∧ u' = fineScaleGreen G P Pt M_inv r := by
  have hu_eq : u' + G (Pt lam) = G r := by
    have h1 := congr_arg G hsys
    rw [map_add] at h1
    have hGLu := LinearMap.congr_fun hGL u'
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hGLu
    rwa [hGLu] at h1
  have hPG : P (G (Pt lam)) = P (G r) := by
    have h2 := congr_arg P hu_eq
    rw [map_add, hcon, zero_add] at h2
    exact h2
  have hlam : lam = M_inv (P (G r)) := by
    have hid := LinearMap.congr_fun hleft lam
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
    rw [← hid, hPG]
  refine ⟨hlam, ?_⟩
  rw [fineScaleGreen_apply, ← hlam]
  exact eq_sub_of_add_eq hu_eq

/-- The **coupled fine-scale Schur elimination operator**
`G_S = inv_id_CG' ∘ₗ C ∘ₗ G' : F →ₗ[ℝ] W` resolving the coarse-fine coupling term `C u'` from
`u' = G' (res - C u')`. -/
@[expose] def suyashGreenOperator (C : V →ₗ[ℝ] W) (G' : F →ₗ[ℝ] V) (inv_id_CG' : W →ₗ[ℝ] W) :
    F →ₗ[ℝ] W :=
  inv_id_CG' ∘ₗ C ∘ₗ G'

/-- Definitional unfolding of `FiniteElement.suyashGreenOperator`. -/
theorem suyashGreenOperator_def (C : V →ₗ[ℝ] W) (G' : F →ₗ[ℝ] V) (inv_id_CG' : W →ₗ[ℝ] W) :
    suyashGreenOperator C G' inv_id_CG' = inv_id_CG' ∘ₗ C ∘ₗ G' :=
  rfl

/-- Evaluation formula for `FiniteElement.suyashGreenOperator`. -/
@[simp]
theorem suyashGreenOperator_apply (C : V →ₗ[ℝ] W) (G' : F →ₗ[ℝ] V) (inv_id_CG' : W →ₗ[ℝ] W)
    (f : F) :
    suyashGreenOperator C G' inv_id_CG' f = inv_id_CG' (C (G' f)) :=
  rfl

/-- Elimination of the coarse-fine coupling term: if `u' = G' (res - C u')` and
`inv_id_CG' ∘ₗ (LinearMap.id + C ∘ₗ G') = LinearMap.id`, then
`C u' = suyashGreenOperator C G' inv_id_CG' res`. -/
theorem suyashGreenOperator_elim {C : V →ₗ[ℝ] F} {G' : F →ₗ[ℝ] V} {inv_id_CG' : F →ₗ[ℝ] F}
    (hleft : inv_id_CG' ∘ₗ (LinearMap.id + C ∘ₗ G') = LinearMap.id)
    {u' : V} {res : F} (hu' : u' = G' (res - C u')) :
    C u' = suyashGreenOperator C G' inv_id_CG' res := by
  have hrel : ((LinearMap.id : F →ₗ[ℝ] F) + C ∘ₗ G') (C u') = C (G' res) := by
    have h1 := congr_arg C hu'
    rw [map_sub, map_sub] at h1
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
    exact (eq_add_of_sub_eq h1.symm).symm
  have h2 := congr_arg inv_id_CG' hrel
  have hid := LinearMap.congr_fun hleft (C u')
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
  rw [hid] at h2
  exact h2

/-- Complement identity `LinearMap.id - suyashGreenOperator C G' inv_id_CG' = inv_id_CG'` whenever
`inv_id_CG' ∘ₗ (LinearMap.id + C ∘ₗ G') = LinearMap.id`. -/
theorem id_sub_suyashGreenOperator {C : V →ₗ[ℝ] F} {G' : F →ₗ[ℝ] V} {inv_id_CG' : F →ₗ[ℝ] F}
    (hleft : inv_id_CG' ∘ₗ (LinearMap.id + C ∘ₗ G') = LinearMap.id) :
    LinearMap.id - suyashGreenOperator C G' inv_id_CG' = inv_id_CG' := by
  ext f
  have hid := LinearMap.congr_fun hleft f
  simp only [LinearMap.sub_apply, LinearMap.id_apply, suyashGreenOperator_apply]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add] at hid
  exact sub_eq_of_eq_add hid.symm

/-- Fine-scale recovery from the coupled residual equation `u' = G' (res - C u')`:
`u' = G' ((LinearMap.id - suyashGreenOperator C G' inv_id_CG') res)` and
`u' = G' (inv_id_CG' res)`. -/
theorem fineScale_recovery {C : V →ₗ[ℝ] F} {G' : F →ₗ[ℝ] V} {inv_id_CG' : F →ₗ[ℝ] F}
    (hleft : inv_id_CG' ∘ₗ (LinearMap.id + C ∘ₗ G') = LinearMap.id)
    {u' : V} {res : F} (hu' : u' = G' (res - C u')) :
    u' = G' (((LinearMap.id : F →ₗ[ℝ] F) - suyashGreenOperator C G' inv_id_CG') res) ∧
      u' = G' (inv_id_CG' res) := by
  have helim := suyashGreenOperator_elim hleft hu'
  have h1 :
      u' = G' (((LinearMap.id : F →ₗ[ℝ] F) - suyashGreenOperator C G' inv_id_CG') res) := by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, ← helim]
    exact hu'
  refine ⟨h1, ?_⟩
  rwa [id_sub_suyashGreenOperator hleft] at h1

end FineScaleGreen

/-! ### Discrete Galerkin Inverse Green's Operator -/

section GalerkinInverse

variable {I V X : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **discrete Galerkin inverse Green's operator**
`G_{a, Φ} : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] V` mapping a linear functional `ℓ` to
`∑ j, ((K_{a, Φ})⁻¹ *ᵥ (fun i ↦ ℓ (Φ i))) j • Φ j` in `Submodule.span ℝ (Set.range Φ)`. -/
@[expose] noncomputable def galerkinInverseGreen [Fintype I] [DecidableEq I]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] V where
  toFun ℓ := ∑ j, ((Matrix.galerkinStiffness a Φ)⁻¹ *ᵥ fun i ↦ ℓ (Φ i)) j • Φ j
  map_add' ℓ₁ ℓ₂ := by
    have hvec : (fun i ↦ (ℓ₁ + ℓ₂) (Φ i)) = (fun i ↦ ℓ₁ (Φ i)) + (fun i ↦ ℓ₂ (Φ i)) :=
      funext fun i ↦ LinearMap.add_apply ℓ₁ ℓ₂ (Φ i)
    simp only [hvec, Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r ℓ := by
    have hvec : (fun i ↦ (r • ℓ) (Φ i)) = r • (fun i ↦ ℓ (Φ i)) :=
      funext fun i ↦ LinearMap.smul_apply r ℓ (Φ i)
    simp only [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, RingHom.id_apply]

/-- Definitional unfolding of `FiniteElement.galerkinInverseGreen`. -/
theorem galerkinInverseGreen_def [Fintype I] [DecidableEq I]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) :
    galerkinInverseGreen a Φ =
      { toFun := fun ℓ ↦ ∑ j, ((Matrix.galerkinStiffness a Φ)⁻¹ *ᵥ fun i ↦ ℓ (Φ i)) j • Φ j
        map_add' := fun ℓ₁ ℓ₂ ↦ by
          have hvec : (fun i ↦ (ℓ₁ + ℓ₂) (Φ i)) = (fun i ↦ ℓ₁ (Φ i)) + (fun i ↦ ℓ₂ (Φ i)) :=
            funext fun i ↦ LinearMap.add_apply ℓ₁ ℓ₂ (Φ i)
          simp only [hvec, Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r ℓ ↦ by
          have hvec : (fun i ↦ (r • ℓ) (Φ i)) = r • (fun i ↦ ℓ (Φ i)) :=
            funext fun i ↦ LinearMap.smul_apply r ℓ (Φ i)
          simp only [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
            Finset.smul_sum, RingHom.id_apply] } :=
  rfl

/-- Evaluation formula for `FiniteElement.galerkinInverseGreen`. -/
@[simp]
theorem galerkinInverseGreen_apply [Fintype I] [DecidableEq I]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (ℓ : V →ₗ[ℝ] ℝ) :
    galerkinInverseGreen a Φ ℓ =
      ∑ j, ((Matrix.galerkinStiffness a Φ)⁻¹ *ᵥ fun i ↦ ℓ (Φ i)) j • Φ j :=
  rfl

/-- The image of `FiniteElement.galerkinInverseGreen` lies in `Submodule.span ℝ (Set.range Φ)`. -/
theorem galerkinInverseGreen_mem_span [Fintype I] [DecidableEq I]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (ℓ : V →ₗ[ℝ] ℝ) :
    galerkinInverseGreen a Φ ℓ ∈ Submodule.span ℝ (Set.range Φ) :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Right-slot discrete Galerkin variational identity: when `Matrix.galerkinStiffness a Φ` is
invertible (`IsUnit`), `a (galerkinInverseGreen a Φ ℓ) w = ℓ w` for all
`w ∈ Submodule.span ℝ (Set.range Φ)`. -/
theorem galerkinInverseGreen_variational_right [Fintype I] [DecidableEq I]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : I → V} (hunit : IsUnit (Matrix.galerkinStiffness a Φ))
    (ℓ : V →ₗ[ℝ] ℝ) {w : V} (hw : w ∈ Submodule.span ℝ (Set.range Φ)) :
    a (galerkinInverseGreen a Φ ℓ) w = ℓ w := by
  have hbasis : ∀ i : I, a (galerkinInverseGreen a Φ ℓ) (Φ i) = ℓ (Φ i) := by
    intro i
    rw [galerkinInverseGreen_apply, ← Matrix.mulVec_galerkinStiffness_apply,
      Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hbasis i
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [map_smul, smul_eq_mul, hx]

/-- Symmetric discrete Galerkin variational identity: when `Matrix.galerkinStiffness a Φ` is
invertible (`IsUnit`) and `a` is symmetric on `Submodule.span ℝ (Set.range Φ)`,
`a w (galerkinInverseGreen a Φ ℓ) = ℓ w` for all `w ∈ Submodule.span ℝ (Set.range Φ)`. -/
theorem galerkinInverseGreen_variational [Fintype I] [DecidableEq I]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : I → V} (hunit : IsUnit (Matrix.galerkinStiffness a Φ))
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    (ℓ : V →ₗ[ℝ] ℝ) {w : V} (hw : w ∈ Submodule.span ℝ (Set.range Φ)) :
    a w (galerkinInverseGreen a Φ ℓ) = ℓ w := by
  rw [hsym w hw _ (galerkinInverseGreen_mem_span a Φ ℓ)]
  exact galerkinInverseGreen_variational_right hunit ℓ hw

/-- The **discrete Galerkin Green's kernel**
`G_h(x, s) = ∑ i, ∑ j, (K_{a, Φ})⁻¹_{ij} Φ_i(x) Φ_j(s)` induced by a family of nodal shape
evaluations `Φ_val : I → X → ℝ`. -/
@[expose] noncomputable def galerkinGreenKernel [Fintype I] [DecidableEq I]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (Φ_val : I → X → ℝ) (x s : X) : ℝ :=
  ∑ i, ∑ j, (Matrix.galerkinStiffness a Φ)⁻¹ i j * Φ_val i x * Φ_val j s

/-- Definitional unfolding of `FiniteElement.galerkinGreenKernel`. -/
theorem galerkinGreenKernel_def [Fintype I] [DecidableEq I]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (Φ_val : I → X → ℝ) (x s : X) :
    galerkinGreenKernel a Φ Φ_val x s =
      ∑ i, ∑ j, (Matrix.galerkinStiffness a Φ)⁻¹ i j * Φ_val i x * Φ_val j s :=
  rfl

/-- Evaluation formula for `FiniteElement.galerkinGreenKernel`. -/
@[simp]
theorem galerkinGreenKernel_apply [Fintype I] [DecidableEq I]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (Φ_val : I → X → ℝ) (x s : X) :
    galerkinGreenKernel a Φ Φ_val x s =
      ∑ i, ∑ j, (Matrix.galerkinStiffness a Φ)⁻¹ i j * Φ_val i x * Φ_val j s :=
  rfl

/-- Symmetry of the discrete Galerkin Green's kernel `G_h(x, s) = G_h(s, x)` when `a` is
symmetric on `Submodule.span ℝ (Set.range Φ)`. -/
theorem galerkinGreenKernel_symm [Fintype I] [DecidableEq I]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : I → V}
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    (Φ_val : I → X → ℝ) (x s : X) :
    galerkinGreenKernel a Φ Φ_val x s = galerkinGreenKernel a Φ Φ_val s x := by
  have hK_symm : (Matrix.galerkinStiffness a Φ).IsSymm :=
    Matrix.isSymm_galerkinStiffness_of_span hsym
  have hinv_symm : (Matrix.galerkinStiffness a Φ)⁻¹.IsSymm := by
    rw [Matrix.IsSymm]
    calc (Matrix.galerkinStiffness a Φ)⁻¹ᵀ
        = ((Matrix.galerkinStiffness a Φ)ᵀ)⁻¹ := Matrix.transpose_nonsing_inv _
      _ = (Matrix.galerkinStiffness a Φ)⁻¹ := by rw [hK_symm.eq]
  simp only [galerkinGreenKernel_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : (Matrix.galerkinStiffness a Φ)⁻¹ i j = (Matrix.galerkinStiffness a Φ)⁻¹ j i :=
    congrFun (congrFun hinv_symm j) i
  rw [hij]
  ring

end GalerkinInverse

/-! ### Domain-Authentic Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def coupledSpdForm :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y ↦ 2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1)
      (fun x₁ x₂ y ↦ by simp only [PiLp.add_apply]; ring)
      (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
      (fun x y₁ y₂ ↦ by simp only [PiLp.add_apply]; ring)
      (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring))
    6 fun x y ↦ by
      have hx0 : |x 0| ≤ ‖x‖ := by
        simpa using PiLp.norm_apply_le x (0 : Fin 2)
      have hx1 : |x 1| ≤ ‖x‖ := by
        simpa using PiLp.norm_apply_le x (1 : Fin 2)
      have hy0 : |y 0| ≤ ‖y‖ := by
        simpa using PiLp.norm_apply_le y (0 : Fin 2)
      have hy1 : |y 1| ≤ ‖y‖ := by
        simpa using PiLp.norm_apply_le y (1 : Fin 2)
      have h00 : |x 0 * y 0| ≤ ‖x‖ * ‖y‖ := by
        rw [abs_mul]; exact mul_le_mul hx0 hy0 (abs_nonneg _) (norm_nonneg _)
      have h01 : |x 0 * y 1| ≤ ‖x‖ * ‖y‖ := by
        rw [abs_mul]; exact mul_le_mul hx0 hy1 (abs_nonneg _) (norm_nonneg _)
      have h10 : |x 1 * y 0| ≤ ‖x‖ * ‖y‖ := by
        rw [abs_mul]; exact mul_le_mul hx1 hy0 (abs_nonneg _) (norm_nonneg _)
      have h11 : |x 1 * y 1| ≤ ‖x‖ * ‖y‖ := by
        rw [abs_mul]; exact mul_le_mul hx1 hy1 (abs_nonneg _) (norm_nonneg _)
      have htri : |2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1| ≤
          2 * |x 0 * y 0| + |x 0 * y 1| + |x 1 * y 0| + 2 * |x 1 * y 1| := by
        have h1 := abs_add_le (2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0) (2 * x 1 * y 1)
        have h2 := abs_add_le (2 * x 0 * y 0 + x 0 * y 1) (x 1 * y 0)
        have h3 := abs_add_le (2 * x 0 * y 0) (x 0 * y 1)
        have h4 : |2 * x 0 * y 0| = 2 * |x 0 * y 0| := by
          rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h5 : |2 * x 1 * y 1| = 2 * |x 1 * y 1| := by
          rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]
      linarith

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` with the non-diagonal symmetric positive
definite form `a(x, y) = 2 x₀ y₀ + x₀ y₁ + x₁ y₀ + 2 x₁ y₁` and the 1-dimensional coarse subspace
`V_bar = span{e₀}`: computes `energyProjector a ... u = (u₀ + u₁ / 2) • e₀` (demonstrating
non-trivial off-diagonal coupling) and matches `galerkinInverseGreen` on `Φ = ![e₀]`. -/
theorem exists_energyProjector_galerkinInverseGreen_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (hsym : ∀ u v, a u v = a v u)
      (ha : ∀ v, (1 : ℝ) * ‖v‖ ^ 2 ≤ a v v)
      (V_bar : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (Φ : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsUnit (Matrix.galerkinStiffness a.toLinearMap₁₂ Φ) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2),
        energyProjector a hsym one_pos ha V_bar u =
          (u 0 + u 1 / 2) • EuclideanSpace.single 0 (1 : ℝ)) ∧
      (∀ ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
        galerkinInverseGreen a.toLinearMap₁₂ Φ ℓ =
          ((1 / 2 : ℝ) * ℓ (EuclideanSpace.single 0 (1 : ℝ))) •
            EuclideanSpace.single 0 (1 : ℝ)) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2),
        galerkinInverseGreen a.toLinearMap₁₂ Φ (a u).toLinearMap =
          energyProjector a hsym one_pos ha V_bar u) := by
  let a := coupledSpdForm
  have ha_eval : ∀ x y : EuclideanSpace ℝ (Fin 2),
      a x y = 2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := fun x y ↦ rfl
  have hsym : ∀ u v, a u v = a v u := fun u v ↦ by
    rw [ha_eval, ha_eval]
    ring
  have ha : ∀ v, (1 : ℝ) * ‖v‖ ^ 2 ≤ a v v := fun v ↦ by
    rw [ha_eval, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0 + v 1)]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  let V_bar : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let Φ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  have hK_eq : Matrix.galerkinStiffness a.toLinearMap₁₂ Φ = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.galerkinStiffness_apply, Φ, ha_eval, he₀_0, he₀_1]
  have hK_unit : IsUnit (Matrix.galerkinStiffness a.toLinearMap₁₂ Φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hK_eq, Matrix.det_fin_one]
    norm_num
  have hK_inv : (Matrix.galerkinStiffness a.toLinearMap₁₂ Φ)⁻¹ =
      Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [hK_eq, Matrix.mul_apply]
  have hproj : ∀ u : EuclideanSpace ℝ (Fin 2),
      energyProjector a hsym one_pos ha V_bar u = (u 0 + u 1 / 2) • e₀ := by
    intro u
    refine (energyProjector_eq_of_variational a hsym one_pos ha V_bar
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀))) ?_).symm
    intro v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [ha_eval, ha_eval, he₀_0, he₀_1]
    ring
  have hgal : ∀ ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
      galerkinInverseGreen a.toLinearMap₁₂ Φ ℓ = ((1 / 2 : ℝ) * ℓ e₀) • e₀ := by
    intro ℓ
    simp [galerkinInverseGreen_apply, hK_inv, Matrix.mulVec, dotProduct, Φ]
  refine ⟨a, hsym, ha, V_bar, Φ, hK_unit, hproj, hgal, fun u ↦ ?_⟩
  rw [hgal, hproj]
  congr 1
  simp only [ContinuousLinearMap.coe_coe]
  rw [ha_eval, he₀_0, he₀_1]
  ring

end Witnesses

end FiniteElement
