module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Local Hybrid High-Order (HHO) Operators, Stabilization, Stability, and Elliptic Projector

Single-cell theory of Hybrid High-Order (HHO) discretizations on real inner product and Hilbert
spaces: local Neumann potential reconstruction `p_K`, difference and bridged stabilization `S_∂K`,
local bilinear form `â_K(η; ·, ·)` with Cauchy–Schwarz, local discrete energy seminorm and norm
equivalence with `η > 0` scaling, the elliptic projector `e_K = p_K ∘ I_K` with full bilinear
Pythagoras, and a concrete 1D `k = 0` HHO witness on `(0, h)` with sharpness at `η = 0`.

## Main declarations

* Reconstruction: `IsGradForm`, `existsUnique_neumannPotential`, `existsUnique_localPotentialRecon`,
  `localPotentialRecon`, `localPotentialRecon_apply_poly`,
  `gradForm_sub_localPotentialRecon_eq_zero`.
* Stabilization & form: `localStabilization`, `localStabilization_eq_sub_bridge`,
  `localStabilization_apply_poly`, `localStabForm`, `localBilinForm`,
  `abs_localBilinForm_le_sqrt`.
* Stability: `localEnergyNormSq`, `localEnergyNorm`, `HasLocalNormEquiv`, `abs_localBilinForm_le`,
  `HasLocalNormEquiv.of_one`.
* Elliptic projector: `ellipticProjector`, `ellipticProjector_idem`,
  `gradForm_eq_ellipticProjector_add_sub`, `gradForm_self_eq_ellipticProjector_add_sub`.
* 1D `k = 0` witness: `isGradForm_oneDimP0GradForm`, `not_isGradForm_zero`, `oneDimP0Recon`,
  `oneDimP0Stab`, `hasLocalNormEquiv_oneDimP0`, `not_hasLocalNormEquiv_oneDimP0_zero`.
-/

public section
noncomputable section
open scoped InnerProductSpace
namespace HybridHighOrder

/-! ### 1. Local Neumann Potential Reconstruction -/

section PotentialReconstruction
variable {V_K V_F P : Type*} [AddCommGroup V_K] [Module ℝ V_K]
  [AddCommGroup V_F] [Module ℝ V_F] [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- A symmetric bounded bilinear form `gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ` whose kernel is the constant
subspace `C : Submodule ℝ P` and which is uniformly coercive on `Cᗮ`. -/
def IsGradForm (gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (C : Submodule ℝ P) : Prop :=
  (∀ u v : P, gradForm u v = gradForm v u) ∧
    (∃ M : ℝ, ∀ u v : P, |gradForm u v| ≤ M * ‖u‖ * ‖v‖) ∧
    (∀ c ∈ C, ∀ w : P, gradForm c w = 0) ∧
    (∃ γ : ℝ, 0 < γ ∧ ∀ u ∈ Cᗮ, γ * ‖u‖ * ‖u‖ ≤ gradForm u u)

@[simp, grind =]
theorem isGradForm_iff {gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ} {C : Submodule ℝ P} :
    IsGradForm gradForm C ↔
      (∀ u v : P, gradForm u v = gradForm v u) ∧
        (∃ M : ℝ, ∀ u v : P, |gradForm u v| ≤ M * ‖u‖ * ‖v‖) ∧
        (∀ c ∈ C, ∀ w : P, gradForm c w = 0) ∧
        (∃ γ : ℝ, 0 < γ ∧ ∀ u ∈ Cᗮ, γ * ‖u‖ * ‖u‖ ≤ gradForm u u) := by rfl

namespace IsGradForm
variable {gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ} {C : Submodule ℝ P}

/-- Symmetry of `gradForm`. -/
theorem symm (h : IsGradForm gradForm C) (u v : P) : gradForm u v = gradForm v u := h.1 u v

/-- Left annihilation of constants `c ∈ C`. -/
theorem apply_left_eq_zero (h : IsGradForm gradForm C) {c : P} (hc : c ∈ C) (w : P) :
    gradForm c w = 0 := h.2.2.1 c hc w

/-- Right annihilation of constants `c ∈ C`. -/
theorem apply_right_eq_zero (h : IsGradForm gradForm C) (w : P) {c : P} (hc : c ∈ C) :
    gradForm w c = 0 := by rw [h.symm w c, h.apply_left_eq_zero hc w]

/-- Positive semidefiniteness of `gradForm` when `C` admits an orthogonal projection. -/
theorem apply_self_nonneg (h : IsGradForm gradForm C) [C.HasOrthogonalProjection] (u : P) :
    0 ≤ gradForm u u := by
  obtain ⟨γ, hγ, hcoer⟩ := h.2.2.2
  have hC : C.starProjection u ∈ C := Submodule.starProjection_apply_mem C u
  have hval : gradForm u u = gradForm (u - C.starProjection u) (u - C.starProjection u) := by
    nth_rw 1 2 [show u = C.starProjection u + (u - C.starProjection u) by simp]
    simp only [map_add, LinearMap.add_apply, h.apply_left_eq_zero hC,
      h.apply_right_eq_zero _ hC, zero_add, add_zero]
  rw [hval]
  exact (by positivity : 0 ≤ γ * ‖u - C.starProjection u‖ * ‖u - C.starProjection u‖).trans
    (hcoer _ (Submodule.sub_starProjection_mem_orthogonal u))

/-- A vector `u : P` lies in `C` whenever `gradForm u w = 0` for all `w : P`. -/
theorem mem_of_forall_eq_zero (h : IsGradForm gradForm C) [C.HasOrthogonalProjection] {u : P}
    (hu : ∀ w : P, gradForm u w = 0) : u ∈ C := by
  obtain ⟨γ, hγ, hcoer⟩ := h.2.2.2
  set r : P := u - C.starProjection u
  have hrr : gradForm r r = 0 := by
    simp only [r, map_sub, LinearMap.sub_apply, hu,
      h.apply_left_eq_zero (Submodule.starProjection_apply_mem C u), sub_self]
  have hle : γ * ‖r‖ * ‖r‖ ≤ 0 := by
    simpa [hrr] using hcoer r (Submodule.sub_starProjection_mem_orthogonal u)
  have hnorm : ‖r‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (Ne.symm hne)
    linarith [mul_pos (mul_pos hγ hpos) hpos]
  rw [show u = C.starProjection u from sub_eq_zero.mp (norm_eq_zero.mp hnorm)]
  exact Submodule.starProjection_apply_mem C u

/-- The kernel of `gradForm` coincides with the constant subspace `C`. -/
theorem mem_ker_iff (h : IsGradForm gradForm C) [C.HasOrthogonalProjection] {u : P} :
    (∀ w : P, gradForm u w = 0) ↔ u ∈ C :=
  ⟨h.mem_of_forall_eq_zero, fun hu w ↦ h.apply_left_eq_zero hu w⟩

/-- Continuous restriction of `gradForm` to the orthogonal complement `Cᗮ`. -/
def restrictOrthogonalCLM (h : IsGradForm gradForm C) : Cᗮ →L[ℝ] Cᗮ →L[ℝ] ℝ :=
  (gradForm.compl₁₂ Cᗮ.subtype Cᗮ.subtype).mkContinuous₂ (Classical.choose h.2.1) fun x y ↦ by
    change |gradForm x.1 y.1| ≤ Classical.choose h.2.1 * ‖(x : P)‖ * ‖(y : P)‖
    exact Classical.choose_spec h.2.1 x.1 y.1

@[simp]
theorem restrictOrthogonalCLM_apply (h : IsGradForm gradForm C) (x y : Cᗮ) :
    h.restrictOrthogonalCLM x y = gradForm x.1 y.1 := by
  simp only [restrictOrthogonalCLM, LinearMap.mkContinuous₂_apply, LinearMap.compl₁₂_apply,
    Submodule.coe_subtype]

/-- Coercivity of `HybridHighOrder.IsGradForm.restrictOrthogonalCLM` on `Cᗮ`. -/
theorem isCoercive_restrictOrthogonalCLM (h : IsGradForm gradForm C) :
    IsCoercive h.restrictOrthogonalCLM := by
  obtain ⟨γ, hγ, hcoer⟩ := h.2.2.2
  exact ⟨γ, hγ, fun x ↦ by rw [restrictOrthogonalCLM_apply]; exact hcoer x.1 x.2⟩
end IsGradForm

private lemma gradForm_add_smul_eq_of_orth {gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ} {C : Submodule ℝ P}
    [C.HasOrthogonalProjection] (hGrad : IsGradForm gradForm C) {oneP : P} (hOneMem : oneP ∈ C)
    (ℓ : StrongDual ℝ P) (hCompat : ∀ c ∈ C, ℓ c = 0) {uO : Cᗮ}
    (huO : ∀ y : Cᗮ, gradForm uO.1 y.1 = ℓ y.1) (α : ℝ) (w : P) :
    gradForm (uO.1 + α • oneP) w = ℓ w := by
  have hwC : C.starProjection w ∈ C := Submodule.starProjection_apply_mem C w
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hGrad.apply_left_eq_zero hOneMem w, smul_zero, add_zero]
  nth_rw 1 2 [show w = C.starProjection w + (w - C.starProjection w) by simp]
  rw [map_add, map_add, hGrad.apply_right_eq_zero uO.1 hwC, hCompat _ hwC, zero_add, zero_add]
  exact huO ⟨w - C.starProjection w, Submodule.sub_starProjection_mem_orthogonal w⟩

section CompleteRecon
variable [CompleteSpace P] {gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ} {C : Submodule ℝ P}

/-- The **local HHO potential reconstruction operator** `p_K : (V_K × V_F) →ₗ[ℝ] P`, constructed
via Lax–Milgram on `Cᗮ` plus mean-value closure along `oneP ∈ C`. -/
def localPotentialRecon (hGrad : IsGradForm gradForm C) (mean : P →ₗ[ℝ] ℝ) (oneP : P)
    (meanK : V_K →ₗ[ℝ] ℝ) (rhs : (V_K × V_F) →ₗ[ℝ] StrongDual ℝ P) : (V_K × V_F) →ₗ[ℝ] P :=
  let hCoer : IsCoercive hGrad.restrictOrthogonalCLM := hGrad.isCoercive_restrictOrthogonalCLM
  let restrictDual : StrongDual ℝ P →ₗ[ℝ] StrongDual ℝ Cᗮ :=
    ((ContinuousLinearMap.compL ℝ Cᗮ P ℝ).flip Cᗮ.subtypeL).toLinearMap
  let uO : (V_K × V_F) →ₗ[ℝ] P :=
    Cᗮ.subtype.comp (hCoer.solutionOfFunctional.toLinearMap.comp (restrictDual.comp rhs))
  uO + ((mean oneP)⁻¹ • (meanK.comp (LinearMap.fst ℝ V_K V_F) - mean.comp uO)).smulRight oneP

theorem localPotentialRecon_def (hGrad : IsGradForm gradForm C) (mean : P →ₗ[ℝ] ℝ) (oneP : P)
    (meanK : V_K →ₗ[ℝ] ℝ) (rhs : (V_K × V_F) →ₗ[ℝ] StrongDual ℝ P) (v : V_K × V_F) :
    localPotentialRecon hGrad mean oneP meanK rhs v =
      (IsCoercive.solutionOfFunctional hGrad.isCoercive_restrictOrthogonalCLM
          ((rhs v).comp Cᗮ.subtypeL) : P) +
        ((meanK v.1 - mean (IsCoercive.solutionOfFunctional hGrad.isCoercive_restrictOrthogonalCLM
          ((rhs v).comp Cᗮ.subtypeL) : P)) / mean oneP) • oneP := by
  simp only [localPotentialRecon, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.smulRight_apply, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- The local potential reconstruction satisfies `mean (p_K v) = meanK v.1`. -/
@[simp, grind =]
theorem mean_localPotentialRecon (hGrad : IsGradForm gradForm C) (mean : P →ₗ[ℝ] ℝ) {oneP : P}
    (hMean : mean oneP ≠ 0) (meanK : V_K →ₗ[ℝ] ℝ) (rhs : (V_K × V_F) →ₗ[ℝ] StrongDual ℝ P)
    (v : V_K × V_F) : mean (localPotentialRecon hGrad mean oneP meanK rhs v) = meanK v.1 := by
  rw [localPotentialRecon_def, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hMean,
    add_sub_cancel]

variable [C.HasOrthogonalProjection]

/-- **Existence and uniqueness of the local Neumann potential** solving `gradForm p w = ℓ w`
for all `w : P` with mean-value closure `mean p = m`. -/
theorem existsUnique_neumannPotential (hGrad : IsGradForm gradForm C) (mean : P →ₗ[ℝ] ℝ)
    {oneP : P} (hC_span : C = ℝ ∙ oneP) (hMean : mean oneP ≠ 0) (ℓ : StrongDual ℝ P)
    (hCompat : ∀ c ∈ C, ℓ c = 0) (m : ℝ) :
    ∃! p : P, (∀ w : P, gradForm p w = ℓ w) ∧ mean p = m := by
  have hOneMem : oneP ∈ C := by rw [hC_span]; exact Submodule.mem_span_singleton_self oneP
  have hCoer := hGrad.isCoercive_restrictOrthogonalCLM
  let ℓO : StrongDual ℝ Cᗮ := ℓ.comp Cᗮ.subtypeL; let uO : Cᗮ := hCoer.solutionOfFunctional ℓO
  have huO (y : Cᗮ) : gradForm uO.1 y.1 = ℓ y.1 := by
    simpa only [uO, ℓO, IsGradForm.restrictOrthogonalCLM_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] using hCoer.apply_solutionOfFunctional_eq ℓO y
  let α : ℝ := (m - mean uO.1) / mean oneP
  have hsolGrad := gradForm_add_smul_eq_of_orth hGrad hOneMem ℓ hCompat huO α
  have hsolMean : mean (uO.1 + α • oneP) = m := by
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hMean, add_sub_cancel]
  refine ⟨uO.1 + α • oneP, ⟨hsolGrad, hsolMean⟩, fun q ⟨hqGrad, hqMean⟩ ↦ ?_⟩
  have hdiff (w : P) : gradForm (q - (uO.1 + α • oneP)) w = 0 := by
    rw [map_sub, LinearMap.sub_apply, hqGrad w, hsolGrad w, sub_self]
  have hmem : q - (uO.1 + α • oneP) ∈ ℝ ∙ oneP := by
    rw [← hC_span]; exact hGrad.mem_of_forall_eq_zero hdiff
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have hm0 : mean (q - (uO.1 + α • oneP)) = 0 := by rw [map_sub, hqMean, hsolMean, sub_self]
  rw [← ht, map_smul, smul_eq_mul, mul_eq_zero] at hm0
  rw [hm0.resolve_right hMean, zero_smul] at ht; exact sub_eq_zero.mp ht.symm

/-- **Existence and uniqueness of the local HHO potential reconstruction** for `v̂ ∈ V_K × V_F`. -/
theorem existsUnique_localPotentialRecon (hGrad : IsGradForm gradForm C) (mean : P →ₗ[ℝ] ℝ)
    {oneP : P} (hC_span : C = ℝ ∙ oneP) (hMean : mean oneP ≠ 0) (meanK : V_K →ₗ[ℝ] ℝ)
    (rhs : (V_K × V_F) →ₗ[ℝ] StrongDual ℝ P) (hCompat : ∀ v : V_K × V_F, ∀ c ∈ C, rhs v c = 0)
    (v : V_K × V_F) : ∃! p : P, (∀ w : P, gradForm p w = rhs v w) ∧ mean p = meanK v.1 :=
  existsUnique_neumannPotential hGrad mean hC_span hMean (rhs v) (hCompat v) (meanK v.1)

/-- The local potential reconstruction solves `gradForm (p_K v) w = rhs v w` for all `w : P`. -/
@[simp, grind =]
theorem gradForm_localPotentialRecon (hGrad : IsGradForm gradForm C) (mean : P →ₗ[ℝ] ℝ)
    {oneP : P} (hC_span : C = ℝ ∙ oneP) (meanK : V_K →ₗ[ℝ] ℝ)
    (rhs : (V_K × V_F) →ₗ[ℝ] StrongDual ℝ P) (hCompat : ∀ v : V_K × V_F, ∀ c ∈ C, rhs v c = 0)
    (v : V_K × V_F) (w : P) :
    gradForm (localPotentialRecon hGrad mean oneP meanK rhs v) w = rhs v w := by
  rw [localPotentialRecon_def]
  have hOneMem : oneP ∈ C := by rw [hC_span]; exact Submodule.mem_span_singleton_self oneP
  refine gradForm_add_smul_eq_of_orth hGrad hOneMem (rhs v) (hCompat v) (fun y ↦ ?_) _ w
  simpa only [IsGradForm.restrictOrthogonalCLM_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] using
    IsCoercive.apply_solutionOfFunctional_eq hGrad.isCoercive_restrictOrthogonalCLM
      ((rhs v).comp Cᗮ.subtypeL) y

/-- Uniqueness characterization of `HybridHighOrder.localPotentialRecon`. -/
theorem eq_localPotentialRecon (hGrad : IsGradForm gradForm C) (mean : P →ₗ[ℝ] ℝ) {oneP : P}
    (hC_span : C = ℝ ∙ oneP) (hMean : mean oneP ≠ 0) (meanK : V_K →ₗ[ℝ] ℝ)
    (rhs : (V_K × V_F) →ₗ[ℝ] StrongDual ℝ P) (hCompat : ∀ v : V_K × V_F, ∀ c ∈ C, rhs v c = 0)
    {v : V_K × V_F} {p : P} (hpGrad : ∀ w : P, gradForm p w = rhs v w)
    (hpMean : mean p = meanK v.1) : p = localPotentialRecon hGrad mean oneP meanK rhs v :=
  (existsUnique_localPotentialRecon hGrad mean hC_span hMean meanK rhs hCompat v).unique
    ⟨hpGrad, hpMean⟩ ⟨gradForm_localPotentialRecon hGrad mean hC_span meanK rhs hCompat v,
      mean_localPotentialRecon hGrad mean hMean meanK rhs v⟩

/-- **Polynomial invariance**: if `rhs (I_K u) w = gradForm u w` and `meanK (I_K u).1 = mean u`,
then `p_K (I_K u) = u` for every `u : P`. -/
theorem localPotentialRecon_apply_poly (hGrad : IsGradForm gradForm C) (mean : P →ₗ[ℝ] ℝ)
    {oneP : P} (hC_span : C = ℝ ∙ oneP) (hMean : mean oneP ≠ 0) (meanK : V_K →ₗ[ℝ] ℝ)
    (rhs : (V_K × V_F) →ₗ[ℝ] StrongDual ℝ P) (hCompat : ∀ v : V_K × V_F, ∀ c ∈ C, rhs v c = 0)
    (I_K : P →ₗ[ℝ] V_K × V_F) (hRhs : ∀ u w : P, rhs (I_K u) w = gradForm u w)
    (hMeanK : ∀ u : P, meanK (I_K u).1 = mean u) (u : P) :
    localPotentialRecon hGrad mean oneP meanK rhs (I_K u) = u :=
  (eq_localPotentialRecon hGrad mean hC_span hMean meanK rhs hCompat
    (fun w ↦ (hRhs u w).symm) (hMeanK u).symm).symm

/-- **`gradForm`-orthogonality**: if `rhs (I_K u) w = gradFull u w`, then
`gradFull u w - gradForm (p_K (I_K u)) w = 0`. -/
theorem gradForm_sub_localPotentialRecon_eq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (hGrad : IsGradForm gradForm C) (mean : P →ₗ[ℝ] ℝ) {oneP : P} (hC_span : C = ℝ ∙ oneP)
    (meanK : V_K →ₗ[ℝ] ℝ) (rhs : (V_K × V_F) →ₗ[ℝ] StrongDual ℝ P)
    (hCompat : ∀ v : V_K × V_F, ∀ c ∈ C, rhs v c = 0) (I_K : H →ₗ[ℝ] V_K × V_F)
    (gradFull : H →ₗ[ℝ] P →ₗ[ℝ] ℝ) (hGreen : ∀ u : H, ∀ w : P, rhs (I_K u) w = gradFull u w)
    (u : H) (w : P) :
    gradFull u w - gradForm (localPotentialRecon hGrad mean oneP meanK rhs (I_K u)) w = 0 := by
  rw [gradForm_localPotentialRecon hGrad mean hC_span meanK rhs hCompat, hGreen u w, sub_self]
end CompleteRecon
end PotentialReconstruction

/-! ### 2. Local Stabilization Operator and Local Bilinear Form -/

section Stabilization
variable {V_K V_F P : Type*} [AddCommGroup V_K] [Module ℝ V_K]
  [AddCommGroup V_F] [Module ℝ V_F] [AddCommGroup P] [Module ℝ P]
  (p_K : (V_K × V_F) →ₗ[ℝ] P) (piK : P →ₗ[ℝ] V_K) (piFP : P →ₗ[ℝ] V_F) (piFK : V_K →ₗ[ℝ] V_F)

/-- The **local HHO stabilization difference operator**
`S_∂K(v_K, v_∂K) = (v_∂K - Π_∂K^P (p_K v̂)) - Π_∂K^K (v_K - Π_K (p_K v̂))`. -/
def localStabilization : (V_K × V_F) →ₗ[ℝ] V_F :=
  (LinearMap.snd ℝ V_K V_F - piFP.comp p_K) - piFK.comp (LinearMap.fst ℝ V_K V_F - piK.comp p_K)

@[simp, grind =]
theorem localStabilization_apply (v : V_K × V_F) :
    localStabilization p_K piK piFP piFK v = (v.2 - piFP (p_K v)) - piFK (v.1 - piK (p_K v)) := by
  rfl

/-- **Bridged stabilization equivalence**: if `piFP ∘ embedK = piFK`, then `S_∂K(v̂)` equals
`v_∂K - Π_∂K^P (embedK v_K + (p_K v̂ - embedK (Π_K (p_K v̂))))`. -/
theorem localStabilization_eq_sub_bridge (embedK : V_K →ₗ[ℝ] P) (hComp : piFP.comp embedK = piFK)
    (v : V_K × V_F) :
    localStabilization p_K piK piFP piFK v =
      v.2 - piFP (embedK v.1 + (p_K v - embedK (piK (p_K v)))) := by
  have hfk (z : V_K) : piFK z = piFP (embedK z) := by
    simpa [LinearMap.comp_apply] using (DFunLike.congr_fun hComp z).symm
  rw [localStabilization_apply, hfk (v.1 - piK (p_K v)), map_add, map_sub, map_sub, map_sub]; abel

/-- **Polynomial consistency**: `localStabilization` vanishes on `(Π_K w, Π_∂K^P w)` whenever
`p_K (Π_K w, Π_∂K^P w) = w`. -/
theorem localStabilization_apply_poly {w : P} (hPoly : p_K (piK w, piFP w) = w) :
    localStabilization p_K piK piFP piFK (piK w, piFP w) = 0 := by simp [hPoly]
end Stabilization

section LocalBilinearForm
variable {V_K V_F P : Type*} [AddCommGroup V_K] [Module ℝ V_K]
  [SeminormedAddCommGroup V_F] [InnerProductSpace ℝ V_F] [AddCommGroup P] [Module ℝ P]

section StabForm
variable (S_F : (V_K × V_F) →ₗ[ℝ] V_F) (scaleF : V_F →ₗ[ℝ] V_F)

/-- Unscaled stabilization bilinear form `s_K(v̂, ŵ) = ⟪scaleF (S_F v̂), scaleF (S_F ŵ)⟫_ℝ`. -/
def localStabForm : (V_K × V_F) →ₗ[ℝ] (V_K × V_F) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w ↦ ⟪scaleF (S_F v), scaleF (S_F w)⟫_ℝ)
    (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
    (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right])

@[simp, grind =]
theorem localStabForm_apply (v w : V_K × V_F) :
    localStabForm S_F scaleF v w = ⟪scaleF (S_F v), scaleF (S_F w)⟫_ℝ := by rfl

/-- Symmetry of `HybridHighOrder.localStabForm`. -/
theorem localStabForm_symm (v w : V_K × V_F) :
    localStabForm S_F scaleF v w = localStabForm S_F scaleF w v := real_inner_comm _ _

/-- Diagonal norm-squared identity for `HybridHighOrder.localStabForm`. -/
theorem localStabForm_self (v : V_K × V_F) :
    localStabForm S_F scaleF v v = ‖scaleF (S_F v)‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Positive semidefiniteness of `HybridHighOrder.localStabForm`. -/
theorem localStabForm_self_nonneg (v : V_K × V_F) : 0 ≤ localStabForm S_F scaleF v v := by
  rw [localStabForm_self]; exact sq_nonneg _
end StabForm

variable (gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (p_K : (V_K × V_F) →ₗ[ℝ] P)
  (S_F : (V_K × V_F) →ₗ[ℝ] V_F) (scaleF : V_F →ₗ[ℝ] V_F)

/-- Local HHO stiffness form `â_K(η; v̂, ŵ) = gradForm (p_K v̂) (p_K ŵ) + η * s_K(v̂, ŵ)`. -/
def localBilinForm (η : ℝ) : (V_K × V_F) →ₗ[ℝ] (V_K × V_F) →ₗ[ℝ] ℝ :=
  gradForm.compl₁₂ p_K p_K + η • localStabForm S_F scaleF

theorem localBilinForm_def (η : ℝ) (v w : V_K × V_F) :
    localBilinForm gradForm p_K S_F scaleF η v w =
      gradForm (p_K v) (p_K w) + η * localStabForm S_F scaleF v w := by rfl

@[simp, grind =]
theorem localBilinForm_apply (η : ℝ) (v w : V_K × V_F) :
    localBilinForm gradForm p_K S_F scaleF η v w =
      gradForm (p_K v) (p_K w) + η * ⟪scaleF (S_F v), scaleF (S_F w)⟫_ℝ := by rfl

/-- Symmetry of `HybridHighOrder.localBilinForm` when `gradForm` is symmetric. -/
theorem localBilinForm_symm {gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ}
    (hSymm : ∀ u w : P, gradForm u w = gradForm w u) (η : ℝ) (v w : V_K × V_F) :
    localBilinForm gradForm p_K S_F scaleF η v w =
      localBilinForm gradForm p_K S_F scaleF η w v := by
  rw [localBilinForm_def, localBilinForm_def, hSymm, localStabForm_symm]

/-- Positive semidefiniteness of `HybridHighOrder.localBilinForm` for `0 ≤ η`. -/
theorem localBilinForm_self_nonneg {gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ}
    (hNonneg : ∀ u : P, 0 ≤ gradForm u u) {η : ℝ} (hη : 0 ≤ η) (v : V_K × V_F) :
    0 ≤ localBilinForm gradForm p_K S_F scaleF η v v :=
  add_nonneg (hNonneg (p_K v)) (mul_nonneg hη (localStabForm_self_nonneg S_F scaleF v))

private lemma sq_apply_le_mul_self_of_symm_nonneg {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (hSymm : ∀ x y : X, B x y = B y x)
    (hNonneg : ∀ x : X, 0 ≤ B x x) (x y : X) : (B x y) ^ 2 ≤ B x x * B y y := by
  have hquad (t : ℝ) : 0 ≤ B y y * t ^ 2 + 2 * B x y * t + B x x := by
    have h0 := hNonneg (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    rw [hSymm y x] at h0; linarith
  rcases eq_or_lt_of_le (hNonneg y) with hy0 | hypos
  · have hxy0 : B x y = 0 := by
      by_contra hne
      have hc := hquad (-(B x x + 1) / (2 * B x y))
      rw [← hy0, zero_mul, zero_add, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)] at hc
      linarith
    rw [hxy0, ← hy0]; simp
  · have ht := hquad (-(B x y) / B y y)
    rw [show B y y * (-(B x y) / B y y) ^ 2 + 2 * B x y * (-(B x y) / B y y) + B x x =
        (B x x * B y y - (B x y) ^ 2) / B y y by field_simp [hypos.ne']; ring,
      div_nonneg_iff] at ht
    rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **Cauchy–Schwarz for `localBilinForm`**: if `gradForm` is symmetric PSD and `0 ≤ η`, then
`|â_K(η; v̂, ŵ)| ≤ √(â_K(η; v̂, v̂)) * √(â_K(η; ŵ, ŵ))`. -/
theorem abs_localBilinForm_le_sqrt {gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ}
    (hSymm : ∀ u w : P, gradForm u w = gradForm w u) (hNonneg : ∀ u : P, 0 ≤ gradForm u u)
    {η : ℝ} (hη : 0 ≤ η) (v w : V_K × V_F) :
    |localBilinForm gradForm p_K S_F scaleF η v w| ≤
      Real.sqrt (localBilinForm gradForm p_K S_F scaleF η v v) *
        Real.sqrt (localBilinForm gradForm p_K S_F scaleF η w w) := by
  have hsq := sq_apply_le_mul_self_of_symm_nonneg (localBilinForm gradForm p_K S_F scaleF η)
    (localBilinForm_symm p_K S_F scaleF hSymm η)
    (localBilinForm_self_nonneg p_K S_F scaleF hNonneg hη) v w
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
    Real.sq_sqrt (localBilinForm_self_nonneg p_K S_F scaleF hNonneg hη v),
    Real.sq_sqrt (localBilinForm_self_nonneg p_K S_F scaleF hNonneg hη w)]
  exact hsq
end LocalBilinearForm

/-! ### 3. Local Discrete Energy Seminorm, Norm Equivalence, and Parameter Scaling -/

section EnergyNormAndStability
variable {V_K V_F P : Type*} [AddCommGroup V_K] [Module ℝ V_K]
  [SeminormedAddCommGroup V_F] [InnerProductSpace ℝ V_F] [AddCommGroup P] [Module ℝ P]

section EnergyNorm
variable (cellGradForm : V_K →ₗ[ℝ] V_K →ₗ[ℝ] ℝ) (traceK : V_K →ₗ[ℝ] V_F) (scaleF : V_F →ₗ[ℝ] V_F)

/-- Squared local discrete energy seminorm `cellGradForm v_K v_K + ‖scaleF (traceK v_K - v_F)‖²`. -/
def localEnergyNormSq (v : V_K × V_F) : ℝ :=
  cellGradForm v.1 v.1 + ‖scaleF (traceK v.1 - v.2)‖ ^ 2

@[simp, grind =]
theorem localEnergyNormSq_apply (v : V_K × V_F) :
    localEnergyNormSq cellGradForm traceK scaleF v =
      cellGradForm v.1 v.1 + ‖scaleF (traceK v.1 - v.2)‖ ^ 2 := by rfl

/-- Nonnegativity of `HybridHighOrder.localEnergyNormSq`. -/
theorem localEnergyNormSq_nonneg {cellGradForm : V_K →ₗ[ℝ] V_K →ₗ[ℝ] ℝ}
    (hNonneg : ∀ u : V_K, 0 ≤ cellGradForm u u) (v : V_K × V_F) :
    0 ≤ localEnergyNormSq cellGradForm traceK scaleF v := add_nonneg (hNonneg v.1) (sq_nonneg _)

/-- Local discrete energy seminorm `‖v̂‖_{V̂_K} = √(localEnergyNormSq ... v̂)`. -/
def localEnergyNorm (v : V_K × V_F) : ℝ :=
  Real.sqrt (localEnergyNormSq cellGradForm traceK scaleF v)

theorem localEnergyNorm_def (v : V_K × V_F) :
    localEnergyNorm cellGradForm traceK scaleF v =
      Real.sqrt (localEnergyNormSq cellGradForm traceK scaleF v) := by rfl

/-- Nonnegativity of `HybridHighOrder.localEnergyNorm`. -/
theorem localEnergyNorm_nonneg (v : V_K × V_F) :
    0 ≤ localEnergyNorm cellGradForm traceK scaleF v := Real.sqrt_nonneg _

@[simp]
theorem localEnergyNorm_sq {cellGradForm : V_K →ₗ[ℝ] V_K →ₗ[ℝ] ℝ}
    (hNonneg : ∀ u : V_K, 0 ≤ cellGradForm u u) (v : V_K × V_F) :
    (localEnergyNorm cellGradForm traceK scaleF v) ^ 2 =
      localEnergyNormSq cellGradForm traceK scaleF v :=
  Real.sq_sqrt (localEnergyNormSq_nonneg traceK scaleF hNonneg v)
end EnergyNorm

/-- Equivalence between `â_K(η; v̂, v̂)` and `‖v̂‖_{V̂_K}^2` with positive constants `(α, β)`. -/
def HasLocalNormEquiv (gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (p_K : (V_K × V_F) →ₗ[ℝ] P)
    (S_F : (V_K × V_F) →ₗ[ℝ] V_F) (scaleF : V_F →ₗ[ℝ] V_F)
    (cellGradForm : V_K →ₗ[ℝ] V_K →ₗ[ℝ] ℝ) (traceK : V_K →ₗ[ℝ] V_F) (η α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧
    ∀ v : V_K × V_F,
      α * localEnergyNormSq cellGradForm traceK scaleF v ≤
        localBilinForm gradForm p_K S_F scaleF η v v ∧
      localBilinForm gradForm p_K S_F scaleF η v v ≤
        β * localEnergyNormSq cellGradForm traceK scaleF v

section NormEquivProps
variable {gradForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ} {p_K : (V_K × V_F) →ₗ[ℝ] P}
  {S_F : (V_K × V_F) →ₗ[ℝ] V_F} {scaleF : V_F →ₗ[ℝ] V_F}
  {cellGradForm : V_K →ₗ[ℝ] V_K →ₗ[ℝ] ℝ} {traceK : V_K →ₗ[ℝ] V_F}

@[simp, grind =]
theorem hasLocalNormEquiv_iff {η α β : ℝ} :
    HasLocalNormEquiv gradForm p_K S_F scaleF cellGradForm traceK η α β ↔
      0 < α ∧ 0 < β ∧
        ∀ v : V_K × V_F,
          α * localEnergyNormSq cellGradForm traceK scaleF v ≤
            localBilinForm gradForm p_K S_F scaleF η v v ∧
          localBilinForm gradForm p_K S_F scaleF η v v ≤
            β * localEnergyNormSq cellGradForm traceK scaleF v := by rfl

/-- **Off-diagonal boundedness from diagonal norm equivalence via Cauchy–Schwarz**:
`|â_K(η; v̂, ŵ)| ≤ β * ‖v̂‖_{V̂_K} * ‖ŵ‖_{V̂_K}` for all `v̂, ŵ : V_K × V_F`. -/
theorem abs_localBilinForm_le (hSymm : ∀ u w : P, gradForm u w = gradForm w u)
    (hNonneg : ∀ u : P, 0 ≤ gradForm u u) {η α β : ℝ} (hη : 0 ≤ η)
    (hEq : HasLocalNormEquiv gradForm p_K S_F scaleF cellGradForm traceK η α β) (v w : V_K × V_F) :
    |localBilinForm gradForm p_K S_F scaleF η v w| ≤
      β * localEnergyNorm cellGradForm traceK scaleF v *
        localEnergyNorm cellGradForm traceK scaleF w := by
  have hβ := hEq.2.1; have hcs := abs_localBilinForm_le_sqrt p_K S_F scaleF hSymm hNonneg hη v w
  have hbd (x : V_K × V_F) : Real.sqrt (localBilinForm gradForm p_K S_F scaleF η x x) ≤
      Real.sqrt β * localEnergyNorm cellGradForm traceK scaleF x := by
    rw [localEnergyNorm_def, ← Real.sqrt_mul hβ.le]; exact Real.sqrt_le_sqrt (hEq.2.2 x).2
  calc _ ≤ (Real.sqrt β * localEnergyNorm cellGradForm traceK scaleF v) *
              (Real.sqrt β * localEnergyNorm cellGradForm traceK scaleF w) :=
        hcs.trans (mul_le_mul (hbd v) (hbd w) (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (localEnergyNorm_nonneg _ _ _ _)))
    _ = (Real.sqrt β * Real.sqrt β) * localEnergyNorm cellGradForm traceK scaleF v *
          localEnergyNorm cellGradForm traceK scaleF w := by ring
    _ = _ := by rw [Real.mul_self_sqrt hβ.le]

/-- **Parameter scaling in `η > 0`**: norm equivalence at `η = 1` with `(α₁, β₁)` implies norm
equivalence at any `η > 0` with `(min 1 η * α₁, max 1 η * β₁)`. -/
theorem HasLocalNormEquiv.of_one (hNonneg : ∀ u : P, 0 ≤ gradForm u u) {α₁ β₁ η : ℝ} (hη : 0 < η)
    (hEq : HasLocalNormEquiv gradForm p_K S_F scaleF cellGradForm traceK 1 α₁ β₁) :
    HasLocalNormEquiv gradForm p_K S_F scaleF cellGradForm traceK η
      (min 1 η * α₁) (max 1 η * β₁) := by
  have hmin : 0 < min 1 η := lt_min zero_lt_one hη
  have hmax : 0 < max 1 η := lt_max_of_lt_left zero_lt_one
  refine ⟨mul_pos hmin hEq.1, mul_pos hmax hEq.2.1, fun v ↦ ?_⟩
  have hv := hEq.2.2 v; have hg := hNonneg (p_K v)
  have hs := localStabForm_self_nonneg S_F scaleF v
  have h1 : localBilinForm gradForm p_K S_F scaleF 1 v v =
      gradForm (p_K v) (p_K v) + localStabForm S_F scaleF v v := by rw [localBilinForm_def, one_mul]
  have hηv := localBilinForm_def gradForm p_K S_F scaleF η v v
  have hlo : min 1 η * localBilinForm gradForm p_K S_F scaleF 1 v v ≤
      localBilinForm gradForm p_K S_F scaleF η v v := by
    rw [h1, hηv, mul_add]
    exact add_le_add (by nlinarith [min_le_left (1 : ℝ) η])
      (mul_le_mul_of_nonneg_right (min_le_right 1 η) hs)
  have hhi : localBilinForm gradForm p_K S_F scaleF η v v ≤
      max 1 η * localBilinForm gradForm p_K S_F scaleF 1 v v := by
    rw [h1, hηv, mul_add]
    exact add_le_add (by nlinarith [le_max_left (1 : ℝ) η])
      (mul_le_mul_of_nonneg_right (le_max_right 1 η) hs)
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hv.1 hmin.le],
    by nlinarith [mul_le_mul_of_nonneg_left hv.2 hmax.le]⟩
end NormEquivProps
end EnergyNormAndStability

/-! ### 4. Local Elliptic Projector and Full Bilinear Pythagoras Identity -/

section EllipticProjector
variable {H V_K V_F P : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup V_K] [Module ℝ V_K]
  [AddCommGroup V_F] [Module ℝ V_F] [AddCommGroup P] [Module ℝ P]
  (p_K : (V_K × V_F) →ₗ[ℝ] P) (I_K : H →ₗ[ℝ] V_K × V_F)

/-- The **local elliptic projector** `e_K = p_K ∘ I_K : H →ₗ[ℝ] P`. -/
def ellipticProjector : H →ₗ[ℝ] P := p_K.comp I_K

@[simp, grind =]
theorem ellipticProjector_apply (u : H) : ellipticProjector p_K I_K u = p_K (I_K u) := by rfl

/-- Polynomial invariance of `ellipticProjector` on embedded polynomials `embedP : P →ₗ[ℝ] H`. -/
theorem ellipticProjector_apply_poly (embedP : P →ₗ[ℝ] H)
    (hPoly : ∀ w : P, p_K (I_K (embedP w)) = w) (w : P) :
    ellipticProjector p_K I_K (embedP w) = w := hPoly w

/-- Idempotence of the elliptic projector on `H`. -/
theorem ellipticProjector_idem (embedP : P →ₗ[ℝ] H)
    (hPoly : ∀ w : P, p_K (I_K (embedP w)) = w) (u : H) :
    ellipticProjector p_K I_K (embedP (ellipticProjector p_K I_K u)) =
      ellipticProjector p_K I_K u := hPoly _

section Pythagoras
variable (gradH : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (embedP : P →ₗ[ℝ] H)

/-- **`gradForm`-orthogonality**: `gradH (u - embedP (e_K u)) (embedP w) = 0` for all `u, w`. -/
theorem gradForm_sub_ellipticProjector
    (hOrth : ∀ u : H, ∀ w : P, gradH (embedP (p_K (I_K u))) (embedP w) = gradH u (embedP w))
    (u : H) (w : P) : gradH (u - embedP (ellipticProjector p_K I_K u)) (embedP w) = 0 := by
  rw [map_sub, LinearMap.sub_apply, ellipticProjector_apply, hOrth u w, sub_self]

/-- **Full bilinear Pythagoras identity**:
`gradH u v = gradH (e_K u) (e_K v) + gradH (u - e_K u) (v - e_K v)` (via `embedP`). -/
theorem gradForm_eq_ellipticProjector_add_sub (hSymm : ∀ x y : H, gradH x y = gradH y x)
    (hOrth : ∀ u : H, ∀ w : P, gradH (embedP (p_K (I_K u))) (embedP w) = gradH u (embedP w))
    (u v : H) :
    gradH u v =
      gradH (embedP (ellipticProjector p_K I_K u)) (embedP (ellipticProjector p_K I_K v)) +
        gradH (u - embedP (ellipticProjector p_K I_K u))
          (v - embedP (ellipticProjector p_K I_K v)) := by
  set pu := embedP (ellipticProjector p_K I_K u); set pv := embedP (ellipticProjector p_K I_K v)
  have h1 : gradH (u - pu) pv = 0 :=
    gradForm_sub_ellipticProjector p_K I_K gradH embedP hOrth u (ellipticProjector p_K I_K v)
  have h2 : gradH pu (v - pv) = 0 := by
    rw [hSymm pu (v - pv)]
    exact gradForm_sub_ellipticProjector p_K I_K gradH embedP hOrth v (ellipticProjector p_K I_K u)
  nth_rw 1 [show u = pu + (u - pu) by simp, show v = pv + (v - pv) by simp]
  simp only [map_add, LinearMap.add_apply, h1, h2]; ring

/-- **Diagonal energy Pythagoras corollary** for the elliptic projector. -/
theorem gradForm_self_eq_ellipticProjector_add_sub (hSymm : ∀ x y : H, gradH x y = gradH y x)
    (hOrth : ∀ u : H, ∀ w : P, gradH (embedP (p_K (I_K u))) (embedP w) = gradH u (embedP w))
    (u : H) :
    gradH u u =
      gradH (embedP (ellipticProjector p_K I_K u)) (embedP (ellipticProjector p_K I_K u)) +
        gradH (u - embedP (ellipticProjector p_K I_K u))
          (u - embedP (ellipticProjector p_K I_K u)) :=
  gradForm_eq_ellipticProjector_add_sub p_K I_K gradH embedP hSymm hOrth u u

/-- **Error-form bilinear Pythagoras**:
`gradH (e_K u - u) (e_K v - v) = gradH u v - gradH (e_K u) (e_K v)` (via `embedP`). -/
theorem gradForm_ellipticProjector_sub_eq_sub (hSymm : ∀ x y : H, gradH x y = gradH y x)
    (hOrth : ∀ u : H, ∀ w : P, gradH (embedP (p_K (I_K u))) (embedP w) = gradH u (embedP w))
    (u v : H) :
    gradH (embedP (ellipticProjector p_K I_K u) - u) (embedP (ellipticProjector p_K I_K v) - v) =
      gradH u v -
        gradH (embedP (ellipticProjector p_K I_K u)) (embedP (ellipticProjector p_K I_K v)) := by
  have hpyth := gradForm_eq_ellipticProjector_add_sub p_K I_K gradH embedP hSymm hOrth u v
  have hneg : gradH (embedP (ellipticProjector p_K I_K u) - u)
        (embedP (ellipticProjector p_K I_K v) - v) =
      gradH (u - embedP (ellipticProjector p_K I_K u))
        (v - embedP (ellipticProjector p_K I_K v)) := by
    rw [← neg_sub u, ← neg_sub v, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  linarith
end Pythagoras
end EllipticProjector

/-! ### 5. Concrete 1D `k = 0` HHO Witness on `(0, h)` and Sharpness at `η = 0` -/

section OneDimP0Witness
private abbrev e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- 1D `P_1(0, h)` gradient form `∫_0^h p' q' dx = h * p 1 * q 1` on `EuclideanSpace ℝ (Fin 2)`
encoding `p(x) = p 0 + p 1 * (x - h / 2)`. -/
def oneDimP0GradForm (h : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q ↦ h * p 1 * q 1) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp, grind =]
theorem oneDimP0GradForm_apply (h : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    oneDimP0GradForm h p q = h * p 1 * q 1 := by rfl

/-- Constant subspace `C = ℝ ∙ e_0` of `EuclideanSpace ℝ (Fin 2)`. -/
def oneDimP0ConstSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e0

/-- Mean-value functional `p ↦ p 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def oneDimP0Mean : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap

@[simp, grind =]
theorem oneDimP0Mean_apply (p : EuclideanSpace ℝ (Fin 2)) : oneDimP0Mean p = p 0 := by rfl

/-- `oneDimP0GradForm h` satisfies `IsGradForm` on `oneDimP0ConstSubmodule` for `h > 0`. -/
theorem isGradForm_oneDimP0GradForm {h : ℝ} (hh : 0 < h) :
    IsGradForm (oneDimP0GradForm h) oneDimP0ConstSubmodule := by
  refine ⟨fun u v ↦ by simp; ring, ⟨h, fun u v ↦ ?_⟩, ?_, ⟨h, hh, fun u hu ↦ ?_⟩⟩
  · have hu1 : |u 1| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u (1 : Fin 2)
    have hv1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v (1 : Fin 2)
    rw [oneDimP0GradForm_apply, abs_mul, abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu1 hh.le) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hv1 (mul_nonneg hh.le (norm_nonneg u)))
  · intro c hc w; rcases Submodule.mem_span_singleton.mp hc with ⟨a, rfl⟩; simp [e0]
  · have hu0 : u 0 = 0 := by
      simpa [e0, EuclideanSpace.inner_single_left] using
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self e0) hu
    have hns : ‖u‖ ^ 2 = u 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hu0]; ring
    rw [oneDimP0GradForm_apply]; nlinarith [hns]

/-- Negative witness for `IsGradForm`: the zero bilinear form is not coercive on `Cᗮ`. -/
theorem not_isGradForm_zero :
    ¬ IsGradForm (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
        oneDimP0ConstSubmodule := by
  rintro ⟨_, _, _, γ, hγ, hcoer⟩
  have he1 : e1 ∈ oneDimP0ConstSubmoduleᗮ := by
    rw [oneDimP0ConstSubmodule, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e0, e1, EuclideanSpace.inner_single_left]
  have hle := hcoer e1 he1; have hnorm : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.single]
  rw [hnorm, LinearMap.zero_apply, LinearMap.zero_apply, mul_one, mul_one] at hle; linarith

/-- Neumann right-hand side `rhs (v_K, (v_L, v_R)) w = (v_R - v_L) * w 1` on `(0, h)`. -/
def oneDimP0Rhs :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun v := (v.2 1 - v.2 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  map_add' _ _ := by ext; simp [add_apply, smul_apply]; ring
  map_smul' _ _ := by ext; simp [smul_apply]; ring

@[simp, grind =]
theorem oneDimP0Rhs_apply (v : ℝ × EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    oneDimP0Rhs v w = (v.2 1 - v.2 0) * w 1 := by rfl

/-- Neumann compatibility of `HybridHighOrder.oneDimP0Rhs` on constant polynomials. -/
theorem oneDimP0Rhs_compat (v : ℝ × EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (hc : c ∈ oneDimP0ConstSubmodule) : oneDimP0Rhs v c = 0 := by
  rcases Submodule.mem_span_singleton.mp hc with ⟨a, rfl⟩; simp [e0]

/-- Local potential reconstruction operator for 1D `k = 0` HHO on `(0, h)`. -/
def oneDimP0Recon {h : ℝ} (hh : 0 < h) :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  localPotentialRecon (isGradForm_oneDimP0GradForm hh) oneDimP0Mean e0 LinearMap.id oneDimP0Rhs

/-- Closed form: `p_K(v_K, (v_L, v_R)) = (v_K, (v_R - v_L) / h)`. -/
theorem oneDimP0Recon_apply {h : ℝ} (hh : 0 < h) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    oneDimP0Recon hh v = v.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      ((v.2 1 - v.2 0) / h) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  symm
  refine eq_localPotentialRecon (isGradForm_oneDimP0GradForm hh) oneDimP0Mean
    rfl (by simp [e0]) LinearMap.id oneDimP0Rhs oneDimP0Rhs_compat (fun w ↦ ?_) (by simp)
  simp only [oneDimP0GradForm_apply, oneDimP0Rhs_apply, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.single, PiLp.single_apply, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
    smul_eq_mul, mul_zero, zero_add, mul_one]; field_simp [hh.ne']

/-- Face trace of a cell constant `v_K ∈ ℝ` to the two endpoints `(v_K, v_K)`. -/
def oneDimP0TraceK : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id.smulRight (e0 + e1)

@[simp, grind =]
theorem oneDimP0TraceK_apply (a : ℝ) (i : Fin 2) : oneDimP0TraceK a i = a := by
  fin_cases i <;> simp [oneDimP0TraceK, e0, e1]

/-- Face trace of an affine polynomial `(a, b)` representing `a + b * (x - h / 2)` at `0`, `h`. -/
def oneDimP0TraceP (h : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := (p 0 - (h / 2) * p 1) • e0 + (p 0 + (h / 2) * p 1) • e1
  map_add' _ _ := by ext i; fin_cases i <;> simp [e0, e1] <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [e0, e1] <;> ring

@[simp, grind =]
theorem oneDimP0TraceP_apply_zero (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    oneDimP0TraceP h p 0 = p 0 - (h / 2) * p 1 := by simp [oneDimP0TraceP, e0, e1]

@[simp, grind =]
theorem oneDimP0TraceP_apply_one (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    oneDimP0TraceP h p 1 = p 0 + (h / 2) * p 1 := by simp [oneDimP0TraceP, e0, e1]

/-- Square-root boundary scaling `h^{-1/2} • id` on `EuclideanSpace ℝ (Fin 2)`. -/
def oneDimP0ScaleF (h : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt h)⁻¹ • LinearMap.id

@[simp, grind =]
theorem oneDimP0ScaleF_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    oneDimP0ScaleF h x = (Real.sqrt h)⁻¹ • x := by rfl

/-- Local stabilization operator for 1D `k = 0` HHO on `(0, h)`. -/
def oneDimP0Stab {h : ℝ} (hh : 0 < h) :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  localStabilization (oneDimP0Recon hh) oneDimP0Mean (oneDimP0TraceP h) oneDimP0TraceK

/-- Exact 1D `k = 0` stabilization: both endpoint residuals equal `(v_L + v_R) / 2 - v_K`. -/
theorem oneDimP0Stab_apply {h : ℝ} (hh : 0 < h) (v : ℝ × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    oneDimP0Stab hh v i = (v.2 0 + v.2 1) / 2 - v.1 := by
  have h0 : oneDimP0Recon hh v 0 = v.1 := by rw [oneDimP0Recon_apply hh v]; simp
  have h1 : oneDimP0Recon hh v 1 = (v.2 1 - v.2 0) / h := by rw [oneDimP0Recon_apply hh v]; simp
  rw [oneDimP0Stab, localStabilization_apply]; fin_cases i
  · change v.2 0 - oneDimP0TraceP h (oneDimP0Recon hh v) 0 -
      oneDimP0TraceK (v.1 - oneDimP0Mean (oneDimP0Recon hh v)) 0 = _
    simp only [oneDimP0TraceP_apply_zero, oneDimP0TraceK_apply, oneDimP0Mean_apply, h0, h1]
    field_simp [hh.ne']; ring
  · change v.2 1 - oneDimP0TraceP h (oneDimP0Recon hh v) 1 -
      oneDimP0TraceK (v.1 - oneDimP0Mean (oneDimP0Recon hh v)) 1 = _
    simp only [oneDimP0TraceP_apply_one, oneDimP0TraceK_apply, oneDimP0Mean_apply, h0, h1]
    field_simp [hh.ne']; ring

/-- Closed form of the 1D `k = 0` local bilinear form:
`â_K(η; v̂, v̂) = h⁻¹ * ((v_R - v_L)^2 + 2 * η * ((v_L + v_R) / 2 - v_K)^2)`. -/
theorem localBilinForm_oneDimP0_self {h : ℝ} (hh : 0 < h) (η : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    localBilinForm (oneDimP0GradForm h) (oneDimP0Recon hh) (oneDimP0Stab hh) (oneDimP0ScaleF h)
        η v v = h⁻¹ * ((v.2 1 - v.2 0) ^ 2 + 2 * η * ((v.2 0 + v.2 1) / 2 - v.1) ^ 2) := by
  have h1 : oneDimP0Recon hh v 1 = (v.2 1 - v.2 0) / h := by rw [oneDimP0Recon_apply hh v]; simp
  rw [localBilinForm_def, localStabForm_self, oneDimP0ScaleF_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg h), inv_pow, Real.sq_sqrt hh.le,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, oneDimP0Stab_apply hh v 0,
    oneDimP0Stab_apply hh v 1, oneDimP0GradForm_apply, h1]; field_simp [hh.ne']; ring

/-- Closed form of the 1D `k = 0` squared discrete energy seminorm:
`‖v̂‖_{V̂_K}^2 = h⁻¹ * ((v_K - v_L)^2 + (v_K - v_R)^2)`. -/
theorem localEnergyNormSq_oneDimP0 {h : ℝ} (hh : 0 < h) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    localEnergyNormSq (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) oneDimP0TraceK (oneDimP0ScaleF h) v =
      h⁻¹ * ((v.1 - v.2 0) ^ 2 + (v.1 - v.2 1) ^ 2) := by
  rw [localEnergyNormSq_apply, LinearMap.zero_apply, LinearMap.zero_apply, zero_add,
    oneDimP0ScaleF_apply, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg h), inv_pow, Real.sq_sqrt hh.le,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, oneDimP0TraceK_apply]

/-- **Unconditional local norm equivalence for 1D `k = 0` HHO**: for all `h > 0` and `η > 0`,
`â_K(η; ·, ·)` is equivalent to the discrete energy seminorm with constants `(min 2 η, max 2 η)`. -/
theorem hasLocalNormEquiv_oneDimP0 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) :
    HasLocalNormEquiv (oneDimP0GradForm h) (oneDimP0Recon hh) (oneDimP0Stab hh)
      (oneDimP0ScaleF h) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) oneDimP0TraceK η (min 2 η) (max 2 η) := by
  refine ⟨lt_min two_pos hη, lt_max_of_lt_left two_pos, fun v ↦ ?_⟩
  rw [localBilinForm_oneDimP0_self hh η v, localEnergyNormSq_oneDimP0 hh v,
    show (v.1 - v.2 0) ^ 2 + (v.1 - v.2 1) ^ 2 =
      ((v.2 1 - v.2 0) ^ 2) / 2 + 2 * ((v.2 0 + v.2 1) / 2 - v.1) ^ 2 by ring]
  set d := (v.2 1 - v.2 0) ^ 2; set m := ((v.2 0 + v.2 1) / 2 - v.1) ^ 2
  have hd : 0 ≤ d := sq_nonneg _; have hm : 0 ≤ m := sq_nonneg _
  have hinv : 0 ≤ h⁻¹ := inv_nonneg.mpr hh.le
  have hlo : min 2 η * (d / 2 + 2 * m) ≤ d + 2 * η * m := by
    nlinarith [min_le_left (2 : ℝ) η, min_le_right (2 : ℝ) η]
  have hhi : d + 2 * η * m ≤ max 2 η * (d / 2 + 2 * m) := by
    nlinarith [le_max_left (2 : ℝ) η, le_max_right (2 : ℝ) η]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlo hinv],
    by nlinarith [mul_le_mul_of_nonneg_left hhi hinv]⟩

/-- **Sharpness of `η > 0`**: at `η = 0`, 1D `k = 0` HHO fails `HasLocalNormEquiv` for all `α, β`,
witnessed by `v̂ = (1, (0, 0))` with energy `2 / h` and `â_K(0; v̂, v̂) = 0`. -/
theorem not_hasLocalNormEquiv_oneDimP0_zero {h : ℝ} (hh : 0 < h) (α β : ℝ) :
    ¬ HasLocalNormEquiv (oneDimP0GradForm h) (oneDimP0Recon hh) (oneDimP0Stab hh)
        (oneDimP0ScaleF h) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) oneDimP0TraceK 0 α β := by
  intro hEq; have hα := hEq.1
  have hlow := (hEq.2.2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).1
  rw [localBilinForm_oneDimP0_self hh 0, localEnergyNormSq_oneDimP0 hh] at hlow
  simp only [PiLp.zero_apply, sub_zero, zero_add, mul_zero, add_zero, one_pow,
    sub_self, zero_pow two_ne_zero] at hlow
  linarith [show (0 : ℝ) < α * (h⁻¹ * (1 + 1)) by positivity]
end OneDimP0Witness
end HybridHighOrder
end
