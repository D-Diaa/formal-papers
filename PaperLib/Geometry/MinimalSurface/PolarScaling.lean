module

public import PaperLib.Geometry.MinimalSurface.MultiValuedGraph

/-!
# Polar Rescaling Invariance for Multi-Valued Minimal Graphs

Homothety rescaling `rescalePolar μ u (ρ, θ) = μ * u (μ⁻¹ * ρ, θ)` and domain rescaling
`rescalePolarDomain μ S = {(ρ, θ) | (μ⁻¹ * ρ, θ) ∈ S}` for multi-valued minimal graphs over the
universal polar cover `polarCover = (0, ∞) × ℝ`.

Rescaling radial and vertical coordinates simultaneously by `μ ≠ 0` (leaving `θ` fixed) preserves
the intrinsic polar gradient norm squared `polarGradSq`, scales the polar minimal surface PDE
operator `polarMinimalGraphOp` homogeneously by `μ⁻¹`, scales vertical sheet separation linearly
by `μ`, acts as 3D dilation `x ↦ μ • x` on `polarGraphPoint` and `polarGraphImage`, preserves
`HasDisjointSheetsOn`, and for `0 < μ` yields exact biconditional invariance of
`IsPolarMinimalGraphOn`, `MultiValuedMinimalGraph`, and `EmbeddedMultiValuedMinimalGraph`.

## Main declarations

- `rescalePolar`, `rescalePolarDomain`: polar homothety and domain rescaling with algebraic,
  composition/inverse, openness, `polarCover` invariance, and `polarDomain` / `polarClosedDomain` /
  `polarNValuedDomain` scaling APIs.
- Regularity & derivative scaling: `continuousOn_rescalePolar`, `contDiffOn_rescalePolar`,
  `polarRho_rescalePolar`, `polarTheta_rescalePolar`, `polarGradSq_rescalePolar`,
  `polarRhoRho_rescalePolar`, `polarRhoTheta_rescalePolar`, `polarThetaTheta_rescalePolar`, and
  `polarMinimalGraphOp_rescalePolar`.
- Geometry & PDE invariance: `sheetSeparation_rescalePolar`, `polarGraphPoint_rescalePolar`,
  `polarGraphImage_rescalePolar`, `HasDisjointSheetsOn.rescalePolar`,
  `IsPolarMinimalGraphOn.rescalePolar`, `MultiValuedMinimalGraph.rescalePolar`,
  `EmbeddedMultiValuedMinimalGraph.rescalePolar`, and their `_iff` equivalences.
- Witnesses & sharpness: `rescalePolar_helicoidPolar`, positive active witnesses, zero-scale
  (`μ ≠ 0`) and negative-scale (`0 < μ`) sharpness counterexamples.
-/

public section

namespace MinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Polar rescaling maps and domains -/

/-- Polar homothety rescaling `(ρ, θ) ↦ μ * u (μ⁻¹ * ρ, θ)` of a multi-valued graphing function
`u : ℝ × ℝ → ℝ` on the polar cover. At `μ = 0`, Mathlib's totalized `0⁻¹ = 0` collapses the map to
`0`; guard geometric scaling identities involving `μ⁻¹` with `μ ≠ 0` or `0 < μ`. -/
noncomputable def rescalePolar (μ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  μ * u (μ⁻¹ * p.1, p.2)

section RescalePolarDefs
variable (μ : ℝ) (u : ℝ × ℝ → ℝ)

/-- Unfolding identity for `rescalePolar`. -/
theorem rescalePolar_def : rescalePolar μ u = fun p : ℝ × ℝ ↦ μ * u (μ⁻¹ * p.1, p.2) := by rfl

/-- Pointwise evaluation formula for `rescalePolar`. -/
@[simp, grind =] theorem rescalePolar_apply (p : ℝ × ℝ) :
    rescalePolar μ u p = μ * u (μ⁻¹ * p.1, p.2) := by rfl

/-- Polar rescaling commutes with negation. -/
@[simp, grind =] theorem rescalePolar_neg : rescalePolar μ (-u) = -rescalePolar μ u := by
  funext p; simp only [rescalePolar_apply, Pi.neg_apply, mul_neg]

/-- Polar rescaling is additive in the height function. -/
theorem rescalePolar_add (v : ℝ × ℝ → ℝ) :
    rescalePolar μ (u + v) = rescalePolar μ u + rescalePolar μ v := by
  funext p; simp only [rescalePolar_apply, Pi.add_apply, mul_add]

/-- Adding a constant height `c` before rescaling shifts the rescaled graph by `μ * c`. -/
theorem rescalePolar_add_const (c : ℝ) :
    rescalePolar μ (fun p ↦ u p + c) = fun p ↦ rescalePolar μ u p + μ * c := by
  funext p; simp only [rescalePolar_apply, mul_add]

/-- Polar rescaling commutes with vertical scalar multiplication. -/
theorem rescalePolar_const_mul (c : ℝ) :
    rescalePolar μ (fun p ↦ c * u p) = fun p ↦ c * rescalePolar μ u p := by
  funext p; simp only [rescalePolar_apply]; ring
end RescalePolarDefs

/-- Rescaling by `1` leaves `u` unchanged. -/
@[simp, grind =] theorem rescalePolar_one (u : ℝ × ℝ → ℝ) : rescalePolar 1 u = u := by
  funext p; simp only [rescalePolar_apply, inv_one, one_mul]

/-- Rescaling by `0` collapses any function `u` to the zero function. -/
@[simp, grind =] theorem rescalePolar_zero (u : ℝ × ℝ → ℝ) : rescalePolar 0 u = 0 := by
  funext p; simp only [rescalePolar_apply, zero_mul, Pi.zero_apply]

/-- Polar rescaling scales constant height functions by `μ`. -/
theorem rescalePolar_const (μ c : ℝ) :
    rescalePolar μ (fun _ : ℝ × ℝ ↦ c) = fun _ : ℝ × ℝ ↦ μ * c := funext fun _ ↦ rfl

/-- Multiplicative composition law for `rescalePolar` (unconditional in `ℝ` since
`(μ₁ * μ₂)⁻¹ = μ₂⁻¹ * μ₁⁻¹`). -/
theorem rescalePolar_comp (μ₁ μ₂ : ℝ) (u : ℝ × ℝ → ℝ) :
    rescalePolar μ₁ (rescalePolar μ₂ u) = rescalePolar (μ₁ * μ₂) u := by
  funext p; simp only [rescalePolar_apply, mul_inv_rev, ← mul_assoc]

/-- Left inverse law: for `μ ≠ 0`, `rescalePolar μ⁻¹ (rescalePolar μ u) = u`. -/
theorem rescalePolar_inv_comp {μ : ℝ} (hμ : μ ≠ 0) (u : ℝ × ℝ → ℝ) :
    rescalePolar μ⁻¹ (rescalePolar μ u) = u := by
  rw [rescalePolar_comp, inv_mul_cancel₀ hμ, rescalePolar_one]

/-- Right inverse law: for `μ ≠ 0`, `rescalePolar μ (rescalePolar μ⁻¹ u) = u`. -/
theorem rescalePolar_comp_inv {μ : ℝ} (hμ : μ ≠ 0) (u : ℝ × ℝ → ℝ) :
    rescalePolar μ (rescalePolar μ⁻¹ u) = u := by
  rw [rescalePolar_comp, mul_inv_cancel₀ hμ, rescalePolar_one]

/-- Rescaled polar domain `S_μ = {(ρ, θ) ∈ ℝ × ℝ | (μ⁻¹ * ρ, θ) ∈ S}`. At `μ = 0`, totalized
`0⁻¹ = 0` collapses radial membership tests to `ρ = 0`; guard geometric domain identities with
`μ ≠ 0` or `0 < μ`. -/
def rescalePolarDomain (μ : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (μ⁻¹ * p.1, p.2) ∈ S}

/-- Unfolding identity for `rescalePolarDomain`. -/
theorem rescalePolarDomain_def (μ : ℝ) (S : Set (ℝ × ℝ)) :
    rescalePolarDomain μ S = {p : ℝ × ℝ | (μ⁻¹ * p.1, p.2) ∈ S} := by rfl

/-- Membership characterization for `rescalePolarDomain μ S`. -/
@[simp, grind =] theorem mem_rescalePolarDomain_iff {μ : ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ rescalePolarDomain μ S ↔ (μ⁻¹ * p.1, p.2) ∈ S := by rfl

/-- Rescaling a polar domain by `1` leaves it unchanged. -/
@[simp, grind =] theorem rescalePolarDomain_one (S : Set (ℝ × ℝ)) :
    rescalePolarDomain 1 S = S := by
  ext p; simp only [mem_rescalePolarDomain_iff, inv_one, one_mul, Prod.mk.eta]

/-- Rescaling the empty polar domain yields the empty set. -/
@[simp, grind =] theorem rescalePolarDomain_empty (μ : ℝ) :
    rescalePolarDomain μ ∅ = ∅ := by
  ext p; simp only [mem_rescalePolarDomain_iff, Set.mem_empty_iff_false]

/-- Rescaling `Set.univ` yields `Set.univ`. -/
@[simp, grind =] theorem rescalePolarDomain_univ (μ : ℝ) :
    rescalePolarDomain μ Set.univ = Set.univ := by
  ext p; simp only [mem_rescalePolarDomain_iff, Set.mem_univ]

/-- Monotonicity of `rescalePolarDomain` in the domain `S`. -/
theorem rescalePolarDomain_mono {μ : ℝ} {S T : Set (ℝ × ℝ)} (h : S ⊆ T) :
    rescalePolarDomain μ S ⊆ rescalePolarDomain μ T := fun _ hp ↦ h hp

/-- Multiplicative composition law for `rescalePolarDomain`. -/
theorem rescalePolarDomain_comp (μ₁ μ₂ : ℝ) (S : Set (ℝ × ℝ)) :
    rescalePolarDomain μ₁ (rescalePolarDomain μ₂ S) = rescalePolarDomain (μ₁ * μ₂) S := by
  ext p; simp only [mem_rescalePolarDomain_iff, mul_inv_rev, ← mul_assoc]

/-- Left inverse law for `rescalePolarDomain` when `μ ≠ 0`. -/
theorem rescalePolarDomain_inv_comp {μ : ℝ} (hμ : μ ≠ 0) (S : Set (ℝ × ℝ)) :
    rescalePolarDomain μ⁻¹ (rescalePolarDomain μ S) = S := by
  rw [rescalePolarDomain_comp, inv_mul_cancel₀ hμ, rescalePolarDomain_one]

/-- Right inverse law for `rescalePolarDomain` when `μ ≠ 0`. -/
theorem rescalePolarDomain_comp_inv {μ : ℝ} (hμ : μ ≠ 0) (S : Set (ℝ × ℝ)) :
    rescalePolarDomain μ (rescalePolarDomain μ⁻¹ S) = S := by
  rw [rescalePolarDomain_comp, mul_inv_cancel₀ hμ, rescalePolarDomain_one]

/-- Image characterization of `rescalePolarDomain μ S` for `μ ≠ 0`:
`rescalePolarDomain μ S = {(μ * ρ, θ) | (ρ, θ) ∈ S}`. -/
theorem rescalePolarDomain_eq_image {μ : ℝ} (hμ : μ ≠ 0) (S : Set (ℝ × ℝ)) :
    rescalePolarDomain μ S = (fun p : ℝ × ℝ ↦ (μ * p.1, p.2)) '' S := by
  ext ⟨ρ, θ⟩
  refine ⟨fun hp ↦ ⟨(μ⁻¹ * ρ, θ), hp, ?_⟩, fun ⟨⟨r, φ⟩, hq, heq⟩ ↦ ?_⟩
  · exact Prod.ext (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul]) rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [mem_rescalePolarDomain_iff, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]; exact hq

private noncomputable def polarScaleCLM (c : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem polarScaleCLM_apply (c : ℝ) (p : ℝ × ℝ) :
    polarScaleCLM c p = (c * p.1, p.2) := by ext <;> simp [polarScaleCLM]

private theorem rescalePolarDomain_eq_preimage (μ : ℝ) (S : Set (ℝ × ℝ)) :
    rescalePolarDomain μ S = polarScaleCLM μ⁻¹ ⁻¹' S := by
  ext p; simp only [mem_rescalePolarDomain_iff, Set.mem_preimage, polarScaleCLM_apply]

/-- `rescalePolarDomain μ S` is open whenever `S` is open (for every `μ : ℝ`). -/
theorem isOpen_rescalePolarDomain (μ : ℝ) {S : Set (ℝ × ℝ)} (hS : IsOpen S) :
    IsOpen (rescalePolarDomain μ S) := by
  rw [rescalePolarDomain_eq_preimage]; exact hS.preimage (polarScaleCLM μ⁻¹).continuous

/-- For `0 < μ`, radial rescaling fixes the universal polar cover `polarCover = (0, ∞) × ℝ`. -/
theorem rescalePolarDomain_polarCover {μ : ℝ} (hμ : 0 < μ) :
    rescalePolarDomain μ polarCover = polarCover := by
  ext p; simp only [mem_rescalePolarDomain_iff, mem_polarCover_iff]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr hμ)

/-- For `0 < μ`, if `S ⊆ polarCover` then `rescalePolarDomain μ S ⊆ polarCover`. -/
theorem rescalePolarDomain_subset_polarCover {μ : ℝ} (hμ : 0 < μ) {S : Set (ℝ × ℝ)}
    (hS : S ⊆ polarCover) : rescalePolarDomain μ S ⊆ polarCover := by
  rw [← rescalePolarDomain_polarCover hμ]; exact rescalePolarDomain_mono hS

/-- For `0 < μ`, rescaling an open polar sector scales radial endpoints by `μ`. -/
theorem rescalePolarDomain_polarDomain {μ : ℝ} (hμ : 0 < μ) (r₁ r₂ θ₁ θ₂ : ℝ) :
    rescalePolarDomain μ (polarDomain r₁ r₂ θ₁ θ₂) = polarDomain (μ * r₁) (μ * r₂) θ₁ θ₂ := by
  ext ⟨ρ, θ⟩; simp only [mem_rescalePolarDomain_iff, mem_polarDomain_iff]
  rw [lt_inv_mul_iff₀ hμ, inv_mul_lt_iff₀ hμ]

/-- For `0 < μ`, rescaling a closed polar sector scales radial endpoints by `μ`. -/
theorem rescalePolarDomain_polarClosedDomain {μ : ℝ} (hμ : 0 < μ) (r₁ r₂ θ₁ θ₂ : ℝ) :
    rescalePolarDomain μ (polarClosedDomain r₁ r₂ θ₁ θ₂) =
      polarClosedDomain (μ * r₁) (μ * r₂) θ₁ θ₂ := by
  ext ⟨ρ, θ⟩; simp only [mem_rescalePolarDomain_iff, mem_polarClosedDomain_iff]
  rw [le_inv_mul_iff₀ hμ, inv_mul_le_iff₀ hμ]

/-- For `0 < μ`, rescaling `(r₁, r₂) × (-π N, π N)` yields `(μ * r₁, μ * r₂) × (-π N, π N)`. -/
theorem rescalePolarDomain_polarNValuedDomain {μ : ℝ} (hμ : 0 < μ) (r₁ r₂ : ℝ) (N : ℕ) :
    rescalePolarDomain μ (polarNValuedDomain r₁ r₂ N) =
      polarNValuedDomain (μ * r₁) (μ * r₂) N := by
  rw [polarNValuedDomain_def, polarNValuedDomain_def, rescalePolarDomain_polarDomain hμ]

/-! ### Smoothness and derivative scaling -/

private theorem rescalePolar_eq_mul_comp (μ : ℝ) (u : ℝ × ℝ → ℝ) :
    rescalePolar μ u = fun p ↦ μ * (u ∘ ⇑(polarScaleCLM μ⁻¹)) p :=
  funext fun p ↦ by simp only [rescalePolar_apply, Function.comp_apply, polarScaleCLM_apply]

/-- Continuity on `S` transfers to `rescalePolar μ u` on `rescalePolarDomain μ S`. -/
theorem continuousOn_rescalePolar (μ : ℝ) {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hu : ContinuousOn u S) : ContinuousOn (rescalePolar μ u) (rescalePolarDomain μ S) := by
  rw [rescalePolar_eq_mul_comp, rescalePolarDomain_eq_preimage]
  exact continuousOn_const.mul (hu.comp (polarScaleCLM μ⁻¹).continuous.continuousOn fun _ hp ↦ hp)

/-- Global continuity of `u` transfers to `rescalePolar μ u`. -/
theorem continuous_rescalePolar (μ : ℝ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) :
    Continuous (rescalePolar μ u) := by
  rw [rescalePolar_eq_mul_comp]; exact continuous_const.mul (hu.comp (polarScaleCLM μ⁻¹).continuous)

/-- `C^n` regularity on `S` transfers to `rescalePolar μ u` on `rescalePolarDomain μ S` for every
smoothness order `n : WithTop ℕ∞` and every `μ : ℝ`. -/
theorem contDiffOn_rescalePolar {n : WithTop ℕ∞} (μ : ℝ) {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ n u S) : ContDiffOn ℝ n (rescalePolar μ u) (rescalePolarDomain μ S) := by
  rw [rescalePolar_eq_mul_comp, rescalePolarDomain_eq_preimage]
  exact contDiffOn_const.mul (hu.comp (polarScaleCLM μ⁻¹).contDiff.contDiffOn fun _ hp ↦ hp)

/-- Global `C^n` regularity of `u` transfers to `rescalePolar μ u`. -/
theorem contDiff_rescalePolar {n : WithTop ℕ∞} (μ : ℝ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (rescalePolar μ u) := by
  rw [rescalePolar_eq_mul_comp]; exact contDiff_const.mul (hu.comp (polarScaleCLM μ⁻¹).contDiff)

private theorem fderiv_comp_polarScale {μ : ℝ} (hμ : μ ≠ 0) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ f (μ⁻¹ * q.1, q.2)) p =
      (fderiv ℝ f (μ⁻¹ * p.1, p.2)).comp (polarScaleCLM μ⁻¹) := by
  have hfn : (fun q : ℝ × ℝ ↦ f (μ⁻¹ * q.1, q.2)) = f ∘ ⇑(polarScaleCLM μ⁻¹) :=
    funext fun q ↦ by simp only [Function.comp_apply, polarScaleCLM_apply]
  rw [hfn, ← polarScaleCLM_apply μ⁻¹ p]
  by_cases hf : DifferentiableAt ℝ f (polarScaleCLM μ⁻¹ p)
  · exact (hf.hasFDerivAt.comp p (polarScaleCLM μ⁻¹).hasFDerivAt).fderiv
  · have hnf : ¬ DifferentiableAt ℝ (f ∘ ⇑(polarScaleCLM μ⁻¹)) p := by
      intro hg
      have hz : polarScaleCLM μ (polarScaleCLM μ⁻¹ p) = p := by
        simp only [polarScaleCLM_apply, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul, Prod.mk.eta]
      have hback := (hz.symm ▸ hg).comp (polarScaleCLM μ⁻¹ p) (polarScaleCLM μ).differentiableAt
      have heq : (f ∘ ⇑(polarScaleCLM μ⁻¹)) ∘ ⇑(polarScaleCLM μ) = f := by
        ext q; simp only [Function.comp_apply, polarScaleCLM_apply, ← mul_assoc,
          inv_mul_cancel₀ hμ, one_mul, Prod.mk.eta]
      exact hf (heq ▸ hback)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnf,
      ContinuousLinearMap.zero_comp]

private theorem polarRho_comp_polarScale {μ : ℝ} (hμ : μ ≠ 0) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    polarRho (fun q : ℝ × ℝ ↦ f (μ⁻¹ * q.1, q.2)) p = μ⁻¹ * polarRho f (μ⁻¹ * p.1, p.2) := by
  rw [polarRho_def, polarRho_def, fderiv_comp_polarScale hμ]
  have hdir : polarScaleCLM μ⁻¹ (1, 0) = μ⁻¹ • ((1 : ℝ), (0 : ℝ)) := by
    rw [polarScaleCLM_apply]; ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, hdir, map_smul, smul_eq_mul]

private theorem polarTheta_comp_polarScale {μ : ℝ} (hμ : μ ≠ 0) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    polarTheta (fun q : ℝ × ℝ ↦ f (μ⁻¹ * q.1, q.2)) p = polarTheta f (μ⁻¹ * p.1, p.2) := by
  rw [polarTheta_def, polarTheta_def, fderiv_comp_polarScale hμ]
  have hdir : polarScaleCLM μ⁻¹ (0, 1) = ((0 : ℝ), (1 : ℝ)) := by
    rw [polarScaleCLM_apply]; ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, hdir]

section DerivativeScaling
variable {μ : ℝ} (hμ : μ ≠ 0) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
include hμ

/-- Scale-invariance of the radial derivative (`μ ≠ 0`): `∂_ρ(𝓡_μ u)(ρ, θ) = ∂_ρ u(μ⁻¹ ρ, θ)`. -/
theorem polarRho_rescalePolar :
    polarRho (rescalePolar μ u) p = polarRho u (μ⁻¹ * p.1, p.2) := by
  rw [rescalePolar_def, polarRho_const_mul, polarRho_comp_polarScale hμ,
    ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]

/-- Linear scaling of the angular derivative (`μ ≠ 0`): `∂_θ(𝓡_μ u)(ρ, θ) = μ ∂_θ u(μ⁻¹ ρ, θ)`. -/
theorem polarTheta_rescalePolar :
    polarTheta (rescalePolar μ u) p = μ * polarTheta u (μ⁻¹ * p.1, p.2) := by
  rw [rescalePolar_def, polarTheta_const_mul, polarTheta_comp_polarScale hμ]

/-- **Polar Intrinsic Gradient Scale-Invariance** (`μ ≠ 0`): at `p.1 = 0`, totalized `0⁻¹ = 0`
drops the angular term on both sides. -/
theorem polarGradSq_rescalePolar :
    polarGradSq (rescalePolar μ u) p = polarGradSq u (μ⁻¹ * p.1, p.2) := by
  rw [polarGradSq_def, polarGradSq_def, polarRho_rescalePolar hμ, polarTheta_rescalePolar hμ,
    mul_inv_rev, inv_inv]; ring

/-- Inverse-linear scaling of `∂_{ρρ}` for `μ ≠ 0`. -/
theorem polarRhoRho_rescalePolar :
    polarRhoRho (rescalePolar μ u) p = μ⁻¹ * polarRhoRho u (μ⁻¹ * p.1, p.2) := by
  rw [polarRhoRho_def, polarRhoRho_def, funext (polarRho_rescalePolar hμ u),
    polarRho_comp_polarScale hμ]

/-- Scale-invariance of the mixed polar partial derivative `∂_{ρθ}` for `μ ≠ 0`. -/
theorem polarRhoTheta_rescalePolar :
    polarRhoTheta (rescalePolar μ u) p = polarRhoTheta u (μ⁻¹ * p.1, p.2) := by
  rw [polarRhoTheta_def, polarRhoTheta_def, funext (polarRho_rescalePolar hμ u),
    polarTheta_comp_polarScale hμ]

/-- Linear scaling of the second angular partial derivative `∂_{θθ}` for `μ ≠ 0`. -/
theorem polarThetaTheta_rescalePolar :
    polarThetaTheta (rescalePolar μ u) p = μ * polarThetaTheta u (μ⁻¹ * p.1, p.2) := by
  rw [polarThetaTheta_def, polarThetaTheta_def, funext (polarTheta_rescalePolar hμ u),
    polarTheta_const_mul, polarTheta_comp_polarScale hμ]

/-- **Polar Minimal Surface PDE Scaling** (`μ ≠ 0`): `polarMinimalGraphOp` scales by `μ⁻¹`.
At `p.1 = 0`, totalized `0⁻¹ = 0` drops the inverse-radius terms on both sides. -/
theorem polarMinimalGraphOp_rescalePolar :
    polarMinimalGraphOp (rescalePolar μ u) p = μ⁻¹ * polarMinimalGraphOp u (μ⁻¹ * p.1, p.2) := by
  rw [polarMinimalGraphOp_def, polarMinimalGraphOp_def, polarRho_rescalePolar hμ,
    polarTheta_rescalePolar hμ, polarRhoRho_rescalePolar hμ, polarRhoTheta_rescalePolar hμ,
    polarThetaTheta_rescalePolar hμ]
  dsimp only
  rw [show (μ⁻¹ * p.1)⁻¹ = p.1⁻¹ * μ by rw [mul_inv_rev, inv_inv]]
  generalize p.1⁻¹ = s
  field_simp [hμ]
end DerivativeScaling

/-! ### Sheet separation, 3D geometry, and PDE invariance -/

/-- Linear scaling of vertical sheet separation under polar rescaling:
`sheetSeparation (rescalePolar μ u) ρ θ = μ * sheetSeparation u (μ⁻¹ * ρ) θ`. -/
@[simp, grind =] theorem sheetSeparation_rescalePolar (μ : ℝ) (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    sheetSeparation (rescalePolar μ u) ρ θ = μ * sheetSeparation u (μ⁻¹ * ρ) θ := by
  rw [sheetSeparation_def, sheetSeparation_def, rescalePolar_apply, rescalePolar_apply]; ring

/-- 3D Euclidean dilation equivariance of `rescalePolar` for `μ ≠ 0`:
`polarGraphPoint (rescalePolar μ u) ρ θ = μ • polarGraphPoint u (μ⁻¹ * ρ) θ`. -/
theorem polarGraphPoint_rescalePolar {μ : ℝ} (hμ : μ ≠ 0) (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    polarGraphPoint (rescalePolar μ u) ρ θ = μ • polarGraphPoint u (μ⁻¹ * ρ) θ := by
  rw [eq_iff_horizontalProj_and_heightCoord, map_smul, map_smul, horizontalProj_polarGraphPoint,
    horizontalProj_polarGraphPoint, ← polarCoords_mul_left, ← mul_assoc, mul_inv_cancel₀ hμ,
    one_mul, heightCoord_polarGraphPoint, heightCoord_polarGraphPoint, smul_eq_mul,
    rescalePolar_apply]
  exact ⟨rfl, rfl⟩

/-- 3D image scaling for `μ ≠ 0`: the lifted graph image of `rescalePolar μ u` over
`rescalePolarDomain μ S` is the dilation `(μ • ·) '' polarGraphImage u S`. -/
theorem polarGraphImage_rescalePolar {μ : ℝ} (hμ : μ ≠ 0) (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    polarGraphImage (rescalePolar μ u) (rescalePolarDomain μ S) =
      (μ • ·) '' polarGraphImage u S := by
  ext x; simp only [mem_polarGraphImage_iff, Set.mem_image, mem_rescalePolarDomain_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨polarGraphPoint u (μ⁻¹ * p.1) p.2, ⟨(μ⁻¹ * p.1, p.2), hp, rfl⟩,
      (polarGraphPoint_rescalePolar hμ u p.1 p.2).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨(μ * q.1, q.2), by rwa [← mul_assoc, inv_mul_cancel₀ hμ, one_mul], ?_⟩
    rw [polarGraphPoint_rescalePolar hμ, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]

/-- For `μ ≠ 0`, `rescalePolar μ u` preserves `HasDisjointSheetsOn` on `rescalePolarDomain μ S`. -/
theorem HasDisjointSheetsOn.rescalePolar {μ : ℝ} (hμ : μ ≠ 0) {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hdisj : HasDisjointSheetsOn u S) :
    HasDisjointSheetsOn (MinimalSurface.rescalePolar μ u) (rescalePolarDomain μ S) := by
  rw [hasDisjointSheetsOn_iff] at hdisj ⊢
  intro ρ θ₁ θ₂ hp₁ hp₂ hk heq
  rw [mem_rescalePolarDomain_iff] at hp₁ hp₂
  rw [rescalePolar_apply, rescalePolar_apply] at heq
  exact hdisj hp₁ hp₂ hk (mul_left_cancel₀ hμ heq)

/-- Exact equivalence of disjoint sheets under polar rescaling for `μ ≠ 0`. -/
theorem hasDisjointSheetsOn_rescalePolar_iff {μ : ℝ} (hμ : μ ≠ 0) (u : ℝ × ℝ → ℝ)
    (S : Set (ℝ × ℝ)) :
    HasDisjointSheetsOn (rescalePolar μ u) (rescalePolarDomain μ S) ↔
      HasDisjointSheetsOn u S :=
  ⟨fun h ↦ by
    simpa only [rescalePolar_inv_comp hμ, rescalePolarDomain_inv_comp hμ] using
      h.rescalePolar (inv_ne_zero hμ),
   fun h ↦ h.rescalePolar hμ⟩

/-- For `0 < μ` and `S ⊆ polarCover`, 3D injectivity of `polarGraphPoint` on the rescaled domain is
equivalent to 3D injectivity on `S`. -/
theorem injOn_polarGraphPoint_rescalePolar_iff {μ : ℝ} (hμ : 0 < μ) (u : ℝ × ℝ → ℝ)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ polarCover) :
    Set.InjOn (fun p : ℝ × ℝ ↦ polarGraphPoint (rescalePolar μ u) p.1 p.2)
        (rescalePolarDomain μ S) ↔
      Set.InjOn (fun p : ℝ × ℝ ↦ polarGraphPoint u p.1 p.2) S := by
  rw [injOn_polarGraphPoint_iff (rescalePolarDomain_subset_polarCover hμ hS),
    injOn_polarGraphPoint_iff hS, hasDisjointSheetsOn_rescalePolar_iff hμ.ne']

/-- **Homothety invariance of polar minimal graphs**: for `0 < μ`, `rescalePolar μ u` solves the
polar minimal surface equation on `rescalePolarDomain μ S` whenever `u` does on `S`. -/
theorem IsPolarMinimalGraphOn.rescalePolar {μ : ℝ} (hμ : 0 < μ)
    {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hu : IsPolarMinimalGraphOn u S) :
    IsPolarMinimalGraphOn (MinimalSurface.rescalePolar μ u) (rescalePolarDomain μ S) := by
  obtain ⟨hopen, hsub, hdiff, hpde⟩ := (isPolarMinimalGraphOn_iff u S).mp hu
  refine (isPolarMinimalGraphOn_iff _ _).mpr
    ⟨isOpen_rescalePolarDomain μ hopen, rescalePolarDomain_subset_polarCover hμ hsub,
      contDiffOn_rescalePolar μ hdiff, fun p hp ↦ ?_⟩
  rw [polarMinimalGraphOp_rescalePolar hμ.ne', hpde _ (mem_rescalePolarDomain_iff.mp hp), mul_zero]

/-- Exact equivalence of `IsPolarMinimalGraphOn` under positive polar rescaling `0 < μ`. -/
theorem isPolarMinimalGraphOn_rescalePolar_iff {μ : ℝ} (hμ : 0 < μ) (u : ℝ × ℝ → ℝ)
    (S : Set (ℝ × ℝ)) :
    IsPolarMinimalGraphOn (rescalePolar μ u) (rescalePolarDomain μ S) ↔
      IsPolarMinimalGraphOn u S :=
  ⟨fun h ↦ by
    simpa only [rescalePolar_inv_comp hμ.ne', rescalePolarDomain_inv_comp hμ.ne'] using
      h.rescalePolar (inv_pos.mpr hμ),
   fun h ↦ h.rescalePolar hμ⟩

/-- **Homothety scaling of `N`-valued minimal graphs**: for `0 < μ`, rescaling a
`MultiValuedMinimalGraph u r₁ r₂ N` yields one over `(μ * r₁, μ * r₂)` with sheet count `N`. -/
theorem MultiValuedMinimalGraph.rescalePolar {μ : ℝ} (hμ : 0 < μ)
    {u : ℝ × ℝ → ℝ} {r₁ r₂ : ℝ} {N : ℕ} (hu : MultiValuedMinimalGraph u r₁ r₂ N) :
    MultiValuedMinimalGraph (MinimalSurface.rescalePolar μ u) (μ * r₁) (μ * r₂) N := by
  obtain ⟨hr₁, hr, hmg⟩ := (multiValuedMinimalGraph_iff u r₁ r₂ N).mp hu
  refine (multiValuedMinimalGraph_iff _ _ _ _).mpr
    ⟨mul_pos hμ hr₁, mul_lt_mul_of_pos_left hr hμ, ?_⟩
  rw [← rescalePolarDomain_polarNValuedDomain hμ r₁ r₂ N]; exact hmg.rescalePolar hμ

/-- Exact equivalence of `MultiValuedMinimalGraph` under positive polar rescaling `0 < μ`. -/
theorem multiValuedMinimalGraph_rescalePolar_iff {μ : ℝ} (hμ : 0 < μ) (u : ℝ × ℝ → ℝ)
    (r₁ r₂ : ℝ) (N : ℕ) :
    MultiValuedMinimalGraph (rescalePolar μ u) (μ * r₁) (μ * r₂) N ↔
      MultiValuedMinimalGraph u r₁ r₂ N :=
  ⟨fun h ↦ by
    have hinv := h.rescalePolar (inv_pos.mpr hμ)
    rwa [rescalePolar_inv_comp hμ.ne', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hμ.ne',
      one_mul, one_mul] at hinv,
   fun h ↦ h.rescalePolar hμ⟩

/-- **Homothety scaling of embedded `N`-valued minimal graphs**: for `0 < μ`, rescaling an
`EmbeddedMultiValuedMinimalGraph u r₁ r₂ N` yields one over `(μ * r₁, μ * r₂)`. -/
theorem EmbeddedMultiValuedMinimalGraph.rescalePolar {μ : ℝ} (hμ : 0 < μ)
    {u : ℝ × ℝ → ℝ} {r₁ r₂ : ℝ} {N : ℕ} (hu : EmbeddedMultiValuedMinimalGraph u r₁ r₂ N) :
    EmbeddedMultiValuedMinimalGraph (MinimalSurface.rescalePolar μ u) (μ * r₁) (μ * r₂) N := by
  obtain ⟨hmg, hdisj⟩ := (embeddedMultiValuedMinimalGraph_iff u r₁ r₂ N).mp hu
  refine (embeddedMultiValuedMinimalGraph_iff _ _ _ _).mpr ⟨hmg.rescalePolar hμ, ?_⟩
  rw [← rescalePolarDomain_polarNValuedDomain hμ r₁ r₂ N]; exact hdisj.rescalePolar hμ.ne'

/-- Exact equivalence of `EmbeddedMultiValuedMinimalGraph` under positive rescaling `0 < μ`. -/
theorem embeddedMultiValuedMinimalGraph_rescalePolar_iff {μ : ℝ} (hμ : 0 < μ) (u : ℝ × ℝ → ℝ)
    (r₁ r₂ : ℝ) (N : ℕ) :
    EmbeddedMultiValuedMinimalGraph (rescalePolar μ u) (μ * r₁) (μ * r₂) N ↔
      EmbeddedMultiValuedMinimalGraph u r₁ r₂ N := by
  rw [embeddedMultiValuedMinimalGraph_iff, embeddedMultiValuedMinimalGraph_iff,
    multiValuedMinimalGraph_rescalePolar_iff hμ, ← rescalePolarDomain_polarNValuedDomain hμ,
    hasDisjointSheetsOn_rescalePolar_iff hμ.ne']

/-! ### Concrete witnesses and hypothesis sharpness -/

/-- **Helicoid scaling witness**: polar rescaling by `μ` multiplies the pitch `c` of the standard
helicoid `helicoidPolar c` by `μ`, yielding `helicoidPolar (μ * c)`. -/
@[simp] theorem rescalePolar_helicoidPolar (μ c : ℝ) :
    rescalePolar μ (helicoidPolar c) = helicoidPolar (μ * c) := by
  funext p; simp only [rescalePolar_apply, helicoidPolar_apply, mul_assoc]

/-- Positive active witness: for `0 < μ`, `c ≠ 0`, `0 < r₁ < r₂`, and `N : ℕ`, rescaling
`helicoidPolar c` by `μ` produces an embedded `N`-valued minimal graph over `(μ * r₁, μ * r₂)`. -/
theorem witness_rescalePolar_helicoid_embedded {μ c r₁ r₂ : ℝ} (hμ : 0 < μ) (hc : c ≠ 0)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (N : ℕ) :
    EmbeddedMultiValuedMinimalGraph (rescalePolar μ (helicoidPolar c)) (μ * r₁) (μ * r₂) N :=
  (embeddedMultiValuedMinimalGraph_helicoid hc hr₁ hr N).rescalePolar hμ

/-- Concrete witness: rescaling the unit-pitch helicoid by `μ = 2` maps the embedded `2`-valued
minimal graph over `A(1, 2)` to an embedded `2`-valued minimal graph over `A(2, 4)`. -/
theorem witness_embedded_rescalePolar_two :
    EmbeddedMultiValuedMinimalGraph (rescalePolar 2 (helicoidPolar 1)) 2 4 2 := by
  simpa only [mul_one, show (2 : ℝ) * 2 = 4 by norm_num] using
    witness_rescalePolar_helicoid_embedded (μ := 2) (c := 1) (r₁ := 1) (r₂ := 2)
      (by norm_num) one_ne_zero zero_lt_one (by norm_num) 2

/-- **Sharpness of `μ ≠ 0` for disjoint sheets**: at `μ = 0`, rescaling any helicoid collapses its
pitch to `0` and destroys `HasDisjointSheetsOn` on `polarNValuedDomain r₁ r₂ N` for `2 ≤ N`. -/
theorem not_hasDisjointSheetsOn_rescalePolar_zero {r₁ r₂ : ℝ} (hr : r₁ < r₂) {N : ℕ}
    (hN : 2 ≤ N) (c : ℝ) :
    ¬ HasDisjointSheetsOn (rescalePolar 0 (helicoidPolar c)) (polarNValuedDomain r₁ r₂ N) := by
  rw [rescalePolar_helicoidPolar, zero_mul]
  exact not_hasDisjointSheetsOn_helicoidPolar_zero hr hN

/-- Concrete sharpness witness for `μ ≠ 0`: `rescalePolar 0 (helicoidPolar 1)` collapses to the zero
function and fails `HasDisjointSheetsOn` and embeddedness on `polarNValuedDomain 1 2 2`. -/
theorem witness_rescalePolar_zero_helicoid :
    rescalePolar 0 (helicoidPolar 1) = (fun _ : ℝ × ℝ ↦ (0 : ℝ)) ∧
      ¬ HasDisjointSheetsOn (rescalePolar 0 (helicoidPolar 1)) (polarNValuedDomain 1 2 2) ∧
      ¬ EmbeddedMultiValuedMinimalGraph (rescalePolar 0 (helicoidPolar 1)) 1 2 2 := by
  refine ⟨by rw [rescalePolar_zero]; rfl,
    not_hasDisjointSheetsOn_rescalePolar_zero (by norm_num) le_rfl 1, ?_⟩
  rw [rescalePolar_helicoidPolar, zero_mul]
  exact not_embeddedMultiValuedMinimalGraph_helicoidPolar_zero (by norm_num) le_rfl

/-- Sharpness witness for `μ ≠ 0` in `polarRho_rescalePolar` and `polarGradSq_rescalePolar`: at
`μ = 0` on `u(ρ, θ) = ρ`, rescaling yields zero derivatives while `u_ρ(0, 0) = 1`. -/
theorem witness_polarRho_rescalePolar_zero_sharp :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1
    polarRho (rescalePolar 0 u) (1, 0) = 0 ∧ polarRho u (0⁻¹ * 1, 0) = 1 ∧
      polarRho (rescalePolar 0 u) (1, 0) ≠ polarRho u (0⁻¹ * 1, 0) ∧
      polarGradSq (rescalePolar 0 u) (1, 0) ≠ polarGradSq u (0⁻¹ * 1, 0) := by
  intro u
  have h0 : rescalePolar 0 u = fun _ : ℝ × ℝ ↦ (0 : ℝ) := by rw [rescalePolar_zero]; rfl
  have hr0 : polarRho (rescalePolar 0 u) (1, 0) = 0 := by rw [h0, polarRho_const]
  have hr1 : polarRho u (0⁻¹ * 1, 0) = 1 := polarRho_radial (hasDerivAt_id' _)
  have hg0 : polarGradSq (rescalePolar 0 u) (1, 0) = 0 := by rw [h0, polarGradSq_const]
  have hg1 : polarGradSq u (0⁻¹ * 1, 0) = 1 := by
    rw [polarGradSq_def, hr1, polarTheta_radial (hasDerivAt_id' _)]; norm_num
  exact ⟨hr0, hr1, by rw [hr0, hr1]; norm_num, by rw [hg0, hg1]; norm_num⟩

/-- Sharpness witness for `μ ≠ 0` in `polarGraphPoint_rescalePolar`: at `μ = 0` and `(1, 0)`, the
horizontal projection of `polarGraphPoint` stays `(1, 0) ≠ 0`, while `0 • ·` gives `0`. -/
theorem witness_polarGraphPoint_rescalePolar_zero_sharp (u : ℝ × ℝ → ℝ) :
    polarGraphPoint (rescalePolar 0 u) 1 0 ≠ (0 : ℝ) • polarGraphPoint u (0⁻¹ * 1) 0 := by
  intro h
  have h0 := congrArg (fun v : ℝ³ ↦ v 0) h
  simp only [polarGraphPoint_apply_zero, Real.cos_zero, mul_one, zero_smul, PiLp.zero_apply] at h0
  exact one_ne_zero h0

/-- At `μ = 0`, `rescalePolarDomain 0 polarCover` collapses to the empty set (`0 ∉ (0, ∞)`). -/
theorem rescalePolarDomain_zero_polarCover : rescalePolarDomain 0 polarCover = ∅ := by
  ext p; simp only [mem_rescalePolarDomain_iff, mem_polarCover_iff, inv_zero, zero_mul,
    lt_irrefl, Set.mem_empty_iff_false]

/-- Positive membership witness: `(3, 0) ∈ rescalePolarDomain 2 (polarDomain 1 2 (-1) 1)`. -/
theorem witness_rescalePolarDomain_mem :
    ((3 : ℝ), (0 : ℝ)) ∈ rescalePolarDomain 2 (polarDomain 1 2 (-1) 1) := by
  rw [mem_rescalePolarDomain_iff, mem_polarDomain_iff]; norm_num

/-- Negative membership witness: `(1, 0) ∉ rescalePolarDomain 2 (polarDomain 1 2 (-1) 1)`. -/
theorem witness_rescalePolarDomain_notMem :
    ((1 : ℝ), (0 : ℝ)) ∉ rescalePolarDomain 2 (polarDomain 1 2 (-1) 1) := by
  rw [mem_rescalePolarDomain_iff, mem_polarDomain_iff]; norm_num

/-- **Sharpness of `0 < μ` for `subset_polarCover`**: at `μ = -1`, `(-1, 0)` belongs to
`rescalePolarDomain (-1) polarCover` yet fails to lie in `polarCover`. -/
theorem witness_rescalePolarDomain_neg_not_subset_polarCover :
    ((-1 : ℝ), (0 : ℝ)) ∈ rescalePolarDomain (-1) polarCover ∧
      ((-1 : ℝ), (0 : ℝ)) ∉ polarCover ∧
      ¬ rescalePolarDomain (-1) polarCover ⊆ polarCover := by
  have hmem : ((-1 : ℝ), (0 : ℝ)) ∈ rescalePolarDomain (-1) polarCover := by
    rw [mem_rescalePolarDomain_iff, mem_polarCover_iff]; norm_num
  have hnot : ((-1 : ℝ), (0 : ℝ)) ∉ polarCover := by rw [mem_polarCover_iff]; norm_num
  exact ⟨hmem, hnot, fun hsub ↦ hnot (hsub hmem)⟩

/-- **Sharpness of `0 < μ` for `IsPolarMinimalGraphOn.rescalePolar`**: rescaling the unit-pitch
helicoid on `polarDomain 1 2 (-1) 1` by `μ = -1` fails `IsPolarMinimalGraphOn` because the rescaled
domain contains `(-3 / 2, 0) ∉ polarCover`. -/
theorem witness_isPolarMinimalGraphOn_rescalePolar_neg_sharp :
    ¬ IsPolarMinimalGraphOn (rescalePolar (-1) (helicoidPolar 1))
        (rescalePolarDomain (-1) (polarDomain 1 2 (-1) 1)) := by
  intro h
  have hmem : ((-(3 / 2) : ℝ), (0 : ℝ)) ∈ rescalePolarDomain (-1) (polarDomain 1 2 (-1) 1) := by
    rw [mem_rescalePolarDomain_iff, mem_polarDomain_iff]; norm_num
  have hpos := mem_polarCover_iff.mp (h.subset_polarCover hmem)
  norm_num at hpos

end MinimalSurface
