module

public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.CanonicalWeylTransform
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Ordering of de Branges Spaces, Extension by Zero, and Christoffel–Darboux Bridge

Subspace inclusion predicates for de Branges spaces (`PaperLib.DeBranges.IsContractiveSubspace`,
`PaperLib.DeBranges.IsIsometricSubspace`), contractive nesting for canonical systems via
zero-extension on `WeightedL2H`, indivisibility interval predicates
(`PaperLib.CanonicalSystem.IsIndivisibleOn`, `PaperLib.CanonicalSystem.IsIndivisibleAround`),
and the Christoffel–Darboux bridge linking orthogonal polynomials to finite-dimensional
de Branges spaces.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.DeBranges.IsContractiveSubspace`, `PaperLib.DeBranges.IsIsometricSubspace`:
  contractive and isometric inclusion predicates between de Branges spaces.
* `PaperLib.DeBranges.IsContractiveSubspace.toContinuousLinearMap`,
  `PaperLib.DeBranges.IsIsometricSubspace.toLinearIsometry`: canonical contractive and isometric
  inclusion maps `ℋ(E₁) → ℋ(E₂)`.
* `PaperLib.DeBranges.christoffelDarbouxE`: Hermite–Biehler polynomial
  `E_n(z) = P_n(z) + i (π / h_{n-1}) P_{n-1}(z)` attached to monic orthogonal polynomials `(P_n)`.
* `PaperLib.CanonicalSystem.extendWeightedL2H`: isometric extension by zero from
  `WeightedL2H H a x₁` to `WeightedL2H H a x₂` for `a ≤ x₁ ≤ x₂ ≤ b`.
* `PaperLib.CanonicalSystem.IsIndivisibleOn`, `PaperLib.CanonicalSystem.IsIndivisibleAround`:
  indivisible interval predicates for canonical Hamiltonians.

## Main results

* `PaperLib.DeBranges.IsContractiveSubspace.refl`, `PaperLib.DeBranges.IsContractiveSubspace.trans`,
  `PaperLib.DeBranges.IsIsometricSubspace.refl`, `PaperLib.DeBranges.IsIsometricSubspace.trans`,
  `PaperLib.DeBranges.IsIsometricSubspace.isContractiveSubspace`: preorder structure and isometric
  to contractive implication for de Branges subspaces.
* `PaperLib.DeBranges.finrank_le_of_kernel_span_mem`: finite-dimensionality and dimension bound
  from a finite span containing all reproducing kernels.
* `PaperLib.DeBranges.christoffelDarboux_deBrangesKernel_eq_sum`,
  `PaperLib.DeBranges.christoffelDarboux_deBrangesKernel`,
  `PaperLib.DeBranges.christoffelDarboux_isHermiteBiehler`,
  `PaperLib.DeBranges.finrank_deBrangesSpace_christoffelDarboux`: Christoffel–Darboux reproducing
  kernel formula, Hermite–Biehler property without real zeros, and exact dimension `n`.
* `PaperLib.CanonicalSystem.weylTransform_extendWeightedL2H`,
  `PaperLib.CanonicalSystem.deBrangesSpace_contractive_of_le`,
  `PaperLib.CanonicalSystem.isInDeBrangesSpace_mono`,
  `PaperLib.CanonicalSystem.deBrangesSpace_norm_le_of_le`: Weyl transform intertwining under
  zero-extension and contractive nesting of de Branges spaces along a canonical system.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, Englewood Cliffs, NJ, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70,
  De Gruyter, Berlin, 2018.
* G. Szegő, *Orthogonal Polynomials*, 4th ed., AMS Colloquium Publications 23,
  Providence, RI, 1975.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

open CanonicalSystem

namespace PaperLib.DeBranges

section SubspaceOrdering

/-- Two elements of `DeBrangesSpace hE hE0` are equal if they agree pointwise on `ℂ`. -/
theorem deBrangesSpace_ext_apply {E : ℂ → ℂ} {hE : IsHermiteBiehler E}
    {hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0} {F G : DeBrangesSpace hE hE0} (h : ∀ z : ℂ, F z = G z) :
    F = G :=
  DeBrangesSpace.ext_toFun (funext fun z ↦
    (DeBrangesSpace.coe_apply F z).symm ▸ (DeBrangesSpace.coe_apply G z).symm ▸ h z)

/-- Evaluating the zero element of `DeBrangesSpace hE hE0` at any `z : ℂ` gives `0`. -/
theorem deBrangesSpace_zero_apply {E : ℂ → ℂ} {hE : IsHermiteBiehler E}
    {hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0} (z : ℂ) : (0 : DeBrangesSpace hE hE0) z = 0 := by
  rw [DeBrangesSpace.coe_apply, DeBrangesSpace.zero_toFun]; rfl

/-- A de Branges space `ℋ(E₁)` is a contractive subspace of `ℋ(E₂)` if every `F ∈ ℋ(E₁)` lies
in `ℋ(E₂)` with `‖F‖_{ℋ(E₂)} ≤ ‖F‖_{ℋ(E₁)}`. -/
def IsContractiveSubspace {E₁ E₂ : ℂ → ℂ} (hE₁ : IsHermiteBiehler E₁)
    (hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0) (hE₂ : IsHermiteBiehler E₂)
    (hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0) : Prop :=
  ∀ F : DeBrangesSpace hE₁ hE₁0, ∃ G : DeBrangesSpace hE₂ hE₂0, (∀ z : ℂ, G z = F z) ∧ ‖G‖ ≤ ‖F‖

/-- Definitional equality unfolding `IsContractiveSubspace`. -/
theorem isContractiveSubspace_def {E₁ E₂ : ℂ → ℂ} (hE₁ : IsHermiteBiehler E₁)
    (hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0) (hE₂ : IsHermiteBiehler E₂)
    (hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0) :
    IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0 = ∀ F : DeBrangesSpace hE₁ hE₁0,
      ∃ G : DeBrangesSpace hE₂ hE₂0, (∀ z : ℂ, G z = F z) ∧ ‖G‖ ≤ ‖F‖ := by rfl

/-- Characterization of `IsContractiveSubspace` by pointwise matching with non-increasing
norm. -/
theorem isContractiveSubspace_iff {E₁ E₂ : ℂ → ℂ} (hE₁ : IsHermiteBiehler E₁)
    (hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0) (hE₂ : IsHermiteBiehler E₂)
    (hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0) :
    IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0 ↔ ∀ F : DeBrangesSpace hE₁ hE₁0,
      ∃ G : DeBrangesSpace hE₂ hE₂0, (∀ z : ℂ, G z = F z) ∧ ‖G‖ ≤ ‖F‖ := Iff.rfl

/-- A de Branges space `ℋ(E₁)` is an isometric subspace of `ℋ(E₂)` if every `F ∈ ℋ(E₁)` lies in
`ℋ(E₂)` with `‖F‖_{ℋ(E₂)} = ‖F‖_{ℋ(E₁)}`. -/
def IsIsometricSubspace {E₁ E₂ : ℂ → ℂ} (hE₁ : IsHermiteBiehler E₁)
    (hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0) (hE₂ : IsHermiteBiehler E₂)
    (hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0) : Prop :=
  ∀ F : DeBrangesSpace hE₁ hE₁0, ∃ G : DeBrangesSpace hE₂ hE₂0, (∀ z : ℂ, G z = F z) ∧ ‖G‖ = ‖F‖

/-- Definitional equality unfolding `IsIsometricSubspace`. -/
theorem isIsometricSubspace_def {E₁ E₂ : ℂ → ℂ} (hE₁ : IsHermiteBiehler E₁)
    (hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0) (hE₂ : IsHermiteBiehler E₂)
    (hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0) :
    IsIsometricSubspace hE₁ hE₁0 hE₂ hE₂0 = ∀ F : DeBrangesSpace hE₁ hE₁0,
      ∃ G : DeBrangesSpace hE₂ hE₂0, (∀ z : ℂ, G z = F z) ∧ ‖G‖ = ‖F‖ := by rfl

/-- Characterization of `IsIsometricSubspace` by pointwise matching with equal norm. -/
theorem isIsometricSubspace_iff {E₁ E₂ : ℂ → ℂ} (hE₁ : IsHermiteBiehler E₁)
    (hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0) (hE₂ : IsHermiteBiehler E₂)
    (hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0) :
    IsIsometricSubspace hE₁ hE₁0 hE₂ hE₂0 ↔ ∀ F : DeBrangesSpace hE₁ hE₁0,
      ∃ G : DeBrangesSpace hE₂ hE₂0, (∀ z : ℂ, G z = F z) ∧ ‖G‖ = ‖F‖ := Iff.rfl

/-- `IsContractiveSubspace` is reflexive. -/
theorem IsContractiveSubspace.refl {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) : IsContractiveSubspace hE hE0 hE hE0 :=
  fun F ↦ ⟨F, fun _ ↦ rfl, le_rfl⟩

/-- `IsContractiveSubspace` is transitive. -/
theorem IsContractiveSubspace.trans {E₁ E₂ E₃ : ℂ → ℂ} {hE₁ : IsHermiteBiehler E₁}
    {hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0} {hE₂ : IsHermiteBiehler E₂} {hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0}
    {hE₃ : IsHermiteBiehler E₃} {hE₃0 : ∀ x : ℝ, E₃ (x : ℂ) ≠ 0}
    (h₁₂ : IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0)
    (h₂₃ : IsContractiveSubspace hE₂ hE₂0 hE₃ hE₃0) : IsContractiveSubspace hE₁ hE₁0 hE₃ hE₃0 :=
  fun F ↦ let ⟨G, hGF, hG⟩ := h₁₂ F; let ⟨H, hHG, hH⟩ := h₂₃ G
  ⟨H, fun z ↦ (hHG z).trans (hGF z), hH.trans hG⟩

/-- `IsIsometricSubspace` is reflexive. -/
theorem IsIsometricSubspace.refl {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) : IsIsometricSubspace hE hE0 hE hE0 :=
  fun F ↦ ⟨F, fun _ ↦ rfl, rfl⟩

/-- `IsIsometricSubspace` is transitive. -/
theorem IsIsometricSubspace.trans {E₁ E₂ E₃ : ℂ → ℂ} {hE₁ : IsHermiteBiehler E₁}
    {hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0} {hE₂ : IsHermiteBiehler E₂} {hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0}
    {hE₃ : IsHermiteBiehler E₃} {hE₃0 : ∀ x : ℝ, E₃ (x : ℂ) ≠ 0}
    (h₁₂ : IsIsometricSubspace hE₁ hE₁0 hE₂ hE₂0)
    (h₂₃ : IsIsometricSubspace hE₂ hE₂0 hE₃ hE₃0) : IsIsometricSubspace hE₁ hE₁0 hE₃ hE₃0 :=
  fun F ↦ let ⟨G, hGF, hG⟩ := h₁₂ F; let ⟨H, hHG, hH⟩ := h₂₃ G
  ⟨H, fun z ↦ (hHG z).trans (hGF z), hH.trans hG⟩

section SubspaceProps
variable {E₁ E₂ : ℂ → ℂ} {hE₁ : IsHermiteBiehler E₁} {hE₁0 : ∀ x : ℝ, E₁ (x : ℂ) ≠ 0}
  {hE₂ : IsHermiteBiehler E₂} {hE₂0 : ∀ x : ℝ, E₂ (x : ℂ) ≠ 0}

/-- Every isometric de Branges subspace is a contractive de Branges subspace. -/
theorem IsIsometricSubspace.isContractiveSubspace (h : IsIsometricSubspace hE₁ hE₁0 hE₂ hE₂0) :
    IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0 := fun F ↦ let ⟨G, hGF, hn⟩ := h F; ⟨G, hGF, hn.le⟩

/-- Every element of a contractive subspace belongs to the ambient de Branges space. -/
theorem IsContractiveSubspace.isInDeBrangesSpace (h : IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0)
    (F : DeBrangesSpace hE₁ hE₁0) : IsInDeBrangesSpace E₂ ⇑F :=
  let ⟨G, hGF, _⟩ := h F
  (funext fun z ↦ (DeBrangesSpace.coe_apply G z).symm ▸ (hGF z).symm) ▸ G.mem

/-- Canonical contractive inclusion `ℋ(E₁) →L[ℂ] ℋ(E₂)`. -/
noncomputable def IsContractiveSubspace.toContinuousLinearMap
    (h : IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0) :
    DeBrangesSpace hE₁ hE₁0 →L[ℂ] DeBrangesSpace hE₂ hE₂0 :=
  let T : DeBrangesSpace hE₁ hE₁0 →ₗ[ℂ] DeBrangesSpace hE₂ hE₂0 :=
    { toFun := fun F ↦ ⟨⇑F, h.isInDeBrangesSpace F⟩
      map_add' := fun _ _ ↦ deBrangesSpace_ext_apply fun _ ↦ by
        simp only [DeBrangesSpace.coe_apply, DeBrangesSpace.add_toFun, Pi.add_apply]
      map_smul' := fun _ _ ↦ deBrangesSpace_ext_apply fun _ ↦ by
        simp only [DeBrangesSpace.coe_apply, RingHom.id_apply, DeBrangesSpace.smul_toFun,
          Pi.smul_apply] }
  T.mkContinuous 1 fun F ↦ by
    rw [one_mul]; obtain ⟨G, hGF, hG⟩ := h F
    have hTG : T F = G := deBrangesSpace_ext_apply fun z ↦ by
      rw [DeBrangesSpace.coe_apply]; exact (hGF z).symm
    rwa [hTG]

/-- Pointwise evaluation of the canonical contractive inclusion `h.toContinuousLinearMap`. -/
@[simp] theorem IsContractiveSubspace.toContinuousLinearMap_apply
    (h : IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0) (F : DeBrangesSpace hE₁ hE₁0) (z : ℂ) :
    h.toContinuousLinearMap F z = F z := by
  rw [DeBrangesSpace.coe_apply, toContinuousLinearMap, LinearMap.mkContinuous_apply]; rfl

/-- The canonical contractive inclusion does not increase element norms. -/
theorem IsContractiveSubspace.norm_toContinuousLinearMap_le
    (h : IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0) (F : DeBrangesSpace hE₁ hE₁0) :
    ‖h.toContinuousLinearMap F‖ ≤ ‖F‖ := let ⟨_, hGF, hG⟩ := h F
  (deBrangesSpace_ext_apply fun z ↦ (h.toContinuousLinearMap_apply F z).trans (hGF z).symm) ▸ hG

/-- The canonical contractive inclusion has operator norm at most `1`. -/
theorem IsContractiveSubspace.opNorm_toContinuousLinearMap_le
    (h : IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0) : ‖h.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦
    (one_mul ‖F‖).symm ▸ h.norm_toContinuousLinearMap_le F

/-- The canonical contractive inclusion `h.toContinuousLinearMap` is injective. -/
theorem IsContractiveSubspace.toContinuousLinearMap_injective
    (h : IsContractiveSubspace hE₁ hE₁0 hE₂ hE₂0) : Function.Injective h.toContinuousLinearMap :=
  fun F G hFG ↦ deBrangesSpace_ext_apply fun z ↦ by
    rw [← h.toContinuousLinearMap_apply F z, ← h.toContinuousLinearMap_apply G z, hFG]

/-- Canonical isometric inclusion `ℋ(E₁) →ₗᵢ[ℂ] ℋ(E₂)`. -/
noncomputable def IsIsometricSubspace.toLinearIsometry
    (h : IsIsometricSubspace hE₁ hE₁0 hE₂ hE₂0) :
    DeBrangesSpace hE₁ hE₁0 →ₗᵢ[ℂ] DeBrangesSpace hE₂ hE₂0 where
  toLinearMap := h.isContractiveSubspace.toContinuousLinearMap.toLinearMap
  norm_map' F := let ⟨_, hGF, hG⟩ := h F
    (deBrangesSpace_ext_apply fun z ↦
      (h.isContractiveSubspace.toContinuousLinearMap_apply F z).trans (hGF z).symm) ▸ hG

/-- Pointwise evaluation of the canonical isometric inclusion `h.toLinearIsometry`. -/
@[simp] theorem IsIsometricSubspace.toLinearIsometry_apply
    (h : IsIsometricSubspace hE₁ hE₁0 hE₂ hE₂0) (F : DeBrangesSpace hE₁ hE₁0) (z : ℂ) :
    h.toLinearIsometry F z = F z :=
  IsContractiveSubspace.toContinuousLinearMap_apply h.isContractiveSubspace F z

end SubspaceProps

/-- If every reproducing kernel `deBrangesKernel E w₀` lies in the complex span of `n`
functions, then `DeBrangesSpace hE hE0` is finite-dimensional of complex dimension at most `n`. -/
theorem finrank_le_of_kernel_span_mem {E : ℂ → ℂ} {hE : IsHermiteBiehler E}
    {hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0} {n : ℕ} (pFun : Fin n → (ℂ → ℂ))
    (hmem : ∀ w₀ : ℂ, deBrangesKernel E w₀ ∈ Submodule.span ℂ (Set.range pFun)) :
    FiniteDimensional ℂ (DeBrangesSpace hE hE0) ∧ Module.finrank ℂ (DeBrangesSpace hE hE0) ≤ n := by
  let S : Submodule ℂ (DeBrangesSpace hE hE0) :=
    Submodule.span ℂ (Set.range (DeBrangesSpace.kernelFun (hE := hE) (hE0 := hE0)))
  let toFunLM : DeBrangesSpace hE hE0 →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun F ↦ ⇑F
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply, DeBrangesSpace.coe_apply, DeBrangesSpace.add_toFun]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, DeBrangesSpace.coe_apply,
          DeBrangesSpace.smul_toFun] }
  have hmap_le : S.map toFunLM ≤ Submodule.span ℂ (Set.range pFun) := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]; rintro _ ⟨w₀, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact (funext fun z ↦ by simp only [toFunLM, LinearMap.coe_mk, AddHom.coe_mk,
      DeBrangesSpace.kernelFun_apply] :
      toFunLM (DeBrangesSpace.kernelFun w₀) = deBrangesKernel E w₀) ▸ hmem w₀
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range pFun)
  have := Submodule.finiteDimensional_of_le hmap_le
  let eS : S ≃ₗ[ℂ] S.map toFunLM := Submodule.equivMapOfInjective toFunLM
    (fun _ _ hFG ↦ deBrangesSpace_ext_apply fun z ↦ congrFun hFG z) S
  have : FiniteDimensional ℂ S := eS.symm.finiteDimensional
  have : IsClosed (S : Set (DeBrangesSpace hE hE0)) := S.isClosed_of_finiteDimensional
  have hS_top : S = ⊤ := Submodule.orthogonal_eq_bot_iff.mp <| (Submodule.eq_bot_iff Sᗮ).mpr
    fun F hF ↦ deBrangesSpace_ext_apply fun w₀ ↦ by
      rw [deBrangesSpace_zero_apply w₀, ← DeBrangesSpace.inner_kernelFun (hE := hE) (hE0 := hE0)]
      exact (Submodule.mem_orthogonal S F).mp hF _ (Submodule.subset_span ⟨w₀, rfl⟩)
  refine ⟨(Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ S hS_top.symm)).symm.finiteDimensional,
    ?_⟩
  rw [show Module.finrank ℂ (DeBrangesSpace hE hE0) = Module.finrank ℂ S by
    rw [hS_top, finrank_top], eS.finrank_eq]
  exact (Submodule.finrank_mono hmap_le).trans
    (by simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card pFun)

end SubspaceOrdering

section ChristoffelDarboux

/-- The Hermite-Biehler polynomial `E_n(z) = P_n(z) + i (π / h_{n-1}) P_{n-1}(z)` associated with
a monic orthogonal polynomial family `(P_n)` and squared norms `(h_n)`. -/
noncomputable def christoffelDarbouxE (P : ℕ → Polynomial ℝ) (h : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  Polynomial.aeval z (P n) +
    Complex.I * ((Real.pi / h (n - 1) : ℝ) : ℂ) * Polynomial.aeval z (P (n - 1))

/-- Unfolding formula for `christoffelDarbouxE`. -/
theorem christoffelDarbouxE_def (P : ℕ → Polynomial ℝ) (h : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    christoffelDarbouxE P h n z = Polynomial.aeval z (P n) +
      Complex.I * ((Real.pi / h (n - 1) : ℝ) : ℂ) * Polynomial.aeval z (P (n - 1)) := by rfl

private theorem aeval_ofReal (Q : Polynomial ℝ) (x : ℝ) :
    Polynomial.aeval (x : ℂ) Q = ((Q.eval x : ℝ) : ℂ) := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    Complex.coe_algebraMap]; push_cast; rfl

private theorem aeval_conj_real (Q : Polynomial ℝ) (z : ℂ) :
    Polynomial.aeval (starRingEnd ℂ z) Q = starRingEnd ℂ (Polynomial.aeval z Q) := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow,
    Complex.coe_algebraMap, Complex.conj_ofReal]

private theorem poly_eq_of_eq_on_real {p q : Polynomial ℂ}
    (h : ∀ x : ℝ, p.eval (x : ℂ) = q.eval (x : ℂ)) : p = q := by
  by_contra hne; exact ((Set.infinite_range_of_injective Complex.ofReal_injective).mono (by
    rintro _ ⟨x, rfl⟩; simp [Polynomial.IsRoot, h x] :
    Set.range (Complex.ofReal : ℝ → ℂ) ⊆ {z : ℂ | (p - q).IsRoot z}))
    (Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr hne))

private theorem poly_eval_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (z : R) : (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private theorem poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]

private theorem cd_poly_lift (P : ℕ → Polynomial ℝ) (n : ℕ) (f : ℕ → ℂ) (a α β c : ℂ)
    (q p : Polynomial ℝ)
    (hreal : ∀ x : ℝ, (a - (x : ℂ)) * ∑ j ∈ Finset.range n, f j * Polynomial.aeval (x : ℂ) (P j) =
      (α * Polynomial.aeval (x : ℂ) q - β * Polynomial.aeval (x : ℂ) p) * c) (u : ℂ) :
    (a - u) * ∑ j ∈ Finset.range n, f j * Polynomial.aeval u (P j) =
      (α * Polynomial.aeval u q - β * Polynomial.aeval u p) * c := by
  have heq := poly_eq_of_eq_on_real (p := (Polynomial.C a - Polynomial.X) *
      ∑ j ∈ Finset.range n, Polynomial.C (f j) * (P j).map (algebraMap ℝ ℂ))
    (q := (Polynomial.C α * q.map (algebraMap ℝ ℂ) - Polynomial.C β * p.map (algebraMap ℝ ℂ)) *
      Polynomial.C c) fun x ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      poly_eval_sum, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hreal x
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    poly_eval_sum, Polynomial.eval_map, ← Polynomial.aeval_def] using
    congrArg (fun r : Polynomial ℂ ↦ r.eval u) heq

section CDOrth
variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → Polynomial ℝ} {h : ℕ → ℝ}

private theorem christoffelDarboux_complex_identity
    (hO : Polynomial.IsMonicOrthogonalOn s w P h) {n : ℕ} (hn : 0 < n) (z u : ℂ) :
    (z - u) * ∑ j ∈ Finset.range n,
        Polynomial.aeval z (P j) * Polynomial.aeval u (P j) / (h j : ℂ) =
      (Polynomial.aeval z (P n) * Polynomial.aeval u (P (n - 1)) -
        Polynomial.aeval z (P (n - 1)) * Polynomial.aeval u (P n)) / (h (n - 1) : ℂ) := by
  have hreal : ∀ y : ℝ, (z - (y : ℂ)) * ∑ j ∈ Finset.range n,
      Polynomial.aeval z (P j) * Polynomial.aeval (y : ℂ) (P j) / (h j : ℂ) =
      (Polynomial.aeval z (P n) * Polynomial.aeval (y : ℂ) (P (n - 1)) -
        Polynomial.aeval z (P (n - 1)) * Polynomial.aeval (y : ℂ) (P n)) /
          (h (n - 1) : ℂ) := fun y ↦ by
    have h1 := cd_poly_lift P n (fun j ↦ Polynomial.aeval (y : ℂ) (P j) / (h j : ℂ)) (y : ℂ)
      (Polynomial.aeval (y : ℂ) (P n)) (Polynomial.aeval (y : ℂ) (P (n - 1)))
      ((h (n - 1) : ℂ)⁻¹) (P (n - 1)) (P n) (fun x ↦ by
        have hcd := congrArg (Complex.ofReal : ℝ → ℂ) (hO.christoffelDarboux_general n x y)
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne'] at hcd
        simp only [aeval_ofReal, Polynomial.christoffelDarbouxKernel_def] at hcd ⊢; push_cast at hcd
        have hs : (∑ j ∈ Finset.range n, ((Polynomial.eval y (P j) : ℝ) : ℂ) / (h j : ℂ) *
              ((Polynomial.eval x (P j) : ℝ) : ℂ)) = ∑ j ∈ Finset.range n,
              ((Polynomial.eval x (P j) : ℝ) : ℂ) * ((Polynomial.eval y (P j) : ℝ) : ℂ) /
                (h j : ℂ) := Finset.sum_congr rfl fun j _ ↦ by ring
        rw [← hs, div_eq_mul_inv] at hcd; linear_combination -hcd) z
    have hs1 : (∑ j ∈ Finset.range n,
          Polynomial.aeval z (P j) * Polynomial.aeval (y : ℂ) (P j) / (h j : ℂ)) =
        ∑ j ∈ Finset.range n,
          Polynomial.aeval (y : ℂ) (P j) / (h j : ℂ) * Polynomial.aeval z (P j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs1, div_eq_mul_inv]; linear_combination -h1
  have h2 := cd_poly_lift P n (fun j ↦ Polynomial.aeval z (P j) / (h j : ℂ)) z
    (Polynomial.aeval z (P n)) (Polynomial.aeval z (P (n - 1))) ((h (n - 1) : ℂ)⁻¹)
    (P (n - 1)) (P n) (fun y ↦ by
      have hs2 : (∑ j ∈ Finset.range n,
            Polynomial.aeval z (P j) / (h j : ℂ) * Polynomial.aeval (y : ℂ) (P j)) =
          ∑ j ∈ Finset.range n,
            Polynomial.aeval z (P j) * Polynomial.aeval (y : ℂ) (P j) / (h j : ℂ) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs2, hreal y, div_eq_mul_inv]) u
  have hs3 : (∑ j ∈ Finset.range n,
        Polynomial.aeval z (P j) * Polynomial.aeval u (P j) / (h j : ℂ)) =
      ∑ j ∈ Finset.range n, Polynomial.aeval z (P j) / (h j : ℂ) * Polynomial.aeval u (P j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs3, h2, div_eq_mul_inv]

/-- Complex Christoffel-Darboux kernel identity for `christoffelDarbouxE P h n`. -/
theorem christoffelDarboux_deBrangesKernel_eq_sum
    (hO : Polynomial.IsMonicOrthogonalOn s w P h) {n : ℕ} (hn : 0 < n) (w₀ z : ℂ) :
    deBrangesKernel (christoffelDarbouxE P h n) w₀ z = ∑ j ∈ Finset.range n,
      Polynomial.aeval z (P j) * starRingEnd ℂ (Polynomial.aeval w₀ (P j)) / (h j : ℂ) := by
  let lhs := deBrangesKernel (christoffelDarbouxE P h n) w₀
  let rhs : ℂ → ℂ := fun u ↦ ∑ j ∈ Finset.range n,
    Polynomial.aeval u (P j) * starRingEnd ℂ (Polynomial.aeval w₀ (P j)) / (h j : ℂ)
  have hdiffQ : ∀ Q : Polynomial ℝ, Differentiable ℂ (fun u : ℂ ↦ Polynomial.aeval u Q) :=
    fun Q ↦ by simpa only [Polynomial.aeval_def, ← Polynomial.eval_map] using
      (Q.map (algebraMap ℝ ℂ)).differentiable
  have hcontL : Continuous lhs := (continuous_deBrangesKernel
    ((hdiffQ _).add ((hdiffQ _).const_mul _))).comp (continuous_const.prodMk continuous_id)
  have hcontR : Continuous rhs := (Differentiable.fun_sum fun j _ ↦
    ((hdiffQ (P j)).mul (differentiable_const _)).div_const _).continuous
  have heq_ne : ∀ u : ℂ, u ≠ starRingEnd ℂ w₀ → lhs u = rhs u := fun u hu ↦ by
    simp only [lhs, rhs, deBrangesKernel_of_ne _ hu]
    let r : ℂ := ((Real.pi / h (n - 1) : ℝ) : ℂ)
    have hcm : Complex.conjMirror (christoffelDarbouxE P h n) u =
        Polynomial.aeval u (P n) - Complex.I * r * Polynomial.aeval u (P (n - 1)) := by
      change starRingEnd ℂ (christoffelDarbouxE P h n (starRingEnd ℂ u)) = _
      rw [christoffelDarbouxE_def, map_add, map_mul, map_mul, Complex.conj_I,
        Complex.conj_ofReal, aeval_conj_real, aeval_conj_real, starRingEnd_self_apply,
        starRingEnd_self_apply]; ring
    have hst : starRingEnd ℂ (christoffelDarbouxE P h n w₀) =
        Polynomial.aeval (starRingEnd ℂ w₀) (P n) -
          Complex.I * r * Polynomial.aeval (starRingEnd ℂ w₀) (P (n - 1)) := by
      rw [christoffelDarbouxE_def, map_add, map_mul, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← aeval_conj_real, ← aeval_conj_real]; ring
    rw [show Complex.conjMirror (christoffelDarbouxE P h n) u *
        christoffelDarbouxE P h n (starRingEnd ℂ w₀) -
        christoffelDarbouxE P h n u * starRingEnd ℂ (christoffelDarbouxE P h n w₀) =
        2 * Complex.I * r * (Polynomial.aeval u (P n) * Polynomial.aeval (starRingEnd ℂ w₀)
          (P (n - 1)) - Polynomial.aeval u (P (n - 1)) * Polynomial.aeval (starRingEnd ℂ w₀)
          (P n)) by rw [hcm, hst, christoffelDarbouxE_def, christoffelDarbouxE_def]; ring]
    have hsub_ne : u - starRingEnd ℂ w₀ ≠ 0 := sub_ne_zero.mpr hu
    have hid := christoffelDarboux_complex_identity hO hn u (starRingEnd ℂ w₀)
    simp only [aeval_conj_real] at hid ⊢
    have hid' : (Polynomial.aeval u (P n) * starRingEnd ℂ (Polynomial.aeval w₀ (P (n - 1))) -
        Polynomial.aeval u (P (n - 1)) * starRingEnd ℂ (Polynomial.aeval w₀ (P n))) /
          (h (n - 1) : ℂ) / (u - starRingEnd ℂ w₀) = rhs u := by
      rw [div_eq_iff hsub_ne, ← hid]; ring
    dsimp [rhs] at hid'; rw [← hid', div_div]; simp only [r, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Complex.ofReal_ne_zero.mpr (hO.normSq_ne_zero (n - 1)), hsub_ne, Complex.I_ne_zero]
  have hcl := (isClosed_eq hcontL hcontR).closure_subset_iff.mpr
    (fun u (hu : u ∈ ({starRingEnd ℂ w₀}ᶜ : Set ℂ)) ↦ heq_ne u hu)
  rw [(dense_compl_singleton (starRingEnd ℂ w₀)).closure_eq] at hcl; exact hcl (Set.mem_univ z)

/-- On `ℝ × ℝ`, the de Branges reproducing kernel of `christoffelDarbouxE P h n` equals the
classical Christoffel-Darboux kernel. -/
theorem christoffelDarboux_deBrangesKernel
    (hO : Polynomial.IsMonicOrthogonalOn s w P h) {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    deBrangesKernel (christoffelDarbouxE P h n) (y : ℂ) (x : ℂ) =
      (Polynomial.christoffelDarbouxKernel P h n x y : ℂ) := by
  rw [christoffelDarboux_deBrangesKernel_eq_sum hO hn (y : ℂ) (x : ℂ),
    Polynomial.christoffelDarbouxKernel_def]; push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by rw [aeval_ofReal, aeval_ofReal, Complex.conj_ofReal]

/-- `christoffelDarbouxE P h n` is a Hermite-Biehler function without real zeros when `n > 0`. -/
theorem christoffelDarboux_isHermiteBiehler
    (hO : Polynomial.IsMonicOrthogonalOn s w P h) {n : ℕ} (hn : 0 < n) :
    IsHermiteBiehler (christoffelDarbouxE P h n) ∧
      ∀ x : ℝ, christoffelDarbouxE P h n (x : ℂ) ≠ 0 := by
  have hq : ∀ Q : Polynomial ℝ, Differentiable ℂ (fun u : ℂ ↦ Polynomial.aeval u Q) :=
    fun Q ↦ by simpa only [Polynomial.aeval_def, ← Polynomial.eval_map] using
      (Q.map (algebraMap ℝ ℂ)).differentiable
  refine ⟨(isHermiteBiehler_def _).mpr ⟨(hq _).add ((hq _).const_mul _), fun z hz ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · have hpos_ker : 0 < (deBrangesKernel (christoffelDarbouxE P h n) z z).re := by
      rw [christoffelDarboux_deBrangesKernel_eq_sum hO hn z z, Complex.re_sum]
      refine lt_of_lt_of_le (by
        rw [hO.poly_zero_eq_one, map_one, map_one, one_mul, div_eq_mul_inv, one_mul,
          ← Complex.ofReal_inv, Complex.ofReal_re]; exact inv_pos.mpr (hO.normSq_pos 0))
        (Finset.single_le_sum (fun j _ ↦ by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re]
          exact div_nonneg (sq_nonneg _) (hO.normSq_pos j).le) (Finset.mem_range.mpr hn))
    rw [deBrangesKernel_self_re_of_im_pos _ hz] at hpos_ker
    have hnum := (div_pos_iff_of_pos_right (by positivity : 0 < 4 * Real.pi * z.im)).mp hpos_ker
    rw [show ‖Complex.conjMirror (christoffelDarbouxE P h n) z‖ =
        ‖christoffelDarbouxE P h n (starRingEnd ℂ z)‖ from Complex.norm_conj _] at hnum
    nlinarith [norm_nonneg (christoffelDarbouxE P h n (starRingEnd ℂ z)),
      norm_nonneg (christoffelDarbouxE P h n z)]
  · rw [christoffelDarbouxE_def, aeval_ofReal, aeval_ofReal] at hx
    have hre := congrArg Complex.re hx; have him := congrArg Complex.im hx
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      zero_mul, Complex.I_im, sub_zero, mul_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add, Complex.zero_re, Complex.zero_im] at hre him
    have him' : (P (n - 1)).eval x = 0 :=
      (mul_eq_zero.mp him).resolve_left (div_ne_zero Real.pi_ne_zero (hO.normSq_ne_zero (n - 1)))
    have hdown : ∀ d : ℕ, d < n → (P (n - 1 - d)).eval x = 0 ∧ (P (n - d)).eval x = 0 := by
      intro d hd; induction d with
      | zero => simpa using And.intro him' hre
      | succ d ih =>
        have hprev := ih (Nat.lt_of_succ_lt hd)
        have hrec := hO.three_term_recurrence_eval (n - 1 - d) x
        have hbeta := (Polynomial.monicRecBeta_pos hO.normSq_pos (by omega : n - 1 - d ≠ 0)).ne'
        rw [show n - 1 - d + 1 = n - d by omega, show n - 1 - d - 1 = n - 1 - (d + 1) by omega,
          hprev.1, hprev.2, mul_zero, mul_zero, zero_add, zero_add] at hrec
        exact ⟨(mul_eq_zero.mp hrec.symm).resolve_left hbeta,
          (show n - (d + 1) = n - 1 - d by omega) ▸ hprev.1⟩
    have h0 := (hdown (n - 1) (Nat.sub_lt hn zero_lt_one)).1
    rw [Nat.sub_self, hO.poly_zero_eq_one, Polynomial.eval_one] at h0; exact one_ne_zero h0

private theorem linearIndependent_aeval_monic {n : ℕ} {P : ℕ → Polynomial ℝ}
    (hmonic : ∀ k, (P k).Monic) (hdeg : ∀ k, (P k).natDegree = k) :
    LinearIndependent ℂ (fun j : Fin n ↦ fun z : ℂ ↦ Polynomial.aeval z (P j.1)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j₀
  have hQ0 : (∑ j : Fin n, Polynomial.C (c j) * (P j.1).map (algebraMap ℝ ℂ)) = 0 :=
    Polynomial.funext fun z ↦ by
      simp only [poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
        ← Polynomial.aeval_def]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
        congrArg (fun f : ℂ → ℂ ↦ f z) hc
  have hdown : ∀ d : ℕ, d ≤ n → ∀ j : Fin n, n - d ≤ j.1 → c j = 0 := by
    intro d hd; induction d with
    | zero => intro j hj; omega
    | succ d ih =>
      intro j hj; by_cases hgt : n - d ≤ j.1
      · exact ih (Nat.le_of_succ_le hd) j hgt
      · have hjeq : j.1 = n - (d + 1) := by omega
        have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff j.1) hQ0
        rw [Polynomial.coeff_zero, poly_coeff_sum, Finset.sum_eq_single j] at hcoeff
        · have hlead : (P j.1).coeff j.1 = 1 := by
            nth_rw 2 [(hdeg j.1).symm]; exact (hmonic j.1).leadingCoeff
          rwa [Polynomial.coeff_C_mul, Polynomial.coeff_map, hlead, map_one, mul_one] at hcoeff
        · intro k _ hkj; rw [Polynomial.coeff_C_mul]
          by_cases hkl : k.1 < j.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              ((Polynomial.natDegree_map_le).trans_lt (by rw [hdeg k.1]; exact hkl)), mul_zero]
          · rw [ih (Nat.le_of_succ_le hd) k (by omega), zero_mul]
        · exact fun hjmem ↦ absurd (Finset.mem_univ j) hjmem
  exact hdown n le_rfl j₀ (by omega)

/-- The de Branges space associated with `christoffelDarbouxE P h n` has complex dimension `n`. -/
theorem finrank_deBrangesSpace_christoffelDarboux
    (hO : Polynomial.IsMonicOrthogonalOn s w P h) {n : ℕ} (hn : 0 < n) :
    Module.finrank ℂ (DeBrangesSpace
      (christoffelDarboux_isHermiteBiehler hO hn).1
      (christoffelDarboux_isHermiteBiehler hO hn).2) = n := by
  have hHB := christoffelDarboux_isHermiteBiehler hO hn
  let pFun : Fin n → (ℂ → ℂ) := fun j z ↦ Polynomial.aeval z (P j.1)
  have ⟨_, hfin_le⟩ := finrank_le_of_kernel_span_mem (hE := hHB.1) (hE0 := hHB.2) pFun
    fun w₀ ↦ by
      rw [show deBrangesKernel (christoffelDarbouxE P h n) w₀ =
          ∑ j : Fin n, (starRingEnd ℂ (Polynomial.aeval w₀ (P j.1)) / (h j.1 : ℂ)) • pFun j from
        funext fun z ↦ by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pFun]
          rw [christoffelDarboux_deBrangesKernel_eq_sum hO hn w₀ z, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let kFun : Fin n → DeBrangesSpace hHB.1 hHB.2 :=
    fun k ↦ DeBrangesSpace.kernelFun (hE := hHB.1) (hE0 := hHB.2) (k.1 : ℂ)
  have hlin : LinearIndependent ℂ kFun := by
    rw [Fintype.linearIndependent_iff]; intro c hc k₀
    have hsum_eval : ∀ z : ℂ, ∑ j : Fin n,
        (∑ k : Fin n, c k * (Polynomial.aeval (k.1 : ℂ) (P j.1) / (h j.1 : ℂ))) *
          Polynomial.aeval z (P j.1) = 0 := fun z ↦ by
      have h0 : (DeBrangesSpace.evalCLM hHB.1 hHB.2 z) (∑ k : Fin n, c k • kFun k) = 0 := by
        rw [hc, map_zero]
      rw [map_sum] at h0
      simp only [map_smul, DeBrangesSpace.evalCLM_apply, smul_eq_mul, ← DeBrangesSpace.coe_apply,
        kFun, DeBrangesSpace.kernelFun_apply, christoffelDarboux_deBrangesKernel_eq_sum hO hn] at h0
      rw [← h0]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← aeval_conj_real, map_natCast]; ring
    have hcoeff_P : ∀ j : ℕ, j < n → ∑ k : Fin n, c k * Polynomial.aeval (k.1 : ℂ) (P j) = 0 :=
      fun j hj ↦ (div_eq_zero_iff.mp (by
        rw [Finset.sum_div]; simpa only [mul_div_assoc] using
          (Fintype.linearIndependent_iff.mp (linearIndependent_aeval_monic hO.monic hO.natDegree))
            _ (funext fun z ↦ by
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum_eval z) ⟨j, hj⟩))
        |>.resolve_right (Complex.ofReal_ne_zero.mpr (hO.normSq_ne_zero j))
    let L : Polynomial ℝ := ∏ m ∈ Finset.univ.erase k₀, (Polynomial.X - Polynomial.C (m.1 : ℝ))
    obtain ⟨a, ha⟩ := hO.exists_sum_repr L (n - 1) ((Polynomial.natDegree_prod_le _ _).trans <| by
      simp_rw [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin, le_rfl])
    have hL0 : ∑ k : Fin n, c k * Polynomial.aeval (k.1 : ℂ) L = 0 := by
      rw [ha, Nat.sub_add_cancel hn]; simp only [map_sum, map_mul, Polynomial.aeval_C,
        Complex.coe_algebraMap]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [show (∑ k : Fin n, c k * ((a j : ℂ) * Polynomial.aeval (k.1 : ℂ) (P j))) =
            (a j : ℂ) * ∑ k : Fin n, c k * Polynomial.aeval (k.1 : ℂ) (P j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hcoeff_P j (Finset.mem_range.mp hj), mul_zero]
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
      simp only [L, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) (by simp), mul_zero])
      fun hk ↦ absurd (Finset.mem_univ k₀) hk] at hL0
    exact (mul_eq_zero.mp hL0).resolve_right (by
      simp only [L, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Finset.prod_ne_zero_iff, sub_ne_zero]
      exact fun m hm heq ↦ (Finset.mem_erase.mp hm).1
        (Fin.ext (Nat.cast_injective (Complex.ofReal_injective (by simpa using heq))).symm))
  exact le_antisymm hfin_le (by simpa [Fintype.card_fin] using hlin.fintype_card_le_finrank)

end CDOrth

end ChristoffelDarboux

end PaperLib.DeBranges

namespace PaperLib.CanonicalSystem

private noncomputable abbrev L2C (a x : ℝ) := Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)

section ExtensionByZero

private theorem volume_restrict_Icc_eq_smul_cm (a x : ℝ) :
    volume.restrict (Icc a x) = ENNReal.ofReal Real.pi • canonicalMeasure a x := by
  rw [canonicalMeasure_def, smul_smul, ← ENNReal.ofReal_mul Real.pi_pos.le,
    mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, one_smul]

private theorem canonicalMeasure_restrict_Icc {a x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) :
    (canonicalMeasure a x₂).restrict (Icc a x₁) = canonicalMeasure a x₁ := by
  rw [canonicalMeasure_def, canonicalMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_right hx₁₂)]

private theorem ae_volume_Icc_iff_ae_canonicalMeasure {a x : ℝ} (p : ℝ → Prop) :
    (∀ᵐ t ∂volume.restrict (Icc a x), p t) ↔ ∀ᵐ t ∂canonicalMeasure a x, p t := by
  rw [canonicalMeasure_def]; have hne := (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  simp only [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, hne, false_or]

private theorem ae_Ioc_of_ae_cm {a x : ℝ} {p : ℝ → Prop} (hp : ∀ᵐ t ∂canonicalMeasure a x, p t) :
    ∀ᵐ t ∂volume.restrict (Ioc a x), p t :=
  ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    ((ae_volume_Icc_iff_ae_canonicalMeasure _).mpr hp)

private theorem Ioc_inter_Icc_of_le {a x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) :
    Ioc a x₂ ∩ Icc a x₁ = Ioc a x₁ := by
  ext t; exact ⟨fun ⟨⟨h1, _⟩, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hx₁₂⟩, h1.le, h2⟩⟩

private theorem toLp_eq_add_of_ae {μ : Measure ℝ} {f g h : ℝ → EuclideanSpace ℂ (Fin 2)}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (hae : h =ᵐ[μ] f + g) :
    hh.toLp h = hf.toLp f + hg.toLp g :=
  Lp.ext (hh.coeFn_toLp.trans (hae.trans
    ((hf.coeFn_toLp.add hg.coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)))

private theorem toLp_eq_smul_of_ae {μ : Measure ℝ} (c : ℂ) {f h : ℝ → EuclideanSpace ℂ (Fin 2)}
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) (hae : h =ᵐ[μ] c • f) :
    hh.toLp h = c • hf.toLp f :=
  Lp.ext (hh.coeFn_toLp.trans (hae.trans
    ((hf.coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul c _).symm)))

private theorem integrableOn_entry {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (i j : Fin 2) :
    IntegrableOn (fun t ↦ H t i j) (Icc a b) := by
  refine (isCanonicalHamiltonianOn_iff_trace.mp hH).2.2.1.mono'
    ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.1 i j) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hpsd := hH.posSemidef ht; have hdet := hpsd.det_nonneg; rw [Matrix.det_fin_two] at hdet
  have h00 : 0 ≤ H t 0 0 := hpsd.diag_nonneg; have h11 : 0 ≤ H t 1 1 := hpsd.diag_nonneg
  have hsym : H t 1 0 = H t 0 1 := by simpa using congrArg (fun M ↦ M 1 0) (hH.transpose_eq ht).symm
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Real.norm_eq_abs]
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [abs_of_nonneg h00]; linarith
  · exact abs_le.mpr (abs_le_of_sq_le_sq' (by rw [hsym] at hdet; nlinarith) (by linarith))
  · exact abs_le.mpr (abs_le_of_sq_le_sq' (by rw [hsym] at hdet ⊢; nlinarith) (by linarith))
  · rw [abs_of_nonneg h11]; linarith

private theorem memLp_indicator_canonicalMeasure {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) (u : WeightedL2H H a x₁) :
    MemLp ((Icc a x₁).indicator (u : L2C a x₁)) 2 (canonicalMeasure a x₂) := by
  change eLpNorm ((Icc a x₁).indicator _) 2 (canonicalMeasure a x₂) < ⊤
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
    canonicalMeasure_restrict_Icc hx₁₂]; exact Lp.eLpNorm_lt_top _

private theorem ae_restrict_Icc_of_canonicalMeasure {a x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂)
    {p : ℝ → Prop} (hp : ∀ᵐ t ∂canonicalMeasure a x₁, p t) :
    ∀ᵐ t ∂canonicalMeasure a x₂, t ∈ Icc a x₁ → p t := by
  rw [← ae_restrict_iff' measurableSet_Icc, canonicalMeasure_restrict_Icc hx₁₂]; exact hp

private theorem mem_ker_weylTransform_iff {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    {hH : IsCanonicalHamiltonianOn H a b} {hx : x ∈ Icc a b} {hpos : 0 < ∫ t in a..x, H t 0 0}
    (u : WeightedL2H H a x) :
    u ∈ LinearMap.ker (weylTransform hH hx hpos).toLinearMap ↔
      ∀ z : ℂ, weylTransform hH hx hpos u z = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact ⟨fun h z ↦ by rw [h, DeBranges.deBrangesSpace_zero_apply],
    fun h ↦ DeBranges.deBrangesSpace_ext_apply fun z ↦
      (h z).trans (DeBranges.deBrangesSpace_zero_apply z).symm⟩

section ExtProps
variable {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}

/-- Positivity of `∫ t in a..x, H t 0 0` is preserved when `x` increases. -/
theorem integral_zero_zero_pos_of_le (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b)
    (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0) :
    0 < ∫ t in a..x₂, H t 0 0 := by
  have hint := integrableOn_entry hH 0 0
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hx₁.1).mpr
    (hint.mono_set (Icc_subset_Icc_right hx₁.2))
  have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hx₁₂).mpr
    (hint.mono_set (Icc_subset_Icc hx₁.1 hx₂.2))
  have hnn : 0 ≤ ∫ t in x₁..x₂, H t 0 0 := intervalIntegral.integral_nonneg hx₁₂
    fun t ht ↦ (hH.posSemidef ⟨hx₁.1.trans ht.1, ht.2.trans hx₂.2⟩).diag_nonneg
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; linarith

/-- Isometric extension by zero from `WeightedL2H H a x₁` to `WeightedL2H H a x₂` for
`a ≤ x₁ ≤ x₂ ≤ b`. -/
noncomputable def extendWeightedL2H (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b)
    (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂) : WeightedL2H H a x₁ →ₗᵢ[ℂ] WeightedL2H H a x₂ where
  toFun u := ⟨(memLp_indicator_canonicalMeasure hx₁₂ u).toLp _, by
    rw [mem_weightedL2H_iff hH hx₂]
    have hu := ae_restrict_Icc_of_canonicalMeasure hx₁₂ ((mem_weightedL2H_iff hH hx₁ _).mp u.2)
    filter_upwards [(memLp_indicator_canonicalMeasure hx₁₂ u).coeFn_toLp, hu] with t hcoe htu
    rw [hcoe]; by_cases ht : t ∈ Icc a x₁
    · rw [indicator_of_mem ht]; exact htu ht
    · rw [indicator_of_notMem ht]; simp⟩
  map_add' u v := Subtype.ext <| toLp_eq_add_of_ae (memLp_indicator_canonicalMeasure hx₁₂ u)
    (memLp_indicator_canonicalMeasure hx₁₂ v) (memLp_indicator_canonicalMeasure hx₁₂ (u + v)) <| by
      filter_upwards [ae_restrict_Icc_of_canonicalMeasure hx₁₂
        (Lp.coeFn_add (u : L2C a x₁) (v : L2C a x₁))] with t ht
      change (Icc a x₁).indicator ((u : L2C a x₁) + (v : L2C a x₁)) t =
        ((Icc a x₁).indicator (u : L2C a x₁) + (Icc a x₁).indicator (v : L2C a x₁)) t
      by_cases htm : t ∈ Icc a x₁
      · rw [Pi.add_apply, indicator_of_mem htm, indicator_of_mem htm, indicator_of_mem htm,
          ht htm, Pi.add_apply]
      · simp [htm]
  map_smul' c u := Subtype.ext <| toLp_eq_smul_of_ae c (memLp_indicator_canonicalMeasure hx₁₂ u)
    (memLp_indicator_canonicalMeasure hx₁₂ (c • u)) <| by
      filter_upwards [ae_restrict_Icc_of_canonicalMeasure hx₁₂
        (Lp.coeFn_smul c (u : L2C a x₁))] with t ht
      change (Icc a x₁).indicator (c • (u : L2C a x₁)) t =
        (c • (Icc a x₁).indicator (u : L2C a x₁)) t
      by_cases htm : t ∈ Icc a x₁
      · rw [Pi.smul_apply, indicator_of_mem htm, indicator_of_mem htm, ht htm, Pi.smul_apply]
      · simp [htm]
  norm_map' u := by
    change ‖(memLp_indicator_canonicalMeasure hx₁₂ u).toLp _‖ = ‖(u : L2C a x₁)‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (memLp_indicator_canonicalMeasure hx₁₂ u).coeFn_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
      canonicalMeasure_restrict_Icc hx₁₂]

/-- Almost-everywhere representation of `extendWeightedL2H` as the indicator extension on
`Icc a x₁`. -/
theorem coeFn_extendWeightedL2H (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b)
    (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂) (u : WeightedL2H H a x₁) :
    ((extendWeightedL2H hH hx₁ hx₂ hx₁₂ u :
        Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x₂)) :
        ℝ → EuclideanSpace ℂ (Fin 2)) =ᵐ[canonicalMeasure a x₂]
      (Icc a x₁).indicator (u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x₁)) :=
  (memLp_indicator_canonicalMeasure hx₁₂ u).coeFn_toLp

/-- Evaluating the Weyl transform at `x₂` on the zero-extension of `u` agrees pointwise on `ℂ`
with evaluating the Weyl transform at `x₁` on `u`. -/
theorem weylTransform_extendWeightedL2H (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b)
    (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0)
    (hpos₂ : 0 < ∫ t in a..x₂, H t 0 0) (u : WeightedL2H H a x₁) (z : ℂ) :
    weylTransform hH hx₂ hpos₂ (extendWeightedL2H hH hx₁ hx₂ hx₁₂ u) z =
      weylTransform hH hx₁ hpos₁ u z := by
  rw [weylTransform_apply, weylTransform_apply, inner_weightedL2H_eq_integral hx₂.1,
    inner_weightedL2H_eq_integral hx₁.1, intervalIntegral.integral_of_le hx₂.1,
    intervalIntegral.integral_of_le hx₁.1]; congr 1
  have hb₂ := ae_Ioc_of_ae_cm (WeightedL2H.coeFn_basisVec hH hx₂ z)
  have hb₁ := ae_Ioc_of_ae_cm (WeightedL2H.coeFn_basisVec hH hx₁ z)
  have hv₂ := ae_Ioc_of_ae_cm (coeFn_extendWeightedL2H hH hx₁ hx₂ hx₁₂ u)
  have hind : ∫ t in Ioc a x₂, ⟪(WeightedL2H.basisVec hH hx₂ z : L2C a x₂) t,
      (extendWeightedL2H hH hx₁ hx₂ hx₁₂ u : L2C a x₂) t⟫_ℂ =
    ∫ t in Ioc a x₂, (Icc a x₁).indicator (fun t ↦
      ⟪(WeightedL2H.basisVec hH hx₂ z : L2C a x₂) t, (u : L2C a x₁) t⟫_ℂ) t := by
    refine integral_congr_ae ?_; filter_upwards [hv₂] with t ht; rw [ht]
    by_cases h : t ∈ Icc a x₁
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_right]
  rw [hind, setIntegral_indicator measurableSet_Icc, Ioc_inter_Icc_of_le hx₁₂]
  have hb₂' := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hx₁₂) hb₂
  exact integral_congr_ae (by filter_upwards [hb₂', hb₁] with t h1 h2; rw [h1, h2])

/-- Contractive nesting of de Branges spaces along a canonical system. -/
theorem deBrangesSpace_contractive_of_le (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b)
    (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0) :
    DeBranges.IsContractiveSubspace
      ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁) (deBrangesE_ne_zero_ofReal hH hx₁)
      ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
        (integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁))
      (deBrangesE_ne_zero_ofReal hH hx₂) := by
  have hpos₂ := integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁
  intro F; let u₀ := (weylTransformEquiv hH hx₁ hpos₁).symm F
  let v := extendWeightedL2H hH hx₁ hx₂ hx₁₂ (u₀ : WeightedL2H H a x₁)
  refine ⟨weylTransform hH hx₂ hpos₂ v, fun z ↦ ?_, ?_⟩
  · rw [weylTransform_extendWeightedL2H hH hx₁ hx₂ hx₁₂ hpos₁ hpos₂,
      ← weylTransformEquiv_apply hH hx₁ hpos₁ u₀,
      (weylTransformEquiv hH hx₁ hpos₁).apply_symm_apply F]
  · exact (weylTransform_norm_le hH hx₂ hpos₂ v).trans_eq
      ((LinearIsometry.norm_map _ _).trans ((weylTransformEquiv hH hx₁ hpos₁).symm.norm_map F))

/-- Monotonicity of de Branges space membership along a canonical system chain. -/
theorem isInDeBrangesSpace_mono (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b)
    (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0)
    (F : DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁)
      (deBrangesE_ne_zero_ofReal hH hx₁)) :
    DeBranges.IsInDeBrangesSpace (deBrangesE H a x₂) (⇑F) :=
  (deBrangesSpace_contractive_of_le hH hx₁ hx₂ hx₁₂ hpos₁).isInDeBrangesSpace F

/-- Monotone non-increasing norm along a canonical system chain. -/
theorem deBrangesSpace_norm_le_of_le (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b)
    (hx₂ : x₂ ∈ Icc a b) (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0)
    (F : DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁)
      (deBrangesE_ne_zero_ofReal hH hx₁))
    (G : DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
      (integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁)) (deBrangesE_ne_zero_ofReal hH hx₂))
    (hGF : ∀ z : ℂ, G z = F z) : ‖G‖ ≤ ‖F‖ := by
  have hc := deBrangesSpace_contractive_of_le hH hx₁ hx₂ hx₁₂ hpos₁
  exact (DeBranges.deBrangesSpace_ext_apply fun z ↦
    (hGF z).trans (hc.toContinuousLinearMap_apply F z).symm) ▸ hc.norm_toContinuousLinearMap_le F

end ExtProps

end ExtensionByZero

section Indivisibility

/-- A Hamiltonian `H` is indivisible on `[c, d]` if `c < d` and `H t = (H t).trace • P` a.e. on
`[c, d]` for a constant rank-one orthogonal projection `P`. -/
def IsIndivisibleOn (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (c d : ℝ) : Prop :=
  c < d ∧ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsRankOneProj P ∧
    ∀ᵐ t ∂volume.restrict (Icc c d), H t = (H t).trace • P

/-- Definitional equality unfolding `IsIndivisibleOn`. -/
theorem isIndivisibleOn_def (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (c d : ℝ) :
    IsIndivisibleOn H c d = (c < d ∧ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsRankOneProj P ∧
      ∀ᵐ t ∂volume.restrict (Icc c d), H t = (H t).trace • P) := by rfl

/-- Characterization of `IsIndivisibleOn` on `[c, d]`. -/
theorem isIndivisibleOn_iff (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (c d : ℝ) :
    IsIndivisibleOn H c d ↔ c < d ∧ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsRankOneProj P ∧
      ∀ᵐ t ∂volume.restrict (Icc c d), H t = (H t).trace • P := Iff.rfl

/-- `H` has an indivisible interval surrounding `x` inside `[a, b]` if there exist
`a ≤ c < x < d ≤ b` with `IsIndivisibleOn H c d` and positive trace integrals on `[c, x]` and
`[x, d]`. -/
def IsIndivisibleAround (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b x : ℝ) : Prop :=
  ∃ c d : ℝ, a ≤ c ∧ c < x ∧ x < d ∧ d ≤ b ∧ IsIndivisibleOn H c d ∧
    (0 < ∫ t in c..x, (H t).trace) ∧ (0 < ∫ t in x..d, (H t).trace)

/-- Definitional equality unfolding `IsIndivisibleAround`. -/
theorem isIndivisibleAround_def (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b x : ℝ) :
    IsIndivisibleAround H a b x = (∃ c d : ℝ, a ≤ c ∧ c < x ∧ x < d ∧ d ≤ b ∧
      IsIndivisibleOn H c d ∧ (0 < ∫ t in c..x, (H t).trace) ∧
      (0 < ∫ t in x..d, (H t).trace)) := by rfl

/-- Characterization of `IsIndivisibleAround` for `x` inside `[a, b]`. -/
theorem isIndivisibleAround_iff (H : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b x : ℝ) :
    IsIndivisibleAround H a b x ↔ ∃ c d : ℝ, a ≤ c ∧ c < x ∧ x < d ∧ d ≤ b ∧
      IsIndivisibleOn H c d ∧ (0 < ∫ t in c..x, (H t).trace) ∧
      (0 < ∫ t in x..d, (H t).trace) := Iff.rfl

end Indivisibility

end PaperLib.CanonicalSystem
