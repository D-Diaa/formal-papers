module

public import PaperLib.Analysis.CStarAlgebra.Groupoid.FullCStar
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Regular Representations, Reduced Groupoid C⋆-Algebra, and Faithful Conditional Expectation

This module constructs the left regular representations $\lambda_x$ of a locally compact Hausdorff
étale topological groupoid $G = \mathrm{Quiver.Total}\ C$ on the source-fiber Hilbert spaces
$\ell^2(G_x)$, builds the reduced groupoid C⋆-algebra `CStarAlgebra.GroupoidReducedCStar C` (written
$C^*_r(G)$), establishes the canonical surjective quotient ⋆-homomorphism
$C^*(G) \twoheadrightarrow C^*_r(G)$, proves injectivity of the canonical maps from $C_c(G)$ and
isometry of the diagonal embeddings of $C_0(G^{(0)})$ into both $C^*(G)$ and $C^*_r(G)$, and
constructs Renault's faithful conditional expectation $E : C^*_r(G) \to C_0(G^{(0)})$.

## Main declarations

* `CStarAlgebra.GroupoidReducedCStar.SourceFiber`,
  `CStarAlgebra.GroupoidReducedCStar.SourceFiberL2`,
  `CStarAlgebra.GroupoidReducedCStar.leftRegularRep`: source-fiber Hilbert spaces $\ell^2(G_x)$ and
  left
  regular representations $\lambda_x : C_c(G) \to \mathcal{B}(\ell^2(G_x))$ with the Schur bound
  $\|\lambda_x(f)\| \le \sqrt{\|f\|_{1,s}\,\|f\|_{1,r}} \le \|f\|_I$.
* `CStarAlgebra.GroupoidReducedCStar.rightTranslationUnitary`: unitary intertwining operators
  $U_\gamma : \ell^2(G_{\gamma.\mathrm{right}}) \simeq \ell^2(G_{\gamma.\mathrm{left}})$.
* `CStarAlgebra.GroupoidReducedCStar.reducedSeminorm`, `CStarAlgebra.GroupoidReducedCStar`,
  `CStarAlgebra.GroupoidReducedCStar.toReducedCStar`,
  `CStarAlgebra.GroupoidReducedCStar.toReducedCStar_injective`,
  `CStarAlgebra.GroupoidFullCStar.toFullCStar_injective`: reduced C⋆-norm, $C^*_r(G)$, and
  injectivity
  of $C_c(G) \hookrightarrow C^*_r(G), C^*(G)$.
* `CStarAlgebra.GroupoidReducedCStar.fullToReduced`,
  `CStarAlgebra.GroupoidReducedCStar.fullToReduced_surjective`,
  `CStarAlgebra.GroupoidReducedCStar.diagReducedHom`,
  `CStarAlgebra.GroupoidReducedCStar.isometry_diagReducedHom`,
  `CStarAlgebra.GroupoidFullCStar.isometry_diagFullHom`: canonical quotient $C^*(G)
  \twoheadrightarrow
  C^*_r(G)$ and isometric diagonal embeddings of $C_0(G^{(0)})$.
* `CStarAlgebra.GroupoidReducedCStar.conditionalExpectation`,
  `CStarAlgebra.GroupoidReducedCStar.conditionalExpectation_diagReducedHom`,
  `CStarAlgebra.GroupoidReducedCStar.conditionalExpectation_faithful`: Renault's contractive,
  $C_0(G^{(0)})$-bimodule, positive, faithful conditional expectation $E : C^*_r(G) \to
  C_0(G^{(0)})$.
* `CStarAlgebra.GroupoidReducedCStar.discreteBool_reducedCStar_witness`: concrete norm-`1` witness
  on
  `Discrete Bool`.
-/

@[expose] public section

open CategoryTheory Filter Set Topology
open scoped CompactlySupported ZeroAtInfty ComplexOrder InnerProductSpace

open TauCeti TopologicalGroupoid

namespace CStarAlgebra

namespace GroupoidReducedCStar

/-! ### Source-fiber Hilbert spaces `ℓ²(G_x)` -/

section FiberHilbert
variable (C : Type*) [Quiver C]

/-- The source fiber `G_x = {a : Quiver.Total C // a.left = x}` over an object `x : C`. -/
abbrev SourceFiber (x : C) : Type _ := {a : Quiver.Total C // a.left = x}

/-- The Hilbert space `ℓ²(G_x)` of square-summable functions on the source fiber over `x : C`. -/
abbrev SourceFiberL2 (x : C) : Type _ := lp (fun _ : SourceFiber C x ↦ ℂ) 2

variable {C}

/-- Standard orthonormal basis vector `δ_α ∈ ℓ²(G_x)` supported at `α : SourceFiber C x`. -/
noncomputable def basisVec {x : C} (α : SourceFiber C x) : SourceFiberL2 C x := by
  classical exact lp.single 2 α (1 : ℂ)

theorem basisVec_apply {x : C} (α β : SourceFiber C x) :
    basisVec α β = by classical exact if β = α then (1 : ℂ) else 0 := by
  classical
  change (lp.single 2 α (1 : ℂ) : SourceFiber C x → ℂ) β = if β = α then 1 else 0
  rw [lp.single_apply, Pi.single_apply]

@[simp] theorem basisVec_apply_self {x : C} (α : SourceFiber C x) : basisVec α α = 1 := by
  classical
  change (lp.single (E := fun _ : SourceFiber C x ↦ ℂ) 2 α (1 : ℂ) : SourceFiber C x → ℂ) α = 1
  exact lp.single_apply_self (E := fun _ : SourceFiber C x ↦ ℂ) 2 α (1 : ℂ)

@[simp] theorem basisVec_apply_of_ne {x : C} {α β : SourceFiber C x} (h : β ≠ α) :
    basisVec α β = 0 := by
  classical
  change (lp.single (E := fun _ : SourceFiber C x ↦ ℂ) 2 α (1 : ℂ) : SourceFiber C x → ℂ) β = 0
  exact lp.single_apply_ne (E := fun _ : SourceFiber C x ↦ ℂ) 2 α (1 : ℂ) h

@[simp] theorem norm_basisVec {x : C} (α : SourceFiber C x) : ‖basisVec α‖ = 1 := by
  classical
  change ‖lp.single (E := fun _ : SourceFiber C x ↦ ℂ) 2 α (1 : ℂ)‖ = 1
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]

@[simp] theorem inner_basisVec_left {x : C} (α : SourceFiber C x) (ξ : SourceFiberL2 C x) :
    ⟪basisVec α, ξ⟫_ℂ = ξ α := by
  classical
  change ⟪lp.single 2 α (1 : ℂ), ξ⟫_ℂ = ξ α
  rw [lp.inner_single_left]
  simp

@[simp] theorem inner_basisVec_right {x : C} (ξ : SourceFiberL2 C x) (α : SourceFiber C x) :
    ⟪ξ, basisVec α⟫_ℂ = star (ξ α) := by
  rw [← inner_conj_symm, inner_basisVec_left]; rfl

/-- Two bounded linear operators on `SourceFiberL2 C x` agree iff they agree on all basis vectors
`basisVec α`. -/
theorem clm_ext_basisVec {x : C} {T S : SourceFiberL2 C x →L[ℂ] SourceFiberL2 C x}
    (h : ∀ α : SourceFiber C x, T (basisVec α) = S (basisVec α)) : T = S := by
  classical
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hsum : HasSum (fun α : SourceFiber C x ↦ lp.single 2 α (ξ α)) ξ :=
    lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) ξ
  have hterm : ∀ α : SourceFiber C x, T (lp.single 2 α (ξ α)) = S (lp.single 2 α (ξ α)) := by
    intro α
    have hsm : lp.single (E := fun _ : SourceFiber C x ↦ ℂ) 2 α (ξ α) = ξ α • basisVec α := by
      ext β
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply, lp.single_apply,
        Pi.single_apply]
      split_ifs <;> simp
    rw [hsm, map_smul, map_smul, h α]
  have hT := hsum.map T.toLinearMap T.continuous
  have hS := hsum.map S.toLinearMap S.continuous
  have hT' : HasSum (fun α : SourceFiber C x ↦ S (lp.single 2 α (ξ α))) (T ξ) := by
    convert hT using 1; exact funext fun α ↦ (hterm α).symm
  exact hT'.unique hS

end FiberHilbert

/-- The canonical unit arrow `⟨x, x, 𝟙 x⟩` as an element of `SourceFiber C x`. -/
def unitArrow {C : Type*} [Category C] (x : C) : SourceFiber C x := ⟨⟨x, x, 𝟙 x⟩, rfl⟩

/-! ### Left regular representations `λ_x : GroupoidConvolution C →⋆ₙₐ[ℂ] B(ℓ²(G_x))` -/

section LeftRegular
variable {C : Type*} [Category C] [IsGroupoid C]

/-- Bijection between `SourceFiber C x` and the target fiber over `α.right` sending
`γ ↦ γ⁻¹ ∘ α`. -/
private noncomputable def sourceFiberToTargetFiber {x : C} (α : SourceFiber C x) :
    SourceFiber C x ≃ {β : Quiver.Total C // β.right = α.1.right} where
  toFun γ := ⟨(⟨γ.1.right, γ.1.left, inv γ.1.hom⟩ : Quiver.Total C).comp α.1 (γ.2.trans α.2.symm),
    Quiver.Total.comp_right _ _ _⟩
  invFun β := ⟨α.1.comp ⟨β.1.right, β.1.left, inv β.1.hom⟩ β.2.symm,
    (Quiver.Total.comp_left _ _ _).trans α.2⟩
  left_inv := fun ⟨⟨u, v, m⟩, hγ⟩ ↦ Subtype.ext <| by
    rcases α with ⟨⟨a, b, n⟩, hα⟩; dsimp only at hγ hα ⊢; subst hγ hα
    have hc : (⟨v, a, inv m⟩ : Quiver.Total C).comp ⟨a, b, n⟩ rfl = ⟨v, b, inv m ≫ n⟩ := by
      rw [Quiver.Total.comp_def]; simp
    exact (Quiver.Total.comp_congr rfl
      (congrArg (fun c : Quiver.Total C ↦ (⟨c.right, c.left, inv c.hom⟩ : Quiver.Total C)) hc)
      _ rfl).trans (by rw [Quiver.Total.comp_def]; simp)
  right_inv := fun ⟨⟨u, v, m⟩, hβ⟩ ↦ Subtype.ext <| by
    rcases α with ⟨⟨a, b, n⟩, hα⟩; dsimp only at hβ hα ⊢; subst hβ hα
    have hc : (⟨a, v, n⟩ : Quiver.Total C).comp ⟨v, u, inv m⟩ rfl = ⟨a, u, n ≫ inv m⟩ := by
      rw [Quiver.Total.comp_def]; simp
    exact (Quiver.Total.comp_congr
      (congrArg (fun c : Quiver.Total C ↦ (⟨c.right, c.left, inv c.hom⟩ : Quiver.Total C)) hc)
      rfl _ rfl).trans (by rw [Quiver.Total.comp_def]; simp)

/-- Bijection between `SourceFiber C x` and the source fiber over `γ.right` sending
`α ↦ γ⁻¹ ∘ α`. -/
private noncomputable def sourceFiberToSourceFiber {x : C} (γ : SourceFiber C x) :
    SourceFiber C x ≃ {β : Quiver.Total C // β.left = γ.1.right} where
  toFun α := ⟨(⟨γ.1.right, γ.1.left, inv γ.1.hom⟩ : Quiver.Total C).comp α.1 (γ.2.trans α.2.symm),
    Quiver.Total.comp_left _ _ _⟩
  invFun β := ⟨γ.1.comp β.1 β.2.symm, (Quiver.Total.comp_left _ _ _).trans γ.2⟩
  left_inv α := Subtype.ext
    (Quiver.Total.comp_inv_comp γ.1 α.1 (γ.2.trans α.2.symm) (by simp))
  right_inv β := Subtype.ext
    (Quiver.Total.inv_comp_comp γ.1 β.1 β.2.symm (by simp))

/-- Kernel arrow `γ⁻¹ ∘ α` used in the left regular representation on `SourceFiber C x`. -/
noncomputable def kernelArrow {x : C} (γ α : SourceFiber C x) : Quiver.Total C :=
  (⟨γ.1.right, γ.1.left, inv γ.1.hom⟩ : Quiver.Total C).comp α.1 (γ.2.trans α.2.symm)

private theorem kernelArrow_inv {x : C} (γ α : SourceFiber C x) :
    (⟨(kernelArrow γ α).right, (kernelArrow γ α).left, inv (kernelArrow γ α).hom⟩ :
      Quiver.Total C) = kernelArrow α γ := by
  rcases γ with ⟨⟨u, v, m⟩, hγ⟩; rcases α with ⟨⟨a, b, n⟩, hα⟩
  dsimp only [kernelArrow] at hγ hα ⊢; subst hγ hα
  have hc : (⟨v, a, inv m⟩ : Quiver.Total C).comp ⟨a, b, n⟩ rfl = ⟨v, b, inv m ≫ n⟩ := by
    rw [Quiver.Total.comp_def]; simp
  rw [congrArg (fun c : Quiver.Total C ↦ (⟨c.right, c.left, inv c.hom⟩ : Quiver.Total C)) hc,
    Quiver.Total.comp_def]; simp

/-- Raw pointwise action `(λ_x(f) ξ)(α) = ∑_γ f(γ⁻¹ ∘ α) ξ(γ)`. -/
noncomputable def leftRegFun (x : C) (f : Quiver.Total C → ℂ) (ξ : SourceFiber C x → ℂ)
    (α : SourceFiber C x) : ℂ :=
  ∑ᶠ γ : SourceFiber C x, f (kernelArrow γ α) * ξ γ

variable [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
  [T2Space (Quiver.Total C)] [LocallyCompactSpace (Quiver.Total C)]

omit [LocallyCompactSpace (Quiver.Total C)] in
private theorem finite_support_kernel_left (f : GroupoidConvolution C) {x : C}
    (α : SourceFiber C x) :
    Function.HasFiniteSupport fun γ : SourceFiber C x ↦ f (kernelArrow γ α) := by
  have hfin := finite_support_targetFiber f.hasCompactSupport α.1.right
  exact (hfin.preimage (sourceFiberToTargetFiber α).injective.injOn).subset fun γ hγ ↦ hγ

omit [LocallyCompactSpace (Quiver.Total C)] in
private theorem finite_support_kernel_right (f : GroupoidConvolution C) {x : C}
    (γ : SourceFiber C x) :
    Function.HasFiniteSupport fun α : SourceFiber C x ↦ f (kernelArrow γ α) := by
  have hfin := finite_support_sourceFiber f.hasCompactSupport γ.1.right
  exact (hfin.preimage (sourceFiberToSourceFiber γ).injective.injOn).subset fun α hα ↦ hα

private theorem finsum_norm_kernel_left_le (f : GroupoidConvolution C) {x : C}
    (α : SourceFiber C x) :
    ∑ᶠ γ : SourceFiber C x, ‖f (kernelArrow γ α)‖ ≤ f.targetL1Norm := by
  have heq : (∑ᶠ γ : SourceFiber C x, ‖f (kernelArrow γ α)‖) =
      ∑ᶠ β : {β : Quiver.Total C // β.right = α.1.right}, ‖f β.1‖ :=
    finsum_comp_equiv (sourceFiberToTargetFiber α)
      (f := fun β : {β : Quiver.Total C // β.right = α.1.right} ↦ ‖f β.1‖)
  rw [heq]; exact f.finsum_targetFiber_norm_le α.1.right

private theorem finsum_norm_kernel_right_le (f : GroupoidConvolution C) {x : C}
    (γ : SourceFiber C x) :
    ∑ᶠ α : SourceFiber C x, ‖f (kernelArrow γ α)‖ ≤ f.sourceL1Norm := by
  have heq : (∑ᶠ α : SourceFiber C x, ‖f (kernelArrow γ α)‖) =
      ∑ᶠ β : {β : Quiver.Total C // β.left = γ.1.right}, ‖f β.1‖ :=
    finsum_comp_equiv (sourceFiberToSourceFiber γ)
      (f := fun β : {β : Quiver.Total C // β.left = γ.1.right} ↦ ‖f β.1‖)
  rw [heq]; exact f.finsum_sourceFiber_norm_le γ.1.right

/-- Schur test on finite subsets of `SourceFiber C x`:
`∑_{α ∈ F} ‖(λ_x(f) ξ)(α)‖² ≤ (‖f‖_{1,s} · ‖f‖_{1,r}) · ‖ξ‖²`. -/
private theorem schur_sum_le (x : C) (f : GroupoidConvolution C) (ξ : SourceFiberL2 C x)
    (F : Finset (SourceFiber C x)) :
    ∑ α ∈ F, ‖leftRegFun x f ξ α‖ ^ (2 : ENNReal).toReal ≤
      (Real.sqrt (f.sourceL1Norm * f.targetL1Norm) * ‖ξ‖) ^ (2 : ENNReal).toReal := by
  classical
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hpos2 : (0 : ℝ) < (2 : ENNReal).toReal := by rw [h2]; norm_num
  simp_rw [h2, Real.rpow_two]
  let S (α : SourceFiber C x) : Finset (SourceFiber C x) :=
    (finite_support_kernel_left f α).toFinset
  let T : Finset (SourceFiber C x) := F.biUnion S
  have hrow : ∀ α ∈ F, ‖leftRegFun x f ξ α‖ ^ 2 ≤
      f.targetL1Norm * ∑ γ ∈ T, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ ^ 2 := by
    intro α hαF
    have hsum : leftRegFun x f ξ α = ∑ γ ∈ S α, f (kernelArrow γ α) * ξ γ :=
      finsum_eq_sum_of_support_subset _ (s := S α) fun γ hγ ↦
        Finset.mem_coe.mpr (Set.Finite.mem_toFinset _ |>.mpr (mul_ne_zero_iff.mp hγ).1)
    have htri : ‖leftRegFun x f ξ α‖ ≤ ∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ := by
      rw [hsum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ (norm_mul _ _).le)
    have hcs : (∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖) ^ 2 ≤
        (∑ γ ∈ S α, ‖f (kernelArrow γ α)‖) *
          (∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (S α)
        (fun γ ↦ Real.sqrt ‖f (kernelArrow γ α)‖)
        (fun γ ↦ Real.sqrt ‖f (kernelArrow γ α)‖ * ‖ξ γ‖)
      have hL : (∑ γ ∈ S α, Real.sqrt ‖f (kernelArrow γ α)‖ *
          (Real.sqrt ‖f (kernelArrow γ α)‖ * ‖ξ γ‖)) =
          ∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ :=
        Finset.sum_congr rfl fun γ _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hR1 : (∑ γ ∈ S α, Real.sqrt ‖f (kernelArrow γ α)‖ ^ 2) =
          ∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ :=
        Finset.sum_congr rfl fun γ _ ↦ Real.sq_sqrt (norm_nonneg _)
      have hR2 : (∑ γ ∈ S α, (Real.sqrt ‖f (kernelArrow γ α)‖ * ‖ξ γ‖) ^ 2) =
          ∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ ^ 2 :=
        Finset.sum_congr rfl fun γ _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rwa [hL, hR1, hR2] at h1
    have hL1 : ∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ ≤ f.targetL1Norm := by
      rw [← finsum_eq_sum_of_support_subset _ (s := S α) fun γ hγ ↦
        Finset.mem_coe.mpr (Set.Finite.mem_toFinset _ |>.mpr (norm_ne_zero_iff.mp hγ))]
      exact finsum_norm_kernel_left_le f α
    have hsub : ∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ ^ 2 ≤
        ∑ γ ∈ T, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem S hαF)
        fun _ _ _ ↦ by positivity
    calc
      ‖leftRegFun x f ξ α‖ ^ 2 ≤ (∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ γ ∈ S α, ‖f (kernelArrow γ α)‖) *
            (∑ γ ∈ S α, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ ^ 2) := hcs
      _ ≤ f.targetL1Norm * ∑ γ ∈ T, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ ^ 2 :=
        mul_le_mul hL1 hsub (Finset.sum_nonneg fun _ _ ↦ by positivity) f.targetL1Norm_nonneg
  have hcol : ∀ γ : SourceFiber C x, ∑ α ∈ F, ‖f (kernelArrow γ α)‖ ≤ f.sourceL1Norm := fun γ ↦ by
    have hfin : Function.HasFiniteSupport fun α : SourceFiber C x ↦ ‖f (kernelArrow γ α)‖ :=
      (finite_support_kernel_right f γ).subset fun α hα ↦ by
        simpa [Function.mem_support] using hα
    refine le_trans ?_ (finsum_norm_kernel_right_le f γ)
    rw [finsum_eq_sum_of_support_subset _ (s := F ∪ hfin.toFinset) fun α hα ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hα))]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ norm_nonneg _
  have hξT : ∑ γ ∈ T, ‖ξ γ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    simpa [h2, Real.rpow_two] using lp.sum_rpow_le_norm_rpow hpos2 ξ T
  calc
    ∑ α ∈ F, ‖leftRegFun x f ξ α‖ ^ 2
        ≤ ∑ α ∈ F, f.targetL1Norm * ∑ γ ∈ T, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ ^ 2 :=
      Finset.sum_le_sum hrow
    _ = f.targetL1Norm * ∑ α ∈ F, ∑ γ ∈ T, ‖f (kernelArrow γ α)‖ * ‖ξ γ‖ ^ 2 := by
      rw [← Finset.mul_sum]
    _ = f.targetL1Norm * ∑ γ ∈ T, (∑ α ∈ F, ‖f (kernelArrow γ α)‖) * ‖ξ γ‖ ^ 2 := by
      congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun γ _ ↦ (Finset.sum_mul ..).symm
    _ ≤ f.targetL1Norm * ∑ γ ∈ T, f.sourceL1Norm * ‖ξ γ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_right (hcol γ) (sq_nonneg _))
        f.targetL1Norm_nonneg
    _ = (f.sourceL1Norm * f.targetL1Norm) * ∑ γ ∈ T, ‖ξ γ‖ ^ 2 := by
      rw [← Finset.mul_sum]; ring
    _ ≤ (f.sourceL1Norm * f.targetL1Norm) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hξT (mul_nonneg f.sourceL1Norm_nonneg f.targetL1Norm_nonneg)
    _ = (Real.sqrt (f.sourceL1Norm * f.targetL1Norm) * ‖ξ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg f.sourceL1Norm_nonneg f.targetL1Norm_nonneg)]

private theorem memℓp_leftRegFun (x : C) (f : GroupoidConvolution C) (ξ : SourceFiberL2 C x) :
    Memℓp (leftRegFun x f ξ) 2 :=
  memℓp_gen' (schur_sum_le x f ξ)

/-- Bounded linear operator `λ_x(f) : ℓ²(G_x) →L[ℂ] ℓ²(G_x)` of left convolution by `f`. -/
noncomputable def leftRegularOp (x : C) (f : GroupoidConvolution C) :
    SourceFiberL2 C x →L[ℂ] SourceFiberL2 C x :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨leftRegFun x f ξ, by exact memℓp_leftRegFun x f ξ⟩
      map_add' := fun ξ η ↦ by
        ext α
        change (∑ᶠ γ : SourceFiber C x, f (kernelArrow γ α) * (ξ γ + η γ)) =
          (∑ᶠ γ : SourceFiber C x, f (kernelArrow γ α) * ξ γ) +
            ∑ᶠ γ : SourceFiber C x, f (kernelArrow γ α) * η γ
        simp_rw [mul_add]
        exact finsum_add_distrib
          ((finite_support_kernel_left f α).subset fun _ h ↦ (mul_ne_zero_iff.mp h).1)
          ((finite_support_kernel_left f α).subset fun _ h ↦ (mul_ne_zero_iff.mp h).1)
      map_smul' := fun c ξ ↦ by
        ext α
        change (∑ᶠ γ : SourceFiber C x, f (kernelArrow γ α) * (c * ξ γ)) =
          c * ∑ᶠ γ : SourceFiber C x, f (kernelArrow γ α) * ξ γ
        rw [show (fun γ : SourceFiber C x ↦ f (kernelArrow γ α) * (c * ξ γ)) =
            fun γ ↦ c * (f (kernelArrow γ α) * ξ γ) from funext fun _ ↦ by ring]
        exact (mul_finsum _ c).symm }
    (Real.sqrt (f.sourceL1Norm * f.targetL1Norm))
    fun ξ ↦ by
      exact lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (schur_sum_le x f ξ)

private theorem leftRegularOp_apply (x : C) (f : GroupoidConvolution C) (ξ : SourceFiberL2 C x)
    (α : SourceFiber C x) :
    leftRegularOp x f ξ α = ∑ᶠ γ : SourceFiber C x, f (kernelArrow γ α) * ξ γ := rfl

private theorem leftRegularOp_basisVec_apply (x : C) (f : GroupoidConvolution C)
    (γ α : SourceFiber C x) :
    leftRegularOp x f (basisVec γ) α = f (kernelArrow γ α) := by
  rw [leftRegularOp_apply, finsum_eq_single _ γ fun δ hδ ↦ by
    rw [basisVec_apply_of_ne hδ, mul_zero], basisVec_apply_self, mul_one]

/-- The left regular representation `λ_x : GroupoidConvolution C →⋆ₙₐ[ℂ] B(ℓ²(G_x))` attached to
an object `x : C`. -/
noncomputable def leftRegularRep (x : C) :
    GroupoidConvolution C →⋆ₙₐ[ℂ] (SourceFiberL2 C x →L[ℂ] SourceFiberL2 C x) where
  toFun := leftRegularOp x
  map_smul' c f := clm_ext_basisVec fun γ ↦ by
    ext α
    change leftRegularOp x (c • f) (basisVec γ) α = c * leftRegularOp x f (basisVec γ) α
    rw [leftRegularOp_basisVec_apply, leftRegularOp_basisVec_apply, GroupoidConvolution.smul_apply]
  map_zero' := clm_ext_basisVec fun γ ↦ by
    ext α
    change leftRegularOp x 0 (basisVec γ) α = 0
    rw [leftRegularOp_basisVec_apply, GroupoidConvolution.zero_apply]
  map_add' f₁ f₂ := clm_ext_basisVec fun γ ↦ by
    ext α
    change leftRegularOp x (f₁ + f₂) (basisVec γ) α =
      leftRegularOp x f₁ (basisVec γ) α + leftRegularOp x f₂ (basisVec γ) α
    rw [leftRegularOp_basisVec_apply, leftRegularOp_basisVec_apply, leftRegularOp_basisVec_apply,
      GroupoidConvolution.add_apply]
  map_mul' f g := clm_ext_basisVec fun γ ↦ by
    ext α
    change leftRegularOp x (f * g) (basisVec γ) α =
      leftRegularOp x f (leftRegularOp x g (basisVec γ)) α
    rw [leftRegularOp_basisVec_apply, GroupoidConvolution.mul_apply_source, leftRegularOp_apply]
    simp_rw [leftRegularOp_basisVec_apply]
    let e : SourceFiber C x ≃ {β : Quiver.Total C // β.left = (kernelArrow γ α).left} :=
      (sourceFiberToSourceFiber γ).trans
        (Equiv.subtypeEquivRight fun _ ↦ by simp [kernelArrow])
    have hcomp : (fun δ : SourceFiber C x ↦ f (kernelArrow δ α) * g (kernelArrow γ δ)) =
        (fun β : {β : Quiver.Total C // β.left = (kernelArrow γ α).left} ↦
          f ((⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp (kernelArrow γ α) β.2) *
            g β.1) ∘ e := funext fun δ ↦ by
      congr 2
      rcases γ with ⟨⟨u, v, m⟩, hγ⟩; rcases δ with ⟨⟨w, z, p⟩, hδ⟩; rcases α with ⟨⟨a, b, n⟩, hα⟩
      dsimp only [e, kernelArrow, sourceFiberToSourceFiber] at hγ hδ hα ⊢
      subst hγ hδ hα
      have hc1 : (⟨v, a, inv m⟩ : Quiver.Total C).comp ⟨a, z, p⟩ rfl = ⟨v, z, inv m ≫ p⟩ := by
        rw [Quiver.Total.comp_def]; simp
      have hc2 : (⟨v, a, inv m⟩ : Quiver.Total C).comp ⟨a, b, n⟩ rfl = ⟨v, b, inv m ≫ n⟩ := by
        rw [Quiver.Total.comp_def]; simp
      exact (by rw [Quiver.Total.comp_def]; simp :
          (⟨z, a, inv p⟩ : Quiver.Total C).comp ⟨a, b, n⟩ rfl = ⟨z, b, inv p ≫ n⟩).trans
        ((Quiver.Total.comp_congr
          (congrArg (fun c : Quiver.Total C ↦ (⟨c.right, c.left, inv c.hom⟩ : Quiver.Total C)) hc1)
          hc2 _ rfl).trans (by rw [Quiver.Total.comp_def]; simp)).symm
    rw [hcomp]
    exact (finsum_comp_equiv e
      (f := fun β : {β : Quiver.Total C // β.left = (kernelArrow γ α).left} ↦
        f ((⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp (kernelArrow γ α) β.2) *
          g β.1)).symm
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine clm_ext_basisVec fun α ↦ ?_
    ext γ
    rw [← inner_basisVec_left γ, ← inner_basisVec_left γ,
      ContinuousLinearMap.adjoint_inner_right, inner_basisVec_right, inner_basisVec_left]
    change leftRegularOp x (star f) (basisVec α) γ = star (leftRegularOp x f (basisVec γ) α)
    rw [leftRegularOp_basisVec_apply, leftRegularOp_basisVec_apply,
      GroupoidConvolution.star_apply, kernelArrow_inv]

/-- Pointwise evaluation of `leftRegularRep x f` on a vector `ξ ∈ ℓ²(G_x)`. -/
theorem leftRegularRep_apply (x : C) (f : GroupoidConvolution C) (ξ : SourceFiberL2 C x)
    (α : SourceFiber C x) :
    leftRegularRep x f ξ α =
      ∑ᶠ γ : SourceFiber C x,
        f ((⟨γ.1.right, γ.1.left, inv γ.1.hom⟩ : Quiver.Total C).comp α.1 (γ.2.trans α.2.symm)) *
          ξ γ := rfl

/-- Evaluation of `leftRegularRep x f` on a standard basis vector `basisVec γ`. -/
@[simp] theorem leftRegularRep_basisVec_apply (x : C) (f : GroupoidConvolution C)
    (γ α : SourceFiber C x) :
    leftRegularRep x f (basisVec γ) α =
      f ((⟨γ.1.right, γ.1.left, inv γ.1.hom⟩ : Quiver.Total C).comp α.1 (γ.2.trans α.2.symm)) :=
  leftRegularOp_basisVec_apply x f γ α

/-- Evaluating `leftRegularRep a.left f` on the unit basis vector `δ_{𝟙 a.left}` at `a` recovers
`f a`. -/
theorem leftRegularRep_unitArrow_apply (f : GroupoidConvolution C) (a : Quiver.Total C) :
    leftRegularRep a.left f (basisVec (unitArrow a.left)) ⟨a, rfl⟩ = f a := by
  rw [leftRegularRep_basisVec_apply]
  congr 1; cases a; simp [unitArrow, Quiver.Total.comp_def]

/-- Inner-product recovery of pointwise values: `⟪δ_a, λ_{a.left}(f) δ_{𝟙 a.left}⟫ = f a`. -/
theorem inner_basisVec_leftRegularRep_unitArrow (f : GroupoidConvolution C) (a : Quiver.Total C) :
    ⟪basisVec (⟨a, rfl⟩ : SourceFiber C a.left),
      leftRegularRep a.left f (basisVec (unitArrow a.left))⟫_ℂ = f a := by
  rw [inner_basisVec_left, leftRegularRep_unitArrow_apply]

/-- Schur operator-norm bound `‖λ_x(f)‖ ≤ √(‖f‖_{1,s} · ‖f‖_{1,r})`. -/
theorem norm_leftRegularRep_le_sqrt_mul (x : C) (f : GroupoidConvolution C) :
    ‖leftRegularRep x f‖ ≤ Real.sqrt (f.sourceL1Norm * f.targetL1Norm) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ξ ↦
    lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (schur_sum_le x f ξ)

/-- Operator-norm bound `‖λ_x(f)‖ ≤ ‖f‖_I`. -/
theorem norm_leftRegularRep_le_iNorm (x : C) (f : GroupoidConvolution C) :
    ‖leftRegularRep x f‖ ≤ f.iNorm :=
  GroupoidConvolution.norm_starHom_le_iNorm (leftRegularRep x) f

/-- Diagonal elements act as multiplication operators by `h α.right` on `ℓ²(G_x)`. -/
@[simp] theorem leftRegularRep_diagConvHom_basisVec (x : C) (h : C_c(C, ℂ))
    (α : SourceFiber C x) :
    leftRegularRep x (GroupoidConvolution.diagConvHom C h) (basisVec α) =
      h α.1.right • basisVec α := by
  ext β
  rw [leftRegularRep_basisVec_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hβα : β = α
  · subst hβα
    rw [basisVec_apply_self, mul_one]
    have hu : (⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp β.1 rfl =
        ⟨β.1.right, β.1.right, 𝟙 β.1.right⟩ := by cases β.1; simp [Quiver.Total.comp_def]
    rw [hu, GroupoidConvolution.diagConvHom_apply_unit]
  · rw [basisVec_apply_of_ne hβα, mul_zero]
    refine GroupoidConvolution.diagConvHom_apply_of_notMem_unitSet h fun hmem ↦ hβα ?_
    rw [mem_unitSet_iff] at hmem
    rcases α with ⟨⟨u, v, m⟩, hα⟩; rcases β with ⟨⟨w, z, n⟩, hβ⟩
    dsimp only at hα hβ hmem; subst hα hβ
    have hc : (⟨v, w, inv m⟩ : Quiver.Total C).comp ⟨w, z, n⟩ rfl = ⟨v, z, inv m ≫ n⟩ := by
      rw [Quiver.Total.comp_def]; simp
    rw [hc] at hmem
    injection hmem with _ hzv hhom
    dsimp only at hzv; subst hzv
    have hmn : m = n := by
      have heq : inv m ≫ n = 𝟙 z := eq_of_heq hhom
      calc m = m ≫ 𝟙 z := (Category.comp_id m).symm
        _ = m ≫ (inv m ≫ n) := by rw [heq]
        _ = n := by simp
    subst hmn; rfl

/-! ### Right-translation unitaries intertwining left regular representations -/

/-- Bijection `SourceFiber C γ.right ≃ SourceFiber C γ.left` given by precomposition with `γ`. -/
noncomputable def rightCompEquiv (γ : Quiver.Total C) :
    SourceFiber C γ.right ≃ SourceFiber C γ.left where
  toFun α := ⟨γ.comp α.1 α.2.symm, Quiver.Total.comp_left _ _ _⟩
  invFun β := ⟨(⟨γ.right, γ.left, inv γ.hom⟩ : Quiver.Total C).comp β.1 β.2.symm,
    Quiver.Total.comp_left _ _ _⟩
  left_inv α := Subtype.ext (Quiver.Total.inv_comp_comp γ α.1 α.2.symm (by simp))
  right_inv β := Subtype.ext (Quiver.Total.comp_inv_comp γ β.1 β.2.symm (by simp))

/-- The unitary operator `U_γ : ℓ²(G_{γ.right}) ≃ₗᵢ[ℂ] ℓ²(G_{γ.left})` induced by right
translation along an arrow `γ : Quiver.Total C`. -/
noncomputable def rightTranslationUnitary (γ : Quiver.Total C) :
    SourceFiberL2 C γ.right ≃ₗᵢ[ℂ] SourceFiberL2 C γ.left where
  toFun ξ := ⟨fun β ↦ ξ ((rightCompEquiv γ).symm β), by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    exact memℓp_gen ((lp.memℓp ξ).summable h2 |>.comp_injective
      (rightCompEquiv γ).symm.injective)⟩
  invFun η := ⟨fun α ↦ η (rightCompEquiv γ α), by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    exact memℓp_gen ((lp.memℓp η).summable h2 |>.comp_injective
      (rightCompEquiv γ).injective)⟩
  left_inv ξ := by ext α; simp
  right_inv η := by ext β; simp
  map_add' _ _ := by ext β; rfl
  map_smul' _ _ := by ext β; rfl
  norm_map' ξ := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    let η : SourceFiberL2 C γ.left := ⟨fun β ↦ ξ ((rightCompEquiv γ).symm β),
      memℓp_gen ((lp.memℓp ξ).summable h2 |>.comp_injective
        (rightCompEquiv γ).symm.injective)⟩
    change ‖η‖ = ‖ξ‖
    rw [lp.norm_eq_tsum_rpow h2 η, lp.norm_eq_tsum_rpow h2 ξ]
    congr 1
    exact Equiv.tsum_eq (rightCompEquiv γ).symm (fun α ↦ ‖ξ α‖ ^ (2 : ENNReal).toReal)

omit [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
  [T2Space (Quiver.Total C)] [LocallyCompactSpace (Quiver.Total C)] in
/-- `rightTranslationUnitary γ` sends the unit basis vector at `γ.right` to `basisVec ⟨γ, rfl⟩`. -/
@[simp] theorem rightTranslationUnitary_unitArrow (γ : Quiver.Total C) :
    rightTranslationUnitary γ (basisVec (unitArrow γ.right)) =
      basisVec (⟨γ, rfl⟩ : SourceFiber C γ.left) := by
  ext β
  change basisVec (unitArrow γ.right) ((rightCompEquiv γ).symm β) =
    basisVec (⟨γ, rfl⟩ : SourceFiber C γ.left) β
  have hunit : rightCompEquiv γ (unitArrow γ.right) = ⟨γ, rfl⟩ := by
    apply Subtype.ext; cases γ; simp [rightCompEquiv, unitArrow, Quiver.Total.comp_def]
  by_cases hβ : β = ⟨γ, rfl⟩
  · subst hβ
    rw [← hunit, Equiv.symm_apply_apply, basisVec_apply_self, basisVec_apply_self]
  · have hne : (rightCompEquiv γ).symm β ≠ unitArrow γ.right := fun heq ↦
      hβ ((Equiv.symm_apply_eq (rightCompEquiv γ)).mp heq |>.trans hunit)
    rw [basisVec_apply_of_ne hne, basisVec_apply_of_ne hβ]

/-- Right-translation unitaries intertwine the left regular representations:
`U_γ (λ_{γ.right}(f) ξ) = λ_{γ.left}(f) (U_γ ξ)`. -/
theorem rightTranslationUnitary_intertwines (γ : Quiver.Total C) (f : GroupoidConvolution C)
    (ξ : SourceFiberL2 C γ.right) :
    rightTranslationUnitary γ (leftRegularRep γ.right f ξ) =
      leftRegularRep γ.left f (rightTranslationUnitary γ ξ) := by
  ext β
  change leftRegularRep γ.right f ξ ((rightCompEquiv γ).symm β) =
    leftRegularRep γ.left f (rightTranslationUnitary γ ξ) β
  rw [leftRegularRep_apply, leftRegularRep_apply]
  have hcomp :
      (fun δ : SourceFiber C γ.right ↦
        f (kernelArrow δ ((rightCompEquiv γ).symm β)) * ξ δ) =
      (fun η : SourceFiber C γ.left ↦
        f (kernelArrow η β) * (rightTranslationUnitary γ ξ) η) ∘ rightCompEquiv γ := by
    funext δ
    simp only [Function.comp_apply]
    change f (kernelArrow δ ((rightCompEquiv γ).symm β)) * ξ δ =
      f (kernelArrow (rightCompEquiv γ δ) β) * ξ ((rightCompEquiv γ).symm (rightCompEquiv γ δ))
    rw [Equiv.symm_apply_apply]
    congr 2
    rcases γ with ⟨x, y, g⟩; rcases δ with ⟨⟨u, v, m⟩, hδ⟩; rcases β with ⟨⟨a, b, n⟩, hβ⟩
    dsimp only [kernelArrow, rightCompEquiv] at hδ hβ ⊢
    subst hδ hβ
    have hc1 : (⟨u, a, inv g⟩ : Quiver.Total C).comp ⟨a, b, n⟩ rfl = ⟨u, b, inv g ≫ n⟩ := by
      rw [Quiver.Total.comp_def]; simp
    have hc2 : (⟨a, u, g⟩ : Quiver.Total C).comp ⟨u, v, m⟩ rfl = ⟨a, v, g ≫ m⟩ := by
      rw [Quiver.Total.comp_def]; simp
    exact (Quiver.Total.comp_congr rfl hc1 _ rfl).trans
      ((by rw [Quiver.Total.comp_def]; simp :
        (⟨v, u, inv m⟩ : Quiver.Total C).comp ⟨u, b, inv g ≫ n⟩ rfl =
          ⟨v, b, inv m ≫ inv g ≫ n⟩).trans
        ((Quiver.Total.comp_congr
          (congrArg (fun c : Quiver.Total C ↦ (⟨c.right, c.left, inv c.hom⟩ : Quiver.Total C)) hc2)
          rfl _ rfl).trans (by rw [Quiver.Total.comp_def]; simp)).symm)
  change (∑ᶠ δ : SourceFiber C γ.right, f (kernelArrow δ ((rightCompEquiv γ).symm β)) * ξ δ) =
    ∑ᶠ η : SourceFiber C γ.left, f (kernelArrow η β) * (rightTranslationUnitary γ ξ) η
  rw [hcomp]
  exact finsum_comp_equiv (rightCompEquiv γ)
    (f := fun η : SourceFiber C γ.left ↦ f (kernelArrow η β) * (rightTranslationUnitary γ ξ) η)

end LeftRegular

/-! ### Reduced C⋆-seminorm, reduced C⋆-algebra `C*_r(G)`, and canonical quotient -/

section ReducedCStar
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

variable (C) in
/-- The reduced C⋆-seminorm `‖f‖_r = sup_{x : C} ‖λ_x(f)‖` on `GroupoidConvolution C`. -/
noncomputable def reducedSeminorm : CStarSeminorm (GroupoidConvolution C) :=
  sSup (Set.range fun x : C ↦ CStarSeminorm.ofStarHom (leftRegularRep x))

private theorem bddAbove_range_leftRegularSeminorm :
    BddAbove (Set.range fun x : C ↦ CStarSeminorm.ofStarHom (leftRegularRep x)) :=
  ⟨StarAlgebra.envelopingSeminorm (GroupoidConvolution C), by
    rintro _ ⟨x, rfl⟩; exact le_top⟩

/-- Every left regular representation is dominated by `reducedSeminorm C`. -/
theorem norm_leftRegularRep_le_reducedSeminorm (x : C) (f : GroupoidConvolution C) :
    ‖leftRegularRep x f‖ ≤ reducedSeminorm C f := by
  have hle : CStarSeminorm.ofStarHom (leftRegularRep x) ≤ reducedSeminorm C :=
    CStarSeminorm.le_csSup bddAbove_range_leftRegularSeminorm ⟨x, rfl⟩
  exact hle f

/-- Explicit supremum formula `reducedSeminorm C f = ⨆ x : C, ‖leftRegularRep x f‖`. -/
theorem reducedSeminorm_apply (f : GroupoidConvolution C) :
    reducedSeminorm C f = ⨆ x : C, ‖leftRegularRep x f‖ := by
  by_cases hC : Nonempty C
  · rw [reducedSeminorm,
      CStarSeminorm.sSup_apply_of_nonempty bddAbove_range_leftRegularSeminorm
        (Set.range_nonempty _) f]
    congr 1; ext r; simp
  · rw [not_nonempty_iff] at hC
    have h0 : f = 0 := GroupoidConvolution.ext fun a ↦ isEmptyElim a.left
    subst h0
    simp [iSup_of_empty']

/-- `reducedSeminorm C` is dominated by the enveloping (full) C⋆-seminorm. -/
theorem reducedSeminorm_le_envelopingSeminorm (f : GroupoidConvolution C) :
    reducedSeminorm C f ≤ StarAlgebra.envelopingSeminorm (GroupoidConvolution C) f :=
  StarAlgebra.le_envelopingSeminorm (reducedSeminorm C) f

/-- `reducedSeminorm C` is dominated by Renault's `I`-norm. -/
theorem reducedSeminorm_le_iNorm (f : GroupoidConvolution C) :
    reducedSeminorm C f ≤ f.iNorm :=
  GroupoidConvolution.cstarSeminorm_le_iNorm (reducedSeminorm C) f

/-- **Pointwise lower bound**: `‖f a‖ ≤ ‖f‖_r` for every arrow `a : Quiver.Total C`. -/
theorem norm_apply_le_reducedSeminorm (f : GroupoidConvolution C) (a : Quiver.Total C) :
    ‖f a‖ ≤ reducedSeminorm C f := by
  calc
    ‖f a‖ = ‖leftRegularRep a.left f (basisVec (unitArrow a.left)) ⟨a, rfl⟩‖ := by
      rw [leftRegularRep_unitArrow_apply]
    _ ≤ ‖leftRegularRep a.left f (basisVec (unitArrow a.left))‖ :=
      lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) _ _
    _ ≤ ‖leftRegularRep a.left f‖ * ‖basisVec (unitArrow a.left)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖leftRegularRep a.left f‖ := by rw [norm_basisVec, mul_one]
    _ ≤ reducedSeminorm C f := norm_leftRegularRep_le_reducedSeminorm a.left f

/-- The uniform norm is bounded by the reduced C⋆-norm: `‖f‖_∞ ≤ ‖f‖_r`. -/
theorem norm_toZeroAtInfty_le_reducedSeminorm (f : GroupoidConvolution C) :
    ‖f.toZeroAtInfty‖ ≤ reducedSeminorm C f := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le
      (((reducedSeminorm C).norm_toCompletion f).symm ▸ norm_nonneg _)]
  exact norm_apply_le_reducedSeminorm f

/-- `reducedSeminorm C` is a genuine norm on `GroupoidConvolution C`: `‖f‖_r = 0 ↔ f = 0`. -/
@[simp] theorem reducedSeminorm_eq_zero_iff {f : GroupoidConvolution C} :
    reducedSeminorm C f = 0 ↔ f = 0 :=
  ⟨fun h ↦ GroupoidConvolution.ext fun a ↦
    norm_eq_zero.mp (le_antisymm (h ▸ norm_apply_le_reducedSeminorm f a) (norm_nonneg _)),
   fun h ↦ by rw [h, map_zero]⟩

end ReducedCStar

end GroupoidReducedCStar

/-- The reduced groupoid C⋆-algebra `C*_r(G)` of a locally compact Hausdorff étale topological
groupoid `G = Quiver.Total C`, defined as the completion of `GroupoidConvolution C` under
`GroupoidReducedCStar.reducedSeminorm C`. -/
abbrev GroupoidReducedCStar (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] : Type _ :=
  (GroupoidReducedCStar.reducedSeminorm C).Completion

namespace GroupoidReducedCStar

private theorem continuous_eval_zeroAtInfty {C : Type*} [TopologicalSpace C] (x : C) :
    Continuous fun h : C₀(C, ℂ) ↦ h x :=
  Metric.continuous_iff.mpr fun h ε hε ↦ ⟨ε, hε, fun g hg ↦ by
    rw [dist_eq_norm] at hg ⊢
    exact ((g - h).toBCF.norm_coe_le_norm x).trans_lt hg⟩

section ReducedAPI
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

variable (C) in
/-- Canonical non-unital ⋆-homomorphism `GroupoidConvolution C →⋆ₙₐ[ℂ] GroupoidReducedCStar C`. -/
noncomputable def toReducedCStar : GroupoidConvolution C →⋆ₙₐ[ℂ] GroupoidReducedCStar C :=
  (reducedSeminorm C).toCompletion

/-- Definitional unfolding of `toReducedCStar`. -/
theorem toReducedCStar_def : toReducedCStar C = (reducedSeminorm C).toCompletion := rfl

/-- The norm on `GroupoidReducedCStar C` pulls back to `reducedSeminorm C`. -/
@[simp, grind =] theorem norm_toReducedCStar (f : GroupoidConvolution C) :
    ‖toReducedCStar C f‖ = reducedSeminorm C f :=
  (reducedSeminorm C).norm_toCompletion f

/-- The image of `GroupoidConvolution C` is dense in `GroupoidReducedCStar C`. -/
theorem denseRange_toReducedCStar : DenseRange (toReducedCStar C) :=
  (reducedSeminorm C).denseRange_toCompletion

/-- Non-unital ⋆-homomorphisms out of `GroupoidReducedCStar C` are determined on
`GroupoidConvolution C`. -/
@[ext] theorem hom_ext {B : Type*} [NonUnitalCStarAlgebra B]
    {Φ Ψ : GroupoidReducedCStar C →⋆ₙₐ[ℂ] B}
    (h : Φ.comp (toReducedCStar C) = Ψ.comp (toReducedCStar C)) : Φ = Ψ :=
  CStarSeminorm.starAlgHom_ext h

/-- The canonical map `toReducedCStar C : C_c(G) →⋆ₙₐ[ℂ] C*_r(G)` is injective. -/
theorem toReducedCStar_injective : Function.Injective (toReducedCStar C) :=
  (reducedSeminorm C).toCompletion_injective_iff.mpr fun _ h ↦ reducedSeminorm_eq_zero_iff.mp h

/-- The canonical extension of `leftRegularRep x` to `GroupoidReducedCStar C`. -/
noncomputable def leftRegularRepReduced (x : C) :
    GroupoidReducedCStar C →⋆ₙₐ[ℂ] (SourceFiberL2 C x →L[ℂ] SourceFiberL2 C x) :=
  (reducedSeminorm C).liftNonUnital (leftRegularRep x) (norm_leftRegularRep_le_reducedSeminorm x)

@[simp, grind =] theorem leftRegularRepReduced_toReducedCStar (x : C) (f : GroupoidConvolution C) :
    leftRegularRepReduced x (toReducedCStar C f) = leftRegularRep x f :=
  (reducedSeminorm C).liftNonUnital_toCompletion (leftRegularRep x)
    (norm_leftRegularRep_le_reducedSeminorm x) f

theorem norm_leftRegularRepReduced_le (x : C) (a : GroupoidReducedCStar C) :
    ‖leftRegularRepReduced x a‖ ≤ ‖a‖ :=
  StarAlgebra.norm_starHom_le_norm (leftRegularRepReduced x) a

theorem continuous_leftRegularRepReduced (x : C) : Continuous (leftRegularRepReduced x) :=
  StarAlgebra.continuous_starHom (leftRegularRepReduced x)

/-- The reduced C⋆-norm equals `⨆ x : C, ‖leftRegularRepReduced x a‖` on all of
`GroupoidReducedCStar C`. -/
theorem norm_eq_iSup_leftRegularRepReduced (a : GroupoidReducedCStar C) :
    ‖a‖ = ⨆ x : C, ‖leftRegularRepReduced x a‖ := by
  refine le_antisymm ?_ (Real.iSup_le (fun x ↦ norm_leftRegularRepReduced_le x a) (norm_nonneg a))
  refine (denseRange_toReducedCStar (C := C)).induction_on a ?_ fun f ↦ ?_
  · rw [← closure_subset_iff_isClosed]
    intro b hb
    rw [Metric.mem_closure_iff] at hb
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨f, hf, hdist⟩ := hb (ε / 2) (half_pos hε)
    have hbd_b : BddAbove (Set.range fun x : C ↦ ‖leftRegularRepReduced x b‖) :=
      ⟨‖b‖, by rintro _ ⟨x, rfl⟩; exact norm_leftRegularRepReduced_le x b⟩
    have hfb : ‖f - b‖ < ε / 2 := by
      rw [dist_eq_norm, norm_sub_rev] at hdist; exact hdist
    have hf_le : ‖f‖ ≤ (⨆ x : C, ‖leftRegularRepReduced x b‖) + ε / 2 := by
      refine le_trans hf ?_
      refine Real.iSup_le (fun x ↦ ?_) (add_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
        (half_pos hε).le)
      calc
        ‖leftRegularRepReduced x f‖
            ≤ ‖leftRegularRepReduced x b‖ + ‖leftRegularRepReduced x (f - b)‖ := by
          simpa only [map_sub] using norm_le_norm_add_norm_sub' (leftRegularRepReduced x f)
            (leftRegularRepReduced x b)
        _ ≤ (⨆ y : C, ‖leftRegularRepReduced y b‖) + ‖f - b‖ :=
          add_le_add (le_ciSup hbd_b x) (norm_leftRegularRepReduced_le x (f - b))
        _ ≤ (⨆ y : C, ‖leftRegularRepReduced y b‖) + ε / 2 := by linarith
    have hbf : ‖b‖ ≤ ‖f‖ + ε / 2 := by
      have h1 := norm_sub_norm_le b f
      rw [norm_sub_rev] at h1; linarith
    linarith
  · rw [norm_toReducedCStar, reducedSeminorm_apply]
    exact le_of_eq (iSup_congr fun x ↦ by rw [leftRegularRepReduced_toReducedCStar])

/-- Right-translation unitaries intertwine `leftRegularRepReduced` on all of
`GroupoidReducedCStar C`. -/
theorem rightTranslationUnitary_intertwines_reduced (γ : Quiver.Total C)
    (a : GroupoidReducedCStar C) (ξ : SourceFiberL2 C γ.right) :
    rightTranslationUnitary γ (leftRegularRepReduced γ.right a ξ) =
      leftRegularRepReduced γ.left a (rightTranslationUnitary γ ξ) :=
  (denseRange_toReducedCStar (C := C)).induction_on a
    (isClosed_eq
      ((rightTranslationUnitary γ).continuous.comp
        ((ContinuousLinearMap.apply ℂ (SourceFiberL2 C γ.right) ξ).continuous.comp
          (continuous_leftRegularRepReduced γ.right)))
      ((ContinuousLinearMap.apply ℂ (SourceFiberL2 C γ.left)
          (rightTranslationUnitary γ ξ)).continuous.comp
        (continuous_leftRegularRepReduced γ.left)))
    fun f ↦ by
      simp only [leftRegularRepReduced_toReducedCStar]
      exact rightTranslationUnitary_intertwines γ f ξ

variable (C) in
/-- Canonical quotient non-unital ⋆-algebra homomorphism
`GroupoidFullCStar C →⋆ₙₐ[ℂ] GroupoidReducedCStar C` induced by the universal property of
`GroupoidFullCStar C`. -/
noncomputable def fullToReduced : GroupoidFullCStar C →⋆ₙₐ[ℂ] GroupoidReducedCStar C :=
  GroupoidFullCStar.fullCStarLiftEquiv.symm (toReducedCStar C)

/-- Definitional unfolding of `fullToReduced`. -/
theorem fullToReduced_def :
    fullToReduced C = GroupoidFullCStar.fullCStarLiftEquiv.symm (toReducedCStar C) := rfl

@[simp, grind =] theorem fullToReduced_toFullCStar (f : GroupoidConvolution C) :
    fullToReduced C (GroupoidFullCStar.toFullCStar C f) = toReducedCStar C f :=
  GroupoidFullCStar.fullCStarLiftEquiv_symm_apply (toReducedCStar C) f

@[simp] theorem fullToReduced_comp_toFullCStar :
    (fullToReduced C).comp (GroupoidFullCStar.toFullCStar C) = toReducedCStar C :=
  GroupoidFullCStar.fullCStarLiftEquiv_symm_comp (toReducedCStar C)

/-- The canonical quotient homomorphism `fullToReduced C : C*(G) →⋆ₙₐ[ℂ] C*_r(G)` is surjective. -/
theorem fullToReduced_surjective : Function.Surjective (fullToReduced C) :=
  NonUnitalStarAlgHom.surjective_of_denseRange <|
    Dense.mono (by
      rintro _ ⟨f, rfl⟩
      exact ⟨GroupoidFullCStar.toFullCStar C f, fullToReduced_toFullCStar f⟩)
      (denseRange_toReducedCStar (C := C))

variable (C) in
/-- Canonical diagonal non-unital ⋆-algebra homomorphism `C₀(C, ℂ) →⋆ₙₐ[ℂ] GroupoidReducedCStar C`
extending `toReducedCStar C ∘ diagConvHom C` from `C_c(C, ℂ)` to `C₀(C, ℂ)`. -/
noncomputable def diagReducedHom : C₀(C, ℂ) →⋆ₙₐ[ℂ] GroupoidReducedCStar C :=
  GroupoidFullCStar.extendDiagHom (toReducedCStar C)

/-- Definitional unfolding of `diagReducedHom`. -/
theorem diagReducedHom_def :
    diagReducedHom C = GroupoidFullCStar.extendDiagHom (toReducedCStar C) := rfl

@[simp, grind =] theorem diagReducedHom_toZeroAtInfty (h : C_c(C, ℂ)) :
    diagReducedHom C h.toZeroAtInfty = toReducedCStar C (GroupoidConvolution.diagConvHom C h) :=
  GroupoidFullCStar.extendDiagHom_toZeroAtInfty (toReducedCStar C) h

/-- `fullToReduced C` intertwines `diagFullHom C` with `diagReducedHom C`. -/
@[simp, grind =] theorem fullToReduced_diagFullHom (h : C₀(C, ℂ)) :
    fullToReduced C (GroupoidFullCStar.diagFullHom C h) = diagReducedHom C h := by
  have hcomp : (fullToReduced C).comp (GroupoidFullCStar.diagFullHom C) = diagReducedHom C := by
    rw [GroupoidFullCStar.comp_diagFullHom, fullToReduced_comp_toFullCStar, diagReducedHom_def]
  exact DFunLike.congr_fun hcomp h

/-- Action of `leftRegularRepReduced x (diagReducedHom C h)` on the unit basis vector: scalar
multiplication by `h x`. -/
@[simp] theorem leftRegularRepReduced_diagReducedHom_unitArrow (x : C) (h : C₀(C, ℂ)) :
    leftRegularRepReduced x (diagReducedHom C h) (basisVec (unitArrow x)) =
      h x • basisVec (unitArrow x) := by
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := C) (E := ℂ)).induction_on
    h (isClosed_eq
      ((ContinuousLinearMap.apply ℂ (SourceFiberL2 C x) (basisVec (unitArrow x))).continuous.comp
        ((continuous_leftRegularRepReduced x).comp
          (GroupoidFullCStar.continuous_extendDiagHom (toReducedCStar C))))
      ((continuous_eval_zeroAtInfty x).smul continuous_const)) fun g ↦ ?_
  change leftRegularRepReduced x (diagReducedHom C g.toZeroAtInfty) (basisVec (unitArrow x)) =
    g x • basisVec (unitArrow x)
  rw [diagReducedHom_toZeroAtInfty, leftRegularRepReduced_toReducedCStar,
    leftRegularRep_diagConvHom_basisVec]; rfl

/-- The diagonal embedding `diagReducedHom C : C₀(C, ℂ) →⋆ₙₐ[ℂ] C*_r(G)` preserves norms. -/
@[simp] theorem norm_diagReducedHom (h : C₀(C, ℂ)) : ‖diagReducedHom C h‖ = ‖h‖ := by
  refine le_antisymm (GroupoidFullCStar.norm_extendDiagHom_le (toReducedCStar C) h) ?_
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg _)]
  intro x
  calc
    ‖h x‖ = ‖h x • basisVec (unitArrow x)‖ := by rw [norm_smul, norm_basisVec, mul_one]
    _ = ‖leftRegularRepReduced x (diagReducedHom C h) (basisVec (unitArrow x))‖ := by
      rw [leftRegularRepReduced_diagReducedHom_unitArrow]
    _ ≤ ‖leftRegularRepReduced x (diagReducedHom C h)‖ * ‖basisVec (unitArrow x)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖leftRegularRepReduced x (diagReducedHom C h)‖ := by rw [norm_basisVec, mul_one]
    _ ≤ ‖diagReducedHom C h‖ := norm_leftRegularRepReduced_le x _

/-- The diagonal embedding `diagReducedHom C : C₀(C, ℂ) →⋆ₙₐ[ℂ] C*_r(G)` is an isometry. -/
theorem isometry_diagReducedHom : Isometry (diagReducedHom C) :=
  AddMonoidHomClass.isometry_of_norm (diagReducedHom C) norm_diagReducedHom

end ReducedAPI

end GroupoidReducedCStar

namespace GroupoidFullCStar

section FullInjectivityAndDiagonalIsometry
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

/-- The canonical map `toFullCStar C : C_c(G) →⋆ₙₐ[ℂ] C*(G)` is injective. -/
theorem toFullCStar_injective : Function.Injective (toFullCStar C) :=
  Function.Injective.of_comp (f := GroupoidReducedCStar.fullToReduced C) <| by
    have hcomp : (GroupoidReducedCStar.fullToReduced C) ∘ (toFullCStar C) =
        GroupoidReducedCStar.toReducedCStar C :=
      funext GroupoidReducedCStar.fullToReduced_toFullCStar
    rw [hcomp]; exact GroupoidReducedCStar.toReducedCStar_injective

/-- The diagonal embedding `diagFullHom C : C₀(C, ℂ) →⋆ₙₐ[ℂ] C*(G)` preserves norms. -/
@[simp] theorem norm_diagFullHom (h : C₀(C, ℂ)) : ‖diagFullHom C h‖ = ‖h‖ :=
  le_antisymm (norm_diagFullHom_le h) <| by
    calc
      ‖h‖ = ‖GroupoidReducedCStar.diagReducedHom C h‖ :=
        (GroupoidReducedCStar.norm_diagReducedHom h).symm
      _ = ‖GroupoidReducedCStar.fullToReduced C (diagFullHom C h)‖ := by
        rw [GroupoidReducedCStar.fullToReduced_diagFullHom]
      _ ≤ ‖diagFullHom C h‖ :=
        StarAlgebra.norm_starHom_le_norm (GroupoidReducedCStar.fullToReduced C) _

/-- The diagonal embedding `diagFullHom C : C₀(C, ℂ) →⋆ₙₐ[ℂ] C*(G)` is an isometry. -/
theorem isometry_diagFullHom : Isometry (diagFullHom C) :=
  AddMonoidHomClass.isometry_of_norm (diagFullHom C) norm_diagFullHom

end FullInjectivityAndDiagonalIsometry

end GroupoidFullCStar

/-! ### Renault's faithful conditional expectation `E : C*_r(G) →L[ℂ] C₀(C, ℂ)` -/

namespace GroupoidReducedCStar

section ConditionalExpectation
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

omit [LocallyCompactSpace (Quiver.Total C)] in
/-- Restriction of a convolution function `f : GroupoidConvolution C` to the unit space
`C₀(C, ℂ)`. -/
noncomputable def restrictToUnits (f : GroupoidConvolution C) : C₀(C, ℂ) :=
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have hK : IsCompact (Quiver.Total.left '' tsupport (f : Quiver.Total C → ℂ)) :=
    f.hasCompactSupport.image IsTopologicalGroupoid.continuous_source
  CompactlySupportedContinuousMap.toZeroAtInfty
    ⟨⟨fun x ↦ f ⟨x, x, 𝟙 x⟩, f.continuous.comp IsTopologicalGroupoid.continuous_unit⟩,
      hK.of_isClosed_subset isClosed_closure
        (closure_minimal (fun x hx ↦ ⟨⟨x, x, 𝟙 x⟩, subset_tsupport _ hx, rfl⟩) hK.isClosed)⟩

omit [LocallyCompactSpace (Quiver.Total C)] in
@[simp, grind =] theorem restrictToUnits_apply (f : GroupoidConvolution C) (x : C) :
    restrictToUnits f x = f ⟨x, x, 𝟙 x⟩ := rfl

private theorem norm_restrictToUnits_le (f : GroupoidConvolution C) :
    ‖restrictToUnits f‖ ≤ ‖toReducedCStar C f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg _), norm_toReducedCStar]
  intro x
  exact norm_apply_le_reducedSeminorm f ⟨x, x, 𝟙 x⟩

/-- Underlying linear map of `toReducedCStar C` used to define `conditionalExpectation C`. -/
noncomputable def toReducedCStarLinearMap :
    GroupoidConvolution C →ₗ[ℂ] GroupoidReducedCStar C where
  toFun := toReducedCStar C
  map_add' := map_add (toReducedCStar C)
  map_smul' c f := by simp only [map_smul, RingHom.id_apply]

variable (C) in
/-- **Renault's canonical conditional expectation** `E : GroupoidReducedCStar C →L[ℂ] C₀(C, ℂ)`,
extending restriction to the unit space `f ↦ (x ↦ f ⟨x, x, 𝟙 x⟩)` continuously from `C_c(G)` to
`C*_r(G)`. -/
noncomputable def conditionalExpectation : GroupoidReducedCStar C →L[ℂ] C₀(C, ℂ) :=
  LinearMap.extendOfNorm
    ({ toFun := restrictToUnits
       map_add' := fun _ _ ↦ by ext x; rfl
       map_smul' := fun _ _ ↦ by ext x; rfl } : GroupoidConvolution C →ₗ[ℂ] C₀(C, ℂ))
    (toReducedCStarLinearMap (C := C))

/-- On `GroupoidConvolution C`, `conditionalExpectation C` evaluates at unit arrows. -/
@[simp, grind =] theorem conditionalExpectation_toReducedCStar (f : GroupoidConvolution C) (x : C) :
    conditionalExpectation C (toReducedCStar C f) x = f ⟨x, x, 𝟙 x⟩ := by
  have hdense : DenseRange (toReducedCStarLinearMap (C := C)) := denseRange_toReducedCStar
  have heq : conditionalExpectation C (toReducedCStar C f) = restrictToUnits f :=
    LinearMap.extendOfNorm_eq hdense
      ⟨1, fun g ↦ by
        change ‖restrictToUnits g‖ ≤ 1 * ‖toReducedCStar C g‖
        rw [one_mul]; exact norm_restrictToUnits_le g⟩ f
  rw [heq]; rfl

/-- `conditionalExpectation C` is contractive: `‖E a‖ ≤ ‖a‖`. -/
theorem norm_conditionalExpectation_le (a : GroupoidReducedCStar C) :
    ‖conditionalExpectation C a‖ ≤ ‖a‖ :=
  (LinearMap.norm_extendOfNorm_apply_le
    (show DenseRange (toReducedCStarLinearMap (C := C)) from denseRange_toReducedCStar) 1
    (fun g ↦ by
      change ‖restrictToUnits g‖ ≤ 1 * ‖toReducedCStar C g‖
      rw [one_mul]; exact norm_restrictToUnits_le g) a).trans_eq (one_mul ‖a‖)

/-- Vector-state formula: `E(a)(x) = ⟪δ_{𝟙 x}, λ_x(a) δ_{𝟙 x}⟫_ℂ` for all `a ∈ C*_r(G)` and
`x : C`. -/
theorem conditionalExpectation_apply_eq_inner (a : GroupoidReducedCStar C) (x : C) :
    conditionalExpectation C a x =
      ⟪basisVec (unitArrow x), leftRegularRepReduced x a (basisVec (unitArrow x))⟫_ℂ :=
  (denseRange_toReducedCStar (C := C)).induction_on a
    (isClosed_eq
      ((continuous_eval_zeroAtInfty x).comp (conditionalExpectation C).continuous)
      ((continuous_const.inner
        ((ContinuousLinearMap.apply ℂ (SourceFiberL2 C x) (basisVec (unitArrow x))).continuous.comp
          (continuous_leftRegularRepReduced x)))))
    fun f ↦ by
      rw [conditionalExpectation_toReducedCStar, leftRegularRepReduced_toReducedCStar,
        inner_basisVec_left]
      simp [unitArrow]

/-- `conditionalExpectation C` is a projection onto the diagonal subalgebra `C₀(C, ℂ)`:
`E (diagReducedHom C h) = h`. -/
@[simp, grind =] theorem conditionalExpectation_diagReducedHom (h : C₀(C, ℂ)) :
    conditionalExpectation C (diagReducedHom C h) = h := by
  ext x
  rw [conditionalExpectation_apply_eq_inner, leftRegularRepReduced_diagReducedHom_unitArrow,
    inner_smul_right, inner_self_eq_norm_sq_to_K, norm_basisVec]
  simp only [map_one, one_pow, mul_one]

/-- Left `C₀(C, ℂ)`-module property: `E (diagReducedHom C h * a) = h * E a`. -/
theorem conditionalExpectation_mul_diagReducedHom_left (h : C₀(C, ℂ))
    (a : GroupoidReducedCStar C) :
    conditionalExpectation C (diagReducedHom C h * a) = h * conditionalExpectation C a := by
  have hdense := denseRange_toReducedCStar (C := C)
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := C) (E := ℂ)).induction_on
    h (isClosed_eq
      ((conditionalExpectation C).continuous.comp
        ((GroupoidFullCStar.continuous_extendDiagHom (toReducedCStar C)).mul continuous_const))
      (continuous_id.mul continuous_const)) fun g ↦ ?_
  refine hdense.induction_on a
    (isClosed_eq ((conditionalExpectation C).continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul (conditionalExpectation C).continuous)) fun f ↦ ?_
  ext x
  change conditionalExpectation C (diagReducedHom C g.toZeroAtInfty * toReducedCStar C f) x =
    g x * conditionalExpectation C (toReducedCStar C f) x
  rw [diagReducedHom_toZeroAtInfty, ← map_mul, conditionalExpectation_toReducedCStar,
    conditionalExpectation_toReducedCStar, GroupoidConvolution.diagConvHom_mul_apply]

/-- Right `C₀(C, ℂ)`-module property: `E (a * diagReducedHom C h) = E a * h`. -/
theorem conditionalExpectation_mul_diagReducedHom_right (a : GroupoidReducedCStar C)
    (h : C₀(C, ℂ)) :
    conditionalExpectation C (a * diagReducedHom C h) = conditionalExpectation C a * h := by
  have hdense := denseRange_toReducedCStar (C := C)
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := C) (E := ℂ)).induction_on
    h (isClosed_eq
      ((conditionalExpectation C).continuous.comp
        (continuous_const.mul (GroupoidFullCStar.continuous_extendDiagHom (toReducedCStar C))))
      (continuous_const.mul continuous_id)) fun g ↦ ?_
  refine hdense.induction_on a
    (isClosed_eq ((conditionalExpectation C).continuous.comp (continuous_id.mul continuous_const))
      ((conditionalExpectation C).continuous.mul continuous_const)) fun f ↦ ?_
  ext x
  change conditionalExpectation C (toReducedCStar C f * diagReducedHom C g.toZeroAtInfty) x =
    conditionalExpectation C (toReducedCStar C f) x * g x
  rw [diagReducedHom_toZeroAtInfty, ← map_mul, conditionalExpectation_toReducedCStar,
    conditionalExpectation_toReducedCStar, GroupoidConvolution.mul_diagConvHom_apply]

/-- Positivity formula: `E(a⋆ a)(x) = ‖λ_x(a) δ_{𝟙 x}‖²` for every `a ∈ C*_r(G)` and `x : C`. -/
theorem conditionalExpectation_star_mul_self_apply (a : GroupoidReducedCStar C) (x : C) :
    conditionalExpectation C (star a * a) x =
      ((‖leftRegularRepReduced x a (basisVec (unitArrow x))‖ ^ 2 : ℝ) : ℂ) := by
  rw [conditionalExpectation_apply_eq_inner, map_mul (leftRegularRepReduced x),
    StarHomClass.map_star (leftRegularRepReduced x), ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- **Faithfulness of Renault's conditional expectation**: `E (star a * a) = 0` implies `a = 0`. -/
theorem conditionalExpectation_faithful {a : GroupoidReducedCStar C}
    (h : conditionalExpectation C (star a * a) = 0) : a = 0 := by
  have hunit : ∀ y : C, leftRegularRepReduced y a (basisVec (unitArrow y)) = 0 := fun y ↦ by
    have hy : conditionalExpectation C (star a * a) y = 0 := by rw [h]; rfl
    rw [conditionalExpectation_star_mul_self_apply] at hy
    have hsq : ‖leftRegularRepReduced y a (basisVec (unitArrow y))‖ ^ 2 = 0 :=
      Complex.ofReal_eq_zero.mp hy
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hrep : ∀ x : C, leftRegularRepReduced x a = 0 := fun x ↦ clm_ext_basisVec fun α ↦ by
    rcases α with ⟨γ, hγ⟩; subst hγ
    have hinter := rightTranslationUnitary_intertwines_reduced γ a (basisVec (unitArrow γ.right))
    rw [rightTranslationUnitary_unitArrow, hunit γ.right, map_zero] at hinter
    exact hinter.symm
  have hnorm : ‖a‖ = 0 := by
    rw [norm_eq_iSup_leftRegularRepReduced]
    simp [hrep]
  exact norm_eq_zero.mp hnorm

end ConditionalExpectation

/-! ### Concrete non-vacuity witness on `Discrete Bool` -/

section Witness

/-- Concrete non-vacuity witness on `Discrete Bool`: the image of `discreteBoolTrueIndicator` in
`GroupoidReducedCStar (Discrete Bool)` is a norm-`1` self-adjoint projection with
`E(p)(true) = 1` and `E(p)(false) = 0`, showing nontriviality of
`GroupoidReducedCStar (Discrete Bool)`. -/
theorem discreteBool_reducedCStar_witness :
    let _ := (UnitGroupoid.arrowHomeomorph Bool).isEmbedding.t2Space
    let _ := (UnitGroupoid.arrowHomeomorph Bool).symm.compactSpace
    let p := toReducedCStar (Discrete Bool) GroupoidConvolution.discreteBoolTrueIndicator
    star p = p ∧ p * p = p ∧ ‖p‖ = 1 ∧
      conditionalExpectation (Discrete Bool) p (Discrete.mk true) = 1 ∧
      conditionalExpectation (Discrete Bool) p (Discrete.mk false) = 0 ∧
      Nontrivial (GroupoidReducedCStar (Discrete Bool)) := by
  let _ := (UnitGroupoid.arrowHomeomorph Bool).isEmbedding.t2Space
  let _ := (UnitGroupoid.arrowHomeomorph Bool).symm.compactSpace
  obtain ⟨_, hstar, hidem, hiNorm⟩ := GroupoidConvolution.discreteBool_convolution_witness
  let p := toReducedCStar (Discrete Bool) GroupoidConvolution.discreteBoolTrueIndicator
  have h1 : GroupoidConvolution.discreteBoolTrueIndicator
      ⟨Discrete.mk true, Discrete.mk true, 𝟙 _⟩ = 1 := by
    change (if true then (1 : ℂ) else 0) = 1; simp
  have h0 : GroupoidConvolution.discreteBoolTrueIndicator
      ⟨Discrete.mk false, Discrete.mk false, 𝟙 _⟩ = 0 := by
    change (if false then (1 : ℂ) else 0) = 0; simp
  have hnorm : ‖p‖ = 1 := le_antisymm
    (by rw [norm_toReducedCStar]; exact (reducedSeminorm_le_iNorm _).trans_eq hiNorm)
    (by
      rw [norm_toReducedCStar]
      have hle := norm_apply_le_reducedSeminorm GroupoidConvolution.discreteBoolTrueIndicator
        ⟨Discrete.mk true, Discrete.mk true, 𝟙 _⟩
      rwa [h1, norm_one] at hle)
  refine ⟨by rw [← StarHomClass.map_star, hstar], by rw [← map_mul, hidem], hnorm,
    by rw [conditionalExpectation_toReducedCStar]; exact h1,
    by rw [conditionalExpectation_toReducedCStar]; exact h0,
    ⟨⟨p, 0, fun h0' ↦ by simp [h0'] at hnorm⟩⟩⟩

end Witness

end GroupoidReducedCStar

end CStarAlgebra
