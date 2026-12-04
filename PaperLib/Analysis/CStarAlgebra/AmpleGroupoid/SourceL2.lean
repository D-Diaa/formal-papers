/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.AmpleGroupoid.SteinbergAlgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Source-Fiber Hilbert Spaces and Bisection Partial Isometries

For a topological groupoid `C` (and in particular a Hausdorff étale or ample groupoid), we define
the source-fiber complex Hilbert spaces `ℓ²(G_x)` (`AmpleGroupoid.SourceL2`), their canonical
orthonormal basis vectors `δ_γ` (`AmpleGroupoid.sourceBasis`), the partial isometries on `ℓ²(G_x)`
associated to compact open bisections (`AmpleGroupoid.bisectionOp`), and the canonical unitary
intertwiners `U_γ : ℓ²(G_{r(γ)}) ≃ₗᵢ[ℂ] ℓ²(G_{s(γ)})` induced by right translation
(`AmpleGroupoid.rightTranslateUnitary`).

## Main definitions

* `AmpleGroupoid.SourceL2`: the complex Hilbert space `ℓ²(G_x)` of square-summable functions on
  the source fiber `G_x`, wrapped as a dedicated structure over `lp (fun _ : SourceFiber C x ↦ ℂ) 2`
  with canonical `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`, and `FunLike`
  instances together with the linear isometry equivalence `AmpleGroupoid.SourceL2.toLpEquiv`.
* `AmpleGroupoid.sourceBasis`: the canonical orthonormal basis vector `δ_γ ∈ ℓ²(G_x)`.
* `AmpleGroupoid.bisectionOp`: the contractive partial isometry on `ℓ²(G_x)` acting by left
  convolution by the indicator function of a compact open bisection `U`.
* `AmpleGroupoid.rightTranslateUnitary`: the canonical unitary intertwiner
  `U_γ : ℓ²(G_{r(γ)}) ≃ₗᵢ[ℂ] ℓ²(G_{s(γ)})` induced by right translation by `γ`.

## Main results

* `AmpleGroupoid.clm_ext_sourceBasis`: bounded operators on `ℓ²(G_x)` are uniquely determined by
  their matrix coefficients on `sourceBasis`.
* `AmpleGroupoid.bisectionOp_mul` and `AmpleGroupoid.bisectionOp_star`: `U ↦ bisectionOp x U` is a
  `*-representation` of the inverse semigroup `CompactOpenBisection C` on `ℓ²(G_x)`.
* `AmpleGroupoid.rightTranslateUnitary_unit`: `U_γ(δ_{1_{r(γ)}}) = δ_γ`.

## References

* J. Renault, *A Groupoid Approach to C*-Algebras*, Springer LNM 793 (1980).
* A. L. T. Paterson, *Groupoids, Inverse Semigroups, and their Operator Algebras*, Birkhäuser
  (1999).
* A. Sims, *Hausdorff étale groupoids and their C*-algebras*, CRM Barcelona (2020).
-/

public section

open CategoryTheory
open scoped InnerProductSpace ENNReal NNReal

namespace AmpleGroupoid

universe u v

/-! ### Source-fiber Hilbert spaces and canonical basis -/

section SourceL2

variable (C : Type u) [Category.{v} C]

/-- The complex Hilbert space `ℓ²(G_x)` of square-summable functions on the source fiber `G_x`. -/
structure SourceL2 (x : C) where
  /-- The underlying `ℓ²` function in `lp (fun _ : SourceFiber C x ↦ ℂ) 2`. -/
  toLp : lp (fun _ : SourceFiber C x ↦ ℂ) 2

namespace SourceL2

variable {C}

noncomputable instance instFunLike (x : C) : FunLike (SourceL2 C x) (SourceFiber C x) ℂ where
  coe ξ := ξ.toLp
  coe_injective ξ η h := by
    cases ξ; cases η; congr 1; exact lp.ext h

@[ext]
theorem ext {x : C} {ξ η : SourceL2 C x} (h : ∀ γ : SourceFiber C x, ξ γ = η γ) : ξ = η :=
  DFunLike.ext ξ η h

theorem toLp_injective {x : C} : Function.Injective (toLp (C := C) (x := x)) := fun ξ η h ↦ by
  cases ξ; cases η; congr

noncomputable instance instNormedAddCommGroup (x : C) : NormedAddCommGroup (SourceL2 C x) where
  zero := ⟨0⟩
  add ξ η := ⟨ξ.toLp + η.toLp⟩
  neg ξ := ⟨-ξ.toLp⟩
  sub ξ η := ⟨ξ.toLp - η.toLp⟩
  nsmul n ξ := ⟨n • ξ.toLp⟩
  zsmul n ξ := ⟨n • ξ.toLp⟩
  add_assoc _ _ _ := toLp_injective (add_assoc _ _ _)
  zero_add _ := toLp_injective (zero_add _)
  add_zero _ := toLp_injective (add_zero _)
  nsmul_zero _ := toLp_injective (zero_nsmul _)
  nsmul_succ _ _ := toLp_injective (succ_nsmul _ _)
  zsmul_zero' _ := toLp_injective (zero_zsmul _)
  zsmul_succ' _ _ := toLp_injective (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := toLp_injective (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := toLp_injective (neg_add_cancel _)
  sub_eq_add_neg _ _ := toLp_injective (sub_eq_add_neg _ _)
  add_comm _ _ := toLp_injective (add_comm _ _)
  norm ξ := ‖ξ.toLp‖
  dist ξ η := dist ξ.toLp η.toLp
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  edist_dist _ _ := edist_dist _ _
  eq_of_dist_eq_zero h := toLp_injective (eq_of_dist_eq_zero h)
  dist_eq _ _ := dist_eq_norm_neg_add _ _

noncomputable instance instInnerProductSpace (x : C) : InnerProductSpace ℂ (SourceL2 C x) where
  smul c ξ := ⟨c • ξ.toLp⟩
  one_smul _ := toLp_injective (one_smul ℂ _)
  mul_smul _ _ _ := toLp_injective (mul_smul _ _ _)
  smul_zero _ := toLp_injective (smul_zero _)
  smul_add _ _ _ := toLp_injective (smul_add _ _ _)
  add_smul _ _ _ := toLp_injective (add_smul _ _ _)
  zero_smul _ := toLp_injective (zero_smul ℂ _)
  norm_smul_le c ξ := norm_smul_le c ξ.toLp
  inner ξ η := ⟪ξ.toLp, η.toLp⟫_ℂ
  norm_sq_eq_re_inner ξ := norm_sq_eq_re_inner (𝕜 := ℂ) ξ.toLp
  conj_inner_symm ξ η := inner_conj_symm ξ.toLp η.toLp
  add_left ξ₁ ξ₂ η := inner_add_left ξ₁.toLp ξ₂.toLp η.toLp
  smul_left ξ η c := inner_smul_left ξ.toLp η.toLp c

/-- The canonical linear isometry equivalence
`SourceL2 C x ≃ₗᵢ[ℂ] lp (fun _ : SourceFiber C x ↦ ℂ) 2`. -/
noncomputable def toLpEquiv (x : C) :
    SourceL2 C x ≃ₗᵢ[ℂ] lp (fun _ : SourceFiber C x ↦ ℂ) 2 where
  toFun := toLp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace (x : C) : CompleteSpace (SourceL2 C x) :=
  (toLpEquiv x).toIsometryEquiv.completeSpace_iff.mpr inferInstance

@[simp]
theorem toLp_zero {x : C} : (0 : SourceL2 C x).toLp = 0 := by rfl

@[simp]
theorem toLp_add {x : C} (ξ η : SourceL2 C x) : (ξ + η).toLp = ξ.toLp + η.toLp := by rfl

@[simp]
theorem toLp_sub {x : C} (ξ η : SourceL2 C x) : (ξ - η).toLp = ξ.toLp - η.toLp := by rfl

@[simp]
theorem toLp_smul {x : C} (c : ℂ) (ξ : SourceL2 C x) : (c • ξ).toLp = c • ξ.toLp := by rfl

@[simp]
theorem norm_toLp {x : C} (ξ : SourceL2 C x) : ‖ξ.toLp‖ = ‖ξ‖ := by rfl

@[simp]
theorem inner_toLp {x : C} (ξ η : SourceL2 C x) : ⟪ξ.toLp, η.toLp⟫_ℂ = ⟪ξ, η⟫_ℂ := by rfl

@[simp]
theorem coe_mk {x : C} (f : lp (fun _ : SourceFiber C x ↦ ℂ) 2) (γ : SourceFiber C x) :
    (mk f) γ = f γ := by rfl

@[simp]
theorem zero_apply {x : C} (γ : SourceFiber C x) : (0 : SourceL2 C x) γ = 0 := by rfl

@[simp]
theorem add_apply {x : C} (ξ η : SourceL2 C x) (γ : SourceFiber C x) :
    (ξ + η) γ = ξ γ + η γ := by rfl

@[simp]
theorem sub_apply {x : C} (ξ η : SourceL2 C x) (γ : SourceFiber C x) :
    (ξ - η) γ = ξ γ - η γ := by rfl

@[simp]
theorem smul_apply {x : C} (c : ℂ) (ξ : SourceL2 C x) (γ : SourceFiber C x) :
    (c • ξ) γ = c * ξ γ := by rfl

/-- Construct an element of `SourceL2 C x` from a square-summable function on `SourceFiber C x`. -/
noncomputable def ofMemℓp {x : C} (f : SourceFiber C x → ℂ) (hf : Memℓp f 2) : SourceL2 C x :=
  ⟨⟨f, hf⟩⟩

@[simp]
theorem ofMemℓp_apply {x : C} (f : SourceFiber C x → ℂ) (hf : Memℓp f 2) (γ : SourceFiber C x) :
    ofMemℓp f hf γ = f γ := by rfl

theorem inner_eq_tsum {x : C} (ξ η : SourceL2 C x) :
    ⟪ξ, η⟫_ℂ = ∑' γ : SourceFiber C x, ⟪ξ γ, η γ⟫_ℂ :=
  lp.inner_eq_tsum (𝕜 := ℂ) (G := fun _ : SourceFiber C x ↦ ℂ) ξ.toLp η.toLp

theorem summable_inner {x : C} (ξ η : SourceL2 C x) :
    Summable fun γ : SourceFiber C x ↦ ⟪ξ γ, η γ⟫_ℂ :=
  lp.summable_inner (𝕜 := ℂ) (G := fun _ : SourceFiber C x ↦ ℂ) ξ.toLp η.toLp

theorem summable_norm_sq {x : C} (ξ : SourceL2 C x) :
    Summable fun γ : SourceFiber C x ↦ ‖ξ γ‖ ^ 2 := by
  refine (Complex.reCLM.summable (summable_inner ξ ξ)).congr fun γ ↦ ?_
  rw [inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem norm_sq_eq_tsum {x : C} (ξ : SourceL2 C x) :
    ‖ξ‖ ^ 2 = ∑' γ : SourceFiber C x, ‖ξ γ‖ ^ 2 := by
  have hre := congrArg Complex.re (inner_eq_tsum ξ ξ)
  rw [inner_self_eq_norm_sq_to_K, Complex.re_tsum (summable_inner ξ ξ)] at hre
  have hre' : ‖ξ‖ ^ 2 = ∑' γ : SourceFiber C x, (⟪ξ γ, ξ γ⟫_ℂ).re := by
    simpa [← Complex.ofReal_pow] using hre
  refine hre'.trans (tsum_congr fun γ ↦ ?_)
  rw [inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

end SourceL2

variable {C}

/-- The canonical orthonormal basis vector `δ_γ ∈ ℓ²(G_x)` supported at `γ ∈ G_x`. -/
noncomputable def sourceBasis (x : C) (γ : SourceFiber C x) : SourceL2 C x := by
  classical exact ⟨lp.single 2 γ (1 : ℂ)⟩

theorem sourceBasis_apply (x : C) (γ β : SourceFiber C x) [Decidable (β = γ)] :
    sourceBasis x γ β = if β = γ then (1 : ℂ) else 0 := by
  classical
  change (lp.single (E := fun _ : SourceFiber C x ↦ ℂ) 2 γ (1 : ℂ)) β = _
  rw [lp.single_apply]
  by_cases hβ : β = γ
  · subst hβ; simp
  · simp [hβ]

@[simp, grind =]
theorem sourceBasis_apply_self (x : C) (γ : SourceFiber C x) : sourceBasis x γ γ = 1 := by
  classical simp [sourceBasis_apply]

@[simp]
theorem sourceBasis_apply_ne (x : C) {γ β : SourceFiber C x} (h : β ≠ γ) :
    sourceBasis x γ β = 0 := by
  classical simp [sourceBasis_apply, h]

@[simp]
theorem norm_sourceBasis (x : C) (γ : SourceFiber C x) : ‖sourceBasis x γ‖ = 1 := by
  classical
  change ‖lp.single (E := fun _ : SourceFiber C x ↦ ℂ) 2 γ (1 : ℂ)‖ = 1
  rw [lp.norm_single (hp := by norm_num)]
  simp

@[simp]
theorem inner_sourceBasis_left (x : C) (γ : SourceFiber C x) (ξ : SourceL2 C x) :
    ⟪sourceBasis x γ, ξ⟫_ℂ = ξ γ := by
  classical
  have h := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : SourceFiber C x ↦ ℂ) γ (1 : ℂ) ξ.toLp
  change ⟪lp.single (E := fun _ : SourceFiber C x ↦ ℂ) 2 γ (1 : ℂ), ξ.toLp⟫_ℂ = ξ.toLp γ
  rw [h, RCLike.inner_apply]
  simp

@[simp]
theorem inner_sourceBasis_right (x : C) (γ : SourceFiber C x) (ξ : SourceL2 C x) :
    ⟪ξ, sourceBasis x γ⟫_ℂ = star (ξ γ) := by
  classical
  have h := lp.inner_single_right (𝕜 := ℂ) (G := fun _ : SourceFiber C x ↦ ℂ) γ (1 : ℂ) ξ.toLp
  change ⟪ξ.toLp, lp.single (E := fun _ : SourceFiber C x ↦ ℂ) 2 γ (1 : ℂ)⟫_ℂ = star (ξ.toLp γ)
  rw [h, RCLike.inner_apply]
  simp

theorem inner_sourceBasis_self (x : C) (γ : SourceFiber C x) :
    ⟪sourceBasis x γ, sourceBasis x γ⟫_ℂ = 1 := by
  rw [inner_sourceBasis_left, sourceBasis_apply_self]

theorem sourceL2_ext_inner {x : C} {ξ η : SourceL2 C x}
    (h : ∀ γ : SourceFiber C x, ⟪sourceBasis x γ, ξ⟫_ℂ = ⟪sourceBasis x γ, η⟫_ℂ) :
    ξ = η := by
  ext γ; simpa only [inner_sourceBasis_left] using h γ

theorem clm_ext_sourceBasis {x : C} {S T : SourceL2 C x →L[ℂ] SourceL2 C x}
    (h : ∀ γ β : SourceFiber C x,
      ⟪sourceBasis x γ, S (sourceBasis x β)⟫_ℂ = ⟪sourceBasis x γ, T (sourceBasis x β)⟫_ℂ) :
    S = T := by
  suffices hD : S - T = 0 from sub_eq_zero.mp hD
  set D := S - T
  have hD_adj : ∀ γ : SourceFiber C x, D.adjoint (sourceBasis x γ) = 0 := by
    intro γ
    ext β
    rw [← inner_sourceBasis_left, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    simp only [D, sub_apply, inner_sub_right, h γ β, sub_self, map_zero, SourceL2.zero_apply]
  ext ξ γ
  rw [← inner_sourceBasis_left, ← ContinuousLinearMap.adjoint_inner_left, hD_adj γ]
  simp

theorem clm_eq_zero_of_apply_sourceBasis {x : C} {T : SourceL2 C x →L[ℂ] SourceL2 C x}
    (h : ∀ β : SourceFiber C x, T (sourceBasis x β) = 0) : T = 0 :=
  clm_ext_sourceBasis fun γ β ↦ by simp [h β]

end SourceL2

/-! ### Partial isometries of compact open bisections -/

section BisectionOp

variable {C : Type u} [Category.{v} C] [IsGroupoid C] [TopologicalSpace (Quiver.Total C)]

private lemma bisection_unique_source {U : CompactOpenBisection C} {x : C}
    {γ β₁ β₂ : SourceFiber C x}
    (h₁ : mulArrow γ.1 (invArrow β₁.1) (γ.2.trans β₁.2.symm) ∈ U)
    (h₂ : mulArrow γ.1 (invArrow β₂.1) (γ.2.trans β₂.2.symm) ∈ U) : β₁ = β₂ := by
  have heq := U.injOn_target h₁ h₂ (by simp [mulArrow_right])
  exact Subtype.ext (invArrow_injective
    (mulArrow_cancel_left (γ.2.trans β₁.2.symm) (γ.2.trans β₂.2.symm) heq))

private lemma bisection_unique_target {U : CompactOpenBisection C} {x : C}
    {γ₁ γ₂ β : SourceFiber C x}
    (h₁ : mulArrow γ₁.1 (invArrow β.1) (γ₁.2.trans β.2.symm) ∈ U)
    (h₂ : mulArrow γ₂.1 (invArrow β.1) (γ₂.2.trans β.2.symm) ∈ U) : γ₁ = γ₂ := by
  have heq := U.injOn_source h₁ h₂ (by simp [mulArrow_left])
  exact Subtype.ext (mulArrow_cancel_right (γ₁.2.trans β.2.symm) (γ₂.2.trans β.2.symm) heq)

private noncomputable def bisectionCoord [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) (ξ : SourceL2 C x) (γ : SourceFiber C x) : ℂ :=
  ∑ᶠ β : SourceFiber C x,
    SteinbergAlgebra.indicator ℂ U (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β

private lemma bisectionCoord_eq_of_mem [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) (ξ : SourceL2 C x) {γ β : SourceFiber C x}
    (h : mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm) ∈ U) :
    bisectionCoord x U ξ γ = ξ β := by
  unfold bisectionCoord
  rw [finsum_eq_single _ β]
  · simp [SteinbergAlgebra.indicator_apply_of_mem ℂ h]
  · intro β' hβ'
    have hnot : mulArrow γ.1 (invArrow β'.1) (γ.2.trans β'.2.symm) ∉ U := fun hmem ↦
      hβ' (bisection_unique_source hmem h)
    simp [SteinbergAlgebra.indicator_apply_of_notMem ℂ hnot]

private lemma bisectionCoord_eq_zero [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) (ξ : SourceL2 C x) {γ : SourceFiber C x}
    (h : ∀ β : SourceFiber C x, mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm) ∉ U) :
    bisectionCoord x U ξ γ = 0 := by
  unfold bisectionCoord
  refine finsum_eq_zero_of_forall_eq_zero fun β ↦ ?_
  simp [SteinbergAlgebra.indicator_apply_of_notMem ℂ (h β)]

private lemma bisectionCoord_memℓp [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) (ξ : SourceL2 C x) :
    Memℓp (bisectionCoord x U ξ) 2 ∧
      ∑' γ : SourceFiber C x, ‖bisectionCoord x U ξ γ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  classical
  let P (γ : SourceFiber C x) : Prop :=
    ∃ β : SourceFiber C x, mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm) ∈ U
  have hsum_bound : ∀ s : Finset (SourceFiber C x),
      ∑ γ ∈ s, ‖bisectionCoord x U ξ γ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    intro s
    let sP := s.filter P
    have hfilt : ∑ γ ∈ s, ‖bisectionCoord x U ξ γ‖ ^ 2 =
        ∑ γ ∈ sP, ‖bisectionCoord x U ξ γ‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun γ hγs hγnot ↦ ?_
      have hnotP : ¬ P γ := fun hP ↦ hγnot (Finset.mem_filter.mpr ⟨hγs, hP⟩)
      simp [bisectionCoord_eq_zero x U ξ fun β hmem ↦ hnotP ⟨β, hmem⟩]
    rw [hfilt]
    let φ : SourceFiber C x → SourceFiber C x := fun γ ↦ if h : P γ then h.choose else γ
    have hφ_inj : Set.InjOn φ (sP : Set (SourceFiber C x)) := by
      intro γ₁ h₁ γ₂ h₂ heq
      have hP₁ : P γ₁ := (Finset.mem_filter.mp h₁).2
      have hP₂ : P γ₂ := (Finset.mem_filter.mp h₂).2
      have hchoose : hP₁.choose = hP₂.choose := by simpa [φ, hP₁, hP₂] using heq
      have hmem₂ := hP₂.choose_spec
      rw [← hchoose] at hmem₂
      exact bisection_unique_target hP₁.choose_spec hmem₂
    have hterm : ∀ γ ∈ sP, ‖bisectionCoord x U ξ γ‖ ^ 2 = ‖ξ (φ γ)‖ ^ 2 := by
      intro γ hγ
      have hP : P γ := (Finset.mem_filter.mp hγ).2
      have hφ : φ γ = hP.choose := by simp [φ, hP]
      rw [hφ, bisectionCoord_eq_of_mem x U ξ hP.choose_spec]
    have himg : ∑ γ ∈ sP, ‖ξ (φ γ)‖ ^ 2 = ∑ β ∈ sP.image φ, ‖ξ β‖ ^ 2 :=
      (Finset.sum_image (f := fun β : SourceFiber C x ↦ ‖ξ β‖ ^ 2)
        (fun a ha b hb h ↦ hφ_inj ha hb h)).symm
    rw [Finset.sum_congr rfl hterm, himg, SourceL2.norm_sq_eq_tsum]
    exact (SourceL2.summable_norm_sq ξ).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
  have hsummable : Summable (fun γ : SourceFiber C x ↦ ‖bisectionCoord x U ξ γ‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_bound
  refine ⟨?_, hsummable.tsum_le_of_sum_le hsum_bound⟩
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsummable

/-- The partial isometry on `ℓ²(G_x)` corresponding to left convolution by the indicator function
`1_U` of a compact open bisection `U`. -/
noncomputable def bisectionOp [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) : SourceL2 C x →L[ℂ] SourceL2 C x :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ SourceL2.ofMemℓp (bisectionCoord x U ξ) (bisectionCoord_memℓp x U ξ).1
      map_add' := fun ξ η ↦ by
        ext γ
        simp only [SourceL2.ofMemℓp_apply, SourceL2.add_apply]
        by_cases hP : ∃ β : SourceFiber C x,
            mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm) ∈ U
        · rcases hP with ⟨β, hβ⟩
          rw [bisectionCoord_eq_of_mem x U (ξ + η) hβ, bisectionCoord_eq_of_mem x U ξ hβ,
            bisectionCoord_eq_of_mem x U η hβ, SourceL2.add_apply]
        · push Not at hP
          rw [bisectionCoord_eq_zero x U (ξ + η) hP, bisectionCoord_eq_zero x U ξ hP,
            bisectionCoord_eq_zero x U η hP, add_zero]
      map_smul' := fun c ξ ↦ by
        ext γ
        simp only [SourceL2.ofMemℓp_apply, RingHom.id_apply, SourceL2.smul_apply]
        by_cases hP : ∃ β : SourceFiber C x,
            mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm) ∈ U
        · rcases hP with ⟨β, hβ⟩
          rw [bisectionCoord_eq_of_mem x U (c • ξ) hβ, bisectionCoord_eq_of_mem x U ξ hβ,
            SourceL2.smul_apply]
        · push Not at hP
          rw [bisectionCoord_eq_zero x U (c • ξ) hP, bisectionCoord_eq_zero x U ξ hP, mul_zero] }
    1
    (fun ξ ↦ by
      rw [one_mul]
      set v := SourceL2.ofMemℓp (bisectionCoord x U ξ) (bisectionCoord_memℓp x U ξ).1
      change ‖v‖ ≤ ‖ξ‖
      have hsq : ‖v‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [SourceL2.norm_sq_eq_tsum]
        simpa only [v, SourceL2.ofMemℓp_apply] using (bisectionCoord_memℓp x U ξ).2
      nlinarith [norm_nonneg ξ, norm_nonneg v])

theorem bisectionOp_apply_coord [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) (ξ : SourceL2 C x) (γ : SourceFiber C x) :
    bisectionOp x U ξ γ =
      ∑ᶠ β : SourceFiber C x,
        SteinbergAlgebra.indicator ℂ U (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β :=
  by rfl

theorem norm_bisectionOp_le [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) : ‖bisectionOp x U‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem inner_bisectionOp_sourceBasis [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) (γ β : SourceFiber C x) :
    ⟪sourceBasis x γ, bisectionOp x U (sourceBasis x β)⟫_ℂ =
      SteinbergAlgebra.indicator ℂ U (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) := by
  rw [inner_sourceBasis_left, bisectionOp_apply_coord, finsum_eq_single _ β]
  · simp
  · intro β' hβ'; simp [sourceBasis_apply_ne x hβ']

variable [TopologicalSpace C]

theorem bisectionOp_mul [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (U V : CompactOpenBisection C) :
    bisectionOp x U * bisectionOp x V = bisectionOp x (U * V) := by
  refine clm_ext_sourceBasis fun γ β ↦ ?_
  rw [inner_bisectionOp_sourceBasis, ← SteinbergAlgebra.indicator_mul_indicator,
    SteinbergAlgebra.mul_apply]
  have hLHS : ⟪sourceBasis x γ, (bisectionOp x U * bisectionOp x V) (sourceBasis x β)⟫_ℂ =
      (bisectionOp x U (bisectionOp x V (sourceBasis x β))) γ := by
    rw [inner_sourceBasis_left]; rfl
  rw [hLHS, bisectionOp_apply_coord]
  let e : SourceFiber C x ≃
      SourceFiber C (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)).left :=
    { toFun := fun η ↦ ⟨mulArrow η.1 (invArrow β.1) (η.2.trans β.2.symm), by simp [mulArrow_left]⟩
      invFun := fun δ ↦ ⟨mulArrow δ.1 β.1 (by simpa [mulArrow_left] using δ.2), β.2⟩
      left_inv := fun η ↦ Subtype.ext (by
        have h := mulArrow_mul_invArrow η.1 (invArrow β.1) (η.2.trans β.2.symm)
        have h1 := mulArrow_congr (rfl : mulArrow η.1 (invArrow β.1) (η.2.trans β.2.symm) = _)
          (invArrow_invArrow β.1) (by simp [mulArrow_left]) (by simp [mulArrow_left])
        exact h1.symm.trans h)
      right_inv := fun δ ↦ Subtype.ext (mulArrow_mul_invArrow δ.1 β.1
        (by simpa [mulArrow_left] using δ.2)) }
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun η ↦ ?_
  have h1 : mulArrow (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))
      (invArrow (e η).1) (e η).2.symm =
      mulArrow γ.1 (invArrow η.1) (γ.2.trans η.2.symm) := by
    have hinv : invArrow (e η).1 = mulArrow β.1 (invArrow η.1) (β.2.trans η.2.symm) := by
      change invArrow (mulArrow η.1 (invArrow β.1) (η.2.trans β.2.symm)) = _
      rw [invArrow_mulArrow]
      exact mulArrow_congr (invArrow_invArrow β.1) rfl _ _
    have hcancel : mulArrow (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) β.1
        (by simp [mulArrow_left]) = γ.1 :=
      (mulArrow_congr rfl (invArrow_invArrow β.1) _ _).symm.trans
        (mulArrow_mul_invArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))
    calc
      mulArrow (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))
          (invArrow (e η).1) (e η).2.symm
          = mulArrow (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))
              (mulArrow β.1 (invArrow η.1) (β.2.trans η.2.symm))
              (by simp [mulArrow_left, mulArrow_right]) :=
        mulArrow_congr rfl hinv _ _
      _ = mulArrow (mulArrow (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) β.1
            (by simp [mulArrow_left])) (invArrow η.1)
            (by rw [hcancel, γ.2, invArrow_right, η.2]) :=
        (mulArrow_assoc _ _ _ _ _).symm
      _ = mulArrow γ.1 (invArrow η.1) (γ.2.trans η.2.symm) :=
        mulArrow_congr hcancel rfl _ _
  have h2 : bisectionOp x V (sourceBasis x β) η = SteinbergAlgebra.indicator ℂ V (e η).1 := by
    rw [← inner_sourceBasis_left, inner_bisectionOp_sourceBasis]; rfl
  rw [h1, h2]

theorem bisectionOp_star [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) :
    star (bisectionOp x U) = bisectionOp x (star U) := by
  refine clm_ext_sourceBasis fun γ β ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_bisectionOp_sourceBasis, inner_bisectionOp_sourceBasis,
    ← SteinbergAlgebra.star_indicator, SteinbergAlgebra.star_apply]
  have hinv : invArrow (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) =
      mulArrow β.1 (invArrow γ.1) (β.2.trans γ.2.symm) := by
    rw [invArrow_mulArrow]; exact mulArrow_congr (invArrow_invArrow β.1) rfl _ _
  rw [hinv]; rfl

end BisectionOp

/-! ### Right-translation unitary intertwiners -/

section RightTranslation

variable {C : Type u} [Category.{v} C] [IsGroupoid C]

private lemma rightTranslate_memℓp (γ : Quiver.Total C) (ξ : SourceL2 C γ.right) :
    Memℓp (fun β : SourceFiber C γ.left ↦ ξ ((rightTranslateEquiv γ).symm β)) 2 ∧
      ∑' β : SourceFiber C γ.left, ‖ξ ((rightTranslateEquiv γ).symm β)‖ ^ 2 = ‖ξ‖ ^ 2 := by
  have hsum : Summable (fun β : SourceFiber C γ.left ↦
      ‖ξ ((rightTranslateEquiv γ).symm β)‖ ^ 2) :=
    (SourceL2.summable_norm_sq ξ).comp_injective (rightTranslateEquiv γ).symm.injective
  refine ⟨?_, ?_⟩
  · rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  · rw [SourceL2.norm_sq_eq_tsum]
    exact (rightTranslateEquiv γ).symm.tsum_eq (fun η ↦ ‖ξ η‖ ^ 2)

/-- The canonical unitary equivalence `U_γ : ℓ²(G_{r(γ)}) ≃ₗᵢ[ℂ] ℓ²(G_{s(γ)})` induced by right
translation `η ↦ η γ` on source fibers. -/
noncomputable def rightTranslateUnitary (γ : Quiver.Total C) :
    SourceL2 C γ.right ≃ₗᵢ[ℂ] SourceL2 C γ.left where
  toFun ξ := SourceL2.ofMemℓp (fun β ↦ ξ ((rightTranslateEquiv γ).symm β))
    (rightTranslate_memℓp γ ξ).1
  invFun η := SourceL2.ofMemℓp (fun α ↦ η (rightTranslateEquiv γ α)) (by
    have hsum : Summable (fun α : SourceFiber C γ.right ↦
        ‖η (rightTranslateEquiv γ α)‖ ^ 2) :=
      (SourceL2.summable_norm_sq η).comp_injective (rightTranslateEquiv γ).injective
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)
  left_inv _ := by ext α; simp
  right_inv _ := by ext β; simp
  map_add' _ _ := by ext β; simp
  map_smul' _ _ := by ext β; simp
  norm_map' ξ := by
    set v := SourceL2.ofMemℓp (fun β ↦ ξ ((rightTranslateEquiv γ).symm β))
      (rightTranslate_memℓp γ ξ).1
    change ‖v‖ = ‖ξ‖
    have hsq : ‖v‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [SourceL2.norm_sq_eq_tsum]
      simpa only [v, SourceL2.ofMemℓp_apply] using (rightTranslate_memℓp γ ξ).2
    nlinarith [norm_nonneg ξ, norm_nonneg v]

@[simp]
theorem rightTranslateUnitary_apply_coord (γ : Quiver.Total C) (ξ : SourceL2 C γ.right)
    (β : SourceFiber C γ.left) :
    rightTranslateUnitary γ ξ β = ξ ((rightTranslateEquiv γ).symm β) := by rfl

@[simp]
theorem rightTranslateUnitary_sourceBasis (γ : Quiver.Total C) (η : SourceFiber C γ.right) :
    rightTranslateUnitary γ (sourceBasis γ.right η) =
      sourceBasis γ.left (rightTranslateEquiv γ η) := by
  classical
  ext β
  rw [rightTranslateUnitary_apply_coord, sourceBasis_apply, sourceBasis_apply]
  by_cases h : β = rightTranslateEquiv γ η
  · subst h; simp
  · have h' : (rightTranslateEquiv γ).symm β ≠ η := fun heq ↦
      h (by simpa using congrArg (rightTranslateEquiv γ) heq)
    simp [h, h']

theorem rightTranslateUnitary_unit {x : C} (γ : SourceFiber C x) :
    rightTranslateUnitary γ.1 (sourceBasis γ.1.right (SourceFiber.unit γ.1.right)) =
      sourceBasis γ.1.left ⟨γ.1, rfl⟩ := by
  rw [rightTranslateUnitary_sourceBasis]
  congr 1
  refine Subtype.ext ?_
  rw [rightTranslateEquiv_apply]
  exact (mulArrow_congr (SourceFiber.unit_val _) rfl _ _).trans (unitArrow_mulArrow γ.1)

end RightTranslation

end AmpleGroupoid
