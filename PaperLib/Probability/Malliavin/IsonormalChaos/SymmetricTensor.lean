module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Sym.Basic

/-!
# Symmetric Hilbert Tensor Powers and Multi-Index Hilbert Basis

This module constructs the completed `q`-th Hilbert tensor power
`ProbabilityTheory.HilbertTensorPow` and its closed symmetric subspace
`ProbabilityTheory.SymHilbertTensorPow` for an arbitrary real inner product space `H` (without
finite-dimensionality or separability hypotheses), together with the polarization identity and the
orthonormal symmetric multi-index Hilbert basis induced by any Hilbert basis of `H`.

1. **Pre-Hilbert tensor power**: `ProbabilityTheory.TensorPowPre` wraps
   `PiTensorProduct ℝ (fun _ : Fin q ↦ H)` to avoid instance collisions with Mathlib's projective
   seminorm, equipped with `AddCommGroup`, `Module ℝ`, `InnerProductSpace.Core ℝ`,
   `NormedAddCommGroup`, and `InnerProductSpace ℝ` via reduction to finite-dimensional spans.
2. **Completed Hilbert tensor power and permutations**: `ProbabilityTheory.HilbertTensorPow` is
   `UniformSpace.Completion (TensorPowPre H q)`, with pure and diagonal tensors
   `ProbabilityTheory.hilbertTensorPure`, `ProbabilityTheory.hilbertTensorDiag`, telescoping
   multilinear norm bounds, permutation equivalences `ProbabilityTheory.hilbertTensorPerm`, and
   the self-adjoint idempotent symmetrizer `ProbabilityTheory.symmetrizeTensorPow`.
3. **Symmetric Hilbert tensor power, polarization, and basis**:
   `ProbabilityTheory.symHilbertTensorSubmodule` and `ProbabilityTheory.SymHilbertTensorPow`,
   symmetric pure and diagonal tensors `ProbabilityTheory.symTensorPure` and
   `ProbabilityTheory.symTensorDiag`, the polarization identity
   `ProbabilityTheory.symTensorPure_eq_sum_diag`, density of diagonal spans, the orthonormal
   symmetric multi-index basis `ProbabilityTheory.symHilbertBasis`, and concrete finite- and
   infinite-dimensional separation witnesses.

## Main declarations

* `ProbabilityTheory.TensorPowPre`, `ProbabilityTheory.tensorPowPreEquiv`,
  `ProbabilityTheory.tensorPowPrePure`, `ProbabilityTheory.HilbertTensorPow`,
  `ProbabilityTheory.hilbertTensorPure`, `ProbabilityTheory.hilbertTensorPureMultilinear`,
  `ProbabilityTheory.hilbertTensorDiag`, `ProbabilityTheory.inner_hilbertTensorPure`,
  `ProbabilityTheory.norm_hilbertTensorPure`, `ProbabilityTheory.norm_hilbertTensorPure_sub_le`,
  `ProbabilityTheory.hilbertTensorPow_hom_ext`, `ProbabilityTheory.hilbertTensorPow_ext_inner`,
  `ProbabilityTheory.dense_span_hilbertTensorPure`.
* `ProbabilityTheory.hilbertTensorPerm`, `ProbabilityTheory.hilbertTensorPerm_pure`,
  `ProbabilityTheory.hilbertTensorPerm_refl`, `ProbabilityTheory.hilbertTensorPerm_trans`,
  `ProbabilityTheory.inner_hilbertTensorPerm_left`, `ProbabilityTheory.symmetrizeTensorPow`,
  `ProbabilityTheory.isSelfAdjoint_symmetrizeTensorPow`,
  `ProbabilityTheory.symmetrizeTensorPow_comp_symmetrizeTensorPow`,
  `ProbabilityTheory.symmetrizeTensorPow_perm`, `ProbabilityTheory.symmetrizeTensorPow_diag`.
* `ProbabilityTheory.symHilbertTensorSubmodule`,
  `ProbabilityTheory.isClosed_symHilbertTensorSubmodule`,
  `ProbabilityTheory.SymHilbertTensorPow`, `ProbabilityTheory.symTensorPure`,
  `ProbabilityTheory.symTensorDiag`, `ProbabilityTheory.inner_symTensorPure_diag`,
  `ProbabilityTheory.norm_symTensorDiag`, `ProbabilityTheory.symTensorPure_comp_perm`,
  `ProbabilityTheory.symTensorPure_eq_sum_diag`, `ProbabilityTheory.dense_span_symTensorDiag`,
  `ProbabilityTheory.symHilbertTensor_ext_inner_diag`.
* `ProbabilityTheory.symHilbertBasis`, `ProbabilityTheory.symHilbertBasis_apply`,
  `ProbabilityTheory.inner_symHilbertBasis_diag`,
  `ProbabilityTheory.l2NatHilbertBasis`,
  `ProbabilityTheory.hilbertTensorPure_swap_ne_fin2`,
  `ProbabilityTheory.hilbertTensorPure_notMem_symHilbertTensorSubmodule_fin2`,
  `ProbabilityTheory.symHilbertTensorSubmodule_ne_top_fin2`,
  `ProbabilityTheory.symHilbertTensorSubmodule_ne_bot_fin2`,
  `ProbabilityTheory.inner_symHilbertBasis_diag_lp`,
  `ProbabilityTheory.not_finiteDimensional_symHilbertTensorPow_lp`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace TensorProduct

namespace ProbabilityTheory

/-! ### 1. Pre-Hilbert Tensor Power and Inner Product Core -/

section TensorPowPre

/-- Wrapper around `PiTensorProduct ℝ (fun _ : Fin q ↦ H)` carrying a canonical `L²`-type inner
product without colliding with projective/injective seminorms on `PiTensorProduct`. -/
@[ext]
structure TensorPowPre (H : Type*) [AddCommMonoid H] [Module ℝ H] (q : ℕ) : Type _ where
  /-- The underlying algebraic tensor in `PiTensorProduct ℝ (fun _ : Fin q ↦ H)`. -/
  toPiTensor : PiTensorProduct ℝ (fun _ : Fin q ↦ H)

section AlgebraicInstances

variable {H : Type*} [AddCommMonoid H] [Module ℝ H] {q : ℕ}

instance instAddCommMonoidTensorPowPre : AddCommMonoid (TensorPowPre H q) where
  add x y := ⟨x.toPiTensor + y.toPiTensor⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toPiTensor⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  add_comm x y := by ext; exact add_comm _ _

instance instModuleTensorPowPre : Module ℝ (TensorPowPre H q) where
  smul c x := ⟨c • x.toPiTensor⟩
  one_smul x := by ext; exact one_smul _ _
  mul_smul a b x := by ext; exact mul_smul a b _
  smul_zero a := by ext; exact smul_zero a
  smul_add a x y := by ext; exact smul_add a _ _
  add_smul a b x := by ext; exact add_smul a b _
  zero_smul x := by ext; exact zero_smul ℝ _

instance instAddCommGroupTensorPowPre : AddCommGroup (TensorPowPre H q) :=
  Module.addCommMonoidToAddCommGroup ℝ

variable (H q) in
/-- Canonical `ℝ`-linear equivalence
`TensorPowPre H q ≃ₗ[ℝ] PiTensorProduct ℝ (fun _ : Fin q ↦ H)`. -/
def tensorPowPreEquiv : TensorPowPre H q ≃ₗ[ℝ] PiTensorProduct ℝ (fun _ : Fin q ↦ H) where
  toFun := TensorPowPre.toPiTensor
  invFun := TensorPowPre.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tensorPowPreEquiv_apply (x : TensorPowPre H q) :
    tensorPowPreEquiv H q x = x.toPiTensor := rfl

@[simp]
lemma tensorPowPreEquiv_symm_apply (x : PiTensorProduct ℝ (fun _ : Fin q ↦ H)) :
    (tensorPowPreEquiv H q).symm x = ⟨x⟩ := rfl

/-- Pure tensor `⨂ₜ[ℝ] i, f i` in `TensorPowPre H q`. -/
def tensorPowPrePure (q : ℕ) (f : Fin q → H) : TensorPowPre H q :=
  ⟨PiTensorProduct.tprod ℝ f⟩

lemma tensorPowPrePure_def (q : ℕ) (f : Fin q → H) :
    tensorPowPrePure q f = ⟨PiTensorProduct.tprod ℝ f⟩ := rfl

@[simp]
lemma tensorPowPreEquiv_pure (q : ℕ) (f : Fin q → H) :
    tensorPowPreEquiv H q (tensorPowPrePure q f) = PiTensorProduct.tprod ℝ f := rfl

/-- Multilinear pure-tensor map `(Fin q → H) →ₘₗ[ℝ] TensorPowPre H q`. -/
def tensorPowPrePureMultilinear (q : ℕ) : (Fin q → H) →ₘₗ[ℝ] TensorPowPre H q :=
  (tensorPowPreEquiv H q).symm.toLinearMap.compMultilinearMap (PiTensorProduct.tprod ℝ)

@[simp]
lemma tensorPowPrePureMultilinear_apply (q : ℕ) (f : Fin q → H) :
    tensorPowPrePureMultilinear q f = tensorPowPrePure q f := rfl

/-- The pure tensors `tensorPowPrePure q f` span `TensorPowPre H q`. -/
lemma span_tensorPowPrePure_eq_top :
    Submodule.span ℝ (Set.range (tensorPowPrePure q : (Fin q → H) → TensorPowPre H q)) = ⊤ := by
  have htop : Submodule.map (tensorPowPreEquiv H q).symm.toLinearMap ⊤ = ⊤ :=
    Submodule.map_top _ |>.trans (LinearEquiv.range _)
  rw [← htop, ← PiTensorProduct.span_tprod_eq_top (R := ℝ), Submodule.map_span]
  congr 1; ext x; simp [tensorPowPrePure_def]

end AlgebraicInstances

section InnerProductCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {q : ℕ}

variable (H q) in
private def piTensorInnerBilin :
    PiTensorProduct ℝ (fun _ : Fin q ↦ H) →ₗ[ℝ]
      PiTensorProduct ℝ (fun _ : Fin q ↦ H) →ₗ[ℝ] ℝ :=
  (PiTensorProduct.map₂ (fun _ : Fin q ↦ innerₗ H)).compr₂
    (PiTensorProduct.lift (MultilinearMap.mkPiRing ℝ (Fin q) (1 : ℝ)))

private lemma piTensorInnerBilin_tprod (f g : Fin q → H) :
    piTensorInnerBilin H q (PiTensorProduct.tprod ℝ f) (PiTensorProduct.tprod ℝ g) =
      ∏ i : Fin q, inner ℝ (f i) (g i) := by
  simp [piTensorInnerBilin, PiTensorProduct.map₂_tprod_tprod]

private lemma piTensorInnerBilin_symm (x y : PiTensorProduct ℝ (fun _ : Fin q ↦ H)) :
    piTensorInnerBilin H q y x = piTensorInnerBilin H q x y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, piTensorInnerBilin_tprod]
      rw [mul_left_comm]
      congr 2; exact Finset.prod_congr rfl fun i _ ↦ real_inner_comm (f i) (g i)
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

private lemma piTensorInnerBilin_map_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ι : E →ₗᵢ[ℝ] H) (x y : PiTensorProduct ℝ (fun _ : Fin q ↦ E)) :
    piTensorInnerBilin H q (PiTensorProduct.map (fun _ : Fin q ↦ ι.toLinearMap) x)
        (PiTensorProduct.map (fun _ : Fin q ↦ ι.toLinearMap) y) = piTensorInnerBilin E q x y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, PiTensorProduct.map_tprod,
        piTensorInnerBilin_tprod]
      congr 2; exact Finset.prod_congr rfl fun i _ ↦ ι.inner_map_map (f i) (g i)
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

private lemma exists_finset_mapIncl_eq (x : PiTensorProduct ℝ (fun _ : Fin q ↦ H)) :
    ∃ (S : Finset H) (y : PiTensorProduct ℝ (fun _ : Fin q ↦ Submodule.span ℝ (S : Set H))),
      PiTensorProduct.mapIncl (fun _ : Fin q ↦ Submodule.span ℝ (S : Set H)) y = x := by
  classical
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    let S : Finset H := Finset.univ.image f
    refine ⟨S, r • PiTensorProduct.tprod ℝ (fun i ↦
      ⟨f i, Submodule.subset_span (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩), by simp⟩
  | add x₁ x₂ hx₁ hx₂ =>
    rcases hx₁ with ⟨S₁, y₁, hy₁⟩; rcases hx₂ with ⟨S₂, y₂, hy₂⟩
    let S := S₁ ∪ S₂
    have hs₁ : Submodule.span ℝ (S₁ : Set H) ≤ Submodule.span ℝ (S : Set H) :=
      Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
    have hs₂ : Submodule.span ℝ (S₂ : Set H) ≤ Submodule.span ℝ (S : Set H) :=
      Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)
    refine ⟨S, PiTensorProduct.map (fun _ ↦ Submodule.inclusion hs₁) y₁ +
      PiTensorProduct.map (fun _ ↦ Submodule.inclusion hs₂) y₂, ?_⟩
    rw [map_add, PiTensorProduct.mapIncl]
    have h₁ : PiTensorProduct.map (fun _ : Fin q ↦ (Submodule.span ℝ (S : Set H)).subtype)
        (PiTensorProduct.map (fun _ ↦ Submodule.inclusion hs₁) y₁) =
        PiTensorProduct.mapIncl (fun _ : Fin q ↦ Submodule.span ℝ (S₁ : Set H)) y₁ := by
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]; rfl
    have h₂ : PiTensorProduct.map (fun _ : Fin q ↦ (Submodule.span ℝ (S : Set H)).subtype)
        (PiTensorProduct.map (fun _ ↦ Submodule.inclusion hs₂) y₂) =
        PiTensorProduct.mapIncl (fun _ : Fin q ↦ Submodule.span ℝ (S₂ : Set H)) y₂ := by
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]; rfl
    rw [h₁, h₂, hy₁, hy₂]

private lemma piTensorInnerBilin_eq_sum_repr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (y : PiTensorProduct ℝ (fun _ : Fin q ↦ E)) :
    let e := stdOrthonormalBasis ℝ E
    let B := Basis.piTensorProduct (fun _ : Fin q ↦ e.toBasis)
    piTensorInnerBilin E q y y = ∑ p, B.repr y p ^ 2 := by
  classical
  intro e B
  conv_lhs => rw [← B.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have horth : ∀ p p' : Fin q → Fin (Module.finrank ℝ E),
      piTensorInnerBilin E q (B p) (B p') = if p = p' then 1 else 0 := fun p p' ↦ by
    have hBp : ∀ r, B r = PiTensorProduct.tprod ℝ (fun i ↦ e (r i)) := fun r ↦ by
      simp [B]
    rw [hBp p, hBp p', piTensorInnerBilin_tprod]
    by_cases hp : p = p'
    · subst hp; simp
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp
      rw [ite_eq_right hp]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [horth]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · simp [sq]
  · intro p' _ hp'; rw [ite_eq_right hp', mul_zero]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

private lemma piTensorInnerBilin_self_nonneg (x : PiTensorProduct ℝ (fun _ : Fin q ↦ H)) :
    0 ≤ piTensorInnerBilin H q x x := by
  obtain ⟨S, y, rfl⟩ := exists_finset_mapIncl_eq x
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (S : Set H)) :=
    FiniteDimensional.span_of_finite ℝ S.finite_toSet
  rw [PiTensorProduct.mapIncl, ← Submodule.subtypeₗᵢ_toLinearMap,
    piTensorInnerBilin_map_isometry (Submodule.span ℝ (S : Set H)).subtypeₗᵢ y y,
    piTensorInnerBilin_eq_sum_repr y]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma piTensorInnerBilin_definite (x : PiTensorProduct ℝ (fun _ : Fin q ↦ H))
    (hx : piTensorInnerBilin H q x x = 0) : x = 0 := by
  obtain ⟨S, y, rfl⟩ := exists_finset_mapIncl_eq x
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (S : Set H)) :=
    FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let e := stdOrthonormalBasis ℝ (Submodule.span ℝ (S : Set H))
  let B := Basis.piTensorProduct (fun _ : Fin q ↦ e.toBasis)
  rw [PiTensorProduct.mapIncl, ← Submodule.subtypeₗᵢ_toLinearMap,
    piTensorInnerBilin_map_isometry (Submodule.span ℝ (S : Set H)).subtypeₗᵢ y y,
    piTensorInnerBilin_eq_sum_repr y,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hx
  have hy0 : y = 0 := B.ext_elem fun p ↦ by simpa [B, e] using hx p (Finset.mem_univ p)
  rw [hy0, map_zero]

/-- `InnerProductSpace.Core ℝ` structure on `TensorPowPre H q` induced by
`⟨⨂ i, f i, ⨂ i, g i⟩ = ∏ i, ⟨f i, g i⟩`. -/
@[no_expose] instance instInnerProductSpaceCoreTensorPowPre :
    InnerProductSpace.Core ℝ (TensorPowPre H q) where
  inner x y := piTensorInnerBilin H q x.toPiTensor y.toPiTensor
  conj_inner_symm x y := by
    change piTensorInnerBilin H q y.toPiTensor x.toPiTensor =
      piTensorInnerBilin H q x.toPiTensor y.toPiTensor
    exact piTensorInnerBilin_symm x.toPiTensor y.toPiTensor
  re_inner_nonneg x := piTensorInnerBilin_self_nonneg x.toPiTensor
  add_left x y z := by
    change piTensorInnerBilin H q (x.toPiTensor + y.toPiTensor) z.toPiTensor = _
    rw [map_add, LinearMap.add_apply]
  smul_left x y r := by
    change piTensorInnerBilin H q (r • x.toPiTensor) y.toPiTensor = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
  definite x hx := by ext; exact piTensorInnerBilin_definite x.toPiTensor hx

/-- `NormedAddCommGroup` structure on `TensorPowPre H q` induced by its inner product core. -/
instance instNormedAddCommGroupTensorPowPre : NormedAddCommGroup (TensorPowPre H q) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- `InnerProductSpace ℝ` structure on `TensorPowPre H q` induced by its inner product core. -/
instance instInnerProductSpaceTensorPowPre : InnerProductSpace ℝ (TensorPowPre H q) :=
  InnerProductSpace.ofCore _

@[simp]
lemma inner_tensorPowPrePure (f g : Fin q → H) :
    inner ℝ (tensorPowPrePure q f) (tensorPowPrePure q g) = ∏ i : Fin q, inner ℝ (f i) (g i) :=
  piTensorInnerBilin_tprod f g

/-- Re-indexing `TensorPowPre H q` by `σ : Equiv.Perm (Fin q)` as a linear isometry equiv. -/
@[no_expose] def tensorPowPrePerm (σ : Equiv.Perm (Fin q)) :
    TensorPowPre H q ≃ₗᵢ[ℝ] TensorPowPre H q :=
  ((tensorPowPreEquiv H q).trans
    ((PiTensorProduct.reindex ℝ (fun _ : Fin q ↦ H) σ).trans
      (tensorPowPreEquiv H q).symm)).isometryOfInner fun x y ↦ by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    change piTensorInnerBilin H q (PiTensorProduct.reindex ℝ (fun _ : Fin q ↦ H) σ x)
        (PiTensorProduct.reindex ℝ (fun _ : Fin q ↦ H) σ y) = piTensorInnerBilin H q x y
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      induction y using PiTensorProduct.induction_on with
      | smul_tprod s g =>
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, PiTensorProduct.reindex_tprod,
          piTensorInnerBilin_tprod]
        congr 2; exact Equiv.prod_comp σ.symm (fun i ↦ inner ℝ (f i) (g i))
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add] at *; rw [hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply] at *; rw [hx₁, hx₂]

@[simp]
lemma tensorPowPrePerm_pure (σ : Equiv.Perm (Fin q)) (f : Fin q → H) :
    tensorPowPrePerm σ (tensorPowPrePure q f) = tensorPowPrePure q (fun i ↦ f (σ.symm i)) := by
  apply TensorPowPre.ext; exact PiTensorProduct.reindex_tprod σ f

end InnerProductCore
end TensorPowPre

/-! ### 2. Completed Hilbert Tensor Power, Pure Tensors, and Approximation -/

section HilbertTensorPow

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q : ℕ)

/-- The completed `q`-th **Hilbert tensor power** `UniformSpace.Completion (TensorPowPre H q)`
of a real inner product space `H`. -/
abbrev HilbertTensorPow : Type _ := UniformSpace.Completion (TensorPowPre H q)

variable {H q}

/-- The pure tensor `⨂ᵢ f i` embedded into `HilbertTensorPow H q`. -/
def hilbertTensorPure (q : ℕ) (f : Fin q → H) : HilbertTensorPow H q :=
  (tensorPowPrePure q f : HilbertTensorPow H q)

lemma hilbertTensorPure_def (q : ℕ) (f : Fin q → H) :
    hilbertTensorPure q f = (tensorPowPrePure q f : HilbertTensorPow H q) := rfl

/-- Multilinear pure-tensor map `(Fin q → H) →ₘₗ[ℝ] HilbertTensorPow H q`. -/
def hilbertTensorPureMultilinear (q : ℕ) : (Fin q → H) →ₘₗ[ℝ] HilbertTensorPow H q :=
  (UniformSpace.Completion.toComplL (S := ℝ) :
    TensorPowPre H q →L[ℝ] HilbertTensorPow H q).toLinearMap.compMultilinearMap
    (tensorPowPrePureMultilinear q)

@[simp]
lemma hilbertTensorPureMultilinear_apply (q : ℕ) (f : Fin q → H) :
    hilbertTensorPureMultilinear q f = hilbertTensorPure q f := rfl

/-- The diagonal pure tensor `h^{\otimes q} = hilbertTensorPure q (fun _ ↦ h)`. -/
def hilbertTensorDiag (q : ℕ) (h : H) : HilbertTensorPow H q :=
  hilbertTensorPure q (fun _ ↦ h)

lemma hilbertTensorDiag_def (q : ℕ) (h : H) :
    hilbertTensorDiag q h = hilbertTensorPure q (fun _ ↦ h) := rfl

/-- Inner product of two pure tensors in `HilbertTensorPow H q`. -/
@[simp, grind =]
theorem inner_hilbertTensorPure (f g : Fin q → H) :
    inner ℝ (hilbertTensorPure q f) (hilbertTensorPure q g) = ∏ i : Fin q, inner ℝ (f i) (g i) := by
  rw [hilbertTensorPure_def, hilbertTensorPure_def, UniformSpace.Completion.inner_coe,
    inner_tensorPowPrePure]

/-- Inner product of two diagonal tensors in `HilbertTensorPow H q`. -/
@[simp, grind =]
theorem inner_hilbertTensorDiag (h₁ h₂ : H) :
    inner ℝ (hilbertTensorDiag q h₁) (hilbertTensorDiag q h₂) = (inner ℝ h₁ h₂) ^ q := by
  rw [hilbertTensorDiag_def, hilbertTensorDiag_def, inner_hilbertTensorPure, Finset.prod_const,
    Finset.card_fin]

/-- Norm of a pure tensor: `‖hilbertTensorPure q f‖ = ∏ i, ‖f i‖`. -/
theorem norm_hilbertTensorPure (f : Fin q → H) :
    ‖hilbertTensorPure q f‖ = ∏ i : Fin q, ‖f i‖ := by
  have hsq : ‖hilbertTensorPure q f‖ ^ 2 = (∏ i : Fin q, ‖f i‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_hilbertTensorPure, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (f i)
  have hnonneg₁ : 0 ≤ ‖hilbertTensorPure q f‖ := norm_nonneg _
  have hnonneg₂ : 0 ≤ ∏ i : Fin q, ‖f i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  nlinarith

/-- Norm of a diagonal tensor: `‖hilbertTensorDiag q h‖ = ‖h‖ ^ q`. -/
theorem norm_hilbertTensorDiag (h : H) : ‖hilbertTensorDiag q h‖ = ‖h‖ ^ q := by
  rw [hilbertTensorDiag_def, norm_hilbertTensorPure, Finset.prod_const, Finset.card_fin]

/-- Pure tensor map bundled as a `ContinuousMultilinearMap`. -/
def hilbertTensorPureContinuousMultilinear (q : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ H) (HilbertTensorPow H q) :=
  (hilbertTensorPureMultilinear q).mkContinuous 1 fun f ↦ by
    rw [one_mul, hilbertTensorPureMultilinear_apply, norm_hilbertTensorPure]

@[simp]
lemma hilbertTensorPureContinuousMultilinear_apply (q : ℕ) (f : Fin q → H) :
    hilbertTensorPureContinuousMultilinear q f = hilbertTensorPure q f := rfl

/-- The pure-tensor map `hilbertTensorPure q` is continuous on `Fin q → H`. -/
@[fun_prop]
theorem continuous_hilbertTensorPure (q : ℕ) :
    Continuous (hilbertTensorPure q : (Fin q → H) → HilbertTensorPow H q) :=
  (hilbertTensorPureContinuousMultilinear q).cont

/-- The diagonal tensor map `hilbertTensorDiag q : H → HilbertTensorPow H q` is continuous. -/
@[fun_prop]
theorem continuous_hilbertTensorDiag (q : ℕ) :
    Continuous (hilbertTensorDiag q : H → HilbertTensorPow H q) := by
  change Continuous fun h : H ↦ hilbertTensorPure q (fun _ ↦ h); fun_prop

/-- **Telescoping norm bound** for multilinear approximation of pure tensors in
`HilbertTensorPow H q`. -/
theorem norm_hilbertTensorPure_sub_le (f g : Fin q → H) :
    ‖hilbertTensorPure q f - hilbertTensorPure q g‖ ≤
      ∑ k : Fin q, ‖f k - g k‖ * ∏ j ∈ Finset.univ.erase k, max ‖f j‖ ‖g j‖ := by
  classical
  let p : ℕ → Fin q → H := fun m i ↦ if i.1 < m then g i else f i
  have hp0 : p 0 = f := funext fun i ↦ ite_eq_right (Nat.not_lt_zero i.1)
  have hpq : p q = g := funext fun i ↦ ite_eq_left i.2
  have htele : hilbertTensorPure q f - hilbertTensorPure q g =
      ∑ k : Fin q, (hilbertTensorPure q (p k.1) - hilbertTensorPure q (p (k.1 + 1))) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ hilbertTensorPure q (p k) - hilbertTensorPure q (p (k + 1))) q,
      Finset.sum_range_sub' (fun k ↦ hilbertTensorPure q (p k)) q, hp0, hpq]
  rw [htele]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hstep1 : p k.1 = Function.update (p k.1) k (f k) :=
    (Function.update_eq_self k (p k.1)).symm.trans (by congr 1; simp [p])
  have hstep2 : p (k.1 + 1) = Function.update (p k.1) k (g k) := by
    ext i; by_cases hik : i = k
    · subst hik; simp [p]
    · rw [Function.update_of_ne hik]; dsimp only [p]
      have hne : i.1 ≠ k.1 := Fin.val_ne_of_ne hik
      by_cases hlt : i.1 < k.1
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · simp [hlt, show ¬ i.1 < k.1 + 1 by omega]
  have hdiff : hilbertTensorPure q (p k.1) - hilbertTensorPure q (p (k.1 + 1)) =
      hilbertTensorPure q (Function.update (p k.1) k (f k - g k)) := by
    conv_lhs => rw [hstep1, hstep2]
    rw [← hilbertTensorPureMultilinear_apply, ← hilbertTensorPureMultilinear_apply,
      ← hilbertTensorPureMultilinear_apply, ← (hilbertTensorPureMultilinear q).map_update_sub]
  rw [hdiff, norm_hilbertTensorPure, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Function.update_self]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_) (norm_nonneg _)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  dsimp only [p]; split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- Pure tensors have dense linear span in `HilbertTensorPow H q`. -/
theorem dense_span_hilbertTensorPure :
    (Submodule.span ℝ
      (Set.range (hilbertTensorPure q : (Fin q → H) → HilbertTensorPow H q))).topologicalClosure =
      ⊤ := by
  let S_pure :=
    Submodule.span ℝ (Set.range (hilbertTensorPure q : (Fin q → H) → HilbertTensorPow H q))
  let L : TensorPowPre H q →ₗ[ℝ] HilbertTensorPow H q :=
    (UniformSpace.Completion.toComplL (S := ℝ)).toLinearMap
  have hrange : Set.range ((↑) : TensorPowPre H q → HilbertTensorPow H q) ⊆
      (S_pure : Set (HilbertTensorPow H q)) := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ Submodule.span ℝ
        (Set.range (tensorPowPrePure q : (Fin q → H) → TensorPowPre H q)) :=
      span_tensorPowPrePure_eq_top (H := H) (q := q) ▸ Submodule.mem_top
    change L y ∈ S_pure
    rw [← Submodule.mem_comap]
    refine Submodule.span_induction (fun z hz ↦ ?_) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hy
    rcases hz with ⟨f, rfl⟩; exact Submodule.subset_span ⟨f, rfl⟩
  rw [eq_top_iff]; intro x _
  exact closure_mono hrange (UniformSpace.Completion.denseRange_coe x)

/-- Two continuous linear maps out of `HilbertTensorPow H q` agreeing on pure tensors are equal. -/
theorem hilbertTensorPow_hom_ext {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [T2Space F] {T₁ T₂ : HilbertTensorPow H q →L[ℝ] F}
    (h : ∀ f : Fin q → H, T₁ (hilbertTensorPure q f) = T₂ (hilbertTensorPure q f)) :
    T₁ = T₂ := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense_span_hilbertTensorPure) fun x hx ↦ ?_
  rcases hx with ⟨f, rfl⟩; exact h f

/-- Elements of `HilbertTensorPow H q` are determined by inner products with pure tensors. -/
theorem hilbertTensorPow_ext_inner {x y : HilbertTensorPow H q}
    (h : ∀ f : Fin q → H,
      inner ℝ x (hilbertTensorPure q f) = inner ℝ y (hilbertTensorPure q f)) :
    x = y :=
  innerSL_inj.mp (hilbertTensorPow_hom_ext h)

end HilbertTensorPow

/-! ### 3. Permutation Action and Symmetrization Operator -/

section PermutationsAndSymmetrizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {q : ℕ}

variable (H q) in
private lemma denseRange_toComplL :
    DenseRange (UniformSpace.Completion.toComplL (S := ℝ) :
      TensorPowPre H q →L[ℝ] HilbertTensorPow H q).toLinearMap := by
  change DenseRange ((↑) : TensorPowPre H q → HilbertTensorPow H q)
  exact UniformSpace.Completion.denseRange_coe

/-- Permutation of tensor factors on `HilbertTensorPow H q`, extending `PiTensorProduct.reindex`
as a linear isometry equivalence. -/
@[no_expose] def hilbertTensorPerm (σ : Equiv.Perm (Fin q)) :
    HilbertTensorPow H q ≃ₗᵢ[ℝ] HilbertTensorPow H q :=
  (tensorPowPrePerm (H := H) (q := q) σ).toLinearEquiv.extendOfIsometry
    (UniformSpace.Completion.toComplL (S := ℝ)).toLinearMap
    (UniformSpace.Completion.toComplL (S := ℝ)).toLinearMap
    (denseRange_toComplL H q) (denseRange_toComplL H q)
    fun x ↦ by simp [(tensorPowPrePerm σ).norm_map]

/-- Action of `hilbertTensorPerm σ` on a pure tensor. -/
@[simp]
theorem hilbertTensorPerm_pure (σ : Equiv.Perm (Fin q)) (f : Fin q → H) :
    hilbertTensorPerm σ (hilbertTensorPure q f) = hilbertTensorPure q (fun i ↦ f (σ.symm i)) := by
  change hilbertTensorPerm σ
    ((UniformSpace.Completion.toComplL (S := ℝ)).toLinearMap (tensorPowPrePure q f)) = _
  rw [hilbertTensorPerm, LinearEquiv.extendOfIsometry_eq]
  simp [hilbertTensorPure_def]

/-- The inverse of `hilbertTensorPerm σ` is `hilbertTensorPerm σ.symm`. -/
@[simp]
theorem hilbertTensorPerm_symm (σ : Equiv.Perm (Fin q)) :
    (hilbertTensorPerm (H := H) (q := q) σ).symm = hilbertTensorPerm σ.symm := by
  refine LinearIsometryEquiv.ext fun x ↦ DFunLike.congr_fun (hilbertTensorPow_hom_ext
    (T₁ := (hilbertTensorPerm (H := H) (q := q) σ).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap)
    (T₂ := (hilbertTensorPerm (H := H) (q := q) σ.symm).toContinuousLinearEquiv
      |>.toContinuousLinearMap)
    fun f ↦ ?_) x
  change (hilbertTensorPerm σ).symm (hilbertTensorPure q f) =
    hilbertTensorPerm σ.symm (hilbertTensorPure q f)
  apply (hilbertTensorPerm (H := H) (q := q) σ).injective; simp

/-- `hilbertTensorPerm (Equiv.refl _)` is the identity linear isometry equivalence. -/
@[simp]
theorem hilbertTensorPerm_refl :
    hilbertTensorPerm (Equiv.refl (Fin q)) = LinearIsometryEquiv.refl ℝ (HilbertTensorPow H q) := by
  refine LinearIsometryEquiv.ext fun x ↦ DFunLike.congr_fun (hilbertTensorPow_hom_ext
    (T₁ := (hilbertTensorPerm (H := H) (q := q) (Equiv.refl (Fin q)))
      |>.toContinuousLinearEquiv.toContinuousLinearMap)
    (T₂ := ContinuousLinearMap.id ℝ (HilbertTensorPow H q))
    fun f ↦ by simp) x

/-- Composition law for `hilbertTensorPerm`. -/
@[simp]
theorem hilbertTensorPerm_trans (σ τ : Equiv.Perm (Fin q)) :
    (hilbertTensorPerm (H := H) (q := q) σ).trans (hilbertTensorPerm τ) =
      hilbertTensorPerm (σ.trans τ) := by
  refine LinearIsometryEquiv.ext fun x ↦ DFunLike.congr_fun (hilbertTensorPow_hom_ext
    (T₁ := ((hilbertTensorPerm (H := H) (q := q) σ).trans (hilbertTensorPerm τ))
      |>.toContinuousLinearEquiv.toContinuousLinearMap)
    (T₂ := (hilbertTensorPerm (H := H) (q := q) (σ.trans τ))
      |>.toContinuousLinearEquiv.toContinuousLinearMap)
    fun f ↦ by simp [Equiv.trans_apply]) x

/-- Pointwise composition law for `hilbertTensorPerm`. -/
theorem hilbertTensorPerm_hilbertTensorPerm (σ τ : Equiv.Perm (Fin q)) (x : HilbertTensorPow H q) :
    hilbertTensorPerm τ (hilbertTensorPerm σ x) = hilbertTensorPerm (σ.trans τ) x :=
  DFunLike.congr_fun (hilbertTensorPerm_trans σ τ) x

/-- Inner product adjointness for `hilbertTensorPerm`. -/
theorem inner_hilbertTensorPerm_left (σ : Equiv.Perm (Fin q)) (x y : HilbertTensorPow H q) :
    inner ℝ (hilbertTensorPerm σ x) y = inner ℝ x (hilbertTensorPerm σ.symm y) := by
  rw [← hilbertTensorPerm_symm]; exact (hilbertTensorPerm σ).inner_map_eq_flip x y

variable (H q) in
/-- Orthogonal symmetrization operator `((q! : ℝ)⁻¹) • ∑ σ, hilbertTensorPerm σ` on
`HilbertTensorPow H q`. -/
def symmetrizeTensorPow : HilbertTensorPow H q →L[ℝ] HilbertTensorPow H q :=
  ((q.factorial : ℝ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin q), (hilbertTensorPerm σ).toContinuousLinearEquiv.toContinuousLinearMap

lemma symmetrizeTensorPow_def :
    symmetrizeTensorPow H q = ((q.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin q),
      (hilbertTensorPerm σ).toContinuousLinearEquiv.toContinuousLinearMap := rfl

lemma symmetrizeTensorPow_apply (x : HilbertTensorPow H q) :
    symmetrizeTensorPow H q x =
      ((q.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin q), hilbertTensorPerm σ x := by
  simp [symmetrizeTensorPow_def]

private lemma inv_factorial_smul_sum_const (x : HilbertTensorPow H q) :
    ((q.factorial : ℝ)⁻¹) • ∑ _ : Equiv.Perm (Fin q), x = x := by
  have hcard : (∑ _ : Equiv.Perm (Fin q), x) = (q.factorial : ℝ) • x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hcard, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos q).ne'), one_smul]

/-- `symmetrizeTensorPow H q` is symmetric for the real inner product. -/
theorem inner_symmetrizeTensorPow_left (x y : HilbertTensorPow H q) :
    inner ℝ (symmetrizeTensorPow H q x) y = inner ℝ x (symmetrizeTensorPow H q y) := by
  simp only [symmetrizeTensorPow_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sum, sum_inner]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin q))) _ _ fun σ ↦
    inner_hilbertTensorPerm_left σ x y

/-- `symmetrizeTensorPow H q` is self-adjoint on `HilbertTensorPow H q`. -/
theorem isSelfAdjoint_symmetrizeTensorPow : IsSelfAdjoint (symmetrizeTensorPow H q) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr inner_symmetrizeTensorPow_left

/-- `hilbertTensorPerm τ` fixes the output of `symmetrizeTensorPow H q`. -/
theorem hilbertTensorPerm_symmetrizeTensorPow (τ : Equiv.Perm (Fin q)) (x : HilbertTensorPow H q) :
    hilbertTensorPerm τ (symmetrizeTensorPow H q x) = symmetrizeTensorPow H q x := by
  simp only [symmetrizeTensorPow_apply, map_smul, map_sum, hilbertTensorPerm_hilbertTensorPerm]
  congr 1; exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl

/-- Applying `hilbertTensorPerm τ` before `symmetrizeTensorPow H q` has no effect. -/
theorem symmetrizeTensorPow_hilbertTensorPerm (τ : Equiv.Perm (Fin q)) (x : HilbertTensorPow H q) :
    symmetrizeTensorPow H q (hilbertTensorPerm τ x) = symmetrizeTensorPow H q x := by
  simp only [symmetrizeTensorPow_apply, hilbertTensorPerm_hilbertTensorPerm]
  congr 1; exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ rfl

/-- Invariance of `symmetrizeTensorPow H q` under composition with `hilbertTensorPerm τ`. -/
theorem symmetrizeTensorPow_perm (τ : Equiv.Perm (Fin q)) :
    (hilbertTensorPerm τ).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (symmetrizeTensorPow H q) = symmetrizeTensorPow H q ∧
      (symmetrizeTensorPow H q).comp
          (hilbertTensorPerm τ).toContinuousLinearEquiv.toContinuousLinearMap =
        symmetrizeTensorPow H q :=
  ⟨ContinuousLinearMap.ext fun x ↦ hilbertTensorPerm_symmetrizeTensorPow τ x,
    ContinuousLinearMap.ext fun x ↦ symmetrizeTensorPow_hilbertTensorPerm τ x⟩

/-- `symmetrizeTensorPow H q` is idempotent. -/
@[simp]
theorem symmetrizeTensorPow_comp_symmetrizeTensorPow :
    (symmetrizeTensorPow H q).comp (symmetrizeTensorPow H q) = symmetrizeTensorPow H q := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [symmetrizeTensorPow_apply]
  simp_rw [hilbertTensorPerm_symmetrizeTensorPow]
  exact inv_factorial_smul_sum_const _

/-- `symmetrizeTensorPow H q` fixes every diagonal pure tensor. -/
@[simp]
theorem symmetrizeTensorPow_diag (h : H) :
    symmetrizeTensorPow H q (hilbertTensorDiag q h) = hilbertTensorDiag q h := by
  rw [symmetrizeTensorPow_apply, hilbertTensorDiag_def]
  simp_rw [hilbertTensorPerm_pure]
  exact inv_factorial_smul_sum_const _

/-- `symmetrizeTensorPow H q` is a linear contraction. -/
theorem norm_symmetrizeTensorPow_le_one : ‖symmetrizeTensorPow H q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, symmetrizeTensorPow_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  have hterm : ∑ σ : Equiv.Perm (Fin q), ‖hilbertTensorPerm σ x‖ = (q.factorial : ℝ) * ‖x‖ := by
    simp_rw [LinearIsometryEquiv.norm_map, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hterm, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos q).ne'), one_mul]

end PermutationsAndSymmetrizer

/-! ### 4. Symmetric Subspace, Polarization, and Density of Diagonal Tensors -/

section SymmetricSubspace

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q : ℕ)

/-- Closed submodule of **symmetric Hilbert tensors** of order `q`, consisting of tensors fixed by
every factor permutation `hilbertTensorPerm σ`. -/
def symHilbertTensorSubmodule : Submodule ℝ (HilbertTensorPow H q) where
  carrier := {x | ∀ σ : Equiv.Perm (Fin q), hilbertTensorPerm σ x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy σ := by rw [map_add, hx σ, hy σ]
  smul_mem' c x hx σ := by rw [map_smul, hx σ]

/-- The **symmetric Hilbert tensor power** `SymHilbertTensorPow H q` as the Hilbert subtype of
`symHilbertTensorSubmodule H q`. -/
abbrev SymHilbertTensorPow : Type _ := ↥(symHilbertTensorSubmodule H q)

variable {H q}

/-- Membership characterization for `symHilbertTensorSubmodule H q`. -/
@[simp, grind =]
theorem mem_symHilbertTensorSubmodule_iff {x : HilbertTensorPow H q} :
    x ∈ symHilbertTensorSubmodule H q ↔ ∀ σ : Equiv.Perm (Fin q), hilbertTensorPerm σ x = x :=
  Iff.rfl

/-- `symHilbertTensorSubmodule H q` is closed in `HilbertTensorPow H q`. -/
theorem isClosed_symHilbertTensorSubmodule :
    IsClosed (symHilbertTensorSubmodule H q : Set (HilbertTensorPow H q)) := by
  have hset : (symHilbertTensorSubmodule H q : Set (HilbertTensorPow H q)) =
      ⋂ σ : Equiv.Perm (Fin q), {x | hilbertTensorPerm σ x = x} := by
    ext x; simp [Set.mem_iInter]
  rw [hset]
  exact isClosed_iInter fun σ ↦ isClosed_eq (hilbertTensorPerm σ).continuous continuous_id

/-- `SymHilbertTensorPow H q` is a complete Hilbert space. -/
instance instCompleteSpaceSymHilbertTensorPow : CompleteSpace (SymHilbertTensorPow H q) :=
  isClosed_symHilbertTensorSubmodule.completeSpace_coe

/-- Every symmetrized tensor lies in `symHilbertTensorSubmodule H q`. -/
theorem symmetrizeTensorPow_mem_symHilbertTensorSubmodule (x : HilbertTensorPow H q) :
    symmetrizeTensorPow H q x ∈ symHilbertTensorSubmodule H q :=
  fun σ ↦ hilbertTensorPerm_symmetrizeTensorPow σ x

/-- An element of `HilbertTensorPow H q` is symmetric iff fixed by `symmetrizeTensorPow`. -/
@[simp]
theorem symmetrizeTensorPow_eq_self_iff {x : HilbertTensorPow H q} :
    symmetrizeTensorPow H q x = x ↔ x ∈ symHilbertTensorSubmodule H q := by
  refine ⟨fun hx ↦ hx ▸ symmetrizeTensorPow_mem_symHilbertTensorSubmodule x, fun hx ↦ ?_⟩
  rw [symmetrizeTensorPow_apply]
  simp_rw [mem_symHilbertTensorSubmodule_iff.mp hx]
  exact inv_factorial_smul_sum_const _

/-- `symmetrizeTensorPow H q` equals `Submodule.starProjection` onto
`symHilbertTensorSubmodule H q`. -/
theorem symmetrizeTensorPow_eq_starProjection :
    symmetrizeTensorPow H q = (symHilbertTensorSubmodule H q).starProjection := by
  ext x
  refine ((symHilbertTensorSubmodule H q).eq_starProjection_of_mem_of_inner_eq_zero
    (symmetrizeTensorPow_mem_symHilbertTensorSubmodule x) fun y hy ↦ ?_).symm
  rw [inner_sub_left, inner_symmetrizeTensorPow_left, symmetrizeTensorPow_eq_self_iff.mpr hy,
    sub_self]

/-- Every diagonal pure tensor `hilbertTensorDiag q h` lies in `symHilbertTensorSubmodule H q`. -/
theorem hilbertTensorDiag_mem_symHilbertTensorSubmodule (h : H) :
    hilbertTensorDiag q h ∈ symHilbertTensorSubmodule H q :=
  symmetrizeTensorPow_eq_self_iff.mp (symmetrizeTensorPow_diag h)

/-- Symmetrized pure tensor `symTensorPure q f` in `SymHilbertTensorPow H q`. -/
def symTensorPure (q : ℕ) (f : Fin q → H) : SymHilbertTensorPow H q :=
  ⟨symmetrizeTensorPow H q (hilbertTensorPure q f),
    symmetrizeTensorPow_mem_symHilbertTensorSubmodule _⟩

@[simp]
lemma coe_symTensorPure (q : ℕ) (f : Fin q → H) :
    (symTensorPure q f : HilbertTensorPow H q) = symmetrizeTensorPow H q (hilbertTensorPure q f) :=
  rfl

/-- Multilinear symmetric pure-tensor map `(Fin q → H) →ₘₗ[ℝ] SymHilbertTensorPow H q`. -/
def symTensorPureMultilinear (q : ℕ) : (Fin q → H) →ₘₗ[ℝ] SymHilbertTensorPow H q :=
  ((symHilbertTensorSubmodule H q).orthogonalProjectionOnto.comp
    (symmetrizeTensorPow H q)).toLinearMap.compMultilinearMap (hilbertTensorPureMultilinear q)

@[simp]
lemma symTensorPureMultilinear_apply (q : ℕ) (f : Fin q → H) :
    symTensorPureMultilinear q f = symTensorPure q f := by
  ext
  change (symHilbertTensorSubmodule H q).starProjection
    (symmetrizeTensorPow H q (hilbertTensorPure q f)) = _
  rw [← symmetrizeTensorPow_eq_starProjection]
  exact DFunLike.congr_fun symmetrizeTensorPow_comp_symmetrizeTensorPow (hilbertTensorPure q f)

/-- Symmetric diagonal pure tensor `h^{\otimes q}` in `SymHilbertTensorPow H q`. -/
def symTensorDiag (q : ℕ) (h : H) : SymHilbertTensorPow H q :=
  ⟨hilbertTensorDiag q h, hilbertTensorDiag_mem_symHilbertTensorSubmodule h⟩

@[simp]
lemma coe_symTensorDiag (q : ℕ) (h : H) :
    (symTensorDiag q h : HilbertTensorPow H q) = hilbertTensorDiag q h := rfl

lemma symTensorDiag_eq_symTensorPure (q : ℕ) (h : H) :
    symTensorDiag q h = symTensorPure q (fun _ ↦ h) := by
  ext; exact (symmetrizeTensorPow_diag h).symm

/-- Inner product of `symmetrizeTensorPow H q (hilbertTensorPure q f)` and
`hilbertTensorDiag q h` in `HilbertTensorPow H q`. -/
@[simp]
theorem inner_symmetrizeTensorPow_hilbertTensorPure_diag (f : Fin q → H) (h : H) :
    inner ℝ (symmetrizeTensorPow H q (hilbertTensorPure q f)) (hilbertTensorDiag q h) =
      ∏ i : Fin q, inner ℝ (f i) h := by
  rw [inner_symmetrizeTensorPow_left, symmetrizeTensorPow_diag, hilbertTensorDiag_def,
    inner_hilbertTensorPure]

/-- Inner product of `symTensorPure q f` and `symTensorDiag q h` in `SymHilbertTensorPow H q`. -/
@[grind =]
theorem inner_symTensorPure_diag (f : Fin q → H) (h : H) :
    inner ℝ (symTensorPure q f) (symTensorDiag q h) = ∏ i : Fin q, inner ℝ (f i) h :=
  inner_symmetrizeTensorPow_hilbertTensorPure_diag f h

/-- Inner product of two diagonal tensors in `SymHilbertTensorPow H q`. -/
@[grind =]
theorem inner_symTensorDiag (h₁ h₂ : H) :
    inner ℝ (symTensorDiag q h₁) (symTensorDiag q h₂) = (inner ℝ h₁ h₂) ^ q :=
  inner_hilbertTensorDiag h₁ h₂

/-- Inner product of two symmetric pure tensors in `SymHilbertTensorPow H q`. -/
theorem inner_symTensorPure_pure (f g : Fin q → H) :
    inner ℝ (symTensorPure q f) (symTensorPure q g) =
      (q.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin q), ∏ i : Fin q, inner ℝ (f (σ i)) (g i) := by
  change inner ℝ (symmetrizeTensorPow H q (hilbertTensorPure q f))
    (symmetrizeTensorPow H q (hilbertTensorPure q g)) = _
  rw [inner_symmetrizeTensorPow_left, ← ContinuousLinearMap.comp_apply,
    symmetrizeTensorPow_comp_symmetrizeTensorPow, symmetrizeTensorPow_apply, real_inner_smul_right,
    inner_sum]
  simp_rw [hilbertTensorPerm_pure, inner_hilbertTensorPure]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact (Equiv.prod_comp σ (fun i ↦ inner ℝ (f i) (g (σ.symm i)))).symm.trans
    (Finset.prod_congr rfl fun i _ ↦ by simp)

/-- Norm of a diagonal tensor: `‖symTensorDiag q h‖ = ‖h‖ ^ q`. -/
theorem norm_symTensorDiag (h : H) : ‖symTensorDiag q h‖ = ‖h‖ ^ q :=
  norm_hilbertTensorDiag h

/-- `symTensorPure q` is continuous on `Fin q → H`. -/
@[fun_prop]
theorem continuous_symTensorPure (q : ℕ) :
    Continuous (symTensorPure q : (Fin q → H) → SymHilbertTensorPow H q) :=
  Continuous.subtype_mk (by
    change Continuous fun g : Fin q → H ↦ symmetrizeTensorPow H q (hilbertTensorPure q g)
    fun_prop) _

/-- `symTensorDiag q` is continuous on `H`. -/
@[fun_prop]
theorem continuous_symTensorDiag (q : ℕ) :
    Continuous (symTensorDiag q : H → SymHilbertTensorPow H q) :=
  Continuous.subtype_mk (by change Continuous fun h : H ↦ hilbertTensorDiag q h; fun_prop) _

/-- `symTensorPure q` is invariant under permutations of the input tuple. -/
theorem symTensorPure_comp_perm (σ : Equiv.Perm (Fin q)) (f : Fin q → H) :
    symTensorPure q (f ∘ σ) = symTensorPure q f := by
  ext
  change symmetrizeTensorPow H q (hilbertTensorPure q (fun i ↦ f (σ i))) =
    symmetrizeTensorPow H q (hilbertTensorPure q f)
  have hperm : hilbertTensorPure q (fun i ↦ f (σ i)) =
      hilbertTensorPerm σ.symm (hilbertTensorPure q f) := by simp [hilbertTensorPerm_pure]
  rw [hperm, symmetrizeTensorPow_hilbertTensorPerm]

private lemma sum_powerset_neg_one_pow_sub {α : Type*} [DecidableEq α] (B : Finset α) :
    ∑ T ∈ B.powerset, (-1 : ℝ) ^ (B.card - T.card) = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction with
  | empty => simp
  | insert x B hx _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ T ∈ B.powerset, (-1 : ℝ) ^ ((insert x B).card - T.card) =
          - ∑ T ∈ B.powerset, (-1 : ℝ) ^ (B.card - T.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hle : T.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [Finset.card_insert_of_notMem hx, Nat.sub_add_comm hle, pow_succ, mul_neg_one]
      have h2 : ∑ T ∈ B.powerset.image (insert x), (-1 : ℝ) ^ ((insert x B).card - T.card) =
          ∑ T ∈ B.powerset, (-1 : ℝ) ^ (B.card - T.card) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hxT : x ∉ T := fun h ↦ hx (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hxT,
            Nat.add_sub_add_right]
        · intro T₁ hT₁ T₂ hT₂ heq
          have hx₁ : x ∉ T₁ := fun h ↦ hx (Finset.mem_powerset.mp hT₁ h)
          have hx₂ : x ∉ T₂ := fun h ↦ hx (Finset.mem_powerset.mp hT₂ h)
          have heq' := congrArg (fun s ↦ Finset.erase s x) heq
          rwa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] at heq'
      rw [h1, h2, neg_add_cancel, ite_eq_right (Finset.insert_ne_empty x B)]
    · rw [Finset.disjoint_left]; intro T hT₁ hT₂
      rcases Finset.mem_image.mp hT₂ with ⟨T', _, rfl⟩
      exact hx (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self x T'))

private lemma sum_filter_subset_neg_one_pow_sub (q : ℕ) (A : Finset (Fin q)) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin q) ↦ A ⊆ S), (-1 : ℝ) ^ (q - S.card) =
      if A = Finset.univ then 1 else 0 := by
  let B : Finset (Fin q) := Finset.univ \ A
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin q) ↦ A ⊆ S), (-1 : ℝ) ^ (q - S.card) =
      ∑ T ∈ B.powerset, (-1 : ℝ) ^ (B.card - T.card) := by
    refine Finset.sum_bij (fun S _ ↦ S \ A) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
      (fun T hT ↦ ?_) (fun S hS ↦ ?_)
    · rw [Finset.mem_filter] at hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl)
    · rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.union_sdiff_of_subset hS₁.2, ← Finset.union_sdiff_of_subset hS₂.2, heq]
    · rw [Finset.mem_powerset] at hT
      refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
      exact Finset.union_sdiff_cancel_left
        (Finset.disjoint_left.mpr fun x hxA hxT ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hxA)
    · rw [Finset.mem_filter] at hS
      have hcardB : B.card = q - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
      have hcardS : (S \ A).card = S.card - A.card := Finset.card_sdiff_of_subset hS.2
      have hleAS : A.card ≤ S.card := Finset.card_le_card hS.2
      have hleSq : S.card ≤ q := by simpa using Finset.card_le_univ S
      rw [show B.card - (S \ A).card = q - S.card by rw [hcardB, hcardS]; omega]
  rw [hbij, sum_powerset_neg_one_pow_sub B]
  simp [B, Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]

/-- **Polarization identity** in `SymHilbertTensorPow H q`: every symmetric pure tensor is an
alternating average of diagonal tensors `symTensorDiag q (∑ i ∈ S, v i)`. -/
theorem symTensorPure_eq_sum_diag (q : ℕ) (v : Fin q → H) :
    symTensorPure q v =
      ((q.factorial : ℝ)⁻¹) •
        ∑ S : Finset (Fin q), ((-1 : ℝ) ^ (q - S.card)) • symTensorDiag q (∑ i ∈ S, v i) := by
  classical
  have hexpand : ∀ S : Finset (Fin q),
      symTensorDiag q (∑ i ∈ S, v i) =
        ∑ r ∈ Fintype.piFinset (fun _ : Fin q ↦ S), symTensorPure q (fun j ↦ v (r j)) := fun S ↦ by
    rw [symTensorDiag_eq_symTensorPure, ← symTensorPureMultilinear_apply]
    simpa only [symTensorPureMultilinear_apply] using
      (symTensorPureMultilinear q).map_sum_finset (fun _ i ↦ v i) (fun _ ↦ S)
  have hswap :
      (∑ S : Finset (Fin q),
        ((-1 : ℝ) ^ (q - S.card)) • symTensorDiag q (∑ i ∈ S, v i)) =
      ∑ r : Fin q → Fin q,
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin q) ↦ Finset.univ.image r ⊆ S),
          (-1 : ℝ) ^ (q - S.card)) • symTensorPure q (fun j ↦ v (r j)) := by
    simp_rw [hexpand, Finset.smul_sum]
    have h1 : ∀ S : Finset (Fin q),
        (∑ r ∈ Fintype.piFinset (fun _ : Fin q ↦ S),
          ((-1 : ℝ) ^ (q - S.card)) • symTensorPure q (fun j ↦ v (r j))) =
        ∑ r : Fin q → Fin q,
          (if Finset.univ.image r ⊆ S then
            ((-1 : ℝ) ^ (q - S.card)) • symTensorPure q (fun j ↦ v (r j)) else 0) := fun S ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext r; simp [Fintype.mem_piFinset, Finset.image_subset_iff])
        fun _ _ ↦ rfl
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_smul]
  rw [hswap]
  simp_rw [sum_filter_subset_neg_one_pow_sub]
  have hbij :
      (∑ r : Fin q → Fin q,
        (if Finset.univ.image r = Finset.univ then (1 : ℝ) else 0) •
          symTensorPure q (fun j ↦ v (r j))) =
      ∑ σ : Equiv.Perm (Fin q), symTensorPure q v := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun r : Fin q → Fin q ↦ Finset.univ.image r = Finset.univ) =
        Finset.univ.filter fun r : Fin q → Fin q ↦ Function.Bijective r := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_eq_univ]
      exact (Fintype.bijective_iff_surjective_and_card r).trans (and_iff_left rfl) |>.symm
    rw [hfilt]
    refine Finset.sum_bij (fun r _ ↦ Equiv.ofBijective r (Finset.mem_filter.mp ‹_›).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ _ r₂ _ h ↦ funext fun i ↦ DFunLike.congr_fun h i)
      (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, Equiv.coe_inj.mp rfl⟩)
      fun r hr ↦ ?_
    exact symTensorPure_comp_perm (Equiv.ofBijective r (Finset.mem_filter.mp hr).2) v
  rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos q).ne'), one_smul]

/-- Diagonal tensors `symTensorDiag q h` have dense linear span in `SymHilbertTensorPow H q`. -/
theorem dense_span_symTensorDiag :
    (Submodule.span ℝ
      (Set.range (symTensorDiag q : H → SymHilbertTensorPow H q))).topologicalClosure = ⊤ := by
  let S_diag : Submodule ℝ (SymHilbertTensorPow H q) :=
    Submodule.span ℝ (Set.range (symTensorDiag q : H → SymHilbertTensorPow H q))
  let P : HilbertTensorPow H q →L[ℝ] SymHilbertTensorPow H q :=
    (symHilbertTensorSubmodule H q).orthogonalProjectionOnto.comp (symmetrizeTensorPow H q)
  have hP_surj : Function.Surjective P := fun y ↦ ⟨(y : HilbertTensorPow H q), by
    apply Subtype.ext
    change (symHilbertTensorSubmodule H q).starProjection (symmetrizeTensorPow H q y) = y
    rw [symmetrizeTensorPow_eq_self_iff.mpr y.2, Submodule.starProjection_eq_self_iff.mpr y.2]⟩
  have hsub : Submodule.span ℝ
      (Set.range (hilbertTensorPure q : (Fin q → H) → HilbertTensorPow H q)) ≤
      S_diag.topologicalClosure.comap P.toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩
    have hPv : P (hilbertTensorPure q v) = symTensorPure q v := by
      apply Subtype.ext
      change (symHilbertTensorSubmodule H q).starProjection
        (symmetrizeTensorPow H q (hilbertTensorPure q v)) = _
      rw [← symmetrizeTensorPow_eq_starProjection]
      exact DFunLike.congr_fun symmetrizeTensorPow_comp_symmetrizeTensorPow _
    change P (hilbertTensorPure q v) ∈ S_diag.topologicalClosure
    rw [hPv]; refine Submodule.le_topologicalClosure S_diag ?_
    rw [symTensorPure_eq_sum_diag]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨∑ i ∈ S, v i, rfl⟩))
  have hclosed : IsClosed
      (S_diag.topologicalClosure.comap P.toLinearMap : Set (HilbertTensorPow H q)) :=
    S_diag.isClosed_topologicalClosure.preimage P.continuous
  have hall : (⊤ : Submodule ℝ (HilbertTensorPow H q)) ≤
      S_diag.topologicalClosure.comap P.toLinearMap := by
    rw [← dense_span_hilbertTensorPure (H := H) (q := q)]
    exact (Submodule.span ℝ _).topologicalClosure_minimal hsub hclosed
  rw [eq_top_iff]; intro y _
  obtain ⟨x, rfl⟩ := hP_surj y
  exact hall Submodule.mem_top

/-- Elements of `SymHilbertTensorPow H q` are uniquely determined by their inner products
against diagonal tensors `symTensorDiag q h`. -/
theorem symHilbertTensor_ext_inner_diag {x y : SymHilbertTensorPow H q}
    (h : ∀ h' : H, inner ℝ x (symTensorDiag q h') = inner ℝ y (symTensorDiag q h')) :
    x = y := by
  apply (innerSL_inj (𝕜 := ℝ)).mp
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense_span_symTensorDiag) fun z hz ↦ ?_
  rcases hz with ⟨h', rfl⟩; exact h h'

end SymmetricSubspace

/-! ### 5. Orthonormal Symmetric Multi-Index Hilbert Basis -/

section SymHilbertBasis

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def multiIndexTuple {q : ℕ} (a : {a : ι →₀ ℕ // a.sum (fun _ n ↦ n) = q}) :
    Fin q → ι :=
  Classical.choose ((Finsupp.exists_sum_single_eq_iff a.1).mpr a.2)

private lemma sum_single_multiIndexTuple {q : ℕ}
    (a : {a : ι →₀ ℕ // a.sum (fun _ n ↦ n) = q}) :
    ∑ j : Fin q, Finsupp.single (multiIndexTuple a j) 1 = a.1 :=
  Classical.choose_spec ((Finsupp.exists_sum_single_eq_iff a.1).mpr a.2)

private lemma symTensorPure_basis_eq_of_sum_single_eq (b : HilbertBasis ι ℝ H) {q : ℕ}
    {f g : Fin q → ι}
    (hfg : (∑ j : Fin q, Finsupp.single (f j) 1) = ∑ j : Fin q, Finsupp.single (g j) 1) :
    symTensorPure q (fun j ↦ b (f j)) = symTensorPure q (fun j ↦ b (g j)) := by
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (Sym.sum_single_eq_sum_single_iff.mp hfg)
  rw [← hσ]
  exact (symTensorPure_comp_perm σ (fun j ↦ b (f j))).symm

private lemma card_perm_comp_eq_prod_factorial {q : ℕ} (f : Fin q → ι) (a : ι →₀ ℕ)
    (ha : ∑ j : Fin q, Finsupp.single (f j) 1 = a) :
    Nat.card {σ : Equiv.Perm (Fin q) // f ∘ σ = f} =
      ∏ i ∈ a.support, (a i).factorial := by
  classical
  let S := a.support
  have hfS : ∀ j : Fin q, f j ∈ S := fun j ↦ by
    rw [Finsupp.mem_support_iff, ← ha]
    exact Finsupp.sum_single_one_apply_ne_zero_iff.mpr ⟨j, rfl⟩
  let f' : Fin q → S := fun j ↦ ⟨f j, hfS j⟩
  let equiv : {σ : Equiv.Perm (Fin q) // f ∘ σ = f} ≃
      ((i : S) → Equiv.Perm {j : Fin q // f' j = i}) :=
    { toFun := fun ⟨σ, hσ⟩ i ↦
        { toFun := fun ⟨j, hj⟩ ↦ ⟨σ j, Subtype.ext (by
            have h1 : f (σ j) = f j := congrFun hσ j
            simpa [f', h1] using congrArg Subtype.val hj)⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨σ.symm j, Subtype.ext (by
            have hinv : f (σ.symm j) = f j := by
              have h := congrFun hσ (σ.symm j)
              simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.symm
            exact hinv.trans (congrArg Subtype.val hj))⟩
          left_inv := fun ⟨j, _⟩ ↦ by ext; simp
          right_inv := fun ⟨j, _⟩ ↦ by ext; simp }
      invFun := fun π ↦
        ⟨Equiv.ofFiberEquiv (fun i ↦ π i), funext fun j ↦
          congrArg Subtype.val (Equiv.ofFiberEquiv_map (fun i ↦ π i) j)⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by ext j; rfl
      right_inv := fun π ↦ by ext i ⟨j, hj⟩; subst hj; rfl }
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [Fintype.card_perm]
  have hcard_eq : (fun i : S ↦ (Fintype.card {j : Fin q // f' j = i}).factorial) =
      fun i : S ↦ (Fintype.card {j : Fin q // f j = i.1}).factorial :=
    funext fun i ↦ congrArg Nat.factorial (Fintype.card_congr
      (Equiv.subtypeEquivRight fun j ↦ by simp [f', Subtype.ext_iff]))
  rw [hcard_eq, Finset.prod_coe_sort a.support
    (fun i ↦ (Fintype.card {j : Fin q // f j = i}).factorial)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1; rw [Fintype.card_subtype]
  convert (Finsupp.sum_single_one_apply f i).symm
  exact ha.symm

private def symHilbertBasisVec (b : HilbertBasis ι ℝ H) (q : ℕ)
    (a : {a : ι →₀ ℕ // a.sum (fun _ n ↦ n) = q}) : SymHilbertTensorPow H q :=
  Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ)) •
    symTensorPure q (fun j ↦ b (multiIndexTuple a j))

private lemma orthonormal_symHilbertBasisVec (b : HilbertBasis ι ℝ H) (q : ℕ) :
    Orthonormal ℝ (symHilbertBasisVec b q) := by
  classical
  rw [orthonormal_iff_ite]; intro a a'
  let f := multiIndexTuple a; let g := multiIndexTuple a'
  have hinner : inner ℝ (symTensorPure q (fun j ↦ b (f j))) (symTensorPure q (fun j ↦ b (g j))) =
      (q.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin q), if f ∘ σ = g then (1 : ℝ) else 0 := by
    rw [inner_symTensorPure_pure]; congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hfg : f ∘ σ = g
    · have hpt : ∀ j : Fin q, f (σ j) = g j := congrFun hfg
      have hnorm : ∀ j : Fin q, ‖b (g j)‖ = 1 := fun j ↦ b.orthonormal.norm_eq_one (g j)
      simp [hfg, hpt, hnorm]
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hfg
      rw [ite_eq_right hfg]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by simp [orthonormal_iff_ite.mp b.orthonormal, Function.comp_apply.symm ▸ hj₀])
  rw [symHilbertBasisVec, symHilbertBasisVec, Submodule.coe_inner, Submodule.coe_smul,
    Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right]
  change _ * (_ * inner ℝ (symTensorPure q (fun j ↦ b (f j)))
      (symTensorPure q (fun j ↦ b (g j)))) = _
  rw [hinner]
  split_ifs with haa'
  · subst haa'
    have hprod_pos : 0 < ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ) :=
      Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hq_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hsum : (∑ σ : Equiv.Perm (Fin q), if f ∘ σ = f then (1 : ℝ) else 0) =
        ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ) := by
      rw [Finset.sum_boole, ← Nat.cast_prod]; congr 1
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        card_perm_comp_eq_prod_factorial f a.1 (sum_single_multiIndexTuple a)]
    have hmul :
        Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ)) *
          Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ)) =
          (q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ) :=
      Real.mul_self_sqrt (div_nonneg hq_pos.le hprod_pos.le)
    calc
      Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ)) *
          (Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ)) *
            ((q.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin q), if f ∘ σ = f then (1 : ℝ) else 0))
          = (Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ)) *
              Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ))) *
              (q.factorial : ℝ)⁻¹ * ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ) := by
            rw [hsum]; ring
      _ = 1 := by rw [hmul]; field_simp [hq_pos.ne', hprod_pos.ne']
  · have hno : ∀ σ : Equiv.Perm (Fin q), f ∘ σ ≠ g := fun σ hσ ↦ by
      have heq : a.1 = a'.1 := by
        rw [← sum_single_multiIndexTuple a, ← sum_single_multiIndexTuple a']
        change ∑ j : Fin q, Finsupp.single (f j) 1 = ∑ j : Fin q, Finsupp.single (g j) 1
        rw [← hσ]; exact (Equiv.sum_comp σ (fun j ↦ Finsupp.single (f j) 1)).symm
      exact haa' (Subtype.ext heq)
    simp [Finset.sum_eq_zero fun σ _ ↦ ite_eq_right (hno σ)]

private lemma dense_span_symHilbertBasisVec (b : HilbertBasis ι ℝ H) (q : ℕ) :
    ⊤ ≤ (Submodule.span ℝ (Set.range (symHilbertBasisVec b q))).topologicalClosure := by
  classical
  let S_basis := Submodule.span ℝ (Set.range (symHilbertBasisVec b q))
  have hdiag : ∀ h : H, symTensorDiag q h ∈ S_basis.topologicalClosure := fun h ↦ by
    have htend : Filter.Tendsto (fun F : Finset ι ↦ symTensorDiag q (∑ i ∈ F, b.repr h i • b i))
        Filter.atTop (nhds (symTensorDiag q h)) :=
      (continuous_symTensorDiag q).continuousAt.tendsto.comp (b.hasSum_repr h)
    refine S_basis.isClosed_topologicalClosure.mem_of_tendsto htend (Filter.Eventually.of_forall ?_)
    intro F; refine Submodule.le_topologicalClosure S_basis ?_
    rw [symTensorDiag_eq_symTensorPure, ← symTensorPureMultilinear_apply,
      (symTensorPureMultilinear q).map_sum_finset (fun _ i ↦ b.repr h i • b i) (fun _ ↦ F)]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [(symTensorPureMultilinear q).map_smul_univ, symTensorPureMultilinear_apply]
    refine Submodule.smul_mem _ _ ?_
    let a_r : {a : ι →₀ ℕ // a.sum (fun _ n ↦ n) = q} :=
      ⟨∑ j : Fin q, Finsupp.single (r j) 1, (Finsupp.exists_sum_single_eq_iff _).mp ⟨r, rfl⟩⟩
    have hc_pos : 0 <
        Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a_r.1.support, ((a_r.1 i).factorial : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos q))
        (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)))
    have hpure : symTensorPure q (fun j ↦ b (r j)) =
        (Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a_r.1.support, ((a_r.1 i).factorial : ℝ)))⁻¹ •
          symHilbertBasisVec b q a_r := by
      rw [symHilbertBasisVec,
        symTensorPure_basis_eq_of_sum_single_eq b (sum_single_multiIndexTuple a_r), smul_smul,
        inv_mul_cancel₀ hc_pos.ne', one_smul]
    rw [hpure]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a_r, rfl⟩)
  have hspan_diag : Submodule.span ℝ (Set.range (symTensorDiag q : H → SymHilbertTensorPow H q)) ≤
      S_basis.topologicalClosure := by
    rw [Submodule.span_le]; rintro _ ⟨h, rfl⟩; exact hdiag h
  rw [← dense_span_symTensorDiag (H := H) (q := q)]
  exact (Submodule.topologicalClosure_mono hspan_diag).trans_eq
    S_basis.isClosed_topologicalClosure.submodule_topologicalClosure_eq

/-- Orthonormal symmetric multi-index Hilbert basis of `SymHilbertTensorPow H q` induced by
a Hilbert basis `b : HilbertBasis ι ℝ H`, indexed by multi-indices `a : ι →₀ ℕ` of total
degree `q`. -/
@[no_expose] def symHilbertBasis (b : HilbertBasis ι ℝ H) (q : ℕ) :
    HilbertBasis {a : ι →₀ ℕ // a.sum (fun _ n ↦ n) = q} ℝ (SymHilbertTensorPow H q) :=
  HilbertBasis.mk (orthonormal_symHilbertBasisVec b q) (dense_span_symHilbertBasisVec b q)

/-- Explicit formula for `symHilbertBasis b q a` in terms of any tuple `tuple : Fin q → ι`
realizing the multi-index `a`. -/
theorem symHilbertBasis_apply (b : HilbertBasis ι ℝ H) (q : ℕ)
    (a : {a : ι →₀ ℕ // a.sum (fun _ n ↦ n) = q}) (tuple : Fin q → ι)
    (htuple : ∑ j : Fin q, Finsupp.single (tuple j) 1 = a.1) :
    symHilbertBasis b q a =
      Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ)) •
        symTensorPure q (fun j ↦ b (tuple j)) := by
  rw [symHilbertBasis, HilbertBasis.coe_mk, symHilbertBasisVec]
  congr 1
  exact symTensorPure_basis_eq_of_sum_single_eq b
    ((sum_single_multiIndexTuple a).trans htuple.symm)

/-- Pairing of a symmetric multi-index basis vector `symHilbertBasis b q a` against a diagonal
tensor `symTensorDiag q h`. -/
theorem inner_symHilbertBasis_diag (b : HilbertBasis ι ℝ H) (q : ℕ)
    (a : {a : ι →₀ ℕ // a.sum (fun _ n ↦ n) = q}) (h : H) :
    inner ℝ (symHilbertBasis b q a) (symTensorDiag q h) =
      Real.sqrt ((q.factorial : ℝ) / ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ)) *
        ∏ i ∈ a.1.support, (inner ℝ (b i) h) ^ (a.1 i) := by
  classical
  let tuple := multiIndexTuple a
  have htuple : ∑ j : Fin q, Finsupp.single (tuple j) 1 = a.1 := sum_single_multiIndexTuple a
  rw [symHilbertBasis_apply b q a tuple htuple, Submodule.coe_inner, Submodule.coe_smul,
    real_inner_smul_left]
  change _ * inner ℝ (symTensorPure q (fun j ↦ b (tuple j))) (symTensorDiag q h) = _
  rw [inner_symTensorPure_diag]
  congr 1
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin q)), tuple j ∈ a.1.support := fun j _ ↦ by
    rw [Finsupp.mem_support_iff, ← htuple]
    exact Finsupp.sum_single_one_apply_ne_zero_iff.mpr ⟨j, rfl⟩
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := a.1.support)
    (g := tuple) hmaps (fun j ↦ inner ℝ (b (tuple j)) h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfiber : (∏ j ∈ Finset.univ with tuple j = i, inner ℝ (b (tuple j)) h) =
      ∏ _ ∈ Finset.univ.filter (fun j ↦ tuple j = i), inner ℝ (b i) h :=
    Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hfiber, Finset.prod_const]
  congr 2
  convert (Finsupp.sum_single_one_apply tuple i).symm
  exact htuple.symm

end SymHilbertBasis

/-! ### 6. Concrete Finite- and Infinite-Dimensional Witnesses -/

section Witnesses

/-- In `HilbertTensorPow (EuclideanSpace ℝ (Fin 2)) 2`, `e₀ ⊗ e₁ ≠ e₁ ⊗ e₀`. -/
theorem hilbertTensorPure_swap_ne_fin2 :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    hilbertTensorPure 2 ![b 0, b 1] ≠ hilbertTensorPure 2 ![b 1, b 0] := by
  intro b heq
  have h1 : inner ℝ (hilbertTensorPure 2 ![b 0, b 1]) (hilbertTensorPure 2 ![b 0, b 1]) = 1 := by
    simp only [inner_hilbertTensorPure, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, OrthonormalBasis.inner_eq_ite]
    norm_num
  have h0 : inner ℝ (hilbertTensorPure 2 ![b 0, b 1]) (hilbertTensorPure 2 ![b 1, b 0]) = 0 := by
    simp only [inner_hilbertTensorPure, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, OrthonormalBasis.inner_eq_ite]
    norm_num
  conv_lhs at h1 => rhs; rw [heq]
  rw [h0] at h1; norm_num at h1

/-- `e₀ ⊗ e₁` is not symmetric in `HilbertTensorPow (EuclideanSpace ℝ (Fin 2)) 2`. -/
theorem hilbertTensorPure_notMem_symHilbertTensorSubmodule_fin2 :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    hilbertTensorPure 2 ![b 0, b 1] ∉
      symHilbertTensorSubmodule (EuclideanSpace ℝ (Fin 2)) 2 := by
  intro b hmem
  have hperm := mem_symHilbertTensorSubmodule_iff.mp hmem (Equiv.swap 0 1)
  have hswap : hilbertTensorPerm (Equiv.swap 0 1) (hilbertTensorPure 2 ![b 0, b 1]) =
      hilbertTensorPure 2 ![b 1, b 0] := by
    rw [hilbertTensorPerm_pure]; congr 1; ext i; fin_cases i <;> simp
  rw [hswap] at hperm
  exact hilbertTensorPure_swap_ne_fin2 hperm.symm

/-- `symHilbertTensorSubmodule (EuclideanSpace ℝ (Fin 2)) 2` is a proper subspace. -/
theorem symHilbertTensorSubmodule_ne_top_fin2 :
    symHilbertTensorSubmodule (EuclideanSpace ℝ (Fin 2)) 2 ≠ ⊤ := by
  intro htop
  have hmem : hilbertTensorPure 2
      ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] ∈
      symHilbertTensorSubmodule (EuclideanSpace ℝ (Fin 2)) 2 := htop ▸ Submodule.mem_top
  exact hilbertTensorPure_notMem_symHilbertTensorSubmodule_fin2 hmem

/-- `symHilbertTensorSubmodule (EuclideanSpace ℝ (Fin 2)) 2` is a nontrivial subspace. -/
theorem symHilbertTensorSubmodule_ne_bot_fin2 :
    symHilbertTensorSubmodule (EuclideanSpace ℝ (Fin 2)) 2 ≠ ⊥ := by
  intro hbot
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have h0 : hilbertTensorDiag 2 e₀ = 0 := by
    rw [← Submodule.mem_bot (R := ℝ), ← hbot]
    exact hilbertTensorDiag_mem_symHilbertTensorSubmodule e₀
  have hnorm : ‖hilbertTensorDiag 2 e₀‖ = 1 := by
    rw [norm_hilbertTensorDiag, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0,
      one_pow]
  rw [h0, norm_zero] at hnorm; norm_num at hnorm

/-- Canonical Hilbert basis on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def l2NatHilbertBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- In `lp (fun _ : ℕ ↦ ℝ) 2`, pairing `symHilbertBasis l2NatHilbertBasis 2 a` for
`a = single 0 1 + single 1 1` against `symTensorDiag 2 x` yields `√2 * x 0 * x 1`. -/
theorem inner_symHilbertBasis_diag_lp (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    let a : {a : ℕ →₀ ℕ // a.sum (fun _ n ↦ n) = 2} :=
      ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp⟩
    inner ℝ (symHilbertBasis l2NatHilbertBasis 2 a) (symTensorDiag 2 x) =
      Real.sqrt 2 * x 0 * x 1 := by
  intro a; rw [inner_symHilbertBasis_diag]
  have hsupp : a.1.support = {0, 1} := by
    ext n; by_cases hn0 : n = 0 <;> by_cases hn1 : n = 1 <;>
      simp [a, Finsupp.mem_support_iff, hn0, hn1]
  have hprod_fact : (∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ)) = 1 := by
    rw [hsupp, Finset.prod_pair (by decide)]; simp [a]
  have hprod_inner : (∏ i ∈ a.1.support, (inner ℝ (l2NatHilbertBasis i) x) ^ (a.1 i)) =
      x 0 * x 1 := by
    rw [hsupp, Finset.prod_pair (by decide)]
    have h0 : inner ℝ (l2NatHilbertBasis 0) x = x 0 := by
      simpa [l2NatHilbertBasis] using (l2NatHilbertBasis.repr_apply_apply x 0).symm
    have h1 : inner ℝ (l2NatHilbertBasis 1) x = x 1 := by
      simpa [l2NatHilbertBasis] using (l2NatHilbertBasis.repr_apply_apply x 1).symm
    simp only [a, Finsupp.add_apply, Finsupp.single_apply]; rw [h0, h1]; simp
  rw [hprod_fact, hprod_inner]; norm_num; ring

/-- Infinite-dimensional non-degeneracy witness: for every `q ≥ 1`, `SymHilbertTensorPow
(lp (fun _ : ℕ ↦ ℝ) 2) q` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_symHilbertTensorPow_lp {q : ℕ} (hq : 1 ≤ q) :
    ¬ FiniteDimensional ℝ (SymHilbertTensorPow (lp (fun _ : ℕ ↦ ℝ) 2) q) := by
  intro hfin
  let v : ℕ → SymHilbertTensorPow (lp (fun _ : ℕ ↦ ℝ) 2) q :=
    fun n ↦ symTensorDiag q (l2NatHilbertBasis n)
  have hortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro m n; dsimp only [v]
    rw [inner_symTensorDiag, orthonormal_iff_ite.mp l2NatHilbertBasis.orthonormal m n]
    split_ifs with hmn
    · simp
    · exact zero_pow (by omega)
  have hli : LinearIndependent ℝ v := hortho.linearIndependent
  have hcard : ∀ N : ℕ, N ≤ Module.finrank ℝ (SymHilbertTensorPow (lp (fun _ : ℕ ↦ ℝ) 2) q) :=
    fun N ↦ by
      have hliN : LinearIndependent ℝ (fun i : Fin N ↦ v i.1) :=
        hli.comp Fin.val Fin.val_injective
      simpa using hliN.fintype_card_le_finrank
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (hcard (Module.finrank ℝ (SymHilbertTensorPow (lp (fun _ : ℕ ↦ ℝ) 2) q) + 1)))

end Witnesses

end ProbabilityTheory
