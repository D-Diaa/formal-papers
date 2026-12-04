module

public import Mathlib.Analysis.Normed.Module.Bases
public import PaperLib.Analysis.Normed.Crossnorm
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion

/-!
# Uniform Crossnorms and Completed Crossnorm Tensor Spaces

On the algebraic tensor product `E ⊗[𝕜] F` of two seminormed or normed spaces over a nontrivially
normed field `𝕜`, a seminorm `α` is *uniform*
(`PaperLib.TensorProduct.CrossnormTensor.IsUniformCrossnorm`) when every pair of bounded linear
endomorphisms `S : E →L[𝕜] E` and `T : F →L[𝕜] F` acts on `E ⊗[𝕜] F` with `α`-operator norm at
most `‖S‖ * ‖T‖`. Equipping `E ⊗[𝕜] F` with `α` via the wrapper
`PaperLib.TensorProduct.CrossnormTensor` and taking its separated uniform completion
`PaperLib.TensorProduct.CompletedCrossnormTensor` produces the completed tensor space `E ⊗̂_α F`,
which unifies `TauCeti.CompletedProjectiveTensor` and `TauCeti.CompletedInjectiveTensor` and
carries canonical pure-tensor embeddings, dual tensor functionals (when `α` is a reasonable
crossnorm), and bounded operator extensions (when `α` is uniform).

## Main definitions

- `PaperLib.TensorProduct.CrossnormTensor`: algebraic tensor product `E ⊗[𝕜] F` equipped with an
  arbitrary seminorm `α : Seminorm 𝕜 (E ⊗[𝕜] F)`.
- `PaperLib.TensorProduct.CrossnormTensor.IsUniformCrossnorm`: endomorphism uniformity predicate
  for seminorms on `E ⊗[𝕜] F`.
- `PaperLib.TensorProduct.CompletedCrossnormTensor`: separated uniform completion of
  `PaperLib.TensorProduct.CrossnormTensor α`.
- `PaperLib.TensorProduct.CompletedCrossnormTensor.tmul`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.dualPairCLM`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.equivOfLinearEquiv`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.congr`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.equivProjective`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.equivInjective`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.mapCLM`: pure tensors, dual functionals,
  isometric congruences, classical projective/injective identifications, and bounded operator
  extensions on `PaperLib.TensorProduct.CompletedCrossnormTensor α`.

## Main results

- `PaperLib.TensorProduct.CrossnormTensor.isUniformCrossnorm_projectiveSeminorm`,
  `PaperLib.TensorProduct.CrossnormTensor.isUniformCrossnorm_injectiveSeminorm`: uniformity of
  the projective and injective tensor seminorms.
- `PaperLib.TensorProduct.CrossnormTensor.norm_eq_zero_iff`,
  `PaperLib.TensorProduct.CrossnormTensor.t0Space`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.coe_injective`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.norm_tmul_of_isReasonableCrossnorm`:
  definiteness, Hausdorffness, injectivity of the completion embedding, and exact cross identity
  on pure tensors for reasonable crossnorms.
- `PaperLib.TensorProduct.CompletedCrossnormTensor.continuousLinearMap_ext`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.norm_dualPairCLM_le`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.norm_mapCLM_le`: pure-tensor extensionality
  and operator-norm bounds for dual functionals and bounded tensor operator extensions.

## References

- R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer Monographs in
  Mathematics, Springer, 2002, DOI: 10.1007/978-1-4471-3903-4.
- A. Defant and K. Floret, *Tensor Norms and Operator Ideals*, North-Holland Mathematics Studies
  176, Elsevier, 1993, DOI: 10.1016/s0304-0208(08)x7019-7.
- R. Schatten, *The Cross-Space of Linear Transformations*, Annals of Mathematics 47 (1946),
  73–84, DOI: 10.2307/1969036.
- B. R. Gelbaum and J. Gil de Lamadrid, *Bases of tensor products of Banach spaces*, Pacific
  Journal of Mathematics 11 (1961), 1281–1286, DOI: 10.2140/pjm.1961.11.1281.
- B. Simon, *Uniform crossnorms*, Pacific Journal of Mathematics 46 (1973), 555–560,
  DOI: 10.2140/pjm.1973.46.555.
-/

public section

open Filter Set UniformSpace
open scoped NNReal TensorProduct Topology

namespace PaperLib.TensorProduct

open _root_.TensorProduct

/-! ### Crossnorm Tensor Wrapper -/

section CrossnormTensor

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The algebraic tensor product `E ⊗[𝕜] F` endowed with a specified `𝕜`-seminorm `α`. -/
@[ext]
structure CrossnormTensor (α : Seminorm 𝕜 (E ⊗[𝕜] F)) where
  /-- The underlying element of the algebraic tensor product `E ⊗[𝕜] F`. -/
  toTensorProduct : E ⊗[𝕜] F

end CrossnormTensor

/-! ### Uniform Crossnorms on Algebraic Tensor Products -/

namespace CrossnormTensor

section UniformCrossnorm

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A `𝕜`-seminorm `α` on `E ⊗[𝕜] F` is *uniform* (with respect to bounded linear endomorphisms of
`E` and `F`) if `α ((S ⊗ T) u) ≤ ‖S‖ * ‖T‖ * α u` for all `S : E →L[𝕜] E`, `T : F →L[𝕜] F`, and
`u : E ⊗[𝕜] F`.

Note that this predicate records only the endomorphism-uniformity inequality and does not itself
bundle the crossnorm identity `α (x ⊗ₜ y) = ‖x‖ * ‖y‖` (combine with `IsReasonableCrossnorm α`
when a uniform reasonable crossnorm is required). -/
def IsUniformCrossnorm (α : Seminorm 𝕜 (E ⊗[𝕜] F)) : Prop :=
  ∀ (S : E →L[𝕜] E) (T : F →L[𝕜] F) (u : E ⊗[𝕜] F),
    α (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤ ‖S‖ * ‖T‖ * α u

/-- Defining equation for `PaperLib.TensorProduct.CrossnormTensor.IsUniformCrossnorm`. -/
theorem isUniformCrossnorm_def (α : Seminorm 𝕜 (E ⊗[𝕜] F)) :
    IsUniformCrossnorm α =
      ∀ (S : E →L[𝕜] E) (T : F →L[𝕜] F) (u : E ⊗[𝕜] F),
        α (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤ ‖S‖ * ‖T‖ * α u :=
  (rfl)

/-- Unfolding characterization of `PaperLib.TensorProduct.CrossnormTensor.IsUniformCrossnorm`. -/
theorem isUniformCrossnorm_iff {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    IsUniformCrossnorm α ↔
      ∀ (S : E →L[𝕜] E) (T : F →L[𝕜] F) (u : E ⊗[𝕜] F),
        α (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤ ‖S‖ * ‖T‖ * α u :=
  Iff.rfl

/-- Over any nontrivially normed field, the projective tensor seminorm is uniform. -/
theorem isUniformCrossnorm_projectiveSeminorm :
    IsUniformCrossnorm (projectiveSeminorm 𝕜 E F) :=
  fun S T u ↦ projectiveSeminorm_map_le S T u

/-- Over any nontrivially normed field, the injective tensor seminorm is uniform. -/
theorem isUniformCrossnorm_injectiveSeminorm :
    IsUniformCrossnorm (injectiveSeminorm 𝕜 E F) :=
  fun S T u ↦ injectiveSeminorm_map_le S T u

end UniformCrossnorm

section Algebraic

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (α : Seminorm 𝕜 (E ⊗[𝕜] F))

/-- Forget the seminorm wrapper on `CrossnormTensor α`. -/
def equiv : CrossnormTensor α ≃ E ⊗[𝕜] F where
  toFun := toTensorProduct
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive group structure on `CrossnormTensor α` transported from `E ⊗[𝕜] F`. -/
instance : AddCommGroup (CrossnormTensor α) := (equiv α).addCommGroup

/-- Additive equivalence between `CrossnormTensor α` and `E ⊗[𝕜] F`. -/
def addEquiv : CrossnormTensor α ≃+ E ⊗[𝕜] F where
  toEquiv := equiv α
  map_add' _ _ := rfl

/-- Module structure on `CrossnormTensor α` transported from `E ⊗[𝕜] F`. -/
instance : Module 𝕜 (CrossnormTensor α) := (addEquiv α).module 𝕜

/-- Linear equivalence between `CrossnormTensor α` and `E ⊗[𝕜] F`. -/
def linearEquiv : CrossnormTensor α ≃ₗ[𝕜] E ⊗[𝕜] F where
  toAddEquiv := addEquiv α
  map_smul' _ _ := rfl

variable {α}

@[simp, grind =]
theorem equiv_apply (u : CrossnormTensor α) : equiv α u = u.toTensorProduct :=
  (rfl)

@[simp, grind =]
theorem equiv_symm_apply (u : E ⊗[𝕜] F) : (equiv α).symm u = mk u :=
  (rfl)

@[simp, grind =]
theorem addEquiv_apply (u : CrossnormTensor α) : addEquiv α u = u.toTensorProduct :=
  (rfl)

@[simp, grind =]
theorem addEquiv_symm_apply (u : E ⊗[𝕜] F) : (addEquiv α).symm u = mk u :=
  (rfl)

@[simp, grind =]
theorem linearEquiv_apply (u : CrossnormTensor α) : linearEquiv α u = u.toTensorProduct :=
  (rfl)

@[simp, grind =]
theorem linearEquiv_symm_apply (u : E ⊗[𝕜] F) : (linearEquiv α).symm u = ⟨u⟩ :=
  (rfl)

@[simp, grind =]
theorem toTensorProduct_zero : (0 : CrossnormTensor α).toTensorProduct = 0 :=
  (rfl)

@[simp, grind =]
theorem toTensorProduct_add (u v : CrossnormTensor α) :
    (u + v).toTensorProduct = u.toTensorProduct + v.toTensorProduct :=
  (rfl)

@[simp, grind =]
theorem toTensorProduct_neg (u : CrossnormTensor α) :
    (-u).toTensorProduct = -u.toTensorProduct :=
  (rfl)

@[simp, grind =]
theorem toTensorProduct_sub (u v : CrossnormTensor α) :
    (u - v).toTensorProduct = u.toTensorProduct - v.toTensorProduct :=
  (rfl)

@[simp, grind =]
theorem toTensorProduct_smul (a : 𝕜) (u : CrossnormTensor α) :
    (a • u).toTensorProduct = a • u.toTensorProduct :=
  (rfl)

@[simp, grind =]
theorem mk_zero : (mk 0 : CrossnormTensor α) = 0 :=
  (rfl)

@[simp, grind =]
theorem mk_add (u v : E ⊗[𝕜] F) : (mk (u + v) : CrossnormTensor α) = mk u + mk v :=
  (rfl)

@[simp, grind =]
theorem mk_neg (u : E ⊗[𝕜] F) : (mk (-u) : CrossnormTensor α) = -mk u :=
  (rfl)

@[simp, grind =]
theorem mk_sub (u v : E ⊗[𝕜] F) : (mk (u - v) : CrossnormTensor α) = mk u - mk v :=
  (rfl)

@[simp, grind =]
theorem mk_smul (a : 𝕜) (u : E ⊗[𝕜] F) : (mk (a • u) : CrossnormTensor α) = a • mk u :=
  (rfl)

/-- Seminormed additive group structure on `CrossnormTensor α` induced by `α`. -/
noncomputable instance {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    SeminormedAddCommGroup (CrossnormTensor α) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    (α.comp (linearEquiv α).toLinearMap).toAddGroupSeminorm

/-- The norm on `CrossnormTensor α` evaluates `α` on the underlying algebraic tensor. -/
theorem norm_def {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (u : CrossnormTensor α) :
    ‖u‖ = α u.toTensorProduct :=
  (rfl)

@[simp, grind =]
theorem norm_mk {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (u : E ⊗[𝕜] F) :
    ‖(⟨u⟩ : CrossnormTensor α)‖ = α u :=
  (rfl)

/-- Normed `𝕜`-space structure on `CrossnormTensor α`. -/
noncomputable instance {α : Seminorm 𝕜 (E ⊗[𝕜] F)} : NormedSpace 𝕜 (CrossnormTensor α) where
  norm_smul_le a u := by
    simp only [norm_def, toTensorProduct_smul]
    exact (map_smul_eq_mul α a u.toTensorProduct).le

/-- Two continuous linear maps out of `CrossnormTensor α` coincide when they agree on all pure
tensors `⟨x ⊗ₜ y⟩`. -/
@[ext]
theorem continuousLinearMap_ext {α : Seminorm 𝕜 (E ⊗[𝕜] F)} {M : Type*}
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    {l l' : CrossnormTensor α →L[𝕜] M}
    (h : ∀ x y, l ⟨x ⊗ₜ y⟩ = l' ⟨x ⊗ₜ y⟩) : l = l' := by
  ext ⟨u⟩
  induction u with
  | tmul x y => exact h x y
  | add u v hu hv => simp only [mk_add, map_add, hu, hv]

end Algebraic

end CrossnormTensor

section CrossnormTensorRCLikeNormed

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace CrossnormTensor

/-- Over `ℝ` or `ℂ` on normed spaces `E` and `F`, any reasonable crossnorm `α` makes the norm on
`CrossnormTensor α` definite (`‖u‖ = 0 ↔ u = 0`). -/
theorem norm_eq_zero_iff {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    {u : CrossnormTensor α} :
    ‖u‖ = 0 ↔ u = 0 := by
  rw [norm_def, hα.eq_zero_iff, ← toTensorProduct_zero (α := α), CrossnormTensor.ext_iff]

/-- Over `ℝ` or `ℂ` on normed spaces `E` and `F`, `CrossnormTensor α` is a `T0Space` whenever `α`
is a reasonable crossnorm. -/
theorem t0Space {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α) :
    T0Space (CrossnormTensor α) :=
  (t0Space_iff_inseparable _).2 fun u v huv ↦ by
    rw [Metric.inseparable_iff, dist_eq_norm, norm_eq_zero_iff hα, sub_eq_zero] at huv
    exact huv

end CrossnormTensor

end CrossnormTensorRCLikeNormed

/-! ### Completed Crossnorm Tensor Space -/

section CompletedCrossnormTensorNormedField

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The completed tensor product `E ⊗̂_α F`: the separated uniform completion of
`CrossnormTensor α`. -/
abbrev CompletedCrossnormTensor (α : Seminorm 𝕜 (E ⊗[𝕜] F)) :=
  Completion (CrossnormTensor α)

namespace CompletedCrossnormTensor

/-- The completed pure tensor `x ⊗̂_α y` in `CompletedCrossnormTensor α`. -/
noncomputable def tmul (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (x : E) (y : F) :
    CompletedCrossnormTensor α :=
  ((⟨x ⊗ₜ y⟩ : CrossnormTensor α) : CompletedCrossnormTensor α)

/-- Defining equation for `CompletedCrossnormTensor.tmul`. -/
theorem tmul_def (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (x : E) (y : F) :
    tmul α x y = ((⟨x ⊗ₜ y⟩ : CrossnormTensor α) : CompletedCrossnormTensor α) :=
  (rfl)

@[grind =]
theorem norm_coe {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (u : CrossnormTensor α) :
    ‖(u : CompletedCrossnormTensor α)‖ = α u.toTensorProduct :=
  Completion.norm_coe u

@[simp, grind =]
theorem norm_tmul {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (x : E) (y : F) :
    ‖tmul α x y‖ = α (x ⊗ₜ y) :=
  Completion.norm_coe (⟨x ⊗ₜ y⟩ : CrossnormTensor α)

@[simp, grind =]
theorem tmul_add (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (x : E) (y₁ y₂ : F) :
    tmul α x (y₁ + y₂) = tmul α x y₁ + tmul α x y₂ := by
  simp [tmul, TensorProduct.tmul_add, ← Completion.coe_add]

@[simp, grind =]
theorem add_tmul (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (x₁ x₂ : E) (y : F) :
    tmul α (x₁ + x₂) y = tmul α x₁ y + tmul α x₂ y := by
  simp [tmul, TensorProduct.add_tmul, ← Completion.coe_add]

@[simp, grind =]
theorem smul_tmul (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (c : 𝕜) (x : E) (y : F) :
    tmul α (c • x) y = c • tmul α x y := by
  rw [tmul_def, ← TensorProduct.smul_tmul', CrossnormTensor.mk_smul, Completion.coe_smul, tmul_def]

@[simp, grind =]
theorem tmul_smul (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (c : 𝕜) (x : E) (y : F) :
    tmul α x (c • y) = c • tmul α x y := by
  rw [tmul_def, TensorProduct.tmul_smul, CrossnormTensor.mk_smul, Completion.coe_smul, tmul_def]

@[simp, grind =]
theorem tmul_zero (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (x : E) :
    tmul α x 0 = 0 := by
  simp [tmul]

@[simp, grind =]
theorem zero_tmul (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (y : F) :
    tmul α 0 y = 0 := by
  simp [tmul]

/-- Two continuous linear maps out of `CompletedCrossnormTensor α` into a Hausdorff space coincide
when they agree on all pure tensors `tmul α x y`. -/
@[ext]
theorem continuousLinearMap_ext {α : Seminorm 𝕜 (E ⊗[𝕜] F)} {M : Type*}
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [T2Space M]
    {l l' : CompletedCrossnormTensor α →L[𝕜] M}
    (h : ∀ x y, l (tmul α x y) = l' (tmul α x y)) : l = l' := by
  have h' : l ∘L Completion.toComplL = l' ∘L Completion.toComplL :=
    CrossnormTensor.continuousLinearMap_ext fun x y ↦ by simpa [tmul] using h x y
  exact DFunLike.coe_injective <|
    Completion.ext l.continuous l'.continuous fun u ↦ by simpa using congr($h' u)

end CompletedCrossnormTensor

end CompletedCrossnormTensorNormedField

section CompletedCrossnormTensorRCLikeNormed

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace CompletedCrossnormTensor

/-- Over `ℝ` or `ℂ` on normed spaces `E` and `F`, the canonical embedding
`CrossnormTensor α → CompletedCrossnormTensor α` is injective whenever `α` is a reasonable
crossnorm. -/
theorem coe_injective {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α) :
    Function.Injective ((↑) : CrossnormTensor α → CompletedCrossnormTensor α) := by
  have := CrossnormTensor.t0Space hα
  exact Completion.coe_injective (CrossnormTensor α)

/-- Over `ℝ` or `ℂ` on normed spaces `E` and `F`, pure tensors in `CompletedCrossnormTensor α`
satisfy `‖tmul α x y‖ = ‖x‖ * ‖y‖` whenever `α` is a reasonable crossnorm. -/
theorem norm_tmul_of_isReasonableCrossnorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) (x : E) (y : F) :
    ‖tmul α x y‖ = ‖x‖ * ‖y‖ := by
  rw [norm_tmul, hα.tmul]

end CompletedCrossnormTensor

end CompletedCrossnormTensorRCLikeNormed

section CompletedCrossnormTensorDualPair

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace CompletedCrossnormTensor

private noncomputable def dualPairAlgebraicCLM {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) :
    StrongDual 𝕜 (CrossnormTensor α) :=
  LinearMap.mkContinuous
    (dualPairing 𝕜 E F (f ⊗ₜ g) ∘ₗ (CrossnormTensor.linearEquiv α).toLinearMap)
    (‖f‖ * ‖g‖)
    fun u ↦ by simpa [CrossnormTensor.norm_def] using hα.norm_dualPairing_tmul_le f g u.1

/-- For a reasonable crossnorm `α` over a complete nontrivially normed field `𝕜`, every pair
`(f, g) : StrongDual 𝕜 E × StrongDual 𝕜 F` induces a continuous linear functional
`f ⊗̂_α g : StrongDual 𝕜 (CompletedCrossnormTensor α)` sending `tmul α x y` to `f x * g y` with norm
at most `‖f‖ * ‖g‖`. -/
noncomputable def dualPairCLM {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) :
    StrongDual 𝕜 (CompletedCrossnormTensor α) :=
  (dualPairAlgebraicCLM hα f g).fromCompletion

@[simp, grind =]
theorem dualPairCLM_coe {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (u : CrossnormTensor α) :
    dualPairCLM hα f g u = dualPairing 𝕜 E F (f ⊗ₜ g) u.toTensorProduct :=
  ContinuousLinearMap.fromCompletion_apply_coe (dualPairAlgebraicCLM hα f g) u

@[simp, grind =]
theorem dualPairCLM_tmul {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (x : E) (y : F) :
    dualPairCLM hα f g (tmul α x y) = f x * g y := by
  simp [tmul]

/-- Operator-norm bound `‖dualPairCLM hα f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_dualPairCLM_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) :
    ‖dualPairCLM hα f g‖ ≤ ‖f‖ * ‖g‖ :=
  (ContinuousLinearMap.norm_fromCompletion (dualPairAlgebraicCLM hα f g)).trans_le <|
    LinearMap.mkContinuous_norm_le _ (by positivity) _

end CompletedCrossnormTensor

end CompletedCrossnormTensorDualPair

section CompletedCrossnormTensorCongr

variable {𝕜 E E' F F' : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

namespace CompletedCrossnormTensor

private noncomputable def algebraicEquivOfLinearEquiv (eE : E ≃ₗ[𝕜] E') (eF : F ≃ₗ[𝕜] F')
    (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (β : Seminorm 𝕜 (E' ⊗[𝕜] F'))
    (h : ∀ u, β (TensorProduct.map eE.toLinearMap eF.toLinearMap u) = α u) :
    CrossnormTensor α ≃ₗᵢ[𝕜] CrossnormTensor β where
  toLinearEquiv :=
    (CrossnormTensor.linearEquiv α).trans <|
      (TensorProduct.congr eE eF).trans (CrossnormTensor.linearEquiv β).symm
  norm_map' u := by
    have hmap : TensorProduct.congr eE eF u.toTensorProduct =
        TensorProduct.map eE.toLinearMap eF.toLinearMap u.toTensorProduct :=
      LinearMap.congr_fun (TensorProduct.toLinearMap_congr eE eF) u.toTensorProduct
    simpa [CrossnormTensor.norm_def, hmap] using h u.toTensorProduct

/-- Linear equivalences `eE : E ≃ₗ[𝕜] E'` and `eF : F ≃ₗ[𝕜] F'` intertwining seminorms `α` and `β`
induce a linear isometric equivalence
`CompletedCrossnormTensor α ≃ₗᵢ[𝕜] CompletedCrossnormTensor β`. -/
noncomputable def equivOfLinearEquiv (eE : E ≃ₗ[𝕜] E') (eF : F ≃ₗ[𝕜] F')
    (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (β : Seminorm 𝕜 (E' ⊗[𝕜] F'))
    (h : ∀ u, β (TensorProduct.map eE.toLinearMap eF.toLinearMap u) = α u) :
    CompletedCrossnormTensor α ≃ₗᵢ[𝕜] CompletedCrossnormTensor β :=
  (algebraicEquivOfLinearEquiv eE eF α β h).completion

@[simp, grind =]
theorem equivOfLinearEquiv_coe (eE : E ≃ₗ[𝕜] E') (eF : F ≃ₗ[𝕜] F')
    (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (β : Seminorm 𝕜 (E' ⊗[𝕜] F'))
    (h : ∀ u, β (TensorProduct.map eE.toLinearMap eF.toLinearMap u) = α u)
    (u : CrossnormTensor α) :
    equivOfLinearEquiv eE eF α β h u =
      ((⟨TensorProduct.map eE.toLinearMap eF.toLinearMap u.toTensorProduct⟩ :
        CrossnormTensor β) : CompletedCrossnormTensor β) := by
  have hmap : TensorProduct.congr eE eF u.toTensorProduct =
      TensorProduct.map eE.toLinearMap eF.toLinearMap u.toTensorProduct :=
    LinearMap.congr_fun (TensorProduct.toLinearMap_congr eE eF) u.toTensorProduct
  simp [equivOfLinearEquiv, algebraicEquivOfLinearEquiv, hmap]

@[simp, grind =]
theorem equivOfLinearEquiv_tmul (eE : E ≃ₗ[𝕜] E') (eF : F ≃ₗ[𝕜] F')
    (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (β : Seminorm 𝕜 (E' ⊗[𝕜] F'))
    (h : ∀ u, β (TensorProduct.map eE.toLinearMap eF.toLinearMap u) = α u)
    (x : E) (y : F) :
    equivOfLinearEquiv eE eF α β h (tmul α x y) = tmul β (eE x) (eF y) := by
  simp [tmul]

@[simp, grind =]
theorem equivOfLinearEquiv_symm_tmul (eE : E ≃ₗ[𝕜] E') (eF : F ≃ₗ[𝕜] F')
    (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (β : Seminorm 𝕜 (E' ⊗[𝕜] F'))
    (h : ∀ u, β (TensorProduct.map eE.toLinearMap eF.toLinearMap u) = α u)
    (x' : E') (y' : F') :
    (equivOfLinearEquiv eE eF α β h).symm (tmul β x' y') = tmul α (eE.symm x') (eF.symm y') := by
  apply (equivOfLinearEquiv eE eF α β h).injective
  simp

/-- Pointwise equal seminorms `α` and `β` on `E ⊗[𝕜] F` induce a canonical linear isometric
equivalence `CompletedCrossnormTensor α ≃ₗᵢ[𝕜] CompletedCrossnormTensor β`. -/
noncomputable def congr {α β : Seminorm 𝕜 (E ⊗[𝕜] F)} (h : ∀ u, α u = β u) :
    CompletedCrossnormTensor α ≃ₗᵢ[𝕜] CompletedCrossnormTensor β :=
  equivOfLinearEquiv (LinearEquiv.refl 𝕜 E) (LinearEquiv.refl 𝕜 F) α β fun u ↦ by simp [h u]

@[simp, grind =]
theorem congr_coe {α β : Seminorm 𝕜 (E ⊗[𝕜] F)} (h : ∀ u, α u = β u) (u : CrossnormTensor α) :
    congr h u = ((⟨u.toTensorProduct⟩ : CrossnormTensor β) : CompletedCrossnormTensor β) := by
  simp [congr]

@[simp, grind =]
theorem congr_tmul {α β : Seminorm 𝕜 (E ⊗[𝕜] F)} (h : ∀ u, α u = β u) (x : E) (y : F) :
    congr h (tmul α x y) = tmul β x y := by
  simp [congr]

@[simp, grind =]
theorem congr_symm_tmul {α β : Seminorm 𝕜 (E ⊗[𝕜] F)} (h : ∀ u, α u = β u) (x : E) (y : F) :
    (congr h).symm (tmul β x y) = tmul α x y := by
  simp [congr]

end CompletedCrossnormTensor

end CompletedCrossnormTensorCongr

section CompletedCrossnormTensorClassical

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace CompletedCrossnormTensor

private noncomputable def algebraicEquivProjective :
    CrossnormTensor (projectiveSeminorm 𝕜 E F) ≃ₗᵢ[𝕜] TauCeti.ProjectiveTensor 𝕜 E F where
  toLinearEquiv :=
    (CrossnormTensor.linearEquiv (projectiveSeminorm 𝕜 E F)).trans
      (TauCeti.ProjectiveTensor.linearEquiv 𝕜 E F).symm
  norm_map' u := by
    simp [TauCeti.ProjectiveTensor.norm_def, CrossnormTensor.norm_def]

/-- Canonical linear isometric identification of
`CompletedCrossnormTensor (projectiveSeminorm 𝕜 E F)` with
`TauCeti.CompletedProjectiveTensor 𝕜 E F`. -/
noncomputable def equivProjective :
    CompletedCrossnormTensor (projectiveSeminorm 𝕜 E F) ≃ₗᵢ[𝕜]
      TauCeti.CompletedProjectiveTensor 𝕜 E F :=
  algebraicEquivProjective.completion

@[simp, grind =]
theorem equivProjective_coe (u : CrossnormTensor (projectiveSeminorm 𝕜 E F)) :
    equivProjective u =
      ((⟨u.toTensorProduct⟩ : TauCeti.ProjectiveTensor 𝕜 E F) :
        TauCeti.CompletedProjectiveTensor 𝕜 E F) := by
  simp [equivProjective, algebraicEquivProjective]

@[simp, grind =]
theorem equivProjective_tmul (x : E) (y : F) :
    equivProjective (tmul (projectiveSeminorm 𝕜 E F) x y) =
      TauCeti.CompletedProjectiveTensor.tmulL x y := by
  simp [tmul]

private noncomputable def algebraicEquivInjective :
    CrossnormTensor (injectiveSeminorm 𝕜 E F) ≃ₗᵢ[𝕜] TauCeti.InjectiveTensor 𝕜 E F where
  toLinearEquiv :=
    (CrossnormTensor.linearEquiv (injectiveSeminorm 𝕜 E F)).trans
      (TauCeti.InjectiveTensor.linearEquiv 𝕜 E F).symm
  norm_map' u := by
    simp [TauCeti.InjectiveTensor.norm_def, CrossnormTensor.norm_def]

/-- Canonical linear isometric identification of
`CompletedCrossnormTensor (injectiveSeminorm 𝕜 E F)` with
`TauCeti.CompletedInjectiveTensor 𝕜 E F`. -/
noncomputable def equivInjective :
    CompletedCrossnormTensor (injectiveSeminorm 𝕜 E F) ≃ₗᵢ[𝕜]
      TauCeti.CompletedInjectiveTensor 𝕜 E F :=
  algebraicEquivInjective.completion

@[simp, grind =]
theorem equivInjective_coe (u : CrossnormTensor (injectiveSeminorm 𝕜 E F)) :
    equivInjective u =
      ((⟨u.toTensorProduct⟩ : TauCeti.InjectiveTensor 𝕜 E F) :
        TauCeti.CompletedInjectiveTensor 𝕜 E F) := by
  simp [equivInjective, algebraicEquivInjective]

@[simp, grind =]
theorem equivInjective_tmul (x : E) (y : F) :
    equivInjective (tmul (injectiveSeminorm 𝕜 E F) x y) =
      ((⟨x ⊗ₜ y⟩ : TauCeti.InjectiveTensor 𝕜 E F) : TauCeti.CompletedInjectiveTensor 𝕜 E F) := by
  simp [tmul]

end CompletedCrossnormTensor

end CompletedCrossnormTensorClassical

section CompletedCrossnormTensorMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace CompletedCrossnormTensor

private noncomputable def algebraicMapCLM {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S : E →L[𝕜] E) (T : F →L[𝕜] F) :
    CrossnormTensor α →L[𝕜] CrossnormTensor α :=
  LinearMap.mkContinuous
    ((CrossnormTensor.linearEquiv α).symm.toLinearMap ∘ₗ
      TensorProduct.map S.toLinearMap T.toLinearMap ∘ₗ
        (CrossnormTensor.linearEquiv α).toLinearMap)
    (‖S‖ * ‖T‖)
    fun u ↦ by simpa [CrossnormTensor.norm_def] using huni S T u.toTensorProduct

/-- When `α` satisfies `CrossnormTensor.IsUniformCrossnorm α`, bounded endomorphisms
`S : E →L[𝕜] E` and `T : F →L[𝕜] F` induce a bounded operator
`S ⊗̂_α T : CompletedCrossnormTensor α →L[𝕜] CompletedCrossnormTensor α` sending `tmul α x y` to
`tmul α (S x) (T y)` with norm at most `‖S‖ * ‖T‖`. -/
noncomputable def mapCLM {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S : E →L[𝕜] E) (T : F →L[𝕜] F) :
    CompletedCrossnormTensor α →L[𝕜] CompletedCrossnormTensor α :=
  (algebraicMapCLM huni S T).completion

@[simp, grind =]
theorem mapCLM_coe {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S : E →L[𝕜] E) (T : F →L[𝕜] F)
    (u : CrossnormTensor α) :
    mapCLM huni S T u =
      ((⟨TensorProduct.map S.toLinearMap T.toLinearMap u.toTensorProduct⟩ :
        CrossnormTensor α) : CompletedCrossnormTensor α) :=
  ContinuousLinearMap.completion_apply_coe (algebraicMapCLM huni S T) u

@[simp, grind =]
theorem mapCLM_tmul {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S : E →L[𝕜] E) (T : F →L[𝕜] F)
    (x : E) (y : F) :
    mapCLM huni S T (tmul α x y) = tmul α (S x) (T y) := by
  simp [tmul]

@[simp, grind =]
theorem mapCLM_id {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) :
    mapCLM huni (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 (CompletedCrossnormTensor α) :=
  continuousLinearMap_ext fun x y ↦ by simp

theorem mapCLM_add_left {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S₁ S₂ : E →L[𝕜] E) (T : F →L[𝕜] F) :
    mapCLM huni (S₁ + S₂) T = mapCLM huni S₁ T + mapCLM huni S₂ T :=
  continuousLinearMap_ext fun x y ↦ by simp

theorem mapCLM_add_right {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S : E →L[𝕜] E) (T₁ T₂ : F →L[𝕜] F) :
    mapCLM huni S (T₁ + T₂) = mapCLM huni S T₁ + mapCLM huni S T₂ :=
  continuousLinearMap_ext fun x y ↦ by simp

theorem mapCLM_sub_left {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S₁ S₂ : E →L[𝕜] E) (T : F →L[𝕜] F) :
    mapCLM huni (S₁ - S₂) T = mapCLM huni S₁ T - mapCLM huni S₂ T := by
  rw [sub_eq_add_neg, mapCLM_add_left, sub_eq_add_neg]
  congr 1
  refine continuousLinearMap_ext fun x y ↦ ?_
  simp only [mapCLM_tmul, neg_apply]
  rw [← neg_one_smul 𝕜 (S₂ x), smul_tmul, neg_one_smul]

theorem mapCLM_sub_right {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S : E →L[𝕜] E) (T₁ T₂ : F →L[𝕜] F) :
    mapCLM huni S (T₁ - T₂) = mapCLM huni S T₁ - mapCLM huni S T₂ := by
  rw [sub_eq_add_neg, mapCLM_add_right, sub_eq_add_neg]
  congr 1
  refine continuousLinearMap_ext fun x y ↦ ?_
  simp only [mapCLM_tmul, neg_apply]
  rw [← neg_one_smul 𝕜 (T₂ y), tmul_smul, neg_one_smul]

@[simp, grind =]
theorem mapCLM_zero_left {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (T : F →L[𝕜] F) :
    mapCLM huni (0 : E →L[𝕜] E) T = 0 :=
  continuousLinearMap_ext fun x y ↦ by simp

@[simp, grind =]
theorem mapCLM_zero_right {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S : E →L[𝕜] E) :
    mapCLM huni S (0 : F →L[𝕜] F) = 0 :=
  continuousLinearMap_ext fun x y ↦ by simp

theorem mapCLM_comp {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S₁ S₂ : E →L[𝕜] E) (T₁ T₂ : F →L[𝕜] F) :
    mapCLM huni (S₁ ∘L S₂) (T₁ ∘L T₂) = mapCLM huni S₁ T₁ ∘L mapCLM huni S₂ T₂ :=
  continuousLinearMap_ext fun x y ↦ by simp

theorem mapCLM_smul_left {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (c : 𝕜) (S : E →L[𝕜] E) (T : F →L[𝕜] F) :
    mapCLM huni (c • S) T = c • mapCLM huni S T :=
  continuousLinearMap_ext fun x y ↦ by simp

theorem mapCLM_smul_right {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (c : 𝕜) (S : E →L[𝕜] E) (T : F →L[𝕜] F) :
    mapCLM huni S (c • T) = c • mapCLM huni S T :=
  continuousLinearMap_ext fun x y ↦ by simp

/-- Operator-norm bound `‖mapCLM huni S T‖ ≤ ‖S‖ * ‖T‖`. -/
theorem norm_mapCLM_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (huni : CrossnormTensor.IsUniformCrossnorm α) (S : E →L[𝕜] E) (T : F →L[𝕜] F) :
    ‖mapCLM huni S T‖ ≤ ‖S‖ * ‖T‖ :=
  (ContinuousLinearMap.norm_completion (algebraicMapCLM huni S T)).trans_le <|
    LinearMap.mkContinuous_norm_le _ (by positivity) _

end CompletedCrossnormTensor

end CompletedCrossnormTensorMap

end PaperLib.TensorProduct
