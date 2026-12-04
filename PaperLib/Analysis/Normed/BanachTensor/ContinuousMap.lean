module

public import PaperLib.Analysis.Normed.Crossnorm
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Injective Tensor Products of Spaces of Continuous Functions

On compact spaces `K₁` and `K₂` over `𝕜` (`ℝ` or `ℂ`), `(f, g) ↦ ((x, y) ↦ f x * g y)` lifts to
`PaperLib.ContinuousMap.prodTensorLM : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜) →ₗ[𝕜] C(K₁ × K₂, 𝕜)` whose supremum
norm equals `TensorProduct.injectiveSeminorm 𝕜 C(K₁, 𝕜) C(K₂, 𝕜)`. When `K₁, K₂` are also
Hausdorff, its range is a point-separating `𝕜`-star-subalgebra of `C(K₁ × K₂, 𝕜)`, hence dense by
Stone–Weierstrass, yielding `PaperLib.CompletedInjectiveTensor.continuousMapEquiv :`
`CompletedInjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) ≃ₗᵢ[𝕜] C(K₁ × K₂, 𝕜)`.

We also prove the Grothendieck–Nachbin crossnorm lower bound on `C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)` and
exhibit a concrete Hadamard tensor on `C(Fin 2, ℝ) ⊗[ℝ] C(Fin 2, ℝ)` separating the injective and
projective norms (`ε = 1 < 2 = π`).

## Main declarations

- `PaperLib.ContinuousMap.prodTensorBil`, `PaperLib.ContinuousMap.prodTensorLM`,
  `PaperLib.ContinuousMap.norm_prodTensorLM_eq_injectiveSeminorm`: bilinear/linear product maps
  and injective-seminorm isometry.
- `PaperLib.ContinuousMap.prodTensorStarSubalgebra`,
  `PaperLib.ContinuousMap.prodTensorStarSubalgebra_separatesPoints`,
  `PaperLib.ContinuousMap.prodTensorStarSubalgebra_topologicalClosure_eq_top`,
  `PaperLib.ContinuousMap.denseRange_prodTensorLM`: star-subalgebra structure, Urysohn separation,
  and Stone–Weierstrass density.
- `PaperLib.InjectiveTensor.toContinuousMapProd`,
  `PaperLib.CompletedInjectiveTensor.toContinuousMapProd`,
  `PaperLib.CompletedInjectiveTensor.continuousMapEquiv`: isometric embedding and identification
  `CompletedInjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) ≃ₗᵢ[𝕜] C(K₁ × K₂, 𝕜)`.
- `PaperLib.TensorProduct.injectiveSeminorm_le_of_isCrossSeminorm_continuousMap`,
  `PaperLib.TensorProduct.isReasonableCrossnorm_of_isCrossSeminorm_continuousMap`: crossnorm lower
  bound and reasonable-crossnorm characterization on `C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)`.
- `PaperLib.TensorProduct.hadamardFinTwoContinuousMap`,
  `PaperLib.TensorProduct.hadamardFinTwoContinuousMap_def`,
  `PaperLib.TensorProduct.injectiveSeminorm_hadamardFinTwoContinuousMap`,
  `PaperLib.TensorProduct.projectiveSeminorm_hadamardFinTwoContinuousMap`: concrete Hadamard tensor
  on `K₁ = K₂ = Fin 2` with `ε = 1 < 2 = π`.

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002, §§3.1–3.2, 6.1.
-/

public section

open scoped TensorProduct

namespace PaperLib.ContinuousMap

open _root_.ContinuousMap

private def ofRealMap {𝕜 K : Type*} [RCLike 𝕜] [TopologicalSpace K] (f : C(K, ℝ)) : C(K, 𝕜) :=
  ⟨fun x ↦ (f x : 𝕜), RCLike.continuous_ofReal.comp f.continuous⟩

private lemma ofRealMap_apply {𝕜 K : Type*} [RCLike 𝕜] [TopologicalSpace K]
    (f : C(K, ℝ)) (x : K) : ofRealMap (𝕜 := 𝕜) f x = (f x : 𝕜) := (rfl)

/-! ### Canonical Product Map on `C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)` -/

section BilinearAndLinear

variable {𝕜 K₁ K₂ : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜]
  [TopologicalSpace K₁] [TopologicalSpace K₂]

/-- The canonical `𝕜`-bilinear map sending `(f, g)` to `(x, y) ↦ f x * g y` in `C(K₁ × K₂, 𝕜)`. -/
noncomputable def prodTensorBil : C(K₁, 𝕜) →ₗ[𝕜] C(K₂, 𝕜) →ₗ[𝕜] C(K₁ × K₂, 𝕜) where
  toFun f :=
    { toFun := fun g ↦ ⟨fun p ↦ f p.1 * g p.2,
        (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩
      map_add' := fun g₁ g₂ ↦ by ext p; simp [mul_add]
      map_smul' := fun c g ↦ by ext p; simp [mul_left_comm] }
  map_add' f₁ f₂ := by ext g p; simp [add_mul]
  map_smul' c f := by ext g p; simp [mul_assoc]

/-- Defining equation for `PaperLib.ContinuousMap.prodTensorBil`. -/
theorem prodTensorBil_def (f : C(K₁, 𝕜)) (g : C(K₂, 𝕜)) :
    prodTensorBil f g =
      ⟨fun p ↦ f p.1 * g p.2,
        (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩ := (rfl)

/-- Pointwise evaluation of `PaperLib.ContinuousMap.prodTensorBil`. -/
@[simp, grind =]
theorem prodTensorBil_apply (f : C(K₁, 𝕜)) (g : C(K₂, 𝕜)) (p : K₁ × K₂) :
    prodTensorBil f g p = f p.1 * g p.2 := (rfl)

/-- The canonical `𝕜`-linear map `C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜) →ₗ[𝕜] C(K₁ × K₂, 𝕜)` sending `f ⊗ₜ g`
to `(x, y) ↦ f x * g y`. -/
noncomputable def prodTensorLM : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜) →ₗ[𝕜] C(K₁ × K₂, 𝕜) :=
  TensorProduct.lift prodTensorBil

/-- Defining equation for `PaperLib.ContinuousMap.prodTensorLM`. -/
theorem prodTensorLM_def :
    (prodTensorLM : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜) →ₗ[𝕜] C(K₁ × K₂, 𝕜)) =
      TensorProduct.lift prodTensorBil := (rfl)

/-- Evaluation of `PaperLib.ContinuousMap.prodTensorLM` on a pure tensor `f ⊗ₜ g`. -/
@[simp, grind =]
theorem prodTensorLM_tmul (f : C(K₁, 𝕜)) (g : C(K₂, 𝕜)) :
    prodTensorLM (f ⊗ₜ[𝕜] g) = prodTensorBil f g := (rfl)

end BilinearAndLinear

section NormIdentity

variable {𝕜 K₁ K₂ : Type*} [RCLike 𝕜]
  [TopologicalSpace K₁] [CompactSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂]

private lemma norm_evalCLM_le {K : Type*} [TopologicalSpace K] [CompactSpace K] (x : K) :
    ‖(evalCLM 𝕜 x : StrongDual 𝕜 C(K, 𝕜))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul, evalCLM_apply] using f.norm_coe_le_norm x

private lemma prodTensorLM_apply_eq_evalCLM (u : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)) (x : K₁) (y : K₂) :
    prodTensorLM u (x, y) =
      evalCLM 𝕜 y (TensorProduct.contractStrongDual 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) u (evalCLM 𝕜 x)) := by
  induction u <;> simp [*]

private noncomputable def sliceAt (u : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)) (y : K₂) : C(K₁, 𝕜) :=
  ⟨fun x ↦ prodTensorLM u (x, y),
    (prodTensorLM u).continuous.comp (continuous_id.prodMk continuous_const)⟩

private lemma contractStrongDual_apply_apply_eq_slice (u : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜))
    (φ : StrongDual 𝕜 C(K₁, 𝕜)) (y : K₂) :
    TensorProduct.contractStrongDual 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) u φ y = φ (sliceAt u y) := by
  induction u with
  | tmul f g =>
    have hs : sliceAt (f ⊗ₜ[𝕜] g) y = g y • f := by ext x; simp [sliceAt, mul_comm]
    rw [hs, TensorProduct.contractStrongDual_tmul, _root_.ContinuousMap.smul_apply,
      smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
  | add u₁ u₂ hu₁ hu₂ =>
    have ha : sliceAt (u₁ + u₂) y = sliceAt u₁ y + sliceAt u₂ y := by ext x; simp [sliceAt]
    rw [ha, map_add, _root_.add_apply, _root_.ContinuousMap.add_apply, hu₁, hu₂, map_add]

/-- The uniform norm of `PaperLib.ContinuousMap.prodTensorLM u` on `C(K₁ × K₂, 𝕜)` equals the
injective seminorm `TensorProduct.injectiveSeminorm 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) u`. -/
@[grind =]
theorem norm_prodTensorLM_eq_injectiveSeminorm (u : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)) :
    ‖prodTensorLM u‖ = TensorProduct.injectiveSeminorm 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) u := by
  refine le_antisymm ?_ ?_
  · rw [_root_.ContinuousMap.norm_le _ (apply_nonneg _ u)]; rintro ⟨x, y⟩
    rw [prodTensorLM_apply_eq_evalCLM]
    exact (TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg _ u)).1 le_rfl
      (evalCLM 𝕜 x) (evalCLM 𝕜 y) (norm_evalCLM_le x) (norm_evalCLM_le y)
  · rw [TensorProduct.injectiveSeminorm_le_iff_forall_norm_contractStrongDual_le (norm_nonneg _)]
    intro φ hφ; rw [_root_.ContinuousMap.norm_le _ (norm_nonneg _)]; intro y
    have hslice : ‖sliceAt u y‖ ≤ ‖prodTensorLM u‖ := by
      rw [_root_.ContinuousMap.norm_le _ (norm_nonneg _)]
      exact fun x ↦ (prodTensorLM u).norm_coe_le_norm (x, y)
    rw [contractStrongDual_apply_apply_eq_slice]
    calc ‖φ (sliceAt u y)‖ ≤ ‖φ‖ * ‖sliceAt u y‖ := φ.le_opNorm _
      _ ≤ 1 * ‖prodTensorLM u‖ := by gcongr
      _ = ‖prodTensorLM u‖ := one_mul _

end NormIdentity

/-! ### Star-Subalgebra Structure and Stone–Weierstrass Density -/

section StoneWeierstrass

variable {𝕜 K₁ K₂ : Type*} [RCLike 𝕜] [TopologicalSpace K₁] [TopologicalSpace K₂]

/-- The range of `PaperLib.ContinuousMap.prodTensorLM` inside `C(K₁ × K₂, 𝕜)` as a
`𝕜`-star-subalgebra. -/
noncomputable def prodTensorStarSubalgebra : StarSubalgebra 𝕜 C(K₁ × K₂, 𝕜) where
  carrier := Set.range (prodTensorLM : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜) →ₗ[𝕜] C(K₁ × K₂, 𝕜))
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    induction u generalizing v with
    | tmul f₁ g₁ =>
      induction v with
      | tmul f₂ g₂ => exact ⟨(f₁ * f₂) ⊗ₜ[𝕜] (g₁ * g₂), by ext p; simp [mul_mul_mul_comm]⟩
      | add v₁ v₂ hv₁ hv₂ =>
        obtain ⟨w₁, hw₁⟩ := hv₁; obtain ⟨w₂, hw₂⟩ := hv₂
        exact ⟨w₁ + w₂, by simp [hw₁, hw₂, mul_add]⟩
    | add u₁ u₂ hu₁ hu₂ =>
      obtain ⟨w₁, hw₁⟩ := hu₁ v; obtain ⟨w₂, hw₂⟩ := hu₂ v
      exact ⟨w₁ + w₂, by simp [hw₁, hw₂, add_mul]⟩
  one_mem' := ⟨(1 : C(K₁, 𝕜)) ⊗ₜ[𝕜] (1 : C(K₂, 𝕜)), by ext p; simp⟩
  add_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, map_add _ u v⟩
  zero_mem' := ⟨0, map_zero _⟩
  algebraMap_mem' r := ⟨(r • (1 : C(K₁, 𝕜))) ⊗ₜ[𝕜] (1 : C(K₂, 𝕜)), by ext p; simp⟩
  star_mem' := by
    rintro _ ⟨u, rfl⟩
    induction u with
    | tmul f g => exact ⟨star f ⊗ₜ[𝕜] star g, by ext p; simp⟩
    | add u₁ u₂ hu₁ hu₂ =>
      obtain ⟨w₁, hw₁⟩ := hu₁; obtain ⟨w₂, hw₂⟩ := hu₂; exact ⟨w₁ + w₂, by simp [hw₁, hw₂]⟩

/-- Underlying set of `PaperLib.ContinuousMap.prodTensorStarSubalgebra`. -/
theorem coe_prodTensorStarSubalgebra :
    (prodTensorStarSubalgebra (𝕜 := 𝕜) (K₁ := K₁) (K₂ := K₂) : Set C(K₁ × K₂, 𝕜)) =
      Set.range (prodTensorLM : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜) →ₗ[𝕜] C(K₁ × K₂, 𝕜)) := (rfl)

/-- Membership in `prodTensorStarSubalgebra` characterizes `Set.range prodTensorLM`. -/
theorem mem_prodTensorStarSubalgebra_iff (F : C(K₁ × K₂, 𝕜)) :
    F ∈ prodTensorStarSubalgebra (𝕜 := 𝕜) (K₁ := K₁) (K₂ := K₂) ↔
      ∃ u : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜), prodTensorLM u = F := Iff.rfl

/-- For compact Hausdorff `K₁, K₂`, `prodTensorStarSubalgebra` separates points of `K₁ × K₂`. -/
theorem prodTensorStarSubalgebra_separatesPoints
    [CompactSpace K₁] [T2Space K₁] [CompactSpace K₂] [T2Space K₂] :
    (prodTensorStarSubalgebra (𝕜 := 𝕜) (K₁ := K₁) (K₂ := K₂)).SeparatesPoints := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hpq
  by_cases hx : x₁ = x₂
  · obtain ⟨g₀, hg₀, hg₁, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := y₁)) (isClosed_singleton (x := y₂))
      (Set.disjoint_singleton.2 fun h ↦ hpq (Prod.ext hx h))
    exact ⟨_, ⟨prodTensorLM ((1 : C(K₁, 𝕜)) ⊗ₜ[𝕜] ofRealMap g₀), ⟨_, rfl⟩, rfl⟩,
      by simp [ofRealMap_apply, hg₀ rfl, hg₁ rfl]⟩
  · obtain ⟨f₀, hf₀, hf₁, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x₁)) (isClosed_singleton (x := x₂)) (Set.disjoint_singleton.2 hx)
    exact ⟨_, ⟨prodTensorLM (ofRealMap f₀ ⊗ₜ[𝕜] (1 : C(K₂, 𝕜))), ⟨_, rfl⟩, rfl⟩,
      by simp [ofRealMap_apply, hf₀ rfl, hf₁ rfl]⟩

/-- By Stone–Weierstrass, the closure of `PaperLib.ContinuousMap.prodTensorStarSubalgebra` is
`⊤`. -/
theorem prodTensorStarSubalgebra_topologicalClosure_eq_top
    [CompactSpace K₁] [T2Space K₁] [CompactSpace K₂] [T2Space K₂] :
    (prodTensorStarSubalgebra (𝕜 := 𝕜) (K₁ := K₁) (K₂ := K₂)).topologicalClosure = ⊤ :=
  starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    prodTensorStarSubalgebra_separatesPoints

/-- The image of `prodTensorLM` is dense in `C(K₁ × K₂, 𝕜)` for compact Hausdorff `K₁, K₂`. -/
theorem denseRange_prodTensorLM [CompactSpace K₁] [T2Space K₁] [CompactSpace K₂] [T2Space K₂] :
    DenseRange (prodTensorLM : C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜) →ₗ[𝕜] C(K₁ × K₂, 𝕜)) := by
  rw [denseRange_iff_closure_range, ← coe_prodTensorStarSubalgebra,
    ← StarSubalgebra.topologicalClosure_coe, prodTensorStarSubalgebra_topologicalClosure_eq_top]
  rfl

end StoneWeierstrass

end PaperLib.ContinuousMap

/-! ### Isometric Embedding and Identification of `C(K₁, 𝕜) ⊗̂ε C(K₂, 𝕜)` -/

namespace PaperLib.InjectiveTensor

open TauCeti.InjectiveTensor

section Compact

variable (𝕜 K₁ K₂ : Type*) [RCLike 𝕜]
  [TopologicalSpace K₁] [CompactSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂]

/-- The canonical linear isometric embedding `TauCeti.InjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) →ₗᵢ[𝕜]
C(K₁ × K₂, 𝕜)` sending `f ⊗ₜ g` to `(x, y) ↦ f x * g y`. -/
noncomputable def toContinuousMapProd :
    TauCeti.InjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) →ₗᵢ[𝕜] C(K₁ × K₂, 𝕜) where
  toLinearMap := ContinuousMap.prodTensorLM ∘ₗ (linearEquiv 𝕜 C(K₁, 𝕜) C(K₂, 𝕜)).toLinearMap
  norm_map' u := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, linearEquiv_apply, norm_def] using
      ContinuousMap.norm_prodTensorLM_eq_injectiveSeminorm u.toTensorProduct

/-- Evaluating `PaperLib.InjectiveTensor.toContinuousMapProd` applies
`PaperLib.ContinuousMap.prodTensorLM`. -/
@[simp]
theorem toContinuousMapProd_apply (u : TauCeti.InjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜)) :
    toContinuousMapProd 𝕜 K₁ K₂ u = ContinuousMap.prodTensorLM u.toTensorProduct := by
  simp [toContinuousMapProd]

end Compact

end PaperLib.InjectiveTensor

namespace PaperLib.CompletedInjectiveTensor

open TauCeti.CompletedInjectiveTensor

section Compact

variable (𝕜 K₁ K₂ : Type*) [RCLike 𝕜]
  [TopologicalSpace K₁] [CompactSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂]

/-- Extension of `PaperLib.InjectiveTensor.toContinuousMapProd` to
`TauCeti.CompletedInjectiveTensor`. -/
noncomputable def toContinuousMapProd :
    TauCeti.CompletedInjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) →ₗᵢ[𝕜] C(K₁ × K₂, 𝕜) :=
  (PaperLib.InjectiveTensor.toContinuousMapProd 𝕜 K₁ K₂).fromCompletion

/-- On algebraic injective tensors, `PaperLib.CompletedInjectiveTensor.toContinuousMapProd` agrees
with `PaperLib.InjectiveTensor.toContinuousMapProd`. -/
@[simp]
theorem toContinuousMapProd_coe (u : TauCeti.InjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜)) :
    toContinuousMapProd 𝕜 K₁ K₂ u = PaperLib.InjectiveTensor.toContinuousMapProd 𝕜 K₁ K₂ u :=
  LinearIsometry.fromCompletion_apply_coe _ u

/-- For compact Hausdorff `K₁, K₂`, `PaperLib.CompletedInjectiveTensor.toContinuousMapProd` is
surjective. -/
theorem surjective_toContinuousMapProd [T2Space K₁] [T2Space K₂] :
    Function.Surjective (toContinuousMapProd 𝕜 K₁ K₂) := by
  have hsub : Set.range (ContinuousMap.prodTensorLM :
      C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜) →ₗ[𝕜] C(K₁ × K₂, 𝕜)) ⊆
      Set.range (toContinuousMapProd 𝕜 K₁ K₂) := by
    rintro _ ⟨u, rfl⟩; exact ⟨(⟨u⟩ : TauCeti.InjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜)), by simp⟩
  have hclosure := closure_minimal hsub
    (toContinuousMapProd 𝕜 K₁ K₂).isometry.isClosedEmbedding.isClosed_range
  rw [ContinuousMap.denseRange_prodTensorLM.closure_range] at hclosure
  exact Set.range_eq_univ.1 (Set.eq_univ_of_univ_subset hclosure)

/-- The canonical isometric isomorphism
`TauCeti.CompletedInjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) ≃ₗᵢ[𝕜] C(K₁ × K₂, 𝕜)` for compact Hausdorff
`K₁, K₂`. -/
noncomputable def continuousMapEquiv [T2Space K₁] [T2Space K₂] :
    TauCeti.CompletedInjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) ≃ₗᵢ[𝕜] C(K₁ × K₂, 𝕜) :=
  LinearIsometryEquiv.ofSurjective (toContinuousMapProd 𝕜 K₁ K₂)
    (surjective_toContinuousMapProd 𝕜 K₁ K₂)

variable {𝕜 K₁ K₂}

/-- Forgetting the equivalence of `continuousMapEquiv` recovers `toContinuousMapProd`. -/
theorem continuousMapEquiv_toLinearIsometry [T2Space K₁] [T2Space K₂] :
    (continuousMapEquiv 𝕜 K₁ K₂).toLinearIsometry = toContinuousMapProd 𝕜 K₁ K₂ := by
  ext u; simp [continuousMapEquiv]

/-- On an algebraic injective tensor `u`, `continuousMapEquiv` agrees with
`PaperLib.InjectiveTensor.toContinuousMapProd`. -/
@[simp]
theorem continuousMapEquiv_coe [T2Space K₁] [T2Space K₂]
    (u : TauCeti.InjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜)) :
    continuousMapEquiv 𝕜 K₁ K₂ u = PaperLib.InjectiveTensor.toContinuousMapProd 𝕜 K₁ K₂ u := by
  simp [continuousMapEquiv]

/-- Evaluation of `PaperLib.CompletedInjectiveTensor.continuousMapEquiv` on `⟨f ⊗ₜ g⟩`. -/
theorem continuousMapEquiv_coe_tmul [T2Space K₁] [T2Space K₂] (f : C(K₁, 𝕜)) (g : C(K₂, 𝕜)) :
    continuousMapEquiv 𝕜 K₁ K₂
        (⟨f ⊗ₜ[𝕜] g⟩ : TauCeti.InjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜)) =
      ContinuousMap.prodTensorBil f g := by simp

/-- The inverse of `continuousMapEquiv` sends `PaperLib.ContinuousMap.prodTensorBil f g` to
`⟨f ⊗ₜ g⟩`. -/
@[simp]
theorem continuousMapEquiv_symm_prodTensorBil [T2Space K₁] [T2Space K₂]
    (f : C(K₁, 𝕜)) (g : C(K₂, 𝕜)) :
    (continuousMapEquiv 𝕜 K₁ K₂).symm (ContinuousMap.prodTensorBil f g) =
      (⟨f ⊗ₜ[𝕜] g⟩ : TauCeti.InjectiveTensor 𝕜 C(K₁, 𝕜) C(K₂, 𝕜)) := by
  apply (continuousMapEquiv 𝕜 K₁ K₂).injective; simp

end Compact

end PaperLib.CompletedInjectiveTensor

/-! ### Crossnorm Lower Bound on `C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)` -/

namespace PaperLib.TensorProduct

open _root_.TensorProduct

section CrossnormLowerBound

open PaperLib.ContinuousMap (ofRealMap ofRealMap_apply)

private lemma exists_dual_apply_eq_one_le_seminorm {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (α : Seminorm 𝕜 E) {z₀ : E} (hz₀ : α z₀ = 1) :
    ∃ Λ : Module.Dual 𝕜 E, Λ z₀ = 1 ∧ ∀ w : E, ‖Λ w‖ ≤ α w := by
  have hne : z₀ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hz₀; exact zero_ne_one hz₀
  let f₀ : Module.Dual 𝕜 (𝕜 ∙ z₀) := (LinearEquiv.coord 𝕜 E z₀ hne).toLinearMap
  have hdom : ∀ x : 𝕜 ∙ z₀, ‖f₀ x‖ ≤ α x := fun x ↦ le_of_eq <| by
    calc ‖f₀ x‖ = ‖LinearEquiv.coord 𝕜 E z₀ hne x‖ * α z₀ := by rw [hz₀, mul_one]; rfl
      _ = α (LinearEquiv.coord 𝕜 E z₀ hne x • z₀) := (map_smul_eq_mul α _ z₀).symm
      _ = α (x : E) := by rw [LinearEquiv.coord_apply_smul]
  obtain ⟨Λ, hΛ_ext, hΛ_dom⟩ := Module.Dual.exists_extension_of_le_seminorm (𝕜 ∙ z₀) f₀ hdom
  exact ⟨Λ, (by simpa [f₀, LinearEquiv.coord_self] using hΛ_ext ⟨z₀,
    Submodule.mem_span_singleton_self z₀⟩), hΛ_dom⟩

private lemma eq_zero_of_forall_norm_one_add_mul_le_one {𝕜 : Type*} [RCLike 𝕜]
    {z : 𝕜} {r : ℝ} (hr : 0 < r) (hz : ∀ c : 𝕜, ‖c‖ = r → ‖1 + c * z‖ ≤ 1) : z = 0 := by
  by_contra hne; have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hne
  let c : 𝕜 := ((r / ‖z‖ : ℝ) : 𝕜) * star z
  have hcnorm : ‖c‖ = r := by
    simp only [c, norm_mul, RCLike.norm_ofReal, norm_star, abs_of_pos (div_pos hr hznorm)]
    exact div_mul_cancel₀ r hznorm.ne'
  have hcz : c * z = ((r * ‖z‖ : ℝ) : 𝕜) := by
    calc c * z = ((r / ‖z‖ : ℝ) : 𝕜) * (starRingEnd 𝕜 z * z) := by
          simp [c, mul_assoc, RCLike.star_def]
      _ = ((r / ‖z‖ * ‖z‖ ^ 2 : ℝ) : 𝕜) := by
          rw [RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      _ = ((r * ‖z‖ : ℝ) : 𝕜) := by congr 1; field_simp [hznorm.ne']
  have hle := hz c hcnorm
  rw [hcz, ← RCLike.ofReal_one, ← RCLike.ofReal_add, RCLike.norm_ofReal,
    abs_of_pos (by positivity)] at hle; nlinarith

private lemma inv_add_one_mul_le (x : ℝ) (hx : 0 ≤ x) : (x + 1)⁻¹ * x ≤ 1 :=
  (inv_mul_le_iff₀ (by positivity)).2 (by linarith)

section PeakFunctions

variable {𝕜 K : Type*} [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K]

private lemma norm_ofRealMap_eq_one {h₀ : C(K, ℝ)} {x₀ : K}
    (hh₀ : ∀ x, h₀ x ∈ Set.Icc (0 : ℝ) 1) (hx₀ : h₀ x₀ = 1) :
    ‖ofRealMap (𝕜 := 𝕜) h₀‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [_root_.ContinuousMap.norm_le _ zero_le_one]; intro x; have h01 := hh₀ x
    simpa [ofRealMap_apply, RCLike.norm_ofReal, abs_of_nonneg h01.1] using h01.2
  · simpa [ofRealMap_apply, hx₀] using (ofRealMap (𝕜 := 𝕜) h₀).norm_coe_le_norm x₀

private lemma norm_peak_add_smul_one_sub_mul_le {h₀ : C(K, ℝ)}
    (hh₀ : ∀ x, h₀ x ∈ Set.Icc (0 : ℝ) 1) (φ : C(K, 𝕜)) {c : 𝕜} (hc : ‖c‖ * ‖φ‖ ≤ 1) :
    ‖ofRealMap (𝕜 := 𝕜) h₀ + c • ((1 - ofRealMap (𝕜 := 𝕜) h₀) * φ)‖ ≤ 1 := by
  rw [_root_.ContinuousMap.norm_le _ zero_le_one]; intro x; have h01 := hh₀ x
  rw [show (ofRealMap (𝕜 := 𝕜) h₀ + c • ((1 - ofRealMap (𝕜 := 𝕜) h₀) * φ)) x =
      (h₀ x : 𝕜) + ((1 - h₀ x : ℝ) : 𝕜) * (c * φ x) by
    simp [ofRealMap_apply, RCLike.ofReal_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg h01.1,
    abs_of_nonneg (sub_nonneg.2 h01.2)]
  have hcf := (mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm x) (norm_nonneg c)).trans hc
  nlinarith [sub_nonneg.2 h01.2]

private lemma norm_one_sub_peak_mul_le {h₀ : C(K, ℝ)}
    (hh₀ : ∀ x, h₀ x ∈ Set.Icc (0 : ℝ) 1) (φ : C(K, 𝕜)) :
    ‖(1 - ofRealMap (𝕜 := 𝕜) h₀) * φ‖ ≤ ‖φ‖ := by
  rw [_root_.ContinuousMap.norm_le _ (norm_nonneg _)]; intro x; have h01 := hh₀ x
  simp only [_root_.ContinuousMap.mul_apply, _root_.ContinuousMap.sub_apply,
    _root_.ContinuousMap.one_apply, ofRealMap_apply]
  rw [norm_mul, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
    abs_of_nonneg (sub_nonneg.2 h01.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h01.1])).trans (φ.norm_coe_le_norm x)

private lemma norm_peak_mul_sub_const_le {U : Set K} {h₀ : C(K, ℝ)}
    (hh₀ : ∀ x, h₀ x ∈ Set.Icc (0 : ℝ) 1) (hU : Set.EqOn h₀ 0 Uᶜ)
    {ε : ℝ} (hε : 0 ≤ ε) (f : C(K, 𝕜)) (x₀ : K) (hfU : ∀ x ∈ U, ‖f x - f x₀‖ < ε) :
    ‖ofRealMap (𝕜 := 𝕜) h₀ * (f - _root_.ContinuousMap.const K (f x₀))‖ ≤ ε := by
  rw [_root_.ContinuousMap.norm_le _ hε]; intro x; have h01 := hh₀ x
  simp only [_root_.ContinuousMap.mul_apply, _root_.ContinuousMap.sub_apply, ofRealMap_apply,
    _root_.ContinuousMap.const_apply]
  by_cases hx : x ∈ U
  · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg h01.1]
    exact (mul_le_mul h01.2 (hfU x hx).le (norm_nonneg _) zero_le_one).trans (one_mul ε).le
  · simpa [hU hx] using hε

end PeakFunctions

private lemma dual_vanish_cross_peak {𝕜 K₁ K₂ : Type*} [RCLike 𝕜]
    [TopologicalSpace K₁] [CompactSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂]
    {α : Seminorm 𝕜 (C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜))} (hα : IsCrossSeminorm α)
    {h₁₀ : C(K₁, ℝ)} {h₂₀ : C(K₂, ℝ)}
    (hh₁₀ : ∀ x, h₁₀ x ∈ Set.Icc (0 : ℝ) 1) (hh₂₀ : ∀ y, h₂₀ y ∈ Set.Icc (0 : ℝ) 1)
    (hh₁ : ‖ofRealMap (𝕜 := 𝕜) h₁₀‖ = 1) (hh₂ : ‖ofRealMap (𝕜 := 𝕜) h₂₀‖ = 1)
    (Λ : Module.Dual 𝕜 (C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)))
    (hΛ_one : Λ (ofRealMap (𝕜 := 𝕜) h₁₀ ⊗ₜ[𝕜] ofRealMap (𝕜 := 𝕜) h₂₀) = 1)
    (hΛ_dom : ∀ w, ‖Λ w‖ ≤ α w) :
    let h₁ := ofRealMap (𝕜 := 𝕜) h₁₀; let h₂ := ofRealMap (𝕜 := 𝕜) h₂₀
    (∀ φ : C(K₁, 𝕜), Λ (((1 - h₁) * φ) ⊗ₜ[𝕜] h₂) = 0) ∧
    (∀ ψ : C(K₂, 𝕜), Λ (h₁ ⊗ₜ[𝕜] ((1 - h₂) * ψ)) = 0) ∧
    (∀ (φ : C(K₁, 𝕜)) (ψ : C(K₂, 𝕜)), Λ (((1 - h₁) * φ) ⊗ₜ[𝕜] ((1 - h₂) * ψ)) = 0) := by
  intro h₁ h₂
  have hbound (a : C(K₁, 𝕜)) (b : C(K₂, 𝕜)) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖Λ (a ⊗ₜ[𝕜] b)‖ ≤ 1 := (hΛ_dom _).trans <| by
    simpa [isCrossSeminorm_iff.1 hα a b] using mul_le_mul ha hb (norm_nonneg b) zero_le_one
  have hA (φ : C(K₁, 𝕜)) : Λ (((1 - h₁) * φ) ⊗ₜ[𝕜] h₂) = 0 :=
    eq_zero_of_forall_norm_one_add_mul_le_one (r := (‖φ‖ + 1)⁻¹) (inv_pos.2 (by positivity))
      fun c hc ↦ (show 1 + c * Λ (((1 - h₁) * φ) ⊗ₜ[𝕜] h₂) =
          Λ ((h₁ + c • ((1 - h₁) * φ)) ⊗ₜ[𝕜] h₂) by
        rw [_root_.TensorProduct.add_tmul, ← _root_.TensorProduct.smul_tmul', map_add, map_smul,
          smul_eq_mul, hΛ_one]) ▸ hbound _ _ (norm_peak_add_smul_one_sub_mul_le hh₁₀ φ
            (hc ▸ inv_add_one_mul_le _ (norm_nonneg φ))) hh₂.le
  have hB (ψ : C(K₂, 𝕜)) : Λ (h₁ ⊗ₜ[𝕜] ((1 - h₂) * ψ)) = 0 :=
    eq_zero_of_forall_norm_one_add_mul_le_one (r := (‖ψ‖ + 1)⁻¹) (inv_pos.2 (by positivity))
      fun c hc ↦ (show 1 + c * Λ (h₁ ⊗ₜ[𝕜] ((1 - h₂) * ψ)) =
          Λ (h₁ ⊗ₜ[𝕜] (h₂ + c • ((1 - h₂) * ψ))) by
        rw [_root_.TensorProduct.tmul_add, _root_.TensorProduct.tmul_smul, map_add, map_smul,
          smul_eq_mul, hΛ_one]) ▸ hbound _ _ hh₁.le (norm_peak_add_smul_one_sub_mul_le hh₂₀ ψ
            (hc ▸ inv_add_one_mul_le _ (norm_nonneg ψ)))
  refine ⟨hA, hB, fun φ ψ ↦ ?_⟩
  let r₁ := (‖φ‖ + 1)⁻¹; let r₂ := (‖ψ‖ + 1)⁻¹
  have hr₂ : 0 < r₂ := inv_pos.2 (by positivity)
  refine eq_zero_of_forall_norm_one_add_mul_le_one (r := r₁ * r₂)
    (mul_pos (inv_pos.2 (by positivity)) hr₂) fun c hc ↦ ?_
  let c₁ : 𝕜 := c * ((r₂⁻¹ : ℝ) : 𝕜); let c₂ : 𝕜 := (r₂ : 𝕜)
  have hc₁ : ‖c₁‖ * ‖φ‖ ≤ 1 := (show ‖c₁‖ = r₁ by
    simp only [c₁, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr₂), hc]
    rw [mul_assoc, mul_inv_cancel₀ hr₂.ne', mul_one]) ▸ inv_add_one_mul_le _ (norm_nonneg φ)
  have hc₂ : ‖c₂‖ * ‖ψ‖ ≤ 1 :=
    (show ‖c₂‖ = r₂ by simp only [c₂, RCLike.norm_ofReal, abs_of_pos hr₂]) ▸
      inv_add_one_mul_le _ (norm_nonneg ψ)
  have heq : 1 + c * Λ (((1 - h₁) * φ) ⊗ₜ[𝕜] ((1 - h₂) * ψ)) =
      Λ ((h₁ + c₁ • ((1 - h₁) * φ)) ⊗ₜ[𝕜] (h₂ + c₂ • ((1 - h₂) * ψ))) := by
    have hc₁₂ : c₁ * c₂ = c := by
      simp only [c₁, c₂, mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr₂.ne',
        RCLike.ofReal_one, mul_one]
    rw [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add,
      _root_.TensorProduct.tmul_add, ← _root_.TensorProduct.smul_tmul',
      _root_.TensorProduct.tmul_smul, _root_.TensorProduct.tmul_smul,
      ← _root_.TensorProduct.smul_tmul', smul_smul, map_add, map_add, map_add, map_smul, map_smul,
      map_smul, hA φ, hB ψ, mul_comm c₂ c₁, hc₁₂, show Λ (h₁ ⊗ₜ[𝕜] h₂) = 1 from hΛ_one]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
  exact heq ▸ hbound _ _ (norm_peak_add_smul_one_sub_mul_le hh₁₀ φ hc₁)
    (norm_peak_add_smul_one_sub_mul_le hh₂₀ ψ hc₂)

private lemma norm_sub_dual_tmul_le {𝕜 K₁ K₂ : Type*} [RCLike 𝕜]
    [TopologicalSpace K₁] [CompactSpace K₁] [TopologicalSpace K₂] [CompactSpace K₂]
    {α : Seminorm 𝕜 (C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜))} (hα : IsCrossSeminorm α)
    {h₁ : C(K₁, 𝕜)} {h₂ : C(K₂, 𝕜)} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1)
    {Λ : Module.Dual 𝕜 (C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜))} (hΛ_one : Λ (h₁ ⊗ₜ[𝕜] h₂) = 1)
    (hΛ_dom : ∀ w, ‖Λ w‖ ≤ α w) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {x₀ : K₁} {y₀ : K₂} (f : C(K₁, 𝕜)) (g : C(K₂, 𝕜))
    (hA : Λ (((1 - h₁) * f) ⊗ₜ[𝕜] h₂) = 0) (hB : Λ (h₁ ⊗ₜ[𝕜] ((1 - h₂) * g)) = 0)
    (hC : Λ (((1 - h₁) * f) ⊗ₜ[𝕜] ((1 - h₂) * g)) = 0)
    (hf₂ : ‖h₁ * (f - _root_.ContinuousMap.const K₁ (f x₀))‖ ≤ ε)
    (hg₂ : ‖h₂ * (g - _root_.ContinuousMap.const K₂ (g y₀))‖ ≤ ε)
    (hf₃ : ‖(1 - h₁) * f‖ ≤ ‖f‖) (hg₃ : ‖(1 - h₂) * g‖ ≤ ‖g‖) :
    ‖f x₀ * g y₀ - Λ (f ⊗ₜ[𝕜] g)‖ ≤ (2 * ‖f‖ + 2 * ‖g‖ + 1) * ε := by
  let f₁ := f x₀ • h₁; let f₂ := h₁ * (f - _root_.ContinuousMap.const K₁ (f x₀))
  let f₃ := (1 - h₁) * f
  let g₁ := g y₀ • h₂; let g₂ := h₂ * (g - _root_.ContinuousMap.const K₂ (g y₀))
  let g₃ := (1 - h₂) * g
  have hf_eq : f = f₁ + f₂ + f₃ := by ext x; simp [f₁, f₂, f₃]; ring
  have hg_eq : g = g₁ + g₂ + g₃ := by ext y; simp [g₁, g₂, g₃]; ring
  have hf₁ : ‖f₁‖ ≤ ‖f‖ := by rw [norm_smul, hh₁, mul_one]; exact f.norm_coe_le_norm x₀
  have hg₁ : ‖g₁‖ ≤ ‖g‖ := by rw [norm_smul, hh₂, mul_one]; exact g.norm_coe_le_norm y₀
  have hΛ_expand : Λ (f ⊗ₜ[𝕜] g) = f x₀ * g y₀ + (Λ (f₁ ⊗ₜ[𝕜] g₂) + Λ (f₂ ⊗ₜ[𝕜] g₁) +
      Λ (f₂ ⊗ₜ[𝕜] g₂) + Λ (f₂ ⊗ₜ[𝕜] g₃) + Λ (f₃ ⊗ₜ[𝕜] g₂)) := by
    conv_lhs => rw [hf_eq, hg_eq]
    simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add]
    have h11 : Λ (f₁ ⊗ₜ[𝕜] g₁) = f x₀ * g y₀ := by
      dsimp only [f₁, g₁]; rw [← _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul,
        map_smul, map_smul, hΛ_one, smul_eq_mul, smul_eq_mul, mul_one]
    have h13 : Λ (f₁ ⊗ₜ[𝕜] g₃) = 0 := by
      dsimp only [f₁, g₃]; rw [← _root_.TensorProduct.smul_tmul', map_smul, hB, smul_zero]
    have h31 : Λ (f₃ ⊗ₜ[𝕜] g₁) = 0 := by
      dsimp only [f₃, g₁]; rw [_root_.TensorProduct.tmul_smul, map_smul, hA, smul_zero]
    rw [h11, h13, h31, hC]; ring
  have hb {a : C(K₁, 𝕜)} {b : C(K₂, 𝕜)} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb' : ‖b‖ ≤ B) :
      ‖Λ (a ⊗ₜ[𝕜] b)‖ ≤ A * B := (hΛ_dom _).trans <| (isCrossSeminorm_iff.1 hα a b).trans_le <|
    mul_le_mul ha hb' (norm_nonneg b) ((norm_nonneg a).trans ha)
  have h22 : ‖Λ (f₂ ⊗ₜ[𝕜] g₂)‖ ≤ 1 * ε := (hb hf₂ hg₂).trans (mul_le_mul_of_nonneg_right hε₁ hε₀)
  rw [show f x₀ * g y₀ - Λ (f ⊗ₜ[𝕜] g) = -(Λ (f₁ ⊗ₜ[𝕜] g₂) + Λ (f₂ ⊗ₜ[𝕜] g₁) +
      Λ (f₂ ⊗ₜ[𝕜] g₂) + Λ (f₂ ⊗ₜ[𝕜] g₃) + Λ (f₃ ⊗ₜ[𝕜] g₂)) by rw [hΛ_expand]; ring, norm_neg]
  linarith [hb hf₁ hg₂, hb hf₂ hg₁, hb hf₂ hg₃, hb hf₃ hg₂,
    norm_add_le (Λ (f₁ ⊗ₜ[𝕜] g₂) + Λ (f₂ ⊗ₜ[𝕜] g₁) + Λ (f₂ ⊗ₜ[𝕜] g₂) +
      Λ (f₂ ⊗ₜ[𝕜] g₃)) (Λ (f₃ ⊗ₜ[𝕜] g₂)),
    norm_add_le (Λ (f₁ ⊗ₜ[𝕜] g₂) + Λ (f₂ ⊗ₜ[𝕜] g₁) + Λ (f₂ ⊗ₜ[𝕜] g₂)) (Λ (f₂ ⊗ₜ[𝕜] g₃)),
    norm_add_le (Λ (f₁ ⊗ₜ[𝕜] g₂) + Λ (f₂ ⊗ₜ[𝕜] g₁)) (Λ (f₂ ⊗ₜ[𝕜] g₂)),
    norm_add_le (Λ (f₁ ⊗ₜ[𝕜] g₂)) (Λ (f₂ ⊗ₜ[𝕜] g₁))]

/-- **Grothendieck–Nachbin crossnorm lower bound on `C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)`**: for compact
Hausdorff spaces `K₁` and `K₂` (`[RCLike 𝕜]`), every cross seminorm `α` on
`C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)` dominates `TensorProduct.injectiveSeminorm 𝕜 C(K₁, 𝕜) C(K₂, 𝕜)`. -/
theorem injectiveSeminorm_le_of_isCrossSeminorm_continuousMap
    {𝕜 K₁ K₂ : Type*} [RCLike 𝕜]
    [TopologicalSpace K₁] [CompactSpace K₁] [T2Space K₁]
    [TopologicalSpace K₂] [CompactSpace K₂] [T2Space K₂]
    {α : Seminorm 𝕜 (C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜))} (hα : IsCrossSeminorm α) :
    injectiveSeminorm 𝕜 C(K₁, 𝕜) C(K₂, 𝕜) ≤ α := by
  intro u
  rw [← ContinuousMap.norm_prodTensorLM_eq_injectiveSeminorm u,
    _root_.ContinuousMap.norm_le _ (apply_nonneg α u)]
  rintro ⟨x₀, y₀⟩
  obtain ⟨n, f, g, rfl⟩ := exists_sum_tmul_eq u
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let M : ℝ := ∑ r : Fin n, (2 * ‖f r‖ + 2 * ‖g r‖ + 1)
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ ↦ by positivity
  let ε : ℝ := min 1 (δ / (M + 1))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  let U : Set K₁ := ⋂ r : Fin n, {x : K₁ | ‖f r x - f r x₀‖ < ε}
  let V : Set K₂ := ⋂ r : Fin n, {y : K₂ | ‖g r y - g r y₀‖ < ε}
  obtain ⟨h₁₀, h₁₀_U, h₁₀_x₀, hh₁₀⟩ := exists_continuous_zero_one_of_isClosed (s := Uᶜ)
    (isOpen_iInter_of_finite fun r ↦ isOpen_lt ((f r).continuous.sub
      continuous_const).norm continuous_const).isClosed_compl
    (isClosed_singleton (x := x₀)) (Set.disjoint_singleton_right.2 (Set.notMem_compl_iff.2
      (Set.mem_iInter.2 fun r ↦ by simpa using hε)))
  obtain ⟨h₂₀, h₂₀_V, h₂₀_y₀, hh₂₀⟩ := exists_continuous_zero_one_of_isClosed (s := Vᶜ)
    (isOpen_iInter_of_finite fun r ↦ isOpen_lt ((g r).continuous.sub
      continuous_const).norm continuous_const).isClosed_compl
    (isClosed_singleton (x := y₀)) (Set.disjoint_singleton_right.2 (Set.notMem_compl_iff.2
      (Set.mem_iInter.2 fun r ↦ by simpa using hε)))
  have hh₁ := norm_ofRealMap_eq_one (𝕜 := 𝕜) hh₁₀ (h₁₀_x₀ rfl)
  have hh₂ := norm_ofRealMap_eq_one (𝕜 := 𝕜) hh₂₀ (h₂₀_y₀ rfl)
  obtain ⟨Λ, hΛ_one, hΛ_dom⟩ := exists_dual_apply_eq_one_le_seminorm α <| by
    rw [isCrossSeminorm_iff.1 hα _ _, hh₁, hh₂, one_mul]
  obtain ⟨hA, hB, hC⟩ := dual_vanish_cross_peak hα hh₁₀ hh₂₀ hh₁ hh₂ Λ hΛ_one hΛ_dom
  have hterm (r : Fin n) :
      ‖f r x₀ * g r y₀ - Λ (f r ⊗ₜ[𝕜] g r)‖ ≤ (2 * ‖f r‖ + 2 * ‖g r‖ + 1) * ε :=
    norm_sub_dual_tmul_le hα hh₁ hh₂ hΛ_one hΛ_dom hε.le (min_le_left _ _) (f r) (g r)
      (hA (f r)) (hB (g r)) (hC (f r) (g r))
      (norm_peak_mul_sub_const_le hh₁₀ h₁₀_U hε.le (f r) x₀ fun x hx ↦ Set.mem_iInter.1 hx r)
      (norm_peak_mul_sub_const_le hh₂₀ h₂₀_V hε.le (g r) y₀ fun y hy ↦ Set.mem_iInter.1 hy r)
      (norm_one_sub_peak_mul_le hh₁₀ (f r)) (norm_one_sub_peak_mul_le hh₂₀ (g r))
  have hMε : M * ε ≤ δ := by
    nlinarith [hε.le, (le_div_iff₀ (by positivity)).1 (min_le_right (1 : ℝ) (δ / (M + 1)))]
  rw [show ContinuousMap.prodTensorLM (∑ r : Fin n, f r ⊗ₜ[𝕜] g r) (x₀, y₀) =
      ∑ r : Fin n, f r x₀ * g r y₀ by simp [map_sum]]
  calc ‖∑ r : Fin n, f r x₀ * g r y₀‖
      = ‖Λ (∑ r : Fin n, f r ⊗ₜ[𝕜] g r) +
          ∑ r : Fin n, (f r x₀ * g r y₀ - Λ (f r ⊗ₜ[𝕜] g r))‖ := by simp [map_sum]
    _ ≤ α (∑ r : Fin n, f r ⊗ₜ[𝕜] g r) + ∑ r : Fin n, ‖f r x₀ * g r y₀ - Λ (f r ⊗ₜ[𝕜] g r)‖ :=
        (norm_add_le _ _).trans (add_le_add (hΛ_dom _) (norm_sum_le _ _))
    _ ≤ α (∑ r : Fin n, f r ⊗ₜ[𝕜] g r) + M * ε :=
        add_le_add le_rfl ((Finset.sum_le_sum fun r _ ↦ hterm r).trans_eq (Finset.sum_mul ..).symm)
    _ ≤ α (∑ r : Fin n, f r ⊗ₜ[𝕜] g r) + δ := add_le_add le_rfl hMε

/-- On `C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜)` for compact Hausdorff spaces `K₁` and `K₂` (`[RCLike 𝕜]`), every
cross seminorm is automatically a reasonable crossnorm (and hence definite). -/
theorem isReasonableCrossnorm_of_isCrossSeminorm_continuousMap
    {𝕜 K₁ K₂ : Type*} [RCLike 𝕜]
    [TopologicalSpace K₁] [CompactSpace K₁] [T2Space K₁]
    [TopologicalSpace K₂] [CompactSpace K₂] [T2Space K₂]
    {α : Seminorm 𝕜 (C(K₁, 𝕜) ⊗[𝕜] C(K₂, 𝕜))} (hα : IsCrossSeminorm α) :
    IsReasonableCrossnorm α :=
  isReasonableCrossnorm_iff.2
    ⟨injectiveSeminorm_le_of_isCrossSeminorm_continuousMap hα,
      isSubcrossSeminorm_iff_le_projectiveSeminorm.1 hα.isSubcrossSeminorm⟩

end CrossnormLowerBound

/-! ### Hadamard Tensor Separating `ε` and `π` on `C(Fin 2, ℝ) ⊗[ℝ] C(Fin 2, ℝ)` -/

section HadamardFinTwo

private noncomputable def finTwoDelta (i : Fin 2) : C(Fin 2, ℝ) :=
  ⟨fun j ↦ if j = i then 1 else 0, continuous_of_discreteTopology⟩

private lemma finTwoDelta_apply (i j : Fin 2) : finTwoDelta i j = if j = i then 1 else 0 := (rfl)

private lemma norm_finTwoDelta_comb (a b : ℝ) (ha : |a| = 1) (hb : |b| ≤ 1) :
    ‖a • finTwoDelta 0 + b • finTwoDelta 1‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [_root_.ContinuousMap.norm_le _ zero_le_one]; intro j; fin_cases j
    · simpa [finTwoDelta_apply] using ha.le
    · simpa [finTwoDelta_apply] using hb
  · simpa [finTwoDelta_apply, ha] using (a • finTwoDelta 0 + b • finTwoDelta 1).norm_coe_le_norm 0

private lemma norm_finTwoDelta (i : Fin 2) : ‖finTwoDelta i‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [_root_.ContinuousMap.norm_le _ zero_le_one]; intro j
    by_cases hj : j = i <;> simp [finTwoDelta_apply, hj]
  · simpa [finTwoDelta_apply] using (finTwoDelta i).norm_coe_le_norm i

/-- The 2×2 Hadamard tensor `(δ₀ + δ₁) ⊗ₜ δ₀ + (δ₀ - δ₁) ⊗ₜ δ₁` in
`C(Fin 2, ℝ) ⊗[ℝ] C(Fin 2, ℝ)`. -/
noncomputable def hadamardFinTwoContinuousMap : C(Fin 2, ℝ) ⊗[ℝ] C(Fin 2, ℝ) :=
  (finTwoDelta 0 + finTwoDelta 1) ⊗ₜ[ℝ] finTwoDelta 0 +
    (finTwoDelta 0 - finTwoDelta 1) ⊗ₜ[ℝ] finTwoDelta 1

/-- Defining equation for `PaperLib.TensorProduct.hadamardFinTwoContinuousMap`. -/
theorem hadamardFinTwoContinuousMap_def :
    hadamardFinTwoContinuousMap =
      (⟨fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ +
        ⟨fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0, continuous_of_discreteTopology⟩) ⊗ₜ[ℝ]
          ⟨fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ +
        (⟨fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ -
          ⟨fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0, continuous_of_discreteTopology⟩) ⊗ₜ[ℝ]
          ⟨fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ :=
  (rfl)

/-- The injective norm of `PaperLib.TensorProduct.hadamardFinTwoContinuousMap` is `1`. -/
@[simp, grind =]
theorem injectiveSeminorm_hadamardFinTwoContinuousMap :
    injectiveSeminorm ℝ C(Fin 2, ℝ) C(Fin 2, ℝ) hadamardFinTwoContinuousMap = 1 := by
  rw [← ContinuousMap.norm_prodTensorLM_eq_injectiveSeminorm]
  refine le_antisymm ?_ ?_
  · rw [_root_.ContinuousMap.norm_le _ zero_le_one]; rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [hadamardFinTwoContinuousMap, finTwoDelta_apply]
  · simpa [hadamardFinTwoContinuousMap, finTwoDelta_apply] using
      (ContinuousMap.prodTensorLM hadamardFinTwoContinuousMap).norm_coe_le_norm (0, 0)

/-- The projective norm of `PaperLib.TensorProduct.hadamardFinTwoContinuousMap` is `2`. -/
@[simp, grind =]
theorem projectiveSeminorm_hadamardFinTwoContinuousMap :
    projectiveSeminorm ℝ C(Fin 2, ℝ) C(Fin 2, ℝ) hadamardFinTwoContinuousMap = 2 := by
  refine le_antisymm ?_ ?_
  · have hadd : ‖finTwoDelta 0 + finTwoDelta 1‖ = 1 := by
      simpa using norm_finTwoDelta_comb 1 1 (by norm_num) (by norm_num)
    have hsub : ‖finTwoDelta 0 - finTwoDelta 1‖ = 1 := by
      simpa [sub_eq_add_neg] using norm_finTwoDelta_comb 1 (-1) (by norm_num) (by norm_num)
    exact (map_add_le_add _ _ _).trans <| by
      rw [projectiveSeminorm_tmul, projectiveSeminorm_tmul, hadd, hsub, norm_finTwoDelta 0,
        norm_finTwoDelta 1]; norm_num
  · let B0 : C(Fin 2, ℝ) →ₗ[ℝ] C(Fin 2, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦
          { toFun := fun g ↦ f 0 * (g 0 + g 1) + f 1 * (g 0 - g 1)
            map_add' := fun _ _ ↦ by simp; ring
            map_smul' := fun _ _ ↦ by simp; ring }
        map_add' := fun _ _ ↦ by ext; simp; ring
        map_smul' := fun _ _ ↦ by ext; simp; ring }
    have hbd (f g : C(Fin 2, ℝ)) :
        normSeminorm ℝ ℝ (_root_.TensorProduct.lift B0 (f ⊗ₜ[ℝ] g)) ≤ 2 * (‖f‖ * ‖g‖) := by
      change |f 0 * (g 0 + g 1) + f 1 * (g 0 - g 1)| ≤ 2 * (‖f‖ * ‖g‖)
      have hf0 := f.norm_coe_le_norm 0; have hf1 := f.norm_coe_le_norm 1
      have hg0 := abs_le.1 (g.norm_coe_le_norm 0); have hg1 := abs_le.1 (g.norm_coe_le_norm 1)
      have hg_sum : |g 0 + g 1| + |g 0 - g 1| ≤ 2 * ‖g‖ := by
        cases abs_cases (g 0 + g 1) <;> cases abs_cases (g 0 - g 1) <;> linarith
      have htri : |f 0 * (g 0 + g 1) + f 1 * (g 0 - g 1)| ≤
          |f 0| * |g 0 + g 1| + |f 1| * |g 0 - g 1| := by
        simpa only [abs_mul] using abs_add_le (f 0 * (g 0 + g 1)) (f 1 * (g 0 - g 1))
      rw [Real.norm_eq_abs] at hf0 hf1
      nlinarith [abs_nonneg (g 0 + g 1), abs_nonneg (g 0 - g 1), norm_nonneg f]
    have hle := apply_le_mul_projectiveSeminorm (p := normSeminorm ℝ ℝ)
      (f := _root_.TensorProduct.lift B0) zero_le_two hbd hadamardFinTwoContinuousMap
    have hval : _root_.TensorProduct.lift B0 hadamardFinTwoContinuousMap = 4 := by
      simp [hadamardFinTwoContinuousMap, B0, finTwoDelta_apply]; norm_num
    rw [coe_normSeminorm, hval, Real.norm_ofNat] at hle
    nlinarith [apply_nonneg (projectiveSeminorm ℝ C(Fin 2, ℝ) C(Fin 2, ℝ))
      hadamardFinTwoContinuousMap]

end HadamardFinTwo

end PaperLib.TensorProduct
