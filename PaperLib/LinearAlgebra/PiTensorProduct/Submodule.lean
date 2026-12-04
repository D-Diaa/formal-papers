module

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.LinearAlgebra.PiTensorProduct.Submultiplicativity
public import TauCeti.LinearAlgebra.TensorProduct.Basic

import PaperLib.LinearAlgebra.TensorProduct.SubspacePower
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Intersection

/-!
# Submodule Tensor Products, Orthogonal Complements, Mode Fibers, and Tensor Closure

This module develops submodule tensor products `Submodule.piTensor A ≤ ⨂[R] i, V i`, field-level
injectivity, dimension, uniqueness, and intersection laws, bilinear orthogonal complements for
`PiTensorProduct.piTensorBilin`, mode-fiber spans `PiTensorProduct.modeSpan`, and the tensor
closure operator `PiTensorProduct.tensorClosure`.

## Main declarations

- `Submodule.piTensor`, `Submodule.piTensor_def`, `Submodule.map_subtype_mem_piTensor`,
  `Submodule.tprod_mem_piTensor`, `Submodule.piTensor_eq_span`, `Submodule.piTensor_le_iff`,
  `Submodule.piTensor_mono`, `Submodule.piTensor_top`, `Submodule.piTensor_bot_of_exists_eq_bot`,
  `Submodule.piTensor_update_bot`, `Submodule.map_piTensor`, `Submodule.piTensor_update_sup`,
  `Submodule.piTensor_update_iSup`, `Submodule.finite_piTensor`, `Submodule.instFinitePiTensor`:
  semiring submodule tensor products and algebraic laws.
- `Submodule.map_subtype_piTensor_injective`, `Submodule.piTensorEquiv`,
  `Submodule.piTensorEquiv_def`, `Submodule.coe_piTensorEquiv_apply`,
  `Submodule.coe_piTensorEquiv_tprod`, `Submodule.piTensorEquiv_symm_map_subtype`,
  `Submodule.piTensorEquiv_symm_tprod`, `Submodule.finrank_piTensor`,
  `Submodule.piTensor_eq_bot_iff`, `Submodule.piTensor_le_piTensor_iff`,
  `Submodule.piTensor_eq_piTensor_iff`, `Submodule.piTensor_eq_iInf_update_top`,
  `Submodule.piTensor_update_iInf`, `Submodule.piTensor_iInf`, `Submodule.piTensor_inf`,
  `Submodule.piTensor_biInf`, `Submodule.piTensor_update_inf`: field injectivity, dimension,
  uniqueness, and intersections.
- `PiTensorProduct.dualDistrib_injective`, `PiTensorProduct.nondegenerate_piTensorBilin`,
  `Submodule.orthogonal_piTensor`, `Submodule.orthogonal_piTensor_update_top`,
  `Submodule.orthogonal_iSup_piTensor_update`: dual-distribution injectivity, nondegeneracy of
  indexed tensor bilinear forms, and orthogonal complement dualities.
- `PiTensorProduct.modeMap`, `PiTensorProduct.modeMap_def`, `PiTensorProduct.modeMap_apply`,
  `PiTensorProduct.modeSpan`, `PiTensorProduct.modeSpan_def`, `PiTensorProduct.mem_modeSpan_iff`,
  `PiTensorProduct.mem_piTensor_update_top_iff`, `PiTensorProduct.mem_piTensor_iff`,
  `PiTensorProduct.modeSpan_zero`, `PiTensorProduct.modeSpan_add_le`,
  `PiTensorProduct.modeSpan_smul_of_ne_zero`, `PiTensorProduct.modeSpan_tprod_of_ne_zero`,
  `PiTensorProduct.modeSpan_sum_tprod_le`, `PiTensorProduct.finiteDimensional_modeSpan`,
  `PiTensorProduct.modeSpan_sum_tprod_eq_of_tensorRank_eq`, `PiTensorProduct.modeSpan_piFunEquiv`,
  `PiTensorProduct.modeSpanSum`, `PiTensorProduct.tensorClosure`,
  `PiTensorProduct.le_tensorClosure`, `PiTensorProduct.tensorClosure_eq_sInf`,
  `PiTensorProduct.tensorClosure_idem`, `PiTensorProduct.tensorClosure_mono`,
  `PiTensorProduct.tensorClosure_bot`, `PiTensorProduct.tensorClosure_top`,
  `PiTensorProduct.tensorClosure_piTensor`, `PiTensorProduct.tensorClosure_eq_self_iff`:
  mode-fiber contraction, minimal-rank and coordinate fiber formulas, and tensor closure.
- `Submodule.exists_nontrivial_mem_piTensor_fin_two`,
  `Submodule.exists_nontrivial_notMem_piTensor_fin_two`,
  `Submodule.exists_nontrivial_piTensor_sup_ne_top_fin_two`,
  `Submodule.exists_nontrivial_orthogonal_piTensor_fin_two`,
  `PiTensorProduct.exists_nontrivial_tensorClosure_strict_fin_two`: `[Nontrivial]` witnesses on
  `Fin 2 → K`.
-/

@[expose] public section

open scoped TensorProduct

/-! ### Section 1: Submodule tensor products over commutative semirings -/

namespace Submodule

section Semiring

variable {R ι : Type*} [CommSemiring R]
variable {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- The indexed tensor product submodule `⨂_i A_i ≤ ⨂[R] i, V i` of a family of submodules
`A : ∀ i, Submodule R (V i)`, defined as the range of
`PiTensorProduct.map (fun i ↦ (A i).subtype)`. -/
def piTensor (A : ∀ i, Submodule R (V i)) : Submodule R (⨂[R] i, V i) :=
  LinearMap.range (PiTensorProduct.map fun i ↦ (A i).subtype)

/-- Definitional unfolding of `Submodule.piTensor`. -/
theorem piTensor_def (A : ∀ i, Submodule R (V i)) :
    piTensor A = LinearMap.range (PiTensorProduct.map fun i ↦ (A i).subtype) :=
  rfl

/-- Every image of `PiTensorProduct.map (fun i ↦ (A i).subtype)` lies in `Submodule.piTensor A`.
-/
@[simp, grind ←]
theorem map_subtype_mem_piTensor (A : ∀ i, Submodule R (V i)) (x : ⨂[R] i, ↥(A i)) :
    PiTensorProduct.map (fun i ↦ (A i).subtype) x ∈ piTensor A :=
  LinearMap.mem_range_self _ x

/-- A pure tensor `⨂ₜ[R] i, f i` with `f i ∈ A i` for all `i` belongs to `Submodule.piTensor A`.
-/
theorem tprod_mem_piTensor {A : ∀ i, Submodule R (V i)} {f : ∀ i, V i}
    (hf : ∀ i, f i ∈ A i) : (⨂ₜ[R] i, f i) ∈ piTensor A :=
  ⟨⨂ₜ[R] i, ⟨f i, hf i⟩, PiTensorProduct.map_tprod _ _⟩

/-- `Submodule.piTensor A` equals the `R`-span of pure tensors with factors in `A i`. -/
theorem piTensor_eq_span (A : ∀ i, Submodule R (V i)) :
    piTensor A =
      Submodule.span R {t | ∃ f : ∀ i, V i, (∀ i, f i ∈ A i) ∧ (⨂ₜ[R] i, f i) = t} := by
  rw [piTensor_def, PiTensorProduct.map_range_eq_span_tprod]
  congr 1; ext t
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨fun i ↦ (m i : V i), fun i ↦ (m i).2, hm⟩,
    fun ⟨f, hf, hft⟩ ↦ ⟨fun i ↦ ⟨f i, hf i⟩, hft⟩⟩

/-- Inclusion out of `Submodule.piTensor A` reduces to pure tensors with factors in `A i`. -/
theorem piTensor_le_iff {A : ∀ i, Submodule R (V i)} {P : Submodule R (⨂[R] i, V i)} :
    piTensor A ≤ P ↔ ∀ f : ∀ i, V i, (∀ i, f i ∈ A i) → (⨂ₜ[R] i, f i) ∈ P := by
  rw [piTensor_eq_span, Submodule.span_le]
  exact ⟨fun h f hf ↦ h ⟨f, hf, rfl⟩, fun h _ ⟨f, hf, hft⟩ ↦ hft ▸ h f hf⟩

/-- Monotonicity of `Submodule.piTensor` under factorwise submodule inclusion. -/
theorem piTensor_mono {A B : ∀ i, Submodule R (V i)} (h : ∀ i, A i ≤ B i) :
    piTensor A ≤ piTensor B :=
  piTensor_le_iff.mpr fun _ hf ↦ tprod_mem_piTensor fun i ↦ h i (hf i)

/-- The indexed tensor product of the top submodules `fun _ ↦ ⊤` is `⊤`. -/
@[simp, grind =]
theorem piTensor_top : piTensor (fun i ↦ (⊤ : Submodule R (V i))) = ⊤ := by
  rw [eq_top_iff]; rintro z -
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f => exact Submodule.smul_mem _ r (tprod_mem_piTensor fun _ ↦ Submodule.mem_top)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- If some factor submodule `A i` is `⊥`, then `Submodule.piTensor A = ⊥`. -/
theorem piTensor_bot_of_exists_eq_bot {A : ∀ i, Submodule R (V i)} (h : ∃ i, A i = ⊥) :
    piTensor A = ⊥ := by
  obtain ⟨i, hi⟩ := h
  rw [eq_bot_iff, piTensor_le_iff]
  intro f hf
  rw [Submodule.mem_bot]
  exact (PiTensorProduct.tprod R).map_coord_zero i ((Submodule.mem_bot R).mp (hi ▸ hf i))

/-- Updating any factor of `A` to `⊥` collapses `Submodule.piTensor` to `⊥`. -/
@[simp, grind =]
theorem piTensor_update_bot [DecidableEq ι] (A : ∀ i, Submodule R (V i)) (i : ι) :
    piTensor (Function.update A i ⊥) = ⊥ :=
  piTensor_bot_of_exists_eq_bot ⟨i, Function.update_self i ⊥ A⟩

/-- Pushing `Submodule.piTensor A` forward along `PiTensorProduct.map f` yields
`Submodule.piTensor (fun i ↦ (A i).map (f i))`. -/
theorem map_piTensor {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    (f : ∀ i, V i →ₗ[R] W i) (A : ∀ i, Submodule R (V i)) :
    (piTensor A).map (PiTensorProduct.map f) = piTensor (fun i ↦ (A i).map (f i)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, piTensor_le_iff]
    intro g hg
    rw [Submodule.mem_comap, PiTensorProduct.map_tprod]
    exact tprod_mem_piTensor fun i ↦ Submodule.mem_map_of_mem (hg i)
  · rw [piTensor_le_iff]
    intro h hh
    choose g hgA hfg using fun i ↦ hh i
    refine ⟨⨂ₜ[R] i, g i, tprod_mem_piTensor hgA, ?_⟩
    rw [PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod R) (funext hfg)

/-- Single-slot distributivity of `Submodule.piTensor` over binary suprema `X ⊔ Y`. -/
theorem piTensor_update_sup [DecidableEq ι] (A : ∀ i, Submodule R (V i)) (i : ι)
    (X Y : Submodule R (V i)) :
    piTensor (Function.update A i (X ⊔ Y)) =
      piTensor (Function.update A i X) ⊔ piTensor (Function.update A i Y) := by
  apply le_antisymm
  · rw [piTensor_le_iff]
    intro f hf
    let φ : V i →ₗ[R] ⨂[R] j, V j := (PiTensorProduct.tprod R).toLinearMap f i
    have hle : X ⊔ Y ≤
        (piTensor (Function.update A i X) ⊔ piTensor (Function.update A i Y)).comap φ := by
      refine sup_le ?_ ?_ <;> intro v hv <;> rw [Submodule.mem_comap]
      · refine Submodule.mem_sup_left (tprod_mem_piTensor fun j ↦ ?_)
        by_cases hj : j = i
        · subst hj; simpa [φ] using hv
        · simpa [φ, hj] using hf j
      · refine Submodule.mem_sup_right (tprod_mem_piTensor fun j ↦ ?_)
        by_cases hj : j = i
        · subst hj; simpa [φ] using hv
        · simpa [φ, hj] using hf j
    have hmem := hle (by simpa using hf i)
    rw [Submodule.mem_comap] at hmem
    simpa [φ, MultilinearMap.toLinearMap_apply] using hmem
  · refine sup_le (piTensor_mono fun j ↦ ?_) (piTensor_mono fun j ↦ ?_) <;>
      · by_cases hj : j = i
        · subst hj; simp
        · simp [hj]

/-- Single-slot distributivity of `Submodule.piTensor` over arbitrary indexed suprema. -/
theorem piTensor_update_iSup [DecidableEq ι] {κ : Sort*} (A : ∀ i, Submodule R (V i)) (i : ι)
    (X : κ → Submodule R (V i)) :
    piTensor (Function.update A i (⨆ k, X k)) =
      ⨆ k, piTensor (Function.update A i (X k)) := by
  apply le_antisymm
  · rw [piTensor_le_iff]
    intro f hf
    let φ : V i →ₗ[R] ⨂[R] j, V j := (PiTensorProduct.tprod R).toLinearMap f i
    have hle : (⨆ k, X k) ≤ (⨆ k, piTensor (Function.update A i (X k))).comap φ := by
      refine iSup_le fun k v hv ↦ ?_
      rw [Submodule.mem_comap]
      refine Submodule.mem_iSup_of_mem k (tprod_mem_piTensor fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simpa [φ] using hv
      · simpa [φ, hj] using hf j
    have hmem := hle (by simpa using hf i)
    rw [Submodule.mem_comap] at hmem
    simpa [φ, MultilinearMap.toLinearMap_apply] using hmem
  · refine iSup_le fun k ↦ piTensor_mono fun j ↦ ?_
    by_cases hj : j = i
    · subst hj; simp [le_iSup X k]
    · simp [hj]

/-- If `ι` is finite and every `A i` is finitely generated over `R`, then `Submodule.piTensor A`
is finitely generated over `R`. -/
theorem finite_piTensor [Finite ι] (A : ∀ i, Submodule R (V i))
    [∀ i, Module.Finite R ↥(A i)] :
    Module.Finite R ↥(piTensor A) :=
  Module.Finite.range (PiTensorProduct.map fun i ↦ (A i).subtype)

/-- Finite-generation instance for `Submodule.piTensor A`. -/
instance instFinitePiTensor [Finite ι] (A : ∀ i, Submodule R (V i))
    [∀ i, Module.Finite R ↥(A i)] :
    Module.Finite R ↥(piTensor A) :=
  finite_piTensor A

end Semiring

/-! ### Section 2: Injectivity, dimension, uniqueness, and intersections over fields -/

section Field

variable {K : Type*} [Field K] {ι : Type*}
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Over a field `K`, `PiTensorProduct.map (fun i ↦ (A i).subtype)` is injective. -/
theorem map_subtype_piTensor_injective (A : ∀ i, Submodule K (V i)) :
    Function.Injective (PiTensorProduct.map fun i ↦ (A i).subtype) :=
  PiTensorProduct.map_injective_of_injective fun i ↦ (A i).subtype_injective

/-- Over a field `K`, the canonical inclusion restricts to a `K`-linear equivalence
`(⨂[K] i, ↥(A i)) ≃ₗ[K] ↥(Submodule.piTensor A)`. -/
noncomputable def piTensorEquiv (A : ∀ i, Submodule K (V i)) :
    (⨂[K] i, ↥(A i)) ≃ₗ[K] ↥(piTensor A) :=
  LinearEquiv.ofInjective (PiTensorProduct.map fun i ↦ (A i).subtype)
    (map_subtype_piTensor_injective A)

/-- Definitional unfolding of `Submodule.piTensorEquiv`. -/
theorem piTensorEquiv_def (A : ∀ i, Submodule K (V i)) :
    piTensorEquiv A =
      LinearEquiv.ofInjective (PiTensorProduct.map fun i ↦ (A i).subtype)
        (map_subtype_piTensor_injective A) :=
  rfl

/-- Coercing `Submodule.piTensorEquiv A x` to `⨂[K] i, V i` applies `PiTensorProduct.map`. -/
@[simp, grind =]
theorem coe_piTensorEquiv_apply (A : ∀ i, Submodule K (V i)) (x : ⨂[K] i, ↥(A i)) :
    (piTensorEquiv A x : ⨂[K] i, V i) = PiTensorProduct.map (fun i ↦ (A i).subtype) x :=
  rfl

/-- Coercing `Submodule.piTensorEquiv A` on a pure tensor `⨂ₜ[K] i, f i` embeds each factor. -/
@[grind =]
theorem coe_piTensorEquiv_tprod (A : ∀ i, Submodule K (V i)) (f : ∀ i, ↥(A i)) :
    (piTensorEquiv A (⨂ₜ[K] i, f i) : ⨂[K] i, V i) = ⨂ₜ[K] i, (f i : V i) :=
  PiTensorProduct.map_tprod _ f

/-- Inverse of `Submodule.piTensorEquiv` on `PiTensorProduct.map (fun i ↦ (A i).subtype) x`. -/
@[simp, grind =]
theorem piTensorEquiv_symm_map_subtype (A : ∀ i, Submodule K (V i)) (x : ⨂[K] i, ↥(A i)) :
    (piTensorEquiv A).symm
        ⟨PiTensorProduct.map (fun i ↦ (A i).subtype) x, map_subtype_mem_piTensor A x⟩ =
      x :=
  (piTensorEquiv A).symm_apply_apply x

/-- Inverse of `Submodule.piTensorEquiv` on a pure tensor `⨂ₜ[K] i, f i` with `f i ∈ A i`. -/
@[simp, grind =]
theorem piTensorEquiv_symm_tprod (A : ∀ i, Submodule K (V i)) (f : ∀ i, V i)
    (hf : ∀ i, f i ∈ A i) :
    (piTensorEquiv A).symm ⟨⨂ₜ[K] i, f i, tprod_mem_piTensor hf⟩ =
      ⨂ₜ[K] i, ⟨f i, hf i⟩ :=
  (piTensorEquiv A).injective <| Subtype.ext <| by simp

private lemma finrank_piTensorProduct_unconditional [Fintype ι]
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] :
    Module.finrank K (⨂[K] i, W i) = ∏ i, Module.finrank K (W i) := by
  classical
  by_cases hsub : ∃ i, Subsingleton (W i)
  · obtain ⟨i₀, _⟩ := hsub
    have hzero : ∀ x : ⨂[K] i, W i, x = 0 := fun x ↦ by
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r m =>
          rw [(PiTensorProduct.tprod K).map_coord_zero i₀ (Subsingleton.elim (m i₀) 0), smul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    have : Subsingleton (⨂[K] i, W i) := ⟨fun x y ↦ by rw [hzero x, hzero y]⟩
    rw [Module.finrank_zero_of_subsingleton,
      Finset.prod_eq_zero (Finset.mem_univ i₀) Module.finrank_zero_of_subsingleton]
  · push Not at hsub
    have hne : ∀ i, Nontrivial (W i) := hsub
    by_cases hfd : ∀ i, FiniteDimensional K (W i)
    · exact PiTensorProduct.finrank_piTensorProduct
    · push Not at hfd
      obtain ⟨i₀, hi₀⟩ := hfd
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Module.finrank_of_infinite_dimensional hi₀)]
      refine Module.finrank_of_infinite_dimensional fun _ ↦ hi₀ ?_
      choose w hw using fun i ↦ exists_ne (0 : W i)
      choose φ hφ using fun i ↦ Module.Projective.exists_dual_eq_one K (hw i)
      let ψ : Module.Dual K (⨂[K] i : ({i₀}ᶜ : Set ι), W i) :=
        PiTensorProduct.dualDistrib (⨂ₜ[K] i : ({i₀}ᶜ : Set ι), φ i)
      let proj : (⨂[K] i, W i) →ₗ[K] W i₀ :=
        LinearMap.tensorComponent ψ ∘ₗ
          (PiTensorProduct.singleSlotInsertEquiv K W i₀).symm.toLinearMap
      have hsurj : Function.Surjective proj := fun x ↦ by
        refine ⟨⨂ₜ[K] i, Function.update w i₀ x i, ?_⟩
        simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe,
          PiTensorProduct.singleSlotInsertEquiv_symm_tprod, LinearMap.tensorComponent_tmul, ψ,
          PiTensorProduct.dualDistrib_apply]
        have hprod : ∏ i : ({i₀}ᶜ : Set ι), φ i (Function.update w i₀ x i) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by rw [Function.update_of_ne i.2, hφ i]
        rw [hprod, one_smul, Function.update_self]
      exact Module.Finite.of_surjective proj hsurj

/-- Finite dimension `Module.finrank` of `Submodule.piTensor A` over any field `K` and finite
index type `ι` (without finite-dimensionality assumptions on the factors). -/
theorem finrank_piTensor [Fintype ι] (A : ∀ i, Submodule K (V i)) :
    Module.finrank K ↥(piTensor A) = ∏ i, Module.finrank K ↥(A i) := by
  rw [← (piTensorEquiv A).finrank_eq]
  exact finrank_piTensorProduct_unconditional fun i ↦ ↥(A i)

/-- Over a field `K` and a finite index type `ι`, `Submodule.piTensor A = ⊥` if and only if
some factor `A i` is `⊥`. -/
theorem piTensor_eq_bot_iff [Finite ι] {A : ∀ i, Submodule K (V i)} :
    piTensor A = ⊥ ↔ ∃ i, A i = ⊥ := by
  refine ⟨fun hbot ↦ ?_, piTensor_bot_of_exists_eq_bot⟩
  by_contra hne
  push Not at hne
  choose v hvA hv0 using fun i ↦ Submodule.exists_mem_ne_zero_of_ne_bot (hne i)
  exact PiTensorProduct.tprod_ne_zero_pi_tensor_product hv0
    ((Submodule.mem_bot K).mp (hbot ▸ tprod_mem_piTensor hvA))

/-- Over a field `K` and a finite index type `ι`, `Submodule.piTensor A ≤ Submodule.piTensor B`
if and only if either some `A i = ⊥` or `A i ≤ B i` for every `i`. -/
theorem piTensor_le_piTensor_iff [Finite ι] {A B : ∀ i, Submodule K (V i)} :
    piTensor A ≤ piTensor B ↔ (∃ i, A i = ⊥) ∨ (∀ i, A i ≤ B i) := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun hle ↦ ?_, ?_⟩
  · by_cases hbot : ∃ i, A i = ⊥
    · exact Or.inl hbot
    · right
      push Not at hbot
      choose w hwA hw0 using fun i ↦ Submodule.exists_mem_ne_zero_of_ne_bot (hbot i)
      intro i v hv
      by_contra hvB
      obtain ⟨φ, hφv, hφB⟩ := Submodule.exists_le_ker_of_notMem hvB
      choose ψ hψ using fun j ↦ Module.Projective.exists_dual_eq_one K (hw0 j)
      let f : ∀ j, Module.Dual K (V j) := Function.update ψ i φ
      let F : (⨂[K] j, V j) →ₗ[K] K := PiTensorProduct.dualDistrib (⨂ₜ[K] j, f j)
      have hFB : piTensor B ≤ LinearMap.ker F := piTensor_le_iff.mpr fun g hg ↦ by
        rw [LinearMap.mem_ker]; simp only [F, PiTensorProduct.dualDistrib_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simpa [f, LinearMap.mem_ker] using hφB (hg i))
      have hm_zero : F (⨂ₜ[K] j, Function.update w i v j) = 0 :=
        LinearMap.mem_ker.mp (hFB (hle (tprod_mem_piTensor fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa using hv
          · simpa [hj] using hwA j)))
      simp only [F, PiTensorProduct.dualDistrib_apply] at hm_zero
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hm_zero
      have hfi : f i = φ := Function.update_self i φ ψ
      have herase : ∏ j ∈ Finset.univ.erase i, f j (Function.update w i v j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hji := Finset.ne_of_mem_erase hj; simp [f, hji, hψ j]
      rw [hfi, Function.update_self, herase, mul_one] at hm_zero
      exact hφv hm_zero
  · rintro (hbot | hle)
    · rw [piTensor_bot_of_exists_eq_bot hbot]; exact bot_le
    · exact piTensor_mono hle

/-- Uniqueness of factor submodules: when `Submodule.piTensor A ≠ ⊥` over a field `K` and a
finite index type `ι`, `Submodule.piTensor A = Submodule.piTensor B` iff `A i = B i` for all `i`.
-/
theorem piTensor_eq_piTensor_iff [Finite ι] {A B : ∀ i, Submodule K (V i)}
    (hA : piTensor A ≠ ⊥) :
    piTensor A = piTensor B ↔ ∀ i, A i = B i := by
  have hA_ne : ¬ ∃ i, A i = ⊥ := fun h ↦ hA (piTensor_bot_of_exists_eq_bot h)
  refine ⟨fun heq i ↦ ?_, fun h ↦ by simp only [funext h]⟩
  have hB_ne : ¬ ∃ j, B j = ⊥ := fun h ↦ (heq ▸ hA) (piTensor_bot_of_exists_eq_bot h)
  exact le_antisymm ((piTensor_le_piTensor_iff.mp heq.le).resolve_left hA_ne i)
    ((piTensor_le_piTensor_iff.mp heq.ge).resolve_left hB_ne i)

private theorem map_symm_singleSlotInsertEquiv_piTensor [DecidableEq ι]
    {R : Type*} [CommSemiring R] {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    (A : ∀ j, Submodule R (W j)) (i : ι) :
    (piTensor A).map (PiTensorProduct.singleSlotInsertEquiv R W i).symm.toLinearMap =
      LinearMap.range (TensorProduct.mapIncl (A i)
        (piTensor fun j : ({i}ᶜ : Set ι) ↦ A j)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, piTensor_le_iff]
    intro f hf
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      PiTensorProduct.singleSlotInsertEquiv_symm_tprod, TensorProduct.range_mapIncl]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk R _ _) (hf i)
      (tprod_mem_piTensor fun j ↦ hf j.1)
  · rw [TensorProduct.range_mapIncl, Submodule.map₂_le]
    rintro x hx _ ⟨y', rfl⟩
    rw [Submodule.mem_map]
    refine ⟨PiTensorProduct.singleSlotInsertEquiv R W i
        (x ⊗ₜ[R] PiTensorProduct.map (fun j : ({i}ᶜ : Set ι) ↦ (A j).subtype) y'),
      ?_, by simp⟩
    let z : ↥(A i) ⊗[R] (⨂[R] j : ({i}ᶜ : Set ι), ↥(A j)) := ⟨x, hx⟩ ⊗ₜ[R] y'
    have hmap := PiTensorProduct.singleSlotInsertEquiv_map_apply (R := R)
      (M := fun j ↦ ↥(A j)) (N := W) (fun j ↦ (A j).subtype) i z
    change PiTensorProduct.map (fun j ↦ (A j).subtype)
        (PiTensorProduct.singleSlotInsertEquiv R (fun j ↦ ↥(A j)) i z) =
        PiTensorProduct.singleSlotInsertEquiv R W i
          (x ⊗ₜ[R] PiTensorProduct.map (fun j : ({i}ᶜ : Set ι) ↦ (A j).subtype) y') at hmap
    rw [← hmap]; exact map_subtype_mem_piTensor A _

private theorem range_mapIncl_top_right {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (P : Submodule R M) :
    LinearMap.range (TensorProduct.mapIncl P (⊤ : Submodule R N)) =
      LinearMap.range (P.subtype.rTensor N) := by
  rw [TensorProduct.range_mapIncl, LinearMap.rTensor_def]
  refine le_antisymm (Submodule.map₂_le.mpr fun x hx y _ ↦ ⟨⟨x, hx⟩ ⊗ₜ[R] y, rfl⟩) ?_
  rintro _ ⟨w, rfl⟩
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact Submodule.apply_mem_map₂ (TensorProduct.mk R M N) x.2 Submodule.mem_top
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv

private theorem range_mapIncl_top_left {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (Q : Submodule R N) :
    LinearMap.range (TensorProduct.mapIncl (⊤ : Submodule R M) Q) =
      LinearMap.range (Q.subtype.lTensor M) := by
  rw [TensorProduct.range_mapIncl, LinearMap.lTensor_def]
  refine le_antisymm (Submodule.map₂_le.mpr fun x _ y hy ↦ ⟨x ⊗ₜ[R] ⟨y, hy⟩, rfl⟩) ?_
  rintro _ ⟨w, rfl⟩
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact Submodule.apply_mem_map₂ (TensorProduct.mk R M N) Submodule.mem_top y.2
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv

private theorem map_symm_singleSlotInsertEquiv_piTensor_update_top [DecidableEq ι]
    (i : ι) (P : Submodule K (V i)) :
    (piTensor (Function.update (fun j ↦ (⊤ : Submodule K (V j))) i P)).map
        (PiTensorProduct.singleSlotInsertEquiv K V i).symm.toLinearMap =
      LinearMap.range (P.subtype.rTensor (⨂[K] j : ({i}ᶜ : Set ι), V j)) := by
  rw [map_symm_singleSlotInsertEquiv_piTensor]
  have hcompl : (fun j : ({i}ᶜ : Set ι) ↦
      Function.update (fun j ↦ (⊤ : Submodule K (V j))) i P j.1) = fun _ ↦ ⊤ := by
    ext1 j; exact Function.update_of_ne j.2 P (fun j ↦ (⊤ : Submodule K (V j)))
  rw [Function.update_self, hcompl, piTensor_top, range_mapIncl_top_right]

private theorem piTensor_update_insert [DecidableEq ι]
    (A : ∀ j, Submodule K (V j)) (S : Finset ι) {i : ι} (hi : i ∉ S) :
    piTensor (fun j ↦ if j ∈ insert i S then A j else ⊤) =
      piTensor (Function.update (fun _ ↦ ⊤) i (A i)) ⊓
        piTensor (fun j ↦ if j ∈ S then A j else ⊤) := by
  let e := (PiTensorProduct.singleSlotInsertEquiv K V i).symm
  refine Submodule.map_injective_of_injective e.injective ?_
  rw [Submodule.map_inf _ e.injective]
  have hLHS : (piTensor (fun j ↦ if j ∈ insert i S then A j else ⊤)).map e.toLinearMap =
      LinearMap.range (TensorProduct.mapIncl (A i)
        (piTensor fun j : ({i}ᶜ : Set ι) ↦ if j.1 ∈ S then A j.1 else ⊤)) := by
    rw [map_symm_singleSlotInsertEquiv_piTensor]
    have hi_in : (if i ∈ insert i S then A i else ⊤) = A i := by simp
    have hcompl : (fun j : ({i}ᶜ : Set ι) ↦ if j.1 ∈ insert i S then A j.1 else ⊤) =
        fun j : ({i}ᶜ : Set ι) ↦ if j.1 ∈ S then A j.1 else ⊤ := by
      ext1 j
      have hj : j.1 ≠ i := j.2
      simp [hj]
    rw [hi_in, hcompl]
  have hRHS2 : (piTensor (fun j ↦ if j ∈ S then A j else ⊤)).map e.toLinearMap =
      LinearMap.range ((piTensor fun j : ({i}ᶜ : Set ι) ↦
        if j.1 ∈ S then A j.1 else ⊤).subtype.lTensor (V i)) := by
    rw [map_symm_singleSlotInsertEquiv_piTensor]
    have hi_out : (if i ∈ S then A i else (⊤ : Submodule K (V i))) = ⊤ := by simp [hi]
    rw [hi_out, range_mapIncl_top_left]
  rw [hLHS, map_symm_singleSlotInsertEquiv_piTensor_update_top, hRHS2, inf_comm]
  change LinearMap.range (TensorProduct.map (A i).subtype _) = _
  exact Submodule.range_map_subtype_subtype (A i) _
    (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))

/-- Factorization of `Submodule.piTensor A` as the intersection of single-slot submodules
`Submodule.piTensor (Function.update (fun _ ↦ ⊤) i (A i))`. -/
theorem piTensor_eq_iInf_update_top [Finite ι] [DecidableEq ι] (A : ∀ i, Submodule K (V i)) :
    piTensor A = ⨅ i : ι, piTensor (Function.update (fun _ ↦ ⊤) i (A i)) := by
  cases nonempty_fintype ι
  have hind : ∀ S : Finset ι,
      piTensor (fun j ↦ if j ∈ S then A j else ⊤) =
        ⨅ i ∈ S, piTensor (Function.update (fun _ ↦ ⊤) i (A i)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp [piTensor_top]
    | insert i S hi ih => rw [piTensor_update_insert A S hi, ih, Finset.iInf_insert]
  simpa using hind Finset.univ

/-- Single-slot `Function.update (fun _ ↦ ⊤) i` inside `Submodule.piTensor` commutes with
arbitrary intersections. -/
theorem piTensor_update_iInf [DecidableEq ι] {κ : Sort*} (i : ι) (X : κ → Submodule K (V i)) :
    piTensor (Function.update (fun _ ↦ ⊤) i (⨅ k, X k)) =
      ⨅ k, piTensor (Function.update (fun _ ↦ ⊤) i (X k)) := by
  let e := (PiTensorProduct.singleSlotInsertEquiv K V i).symm
  have hiff : ∀ P : Submodule K (V i), ∀ x : ⨂[K] j, V j,
      x ∈ piTensor (Function.update (fun _ ↦ ⊤) i P) ↔
        ∀ φ : Module.Dual K (⨂[K] j : ({i}ᶜ : Set ι), V j),
          LinearMap.tensorComponent φ (e x) ∈ P := fun P x ↦ by
    have hmem : x ∈ piTensor (Function.update (fun _ ↦ ⊤) i P) ↔
        e x ∈ (piTensor (Function.update (fun _ ↦ ⊤) i P)).map e.toLinearMap :=
      ⟨fun h ↦ Submodule.mem_map_of_mem h, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩
    rw [hmem, map_symm_singleSlotInsertEquiv_piTensor_update_top, LinearMap.rTensor_def,
      Submodule.tensor_mem_range_iff_forall_tensorComponent_mem]
  ext x
  rw [hiff, Submodule.mem_iInf]
  simp only [hiff, Submodule.mem_iInf]
  exact ⟨fun h k φ ↦ h φ k, fun h φ k ↦ h k φ⟩

/-- Over a field `K` and a finite index type `ι`, `Submodule.piTensor` commutes with arbitrary
indexed intersections (including empty index sorts). -/
theorem piTensor_iInf [Finite ι] {κ : Sort*} (A : κ → ∀ i, Submodule K (V i)) :
    piTensor (fun i ↦ ⨅ k, A k i) = ⨅ k, piTensor (A k) := by
  classical
  rw [piTensor_eq_iInf_update_top]
  simp_rw [piTensor_update_iInf]
  rw [iInf_comm]
  exact iInf_congr fun k ↦ (piTensor_eq_iInf_update_top (A k)).symm

/-- Over a field `K` and a finite index type `ι`, `Submodule.piTensor` commutes with binary
intersections:
`Submodule.piTensor (fun i ↦ A i ⊓ B i) = Submodule.piTensor A ⊓ Submodule.piTensor B`. -/
theorem piTensor_inf [Finite ι] (A B : ∀ i, Submodule K (V i)) :
    piTensor (fun i ↦ A i ⊓ B i) = piTensor A ⊓ piTensor B := by
  let fam : Bool → ∀ i, Submodule K (V i) := fun b i ↦ cond b (A i) (B i)
  have hAB : (fun i ↦ A i ⊓ B i) = fun i ↦ ⨅ b, fam b i := by
    ext i x; simp [fam, iInf_bool_eq]
  rw [hAB, piTensor_iInf, iInf_bool_eq]; rfl

/-- Over a field `K` and a finite index type `ι`, `Submodule.piTensor` commutes with finite
intersections over any `s : Finset κ`. -/
theorem piTensor_biInf [Finite ι] {κ : Type*} (s : Finset κ) (A : κ → ∀ i, Submodule K (V i)) :
    piTensor (fun i ↦ ⨅ k ∈ s, A k i) = ⨅ k ∈ s, piTensor (A k) := by
  simp only [piTensor_iInf]

/-- Single-slot binary intersection law for `Submodule.piTensor`. -/
theorem piTensor_update_inf [Finite ι] [DecidableEq ι] (A : ∀ i, Submodule K (V i)) (i : ι)
    (X Y : Submodule K (V i)) :
    piTensor (Function.update A i (X ⊓ Y)) =
      piTensor (Function.update A i X) ⊓ piTensor (Function.update A i Y) := by
  have hupd : Function.update A i (X ⊓ Y) =
      fun j ↦ Function.update A i X j ⊓ Function.update A i Y j := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hupd, piTensor_inf]

end Field

end Submodule

/-! ### Section 3: Nondegeneracy and bilinear orthogonal complements -/

namespace PiTensorProduct

section BilinNondegenerate

variable {K ι : Type*} [Field K] [Finite ι]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Over a field `K` and a finite index type `ι`, `PiTensorProduct.dualDistrib` is injective
(without finite-dimensionality assumptions on the factors `V i`). -/
theorem dualDistrib_injective :
    Function.Injective (dualDistrib (R := K) (M := V)) := by
  classical
  cases nonempty_fintype ι
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨U, hFG, z', rfl⟩ := exists_fg_submodule_mapIncl_eq z
  have hUfin : ∀ i, FiniteDimensional K ↥(U i) := fun i ↦ Module.Finite.iff_fg.mpr (hFG i)
  have hev_surj : ∀ i, Function.Surjective
      (LinearMap.compl₂ (Module.Dual.eval K (V i)) (U i).subtype) := fun i ↦ by
    let ev : V i →ₗ[K] Module.Dual K ↥(U i) :=
      LinearMap.compl₂ (Module.Dual.eval K (V i)) (U i).subtype
    rw [← LinearMap.range_eq_top]
    by_contra hlt
    obtain ⟨α, hαne, hαker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hlt)
    let u₀ : ↥(U i) := (Module.evalEquiv K ↥(U i)).symm α
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦
      hαne (((Module.evalEquiv K ↥(U i)).symm.map_eq_zero_iff).mp h0)
    have hu₀_zero : (u₀ : Module.Dual K (V i)) = 0 := by
      ext v
      have h0 : α (ev v) = 0 := LinearMap.mem_ker.mp (hαker (LinearMap.mem_range_self ev v))
      have h1 : α (ev v) = (u₀ : Module.Dual K (V i)) v :=
        (Module.apply_evalEquiv_symm_apply K ↥(U i) (ev v) α).symm
      exact h1.symm.trans h0
    exact hu₀_ne (Subtype.ext hu₀_zero)
  choose s hs using fun i ↦ (hev_surj i).hasRightInverse
  let e : ∀ i, ↥(U i) ≃ₗ[K] Module.Dual K (Module.Dual K ↥(U i)) :=
    fun i ↦ Module.evalEquiv K ↥(U i)
  have hdual0 : dualDistrib (R := K) (M := fun i ↦ Module.Dual K ↥(U i)) (congr e z') = 0 := by
    apply PiTensorProduct.ext; ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
    have heval : dualDistrib (R := K) (M := fun i ↦ Module.Dual K ↥(U i)) (congr e z')
        (⨂ₜ[K] i, f i) =
        dualDistrib (R := K) (M := V) (mapIncl U z') (⨂ₜ[K] i, s i (f i)) := by
      clear hz
      induction z' using PiTensorProduct.induction_on with
      | smul_tprod r u =>
          simp only [map_smul, LinearMap.smul_apply, congr_tprod, dualDistrib_apply, mapIncl,
            map_tprod, Submodule.coe_subtype, smul_eq_mul]
          congr 1
          exact Finset.prod_congr rfl fun i _ ↦ LinearMap.congr_fun (hs i (f i)).symm (u i)
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    rw [heval, hz]; rfl
  have hz'0 : z' = 0 := (congr e).injective <|
    ((dualDistribEquiv (R := K) (M := fun i ↦ Module.Dual K ↥(U i))).injective <| by
      change (dualDistrib (R := K) (M := fun i ↦ Module.Dual K ↥(U i))) (congr e z') =
        (dualDistribEquiv (R := K) (M := fun i ↦ Module.Dual K ↥(U i))) 0
      rw [hdual0, map_zero]).trans (map_zero _).symm
  rw [hz'0, map_zero]

/-- Over a field `K` and a finite index type `ι`, `PiTensorProduct.piTensorBilin L` of
nondegenerate bilinear forms `L i` is nondegenerate (without requiring symmetry or
finite-dimensionality). -/
theorem nondegenerate_piTensorBilin {L : ∀ i, LinearMap.BilinForm K (V i)}
    (hL : ∀ i, (L i).Nondegenerate) :
    (piTensorBilin L).Nondegenerate := by
  classical
  cases nonempty_fintype ι
  have hinj_left : ∀ (M : ∀ i, LinearMap.BilinForm K (V i)),
      (∀ i, (M i).SeparatingLeft) → (piTensorBilin M).SeparatingLeft := fun M hM ↦ by
    have hcomp : (piTensorBilin M : (⨂[K] i, V i) →ₗ[K] Module.Dual K (⨂[K] i, V i)) =
        dualDistrib (R := K) (M := V) ∘ₗ
          PiTensorProduct.map (fun i ↦ (M i : V i →ₗ[K] Module.Dual K (V i))) := by
      ext v w; simp
    rw [LinearMap.separatingLeft_iff_ker_eq_bot, hcomp, LinearMap.ker_eq_bot]
    exact dualDistrib_injective.comp (PiTensorProduct.map_injective_of_injective fun i ↦
      LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp (hM i)))
  refine ⟨hinj_left L (fun i ↦ (hL i).1), ?_⟩
  have hflip : (piTensorBilin L).flip = piTensorBilin (fun i ↦ (L i).flip) := by ext v w; simp
  intro y hy
  exact hinj_left (fun i ↦ (L i).flip) (fun i ↦ (hL i).2) y fun x ↦ by
    have hxy := LinearMap.congr_fun (LinearMap.congr_fun hflip y) x
    simpa [LinearMap.flip_apply] using hxy.symm.trans (hy x)

end BilinNondegenerate

end PiTensorProduct

namespace Submodule

section Orthogonal

variable {K ι : Type*} [Field K] [Finite ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Orthogonal complement of `Submodule.piTensor A` with respect to
`PiTensorProduct.piTensorBilin L` over a field `K` and finite index type `ι`. -/
theorem orthogonal_piTensor (L : ∀ i, LinearMap.BilinForm K (V i))
    (A : ∀ i, Submodule K (V i)) :
    (PiTensorProduct.piTensorBilin L).orthogonal (piTensor A) =
      ⨆ i : ι, piTensor (Function.update (fun _ ↦ ⊤) i ((L i).orthogonal (A i))) := by
  cases nonempty_fintype ι
  let W : ∀ i, Submodule K (V i) := fun i ↦ (L i).orthogonal (A i)
  let rhs : Submodule K (⨂[K] i, V i) :=
    ⨆ i : ι, piTensor (Function.update (fun _ ↦ ⊤) i (W i))
  have hrhs_le : rhs ≤ (PiTensorProduct.piTensorBilin L).orthogonal (piTensor A) := by
    refine iSup_le fun i ↦ piTensor_le_iff.mpr fun x hx ↦ ?_
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨y', rfl⟩
    induction y' using PiTensorProduct.induction_on with
    | smul_tprod c a =>
        simp only [map_smul, LinearMap.smul_apply, PiTensorProduct.map_tprod,
          Submodule.coe_subtype, PiTensorProduct.piTensorBilin_tprod_tprod]
        have hxi : L i (a i : V i) (x i) = 0 := by
          have hmem : x i ∈ W i := by simpa using hx i
          exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hmem) _ (a i).2
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hxi, smul_zero]
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, LinearMap.BilinForm.add_left, hy₁, hy₂, add_zero]
  refine le_antisymm ?_ hrhs_le
  choose C hC using fun i ↦ Submodule.exists_isCompl (W i)
  let p : ∀ i, V i →ₗ[K] V i := fun i ↦ (W i).projection (C i) (hC i)
  let q : ∀ i, V i →ₗ[K] V i := fun i ↦ LinearMap.id - p i
  let r : Finset ι → ∀ i, V i →ₗ[K] V i := fun S i ↦ if i ∈ S then q i else LinearMap.id
  have hr_sub : ∀ S : Finset ι, ∀ x : ⨂[K] i, V i,
      x - PiTensorProduct.map (r S) x ∈ rhs := fun S x ↦ by
    induction S using Finset.induction_on with
    | empty =>
        have hr0 : r ∅ = fun _ ↦ LinearMap.id := by ext i v; simp [r]
        simp [hr0]
    | insert i S hi ih =>
        have hri : r S = Function.update (r S) i (p i + q i) := by
          ext j v
          by_cases hj : j = i
          · subst hj; simp [r, p, q, hi]
          · simp [r, hj]
        have hmap_add : PiTensorProduct.map (r S) x =
            PiTensorProduct.map (Function.update (r S) i (p i)) x +
              PiTensorProduct.map (Function.update (r S) i (q i)) x := by
          nth_rw 1 [hri]
          rw [PiTensorProduct.map_update_add, LinearMap.add_apply]
        have hupd_q : Function.update (r S) i (q i) = r (insert i S) := by
          ext j v
          by_cases hj : j = i
          · subst hj; simp [r]
          · simp [r, hj]
        have hx_top : x ∈ piTensor (fun j ↦ (⊤ : Submodule K (V j))) := by
          rw [piTensor_top]; exact Submodule.mem_top
        have hp_mem : PiTensorProduct.map (Function.update (r S) i (p i)) x ∈ rhs := by
          refine Submodule.mem_iSup_of_mem i ?_
          have hmem := Submodule.mem_map_of_mem (f := PiTensorProduct.map
            (Function.update (r S) i (p i))) hx_top
          rw [map_piTensor] at hmem
          refine piTensor_mono (fun j ↦ ?_) hmem
          by_cases hj : j = i
          · subst hj; rintro _ ⟨v, -, rfl⟩; simp [p, Submodule.projection_apply_mem (hC j) v]
          · simp [hj]
        have heq : x - PiTensorProduct.map (r (insert i S)) x =
            (x - PiTensorProduct.map (r S) x) +
              PiTensorProduct.map (Function.update (r S) i (p i)) x := by
          rw [← hupd_q, hmap_add]; abel
        rw [heq]; exact Submodule.add_mem rhs ih hp_mem
  intro x hx
  have hsub_mem : x - PiTensorProduct.map q x ∈ rhs := by
    have hruniv : r Finset.univ = q := by ext i v; simp [r]
    simpa only [hruniv] using hr_sub Finset.univ x
  have hy_orth : PiTensorProduct.map q x ∈
      (PiTensorProduct.piTensorBilin L).orthogonal (piTensor A) := by
    have hsub := Submodule.sub_mem _ hx (hrhs_le hsub_mem)
    rwa [sub_sub_cancel] at hsub
  have hx_top : x ∈ piTensor (fun j ↦ (⊤ : Submodule K (V j))) := by
    rw [piTensor_top]; exact Submodule.mem_top
  have hq_mem : PiTensorProduct.map q x ∈ piTensor C := by
    have hmem := Submodule.mem_map_of_mem (f := PiTensorProduct.map q) hx_top
    rw [map_piTensor] at hmem
    refine piTensor_mono (fun i ↦ ?_) hmem
    rintro _ ⟨v, -, rfl⟩; exact Submodule.sub_projection_mem (hC i) v
  rcases hq_mem with ⟨y', hy'⟩
  let ψ : ∀ i, ↥(C i) →ₗ[K] Module.Dual K ↥(A i) := fun i ↦
    { toFun c := { toFun a := L i (a : V i) (c : V i), map_add' := by simp, map_smul' := by simp }
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hψ_inj : ∀ i, Function.Injective (ψ i) := fun i c₁ c₂ h ↦ by
    rw [← sub_eq_zero]
    have hW : ((c₁ - c₂ : ↥(C i)) : V i) ∈ W i := fun a ha ↦ by
      have := LinearMap.congr_fun (show ψ i (c₁ - c₂) = 0 by rw [map_sub, h, sub_self]) ⟨a, ha⟩
      exact this
    exact Subtype.ext ((Submodule.mem_bot K).mp ((hC i).disjoint.le_bot ⟨hW, (c₁ - c₂).2⟩))
  have hdual0 : PiTensorProduct.dualDistrib (R := K) (M := fun i ↦ ↥(A i))
      (PiTensorProduct.map ψ y') = 0 := by
    apply LinearMap.ext; intro a; simp only [LinearMap.zero_apply]
    have hpair : PiTensorProduct.dualDistrib (R := K) (M := fun i ↦ ↥(A i))
        (PiTensorProduct.map ψ y') a =
        PiTensorProduct.piTensorBilin L
          (PiTensorProduct.map (fun i ↦ (A i).subtype) a)
          (PiTensorProduct.map (fun i ↦ (C i).subtype) y') := by
      clear hy'
      induction y' using PiTensorProduct.induction_on with
      | smul_tprod r c =>
          induction a using PiTensorProduct.induction_on with
          | smul_tprod s m =>
              simp only [map_smul, LinearMap.smul_apply, PiTensorProduct.map_tprod,
                PiTensorProduct.dualDistrib_apply, Submodule.coe_subtype,
                PiTensorProduct.piTensorBilin_tprod_tprod, smul_eq_mul]
              exact mul_left_comm _ _ _
          | add a₁ a₂ ha₁ ha₂ =>
              simp only [map_add, LinearMap.add_apply, ha₁, ha₂]
      | add y₁ y₂ hy₁ hy₂ =>
          simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
    rw [hpair, hy']
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hy_orth) _ (map_subtype_mem_piTensor A a)
  have hy'0 : y' = 0 := by
    have hdd : PiTensorProduct.dualDistrib (R := K) (M := fun i ↦ ↥(A i))
        (PiTensorProduct.map ψ y') =
        PiTensorProduct.dualDistrib (R := K) (M := fun i ↦ ↥(A i)) 0 := by
      rw [hdual0, map_zero]
    exact (PiTensorProduct.map_injective_of_injective hψ_inj)
      (PiTensorProduct.dualDistrib_injective hdd)
  have hq0 : PiTensorProduct.map q x = 0 := by rw [← hy', hy'0, map_zero]
  rwa [hq0, sub_zero] at hsub_mem

/-- Orthogonal complement of a single-slot submodule `piTensor (Function.update (fun _ ↦ ⊤) i W)`
under nondegenerate bilinear forms `L j`. -/
theorem orthogonal_piTensor_update_top {L : ∀ i, LinearMap.BilinForm K (V i)}
    (hL : ∀ i, (L i).Nondegenerate) (i : ι) (W : Submodule K (V i)) :
    (PiTensorProduct.piTensorBilin L).orthogonal
        (piTensor (Function.update (fun _ ↦ ⊤) i W)) =
      piTensor (Function.update (fun _ ↦ ⊤) i ((L i).orthogonal W)) := by
  rw [orthogonal_piTensor]
  refine le_antisymm (iSup_le fun j ↦ ?_) ?_
  · by_cases hji : j = i
    · subst hji; simp
    · have hbot : (L j).orthogonal
          (Function.update (fun k ↦ (⊤ : Submodule K (V k))) i W j) = ⊥ := by
        rw [Function.update_of_ne hji, LinearMap.BilinForm.orthogonal_top_eq_bot (hL j)]
      rw [hbot, piTensor_update_bot]; exact bot_le
  · have hterm :
        piTensor (Function.update (fun k ↦ (⊤ : Submodule K (V k))) i ((L i).orthogonal W)) =
        piTensor (Function.update (fun k ↦ (⊤ : Submodule K (V k))) i
          ((L i).orthogonal (Function.update (fun k ↦ (⊤ : Submodule K (V k))) i W i))) := by
      simp
    rw [hterm]
    exact le_iSup (fun j ↦ piTensor (Function.update (fun k ↦ (⊤ : Submodule K (V k))) j
      ((L j).orthogonal (Function.update (fun k ↦ (⊤ : Submodule K (V k))) i W j)))) i

/-- Orthogonal complement of `⨆ i, piTensor (Function.update (fun _ ↦ ⊤) i (A i))` under
nondegenerate bilinear forms `L i`. -/
theorem orthogonal_iSup_piTensor_update {L : ∀ i, LinearMap.BilinForm K (V i)}
    (hL : ∀ i, (L i).Nondegenerate) (A : ∀ i, Submodule K (V i)) :
    (PiTensorProduct.piTensorBilin L).orthogonal
        (⨆ i : ι, piTensor (Function.update (fun _ ↦ ⊤) i (A i))) =
      piTensor (fun i ↦ (L i).orthogonal (A i)) := by
  have horth_iSup :
      (PiTensorProduct.piTensorBilin L).orthogonal
          (⨆ i : ι, piTensor (Function.update (fun _ ↦ ⊤) i (A i))) =
        ⨅ i : ι, (PiTensorProduct.piTensorBilin L).orthogonal
          (piTensor (Function.update (fun _ ↦ ⊤) i (A i))) := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_iInf]
    refine ⟨fun hx i y hy ↦ hx y (Submodule.mem_iSup_of_mem i hy), fun hx y hy ↦ ?_⟩
    exact (iSup_le fun i z hz ↦ hx i z hz :
      (⨆ i : ι, piTensor (Function.update (fun _ ↦ ⊤) i (A i))) ≤
        LinearMap.ker ((PiTensorProduct.piTensorBilin L).flip x)) hy
  rw [horth_iSup]
  simp_rw [orthogonal_piTensor_update_top hL]
  exact (piTensor_eq_iInf_update_top (fun i ↦ (L i).orthogonal (A i))).symm

end Orthogonal

end Submodule

/-! ### Section 4: Mode-fiber spans and tensor closure -/

namespace PiTensorProduct

section ModeSpanSemiring

variable (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
variable {V : ι → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]

/-- Mode-`i` contraction map sending `φ : Module.Dual R (⨂[R] j : ({i}ᶜ : Set ι), V j)` to
`LinearMap.tensorComponent φ ((singleSlotInsertEquiv R V i).symm X) : V i`. -/
noncomputable def modeMap (i : ι) (X : ⨂[R] j, V j) :
    Module.Dual R (⨂[R] j : ({i}ᶜ : Set ι), V j) →ₗ[R] V i :=
  LinearMap.tensorComponent.flip ((singleSlotInsertEquiv R V i).symm X)

/-- Definitional unfolding of `PiTensorProduct.modeMap`. -/
theorem modeMap_def (i : ι) (X : ⨂[R] j, V j) :
    modeMap R i X = LinearMap.tensorComponent.flip ((singleSlotInsertEquiv R V i).symm X) :=
  rfl

variable {R}

/-- Evaluation of `PiTensorProduct.modeMap` at `φ`. -/
@[simp, grind =]
theorem modeMap_apply (i : ι) (X : ⨂[R] j, V j)
    (φ : Module.Dual R (⨂[R] j : ({i}ᶜ : Set ι), V j)) :
    modeMap R i X φ = LinearMap.tensorComponent φ ((singleSlotInsertEquiv R V i).symm X) :=
  rfl

/-- `PiTensorProduct.modeMap` maps `0` to `0`. -/
@[simp]
theorem modeMap_zero (i : ι) : modeMap R i (0 : ⨂[R] j, V j) = 0 := by ext φ; simp

/-- `PiTensorProduct.modeMap` is additive in `X`. -/
@[simp]
theorem modeMap_add (i : ι) (X Y : ⨂[R] j, V j) :
    modeMap R i (X + Y) = modeMap R i X + modeMap R i Y := by ext φ; simp

/-- `PiTensorProduct.modeMap` is `R`-linear in `X`. -/
@[simp]
theorem modeMap_smul (i : ι) (c : R) (X : ⨂[R] j, V j) :
    modeMap R i (c • X) = c • modeMap R i X := by ext φ; simp

/-- `PiTensorProduct.modeMap` commutes with finite sums in `X`. -/
theorem modeMap_sum {α : Type*} (s : Finset α) (i : ι) (f : α → ⨂[R] j, V j) :
    modeMap R i (∑ a ∈ s, f a) = ∑ a ∈ s, modeMap R i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Evaluation of `PiTensorProduct.modeMap` on a pure tensor `⨂ₜ[R] j, m j`. -/
@[grind =]
theorem modeMap_tprod (i : ι) (m : ∀ j, V j)
    (φ : Module.Dual R (⨂[R] j : ({i}ᶜ : Set ι), V j)) :
    modeMap R i (⨂ₜ[R] j, m j) φ = φ (⨂ₜ[R] j : ({i}ᶜ : Set ι), m j) • m i := by
  simp [modeMap]

variable (R)

/-- The mode-`i` fiber span `modeSpan R X i ≤ V i` of a tensor `X : ⨂[R] j, V j`. -/
noncomputable def modeSpan (X : ⨂[R] j, V j) (i : ι) : Submodule R (V i) :=
  LinearMap.range (modeMap R i X)

/-- Definitional unfolding of `PiTensorProduct.modeSpan`. -/
theorem modeSpan_def (X : ⨂[R] j, V j) (i : ι) :
    modeSpan R X i = LinearMap.range (modeMap R i X) :=
  rfl

variable {R}

/-- Membership characterization for `PiTensorProduct.modeSpan`. -/
theorem mem_modeSpan_iff (X : ⨂[R] j, V j) (i : ι) (v : V i) :
    v ∈ modeSpan R X i ↔ ∃ φ, modeMap R i X φ = v :=
  Iff.rfl

/-- The mode-`i` fiber span of `0` is `⊥`. -/
@[simp]
theorem modeSpan_zero (i : ι) : modeSpan R (0 : ⨂[R] j, V j) i = ⊥ := by simp [modeSpan]

/-- Subadditivity of `PiTensorProduct.modeSpan` under tensor addition. -/
theorem modeSpan_add_le (X Y : ⨂[R] j, V j) (i : ι) :
    modeSpan R (X + Y) i ≤ modeSpan R X i ⊔ modeSpan R Y i := by
  rintro _ ⟨φ, rfl⟩
  rw [modeMap_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup ⟨φ, rfl⟩ ⟨φ, rfl⟩

/-- Monotonicity of `PiTensorProduct.modeSpan` under scalar multiplication. -/
theorem modeSpan_smul_le (c : R) (X : ⨂[R] j, V j) (i : ι) :
    modeSpan R (c • X) i ≤ modeSpan R X i := by
  rintro _ ⟨φ, rfl⟩
  rw [modeMap_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ c ⟨φ, rfl⟩

/-- The mode-`i` fiber span of a pure tensor `⨂ₜ[R] j, m j` is contained in `R ∙ m i`. -/
theorem modeSpan_tprod_le (m : ∀ j, V j) (i : ι) :
    modeSpan R (⨂ₜ[R] j, m j) i ≤ R ∙ m i := by
  rintro _ ⟨φ, rfl⟩; rw [modeMap_tprod]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Upper bound on the mode-`i` fiber span of a finite sum of pure tensors. -/
theorem modeSpan_sum_tprod_le (r : ℕ) (u : Fin r → ∀ j, V j) (i : ι) :
    modeSpan R (∑ s : Fin r, ⨂ₜ[R] j, u s j) i ≤
      Submodule.span R (Set.range (fun s ↦ u s i)) := by
  rintro _ ⟨φ, rfl⟩
  rw [modeMap_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [modeMap_tprod]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- Coordinate mode-fiber bridge via `PiTensorProduct.piFunEquiv`. -/
theorem modeSpan_piFunEquiv [Finite ι] {κ : ι → Type*} [∀ j, Finite (κ j)]
    (T : ⨂[R] j, (κ j → R)) (i : ι) :
    modeSpan R T i =
      Submodule.span R (Set.range fun s : (∀ j : ({i}ᶜ : Set ι), κ j) ↦
        fun t : κ i ↦ piFunEquiv (R := R) κ T (Function.subtypeNeLift i s t)) := by
  classical
  cases nonempty_fintype ι
  have hκ_fin : ∀ j, Fintype (κ j) := fun j ↦ Fintype.ofFinite (κ j)
  let eCompl : (⨂[R] j : ({i}ᶜ : Set ι), (κ j → R)) ≃ₗ[R]
      ((∀ j : ({i}ᶜ : Set ι), κ j) → R) :=
    piFunEquiv (R := R) (fun j : ({i}ᶜ : Set ι) ↦ κ j)
  let δ : (∀ j : ({i}ᶜ : Set ι), κ j) →
      Module.Dual R (⨂[R] j : ({i}ᶜ : Set ι), (κ j → R)) :=
    fun s ↦ LinearMap.proj s ∘ₗ eCompl.toLinearMap
  have hδ : ∀ s : (∀ j : ({i}ᶜ : Set ι), κ j),
      modeMap R i T (δ s) =
        fun t : κ i ↦ piFunEquiv (R := R) κ T (Function.subtypeNeLift i s t) := fun s ↦ by
    induction T using PiTensorProduct.induction_on with
    | smul_tprod r f =>
        ext t
        simp only [modeMap_smul, LinearMap.smul_apply, modeMap_tprod, Pi.smul_apply, smul_eq_mul,
          map_smul, piFunEquiv_tprod_apply, δ, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.proj_apply, eCompl]
        congr 1
        rw [Fintype.prod_eq_mul_prod_subtype_ne
          (fun j ↦ f j (Function.subtypeNeLift i s t j)) i,
          Function.subtypeNeLift_compl_self, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun j _ ↦
          congrArg (f j.1) (Function.subtypeNeLift_compl_of_ne i s t j.1 j.2).symm
    | add T₁ T₂ h₁ h₂ =>
        ext t; simp only [modeMap_add, LinearMap.add_apply, Pi.add_apply, map_add, h₁, h₂]
  apply le_antisymm
  · rintro _ ⟨φ, rfl⟩
    let φ' : Module.Dual R ((∀ j : ({i}ᶜ : Set ι), κ j) → R) := φ ∘ₗ eCompl.symm.toLinearMap
    have hφ_eq : φ = ∑ s : (∀ j : ({i}ᶜ : Set ι), κ j), φ' (Pi.single s 1) • δ s := by
      apply LinearMap.ext; intro z
      have hz' : z = ∑ s : (∀ j : ({i}ᶜ : Set ι), κ j),
          eCompl z s • eCompl.symm (Pi.single s 1) := by
        apply eCompl.injective
        simpa [map_sum, map_smul, Pi.basisFun_apply] using
          ((Pi.basisFun R (∀ j : ({i}ᶜ : Set ι), κ j)).sum_repr (eCompl z)).symm
      conv_lhs => rw [hz', map_sum]
      simp only [map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply, δ,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply, φ']
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    rw [hφ_eq, map_sum]
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    rw [LinearMap.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, (hδ s).symm⟩)
  · rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; exact ⟨δ s, hδ s⟩

end ModeSpanSemiring

section ModeSpanField

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
variable {V : ι → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

/-- Over a field `K`, `PiTensorProduct.modeSpan K X i` is invariant under nonzero scaling. -/
theorem modeSpan_smul_of_ne_zero {c : K} (hc : c ≠ 0) (X : ⨂[K] j, V j) (i : ι) :
    modeSpan K (c • X) i = modeSpan K X i := by
  refine le_antisymm (modeSpan_smul_le c X i) ?_
  have hinv := modeSpan_smul_le c⁻¹ (c • X) i
  rwa [inv_smul_smul₀ hc] at hinv

/-- Over a field `K` and a finite index type `ι`, if `m j ≠ 0` for all `j ≠ i`, then
`modeSpan K (⨂ₜ[K] j, m j) i = K ∙ m i`. -/
theorem modeSpan_tprod_of_ne_zero [Finite ι] {m : ∀ j, V j} (i : ι)
    (hm : ∀ j, j ≠ i → m j ≠ 0) :
    modeSpan K (⨂ₜ[K] j, m j) i = K ∙ m i := by
  refine le_antisymm (modeSpan_tprod_le m i) ?_
  rw [Submodule.span_singleton_le_iff_mem]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K
    (tprod_ne_zero_pi_tensor_product (K := K) (V := fun j : ({i}ᶜ : Set ι) ↦ V j.1) fun j ↦
      hm j.1 j.2)
  exact ⟨φ, by rw [modeMap_tprod, hφ, one_smul]⟩

/-- Unconditional finite-dimensionality of `PiTensorProduct.modeSpan K X i` over a field `K`. -/
theorem finiteDimensional_modeSpan (X : ⨂[K] j, V j) (i : ι) :
    FiniteDimensional K ↥(modeSpan K X i) := by
  induction X using PiTensorProduct.induction_on with
  | smul_tprod r m =>
      exact Submodule.finiteDimensional_of_le
        ((modeSpan_smul_le r _ i).trans (modeSpan_tprod_le m i))
  | add X₁ X₂ _ _ => exact Submodule.finiteDimensional_of_le (modeSpan_add_le X₁ X₂ i)

/-- Over a field `K`, `X ∈ Submodule.piTensor (Function.update (fun _ ↦ ⊤) i W)` if and only if
`modeSpan K X i ≤ W`. -/
theorem mem_piTensor_update_top_iff (X : ⨂[K] j, V j) (i : ι) (W : Submodule K (V i)) :
    X ∈ Submodule.piTensor (Function.update (fun _ ↦ ⊤) i W) ↔ modeSpan K X i ≤ W := by
  let e := (singleSlotInsertEquiv K V i).symm
  have hmem : X ∈ Submodule.piTensor (Function.update (fun _ ↦ ⊤) i W) ↔
      e X ∈ (Submodule.piTensor (Function.update (fun _ ↦ ⊤) i W)).map e.toLinearMap :=
    ⟨fun h ↦ Submodule.mem_map_of_mem h, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩
  rw [hmem, Submodule.map_symm_singleSlotInsertEquiv_piTensor_update_top, LinearMap.rTensor_def,
    Submodule.tensor_mem_range_iff_forall_tensorComponent_mem]
  exact ⟨by rintro h _ ⟨φ, rfl⟩; exact h φ, fun h φ ↦ h (LinearMap.mem_range_self _ φ)⟩

/-- Over a field `K` and a finite index type `ι`, `X ∈ Submodule.piTensor A` if and only if
`modeSpan K X i ≤ A i` for every `i : ι`. -/
theorem mem_piTensor_iff [Finite ι] (X : ⨂[K] j, V j) (A : ∀ i, Submodule K (V i)) :
    X ∈ Submodule.piTensor A ↔ ∀ i, modeSpan K X i ≤ A i := by
  rw [Submodule.piTensor_eq_iInf_update_top, Submodule.mem_iInf]
  exact forall_congr' fun i ↦ mem_piTensor_update_top_iff X i (A i)

/-- In any minimal-rank decomposition `X = ∑ s : Fin r, ⨂ₜ[K] j, u s j` with
`r = tensorRank K V X`, `modeSpan K X i` equals `Submodule.span K (Set.range (fun s ↦ u s i))`. -/
theorem modeSpan_sum_tprod_eq_of_tensorRank_eq {r : ℕ} {u : Fin r → ∀ j, V j}
    {X : ⨂[K] j, V j} (hr : r = tensorRank K V X)
    (hX : X = ∑ s : Fin r, ⨂ₜ[K] j, u s j) (i : ι) :
    modeSpan K X i = Submodule.span K (Set.range (fun s ↦ u s i)) := by
  refine le_antisymm (hX ▸ modeSpan_sum_tprod_le r u i) ?_
  rw [Submodule.span_le]
  rintro _ ⟨s₀, rfl⟩
  by_contra hnot
  have hdisj : modeSpan K X i ⊓ (K ∙ u s₀ i) = ⊥ := by
    rw [eq_bot_iff]; rintro v ⟨hvW, hvs⟩; rw [Submodule.mem_bot]
    rcases Submodule.mem_span_singleton.mp hvs with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hnot (by simpa [hc] using Submodule.smul_mem (modeSpan K X i) c⁻¹ hvW))
  obtain ⟨π, hπ_id, hπ_zero⟩ := Submodule.exists_linearMap_id_on_of_inf_eq_bot hdisj
  let F : (⨂[K] j, V j) →ₗ[K] (⨂[K] j, V j) :=
    map (Function.update (fun _ ↦ LinearMap.id) i π)
  have hFX : F X = X := by
    have hX_mem : X ∈ Submodule.piTensor (Function.update (fun _ ↦ ⊤) i (modeSpan K X i)) :=
      (mem_piTensor_update_top_iff X i (modeSpan K X i)).mpr le_rfl
    have hle : Submodule.piTensor (Function.update (fun _ ↦ ⊤) i (modeSpan K X i)) ≤
        LinearMap.ker (F - LinearMap.id) := Submodule.piTensor_le_iff.mpr fun f hf ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      simp only [F, map_tprod]; congr 1; ext j
      by_cases hj : j = i
      · subst hj; simpa using hπ_id (f j) (by simpa using hf j)
      · simp [hj]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hX_mem))
  have hs₀_zero : F (⨂ₜ[K] j, u s₀ j) = 0 := by
    simp only [F, map_tprod]
    exact (tprod K).map_coord_zero i
      (by simpa using hπ_zero (u s₀ i) (Submodule.mem_span_singleton_self _))
  have hX_drop : X = ∑ s ∈ Finset.univ.erase s₀, ⨂ₜ[K] j,
      Function.update (fun _ ↦ LinearMap.id) i π j (u s j) := by
    calc X = F X := hFX.symm
      _ = ∑ s : Fin r, F (⨂ₜ[K] j, u s j) := by rw [hX, map_sum]
      _ = ∑ s ∈ Finset.univ.erase s₀, F (⨂ₜ[K] j, u s j) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀), hs₀_zero, zero_add]
      _ = _ := Finset.sum_congr rfl fun s _ ↦ map_tprod _ _
  have hcard : (Finset.univ.erase s₀).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_fin]
  let e : Fin (r - 1) ≃ {s : Fin r // s ∈ Finset.univ.erase s₀} :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (Finset.univ.erase s₀)).trans hcard)).symm
  have hrank_le : HasTensorRankAtMost K V (r - 1) X := by
    refine ⟨fun k j ↦ Function.update (fun _ ↦ LinearMap.id) i π j (u (e k).1 j), ?_⟩
    rw [hX_drop, ← Finset.sum_coe_sort (Finset.univ.erase s₀)]
    let g : {s : Fin r // s ∈ Finset.univ.erase s₀} → ⨂[K] j, V j :=
      fun s ↦ ⨂ₜ[K] j, Function.update (fun _ ↦ LinearMap.id) i π j (u s.1 j)
    change (∑ k : Fin (r - 1), g (e k)) = ∑ s : {s : Fin r // s ∈ Finset.univ.erase s₀}, g s
    exact Equiv.sum_comp e g
  have hne_ι : Nonempty ι := ⟨i⟩
  have hle : tensorRank K V X ≤ r - 1 := tensorRank_le_iff.mpr hrank_le
  have hr_pos : 0 < r := Fin.pos s₀
  omega

end ModeSpanField

/-! ### Tensor closure -/

section TensorClosureSemiring

variable {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
variable {V : ι → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]

/-- For `C ≤ ⨂[R] j, V j`, the mode-`i` span sum `⨆ X ∈ C, modeSpan R X i`. -/
noncomputable def modeSpanSum (C : Submodule R (⨂[R] j, V j)) (i : ι) : Submodule R (V i) :=
  ⨆ X ∈ C, modeSpan R X i

/-- Definitional unfolding of `PiTensorProduct.modeSpanSum`. -/
theorem modeSpanSum_def (C : Submodule R (⨂[R] j, V j)) (i : ι) :
    modeSpanSum C i = ⨆ X ∈ C, modeSpan R X i :=
  rfl

/-- For every `X ∈ C`, `modeSpan R X i ≤ modeSpanSum C i`. -/
theorem modeSpan_le_modeSpanSum {C : Submodule R (⨂[R] j, V j)} {X : ⨂[R] j, V j}
    (hX : X ∈ C) (i : ι) :
    modeSpan R X i ≤ modeSpanSum C i :=
  le_biSup (fun Y ↦ modeSpan R Y i) hX

/-- Inclusion out of `PiTensorProduct.modeSpanSum C i` reduces to each `X ∈ C`. -/
theorem modeSpanSum_le_iff {C : Submodule R (⨂[R] j, V j)} {i : ι} {W : Submodule R (V i)} :
    modeSpanSum C i ≤ W ↔ ∀ X ∈ C, modeSpan R X i ≤ W :=
  iSup₂_le_iff

/-- Monotonicity of `PiTensorProduct.modeSpanSum` in `C`. -/
theorem modeSpanSum_mono {C₁ C₂ : Submodule R (⨂[R] j, V j)} (h : C₁ ≤ C₂) (i : ι) :
    modeSpanSum C₁ i ≤ modeSpanSum C₂ i :=
  iSup₂_le fun _ hX ↦ modeSpan_le_modeSpanSum (h hX) i

/-- `PiTensorProduct.modeSpanSum ⊥ i = ⊥`. -/
@[simp]
theorem modeSpanSum_bot (i : ι) :
    modeSpanSum (⊥ : Submodule R (⨂[R] j, V j)) i = ⊥ := by
  rw [eq_bot_iff, modeSpanSum_le_iff]
  intro X hX; rw [(Submodule.mem_bot R).mp hX, modeSpan_zero]

/-- The tensor closure of `C ≤ ⨂[R] j, V j`:
`Submodule.piTensor (fun i ↦ ⨆ X ∈ C, modeSpan R X i)`. -/
noncomputable def tensorClosure (C : Submodule R (⨂[R] j, V j)) : Submodule R (⨂[R] j, V j) :=
  Submodule.piTensor (fun i ↦ ⨆ X ∈ C, modeSpan R X i)

/-- Definitional unfolding of `PiTensorProduct.tensorClosure`. -/
theorem tensorClosure_def (C : Submodule R (⨂[R] j, V j)) :
    tensorClosure C = Submodule.piTensor (fun i ↦ ⨆ X ∈ C, modeSpan R X i) :=
  rfl

/-- `PiTensorProduct.tensorClosure` expressed via `PiTensorProduct.modeSpanSum`. -/
theorem tensorClosure_eq_piTensor_modeSpanSum (C : Submodule R (⨂[R] j, V j)) :
    tensorClosure C = Submodule.piTensor (modeSpanSum C) :=
  rfl

/-- Monotonicity of `PiTensorProduct.tensorClosure`. -/
theorem tensorClosure_mono {C₁ C₂ : Submodule R (⨂[R] j, V j)} (h : C₁ ≤ C₂) :
    tensorClosure C₁ ≤ tensorClosure C₂ :=
  Submodule.piTensor_mono fun i ↦ modeSpanSum_mono h i

/-- Over a nonempty index type `ι`, the tensor closure of `⊥` is `⊥`. -/
@[simp]
theorem tensorClosure_bot [Nonempty ι] :
    tensorClosure (⊥ : Submodule R (⨂[R] j, V j)) = ⊥ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Submodule.piTensor_bot_of_exists_eq_bot ⟨i, modeSpanSum_bot i⟩

end TensorClosureSemiring

section TensorClosureField

variable {K : Type*} [Field K] {ι : Type*} [Finite ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

/-- Extensive property: `C ≤ PiTensorProduct.tensorClosure C`. -/
theorem le_tensorClosure (C : Submodule K (⨂[K] j, V j)) : C ≤ tensorClosure C := fun X hX ↦ by
  rw [tensorClosure_eq_piTensor_modeSpanSum, mem_piTensor_iff]
  exact fun i ↦ modeSpan_le_modeSpanSum hX i

/-- Infimum characterization: `PiTensorProduct.tensorClosure C` is the smallest submodule tensor
product containing `C`. -/
theorem tensorClosure_eq_sInf (C : Submodule K (⨂[K] j, V j)) :
    tensorClosure C =
      sInf {S : Submodule K (⨂[K] j, V j) |
        C ≤ S ∧ ∃ A : ∀ i, Submodule K (V i), S = Submodule.piTensor A} := by
  refine le_antisymm (le_sInf ?_) (sInf_le ⟨le_tensorClosure C, modeSpanSum C, rfl⟩)
  rintro S ⟨hCS, A, rfl⟩
  rw [tensorClosure_eq_piTensor_modeSpanSum]
  exact Submodule.piTensor_mono fun i ↦ modeSpanSum_le_iff.mpr fun X hX ↦
    (mem_piTensor_iff X A).mp (hCS hX) i

/-- Idempotence of `PiTensorProduct.tensorClosure`. -/
@[simp]
theorem tensorClosure_idem (C : Submodule K (⨂[K] j, V j)) :
    tensorClosure (tensorClosure C) = tensorClosure C := by
  refine le_antisymm ?_ (le_tensorClosure (tensorClosure C))
  rw [tensorClosure_eq_piTensor_modeSpanSum, tensorClosure_eq_piTensor_modeSpanSum]
  exact Submodule.piTensor_mono fun i ↦ modeSpanSum_le_iff.mpr fun X hX ↦
    (mem_piTensor_iff X (modeSpanSum C)).mp hX i

/-- The tensor closure of `⊤` is `⊤`. -/
@[simp]
theorem tensorClosure_top : tensorClosure (⊤ : Submodule K (⨂[K] j, V j)) = ⊤ :=
  eq_top_iff.mpr (le_tensorClosure ⊤)

/-- Every submodule tensor product `Submodule.piTensor A` is closed under
`PiTensorProduct.tensorClosure`. -/
@[simp]
theorem tensorClosure_piTensor (A : ∀ i, Submodule K (V i)) :
    tensorClosure (Submodule.piTensor A) = Submodule.piTensor A := by
  refine le_antisymm ?_ (le_tensorClosure (Submodule.piTensor A))
  rw [tensorClosure_eq_piTensor_modeSpanSum]
  exact Submodule.piTensor_mono fun i ↦ modeSpanSum_le_iff.mpr fun X hX ↦
    (mem_piTensor_iff X A).mp hX i

/-- Fixed-point characterization: `PiTensorProduct.tensorClosure C = C` iff `C` equals
`Submodule.piTensor A` for some factor family `A`. -/
theorem tensorClosure_eq_self_iff {C : Submodule K (⨂[K] j, V j)} :
    tensorClosure C = C ↔ ∃ A : ∀ i, Submodule K (V i), C = Submodule.piTensor A :=
  ⟨fun h ↦ ⟨modeSpanSum C, h.symm⟩, fun ⟨A, hA⟩ ↦ hA ▸ tensorClosure_piTensor A⟩

end TensorClosureField

end PiTensorProduct

/-! ### Section 5: Concrete `[Nontrivial]` positive and negative witnesses on `Fin 2 → K` -/

section Witnesses

private def finTwoDotBilin (K : Type*) [Field K] :
    LinearMap.BilinForm K (Fin 2 → K) :=
  LinearMap.BilinForm.linMulLin (LinearMap.proj 0) (LinearMap.proj 0) +
    LinearMap.BilinForm.linMulLin (LinearMap.proj 1) (LinearMap.proj 1)

private lemma nondegenerate_finTwoDotBilin (K : Type*) [Field K] :
    (finTwoDotBilin K).Nondegenerate := by
  have hsymm : (finTwoDotBilin K).IsSymm := ⟨fun x y ↦ by simp [finTwoDotBilin, mul_comm]⟩
  have hleft : (finTwoDotBilin K).SeparatingLeft := fun x hx ↦ by
    ext i; fin_cases i
    · simpa [finTwoDotBilin] using hx ![(1 : K), 0]
    · simpa [finTwoDotBilin] using hx ![(0 : K), 1]
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [hsymm.eq]; exact hy x⟩

private lemma finrank_finTwo_tensor_finTwo (K : Type*) [Field K] :
    Module.finrank K (⨂[K] _ : Fin 2, (Fin 2 → K)) = 4 := by
  simpa using PiTensorProduct.finrank_piTensorProduct_of_finrank_eq_two
    (ι := Fin 2) (V := fun _ ↦ Fin 2 → K) (fun _ ↦ Module.finrank_fin_fun K)

/-- Positive witness on `Fin 2 → K`: there exist a family of lines `A` and a nonzero tensor
`X ∈ Submodule.piTensor A` with `Submodule.piTensor A ≠ ⊥`, `Submodule.piTensor A ≠ ⊤`, and
`Module.finrank K (Submodule.piTensor A) = 1`. -/
theorem Submodule.exists_nontrivial_mem_piTensor_fin_two (K : Type*) [Field K] :
    ∃ (A : Fin 2 → Submodule K (Fin 2 → K)) (X : ⨂[K] _ : Fin 2, (Fin 2 → K)),
      Nontrivial (Fin 2 → K) ∧ X ≠ 0 ∧ X ∈ Submodule.piTensor A ∧
        Submodule.piTensor A ≠ ⊥ ∧ Submodule.piTensor A ≠ ⊤ ∧
          Module.finrank K ↥(Submodule.piTensor A) = 1 := by
  let e₀ : Fin 2 → K := ![(1 : K), 0]
  have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let A : Fin 2 → Submodule K (Fin 2 → K) := fun _ ↦ K ∙ e₀
  let X : ⨂[K] _ : Fin 2, (Fin 2 → K) := ⨂ₜ[K] _ : Fin 2, e₀
  have hX_ne : X ≠ 0 := PiTensorProduct.tprod_ne_zero_pi_tensor_product fun _ ↦ he₀
  have hX_mem : X ∈ Submodule.piTensor A :=
    Submodule.tprod_mem_piTensor fun _ ↦ Submodule.mem_span_singleton_self e₀
  have hdim : Module.finrank K ↥(Submodule.piTensor A) = 1 := by
    rw [Submodule.finrank_piTensor]; simp [A, finrank_span_singleton he₀]
  refine ⟨A, X, inferInstance, hX_ne, hX_mem,
    fun hbot ↦ hX_ne ((Submodule.mem_bot K).mp (hbot ▸ hX_mem)), fun htop ↦ ?_, hdim⟩
  have h4 := finrank_finTwo_tensor_finTwo K
  rw [htop, finrank_top, h4] at hdim
  omega

/-- Negative membership witness on `Fin 2 → K`: the entangled tensor `e₀ ⊗ e₀ + e₁ ⊗ e₁` does
not belong to `Submodule.piTensor (fun _ ↦ K ∙ e₀)`. -/
theorem Submodule.exists_nontrivial_notMem_piTensor_fin_two (K : Type*) [Field K] :
    ∃ (A : Fin 2 → Submodule K (Fin 2 → K)) (T : ⨂[K] _ : Fin 2, (Fin 2 → K)),
      Nontrivial (Fin 2 → K) ∧ T ≠ 0 ∧ T ∉ Submodule.piTensor A := by
  let e₀ : Fin 2 → K := ![(1 : K), 0]
  let e₁ : Fin 2 → K := ![(0 : K), 1]
  let A : Fin 2 → Submodule K (Fin 2 → K) := fun _ ↦ K ∙ e₀
  let T : ⨂[K] _ : Fin 2, (Fin 2 → K) := (⨂ₜ[K] _ : Fin 2, e₀) + (⨂ₜ[K] _ : Fin 2, e₁)
  let φ : Module.Dual K (⨂[K] _ : Fin 2, (Fin 2 → K)) :=
    PiTensorProduct.dualDistrib (⨂ₜ[K] _ : Fin 2, LinearMap.proj (R := K) (1 : Fin 2))
  have hφT : φ T = 1 := by simp [φ, T, e₀, e₁]
  refine ⟨A, T, inferInstance, fun h0 ↦ one_ne_zero (hφT.symm.trans (by rw [h0, map_zero])),
    fun hmem ↦ ?_⟩
  have hφA : Submodule.piTensor A ≤ LinearMap.ker φ := Submodule.piTensor_le_iff.mpr fun f hf ↦ by
    rw [LinearMap.mem_ker]
    rcases Submodule.mem_span_singleton.mp (hf 0) with ⟨c, hc⟩
    have hf01 : f 0 1 = 0 := by simpa [e₀] using congrFun hc.symm 1
    simp [φ, Fin.prod_univ_two, hf01]
  exact one_ne_zero (hφT.symm.trans (LinearMap.mem_ker.mp (hφA hmem)))

/-- Non-commutation witness with suprema on `Fin 2 → K`: `(L₀ ⊔ L₁) ⊗ (L₀ ⊔ L₁) = ⊤`, whereas
`(L₀ ⊗ L₀) ⊔ (L₁ ⊗ L₁) ≠ ⊤`. -/
theorem Submodule.exists_nontrivial_piTensor_sup_ne_top_fin_two (K : Type*) [Field K] :
    ∃ A B : Fin 2 → Submodule K (Fin 2 → K),
      Nontrivial (Fin 2 → K) ∧
        Submodule.piTensor (fun i ↦ A i ⊔ B i) = ⊤ ∧
          Submodule.piTensor A ⊔ Submodule.piTensor B ≠ ⊤ := by
  let e₀ : Fin 2 → K := ![(1 : K), 0]
  let e₁ : Fin 2 → K := ![(0 : K), 1]
  have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have he₁ : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  let A : Fin 2 → Submodule K (Fin 2 → K) := fun _ ↦ K ∙ e₀
  let B : Fin 2 → Submodule K (Fin 2 → K) := fun _ ↦ K ∙ e₁
  have hsup_top : ∀ i : Fin 2, A i ⊔ B i = ⊤ := fun _ ↦ by
    rw [eq_top_iff]; rintro v -
    have hv : v = v 0 • e₀ + v 1 • e₁ := by ext j; fin_cases j <;> simp [e₀, e₁]
    rw [hv]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine ⟨A, B, inferInstance, by simp [hsup_top], fun htop ↦ ?_⟩
  have hdimA : Module.finrank K ↥(Submodule.piTensor A) = 1 := by
    rw [Submodule.finrank_piTensor]; simp [A, finrank_span_singleton he₀]
  have hdimB : Module.finrank K ↥(Submodule.piTensor B) = 1 := by
    rw [Submodule.finrank_piTensor]; simp [B, finrank_span_singleton he₁]
  have hle := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.piTensor A) (Submodule.piTensor B)
  rw [htop, finrank_top, finrank_finTwo_tensor_finTwo, hdimA, hdimB] at hle
  omega

/-- Bilinear orthogonal witness on `Fin 2 → K`: under the dot product `L`, `piTensorBilin L` is
nondegenerate, `e₁ ⊗ e₀` lies in the orthogonal complement of `Submodule.piTensor (fun _ ↦ K ∙ e₀)`,
and `e₀ ⊗ e₀` does not. -/
theorem Submodule.exists_nontrivial_orthogonal_piTensor_fin_two (K : Type*) [Field K] :
    ∃ (L : Fin 2 → LinearMap.BilinForm K (Fin 2 → K)) (A : Fin 2 → Submodule K (Fin 2 → K))
      (x y : ⨂[K] _ : Fin 2, (Fin 2 → K)),
      Nontrivial (Fin 2 → K) ∧ (PiTensorProduct.piTensorBilin L).Nondegenerate ∧
        x ∈ (PiTensorProduct.piTensorBilin L).orthogonal (Submodule.piTensor A) ∧
          y ∉ (PiTensorProduct.piTensorBilin L).orthogonal (Submodule.piTensor A) := by
  let e₀ : Fin 2 → K := ![(1 : K), 0]
  let e₁ : Fin 2 → K := ![(0 : K), 1]
  let L : Fin 2 → LinearMap.BilinForm K (Fin 2 → K) := fun _ ↦ finTwoDotBilin K
  let A : Fin 2 → Submodule K (Fin 2 → K) := fun _ ↦ K ∙ e₀
  let x : ⨂[K] _ : Fin 2, (Fin 2 → K) := ⨂ₜ[K] i, if i = 0 then e₁ else e₀
  let y : ⨂[K] _ : Fin 2, (Fin 2 → K) := ⨂ₜ[K] _ : Fin 2, e₀
  refine ⟨L, A, x, y, inferInstance,
    PiTensorProduct.nondegenerate_piTensorBilin (fun _ ↦ nondegenerate_finTwoDotBilin K), ?_, ?_⟩
  · rw [Submodule.orthogonal_piTensor]
    refine Submodule.mem_iSup_of_mem 0 (Submodule.tprod_mem_piTensor fun j ↦ ?_)
    fin_cases j
    · have h00 : (if (0 : Fin 2) = 0 then e₁ else e₀) = e₁ := rfl
      change (if (0 : Fin 2) = 0 then e₁ else e₀) ∈
        Function.update (fun _ ↦ (⊤ : Submodule K (Fin 2 → K))) 0 ((L 0).orthogonal (A 0)) 0
      rw [Function.update_self, h00, LinearMap.BilinForm.mem_orthogonal_iff]
      rintro v hv; rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      simp [L, finTwoDotBilin, e₀, e₁]
    · simp
  · intro hy
    have h0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hy) y
      (Submodule.tprod_mem_piTensor fun _ ↦ Submodule.mem_span_singleton_self e₀)
    simp [y, L, finTwoDotBilin, e₀] at h0

/-- Strict closure witness on `Fin 2 → K`: `C = K ∙ (e₀ ⊗ e₀ + e₁ ⊗ e₁)` is strictly contained
in `PiTensorProduct.tensorClosure C = ⊤`, and is not of the form `Submodule.piTensor A`. -/
theorem PiTensorProduct.exists_nontrivial_tensorClosure_strict_fin_two (K : Type*) [Field K] :
    ∃ C : Submodule K (⨂[K] _ : Fin 2, (Fin 2 → K)),
      Nontrivial (Fin 2 → K) ∧ C < tensorClosure C ∧ tensorClosure C = ⊤ ∧
        ¬ ∃ A : Fin 2 → Submodule K (Fin 2 → K), C = Submodule.piTensor A := by
  let e₀ : Fin 2 → K := ![(1 : K), 0]
  let e₁ : Fin 2 → K := ![(0 : K), 1]
  let T : ⨂[K] _ : Fin 2, (Fin 2 → K) := (⨂ₜ[K] _ : Fin 2, e₀) + (⨂ₜ[K] _ : Fin 2, e₁)
  let C : Submodule K (⨂[K] _ : Fin 2, (Fin 2 → K)) := K ∙ T
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    let φ : Module.Dual K (⨂[K] _ : Fin 2, (Fin 2 → K)) :=
      dualDistrib (⨂ₜ[K] _ : Fin 2, LinearMap.proj (R := K) (0 : Fin 2))
    have h1 : φ T = 1 := by simp [φ, T, e₀, e₁]
    rw [h0, map_zero] at h1; exact zero_ne_one h1
  have hmode : ∀ i : Fin 2, modeSpan K T i = ⊤ := fun i ↦ by
    rw [eq_top_iff]; rintro v -
    have hv : v = v 0 • e₀ + v 1 • e₁ := by ext j; fin_cases j <;> simp [e₀, e₁]
    let φ₀ : Module.Dual K (⨂[K] _ : ({i}ᶜ : Set (Fin 2)), (Fin 2 → K)) :=
      dualDistrib (⨂ₜ[K] _ : ({i}ᶜ : Set (Fin 2)), LinearMap.proj (R := K) (0 : Fin 2))
    let φ₁ : Module.Dual K (⨂[K] _ : ({i}ᶜ : Set (Fin 2)), (Fin 2 → K)) :=
      dualDistrib (⨂ₜ[K] _ : ({i}ᶜ : Set (Fin 2)), LinearMap.proj (R := K) (1 : Fin 2))
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := by
      fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
    have he₀_mem : e₀ ∈ modeSpan K T i := ⟨φ₀, by
      have hp0 : (∏ _ : ({i}ᶜ : Set (Fin 2)), LinearMap.proj (R := K) (0 : Fin 2) e₀) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by simp [e₀]
      have hp1 : (∏ _ : ({i}ᶜ : Set (Fin 2)), LinearMap.proj (R := K) (0 : Fin 2) e₁) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (by simp [e₁])
      simp only [T, modeMap_add, LinearMap.add_apply, modeMap_tprod, φ₀, dualDistrib_apply,
        hp0, hp1, one_smul, zero_smul, add_zero]⟩
    have he₁_mem : e₁ ∈ modeSpan K T i := ⟨φ₁, by
      have hp0 : (∏ _ : ({i}ᶜ : Set (Fin 2)), LinearMap.proj (R := K) (1 : Fin 2) e₀) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (by simp [e₀])
      have hp1 : (∏ _ : ({i}ᶜ : Set (Fin 2)), LinearMap.proj (R := K) (1 : Fin 2) e₁) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by simp [e₁]
      simp only [T, modeMap_add, LinearMap.add_apply, modeMap_tprod, φ₁, dualDistrib_apply,
        hp0, hp1, zero_smul, one_smul, zero_add]⟩
    rw [hv]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ he₀_mem)
      (Submodule.smul_mem _ _ he₁_mem)
  have hcl : tensorClosure C = ⊤ := by
    rw [tensorClosure_eq_piTensor_modeSpanSum, ← Submodule.piTensor_top]
    congr 1; funext i; rw [eq_top_iff, ← hmode i]
    exact modeSpan_le_modeSpanSum (Submodule.mem_span_singleton_self T) i
  have hdim_ne : C ≠ ⊤ := fun hC ↦ by
    have hdim : Module.finrank K ↥C = 1 := finrank_span_singleton hT_ne
    rw [hC, finrank_top, finrank_finTwo_tensor_finTwo] at hdim; omega
  refine ⟨C, inferInstance, lt_of_le_of_ne (le_tensorClosure C) fun h ↦ hdim_ne (h.trans hcl),
    hcl, fun hA ↦ hdim_ne ((tensorClosure_eq_self_iff.mpr hA).symm.trans hcl)⟩

end Witnesses
