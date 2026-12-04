module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import PaperLib.Combinatorics.Additive.BoxNorm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finiteness

/-!
# Bilinear Rank, Subspace Regularity, and Counting over Finite Fields

This module develops bilinear rank (`LinearMap.bilinRank`), subspace restriction bounds, the
bilinear regularity lemma, and the bilinear counting lemma over `ZMod 2`:

1. **Bilinear rank**: `Module.finrank K (LinearMap.range β)`, agreeing with representing linear
   maps via nondegenerate pairings (`bilinRank_eq_finrank_range_of_nondegenerate`), invariant under
   transposition (`bilinRank_flip`), nonzero scaling, negation, and linear equivalences.
2. **Rank-one decompositions**: `bilinRank_le_iff_exists_sum_mul` and exact determination
   `bilinRank_eq_of_linearIndependent` for linearly independent functional families.
3. **Low-rank annihilation and restriction**: `exists_submodule_restrict_eq_zero` and the
   codimension bounds `bilinRank_le_comp_subtype_add_codim` and
   `bilinRank_le_compl₁₂_subtype_add_codim`.
4. **Bilinear regularity lemma (`LinearMap.bilRegularityLemma`)**: over any field `K`, passing to
   a bounded-codimension subspace `U'` where every `(β j)|_{U'×U'}` is spanned by `ρ|_{U'×U'}`
   and forms `α` whose nontrivial combinations have rank `≥ m`.
5. **Exponential sums and counting over `ZMod 2`**: `expect_neg_one_pow_bilinForm` and
   `bilCountingLemma` (via `Finset.norm_avg_prod_pow_le_boxNormAvg_re`) with surjectivity.

## Main declarations

* `LinearMap.bilinRank`, `LinearMap.bilinRank_def`,
  `LinearMap.bilinRank_eq_finrank_range_of_nondegenerate`, `LinearMap.bilinRank_zero`,
  `LinearMap.bilinRank_smul`, `LinearMap.bilinRank_smul_le`, `LinearMap.bilinRank_neg`,
  `LinearMap.bilinRank_congr`, `LinearMap.bilinRank_add_le`, `LinearMap.bilinRank_sum_le`,
  `LinearMap.bilinRank_comp_le`, `LinearMap.bilinRank_compl₂_le`,
  `LinearMap.bilinRank_compl₁₂_le`, `LinearMap.bilinRank_flip`
* `LinearMap.bilinRank_le_of_exists_sum_mul`, `LinearMap.bilinRank_eq_of_linearIndependent`,
  `LinearMap.bilinRank_le_iff_exists_sum_mul`
* `LinearMap.finrank_quotient_ker_eq_bilinRank`, `LinearMap.finrank_ker_add_bilinRank`,
  `LinearMap.exists_submodule_restrict_eq_zero`, `LinearMap.exists_submodule_compl₁₂_eq_zero`,
  `LinearMap.exists_submodule_bilin_eq_zero_two_sided`,
  `LinearMap.bilinRank_le_comp_subtype_add_codim`,
  `LinearMap.sub_codim_le_bilinRank_comp_subtype`,
  `LinearMap.bilinRank_le_compl₁₂_subtype_add_codim_left_right`,
  `LinearMap.bilinRank_le_compl₁₂_subtype_add_codim`
* `LinearMap.bilRegularityLemma`
* `LinearMap.neg_one_pow_zmod_two_add`, `LinearMap.sum_neg_one_pow_linearMap`,
  `LinearMap.expect_neg_one_pow_bilinForm`, `LinearMap.expect_neg_one_pow_bilinForm_complex`
* `LinearMap.bilCountingLemma_of_pow_lt`, `LinearMap.bilCountingLemma`,
  `LinearMap.bilCountingLemma_card_filter`, `LinearMap.exists_mem_coset_bilin_eq_of_lt`,
  `LinearMap.exists_mem_submodule_bilin_eq_of_lt`
* `LinearMap.dotBilinForm`, `LinearMap.dotBilinForm_def`, `LinearMap.dotBilinForm_apply`,
  `LinearMap.bilinRank_dotBilinForm`, `LinearMap.bilinRank_dotBilinForm_fin_two_zmod_two`,
  `LinearMap.expect_neg_one_pow_dotBilinForm_fin_two_zmod_two`,
  `LinearMap.bilRegularityLemma_fin_five_zmod_two_witness`,
  `LinearMap.bilCountingLemma_fin_nine_zmod_two_witness`,
  `LinearMap.exists_dotBilinForm_fin_nine_zmod_two_eq`
-/

@[expose] public section

open scoped BigOperators

namespace LinearMap

section BilinRankDef

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- The rank of a bilinear form `β : U →ₗ[K] V →ₗ[K] K`, defined as the dimension of the image
of `β` in the dual space `V →ₗ[K] K`. -/
noncomputable def bilinRank (β : U →ₗ[K] V →ₗ[K] K) : ℕ := Module.finrank K (LinearMap.range β)

/-- Definitional unfolding of `LinearMap.bilinRank`. -/
theorem bilinRank_def (β : U →ₗ[K] V →ₗ[K] K) :
    β.bilinRank = Module.finrank K (LinearMap.range β) := rfl

/-- If `β` is represented by `B : U →ₗ[K] V` via a nondegenerate form `dot` (`β x y = dot (B x) y`),
then `β.bilinRank` equals `Module.finrank K (LinearMap.range B)`. -/
theorem bilinRank_eq_finrank_range_of_nondegenerate (β : U →ₗ[K] V →ₗ[K] K)
    (dot : V →ₗ[K] V →ₗ[K] K) (hdot : dot.Nondegenerate) (B : U →ₗ[K] V)
    (hβ : ∀ x y, β x y = dot (B x) y) :
    β.bilinRank = Module.finrank K (LinearMap.range B) := by
  have hinj : Function.Injective dot :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hdot.1)
  rw [bilinRank_def, show β = dot.comp B from LinearMap.ext₂ hβ, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective dot hinj (LinearMap.range B)).finrank_eq.symm

end BilinRankDef

/-! ### Basic properties of `bilinRank` over an arbitrary field -/

section BasicAPI

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- The zero bilinear form has rank `0`. -/
@[simp]
theorem bilinRank_zero : (0 : U →ₗ[K] V →ₗ[K] K).bilinRank = 0 := by
  rw [bilinRank_def, LinearMap.range_zero, finrank_bot]

/-- Scaling a bilinear form by a nonzero scalar preserves its rank. -/
theorem bilinRank_smul (β : U →ₗ[K] V →ₗ[K] K) {c : K} (hc : c ≠ 0) :
    (c • β).bilinRank = β.bilinRank := by
  have hrange : LinearMap.range (c • β) = LinearMap.range β := by
    ext φ; simp only [LinearMap.mem_range, LinearMap.smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by simpa using hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by simp [← hx, smul_smul, hc]⟩⟩
  rw [bilinRank_def, bilinRank_def, hrange]

/-- Scaling a bilinear form by any scalar cannot increase its rank. -/
theorem bilinRank_smul_le (β : U →ₗ[K] V →ₗ[K] K) (c : K) : (c • β).bilinRank ≤ β.bilinRank := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact (bilinRank_smul β hc).le

/-- Negating a bilinear form preserves its rank. -/
@[simp]
theorem bilinRank_neg (β : U →ₗ[K] V →ₗ[K] K) : (-β).bilinRank = β.bilinRank := by
  rw [show -β = (-1 : K) • β by simp]; exact bilinRank_smul β (by norm_num)

/-- Precomposing a bilinear form with linear equivalences on both arguments preserves rank. -/
theorem bilinRank_congr {U' V' : Type*} [AddCommGroup U'] [Module K U']
    [AddCommGroup V'] [Module K V'] (β : U →ₗ[K] V →ₗ[K] K)
    (e₁ : U' ≃ₗ[K] U) (e₂ : V' ≃ₗ[K] V) :
    (β.compl₁₂ (e₁ : U' →ₗ[K] U) (e₂ : V' →ₗ[K] V)).bilinRank = β.bilinRank := by
  rw [bilinRank_def, bilinRank_def, show β.compl₁₂ (e₁ : U' →ₗ[K] U) (e₂ : V' →ₗ[K] V) =
      e₂.dualMap.toLinearMap.comp (β.comp (e₁ : U' →ₗ[K] U)) from rfl,
    LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top β (LinearEquiv.range e₁)]
  exact (e₂.dualMap.submoduleMap (LinearMap.range β)).symm.finrank_eq

/-- Bilinear rank is subadditive on finite-dimensional domains. -/
theorem bilinRank_add_le [Module.Finite K U] (β₁ β₂ : U →ₗ[K] V →ₗ[K] K) :
    (β₁ + β₂).bilinRank ≤ β₁.bilinRank + β₂.bilinRank := by
  have hle : LinearMap.range (β₁ + β₂) ≤ LinearMap.range β₁ ⊔ LinearMap.range β₂ := by
    rintro φ ⟨x, rfl⟩; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Bilinear rank is subadditive over finite sums on finite-dimensional domains. -/
theorem bilinRank_sum_le [Module.Finite K U] {ι : Type*} (s : Finset ι)
    (β : ι → U →ₗ[K] V →ₗ[K] K) : (∑ i ∈ s, β i).bilinRank ≤ ∑ i ∈ s, (β i).bilinRank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (bilinRank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Precomposing the left argument with a linear map cannot increase bilinear rank. -/
theorem bilinRank_comp_le [Module.Finite K U] {U' : Type*} [AddCommGroup U'] [Module K U']
    (β : U →ₗ[K] V →ₗ[K] K) (f : U' →ₗ[K] U) : (β.comp f).bilinRank ≤ β.bilinRank :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range f β)

/-- Precomposing the right argument with a linear map cannot increase bilinear rank. -/
theorem bilinRank_compl₂_le [Module.Finite K U] {V' : Type*} [AddCommGroup V'] [Module K V']
    (β : U →ₗ[K] V →ₗ[K] K) (g : V' →ₗ[K] V) : (β.compl₂ g).bilinRank ≤ β.bilinRank := by
  rw [bilinRank_def, bilinRank_def, show β.compl₂ g = g.dualMap.comp β from rfl,
    LinearMap.range_comp]
  exact Submodule.finrank_map_le g.dualMap (LinearMap.range β)

/-- Precomposing both arguments with linear maps cannot increase bilinear rank. -/
theorem bilinRank_compl₁₂_le [Module.Finite K U] {U' V' : Type*} [AddCommGroup U'] [Module K U']
    [AddCommGroup V'] [Module K V'] (β : U →ₗ[K] V →ₗ[K] K)
    (f : U' →ₗ[K] U) (g : V' →ₗ[K] V) : (β.compl₁₂ f g).bilinRank ≤ β.bilinRank :=
  (bilinRank_comp_le (β.compl₂ g) f).trans (bilinRank_compl₂_le β g)

end BasicAPI

/-! ### Rank-one decompositions and transposition invariance -/

section Decomposition

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- A decomposition `β x y = ∑ i : Fin s, u i x * v i y` implies `β.bilinRank ≤ s`. -/
theorem bilinRank_le_of_exists_sum_mul (β : U →ₗ[K] V →ₗ[K] K) {s : ℕ}
    (u : Fin s → U →ₗ[K] K) (v : Fin s → V →ₗ[K] K)
    (h : ∀ x y, β x y = ∑ i, u i x * v i y) : β.bilinRank ≤ s := by
  let Vmap := Fintype.linearCombination K v
  have hle : LinearMap.range β ≤ LinearMap.range Vmap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fun i ↦ u i x, by ext y; simp [Vmap, Fintype.linearCombination_apply, h x y]⟩
  have hfin : Module.Finite K (LinearMap.range Vmap) := Module.Finite.range Vmap
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le Vmap).trans_eq (Module.finrank_fin_fun K))

/-- If `β x y = ∑ i : Fin s, u i x * v i y` with both `u` and `v` linearly independent,
then `β.bilinRank = s`. -/
theorem bilinRank_eq_of_linearIndependent (β : U →ₗ[K] V →ₗ[K] K) {s : ℕ}
    (u : Fin s → U →ₗ[K] K) (v : Fin s → V →ₗ[K] K)
    (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    (h : ∀ x y, β x y = ∑ i, u i x * v i y) : β.bilinRank = s := by
  let Umap : U →ₗ[K] (Fin s → K) := LinearMap.pi u
  let Vmap := Fintype.linearCombination K v
  have hcomp : β = Vmap.comp Umap := by
    ext x y; simp [Umap, Vmap, Fintype.linearCombination_apply, h x y]
  have hdual_inj : Function.Injective Umap.dualMap := by
    rw [← LinearMap.ker_eq_bot]; refine (Submodule.eq_bot_iff _).mpr fun φ hφ ↦ ?_
    have hφ_eq : φ = ∑ i : Fin s, φ (Pi.single i 1) • LinearMap.proj i := by
      apply LinearMap.ext; intro c
      conv_lhs => rw [show c = ∑ i : Fin s, c i • Pi.single i (1 : K) by
        ext j; simp [Pi.single_apply]]
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    have hU : Umap.dualMap φ = ∑ i : Fin s, φ (Pi.single i 1) • u i := by
      ext x; conv_lhs => rw [LinearMap.dualMap_apply, hφ_eq]
      simp [Umap, LinearMap.sum_apply, smul_eq_mul]
    rw [hφ] at hU
    rw [hφ_eq]; simp [Fintype.linearIndependent_iff.mp hu (fun i ↦ φ (Pi.single i 1)) hU.symm]
  have hVmap_inj : Function.Injective Vmap := by
    rw [← LinearMap.ker_eq_bot]
    exact (Submodule.eq_bot_iff _).mpr fun c hc ↦ funext (Fintype.linearIndependent_iff.mp hv c hc)
  rw [bilinRank_def, hcomp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (LinearMap.dualMap_injective_iff.mp hdual_inj)),
    LinearMap.finrank_range_of_inj hVmap_inj, Module.finrank_fin_fun]

private lemma exists_sum_mul_linearIndependent_of_finite_range (β : U →ₗ[K] V →ₗ[K] K)
    [Module.Finite K (LinearMap.range β)] :
    ∃ (u : Fin β.bilinRank → U →ₗ[K] K) (v : Fin β.bilinRank → V →ₗ[K] K),
      LinearIndependent K u ∧ LinearIndependent K v ∧ ∀ x y, β x y = ∑ i, u i x * v i y := by
  let b : Module.Basis (Fin β.bilinRank) K (LinearMap.range β) :=
    Module.finBasisOfFinrankEq K (LinearMap.range β) rfl
  let u : Fin β.bilinRank → U →ₗ[K] K := fun i ↦ (b.coord i).comp β.rangeRestrict
  let v : Fin β.bilinRank → V →ₗ[K] K := fun i ↦ (b i : V →ₗ[K] K)
  refine ⟨u, v, ?_, b.linearIndependent.map' (LinearMap.range β).subtype
      (Submodule.ker_subtype _), fun x y ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    obtain ⟨x, hx⟩ : ∃ x : U, β.rangeRestrict x = b i := by
      rcases (b i).2 with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩
    have heval := DFunLike.congr_fun hc x
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, u, LinearMap.comp_apply, hx] at heval
    simpa [b.coord_apply, b.repr_self, Finsupp.single_apply] using heval
  · have hx' : β x = ∑ i : Fin β.bilinRank, u i x • v i := by
      have hsub := congrArg (LinearMap.range β).subtype (b.sum_repr (β.rangeRestrict x)).symm
      rw [map_sum] at hsub; simpa [u, v, -Module.Basis.sum_repr] using hsub
    rw [hx']; simp [LinearMap.sum_apply, smul_eq_mul]

/-- Transposing the two arguments of a bilinear form preserves its rank over any field. -/
theorem bilinRank_flip (β : U →ₗ[K] V →ₗ[K] K) : β.flip.bilinRank = β.bilinRank := by
  by_cases hfin : Module.Finite K (LinearMap.range β)
  · obtain ⟨u, v, hu, hv, h⟩ := exists_sum_mul_linearIndependent_of_finite_range β
    exact bilinRank_eq_of_linearIndependent β.flip v u hv hu fun y x ↦ by
      rw [LinearMap.flip_apply, h x y]; simp_rw [mul_comm]
  · have hfin_flip : ¬ Module.Finite K (LinearMap.range β.flip) := by
      intro hflip
      obtain ⟨v, u, -, -, h⟩ := exists_sum_mul_linearIndependent_of_finite_range β.flip
      let Vmap := Fintype.linearCombination K v
      have hle : LinearMap.range β ≤ LinearMap.range Vmap := by
        rintro _ ⟨x, rfl⟩; exact ⟨fun i ↦ u i x, by
          ext y; simpa [Vmap, Fintype.linearCombination_apply, mul_comm] using (h y x).symm⟩
      have hfinV : Module.Finite K (LinearMap.range Vmap) := Module.Finite.range Vmap
      exact hfin (Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle))
    rw [bilinRank_def, bilinRank_def, Module.finrank_of_not_finite hfin,
      Module.finrank_of_not_finite hfin_flip]

/-- A bilinear form on a finite-dimensional space has rank at most `s` if and only if it can be
written as a sum of `s` rank-one products `u i x * v i y`. -/
theorem bilinRank_le_iff_exists_sum_mul [Module.Finite K U]
    (β : U →ₗ[K] V →ₗ[K] K) (s : ℕ) :
    β.bilinRank ≤ s ↔
      ∃ (u : Fin s → U →ₗ[K] K) (v : Fin s → V →ₗ[K] K), ∀ x y, β x y = ∑ i, u i x * v i y := by
  refine ⟨fun hs ↦ ?_, fun ⟨u, v, h⟩ ↦ bilinRank_le_of_exists_sum_mul β u v h⟩
  obtain ⟨u₀, v₀, -, -, h⟩ := exists_sum_mul_linearIndependent_of_finite_range β
  let u : Fin s → U →ₗ[K] K := fun i ↦ if hi : i.1 < β.bilinRank then u₀ ⟨i.1, hi⟩ else 0
  let v : Fin s → V →ₗ[K] K := fun i ↦ if hi : i.1 < β.bilinRank then v₀ ⟨i.1, hi⟩ else 0
  refine ⟨u, v, fun x y ↦ ?_⟩; rw [h x y]; symm
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s))
    (fun i ↦ i.1 < β.bilinRank) (fun i ↦ u i x * v i y)
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ ¬ i.1 < β.bilinRank), u i x * v i y = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [u, v, (Finset.mem_filter.mp hi).2]
  have hpos : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < β.bilinRank), u i x * v i y =
      ∑ i : Fin β.bilinRank, u₀ i x * v₀ i y := by
    symm; exact Finset.sum_bij (fun i _ ↦ Fin.castLE hs i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ hij ↦ Fin.castLE_injective hs hij)
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [u, v, Fin.castLE, i.2])
  rw [← hsplit, hzero, add_zero, hpos]

end Decomposition

/-! ### Low-rank annihilation and restriction codimension bounds -/

section SubspaceRestriction

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- The codimension of the left kernel of `β` equals `β.bilinRank`. -/
theorem finrank_quotient_ker_eq_bilinRank (β : U →ₗ[K] V →ₗ[K] K) :
    Module.finrank K (U ⧸ LinearMap.ker β) = β.bilinRank := by
  rw [bilinRank_def, β.quotKerEquivRange.finrank_eq]

/-- Rank-nullity for bilinear forms: `finrank K (ker β) + β.bilinRank = finrank K U`. -/
theorem finrank_ker_add_bilinRank [Module.Finite K U] (β : U →ₗ[K] V →ₗ[K] K) :
    Module.finrank K (LinearMap.ker β) + β.bilinRank = Module.finrank K U := by
  rw [← finrank_quotient_ker_eq_bilinRank β, add_comm]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker β)

/-- Any bilinear form `β : U →ₗ[K] V →ₗ[K] K` vanishes on `U' × V` for a subspace `U' ≤ U`
of codimension at most `β.bilinRank` (with `Module.finrank K U ≤ Module.finrank K U' + β.bilinRank`
when `U` is finite-dimensional). -/
theorem exists_submodule_restrict_eq_zero (β : U →ₗ[K] V →ₗ[K] K) :
    ∃ U' : Submodule K U, Module.finrank K (U ⧸ U') ≤ β.bilinRank ∧
      Module.finrank K U ≤ Module.finrank K U' + β.bilinRank ∧ ∀ x ∈ U', ∀ y : V, β x y = 0 := by
  refine ⟨LinearMap.ker β, (finrank_quotient_ker_eq_bilinRank β).le, ?_,
    fun x hx y ↦ DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y⟩
  by_cases hfin : Module.Finite K U
  · exact (finrank_ker_add_bilinRank β).ge
  · rw [Module.finrank_of_not_finite hfin]; exact Nat.zero_le _

/-- Two-sided low-rank restriction: for `β : U →ₗ[K] U →ₗ[K] K`, there exists a subspace
`U' : Submodule K U` of codimension at most `β.bilinRank` on which `β` restricts to `0`. -/
theorem exists_submodule_compl₁₂_eq_zero (β : U →ₗ[K] U →ₗ[K] K) :
    ∃ U' : Submodule K U,
      Module.finrank K (U ⧸ U') ≤ β.bilinRank ∧ β.compl₁₂ U'.subtype U'.subtype = 0 := by
  obtain ⟨U', hcodim, _, hzero⟩ := exists_submodule_restrict_eq_zero β
  exact ⟨U', hcodim, LinearMap.ext₂ fun x y ↦ hzero x.1 x.2 y.1⟩

/-- Symmetric left-and-right annihilation: for `β : U →ₗ[K] U →ₗ[K] K`, there exists a subspace
`U' : Submodule K U` of codimension at most `2 * β.bilinRank` annihilating `U` on both sides. -/
theorem exists_submodule_bilin_eq_zero_two_sided [Module.Finite K U] (β : U →ₗ[K] U →ₗ[K] K) :
    ∃ U' : Submodule K U, Module.finrank K (U ⧸ U') ≤ 2 * β.bilinRank ∧
      ∀ x ∈ U', ∀ y : U, β x y = 0 ∧ β y x = 0 := by
  let U' : Submodule K U := LinearMap.ker β ⊓ LinearMap.ker β.flip
  refine ⟨U', ?_, fun x hx y ↦ ⟨DFunLike.congr_fun (LinearMap.mem_ker.mp hx.1) y,
      DFunLike.congr_fun (LinearMap.mem_ker.mp hx.2) y⟩⟩
  let f := (LinearMap.ker β).mkQ.prod (LinearMap.ker β.flip).mkQ
  have hker : LinearMap.ker f = U' := by ext x; simp [f, U']
  have hinj : Function.Injective (U'.liftQ f hker.ge) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq <| by
    rw [Module.finrank_prod, finrank_quotient_ker_eq_bilinRank,
      finrank_quotient_ker_eq_bilinRank, bilinRank_flip, two_mul]

/-- Restricting the left argument of `β` to a subspace `U' ≤ U` reduces `bilinRank` by at most
the codimension `Module.finrank K (U ⧸ U')`. -/
theorem bilinRank_le_comp_subtype_add_codim [Module.Finite K U]
    (β : U →ₗ[K] V →ₗ[K] K) (U' : Submodule K U) :
    β.bilinRank ≤ (β.comp U'.subtype).bilinRank + Module.finrank K (U ⧸ U') := by
  let S := Submodule.map β.rangeRestrict U'
  have hS_fin : Module.finrank K S = (β.comp U'.subtype).bilinRank := by
    have hmap : Submodule.map (LinearMap.range β).subtype S =
        LinearMap.range (β.comp U'.subtype) := by
      ext φ; simp only [S, Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype,
        LinearMap.comp_apply]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨β.rangeRestrict x, ⟨x, hx, rfl⟩, rfl⟩
    rw [bilinRank_def, ← hmap]
    exact (Submodule.equivMapOfInjective (LinearMap.range β).subtype
      (Submodule.injective_subtype _) S).finrank_eq
  have hq : Module.finrank K (LinearMap.range β ⧸ S) ≤ Module.finrank K (U ⧸ U') := by
    let g := S.mkQ.comp β.rangeRestrict
    have hg_ker : U' ≤ LinearMap.ker g := fun x hx ↦ by
      simp only [g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, S]; exact ⟨x, hx, rfl⟩
    exact LinearMap.finrank_le_finrank_of_surjective (f := U'.liftQ g hg_ker) fun z ↦ by
      obtain ⟨x, rfl⟩ :=
        ((Submodule.mkQ_surjective S).comp (LinearMap.range_eq_top.mp β.range_rangeRestrict)) z
      exact ⟨U'.mkQ x, rfl⟩
  rw [bilinRank_def, ← Submodule.finrank_quotient_add_finrank S, add_comm, hS_fin]
  exact Nat.add_le_add_left hq _

/-- Subtraction form of `LinearMap.bilinRank_le_comp_subtype_add_codim`. -/
theorem sub_codim_le_bilinRank_comp_subtype [Module.Finite K U]
    (β : U →ₗ[K] V →ₗ[K] K) (U' : Submodule K U) :
    β.bilinRank - Module.finrank K (U ⧸ U') ≤ (β.comp U'.subtype).bilinRank :=
  Nat.sub_le_of_le_add (bilinRank_le_comp_subtype_add_codim β U')

/-- Restricting both arguments of `β : U →ₗ[K] V →ₗ[K] K` to subspaces `U' ≤ U` and `V' ≤ V`
reduces `bilinRank` by at most the sum of their codimensions. -/
theorem bilinRank_le_compl₁₂_subtype_add_codim_left_right
    [Module.Finite K U] [Module.Finite K V]
    (β : U →ₗ[K] V →ₗ[K] K) (U' : Submodule K U) (V' : Submodule K V) :
    β.bilinRank ≤ (β.compl₁₂ U'.subtype V'.subtype).bilinRank +
      Module.finrank K (U ⧸ U') + Module.finrank K (V ⧸ V') := by
  have h1 := bilinRank_le_comp_subtype_add_codim β U'
  have h2 := bilinRank_le_comp_subtype_add_codim (β.comp U'.subtype).flip V'
  rw [bilinRank_flip] at h2
  have h3 : ((β.comp U'.subtype).flip.comp V'.subtype).bilinRank =
      (β.compl₁₂ U'.subtype V'.subtype).bilinRank := by
    rw [← bilinRank_flip ((β.comp U'.subtype).flip.comp V'.subtype)]; rfl
  omega

/-- Two-sided restriction codimension bound: restricting `β : U →ₗ[K] U →ₗ[K] K` to `U' × U'`
reduces `bilinRank` by at most `2 * Module.finrank K (U ⧸ U')`. -/
theorem bilinRank_le_compl₁₂_subtype_add_codim [Module.Finite K U]
    (β : U →ₗ[K] U →ₗ[K] K) (U' : Submodule K U) :
    β.bilinRank ≤ (β.compl₁₂ U'.subtype U'.subtype).bilinRank + 2 * Module.finrank K (U ⧸ U') := by
  have h := bilinRank_le_compl₁₂_subtype_add_codim_left_right β U' U'; omega

end SubspaceRestriction

/-! ### Bilinear Regularity Lemma over an arbitrary field -/

section Regularity

private lemma codim_map_subtype_eq_add {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] (W' : Submodule K U) (W'' : Submodule K W') :
    Module.finrank K (U ⧸ Submodule.map W'.subtype W'') =
      Module.finrank K (U ⧸ W') + Module.finrank K (W' ⧸ W'') := by
  have hdimU' : Module.finrank K (Submodule.map W'.subtype W'') = Module.finrank K W'' :=
    (Submodule.equivSubtypeMap W' W'').symm.finrank_eq
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.map W'.subtype W'')
  have h2 := Submodule.finrank_quotient_add_finrank W'
  have h3 := Submodule.finrank_quotient_add_finrank W''; omega

private lemma compl₁₂_eq_neg_sum_of_elim {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {r : ℕ} {ρ : U →ₗ[K] U →ₗ[K] K} {β : Fin (r + 1) → U →ₗ[K] U →ₗ[K] K}
    {c : Fin (r + 1) → K} {μ : K} {k : Fin (r + 1)} (hk : c k ≠ 0) {U' : Submodule K U}
    (hγ : ((c k)⁻¹ • (∑ i, c i • β i + μ • ρ)).compl₁₂ U'.subtype U'.subtype = 0) :
    (β k).compl₁₂ U'.subtype U'.subtype =
      -(∑ j' : Fin r, ((c k)⁻¹ * c (k.succAbove j')) •
          (β (k.succAbove j')).compl₁₂ U'.subtype U'.subtype +
        ((c k)⁻¹ * μ) • ρ.compl₁₂ U'.subtype U'.subtype) := by
  ext x y
  have h0 := DFunLike.congr_fun (DFunLike.congr_fun hγ x) y
  have hsplit_xy : (∑ i, c i • β i) x.1 y.1 =
      c k * β k x.1 y.1 + ∑ j' : Fin r, c (k.succAbove j') * β (k.succAbove j') x.1 y.1 := by
    simpa [LinearMap.sum_apply, smul_eq_mul] using DFunLike.congr_fun
      (DFunLike.congr_fun (Fin.sum_univ_succAbove (fun i ↦ c i • β i) k) x.1) y.1
  simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.zero_apply, Submodule.coe_subtype, smul_eq_mul] at h0
  rw [hsplit_xy, add_assoc, mul_add, ← mul_assoc, inv_mul_cancel₀ hk, one_mul] at h0
  have h0' : β k x.1 y.1 = -(c k)⁻¹ *
      (∑ j' : Fin r, c (k.succAbove j') * β (k.succAbove j') x.1 y.1 + μ * ρ x.1 y.1) := by
    have heq := eq_neg_of_add_eq_zero_left h0; rwa [← neg_mul] at heq
  simp only [LinearMap.compl₁₂_apply, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Submodule.coe_subtype]
  rw [h0', neg_mul, mul_add, Finset.mul_sum]; simp only [mul_assoc]

private lemma sum_elim_linear_comb {K U' : Type*} [Field K] [AddCommGroup U'] [Module K U']
    {r s : ℕ} (a : Fin r → K) (b : K) (d : Fin r → Fin s → K) (ν : Fin r → K)
    (α : Fin s → U' →ₗ[K] U' →ₗ[K] K) (ρU' : U' →ₗ[K] U' →ₗ[K] K)
    (βsub : Fin r → U' →ₗ[K] U' →ₗ[K] K)
    (hβ : ∀ j' : Fin r, βsub j' = ∑ i, d j' i • α i + ν j' • ρU') :
    -(∑ j' : Fin r, a j' • βsub j' + b • ρU') =
      ∑ i, (-∑ j' : Fin r, a j' * d j' i) • α i + (-(∑ j' : Fin r, a j' * ν j' + b)) • ρU' := by
  have hβ' : (∑ j' : Fin r, a j' • βsub j') =
      (∑ i : Fin s, (∑ j' : Fin r, a j' * d j' i) • α i) + (∑ j' : Fin r, a j' * ν j') • ρU' := by
    simp_rw [hβ, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul.symm)
      Finset.sum_smul.symm
  rw [hβ', add_assoc, ← add_smul, neg_add, ← Finset.sum_neg_distrib, ← neg_smul]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ (neg_smul _ _).symm)

/-- **Bilinear Regularity Lemma**: over any field `K` and finite-dimensional space `U`, given
a high-rank bilinear form `ρ` with `(4 * r + 1) * m ≤ ρ.bilinRank` and forms
`β : Fin r → (U →ₗ[K] U →ₗ[K] K)`, there exist a subspace `U' ≤ U` of codimension at most
`2 * r * m`, an integer `s ≤ r`, and bilinear forms `α : Fin s → (U' →ₗ[K] U' →ₗ[K] K)` such
that every nontrivial `K`-linear combination of `α` and `ρ|_{U' × U'}` has rank at least `m`,
and every `(β j)|_{U' × U'}` is a `K`-linear combination of `α` and `ρ|_{U' × U'}`. -/
theorem bilRegularityLemma {K : Type*} [Field K] :
    ∀ (r : ℕ) {U : Type*} [AddCommGroup U] [Module K U] [Module.Finite K U]
      (m : ℕ) (ρ : U →ₗ[K] U →ₗ[K] K) (β : Fin r → (U →ₗ[K] U →ₗ[K] K)),
      (4 * r + 1) * m ≤ ρ.bilinRank →
      ∃ (U' : Submodule K U) (s : ℕ) (α : Fin s → (U' →ₗ[K] U' →ₗ[K] K)),
        s ≤ r ∧ Module.finrank K (U ⧸ U') ≤ 2 * r * m ∧
        (∀ (c : Fin s → K) (μ : K), (c ≠ 0 ∨ μ ≠ 0) →
          m ≤ (∑ i, c i • α i + μ • ρ.compl₁₂ U'.subtype U'.subtype).bilinRank) ∧
        (∀ j : Fin r, ∃ (c : Fin s → K) (μ : K), (β j).compl₁₂ U'.subtype U'.subtype =
          ∑ i, c i • α i + μ • ρ.compl₁₂ U'.subtype U'.subtype) := by
  intro r; induction r with
  | zero =>
    intro U _ _ _ m ρ _ hρ
    refine ⟨⊤, 0, Fin.elim0, le_rfl,
      by rw [Submodule.finrank_quotient, finrank_top, Nat.sub_self]; exact Nat.zero_le _,
      fun c μ hne ↦ ?_, fun j ↦ Fin.elim0 j⟩
    have hμ := hne.elim (fun hc ↦ absurd (Subsingleton.elim c 0) hc) _root_.id
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]; rw [bilinRank_smul _ hμ]
    have hcongr := bilinRank_congr ρ (Submodule.topEquiv (R := K) (M := U))
      (Submodule.topEquiv (R := K) (M := U))
    rw [show (Submodule.topEquiv (R := K) (M := U) : (⊤ : Submodule K U) →ₗ[K] U) =
        (⊤ : Submodule K U).subtype from rfl] at hcongr
    rw [hcongr]; simpa using hρ
  | @succ r ih =>
    intro U _ _ _ m ρ β hρ; classical
    by_cases hfull : ∀ (c : Fin (r + 1) → K) (μ : K), (c ≠ 0 ∨ μ ≠ 0) →
        m ≤ (∑ i, c i • β i + μ • ρ).bilinRank
    · refine ⟨⊤, r + 1, fun i ↦ (β i).compl₁₂ (⊤ : Submodule K U).subtype
          (⊤ : Submodule K U).subtype, le_rfl,
          by rw [Submodule.finrank_quotient, finrank_top, Nat.sub_self]; exact Nat.zero_le _,
          fun c μ hne ↦ ?_, fun j ↦ ⟨Pi.single j 1, 0, by ext x y; simp [Pi.single_apply]⟩⟩
      have hsum : (∑ i, c i • (β i).compl₁₂ (⊤ : Submodule K U).subtype
            (⊤ : Submodule K U).subtype + μ • ρ.compl₁₂ (⊤ : Submodule K U).subtype
            (⊤ : Submodule K U).subtype) =
          (∑ i, c i • β i + μ • ρ).compl₁₂ (⊤ : Submodule K U).subtype
            (⊤ : Submodule K U).subtype := by ext x y; simp [LinearMap.sum_apply]
      rw [hsum, show (⊤ : Submodule K U).subtype =
        (Submodule.topEquiv (R := K) (M := U) : (⊤ : Submodule K U) →ₗ[K] U) from rfl,
        bilinRank_congr]; exact hfull c μ hne
    · push Not at hfull; obtain ⟨c, μ, hne, hlt⟩ := hfull
      have hc0 : c ≠ 0 := fun hc ↦ by
        have hμ := hne.elim (fun h ↦ absurd hc h) _root_.id
        simp only [hc, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hlt
        rw [bilinRank_smul ρ hμ] at hlt
        have hm_le : m ≤ (4 * (r + 1) + 1) * m := Nat.le_mul_of_pos_left m (by omega); omega
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hc0
      let γ : U →ₗ[K] U →ₗ[K] K := (c k)⁻¹ • (∑ i, c i • β i + μ • ρ)
      have hγ_lt : γ.bilinRank < m := by dsimp [γ]; rwa [bilinRank_smul _ (inv_ne_zero hk)]
      obtain ⟨W', hW'_codim, hW'_zero⟩ := exists_submodule_compl₁₂_eq_zero γ
      let ρ' := ρ.compl₁₂ W'.subtype W'.subtype
      have hρ' : (4 * r + 1) * m ≤ ρ'.bilinRank := by
        have hdec := bilinRank_le_compl₁₂_subtype_add_codim ρ W'
        have hexp : (4 * (r + 1) + 1) * m = (4 * r + 1) * m + 4 * m := by ring
        change ρ.bilinRank ≤ ρ'.bilinRank + 2 * Module.finrank K (U ⧸ W') at hdec; omega
      obtain ⟨W'', s, α', hs_le, hW''_codim, hα'_rank, hβ'_span⟩ :=
        ih m ρ' (fun j ↦ (β (k.succAbove j)).compl₁₂ W'.subtype W'.subtype) hρ'
      let U' := Submodule.map W'.subtype W''; let e := (Submodule.equivSubtypeMap W' W'').symm
      let α : Fin s → (U' →ₗ[K] U' →ₗ[K] K) :=
        fun i ↦ (α' i).compl₁₂ (e : U' →ₗ[K] W'') (e : U' →ₗ[K] W'')
      have he_sub : ∀ x : U', ((e x : W') : U) = x.1 := fun x ↦
        congrArg Subtype.val ((Submodule.equivSubtypeMap W' W'').apply_symm_apply x)
      have hpull : ∀ F : U →ₗ[K] U →ₗ[K] K, F.compl₁₂ U'.subtype U'.subtype =
          ((F.compl₁₂ W'.subtype W'.subtype).compl₁₂ W''.subtype W''.subtype).compl₁₂
            (e : U' →ₗ[K] W'') (e : U' →ₗ[K] W'') := fun F ↦ LinearMap.ext₂ fun x y ↦ by
        dsimp [LinearMap.compl₁₂_apply]; rw [← he_sub x, ← he_sub y]
      have hsucc_span : ∀ j' : Fin r, ∃ (d : Fin s → K) (ν : K),
          (β (k.succAbove j')).compl₁₂ U'.subtype U'.subtype =
            ∑ i, d i • α i + ν • ρ.compl₁₂ U'.subtype U'.subtype := fun j' ↦ by
        obtain ⟨d, ν, hd⟩ := hβ'_span j'; refine ⟨d, ν, ?_⟩
        have hpull' := congrArg (fun F : W'' →ₗ[K] W'' →ₗ[K] K ↦
          F.compl₁₂ (e : U' →ₗ[K] W'') (e : U' →ₗ[K] W'')) hd
        rw [hpull (β (k.succAbove j')), hpull ρ]
        change (((β (k.succAbove j')).compl₁₂ W'.subtype W'.subtype).compl₁₂
          W''.subtype W''.subtype).compl₁₂ (e : U' →ₗ[K] W'') (e : U' →ₗ[K] W'') = _
        rw [hpull']; ext x y; simp [α, ρ', LinearMap.sum_apply]
      refine ⟨U', s, α, by omega, ?_, fun d ν hne' ↦ ?_, fun j ↦ ?_⟩
      · rw [codim_map_subtype_eq_add W' W'']
        linarith [Nat.add_le_add (hW'_codim.trans (by omega : γ.bilinRank ≤ 2 * m)) hW''_codim]
      · rw [show (∑ i, d i • α i + ν • ρ.compl₁₂ U'.subtype U'.subtype) =
            (∑ i, d i • α' i + ν • ρ'.compl₁₂ W''.subtype W''.subtype).compl₁₂
              (e : U' →ₗ[K] W'') (e : U' →ₗ[K] W'') by
            rw [hpull ρ]; ext x y; simp [α, ρ', LinearMap.sum_apply], bilinRank_congr]
        exact hα'_rank d ν hne'
      · by_cases hjk : j = k
        · subst hjk; choose d ν hd using hsucc_span
          refine ⟨fun i ↦ -∑ j' : Fin r, ((c j)⁻¹ * c (j.succAbove j')) * d j' i,
            -(∑ j' : Fin r, ((c j)⁻¹ * c (j.succAbove j')) * ν j' + (c j)⁻¹ * μ), ?_⟩
          rw [compl₁₂_eq_neg_sum_of_elim hk (by rw [hpull γ, hW'_zero]; ext x y; simp)]
          exact sum_elim_linear_comb (fun j' ↦ (c j)⁻¹ * c (j.succAbove j')) ((c j)⁻¹ * μ) d ν α
            (ρ.compl₁₂ U'.subtype U'.subtype)
            (fun j' ↦ (β (j.succAbove j')).compl₁₂ U'.subtype U'.subtype) hd
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk; exact hsucc_span j'

end Regularity

/-! ### Exponential sum characterizations over `ZMod 2` -/

section ZModTwoExpSum

/-- Over any ring `R`, `(-1 : R) ^ (a + b).val = (-1 : R) ^ a.val * (-1 : R) ^ b.val` for
`a b : ZMod 2`. -/
theorem neg_one_pow_zmod_two_add {R : Type*} [Ring R] (a b : ZMod 2) :
    (-1 : R) ^ (a + b).val = (-1 : R) ^ a.val * (-1 : R) ^ b.val := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_zero, ZMod.val_one]

/-- For a linear functional `φ : V →ₗ[ZMod 2] ZMod 2` on a finite `ZMod 2`-vector space,
the character sum `∑ y : V, (-1 : ℝ) ^ (φ y).val` equals `Fintype.card V` when `φ = 0` and
`0` otherwise. -/
theorem sum_neg_one_pow_linearMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (φ : V →ₗ[ZMod 2] ZMod 2) [Decidable (φ = 0)] :
    ∑ y : V, (-1 : ℝ) ^ (φ y).val = if φ = 0 then (Fintype.card V : ℝ) else 0 := by
  split_ifs with hφ
  · subst hφ; simp
  · have hne : ∃ y₀ : V, φ y₀ ≠ 0 := by by_contra h; push Not at h; exact hφ (LinearMap.ext h)
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_one : φ y₀ = 1 :=
      (by generalize φ y₀ = c; revert c; decide : φ y₀ = 0 ∨ φ y₀ = 1).resolve_left hy₀
    let S : ℝ := ∑ y : V, (-1 : ℝ) ^ (φ y).val
    have hshift : S = -S := calc
      S = ∑ y : V, (-1 : ℝ) ^ (φ (y + y₀)).val :=
        (Fintype.sum_equiv (Equiv.addRight y₀) _ _ fun _ ↦ rfl).symm
      _ = ∑ y : V, (-1 : ℝ) ^ (φ y).val * (-1 : ℝ) ^ (φ y₀).val :=
        Finset.sum_congr rfl fun y _ ↦ by rw [map_add, neg_one_pow_zmod_two_add]
      _ = -S := by simp [S, hy₀_one, ZMod.val_one]
    linarith

/-- Over `ZMod 2`, the normalized double character sum of a bilinear form `β` equals
`2 ^ (-(β.bilinRank : ℤ))`. -/
theorem expect_neg_one_pow_bilinForm {U V : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (β : U →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :
    (Fintype.card U * Fintype.card V : ℝ)⁻¹ * ∑ x : U, ∑ y : V, (-1 : ℝ) ^ (β x y).val =
      (2 : ℝ) ^ (-(β.bilinRank : ℤ)) := by
  classical
  have hinner : ∀ x : U, ∑ y : V, (-1 : ℝ) ^ (β x y).val =
      if x ∈ LinearMap.ker β then (Fintype.card V : ℝ) else 0 := fun x ↦ by
    simpa [LinearMap.mem_ker] using sum_neg_one_pow_linearMap (β x)
  have hsum : ∑ x : U, ∑ y : V, (-1 : ℝ) ^ (β x y).val =
      (Nat.card (LinearMap.ker β) : ℝ) * (Fintype.card V : ℝ) := by
    simp only [hinner, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
    congr 1; rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
  have hU_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hU_card : (Fintype.card U : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) U := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]; norm_cast
  have hker_card : (Nat.card (LinearMap.ker β) : ℝ) =
      (2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker β) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2]
    norm_cast
  rw [hsum]; field_simp [hU_ne, hV_ne]
  rw [hker_card, hU_card, ← finrank_ker_add_bilinRank β, pow_add, mul_assoc, zpow_neg,
    zpow_natCast, mul_inv_cancel₀ (by positivity), mul_one]

/-- Complex-valued version of `LinearMap.expect_neg_one_pow_bilinForm`. -/
theorem expect_neg_one_pow_bilinForm_complex {U V : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (β : U →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :
    (Fintype.card U * Fintype.card V : ℂ)⁻¹ * ∑ x : U, ∑ y : V, (-1 : ℂ) ^ (β x y).val =
      (2 : ℂ) ^ (-(β.bilinRank : ℤ)) := by
  simpa [Complex.ofReal_zpow] using congrArg Complex.ofReal (expect_neg_one_pow_bilinForm β)

end ZModTwoExpSum

/-! ### Bilinear Counting Lemma over `ZMod 2` -/

section BilCounting

private def finTwoProdEquiv (U : Type*) : (Fin 2 → U) ≃ U × U :=
  ⟨fun p ↦ (p 0, p 1), fun q i ↦ if i = 0 then q.1 else q.2,
    fun p ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma boxNormAvg_neg_one_pow_bilinForm_re {U : Type*} [AddCommGroup U]
    [Module (ZMod 2) U] [Fintype U] (γ : U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2) :
    (Finset.boxNormAvg (fun p : Fin 2 → U ↦ (-1 : ℂ) ^ (γ (p 0) (p 1)).val)).re =
      (2 : ℝ) ^ (-(γ.bilinRank : ℤ)) := by
  classical
  let eBool := finTwoProdEquiv Bool
  have hprod : ∀ p₀ p₁ : Fin 2 → U, (∏ ω : Fin 2 → Bool,
      if Odd (Finset.univ.filter fun i ↦ ω i = true).card
      then starRingEnd ℂ ((-1 : ℂ) ^ (γ (if ω 0 then p₁ 0 else p₀ 0)
          (if ω 1 then p₁ 1 else p₀ 1)).val)
      else (-1 : ℂ) ^ (γ (if ω 0 then p₁ 0 else p₀ 0)
          (if ω 1 then p₁ 1 else p₀ 1)).val) =
      (-1 : ℂ) ^ (γ (p₀ 0 + p₁ 0) (p₀ 1 + p₁ 1)).val := fun p₀ p₁ ↦ by
    simp_rw [show ∀ ω : Fin 2 → Bool, (if Odd (Finset.univ.filter fun i ↦ ω i = true).card
        then starRingEnd ℂ ((-1 : ℂ) ^ (γ (if ω 0 then p₁ 0 else p₀ 0)
            (if ω 1 then p₁ 1 else p₀ 1)).val)
        else (-1 : ℂ) ^ (γ (if ω 0 then p₁ 0 else p₀ 0) (if ω 1 then p₁ 1 else p₀ 1)).val) =
        (-1 : ℂ) ^ (γ (if ω 0 then p₁ 0 else p₀ 0) (if ω 1 then p₁ 1 else p₀ 1)).val from
      fun ω ↦ by split_ifs <;> simp [map_pow]]
    rw [← Fintype.prod_equiv eBool.symm _ _ fun _ ↦ rfl, Fintype.prod_prod_type]
    simp_rw [Fintype.prod_bool]
    simp only [eBool, finTwoProdEquiv, Equiv.coe_fn_symm_mk, Fin.isValue, ↓reduceIte,
      one_ne_zero, Bool.false_eq_true, ← neg_one_pow_zmod_two_add]
    rw [show γ (p₁ 0) (p₁ 1) + γ (p₁ 0) (p₀ 1) + (γ (p₀ 0) (p₁ 1) + γ (p₀ 0) (p₀ 1)) =
        γ (p₀ 0 + p₁ 0) (p₀ 1 + p₁ 1) by simp only [map_add, LinearMap.add_apply]; abel]
  have hshift : ∀ p₀ : Fin 2 → U,
      (∑ p₁ : Fin 2 → U, (-1 : ℂ) ^ (γ (p₀ 0 + p₁ 0) (p₀ 1 + p₁ 1)).val) =
        ∑ q : Fin 2 → U, (-1 : ℂ) ^ (γ (q 0) (q 1)).val :=
    fun p₀ ↦ Fintype.sum_equiv (Equiv.addLeft p₀) _ _ fun _ ↦ rfl
  have hsum_eq : (∑ q : Fin 2 → U, (-1 : ℂ) ^ (γ (q 0) (q 1)).val) =
      ∑ x : U, ∑ y : U, (-1 : ℂ) ^ (γ x y).val :=
    (Fintype.sum_equiv (finTwoProdEquiv U) _ (fun q : U × U ↦ (-1 : ℂ) ^ (γ q.1 q.2).val)
      fun _ ↦ rfl).trans (Fintype.sum_prod_type _)
  have hbox : Finset.boxNormAvg (fun p : Fin 2 → U ↦ (-1 : ℂ) ^ (γ (p 0) (p 1)).val) =
      (2 : ℂ) ^ (-(γ.bilinRank : ℤ)) := by
    rw [Finset.boxNormAvg_def]; simp_rw [hprod, hshift, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← mul_assoc, sq, mul_inv, mul_assoc ((Fintype.card (Fin 2 → U) : ℂ)⁻¹),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one,
      show Fintype.card (Fin 2 → U) = Fintype.card U * Fintype.card U by
        rw [Fintype.card_congr (finTwoProdEquiv U), Fintype.card_prod], hsum_eq]
    push_cast; exact expect_neg_one_pow_bilinForm_complex γ
  rw [hbox, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_zpow, Complex.ofReal_re]

private lemma sum_neg_one_pow_dot_fin_zmod_two (r : ℕ) (y : Fin r → ZMod 2) :
    ∑ lam : Fin r → ZMod 2, (-1 : ℝ) ^ (∑ i : Fin r, lam i * y i).val =
      if y = 0 then (2 : ℝ) ^ r else 0 := by
  classical
  let φ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun lam ↦ ∑ i : Fin r, lam i * y i
      map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hφ : φ = 0 ↔ y = 0 := ⟨fun h ↦ funext fun i ↦ by
      simpa [φ, Pi.single_apply] using DFunLike.congr_fun h (Pi.single i 1),
    fun h ↦ by subst h; ext lam; simp [φ]⟩
  simpa [φ, hφ, show (Fintype.card (Fin r → ZMod 2) : ℝ) = (2 : ℝ) ^ r by
    rw [Fintype.card_fun, ZMod.card 2, Fintype.card_fin]; norm_cast] using
    sum_neg_one_pow_linearMap φ

private lemma coset_card_and_ratio {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Fintype U]
    (W : Submodule (ZMod 2) U) [DecidablePred (· ∈ W)] (a : U) :
    ((Nat.card W : ℝ) ^ 2 / (Fintype.card U : ℝ) ^ 2 =
        (2 : ℝ) ^ (-2 * (Module.finrank (ZMod 2) (U ⧸ W) : ℤ))) ∧
      (((Fintype.card U : ℝ) ^ 2)⁻¹ *
          ∑ x : U, ∑ y : U, (if x - a ∈ W ∧ y - a ∈ W then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (-2 * (Module.finrank (ZMod 2) (U ⧸ W) : ℤ))) := by
  let d' := Module.finrank (ZMod 2) (U ⧸ W)
  have hcoset_card : (∑ x : U, if x - a ∈ W then (1 : ℝ) else 0) = (Nat.card W : ℝ) := by
    let eW : {x : U // x - a ∈ W} ≃ W := ⟨fun x ↦ ⟨x.1 - a, x.2⟩, fun w ↦ ⟨w.1 + a, by simp⟩,
      fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x a),
      fun ⟨w, _⟩ ↦ Subtype.ext (add_sub_cancel_right w a)⟩
    rw [Finset.sum_boole, ← Fintype.card_subtype, Fintype.card_congr eW, Fintype.card_eq_nat_card]
  have hcoset_prod : (∑ x : U, ∑ y : U, (if x - a ∈ W ∧ y - a ∈ W then (1 : ℝ) else 0)) =
      (Nat.card W : ℝ) ^ 2 := by
    rw [← hcoset_card, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases hx : x - a ∈ W <;> by_cases hy : y - a ∈ W <;> simp [hx, hy]
  have hratio : (Nat.card W : ℝ) ^ 2 / (Fintype.card U : ℝ) ^ 2 = (2 : ℝ) ^ (-2 * (d' : ℤ)) := by
    rw [← div_pow, show (Nat.card W : ℝ) / (Fintype.card U : ℝ) = (2 : ℝ) ^ (-(d' : ℤ)) by
        rw [show (Nat.card W : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) W by
            rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2]
            norm_cast,
          show (Fintype.card U : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) U by
            rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]; norm_cast,
          ← Submodule.finrank_quotient_add_finrank W, pow_add, div_eq_mul_inv, mul_inv,
          mul_comm ((2 : ℝ) ^ d')⁻¹, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
          zpow_neg, zpow_natCast],
      ← zpow_natCast ((2 : ℝ) ^ (-(d' : ℤ))) 2, ← zpow_mul]; ring_nf
  exact ⟨hratio, by rw [hcoset_prod, ← div_eq_inv_mul, hratio]⟩

private lemma fourier_coset_count {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Fintype U]
    (r : ℕ) (α : Fin r → (U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2))
    (W : Submodule (ZMod 2) U) [DecidablePred (· ∈ W)] (a : U) (u : Fin r → ZMod 2) :
    (Nat.card {p : U × U // (p.1 - a ∈ W ∧ p.2 - a ∈ W) ∧ ∀ i, α i p.1 p.2 = u i} : ℝ) /
        (Fintype.card U : ℝ) ^ 2 =
      (2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ (-2 * (Module.finrank (ZMod 2) (U ⧸ W) : ℤ)) +
        (2 : ℝ) ^ (-(r : ℤ)) * ∑ lam ∈ Finset.univ.erase (0 : Fin r → ZMod 2),
          (-1 : ℝ) ^ (-(∑ i : Fin r, lam i * u i)).val *
            (((Fintype.card U : ℝ) ^ 2)⁻¹ *
              ∑ x : U, ∑ y : U, (if x - a ∈ W ∧ y - a ∈ W then (1 : ℝ) else 0) *
                (-1 : ℝ) ^ ((∑ i : Fin r, lam i • α i) x y).val) := by
  let indW : U → U → ℝ := fun x y ↦ if x - a ∈ W ∧ y - a ∈ W then 1 else 0
  have hcnt_eq :
      (Nat.card {p : U × U // (p.1 - a ∈ W ∧ p.2 - a ∈ W) ∧ ∀ i, α i p.1 p.2 = u i} : ℝ) =
        ∑ x : U, ∑ y : U, indW x y * (if ∀ i, α i x y = u i then (1 : ℝ) else 0) := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      by_cases h1 : x - a ∈ W ∧ y - a ∈ W <;> by_cases h2 : ∀ i, α i x y = u i <;>
        simp [indW, h1, h2]
  have hind : ∀ x y : U, (if ∀ i, α i x y = u i then (1 : ℝ) else 0) = (2 : ℝ) ^ (-(r : ℤ)) *
      ∑ lam : Fin r → ZMod 2, (-1 : ℝ) ^ (∑ i : Fin r, lam i * (α i x y - u i)).val := by
    intro x y; have h0 := sum_neg_one_pow_dot_fin_zmod_two r (fun i ↦ α i x y - u i)
    simp only [(by simp [funext_iff, sub_eq_zero] :
      (fun i : Fin r ↦ α i x y - u i) = 0 ↔ ∀ i, α i x y = u i)] at h0
    rw [h0]; split_ifs
    · rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    · simp
  have hinner_sum : (∑ x : U, ∑ y : U, indW x y * (if ∀ i, α i x y = u i then (1 : ℝ) else 0)) =
      (2 : ℝ) ^ (-(r : ℤ)) * ∑ lam : Fin r → ZMod 2, (-1 : ℝ) ^ (-(∑ i : Fin r, lam i * u i)).val *
        ∑ x : U, ∑ y : U, indW x y * (-1 : ℝ) ^ ((∑ i : Fin r, lam i • α i) x y).val := by
    calc
      _ = ∑ x : U, ∑ y : U, ∑ lam : Fin r → ZMod 2, indW x y * ((2 : ℝ) ^ (-(r : ℤ)) *
            (-1 : ℝ) ^ (∑ i, lam i * (α i x y - u i)).val) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
              rw [hind, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ lam : Fin r → ZMod 2, ∑ x : U, ∑ y : U, indW x y * ((2 : ℝ) ^ (-(r : ℤ)) *
            (-1 : ℝ) ^ (∑ i, lam i * (α i x y - u i)).val) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ = ∑ lam : Fin r → ZMod 2, (2 : ℝ) ^ (-(r : ℤ)) *
            ((-1 : ℝ) ^ (-(∑ i : Fin r, lam i * u i)).val *
              ∑ x : U, ∑ y : U, indW x y * (-1 : ℝ) ^ ((∑ i : Fin r, lam i • α i) x y).val) :=
            Finset.sum_congr rfl fun lam _ ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [show ∑ i : Fin r, lam i * (α i x y - u i) =
                  -(∑ i : Fin r, lam i * u i) + (∑ i : Fin r, lam i • α i) x y by
                simp only [mul_sub, Finset.sum_sub_distrib, LinearMap.sum_apply,
                  LinearMap.smul_apply, smul_eq_mul]; abel, neg_one_pow_zmod_two_add]; ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [div_eq_inv_mul, hcnt_eq, hinner_sum, mul_left_comm,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin r → ZMod 2)),
    show (-1 : ℝ) ^ (-(∑ i : Fin r, (0 : Fin r → ZMod 2) i * u i)).val * ∑ x : U, ∑ y : U,
        indW x y * (-1 : ℝ) ^ ((∑ i : Fin r, (0 : Fin r → ZMod 2) i • α i) x y).val =
        ∑ x : U, ∑ y : U, indW x y by simp [ZMod.val_zero],
    mul_add (((Fintype.card U : ℝ) ^ 2)⁻¹), (coset_card_and_ratio W a).2,
    mul_add ((2 : ℝ) ^ (-(r : ℤ)))]
  congr 1; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun lam _ ↦ by dsimp [indW]; ring

private lemma abs_coset_avg_pow_four_le {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] (W : Submodule (ZMod 2) U) [DecidablePred (· ∈ W)] (a : U)
    (γ : U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2) :
    |((Fintype.card U : ℝ) ^ 2)⁻¹ *
        ∑ x : U, ∑ y : U, (if x - a ∈ W ∧ y - a ∈ W then (1 : ℝ) else 0) *
          (-1 : ℝ) ^ (γ x y).val| ^ 4 ≤ (2 : ℝ) ^ (-(γ.bilinRank : ℤ)) := by
  let Ψ : Fin 2 → (Fin 2 → U) → ℂ := fun i p ↦
    if i = 0 then (if p 1 - a ∈ W then 1 else 0) else (if p 0 - a ∈ W then 1 else 0)
  have hΨ_norm : ∀ i p, ‖Ψ i p‖ ≤ 1 := fun i p ↦ by
    fin_cases i <;> · dsimp [Ψ]; split_ifs <;> norm_num
  have hΨ_indep : ∀ i p p', (∀ j ≠ i, p j = p' j) → Ψ i p = Ψ i p' := fun i p p' h ↦ by
    fin_cases i <;> [simp [Ψ, h 1 (by decide)]; simp [Ψ, h 0 (by decide)]]
  have hprod_ind : ∀ p : Fin 2 → U,
      (∏ i : Fin 2, Ψ i p) = if p 0 - a ∈ W ∧ p 1 - a ∈ W then (1 : ℂ) else 0 := fun p ↦ by
    rw [Fin.prod_univ_two]; dsimp [Ψ]
    by_cases h0 : p 0 - a ∈ W <;> by_cases h1 : p 1 - a ∈ W <;> simp [h0, h1]
  have hE_cast : ((((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ x : U, ∑ y : U,
        (if x - a ∈ W ∧ y - a ∈ W then (1 : ℝ) else 0) * (-1 : ℝ) ^ (γ x y).val : ℝ) : ℂ) =
      (Fintype.card (Fin 2 → U) : ℂ)⁻¹ *
        ∑ p : Fin 2 → U, (∏ i : Fin 2, Ψ i p) * (-1 : ℂ) ^ (γ (p 0) (p 1)).val := by
    rw [show Fintype.card (Fin 2 → U) = Fintype.card U * Fintype.card U by
        rw [Fintype.card_congr (finTwoProdEquiv U), Fintype.card_prod],
      show (∑ p : Fin 2 → U, (∏ i : Fin 2, Ψ i p) * (-1 : ℂ) ^ (γ (p 0) (p 1)).val) =
          ∑ x : U, ∑ y : U, (if x - a ∈ W ∧ y - a ∈ W then (1 : ℂ) else 0) *
            (-1 : ℂ) ^ (γ x y).val by
        simp_rw [hprod_ind]
        exact (Fintype.sum_equiv (finTwoProdEquiv U) _ (fun q : U × U ↦
          (if q.1 - a ∈ W ∧ q.2 - a ∈ W then (1 : ℂ) else 0) * (-1 : ℂ) ^ (γ q.1 q.2).val)
          fun _ ↦ rfl).trans (Fintype.sum_prod_type _)]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_one, apply_ite Complex.ofReal,
      Complex.ofReal_zero, sq, Nat.cast_mul]
  have h := Finset.norm_avg_prod_pow_le_boxNormAvg_re (ι := Fin 2) (X := fun _ ↦ U)
    hΨ_norm hΨ_indep (fun p : Fin 2 → U ↦ (-1 : ℂ) ^ (γ (p 0) (p 1)).val)
  rwa [← hE_cast, Complex.norm_real, Real.norm_eq_abs, show 2 ^ Fintype.card (Fin 2) = 4 by decide,
    boxNormAvg_neg_one_pow_bilinForm_re] at h

/-- **Bilinear Counting Lemma (algebraic inequality form)**: for a system of `r` bilinear forms
`α : Fin r → (U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2)` on a finite `ZMod 2`-vector space `U` whose
every nonzero linear combination has rank at least `m`, a subspace `W ≤ U` of codimension at most
`d`, a coset `a + W`, and `ε > 0` satisfying `(2 : ℝ) ^ (4 * r + 8 * d) < ε ^ 4 * (2 : ℝ) ^ m`,
every target `u : Fin r → ZMod 2` is attained by strictly more than
`(1 - ε) * (2 : ℝ) ^ (-(r : ℤ)) * (Nat.card W : ℝ) ^ 2` pairs in `(a + W) × (a + W)`. -/
theorem bilCountingLemma_of_pow_lt {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    (r m d : ℕ) (α : Fin r → (U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2))
    (hα : ∀ lam : Fin r → ZMod 2, lam ≠ 0 → m ≤ (∑ i, lam i • α i).bilinRank)
    (W : Submodule (ZMod 2) U) (hW : Module.finrank (ZMod 2) (U ⧸ W) ≤ d)
    (a : U) {ε : ℝ} (hε : 0 < ε) (hm : (2 : ℝ) ^ (4 * r + 8 * d) < ε ^ 4 * (2 : ℝ) ^ m)
    (u : Fin r → ZMod 2) :
    (1 - ε) * (2 : ℝ) ^ (-(r : ℤ)) * (Nat.card W : ℝ) ^ 2 <
      (Nat.card {p : U × U // (p.1 - a ∈ W ∧ p.2 - a ∈ W) ∧ ∀ i, α i p.1 p.2 = u i} : ℝ) := by
  classical
  have hFinU : Fintype U := Fintype.ofFinite U
  by_contra hle; push Not at hle
  let d' := Module.finrank (ZMod 2) (U ⧸ W); let N : ℝ := (Fintype.card U : ℝ)
  let E : (Fin r → ZMod 2) → ℝ := fun lam ↦ (N ^ 2)⁻¹ * ∑ x : U, ∑ y : U,
    (if x - a ∈ W ∧ y - a ∈ W then (1 : ℝ) else 0) * (-1 : ℝ) ^ ((∑ i : Fin r, lam i • α i) x y).val
  have hle_div : (Nat.card {p : U × U // (p.1 - a ∈ W ∧ p.2 - a ∈ W) ∧
      ∀ i, α i p.1 p.2 = u i} : ℝ) / N ^ 2 ≤
      (1 - ε) * (2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ (-2 * (d' : ℤ)) :=
    (div_le_div_of_nonneg_right hle (sq_nonneg N)).trans_eq <| by
      rw [mul_div_assoc, (coset_card_and_ratio W a).1]
  have hsum_err : ε * (2 : ℝ) ^ (-2 * (d' : ℤ)) ≤
      ∑ lam ∈ Finset.univ.erase (0 : Fin r → ZMod 2), |E lam| := by
    have hdiff : (2 : ℝ) ^ (-(r : ℤ)) * (ε * (2 : ℝ) ^ (-2 * (d' : ℤ))) ≤
        -((2 : ℝ) ^ (-(r : ℤ)) * ∑ lam ∈ Finset.univ.erase (0 : Fin r → ZMod 2),
          (-1 : ℝ) ^ (-(∑ i : Fin r, lam i * u i)).val * E lam) := by
      rw [fourier_coset_count r α W a u] at hle_div; linarith
    refine le_of_mul_le_mul_left (hdiff.trans <| (neg_le_abs _).trans ?_) (by positivity)
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (by positivity)
    exact Finset.sum_congr rfl fun lam _ ↦ by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let B : ℝ := ε * (2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ (-2 * (d' : ℤ))
  have hB_pos : 0 < B := by positivity
  obtain ⟨lam, hlam_mem, hlam_gt⟩ :
      ∃ lam ∈ Finset.univ.erase (0 : Fin r → ZMod 2), B < |E lam| := by
    by_contra hnone; push Not at hnone
    have hle_card := Finset.sum_le_card_nsmul (Finset.univ.erase (0 : Fin r → ZMod 2))
      (fun lam ↦ |E lam|) B hnone
    have hcard_lt : ((Finset.univ.erase (0 : Fin r → ZMod 2)).card : ℝ) < (2 : ℝ) ^ r := by
      exact_mod_cast show (Finset.univ.erase (0 : Fin r → ZMod 2)).card < 2 ^ r by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
          ZMod.card 2, Fintype.card_fin]
        exact Nat.sub_lt (Nat.pos_of_ne_zero (pow_ne_zero r (by decide))) Nat.zero_lt_one
    have hstrict := mul_lt_mul_of_pos_right hcard_lt hB_pos
    rw [show (2 : ℝ) ^ r * B = ε * (2 : ℝ) ^ (-2 * (d' : ℤ)) by
      dsimp [B]; rw [mul_left_comm, mul_assoc ε, mul_left_comm ((2 : ℝ) ^ (-(r : ℤ))),
        ← zpow_natCast (2 : ℝ) r, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
        show (r : ℤ) + (-(r : ℤ) + -2 * (d' : ℤ)) = -2 * (d' : ℤ) by ring]] at hstrict
    simp only [nsmul_eq_mul] at hle_card; linarith
  have hm_γ : m ≤ (∑ i, lam i • α i).bilinRank := hα lam (Finset.mem_erase.mp hlam_mem).1
  have hpow_lt : B ^ 4 < (2 : ℝ) ^ (-(m : ℤ)) :=
    (pow_lt_pow_left₀ hlam_gt hB_pos.le (by decide : 4 ≠ 0)).trans_le
      ((abs_coset_avg_pow_four_le W a (∑ i, lam i • α i)).trans
        ((zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)))
  have hB4_ge : ε ^ 4 * (2 : ℝ) ^ (-4 * (r : ℤ) - 8 * (d : ℤ)) ≤ B ^ 4 := by
    rw [show B ^ 4 = ε ^ 4 * (2 : ℝ) ^ (-4 * (r : ℤ) - 8 * (d' : ℤ)) by
      dsimp [B]; rw [mul_pow, mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(r : ℤ))) 4, ← zpow_mul,
        ← zpow_natCast ((2 : ℝ) ^ (-2 * (d' : ℤ))) 4, ← zpow_mul, mul_assoc,
        ← zpow_add₀ (by norm_num)]; ring_nf]
    exact mul_le_mul_of_nonneg_left
      ((zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)) (pow_nonneg hε.le 4)
  have hmul := mul_lt_mul_of_pos_right (hB4_ge.trans_lt hpow_lt)
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (4 * (r : ℤ) + 8 * (d : ℤ) + m))
  rw [mul_assoc (ε ^ 4), ← zpow_add₀ (by norm_num),
    show (-4 * (r : ℤ) - 8 * (d : ℤ)) + (4 * (r : ℤ) + 8 * (d : ℤ) + m) = (m : ℤ) by ring,
    zpow_natCast, ← zpow_add₀ (by norm_num),
    show -(m : ℤ) + (4 * (r : ℤ) + 8 * (d : ℤ) + m) = ((4 * r + 8 * d : ℕ) : ℤ) by omega,
    zpow_natCast] at hmul
  linarith

/-- **Bilinear Counting Lemma (`Real.logb 2` hypothesis form)**: if
`4 * r + 8 * d + 4 * Real.logb 2 ε⁻¹ < m`, then every `u : Fin r → ZMod 2` is attained by
strictly more than `(1 - ε) * (2 : ℝ) ^ (-(r : ℤ)) * (Nat.card W : ℝ) ^ 2` pairs in
`(a + W) × (a + W)`. -/
theorem bilCountingLemma {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    (r m d : ℕ) (α : Fin r → (U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2))
    (hα : ∀ lam : Fin r → ZMod 2, lam ≠ 0 → m ≤ (∑ i, lam i • α i).bilinRank)
    (W : Submodule (ZMod 2) U) (hW : Module.finrank (ZMod 2) (U ⧸ W) ≤ d)
    (a : U) {ε : ℝ} (hε : 0 < ε) (hm : 4 * (r : ℝ) + 8 * d + 4 * Real.logb 2 ε⁻¹ < m)
    (u : Fin r → ZMod 2) :
    (1 - ε) * (2 : ℝ) ^ (-(r : ℤ)) * (Nat.card W : ℝ) ^ 2 <
      (Nat.card {p : U × U // (p.1 - a ∈ W ∧ p.2 - a ∈ W) ∧ ∀ i, α i p.1 p.2 = u i} : ℝ) := by
  have hpow_lt : (2 : ℝ) ^ (4 * r + 8 * d) < ε ^ 4 * (2 : ℝ) ^ m := by
    have hrpow := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hm
    rw [Real.rpow_add (by norm_num), mul_comm 4 (Real.logb 2 ε⁻¹), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hε), Real.rpow_natCast 2 m]
      at hrpow
    have hlt : (2 : ℝ) ^ (4 * r + 8 * d) * (ε⁻¹) ^ 4 < (2 : ℝ) ^ m := by exact_mod_cast hrpow
    calc
      (2 : ℝ) ^ (4 * r + 8 * d)
          = ε ^ 4 * ((2 : ℝ) ^ (4 * r + 8 * d) * (ε⁻¹) ^ 4) := by field_simp [hε.ne']
      _ < ε ^ 4 * (2 : ℝ) ^ m := mul_lt_mul_of_pos_left hlt (pow_pos hε 4)
  exact bilCountingLemma_of_pow_lt r m d α hα W hW a hε hpow_lt u

/-- `Finset.card` specialization of `LinearMap.bilCountingLemma` when `· ∈ W` has a
`DecidablePred` instance. -/
theorem bilCountingLemma_card_filter {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Fintype U]
    (r m d : ℕ) (α : Fin r → (U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2))
    (hα : ∀ lam : Fin r → ZMod 2, lam ≠ 0 → m ≤ (∑ i, lam i • α i).bilinRank)
    (W : Submodule (ZMod 2) U) [DecidablePred (· ∈ W)]
    (hW : Module.finrank (ZMod 2) (U ⧸ W) ≤ d)
    (a : U) {ε : ℝ} (hε : 0 < ε) (hm : 4 * (r : ℝ) + 8 * d + 4 * Real.logb 2 ε⁻¹ < m)
    (u : Fin r → ZMod 2) :
    (1 - ε) * (2 : ℝ) ^ (-(r : ℤ)) * (Nat.card W : ℝ) ^ 2 <
      ((Finset.univ.filter fun p : U × U ↦
        (p.1 - a ∈ W ∧ p.2 - a ∈ W) ∧ ∀ i, α i p.1 p.2 = u i).card : ℝ) := by
  simpa [← Fintype.card_eq_nat_card, Fintype.card_subtype] using
    bilCountingLemma r m d α hα W hW a hε hm u

/-- **Coset surjectivity corollary**: if every nonzero linear combination of
`α : Fin r → (U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2)` has rank at least `m > 4 * r + 8 * d + 4`, then
`α` restricts surjectively onto `(a + W) × (a + W)` for any subspace `W` of codimension `≤ d`. -/
theorem exists_mem_coset_bilin_eq_of_lt {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Finite U] (r m d : ℕ) (α : Fin r → (U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2))
    (hα : ∀ lam : Fin r → ZMod 2, lam ≠ 0 → m ≤ (∑ i, lam i • α i).bilinRank)
    (W : Submodule (ZMod 2) U) (hW : Module.finrank (ZMod 2) (U ⧸ W) ≤ d)
    (a : U) (hm : 4 * r + 8 * d + 4 < m) (u : Fin r → ZMod 2) :
    ∃ x y : U, x - a ∈ W ∧ y - a ∈ W ∧ ∀ i, α i x y = u i := by
  have hpow : (2 : ℝ) ^ (4 * r + 8 * d) < (1 / 2 : ℝ) ^ 4 * (2 : ℝ) ^ m := by
    have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hm
    calc
      (2 : ℝ) ^ (4 * r + 8 * d) = (1 / 2 : ℝ) ^ 4 * (2 : ℝ) ^ (4 * r + 8 * d + 4) := by
        rw [pow_add]; norm_num; ring
      _ < (1 / 2 : ℝ) ^ 4 * (2 : ℝ) ^ m := by gcongr
  have hcnt := bilCountingLemma_of_pow_lt r m d α hα W hW a (by norm_num : (0 : ℝ) < 1 / 2) hpow u
  have hpos_lhs : (0 : ℝ) < (1 - 1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) * (Nat.card W : ℝ) ^ 2 := by
    have hW_pos : (0 : ℕ) < Nat.card W := Nat.card_pos_iff.mpr ⟨⟨0, W.zero_mem⟩, Subtype.finite⟩
    positivity
  obtain ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, hu⟩, _⟩ := Nat.card_pos_iff.mp
    (show 0 < Nat.card {p : U × U // (p.1 - a ∈ W ∧ p.2 - a ∈ W) ∧ ∀ i, α i p.1 p.2 = u i} by
      exact_mod_cast hpos_lhs.trans hcnt)
  exact ⟨x, y, hx, hy, hu⟩

/-- **Subspace surjectivity corollary**: specialization of
`LinearMap.exists_mem_coset_bilin_eq_of_lt` to `a = 0`. -/
theorem exists_mem_submodule_bilin_eq_of_lt {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Finite U] (r m d : ℕ) (α : Fin r → (U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2))
    (hα : ∀ lam : Fin r → ZMod 2, lam ≠ 0 → m ≤ (∑ i, lam i • α i).bilinRank)
    (W : Submodule (ZMod 2) U) (hW : Module.finrank (ZMod 2) (U ⧸ W) ≤ d)
    (hm : 4 * r + 8 * d + 4 < m) (u : Fin r → ZMod 2) :
    ∃ x y : U, x ∈ W ∧ y ∈ W ∧ ∀ i, α i x y = u i := by
  simpa using exists_mem_coset_bilin_eq_of_lt r m d α hα W hW 0 hm u

end BilCounting

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Standard dot-product bilinear form `(x, y) ↦ ∑ i, x i * y i` on `Fin n → K`. -/
def dotBilinForm (K : Type*) [Field K] (n : ℕ) : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ ∑ i : Fin n, x i * y i)
    (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [mul_left_comm, Finset.mul_sum])

/-- Definitional unfolding of `LinearMap.dotBilinForm`. -/
theorem dotBilinForm_def (K : Type*) [Field K] (n : ℕ) :
    dotBilinForm K n = LinearMap.mk₂ K (fun x y ↦ ∑ i : Fin n, x i * y i)
      (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun c x y ↦ by simp [mul_assoc, Finset.mul_sum])
      (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun c x y ↦ by simp [mul_left_comm, Finset.mul_sum]) := rfl

/-- Evaluation of `LinearMap.dotBilinForm`. -/
@[simp]
theorem dotBilinForm_apply (K : Type*) [Field K] (n : ℕ) (x y : Fin n → K) :
    dotBilinForm K n x y = ∑ i : Fin n, x i * y i := rfl

/-- The standard dot-product bilinear form on `Fin n → K` has `bilinRank = n`. -/
theorem bilinRank_dotBilinForm (K : Type*) [Field K] (n : ℕ) :
    (dotBilinForm K n).bilinRank = n := by
  let u : Fin n → (Fin n → K) →ₗ[K] K := fun i ↦ LinearMap.proj i
  have hu : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    simpa [u, Pi.single_apply] using DFunLike.congr_fun hc (Pi.single j 1)
  exact bilinRank_eq_of_linearIndependent (dotBilinForm K n) u u hu hu (fun _ _ ↦ rfl)

/-- Concrete `[Nontrivial]` rank witness: the dot product on `Fin 2 → ZMod 2` has
`bilinRank = 2`. -/
theorem bilinRank_dotBilinForm_fin_two_zmod_two : (dotBilinForm (ZMod 2) 2).bilinRank = 2 :=
  bilinRank_dotBilinForm (ZMod 2) 2

/-- Concrete `[Nontrivial]` exponential-sum witness: the normalized character average of the dot
product on `Fin 2 → ZMod 2` equals `1 / 4`. -/
theorem expect_neg_one_pow_dotBilinForm_fin_two_zmod_two :
    (Fintype.card (Fin 2 → ZMod 2) * Fintype.card (Fin 2 → ZMod 2) : ℝ)⁻¹ *
      ∑ x : Fin 2 → ZMod 2, ∑ y : Fin 2 → ZMod 2,
        (-1 : ℝ) ^ (dotBilinForm (ZMod 2) 2 x y).val = 1 / 4 := by
  rw [expect_neg_one_pow_bilinForm, bilinRank_dotBilinForm_fin_two_zmod_two]; norm_num

/-- Non-vacuous `[Nontrivial]` regularity witness on `Fin 5 → ZMod 2` (`r = 1`, `m = 1`,
`ρ = dotBilinForm (ZMod 2) 5` with `5 = (4 * 1 + 1) * 1 ≤ ρ.bilinRank`). -/
theorem bilRegularityLemma_fin_five_zmod_two_witness :
    ∃ (U' : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (s : ℕ)
      (α : Fin s → (U' →ₗ[ZMod 2] U' →ₗ[ZMod 2] ZMod 2)),
      s ≤ 1 ∧ Module.finrank (ZMod 2) ((Fin 5 → ZMod 2) ⧸ U') ≤ 2 ∧
      (∀ (c : Fin s → ZMod 2) (μ : ZMod 2), (c ≠ 0 ∨ μ ≠ 0) →
        1 ≤ (∑ i, c i • α i +
          μ • (dotBilinForm (ZMod 2) 5).compl₁₂ U'.subtype U'.subtype).bilinRank) := by
  have hρ : (4 * 1 + 1) * 1 ≤ (dotBilinForm (ZMod 2) 5).bilinRank := by rw [bilinRank_dotBilinForm]
  obtain ⟨U', s, α, hs, hcodim, hrank, _⟩ := bilRegularityLemma 1 1
    (dotBilinForm (ZMod 2) 5) (fun _ ↦ dotBilinForm (ZMod 2) 5) hρ
  exact ⟨U', s, α, hs, hcodim, hrank⟩

private lemma dotBilinForm_fin_nine_rank_ge (lam : Fin 1 → ZMod 2) (hlam : lam ≠ 0) :
    9 ≤ (∑ i : Fin 1, lam i • dotBilinForm (ZMod 2) 9).bilinRank := by
  have h0 : lam 0 ≠ 0 := fun hz ↦ hlam (funext fun i ↦ by fin_cases i; exact hz)
  simp only [Fin.sum_univ_one]; rw [bilinRank_smul _ h0, bilinRank_dotBilinForm]

private lemma codim_top_fin_nine_le_zero :
    Module.finrank (ZMod 2) ((Fin 9 → ZMod 2) ⧸ (⊤ : Submodule (ZMod 2) (Fin 9 → ZMod 2))) ≤
      0 := by
  rw [Submodule.finrank_quotient, finrank_top, Nat.sub_self]

/-- Non-vacuous `[Nontrivial]` counting-lemma witness on `Fin 9 → ZMod 2` (`r = 1`, `d = 0`,
`m = 9 > 8`, `ε = 1 / 2`, `W = ⊤`): every value in `ZMod 2` occurs strictly more than
`(1 / 4) * 2 ^ 18` times. -/
theorem bilCountingLemma_fin_nine_zmod_two_witness (u : ZMod 2) :
    (1 - 1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 : ℤ)) *
        (Nat.card (⊤ : Submodule (ZMod 2) (Fin 9 → ZMod 2)) : ℝ) ^ 2 <
      (Nat.card {p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) //
        (p.1 ∈ (⊤ : Submodule (ZMod 2) (Fin 9 → ZMod 2)) ∧
          p.2 ∈ (⊤ : Submodule (ZMod 2) (Fin 9 → ZMod 2))) ∧
        dotBilinForm (ZMod 2) 9 p.1 p.2 = u} : ℝ) := by
  have hm : 4 * ((1 : ℕ) : ℝ) + 8 * (0 : ℕ) + 4 * Real.logb 2 (1 / 2 : ℝ)⁻¹ < (9 : ℕ) := by
    have hlog : Real.logb 2 (1 / 2 : ℝ)⁻¹ = 1 := by norm_num [Real.logb_self_eq_one]
    linarith
  simpa only [sub_zero, Fin.forall_fin_one, Nat.cast_one] using
    bilCountingLemma 1 9 0 (fun _ ↦ dotBilinForm (ZMod 2) 9) dotBilinForm_fin_nine_rank_ge
      (⊤ : Submodule (ZMod 2) (Fin 9 → ZMod 2)) codim_top_fin_nine_le_zero 0
      (by norm_num : (0 : ℝ) < 1 / 2) hm (fun _ ↦ u)

/-- Non-vacuous `[Nontrivial]` surjectivity witness of `LinearMap.bilCountingLemma` on
`Fin 9 → ZMod 2` (`r = 1`, `d = 0`, `m = 9 > 8`). -/
theorem exists_dotBilinForm_fin_nine_zmod_two_eq (u : ZMod 2) :
    ∃ x y : Fin 9 → ZMod 2, dotBilinForm (ZMod 2) 9 x y = u := by
  obtain ⟨x, y, _, _, hxy⟩ := exists_mem_submodule_bilin_eq_of_lt 1 9 0
    (fun _ ↦ dotBilinForm (ZMod 2) 9) dotBilinForm_fin_nine_rank_ge
    (⊤ : Submodule (ZMod 2) (Fin 9 → ZMod 2)) codim_top_fin_nine_le_zero (by decide) (fun _ ↦ u)
  exact ⟨x, y, hxy 0⟩

end Witnesses

end LinearMap
