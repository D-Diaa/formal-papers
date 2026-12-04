module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Baire Incompleteness of Countably-Infinite-Dimensional Normed Spaces and Dense Subspace Duals

This module establishes two foundational structural results connecting incomplete normed spaces,
dense subspace embeddings, and dual pairings in convex analysis:

1. **Baire category incompleteness of $\aleph_0$-dimensional real normed spaces**: every proper
   submodule of a real seminormed space has empty topological interior, and consequently no real
   normed vector space linearly equivalent to `ι →₀ ℝ` for a countably infinite index type `ι` can
   be complete. Exhausting the space by finite-dimensional coordinate spans produces a countable
   cover by closed proper subspaces, whose complements cannot have dense intersection in a Baire
   space. A finite-dimensional benchmark on `EuclideanSpace ℝ (Fin n)` confirms that the
   infinite-index hypothesis `[Infinite ι]` is essential.

2. **Isometric continuous dual identification for dense subspaces**: if `S` is a dense `𝕜`-linear
   subspace of a normed space `F` over a complete nontrivially normed field `𝕜`, restriction along
   `S.subtypeL` is a linear isometric equivalence `StrongDual 𝕜 F ≃ₗᵢ[𝕜] StrongDual 𝕜 S` whose
   inverse is uniform continuous linear extension. Specializing to a dense subspace `S` of a real
   Hilbert space `H` composes this restriction isometry with the Fréchet–Riesz equivalence
   `InnerProductSpace.toDual ℝ H` to identify `StrongDual ℝ S` isometrically with `H`, aligning
   Legendre–Fenchel conjugates, convex subdifferentials, and Fenchel–Moreau biconjugation on `S`
   under the ambient inner-product pairing `Submodule.hilbertSubspacePairing`. As a concrete
   infinite-dimensional realization, the finitely-supported sequence subspace
   `ConvexAnalysis.lpFinSupportSubmodule` of `lp (fun _ : ι ↦ 𝕜) p` is linearly equivalent to
   `ι →₀ 𝕜`, norm-dense whenever `1 ≤ p` and `p ≠ ⊤` (failing at `p = ⊤` for infinite `ι`),
   incomplete whenever `ι` is countably infinite, and has continuous dual isometrically identified
   with `ℓ²` at `p = 2`.

## Main declarations

* `ConvexAnalysis.interior_submodule_eq_empty_of_ne_top`,
  `ConvexAnalysis.dense_compl_submodule_of_ne_top`: every proper submodule of a real seminormed
  space has empty interior and dense complement.
* `ConvexAnalysis.not_completeSpace_of_linearEquiv_finsupp`,
  `ConvexAnalysis.not_completeSpace_of_nonempty_linearEquiv_finsupp`,
  `ConvexAnalysis.not_completeSpace_finsupp`,
  `ConvexAnalysis.not_completeSpace_finsupp_of_addGroupNorm`: no real normed space linearly
  isomorphic to `ι →₀ ℝ` for countably infinite `ι` is complete.
* `ConvexAnalysis.completeSpace_and_linearEquiv_finsupp_fin`: finite-dimensional sharpness witness
  on `EuclideanSpace ℝ (Fin n)`.
* `Submodule.strongDualEquivOfDense`: linear isometric equivalence
  `StrongDual 𝕜 F ≃ₗᵢ[𝕜] StrongDual 𝕜 S` for a dense subspace `S ≤ F`.
* `ConvexAnalysis.injective_precomp_of_denseRange`: injectivity of dual precomposition along any
  continuous linear map with dense range.
* `Submodule.strongDualHilbertEquivOfDense`, `Submodule.hilbertSubspacePairing`: Hilbert-space
  isometric dual identification `H ≃ₗᵢ[ℝ] StrongDual ℝ S` and restricted inner-product pairing
  `S →ₗ[ℝ] H →ₗ[ℝ] ℝ`.
* `ConvexAnalysis.fenchelConjugate_hilbertSubspacePairing_eq`,
  `ConvexAnalysis.fenchelConjugate_topDualPairing_flip_eq_hilbertSubspacePairing`,
  `ConvexAnalysis.mem_subdifferential_hilbertSubspacePairing_iff`,
  `ConvexAnalysis.subdifferential_hilbertSubspacePairing_eq_empty_iff`,
  `ConvexAnalysis.subdifferential_hilbertSubspacePairing_nonempty_iff`,
  `ConvexAnalysis.fenchelConjugate_flip_hilbertSubspacePairing_eq`,
  `ConvexAnalysis.fenchelConjugate_flip_hilbertSubspacePairing_eq_iff`: exact compatibility of
  `Submodule.hilbertSubspacePairing` with `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`,
  and Fenchel–Moreau biconjugate recovery on `S`.
* `ConvexAnalysis.lpFinSupportSubmodule`, `ConvexAnalysis.lpFinSupportLinearEquiv`,
  `ConvexAnalysis.dense_lpFinSupportSubmodule`,
  `ConvexAnalysis.not_dense_lpFinSupportSubmodule_top`,
  `ConvexAnalysis.not_completeSpace_lpFinSupportSubmodule`,
  `ConvexAnalysis.strongDualHilbertEquivLpFinSupport`: finitely-supported sequence subspace of `lp`,
  its linear isomorphism with `ι →₀ 𝕜`, norm density for `p ≠ ⊤`, non-density at `p = ⊤`, Baire
  incompleteness, and `ℓ²` dual identification.
-/

public section

noncomputable section

open Filter Set Topology TauCeti
open scoped ENNReal NNReal InnerProductSpace

/-! ### Part 1: Baire category incompleteness of $\aleph_0$-dimensional real normed spaces -/

namespace ConvexAnalysis

section ProperSubmoduleInterior

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every proper `ℝ`-submodule of a real seminormed space has empty topological interior. -/
theorem interior_submodule_eq_empty_of_ne_top {W : Submodule ℝ E} (hW : W ≠ ⊤) :
    interior (W : Set E) = ∅ := by
  by_contra hne
  exact hW (W.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hne))

/-- The complement of every proper `ℝ`-submodule of a real seminormed space is topologically
dense. -/
theorem dense_compl_submodule_of_ne_top {W : Submodule ℝ E} (hW : W ≠ ⊤) :
    Dense (W : Set E)ᶜ :=
  interior_eq_empty_iff_dense_compl.mp (interior_submodule_eq_empty_of_ne_top hW)

end ProperSubmoduleInterior

section BaireFinsupp

/-- No real normed vector space linearly equivalent to `ι →₀ ℝ` for a countably infinite index
type `ι` can be complete: under an enumeration `ℕ ≃ ι`, the finite coordinate spans are closed
proper subspaces with empty interior whose union exhausts the space, contradicting the Baire
category property. -/
theorem not_completeSpace_of_linearEquiv_finsupp {ι E : Type*} [Countable ι] [Infinite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (ι →₀ ℝ)) :
    ¬ CompleteSpace E := by
  intro hcomp
  obtain ⟨σ⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
  let e' : E ≃ₗ[ℝ] (ℕ →₀ ℝ) := e.trans (Finsupp.domLCongr σ.symm)
  let basisVec : ℕ → E := fun k ↦ e'.symm (Finsupp.single k 1)
  let W : ℕ → Submodule ℝ E :=
    fun N ↦ Submodule.span ℝ (basisVec '' (Finset.range N : Set ℕ))
  have hW_closed : ∀ N : ℕ, IsClosed (W N : Set E) := fun N ↦ by
    have : FiniteDimensional ℝ (W N) :=
      FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.range N)).image basisVec)
    exact (W N).isClosed_of_finiteDimensional
  have hW_ne_top : ∀ N : ℕ, W N ≠ ⊤ := fun N htop ↦ by
    let coordN : E →ₗ[ℝ] ℝ := (Finsupp.lapply (R := ℝ) (M := ℝ) N).comp e'.toLinearMap
    have hle : W N ≤ LinearMap.ker coordN := by
      refine Submodule.span_le.mpr ?_
      rintro x ⟨k, hk, rfl⟩
      have hkN : N ≠ k := (Finset.mem_range.mp hk).ne'
      simp [coordN, basisVec, Finsupp.single_eq_of_ne hkN]
    have hmem : basisVec N ∈ LinearMap.ker coordN := hle (htop.symm ▸ Submodule.mem_top)
    have hone : coordN (basisVec N) = 1 := by simp [coordN, basisVec]
    exact one_ne_zero (hone.symm.trans hmem)
  have hcover : ∀ x : E, ∃ N : ℕ, x ∈ W N := fun x ↦ by
    let f : ℕ →₀ ℝ := e' x
    refine ⟨f.support.sup id + 1, ?_⟩
    have hx_eq : x = ∑ k ∈ f.support, f k • basisVec k := by
      apply e'.injective
      rw [map_sum]
      conv_lhs => rw [show e' x = f from rfl, ← Finsupp.sum_single f]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [basisVec]
    rw [hx_eq]
    refine Submodule.sum_mem (W (f.support.sup id + 1)) fun k hk ↦ ?_
    refine Submodule.smul_mem (W (f.support.sup id + 1)) (f k) ?_
    apply Submodule.subset_span
    refine ⟨k, ?_, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
  have hd : Dense (⋂ N : ℕ, (W N : Set E)ᶜ) :=
    dense_iInter_of_isOpen_nat (fun N ↦ (hW_closed N).isOpen_compl)
      (fun N ↦ dense_compl_submodule_of_ne_top (hW_ne_top N))
  obtain ⟨x, hx⟩ := hd.nonempty
  obtain ⟨N, hxN⟩ := hcover x
  exact Set.mem_iInter.mp hx N hxN

/-- Nonempty-equivalence form of `ConvexAnalysis.not_completeSpace_of_linearEquiv_finsupp`: if a
real normed space `E` admits a linear equivalence with `ι →₀ ℝ` for countably infinite `ι`, then
`E` is not complete. -/
theorem not_completeSpace_of_nonempty_linearEquiv_finsupp {ι E : Type*} [Countable ι]
    [Infinite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (he : Nonempty (E ≃ₗ[ℝ] (ι →₀ ℝ))) :
    ¬ CompleteSpace E := by
  obtain ⟨e⟩ := he
  exact not_completeSpace_of_linearEquiv_finsupp e

/-- For any countably infinite index type `ι`, the finitely-supported function space `ι →₀ ℝ`
cannot be complete under any real normed-space structure extending its standard addition and
scalar multiplication. -/
theorem not_completeSpace_finsupp {ι : Type*} [Countable ι] [Infinite ι]
    [instG : NormedAddCommGroup (ι →₀ ℝ)] [instM : NormedSpace ℝ (ι →₀ ℝ)]
    (hadd : @Add.add (ι →₀ ℝ) instG.toAdd =
      @Add.add (ι →₀ ℝ) Finsupp.instAddCommGroup.toAdd := by rfl)
    (hsmul : @SMul.smul ℝ (ι →₀ ℝ) instM.toSMul =
      @SMul.smul ℝ (ι →₀ ℝ) (Finsupp.module ι ℝ).toSMul := by rfl) :
    ¬ CompleteSpace (ι →₀ ℝ) := by
  let fAdd : @AddHom (ι →₀ ℝ) (ι →₀ ℝ) instG.toAdd Finsupp.instAddCommGroup.toAdd :=
    @AddHom.mk (ι →₀ ℝ) (ι →₀ ℝ) instG.toAdd Finsupp.instAddCommGroup.toAdd id
      fun f g ↦ congrFun (congrFun hadd f) g
  let fLin : @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) (ι →₀ ℝ) (ι →₀ ℝ)
      instG.toAddCommMonoid Finsupp.instAddCommMonoid instM.toModule (Finsupp.module ι ℝ) :=
    @LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) (ι →₀ ℝ) (ι →₀ ℝ)
      instG.toAddCommMonoid Finsupp.instAddCommMonoid instM.toModule (Finsupp.module ι ℝ)
      fAdd fun c f ↦ congrFun (congrFun hsmul c) f
  let e : @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (ι →₀ ℝ) (ι →₀ ℝ) instG.toAddCommMonoid Finsupp.instAddCommMonoid
      instM.toModule (Finsupp.module ι ℝ) :=
    @LinearEquiv.mk ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (ι →₀ ℝ) (ι →₀ ℝ) instG.toAddCommMonoid Finsupp.instAddCommMonoid
      instM.toModule (Finsupp.module ι ℝ) fLin id (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact @not_completeSpace_of_linearEquiv_finsupp ι (ι →₀ ℝ) _ _ instG instM e

/-- Unbundled-norm form of `ConvexAnalysis.not_completeSpace_finsupp`: for any countably infinite
`ι` and any group norm `N : AddGroupNorm (ι →₀ ℝ)` satisfying `N (c • f) ≤ ‖c‖ * N f`, the induced
metric space on `ι →₀ ℝ` is incomplete. -/
theorem not_completeSpace_finsupp_of_addGroupNorm {ι : Type*} [Countable ι] [Infinite ι]
    (N : AddGroupNorm (ι →₀ ℝ)) (hN : ∀ (c : ℝ) (f : ι →₀ ℝ), N (c • f) ≤ ‖c‖ * N f) :
    ¬ @CompleteSpace (ι →₀ ℝ) N.toNormedAddCommGroup.toUniformSpace := by
  let instG : NormedAddCommGroup (ι →₀ ℝ) := N.toNormedAddCommGroup
  let instM : @NormedSpace ℝ (ι →₀ ℝ) _ instG.toSeminormedAddCommGroup :=
    @NormedSpace.mk ℝ (ι →₀ ℝ) _ instG.toSeminormedAddCommGroup (Finsupp.module ι ℝ) hN
  exact @not_completeSpace_finsupp ι _ _ instG instM rfl rfl

/-- Finite-dimensional sharpness witness for
`ConvexAnalysis.not_completeSpace_of_linearEquiv_finsupp`: for every `n : ℕ`,
`EuclideanSpace ℝ (Fin n)` is both complete and linearly equivalent to `Fin n →₀ ℝ`, showing that
`[Infinite ι]` cannot be omitted. -/
theorem completeSpace_and_linearEquiv_finsupp_fin (n : ℕ) :
    CompleteSpace (EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n →₀ ℝ)) :=
  ⟨inferInstance,
    ⟨(EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).symm⟩⟩

end BaireFinsupp

/-! ### Part 2: Dense-range dual injectivity and isometric dual identification -/

section DenseRangeAdjoint

/-- Precomposition of continuous linear functionals with a continuous linear map `A : X →L[𝕜] Y`
having dense range is injective. -/
theorem injective_precomp_of_denseRange {𝕜 X Y : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    {A : X →L[𝕜] Y} (hA : DenseRange A) :
    Function.Injective (fun ψ : StrongDual 𝕜 Y ↦ ψ.comp A) := by
  intro ψ₁ ψ₂ hψ
  apply ContinuousLinearMap.coeFn_injective
  exact hA.equalizer ψ₁.continuous ψ₂.continuous (congrArg DFunLike.coe hψ)

end DenseRangeAdjoint

end ConvexAnalysis

namespace Submodule

section StrongDualDense

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem denseRange_subtypeL {S : Submodule 𝕜 F} (hS : Dense (S : Set F)) :
    DenseRange S.subtypeL := by
  change Dense (Set.range (Subtype.val : S → F))
  rwa [Subtype.range_val]

variable [CompleteSpace 𝕜]

/-- Restriction along `S.subtypeL` identifies the continuous dual `StrongDual 𝕜 F` linear
isometrically with the continuous dual `StrongDual 𝕜 S` of any dense subspace `S ≤ F`, with
inverse given by continuous linear extension from `S` to `F`. -/
def strongDualEquivOfDense (S : Submodule 𝕜 F) (hS : Dense (S : Set F)) :
    StrongDual 𝕜 F ≃ₗᵢ[𝕜] StrongDual 𝕜 S where
  toFun ℓ := ℓ.comp S.subtypeL
  map_add' ℓ₁ ℓ₂ := ContinuousLinearMap.add_comp ℓ₁ ℓ₂ S.subtypeL
  map_smul' c ℓ := ContinuousLinearMap.smul_comp c ℓ S.subtypeL
  invFun φ := φ.extend S.subtypeL
  left_inv ℓ :=
    ContinuousLinearMap.extend_unique _ (denseRange_subtypeL hS)
      isUniformEmbedding_subtype_val.isUniformInducing ℓ rfl
  right_inv φ := by
    ext x
    exact ContinuousLinearMap.extend_eq φ (denseRange_subtypeL hS)
      isUniformEmbedding_subtype_val.isUniformInducing x
  norm_map' ℓ := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun x ↦
        ContinuousLinearMap.le_opNorm ℓ (x : F)
    · have h_dense := denseRange_subtypeL hS
      have h_ext : (ℓ.comp S.subtypeL).extend S.subtypeL = ℓ :=
        ContinuousLinearMap.extend_unique _ h_dense
          isUniformEmbedding_subtype_val.isUniformInducing ℓ rfl
      have h_bound : ‖(ℓ.comp S.subtypeL).extend S.subtypeL‖ ≤ (1 : ℝ≥0) * ‖ℓ.comp S.subtypeL‖ :=
        ContinuousLinearMap.opNorm_extend_le (ℓ.comp S.subtypeL) h_dense fun x ↦ by simp
      simpa [h_ext] using h_bound

@[simp, grind =]
theorem strongDualEquivOfDense_apply (S : Submodule 𝕜 F) (hS : Dense (S : Set F))
    (ℓ : StrongDual 𝕜 F) :
    S.strongDualEquivOfDense hS ℓ = ℓ.comp S.subtypeL := by
  rfl

theorem strongDualEquivOfDense_apply_coe (S : Submodule 𝕜 F) (hS : Dense (S : Set F))
    (ℓ : StrongDual 𝕜 F) (x : S) :
    S.strongDualEquivOfDense hS ℓ x = ℓ (x : F) := by
  rfl

@[simp, grind =]
theorem strongDualEquivOfDense_symm_apply_coe (S : Submodule 𝕜 F) (hS : Dense (S : Set F))
    (φ : StrongDual 𝕜 S) (x : S) :
    (S.strongDualEquivOfDense hS).symm φ (x : F) = φ x :=
  ContinuousLinearMap.extend_eq φ (denseRange_subtypeL hS)
    isUniformEmbedding_subtype_val.isUniformInducing x

@[simp, grind =]
theorem strongDualEquivOfDense_symm_comp_subtypeL (S : Submodule 𝕜 F) (hS : Dense (S : Set F))
    (φ : StrongDual 𝕜 S) :
    ((S.strongDualEquivOfDense hS).symm φ).comp S.subtypeL = φ := by
  simpa only [strongDualEquivOfDense_apply] using (S.strongDualEquivOfDense hS).apply_symm_apply φ

/-- Uniqueness of continuous linear extension across a dense subspace: if `ℓ : StrongDual 𝕜 F`
restricts to `φ` on `S`, then `ℓ` coincides with `(S.strongDualEquivOfDense hS).symm φ`. -/
theorem strongDualEquivOfDense_symm_eq_of_comp_subtypeL (S : Submodule 𝕜 F)
    (hS : Dense (S : Set F)) {φ : StrongDual 𝕜 S} {ℓ : StrongDual 𝕜 F}
    (hℓ : ℓ.comp S.subtypeL = φ) :
    (S.strongDualEquivOfDense hS).symm φ = ℓ := by
  apply (S.strongDualEquivOfDense hS).symm_apply_eq.mpr
  simpa only [strongDualEquivOfDense_apply] using hℓ.symm

end StrongDualDense

/-! ### Part 3: Real Hilbert-space specialization and restricted inner-product pairing -/

section HilbertPairing

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The canonical bilinear pairing `S →ₗ[ℝ] H →ₗ[ℝ] ℝ` between a submodule `S ≤ H` of a real
inner product space and the ambient space `H`, given by `(x, y) ↦ ⟪(x : H), y⟫_ℝ`. -/
def hilbertSubspacePairing (S : Submodule ℝ H) : S →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
  (innerₗ H).comp S.subtype

/-- Defining formula for `Submodule.hilbertSubspacePairing`. -/
theorem hilbertSubspacePairing_def (S : Submodule ℝ H) :
    S.hilbertSubspacePairing = (innerₗ H).comp S.subtype := by
  rfl

@[simp, grind =]
theorem hilbertSubspacePairing_apply (S : Submodule ℝ H) (x : S) (y : H) :
    S.hilbertSubspacePairing x y = ⟪(x : H), y⟫_ℝ := by
  rfl

end HilbertPairing

section HilbertDenseDual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a dense subspace `S` of a real Hilbert space `H`, composing the Fréchet–Riesz isometric
equivalence `InnerProductSpace.toDual ℝ H` with dense-subspace restriction yields a linear
isometric equivalence `H ≃ₗᵢ[ℝ] StrongDual ℝ S` sending `y : H` to `x ↦ ⟪y, (x : H)⟫_ℝ`. -/
def strongDualHilbertEquivOfDense (S : Submodule ℝ H) (hS : Dense (S : Set H)) :
    H ≃ₗᵢ[ℝ] StrongDual ℝ S :=
  (InnerProductSpace.toDual ℝ H).trans (S.strongDualEquivOfDense hS)

/-- Defining formula for `Submodule.strongDualHilbertEquivOfDense`. -/
theorem strongDualHilbertEquivOfDense_def (S : Submodule ℝ H) (hS : Dense (S : Set H)) :
    S.strongDualHilbertEquivOfDense hS =
      (InnerProductSpace.toDual ℝ H).trans (S.strongDualEquivOfDense hS) := by
  rfl

@[simp, grind =]
theorem strongDualHilbertEquivOfDense_apply (S : Submodule ℝ H) (hS : Dense (S : Set H))
    (y : H) (x : S) :
    S.strongDualHilbertEquivOfDense hS y x = ⟪y, (x : H)⟫_ℝ := by
  rfl

@[simp, grind =]
theorem inner_strongDualHilbertEquivOfDense_symm_left (S : Submodule ℝ H)
    (hS : Dense (S : Set H)) (φ : StrongDual ℝ S) (x : S) :
    ⟪(S.strongDualHilbertEquivOfDense hS).symm φ, (x : H)⟫_ℝ = φ x := by
  rw [← strongDualHilbertEquivOfDense_apply S hS, LinearIsometryEquiv.apply_symm_apply]

@[simp, grind =]
theorem inner_strongDualHilbertEquivOfDense_symm_right (S : Submodule ℝ H)
    (hS : Dense (S : Set H)) (φ : StrongDual ℝ S) (x : S) :
    ⟪(x : H), (S.strongDualHilbertEquivOfDense hS).symm φ⟫_ℝ = φ x := by
  rw [real_inner_comm, inner_strongDualHilbertEquivOfDense_symm_left]

end HilbertDenseDual

end Submodule

namespace ConvexAnalysis

section ConvexCompatibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {S : Submodule ℝ H}

/-- On a dense subspace `S` of a real Hilbert space `H`, the Legendre–Fenchel conjugate of
`f : S → EReal` with respect to `S.hilbertSubspacePairing` at `y : H` coincides with its
topological-dual conjugate at `S.strongDualHilbertEquivOfDense hS y`. -/
theorem fenchelConjugate_hilbertSubspacePairing_eq (hS : Dense (S : Set H))
    (f : S → EReal) (y : H) :
    fenchelConjugate S.hilbertSubspacePairing f y =
      fenchelConjugate (topDualPairing ℝ S).flip f (S.strongDualHilbertEquivOfDense hS y) := by
  rw [fenchelConjugate_apply, fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  simp only [Submodule.hilbertSubspacePairing_apply, LinearMap.flip_apply,
    topDualPairing_apply, Submodule.strongDualHilbertEquivOfDense_apply, real_inner_comm]

/-- Symmetric form of `ConvexAnalysis.fenchelConjugate_hilbertSubspacePairing_eq`: the
topological-dual Legendre–Fenchel conjugate on `S` at `φ : StrongDual ℝ S` equals the
`S.hilbertSubspacePairing` conjugate at `(S.strongDualHilbertEquivOfDense hS).symm φ`. -/
theorem fenchelConjugate_topDualPairing_flip_eq_hilbertSubspacePairing (hS : Dense (S : Set H))
    (f : S → EReal) (φ : StrongDual ℝ S) :
    fenchelConjugate (topDualPairing ℝ S).flip f φ =
      fenchelConjugate S.hilbertSubspacePairing f
        ((S.strongDualHilbertEquivOfDense hS).symm φ) := by
  rw [fenchelConjugate_hilbertSubspacePairing_eq hS, LinearIsometryEquiv.apply_symm_apply]

/-- For a dense subspace `S` of a real Hilbert space `H`, an ambient vector `y : H` belongs to
the subdifferential `subdifferential S.hilbertSubspacePairing f x` if and only if its induced
continuous linear functional `S.strongDualHilbertEquivOfDense hS y` belongs to the topological
subdifferential `subdifferential (topDualPairing ℝ S).flip f x`. -/
theorem mem_subdifferential_hilbertSubspacePairing_iff (hS : Dense (S : Set H))
    {f : S → EReal} {x : S} {y : H} :
    y ∈ subdifferential S.hilbertSubspacePairing f x ↔
      S.strongDualHilbertEquivOfDense hS y ∈ subdifferential (topDualPairing ℝ S).flip f x := by
  simp only [mem_subdifferential_iff, Submodule.hilbertSubspacePairing_apply,
    LinearMap.flip_apply, topDualPairing_apply, Submodule.strongDualHilbertEquivOfDense_apply,
    real_inner_comm]

/-- Under a dense embedding `S ≤ H` into a real Hilbert space, the ambient Hilbert-paired
subdifferential of `f : S → EReal` at `x : S` is empty if and only if the topological-dual
subdifferential on `S` at `x` is empty. -/
theorem subdifferential_hilbertSubspacePairing_eq_empty_iff (hS : Dense (S : Set H))
    (f : S → EReal) (x : S) :
    subdifferential S.hilbertSubspacePairing f x = ∅ ↔
      subdifferential (topDualPairing ℝ S).flip f x = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h φ hφ ↦ ?_, fun h y hy ↦
    h _ ((mem_subdifferential_hilbertSubspacePairing_iff hS).mp hy)⟩
  refine h ((S.strongDualHilbertEquivOfDense hS).symm φ) ?_
  rw [mem_subdifferential_hilbertSubspacePairing_iff hS, LinearIsometryEquiv.apply_symm_apply]
  exact hφ

/-- Nonemptiness form of `ConvexAnalysis.subdifferential_hilbertSubspacePairing_eq_empty_iff`: `f`
has a subgradient in `H` at `x : S` if and only if it has a continuous linear subgradient in
`StrongDual ℝ S` at `x`. -/
theorem subdifferential_hilbertSubspacePairing_nonempty_iff (hS : Dense (S : Set H))
    (f : S → EReal) (x : S) :
    (subdifferential S.hilbertSubspacePairing f x).Nonempty ↔
      (subdifferential (topDualPairing ℝ S).flip f x).Nonempty := by
  simp only [Set.nonempty_iff_ne_empty, not_iff_not]
  exact subdifferential_hilbertSubspacePairing_eq_empty_iff hS f x

/-- **Fenchel–Moreau biconjugate recovery on a dense Hilbert subspace.** Even when a dense
subspace `S` of a real Hilbert space `H` is incomplete, `S.hilbertSubspacePairing` represents
every continuous linear functional on `S`, so any convex lower-semicontinuous function
`f : S → EReal` never taking the value `⊥` equals its biconjugate with respect to
`S.hilbertSubspacePairing`. -/
theorem fenchelConjugate_flip_hilbertSubspacePairing_eq (hS : Dense (S : Set H))
    {f : S → EReal} (hf : Convex ℝ {p : S × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) :
    fenchelConjugate S.hilbertSubspacePairing.flip
      (fenchelConjugate S.hilbertSubspacePairing f) = f :=
  fenchelConjugate_flip_fenchelConjugate_eq
    (fun ℓ ↦ ⟨(S.strongDualHilbertEquivOfDense hS).symm ℓ, fun x ↦ by simp⟩) hf hlsc hbot

/-- Full characterization of Fenchel–Moreau biconjugate fixed points on a dense subspace `S` of a
real Hilbert space `H` with respect to `S.hilbertSubspacePairing`. -/
theorem fenchelConjugate_flip_hilbertSubspacePairing_eq_iff (hS : Dense (S : Set H))
    {f : S → EReal} :
    fenchelConjugate S.hilbertSubspacePairing.flip
      (fenchelConjugate S.hilbertSubspacePairing f) = f ↔
      Convex ℝ {p : S × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
        ((∀ x, f x ≠ ⊥) ∨ f = ⊥) :=
  fenchelConjugate_flip_fenchelConjugate_eq_iff
    (fun ℓ ↦ ⟨(S.strongDualHilbertEquivOfDense hS).symm ℓ, fun x ↦ by simp⟩)
    (fun y ↦ continuous_subtype_val.inner continuous_const)

end ConvexCompatibility

/-! ### Part 4: The finitely-supported sequence subspace of `lp` -/

section LpFinSupport

/-- The `𝕜`-submodule of finitely-supported sequences inside `lp (fun _ : ι ↦ 𝕜) p`. -/
def lpFinSupportSubmodule (𝕜 : Type*) {ι : Type*} [NormedField 𝕜] (p : ℝ≥0∞) :
    Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) p) where
  carrier := {x | (Function.support (x : ι → 𝕜)).Finite}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_zero, Function.support_zero, Set.finite_empty]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_add] at hx hy ⊢
    exact (hx.union hy).subset (Function.support_add ⇑x ⇑y)
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul] at hx ⊢
    exact hx.subset (Function.support_const_smul_subset c ⇑x)

/-- Defining carrier equation for `ConvexAnalysis.lpFinSupportSubmodule`. -/
theorem lpFinSupportSubmodule_carrier (𝕜 : Type*) {ι : Type*} [NormedField 𝕜] (p : ℝ≥0∞) :
    (lpFinSupportSubmodule (ι := ι) 𝕜 p : Set (lp (fun _ : ι ↦ 𝕜) p)) =
      {x : lp (fun _ : ι ↦ 𝕜) p | (Function.support (x : ι → 𝕜)).Finite} := by
  rfl

@[simp, grind =]
theorem mem_lpFinSupportSubmodule_iff {𝕜 ι : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    {x : lp (fun _ : ι ↦ 𝕜) p} :
    x ∈ lpFinSupportSubmodule 𝕜 p ↔ (Function.support (x : ι → 𝕜)).Finite := by
  rfl

/-- Canonical `𝕜`-linear equivalence between the finitely-supported subspace
`ConvexAnalysis.lpFinSupportSubmodule 𝕜 p` of `lp (fun _ : ι ↦ 𝕜) p` and `ι →₀ 𝕜`. -/
def lpFinSupportLinearEquiv (𝕜 : Type*) {ι : Type*} [NormedField 𝕜] (p : ℝ≥0∞) :
    lpFinSupportSubmodule (ι := ι) 𝕜 p ≃ₗ[𝕜] (ι →₀ 𝕜) where
  toFun x := Finsupp.ofSupportFinite (x.1 : ι → 𝕜) x.2
  invFun f := ⟨⟨⇑f, (memℓp_zero f.hasFiniteSupport).of_exponent_ge zero_le⟩, f.hasFiniteSupport⟩
  map_add' x y := by
    ext i
    rfl
  map_smul' c x := by
    ext i
    rfl
  left_inv x := by
    ext i
    rfl
  right_inv f := by
    ext i
    rfl

@[simp, grind =]
theorem lpFinSupportLinearEquiv_apply {𝕜 ι : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    (x : lpFinSupportSubmodule (ι := ι) 𝕜 p) (i : ι) :
    lpFinSupportLinearEquiv 𝕜 p x i = (x.1 : lp (fun _ : ι ↦ 𝕜) p) i := by
  rfl

@[simp, grind =]
theorem lpFinSupportLinearEquiv_symm_apply {𝕜 ι : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    (f : ι →₀ 𝕜) (i : ι) :
    ((lpFinSupportLinearEquiv 𝕜 p).symm f : lp (fun _ : ι ↦ 𝕜) p) i = f i := by
  rfl

/-- For `1 ≤ p` and `p ≠ ⊤`, the finitely-supported sequence subspace
`ConvexAnalysis.lpFinSupportSubmodule 𝕜 p` is norm-dense in `lp (fun _ : ι ↦ 𝕜) p`. -/
theorem dense_lpFinSupportSubmodule {𝕜 ι : Type*} [NormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    Dense (lpFinSupportSubmodule (ι := ι) 𝕜 p : Set (lp (fun _ : ι ↦ 𝕜) p)) := by
  classical
  intro f
  have hsum : HasSum (fun i : ι ↦ lp.single p i (f i)) f := lp.hasSum_single hp f
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem (lpFinSupportSubmodule 𝕜 p) fun i _ ↦ ?_
  rw [mem_lpFinSupportSubmodule_iff, lp.coeFn_single]
  refine (Set.finite_singleton i).subset fun j hj ↦ ?_
  by_contra hji
  rw [Set.mem_singleton_iff] at hji
  exact hj (by simp [hji])

/-- Sharpness of `hp : p ≠ ⊤` in `ConvexAnalysis.dense_lpFinSupportSubmodule`: when `ι` is
infinite, finitely-supported real sequences are not dense in `lp (fun _ : ι ↦ ℝ) ⊤` since the
constant sequence `1` has distance at least `1` from every finitely-supported element. -/
theorem not_dense_lpFinSupportSubmodule_top {ι : Type*} [Infinite ι] :
    ¬ Dense (lpFinSupportSubmodule (ι := ι) ℝ ⊤ : Set (lp (fun _ : ι ↦ ℝ) ⊤)) := by
  intro hd
  let u : lp (fun _ : ι ↦ ℝ) ⊤ := 1
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp (hd u) (1 / 2) (by norm_num)
  rw [SetLike.mem_coe, mem_lpFinSupportSubmodule_iff] at hx
  obtain ⟨i, hi⟩ := (Set.infinite_univ.sdiff hx).nonempty
  have hxi : x i = 0 := by
    by_contra hne
    exact hi.2 hne
  have hle : ‖(u - x) i‖ ≤ ‖u - x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (u - x) i
  have hone : ‖(u - x) i‖ = 1 := by
    have hui : u i = 1 := rfl
    rw [lp.coeFn_sub, Pi.sub_apply, hui, hxi, sub_zero, norm_one]
  rw [dist_eq_norm] at hdist
  linarith

/-- For any countably infinite index type `ι` and any `p : ℝ≥0∞` with `1 ≤ p`, the normed
subspace `ConvexAnalysis.lpFinSupportSubmodule ℝ p` of finitely-supported sequences in
`lp (fun _ : ι ↦ ℝ) p` is incomplete. -/
theorem not_completeSpace_lpFinSupportSubmodule {ι : Type*} [Countable ι] [Infinite ι]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ CompleteSpace (lpFinSupportSubmodule (ι := ι) ℝ p) :=
  not_completeSpace_of_linearEquiv_finsupp (lpFinSupportLinearEquiv ℝ p)

/-- Concrete Hilbert-space specialization of `Submodule.strongDualHilbertEquivOfDense` to `ℓ²`:
the continuous dual of the incomplete subspace `ConvexAnalysis.lpFinSupportSubmodule ℝ 2` of
finitely supported sequences is linear isometrically equivalent to `lp (fun _ : ι ↦ ℝ) 2`. -/
def strongDualHilbertEquivLpFinSupport (ι : Type*) :
    lp (fun _ : ι ↦ ℝ) 2 ≃ₗᵢ[ℝ] StrongDual ℝ (lpFinSupportSubmodule (ι := ι) ℝ 2) :=
  (lpFinSupportSubmodule (ι := ι) ℝ 2).strongDualHilbertEquivOfDense
    (dense_lpFinSupportSubmodule ENNReal.ofNat_ne_top)

/-- Defining formula for `ConvexAnalysis.strongDualHilbertEquivLpFinSupport`. -/
theorem strongDualHilbertEquivLpFinSupport_def (ι : Type*) :
    strongDualHilbertEquivLpFinSupport ι =
      (lpFinSupportSubmodule (ι := ι) ℝ 2).strongDualHilbertEquivOfDense
        (dense_lpFinSupportSubmodule ENNReal.ofNat_ne_top) := by
  rfl

@[simp, grind =]
theorem strongDualHilbertEquivLpFinSupport_apply {ι : Type*} (y : lp (fun _ : ι ↦ ℝ) 2)
    (x : lpFinSupportSubmodule (ι := ι) ℝ 2) :
    strongDualHilbertEquivLpFinSupport ι y x = ⟪y, (x : lp (fun _ : ι ↦ ℝ) 2)⟫_ℝ := by
  rfl

end LpFinSupport

end ConvexAnalysis

end
