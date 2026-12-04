module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Criteria

/-!
# Isotypic Decomposition and Cofinite Bijectivity of Fredholm Operators

This module develops domain-agnostic functional analysis for equivariant and projection-intertwined
Fredholm operators (`ContinuousLinearMap.IsFredholm`) across indexed families of subspaces
`E_m ≤ E` and `F_m ≤ F`:

1. **Finite-dimensional support from `iSupIndep`**: an independent family of submodules inside a
   finite-dimensional submodule `K` has finite nonzero support bounded by `Module.finrank R K`;
   for a Fredholm operator `T` and an `iSupIndep` family `E_m`, `ker (T|_{E_m})` vanishes for
   all but finitely many `m`.
2. **Intertwined projection splitting & finite cokernel support**: pairwise orthogonal idempotent
   projections `Q m` (`Q i ∘L Q j = 0` for `i ≠ j`) are `iSupIndep`, satisfy
   `range (Q m) ⊓ range T = (range (P m)).map T` under `Q m ∘L T = T ∘L P m`, yield linearly
   independent defect classes in `F ⧸ range T` bounded by `dim (F ⧸ range T)`, and imply
   surjectivity of `T.restrictProj P Q hPQ m` for all but finitely many `m`.
3. **Cofinite bijectivity & dimension equality**: for Banach spaces `E`, `F`, `T.restrictProj`
   gives a `ContinuousLinearEquiv` `range (P m) ≃L[𝕜] range (Q m)` and `finrank` equality for all
   `m` outside a finite `Finset ι`.
4. **Hilbert-space & unitary isotypic specializations**: specialization over `ℂ` to closed
   pairwise-orthogonal subspaces via `Submodule.starProjection` and unitary representations
   `U_E`, `U_F` commuting with `T`.
5. **Positive & negative witnesses on `ℓ²(ℕ, ℂ)`**: the unilateral right shift `lpTwoRightShift`
   is Fredholm of index `-1` and exhibits cofinite `finrank = 1` equality; dropping `iSupIndep`
   or `IsFredholm` (`lpTwoDoubleShift`) violates the conclusions.

## Main declarations

* `iSupIndep.finite_ne_bot_of_le_finiteDimensional`, `iSupIndep.ncard_ne_bot_le_finrank_of_le`,
  `ContinuousLinearMap.IsFredholm.finite_ker_domRestrict_ne_bot`,
  `ContinuousLinearMap.IsFredholm.ncard_ker_domRestrict_ne_bot_le`
* `ContinuousLinearMap.iSupIndep_range_of_pairwise_comp_eq_zero`,
  `ContinuousLinearMap.range_proj_inter_range_eq_image`,
  `ContinuousLinearMap.range_proj_le_image_iff`, `ContinuousLinearMap.restrictProj`,
  `ContinuousLinearMap.restrictProj_def`, `ContinuousLinearMap.restrictProj_apply`
* `ContinuousLinearMap.IsFredholm.finite_not_range_proj_le_range`,
  `ContinuousLinearMap.IsFredholm.ncard_not_range_proj_le_range_le`,
  `ContinuousLinearMap.IsFredholm.finite_not_surjective_restrictProj`,
  `ContinuousLinearMap.IsFredholm.exists_finset_bijective_restrictProj`,
  `ContinuousLinearMap.IsFredholm.eventually_bijective_restrictProj`,
  `ContinuousLinearMap.IsFredholm.exists_finset_continuousLinearEquiv_restrictProj`,
  `ContinuousLinearMap.IsFredholm.eventually_continuousLinearEquiv_restrictProj`,
  `ContinuousLinearMap.IsFredholm.eventually_finrank_range_proj_eq`
* `Submodule.starProjection_comp_starProjection_eq_zero_of_pairwise_isOrtho`,
  `Submodule.iSupIndep_of_pairwise_isOrtho`,
  `ContinuousLinearMap.IsFredholm.exists_finset_bijective_restrict_starProjection`,
  `ContinuousLinearMap.IsFredholm.eventually_finrank_eq_of_unitary_intertwined`
* `lpTwoRightShift`, `lpTwoRightShift_isFredholm`, `lpTwoCoordProj`,
  `lpTwoRightShift_intertwines_coordProj`, `lpTwoRightShift_eventually_finrank_eq`,
  `exists_infinite_ker_domRestrict_ne_bot_of_not_iSupIndep`, `lpTwoDoubleShift`,
  `lpTwoDoubleShift_not_isFredholm_and_violates_finrank_eq`
-/

public section

open Filter

section IndependentSupport

private lemma iSupIndep.comap_subtype_of_le
    {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {K : Submodule R M} {p : ι → Submodule R M} (hp : iSupIndep p) :
    iSupIndep (fun m ↦ (p m).comap K.subtype) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  have hsum' : ∑ j ∈ s, (v j : M) = 0 := by
    have := congrArg K.subtype hsum
    simpa using this
  exact Subtype.ext <| (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero p).mp hp s
    (fun j ↦ (v j : M)) (fun j hj ↦ hv j hj) hsum' i hi

private lemma ne_bot_subset_comap_ne_bot
    {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {K : Submodule R M} {p : ι → Submodule R M} (hle : ∀ m, p m ≤ K) :
    {m : ι | p m ≠ ⊥} ⊆ {m : ι | (p m).comap K.subtype ≠ ⊥} := by
  intro m hm hbot; apply hm; rw [Submodule.eq_bot_iff]; intro x hx
  have hxq : (⟨x, hle m hx⟩ : K) ∈ (p m).comap K.subtype := hx
  rw [hbot, Submodule.mem_bot] at hxq
  exact congrArg Subtype.val hxq

/-- An independent family of submodules all contained in a finite-dimensional submodule `K` has
finite nonzero support. -/
theorem iSupIndep.finite_ne_bot_of_le_finiteDimensional
    {R M ι : Type*} [Ring R] [IsDomain R] [StrongRankCondition R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    {K : Submodule R M} [Module.Finite R K]
    {p : ι → Submodule R M} (hp : iSupIndep p) (hle : ∀ m, p m ≤ K) :
    {m : ι | p m ≠ ⊥}.Finite := by
  have : Fintype {m : ι // (p m).comap K.subtype ≠ ⊥} :=
    hp.comap_subtype_of_le.fintypeNeBotOfFiniteDimensional
  exact (Set.finite_coe_iff.mp (inferInstance : Finite {m : ι // (p m).comap K.subtype ≠ ⊥})).subset
    (ne_bot_subset_comap_ne_bot hle)

/-- The number of nonzero submodules in an independent family contained in a finite-dimensional
submodule `K` is bounded by `Module.finrank R K`. -/
theorem iSupIndep.ncard_ne_bot_le_finrank_of_le
    {R M ι : Type*} [Ring R] [IsDomain R] [StrongRankCondition R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    {K : Submodule R M} [Module.Finite R K]
    {p : ι → Submodule R M} (hp : iSupIndep p) (hle : ∀ m, p m ≤ K) :
    {m : ι | p m ≠ ⊥}.ncard ≤ Module.finrank R K := by
  let q : ι → Submodule R K := fun m ↦ (p m).comap K.subtype
  have hq_indep : iSupIndep q := hp.comap_subtype_of_le
  have : Fintype {m : ι // q m ≠ ⊥} := hq_indep.fintypeNeBotOfFiniteDimensional
  have hq_fin : {m : ι | q m ≠ ⊥}.Finite :=
    Set.finite_coe_iff.mp (inferInstance : Finite {m : ι // q m ≠ ⊥})
  calc
    {m : ι | p m ≠ ⊥}.ncard
        ≤ {m : ι | q m ≠ ⊥}.ncard := Set.ncard_le_ncard (ne_bot_subset_comap_ne_bot hle) hq_fin
    _ = Fintype.card {m : ι // q m ≠ ⊥} := by
      rw [Set.ncard_eq_toFinset_card {m : ι | q m ≠ ⊥} hq_fin]
      exact (Fintype.card_of_subtype hq_fin.toFinset (fun m ↦ Set.Finite.mem_toFinset hq_fin)).symm
    _ ≤ Module.finrank R K := hq_indep.subtype_ne_bot_le_finrank

end IndependentSupport

namespace ContinuousLinearMap

section KernelSupport

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

private lemma ker_domRestrict_subset_map_ker
    (T : E →L[𝕜] F) (E_m : ι → Submodule 𝕜 E) :
    {m : ι | LinearMap.ker ((T : E →ₗ[𝕜] F).domRestrict (E_m m)) ≠ ⊥} ⊆
      {m : ι | (LinearMap.ker ((T : E →ₗ[𝕜] F).domRestrict (E_m m))).map (E_m m).subtype ≠ ⊥} := by
  intro m hm hbot; apply hm; rw [Submodule.eq_bot_iff]; intro y hy
  have hy' : (y : E) ∈
      (LinearMap.ker ((T : E →ₗ[𝕜] F).domRestrict (E_m m))).map (E_m m).subtype := ⟨y, hy, rfl⟩
  rw [hbot, Submodule.mem_bot] at hy'; exact Subtype.ext hy'

/-- If `T : E →L[𝕜] F` is Fredholm and `E_m` is an independent family of subspaces of `E`, then
the restricted map `T|_{E_m}` has nontrivial kernel for only finitely many `m`. -/
theorem IsFredholm.finite_ker_domRestrict_ne_bot
    {T : E →L[𝕜] F} (hT : T.IsFredholm)
    {E_m : ι → Submodule 𝕜 E} (hE : iSupIndep E_m) :
    {m : ι | LinearMap.ker ((T : E →ₗ[𝕜] F).domRestrict (E_m m)) ≠ ⊥}.Finite := by
  have : FiniteDimensional 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) := hT.finite_ker
  let K_m : ι → Submodule 𝕜 E :=
    fun m ↦ (LinearMap.ker ((T : E →ₗ[𝕜] F).domRestrict (E_m m))).map (E_m m).subtype
  have hK_indep : iSupIndep K_m := hE.mono (fun m x ⟨y, _, hy⟩ ↦ hy ▸ y.2)
  have hK_ker : ∀ m, K_m m ≤ LinearMap.ker (T : E →ₗ[𝕜] F) := by
    rintro m x ⟨y, hy, rfl⟩
    exact hy
  have hfin := hK_indep.finite_ne_bot_of_le_finiteDimensional hK_ker
  exact hfin.subset (ker_domRestrict_subset_map_ker T E_m)

/-- If `T : E →L[𝕜] F` is Fredholm and `E_m` is an independent family of subspaces of `E`, then the
number of indices `m` where `T|_{E_m}` has nontrivial kernel is bounded by `dim ker T`. -/
theorem IsFredholm.ncard_ker_domRestrict_ne_bot_le
    {T : E →L[𝕜] F} (hT : T.IsFredholm)
    {E_m : ι → Submodule 𝕜 E} (hE : iSupIndep E_m) :
    {m : ι | LinearMap.ker ((T : E →ₗ[𝕜] F).domRestrict (E_m m)) ≠ ⊥}.ncard ≤
      Module.finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) := by
  have : FiniteDimensional 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) := hT.finite_ker
  let K_m : ι → Submodule 𝕜 E :=
    fun m ↦ (LinearMap.ker ((T : E →ₗ[𝕜] F).domRestrict (E_m m))).map (E_m m).subtype
  have hK_indep : iSupIndep K_m := hE.mono (fun m x ⟨y, _, hy⟩ ↦ hy ▸ y.2)
  have hK_ker : ∀ m, K_m m ≤ LinearMap.ker (T : E →ₗ[𝕜] F) := by
    rintro m x ⟨y, hy, rfl⟩
    exact hy
  exact (Set.ncard_le_ncard (ker_domRestrict_subset_map_ker T E_m)
    (hK_indep.finite_ne_bot_of_le_finiteDimensional hK_ker)).trans
    (hK_indep.ncard_ne_bot_le_finrank_of_le hK_ker)

end KernelSupport

section ProjectionSplitting

variable {𝕜 E F ι : Type*} [Ring 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- A family of idempotent continuous linear projections `Q m` satisfying `Q i ∘L Q j = 0` for
`i ≠ j` has independent ranges `iSupIndep (fun m ↦ LinearMap.range (Q m).toLinearMap)`. -/
theorem iSupIndep_range_of_pairwise_comp_eq_zero
    {Q : ι → (F →L[𝕜] F)} (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    iSupIndep (fun m ↦ LinearMap.range (Q m).toLinearMap) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  obtain ⟨y, hy⟩ := hv i hi
  have hQi_mem : Q i (v i) = v i := by
    rw [← hy]
    exact DFunLike.congr_fun (hQ_idem i).eq y
  have hQi_other : ∀ j ∈ s, j ≠ i → Q i (v j) = 0 := by
    intro j hj hji
    obtain ⟨z, hz⟩ := hv j hj
    rw [← hz]
    exact DFunLike.congr_fun (hQ_ortho hji.symm) z
  have h0 : Q i (∑ j ∈ s, v j) = 0 := by rw [hsum, map_zero]
  rw [map_sum, Finset.sum_eq_single i] at h0
  · exact hQi_mem.symm.trans h0
  · intro j hj hji
    exact hQi_other j hj hji
  · intro hi'
    exact (hi' hi).elim

/-- If `P` and `Q` are bounded operators intertwining `T` (`Q ∘L T = T ∘L P`) with `Q` idempotent,
then `range Q ⊓ range T = (range P).map T`. -/
theorem range_proj_inter_range_eq_image
    (T : E →L[𝕜] F) {P : E →L[𝕜] E} {Q : F →L[𝕜] F}
    (hPQ : Q ∘L T = T ∘L P) (hQ : IsIdempotentElem Q) :
    LinearMap.range Q.toLinearMap ⊓ LinearMap.range T.toLinearMap =
      (LinearMap.range P.toLinearMap).map T.toLinearMap := by
  apply le_antisymm
  · rintro y ⟨⟨z, rfl⟩, ⟨x, hTx⟩⟩
    refine ⟨P x, ⟨x, rfl⟩, ?_⟩
    have h1 : T (P x) = Q (T x) := (DFunLike.congr_fun hPQ x).symm
    have hTx' : T x = Q z := hTx
    have hQz : Q (Q z) = Q z := DFunLike.congr_fun hQ.eq z
    exact h1.trans (hTx' ▸ hQz)
  · rintro y ⟨x, ⟨u, rfl⟩, rfl⟩
    exact ⟨⟨T u, DFunLike.congr_fun hPQ u⟩, ⟨P u, rfl⟩⟩

/-- Under `Q ∘L T = T ∘L P` with `Q` idempotent, `range Q` lies in the `T`-image of `range P`
if and only if `range Q ≤ range T`. -/
theorem range_proj_le_image_iff
    (T : E →L[𝕜] F) {P : E →L[𝕜] E} {Q : F →L[𝕜] F}
    (hPQ : Q ∘L T = T ∘L P) (hQ : IsIdempotentElem Q) :
    LinearMap.range Q.toLinearMap ≤ (LinearMap.range P.toLinearMap).map T.toLinearMap ↔
      LinearMap.range Q.toLinearMap ≤ LinearMap.range T.toLinearMap := by
  rw [← range_proj_inter_range_eq_image T hPQ hQ, le_inf_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_rfl, h⟩⟩

/-- The restricted continuous linear map `range (P m) →L[𝕜] range (Q m)` induced by an
intertwining identity `Q m ∘L T = T ∘L P m`. -/
@[expose]
def restrictProj (T : E →L[𝕜] F) (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m) (m : ι) :
    LinearMap.range (P m).toLinearMap →L[𝕜] LinearMap.range (Q m).toLinearMap :=
  T.restrict (p := LinearMap.range (P m).toLinearMap) (q := LinearMap.range (Q m).toLinearMap)
    (by rintro _ ⟨x, rfl⟩; exact ⟨T x, DFunLike.congr_fun (hPQ m) x⟩)

/-- Definitional unfolding of `ContinuousLinearMap.restrictProj`. -/
lemma restrictProj_def (T : E →L[𝕜] F) (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m) (m : ι) :
    T.restrictProj P Q hPQ m =
      T.restrict (p := LinearMap.range (P m).toLinearMap)
        (q := LinearMap.range (Q m).toLinearMap)
        (fun _ ⟨x, hx⟩ ↦ ⟨T x, hx ▸ DFunLike.congr_fun (hPQ m) x⟩) :=
  rfl

/-- Evaluation of `ContinuousLinearMap.restrictProj` in the ambient codomain `F`. -/
@[simp, grind =]
lemma restrictProj_apply (T : E →L[𝕜] F) (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m) (m : ι) (x : LinearMap.range (P m).toLinearMap) :
    (T.restrictProj P Q hPQ m x : F) = T (x : E) :=
  rfl

end ProjectionSplitting

section CokernelAndBijectivity

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

private lemma exists_linearIndependent_defect_mkQ
    {T : E →L[𝕜] F}
    (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m) (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    ∃ y : {m : ι | ¬ LinearMap.range (Q m).toLinearMap ≤ LinearMap.range T.toLinearMap} → F,
      LinearIndependent 𝕜 (fun m ↦ (LinearMap.range T.toLinearMap).mkQ (y m)) := by
  let R := LinearMap.range T.toLinearMap
  have hex : ∀ m : {m : ι | ¬ LinearMap.range (Q m).toLinearMap ≤ R},
      ∃ y ∈ LinearMap.range (Q m.1).toLinearMap, y ∉ R := by
    intro m; by_contra! hle; exact m.2 hle
  choose y hyQ hyR using hex
  refine ⟨y, ?_⟩
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hmem_R : (∑ j ∈ s, g j • y j) ∈ R := by
    rw [← Submodule.ker_mkQ R, LinearMap.mem_ker, map_sum]
    simpa only [map_smul] using hsum
  have hQi_mem_R : Q i.1 (∑ j ∈ s, g j • y j) ∈ R := by
    obtain ⟨x, hx⟩ := hmem_R
    exact ⟨P i.1 x, hx ▸ (DFunLike.congr_fun (hPQ i.1) x).symm⟩
  have hQi_sum : Q i.1 (∑ j ∈ s, g j • y j) = g i • y i := by
    rw [map_sum, Finset.sum_eq_single i]
    · obtain ⟨z, hz⟩ := hyQ i
      have hQz : Q i.1 (Q i.1 z) = Q i.1 z := DFunLike.congr_fun (hQ_idem i.1).eq z
      have hyz : (Q i.1).toLinearMap z = y i := hz
      rw [map_smul, ← hyz]
      exact congrArg (g i • ·) hQz
    · intro j hj hji
      obtain ⟨z, hz⟩ := hyQ j
      have hij : i.1 ≠ j.1 := fun heq ↦ hji (Subtype.ext heq).symm
      have h0 : Q i.1 (Q j.1 z) = 0 := DFunLike.congr_fun (hQ_ortho hij) z
      have hyz : (Q j.1).toLinearMap z = y j := hz
      rw [map_smul, ← hyz]
      exact (congrArg (g j • ·) h0).trans (smul_zero _)
    · exact fun hi' ↦ (hi' hi).elim
  rw [hQi_sum] at hQi_mem_R
  by_contra hgi
  exact hyR i (by simpa [hgi] using R.smul_mem (g i)⁻¹ hQi_mem_R)

/-- If `T : E →L[𝕜] F` is Fredholm and `P m`, `Q m` are projections intertwining `T`
(`Q m ∘L T = T ∘L P m`) such that `Q m` are pairwise orthogonal idempotents
(`Q i ∘L Q j = 0` for `i ≠ j`), then `range (Q m) ≤ range T` holds for all but finitely many
`m : ι`. -/
theorem IsFredholm.finite_not_range_proj_le_range
    {T : E →L[𝕜] F} (hT : T.IsFredholm)
    (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m) (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    {m : ι | ¬ LinearMap.range (Q m).toLinearMap ≤ LinearMap.range T.toLinearMap}.Finite := by
  have : FiniteDimensional 𝕜 (F ⧸ LinearMap.range T.toLinearMap) := hT.finite_coker
  obtain ⟨_, hlin⟩ := exists_linearIndependent_defect_mkQ P Q hPQ hQ_idem hQ_ortho
  exact Set.finite_coe_iff.mp hlin.finite

/-- Under the hypotheses of `IsFredholm.finite_not_range_proj_le_range`, the number of defect
indices where `¬ (range (Q m) ≤ range T)` is at most `dim (F ⧸ range T)`. -/
theorem IsFredholm.ncard_not_range_proj_le_range_le
    {T : E →L[𝕜] F} (hT : T.IsFredholm)
    (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m) (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    {m : ι | ¬ LinearMap.range (Q m).toLinearMap ≤ LinearMap.range T.toLinearMap}.ncard ≤
      Module.finrank 𝕜 (F ⧸ LinearMap.range T.toLinearMap) := by
  have : FiniteDimensional 𝕜 (F ⧸ LinearMap.range T.toLinearMap) := hT.finite_coker
  obtain ⟨_, hlin⟩ := exists_linearIndependent_defect_mkQ P Q hPQ hQ_idem hQ_ortho
  have hfin :
      {m : ι | ¬ LinearMap.range (Q m).toLinearMap ≤ LinearMap.range T.toLinearMap}.Finite :=
    Set.finite_coe_iff.mp hlin.finite
  have : Fintype {m : ι // ¬ LinearMap.range (Q m).toLinearMap ≤ LinearMap.range T.toLinearMap} :=
    hfin.fintype
  calc
    {m : ι | ¬ LinearMap.range (Q m).toLinearMap ≤ LinearMap.range T.toLinearMap}.ncard
        = Fintype.card
            {m : ι // ¬ LinearMap.range (Q m).toLinearMap ≤ LinearMap.range T.toLinearMap} := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      exact (Fintype.card_of_subtype hfin.toFinset (fun m ↦ Set.Finite.mem_toFinset hfin)).symm
    _ ≤ Module.finrank 𝕜 (F ⧸ LinearMap.range T.toLinearMap) := hlin.fintype_card_le_finrank

/-- If `T : E →L[𝕜] F` is Fredholm and `P m`, `Q m` are projections intertwining `T`
(`Q m ∘L T = T ∘L P m`) with `Q m` pairwise orthogonal idempotents, then the restricted operator
`T.restrictProj P Q hPQ m : range (P m) →L[𝕜] range (Q m)` is surjective for all but finitely
many `m : ι`. -/
theorem IsFredholm.finite_not_surjective_restrictProj
    {T : E →L[𝕜] F} (hT : T.IsFredholm)
    (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m) (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    {m : ι | ¬ Function.Surjective (T.restrictProj P Q hPQ m)}.Finite := by
  refine (hT.finite_not_range_proj_le_range P Q hPQ hQ_idem hQ_ortho).subset fun m hm hle ↦ hm ?_
  have himg := (range_proj_le_image_iff T (hPQ m) (hQ_idem m)).mpr hle
  rintro ⟨y, hyQ⟩
  obtain ⟨x, hxP, hTx⟩ := himg hyQ
  exact ⟨⟨x, hxP⟩, Subtype.ext hTx⟩

/-- If `T : E →L[𝕜] F` is Fredholm and `P m`, `Q m` are projections intertwining `T`
(`Q m ∘L T = T ∘L P m`) such that `range (P m)` is independent and `Q m` are pairwise orthogonal
idempotents, then there exists a finite set `S : Finset ι` such that for all `m ∉ S`,
`T.restrictProj P Q hPQ m` is bijective. -/
theorem IsFredholm.exists_finset_bijective_restrictProj
    {T : E →L[𝕜] F} (hT : T.IsFredholm)
    (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m)
    (hP_indep : iSupIndep (fun m ↦ LinearMap.range (P m).toLinearMap))
    (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    ∃ S : Finset ι, ∀ m ∉ S, Function.Bijective (T.restrictProj P Q hPQ m) := by
  classical
  have hker_fin := hT.finite_ker_domRestrict_ne_bot hP_indep
  have hsurj_fin := hT.finite_not_surjective_restrictProj P Q hPQ hQ_idem hQ_ortho
  refine ⟨hker_fin.toFinset ∪ hsurj_fin.toFinset, fun m hm ↦ ?_⟩
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hm
  have hker :
      LinearMap.ker ((T : E →ₗ[𝕜] F).domRestrict (LinearMap.range (P m).toLinearMap)) = ⊥ :=
    not_not.mp hm.1
  refine ⟨fun x y hxy ↦ ?_, not_not.mp hm.2⟩
  have hmem : x - y ∈
      LinearMap.ker ((T : E →ₗ[𝕜] F).domRestrict (LinearMap.range (P m).toLinearMap)) := by
    change T ((x : E) - (y : E)) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hxy
  rw [hker, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Cofinite-filter form of `IsFredholm.exists_finset_bijective_restrictProj`: for all but
finitely many `m : ι`, `T.restrictProj P Q hPQ m` is bijective. -/
theorem IsFredholm.eventually_bijective_restrictProj
    {T : E →L[𝕜] F} (hT : T.IsFredholm)
    (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m)
    (hP_indep : iSupIndep (fun m ↦ LinearMap.range (P m).toLinearMap))
    (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    ∀ᶠ m in cofinite, Function.Bijective (T.restrictProj P Q hPQ m) := by
  obtain ⟨S, hS⟩ := hT.exists_finset_bijective_restrictProj P Q hPQ hP_indep hQ_idem hQ_ortho
  exact Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun m hm ↦ by
    by_contra hmS; exact hm (hS m hmS))

section BanachEquiv

variable {E' F' : Type*}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [CompleteSpace F']

/-- When `E'` and `F'` are complete and `P m`, `Q m` are idempotents (making their ranges closed
and hence complete), `T.restrictProj P Q hPQ m` is a continuous linear equivalence
`range (P m) ≃L[𝕜] range (Q m)` for all `m` outside a finite set `S : Finset ι`. -/
theorem IsFredholm.exists_finset_continuousLinearEquiv_restrictProj
    {T : E' →L[𝕜] F'} (hT : T.IsFredholm)
    (P : ι → (E' →L[𝕜] E')) (Q : ι → (F' →L[𝕜] F'))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m)
    (hP_idem : ∀ m, IsIdempotentElem (P m))
    (hP_ortho : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    ∃ S : Finset ι, ∀ m ∉ S,
      Nonempty (LinearMap.range (P m).toLinearMap ≃L[𝕜] LinearMap.range (Q m).toLinearMap) := by
  have hP_indep := iSupIndep_range_of_pairwise_comp_eq_zero hP_idem hP_ortho
  obtain ⟨S, hS⟩ := hT.exists_finset_bijective_restrictProj P Q hPQ hP_indep hQ_idem hQ_ortho
  refine ⟨S, fun m hm ↦ ?_⟩
  have : CompleteSpace (LinearMap.range (P m).toLinearMap) :=
    (IsIdempotentElem.isClosed_range (hP_idem m)).completeSpace_coe
  have : CompleteSpace (LinearMap.range (Q m).toLinearMap) :=
    (IsIdempotentElem.isClosed_range (hQ_idem m)).completeSpace_coe
  exact ⟨(LinearEquiv.ofBijective (T.restrictProj P Q hPQ m).toLinearMap
    (hS m hm)).toContinuousLinearEquivOfContinuous (T.restrictProj P Q hPQ m).continuous⟩

/-- Cofinite-filter form of `IsFredholm.exists_finset_continuousLinearEquiv_restrictProj`. -/
theorem IsFredholm.eventually_continuousLinearEquiv_restrictProj
    {T : E' →L[𝕜] F'} (hT : T.IsFredholm)
    (P : ι → (E' →L[𝕜] E')) (Q : ι → (F' →L[𝕜] F'))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m)
    (hP_idem : ∀ m, IsIdempotentElem (P m))
    (hP_ortho : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    ∀ᶠ m in cofinite,
      Nonempty (LinearMap.range (P m).toLinearMap ≃L[𝕜] LinearMap.range (Q m).toLinearMap) := by
  obtain ⟨S, hS⟩ := hT.exists_finset_continuousLinearEquiv_restrictProj P Q hPQ hP_idem hP_ortho
    hQ_idem hQ_ortho
  exact Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun m hm ↦ by
    by_contra hmS
    exact hm (hS m hmS))

end BanachEquiv

/-- Under the projection-intertwining hypotheses on a Fredholm operator `T`, the subspaces
`range (P m)` and `range (Q m)` have equal dimension `Module.finrank` for all `m` outside a
finite set `S : Finset ι`. -/
theorem IsFredholm.eventually_finrank_range_proj_eq
    {T : E →L[𝕜] F} (hT : T.IsFredholm)
    (P : ι → (E →L[𝕜] E)) (Q : ι → (F →L[𝕜] F))
    (hPQ : ∀ m, Q m ∘L T = T ∘L P m)
    (hP_indep : iSupIndep (fun m ↦ LinearMap.range (P m).toLinearMap))
    (hQ_idem : ∀ m, IsIdempotentElem (Q m))
    (hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0) :
    ∀ᶠ m in cofinite,
      Module.finrank 𝕜 (LinearMap.range (P m).toLinearMap) =
        Module.finrank 𝕜 (LinearMap.range (Q m).toLinearMap) := by
  refine (hT.eventually_bijective_restrictProj P Q hPQ hP_indep hQ_idem hQ_ortho).mono fun m hm ↦ ?_
  exact (LinearEquiv.ofBijective (T.restrictProj P Q hPQ m).toLinearMap hm).finrank_eq

end CokernelAndBijectivity

end ContinuousLinearMap

section HilbertSpecialization

namespace Submodule

/-- Pairwise orthogonal subspaces with orthogonal projections satisfy `P_i ∘L P_j = 0` for
`i ≠ j`. -/
theorem starProjection_comp_starProjection_eq_zero_of_pairwise_isOrtho
    {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {V : ι → Submodule 𝕜 E} [∀ m, (V m).HasOrthogonalProjection]
    (hV : Pairwise (fun i j ↦ V i ⟂ V j)) :
    Pairwise (fun i j ↦ (V i).starProjection ∘L (V j).starProjection = 0) :=
  fun _ _ hij ↦ (hV hij).starProjection_comp_starProjection

/-- Closed pairwise orthogonal subspaces in an inner product space are independent (`iSupIndep`). -/
theorem iSupIndep_of_pairwise_isOrtho
    {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {V : ι → Submodule 𝕜 E} (hV : Pairwise (fun i j ↦ V i ⟂ V j)) :
    iSupIndep V :=
  (OrthogonalFamily.of_pairwise hV).independent

end Submodule

namespace ContinuousLinearMap

/-- Hilbert-space specialization: if `T : E →L[ℂ] F` is Fredholm between Hilbert spaces and
`(E_m)`, `(F_m)` are closed pairwise-orthogonal families whose orthogonal projections satisfy
`(F_m).starProjection ∘L T = T ∘L (E_m).starProjection`, then outside a finite set `S : Finset ι`,
`T` induces a continuous linear equivalence `E_m ≃L[ℂ] F_m` and
`finrank ℂ (E_m) = finrank ℂ (F_m)`. -/
theorem IsFredholm.exists_finset_bijective_restrict_starProjection
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} (hT : T.IsFredholm)
    (E_m : ι → Submodule ℂ E) (F_m : ι → Submodule ℂ F)
    (hE_closed : ∀ m, IsClosed (E_m m : Set E))
    (hF_closed : ∀ m, IsClosed (F_m m : Set F))
    (hE_ortho : Pairwise (fun i j ↦ E_m i ⟂ E_m j))
    (hF_ortho : Pairwise (fun i j ↦ F_m i ⟂ F_m j))
    (hPQ : ∀ m,
      have : (F_m m).HasOrthogonalProjection :=
        have := (hF_closed m).completeSpace_coe; .ofCompleteSpace _
      have : (E_m m).HasOrthogonalProjection :=
        have := (hE_closed m).completeSpace_coe; .ofCompleteSpace _
      (F_m m).starProjection ∘L T = T ∘L (E_m m).starProjection) :
    ∃ S : Finset ι, ∀ m ∉ S,
      ∃ hmap : Set.MapsTo T (E_m m) (F_m m),
        Function.Bijective (T.restrict hmap) ∧
        Nonempty (E_m m ≃L[ℂ] F_m m) ∧
        Module.finrank ℂ (E_m m) = Module.finrank ℂ (F_m m) := by
  classical
  have (m : ι) : (E_m m).HasOrthogonalProjection :=
    have := (hE_closed m).completeSpace_coe; .ofCompleteSpace _
  have (m : ι) : (F_m m).HasOrthogonalProjection :=
    have := (hF_closed m).completeSpace_coe; .ofCompleteSpace _
  let P : ι → (E →L[ℂ] E) := fun m ↦ (E_m m).starProjection
  let Q : ι → (F →L[ℂ] F) := fun m ↦ (F_m m).starProjection
  have hP_idem : ∀ m, IsIdempotentElem (P m) := fun m ↦ (E_m m).isIdempotentElem_starProjection
  have hQ_idem : ∀ m, IsIdempotentElem (Q m) := fun m ↦ (F_m m).isIdempotentElem_starProjection
  have hP_ortho : Pairwise fun i j ↦ P i ∘L P j = 0 :=
    Submodule.starProjection_comp_starProjection_eq_zero_of_pairwise_isOrtho hE_ortho
  have hQ_ortho : Pairwise fun i j ↦ Q i ∘L Q j = 0 :=
    Submodule.starProjection_comp_starProjection_eq_zero_of_pairwise_isOrtho hF_ortho
  have hP_indep := iSupIndep_range_of_pairwise_comp_eq_zero hP_idem hP_ortho
  obtain ⟨S, hS⟩ := hT.exists_finset_bijective_restrictProj P Q hPQ hP_indep hQ_idem hQ_ortho
  refine ⟨S, fun m hm ↦ ?_⟩
  have hbij := hS m hm
  have hrangeP : LinearMap.range (P m).toLinearMap = E_m m := by simp [P]
  have hrangeQ : LinearMap.range (Q m).toLinearMap = F_m m := by simp [Q]
  have hmap : Set.MapsTo T (E_m m) (F_m m) := by
    intro x hx
    have hx' : x ∈ LinearMap.range (P m).toLinearMap := hrangeP ▸ hx
    have hTx : T x ∈ LinearMap.range (Q m).toLinearMap := by
      obtain ⟨u, hu⟩ := hx'
      refine ⟨T u, ?_⟩
      calc
        Q m (T u) = T (P m u) := DFunLike.congr_fun (hPQ m) u
        _ = T x := by rw [← hu]; rfl
    exact hrangeQ ▸ hTx
  have : CompleteSpace (E_m m) := (hE_closed m).completeSpace_coe
  have : CompleteSpace (F_m m) := (hF_closed m).completeSpace_coe
  have : CompleteSpace (LinearMap.range (P m).toLinearMap) :=
    (IsIdempotentElem.isClosed_range (hP_idem m)).completeSpace_coe
  have : CompleteSpace (LinearMap.range (Q m).toLinearMap) :=
    (IsIdempotentElem.isClosed_range (hQ_idem m)).completeSpace_coe
  let eP : E_m m ≃L[ℂ] LinearMap.range (P m).toLinearMap :=
    (LinearEquiv.ofEq (E_m m) (LinearMap.range (P m).toLinearMap)
      hrangeP.symm).toContinuousLinearEquivOfContinuous (continuous_subtype_val.subtype_mk _)
  let eQ : LinearMap.range (Q m).toLinearMap ≃L[ℂ] F_m m :=
    (LinearEquiv.ofEq (LinearMap.range (Q m).toLinearMap) (F_m m)
      hrangeQ).toContinuousLinearEquivOfContinuous (continuous_subtype_val.subtype_mk _)
  have hbij' : Function.Bijective (T.restrict hmap) := by
    have hcomp : ⇑(T.restrict hmap) =
        ⇑(eQ.toContinuousLinearMap ∘L (T.restrictProj P Q hPQ m) ∘L eP.toContinuousLinearMap) := by
      ext x
      rfl
    rw [hcomp]
    exact eQ.bijective.comp (hbij.comp eP.bijective)
  let e : E_m m ≃L[ℂ] F_m m :=
    (LinearEquiv.ofBijective
      (T.restrict hmap).toLinearMap hbij').toContinuousLinearEquivOfContinuous
      (T.restrict hmap).continuous
  exact ⟨hmap, hbij', ⟨e⟩, e.toLinearEquiv.finrank_eq⟩

/-- Unitary representation specialization: if `U_E : G →* (E ≃ₗᵢ[ℂ] E)` and
`U_F : G →* (F ≃ₗᵢ[ℂ] F)` commute with a Fredholm operator `T : E →L[ℂ] F`
(`(U_F g : F →L[ℂ] F) ∘L T = T ∘L (U_E g : E →L[ℂ] E)`), and closed pairwise-orthogonal subspaces
`(E_m)`, `(F_m)` have projections intertwined by `T` and invariant under the unitary actions,
then outside a finite set `S : Finset ι`, `T` induces equivariant continuous linear equivalences
`E_m ≃L[ℂ] F_m` and `finrank ℂ (E_m) = finrank ℂ (F_m)`. -/
theorem IsFredholm.eventually_finrank_eq_of_unitary_intertwined
    {G E F ι : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U_E : G →* (E ≃ₗᵢ[ℂ] E)) (U_F : G →* (F ≃ₗᵢ[ℂ] F))
    {T : E →L[ℂ] F} (hT : T.IsFredholm)
    (hUT : ∀ g : G, (U_F g : F →L[ℂ] F) ∘L T = T ∘L (U_E g : E →L[ℂ] E))
    (E_m : ι → Submodule ℂ E) (F_m : ι → Submodule ℂ F)
    (hE_closed : ∀ m, IsClosed (E_m m : Set E))
    (hF_closed : ∀ m, IsClosed (F_m m : Set F))
    (hE_ortho : Pairwise (fun i j ↦ E_m i ⟂ E_m j))
    (hF_ortho : Pairwise (fun i j ↦ F_m i ⟂ F_m j))
    (hE_inv : ∀ g m, E_m m = (E_m m).map ((U_E g).toLinearEquiv : E →ₗ[ℂ] E))
    (hPQ : ∀ m,
      have : (F_m m).HasOrthogonalProjection :=
        have := (hF_closed m).completeSpace_coe; .ofCompleteSpace _
      have : (E_m m).HasOrthogonalProjection :=
        have := (hE_closed m).completeSpace_coe; .ofCompleteSpace _
      (F_m m).starProjection ∘L T = T ∘L (E_m m).starProjection) :
    ∀ᶠ m in cofinite,
      ∃ (_hmap : Set.MapsTo T (E_m m) (F_m m)) (e : E_m m ≃L[ℂ] F_m m),
        (∀ x, (e x : F) = T (x : E)) ∧
        (∀ g (x : E_m m),
          (e ⟨U_E g (x : E), by
            have hmem : U_E g (x : E) ∈
                (E_m m).map ((U_E g).toLinearEquiv : E →ₗ[ℂ] E) :=
              ⟨(x : E), x.2, rfl⟩
            have heq := hE_inv g m
            rw [← heq] at hmem
            exact hmem⟩ : F) = U_F g (e x : F)) ∧
        Module.finrank ℂ (E_m m) = Module.finrank ℂ (F_m m) := by
  obtain ⟨S, hS⟩ := hT.exists_finset_bijective_restrict_starProjection E_m F_m hE_closed hF_closed
    hE_ortho hF_ortho hPQ
  refine Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun m hm ↦ ?_)
  by_contra hmS
  obtain ⟨hmap, hbij, _, hfin⟩ := hS m hmS
  have : CompleteSpace (E_m m) := (hE_closed m).completeSpace_coe
  have : CompleteSpace (F_m m) := (hF_closed m).completeSpace_coe
  let e' : E_m m ≃L[ℂ] F_m m :=
    (LinearEquiv.ofBijective (T.restrict hmap).toLinearMap hbij).toContinuousLinearEquivOfContinuous
      (T.restrict hmap).continuous
  refine hm ⟨hmap, e', ?_, ?_, hfin⟩
  · intro x; rfl
  · intro g x
    change T (U_E g (x : E)) = U_F g (T (x : E))
    exact (DFunLike.congr_fun (hUT g) (x : E)).symm

end ContinuousLinearMap

end HilbertSpecialization

section Witnesses

open scoped lp

private lemma lpTwo_shift_memℓp {σ : ℕ → ℕ} (hσ : Function.Injective σ) (x : ℓ²(ℕ, ℂ))
    (f : ℕ → ℂ) (hf_eq : ∀ k, f (σ k) = x k) (hf_zero : ∀ n, n ∉ Set.range σ → f n = 0) :
    Memℓp f 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine memℓp_gen' (p := 2) (C := ‖x‖ ^ 2) fun s ↦ ?_
  let t : Finset ℕ := s.preimage σ (fun a _ b _ hab ↦ hσ hab)
  have h0 : ∀ n ∈ s, n ∉ Set.range σ → ‖f n‖ ^ (2 : ENNReal).toReal = 0 := fun n _ hn ↦ by
    rw [hf_zero n hn, norm_zero, Real.zero_rpow hp.ne']
  have hsum_le : ∑ n ∈ s, ‖f n‖ ^ (2 : ENNReal).toReal ≤
      ∑ k ∈ t, ‖x k‖ ^ (2 : ENNReal).toReal := by
    rw [← Finset.sum_preimage σ s (fun a _ b _ hab ↦ hσ hab)
      (fun n ↦ ‖f n‖ ^ (2 : ENNReal).toReal) h0]
    exact Finset.sum_le_sum fun k _ ↦ by rw [hf_eq k]
  calc
    ∑ n ∈ s, ‖f n‖ ^ (2 : ENNReal).toReal ≤ ∑ k ∈ t, ‖x k‖ ^ (2 : ENNReal).toReal := hsum_le
    _ ≤ ‖x‖ ^ (2 : ENNReal).toReal := lp.sum_rpow_le_norm_rpow hp x t
    _ = ‖x‖ ^ 2 := by norm_num

private lemma lpTwo_shift_norm_le {σ : ℕ → ℕ} (hσ : Function.Injective σ) (x y : ℓ²(ℕ, ℂ))
    (hy_eq : ∀ k, y (σ k) = x k) (hy_zero : ∀ n, n ∉ Set.range σ → y n = 0) : ‖y‖ ≤ ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine lp.norm_le_of_forall_sum_le hp (norm_nonneg x) fun s ↦ ?_
  let t : Finset ℕ := s.preimage σ (fun a _ b _ hab ↦ hσ hab)
  have h0 : ∀ n ∈ s, n ∉ Set.range σ → ‖y n‖ ^ (2 : ENNReal).toReal = 0 := fun n _ hn ↦ by
    rw [hy_zero n hn, norm_zero, Real.zero_rpow hp.ne']
  rw [← Finset.sum_preimage σ s (fun a _ b _ hab ↦ hσ hab)
    (fun n ↦ ‖y n‖ ^ (2 : ENNReal).toReal) h0]
  exact (Finset.sum_le_sum fun k _ ↦ by rw [hy_eq k]).trans (lp.sum_rpow_le_norm_rpow hp x t)

private lemma lpTwoRightShift_memℓp (x : ℓ²(ℕ, ℂ)) :
    Memℓp (fun n ↦ match n with | 0 => (0 : ℂ) | k + 1 => x k) 2 :=
  lpTwo_shift_memℓp Nat.succ_injective x _ (fun _ ↦ rfl) fun n hn ↦ by
    cases n with | zero => rfl | succ k => exact (hn ⟨k, rfl⟩).elim

/-- Unilateral right shift on `ℓ²(ℕ, ℂ)`: `(S x) 0 = 0` and `(S x) (k + 1) = x k`. -/
noncomputable def lpTwoRightShift : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ match n with | 0 => 0 | k + 1 => x k, lpTwoRightShift_memℓp x⟩
      map_add' := fun x y ↦ by
        ext n
        let sx : ℓ²(ℕ, ℂ) := ⟨fun n ↦ match n with | 0 => 0 | k + 1 => x k,
          lpTwoRightShift_memℓp x⟩
        let sy : ℓ²(ℕ, ℂ) := ⟨fun n ↦ match n with | 0 => 0 | k + 1 => y k,
          lpTwoRightShift_memℓp y⟩
        change (match n with | 0 => (0 : ℂ) | k + 1 => (x + y) k) = (sx + sy) n
        rw [lp.coeFn_add sx sy, Pi.add_apply]
        cases n with | zero => simp [sx, sy] | succ k => simp [sx, sy]
      map_smul' := fun c x ↦ by
        ext n; rw [RingHom.id_apply]
        let sx : ℓ²(ℕ, ℂ) := ⟨fun n ↦ match n with | 0 => 0 | k + 1 => x k,
          lpTwoRightShift_memℓp x⟩
        change (match n with | 0 => (0 : ℂ) | k + 1 => (c • x) k) = (c • sx) n
        rw [lp.coeFn_smul c sx, Pi.smul_apply]
        cases n with | zero => simp [sx] | succ k => simp [lp.coeFn_smul, sx] }
    1 (fun x ↦ by
      rw [one_mul]
      exact lpTwo_shift_norm_le Nat.succ_injective x _ (fun _ ↦ rfl) fun n hn ↦ by
        cases n with | zero => rfl | succ k => exact (hn ⟨k, rfl⟩).elim)

/-- Evaluation of `lpTwoRightShift`. -/
@[simp, grind =]
lemma lpTwoRightShift_apply (x : ℓ²(ℕ, ℂ)) (n : ℕ) :
    lpTwoRightShift x n = match n with | 0 => 0 | k + 1 => x k := by
  change (lpTwoRightShift.toLinearMap x) n = _
  rw [lpTwoRightShift, LinearMap.mkContinuous_coe]
  rfl

/-- Definitional characterization of `lpTwoRightShift`. -/
lemma lpTwoRightShift_def (x : ℓ²(ℕ, ℂ)) :
    (lpTwoRightShift x : ℕ → ℂ) = fun n ↦ match n with | 0 => 0 | k + 1 => x k :=
  funext (lpTwoRightShift_apply x)

/-- `lpTwoRightShift` is injective, has closed range `{x | x 0 = 0}`, and is Fredholm of index
`-1`. -/
theorem lpTwoRightShift_isFredholm :
    lpTwoRightShift.IsFredholm ∧ ContinuousLinearMap.index lpTwoRightShift = -1 := by
  have hinj : Function.Injective lpTwoRightShift := fun x y hxy ↦ by
    ext k; simpa using congrArg (fun f : ℓ²(ℕ, ℂ) ↦ f (k + 1)) hxy
  have hrange : LinearMap.range lpTwoRightShift.toLinearMap =
      LinearMap.ker (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; simp [lp.evalCLM]
    · intro hy
      have hy0 : y 0 = 0 := hy
      let x : ℓ²(ℕ, ℂ) :=
        ⟨fun k ↦ y (k + 1), by
          refine memℓp_gen' (p := 2) (C := ‖y‖ ^ 2) fun s ↦ ?_
          have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
          let t : Finset ℕ := s.image Nat.succ
          have hsum_le : ∑ k ∈ s, ‖y (k + 1)‖ ^ (2 : ENNReal).toReal ≤
              ∑ n ∈ t, ‖y n‖ ^ (2 : ENNReal).toReal := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
          calc
            ∑ k ∈ s, ‖y (k + 1)‖ ^ (2 : ENNReal).toReal
                ≤ ∑ n ∈ t, ‖y n‖ ^ (2 : ENNReal).toReal := hsum_le
            _ ≤ ‖y‖ ^ (2 : ENNReal).toReal := lp.sum_rpow_le_norm_rpow hp y t
            _ = ‖y‖ ^ 2 := by norm_num⟩
      refine ⟨x, ?_⟩
      ext n; cases n with | zero => exact hy0.symm | succ k => simp [x]
  have hclosed : IsClosed (LinearMap.range lpTwoRightShift.toLinearMap : Set ℓ²(ℕ, ℂ)) := by
    rw [hrange]; exact ContinuousLinearMap.isClosed_ker _
  have hsurj_eval : Function.Surjective (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).toLinearMap :=
    fun c ↦ ⟨lp.single 2 0 c, lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 0 c⟩
  let eCoker : (ℓ²(ℕ, ℂ) ⧸ LinearMap.range lpTwoRightShift.toLinearMap) ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEq _ _ hrange).trans
      ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).toLinearMap.quotKerEquivOfSurjective hsurj_eval)
  have : FiniteDimensional ℂ (ℓ²(ℕ, ℂ) ⧸ LinearMap.range lpTwoRightShift.toLinearMap) :=
    Module.Finite.equiv eCoker.symm
  refine ⟨ContinuousLinearMap.IsFredholm.of_injective hinj hclosed, ?_⟩
  rw [ContinuousLinearMap.index_of_injective lpTwoRightShift hinj, eCoker.finrank_eq,
    Module.finrank_self]
  norm_num

/-- Rank-`1` coordinate projection onto the `m`-th basis vector of `ℓ²(ℕ, ℂ)`. -/
@[expose]
noncomputable def lpTwoCoordProj (m : ℕ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 m).comp
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m)

/-- Definitional unfolding of `lpTwoCoordProj`. -/
lemma lpTwoCoordProj_def (m : ℕ) :
    lpTwoCoordProj m =
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 m).comp
        (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m) :=
  rfl

/-- Evaluation of `lpTwoCoordProj`. -/
@[simp, grind =]
lemma lpTwoCoordProj_apply (m : ℕ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    lpTwoCoordProj m x k = if k = m then x m else 0 := by
  simp only [lpTwoCoordProj, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    lp.single_apply, Pi.single_apply, lp.evalCLM]
  rfl

/-- `lpTwoRightShift` intertwines the coordinate projections via `P_{m + 1} ∘L S = S ∘L P_m`. -/
theorem lpTwoRightShift_intertwines_coordProj (m : ℕ) :
    lpTwoCoordProj (m + 1) ∘L lpTwoRightShift = lpTwoRightShift ∘L lpTwoCoordProj m := by
  ext x k
  cases k with
  | zero => simp
  | succ j =>
    simp only [ContinuousLinearMap.comp_apply, lpTwoCoordProj_apply, lpTwoRightShift_apply]
    by_cases hjm : j = m <;> simp [hjm]

private lemma lpTwoCoordProj_range (m : ℕ) :
    LinearMap.range (lpTwoCoordProj m).toLinearMap =
      ℂ ∙ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨x m, ?_⟩; ext k
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    exact (lpTwoCoordProj_apply m x k).symm
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨lp.single 2 m 1, ?_⟩; ext k
    change lpTwoCoordProj m (lp.single 2 m 1) k = (lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1) k
    rw [lpTwoCoordProj_apply, lp.single_apply_self]; simp [lp.single_apply, Pi.single_apply]

private lemma lpTwoCoordProj_finrank (m : ℕ) :
    Module.finrank ℂ (LinearMap.range (lpTwoCoordProj m).toLinearMap) = 1 := by
  rw [lpTwoCoordProj_range m]
  refine finrank_span_singleton fun h0 ↦ ?_
  have h1 := congrArg (fun f : ℓ²(ℕ, ℂ) ↦ f m) h0
  simp only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply, one_ne_zero] at h1

private lemma lpTwoCoordProj_isIdempotent (m : ℕ) :
    IsIdempotentElem (lpTwoCoordProj m) := by
  ext x k
  change lpTwoCoordProj m (lpTwoCoordProj m x) k = lpTwoCoordProj m x k
  simp only [lpTwoCoordProj_apply]
  split_ifs <;> simp

private lemma lpTwoCoordProj_pairwise_ortho (f : ℕ → ℕ) (hf : Function.Injective f) :
    Pairwise fun i j ↦ lpTwoCoordProj (f i) ∘L lpTwoCoordProj (f j) = 0 := by
  intro i j hij; ext x k
  simp only [ContinuousLinearMap.comp_apply, lpTwoCoordProj_apply, zero_apply]
  change (if k = f i then if f i = f j then x (f j) else 0 else 0) = (0 : ℓ²(ℕ, ℂ)) k
  rw [lp.coeFn_zero, Pi.zero_apply]
  by_cases hki : k = f i
  · subst hki; have hne : f i ≠ f j := fun h ↦ hij (hf h); simp [hne]
  · simp [hki]

/-- Positive witness: `lpTwoRightShift` satisfies the cofinite rank-`1` dimension equality
`finrank ℂ (range (lpTwoCoordProj m)) = finrank ℂ (range (lpTwoCoordProj (m + 1)))` for all
`m : ℕ`, with both ranks equal to `1`. -/
theorem lpTwoRightShift_eventually_finrank_eq :
    ∀ᶠ m in cofinite,
      Module.finrank ℂ (LinearMap.range (lpTwoCoordProj m).toLinearMap) = 1 ∧
      Module.finrank ℂ (LinearMap.range (lpTwoCoordProj (m + 1)).toLinearMap) = 1 := by
  have hP_indep := ContinuousLinearMap.iSupIndep_range_of_pairwise_comp_eq_zero
    lpTwoCoordProj_isIdempotent (lpTwoCoordProj_pairwise_ortho id Function.injective_id)
  have heq := lpTwoRightShift_isFredholm.1.eventually_finrank_range_proj_eq
    lpTwoCoordProj (fun m ↦ lpTwoCoordProj (m + 1)) lpTwoRightShift_intertwines_coordProj
    hP_indep (fun m ↦ lpTwoCoordProj_isIdempotent (m + 1))
    (lpTwoCoordProj_pairwise_ortho Nat.succ Nat.succ_injective)
  exact heq.mono fun m hm ↦ ⟨lpTwoCoordProj_finrank m, hm.symm.trans (lpTwoCoordProj_finrank m)⟩

/-- Negative witness (a): dropping `iSupIndep` allows infinitely many subspaces `E_m` to have
nonzero restricted kernel even for a Fredholm operator (here `id - P_0` on `ℓ²(ℕ, ℂ)`, which is
Fredholm of index `0`, with `E_m = span {e_0, e_{m+1}}`). -/
theorem exists_infinite_ker_domRestrict_ne_bot_of_not_iSupIndep :
    ∃ (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (E_m : ℕ → Submodule ℂ ℓ²(ℕ, ℂ)),
      T.IsFredholm ∧
      (∀ m : ℕ, LinearMap.ker ((T : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)).domRestrict (E_m m)) ≠ ⊥) ∧
      {m : ℕ | LinearMap.ker ((T : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)).domRestrict (E_m m)) ≠ ⊥}.Infinite := by
  let T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) - lpTwoCoordProj 0
  let e0 : ℓ²(ℕ, ℂ) := lp.single 2 0 1
  let E_m : ℕ → Submodule ℂ ℓ²(ℕ, ℂ) :=
    fun m ↦ Submodule.span ℂ {e0, lp.single 2 (m + 1) 1}
  have hT_fred : T.IsFredholm := by
    have hr : (-lpTwoCoordProj 0).toLinearMap.HasFiniteRange := by
      rw [LinearMap.hasFiniteRange_iff_range, ContinuousLinearMap.toLinearMap_neg,
        LinearMap.range_neg, lpTwoCoordProj_range 0]
      exact Submodule.fg_span_singleton e0
    simpa [T, sub_eq_add_neg] using
      (ContinuousLinearMap.IsFredholm.id (𝕜 := ℂ) (E := ℓ²(ℕ, ℂ))).add_hasFiniteRange hr
  have hker_ne : ∀ m : ℕ,
      LinearMap.ker ((T : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)).domRestrict (E_m m)) ≠ ⊥ := by
    intro m hbot
    have he0_mem : e0 ∈ E_m m := Submodule.subset_span (Set.mem_insert _ _)
    have he0_ker : (⟨e0, he0_mem⟩ : E_m m) ∈
        LinearMap.ker ((T : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)).domRestrict (E_m m)) := by
      change T e0 = 0
      ext k
      simp only [T, sub_apply, ContinuousLinearMap.coe_id', id_eq, lp.coeFn_sub,
        lp.coeFn_zero, Pi.zero_apply]
      change e0 k - lpTwoCoordProj 0 e0 k = 0
      rw [lpTwoCoordProj_apply]
      by_cases hk : k = 0
      · subst hk; simp [e0]
      · simp [e0, hk]
    rw [hbot, Submodule.mem_bot] at he0_ker
    have h0 := congrArg (fun v : E_m m ↦ (v : ℓ²(ℕ, ℂ)) 0) he0_ker
    simp [e0] at h0
  refine ⟨T, E_m, hT_fred, hker_ne, ?_⟩
  have huniv :
      {m : ℕ | LinearMap.ker ((T : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)).domRestrict (E_m m)) ≠ ⊥} =
        Set.univ :=
    Set.eq_univ_iff_forall.mpr hker_ne
  rw [huniv]
  exact Set.infinite_univ

private lemma lpTwoDoubleShift_memℓp (x : ℓ²(ℕ, ℂ)) :
    Memℓp (fun n ↦ if Even n then x (n / 2) else (0 : ℂ)) 2 :=
  lpTwo_shift_memℓp (σ := (2 * ·)) (fun a b hab ↦ by dsimp only at hab; omega) x _
    (fun k ↦ by simp [show Even ((2 * ·) k) from ⟨k, by dsimp only; omega⟩])
    (fun n hn ↦ by
      have hodd : ¬ Even n := by rintro ⟨k, rfl⟩; exact hn ⟨k, by dsimp only; omega⟩
      simp [hodd])

private lemma lpTwoDoubleShift_norm_le (x : ℓ²(ℕ, ℂ)) (y : ℓ²(ℕ, ℂ))
    (hy : ∀ n, y n = if Even n then x (n / 2) else 0) : ‖y‖ ≤ ‖x‖ :=
  lpTwo_shift_norm_le (σ := (2 * ·)) (fun a b hab ↦ by dsimp only at hab; omega) x y
    (fun k ↦ by
      rw [hy ((2 * ·) k)]
      simp [show Even ((2 * ·) k) from ⟨k, by dsimp only; omega⟩])
    (fun n hn ↦ by
      have hodd : ¬ Even n := by rintro ⟨k, rfl⟩; exact hn ⟨k, by dsimp only; omega⟩
      rw [hy n]; simp [hodd])

/-- Doubling shift on `ℓ²(ℕ, ℂ)`: `(D x) (2 * k) = x k` and `(D x) (2 * k + 1) = 0`. -/
noncomputable def lpTwoDoubleShift : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if Even n then x (n / 2) else 0, lpTwoDoubleShift_memℓp x⟩
      map_add' := fun x y ↦ by
        ext n
        let sx : ℓ²(ℕ, ℂ) := ⟨fun n ↦ if Even n then x (n / 2) else 0, lpTwoDoubleShift_memℓp x⟩
        let sy : ℓ²(ℕ, ℂ) := ⟨fun n ↦ if Even n then y (n / 2) else 0, lpTwoDoubleShift_memℓp y⟩
        change (if Even n then (x + y) (n / 2) else (0 : ℂ)) = (sx + sy) n
        rw [lp.coeFn_add sx sy, Pi.add_apply, lp.coeFn_add x y, Pi.add_apply]
        by_cases h : Even n <;> simp [h, sx, sy]
      map_smul' := fun c x ↦ by
        ext n; rw [RingHom.id_apply]
        let sx : ℓ²(ℕ, ℂ) := ⟨fun n ↦ if Even n then x (n / 2) else 0, lpTwoDoubleShift_memℓp x⟩
        change (if Even n then (c • x) (n / 2) else (0 : ℂ)) = (c • sx) n
        rw [lp.coeFn_smul c sx, Pi.smul_apply, lp.coeFn_smul c x, Pi.smul_apply]
        by_cases h : Even n <;> simp [h, sx] }
    1 (fun x ↦ by rw [one_mul]; exact lpTwoDoubleShift_norm_le x _ (fun _ ↦ rfl))

/-- Evaluation of `lpTwoDoubleShift`. -/
@[simp, grind =]
lemma lpTwoDoubleShift_apply (x : ℓ²(ℕ, ℂ)) (n : ℕ) :
    lpTwoDoubleShift x n = if Even n then x (n / 2) else 0 := by
  change (lpTwoDoubleShift.toLinearMap x) n = _
  rw [lpTwoDoubleShift, LinearMap.mkContinuous_coe]
  rfl

/-- Definitional characterization of `lpTwoDoubleShift`. -/
lemma lpTwoDoubleShift_def (x : ℓ²(ℕ, ℂ)) :
    (lpTwoDoubleShift x : ℕ → ℂ) = fun n ↦ if Even n then x (n / 2) else 0 :=
  funext (lpTwoDoubleShift_apply x)

/-- Negative witness (b): dropping `IsFredholm` violates cofinite `finrank` equality. For the
odd-index projections `Q m = lpTwoCoordProj (2 * m + 1)` we have
`Q m ∘L lpTwoDoubleShift = lpTwoDoubleShift ∘L 0`, so `lpTwoDoubleShift` is not Fredholm and
cofinite `finrank` equality fails for `(0, Q m)`. -/
theorem lpTwoDoubleShift_not_isFredholm_and_violates_finrank_eq :
    ¬ lpTwoDoubleShift.IsFredholm ∧
    (∀ m : ℕ, lpTwoCoordProj (2 * m + 1) ∘L lpTwoDoubleShift = lpTwoDoubleShift ∘L 0) ∧
    (∀ m : ℕ,
      Module.finrank ℂ (LinearMap.range (0 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)).toLinearMap) ≠
        Module.finrank ℂ (LinearMap.range (lpTwoCoordProj (2 * m + 1)).toLinearMap)) := by
  have hQ_inter : ∀ m : ℕ,
      lpTwoCoordProj (2 * m + 1) ∘L lpTwoDoubleShift = lpTwoDoubleShift ∘L 0 := by
    intro m; ext x k
    simp only [ContinuousLinearMap.comp_apply, lpTwoCoordProj_apply, lpTwoDoubleShift_apply,
      zero_apply]
    change (if k = 2 * m + 1 then if Even (2 * m + 1) then x ((2 * m + 1) / 2) else 0 else 0) =
      if Even k then (0 : ℓ²(ℕ, ℂ)) (k / 2) else 0
    have hodd : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
    simp [hodd]
  have hfinrank_ne : ∀ m : ℕ,
      Module.finrank ℂ (LinearMap.range (0 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)).toLinearMap) ≠
        Module.finrank ℂ (LinearMap.range (lpTwoCoordProj (2 * m + 1)).toLinearMap) := by
    intro m
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot,
      lpTwoCoordProj_finrank (2 * m + 1)]
    omega
  refine ⟨?_, hQ_inter, hfinrank_ne⟩
  intro hfred
  have hev := hfred.eventually_finrank_range_proj_eq (fun _ ↦ 0)
    (fun m ↦ lpTwoCoordProj (2 * m + 1)) hQ_inter
    (by
      rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s v hv _ i hi
      obtain ⟨y, hy⟩ := hv i hi
      simpa using hy.symm)
    (fun m ↦ lpTwoCoordProj_isIdempotent (2 * m + 1))
    (lpTwoCoordProj_pairwise_ortho (fun m ↦ 2 * m + 1) (fun a b hab ↦ by
      dsimp only at hab; omega))
  obtain ⟨m, hm⟩ := hev.exists
  exact hfinrank_ne m hm

end Witnesses
