module

public import PaperLib.Analysis.NestAlgebra.Basic
public import PaperLib.Analysis.NestAlgebra.Volterra
public import PaperLib.Analysis.VonNeumannAlgebra.LogmodularFactorization
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.Real.Cardinality

/-!
# Factorization Theorems and Sharpness Counterexamples for Nest Algebras

This module develops factorization theory under standard Lean axioms for well-ordered nests on
arbitrary complete complex Hilbert spaces, hypothesis-sharpness counterexamples for separability
and chain totality, and canonical `megatheorem` pillars for Larson's nest factorization dichotomy
on separable Hilbert spaces and Pitts's nest factorization theorem in projection-finite von Neumann
algebras.

## Mathematical overview

1. **Erdos's well-ordered nest factorization**:
   Given any Hilbert basis `b : HilbertBasis I ℂ H` indexed by a well-ordered type `I`
   (`[LinearOrder I] [WellFoundedLT I]`), the coordinate subspaces
   `PaperLib.NestAlgebra.coordSubspace b S = {x : H | ∀ j ∉ S, ⟪b j, x⟫_ℂ = 0}` along strict
   initial segments `Set.Iio i` (together with `⊤`) form a complete nest
   `PaperLib.NestAlgebra.wellOrderedNest b` whose nest algebra unconditionally has exact
   factorization in `H →L[ℂ] H` via transfinite Gram–Schmidt orthogonalization
   (`PaperLib.NestAlgebra.hasFactorization_nestAlgebra_wellOrderedNest`).
   Specializing to `I = ℕ` gives an infinite separable nest with exact factorization under standard
   Lean axioms, while specializing to `I = (ℕ → Bool)` equipped with a Zermelo well-ordering gives
   an uncountable nest on a non-separable Hilbert space whose nest algebra has exact factorization,
   proving that `[SeparableSpace H]` is indispensable in Larson's theorem.
2. **Projection order equivalence & non-chain sharpness**:
   In any concrete von Neumann algebra `M : VonNeumannAlgebra H`, the $C^*$ positive-cone order
   `p ≤ q` and the algebraic range order `StarProjection.ProjLe p q` (`p * q = p`) agree on
   $*$-projections (`PaperLib.VonNeumannAlgebra.le_iff_projLe_of_isStarProjection`). On
   `H₂ = EuclideanSpace ℂ (Fin 2)`, `M = ⊤` is projection-finite, yet the commuting coordinate
   projections `p₀, p₁` (and four-element Boolean subspace lattice) fail `HasFactorization`,
   proving that chain totality is indispensable in both Larson's and Pitts's theorems.
3. **Larson's and Pitts's nest factorization theorems**:
   Canonical `megatheorem` pillars
   `PaperLib.NestAlgebra.larson_hasFactorization_nestAlgebra_iff_countable`
   (Larson 1985, Theorem 4.7; Pitts 1988; Davidson 1988, Theorem 14.16) and
   `PaperLib.VonNeumannAlgebra.pitts_hasFactorization_invProjAlg_of_isProjectionFinite` (Pitts 1988,
   Corollary 5.11; cf. Arveson 1967, Theorem 4.2.1), together with `@[megatheorem_corollary]`
   interfaces for logmodularity, projection-chain algebras, and non-factorization of the Volterra
   continuous nest on $L^2(\mathbb{R})$.

## Main definitions

* `PaperLib.NestAlgebra.coordSubspace`: closed coordinate subspace spanned by `{b i | i ∈ S}`.
* `PaperLib.NestAlgebra.wellOrderedNest`: complete nest of strict initial-segment coordinate
  subspaces associated to a well-ordered Hilbert basis.

## Main results

* `PaperLib.NestAlgebra.mem_coordSubspace_iff`,
  `PaperLib.NestAlgebra.basis_mem_coordSubspace_iff`,
  `PaperLib.NestAlgebra.coordSubspace_le_coordSubspace_iff`,
  `PaperLib.NestAlgebra.coordSubspace_injective`,
  `PaperLib.NestAlgebra.coordSubspace_empty`, `PaperLib.NestAlgebra.coordSubspace_univ`,
  `PaperLib.NestAlgebra.wellOrderedNest_def`, `PaperLib.NestAlgebra.coordSubspace_orthogonal`,
  `PaperLib.NestAlgebra.sInf_coordSubspace_image`,
  `PaperLib.NestAlgebra.sSup_coordSubspace_image`, `PaperLib.NestAlgebra.isNest_wellOrderedNest`
* `PaperLib.NestAlgebra.hasFactorization_nestAlgebra_wellOrderedNest`,
  `PaperLib.NestAlgebra.isLogmodular_nestAlgebra_wellOrderedNest`
* `PaperLib.NestAlgebra.exists_infinite_countable_nest_hasFactorization_lp_nat`,
  `PaperLib.NestAlgebra.exists_uncountable_nest_hasFactorization_nonseparable`
* `PaperLib.VonNeumannAlgebra.le_iff_projLe_of_isStarProjection`,
  `PaperLib.VonNeumannAlgebra.isProjectionFinite_top_fin2`,
  `PaperLib.VonNeumannAlgebra.not_hasFactorization_invProjAlg_fin2_pair`,
  `PaperLib.NestAlgebra.not_hasFactorization_nestAlgebra_fin2Boolean`
* `PaperLib.NestAlgebra.larson_hasFactorization_nestAlgebra_iff_countable`,
  `PaperLib.NestAlgebra.larson_isLogmodular_nestAlgebra_of_countable`,
  `PaperLib.NestAlgebra.larson_hasFactorization_invProjAlg_top_iff_countable`,
  `PaperLib.NestAlgebra.not_hasFactorization_nestAlgebra_volterraNest`
* `PaperLib.VonNeumannAlgebra.pitts_hasFactorization_invProjAlg_of_isProjectionFinite`,
  `PaperLib.VonNeumannAlgebra.pitts_hasFactorization_invProjAlg_of_isProjectionFinite_projLe`,
  `PaperLib.VonNeumannAlgebra.pitts_isLogmodular_invProjAlg_of_isProjectionFinite`

## References

* W. B. Arveson, *Analyticity in operator algebras*, *Amer. J. Math.* **89** (1967), no. 3,
  578–642, DOI `10.2307/2373237`, Theorem 4.2.1.
* J. A. Erdos, *Unitary invariants for nests*, *Pacific J. Math.* **23** (1967), no. 2, 229–256,
  DOI `10.2140/pjm.1967.23.229`.
* D. R. Larson, *Nest algebras and similarity transformations*, *Ann. of Math.* (2) **121** (1985),
  no. 2, 409–427, DOI `10.2307/1971180`, Theorem 4.7.
* K. R. Davidson, *Nest Algebras: Triangular Forms for Operator Algebras on Hilbert Space*, Pitman
  Research Notes in Mathematics **191**, Longman Scientific & Technical, 1988, ISBN `0-582-01993-1`,
  Chapter 14 (Theorem 14.16).
* D. R. Pitts, *Factorization problems for nests: Factorization methods and characterizations of
  the universal factorization property*, *J. Funct. Anal.* **79** (1988), no. 1, 57–90,
  DOI `10.1016/0022-1236(88)90030-4`, Corollary 5.11.
* K. R. Davidson, *C\*-Algebras by Example*, Fields Institute Monographs **6**, American
  Mathematical Society, 1996, ISBN `978-0-8218-0599-2`, DOI `10.1090/fim/006`.
* D. P. Blecher and C. Le Merdy, *Operator Algebras and Their Modules*, London Math. Soc.
  Monographs (N.S.) **30**, Oxford University Press, 2004, ISBN `978-0-19-852659-9`,
  DOI `10.1093/acprof:oso/9780198526599.001.0001`.
-/

public section

open Filter Topology MeasureTheory SubspaceLattice InnerProductSpace
open scoped InnerProductSpace ENNReal

/-! ### Part 1: Well-Ordered Nest Factorization and Non-Separable Sharpness -/

namespace PaperLib.NestAlgebra

open _root_.NestAlgebra

section CoordSubspacePreHilbert

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed coordinate subspace `{x : H | ∀ j ∉ S, ⟪b j, x⟫_ℂ = 0}` spanned by `{b i | i ∈ S}`
for a Hilbert basis `b : HilbertBasis I ℂ H` and an index subset `S : Set I`. -/
@[expose] def coordSubspace (b : HilbertBasis I ℂ H) (S : Set I) : ClosedSubmodule ℂ H where
  toSubmodule :=
    { carrier := {x : H | ∀ j, j ∉ S → ⟪b j, x⟫_ℂ = 0}
      zero_mem' := fun j _ ↦ inner_zero_right (b j)
      add_mem' := fun hx hy j hj ↦ by rw [inner_add_right, hx j hj, hy j hj, add_zero]
      smul_mem' := fun c x hx j hj ↦ by rw [inner_smul_right, hx j hj, mul_zero] }
  isClosed' := by
    have hEq : {x : H | ∀ j, j ∉ S → ⟪b j, x⟫_ℂ = 0} =
        ⋂ j ∈ Sᶜ, (fun x : H ↦ ⟪b j, x⟫_ℂ) ⁻¹' ({0} : Set ℂ) := by
      ext x; simp
    rw [hEq]
    exact isClosed_biInter fun j _ ↦ isClosed_singleton.preimage
      (continuous_const.inner continuous_id)

/-- Membership criterion for the coordinate subspace `coordSubspace b S`. -/
@[grind =]
lemma mem_coordSubspace_iff (b : HilbertBasis I ℂ H) {S : Set I} {x : H} :
    x ∈ coordSubspace b S ↔ ∀ j, j ∉ S → ⟪b j, x⟫_ℂ = 0 := Iff.rfl

/-- A basis vector `b i` belongs to `coordSubspace b S` if and only if `i ∈ S`. -/
@[simp, grind =]
lemma basis_mem_coordSubspace_iff (b : HilbertBasis I ℂ H) (i : I) (S : Set I) :
    b i ∈ coordSubspace b S ↔ i ∈ S := by
  refine ⟨fun h ↦ by_contra fun hi ↦ ?_, fun hi j hj ↦ b.orthonormal.2 fun hji ↦ hj (hji ▸ hi)⟩
  have h0 := h i hi
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h0
  norm_num at h0

/-- `coordSubspace b` is strictly order-preserving (`S₁ ⊆ S₂ ↔ coordSubspace b S₁ ≤ ...`). -/
@[simp, grind =]
theorem coordSubspace_le_coordSubspace_iff (b : HilbertBasis I ℂ H) {S₁ S₂ : Set I} :
    coordSubspace b S₁ ≤ coordSubspace b S₂ ↔ S₁ ⊆ S₂ := by
  refine ⟨fun h i hi ↦ (basis_mem_coordSubspace_iff b i S₂).mp
    (h ((basis_mem_coordSubspace_iff b i S₁).mpr hi)),
    fun h x hx j hj ↦ hx j fun hj1 ↦ hj (h hj1)⟩

/-- `coordSubspace b` is injective on `Set I`. -/
theorem coordSubspace_injective (b : HilbertBasis I ℂ H) :
    Function.Injective (coordSubspace b) :=
  fun _ _ h ↦ Set.Subset.antisymm
    ((coordSubspace_le_coordSubspace_iff b).mp h.le)
    ((coordSubspace_le_coordSubspace_iff b).mp h.ge)

/-- The coordinate subspace indexed by the empty set is `⊥`. -/
@[simp]
lemma coordSubspace_empty (b : HilbertBasis I ℂ H) : coordSubspace b ∅ = ⊥ := by
  refine le_antisymm (fun x hx ↦ ClosedSubmodule.mem_bot.mpr ?_) bot_le
  apply b.repr.injective
  ext j
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply]
  exact hx j (Set.notMem_empty j)

/-- The coordinate subspace indexed by `Set.univ` is `⊤`. -/
@[simp]
lemma coordSubspace_univ (b : HilbertBasis I ℂ H) : coordSubspace b Set.univ = ⊤ :=
  top_unique fun _ _ _ hj ↦ (hj (Set.mem_univ _)).elim

/-- The complete nest of strict initial-segment coordinate subspaces
`{coordSubspace b (Set.Iio i) | i : I} ∪ {⊤}` associated to a Hilbert basis indexed by a linear
order `I`. -/
@[expose] def wellOrderedNest [LinearOrder I] (b : HilbertBasis I ℂ H) :
    Set (ClosedSubmodule ℂ H) :=
  Set.range (fun i : I ↦ coordSubspace b (Set.Iio i)) ∪ {⊤}

/-- Definitional expansion of `wellOrderedNest b`. -/
lemma wellOrderedNest_def [LinearOrder I] (b : HilbertBasis I ℂ H) :
    wellOrderedNest b = Set.range (fun i : I ↦ coordSubspace b (Set.Iio i)) ∪ {⊤} := rfl

/-- Orthogonal complementation on `coordSubspace b S` corresponds to set complementation `Sᶜ`. -/
@[simp]
theorem coordSubspace_orthogonal (b : HilbertBasis I ℂ H) (S : Set I) :
    (coordSubspace b S)ᗮ = coordSubspace b Sᶜ := by
  refine le_antisymm (fun y hy j hj ↦ ?_) (fun y hy ↦ ?_)
  · exact Submodule.inner_right_of_mem_orthogonal
      ((basis_mem_coordSubspace_iff b j S).mpr (Set.notMem_compl_iff.mp hj)) hy
  · have hterm : ∀ j : I, b.repr y j • b j ∈ (coordSubspace b S)ᗮ := fun j ↦ by
      by_cases hj : j ∈ S
      · have h0 : b.repr y j = 0 := by
          rw [b.repr_apply_apply]; exact hy j (Set.notMem_compl_iff.mpr hj)
        rw [h0, zero_smul]; exact zero_mem _
      · refine (coordSubspace b S)ᗮ.smul_mem _ ((Submodule.mem_orthogonal _ _).mpr fun x hx ↦ ?_)
        rw [← inner_conj_symm, hx j hj, map_zero]
    exact (coordSubspace b S)ᗮ.isClosed.mem_of_tendsto (b.hasSum_repr y)
      (Eventually.of_forall fun F ↦ sum_mem fun j _ ↦ hterm j)

/-- `coordSubspace b` preserves arbitrary infima of families of index sets. -/
lemma sInf_coordSubspace_image (b : HilbertBasis I ℂ H) (ℱ : Set (Set I)) :
    sInf (coordSubspace b '' ℱ) = coordSubspace b (⋂₀ ℱ) := by
  refine le_antisymm (fun x hx j hj ↦ ?_) ?_
  · rw [Set.mem_sInter, not_forall] at hj
    obtain ⟨S, hjS⟩ := hj
    rw [not_imp] at hjS
    exact (ClosedSubmodule.mem_sInf.mp hx (coordSubspace b S) ⟨S, hjS.1, rfl⟩) j hjS.2
  · refine le_sInf ?_
    rintro _ ⟨S, hS, rfl⟩
    exact (coordSubspace_le_coordSubspace_iff b).mpr (Set.sInter_subset_of_mem hS)

private lemma mem_wellOrderedNest_iff_exists_isLowerSet [LinearOrder I] [WellFoundedLT I]
    (b : HilbertBasis I ℂ H) {P : ClosedSubmodule ℂ H} :
    P ∈ wellOrderedNest b ↔ ∃ S : Set I, IsLowerSet S ∧ P = coordSubspace b S := by
  constructor
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨Set.Iio i, IsLowerSet.Iio i, rfl⟩
    · exact ⟨Set.univ, isLowerSet_univ, (coordSubspace_univ b).symm⟩
  · rintro ⟨S, hS, rfl⟩
    rcases hS.eq_univ_or_Iio with rfl | ⟨i₀, rfl⟩
    · rw [coordSubspace_univ]; exact Or.inr rfl
    · exact Or.inl ⟨i₀, rfl⟩

end CoordSubspacePreHilbert

section WellOrderedNest

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `coordSubspace b` preserves arbitrary suprema of families of index sets on a complete Hilbert
space. -/
lemma sSup_coordSubspace_image (b : HilbertBasis I ℂ H) (ℱ : Set (Set I)) :
    sSup (coordSubspace b '' ℱ) = coordSubspace b (⋃₀ ℱ) := by
  apply ClosedSubmodule.orthogonal_injective
  dsimp only
  rw [← ClosedSubmodule.sInf_image_orthogonal, Set.image_image]
  have himg : (fun S : Set I ↦ (coordSubspace b S)ᗮ) '' ℱ =
      coordSubspace b '' ((fun S : Set I ↦ Sᶜ) '' ℱ) := by
    ext P; simp [coordSubspace_orthogonal]
  rw [himg, sInf_coordSubspace_image, coordSubspace_orthogonal]
  congr 1
  ext j
  simp

/-- For any well-ordered index set `I` (`[LinearOrder I] [WellFoundedLT I]`) and Hilbert basis
`b : HilbertBasis I ℂ H`, `wellOrderedNest b` is a complete nest (`SubspaceLattice.IsNest`). -/
theorem isNest_wellOrderedNest [LinearOrder I] [WellFoundedLT I] (b : HilbertBasis I ℂ H) :
    SubspaceLattice.IsNest (wellOrderedNest b) := by
  have hchain : IsChain (· ≤ ·) (wellOrderedNest b) := by
    intro P₁ hP₁ P₂ hP₂ _
    obtain ⟨S₁, hS₁, rfl⟩ := (mem_wellOrderedNest_iff_exists_isLowerSet b).mp hP₁
    obtain ⟨S₂, hS₂, rfl⟩ := (mem_wellOrderedNest_iff_exists_isLowerSet b).mp hP₂
    change coordSubspace b S₁ ≤ coordSubspace b S₂ ∨ coordSubspace b S₂ ≤ coordSubspace b S₁
    rw [coordSubspace_le_coordSubspace_iff, coordSubspace_le_coordSubspace_iff]
    by_cases hsub : S₁ ⊆ S₂
    · exact Or.inl hsub
    · right
      obtain ⟨x, hx1, hx2⟩ := Set.not_subset.mp hsub
      intro y hy2
      have hyx : y < x := lt_of_not_ge fun hxy ↦ hx2 (hS₂ hxy hy2)
      exact hS₁ hyx.le hx1
  refine ⟨SubspaceLattice.IsSubspaceLattice.of_isChain_complete (fun K hK ↦ ?_) (fun K hK ↦ ?_)
    hchain, hchain⟩
  · let ℱ : Set (Set I) := {S : Set I | IsLowerSet S ∧ coordSubspace b S ∈ K}
    have hK_eq : K = coordSubspace b '' ℱ := by
      ext P
      refine ⟨fun hPK ↦ ?_, ?_⟩
      · obtain ⟨S, hS, rfl⟩ := (mem_wellOrderedNest_iff_exists_isLowerSet b).mp (hK hPK)
        exact ⟨S, ⟨hS, hPK⟩, rfl⟩
      · rintro ⟨S, ⟨-, hPK⟩, rfl⟩; exact hPK
    rw [hK_eq, sSup_coordSubspace_image]
    exact (mem_wellOrderedNest_iff_exists_isLowerSet b).mpr
      ⟨⋃₀ ℱ, isLowerSet_sUnion fun _ hS ↦ hS.1, rfl⟩
  · let ℱ : Set (Set I) := {S : Set I | IsLowerSet S ∧ coordSubspace b S ∈ K}
    have hK_eq : K = coordSubspace b '' ℱ := by
      ext P
      refine ⟨fun hPK ↦ ?_, ?_⟩
      · obtain ⟨S, hS, rfl⟩ := (mem_wellOrderedNest_iff_exists_isLowerSet b).mp (hK hPK)
        exact ⟨S, ⟨hS, hPK⟩, rfl⟩
      · rintro ⟨S, ⟨-, hPK⟩, rfl⟩; exact hPK
    rw [hK_eq, sInf_coordSubspace_image]
    exact (mem_wellOrderedNest_iff_exists_isLowerSet b).mpr
      ⟨⋂₀ ℱ, isLowerSet_sInter fun _ hS ↦ hS.1, rfl⟩

private noncomputable def wellOrderedGSPre [LinearOrder I]
    (b : HilbertBasis I ℂ H) (g : (H →L[ℂ] H)ˣ) (i : I) : H :=
  let M_lt : ClosedSubmodule ℂ H := (coordSubspace b (Set.Iio i)).comap (↑g⁻¹ : H →L[ℂ] H)
  (g : H →L[ℂ] H) (b i) - M_lt.proj ((g : H →L[ℂ] H) (b i))

private noncomputable def wellOrderedGSVec [LinearOrder I]
    (b : HilbertBasis I ℂ H) (g : (H →L[ℂ] H)ˣ) (i : I) : H :=
  (‖wellOrderedGSPre b g i‖⁻¹ : ℂ) • wellOrderedGSPre b g i

private lemma wellOrderedGS_props [LinearOrder I]
    (b : HilbertBasis I ℂ H) (g : (H →L[ℂ] H)ˣ) :
    (∀ i : I, wellOrderedGSPre b g i ≠ 0) ∧
    (∀ i : I, wellOrderedGSVec b g i ∈ (coordSubspace b (Set.Iic i)).comap (↑g⁻¹ : H →L[ℂ] H)) ∧
    Orthonormal ℂ (wellOrderedGSVec b g) := by
  let g_val : H →L[ℂ] H := (g : H →L[ℂ] H)
  let g_inv : H →L[ℂ] H := (↑g⁻¹ : H →L[ℂ] H)
  have hinv_val : ∀ x : H, g_inv (g_val x) = x := fun x ↦ by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun g.inv_mul x
  let M_lt : I → ClosedSubmodule ℂ H := fun i ↦ (coordSubspace b (Set.Iio i)).comap g_inv
  let M_le : I → ClosedSubmodule ℂ H := fun i ↦ (coordSubspace b (Set.Iic i)).comap g_inv
  have hM_lt_le : ∀ i : I, M_lt i ≤ M_le i := fun i _ hy ↦
    (coordSubspace_le_coordSubspace_iff b).mpr Set.Iio_subset_Iic_self hy
  have hM_le_lt : ∀ {i j : I}, i < j → M_le i ≤ M_lt j := fun hij _ hy ↦
    (coordSubspace_le_coordSubspace_iff b).mpr (fun _ hk ↦ lt_of_le_of_lt hk hij) hy
  have hz_ne : ∀ i : I, wellOrderedGSPre b g i ≠ 0 := fun i h0 ↦ by
    have hmem : g_val (b i) ∈ M_lt i :=
      (sub_eq_zero.mp h0) ▸ (M_lt i).proj_apply_mem (g_val (b i))
    change g_inv (g_val (b i)) ∈ coordSubspace b (Set.Iio i) at hmem
    rw [hinv_val, basis_mem_coordSubspace_iff] at hmem
    exact lt_irrefl i hmem
  have hf_mem_le : ∀ i : I, wellOrderedGSVec b g i ∈ M_le i := fun i ↦ by
    refine (M_le i).smul_mem _ ((M_le i).sub_mem ?_ (hM_lt_le i ((M_lt i).proj_apply_mem _)))
    change g_inv (g_val (b i)) ∈ coordSubspace b (Set.Iic i)
    rw [hinv_val]; exact (basis_mem_coordSubspace_iff b i (Set.Iic i)).mpr le_rfl
  have hf_orth : ∀ i : I, wellOrderedGSVec b g i ∈ (M_lt i)ᗮ := fun i ↦
    (M_lt i)ᗮ.smul_mem _ ((M_lt i).toSubmodule.sub_starProjection_mem_orthogonal (g_val (b i)))
  have hf_norm : ∀ i : I, ‖wellOrderedGSVec b g i‖ = 1 := fun i ↦ by
    dsimp [wellOrderedGSVec]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz_ne i))]
  refine ⟨hz_ne, hf_mem_le, ?_⟩
  rw [orthonormal_iff_ite]
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, ↓reduceIte]
    exact Submodule.inner_right_of_mem_orthogonal (hM_le_lt hij (hf_mem_le i)) (hf_orth j)
  · simp [inner_self_eq_norm_sq_to_K, hf_norm i]
  · simp only [hji.ne', ↓reduceIte]
    rw [← inner_conj_symm,
      Submodule.inner_right_of_mem_orthogonal (hM_le_lt hji (hf_mem_le j)) (hf_orth i), map_zero]

private lemma wellOrderedGS_span_eq [LinearOrder I] [WellFoundedLT I]
    (b : HilbertBasis I ℂ H) (g : (H →L[ℂ] H)ˣ) :
    (∀ j : I, ((coordSubspace b (Set.Iio j)).comap (↑g⁻¹ : H →L[ℂ] H)).toSubmodule =
      (Submodule.span ℂ (wellOrderedGSVec b g '' Set.Iio j)).topologicalClosure) ∧
    ⊤ ≤ (Submodule.span ℂ (Set.range (wellOrderedGSVec b g))).topologicalClosure := by
  let g_val : H →L[ℂ] H := (g : H →L[ℂ] H)
  let g_inv : H →L[ℂ] H := (↑g⁻¹ : H →L[ℂ] H)
  have hval_inv : ∀ y : H, g_val (g_inv y) = y := fun y ↦ by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun g.mul_inv y
  obtain ⟨hz_ne, hf_mem_le, -⟩ := wellOrderedGS_props b g
  let M_lt : I → ClosedSubmodule ℂ H := fun i ↦ (coordSubspace b (Set.Iio i)).comap g_inv
  let F_lt : I → Submodule ℂ H :=
    fun j ↦ (Submodule.span ℂ (wellOrderedGSVec b g '' Set.Iio j)).topologicalClosure
  let F_le : I → Submodule ℂ H :=
    fun j ↦ (Submodule.span ℂ (wellOrderedGSVec b g '' Set.Iic j)).topologicalClosure
  have hF_le_lt : ∀ {k j : I}, k < j → F_le k ≤ F_lt j := fun hkj ↦
    Submodule.topologicalClosure_mono (Submodule.span_mono
      (Set.image_mono fun _ hm ↦ lt_of_le_of_lt hm hkj))
  have hF_lt_le_self : ∀ j : I, F_lt j ≤ F_le j := fun j ↦
    Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono Set.Iio_subset_Iic_self))
  have hstep : ∀ j : I, (M_lt j).toSubmodule = F_lt j ∧ g_val (b j) ∈ F_le j := by
    intro j
    refine WellFoundedLT.induction
      (motive := fun j ↦ (M_lt j).toSubmodule = F_lt j ∧ g_val (b j) ∈ F_le j) j ?_
    intro j ih
    have hF_le_M : F_lt j ≤ (M_lt j).toSubmodule := by
      refine Submodule.topologicalClosure_minimal _ ?_ (M_lt j).isClosed
      rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      exact (coordSubspace_le_coordSubspace_iff b).mpr (fun _ hk ↦ lt_of_le_of_lt hk hm)
        (hf_mem_le m)
    have hM_le_F : (M_lt j).toSubmodule ≤ F_lt j := fun y hy ↦ by
      have hx : g_inv y ∈ coordSubspace b (Set.Iio j) := hy
      have hterm : ∀ k : I, b.repr (g_inv y) k • g_val (b k) ∈ F_lt j := fun k ↦ by
        by_cases hkj : k < j
        · exact (F_lt j).smul_mem _ (hF_le_lt hkj (ih k hkj).2)
        · have h0 : b.repr (g_inv y) k = 0 := by rw [b.repr_apply_apply]; exact hx k hkj
          rw [h0, zero_smul]; exact zero_mem _
      have hsum_y : HasSum (fun k : I ↦ b.repr (g_inv y) k • g_val (b k)) y := by
        have h1 := g_val.hasSum (b.hasSum_repr (g_inv y))
        rw [hval_inv y] at h1
        simpa only [Function.comp_def, map_smul] using h1
      exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum_y
        (Eventually.of_forall fun F ↦ sum_mem fun k _ ↦ hterm k)
    have hM_eq_F : (M_lt j).toSubmodule = F_lt j := le_antisymm hM_le_F hF_le_M
    refine ⟨hM_eq_F, ?_⟩
    have hz_eq : wellOrderedGSPre b g j = (‖wellOrderedGSPre b g j‖ : ℂ) • wellOrderedGSVec b g j :=
      by
        change wellOrderedGSPre b g j =
          (‖wellOrderedGSPre b g j‖ : ℂ) • (‖wellOrderedGSPre b g j‖⁻¹ : ℂ) •
            wellOrderedGSPre b g j
        rw [smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne j))), one_smul]
    have hfj_mem : wellOrderedGSVec b g j ∈ F_le j :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, le_rfl, rfl⟩)
    have hproj_mem : (M_lt j).proj (g_val (b j)) ∈ F_le j := by
      have hm : (M_lt j).proj (g_val (b j)) ∈ (M_lt j).toSubmodule := (M_lt j).proj_apply_mem _
      rw [hM_eq_F] at hm; exact hF_lt_le_self j hm
    have hsplit : g_val (b j) = wellOrderedGSPre b g j + (M_lt j).proj (g_val (b j)) :=
      (sub_add_cancel _ _).symm
    rw [hsplit, hz_eq]
    exact add_mem ((F_le j).smul_mem _ hfj_mem) hproj_mem
  refine ⟨fun j ↦ (hstep j).1, fun y _ ↦ ?_⟩
  set S_top := (Submodule.span ℂ (Set.range (wellOrderedGSVec b g))).topologicalClosure
  have hF_le_top : ∀ k : I, F_le k ≤ S_top := fun k ↦
    Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_subset_range _ _))
  have hsum_y : HasSum (fun k : I ↦ b.repr (g_inv y) k • g_val (b k)) y := by
    have h1 := g_val.hasSum (b.hasSum_repr (g_inv y))
    rw [hval_inv y] at h1
    simpa only [Function.comp_def, map_smul] using h1
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum_y
    (Eventually.of_forall fun F ↦ sum_mem fun k _ ↦ S_top.smul_mem _ (hF_le_top k (hstep k).2))

private lemma exists_unitary_mul_mem_wellOrderedNest [LinearOrder I] [WellFoundedLT I]
    (b : HilbertBasis I ℂ H) (g : (H →L[ℂ] H)ˣ) :
    ∃ u ∈ unitary (H →L[ℂ] H), u * (g : H →L[ℂ] H) ∈
      CStarAlgebra.invIn (nestAlgebra (wellOrderedNest b) : Set (H →L[ℂ] H)) := by
  let g_val : H →L[ℂ] H := (g : H →L[ℂ] H)
  let g_inv : H →L[ℂ] H := (↑g⁻¹ : H →L[ℂ] H)
  have hinv_val : ∀ x : H, g_inv (g_val x) = x := fun x ↦ by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun g.inv_mul x
  obtain ⟨-, hf_mem_le, hf_orthonormal⟩ := wellOrderedGS_props b g
  obtain ⟨hM_eq_F, hf_span_top⟩ := wellOrderedGS_span_eq b g
  let bf : HilbertBasis I ℂ H := HilbertBasis.mk hf_orthonormal hf_span_top
  have hbf_apply : ∀ i : I, bf i = wellOrderedGSVec b g i := fun i ↦ by simp [bf]
  let U_iso : H ≃ₗᵢ[ℂ] H := bf.repr.trans b.repr.symm
  let u : H →L[ℂ] H := U_iso.toLinearIsometry.toContinuousLinearMap
  have hu_apply : ∀ x : H, u x = U_iso x := fun _ ↦ rfl
  have hu_star : star u = U_iso.symm.toLinearIsometry.toContinuousLinearMap := by
    ext x : 1; apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hu_apply]
    change ⟪x, U_iso y⟫_ℂ = ⟪U_iso.symm x, y⟫_ℂ
    rw [← U_iso.inner_map_map (U_iso.symm x) y, U_iso.apply_symm_apply]
  have hu_unitary : u ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff, hu_star]
    exact ⟨ContinuousLinearMap.ext fun x ↦ U_iso.symm_apply_apply x,
      ContinuousLinearMap.ext fun x ↦ U_iso.apply_symm_apply x⟩
  have hu_f : ∀ i : I, u (wellOrderedGSVec b g i) = b i := fun i ↦ by
    classical
    rw [hu_apply]; change b.repr.symm (bf.repr (wellOrderedGSVec b g i)) = b i
    rw [← hbf_apply i, bf.repr_self, b.repr_symm_single]
  have hustar_b : ∀ i : I, (star u) (b i) = wellOrderedGSVec b g i := fun i ↦ by
    rw [hu_star]; change U_iso.symm (b i) = wellOrderedGSVec b g i
    rw [← hu_f i, hu_apply]; exact U_iso.symm_apply_apply _
  refine ⟨u, hu_unitary, ?_⟩
  have hfwd : u * g_val ∈ nestAlgebra (wellOrderedNest b) := by
    rw [mem_nestAlgebra_iff]
    rintro P (⟨i, rfl⟩ | rfl) x hx
    · have hgx : g_val x ∈
          (Submodule.span ℂ (wellOrderedGSVec b g '' Set.Iio i)).topologicalClosure := by
        rw [← hM_eq_F i]; change g_inv (g_val x) ∈ coordSubspace b (Set.Iio i); rwa [hinv_val]
      have hspan : Submodule.span ℂ (wellOrderedGSVec b g '' Set.Iio i) ≤
          (coordSubspace b (Set.Iio i)).toSubmodule.comap u.toLinearMap := by
        rw [Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩
        change u (wellOrderedGSVec b g m) ∈ coordSubspace b (Set.Iio i)
        rw [hu_f m]; exact (basis_mem_coordSubspace_iff b m (Set.Iio i)).mpr hm
      exact Submodule.topologicalClosure_minimal _ hspan
        ((coordSubspace b (Set.Iio i)).isClosed.preimage u.continuous) hgx
    · trivial
  have hrev : g_inv * star u ∈ nestAlgebra (wellOrderedNest b) := by
    rw [mem_nestAlgebra_iff]
    rintro P (⟨i, rfl⟩ | rfl) x hx
    · have hterm : ∀ k : I,
          b.repr x k • (star u) (b k) ∈ (coordSubspace b (Set.Iio i)).comap g_inv := fun k ↦ by
        by_cases hki : k < i
        · rw [hustar_b k]
          exact ((coordSubspace b (Set.Iio i)).comap g_inv).smul_mem _
            ((coordSubspace_le_coordSubspace_iff b).mpr (fun _ hm ↦ lt_of_le_of_lt hm hki)
              (hf_mem_le k))
        · have h0 : b.repr x k = 0 := by rw [b.repr_apply_apply]; exact hx k hki
          rw [h0, zero_smul]; exact zero_mem _
      have hsum_u : HasSum (fun k : I ↦ b.repr x k • (star u) (b k)) ((star u) x) := by
        simpa only [Function.comp_def, map_smul] using (star u).hasSum (b.hasSum_repr x)
      exact ((coordSubspace b (Set.Iio i)).comap g_inv).isClosed.mem_of_tendsto hsum_u
        (Eventually.of_forall fun F ↦ sum_mem fun k _ ↦ hterm k)
    · trivial
  refine ⟨hfwd, g_inv * star u, hrev, ?_, ?_⟩
  · calc (u * g_val) * (g_inv * star u)
        = u * (g_val * g_inv) * star u := by simp only [mul_assoc]
      _ = u * star u := by rw [g.mul_inv, mul_one]
      _ = 1 := (Unitary.mem_iff.mp hu_unitary).2
  · calc (g_inv * star u) * (u * g_val)
        = g_inv * (star u * u) * g_val := by simp only [mul_assoc]
      _ = g_inv * g_val := by rw [(Unitary.mem_iff.mp hu_unitary).1, mul_one]
      _ = 1 := g.inv_mul

/-- **Erdos's Well-Ordered Nest Factorization Theorem**
(J. A. Erdos, *Unitary invariants for nests*, *Pacific J. Math.* **23** (1967), no. 2, 229–256,
DOI `10.2140/pjm.1967.23.229`; K. R. Davidson, *Nest Algebras*, Pitman Research Notes in
Mathematics **191**, Longman, 1988, ISBN `0-582-01993-1`, Chapter 14):
for any Hilbert basis `b : HilbertBasis I ℂ H` indexed by a well-ordered type `I`
(`[LinearOrder I] [WellFoundedLT I]`), the nest algebra `nestAlgebra (wellOrderedNest b)`
unconditionally has exact factorization in `H →L[ℂ] H`. -/
theorem hasFactorization_nestAlgebra_wellOrderedNest [LinearOrder I] [WellFoundedLT I]
    (b : HilbertBasis I ℂ H) :
    CStarAlgebra.HasFactorization (nestAlgebra (wellOrderedNest b) : Set (H →L[ℂ] H)) := by
  rw [CStarAlgebra.hasFactorization_iff_exists_unitary_mul]
  rintro _ ⟨g, rfl⟩
  obtain ⟨u, hu, hinv⟩ := exists_unitary_mul_mem_wellOrderedNest b g
  exact ⟨⟨u, hu⟩, hinv⟩

/-- Every well-ordered nest algebra `nestAlgebra (wellOrderedNest b)` is logmodular in
`H →L[ℂ] H`. -/
theorem isLogmodular_nestAlgebra_wellOrderedNest [LinearOrder I] [WellFoundedLT I]
    (b : HilbertBasis I ℂ H) :
    CStarAlgebra.IsLogmodular (nestAlgebra (wellOrderedNest b) : Set (H →L[ℂ] H)) :=
  (hasFactorization_nestAlgebra_wellOrderedNest b).isLogmodular

end WellOrderedNest

section WellOrderedWitnesses

/-- **Separable infinite-dimensional base case (under standard Lean axioms)**: on
$\ell^2(\mathbb{N}, \mathbb{C})$, there exists a countably infinite complete nest `L` whose nest
algebra unconditionally has exact factorization in $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$.
-/
theorem exists_infinite_countable_nest_hasFactorization_lp_nat :
    ∃ L : Set (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
      SubspaceLattice.IsNest L ∧ L.Infinite ∧ L.Countable ∧
      CStarAlgebra.HasFactorization
        (nestAlgebra L : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  let L := wellOrderedNest b
  have hinj : Function.Injective (fun n : ℕ ↦ coordSubspace b (Set.Iio n)) := fun m n hmn ↦ by
    have hset := coordSubspace_injective b hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd (hset.symm.subset hlt) (lt_irrefl m)
    · rfl
    · exact absurd (hset.subset hgt) (lt_irrefl n)
  refine ⟨L, isNest_wellOrderedNest b, ?_, ?_, hasFactorization_nestAlgebra_wellOrderedNest b⟩
  · exact (Set.infinite_range_iff hinj).mpr inferInstance |>.mono Set.subset_union_left
  · exact (Set.countable_range _).union (Set.countable_singleton _)

private structure WellOrderedCantor where
  val : ℕ → Bool

/-- **Non-separable sharpness witness (under standard Lean axioms)**: equipping `I = (ℕ → Bool)`
with a Zermelo well-ordering yields a complete (non-separable) Hilbert space `H` and an uncountable
complete nest `L` whose nest algebra `nestAlgebra L` nevertheless has exact factorization in
`H →L[ℂ] H`. Thus `[SeparableSpace H]` is indispensable in Larson's theorem. -/
theorem exists_uncountable_nest_hasFactorization_nonseparable :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (L : Set (ClosedSubmodule ℂ H)),
      ¬ TopologicalSpace.SeparableSpace H ∧ SubspaceLattice.IsNest L ∧ ¬ L.Countable ∧
      CStarAlgebra.HasFactorization (nestAlgebra L : Set (H →L[ℂ] H)) := by
  let I := WellOrderedCantor
  have hI_unc : ¬ Countable I := fun hcnt ↦ by
    obtain ⟨f, hf⟩ := @exists_surjective_nat I ⟨⟨fun _ ↦ false⟩⟩ hcnt
    have ⟨n, hn⟩ := hf ⟨fun k ↦ !((f k).val k)⟩
    have hdiag := congrFun (congrArg WellOrderedCantor.val hn) n
    cases h : (f n).val n <;> simp [h] at hdiag
  obtain ⟨linI, wfI⟩ := exists_wellFoundedLT I
  let _ : LinearOrder I := linI
  let _ : WellFoundedLT I := wfI
  let H := lp (fun _ : I ↦ ℂ) 2
  let b : HilbertBasis I ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  let L : Set (ClosedSubmodule ℂ H) := wellOrderedNest b
  have hnot_sep : ¬ TopologicalSpace.SeparableSpace H := fun hsep ↦ by
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
    let e : I → H := fun r ↦ lp.single 2 r (1 : ℂ)
    have hchoose : ∀ r : I, ∃ d ∈ D, dist (e r) d < 1 / 2 := fun r ↦ by
      obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty (Metric.ball (e r) (1 / 2))
        Metric.isOpen_ball ⟨e r, Metric.mem_ball_self (by norm_num)⟩
      exact ⟨d, hdD, by simpa [Metric.mem_ball, dist_comm] using hdB⟩
    choose d hdD hdd using hchoose
    have hinj_d : Function.Injective (fun r : I ↦ (⟨d r, hdD r⟩ : ↥D)) := by
      intro r s hrs
      by_contra hne
      have hdeq : d r = d s := congrArg Subtype.val hrs
      have hlt : dist (e r) (e s) < 1 := by
        calc dist (e r) (e s)
            ≤ dist (e r) (d r) + dist (d s) (e s) := hdeq ▸ dist_triangle (e r) (d r) (e s)
          _ < 1 / 2 + 1 / 2 := by rw [dist_comm (d s) (e s)]; exact add_lt_add (hdd r) (hdd s)
          _ = 1 := by norm_num
      have hge : (1 : ℝ) ≤ dist (e r) (e s) := by
        rw [dist_eq_norm]
        simpa [e, lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hne] using lp.norm_apply_le_norm (by norm_num) (e r - e s) r
      linarith
    have : Countable ↥D := hD_cnt.to_subtype
    exact hI_unc hinj_d.countable
  have hinj_L : Function.Injective (fun i : I ↦ coordSubspace b (Set.Iio i)) :=
    fun i₁ i₂ heq ↦ by
      have hset := coordSubspace_injective b heq
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hm : i₁ ∈ Set.Iio i₁ := hset.symm.subset hlt
        exact absurd hm (lt_irrefl i₁)
      · rfl
      · have hm : i₂ ∈ Set.Iio i₂ := hset.subset hgt
        exact absurd hm (lt_irrefl i₂)
  have hnot_cnt_L : ¬ L.Countable := fun hcnt_L ↦ by
    have hcnt_range : (Set.range (fun i : I ↦ coordSubspace b (Set.Iio i))).Countable :=
      hcnt_L.mono Set.subset_union_left
    have : Countable (Set.range (fun i : I ↦ coordSubspace b (Set.Iio i))) :=
      hcnt_range.to_subtype
    exact hI_unc (Set.rangeFactorization_injective.mpr hinj_L).countable
  exact ⟨H, inferInstance, inferInstance, inferInstance, L, hnot_sep,
    isNest_wellOrderedNest b, hnot_cnt_L, hasFactorization_nestAlgebra_wellOrderedNest b⟩

end WellOrderedWitnesses

end PaperLib.NestAlgebra

/-! ### Part 2: Projection Order Equivalence and Non-Chain Sharpness on `ℂ²` -/

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

section ProjectionOrderAndSharpness

/-- In any concrete von Neumann algebra `M : VonNeumannAlgebra H`, the $C^*$ positive-cone order
`p ≤ q` and the algebraic range order `StarProjection.ProjLe p q` (`p * q = p`) agree on
$*$-projections. -/
theorem le_iff_projLe_of_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ StarProjection.ProjLe p q := by
  rw [StarProjection.projLe_iff, hp.le_iff_mul_eq_left hq]

/-- **Projection-finiteness witness (under standard Lean axioms)**: the full matrix algebra
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` is projection-finite
(`StarProjection.IsProjectionFinite`). -/
theorem isProjectionFinite_top_fin2 :
    StarProjection.IsProjectionFinite (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
  let M2 : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  have he_expand : ∀ v : EuclideanSpace ℂ (Fin 2), v = v.ofLp 0 • e 0 + v.ofLp 1 • e 1 := fun v ↦ by
    ext k; fin_cases k <;> simp [e]
  have htr_comm : ∀ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ⟪e 0, (A * B) (e 0)⟫_ℂ + ⟪e 1, (A * B) (e 1)⟫_ℂ =
        ⟪e 0, (B * A) (e 0)⟫_ℂ + ⟪e 1, (B * A) (e 1)⟫_ℂ := fun A B ↦ by
    have hcomp : ∀ (X Y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (i : Fin 2),
        ⟪e i, (X * Y) (e i)⟫_ℂ =
          ⟪e i, X (e 0)⟫_ℂ * ⟪e 0, Y (e i)⟫_ℂ + ⟪e i, X (e 1)⟫_ℂ * ⟪e 1, Y (e i)⟫_ℂ :=
      fun X Y i ↦ by
        rw [mul_apply_eq_comp]
        conv_lhs => rw [he_expand (Y (e i))]
        simp only [map_add, map_smul, inner_add_right, inner_smul_right]
        have hcoord : ∀ j : Fin 2, (Y (e i)).ofLp j = ⟪e j, Y (e i)⟫_ℂ := fun j ↦ by
          dsimp only [e]; rw [EuclideanSpace.inner_single_left]; simp
        rw [hcoord 0, hcoord 1]; ring
    rw [hcomp A B 0, hcomp A B 1, hcomp B A 0, hcomp B A 1]; ring
  refine ⟨.one M2, fun q hq _ ⟨v, hv1, hv2⟩ ↦ ?_⟩
  let r : M2 := 1 - q
  have hr_proj : IsStarProjection r :=
    hq.sub_of_mul_eq_left (.one M2) (mul_one q)
  have htr_r : ⟪e 0, (star r.1 * r.1) (e 0)⟫_ℂ + ⟪e 1, (star r.1 * r.1) (e 1)⟫_ℂ = 0 := by
    have hsr : star r.1 * r.1 = 1 - q.1 := by
      exact congrArg Subtype.val
        (by rw [hr_proj.isSelfAdjoint.star_eq, hr_proj.isIdempotentElem.eq] : star r * r = 1 - q)
    have hv1' : star v.1 * v.1 = 1 := congrArg Subtype.val hv1
    have hv2' : v.1 * star v.1 = q.1 := congrArg Subtype.val hv2
    rw [hsr, ← hv1', ← hv2']
    simp only [sub_apply, inner_sub_right]
    linear_combination htr_comm (star v.1) v.1
  have hsum_norm : ‖r.1 (e 0)‖ ^ 2 + ‖r.1 (e 1)‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re htr_r
    simp only [Complex.add_re, Complex.zero_re, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at hre
    have h0 : (⟪r.1 (e 0), r.1 (e 0)⟫_ℂ).re = ‖r.1 (e 0)‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (r.1 (e 0))
    have h1 : (⟪r.1 (e 1), r.1 (e 1)⟫_ℂ).re = ‖r.1 (e 1)‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (r.1 (e 1))
    linarith
  have hr0_0 : r.1 (e 0) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖r.1 (e 0)‖, sq_nonneg ‖r.1 (e 1)‖]
  have hr0_1 : r.1 (e 1) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖r.1 (e 0)‖, sq_nonneg ‖r.1 (e 1)‖]
  have hr_zero : r = 0 := by
    apply Subtype.ext; ext v
    rw [he_expand v, map_add, map_smul, map_smul, hr0_0, hr0_1]
    simp
  exact (sub_eq_zero.mp hr_zero).symm

private lemma fin2_pair_proj_props :
    let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
    let p₀ : M := ⟨diagTwoStarAlgHom ![1, 0], mem_top⟩
    let p₁ : M := ⟨diagTwoStarAlgHom ![0, 1], mem_top⟩
    IsStarProjection p₀ ∧ IsStarProjection p₁ ∧ p₀ * p₁ = 0 ∧ p₁ * p₀ = 0 ∧
      p₀ + p₁ = 1 ∧ ¬ IsChain (· ≤ ·) ({p₀, p₁} : Set M) := by
  intro M p₀ p₁
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have hp₀_proj : IsStarProjection p₀ := by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change diagTwoStarAlgHom ![1, 0] * diagTwoStarAlgHom ![1, 0] = diagTwoStarAlgHom ![1, 0]
      rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp
    · change star (diagTwoStarAlgHom ![1, 0]) = diagTwoStarAlgHom ![1, 0]
      rw [← map_star]; congr 1; ext i; fin_cases i <;> simp
  have hp₁_proj : IsStarProjection p₁ := by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change diagTwoStarAlgHom ![0, 1] * diagTwoStarAlgHom ![0, 1] = diagTwoStarAlgHom ![0, 1]
      rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp
    · change star (diagTwoStarAlgHom ![0, 1]) = diagTwoStarAlgHom ![0, 1]
      rw [← map_star]; congr 1; ext i; fin_cases i <;> simp
  have hp₀p₁ : p₀ * p₁ = 0 := Subtype.ext <| by
    change diagTwoStarAlgHom ![1, 0] * diagTwoStarAlgHom ![0, 1] = 0
    rw [← map_mul, show (![1, 0] : Fin 2 → ℂ) * ![0, 1] = 0 by ext i; fin_cases i <;> simp,
      map_zero]
  have hp₁p₀ : p₁ * p₀ = 0 := Subtype.ext <| by
    change diagTwoStarAlgHom ![0, 1] * diagTwoStarAlgHom ![1, 0] = 0
    rw [← map_mul, show (![0, 1] : Fin 2 → ℂ) * ![1, 0] = 0 by ext i; fin_cases i <;> simp,
      map_zero]
  have hp₀_add_p₁ : p₀ + p₁ = 1 := Subtype.ext <| by
    change diagTwoStarAlgHom ![1, 0] + diagTwoStarAlgHom ![0, 1] = 1
    rw [← map_add, show (![1, 0] : Fin 2 → ℂ) + ![0, 1] = 1 by ext i; fin_cases i <;> simp,
      map_one]
  have hp₀_ne : p₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun T : M ↦ T.1 e₀ 0) h
    simp [p₀, e₀, diagTwoStarAlgHom_apply] at h0
  have hp₁_ne : p₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun T : M ↦ T.1 e₁ 1) h
    simp [p₁, e₁, diagTwoStarAlgHom_apply] at h0
  have hnot_chain : ¬ IsChain (· ≤ ·) ({p₀, p₁} : Set M) := fun hch ↦ by
    have hne01 : p₀ ≠ p₁ := fun heq ↦ hp₀_ne <| by
      calc p₀ = p₀ * p₀ := hp₀_proj.isIdempotentElem.eq.symm
        _ = p₀ * p₁ := by rw [heq]
        _ = 0 := hp₀p₁
    rcases hch (by simp) (by simp) hne01 with hle | hle
    · exact hp₀_ne (((hp₀_proj.le_iff_mul_eq_left hp₁_proj).mp hle).symm.trans hp₀p₁)
    · exact hp₁_ne (((hp₁_proj.le_iff_mul_eq_left hp₀_proj).mp hle).symm.trans hp₁p₀)
  exact ⟨hp₀_proj, hp₁_proj, hp₀p₁, hp₁p₀, hp₀_add_p₁, hnot_chain⟩

/-- **Non-chain sharpness counterexample for Pitts's theorem (under standard Lean axioms)**: on the
projection-finite von Neumann algebra `M = ⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`, the
commuting pair of coordinate $*$-projections `{p₀, p₁}` is countable, yet fails chain totality and
its invariant projection algebra `M.invProjAlg E` fails `CStarAlgebra.HasFactorization`. -/
theorem not_hasFactorization_invProjAlg_fin2_pair :
    let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
    let p₀ : M := ⟨diagTwoStarAlgHom ![1, 0], mem_top⟩
    let p₁ : M := ⟨diagTwoStarAlgHom ![0, 1], mem_top⟩
    let E : Set M := {p₀, p₁}
    StarProjection.IsProjectionFinite M ∧ E.Countable ∧ (∀ p ∈ E, IsStarProjection p) ∧
      Commute p₀ p₁ ∧ ¬ IsChain (· ≤ ·) E ∧
      ¬ CStarAlgebra.HasFactorization (M.invProjAlg E : Set M) := by
  intro M p₀ p₁ E
  obtain ⟨hp₀_proj, hp₁_proj, hp₀p₁, hp₁p₀, hp₀_add_p₁, hnot_chain⟩ := fin2_pair_proj_props
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  refine ⟨isProjectionFinite_top_fin2, (Set.finite_singleton p₁).insert p₀ |>.countable,
    by rintro p (rfl | rfl); exacts [hp₀_proj, hp₁_proj], hp₀p₁.trans hp₁p₀.symm, hnot_chain, ?_⟩
  intro hfac
  let v : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have hv_inner : ⟪v, v⟫_ℂ = 2 := by
    dsimp only [v]
    rw [inner_add_left, inner_add_right, inner_add_right, he00, he01, he10, he11]
    norm_num
  let q_op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (2⁻¹ : ℂ) • rankOne ℂ v v
  let q : M := ⟨q_op, mem_top⟩
  have hq_sq : q * q = q := Subtype.ext <| by
    ext w : 1
    change (2⁻¹ : ℂ) • rankOne ℂ v v (((2⁻¹ : ℂ) • rankOne ℂ v v) w) =
      ((2⁻¹ : ℂ) • rankOne ℂ v v) w
    rw [smul_apply, map_smul, rankOne_apply, rankOne_apply, inner_smul_right, hv_inner]
    module
  have hq_sa : star q = q := Subtype.ext <| by
    ext x : 1; apply ext_inner_right ℂ; intro y
    dsimp [q, q_op]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      smul_apply, smul_apply, rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_left, RCLike.conj_inv, RCLike.conj_ofNat, inner_conj_symm]
    ring
  let g : M := 1 + q
  let g_inv : M := 1 - (2⁻¹ : ℂ) • q
  have hgg_inv : g * g_inv = 1 := by
    dsimp [g, g_inv]
    rw [add_mul, one_mul, mul_sub, mul_one, mul_smul_comm, hq_sq]
    module
  have hg_inv_g : g_inv * g = 1 := by
    dsimp [g, g_inv]
    rw [sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, hq_sq]
    module
  let ug : Mˣ := ⟨g, g_inv, hgg_inv, hg_inv_g⟩
  have hx_strict : IsStrictlyPositive (star g * g) :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr ⟨g, ug.isUnit, rfl⟩
  obtain ⟨a, ha_inv, ha_eq⟩ := hfac (star g * g) hx_strict
  have ha_mem : a ∈ M.invProjAlg E := ha_inv.1
  have hap₀ : p₁ * a * p₀ = 0 := by
    have h1 : 1 - p₀ = p₁ := (eq_sub_iff_add_eq'.mpr hp₀_add_p₁).symm
    simpa [h1] using ha_mem p₀ (by simp [E]) hp₀_proj
  have hap₁ : p₀ * a * p₁ = 0 := by
    have h1 : 1 - p₁ = p₀ := (eq_sub_iff_add_eq.mpr hp₀_add_p₁).symm
    simpa [h1] using ha_mem p₁ (by simp [E]) hp₁_proj
  have ha_off : p₁ * (star a * a) * p₀ = 0 := by
    have hsp₁ : p₁ * star a * p₀ = 0 := by
      have hs := congrArg star hap₁
      rw [star_mul, star_mul, show star p₀ = p₀ from hp₀_proj.isSelfAdjoint.star_eq,
        show star p₁ = p₁ from hp₁_proj.isSelfAdjoint.star_eq, star_zero, ← mul_assoc] at hs
      exact hs
    calc p₁ * (star a * a) * p₀
        = p₁ * (star a * ((p₀ + p₁) * a)) * p₀ := by rw [hp₀_add_p₁, one_mul]
      _ = (p₁ * star a * p₀) * (a * p₀) + (p₁ * star a) * (p₁ * a * p₀) := by noncomm_ring
      _ = 0 := by rw [hsp₁, hap₀, zero_mul, mul_zero, add_zero]
  rw [ha_eq] at ha_off
  have hsg_g : star g * g = 1 + (3 : ℂ) • q := by
    dsimp [g]
    rw [star_add, star_one, hq_sa]
    calc (1 + q) * (1 + q) = 1 + q + q + q * q := by noncomm_ring
      _ = 1 + q + q + q := by rw [hq_sq]
      _ = 1 + (3 : ℂ) • q := by module
  rw [hsg_g] at ha_off
  have hp₀_e₀ : p₀.1 e₀ = e₀ := by ext i; fin_cases i <;> simp [p₀, e₀, diagTwoStarAlgHom_apply]
  have hp₁_e₀ : p₁.1 e₀ = 0 := by ext i; fin_cases i <;> simp [p₁, e₀, diagTwoStarAlgHom_apply]
  have hp₁_e₁ : p₁.1 e₁ = e₁ := by ext i; fin_cases i <;> simp [p₁, e₁, diagTwoStarAlgHom_apply]
  have hq_e₀ : q.1 e₀ = (2⁻¹ : ℂ) • (e₀ + e₁) := by
    dsimp [q, q_op, v]
    rw [smul_apply, rankOne_apply, inner_add_left, he00, he10, add_zero, one_smul]
  have heval := congrArg (fun T : M ↦ T.1 e₀ 1) ha_off
  change (p₁.1 * ((1 + (3 : ℂ) • q.1) * p₀.1)) e₀ 1 = 0 at heval
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hp₀_e₀, add_apply, one_apply_eq_self, smul_apply,
    hq_e₀, map_add, hp₁_e₀, zero_add, map_smul, map_smul, map_add, hp₁_e₀, hp₁_e₁, zero_add,
    smul_smul] at heval
  simp [e₁] at heval

end ProjectionOrderAndSharpness

end PaperLib.VonNeumannAlgebra

namespace PaperLib.NestAlgebra

open _root_.NestAlgebra

/-- **Non-chain sharpness counterexample for Larson's theorem (under standard Lean axioms)**: on the
separable Hilbert space `EuclideanSpace ℂ (Fin 2)`, the four-element Boolean coordinate lattice
`L = {⊥, fin2Axis0 ℂ, fin2Axis1 ℂ, ⊤}` is a countable subspace lattice, yet is not a nest and its
invariant-subspace algebra `nestAlgebra L` fails `CStarAlgebra.HasFactorization`. -/
theorem not_hasFactorization_nestAlgebra_fin2Boolean :
    let L : Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) :=
      {⊥, SubspaceLattice.fin2Axis0 ℂ, SubspaceLattice.fin2Axis1 ℂ, ⊤}
    SubspaceLattice.IsSubspaceLattice L ∧ L.Countable ∧ ¬ SubspaceLattice.IsNest L ∧
      ¬ CStarAlgebra.HasFactorization
        (nestAlgebra L : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  intro L
  refine ⟨SubspaceLattice.isSubspaceLattice_fin2Boolean ℂ,
    ((((Set.finite_singleton _).insert _).insert _).insert _).countable,
    SubspaceLattice.not_isNest_fin2Boolean ℂ, ?_⟩
  intro hfac
  let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
  let p₀ : M :=
    ⟨_root_.VonNeumannAlgebra.diagTwoStarAlgHom ![1, 0], _root_.VonNeumannAlgebra.mem_top⟩
  let p₁ : M :=
    ⟨_root_.VonNeumannAlgebra.diagTwoStarAlgHom ![0, 1], _root_.VonNeumannAlgebra.mem_top⟩
  let E : Set M := {p₀, p₁}
  obtain ⟨-, -, -, -, -, hnot_fac_E⟩ :=
    PaperLib.VonNeumannAlgebra.not_hasFactorization_invProjAlg_fin2_pair
  let Ψ : M ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := Subtype.val
      invFun := fun T ↦ ⟨T, _root_.VonNeumannAlgebra.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  have hL_le : (nestAlgebra L : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ⊆
      Ψ '' (M.invProjAlg E : Set M) := by
    intro T hT
    refine ⟨⟨T, _root_.VonNeumannAlgebra.mem_top⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, _root_.VonNeumannAlgebra.mem_invProjAlg_iff]
    rintro p (rfl | rfl) _
    · apply Subtype.ext; ext v i
      have hv0 : p₀.1 v ∈ SubspaceLattice.fin2Axis0 ℂ := by
        rw [SubspaceLattice.mem_fin2Axis0_iff]
        simp [p₀, _root_.VonNeumannAlgebra.diagTwoStarAlgHom_apply]
      have hTv0 : (T (p₀.1 v)) 1 = 0 :=
        SubspaceLattice.mem_fin2Axis0_iff.mp (hT _ (by simp [L]) _ hv0)
      change ((1 - p₀.1) (T (p₀.1 v))) i = 0
      fin_cases i <;> simp [p₀, _root_.VonNeumannAlgebra.diagTwoStarAlgHom_apply, hTv0]
    · apply Subtype.ext; ext v i
      have hv1 : p₁.1 v ∈ SubspaceLattice.fin2Axis1 ℂ := by
        rw [SubspaceLattice.mem_fin2Axis1_iff]
        simp [p₁, _root_.VonNeumannAlgebra.diagTwoStarAlgHom_apply]
      have hTv1 : (T (p₁.1 v)) 0 = 0 :=
        SubspaceLattice.mem_fin2Axis1_iff.mp (hT _ (by simp [L]) _ hv1)
      change ((1 - p₁.1) (T (p₁.1 v))) i = 0
      fin_cases i <;> simp [p₁, _root_.VonNeumannAlgebra.diagTwoStarAlgHom_apply, hTv1]
  have hfac_img : CStarAlgebra.HasFactorization (Ψ '' (M.invProjAlg E : Set M)) :=
    hfac.mono hL_le
  exact hnot_fac_E ((CStarAlgebra.StarAlgEquiv.hasFactorization_image_iff Ψ).mp hfac_img)

end PaperLib.NestAlgebra

/-! ### Part 3: Larson's and Pitts's Nest Factorization Megatheorems and Corollaries -/

namespace PaperLib.NestAlgebra

open _root_.NestAlgebra

/-- **Larson's Nest Factorization Dichotomy**:
- D. R. Larson, *Nest algebras and similarity transformations*, *Ann. of Math.* (2) **121** (1985),
  no. 2, 409–427, DOI `10.2307/1971180`, Theorem 4.7;
- D. R. Pitts, *Factorization problems for nests: Factorization methods and characterizations of
  the universal factorization property*, *J. Funct. Anal.* **79** (1988), no. 1, 57–90,
  DOI `10.1016/0022-1236(88)90030-4`;
- K. R. Davidson, *Nest Algebras: Triangular Forms for Operator Algebras on Hilbert Space*, Pitman
  Research Notes in Mathematics **191**, Longman Scientific & Technical, 1988, ISBN `0-582-01993-1`,
  Theorem 14.16.

On a separable complete complex Hilbert space `H`, the nest algebra `nestAlgebra L` of a nest `L`
of closed subspaces has exact factorization in `H →L[ℂ] H` if and only if `L` is countable. -/
megatheorem larson_hasFactorization_nestAlgebra_iff_countable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {L : Set (ClosedSubmodule ℂ H)}
    (hL : SubspaceLattice.IsNest L) :
    CStarAlgebra.HasFactorization (nestAlgebra L : Set (H →L[ℂ] H)) ↔ L.Countable

/-- Every countable nest on a separable complete complex Hilbert space has a logmodular nest
algebra in `H →L[ℂ] H` (corollary of Larson's Theorem 4.7). -/
@[megatheorem_corollary]
theorem larson_isLogmodular_nestAlgebra_of_countable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {L : Set (ClosedSubmodule ℂ H)}
    (hL : SubspaceLattice.IsNest L) (hcnt : L.Countable) :
    CStarAlgebra.IsLogmodular (nestAlgebra L : Set (H →L[ℂ] H)) :=
  ((larson_hasFactorization_nestAlgebra_iff_countable hL).mpr hcnt).isLogmodular

/-- Projection-chain formulation of Larson's dichotomy on `⊤ : VonNeumannAlgebra H`: for any
complete chain `E` of $*$-projections on a separable complete complex Hilbert space `H` whose range
subspaces `{K : ClosedSubmodule ℂ H | ⟨K.proj, trivial⟩ ∈ E}` form a complete sublattice of
`ClosedSubmodule ℂ H`, `(⊤ : VonNeumannAlgebra H).invProjAlg E` has exact factorization if and only
if `E` is countable. -/
@[megatheorem_corollary]
theorem larson_hasFactorization_invProjAlg_top_iff_countable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {E : Set (⊤ : VonNeumannAlgebra H)}
    (hproj : ∀ p ∈ E, IsStarProjection p)
    (hchain : IsChain (· ≤ ·) E)
    (hSup : ∀ S ⊆ {K : ClosedSubmodule ℂ H |
        (⟨K.proj, _root_.VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H)) ∈ E},
      (⟨(sSup S).proj, _root_.VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H)) ∈ E)
    (hInf : ∀ S ⊆ {K : ClosedSubmodule ℂ H |
        (⟨K.proj, _root_.VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H)) ∈ E},
      (⟨(sInf S).proj, _root_.VonNeumannAlgebra.mem_top⟩ : (⊤ : VonNeumannAlgebra H)) ∈ E) :
    CStarAlgebra.HasFactorization
        ((⊤ : VonNeumannAlgebra H).invProjAlg E : Set (⊤ : VonNeumannAlgebra H)) ↔
      E.Countable := by
  let M : VonNeumannAlgebra H := ⊤
  let toM : ClosedSubmodule ℂ H → M := fun K ↦ ⟨K.proj, _root_.VonNeumannAlgebra.mem_top⟩
  let L : Set (ClosedSubmodule ℂ H) := toM ⁻¹' E
  have htoM_inj : Function.Injective toM := fun K₁ K₂ h ↦
    ClosedSubmodule.proj_injective (congrArg Subtype.val h)
  have hL_chain : IsChain (· ≤ ·) L := fun K₁ h₁ K₂ h₂ hne ↦ by
    have hp₁ : IsStarProjection (toM K₁) := hproj _ h₁
    have hp₂ : IsStarProjection (toM K₂) := hproj _ h₂
    rcases hchain h₁ h₂ (fun heq ↦ hne (htoM_inj heq)) with hle | hle
    · have hm : K₁.proj * K₂.proj = K₁.proj :=
        congrArg Subtype.val ((hp₁.le_iff_mul_eq_left hp₂).mp hle)
      exact Or.inl (ClosedSubmodule.proj_le_iff_mul_eq_left.mpr hm)
    · have hm : K₂.proj * K₁.proj = K₂.proj :=
        congrArg Subtype.val ((hp₂.le_iff_mul_eq_left hp₁).mp hle)
      exact Or.inr (ClosedSubmodule.proj_le_iff_mul_eq_left.mpr hm)
  have hL_nest : SubspaceLattice.IsNest L :=
    ⟨SubspaceLattice.IsSubspaceLattice.of_isChain_complete hSup hInf hL_chain, hL_chain⟩
  have himg_E : toM '' L = E := by
    refine Set.Subset.antisymm (Set.image_preimage_subset toM E) fun p hpE ↦ ?_
    have hp_clm : IsStarProjection p.1 :=
      ⟨congrArg Subtype.val (hproj p hpE).isIdempotentElem.eq,
        congrArg Subtype.val (hproj p hpE).isSelfAdjoint.star_eq⟩
    let K : ClosedSubmodule ℂ H := ClosedSubmodule.ofStarProjection ⟨p.1, hp_clm⟩
    have hK_eq : toM K = p := Subtype.ext (ClosedSubmodule.proj_ofStarProjection ⟨p.1, hp_clm⟩)
    exact ⟨K, by change toM K ∈ E; rwa [hK_eq], hK_eq⟩
  let Ψ : M ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := Subtype.val
      invFun := fun T ↦ ⟨T, _root_.VonNeumannAlgebra.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  have halg_eq : Ψ '' (M.invProjAlg E : Set M) = (nestAlgebra L : Set (H →L[ℂ] H)) := by
    ext T
    rw [SetLike.mem_coe, mem_nestAlgebra_iff_proj_orthogonal_mul_proj_eq_zero]
    refine ⟨?_, fun hT ↦ ⟨⟨T, _root_.VonNeumannAlgebra.mem_top⟩, ?_, rfl⟩⟩
    · rintro ⟨a, ha, rfl⟩ K hK
      have hpK : IsStarProjection (toM K) := hproj _ hK
      have h0 := congrArg Subtype.val (ha (toM K) hK hpK)
      simpa [Ψ, toM, ClosedSubmodule.proj_orthogonal] using h0
    · rw [SetLike.mem_coe, _root_.VonNeumannAlgebra.mem_invProjAlg_iff]
      intro p hpE _
      obtain ⟨K, hKL, rfl⟩ := himg_E.symm.subset hpE
      apply Subtype.ext
      simpa [toM, ClosedSubmodule.proj_orthogonal] using hT K hKL
  rw [← CStarAlgebra.StarAlgEquiv.hasFactorization_image_iff Ψ, halg_eq,
    larson_hasFactorization_nestAlgebra_iff_countable hL_nest, ← himg_E]
  exact ⟨fun h ↦ h.image toM, Set.countable_of_injective_of_countable_image htoM_inj.injOn⟩

/-- **Volterra Continuous Nest Non-Factorization** (Larson 1985): on the separable Hilbert space
$L^2(\mathbb{R}, \mathbb{C})$, the nest algebra of the Volterra continuous nest
`SubspaceLattice.volterraNest ℂ` does **not** have exact factorization in
$\mathcal{B}(L^2(\mathbb{R}, \mathbb{C}))$. -/
@[megatheorem_corollary]
theorem not_hasFactorization_nestAlgebra_volterraNest :
    ¬ CStarAlgebra.HasFactorization
      (nestAlgebra (SubspaceLattice.volterraNest ℂ) :
        Set (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) := by
  let _ : TopologicalSpace.SeparableSpace (Lp ℂ 2 (volume : Measure ℝ)) :=
    SubspaceLattice.separableSpace_lp_two_volume ℂ
  rw [larson_hasFactorization_nestAlgebra_iff_countable SubspaceLattice.isNest_volterraNest]
  intro hcnt
  have hinj : Function.Injective (SubspaceLattice.volterraSubspace ℂ) :=
    (SubspaceLattice.volterraSubspace_strictMono (𝕜 := ℂ)).injective
  have hsub : Set.range (SubspaceLattice.volterraSubspace ℂ) ⊆ SubspaceLattice.volterraNest ℂ := by
    rintro _ ⟨t, rfl⟩
    exact SubspaceLattice.volterraSubspace_mem_volterraNest t
  have : Countable (Set.range (SubspaceLattice.volterraSubspace ℂ)) := (hcnt.mono hsub).to_subtype
  exact not_countable_iff.mpr inferInstance (Set.rangeFactorization_injective.mpr hinj).countable

end PaperLib.NestAlgebra

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

/-- **Pitts's Nest Factorization Theorem in Finite von Neumann Algebras**:
- D. R. Pitts, *Factorization problems for nests: Factorization methods and characterizations of
  the universal factorization property*, *J. Funct. Anal.* **79** (1988), no. 1, 57–90,
  DOI `10.1016/0022-1236(88)90030-4`, Corollary 5.11;
- W. B. Arveson, *Analyticity in operator algebras*, *Amer. J. Math.* **89** (1967), no. 3,
  578–642, DOI `10.2307/2373237`, Theorem 4.2.1.

For any projection-finite concrete von Neumann algebra `M : VonNeumannAlgebra H` on a separable
complete complex Hilbert space `H` and any totally ordered chain `E ⊆ M` of $*$-projections
(`IsChain (· ≤ ·) E`), the nest subalgebra `M.invProjAlg E` has exact factorization in `M`. -/
megatheorem pitts_hasFactorization_invProjAlg_of_isProjectionFinite {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : VonNeumannAlgebra H}
    (hfin : StarProjection.IsProjectionFinite M) {E : Set M}
    (hproj : ∀ p ∈ E, IsStarProjection p) (hchain : IsChain (· ≤ ·) E) :
    CStarAlgebra.HasFactorization (M.invProjAlg E : Set M)

/-- Algebraic range-order (`StarProjection.ProjLe`) formulation of Pitts's nest factorization
theorem in projection-finite von Neumann algebras. -/
@[megatheorem_corollary]
theorem pitts_hasFactorization_invProjAlg_of_isProjectionFinite_projLe {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : VonNeumannAlgebra H}
    (hfin : StarProjection.IsProjectionFinite M) {E : Set M}
    (hproj : ∀ p ∈ E, IsStarProjection p) (hchain : IsChain StarProjection.ProjLe E) :
    CStarAlgebra.HasFactorization (M.invProjAlg E : Set M) := by
  refine pitts_hasFactorization_invProjAlg_of_isProjectionFinite hfin hproj
    (fun p hp q hq hne ↦ ?_)
  change p ≤ q ∨ q ≤ p
  rw [le_iff_projLe_of_isStarProjection (hproj p hp) (hproj q hq),
    le_iff_projLe_of_isStarProjection (hproj q hq) (hproj p hp)]
  exact hchain hp hq hne

/-- Every nest subalgebra `M.invProjAlg E` of a projection-finite concrete von Neumann algebra `M`
on a separable complete complex Hilbert space `H` is logmodular in `M` (corollary of Pitts's
Corollary 5.11). -/
@[megatheorem_corollary]
theorem pitts_isLogmodular_invProjAlg_of_isProjectionFinite {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : VonNeumannAlgebra H}
    (hfin : StarProjection.IsProjectionFinite M) {E : Set M}
    (hproj : ∀ p ∈ E, IsStarProjection p) (hchain : IsChain (· ≤ ·) E) :
    CStarAlgebra.IsLogmodular (M.invProjAlg E : Set M) :=
  (pitts_hasFactorization_invProjAlg_of_isProjectionFinite hfin hproj hchain).isLogmodular

end PaperLib.VonNeumannAlgebra
