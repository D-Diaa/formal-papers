/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.RelativeChainComplex

import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.Splitting

/-!
# Short Exact and Long Exact Sequences of a Simplicial Triple

For any nested triple `J ≤ L ≤ K` of abstract simplicial precomplexes
(`PreAbstractSimplicialComplex ι`) on a linearly ordered vertex type `ι` and any associative unital
ring `R`, this module establishes the degreewise split short exact sequence of relative ordered
chain complexes
`0 ⟶ C_*(L, J; R) ⟶ C_*(K, J; R) ⟶ C_*(K, L; R) ⟶ 0`,
extracts the induced homology morphisms `tripleα`, `tripleβ` and connecting homomorphisms `tripleδ`
of the long exact sequence of the triple `(K, L, J)`, and proves their exactness and naturality
with respect to vertex maps preserving `K`, `L`, and `J`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PreAbstractSimplicialComplex.relInclusionChainMap`,
  `PreAbstractSimplicialComplex.relQuotientChainMap`: inclusion `C_*(L, J; R) ⟶ C_*(K, J; R)`
  and quotient `C_*(K, J; R) ⟶ C_*(K, L; R)` chain maps induced by `J ≤ L ≤ K`.
- `PreAbstractSimplicialComplex.tripleShortComplex`,
  `PreAbstractSimplicialComplex.tripleShortComplexDegreewiseSplitting`: short complex of the
  simplicial triple `(K, L, J)` and its degreewise `R`-linear splitting.
- `PreAbstractSimplicialComplex.tripleα`, `PreAbstractSimplicialComplex.tripleβ`,
  `PreAbstractSimplicialComplex.tripleδ`: homology morphisms `H_k(L, J; R) →ₗ[R] H_k(K, J; R)`,
  `H_k(K, J; R) →ₗ[R] H_k(K, L; R)`, and connecting homomorphisms
  `H_{k + 1}(K, L; R) →ₗ[R] H_k(L, J; R)`.

## Main results

- `PreAbstractSimplicialComplex.shortExact_tripleShortComplex`: short exactness of
  `tripleShortComplex R K L J hJL hLK` in `ChainComplex (ModuleCat R) ℕ`.
- `PreAbstractSimplicialComplex.triple_exact_α_β`,
  `PreAbstractSimplicialComplex.triple_exact_β_δ`,
  `PreAbstractSimplicialComplex.triple_exact_δ_α`,
  `PreAbstractSimplicialComplex.surjective_tripleβ_zero`: exactness of the long exact homology
  sequence of `(K, L, J)` and surjectivity in degree `0`.
- `PreAbstractSimplicialComplex.tripleα_naturality`,
  `PreAbstractSimplicialComplex.tripleβ_naturality`,
  `PreAbstractSimplicialComplex.tripleδ_naturality`: naturality of `tripleα`, `tripleβ`, and
  `tripleδ` with respect to vertex maps preserving `K`, `L`, and `J`.

## References

- S. Eilenberg and N. E. Steenrod, *Foundations of Algebraic Topology*, Princeton University Press,
  1952, doi:10.1515/9781400877492.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0,
  Section 2.1 (Long Exact Sequence of a Triple).
- J. R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018, doi:10.1201/9780429493911,
  Sections 23 and 24.
- E. H. Spanier, *Algebraic Topology*, Springer-Verlag, New York, 1981,
  doi:10.1007/978-1-4684-9322-1.

## Tags

simplicial complex, relative homology, triple exact sequence, connecting homomorphism
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u v

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι]
variable (R : Type v) [Ring R]

/-- Inclusion chain map `C_*(L, J; R) ⟶ C_*(K, J; R)` induced by `L ≤ K`. -/
def relInclusionChainMap {K L J : PreAbstractSimplicialComplex ι} (hLK : L ≤ K) :
    relOrderedChainComplex R L J ⟶ relOrderedChainComplex R K J :=
  relOrderedChainComplexMap R _root_.id
    (fun _ hσ ↦ by rw [Finset.image_id]; exact hLK hσ)
    (fun _ hσ ↦ by rw [Finset.image_id]; exact hσ)

/-- Quotient chain map `C_*(K, J; R) ⟶ C_*(K, L; R)` induced by `J ≤ L`. -/
def relQuotientChainMap {K L J : PreAbstractSimplicialComplex ι} (hJL : J ≤ L) :
    relOrderedChainComplex R K J ⟶ relOrderedChainComplex R K L :=
  relOrderedChainComplexMap R _root_.id
    (fun _ hσ ↦ by rw [Finset.image_id]; exact hσ)
    (fun _ hσ ↦ by rw [Finset.image_id]; exact hJL hσ)

variable {R}

variable (R) in
/-- Degree-`k` component of `relInclusionChainMap`. -/
@[simp]
theorem relInclusionChainMap_f {K L J : PreAbstractSimplicialComplex ι}
    (hLK : L ≤ K) (k : ℕ) :
    (relInclusionChainMap (J := J) R hLK).f k =
      eqToHom (relOrderedChainComplex_X R L J k) ≫
        ModuleCat.ofHom (relChainMap R L J K J _root_.id k) ≫
          eqToHom (relOrderedChainComplex_X R K J k).symm := by
  rw [relInclusionChainMap, relOrderedChainComplexMap_f]

variable (R) in
/-- Degree-`k` component of `relQuotientChainMap`. -/
@[simp]
theorem relQuotientChainMap_f {K L J : PreAbstractSimplicialComplex ι}
    (hJL : J ≤ L) (k : ℕ) :
    (relQuotientChainMap (K := K) R hJL).f k =
      eqToHom (relOrderedChainComplex_X R K J k) ≫
        ModuleCat.ofHom (relChainMap R K J K L _root_.id k) ≫
          eqToHom (relOrderedChainComplex_X R K L k).symm := by
  rw [relQuotientChainMap, relOrderedChainComplexMap_f]

private lemma relChainMap_id_single {L₁ J₁ L₂ J₂ : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L₁ J₁ k) (σ' : RelSimplex L₂ J₂ k) (h : σ.1 = σ'.1) (a : R) :
    relChainMap R L₁ J₁ L₂ J₂ _root_.id k (single σ a) = single σ' a := by
  rw [← mul_one a, ← smul_eq_mul, ← smul_single, map_smul, relChainMap_single, one_smul]
  have heq : _root_.id ∘ ⇑σ.vertexEmbedding = ⇑σ'.vertexEmbedding := by
    rw [Function.id_comp, σ'.vertexEmbedding_def]
    exact Finset.orderEmbOfFin_unique σ'.2.2 (fun i ↦ h ▸ σ.vertexEmbedding_mem i)
      σ.strictMono_vertexEmbedding
  rw [heq, tupleRelChain_vertexEmbedding, smul_single, smul_eq_mul, mul_one]

private lemma relQuotientChainMap_single_of_mem {K L J : PreAbstractSimplicialComplex ι}
    (_hJL : J ≤ L) (k : ℕ) (σ : RelSimplex K J k) (h : σ.1 ∈ L) (a : R) :
    relChainMap R K J K L _root_.id k (single σ a) = 0 := by
  rw [← mul_one a, ← smul_eq_mul, ← smul_single, map_smul, relChainMap_single,
    tupleRelChain_eq_zero_of_image_mem K L (by simpa using h), one_smul, smul_zero]

private lemma relChainHom_comp {L₁ J₁ L₂ J₂ L₃ J₃ : PreAbstractSimplicialComplex ι} {k : ℕ}
    (f : RelOrderedChain L₁ J₁ R k →ₗ[R] RelOrderedChain L₂ J₂ R k)
    (g : RelOrderedChain L₂ J₂ R k →ₗ[R] RelOrderedChain L₃ J₃ R k) :
    (eqToHom (relOrderedChainComplex_X R L₁ J₁ k) ≫ ModuleCat.ofHom f ≫
        eqToHom (relOrderedChainComplex_X R L₂ J₂ k).symm) ≫
      (eqToHom (relOrderedChainComplex_X R L₂ J₂ k) ≫ ModuleCat.ofHom g ≫
        eqToHom (relOrderedChainComplex_X R L₃ J₃ k).symm) =
      eqToHom (relOrderedChainComplex_X R L₁ J₁ k) ≫ ModuleCat.ofHom (g ∘ₗ f) ≫
        eqToHom (relOrderedChainComplex_X R L₃ J₃ k).symm := by
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (ModuleCat.ofHom f), ← ModuleCat.ofHom_comp]

variable (R) in
/-- The short complex `C_*(L, J; R) ⟶ C_*(K, J; R) ⟶ C_*(K, L; R)` associated to a nested triple
`J ≤ L ≤ K` of pre-abstract simplicial complexes. -/
def tripleShortComplex (K L J : PreAbstractSimplicialComplex ι)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) where
  X₁ := relOrderedChainComplex R L J
  X₂ := relOrderedChainComplex R K J
  X₃ := relOrderedChainComplex R K L
  f := relInclusionChainMap R hLK
  g := relQuotientChainMap R hJL
  zero := by
    ext k : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
      relInclusionChainMap_f, relQuotientChainMap_f, relChainHom_comp]
    have hcomp : relChainMap R K J K L _root_.id k ∘ₗ relChainMap R L J K J _root_.id k = 0 := by
      refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply]
      let σ' : RelSimplex K J k := ⟨σ.1, ⟨hLK σ.2.1.1, σ.2.1.2⟩, σ.2.2⟩
      rw [relChainMap_id_single σ σ' rfl]
      exact relQuotientChainMap_single_of_mem hJL k σ' σ.2.1.1 1
    rw [hcomp, ModuleCat.ofHom_zero, Limits.zero_comp, Limits.comp_zero]

variable (R) in
/-- First object `C_*(L, J; R)` of `tripleShortComplex`. -/
@[simp]
theorem tripleShortComplex_X₁ (K L J : PreAbstractSimplicialComplex ι)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    (tripleShortComplex R K L J hJL hLK).X₁ = relOrderedChainComplex R L J := by
  rfl

variable (R) in
/-- Middle object `C_*(K, J; R)` of `tripleShortComplex`. -/
@[simp]
theorem tripleShortComplex_X₂ (K L J : PreAbstractSimplicialComplex ι)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    (tripleShortComplex R K L J hJL hLK).X₂ = relOrderedChainComplex R K J := by
  rfl

variable (R) in
/-- Third object `C_*(K, L; R)` of `tripleShortComplex`. -/
@[simp]
theorem tripleShortComplex_X₃ (K L J : PreAbstractSimplicialComplex ι)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    (tripleShortComplex R K L J hJL hLK).X₃ = relOrderedChainComplex R K L := by
  rfl

private def relChainRetraction (K L J : PreAbstractSimplicialComplex ι) (k : ℕ) :
    RelOrderedChain K J R k →ₗ[R] RelOrderedChain L J R k := by
  classical
  exact linearCombination R fun σ ↦
    if h : σ.1 ∈ L then single ⟨σ.1, ⟨h, σ.2.1.2⟩, σ.2.2⟩ (1 : R) else 0

omit [LinearOrder ι] in
private lemma relChainRetraction_single_of_mem {K L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex K J k) (h : σ.1 ∈ L) :
    relChainRetraction (R := R) K L J k (single σ 1) =
      single ⟨σ.1, ⟨h, σ.2.1.2⟩, σ.2.2⟩ (1 : R) := by
  classical
  rw [relChainRetraction, linearCombination_single, one_smul]
  simp [h]

omit [LinearOrder ι] in
private lemma relChainRetraction_single_of_notMem {K L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex K J k) (h : σ.1 ∉ L) :
    relChainRetraction (R := R) K L J k (single σ 1) = 0 := by
  classical
  rw [relChainRetraction, linearCombination_single, one_smul]
  simp [h]

private def relChainSection (K L J : PreAbstractSimplicialComplex ι) (hJL : J ≤ L) (k : ℕ) :
    RelOrderedChain K L R k →ₗ[R] RelOrderedChain K J R k :=
  linearCombination R fun σ ↦
    single ⟨σ.1, ⟨σ.2.1.1, fun hJ ↦ σ.2.1.2 (hJL hJ)⟩, σ.2.2⟩ (1 : R)

omit [LinearOrder ι] in
private lemma relChainSection_single {K L J : PreAbstractSimplicialComplex ι} (hJL : J ≤ L)
    {k : ℕ} (σ : RelSimplex K L k) :
    relChainSection (R := R) K L J hJL k (single σ 1) =
      single ⟨σ.1, ⟨σ.2.1.1, fun hJ ↦ σ.2.1.2 (hJL hJ)⟩, σ.2.2⟩ (1 : R) := by
  rw [relChainSection, linearCombination_single, one_smul]

variable (R) in
/-- Degree-`k` `R`-linear splitting of `tripleShortComplex R K L J hJL hLK` obtained by
partitioning relative `k`-simplices of `(K, J)` into `L \ J` and `K \ L`. -/
def tripleShortComplexDegreewiseSplitting (K L J : PreAbstractSimplicialComplex ι)
    (hJL : J ≤ L) (hLK : L ≤ K) (k : ℕ) :
    ((tripleShortComplex R K L J hJL hLK).map
      (HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ) k)).Splitting where
  r := eqToHom (relOrderedChainComplex_X R K J k) ≫
    ModuleCat.ofHom (relChainRetraction (R := R) K L J k) ≫
      eqToHom (relOrderedChainComplex_X R L J k).symm
  s := eqToHom (relOrderedChainComplex_X R K L k) ≫
    ModuleCat.ofHom (relChainSection (R := R) K L J hJL k) ≫
      eqToHom (relOrderedChainComplex_X R K J k).symm
  f_r := by
    dsimp only [ShortComplex.map_f, ShortComplex.map_X₁, HomologicalComplex.eval_map,
      HomologicalComplex.eval_obj, tripleShortComplex]
    rw [relInclusionChainMap_f, relChainHom_comp]
    have hfr : relChainRetraction (R := R) K L J k ∘ₗ relChainMap R L J K J _root_.id k =
        LinearMap.id := by
      refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply]
      let σ' : RelSimplex K J k := ⟨σ.1, ⟨hLK σ.2.1.1, σ.2.1.2⟩, σ.2.2⟩
      rw [relChainMap_id_single σ σ' rfl]
      exact relChainRetraction_single_of_mem σ' σ.2.1.1
    rw [hfr, ModuleCat.ofHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  s_g := by
    dsimp only [ShortComplex.map_g, ShortComplex.map_X₃, HomologicalComplex.eval_map,
      HomologicalComplex.eval_obj, tripleShortComplex]
    rw [relQuotientChainMap_f, relChainHom_comp]
    have hsg : relChainMap R K J K L _root_.id k ∘ₗ relChainSection (R := R) K L J hJL k =
        LinearMap.id := by
      refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply]
      let σ' : RelSimplex K J k := ⟨σ.1, ⟨σ.2.1.1, fun hJ ↦ σ.2.1.2 (hJL hJ)⟩, σ.2.2⟩
      rw [relChainSection_single, relChainMap_id_single σ' σ rfl]
    rw [hsg, ModuleCat.ofHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  id := by
    change (eqToHom (relOrderedChainComplex_X R K J k) ≫
        ModuleCat.ofHom (relChainRetraction (R := R) K L J k) ≫
          eqToHom (relOrderedChainComplex_X R L J k).symm) ≫
          (relInclusionChainMap R hLK).f k +
      (relQuotientChainMap R hJL).f k ≫
        (eqToHom (relOrderedChainComplex_X R K L k) ≫
          ModuleCat.ofHom (relChainSection (R := R) K L J hJL k) ≫
            eqToHom (relOrderedChainComplex_X R K J k).symm) =
      𝟙 ((relOrderedChainComplex R K J).X k)
    rw [relInclusionChainMap_f, relQuotientChainMap_f, relChainHom_comp, relChainHom_comp,
      ← Preadditive.comp_add, ← Preadditive.add_comp, ← ModuleCat.ofHom_add]
    have hid :
        relChainMap R L J K J _root_.id k ∘ₗ relChainRetraction (R := R) K L J k +
          relChainSection (R := R) K L J hJL k ∘ₗ relChainMap R K J K L _root_.id k =
          LinearMap.id := by
      refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply]
      by_cases hL : σ.1 ∈ L
      · have h1 : relChainMap R L J K J _root_.id k
            (relChainRetraction K L J k (single σ 1)) = single σ 1 := by
          let σ' : RelSimplex L J k := ⟨σ.1, ⟨hL, σ.2.1.2⟩, σ.2.2⟩
          rw [relChainRetraction_single_of_mem σ hL]
          exact relChainMap_id_single σ' σ rfl 1
        have h2 : relChainMap R K J K L _root_.id k (single σ 1) = 0 :=
          relQuotientChainMap_single_of_mem hJL k σ hL 1
        rw [h1, h2, map_zero, add_zero]
      · have h1 : relChainRetraction (R := R) K L J k (single σ 1) = 0 :=
          relChainRetraction_single_of_notMem σ hL
        let σ' : RelSimplex K L k := ⟨σ.1, ⟨σ.2.1.1, hL⟩, σ.2.2⟩
        have h2 : relChainMap R K J K L _root_.id k (single σ 1) = single σ' 1 :=
          relChainMap_id_single σ σ' rfl 1
        rw [h1, map_zero, h2, relChainSection_single, zero_add]
    rw [hid, ModuleCat.ofHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

variable (R) in
/-- The triple sequence `C_*(L, J; R) ⟶ C_*(K, J; R) ⟶ C_*(K, L; R)` is short exact in
`ChainComplex (ModuleCat.{max u v} R) ℕ` (split in every degree via
`tripleShortComplexDegreewiseSplitting`). -/
theorem shortExact_tripleShortComplex (K L J : PreAbstractSimplicialComplex ι)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    (tripleShortComplex R K L J hJL hLK).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro k
  exact (tripleShortComplexDegreewiseSplitting R K L J hJL hLK k).shortExact

variable (R) in
/-- Connecting homomorphism `H_{k + 1}(K, L; R) →ₗ[R] H_k(L, J; R)` in the long exact sequence of
the triple `(K, L, J)`. -/
def tripleδ (K L J : PreAbstractSimplicialComplex ι) (hJL : J ≤ L) (hLK : L ≤ K) (k : ℕ) :
    ((relOrderedChainComplex R K L).homology (k + 1) : Type (max u v)) →ₗ[R]
      ((relOrderedChainComplex R L J).homology k : Type (max u v)) :=
  ((shortExact_tripleShortComplex R K L J hJL hLK).δ (k + 1) k rfl).hom

variable (R) in
/-- Homology map `H_k(L, J; R) →ₗ[R] H_k(K, J; R)` induced by `(L, J) ↪ (K, J)`. -/
def tripleα (K L J : PreAbstractSimplicialComplex ι) (hJL : J ≤ L) (hLK : L ≤ K) (k : ℕ) :
    ((relOrderedChainComplex R L J).homology k : Type (max u v)) →ₗ[R]
      ((relOrderedChainComplex R K J).homology k : Type (max u v)) :=
  (HomologicalComplex.homologyMap (tripleShortComplex R K L J hJL hLK).f k).hom

variable (R) in
/-- Homology map `H_k(K, J; R) →ₗ[R] H_k(K, L; R)` induced by `(K, J) ↪ (K, L)`. -/
def tripleβ (K L J : PreAbstractSimplicialComplex ι) (hJL : J ≤ L) (hLK : L ≤ K) (k : ℕ) :
    ((relOrderedChainComplex R K J).homology k : Type (max u v)) →ₗ[R]
      ((relOrderedChainComplex R K L).homology k : Type (max u v)) :=
  (HomologicalComplex.homologyMap (tripleShortComplex R K L J hJL hLK).g k).hom

private def tripleEndo {K L J : PreAbstractSimplicialComplex ι} (hJL : J ≤ L) (hLK : L ≤ K)
    (g : ι → ι)
    (hgK : ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.image g ∈ K)
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L)
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J) :
    tripleShortComplex R K L J hJL hLK ⟶ tripleShortComplex R K L J hJL hLK where
  τ₁ := relOrderedChainComplexMap R g hgL hgJ
  τ₂ := relOrderedChainComplexMap R g hgK hgJ
  τ₃ := relOrderedChainComplexMap R g hgK hgL
  comm₁₂ := by
    change relOrderedChainComplexMap R g hgL hgJ ≫ relInclusionChainMap R hLK =
      relInclusionChainMap R hLK ≫ relOrderedChainComplexMap R g hgK hgJ
    rw [relInclusionChainMap, ← relOrderedChainComplexMap_comp, ← relOrderedChainComplexMap_comp]
    simp only [Function.comp_id, Function.id_comp]
  comm₂₃ := by
    change relOrderedChainComplexMap R g hgK hgJ ≫ relQuotientChainMap R hJL =
      relQuotientChainMap R hJL ≫ relOrderedChainComplexMap R g hgK hgL
    rw [relQuotientChainMap, ← relOrderedChainComplexMap_comp, ← relOrderedChainComplexMap_comp]
    simp only [Function.comp_id, Function.id_comp]

private lemma homologyMap_comm_hom {C₁ C₂ : ChainComplex (ModuleCat.{max u v} R) ℕ}
    {φ₁ : C₁ ⟶ C₁} {φ₂ : C₂ ⟶ C₂} {ψ : C₁ ⟶ C₂} (hcomm : φ₁ ≫ ψ = ψ ≫ φ₂) (k : ℕ) :
    (HomologicalComplex.homologyMap φ₂ k).hom ∘ₗ (HomologicalComplex.homologyMap ψ k).hom =
      (HomologicalComplex.homologyMap ψ k).hom ∘ₗ (HomologicalComplex.homologyMap φ₁ k).hom := by
  have h1 : HomologicalComplex.homologyMap (φ₁ ≫ ψ) k =
      HomologicalComplex.homologyMap (ψ ≫ φ₂) k := by
    rw [hcomm]
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h1
  have hh := congrArg ModuleCat.Hom.hom h1
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hh
  exact hh.symm

variable (R) in
/-- Exactness of the triple sequence at `H_k(K, J; R)`:
`Function.Exact (tripleα R K L J hJL hLK k) (tripleβ R K L J hJL hLK k)`. -/
theorem triple_exact_α_β (K L J : PreAbstractSimplicialComplex ι) (hJL : J ≤ L) (hLK : L ≤ K)
    (k : ℕ) :
    Function.Exact (tripleα R K L J hJL hLK k) (tripleβ R K L J hJL hLK k) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((shortExact_tripleShortComplex R K L J hJL hLK).homology_exact₂ k)

variable (R) in
/-- Exactness of the triple sequence at `H_{k + 1}(K, L; R)`:
`Function.Exact (tripleβ R K L J hJL hLK (k + 1)) (tripleδ R K L J hJL hLK k)`. -/
theorem triple_exact_β_δ (K L J : PreAbstractSimplicialComplex ι) (hJL : J ≤ L) (hLK : L ≤ K)
    (k : ℕ) :
    Function.Exact (tripleβ R K L J hJL hLK (k + 1)) (tripleδ R K L J hJL hLK k) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((shortExact_tripleShortComplex R K L J hJL hLK).homology_exact₃ (k + 1) k rfl)

variable (R) in
/-- Exactness of the triple sequence at `H_k(L, J; R)`:
`Function.Exact (tripleδ R K L J hJL hLK k) (tripleα R K L J hJL hLK k)`. -/
theorem triple_exact_δ_α (K L J : PreAbstractSimplicialComplex ι) (hJL : J ≤ L) (hLK : L ≤ K)
    (k : ℕ) :
    Function.Exact (tripleδ R K L J hJL hLK k) (tripleα R K L J hJL hLK k) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((shortExact_tripleShortComplex R K L J hJL hLK).homology_exact₁ (k + 1) k rfl)

variable (R) in
/-- Surjectivity of `tripleβ R K L J hJL hLK 0 : H_0(K, J; R) →ₗ[R] H_0(K, L; R)` at the bottom of
the non-negatively graded chain complex. -/
theorem surjective_tripleβ_zero (K L J : PreAbstractSimplicialComplex ι) (hJL : J ≤ L)
    (hLK : L ≤ K) :
    Function.Surjective (tripleβ R K L J hJL hLK 0) := by
  have hepi_g : Epi (tripleShortComplex R K L J hJL hLK).g :=
    (shortExact_tripleShortComplex R K L J hJL hLK).epi_g
  have hepi : Epi (HomologicalComplex.homologyMap
      (tripleShortComplex R K L J hJL hLK).g 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
      (tripleShortComplex R K L J hJL hLK).g 0 fun j hj ↦ by
        simp [ComplexShape.down_Rel] at hj
  exact (ModuleCat.epi_iff_surjective _).1 hepi

variable (R) in
/-- Naturality of `tripleα` with respect to any vertex map preserving `K`, `L`, and `J`. -/
theorem tripleα_naturality {K L J : PreAbstractSimplicialComplex ι} (hJL : J ≤ L) (hLK : L ≤ K)
    (g : ι → ι)
    (hgK : ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.image g ∈ K)
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L)
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J) (k : ℕ) :
    relHomologyMap R g hgK hgJ k ∘ₗ tripleα R K L J hJL hLK k =
      tripleα R K L J hJL hLK k ∘ₗ relHomologyMap R g hgL hgJ k := by
  let φ := tripleEndo (R := R) hJL hLK g hgK hgL hgJ
  rw [relHomologyMap_def, relHomologyMap_def, tripleα]
  exact homologyMap_comm_hom φ.comm₁₂ k

variable (R) in
/-- Naturality of `tripleβ` with respect to any vertex map preserving `K`, `L`, and `J`. -/
theorem tripleβ_naturality {K L J : PreAbstractSimplicialComplex ι} (hJL : J ≤ L) (hLK : L ≤ K)
    (g : ι → ι)
    (hgK : ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.image g ∈ K)
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L)
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J) (k : ℕ) :
    relHomologyMap R g hgK hgL k ∘ₗ tripleβ R K L J hJL hLK k =
      tripleβ R K L J hJL hLK k ∘ₗ relHomologyMap R g hgK hgJ k := by
  let φ := tripleEndo (R := R) hJL hLK g hgK hgL hgJ
  rw [relHomologyMap_def, relHomologyMap_def, tripleβ]
  exact homologyMap_comm_hom φ.comm₂₃ k

variable (R) in
/-- Naturality of the connecting homomorphism `tripleδ` with respect to any vertex map preserving
`K`, `L`, and `J`. -/
theorem tripleδ_naturality {K L J : PreAbstractSimplicialComplex ι} (hJL : J ≤ L) (hLK : L ≤ K)
    (g : ι → ι)
    (hgK : ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.image g ∈ K)
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L)
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J) (k : ℕ) :
    relHomologyMap R g hgL hgJ k ∘ₗ tripleδ R K L J hJL hLK k =
      tripleδ R K L J hJL hLK k ∘ₗ relHomologyMap R g hgK hgL (k + 1) := by
  let φ := tripleEndo (R := R) hJL hLK g hgK hgL hgJ
  have h := HomologicalComplex.HomologySequence.δ_naturality
    φ
    (shortExact_tripleShortComplex R K L J hJL hLK)
    (shortExact_tripleShortComplex R K L J hJL hLK)
    (k + 1) k rfl
  have hh := congrArg ModuleCat.Hom.hom h
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hh
  have hφ1 : φ.τ₁ = relOrderedChainComplexMap R g hgL hgJ := rfl
  have hφ3 : φ.τ₃ = relOrderedChainComplexMap R g hgK hgL := rfl
  rw [hφ1, hφ3] at hh
  rw [relHomologyMap_def, relHomologyMap_def, tripleδ]
  exact hh

end PreAbstractSimplicialComplex
