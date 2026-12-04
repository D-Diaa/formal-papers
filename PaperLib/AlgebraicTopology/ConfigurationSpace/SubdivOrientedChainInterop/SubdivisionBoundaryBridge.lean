module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Boundary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Order-Free Barycentric Subdivision on Oriented Simplicial Chains

Constructs the order-free and `[DecidableEq]`-free barycentric subdivision chain map on oriented
`ℤ`-chains, bridging `TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision`,
`TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap`, and
`AbstractSimplicialComplex.subdivisionSubcomplex` with `AbstractSimplicialComplex.orientedBoundary`
and `orientedBoundaryLinearMap`. Vertex type `ι : Type u` is universe-polymorphic with no
`[LinearOrder ι]`. Main items: `sdK`, `barycentricSubdivisionChainMap`,
`barycentricSubdivision_orientedBoundary_comm`, `orientedBoundaryLinearMap_comp_zero`,
`simplicialMapOrientedChain`, and `barycentricSubdivisionChainMap_naturality`.
-/

public section

namespace AlgebraicTopology.SubdivEdgePathDGInterop

open AbstractSimplicialComplex

universe u v w

/-! ### 1. Barycentric Subdivision Complex and Order-Free Flag Simplices -/

section SubdivisionFlags

variable {ι : Type u}

/-- Abbreviation for the barycentric subdivision of an abstract simplicial complex `K`. -/
noncomputable abbrev sdK (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex (TauCeti.SetLike.Face K) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex

/-- Definitional unfolding of `sdK`. -/
theorem sdK_def (K : AbstractSimplicialComplex ι) :
    sdK K = TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex := by rfl

private def orderingPermEmbedding {p : ℕ} {s : Finset ι} (o : SimplexOrdering s p)
    (π : Equiv.Perm (Fin (p + 1))) : Fin (p + 1) ↪ ι :=
  (π.toEmbedding.trans o.toEmbedding).trans (Function.Embedding.subtype _)

/-- The `j`-th vertex in `sdK K` of the barycentric flag of `(c, o, π)`, via `Finset.map`. -/
def sdFlagVertex (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) (j : Fin (p + 1)) :
    TauCeti.SetLike.Face K := ⟨(Finset.Iic j).map (orderingPermEmbedding o π),
  K.isRelLowerSet_faces.mem_of_le c.1.2 (fun _ hx ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx; exact (o (π k)).2)
    ⟨(o (π j) : ι), Finset.mem_map.mpr ⟨j, Finset.mem_Iic.mpr le_rfl, rfl⟩⟩⟩

/-- Definitional equation for `sdFlagVertex`. -/
theorem sdFlagVertex_def (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) (j : Fin (p + 1)) :
    (sdFlagVertex K c o π j).1 = (Finset.Iic j).map
      ((π.toEmbedding.trans o.toEmbedding).trans (Function.Embedding.subtype _)) := by rfl

/-- Characterization of vertex membership in `sdFlagVertex K c o π j`. -/
theorem mem_sdFlagVertex_iff (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) (j : Fin (p + 1)) (x : ι) :
    x ∈ (sdFlagVertex K c o π j).1 ↔ ∃ k : Fin (p + 1), k ≤ j ∧ (o (π k) : ι) = x := by
  simp [sdFlagVertex_def]

/-- Every vertex of `sdFlagVertex K c o π j` belongs to the underlying cell `c`. -/
theorem sdFlagVertex_subset_cell (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1)))
    (j : Fin (p + 1)) : (sdFlagVertex K c o π j).1 ⊆ c.1.1 := fun _ hx ↦ by
  obtain ⟨k, _, rfl⟩ := (mem_sdFlagVertex_iff K c o π j _).mp hx; exact (o (π k)).2

/-- The `j`-th face in the barycentric flag has exact cardinality `j + 1`. -/
@[simp]
theorem sdFlagVertex_card (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) (j : Fin (p + 1)) :
    (sdFlagVertex K c o π j).1.card = (j : ℕ) + 1 := by
  rw [sdFlagVertex, Finset.card_map, Fin.card_Iic]

/-- The barycentric flag is monotone under inclusion (`i ≤ j` implies `F i ⊆ F j`). -/
theorem sdFlagVertex_subset_of_le (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1)))
    {i j : Fin (p + 1)} (hij : i ≤ j) : (sdFlagVertex K c o π i).1 ⊆ (sdFlagVertex K c o π j).1 :=
  Finset.map_subset_map.mpr (Finset.Iic_subset_Iic.mpr hij)

/-- The barycentric flag map `j ↦ sdFlagVertex K c o π j` is injective. -/
theorem sdFlagVertex_injective (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) :
    Function.Injective (sdFlagVertex K c o π) := fun _ _ hij ↦ by
  have h := congrArg (fun v : TauCeti.SetLike.Face K ↦ v.1.card) hij
  rw [sdFlagVertex_card, sdFlagVertex_card] at h; exact Fin.ext (Nat.succ.inj h)

/-- The embedding `Fin (p + 1) ↪ TauCeti.SetLike.Face K` associated with a barycentric flag. -/
def sdFlagEmbedding (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) : Fin (p + 1) ↪
      TauCeti.SetLike.Face K := ⟨sdFlagVertex K c o π, sdFlagVertex_injective K c o π⟩

/-- Definitional equation for `sdFlagEmbedding`. -/
theorem sdFlagEmbedding_def (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) :
    ⇑(sdFlagEmbedding K c o π) = sdFlagVertex K c o π := by rfl

/-- Evaluating `sdFlagEmbedding K c o π` at `j` yields `sdFlagVertex K c o π j`. -/
@[simp]
theorem sdFlagEmbedding_apply (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) (j : Fin (p + 1)) :
    sdFlagEmbedding K c o π j = sdFlagVertex K c o π j := by rfl

/-- The image of `sdFlagEmbedding K c o π` forms a face of `sdK K`. -/
theorem mem_sdK_map_sdFlagEmbedding (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) :
    Finset.univ.map (sdFlagEmbedding K c o π) ∈ sdK K := by
  rw [sdK_def, TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
  refine ⟨Finset.univ_nonempty.map, fun σ hσ τ hτ ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hσ; obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hτ
  exact (le_total i j).elim (fun h ↦ Or.inl (sdFlagVertex_subset_of_le K c o π h))
    (fun h ↦ Or.inr (sdFlagVertex_subset_of_le K c o π h))

/-- The oriented `p`-simplex in `sdK K` determined by a barycentric flag. -/
noncomputable def sdFlagSimplex (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) :
    (sdK K).OrientedSimplex p :=
  OrientedSimplex.ofMap (sdK K) (sdFlagEmbedding K c o π) (mem_sdK_map_sdFlagEmbedding K c o π)

/-- Definitional equation for `sdFlagSimplex`. -/
theorem sdFlagSimplex_def (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) :
    sdFlagSimplex K c o π = OrientedSimplex.ofMap (sdK K) (sdFlagEmbedding K c o π)
      (mem_sdK_map_sdFlagEmbedding K c o π) := by rfl

/-- The underlying finite set of `sdFlagSimplex K c o π`. -/
@[simp]
theorem sdFlagSimplex_face_val (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) :
    (sdFlagSimplex K c o π).face.1.1 = Finset.univ.map (sdFlagEmbedding K c o π) := by rfl

private lemma sdFlagVertex_eq_of_mem_face (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) {π₁ π₂ : Equiv.Perm (Fin (p + 1))}
    (hface : (sdFlagSimplex K c o π₁).face = (sdFlagSimplex K c o π₂).face)
    (j : Fin (p + 1)) : sdFlagVertex K c o π₁ j = sdFlagVertex K c o π₂ j := by
  have hmem : sdFlagVertex K c o π₁ j ∈ (sdFlagSimplex K c o π₂).face.1.1 := by
    rw [← hface, sdFlagSimplex_face_val]; exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  simp only [sdFlagSimplex_face_val, Finset.mem_map, sdFlagEmbedding_apply] at hmem
  obtain ⟨j', -, hj'⟩ := hmem; have hcard := congrArg (fun v ↦ v.1.card) hj'
  rw [sdFlagVertex_card, sdFlagVertex_card] at hcard; rw [Fin.ext (Nat.succ.inj hcard)] at hj'
  exact hj'.symm

/-- Distinct permutations `π` produce barycentric flag simplices with distinct faces in `sdK K`. -/
theorem sdFlagSimplex_face_injective (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) :
    Function.Injective (fun π : Equiv.Perm (Fin (p + 1)) ↦ (sdFlagSimplex K c o π).face) := by
  intro π₁ π₂ hface; refine Equiv.Perm.ext fun j ↦ ?_
  have hmem : (o (π₁ j) : ι) ∈ (sdFlagVertex K c o π₂ j).1 := by
    rw [← sdFlagVertex_eq_of_mem_face K c o hface j]
    exact (mem_sdFlagVertex_iff K c o π₁ j _).mpr ⟨j, le_rfl, rfl⟩
  obtain ⟨k, hk, hok⟩ := (mem_sdFlagVertex_iff K c o π₂ j _).mp hmem
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact o.injective (Subtype.ext hok.symm)
  · have hmemk : (o (π₂ k) : ι) ∈ (sdFlagVertex K c o π₁ k).1 := by
      rw [sdFlagVertex_eq_of_mem_face K c o hface k]
      exact (mem_sdFlagVertex_iff K c o π₂ k _).mpr ⟨k, le_rfl, rfl⟩
    obtain ⟨r, hr, hor⟩ := (mem_sdFlagVertex_iff K c o π₁ k _).mp (hok ▸ hmemk)
    exact absurd (π₁.injective (o.injective (Subtype.ext hor)) ▸ hr) (not_le_of_gt hlt)

/-- Distinct permutations produce distinct oriented flag simplices `sdFlagSimplex`. -/
theorem sdFlagSimplex_injective (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) :
    Function.Injective (sdFlagSimplex K c o) :=
  fun _ _ h ↦ sdFlagSimplex_face_injective K c o (congrArg OrientedSimplex.face h)

/-- Permuting the ordering `o` by `f` acts on `sdFlagVertex` by left multiplication on `π`. -/
theorem sdFlagVertex_permute (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (f π : Equiv.Perm (Fin (p + 1))) (j : Fin (p + 1)) :
    sdFlagVertex K c (o.permute f) π j = sdFlagVertex K c o (f * π) j := Subtype.ext <| by
  ext x; simp only [mem_sdFlagVertex_iff, SimplexOrdering.permute_apply, Equiv.Perm.mul_apply]

/-- Permuting the ordering `o` by `f` acts on `sdFlagEmbedding` by left multiplication on `π`. -/
theorem sdFlagEmbedding_permute (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (f π : Equiv.Perm (Fin (p + 1))) :
    sdFlagEmbedding K c (o.permute f) π = sdFlagEmbedding K c o (f * π) :=
  Function.Embedding.ext fun j ↦ sdFlagVertex_permute K c o f π j

/-- Permuting the ordering `o` by `f` acts on `sdFlagSimplex` by left multiplication on `π`. -/
theorem sdFlagSimplex_permute (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (f π : Equiv.Perm (Fin (p + 1))) :
    sdFlagSimplex K c (o.permute f) π = sdFlagSimplex K c o (f * π) := by
  rw [sdFlagSimplex_def, sdFlagSimplex_def, OrientedSimplex.ofMap_eq_ofMap_iff]
  exact ⟨1, Subgroup.one_mem _, funext fun j ↦ by simp [sdFlagEmbedding_permute]⟩

end SubdivisionFlags

/-! ### 2. Oriented Subdivision Chain Map -/

section SubdivisionChainMap

variable {ι : Type u}

/-- The oriented barycentric subdivision chain of a `p`-cell `c` and ordering `o`:
the sign-weighted sum over `Equiv.Perm (Fin (p + 1))` of `sdFlagSimplex K c o π`. -/
noncomputable def orientedSubdivisionOrdering (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) : (sdK K).OrientedChain p :=
  ∑ π : Equiv.Perm (Fin (p + 1)), (Equiv.Perm.sign π : ℤ) • elementaryChain (sdFlagSimplex K c o π)

/-- Definitional equation for `orientedSubdivisionOrdering`. -/
theorem orientedSubdivisionOrdering_def (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) :
    orientedSubdivisionOrdering K c o = ∑ π : Equiv.Perm (Fin (p + 1)),
      (Equiv.Perm.sign π : ℤ) • elementaryChain (sdFlagSimplex K c o π) := by rfl

/-- Evaluating `orientedSubdivisionOrdering K c o` on `sdFlagSimplex K c o π` gives `sign π`. -/
@[simp]
theorem orientedSubdivisionOrdering_apply_sdFlagSimplex (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (π : Equiv.Perm (Fin (p + 1))) :
    orientedSubdivisionOrdering K c o (sdFlagSimplex K c o π) = (Equiv.Perm.sign π : ℤ) := by
  rw [orientedSubdivisionOrdering_def, OrientedChain.sum_apply, Finset.sum_eq_single π
    (fun _ _ hne ↦ by rw [OrientedChain.zsmul_apply, elementaryChain_apply_of_ne_face
      (fun h ↦ hne (sdFlagSimplex_face_injective K c o h.symm)), smul_zero])
    (fun h ↦ absurd (Finset.mem_univ π) h)]; simp

/-- `orientedSubdivisionOrdering K c o` vanishes outside the barycentric flag faces. -/
theorem orientedSubdivisionOrdering_apply_of_notMem_face (K : AbstractSimplicialComplex ι)
    {p : ℕ} (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p)
    {τ : (sdK K).OrientedSimplex p}
    (hτ : ∀ π : Equiv.Perm (Fin (p + 1)), τ.face ≠ (sdFlagSimplex K c o π).face) :
    orientedSubdivisionOrdering K c o τ = 0 := by
  rw [orientedSubdivisionOrdering_def, OrientedChain.sum_apply]; exact Finset.sum_eq_zero fun π _ ↦
    by rw [OrientedChain.zsmul_apply, elementaryChain_apply_of_ne_face (hτ π), smul_zero]

/-- Characterization of nonzero evaluation of `orientedSubdivisionOrdering`. -/
theorem orientedSubdivisionOrdering_apply_ne_zero_iff (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (τ : (sdK K).OrientedSimplex p) :
    orientedSubdivisionOrdering K c o τ ≠ 0 ↔
      ∃ π : Equiv.Perm (Fin (p + 1)), τ.face = (sdFlagSimplex K c o π).face := by
  refine ⟨fun hne ↦ ?_, fun ⟨π, hface⟩ ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    exact hne (orientedSubdivisionOrdering_apply_of_notMem_face K c o hnot)
  · rw [orientedSubdivisionOrdering_def, OrientedChain.sum_apply, Finset.sum_eq_single π
      (fun _ _ hne ↦ by rw [OrientedChain.zsmul_apply, elementaryChain_apply_of_ne_face
        (fun h ↦ hne (sdFlagSimplex_face_injective K c o (h.symm.trans hface))), smul_zero])
      (fun h ↦ absurd (Finset.mem_univ π) h), OrientedChain.zsmul_apply, smul_eq_mul]
    have hs : (Equiv.Perm.sign π : ℤ) ≠ 0 := Units.ne_zero _
    by_cases hτ : τ = sdFlagSimplex K c o π
    · subst hτ; simp [hs]
    · rw [elementaryChain_apply_of_isOpposite ((OrientedSimplex.isOpposite_iff _ _).mpr
        ⟨hface.symm, Ne.symm hτ⟩)]; simp [hs]

/-- The `ω`-coordinate support of `orientedSubdivisionOrdering K c o` has size `(p + 1)!`. -/
theorem card_support_orientedChainEquivFinsupp_orientedSubdivisionOrdering
    (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) (ω : (sdK K).OrientationChoice p) :
    (orientedChainEquivFinsupp ω (orientedSubdivisionOrdering K c o)).support.card =
      Nat.factorial (p + 1) := by
  have hsup : (orientedChainEquivFinsupp ω (orientedSubdivisionOrdering K c o)).support =
      Finset.univ.map ⟨fun π ↦ (sdFlagSimplex K c o π).face,
        sdFlagSimplex_face_injective K c o⟩ := by
    ext d; simp only [Finsupp.mem_support_iff, orientedChainEquivFinsupp_apply, ne_eq,
      orientedSubdivisionOrdering_apply_ne_zero_iff, Finset.mem_map, Finset.mem_univ,
      OrientationChoice.simplex_face, Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun ⟨π, h⟩ ↦ ⟨π, h.symm⟩, fun ⟨π, h⟩ ↦ ⟨π, h.symm⟩⟩
  rw [hsup, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Face-image support cardinality of `orientedSubdivisionOrdering K c o` is `(p + 1)!`. -/
theorem card_image_face_support_orientedSubdivisionOrdering [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) :
    ((orientedSubdivisionOrdering K c o).support.image OrientedSimplex.face).card =
      Nat.factorial (p + 1) := by
  have himg : (orientedSubdivisionOrdering K c o).support.image OrientedSimplex.face =
      Finset.univ.map ⟨fun π ↦ (sdFlagSimplex K c o π).face,
        sdFlagSimplex_face_injective K c o⟩ := by
    ext d; simp only [Finset.mem_image, OrientedChain.mem_support_iff,
      orientedSubdivisionOrdering_apply_ne_zero_iff, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun ⟨_, ⟨π, h⟩, hτ⟩ ↦ ⟨π, h.symm.trans hτ⟩, fun ⟨π, h⟩ ↦ ⟨_, ⟨π, rfl⟩, h⟩⟩
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The subdivision chain `orientedSubdivisionOrdering K c o` is always nonzero. -/
theorem orientedSubdivisionOrdering_ne_zero (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) :
    orientedSubdivisionOrdering K c o ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun ch : (sdK K).OrientedChain p ↦ ch (sdFlagSimplex K c o 1)) h; simp at h1

/-- Permuting the ordering `o` by `f` scales `orientedSubdivisionOrdering K c o` by `sign f`. -/
theorem orientedSubdivisionOrdering_permute (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) (f : Equiv.Perm (Fin (p + 1))) :
    orientedSubdivisionOrdering K c (o.permute f) =
      (Equiv.Perm.sign f : ℤ) • orientedSubdivisionOrdering K c o := by
  rw [orientedSubdivisionOrdering_def, orientedSubdivisionOrdering_def, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft f) _ _ fun π ↦ ?_
  change (Equiv.Perm.sign π : ℤ) • elementaryChain (sdFlagSimplex K c (o.permute f) π) =
    (Equiv.Perm.sign f : ℤ) • ((Equiv.Perm.sign (f * π) : ℤ) •
      elementaryChain (sdFlagSimplex K c o (f * π)))
  rw [sdFlagSimplex_permute, Equiv.Perm.sign_mul, smul_smul]; congr 1
  rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- Orientation-equivalent vertex orderings yield the same `orientedSubdivisionOrdering`. -/
theorem orientedSubdivisionOrdering_of_equiv (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) {o₁ o₂ : SimplexOrdering c.1.1 p} (h : o₁.Equiv o₂) :
    orientedSubdivisionOrdering K c o₁ = orientedSubdivisionOrdering K c o₂ := by
  rw [← SimplexOrdering.permute_permBetween o₁ o₂, orientedSubdivisionOrdering_permute,
    (SimplexOrdering.equiv_iff_sign_eq_one o₁ o₂).mp h]; simp

/-- Barycentric subdivision of an oriented `p`-simplex `σ`, descended along orientation. -/
noncomputable def orientedSubdivisionSimplex (K : AbstractSimplicialComplex ι) {p : ℕ}
    (σ : K.OrientedSimplex p) : (sdK K).OrientedChain p :=
  SimplexOrientation.lift (orientedSubdivisionOrdering K σ.face)
    (fun _ _ h ↦ orientedSubdivisionOrdering_of_equiv K σ.face h) σ.orient

/-- Definitional equation for `orientedSubdivisionSimplex`. -/
theorem orientedSubdivisionSimplex_def (K : AbstractSimplicialComplex ι) {p : ℕ}
    (σ : K.OrientedSimplex p) : orientedSubdivisionSimplex K σ = SimplexOrientation.lift
      (orientedSubdivisionOrdering K σ.face)
      (fun _ _ h ↦ orientedSubdivisionOrdering_of_equiv K σ.face h) σ.orient := by rfl

/-- Evaluating `orientedSubdivisionSimplex` on `OrientedSimplex.ofOrdering`. -/
@[simp]
theorem orientedSubdivisionSimplex_ofOrdering (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) :
    orientedSubdivisionSimplex K (OrientedSimplex.ofOrdering K c o) =
      orientedSubdivisionOrdering K c o := by rfl

/-- Reversing orientation (`1 ≤ p`) negates `orientedSubdivisionSimplex`. -/
theorem orientedSubdivisionSimplex_opposite (K : AbstractSimplicialComplex ι) {p : ℕ}
    (hp : 1 ≤ p) (σ : K.OrientedSimplex p) :
    orientedSubdivisionSimplex K (σ.opposite hp) = -orientedSubdivisionSimplex K σ := by
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  rw [← ho, OrientedSimplex.opposite_ofOrdering, orientedSubdivisionSimplex_ofOrdering,
    orientedSubdivisionSimplex_ofOrdering, orientedSubdivisionOrdering_permute, Equiv.Perm.sign_swap
      (show (⟨0, by omega⟩ : Fin (p + 1)) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff])]; simp

/-- Oppositely oriented `p`-simplices have negated `orientedSubdivisionSimplex`. -/
theorem orientedSubdivisionSimplex_of_isOpposite (K : AbstractSimplicialComplex ι) {p : ℕ}
    {σ σ' : K.OrientedSimplex p} (h : σ.IsOpposite σ') :
    orientedSubdivisionSimplex K σ' = -orientedSubdivisionSimplex K σ := by
  cases p with
  | zero => exact (OrientedSimplex.not_isOpposite_zero σ σ' h).elim
  | succ q => have hp : 1 ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q); rw [(
      OrientedSimplex.isOpposite_iff_eq_opposite hp σ σ').mp h,
      orientedSubdivisionSimplex_opposite K hp σ]

/-- Order-free `ℤ`-linear barycentric subdivision map on oriented `p`-chains. -/
noncomputable def barycentricSubdivisionChainMap (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.OrientedChain p →ₗ[ℤ] (sdK K).OrientedChain p :=
  OrientedChain.liftLinearMap (orientedSubdivisionSimplex K (p := p))
    (orientedSubdivisionSimplex_of_isOpposite K)

/-- Definitional equation for `barycentricSubdivisionChainMap`. -/
theorem barycentricSubdivisionChainMap_def (K : AbstractSimplicialComplex ι) (p : ℕ) :
    barycentricSubdivisionChainMap K p = OrientedChain.liftLinearMap (orientedSubdivisionSimplex K
      (p := p)) (orientedSubdivisionSimplex_of_isOpposite K) := by rfl

/-- Evaluating `barycentricSubdivisionChainMap` on an elementary chain. -/
@[simp]
theorem barycentricSubdivisionChainMap_elementaryChain (K : AbstractSimplicialComplex ι)
    {p : ℕ} (σ : K.OrientedSimplex p) :
    barycentricSubdivisionChainMap K p (elementaryChain σ) = orientedSubdivisionSimplex K σ := by
  rw [barycentricSubdivisionChainMap_def, OrientedChain.liftLinearMap_elementaryChain]

/-- Evaluating `barycentricSubdivisionChainMap` on `elementaryChain (ofOrdering K c o)`. -/
theorem barycentricSubdivisionChainMap_elementaryChain_ofOrdering
    (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.1.1 p) :
    barycentricSubdivisionChainMap K p (elementaryChain (OrientedSimplex.ofOrdering K c o)) =
      orientedSubdivisionOrdering K c o := by
  rw [barycentricSubdivisionChainMap_elementaryChain, orientedSubdivisionSimplex_ofOrdering]

/-- Evaluating `barycentricSubdivisionChainMap` on `elementaryChain (OrientedSimplex.ofMap ...)`. -/
theorem barycentricSubdivisionChainMap_elementaryChain_ofMap (K : AbstractSimplicialComplex ι)
    {p : ℕ} (g : Fin (p + 1) ↪ ι) (hK : Finset.univ.map g ∈ K) :
    barycentricSubdivisionChainMap K p (elementaryChain (OrientedSimplex.ofMap K g hK)) =
      orientedSubdivisionOrdering K ⟨⟨Finset.univ.map g, hK⟩, by simp⟩
        (SimplexOrdering.ofEmbedding g) := by
  rw [OrientedSimplex.ofMap_def, barycentricSubdivisionChainMap_elementaryChain_ofOrdering]

/-- Evaluating `barycentricSubdivisionChainMap` on `OrientedSimplex.ofTuple`. -/
theorem barycentricSubdivisionChainMap_elementaryChain_ofTuple [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p : ℕ} (g : Fin (p + 1) → ι) (hg : Function.Injective g)
    (hK : Finset.univ.image g ∈ K) : barycentricSubdivisionChainMap K p (elementaryChain
      (OrientedSimplex.ofTuple K g hg hK)) = orientedSubdivisionOrdering K ⟨⟨Finset.univ.map
        ⟨g, hg⟩, by rwa [Finset.map_eq_image]⟩, by simp⟩ (SimplexOrdering.ofEmbedding ⟨g, hg⟩) :=
  by rw [OrientedSimplex.ofTuple_def, barycentricSubdivisionChainMap_elementaryChain_ofMap]

end SubdivisionChainMap

private lemma addMonoidHom_ext_ofOrdering {ι₁ ι₂ : Type*}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂} {p q : ℕ}
    {φ ψ : K₁.OrientedChain p →+ K₂.OrientedChain q}
    (h : ∀ (c : K₁.RealizationCell p) (o : SimplexOrdering c.1.1 p),
      φ (elementaryChain (OrientedSimplex.ofOrdering K₁ c o)) =
        ψ (elementaryChain (OrientedSimplex.ofOrdering K₁ c o))) : φ = ψ :=
  OrientedChain.hom_ext_elementaryChain fun σ ↦ by
    obtain ⟨c, ω⟩ := σ; obtain ⟨o, rfl⟩ := SimplexOrientation.mk_surjective ω; exact h c o

private lemma linearMap_ext_ofOrdering {ι₁ ι₂ : Type*}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂} {p q : ℕ}
    {φ ψ : K₁.OrientedChain p →ₗ[ℤ] K₂.OrientedChain q}
    (h : ∀ (c : K₁.RealizationCell p) (o : SimplexOrdering c.1.1 p),
      φ (elementaryChain (OrientedSimplex.ofOrdering K₁ c o)) =
        ψ (elementaryChain (OrientedSimplex.ofOrdering K₁ c o))) : φ = ψ :=
  LinearMap.ext fun ch ↦ DFunLike.congr_fun
    (addMonoidHom_ext_ofOrdering (φ := φ.toAddMonoidHom) (ψ := ψ.toAddMonoidHom) h) ch

/-! ### 3. Boundary Commutation and `∂² = 0` Transport -/

section BoundaryCommutation

variable {ι : Type u}

private lemma ofMap_congr (K : AbstractSimplicialComplex ι) {p : ℕ} {g₁ g₂ : Fin (p + 1) ↪ ι}
    (hg : g₁ = g₂) (h₁ : Finset.univ.map g₁ ∈ K) (h₂ : Finset.univ.map g₂ ∈ K) :
    OrientedSimplex.ofMap K g₁ h₁ = OrientedSimplex.ofMap K g₂ h₂ := by subst hg; rfl

private lemma ofOrdering_congr (K : AbstractSimplicialComplex ι) {p : ℕ}
    {c₁ c₂ : K.RealizationCell p} {o₁ : SimplexOrdering c₁.1.1 p} {o₂ : SimplexOrdering c₂.1.1 p}
    (hc : c₁ = c₂) (ho : ∀ j, (o₁ j : ι) = (o₂ j : ι)) :
    OrientedSimplex.ofOrdering K c₁ o₁ = OrientedSimplex.ofOrdering K c₂ o₂ := by
  subst hc; rw [show o₁ = o₂ from Equiv.ext fun j ↦ Subtype.ext (ho j)]

private lemma map_subtype_ordering {α : Type*} {s : Finset α} {p : ℕ} (o : SimplexOrdering s p) :
    Finset.univ.map (o.toEmbedding.trans (Function.Embedding.subtype _)) = s := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (o j).2, fun hx ↦ ⟨o.symm ⟨x, hx⟩, by simp⟩⟩

private lemma exists_ofMap {K : AbstractSimplicialComplex ι} {p : ℕ} (σ : K.OrientedSimplex p) :
    ∃ (g : Fin (p + 1) ↪ ι) (hK : Finset.univ.map g ∈ K), σ = OrientedSimplex.ofMap K g hK := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨o, rfl⟩ := SimplexOrientation.mk_surjective ω
  refine ⟨o.toEmbedding.trans (Function.Embedding.subtype _),
    (map_subtype_ordering o).symm ▸ c.1.2, ?_⟩
  rw [OrientedSimplex.ofMap_def]
  exact ofOrdering_congr K (RealizationCell.ext (map_subtype_ordering o).symm) fun _ ↦ rfl

private lemma addMonoidHom_ext_ofMap {ι₁ ι₂ : Type*}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂} {p q : ℕ}
    {φ ψ : K₁.OrientedChain p →+ K₂.OrientedChain q}
    (h : ∀ (g : Fin (p + 1) ↪ ι₁) (hK : Finset.univ.map g ∈ K₁),
      φ (elementaryChain (OrientedSimplex.ofMap K₁ g hK)) =
        ψ (elementaryChain (OrientedSimplex.ofMap K₁ g hK))) : φ = ψ :=
  OrientedChain.hom_ext_elementaryChain fun σ ↦ by
    obtain ⟨g, hK, rfl⟩ := exists_ofMap σ; exact h g hK

private lemma linearMap_ext_ofMap {ι₁ ι₂ : Type*}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂} {p q : ℕ}
    {φ ψ : K₁.OrientedChain p →ₗ[ℤ] K₂.OrientedChain q}
    (h : ∀ (g : Fin (p + 1) ↪ ι₁) (hK : Finset.univ.map g ∈ K₁),
      φ (elementaryChain (OrientedSimplex.ofMap K₁ g hK)) =
        ψ (elementaryChain (OrientedSimplex.ofMap K₁ g hK))) : φ = ψ :=
  LinearMap.ext fun ch ↦ DFunLike.congr_fun
    (addMonoidHom_ext_ofMap (φ := φ.toAddMonoidHom) (ψ := ψ.toAddMonoidHom) h) ch

private lemma mem_map_succAbove (K : AbstractSimplicialComplex ι) {p : ℕ}
    {g : Fin (p + 2) ↪ ι} (hg : Finset.univ.map g ∈ K) (i : Fin (p + 2)) :
    Finset.univ.map ((Fin.succAboveEmb i).trans g) ∈ K := K.isRelLowerSet_faces.mem_of_le hg
  (fun _ hx ↦ let ⟨j, _, hj⟩ := Finset.mem_map.mp hx
    hj ▸ Finset.mem_map.mpr ⟨i.succAbove j, Finset.mem_univ _, rfl⟩)
  Finset.univ_nonempty.map

private lemma Iic_map_swap_adj {p : ℕ} (k m : Fin (p + 1)) :
    (Finset.Iic (k.castSucc.succAbove m)).map (Equiv.swap k.castSucc k.succ).toEmbedding =
      Finset.Iic (k.castSucc.succAbove m) := by
  let s : Equiv.Perm (Fin (p + 2)) := Equiv.swap k.castSucc k.succ
  ext t; simp only [Finset.mem_map, Finset.mem_Iic, Equiv.coe_toEmbedding]
  by_cases hm : m.castSucc < k.castSucc
  · rw [Fin.succAbove_of_castSucc_lt _ _ hm]
    have hfix : ∀ x ≤ m.castSucc, s x = x := fun x hx ↦ Equiv.swap_apply_of_ne_of_ne
      (lt_of_le_of_lt hx hm).ne (lt_of_le_of_lt hx (hm.trans Fin.castSucc_lt_succ)).ne
    exact ⟨fun ⟨x, hx, hxt⟩ ↦ by rw [← hxt, hfix x hx]; exact hx, fun ht ↦ ⟨t, ht, hfix t ht⟩⟩
  · have hle : k.castSucc ≤ m.castSucc := not_lt.mp hm; rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have him : k.succ ≤ m.succ := Fin.succ_le_succ_iff.mpr hle
    have hsle : ∀ x ≤ m.succ, s x ≤ m.succ := fun x hx ↦ by
      by_cases h1 : x = k.castSucc
      · subst h1; simpa [s] using him
      · by_cases h2 : x = k.succ
        · subst h2; simpa [s] using Fin.castSucc_lt_succ.le.trans him
        · simpa [s, Equiv.swap_apply_of_ne_of_ne h1 h2] using hx
    exact ⟨fun ⟨x, hx, hxt⟩ ↦ hxt ▸ hsle x hx, fun ht ↦ ⟨s t, hsle t ht, by simp [s]⟩⟩

private lemma sdFlagEmbedding_succAbove_castSucc_swap (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.1.1 (p + 1))
    (π : Equiv.Perm (Fin (p + 2))) (k : Fin (p + 1)) : (Fin.succAboveEmb k.castSucc).trans
      (sdFlagEmbedding K c o (π * Equiv.swap k.castSucc k.succ)) =
      (Fin.succAboveEmb k.castSucc).trans (sdFlagEmbedding K c o π) := by
  let s : Equiv.Perm (Fin (p + 2)) := Equiv.swap k.castSucc k.succ
  refine Function.Embedding.ext fun m ↦ Subtype.ext ?_
  change (Finset.Iic (k.castSucc.succAbove m)).map (orderingPermEmbedding o (π * s)) =
    (Finset.Iic (k.castSucc.succAbove m)).map (orderingPermEmbedding o π)
  rw [show orderingPermEmbedding o (π * s) = s.toEmbedding.trans (orderingPermEmbedding o π)
    from Function.Embedding.ext fun _ ↦ rfl, ← Finset.map_map, Iic_map_swap_adj]

private lemma sum_sdFlag_castSucc_eq_zero (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.1.1 (p + 1)) (k : Fin (p + 1)) :
    ∑ π : Equiv.Perm (Fin (p + 2)), (Equiv.Perm.sign π : ℤ) • elementaryChain
      (OrientedSimplex.ofMap (sdK K) ((Fin.succAboveEmb k.castSucc).trans (sdFlagEmbedding K c o π))
        (mem_map_succAbove (sdK K) (mem_sdK_map_sdFlagEmbedding K c o π) k.castSucc)) = 0 := by
  let s : Equiv.Perm (Fin (p + 2)) := Equiv.swap k.castSucc k.succ
  let S : (sdK K).OrientedChain p := ∑ π : Equiv.Perm (Fin (p + 2)), (Equiv.Perm.sign π : ℤ) •
    elementaryChain (OrientedSimplex.ofMap (sdK K) ((Fin.succAboveEmb k.castSucc).trans
      (sdFlagEmbedding K c o π)) (mem_map_succAbove (sdK K) (mem_sdK_map_sdFlagEmbedding K c o π)
      k.castSucc))
  have hneg : S = -S := by
    conv_lhs => dsimp only [S]; rw [← Fintype.sum_equiv (Equiv.mulRight s) _ _ (fun _ ↦ rfl)]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    change (Equiv.Perm.sign (π * s) : ℤ) • elementaryChain (OrientedSimplex.ofMap (sdK K)
        ((Fin.succAboveEmb k.castSucc).trans (sdFlagEmbedding K c o (π * s))) _) =
      -((Equiv.Perm.sign π : ℤ) • elementaryChain (OrientedSimplex.ofMap (sdK K)
        ((Fin.succAboveEmb k.castSucc).trans (sdFlagEmbedding K c o π)) _))
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne, mul_neg_one,
      Units.val_neg, neg_smul]; congr 3
    exact ofMap_congr (sdK K) (sdFlagEmbedding_succAbove_castSucc_swap K c o π k) _ _
  ext τ; have hτ := congrArg (fun ch : (sdK K).OrientedChain p ↦ ch τ) hneg
  rw [OrientedChain.neg_apply] at hτ; change S τ = -S τ at hτ; change S τ = 0; omega

private lemma Iic_castSucc_eq_map {p : ℕ} (m : Fin (p + 1)) :
    Finset.Iic m.castSucc = (Finset.Iic m).map Fin.castSuccEmb := by
  ext t; simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply]
  exact ⟨fun ht ↦ ⟨⟨t, lt_of_le_of_lt ht m.isLt⟩, Fin.le_def.mpr ht, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩

private lemma sdFlagEmbedding_succAbove_last_decompose (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.1.1 (p + 1)) (j : Fin (p + 2))
    (σ : Equiv.Perm (Fin (p + 1))) : (Fin.succAboveEmb (Fin.last (p + 1))).trans
      (sdFlagEmbedding K c o (Equiv.Perm.decomposeFin'Symm j σ * finRotate (p + 2))) =
      sdFlagEmbedding K ⟨⟨Finset.univ.map (OrientedSimplex.faceDeleteEmbedding o j),
          OrientedSimplex.mem_faceDelete K c o j⟩, by simp⟩
        (SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o j)) σ := by
  refine Function.Embedding.ext fun m ↦ Subtype.ext ?_
  change (Finset.Iic ((Fin.last (p + 1)).succAbove m)).map (orderingPermEmbedding o
      (Equiv.Perm.decomposeFin'Symm j σ * finRotate (p + 2))) = (Finset.Iic m).map
    (orderingPermEmbedding (SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o j))
      σ)
  rw [Fin.succAbove_last, Iic_castSucc_eq_map, Finset.map_map]; congr 1
  refine Function.Embedding.ext fun a ↦ ?_
  change (o ((Equiv.Perm.decomposeFin'Symm j σ * finRotate (p + 2)) a.castSucc) : ι) =
    (o (j.succAbove (σ a)) : ι)
  rw [Equiv.Perm.mul_apply, show finRotate (p + 2) a.castSucc = a.succ from
    Fin.ext (by rw [coe_finRotate_of_ne_last a.castSucc_ne_last]; rfl),
    Equiv.Perm.decomposeFin'Symm_succ]

/-- **Chain-map commutation**: `∂_p ∘ₗ sd_{p+1} = sd_p ∘ₗ ∂_p` in every degree `p : ℕ`. -/
theorem barycentricSubdivision_orientedBoundary_comm (K : AbstractSimplicialComplex ι) (p : ℕ) :
    AbstractSimplicialComplex.orientedBoundaryLinearMap
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex) p ∘ₗ barycentricSubdivisionChainMap K (p + 1) =
      barycentricSubdivisionChainMap K p ∘ₗ AbstractSimplicialComplex.orientedBoundaryLinearMap K p
    := by
  refine linearMap_ext_ofOrdering fun c o ↦ ?_
  simp only [LinearMap.comp_apply, orientedBoundaryLinearMap_apply]
  rw [barycentricSubdivisionChainMap_elementaryChain_ofOrdering,
    orientedBoundary_elementaryChain_ofOrdering, map_sum, orientedSubdivisionOrdering_def, map_sum]
  let F (π : Equiv.Perm (Fin (p + 2))) (i : Fin (p + 2)) : (sdK K).OrientedChain p :=
    (Equiv.Perm.sign π : ℤ) • elementaryChain (OrientedSimplex.ofMap (sdK K)
      ((Fin.succAboveEmb i).trans (sdFlagEmbedding K c o π))
      (mem_map_succAbove (sdK K) (mem_sdK_map_sdFlagEmbedding K c o π) i))
  have hterm : ∀ π, orientedBoundary (sdK K) p
      ((Equiv.Perm.sign π : ℤ) • elementaryChain (sdFlagSimplex K c o π)) =
      (∑ k : Fin (p + 1), (-1 : ℤ) ^ (k : ℕ) • F π k.castSucc) +
        (-1 : ℤ) ^ (p + 1) • F π (Fin.last (p + 1)) := fun π ↦ by
    rw [map_zsmul, orientedBoundary_elementaryChain, sdFlagSimplex_def,
      orientedBoundarySimplex_ofMap (sdK K) (sdFlagEmbedding K c o π)
        (mem_sdK_map_sdFlagEmbedding K c o π)
        (fun i ↦ mem_map_succAbove (sdK K) (mem_sdK_map_sdFlagEmbedding K c o π) i),
      Fin.sum_univ_castSucc, smul_add, Finset.smul_sum, Fin.val_last]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [Fin.val_castSucc, smul_comm])
      (by dsimp only [F]; rw [smul_comm])
  simp_rw [hterm, Finset.sum_add_distrib]; rw [Finset.sum_comm]
  have hcancel : (∑ k : Fin (p + 1), ∑ π, (-1 : ℤ) ^ (k : ℕ) • F π k.castSucc) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [← Finset.smul_sum,
      show (∑ π, F π k.castSucc) = 0 from sum_sdFlag_castSucc_eq_zero K c o k, smul_zero]
  rw [hcancel, zero_add]
  let e : Equiv.Perm (Fin (p + 2)) ≃ Fin (p + 2) × Equiv.Perm (Fin (p + 1)) :=
    (Equiv.mulRight (finRotate (p + 2))).symm.trans Equiv.Perm.decomposeFin'
  rw [← Fintype.sum_equiv e.symm (fun q ↦ (-1 : ℤ) ^ (p + 1) • F (e.symm q) (Fin.last (p + 1)))
    _ (fun _ ↦ rfl), Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, OrientedSimplex.faceDelete_def,
    barycentricSubdivisionChainMap_elementaryChain_ofMap, orientedSubdivisionOrdering_def,
    Finset.smul_sum]; refine Finset.sum_congr rfl fun π' _ ↦ ?_; dsimp only [F]
  have he_symm : e.symm (j, π') = Equiv.Perm.decomposeFin'Symm j π' * finRotate (p + 2) := rfl
  have hsim : OrientedSimplex.ofMap (sdK K) ((Fin.succAboveEmb (Fin.last (p + 1))).trans
        (sdFlagEmbedding K c o (e.symm (j, π')))) (mem_map_succAbove (sdK K)
          (mem_sdK_map_sdFlagEmbedding K c o (e.symm (j, π'))) (Fin.last (p + 1))) =
      sdFlagSimplex K ⟨⟨Finset.univ.map (OrientedSimplex.faceDeleteEmbedding o j),
          OrientedSimplex.mem_faceDelete K c o j⟩, by simp⟩
        (SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o j)) π' := by
    rw [sdFlagSimplex_def]
    exact ofMap_congr (sdK K) (he_symm ▸ sdFlagEmbedding_succAbove_last_decompose K c o j π') _ _
  rw [hsim, he_symm, Equiv.Perm.sign_mul, Equiv.Perm.sign_decomposeFin'Symm, sign_finRotate,
    smul_smul, smul_smul]; congr 1
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    show p + 2 - 1 = p + 1 from rfl]
  have hsq : (-1 : ℤ) ^ (p + 1) * (-1 : ℤ) ^ (p + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℤ) ^ (p + 1) * ((-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign π' : ℤ) * (-1 : ℤ) ^ (p + 1))
      = ((-1 : ℤ) ^ (p + 1) * (-1 : ℤ) ^ (p + 1)) * ((-1 : ℤ) ^ (j : ℕ) *
          (Equiv.Perm.sign π' : ℤ)) := by ring
    _ = (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign π' : ℤ) := by rw [hsq, one_mul]

/-- Pointwise form of `barycentricSubdivision_orientedBoundary_comm` on oriented chains. -/
theorem orientedBoundaryLinearMap_barycentricSubdivisionChainMap (K : AbstractSimplicialComplex ι)
    (p : ℕ) (c : K.OrientedChain (p + 1)) :
    orientedBoundaryLinearMap (sdK K) p (barycentricSubdivisionChainMap K (p + 1) c) =
      barycentricSubdivisionChainMap K p (orientedBoundaryLinearMap K p c) :=
  LinearMap.congr_fun (barycentricSubdivision_orientedBoundary_comm K p) c

/-- `AddMonoidHom` form of `barycentricSubdivision_orientedBoundary_comm`. -/
theorem orientedBoundary_comp_barycentricSubdivisionChainMap (K : AbstractSimplicialComplex ι)
    (p : ℕ) : (orientedBoundary (sdK K) p).comp
      (barycentricSubdivisionChainMap K (p + 1)).toAddMonoidHom =
      (barycentricSubdivisionChainMap K p).toAddMonoidHom.comp (orientedBoundary K p) :=
  AddMonoidHom.ext fun c ↦ orientedBoundaryLinearMap_barycentricSubdivisionChainMap K p c

/-- Pointwise `AddMonoidHom` boundary commutation for `barycentricSubdivisionChainMap`. -/
theorem orientedBoundary_barycentricSubdivisionChainMap (K : AbstractSimplicialComplex ι) (p : ℕ)
    (c : K.OrientedChain (p + 1)) :
    orientedBoundary (sdK K) p (barycentricSubdivisionChainMap K (p + 1) c) =
      barycentricSubdivisionChainMap K p (orientedBoundary K p c) :=
  orientedBoundaryLinearMap_barycentricSubdivisionChainMap K p c

/-- The squared oriented boundary operator vanishes on the barycentric subdivision `sdK K`. -/
theorem orientedBoundaryLinearMap_comp_zero (K : AbstractSimplicialComplex ι) (p : ℕ) :
    AbstractSimplicialComplex.orientedBoundaryLinearMap
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex) p ∘ₗ
      AbstractSimplicialComplex.orientedBoundaryLinearMap
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex) (p + 1) = 0 :=
  orientedBoundaryLinearMap_comp_orientedBoundaryLinearMap (sdK K) p

/-- `AddMonoidHom` form of `∂_p ∘ ∂_{p+1} = 0` on `sdK K`. -/
theorem orientedBoundary_barycentricSubdivision_comp_zero (K : AbstractSimplicialComplex ι)
    (p : ℕ) : (orientedBoundary (sdK K) p).comp (orientedBoundary (sdK K) (p + 1)) = 0 :=
  orientedBoundary_comp_orientedBoundary (sdK K) p

/-- Transport of `∂² = 0` along subdivision: `∂_p (∂_{p+1} (sd(c))) = 0`. -/
theorem orientedBoundary_orientedBoundary_barycentricSubdivision (K : AbstractSimplicialComplex ι)
    (p : ℕ) (c : K.OrientedChain (p + 2)) : orientedBoundaryLinearMap (sdK K) p
      (orientedBoundaryLinearMap (sdK K) (p + 1) (barycentricSubdivisionChainMap K (p + 2) c)) =
      0 := LinearMap.congr_fun (orientedBoundaryLinearMap_comp_zero K p) _

/-- Transport of `∂² = 0`: subdividing `∂_p (∂_{p+1} c)` yields `0`. -/
theorem barycentricSubdivisionChainMap_orientedBoundary_orientedBoundary
    (K : AbstractSimplicialComplex ι) (p : ℕ) (c : K.OrientedChain (p + 2)) :
    barycentricSubdivisionChainMap K p
      (orientedBoundaryLinearMap K p (orientedBoundaryLinearMap K (p + 1) c)) = 0 := by
  rw [← orientedBoundaryLinearMap_barycentricSubdivisionChainMap,
    ← orientedBoundaryLinearMap_barycentricSubdivisionChainMap,
    orientedBoundary_orientedBoundary_barycentricSubdivision]

/-- Subdividing an oriented `(p + 1)`-cycle yields an oriented `(p + 1)`-cycle in `sdK K`. -/
theorem orientedBoundary_barycentricSubdivision_of_cycle (K : AbstractSimplicialComplex ι) {p : ℕ}
    {c : K.OrientedChain (p + 1)} (hc : orientedBoundaryLinearMap K p c = 0) :
    orientedBoundaryLinearMap (sdK K) p (barycentricSubdivisionChainMap K (p + 1) c) = 0 := by
  rw [orientedBoundaryLinearMap_barycentricSubdivisionChainMap, hc, map_zero]

end BoundaryCommutation

/-! ### 4. Induced Simplicial Chain Map and Naturality with `barycentricSubdivisionMap` -/

section SimplicialMapAndNaturality

open PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
  (barycentricSubdivisionMap coe_barycentricSubdivisionMap_apply)

variable {ι : Type u} {κ : Type v} [DecidableEq κ]
variable {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

private def mapOrderingEmbedding
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (c : K.RealizationCell p) (hf : Set.InjOn f (c.1.1 : Set ι))
    (o : SimplexOrdering c.1.1 p) : Fin (p + 1) ↪ κ :=
  ⟨fun j ↦ f (o j), fun _ _ h ↦ o.injective (Subtype.ext (hf (o _).2 (o _).2 h))⟩

@[simp]
private lemma mapOrderingEmbedding_apply
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (c : K.RealizationCell p) (hf : Set.InjOn f (c.1.1 : Set ι))
    (o : SimplexOrdering c.1.1 p) (j : Fin (p + 1)) : mapOrderingEmbedding f c hf o j = f (o j) :=
  rfl

private lemma map_mapOrderingEmbedding_eq_image
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (c : K.RealizationCell p) (hf : Set.InjOn f (c.1.1 : Set ι))
    (o : SimplexOrdering c.1.1 p) :
    Finset.univ.map (mapOrderingEmbedding f c hf o) = c.1.1.image f := by
  ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, mapOrderingEmbedding_apply,
    Finset.mem_image]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨(o j : ι), (o j).2, hj⟩, fun ⟨x, hx, h⟩ ↦ ⟨o.symm ⟨x, hx⟩, by simp [h]⟩⟩

private lemma mem_map_mapOrderingEmbedding
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (c : K.RealizationCell p) (hf : Set.InjOn f (c.1.1 : Set ι))
    (o : SimplexOrdering c.1.1 p) : Finset.univ.map (mapOrderingEmbedding f c hf o) ∈ L := by
  rw [map_mapOrderingEmbedding_eq_image]; exact f.map_face c.1.2

private noncomputable def mapOrderingSimplex
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (c : K.RealizationCell p) (hf : Set.InjOn f (c.1.1 : Set ι))
    (o : SimplexOrdering c.1.1 p) : L.OrientedSimplex p :=
  OrientedSimplex.ofMap L (mapOrderingEmbedding f c hf o) (mem_map_mapOrderingEmbedding f c hf o)

private lemma mapOrderingSimplex_of_equiv
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (c : K.RealizationCell p) (hf : Set.InjOn f (c.1.1 : Set ι))
    {o₁ o₂ : SimplexOrdering c.1.1 p} (h : o₁.Equiv o₂) :
    mapOrderingSimplex f c hf o₁ = mapOrderingSimplex f c hf o₂ := by
  rw [mapOrderingSimplex, mapOrderingSimplex, OrientedSimplex.ofMap_eq_ofMap_iff]
  refine ⟨SimplexOrdering.permBetween o₁ o₂, (SimplexOrdering.equiv_def o₁ o₂).mp h,
    funext fun j ↦ congrArg (fun v : c.1.1 ↦ f v.1) (congrArg
      (fun e : SimplexOrdering c.1.1 p ↦ e j) (SimplexOrdering.permute_permBetween o₁ o₂))⟩

/-- Transport an oriented `p`-simplex `σ` along a simplicial map `f` injective on `σ.face`. -/
noncomputable def simplicialMapOrientedSimplexFun
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (σ : K.OrientedSimplex p) (hf : Set.InjOn f (σ.face.1.1 : Set ι)) :
    L.OrientedSimplex p := SimplexOrientation.lift (mapOrderingSimplex f σ.face hf)
  (fun _ _ h ↦ mapOrderingSimplex_of_equiv f σ.face hf h) σ.orient

/-- Evaluating `simplicialMapOrientedSimplexFun` on `OrientedSimplex.ofOrdering`. -/
theorem simplicialMapOrientedSimplexFun_ofOrdering
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p)
    (hf : Set.InjOn f (c.1.1 : Set ι)) (g : Fin (p + 1) ↪ κ) (hg : ∀ j, g j = f (o j))
    (hL : Finset.univ.map g ∈ L) :
    simplicialMapOrientedSimplexFun f (OrientedSimplex.ofOrdering K c o) hf =
      OrientedSimplex.ofMap L g hL := by
  change mapOrderingSimplex f c hf o = OrientedSimplex.ofMap L g hL
  rw [mapOrderingSimplex]; exact ofMap_congr L (Function.Embedding.ext fun j ↦ (hg j).symm) _ _

/-- Evaluating `simplicialMapOrientedSimplexFun` on `OrientedSimplex.ofMap`. -/
theorem simplicialMapOrientedSimplexFun_ofMap
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (g : Fin (p + 1) ↪ ι) (hK : Finset.univ.map g ∈ K)
    (hf : Set.InjOn f ((OrientedSimplex.ofMap K g hK).face.1.1 : Set ι)) (g' : Fin (p + 1) ↪ κ)
    (hg' : ∀ j, g' j = f (g j)) (hL : Finset.univ.map g' ∈ L) :
    simplicialMapOrientedSimplexFun f (OrientedSimplex.ofMap K g hK) hf =
      OrientedSimplex.ofMap L g' hL :=
  simplicialMapOrientedSimplexFun_ofOrdering f _ _ hf g' hg' hL

/-- Vertex set of `simplicialMapOrientedSimplexFun f σ hf` is `σ.face.1.1.image f`. -/
@[simp]
theorem simplicialMapOrientedSimplexFun_face_val
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (σ : K.OrientedSimplex p) (hf : Set.InjOn f (σ.face.1.1 : Set ι)) :
    (simplicialMapOrientedSimplexFun f σ hf).face.1.1 = σ.face.1.1.image f := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨o, rfl⟩ := SimplexOrientation.mk_surjective ω
  change (mapOrderingSimplex f c hf o).face.1.1 = c.1.1.image f
  rw [mapOrderingSimplex, OrientedSimplex.ofMap_face_val, map_mapOrderingEmbedding_eq_image]

/-- `simplicialMapOrientedSimplexFun` commutes with orientation reversal (`1 ≤ p`). -/
theorem simplicialMapOrientedSimplexFun_opposite
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (hp : 1 ≤ p) (σ : K.OrientedSimplex p) (hf : Set.InjOn f (σ.face.1.1 : Set ι)) :
    simplicialMapOrientedSimplexFun f (σ.opposite hp) hf =
      (simplicialMapOrientedSimplexFun f σ hf).opposite hp := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨o, rfl⟩ := SimplexOrientation.mk_surjective ω
  change mapOrderingSimplex f c hf (o.permute _) = (mapOrderingSimplex f c hf o).opposite hp
  rw [mapOrderingSimplex, mapOrderingSimplex, OrientedSimplex.opposite_ofMap]; exact ofMap_congr L
    (Function.Embedding.ext fun j ↦ by simp [SimplexOrdering.permute_apply]) _ _

/-- Elementary chain image of an oriented `p`-simplex under a simplicial map `f`. -/
noncomputable def simplicialMapOrientedSimplex
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (σ : K.OrientedSimplex p) : L.OrientedChain p :=
  @dite (L.OrientedChain p) (Set.InjOn f (σ.face.1.1 : Set ι)) (Classical.propDecidable _)
    (fun hf ↦ elementaryChain (simplicialMapOrientedSimplexFun f σ hf)) (fun _ ↦ 0)

/-- Definitional equation for `simplicialMapOrientedSimplex`. -/
theorem simplicialMapOrientedSimplex_def
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (σ : K.OrientedSimplex p) : simplicialMapOrientedSimplex f σ = @dite
      (L.OrientedChain p) (Set.InjOn f (σ.face.1.1 : Set ι)) (Classical.propDecidable _)
      (fun hf ↦ elementaryChain (simplicialMapOrientedSimplexFun f σ hf)) (fun _ ↦ 0) := by rfl

/-- Evaluating `simplicialMapOrientedSimplex` when `f` is injective on `σ.face`. -/
theorem simplicialMapOrientedSimplex_of_injOn
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (σ : K.OrientedSimplex p) (hf : Set.InjOn f (σ.face.1.1 : Set ι)) :
    simplicialMapOrientedSimplex f σ = elementaryChain (simplicialMapOrientedSimplexFun f σ hf) :=
  by rw [simplicialMapOrientedSimplex_def, dite_eq_left hf]

/-- Evaluating `simplicialMapOrientedSimplex` when `f` is not injective on `σ.face`. -/
theorem simplicialMapOrientedSimplex_of_not_injOn
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (σ : K.OrientedSimplex p) (hf : ¬ Set.InjOn f (σ.face.1.1 : Set ι)) :
    simplicialMapOrientedSimplex f σ = 0 := by
  rw [simplicialMapOrientedSimplex_def, dite_eq_right hf]

/-- `simplicialMapOrientedSimplex` is alternating on opposite orientations. -/
theorem simplicialMapOrientedSimplex_of_isOpposite
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} {σ σ' : K.OrientedSimplex p} (h : σ.IsOpposite σ') :
    simplicialMapOrientedSimplex f σ' = -simplicialMapOrientedSimplex f σ := by
  cases p with
  | zero => exact (OrientedSimplex.not_isOpposite_zero σ σ' h).elim
  | succ q =>
    have hp : 1 ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q)
    rw [(OrientedSimplex.isOpposite_iff_eq_opposite hp σ σ').mp h]
    by_cases hf : Set.InjOn f (σ.face.1.1 : Set ι)
    · have hf' : Set.InjOn f ((σ.opposite hp).face.1.1 : Set ι) := by
        simpa [OrientedSimplex.opposite_face] using hf
      rw [simplicialMapOrientedSimplex_of_injOn f _ hf', simplicialMapOrientedSimplex_of_injOn f σ
        hf, simplicialMapOrientedSimplexFun_opposite f hp σ hf', elementaryChain_opposite hp]
    · have hf' : ¬ Set.InjOn f ((σ.opposite hp).face.1.1 : Set ι) := by
        simpa [OrientedSimplex.opposite_face] using hf
      rw [simplicialMapOrientedSimplex_of_not_injOn f _ hf',
        simplicialMapOrientedSimplex_of_not_injOn f σ hf, neg_zero]

/-- The `ℤ`-linear oriented chain map induced by an arbitrary simplicial map `f : K → L`. -/
noncomputable def simplicialMapOrientedChain
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (p : ℕ) : K.OrientedChain p →ₗ[ℤ] L.OrientedChain p :=
  OrientedChain.liftLinearMap (simplicialMapOrientedSimplex f (p := p))
    (simplicialMapOrientedSimplex_of_isOpposite f)

/-- Definitional equation for `simplicialMapOrientedChain`. -/
theorem simplicialMapOrientedChain_def
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (p : ℕ) :
    simplicialMapOrientedChain f p = OrientedChain.liftLinearMap (simplicialMapOrientedSimplex f
      (p := p)) (simplicialMapOrientedSimplex_of_isOpposite f) := by rfl

/-- Evaluating `simplicialMapOrientedChain f p` on `elementaryChain σ`. -/
@[simp]
theorem simplicialMapOrientedChain_elementaryChain
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (σ : K.OrientedSimplex p) :
    simplicialMapOrientedChain f p (elementaryChain σ) = simplicialMapOrientedSimplex f σ := by
  rw [simplicialMapOrientedChain_def, OrientedChain.liftLinearMap_elementaryChain]

/-- Evaluating `simplicialMapOrientedChain f p` on `elementaryChain σ` when `f` is injective. -/
theorem simplicialMapOrientedChain_elementaryChain_of_injOn
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (σ : K.OrientedSimplex p) (hf : Set.InjOn f (σ.face.1.1 : Set ι)) :
    simplicialMapOrientedChain f p (elementaryChain σ) =
      elementaryChain (simplicialMapOrientedSimplexFun f σ hf) := by
  rw [simplicialMapOrientedChain_elementaryChain, simplicialMapOrientedSimplex_of_injOn f σ hf]

/-- Evaluating `simplicialMapOrientedChain f p` when `f` collapses vertices. -/
theorem simplicialMapOrientedChain_elementaryChain_of_not_injOn
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {p : ℕ} (σ : K.OrientedSimplex p) (hf : ¬ Set.InjOn f (σ.face.1.1 : Set ι)) :
    simplicialMapOrientedChain f p (elementaryChain σ) = 0 := by
  rw [simplicialMapOrientedChain_elementaryChain, simplicialMapOrientedSimplex_of_not_injOn f σ hf]

/-- The chain map induced by the identity simplicial map is the identity linear map. -/
@[simp]
theorem simplicialMapOrientedChain_id [DecidableEq ι] (K : AbstractSimplicialComplex ι) (p : ℕ) :
    simplicialMapOrientedChain (SimplicialMap.id K.toPreAbstractSimplicialComplex) p =
      LinearMap.id := by
  refine linearMap_ext_ofMap fun g hK ↦ ?_
  have hinj : Set.InjOn (SimplicialMap.id K.toPreAbstractSimplicialComplex)
      ((OrientedSimplex.ofMap K g hK).face.1.1 : Set ι) :=
    fun _ _ _ _ h ↦ by simpa [SimplicialMap.id_apply] using h
  rw [LinearMap.id_apply, simplicialMapOrientedChain_elementaryChain_of_injOn _ _ hinj]
  exact congrArg elementaryChain (simplicialMapOrientedSimplexFun_ofMap _ g hK hinj g
    (fun j ↦ (SimplicialMap.id_apply (g j)).symm) hK)

/-- Composition of simplicial maps induces composition of oriented chain maps. -/
theorem simplicialMapOrientedChain_comp {μ : Type w} [DecidableEq μ]
    {M : AbstractSimplicialComplex μ}
    (g : SimplicialMap L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (p : ℕ) :
    simplicialMapOrientedChain (g.comp f) p =
      simplicialMapOrientedChain g p ∘ₗ simplicialMapOrientedChain f p := by
  refine linearMap_ext_ofMap fun emb hK ↦ ?_; simp only [LinearMap.comp_apply]
  by_cases hgf : Set.InjOn (g.comp f) ((OrientedSimplex.ofMap K emb hK).face.1.1 : Set ι)
  · have hf : Set.InjOn f ((OrientedSimplex.ofMap K emb hK).face.1.1 : Set ι) :=
      fun x hx y hy hxy ↦ hgf hx hy (by simp [SimplicialMap.comp_apply, hxy])
    let cK := (OrientedSimplex.ofMap K emb hK).face; let oK := SimplexOrdering.ofEmbedding emb
    let embL := mapOrderingEmbedding f cK hf oK; have hL := mem_map_mapOrderingEmbedding f cK hf oK
    have hg : Set.InjOn g ((OrientedSimplex.ofMap L embL hL).face.1.1 : Set κ) := by
      rw [OrientedSimplex.ofMap_face_val, Finset.coe_map, Finset.coe_univ, Set.image_univ]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ huv; change g (f (oK i)) = g (f (oK j)) at huv
      exact congrArg f (hgf (oK i).2 (oK j).2
        (by rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply]; exact huv))
    let embM := mapOrderingEmbedding g _ hg (SimplexOrdering.ofEmbedding embL)
    have hM := mem_map_mapOrderingEmbedding g _ hg (SimplexOrdering.ofEmbedding embL)
    rw [simplicialMapOrientedChain_elementaryChain_of_injOn (g.comp f) _ hgf,
      simplicialMapOrientedChain_elementaryChain_of_injOn f _ hf,
      simplicialMapOrientedSimplexFun_ofMap f emb hK hf embL (fun _ ↦ rfl) hL,
      simplicialMapOrientedChain_elementaryChain_of_injOn g _ hg,
      simplicialMapOrientedSimplexFun_ofMap (g.comp f) emb hK hgf embM
        (fun j ↦ (SimplicialMap.comp_apply g f (emb j)).symm) hM,
      simplicialMapOrientedSimplexFun_ofMap g embL hL hg embM (fun _ ↦ rfl) hM]
  · by_cases hf : Set.InjOn f ((OrientedSimplex.ofMap K emb hK).face.1.1 : Set ι)
    · have hg : ¬ Set.InjOn g ((simplicialMapOrientedSimplexFun f _ hf).face.1.1 : Set κ) := by
        rw [simplicialMapOrientedSimplexFun_face_val]; exact fun hg' ↦ hgf fun x hx y hy hxy ↦
          hf hx hy (hg' (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy)
            (by simpa [SimplicialMap.comp_apply] using hxy))
      rw [simplicialMapOrientedChain_elementaryChain_of_not_injOn (g.comp f) _ hgf,
        simplicialMapOrientedChain_elementaryChain_of_injOn f _ hf,
        simplicialMapOrientedChain_elementaryChain_of_not_injOn g _ hg]
    · rw [simplicialMapOrientedChain_elementaryChain_of_not_injOn (g.comp f) _ hgf,
        simplicialMapOrientedChain_elementaryChain_of_not_injOn f _ hf, map_zero]

private lemma exists_perm_succAbove_eq :
    ∀ (d : ℕ) {p : ℕ} (a b : Fin (p + 2)), a < b → b.val - a.val = d →
      ∃ τ : Equiv.Perm (Fin (p + 1)), Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (b.val - a.val - 1) ∧
        (∀ k : Fin (p + 1), (k : ℕ) = b.val - 1 → b.succAbove (τ k) = a) ∧
        (∀ k : Fin (p + 1), (k : ℕ) ≠ b.val - 1 → b.succAbove (τ k) = a.succAbove k) := by
  intro d; induction d using Nat.strongRecOn with | ind d ih =>
    intro p a b hab _; have habv : a.val < b.val := hab; have hbv : b.val < p + 2 := b.isLt
    by_cases h1 : b.val = a.val + 1
    · refine ⟨1, by rw [h1]; simp, fun k hk ↦ ?_, fun k _ ↦ ?_⟩
      · rw [Equiv.Perm.one_apply, Fin.succAbove_of_castSucc_lt _ _
          (Fin.lt_def.mpr (by change k.val < b.val; omega))]; exact Fin.ext (by simp [hk, h1])
      · by_cases hlt : k.castSucc < a
        · rw [Equiv.Perm.one_apply, Fin.succAbove_of_castSucc_lt _ _ (lt_trans hlt hab),
            Fin.succAbove_of_castSucc_lt _ _ hlt]
        · have hle : a ≤ k.castSucc := not_lt.mp hlt; rw [Equiv.Perm.one_apply,
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by
              have : a.val ≤ k.val := hle; change b.val ≤ k.val; omega)),
            Fin.succAbove_of_le_castSucc _ _ hle]
    · let k₀ : Fin (p + 1) := ⟨b.val - 1, by omega⟩; let m : Fin (p + 2) := k₀.castSucc
      have hk₀v : k₀.val = b.val - 1 := rfl; have hmv : m.val = b.val - 1 := rfl
      have hb_eq : b = k₀.succ := Fin.ext (by simp [k₀]; omega)
      obtain ⟨τ₁, hsign₁, hτ₁_eq, hτ₁_ne⟩ :=
        ih (m.val - a.val) (by omega) a m (Fin.lt_def.mpr (by omega)) rfl
      have ha_k₀ : a ≤ k₀.castSucc := Fin.le_def.mpr (by change a.val ≤ k₀.val; omega)
      have hm_k₀ : m ≤ k₀.castSucc := Fin.le_def.mpr (by change m.val ≤ k₀.val; omega)
      have hτ₁_fix : τ₁ k₀ = k₀ := Fin.succAbove_right_injective <| (hτ₁_ne k₀ (by omega)).trans
        ((Fin.succAbove_of_le_castSucc a k₀ ha_k₀).trans
          (Fin.succAbove_of_le_castSucc m k₀ hm_k₀).symm)
      let k₁ : Fin (p + 1) := ⟨m.val - 1, by omega⟩
      let s : Equiv.Perm (Fin (p + 1)) := Equiv.swap k₁ k₀
      have hk₁v : k₁.val = m.val - 1 := rfl; have hk₁_ne : k₁ ≠ k₀ := Fin.ne_of_val_ne (by omega)
      have hdiff : ∀ x : Fin (p + 1), x ≠ k₀ → b.succAbove x = m.succAbove x := fun x hx ↦ by
        rw [hb_eq]; rcases lt_or_gt_of_ne hx with hlt | hgt
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le),
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt),
            Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le)]
      refine ⟨τ₁ * s, by rw [Equiv.Perm.sign_mul, hsign₁, Equiv.Perm.sign_swap hk₁_ne,
        show b.val - a.val - 1 = (m.val - a.val - 1) + 1 by omega, pow_succ],
        fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · obtain rfl : k = k₀ := Fin.ext (by omega); rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
          hdiff _ fun h ↦ hk₁_ne (τ₁.injective (h.trans hτ₁_fix.symm))]; exact hτ₁_eq k₁ hk₁v
      · have hkk₀ : k ≠ k₀ := fun h ↦ hk (by simp [h, hk₀v])
        by_cases hkk₁ : k = k₁
        · subst hkk₁; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hτ₁_fix, hb_eq,
            Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, Fin.succAbove_of_le_castSucc
              _ _ (Fin.le_def.mpr (by change a.val ≤ k₁.val; omega))]
          exact Fin.ext (by change k₀.val = k₁.val + 1; omega)
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkk₁ hkk₀, hdiff _ fun h ↦ hkk₀
            (τ₁.injective (h.trans hτ₁_fix.symm))]; exact hτ₁_ne k fun h ↦ hkk₁ (Fin.ext (by omega))

omit [DecidableEq κ] in
private lemma injOn_faceDelete_iff (f : ι → κ) (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.1.1 (p + 1))
    {a b : Fin (p + 2)} (hfab : f (o a) = f (o b)) :
    Set.InjOn f ((OrientedSimplex.faceDelete K c o a).face.1.1 : Set ι) ↔
      Set.InjOn f ((OrientedSimplex.faceDelete K c o b).face.1.1 : Set ι) := by
  have hhalf : ∀ a₁ b₁ : Fin (p + 2), f (o a₁) = f (o b₁) →
      Set.InjOn f ((OrientedSimplex.faceDelete K c o a₁).face.1.1 : Set ι) →
      Set.InjOn f ((OrientedSimplex.faceDelete K c o b₁).face.1.1 : Set ι) := by
    intro a₁ b₁ hfeq hinj u hu v hv huv
    rw [Finset.mem_coe, OrientedSimplex.mem_faceDelete_face_iff] at hu hv
    have hm : ∀ {z}, z ∈ c.1.1 → z ≠ (o a₁ : ι) →
        z ∈ (OrientedSimplex.faceDelete K c o a₁).face.1.1 :=
      fun hzc hza ↦ (OrientedSimplex.mem_faceDelete_face_iff _ _ _ _ _).mpr ⟨hzc, hza⟩
    by_cases hne : a₁ = b₁
    · subst hne; exact hinj (hm hu.1 hu.2) (hm hv.1 hv.2) huv
    · have hb₁ := hm (o b₁).2 fun h ↦ hne (o.injective (Subtype.ext h.symm))
      by_cases hua : u = (o a₁ : ι)
      · subst hua; exact (eq_or_ne v (o a₁ : ι)).elim (fun h ↦ h.symm) fun hva ↦
          absurd (hinj hb₁ (hm hv.1 hva) (hfeq.symm.trans huv)).symm hv.2
      · by_cases hva : v = (o a₁ : ι)
        · subst hva; exact absurd (hinj (hm hu.1 hua) hb₁ (huv.trans hfeq)) hu.2
        · exact hinj (hm hu.1 hua) (hm hv.1 hva) huv
  exact ⟨hhalf a b hfab, hhalf b a hfab.symm⟩

private lemma neg_one_pow_cancel_of_sign {p : ℕ} {a b : Fin (p + 2)} (hab : a < b)
    (τ : Equiv.Perm (Fin (p + 1))) (hsign : Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (b.val - a.val - 1)) :
    (Equiv.Perm.sign τ = 1 → (-1 : ℤ) ^ (b : ℕ) = -(-1 : ℤ) ^ (a : ℕ)) ∧
      (Equiv.Perm.sign τ = -1 → (-1 : ℤ) ^ (b : ℕ) = (-1 : ℤ) ^ (a : ℕ)) := by
  have habv : a.val < b.val := hab
  rcases Nat.even_or_odd (b.val - a.val - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hs : Equiv.Perm.sign τ = 1 := by rw [hsign, hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
    exact ⟨fun _ ↦ by rw [show (b : ℕ) = (a : ℕ) + (2 * m + 1) by omega,
      pow_add, pow_add, pow_mul]; ring, fun h ↦ absurd (hs.symm.trans h) (by decide)⟩
  · have hs : Equiv.Perm.sign τ = -1 := by
      rw [hsign, hm, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    exact ⟨fun h ↦ absurd (hs.symm.trans h) (by decide), fun _ ↦ by
      rw [show (b : ℕ) = (a : ℕ) + (2 * m + 2) by omega, pow_add, pow_add, pow_mul]; ring⟩

omit [DecidableEq κ] in
private lemma exists_lt_map_eq {f : ι → κ} {s : Finset ι} {n : ℕ} (e : Fin n → s)
    (he : ∀ x ∈ s, ∃ i, (e i : ι) = x) (hf : ¬ Set.InjOn f (s : Set ι)) :
    ∃ a b : Fin n, a < b ∧ f (e a) = f (e b) := by
  obtain ⟨x, hx, y, hy, hfxy, hxy⟩ := by simpa [Set.InjOn] using hf
  obtain ⟨a₀, hax⟩ := he x hx; obtain ⟨b₀, hby⟩ := he y hy
  have hab₀ : a₀ ≠ b₀ := fun h ↦ hxy (hax.symm.trans ((congrArg (fun k ↦ (e k : ι)) h).trans hby))
  exact (lt_or_gt_of_ne hab₀).elim (fun h ↦ ⟨a₀, b₀, h, by simp [hax, hby, hfxy]⟩)
    (fun h ↦ ⟨b₀, a₀, h, by simp [hax, hby, hfxy]⟩)

/-- `simplicialMapOrientedChain f` commutes with `orientedBoundaryLinearMap`. -/
theorem simplicialMapOrientedChain_orientedBoundary_comm
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (p : ℕ) :
    orientedBoundaryLinearMap L p ∘ₗ simplicialMapOrientedChain f (p + 1) =
      simplicialMapOrientedChain f p ∘ₗ orientedBoundaryLinearMap K p := by
  refine linearMap_ext_ofOrdering fun c o ↦ ?_; simp only [LinearMap.comp_apply,
    orientedBoundaryLinearMap_apply, orientedBoundary_elementaryChain_ofOrdering, map_sum,
    map_zsmul, simplicialMapOrientedChain_elementaryChain]
  by_cases hf : Set.InjOn f (c.1.1 : Set ι)
  · rw [simplicialMapOrientedSimplex_of_injOn f _ (by rwa [OrientedSimplex.ofOrdering_face]),
      orientedBoundary_elementaryChain]
    change orientedBoundarySimplex (OrientedSimplex.ofMap L (mapOrderingEmbedding f c hf o)
      (mem_map_mapOrderingEmbedding f c hf o)) = _
    rw [orientedBoundarySimplex_ofMap L _ (mem_map_mapOrderingEmbedding f c hf o)
      (fun i ↦ mem_map_succAbove L (mem_map_mapOrderingEmbedding f c hf o) i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [simplicialMapOrientedSimplex_of_injOn f _
      (hf.mono fun x hx ↦ ((OrientedSimplex.mem_faceDelete_face_iff K c o i x).mp hx).1)]; congr 2
  · rw [simplicialMapOrientedSimplex_of_not_injOn f _ (by rwa [OrientedSimplex.ofOrdering_face]),
      map_zero]; symm
    obtain ⟨a, b, hab, hfab⟩ := exists_lt_map_eq o (fun x hx ↦ ⟨o.symm ⟨x, hx⟩, by simp⟩) hf
    rw [Finset.sum_eq_add a b hab.ne ?_ (fun h ↦ absurd (Finset.mem_univ a) h)
      (fun h ↦ absurd (Finset.mem_univ b) h)]
    · by_cases hfa : Set.InjOn f ((OrientedSimplex.faceDelete K c o a).face.1.1 : Set ι)
      · have hfb := (injOn_faceDelete_iff f K c o hfab).mp hfa
        rw [simplicialMapOrientedSimplex_of_injOn f _ hfa,
          simplicialMapOrientedSimplex_of_injOn f _ hfb]
        obtain ⟨τ, hsign, hτ_eq, hτ_ne⟩ := exists_perm_succAbove_eq (b.val - a.val) a b hab rfl
        let cD i := (OrientedSimplex.faceDelete K c o i).face
        let oD i := SimplexOrdering.ofEmbedding (OrientedSimplex.faceDeleteEmbedding o i)
        let embA := mapOrderingEmbedding f (cD a) hfa (oD a)
        let embB := mapOrderingEmbedding f (cD b) hfb (oD b)
        have hLA := mem_map_mapOrderingEmbedding f (cD a) hfa (oD a)
        have hLB := mem_map_mapOrderingEmbedding f (cD b) hfb (oD b)
        have hcomp : ∀ k : Fin (p + 1), embB (τ k) = embA k := fun k ↦ by
          change f (o (b.succAbove (τ k))) = f (o (a.succAbove k))
          by_cases hk : (k : ℕ) = b.val - 1
          · have habv : a.val < b.val := hab; rw [hτ_eq k hk, Fin.succAbove_of_le_castSucc _ _
              (Fin.le_def.mpr (by change a.val ≤ k.val; omega))]
            exact hfab.trans (congrArg (fun idx ↦ f (o idx))
              (Fin.ext (by change b.val = k.val + 1; omega)))
          · rw [hτ_ne k hk]
        change (-1 : ℤ) ^ (a : ℕ) • elementaryChain (simplicialMapOrientedSimplexFun f
            (OrientedSimplex.ofOrdering K (cD a) (oD a)) hfa) + (-1 : ℤ) ^ (b : ℕ) •
          elementaryChain (simplicialMapOrientedSimplexFun f (OrientedSimplex.ofOrdering K (cD b)
            (oD b)) hfb) = 0
        rw [simplicialMapOrientedSimplexFun_ofOrdering f (cD a) (oD a) hfa embA (fun _ ↦ rfl) hLA,
          simplicialMapOrientedSimplexFun_ofOrdering f (cD b) (oD b) hfb embB (fun _ ↦ rfl) hLB]
        have hc := neg_one_pow_cancel_of_sign hab τ hsign
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ1 | hτneg1
        · rw [(OrientedSimplex.ofMap_eq_ofMap_iff L hLB hLA).mpr ⟨τ,
            Equiv.Perm.mem_alternatingGroup.mpr hτ1, funext hcomp⟩, hc.1 hτ1, neg_smul,
            add_neg_cancel]
        · cases p with
          | zero => rw [show τ = 1 from Equiv.Perm.ext fun x ↦ Fin.ext (by omega),
              Equiv.Perm.sign_one] at hτneg1; exact absurd hτneg1 (by decide)
          | succ q =>
            have hp : 1 ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q)
            let sw : Equiv.Perm (Fin (q + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
            have h01 : (⟨0, by omega⟩ : Fin (q + 2)) ≠ ⟨1, by omega⟩ := by simp
            have hsim : OrientedSimplex.ofMap L embB hLB =
                (OrientedSimplex.ofMap L embA hLA).opposite hp := by
              rw [OrientedSimplex.opposite_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
              refine ⟨τ * sw, by rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, hτneg1,
                Equiv.Perm.sign_swap h01, Int.units_mul_self], funext fun k ↦ hcomp (sw k)⟩
            rw [hsim, elementaryChain_opposite hp, smul_neg, hc.2 hτneg1, add_neg_cancel]
      · rw [simplicialMapOrientedSimplex_of_not_injOn f _ hfa,
          simplicialMapOrientedSimplex_of_not_injOn f _
            (fun h ↦ hfa ((injOn_faceDelete_iff f K c o hfab).mpr h))]; simp
    · have hmem : ∀ i x, i ≠ x → (o x : ι) ∈ (OrientedSimplex.faceDelete K c o i).face.1.1 :=
        fun i x hx ↦ (OrientedSimplex.mem_faceDelete_face_iff _ _ _ _ _).mpr
          ⟨(o x).2, fun h ↦ hx (o.injective (Subtype.ext h.symm))⟩
      intro i _ ⟨hia, hib⟩; rw [simplicialMapOrientedSimplex_of_not_injOn f _
        fun hinj ↦ hab.ne (o.injective (Subtype.ext (hinj (hmem i a hia) (hmem i b hib) hfab))),
        smul_zero]

/-- Pointwise boundary commutation for `simplicialMapOrientedChain`. -/
theorem simplicialMapOrientedChain_orientedBoundary_apply
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (p : ℕ) (c : K.OrientedChain (p + 1)) :
    orientedBoundaryLinearMap L p (simplicialMapOrientedChain f (p + 1) c) =
      simplicialMapOrientedChain f p (orientedBoundaryLinearMap K p c) :=
  LinearMap.congr_fun (simplicialMapOrientedChain_orientedBoundary_comm f p) c

/-- Naturality of `barycentricSubdivisionChainMap` with `barycentricSubdivisionMap`. -/
theorem barycentricSubdivisionChainMap_naturality
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (p : ℕ) :
    barycentricSubdivisionChainMap L p ∘ₗ simplicialMapOrientedChain f p =
      simplicialMapOrientedChain (barycentricSubdivisionMap f) p ∘ₗ
        barycentricSubdivisionChainMap K p := by
  refine linearMap_ext_ofOrdering fun c o ↦ ?_; simp only [LinearMap.comp_apply]
  by_cases hf : Set.InjOn f (c.1.1 : Set ι)
  · let embL := mapOrderingEmbedding f c hf o; have hL := mem_map_mapOrderingEmbedding f c hf o
    let cL : L.RealizationCell p := ⟨⟨Finset.univ.map embL, hL⟩, by simp⟩
    let oL : SimplexOrdering cL.1.1 p := SimplexOrdering.ofEmbedding embL
    rw [simplicialMapOrientedChain_elementaryChain_of_injOn f _ hf,
      simplicialMapOrientedSimplexFun_ofOrdering f c o hf embL (fun _ ↦ rfl) hL,
      barycentricSubdivisionChainMap_elementaryChain_ofMap,
      barycentricSubdivisionChainMap_elementaryChain_ofOrdering]
    conv_rhs => rw [orientedSubdivisionOrdering_def, map_sum]
    change orientedSubdivisionOrdering L cL oL = _
    rw [orientedSubdivisionOrdering_def]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [map_zsmul]; congr 1
    have hπ : Set.InjOn (barycentricSubdivisionMap f)
        ((sdFlagSimplex K c o π).face.1.1 : Set (TauCeti.SetLike.Face K)) := fun u hu v hv
        huv ↦ by
      simp only [Finset.mem_coe, sdFlagSimplex_face_val, Finset.mem_map, Finset.mem_univ,
        true_and] at hu hv; obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
      have hcard_eq : ((sdFlagEmbedding K c o π i).1.image f).card =
          ((sdFlagEmbedding K c o π j).1.image f).card := by
        have hval := congrArg (fun w : TauCeti.SetLike.Face L ↦ w.1) huv
        simp only [coe_barycentricSubdivisionMap_apply] at hval; exact congrArg Finset.card hval
      rw [sdFlagEmbedding_apply, sdFlagEmbedding_apply,
        Finset.card_image_of_injOn (hf.mono (sdFlagVertex_subset_cell K c o π i)),
        Finset.card_image_of_injOn (hf.mono (sdFlagVertex_subset_cell K c o π j)),
        sdFlagVertex_card, sdFlagVertex_card] at hcard_eq; rw [Fin.ext (Nat.succ.inj hcard_eq)]
    rw [simplicialMapOrientedChain_elementaryChain_of_injOn _ _ hπ]; congr 1
    change OrientedSimplex.ofMap (sdK L) (sdFlagEmbedding L cL oL π)
        (mem_sdK_map_sdFlagEmbedding L cL oL π) =
      simplicialMapOrientedSimplexFun (barycentricSubdivisionMap f) (OrientedSimplex.ofMap
        (sdK K) (sdFlagEmbedding K c o π) (mem_sdK_map_sdFlagEmbedding K c o π)) hπ
    symm; refine simplicialMapOrientedSimplexFun_ofMap _ _ _ hπ _ (fun j ↦ Subtype.ext ?_) _
    rw [sdFlagEmbedding_apply, sdFlagEmbedding_apply, coe_barycentricSubdivisionMap_apply]
    ext y; dsimp only [oL]; simp only [Finset.mem_image, mem_sdFlagVertex_iff]
    refine ⟨fun ⟨k, hk, hky⟩ ↦ ⟨(o (π k) : ι), ⟨k, hk, rfl⟩,
        (SimplexOrdering.ofEmbedding_apply_val embL (π k)).symm.trans (hky ▸ rfl)⟩,
      fun ⟨_, ⟨k, hk, hxk⟩, hxy⟩ ↦ ⟨k, hk, (SimplexOrdering.ofEmbedding_apply_val embL (π k)).trans
        (by change f (o (π k)) = y; rw [hxk, hxy])⟩⟩
  · rw [simplicialMapOrientedChain_elementaryChain_of_not_injOn f _ hf, map_zero,
      barycentricSubdivisionChainMap_elementaryChain_ofOrdering, orientedSubdivisionOrdering_def,
      map_sum]; symm; refine Finset.sum_eq_zero fun π _ ↦ ?_; rw [map_zsmul]
    obtain ⟨a, b, hab, hfab⟩ := exists_lt_map_eq (fun k ↦ o (π k))
      (fun x hx ↦ ⟨π.symm (o.symm ⟨x, hx⟩), by simp⟩) hf
    have habv : a.val < b.val := hab; have hbv : b.val < p + 1 := b.isLt
    let b' : Fin (p + 1) := ⟨b.val - 1, by omega⟩
    have hb'_lt : b' < b := Fin.lt_def.mpr (by change b.val - 1 < b.val; omega)
    have ha_le_b' : a ≤ b' := Fin.le_def.mpr (by change a.val ≤ b.val - 1; omega)
    have hnot : ¬ Set.InjOn (barycentricSubdivisionMap f)
        ((sdFlagSimplex K c o π).face.1.1 : Set (TauCeti.SetLike.Face K)) := fun hinj ↦ by
      have heq : barycentricSubdivisionMap f (sdFlagVertex K c o π b') =
          barycentricSubdivisionMap f (sdFlagVertex K c o π b) := by
        apply Subtype.ext; simp only [coe_barycentricSubdivisionMap_apply]
        ext z; simp only [Finset.mem_image, mem_sdFlagVertex_iff]
        refine ⟨fun ⟨w, ⟨k, hk, hwk⟩, hwz⟩ ↦ ⟨w, ⟨k, hk.trans hb'_lt.le, hwk⟩, hwz⟩, ?_⟩
        rintro ⟨w, ⟨k, hk, hwk⟩, hwz⟩; rcases eq_or_lt_of_le hk with rfl | hlt
        · exact ⟨(o (π a) : ι), ⟨a, ha_le_b', rfl⟩, by rw [hfab, hwk, hwz]⟩
        · have hkv : k.val < b.val := hlt
          exact ⟨w, ⟨k, Fin.le_def.mpr (by change k.val ≤ b.val - 1; omega), hwk⟩, hwz⟩
      exact hb'_lt.ne (sdFlagVertex_injective K c o π (hinj (by simp) (by simp) heq))
    rw [simplicialMapOrientedChain_elementaryChain_of_not_injOn _ _ hnot, smul_zero]

/-- Pointwise naturality of `barycentricSubdivisionChainMap` with `barycentricSubdivisionMap`. -/
theorem barycentricSubdivisionChainMap_naturality_apply
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (p : ℕ) (c : K.OrientedChain p) :
    barycentricSubdivisionChainMap L p (simplicialMapOrientedChain f p c) =
      simplicialMapOrientedChain (barycentricSubdivisionMap f) p
        (barycentricSubdivisionChainMap K p c) :=
  LinearMap.congr_fun (barycentricSubdivisionChainMap_naturality f p) c

end SimplicialMapAndNaturality

/-! ### 5. Subcomplex Carrier Preservation and `includeSubcomplex` Compatibility -/

section SubdivisionSubcomplex

open PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (barycentricSubdivisionMap)

variable {ι : Type u}

/-- Face embedding `Face L ↪ Face K` for `L ≤ K`, without `[DecidableEq]`. -/
def sdIncludeEmbedding {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) :
    TauCeti.SetLike.Face L ↪ TauCeti.SetLike.Face K :=
  ⟨fun s ↦ ⟨s.1, hLK s.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun v : TauCeti.SetLike.Face K ↦
    v.1) h)⟩

/-- Evaluating `sdIncludeEmbedding hLK` at a face `s` yields `⟨s.1, hLK s.2⟩`. -/
@[simp]
theorem sdIncludeEmbedding_apply {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    (s : TauCeti.SetLike.Face L) : sdIncludeEmbedding hLK s = ⟨s.1, hLK s.2⟩ := by rfl

/-- Image of a face of `sdK L` under `sdIncludeEmbedding hLK` lies in `subdivisionSubcomplex`. -/
theorem mem_subdivisionSubcomplex_map_sdIncludeEmbedding {L K : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) {ρ : Finset (TauCeti.SetLike.Face L)} (hρ : ρ ∈ sdK L) :
    ρ.map (sdIncludeEmbedding hLK) ∈ K.subdivisionSubcomplex L.toPreAbstractSimplicialComplex := by
  rw [AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff,
    TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
  rw [sdK_def, TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hρ
  refine ⟨⟨hρ.1.map, fun σ hσ τ hτ ↦ ?_⟩, fun σ hσ ↦ ?_⟩
  · obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_map.mp hσ; obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_map.mp hτ
    exact hρ.2 σ₀ hσ₀ τ₀ hτ₀
  · obtain ⟨σ₀, _, rfl⟩ := Finset.mem_map.mp hσ; exact σ₀.2

private noncomputable def sdIncludeOrdering {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (c : (sdK L).RealizationCell p) (o : SimplexOrdering c.1.1 p) :
    (sdK K).OrientedSimplex p :=
  OrientedSimplex.ofMap (sdK K) ((o.toEmbedding.trans (Function.Embedding.subtype _)).trans
    (sdIncludeEmbedding hLK)) (by
      rw [← Finset.map_map, map_subtype_ordering o]
      have hm := mem_subdivisionSubcomplex_map_sdIncludeEmbedding hLK c.1.2
      rw [AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff] at hm; exact hm.1)

private lemma sdIncludeOrdering_of_equiv {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (c : (sdK L).RealizationCell p) {o₁ o₂ : SimplexOrdering c.1.1 p} (h : o₁.Equiv o₂) :
    sdIncludeOrdering hLK c o₁ = sdIncludeOrdering hLK c o₂ := by
  rw [sdIncludeOrdering, sdIncludeOrdering, OrientedSimplex.ofMap_eq_ofMap_iff]
  exact ⟨SimplexOrdering.permBetween o₁ o₂, (SimplexOrdering.equiv_def o₁ o₂).mp h,
    funext fun j ↦ Subtype.ext <| congrArg (fun e : SimplexOrdering c.1.1 p ↦ (e j :
      TauCeti.SetLike.Face L).1) (SimplexOrdering.permute_permBetween o₁ o₂)⟩

/-- Transport an oriented `p`-simplex of `sdK L` into `sdK K` for `L ≤ K`, order-free. -/
noncomputable def sdIncludeSimplex {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (σ : (sdK L).OrientedSimplex p) : (sdK K).OrientedSimplex p :=
  SimplexOrientation.lift (sdIncludeOrdering hLK σ.face)
    (fun _ _ h ↦ sdIncludeOrdering_of_equiv hLK σ.face h) σ.orient

private lemma sdIncludeSimplex_ofOrdering {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (c : (sdK L).RealizationCell p) (o : SimplexOrdering c.1.1 p) :
    sdIncludeSimplex hLK (OrientedSimplex.ofOrdering (sdK L) c o) = sdIncludeOrdering hLK c o :=
  rfl

private lemma sdIncludeSimplex_opposite {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (hp : 1 ≤ p) (σ : (sdK L).OrientedSimplex p) :
    sdIncludeSimplex hLK (σ.opposite hp) = (sdIncludeSimplex hLK σ).opposite hp := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨o, rfl⟩ := SimplexOrientation.mk_surjective ω
  change sdIncludeOrdering hLK c (o.permute _) = (sdIncludeOrdering hLK c o).opposite hp
  rw [sdIncludeOrdering, sdIncludeOrdering, OrientedSimplex.opposite_ofMap]; exact ofMap_congr
    (sdK K) (Function.Embedding.ext fun j ↦ by simp [SimplexOrdering.permute_apply]) _ _

/-- Oppositely oriented simplices in `sdK L` map to negated chains under `sdIncludeSimplex`. -/
theorem sdIncludeSimplex_of_isOpposite {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} {σ σ' : (sdK L).OrientedSimplex p} (h : σ.IsOpposite σ') :
    elementaryChain (sdIncludeSimplex hLK σ') = -elementaryChain (sdIncludeSimplex hLK σ) := by
  cases p with
  | zero => exact (OrientedSimplex.not_isOpposite_zero σ σ' h).elim
  | succ q => have hp : 1 ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q); rw [(
      OrientedSimplex.isOpposite_iff_eq_opposite hp σ σ').mp h,
      sdIncludeSimplex_opposite hLK hp σ, elementaryChain_opposite hp]

/-- Order-free inclusion `(sdK L).OrientedChain p →ₗ[ℤ] (sdK K).OrientedChain p` for `L ≤ K`. -/
noncomputable def sdIncludeSubcomplex {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) (p : ℕ) :
    (sdK L).OrientedChain p →ₗ[ℤ] (sdK K).OrientedChain p :=
  OrientedChain.liftLinearMap (p := p) (fun σ ↦ elementaryChain (sdIncludeSimplex hLK σ))
    (sdIncludeSimplex_of_isOpposite hLK)

/-- Definitional equation for `sdIncludeSubcomplex`. -/
theorem sdIncludeSubcomplex_def {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) (p : ℕ) :
    sdIncludeSubcomplex hLK p = OrientedChain.liftLinearMap (p := p) (fun σ ↦ elementaryChain
      (sdIncludeSimplex hLK σ)) (sdIncludeSimplex_of_isOpposite hLK) := by rfl

/-- Evaluating `sdIncludeSubcomplex` on an elementary chain. -/
@[simp]
theorem sdIncludeSubcomplex_elementaryChain {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (σ : (sdK L).OrientedSimplex p) :
    sdIncludeSubcomplex hLK p (elementaryChain σ) = elementaryChain (sdIncludeSimplex hLK σ) := by
  rw [sdIncludeSubcomplex_def, OrientedChain.liftLinearMap_elementaryChain]

private lemma sdIncludeSimplex_ofMap {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (g : Fin (p + 1) ↪ TauCeti.SetLike.Face L) (hL : Finset.univ.map g ∈ sdK L) :
    sdIncludeSimplex hLK (OrientedSimplex.ofMap (sdK L) g hL) =
      OrientedSimplex.ofMap (sdK K) (g.trans (sdIncludeEmbedding hLK)) (by
        rw [← Finset.map_map]; have hm := mem_subdivisionSubcomplex_map_sdIncludeEmbedding hLK hL
        rw [AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff] at hm; exact hm.1) := by
  rw [OrientedSimplex.ofMap_def, sdIncludeSimplex_ofOrdering, sdIncludeOrdering]
  exact ofMap_congr (sdK K) (Function.Embedding.ext fun j ↦ by
    simp [SimplexOrdering.ofEmbedding_apply_val]) _ _

private lemma sdIncludeSimplex_sdFlagSimplex {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (d : L.RealizationCell p) (o : SimplexOrdering d.1.1 p)
    (π : Equiv.Perm (Fin (p + 1))) : sdFlagSimplex K ⟨⟨d.1.1, hLK d.1.2⟩, d.2⟩ o π =
      sdIncludeSimplex hLK (sdFlagSimplex L d o π) := by
  rw [sdFlagSimplex_def, sdFlagSimplex_def, sdIncludeSimplex_ofMap]; refine ofMap_congr (sdK K)
    (Function.Embedding.ext fun j ↦ Subtype.ext ?_) _ _
  ext x; simp only [Function.Embedding.trans_apply, sdFlagEmbedding_apply,
    sdIncludeEmbedding_apply, mem_sdFlagVertex_iff]

/-- Compatibility of `barycentricSubdivisionChainMap` with `includeSubcomplex`. -/
theorem barycentricSubdivisionChainMap_includeSubcomplex {L K : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) (p : ℕ) (c : L.OrientedChain p) :
    barycentricSubdivisionChainMap K p (includeSubcomplex hLK p c) =
      sdIncludeSubcomplex hLK p (barycentricSubdivisionChainMap L p c) := by
  refine DFunLike.congr_fun (addMonoidHom_ext_ofOrdering (φ := (barycentricSubdivisionChainMap K
    p).toAddMonoidHom.comp (includeSubcomplex hLK p)) (ψ := (sdIncludeSubcomplex hLK
      p).toAddMonoidHom.comp (barycentricSubdivisionChainMap L p).toAddMonoidHom) fun d o ↦ ?_) c
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  conv_lhs => rw [OrientedSimplex.ofOrdering_def L d o, includeSubcomplex_elementaryChain,
    ← OrientedSimplex.ofOrdering_def K ⟨⟨d.1.1, hLK d.1.2⟩, d.2⟩ o]
  rw [barycentricSubdivisionChainMap_elementaryChain_ofOrdering,
    barycentricSubdivisionChainMap_elementaryChain_ofOrdering, orientedSubdivisionOrdering_def,
    orientedSubdivisionOrdering_def, map_sum]; exact Finset.sum_congr rfl fun π _ ↦ by
    rw [map_zsmul, sdIncludeSubcomplex_elementaryChain, sdIncludeSimplex_sdFlagSimplex hLK d o π]

/-- Subdivision of a chain carried by `L` vanishes outside `K.subdivisionSubcomplex L`. -/
theorem barycentricSubdivisionChainMap_apply_eq_zero_of_notMem_subdivisionSubcomplex
    {K L : AbstractSimplicialComplex ι} {p : ℕ} {c : K.OrientedChain p} (hc : c.IsCarriedBy L)
    {τ : (sdK K).OrientedSimplex p} (hτ : τ.face.1.1 ∉ K.subdivisionSubcomplex
      L.toPreAbstractSimplicialComplex) : barycentricSubdivisionChainMap K p c τ = 0 := by
  obtain ⟨ω⟩ := nonempty_orientationChoice K p
  rw [eq_finsupp_sum_elementaryChain ω c, Finsupp.sum, map_sum, OrientedChain.sum_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_; have hxL : x.1.1 ∈ L := by
    by_contra hnot; simp only [Finsupp.mem_support_iff, orientedChainEquivFinsupp_apply] at hx
    exact hx (hc (ω.simplex x) hnot)
  obtain ⟨o, ho⟩ := (ω.simplex x).exists_ofOrdering; rw [map_zsmul, OrientedChain.zsmul_apply,
    ← ho, barycentricSubdivisionChainMap_elementaryChain_ofOrdering,
    orientedSubdivisionOrdering_apply_of_notMem_face K _ o fun π heq ↦ by
      apply hτ; rw [heq, sdFlagSimplex_face_val,
        AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff]
      refine ⟨mem_sdK_map_sdFlagEmbedding K (ω.simplex x).face o π, fun s hs ↦ ?_⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hs
      exact L.isRelLowerSet_faces.mem_of_le hxL (sdFlagVertex_subset_cell K _ o π j)
        ⟨(o (π j) : ι), (mem_sdFlagVertex_iff K _ o π j _).mpr ⟨j, le_rfl, rfl⟩⟩, smul_zero]

/-- **Carrier preservation**: `sd(c)` for `L`-carried `c` lies in `subdivisionSubcomplex`. -/
theorem mem_subdivisionSubcomplex_of_mem_support {K L : AbstractSimplicialComplex ι} {p : ℕ}
    {c : K.OrientedChain p} (hc : c.IsCarriedBy L) {τ : (sdK K).OrientedSimplex p}
    (hτ : τ ∈ (barycentricSubdivisionChainMap K p c).support) :
    τ.face.1.1 ∈ K.subdivisionSubcomplex L.toPreAbstractSimplicialComplex := by
  by_contra hnot; rw [OrientedChain.mem_support_iff] at hτ
  exact hτ (barycentricSubdivisionChainMap_apply_eq_zero_of_notMem_subdivisionSubcomplex hc hnot)

/-- Support faces of `sd(includeSubcomplex hLK p c)` lie in `K.subdivisionSubcomplex L`. -/
theorem mem_subdivisionSubcomplex_of_mem_support_includeSubcomplex
    {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) (p : ℕ) (c : L.OrientedChain p)
    {τ : (sdK K).OrientedSimplex p}
    (hτ : τ ∈ (barycentricSubdivisionChainMap K p (includeSubcomplex hLK p c)).support) :
    τ.face.1.1 ∈ K.subdivisionSubcomplex L.toPreAbstractSimplicialComplex :=
  mem_subdivisionSubcomplex_of_mem_support (by
    rw [← mem_carriedSubgroup_iff, ← includeSubcomplex_range hLK p]; exact ⟨c, rfl⟩) hτ

/-- Under `[DecidableEq ι]`, `simplicialMapOrientedChain` on inclusion is `includeSubcomplex`. -/
theorem simplicialMapOrientedChain_inclusion [DecidableEq ι] {L K : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) (p : ℕ) (c : L.OrientedChain p) : simplicialMapOrientedChain
      (SimplicialMap.inclusion (show L.toPreAbstractSimplicialComplex ≤
        K.toPreAbstractSimplicialComplex from hLK)) p c = includeSubcomplex hLK p c := by
  let inc : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    SimplicialMap.inclusion (show _ ≤ _ from hLK)
  change (simplicialMapOrientedChain inc p).toAddMonoidHom c = includeSubcomplex hLK p c
  refine DFunLike.congr_fun (addMonoidHom_ext_ofMap fun g hL ↦ ?_) c
  have hinj : Set.InjOn inc ((OrientedSimplex.ofMap L g hL).face.1.1 : Set ι) :=
    fun _ _ _ _ hxy ↦ by simpa [inc, SimplicialMap.inclusion_apply] using hxy
  simp only [LinearMap.toAddMonoidHom_coe, includeSubcomplex_elementaryChain,
    simplicialMapOrientedChain_elementaryChain_of_injOn _ _ hinj]
  exact congrArg elementaryChain (simplicialMapOrientedSimplexFun_ofMap _ g hL hinj g
    (fun j ↦ (SimplicialMap.inclusion_apply _ (g j)).symm) (hLK hL))

/-- Under `[DecidableEq ι]`, `barycentricSubdivisionChainMap` agrees on inclusions. -/
theorem barycentricSubdivisionChainMap_includeSubcomplex_eq_barycentricSubdivisionMap
    [DecidableEq ι] {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) (p : ℕ)
    (c : L.OrientedChain p) : barycentricSubdivisionChainMap K p (includeSubcomplex hLK p c) =
      simplicialMapOrientedChain (barycentricSubdivisionMap (SimplicialMap.inclusion (show
        L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex from hLK))) p
        (barycentricSubdivisionChainMap L p c) := by
  rw [← simplicialMapOrientedChain_inclusion, ← barycentricSubdivisionChainMap_naturality_apply]

end SubdivisionSubcomplex

/-! ### 6. Explicit `Δ^2` 6-Triangle Witness -/

section TwoSimplexWitness

/-- Explicit `Δ^2` `6`-triangle witness on `⊤ : AbstractSimplicialComplex (Fin 3)`. -/
theorem twoSimplex_subdivisionBoundary_witness : let Δ2 : AbstractSimplicialComplex (Fin 3) := ⊤
    let σ : Δ2.OrientedSimplex 2 :=
      OrientedSimplex.ofTuple Δ2 id Function.injective_id (Finset.univ_nonempty.image _)
    let o : SimplexOrdering σ.face.1.1 2 := SimplexOrdering.ofEmbedding ⟨id, Function.injective_id⟩
    let sdσ : (sdK Δ2).OrientedChain 2 := barycentricSubdivisionChainMap Δ2 2 (elementaryChain σ)
    (sdσ.support.image OrientedSimplex.face).card = 6 ∧
      (∀ ω : (sdK Δ2).OrientationChoice 2, (orientedChainEquivFinsupp ω sdσ).support.card = 6) ∧
      (Function.Injective (sdFlagSimplex Δ2 σ.face o) ∧ ∀ π : Equiv.Perm (Fin 3),
        sdσ (sdFlagSimplex Δ2 σ.face o π) = (Equiv.Perm.sign π : ℤ)) ∧ sdσ ≠ 0 ∧
      orientedBoundaryLinearMap (sdK Δ2) 1 sdσ = barycentricSubdivisionChainMap Δ2 1
        (orientedBoundaryLinearMap Δ2 1 (elementaryChain σ)) ∧
      orientedBoundaryLinearMap (sdK Δ2) 0 (orientedBoundaryLinearMap (sdK Δ2) 1 sdσ) = 0 := by
  intro Δ2 σ o sdσ
  have hsd : sdσ = orientedSubdivisionOrdering Δ2 σ.face o :=
    barycentricSubdivisionChainMap_elementaryChain_ofOrdering Δ2 σ.face o
  exact ⟨by rw [hsd, card_image_face_support_orientedSubdivisionOrdering]; decide,
    fun ω ↦ by rw [hsd, card_support_orientedChainEquivFinsupp_orientedSubdivisionOrdering]; decide,
    ⟨sdFlagSimplex_injective Δ2 σ.face o, fun π ↦ by
      rw [hsd, orientedSubdivisionOrdering_apply_sdFlagSimplex]⟩,
    by rw [hsd]; exact orientedSubdivisionOrdering_ne_zero Δ2 σ.face o,
    orientedBoundaryLinearMap_barycentricSubdivisionChainMap Δ2 1 (elementaryChain σ),
    orientedBoundary_orientedBoundary_barycentricSubdivision Δ2 0 (elementaryChain σ)⟩

end TwoSimplexWitness

end AlgebraicTopology.SubdivEdgePathDGInterop
