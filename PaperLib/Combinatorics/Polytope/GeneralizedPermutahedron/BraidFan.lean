module

public import PaperLib.Combinatorics.Polytope.GeneralizedPermutahedron.Basic
public import PaperLib.Geometry.Convex.PolyhedralFan.Basic

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Geometry.Convex.Cone.Face.Finite

/-!
# Standard Permutohedron, Reduced Braid Arrangement Fan, and Normal Fan

Foundational geometry of the standard permutohedron `Π_n`, total-preorder cones, quotient Weyl
chambers, the reduced braid arrangement fan `braidFan V` in `BraidQuotient V`, and the
identification of `braidFan (Fin n)` with the reduced normal fan of `Π_n`:

- **Standard permutohedron (`PaperLib.GeneralizedPermutahedron.permutohedron`)**:
  vertices `permVertex σ = (σ(0) + 1, ..., σ(n - 1) + 1)`, injectivity on `Equiv.Perm (Fin n)`,
  constant coordinate sum `n * (n + 1) / 2`, polytopality, convexity, compactness, and nonemptiness.
- **Total-preorder cones, quotient Weyl chambers, and quotient basis**:
  `preorderCone R`, `quotWeylChamber σ`, conic hull of projected ray generators, linear
  independence and `ℝ`-basis `quotBraidRayGenBasis σ` of `BraidQuotient V`, and simpliciality
  of every quotient Weyl chamber.
- **Reduced braid arrangement fan (`PaperLib.GeneralizedPermutahedron.braidFan`)**:
  `Convex.PolyhedralFan (BraidQuotient V)` of quotient total-preorder cones, subset-of-rays
  characterization, maximality of quotient Weyl chambers (`isMaximal_quotWeylChamber_braidFan`),
  completeness (`isComplete_braidFan`), and simpliciality (`isSimplicial_braidFan`).
- **Normal fan of the standard permutohedron**:
  vertex normal cones `Convex.normalCone (permutohedron n) {permVertex σ⁻¹} = weylChamber σ`
  (`normalCone_permutohedron_permVertex`) and exact identification of the cones of
  `braidFan (Fin n)` with the quotient normal cones of nonempty faces of `permutohedron n`
  (`mem_braidFan_cones_iff_exists_normalPointedCone_permutohedron`).

## Main definitions

- `PaperLib.GeneralizedPermutahedron.permVertex`,
  `PaperLib.GeneralizedPermutahedron.permutohedron`
- `PaperLib.GeneralizedPermutahedron.preorderCone`,
  `PaperLib.GeneralizedPermutahedron.quotWeylChamber`,
  `PaperLib.GeneralizedPermutahedron.quotBraidRayGenBasis`,
  `PaperLib.GeneralizedPermutahedron.braidFan`

## Main results

- `PaperLib.GeneralizedPermutahedron.permVertex_injective`,
  `PaperLib.GeneralizedPermutahedron.sum_permVertex`,
  `PaperLib.GeneralizedPermutahedron.isPolytope_permutohedron`,
  `PaperLib.GeneralizedPermutahedron.sum_eq_of_mem_permutohedron`
- `PaperLib.GeneralizedPermutahedron.quotWeylChamber_eq_hull_braidRayGen`,
  `PaperLib.GeneralizedPermutahedron.linearIndependent_quot_braidRayGen`,
  `PaperLib.GeneralizedPermutahedron.quotBraidRayGenBasis_apply`,
  `PaperLib.GeneralizedPermutahedron.isSimplicial_quotWeylChamber`
- `PaperLib.GeneralizedPermutahedron.quotWeylChamber_mem_braidFan`,
  `PaperLib.GeneralizedPermutahedron.mem_braidFan_cones_iff_exists_subset_braidRayGen`,
  `PaperLib.GeneralizedPermutahedron.isMaximal_quotWeylChamber_braidFan`,
  `PaperLib.GeneralizedPermutahedron.isComplete_braidFan`,
  `PaperLib.GeneralizedPermutahedron.isSimplicial_braidFan`
- `PaperLib.GeneralizedPermutahedron.normalCone_permutohedron_permVertex`,
  `PaperLib.GeneralizedPermutahedron.normalPointedCone_permutohedron_map_mem_braidFan`,
  `PaperLib.GeneralizedPermutahedron.mem_braidFan_cones_iff_exists_normalPointedCone_permutohedron`

## References

- J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*, Combinatorial
  Optimization - Eureka, You Shrink! (2003), DOI: 10.1007/3-540-36478-1_2
- S. Fujishige, *Submodular Functions and Optimization*, Elsevier (2005),
  DOI: 10.1016/s0167-5060(05)x8001-3
- A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN (2009),
  DOI: 10.1093/imrn/rnn153
- M. Aguiar and F. Ardila, *Hopf Monoids and Generalized Permutahedra*, Mem. Amer. Math. Soc.
  (2023), DOI: 10.1090/memo/1437
-/

public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.GeneralizedPermutahedron

/-! ### 1. Standard permutohedron `Π_n` -/

section Permutohedron

/-- Permutohedron vertex `v^{(σ)} = (σ(0) + 1, ..., σ(n - 1) + 1) ∈ EuclideanSpace ℝ (Fin n)`
associated with a permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose] def permVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ ((σ i : ℕ) + 1 : ℝ))

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.permVertex`. -/
theorem permVertex_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permVertex σ = WithLp.toLp 2 (fun i : Fin n ↦ ((σ i : ℕ) + 1 : ℝ)) := rfl

/-- Coordinatewise evaluation of `PaperLib.GeneralizedPermutahedron.permVertex`. -/
@[simp, grind =]
theorem permVertex_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permVertex σ i = ((σ i : ℕ) + 1 : ℝ) := rfl

/-- `permVertex` is injective on `Equiv.Perm (Fin n)`. -/
theorem permVertex_injective (n : ℕ) :
    Function.Injective (permVertex (n := n)) := by
  intro σ τ h; ext i
  have hi : permVertex σ i = permVertex τ i := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h
  simp only [permVertex_apply] at hi
  exact Nat.cast_injective (R := ℝ) (add_left_injective (1 : ℝ) hi)

/-- Coordinate sum of `permVertex σ` equals `n * (n + 1) / 2`. -/
theorem sum_permVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, permVertex σ i = (n : ℝ) * (n + 1) / 2 := by
  have hcomp : ∑ i : Fin n, (((σ i : ℕ) : ℝ) + 1) = ∑ i : Fin n, ((i : ℕ) : ℝ) + n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact congrArg (· + (n : ℝ)) (Equiv.sum_comp σ fun i : Fin n ↦ ((i : ℕ) : ℝ))
  have hnat : (2 : ℝ) * ∑ i : Fin n, ((i : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hsum : 2 * ∑ i : Fin n, (i : ℕ) = n * (n - 1) := by
      have h1 : ∑ i : Fin n, (i : ℕ) = ∑ i ∈ Finset.range n, i := by
        simpa using Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n
      rw [h1, mul_comm]
      exact Finset.sum_range_id_mul_two n
    cases n with
    | zero => simp
    | succ m =>
      have hcast := congrArg (Nat.cast (R := ℝ)) hsum
      push_cast at hcast
      simpa [Nat.succ_sub_one, add_sub_cancel_right] using hcast
  simp only [permVertex_apply]
  linarith

/-- The standard permutohedron `Π_n = conv {v^{(σ)} | σ ∈ S_n} ⊂ EuclideanSpace ℝ (Fin n)`. -/
@[expose] def permutohedron (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (Set.range (permVertex (n := n)))

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.permutohedron`. -/
theorem permutohedron_def (n : ℕ) :
    permutohedron n = convexHull ℝ (Set.range (permVertex (n := n))) := rfl

/-- Every `permVertex σ` lies in `permutohedron n`. -/
theorem permVertex_mem_permutohedron {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permVertex σ ∈ permutohedron n :=
  subset_convexHull ℝ _ ⟨σ, rfl⟩

/-- `permutohedron n` is a convex polytope. -/
theorem isPolytope_permutohedron (n : ℕ) : Convex.IsPolytope (permutohedron n) := by
  classical
  refine ⟨Finset.univ.image (permVertex (n := n)), ?_⟩
  rw [permutohedron_def, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- `permutohedron n` is convex. -/
theorem convex_permutohedron (n : ℕ) : Convex ℝ (permutohedron n) :=
  (isPolytope_permutohedron n).convex

/-- `permutohedron n` is compact. -/
theorem isCompact_permutohedron (n : ℕ) : IsCompact (permutohedron n) :=
  (isPolytope_permutohedron n).isCompact

/-- `permutohedron n` is nonempty. -/
theorem permutohedron_nonempty (n : ℕ) : (permutohedron n).Nonempty :=
  ⟨permVertex (Equiv.refl (Fin n)), permVertex_mem_permutohedron _⟩

/-- Every point of `permutohedron n` has coordinate sum `n * (n + 1) / 2`. -/
theorem sum_eq_of_mem_permutohedron {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ permutohedron n) :
    ∑ i : Fin n, x i = (n : ℝ) * (n + 1) / 2 := by
  let f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ := (innerSL ℝ (allOnes (Fin n))).toAffineMap
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) | f y = (n : ℝ) * (n + 1) / 2} :=
    (convex_singleton _).affine_preimage f
  have hsub : Set.range (permVertex (n := n)) ⊆
      {y : EuclideanSpace ℝ (Fin n) | f y = (n : ℝ) * (n + 1) / 2} := by
    rintro _ ⟨σ, rfl⟩
    simpa [f] using sum_permVertex σ
  simpa [f] using convexHull_min hsub hconv hx

end Permutohedron

/-! ### 2. Total-preorder cones, quotient Weyl chambers, and the reduced braid fan -/

section BraidFan

/-- Cone of vectors in `EuclideanSpace ℝ V` respecting a relation `R : V → V → Prop`. -/
@[expose] def preorderCone {V : Type*} (R : V → V → Prop) :
    PointedCone ℝ (EuclideanSpace ℝ V) where
  carrier := {y | ∀ u v, R u v → y u ≤ y v}
  zero_mem' _ _ _ := le_rfl
  add_mem' hx hy u v huv := add_le_add (hx u v huv) (hy u v huv)
  smul_mem' c _ hy u v huv := mul_le_mul_of_nonneg_left (hy u v huv) c.2

/-- Membership characterization for `PaperLib.GeneralizedPermutahedron.preorderCone`. -/
@[grind =]
theorem mem_preorderCone_iff {V : Type*} {R : V → V → Prop} {y : EuclideanSpace ℝ V} :
    y ∈ preorderCone R ↔ ∀ u v, R u v → y u ≤ y v := Iff.rfl

/-- `linealitySpan V` is contained in `preorderCone R` for every relation `R`. -/
theorem linealitySpan_le_preorderCone {V : Type*} (R : V → V → Prop) :
    linealitySpan V ≤ preorderCone R := by
  intro y hy u v _
  obtain ⟨c, rfl⟩ := mem_linealitySpan_iff.mp hy
  simp

private lemma braidQuotientMk_allOnes (V : Type*) :
    braidQuotientMk V (allOnes V) = 0 := by
  rw [braidQuotientMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mem_linealitySpan_iff.mpr ⟨1, one_smul _ _⟩

private lemma comap_map_braidQuotientMk_eq_self {V : Type*}
    {C : PointedCone ℝ (EuclideanSpace ℝ V)} (hlin : linealitySpan V ≤ C) :
    (C.map (braidQuotientMk V)).comap (braidQuotientMk V) = C := by
  ext y
  simp only [PointedCone.mem_comap, PointedCone.mem_map]
  refine ⟨?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
  rintro ⟨x, hx, hxy⟩
  obtain ⟨c, hc⟩ := braidQuotientMk_eq_iff.mp hxy
  have heq : y = x + (-c) • allOnes V := by
    rw [neg_smul, ← hc]; abel
  rw [heq]
  exact C.add_mem hx (hlin (mem_linealitySpan_iff.mpr ⟨-c, rfl⟩))

private lemma map_braidQuotientMk_inf {V : Type*}
    {C₁ C₂ : PointedCone ℝ (EuclideanSpace ℝ V)} (h₁ : linealitySpan V ≤ C₁) :
    (C₁ ⊓ C₂).map (braidQuotientMk V) =
      C₁.map (braidQuotientMk V) ⊓ C₂.map (braidQuotientMk V) := by
  ext q
  simp only [PointedCone.mem_map, Submodule.mem_inf]
  refine ⟨fun ⟨y, ⟨hy₁, hy₂⟩, hyq⟩ ↦ ⟨⟨y, hy₁, hyq⟩, ⟨y, hy₂, hyq⟩⟩, ?_⟩
  rintro ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, h21⟩⟩
  obtain ⟨c, hc⟩ := braidQuotientMk_eq_iff.mp h21
  have hy₂_mem : y₂ ∈ C₁ := by
    have heq : y₂ = y₁ + c • allOnes V := by rw [← hc]; abel
    rw [heq]
    exact C₁.add_mem hy₁ (h₁ (mem_linealitySpan_iff.mpr ⟨c, rfl⟩))
  exact ⟨y₂, ⟨hy₂_mem, hy₂⟩, h21⟩

/-- Quotient Weyl chamber `C_σ / ℝ · 1` in `BraidQuotient V`. -/
@[expose] def quotWeylChamber {V : Type*} {n : ℕ} (σ : Fin n ≃ V) :
    PointedCone ℝ (BraidQuotient V) :=
  (weylChamberPointedCone σ).map (braidQuotientMk V)

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.quotWeylChamber`. -/
theorem quotWeylChamber_def {V : Type*} {n : ℕ} (σ : Fin n ≃ V) :
    quotWeylChamber σ = (weylChamberPointedCone σ).map (braidQuotientMk V) := rfl

/-- Membership in `quotWeylChamber σ`. -/
@[simp, grind =]
theorem mem_quotWeylChamber_iff {V : Type*} {n : ℕ} {σ : Fin n ≃ V} {y : EuclideanSpace ℝ V} :
    braidQuotientMk V y ∈ quotWeylChamber σ ↔ y ∈ weylChamber σ := by
  rw [quotWeylChamber_def, PointedCone.mem_map]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
  obtain ⟨c, hc⟩ := braidQuotientMk_eq_iff.mp hxy
  have heq : y = x + (-c) • allOnes V := by rw [neg_smul, ← hc]; abel
  rw [heq]
  exact (weylChamberPointedCone σ).add_mem hx (smul_allOnes_mem_weylChamber σ (-c))

private lemma braidQuotientMk_eq_sum_braidRayGen {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V)
    (y : EuclideanSpace ℝ V) :
    braidQuotientMk V y =
      ∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) •
        braidQuotientMk V (braidRayGen σ k) := by
  have hcongr := congrArg (braidQuotientMk V) (eq_sum_braidRayGen_add_smul_allOnes σ y)
  rw [map_add, map_sum, map_smul, braidQuotientMk_allOnes, smul_zero, add_zero] at hcongr
  simpa only [map_smul] using hcongr

/-- `quotWeylChamber σ` equals the conic hull of the projected ray generators `braidRayGen σ`. -/
theorem quotWeylChamber_eq_hull_braidRayGen {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V) :
    quotWeylChamber σ = PointedCone.hull ℝ
      (Set.range fun k : Fin m ↦ braidQuotientMk V (braidRayGen σ k)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    change braidQuotientMk V y ∈ _
    rw [braidQuotientMk_eq_sum_braidRayGen σ y]
    refine Submodule.sum_mem _ fun k _ ↦
      PointedCone.smul_mem _ (sub_nonneg.mpr (hy (Fin.castSucc_le_succ k)))
        (PointedCone.subset_hull ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact mem_quotWeylChamber_iff.mpr (braidRayGen_mem_weylChamber σ k)

/-- Linear independence of the projected ray generators `k ↦ braidQuotientMk V (braidRayGen σ k)` in
`BraidQuotient V`. -/
theorem linearIndependent_quot_braidRayGen {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V) :
    LinearIndependent ℝ (fun k : Fin m ↦ braidQuotientMk V (braidRayGen σ k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmem : ∑ k : Fin m, c k • braidRayGen σ k ∈ linealitySpan V := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change braidQuotientMk V (∑ k : Fin m, c k • braidRayGen σ k) = 0
    simpa only [map_sum, map_smul] using hc
  obtain ⟨a, ha⟩ := mem_linealitySpan_iff.mp hmem
  have hsum : ∑ i : Fin (m + 1),
      (Fin.snoc c (-a) : Fin (m + 1) → ℝ) i •
        (Fin.snoc (fun k : Fin m ↦ braidRayGen σ k) (allOnes V) :
          Fin (m + 1) → EuclideanSpace ℝ V) i = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_smul, ← ha]
    abel
  have hli := Fintype.linearIndependent_iff.mp
    (linearIndependent_braidRayGen_snoc_allOnes σ) (Fin.snoc c (-a)) hsum
  intro k
  simpa using hli k.castSucc

/-- The projected ray generators `[u^{(σ,0)}], ..., [u^{(σ,m-1)}]` form an `ℝ`-basis of
`BraidQuotient V`. -/
@[expose] noncomputable def quotBraidRayGenBasis {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V) :
    Module.Basis (Fin m) ℝ (BraidQuotient V) :=
  Module.Basis.mk (linearIndependent_quot_braidRayGen σ) (by
    intro q _
    obtain ⟨y, rfl⟩ := braidQuotientMk_surjective V q
    rw [braidQuotientMk_eq_sum_braidRayGen σ y]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- Evaluation of the quotient basis `quotBraidRayGenBasis σ`. -/
@[simp, grind =]
theorem quotBraidRayGenBasis_apply {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V) (k : Fin m) :
    quotBraidRayGenBasis σ k = braidQuotientMk V (braidRayGen σ k) := by
  simp [quotBraidRayGenBasis]

/-- Every quotient Weyl chamber `quotWeylChamber σ` is a simplicial cone in `BraidQuotient V`. -/
theorem isSimplicial_quotWeylChamber {V : Type*} {n : ℕ} (σ : Fin n ≃ V) :
    (quotWeylChamber σ).IsSimplicial := by
  cases n with
  | zero =>
    have hbot : quotWeylChamber σ = ⊥ := by
      refine le_antisymm ?_ bot_le
      rintro _ ⟨y, -, rfl⟩
      have h0 : y = 0 := by ext v; exact (σ.symm v).elim0
      simp [h0]
    rw [hbot]
    exact ⟨∅, Set.finite_empty, linearIndepOn_empty ℝ id, by simp⟩
  | succ m =>
    rw [quotWeylChamber_eq_hull_braidRayGen σ]
    exact PointedCone.IsSimplicial.hull (Set.finite_range _)
      (linearIndependent_quot_braidRayGen σ).linearIndepOn_id

private lemma braidRayGen_finCongr {V : Type*} {n m : ℕ} (h : n = m) (σ : Fin n ≃ V)
    (k : Fin (n - 1)) :
    braidRayGen ((finCongr h).symm.trans σ) (Fin.cast (by rw [h]) k) =
      braidRayGen σ k := by
  subst h
  simp only [finCongr_refl, Equiv.refl_symm, Equiv.refl_trans]
  exact congrArg (braidRayGen σ) (Fin.ext rfl)

private lemma exists_equiv_monotone {V : Type*} [Fintype V] (y : EuclideanSpace ℝ V) :
    ∃ σ : Fin (Fintype.card V) ≃ V, Monotone (y ∘ σ) := by
  let e := (Fintype.equivFin V).symm
  exact ⟨(Tuple.sort (y ∘ e)).trans e, Tuple.monotone_sort (y ∘ e)⟩

private lemma preorderCone_isFaceOf_of_isTotal {V : Type*} {R₁ R₂ : V → V → Prop}
    (hR₁ : ∀ u v, R₁ u v ∨ R₁ v u) :
    (preorderCone R₁ ⊓ preorderCone R₂).IsFaceOf (preorderCone R₁) := by
  refine ⟨inf_le_left, fun {x y a} hx hy ha hxy ↦ ⟨hx, fun u v huv ↦ ?_⟩⟩
  rcases hR₁ u v with h12 | h21
  · exact hx u v h12
  · have hxy' := hxy.2 u v huv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hxy'
    have _hx21 := hx v u h21
    have hy21 := hy v u h21
    nlinarith

private lemma map_braidQuotientMk_weylChamber_eq_hull {V : Type*} {m : ℕ}
    (σ : Fin (m + 1) ≃ V) (J : Finset (Fin m)) (C : PointedCone ℝ (EuclideanSpace ℝ V))
    (hC : (C : Set (EuclideanSpace ℝ V)) =
      {y : EuclideanSpace ℝ V | y ∈ weylChamber σ ∧
        ∀ k : Fin m, k ∉ J → y (σ k.succ) = y (σ k.castSucc)}) :
    C.map (braidQuotientMk V) =
      PointedCone.hull ℝ
        ((fun k : Fin m ↦ braidQuotientMk V (braidRayGen σ k)) '' (J : Set (Fin m))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ weylChamber σ ∧ ∀ k : Fin m, k ∉ J → y (σ k.succ) = y (σ k.castSucc) :=
      (Set.ext_iff.mp hC y).mp hy
    have hq : braidQuotientMk V y =
        ∑ k ∈ J, (y (σ k.succ) - y (σ k.castSucc)) •
          braidQuotientMk V (braidRayGen σ k) := by
      rw [braidQuotientMk_eq_sum_braidRayGen σ y]
      refine (Finset.sum_subset (Finset.subset_univ J) fun k _ hkJ ↦ ?_).symm
      simp [hy'.2 k hkJ]
    change braidQuotientMk V y ∈ _
    rw [hq]
    refine Submodule.sum_mem _ fun k hkJ ↦
      PointedCone.smul_mem _ (sub_nonneg.mpr (hy'.1 (Fin.castSucc_le_succ k)))
        (PointedCone.subset_hull ⟨k, hkJ, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hkJ, rfl⟩
    refine ⟨braidRayGen σ k, ?_, rfl⟩
    change braidRayGen σ k ∈ (C : Set (EuclideanSpace ℝ V))
    rw [hC]
    refine ⟨braidRayGen_mem_weylChamber σ k, fun j hjJ ↦ ?_⟩
    have hne : j ≠ k := fun h ↦ hjJ (h ▸ hkJ)
    simp only [braidRayGen_sigma, Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl

private lemma exists_perm_subset_preorderCone_eq {V : Type*} [Fintype V] (R : V → V → Prop)
    (hrefl : ∀ u, R u u) (htrans : ∀ u v w, R u v → R v w → R u w)
    (htot : ∀ u v, R u v ∨ R v u) :
    ∃ (σ : Fin (Fintype.card V) ≃ V) (J : Finset (Fin (Fintype.card V - 1))),
      (preorderCone R).map (braidQuotientMk V) =
        PointedCone.hull ℝ ((fun k ↦ braidQuotientMk V (braidRayGen σ k)) '' (J : Set _)) := by
  classical
  let score : V → ℕ := fun v ↦ (Finset.univ.filter fun u ↦ R u v).card
  have hscore_iff (u v : V) : R u v ↔ score u ≤ score v := by
    refine ⟨fun huv ↦ Finset.card_le_card fun w hw ↦ ?_, fun hle ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact htrans w u v hw huv
    · rcases htot u v with huv | hvu
      · exact huv
      · by_contra hnuv
        have hss : Finset.univ.filter (fun w ↦ R w v) ⊂ Finset.univ.filter (fun w ↦ R w u) := by
          rw [Finset.ssubset_iff_of_subset fun w hw ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact htrans w v u hw hvu]
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hrefl u⟩, fun hu ↦ ?_⟩
          exact hnuv (Finset.mem_filter.mp hu).2
        exact (Finset.card_lt_card hss).not_ge hle
  let σ : Fin (Fintype.card V) ≃ V :=
    (Tuple.sort (score ∘ (Fintype.equivFin V).symm)).trans (Fintype.equivFin V).symm
  have hmono : Monotone (score ∘ σ) := Tuple.monotone_sort (score ∘ (Fintype.equivFin V).symm)
  cases hn : Fintype.card V with
  | zero =>
    refine ⟨(finCongr hn).symm.trans σ, ∅, ?_⟩
    have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
    refine le_antisymm ?_ bot_le
    rintro _ ⟨y, -, rfl⟩
    have hy0 : y = 0 := by ext v; exact hV.elim v
    simp [hy0]
  | succ m =>
    let σ' : Fin (m + 1) ≃ V := (finCongr hn).symm.trans σ
    have hmono' : Monotone (score ∘ σ') := fun i j hij ↦
      hmono (show (finCongr hn).symm i ≤ (finCongr hn).symm j from
        Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij))
    let J : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ ¬ R (σ' k.succ) (σ' k.castSucc)
    have hpre : (preorderCone R : Set (EuclideanSpace ℝ V)) =
        {y : EuclideanSpace ℝ V | y ∈ weylChamber σ' ∧
          ∀ k : Fin m, k ∉ J → y (σ' k.succ) = y (σ' k.castSucc)} := by
      ext y
      simp only [SetLike.mem_coe, mem_preorderCone_iff, Set.mem_ofPred_eq, mem_weylChamber_iff, J,
        Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      constructor
      · intro hy
        refine ⟨fun i j hij ↦ hy _ _ ((hscore_iff _ _).mpr (hmono' hij)), fun k hR ↦ ?_⟩
        exact le_antisymm (hy _ _ hR)
          (hy _ _ ((hscore_iff _ _).mpr (hmono' (Fin.castSucc_le_succ k))))
      · rintro ⟨hyw, hyeq⟩ u v huv
        obtain ⟨i, rfl⟩ := σ'.surjective u
        obtain ⟨j, rfl⟩ := σ'.surjective v
        rcases le_total i j with hij | hji
        · exact hyw hij
        · have hsc_le : score (σ' j) ≤ score (σ' i) := hmono' hji
          have hsc_ge : score (σ' i) ≤ score (σ' j) := (hscore_iff _ _).mp huv
          have hsc_eq : score (σ' j) = score (σ' i) := le_antisymm hsc_le hsc_ge
          have hstep : ∀ (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m), a ≤ b →
              score (σ' ⟨b, Nat.lt_succ_of_le hb⟩) = score (σ' ⟨a, Nat.lt_succ_of_le ha⟩) →
              y (σ' ⟨b, Nat.lt_succ_of_le hb⟩) = y (σ' ⟨a, Nat.lt_succ_of_le ha⟩) := by
            intro a b ha hb hab
            induction b with
            | zero =>
              intro _
              have ha0 : a = 0 := Nat.le_zero.mp hab
              subst ha0; rfl
            | succ b' ih =>
              intro hscb
              rcases eq_or_lt_of_le hab with rfl | hlt
              · rfl
              · have hle' : a ≤ b' := Nat.lt_succ_iff.mp hlt
                have hb'_lt : b' < m := hb
                have hb' : b' ≤ m := hb'_lt.le
                have hsc_mid : score (σ' ⟨b', Nat.lt_succ_of_le hb'⟩) =
                    score (σ' ⟨a, Nat.lt_succ_of_le ha⟩) := by
                  have h1 : score (σ' ⟨a, Nat.lt_succ_of_le ha⟩) ≤
                      score (σ' ⟨b', Nat.lt_succ_of_le hb'⟩) := hmono' hle'
                  have h2 : score (σ' ⟨b', Nat.lt_succ_of_le hb'⟩) ≤
                      score (σ' ⟨b' + 1, Nat.lt_succ_of_le hb⟩) :=
                    hmono' (Fin.le_iff_val_le_val.mpr (Nat.le_succ b'))
                  omega
                have hRstep : R (σ' (⟨b', hb'_lt⟩ : Fin m).succ)
                    (σ' (⟨b', hb'_lt⟩ : Fin m).castSucc) :=
                  (hscore_iff _ _).mpr (by
                    change score (σ' ⟨b' + 1, Nat.lt_succ_of_le hb⟩) ≤
                      score (σ' ⟨b', Nat.lt_succ_of_le hb'⟩)
                    rw [hscb, hsc_mid])
                exact (hyeq ⟨b', hb'_lt⟩ hRstep).trans (ih hb' hle' hsc_mid)
          have hji_eq := hstep j.val i.val (Nat.le_of_lt_succ j.isLt)
            (Nat.le_of_lt_succ i.isLt) hji hsc_eq.symm
          exact le_of_eq (by simpa using hji_eq)
    exact ⟨σ', J, map_braidQuotientMk_weylChamber_eq_hull σ' J (preorderCone R) hpre⟩

private lemma hull_subset_braidRayGen_eq_preorderCone {V : Type*} {m : ℕ}
    (σ : Fin (m + 1) ≃ V) (J : Finset (Fin m)) :
    ∃ R : V → V → Prop, (∀ u, R u u) ∧ (∀ u v w, R u v → R v w → R u w) ∧
      (∀ u v, R u v ∨ R v u) ∧
      PointedCone.hull ℝ
        ((fun k : Fin m ↦ braidQuotientMk V (braidRayGen σ k)) '' (J : Set (Fin m))) =
        (preorderCone R).map (braidQuotientMk V) := by
  classical
  let block : V → ℕ := fun v ↦ (J.filter fun k : Fin m ↦ k.val < (σ.symm v).val).card
  let R : V → V → Prop := fun u v ↦ block u ≤ block v
  refine ⟨R, fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans, fun u v ↦ le_total _ _, ?_⟩
  have hmono_block : Monotone (block ∘ σ) := fun i j hij ↦ by
    refine Finset.card_le_card fun k hk ↦ ?_
    simp only [Finset.mem_filter, Equiv.symm_apply_apply] at hk ⊢
    exact ⟨hk.1, hk.2.trans_le (Fin.le_iff_val_le_val.mp hij)⟩
  have hblock_step (k : Fin m) : block (σ k.castSucc) = block (σ k.succ) ↔ k ∉ J := by
    have hsub : J.filter (fun j : Fin m ↦ j.val < k.val) ⊆
        J.filter (fun j : Fin m ↦ j.val < k.val + 1) := fun j hj ↦ by
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩
    constructor
    · intro heq hkJ
      have hss : J.filter (fun j : Fin m ↦ j.val < k.val) ⊂
          J.filter (fun j : Fin m ↦ j.val < k.val + 1) := by
        rw [Finset.ssubset_iff_of_subset hsub]
        refine ⟨k, Finset.mem_filter.mpr ⟨hkJ, Nat.lt_succ_self _⟩, fun hk ↦ ?_⟩
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp hk).2
      have hlt := Finset.card_lt_card hss
      simp only [block, Equiv.symm_apply_apply, Fin.val_castSucc, Fin.val_succ] at heq
      omega
    · intro hkJ
      have hfeq : J.filter (fun j : Fin m ↦ j.val < k.val) =
          J.filter (fun j : Fin m ↦ j.val < k.val + 1) := by
        ext j
        simp only [Finset.mem_filter, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun ⟨hj1, hj2⟩ ↦ ⟨hj1, Or.inl hj2⟩, fun ⟨hj1, hj2⟩ ↦ ⟨hj1, hj2.elim id fun h ↦ by
          have : j = k := Fin.ext h
          exact False.elim (hkJ (this ▸ hj1))⟩⟩
      simpa [block, Fin.val_castSucc, Fin.val_succ] using congrArg Finset.card hfeq
  have hpre : (preorderCone R : Set (EuclideanSpace ℝ V)) =
      {y : EuclideanSpace ℝ V | y ∈ weylChamber σ ∧
        ∀ k : Fin m, k ∉ J → y (σ k.succ) = y (σ k.castSucc)} := by
    ext y
    simp only [SetLike.mem_coe, mem_preorderCone_iff, Set.mem_ofPred_eq, mem_weylChamber_iff]
    constructor
    · intro hy
      refine ⟨fun i j hij ↦ hy _ _ (hmono_block hij), fun k hkJ ↦ ?_⟩
      exact le_antisymm (hy _ _ (le_of_eq ((hblock_step k).mpr hkJ).symm))
        (hy _ _ (hmono_block (Fin.castSucc_le_succ k)))
    · rintro ⟨hyw, hyeq⟩ u v huv
      obtain ⟨i, rfl⟩ := σ.surjective u
      obtain ⟨j, rfl⟩ := σ.surjective v
      rcases le_total i j with hij | hji
      · exact hyw hij
      · have hbeq : block (σ j) = block (σ i) := le_antisymm (hmono_block hji) huv
        have hstep : ∀ (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m), a ≤ b →
            block (σ ⟨b, Nat.lt_succ_of_le hb⟩) = block (σ ⟨a, Nat.lt_succ_of_le ha⟩) →
            y (σ ⟨b, Nat.lt_succ_of_le hb⟩) = y (σ ⟨a, Nat.lt_succ_of_le ha⟩) := by
          intro a b ha hb hab
          induction b with
          | zero =>
            intro _
            have ha0 : a = 0 := Nat.le_zero.mp hab
            subst ha0; rfl
          | succ b' ih =>
            intro hbb
            rcases eq_or_lt_of_le hab with rfl | hlt
            · rfl
            · have hle' : a ≤ b' := Nat.lt_succ_iff.mp hlt
              have hb'_lt : b' < m := hb
              have hb' : b' ≤ m := hb'_lt.le
              have hmid : block (σ ⟨b', Nat.lt_succ_of_le hb'⟩) =
                  block (σ ⟨a, Nat.lt_succ_of_le ha⟩) := by
                have h1 : block (σ ⟨a, Nat.lt_succ_of_le ha⟩) ≤
                    block (σ ⟨b', Nat.lt_succ_of_le hb'⟩) := hmono_block hle'
                have h2 : block (σ ⟨b', Nat.lt_succ_of_le hb'⟩) ≤
                    block (σ ⟨b' + 1, Nat.lt_succ_of_le hb⟩) :=
                  hmono_block (Fin.le_iff_val_le_val.mpr (Nat.le_succ b'))
                omega
              have hnotJ : (⟨b', hb'_lt⟩ : Fin m) ∉ J :=
                (hblock_step ⟨b', hb'_lt⟩).mp (by
                  change block (σ ⟨b', Nat.lt_succ_of_le hb'⟩) =
                    block (σ ⟨b' + 1, Nat.lt_succ_of_le hb⟩)
                  rw [hbb, hmid])
              exact (hyeq ⟨b', hb'_lt⟩ hnotJ).trans (ih hb' hle' hmid)
        have hstep_ji := hstep j.val i.val (Nat.le_of_lt_succ j.isLt)
          (Nat.le_of_lt_succ i.isLt) hji hbeq.symm
        exact le_of_eq (by simpa using hstep_ji)
  exact (map_braidQuotientMk_weylChamber_eq_hull σ J (preorderCone R) hpre).symm

/-- The **braid arrangement fan** `F_{Π_V} / ℝ · 1` in `BraidQuotient V`, whose cones are the
quotient images of all total-preorder cones `preorderCone R`. -/
@[expose] def braidFan (V : Type*) [Fintype V] : Convex.PolyhedralFan (BraidQuotient V) where
  cones := {τ | ∃ R : V → V → Prop,
    (∀ u, R u u) ∧ (∀ u v w, R u v → R v w → R u w) ∧ (∀ u v, R u v ∨ R v u) ∧
      τ = (preorderCone R).map (braidQuotientMk V)}
  finite_cones := by
    let S : Set (V → V → Prop) :=
      {R | (∀ u, R u u) ∧ (∀ u v w, R u v → R v w → R u w) ∧ (∀ u v, R u v ∨ R v u)}
    have hfin : S.Finite := Set.toFinite S
    rw [show {τ : PointedCone ℝ (BraidQuotient V) | ∃ R : V → V → Prop,
        (∀ u, R u u) ∧ (∀ u v w, R u v → R v w → R u w) ∧ (∀ u v, R u v ∨ R v u) ∧
          τ = (preorderCone R).map (braidQuotientMk V)} =
        (fun R : V → V → Prop ↦ (preorderCone R).map (braidQuotientMk V)) '' S by
      ext τ; simp only [mem_ofPred_eq, Set.mem_image, S]
      exact ⟨fun ⟨R, h1, h2, h3, hEq⟩ ↦ ⟨R, ⟨h1, h2, h3⟩, hEq.symm⟩,
        fun ⟨R, ⟨h1, h2, h3⟩, hEq⟩ ↦ ⟨R, h1, h2, h3, hEq.symm⟩⟩]
    exact hfin.image _
  isFG := by
    classical
    rintro _ ⟨R, hr, ht, htot, rfl⟩
    obtain ⟨σ, J, hEq⟩ := exists_perm_subset_preorderCone_eq R hr ht htot
    rw [hEq]
    exact Submodule.fg_span (Set.Finite.image _ (Finset.finite_toSet J))
  salient := by
    rintro _ ⟨R, -, -, htot, rfl⟩
    rw [PointedCone.salient_iff_inter_neg_eq_singleton]
    ext q
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_neg, PointedCone.mem_map,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      have hx' : x ∈ preorderCone R := hx
      have hnx : -x ∈ preorderCone R := by
        rw [← map_neg] at hyx
        obtain ⟨c, hc⟩ := braidQuotientMk_eq_iff.mp hyx
        have heq : -x = y + (-c) • allOnes V := by
          have h1 : y + x = c • allOnes V := by simpa [sub_neg_eq_add] using hc
          calc -x = y - (y + x) := by abel
            _ = y - c • allOnes V := by rw [h1]
            _ = y + (-c) • allOnes V := by rw [neg_smul, sub_eq_add_neg]
        rw [heq]
        exact (preorderCone R).add_mem hy (linealitySpan_le_preorderCone R
          (mem_linealitySpan_iff.mpr ⟨-c, rfl⟩))
      change braidQuotientMk V x = braidQuotientMk V (0 : EuclideanSpace ℝ V)
      rw [braidQuotientMk_eq_iff]
      by_cases hV : Nonempty V
      · obtain ⟨v₀⟩ := hV
        refine ⟨x v₀, ?_⟩
        ext v
        have hconst : x v = x v₀ := by
          rcases htot v v₀ with h1 | h2
          · exact le_antisymm (hx' v v₀ h1) (by simpa using hnx v v₀ h1)
          · exact le_antisymm (by simpa using hnx v₀ v h2) (hx' v₀ v h2)
        simp [hconst]
      · rw [not_nonempty_iff] at hV
        refine ⟨0, by ext v; exact hV.elim v⟩
    · rintro rfl
      exact ⟨⟨(0 : EuclideanSpace ℝ V), (preorderCone R).zero_mem, map_zero _⟩,
        ⟨(0 : EuclideanSpace ℝ V), (preorderCone R).zero_mem, by simp⟩⟩
  mem_of_isFaceOf := by
    classical
    rintro _ τ ⟨R, hr, ht, htot, rfl⟩ hτ
    obtain ⟨σ, J, hEq⟩ := exists_perm_subset_preorderCone_eq R hr ht htot
    rw [hEq] at hτ
    have hτeq := hτ.eq_hull_inter_of_eq_hull rfl
    cases hn : Fintype.card V with
    | zero =>
      have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hR' : τ = (preorderCone (fun _ _ : V ↦ True)).map (braidQuotientMk V) := by
        refine le_antisymm ?_ ?_
        · rw [hτeq, Submodule.span_le]
          rintro _ ⟨⟨k, -, rfl⟩, -⟩
          exact False.elim (by have := k.isLt; omega)
        · rintro _ ⟨y, -, rfl⟩
          have hy0 : y = 0 := by ext v; exact hV.elim v
          simp [hy0]
      exact ⟨_, fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, fun _ _ ↦ Or.inl trivial, hR'⟩
    | succ m =>
      let σ' : Fin (m + 1) ≃ V := (finCongr hn).symm.trans σ
      have hm_eq : Fintype.card V - 1 = m := by rw [hn]; rfl
      let J' : Finset (Fin m) :=
        Finset.univ.filter fun k : Fin m ↦
          braidQuotientMk V (braidRayGen σ' k) ∈
            ((fun j : Fin (Fintype.card V - 1) ↦
              braidQuotientMk V (braidRayGen σ j)) '' (J : Set _)) ∩ (τ : Set _)
      have hJ'_eq : (fun k : Fin m ↦ braidQuotientMk V (braidRayGen σ' k)) '' (J' : Set _) =
          ((fun j : Fin (Fintype.card V - 1) ↦
            braidQuotientMk V (braidRayGen σ j)) '' (J : Set _)) ∩ (τ : Set _) := by
        ext q
        simp only [Set.mem_image, Finset.mem_coe, J', Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_inter_iff]
        refine ⟨fun ⟨_k, hk, hkq⟩ ↦ hkq ▸ hk, ?_⟩
        rintro ⟨⟨j, hj, rfl⟩, hqτ⟩
        let k : Fin m := Fin.cast hm_eq j
        have hray : braidQuotientMk V (braidRayGen σ' k) =
            braidQuotientMk V (braidRayGen σ j) :=
          congrArg (braidQuotientMk V) (braidRayGen_finCongr hn σ j)
        refine ⟨k, ⟨⟨j, hj, hray.symm⟩, ?_⟩, hray⟩
        rwa [hray]
      obtain ⟨R', hr', ht', htot', hR'⟩ := hull_subset_braidRayGen_eq_preorderCone σ' J'
      refine ⟨R', hr', ht', htot', ?_⟩
      rw [hτeq, ← hJ'_eq, hR']
  inf_isFaceOf_left := by
    rintro _ _ ⟨R₁, -, -, htot₁, rfl⟩ ⟨R₂, -, -, _htot₂, rfl⟩
    let C₁ := preorderCone R₁
    let C₂ := preorderCone R₂
    have hinf_eq : C₁.map (braidQuotientMk V) ⊓ C₂.map (braidQuotientMk V) =
        (C₁ ⊓ C₂).map (braidQuotientMk V) :=
      (map_braidQuotientMk_inf (linealitySpan_le_preorderCone R₁)).symm
    rw [hinf_eq, ← PointedCone.isFaceOf_comap_iff (braidQuotientMk_surjective V),
      comap_map_braidQuotientMk_eq_self (linealitySpan_le_preorderCone R₁),
      comap_map_braidQuotientMk_eq_self (by
        exact le_inf (linealitySpan_le_preorderCone R₁) (linealitySpan_le_preorderCone R₂))]
    exact preorderCone_isFaceOf_of_isTotal htot₁

/-- Membership characterization for `(braidFan V).cones`. -/
theorem mem_braidFan_cones_iff {V : Type*} [Fintype V] {τ : PointedCone ℝ (BraidQuotient V)} :
    τ ∈ (braidFan V).cones ↔ ∃ R : V → V → Prop,
      (∀ u, R u u) ∧ (∀ u v w, R u v → R v w → R u w) ∧ (∀ u v, R u v ∨ R v u) ∧
        τ = (preorderCone R).map (braidQuotientMk V) := Iff.rfl

/-- Every quotient Weyl chamber `quotWeylChamber σ` belongs to `(braidFan V).cones`. -/
theorem quotWeylChamber_mem_braidFan {V : Type*} [Fintype V] {n : ℕ} (σ : Fin n ≃ V) :
    quotWeylChamber σ ∈ (braidFan V).cones := by
  let R : V → V → Prop := fun u v ↦ (σ.symm u).val ≤ (σ.symm v).val
  refine ⟨R, fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans, fun u v ↦ le_total _ _, ?_⟩
  rw [quotWeylChamber_def]
  congr 1
  ext y
  simp only [mem_weylChamberPointedCone_iff, mem_preorderCone_iff, R]
  refine ⟨fun hy u v huv ↦ ?_, fun hy i j hij ↦ hy (σ i) (σ j) (by simpa using hij)⟩
  simpa using hy (Fin.le_iff_val_le_val.mpr huv)

/-- Every cone in `braidFan V` is spanned by a subset of `braidRayGen σ` for some `σ` when
`Fintype.card V = m + 1`. -/
theorem mem_braidFan_cones_iff_exists_subset_braidRayGen {V : Type*} [Fintype V] {m : ℕ}
    (hm : Fintype.card V = m + 1) {τ : PointedCone ℝ (BraidQuotient V)} :
    τ ∈ (braidFan V).cones ↔ ∃ (σ : Fin (m + 1) ≃ V) (J : Finset (Fin m)),
      τ = PointedCone.hull ℝ
        ((fun k : Fin m ↦ braidQuotientMk V (braidRayGen σ k)) '' (J : Set (Fin m))) := by
  constructor
  · rintro ⟨R, hr, ht, htot, rfl⟩
    obtain ⟨σ, J, hEq⟩ := exists_perm_subset_preorderCone_eq R hr ht htot
    let σ' : Fin (m + 1) ≃ V := (finCongr hm).symm.trans σ
    have hm_eq : Fintype.card V - 1 = m := by rw [hm]; rfl
    let J' : Finset (Fin m) := J.map ⟨Fin.cast hm_eq, Fin.cast_injective _⟩
    refine ⟨σ', J', ?_⟩
    rw [hEq]
    congr 1
    ext q
    simp only [Set.mem_image, Finset.mem_coe, J', Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Fin.cast hm_eq j, ⟨j, hj, rfl⟩,
        congrArg (braidQuotientMk V) (braidRayGen_finCongr hm σ j)⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, congrArg (braidQuotientMk V) (braidRayGen_finCongr hm σ j).symm⟩
  · rintro ⟨σ, J, rfl⟩
    obtain ⟨R, hr, ht, htot, hR⟩ := hull_subset_braidRayGen_eq_preorderCone σ J
    exact ⟨R, hr, ht, htot, hR⟩

/-- Every quotient Weyl chamber `quotWeylChamber σ` is a maximal cone of `braidFan V`. -/
theorem isMaximal_quotWeylChamber_braidFan {V : Type*} [Fintype V] {n : ℕ} (σ : Fin n ≃ V) :
    ∀ ⦃τ⦄, τ ∈ (braidFan V).cones → quotWeylChamber σ ≤ τ → τ = quotWeylChamber σ := by
  rintro _ ⟨R, hrefl, -, htot, rfl⟩ hle
  have hsub : weylChamberPointedCone σ ≤ preorderCone R := by
    intro y hy
    have hq : braidQuotientMk V y ∈ (preorderCone R).map (braidQuotientMk V) :=
      hle (mem_quotWeylChamber_iff.mpr hy)
    have hcomap : y ∈ ((preorderCone R).map (braidQuotientMk V)).comap (braidQuotientMk V) := hq
    rwa [comap_map_braidQuotientMk_eq_self (linealitySpan_le_preorderCone R)] at hcomap
  let x₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v : V ↦ ((σ.symm v : ℕ) : ℝ))
  have hx₀ : x₀ ∈ weylChamberPointedCone σ := fun i j hij ↦ by
    simp only [Function.comp_apply, x₀, Equiv.symm_apply_apply]
    exact Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hij)
  have hx₀R : x₀ ∈ preorderCone R := hsub hx₀
  have hR_le : preorderCone R ≤ weylChamberPointedCone σ := by
    intro z hz i j hij
    have hRij : R (σ i) (σ j) := by
      rcases htot (σ i) (σ j) with h | h
      · exact h
      · have hji := hx₀R (σ j) (σ i) h
        simp only [x₀, Equiv.symm_apply_apply, Nat.cast_le] at hji
        have heq : i = j := Fin.ext (le_antisymm (Fin.le_iff_val_le_val.mp hij) hji)
        exact heq ▸ hrefl (σ i)
    exact hz (σ i) (σ j) hRij
  exact le_antisymm (Submodule.map_mono hR_le) hle

/-- The braid arrangement fan `braidFan V` is complete. -/
theorem isComplete_braidFan (V : Type*) [Fintype V] : (braidFan V).IsComplete := by
  rw [Convex.PolyhedralFan.isComplete_iff]
  intro q
  obtain ⟨y, rfl⟩ := braidQuotientMk_surjective V q
  obtain ⟨σ, hσ⟩ := exists_equiv_monotone y
  exact ⟨quotWeylChamber σ, quotWeylChamber_mem_braidFan σ, mem_quotWeylChamber_iff.mpr hσ⟩

/-- The braid arrangement fan `braidFan V` is simplicial. -/
theorem isSimplicial_braidFan (V : Type*) [Fintype V] : (braidFan V).IsSimplicial := by
  intro τ hτ
  rw [mem_braidFan_cones_iff] at hτ
  obtain ⟨R, hr, ht, htot, rfl⟩ := hτ
  obtain ⟨σ, J, hEq⟩ := exists_perm_subset_preorderCone_eq R hr ht htot
  rw [hEq]
  by_cases hcard : Fintype.card V = 0
  · have hbot : PointedCone.hull ℝ ((fun k : Fin (Fintype.card V - 1) ↦
        braidQuotientMk V (braidRayGen σ k)) '' (J : Set _)) = ⊥ := by
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨k, _⟩ ↦
        False.elim (Nat.not_lt_zero k.val (by omega))) bot_le
    rw [hbot]
    exact ⟨∅, Set.finite_empty, linearIndepOn_empty ℝ id, by simp⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard
    let σ' : Fin (m + 1) ≃ V := (finCongr hm).symm.trans σ
    have hm_eq : Fintype.card V - 1 = m := by omega
    have hli : LinearIndepOn ℝ id
        ((fun k ↦ braidQuotientMk V (braidRayGen σ k)) '' (J : Set _)) := by
      have hli0 := (linearIndependent_quot_braidRayGen σ').linearIndepOn_id
      have himg : (fun k ↦ braidQuotientMk V (braidRayGen σ k)) '' (J : Set _) ⊆
          Set.range (fun k : Fin m ↦ braidQuotientMk V (braidRayGen σ' k)) := by
        rintro _ ⟨j, -, rfl⟩
        exact ⟨Fin.cast hm_eq j,
          congrArg (braidQuotientMk V) (braidRayGen_finCongr hm σ j).symm⟩
      exact hli0.mono himg
    exact PointedCone.IsSimplicial.hull (Set.Finite.image _ (Finset.finite_toSet J)) hli

end BraidFan

/-! ### 3. Normal fan of the standard permutohedron `Π_n` -/

section NormalFanPermutohedron

private lemma sum_range_card_le_sum (T : Finset ℕ) :
    ∑ i ∈ Finset.range T.card, i ≤ ∑ x ∈ T, x := by
  let R := Finset.range T.card
  let A := R \ T
  let B := T \ R
  have hcardR : R.card = T.card := Finset.card_range T.card
  have hcardAB : A.card = B.card := by
    have h1 : A.card + (R ∩ T).card = R.card := Finset.card_sdiff_add_card_inter R T
    have h2 : B.card + (T ∩ R).card = T.card := Finset.card_sdiff_add_card_inter T R
    rw [Finset.inter_comm] at h2
    omega
  have hmul : A.card * T.card = B.card * T.card := congrArg (· * T.card) hcardAB
  have hsumA : ∑ a ∈ A, a ≤ A.card * T.card := by
    calc ∑ a ∈ A, a ≤ ∑ _a ∈ A, T.card :=
          Finset.sum_le_sum fun a ha ↦ le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1)
      _ = A.card * T.card := by simp
  have hsumB : B.card * T.card ≤ ∑ b ∈ B, b := by
    calc B.card * T.card = ∑ _b ∈ B, T.card := by simp
      _ ≤ ∑ b ∈ B, b :=
          Finset.sum_le_sum fun b hb ↦ not_lt.mp (by
            simpa [R, Finset.mem_range] using (Finset.mem_sdiff.mp hb).2)
  have hdisjA : Disjoint A (R ∩ T) :=
    Finset.disjoint_left.mpr fun x hxA hxI ↦ (Finset.mem_sdiff.mp hxA).2 (Finset.mem_inter.mp hxI).2
  have hdisjB : Disjoint B (T ∩ R) :=
    Finset.disjoint_left.mpr fun x hxB hxI ↦ (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hxI).2
  have hsplitR : ∑ x ∈ A, x + ∑ x ∈ R ∩ T, x = ∑ x ∈ R, x := by
    rw [← Finset.sum_union hdisjA, Finset.sdiff_union_inter]
  have hsplitT : ∑ x ∈ B, x + ∑ x ∈ T ∩ R, x = ∑ x ∈ T, x := by
    rw [← Finset.sum_union hdisjB, Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at hsplitT
  change ∑ x ∈ R, x ≤ ∑ x ∈ T, x
  omega

private lemma inner_braidRayGen_eq_neg_sum {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (k : Fin m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k⟫ =
      -∑ i ∈ Finset.Iic k.castSucc, x (σ i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hcomp :
      ∑ v : Fin (m + 1),
          braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k v * x v =
        ∑ i : Fin (m + 1),
          braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k (σ i) * x (σ i) :=
    (Equiv.sum_comp σ fun v ↦
      braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k v * x v).symm
  rw [hcomp]
  have hterm (i : Fin (m + 1)) :
      braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k (σ i) * x (σ i) =
        if i ∈ Finset.Iic k.castSucc then -x (σ i) else 0 := by
    rw [braidRayGen_sigma]
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_neg_distrib]
  refine congrArg (fun s ↦ -∑ i ∈ s, x (σ i)) ?_
  ext i
  simp

private lemma inner_permVertex_braidRayGen_le {m : ℕ} (σ π : Equiv.Perm (Fin (m + 1)))
    (k : Fin m) :
    ⟪permVertex π, braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k⟫ ≤
      ⟪permVertex σ⁻¹, braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k⟫ := by
  rw [inner_braidRayGen_eq_neg_sum, inner_braidRayGen_eq_neg_sum, neg_le_neg_iff]
  have hinv (x : Fin (m + 1)) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x
  simp only [permVertex_apply, hinv, Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  let S : Finset (Fin (m + 1)) := Finset.Iic k.castSucc
  let f : Fin (m + 1) → ℕ := fun i ↦ (π (σ i) : ℕ)
  have hf_inj : Function.Injective f := fun i j hij ↦
    σ.injective (π.injective (Fin.ext hij))
  have hcardS : S.card = k.val + 1 := by
    simp [S, Fin.card_Iic]
  have hcardT : (S.image f).card = k.val + 1 := by
    rw [Finset.card_image_of_injective S hf_inj, hcardS]
  have hsum_img : ∑ i ∈ S, (π (σ i) : ℕ) = ∑ x ∈ S.image f, x :=
    (Finset.sum_image (f := id) fun _ _ _ _ h ↦ hf_inj h).symm
  have hsum_range : ∑ i ∈ S, (i : ℕ) = ∑ r ∈ Finset.range (k.val + 1), r := by
    let g : Fin (m + 1) → ℕ := Fin.val
    have hg_inj : Function.Injective g := Fin.val_injective
    have himg : S.image g = Finset.range (k.val + 1) := by
      ext r
      simp only [Finset.mem_image, S, Finset.mem_Iic, Finset.mem_range, g]
      refine ⟨fun ⟨i, hi, hir⟩ ↦ by rw [← hir]; exact Nat.lt_succ_of_le hi,
        fun hr ↦ ⟨⟨r, by omega⟩, Nat.le_of_lt_succ hr, rfl⟩⟩
    rw [← himg]
    exact (Finset.sum_image (f := id) fun _ _ _ _ h ↦ hg_inj h).symm
  have hnat : ∑ i ∈ S, (i : ℕ) ≤ ∑ i ∈ S, (π (σ i) : ℕ) := by
    rw [hsum_range, hsum_img, ← hcardT]
    exact sum_range_card_le_sum (S.image f)
  exact_mod_cast hnat

private lemma inner_permVertex_sub_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪permVertex σ⁻¹, y⟫ - ⟪permVertex (σ⁻¹.trans (Equiv.swap i j)), y⟫ =
      (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (y (σ j) - y (σ i)) := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [← inner_sub_left]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hcomp :
        ∑ v : Fin n, y v * (permVertex σ⁻¹ - permVertex (σ⁻¹.trans (Equiv.swap i j))) v =
          ∑ t : Fin n, y (σ t) *
            (permVertex σ⁻¹ (σ t) - permVertex (σ⁻¹.trans (Equiv.swap i j)) (σ t)) := by
      simpa [PiLp.sub_apply] using (Equiv.sum_comp σ fun v ↦
        y v * (permVertex σ⁻¹ v - permVertex (σ⁻¹.trans (Equiv.swap i j)) v)).symm
    rw [hcomp]
    have hinv (t : Fin n) : σ⁻¹ (σ t) = t := σ.symm_apply_apply t
    have hterm (t : Fin n) :
        y (σ t) * (permVertex σ⁻¹ (σ t) - permVertex (σ⁻¹.trans (Equiv.swap i j)) (σ t)) =
          if t = i then y (σ i) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))
          else if t = j then y (σ j) * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))
          else 0 := by
      simp only [permVertex_apply, Equiv.trans_apply, hinv]
      by_cases hti : t = i
      · subst hti; simp
      · by_cases htj : t = j
        · subst htj; simp [hti]
        · simp [hti, htj, Equiv.swap_apply_of_ne_of_ne hti htj]
    simp_rw [hterm]
    have hsum_j :
        ∑ x ∈ Finset.univ.erase i,
            (if x = j then y (σ j) * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) else 0) =
          y (σ j) * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) := by
      rw [Finset.sum_ite_eq' (Finset.univ.erase i) j,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_erase.mpr ⟨Ne.symm hij,
          Finset.mem_univ j⟩) h]
    have herase :
        ∑ x ∈ Finset.univ.erase i,
            (if x = i then y (σ i) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))
              else if x = j then y (σ j) * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) else 0) =
          ∑ x ∈ Finset.univ.erase i,
            (if x = j then y (σ j) * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) else 0) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left_iff.mpr (by simp),
      herase, hsum_j]
    ring

private lemma inner_sub_eq_sum_braidRayGen {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ permutohedron (m + 1))
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪permVertex σ⁻¹, y⟫ - ⟪x, y⟫ =
      ∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) *
        (⟪permVertex σ⁻¹, braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k⟫ -
          ⟪x, braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k⟫) := by
  have hexp := eq_sum_braidRayGen_add_smul_allOnes (σ : Fin (m + 1) ≃ Fin (m + 1)) y
  have hsum_eq : ⟪permVertex σ⁻¹, allOnes (Fin (m + 1))⟫ = ⟪x, allOnes (Fin (m + 1))⟫ := by
    rw [inner_allOnes_right, inner_allOnes_right, sum_permVertex,
      sum_eq_of_mem_permutohedron hx]
  have h1 : ⟪permVertex σ⁻¹, y⟫ =
      (∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) *
        ⟪permVertex σ⁻¹, braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k⟫) +
      y (σ (Fin.last m)) * ⟪permVertex σ⁻¹, allOnes (Fin (m + 1))⟫ := by
    conv_lhs => rw [hexp]
    rw [inner_add_right, inner_sum, real_inner_smul_right]
    simp_rw [real_inner_smul_right]
  have h2 : ⟪x, y⟫ =
      (∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) *
        ⟪x, braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k⟫) +
      y (σ (Fin.last m)) * ⟪x, allOnes (Fin (m + 1))⟫ := by
    conv_lhs => rw [hexp]
    rw [inner_add_right, inner_sum, real_inner_smul_right]
    simp_rw [real_inner_smul_right]
  rw [h1, h2, hsum_eq, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The normal cone of the standard permutohedron `permutohedron n` at the vertex
`permVertex σ⁻¹` equals the closed Weyl chamber `weylChamber σ`. -/
theorem normalCone_permutohedron_permVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Convex.normalCone (permutohedron n) {permVertex σ⁻¹} =
      weylChamber (σ : Fin n ≃ Fin n) := by
  ext y
  rw [Convex.mem_normalCone_iff_forall
    (Set.singleton_subset_iff.mpr (permVertex_mem_permutohedron σ⁻¹)), mem_weylChamber_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hy i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hle := hy (permVertex (σ⁻¹.trans (Equiv.swap i j))) (permVertex_mem_permutohedron _)
      have hdiff := inner_permVertex_sub_swap σ i j y
      have hpos : (0 : ℝ) < ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) :=
        sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hlt))
      have hnonneg : 0 ≤ (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (y (σ j) - y (σ i)) := by linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg hpos)
  · intro hy x hx
    cases n with
    | zero =>
      have hx0 : x = permVertex σ⁻¹ := by ext i; exact i.elim0
      rw [hx0]
    | succ m =>
      have hconv : Convex ℝ
          {z : EuclideanSpace ℝ (Fin (m + 1)) | ⟪z, y⟫ ≤ ⟪permVertex σ⁻¹, y⟫} := by
        intro a ha b hb s t hs ht hst
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        calc s * ⟪a, y⟫ + t * ⟪b, y⟫
          _ ≤ s * ⟪permVertex σ⁻¹, y⟫ + t * ⟪permVertex σ⁻¹, y⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
          _ = (s + t) * ⟪permVertex σ⁻¹, y⟫ := (add_mul _ _ _).symm
          _ = ⟪permVertex σ⁻¹, y⟫ := by rw [hst, one_mul]
      have hsub : Set.range (permVertex (n := m + 1)) ⊆
          {z : EuclideanSpace ℝ (Fin (m + 1)) | ⟪z, y⟫ ≤ ⟪permVertex σ⁻¹, y⟫} := by
        rintro _ ⟨π, rfl⟩
        simp only [Set.mem_ofPred_eq]
        have hdiff := inner_sub_eq_sum_braidRayGen σ (permVertex_mem_permutohedron π) y
        have hnonneg : 0 ≤ ⟪permVertex σ⁻¹, y⟫ - ⟪permVertex π, y⟫ := by
          rw [hdiff]
          refine Finset.sum_nonneg fun k _ ↦ mul_nonneg
            (sub_nonneg.mpr (hy (Fin.castSucc_le_succ k)))
            (sub_nonneg.mpr (inner_permVertex_braidRayGen_le σ π k))
        linarith
      exact convexHull_min hsub hconv hx

private lemma exists_convexCombination_permVertex {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ permutohedron n) :
    ∃ w : Equiv.Perm (Fin n) → ℝ,
      (∀ π, 0 ≤ w π) ∧ (∑ π, w π = 1) ∧ ∑ π, w π • permVertex π = x := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image (permVertex (n := n))
  have hs : (s : Set (EuclideanSpace ℝ (Fin n))) = Set.range (permVertex (n := n)) := by
    simp [s]
  rw [permutohedron_def, ← hs, Finset.convexHull_eq] at hx
  obtain ⟨w₀, hw₀, hsum₀, hcm⟩ := hx
  refine ⟨fun π ↦ w₀ (permVertex π),
    fun π ↦ hw₀ (permVertex π) (Finset.mem_image_of_mem _ (Finset.mem_univ π)), ?_, ?_⟩
  · have h := Finset.sum_image (f := w₀) (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (g := permVertex (n := n)) (fun _ _ _ _ hEq ↦ permVertex_injective n hEq)
    simpa [s, h] using hsum₀
  · rw [Finset.centerMass_eq_of_sum_1 s id hsum₀] at hcm
    have h := Finset.sum_image (f := fun z ↦ w₀ z • z)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (g := permVertex (n := n)) (fun _ _ _ _ hEq ↦ permVertex_injective n hEq)
    simpa [s, h] using hcm

private lemma inf'_weylChamber_mem_braidFan {n : ℕ} (S : Finset (Equiv.Perm (Fin n)))
    (hSne : S.Nonempty) :
    let C : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
      S.inf' hSne fun π ↦ weylChamberPointedCone (π⁻¹ : Fin n ≃ Fin n)
    (∀ y, y ∈ C ↔ ∀ π ∈ S, y ∈ weylChamber (π⁻¹ : Fin n ≃ Fin n)) ∧
      linealitySpan (Fin n) ≤ C ∧ C.map (braidQuotientMk (Fin n)) ∈ (braidFan (Fin n)).cones := by
  induction hSne using Finset.Nonempty.cons_induction with
  | singleton π =>
    refine ⟨fun y ↦ by simp, fun y hy ↦ ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := mem_linealitySpan_iff.mp hy
      simpa using smul_allOnes_mem_weylChamber (π⁻¹ : Fin n ≃ Fin n) c
    · simpa [quotWeylChamber_def] using quotWeylChamber_mem_braidFan (π⁻¹ : Fin n ≃ Fin n)
  | cons π s hπ hs ih =>
    rcases ih with ⟨ih_mem, ih_lin, ih_fan⟩
    have hlin_π : linealitySpan (Fin n) ≤ weylChamberPointedCone (π⁻¹ : Fin n ≃ Fin n) := by
      intro y hy
      obtain ⟨c, rfl⟩ := mem_linealitySpan_iff.mp hy
      exact smul_allOnes_mem_weylChamber (π⁻¹ : Fin n ≃ Fin n) c
    refine ⟨fun y ↦ ?_, ?_, ?_⟩
    · rw [Finset.inf'_cons hs, Submodule.mem_inf, mem_weylChamberPointedCone_iff, ih_mem]
      simp
    · rw [Finset.inf'_cons hs]
      exact le_inf hlin_π ih_lin
    · rw [Finset.inf'_cons hs, map_braidQuotientMk_inf hlin_π]
      exact (braidFan (Fin n)).inf_mem (quotWeylChamber_mem_braidFan (π⁻¹ : Fin n ≃ Fin n)) ih_fan

/-- For any nonempty subset `F ⊆ permutohedron n`, the quotient image of its normal cone lies in
`(braidFan (Fin n)).cones`. -/
theorem normalPointedCone_permutohedron_map_mem_braidFan {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hFsub : F ⊆ permutohedron n) (hFne : F.Nonempty) :
    (Convex.normalPointedCone (permutohedron n) F hFsub).map (braidQuotientMk (Fin n)) ∈
      (braidFan (Fin n)).cones := by
  classical
  let w : F → Equiv.Perm (Fin n) → ℝ := fun x ↦
    (exists_convexCombination_permVertex (hFsub x.2)).choose
  have hw_nonneg (x : F) (π : Equiv.Perm (Fin n)) : 0 ≤ w x π :=
    (exists_convexCombination_permVertex (hFsub x.2)).choose_spec.1 π
  have hw_sum (x : F) : ∑ π, w x π = 1 :=
    (exists_convexCombination_permVertex (hFsub x.2)).choose_spec.2.1
  have hw_eq (x : F) : ∑ π, w x π • permVertex π = x.1 :=
    (exists_convexCombination_permVertex (hFsub x.2)).choose_spec.2.2
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π ↦ ∃ x : F, 0 < w x π
  have hSne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hFne
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero : ∀ π, w ⟨x₀, hx₀⟩ π = 0 := fun π ↦ by
      have hnot : π ∉ S := by simp [hS]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_lt] at hnot
      exact le_antisymm (hnot ⟨x₀, hx₀⟩) (hw_nonneg ⟨x₀, hx₀⟩ π)
    have h1 := hw_sum ⟨x₀, hx₀⟩
    simp [hzero] at h1
  obtain ⟨hinf_mem, -, hinf_fan⟩ := inf'_weylChamber_mem_braidFan S hSne
  have hcone_eq : Convex.normalPointedCone (permutohedron n) F hFsub =
      S.inf' hSne fun π ↦ weylChamberPointedCone (π⁻¹ : Fin n ≃ Fin n) := by
    ext y
    rw [Convex.mem_normalPointedCone_iff, Convex.mem_normalCone_iff_forall hFsub, hinf_mem]
    constructor
    · intro hy π hπ
      rw [← normalCone_permutohedron_permVertex π⁻¹, inv_inv,
        Convex.mem_normalCone_iff_forall
          (Set.singleton_subset_iff.mpr (permVertex_mem_permutohedron π))]
      simp only [Set.mem_singleton_iff, forall_eq]
      obtain ⟨x, hxpos⟩ := (Finset.mem_filter.mp hπ).2
      have hx_le : ⟪x.1, y⟫ ≤ ⟪permVertex π, y⟫ := by
        by_contra hlt
        push Not at hlt
        have hsum_lt : ∑ π' : Equiv.Perm (Fin n), w x π' * ⟪permVertex π', y⟫ <
            ∑ π' : Equiv.Perm (Fin n), w x π' * ⟪x.1, y⟫ :=
          Finset.sum_lt_sum
            (fun π' _ ↦ mul_le_mul_of_nonneg_left
              (hy x.1 x.2 (permVertex π') (permVertex_mem_permutohedron π')) (hw_nonneg x π'))
            ⟨π, Finset.mem_univ π, mul_lt_mul_of_pos_left hlt hxpos⟩
        have hlhs : ∑ π' : Equiv.Perm (Fin n), w x π' * ⟪permVertex π', y⟫ = ⟪x.1, y⟫ := by
          rw [← hw_eq x, sum_inner]
          simp_rw [real_inner_smul_left]
        have hrhs : ∑ π' : Equiv.Perm (Fin n), w x π' * ⟪x.1, y⟫ = ⟪x.1, y⟫ := by
          rw [← Finset.sum_mul, hw_sum x, one_mul]
        linarith
      intro z hz
      exact (hy x.1 x.2 z hz).trans hx_le
    · intro hy x hx z hz
      let xf : F := ⟨x, hx⟩
      have hterm (π : Equiv.Perm (Fin n)) :
          w xf π * ⟪z, y⟫ ≤ w xf π * ⟪permVertex π, y⟫ := by
        by_cases h0 : w xf π = 0
        · simp [h0]
        · have hpos : 0 < w xf π := lt_of_le_of_ne (hw_nonneg xf π) (Ne.symm h0)
          have hπS : π ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ π, ⟨xf, hpos⟩⟩
          have hyπ : y ∈ Convex.normalCone (permutohedron n) {permVertex π} := by
            have := hy π hπS
            rwa [← normalCone_permutohedron_permVertex π⁻¹, inv_inv] at this
          have hle := (Convex.mem_normalCone_iff_forall
            (Set.singleton_subset_iff.mpr (permVertex_mem_permutohedron π))).mp hyπ
            (permVertex π) (Set.mem_singleton _) z hz
          exact mul_le_mul_of_nonneg_left hle (hw_nonneg xf π)
      have hsum := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) ↦ hterm π
      have hlhs : ∑ π : Equiv.Perm (Fin n), w xf π * ⟪z, y⟫ = ⟪z, y⟫ := by
        rw [← Finset.sum_mul, hw_sum xf, one_mul]
      have hrhs : ∑ π : Equiv.Perm (Fin n), w xf π * ⟪permVertex π, y⟫ = ⟪x, y⟫ := by
        rw [← show xf.1 = x from rfl, ← hw_eq xf, sum_inner]
        simp_rw [real_inner_smul_left]
      linarith
  rw [hcone_eq]
  exact hinf_fan

/-- The cones of the reduced braid arrangement fan `braidFan (Fin n)` are precisely the quotient
normal cones of the nonempty faces of the standard permutohedron `permutohedron n`. -/
theorem mem_braidFan_cones_iff_exists_normalPointedCone_permutohedron {n : ℕ}
    {τ : PointedCone ℝ (BraidQuotient (Fin n))} :
    τ ∈ (braidFan (Fin n)).cones ↔
      ∃ (F : Set (EuclideanSpace ℝ (Fin n))) (hF : Convex.IsFace (permutohedron n) F),
        F.Nonempty ∧
          τ = (Convex.normalPointedCone (permutohedron n) F hF.subset).map
            (braidQuotientMk (Fin n)) := by
  constructor
  · intro hτ
    cases n with
    | zero =>
      let F : Set (EuclideanSpace ℝ (Fin 0)) := permutohedron 0
      have hF : Convex.IsFace (permutohedron 0) F := by
        simpa [F] using Convex.isFace_supportFaceSet (permutohedron 0) 0
      refine ⟨F, hF, permutohedron_nonempty 0, ?_⟩
      ext q
      have hq : q = 0 := by
        obtain ⟨y, rfl⟩ := braidQuotientMk_surjective (Fin 0) q
        have hy : y = 0 := by ext i; exact i.elim0
        simp [hy]
      subst hq
      simp
    | succ m =>
      obtain ⟨σ, J, rfl⟩ :=
        (mem_braidFan_cones_iff_exists_subset_braidRayGen (Fintype.card_fin (m + 1))).mp hτ
      let σp : Equiv.Perm (Fin (m + 1)) := σ
      let y₀ : EuclideanSpace ℝ (Fin (m + 1)) := ∑ k ∈ J, braidRayGen σ k
      let F : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
        Convex.supportFaceSet (permutohedron (m + 1)) y₀
      have hF : Convex.IsFace (permutohedron (m + 1)) F :=
        Convex.isFace_supportFaceSet (permutohedron (m + 1)) y₀
      have hFne : F.Nonempty :=
        Convex.supportFaceSet_nonempty (isCompact_permutohedron _) (permutohedron_nonempty _) y₀
      refine ⟨F, hF, hFne, ?_⟩
      have hy₀_mem : y₀ ∈ weylChamber σ :=
        (weylChamberPointedCone σ).sum_mem fun k _ ↦ braidRayGen_mem_weylChamber σ k
      have hv_mem : permVertex σp⁻¹ ∈ F := by
        have hnc : y₀ ∈ Convex.normalCone (permutohedron (m + 1)) {permVertex σp⁻¹} := by
          rw [normalCone_permutohedron_permVertex σp]; exact hy₀_mem
        exact (Convex.mem_normalCone_iff.mp hnc) (Set.mem_singleton _)
      have hcone_set :
          (Convex.normalPointedCone (permutohedron (m + 1)) F hF.subset :
            Set (EuclideanSpace ℝ (Fin (m + 1)))) =
          {y : EuclideanSpace ℝ (Fin (m + 1)) | y ∈ weylChamber σ ∧
            ∀ k : Fin m, k ∉ J → y (σ k.succ) = y (σ k.castSucc)} := by
        ext y
        simp only [Convex.coe_normalPointedCone, Set.mem_ofPred_eq]
        constructor
        · intro hy
          have hyw : y ∈ weylChamber σ := by
            rw [← normalCone_permutohedron_permVertex σp]
            exact Convex.normalCone_antitone (permutohedron (m + 1))
              (Set.singleton_subset_iff.mpr hv_mem) hy
          refine ⟨hyw, fun k hkJ ↦ ?_⟩
          let πk : Equiv.Perm (Fin (m + 1)) := σp⁻¹.trans (Equiv.swap k.castSucc k.succ)
          have hπk_mem : permVertex πk ∈ F := by
            refine ⟨permVertex_mem_permutohedron πk, fun z hz ↦ ?_⟩
            have hmax : ⟪z, y₀⟫ ≤ ⟪permVertex σp⁻¹, y₀⟫ := hv_mem.2 z hz
            have heq : ⟪permVertex σp⁻¹, y₀⟫ - ⟪permVertex πk, y₀⟫ = 0 := by
              rw [inner_permVertex_sub_swap σp k.castSucc k.succ y₀]
              have hy0_eq : y₀ (σp k.succ) = y₀ (σp k.castSucc) := by
                have hsum_apply (v : Fin (m + 1)) :
                    y₀ v = ∑ j ∈ J, braidRayGen σ j v := by
                  change (WithLp.equiv 2 (Fin (m + 1) → ℝ) (∑ j ∈ J, braidRayGen σ j)) v = _
                  simp [Finset.sum_apply]
                rw [hsum_apply, hsum_apply]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne : j ≠ k := fun h ↦ hkJ (h ▸ hj)
                simp only [σp, braidRayGen_sigma, Fin.val_succ, Fin.val_castSucc]
                split_ifs with h1 h2 h2
                · rfl
                · omega
                · omega
                · rfl
              simp [hy0_eq]
            linarith
          have hle : ⟪permVertex σp⁻¹, y⟫ ≤ ⟪permVertex πk, y⟫ :=
            (Convex.mem_normalCone_iff_forall hF.subset).mp hy
              (permVertex πk) hπk_mem (permVertex σp⁻¹) (permVertex_mem_permutohedron _)
          have hdiff := inner_permVertex_sub_swap σp k.castSucc k.succ y
          have hstep : (((k.succ : ℕ) : ℝ) - ((k.castSucc : ℕ) : ℝ)) = 1 := by
            simp [Fin.val_succ, Fin.val_castSucc]
          rw [hstep, one_mul] at hdiff
          exact le_antisymm (by linarith) (hyw (Fin.castSucc_le_succ k))
        · rintro ⟨hyw, hyeq⟩
          rw [Convex.mem_normalCone_iff_forall hF.subset]
          intro x hxF z hz
          have hz_le : ⟪z, y⟫ ≤ ⟪permVertex σp⁻¹, y⟫ := by
            have hy_nc : y ∈ Convex.normalCone (permutohedron (m + 1)) {permVertex σp⁻¹} := by
              rw [normalCone_permutohedron_permVertex σp]; exact hyw
            exact (Convex.mem_normalCone_iff_forall
              (Set.singleton_subset_iff.mpr (permVertex_mem_permutohedron _))).mp hy_nc
              (permVertex σp⁻¹) (Set.mem_singleton _) z hz
          have hx_ray_le (k : Fin m) :
              0 ≤ ⟪permVertex σp⁻¹, braidRayGen σ k⟫ - ⟪x, braidRayGen σ k⟫ := by
            have hk_nc : braidRayGen σ k ∈
                Convex.normalCone (permutohedron (m + 1)) {permVertex σp⁻¹} := by
              rw [normalCone_permutohedron_permVertex σp]; exact braidRayGen_mem_weylChamber σ k
            have hle := (Convex.mem_normalCone_iff_forall
              (Set.singleton_subset_iff.mpr (permVertex_mem_permutohedron _))).mp hk_nc
              (permVertex σp⁻¹) (Set.mem_singleton _) x hxF.1
            linarith
          have hy0_zero :
              ∑ k ∈ J, (⟪permVertex σp⁻¹, braidRayGen σ k⟫ - ⟪x, braidRayGen σ k⟫) = 0 := by
            have h1 : ⟪permVertex σp⁻¹, y₀⟫ = ⟪x, y₀⟫ :=
              le_antisymm (hxF.2 _ (permVertex_mem_permutohedron _)) (hv_mem.2 x hxF.1)
            have h2 : ⟪permVertex σp⁻¹, y₀⟫ - ⟪x, y₀⟫ =
                ∑ k ∈ J, (⟪permVertex σp⁻¹, braidRayGen σ k⟫ - ⟪x, braidRayGen σ k⟫) := by
              simp only [y₀, inner_sum, ← Finset.sum_sub_distrib]
            linarith
          have hx_ray_zero (k : Fin m) (hkJ : k ∈ J) :
              ⟪permVertex σp⁻¹, braidRayGen σ k⟫ - ⟪x, braidRayGen σ k⟫ = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx_ray_le j).mp hy0_zero k hkJ
          have hx_eq : ⟪permVertex σp⁻¹, y⟫ - ⟪x, y⟫ = 0 := by
            rw [inner_sub_eq_sum_braidRayGen σp hxF.1 y]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            by_cases hkJ : k ∈ J
            · simp [σp, hx_ray_zero k hkJ]
            · simp [σp, hyeq k hkJ]
          linarith
      exact (map_braidQuotientMk_weylChamber_eq_hull σ J
        (Convex.normalPointedCone (permutohedron (m + 1)) F hF.subset) hcone_set).symm
  · rintro ⟨F, hF, hFne, rfl⟩
    exact normalPointedCone_permutohedron_map_mem_braidFan hF.subset hFne

end NormalFanPermutohedron

end PaperLib.GeneralizedPermutahedron
