/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure

/-!
# Lower Links, Eulerian Complement Reciprocity, and Banchoff's PL Poincaré–Hopf Theorem

Piecewise-linear Morse combinatorics on simplicial precomplexes, proved unconditionally under
standard Lean axioms: full induced subcomplexes (`PreAbstractSimplicialComplex.induceOn`) and link
compatibility, vertex-insertion Euler jumps and ordered vertex-filtration telescoping, the bridge
from combinatorial spheres to Eulerian sphere complexes, Eulerian sphere complement reciprocity
and parity invariance for induced subcomplexes, lower links
(`PreAbstractSimplicialComplex.lowerLink`) of arbitrary simplices with respect to real-valued
vertex functions, Banchoff's piecewise-linear Poincaré–Hopf theorem for edge-nondegenerate vertex
functions, and concrete benchmarks on the boundary of the standard `3`-simplex (`S^2`).

## Main definitions

- `PreAbstractSimplicialComplex.lowerLink`: lower link of a simplex `σ` in `K` with respect to a
  real-valued vertex function `h : ι → ℝ`.

## Main results

- `PreAbstractSimplicialComplex.link_restrict_of_subset`,
  `PreAbstractSimplicialComplex.link_restrict_insert_singleton`,
  `PreAbstractSimplicialComplex.eulerChar_restrict_insert`,
  `PreAbstractSimplicialComplex.reducedEulerChar_restrict_insert_sub`,
  `PreAbstractSimplicialComplex.reducedEulerChar_restrict_union_range_sub`:
  induced subcomplex link compatibility, vertex-insertion Euler jumps, and ordered filtration
  telescoping.
- `PreAbstractSimplicialComplex.IsCombinatorialSphere.isEulerianSphere`,
  `PreAbstractSimplicialComplex.IsEulerianSphere.reducedEulerChar_restrict_sdiff_eq`,
  `PreAbstractSimplicialComplex.IsEulerianSphere.reducedEulerChar_restrict_sdiff_modEq_two`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.reducedEulerChar_restrict_sdiff_eq`:
  combinatorial-to-Eulerian sphere bridge and complement reciprocity on Eulerian and combinatorial
  spheres.
- `PreAbstractSimplicialComplex.mem_lowerLink_iff`,
  `PreAbstractSimplicialComplex.lowerLink_singleton`,
  `PreAbstractSimplicialComplex.lowerLink_pair_of_eq`,
  `PreAbstractSimplicialComplex.lowerLink_link_singleton_eq`,
  `PreAbstractSimplicialComplex.sum_neg_reducedEulerChar_lowerLink_eq_eulerChar`:
  lower-link calculus and Banchoff's piecewise-linear Poincaré–Hopf index formula.
- `PreAbstractSimplicialComplex.lowerLink_simplexBoundary_fin_four_zero`,
  `PreAbstractSimplicialComplex.lowerLink_simplexBoundary_fin_four_one`,
  `PreAbstractSimplicialComplex.lowerLink_simplexBoundary_fin_four_two`,
  `PreAbstractSimplicialComplex.lowerLink_simplexBoundary_fin_four_three`,
  `PreAbstractSimplicialComplex.banchoff_sum_simplexBoundary_fin_four_morse`,
  `PreAbstractSimplicialComplex.banchoff_sum_simplexBoundary_fin_four_const_ne`,
  `PreAbstractSimplicialComplex.complement_reciprocity_simplexBoundary_fin_four_witness`:
  critical-versus-regular lower-link evaluations, edge-tie sharpness, and complement-reciprocity
  benchmarks on `∂Δ³ ≅ S²`.

## References

- T. F. Banchoff, *Critical points and curvature for embedded polyhedra*, Journal of Differential
  Geometry **1** (1967), 245–256, `doi:10.4310/jdg/1214428092`.
- T. F. Banchoff, *Critical points and curvature for embedded polyhedral surfaces*, American
  Mathematical Monthly **77** (1970), 475–485, `doi:10.1080/00029890.1970.11992523`.
- H. Edelsbrunner and J. L. Harer, *Computational Topology: An Introduction*, American
  Mathematical Society, Providence, RI, 2009, `doi:10.1090/mbk/069`.
- D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics
  **21**, Springer-Verlag, Berlin, 2007, `doi:10.1007/978-3-540-71962-5`.

## Tags

simplicial complex, lower link, Eulerian sphere, complement reciprocity, Banchoff theorem,
piecewise-linear Morse theory
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### 1. Induced subcomplexes, link compatibility, and vertex-insertion filtration -/

section RestrictBasic

variable {ι : Type*}

private theorem mem_faces_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.faces ↔ σ ∈ K := Iff.rfl

/-- A precomplex with finitely many faces has a finite active vertex set (`K.IsFinite`). -/
theorem isFinite_of_finite_faces {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    K.IsFinite :=
  isFinite_iff_faces_finite.mpr hK

/-- Restricting any precomplex to the empty vertex set yields the void precomplex `⊥`. -/
@[simp, grind =]
theorem induceOn_empty (K : PreAbstractSimplicialComplex ι) : K.induceOn ∅ = ⊥ :=
  SetLike.ext fun σ ↦ by
    rw [mem_induceOn_iff]
    exact ⟨fun ⟨hσ, hsub⟩ ↦ (K.isRelLowerSet_faces hσ).1.ne_empty
      (Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hsub)), False.elim⟩

/-- Restricting the void precomplex `⊥` to any vertex set yields `⊥`. -/
@[simp, grind =]
theorem bot_induceOn (S : Set ι) : (⊥ : PreAbstractSimplicialComplex ι).induceOn S = ⊥ :=
  SetLike.ext fun σ ↦ by
    rw [mem_induceOn_iff]
    exact ⟨fun h ↦ h.1, False.elim⟩

/-- Induced subcomplex restriction is monotone in the vertex subset. -/
theorem induceOn_mono {K : PreAbstractSimplicialComplex ι} {S T : Set ι} (hST : S ⊆ T) :
    K.induceOn S ≤ K.induceOn T := fun σ hσ ↦ by
  rw [mem_faces_iff, mem_induceOn_iff] at hσ ⊢
  exact ⟨hσ.1, hσ.2.trans hST⟩

/-- Induced subcomplex restriction is monotone in the ambient precomplex. -/
theorem restrict_mono_complex {K L : PreAbstractSimplicialComplex ι} {S : Set ι} (hKL : K ≤ L) :
    K.induceOn S ≤ L.induceOn S := fun σ hσ ↦ by
  rw [mem_faces_iff, mem_induceOn_iff] at hσ ⊢
  exact ⟨hKL hσ.1, hσ.2⟩

/-- Successive vertex restrictions compose by set intersection. -/
@[simp, grind =]
theorem restrict_restrict (K : PreAbstractSimplicialComplex ι) (S T : Set ι) :
    (K.induceOn S).induceOn T = K.induceOn (S ∩ T) :=
  SetLike.ext fun _ ↦ by
    simp only [mem_induceOn_iff, Set.subset_inter_iff, and_assoc]

/-- Restricting `K.induceOn T` further to a subset `S ⊆ T` recovers `K.induceOn S`. -/
theorem restrict_restrict_of_subset (K : PreAbstractSimplicialComplex ι) {S T : Set ι}
    (hST : S ⊆ T) : (K.induceOn T).induceOn S = K.induceOn S := by
  rw [restrict_restrict, Set.inter_eq_right.mpr hST]

/-- The active vertex set of `K.induceOn S` is `K.vertices ∩ S`. -/
theorem vertices_restrict (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    (K.induceOn S).vertices = K.vertices ∩ S := by
  ext v
  simp only [Set.mem_inter_iff, mem_vertices, mem_induceOn_iff, Finset.coe_singleton,
    Set.singleton_subset_iff]

/-- Intersecting the restriction set on the left with `K.vertices` does not change
`K.induceOn S`. -/
theorem restrict_inter_vertices (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    K.induceOn (K.vertices ∩ S) = K.induceOn S :=
  SetLike.ext fun σ ↦ by
    rw [mem_induceOn_iff, mem_induceOn_iff]
    exact ⟨fun ⟨hσ, hsub⟩ ↦ ⟨hσ, hsub.trans Set.inter_subset_right⟩,
      fun ⟨hσ, hsub⟩ ↦ ⟨hσ, Set.subset_inter (fun _ hx ↦ mem_vertices_of_mem hσ hx) hsub⟩⟩

/-- Intersecting the restriction set on the right with `K.vertices` does not change
`K.induceOn S`. -/
theorem restrict_vertices_inter (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    K.induceOn (S ∩ K.vertices) = K.induceOn S := by
  rw [Set.inter_comm, restrict_inter_vertices]

/-- Restricting a precomplex to its own active vertex set leaves it unchanged. -/
@[simp, grind =]
theorem restrict_vertices (K : PreAbstractSimplicialComplex ι) : K.induceOn K.vertices = K := by
  simpa only [Set.inter_univ, induceOn_univ] using K.restrict_inter_vertices Set.univ

/-- Inserting an inactive vertex `v ∉ K.vertices` into `S` leaves `K.induceOn S` unchanged. -/
theorem restrict_insert_of_notMem_vertices {K : PreAbstractSimplicialComplex ι} {v : ι} {S : Set ι}
    (hv : v ∉ K.vertices) : K.induceOn (insert v S) = K.induceOn S := by
  rw [← restrict_inter_vertices K (insert v S), ← restrict_inter_vertices K S]
  have hinter : K.vertices ∩ insert v S = K.vertices ∩ S := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    exact ⟨fun ⟨hxK, hxv⟩ ↦ ⟨hxK, hxv.resolve_left fun h ↦ hv (h ▸ hxK)⟩,
      fun ⟨hxK, hxS⟩ ↦ ⟨hxK, Or.inr hxS⟩⟩
  rw [hinter]

/-- Any induced subcomplex of a precomplex with finitely many faces has finitely many faces. -/
theorem finite_faces_restrict {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (S : Set ι) : (K.induceOn S).faces.Finite :=
  hK.subset (K.induceOn_le S)

/-- Deleting a singleton `{v}` from `K.induceOn S` yields `K.induceOn (S \ {v})`. -/
theorem deletion_restrict_singleton (K : PreAbstractSimplicialComplex ι) (S : Set ι) (v : ι) :
    deletion (K.induceOn S) {v} = K.induceOn (S \ {v}) :=
  SetLike.ext fun σ ↦ by
    simp only [mem_deletion, mem_induceOn_iff, Finset.singleton_subset_iff]
    refine ⟨fun ⟨⟨hσK, hσS⟩, hv⟩ ↦ ⟨hσK, fun x hx ↦ ⟨hσS hx, fun hxv ↦ hv (hxv ▸ hx)⟩⟩,
      fun ⟨hσK, hσS⟩ ↦ ⟨⟨hσK, fun x hx ↦ (hσS hx).1⟩, fun hv ↦ (hσS hv).2 rfl⟩⟩

end RestrictBasic

section LinkAndVertexInsertion

variable {ι : Type*} [DecidableEq ι]

/-- For any finset `σ` with `(σ : Set ι) ⊆ S` (including `σ = ∅`), taking the link of `σ` in
`K.induceOn S` commutes with restricting to `S`. -/
theorem link_restrict_of_subset {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {S : Set ι}
    (hσ : (σ : Set ι) ⊆ S) : link (K.induceOn S) σ = (link K σ).induceOn S :=
  SetLike.ext fun ρ ↦ by
    simp only [mem_link_nonempty, mem_induceOn_iff, Finset.coe_union, Set.union_subset_iff]
    exact ⟨fun ⟨hne, hdis, hK, hρS, _⟩ ↦ ⟨⟨hne, hdis, hK⟩, hρS⟩,
      fun ⟨⟨hne, hdis, hK⟩, hρS⟩ ↦ ⟨hne, hdis, hK, hρS, hσ⟩⟩

private theorem notMem_vertices_link_singleton (K : PreAbstractSimplicialComplex ι) (v : ι) :
    v ∉ (link K {v}).vertices := fun hv ↦
  (Finset.disjoint_singleton.mp (mem_link_nonempty.mp hv).2.1) rfl

/-- The link of `{v}` in `K.induceOn (insert v S)` equals `(link K {v}).induceOn S`. -/
theorem link_restrict_insert_singleton (K : PreAbstractSimplicialComplex ι) (v : ι) (S : Set ι) :
    link (K.induceOn (insert v S)) {v} = (link K {v}).induceOn S := by
  have hsub : (({v} : Finset ι) : Set ι) ⊆ insert v S := by simp
  rw [link_restrict_of_subset hsub,
    restrict_insert_of_notMem_vertices (notMem_vertices_link_singleton K v)]

/-- **Vertex-insertion Euler jump**: inserting an active vertex `v ∉ S` into `S` changes the Euler
characteristic of `M.induceOn S` by `1 - χ(\mathrm{lk}_M(\{v\})[S])`. -/
theorem eulerChar_restrict_insert {M : PreAbstractSimplicialComplex ι} {S : Set ι} {v : ι}
    (hM : M.faces.Finite) (hv : ({v} : Finset ι) ∈ M) (hvS : v ∉ S) :
    (M.induceOn (insert v S)).eulerChar =
      (M.induceOn S).eulerChar + 1 - ((link M {v}).induceOn S).eulerChar := by
  have hfin : (M.induceOn (insert v S)).faces.Finite := finite_faces_restrict hM (insert v S)
  have hv' : ({v} : Finset ι) ∈ M.induceOn (insert v S) := mem_induceOn_iff.mpr ⟨hv, by simp⟩
  rw [eulerChar_eq_deletion_add_one_sub_link v hfin hv',
    deletion_restrict_singleton, Set.insert_sdiff_self_of_notMem hvS,
    link_restrict_insert_singleton]

/-- **Vertex-insertion reduced Euler jump**: inserting an active vertex `v ∉ S` into `S` shifts the
reduced Euler characteristic by `-\tilde{χ}(\mathrm{lk}_M(\{v\})[S])`. -/
theorem reducedEulerChar_restrict_insert_sub {M : PreAbstractSimplicialComplex ι} {S : Set ι}
    {v : ι} (hM : M.faces.Finite) (hv : ({v} : Finset ι) ∈ M) (hvS : v ∉ S) :
    (M.induceOn (insert v S)).reducedEulerChar - (M.induceOn S).reducedEulerChar =
      -((link M {v}).induceOn S).reducedEulerChar := by
  rw [reducedEulerChar_def, reducedEulerChar_def, reducedEulerChar_def,
    eulerChar_restrict_insert hM hv hvS]
  ring

/-- **Ordered vertex-filtration telescoping**: inserting pairwise distinct active vertices
`v 0, …, v (m - 1)` disjoint from `S₀` one by one telescopes the reduced Euler characteristic
difference into `-∑_{i : Fin m} \tilde{χ}(\mathrm{lk}_M(\{v_i\})[S₀ ∪ \{v_j \mid j < i\}])`. -/
theorem reducedEulerChar_restrict_union_range_sub {M : PreAbstractSimplicialComplex ι} {m : ℕ}
    {S₀ : Set ι} {v : Fin m → ι} (hM : M.faces.Finite) (hv_inj : Function.Injective v)
    (hv_mem : ∀ i : Fin m, ({v i} : Finset ι) ∈ M) (hv_notMem : ∀ i : Fin m, v i ∉ S₀) :
    (M.induceOn (S₀ ∪ Set.range v)).reducedEulerChar - (M.induceOn S₀).reducedEulerChar =
      -∑ i : Fin m,
        ((link M {v i}).induceOn
          (S₀ ∪ {x : ι | ∃ j : Fin m, j < i ∧ v j = x})).reducedEulerChar := by
  -- Step 1: Build the vertex filtration `S k` and verify its endpoints and insertion steps.
  let S : ℕ → Set ι := fun k ↦ S₀ ∪ {x : ι | ∃ i : Fin m, i.val < k ∧ v i = x}
  have hS0 : S 0 = S₀ := by
    ext x
    simp [S]
  have hSm : S m = S₀ ∪ Set.range v := by
    ext x
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range]
    exact or_congr_right ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, i.isLt, hi⟩⟩
  have hstep : ∀ i : Fin m, S (i.val + 1) = insert (v i) (S i.val) := fun i ↦ by
    ext x
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Nat.lt_succ_iff,
      le_iff_lt_or_eq]
    constructor
    · rintro (hx₀ | ⟨j, hj | hj, rfl⟩)
      · exact Or.inr (Or.inl hx₀)
      · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
      · exact Or.inl (congrArg v (Fin.ext hj))
    · rintro (rfl | hx₀ | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨i, Or.inr rfl, rfl⟩
      · exact Or.inl hx₀
      · exact Or.inr ⟨j, Or.inl hj, rfl⟩
  have hnotMem : ∀ i : Fin m, v i ∉ S i.val := by
    rintro i (hi₀ | ⟨j, hj, hij⟩)
    · exact hv_notMem i hi₀
    · exact Nat.lt_irrefl i.val (hv_inj hij ▸ hj)
  -- Step 2: Telescope `f m - f 0` and apply the single-vertex reduced Euler jump at each step.
  let f : ℕ → ℤ := fun k ↦ (M.induceOn (S k)).reducedEulerChar
  have htel : f m - f 0 = ∑ i : Fin m, (f (i.val + 1) - f i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1) - f k) m, Finset.sum_range_sub]
  have hlhs : (M.induceOn (S₀ ∪ Set.range v)).reducedEulerChar - (M.induceOn S₀).reducedEulerChar =
      f m - f 0 := by
    dsimp only [f]
    rw [hSm, hS0]
  rw [hlhs, htel, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f]
  rw [hstep i, reducedEulerChar_restrict_insert_sub hM (hv_mem i) (hnotMem i)]
  rfl

end LinkAndVertexInsertion

/-! ### 2. Eulerian sphere complement reciprocity and parity invariance -/

section EulerianReciprocity

/-- Pushing a precomplex forward along an injective vertex map preserves `eulerChar`. -/
private theorem eulerChar_map_of_injective {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f) :
    (K.map f).eulerChar = K.eulerChar := by
  let e : TauCeti.SetLike.Face K ≃ TauCeti.SetLike.Face (K.map f) :=
    { toFun := fun σ ↦ ⟨σ.1.image f, mem_map_iff.mpr ⟨σ.1, σ.2, rfl⟩⟩
      invFun := fun τ ↦
        let h := mem_map_iff.mp τ.2
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun σ ↦ Subtype.ext
        (Finset.image_injective hf (mem_map_iff.mp ⟨σ.1, σ.2, rfl⟩).choose_spec.2)
      right_inv := fun τ ↦ Subtype.ext (mem_map_iff.mp τ.2).choose_spec.2 }
  rw [eulerChar_def, eulerChar_def, ← finsum_comp_equiv e]
  exact finsum_congr fun σ ↦ by dsimp [e]; rw [Finset.card_image_of_injective σ.1 hf]

private theorem one_sub_eulerChar_of_isCombinatorialSphere {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {r : ℕ} (hK : K.IsCombinatorialSphere r) :
    1 - K.eulerChar = (-1 : ℤ) ^ (r + 1) := by
  have hVfin : Finite {v : ι // ({v} : Finset ι) ∈ K} :=
    (isFinite_iff_faces_finite.mpr hK.finite_faces).to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {v : ι // ({v} : Finset ι) ∈ K}
  let A := PaperLib.PreAbstractSimplicialComplex.activeComplex K
  let L : AbstractSimplicialComplex (Fin m) :=
    toAbstractSimplicialComplex (Fin m) (A.toPreAbstractSimplicialComplex.map e) fun y ↦
      mem_map_iff.mpr ⟨{e.symm y}, A.singleton_mem _, by simp⟩
  have hLsph : L.toPreAbstractSimplicialComplex.IsCombinatorialSphere r := by
    change (A.toPreAbstractSimplicialComplex.map e).IsCombinatorialSphere r
    rw [isCombinatorialSphere_map_iff e.injective,
      ← isCombinatorialSphere_map_iff Subtype.val_injective,
      PaperLib.PreAbstractSimplicialComplex.map_val_activeComplex]
    exact hK
  have hLeuler : L.eulerChar = K.eulerChar := by
    rw [AbstractSimplicialComplex.eulerChar_def]
    change (A.toPreAbstractSimplicialComplex.map e).eulerChar = K.eulerChar
    rw [eulerChar_map_of_injective e.injective,
      ← eulerChar_map_of_injective (f := Subtype.val) Subtype.val_injective,
      PaperLib.PreAbstractSimplicialComplex.map_val_activeComplex]
  have hLhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere L r :=
    PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_of_isCombinatorialSphere hLsph
  have hdim : ∀ σ ∈ L, σ.card ≤ r + 1 := fun σ hσ ↦ hLsph.isPure.card_le hσ
  have : Finite (TauCeti.SetLike.Face L) := Subtype.finite
  have heuler := L.eulerChar_eq_sum_bettiNumber (ZMod 2) hdim
  have hsum : ∑ n ∈ Finset.range (r + 1), (-1 : ℤ) ^ n * (L.bettiNumber (ZMod 2) n : ℤ) =
      1 + (-1 : ℤ) ^ r := by
    have hterm : ∀ n ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ n * (L.bettiNumber (ZMod 2) n : ℤ) =
          (if n = 0 then (-1 : ℤ) ^ n else 0) + (if n = r then (-1 : ℤ) ^ n else 0) := by
      intro n _
      rw [hLhom n]
      push_cast
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h0 : (0 : ℕ) ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    have hr : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self r)
    rw [(Finset.sum_ite_eq' _ _ _).trans (ite_eq_left h0),
      (Finset.sum_ite_eq' _ _ _).trans (ite_eq_left hr), pow_zero]
  rw [← hLeuler, heuler, hsum, pow_succ]
  ring

variable {ι : Type*} [DecidableEq ι]

/-- **Combinatorial-to-Eulerian sphere bridge**: every combinatorial `n`-sphere is an Eulerian
sphere complex of rank `n + 1`. -/
theorem IsCombinatorialSphere.isEulerianSphere {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hM : M.IsCombinatorialSphere n) : M.IsEulerianSphere (n + 1) := by
  refine isEulerianSphere_iff.mpr
    ⟨hM.finite_faces, fun σ hσ ↦ hM.isPure.card_le hσ,
      one_sub_eulerChar_of_isCombinatorialSphere hM, fun σ hσ ↦ ?_⟩
  have hle : σ.card ≤ n + 1 := hM.isPure.card_le hσ
  by_cases htop : σ.card = n + 1
  · rw [(hM.isPure.link_eq_bot_iff hσ).mpr htop, eulerChar_bot, htop, Nat.sub_self, pow_zero,
      sub_zero]
  · have hlt : σ.card ≤ n := by omega
    rw [one_sub_eulerChar_of_isCombinatorialSphere (hM.link_isCombinatorialSphere hσ hlt),
      show n - σ.card + 1 = n + 1 - σ.card by omega]

private theorem reducedEulerChar_restrict_eq_sum_augFaces {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (T : Set ι) [DecidablePred (· ∈ T)] :
    (K.induceOn T).reducedEulerChar =
      ∑ σ ∈ (insert ∅ hK.toFinset).filter (fun σ ↦ ∀ x ∈ σ, x ∈ T), (-1 : ℤ) ^ (σ.card + 1) := by
  have hKT : (K.induceOn T).faces.Finite := finite_faces_restrict hK T
  have hemp : (∅ : Finset ι) ∉ hKT.toFinset := fun h ↦
    ((K.induceOn T).isRelLowerSet_faces (hKT.mem_toFinset.mp h)).1.ne_empty rfl
  have hfilt : (insert ∅ hK.toFinset).filter (fun σ ↦ ∀ x ∈ σ, x ∈ T) =
      insert ∅ hKT.toFinset := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_insert, Set.Finite.mem_toFinset, mem_faces_iff,
      mem_induceOn_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | hσK, hsub⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hσK, hsub⟩
    · rintro (rfl | ⟨hσK, hsub⟩)
      · exact ⟨Or.inl rfl, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
      · exact ⟨Or.inr hσK, hsub⟩
  rw [hfilt, Finset.sum_insert hemp, Finset.card_empty, ← eulerChar_eq_sum_toFinset hKT,
    reducedEulerChar_def]
  ring

private theorem sum_powerset_neg_one_pow_card (U : Finset ι) :
    ∑ σ ∈ U.powerset, (-1 : ℤ) ^ σ.card = if U = ∅ then 1 else 0 := by
  have hprod := Finset.prod_add (fun _ ↦ (-1 : ℤ)) (fun _ ↦ (1 : ℤ)) U
  simp only [neg_add_cancel, Finset.prod_const, one_pow, mul_one] at hprod
  rw [← hprod]
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [ite_eq_right hne.ne_empty, zero_pow hne.card_pos.ne']

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  rw [← mul_pow]
  norm_num

private theorem neg_one_pow_mul_succ_eq_neg_sub {a b : ℕ} (hab : a ≤ b) :
    (-1 : ℤ) ^ b * (-1 : ℤ) ^ (a + 1) = -((-1 : ℤ) ^ (b - a)) := by
  have hb : (-1 : ℤ) ^ b = (-1 : ℤ) ^ (b - a) * (-1 : ℤ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  rw [hb, pow_succ]
  calc (-1 : ℤ) ^ (b - a) * (-1 : ℤ) ^ a * ((-1 : ℤ) ^ a * -1)
      = (-1 : ℤ) ^ (b - a) * ((-1 : ℤ) ^ a * (-1 : ℤ) ^ a) * (-1 : ℤ) := by ring
    _ = -((-1 : ℤ) ^ (b - a)) := by rw [neg_one_pow_mul_self]; ring

private theorem neg_neg_one_pow_sub_eq_succ_mul {a b : ℕ} (hab : a ≤ b) :
    -((-1 : ℤ) ^ (b - a)) = (-1 : ℤ) ^ (b + 1) * (-1 : ℤ) ^ a := by
  calc -((-1 : ℤ) ^ (b - a))
      = -((-1 : ℤ) ^ (b - a) * ((-1 : ℤ) ^ a * (-1 : ℤ) ^ a)) := by
        rw [neg_one_pow_mul_self, mul_one]
    _ = ((-1 : ℤ) ^ (b - a) * (-1 : ℤ) ^ a) * (-1 : ℤ) * (-1 : ℤ) ^ a := by ring
    _ = (-1 : ℤ) ^ (b + 1) * (-1 : ℤ) ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hab, ← pow_succ]

private theorem filter_augFaces_subset_eq_powerset {M : PreAbstractSimplicialComplex ι}
    {A : Finset (Finset ι)} (hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ M) (S : Set ι) [DecidablePred (· ∈ S)]
    {τ : Finset ι} (hτ : τ ∈ A) :
    A.filter (fun σ ↦ (∀ x ∈ σ, x ∈ S) ∧ σ ⊆ τ) = (τ.filter (· ∈ S)).powerset := by
  have hτA : τ = ∅ ∨ τ ∈ M := (hA τ).mp hτ
  ext σ
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, hA]
  refine ⟨fun ⟨_, hS, hsub⟩ x hx ↦ ⟨hsub hx, hS x hx⟩, fun hsub ↦ ⟨?_,
    fun x hx ↦ (hsub hx).2, fun x hx ↦ (hsub hx).1⟩⟩
  rcases σ.eq_empty_or_nonempty with rfl | hσne
  · exact Or.inl rfl
  · have hστ : σ ⊆ τ := fun x hx ↦ (hsub hx).1
    exact hτA.elim (fun h0 ↦ absurd (Finset.subset_empty.mp (h0 ▸ hστ)) hσne.ne_empty)
      (fun hτM ↦ Or.inr ((M.isRelLowerSet_faces hτM).2 hστ hσne))

/-- **Eulerian sphere complement reciprocity**: for an Eulerian sphere complex `M` of rank `d` and
any vertex subset `S : Set ι`, `\tilde{χ}(M[V(M) \setminus S]) = (-1)^d \tilde{χ}(M[S])`. -/
theorem IsEulerianSphere.reducedEulerChar_restrict_sdiff_eq {M : PreAbstractSimplicialComplex ι}
    {d : ℕ} (hM : M.IsEulerianSphere d) (S : Set ι) :
    (M.induceOn (M.vertices \ S)).reducedEulerChar =
      (-1 : ℤ) ^ d * (M.induceOn S).reducedEulerChar := by
  classical
  obtain ⟨hFin, hd, hchi, hlk⟩ := isEulerianSphere_iff.mp hM
  let A : Finset (Finset ι) := insert ∅ hFin.toFinset
  have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ M := fun σ ↦ by
    simp [A, Set.Finite.mem_toFinset, mem_faces_iff]
  rw [reducedEulerChar_restrict_eq_sum_augFaces hFin (M.vertices \ S),
    reducedEulerChar_restrict_eq_sum_augFaces hFin S, Finset.mul_sum]
  change ∑ σ ∈ A.filter (fun σ ↦ ∀ x ∈ σ, x ∈ M.vertices \ S), (-1 : ℤ) ^ (σ.card + 1) =
    ∑ σ ∈ A.filter (fun σ ↦ ∀ x ∈ σ, x ∈ S), (-1 : ℤ) ^ d * (-1 : ℤ) ^ (σ.card + 1)
  -- Step 1: Expand each outer term using the Eulerian coface-sum link identity.
  have hterm : ∀ σ ∈ A.filter (fun σ ↦ ∀ x ∈ σ, x ∈ S),
      (-1 : ℤ) ^ d * (-1 : ℤ) ^ (σ.card + 1) =
        ∑ τ ∈ A, if σ ⊆ τ then (-1 : ℤ) ^ (τ.card + 1) * (-1 : ℤ) ^ σ.card else 0 := by
    intro σ hσf
    have hσA : σ = ∅ ∨ σ ∈ M := (hA σ).mp (Finset.mem_filter.mp hσf).1
    have hσle : σ.card ≤ d := hσA.elim (fun h0 ↦ by simp [h0]) (hd σ)
    have hlkσ : 1 - (link M σ).eulerChar = (-1 : ℤ) ^ (d - σ.card) :=
      hσA.elim (fun h0 ↦ by simpa [h0] using hchi) (hlk σ)
    have hcof := sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hFin hσA
    change ∑ τ ∈ A.filter (σ ⊆ ·), (-1 : ℤ) ^ (τ.card - σ.card) = 1 - (link M σ).eulerChar at hcof
    rw [hlkσ] at hcof
    rw [neg_one_pow_mul_succ_eq_neg_sub hσle, ← hcof, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hστ : σ ⊆ τ
    · rw [ite_eq_left hστ, ite_eq_left hστ,
        neg_neg_one_pow_sub_eq_succ_mul (Finset.card_le_card hστ)]
    · rw [ite_eq_right hστ, ite_eq_right hστ]
  -- Step 2: Interchange the double summation over augmented faces `σ, τ ∈ A`.
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter (p := fun σ ↦ ∀ x ∈ σ, x ∈ S)]
  have hcomm : (∑ σ ∈ A, if ∀ x ∈ σ, x ∈ S then
        ∑ τ ∈ A, (if σ ⊆ τ then (-1 : ℤ) ^ (τ.card + 1) * (-1 : ℤ) ^ σ.card else 0) else 0) =
      ∑ τ ∈ A, ∑ σ ∈ A,
        if (∀ x ∈ σ, x ∈ S) ∧ σ ⊆ τ then (-1 : ℤ) ^ (τ.card + 1) * (-1 : ℤ) ^ σ.card else 0 := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hS : ∀ x ∈ σ, x ∈ S
    · rw [ite_eq_left hS]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases hστ : σ ⊆ τ
      · rw [ite_eq_left hστ, ite_eq_left ⟨hS, hστ⟩]
      · rw [ite_eq_right hστ, ite_eq_right fun h ↦ hστ h.2]
    · rw [ite_eq_right hS]
      exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hS h.1).symm
  rw [hcomm]
  -- Step 3: Collapse each inner alternating powerset sum to the complement indicator `τ ⊆ V \ S`.
  have hinner : ∀ τ ∈ A,
      (∑ σ ∈ A,
        if (∀ x ∈ σ, x ∈ S) ∧ σ ⊆ τ then (-1 : ℤ) ^ (τ.card + 1) * (-1 : ℤ) ^ σ.card else 0) =
      if ∀ x ∈ τ, x ∈ M.vertices \ S then (-1 : ℤ) ^ (τ.card + 1) else 0 := by
    intro τ hτ
    have hτA : τ = ∅ ∨ τ ∈ M := (hA τ).mp hτ
    rw [← Finset.sum_filter, filter_augFaces_subset_eq_powerset hA S hτ, ← Finset.mul_sum,
      sum_powerset_neg_one_pow_card]
    have hcond : τ.filter (· ∈ S) = ∅ ↔ ∀ x ∈ τ, x ∈ M.vertices \ S := by
      rw [Finset.filter_eq_empty_iff]
      refine ⟨fun hnot x hx ↦ ⟨?_, hnot hx⟩, fun h x hx ↦ (h x hx).2⟩
      exact hτA.elim (fun h0 ↦ False.elim (Finset.notMem_empty x (h0 ▸ hx)))
        (fun hτM ↦ mem_vertices_of_mem hτM hx)
    by_cases hc : ∀ x ∈ τ, x ∈ M.vertices \ S
    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, mul_one]
    · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]

/-- **Eulerian sphere complement parity**: on an Eulerian sphere complex `M`, complementary induced
subcomplexes have congruent reduced Euler characteristics modulo `2`. -/
theorem IsEulerianSphere.reducedEulerChar_restrict_sdiff_modEq_two
    {M : PreAbstractSimplicialComplex ι} {d : ℕ} (hM : M.IsEulerianSphere d) (S : Set ι) :
    (M.induceOn (M.vertices \ S)).reducedEulerChar ≡ (M.induceOn S).reducedEulerChar [ZMOD 2] := by
  rw [Int.modEq_iff_dvd, hM.reducedEulerChar_restrict_sdiff_eq S]
  rcases neg_one_pow_eq_or ℤ d with h1 | h1 <;> rw [h1]
  · simp
  · exact ⟨(M.induceOn S).reducedEulerChar, by ring⟩

/-- On an Eulerian sphere complex `M`, the difference between the reduced Euler characteristics of
`M.induceOn (M.vertices \ S)` and `M.induceOn S` is even. -/
theorem IsEulerianSphere.even_reducedEulerChar_restrict_sdiff_sub
    {M : PreAbstractSimplicialComplex ι} {d : ℕ} (hM : M.IsEulerianSphere d) (S : Set ι) :
    Even ((M.induceOn (M.vertices \ S)).reducedEulerChar - (M.induceOn S).reducedEulerChar) := by
  rw [even_iff_two_dvd]
  exact Int.ModEq.dvd (hM.reducedEulerChar_restrict_sdiff_modEq_two S).symm

/-- On an Eulerian sphere complex `M`, `\tilde{χ}(M[V(M) \setminus S])` is even iff
`\tilde{χ}(M[S])` is even. -/
theorem IsEulerianSphere.even_reducedEulerChar_restrict_sdiff_iff
    {M : PreAbstractSimplicialComplex ι} {d : ℕ} (hM : M.IsEulerianSphere d) (S : Set ι) :
    Even (M.induceOn (M.vertices \ S)).reducedEulerChar ↔
      Even (M.induceOn S).reducedEulerChar := by
  rw [hM.reducedEulerChar_restrict_sdiff_eq S]
  rcases neg_one_pow_eq_or ℤ d with h1 | h1 <;> simp [h1]

/-- **Combinatorial sphere complement reciprocity**: for a combinatorial `n`-sphere `M` and any
`S : Set ι`, `\tilde{χ}(M[V(M) \setminus S]) = (-1)^{n + 1} \tilde{χ}(M[S])`. -/
theorem IsCombinatorialSphere.reducedEulerChar_restrict_sdiff_eq
    {M : PreAbstractSimplicialComplex ι} {n : ℕ} (hM : M.IsCombinatorialSphere n) (S : Set ι) :
    (M.induceOn (M.vertices \ S)).reducedEulerChar =
      (-1 : ℤ) ^ (n + 1) * (M.induceOn S).reducedEulerChar :=
  hM.isEulerianSphere.reducedEulerChar_restrict_sdiff_eq S

/-- **Combinatorial sphere complement parity**: for a combinatorial `n`-sphere `M`, complementary
induced subcomplexes have congruent reduced Euler characteristics modulo `2`. -/
theorem IsCombinatorialSphere.reducedEulerChar_restrict_sdiff_modEq_two
    {M : PreAbstractSimplicialComplex ι} {n : ℕ} (hM : M.IsCombinatorialSphere n) (S : Set ι) :
    (M.induceOn (M.vertices \ S)).reducedEulerChar ≡ (M.induceOn S).reducedEulerChar [ZMOD 2] :=
  hM.isEulerianSphere.reducedEulerChar_restrict_sdiff_modEq_two S

/-- For a combinatorial `n`-sphere `M`, `\tilde{χ}(M[V(M) \setminus S]) - \tilde{χ}(M[S])` is
even. -/
theorem IsCombinatorialSphere.even_reducedEulerChar_restrict_sdiff_sub
    {M : PreAbstractSimplicialComplex ι} {n : ℕ} (hM : M.IsCombinatorialSphere n) (S : Set ι) :
    Even ((M.induceOn (M.vertices \ S)).reducedEulerChar - (M.induceOn S).reducedEulerChar) :=
  hM.isEulerianSphere.even_reducedEulerChar_restrict_sdiff_sub S

/-- For a combinatorial `n`-sphere `M`, `\tilde{χ}(M[V(M) \setminus S])` is even iff
`\tilde{χ}(M[S])` is even. -/
theorem IsCombinatorialSphere.even_reducedEulerChar_restrict_sdiff_iff
    {M : PreAbstractSimplicialComplex ι} {n : ℕ} (hM : M.IsCombinatorialSphere n) (S : Set ι) :
    Even (M.induceOn (M.vertices \ S)).reducedEulerChar ↔
      Even (M.induceOn S).reducedEulerChar :=
  hM.isEulerianSphere.even_reducedEulerChar_restrict_sdiff_iff S

end EulerianReciprocity

/-! ### 3. Lower links and Banchoff's piecewise-linear Poincaré–Hopf theorem -/

section LowerLinkAndBanchoff

variable {ι : Type*} [DecidableEq ι]

/-- The lower link `\underline{\mathrm{lk}}_K(h, σ)` of a simplex `σ` in `K` with respect to a
vertex function `h : ι → ℝ`: the full subcomplex of `link K σ` induced by vertices strictly below
every vertex of `σ` under `h`. -/
@[expose]
def lowerLink (K : PreAbstractSimplicialComplex ι) (h : ι → ℝ) (σ : Finset ι) :
    PreAbstractSimplicialComplex ι :=
  (link K σ).induceOn {w : ι | ∀ u ∈ σ, h w < h u}

/-- Definitional equation for `PreAbstractSimplicialComplex.lowerLink`. -/
theorem lowerLink_def (K : PreAbstractSimplicialComplex ι) (h : ι → ℝ) (σ : Finset ι) :
    lowerLink K h σ = (link K σ).induceOn {w : ι | ∀ u ∈ σ, h w < h u} := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.lowerLink`. -/
@[simp, grind =]
theorem mem_lowerLink_iff {K : PreAbstractSimplicialComplex ι} {h : ι → ℝ} {σ ρ : Finset ι} :
    ρ ∈ lowerLink K h σ ↔ ρ ∈ link K σ ∧ (ρ : Set ι) ⊆ {w : ι | ∀ u ∈ σ, h w < h u} := Iff.rfl

/-- Pointwise vertex-inequality form of face membership in `lowerLink K h σ`. -/
theorem mem_lowerLink_iff_forall {K : PreAbstractSimplicialComplex ι} {h : ι → ℝ}
    {σ ρ : Finset ι} :
    ρ ∈ lowerLink K h σ ↔ ρ ∈ link K σ ∧ ∀ w ∈ ρ, ∀ u ∈ σ, h w < h u := Iff.rfl

/-- Every lower link `lowerLink K h σ` is a subcomplex of `link K σ`. -/
theorem lowerLink_le_link (K : PreAbstractSimplicialComplex ι) (h : ι → ℝ) (σ : Finset ι) :
    lowerLink K h σ ≤ link K σ :=
  (link K σ).induceOn_le _

/-- If `K` has finitely many faces, then `lowerLink K h σ` has finitely many faces. -/
theorem finite_faces_lowerLink {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (h : ι → ℝ) (σ : Finset ι) : (lowerLink K h σ).faces.Finite :=
  finite_faces_restrict (hK.subset link_le) _

/-- The lower link of the empty simplex `∅` is the whole complex `K`. -/
@[simp, grind =]
theorem lowerLink_empty (K : PreAbstractSimplicialComplex ι) (h : ι → ℝ) :
    lowerLink K h ∅ = K := by
  simp [lowerLink_def, induceOn_univ]

/-- The lower link of a singleton `{v}` is `(link K {v}).induceOn {w | h w < h v}`. -/
@[simp, grind =]
theorem lowerLink_singleton (K : PreAbstractSimplicialComplex ι) (h : ι → ℝ) (v : ι) :
    lowerLink K h {v} = (link K {v}).induceOn {w : ι | h w < h v} := by
  rw [lowerLink_def]
  congr 1
  ext w
  simp

/-- When `h u = h v`, the lower link of `{u, v}` is `(link K {u, v}).induceOn {w | h w < h u}`. -/
theorem lowerLink_pair_of_eq {K : PreAbstractSimplicialComplex ι} {h : ι → ℝ} {u v : ι}
    (huv : h u = h v) :
    lowerLink K h {u, v} = (link K {u, v}).induceOn {w : ι | h w < h u} := by
  rw [lowerLink_def]
  congr 1
  ext w
  simp [huv]

/-- Iterated-link compatibility: for `u ≠ v` with `h u = h v`, restricting `link (link K {u}) {v}`
to `{w | h w < h u}` yields the edge lower link `lowerLink K h {u, v}`. -/
theorem lowerLink_link_singleton {K : PreAbstractSimplicialComplex ι} {h : ι → ℝ} {u v : ι}
    (hne : u ≠ v) (huv : h u = h v) :
    (link (link K {u}) {v}).induceOn {w : ι | h w < h u} = lowerLink K h {u, v} := by
  have hdis : Disjoint ({u} : Finset ι) {v} := Finset.disjoint_singleton.mpr hne
  have hunion : ({u} : Finset ι) ∪ {v} = {u, v} := by ext x; simp
  rw [link_link hdis, hunion, lowerLink_pair_of_eq huv]

/-- Iterated lower-link identity: for `u ≠ v` with `h u = h v`, the lower link of `{v}` inside
`link K {u}` coincides with `lowerLink K h {u, v}`. -/
theorem lowerLink_link_singleton_eq {K : PreAbstractSimplicialComplex ι} {h : ι → ℝ} {u v : ι}
    (hne : u ≠ v) (huv : h u = h v) :
    lowerLink (link K {u}) h {v} = lowerLink K h {u, v} := by
  rw [lowerLink_singleton, ← huv]
  exact lowerLink_link_singleton hne huv

/-- **Banchoff's piecewise-linear Poincaré–Hopf theorem**: for any finite simplicial precomplex `K`
and any vertex function `h : ι → ℝ` without ties along edges of `K`, the critical-point indices
`-\tilde{χ}(\underline{\mathrm{lk}}_K(h, \{v\}))` over the active vertices of `K` sum to `χ(K)`. -/
theorem sum_neg_reducedEulerChar_lowerLink_eq_eulerChar {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {h : ι → ℝ}
    (h_inj : ∀ u v : ι, ({u, v} : Finset ι) ∈ K → u ≠ v → h u ≠ h v) :
    ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset,
      -((lowerLink K h {v}).reducedEulerChar) = K.eulerChar := by
  classical
  let V : Finset ι := (K.isFinite_of_finite_faces hK).toFinset
  let F : ι → Finset (Finset ι) := fun v ↦
    hK.toFinset.filter fun σ ↦ v ∈ σ ∧ ∀ w ∈ σ, w ≠ v → h w < h v
  -- Step 1: Verify that the `h`-maximizing vertex fibers `F v` are pairwise disjoint.
  have hdisj : (V : Set ι).PairwiseDisjoint F := by
    intro v₁ _ v₂ _ hne
    refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ ?_
    obtain ⟨_, hv₁, hlt₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_, hv₂, hlt₂⟩ := Finset.mem_filter.mp h₂
    exact lt_asymm (hlt₁ v₂ hv₂ hne.symm) (hlt₂ v₁ hv₁ hne)
  -- Step 2: Show every face of `K` attains its unique `h`-maximum at some active vertex `v ∈ V`.
  have hbiUnion : V.biUnion F = hK.toFinset := by
    ext σ
    simp only [Finset.mem_biUnion, F, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hσ, _⟩ ↦ hσ, fun hσFin ↦ ?_⟩
    have hσ : σ ∈ K := hK.mem_toFinset.mp hσFin
    have hσne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
    obtain ⟨v, hvσ, hvmax⟩ := Finset.mem_image.mp (Finset.max'_mem (σ.image h) (hσne.image h))
    have hvV : v ∈ V := (K.isFinite_of_finite_faces hK).mem_toFinset.mpr
      (mem_vertices_of_mem hσ hvσ)
    refine ⟨v, hvV, hσFin, hvσ, fun w hwσ hwv ↦ lt_of_le_of_ne ?_ ?_⟩
    · rw [hvmax]
      exact Finset.le_max' (σ.image h) (h w) (Finset.mem_image_of_mem h hwσ)
    · have hpair : ({w, v} : Finset ι) ∈ K :=
        (K.isRelLowerSet_faces hσ).2
          (Finset.insert_subset_iff.mpr ⟨hwσ, Finset.singleton_subset_iff.mpr hvσ⟩)
          (Finset.insert_nonempty w {v})
      exact h_inj w v hpair hwv
  -- Step 3: Evaluate each fiber sum as `-\tilde{χ}(lowerLink K h {v})` via `σ ↦ σ.erase v`.
  have hfiber : ∀ v ∈ V,
      ∑ σ ∈ F v, (-1 : ℤ) ^ (σ.card + 1) = -((lowerLink K h {v}).reducedEulerChar) := by
    intro v hvV
    have hvK : ({v} : Finset ι) ∈ K := (K.isFinite_of_finite_faces hK).mem_toFinset.mp hvV
    have hvF : ({v} : Finset ι) ∈ F v := Finset.mem_filter.mpr
      ⟨hK.mem_toFinset.mpr hvK, Finset.mem_singleton_self v,
        fun w hw hwv ↦ absurd (Finset.mem_singleton.mp hw) hwv⟩
    have hLkFin : (lowerLink K h {v}).faces.Finite := finite_faces_lowerLink hK h {v}
    rw [← Finset.add_sum_erase (F v) _ hvF, Finset.card_singleton]
    have hbij : ∑ σ ∈ (F v).erase {v}, (-1 : ℤ) ^ (σ.card + 1) =
        ∑ ρ ∈ hLkFin.toFinset, -((-1 : ℤ) ^ (ρ.card + 1)) := by
      refine Finset.sum_bij (fun σ _ ↦ σ.erase v) ?_ ?_ ?_ ?_
      · intro σ hσer
        obtain ⟨hσne_v, hσF⟩ := Finset.mem_erase.mp hσer
        obtain ⟨hσFin, hvσ, hlt⟩ := Finset.mem_filter.mp hσF
        have hρne : (σ.erase v).Nonempty := by
          refine Finset.nonempty_iff_ne_empty.mpr fun heq ↦ hσne_v ?_
          rw [← Finset.insert_erase hvσ, heq]
          rfl
        refine hLkFin.mem_toFinset.mpr (mem_lowerLink_iff_forall.mpr ⟨mem_link_nonempty.mpr
          ⟨hρne, Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ), ?_⟩, ?_⟩)
        · rw [Finset.union_singleton, Finset.insert_erase hvσ]
          exact hK.mem_toFinset.mp hσFin
        · intro w hw u hu
          rw [Finset.mem_singleton.mp hu]
          exact hlt w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
      · intro σ₁ h₁ σ₂ h₂ heq
        have hv₁ : v ∈ σ₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp h₁).2).2.1
        have hv₂ : v ∈ σ₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp h₂).2).2.1
        rw [← Finset.insert_erase hv₁, heq, Finset.insert_erase hv₂]
      · intro ρ hρFin
        obtain ⟨hρlk, hρlt⟩ := mem_lowerLink_iff_forall.mp (hLkFin.mem_toFinset.mp hρFin)
        obtain ⟨⟨x, hx⟩, hdis, hρvK⟩ := mem_link_nonempty.mp hρlk
        have hvρ : v ∉ ρ := Finset.disjoint_singleton_right.mp hdis
        have hinsK : insert v ρ ∈ K := by rwa [← Finset.union_singleton]
        refine ⟨insert v ρ, Finset.mem_erase.mpr ⟨fun heq ↦ hvρ ?_, Finset.mem_filter.mpr
          ⟨hK.mem_toFinset.mpr hinsK, Finset.mem_insert_self v ρ, fun w hw hwv ↦ ?_⟩⟩,
          Finset.erase_insert hvρ⟩
        · have hxmem : x ∈ ({v} : Finset ι) := heq ▸ Finset.mem_insert_of_mem hx
          exact Finset.mem_singleton.mp hxmem ▸ hx
        · exact hρlt w ((Finset.mem_insert.mp hw).resolve_left hwv) v (Finset.mem_singleton_self v)
      · intro σ hσer
        have hvσ : v ∈ σ := (Finset.mem_filter.mp (Finset.mem_erase.mp hσer).2).2.1
        rw [← Finset.card_erase_add_one hvσ, pow_succ]
        ring
    rw [hbij, Finset.sum_neg_distrib, ← eulerChar_eq_sum_toFinset hLkFin, reducedEulerChar_def]
    norm_num
    ring
  rw [eulerChar_eq_sum_toFinset hK, ← hbiUnion, Finset.sum_biUnion hdisj,
    Finset.sum_congr rfl hfiber]

end LowerLinkAndBanchoff

/-! ### 4. Concrete positive and negative benchmarks on `∂Δ³ ≅ S²` -/

section Benchmarks

/-- At the strict minimum `0 : Fin 4` of `i ↦ (i : ℝ)` on `∂Δ³`, the lower link is `⊥`. -/
theorem lowerLink_simplexBoundary_fin_four_zero :
    lowerLink (simplexBoundary (Finset.univ : Finset (Fin 4)))
      (fun i : Fin 4 ↦ (i.val : ℝ)) {0} = ⊥ := by
  have hemp : {w : Fin 4 | (w.val : ℝ) < ((0 : Fin 4).val : ℝ)} = ∅ := by
    ext w; fin_cases w <;> norm_num
  rw [lowerLink_singleton, hemp, induceOn_empty]

/-- At the regular vertex `1 : Fin 4` of `i ↦ (i : ℝ)` on `∂Δ³`, the lower link is `point 0`. -/
theorem lowerLink_simplexBoundary_fin_four_one :
    lowerLink (simplexBoundary (Finset.univ : Finset (Fin 4)))
      (fun i : Fin 4 ↦ (i.val : ℝ)) {1} = point 0 := by
  have hsdiff : (Finset.univ : Finset (Fin 4)) \ {1} = {0, 2, 3} := by decide
  have hset : {w : Fin 4 | (w.val : ℝ) < ((1 : Fin 4).val : ℝ)} = ({0} : Set (Fin 4)) := by
    ext w; fin_cases w <;> norm_num
  rw [lowerLink_singleton, link_simplexBoundary (Finset.subset_univ {1}), hsdiff, hset]
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_induceOn_iff, mem_simplexBoundary, mem_point]
  refine ⟨fun ⟨⟨hne, _⟩, hsub⟩ ↦ Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨hne, fun x hx ↦ Set.mem_singleton_iff.mp (hsub hx)⟩, ?_⟩
  rintro rfl
  exact ⟨⟨Finset.singleton_nonempty 0, by decide⟩, by simp⟩

/-- At the regular vertex `2 : Fin 4` of `i ↦ (i : ℝ)` on `∂Δ³`, the lower link is the edge
`simplex {0, 1}`. -/
theorem lowerLink_simplexBoundary_fin_four_two :
    lowerLink (simplexBoundary (Finset.univ : Finset (Fin 4)))
      (fun i : Fin 4 ↦ (i.val : ℝ)) {2} = simplex {0, 1} := by
  have hsdiff : (Finset.univ : Finset (Fin 4)) \ {2} = {0, 1, 3} := by decide
  have hset : {w : Fin 4 | (w.val : ℝ) < ((2 : Fin 4).val : ℝ)} =
      (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext w; fin_cases w <;> norm_num
  rw [lowerLink_singleton, link_simplexBoundary (Finset.subset_univ {2}), hsdiff, hset]
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_induceOn_iff, mem_simplexBoundary, mem_simplex, Finset.coe_subset]
  exact ⟨fun ⟨⟨hne, _⟩, hsub⟩ ↦ ⟨hne, hsub⟩,
    fun ⟨hne, hsub⟩ ↦ ⟨⟨hne, lt_of_le_of_lt hsub (by decide)⟩, hsub⟩⟩

/-- At the strict maximum `3 : Fin 4` of `i ↦ (i : ℝ)` on `∂Δ³`, the lower link is the hollow
triangle `simplexBoundary {0, 1, 2}`. -/
theorem lowerLink_simplexBoundary_fin_four_three :
    lowerLink (simplexBoundary (Finset.univ : Finset (Fin 4)))
      (fun i : Fin 4 ↦ (i.val : ℝ)) {3} = simplexBoundary {0, 1, 2} := by
  have hsdiff : (Finset.univ : Finset (Fin 4)) \ {3} = {0, 1, 2} := by decide
  rw [lowerLink_singleton, link_simplexBoundary (Finset.subset_univ {3}), hsdiff]
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_induceOn_iff, and_iff_left_iff_imp]
  intro hρ x hx
  have hxsub : x ∈ ({0, 1, 2} : Finset (Fin 4)) := (mem_simplexBoundary.mp hρ).2.subset hx
  fin_cases x <;> simp_all

/-- Positive Banchoff benchmark on `∂Δ³ ≅ S²`: for the edge-injective height function
`i ↦ (i : ℝ)` on `Fin 4`, the lower-link critical indices sum to `2 = χ(∂Δ³)`. -/
theorem banchoff_sum_simplexBoundary_fin_four_morse :
    let K := simplexBoundary (Finset.univ : Finset (Fin 4))
    let hK := finite_faces_simplexBoundary (Finset.univ : Finset (Fin 4))
    ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset,
      -((lowerLink K (fun i : Fin 4 ↦ (i.val : ℝ)) {v}).reducedEulerChar) = 2 ∧
    K.eulerChar = 2 := by
  let K := simplexBoundary (Finset.univ : Finset (Fin 4))
  let hK := finite_faces_simplexBoundary (Finset.univ : Finset (Fin 4))
  have hchi : K.eulerChar = 2 := by
    rw [eulerChar_simplexBoundary (d := 3) (by decide)]
    norm_num
  have hsum : ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset,
      -((lowerLink K (fun i : Fin 4 ↦ (i.val : ℝ)) {v}).reducedEulerChar) = K.eulerChar :=
    sum_neg_reducedEulerChar_lowerLink_eq_eulerChar hK fun u v _ huv hv_eq ↦
      huv (Fin.ext (Nat.cast_injective hv_eq))
  exact ⟨hsum.trans hchi, hchi⟩

/-- Negative sharpness benchmark on `∂Δ³ ≅ S²`: for the constant function `fun _ ↦ 0` (which has
ties along every edge), the sum of `-\tilde{χ}(\underline{\mathrm{lk}}_{∂Δ³}(0, \{v\}))` over the
active vertices equals `4 ≠ χ(∂Δ³)`. -/
theorem banchoff_sum_simplexBoundary_fin_four_const_ne :
    let K := simplexBoundary (Finset.univ : Finset (Fin 4))
    let hK := finite_faces_simplexBoundary (Finset.univ : Finset (Fin 4))
    ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset,
      -((lowerLink K (fun _ : Fin 4 ↦ (0 : ℝ)) {v}).reducedEulerChar) = 4 ∧
    ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset,
      -((lowerLink K (fun _ : Fin 4 ↦ (0 : ℝ)) {v}).reducedEulerChar) ≠ K.eulerChar := by
  let K := simplexBoundary (Finset.univ : Finset (Fin 4))
  let hK := finite_faces_simplexBoundary (Finset.univ : Finset (Fin 4))
  have hV : (K.isFinite_of_finite_faces hK).toFinset = Finset.univ := by
    ext v
    rw [(K.isFinite_of_finite_faces hK).mem_toFinset, mem_vertices]
    simp only [Finset.mem_univ, iff_true, K, mem_simplexBoundary]
    exact ⟨Finset.singleton_nonempty v,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
        have hc := congrArg Finset.card h; simp at hc⟩⟩
  have hbot : ∀ v : Fin 4, lowerLink K (fun _ : Fin 4 ↦ (0 : ℝ)) {v} = ⊥ := fun v ↦ by
    rw [lowerLink_singleton]
    have hemp : {w : Fin 4 | (0 : ℝ) < 0} = ∅ := by ext; simp
    rw [hemp, induceOn_empty]
  have h4 : ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset,
      -((lowerLink K (fun _ : Fin 4 ↦ (0 : ℝ)) {v}).reducedEulerChar) = 4 := by
    rw [hV]
    simp_rw [hbot, reducedEulerChar_bot]
    norm_num
  have hchi : K.eulerChar = 2 := banchoff_sum_simplexBoundary_fin_four_morse.2
  exact ⟨h4, by rw [h4, hchi]; decide⟩

/-- Complement-reciprocity benchmark on `∂Δ³ ≅ S²` (`IsCombinatorialSphere _ 2`, rank `3`):
for `S = ∅`, `\tilde{χ}(∂Δ³[V \setminus ∅]) = +1` and `(-1)^3 \tilde{χ}(∂Δ³[∅]) = +1`. -/
theorem complement_reciprocity_simplexBoundary_fin_four_witness :
    let M := simplexBoundary (Finset.univ : Finset (Fin 4))
    M.IsCombinatorialSphere 2 ∧ M.IsEulerianSphere 3 ∧
      (M.induceOn (M.vertices \ ∅)).reducedEulerChar = 1 ∧
      (M.induceOn (∅ : Set (Fin 4))).reducedEulerChar = -1 := by
  let M := simplexBoundary (Finset.univ : Finset (Fin 4))
  have hsph : M.IsCombinatorialSphere 2 := isCombinatorialSphere_simplexBoundary (by decide)
  have heul : M.IsEulerianSphere 3 := hsph.isEulerianSphere
  have h0 : (M.induceOn (∅ : Set (Fin 4))).reducedEulerChar = -1 := by
    rw [induceOn_empty, reducedEulerChar_bot]
  have h1 : (M.induceOn (M.vertices \ ∅)).reducedEulerChar = 1 := by
    rw [hsph.reducedEulerChar_restrict_sdiff_eq ∅, h0]
    norm_num
  exact ⟨hsph, heul, h1, h0⟩

end Benchmarks

end PreAbstractSimplicialComplex
