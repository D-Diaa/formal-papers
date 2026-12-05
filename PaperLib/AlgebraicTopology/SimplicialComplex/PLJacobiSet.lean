module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LowerLink
public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedBetti

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link

/-!
# Edelsbrunner–Harer Piecewise Linear Jacobi Sets and Even-Degree Lemma

Edelsbrunner–Harer piecewise linear Jacobi sets on simplicial precomplexes: critical pencil ratio
`λ*(u, v) = (f(v) - f(u)) / (g(u) - g(v))`, affine pencil `h_λ = f + λ g`, symmetric edge
multiplicity `mult(uv; 𝔽)` over an arbitrary division ring `𝔽`, `1`-dimensional Jacobi subcomplex
`plJacobiComplex`, general position `IsPLGenericAt`, signed Euler-jump identity and
multiplicity-weighted Even-Degree Lemma at vertices with Eulerian/combinatorial sphere links,
dimension-`2` unweighted Even-Degree Lemma (including closed weak `2`-pseudomanifolds), and
concrete witnesses on `∂Δ³ ≅ S²` and `C₃ * C₆ ≅ S³` (multiplicity `2`, weighted degree `6`, odd
unweighted degree `5`).

## Main declarations

- `PreAbstractSimplicialComplex.plJacobiCritRatio`, `PreAbstractSimplicialComplex.plJacobiPencil`,
  `PreAbstractSimplicialComplex.plJacobiMult`, `PreAbstractSimplicialComplex.plJacobiComplex`,
  `PreAbstractSimplicialComplex.plJacobiCritRatio_symm`,
  `PreAbstractSimplicialComplex.plJacobiPencil_eq_at_endpoints`,
  `PreAbstractSimplicialComplex.plJacobiMult_symm`,
  `PreAbstractSimplicialComplex.pair_mem_plJacobiComplex_iff`,
  `PreAbstractSimplicialComplex.plJacobiComplex_le`,
  `PreAbstractSimplicialComplex.plJacobiComplex_le_skeleton_one`,
  `PreAbstractSimplicialComplex.oneSkeleton_adj_plJacobiComplex_iff`.
- `PreAbstractSimplicialComplex.IsPLGenericAt`,
  `PreAbstractSimplicialComplex.IsPLGenericAt.plJacobiPencil_critRatio_ne`,
  `PreAbstractSimplicialComplex.signed_reducedEulerChar_lowerLink_eq_of_edge_ne`,
  `PreAbstractSimplicialComplex.IsPLGenericAt.signed_reducedEulerChar_lowerLink_eq`,
  `PreAbstractSimplicialComplex.even_sum_plJacobiMult_of_edge_ne`,
  `PreAbstractSimplicialComplex.IsPLGenericAt.even_sum_plJacobiMult`,
  `PreAbstractSimplicialComplex.IsPLGenericAt.even_sum_plJacobiMult_of_isCombinatorialSphere`.
- `PreAbstractSimplicialComplex.plJacobiMult_le_one_of_link_eq_simplexBoundary`,
  `PreAbstractSimplicialComplex.plJacobiMult_le_one_of_link_isCombinatorialSphere_zero`,
  `PreAbstractSimplicialComplex.plJacobiMult_eq_ite_adj_of_link_isCombinatorialSphere_zero`,
  `PreAbstractSimplicialComplex.IsPLGenericAt.even_ncard_adj_plJacobiComplex_of_sphere_zero`,
  `PreAbstractSimplicialComplex.IsPLGenericAt.even_ncard_adj_plJacobiComplex_of_simplexBoundary`,
  `PreAbstractSimplicialComplex.IsPLGenericAt.even_ncard_adj_plJacobiComplex_of_pseudomanifold`.
- `PreAbstractSimplicialComplex.exists_plJacobiComplex_witness_fin_four`,
  `PreAbstractSimplicialComplex.threeSixJoin`, `PreAbstractSimplicialComplex.threeSixFacets`,
  `PreAbstractSimplicialComplex.threeSixJoin_eq_ofFacetFinset`,
  `PreAbstractSimplicialComplex.isCombinatorialSphere_sixCycle`,
  `PreAbstractSimplicialComplex.isCombinatorialSphere_threeSixJoin`,
  `PreAbstractSimplicialComplex.isEulerianSphere_link_threeSixJoin_inl_zero`,
  `PreAbstractSimplicialComplex.threeSixWitnessF`, `PreAbstractSimplicialComplex.threeSixWitnessG`,
  `PreAbstractSimplicialComplex.threeSixJoin_witness`,
  `PreAbstractSimplicialComplex.exists_threeSixJoin_multiplicity_two_odd_unweighted_degree`.
-/

@[expose] public section

noncomputable section

namespace PreAbstractSimplicialComplex

/-! ### 1. Edelsbrunner–Harer critical ratio, multiplicity, and Jacobi subcomplex -/

section Definitions

variable {ι : Type*}

/-- The Edelsbrunner–Harer critical pencil ratio `λ*(u, v) = (f(v) - f(u)) / (g(u) - g(v))`,
taking the real-division-by-zero default `0` when `g(u) = g(v)`. -/
def plJacobiCritRatio (f g : ι → ℝ) (u v : ι) : ℝ :=
  (f v - f u) / (g u - g v)

/-- Definitional equation for `PreAbstractSimplicialComplex.plJacobiCritRatio`. -/
theorem plJacobiCritRatio_def (f g : ι → ℝ) (u v : ι) :
    plJacobiCritRatio f g u v = (f v - f u) / (g u - g v) := rfl

/-- Symmetry of the critical pencil ratio: `λ*(v, u) = λ*(u, v)`. -/
theorem plJacobiCritRatio_symm (f g : ι → ℝ) (u v : ι) :
    plJacobiCritRatio f g v u = plJacobiCritRatio f g u v := by
  rw [plJacobiCritRatio_def, plJacobiCritRatio_def,
    show f u - f v = -(f v - f u) by ring, show g v - g u = -(g u - g v) by ring, neg_div_neg_eq]

/-- When `g(u) ≠ g(v)`, the pencil `f + λ*(u, v) g` takes the same value at `u` and `v`. -/
theorem plJacobiPencil_eq_at_endpoints {f g : ι → ℝ} {u v : ι} (huv : g u ≠ g v) :
    f u + plJacobiCritRatio f g u v * g u = f v + plJacobiCritRatio f g u v * g v := by
  have hsub : g u - g v ≠ 0 := sub_ne_zero.mpr huv
  rw [plJacobiCritRatio_def]; field_simp; ring

/-- The affine pencil vertex function `h_λ(w) = f(w) + λ g(w)` associated with `f, g : ι → ℝ` and
parameter `λ : ℝ`. -/
def plJacobiPencil (f g : ι → ℝ) (lam : ℝ) (w : ι) : ℝ :=
  f w + lam * g w

/-- Definitional equation for `PreAbstractSimplicialComplex.plJacobiPencil`. -/
theorem plJacobiPencil_def (f g : ι → ℝ) (lam : ℝ) :
    plJacobiPencil f g lam = fun w ↦ f w + lam * g w :=
  rfl

/-- Pointwise evaluation of `PreAbstractSimplicialComplex.plJacobiPencil`. -/
@[simp, grind =]
theorem plJacobiPencil_apply (f g : ι → ℝ) (lam : ℝ) (w : ι) :
    plJacobiPencil f g lam w = f w + lam * g w :=
  rfl

/-- When `g(u) ≠ g(v)`, `plJacobiPencil f g (plJacobiCritRatio f g u v)` agrees at `u` and `v`. -/
theorem plJacobiPencil_critRatio_eq {f g : ι → ℝ} {u v : ι} (huv : g u ≠ g v) :
    plJacobiPencil f g (plJacobiCritRatio f g u v) u =
      plJacobiPencil f g (plJacobiCritRatio f g u v) v :=
  plJacobiPencil_eq_at_endpoints huv

/-- Exact pencil difference identity `(f(w) + λ g(w)) - (f(u) + λ g(u)) = (g(w) - g(u)) *
(λ - λ*(u, w))` whenever `g(w) ≠ g(u)`. -/
theorem plJacobiPencil_sub_critRatio {f g : ι → ℝ} (lam : ℝ) {u w : ι} (hg : g w ≠ g u) :
    plJacobiPencil f g lam w - plJacobiPencil f g lam u =
      (g w - g u) * (lam - plJacobiCritRatio f g u w) := by
  have hsub : g u - g w ≠ 0 := sub_ne_zero.mpr hg.symm
  rw [plJacobiPencil_apply, plJacobiPencil_apply, plJacobiCritRatio_def]
  field_simp
  ring

end Definitions

section MultiplicityAndSubcomplex

/-- Classical decidability helper for local simplicial operations. -/
local instance (priority := 10) instPLJacobiSetPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {ι : Type*}

/-- Edelsbrunner–Harer edge multiplicity `mult_{f, g}(uv; 𝔽)` over a division ring `𝔽`: equal to
`0` unless `u ≠ v`, `{u, v} ∈ K`, and `g(u) ≠ g(v)`, in which case it is the total reduced Betti
number of the lower link of `{u, v}` with respect to `f + λ*(u, v) g`. -/
def plJacobiMult [DecidableEq ι] [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (f g : ι → ℝ) (u v : ι) : ℕ :=
  if u = v ∨ ({u, v} : Finset ι) ∉ K ∨ g u = g v then 0
  else (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u v)) {u, v}).totalReducedBetti 𝔽

/-- Definitional equation for `PreAbstractSimplicialComplex.plJacobiMult`. -/
theorem plJacobiMult_def [DecidableEq ι] [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (f g : ι → ℝ) (u v : ι) :
    K.plJacobiMult 𝔽 f g u v =
      if u = v ∨ ({u, v} : Finset ι) ∉ K ∨ g u = g v then 0
      else (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u v))
        {u, v}).totalReducedBetti 𝔽 :=
  rfl

/-- Diagonal edge multiplicity vanishes: `mult_{f, g}(uu; 𝔽) = 0`. -/
@[simp, grind =]
theorem plJacobiMult_self [DecidableEq ι] [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (f g : ι → ℝ) (u : ι) :
    K.plJacobiMult 𝔽 f g u u = 0 := by
  rw [plJacobiMult_def, ite_eq_left (Or.inl rfl)]

/-- Edge multiplicity vanishes on non-edges `{u, v} ∉ K`. -/
theorem plJacobiMult_of_notMem [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    (f g : ι → ℝ) {u v : ι} (h : ({u, v} : Finset ι) ∉ K) :
    K.plJacobiMult 𝔽 f g u v = 0 := by
  rw [plJacobiMult_def, ite_eq_left (Or.inr (Or.inl h))]

/-- Edge multiplicity vanishes when `g(u) = g(v)`. -/
theorem plJacobiMult_of_eq [DecidableEq ι] [LinearOrder ι]
    (K : PreAbstractSimplicialComplex ι) (𝔽 : Type*) [DivisionRing 𝔽]
    (f : ι → ℝ) {g : ι → ℝ} {u v : ι} (h : g u = g v) :
    K.plJacobiMult 𝔽 f g u v = 0 := by
  rw [plJacobiMult_def, ite_eq_left (Or.inr (Or.inr h))]

/-- Edge multiplicity evaluation on a nondegenerate edge `{u, v} ∈ K` (`u ≠ v`, `g(u) ≠ g(v)`). -/
theorem plJacobiMult_of_edge [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u v : ι} (hne : u ≠ v) (huv : ({u, v} : Finset ι) ∈ K) (hg : g u ≠ g v) :
    K.plJacobiMult 𝔽 f g u v =
      (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u v))
        {u, v}).totalReducedBetti 𝔽 := by
  rw [plJacobiMult_def, ite_eq_right]
  rintro (h | h | h) <;> [exact hne h; exact h huv; exact hg h]

/-- Symmetry of Edelsbrunner–Harer edge multiplicity: `mult_{f, g}(uv; 𝔽) = mult_{f, g}(vu; 𝔽)`. -/
theorem plJacobiMult_symm [DecidableEq ι] [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (f g : ι → ℝ) (u v : ι) :
    K.plJacobiMult 𝔽 f g u v = K.plJacobiMult 𝔽 f g v u := by
  rw [plJacobiMult_def, plJacobiMult_def]
  have hcond : (u = v ∨ ({u, v} : Finset ι) ∉ K ∨ g u = g v) ↔
      (v = u ∨ ({v, u} : Finset ι) ∉ K ∨ g v = g u) := by
    simp only [Finset.pair_comm, eq_comm]
  by_cases h : u = v ∨ ({u, v} : Finset ι) ∉ K ∨ g u = g v
  · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hcond.mpr h), plJacobiCritRatio_symm, Finset.pair_comm]

/-- The `1`-dimensional piecewise linear Jacobi subcomplex `𝕁(f, g; 𝔽)` of `K`, consisting of all
edges `{u, v} ∈ K` (`u ≠ v`) with nonzero multiplicity `mult_{f, g}(uv; 𝔽) ≠ 0` together with their
endpoints `{u}`, `{v}`. -/
def plJacobiComplex [DecidableEq ι] [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (f g : ι → ℝ) : PreAbstractSimplicialComplex ι where
  faces :=
    {σ : Finset ι | σ.Nonempty ∧
      ∃ u v : ι, u ≠ v ∧ ({u, v} : Finset ι) ∈ K ∧ K.plJacobiMult 𝔽 f g u v ≠ 0 ∧ σ ⊆ {u, v}}
  isRelLowerSet_faces := fun {_} ⟨hσ, u, v, huv, hmem, hmult, hsub⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, u, v, huv, hmem, hmult, hτσ.trans hsub⟩⟩

/-- Definitional equation for `PreAbstractSimplicialComplex.plJacobiComplex`. -/
theorem plJacobiComplex_def [DecidableEq ι] [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (f g : ι → ℝ) :
    (K.plJacobiComplex 𝔽 f g).faces =
      {σ : Finset ι | σ.Nonempty ∧
        ∃ u v : ι, u ≠ v ∧ ({u, v} : Finset ι) ∈ K ∧ K.plJacobiMult 𝔽 f g u v ≠ 0 ∧ σ ⊆ {u, v}} :=
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.plJacobiComplex`. -/
@[simp, grind =]
theorem mem_plJacobiComplex_iff [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {𝔽 : Type*} [DivisionRing 𝔽]
    {f g : ι → ℝ} {σ : Finset ι} :
    σ ∈ K.plJacobiComplex 𝔽 f g ↔
      σ.Nonempty ∧
        ∃ u v : ι, u ≠ v ∧ ({u, v} : Finset ι) ∈ K ∧ K.plJacobiMult 𝔽 f g u v ≠ 0 ∧ σ ⊆ {u, v} :=
  Iff.rfl

/-- An edge `{u, v}` with `u ≠ v` belongs to `K.plJacobiComplex 𝔽 f g` if and only if
`{u, v} ∈ K` and `K.plJacobiMult 𝔽 f g u v ≠ 0`. -/
theorem pair_mem_plJacobiComplex_iff [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {𝔽 : Type*} [DivisionRing 𝔽]
    {f g : ι → ℝ} {u v : ι} (huv : u ≠ v) :
    ({u, v} : Finset ι) ∈ K.plJacobiComplex 𝔽 f g ↔
      ({u, v} : Finset ι) ∈ K ∧ K.plJacobiMult 𝔽 f g u v ≠ 0 := by
  rw [mem_plJacobiComplex_iff]
  refine ⟨fun ⟨_, a, b, hab, hmem, hmult, hsub⟩ ↦ ?_,
    fun ⟨hmem, hmult⟩ ↦ ⟨Finset.insert_nonempty u {v}, u, v, huv, hmem, hmult, Finset.Subset.rfl⟩⟩
  have heq : ({u, v} : Finset ι) = {a, b} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, Finset.card_pair hab])
  have huab : u = a ∨ u = b := by
    simpa using (heq ▸ Finset.mem_insert_self u {v} : u ∈ ({a, b} : Finset ι))
  have hvab : v = a ∨ v = b := by
    simpa using (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v) :
      v ∈ ({a, b} : Finset ι))
  refine ⟨heq ▸ hmem, ?_⟩
  rcases huab with rfl | rfl <;> rcases hvab with rfl | rfl
  · exact absurd rfl huv
  · exact hmult
  · rwa [plJacobiMult_symm]
  · exact absurd rfl huv

/-- The PL Jacobi complex is a subcomplex of `K`. -/
theorem plJacobiComplex_le [DecidableEq ι] [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (f g : ι → ℝ) :
    K.plJacobiComplex 𝔽 f g ≤ K := by
  intro σ hσ
  obtain ⟨hσne, _, _, _, hmem, _, hsub⟩ := mem_plJacobiComplex_iff.mp hσ
  exact (K.isRelLowerSet_faces hmem).2 hsub hσne

/-- The PL Jacobi complex is `1`-dimensional (`≤ K.skeleton 1`). -/
theorem plJacobiComplex_le_skeleton_one [DecidableEq ι] [LinearOrder ι]
    (K : PreAbstractSimplicialComplex ι) (𝔽 : Type*) [DivisionRing 𝔽] (f g : ι → ℝ) :
    K.plJacobiComplex 𝔽 f g ≤ K.skeleton 1 := by
  intro σ hσ
  obtain ⟨_, u, v, _, hmem, _, hsub⟩ := mem_plJacobiComplex_iff.mp hσ
  exact mem_skeleton.mpr ⟨K.plJacobiComplex_le 𝔽 f g hσ,
    (Finset.card_le_card hsub).trans Finset.card_le_two⟩

/-- Adjacency in the `1`-skeleton of `K.plJacobiComplex 𝔽 f g`: `u` and `v` are adjacent iff
`u ≠ v`, `{u, v} ∈ K`, and `K.plJacobiMult 𝔽 f g u v ≠ 0`. -/
theorem oneSkeleton_adj_plJacobiComplex_iff [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {𝔽 : Type*} [DivisionRing 𝔽]
    {f g : ι → ℝ} {u v : ι} :
    (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v ↔
      u ≠ v ∧ ({u, v} : Finset ι) ∈ K ∧ K.plJacobiMult 𝔽 f g u v ≠ 0 := by
  rw [oneSkeleton_adj]
  exact ⟨fun ⟨hne, hmem⟩ ↦ ⟨hne, (pair_mem_plJacobiComplex_iff hne).mp hmem⟩,
    fun ⟨hne, hmem, hmult⟩ ↦ ⟨hne, (pair_mem_plJacobiComplex_iff hne).mpr ⟨hmem, hmult⟩⟩⟩

/-- If `K` has finitely many faces, then `K.plJacobiComplex 𝔽 f g` has finitely many faces. -/
theorem finite_faces_plJacobiComplex [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (𝔽 : Type*) [DivisionRing 𝔽] (f g : ι → ℝ) :
    (K.plJacobiComplex 𝔽 f g).faces.Finite :=
  hK.subset (K.plJacobiComplex_le 𝔽 f g)

end MultiplicityAndSubcomplex

/-! ### 2. PL general position and the Edelsbrunner–Harer Even-Degree Lemma -/

section EvenDegreeLemma

variable {ι : Type*}

/-- General position of `(f, g)` at a vertex `u` in `K`: `g(v) ≠ g(u)` for every neighbor `v` in
`link K {u}`, and the critical ratios `v ↦ λ*(u, v)` are pairwise distinct on
`(link K {u}).vertices`. -/
def IsPLGenericAt [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (f g : ι → ℝ) (u : ι) : Prop :=
  (∀ v ∈ (link K {u}).vertices, g v ≠ g u) ∧
    Set.InjOn (plJacobiCritRatio f g u) (link K {u}).vertices

/-- Definitional equation for `PreAbstractSimplicialComplex.IsPLGenericAt`. -/
theorem isPLGenericAt_def [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (f g : ι → ℝ) (u : ι) : K.IsPLGenericAt f g u ↔
      (∀ v ∈ (link K {u}).vertices, g v ≠ g u) ∧
        Set.InjOn (plJacobiCritRatio f g u) (link K {u}).vertices := Iff.rfl

/-- Characterization of `PreAbstractSimplicialComplex.IsPLGenericAt`. -/
@[simp, grind =]
theorem isPLGenericAt_iff [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {f g : ι → ℝ} {u : ι} : K.IsPLGenericAt f g u ↔
      (∀ v ∈ (link K {u}).vertices, g v ≠ g u) ∧
        Set.InjOn (plJacobiCritRatio f g u) (link K {u}).vertices := Iff.rfl

private theorem mem_vertices_link_pair_imp [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {u v w : ι} (hv : v ∈ (link K {u}).vertices) (hw : w ∈ (link K {u, v}).vertices) :
    w ≠ u ∧ w ≠ v ∧ w ∈ (link K {u}).vertices ∧ ({v, w} : Finset ι) ∈ link K {u} := by
  have huv : u ≠ v := fun h ↦
    Finset.disjoint_singleton.mp (mem_link_nonempty.mp (mem_vertices.mp hv)).2.1 h.symm
  obtain ⟨-, hdis, hwuv⟩ := mem_link_nonempty.mp (mem_vertices.mp hw)
  have hwu : w ≠ u := fun h ↦ Finset.disjoint_left.mp hdis (Finset.mem_singleton_self w)
    (by rw [h]; exact Finset.mem_insert_self u {v})
  have hwv : w ≠ v := fun h ↦ Finset.disjoint_left.mp hdis (Finset.mem_singleton_self w)
    (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hwK : ({w} ∪ {u} : Finset ι) ∈ K := (K.isRelLowerSet_faces hwuv).2
    (Finset.union_subset_union Finset.Subset.rfl
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v})))
    (Finset.insert_nonempty w {u})
  have hvwu : ({v, w} ∪ {u} : Finset ι) = {w} ∪ {u, v} := by ext x; simp; tauto
  have hdis_u : Disjoint ({v, w} : Finset ι) {u} := Finset.disjoint_singleton_right.mpr fun h ↦
    (Finset.mem_insert.mp h).elim (fun h1 ↦ huv h1)
      (fun h2 ↦ hwu (Finset.mem_singleton.mp h2).symm)
  exact ⟨hwu, hwv, mem_vertices.mpr (mem_link_nonempty.mpr
    ⟨Finset.singleton_nonempty w, Finset.disjoint_singleton.mpr hwu, hwK⟩),
    mem_link_nonempty.mpr ⟨Finset.insert_nonempty v {w}, hdis_u, hvwu.symm ▸ hwuv⟩⟩

/-- Under vertex-link `g`-nondegeneracy and edgewise distinctness of critical ratios on
`link K {u}`, no neighbor `w ∈ (link K {u, v}).vertices` ties with `u` under the equalized pencil
`f + λ*(u, v) g`. -/
theorem plJacobiPencil_critRatio_ne_of_edge_ne [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {f g : ι → ℝ} {u v w : ι} (hg : ∀ z ∈ (link K {u}).vertices, g z ≠ g u)
    (hlam : ∀ a b : ι, ({a, b} : Finset ι) ∈ link K {u} → a ≠ b →
      plJacobiCritRatio f g u a ≠ plJacobiCritRatio f g u b)
    (hv : v ∈ (link K {u}).vertices) (hw : w ∈ (link K {u, v}).vertices) :
    plJacobiPencil f g (plJacobiCritRatio f g u v) w ≠
      plJacobiPencil f g (plJacobiCritRatio f g u v) u := by
  obtain ⟨_, hwv, hw_lk, hvw_lk⟩ := mem_vertices_link_pair_imp hv hw
  have hgw : g w ≠ g u := hg w hw_lk
  have hne_lam : plJacobiCritRatio f g u v ≠ plJacobiCritRatio f g u w := hlam v w hvw_lk hwv.symm
  intro heq
  have hsub := plJacobiPencil_sub_critRatio (f := f) (g := g) (plJacobiCritRatio f g u v) hgw
  rw [heq, sub_self] at hsub
  exact (mul_eq_zero.mp hsub.symm).elim (fun h ↦ hgw (sub_eq_zero.mp h))
    (fun h ↦ hne_lam (sub_eq_zero.mp h))

/-- Under `K.IsPLGenericAt f g u`, no neighbor `w ∈ (link K {u, v}).vertices` ties with `u` under
the equalized pencil `f + λ*(u, v) g`. -/
theorem IsPLGenericAt.plJacobiPencil_critRatio_ne [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {f g : ι → ℝ} {u v w : ι}
    (hgen : K.IsPLGenericAt f g u) (hv : v ∈ (link K {u}).vertices)
    (hw : w ∈ (link K {u, v}).vertices) :
    plJacobiPencil f g (plJacobiCritRatio f g u v) w ≠
      plJacobiPencil f g (plJacobiCritRatio f g u v) u :=
  plJacobiPencil_critRatio_ne_of_edge_ne hgen.1
    (fun a b hab hne hEq ↦ hne (hgen.2 (mem_vertices_of_mem hab (Finset.mem_insert_self a {b}))
      (mem_vertices_of_mem hab (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hEq))
    hv hw

/-- **Exact signed Euler-jump identity** around a vertex `u` whose link `link K {u}` is a rank-`d`
Eulerian sphere complex, assuming `g` has no ties with `u` on `link K {u}` and `λ*(u, ·)` separates
endpoints of every edge in `link K {u}`. -/
theorem signed_reducedEulerChar_lowerLink_eq_of_edge_ne [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {f g : ι → ℝ} {u : ι} {d : ℕ}
    (hK : K.faces.Finite) (_hu : ({u} : Finset ι) ∈ K)
    (hsph : (link K {u}).IsEulerianSphere d)
    (hg : ∀ v ∈ (link K {u}).vertices, g v ≠ g u)
    (hlam : ∀ v w : ι, ({v, w} : Finset ι) ∈ link K {u} → v ≠ w →
      plJacobiCritRatio f g u v ≠ plJacobiCritRatio f g u w) :
    ((-1 : ℤ) ^ d - 1) *
        ((link K {u}).induceOn {v ∈ (link K {u}).vertices | g u < g v}).reducedEulerChar =
      ∑ v ∈ ((link K {u}).isFinite_of_finite_faces (hK.subset link_le)).toFinset,
        (if g u < g v then (1 : ℤ) else -1) *
          (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u v))
            {u, v}).reducedEulerChar := by
  classical
  let M := link K {u}; have hM : M.faces.Finite := hK.subset link_le
  let hMfin := M.isFinite_of_finite_faces hM; let V : Finset ι := hMfin.toFinset
  have hmemV : ∀ x, x ∈ V ↔ x ∈ M.vertices := fun x ↦ hMfin.mem_toFinset
  let m : ℕ := V.card; let e₀ : Fin m ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let e : Fin m ≃ V := (Tuple.sort (fun i : Fin m ↦ plJacobiCritRatio f g u (e₀ i))).trans e₀
  have he_mono : Monotone (fun i : Fin m ↦ plJacobiCritRatio f g u (e i)) :=
    Tuple.monotone_sort (fun i : Fin m ↦ plJacobiCritRatio f g u (e₀ i))
  let S : ℕ → Set ι := fun k ↦
    {x : ι | x ∈ M.vertices ∧ ∀ i : Fin m, (e i : ι) = x →
      if g x < g u then i.val < k else k ≤ i.val}
  let Spos : Set ι := {x ∈ M.vertices | g u < g x}
  have hS0 : S 0 = Spos := by
    ext x; simp only [S, Spos, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hxM, hall⟩ ↦ ⟨hxM, ?_⟩, fun ⟨hxM, hxgt⟩ ↦
      ⟨hxM, fun i _ ↦ by rw [ite_eq_right (not_lt_of_gt hxgt)]; exact Nat.zero_le _⟩⟩
    have hspec := hall (e.symm ⟨x, (hmemV x).mpr hxM⟩) (by simp)
    by_cases hlt : g x < g u
    · rw [ite_eq_left hlt] at hspec; exact absurd hspec (Nat.not_lt_zero _)
    · exact lt_of_le_of_ne (not_lt.mp hlt) (hg x hxM).symm
  have hSm : S m = M.vertices \ Spos := by
    ext x; simp only [S, Spos, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
    refine ⟨fun ⟨hxM, hall⟩ ↦ ⟨hxM, fun _ ↦ ?_⟩, fun ⟨hxM, hnot⟩ ↦
      ⟨hxM, fun i _ ↦ by rw [ite_eq_left (lt_of_le_of_ne (hnot hxM) (hg x hxM))]; exact i.isLt⟩⟩
    have hspec := hall (e.symm ⟨x, (hmemV x).mpr hxM⟩) (by simp)
    by_cases hlt : g x < g u
    · exact le_of_lt hlt
    · rw [ite_eq_right hlt] at hspec; exact absurd hspec (not_le_of_gt (e.symm _).isLt)
  have hstep : ∀ (k : ℕ) (hk : k < m),
      (M.induceOn (S (k + 1))).reducedEulerChar - (M.induceOn (S k)).reducedEulerChar =
        (if g u < g (e ⟨k, hk⟩) then (1 : ℤ) else -1) *
          (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u (e ⟨k, hk⟩)))
            {u, (e ⟨k, hk⟩ : ι)}).reducedEulerChar := by
    intro k hk
    let ik : Fin m := ⟨k, hk⟩; let xk : ι := (e ik : ι)
    have hxkM : xk ∈ M.vertices := (hmemV xk).mp (e ik).2
    have hxk_face : ({xk} : Finset ι) ∈ M := mem_vertices.mp hxkM
    have hxku : xk ≠ u := Finset.disjoint_singleton.mp (mem_link_nonempty.mp hxk_face).2.1
    have hlower : lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u xk)) {u, xk} =
        (link M {xk}).induceOn {w : ι |
          plJacobiPencil f g (plJacobiCritRatio f g u xk) w <
            plJacobiPencil f g (plJacobiCritRatio f g u xk) u} := by
      have hdis : Disjoint ({u} : Finset ι) {xk} := Finset.disjoint_singleton.mpr hxku.symm
      rw [lowerLink_pair_of_eq (plJacobiPencil_critRatio_eq (hg xk hxkM).symm),
        show ({u, xk} : Finset ι) = {u} ∪ {xk} by ext z; simp, ← link_link hdis]
    have hS_eq : ∀ t : ℕ, (t = k ∨ t = k + 1) →
        (link M {xk}).induceOn (S t) =
          lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u xk)) {u, xk} := by
      intro t ht
      have h1 := restrict_inter_vertices (link M {xk}) (S t)
      have h2 := restrict_inter_vertices (link M {xk})
        {w : ι | plJacobiPencil f g (plJacobiCritRatio f g u xk) w <
          plJacobiPencil f g (plJacobiCritRatio f g u xk) u}
      rw [hlower, ← h1, ← h2]
      congr 1; ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine and_congr_right fun hw ↦ ?_
      have hw_face := mem_link_nonempty.mp (mem_vertices.mp hw)
      have hwxk : w ≠ xk := Finset.disjoint_singleton.mp hw_face.2.1
      have hwM : w ∈ M.vertices := vertices_mono link_le hw
      have hpair_M : ({xk, w} : Finset ι) ∈ M := by
        simpa [Finset.union_singleton, Finset.pair_comm] using hw_face.2.2
      let j : Fin m := e.symm ⟨w, (hmemV w).mpr hwM⟩
      have hej : (e j : ι) = w := by simp [j]
      have hjk : j ≠ ik := fun h ↦ hwxk (by rw [← hej, h])
      have hjval_ne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
      have hlam_ne : plJacobiCritRatio f g u (e j) ≠ plJacobiCritRatio f g u xk := by
        simpa [hej] using (hlam xk w hpair_M hwxk.symm).symm
      have hjlt : j.val < k ↔ plJacobiCritRatio f g u w < plJacobiCritRatio f g u xk := by
        rw [← hej]
        exact ⟨fun h ↦ lt_of_le_of_ne (he_mono (le_of_lt h)) hlam_ne,
          fun h ↦ by_contra fun hnot ↦ not_le_of_gt h (he_mono (not_lt.mp hnot))⟩
      have hkle : k ≤ j.val ↔ plJacobiCritRatio f g u xk < plJacobiCritRatio f g u w := by
        rw [← hej]
        exact ⟨fun h ↦ lt_of_le_of_ne (he_mono (show ik ≤ j from h)) hlam_ne.symm,
          fun h ↦ by_contra fun hnot ↦ not_le_of_gt h (he_mono (le_of_lt (not_le.mp hnot)))⟩
      have hSt : w ∈ S t ↔ if g w < g u then j.val < t else t ≤ j.val := by
        simp only [S, Set.mem_ofPred_eq, hwM, true_and]
        exact ⟨fun hall ↦ hall j hej, fun h i hi ↦ by
          rw [e.injective (Subtype.ext (hi.trans hej.symm))]; exact h⟩
      have ht_lt : j.val < t ↔ j.val < k := by rcases ht with rfl | rfl <;> [rfl; omega]
      have ht_le : t ≤ j.val ↔ k ≤ j.val := by rcases ht with rfl | rfl <;> [rfl; omega]
      rw [hSt, ht_lt, ht_le, hjlt, hkle]
      have hgw : g w ≠ g u := hg w hwM
      have hsub := plJacobiPencil_sub_critRatio (f := f) (g := g) (plJacobiCritRatio f g u xk) hgw
      by_cases hltg : g w < g u
      · rw [ite_eq_left hltg]
        conv_rhs => rw [← sub_lt_zero, hsub, mul_neg_iff]
        have hneg : g w - g u < 0 := sub_neg.mpr hltg
        simp [hneg, not_lt_of_gt hneg, sub_pos]
      · rw [ite_eq_right hltg]
        conv_rhs => rw [← sub_lt_zero, hsub, mul_neg_iff]
        have hpos : 0 < g w - g u := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hltg) hgw.symm)
        simp [hpos, not_lt_of_gt hpos, sub_neg]
    have hother : ∀ x : ι, x ≠ xk → (x ∈ S (k + 1) ↔ x ∈ S k) := fun x hne ↦ by
      simp only [S, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
      have hine : i.val ≠ k := fun h ↦ hne (by have hik : i = ik := Fin.ext h; rw [← hi, hik])
      split_ifs <;> omega
    by_cases hgxk : g xk < g u
    · have hnot : xk ∉ S k := fun h ↦
        absurd (h.2 ik rfl) (by rw [ite_eq_left hgxk]; exact Nat.lt_irrefl k)
      have hins : S (k + 1) = insert xk (S k) := by
        ext x; rw [Set.mem_insert_iff]
        by_cases hxxk : x = xk
        · subst hxxk
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hxkM, fun i hi ↦ by
            rw [ite_eq_left hgxk, e.injective (Subtype.ext hi)]; exact Nat.lt_succ_self k⟩⟩
        · rw [hother x hxxk]; exact ⟨Or.inr, fun h ↦ h.resolve_left hxxk⟩
      rw [hins, reducedEulerChar_restrict_insert_sub hM hxk_face hnot,
        ite_eq_right (not_lt_of_gt hgxk), hS_eq k (Or.inl rfl)]; ring
    · have hgt : g u < g xk := lt_of_le_of_ne (not_lt.mp hgxk) (hg xk hxkM).symm
      have hnot : xk ∉ S (k + 1) := fun h ↦
        absurd (h.2 ik rfl) (by rw [ite_eq_right hgxk]; exact Nat.not_succ_le_self k)
      have hins : S k = insert xk (S (k + 1)) := by
        ext x; rw [Set.mem_insert_iff]
        by_cases hxxk : x = xk
        · subst hxxk
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hxkM, fun i hi ↦ by
            rw [ite_eq_right hgxk, e.injective (Subtype.ext hi)]⟩⟩
        · rw [← hother x hxxk]; exact ⟨Or.inr, fun h ↦ h.resolve_left hxxk⟩
      have hjump := reducedEulerChar_restrict_insert_sub hM hxk_face hnot
      rw [← hins] at hjump; rw [ite_eq_left hgt, one_mul, ← hS_eq (k + 1) (Or.inr rfl)]; linarith
  let F : ℕ → ℤ := fun k ↦ (M.induceOn (S k)).reducedEulerChar
  have hlhs : F m - F 0 = ((-1 : ℤ) ^ d - 1) * (M.induceOn Spos).reducedEulerChar := by
    dsimp only [F]; rw [hSm, hS0, hsph.reducedEulerChar_restrict_sdiff_eq Spos]; ring
  have hsum_range : ∑ k ∈ Finset.range m, (F (k + 1) - F k) =
      ∑ i : Fin m, (if g u < g (e i) then (1 : ℤ) else -1) *
        (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u (e i)))
          {u, (e i : ι)}).reducedEulerChar := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ F (k + 1) - F k) m]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa [F] using hstep i.val i.isLt
  have hsum_V :
      (∑ i : Fin m, (if g u < g (e i) then (1 : ℤ) else -1) *
        (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u (e i)))
          {u, (e i : ι)}).reducedEulerChar) =
      ∑ v ∈ V, (if g u < g v then (1 : ℤ) else -1) *
        (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u v)) {u, v}).reducedEulerChar := by
    rw [← Finset.sum_coe_sort V]; exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  exact hlhs.symm.trans ((Finset.sum_range_sub F m).symm.trans (hsum_range.trans hsum_V))

/-- **Exact signed Euler-jump identity** under `K.IsPLGenericAt f g u`. -/
theorem IsPLGenericAt.signed_reducedEulerChar_lowerLink_eq [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {f g : ι → ℝ} {u : ι} {d : ℕ}
    (hK : K.faces.Finite) (hu : ({u} : Finset ι) ∈ K)
    (hsph : (link K {u}).IsEulerianSphere d) (hgen : K.IsPLGenericAt f g u) :
    ((-1 : ℤ) ^ d - 1) *
        ((link K {u}).induceOn {v ∈ (link K {u}).vertices | g u < g v}).reducedEulerChar =
      ∑ v ∈ ((link K {u}).isFinite_of_finite_faces (hK.subset link_le)).toFinset,
        (if g u < g v then (1 : ℤ) else -1) *
          (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u v))
            {u, v}).reducedEulerChar :=
  signed_reducedEulerChar_lowerLink_eq_of_edge_ne hK hu hsph hgen.1
    (fun a b hab hne hEq ↦ hne (hgen.2 (mem_vertices_of_mem hab (Finset.mem_insert_self a {b}))
      (mem_vertices_of_mem hab (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hEq))

private theorem two_dvd_neg_one_pow_sub_one : ∀ d : ℕ, (2 : ℤ) ∣ (-1 : ℤ) ^ d - 1
  | 0 => by norm_num
  | d + 1 => by
    obtain ⟨k, hk⟩ := two_dvd_neg_one_pow_sub_one d; exact ⟨-k - 1, by rw [pow_succ]; linarith⟩

/-- **Edelsbrunner–Harer Even-Degree Lemma** (under edge-distinct critical ratios on `link K {u}`):
at any active vertex `u` whose link is an Eulerian sphere complex, the multiplicity-weighted degree
of `u` is even. -/
theorem even_sum_plJacobiMult_of_edge_ne [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u : ι} {d : ℕ}
    (hK : K.faces.Finite) (hu : ({u} : Finset ι) ∈ K)
    (hsph : (link K {u}).IsEulerianSphere d)
    (hg : ∀ v ∈ (link K {u}).vertices, g v ≠ g u)
    (hlam : ∀ v w : ι, ({v, w} : Finset ι) ∈ link K {u} → v ≠ w →
      plJacobiCritRatio f g u v ≠ plJacobiCritRatio f g u w) :
    Even (∑ v ∈ ((link K {u}).isFinite_of_finite_faces (hK.subset link_le)).toFinset,
      K.plJacobiMult 𝔽 f g u v) := by
  let V := ((link K {u}).isFinite_of_finite_faces (hK.subset link_le)).toFinset
  have hjump := signed_reducedEulerChar_lowerLink_eq_of_edge_ne hK hu hsph hg hlam
  have hlhs_dvd : (2 : ℤ) ∣ ((-1 : ℤ) ^ d - 1) *
      ((link K {u}).induceOn {v ∈ (link K {u}).vertices | g u < g v}).reducedEulerChar :=
    dvd_mul_of_dvd_left (two_dvd_neg_one_pow_sub_one d) _
  have hdiff_dvd : (2 : ℤ) ∣
      (∑ v ∈ V, (if g u < g v then (1 : ℤ) else -1) *
        (lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u v)) {u, v}).reducedEulerChar) -
      ∑ v ∈ V, (K.plJacobiMult 𝔽 f g u v : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun v hv ↦ Int.ModEq.dvd ?_
    have hv_lk := ((link K {u}).isFinite_of_finite_faces (hK.subset link_le)).mem_toFinset.mp hv
    obtain ⟨-, hdis, huvK⟩ := mem_link_nonempty.mp (mem_vertices.mp hv_lk)
    have hne : u ≠ v := (Finset.disjoint_singleton.mp hdis).symm
    have huv : ({u, v} : Finset ι) ∈ K := by rwa [Finset.union_singleton] at huvK
    have hsgn : (if g u < g v then (1 : ℤ) else -1) ≡ 1 [ZMOD 2] := by split_ifs <;> decide
    have hbetti := intCast_totalReducedBetti_modEq_reducedEulerChar
      (K := lowerLink K (plJacobiPencil f g (plJacobiCritRatio f g u v)) {u, v})
      𝔽 (finite_faces_lowerLink hK _ _)
    rw [plJacobiMult_of_edge 𝔽 hne huv (hg v hv_lk).symm]
    simpa only [one_mul] using (hsgn.mul hbetti.symm).symm
  have hdvd : (2 : ℤ) ∣ ∑ v ∈ V, (K.plJacobiMult 𝔽 f g u v : ℤ) := by
    dsimp only [V] at hdiff_dvd
    have hsub := dvd_sub (hjump ▸ hlhs_dvd) hdiff_dvd
    rwa [sub_sub_cancel] at hsub
  rw [← Int.even_natCast, even_iff_two_dvd, Nat.cast_sum]
  exact hdvd

/-- **Edelsbrunner–Harer Even-Degree Lemma** in arbitrary dimension: at any active vertex `u` whose
link `link K {u}` is an Eulerian sphere complex of rank `d`, under `K.IsPLGenericAt f g u`, the
multiplicity-weighted degree `∑_{v ∈ V(link K {u})} mult_{f, g}(uv; 𝔽)` is even. -/
theorem IsPLGenericAt.even_sum_plJacobiMult [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u : ι} {d : ℕ}
    (hK : K.faces.Finite) (hu : ({u} : Finset ι) ∈ K)
    (hsph : (link K {u}).IsEulerianSphere d) (hgen : K.IsPLGenericAt f g u) :
    Even (∑ v ∈ ((link K {u}).isFinite_of_finite_faces (hK.subset link_le)).toFinset,
      K.plJacobiMult 𝔽 f g u v) :=
  even_sum_plJacobiMult_of_edge_ne 𝔽 hK hu hsph hgen.1
    (fun a b hab hne hEq ↦ hne (hgen.2 (mem_vertices_of_mem hab (Finset.mem_insert_self a {b}))
      (mem_vertices_of_mem hab (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hEq))

/-- **Combinatorial-sphere Even-Degree Lemma**: at any active vertex `u` whose link `link K {u}` is
a combinatorial `n`-sphere, under `K.IsPLGenericAt f g u`, the multiplicity-weighted degree of `u`
is even. -/
theorem IsPLGenericAt.even_sum_plJacobiMult_of_isCombinatorialSphere [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u : ι} {n : ℕ}
    (hK : K.faces.Finite) (hu : ({u} : Finset ι) ∈ K)
    (hsph : (link K {u}).IsCombinatorialSphere n) (hgen : K.IsPLGenericAt f g u) :
    Even (∑ v ∈ ((link K {u}).isFinite_of_finite_faces (hK.subset link_le)).toFinset,
      K.plJacobiMult 𝔽 f g u v) :=
  hgen.even_sum_plJacobiMult 𝔽 hK hu hsph.isEulerianSphere

end EvenDegreeLemma

/-! ### 3. Two-dimensional unweighted Even-Degree Lemma -/

section TwoDimUnweighted

/-- Classical decidability helper for local simplicial operations. -/
local instance (priority := 10) instPLJacobiSetPropDecidable2 (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {ι : Type*}

/-- If `link K {u, v} = simplexBoundary {a, b}` (`a ≠ b`), then `K.plJacobiMult 𝔽 f g u v ≤ 1`. -/
theorem plJacobiMult_le_one_of_link_eq_simplexBoundary [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u v a b : ι} (hab : a ≠ b) (hlink : link K {u, v} = simplexBoundary {a, b}) :
    K.plJacobiMult 𝔽 f g u v ≤ 1 := by
  by_cases hcond : u = v ∨ ({u, v} : Finset ι) ∉ K ∨ g u = g v
  · rw [plJacobiMult_def, ite_eq_left hcond]; exact Nat.zero_le 1
  · push Not at hcond
    obtain ⟨hne, huv, hg⟩ := hcond
    rw [plJacobiMult_of_edge 𝔽 hne huv hg,
      lowerLink_pair_of_eq (plJacobiPencil_critRatio_eq hg), hlink]
    have hval := totalReducedBetti_restrict_simplexBoundary_pair hab 𝔽
      {w : ι | plJacobiPencil f g (plJacobiCritRatio f g u v) w <
        plJacobiPencil f g (plJacobiCritRatio f g u v) u}
    rw [Subsingleton.elim LinearOrder.toDecidableEq ‹DecidableEq ι›] at hval
    rw [hval]
    split_ifs <;> omega

/-- If `(link K {u, v}).IsCombinatorialSphere 0`, then `K.plJacobiMult 𝔽 f g u v ≤ 1`. -/
theorem plJacobiMult_le_one_of_link_isCombinatorialSphere_zero [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u v : ι} (hsph : (link K {u, v}).IsCombinatorialSphere 0) :
    K.plJacobiMult 𝔽 f g u v ≤ 1 := by
  obtain ⟨V, hVcard, hlink⟩ := IsCombinatorialSphere.zero_iff.mp hsph
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hVcard
  exact plJacobiMult_le_one_of_link_eq_simplexBoundary 𝔽 hab hlink

/-- When every incident edge `{u, v}` (`v ∈ (link K {u}).vertices`) has a `0`-sphere link,
`K.plJacobiMult 𝔽 f g u v` equals the indicator of
`(K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v`. -/
theorem plJacobiMult_eq_ite_adj_of_link_isCombinatorialSphere_zero [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u : ι}
    (hlink0 : ∀ v ∈ (link K {u}).vertices, (link K {u, v}).IsCombinatorialSphere 0) (v : ι) :
    K.plJacobiMult 𝔽 f g u v =
      if (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v then 1 else 0 := by
  rw [oneSkeleton_adj_plJacobiComplex_iff]
  by_cases hv : v ∈ (link K {u}).vertices
  · obtain ⟨-, hdis, huvK⟩ := mem_link_nonempty.mp (mem_vertices.mp hv)
    have hne : u ≠ v := (Finset.disjoint_singleton.mp hdis).symm
    have huv : ({u, v} : Finset ι) ∈ K := by rwa [Finset.union_singleton] at huvK
    have hle := plJacobiMult_le_one_of_link_isCombinatorialSphere_zero 𝔽
      (f := f) (g := g) (hlink0 v hv)
    by_cases h0 : K.plJacobiMult 𝔽 f g u v = 0
    · rw [ite_eq_right (fun ⟨_, _, hne0⟩ ↦ hne0 h0), h0]
    · have h1 : K.plJacobiMult 𝔽 f g u v = 1 := by omega
      rw [ite_eq_left ⟨hne, huv, h0⟩, h1]
  · have hnot : ¬ (u ≠ v ∧ ({u, v} : Finset ι) ∈ K) := by
      rintro ⟨hne, huv⟩
      exact hv (mem_vertices.mpr (mem_link_nonempty.mpr ⟨Finset.singleton_nonempty v,
        Finset.disjoint_singleton.mpr hne.symm, by rwa [Finset.singleton_union, Finset.pair_comm]⟩))
    have h0 : K.plJacobiMult 𝔽 f g u v = 0 := by
      rw [plJacobiMult_def, ite_eq_left]
      by_cases heq : u = v <;> [exact Or.inl heq; exact Or.inr (Or.inl fun h ↦ hnot ⟨heq, h⟩)]
    rw [ite_eq_right (fun h ↦ hnot ⟨h.1, h.2.1⟩), h0]

/-- **Two-dimensional unweighted Even-Degree Lemma** (via `0`-sphere edge links): if
`link K {u}` is an Eulerian sphere, `K.IsPLGenericAt f g u` holds, and every incident edge link
`link K {u, v}` is a combinatorial `0`-sphere, then the unweighted degree of `u` in the Jacobi
graph `(K.plJacobiComplex 𝔽 f g).oneSkeleton` is even. -/
theorem IsPLGenericAt.even_ncard_adj_plJacobiComplex_of_sphere_zero [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u : ι} {d : ℕ}
    (hK : K.faces.Finite) (hu : ({u} : Finset ι) ∈ K)
    (hsph : (link K {u}).IsEulerianSphere d) (hgen : K.IsPLGenericAt f g u)
    (hlink0 : ∀ v ∈ (link K {u}).vertices, (link K {u, v}).IsCombinatorialSphere 0) :
    Even {v : ι | (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v}.ncard := by
  classical
  let hMfin := (link K {u}).isFinite_of_finite_faces (hK.subset link_le)
  let V := hMfin.toFinset
  have heven := hgen.even_sum_plJacobiMult 𝔽 hK hu hsph
  have hsum : (∑ v ∈ V, K.plJacobiMult 𝔽 f g u v) =
      {v : ι | (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v}.ncard := by
    have hite : (∑ v ∈ V, K.plJacobiMult 𝔽 f g u v) =
        ∑ v ∈ V, if (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v then 1 else 0 :=
      Finset.sum_congr rfl fun v _ ↦
        plJacobiMult_eq_ite_adj_of_link_isCombinatorialSphere_zero 𝔽 hlink0 v
    have hset : {v : ι | (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v} =
        ((V.filter fun v ↦ (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v) : Set ι) := by
      ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, V, hMfin.mem_toFinset]
      refine ⟨fun hadj ↦ ⟨?_, hadj⟩, And.right⟩
      obtain ⟨hne, huv, _⟩ := oneSkeleton_adj_plJacobiComplex_iff.mp hadj
      exact mem_vertices.mpr (mem_link_nonempty.mpr ⟨Finset.singleton_nonempty v,
        Finset.disjoint_singleton.mpr hne.symm, by rwa [Finset.singleton_union, Finset.pair_comm]⟩)
    rw [hite, Finset.sum_boole, Nat.cast_id, hset, Set.ncard_coe_finset]
  rwa [← hsum]

/-- **Two-dimensional unweighted Even-Degree Lemma** (explicit `simplexBoundary {a, b}` edge-link
form). -/
theorem IsPLGenericAt.even_ncard_adj_plJacobiComplex_of_simplexBoundary
    [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u : ι} {d : ℕ}
    (hK : K.faces.Finite) (hu : ({u} : Finset ι) ∈ K)
    (hsph : (link K {u}).IsEulerianSphere d) (hgen : K.IsPLGenericAt f g u)
    (hlink0 : ∀ v ∈ (link K {u}).vertices,
      ∃ a b : ι, a ≠ b ∧ link K {u, v} = simplexBoundary {a, b}) :
    Even {v : ι | (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v}.ncard :=
  hgen.even_ncard_adj_plJacobiComplex_of_sphere_zero 𝔽 hK hu hsph fun v hv ↦ by
    obtain ⟨a, b, hab, hlink⟩ := hlink0 v hv
    exact hlink ▸ isCombinatorialSphere_simplexBoundary (Finset.card_pair hab)

/-- **Closed weak `2`-pseudomanifold unweighted Even-Degree Lemma**: in any finite closed weak
`2`-pseudomanifold `K` (`IsClosedWeakPseudomanifold 2`), at an active vertex `u` whose link is an
Eulerian sphere (in particular whenever `K` is a combinatorial `2`-sphere or closed `2`-manifold),
every incident edge `{u, v}` automatically has a `0`-sphere link, so the unweighted Jacobi degree of
`u` is even under `K.IsPLGenericAt f g u`. -/
theorem IsPLGenericAt.even_ncard_adj_plJacobiComplex_of_pseudomanifold
    [DecidableEq ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽]
    {f g : ι → ℝ} {u : ι} {d : ℕ}
    (hK : K.faces.Finite) (hu : ({u} : Finset ι) ∈ K)
    (hK2 : K.IsClosedWeakPseudomanifold 2)
    (hsph : (link K {u}).IsEulerianSphere d) (hgen : K.IsPLGenericAt f g u) :
    Even {v : ι | (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj u v}.ncard := by
  refine hgen.even_ncard_adj_plJacobiComplex_of_sphere_zero 𝔽 hK hu hsph fun v hv ↦ ?_
  obtain ⟨-, hdis, huvK⟩ := mem_link_nonempty.mp (mem_vertices.mp hv)
  have hne : u ≠ v := (Finset.disjoint_singleton.mp hdis).symm
  have huv : ({u, v} : Finset ι) ∈ K := by rwa [Finset.union_singleton] at huvK
  exact PaperLib.PreAbstractSimplicialComplex.link_ridge_isCombinatorialSphere_zero hK2
    (isRidge_iff.mpr ⟨huv, Finset.card_pair hne⟩)

end TwoDimUnweighted

/-! ### 4. Concrete non-vacuous witnesses: 2D `∂Δ³ ≅ S²` and 3D `C₃ * C₆ ≅ S³` -/

section Witnesses2D

/-- Concrete `2`-dimensional witness on `∂Δ³ = simplexBoundary (Finset.univ : Finset (Fin 4))`
(`≅ S²`): for `f = ![0, 1, -2, 6]` and `g = ![0, 1, 2, 3]`, `IsPLGenericAt f g 0` holds,
`plJacobiComplex 𝔽 f g` is nonempty, and vertex `0` has positive even degree `2` (both weighted and
unweighted). -/
theorem exists_plJacobiComplex_witness_fin_four (𝔽 : Type*) [DivisionRing 𝔽] :
    ∃ f g : Fin 4 → ℝ,
      let K := simplexBoundary (Finset.univ : Finset (Fin 4))
      K.IsPLGenericAt f g 0 ∧
      K.plJacobiComplex 𝔽 f g ≠ ⊥ ∧
      {v : Fin 4 | (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj 0 v}.ncard = 2 ∧
      ∑ v ∈ ((link K {0}).isFinite_of_finite_faces
          ((finite_faces_simplexBoundary _).subset link_le)).toFinset,
        K.plJacobiMult 𝔽 f g 0 v = 2 := by
  let K := simplexBoundary (Finset.univ : Finset (Fin 4))
  let f : Fin 4 → ℝ := ![0, 1, -2, 6]
  let g : Fin 4 → ℝ := ![0, 1, 2, 3]
  refine ⟨f, g, ?_⟩
  have hV : (link K {0}).vertices = ({1, 2, 3} : Set (Fin 4)) := by
    ext v; rw [mem_vertices, link_simplexBoundary (Finset.subset_univ {0}), mem_simplexBoundary]
    rw [show (Finset.univ : Finset (Fin 4)) \ {0} = {1, 2, 3} by decide]
    fin_cases v <;> decide
  have hgen : K.IsPLGenericAt f g 0 := isPLGenericAt_iff.mpr
    ⟨fun v hv ↦ by rw [hV] at hv; rcases hv with rfl | rfl | rfl <;> norm_num [g],
     fun v hv w hw heq ↦ by
       rw [hV] at hv hw
       rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
         first | rfl | (norm_num [plJacobiCritRatio_def, f, g] at heq)⟩
  have hm_eval (v a b : Fin 4) (hv : v ≠ 0) (hab : a ≠ b)
      (hsdiff : (Finset.univ : Finset (Fin 4)) \ {0, v} = {a, b}) :
      K.plJacobiMult 𝔽 f g 0 v =
        if (plJacobiPencil f g (plJacobiCritRatio f g 0 v) a <
              plJacobiPencil f g (plJacobiCritRatio f g 0 v) 0 ↔
            plJacobiPencil f g (plJacobiCritRatio f g 0 v) b <
              plJacobiPencil f g (plJacobiCritRatio f g 0 v) 0) then 1 else 0 := by
    have hmem : ({0, v} : Finset (Fin 4)) ∈ K := by
      rw [mem_simplexBoundary]; fin_cases v <;> [exact absurd rfl hv; decide; decide; decide]
    have hgv : g 0 ≠ g v := by
      fin_cases v <;> [exact absurd rfl hv; norm_num [g]; norm_num [g]; norm_num [g]]
    rw [plJacobiMult_of_edge 𝔽 hv.symm hmem hgv,
      lowerLink_pair_of_eq (plJacobiPencil_critRatio_eq hgv),
      link_simplexBoundary (Finset.subset_univ _), hsdiff,
      totalReducedBetti_restrict_simplexBoundary_pair hab 𝔽]; rfl
  have hm1 : K.plJacobiMult 𝔽 f g 0 1 = 0 := by
    rw [hm_eval 1 2 3 (by decide) (by decide) (by decide)]
    norm_num [plJacobiPencil_apply, plJacobiCritRatio_def, f, g]
  have hm2 : K.plJacobiMult 𝔽 f g 0 2 = 1 := by
    rw [hm_eval 2 1 3 (by decide) (by decide) (by decide)]
    norm_num [plJacobiPencil_apply, plJacobiCritRatio_def, f, g]
  have hm3 : K.plJacobiMult 𝔽 f g 0 3 = 1 := by
    rw [hm_eval 3 1 2 (by decide) (by decide) (by decide)]
    norm_num [plJacobiPencil_apply, plJacobiCritRatio_def, f, g]
  have hne_bot : K.plJacobiComplex 𝔽 f g ≠ ⊥ := by
    rw [← vertices_nonempty_iff]
    exact ⟨0, mem_vertices.mpr (mem_plJacobiComplex_iff.mpr ⟨Finset.singleton_nonempty 0, 0, 2,
      by decide, by rw [mem_simplexBoundary]; decide, by rw [hm2]; decide, by simp⟩)⟩
  have hadj_set : {v : Fin 4 | (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj 0 v} =
      (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    have hmem2 : ({0, 2} : Finset (Fin 4)) ∈ K := by rw [mem_simplexBoundary]; decide
    have hmem3 : ({0, 3} : Finset (Fin 4)) ∈ K := by rw [mem_simplexBoundary]; decide
    ext v; simp only [Set.mem_ofPred_eq, oneSkeleton_adj_plJacobiComplex_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> [simp; simp [hm1]; simp [hmem2, hm2]; simp [hmem3, hm3]]
  have hncard : {v : Fin 4 | (K.plJacobiComplex 𝔽 f g).oneSkeleton.Adj 0 v}.ncard = 2 := by
    rw [hadj_set, Set.ncard_coe_finset]; decide
  have htoFinset : ((link K {0}).isFinite_of_finite_faces
      ((finite_faces_simplexBoundary _).subset link_le)).toFinset = {1, 2, 3} := by
    ext v; rw [(link K {0}).isFinite_of_finite_faces
      ((finite_faces_simplexBoundary _).subset link_le) |>.mem_toFinset, hV]; simp
  have hsum : (∑ v ∈ ((link K {0}).isFinite_of_finite_faces
      ((finite_faces_simplexBoundary _).subset link_le)).toFinset,
      K.plJacobiMult 𝔽 f g 0 v) = 2 := by
    rw [htoFinset, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hm1, hm2, hm3]
    norm_num
  exact ⟨hgen, hne_bot, hncard, hsum⟩

end Witnesses2D

section Witnesses3D

private theorem cycNext_six_eq {i : Fin 6} :
    cycNext (by decide : 0 < 6) i = ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ :=
  Fin.ext (cycNext_val (by decide) i)

private theorem cycPrev_six_eq {i : Fin 6} :
    cycPrev (by decide : 0 < 6) i = ⟨(i.val + 5) % 6, Nat.mod_lt _ (by decide)⟩ :=
  Fin.ext (cycPrev_val (by decide) i)

private theorem cycNext_four_eq {j : Fin 4} :
    cycNext (by decide : 0 < 4) j = ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ :=
  Fin.ext (cycNext_val (by decide) j)

/-- The `6`-cycle `sixCycle` is a combinatorial `1`-sphere (obtained from `∂Δ²` by three edge
stellar subdivisions). -/
theorem isCombinatorialSphere_sixCycle : sixCycle.IsCombinatorialSphere 1 := by
  let F3 : Finset (Finset (Fin 6)) := {{0, 1}, {1, 2}, {2, 0}}
  let F4 : Finset (Finset (Fin 6)) := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}
  let F5 : Finset (Finset (Fin 6)) := {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}}
  let F6 : Finset (Finset (Fin 6)) := {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}}
  have hC3_eq : simplexBoundary ({0, 1, 2} : Finset (Fin 6)) = ofFacetFinset F3 := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_simplexBoundary, mem_ofFacetFinset_iff]; revert σ; decide
  have hstep (Fa Fb : Finset (Finset (Fin 6))) (e : Finset (Fin 6)) (v : Fin 6)
      (h : (ofFacetFinset Fa).IsCombinatorialSphere 1) (he : e ∈ ofFacetFinset Fa)
      (hv : ({v} : Finset (Fin 6)) ∉ ofFacetFinset Fa)
      (heq : stellarSubdivision (ofFacetFinset Fa) e v = ofFacetFinset Fb) :
      (ofFacetFinset Fb).IsCombinatorialSphere 1 := heq ▸ h.stellarSubdivision he hv
  have hC3 : (ofFacetFinset F3).IsCombinatorialSphere 1 :=
    hC3_eq ▸ isCombinatorialSphere_simplexBoundary (V := ({0, 1, 2} : Finset (Fin 6))) (by decide)
  have hC4 := hstep F3 F4 {2, 0} 3 hC3 (by rw [mem_ofFacetFinset_iff]; decide)
    (by rw [mem_ofFacetFinset_iff]; decide) (SetLike.ext fun σ ↦ by
      simp only [mem_stellarSubdivision_iff, mem_ofFacetFinset_iff]; revert σ; decide)
  have hC5 := hstep F4 F5 {3, 0} 4 hC4 (by rw [mem_ofFacetFinset_iff]; decide)
    (by rw [mem_ofFacetFinset_iff]; decide) (SetLike.ext fun σ ↦ by
      simp only [mem_stellarSubdivision_iff, mem_ofFacetFinset_iff]; revert σ; decide)
  have hC6 := hstep F5 F6 {4, 0} 5 hC5 (by rw [mem_ofFacetFinset_iff]; decide)
    (by rw [mem_ofFacetFinset_iff]; decide) (SetLike.ext fun σ ↦ by
      simp only [mem_stellarSubdivision_iff, mem_ofFacetFinset_iff]; revert σ; decide)
  rwa [sixCycle_def]

/-- The simplicial join `C₃ * C₆` on `Fin 3 ⊕ Fin 6`. -/
def threeSixJoin : PreAbstractSimplicialComplex (Fin 3 ⊕ Fin 6) :=
  join (simplexBoundary (Finset.univ : Finset (Fin 3))) sixCycle

/-- Definitional equation for `PreAbstractSimplicialComplex.threeSixJoin`. -/
theorem threeSixJoin_def :
    threeSixJoin = join (simplexBoundary (Finset.univ : Finset (Fin 3))) sixCycle := rfl

/-- Explicit `18`-tetrahedron facet family `{inl r, inl s, inr i, inr (cycNext i)}` generating
`C₃ * C₆`. -/
def threeSixFacets : Finset (Finset (Fin 3 ⊕ Fin 6)) :=
  ((Finset.univ : Finset (Fin 3)).powersetCard 2).biUnion fun e ↦
    (Finset.univ : Finset (Fin 6)).image fun i ↦
      e.map Function.Embedding.inl ∪
        ({Sum.inr i, Sum.inr (cycNext (by decide : 0 < 6) i)} : Finset (Fin 3 ⊕ Fin 6))

/-- Definitional equation for `PreAbstractSimplicialComplex.threeSixFacets`. -/
theorem threeSixFacets_def :
    threeSixFacets = ((Finset.univ : Finset (Fin 3)).powersetCard 2).biUnion fun e ↦
      (Finset.univ : Finset (Fin 6)).image fun i ↦ e.map Function.Embedding.inl ∪
        ({Sum.inr i, Sum.inr (cycNext (by decide : 0 < 6) i)} : Finset (Fin 3 ⊕ Fin 6)) := rfl

/-- `threeSixJoin` coincides with the facet-generated complex `ofFacetFinset threeSixFacets`. -/
theorem threeSixJoin_eq_ofFacetFinset : threeSixJoin = ofFacetFinset threeSixFacets := by
  refine SetLike.ext fun σ ↦ ?_
  rw [threeSixJoin_def, threeSixFacets_def, mem_join_iff, mem_ofFacetFinset_iff]
  have hC3 : ∀ s : Finset (Fin 3), (s = ∅ ∨ s ∈ simplexBoundary Finset.univ) ↔
      ∃ e ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2, s ⊆ e := fun s ↦ by
    rw [mem_simplexBoundary]; revert s; decide
  have hC6 : ∀ t : Finset (Fin 6), (t = ∅ ∨ t ∈ sixCycle) ↔
      ∃ i : Fin 6, t ⊆ {i, ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩} := fun t ↦ by
    rw [sixCycle_def, mem_ofFacetFinset_iff]; revert t; decide
  constructor
  · rintro ⟨hne, hL, hR⟩
    obtain ⟨e, he, hse⟩ := (hC3 σ.toLeft).mp hL; obtain ⟨i, hti⟩ := (hC6 σ.toRight).mp hR
    refine ⟨hne, e.map Function.Embedding.inl ∪
        ({Sum.inr i, Sum.inr (cycNext (by decide : 0 < 6) i)} : Finset (Fin 3 ⊕ Fin 6)),
      Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, fun x hx ↦ ?_⟩
    cases x with
    | inl r =>
      exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨r, hse (Finset.mem_toLeft.mpr hx), rfl⟩)
    | inr j =>
      rcases Finset.mem_insert.mp (hti (Finset.mem_toRight.mpr hx)) with rfl | hj2
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.mp hj2, ← cycNext_six_eq]
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rintro ⟨hne, φ, hφ, hσφ⟩
    obtain ⟨e, he, himg⟩ := Finset.mem_biUnion.mp hφ; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
    refine ⟨hne, (hC3 _).mpr ⟨e, he, fun r hr ↦ ?_⟩, (hC6 _).mpr ⟨i, fun j hj ↦ ?_⟩⟩
    · rcases Finset.mem_union.mp (hσφ (Finset.mem_toLeft.mp hr)) with hL | hR
      · obtain ⟨r', hr', hr'eq⟩ := Finset.mem_map.mp hL; exact (Sum.inl.inj hr'eq) ▸ hr'
      · simp at hR
    · rcases Finset.mem_union.mp (hσφ (Finset.mem_toRight.mp hj)) with hL | hR
      · obtain ⟨_, _, hr'eq⟩ := Finset.mem_map.mp hL; exact False.elim (Sum.inl_ne_inr hr'eq)
      · rcases Finset.mem_insert.mp hR with h1 | h2
        · rw [Sum.inr.inj h1]; exact Finset.mem_insert_self _ _
        · rw [Sum.inr.inj (Finset.mem_singleton.mp h2), cycNext_six_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- `C₃ * C₆` is a combinatorial `3`-sphere. -/
theorem isCombinatorialSphere_threeSixJoin : threeSixJoin.IsCombinatorialSphere 3 := by
  rw [threeSixJoin_def]
  simpa using (isCombinatorialSphere_simplexBoundary
    (V := (Finset.univ : Finset (Fin 3))) (n := 1) (by decide)).join isCombinatorialSphere_sixCycle

/-- `link threeSixJoin {Sum.inl 0}` equals `join (simplexBoundary {1, 2}) sixCycle`, the
suspension of `sixCycle`. -/
theorem link_threeSixJoin_inl_zero :
    link threeSixJoin {Sum.inl 0} = join (simplexBoundary ({1, 2} : Finset (Fin 3))) sixCycle := by
  have hsing : ({Sum.inl 0} : Finset (Fin 3 ⊕ Fin 6)) = ({0} : Finset (Fin 3)).disjSum ∅ := by
    ext x; cases x <;> simp
  have h0 : ({0} : Finset (Fin 3)) ∈ simplexBoundary (Finset.univ : Finset (Fin 3)) := by
    rw [mem_simplexBoundary]; decide
  rw [threeSixJoin_def, hsing, link_join (Or.inr h0) (Or.inl rfl),
    link_simplexBoundary (Finset.subset_univ {0}), link_empty,
    show (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} by decide]

/-- `link threeSixJoin {Sum.inl 0}` is a combinatorial `2`-sphere. -/
theorem isCombinatorialSphere_link_threeSixJoin_inl_zero :
    (link threeSixJoin {Sum.inl 0}).IsCombinatorialSphere 2 := by
  rw [link_threeSixJoin_inl_zero]
  simpa using (isCombinatorialSphere_simplexBoundary
    (V := ({1, 2} : Finset (Fin 3))) (n := 0) (by decide)).join isCombinatorialSphere_sixCycle

/-- `link threeSixJoin {Sum.inl 0}` is an Eulerian sphere complex of rank `3`. -/
theorem isEulerianSphere_link_threeSixJoin_inl_zero :
    (link threeSixJoin {Sum.inl 0}).IsEulerianSphere 3 :=
  isCombinatorialSphere_link_threeSixJoin_inl_zero.isEulerianSphere

/-- Explicit vertex function `f` on `Fin 3 ⊕ Fin 6` producing multiplicity `2` on edge
`{inl 0, inl 1}` in `C₃ * C₆`. -/
def threeSixWitnessF : Fin 3 ⊕ Fin 6 → ℝ :=
  Sum.elim ![0, 0, 10] ![(-1 : ℝ), 1, -2, 2, -3, 3]

/-- Definitional equation for `PreAbstractSimplicialComplex.threeSixWitnessF`. -/
theorem threeSixWitnessF_def :
    threeSixWitnessF = Sum.elim ![0, 0, 10] ![(-1 : ℝ), 1, -2, 2, -3, 3] := rfl

@[simp, grind =] theorem threeSixWitnessF_inl (r : Fin 3) :
    threeSixWitnessF (Sum.inl r) = (![0, 0, 10] : Fin 3 → ℝ) r := rfl

@[simp, grind =] theorem threeSixWitnessF_inr (i : Fin 6) :
    threeSixWitnessF (Sum.inr i) = (![(-1 : ℝ), 1, -2, 2, -3, 3] : Fin 6 → ℝ) i := rfl

/-- Explicit vertex function `g` on `Fin 3 ⊕ Fin 6` paired with `threeSixWitnessF`. -/
def threeSixWitnessG : Fin 3 ⊕ Fin 6 → ℝ := Sum.elim ![0, 1, 1] ![10, 11, 12, 13, 14, 15]

/-- Definitional equation for `PreAbstractSimplicialComplex.threeSixWitnessG`. -/
theorem threeSixWitnessG_def :
    threeSixWitnessG = Sum.elim ![0, 1, 1] ![10, 11, 12, 13, 14, 15] := rfl

@[simp, grind =] theorem threeSixWitnessG_inl (r : Fin 3) :
    threeSixWitnessG (Sum.inl r) = (![0, 1, 1] : Fin 3 → ℝ) r := rfl

@[simp, grind =] theorem threeSixWitnessG_inr (i : Fin 6) :
    threeSixWitnessG (Sum.inr i) = (![10, 11, 12, 13, 14, 15] : Fin 6 → ℝ) i := rfl

private theorem singleton_mem_sixCycle (i : Fin 6) : ({i} : Finset (Fin 6)) ∈ sixCycle := by
  rw [sixCycle_def, mem_ofFacetFinset_iff]
  refine ⟨Finset.singleton_nonempty i, ?_⟩
  fin_cases i
  all_goals first
    | exact ⟨{0, 1}, by decide, by decide⟩ | exact ⟨{1, 2}, by decide, by decide⟩
    | exact ⟨{2, 3}, by decide, by decide⟩ | exact ⟨{3, 4}, by decide, by decide⟩
    | exact ⟨{4, 5}, by decide, by decide⟩

private theorem vertices_link_threeSixJoin_inl_zero :
    (link threeSixJoin {Sum.inl 0}).vertices =
      ({Sum.inl 1, Sum.inl 2} : Set (Fin 3 ⊕ Fin 6)) ∪ Set.range Sum.inr := by
  rw [link_threeSixJoin_inl_zero]; ext x; rw [mem_vertices, mem_join_iff]
  cases x with
  | inl r =>
    simp only [Finset.singleton_nonempty, true_and, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_range, reduceCtorEq, exists_false, or_false]
    have hL : (({Sum.inl r} : Finset (Fin 3 ⊕ Fin 6))).toLeft = {r} := by
      ext y; simp [Finset.mem_toLeft]
    have hR : (({Sum.inl r} : Finset (Fin 3 ⊕ Fin 6))).toRight = ∅ := by
      ext y; simp [Finset.mem_toRight]
    rw [hL, hR, mem_simplexBoundary]; simp only [true_or, and_true]; fin_cases r <;> decide
  | inr i =>
    simp only [Finset.singleton_nonempty, true_and, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, Set.mem_range, exists_apply_eq_apply, false_or,
      iff_true]
    have hL : (({Sum.inr i} : Finset (Fin 3 ⊕ Fin 6))).toLeft = ∅ := by
      ext y; simp [Finset.mem_toLeft]
    have hR : (({Sum.inr i} : Finset (Fin 3 ⊕ Fin 6))).toRight = {i} := by
      ext y; simp [Finset.mem_toRight]
    rw [hL, hR]; exact ⟨Or.inl rfl, Or.inr (singleton_mem_sixCycle i)⟩

/-- The pair `(threeSixWitnessF, threeSixWitnessG)` satisfies `IsPLGenericAt` at `Sum.inl 0` in
`threeSixJoin`. -/
theorem isPLGenericAt_threeSixJoin_witness :
    threeSixJoin.IsPLGenericAt threeSixWitnessF threeSixWitnessG (Sum.inl 0) := by
  refine isPLGenericAt_iff.mpr ⟨fun v hv ↦ ?_, fun v hv w hw heq ↦ ?_⟩
  · rw [vertices_link_threeSixJoin_inl_zero] at hv
    rcases hv with (rfl | rfl) | ⟨i, rfl⟩ <;> [norm_num; norm_num; fin_cases i <;> norm_num]
  · rw [vertices_link_threeSixJoin_inl_zero] at hv hw
    rcases hv with (rfl | rfl) | ⟨i, rfl⟩ <;> rcases hw with (rfl | rfl) | ⟨j, rfl⟩
    · rfl
    · norm_num [plJacobiCritRatio_def] at heq
    · fin_cases j <;> norm_num [plJacobiCritRatio_def] at heq
    · norm_num [plJacobiCritRatio_def] at heq
    · rfl
    · fin_cases j <;> norm_num [plJacobiCritRatio_def] at heq
    · fin_cases i <;> norm_num [plJacobiCritRatio_def] at heq
    · fin_cases i <;> norm_num [plJacobiCritRatio_def] at heq
    · congr 1; fin_cases i <;> fin_cases j <;>
        first | rfl | (norm_num [plJacobiCritRatio_def] at heq)

private theorem join_bot_left_eq_map_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : PreAbstractSimplicialComplex β) :
    join (⊥ : PreAbstractSimplicialComplex α) L = L.map Sum.inr := by
  refine SetLike.ext fun σ ↦ ?_; rw [mem_join_iff, mem_map_iff]
  constructor
  · rintro ⟨hσne, hL | hL, hR⟩
    · have hRne : σ.toRight.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
        hσne.ne_empty (by rw [← σ.toLeft_disjSum_toRight, hL, h0]; simp)
      refine ⟨σ.toRight, hR.resolve_left hRne.ne_empty, ?_⟩
      ext x; cases x with
      | inl a => simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
                 intro hx; exact absurd (Finset.mem_toLeft.mpr hx) (hL ▸ Finset.notMem_empty a)
      | inr b => simp [Finset.mem_toRight]
    · exact False.elim hL
  · rintro ⟨τ, hτL, rfl⟩
    refine ⟨(L.isRelLowerSet_faces hτL).1.image Sum.inr, Or.inl ?_, Or.inr ?_⟩
    · ext x; simp [Finset.mem_toLeft]
    · have htr : (τ.image (Sum.inr : β → α ⊕ β)).toRight = τ := by ext y; simp [Finset.mem_toRight]
      rwa [htr]

private theorem vertices_sixCycle_map_inr :
    (sixCycle.map (Sum.inr : Fin 6 → Fin 3 ⊕ Fin 6)).vertices = Set.range Sum.inr := by
  ext x; rw [mem_vertices, mem_map_iff]
  cases x with
  | inl r =>
    simp only [Set.mem_range, reduceCtorEq, exists_false, iff_false, not_exists, not_and]
    intro τ _ hEq
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_singleton_self (Sum.inl r))
    exact Sum.inr_ne_inl hj
  | inr i =>
    simp only [Set.mem_range, Sum.inr.injEq, exists_eq, iff_true]
    exact ⟨{i}, singleton_mem_sixCycle i, by simp⟩

private theorem adj_sixCycle_map_inr (i j : Fin 6) :
    (sixCycle.map (Sum.inr : Fin 6 → Fin 3 ⊕ Fin 6)).oneSkeleton.Adj (Sum.inr i) (Sum.inr j) ↔
      cycAdj 6 i j := by
  have hiff : (sixCycle.map (Sum.inr : Fin 6 → Fin 3 ⊕ Fin 6)).oneSkeleton.Adj
      (Sum.inr i) (Sum.inr j) ↔ sixCycle.oneSkeleton.Adj i j := by
    simp only [oneSkeleton_adj, mem_map_iff, ne_eq, Sum.inr.injEq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨σ, hσ, hEq⟩ ↦ ?_,
      fun h ↦ ⟨{i, j}, h, by simp [Finset.image_insert]⟩⟩
    have hσ' : σ = {i, j} :=
      Finset.image_injective Sum.inr_injective (by simpa [Finset.image_insert] using hEq)
    rwa [hσ'] at hσ
  rw [hiff, oneSkeleton_adj, sixCycle_def, mem_ofFacetFinset_iff, cycAdj_iff]
  fin_cases i <;> fin_cases j <;> decide

private theorem isLinkCycle_sixCycle_map_inr :
    (sixCycle.map (Sum.inr : Fin 6 → Fin 3 ⊕ Fin 6)).IsLinkCycle :=
  isLinkCycle_of_cyclic_enum (by decide : 3 ≤ 6)
    ((isPure_map_iff Sum.inr Sum.inr_injective).mpr (isLinkCycle_iff.mp isLinkCycle_sixCycle).2.1)
    Sum.inr Sum.inr_injective vertices_sixCycle_map_inr adj_sixCycle_map_inr

private theorem link_threeSixJoin_inl_zero_inl (r : Fin 3) (hr : r ≠ 0) :
    link threeSixJoin {Sum.inl 0, Sum.inl r} =
      sixCycle.map (Sum.inr : Fin 6 → Fin 3 ⊕ Fin 6) := by
  have hpair : ({Sum.inl 0, Sum.inl r} : Finset (Fin 3 ⊕ Fin 6)) =
      ({0, r} : Finset (Fin 3)).disjSum ∅ := by
    ext x; cases x with | inl y => fin_cases y <;> fin_cases r <;> simp_all | inr _ => simp
  have h0r : ({0, r} : Finset (Fin 3)) ∈ simplexBoundary (Finset.univ : Finset (Fin 3)) := by
    rw [mem_simplexBoundary]; fin_cases r <;> [exact absurd rfl hr; decide; decide]
  obtain ⟨q, hq⟩ : ∃ q : Fin 3, (Finset.univ : Finset (Fin 3)) \ {0, r} = {q} := by
    fin_cases r <;> [exact absurd rfl hr; exact ⟨2, by decide⟩; exact ⟨1, by decide⟩]
  rw [threeSixJoin_def, hpair, link_join (Or.inr h0r) (Or.inl rfl),
    link_simplexBoundary (Finset.subset_univ {0, r}), link_empty, hq,
    simplexBoundary_singleton, join_bot_left_eq_map_inr]

private theorem link_sixCycle_singleton (i : Fin 6) :
    link sixCycle {i} =
      simplexBoundary {cycPrev (by decide : 0 < 6) i, cycNext (by decide : 0 < 6) i} := by
  rw [cycPrev_six_eq, cycNext_six_eq]
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_link_nonempty, mem_simplexBoundary, sixCycle_def, mem_ofFacetFinset_iff]
  fin_cases i <;> revert ρ <;> decide

private theorem link_threeSixJoin_inl_zero_inr (i : Fin 6) :
    link threeSixJoin {Sum.inl 0, Sum.inr i} =
      join (simplexBoundary ({1, 2} : Finset (Fin 3)))
        (simplexBoundary {cycPrev (by decide : 0 < 6) i, cycNext (by decide : 0 < 6) i}) := by
  have hpair : ({Sum.inl 0, Sum.inr i} : Finset (Fin 3 ⊕ Fin 6)) =
      ({0} : Finset (Fin 3)).disjSum {i} := by ext x; cases x <;> simp
  have h0 : ({0} : Finset (Fin 3)) ∈ simplexBoundary (Finset.univ : Finset (Fin 3)) := by
    rw [mem_simplexBoundary]; decide
  rw [threeSixJoin_def, hpair, link_join (Or.inr h0) (Or.inr (singleton_mem_sixCycle i)),
    link_simplexBoundary (Finset.subset_univ {0}),
    show (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} by decide, link_sixCycle_singleton i]

private theorem mem_simplexBoundary_pair_singleton {α : Type*} [DecidableEq α] {a b x : α}
    (hab : a ≠ b) : ({x} : Finset α) ∈ simplexBoundary {a, b} ↔ x = a ∨ x = b := by
  rw [mem_simplexBoundary, Finset.ssubset_iff_subset_ne]
  refine ⟨fun ⟨_, hsub, _⟩ ↦ by simpa using hsub, fun hx ↦
    ⟨Finset.singleton_nonempty x, by rcases hx with rfl | rfl <;> simp, fun h ↦ hab ?_⟩⟩
  rcases hx with hxa | hxb
  · rw [hxa] at h; exact (Finset.mem_singleton.mp
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm
  · rw [hxb] at h; exact Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self a {b})

private theorem mem_join_two_pairs_iff {a b : Fin 6} (hab : a ≠ b) {σ : Finset (Fin 3 ⊕ Fin 6)} :
    σ ∈ join (simplexBoundary ({1, 2} : Finset (Fin 3)))
        (simplexBoundary ({a, b} : Finset (Fin 6))) ↔
      σ.Nonempty ∧ (σ.toLeft = ∅ ∨ σ.toLeft = {1} ∨ σ.toLeft = {2}) ∧
        (σ.toRight = ∅ ∨ σ.toRight = {a} ∨ σ.toRight = {b}) := by
  have hL : ∀ s : Finset (Fin 3),
      (s = ∅ ∨ s ∈ simplexBoundary ({1, 2} : Finset (Fin 3))) ↔
        s = ∅ ∨ s = {1} ∨ s = {2} := fun s ↦ by rw [mem_simplexBoundary]; revert s; decide
  have hR : ∀ t : Finset (Fin 6),
      (t = ∅ ∨ t ∈ simplexBoundary ({a, b} : Finset (Fin 6))) ↔
        t = ∅ ∨ t = {a} ∨ t = {b} := fun t ↦ or_congr_right ⟨fun ht ↦ by
    have ht' := mem_simplexBoundary.mp ht
    have hlt := Finset.card_lt_card ht'.2; have hpos := Finset.card_pos.mpr ht'.1
    rw [Finset.card_pair hab] at hlt
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : t.card = 1)
    simpa using (mem_simplexBoundary_pair_singleton hab).mp ht, fun ht ↦ by
    rcases ht with rfl | rfl <;> exact (mem_simplexBoundary_pair_singleton hab).mpr (by simp)⟩
  rw [mem_join_iff, hL, hR]

private theorem isLinkCycle_join_two_pairs_enum {a b : Fin 6} (hab : a ≠ b) :
    let L := join (simplexBoundary ({1, 2} : Finset (Fin 3)))
      (simplexBoundary ({a, b} : Finset (Fin 6)))
    let c : Fin 4 → Fin 3 ⊕ Fin 6 := ![Sum.inl 1, Sum.inr a, Sum.inl 2, Sum.inr b]
    L.IsLinkCycle ∧ Function.Injective c ∧ L.vertices = Set.range c ∧
      ∀ j₁ j₂ : Fin 4, L.oneSkeleton.Adj (c j₁) (c j₂) ↔ cycAdj 4 j₁ j₂ := by
  intro L c
  have hmem_pair (r : Fin 3) (k : Fin 6) (hr : r = 1 ∨ r = 2) (hk : k = a ∨ k = b) :
      ({Sum.inl r, Sum.inr k} : Finset (Fin 3 ⊕ Fin 6)) ∈ L := by
    have hL : (({Sum.inl r, Sum.inr k} : Finset (Fin 3 ⊕ Fin 6))).toLeft = {r} := by
      ext x; simp [Finset.mem_toLeft]
    have hR : (({Sum.inl r, Sum.inr k} : Finset (Fin 3 ⊕ Fin 6))).toRight = {k} := by
      ext x; simp [Finset.mem_toRight]
    rw [show L = _ from rfl, mem_join_two_pairs_iff hab, hL, hR]
    refine ⟨Finset.insert_nonempty _ _, Or.inr ?_, Or.inr ?_⟩ <;>
      [rcases hr with rfl | rfl <;> simp; rcases hk with rfl | rfl <;> simp]
  have hpure : L.IsPure 1 := isPure_iff.mpr fun σ hσ ↦ by
    obtain ⟨_, hL, hR⟩ := (mem_join_two_pairs_iff hab).mp hσ
    obtain ⟨r, hr, hLr⟩ : ∃ r : Fin 3, (r = 1 ∨ r = 2) ∧ σ.toLeft ⊆ {r} := by
      rcases hL with h | h | h
      · exact ⟨1, Or.inl rfl, by simp [h]⟩
      · exact ⟨1, Or.inl rfl, by simp [h]⟩
      · exact ⟨2, Or.inr rfl, by simp [h]⟩
    obtain ⟨k, hk, hRk⟩ : ∃ k : Fin 6, (k = a ∨ k = b) ∧ σ.toRight ⊆ {k} := by
      rcases hR with h | h | h
      · exact ⟨a, Or.inl rfl, by simp [h]⟩
      · exact ⟨a, Or.inl rfl, by simp [h]⟩
      · exact ⟨b, Or.inr rfl, by simp [h]⟩
    refine ⟨{Sum.inl r, Sum.inr k}, hmem_pair r k hr hk, fun x hx ↦ ?_, by simp⟩
    cases x with
    | inl y => simp [Finset.mem_singleton.mp (hLr (Finset.mem_toLeft.mpr hx))]
    | inr j => simp [Finset.mem_singleton.mp (hRk (Finset.mem_toRight.mpr hx))]
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [c, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Sum.inr.injEq, Sum.inl.injEq,
        reduceCtorEq] at hij ⊢ <;> first | exact hab hij | exact hab hij.symm
  have hverts : L.vertices = Set.range c := by
    ext x; rw [mem_vertices, mem_join_two_pairs_iff hab, Set.mem_range]
    cases x with
    | inl r =>
      have hL : (({Sum.inl r} : Finset (Fin 3 ⊕ Fin 6))).toLeft = {r} := by
        ext y; simp [Finset.mem_toLeft]
      have hR : (({Sum.inl r} : Finset (Fin 3 ⊕ Fin 6))).toRight = ∅ := by
        ext y; simp [Finset.mem_toRight]
      rw [hL, hR]; simp only [Finset.singleton_nonempty, true_and, c]
      fin_cases r
      · exact ⟨fun ⟨h, _⟩ ↦ by simp at h, fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp at hk⟩
      · exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨Or.inr (Or.inl rfl), Or.inl trivial⟩⟩
      · exact ⟨fun _ ↦ ⟨2, rfl⟩, fun _ ↦ ⟨Or.inr (Or.inr rfl), Or.inl trivial⟩⟩
    | inr k =>
      have hL : (({Sum.inr k} : Finset (Fin 3 ⊕ Fin 6))).toLeft = ∅ := by
        ext y; simp [Finset.mem_toLeft]
      have hR : (({Sum.inr k} : Finset (Fin 3 ⊕ Fin 6))).toRight = {k} := by
        ext y; simp [Finset.mem_toRight]
      rw [hL, hR]; simp only [Finset.singleton_nonempty, Finset.singleton_inj, true_and]
      refine ⟨fun ⟨_, hk⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨Or.inl trivial, ?_⟩⟩
      · rcases hk with h0 | rfl | rfl
        · exact absurd h0 (Finset.singleton_ne_empty k)
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
      · fin_cases j <;> simp only [c, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Sum.inr.injEq,
          reduceCtorEq] at hj <;> simp [hj]
  have hadj : ∀ j₁ j₂ : Fin 4, L.oneSkeleton.Adj (c j₁) (c j₂) ↔ cycAdj 4 j₁ j₂ := fun j₁ j₂ ↦ by
    have hLL : ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Fin 6)) ∉ L := fun h ↦ by
      have hL := (mem_join_two_pairs_iff hab).mp h |>.2.1
      have htl : ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Fin 6)).toLeft = {1, 2} := by
        ext y; simp [Finset.mem_toLeft]
      rw [htl] at hL; revert hL; decide
    have hRR : ({Sum.inr a, Sum.inr b} : Finset (Fin 3 ⊕ Fin 6)) ∉ L := fun h ↦ by
      have hR := (mem_join_two_pairs_iff hab).mp h |>.2.2
      have htr : ({Sum.inr a, Sum.inr b} : Finset (Fin 3 ⊕ Fin 6)).toRight = {a, b} := by
        ext y; simp [Finset.mem_toRight]
      rw [htr] at hR; rcases hR with h0 | h0 | h0
      · exact (Finset.insert_ne_empty a {b}) h0
      · exact hab (Finset.mem_singleton.mp
          (h0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm
      · exact hab (Finset.mem_singleton.mp (h0 ▸ Finset.mem_insert_self a {b}))
    have hp := hmem_pair
    have hp' (r : Fin 3) (k : Fin 6) (hr : r = 1 ∨ r = 2) (hk : k = a ∨ k = b) :=
      Finset.pair_comm (Sum.inl r) (Sum.inr k) ▸ hmem_pair r k hr hk
    have hLL' := Finset.pair_comm (Sum.inl 1 : Fin 3 ⊕ Fin 6) (Sum.inl 2) ▸ hLL
    have hRR' := Finset.pair_comm (Sum.inr a : Fin 3 ⊕ Fin 6) (Sum.inr b) ▸ hRR
    rw [oneSkeleton_adj, cycAdj_iff]
    fin_cases j₁ <;> fin_cases j₂ <;>
      solve | simp [c] | simp [c, hLL] | simp [c, hLL'] | simp [c, hab, hRR] |
        simp [c, hab.symm, hRR'] | simp [c, hp 1 a (.inl rfl) (.inl rfl)] |
        simp [c, hp' 1 a (.inl rfl) (.inl rfl)] | simp [c, hp 1 b (.inl rfl) (.inr rfl)] |
        simp [c, hp' 1 b (.inl rfl) (.inr rfl)] | simp [c, hp 2 a (.inr rfl) (.inl rfl)] |
        simp [c, hp' 2 a (.inr rfl) (.inl rfl)] | simp [c, hp 2 b (.inr rfl) (.inr rfl)] |
        simp [c, hp' 2 b (.inr rfl) (.inr rfl)]
  exact ⟨isLinkCycle_of_cyclic_enum (by decide : 3 ≤ 4) hpure c hc_inj hverts hadj,
    hc_inj, hverts, hadj⟩

private theorem threeSixWitnessG_lt {w : Fin 3 ⊕ Fin 6}
    (hw : w ∈ (link threeSixJoin {Sum.inl 0}).vertices) :
    threeSixWitnessG (Sum.inl 0) < threeSixWitnessG w := by
  rw [vertices_link_threeSixJoin_inl_zero] at hw
  rcases hw with (rfl | rfl) | ⟨i, rfl⟩ <;> [norm_num; norm_num; fin_cases i <;> norm_num]

private theorem threeSixWitness_critRatio_inr (i : Fin 6) :
    plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inr i) =
      ![1 / 10, -1 / 11, 1 / 6, -2 / 13, 3 / 14, -1 / 5] i := by
  fin_cases i <;> norm_num [plJacobiCritRatio_def]

private theorem threeSixWitness_critRatio_inl1 :
    plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 1) = 0 := by
  norm_num [plJacobiCritRatio_def]

private theorem threeSixWitness_critRatio_inl2 :
    plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 2) = -10 := by
  norm_num [plJacobiCritRatio_def]

private theorem mem_threeSixJoin_inl_zero_inr (i : Fin 6) :
    ({Sum.inl 0, Sum.inr i} : Finset (Fin 3 ⊕ Fin 6)) ∈ threeSixJoin := by
  rw [threeSixJoin_def, mem_join_iff]
  have hL : (({Sum.inl 0, Sum.inr i} : Finset (Fin 3 ⊕ Fin 6))).toLeft = {0} := by
    ext x; simp [Finset.mem_toLeft]
  have hR : (({Sum.inl 0, Sum.inr i} : Finset (Fin 3 ⊕ Fin 6))).toRight = {i} := by
    ext x; simp [Finset.mem_toRight]
  rw [hL, hR, mem_simplexBoundary]
  exact ⟨Finset.insert_nonempty _ _, Or.inr (by decide), Or.inr (singleton_mem_sixCycle i)⟩

private theorem mem_threeSixJoin_inl_zero_inl (r : Fin 3) (hr : r ≠ 0) :
    ({Sum.inl 0, Sum.inl r} : Finset (Fin 3 ⊕ Fin 6)) ∈ threeSixJoin := by
  rw [threeSixJoin_def, mem_join_iff]
  have hL : (({Sum.inl 0, Sum.inl r} : Finset (Fin 3 ⊕ Fin 6))).toLeft = {0, r} := by
    ext x; simp [Finset.mem_toLeft]
  have hR : (({Sum.inl 0, Sum.inl r} : Finset (Fin 3 ⊕ Fin 6))).toRight = ∅ := by
    ext x; simp [Finset.mem_toRight]
  rw [hL, hR, mem_simplexBoundary]; refine ⟨Finset.insert_nonempty _ _, Or.inr ?_, Or.inl rfl⟩
  fin_cases r <;> [exact absurd rfl hr; decide; decide]

private theorem restrict_lowerLink_threeSixWitness
    (M : PreAbstractSimplicialComplex (Fin 3 ⊕ Fin 6))
    (hM : M.vertices ⊆ (link threeSixJoin {Sum.inl 0}).vertices) (v : Fin 3 ⊕ Fin 6) :
    M.induceOn {w | plJacobiPencil threeSixWitnessF threeSixWitnessG
        (plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) v) w <
      plJacobiPencil threeSixWitnessF threeSixWitnessG
        (plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) v) (Sum.inl 0)} =
      M.induceOn {w | plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) v -
        plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) w < 0} := by
  rw [← restrict_inter_vertices M {w | _ < _}, ← restrict_inter_vertices M {w | _ - _ < 0}]
  congr 1; ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hw ↦ ?_
  have hw_lt := threeSixWitnessG_lt (hM hw)
  have hgw0 : threeSixWitnessG (Sum.inl 0) = 0 := by norm_num
  have hwpos : 0 < threeSixWitnessG w := by linarith
  rw [← sub_lt_zero, plJacobiPencil_sub_critRatio _ hw_lt.ne', hgw0, sub_zero, mul_neg_iff]
  simp [hwpos, hwpos.not_gt, sub_neg]

private theorem plJacobiMult_threeSixJoin_inl_zero_inl (ord : LinearOrder (Fin 3 ⊕ Fin 6))
    (𝔽 : Type*) [DivisionRing 𝔽] :
    let _ := ord
    threeSixJoin.plJacobiMult 𝔽 threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 1) = 2 ∧
    threeSixJoin.plJacobiMult 𝔽 threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 2) = 1 := by
  let _ := ord
  have heval (r : Fin 3) (hr : r ≠ 0)
      (hφ : ∀ i : Fin 6,
        (plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl r) -
          plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inr i)) ≠ 0) :
      threeSixJoin.plJacobiMult 𝔽 threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl r) =
        (((Finset.univ.filter fun i : Fin 6 ↦
            (plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl r) -
              plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inr i)) < 0 ∧
            0 < (plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl r) -
              plJacobiCritRatio threeSixWitnessF threeSixWitnessG
                (Sum.inl 0) (Sum.inr (cycNext (by decide : 0 < 6) i)))).card : ℤ) - 1).natAbs := by
    have hg0v : threeSixWitnessG (Sum.inl (0 : Fin 3)) ≠ threeSixWitnessG (Sum.inl r) := by
      fin_cases r <;> simp_all
    rw [plJacobiMult_of_edge 𝔽 (fun h ↦ hr (Sum.inl.inj h.symm))
        (mem_threeSixJoin_inl_zero_inl r hr) hg0v,
      lowerLink_pair_of_eq (plJacobiPencil_critRatio_eq hg0v), link_threeSixJoin_inl_zero_inl r hr,
      restrict_lowerLink_threeSixWitness _ (fun w hw ↦ by
        rw [vertices_sixCycle_map_inr] at hw; obtain ⟨i, rfl⟩ := hw
        rw [vertices_link_threeSixJoin_inl_zero]; exact Or.inr (Set.mem_range_self i))]
    exact isLinkCycle_sixCycle_map_inr.totalReducedBetti_restrict_lt_zero_eq_natAbs 𝔽
      (by decide : 3 ≤ 6) Sum.inr_injective vertices_sixCycle_map_inr adj_sixCycle_map_inr hφ
  refine ⟨?_, ?_⟩
  · rw [heval 1 (by decide) (fun i ↦ by
      rw [threeSixWitness_critRatio_inl1, threeSixWitness_critRatio_inr]; fin_cases i <;> norm_num)]
    rw [show (Finset.univ.filter fun i : Fin 6 ↦
        (plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 1) -
          plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inr i)) < 0 ∧
        0 < (plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 1) -
          plJacobiCritRatio threeSixWitnessF threeSixWitnessG
            (Sum.inl 0) (Sum.inr (cycNext (by decide : 0 < 6) i)))) = {0, 2, 4} by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycNext_six_eq,
        threeSixWitness_critRatio_inl1, threeSixWitness_critRatio_inr, Finset.mem_insert,
        Finset.mem_singleton]; fin_cases i <;> norm_num]; decide
  · rw [heval 2 (by decide) (fun i ↦ by
      rw [threeSixWitness_critRatio_inl2, threeSixWitness_critRatio_inr]; fin_cases i <;> norm_num)]
    rw [show (Finset.univ.filter fun i : Fin 6 ↦
        (plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 2) -
          plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inr i)) < 0 ∧
        0 < (plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 2) -
          plJacobiCritRatio threeSixWitnessF threeSixWitnessG
            (Sum.inl 0) (Sum.inr (cycNext (by decide : 0 < 6) i)))) = ∅ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycNext_six_eq,
        threeSixWitness_critRatio_inl2, threeSixWitness_critRatio_inr, Finset.notMem_empty,
        iff_false]; fin_cases i <;> norm_num]; decide

private theorem plJacobiMult_threeSixJoin_inl_zero_inr (ord : LinearOrder (Fin 3 ⊕ Fin 6))
    (𝔽 : Type*) [DivisionRing 𝔽] (i : Fin 6) :
    let _ := ord
    threeSixJoin.plJacobiMult 𝔽 threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inr i) =
      if i.val % 2 = 0 then 1 else 0 := by
  let _ := ord
  dsimp only
  have hg0i : threeSixWitnessG (Sum.inl (0 : Fin 3)) ≠ threeSixWitnessG (Sum.inr i) :=
    (threeSixWitnessG_lt (by
      rw [vertices_link_threeSixJoin_inl_zero]; exact Or.inr (Set.mem_range_self i))).ne
  let a := cycPrev (by decide : 0 < 6) i; let b := cycNext (by decide : 0 < 6) i
  have hab : a ≠ b := by
    dsimp [a, b]; rw [cycPrev_six_eq, cycNext_six_eq]; fin_cases i <;> decide
  obtain ⟨hL, hc_inj, hverts, hadj⟩ := isLinkCycle_join_two_pairs_enum hab
  let c : Fin 4 → Fin 3 ⊕ Fin 6 := ![Sum.inl 1, Sum.inr a, Sum.inl 2, Sum.inr b]
  let φ : Fin 3 ⊕ Fin 6 → ℝ := fun w ↦
    plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inr i) -
      plJacobiCritRatio threeSixWitnessF threeSixWitnessG (Sum.inl 0) w
  let L' := join (simplexBoundary ({1, 2} : Finset (Fin 3)))
    (simplexBoundary ({a, b} : Finset (Fin 6)))
  have hMsub : L'.vertices ⊆ (link threeSixJoin {Sum.inl 0}).vertices := fun w hw ↦ by
    rw [hverts] at hw; obtain ⟨j, rfl⟩ := hw
    rw [vertices_link_threeSixJoin_inl_zero]; fin_cases j <;> simp
  rw [plJacobiMult_of_edge 𝔽 (Sum.inl_ne_inr : Sum.inl (0 : Fin 3) ≠ Sum.inr i)
      (mem_threeSixJoin_inl_zero_inr i) hg0i,
    lowerLink_pair_of_eq (plJacobiPencil_critRatio_eq hg0i), link_threeSixJoin_inl_zero_inr i,
    restrict_lowerLink_threeSixWitness _ hMsub]
  have hpos_eval (hpos : ∀ j : Fin 4, 0 < φ (c j)) :
      (L'.induceOn {w | φ w < 0}).totalReducedBetti 𝔽 = 1 := by
    rw [hL.totalReducedBetti_restrict_lt_zero_eq_natAbs 𝔽 (by decide : 3 ≤ 4) hc_inj hverts hadj
      (fun j ↦ (hpos j).ne'),
      Finset.filter_eq_empty_iff.mpr fun j _ ⟨hlt, _⟩ ↦ not_lt_of_gt (hpos j) hlt]; decide
  have hneg_eval (h0 : φ (c 0) < 0) (h1 : φ (c 1) < 0) (h2 : 0 < φ (c 2)) (h3 : φ (c 3) < 0) :
      (L'.induceOn {w | φ w < 0}).totalReducedBetti 𝔽 = 0 := by
    rw [hL.totalReducedBetti_restrict_lt_zero_eq_natAbs 𝔽 (by decide : 3 ≤ 4) hc_inj hverts hadj
      (fun j ↦ by fin_cases j <;> [exact h0.ne; exact h1.ne; exact h2.ne'; exact h3.ne])]
    rw [show (Finset.univ.filter fun j : Fin 4 ↦
        φ (c j) < 0 ∧ 0 < φ (c (cycNext (by decide : 0 < 4) j))) = {1} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycNext_four_eq,
        Finset.mem_singleton]
      fin_cases j <;> simp [h0, h1, h2, h3, not_lt_of_gt h0, not_lt_of_gt h2, h1.not_gt]]; decide
  fin_cases i <;> first
    | exact hpos_eval fun j ↦ by fin_cases j <;>
        norm_num [φ, c, a, b, cycPrev_six_eq, cycNext_six_eq, threeSixWitness_critRatio_inr,
          threeSixWitness_critRatio_inl1, threeSixWitness_critRatio_inl2]
    | exact hneg_eval
        (by norm_num [φ, c, threeSixWitness_critRatio_inr, threeSixWitness_critRatio_inl1])
        (by norm_num [φ, c, a, cycPrev_six_eq, threeSixWitness_critRatio_inr])
        (by norm_num [φ, c, threeSixWitness_critRatio_inr, threeSixWitness_critRatio_inl2])
        (by norm_num [φ, c, b, cycNext_six_eq, threeSixWitness_critRatio_inr])

/-- Main `3`-dimensional multiplicity-`2` and odd-unweighted-degree witness on `C₃ * C₆ ≅ S³`:
for any linear order `ord` on `Fin 3 ⊕ Fin 6` and any division ring `𝔽`, edge `{inl 0, inl 1}` has
multiplicity `2`, `{inl 0, inl 2}` has multiplicity `1`, `{inl 0, inr i}` has multiplicity `1` for
even `i` and `0` for odd `i`, the weighted degree of `inl 0` is `6` (even), and the unweighted
degree of `inl 0` in `plJacobiComplex` is `5` (odd). -/
theorem threeSixJoin_witness (ord : LinearOrder (Fin 3 ⊕ Fin 6)) (𝔽 : Type*) [DivisionRing 𝔽] :
    let _ := ord
    threeSixJoin.IsPLGenericAt threeSixWitnessF threeSixWitnessG (Sum.inl 0) ∧
      threeSixJoin.plJacobiMult 𝔽 threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 1) = 2 ∧
      threeSixJoin.plJacobiMult 𝔽 threeSixWitnessF threeSixWitnessG (Sum.inl 0) (Sum.inl 2) = 1 ∧
      (∀ i : Fin 6, threeSixJoin.plJacobiMult 𝔽 threeSixWitnessF threeSixWitnessG
          (Sum.inl 0) (Sum.inr i) = if i.val % 2 = 0 then 1 else 0) ∧
      (∑ v ∈ ((link threeSixJoin {Sum.inl 0}).isFinite_of_finite_faces
          (isCombinatorialSphere_threeSixJoin.finite_faces.subset link_le)).toFinset,
        threeSixJoin.plJacobiMult 𝔽 threeSixWitnessF threeSixWitnessG (Sum.inl 0) v) = 6 ∧
      {v : Fin 3 ⊕ Fin 6 |
        (threeSixJoin.plJacobiComplex 𝔽 threeSixWitnessF threeSixWitnessG).oneSkeleton.Adj
          (Sum.inl 0) v}.ncard = 5 := by
  let _ := ord; obtain ⟨hm01, hm02⟩ := plJacobiMult_threeSixJoin_inl_zero_inl ord 𝔽
  have hm0i := plJacobiMult_threeSixJoin_inl_zero_inr ord 𝔽
  let hLkFin := (link threeSixJoin {Sum.inl 0}).isFinite_of_finite_faces
    (isCombinatorialSphere_threeSixJoin.finite_faces.subset link_le)
  have hVfin : hLkFin.toFinset =
      {Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5} := by
    ext v; rw [hLkFin.mem_toFinset, vertices_link_threeSixJoin_inl_zero]
    rcases v with r | i <;> [fin_cases r <;> simp; fin_cases i <;> simp]
  have hsum : (∑ v ∈ hLkFin.toFinset,
      threeSixJoin.plJacobiMult 𝔽 threeSixWitnessF threeSixWitnessG (Sum.inl 0) v) = 6 := by
    rw [hVfin]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, hm01, hm02]; simp only [hm0i]; norm_num
  have hadj_set : {v : Fin 3 ⊕ Fin 6 |
      (threeSixJoin.plJacobiComplex 𝔽 threeSixWitnessF threeSixWitnessG).oneSkeleton.Adj
        (Sum.inl 0) v} = (({Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 4} :
      Finset (Fin 3 ⊕ Fin 6)) : Set (Fin 3 ⊕ Fin 6)) := by
    ext v; simp only [Set.mem_ofPred_eq, oneSkeleton_adj_plJacobiComplex_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    rcases v with r | i
    · fin_cases r <;> [simp; simp [mem_threeSixJoin_inl_zero_inl 1 (by decide), hm01];
        simp [mem_threeSixJoin_inl_zero_inl 2 (by decide), hm02]]
    · fin_cases i <;> simp [mem_threeSixJoin_inl_zero_inr, hm0i]
  exact ⟨isPLGenericAt_threeSixJoin_witness, hm01, hm02, hm0i, hsum,
    by rw [hadj_set, Set.ncard_coe_finset]; decide⟩

/-- Existential formulation of the `3`-dimensional `C₃ * C₆ ≅ S³` witness exhibiting generic `f, g`
with multiplicity-`2` edge `{inl 0, inl 1}`, even weighted degree `6`, and odd unweighted degree
`5`. -/
theorem exists_threeSixJoin_multiplicity_two_odd_unweighted_degree (𝔽 : Type*) [DivisionRing 𝔽] :
    ∃ f g : Fin 3 ⊕ Fin 6 → ℝ, threeSixJoin.IsPLGenericAt f g (Sum.inl 0) ∧
      ∀ ord : LinearOrder (Fin 3 ⊕ Fin 6), let _ := ord
        threeSixJoin.plJacobiMult 𝔽 f g (Sum.inl 0) (Sum.inl 1) = 2 ∧
        (∑ v ∈ ((link threeSixJoin {Sum.inl 0}).isFinite_of_finite_faces
            (isCombinatorialSphere_threeSixJoin.finite_faces.subset link_le)).toFinset,
          threeSixJoin.plJacobiMult 𝔽 f g (Sum.inl 0) v) = 6 ∧
        {v : Fin 3 ⊕ Fin 6 |
          (threeSixJoin.plJacobiComplex 𝔽 f g).oneSkeleton.Adj (Sum.inl 0) v}.ncard = 5 :=
  ⟨threeSixWitnessF, threeSixWitnessG, isPLGenericAt_threeSixJoin_witness, fun ord ↦
    let h := threeSixJoin_witness ord 𝔽; ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

end Witnesses3D

end PreAbstractSimplicialComplex
