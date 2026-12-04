module

public import PaperLib.Combinatorics.Polytope.MatchingField.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Regular Triangulations of Products of Simplices

Regular triangulations of the product of standard simplices $\Delta^{n-1} \times \Delta^{r-1}$,
their spanning-tree characterization in the complete bipartite graph $K_{n,r}$, covering and
proper-intersection properties, and generic perturbation of regular-triangulation liftings.

## Main definitions

- `PaperLib.MatchingField.simplexProdVertex`: canonical vertex embedding of `Fin n × Fin r` into
  `(Fin n → ℝ) × (Fin r → ℝ)`.
- `PaperLib.MatchingField.IsLowerFace`, `PaperLib.MatchingField.IsRegularTriangulationLifting`,
  `PaperLib.MatchingField.IsMaximalLowerFace`, `PaperLib.MatchingField.regularTriangulationOf`,
  `PaperLib.MatchingField.regularTriangulations`: lower faces, regular triangulation liftings, and
  the induced set of maximal simplices.
- `PaperLib.MatchingField.bipartiteGraph`, `PaperLib.MatchingField.cyclicShift`,
  `PaperLib.MatchingField.walkAltSum`, `PaperLib.MatchingField.treePotentials`: bipartite graph on
  `Fin n ⊕ Fin r`, cyclic shift, alternating walk sums, and spanning-tree potentials.

## Main results

- `PaperLib.MatchingField.simplexProdVertex_injective`: injectivity of the canonical vertex
  embedding.
- `PaperLib.MatchingField.isLowerFace_iff_exists_potentials`: dual potential characterization of
  lower faces.
- `PaperLib.MatchingField.affineIndependent_simplexProdVertex_iff_acyclic`: affine independence of
  a vertex subset equals acyclicity of its bipartite graph.
- `PaperLib.MatchingField.isTree_of_mem_regularTriangulationOf`,
  `PaperLib.MatchingField.card_eq_of_mem_regularTriangulationOf`: maximal lower faces of a regular
  triangulation lifting are spanning trees of $K_{n,r}$ with `n + r - 1` edges.
- `PaperLib.MatchingField.mem_convexHull_union_regularTriangulationOf`,
  `PaperLib.MatchingField.inter_convexHull_regularTriangulationOf`: covering and proper
  face-intersection properties of the induced regular triangulation.
- `PaperLib.MatchingField.exists_tropGeneric_eq_regularTriangulationOf`: every regular
  triangulation lifting can be perturbed to one whose negated pointed augmentation is tropically
  generic without changing the induced triangulation.

## References

- M. Develin and B. Sturmfels, *Tropical convexity*, Doc. Math. **9** (2004), 1–27,
  doi:10.4171/dm/154.
- A. Postnikov, *Permutohedra, associahedra, and beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106, doi:10.1093/imrn/rnn153.
- H. Edelsbrunner and N. R. Shah, *Incremental topological flipping works for regular
  triangulations*, Algorithmica **15** (1996), no. 3, 223–241, doi:10.1007/bf01975867.
- I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, doi:10.1007/978-0-8176-4771-1.
- D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in
  Mathematics **161**, American Mathematical Society, 2015, doi:10.1090/gsm/161.
-/

public section

open scoped BigOperators

namespace PaperLib

namespace MatchingField

/-! ### Simplex Product Vertices and Lower Faces -/

/-- Canonical embedding of the vertex `(i, j)` of $\Delta^{n-1} \times \Delta^{r-1}$ into
`(Fin n → ℝ) × (Fin r → ℝ)` as `(e_i, f_j)`. -/
def simplexProdVertex (n r : ℕ) (p : Fin n × Fin r) : (Fin n → ℝ) × (Fin r → ℝ) :=
  (Pi.single p.1 1, Pi.single p.2 1)

theorem simplexProdVertex_def (n r : ℕ) (p : Fin n × Fin r) :
    simplexProdVertex n r p = (Pi.single p.1 1, Pi.single p.2 1) := by rfl

@[simp]
theorem simplexProdVertex_fst (n r : ℕ) (p : Fin n × Fin r) :
    (simplexProdVertex n r p).1 = Pi.single p.1 1 := by rfl

@[simp]
theorem simplexProdVertex_snd (n r : ℕ) (p : Fin n × Fin r) :
    (simplexProdVertex n r p).2 = Pi.single p.2 1 := by rfl

/-- The canonical vertex embedding of $\Delta^{n-1} \times \Delta^{r-1}$ is injective. -/
theorem simplexProdVertex_injective (n r : ℕ) : Function.Injective (simplexProdVertex n r) := by
  intro p q h
  exact Prod.ext
    (by by_contra hne
        have := congrFun (congrArg Prod.fst h) p.1; simp [Pi.single_eq_of_ne hne] at this)
    (by by_contra hne
        have := congrFun (congrArg Prod.snd h) p.2; simp [Pi.single_eq_of_ne hne] at this)

/-- A subset `F` of vertices of $\Delta^{n-1} \times \Delta^{r-1}$ is a lower face of the lifting
`ω : Matrix (Fin n) (Fin r) ℝ` if some affine functional lies below `ω` at all vertices and
attains equality precisely on `F`. -/
def IsLowerFace {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ) (F : Finset (Fin n × Fin r)) : Prop :=
  ∃ L : ((Fin n → ℝ) × (Fin r → ℝ)) →ᵃ[ℝ] ℝ,
    (∀ p : Fin n × Fin r, L (simplexProdVertex n r p) ≤ ω p.1 p.2) ∧
    F = Finset.univ.filter fun p ↦ L (simplexProdVertex n r p) = ω p.1 p.2

theorem isLowerFace_def {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ) (F : Finset (Fin n × Fin r)) :
    IsLowerFace ω F ↔
      ∃ L : ((Fin n → ℝ) × (Fin r → ℝ)) →ᵃ[ℝ] ℝ,
        (∀ p : Fin n × Fin r, L (simplexProdVertex n r p) ≤ ω p.1 p.2) ∧
        F = Finset.univ.filter fun p ↦ L (simplexProdVertex n r p) = ω p.1 p.2 := by rfl

private noncomputable def potentialAffineMap {n r : ℕ} (y : Fin n → ℝ) (x : Fin r → ℝ) :
    ((Fin n → ℝ) × (Fin r → ℝ)) →ᵃ[ℝ] ℝ :=
  ({ toFun := fun v ↦ (∑ i : Fin n, y i * v.1 i) + ∑ j : Fin r, x j * v.2 j
     map_add' := fun u v ↦ by
       simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
     map_smul' := fun c v ↦ by
       simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
         mul_left_comm, ← Finset.mul_sum, ← mul_add] } :
    ((Fin n → ℝ) × (Fin r → ℝ)) →ₗ[ℝ] ℝ).toAffineMap

private lemma potentialAffineMap_simplexProdVertex {n r : ℕ} (y : Fin n → ℝ) (x : Fin r → ℝ)
    (p : Fin n × Fin r) : potentialAffineMap y x (simplexProdVertex n r p) = y p.1 + x p.2 := by
  simp only [potentialAffineMap, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
    simplexProdVertex_fst, simplexProdVertex_snd, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma affineMap_apply_eq_linear_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ᵃ[ℝ] ℝ) (v : V) : L v = L.linear v + L 0 := by
  simpa only [vadd_eq_add, add_zero] using L.map_vadd (0 : V) v

private lemma affineMap_apply_linear_combination {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} (L : V →ᵃ[ℝ] ℝ) (s : Finset ι) (v : ι → V) (w : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) : L (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i * L (v i) := by
  rw [affineMap_apply_eq_linear_add L, map_sum]
  simp_rw [map_smul, smul_eq_mul, affineMap_apply_eq_linear_add L (v _), mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]

/-- A vertex subset `F` is a lower face of `ω` if and only if there exist row and column potentials
`y : Fin n → ℝ` and `x : Fin r → ℝ` with `y i + x j ≤ ω i j` and equality precisely on `F`. -/
theorem isLowerFace_iff_exists_potentials {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ)
    (F : Finset (Fin n × Fin r)) :
    IsLowerFace ω F ↔
      ∃ (y : Fin n → ℝ) (x : Fin r → ℝ),
        (∀ i j, y i + x j ≤ ω i j) ∧
        F = Finset.univ.filter fun p ↦ y p.1 + x p.2 = ω p.1 p.2 := by
  constructor
  · rintro ⟨L, hle, rfl⟩
    let y : Fin n → ℝ := fun i ↦ L.linear (Pi.single i 1, 0) + L 0
    let x : Fin r → ℝ := fun j ↦ L.linear (0, Pi.single j 1)
    have heval : ∀ p : Fin n × Fin r, L (simplexProdVertex n r p) = y p.1 + x p.2 := fun p ↦ by
      rw [affineMap_apply_eq_linear_add,
        show simplexProdVertex n r p = (Pi.single p.1 1, 0) + (0, Pi.single p.2 1) by
          ext <;> simp [simplexProdVertex], map_add]
      dsimp only [y, x]; ring
    exact ⟨y, x, fun i j ↦ by simpa only [heval (i, j)] using hle (i, j),
      by ext p; simp [heval p]⟩
  · rintro ⟨y, x, hle, rfl⟩
    exact ⟨potentialAffineMap y x,
      fun p ↦ by rw [potentialAffineMap_simplexProdVertex]; exact hle p.1 p.2,
      by ext p; simp [potentialAffineMap_simplexProdVertex]⟩

/-- A lifting `ω : Matrix (Fin n) (Fin r) ℝ` induces a regular triangulation of
$\Delta^{n-1} \times \Delta^{r-1}$ if every lower face of `ω` is affinely independent. -/
@[expose] def IsRegularTriangulationLifting {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ F : Finset (Fin n × Fin r),
    IsLowerFace ω F → AffineIndependent ℝ (fun p : F ↦ simplexProdVertex n r p.1)

theorem isRegularTriangulationLifting_def {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ) :
    IsRegularTriangulationLifting ω ↔
      ∀ F : Finset (Fin n × Fin r),
        IsLowerFace ω F → AffineIndependent ℝ (fun p : F ↦ simplexProdVertex n r p.1) := Iff.rfl

/-- A lower face `F` of `ω` is maximal if no strictly larger subset of vertices is a lower face. -/
@[expose] def IsMaximalLowerFace {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ)
    (F : Finset (Fin n × Fin r)) : Prop :=
  IsLowerFace ω F ∧ ∀ F', IsLowerFace ω F' → F ⊆ F' → F' = F

theorem isMaximalLowerFace_def {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ)
    (F : Finset (Fin n × Fin r)) :
    IsMaximalLowerFace ω F ↔
      IsLowerFace ω F ∧ ∀ F', IsLowerFace ω F' → F ⊆ F' → F' = F := Iff.rfl

/-- The set of maximal lower faces induced by a lifting `ω`. -/
noncomputable def regularTriangulationOf {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ) :
    Finset (Finset (Fin n × Fin r)) := by
  classical exact Finset.univ.filter (IsMaximalLowerFace ω)

@[simp]
theorem mem_regularTriangulationOf {n r : ℕ} {ω : Matrix (Fin n) (Fin r) ℝ}
    {F : Finset (Fin n × Fin r)} :
    F ∈ regularTriangulationOf ω ↔ IsMaximalLowerFace ω F := by
  classical simp [regularTriangulationOf]

/-- The finite set of all regular triangulations of $\Delta^{n-1} \times \Delta^{r-1}$. -/
noncomputable def regularTriangulations (n r : ℕ) :
    Finset (Finset (Finset (Fin n × Fin r))) := by
  classical
  exact Finset.univ.filter fun T ↦
    ∃ ω : Matrix (Fin n) (Fin r) ℝ, IsRegularTriangulationLifting ω ∧ regularTriangulationOf ω = T

@[simp]
theorem mem_regularTriangulations {n r : ℕ} {T : Finset (Finset (Fin n × Fin r))} :
    T ∈ regularTriangulations n r ↔
      ∃ ω : Matrix (Fin n) (Fin r) ℝ,
        IsRegularTriangulationLifting ω ∧ regularTriangulationOf ω = T := by
  classical simp [regularTriangulations]

/-! ### Bipartite Graph, Acyclicity, and Spanning Trees -/

/-- The bipartite `SimpleGraph` on `Fin n ⊕ Fin r` with edges given by `F`. -/
@[expose] def bipartiteGraph {n r : ℕ} (F : Finset (Fin n × Fin r)) :
    SimpleGraph (Fin n ⊕ Fin r) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => (i, j) ∈ F
    | Sum.inr j, Sum.inl i => (i, j) ∈ F
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp]
theorem bipartiteGraph_adj_inl_inr {n r : ℕ} (F : Finset (Fin n × Fin r)) (i : Fin n) (j : Fin r) :
    (bipartiteGraph F).Adj (Sum.inl i) (Sum.inr j) ↔ (i, j) ∈ F := Iff.rfl

@[simp]
theorem bipartiteGraph_adj_inr_inl {n r : ℕ} (F : Finset (Fin n × Fin r)) (j : Fin r) (i : Fin n) :
    (bipartiteGraph F).Adj (Sum.inr j) (Sum.inl i) ↔ (i, j) ∈ F := Iff.rfl

@[simp]
theorem bipartiteGraph_adj_inl_inl {n r : ℕ} (F : Finset (Fin n × Fin r)) (i i' : Fin n) :
    ¬ (bipartiteGraph F).Adj (Sum.inl i) (Sum.inl i') := id

@[simp]
theorem bipartiteGraph_adj_inr_inr {n r : ℕ} (F : Finset (Fin n × Fin r)) (j j' : Fin r) :
    ¬ (bipartiteGraph F).Adj (Sum.inr j) (Sum.inr j') := id

theorem bipartiteGraph_mono {n r : ℕ} {F₁ F₂ : Finset (Fin n × Fin r)} (h : F₁ ⊆ F₂) :
    bipartiteGraph F₁ ≤ bipartiteGraph F₂ := by
  rintro (i | j) (i' | j') hadj <;> first | exact False.elim hadj | exact h hadj

/-- The edge finset of `bipartiteGraph F` has cardinality `F.card`. -/
theorem card_edgeFinset_bipartiteGraph {n r : ℕ} (F : Finset (Fin n × Fin r))
    [Fintype (bipartiteGraph F).edgeSet] : (bipartiteGraph F).edgeFinset.card = F.card := by
  classical
  symm
  refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2))
    (fun p hp ↦ SimpleGraph.mem_edgeFinset.mpr hp)
    (fun p₁ _ p₂ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1)
    (fun e he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v => cases u <;> cases v <;>
          first | exact False.elim he | exact ⟨(_, _), he, rfl⟩ | exact ⟨(_, _), he, Sym2.eq_swap⟩)

/-- Walks in `bipartiteGraph F` alternate between left and right vertices at each step. -/
theorem bipartiteGraph_walk_alternate {n r : ℕ} {F : Finset (Fin n × Fin r)}
    {u v : Fin n ⊕ Fin r} (p : (bipartiteGraph F).Walk u v) (k : ℕ) (hk : k ≤ p.length) :
    (u.isLeft = true → (p.getVert k).isLeft = (k % 2 == 0)) ∧
    (u.isLeft = false → (p.getVert k).isLeft = (k % 2 == 1)) := by
  induction p generalizing k with
  | nil => have h0 : k = 0 := Nat.le_zero.mp hk; subst h0; simp
  | @cons a b _ hab _ ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hih := ih k' (Nat.le_of_succ_le_succ hk)
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      constructor <;> intro ha
      · have hb : b.isLeft = false := by
          cases a <;> cases b <;> first | rfl | exact False.elim hab | simp at ha
        rw [hih.2 hb]; rcases Nat.mod_two_eq_zero_or_one k' with h | h <;> simp [Nat.add_mod, h]
      · have hb : b.isLeft = true := by
          cases a <;> cases b <;> first | rfl | exact False.elim hab | simp at ha
        rw [hih.1 hb]; rcases Nat.mod_two_eq_zero_or_one k' with h | h <;> simp [Nat.add_mod, h]

private lemma bipartiteGraph_closedWalk_even_length {n r : ℕ} {F : Finset (Fin n × Fin r)}
    {v : Fin n ⊕ Fin r} (c : (bipartiteGraph F).Walk v v) : c.length % 2 = 0 := by
  have halt := bipartiteGraph_walk_alternate c c.length le_rfl
  rw [c.getVert_length] at halt
  cases hv : v.isLeft
  · have h1 := halt.2 hv; rw [hv] at h1
    rcases Nat.mod_two_eq_zero_or_one c.length with h | h
    · exact h
    · simp [h] at h1
  · have h1 := halt.1 hv; rw [hv] at h1; simpa using h1.symm

/-- Every nonempty acyclic bipartite edge set `F` has an edge incident to a vertex of degree `1`. -/
theorem exists_mem_of_degree_one {n r : ℕ} {F : Finset (Fin n × Fin r)}
    (hacyc : (bipartiteGraph F).IsAcyclic) (hne : F.Nonempty) :
    ∃ p ∈ F, (∀ j', (p.1, j') ∈ F → j' = p.2) ∨ (∀ i', (i', p.2) ∈ F → i' = p.1) := by
  classical
  obtain ⟨⟨i₀, j₀⟩, hmem⟩ := hne
  let G := bipartiteGraph F; let cc := G.connectedComponentMk (Sum.inl i₀)
  have htree : cc.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent cc
  have hadj₀ : G.Adj (Sum.inl i₀) (Sum.inr j₀) := hmem
  have : Nontrivial cc.supp :=
    ⟨⟨⟨Sum.inl i₀, rfl⟩, ⟨Sum.inr j₀, SimpleGraph.ConnectedComponent.sound hadj₀.reachable.symm⟩,
      fun h ↦ by cases congrArg Subtype.val h⟩⟩
  obtain ⟨⟨v, hv⟩, hdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
  obtain ⟨⟨u, _⟩, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hadjG : G.Adj v u := hadj
  cases v with
  | inl i => cases u with
    | inl _ => exact False.elim hadjG
    | inr j => exact ⟨(i, j), hadjG, Or.inl fun j' hj' ↦ Sum.inr.inj (congrArg Subtype.val
        (huniq ⟨Sum.inr j', (SimpleGraph.ConnectedComponent.sound
          (show G.Adj (Sum.inl i) (Sum.inr j') from hj').reachable).symm.trans hv⟩ hj'))⟩
  | inr j => cases u with
    | inl i => exact ⟨(i, j), hadjG, Or.inr fun i' hi' ↦ Sum.inl.inj (congrArg Subtype.val
        (huniq ⟨Sum.inl i', (SimpleGraph.ConnectedComponent.sound
          (show G.Adj (Sum.inr j) (Sum.inl i') from hi').reachable).symm.trans hv⟩ hi'))⟩
    | inr _ => exact False.elim hadjG

private lemma zero_of_bipartite_circulation_of_acyclic {n r : ℕ} {F : Finset (Fin n × Fin r)}
    (hacyc : (bipartiteGraph F).IsAcyclic) (w : Fin n × Fin r → ℝ)
    (hrow : ∀ i : Fin n, ∑ p ∈ F, (if p.1 = i then w p else 0) = 0)
    (hcol : ∀ j : Fin r, ∑ p ∈ F, (if p.2 = j then w p else 0) = 0) :
    ∀ p ∈ F, w p = 0 := by
  classical
  induction hcard : F.card generalizing F with
  | zero =>
    intro p hp; rw [Finset.card_eq_zero.mp hcard] at hp; exact absurd hp (Finset.notMem_empty p)
  | succ k ih =>
    obtain ⟨p₀, hp₀, hleaf⟩ := exists_mem_of_degree_one hacyc (Finset.card_pos.mp (by omega))
    have hwp₀ : w p₀ = 0 := by
      rcases hleaf with h1 | h2
      · have h0 := hrow p₀.1
        rw [Finset.sum_eq_single p₀ (fun q hq hne ↦ ite_eq_right fun (h : q.1 = p₀.1) ↦
          hne (Prod.ext h (h1 q.2 (h ▸ hq)))) (fun h ↦ absurd hp₀ h)] at h0; simpa using h0
      · have h0 := hcol p₀.2
        rw [Finset.sum_eq_single p₀ (fun q hq hne ↦ ite_eq_right fun (h : q.2 = p₀.2) ↦
          hne (Prod.ext (h2 q.1 (h ▸ hq)) h)) (fun h ↦ absurd hp₀ h)] at h0; simpa using h0
    intro p hp; by_cases hpp : p = p₀
    · rw [hpp, hwp₀]
    · exact ih (hacyc.anti (bipartiteGraph_mono (Finset.erase_subset p₀ F)))
        (fun i ↦ by rw [Finset.sum_erase_eq_sub hp₀, hrow i, hwp₀]; simp)
        (fun j ↦ by rw [Finset.sum_erase_eq_sub hp₀, hcol j, hwp₀]; simp)
        (by rw [Finset.card_erase_of_mem hp₀, hcard]; omega) p (Finset.mem_erase.mpr ⟨hpp, hp⟩)

private lemma weightedVSub_simplexProdVertex_eq {n r : ℕ} (F : Finset (Fin n × Fin r))
    (w : F → ℝ) (hw : ∑ p : F, w p = 0) :
    Finset.univ.weightedVSub (fun p : F ↦ simplexProdVertex n r p.1) w =
      (fun i ↦ ∑ p : F, if p.1.1 = i then w p else 0,
       fun j ↦ ∑ p : F, if p.1.2 = j then w p else 0) := by
  rw [Finset.weightedVSub_eq_linear_combination _ hw]
  ext i
  · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
      simplexProdVertex_fst, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : p.1.1 = i <;> simp [h]
  · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
      simplexProdVertex_snd, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : p.1.2 = i <;> simp [h]

/-- Cyclic forward shift `t ↦ (t + 1) mod m` on `Fin m` for `0 < m`. -/
def cyclicShift {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun t := ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩
  invFun t := ⟨(t.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv t := Fin.ext (by
    change ((t.1 + 1) % m + m - 1) % m = t.1; have ht := t.isLt
    by_cases h : t.1 + 1 = m
    · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : t.1 + 1 < m), show t.1 + 1 + m - 1 = t.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht])
  right_inv t := Fin.ext (by
    change ((t.1 + m - 1) % m + 1) % m = t.1; have ht := t.isLt
    by_cases h : t.1 = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show t.1 + m - 1 = t.1 - 1 + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : t.1 - 1 < m),
        show t.1 - 1 + 1 = t.1 by omega, Nat.mod_eq_of_lt ht])

@[simp] theorem cyclicShift_val {m : ℕ} (hm : 0 < m) (t : Fin m) :
    (cyclicShift hm t).1 = (t.1 + 1) % m := by rfl

@[simp] theorem cyclicShift_symm_val {m : ℕ} (hm : 0 < m) (t : Fin m) :
    ((cyclicShift hm).symm t).1 = (t.1 + m - 1) % m := by rfl

/-- A non-acyclic bipartite edge set `F` contains an alternating cycle of length `2 * m`
(`m ≥ 2`). -/
theorem exists_bipartite_cycle_matchings {n r : ℕ} {F : Finset (Fin n × Fin r)}
    {v₀ : Fin n ⊕ Fin r} {c : (bipartiteGraph F).Walk v₀ v₀} (hc : c.IsCycle) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (u : Fin k → Fin n) (v : Fin k → Fin r),
      Function.Injective u ∧ Function.Injective v ∧
      (∀ t : Fin k, (u t, v t) ∈ F) ∧
      (∀ t : Fin k, (u t, v (cyclicShift (by omega : 0 < k) t)) ∈ F) := by
  have heven := bipartiteGraph_closedWalk_even_length c
  let k := c.length / 2; have hk2 : 2 * k = c.length := by omega
  have hk_ge2 : 2 ≤ k := by have := hc.three_le_length; omega
  have extract : ∀ (i₀ : Fin n) (c' : (bipartiteGraph F).Walk (Sum.inl i₀) (Sum.inl i₀)),
      c'.IsCycle → c'.length = 2 * k →
      ∃ (u : Fin k → Fin n) (v : Fin k → Fin r),
        Function.Injective u ∧ Function.Injective v ∧ (∀ t : Fin k, (u t, v t) ∈ F) ∧
        (∀ t : Fin k, (u t, v (cyclicShift (by omega : 0 < k) t)) ∈ F) := fun i₀ c' hc' hclen ↦ by
    have hld : c'.support.dropLast.length = c'.length := by
      rw [List.length_dropLast, c'.length_support]; omega
    have hinj : ∀ a b : Fin c'.length, c'.getVert a.1 = c'.getVert b.1 → a = b := fun a b heq ↦ by
      have h1 : c'.support.dropLast[a.1]'(by rw [hld]; exact a.isLt) =
          c'.support.dropLast[b.1]'(by rw [hld]; exact b.isLt) := by
        rw [List.getElem_dropLast, List.getElem_dropLast,
          ← c'.getVert_eq_support_getElem (le_of_lt a.isLt),
          ← c'.getVert_eq_support_getElem (le_of_lt b.isLt), heq]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hc'.nodup_dropLast_support).mp h1)
    have hL : ∀ t : Fin k, ∃ i, c'.getVert (2 * t.1) = Sum.inl i := fun t ↦ by
      have h := (bipartiteGraph_walk_alternate c' (2 * t.1) (by omega)).1 rfl
      cases hg : c'.getVert (2 * t.1) with
      | inl i => exact ⟨i, rfl⟩ | inr _ => rw [hg] at h; simp [Nat.mul_mod_right] at h
    have hR : ∀ t : Fin k, ∃ j, c'.getVert (2 * t.1 + 1) = Sum.inr j := fun t ↦ by
      have h := (bipartiteGraph_walk_alternate c' (2 * t.1 + 1) (by omega)).1 rfl
      cases hg : c'.getVert (2 * t.1 + 1) with
      | inr j => exact ⟨j, rfl⟩ | inl _ => rw [hg] at h; simp [Nat.add_mod, Nat.mul_mod_right] at h
    let u t := Classical.choose (hL t); let v t := Classical.choose (hR t)
    have hu t : c'.getVert (2 * t.1) = Sum.inl (u t) := Classical.choose_spec (hL t)
    have hv t : c'.getVert (2 * t.1 + 1) = Sum.inr (v t) := Classical.choose_spec (hR t)
    let sh := (cyclicShift (by omega : 0 < k)).symm
    refine ⟨u, fun t ↦ v (sh t),
      fun a b hab ↦ Fin.ext (by
        have := congrArg Fin.val (hinj ⟨2 * a.1, by omega⟩ ⟨2 * b.1, by omega⟩
          (by rw [hu, hu, hab])); dsimp at this; omega),
      fun a b hab ↦ sh.injective (Fin.ext (by
        have := congrArg Fin.val (hinj ⟨2 * (sh a).1 + 1, by omega⟩ ⟨2 * (sh b).1 + 1, by omega⟩
          (by rw [hv, hv]; exact congrArg Sum.inr hab)); dsimp at this; omega)),
      fun t ↦ ?_, fun t ↦ by
        dsimp only [sh]; rw [Equiv.symm_apply_apply]
        have hadj := c'.adj_getVert_succ (by omega : 2 * t.1 < c'.length)
        rwa [hu t, hv t] at hadj⟩
    let s := sh t; have hadj := c'.adj_getVert_succ (by omega : 2 * s.1 + 1 < c'.length)
    rw [hv s] at hadj
    have hcs : (s.1 + 1) % k = t.1 := by
      have h := congrArg Fin.val (Equiv.apply_symm_apply (cyclicShift (by omega : 0 < k)) t)
      simpa only [cyclicShift_val] using h
    have hnext : c'.getVert (2 * s.1 + 1 + 1) = Sum.inl (u t) := by
      have ht := t.isLt; have hs := s.isLt
      by_cases ht0 : t.1 = 0
      · have : s.1 + 1 = k := by by_contra h; rw [Nat.mod_eq_of_lt (by omega)] at hcs; omega
        rw [show 2 * s.1 + 1 + 1 = c'.length by omega, c'.getVert_length,
          show t = ⟨0, by omega⟩ from Fin.ext ht0]
        simpa [SimpleGraph.Walk.getVert_zero] using hu ⟨0, by omega⟩
      · have : s.1 + 1 = t.1 := by
          by_cases hl : s.1 + 1 = k
          · rw [hl, Nat.mod_self] at hcs; omega
          · rwa [Nat.mod_eq_of_lt (by omega)] at hcs
        rw [show 2 * s.1 + 1 + 1 = 2 * t.1 by omega, hu t]
    rwa [hnext] at hadj
  cases v₀ with
  | inl i₀ => obtain ⟨u, v, h⟩ := extract i₀ c hc hk2.symm; exact ⟨k, hk_ge2, u, v, h⟩
  | inr j₀ =>
    have hsnd := c.adj_snd hc.not_nil
    cases h2 : c.snd with
    | inr _ => rw [h2] at hsnd; exact False.elim hsnd
    | inl i₁ =>
      have hm : Sum.inl i₁ ∈ c.support :=
        h2 ▸ List.mem_of_mem_tail (c.snd_mem_tail_support hc.not_nil)
      obtain ⟨u, v, h⟩ := extract i₁ (c.rotate _ hm) (hc.rotate hm) (by rw [c.length_rotate, ← hk2])
      exact ⟨k, hk_ge2, u, v, h⟩

/-- A subset of vertices of $\Delta^{n-1} \times \Delta^{r-1}$ is affinely independent over `ℝ`
if and only if its induced bipartite graph on `Fin n ⊕ Fin r` is acyclic. -/
theorem affineIndependent_simplexProdVertex_iff_acyclic {n r : ℕ}
    (F : Finset (Fin n × Fin r)) :
    AffineIndependent ℝ (fun p : F ↦ simplexProdVertex n r p.1) ↔
      (bipartiteGraph F).IsAcyclic := by
  classical
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro hindep; by_contra hnot
    obtain ⟨v₀, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot
    obtain ⟨k, hk, u, v, hu, hv, h1, h2⟩ := exists_bipartite_cycle_matchings hc
    let e := cyclicShift (by omega : 0 < k)
    let w : F → ℝ := fun p ↦
      (∑ t : Fin k, if (u t, v t) = p.1 then (1 : ℝ) else 0) -
      (∑ t : Fin k, if (u t, v (e t)) = p.1 then (1 : ℝ) else 0)
    have hsum : ∀ f : Fin n × Fin r → ℝ,
        ∑ p : F, w p * f p.1 = ∑ t : Fin k, (f (u t, v t) - f (u t, v (e t))) := fun f ↦ by
      have aux : ∀ (g : Fin k → Fin n × Fin r), (∀ t, g t ∈ F) →
          ∑ p : F, (∑ t : Fin k, if g t = p.1 then (1 : ℝ) else 0) * f p.1 =
            ∑ t : Fin k, f (g t) := fun g hg ↦ by
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ (Finset.sum_eq_single ⟨g t, hg t⟩
          (fun p _ hp ↦ by rw [ite_eq_right (fun h ↦ hp (Subtype.ext h.symm)), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
      simp only [w, sub_mul, Finset.sum_sub_distrib, aux (fun t ↦ (u t, v t)) h1,
        aux (fun t ↦ (u t, v (e t))) h2]
    have hw0 : ∑ p : F, w p = 0 := by simpa using hsum (fun _ ↦ 1)
    have hvsub : Finset.univ.weightedVSub (fun q : F ↦ simplexProdVertex n r q.1) w = 0 := by
      rw [weightedVSub_simplexProdVertex_eq F w hw0]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · simpa [mul_ite] using hsum (fun q ↦ if q.1 = i then 1 else 0)
      · have h := hsum (fun q ↦ if q.2 = j then 1 else 0)
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at h
        change (∑ p : F, if p.1.2 = j then w p else 0) = 0
        rw [h, Equiv.sum_comp e (fun t ↦ if v t = j then (1 : ℝ) else 0), sub_self]
    let t₀ : Fin k := ⟨0, by omega⟩
    have hwt₀ : w ⟨(u t₀, v t₀), h1 t₀⟩ = 1 := by
      have hs1 : ∑ t : Fin k, (if (u t, v t) = (u t₀, v t₀) then (1 : ℝ) else 0) = 1 :=
        (Finset.sum_eq_single t₀ (fun t _ ht ↦ ite_eq_right fun h ↦ ht (hu (congrArg Prod.fst h)))
          (fun h ↦ absurd (Finset.mem_univ t₀) h)).trans (by simp)
      have hs2 : ∑ t : Fin k, (if (u t, v (e t)) = (u t₀, v t₀) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ by
          have ht : t = t₀ := hu (congrArg Prod.fst h)
          have hval := congrArg Fin.val (ht ▸ hv (congrArg Prod.snd h))
          simp only [e, cyclicShift_val, t₀, zero_add] at hval
          rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hval; omega
      dsimp only [w]; rw [hs1, hs2, sub_zero]
    have h0 := hindep w hw0 hvsub ⟨(u t₀, v t₀), h1 t₀⟩; rw [hwt₀] at h0; norm_num at h0
  · intro hacyc w hw0 hvsub p
    rw [weightedVSub_simplexProdVertex_eq F w hw0] at hvsub
    let wf q := if h : q ∈ F then w ⟨q, h⟩ else 0
    have hrow i : ∑ q ∈ F, (if q.1 = i then wf q else 0) = 0 := by
      rw [← Finset.sum_coe_sort F]
      simpa [wf, dite_eq_left] using congrFun (congrArg Prod.fst hvsub) i
    have hcol j : ∑ q ∈ F, (if q.2 = j then wf q else 0) = 0 := by
      rw [← Finset.sum_coe_sort F]
      simpa [wf, dite_eq_left] using congrFun (congrArg Prod.snd hvsub) j
    simpa [wf, p.2] using zero_of_bipartite_circulation_of_acyclic hacyc wf hrow hcol p.1 p.2

/-! ### Spanning Trees, Covering, Proper Intersections, and Generic Perturbation -/

/-- Every lower face is contained in a maximal lower face. -/
theorem exists_isMaximalLowerFace_superset {n r : ℕ} {ω : Matrix (Fin n) (Fin r) ℝ}
    {F : Finset (Fin n × Fin r)} (hF : IsLowerFace ω F) :
    ∃ F' : Finset (Fin n × Fin r), F ⊆ F' ∧ IsMaximalLowerFace ω F' := by
  classical
  let S := Finset.univ.filter fun G ↦ IsLowerFace ω G ∧ F ⊆ G
  obtain ⟨F', hF'S, hF'max⟩ := Finset.exists_max_image S Finset.card
    ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF, Finset.Subset.rfl⟩⟩
  obtain ⟨hF'lf, hFF'⟩ := (Finset.mem_filter.mp hF'S).2
  exact ⟨F', hFF', hF'lf, fun G hGlf hF'G ↦ (Finset.eq_of_subset_of_card_le hF'G
    (hF'max G (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hGlf, hFF'.trans hF'G⟩))).symm⟩

private lemma cut_shift_contradiction {n r : ℕ} {ω : Matrix (Fin n) (Fin r) ℝ}
    {F : Finset (Fin n × Fin r)} (hF : IsMaximalLowerFace ω F)
    (y : Fin n → ℝ) (x : Fin r → ℝ) (hle : ∀ i j, y i + x j ≤ ω i j)
    (hFeq : F = Finset.univ.filter fun p ↦ y p.1 + x p.2 = ω p.1 p.2)
    (A : Finset (Fin n)) (B : Finset (Fin r))
    (hcut_in : ∀ {i : Fin n} {j : Fin r}, (i, j) ∈ F → (i ∈ A ↔ j ∈ B))
    (s : ℝ) (C : Finset (Fin n × Fin r))
    (hC_pos : ∀ p ∈ C, (if p.1 ∈ A then s else 0) + (if p.2 ∈ B then -s else 0) = 1)
    (hC_nonpos : ∀ p : Fin n × Fin r, p ∉ C →
      (if p.1 ∈ A then s else 0) + (if p.2 ∈ B then -s else 0) ≤ 0)
    (hCne : C.Nonempty) : False := by
  classical
  obtain ⟨p₁, hp₁C, hp₁min⟩ :=
    Finset.exists_min_image C (fun p ↦ ω p.1 p.2 - (y p.1 + x p.2)) hCne
  let ε := ω p₁.1 p₁.2 - (y p₁.1 + x p₁.2)
  have hnotF : ∀ p ∈ C, p ∉ F := fun p hp hpF ↦ by
    have h1 := hC_pos p hp; have hiff := hcut_in hpF
    by_cases hA : p.1 ∈ A <;> simp [hA, ← hiff] at h1
  have hε_pos : 0 < ε := sub_pos.mpr (lt_of_le_of_ne (hle p₁.1 p₁.2)
    (by have := hnotF p₁ hp₁C; rw [hFeq] at this; simpa using this))
  let y' i := y i + if i ∈ A then s * ε else 0
  let x' j := x j + if j ∈ B then -s * ε else 0
  have hd i j : (y' i + x' j) - (y i + x j) =
      ((if i ∈ A then s else 0) + (if j ∈ B then -s else 0)) * ε := by
    dsimp [y', x']; split_ifs <;> ring
  have hle' i j : y' i + x' j ≤ ω i j := by
    have h := hd i j; by_cases hp : (i, j) ∈ C
    · rw [hC_pos (i, j) hp, one_mul] at h; have := hp₁min (i, j) hp; dsimp [ε] at h ⊢; linarith
    · linarith [hle i j, mul_nonpos_of_nonpos_of_nonneg (hC_nonpos (i, j) hp) (le_of_lt hε_pos)]
  let F' := Finset.univ.filter fun p : Fin n × Fin r ↦ y' p.1 + x' p.2 = ω p.1 p.2
  have hFF' : F ⊆ F' := fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
    have hpeq : y p.1 + x p.2 = ω p.1 p.2 := by rw [hFeq] at hp; simpa using hp
    have h := hd p.1 p.2; have hiff := hcut_in hp
    by_cases hA : p.1 ∈ A <;> simp [hA, ← hiff] at h <;> linarith⟩
  have hp₁F' : p₁ ∈ F' := Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, by
    have h := hd p₁.1 p₁.2; rw [hC_pos p₁ hp₁C, one_mul] at h; dsimp [ε] at h; linarith⟩
  exact hnotF p₁ hp₁C
    (hF.2 F' ((isLowerFace_iff_exists_potentials ω F').mpr ⟨y', x', hle', rfl⟩) hFF' ▸ hp₁F')

/-- A maximal lower face of a lifting `ω` on $\Delta^{n-1} \times \Delta^{r-1}$ with `1 ≤ n` and
`1 ≤ r` has a connected bipartite graph. -/
theorem connected_bipartiteGraph_of_isMaximalLowerFace {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {ω : Matrix (Fin n) (Fin r) ℝ} {F : Finset (Fin n × Fin r)}
    (hF : IsMaximalLowerFace ω F) : (bipartiteGraph F).Connected := by
  classical
  have : Nonempty (Fin n ⊕ Fin r) := ⟨Sum.inl ⟨0, hn⟩⟩
  refine ⟨fun u v ↦ ?_⟩; by_contra hnot
  obtain ⟨y, x, hle, hFeq⟩ := (isLowerFace_iff_exists_potentials ω F).mp hF.1
  let G := bipartiteGraph F
  let A := Finset.univ.filter fun i : Fin n ↦ G.Reachable u (Sum.inl i)
  let B := Finset.univ.filter fun j : Fin r ↦ G.Reachable u (Sum.inr j)
  have hcut_in : ∀ {i : Fin n} {j : Fin r}, (i, j) ∈ F → (i ∈ A ↔ j ∈ B) := fun {i j} hij ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hadj : G.Adj (Sum.inl i) (Sum.inr j) := hij
    exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
  let C₁ := Finset.univ.filter fun p : Fin n × Fin r ↦ p.1 ∈ A ∧ p.2 ∉ B
  let C₂ := Finset.univ.filter fun p : Fin n × Fin r ↦ p.1 ∉ A ∧ p.2 ∈ B
  have hex : C₁.Nonempty ∨ C₂.Nonempty := by
    cases hu : u with
    | inl i₀ =>
      have hi₀ : i₀ ∈ A := by simp [A, hu]
      cases hv : v with
      | inl i₁ =>
        have hi₁ : i₁ ∉ A := by simpa [A, hv] using hnot
        by_cases hj₀ : (⟨0, hr⟩ : Fin r) ∈ B
        · exact Or.inr ⟨(i₁, ⟨0, hr⟩), by simp [C₂, hi₁, hj₀]⟩
        · exact Or.inl ⟨(i₀, ⟨0, hr⟩), by simp [C₁, hi₀, hj₀]⟩
      | inr j₁ =>
        have hj₁ : j₁ ∉ B := by simpa [B, hv] using hnot
        exact Or.inl ⟨(i₀, j₁), by simp [C₁, hi₀, hj₁]⟩
    | inr j₀ =>
      have hj₀ : j₀ ∈ B := by simp [B, hu]
      cases hv : v with
      | inl i₁ =>
        have hi₁ : i₁ ∉ A := by simpa [A, hv] using hnot
        exact Or.inr ⟨(i₁, j₀), by simp [C₂, hi₁, hj₀]⟩
      | inr j₁ =>
        have hj₁ : j₁ ∉ B := by simpa [B, hv] using hnot
        by_cases hi₀ : (⟨0, hn⟩ : Fin n) ∈ A
        · exact Or.inl ⟨(⟨0, hn⟩, j₁), by simp [C₁, hi₀, hj₁]⟩
        · exact Or.inr ⟨(⟨0, hn⟩, j₀), by simp [C₂, hi₀, hj₀]⟩
  rcases hex with hne | hne
  · exact cut_shift_contradiction hF y x hle hFeq A B hcut_in 1 C₁
      (fun p hp ↦ by obtain ⟨hA, hB⟩ := (Finset.mem_filter.mp hp).2; simp [hA, hB])
      (fun p hp ↦ by
        rw [Finset.mem_filter] at hp; by_cases hA : p.1 ∈ A <;> by_cases hB : p.2 ∈ B <;> simp_all)
      hne
  · exact cut_shift_contradiction hF y x hle hFeq A B hcut_in (-1) C₂
      (fun p hp ↦ by obtain ⟨hA, hB⟩ := (Finset.mem_filter.mp hp).2; simp [hA, hB])
      (fun p hp ↦ by
        rw [Finset.mem_filter] at hp; by_cases hA : p.1 ∈ A <;> by_cases hB : p.2 ∈ B <;> simp_all)
      hne

/-- Every maximal lower face of a regular triangulation lifting is a spanning tree of $K_{n,r}$. -/
theorem isTree_of_mem_regularTriangulationOf {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {ω : Matrix (Fin n) (Fin r) ℝ} (hreg : IsRegularTriangulationLifting ω)
    {F : Finset (Fin n × Fin r)} (hF : F ∈ regularTriangulationOf ω) :
    (bipartiteGraph F).IsTree :=
  have hmax := mem_regularTriangulationOf.mp hF
  ⟨connected_bipartiteGraph_of_isMaximalLowerFace hn hr hmax,
    (affineIndependent_simplexProdVertex_iff_acyclic F).mp (hreg F hmax.1)⟩

/-- Every maximal lower face of a regular triangulation lifting of
$\Delta^{n-1} \times \Delta^{r-1}$ has cardinality `n + r - 1`. -/
theorem card_eq_of_mem_regularTriangulationOf {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {ω : Matrix (Fin n) (Fin r) ℝ} (hreg : IsRegularTriangulationLifting ω)
    {F : Finset (Fin n × Fin r)} (hF : F ∈ regularTriangulationOf ω) :
    F.card = n + r - 1 := by
  classical
  have hcard := (isTree_of_mem_regularTriangulationOf hn hr hreg hF).card_edgeFinset
  rw [card_edgeFinset_bipartiteGraph, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- Any lower face of a regular triangulation lifting whose bipartite graph is a spanning tree is
maximal. -/
theorem isMaximalLowerFace_of_isTree {n r : ℕ} (hn : 1 ≤ n) {ω : Matrix (Fin n) (Fin r) ℝ}
    (hreg : IsRegularTriangulationLifting ω) {F : Finset (Fin n × Fin r)}
    (hlf : IsLowerFace ω F) (htree : (bipartiteGraph F).IsTree) : IsMaximalLowerFace ω F := by
  classical
  refine ⟨hlf, fun F' hF'lf hFF' ↦ ?_⟩
  have : Nonempty (Fin n ⊕ Fin r) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hle := ((affineIndependent_simplexProdVertex_iff_acyclic F').mp
    (hreg F' hF'lf)).ncard_edgeSet_add_one_le_card
  have hcardF := htree.card_edgeFinset
  rw [card_edgeFinset_bipartiteGraph, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hcardF
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_bipartiteGraph,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
  exact (Finset.eq_of_subset_of_card_le hFF' (by omega)).symm

private lemma mem_convexHull_image_of_sum {n r : ℕ} {F : Finset (Fin n × Fin r)}
    {x : (Fin n → ℝ) × (Fin r → ℝ)} {w : Fin n × Fin r → ℝ}
    (hw0 : ∀ p ∈ F, 0 ≤ w p) (hw1 : ∑ p ∈ F, w p = 1)
    (hx : ∑ p ∈ F, w p • simplexProdVertex n r p = x) :
    x ∈ convexHull ℝ (simplexProdVertex n r '' (F : Set (Fin n × Fin r))) := by
  rw [show simplexProdVertex n r '' (F : Set (Fin n × Fin r)) =
    Set.range (fun p : F ↦ simplexProdVertex n r p.1) by ext y; simp,
    convexHull_range_eq_exists_affineCombination]
  have hw_coe : ∑ p : F, w p.1 = 1 := (Finset.sum_coe_sort F w).trans hw1
  refine ⟨Finset.univ, fun p ↦ w p.1, fun p _ ↦ hw0 p.1 p.2, hw_coe, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_coe,
    Finset.sum_coe_sort F (fun p ↦ w p • simplexProdVertex n r p), hx]

/-- Every point in the convex hull of the simplex-product vertices indexed by `F` is a nonnegative
convex combination supported on `F`. -/
theorem exists_convex_weights_of_mem_convexHull {n r : ℕ} {F : Finset (Fin n × Fin r)}
    {x : (Fin n → ℝ) × (Fin r → ℝ)}
    (hxF : x ∈ convexHull ℝ (simplexProdVertex n r '' (F : Set (Fin n × Fin r)))) :
    ∃ w : Fin n × Fin r → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ p, p ∉ F → w p = 0) ∧
      ∑ p ∈ F, w p = 1 ∧ ∑ p ∈ F, w p • simplexProdVertex n r p = x := by
  classical
  rw [show simplexProdVertex n r '' (F : Set (Fin n × Fin r)) =
    Set.range (fun p : F ↦ simplexProdVertex n r p.1) by ext y; simp,
    convexHull_range_eq_exists_affineCombination] at hxF
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hxF
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
  let wf p := if h : p ∈ F then (if ⟨p, h⟩ ∈ s then w ⟨p, h⟩ else 0) else 0
  refine ⟨wf, fun p ↦ by
    dsimp [wf]; split_ifs with h1 h2
    · exact hw0 _ h2
    · exact le_rfl
    · exact le_rfl,
    fun p hp ↦ by simp [wf, hp], ?_, ?_⟩
  · rw [← Finset.sum_coe_sort F,
      ← Finset.sum_subset (Finset.subset_univ s) (fun p _ hp ↦ by simp [wf, p.2, hp])]
    exact (Finset.sum_congr rfl fun p hp ↦ by simp [wf, p.2, hp]).trans hw1
  · rw [← Finset.sum_coe_sort F, ← hcomb,
      ← Finset.sum_subset (Finset.subset_univ s) (fun p _ hp ↦ by simp [wf, p.2, hp])]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [wf, p.2, hp]

private lemma hahn_banach_approx_potentials {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ)
    {x : (Fin n → ℝ) × (Fin r → ℝ)}
    (hx : x ∈ convexHull ℝ (Set.range (simplexProdVertex n r))) {t₀ : ℝ}
    (ht₀_Q : (x, t₀) ∈ convexHull ℝ (Set.range fun p : Fin n × Fin r ↦
      (simplexProdVertex n r p, ω p.1 p.2)))
    (ht₀_min : ∀ t, (x, t) ∈ convexHull ℝ (Set.range fun p : Fin n × Fin r ↦
      (simplexProdVertex n r p, ω p.1 p.2)) → t₀ ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ (y : Fin n → ℝ) (x' : Fin r → ℝ),
      (∀ i j, y i + x' j ≤ ω i j) ∧ t₀ - ε < potentialAffineMap y x' x := by
  let lifted p := (simplexProdVertex n r p, ω p.1 p.2)
  let R := { z : ((Fin n → ℝ) × (Fin r → ℝ)) × ℝ |
    ∃ q ∈ convexHull ℝ (Set.range lifted), q.1 = z.1 ∧ q.2 ≤ z.2 }
  have hR_conv : Convex ℝ R := fun z₁ ⟨q₁, hq₁, h1, _⟩ z₂ ⟨q₂, hq₂, h2, _⟩ a b ha hb hab ↦
    ⟨a • q₁ + b • q₂, convex_convexHull ℝ _ hq₁ hq₂ ha hb hab,
      show a • q₁.1 + b • q₂.1 = a • z₁.1 + b • z₂.1 by rw [h1, h2],
      show a * q₁.2 + b * q₂.2 ≤ a * z₁.2 + b * z₂.2 by nlinarith⟩
  have hR_closed : IsClosed R := by
    rw [← isSeqClosed_iff_isClosed]; intro seq z hseq hlim; choose q hqQ hq1 hq2 using hseq
    obtain ⟨q₀, hq₀Q, φ, hφ, hqlim⟩ :=
      ((Set.finite_range lifted).isCompact_convexHull ℝ).tendsto_subseq hqQ
    exact ⟨q₀, hq₀Q, tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hqlim)
      ((continuous_fst.continuousAt.tendsto.comp (hlim.comp hφ.tendsto_atTop)).congr
        fun k ↦ (hq1 (φ k)).symm),
      le_of_tendsto_of_tendsto (continuous_snd.continuousAt.tendsto.comp hqlim)
        (continuous_snd.continuousAt.tendsto.comp (hlim.comp hφ.tendsto_atTop))
        (Filter.Eventually.of_forall fun k ↦ hq2 (φ k))⟩
  have hnot : (x, t₀ - ε) ∉ R := fun ⟨⟨q1, q2⟩, hqQ, hq1, hq2⟩ ↦ by
    dsimp only at hq1 hq2; linarith [ht₀_min q2 (hq1 ▸ hqQ)]
  obtain ⟨f, u, hfx, hfu⟩ := geometric_hahn_banach_point_closed hR_conv hR_closed hnot
  have hray : 0 < f (0, 1) := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · let s := (|u - f (x, t₀)| + 1) / (-f (0, 1))
      have hs0 : 0 ≤ s := div_nonneg (by positivity) (by linarith)
      have h := hfu (x, t₀ + s) ⟨(x, t₀), ht₀_Q, rfl, by dsimp; linarith⟩
      rw [show (x, t₀ + s) = (x, t₀) + s • (0, (1 : ℝ)) by ext <;> simp, map_add, map_smul,
        smul_eq_mul] at h
      have : s * f (0, 1) = -(|u - f (x, t₀)| + 1) := by dsimp [s]; field_simp [ne_of_lt hlt]
      linarith [neg_abs_le (u - f (x, t₀))]
    · rw [show (x, t₀ - ε) = (x, t₀) + (-ε) • (0, (1 : ℝ)) by ext <;> simp [sub_eq_add_neg],
        map_add, map_smul, smul_eq_mul, heq, mul_zero, add_zero] at hfx
      linarith [hfu (x, t₀) ⟨(x, t₀), ht₀_Q, rfl, le_rfl⟩]
  let α := (f (0, 1))⁻¹; have hα : 0 < α := inv_pos.mpr hray
  let y i := -(α * f ((Pi.single i 1, 0), 0)) + α * u
  let x' j := -(α * f ((0, Pi.single j 1), 0))
  have hdec v t : α * f (v, t) = t + α * f (v, 0) := by
    rw [show (v, t) = (v, 0) + t • (0, (1 : ℝ)) by ext <;> simp, map_add, map_smul, smul_eq_mul]
    dsimp [α]; field_simp [ne_of_gt hray]; ring
  have hev p : y p.1 + x' p.2 = -(α * f (simplexProdVertex n r p, 0)) + α * u := by
    rw [show (simplexProdVertex n r p, (0 : ℝ)) =
      ((Pi.single p.1 1, 0), 0) + ((0, Pi.single p.2 1), 0) by ext <;> simp [simplexProdVertex],
      map_add]; dsimp [y, x']; ring
  have hev_x : potentialAffineMap y x' x = -(α * f (x, 0)) + α * u := by
    rw [convexHull_range_eq_exists_affineCombination] at hx; obtain ⟨s, w, _, hw1, rfl⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
      affineMap_apply_linear_combination _ s (simplexProdVertex n r) w hw1]
    have hfsum : f (∑ p ∈ s, w p • simplexProdVertex n r p, 0) =
        ∑ p ∈ s, w p * f (simplexProdVertex n r p, 0) := by
      rw [show (∑ p ∈ s, w p • simplexProdVertex n r p, (0 : ℝ)) =
        ∑ p ∈ s, w p • (simplexProdVertex n r p, (0 : ℝ)) from
          Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; simp), map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hfsum]; simp only [potentialAffineMap_simplexProdVertex, hev, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]; congr 2; exact Finset.sum_congr rfl fun p _ ↦ by ring
  exact ⟨y, x',
    fun i j ↦ by
      have h1 := mul_lt_mul_of_pos_left
        (hfu _ ⟨lifted (i, j), subset_convexHull ℝ _ ⟨(i, j), rfl⟩, rfl, le_rfl⟩) hα
      rw [hdec] at h1; rw [hev (i, j)]; linarith,
    by have h1 := mul_lt_mul_of_pos_left hfx hα; rw [hdec] at h1; rw [hev_x]; linarith⟩

/-- Every point in $\Delta^{n-1} \times \Delta^{r-1}$ lies in the convex hull of some maximal lower
face of `ω`. -/
theorem mem_convexHull_union_regularTriangulationOf {n r : ℕ} (ω : Matrix (Fin n) (Fin r) ℝ)
    {x : (Fin n → ℝ) × (Fin r → ℝ)}
    (hx : x ∈ convexHull ℝ (Set.range (simplexProdVertex n r))) :
    ∃ F ∈ regularTriangulationOf ω,
      x ∈ convexHull ℝ (simplexProdVertex n r '' (F : Set (Fin n × Fin r))) := by
  classical
  let lifted (p : Fin n × Fin r) := (simplexProdVertex n r p, ω p.1 p.2)
  let Q := convexHull ℝ (Set.range lifted)
  have hQ_comp : IsCompact Q := (Set.finite_range lifted).isCompact_convexHull ℝ
  have hPx_ne : { t : ℝ | (x, t) ∈ Q }.Nonempty := by
    have hx' := hx; rw [convexHull_range_eq_exists_affineCombination] at hx'
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hx'
    refine ⟨∑ p ∈ s, w p * ω p.1 p.2, ?_⟩
    change (s.affineCombination ℝ (simplexProdVertex n r) w, ∑ p ∈ s, w p * ω p.1 p.2) ∈ Q
    dsimp only [Q]; rw [convexHull_range_eq_exists_affineCombination]; refine ⟨s, w, hw0, hw1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
      Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := ((hQ_comp.image continuous_snd).of_isClosed_subset
    (hQ_comp.isClosed.preimage (continuous_const.prodMk continuous_id))
    fun t ht ↦ ⟨(x, t), ht, rfl⟩).exists_isMinOn hPx_ne continuousOn_id
  have hQ := ht₀_mem; change (x, t₀) ∈ Q at hQ
  dsimp only [Q] at hQ; rw [convexHull_range_eq_exists_affineCombination] at hQ
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hQ
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
  have hx_eq : ∑ p ∈ s, w p • simplexProdVertex n r p = x := by
    have h1 := congrArg Prod.fst hcomb; rw [Prod.fst_sum] at h1; exact h1
  have ht_eq : ∑ p ∈ s, w p * ω p.1 p.2 = t₀ := by
    have h2 := congrArg Prod.snd hcomb; rw [Prod.snd_sum] at h2; exact h2
  obtain ⟨⟨i₀, j₀⟩, _⟩ : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hw1; norm_num at hw1
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin r, |ω i j|
  have hω_le i j : |ω i j| ≤ M := by
    have h1 := Finset.single_le_sum (f := fun j' ↦ |ω i j'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin r, |ω i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i); linarith
  have hM0 : 0 ≤ M := by linarith [abs_nonneg (ω i₀ j₀), hω_le i₀ j₀]
  have hx1 i : 0 ≤ x.1 i := by
    rw [← hx_eq, Prod.fst_sum]; simp only [Finset.sum_apply, Prod.smul_fst, Pi.smul_apply,
      simplexProdVertex_fst, smul_eq_mul]
    exact Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw0 p hp) (by by_cases h : p.1 = i <;> simp [h])
  have hx2 j : 0 ≤ x.2 j := by
    rw [← hx_eq, Prod.snd_sum]; simp only [Finset.sum_apply, Prod.smul_snd, Pi.smul_apply,
      simplexProdVertex_snd, smul_eq_mul]
    exact Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw0 p hp) (by by_cases h : p.2 = j <;> simp [h])
  have hx1s : ∑ i, x.1 i = 1 := by
    rw [← hx_eq, Prod.fst_sum]; simp only [Finset.sum_apply, Prod.smul_fst, Pi.smul_apply,
      simplexProdVertex_fst, smul_eq_mul]; rw [Finset.sum_comm]; simpa [Pi.single_apply] using hw1
  have hx2s : ∑ j, x.2 j = 1 := by
    rw [← hx_eq, Prod.snd_sum]; simp only [Finset.sum_apply, Prod.smul_snd, Pi.smul_apply,
      simplexProdVertex_snd, smul_eq_mul]; rw [Finset.sum_comm]; simpa [Pi.single_apply] using hw1
  let B := (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-(3 * M)) (3 * M)) ×ˢ
    (Set.univ.pi fun _ : Fin r ↦ Set.Icc (-(3 * M)) (3 * M))
  have hseq : ∀ m : ℕ, ∃ p ∈ B, (∀ i j, p.1 i + p.2 j ≤ ω i j) ∧
      t₀ - ((m : ℝ) + 1)⁻¹ < potentialAffineMap p.1 p.2 x := fun m ↦ by
    obtain ⟨y, x', hle, hgt⟩ := hahn_banach_approx_potentials ω hx ht₀_mem
      (fun t ht ↦ ht₀_min ht) ((m : ℝ) + 1)⁻¹ (by positivity)
    let y₁ i := max (y i) (Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ fun j ↦ ω i j - x' j)
    have hle1 i j : y₁ i + x' j ≤ ω i j := add_le_of_le_sub_right (max_le
      (le_sub_right_of_add_le (hle i j))
      (Finset.inf'_le (f := fun j' ↦ ω i j' - x' j') (Finset.mem_univ j)))
    let x₂ j := max (x' j) (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ ω i j - y₁ i)
    have hle2 i j : y₁ i + x₂ j ≤ ω i j := by
      have : x₂ j ≤ ω i j - y₁ i := max_le (le_sub_left_of_add_le (hle1 i j))
        (Finset.inf'_le (f := fun i' ↦ ω i' j - y₁ i') (Finset.mem_univ i)); linarith
    let y₃ i := max (y₁ i) (Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ fun j ↦ ω i j - x₂ j)
    have hle3 i j : y₃ i + x₂ j ≤ ω i j := add_le_of_le_sub_right (max_le
      (le_sub_right_of_add_le (hle2 i j))
      (Finset.inf'_le (f := fun j' ↦ ω i j' - x₂ j') (Finset.mem_univ j)))
    let y₄ i := y₃ i + x₂ j₀; let x₄ j := x₂ j - x₂ j₀
    have hle4 i j : y₄ i + x₄ j ≤ ω i j := by dsimp [y₄, x₄]; linarith [hle3 i j]
    have htx j : ∃ i, y₄ i + x₄ j = ω i j := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ ω i j - y₁ i
      have : ω i j - y₁ i ≤ x₂ j := hi ▸ le_max_right _ _
      have : y₁ i ≤ y₃ i := le_max_left _ _
      exact ⟨i, by dsimp [y₄, x₄]; linarith [hle3 i j]⟩
    have hty i : ∃ j, y₄ i + x₄ j = ω i j := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨j₀, Finset.mem_univ j₀⟩ fun j ↦ ω i j - x₂ j
      have : ω i j - x₂ j ≤ y₃ i := hj ▸ le_max_right _ _
      exact ⟨j, by dsimp [y₄, x₄]; linarith [hle3 i j]⟩
    have hy4_u i : y₄ i ≤ M := by
      have := hle4 i j₀; have : x₄ j₀ = 0 := sub_self _; linarith [(abs_le.mp (hω_le i j₀)).2]
    obtain ⟨i₁, hi₁⟩ := htx j₀
    have hx4_u j : x₄ j ≤ 2 * M := by
      have := hle4 i₁ j; have : x₄ j₀ = 0 := sub_self _
      linarith [(abs_le.mp (hω_le i₁ j)).2, (abs_le.mp (hω_le i₁ j₀)).1]
    refine ⟨(y₄, x₄), ⟨fun i _ ↦ ⟨by
        obtain ⟨j, hj⟩ := hty i; linarith [hx4_u j, (abs_le.mp (hω_le i j)).1],
        by linarith [hy4_u i]⟩, fun j _ ↦ ⟨by
        obtain ⟨i, hi⟩ := htx j; linarith [hy4_u i, (abs_le.mp (hω_le i j)).1],
        by linarith [hx4_u j]⟩⟩, hle4, lt_of_lt_of_le hgt ?_⟩
    have hsh : potentialAffineMap y₄ x₄ x = potentialAffineMap y₃ x₂ x := by
      dsimp [potentialAffineMap, y₄, x₄]
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hx1s, hx2s]; ring
    rw [hsh]; dsimp [potentialAffineMap]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (hx1 i))
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hx2 j))
  choose seq hseqB hseqLe hseqGt using hseq
  obtain ⟨p, _, φ, hφ, hlim⟩ := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).tendsto_subseq hseqB
  have hple i j : p.1 i + p.2 j ≤ ω i j :=
    le_of_tendsto ((((continuous_apply i).comp continuous_fst).add
      ((continuous_apply j).comp continuous_snd)).continuousAt.tendsto.comp hlim)
      (Filter.Eventually.of_forall fun m ↦ hseqLe (φ m) i j)
  let L := potentialAffineMap p.1 p.2
  have hLle q : L (simplexProdVertex n r q) ≤ ω q.1 q.2 := by
    rw [potentialAffineMap_simplexProdVertex]; exact hple q.1 q.2
  have hLx_ge : t₀ ≤ L x := by
    have h0 : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hinv : Filter.Tendsto (fun m : ℕ ↦ t₀ - ((φ m : ℝ) + 1)⁻¹) Filter.atTop (nhds t₀) := by
      simpa only [Function.comp_def, sub_zero] using
        tendsto_const_nhds.sub (h0.comp hφ.tendsto_atTop)
    have hcont : Continuous (fun q : (Fin n → ℝ) × (Fin r → ℝ) ↦ potentialAffineMap q.1 q.2 x) := by
      dsimp [potentialAffineMap]
      exact (continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).mul continuous_const).add
        (continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j).comp continuous_snd).mul continuous_const)
    exact le_of_tendsto_of_tendsto hinv (hcont.continuousAt.tendsto.comp hlim)
      (Filter.Eventually.of_forall fun m ↦ le_of_lt (hseqGt (φ m)))
  have hLsum : ∑ q ∈ s, w q * L (simplexProdVertex n r q) = L x := by
    rw [← hx_eq, affineMap_apply_linear_combination L s (simplexProdVertex n r) w hw1]
  have hdiff_zero : ∑ q ∈ s, w q * (ω q.1 q.2 - L (simplexProdVertex n r q)) = 0 :=
    le_antisymm (by simp only [mul_sub, Finset.sum_sub_distrib, ht_eq, hLsum]; linarith)
      (Finset.sum_nonneg fun q hq ↦ mul_nonneg (hw0 q hq) (sub_nonneg.mpr (hLle q)))
  let F₀ := Finset.univ.filter fun q ↦ L (simplexProdVertex n r q) = ω q.1 q.2
  have hzero : ∀ q ∈ s, q ∉ F₀ → w q = 0 := fun q hq hqnot ↦ by
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
      mul_nonneg (hw0 u hu) (sub_nonneg.mpr (hLle u))).mp hdiff_zero q hq) with hwp | hd
    · exact hwp
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q, by linarith⟩) hqnot
  let w' q := if q ∈ s then w q else 0
  have hsub : ∀ {V : Type} [AddCommGroup V] (f : Fin n × Fin r → ℝ → V),
      (∀ q, f q 0 = 0) → ∑ q ∈ F₀, f q (w' q) = ∑ q ∈ s, f q (w q) := fun f hf0 ↦ by
    have h1 : ∑ q ∈ s ∩ F₀, f q (w q) = ∑ q ∈ s, f q (w q) :=
      Finset.sum_subset Finset.inter_subset_left fun q hq hn ↦ by
        rw [hzero q hq fun hqF ↦ hn (Finset.mem_inter.mpr ⟨hq, hqF⟩), hf0]
    have h2 : ∑ q ∈ s ∩ F₀, f q (w' q) = ∑ q ∈ F₀, f q (w' q) :=
      Finset.sum_subset Finset.inter_subset_right fun q hq hn ↦ by
        dsimp only [w']; rw [ite_eq_right fun hqs ↦ hn (Finset.mem_inter.mpr ⟨hqs, hq⟩), hf0]
    rw [← h2, ← h1]
    exact Finset.sum_congr rfl fun q hq ↦ by simp [w', (Finset.mem_inter.mp hq).1]
  obtain ⟨F, hF₀F, hFmax⟩ := exists_isMaximalLowerFace_superset ⟨L, hLle, rfl⟩
  exact ⟨F, mem_regularTriangulationOf.mpr hFmax,
    convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hF₀F))
      (mem_convexHull_image_of_sum (w := w')
        (fun q _ ↦ by dsimp only [w']; split_ifs with hq <;> [exact hw0 q hq; exact le_rfl])
        (by rw [hsub (fun _ t ↦ t) (fun _ ↦ rfl), hw1])
        (by rw [hsub (fun q t ↦ t • simplexProdVertex n r q) (fun _ ↦ zero_smul _ _), hx_eq]))⟩

/-- Two lower faces of `ω` intersect properly: any point in the intersection of their convex hulls
lies in the convex hull of their common vertices. -/
theorem inter_convexHull_lowerFace {n r : ℕ} {ω : Matrix (Fin n) (Fin r) ℝ}
    {F₁ F₂ : Finset (Fin n × Fin r)} (hF₁ : IsLowerFace ω F₁) (hF₂ : IsLowerFace ω F₂)
    {x : (Fin n → ℝ) × (Fin r → ℝ)}
    (hx₁ : x ∈ convexHull ℝ (simplexProdVertex n r '' (F₁ : Set (Fin n × Fin r))))
    (hx₂ : x ∈ convexHull ℝ (simplexProdVertex n r '' (F₂ : Set (Fin n × Fin r)))) :
    x ∈ convexHull ℝ (simplexProdVertex n r '' ((F₁ ∩ F₂ : Finset (Fin n × Fin r)) : Set _)) := by
  classical
  obtain ⟨L₁, hL₁le, hF₁eq⟩ := hF₁; obtain ⟨L₂, hL₂le, hF₂eq⟩ := hF₂
  obtain ⟨w₁, hw₁0, _, hw₁1, hx₁eq⟩ := exists_convex_weights_of_mem_convexHull hx₁
  obtain ⟨w₂, hw₂0, _, hw₂1, hx₂eq⟩ := exists_convex_weights_of_mem_convexHull hx₂
  have hev (L : ((Fin n → ℝ) × (Fin r → ℝ)) →ᵃ[ℝ] ℝ) (F : Finset (Fin n × Fin r))
      (w : Fin n × Fin r → ℝ) (hw1 : ∑ p ∈ F, w p = 1)
      (hxeq : ∑ p ∈ F, w p • simplexProdVertex n r p = x) :
      L x = ∑ p ∈ F, w p * L (simplexProdVertex n r p) := by
    rw [← hxeq, affineMap_apply_linear_combination L F (simplexProdVertex n r) w hw1]
  have hL₁ : L₁ x = ∑ p ∈ F₁, w₁ p * ω p.1 p.2 := by
    rw [hev L₁ F₁ w₁ hw₁1 hx₁eq]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hF₁eq] at hp; rw [(Finset.mem_filter.mp hp).2]
  have hL₂ : L₂ x = ∑ p ∈ F₂, w₂ p * ω p.1 p.2 := by
    rw [hev L₂ F₂ w₂ hw₂1 hx₂eq]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hF₂eq] at hp; rw [(Finset.mem_filter.mp hp).2]
  have hLeq : L₁ x = L₂ x := le_antisymm
    (by rw [hev L₁ F₂ w₂ hw₂1 hx₂eq, hL₂]
        exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hL₁le p) (hw₂0 p))
    (by rw [hev L₂ F₁ w₁ hw₁1 hx₁eq, hL₁]
        exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hL₂le p) (hw₁0 p))
  have hdiff : ∑ p ∈ F₁, w₁ p * (ω p.1 p.2 - L₂ (simplexProdVertex n r p)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← hL₁, ← hev L₂ F₁ w₁ hw₁1 hx₁eq, hLeq, sub_self]
  have hzero : ∀ p ∈ F₁, p ∉ F₂ → w₁ p = 0 := fun p hp hp2 ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
      mul_nonneg (hw₁0 q) (sub_nonneg.mpr (hL₂le q))).mp hdiff p hp
    rcases mul_eq_zero.mp h0 with hwp | hd
    · exact hwp
    · rw [hF₂eq] at hp2; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by linarith⟩) hp2
  exact mem_convexHull_image_of_sum (fun p _ ↦ hw₁0 p)
    (by rw [← hw₁1]; exact Finset.sum_subset Finset.inter_subset_left fun p hp hn ↦
      hzero p hp fun hp2 ↦ hn (Finset.mem_inter.mpr ⟨hp, hp2⟩))
    (by rw [← hx₁eq]
        exact Finset.sum_subset Finset.inter_subset_left fun p hp hn ↦ by
          rw [hzero p hp fun hp2 ↦ hn (Finset.mem_inter.mpr ⟨hp, hp2⟩), zero_smul])

/-- Two maximal simplices of a regular triangulation meet along their common face. -/
theorem inter_convexHull_regularTriangulationOf {n r : ℕ} {ω : Matrix (Fin n) (Fin r) ℝ}
    {F₁ F₂ : Finset (Fin n × Fin r)}
    (hF₁ : F₁ ∈ regularTriangulationOf ω) (hF₂ : F₂ ∈ regularTriangulationOf ω)
    {x : (Fin n → ℝ) × (Fin r → ℝ)}
    (hx₁ : x ∈ convexHull ℝ (simplexProdVertex n r '' (F₁ : Set (Fin n × Fin r))))
    (hx₂ : x ∈ convexHull ℝ (simplexProdVertex n r '' (F₂ : Set (Fin n × Fin r)))) :
    x ∈ convexHull ℝ (simplexProdVertex n r '' ((F₁ ∩ F₂ : Finset (Fin n × Fin r)) : Set _)) :=
  inter_convexHull_lowerFace (mem_regularTriangulationOf.mp hF₁).1
    (mem_regularTriangulationOf.mp hF₂).1 hx₁ hx₂

/-! ### Tree Potentials and Generic Perturbation -/

/-- Alternating sum of matrix weights along a walk in `bipartiteGraph F`. -/
def walkAltSum {n r : ℕ} {F : Finset (Fin n × Fin r)} (ω : Matrix (Fin n) (Fin r) ℝ) :
    ∀ {u v : Fin n ⊕ Fin r}, (bipartiteGraph F).Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ rest =>
    (match u, v with
     | Sum.inl i, Sum.inr j => ω i j
     | Sum.inr j, Sum.inl i => ω i j
     | _, _ => 0) - walkAltSum ω rest

@[simp] theorem walkAltSum_nil {n r : ℕ} {F : Finset (Fin n × Fin r)}
    (ω : Matrix (Fin n) (Fin r) ℝ) (u : Fin n ⊕ Fin r) :
    walkAltSum ω (SimpleGraph.Walk.nil (G := bipartiteGraph F) (u := u)) = 0 := by rfl

@[simp] theorem walkAltSum_cons_inl_inr {n r : ℕ} {F : Finset (Fin n × Fin r)}
    (ω : Matrix (Fin n) (Fin r) ℝ) {i : Fin n} {j : Fin r} {w : Fin n ⊕ Fin r}
    (h : (bipartiteGraph F).Adj (Sum.inl i) (Sum.inr j))
    (rest : (bipartiteGraph F).Walk (Sum.inr j) w) :
    walkAltSum ω (SimpleGraph.Walk.cons h rest) = ω i j - walkAltSum ω rest := by rfl

@[simp] theorem walkAltSum_cons_inr_inl {n r : ℕ} {F : Finset (Fin n × Fin r)}
    (ω : Matrix (Fin n) (Fin r) ℝ) {j : Fin r} {i : Fin n} {w : Fin n ⊕ Fin r}
    (h : (bipartiteGraph F).Adj (Sum.inr j) (Sum.inl i))
    (rest : (bipartiteGraph F).Walk (Sum.inl i) w) :
    walkAltSum ω (SimpleGraph.Walk.cons h rest) = ω i j - walkAltSum ω rest := by rfl

/-- Evaluation of `walkAltSum` against dual vertex potentials `(y, x)` agreeing with `ω` on `F`. -/
theorem walkAltSum_eq_potentials {n r : ℕ} {F : Finset (Fin n × Fin r)}
    (ω : Matrix (Fin n) (Fin r) ℝ) {u v : Fin n ⊕ Fin r}
    (p : (bipartiteGraph F).Walk u v) (y : Fin n → ℝ) (x : Fin r → ℝ)
    (heq : ∀ q ∈ F, y q.1 + x q.2 = ω q.1 q.2) :
    match u, v with
    | Sum.inl i, Sum.inl i' => walkAltSum ω p = y i - y i'
    | Sum.inl i, Sum.inr j => walkAltSum ω p = y i + x j
    | Sum.inr j, Sum.inl i => walkAltSum ω p = x j + y i
    | Sum.inr j, Sum.inr j' => walkAltSum ω p = x j - x j' := by
  induction p with
  | @nil w => cases w <;> exact (sub_self _).symm
  | @cons a b c hab _ ih =>
    cases a with
    | inl i => cases b with
      | inl _ => exact False.elim hab
      | inr j => have := heq (i, j) hab; cases c <;> simp only [walkAltSum] <;> linarith [ih]
    | inr j => cases b with
      | inl i => have := heq (i, j) hab; cases c <;> simp only [walkAltSum] <;> linarith [ih]
      | inr _ => exact False.elim hab

private lemma walkAltSum_continuous {n r : ℕ} {F : Finset (Fin n × Fin r)}
    {u v : Fin n ⊕ Fin r} (p : (bipartiteGraph F).Walk u v) :
    Continuous (fun w : Fin n × Fin r → ℝ ↦ walkAltSum (Matrix.of fun i j ↦ w (i, j)) p) := by
  induction p with
  | nil => exact continuous_const
  | @cons a b _ _ _ ih =>
    cases a <;> cases b <;>
      first | exact (continuous_apply (_, _)).sub ih | exact continuous_const.sub ih

/-- Canonical dual potentials `(y, x)` determined by a spanning tree `F` of `K_{n,r}`.
-/
noncomputable def treePotentials {n r : ℕ} (hr : 1 ≤ r)
    {F : Finset (Fin n × Fin r)} (htree : (bipartiteGraph F).IsTree)
    (ω : Matrix (Fin n) (Fin r) ℝ) : (Fin n → ℝ) × (Fin r → ℝ) :=
  (fun i ↦ walkAltSum ω (Classical.choose (htree.existsUnique_path (Sum.inl i) (Sum.inr ⟨0, hr⟩))),
   fun j ↦ walkAltSum ω (Classical.choose (htree.existsUnique_path (Sum.inr j) (Sum.inr ⟨0, hr⟩))))

/-- The spanning-tree potentials satisfy `x 0 = 0` and `y i + x j = ω i j` on every edge
`(i, j) ∈ F`. -/
theorem treePotentials_eq_on_edges {n r : ℕ} (hr : 1 ≤ r)
    {F : Finset (Fin n × Fin r)} (htree : (bipartiteGraph F).IsTree)
    (ω : Matrix (Fin n) (Fin r) ℝ) :
    (treePotentials hr htree ω).2 ⟨0, hr⟩ = 0 ∧
      ∀ p ∈ F, (treePotentials hr htree ω).1 p.1 +
        (treePotentials hr htree ω).2 p.2 = ω p.1 p.2 := by
  let G := bipartiteGraph F; let j₀ : Fin r := ⟨0, hr⟩
  let pathTo v : { p : G.Walk v (Sum.inr j₀) // p.IsPath } :=
    ⟨Classical.choose (htree.existsUnique_path v (Sum.inr j₀)),
      (Classical.choose_spec (htree.existsUnique_path v (Sum.inr j₀))).1⟩
  refine ⟨?_, fun ⟨i, j⟩ hij ↦ ?_⟩
  · have hnil : (pathTo (Sum.inr j₀)).1 = SimpleGraph.Walk.nil :=
      (htree.existsUnique_path _ _).unique (pathTo (Sum.inr j₀)).2 SimpleGraph.Walk.IsPath.nil
    change walkAltSum ω (pathTo (Sum.inr j₀)).1 = 0; rw [hnil]; rfl
  · have hadj : G.Adj (Sum.inl i) (Sum.inr j) := hij
    let pi := pathTo (Sum.inl i); let pj := pathTo (Sum.inr j)
    change walkAltSum ω pi.1 + walkAltSum ω pj.1 = ω i j
    by_cases hmem : Sum.inl i ∈ pj.1.support
    · have hnotin : Sum.inr j ∉ pi.1.support := fun hjmem ↦ by
        have heq_pi : pj.1.dropUntil (Sum.inl i) hmem = pi.1 :=
          (htree.existsUnique_path _ _).unique (pj.2.dropUntil hmem) pi.2
        have heq_pj : pi.1.dropUntil (Sum.inr j) hjmem = pj.1 :=
          (htree.existsUnique_path _ _).unique (pi.2.dropUntil hjmem) pj.2
        have hle1 : pi.1.length ≤ pj.1.length := by
          rw [← heq_pi]; exact pj.1.length_dropUntil_le_length hmem
        have htake : pi.1.takeUntil (Sum.inr j) hjmem = SimpleGraph.Walk.cons hadj .nil :=
          (htree.existsUnique_path _ _).unique (pi.2.takeUntil hjmem) (.cons .nil (by simp))
        have hspec := congrArg SimpleGraph.Walk.length (pi.1.take_spec hjmem)
        rw [SimpleGraph.Walk.length_append, htake, heq_pj] at hspec; simp at hspec; omega
      have heq_pj : pj.1 = SimpleGraph.Walk.cons hadj.symm pi.1 :=
        (htree.existsUnique_path _ _).unique pj.2
          ((SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨pi.2, hnotin⟩)
      rw [heq_pj]; simp only [walkAltSum]; ring
    · have heq_pi : pi.1 = SimpleGraph.Walk.cons hadj pj.1 :=
        (htree.existsUnique_path _ _).unique pi.2
          ((SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨pj.2, hmem⟩)
      rw [heq_pi]; simp only [walkAltSum]; ring

private lemma isLowerFace_of_tree_open_nbhd {n r : ℕ} (hr : 1 ≤ r)
    {F : Finset (Fin n × Fin r)} (htree : (bipartiteGraph F).IsTree) :
    IsOpen { w : Fin n × Fin r → ℝ | IsLowerFace (Matrix.of fun i j ↦ w (i, j)) F } := by
  classical
  have hchar : { w : Fin n × Fin r → ℝ | IsLowerFace (Matrix.of fun i j ↦ w (i, j)) F } =
      ⋂ (p : Fin n × Fin r) (_ : p ∉ F),
        { w | (treePotentials hr htree (Matrix.of fun i j ↦ w (i, j))).1 p.1 +
              (treePotentials hr htree (Matrix.of fun i j ↦ w (i, j))).2 p.2 < w p } := by
    ext w; let ω : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ w (i, j)
    have hEqF := (treePotentials_eq_on_edges hr htree ω).2
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hlf p hpnot
      obtain ⟨y, x, hle, hFeq⟩ := (isLowerFace_iff_exists_potentials ω F).mp hlf
      let c := x ⟨0, hr⟩; let y' i := y i + c; let x' j := x j - c
      have heq' : ∀ q ∈ F, y' q.1 + x' q.2 = ω q.1 q.2 := fun q hq ↦ by
        rw [hFeq] at hq; have := (Finset.mem_filter.mp hq).2; dsimp [y', x']; linarith
      have hy := walkAltSum_eq_potentials ω
        (Classical.choose (htree.existsUnique_path (Sum.inl p.1) (Sum.inr ⟨0, hr⟩))) y' x' heq'
      have hx := walkAltSum_eq_potentials ω
        (Classical.choose (htree.existsUnique_path (Sum.inr p.2) (Sum.inr ⟨0, hr⟩))) y' x' heq'
      dsimp only [treePotentials, x'] at hy hx ⊢
      have hlt := lt_of_le_of_ne (hle p.1 p.2) (by rw [hFeq] at hpnot; simpa using hpnot)
      dsimp only [y', ω, Matrix.of_apply] at hy hx hlt ⊢; linarith
    · intro hlt
      refine (isLowerFace_iff_exists_potentials ω F).mpr
        ⟨(treePotentials hr htree ω).1, (treePotentials hr htree ω).2,
        fun i j ↦ if hp : (i, j) ∈ F then le_of_eq (hEqF (i, j) hp) else le_of_lt (hlt (i, j) hp),
        ?_⟩
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hp ↦ hEqF p hp, fun heq ↦ by by_contra hnot; exact ne_of_lt (hlt p hnot) heq⟩
  rw [hchar]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt ((walkAltSum_continuous _).add (walkAltSum_continuous _)) (continuous_apply p)

/-- Every square submatrix of `-ω` indexed by injective row and column maps is tropically
nonsingular when the pointed augmentation is tropically generic. -/
theorem submatrix_isTropNonsingular_of_injective {n r k : ℕ} {ω : Matrix (Fin n) (Fin r) ℝ}
    (hgen : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω).map WithBot.some)))
    {u : Fin k → Fin n} {v : Fin k → Fin r}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Matrix.IsTropNonsingular (((-ω).map WithBot.some).submatrix u v) := by
  classical
  let K := Finset.univ.image u; let J := Finset.univ.image v
  have hK : K.card = k := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  have hJ : J.card = k := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let eu : Fin k ≃ Fin k := Equiv.ofBijective
    (fun t ↦ (K.orderIsoOfFin hK).symm ⟨u t, Finset.mem_image_of_mem u (Finset.mem_univ t)⟩)
    (Finite.injective_iff_bijective.mp fun a b h ↦ hu (by
      simpa using congrArg (fun z ↦ ((K.orderIsoOfFin hK z) : Fin n)) h))
  let ev : Fin k ≃ Fin k := Equiv.ofBijective
    (fun t ↦ (J.orderIsoOfFin hJ).symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩)
    (Finite.injective_iff_bijective.mp fun a b h ↦ hv (by
      simpa using congrArg (fun z ↦ ((J.orderIsoOfFin hJ z) : Fin r)) h))
  have hsub :
      (((-ω).map WithBot.some).submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ)).submatrix
        eu ev = ((-ω).map WithBot.some).submatrix u v := by
    ext a b
    have ha : K.orderEmbOfFin hK (eu a) = u a := by
      change ((K.orderIsoOfFin hK (eu a)) : Fin n) = u a; simp [eu]
    have hb : J.orderEmbOfFin hJ (ev b) = v b := by
      change ((J.orderIsoOfFin hJ (ev b)) : Fin r) = v b; simp [ev]
    simp [ha, hb]
  rw [← hsub, Matrix.isTropNonsingular_submatrix_equiv]
  exact (Matrix.isTropGeneric_pointedAugment_iff _).mp hgen k K hK J hJ

/-- If `pointedAugment ((-ω).map WithBot.some)` is tropically generic, then `ω` is a regular
triangulation lifting. -/
theorem isRegularTriangulationLifting_of_isTropGeneric {n r : ℕ} {ω : Matrix (Fin n) (Fin r) ℝ}
    (hgen : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω).map WithBot.some))) :
    IsRegularTriangulationLifting ω := by
  classical
  intro F hF; rw [affineIndependent_simplexProdVertex_iff_acyclic]; by_contra hnot
  obtain ⟨v₀, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot
  obtain ⟨y, x, hle, hFeq⟩ := (isLowerFace_iff_exists_potentials ω F).mp hF
  obtain ⟨k, hk_ge2, u, v, hu_inj, hv_inj, hF1, hF2⟩ := exists_bipartite_cycle_matchings hc
  have hns' := submatrix_isTropNonsingular_of_injective hgen hu_inj hv_inj
  let σ₁ : Equiv.Perm (Fin k) := 1; let σ₂ : Equiv.Perm (Fin k) := cyclicShift (by omega : 0 < k)
  have hne_perm : σ₁ ≠ σ₂ := fun h ↦ by
    have h0 := congrArg (fun σ : Equiv.Perm (Fin k) ↦ (σ ⟨0, by omega⟩).1) h
    simp only [σ₁, σ₂, Equiv.Perm.coe_one, id_eq, cyclicShift_val, zero_add] at h0
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at h0; omega
  have hcoe (τ : Equiv.Perm (Fin k)) :
      ∑ t : Fin k, ((-ω).map WithBot.some).submatrix u v t (τ t) =
        ((∑ t : Fin k, -ω (u t) (v (τ t)) : ℝ) : WithBot ℝ) := by
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.neg_apply]
    exact (WithBot.coe_sum Finset.univ _).symm
  have hsum_eq (σ : Equiv.Perm (Fin k)) (hmem : ∀ t, (u t, v (σ t)) ∈ F) :
      ∑ t : Fin k, ((-ω).map WithBot.some).submatrix u v t (σ t) =
        ((-(∑ t : Fin k, y (u t) + ∑ t : Fin k, x (v t)) : ℝ) : WithBot ℝ) := by
    rw [hcoe]; congr 1
    have h1 : ∀ t, -ω (u t) (v (σ t)) = -(y (u t) + x (v (σ t))) := fun t ↦ by
      have ht := hmem t; rw [hFeq] at ht; rw [(Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl fun t _ ↦ h1 t]
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ (fun t ↦ x (v t))]
  have hwt1 := hsum_eq σ₁ hF1; have hwt2 := hsum_eq σ₂ hF2
  have hle_all (τ : Equiv.Perm (Fin k)) :
      ∑ t : Fin k, ((-ω).map WithBot.some).submatrix u v t (τ t) ≤
        ((-(∑ t : Fin k, y (u t) + ∑ t : Fin k, x (v t)) : ℝ) : WithBot ℝ) := by
    rw [hcoe, WithBot.coe_le_coe, Finset.sum_neg_distrib]
    have h : ∑ t : Fin k, (y (u t) + x (v (τ t))) ≤ ∑ t : Fin k, ω (u t) (v (τ t)) :=
      Finset.sum_le_sum fun t _ ↦ hle (u t) (v (τ t))
    rw [Finset.sum_add_distrib, Equiv.sum_comp τ (fun t ↦ x (v t))] at h; linarith
  have hperm_eq : Matrix.tropPerm (((-ω).map WithBot.some).submatrix u v) =
      ((-(∑ t : Fin k, y (u t) + ∑ t : Fin k, x (v t)) : ℝ) : WithBot ℝ) :=
    le_antisymm (Matrix.tropPerm_le _ hle_all) (hwt1 ▸ Matrix.le_tropPerm _ σ₁)
  exact hne_perm (hns'.eq_of_tropPerm_eq (hwt1.trans hperm_eq.symm) (hwt2.trans hperm_eq.symm))

private lemma exists_neg_pointedAugment_generic_in_open {n r : ℕ} {O : Set (Fin n × Fin r → ℝ)}
    (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ ω : Matrix (Fin n) (Fin r) ℝ,
      (fun x : Fin n × Fin r ↦ ω x.1 x.2) ∈ O ∧
        Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω).map WithBot.some)) := by
  classical
  let SubPair := {q : (k : Fin (r + 1)) × RowSubset n k.1 × RowSubset r k.1 ×
    Equiv.Perm (Fin k.1) × Equiv.Perm (Fin k.1) // q.2.2.2.1 ≠ q.2.2.2.2}
  let eIdx := (Fintype.equivFin SubPair).symm
  let coeff (q : SubPair) (x : Fin n × Fin r) : ℝ :=
    (∑ a : Fin q.1.1.1,
      if (q.1.2.1.1.orderEmbOfFin q.1.2.1.2 a,
          q.1.2.2.1.1.orderEmbOfFin q.1.2.2.1.2 (q.1.2.2.2.1 a)) = x then (1 : ℝ) else 0) -
    (∑ a : Fin q.1.1.1,
      if (q.1.2.1.1.orderEmbOfFin q.1.2.1.2 a,
          q.1.2.2.1.1.orderEmbOfFin q.1.2.2.1.2 (q.1.2.2.2.2 a)) = x then (1 : ℝ) else 0)
  have hcoeff_ne : ∀ q : SubPair, coeff q ≠ 0 := fun ⟨⟨k, K, J, σ, τ⟩, hne⟩ hzero ↦ by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin k.1, σ a₀ ≠ τ a₀ := by
      by_contra h; push Not at h; exact hne (Equiv.ext h)
    let x₀ := (K.1.orderEmbOfFin K.2 a₀, J.1.orderEmbOfFin J.2 (σ a₀))
    have hval := congrFun hzero x₀; dsimp only [coeff, Pi.zero_apply] at hval
    have hs1 : (∑ a : Fin k.1,
        if (K.1.orderEmbOfFin K.2 a, J.1.orderEmbOfFin J.2 (σ a)) = x₀ then (1 : ℝ) else 0) = 1 :=
      (Finset.sum_eq_single a₀ (fun a _ hane ↦ ite_eq_right fun h ↦
        hane ((K.1.orderEmbOfFin K.2).injective (Prod.mk.inj h).1))
        (fun h ↦ absurd (Finset.mem_univ a₀) h)).trans (by simp)
    have hs2 : (∑ a : Fin k.1,
        if (K.1.orderEmbOfFin K.2 a, J.1.orderEmbOfFin J.2 (τ a)) = x₀ then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ by
        have h1 := (K.1.orderEmbOfFin K.2).injective (Prod.mk.inj h).1
        have h2 := (J.1.orderEmbOfFin J.2).injective (Prod.mk.inj h).2
        rw [h1] at h2; exact ha₀ h2.symm
    linarith
  obtain ⟨w, hwO, hwavoid⟩ := exists_mem_open_forall_affine_ne_zero hO hOne
    (fun i ↦ coeff (eIdx i)) (fun i ↦ hcoeff_ne (eIdx i)) (fun _ ↦ 0)
  let ω : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ w (i, j)
  refine ⟨ω, hwO, (Matrix.isTropGeneric_pointedAugment_iff _).mpr fun k K hK J hJ ↦ ?_⟩
  have hkr : k ≤ r := by rw [← hJ]; exact (Finset.card_le_univ J).trans (by simp)
  let fwt (σ : Equiv.Perm (Fin k)) :=
    ∑ a : Fin k, -ω (K.orderEmbOfFin hK a) (J.orderEmbOfFin hJ (σ a))
  obtain ⟨σmax, _, hσmax⟩ := Finset.exists_max_image Finset.univ fwt ⟨1, Finset.mem_univ 1⟩
  have hcoe (σ : Equiv.Perm (Fin k)) :
      ∑ a : Fin k, ((-ω).map WithBot.some).submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ)
        a (σ a) = (fwt σ : WithBot ℝ) := by
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.neg_apply, fwt]
    exact (WithBot.coe_sum Finset.univ _).symm
  rw [Matrix.isTropNonsingular_iff]
  refine ⟨σmax, by rw [hcoe]; exact WithBot.coe_ne_bot, fun τ hne ↦ ?_⟩
  rw [hcoe, hcoe, WithBot.coe_lt_coe]
  refine lt_of_le_of_ne (hσmax τ (Finset.mem_univ τ)) fun heq ↦ ?_
  let q : SubPair := ⟨⟨⟨k, Nat.lt_succ_of_le hkr⟩, ⟨K, hK⟩, ⟨J, hJ⟩, τ, σmax⟩, hne⟩
  have hne0 := hwavoid (eIdx.symm q); rw [Equiv.apply_symm_apply, add_zero] at hne0
  have hterm (σ : Equiv.Perm (Fin k)) : ∑ x : Fin n × Fin r, (∑ a : Fin k,
      if (K.orderEmbOfFin hK a, J.orderEmbOfFin hJ (σ a)) = x then (1 : ℝ) else 0) * w x =
      -fwt σ := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    simp only [fwt, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_eq_single
      (K.orderEmbOfFin hK a, J.orderEmbOfFin hJ (σ a))
      (fun x _ hx ↦ by rw [ite_eq_right (fun h ↦ hx h.symm), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [ω])
  have hlin : ∑ x : Fin n × Fin r, coeff q x * w x = fwt σmax - fwt τ := by
    dsimp only [coeff, q]; simp_rw [sub_mul, Finset.sum_sub_distrib, hterm τ, hterm σmax]; ring
  rw [hlin, heq, sub_self] at hne0; exact hne0 rfl

/-- Every regular triangulation lifting on $\Delta^{n-1} \times \Delta^{r-1}$ (`1 ≤ n`, `1 ≤ r`)
can be perturbed to one whose negated pointed augmentation is tropically generic without altering
the induced regular triangulation. -/
theorem exists_tropGeneric_eq_regularTriangulationOf {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {ω : Matrix (Fin n) (Fin r) ℝ} (hreg : IsRegularTriangulationLifting ω) :
    ∃ ω' : Matrix (Fin n) (Fin r) ℝ,
      Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω').map WithBot.some)) ∧
        regularTriangulationOf ω' = regularTriangulationOf ω := by
  classical
  let T := regularTriangulationOf ω
  let O : Set (Fin n × Fin r → ℝ) :=
    ⋂ (F : Finset (Fin n × Fin r)) (_ : F ∈ T),
      { w | IsLowerFace (Matrix.of fun i j ↦ w (i, j)) F }
  have hO_open : IsOpen O := isOpen_iInter_of_finite fun F ↦ isOpen_iInter_of_finite fun hF ↦
    isLowerFace_of_tree_open_nbhd hr (isTree_of_mem_regularTriangulationOf hn hr hreg hF)
  have hO_ne : O.Nonempty := ⟨fun p ↦ ω p.1 p.2, Set.mem_iInter₂.mpr fun F hF ↦
    (mem_regularTriangulationOf.mp hF).1⟩
  obtain ⟨ω', hω'O, hgen'⟩ := exists_neg_pointedAugment_generic_in_open hO_open hO_ne
  have hreg' : IsRegularTriangulationLifting ω' :=
    isRegularTriangulationLifting_of_isTropGeneric hgen'
  have hlf' : ∀ F ∈ T, IsLowerFace ω' F := fun F hF ↦ Set.mem_iInter₂.mp hω'O F hF
  refine ⟨ω', hgen', Finset.ext fun F ↦ ⟨fun hF' ↦ ?_, fun hF ↦ mem_regularTriangulationOf.mpr
    (isMaximalLowerFace_of_isTree hn hreg' (hlf' F hF)
      (isTree_of_mem_regularTriangulationOf hn hr hreg hF))⟩⟩
  have hcard' := card_eq_of_mem_regularTriangulationOf hn hr hreg' hF'
  let b := ((F.card : ℝ)⁻¹) • ∑ p ∈ F, simplexProdVertex n r p
  have hb_in_F : b ∈ convexHull ℝ (simplexProdVertex n r '' (F : Set (Fin n × Fin r))) :=
    mem_convexHull_image_of_sum (w := fun _ ↦ (F.card : ℝ)⁻¹) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))])
      (by rw [← Finset.smul_sum])
  obtain ⟨G, hGT, hb_G⟩ := mem_convexHull_union_regularTriangulationOf ω
    (convexHull_mono (Set.image_subset_range _ _) hb_in_F)
  obtain ⟨w₂, _, hw₂0, hw₂1, hcomb₂⟩ := exists_convex_weights_of_mem_convexHull
    (inter_convexHull_lowerFace (mem_regularTriangulationOf.mp hF').1 (hlf' G hGT) hb_in_F hb_G)
  have hFG_sub : F ⊆ G := fun p hp ↦ by
    have hind := hreg' F (mem_regularTriangulationOf.mp hF').1
    rw [affineIndependent_iff_of_fintype] at hind
    have hw₁1 : ∑ _q : F, ((F.card : ℝ)⁻¹) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    have hsum_w₂ : ∀ {V : Type} [AddCommGroup V] (f : Fin n × Fin r → ℝ → V), (∀ q, f q 0 = 0) →
        ∑ q : F, f q.1 (w₂ q.1) = ∑ q ∈ F ∩ G, f q (w₂ q) := fun f hf0 ↦ by
      rw [Finset.sum_coe_sort F (fun q ↦ f q (w₂ q))]
      exact (Finset.sum_subset Finset.inter_subset_left fun q _ hq ↦ by rw [hw₂0 q hq, hf0]).symm
    have hw₂1' : ∑ q : F, w₂ q.1 = 1 := (hsum_w₂ (fun _ t ↦ t) fun _ ↦ rfl).trans hw₂1
    have hwsub0 : ∑ q : F, ((F.card : ℝ)⁻¹ - w₂ q.1) = 0 := by
      rw [Finset.sum_sub_distrib, hw₁1, hw₂1', sub_self]
    have hvsub : Finset.univ.weightedVSub (fun q : F ↦ simplexProdVertex n r q.1)
        (fun q ↦ (F.card : ℝ)⁻¹ - w₂ q.1) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination _ hwsub0]
      simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, sub_eq_zero,
        hsum_w₂ (fun q t ↦ t • simplexProdVertex n r q) (fun _ ↦ zero_smul _ _), hcomb₂,
        Finset.sum_coe_sort F (fun q ↦ (F.card : ℝ)⁻¹ • simplexProdVertex n r q), ← Finset.smul_sum]
    have heq := hind (fun q ↦ (F.card : ℝ)⁻¹ - w₂ q.1) hwsub0 hvsub ⟨p, hp⟩
    by_contra hpG
    rw [hw₂0 p fun h ↦ hpG (Finset.mem_inter.mp h).2, sub_zero] at heq
    have hpos : (0 : ℝ) < (F.card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    linarith
  have hcardG := card_eq_of_mem_regularTriangulationOf hn hr hreg hGT
  exact (Finset.eq_of_subset_of_card_le hFG_sub (by omega)) ▸ hGT

end MatchingField

end PaperLib
