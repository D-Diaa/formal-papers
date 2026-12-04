module

public import PaperLib.Combinatorics.SimpleGraph.DiskTriangulation.Basic
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic

/-!
# Disk Euler Degree Formula, Planar Witnesses, and Locally Cyclic Closure

Develops vertex degrees, the associated closed orientable ribbon graph, the planar disk Euler
discharging formula, explicit finite planar disk triangulation witnesses, and the finite-closure
theorem for locally cyclic triangulations of constant degree at most $5$:

1. **Ribbon graph and disk Euler formula (`PaperLib.DiskTriangulationComplex`)**:
   `K.toRibbonGraph` (`rot := K.rho⁻¹`, `edgeRev := K.alpha`, `facePerm = K.phi`) and
   `diskEuler_degree_formula`.
2. **Planar disk witnesses**: `icosahedronMinusFace` (`19` faces, `3` boundary, degree `5`) and
   `triangulatedLadder` (`2 * m` faces on `2 * m + 2` vertices).
3. **Locally cyclic closure** (`PaperLib.CombinatorialTriangulation.LocallyCyclicTriangulation`):
   constant degree `3`, `4`, or `5` forces finiteness with at most `4`, `6`, or `12` vertices.

## Main definitions

* `PaperLib.DiskTriangulationComplex.isBoundaryVertex`,
  `PaperLib.DiskTriangulationComplex.vertexDegree`,
  `PaperLib.DiskTriangulationComplex.toRibbonGraph`,
  `PaperLib.DiskTriangulationComplex.IsPlanar`: boundary-vertex predicate, $1$-skeleton vertex
  degrees, associated uncolored ribbon graph, and planarity predicate.
* `PaperLib.DiskTriangulationComplex.icosahedronMinusFace`,
  `PaperLib.DiskTriangulationComplex.triangulatedLadder`: explicit finite planar disk
  triangulation witnesses.
* `PaperLib.CombinatorialTriangulation.LocallyCyclicTriangulation`: abstract locally cyclic
  combinatorial triangulations on a vertex type `V`.

## Main results

* `PaperLib.DiskTriangulationComplex.card_filter_isBoundaryVertex`,
  `PaperLib.DiskTriangulationComplex.vertexDegree_eq_card_out_darts`,
  `PaperLib.DiskTriangulationComplex.sum_vertexDegree`: boundary-vertex count and handshake
  degree sum $\sum_{u \in V} \deg_K(u) = 3|F| + n$.
* `PaperLib.DiskTriangulationComplex.facePerm_toRibbonGraph`,
  `PaperLib.DiskTriangulationComplex.two_mul_edgeCount_toRibbonGraph`,
  `PaperLib.DiskTriangulationComplex.isConnected_toRibbonGraph`,
  `PaperLib.DiskTriangulationComplex.vertexCount_toRibbonGraph`,
  `PaperLib.DiskTriangulationComplex.faceCount_toRibbonGraph`,
  `PaperLib.DiskTriangulationComplex.isPlanar_iff_euler_eq_one`: invariants of `K.toRibbonGraph`
  and disk Euler criterion $N - E + |F| = 1$.
* `PaperLib.DiskTriangulationComplex.diskEuler_degree_formula`,
  `PaperLib.DiskTriangulationComplex.diskEuler_interior_count_le_six_add_boundary`,
  `PaperLib.DiskTriangulationComplex.diskEuler_exists_boundary_five_le`,
  `PaperLib.DiskTriangulationComplex.diskEuler_le_add_six_of_deg_le`: planar disk Euler
  discharging identity and interior/boundary degree bounds.
* `PaperLib.DiskTriangulationComplex.isPlanar_icosahedronMinusFace`,
  `PaperLib.DiskTriangulationComplex.vertexDegree_icosahedronMinusFace`,
  `PaperLib.DiskTriangulationComplex.isPlanar_triangulatedLadder`: planarity and degree
  properties of the concrete witnesses.
* `PaperLib.CombinatorialTriangulation.LocallyCyclicTriangulation.not_infinite_of_degree_eq_three`,
  `PaperLib.CombinatorialTriangulation.LocallyCyclicTriangulation.not_infinite_of_degree_eq_four`,
  `PaperLib.CombinatorialTriangulation.LocallyCyclicTriangulation.not_infinite_of_degree_eq_five`:
  finite closure of $3$-, $4$-, and $5$-regular locally cyclic triangulations.

## References

* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press (2001),
  DOI `10.56021/9780801866890`, ISBN `978-0-8018-6689-0`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Springer (2004),
  DOI `10.1007/978-3-540-38361-1`.
* W. T. Tutte, *A Census of Planar Triangulations*, Canadian Journal of Mathematics (1962),
  DOI `10.4153/cjm-1962-002-9`.
* W. T. Tutte, *A Census of Planar Maps*, Canadian Journal of Mathematics (1963),
  DOI `10.4153/cjm-1963-029-x`.
* G. A. Jones and D. Singerman, *Theory of Maps on Orientable Surfaces*, Proceedings of the London
  Mathematical Society (1978), DOI `10.1112/plms/s3-37.2.273`.
* G. Schaeffer, *Bijective Census and Random Generation of Eulerian Planar Maps with Prescribed
  Vertex Degrees*, The Electronic Journal of Combinatorics (1997), DOI `10.37236/1305`.
-/

namespace PaperLib

public section

open Equiv Equiv.Perm

/-! ### Section 1: Vertex Degrees, Associated Ribbon Graph, and Planar Disk Euler Formula -/

namespace DiskTriangulationComplex

variable {n N : ℕ}

/-- Predicate identifying boundary vertices `u.1 < n` of `K`. -/
def isBoundaryVertex (_K : DiskTriangulationComplex n N) (u : Fin N) : Prop := u.1 < n

/-- Definitional characterization of `DiskTriangulationComplex.isBoundaryVertex`. -/
lemma isBoundaryVertex_def (K : DiskTriangulationComplex n N) (u : Fin N) :
    K.isBoundaryVertex u ↔ u.1 < n := Iff.rfl

/-- Characterization of `DiskTriangulationComplex.isBoundaryVertex`. -/
@[simp, grind =] lemma isBoundaryVertex_iff (K : DiskTriangulationComplex n N) (u : Fin N) :
    K.isBoundaryVertex u ↔ u.1 < n := Iff.rfl

/-- Decidability of `DiskTriangulationComplex.isBoundaryVertex`. -/
instance instDecidablePredIsBoundaryVertex (K : DiskTriangulationComplex n N) :
    DecidablePred K.isBoundaryVertex := fun u ↦ inferInstanceAs (Decidable (u.1 < n))

/-- Every `K.boundaryVertex i` is a boundary vertex of `K`. -/
lemma isBoundaryVertex_boundaryVertex (K : DiskTriangulationComplex n N) (i : Fin n) :
    K.isBoundaryVertex (K.boundaryVertex i) := i.2

/-- Every boundary vertex arises from `K.boundaryVertex`. -/
lemma exists_boundaryVertex_of_isBoundaryVertex (K : DiskTriangulationComplex n N) {u : Fin N}
    (hu : K.isBoundaryVertex u) : ∃ i : Fin n, K.boundaryVertex i = u :=
  ⟨⟨u.1, (K.isBoundaryVertex_iff u).mp hu⟩, Fin.ext rfl⟩

/-- The number of boundary vertices of `K` equals `n`. -/
lemma card_filter_isBoundaryVertex (K : DiskTriangulationComplex n N) :
    (Finset.univ.filter fun u : Fin N ↦ K.isBoundaryVertex u).card = n :=
  (Finset.card_bij (fun i _ ↦ K.boundaryVertex i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ K.boundaryVertex_injective h)
    fun _ hu ↦
      let ⟨i, hi⟩ := K.exists_boundaryVertex_of_isBoundaryVertex (Finset.mem_filter.mp hu).2
      ⟨i, Finset.mem_univ _, hi⟩).symm.trans (Finset.card_fin n)

/-- Computable decidability of adjacency in `K.graph`. -/
instance instDecidableRelGraphAdj (K : DiskTriangulationComplex n N) : DecidableRel K.graph.Adj :=
  fun u v ↦ decidable_of_iff (K.IsDart u v) K.graph_adj_iff.symm

variable (K : DiskTriangulationComplex n N)

/-- The degree of a vertex `u : Fin N` in the $1$-skeleton `K.graph`. -/
def vertexDegree (u : Fin N) : ℕ := K.graph.degree u

/-- Definitional unfolding of `DiskTriangulationComplex.vertexDegree`. -/
lemma vertexDegree_def (u : Fin N) : K.vertexDegree u = K.graph.degree u := by rfl

/-- The degree of `u` equals the number of outgoing darts of `K` with tail `u`. -/
lemma vertexDegree_eq_card_out_darts (u : Fin N) :
    K.vertexDegree u = (Finset.univ.filter fun d : K.Dart ↦ d.tail = u).card := by
  classical
  rw [vertexDegree_def, SimpleGraph.degree]
  exact Finset.card_bij
    (fun v hv ↦ ⟨u, v, K.graph_adj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ h ↦ congrArg Dart.head h)
    fun d hd ↦
      ⟨d.head,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (K.graph_adj_iff.mpr ((Finset.mem_filter.mp hd).2 ▸ d.isDart)),
        Dart.ext (Finset.mem_filter.mp hd).2.symm rfl⟩

/-- Handshake sum of vertex degrees of `K`: `∑ u, K.vertexDegree u = 3 * K.faces.card + n`. -/
theorem sum_vertexDegree : ∑ u : Fin N, K.vertexDegree u = 3 * K.faces.card + n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset K.Dart))
    (t := (Finset.univ : Finset (Fin N))) (f := fun d ↦ d.tail) fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_univ, K.card_dart, Finset.sum_congr rfl fun u _ ↦
    (K.vertexDegree_eq_card_out_darts u).symm] at h
  exact h.symm

/-- Associated uncolored ribbon graph of `K`, with darts `K.Dart`, vertex rotation `K.rho⁻¹`, and
edge reversal `K.alpha`, chosen so that `facePerm = K.phi`. -/
@[expose]
noncomputable def toRibbonGraph : PaperLib.RibbonGraph.{0} where
  D := K.Dart
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := K.rho⁻¹
  edgeRev := K.alpha
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr ⟨K.alpha_alpha, fun d h ↦
    K.ne_of_isDart d.isDart (congrArg Dart.tail h).symm⟩

/-- The vertex rotation of `K.toRibbonGraph` is `K.rho⁻¹`. -/
@[simp] lemma rot_toRibbonGraph : K.toRibbonGraph.rot = K.rho⁻¹ := rfl

/-- The edge reversal of `K.toRibbonGraph` is `K.alpha`. -/
@[simp] lemma edgeRev_toRibbonGraph : K.toRibbonGraph.edgeRev = K.alpha := rfl

/-- The face permutation of `K.toRibbonGraph` equals `K.phi`. -/
@[simp] theorem facePerm_toRibbonGraph : K.toRibbonGraph.facePerm = K.phi := by
  have ha2 : K.alpha * K.alpha = 1 := Equiv.ext K.alpha_alpha
  rw [PaperLib.RibbonGraph.facePerm_def]
  change (K.alpha * K.rho⁻¹)⁻¹ = K.phi
  rw [mul_inv_rev, inv_inv, inv_eq_iff_mul_eq_one.mpr ha2, K.rho_def, mul_assoc, ha2, mul_one]

/-- Twice the edge count of `K.toRibbonGraph` equals `3 * K.faces.card + n`. -/
theorem two_mul_edgeCount_toRibbonGraph :
    2 * K.toRibbonGraph.edgeCount = 3 * K.faces.card + n := by
  rw [K.toRibbonGraph.two_mul_edgeCount]
  exact K.card_dart

/-- Every `K.toRibbonGraph` is connected. -/
theorem isConnected_toRibbonGraph : K.toRibbonGraph.IsConnected := by
  have h0 : 0 < n := by have := K.three_le_n; omega
  let R := K.toRibbonGraph
  refine R.isConnected_iff.mpr
    ⟨⟨⟨K.boundaryVertex ⟨0, h0⟩, K.boundaryVertex (finRotate n ⟨0, h0⟩),
        Or.inl (K.boundary_mem_face ⟨0, h0⟩)⟩⟩,
      ⟨fun d₁ d₂ ↦ ?_⟩⟩
  have ht {a b : R.D} (h : a.tail = b.tail) : ∃ g ∈ R.monodromyGroup, g • a = b :=
    let ⟨k, hk⟩ := (K.rho_sameCycle_iff a b).mpr h
    ⟨_, zpow_mem (inv_inv (K.rho : Perm R.D) ▸ inv_mem R.rot_mem_monodromyGroup) k, hk⟩
  have hw : ∀ {u v : Fin N}, K.graph.Walk u v → ∀ a b : R.D, a.tail = u → b.tail = v →
      ∃ g ∈ R.monodromyGroup, g • a = b := fun p ↦ by
    induction p with
    | nil => exact fun _ _ ha hb ↦ ht (ha.trans hb.symm)
    | @cons x y _ hadj _ ih =>
      intro a b ha hb
      let d : R.D := ⟨x, y, K.graph_adj_iff.mp hadj⟩
      obtain ⟨g₁, hg₁, h1⟩ := ht (b := d) ha
      obtain ⟨g₂, hg₂, h2⟩ := ih (R.edgeRev d) b rfl hb
      exact ⟨g₂ * R.edgeRev * g₁, mul_mem (mul_mem hg₂ R.edgeRev_mem_monodromyGroup) hg₁,
        by change g₂ (R.edgeRev (g₁ • a)) = b; rw [h1]; exact h2⟩
  exact let ⟨g, hg, h⟩ := hw (K.connected d₁.tail d₂.tail).some d₁ d₂ rfl rfl; ⟨⟨g, hg⟩, h⟩

private noncomputable def vertexEquivToRibbonGraph : K.toRibbonGraph.Vertex ≃ Fin N :=
  Equiv.ofBijective (Quotient.lift (fun d : K.Dart ↦ d.tail) fun d₁ d₂ h ↦
      (K.rho_sameCycle_iff d₁ d₂).mp (Equiv.Perm.sameCycle_inv.mp h))
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦
        Quotient.sound (Equiv.Perm.sameCycle_inv.mpr ((K.rho_sameCycle_iff d₁ d₂).mpr h))) hq,
     fun u ↦ let ⟨v, hv⟩ := K.exists_isInteriorDart_of_vertex u
       ⟨K.toRibbonGraph.vertexOf ⟨u, v, Or.inl hv⟩, rfl⟩⟩

/-- The vertex count of `K.toRibbonGraph` equals `N`. -/
theorem vertexCount_toRibbonGraph : K.toRibbonGraph.vertexCount = N := by
  rw [K.toRibbonGraph.vertexCount_def, Fintype.card_congr K.vertexEquivToRibbonGraph,
    Fintype.card_fin]

private noncomputable def extDart (i : Fin n) : K.Dart :=
  ⟨K.boundaryVertex (finRotate n i), K.boundaryVertex i, Or.inr ⟨i, rfl, rfl⟩⟩

private lemma phi_extDart (i : Fin n) :
    K.phi (K.extDart i) = K.extDart ((finRotate n).symm i) := by
  have hp : (K.phi (K.extDart i)).toProd = (K.extDart ((finRotate n).symm i)).toProd := by
    have h : (K.phi (K.extDart i)).toProd =
        rawFaceStep K.faces K.n_le_N
          (K.boundaryVertex (finRotate n i), K.boundaryVertex i) :=
      K.phi_toProd (K.extDart i)
    rw [K.rawFaceStep_exterior i] at h
    exact h.trans
      (Prod.ext (congrArg K.boundaryVertex ((finRotate n).apply_symm_apply i).symm) rfl)
  exact Dart.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

private lemma phi_pow_triangleHasDart {t : Fin N × Fin N × Fin N} (ht : t ∈ K.faces)
    (k : ℕ) (d : K.Dart) (hd : TriangleHasDart t d.tail d.head) :
    TriangleHasDart t ((K.phi ^ k) d).tail ((K.phi ^ k) d).head := by
  induction k generalizing d with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ, Perm.mul_apply]
    refine ih (K.phi d) ?_
    rcases d with ⟨u, v, _⟩
    dsimp only at hd ⊢
    have hp : ((K.phi ⟨u, v, ‹_›⟩).tail, (K.phi ⟨u, v, ‹_›⟩).head) =
        rawFaceStep K.faces K.n_le_N (u, v) :=
      K.phi_toProd ⟨u, v, ‹_›⟩
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [K.rawFaceStep_of_hasOrientedTriangle (Or.inl ht)] at hp
      obtain ⟨htail, hhead⟩ := Prod.mk.inj hp
      rw [htail, hhead]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [K.rawFaceStep_of_hasOrientedTriangle (Or.inr (Or.inr ht))] at hp
      obtain ⟨htail, hhead⟩ := Prod.mk.inj hp
      rw [htail, hhead]
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rw [K.rawFaceStep_of_hasOrientedTriangle (Or.inr (Or.inl ht))] at hp
      obtain ⟨htail, hhead⟩ := Prod.mk.inj hp
      rw [htail, hhead]
      exact Or.inl ⟨rfl, rfl⟩

private lemma phi_sameCycle_ext (h0 : 0 < n) (i : Fin n) :
    K.phi.SameCycle (K.extDart ⟨0, h0⟩) (K.extDart i) := by
  have hpow : ∀ m (hm : m < n), (K.phi⁻¹ ^ m) (K.extDart ⟨0, h0⟩) = K.extDart ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro hm
      rw [pow_succ', Perm.mul_apply, ih (Nat.lt_of_succ_lt hm)]
      apply K.phi.injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, K.phi_extDart]
      exact congrArg K.extDart ((Equiv.eq_symm_apply _).mpr
        (Fin.ext (by rw [finRotate_val_eq]; simp [Nat.ne_of_lt hm])))
  exact ⟨-(i.1 : ℤ), by rw [zpow_neg, zpow_natCast, ← inv_pow, hpow i.1 i.2]⟩

private noncomputable def faceEquivToRibbonGraph : Option K.faces ≃ K.toRibbonGraph.Face := by
  have h0 : 0 < n := by have := K.three_le_n; omega
  let fDart : K.faces → K.Dart := fun t ↦ ⟨t.1.1, t.1.2.1, Or.inl ⟨t.1.2.2, Or.inl t.2⟩⟩
  let toFace : Option K.faces → K.toRibbonGraph.Face
    | none => K.toRibbonGraph.faceOf (K.extDart ⟨0, h0⟩)
    | some t => K.toRibbonGraph.faceOf (fDart t)
  have hsc {x y : K.Dart} (h : K.toRibbonGraph.faceOf x = K.toRibbonGraph.faceOf y) :
      K.phi.SameCycle x y := by
    have h' := K.toRibbonGraph.faceOf_eq_faceOf_iff.mp h
    rwa [K.facePerm_toRibbonGraph] at h'
  have hsc' {x y : K.Dart} (h : K.phi.SameCycle x y) :
      K.toRibbonGraph.faceOf x = K.toRibbonGraph.faceOf y :=
    K.toRibbonGraph.faceOf_eq_faceOf_iff.mpr (by rw [K.facePerm_toRibbonGraph]; exact h)
  have hpow_ext : ∀ k i, (K.phi ^ k) (K.extDart i) = K.extDart (((finRotate n).symm ^ k) i) := by
    intro k i
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, K.phi_extDart, pow_succ', Perm.mul_apply]
  refine Equiv.ofBijective toFace ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩
  · have hnot (t : K.faces) (h : toFace none = toFace (some t)) : False := by
      obtain ⟨k, hk⟩ := (hsc h).exists_nat_pow_eq
      rw [hpow_ext] at hk
      exact K.not_isInteriorDart_of_isExterior ⟨((finRotate n).symm ^ k) ⟨0, h0⟩, rfl, rfl⟩
        ((congrArg (fun d : K.Dart ↦ K.IsInteriorDart d.tail d.head) hk).mpr
          ⟨t.1.2.2, Or.inl t.2⟩)
    rcases x with _ | t₁ <;> rcases y with _ | t₂
    exacts [rfl, absurd hxy (hnot t₂), absurd hxy.symm (hnot t₁), by
      obtain ⟨k, hk⟩ := (hsc hxy).exists_nat_pow_eq
      have htri := K.phi_pow_triangleHasDart t₁.2 k (fDart t₁) (Or.inl ⟨rfl, rfl⟩)
      rw [hk] at htri
      exact congrArg some (Subtype.ext (K.dart_unique_face t₁.1 t₁.2 t₂.1 t₂.2
        t₂.1.1 t₂.1.2.1 htri (Or.inl ⟨rfl, rfl⟩)))]
  · obtain ⟨d, rfl⟩ := K.toRibbonGraph.faceOf_surjective q
    rcases d with ⟨u, v, hd⟩
    have hmk {t : K.faces} {k : ℕ} (hk : (K.phi ^ k) (fDart t) = ⟨u, v, hd⟩) :
        toFace (some t) = K.toRibbonGraph.faceOf ⟨u, v, hd⟩ :=
      hsc' ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩
    rcases hd with ⟨w, hw | hw | hw⟩ | ⟨i, hi1, hi2⟩
    · exact ⟨some ⟨_, hw⟩, hmk (k := 0) rfl⟩
    · refine ⟨some ⟨_, hw⟩, hmk (k := 2) ?_⟩
      have hp1 : ((K.phi (fDart ⟨_, hw⟩)).tail, (K.phi (fDart ⟨_, hw⟩)).head) = (w, u) := by
        have h : ((K.phi (fDart ⟨_, hw⟩)).tail, (K.phi (fDart ⟨_, hw⟩)).head) =
            rawFaceStep K.faces K.n_le_N (v, w) := K.phi_toProd (fDart ⟨_, hw⟩)
        rwa [K.rawFaceStep_of_hasOrientedTriangle (Or.inl hw)] at h
      obtain ⟨ht1, hh1⟩ := Prod.mk.inj hp1
      have hp2 : ((K.phi (K.phi (fDart ⟨_, hw⟩))).tail,
          (K.phi (K.phi (fDart ⟨_, hw⟩))).head) = (u, v) := by
        have h : ((K.phi (K.phi (fDart ⟨_, hw⟩))).tail,
            (K.phi (K.phi (fDart ⟨_, hw⟩))).head) =
            rawFaceStep K.faces K.n_le_N
              ((K.phi (fDart ⟨_, hw⟩)).tail, (K.phi (fDart ⟨_, hw⟩)).head) :=
          K.phi_toProd (K.phi (fDart ⟨_, hw⟩))
        rwa [ht1, hh1, K.rawFaceStep_of_hasOrientedTriangle (Or.inr (Or.inr hw))] at h
      obtain ⟨ht2, hh2⟩ := Prod.mk.inj hp2
      rw [pow_two, Perm.mul_apply]
      exact Dart.ext ht2 hh2
    · refine ⟨some ⟨_, hw⟩, hmk (k := 1) ?_⟩
      have hp1 : ((K.phi (fDart ⟨_, hw⟩)).tail, (K.phi (fDart ⟨_, hw⟩)).head) = (u, v) := by
        have h : ((K.phi (fDart ⟨_, hw⟩)).tail, (K.phi (fDart ⟨_, hw⟩)).head) =
            rawFaceStep K.faces K.n_le_N (w, u) := K.phi_toProd (fDart ⟨_, hw⟩)
        rwa [K.rawFaceStep_of_hasOrientedTriangle (Or.inl hw)] at h
      obtain ⟨ht1, hh1⟩ := Prod.mk.inj hp1
      rw [pow_one]
      exact Dart.ext ht1 hh1
    · exact ⟨none, hsc' ((show (⟨u, v, Or.inr ⟨i, hi1, hi2⟩⟩ : K.Dart) = K.extDart i from
        Dart.ext hi1 hi2) ▸ K.phi_sameCycle_ext h0 i)⟩

/-- The face count of `K.toRibbonGraph` equals `K.faces.card + 1`. -/
theorem faceCount_toRibbonGraph : K.toRibbonGraph.faceCount = K.faces.card + 1 := by
  rw [K.toRibbonGraph.faceCount_def, ← Fintype.card_congr K.faceEquivToRibbonGraph,
    Fintype.card_option, Fintype.card_coe]

/-- A disk triangulation complex is planar when its associated ribbon graph is planar. -/
def IsPlanar : Prop := K.toRibbonGraph.IsPlanar

/-- Definitional unfolding of `DiskTriangulationComplex.IsPlanar`. -/
lemma isPlanar_def : K.IsPlanar ↔ K.toRibbonGraph.IsPlanar := Iff.rfl

/-- Planarity of `K` is equivalent to the disk Euler equation `N - E + |F| = 1`. -/
theorem isPlanar_iff_euler_eq_one :
    K.IsPlanar ↔ (N : ℤ) - (K.toRibbonGraph.edgeCount : ℤ) + K.faces.card = 1 := by
  rw [isPlanar_def, K.toRibbonGraph.isPlanar_iff_eulerChar_eq_two,
    and_iff_right K.isConnected_toRibbonGraph, K.toRibbonGraph.eulerChar_def,
    K.vertexCount_toRibbonGraph, K.faceCount_toRibbonGraph]
  omega

private lemma sum_ite_boundary (c : ℤ) :
    ∑ u : Fin N, (if K.isBoundaryVertex u then c else 0) = n * c := by
  rw [← Finset.sum_filter, Finset.sum_const, K.card_filter_isBoundaryVertex, nsmul_eq_mul]

/-- **Planar disk Euler degree formula**: for any planar disk triangulation complex `K`,
`∑_{V_I} (6 - deg u) = 6 + ∑_{V_B} (deg u - 4)`. -/
theorem diskEuler_degree_formula (hP : K.IsPlanar) :
    ∑ u : Fin N, (if K.isBoundaryVertex u then 0 else (6 - (K.vertexDegree u : ℤ))) =
      6 + ∑ u : Fin N, (if K.isBoundaryVertex u then (K.vertexDegree u : ℤ) - 4 else 0) := by
  have hE : 2 * (K.toRibbonGraph.edgeCount : ℤ) = 3 * K.faces.card + n :=
    mod_cast K.two_mul_edgeCount_toRibbonGraph
  have hdeg : ∑ u : Fin N, (K.vertexDegree u : ℤ) = 3 * K.faces.card + n :=
    mod_cast K.sum_vertexDegree
  have hdiff : ∑ u : Fin N, ((if K.isBoundaryVertex u then 0 else (6 - (K.vertexDegree u : ℤ))) -
      (if K.isBoundaryVertex u then (K.vertexDegree u : ℤ) - 4 else 0)) =
      ∑ u : Fin N, ((6 : ℤ) - (if K.isBoundaryVertex u then 2 else 0) - K.vertexDegree u) :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, K.sum_ite_boundary 2, hdeg] at hdiff
  linarith [K.isPlanar_iff_euler_eq_one.mp hP]

/-- If every interior vertex of a planar disk triangulation `K` has degree at most `5`, then
`N - n` is bounded by `6` plus the boundary degree excess. -/
theorem diskEuler_interior_count_le_six_add_boundary (hP : K.IsPlanar)
    (hdeg : ∀ u : Fin N, ¬ K.isBoundaryVertex u → K.vertexDegree u ≤ 5) :
    (N : ℤ) - n ≤
      6 + ∑ u : Fin N, (if K.isBoundaryVertex u then (K.vertexDegree u : ℤ) - 4 else 0) := by
  rw [← K.diskEuler_degree_formula hP]
  have hle : ∑ u : Fin N, (1 - if K.isBoundaryVertex u then (1 : ℤ) else 0) ≤
      ∑ u : Fin N, (if K.isBoundaryVertex u then 0 else (6 - (K.vertexDegree u : ℤ))) :=
    Finset.sum_le_sum fun u _ ↦ by split_ifs with hu <;> [norm_num; (have := hdeg u hu; omega)]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, K.sum_ite_boundary 1] at hle
  exact hle

/-- If a planar disk triangulation has `n + 6 < N` and every interior vertex has degree at most
`5`, then the boundary excess sum is positive and some boundary vertex has degree at least `5`. -/
theorem diskEuler_exists_boundary_five_le (hP : K.IsPlanar) (hnN : n + 6 < N)
    (hdeg : ∀ u : Fin N, ¬ K.isBoundaryVertex u → K.vertexDegree u ≤ 5) :
    (0 < ∑ u : Fin N, (if K.isBoundaryVertex u then (K.vertexDegree u : ℤ) - 4 else 0)) ∧
      ∃ u : Fin N, K.isBoundaryVertex u ∧ 5 ≤ K.vertexDegree u := by
  have hle := K.diskEuler_interior_count_le_six_add_boundary hP hdeg
  refine ⟨by omega, ?_⟩
  by_contra hall
  push Not at hall
  have hnp : ∑ u : Fin N, (if K.isBoundaryVertex u then (K.vertexDegree u : ℤ) - 4 else 0) ≤ 0 :=
    Finset.sum_nonpos fun u _ ↦ by
      split_ifs with hu
      exacts [by have := hall u hu; omega, le_rfl]
  omega

/-- If a planar disk triangulation has interior degrees at most `5` and boundary degrees at most
`4`, then `N ≤ n + 6`. -/
theorem diskEuler_le_add_six_of_deg_le (hP : K.IsPlanar)
    (hint : ∀ u : Fin N, ¬ K.isBoundaryVertex u → K.vertexDegree u ≤ 5)
    (hbd : ∀ u : Fin N, K.isBoundaryVertex u → K.vertexDegree u ≤ 4) : N ≤ n + 6 := by
  by_contra hgt
  obtain ⟨_, u, hu, _⟩ := K.diskEuler_exists_boundary_five_le hP (by omega) hint
  have := hbd u hu
  omega

/-! ### Section 2: Explicit Planar Disk Triangulation Witnesses -/

private def icoTri : Fin 19 → Fin 12 × Fin 12 × Fin 12 :=
  ![ (0, 1, 3), (3, 1, 4), (4, 1, 5), (1, 2, 5), (5, 2, 6), (6, 2, 7), (2, 0, 7),
     (7, 0, 8), (8, 0, 3), (8, 3, 9), (3, 4, 9), (4, 5, 10), (5, 6, 10), (6, 7, 11),
     (7, 8, 11), (9, 4, 10), (10, 6, 11), (11, 8, 9), (9, 10, 11) ]

private def icosahedronFaces : Finset (Fin 12 × Fin 12 × Fin 12) := Finset.univ.image icoTri

private def icoDart (i : Fin 19) (k : Fin 3) : Fin 12 × Fin 12 :=
  match k with
  | 0 => ((icoTri i).1, (icoTri i).2.1)
  | 1 => ((icoTri i).2.1, (icoTri i).2.2)
  | 2 => ((icoTri i).2.2, (icoTri i).1)

private def icoBase : Fin 12 → Fin 12 := ![1, 0, 0, 0, 1, 1, 2, 0, 0, 3, 4, 6]

private lemma icoTri_distinct : ∀ i : Fin 19, (icoTri i).1 ≠ (icoTri i).2.1 ∧
    (icoTri i).2.1 ≠ (icoTri i).2.2 ∧ (icoTri i).2.2 ≠ (icoTri i).1 := by decide

private lemma icoTri_unique : ∀ (i j : Fin 19) (k : Fin 3),
    TriangleHasDart (icoTri j) (icoDart i k).1 (icoDart i k).2 → i = j := by decide

private lemma icoTri_ext : ∀ (i : Fin 3) (j : Fin 19),
    ¬ TriangleHasDart (icoTri j) ⟨(finRotate 3 i).1, by omega⟩ ⟨i.1, by omega⟩ := by decide

private lemma icoTri_symm : ∀ (i : Fin 19) (k : Fin 3),
    (∃ j : Fin 19, TriangleHasDart (icoTri j) (icoDart i k).2 (icoDart i k).1) ∨
      ∃ b : Fin 3, (icoDart i k).2.1 = (finRotate 3 b).1 ∧ (icoDart i k).1.1 = b.1 := by decide

private lemma ico_period : ∀ u : Fin 12,
    (rawRotStep icosahedronFaces (by omega : 3 ≤ 12))^[5] (u, icoBase u) = (u, icoBase u) := by
  decide

private lemma ico_int_orb : ∀ (i : Fin 19) (k : Fin 3),
    ∃ r : Fin 5, (rawRotStep icosahedronFaces (by omega : 3 ≤ 12))^[r.1]
      ((icoDart i k).1, icoBase (icoDart i k).1) = icoDart i k := by decide

private lemma ico_ext_orb : ∀ (b : Fin 3),
    ∃ r : Fin 5, (rawRotStep icosahedronFaces (by omega : 3 ≤ 12))^[r.1]
      (⟨(finRotate 3 b).1, by omega⟩, icoBase ⟨(finRotate 3 b).1, by omega⟩) =
      (⟨(finRotate 3 b).1, by omega⟩, ⟨b.1, by omega⟩) := by decide

private lemma mem_icoFaces (i : Fin 19) : icoTri i ∈ icosahedronFaces :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private lemma ico_bd_mem (i : Fin 3) :
    IsFaceDart icosahedronFaces ⟨i.1, by omega⟩ ⟨(finRotate 3 i).1, by omega⟩ := by
  fin_cases i
  exacts [⟨3, Or.inl (mem_icoFaces 0)⟩, ⟨5, Or.inl (mem_icoFaces 3)⟩,
    ⟨7, Or.inl (mem_icoFaces 6)⟩]

private lemma ico_mem_of_isFaceDart {u v : Fin 12} (h : IsFaceDart icosahedronFaces u v) :
    ∃ i : Fin 19, ∃ k : Fin 3, icoDart i k = (u, v) := by
  obtain ⟨_, hw⟩ := h
  rcases hw with hw | hw | hw <;> obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw
  exacts [⟨i, 0, by simp [icoDart, hi]⟩,
    ⟨i, 2, by simp [icoDart, hi]⟩, ⟨i, 1, by simp [icoDart, hi]⟩]

/-- The 19-face punctured icosahedron on `3` boundary vertices `{0, 1, 2}` and `12` total
vertices, in which every vertex (boundary and interior) has degree `5`. -/
def icosahedronMinusFace : DiskTriangulationComplex 3 12 where
  faces := icosahedronFaces
  three_le_n := le_refl 3
  n_le_N := by omega
  face_distinct := fun _ ht ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp ht
    hi ▸ icoTri_distinct i
  dart_unique_face := fun _ ht₁ _ ht₂ _ _ hd₁ hd₂ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht₂
    rcases hd₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [congrArg icoTri (icoTri_unique i j 0 hd₂),
      congrArg icoTri (icoTri_unique i j 1 hd₂),
      congrArg icoTri (icoTri_unique i j 2 hd₂)]
  boundary_mem_face := ico_bd_mem
  exterior_not_mem_face := fun i ⟨_, hw⟩ ↦ by
    rcases hw with hw | hw | hw <;> obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw
    exacts [icoTri_ext i j (hj ▸ Or.inl ⟨rfl, rfl⟩),
      icoTri_ext i j (hj ▸ Or.inr (Or.inr ⟨rfl, rfl⟩)),
      icoTri_ext i j (hj ▸ Or.inr (Or.inl ⟨rfl, rfl⟩))]
  dart_symm := fun u v h ↦ by
    rcases h with h | ⟨i, hi1, hi2⟩
    · obtain ⟨i, k, hk⟩ := ico_mem_of_isFaceDart h
      rcases icoTri_symm i k with ⟨j, hj⟩ | ⟨b, hb1, hb2⟩
      · rw [hk] at hj
        dsimp only at hj
        have hm : ((icoTri j).1, (icoTri j).2.1, (icoTri j).2.2) ∈ icosahedronFaces :=
          mem_icoFaces j
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hm
        exacts [Or.inl ⟨_, Or.inl hm⟩, Or.inl ⟨_, Or.inr (Or.inr hm)⟩,
          Or.inl ⟨_, Or.inr (Or.inl hm)⟩]
      · rw [hk] at hb1 hb2
        exact Or.inr ⟨b, Fin.ext hb1, Fin.ext hb2⟩
    · exact Or.inl (hi1 ▸ hi2 ▸ ico_bd_mem i)
  connected := by
    let G := rawGraph icosahedronFaces (by omega : 3 ≤ 12)
    have a {x y : Fin 12} (h : G.Adj x y := by decide) := h.reachable
    have b (x : Fin 12) {y : Fin 12} (h1 : G.Adj 0 x := by decide)
        (h2 : G.Adj x y := by decide) := (a h1).trans (a h2)
    have h0 (u : Fin 12) : G.Reachable 0 u := by
      fin_cases u
      exacts [.refl _, a, a, a, b 1, b 1, b 2, a, a, b 3,
        (b 1 (y := 4)).trans (a (x := 4)), b 7]
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  vertex_single_orbit := fun u v₁ v₂ h1 h2 ↦ by
    have hmem (v : Fin 12) (hv : IsRawDart icosahedronFaces (by omega : 3 ≤ 12) u v) :
        ∃ k : Fin 5, (rawRotStep icosahedronFaces (by omega : 3 ≤ 12))^[k.1]
          (u, icoBase u) = (u, v) := by
      rcases hv with h | ⟨b, hb1, hb2⟩
      · obtain ⟨i, k, hk⟩ := ico_mem_of_isFaceDart h
        obtain ⟨r, hr⟩ := ico_int_orb i k
        exact ⟨r, by rwa [hk] at hr⟩
      · obtain ⟨r, hr⟩ := ico_ext_orb b
        exact ⟨r, hb1 ▸ hb2 ▸ hr⟩
    obtain ⟨k₁, hk₁⟩ := hmem v₁ h1
    obtain ⟨k₂, hk₂⟩ := hmem v₂ h2
    exact ⟨k₂.1 + (5 - k₁.1), by
      rw [← hk₁, ← Function.iterate_add_apply,
        show k₂.1 + (5 - k₁.1) + k₁.1 = k₂.1 + 5 by omega,
        Function.iterate_add_apply, ico_period u, hk₂]⟩

/-- Definitional characterization of the face set of `icosahedronMinusFace`. -/
lemma icosahedronMinusFace_def :
    icosahedronMinusFace.faces =
      Finset.univ.image
        (![ (0, 1, 3), (3, 1, 4), (4, 1, 5), (1, 2, 5), (5, 2, 6), (6, 2, 7), (2, 0, 7),
            (7, 0, 8), (8, 0, 3), (8, 3, 9), (3, 4, 9), (4, 5, 10), (5, 6, 10), (6, 7, 11),
            (7, 8, 11), (9, 4, 10), (10, 6, 11), (11, 8, 9), (9, 10, 11) ] :
          Fin 19 → Fin 12 × Fin 12 × Fin 12) := by rfl

/-- `icosahedronMinusFace` has `19` faces. -/
@[simp] lemma faces_card_icosahedronMinusFace : icosahedronMinusFace.faces.card = 19 := by decide

/-- `icosahedronMinusFace` is planar (`12 - 30 + 19 = 1`). -/
theorem isPlanar_icosahedronMinusFace : icosahedronMinusFace.IsPlanar := by
  have h2E := icosahedronMinusFace.two_mul_edgeCount_toRibbonGraph
  rw [icosahedronMinusFace.isPlanar_iff_euler_eq_one, faces_card_icosahedronMinusFace] at *
  omega

/-- Every vertex of `icosahedronMinusFace` has degree `5` (including boundary `{0, 1, 2}`). -/
@[simp] theorem vertexDegree_icosahedronMinusFace (u : Fin 12) :
    icosahedronMinusFace.vertexDegree u = 5 := by
  rw [icosahedronMinusFace.vertexDegree_def]
  fin_cases u <;> decide

private abbrev LTri (m : ℕ) := Fin (2 * m + 2) × Fin (2 * m + 2) × Fin (2 * m + 2)

private def ladderLower (m : ℕ) (i : Fin m) : LTri m :=
  (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, ⟨2 * m + 1 - i.1, by omega⟩)

private def ladderUpper (m : ℕ) (i : Fin m) : LTri m :=
  (⟨i.1 + 1, by omega⟩, ⟨2 * m - i.1, by omega⟩, ⟨2 * m + 1 - i.1, by omega⟩)

private def ladderFaces (m : ℕ) : Finset (LTri m) :=
  Finset.univ.image (ladderLower m) ∪ Finset.univ.image (ladderUpper m)

private lemma ladderFaces_card (m : ℕ) : (ladderFaces m).card = 2 * m := by
  have hd : Disjoint (Finset.univ.image (ladderLower m)) (Finset.univ.image (ladderUpper m)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      have := congrArg (fun x ↦ x.1.1 + x.2.2.1) h
      dsimp [ladderLower, ladderUpper] at this
      omega
  rw [ladderFaces, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _
    (fun _ _ h ↦ Fin.ext (congrArg (·.1.1) h)), Finset.card_image_of_injective _ (fun _ _ h ↦
      Fin.ext (by have := congrArg (·.1.1) h; dsimp [ladderUpper] at this; omega)),
    Finset.card_fin]
  ring

private lemma mem_lL {m : ℕ} (i : ℕ) (hi : i < m) {a b c : Fin (2 * m + 2)}
    (ha : a.1 = i) (hb : b.1 = i + 1) (hc : c.1 = 2 * m + 1 - i) :
    (a, b, c) ∈ ladderFaces m :=
  Finset.mem_union_left _ <| Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _,
    Prod.ext (Fin.ext ha.symm) (Prod.ext (Fin.ext hb.symm) (Fin.ext hc.symm))⟩

private lemma mem_lU {m : ℕ} (i : ℕ) (hi : i < m) {a b c : Fin (2 * m + 2)}
    (ha : a.1 = i + 1) (hb : b.1 = 2 * m - i) (hc : c.1 = 2 * m + 1 - i) :
    (a, b, c) ∈ ladderFaces m :=
  Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨⟨i, hi⟩,
    Finset.mem_univ _, Prod.ext (Fin.ext ha.symm) (Prod.ext (Fin.ext hb.symm) (Fin.ext hc.symm))⟩

private lemma ladder_tri {m : ℕ} {u v w : Fin (2 * m + 2)}
    (h : HasTriangle (ladderFaces m) u v w) :
    ∃ t ∈ ladderFaces m, TriangleHasDart t u v ∧
      (t = (u, v, w) ∨ t = (v, w, u) ∨ t = (w, u, v)) := by
  rcases h with h | h | h
  exacts [⟨_, h, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩,
    ⟨_, h, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl rfl)⟩,
    ⟨_, h, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr rfl)⟩]

private lemma ladder_face_distinct {m : ℕ} {t : LTri m} (ht : t ∈ ladderFaces m) :
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
  rw [ladderFaces, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ht
  rcases ht with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> have := i.2 <;> refine ⟨?_, ?_, ?_⟩ <;>
    intro h <;> have := congrArg Fin.val h <;> dsimp [ladderLower, ladderUpper] at this <;> omega

private lemma ladder_hasTriangle_cases {m : ℕ} {t : LTri m} (ht : t ∈ ladderFaces m)
    {u v : Fin (2 * m + 2)} (hd : TriangleHasDart t u v) :
    (u.1 ≠ m ∧ u.1 ≤ 2 * m ∧ v.1 = u.1 + 1) ∨
      (1 ≤ u.1 ∧ u.1 ≠ m + 1 ∧ u.1 + v.1 = 2 * m + 2) ∨
      (1 ≤ u.1 ∧ u.1 ≠ m + 1 ∧ u.1 + v.1 = 2 * m + 1) := by
  have := u.2
  have := v.2
  rw [ladderFaces, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ht
  rcases ht with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> have := i.2 <;> rcases hd with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [ladderLower, ladderUpper, Fin.ext_iff] at h1 h2
  all_goals first
    | exact Or.inl ⟨by omega, by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    | exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)

private lemma ladder_dart_unique {m : ℕ} {t₁ t₂ : LTri m} (ht₁ : t₁ ∈ ladderFaces m)
    (ht₂ : t₂ ∈ ladderFaces m) {u v : Fin (2 * m + 2)} (hd₁ : TriangleHasDart t₁ u v)
    (hd₂ : TriangleHasDart t₂ u v) : t₁ = t₂ := by
  have := u.2
  have := v.2
  rw [ladderFaces, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ht₁ ht₂
  rcases ht₁ with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rcases ht₂ with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;>
    have := i.2 <;> have := j.2 <;> rcases hd₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hd₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only [ladderLower, ladderUpper,
      Fin.ext_iff] at h1 h2 h3 h4 <;> first | exact congrArg _ (Fin.ext (by omega)) | omega

private lemma ladder_boundary_mem_face (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m + 2)) :
    IsFaceDart (ladderFaces m)
      ⟨i.1, i.2⟩ ⟨(finRotate (2 * m + 2) i).1, (finRotate (2 * m + 2) i).2⟩ := by
  have := i.2
  have hrot := finRotate_val_eq i
  split_ifs at hrot with hlast
  · exact ⟨⟨1, by omega⟩, Or.inr (Or.inl (mem_lL 0 hm hrot rfl (by dsimp; omega)))⟩
  · exact if him : i.1 < m then
      ⟨⟨2 * m + 1 - i.1, by omega⟩, Or.inl (mem_lL i.1 him rfl hrot rfl)⟩
    else if hme : i.1 = m then
      ⟨⟨m + 2, by omega⟩,
        Or.inl (mem_lU (m - 1) (by omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))⟩
    else
      ⟨⟨2 * m + 1 - i.1, by omega⟩, Or.inr (Or.inr
        (mem_lU (2 * m - i.1) (by omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)))⟩

private lemma ladder_exterior_not_mem_face (m : ℕ) (i : Fin (2 * m + 2)) :
    ¬ IsFaceDart (ladderFaces m)
      ⟨(finRotate (2 * m + 2) i).1, (finRotate (2 * m + 2) i).2⟩ ⟨i.1, i.2⟩ := by
  rintro ⟨w, hw⟩
  obtain ⟨_, ht, htd, _⟩ := ladder_tri hw
  have := i.2
  have hrot := finRotate_val_eq i
  rcases ladder_hasTriangle_cases ht htd with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    (dsimp only at *; split_ifs at hrot; all_goals omega)

private lemma ladder_rawRotStep_of_tri {m : ℕ} {a b c : Fin (2 * m + 2)}
    (h : HasTriangle (ladderFaces m) b a c) :
    rawRotStep (ladderFaces m) (le_refl (2 * m + 2)) (a, b) = (a, c) := by
  rw [rawRotStep_def, rawFaceStep_def]
  dsimp only
  cases hq : nextVertex (ladderFaces m) b a with
  | none => exact False.elim ((nextVertex_eq_none_iff_not_isFaceDart.mp hq) ⟨c, h⟩)
  | some w =>
    obtain ⟨t₁, ht₁, hd₁, hc₁⟩ := ladder_tri (hasTriangle_of_nextVertex_eq_some hq)
    obtain ⟨t₂, ht₂, hd₂, hc₂⟩ := ladder_tri h
    have hba : b ≠ a := by
      obtain ⟨h1, h2, h3⟩ := ladder_face_distinct ht₂
      rcases hd₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h1, h2, h3]
    rw [ladder_dart_unique ht₁ ht₂ hd₁ hd₂] at hc₁
    dsimp only
    congr 1
    rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with he | he | he <;>
      simp only [Prod.mk.injEq] at he
    all_goals first
      | exact he.2.2 | exact he.2.1 | exact he.1 | exact absurd he.1 hba
      | exact absurd he.1.symm hba | exact absurd he.2.1 hba | exact absurd he.2.1.symm hba
      | exact absurd he.2.2 hba | exact absurd he.2.2.symm hba

private lemma ladder_rot_orbit (m : ℕ) (hm : 1 ≤ m) (u v₁ v₂ : Fin (2 * m + 2))
    (h1 : IsRawDart (ladderFaces m) (le_refl (2 * m + 2)) u v₁)
    (h2 : IsRawDart (ladderFaces m) (le_refl (2 * m + 2)) u v₂) :
    ∃ k : ℕ, (rawRotStep (ladderFaces m) (le_refl (2 * m + 2)))^[k] (u, v₁) = (u, v₂) := by
  have hu := u.2
  have hv0 := finRotate_val_eq u
  let R := rawRotStep (ladderFaces m) (le_refl (2 * m + 2))
  let v₀ := finRotate (2 * m + 2) u
  let pU : Fin (2 * m + 2) := if u.1 = 0 then ⟨2 * m + 1, by omega⟩ else ⟨u.1 - 1, by omega⟩
  let vM : Fin (2 * m + 2) := ⟨(2 * m + 2 - u.1) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩
  let vF : Fin (2 * m + 2) := ⟨2 * m + 1 - u.1, by omega⟩
  have hpU : pU.1 = if u.1 = 0 then 2 * m + 1 else u.1 - 1 := by dsimp [pU]; split_ifs <;> rfl
  have hv0_0 (h : u.1 = 2 * m + 1) : v₀.1 = 0 := by dsimp [v₀]; split_ifs at hv0 <;> omega
  have hv0_s (h : u.1 ≠ 2 * m + 1) : v₀.1 = u.1 + 1 := by dsimp [v₀]; split_ifs at hv0 <;> omega
  have hvM (h : u.1 ≠ 0) : vM.1 = 2 * m + 2 - u.1 := Nat.mod_eq_of_lt (by omega)
  have hs0 : R (u, v₀) = (u, pU) := by
    dsimp only [R]
    rw [rawRotStep_def, rawFaceStep_def,
      nextVertex_eq_none_iff_not_isFaceDart.mpr (ladder_exterior_not_mem_face m u)]
    simp [u.2, pU]
  have hs1b (hne0 : u.1 ≠ 0) (_ : u.1 ≠ m + 1) : R (u, pU) = (u, vM) :=
    ladder_rawRotStep_of_tri <| have := hvM hne0; if hum : u.1 ≤ m then
      Or.inl (mem_lL (u.1 - 1) (by omega) (by split_ifs at hpU <;> omega) (by omega) (by omega))
    else Or.inr (Or.inr (mem_lU (2 * m + 1 - u.1) (by omega) (by omega)
      (by split_ifs at hpU <;> omega) (by omega)))
  have hs2b (hr : (1 ≤ u.1 ∧ u.1 < m) ∨ (m + 2 ≤ u.1 ∧ u.1 ≤ 2 * m)) : R (u, vM) = (u, vF) :=
    ladder_rawRotStep_of_tri (hr.elim
      (fun _ ↦ have := hvM (by omega); Or.inr (Or.inl (mem_lU (u.1 - 1) (by omega)
        (by omega) (by dsimp [vF]; omega) (by omega))))
      (fun _ ↦ have := hvM (by omega); Or.inr (Or.inr (mem_lL (2 * m + 1 - u.1)
        (by omega) rfl (by omega) (by omega)))))
  have hfrom (v : Fin (2 * m + 2)) (hv : IsRawDart (ladderFaces m) (le_refl (2 * m + 2)) u v) :
      ∃ k, R^[k] (u, v₀) = (u, v) := by
    have := v.2
    rcases hv with ⟨w, hw⟩ | ⟨i, hi1, hi2⟩
    · obtain ⟨_, ht, htd, _⟩ := ladder_tri hw
      rcases ladder_hasTriangle_cases ht htd with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
      · have := hv0_s (by omega)
        exact ⟨0, congrArg (u, ·) (Fin.ext (by omega))⟩
      · have := hvM (by omega)
        rw [show v = vM from Fin.ext (by omega)]
        exact ⟨2, by change R (R (u, v₀)) = _; rw [hs0, hs1b (by omega) (by omega)]⟩
      · by_cases htop : u.1 = m ∨ u.1 = 2 * m + 1
        · have hvv0 : v = v₀ := Fin.ext (htop.elim
            (fun _ ↦ by have := hv0_s (by omega); omega) (fun h ↦ by have := hv0_0 h; omega))
          exact ⟨0, congrArg (u, ·) hvv0.symm⟩
        · rw [show v = vF from Fin.ext (by dsimp [vF]; omega)]
          exact ⟨3, by
            change R (R (R (u, v₀))) = _
            rw [hs0, hs1b (by omega) (by omega), hs2b (by omega)]⟩
    · have h1 := congrArg Fin.val hi1
      have h2 := congrArg Fin.val hi2
      rw [finRotate_val_eq] at h1
      rw [show v = pU from Fin.ext (by
        have := i.2; dsimp only at h1 h2; split_ifs at h1 hpU <;> omega)]
      exact ⟨1, by change R (u, v₀) = _; rw [hs0]⟩
  have cyc {n} (h : R^[n + 1] (u, v₀) = (u, v₀)) {k₁ k₂} (e1 : R^[k₁] (u, v₀) = (u, v₁))
      (e2 : R^[k₂] (u, v₀) = (u, v₂)) : ∃ k, R^[k] (u, v₁) = (u, v₂) := ⟨k₂ + n * k₁, by
    rw [← e1, ← Function.iterate_add_apply, add_assoc, ← Nat.add_one_mul,
      Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed h, e2]⟩
  obtain ⟨k₁, hk1⟩ := hfrom v₁ h1
  obtain ⟨k₂, hk2⟩ := hfrom v₂ h2
  exact if hc2 : u.1 = 0 ∨ u.1 = m + 1 then cyc (n := 1) (by
    change R (R (u, v₀)) = _
    rw [hs0]
    exact ladder_rawRotStep_of_tri (hc2.elim
      (fun h0 ↦ have := hv0_s (by omega); Or.inr (Or.inl (mem_lL 0 hm h0 (by omega)
        (by split_ifs at hpU; omega))))
      (fun _ ↦ have := hv0_s (by omega); Or.inl (mem_lU (m - 1) (by omega)
        (by split_ifs at hpU <;> omega) (by omega) (by omega))))) hk1 hk2
  else have hne := not_or.mp hc2
    if hc3 : u.1 = m ∨ u.1 = 2 * m + 1 then cyc (n := 2) (by
      change R (R (R (u, v₀))) = _
      rw [hs0, hs1b hne.1 hne.2]
      exact ladder_rawRotStep_of_tri (hc3.elim
        (fun _ ↦ have := hvM (by omega); have := hv0_s (by omega)
          Or.inr (Or.inl (mem_lU (m - 1) (by omega) (by omega) (by omega) (by omega))))
        (fun h ↦ have := hvM (by omega); have := hv0_0 h
          Or.inr (Or.inr (mem_lL 0 hm (by omega) (by omega) (by omega)))))) hk1 hk2
    else have hr : (1 ≤ u.1 ∧ u.1 < m) ∨ (m + 2 ≤ u.1 ∧ u.1 ≤ 2 * m) := by omega
      cyc (n := 3) (by
        change R (R (R (R (u, v₀)))) = _
        rw [hs0, hs1b hne.1 hne.2, hs2b hr]
        exact ladder_rawRotStep_of_tri (hr.elim
          (fun h ↦ have := hv0_s (by omega); Or.inr (Or.inl (mem_lL u.1 h.2 rfl (by omega) rfl)))
          (fun _ ↦ have := hv0_s (by omega); Or.inl (mem_lU (2 * m - u.1) (by omega)
            (by dsimp [vF]; omega) (by omega) (by omega))))) hk1 hk2

/-- Outerplanar zig-zag triangulated ladder on `n = N = 2 * m + 2` boundary vertices with
`2 * m` triangular faces and zero interior vertices (`m ≥ 1`). -/
def triangulatedLadder (m : ℕ) (hm : 1 ≤ m) :
    DiskTriangulationComplex (2 * m + 2) (2 * m + 2) where
  faces := ladderFaces m
  three_le_n := (by omega)
  n_le_N := le_refl _
  face_distinct := fun _ ↦ ladder_face_distinct
  dart_unique_face := fun _ ht₁ _ ht₂ _ _ hd₁ hd₂ ↦ ladder_dart_unique ht₁ ht₂ hd₁ hd₂
  boundary_mem_face := ladder_boundary_mem_face m hm
  exterior_not_mem_face := ladder_exterior_not_mem_face m
  dart_symm := fun u v h ↦ by
    have := u.2
    have := v.2
    have hrot := finRotate_val_eq u
    rcases h with ⟨w, hw⟩ | ⟨i, hi1, hi2⟩
    · obtain ⟨_, ht, htd, _⟩ := ladder_tri hw
      rcases ladder_hasTriangle_cases ht htd with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
      · exact Or.inr ⟨u, Fin.ext (by dsimp; split_ifs at hrot; all_goals omega), rfl⟩
      · exact if hum : u.1 ≤ m then
          Or.inl ⟨⟨2 * m + 1 - u.1, by omega⟩, Or.inr (Or.inl
            (mem_lU (u.1 - 1) (by omega) (by omega) (by dsimp; omega) (by omega)))⟩
        else
          Or.inl ⟨⟨v.1 - 1, by omega⟩, Or.inr (Or.inr
            (mem_lL (v.1 - 1) (by omega) rfl (by omega) (by omega)))⟩
      · exact if htop : u.1 = m ∨ u.1 = 2 * m + 1 then
          Or.inr ⟨u, Fin.ext (by dsimp; rcases htop with h | h <;> split_ifs at hrot <;> omega),
            rfl⟩
        else if hum : u.1 < m then
          Or.inl ⟨⟨u.1 + 1, by omega⟩, Or.inr (Or.inl (mem_lL u.1 hum rfl rfl (by omega)))⟩
        else
          Or.inl ⟨⟨u.1 + 1, by omega⟩, Or.inl (mem_lU (v.1 - 1) (by omega)
            (by omega) (by omega) (by dsimp; omega))⟩
    · exact Or.inl (hi1 ▸ hi2 ▸ ladder_boundary_mem_face m hm i)
  connected := by
    have hreach (k : ℕ) (hk : k < 2 * m + 2) :
        (rawGraph (ladderFaces m) (le_refl _)).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
      induction k with
      | zero => exact .refl _
      | succ k ih =>
        have hf : finRotate (2 * m + 2) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
          Fin.ext (by rw [finRotate_val_eq]; dsimp only; split_ifs <;> omega)
        exact (ih (by omega)).trans ((rawGraph_adj_iff _ _).mpr
          ⟨Or.inl (hf ▸ ladder_boundary_mem_face m hm ⟨k, by omega⟩),
            Or.inr ⟨⟨k, by omega⟩, Fin.ext (congrArg Fin.val hf).symm, rfl⟩,
            Fin.ne_of_val_ne (by dsimp; omega)⟩).reachable
    exact ⟨fun u v ↦ (hreach u.1 u.2).symm.trans (hreach v.1 v.2)⟩
  vertex_single_orbit := ladder_rot_orbit m hm

/-- Definitional characterization of the face set of `triangulatedLadder m hm`. -/
lemma triangulatedLadder_def (m : ℕ) (hm : 1 ≤ m) :
    (triangulatedLadder m hm).faces =
      Finset.univ.image (fun i : Fin m ↦
        (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, ⟨2 * m + 1 - i.1, by omega⟩)) ∪
      Finset.univ.image (fun i : Fin m ↦
        (⟨i.1 + 1, by omega⟩, ⟨2 * m - i.1, by omega⟩, ⟨2 * m + 1 - i.1, by omega⟩)) := by rfl

/-- `triangulatedLadder m hm` has `2 * m` triangular faces. -/
@[simp] lemma faces_card_triangulatedLadder (m : ℕ) (hm : 1 ≤ m) :
    (triangulatedLadder m hm).faces.card = 2 * m := ladderFaces_card m

/-- Every `triangulatedLadder m hm` is planar (`(2m + 2) - (4m + 1) + 2m = 1`). -/
theorem isPlanar_triangulatedLadder (m : ℕ) (hm : 1 ≤ m) :
    (triangulatedLadder m hm).IsPlanar := by
  have h2E := (triangulatedLadder m hm).two_mul_edgeCount_toRibbonGraph
  rw [(triangulatedLadder m hm).isPlanar_iff_euler_eq_one,
    faces_card_triangulatedLadder] at *
  omega

/-- Every vertex of `triangulatedLadder m hm` is a boundary vertex. -/
theorem isBoundaryVertex_triangulatedLadder (m : ℕ) (hm : 1 ≤ m) (u : Fin (2 * m + 2)) :
    (triangulatedLadder m hm).isBoundaryVertex u := u.2

end DiskTriangulationComplex

/-! ### Section 3: Locally Cyclic Regular Triangulation Finite-Closure Theorem -/

namespace CombinatorialTriangulation

/-- An abstract locally cyclic combinatorial triangulation on vertex type `V`, given by a
connected simple graph with finite vertex neighborhoods and a single-cycle cyclic neighbor step
`next` satisfying the oriented triangle compatibility `adj_next` and `next_next`. -/
structure LocallyCyclicTriangulation (V : Type*) where
  /-- Underlying simple $1$-skeleton graph. -/
  graph : SimpleGraph V
  /-- Global connectivity of the triangulation. -/
  connected : graph.Connected
  /-- Local finiteness of vertex links. -/
  finiteDeg : ∀ v : V, (graph.neighborSet v).Finite
  /-- Cyclic successor around each vertex link. -/
  next : (v : V) → graph.neighborSet v → graph.neighborSet v
  /-- Bijectivity of each vertex link rotation. -/
  bijective_next : ∀ v, Function.Bijective (next v)
  /-- Single-cycle property around each vertex link. -/
  single_orbit : ∀ v (x y : graph.neighborSet v), ∃ m : ℕ, (next v)^[m] x = y
  /-- Consecutive neighbors around a vertex are adjacent. -/
  adj_next : ∀ (u : V) (x : graph.neighborSet u), graph.Adj x.1 (next u x).1
  /-- Oriented triangle closure: rotating at `x` from `next u x` yields `u`. -/
  next_next : ∀ (u : V) (x : graph.neighborSet u),
    (next x.1 ⟨(next u x).1, adj_next u x⟩).1 = u

namespace LocallyCyclicTriangulation

variable {V : Type*} (T : LocallyCyclicTriangulation V)

private abbrev TriClose {u x y : V} (hx : T.graph.Adj u x) (hy : T.graph.Adj u y) : Prop :=
  ∃ hxy : T.graph.Adj x y, (T.next u ⟨x, hx⟩).1 = y ∧
    (T.next x ⟨y, hxy⟩).1 = u ∧ (T.next y ⟨u, hy.symm⟩).1 = x

private lemma itStep {u a b : V} {ha : T.graph.Adj u a} (hb : T.graph.Adj u b)
    (h : (T.next u ⟨a, ha⟩).1 = b) (m : ℕ) :
    (T.next u)^[m + 1] ⟨a, ha⟩ = (T.next u)^[m] ⟨b, hb⟩ := by
  rw [Function.iterate_succ_apply, (Subtype.ext h : T.next u ⟨a, ha⟩ = ⟨b, hb⟩)]

private lemma next_it_ncard {v : V} {k : ℕ} (hk : (T.graph.neighborSet v).ncard = k)
    (x : T.graph.neighborSet v) : (T.next v)^[k] x = x := by
  let σ : Perm (T.graph.neighborSet v) := Equiv.ofBijective (T.next v) (T.bijective_next v)
  have : Finite (T.graph.neighborSet v) := (T.finiteDeg v).to_subtype
  have hit := Function.iterate_minimalPeriod (f := σ) (x := x)
  rwa [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle σ
    (fun y ↦ (T.single_orbit v x y).elim fun m hm ↦
      ⟨(m : ℤ), by rw [zpow_natCast, Perm.coe_pow]; exact hm⟩) x, Nat.card_coe_set_eq, hk] at hit

private lemma nset_sub {u : V} {k : ℕ} (hkpos : 0 < k) (hk : (T.graph.neighborSet u).ncard = k)
    (x₀ : T.graph.neighborSet u) (S : Set V) (hx : ∀ m < k, ((T.next u)^[m] x₀).1 ∈ S) :
    T.graph.neighborSet u ⊆ S := fun y hy ↦ by
  obtain ⟨m, hm⟩ := T.single_orbit u x₀ ⟨y, hy⟩
  rw [← Nat.div_add_mod m k, add_comm, Function.iterate_add_apply,
    (congrFun (Function.iterate_mul _ k _) x₀).trans
      (Function.iterate_fixed (T.next_it_ncard hk x₀) _)] at hm
  rw [← show ((T.next u)^[m % k] x₀).1 = y from congrArg Subtype.val hm]
  exact hx (m % k) (Nat.mod_lt m hkpos)

private lemma finite_closed [DecidableEq V] (L : List V) (v₀ : V) (hv₀ : v₀ ∈ L)
    (hc : ∀ u ∈ L, T.graph.neighborSet u ⊆ (L.toFinset : Set V)) :
    Finite V ∧ Nat.card V ≤ L.length := by
  have hall : ∀ v : V, v ∈ L.toFinset := fun v ↦ (show ∀ {a b : V}, T.graph.Walk a b →
      a ∈ L.toFinset → b ∈ L.toFinset from fun q ↦ by
    induction q with
    | nil => exact id
    | @cons x _ _ h _ ih => exact fun hx ↦ ih (hc x (List.mem_toFinset.mp hx) h))
    (T.connected v₀ v).some (List.mem_toFinset.mpr hv₀)
  refine ⟨Set.finite_univ_iff.mp (L.toFinset.finite_toSet.subset fun _ _ ↦ hall _),
    le_trans ?_ L.toFinset_card_le⟩
  rw [← Set.ncard_univ, ← Set.ncard_coe_finset L.toFinset]
  exact Set.ncard_le_ncard (fun _ _ ↦ hall _) L.toFinset.finite_toSet

private lemma triClose {u x y : V} (hux : T.graph.Adj u x) (hy : (T.next u ⟨x, hux⟩).1 = y) :
    ∃ (hxy : T.graph.Adj x y) (huy : T.graph.Adj u y),
      (T.next x ⟨y, hxy⟩).1 = u ∧ (T.next y ⟨u, huy.symm⟩).1 = x := by
  have hxy : T.graph.Adj x y := hy ▸ T.adj_next u ⟨x, hux⟩
  have h1 : (T.next x ⟨y, hxy⟩).1 = u :=
    (congrArg (fun z ↦ (T.next x z).1) (Subtype.ext hy)).symm.trans (T.next_next u ⟨x, hux⟩)
  exact ⟨hxy, hy ▸ (T.next u ⟨x, hux⟩).2, h1,
    (congrArg (fun z ↦ (T.next y z).1) (Subtype.ext h1)).symm.trans (T.next_next x ⟨y, hxy⟩)⟩

private lemma seed_fan (hpos : ∀ v : V, 0 < (T.graph.neighborSet v).ncard) :
    ∃ (v₀ v₁ v₂ v₃ : V) (hv₁ : T.graph.Adj v₀ v₁) (hv₂ : T.graph.Adj v₀ v₂)
      (hv₃ : T.graph.Adj v₀ v₃) (h12 : T.graph.Adj v₁ v₂) (h23 : T.graph.Adj v₂ v₃),
      (T.next v₀ ⟨v₁, hv₁⟩).1 = v₂ ∧ (T.next v₀ ⟨v₂, hv₂⟩).1 = v₃ ∧
      (T.next v₁ ⟨v₂, h12⟩).1 = v₀ ∧ (T.next v₂ ⟨v₀, hv₂.symm⟩).1 = v₁ ∧
      (T.next v₂ ⟨v₃, h23⟩).1 = v₀ ∧ (T.next v₃ ⟨v₀, hv₃.symm⟩).1 = v₂ := by
  obtain ⟨v₀⟩ := T.connected.nonempty
  obtain ⟨v₁, hv₁⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (hpos v₀))
  obtain ⟨h12, hv₂, h21, h02⟩ := T.triClose hv₁ rfl
  obtain ⟨h23, hv₃, h32, h03⟩ := T.triClose hv₂ rfl
  exact ⟨v₀, v₁, _, _, hv₁, hv₂, hv₃, h12, h23, rfl, rfl, h21, h02, h32, h03⟩

private lemma wrapTri {u a z : V} {ha : T.graph.Adj u a} (hz : T.graph.Adj u z)
    (h : (T.next u)^[1] ⟨z, hz⟩ = ⟨a, ha⟩) : T.TriClose hz ha :=
  let h1 := congrArg Subtype.val h
  let ⟨hza, _, u1, u2⟩ := T.triClose hz h1
  ⟨hza, h1, u1, u2⟩

private lemma step4 {u : V} (hk : (T.graph.neighborSet u).ncard = 4) {a b c d : V}
    (ha : T.graph.Adj u a) (hb : T.graph.Adj u b) (hc : T.graph.Adj u c) (hd : T.graph.Adj u d)
    (h1 : (T.next u ⟨a, ha⟩).1 = b) (h2 : (T.next u ⟨b, hb⟩).1 = c)
    (h3 : (T.next u ⟨c, hc⟩).1 = d) : T.TriClose hd ha :=
  T.wrapTri hd <| by
    have hp := T.next_it_ncard hk ⟨a, ha⟩
    rwa [T.itStep hb h1, T.itStep hc h2, T.itStep hd h3] at hp

private lemma step5 {u : V} (hk : (T.graph.neighborSet u).ncard = 5) {a b c d e : V}
    (ha : T.graph.Adj u a) (hb : T.graph.Adj u b) (hc : T.graph.Adj u c) (hd : T.graph.Adj u d)
    (he : T.graph.Adj u e) (h1 : (T.next u ⟨a, ha⟩).1 = b) (h2 : (T.next u ⟨b, hb⟩).1 = c)
    (h3 : (T.next u ⟨c, hc⟩).1 = d) (h4 : (T.next u ⟨d, hd⟩).1 = e) : T.TriClose he ha :=
  T.wrapTri he <| by
    have hp := T.next_it_ncard hk ⟨a, ha⟩
    rwa [T.itStep hb h1, T.itStep hc h2, T.itStep hd h3, T.itStep he h4] at hp

private lemma gap5 {u : V} (hk : (T.graph.neighborSet u).ncard = 5) {a b c d e : V}
    (ha : T.graph.Adj u a) (hb : T.graph.Adj u b) (hc : T.graph.Adj u c) (hd : T.graph.Adj u d)
    (he : T.graph.Adj u e) (h1 : (T.next u ⟨a, ha⟩).1 = b) (h2 : (T.next u ⟨b, hb⟩).1 = c)
    (h3 : (T.next u ⟨c, hc⟩).1 = d) (h5 : (T.next u ⟨e, he⟩).1 = a) : T.TriClose hd he := by
  have hp := T.next_it_ncard hk ⟨a, ha⟩
  rw [T.itStep hb h1, T.itStep hc h2, T.itStep hd h3, Function.iterate_succ_apply,
    Function.iterate_one] at hp
  have hde := congrArg Subtype.val
    ((T.bijective_next u).injective (hp.trans (Subtype.ext h5).symm))
  obtain ⟨h, _, hdu, hed⟩ := T.triClose hd hde
  exact ⟨h, hde, hdu, hed⟩

private lemma oStep {u : V} {k : ℕ} {S : Set V} {a b : V} (ha : T.graph.Adj u a)
    (hb : T.graph.Adj u b) (h : (T.next u ⟨a, ha⟩).1 = b) (haS : a ∈ S)
    (ih : ∀ m < k, ((T.next u)^[m] ⟨b, hb⟩).1 ∈ S) :
    ∀ m < k + 1, ((T.next u)^[m] ⟨a, ha⟩).1 ∈ S
  | 0, _ => haS
  | m + 1, hm => by rw [T.itStep hb h]; exact ih m (Nat.lt_of_succ_lt_succ hm)

private lemma o1 {u : V} {S : Set V} {a : V} (ha : T.graph.Adj u a) (h : a ∈ S) :
    ∀ m < 1, ((T.next u)^[m] ⟨a, ha⟩).1 ∈ S
  | 0, _ => h

private lemma closed3 (hd : ∀ v : V, (T.graph.neighborSet v).ncard = 3) (S : Set V)
    {u a b c : V} (ha : T.graph.Adj u a) (hb : T.graph.Adj u b) (hc : T.graph.Adj u c)
    (hm : a ∈ S ∧ b ∈ S ∧ c ∈ S) (h1 : (T.next u ⟨a, ha⟩).1 = b)
    (h2 : (T.next u ⟨b, hb⟩).1 = c) : T.graph.neighborSet u ⊆ S :=
  T.nset_sub (by omega) (hd u) ⟨a, ha⟩ S
    (T.oStep ha hb h1 hm.1 (T.oStep hb hc h2 hm.2.1 (T.o1 hc hm.2.2)))

private lemma closed4 (hd : ∀ v : V, (T.graph.neighborSet v).ncard = 4) (S : Set V)
    {u a b c d : V} (ha : T.graph.Adj u a) (hb : T.graph.Adj u b) (hc : T.graph.Adj u c)
    (hd_ : T.graph.Adj u d) (hm : a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S)
    (h1 : (T.next u ⟨a, ha⟩).1 = b) (h2 : (T.next u ⟨b, hb⟩).1 = c)
    (h3 : (T.next u ⟨c, hc⟩).1 = d) : T.graph.neighborSet u ⊆ S :=
  T.nset_sub (by omega) (hd u) ⟨a, ha⟩ S
    (T.oStep ha hb h1 hm.1 (T.oStep hb hc h2 hm.2.1
      (T.oStep hc hd_ h3 hm.2.2.1 (T.o1 hd_ hm.2.2.2))))

private lemma closed5 (hd : ∀ v : V, (T.graph.neighborSet v).ncard = 5) (S : Set V)
    {u a b c d e : V} (ha : T.graph.Adj u a) (hb : T.graph.Adj u b) (hc : T.graph.Adj u c)
    (hd_ : T.graph.Adj u d) (he : T.graph.Adj u e) (hm : a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ e ∈ S)
    (h1 : (T.next u ⟨a, ha⟩).1 = b) (h2 : (T.next u ⟨b, hb⟩).1 = c)
    (h3 : (T.next u ⟨c, hc⟩).1 = d) (h4 : (T.next u ⟨d, hd_⟩).1 = e) :
    T.graph.neighborSet u ⊆ S :=
  T.nset_sub (by omega) (hd u) ⟨a, ha⟩ S
    (T.oStep ha hb h1 hm.1 (T.oStep hb hc h2 hm.2.1
      (T.oStep hc hd_ h3 hm.2.2.1 (T.oStep hd_ he h4 hm.2.2.2.1 (T.o1 he hm.2.2.2.2)))))

/-- **Finite closure of $3$-regular locally cyclic triangulations**: any $3$-regular locally
cyclic triangulation is finite with at most $4$ vertices (realized by the tetrahedron). -/
theorem not_infinite_of_degree_eq_three (hdeg : ∀ v : V, (T.graph.neighborSet v).ncard = 3) :
    Finite V ∧ Nat.card V ≤ 4 := by
  classical
  obtain ⟨v₀, v₁, v₂, v₃, hv₁, hv₂, hv₃, h12, h23, h012, h023, h21, h02, h32, h03⟩ :=
    T.seed_fan fun v ↦ by rw [hdeg v]; omega
  have hp := T.next_it_ncard (hdeg v₀) ⟨v₁, hv₁⟩
  rw [T.itStep hv₂ h012, T.itStep hv₃ h023] at hp
  obtain ⟨h31, _, h13, h013⟩ := T.wrapTri hv₃ hp
  let L : List V := [v₀, v₁, v₂, v₃]
  let S := (L.toFinset : Set V)
  obtain ⟨mv₀, mv₁, mv₂, mv₃⟩ : v₀ ∈ S ∧ v₁ ∈ S ∧ v₂ ∈ S ∧ v₃ ∈ S := by simp [S, L]
  exact T.finite_closed L v₀ (by simp [L]) fun u hu ↦ by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [closed3 T hdeg S hv₁ hv₂ hv₃ ⟨mv₁, mv₂, mv₃⟩ h012 h023,
      closed3 T hdeg S h12 hv₁.symm h31.symm ⟨mv₂, mv₀, mv₃⟩ h21 h013,
      closed3 T hdeg S h23 hv₂.symm h12.symm ⟨mv₃, mv₀, mv₁⟩ h32 h02,
      closed3 T hdeg S h31 hv₃.symm h23.symm ⟨mv₁, mv₀, mv₂⟩ h13 h03]

/-- **Finite closure of $4$-regular locally cyclic triangulations**: any $4$-regular locally
cyclic triangulation is finite with at most $6$ vertices (realized by the octahedron). -/
theorem not_infinite_of_degree_eq_four (hdeg : ∀ v : V, (T.graph.neighborSet v).ncard = 4) :
    Finite V ∧ Nat.card V ≤ 6 := by
  classical
  obtain ⟨v₀, v₁, v₂, v₃, hv₁, hv₂, hv₃, h12, h23, r01, r02, r21, r021, r32, r032⟩ :=
    T.seed_fan fun v ↦ by rw [hdeg v]; omega
  let tc := @triClose V T
  let f4 := @step4 V T
  let v₄ := (T.next v₀ ⟨v₃, hv₃⟩).1
  obtain ⟨h34, hv₄, r43, r043⟩ := tc hv₃ rfl
  obtain ⟨h41, _, r14, r014⟩ := f4 (hdeg _) hv₁ hv₂ hv₃ hv₄ r01 r02 rfl
  let v₅ := (T.next v₁ ⟨v₄, h41.symm⟩).1
  obtain ⟨h45, h15, r54, r51⟩ := tc h41.symm rfl
  obtain ⟨h52, _, r25, r215⟩ := f4 (hdeg _) h12 hv₁.symm h41.symm h15 r21 r014 rfl
  obtain ⟨h53, _, r35, r325⟩ := f4 (hdeg _) h23 hv₂.symm h12.symm h52.symm r32 r021 r215
  obtain ⟨h54, _, r45, r435⟩ := f4 (hdeg _) h34 hv₃.symm h23.symm h53.symm r43 r032 r325
  let L : List V := [v₀, v₁, v₂, v₃, v₄, v₅]
  let S := (L.toFinset : Set V)
  let c4 := @closed4 V T hdeg S
  obtain ⟨mv₀, mv₁, mv₂, mv₃, mv₄, mv₅⟩ :
      v₀ ∈ S ∧ v₁ ∈ S ∧ v₂ ∈ S ∧ v₃ ∈ S ∧ v₄ ∈ S ∧ v₅ ∈ S := by simp [S, L]
  exact T.finite_closed L v₀ (by simp [L]) fun u hu ↦ by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [c4 hv₁ hv₂ hv₃ hv₄ ⟨mv₁, mv₂, mv₃, mv₄⟩ r01 r02 rfl,
      c4 h12 hv₁.symm h41.symm h15 ⟨mv₂, mv₀, mv₄, mv₅⟩ r21 r014 rfl,
      c4 h23 hv₂.symm h12.symm h52.symm ⟨mv₃, mv₀, mv₁, mv₅⟩ r32 r021 r215,
      c4 h34 hv₃.symm h23.symm h53.symm ⟨mv₄, mv₀, mv₂, mv₅⟩ r43 r032 r325,
      c4 h41 hv₄.symm h34.symm h54.symm ⟨mv₁, mv₀, mv₃, mv₅⟩ r14 r043 r435,
      c4 h15.symm h45.symm h53 h52 ⟨mv₁, mv₄, mv₃, mv₂⟩ r51 r45 r35]

/-- **Finite closure of $5$-regular locally cyclic triangulations**: any $5$-regular locally
cyclic triangulation is finite with at most $12$ vertices (realized by the icosahedron). -/
theorem not_infinite_of_degree_eq_five (hdeg : ∀ v : V, (T.graph.neighborSet v).ncard = 5) :
    Finite V ∧ Nat.card V ≤ 12 := by
  classical
  obtain ⟨v₀, v₁, v₂, v₃, hv₁, hv₂, hv₃, h12, h23, r01, r02, r21, r021, r32, r032⟩ :=
    T.seed_fan fun v ↦ by rw [hdeg v]; omega
  let tc := @triClose V T
  let fg := @gap5 V T
  let fs := @step5 V T
  let v₄ := (T.next v₀ ⟨v₃, hv₃⟩).1
  obtain ⟨h34, hv₄, r43, r043⟩ := tc hv₃ rfl
  let v₅ := (T.next v₀ ⟨v₄, hv₄⟩).1
  obtain ⟨h45, hv₅, r54, r054⟩ := tc hv₄ rfl
  obtain ⟨h51, _, r15, r015⟩ := fs (hdeg _) hv₁ hv₂ hv₃ hv₄ hv₅ r01 r02 rfl rfl
  let w₁ := (T.next v₁ ⟨v₅, h51.symm⟩).1
  let w₂ := (T.next v₂ ⟨v₁, h12.symm⟩).1
  let w₃ := (T.next v₃ ⟨v₂, h23.symm⟩).1
  let w₄ := (T.next v₄ ⟨v₃, h34.symm⟩).1
  let w₅ := (T.next v₅ ⟨v₄, h45.symm⟩).1
  obtain ⟨h5w1, h1w1, u15, u1⟩ := tc h51.symm rfl
  obtain ⟨h1w2, h2w2, u21, u2⟩ := tc h12.symm rfl
  obtain ⟨h2w3, h3w3, u32, u3⟩ := tc h23.symm rfl
  obtain ⟨h3w4, h4w4, u43, u4⟩ := tc h34.symm rfl
  obtain ⟨h4w5, h5w5, u54, u5⟩ := tc h45.symm rfl
  obtain ⟨k1, g1, j1, f1⟩ := fg (hdeg _) h12 hv₁.symm h51.symm h1w1 h1w2 r21 r015 rfl u21
  obtain ⟨k2, g2, j2, f2⟩ := fg (hdeg _) h23 hv₂.symm h12.symm h2w2 h2w3 r32 r021 rfl u32
  obtain ⟨k3, g3, j3, f3⟩ := fg (hdeg _) h34 hv₃.symm h23.symm h3w3 h3w4 r43 r032 rfl u43
  obtain ⟨k4, g4, j4, f4⟩ := fg (hdeg _) h45 hv₄.symm h34.symm h4w4 h4w5 r54 r043 rfl u54
  obtain ⟨k5, g5, j5, f5⟩ := fg (hdeg _) h51 hv₅.symm h45.symm h5w5 h5w1 r15 r054 rfl u15
  let v₁₁ := (T.next w₁ ⟨w₅, k5.symm⟩).1
  obtain ⟨hw5, hw1, b5, b1⟩ := tc k5.symm rfl
  obtain ⟨e2, p2, s2, q2⟩ := fs (hdeg _) k1 h1w1.symm h5w1.symm k5.symm hw1 j1 u1 f5 rfl
  obtain ⟨e3, p3, s3, q3⟩ := fs (hdeg _) k2 h2w2.symm h1w2.symm k1.symm e2.symm j2 u2 f1 q2
  obtain ⟨e4, p4, s4, q4⟩ := fs (hdeg _) k3 h3w3.symm h2w3.symm k2.symm e3.symm j3 u3 f2 q3
  obtain ⟨e5, p5, s5, q5⟩ := fs (hdeg _) k4 h4w4.symm h3w4.symm k3.symm e4.symm j4 u4 f3 q4
  let L : List V := [v₀, v₁, v₂, v₃, v₄, v₅, w₁, w₂, w₃, w₄, w₅, v₁₁]
  let S := (L.toFinset : Set V)
  let k := @closed5 V T hdeg S
  obtain ⟨mv₀, mv₁, mv₂, mv₃, mv₄, mv₅, mw₁, mw₂, mw₃, mw₄, mw₅, mv₁₁⟩ :
      v₀ ∈ S ∧ v₁ ∈ S ∧ v₂ ∈ S ∧ v₃ ∈ S ∧ v₄ ∈ S ∧ v₅ ∈ S ∧
      w₁ ∈ S ∧ w₂ ∈ S ∧ w₃ ∈ S ∧ w₄ ∈ S ∧ w₅ ∈ S ∧ v₁₁ ∈ S := by simp [S, L]
  exact T.finite_closed L v₀ (by simp [L]) fun u hu ↦ by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [k hv₁ hv₂ hv₃ hv₄ hv₅ ⟨mv₁, mv₂, mv₃, mv₄, mv₅⟩ r01 r02 rfl rfl,
      k h12 hv₁.symm h51.symm h1w1 h1w2 ⟨mv₂, mv₀, mv₅, mw₁, mw₂⟩ r21 r015 rfl g1,
      k h23 hv₂.symm h12.symm h2w2 h2w3 ⟨mv₃, mv₀, mv₁, mw₂, mw₃⟩ r32 r021 rfl g2,
      k h34 hv₃.symm h23.symm h3w3 h3w4 ⟨mv₄, mv₀, mv₂, mw₃, mw₄⟩ r43 r032 rfl g3,
      k h45 hv₄.symm h34.symm h4w4 h4w5 ⟨mv₅, mv₀, mv₃, mw₄, mw₅⟩ r54 r043 rfl g4,
      k h51 hv₅.symm h45.symm h5w5 h5w1 ⟨mv₁, mv₀, mv₄, mw₅, mw₁⟩ r15 r054 rfl g5,
      k k1 h1w1.symm h5w1.symm k5.symm hw1 ⟨mw₂, mv₁, mv₅, mw₅, mv₁₁⟩ j1 u1 f5 rfl,
      k k2 h2w2.symm h1w2.symm k1.symm e2.symm ⟨mw₃, mv₂, mv₁, mw₁, mv₁₁⟩ j2 u2 f1 q2,
      k k3 h3w3.symm h2w3.symm k2.symm e3.symm ⟨mw₄, mv₃, mv₂, mw₂, mv₁₁⟩ j3 u3 f2 q3,
      k k4 h4w4.symm h3w4.symm k3.symm e4.symm ⟨mw₅, mv₄, mv₃, mw₃, mv₁₁⟩ j4 u4 f3 q4,
      k k5 h5w5.symm h4w5.symm k4.symm e5.symm ⟨mw₁, mv₅, mv₄, mw₄, mv₁₁⟩ j5 u5 f4 q5,
      k hw1.symm hw5.symm e4 e3 e2 ⟨mw₁, mw₅, mw₄, mw₃, mw₂⟩ b1 s5 s4 s3]

end LocallyCyclicTriangulation

end CombinatorialTriangulation

end

end PaperLib
