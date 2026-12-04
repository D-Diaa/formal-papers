module

public import PaperLib.Combinatorics.SimpleGraph.DiskTriangulation.Basic
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic

/-!
# Induced Boundary-Containing Submaps, Corner-Fan Decomposition, and Witnesses

Develops induced boundary-containing submap face decompositions, submap shoelace cancellation,
corner-fan decompositions of non-triangle bounded subfaces, and concrete `[Nontrivial]` witnesses
for `PaperLib.DiskTriangulationComplex`:

* **Induced boundary-containing submap**: `boundaryComponent`, `facesIn`,
  `faces_sdiff_facesIn_nonempty`, `card_facesIn_lt_card_faces`, `SubDart`, `subAlpha`, `subRho`,
  `subPhi`, `BoundedSubFace`, `BoundedSubFace.three_le_len`, and `faceToBoundedSubFace`.
* **Submap shoelace and corner-fan theorems**: `sum_boundedSubFace_shoelace_eq_boundary`,
  `sum_nonFace_boundedSubFace_shoelace_eq_sum_sdiff`, and `exists_corner_fan_of_notMem_range`.
* **Concrete witnesses**: `singleTriangle`, `singleTriangleRotated`, `instNontrivialThreeThree`,
  `barycentricTriangle`, and `exists_nonFace_boundedSubFace_barycentricTriangle`.

## Main definitions

* `PaperLib.DiskTriangulationComplex.boundaryComponent`,
  `PaperLib.DiskTriangulationComplex.facesIn`, `PaperLib.DiskTriangulationComplex.inSubmap`,
  `PaperLib.DiskTriangulationComplex.SubDart`, `PaperLib.DiskTriangulationComplex.subAlpha`,
  `PaperLib.DiskTriangulationComplex.subRho`, `PaperLib.DiskTriangulationComplex.subPhi`,
  `PaperLib.DiskTriangulationComplex.extSubDart`,
  `PaperLib.DiskTriangulationComplex.BoundedSubFace`,
  `PaperLib.DiskTriangulationComplex.BoundedSubFace.len`,
  `PaperLib.DiskTriangulationComplex.BoundedSubFace.baseDart`,
  `PaperLib.DiskTriangulationComplex.BoundedSubFace.dartAt`,
  `PaperLib.DiskTriangulationComplex.BoundedSubFace.polygon`,
  `PaperLib.DiskTriangulationComplex.faceToBoundedSubFace`: induced boundary-containing submap
  constructions, bounded subfaces, and canonical triangle-face embedding.
* `PaperLib.DiskTriangulationComplex.singleTriangle`,
  `PaperLib.DiskTriangulationComplex.singleTriangleRotated`,
  `PaperLib.DiskTriangulationComplex.barycentricTriangle`: concrete disk triangulation
  witnesses.

## Main results

* `PaperLib.DiskTriangulationComplex.faces_sdiff_facesIn_nonempty`,
  `PaperLib.DiskTriangulationComplex.card_facesIn_lt_card_faces`: proper submap face omission and
  strict face-count inequality.
* `PaperLib.DiskTriangulationComplex.BoundedSubFace.three_le_len`: every bounded subface has
  length at least $3$.
* `PaperLib.DiskTriangulationComplex.sum_boundedSubFace_shoelace_eq_boundary`,
  `PaperLib.DiskTriangulationComplex.sum_nonFace_boundedSubFace_shoelace_eq_sum_sdiff`: submap
  shoelace cancellation and subtraction identities.
* `PaperLib.DiskTriangulationComplex.exists_corner_fan_of_notMem_range`: corner-fan
  decomposition at every corner of a non-triangle bounded subface.
* `PaperLib.DiskTriangulationComplex.exists_nonFace_boundedSubFace_barycentricTriangle`:
  active submap witness on the barycentric $3$-triangle subdivision.

## References

* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press (2001),
  DOI `10.56021/9780801866890`, ISBN `978-0-8018-6689-0`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Springer (2004),
  DOI `10.1007/978-3-540-38361-1`.
* W. T. Tutte, *A Census of Planar Triangulations*, Canadian Journal of Mathematics (1962),
  DOI `10.4153/cjm-1962-002-9`.
* W. T. Tutte, *A Census of Planar Maps*, Canadian Journal of Mathematics (1963),
  DOI `10.4153/cjm-1963-029-x`.
* C. P. Bonnington and C. H. C. Little, *The Foundations of Topological Graph Theory*,
  Springer (1995), DOI `10.1007/978-1-4612-2540-9`.
* G. Schaeffer, *Bijective Census and Random Generation of Eulerian Planar Maps with Prescribed
  Vertex Degrees*, The Electronic Journal of Combinatorics (1997), DOI `10.37236/1305`.
-/

namespace PaperLib

public section

open Equiv Equiv.Perm

namespace DiskTriangulationComplex

variable {n N : ℕ}

/-! ### Section 1: Induced Boundary-Containing Submap Face and Corner-Fan Decomposition -/

section Submap

variable (K : DiskTriangulationComplex n N)

/-- The connected component of the induced subgraph of `K.graph` on `S` containing boundary vertex
$0$. -/
@[expose]
noncomputable def boundaryComponent (S : Finset (Fin N)) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun u ↦
    ∃ (h0 : K.boundaryVertex ⟨0, by have := K.three_le_n; omega⟩ ∈ S) (hu : u ∈ S),
      (K.graph.induce (S : Set (Fin N))).Reachable
        ⟨K.boundaryVertex ⟨0, by have := K.three_le_n; omega⟩, h0⟩ ⟨u, hu⟩)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.boundaryComponent`. -/
lemma boundaryComponent_def (S : Finset (Fin N)) :
    K.boundaryComponent S =
      @Finset.filter (Fin N) (fun u ↦
        ∃ (h0 : K.boundaryVertex ⟨0, by have := K.three_le_n; omega⟩ ∈ S) (hu : u ∈ S),
          (K.graph.induce (S : Set (Fin N))).Reachable
            ⟨K.boundaryVertex ⟨0, by have := K.three_le_n; omega⟩, h0⟩ ⟨u, hu⟩)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `PaperLib.DiskTriangulationComplex.boundaryComponent`. -/
lemma mem_boundaryComponent_iff {S : Finset (Fin N)} {u : Fin N} :
    u ∈ K.boundaryComponent S ↔
      ∃ (h0 : K.boundaryVertex ⟨0, by have := K.three_le_n; omega⟩ ∈ S) (hu : u ∈ S),
        (K.graph.induce (S : Set (Fin N))).Reachable
          ⟨K.boundaryVertex ⟨0, by have := K.three_le_n; omega⟩, h0⟩ ⟨u, hu⟩ := by
  rw [boundaryComponent_def]; simp

/-- `K.boundaryComponent S` is contained in `S`. -/
lemma boundaryComponent_subset (S : Finset (Fin N)) : K.boundaryComponent S ⊆ S :=
  fun _ hu ↦ (K.mem_boundaryComponent_iff.mp hu).2.1

/-- If `S` contains all boundary vertices of `K`, then so does `K.boundaryComponent S`. -/
lemma boundaryVertex_mem_boundaryComponent {S : Finset (Fin N)}
    (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S) (i : Fin n) :
    K.boundaryVertex i ∈ K.boundaryComponent S := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact K.mem_boundaryComponent_iff.mpr ⟨hS _, hS _, .refl _⟩
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    obtain ⟨h0, _, hreach⟩ := K.mem_boundaryComponent_iff.mp (ih hm')
    refine K.mem_boundaryComponent_iff.mpr ⟨h0, hS _, hreach.trans ?_⟩
    have hrot : finRotate n ⟨m, hm'⟩ = ⟨m + 1, hm⟩ :=
      Fin.ext (by rw [finRotate_val_eq]; simp [Nat.ne_of_lt hm])
    have hadj : K.graph.Adj (K.boundaryVertex ⟨m, hm'⟩) (K.boundaryVertex ⟨m + 1, hm⟩) := by
      rw [K.graph_adj_iff, ← hrot]; exact Or.inl (K.boundary_mem_face ⟨m, hm'⟩)
    exact SimpleGraph.Adj.reachable hadj

/-- **Isolation property**: if `u ∈ K.boundaryComponent S` is joined by a dart to
`w ∉ K.boundaryComponent S`, then `w ∉ S`. -/
lemma not_mem_of_isDart_boundaryComponent {S : Finset (Fin N)} {u w : Fin N}
    (hu : u ∈ K.boundaryComponent S) (hd : K.IsDart u w)
    (hw : w ∉ K.boundaryComponent S) : w ∉ S := fun hwS ↦ by
  obtain ⟨h0, huS, hreach⟩ := K.mem_boundaryComponent_iff.mp hu
  have hadj : (K.graph.induce (S : Set (Fin N))).Adj ⟨u, huS⟩ ⟨w, hwS⟩ := K.graph_adj_iff.mpr hd
  exact hw (K.mem_boundaryComponent_iff.mpr ⟨h0, hwS, hreach.trans hadj.reachable⟩)

/-- Triangles of `K` whose three vertices all lie in `A`. -/
@[expose]
def facesIn (A : Finset (Fin N)) : Finset (Fin N × Fin N × Fin N) :=
  K.faces.filter fun t ↦ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.facesIn`. -/
lemma facesIn_def (A : Finset (Fin N)) :
    K.facesIn A = K.faces.filter fun t ↦ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A := rfl

/-- Membership characterization for `PaperLib.DiskTriangulationComplex.facesIn`. -/
@[grind =]
lemma mem_facesIn_iff {A : Finset (Fin N)} {t : Fin N × Fin N × Fin N} :
    t ∈ K.facesIn A ↔ t ∈ K.faces ∧ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A := by
  rw [facesIn_def]; simp

/-- Any triangle in `K.facesIn A` belongs to `K.faces`. -/
lemma mem_facesIn_mem_faces {A : Finset (Fin N)} {t : Fin N × Fin N × Fin N}
    (ht : t ∈ K.facesIn A) : t ∈ K.faces :=
  (K.mem_facesIn_iff.mp ht).1

/-- The first vertex of any triangle in `K.facesIn A` belongs to `A`. -/
lemma mem_facesIn_fst {A : Finset (Fin N)} {t : Fin N × Fin N × Fin N}
    (ht : t ∈ K.facesIn A) : t.1 ∈ A :=
  (K.mem_facesIn_iff.mp ht).2.1

/-- The second vertex of any triangle in `K.facesIn A` belongs to `A`. -/
lemma mem_facesIn_snd_fst {A : Finset (Fin N)} {t : Fin N × Fin N × Fin N}
    (ht : t ∈ K.facesIn A) : t.2.1 ∈ A :=
  (K.mem_facesIn_iff.mp ht).2.2.1

/-- The third vertex of any triangle in `K.facesIn A` belongs to `A`. -/
lemma mem_facesIn_snd_snd {A : Finset (Fin N)} {t : Fin N × Fin N × Fin N}
    (ht : t ∈ K.facesIn A) : t.2.2 ∈ A :=
  (K.mem_facesIn_iff.mp ht).2.2.2

private lemma exists_cross_edge_of_walk (K : DiskTriangulationComplex n N) {A : Finset (Fin N)} :
    ∀ {u v : Fin N}, K.graph.Walk u v → u ∈ A → v ∉ A →
      ∃ a b : Fin N, a ∈ A ∧ b ∉ A ∧ K.IsDart a b
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons hadj p, hu, hv => by
    rename_i w
    by_cases hw : w ∈ A
    · exact exists_cross_edge_of_walk K p hw hv
    · exact ⟨u, w, hu, hw, K.graph_adj_iff.mp hadj⟩

/-- If `S ≠ Finset.univ` contains the boundary, then at least one face of `K` is omitted from
`K.facesIn (K.boundaryComponent S)`. -/
theorem faces_sdiff_facesIn_nonempty {S : Finset (Fin N)}
    (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S) (hne : S ≠ Finset.univ) :
    (K.faces \ K.facesIn (K.boundaryComponent S)).Nonempty := by
  have ⟨x, hxS⟩ : ∃ x : Fin N, x ∉ S := by
    by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
  have hxV : x ∉ K.boundaryComponent S := fun h ↦ hxS (K.boundaryComponent_subset S h)
  have h0 : 0 < n := by have := K.three_le_n; omega
  obtain ⟨p⟩ := K.connected (K.boundaryVertex ⟨0, h0⟩) x
  obtain ⟨a, b, _, hb, hab⟩ :=
    exists_cross_edge_of_walk K p (K.boundaryVertex_mem_boundaryComponent hS ⟨0, h0⟩) hxV
  rcases hab with ⟨c, hc⟩ | ⟨i, _, rfl⟩
  · rcases hc with hc | hc | hc
    · exact ⟨(a, b, c), Finset.mem_sdiff.mpr ⟨hc, by simp [mem_facesIn_iff, hb]⟩⟩
    · exact ⟨(b, c, a), Finset.mem_sdiff.mpr ⟨hc, by simp [mem_facesIn_iff, hb]⟩⟩
    · exact ⟨(c, a, b), Finset.mem_sdiff.mpr ⟨hc, by simp [mem_facesIn_iff, hb]⟩⟩
  · exact absurd (K.boundaryVertex_mem_boundaryComponent hS i) hb

/-- If `S ≠ Finset.univ` contains the boundary, then `K.facesIn (K.boundaryComponent S)` has
strictly fewer triangles than `K.faces`. -/
theorem card_facesIn_lt_card_faces {S : Finset (Fin N)}
    (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S) (hne : S ≠ Finset.univ) :
    (K.facesIn (K.boundaryComponent S)).card < K.faces.card := by
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩)
  obtain ⟨t, ht⟩ := K.faces_sdiff_facesIn_nonempty hS hne
  rw [h, Finset.sdiff_self] at ht; exact Finset.notMem_empty t ht

/-- Predicate selecting darts whose endpoints both lie in `K.boundaryComponent S`. -/
abbrev inSubmap (S : Finset (Fin N)) (d : K.Dart) : Prop :=
  d.tail ∈ K.boundaryComponent S ∧ d.head ∈ K.boundaryComponent S

/-- Darts of the induced boundary-containing submap on `K.boundaryComponent S`. -/
abbrev SubDart (S : Finset (Fin N)) : Type := {d : K.Dart // K.inSubmap S d}

/-- `Fintype` instance on `K.SubDart S` as a subtype of the finite type `K.Dart`. -/
noncomputable instance instFintypeSubDart (S : Finset (Fin N)) : Fintype (K.SubDart S) := by
  classical exact inferInstance

/-- Dart reversal involution restricted to `K.SubDart S`. -/
@[expose]
noncomputable def subAlpha (S : Finset (Fin N)) : Perm (K.SubDart S) where
  toFun d := ⟨K.alpha d.1, d.2.2, d.2.1⟩
  invFun d := ⟨K.alpha d.1, d.2.2, d.2.1⟩
  left_inv d := Subtype.ext (K.alpha_alpha d.1)
  right_inv d := Subtype.ext (K.alpha_alpha d.1)

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.subAlpha`. -/
lemma subAlpha_def (S : Finset (Fin N)) (d : K.SubDart S) :
    K.subAlpha S d = ⟨K.alpha d.1, d.2.2, d.2.1⟩ := rfl

/-- Underlying dart of `PaperLib.DiskTriangulationComplex.subAlpha`. -/
@[simp, grind =] lemma subAlpha_val (S : Finset (Fin N)) (d : K.SubDart S) :
    (K.subAlpha S d).1 = K.alpha d.1 := rfl

/-- Induced vertex-rotation permutation on `K.SubDart S`, defined as the first-return permutation
of `K.rho` to `K.inSubmap S`. -/
@[expose]
noncomputable def subRho (S : Finset (Fin N)) : Perm (K.SubDart S) :=
  K.rho.firstReturn (K.inSubmap S)

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.subRho`. -/
lemma subRho_def (S : Finset (Fin N)) : K.subRho S = K.rho.firstReturn (K.inSubmap S) := rfl

/-- `PaperLib.DiskTriangulationComplex.subRho` preserves the tail vertex of every submap dart. -/
@[simp, grind =] lemma subRho_tail (S : Finset (Fin N)) (d : K.SubDart S) :
    (K.subRho S d).1.tail = d.1.tail := by
  rw [subRho_def, Equiv.Perm.coe_firstReturn_apply, K.rho_pow_tail]

/-- Induced face permutation on `K.SubDart S`: `K.subPhi S := K.subRho S * K.subAlpha S`. -/
@[expose]
noncomputable def subPhi (S : Finset (Fin N)) : Perm (K.SubDart S) :=
  K.subRho S * K.subAlpha S

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.subPhi`. -/
lemma subPhi_def (S : Finset (Fin N)) : K.subPhi S = K.subRho S * K.subAlpha S := rfl

/-- The tail of `K.subPhi S d` equals the head of `d`. -/
@[simp, grind =] lemma subPhi_tail (S : Finset (Fin N)) (d : K.SubDart S) :
    (K.subPhi S d).1.tail = d.1.head := by
  rw [subPhi_def, Perm.mul_apply, K.subRho_tail, K.subAlpha_val, K.alpha_tail]

/-- Exterior boundary dart `(v_{i+1}, v_i)` lifted into `K.SubDart S`. -/
@[expose]
noncomputable def extSubDart {S : Finset (Fin N)}
    (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S) (i : Fin n) : K.SubDart S :=
  ⟨⟨K.boundaryVertex (finRotate n i), K.boundaryVertex i, Or.inr ⟨i, rfl, rfl⟩⟩,
    K.boundaryVertex_mem_boundaryComponent hS (finRotate n i),
    K.boundaryVertex_mem_boundaryComponent hS i⟩

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.extSubDart`. -/
lemma extSubDart_def {S : Finset (Fin N)}
    (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S) (i : Fin n) :
    K.extSubDart hS i =
      ⟨⟨K.boundaryVertex (finRotate n i), K.boundaryVertex i, Or.inr ⟨i, rfl, rfl⟩⟩,
        K.boundaryVertex_mem_boundaryComponent hS (finRotate n i),
        K.boundaryVertex_mem_boundaryComponent hS i⟩ := rfl

/-- On exterior boundary darts, `K.subPhi S` advances clockwise around the boundary $n$-gon. -/
lemma subPhi_extSubDart {S : Finset (Fin N)}
    (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S) (i : Fin n) :
    K.subPhi S (K.extSubDart hS i) = K.extSubDart hS ((finRotate n).symm i) := by
  rw [subPhi_def, Perm.mul_apply, subRho_def]
  have hrho : K.rho (K.subAlpha S (K.extSubDart hS i)).1 =
      (K.extSubDart hS ((finRotate n).symm i)).1 := by
    have hprod : (K.rho (K.subAlpha S (K.extSubDart hS i)).1).toProd =
        ((K.extSubDart hS ((finRotate n).symm i)).1).toProd := by
      rw [K.rho_toProd, K.subAlpha_val, K.alpha_toProd]
      change rawFaceStep K.faces K.n_le_N
        (K.boundaryVertex (finRotate n i), K.boundaryVertex i) =
        (K.boundaryVertex (finRotate n ((finRotate n).symm i)),
          K.boundaryVertex ((finRotate n).symm i))
      rw [K.rawFaceStep_exterior i, (finRotate n).apply_symm_apply]
    exact Dart.ext (congrArg Prod.fst hprod) (congrArg Prod.snd hprod)
  have hin : K.inSubmap S (K.rho (K.subAlpha S (K.extSubDart hS i)).1) :=
    hrho.symm ▸ (K.extSubDart hS ((finRotate n).symm i)).2
  rw [K.rho.firstReturn_apply_of_apply (K.inSubmap S) hin]; exact Subtype.ext hrho

/-- Every exterior dart in `K.SubDart S` is invariant under `K.subPhi S`. -/
lemma isExterior_subPhi_iff {S : Finset (Fin N)}
    (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S) (d : K.SubDart S) :
    K.IsExterior (K.subPhi S d).1.tail (K.subPhi S d).1.head ↔ K.IsExterior d.1.tail d.1.head := by
  constructor
  · rintro ⟨i, hi1, hi2⟩
    have hd_eq : K.subPhi S d = K.extSubDart hS i := Subtype.ext (Dart.ext hi1 hi2)
    have hd : d = K.extSubDart hS (finRotate n i) :=
      (K.subPhi S).injective (by rw [hd_eq, K.subPhi_extSubDart hS, (finRotate n).symm_apply_apply])
    rw [hd]; exact ⟨finRotate n i, rfl, rfl⟩
  · rintro ⟨i, hi1, hi2⟩
    have hd : d = K.extSubDart hS i := Subtype.ext (Dart.ext hi1 hi2)
    rw [hd, K.subPhi_extSubDart hS]; exact ⟨(finRotate n).symm i, rfl, rfl⟩

/-- A bounded face of the induced boundary-containing submap on `K.boundaryComponent S`: an
orbit of `K.subPhi S` whose darts are all interior darts of `K`. -/
abbrev BoundedSubFace (S : Finset (Fin N)) : Type :=
  {O : Finset (K.SubDart S) //
    O ∈ (K.subPhi S).orbitsFinset ∧ ∀ d ∈ O, K.IsInteriorDart d.1.tail d.1.head}

/-- `Fintype` instance on `K.BoundedSubFace S` as a subtype of `Finset (K.SubDart S)`. -/
noncomputable instance instFintypeBoundedSubFace (S : Finset (Fin N)) :
    Fintype (K.BoundedSubFace S) := by
  classical exact inferInstance

namespace BoundedSubFace

variable {K} {S : Finset (Fin N)}

/-- The number of directed darts (vertices) around a bounded subface `f`. -/
@[expose]
noncomputable def len (f : K.BoundedSubFace S) : ℕ := f.1.card

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.BoundedSubFace.len`. -/
lemma len_def (f : K.BoundedSubFace S) : f.len = f.1.card := rfl

/-- Every bounded subface orbit is nonempty. -/
lemma nonempty (f : K.BoundedSubFace S) : f.1.Nonempty := by
  obtain ⟨d, hd⟩ := Equiv.Perm.mem_orbitsFinset.mp f.2.1
  rw [← hd]; exact (K.subPhi S).permOrbit_nonempty d

/-- Canonical chosen base dart of a bounded subface `f`. -/
@[expose]
noncomputable def baseDart (f : K.BoundedSubFace S) : K.SubDart S := f.nonempty.choose

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.BoundedSubFace.baseDart`. -/
lemma baseDart_def (f : K.BoundedSubFace S) : f.baseDart = f.nonempty.choose := rfl

/-- The chosen base dart of a bounded subface `f` belongs to its dart orbit `f.1`. -/
lemma baseDart_mem (f : K.BoundedSubFace S) : f.baseDart ∈ f.1 := f.nonempty.choose_spec

/-- The `K.subPhi S`-orbit of `f.baseDart` equals `f.1`. -/
lemma orbit_baseDart (f : K.BoundedSubFace S) : (K.subPhi S).permOrbit f.baseDart = f.1 := by
  obtain ⟨d, hd⟩ := Equiv.Perm.mem_orbitsFinset.mp f.2.1
  rw [← hd]
  exact Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr
    (Equiv.Perm.mem_permOrbit.mp (hd ▸ f.baseDart_mem)).symm

/-- The minimal period of `f.baseDart` under `K.subPhi S` equals `f.len`. -/
lemma minimalPeriod_baseDart (f : K.BoundedSubFace S) :
    Function.minimalPeriod (K.subPhi S) f.baseDart = f.len := by
  classical
  have h1 := Equiv.Perm.card_orbitSet_eq_minimalPeriod (K.subPhi S) f.baseDart
  have heq : Fintype.card ((K.subPhi S).orbitSet f.baseDart) = Fintype.card f.1 :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by
      rw [← f.orbit_baseDart, Equiv.Perm.mem_orbitSet_iff, Equiv.Perm.mem_permOrbit])
  rw [← h1, heq, Fintype.card_coe]; rfl

/-- The $j$-th directed dart along the boundary cycle of `f`. -/
@[expose]
noncomputable def dartAt (f : K.BoundedSubFace S) (j : Fin f.len) : K.SubDart S :=
  ((K.subPhi S) ^ j.1) f.baseDart

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.BoundedSubFace.dartAt`. -/
lemma dartAt_def (f : K.BoundedSubFace S) (j : Fin f.len) :
    f.dartAt j = ((K.subPhi S) ^ j.1) f.baseDart := rfl

/-- Every indexed dart `f.dartAt j` belongs to the dart orbit `f.1`. -/
lemma dartAt_mem (f : K.BoundedSubFace S) (j : Fin f.len) : f.dartAt j ∈ f.1 := by
  rw [← f.orbit_baseDart, dartAt_def]
  exact (K.subPhi S).pow_apply_mem_permOrbit ((K.subPhi S).self_mem_permOrbit f.baseDart) j.1

/-- Advancing the index by `finRotate f.len` applies `K.subPhi S` to `f.dartAt`. -/
lemma dartAt_finRotate (f : K.BoundedSubFace S) (j : Fin f.len) :
    f.dartAt (finRotate f.len j) = K.subPhi S (f.dartAt j) := by
  rw [dartAt_def, dartAt_def, finRotate_val_eq]
  split_ifs with h
  · rw [pow_zero, Perm.one_apply, ← Perm.mul_apply, ← pow_succ', h,
      ← f.minimalPeriod_baseDart, Equiv.Perm.pow_minimalPeriod]
  · rw [pow_succ', Perm.mul_apply]

/-- The cyclic vertex polygon of a bounded subface `f`. -/
@[expose]
noncomputable def polygon (f : K.BoundedSubFace S) : Polygon (Fin N) f.len :=
  ⟨fun j ↦ (f.dartAt j).1.tail⟩

/-- Definitional unfolding of `PaperLib.DiskTriangulationComplex.BoundedSubFace.polygon`. -/
lemma polygon_def (f : K.BoundedSubFace S) : f.polygon = ⟨fun j ↦ (f.dartAt j).1.tail⟩ := rfl

/-- Vertex evaluation of `PaperLib.DiskTriangulationComplex.BoundedSubFace.polygon`. -/
lemma polygon_apply (f : K.BoundedSubFace S) (j : Fin f.len) :
    f.polygon j = (f.dartAt j).1.tail := rfl

/-- Every vertex of `f.polygon` lies in `K.boundaryComponent S`. -/
lemma polygon_mem_boundaryComponent (f : K.BoundedSubFace S) (j : Fin f.len) :
    f.polygon j ∈ K.boundaryComponent S := (f.dartAt j).2.1

/-- Every vertex of `f.polygon` lies in `S`. -/
lemma polygon_mem (f : K.BoundedSubFace S) (j : Fin f.len) : f.polygon j ∈ S :=
  K.boundaryComponent_subset S (f.polygon_mem_boundaryComponent j)

/-- The next vertex along `f.polygon` equals the head of `f.dartAt j`. -/
lemma polygon_finRotate (f : K.BoundedSubFace S) (j : Fin f.len) :
    f.polygon (finRotate f.len j) = (f.dartAt j).1.head := by
  rw [polygon_apply, f.dartAt_finRotate, K.subPhi_tail]

/-- Bijection between `Fin f.len` and the darts of `f.1`. -/
lemma dartAt_bij (f : K.BoundedSubFace S) :
    Set.BijOn f.dartAt (Finset.univ : Finset (Fin f.len)) f.1 := by
  refine ⟨fun j _ ↦ f.dartAt_mem j, fun i _ j _ hEq ↦ Fin.ext ?_, fun d hd ↦ ?_⟩
  · have hdvd : (Function.minimalPeriod (K.subPhi S) f.baseDart : ℤ) ∣ ((i.1 : ℤ) - (j.1 : ℤ)) :=
      (Equiv.Perm.zpow_eq_zpow_iff_minimalPeriod_dvd (K.subPhi S) f.baseDart i.1 j.1).mp
        (by simpa [dartAt_def] using hEq)
    rw [f.minimalPeriod_baseDart] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hi : (i.1 : ℤ) < f.len := Int.ofNat_lt.mpr i.2
    have hj : (j.1 : ℤ) < f.len := Int.ofNat_lt.mpr j.2
    have hc0 : c = 0 := by nlinarith
    subst hc0; omega
  · have hd' : d ∈ (K.subPhi S).permOrbit f.baseDart := by rw [f.orbit_baseDart]; exact hd
    obtain ⟨m, rfl⟩ := (Equiv.Perm.mem_permOrbit.mp hd').exists_nat_pow_eq
    have hpos : 0 < f.len := Finset.card_pos.mpr f.nonempty
    refine ⟨⟨m % f.len, Nat.mod_lt m hpos⟩, Finset.mem_univ _, ?_⟩
    change ((K.subPhi S) ^ (m % f.len)) f.baseDart = ((K.subPhi S) ^ m) f.baseDart
    rw [← f.minimalPeriod_baseDart]
    simp [Perm.coe_pow]

/-- Every bounded subface of `K.boundaryComponent S` (when `S` contains the boundary) has length
at least $3$. -/
theorem three_le_len {S : Finset (Fin N)}
    (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S) (f : K.BoundedSubFace S) : 3 ≤ f.len := by
  have hpos : 0 < f.len := Finset.card_pos.mpr f.nonempty
  by_contra hlt
  rcases (by omega : f.len = 1 ∨ f.len = 2) with h1 | h2
  · have hfix : K.subPhi S f.baseDart = f.baseDart := by
      have hp := Equiv.Perm.pow_minimalPeriod (K.subPhi S) f.baseDart
      rw [f.minimalPeriod_baseDart, h1, pow_one] at hp; exact hp
    have htail : f.baseDart.1.head = f.baseDart.1.tail := by
      rw [← K.subPhi_tail S f.baseDart, hfix]
    exact K.ne_of_isDart f.baseDart.1.isDart htail.symm
  · set d₁ : K.SubDart S := f.baseDart
    set d₂ : K.SubDart S := K.subPhi S d₁
    have hsq : K.subPhi S d₂ = d₁ := by
      have hp := Equiv.Perm.pow_minimalPeriod (K.subPhi S) d₁
      rw [f.minimalPeriod_baseDart, h2, pow_two, Perm.mul_apply] at hp; exact hp
    have hd2_eq : d₂ = K.subAlpha S d₁ := Subtype.ext (Dart.ext (K.subPhi_tail S d₁)
      (by rw [← K.subPhi_tail S d₂, hsq, K.subAlpha_val, K.alpha_head]))
    have hfix1 : K.subRho S d₁ = d₁ := by
      have h := hsq; rw [hd2_eq, K.subPhi_def, Perm.mul_apply] at h
      rwa [show K.subAlpha S (K.subAlpha S d₁) = d₁ from Subtype.ext (K.alpha_alpha d₁.1)] at h
    have hfix2 : K.subRho S (K.subAlpha S d₁) = K.subAlpha S d₁ := by
      simpa [d₂, K.subPhi_def, Perm.mul_apply] using hd2_eq
    have hdeg : ∀ (a : K.SubDart S), K.subRho S a = a →
        ∀ w ∈ K.boundaryComponent S, K.IsDart a.1.tail w → w = a.1.head :=
      fun a hfix w hw hdw ↦ by
        let e : K.SubDart S := ⟨⟨a.1.tail, w, hdw⟩, a.2.1, hw⟩
        have hsc : (K.subRho S).SameCycle a e := by
          rw [K.subRho_def, Equiv.Perm.sameCycle_firstReturn_iff]
          exact (K.rho_sameCycle_iff a.1 e.1).mpr rfl
        obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
        have hpow : ∀ k : ℕ, ((K.subRho S) ^ k) a = a := fun k ↦ by
          induction k with | zero => rfl | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
        rw [hpow m] at hm; exact (congrArg (fun x : K.SubDart S ↦ x.1.head) hm).symm
    have hwalk : ∀ {a b : S}, (K.graph.induce (S : Set (Fin N))).Walk a b →
        a.1 ∈ ({d₁.1.tail, d₁.1.head} : Finset (Fin N)) →
        b.1 ∈ ({d₁.1.tail, d₁.1.head} : Finset (Fin N)) := fun p ↦ by
      induction p with
      | nil => exact id
      | @cons a c _ hadj _ ih =>
        intro ha; apply ih
        have hda : K.IsDart a.1 c.1 := K.graph_adj_iff.mp hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        have haV : a.1 ∈ K.boundaryComponent S := ha.elim (· ▸ d₁.2.1) (· ▸ d₁.2.2)
        have hcV : c.1 ∈ K.boundaryComponent S := by
          by_contra hcnot; exact K.not_mem_of_isDart_boundaryComponent haV hda hcnot c.2
        rcases ha with ha | ha
        · exact Or.inr (hdeg d₁ hfix1 c.1 hcV (ha ▸ hda))
        · exact Or.inl (hdeg (K.subAlpha S d₁) hfix2 c.1 hcV
            (by rwa [K.subAlpha_val, K.alpha_tail, ← ha]))
    have hlt_card : ({d₁.1.tail, d₁.1.head} : Finset (Fin N)).card <
        (Finset.univ.image K.boundaryVertex).card := by
      rw [Finset.card_image_of_injective _ K.boundaryVertex_injective, Finset.card_univ,
        Fintype.card_fin]
      have := Finset.card_le_two (a := d₁.1.tail) (b := d₁.1.head); have := K.three_le_n; omega
    obtain ⟨x, hximg, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hximg
    obtain ⟨_, _, hreach1⟩ := K.mem_boundaryComponent_iff.mp d₁.2.1
    obtain ⟨_, _, hreachi⟩ :=
      K.mem_boundaryComponent_iff.mp (K.boundaryVertex_mem_boundaryComponent hS i)
    obtain ⟨p⟩ := hreach1.symm.trans hreachi
    exact hxnot (hwalk p (by simp))

end BoundedSubFace

private lemma shoelace_boundedSubFace_eq_sum_dart {R V M P : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]
    {S : Finset (Fin N)} {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0)
    (p₀ : P) (ν : Fin N → P) (f : K.BoundedSubFace S) :
    (f.polygon.map ν).shoelace ω =
      ∑ d ∈ f.1, ω (ν d.1.tail -ᵥ p₀) (ν d.1.head -ᵥ p₀) := by
  rw [(f.polygon.map ν).shoelace_eq_shoelaceAt hω p₀, Polygon.shoelaceAt_def]
  refine Finset.sum_bij (fun (j : Fin f.len) _ ↦ f.dartAt j) (fun j _ ↦ f.dartAt_mem j)
    (fun i _ j _ hEq ↦ f.dartAt_bij.injOn (Finset.mem_univ i) (Finset.mem_univ j) hEq)
    (fun d hd ↦ by obtain ⟨j, hj, rfl⟩ := f.dartAt_bij.surjOn hd; exact ⟨j, hj, rfl⟩)
    (fun j _ ↦ by
      simp only [Polygon.map_apply, BoundedSubFace.polygon_apply, BoundedSubFace.dartAt_finRotate,
        K.subPhi_tail])

/-- **Submap shoelace cancellation**: over any commutative ring $R$ and alternating bilinear form
$\omega$, the sum of `Polygon.shoelace ω` over all bounded subfaces of `K.boundaryComponent S`
equals `Polygon.shoelace ω` of the counterclockwise boundary $n$-gon. -/
theorem sum_boundedSubFace_shoelace_eq_boundary {R V M P : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]
    {S : Finset (Fin N)} (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S)
    {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (ν : Fin N → P) :
    ∑ f : K.BoundedSubFace S, (f.polygon.map ν).shoelace ω =
      (K.boundaryPolygon.map ν).shoelace ω := by
  classical
  let p₀ : P := Classical.arbitrary P
  let g : Fin N → Fin N → M := fun u v ↦ ω (ν u -ᵥ p₀) (ν v -ᵥ p₀)
  have hg : ∀ u v : Fin N, g u v + g v u = 0 := fun u v ↦ by
    dsimp only [g]; rw [← LinearMap.IsAlt.neg hω (ν u -ᵥ p₀) (ν v -ᵥ p₀), add_neg_cancel]
  have htot : ∑ d : K.SubDart S, g d.1.tail d.1.head = 0 := by
    rw [← K.sum_filter_alpha_inv_eq_zero (K.inSubmap S)
      (fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩) g hg]
    exact Finset.sum_bij (fun (d : K.SubDart S) _ ↦ d.1)
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun d hd ↦ ⟨⟨d, (Finset.mem_filter.mp hd).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (K.SubDart S)))
    (p := fun d : K.SubDart S ↦ K.IsInteriorDart d.1.tail d.1.head)
    (f := fun d : K.SubDart S ↦ g d.1.tail d.1.head)
  have hbf_sum : ∑ f : K.BoundedSubFace S, (f.polygon.map ν).shoelace ω =
      ∑ d ∈ Finset.univ.filter (fun d : K.SubDart S ↦ K.IsInteriorDart d.1.tail d.1.head),
        g d.1.tail d.1.head := by
    rw [Finset.sum_congr rfl fun f _ ↦ K.shoelace_boundedSubFace_eq_sum_dart hω p₀ ν f,
      ← Finset.sum_biUnion (s := (Finset.univ : Finset (K.BoundedSubFace S)))
        (t := fun f : K.BoundedSubFace S ↦ f.1) (fun f₁ _ f₂ _ hne ↦
        (K.subPhi S).pairwiseDisjoint_orbitsFinset f₁.2.1 f₂.2.1 (fun h ↦ hne (Subtype.ext h)))]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext d; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨f, hdf⟩ ↦ f.2.2 d hdf, fun hdint ↦ ?_⟩
    have hnot : ∀ k : ℕ, ¬ K.IsExterior (((K.subPhi S) ^ k) d).1.tail
        (((K.subPhi S) ^ k) d).1.head := fun k ↦ by
      induction k with
      | zero => exact fun hext ↦ K.not_isInteriorDart_of_isExterior hext hdint
      | succ k ih => rw [pow_succ', Perm.mul_apply, K.isExterior_subPhi_iff hS]; exact ih
    refine ⟨⟨(K.subPhi S).permOrbit d, (K.subPhi S).permOrbit_mem_orbitsFinset d, fun e he ↦ ?_⟩,
      (K.subPhi S).self_mem_permOrbit d⟩
    obtain ⟨k, rfl⟩ := (Equiv.Perm.mem_permOrbit.mp he).exists_nat_pow_eq
    exact ((((K.subPhi S) ^ k) d).1.isDart).resolve_right (hnot k)
  have hext_sum :
      ∑ d ∈ Finset.univ.filter (fun d : K.SubDart S ↦ ¬ K.IsInteriorDart d.1.tail d.1.head),
          g d.1.tail d.1.head =
        -(K.boundaryPolygon.map ν).shoelace ω := by
    have hbij : ∑ i : Fin n, g (K.boundaryVertex (finRotate n i)) (K.boundaryVertex i) =
        ∑ d ∈ Finset.univ.filter (fun d : K.SubDart S ↦ ¬ K.IsInteriorDart d.1.tail d.1.head),
          g d.1.tail d.1.head :=
      Finset.sum_bij (fun (i : Fin n) _ ↦ K.extSubDart hS i)
        (fun i _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, K.not_isInteriorDart_of_isExterior ⟨i, rfl, rfl⟩⟩)
        (fun _ _ _ _ hEq ↦ K.boundaryVertex_injective (congrArg (fun d ↦ d.1.head) hEq))
        (fun d hd ↦ by
          obtain ⟨i, hi1, hi2⟩ :=
            (K.not_isInteriorDart_iff_isExterior d.1).mp (Finset.mem_filter.mp hd).2
          exact ⟨i, Finset.mem_univ _, Subtype.ext (Dart.ext hi1.symm hi2.symm)⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij, (K.boundaryPolygon.map ν).shoelace_eq_shoelaceAt hω p₀, Polygon.shoelaceAt_def,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polygon.map_apply, boundaryPolygon_apply]; exact eq_neg_of_add_eq_zero_left (hg _ _)
  rw [← hbf_sum, hext_sum, htot] at hpart
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hpart)

private lemma subPhi_of_hasOrientedTriangle_mem {S : Finset (Fin N)} {u v w : Fin N}
    (ht : K.HasOrientedTriangle u v w) (hu : u ∈ K.boundaryComponent S)
    (hv : v ∈ K.boundaryComponent S) (hw : w ∈ K.boundaryComponent S) :
    K.subPhi S ⟨⟨u, v, Or.inl ⟨w, ht⟩⟩, hu, hv⟩ =
      ⟨⟨v, w, Or.inl ⟨u, K.hasOrientedTriangle_cyclic ht⟩⟩, hv, hw⟩ := by
  rw [subPhi_def, Perm.mul_apply, subRho_def]
  have hrho : K.rho (K.subAlpha S ⟨⟨u, v, Or.inl ⟨w, ht⟩⟩, hu, hv⟩).1 =
      ⟨v, w, Or.inl ⟨u, K.hasOrientedTriangle_cyclic ht⟩⟩ := by
    have hprod : (K.rho (K.subAlpha S ⟨⟨u, v, Or.inl ⟨w, ht⟩⟩, hu, hv⟩).1).toProd =
        (⟨v, w, Or.inl ⟨u, K.hasOrientedTriangle_cyclic ht⟩⟩ : K.Dart).toProd := by
      rw [K.rho_toProd, K.subAlpha_val, K.alpha_toProd]
      exact K.rawFaceStep_of_hasOrientedTriangle ht
    exact Dart.ext (congrArg Prod.fst hprod) (congrArg Prod.snd hprod)
  have hin : K.inSubmap S (K.rho (K.subAlpha S ⟨⟨u, v, Or.inl ⟨w, ht⟩⟩, hu, hv⟩).1) :=
    hrho.symm ▸ ⟨hv, hw⟩
  rw [K.rho.firstReturn_apply_of_apply (K.inSubmap S) hin]; exact Subtype.ext hrho

private lemma permOrbit_faceIn {S : Finset (Fin N)} (t : K.facesIn (K.boundaryComponent S)) :
    let ht := K.mem_facesIn_iff.mp t.2
    let d₁ : K.SubDart S := ⟨⟨t.1.1, t.1.2.1, Or.inl ⟨t.1.2.2, Or.inl ht.1⟩⟩, ht.2.1, ht.2.2.1⟩
    let d₂ : K.SubDart S :=
      ⟨⟨t.1.2.1, t.1.2.2, Or.inl ⟨t.1.1, Or.inr (Or.inr ht.1)⟩⟩, ht.2.2.1, ht.2.2.2⟩
    let d₃ : K.SubDart S :=
      ⟨⟨t.1.2.2, t.1.1, Or.inl ⟨t.1.2.1, Or.inr (Or.inl ht.1)⟩⟩, ht.2.2.2, ht.2.1⟩
    (K.subPhi S).permOrbit d₁ = {d₁, d₂, d₃} := by
  intro ht d₁ d₂ d₃
  have h12 : K.subPhi S d₁ = d₂ :=
    K.subPhi_of_hasOrientedTriangle_mem (Or.inl ht.1) ht.2.1 ht.2.2.1 ht.2.2.2
  have h23 : K.subPhi S d₂ = d₃ :=
    K.subPhi_of_hasOrientedTriangle_mem (Or.inr (Or.inr ht.1)) ht.2.2.1 ht.2.2.2 ht.2.1
  have h31 : K.subPhi S d₃ = d₁ :=
    K.subPhi_of_hasOrientedTriangle_mem (Or.inr (Or.inl ht.1)) ht.2.2.2 ht.2.1 ht.2.2.1
  have hmod : ∀ k : ℕ, ((K.subPhi S) ^ k) d₁ = d₁ ∨ ((K.subPhi S) ^ k) d₁ = d₂ ∨
      ((K.subPhi S) ^ k) d₁ = d₃ := fun k ↦ by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h | h
      · rw [h, h12]; exact Or.inr (Or.inl rfl)
      · rw [h, h23]; exact Or.inr (Or.inr rfl)
      · rw [h, h31]; exact Or.inl rfl
  ext e; simp only [Equiv.Perm.mem_permOrbit, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hsc ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq; exact hmod m
  · rintro (rfl | rfl | rfl)
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simpa using h12⟩
    · exact ⟨2, by rw [zpow_ofNat, pow_two, Perm.mul_apply, h12, h23]⟩

/-- Canonical embedding of triangles `K.facesIn (K.boundaryComponent S)` as $3$-dart bounded
subfaces of `K.boundaryComponent S`. -/
@[expose]
noncomputable def faceToBoundedSubFace (S : Finset (Fin N)) :
    K.facesIn (K.boundaryComponent S) ↪ K.BoundedSubFace S where
  toFun t :=
    let ht := K.mem_facesIn_iff.mp t.2
    let d₁ : K.SubDart S :=
      ⟨⟨t.1.1, t.1.2.1, Or.inl ⟨t.1.2.2, Or.inl ht.1⟩⟩, ht.2.1, ht.2.2.1⟩
    ⟨(K.subPhi S).permOrbit d₁, (K.subPhi S).permOrbit_mem_orbitsFinset d₁, fun e he ↦ by
      rw [K.permOrbit_faceIn t] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      exacts [⟨t.1.2.2, Or.inl ht.1⟩, ⟨t.1.1, Or.inr (Or.inr ht.1)⟩,
        ⟨t.1.2.1, Or.inr (Or.inl ht.1)⟩]⟩
  inj' t₁ t₂ hEq := by
    have ht₁ := K.mem_facesIn_iff.mp t₁.2; have ht₂ := K.mem_facesIn_iff.mp t₂.2
    let d₁ : K.SubDart S :=
      ⟨⟨t₁.1.1, t₁.1.2.1, Or.inl ⟨t₁.1.2.2, Or.inl ht₁.1⟩⟩, ht₁.2.1, ht₁.2.2.1⟩
    have hmem : d₁ ∈ (K.subPhi S).permOrbit
        ⟨⟨t₂.1.1, t₂.1.2.1, Or.inl ⟨t₂.1.2.2, Or.inl ht₂.1⟩⟩, ht₂.2.1, ht₂.2.2.1⟩ := by
      have hv := congrArg Subtype.val hEq; dsimp only at hv
      rw [← hv]; exact (K.subPhi S).self_mem_permOrbit d₁
    rw [K.permOrbit_faceIn t₂] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hthd : TriangleHasDart t₂.1 t₁.1.1 t₁.1.2.1 := by
      rcases hmem with h | h | h <;>
        have hp := Prod.mk.inj (congrArg (fun d : K.SubDart S ↦ d.1.toProd) h)
      · exact Or.inl ⟨hp.1.symm, hp.2.symm⟩
      · exact Or.inr (Or.inl ⟨hp.1.symm, hp.2.symm⟩)
      · exact Or.inr (Or.inr ⟨hp.1.symm, hp.2.symm⟩)
    exact Subtype.ext (K.dart_unique_face t₁.1 ht₁.1 t₂.1 ht₂.1 _ _ (Or.inl ⟨rfl, rfl⟩) hthd)

/-- Definitional orbit characterization of `K.faceToBoundedSubFace S t`. -/
lemma faceToBoundedSubFace_val_eq (S : Finset (Fin N)) (t : K.facesIn (K.boundaryComponent S)) :
    (K.faceToBoundedSubFace S t).1 =
      (K.subPhi S).permOrbit
        ⟨⟨t.1.1, t.1.2.1, Or.inl ⟨t.1.2.2, Or.inl (K.mem_facesIn_iff.mp t.2).1⟩⟩,
          (K.mem_facesIn_iff.mp t.2).2.1, (K.mem_facesIn_iff.mp t.2).2.2.1⟩ := rfl

/-- The canonical embedding `K.faceToBoundedSubFace S` preserves `Polygon.shoelace ω`. -/
theorem shoelace_faceToBoundedSubFace {R V M P : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]
    (S : Finset (Fin N)) {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (ν : Fin N → P)
    (t : K.facesIn (K.boundaryComponent S)) :
    ((K.faceToBoundedSubFace S t).polygon.map ν).shoelace ω =
      (Polygon.mk ![ν t.1.1, ν t.1.2.1, ν t.1.2.2]).shoelace ω := by
  let p₀ : P := Classical.arbitrary P
  rw [K.shoelace_boundedSubFace_eq_sum_dart hω p₀ ν, shoelace_triangle_eq_edge_sum hω p₀]
  have ht := K.mem_facesIn_iff.mp t.2; obtain ⟨h12, h23, h31⟩ := K.face_distinct t.1 ht.1
  let d₁ : K.SubDart S := ⟨⟨t.1.1, t.1.2.1, Or.inl ⟨t.1.2.2, Or.inl ht.1⟩⟩, ht.2.1, ht.2.2.1⟩
  let d₂ : K.SubDart S :=
    ⟨⟨t.1.2.1, t.1.2.2, Or.inl ⟨t.1.1, Or.inr (Or.inr ht.1)⟩⟩, ht.2.2.1, ht.2.2.2⟩
  let d₃ : K.SubDart S :=
    ⟨⟨t.1.2.2, t.1.1, Or.inl ⟨t.1.2.1, Or.inr (Or.inl ht.1)⟩⟩, ht.2.2.2, ht.2.1⟩
  have hne12 : d₁ ≠ d₂ := fun h ↦ h12 (congrArg (fun d : K.SubDart S ↦ d.1.tail) h)
  have hne13 : d₁ ≠ d₃ := fun h ↦ h31 (congrArg (fun d : K.SubDart S ↦ d.1.tail) h).symm
  have hne23 : d₂ ≠ d₃ := fun h ↦ h23 (congrArg (fun d : K.SubDart S ↦ d.1.tail) h)
  rw [show (K.faceToBoundedSubFace S t).1 = {d₁, d₂, d₃} from K.permOrbit_faceIn t,
    Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
    Finset.sum_singleton, add_assoc]

/-- **Submap shoelace subtraction identity**: over any commutative ring $R$ and alternating bilinear
form $\omega$, the sum of `Polygon.shoelace ω` over non-triangle bounded subfaces of
`K.boundaryComponent S` equals the sum over `K.faces \ K.facesIn (K.boundaryComponent S)`. -/
theorem sum_nonFace_boundedSubFace_shoelace_eq_sum_sdiff {R V M P : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]
    {S : Finset (Fin N)} (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S)
    {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (ν : Fin N → P) :
    ∑ f ∈ Finset.univ \ Finset.univ.image (K.faceToBoundedSubFace S),
        (f.polygon.map ν).shoelace ω =
      ∑ t ∈ K.faces \ K.facesIn (K.boundaryComponent S),
        (Polygon.mk ![ν t.1, ν t.2.1, ν t.2.2]).shoelace ω := by
  have heq : ∑ f : K.BoundedSubFace S, (f.polygon.map ν).shoelace ω =
      ∑ t ∈ K.faces, (Polygon.mk ![ν t.1, ν t.2.1, ν t.2.2]).shoelace ω :=
    (K.sum_boundedSubFace_shoelace_eq_boundary hS hω ν).trans
      (K.sum_faces_shoelace_eq_boundary hω ν).symm
  have hsubF : K.facesIn (K.boundaryComponent S) ⊆ K.faces := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image (K.faceToBoundedSubFace S))),
    ← Finset.sum_sdiff hsubF] at heq
  have himg : ∑ f ∈ Finset.univ.image (K.faceToBoundedSubFace S), (f.polygon.map ν).shoelace ω =
      ∑ t ∈ K.facesIn (K.boundaryComponent S),
        (Polygon.mk ![ν t.1, ν t.2.1, ν t.2.2]).shoelace ω := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (K.faceToBoundedSubFace S).injective h),
      Finset.sum_congr rfl fun t _ ↦ K.shoelace_faceToBoundedSubFace S hω ν t,
      Finset.sum_coe_sort (K.facesIn (K.boundaryComponent S))
        (fun t ↦ (Polygon.mk ![ν t.1, ν t.2.1, ν t.2.2]).shoelace ω)]
  rw [himg] at heq; exact add_right_cancel heq

/-- **Corner-fan decomposition**: at every corner `(v₁, v₂, v₃)` of any bounded subface `f` not
coming from `K.facesIn (K.boundaryComponent S)`, there exists a nonempty fan of vertices
`k 0, ..., k q ∉ S` decomposing the angle into oriented triangles `(v₁, v₂, k 0)`,
`(k r, v₂, k (r + 1))`, and `(k q, v₂, v₃)` in `K`. -/
theorem exists_corner_fan_of_notMem_range {S : Finset (Fin N)}
    (hS : ∀ i : Fin n, K.boundaryVertex i ∈ S)
    {f : K.BoundedSubFace S} (hf : f ∉ Set.range (K.faceToBoundedSubFace S))
    (j : Fin f.len) :
    let v₁ := f.polygon j
    let v₂ := f.polygon (finRotate f.len j)
    let v₃ := f.polygon (finRotate f.len (finRotate f.len j))
    ∃ (q : ℕ) (k : Fin (q + 1) → Fin N),
      (∀ r : Fin (q + 1), k r ∉ S) ∧
      K.HasOrientedTriangle v₁ v₂ (k 0) ∧
      (∀ r : Fin q, K.HasOrientedTriangle (k r.castSucc) v₂ (k r.succ)) ∧
      K.HasOrientedTriangle (k (Fin.last q)) v₂ v₃ := by
  intro v₁ v₂ v₃
  let d₁ : K.SubDart S := f.dartAt j
  let e₀ : K.SubDart S := K.subAlpha S d₁
  let r : ℕ := K.rho.firstReturnTime (K.inSubmap S) e₀
  have hd1_head : d₁.1.head = v₂ := (f.polygon_finRotate j).symm
  have he0_val : e₀.1.toProd = (v₂, v₁) := by
    rw [K.subAlpha_val, K.alpha_toProd]; exact Prod.ext hd1_head rfl
  have hd2_val : (K.subRho S e₀).1.toProd = (v₂, v₃) := by
    rw [← show f.dartAt (finRotate f.len j) = K.subRho S e₀ by
      rw [f.dartAt_finRotate, K.subPhi_def, Perm.mul_apply]]
    exact Prod.ext rfl (f.polygon_finRotate (finRotate f.len j)).symm
  obtain ⟨w₀, hw₀⟩ : K.IsInteriorDart v₁ v₂ := by
    have h := f.2.2 d₁ (f.dartAt_mem j)
    rwa [show d₁.1.tail = v₁ from rfl, hd1_head] at h
  have hrho1 : (K.rho e₀.1).toProd = (v₂, w₀) := by
    rw [K.rho_toProd, rawRotStep_def, he0_val]; exact K.rawFaceStep_of_hasOrientedTriangle hw₀
  have hr_pos : 0 < r := K.rho.firstReturnTime_pos (K.inSubmap S) e₀
  have hr_ge : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    have hin1 : K.inSubmap S (K.rho e₀.1) := by
      simpa [r, hr1] using K.rho.pow_firstReturnTime_apply_prop (K.inSubmap S) e₀
    have hw₀_mem : w₀ ∈ K.boundaryComponent S := by
      have h := hin1.2; rwa [show (K.rho e₀.1).head = w₀ from congrArg Prod.snd hrho1] at h
    have hv₁_mem := f.polygon_mem_boundaryComponent j
    have hv₂_mem := f.polygon_mem_boundaryComponent (finRotate f.len j)
    have hex_t : ∃ t : K.facesIn (K.boundaryComponent S), d₁ ∈ (K.faceToBoundedSubFace S t).1 := by
      rcases hw₀ with h | h | h
      · refine ⟨⟨(v₁, v₂, w₀), K.mem_facesIn_iff.mpr ⟨h, hv₁_mem, hv₂_mem, hw₀_mem⟩⟩, ?_⟩
        change d₁ ∈ (K.subPhi S).permOrbit _; rw [K.permOrbit_faceIn]
        exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (Dart.ext rfl hd1_head)))
      · refine ⟨⟨(v₂, w₀, v₁), K.mem_facesIn_iff.mpr ⟨h, hv₂_mem, hw₀_mem, hv₁_mem⟩⟩, ?_⟩
        change d₁ ∈ (K.subPhi S).permOrbit _; rw [K.permOrbit_faceIn]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (Subtype.ext (Dart.ext rfl hd1_head))))
      · refine ⟨⟨(w₀, v₁, v₂), K.mem_facesIn_iff.mpr ⟨h, hw₀_mem, hv₁_mem, hv₂_mem⟩⟩, ?_⟩
        change d₁ ∈ (K.subPhi S).permOrbit _; rw [K.permOrbit_faceIn]
        exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr
          (Or.inl (Subtype.ext (Dart.ext rfl hd1_head))))
    obtain ⟨t, ht_mem⟩ := hex_t
    have hf_eq : f = K.faceToBoundedSubFace S t := by
      apply Subtype.ext
      obtain ⟨a, ha⟩ := Equiv.Perm.mem_orbitsFinset.mp f.2.1
      obtain ⟨b, hb⟩ := Equiv.Perm.mem_orbitsFinset.mp (K.faceToBoundedSubFace S t).2.1
      rw [← ha, ← hb]
      exact Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr
        ((Equiv.Perm.mem_permOrbit.mp (ha ▸ f.dartAt_mem j)).trans
          (Equiv.Perm.mem_permOrbit.mp (hb ▸ ht_mem)).symm)
    exact hf ⟨t, hf_eq.symm⟩
  let q : ℕ := r - 2
  let k : Fin (q + 1) → Fin N := fun i ↦ ((K.rho ^ (i.1 + 1)) e₀.1).head
  have hk_notMem : ∀ i : Fin (q + 1), k i ∉ S := fun i ↦ by
    have hnot_in := K.rho.not_prop_pow_apply_of_lt_firstReturnTime (K.inSubmap S) e₀
      (Nat.succ_pos i.1) (by omega)
    have htail : ((K.rho ^ (i.1 + 1)) e₀.1).tail = v₂ := by
      rw [K.rho_pow_tail]; exact congrArg Prod.fst he0_val
    have hv₂_mem := f.polygon_mem_boundaryComponent (finRotate f.len j)
    have hdart : K.IsDart v₂ (k i) := htail ▸ ((K.rho ^ (i.1 + 1)) e₀.1).isDart
    exact K.not_mem_of_isDart_boundaryComponent hv₂_mem hdart (fun hki ↦
      hnot_in ⟨htail ▸ hv₂_mem, hki⟩)
  have hstep : ∀ i : Fin (q + 1),
      K.HasOrientedTriangle (k i) v₂ (((K.rho ^ (i.1 + 2)) e₀.1).head) := fun i ↦ by
    let em : K.Dart := (K.rho ^ (i.1 + 1)) e₀.1
    have hem_tail : em.tail = v₂ := by rw [K.rho_pow_tail]; exact congrArg Prod.fst he0_val
    have hem_val : em.toProd = (v₂, k i) := Prod.ext hem_tail rfl
    have hnot_ext : ¬ K.IsExterior (k i) v₂ := fun ⟨b, hb, _⟩ ↦
      hk_notMem i (hb ▸ hS (finRotate n b))
    have hd : K.IsDart (k i) v₂ := by
      have h := (K.alpha em).isDart
      rw [K.alpha_tail, K.alpha_head, hem_tail] at h; exact h
    obtain ⟨w, hw⟩ := hd.resolve_right hnot_ext
    have hnext : ((K.rho ^ (i.1 + 2)) e₀.1).toProd = (v₂, w) := by
      rw [show (K.rho ^ (i.1 + 2)) e₀.1 = K.rho em by rw [pow_succ', Perm.mul_apply],
        K.rho_toProd, rawRotStep_def, hem_val]
      exact K.rawFaceStep_of_hasOrientedTriangle hw
    rwa [show ((K.rho ^ (i.1 + 2)) e₀.1).head = w from congrArg Prod.snd hnext]
  refine ⟨q, k, hk_notMem, ?_, fun i ↦ by simpa [k] using hstep i.castSucc, ?_⟩
  · rwa [show k 0 = w₀ by
      dsimp only [k]; rw [Fin.val_zero, zero_add, pow_one]; exact congrArg Prod.snd hrho1]
  · have h := hstep (Fin.last q)
    rwa [show ((K.rho ^ ((Fin.last q).1 + 2)) e₀.1).head = v₃ by
      rw [Fin.val_last, show q + 2 = r by omega]; exact congrArg Prod.snd hd2_val] at h

end Submap

/-! ### Section 2: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The minimal $1$-triangle disk triangulation complex on $3$ boundary vertices with
`faces = {(0, 1, 2)}`. -/
@[expose]
def singleTriangle : DiskTriangulationComplex 3 3 where
  faces := {(0, 1, 2)}
  three_le_n := le_refl 3
  n_le_N := le_refl 3
  face_distinct := by decide
  dart_unique_face := by decide
  boundary_mem_face := by decide
  exterior_not_mem_face := by decide
  dart_symm := by decide
  connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    all_goals first | exact .refl _ | exact SimpleGraph.Adj.reachable (by decide)⟩
  vertex_single_orbit := fun u v₁ v₂ h1 h2 ↦ by
    fin_cases u <;> fin_cases v₁ <;> fin_cases v₂
    all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ |
      (exfalso; revert h1; decide) | (exfalso; revert h2; decide)

/-- Cyclic-representative variant of `singleTriangle` with `faces = {(1, 2, 0)}`, witnessing
`Nontrivial (DiskTriangulationComplex 3 3)`. -/
@[expose]
def singleTriangleRotated : DiskTriangulationComplex 3 3 where
  faces := {(1, 2, 0)}
  three_le_n := le_refl 3
  n_le_N := le_refl 3
  face_distinct := by decide
  dart_unique_face := by decide
  boundary_mem_face := by decide
  exterior_not_mem_face := by decide
  dart_symm := by decide
  connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    all_goals first | exact .refl _ | exact SimpleGraph.Adj.reachable (by decide)⟩
  vertex_single_orbit := fun u v₁ v₂ h1 h2 ↦ by
    fin_cases u <;> fin_cases v₁ <;> fin_cases v₂
    all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ |
      (exfalso; revert h1; decide) | (exfalso; revert h2; decide)

/-- Nontriviality of `DiskTriangulationComplex 3 3`, witnessed by `singleTriangle` and
`singleTriangleRotated`. -/
instance instNontrivialThreeThree : Nontrivial (DiskTriangulationComplex 3 3) :=
  ⟨⟨singleTriangle, singleTriangleRotated, fun h ↦ absurd (congrArg faces h) (by decide)⟩⟩

/-- Barycentric $3$-triangle subdivision of a triangle on $n = 3$ boundary vertices and $N = 4$
total vertices (interior vertex $3$). -/
@[expose]
def barycentricTriangle : DiskTriangulationComplex 3 4 where
  faces := {(0, 1, 3), (1, 2, 3), (2, 0, 3)}
  three_le_n := le_refl 3
  n_le_N := by omega
  face_distinct := by decide
  dart_unique_face := by decide
  boundary_mem_face := by decide
  exterior_not_mem_face := by decide
  dart_symm := by decide
  connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    all_goals first | exact .refl _ | exact SimpleGraph.Adj.reachable (by decide)⟩
  vertex_single_orbit := fun u v₁ v₂ h1 h2 ↦ by
    fin_cases u <;> fin_cases v₁ <;> fin_cases v₂
    all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      (exfalso; revert h1; decide) | (exfalso; revert h2; decide)

/-- Active witness for submap face decomposition on `barycentricTriangle` with boundary vertex set
$S = \{0, 1, 2\}$: `facesIn (boundaryComponent S) = ∅` and there exists a bounded subface not in
the range of `faceToBoundedSubFace`. -/
theorem exists_nonFace_boundedSubFace_barycentricTriangle :
    let S : Finset (Fin 4) := {0, 1, 2}
    barycentricTriangle.facesIn (barycentricTriangle.boundaryComponent S) = ∅ ∧
      ∃ f : barycentricTriangle.BoundedSubFace S,
        f ∉ Set.range (barycentricTriangle.faceToBoundedSubFace S) := by
  intro S
  have hS : ∀ i : Fin 3, barycentricTriangle.boundaryVertex i ∈ S := by decide
  have hcomp : barycentricTriangle.boundaryComponent S = S := by
    apply Finset.Subset.antisymm (barycentricTriangle.boundaryComponent_subset S)
    intro x hx; fin_cases x
    · exact barycentricTriangle.boundaryVertex_mem_boundaryComponent hS 0
    · exact barycentricTriangle.boundaryVertex_mem_boundaryComponent hS 1
    · exact barycentricTriangle.boundaryVertex_mem_boundaryComponent hS 2
    · revert hx; decide
  have hempty : barycentricTriangle.facesIn (barycentricTriangle.boundaryComponent S) = ∅ := by
    rw [hcomp]; decide
  refine ⟨hempty, ?_⟩
  let d₀ : barycentricTriangle.SubDart S :=
    ⟨⟨0, 1, by decide⟩, hcomp ▸ (by decide : (0 : Fin 4) ∈ S),
      hcomp ▸ (by decide : (1 : Fin 4) ∈ S)⟩
  have hnot : ∀ m : ℕ, ¬ barycentricTriangle.IsExterior
      (((barycentricTriangle.subPhi S) ^ m) d₀).1.tail
      (((barycentricTriangle.subPhi S) ^ m) d₀).1.head := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, Perm.one_apply]; change ¬ barycentricTriangle.IsExterior 0 1; decide
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, barycentricTriangle.isExterior_subPhi_iff hS]; exact ih
  refine ⟨⟨(barycentricTriangle.subPhi S).permOrbit d₀,
    (barycentricTriangle.subPhi S).permOrbit_mem_orbitsFinset d₀, fun e he ↦ ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ := (Equiv.Perm.mem_permOrbit.mp he).exists_nat_pow_eq
    exact ((((barycentricTriangle.subPhi S) ^ m) d₀).1.isDart).resolve_right (hnot m)
  · rintro ⟨t, _⟩; exact Finset.notMem_empty t.1 (hempty ▸ t.2)

end Witnesses

end DiskTriangulationComplex

end

end PaperLib
