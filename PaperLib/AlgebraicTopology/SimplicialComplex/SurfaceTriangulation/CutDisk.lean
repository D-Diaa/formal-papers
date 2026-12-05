module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.SteinitzSphere

/-!
# Pinched Cut-Disk Spheres for Irreducible $\chi = 1$ Surface Triangulations

Structure and combinatorial properties of the coned cut-disk sphere $S = D^\ast$ obtained by
cutting a combinatorially irreducible closed surface triangulation $K$ with $\chi(K) = 1$ along
a nonfacial triangle $\{a, b, c\}$:

- **(D1)** No boundary chords (`PinchedDisk.IsPinchedSphere.v_adj_iff`).
- **(D2)** No antipodal domination by interior vertices
  (`PinchedDisk.IsPinchedSphere.no_common_int_neighbor`,
  `PinchedDisk.IsPinchedSphere.proj_v_antipodal`).
- **(D3)** Every $3$-cycle in $S$ is facial
  (`PinchedDisk.IsPinchedSphere.not_isNonfacialTriangle_S`).
- **(D4)** Antipodal-bridge law for interior edges
  (`PinchedDisk.IsPinchedSphere.antipodal_bridge`).
- **(D5)** Boundary-neighbor cardinality bounds $2 \le |B(x)| \le 3$
  (`PinchedDisk.IsPinchedSphere.bdryN_bounds`).

## Main declarations

- `AbstractSimplicialComplex.PinchedDisk`, `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere`,
  `AbstractSimplicialComplex.exists_pinchedDisk`,
  `AbstractSimplicialComplex.exists_isPinchedSphere_projectivePlaneP1`,
  `AbstractSimplicialComplex.not_exists_isPinchedSphere_sphereTetrahedron`.
- `AbstractSimplicialComplex.PinchedDisk.proj`, `AbstractSimplicialComplex.PinchedDisk.shift`,
  `AbstractSimplicialComplex.PinchedDisk.z`, `AbstractSimplicialComplex.PinchedDisk.bdryN`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.shift`.
- `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.v_adj_iff`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.no_common_int_neighbor`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.proj_v_antipodal`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.not_isNonfacialTriangle_S`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.lift_int_edge`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.deg_S_inl_ge_four`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.antipodal_bridge`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.bdryN_bounds`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.facial_of_S_clique3`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.facial_bdry2_int`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.facial_bdry_int2`,
  `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.facial_int3`.
-/

public section

namespace AbstractSimplicialComplex

section CutDisk
open PreAbstractSimplicialComplex
  (cycNext cycPrev cycNext_val cycPrev_val cycAdj cycAdj_iff cycAdj_iff_eq_next_or_prev
   cycNext_cycPrev cycPrev_cycNext)

private lemma card_triple {ι : Type*} [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma exists_third_of_card_three {ι : Type*} [DecidableEq ι] {a b : ι} {σ : Finset ι}
    (hab : a ≠ b) (hsub : ({a, b} : Finset ι) ⊆ σ) (hcard : σ.card = 3) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset ι) = σ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab] : (σ \ {a, b}).card = 1)
  obtain ⟨hcσ, hcnot⟩ := Finset.mem_sdiff.mp (hc.symm ▸ Finset.mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hcnot (by simp [h])
  have hcb : c ≠ b := fun h ↦ hcnot (by simp [h])
  refine ⟨c, hca, hcb, Finset.eq_of_subset_of_card_le ?_
    (by rw [hcard, card_triple hab hca.symm hcb.symm])⟩
  rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
  exact ⟨hsub.1, hsub.2, hcσ⟩

private lemma adj_of_mem_triple {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {a b c : ι} (hab : a ≠ b) (h : ({a, b, c} : Finset ι) ∈ K) : K.oneSkeleton.Adj a b :=
  oneSkeleton_adj.mpr ⟨hab, (K.isRelLowerSet_faces h).2
    (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty a {b})⟩

private lemma cycNext6_ne (k : Fin 6) : k ≠ cycNext (by decide) k := fun h ↦ by
  have := congrArg Fin.val h; rw [cycNext_val] at this; omega

private lemma inter_eq_pair_of_card_three {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {x y z : α} (hxy : x ≠ y) (hs1 : s₁.card = 3)
    (hpair : ({x, y} : Finset α) ⊆ s₁ ∩ s₂) (hz1 : z ∈ s₁) (hz2 : z ∉ s₂) :
    s₁ ∩ s₂ = {x, y} := by
  refine Eq.symm (Finset.eq_of_subset_of_card_le hpair ?_)
  rw [Finset.card_pair hxy]; by_contra hgt
  have hsub : s₁ ∩ s₂ ⊆ s₁ := Finset.inter_subset_left
  have hle := Finset.card_le_card hsub
  have he := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hz2 (Finset.mem_inter.mp (he.symm ▸ hz1)).2

/-- Pure structural carrier for the coned cut-disk sphere `S` obtained by cutting a closed surface
triangulation `K` along a triangle `{a, b, c}` and coning off the boundary $6$-cycle at
`Sum.inr 3`, together with the triangle lifting map `lift` and boundary enumeration `v`. -/
structure PinchedDisk {ι : Type*} (K : AbstractSimplicialComplex ι) where
  /-- First vertex of the cut triangle `{a, b, c}` in `K`. -/
  a : ι
  /-- Second vertex of the cut triangle `{a, b, c}` in `K`. -/
  b : ι
  /-- Third vertex of the cut triangle `{a, b, c}` in `K`. -/
  c : ι
  /-- The coned cut-disk sphere complex on `ι ⊕ Fin 4`. -/
  S : AbstractSimplicialComplex (ι ⊕ Fin 4)
  /-- Triangle lifting map from $2$-simplices of `K` to $2$-simplices of `S`. -/
  lift : {t : Finset ι // t ∈ K ∧ t.card = 3} →
    {s : Finset (ι ⊕ Fin 4) // s ∈ S ∧ s.card = 3}
  /-- Cyclic enumeration of the $6$-vertex link of the cone apex `Sum.inr 3` in `S`. -/
  v : Fin 6 → ι ⊕ Fin 4

namespace PinchedDisk

section DataAPI
variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- Vertex projection from the cut-disk sphere `ι ⊕ Fin 4` back to `Option ι`, sending the cone
apex `Sum.inr 3` to `none` and identifying boundary copies of `{P.a, P.b, P.c}`. -/
@[expose] def proj (P : PinchedDisk K) : ι ⊕ Fin 4 → Option ι := pinchProj P.a P.b P.c

theorem proj_def (P : PinchedDisk K) : P.proj = pinchProj P.a P.b P.c := rfl

@[simp, grind =] theorem proj_inl (P : PinchedDisk K) (v : ι) : P.proj (Sum.inl v) = some v := rfl

@[simp, grind =] theorem proj_inr_zero (P : PinchedDisk K) : P.proj (Sum.inr 0) = some P.a := rfl

@[simp, grind =] theorem proj_inr_one (P : PinchedDisk K) : P.proj (Sum.inr 1) = some P.b := rfl

@[simp, grind =] theorem proj_inr_two (P : PinchedDisk K) : P.proj (Sum.inr 2) = some P.c := rfl

@[simp, grind =] theorem proj_inr_three (P : PinchedDisk K) : P.proj (Sum.inr 3) = none := rfl

/-- Cyclic shift of the boundary $6$-cycle enumeration `P.v` by `s : Fin 6`. -/
@[expose] def shift (P : PinchedDisk K) (s : Fin 6) : PinchedDisk K :=
  { P with v := fun k ↦ P.v ⟨(s.1 + k.1) % 6, by omega⟩ }

theorem shift_def (P : PinchedDisk K) (s : Fin 6) :
    P.shift s = { P with v := fun k ↦ P.v ⟨(s.1 + k.1) % 6, by omega⟩ } := rfl

@[simp, grind =] theorem shift_a (P : PinchedDisk K) (s : Fin 6) : (P.shift s).a = P.a := rfl

@[simp, grind =] theorem shift_b (P : PinchedDisk K) (s : Fin 6) : (P.shift s).b = P.b := rfl

@[simp, grind =] theorem shift_c (P : PinchedDisk K) (s : Fin 6) : (P.shift s).c = P.c := rfl

@[simp, grind =] theorem shift_S (P : PinchedDisk K) (s : Fin 6) : (P.shift s).S = P.S := rfl

@[simp, grind =] theorem shift_lift (P : PinchedDisk K) (s : Fin 6) :
    (P.shift s).lift = P.lift := rfl

@[simp, grind =] theorem shift_v (P : PinchedDisk K) (s k : Fin 6) :
    (P.shift s).v k = P.v ⟨(s.1 + k.1) % 6, by omega⟩ := rfl

@[simp, grind =] theorem shift_proj (P : PinchedDisk K) (s : Fin 6) :
    (P.shift s).proj = P.proj := rfl

/-- Boundary-index neighborhood `P.bdryN x ⊆ Finset.univ` of an interior vertex `x`. -/
noncomputable def bdryN (P : PinchedDisk K) (x : ι) : Finset (Fin 6) :=
  @Finset.filter _ (fun i : Fin 6 ↦ P.S.oneSkeleton.Adj (Sum.inl x) (P.v i))
    (Classical.decPred _) Finset.univ

theorem bdryN_def (P : PinchedDisk K) (x : ι) :
    P.bdryN x = @Finset.filter _ (fun i : Fin 6 ↦ P.S.oneSkeleton.Adj (Sum.inl x) (P.v i))
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_bdryN_iff (P : PinchedDisk K) {x : ι} {i : Fin 6} :
    i ∈ P.bdryN x ↔ P.S.oneSkeleton.Adj (Sum.inl x) (P.v i) := by
  simp [bdryN_def]

/-- Boundary-index neighborhood under a cyclic boundary shift `P.shift s`. -/
theorem mem_bdryN_shift_iff (P : PinchedDisk K) (s : Fin 6) {x : ι} {k : Fin 6} :
    k ∈ (P.shift s).bdryN x ↔ (⟨(s.1 + k.1) % 6, by omega⟩ : Fin 6) ∈ P.bdryN x := by
  rw [(P.shift s).mem_bdryN_iff, P.mem_bdryN_iff, shift_v, shift_S]

/-- Boundary vertex projection `P.z k : ι`: the vertex of `{P.a, P.b, P.c}` such that
`P.proj (P.v k) = some (P.z k)` (defaulting to `P.a` if `P.proj (P.v k) = none`). -/
@[expose] def z (P : PinchedDisk K) (k : Fin 6) : ι := (P.proj (P.v k)).getD P.a

theorem z_def (P : PinchedDisk K) (k : Fin 6) : P.z k = (P.proj (P.v k)).getD P.a := rfl

@[simp, grind =] theorem shift_z (P : PinchedDisk K) (s k : Fin 6) :
    (P.shift s).z k = P.z ⟨(s.1 + k.1) % 6, by omega⟩ := rfl

private lemma adj_of_mem_lift {P : PinchedDisk K} (t : {t : Finset ι // t ∈ K ∧ t.card = 3})
    {u w : ι ⊕ Fin 4} (hne : u ≠ w) (hu : u ∈ (P.lift t).1) (hw : w ∈ (P.lift t).1) :
    P.S.oneSkeleton.Adj u w := by
  classical
  exact oneSkeleton_adj.mpr ⟨hne, (P.S.isRelLowerSet_faces (P.lift t).2.1).2
    (by simp [Finset.insert_subset_iff, hu, hw]) (Finset.insert_nonempty _ _)⟩

end DataAPI

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}

/-- Predicate asserting that `P : PinchedDisk K` is a well-formed coned cut-disk sphere obtained by
cutting `K` along a one-sided nonfacial triangle `{P.a, P.b, P.c}`. -/
def IsPinchedSphere (P : PinchedDisk K) : Prop :=
  K.IsNonfacialTriangle P.a P.b P.c ∧
  P.S.IsClosedSurfaceTriangulation ∧
  P.S.eulerChar = 2 ∧
  (∀ t, (P.lift t).1.image P.proj = t.1.image some) ∧
  (∀ t w, w ∈ t.1 → w ∉ ({P.a, P.b, P.c} : Finset ι) → Sum.inl w ∈ (P.lift t).1) ∧
  (∀ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3},
    Sum.inr 3 ∈ s.1 ∨ ∃ t, s = P.lift t) ∧
  (∀ u : ι ⊕ Fin 4,
    P.proj u ∈ ({some P.a, some P.b, some P.c} : Finset (Option ι)) →
    ∃ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3}, Sum.inr 3 ∈ s.1 ∧ u ∈ s.1) ∧
  (∀ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3},
    Sum.inr 3 ∈ s.1 → ∀ w : ι, w ∉ ({P.a, P.b, P.c} : Finset ι) → Sum.inl w ∉ s.1) ∧
  (∀ t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3},
    (t₁.1 ∩ t₂.1).card = 2 → ¬ (t₁.1 ∩ t₂.1 ⊆ ({P.a, P.b, P.c} : Finset ι)) →
    ((P.lift t₁).1 ∩ (P.lift t₂).1).card = 2 ∧
      ((P.lift t₁).1 ∩ (P.lift t₂).1).image P.proj = (t₁.1 ∩ t₂.1).image some) ∧
  Function.Injective P.v ∧
  (P.S.vertexLink (Sum.inr 3)).vertices = Set.range P.v ∧
  (∀ i j : Fin 6,
    (P.S.vertexLink (Sum.inr 3)).oneSkeleton.Adj (P.v i) (P.v j) ↔ cycAdj 6 i j)

theorem isPinchedSphere_def (P : PinchedDisk K) :
    P.IsPinchedSphere ↔
      K.IsNonfacialTriangle P.a P.b P.c ∧
      P.S.IsClosedSurfaceTriangulation ∧
      P.S.eulerChar = 2 ∧
      (∀ t, (P.lift t).1.image P.proj = t.1.image some) ∧
      (∀ t w, w ∈ t.1 → w ∉ ({P.a, P.b, P.c} : Finset ι) → Sum.inl w ∈ (P.lift t).1) ∧
      (∀ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3},
        Sum.inr 3 ∈ s.1 ∨ ∃ t, s = P.lift t) ∧
      (∀ u : ι ⊕ Fin 4,
        P.proj u ∈ ({some P.a, some P.b, some P.c} : Finset (Option ι)) →
        ∃ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3}, Sum.inr 3 ∈ s.1 ∧ u ∈ s.1) ∧
      (∀ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3},
        Sum.inr 3 ∈ s.1 → ∀ w : ι, w ∉ ({P.a, P.b, P.c} : Finset ι) → Sum.inl w ∉ s.1) ∧
      (∀ t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3},
        (t₁.1 ∩ t₂.1).card = 2 → ¬ (t₁.1 ∩ t₂.1 ⊆ ({P.a, P.b, P.c} : Finset ι)) →
        ((P.lift t₁).1 ∩ (P.lift t₂).1).card = 2 ∧
          ((P.lift t₁).1 ∩ (P.lift t₂).1).image P.proj = (t₁.1 ∩ t₂.1).image some) ∧
      Function.Injective P.v ∧
      (P.S.vertexLink (Sum.inr 3)).vertices = Set.range P.v ∧
      (∀ i j : Fin 6,
        (P.S.vertexLink (Sum.inr 3)).oneSkeleton.Adj (P.v i) (P.v j) ↔ cycAdj 6 i j) := by rfl

@[simp, grind =]
theorem isPinchedSphere_iff {P : PinchedDisk K} :
    P.IsPinchedSphere ↔
      K.IsNonfacialTriangle P.a P.b P.c ∧
      P.S.IsClosedSurfaceTriangulation ∧
      P.S.eulerChar = 2 ∧
      (∀ t, (P.lift t).1.image P.proj = t.1.image some) ∧
      (∀ t w, w ∈ t.1 → w ∉ ({P.a, P.b, P.c} : Finset ι) → Sum.inl w ∈ (P.lift t).1) ∧
      (∀ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3},
        Sum.inr 3 ∈ s.1 ∨ ∃ t, s = P.lift t) ∧
      (∀ u : ι ⊕ Fin 4,
        P.proj u ∈ ({some P.a, some P.b, some P.c} : Finset (Option ι)) →
        ∃ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3}, Sum.inr 3 ∈ s.1 ∧ u ∈ s.1) ∧
      (∀ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3},
        Sum.inr 3 ∈ s.1 → ∀ w : ι, w ∉ ({P.a, P.b, P.c} : Finset ι) → Sum.inl w ∉ s.1) ∧
      (∀ t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3},
        (t₁.1 ∩ t₂.1).card = 2 → ¬ (t₁.1 ∩ t₂.1 ⊆ ({P.a, P.b, P.c} : Finset ι)) →
        ((P.lift t₁).1 ∩ (P.lift t₂).1).card = 2 ∧
          ((P.lift t₁).1 ∩ (P.lift t₂).1).image P.proj = (t₁.1 ∩ t₂.1).image some) ∧
      Function.Injective P.v ∧
      (P.S.vertexLink (Sum.inr 3)).vertices = Set.range P.v ∧
      (∀ i j : Fin 6,
        (P.S.vertexLink (Sum.inr 3)).oneSkeleton.Adj (P.v i) (P.v j) ↔ cycAdj 6 i j) := by rfl

theorem IsPinchedSphere.hnf {P : PinchedDisk K} (hP : P.IsPinchedSphere) :
    K.IsNonfacialTriangle P.a P.b P.c := hP.1

theorem IsPinchedSphere.hS {P : PinchedDisk K} (hP : P.IsPinchedSphere) :
    P.S.IsClosedSurfaceTriangulation := hP.2.1

theorem IsPinchedSphere.hS_chi {P : PinchedDisk K} (hP : P.IsPinchedSphere) :
    P.S.eulerChar = 2 := hP.2.2.1

theorem IsPinchedSphere.proj_lift {P : PinchedDisk K} (hP : P.IsPinchedSphere)
    (t : {t : Finset ι // t ∈ K ∧ t.card = 3}) :
    (P.lift t).1.image P.proj = t.1.image some := hP.2.2.2.1 t

theorem IsPinchedSphere.hlift_inl {P : PinchedDisk K} (hP : P.IsPinchedSphere)
    (t : {t : Finset ι // t ∈ K ∧ t.card = 3}) (w : ι) (hw : w ∈ t.1)
    (hwnot : w ∉ ({P.a, P.b, P.c} : Finset ι)) : Sum.inl w ∈ (P.lift t).1 :=
  hP.2.2.2.2.1 t w hw hwnot

theorem IsPinchedSphere.hS_tri {P : PinchedDisk K} (hP : P.IsPinchedSphere)
    (s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3}) :
    Sum.inr 3 ∈ s.1 ∨ ∃ t, s = P.lift t := hP.2.2.2.2.2.1 s

theorem IsPinchedSphere.hbdry_apex {P : PinchedDisk K} (hP : P.IsPinchedSphere) (u : ι ⊕ Fin 4)
    (hu : P.proj u ∈ ({some P.a, some P.b, some P.c} : Finset (Option ι))) :
    ∃ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3}, Sum.inr 3 ∈ s.1 ∧ u ∈ s.1 :=
  hP.2.2.2.2.2.2.1 u hu

theorem IsPinchedSphere.hapex_no_int {P : PinchedDisk K} (hP : P.IsPinchedSphere)
    (s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3}) (hs : Sum.inr 3 ∈ s.1)
    (w : ι) (hw : w ∉ ({P.a, P.b, P.c} : Finset ι)) : Sum.inl w ∉ s.1 :=
  hP.2.2.2.2.2.2.2.1 s hs w hw

theorem IsPinchedSphere.hlift_inter {P : PinchedDisk K} (hP : P.IsPinchedSphere)
    (t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}) (hc : (t₁.1 ∩ t₂.1).card = 2)
    (hns : ¬ (t₁.1 ∩ t₂.1 ⊆ ({P.a, P.b, P.c} : Finset ι))) :
    ((P.lift t₁).1 ∩ (P.lift t₂).1).card = 2 ∧
      ((P.lift t₁).1 ∩ (P.lift t₂).1).image P.proj = (t₁.1 ∩ t₂.1).image some :=
  hP.2.2.2.2.2.2.2.2.1 t₁ t₂ hc hns

theorem IsPinchedSphere.hv_inj {P : PinchedDisk K} (hP : P.IsPinchedSphere) :
    Function.Injective P.v := hP.2.2.2.2.2.2.2.2.2.1

theorem IsPinchedSphere.hv_verts {P : PinchedDisk K} (hP : P.IsPinchedSphere) :
    (P.S.vertexLink (Sum.inr 3)).vertices = Set.range P.v := hP.2.2.2.2.2.2.2.2.2.2.1

theorem IsPinchedSphere.hv_adj {P : PinchedDisk K} (hP : P.IsPinchedSphere) (i j : Fin 6) :
    (P.S.vertexLink (Sum.inr 3)).oneSkeleton.Adj (P.v i) (P.v j) ↔ cycAdj 6 i j :=
  hP.2.2.2.2.2.2.2.2.2.2.2 i j

/-- `IsPinchedSphere` is preserved under cyclic shifts `P.shift s` of the boundary enumeration. -/
theorem IsPinchedSphere.shift {P : PinchedDisk K} (hP : P.IsPinchedSphere) (s : Fin 6) :
    (P.shift s).IsPinchedSphere := by
  refine ⟨hP.hnf, hP.hS, hP.hS_chi, hP.proj_lift, hP.hlift_inl, hP.hS_tri, hP.hbdry_apex,
    hP.hapex_no_int, hP.hlift_inter,
    fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj (hP.hv_inj h); omega),
    hP.hv_verts.trans (Set.ext fun u ↦
      ⟨fun ⟨i, hi⟩ ↦ ⟨⟨(i.1 + 6 - s.1) % 6, by omega⟩, by
          have hidx : (⟨(s.1 + (i.1 + 6 - s.1) % 6) % 6, by omega⟩ : Fin 6) = i :=
            Fin.ext (by dsimp only; omega)
          exact (congrArg P.v hidx).trans hi⟩,
       fun h ↦ by rcases h with ⟨k, hk⟩; exact ⟨⟨(s.1 + k.1) % 6, by omega⟩, hk⟩⟩),
    fun i j ↦ by simp only [shift_S, shift_v, hP.hv_adj, cycAdj_iff]; omega⟩

end PinchedDisk

/-- Every combinatorially irreducible closed surface triangulation `K` with $\chi(K) = 1$ admits
a `PinchedDisk` satisfying `IsPinchedSphere`. -/
theorem exists_pinchedDisk {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 1)
    (hirr : K.IsCombinatoriallyIrreducible) :
    ∃ P : PinchedDisk K, P.IsPinchedSphere := by
  have h5 : 5 ≤ Nat.card ι :=
    le_trans (by omega) (hK.six_le_natCard_of_eulerChar_le_one (by omega))
  obtain ⟨u₀⟩ := hK.isSurfaceTriangulation.nonempty
  obtain ⟨v₀, huv₀⟩ := Set.nonempty_of_ncard_ne_zero (by
    have h3 := (isInteriorVertex_iff.mp (hK.isInteriorVertex u₀)).three_le_ncard_vertices
    rw [show (K.vertexLink u₀).vertices = {w : ι | K.oneSkeleton.Adj u₀ w} from
      Set.ext fun _ ↦ mem_vertices_vertexLink_iff] at h3; omega :
    ({w : ι | K.oneSkeleton.Adj u₀ w}).ncard ≠ 0)
  have hrod : K.IsCombinatorialRod u₀ v₀ := by
    by_contra hnr
    exact isCombinatoriallyIrreducible_iff.mp hirr u₀ v₀
      (isCombinatorialCable_iff.mpr ⟨huv₀, hnr⟩)
  obtain ⟨w₀, hnf⟩ := inNonfacialTriangle_iff.mp
    ((hK.isCombinatorialRod_iff_inNonfacialTriangle h5).mp hrod)
  obtain ⟨hab, hbc, hac, -, -, -, -⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
  have hconn := hK.cutDualGraph_connected_of_eulerChar_eq_one hchi hirr hnf
  rcases hK.exists_cap2_or_pinch_of_connected hnf hconn with hle0 |
    ⟨S, lift, hS, hSchi, hproj, hinl, htri, hbdry, hno_int, hinter⟩
  · omega
  · have hverts_eq : (S.vertexLink (Sum.inr 3)).vertices =
        ({Sum.inl u₀, Sum.inl v₀, Sum.inl w₀, Sum.inr 0, Sum.inr 1, Sum.inr 2} :
          Set (ι ⊕ Fin 4)) := Set.ext fun u ↦ by
      rw [mem_vertices_vertexLink_iff]; refine ⟨fun hadj ↦ ?_, fun hu ↦ ?_⟩
      · obtain ⟨s, hsS, hsub, hsc⟩ :=
          hS.isSurfaceTriangulation.isPure_two.exists_coface (oneSkeleton_adj.mp hadj).2
        rcases u with x | i
        · have hx : x ∈ ({u₀, v₀, w₀} : Finset ι) := by_contra fun hxnot ↦
            hno_int ⟨s, hsS, hsc⟩ (hsub (by simp)) x hxnot (hsub (by simp))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp
        · fin_cases i
          · simp
          · simp
          · simp
          · exact (S.oneSkeleton.loopless.irrefl _ hadj).elim
      · have hp : pinchProj u₀ v₀ w₀ u ∈
            ({some u₀, some v₀, some w₀} : Finset (Option ι)) := by
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        obtain ⟨s, hs1, hs2⟩ := hbdry u hp
        exact oneSkeleton_adj.mpr ⟨fun h ↦ by rw [← h] at hp; simp at hp,
          (S.isRelLowerSet_faces s.2.1).2
            (by simp [Finset.insert_subset_iff, hs1, hs2]) (Finset.insert_nonempty _ _)⟩
    have hncard6 : (S.vertexLink (Sum.inr 3)).vertices.ncard = 6 := by
      have : Finite (ι ⊕ Fin 4) := hS.isSurfaceTriangulation.finite
      rw [hverts_eq, Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [hbc]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by simp)]
    obtain ⟨v0, hv0_inj, hv0_verts, hv0_adj⟩ :=
      (isInteriorVertex_iff.mp (hS.isInteriorVertex (Sum.inr 3))).exists_cyclic_enum
    let eqF : Fin 6 ≃ Fin (S.vertexLink (Sum.inr 3)).vertices.ncard := finCongr hncard6.symm
    have hS2 : S.eulerChar = 2 := by omega
    refine ⟨⟨u₀, v₀, w₀, S, lift, v0 ∘ eqF⟩, hnf, hS, hS2, hproj, hinl, htri, hbdry,
      hno_int, hinter, hv0_inj.comp eqF.injective,
      hv0_verts.trans (by ext; simp [eqF.surjective.exists]), fun i j ↦ ?_⟩
    dsimp only; rw [Function.comp_apply, Function.comp_apply, hv0_adj]
    simp only [cycAdj_iff, hncard6]; rfl

/-- Positive witness: the six-vertex real projective plane `projectivePlaneP1` admits a
`PinchedDisk` satisfying `IsPinchedSphere`. -/
theorem exists_isPinchedSphere_projectivePlaneP1 :
    ∃ P : PinchedDisk projectivePlaneP1, P.IsPinchedSphere := by
  have hp1 :=
    isProjectivePlaneTriangulation_iff.mp isProjectivePlaneTriangulation_projectivePlaneP1
  exact exists_pinchedDisk hp1.1 hp1.2.2 isCombinatoriallyIrreducible_projectivePlaneP1

/-- Negative witness: no `P : PinchedDisk sphereTetrahedron` satisfies `P.IsPinchedSphere`, since
every triple of distinct vertices in `Fin 4` is already a face of `sphereTetrahedron`. -/
theorem not_exists_isPinchedSphere_sphereTetrahedron :
    ¬ ∃ P : PinchedDisk sphereTetrahedron, P.IsPinchedSphere := by
  rintro ⟨P, hP⟩
  obtain ⟨hab, hbc, hac, -, -, -, hnot⟩ := isNonfacialTriangle_iff_not_mem.mp hP.hnf
  have hmem : ({P.a, P.b, P.c} : Finset (Fin 4)) ∈ standardSuccSimplexBoundary 2 := by
    rw [mem_standardSuccSimplexBoundary_iff]
    refine ⟨Finset.insert_nonempty _ _, Finset.ssubset_univ_iff.mpr fun huniv ↦ ?_⟩
    have hc := congrArg Finset.card huniv
    rw [card_triple hab hac hbc, Finset.card_univ, Fintype.card_fin] at hc; omega
  exact hnot ((congrArg (fun K : AbstractSimplicialComplex (Fin 4) ↦
    ({P.a, P.b, P.c} : Finset (Fin 4)) ∈ K) sphereTetrahedron_def).mpr hmem)

namespace PinchedDisk
namespace IsPinchedSphere

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι} {P : PinchedDisk K}

/-- No boundary vertex `P.v i` equals the cone apex `Sum.inr 3`. -/
theorem v_ne_apex (hP : P.IsPinchedSphere) (i : Fin 6) : P.v i ≠ Sum.inr 3 := fun h ↦
  P.S.oneSkeleton.loopless.irrefl _
    (h ▸ mem_vertices_vertexLink_iff.mp (hP.hv_verts ▸ Set.mem_range_self i))

/-- A vertex `u : ι ⊕ Fin 4` lies on `Set.range P.v` iff `P.proj u` lies in
`{some P.a, some P.b, some P.c}`. -/
theorem mem_range_v_iff (hP : P.IsPinchedSphere) (u : ι ⊕ Fin 4) :
    u ∈ Set.range P.v ↔ P.proj u ∈ ({some P.a, some P.b, some P.c} : Finset (Option ι)) := by
  rw [← hP.hv_verts, mem_vertices_vertexLink_iff]; refine ⟨fun hadj ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨s, hsS, hsub, hsc⟩ :=
      hP.hS.isSurfaceTriangulation.isPure_two.exists_coface (oneSkeleton_adj.mp hadj).2
    rcases u with x | i
    · simp only [proj_inl, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
      exact by_contra fun hx ↦
        hP.hapex_no_int ⟨s, hsS, hsc⟩ (hsub (by simp)) x (by simpa using hx) (hsub (by simp))
    · fin_cases i
      · simp
      · simp
      · simp
      · exact (P.S.oneSkeleton.loopless.irrefl _ hadj).elim
  · obtain ⟨s, hs1, hs2⟩ := hP.hbdry_apex u hp
    exact oneSkeleton_adj.mpr ⟨fun h ↦ by rw [← h] at hp; simp at hp,
      (P.S.isRelLowerSet_faces s.2.1).2
        (by simp [Finset.insert_subset_iff, hs1, hs2]) (Finset.insert_nonempty _ _)⟩

/-- An interior vertex `Sum.inl x` (`x ∉ {P.a, P.b, P.c}`) is not on the boundary $6$-cycle. -/
theorem inl_not_mem_range_v (hP : P.IsPinchedSphere) {x : ι}
    (hx : x ∉ ({P.a, P.b, P.c} : Finset ι)) : Sum.inl x ∉ Set.range P.v := by
  rw [hP.mem_range_v_iff]; simpa using hx

private lemma inl_ne_v (hP : P.IsPinchedSphere) {x : ι}
    (hx : x ∉ ({P.a, P.b, P.c} : Finset ι)) (r : Fin 6) : (Sum.inl x : ι ⊕ Fin 4) ≠ P.v r :=
  fun h ↦ hP.inl_not_mem_range_v hx ⟨r, h.symm⟩

/-- Every vertex `u : ι ⊕ Fin 4` is either the cone apex `Sum.inr 3`, a boundary vertex in
`Set.range P.v`, or an interior vertex `Sum.inl x` with `x ∉ {P.a, P.b, P.c}`. -/
theorem eq_apex_or_mem_range_v_or_inl (hP : P.IsPinchedSphere) (u : ι ⊕ Fin 4) :
    u = Sum.inr 3 ∨ u ∈ Set.range P.v ∨
      ∃ x : ι, x ∉ ({P.a, P.b, P.c} : Finset ι) ∧ u = Sum.inl x := by
  by_cases hr : u ∈ Set.range P.v
  · exact Or.inr (Or.inl hr)
  · rcases u with x | k
    · exact Or.inr (Or.inr
        ⟨x, fun hx ↦ hr ((hP.mem_range_v_iff _).mpr (by simpa using hx)), rfl⟩)
    · fin_cases k
      · exact (hr ((hP.mem_range_v_iff _).mpr (by simp))).elim
      · exact (hr ((hP.mem_range_v_iff _).mpr (by simp))).elim
      · exact (hr ((hP.mem_range_v_iff _).mpr (by simp))).elim
      · exact Or.inl rfl

/-- Specification of `P.z k`: it lies in `{P.a, P.b, P.c}` and lifts `P.proj (P.v k)`. -/
theorem z_spec (hP : P.IsPinchedSphere) (k : Fin 6) :
    P.z k ∈ ({P.a, P.b, P.c} : Finset ι) ∧ P.proj (P.v k) = some (P.z k) := by
  have hk := (hP.mem_range_v_iff (P.v k)).mp (Set.mem_range_self k)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h <;> simp [z_def, h]

/-- The triangle lifting map `P.lift` is injective. -/
theorem lift_inj (hP : P.IsPinchedSphere) : Function.Injective P.lift := fun t₁ t₂ h ↦
  Subtype.ext (Finset.image_injective (Option.some_injective ι)
    ((hP.proj_lift t₁).symm.trans
      ((congrArg (Finset.image P.proj) (congrArg Subtype.val h)).trans (hP.proj_lift t₂))))

/-- No lifted triangle contains the cone apex `Sum.inr 3`. -/
theorem apex_not_mem_lift (hP : P.IsPinchedSphere) (t : {t : Finset ι // t ∈ K ∧ t.card = 3}) :
    (Sum.inr 3 : ι ⊕ Fin 4) ∉ (P.lift t).1 := fun hm ↦ by
  have h1 := (hP.proj_lift t) ▸ Finset.mem_image_of_mem P.proj hm
  obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h1; simp at hw

/-- Each consecutive boundary edge forms a cone triangle with `Sum.inr 3` in `P.S`. -/
theorem apex_tri_mem (hP : P.IsPinchedSphere) (i : Fin 6) :
    ({Sum.inr 3, P.v i, P.v (cycNext (by decide) i)} : Finset (ι ⊕ Fin 4)) ∈ P.S :=
  (oneSkeleton_vertexLink_adj_iff.mp ((hP.hv_adj i _).mpr
    (cycAdj_iff.mpr (Or.inl (cycNext_val (by decide) i))))).2.2.2

/-- A vertex `u` is adjacent to the cone apex `Sum.inr 3` in `P.S` iff `u ∈ Set.range P.v`. -/
theorem apex_adj_iff (hP : P.IsPinchedSphere) (u : ι ⊕ Fin 4) :
    P.S.oneSkeleton.Adj (Sum.inr 3) u ↔ u ∈ Set.range P.v := by
  rw [← mem_vertices_vertexLink_iff, hP.hv_verts]

/-- A triple `{Sum.inr 3, x, y}` of distinct vertices is a face of `P.S` iff `x, y` are consecutive
vertices on the boundary $6$-cycle `P.v`. -/
theorem apex_tri_iff (hP : P.IsPinchedSphere) {x y : ι ⊕ Fin 4} (hxy : x ≠ y)
    (hxa : x ≠ Sum.inr 3) (hya : y ≠ Sum.inr 3) :
    ({Sum.inr 3, x, y} : Finset (ι ⊕ Fin 4)) ∈ P.S ↔
      ∃ i j : Fin 6, P.v i = x ∧ P.v j = y ∧ cycAdj 6 i j := by
  refine ⟨fun hm ↦ ?_, ?_⟩
  · have hlk : (P.S.vertexLink (Sum.inr 3)).oneSkeleton.Adj x y :=
      oneSkeleton_vertexLink_adj_iff.mpr ⟨hxy, hxa.symm, hya.symm, hm⟩
    obtain ⟨i, rfl⟩ :=
      hP.hv_verts ▸ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hlk.symm
    obtain ⟨j, rfl⟩ :=
      hP.hv_verts ▸ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hlk
    exact ⟨i, j, rfl, rfl, (hP.hv_adj i j).mp hlk⟩
  · rintro ⟨i, j, rfl, rfl, hcyc⟩
    exact (oneSkeleton_vertexLink_adj_iff.mp ((hP.hv_adj i j).mpr hcyc)).2.2.2

/-- Every edge `{u, w}` of `P.S` avoiding `Sum.inr 3` lies in a lifted triangle `P.lift t`. -/
theorem exists_lift_of_adj_ne_apex (hP : P.IsPinchedSphere) {u w : ι ⊕ Fin 4}
    (hadj : P.S.oneSkeleton.Adj u w) (hu : u ≠ Sum.inr 3) (hw : w ≠ Sum.inr 3) :
    ∃ t : {t : Finset ι // t ∈ K ∧ t.card = 3},
      ({u, w} : Finset (ι ⊕ Fin 4)) ⊆ (P.lift t).1 := by
  obtain ⟨z₁, z₂, hz12, hz1u, hz1w, hz2u, hz2w, hm1, hm2, -⟩ :=
    hP.hS.exists_two_triangles_of_edge hadj
  obtain ⟨z, hzu, hzw, hza, hmz⟩ : ∃ z, z ≠ u ∧ z ≠ w ∧ z ≠ Sum.inr 3 ∧
      ({u, w, z} : Finset _) ∈ P.S :=
    if h1 : z₁ = Sum.inr 3 then ⟨z₂, hz2u, hz2w, fun h2 ↦ hz12 (h1.trans h2.symm), hm2⟩
    else ⟨z₁, hz1u, hz1w, h1, hm1⟩
  obtain ⟨t, ht⟩ := (hP.hS_tri ⟨_, hmz, card_triple hadj.ne hzu.symm hzw.symm⟩).resolve_left
    (by simp [hu.symm, hw.symm, hza.symm])
  exact ⟨t, by rw [← congrArg Subtype.val ht]; simp [Finset.insert_subset_iff]⟩

private lemma exists_v_in_lift (hP : P.IsPinchedSphere)
    (t : {t : Finset ι // t ∈ K ∧ t.card = 3})
    {x : ι} (hxt : x ∈ t.1) (hx : x ∈ ({P.a, P.b, P.c} : Finset ι)) :
    ∃ r : Fin 6, P.v r ∈ (P.lift t).1 ∧ P.proj (P.v r) = some x := by
  obtain ⟨u, hut, hup⟩ := Finset.mem_image.mp
    ((hP.proj_lift t) ▸ Finset.mem_image_of_mem some hxt)
  obtain ⟨r, rfl⟩ := (hP.mem_range_v_iff u).mpr (by rw [hup]; simpa using hx)
  exact ⟨r, hut, hup⟩

/-- `(D1)` No boundary chords: two boundary vertices `P.v i` and `P.v j` are adjacent in `P.S`
iff `i` and `j` are cyclically adjacent in `Fin 6`. -/
theorem v_adj_iff (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    (i j : Fin 6) : P.S.oneSkeleton.Adj (P.v i) (P.v j) ↔ cycAdj 6 i j := by
  have : Finite ι := hK.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  let TriK := {t : Finset ι // t ∈ K ∧ t.card = 3}
  have : Finite TriK := (hK.isSurfaceTriangulation.finite_faces.subset
    (t := {t | t ∈ K ∧ t.card = 3}) fun _ h ↦ h.1).to_subtype
  let _ := Fintype.ofFinite TriK
  have hcyc_adj : ∀ a' b' : Fin 6, cycAdj 6 a' b' → P.S.oneSkeleton.Adj (P.v a') (P.v b') :=
    fun a' b' hc ↦ adj_of_mem_triple (hP.hv_inj.ne fun h ↦ by
      subst h; simp [cycAdj_iff] at hc; fin_cases a' <;> simp at hc)
      ((show ({P.v a', P.v b', Sum.inr 3} : Finset _) = {Sum.inr 3, P.v a', P.v b'} by
          ext; simp; tauto) ▸ (oneSkeleton_vertexLink_adj_iff.mp ((hP.hv_adj a' b').mpr hc)).2.2.2)
  refine ⟨fun hadj ↦ by_contra fun hncyc ↦ ?_, hcyc_adj i j⟩
  obtain ⟨hab, hbc, hac, hadj_ab, hadj_bc, hadj_ac, hnot_abc⟩ :=
    isNonfacialTriangle_iff_not_mem.mp hP.hnf
  have hlift_cap2 : ∀ t : TriK,
      ((P.lift t).1.filter (· ∈ Set.range P.v)).card ≤ 2 := fun t ↦ by
    by_contra hgt
    have hle := Finset.card_le_card (Finset.filter_subset (· ∈ Set.range P.v) (P.lift t).1)
    have heq := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (· ∈ Set.range P.v) (P.lift t).1)
      (by rw [(P.lift t).2.2] at hle ⊢; omega)
    have hsub_abc : t.1 ⊆ ({P.a, P.b, P.c} : Finset ι) := fun w hw ↦ by
      obtain ⟨u, hut, hu⟩ := Finset.mem_image.mp
        ((hP.proj_lift t) ▸ Finset.mem_image_of_mem some hw)
      have hp := (hP.mem_range_v_iff u).mp (Finset.mem_filter.mp (heq ▸ hut)).2
      rw [hu] at hp; simpa using hp
    exact hnot_abc ((Finset.eq_of_subset_of_card_le hsub_abc
      (by rw [t.2.2, card_triple hab hac hbc])) ▸ t.2.1)
  let SubT : Finset TriK := Finset.univ.filter fun t ↦
    2 ≤ (t.1 ∩ ({P.a, P.b, P.c} : Finset ι)).card
  have hSubT_le : SubT.card ≤ 6 := by
    obtain ⟨w1, w2, -, -, -, -, -, -, -, hall_ab⟩ := hK.exists_two_triangles_of_edge hadj_ab
    obtain ⟨u1, u2, -, -, -, -, -, -, -, hall_bc⟩ := hK.exists_two_triangles_of_edge hadj_bc
    obtain ⟨z1, z2, -, -, -, -, -, -, -, hall_ac⟩ := hK.exists_two_triangles_of_edge hadj_ac
    let SixF : Finset (Finset ι) :=
      {{P.a, P.b, w1}, {P.a, P.b, w2}, {P.b, P.c, u1}, {P.b, P.c, u2},
       {P.a, P.c, z1}, {P.a, P.c, z2}}
    have hSix : SixF.card ≤ 6 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))))))
    have hsub6 : SubT.image Subtype.val ⊆ SixF := fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨d, hd1, hd2⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp ht).2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hd2
      have hx := (Finset.subset_inter_iff.mp hd1).2 (Finset.mem_insert_self x {y})
      have hy := (Finset.subset_inter_iff.mp hd1).2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hpair_sub : ({x, y} : Finset ι) ⊆ t.1 := (Finset.subset_inter_iff.mp hd1).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · rcases hall_ab t.1 t.2.1 t.2.2 hpair_sub with h | h <;> simp [SixF, h]
      · rcases hall_ac t.1 t.2.1 t.2.2 hpair_sub with h | h <;> simp [SixF, h]
      · rcases hall_ab t.1 t.2.1 t.2.2 (by rwa [Finset.pair_comm]) with h | h <;> simp [SixF, h]
      · exact (hxy rfl).elim
      · rcases hall_bc t.1 t.2.1 t.2.2 hpair_sub with h | h <;> simp [SixF, h]
      · rcases hall_ac t.1 t.2.1 t.2.2 (by rwa [Finset.pair_comm]) with h | h <;> simp [SixF, h]
      · rcases hall_bc t.1 t.2.1 t.2.2 (by rwa [Finset.pair_comm]) with h | h <;> simp [SixF, h]
      · exact (hxy rfl).elim
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact (Finset.card_le_card hsub6).trans hSix
  have hex_lift_edge : ∀ p q : Fin 6, P.S.oneSkeleton.Adj (P.v p) (P.v q) →
      ∃ t ∈ SubT, ({P.v p, P.v q} : Finset _) ⊆ (P.lift t).1 := fun p q hpq ↦ by
    obtain ⟨t, hsub⟩ := hP.exists_lift_of_adj_ne_apex hpq (hP.v_ne_apex p) (hP.v_ne_apex q)
    have hinj_pq : P.proj (P.v p) ≠ P.proj (P.v q) := fun heq ↦ by
      obtain ⟨w, -, -, hlt⟩ := exists_third_of_card_three hpq.ne hsub (P.lift t).2.2
      have hcard_img : ((P.lift t).1.image P.proj).card ≤ 2 := by
        rw [← hlt, Finset.image_insert, Finset.image_insert, Finset.image_singleton, heq,
          Finset.insert_idem]; exact Finset.card_le_two
      rw [hP.proj_lift, Finset.card_image_of_injective _ (Option.some_injective ι), t.2.2]
        at hcard_img; omega
    have hmem_t : ∀ r : Fin 6, P.v r ∈ (P.lift t).1 →
        ∃ x ∈ t.1 ∩ {P.a, P.b, P.c}, P.proj (P.v r) = some x := fun r hvr ↦ by
      obtain ⟨x, hxt, hx⟩ := Finset.mem_image.mp
        ((hP.proj_lift t) ▸ Finset.mem_image_of_mem P.proj hvr)
      have hxr := (hP.mem_range_v_iff (P.v r)).mp (Set.mem_range_self r)
      rw [← hx] at hxr; exact ⟨x, Finset.mem_inter.mpr ⟨hxt, by simpa using hxr⟩, hx.symm⟩
    obtain ⟨x, hx, hxp⟩ := hmem_t p (hsub (by simp))
    obtain ⟨y, hy, hyq⟩ := hmem_t q (hsub (by simp))
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsub⟩
    simpa [Finset.card_pair (fun h : x = y ↦ hinj_pq (hxp.trans (h ▸ hyq.symm)))] using
      Finset.card_le_card (by simp [Finset.insert_subset_iff, hx, hy] :
        ({x, y} : Finset ι) ⊆ t.1 ∩ {P.a, P.b, P.c})
  have huniq_pair : ∀ (t : TriK) (p₁ q₁ p₂ q₂ : Fin 6),
      p₁ ≠ q₁ → p₂ ≠ q₂ → ({P.v p₁, P.v q₁} : Finset _) ⊆ (P.lift t).1 →
      ({P.v p₂, P.v q₂} : Finset _) ⊆ (P.lift t).1 →
      ({p₁, q₁} : Finset (Fin 6)) = {p₂, q₂} := by
    intro t p₁ q₁ p₂ q₂ h1 h2 hs1 hs2
    have hf : ∀ p q : Fin 6, ({P.v p, P.v q} : Finset _) ⊆ (P.lift t).1 →
        ({P.v p, P.v q} : Finset _) ⊆ (P.lift t).1.filter (· ∈ Set.range P.v) :=
      fun p q hs u hu ↦ Finset.mem_filter.mpr ⟨hs hu, (Finset.mem_insert.mp hu).elim
        (· ▸ Set.mem_range_self _) (fun h' ↦
          Finset.mem_singleton.mp h' ▸ Set.mem_range_self _)⟩
    have he1 := Finset.eq_of_subset_of_card_le (hf p₁ q₁ hs1)
      ((hlift_cap2 t).trans (by rw [Finset.card_pair (hP.hv_inj.ne h1)]))
    have he2 := Finset.eq_of_subset_of_card_le (hf p₂ q₂ hs2)
      ((hlift_cap2 t).trans (by rw [Finset.card_pair (hP.hv_inj.ne h2)]))
    exact Finset.image_injective hP.hv_inj (by simpa [Finset.image_insert] using he1.trans he2.symm)
  let f : Fin 6 → TriK := fun k ↦ (hex_lift_edge k (cycNext (by decide) k)
    (hcyc_adj k _ (cycAdj_iff.mpr (Or.inl (cycNext_val (by decide) k))))).choose
  have hf_spec : ∀ k : Fin 6, f k ∈ SubT ∧
      ({P.v k, P.v (cycNext (by decide) k)} : Finset _) ⊆ (P.lift (f k)).1 := fun k ↦
    (hex_lift_edge k (cycNext (by decide) k)
      (hcyc_adj k _ (cycAdj_iff.mpr (Or.inl (cycNext_val (by decide) k))))).choose_spec
  have hval_mem : ∀ a b : Fin 6, a ∈ ({b, cycNext (by decide) b} : Finset (Fin 6)) →
      a.1 = b.1 ∨ a.1 = (b.1 + 1) % 6 := fun a b hm ↦ by simpa [Fin.ext_iff] using hm
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
    have hp := huniq_pair (f k₁) k₁ (cycNext (by decide) k₁) k₂ (cycNext (by decide) k₂)
      (cycNext6_ne k₁) (cycNext6_ne k₂) (hf_spec k₁).2 (heq ▸ (hf_spec k₂).2)
    have hm1 := hval_mem k₁ k₂ (hp ▸ Finset.mem_insert_self _ _)
    have hm2 := hval_mem (cycNext (by decide) k₁) k₂
      (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [cycNext_val] at hm2; exact Fin.ext (by omega)
  obtain ⟨t_ch, ht_ch, hsub_ch⟩ := hex_lift_edge i j hadj
  have ht_ne : ∀ k : Fin 6, f k ≠ t_ch := fun k heq ↦ by
    have hp := huniq_pair t_ch i j k (cycNext (by decide) k)
      (hP.hv_inj.ne_iff.mp hadj.ne) (cycNext6_ne k) hsub_ch (heq ▸ (hf_spec k).2)
    have hi := hval_mem i k (hp ▸ Finset.mem_insert_self _ _)
    have hj := hval_mem j k (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hij_ne : i.1 ≠ j.1 := fun h ↦ hadj.ne (congrArg P.v (Fin.ext h))
    exact hncyc (cycAdj_iff.mpr (by omega))
  have h7 : (insert t_ch (Finset.univ.image f)).card = 7 := by
    rw [Finset.card_insert_of_notMem (by simp [ht_ne]),
      Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hsub7 : insert t_ch (Finset.univ.image f) ⊆ SubT :=
    Finset.insert_subset_iff.mpr ⟨ht_ch, fun t ht ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht; exact (hf_spec k).1⟩
  have hle7 := (Finset.card_le_card hsub7).trans hSubT_le
  omega

/-- `P.proj` is injective on the vertices of any lifted triangle `(P.lift t).1`. -/
theorem proj_injOn_lift (hP : P.IsPinchedSphere) (t : {t : Finset ι // t ∈ K ∧ t.card = 3}) :
    Set.InjOn P.proj ((P.lift t).1 : Set (ι ⊕ Fin 4)) :=
  Finset.injOn_of_card_image_eq (by
    rw [hP.proj_lift, Finset.card_image_of_injective _ (Option.some_injective ι), t.2.2,
      (P.lift t).2.2])

/-- Any edge `{u, w}` of `P.S` avoiding `Sum.inr 3` projects under `P.proj` to an edge of `K`. -/
theorem proj_adj_of_adj_ne_apex (hP : P.IsPinchedSphere) {u w : ι ⊕ Fin 4}
    (hadj : P.S.oneSkeleton.Adj u w) (hu : u ≠ Sum.inr 3) (hw : w ≠ Sum.inr 3) :
    ∃ x y : ι, P.proj u = some x ∧ P.proj w = some y ∧ K.oneSkeleton.Adj x y := by
  obtain ⟨t, hsub⟩ := hP.exists_lift_of_adj_ne_apex hadj hu hw
  have hu_in : u ∈ (P.lift t).1 := hsub (by simp)
  have hw_in : w ∈ (P.lift t).1 := hsub (by simp)
  obtain ⟨x, hxt, hxu⟩ := Finset.mem_image.mp
    ((hP.proj_lift t) ▸ Finset.mem_image_of_mem P.proj hu_in)
  obtain ⟨y, hyt, hyw⟩ := Finset.mem_image.mp
    ((hP.proj_lift t) ▸ Finset.mem_image_of_mem P.proj hw_in)
  exact ⟨x, y, hxu.symm, hyw.symm, oneSkeleton_adj.mpr
    ⟨fun h ↦ hadj.ne (hP.proj_injOn_lift t hu_in hw_in (hxu.symm.trans (h ▸ hyw))),
     (K.isRelLowerSet_faces t.2.1).2 (by simp [Finset.insert_subset_iff, hxt, hyt])
       (Finset.insert_nonempty x {y})⟩⟩

private lemma proj_inr_mem_abc {k : Fin 4} {x : ι}
    (hp : P.proj (Sum.inr k) = some x) : x ∈ ({P.a, P.b, P.c} : Finset ι) := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    proj_inr_zero, proj_inr_one, proj_inr_two, proj_inr_three,
    Option.some.injEq, reduceCtorEq] at hp <;> (subst hp; simp)

/-- `(D2)` General form: no interior vertex `Sum.inl w` (`w ∉ {a, b, c}`) is adjacent in `P.S` to
two distinct boundary vertices `u₁ ≠ u₂` sharing the same `P.proj` value. -/
theorem no_common_int_neighbor (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    {w : ι} (hw : w ∉ ({P.a, P.b, P.c} : Finset ι)) {u₁ u₂ : ι ⊕ Fin 4} {x : ι}
    (hu_ne : u₁ ≠ u₂) (hp1 : P.proj u₁ = some x) (hp2 : P.proj u₂ = some x)
    (ha1 : P.S.oneSkeleton.Adj (Sum.inl w) u₁) (ha2 : P.S.oneSkeleton.Adj (Sum.inl w) u₂) :
    False := by
  have hx_abc : x ∈ ({P.a, P.b, P.c} : Finset ι) := by
    rcases u₁ with y | k <;> rcases u₂ with z | l
    · simp only [proj_inl, Option.some.injEq] at hp1 hp2
      exact (hu_ne (congrArg Sum.inl (hp1.trans hp2.symm))).elim
    · exact proj_inr_mem_abc hp2
    · exact proj_inr_mem_abc hp1
    · exact proj_inr_mem_abc hp1
  have htwo : ∀ u : ι ⊕ Fin 4, P.proj u = some x → P.S.oneSkeleton.Adj (Sum.inl w) u →
      ∃ t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}, t₁ ≠ t₂ ∧
        ({w, x} : Finset ι) ⊆ t₁.1 ∧ ({w, x} : Finset ι) ⊆ t₂.1 ∧
        u ∈ (P.lift t₁).1 ∧ u ∈ (P.lift t₂).1 := fun u hpu hadj ↦ by
    obtain ⟨z₁, z₂, hz12, h1w, h1u, h2w, h2u, hm1, hm2, -⟩ :=
      hP.hS.exists_two_triangles_of_edge hadj
    let s₁_S : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3} :=
      ⟨_, hm1, card_triple hadj.ne h1w.symm h1u.symm⟩
    let s₂_S : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3} :=
      ⟨_, hm2, card_triple hadj.ne h2w.symm h2u.symm⟩
    obtain ⟨t₁, ht₁⟩ := (hP.hS_tri s₁_S).resolve_left fun hm3 ↦
      hP.hapex_no_int s₁_S hm3 w hw (by simp [s₁_S])
    obtain ⟨t₂, ht₂⟩ := (hP.hS_tri s₂_S).resolve_left fun hm3 ↦
      hP.hapex_no_int s₂_S hm3 w hw (by simp [s₂_S])
    have hne : t₁ ≠ t₂ := fun h ↦ by
      have heq_s : ({Sum.inl w, u, z₁} : Finset _) = {Sum.inl w, u, z₂} :=
        (congrArg Subtype.val ht₁).trans (h ▸ (congrArg Subtype.val ht₂).symm)
      have hm : z₁ ∈ ({Sum.inl w, u, z₂} : Finset _) := heq_s ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> [exact h1w rfl; exact h1u rfl; exact hz12 rfl]
    have hsub_wx : ∀ t : {t : Finset ι // t ∈ K ∧ t.card = 3},
        Sum.inl w ∈ (P.lift t).1 → u ∈ (P.lift t).1 → ({w, x} : Finset ι) ⊆ t.1 :=
      fun t hwi hui y hy ↦ by
        have hm : some y ∈ (P.lift t).1.image P.proj := (Finset.mem_insert.mp hy).elim
          (fun h ↦ h ▸ Finset.mem_image.mpr ⟨Sum.inl w, hwi, rfl⟩)
          (fun h ↦ Finset.mem_singleton.mp h ▸ Finset.mem_image.mpr ⟨u, hui, hpu⟩)
        rw [hP.proj_lift] at hm; simpa using hm
    have hu1 : u ∈ (P.lift t₁).1 := by rw [← congrArg Subtype.val ht₁]; simp [s₁_S]
    have hw1 : Sum.inl w ∈ (P.lift t₁).1 := by
      rw [← congrArg Subtype.val ht₁]; simp [s₁_S]
    have hu2 : u ∈ (P.lift t₂).1 := by rw [← congrArg Subtype.val ht₂]; simp [s₂_S]
    have hw2 : Sum.inl w ∈ (P.lift t₂).1 := by
      rw [← congrArg Subtype.val ht₂]; simp [s₂_S]
    exact ⟨t₁, t₂, hne, hsub_wx t₁ hw1 hu1, hsub_wx t₂ hw2 hu2, hu1, hu2⟩
  obtain ⟨t₁, t₂, hne12, hs1, hs2, hu1_t1, hu1_t2⟩ := htwo u₁ hp1 ha1
  obtain ⟨s₁, _, -, hss1, -, hu2_s1, -⟩ := htwo u₂ hp2 ha2
  have hwx_adj : K.oneSkeleton.Adj w x := oneSkeleton_adj.mpr ⟨fun h ↦ hw (h ▸ hx_abc),
    (K.isRelLowerSet_faces t₁.2.1).2 hs1 (Finset.insert_nonempty w {x})⟩
  obtain ⟨r₁, r₂, -, -, -, -, -, -, -, hall_wx⟩ := hK.exists_two_triangles_of_edge hwx_adj
  have hu1_in_s1 : u₁ ∈ (P.lift s₁).1 := by
    rcases hall_wx t₁.1 t₁.2.1 t₁.2.2 hs1 with h1 | h1 <;>
      rcases hall_wx t₂.1 t₂.2.1 t₂.2.2 hs2 with h2 | h2 <;>
      rcases hall_wx s₁.1 s₁.2.1 s₁.2.2 hss1 with h3 | h3 <;> first
      | exact absurd (Subtype.ext (h1.trans h2.symm)) hne12
      | exact Subtype.ext (h3.trans h1.symm) ▸ hu1_t1
      | exact Subtype.ext (h3.trans h2.symm) ▸ hu1_t2
  exact hu_ne (hP.proj_injOn_lift s₁ hu1_in_s1 hu2_s1 (hp1.trans hp2.symm))

/-- Antipodal identification on the boundary $6$-cycle: `P.proj (P.v (i + 3)) = P.proj (P.v i)`
and `P.proj (P.v i) = P.proj (P.v j)` iff `i = j` or `j = i + 3 (mod 6)`. -/
theorem proj_v_antipodal (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation) :
    (∀ i : Fin 6, P.proj (P.v ⟨(i.1 + 3) % 6, by omega⟩) = P.proj (P.v i)) ∧
    (∀ i j : Fin 6, P.proj (P.v i) = P.proj (P.v j) ↔
      i = j ∨ j = ⟨(i.1 + 3) % 6, by omega⟩) := by
  obtain ⟨hab, hbc, hac, ha1, ha2, ha3, -⟩ := isNonfacialTriangle_iff_not_mem.mp hP.hnf
  have habc_adj : ∀ {x y : ι}, x ∈ ({P.a, P.b, P.c} : Finset ι) →
      y ∈ ({P.a, P.b, P.c} : Finset ι) → x ≠ y → K.oneSkeleton.Adj x y := by
    intro x y hx hy hne; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | exact ha1 | exact ha1.symm | exact ha2 |
        exact ha2.symm | exact ha3 | exact ha3.symm
  have hpre2 : ∀ x ∈ ({P.a, P.b, P.c} : Finset ι),
      (Finset.univ.filter fun i : Fin 6 ↦ P.proj (P.v i) = some x).card = 2 := fun x hx ↦ by
    have himg : (Finset.univ.filter fun i : Fin 6 ↦ P.proj (P.v i) = some x).image P.v =
        if x = P.a then {Sum.inl P.a, Sum.inr 0}
        else if x = P.b then {Sum.inl P.b, Sum.inr 1}
        else {Sum.inl P.c, Sum.inr 2} := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem_x : some x ∈ ({some P.a, some P.b, some P.c} : Finset (Option ι)) := by
        simpa using hx
      refine ⟨fun ⟨i, hi, hu_eq⟩ ↦ ?_, fun hu ↦ ?_⟩
      · subst hu_eq; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases u_eq : P.v i with w | k
        · rw [u_eq] at hi; simp only [proj_inl, Option.some.injEq] at hi; subst hi
          rcases hx with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]
        · rw [u_eq] at hi
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            proj_inr_zero, proj_inr_one, proj_inr_two, proj_inr_three,
            Option.some.injEq, reduceCtorEq] at hi ⊢ <;>
            (subst hi; simp [hab.symm, hac.symm, hbc.symm])
      · have hp : P.proj u = some x := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;>
            (simp only [hab.symm, hac.symm, hbc.symm, ↓reduceIte, Finset.mem_insert,
              Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> rfl)
        obtain ⟨i, rfl⟩ := (hP.mem_range_v_iff u).mpr (hp ▸ hmem_x)
        exact ⟨i, hp, rfl⟩
    rw [← Finset.card_image_of_injective _ hP.hv_inj, himg]
    split_ifs <;> exact Finset.card_pair (by simp)
  have hne1 : ∀ i : Fin 6,
      P.proj (P.v i) ≠ P.proj (P.v ⟨(i.1 + 1) % 6, by omega⟩) := fun i h ↦ by
    have hadj := (hP.v_adj_iff hK i ⟨(i.1 + 1) % 6, by omega⟩).mpr (cycAdj_iff.mpr (Or.inl rfl))
    obtain ⟨x, y, hx, hy, hxy⟩ := hP.proj_adj_of_adj_ne_apex hadj (hP.v_ne_apex i) (hP.v_ne_apex _)
    exact hxy.ne (Option.some_injective ι (hx.symm.trans (h.trans hy)))
  have hne2 : ∀ i : Fin 6, P.proj (P.v i) ≠ P.proj (P.v ⟨(i.1 + 2) % 6, by omega⟩) :=
    fun i heq ↦ by
      let i1 : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
      let i2 : Fin 6 := ⟨(i.1 + 2) % 6, by omega⟩
      obtain ⟨x, hx_abc, hx⟩ : ∃ x ∈ ({P.a, P.b, P.c} : Finset ι), P.proj (P.v i1) = some x :=
        ⟨P.z i1, hP.z_spec i1⟩
      obtain ⟨y, hy_abc, hy⟩ : ∃ y ∈ ({P.a, P.b, P.c} : Finset ι), P.proj (P.v i) = some y :=
        ⟨P.z i, hP.z_spec i⟩
      have hy2 : P.proj (P.v i2) = some y := heq.symm.trans hy
      have hxy : x ≠ y := fun h ↦ hne1 i (hy.trans (h ▸ hx.symm))
      obtain ⟨z, hz_abc, hzx, hzy⟩ :
          ∃ z ∈ ({P.a, P.b, P.c} : Finset ι), z ≠ x ∧ z ≠ y := by
        have hx' := hx_abc; have hy' := hy_abc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
        rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> first
          | exact (hxy rfl).elim | exact ⟨P.c, by simp, by tauto⟩
          | exact ⟨P.b, by simp, by tauto⟩ | exact ⟨P.a, by simp, by tauto⟩
      let U : Set ι := {w : ι | w = y ∨ (w ∉ ({P.a, P.b, P.c} : Finset ι) ∧
        P.S.oneSkeleton.Adj (Sum.inl w) (P.v i1))}
      have hclosed_U :
          ∀ p q : ι, p ∈ U → (K.vertexLink x).oneSkeleton.Adj p q → q ∈ U := by
        intro p q hpU hpq_lk
        obtain ⟨hpq, hxp, hxq, hmem_x⟩ := oneSkeleton_vertexLink_adj_iff.mp hpq_lk
        let tK : {t : Finset ι // t ∈ K ∧ t.card = 3} :=
          ⟨{x, p, q}, hmem_x, card_triple hxp hxq hpq⟩
        have hy_set : (Finset.univ.filter fun r : Fin 6 ↦ P.proj (P.v r) = some y) = {i, i2} :=
          Eq.symm (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hy, hy2])
            (by rw [hpre2 y hy_abc, Finset.card_pair
              (fun h ↦ by have := congrArg Fin.val h; dsimp only [i2] at this; omega)]))
        let i4 : Fin 6 := ⟨(i.1 + 4) % 6, by omega⟩
        have hi1_ne_i4 : i1 ≠ i4 := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [i1, i4] at this; omega
        have hx4 : P.proj (P.v i4) = some x := by
          let i3 : Fin 6 := ⟨(i.1 + 3) % 6, by omega⟩
          let i5 : Fin 6 := ⟨(i.1 + 5) % 6, by omega⟩
          by_contra hnx4
          have hz4 : P.proj (P.v i4) = some z := by
            have hny : P.proj (P.v i4) ≠ some y := fun hyr ↦ by
              have hm : i4 ∈ ({i, i2} : Finset (Fin 6)) :=
                hy_set ▸ Finset.mem_filter.mpr ⟨by simp, hyr⟩
              have hm' : i4.1 = i.1 ∨ i4.1 = (i.1 + 2) % 6 := by
                simpa [Fin.ext_iff, i2] using hm
              dsimp only [i4] at hm'; omega
            have hrr := (hP.mem_range_v_iff (P.v i4)).mp (Set.mem_range_self i4)
            have hset_xyz : ({some P.a, some P.b, some P.c} : Finset (Option ι)) =
                {some x, some y, some z} := Eq.symm (Finset.eq_of_subset_of_card_le
              (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
                  exact ⟨by simpa using hx_abc, by simpa using hy_abc, by simpa using hz_abc⟩)
              (by rw [card_triple (Option.some_injective ι |>.ne hab)
                  (Option.some_injective ι |>.ne hac) (Option.some_injective ι |>.ne hbc),
                card_triple (Option.some_injective ι |>.ne hxy)
                  (Option.some_injective ι |>.ne hzx.symm)
                  (Option.some_injective ι |>.ne hzy.symm)]))
            rw [hset_xyz] at hrr; simp only [Finset.mem_insert, Finset.mem_singleton] at hrr
            exact (hrr.resolve_left hnx4).resolve_left hny
          have hsub1 : (Finset.univ.filter fun r : Fin 6 ↦ P.proj (P.v r) = some z) ⊆ {i4} :=
            fun r hr ↦ by
              have hzr := (Finset.mem_filter.mp hr).2
              by_contra hnot
              have hcases : r = i ∨ r = i1 ∨ r = i2 ∨ r = i3 ∨ r = i5 := by
                have := Fin.val_ne_of_ne (Finset.notMem_singleton.mp hnot)
                simp only [Fin.ext_iff, i1, i2, i3, i4, i5] at this ⊢; omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl
              · exact hzy (Option.some_injective ι (hzr.symm.trans hy))
              · exact hzx (Option.some_injective ι (hzr.symm.trans hx))
              · exact hzy (Option.some_injective ι (hzr.symm.trans hy2))
              · exact hne1 i3 (hzr.trans (by
                  rw [show (⟨(i3.1 + 1) % 6, by omega⟩ : Fin 6) = i4 from
                    Fin.ext (by dsimp only [i3, i4]; omega), hz4]))
              · exact hne1 i4 (hz4.trans (by
                  rw [show (⟨(i4.1 + 1) % 6, by omega⟩ : Fin 6) = i5 from
                    Fin.ext (by dsimp only [i4, i5]; omega), hzr]))
          have hle1 := Finset.card_le_card hsub1
          rw [hpre2 z hz_abc, Finset.card_singleton] at hle1; omega
        have hx_set : (Finset.univ.filter fun r : Fin 6 ↦ P.proj (P.v r) = some x) = {i1, i4} :=
          Eq.symm (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hx, hx4])
            (by rw [hpre2 x hx_abc, Finset.card_pair hi1_ne_i4]))
        have hcyc_in : ∀ {r₁ r₂ : Fin 6}, P.v r₁ ∈ (P.lift tK).1 →
            P.v r₂ ∈ (P.lift tK).1 → P.proj (P.v r₁) ≠ P.proj (P.v r₂) →
            cycAdj 6 r₁ r₂ :=
          fun h1 h2 hne ↦ (hP.v_adj_iff hK _ _).mp
            (adj_of_mem_lift tK (fun h ↦ hne (congrArg P.proj h)) h1 h2)
        have hvi1_in_tK : P.v i1 ∈ (P.lift tK).1 := by
          obtain ⟨rx, hux_in, hux_p⟩ := hP.exists_v_in_lift tK (by simp [tK]) hx_abc
          have hrx : rx = i1 ∨ rx = i4 := by
            simpa using
              (hx_set ▸ Finset.mem_filter.mpr ⟨by simp, hux_p⟩ : rx ∈ ({i1, i4} : Finset _))
          rcases hpU with rfl | ⟨hp_not, hp_adj⟩
          · obtain ⟨ry, huy_in, huy_p⟩ := hP.exists_v_in_lift tK (by simp [tK]) hy_abc
            have hry : ry = i ∨ ry = i2 := by
              simpa using (hy_set ▸ Finset.mem_filter.mpr ⟨by simp, huy_p⟩ :
                ry ∈ ({i, i2} : Finset _))
            have hcyc_xy := hcyc_in hux_in huy_in
              (fun h ↦ hxy (Option.some_injective ι (hux_p.symm.trans (h.trans huy_p))))
            rcases hrx with rfl | rfl
            · exact hux_in
            · exfalso; rw [cycAdj_iff] at hcyc_xy
              rcases hry with rfl | rfl <;> (dsimp only [i2, i4] at hcyc_xy; omega)
          · have hp_rx := adj_of_mem_lift tK (hP.inl_ne_v hp_not rx)
              (hP.hlift_inl tK p (by simp [tK]) hp_not) hux_in
            rcases hrx with rfl | rfl
            · exact hux_in
            · exact (hP.no_common_int_neighbor hK hp_not (hP.hv_inj.ne hi1_ne_i4)
                hx hx4 hp_adj hp_rx).elim
        by_cases hq_abc : q ∈ ({P.a, P.b, P.c} : Finset ι)
        · left
          obtain ⟨rq, huq_in, huq_p⟩ := hP.exists_v_in_lift tK (by simp [tK]) hq_abc
          have hcyc_q := hcyc_in hvi1_in_tK huq_in
            (fun h ↦ hxq (Option.some_injective ι (hx.symm.trans (h.trans huq_p))))
          have hrq : rq = i ∨ rq = i2 := by
            rw [cycAdj_iff] at hcyc_q; dsimp only [i1] at hcyc_q
            simp only [Fin.ext_iff, i2]; omega
          rcases hrq with rfl | rfl <;>
            exact Option.some_injective ι (huq_p.symm.trans (by assumption))
        · exact Or.inr ⟨hq_abc, adj_of_mem_lift tK (hP.inl_ne_v hq_abc i1)
            (hP.hlift_inl tK q (by simp [tK]) hq_abc) hvi1_in_tK⟩
      have hconn_x := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp
        (isInteriorVertex_iff.mp (hK.isInteriorVertex x))).2.2.2.1
      have hrt := (SimpleGraph.reachable_iff_reflTransGen y z).mp
        (hconn_x y (mem_vertices_vertexLink_iff.mpr (habc_adj hx_abc hy_abc hxy))
          z (mem_vertices_vertexLink_iff.mpr (habc_adj hx_abc hz_abc hzx.symm)))
      exact (fun hz' : z ∈ U ↦ hz'.elim hzy fun ⟨hzn, _⟩ ↦ hzn hz_abc)
        (hrt.rec (Or.inl rfl) fun _ hs ih ↦ hclosed_U _ _ ih hs)
  have hnot_ant : ∀ i j : Fin 6, i ≠ j → j ≠ ⟨(i.1 + 3) % 6, by omega⟩ →
      P.proj (P.v i) ≠ P.proj (P.v j) := fun i j hij hj3 heq ↦ by
    have hji := Fin.val_ne_of_ne hij; have hj3' := Fin.val_ne_of_ne hj3
    have hcases : j = ⟨(i.1 + 1) % 6, by omega⟩ ∨ j = ⟨(i.1 + 2) % 6, by omega⟩ ∨
        i = ⟨(j.1 + 2) % 6, by omega⟩ ∨ i = ⟨(j.1 + 1) % 6, by omega⟩ := by
      simp only [Fin.ext_iff] at hj3' ⊢; omega
    rcases hcases with rfl | rfl | hi_eq | hi_eq
    · exact hne1 i heq
    · exact hne2 i heq
    · exact hne2 j (heq.symm.trans (congrArg (P.proj ∘ P.v) hi_eq))
    · exact hne1 j (heq.symm.trans (congrArg (P.proj ∘ P.v) hi_eq))
  have hant : ∀ i : Fin 6,
      P.proj (P.v ⟨(i.1 + 3) % 6, by omega⟩) = P.proj (P.v i) := fun i ↦ by
    have ⟨hx_abc, hx⟩ := hP.z_spec i
    obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp (hpre2 (P.z i) hx_abc)
    have hp_in : p ∈ Finset.univ.filter fun r : Fin 6 ↦ P.proj (P.v r) = some (P.z i) :=
      hpq_eq.symm ▸ Finset.mem_insert_self p {q}
    have hq_in : q ∈ Finset.univ.filter fun r : Fin 6 ↦ P.proj (P.v r) = some (P.z i) :=
      hpq_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hi_mem : i ∈ ({p, q} : Finset (Fin 6)) :=
      hpq_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    obtain ⟨j, hj_ne, hj_px⟩ : ∃ j : Fin 6, j ≠ i ∧ P.proj (P.v j) = some (P.z i) :=
      (Finset.mem_insert.mp hi_mem).elim
        (fun hpi ↦ ⟨q, hpi ▸ hpq.symm, (Finset.mem_filter.mp hq_in).2⟩)
        (fun hqi ↦ ⟨p, Finset.mem_singleton.mp hqi ▸ hpq, (Finset.mem_filter.mp hp_in).2⟩)
    have hj_eq : j = ⟨(i.1 + 3) % 6, by omega⟩ :=
      by_contra fun hne3 ↦ hnot_ant i j hj_ne.symm hne3 (hx.trans hj_px.symm)
    rw [← hj_eq, hj_px, hx]
  exact ⟨hant, fun i j ↦ ⟨fun heq ↦ by
      by_contra hnot; push Not at hnot; exact hnot_ant i j hnot.1 hnot.2 heq,
    fun h ↦ h.elim (· ▸ rfl) fun hj ↦ hj ▸ (hant i).symm⟩⟩

/-- Two boundary indices have the same projection `P.z` iff they are equal or antipodal. -/
theorem z_eq_iff (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation) (i j : Fin 6) :
    P.z i = P.z j ↔ i = j ∨ j = ⟨(i.1 + 3) % 6, by omega⟩ := by
  rw [← Option.some_inj, ← (hP.z_spec i).2, ← (hP.z_spec j).2, (hP.proj_v_antipodal hK).2]

/-- The first three boundary projections `P.z 0, P.z 1, P.z 2` are pairwise distinct, equal
`P.z 3, P.z 4, P.z 5` respectively, and enumerate `{P.a, P.b, P.c}`. -/
theorem z_zero_one_two (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation) :
    P.z 0 ≠ P.z 1 ∧ P.z 0 ≠ P.z 2 ∧ P.z 1 ≠ P.z 2 ∧
    P.z 3 = P.z 0 ∧ P.z 4 = P.z 1 ∧ P.z 5 = P.z 2 ∧
    ({P.z 0, P.z 1, P.z 2} : Finset ι) = {P.a, P.b, P.c} := by
  obtain ⟨hab, hbc, hac, -⟩ := isNonfacialTriangle_iff_not_mem.mp hP.hnf
  have h01 : P.z 0 ≠ P.z 1 := fun h ↦ by have := (hP.z_eq_iff hK 0 1).mp h; simp at this
  have h02 : P.z 0 ≠ P.z 2 := fun h ↦ by have := (hP.z_eq_iff hK 0 2).mp h; simp at this
  have h12 : P.z 1 ≠ P.z 2 := fun h ↦ by have := (hP.z_eq_iff hK 1 2).mp h; simp at this
  refine ⟨h01, h02, h12, ((hP.z_eq_iff hK 0 3).mpr (Or.inr rfl)).symm,
    ((hP.z_eq_iff hK 1 4).mpr (Or.inr rfl)).symm, ((hP.z_eq_iff hK 2 5).mpr (Or.inr rfl)).symm,
    Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, (hP.z_spec 0).1, (hP.z_spec 1).1, (hP.z_spec 2).1])
      (by rw [card_triple hab hac hbc, card_triple h01 h02 h12])⟩

/-- Projecting a non-apex $2$-simplex of `P.S` along `P.proj` yields a $2$-simplex of `K`. -/
theorem facial_proj_of_mem_S (hP : P.IsPinchedSphere) {u₁ u₂ u₃ : ι ⊕ Fin 4}
    {x₁ x₂ x₃ : ι} (hne12 : u₁ ≠ u₂) (hne13 : u₁ ≠ u₃) (hne23 : u₂ ≠ u₃)
    (hna1 : u₁ ≠ Sum.inr 3) (hna2 : u₂ ≠ Sum.inr 3) (hna3 : u₃ ≠ Sum.inr 3)
    (hp1 : P.proj u₁ = some x₁) (hp2 : P.proj u₂ = some x₂) (hp3 : P.proj u₃ = some x₃)
    (hmem : ({u₁, u₂, u₃} : Finset (ι ⊕ Fin 4)) ∈ P.S) :
    ({x₁, x₂, x₃} : Finset ι) ∈ K := by
  let sS : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3} :=
    ⟨{u₁, u₂, u₃}, hmem, card_triple hne12 hne13 hne23⟩
  obtain ⟨t, ht⟩ := (hP.hS_tri sS).resolve_left (by simp [sS, hna1.symm, hna2.symm, hna3.symm])
  have himg : ({u₁, u₂, u₃} : Finset _).image P.proj = t.1.image some := by
    change sS.1.image P.proj = _; rw [congrArg Subtype.val ht, hP.proj_lift]
  simp only [Finset.image_insert, Finset.image_singleton, hp1, hp2, hp3] at himg
  exact (Finset.image_injective (Option.some_injective ι)
    (by simpa [Finset.image_insert] using himg) : ({x₁, x₂, x₃} : Finset ι) = t.1) ▸ t.2.1

/-- `(D3)` Every $3$-cycle in `P.S` is facial (`¬ P.S.IsNonfacialTriangle u₁ u₂ u₃`). -/
theorem not_isNonfacialTriangle_S (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible)
    {u₁ u₂ u₃ : ι ⊕ Fin 4} : ¬ P.S.IsNonfacialTriangle u₁ u₂ u₃ := fun hnfS ↦ by
  obtain ⟨h12, h23, h13, ha12, ha23, ha13, hnotS⟩ := isNonfacialTriangle_iff_not_mem.mp hnfS
  have hna : ∀ a' b' c' : ι ⊕ Fin 4, b' ≠ c' → P.S.oneSkeleton.Adj a' b' →
      P.S.oneSkeleton.Adj a' c' → P.S.oneSkeleton.Adj b' c' →
      ({a', b', c'} : Finset _) ∉ P.S → a' ≠ Sum.inr 3 :=
    fun a' b' c' hbc hab hac hbc_adj hnot h ↦ by
      subst h
      obtain ⟨i, hi⟩ := (hP.apex_adj_iff b').mp hab
      obtain ⟨j, hj⟩ := (hP.apex_adj_iff c').mp hac
      exact hnot ((hP.apex_tri_iff hbc (hi ▸ hP.v_ne_apex i) (hj ▸ hP.v_ne_apex j)).mpr
        ⟨i, j, hi, hj, (hP.v_adj_iff hK i j).mp (hi ▸ hj ▸ hbc_adj)⟩)
  have hna1 : u₁ ≠ Sum.inr 3 := hna u₁ u₂ u₃ h23 ha12 ha13 ha23 hnotS
  have hna2 : u₂ ≠ Sum.inr 3 := hna u₂ u₁ u₃ h13 ha12.symm ha23 ha13 fun hm ↦
    hnotS ((show ({u₁, u₂, u₃} : Finset _) = {u₂, u₁, u₃} by ext; simp; tauto) ▸ hm)
  have hna3 : u₃ ≠ Sum.inr 3 := hna u₃ u₁ u₂ h12 ha13.symm ha23.symm ha12 fun hm ↦
    hnotS ((show ({u₁, u₂, u₃} : Finset _) = {u₃, u₁, u₂} by ext; simp; tauto) ▸ hm)
  obtain ⟨x₁, x₂, hp1, hp2, hx12⟩ := hP.proj_adj_of_adj_ne_apex ha12 hna1 hna2
  obtain ⟨x₂', x₃, hp2', hp3, hx23⟩ := hP.proj_adj_of_adj_ne_apex ha23 hna2 hna3
  obtain ⟨x₁', x₃', hp1', hp3', hx13⟩ := hP.proj_adj_of_adj_ne_apex ha13 hna1 hna3
  rw [Option.some_injective ι (hp2'.symm.trans hp2)] at hx23
  rw [Option.some_injective ι (hp1'.symm.trans hp1),
    Option.some_injective ι (hp3'.symm.trans hp3)] at hx13
  clear x₁' x₂' x₃' hp1' hp2' hp3'
  have hnotK : ({x₁, x₂, x₃} : Finset ι) ∉ K := fun hmK ↦ by
    let t : {t : Finset ι // t ∈ K ∧ t.card = 3} :=
      ⟨{x₁, x₂, x₃}, hmK, card_triple hx12.ne hx13.ne hx23.ne⟩
    have hnot_all_abc : ¬ (({x₁, x₂, x₃} : Finset ι) ⊆ {P.a, P.b, P.c}) := fun hsub ↦ by
      obtain ⟨r₁, hr₁⟩ :=
        (hP.mem_range_v_iff u₁).mpr (by rw [hp1]; simpa using hsub (by simp))
      obtain ⟨r₂, hr₂⟩ :=
        (hP.mem_range_v_iff u₂).mpr (by rw [hp2]; simpa using hsub (by simp))
      obtain ⟨r₃, hr₃⟩ :=
        (hP.mem_range_v_iff u₃).mpr (by rw [hp3]; simpa using hsub (by simp))
      have c12 := (hP.v_adj_iff hK r₁ r₂).mp (hr₁ ▸ hr₂ ▸ ha12)
      have c23 := (hP.v_adj_iff hK r₂ r₃).mp (hr₂ ▸ hr₃ ▸ ha23)
      have c13 := (hP.v_adj_iff hK r₁ r₃).mp (hr₁ ▸ hr₃ ▸ ha13)
      rw [cycAdj_iff] at c12 c23 c13; omega
    have hmem_lift : ∀ u x, P.proj u = some x → x ∉ ({P.a, P.b, P.c} : Finset ι) →
        x ∈ t.1 → (u = Sum.inl x ∧ u ∈ (P.lift t).1) := fun u x hpu hxnot hxt ↦ by
      have hu_eq : u = Sum.inl x := by
        rcases u with y | k
        · simp only [proj_inl, Option.some.injEq] at hpu; exact congrArg Sum.inl hpu
        · exact (hxnot (proj_inr_mem_abc hpu)).elim
      exact ⟨hu_eq, hu_eq ▸ hP.hlift_inl t x hxt hxnot⟩
    have hv_in_lift : ∀ u x w, w ∉ ({P.a, P.b, P.c} : Finset ι) →
        Sum.inl w ∈ (P.lift t).1 → P.S.oneSkeleton.Adj (Sum.inl w) u →
        P.proj u = some x → x ∈ t.1 → u ∈ (P.lift t).1 :=
      fun u x w hwnot hwl hadj hpu hxt ↦ by
        by_cases hx_abc : x ∈ ({P.a, P.b, P.c} : Finset ι)
        · obtain ⟨u', hu't, hu'p⟩ := Finset.mem_image.mp
            ((hP.proj_lift t) ▸ Finset.mem_image_of_mem some hxt)
          by_contra hne_in
          have hadj' := adj_of_mem_lift t (fun h ↦ hwnot (by
            have := congrArg P.proj h; rw [proj_inl, hu'p] at this
            exact (Option.some_injective ι this) ▸ hx_abc)) hwl hu't
          exact hP.no_common_int_neighbor hK hwnot (fun h : u = u' ↦ hne_in (h.symm ▸ hu't))
            hpu hu'p hadj hadj'
        · exact (hmem_lift u x hpu hx_abc hxt).2
    obtain ⟨w, hwt, hwnot⟩ := Finset.not_subset.mp hnot_all_abc
    have hwt' : w ∈ ({x₁, x₂, x₃} : Finset ι) := hwt
    have hsub_u : ({u₁, u₂, u₃} : Finset _) ⊆ (P.lift t).1 := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwt'
      rcases hwt' with rfl | rfl | rfl
      · obtain ⟨rfl, hw1⟩ := hmem_lift u₁ w hp1 hwnot (by simp [t])
        exact ⟨hw1, hv_in_lift u₂ x₂ w hwnot hw1 ha12 hp2 (by simp [t]),
          hv_in_lift u₃ x₃ w hwnot hw1 ha13 hp3 (by simp [t])⟩
      · obtain ⟨rfl, hw2⟩ := hmem_lift u₂ w hp2 hwnot (by simp [t])
        exact ⟨hv_in_lift u₁ x₁ w hwnot hw2 ha12.symm hp1 (by simp [t]), hw2,
          hv_in_lift u₃ x₃ w hwnot hw2 ha23 hp3 (by simp [t])⟩
      · obtain ⟨rfl, hw3⟩ := hmem_lift u₃ w hp3 hwnot (by simp [t])
        exact ⟨hv_in_lift u₁ x₁ w hwnot hw3 ha13.symm hp1 (by simp [t]),
          hv_in_lift u₂ x₂ w hwnot hw3 ha23.symm hp2 (by simp [t]), hw3⟩
    exact hnotS ((Finset.eq_of_subset_of_card_le hsub_u
      (by rw [(P.lift t).2.2, card_triple h12 h13 h23])) ▸ (P.lift t).2.1)
  have hnfK : K.IsNonfacialTriangle x₁ x₂ x₃ :=
    isNonfacialTriangle_iff_not_mem.mpr ⟨hx12.ne, hx23.ne, hx13.ne, hx12, hx23, hx13, hnotK⟩
  have hconnK := hK.cutDualGraph_connected_of_eulerChar_eq_one hchi hirr hnfK
  have hconnS : (cutDualGraph P.S u₁ u₂ u₃).Connected := by
    let apTri (k : Fin 6) : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3} :=
      ⟨{Sum.inr 3, P.v k, P.v (cycNext (by decide) k)}, hP.apex_tri_mem k,
        card_triple (hP.v_ne_apex k).symm (hP.v_ne_apex _).symm (hP.hv_inj.ne (cycNext6_ne k))⟩
    have hvk_not_next :
        ∀ k : Fin 6, P.v k ∉ (apTri (cycNext (by decide) k)).1 := fun k hm ↦ by
      simp only [apTri, Finset.mem_insert, Finset.mem_singleton, hP.v_ne_apex k,
        hP.hv_inj.eq_iff, false_or] at hm
      rcases hm with h1 | h1 <;> (have := congrArg Fin.val h1; fin_cases k <;> simp at this)
    have hap_step : ∀ k : Fin 6, (cutDualGraph P.S u₁ u₂ u₃).Reachable (apTri k)
        (apTri (cycNext (by decide) k)) := fun k ↦ by
      have hne_ap := (hP.v_ne_apex (cycNext (by decide) k)).symm
      refine SimpleGraph.Adj.reachable (cutDualGraph_adj.mpr ⟨fun h ↦
        hvk_not_next k (congrArg Subtype.val h ▸ by simp [apTri]), ?_, fun hsub ↦ ?_⟩)
      · rw [inter_eq_pair_of_card_three hne_ap (apTri k).2.2
          (by simp [apTri, Finset.insert_subset_iff]) (by simp [apTri] : P.v k ∈ (apTri k).1)
          (hvk_not_next k), Finset.card_pair hne_ap]
      · have hm : Sum.inr 3 ∈ ({u₁, u₂, u₃} : Finset _) :=
          hsub (Finset.mem_inter.mpr ⟨by simp [apTri], by simp [apTri]⟩)
        simp [hna1.symm, hna2.symm, hna3.symm] at hm
    have hap_all : ∀ i j : Fin 6,
        (cutDualGraph P.S u₁ u₂ u₃).Reachable (apTri i) (apTri j) := by
      have h0n : ∀ n : ℕ, (cutDualGraph P.S u₁ u₂ u₃).Reachable (apTri 0)
          (apTri ⟨n % 6, by omega⟩) := fun n ↦ by
        induction n with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ n ih =>
          have hstep := hap_step ⟨n % 6, by omega⟩
          have hidx : cycNext (by decide) (⟨n % 6, by omega⟩ : Fin 6) =
              ⟨(n + 1) % 6, by omega⟩ := Fin.ext (by rw [cycNext_val]; dsimp only; omega)
          exact ih.trans (hidx ▸ hstep)
      have h0 : ∀ k : Fin 6, (cutDualGraph P.S u₁ u₂ u₃).Reachable (apTri 0) (apTri k) :=
        fun k ↦ by simpa [Nat.mod_eq_of_lt k.2] using h0n k.1
      exact fun i j ↦ (h0 i).symm.trans (h0 j)
    have hbdry_link : ∀ (k : Fin 6) (t : {t : Finset ι // t ∈ K ∧ t.card = 3}),
        ({P.v k, P.v (cycNext (by decide) k)} : Finset _) ⊆ (P.lift t).1 →
        ¬ (({P.v k, P.v (cycNext (by decide) k)} : Finset _) ⊆ {u₁, u₂, u₃}) →
        (cutDualGraph P.S u₁ u₂ u₃).Reachable (apTri k) (P.lift t) := by
      intro k t hsub hnsub
      have hne_vk : P.v k ≠ P.v (cycNext (by decide) k) := hP.hv_inj.ne (cycNext6_ne k)
      refine SimpleGraph.Adj.reachable (cutDualGraph_adj.mpr ⟨fun h ↦
        hP.apex_not_mem_lift t (congrArg Subtype.val h ▸ by simp [apTri]), ?_,
        fun hs ↦ hnsub ((Finset.subset_inter (by simp [apTri]) hsub).trans hs)⟩)
      rw [inter_eq_pair_of_card_three hne_vk (apTri k).2.2
        (Finset.subset_inter (by simp [apTri]) hsub)
        (by simp [apTri] : (Sum.inr 3 : ι ⊕ Fin 4) ∈ (apTri k).1) (hP.apex_not_mem_lift t),
        Finset.card_pair hne_vk]
    have hex_free_bdry : ∃ k₀ : Fin 6,
        ¬ (({P.v k₀, P.v (cycNext (by decide) k₀)} : Finset _) ⊆ {u₁, u₂, u₃}) := by
      by_contra hall; push Not at hall
      have hc := Finset.card_le_card (s := Finset.univ.image P.v) (t := {u₁, u₂, u₃})
        fun w hw ↦ by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
          exact hall k (Finset.mem_insert_self _ _)
      rw [Finset.card_image_of_injective _ hP.hv_inj, Finset.card_univ, Fintype.card_fin,
        card_triple h12 h13 h23] at hc; omega
    obtain ⟨k₀, hk₀⟩ := hex_free_bdry
    obtain ⟨t₀, ht₀⟩ := hP.exists_lift_of_adj_ne_apex
      ((hP.v_adj_iff hK k₀ (cycNext (by decide) k₀)).mpr
        (cycAdj_iff.mpr (Or.inl (cycNext_val (by decide) k₀))))
      (hP.v_ne_apex k₀) (hP.v_ne_apex _)
    have hr_t₀ : (cutDualGraph P.S u₁ u₂ u₃).Reachable (apTri 0) (P.lift t₀) :=
      (hap_all 0 k₀).trans (hbdry_link k₀ t₀ ht₀ hk₀)
    have hstep_lift : ∀ r₁ r₂ : {t : Finset ι // t ∈ K ∧ t.card = 3},
        (cutDualGraph K x₁ x₂ x₃).Adj r₁ r₂ →
        (cutDualGraph P.S u₁ u₂ u₃).Reachable (P.lift r₁) (P.lift r₂) := by
      intro r₁ r₂ hadj
      obtain ⟨hrne, hrc2, hrnsub⟩ := cutDualGraph_adj.mp hadj
      by_cases habc_sub : r₁.1 ∩ r₂.1 ⊆ {P.a, P.b, P.c}
      · have hex_ap : ∀ r : {t : Finset ι // t ∈ K ∧ t.card = 3},
            r₁.1 ∩ r₂.1 ⊆ r.1 →
            (cutDualGraph P.S u₁ u₂ u₃).Reachable (apTri 0) (P.lift r) := fun r hsubr ↦ by
          obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hrc2
          obtain ⟨kp, hup_in, hup_p⟩ := hP.exists_v_in_lift r
            (hsubr (hpq_eq ▸ Finset.mem_insert_self p {q}))
            (habc_sub (hpq_eq ▸ Finset.mem_insert_self p {q}))
          obtain ⟨kq, huq_in, huq_p⟩ := hP.exists_v_in_lift r
            (hsubr (hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
            (habc_sub (hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
          have hcyc : cycAdj 6 kp kq := (hP.v_adj_iff hK kp kq).mp (adj_of_mem_lift r
            (hP.hv_inj.ne fun h ↦ hpq (Option.some_injective ι
              (hup_p.symm.trans ((congrArg (P.proj ∘ P.v) h).trans huq_p)))) hup_in huq_in)
          have hnsub_v : ¬ (({P.v kp, P.v kq} : Finset _) ⊆ {u₁, u₂, u₃}) := fun hs ↦
            hrnsub (by
              rw [hpq_eq]
              have himg := Finset.image_subset_image (f := P.proj) hs
              simp only [Finset.image_insert, Finset.image_singleton, hup_p, huq_p,
                hp1, hp2, hp3] at himg
              intro y hy
              have hm : some y ∈ ({some x₁, some x₂, some x₃} : Finset (Option ι)) :=
                himg (by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
                  exact hy.imp (congrArg some) (congrArg some))
              simpa using hm)
          rcases (cycAdj_iff_eq_next_or_prev (by decide) kp kq).mp hcyc with rfl | rfl
          · exact (hap_all 0 kp).trans (hbdry_link kp r
              (by simp [Finset.insert_subset_iff, hup_in, huq_in]) hnsub_v)
          · have hkn := cycNext_cycPrev (by decide) kp
            exact (hap_all 0 (cycPrev (by decide) kp)).trans
              (hbdry_link (cycPrev (by decide) kp) r
                (by rw [hkn]; simp [Finset.insert_subset_iff, hup_in, huq_in])
                (by rw [hkn, Finset.pair_comm]; exact hnsub_v))
        exact (hex_ap r₁ Finset.inter_subset_left).symm.trans
          (hex_ap r₂ Finset.inter_subset_right)
      · obtain ⟨hc2, himg_inter⟩ := hP.hlift_inter r₁ r₂ hrc2 habc_sub
        refine SimpleGraph.Adj.reachable (cutDualGraph_adj.mpr ⟨hP.lift_inj.ne hrne, hc2,
          fun hs ↦ hrnsub fun y hy ↦ ?_⟩)
        have hm := (Finset.image_subset_image (f := P.proj) hs)
          (himg_inter ▸ Finset.mem_image_of_mem some hy)
        simp only [Finset.image_insert, Finset.image_singleton, hp1, hp2, hp3] at hm
        simpa using hm
    have hall_s : ∀ s : {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3},
        (cutDualGraph P.S u₁ u₂ u₃).Reachable (apTri 0) s := fun s ↦ by
      rcases hP.hS_tri s with hm3 | ⟨t, rfl⟩
      · obtain ⟨vA, hvA⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hm3, s.2.2]; omega : 0 < (s.1.erase (Sum.inr 3)).card)
        obtain ⟨vB, hvB3, hvBA, hs_eq⟩ := exists_third_of_card_three
          (Finset.ne_of_mem_erase hvA).symm
          (by simp [Finset.insert_subset_iff, hm3, Finset.mem_of_mem_erase hvA]) s.2.2
        obtain ⟨i, j, rfl, rfl, hcyc⟩ := (hP.apex_tri_iff hvBA.symm
          (Finset.ne_of_mem_erase hvA) hvB3).mp (hs_eq ▸ s.2.1)
        rcases (cycAdj_iff_eq_next_or_prev (by decide) i j).mp hcyc with rfl | rfl
        · exact (Subtype.ext hs_eq : apTri i = s) ▸ hap_all 0 i
        · have hs_eq' : apTri (cycPrev (by decide) i) = s := Subtype.ext (by
            dsimp only [apTri]; rw [cycNext_cycPrev, ← hs_eq]; ext w; simp; tauto)
          exact hs_eq' ▸ hap_all 0 (cycPrev (by decide) i)
      · exact hr_t₀.trans (((SimpleGraph.reachable_iff_reflTransGen t₀ t).mp
          (hconnK.preconnected t₀ t)).rec (SimpleGraph.Reachable.refl _)
            fun {_ _} _ hs' ih ↦ ih.trans (hstep_lift _ _ hs'))
    have : Nonempty {s : Finset (ι ⊕ Fin 4) // s ∈ P.S ∧ s.card = 3} := ⟨apTri 0⟩
    exact SimpleGraph.Connected.mk fun s₁ s₂ ↦ (hall_s s₁).symm.trans (hall_s s₂)
  rcases hP.hS.exists_cap2_or_pinch_of_connected hnfS hconnS with hle0 | ⟨S', -, hS', hS'chi, -⟩
  · have := hP.hS_chi; omega
  · have := hS'.eulerChar_le_two; have := hP.hS_chi; omega

/-- Lifting an edge `{x, y}` of `K` with `x ∉ {P.a, P.b, P.c}` into `P.S`. -/
theorem lift_int_edge (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation) {x y : ι}
    (hx : x ∉ ({P.a, P.b, P.c} : Finset ι)) (hadj : K.oneSkeleton.Adj x y) :
    (y ∉ ({P.a, P.b, P.c} : Finset ι) ∧ P.S.oneSkeleton.Adj (Sum.inl x) (Sum.inl y)) ∨
    (y ∈ ({P.a, P.b, P.c} : Finset ι) ∧
      ∃ i : Fin 6, P.z i = y ∧ P.S.oneSkeleton.Adj (Sum.inl x) (P.v i)) := by
  obtain ⟨t, htK, hsub, htc⟩ :=
    hK.isSurfaceTriangulation.isPure_two.exists_coface (oneSkeleton_adj.mp hadj).2
  let tK : {t : Finset ι // t ∈ K ∧ t.card = 3} := ⟨t, htK, htc⟩
  have hxl : Sum.inl x ∈ (P.lift tK).1 := hP.hlift_inl tK x (hsub (by simp)) hx
  by_cases hy : y ∈ ({P.a, P.b, P.c} : Finset ι)
  · obtain ⟨i, hut, hup⟩ := hP.exists_v_in_lift tK (hsub (by simp)) hy
    exact Or.inr ⟨hy, i, Option.some_injective ι ((hP.z_spec i).2.symm.trans hup),
      adj_of_mem_lift tK (hP.inl_ne_v hx i) hxl hut⟩
  · exact Or.inl ⟨hy, adj_of_mem_lift tK (Sum.inl_injective.ne hadj.ne) hxl
      (hP.hlift_inl tK y (hsub (by simp)) hy)⟩

/-- Every interior vertex `Sum.inl x` (`x ∉ {P.a, P.b, P.c}`) has degree at least $4$ in `P.S`. -/
theorem deg_S_inl_ge_four (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible) {x : ι}
    (hx : x ∉ ({P.a, P.b, P.c} : Finset ι)) :
    4 ≤ ({u : ι ⊕ Fin 4 | P.S.oneSkeleton.Adj (Sum.inl x) u}).ncard := by
  have : Finite ι := hK.isSurfaceTriangulation.finite
  have h5 : 5 ≤ Nat.card ι :=
    le_trans (by omega) (hK.six_le_natCard_of_eulerChar_le_one (by omega))
  have hge4 := hK.four_le_degree_of_irreducible h5 hirr x
  have hex_u : ∀ y ∈ {w : ι | K.oneSkeleton.Adj x w},
      ∃ u ∈ {u : ι ⊕ Fin 4 | P.S.oneSkeleton.Adj (Sum.inl x) u}, P.proj u = some y :=
    fun y hy ↦ (hP.lift_int_edge hK hx hy).elim
      (fun ⟨_, hadj⟩ ↦ ⟨Sum.inl y, hadj, rfl⟩)
      (fun ⟨_, i, hzi, hadj⟩ ↦ ⟨P.v i, hadj, hzi ▸ (hP.z_spec i).2⟩)
  let N_K := {w : ι | K.oneSkeleton.Adj x w}
  let N_S := {u : ι ⊕ Fin 4 | P.S.oneSkeleton.Adj (Sum.inl x) u}
  let g : N_K → N_S := fun y ↦ ⟨(hex_u y.1 y.2).choose, (hex_u y.1 y.2).choose_spec.1⟩
  have hg_inj : Function.Injective g := fun y₁ y₂ h ↦ Subtype.ext (Option.some_injective ι
    ((hex_u y₁.1 y₁.2).choose_spec.2.symm.trans
      ((congrArg (P.proj ∘ Subtype.val) h).trans (hex_u y₂.1 y₂.2).choose_spec.2)))
  have hle := Nat.card_le_card_of_injective g hg_inj
  rw [Nat.card_coe_set_eq N_K, Nat.card_coe_set_eq N_S] at hle
  exact hge4.trans hle

/-- `(D4)` Antipodal-bridge law: for every interior edge `Sum.inl x ~ Sum.inl y`, there exists
`i : Fin 6` with `i ∈ P.bdryN x` and `i + 3 ∈ P.bdryN y`. -/
theorem antipodal_bridge (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible) {x y : ι}
    (hx : x ∉ ({P.a, P.b, P.c} : Finset ι)) (hy : y ∉ ({P.a, P.b, P.c} : Finset ι))
    (hadj : P.S.oneSkeleton.Adj (Sum.inl x) (Sum.inl y)) :
    ∃ i : Fin 6, i ∈ P.bdryN x ∧ (⟨(i.1 + 3) % 6, by omega⟩ : Fin 6) ∈ P.bdryN y := by
  obtain ⟨x', y', hpx, hpy, hxyK⟩ := hP.proj_adj_of_adj_ne_apex hadj (by simp) (by simp)
  rw [Option.some_injective ι hpx.symm, Option.some_injective ι hpy.symm] at hxyK
  clear x' y' hpx hpy
  have hrod : K.IsCombinatorialRod x y := by
    by_contra hnr
    exact isCombinatoriallyIrreducible_iff.mp hirr x y
      (isCombinatorialCable_iff.mpr ⟨hxyK, hnr⟩)
  obtain ⟨w, hnf_xyw⟩ := inNonfacialTriangle_iff.mp
    ((hK.isCombinatorialRod_iff_of_eulerChar_le_one (by omega)).mp hrod)
  obtain ⟨hxy_ne, hyw_ne, hxw_ne, -, hywK, hxwK, hnot_xyw⟩ :=
    isNonfacialTriangle_iff_not_mem.mp hnf_xyw
  rcases hP.lift_int_edge hK hx hxwK with ⟨hw_not, hxwS⟩ | ⟨hw_abc, i, hzi, hxwS⟩
  · rcases hP.lift_int_edge hK hy hywK with ⟨_, hywS⟩ | ⟨hw_abc, _⟩
    · have hmS : ({Sum.inl x, Sum.inl y, Sum.inl w} : Finset _) ∈ P.S := by_contra fun hnotS ↦
        hP.not_isNonfacialTriangle_S hK hchi hirr (isNonfacialTriangle_iff_not_mem.mpr
          ⟨Sum.inl_injective.ne hxy_ne, Sum.inl_injective.ne hyw_ne, Sum.inl_injective.ne hxw_ne,
           hadj, hywS, hxwS, hnotS⟩)
      exact (hnot_xyw (hP.facial_proj_of_mem_S (Sum.inl_injective.ne hxy_ne)
        (Sum.inl_injective.ne hxw_ne) (Sum.inl_injective.ne hyw_ne) (by simp) (by simp) (by simp)
        rfl rfl rfl hmS)).elim
    · exact (hw_not hw_abc).elim
  · rcases hP.lift_int_edge hK hy hywK with ⟨hw_not, _⟩ | ⟨_, j, hzj, hywS⟩
    · exact (hw_not hw_abc).elim
    · rcases (hP.z_eq_iff hK i j).mp (hzi.trans hzj.symm) with rfl | rfl
      · have hmS : ({Sum.inl x, Sum.inl y, P.v i} : Finset _) ∈ P.S := by_contra fun hnotS ↦
          hP.not_isNonfacialTriangle_S hK hchi hirr (isNonfacialTriangle_iff_not_mem.mpr
            ⟨Sum.inl_injective.ne hxy_ne, hywS.ne, hxwS.ne, hadj, hywS, hxwS, hnotS⟩)
        exact (hnot_xyw (hP.facial_proj_of_mem_S (Sum.inl_injective.ne hxy_ne) hxwS.ne hywS.ne
          (by simp) (by simp) (hP.v_ne_apex i) rfl rfl (hzi ▸ (hP.z_spec i).2) hmS)).elim
      · exact ⟨i, P.mem_bdryN_iff.mpr hxwS, P.mem_bdryN_iff.mpr hywS⟩

/-- `(D5)` Every interior vertex `x ∉ {P.a, P.b, P.c}` has between $2$ and $3$ boundary neighbors
in `P.S`, and `P.bdryN x` contains no antipodal pair `{i, i + 3}`. -/
theorem bdryN_bounds (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible) {x : ι}
    (hx : x ∉ ({P.a, P.b, P.c} : Finset ι)) :
    (∀ i : Fin 6, i ∈ P.bdryN x → (⟨(i.1 + 3) % 6, by omega⟩ : Fin 6) ∉ P.bdryN x) ∧
    2 ≤ (P.bdryN x).card ∧ (P.bdryN x).card ≤ 3 := by
  classical
  have : Finite ι := hK.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  have hno_ant : ∀ i : Fin 6, i ∈ P.bdryN x →
      (⟨(i.1 + 3) % 6, by omega⟩ : Fin 6) ∉ P.bdryN x := fun i hi hi3 ↦
    hP.no_common_int_neighbor hK hx (hP.hv_inj.ne fun h ↦ by have := Fin.mk.inj h; omega)
      (hP.z_spec i).2 (((hP.proj_v_antipodal hK).1 i).trans (hP.z_spec i).2)
      (P.mem_bdryN_iff.mp hi) (P.mem_bdryN_iff.mp hi3)
  have hle3 : (P.bdryN x).card ≤ 3 := by
    have hpair : ∀ k : Fin 3,
        ((P.bdryN x) ∩ {⟨k.1, by omega⟩, ⟨k.1 + 3, by omega⟩}).card ≤ 1 := fun k ↦
      Finset.card_le_one.mpr fun p hp q hq ↦ by
        obtain ⟨hpB, hp2⟩ := Finset.mem_inter.mp hp
        obtain ⟨hqB, hq2⟩ := Finset.mem_inter.mp hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp2 hq2
        rcases hp2 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · rfl
        · exact (hno_ant _ hpB (by convert hqB using 1; exact Fin.ext (by dsimp only; omega))).elim
        · exact (hno_ant _ hqB (by convert hpB using 1; exact Fin.ext (by dsimp only; omega))).elim
        · rfl
    let A₀ := P.bdryN x ∩ {0, 3}
    let A₁ := P.bdryN x ∩ {1, 4}
    let A₂ := P.bdryN x ∩ {2, 5}
    have hunion : P.bdryN x = A₀ ∪ A₁ ∪ A₂ := by
      ext r; simp only [A₀, A₁, A₂, Finset.mem_union, Finset.mem_inter]
      refine ⟨fun hr ↦ ?_,
        fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
      fin_cases r <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hr ⊢ <;> simp [hr]
    calc (P.bdryN x).card
      _ = (A₀ ∪ A₁ ∪ A₂).card := congrArg Finset.card hunion
      _ ≤ A₀.card + A₁.card + A₂.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ 1 + 1 + 1 := Nat.add_le_add (Nat.add_le_add (hpair 0) (hpair 1)) (hpair 2)
  refine ⟨hno_ant, by_contra fun hlt2 ↦ ?_, hle3⟩
  let IntN : Finset ι := Finset.univ.filter fun y : ι ↦
    y ∉ ({P.a, P.b, P.c} : Finset ι) ∧ P.S.oneSkeleton.Adj (Sum.inl x) (Sum.inl y)
  have hnb_set : {u : ι ⊕ Fin 4 | P.S.oneSkeleton.Adj (Sum.inl x) u} =
      ↑(IntN.image (Sum.inl : ι → ι ⊕ Fin 4) ∪ (P.bdryN x).image P.v) := by
    ext u; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
      IntN, Finset.mem_filter, Finset.mem_univ, true_and, P.mem_bdryN_iff]
    refine ⟨fun hadj ↦ ?_,
      fun h ↦ by rcases h with ⟨_, ⟨_, ha⟩, rfl⟩ | ⟨_, ha, rfl⟩ <;> exact ha⟩
    rcases hP.eq_apex_or_mem_range_v_or_inl u with rfl | ⟨i, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (hP.inl_not_mem_range_v hx ((hP.apex_adj_iff _).mp hadj.symm)).elim
    · exact Or.inr ⟨i, hadj, rfl⟩
    · exact Or.inl ⟨y, ⟨hy, hadj⟩, rfl⟩
  have hdeg_split : ({u : ι ⊕ Fin 4 | P.S.oneSkeleton.Adj (Sum.inl x) u}).ncard =
      IntN.card + (P.bdryN x).card := by
    have hdisj : Disjoint (IntN.image (Sum.inl : ι → ι ⊕ Fin 4)) ((P.bdryN x).image P.v) :=
      Finset.disjoint_left.mpr fun _ hu1 hu2 ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu1
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hu2
        exact hP.inl_not_mem_range_v (Finset.mem_filter.mp hy).2.1 ⟨i, hi⟩
    rw [hnb_set, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ hP.hv_inj]
  have hge4 := hP.deg_S_inl_ge_four hK hchi hirr hx
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < IntN.card)
  by_cases hB0 : (P.bdryN x).card = 0
  · obtain ⟨i, hi, -⟩ := hP.antipodal_bridge hK hchi hirr hx (Finset.mem_filter.mp hy₀).2.1
      (Finset.mem_filter.mp hy₀).2.2
    have := Finset.card_pos.mpr ⟨i, hi⟩; omega
  · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (by omega : (P.bdryN x).card = 1)
    let i₃ : Fin 6 := ⟨(i₀.1 + 3) % 6, by omega⟩
    have hall_i3 : ∀ y ∈ IntN, P.S.oneSkeleton.Adj (Sum.inl y) (P.v i₃) := fun y hy ↦ by
      obtain ⟨i, hi, hi3'⟩ := hP.antipodal_bridge hK hchi hirr hx (Finset.mem_filter.mp hy).2.1
        (Finset.mem_filter.mp hy).2.2
      have hi_eq : i = i₀ := Finset.mem_singleton.mp (hi₀_eq ▸ hi)
      subst hi_eq; exact P.mem_bdryN_iff.mp hi3'
    have hverts_lk : (P.S.vertexLink (Sum.inl x)).vertices =
        ↑(IntN.image (Sum.inl : ι → ι ⊕ Fin 4) ∪ {P.v i₀}) := by
      rw [show (P.S.vertexLink (Sum.inl x)).vertices =
        {u : ι ⊕ Fin 4 | P.S.oneSkeleton.Adj (Sum.inl x) u} from
        Set.ext fun _ ↦ mem_vertices_vertexLink_iff, hnb_set, hi₀_eq, Finset.image_singleton]
    have hcyc_x := isInteriorVertex_iff.mp (hP.hS.isInteriorVertex (Sum.inl x))
    let IntSub : Set (ι ⊕ Fin 4) := ↑(IntN.image (Sum.inl : ι → ι ⊕ Fin 4))
    have hInt_closed : ∀ u ∈ IntSub, ∀ w,
        (P.S.vertexLink (Sum.inl x)).oneSkeleton.Adj u w → w ∈ IntSub := fun u hu w huw ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      have hw_v := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj huw
      rw [hverts_lk] at hw_v
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hw_v) with hm | hm
      · exact Finset.mem_coe.mpr hm
      · exfalso; rw [Finset.mem_singleton.mp hm] at huw
        have hy_i0 : P.S.oneSkeleton.Adj (Sum.inl y) (P.v i₀) := adj_of_mem_triple huw.ne
          ((show ({Sum.inl y, P.v i₀, Sum.inl x} : Finset _) = {Sum.inl x, Sum.inl y, P.v i₀} by
            ext; simp; tauto) ▸ (oneSkeleton_vertexLink_adj_iff.mp huw).2.2.2)
        exact hP.no_common_int_neighbor hK (Finset.mem_filter.mp hy).2.1
          (hP.hv_inj.ne fun h ↦ by have := Fin.mk.inj h; omega)
          (hP.z_spec i₀).2 (((hP.proj_v_antipodal hK).1 i₀).trans (hP.z_spec i₀).2)
          hy_i0 (hall_i3 y hy)
    have hy₀_v : Sum.inl y₀ ∈ (P.S.vertexLink (Sum.inl x)).vertices :=
      hverts_lk ▸ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy₀))
    have hr := (SimpleGraph.reachable_iff_reflTransGen (Sum.inl y₀) (P.v i₀)).mp
      ((PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc_x).2.2.2.1 (Sum.inl y₀) hy₀_v
        (P.v i₀) (by rw [hverts_lk]; simp))
    have hvi₀_mem : P.v i₀ ∈ IntSub := hr.rec
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy₀))
      fun {_ _} _ hs ih ↦ hInt_closed _ ih _ hs
    obtain ⟨y, hy, hvy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hvi₀_mem)
    exact hP.inl_not_mem_range_v (Finset.mem_filter.mp hy).2.1 ⟨i₀, hvy.symm⟩

/-- Any $3$-clique in `P.S` avoiding `Sum.inr 3` projects to a $2$-simplex of `K`. -/
theorem facial_of_S_clique3 (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible)
    {u₁ u₂ u₃ : ι ⊕ Fin 4} {x₁ x₂ x₃ : ι}
    (ha12 : P.S.oneSkeleton.Adj u₁ u₂) (ha23 : P.S.oneSkeleton.Adj u₂ u₃)
    (ha13 : P.S.oneSkeleton.Adj u₁ u₃)
    (hna1 : u₁ ≠ Sum.inr 3) (hna2 : u₂ ≠ Sum.inr 3) (hna3 : u₃ ≠ Sum.inr 3)
    (hp1 : P.proj u₁ = some x₁) (hp2 : P.proj u₂ = some x₂)
    (hp3 : P.proj u₃ = some x₃) :
    ({x₁, x₂, x₃} : Finset ι) ∈ K :=
  hP.facial_proj_of_mem_S ha12.ne ha13.ne ha23.ne hna1 hna2 hna3 hp1 hp2 hp3
    (by_contra fun hnot ↦ hP.not_isNonfacialTriangle_S hK hchi hirr
      (isNonfacialTriangle_iff_not_mem.mpr ⟨ha12.ne, ha23.ne, ha13.ne, ha12, ha23, ha13, hnot⟩))

/-- A cyclically adjacent pair `i, j ∈ P.bdryN x` yields the $2$-simplex `{P.z i, P.z j, x}` in
`K`. -/
theorem facial_bdry2_int (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible)
    (i j : Fin 6) (hcyc : cycAdj 6 i j) {x : ι} (hi : i ∈ P.bdryN x) (hj : j ∈ P.bdryN x) :
    ({P.z i, P.z j, x} : Finset ι) ∈ K :=
  hP.facial_of_S_clique3 hK hchi hirr ((hP.v_adj_iff hK i j).mpr hcyc)
    (P.mem_bdryN_iff.mp hj).symm (P.mem_bdryN_iff.mp hi).symm
    (hP.v_ne_apex i) (hP.v_ne_apex j) (by simp) (hP.z_spec i).2 (hP.z_spec j).2 rfl

/-- An interior edge `Sum.inl x ~ Sum.inl y` with a common boundary neighbor `i` yields the
$2$-simplex `{P.z i, x, y}` in `K`. -/
theorem facial_bdry_int2 (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible)
    (i : Fin 6) {x y : ι} (hi_x : i ∈ P.bdryN x) (hi_y : i ∈ P.bdryN y)
    (hadj : P.S.oneSkeleton.Adj (Sum.inl x) (Sum.inl y)) :
    ({P.z i, x, y} : Finset ι) ∈ K :=
  hP.facial_of_S_clique3 hK hchi hirr (P.mem_bdryN_iff.mp hi_x).symm hadj
    (P.mem_bdryN_iff.mp hi_y).symm (hP.v_ne_apex i) (by simp) (by simp) (hP.z_spec i).2 rfl rfl

/-- Three pairwise adjacent interior vertices in `P.S` form a $2$-simplex in `K`. -/
theorem facial_int3 (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible) {x y w : ι}
    (hxy : P.S.oneSkeleton.Adj (Sum.inl x) (Sum.inl y))
    (hyw : P.S.oneSkeleton.Adj (Sum.inl y) (Sum.inl w))
    (hxw : P.S.oneSkeleton.Adj (Sum.inl x) (Sum.inl w)) :
    ({x, y, w} : Finset ι) ∈ K :=
  hP.facial_of_S_clique3 hK hchi hirr hxy hyw hxw (by simp) (by simp) (by simp) rfl rfl rfl

end IsPinchedSphere
end PinchedDisk
end CutDisk
end AbstractSimplicialComplex
