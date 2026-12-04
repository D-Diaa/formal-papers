module

public import PaperLib.AlgebraicTopology.Quasicategory.PointDiagram
public import PaperLib.AlgebraicTopology.Quasicategory.RelativeSlice

/-!
# Join Associativity and Coslice–Slice Interchange

This module constructs the canonical associativity isomorphism
`SSet.join.assocIso : join (join A B) C ≅ join A (join B C)` of simplicial joins, derives the
coslice–slice interchange isomorphism `SSet.cosliceSliceIso : (D_{/q})_{b_L/} ≅ (D_{p/})_{/b_R}`,
and proves that the double-slice comparison map `(D_{/y})_{b₀/} ⟶ D_{/y} ×_D D_{x/}` is a Kan
fibration (`SSet.fibration_coslice_slice_pullback`).
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MorphismProperty
open scoped SSet.modelCategoryQuillen

namespace SSet

/-! ### 1. Associativity of simplicial joins -/

section JoinAssoc

variable {X Y A B C A' B' C' : SSet.{u}}

private lemma vertex_app_eq_of_hom (p : X ⟶ Δ[1]) {n : ℕ} (x : X _⦋n⦌) (j : Fin (n + 1)) :
    p.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x) 0 = p.app (op ⦋n⦌) x j :=
  congrArg (fun s : Δ[1] _⦋0⦌ ↦ s 0)
    (NatTrans.naturality_apply p (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x)

private lemma vertex_mem_joinFiber_iff (p : X ⟶ Δ[1]) (e : Fin 2) {n : ℕ} (x : X _⦋n⦌)
    (j : Fin (n + 1)) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x ∈ (joinFiber p e).obj (op ⦋0⦌) ↔
      p.app (op ⦋n⦌) x j = e := by
  rw [mem_joinFiber_iff]
  constructor
  · intro h
    rw [← vertex_app_eq_of_hom p x j]
    exact h 0
  · intro h t
    rw [Fin.eq_zero t, vertex_app_eq_of_hom]
    exact h

private lemma edge_mem_joinFiber_zero_of_end (p : X ⟶ Δ[1]) {n : ℕ} (x : X _⦋n⦌)
    {j k : Fin (n + 1)} (hjk : j ≤ k) (hk : p.app (op ⦋n⦌) x k = 0) :
    X.map (stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk)).op x ∈
      (joinFiber p 0).obj (op ⦋1⦌) := by
  rw [mem_joinFiber_iff]
  intro t
  rw [NatTrans.naturality_apply p (stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk)).op x]
  change (p.app (op ⦋n⦌) x) (stdSimplex.edge.{u} n j k hjk t) = 0
  fin_cases t
  · change p.app (op ⦋n⦌) x j = 0
    exact le_antisymm ((stdSimplex.monotone_apply (p.app (op ⦋n⦌) x) hjk).trans hk.le)
      (Fin.zero_le _)
  · exact hk

private lemma edge_mem_joinFiber_one_of_start (p : X ⟶ Δ[1]) {n : ℕ} (x : X _⦋n⦌)
    {j k : Fin (n + 1)} (hjk : j ≤ k) (hj : p.app (op ⦋n⦌) x j = 1) :
    X.map (stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk)).op x ∈
      (joinFiber p 1).obj (op ⦋1⦌) := by
  rw [mem_joinFiber_iff]
  intro t
  rw [NatTrans.naturality_apply p (stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk)).op x]
  change (p.app (op ⦋n⦌) x) (stdSimplex.edge.{u} n j k hjk t) = 1
  fin_cases t
  · exact hj
  · change p.app (op ⦋n⦌) x k = 1
    exact le_antisymm (Fin.le_last _) (hj.symm.le.trans
      (stdSimplex.monotone_apply (p.app (op ⦋n⦌) x) hjk))

private lemma const_comp_edge_zero {n : ℕ} (j k : Fin (n + 1)) (hjk : j ≤ k) :
    SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ j := by
  ext t : 3
  have ht : t = 0 := Fin.eq_zero t
  subst ht
  rfl

private lemma const_comp_edge_one {n : ℕ} (j k : Fin (n + 1)) (hjk : j ≤ k) :
    SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ k := by
  ext t : 3
  have ht : t = 0 := Fin.eq_zero t
  subst ht
  rfl

private lemma const_comp_hom {n n' : ℕ} (f : ⦋n'⦌ ⟶ ⦋n⦌) (j : Fin (n' + 1)) :
    SimplexCategory.const ⦋0⦌ ⦋n'⦌ j ≫ f = SimplexCategory.const ⦋0⦌ ⦋n⦌ (f.toOrderHom j) := by
  ext t : 3
  have ht : t = 0 := Fin.eq_zero t
  subst ht
  rfl

private lemma postcomp_left_eq (d : JoinData X A B) (f : A ⟶ A') (g : B ⟶ B') :
    (d.postcomp f g).left =
      (Subcomplex.eqToIso (congrArg (fun q ↦ joinFiber q 0) (JoinData.postcomp_p d f g))).hom ≫
        d.left ≫ f := by
  ext n ⟨x, hx⟩
  exact JoinData.postcomp_left_app d f g x hx

private lemma postcomp_right_eq (d : JoinData X A B) (f : A ⟶ A') (g : B ⟶ B') :
    (d.postcomp f g).right =
      (Subcomplex.eqToIso (congrArg (fun q ↦ joinFiber q 1) (JoinData.postcomp_p d f g))).hom ≫
        d.right ≫ g := by
  ext n ⟨x, hx⟩
  exact JoinData.postcomp_right_app d f g x hx

private lemma hom_delta1_ext {X : SSet.{u}} {f g : X ⟶ Δ[1]}
    (h : ∀ (n : ℕ) (x : X _⦋n⦌) (j : Fin (n + 1)),
      f.app (op ⦋n⦌) x j = g.app (op ⦋n⦌) x j) : f = g := by
  ext ⟨⟨n⟩⟩ x i
  exact congrArg Fin.val (h n x i)

private lemma joinData_eq_left_app {Y A B : SSet.{u}} {d₁ d₂ : JoinData Y A B}
    (h : d₁ = d₂) {n : ℕ} (x : Y _⦋n⦌)
    (hx₁ : x ∈ (joinFiber d₁.p 0).obj (op ⦋n⦌))
    (hx₂ : x ∈ (joinFiber d₂.p 0).obj (op ⦋n⦌)) :
    d₁.left.app (op ⦋n⦌) ⟨x, hx₁⟩ = d₂.left.app (op ⦋n⦌) ⟨x, hx₂⟩ := by
  subst h; rfl

private lemma joinData_eq_right_app {Y A B : SSet.{u}} {d₁ d₂ : JoinData Y A B}
    (h : d₁ = d₂) {n : ℕ} (x : Y _⦋n⦌)
    (hx₁ : x ∈ (joinFiber d₁.p 1).obj (op ⦋n⦌))
    (hx₂ : x ∈ (joinFiber d₂.p 1).obj (op ⦋n⦌)) :
    d₁.right.app (op ⦋n⦌) ⟨x, hx₁⟩ = d₂.right.app (op ⦋n⦌) ⟨x, hx₂⟩ := by
  subst h; rfl

private lemma joinData_precomp_left_app {X Y A B : SSet.{u}} {d₁ : JoinData X A B}
    {d₂ : JoinData Y A B} {g : X ⟶ Y} (h : d₁ = d₂.precomp g) {n : ℕ} (x : X _⦋n⦌)
    (hx₁ : x ∈ (joinFiber d₁.p 0).obj (op ⦋n⦌)) :
    ∃ hx₂ : g.app (op ⦋n⦌) x ∈ (joinFiber d₂.p 0).obj (op ⦋n⦌),
      d₁.left.app (op ⦋n⦌) ⟨x, hx₁⟩ = d₂.left.app (op ⦋n⦌) ⟨g.app (op ⦋n⦌) x, hx₂⟩ := by
  subst h
  exact ⟨(mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hx₁ j,
    JoinData.precomp_left_app d₂ g x hx₁⟩

private lemma joinData_precomp_right_app {X Y A B : SSet.{u}} {d₁ : JoinData X A B}
    {d₂ : JoinData Y A B} {g : X ⟶ Y} (h : d₁ = d₂.precomp g) {n : ℕ} (x : X _⦋n⦌)
    (hx₁ : x ∈ (joinFiber d₁.p 1).obj (op ⦋n⦌)) :
    ∃ hx₂ : g.app (op ⦋n⦌) x ∈ (joinFiber d₂.p 1).obj (op ⦋n⦌),
      d₁.right.app (op ⦋n⦌) ⟨x, hx₁⟩ = d₂.right.app (op ⦋n⦌) ⟨g.app (op ⦋n⦌) x, hx₂⟩ := by
  subst h
  exact ⟨(mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hx₁ j,
    JoinData.precomp_right_app d₂ g x hx₁⟩

private lemma joinData_postcomp_left_app {X A B A' B' : SSet.{u}} (d : JoinData X A B)
    (f : A ⟶ A') (g : B ⟶ B') {n : ℕ} (x : X _⦋n⦌)
    (hx₁ : x ∈ (joinFiber (d.postcomp f g).p 0).obj (op ⦋n⦌)) :
    ∃ hx₂ : x ∈ (joinFiber d.p 0).obj (op ⦋n⦌),
      (d.postcomp f g).left.app (op ⦋n⦌) ⟨x, hx₁⟩ = f.app (op ⦋n⦌) (d.left.app (op ⦋n⦌) ⟨x, hx₂⟩) :=
  ⟨by rwa [JoinData.postcomp_p] at hx₁, JoinData.postcomp_left_app d f g x hx₁⟩

private lemma joinData_postcomp_right_app {X A B A' B' : SSet.{u}} (d : JoinData X A B)
    (f : A ⟶ A') (g : B ⟶ B') {n : ℕ} (x : X _⦋n⦌)
    (hx₁ : x ∈ (joinFiber (d.postcomp f g).p 1).obj (op ⦋n⦌)) :
    ∃ hx₂ : x ∈ (joinFiber d.p 1).obj (op ⦋n⦌),
      (d.postcomp f g).right.app (op ⦋n⦌) ⟨x, hx₁⟩ =
        g.app (op ⦋n⦌) (d.right.app (op ⦋n⦌) ⟨x, hx₂⟩) :=
  ⟨by rwa [JoinData.postcomp_p] at hx₁, JoinData.postcomp_right_app d f g x hx₁⟩

private def assocToFunP (d : JoinData X (join A B) C) : X ⟶ Δ[1] where
  app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
    stdSimplex.objMk ⟨fun j ↦
      if h : d.p.app (op ⦋n⦌) x j = 0 then
        (join.homEquiv d.left).p.app (op ⦋0⦌)
          ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x,
            (vertex_mem_joinFiber_iff d.p 0 x j).2 h⟩ 0
      else 1, fun j k hjk ↦ by
      dsimp only
      by_cases hk : d.p.app (op ⦋n⦌) x k = 0
      · have hj : d.p.app (op ⦋n⦌) x j = 0 :=
          le_antisymm ((stdSimplex.monotone_apply (d.p.app (op ⦋n⦌) x) hjk).trans hk.le)
            (Fin.zero_le _)
        rw [dite_eq_left hj, dite_eq_left hk]
        let e : (joinFiber d.p 0 : SSet) _⦋1⦌ :=
          ⟨_, edge_mem_joinFiber_zero_of_end d.p x hjk hk⟩
        have h0 : (joinFiber d.p 0 : SSet).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e =
            ⟨_, (vertex_mem_joinFiber_iff d.p 0 x j).2 hj⟩ := by
          apply Subtype.ext
          change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
            (X.map (stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk)).op x) = _
          rw [← Functor.map_comp_apply, ← op_comp, const_comp_edge_zero]
        have h1 : (joinFiber d.p 0 : SSet).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e =
            ⟨_, (vertex_mem_joinFiber_iff d.p 0 x k).2 hk⟩ := by
          apply Subtype.ext
          change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
            (X.map (stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk)).op x) = _
          rw [← Functor.map_comp_apply, ← op_comp, const_comp_edge_one]
        rw [← h0, ← h1, vertex_app_eq_of_hom, vertex_app_eq_of_hom]
        exact stdSimplex.monotone_apply _ (Fin.zero_le 1)
      · rw [dite_eq_right hk]
        exact Fin.le_last _⟩
  naturality := fun ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    stdSimplex.ext _ _ fun j ↦ by
      have hdp : d.p.app (op ⦋n'⦌) (X.map f x) j = d.p.app (op ⦋n⦌) x (f.unop.toOrderHom j) :=
        congrArg (fun s : Δ[1] _⦋n'⦌ ↦ s j) (NatTrans.naturality_apply d.p f x)
      have hmap : X.map (SimplexCategory.const ⦋0⦌ ⦋n'⦌ j).op (X.map f x) =
          X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (f.unop.toOrderHom j)).op x := by
        rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp, const_comp_hom]
        rfl
      change (if h : d.p.app (op ⦋n'⦌) (X.map f x) j = 0 then
          (join.homEquiv d.left).p.app (op ⦋0⦌) ⟨_, (vertex_mem_joinFiber_iff d.p 0 _ j).2 h⟩ 0
        else 1) =
        (if h : d.p.app (op ⦋n⦌) x (f.unop.toOrderHom j) = 0 then
          (join.homEquiv d.left).p.app (op ⦋0⦌) ⟨_, (vertex_mem_joinFiber_iff d.p 0 _ _).2 h⟩ 0
        else 1)
      by_cases h : d.p.app (op ⦋n⦌) x (f.unop.toOrderHom j) = 0
      · have h' : d.p.app (op ⦋n'⦌) (X.map f x) j = 0 := hdp.trans h
        rw [dite_eq_left h', dite_eq_left h]
        congr 2
        exact Subtype.ext hmap
      · have h' : d.p.app (op ⦋n'⦌) (X.map f x) j ≠ 0 := by rwa [hdp]
        rw [dite_eq_right h', dite_eq_right h]

private lemma assocToFunP_app_apply (d : JoinData X (join A B) C) {n : ℕ} (x : X _⦋n⦌)
    (j : Fin (n + 1)) :
    (assocToFunP d).app (op ⦋n⦌) x j =
      if h : d.p.app (op ⦋n⦌) x j = 0 then
        (join.homEquiv d.left).p.app (op ⦋0⦌)
          ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x,
            (vertex_mem_joinFiber_iff d.p 0 x j).2 h⟩ 0
      else 1 := rfl

private lemma mem_joinFiber_assocToFunP_zero_iff (d : JoinData X (join A B) C) {n : ℕ}
    (x : X _⦋n⦌) :
    x ∈ (joinFiber (assocToFunP d) 0).obj (op ⦋n⦌) ↔
      ∃ hx : x ∈ (joinFiber d.p 0).obj (op ⦋n⦌),
        ⟨x, hx⟩ ∈ (joinFiber (join.homEquiv d.left).p 0).obj (op ⦋n⦌) := by
  rw [mem_joinFiber_iff]
  constructor
  · intro h
    have hx : x ∈ (joinFiber d.p 0).obj (op ⦋n⦌) := by
      rw [mem_joinFiber_iff]
      intro j
      have hj := h j
      rw [assocToFunP_app_apply] at hj
      by_cases h0 : d.p.app (op ⦋n⦌) x j = 0
      · exact h0
      · rw [dite_eq_right h0] at hj; exact absurd hj (by decide)
    refine ⟨hx, (mem_joinFiber_iff _ _ _).2 fun j ↦ ?_⟩
    have hj := h j
    rw [assocToFunP_app_apply, dite_eq_left ((mem_joinFiber_iff d.p 0 x).1 hx j)] at hj
    rw [← vertex_app_eq_of_hom]
    exact hj
  · rintro ⟨hx, hLx⟩ j
    rw [assocToFunP_app_apply, dite_eq_left ((mem_joinFiber_iff d.p 0 x).1 hx j)]
    have h0 := (mem_joinFiber_iff _ _ _).1 hLx j
    rwa [← vertex_app_eq_of_hom] at h0

private def assocToFunRightData (d : JoinData X (join A B) C) :
    JoinData (joinFiber (assocToFunP d) 1 : SSet) B C where
  p := (joinFiber (assocToFunP d) 1).ι ≫ d.p
  left :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        have hx0 : x.1.1 ∈ (joinFiber d.p 0).obj (op ⦋n⦌) :=
          (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 x.2 j
        have hx1 : (Subtype.mk x.1.1 hx0 : (joinFiber d.p 0 : SSet) _⦋n⦌) ∈
            (joinFiber (join.homEquiv d.left).p 1).obj (op ⦋n⦌) := by
          rw [mem_joinFiber_iff]
          intro j
          have h1 := (mem_joinFiber_iff _ _ _).1 x.1.2 j
          rw [assocToFunP_app_apply, dite_eq_left ((mem_joinFiber_iff d.p 0 _).1 hx0 j)] at h1
          rw [← vertex_app_eq_of_hom]
          exact h1
        (join.homEquiv d.left).right.app (op ⦋n⦌) (Subtype.mk (Subtype.mk x.1.1 hx0) hx1)
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ f ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, hx'⟩ ↦ by
        have hx0 : x ∈ (joinFiber d.p 0).obj (op ⦋n⦌) :=
          (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hx' j
        have hx1 : (Subtype.mk x hx0 : (joinFiber d.p 0 : SSet) _⦋n⦌) ∈
            (joinFiber (join.homEquiv d.left).p 1).obj (op ⦋n⦌) := by
          rw [mem_joinFiber_iff]
          intro j
          have h1 := (mem_joinFiber_iff _ _ _).1 hx j
          rw [assocToFunP_app_apply, dite_eq_left ((mem_joinFiber_iff d.p 0 _).1 hx0 j)] at h1
          rw [← vertex_app_eq_of_hom]
          exact h1
        exact NatTrans.naturality_apply (join.homEquiv d.left).right f
          (Subtype.mk (Subtype.mk x hx0) hx1) }
  right :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        have hx1 : x.1.1 ∈ (joinFiber d.p 1).obj (op ⦋n⦌) :=
          (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 x.2 j
        d.right.app (op ⦋n⦌) ⟨x.1.1, hx1⟩
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ f ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, hx'⟩ ↦ by
        have hx1 : x ∈ (joinFiber d.p 1).obj (op ⦋n⦌) :=
          (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hx' j
        exact NatTrans.naturality_apply d.right f ⟨x, hx1⟩ }

private def assocToFun (d : JoinData X (join A B) C) : JoinData X A (join B C) where
  p := assocToFunP d
  left :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        let h := (mem_joinFiber_assocToFunP_zero_iff d x.1).1 x.2
        (join.homEquiv d.left).left.app (op ⦋n⦌) (Subtype.mk (Subtype.mk x.1 h.1) h.2)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦
        NatTrans.naturality_apply (join.homEquiv d.left).left f
          (Subtype.mk (Subtype.mk x ((mem_joinFiber_assocToFunP_zero_iff d x).1 hx).1)
            ((mem_joinFiber_assocToFunP_zero_iff d x).1 hx).2) }
  right := join.homEquiv.symm (assocToFunRightData d)

private def assocInvFunP (e : JoinData X A (join B C)) : X ⟶ Δ[1] where
  app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
    stdSimplex.objMk ⟨fun j ↦
      if h : e.p.app (op ⦋n⦌) x j = 1 then
        (join.homEquiv e.right).p.app (op ⦋0⦌)
          ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x,
            (vertex_mem_joinFiber_iff e.p 1 x j).2 h⟩ 0
      else 0, fun j k hjk ↦ by
      dsimp only
      by_cases hj : e.p.app (op ⦋n⦌) x j = 1
      · have hk : e.p.app (op ⦋n⦌) x k = 1 :=
          le_antisymm (Fin.le_last _) (hj.symm.le.trans
            (stdSimplex.monotone_apply (e.p.app (op ⦋n⦌) x) hjk))
        rw [dite_eq_left hj, dite_eq_left hk]
        let ed : (joinFiber e.p 1 : SSet) _⦋1⦌ :=
          ⟨_, edge_mem_joinFiber_one_of_start e.p x hjk hj⟩
        have h0 : (joinFiber e.p 1 : SSet).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ed =
            ⟨_, (vertex_mem_joinFiber_iff e.p 1 x j).2 hj⟩ := by
          apply Subtype.ext
          change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
            (X.map (stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk)).op x) = _
          rw [← Functor.map_comp_apply, ← op_comp, const_comp_edge_zero]
        have h1 : (joinFiber e.p 1 : SSet).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ed =
            ⟨_, (vertex_mem_joinFiber_iff e.p 1 x k).2 hk⟩ := by
          apply Subtype.ext
          change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
            (X.map (stdSimplex.objEquiv (stdSimplex.edge.{u} n j k hjk)).op x) = _
          rw [← Functor.map_comp_apply, ← op_comp, const_comp_edge_one]
        rw [← h0, ← h1, vertex_app_eq_of_hom, vertex_app_eq_of_hom]
        exact stdSimplex.monotone_apply _ (Fin.zero_le 1)
      · rw [dite_eq_right hj]
        exact Fin.zero_le _⟩
  naturality := fun ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    stdSimplex.ext _ _ fun j ↦ by
      have hep : e.p.app (op ⦋n'⦌) (X.map f x) j = e.p.app (op ⦋n⦌) x (f.unop.toOrderHom j) :=
        congrArg (fun s : Δ[1] _⦋n'⦌ ↦ s j) (NatTrans.naturality_apply e.p f x)
      have hmap : X.map (SimplexCategory.const ⦋0⦌ ⦋n'⦌ j).op (X.map f x) =
          X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (f.unop.toOrderHom j)).op x := by
        rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp, const_comp_hom]
        rfl
      change (if h : e.p.app (op ⦋n'⦌) (X.map f x) j = 1 then
          (join.homEquiv e.right).p.app (op ⦋0⦌) ⟨_, (vertex_mem_joinFiber_iff e.p 1 _ j).2 h⟩ 0
        else 0) =
        (if h : e.p.app (op ⦋n⦌) x (f.unop.toOrderHom j) = 1 then
          (join.homEquiv e.right).p.app (op ⦋0⦌) ⟨_, (vertex_mem_joinFiber_iff e.p 1 _ _).2 h⟩ 0
        else 0)
      by_cases h : e.p.app (op ⦋n⦌) x (f.unop.toOrderHom j) = 1
      · have h' : e.p.app (op ⦋n'⦌) (X.map f x) j = 1 := hep.trans h
        rw [dite_eq_left h', dite_eq_left h]
        congr 2
        exact Subtype.ext hmap
      · have h' : e.p.app (op ⦋n'⦌) (X.map f x) j ≠ 1 := by rwa [hep]
        rw [dite_eq_right h', dite_eq_right h]

private lemma assocInvFunP_app_apply (e : JoinData X A (join B C)) {n : ℕ} (x : X _⦋n⦌)
    (j : Fin (n + 1)) :
    (assocInvFunP e).app (op ⦋n⦌) x j =
      if h : e.p.app (op ⦋n⦌) x j = 1 then
        (join.homEquiv e.right).p.app (op ⦋0⦌)
          ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x,
            (vertex_mem_joinFiber_iff e.p 1 x j).2 h⟩ 0
      else 0 := rfl

private lemma mem_joinFiber_assocInvFunP_one_iff (e : JoinData X A (join B C)) {n : ℕ}
    (x : X _⦋n⦌) :
    x ∈ (joinFiber (assocInvFunP e) 1).obj (op ⦋n⦌) ↔
      ∃ hx : x ∈ (joinFiber e.p 1).obj (op ⦋n⦌),
        ⟨x, hx⟩ ∈ (joinFiber (join.homEquiv e.right).p 1).obj (op ⦋n⦌) := by
  rw [mem_joinFiber_iff]
  constructor
  · intro h
    have hx : x ∈ (joinFiber e.p 1).obj (op ⦋n⦌) := by
      rw [mem_joinFiber_iff]
      intro j
      have hj := h j
      rw [assocInvFunP_app_apply] at hj
      by_cases h1 : e.p.app (op ⦋n⦌) x j = 1
      · exact h1
      · rw [dite_eq_right h1] at hj; exact absurd hj (by decide)
    refine ⟨hx, (mem_joinFiber_iff _ _ _).2 fun j ↦ ?_⟩
    have hj := h j
    rw [assocInvFunP_app_apply, dite_eq_left ((mem_joinFiber_iff e.p 1 x).1 hx j)] at hj
    rw [← vertex_app_eq_of_hom]
    exact hj
  · rintro ⟨hx, hRx⟩ j
    rw [assocInvFunP_app_apply, dite_eq_left ((mem_joinFiber_iff e.p 1 x).1 hx j)]
    have h1 := (mem_joinFiber_iff _ _ _).1 hRx j
    rwa [← vertex_app_eq_of_hom] at h1

private def assocInvFunLeftData (e : JoinData X A (join B C)) :
    JoinData (joinFiber (assocInvFunP e) 0 : SSet) A B where
  p := (joinFiber (assocInvFunP e) 0).ι ≫ e.p
  left :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        have hx0 : x.1.1 ∈ (joinFiber e.p 0).obj (op ⦋n⦌) :=
          (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 x.2 j
        e.left.app (op ⦋n⦌) ⟨x.1.1, hx0⟩
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ f ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, hx'⟩ ↦ by
        have hx0 : x ∈ (joinFiber e.p 0).obj (op ⦋n⦌) :=
          (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hx' j
        exact NatTrans.naturality_apply e.left f ⟨x, hx0⟩ }
  right :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        have hx1 : x.1.1 ∈ (joinFiber e.p 1).obj (op ⦋n⦌) :=
          (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 x.2 j
        have hx0 : (Subtype.mk x.1.1 hx1 : (joinFiber e.p 1 : SSet) _⦋n⦌) ∈
            (joinFiber (join.homEquiv e.right).p 0).obj (op ⦋n⦌) := by
          rw [mem_joinFiber_iff]
          intro j
          have h0 := (mem_joinFiber_iff _ _ _).1 x.1.2 j
          rw [assocInvFunP_app_apply, dite_eq_left ((mem_joinFiber_iff e.p 1 _).1 hx1 j)] at h0
          rw [← vertex_app_eq_of_hom]
          exact h0
        (join.homEquiv e.right).left.app (op ⦋n⦌) (Subtype.mk (Subtype.mk x.1.1 hx1) hx0)
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ f ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, hx'⟩ ↦ by
        have hx1 : x ∈ (joinFiber e.p 1).obj (op ⦋n⦌) :=
          (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hx' j
        have hx0 : (Subtype.mk x hx1 : (joinFiber e.p 1 : SSet) _⦋n⦌) ∈
            (joinFiber (join.homEquiv e.right).p 0).obj (op ⦋n⦌) := by
          rw [mem_joinFiber_iff]
          intro j
          have h0 := (mem_joinFiber_iff _ _ _).1 hx j
          rw [assocInvFunP_app_apply, dite_eq_left ((mem_joinFiber_iff e.p 1 _).1 hx1 j)] at h0
          rw [← vertex_app_eq_of_hom]
          exact h0
        exact NatTrans.naturality_apply (join.homEquiv e.right).left f
          (Subtype.mk (Subtype.mk x hx1) hx0) }

private def assocInvFun (e : JoinData X A (join B C)) : JoinData X (join A B) C where
  p := assocInvFunP e
  left := join.homEquiv.symm (assocInvFunLeftData e)
  right :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        let h := (mem_joinFiber_assocInvFunP_one_iff e x.1).1 x.2
        (join.homEquiv e.right).right.app (op ⦋n⦌) (Subtype.mk (Subtype.mk x.1 h.1) h.2)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦
        NatTrans.naturality_apply (join.homEquiv e.right).right f
          (Subtype.mk (Subtype.mk x ((mem_joinFiber_assocInvFunP_one_iff e x).1 hx).1)
            ((mem_joinFiber_assocInvFunP_one_iff e x).1 hx).2) }

private lemma assocToFun_left_app (d : JoinData X (join A B) C) {n : ℕ} (x : X _⦋n⦌)
    (hx : x ∈ (joinFiber (assocToFun d).p 0).obj (op ⦋n⦌)) :
    ∃ (hx0 : x ∈ (joinFiber d.p 0).obj (op ⦋n⦌))
      (hx1 : (Subtype.mk x hx0 : (joinFiber d.p 0 : SSet) _⦋n⦌) ∈
        (joinFiber (join.homEquiv d.left).p 0).obj (op ⦋n⦌)),
      (assocToFun d).left.app (op ⦋n⦌) ⟨x, hx⟩ =
        (join.homEquiv d.left).left.app (op ⦋n⦌) (Subtype.mk (Subtype.mk x hx0) hx1) :=
  ⟨((mem_joinFiber_assocToFunP_zero_iff d x).1 hx).1,
    ((mem_joinFiber_assocToFunP_zero_iff d x).1 hx).2, rfl⟩

private lemma assocToFun_right_p (d : JoinData X (join A B) C) :
    (join.homEquiv (assocToFun d).right).p = (joinFiber (assocToFun d).p 1).ι ≫ d.p :=
  congrArg JoinData.p (Equiv.apply_symm_apply join.homEquiv (assocToFunRightData d))

private lemma assocToFun_right_left_app (d : JoinData X (join A B) C) {n : ℕ}
    (w : (joinFiber (assocToFun d).p 1 : SSet) _⦋n⦌)
    (hw : w ∈ (joinFiber (join.homEquiv (assocToFun d).right).p 0).obj (op ⦋n⦌)) :
    ∃ (hx0 : w.1 ∈ (joinFiber d.p 0).obj (op ⦋n⦌))
      (hx1 : (Subtype.mk w.1 hx0 : (joinFiber d.p 0 : SSet) _⦋n⦌) ∈
        (joinFiber (join.homEquiv d.left).p 1).obj (op ⦋n⦌)),
      (join.homEquiv (assocToFun d).right).left.app (op ⦋n⦌) ⟨w, hw⟩ =
        (join.homEquiv d.left).right.app (op ⦋n⦌) (Subtype.mk (Subtype.mk w.1 hx0) hx1) := by
  have hright : join.homEquiv (assocToFun d).right = assocToFunRightData d :=
    Equiv.apply_symm_apply join.homEquiv (assocToFunRightData d)
  have hw0 : w ∈ (joinFiber (assocToFunRightData d).p 0).obj (op ⦋n⦌) := by
    rw [← hright]; exact hw
  have hx0 : w.1 ∈ (joinFiber d.p 0).obj (op ⦋n⦌) :=
    (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hw0 j
  have hx1 : (Subtype.mk w.1 hx0 : (joinFiber d.p 0 : SSet) _⦋n⦌) ∈
      (joinFiber (join.homEquiv d.left).p 1).obj (op ⦋n⦌) := by
    rw [mem_joinFiber_iff]; intro j
    have h1 : (assocToFunP d).app (op ⦋n⦌) w.1 j = 1 := (mem_joinFiber_iff _ _ _).1 w.2 j
    rw [assocToFunP_app_apply, dite_eq_left ((mem_joinFiber_iff d.p 0 _).1 hx0 j)] at h1
    rwa [← vertex_app_eq_of_hom]
  exact ⟨hx0, hx1, joinData_eq_left_app hright w hw hw0⟩

private lemma assocToFun_right_right_app (d : JoinData X (join A B) C) {n : ℕ}
    (w : (joinFiber (assocToFun d).p 1 : SSet) _⦋n⦌)
    (hw : w ∈ (joinFiber (join.homEquiv (assocToFun d).right).p 1).obj (op ⦋n⦌)) :
    ∃ (hx1 : w.1 ∈ (joinFiber d.p 1).obj (op ⦋n⦌)),
      (join.homEquiv (assocToFun d).right).right.app (op ⦋n⦌) ⟨w, hw⟩ =
        d.right.app (op ⦋n⦌) ⟨w.1, hx1⟩ := by
  have hright : join.homEquiv (assocToFun d).right = assocToFunRightData d :=
    Equiv.apply_symm_apply join.homEquiv (assocToFunRightData d)
  have hw1 : w ∈ (joinFiber (assocToFunRightData d).p 1).obj (op ⦋n⦌) := by
    rw [← hright]; exact hw
  have hx1 : w.1 ∈ (joinFiber d.p 1).obj (op ⦋n⦌) :=
    (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hw1 j
  exact ⟨hx1, joinData_eq_right_app hright w hw hw1⟩

private lemma assocInvFun_left_p (e : JoinData X A (join B C)) :
    (join.homEquiv (assocInvFun e).left).p = (joinFiber (assocInvFun e).p 0).ι ≫ e.p :=
  congrArg JoinData.p (Equiv.apply_symm_apply join.homEquiv (assocInvFunLeftData e))

private lemma assocInvFun_left_left_app (e : JoinData X A (join B C)) {n : ℕ}
    (w : (joinFiber (assocInvFun e).p 0 : SSet) _⦋n⦌)
    (hw : w ∈ (joinFiber (join.homEquiv (assocInvFun e).left).p 0).obj (op ⦋n⦌)) :
    ∃ (hx0 : w.1 ∈ (joinFiber e.p 0).obj (op ⦋n⦌)),
      (join.homEquiv (assocInvFun e).left).left.app (op ⦋n⦌) ⟨w, hw⟩ =
        e.left.app (op ⦋n⦌) ⟨w.1, hx0⟩ := by
  have hleft : join.homEquiv (assocInvFun e).left = assocInvFunLeftData e :=
    Equiv.apply_symm_apply join.homEquiv (assocInvFunLeftData e)
  have hw0 : w ∈ (joinFiber (assocInvFunLeftData e).p 0).obj (op ⦋n⦌) := by
    rw [← hleft]; exact hw
  have hx0 : w.1 ∈ (joinFiber e.p 0).obj (op ⦋n⦌) :=
    (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hw0 j
  exact ⟨hx0, joinData_eq_left_app hleft w hw hw0⟩

private lemma assocInvFun_left_right_app (e : JoinData X A (join B C)) {n : ℕ}
    (w : (joinFiber (assocInvFun e).p 0 : SSet) _⦋n⦌)
    (hw : w ∈ (joinFiber (join.homEquiv (assocInvFun e).left).p 1).obj (op ⦋n⦌)) :
    ∃ (hx1 : w.1 ∈ (joinFiber e.p 1).obj (op ⦋n⦌))
      (hx0 : (Subtype.mk w.1 hx1 : (joinFiber e.p 1 : SSet) _⦋n⦌) ∈
        (joinFiber (join.homEquiv e.right).p 0).obj (op ⦋n⦌)),
      (join.homEquiv (assocInvFun e).left).right.app (op ⦋n⦌) ⟨w, hw⟩ =
        (join.homEquiv e.right).left.app (op ⦋n⦌) (Subtype.mk (Subtype.mk w.1 hx1) hx0) := by
  have hleft : join.homEquiv (assocInvFun e).left = assocInvFunLeftData e :=
    Equiv.apply_symm_apply join.homEquiv (assocInvFunLeftData e)
  have hw1 : w ∈ (joinFiber (assocInvFunLeftData e).p 1).obj (op ⦋n⦌) := by
    rw [← hleft]; exact hw
  have hx1 : w.1 ∈ (joinFiber e.p 1).obj (op ⦋n⦌) :=
    (mem_joinFiber_iff _ _ _).2 fun j ↦ (mem_joinFiber_iff _ _ _).1 hw1 j
  have hx0 : (Subtype.mk w.1 hx1 : (joinFiber e.p 1 : SSet) _⦋n⦌) ∈
      (joinFiber (join.homEquiv e.right).p 0).obj (op ⦋n⦌) := by
    rw [mem_joinFiber_iff]; intro j
    have h0 : (assocInvFunP e).app (op ⦋n⦌) w.1 j = 0 := (mem_joinFiber_iff _ _ _).1 w.2 j
    rw [assocInvFunP_app_apply, dite_eq_left ((mem_joinFiber_iff e.p 1 _).1 hx1 j)] at h0
    rwa [← vertex_app_eq_of_hom]
  exact ⟨hx1, hx0, joinData_eq_right_app hleft w hw hw1⟩

private lemma assocInvFun_right_app (e : JoinData X A (join B C)) {n : ℕ} (x : X _⦋n⦌)
    (hx : x ∈ (joinFiber (assocInvFun e).p 1).obj (op ⦋n⦌)) :
    ∃ (hx1 : x ∈ (joinFiber e.p 1).obj (op ⦋n⦌))
      (hx2 : (Subtype.mk x hx1 : (joinFiber e.p 1 : SSet) _⦋n⦌) ∈
        (joinFiber (join.homEquiv e.right).p 1).obj (op ⦋n⦌)),
      (assocInvFun e).right.app (op ⦋n⦌) ⟨x, hx⟩ =
        (join.homEquiv e.right).right.app (op ⦋n⦌) (Subtype.mk (Subtype.mk x hx1) hx2) :=
  ⟨((mem_joinFiber_assocInvFunP_one_iff e x).1 hx).1,
    ((mem_joinFiber_assocInvFunP_one_iff e x).1 hx).2, rfl⟩

private lemma assocInvFunP_assocToFun (d : JoinData X (join A B) C) :
    assocInvFunP (assocToFun d) = d.p := by
  refine hom_delta1_ext fun n x j ↦ ?_
  rw [assocInvFunP_app_apply]
  change (if h : (assocToFunP d).app (op ⦋n⦌) x j = 1 then
      (join.homEquiv (assocToFun d).right).p.app (op ⦋0⦌) ⟨_, _⟩ 0 else 0) = _
  by_cases h1 : (assocToFunP d).app (op ⦋n⦌) x j = 1
  · rw [dite_eq_left h1, assocToFun_right_p]
    exact vertex_app_eq_of_hom d.p x j
  · rw [dite_eq_right h1]
    rw [assocToFunP_app_apply] at h1
    by_cases h0 : d.p.app (op ⦋n⦌) x j = 0
    · exact h0.symm
    · rw [dite_eq_right h0] at h1; exact absurd rfl h1

private lemma assocToFunP_assocInvFun (e : JoinData X A (join B C)) :
    assocToFunP (assocInvFun e) = e.p := by
  refine hom_delta1_ext fun n x j ↦ ?_
  rw [assocToFunP_app_apply]
  change (if h : (assocInvFunP e).app (op ⦋n⦌) x j = 0 then
      (join.homEquiv (assocInvFun e).left).p.app (op ⦋0⦌) ⟨_, _⟩ 0 else 1) = _
  by_cases h0 : (assocInvFunP e).app (op ⦋n⦌) x j = 0
  · rw [dite_eq_left h0, assocInvFun_left_p]
    exact vertex_app_eq_of_hom e.p x j
  · rw [dite_eq_right h0]
    rw [assocInvFunP_app_apply] at h0
    by_cases h1 : e.p.app (op ⦋n⦌) x j = 1
    · exact h1.symm
    · rw [dite_eq_right h1] at h0; exact absurd rfl h0

private lemma assocInvFun_assocToFun (d : JoinData X (join A B) C) :
    assocInvFun (assocToFun d) = d := by
  have hp : assocInvFunP (assocToFun d) = d.p := assocInvFunP_assocToFun d
  refine JoinData.ext hp ?_ ?_
  · rintro ⟨⟨n⟩⟩ x hx hx'
    apply join.objEquiv.injective
    have h1 := join.homEquiv_symm_app (join.homEquiv (assocInvFun (assocToFun d)).left) ⟨x, hx⟩
    rw [Equiv.symm_apply_apply] at h1
    have h2 := join.homEquiv_symm_app (join.homEquiv d.left) ⟨x, hx'⟩
    rw [Equiv.symm_apply_apply] at h2
    rw [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine JoinData.ext ?_ ?_ ?_
    · refine hom_delta1_ext fun k z j ↦ ?_
      rw [JoinData.precomp_p, JoinData.precomp_p, NatTrans.comp_app, ConcreteCategory.comp_apply,
        assocInvFun_left_p]
      change (assocToFunP d).app (op ⦋k⦌) ((yonedaEquiv.symm x).app (op ⦋k⦌) z) j =
        (join.homEquiv d.left).p.app (op ⦋k⦌) ⟨(yonedaEquiv.symm x).app (op ⦋k⦌) z, _⟩ j
      have hz0 : (yonedaEquiv.symm x).app (op ⦋k⦌) z ∈ (joinFiber d.p 0).obj (op ⦋k⦌) :=
        (joinFiber d.p 0).map (stdSimplex.objEquiv z).op hx'
      rw [assocToFunP_app_apply, dite_eq_left ((mem_joinFiber_iff d.p 0 _).1 hz0 j)]
      exact vertex_app_eq_of_hom (join.homEquiv d.left).p ⟨_, hz0⟩ j
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_left_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_left_app rfl z hz'
      rw [hp₁, hp₂]
      obtain ⟨h0, hEq1⟩ := assocInvFun_left_left_app (assocToFun d) _ hz₁
      obtain ⟨h1, h2, hEq2⟩ := assocToFun_left_app d _ h0
      exact hEq1.trans hEq2
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_right_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_right_app rfl z hz'
      rw [hp₁, hp₂]
      obtain ⟨h1, h0, hEq1⟩ := assocInvFun_left_right_app (assocToFun d) _ hz₁
      obtain ⟨ha, hb, hEq2⟩ := assocToFun_right_left_app d (Subtype.mk _ h1) h0
      exact hEq1.trans hEq2
  · rintro ⟨⟨n⟩⟩ x hx hx'
    obtain ⟨h1, h2, hEq1⟩ := assocInvFun_right_app (assocToFun d) x hx
    obtain ⟨h3, hEq2⟩ := assocToFun_right_right_app d (Subtype.mk x h1) h2
    exact hEq1.trans hEq2

private lemma assocToFun_assocInvFun (e : JoinData X A (join B C)) :
    assocToFun (assocInvFun e) = e := by
  have hp : assocToFunP (assocInvFun e) = e.p := assocToFunP_assocInvFun e
  refine JoinData.ext hp ?_ ?_
  · rintro ⟨⟨n⟩⟩ x hx hx'
    obtain ⟨h0, h1, hEq1⟩ := assocToFun_left_app (assocInvFun e) x hx
    obtain ⟨h2, hEq2⟩ := assocInvFun_left_left_app e (Subtype.mk x h0) h1
    exact hEq1.trans hEq2
  · rintro ⟨⟨n⟩⟩ x hx hx'
    apply join.objEquiv.injective
    have h1 := join.homEquiv_symm_app (join.homEquiv (assocToFun (assocInvFun e)).right) ⟨x, hx⟩
    rw [Equiv.symm_apply_apply] at h1
    have h2 := join.homEquiv_symm_app (join.homEquiv e.right) ⟨x, hx'⟩
    rw [Equiv.symm_apply_apply] at h2
    rw [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine JoinData.ext ?_ ?_ ?_
    · refine hom_delta1_ext fun k z j ↦ ?_
      rw [JoinData.precomp_p, JoinData.precomp_p, NatTrans.comp_app, ConcreteCategory.comp_apply,
        assocToFun_right_p]
      change (assocInvFunP e).app (op ⦋k⦌) ((yonedaEquiv.symm x).app (op ⦋k⦌) z) j =
        (join.homEquiv e.right).p.app (op ⦋k⦌) ⟨(yonedaEquiv.symm x).app (op ⦋k⦌) z, _⟩ j
      have hz1 : (yonedaEquiv.symm x).app (op ⦋k⦌) z ∈ (joinFiber e.p 1).obj (op ⦋k⦌) :=
        (joinFiber e.p 1).map (stdSimplex.objEquiv z).op hx'
      rw [assocInvFunP_app_apply, dite_eq_left ((mem_joinFiber_iff e.p 1 _).1 hz1 j)]
      exact vertex_app_eq_of_hom (join.homEquiv e.right).p ⟨_, hz1⟩ j
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_left_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_left_app rfl z hz'
      rw [hp₁, hp₂]
      obtain ⟨h0, h1, hEq1⟩ := assocToFun_right_left_app (assocInvFun e) _ hz₁
      obtain ⟨ha, hb, hEq2⟩ := assocInvFun_left_right_app e (Subtype.mk _ h0) h1
      exact hEq1.trans hEq2
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_right_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_right_app rfl z hz'
      rw [hp₁, hp₂]
      obtain ⟨h1, hEq1⟩ := assocToFun_right_right_app (assocInvFun e) _ hz₁
      obtain ⟨ha, hb, hEq2⟩ := assocInvFun_right_app e _ h1
      exact hEq1.trans hEq2

private lemma assocToFun_precomp (d : JoinData X (join A B) C) (g : Y ⟶ X) :
    assocToFun (d.precomp g) = (assocToFun d).precomp g := by
  have hp : assocToFunP (d.precomp g) = g ≫ assocToFunP d := by
    refine hom_delta1_ext fun n y j ↦ ?_
    rw [assocToFunP_app_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
      assocToFunP_app_apply]
    change (if h : d.p.app (op ⦋n⦌) (g.app (op ⦋n⦌) y) j = 0 then
        (join.homEquiv (d.precomp g).left).p.app (op ⦋0⦌) ⟨_, _⟩ 0 else 1) =
      (if h : d.p.app (op ⦋n⦌) (g.app (op ⦋n⦌) y) j = 0 then
        (join.homEquiv d.left).p.app (op ⦋0⦌) ⟨_, _⟩ 0 else 1)
    by_cases h : d.p.app (op ⦋n⦌) (g.app (op ⦋n⦌) y) j = 0
    · rw [dite_eq_left h, dite_eq_left h]
      have hL : (join.homEquiv (d.precomp g).left).p =
          (joinFiber d.p 0).fromPreimage g ≫ (join.homEquiv d.left).p := by
        change (join.homEquiv ((joinFiber d.p 0).fromPreimage g ≫ d.left)).p = _
        rw [join.homEquiv_comp, JoinData.precomp_p]
      rw [hL]
      change (join.homEquiv d.left).p.app (op ⦋0⦌)
        ⟨g.app (op ⦋0⦌) (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op y), _⟩ 0 = _
      congr 2
      exact Subtype.ext (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op y)
    · rw [dite_eq_right h, dite_eq_right h]
  refine JoinData.ext hp ?_ ?_
  · rintro ⟨⟨n⟩⟩ y hy hy'
    obtain ⟨hy₂, hp₂⟩ := joinData_precomp_left_app rfl y hy'
    rw [hp₂]
    obtain ⟨h0, h1, hEq1⟩ := assocToFun_left_app (d.precomp g) y hy
    obtain ⟨h0', h1', hEq2⟩ := assocToFun_left_app d (g.app (op ⦋n⦌) y) hy₂
    rw [hEq1, hEq2]
    have hL : join.homEquiv (d.precomp g).left =
        (join.homEquiv d.left).precomp ((joinFiber d.p 0).fromPreimage g) :=
      join.homEquiv_comp _ _
    obtain ⟨h1'', hEq3⟩ := joinData_precomp_left_app hL (Subtype.mk y h0) h1
    exact hEq3
  · rintro ⟨⟨n⟩⟩ y hy hy'
    obtain ⟨hy'', hp_r⟩ := joinData_precomp_right_app rfl y hy'
    rw [hp_r]
    apply join.objEquiv.injective
    have h1 := join.homEquiv_symm_app (join.homEquiv (assocToFun (d.precomp g)).right) ⟨y, hy⟩
    rw [Equiv.symm_apply_apply] at h1
    have h2 := join.homEquiv_symm_app (join.homEquiv (assocToFun d).right) ⟨g.app (op ⦋n⦌) y, hy''⟩
    rw [Equiv.symm_apply_apply] at h2
    rw [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine JoinData.ext ?_ ?_ ?_
    · refine hom_delta1_ext fun k z j ↦ ?_
      rw [JoinData.precomp_p, JoinData.precomp_p, NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply, assocToFun_right_p, assocToFun_right_p]
      change d.p.app (op ⦋k⦌) (g.app (op ⦋k⦌) ((yonedaEquiv.symm y).app (op ⦋k⦌) z)) j =
        d.p.app (op ⦋k⦌) ((yonedaEquiv.symm (g.app (op ⦋n⦌) y)).app (op ⦋k⦌) z) j
      have hyz : g.app (op ⦋k⦌) ((yonedaEquiv.symm y).app (op ⦋k⦌) z) =
          (yonedaEquiv.symm (g.app (op ⦋n⦌) y)).app (op ⦋k⦌) z :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (yonedaEquiv_symm_comp y g) (op ⦋k⦌)) z
      rw [hyz]
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_left_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_left_app rfl z hz'
      rw [hp₁, hp₂]
      obtain ⟨h0, h1, hEq1⟩ := assocToFun_right_left_app (d.precomp g) _ hz₁
      obtain ⟨h0', h1', hEq2⟩ := assocToFun_right_left_app d _ hz₂
      rw [hEq1, hEq2]
      have hL : join.homEquiv (d.precomp g).left =
          (join.homEquiv d.left).precomp ((joinFiber d.p 0).fromPreimage g) :=
        join.homEquiv_comp _ _
      obtain ⟨h1'', hEq3⟩ := joinData_precomp_right_app hL (Subtype.mk _ h0) h1
      rw [hEq3]
      have hyz : g.app (op ⦋k⦌) ((yonedaEquiv.symm y).app (op ⦋k⦌) z) =
          (yonedaEquiv.symm (g.app (op ⦋n⦌) y)).app (op ⦋k⦌) z :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (yonedaEquiv_symm_comp y g) (op ⦋k⦌)) z
      congr 1
      exact Subtype.ext (Subtype.ext hyz)
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_right_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_right_app rfl z hz'
      rw [hp₁, hp₂]
      obtain ⟨h1, hEq1⟩ := assocToFun_right_right_app (d.precomp g) _ hz₁
      obtain ⟨h1', hEq2⟩ := assocToFun_right_right_app d _ hz₂
      rw [hEq1, hEq2]
      obtain ⟨h1'', hEq3⟩ := joinData_precomp_right_app rfl _ h1
      rw [hEq3]
      have hyz : g.app (op ⦋k⦌) ((yonedaEquiv.symm y).app (op ⦋k⦌) z) =
          (yonedaEquiv.symm (g.app (op ⦋n⦌) y)).app (op ⦋k⦌) z :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (yonedaEquiv_symm_comp y g) (op ⦋k⦌)) z
      congr 1
      exact Subtype.ext hyz

private lemma assocInvFun_precomp (e : JoinData X A (join B C)) (g : Y ⟶ X) :
    assocInvFun (e.precomp g) = (assocInvFun e).precomp g := by
  have h := congrArg assocInvFun (assocToFun_precomp (assocInvFun e) g)
  rw [assocToFun_assocInvFun, assocInvFun_assocToFun] at h
  exact h.symm

private lemma assocToFun_postcomp (d : JoinData X (join A B) C)
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    assocToFun (d.postcomp (join.map f g) h) = (assocToFun d).postcomp f (join.map g h) := by
  let eIso0 := Subcomplex.eqToIso
    (congrArg (fun q ↦ joinFiber q 0) (JoinData.postcomp_p d (join.map f g) h))
  have hM : join.homEquiv (d.postcomp (join.map f g) h).left =
      ((join.homEquiv d.left).postcomp f g).precomp eIso0.hom := by
    rw [postcomp_left_eq, join.homEquiv_comp, join.homEquiv_comp_map]
  have hp : assocToFunP (d.postcomp (join.map f g) h) = assocToFunP d := by
    refine hom_delta1_ext fun n x j ↦ ?_
    rw [assocToFunP_app_apply, assocToFunP_app_apply]
    have hdp : (d.postcomp (join.map f g) h).p.app (op ⦋n⦌) x j = d.p.app (op ⦋n⦌) x j := by
      rw [JoinData.postcomp_p]
    by_cases h0 : d.p.app (op ⦋n⦌) x j = 0
    · have h0' : (d.postcomp (join.map f g) h).p.app (op ⦋n⦌) x j = 0 := hdp.trans h0
      rw [dite_eq_left h0', dite_eq_left h0, hM, JoinData.precomp_p, NatTrans.comp_app,
        ConcreteCategory.comp_apply, JoinData.postcomp_p]
      rfl
    · have h0' : (d.postcomp (join.map f g) h).p.app (op ⦋n⦌) x j ≠ 0 := by rwa [hdp]
      rw [dite_eq_right h0', dite_eq_right h0]
  refine JoinData.ext (hp.trans (JoinData.postcomp_p (assocToFun d) f (join.map g h)).symm) ?_ ?_
  · rintro ⟨⟨n⟩⟩ x hx hx'
    obtain ⟨hx₂, hp₂⟩ := joinData_postcomp_left_app (assocToFun d) f (join.map g h) x hx'
    rw [hp₂]
    obtain ⟨h0, h1, hEq1⟩ := assocToFun_left_app (d.postcomp (join.map f g) h) x hx
    obtain ⟨h0', h1', hEq2⟩ := assocToFun_left_app d x hx₂
    rw [hEq1, hEq2]
    obtain ⟨h1a, hEq3⟩ := joinData_precomp_left_app hM (Subtype.mk x h0) h1
    obtain ⟨h1b, hEq4⟩ := joinData_postcomp_left_app (join.homEquiv d.left) f g _ h1a
    rw [hEq3, hEq4]; rfl
  · rintro ⟨⟨n⟩⟩ x hx hx'
    obtain ⟨hx'', hp_r⟩ := joinData_postcomp_right_app (assocToFun d) f (join.map g h) x hx'
    rw [hp_r]
    apply join.objEquiv.injective
    have h1 := join.homEquiv_symm_app
      (join.homEquiv (assocToFun (d.postcomp (join.map f g) h)).right) ⟨x, hx⟩
    rw [Equiv.symm_apply_apply] at h1
    have h2 := join.homEquiv_symm_app
      ((join.homEquiv (assocToFun d).right).postcomp g h) ⟨x, hx''⟩
    have hpost : (assocToFun d).right ≫ join.map g h =
        join.homEquiv.symm ((join.homEquiv (assocToFun d).right).postcomp g h) := by
      apply join.homEquiv.injective
      rw [join.homEquiv_comp_map, Equiv.apply_symm_apply]
    have hcomp_app : (join.map g h).app (op ⦋n⦌) ((assocToFun d).right.app (op ⦋n⦌) ⟨x, hx''⟩) =
        ((assocToFun d).right ≫ join.map g h).app (op ⦋n⦌) ⟨x, hx''⟩ := rfl
    rw [h1, hcomp_app, hpost, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine JoinData.ext ?_ ?_ ?_
    · refine hom_delta1_ext fun k z j ↦ ?_
      rw [JoinData.precomp_p, JoinData.precomp_p, JoinData.postcomp_p, NatTrans.comp_app,
        ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
        assocToFun_right_p, assocToFun_right_p, JoinData.postcomp_p]
      rfl
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_left_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_left_app rfl z hz'
      obtain ⟨hz₃, hp₃⟩ := joinData_postcomp_left_app
        (join.homEquiv (assocToFun d).right) g h _ hz₂
      rw [hp₁, hp₂, hp₃]
      obtain ⟨h0, h1, hEq1⟩ := assocToFun_right_left_app (d.postcomp (join.map f g) h) _ hz₁
      obtain ⟨h0', h1', hEq2⟩ := assocToFun_right_left_app d _ hz₃
      rw [hEq1, hEq2]
      obtain ⟨h1a, hEq3⟩ := joinData_precomp_right_app hM (Subtype.mk _ h0) h1
      obtain ⟨h1b, hEq4⟩ := joinData_postcomp_right_app (join.homEquiv d.left) f g _ h1a
      rw [hEq3, hEq4]; rfl
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_right_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_right_app rfl z hz'
      obtain ⟨hz₃, hp₃⟩ := joinData_postcomp_right_app
        (join.homEquiv (assocToFun d).right) g h _ hz₂
      rw [hp₁, hp₂, hp₃]
      obtain ⟨h1, hEq1⟩ := assocToFun_right_right_app (d.postcomp (join.map f g) h) _ hz₁
      obtain ⟨h1', hEq2⟩ := assocToFun_right_right_app d _ hz₃
      obtain ⟨h1b, hEq3⟩ := joinData_postcomp_right_app d (join.map f g) h _ h1
      rw [hEq1, hEq2, hEq3]; rfl

namespace join

/-- The canonical associativity isomorphism `(A ⋆ B) ⋆ C ≅ A ⋆ (B ⋆ C)` of simplicial joins. -/
def assocIso (A B C : SSet.{u}) : join (join A B) C ≅ join A (join B C) where
  hom := homEquiv.symm (assocToFun (univ (join A B) C))
  inv := homEquiv.symm (assocInvFun (univ A (join B C)))
  hom_inv_id := by
    apply homEquiv.injective
    rw [homEquiv_comp, Equiv.apply_symm_apply, ← assocInvFun_precomp,
      ← homEquiv_apply, Equiv.apply_symm_apply, assocInvFun_assocToFun, homEquiv_id]
  inv_hom_id := by
    apply homEquiv.injective
    rw [homEquiv_comp, Equiv.apply_symm_apply, ← assocToFun_precomp,
      ← homEquiv_apply, Equiv.apply_symm_apply, assocToFun_assocInvFun, homEquiv_id]

private lemma homEquiv_comp_assocIso_hom (F : X ⟶ join (join A B) C) :
    homEquiv (F ≫ (assocIso A B C).hom) = assocToFun (homEquiv F) := by
  rw [homEquiv_comp, assocIso, Equiv.apply_symm_apply, ← assocToFun_precomp, homEquiv_apply]

private lemma homEquiv_comp_assocIso_inv (F : X ⟶ join A (join B C)) :
    homEquiv (F ≫ (assocIso A B C).inv) = assocInvFun (homEquiv F) := by
  rw [homEquiv_comp, assocIso, Equiv.apply_symm_apply, ← assocInvFun_precomp, homEquiv_apply]

@[reassoc (attr := simp)]
lemma map_assocIso_hom (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    map (map f g) h ≫ (assocIso A' B' C').hom = (assocIso A B C).hom ≫ map f (map g h) := by
  apply homEquiv.injective
  rw [homEquiv_comp_assocIso_hom, homEquiv_comp_map, ← Category.id_comp (map (map f g) h),
    homEquiv_comp_map, homEquiv_id, assocToFun_postcomp,
    ← Category.id_comp (assocIso A B C).hom, homEquiv_comp_assocIso_hom, homEquiv_id]

@[reassoc (attr := simp)]
lemma map_assocIso_inv (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    map f (map g h) ≫ (assocIso A' B' C').inv = (assocIso A B C).inv ≫ map (map f g) h := by
  rw [Iso.comp_inv_eq, Category.assoc, map_assocIso_hom, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
lemma map_inl_id_assocIso_hom (A B C : SSet.{u}) :
    map (inl A B) (𝟙 C) ≫ (assocIso A B C).hom = map (𝟙 A) (inr B C) := by
  apply homEquiv.injective
  rw [homEquiv_comp_assocIso_hom, ← Category.id_comp (map (𝟙 A) (inr B C)), homEquiv_comp_map,
    homEquiv_id, ← Category.id_comp (map (inl A B) (𝟙 C)), homEquiv_comp_map, homEquiv_id]
  let eIso0 := Subcomplex.eqToIso
    (congrArg (fun q ↦ joinFiber q 0) (JoinData.postcomp_p (univ A C) (inl A B) (𝟙 C)))
  have hL_eq : homEquiv ((univ A C).postcomp (inl A B) (𝟙 C)).left =
      (homEquiv (inl A B)).precomp (eIso0.hom ≫ (univ A C).left) := by
    rw [postcomp_left_eq, ← Category.assoc, homEquiv_comp]
  have hp : assocToFunP ((univ A C).postcomp (inl A B) (𝟙 C)) = (univ A C).p := by
    refine hom_delta1_ext fun n x j ↦ ?_
    rw [assocToFunP_app_apply]
    have hdp : ((univ A C).postcomp (inl A B) (𝟙 C)).p.app (op ⦋n⦌) x j =
        (univ A C).p.app (op ⦋n⦌) x j := by rw [JoinData.postcomp_p]
    by_cases h0 : (univ A C).p.app (op ⦋n⦌) x j = 0
    · have h0' : ((univ A C).postcomp (inl A B) (𝟙 C)).p.app (op ⦋n⦌) x j = 0 := hdp.trans h0
      rw [dite_eq_left h0', hL_eq, JoinData.precomp_p, homEquiv_p, inl_π, comp_const, h0]
      rfl
    · have h0' : ((univ A C).postcomp (inl A B) (𝟙 C)).p.app (op ⦋n⦌) x j ≠ 0 := by rwa [hdp]
      rw [dite_eq_right h0']
      generalize (univ A C).p.app (op ⦋n⦌) x j = v at h0
      fin_cases v
      · exact absurd rfl h0
      · rfl
  refine JoinData.ext (hp.trans (JoinData.postcomp_p (univ A C) (𝟙 A) (inr B C)).symm) ?_ ?_
  · rintro ⟨⟨n⟩⟩ x hx hx'
    obtain ⟨hx₂, hp₂⟩ := joinData_postcomp_left_app (univ A C) (𝟙 A) (inr B C) x hx'
    rw [hp₂]
    obtain ⟨h0, h1, hEq1⟩ := assocToFun_left_app ((univ A C).postcomp (inl A B) (𝟙 C)) x hx
    obtain ⟨h1a, hEq2⟩ := joinData_precomp_left_app hL_eq (Subtype.mk x h0) h1
    rw [hEq1, hEq2, homEquiv_inl_left_app]; rfl
  · rintro ⟨⟨n⟩⟩ x hx hx'
    obtain ⟨hx'', hp_r⟩ := joinData_postcomp_right_app (univ A C) (𝟙 A) (inr B C) x hx'
    rw [hp_r]
    apply objEquiv.injective
    have h1 := homEquiv_symm_app
      (homEquiv (assocToFun ((univ A C).postcomp (inl A B) (𝟙 C))).right) ⟨x, hx⟩
    rw [Equiv.symm_apply_apply] at h1
    have h2 : objEquiv ((inr B C).app (op ⦋n⦌) ((univ A C).right.app (op ⦋n⦌) ⟨x, hx''⟩)) =
        (homEquiv (inr B C)).precomp
          (yonedaEquiv.symm ((univ A C).right.app (op ⦋n⦌) ⟨x, hx''⟩)) := by
      rw [← homEquiv_comp, yonedaEquiv_symm_comp, homEquiv_apply, univ_precomp_yonedaEquiv_symm]
    rw [h1, Equiv.apply_symm_apply, h2]
    refine JoinData.ext ?_ ?_ ?_
    · refine hom_delta1_ext fun k z j ↦ ?_
      rw [JoinData.precomp_p, JoinData.precomp_p, assocToFun_right_p, JoinData.postcomp_p,
        homEquiv_p, inr_π, comp_const, NatTrans.comp_app, ConcreteCategory.comp_apply]
      have hz1 : (yonedaEquiv.symm x).app (op ⦋k⦌) z ∈ (joinFiber (univ A C).p 1).obj (op ⦋k⦌) :=
        (joinFiber (univ A C).p 1).map (stdSimplex.objEquiv z).op hx''
      exact (mem_joinFiber_iff (univ A C).p 1 _).1 hz1 j
    · rintro ⟨⟨k⟩⟩ z hz _
      exfalso
      have hz1 : (yonedaEquiv.symm x).app (op ⦋k⦌) z ∈ (joinFiber (univ A C).p 1).obj (op ⦋k⦌) :=
        (joinFiber (univ A C).p 1).map (stdSimplex.objEquiv z).op hx''
      have h1' := (mem_joinFiber_iff (univ A C).p 1 _).1 hz1 0
      have h0' := (mem_joinFiber_iff _ 0 z).1 hz 0
      rw [JoinData.precomp_p, NatTrans.comp_app, ConcreteCategory.comp_apply,
        assocToFun_right_p, JoinData.postcomp_p] at h0'
      change (univ A C).p.app (op ⦋k⦌) ((yonedaEquiv.symm x).app (op ⦋k⦌) z) 0 = 0 at h0'
      rw [h1'] at h0'
      exact absurd h0' (by decide)
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_right_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_right_app rfl z hz'
      rw [hp₁, hp₂, homEquiv_inr_right_app]
      obtain ⟨h1, hEq1⟩ := assocToFun_right_right_app ((univ A C).postcomp (inl A B) (𝟙 C)) _ hz₁
      obtain ⟨h1b, hEq2⟩ := joinData_postcomp_right_app (univ A C) (inl A B) (𝟙 C) _ h1
      rw [hEq1, hEq2]
      exact NatTrans.naturality_apply (univ A C).right (stdSimplex.objEquiv z).op ⟨x, hx''⟩

@[reassoc (attr := simp)]
lemma map_inr_id_assocIso_hom (A B C : SSet.{u}) :
    map (inr A B) (𝟙 C) ≫ (assocIso A B C).hom = inr A (join B C) := by
  apply homEquiv.injective
  rw [homEquiv_comp_assocIso_hom, ← Category.id_comp (map (inr A B) (𝟙 C)), homEquiv_comp_map,
    homEquiv_id]
  let eIso0 := Subcomplex.eqToIso
    (congrArg (fun q ↦ joinFiber q 0) (JoinData.postcomp_p (univ B C) (inr A B) (𝟙 C)))
  have hL_eq : homEquiv ((univ B C).postcomp (inr A B) (𝟙 C)).left =
      (homEquiv (inr A B)).precomp (eIso0.hom ≫ (univ B C).left) := by
    rw [postcomp_left_eq, ← Category.assoc, homEquiv_comp]
  have hp : assocToFunP ((univ B C).postcomp (inr A B) (𝟙 C)) =
      const (stdSimplex.const 1 1 _) := by
    refine hom_delta1_ext fun n x j ↦ ?_
    rw [assocToFunP_app_apply]
    have hdp : ((univ B C).postcomp (inr A B) (𝟙 C)).p.app (op ⦋n⦌) x j =
        (univ B C).p.app (op ⦋n⦌) x j := by rw [JoinData.postcomp_p]
    by_cases h0 : (univ B C).p.app (op ⦋n⦌) x j = 0
    · have h0' : ((univ B C).postcomp (inr A B) (𝟙 C)).p.app (op ⦋n⦌) x j = 0 := hdp.trans h0
      rw [dite_eq_left h0', hL_eq, JoinData.precomp_p, homEquiv_p, inr_π, comp_const]
      rfl
    · have h0' : ((univ B C).postcomp (inr A B) (𝟙 C)).p.app (op ⦋n⦌) x j ≠ 0 := by rwa [hdp]
      rw [dite_eq_right h0']; rfl
  refine JoinData.ext (by change assocToFunP _ = _; rw [hp, homEquiv_p, inr_π]) ?_ ?_
  · rintro ⟨⟨n⟩⟩ x hx _
    exfalso
    have h0 : (assocToFunP ((univ B C).postcomp (inr A B) (𝟙 C))).app (op ⦋n⦌) x 0 = 0 :=
      (mem_joinFiber_iff _ 0 x).1 hx 0
    rw [hp] at h0
    change (1 : Fin 2) = 0 at h0
    exact absurd h0 (by decide)
  · rintro ⟨⟨n⟩⟩ x hx hx'
    rw [homEquiv_inr_right_app]
    apply objEquiv.injective
    have h1 := homEquiv_symm_app
      (homEquiv (assocToFun ((univ B C).postcomp (inr A B) (𝟙 C))).right) ⟨x, hx⟩
    rw [Equiv.symm_apply_apply] at h1
    rw [h1, Equiv.apply_symm_apply, ← univ_precomp_yonedaEquiv_symm]
    refine JoinData.ext ?_ ?_ ?_
    · refine hom_delta1_ext fun k z j ↦ ?_
      rw [JoinData.precomp_p, JoinData.precomp_p, NatTrans.comp_app, ConcreteCategory.comp_apply,
        assocToFun_right_p, JoinData.postcomp_p]
      rfl
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_left_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_left_app rfl z hz'
      rw [hp₁, hp₂]
      obtain ⟨h0, h1, hEq1⟩ := assocToFun_right_left_app ((univ B C).postcomp (inr A B) (𝟙 C)) _ hz₁
      obtain ⟨h1a, hEq2⟩ := joinData_precomp_right_app hL_eq (Subtype.mk _ h0) h1
      rw [hEq1, hEq2, homEquiv_inr_right_app]; rfl
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_right_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_right_app rfl z hz'
      rw [hp₁, hp₂]
      obtain ⟨h1, hEq1⟩ := assocToFun_right_right_app ((univ B C).postcomp (inr A B) (𝟙 C)) _ hz₁
      obtain ⟨h1b, hEq2⟩ := joinData_postcomp_right_app (univ B C) (inr A B) (𝟙 C) _ h1
      rw [hEq1, hEq2]; rfl

@[reassoc (attr := simp)]
lemma map_id_inl_assocIso_inv (A B C : SSet.{u}) :
    map (𝟙 A) (inl B C) ≫ (assocIso A B C).inv = inl (join A B) C := by
  rw [Iso.comp_inv_eq]
  apply homEquiv.injective
  rw [homEquiv_comp_assocIso_hom, ← Category.id_comp (map (𝟙 A) (inl B C)), homEquiv_comp_map,
    homEquiv_id]
  have hL : (homEquiv (inl (join A B) C)).left =
      (joinFiber (homEquiv (inl (join A B) C)).p 0).ι := by
    ext ⟨⟨k⟩⟩ ⟨y, hy⟩; exact homEquiv_inl_left_app _ _
  have hEq : homEquiv (homEquiv (inl (join A B) C)).left =
      (univ A B).precomp (joinFiber (homEquiv (inl (join A B) C)).p 0).ι := by
    rw [hL]; exact homEquiv_apply _
  have hp : assocToFunP (homEquiv (inl (join A B) C)) = (univ A B).p := by
    refine hom_delta1_ext fun n x j ↦ ?_
    rw [assocToFunP_app_apply]
    have h0 : (homEquiv (inl (join A B) C)).p.app (op ⦋n⦌) x j = 0 := by
      rw [homEquiv_p, inl_π]; rfl
    rw [dite_eq_left h0, hEq]
    exact vertex_app_eq_of_hom (univ A B).p x j
  refine JoinData.ext ((JoinData.postcomp_p (univ A B) (𝟙 A) (inl B C)).trans hp.symm) ?_ ?_
  · rintro ⟨⟨n⟩⟩ x hx hx'
    obtain ⟨hx₂, hp₁⟩ := joinData_postcomp_left_app (univ A B) (𝟙 A) (inl B C) x hx
    rw [hp₁]
    obtain ⟨h0, h1, hEq1⟩ := assocToFun_left_app (homEquiv (inl (join A B) C)) x hx'
    obtain ⟨h1a, hEq2⟩ := joinData_precomp_left_app hEq (Subtype.mk x h0) h1
    rw [hEq1, hEq2]; rfl
  · rintro ⟨⟨n⟩⟩ x hx hx'
    obtain ⟨hx'', hp_r⟩ := joinData_postcomp_right_app (univ A B) (𝟙 A) (inl B C) x hx
    rw [hp_r]
    apply objEquiv.injective
    have h1 := homEquiv_symm_app
      (homEquiv (assocToFun (homEquiv (inl (join A B) C))).right) ⟨x, hx'⟩
    rw [Equiv.symm_apply_apply] at h1
    have h2 : objEquiv ((inl B C).app (op ⦋n⦌) ((univ A B).right.app (op ⦋n⦌) ⟨x, hx''⟩)) =
        (homEquiv (inl B C)).precomp
          (yonedaEquiv.symm ((univ A B).right.app (op ⦋n⦌) ⟨x, hx''⟩)) := by
      rw [← homEquiv_comp, yonedaEquiv_symm_comp, homEquiv_apply, univ_precomp_yonedaEquiv_symm]
    rw [h1, Equiv.apply_symm_apply, h2]
    refine JoinData.ext ?_ ?_ ?_
    · refine hom_delta1_ext fun k z j ↦ ?_
      rw [JoinData.precomp_p, JoinData.precomp_p, assocToFun_right_p, homEquiv_p, inl_π, comp_const,
        NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
        ConcreteCategory.comp_apply, homEquiv_p, inl_π]
      rfl
    · rintro ⟨⟨k⟩⟩ z hz hz'
      obtain ⟨hz₁, hp₁⟩ := joinData_precomp_left_app rfl z hz
      obtain ⟨hz₂, hp₂⟩ := joinData_precomp_left_app rfl z hz'
      rw [hp₁, hp₂, homEquiv_inl_left_app]
      obtain ⟨h0, h1, hEq1⟩ := assocToFun_right_left_app (homEquiv (inl (join A B) C)) _ hz₂
      obtain ⟨h1a, hEq2⟩ := joinData_precomp_right_app hEq (Subtype.mk _ h0) h1
      rw [hEq1, hEq2]
      exact (NatTrans.naturality_apply (univ A B).right (stdSimplex.objEquiv z).op ⟨x, hx''⟩).symm
    · rintro ⟨⟨k⟩⟩ z hz _
      exfalso
      have h1' := (mem_joinFiber_iff _ 1 z).1 hz 0
      rw [JoinData.precomp_p, homEquiv_p, inl_π, comp_const] at h1'
      change (0 : Fin 2) = 1 at h1'
      exact absurd h1' (by decide)

@[reassoc (attr := simp)]
lemma map_id_inr_assocIso_inv (A B C : SSet.{u}) :
    map (𝟙 A) (inr B C) ≫ (assocIso A B C).inv = map (inl A B) (𝟙 C) := by
  rw [Iso.comp_inv_eq, map_inl_id_assocIso_hom]

@[reassoc (attr := simp)]
lemma inl_inl_assocIso_hom (A B C : SSet.{u}) :
    inl A B ≫ inl (join A B) C ≫ (assocIso A B C).hom = inl A (join B C) := by
  calc inl A B ≫ inl (join A B) C ≫ (assocIso A B C).hom
      = (inl A B ≫ inl (join A B) C) ≫ (assocIso A B C).hom := (Category.assoc _ _ _).symm
    _ = (inl A C ≫ map (inl A B) (𝟙 C)) ≫ (assocIso A B C).hom := by
        rw [inl_map (inl A B) (𝟙 C)]
    _ = inl A C ≫ map (inl A B) (𝟙 C) ≫ (assocIso A B C).hom := Category.assoc _ _ _
    _ = inl A (join B C) := by rw [map_inl_id_assocIso_hom, inl_map, Category.id_comp]

@[reassoc (attr := simp)]
lemma inr_assocIso_hom (A B C : SSet.{u}) :
    inr (join A B) C ≫ (assocIso A B C).hom = inr B C ≫ inr A (join B C) := by
  calc inr (join A B) C ≫ (assocIso A B C).hom
      = inr B C ≫ map (inr A B) (𝟙 C) ≫ (assocIso A B C).hom := by
        rw [inr_map_assoc, Category.id_comp]
    _ = inr B C ≫ inr A (join B C) := by rw [map_inr_id_assocIso_hom]

@[reassoc (attr := simp)]
lemma inr_inl_assocIso_hom (A B C : SSet.{u}) :
    inr A B ≫ inl (join A B) C ≫ (assocIso A B C).hom = inl B C ≫ inr A (join B C) := by
  calc inr A B ≫ inl (join A B) C ≫ (assocIso A B C).hom
      = inl B C ≫ map (inr A B) (𝟙 C) ≫ (assocIso A B C).hom := by
        rw [inl_map_assoc]
    _ = inl B C ≫ inr A (join B C) := by rw [map_inr_id_assocIso_hom]

end join

end JoinAssoc

/-! ### 2. Coslice–slice interchange and the double-slice Kan fibration -/

section CosliceSlice

variable {K L D : SSet.{u}}

private noncomputable def cosliceSliceHom {p : K ⟶ D} {q : L ⟶ D} (τ : join K L ⟶ D)
    (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q) :
    coslice (slice.homEquiv.symm ⟨τ, hr⟩ : K ⟶ slice q) ⟶
      slice (coslice.homEquiv.symm ⟨τ, hl⟩ : L ⟶ coslice p) :=
  let bL : K ⟶ slice q := slice.homEquiv.symm ⟨τ, hr⟩
  let bR : L ⟶ coslice p := coslice.homEquiv.symm ⟨τ, hl⟩
  let σ : join K (join (coslice bL) L) ⟶ D :=
    (join.assocIso K (coslice bL) L).inv ≫ (slice.homEquiv (coslice.homEquiv (𝟙 (coslice bL))).1).1
  have hτL : join.map (join.inl K (coslice bL)) (𝟙 L) ≫
      (slice.homEquiv (coslice.homEquiv (𝟙 (coslice bL))).1).1 = τ := by
    have h1 := (coslice.homEquiv (𝟙 (coslice bL))).2
    have h2 := congrArg (fun F ↦ (slice.homEquiv F).1) h1
    rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h2
    exact h2
  have hσ_inl : join.inl K (join (coslice bL) L) ≫ σ = p := by
    dsimp [σ]
    rw [← join.inl_inl_assocIso_hom_assoc K (coslice bL) L, Iso.hom_inv_id_assoc,
      ← join.inl_map_assoc (join.inl K (coslice bL)) (𝟙 L), hτL, hl]
  have hσ_inr : join.inr (coslice bL) L ≫ coslice.homEquiv.symm ⟨σ, hσ_inl⟩ = bR := by
    apply coslice.hom_ext
    rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp [σ]
    rw [join.map_id_inr_assocIso_inv_assoc, hτL]
  slice.homEquiv.symm ⟨coslice.homEquiv.symm ⟨σ, hσ_inl⟩, hσ_inr⟩

private lemma cosliceSliceHom_coe {p : K ⟶ D} {q : L ⟶ D} (τ : join K L ⟶ D)
    (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q) :
    (coslice.homEquiv (slice.homEquiv (cosliceSliceHom τ hl hr)).1).1 =
      (join.assocIso K (coslice (slice.homEquiv.symm ⟨τ, hr⟩)) L).inv ≫
        (slice.homEquiv (coslice.homEquiv (𝟙 (coslice (slice.homEquiv.symm ⟨τ, hr⟩)))).1).1 := by
  dsimp [cosliceSliceHom]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private noncomputable def cosliceSliceInv {p : K ⟶ D} {q : L ⟶ D} (τ : join K L ⟶ D)
    (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q) :
    slice (coslice.homEquiv.symm ⟨τ, hl⟩ : L ⟶ coslice p) ⟶
      coslice (slice.homEquiv.symm ⟨τ, hr⟩ : K ⟶ slice q) :=
  let bL : K ⟶ slice q := slice.homEquiv.symm ⟨τ, hr⟩
  let bR : L ⟶ coslice p := coslice.homEquiv.symm ⟨τ, hl⟩
  let σ' : join (join K (slice bR)) L ⟶ D :=
    (join.assocIso K (slice bR) L).hom ≫ (coslice.homEquiv (slice.homEquiv (𝟙 (slice bR))).1).1
  have hτR : join.map (𝟙 K) (join.inr (slice bR) L) ≫
      (coslice.homEquiv (slice.homEquiv (𝟙 (slice bR))).1).1 = τ := by
    have h1 := (slice.homEquiv (𝟙 (slice bR))).2
    have h2 := congrArg (fun F ↦ (coslice.homEquiv F).1) h1
    rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h2
    exact h2
  have hσ'_inr : join.inr (join K (slice bR)) L ≫ σ' = q := by
    dsimp [σ']
    rw [join.inr_assocIso_hom_assoc, ← join.inr_map_assoc (𝟙 K) (join.inr (slice bR) L), hτR, hr]
  have hσ'_inl : join.inl K (slice bR) ≫ slice.homEquiv.symm ⟨σ', hσ'_inr⟩ = bL := by
    apply slice.hom_ext
    rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp [σ']
    rw [join.map_inl_id_assocIso_hom_assoc, hτR]
  coslice.homEquiv.symm ⟨slice.homEquiv.symm ⟨σ', hσ'_inr⟩, hσ'_inl⟩

private lemma cosliceSliceInv_coe {p : K ⟶ D} {q : L ⟶ D} (τ : join K L ⟶ D)
    (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q) :
    (slice.homEquiv (coslice.homEquiv (cosliceSliceInv τ hl hr)).1).1 =
      (join.assocIso K (slice (coslice.homEquiv.symm ⟨τ, hl⟩)) L).hom ≫
        (coslice.homEquiv (slice.homEquiv (𝟙 (slice (coslice.homEquiv.symm ⟨τ, hl⟩)))).1).1 := by
  dsimp [cosliceSliceInv]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- For maps `p : K ⟶ D`, `q : L ⟶ D`, and a join `τ : K ⋆ L ⟶ D` extending `p` and `q`,
the coslice of `D_{/q}` under `b_L : K ⟶ D_{/q}` is canonically isomorphic to the slice of `D_{p/}`
over `b_R : L ⟶ D_{p/}`. -/
noncomputable def cosliceSliceIso {p : K ⟶ D} {q : L ⟶ D} (τ : join K L ⟶ D)
    (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q) :
    coslice (slice.homEquiv.symm ⟨τ, hr⟩ : K ⟶ slice q) ≅
      slice (coslice.homEquiv.symm ⟨τ, hl⟩ : L ⟶ coslice p) where
  hom := cosliceSliceHom τ hl hr
  inv := cosliceSliceInv τ hl hr
  hom_inv_id := by
    apply coslice.hom_ext
    apply slice.hom_ext
    rw [coslice.homEquiv_comp_coe, slice.homEquiv_comp_coe, cosliceSliceInv_coe,
      join.map_assocIso_hom_assoc]
    have hs := slice.homEquiv_comp_coe (cosliceSliceHom τ hl hr) (𝟙 _)
    rw [Category.comp_id] at hs
    have hc := congrArg (fun F ↦ (coslice.homEquiv F).1) hs.symm
    rw [coslice.homEquiv_comp_coe, cosliceSliceHom_coe] at hc
    rw [hc, Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply slice.hom_ext
    apply coslice.hom_ext
    rw [slice.homEquiv_comp_coe, coslice.homEquiv_comp_coe, cosliceSliceHom_coe,
      join.map_assocIso_inv_assoc]
    have hc := coslice.homEquiv_comp_coe (cosliceSliceInv τ hl hr) (𝟙 _)
    rw [Category.comp_id] at hc
    have hs := congrArg (fun F ↦ (slice.homEquiv F).1) hc.symm
    rw [slice.homEquiv_comp_coe, cosliceSliceInv_coe] at hs
    rw [hs, Iso.inv_hom_id_assoc]

@[reassoc]
lemma cosliceSliceIso_hom_π {p : K ⟶ D} {q : L ⟶ D} (τ : join K L ⟶ D)
    (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q) :
    (cosliceSliceIso τ hl hr).hom ≫ slice.π (coslice.homEquiv.symm ⟨τ, hl⟩) =
      coslice.map (𝟙 K) (slice.π q)
        (by rw [Category.id_comp, slice.comp_π, Equiv.apply_symm_apply, hl]) := by
  apply coslice.hom_ext
  have h1 : (coslice.homEquiv ((cosliceSliceIso τ hl hr).hom ≫
      slice.π (coslice.homEquiv.symm ⟨τ, hl⟩))).1 =
      join.map (𝟙 K) (join.inl (coslice (slice.homEquiv.symm ⟨τ, hr⟩)) L) ≫
        (join.assocIso K _ L).inv ≫ (slice.homEquiv (coslice.homEquiv (𝟙 _)).1).1 := by
    rw [slice.comp_π, coslice.homEquiv_comp_coe]
    exact congrArg (join.map (𝟙 K) (join.inl _ L) ≫ ·) (cosliceSliceHom_coe τ hl hr)
  rw [h1, join.map_id_inl_assocIso_inv_assoc, ← slice.comp_π]
  have h2 := coslice.homEquiv_comp_map_coe
    (p := (slice.homEquiv.symm ⟨τ, hr⟩ : K ⟶ slice q)) (q := p) (𝟙 _) (𝟙 K) (slice.π q)
    (by rw [Category.id_comp, slice.comp_π, Equiv.apply_symm_apply, hl])
  rw [join.map_id] at h2
  exact ((Category.id_comp _).symm.trans h2.symm)

@[reassoc (attr := simp)]
lemma cosliceSliceIso_hom_map_π {p : K ⟶ D} {q : L ⟶ D} (τ : join K L ⟶ D)
    (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q) :
    (cosliceSliceIso τ hl hr).hom ≫
        slice.map (𝟙 L) (coslice.π p)
          (by rw [Category.id_comp, coslice.comp_π, Equiv.apply_symm_apply, hr]) =
      coslice.π (slice.homEquiv.symm ⟨τ, hr⟩) := by
  let r : K ⟶ slice q := slice.homEquiv.symm ⟨τ, hr⟩
  apply slice.hom_ext
  rw [slice.homEquiv_comp_map_coe, join.map_id, Category.id_comp, coslice.comp_π,
    show (cosliceSliceIso τ hl hr).hom = cosliceSliceHom τ hl hr from rfl,
    cosliceSliceHom_coe, ← join.map_inr_id_assocIso_hom_assoc, Iso.hom_inv_id_assoc]
  have h := slice.homEquiv_comp_coe (join.inr K (coslice r)) (coslice.homEquiv (𝟙 (coslice r))).1
  rw [← coslice.comp_π, Category.id_comp] at h
  exact h.symm

/-- A morphism that is both a left fibration and a right fibration is a Kan fibration. -/
theorem fibration_of_leftFibration_rightFibration {X Y : SSet.{u}} (f : X ⟶ Y)
    [LeftFibration f] [RightFibration f] : Fibration f := by
  rw [modelCategoryQuillen.fibration_iff]
  intro A B g hg
  simp only [modelCategoryQuillen.J, iSup_iff] at hg
  obtain ⟨n, ⟨i⟩⟩ := hg
  by_cases hi : i < Fin.last (n + 1)
  · exact (leftFibration_iff_hasLiftingProperty f).1 ‹_› i hi
  · have hpos : 0 < i := by
      have hlast : i = Fin.last (n + 1) := le_antisymm (Fin.le_last i) (not_lt.1 hi)
      rw [hlast, Fin.lt_def, Fin.val_zero, Fin.val_last]
      exact Nat.succ_pos n
    exact (rightFibration_iff_hasLiftingProperty f).1 ‹_› i hpos

private lemma leftFibration_pullback_lift_of_eq {D : SSet.{u}} [Quasicategory D] (y : D _⦋0⦌)
    (b₀ : (slice (const y : Δ[0] ⟶ D)) _⦋0⦌)
    (q : Δ[0] ⟶ D) (hq : (const b₀ : Δ[0] ⟶ slice (const y)) ≫ slice.π (const y) = q)
    (hc : coslice.π (const b₀ : Δ[0] ⟶ slice (const y)) ≫ slice.π (const y) =
      coslice.map (𝟙 Δ[0]) (slice.π (const y)) (by rw [Category.id_comp, hq]) ≫ coslice.π q) :
    LeftFibration (Limits.pullback.lift
      (coslice.π (const b₀ : Δ[0] ⟶ slice (const y)))
      (coslice.map (𝟙 Δ[0]) (slice.π (const y)) (by rw [Category.id_comp, hq])) hc) := by
  subst hq
  exact coslice.leftFibration_pullbackLift_π (slice.π (const y)) (const b₀)

private lemma rightFibration_pullback_lift_of_eq {D : SSet.{u}} [Quasicategory D] (x : D _⦋0⦌)
    (b₀' : Δ[0] ⟶ coslice (const x : Δ[0] ⟶ D))
    (q : Δ[0] ⟶ D) (hq : b₀' ≫ coslice.π (const x) = q)
    (hc : slice.π b₀' ≫ coslice.π (const x) =
      slice.map (𝟙 Δ[0]) (coslice.π (const x)) (by rw [Category.id_comp, hq]) ≫ slice.π q) :
    RightFibration (Limits.pullback.lift (slice.π b₀')
      (slice.map (𝟙 Δ[0]) (coslice.π (const x)) (by rw [Category.id_comp, hq])) hc) := by
  subst hq
  exact slice.rightFibration_pullbackLift_π (coslice.π (const x)) b₀'

private lemma eqToIso_cosliceSliceIso_π {p : K ⟶ D} {q : L ⟶ D} (τ : join K L ⟶ D)
    (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q)
    (r : K ⟶ slice q) (hr' : slice.homEquiv.symm ⟨τ, hr⟩ = r)
    (h1 : 𝟙 K ≫ r ≫ slice.π q = p) :
    ((eqToIso (congrArg coslice hr')).symm ≪≫ cosliceSliceIso τ hl hr).hom ≫
        slice.π (coslice.homEquiv.symm ⟨τ, hl⟩) =
      coslice.map (𝟙 K) (slice.π q) h1 := by
  subst hr'
  dsimp
  rw [Category.id_comp]
  exact cosliceSliceIso_hom_π τ hl hr

private lemma eqToIso_cosliceSliceIso_map_π {p : K ⟶ D} {q : L ⟶ D} (τ : join K L ⟶ D)
    (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q)
    (r : K ⟶ slice q) (hr' : slice.homEquiv.symm ⟨τ, hr⟩ = r)
    (h2 : 𝟙 L ≫ coslice.homEquiv.symm ⟨τ, hl⟩ ≫ coslice.π p = q) :
    ((eqToIso (congrArg coslice hr')).symm ≪≫ cosliceSliceIso τ hl hr).hom ≫
        slice.map (𝟙 L) (coslice.π p) h2 =
      coslice.π r := by
  subst hr'
  dsimp
  rw [Category.id_comp]
  exact cosliceSliceIso_hom_map_π τ hl hr

/-- For a quasicategory `D`, a vertex `y : D _⦋0⦌`, and a vertex `b₀ : (slice (const y)) _⦋0⦌`
projecting to `x := (slice.π (const y)).app (op ⦋0⦌) b₀`, the canonical comparison map
`(D_{/y})_{b₀/} ⟶ D_{/y} ×_D D_{x/}` is a Kan fibration. -/
theorem fibration_coslice_slice_pullback {D : SSet.{u}} [Quasicategory D] (y : D _⦋0⦌)
    (b₀ : (slice (const y : Δ[0] ⟶ D)) _⦋0⦌)
    (hcomm : coslice.π (const b₀ : Δ[0] ⟶ slice (const y)) ≫ slice.π (const y) =
      coslice.map (𝟙 Δ[0]) (slice.π (const y))
        (by rw [Category.id_comp, const_comp]) ≫
        coslice.π (const ((slice.π (const y)).app (op ⦋0⦌) b₀) : Δ[0] ⟶ D) :=
      by rw [coslice.map_π]) :
    Fibration (Limits.pullback.lift
      (coslice.π (const b₀ : Δ[0] ⟶ slice (const y)))
      (coslice.map (𝟙 Δ[0]) (slice.π (const y)) (by rw [Category.id_comp, const_comp]))
      hcomm) := by
  let x : D _⦋0⦌ := (slice.π (const y : Δ[0] ⟶ D)).app (op ⦋0⦌) b₀
  let ψ := Limits.pullback.lift
    (coslice.π (const b₀ : Δ[0] ⟶ slice (const y)))
    (coslice.map (𝟙 Δ[0]) (slice.π (const y)) (by rw [Category.id_comp, const_comp]))
    hcomm
  have hL : LeftFibration ψ :=
    leftFibration_pullback_lift_of_eq y b₀ (const x) (const_comp _ _) hcomm
  let τ : join Δ[0] Δ[0] ⟶ D := (slice.homEquiv (const b₀ : Δ[0] ⟶ slice (const y))).1
  have hr : join.inr Δ[0] Δ[0] ≫ τ = const y := (slice.homEquiv _).2
  have hl : join.inl Δ[0] Δ[0] ≫ τ = const x := by
    rw [← slice.comp_π, const_comp]
  have hb₀ : slice.homEquiv.symm ⟨τ, hr⟩ = (const b₀ : Δ[0] ⟶ slice (const y)) :=
    Equiv.symm_apply_apply slice.homEquiv _
  let b₀' : Δ[0] ⟶ coslice (const x : Δ[0] ⟶ D) := coslice.homEquiv.symm ⟨τ, hl⟩
  have hby : b₀' ≫ coslice.π (const x) = const y := by
    dsimp [b₀']; rw [coslice.comp_π, Equiv.apply_symm_apply, hr]
  let eDom : coslice (const b₀ : Δ[0] ⟶ slice (const y)) ≅ slice b₀' :=
    (eqToIso (congrArg coslice hb₀)).symm ≪≫ cosliceSliceIso τ hl hr
  let ψ' := Limits.pullback.lift
    (slice.π b₀')
    (slice.map (𝟙 Δ[0]) (coslice.π (const x)) (by rw [Category.id_comp, hby]))
    (by rw [slice.map_π])
  have hR' : RightFibration ψ' :=
    rightFibration_pullback_lift_of_eq x b₀' (const y) hby (by rw [slice.map_π])
  have hfac : ψ ≫ (Limits.pullbackSymmetry (slice.π (const y)) (coslice.π (const x))).hom =
      eDom.hom ≫ ψ' := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullbackSymmetry_hom_comp_fst]
      dsimp only [ψ, ψ']
      rw [Limits.pullback.lift_snd, Limits.pullback.lift_fst]
      exact (eqToIso_cosliceSliceIso_π τ hl hr (const b₀) hb₀ _).symm
    · rw [Category.assoc, Category.assoc, Limits.pullbackSymmetry_hom_comp_snd]
      dsimp only [ψ, ψ']
      rw [Limits.pullback.lift_fst, Limits.pullback.lift_snd]
      exact (eqToIso_cosliceSliceIso_map_π τ hl hr (const b₀) hb₀ _).symm
  have hR : RightFibration ψ := by
    rw [show ψ = eDom.hom ≫ ψ' ≫
        (Limits.pullbackSymmetry (slice.π (const y)) (coslice.π (const x))).inv by
      rw [← Category.assoc, ← hfac, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
    infer_instance
  exact fibration_of_leftFibration_rightFibration ψ

end CosliceSlice

end SSet
