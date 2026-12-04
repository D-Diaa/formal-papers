module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic

/-!
# Associativity of the Simplicial Join

This module constructs the canonical associativity isomorphism
`SSet.joinAssocIso A B C : (A ⋆ B) ⋆ C ≅ A ⋆ (B ⋆ C)` for simplicial sets and establishes its
compatibility with `join.inl`, `join.inr`, and right functoriality `join.map (𝟙 _) f`.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

section JoinAssoc

private lemma join_π_vertex {X Y : SSet.{u}} {n : ℕ} (s : (join X Y) _⦋n⦌) (j : Fin (n + 1)) :
    ((join.π X Y).app (op ⦋n⦌) s) j =
      ((join.π X Y).app (op ⦋0⦌) ((join X Y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 := by
  have h := NatTrans.naturality_apply (join.π X Y) (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s
  exact (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) h).symm

private lemma mem_joinFiber_univ_zero_of_π {X Y : SSet.{u}} {n : ℕ}
    {s : (join X Y) _⦋n⦌} (h : ∀ j : Fin (n + 1), ((join.π X Y).app (op ⦋n⦌) s) j = 0) :
    s ∈ (joinFiber (join.univ X Y).p 0).obj (op ⦋n⦌) := by
  rw [join.univ_p, mem_joinFiber_iff]; exact h

private lemma mem_joinFiber_univ_one_of_π {X Y : SSet.{u}} {n : ℕ}
    {s : (join X Y) _⦋n⦌} (h : ∀ j : Fin (n + 1), ((join.π X Y).app (op ⦋n⦌) s) j = 1) :
    s ∈ (joinFiber (join.univ X Y).p 1).obj (op ⦋n⦌) := by
  rw [join.univ_p, mem_joinFiber_iff]; exact h

private lemma mem_joinFiber_univ_zero_obj₀ {X Y : SSet.{u}} {v : (join X Y) _⦋0⦌}
    (h : ((join.π X Y).app (op ⦋0⦌) v) 0 = 0) :
    v ∈ (joinFiber (join.univ X Y).p 0).obj (op ⦋0⦌) :=
  mem_joinFiber_univ_zero_of_π fun j ↦ by rw [Fin.eq_zero j]; exact h

private lemma mem_joinFiber_univ_one_obj₀ {X Y : SSet.{u}} {v : (join X Y) _⦋0⦌}
    (h : ((join.π X Y).app (op ⦋0⦌) v) 0 = 1) :
    v ∈ (joinFiber (join.univ X Y).p 1).obj (op ⦋0⦌) :=
  mem_joinFiber_univ_one_of_π fun j ↦ by rw [Fin.eq_zero j]; exact h

private lemma π_eq_zero_of_mem_univ_zero {X Y : SSet.{u}} {n : ℕ} {s : (join X Y) _⦋n⦌}
    (hs : s ∈ (joinFiber (join.univ X Y).p 0).obj (op ⦋n⦌)) (j : Fin (n + 1)) :
    ((join.π X Y).app (op ⦋n⦌) s) j = 0 := by
  rw [join.univ_p, mem_joinFiber_iff] at hs
  exact hs j

private lemma π_eq_one_of_mem_univ_one {X Y : SSet.{u}} {n : ℕ} {s : (join X Y) _⦋n⦌}
    (hs : s ∈ (joinFiber (join.univ X Y).p 1).obj (op ⦋n⦌)) (j : Fin (n + 1)) :
    ((join.π X Y).app (op ⦋n⦌) s) j = 1 := by
  rw [join.univ_p, mem_joinFiber_iff] at hs
  exact hs j

private def joinAssocLeftPVal {A B C : SSet.{u}} {n : ℕ}
    (s : (join (join A B) C) _⦋n⦌) (j : Fin (n + 1)) : Fin 2 :=
  let v := (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s
  if h : ((join.π (join A B) C).app (op ⦋0⦌) v) 0 = 0 then
    ((join.π A B).app (op ⦋0⦌)
      ((join.univ (join A B) C).left.app (op ⦋0⦌) ⟨v, mem_joinFiber_univ_zero_obj₀ h⟩)) 0
  else 1

private lemma joinAssocLeftPVal_mono {A B C : SSet.{u}} {n : ℕ}
    (s : (join (join A B) C) _⦋n⦌) {a b : Fin (n + 1)} (hab : a ≤ b) :
    joinAssocLeftPVal s a ≤ joinAssocLeftPVal s b := by
  dsimp only [joinAssocLeftPVal]
  split_ifs with ha hb hb
  · let eφ : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
      stdSimplex.objEquiv (stdSimplex.edge.{u} n a b hab)
    let e := (join (join A B) C).map eφ.op s
    have he0 : e ∈ (joinFiber (join.univ (join A B) C).p 0).obj (op ⦋1⦌) := by
      refine mem_joinFiber_univ_zero_of_π fun t ↦ ?_
      rw [join_π_vertex e t]
      have hcomp : eφ.op ≫ (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op =
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ (eφ.toOrderHom t)).op :=
        congrArg Quiver.Hom.op (by ext x : 3; rfl)
      have hmap : (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op e =
          (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (eφ.toOrderHom t)).op s := by
        dsimp only [e]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hcomp]
      rw [hmap]
      fin_cases t
      · exact ha
      · exact hb
    let t := (join.univ (join A B) C).left.app (op ⦋1⦌) ⟨e, he0⟩
    have hface : ∀ (k : Fin 2) (hk : ((join.π (join A B) C).app (op ⦋0⦌)
        ((join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (eφ.toOrderHom k)).op s)) 0 = 0),
        ((join.π A B).app (op ⦋1⦌) t) k =
          ((join.π A B).app (op ⦋0⦌) ((join.univ (join A B) C).left.app (op ⦋0⦌)
            ⟨_, mem_joinFiber_univ_zero_obj₀ hk⟩)) 0 := by
      intro k hk
      rw [join_π_vertex t k]
      have hnat := NatTrans.naturality_apply (join.univ (join A B) C).left
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op ⟨e, he0⟩
      have hsub : ((joinFiber (join.univ (join A B) C).p 0 : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op ⟨e, he0⟩) =
          ⟨_, mem_joinFiber_univ_zero_obj₀ hk⟩ := by
        apply Subtype.ext
        change (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
            ((join (join A B) C).map eφ.op s) = _
        have hcomp : eφ.op ≫ (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op =
            (SimplexCategory.const ⦋0⦌ ⦋n⦌ (eφ.toOrderHom k)).op :=
          congrArg Quiver.Hom.op (by ext x : 3; rfl)
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hcomp]
      exact congrArg (fun z : (join A B) _⦋0⦌ ↦ ((join.π A B).app (op ⦋0⦌) z) 0)
        (hnat.symm.trans (congrArg _ hsub))
    have hf0 : ((join.π A B).app (op ⦋1⦌) t) 0 =
        ((join.π A B).app (op ⦋0⦌) ((join.univ (join A B) C).left.app (op ⦋0⦌)
          ⟨_, mem_joinFiber_univ_zero_obj₀ ha⟩)) 0 := hface 0 ha
    have hf1 : ((join.π A B).app (op ⦋1⦌) t) 1 =
        ((join.π A B).app (op ⦋0⦌) ((join.univ (join A B) C).left.app (op ⦋0⦌)
          ⟨_, mem_joinFiber_univ_zero_obj₀ hb⟩)) 0 := hface 1 hb
    rw [← hf0, ← hf1]
    exact (stdSimplex.asOrderHom ((join.π A B).app (op ⦋1⦌) t)).monotone (Fin.zero_le 1)
  · exact Fin.le_last _
  · exfalso
    have hle : ((join.π (join A B) C).app (op ⦋n⦌) s) a ≤
        ((join.π (join A B) C).app (op ⦋n⦌) s) b :=
      (stdSimplex.asOrderHom ((join.π (join A B) C).app (op ⦋n⦌) s)).monotone hab
    rw [join_π_vertex s a, join_π_vertex s b, hb] at hle
    exact ha (le_antisymm hle (Fin.zero_le _))
  · exact le_rfl

private def joinAssocLeftP (A B C : SSet.{u}) : join (join A B) C ⟶ Δ[1] where
  app := fun ⟨⟨n⟩⟩ ↦ ↾fun s ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨joinAssocLeftPVal s, fun _ _ h ↦ joinAssocLeftPVal_mono s h⟩)
  naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ φ ↦ by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ stdSimplex.ext _ _ fun j ↦ ?_
    change joinAssocLeftPVal ((join (join A B) C).map φ s) j =
      joinAssocLeftPVal s (φ.unop.toOrderHom j)
    have hmap : (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op
        ((join (join A B) C).map φ s) =
        (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (φ.unop.toOrderHom j)).op s := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      have hφ : φ ≫ (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op =
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ (φ.unop.toOrderHom j)).op := by
        rw [← φ.op_unop, ← op_comp]
        exact congrArg Quiver.Hom.op (by ext x : 3; rfl)
      rw [hφ]
    dsimp only [joinAssocLeftPVal]
    simp only [hmap]

private lemma joinAssocLeftP_app_apply {A B C : SSet.{u}} {n : ℕ}
    (s : (join (join A B) C) _⦋n⦌) (j : Fin (n + 1)) :
    ((joinAssocLeftP A B C).app (op ⦋n⦌) s) j = joinAssocLeftPVal s j := rfl

private lemma mem_joinFiber_univ_zero_of_leftP_zero {A B C : SSet.{u}} {n : ℕ}
    {s : (join (join A B) C) _⦋n⦌}
    (hs : s ∈ (joinFiber (joinAssocLeftP A B C) 0).obj (op ⦋n⦌)) :
    s ∈ (joinFiber (join.univ (join A B) C).p 0).obj (op ⦋n⦌) := by
  refine mem_joinFiber_univ_zero_of_π fun j ↦ ?_
  have hj := (mem_joinFiber_iff (joinAssocLeftP A B C) 0 s).1 hs j
  rw [joinAssocLeftP_app_apply] at hj
  dsimp only [joinAssocLeftPVal] at hj
  rw [join_π_vertex s j]
  by_contra hne
  simp only [hne, ↓reduceDIte] at hj
  exact absurd hj (by decide)

private lemma univ_left_mem_joinFiber_zero_of_leftP_zero {A B C : SSet.{u}} {n : ℕ}
    {s : (join (join A B) C) _⦋n⦌}
    (hs : s ∈ (joinFiber (joinAssocLeftP A B C) 0).obj (op ⦋n⦌)) :
    (join.univ (join A B) C).left.app (op ⦋n⦌) ⟨s, mem_joinFiber_univ_zero_of_leftP_zero hs⟩ ∈
      (joinFiber (join.univ A B).p 0).obj (op ⦋n⦌) := by
  refine mem_joinFiber_univ_zero_of_π fun j ↦ ?_
  have hj := (mem_joinFiber_iff (joinAssocLeftP A B C) 0 s).1 hs j
  rw [joinAssocLeftP_app_apply] at hj
  have hπ0 : ((join.π (join A B) C).app (op ⦋0⦌)
      ((join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 = 0 := by
    rw [← join_π_vertex s j]
    exact π_eq_zero_of_mem_univ_zero (mem_joinFiber_univ_zero_of_leftP_zero hs) j
  dsimp only [joinAssocLeftPVal] at hj
  simp only [hπ0, ↓reduceDIte] at hj
  rw [join_π_vertex _ j]
  have hnat := NatTrans.naturality_apply (join.univ (join A B) C).left
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op ⟨s, mem_joinFiber_univ_zero_of_leftP_zero hs⟩
  exact (congrArg (fun z : (join A B) _⦋0⦌ ↦ ((join.π A B).app (op ⦋0⦌) z) 0) hnat).symm.trans hj

private lemma univ_left_mem_joinFiber_one_of_leftP_one {A B C : SSet.{u}} {n : ℕ}
    {s : (join (join A B) C) _⦋n⦌}
    (hs1 : s ∈ (joinFiber (joinAssocLeftP A B C) 1).obj (op ⦋n⦌))
    (hs0 : s ∈ (joinFiber (join.univ (join A B) C).p 0).obj (op ⦋n⦌)) :
    (join.univ (join A B) C).left.app (op ⦋n⦌) ⟨s, hs0⟩ ∈
      (joinFiber (join.univ A B).p 1).obj (op ⦋n⦌) := by
  refine mem_joinFiber_univ_one_of_π fun j ↦ ?_
  have hj := (mem_joinFiber_iff (joinAssocLeftP A B C) 1 s).1 hs1 j
  rw [joinAssocLeftP_app_apply] at hj
  have hπ0 : ((join.π (join A B) C).app (op ⦋0⦌)
      ((join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 = 0 := by
    rw [← join_π_vertex s j]
    exact π_eq_zero_of_mem_univ_zero hs0 j
  dsimp only [joinAssocLeftPVal] at hj
  simp only [hπ0, ↓reduceDIte] at hj
  rw [join_π_vertex _ j]
  have hnat := NatTrans.naturality_apply (join.univ (join A B) C).left
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op ⟨s, hs0⟩
  exact (congrArg (fun z : (join A B) _⦋0⦌ ↦ ((join.π A B).app (op ⦋0⦌) z) 0) hnat).symm.trans hj

private def joinAssocLeftRightData (A B C : SSet.{u}) :
    JoinData (joinFiber (joinAssocLeftP A B C) 1 : SSet.{u}) B C where
  p := (joinFiber (joinAssocLeftP A B C) 1).ι ≫ join.π (join A B) C
  left :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        have hs0' : x.1.1 ∈ (joinFiber (join.univ (join A B) C).p 0).obj (op ⦋n⦌) := by
          rw [join.univ_p, mem_joinFiber_iff]
          exact (mem_joinFiber_iff _ 0 x.1).1 x.2
        (join.univ A B).right.app (op ⦋n⦌)
          ⟨(join.univ (join A B) C).left.app (op ⦋n⦌) ⟨x.1.1, hs0'⟩,
            univ_left_mem_joinFiber_one_of_leftP_one x.1.2 hs0'⟩
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have hs0' : x.1.1 ∈ (joinFiber (join.univ (join A B) C).p 0).obj (op ⦋n⦌) := by
          rw [join.univ_p, mem_joinFiber_iff]
          exact (mem_joinFiber_iff _ 0 x.1).1 x.2
        have hnat1 := NatTrans.naturality_apply (join.univ (join A B) C).left φ ⟨x.1.1, hs0'⟩
        have hnat2 := NatTrans.naturality_apply (join.univ A B).right φ
          ⟨(join.univ (join A B) C).left.app (op ⦋n⦌) ⟨x.1.1, hs0'⟩,
            univ_left_mem_joinFiber_one_of_leftP_one x.1.2 hs0'⟩
        exact (congrArg ((join.univ A B).right.app (op ⦋m⦌)) (Subtype.ext hnat1)).trans hnat2 }
  right :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        have hs' : x.1.1 ∈ (joinFiber (join.univ (join A B) C).p 1).obj (op ⦋n⦌) := by
          rw [join.univ_p, mem_joinFiber_iff]
          exact (mem_joinFiber_iff _ 1 x.1).1 x.2
        (join.univ (join A B) C).right.app (op ⦋n⦌) ⟨x.1.1, hs'⟩
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have hs' : x.1.1 ∈ (joinFiber (join.univ (join A B) C).p 1).obj (op ⦋n⦌) := by
          rw [join.univ_p, mem_joinFiber_iff]
          exact (mem_joinFiber_iff _ 1 x.1).1 x.2
        exact NatTrans.naturality_apply (join.univ (join A B) C).right φ ⟨x.1.1, hs'⟩ }

private def joinAssocLeftData (A B C : SSet.{u}) :
    JoinData (join (join A B) C) A (join B C) where
  p := joinAssocLeftP A B C
  left :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        (join.univ A B).left.app (op ⦋n⦌)
          ⟨(join.univ (join A B) C).left.app (op ⦋n⦌)
            ⟨x.1, mem_joinFiber_univ_zero_of_leftP_zero x.2⟩,
            univ_left_mem_joinFiber_zero_of_leftP_zero x.2⟩
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have hnat1 := NatTrans.naturality_apply (join.univ (join A B) C).left φ
          ⟨x.1, mem_joinFiber_univ_zero_of_leftP_zero x.2⟩
        have hnat2 := NatTrans.naturality_apply (join.univ A B).left φ
          ⟨(join.univ (join A B) C).left.app (op ⦋n⦌)
            ⟨x.1, mem_joinFiber_univ_zero_of_leftP_zero x.2⟩,
            univ_left_mem_joinFiber_zero_of_leftP_zero x.2⟩
        exact (congrArg ((join.univ A B).left.app (op ⦋m⦌)) (Subtype.ext hnat1)).trans hnat2 }
  right := join.homEquiv.symm (joinAssocLeftRightData A B C)

private def joinAssocRightPVal {A B C : SSet.{u}} {n : ℕ}
    (s : (join A (join B C)) _⦋n⦌) (j : Fin (n + 1)) : Fin 2 :=
  let v := (join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s
  if h : ((join.π A (join B C)).app (op ⦋0⦌) v) 0 = 1 then
    ((join.π B C).app (op ⦋0⦌)
      ((join.univ A (join B C)).right.app (op ⦋0⦌) ⟨v, mem_joinFiber_univ_one_obj₀ h⟩)) 0
  else 0

private lemma joinAssocRightPVal_mono {A B C : SSet.{u}} {n : ℕ}
    (s : (join A (join B C)) _⦋n⦌) {a b : Fin (n + 1)} (hab : a ≤ b) :
    joinAssocRightPVal s a ≤ joinAssocRightPVal s b := by
  dsimp only [joinAssocRightPVal]
  split_ifs with ha hb hb
  · let eφ : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
      stdSimplex.objEquiv (stdSimplex.edge.{u} n a b hab)
    let e := (join A (join B C)).map eφ.op s
    have he1 : e ∈ (joinFiber (join.univ A (join B C)).p 1).obj (op ⦋1⦌) := by
      refine mem_joinFiber_univ_one_of_π fun t ↦ ?_
      rw [join_π_vertex e t]
      have hcomp : eφ.op ≫ (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op =
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ (eφ.toOrderHom t)).op :=
        congrArg Quiver.Hom.op (by ext x : 3; rfl)
      have hmap : (join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op e =
          (join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (eφ.toOrderHom t)).op s := by
        dsimp only [e]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hcomp]
      rw [hmap]
      fin_cases t
      · exact ha
      · exact hb
    let t := (join.univ A (join B C)).right.app (op ⦋1⦌) ⟨e, he1⟩
    have hface : ∀ (k : Fin 2) (hk : ((join.π A (join B C)).app (op ⦋0⦌)
        ((join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (eφ.toOrderHom k)).op s)) 0 = 1),
        ((join.π B C).app (op ⦋1⦌) t) k =
          ((join.π B C).app (op ⦋0⦌) ((join.univ A (join B C)).right.app (op ⦋0⦌)
            ⟨_, mem_joinFiber_univ_one_obj₀ hk⟩)) 0 := by
      intro k hk
      rw [join_π_vertex t k]
      have hnat := NatTrans.naturality_apply (join.univ A (join B C)).right
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op ⟨e, he1⟩
      have hsub : ((joinFiber (join.univ A (join B C)).p 1 : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op ⟨e, he1⟩) =
          ⟨_, mem_joinFiber_univ_one_obj₀ hk⟩ := by
        apply Subtype.ext
        change (join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
            ((join A (join B C)).map eφ.op s) = _
        have hcomp : eφ.op ≫ (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op =
            (SimplexCategory.const ⦋0⦌ ⦋n⦌ (eφ.toOrderHom k)).op :=
          congrArg Quiver.Hom.op (by ext x : 3; rfl)
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hcomp]
      exact congrArg (fun z : (join B C) _⦋0⦌ ↦ ((join.π B C).app (op ⦋0⦌) z) 0)
        (hnat.symm.trans (congrArg _ hsub))
    have hf0 : ((join.π B C).app (op ⦋1⦌) t) 0 =
        ((join.π B C).app (op ⦋0⦌) ((join.univ A (join B C)).right.app (op ⦋0⦌)
          ⟨_, mem_joinFiber_univ_one_obj₀ ha⟩)) 0 := hface 0 ha
    have hf1 : ((join.π B C).app (op ⦋1⦌) t) 1 =
        ((join.π B C).app (op ⦋0⦌) ((join.univ A (join B C)).right.app (op ⦋0⦌)
          ⟨_, mem_joinFiber_univ_one_obj₀ hb⟩)) 0 := hface 1 hb
    rw [← hf0, ← hf1]
    exact (stdSimplex.asOrderHom ((join.π B C).app (op ⦋1⦌) t)).monotone (Fin.zero_le 1)
  · exfalso
    have hle : ((join.π A (join B C)).app (op ⦋n⦌) s) a ≤
        ((join.π A (join B C)).app (op ⦋n⦌) s) b :=
      (stdSimplex.asOrderHom ((join.π A (join B C)).app (op ⦋n⦌) s)).monotone hab
    rw [join_π_vertex s a, join_π_vertex s b, ha] at hle
    exact hb (le_antisymm (Fin.le_last _) hle)
  · exact Fin.zero_le _
  · exact le_rfl

private def joinAssocRightP (A B C : SSet.{u}) : join A (join B C) ⟶ Δ[1] where
  app := fun ⟨⟨n⟩⟩ ↦ ↾fun s ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨joinAssocRightPVal s, fun _ _ h ↦ joinAssocRightPVal_mono s h⟩)
  naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ φ ↦ by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ stdSimplex.ext _ _ fun j ↦ ?_
    change joinAssocRightPVal ((join A (join B C)).map φ s) j =
      joinAssocRightPVal s (φ.unop.toOrderHom j)
    have hmap : (join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op
        ((join A (join B C)).map φ s) =
        (join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (φ.unop.toOrderHom j)).op s := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      have hφ : φ ≫ (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op =
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ (φ.unop.toOrderHom j)).op := by
        rw [← φ.op_unop, ← op_comp]
        exact congrArg Quiver.Hom.op (by ext x : 3; rfl)
      rw [hφ]
    dsimp only [joinAssocRightPVal]
    simp only [hmap]

private lemma joinAssocRightP_app_apply {A B C : SSet.{u}} {n : ℕ}
    (s : (join A (join B C)) _⦋n⦌) (j : Fin (n + 1)) :
    ((joinAssocRightP A B C).app (op ⦋n⦌) s) j = joinAssocRightPVal s j := rfl

private lemma mem_joinFiber_univ_one_of_rightP_one {A B C : SSet.{u}} {n : ℕ}
    {s : (join A (join B C)) _⦋n⦌}
    (hs : s ∈ (joinFiber (joinAssocRightP A B C) 1).obj (op ⦋n⦌)) :
    s ∈ (joinFiber (join.univ A (join B C)).p 1).obj (op ⦋n⦌) := by
  refine mem_joinFiber_univ_one_of_π fun j ↦ ?_
  have hj := (mem_joinFiber_iff (joinAssocRightP A B C) 1 s).1 hs j
  rw [joinAssocRightP_app_apply] at hj
  dsimp only [joinAssocRightPVal] at hj
  rw [join_π_vertex s j]
  by_contra hne
  simp only [hne, ↓reduceDIte] at hj
  exact absurd hj (by decide)

private lemma univ_right_mem_joinFiber_one_of_rightP_one {A B C : SSet.{u}} {n : ℕ}
    {s : (join A (join B C)) _⦋n⦌}
    (hs : s ∈ (joinFiber (joinAssocRightP A B C) 1).obj (op ⦋n⦌)) :
    (join.univ A (join B C)).right.app (op ⦋n⦌) ⟨s, mem_joinFiber_univ_one_of_rightP_one hs⟩ ∈
      (joinFiber (join.univ B C).p 1).obj (op ⦋n⦌) := by
  refine mem_joinFiber_univ_one_of_π fun j ↦ ?_
  have hj := (mem_joinFiber_iff (joinAssocRightP A B C) 1 s).1 hs j
  rw [joinAssocRightP_app_apply] at hj
  have hπ1 : ((join.π A (join B C)).app (op ⦋0⦌)
      ((join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 = 1 := by
    rw [← join_π_vertex s j]
    exact π_eq_one_of_mem_univ_one (mem_joinFiber_univ_one_of_rightP_one hs) j
  dsimp only [joinAssocRightPVal] at hj
  simp only [hπ1, ↓reduceDIte] at hj
  rw [join_π_vertex _ j]
  have hnat := NatTrans.naturality_apply (join.univ A (join B C)).right
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op ⟨s, mem_joinFiber_univ_one_of_rightP_one hs⟩
  exact (congrArg (fun z : (join B C) _⦋0⦌ ↦ ((join.π B C).app (op ⦋0⦌) z) 0) hnat).symm.trans hj

private lemma univ_right_mem_joinFiber_zero_of_rightP_zero {A B C : SSet.{u}} {n : ℕ}
    {s : (join A (join B C)) _⦋n⦌}
    (hs0 : s ∈ (joinFiber (joinAssocRightP A B C) 0).obj (op ⦋n⦌))
    (hs1 : s ∈ (joinFiber (join.univ A (join B C)).p 1).obj (op ⦋n⦌)) :
    (join.univ A (join B C)).right.app (op ⦋n⦌) ⟨s, hs1⟩ ∈
      (joinFiber (join.univ B C).p 0).obj (op ⦋n⦌) := by
  refine mem_joinFiber_univ_zero_of_π fun j ↦ ?_
  have hj := (mem_joinFiber_iff (joinAssocRightP A B C) 0 s).1 hs0 j
  rw [joinAssocRightP_app_apply] at hj
  have hπ1 : ((join.π A (join B C)).app (op ⦋0⦌)
      ((join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 = 1 := by
    rw [← join_π_vertex s j]
    exact π_eq_one_of_mem_univ_one hs1 j
  dsimp only [joinAssocRightPVal] at hj
  simp only [hπ1, ↓reduceDIte] at hj
  rw [join_π_vertex _ j]
  have hnat := NatTrans.naturality_apply (join.univ A (join B C)).right
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op ⟨s, hs1⟩
  exact (congrArg (fun z : (join B C) _⦋0⦌ ↦ ((join.π B C).app (op ⦋0⦌) z) 0) hnat).symm.trans hj

private def joinAssocRightLeftData (A B C : SSet.{u}) :
    JoinData (joinFiber (joinAssocRightP A B C) 0 : SSet.{u}) A B where
  p := (joinFiber (joinAssocRightP A B C) 0).ι ≫ join.π A (join B C)
  left :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        have hs' : x.1.1 ∈ (joinFiber (join.univ A (join B C)).p 0).obj (op ⦋n⦌) := by
          rw [join.univ_p, mem_joinFiber_iff]
          exact (mem_joinFiber_iff _ 0 x.1).1 x.2
        (join.univ A (join B C)).left.app (op ⦋n⦌) ⟨x.1.1, hs'⟩
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have hs' : x.1.1 ∈ (joinFiber (join.univ A (join B C)).p 0).obj (op ⦋n⦌) := by
          rw [join.univ_p, mem_joinFiber_iff]
          exact (mem_joinFiber_iff _ 0 x.1).1 x.2
        exact NatTrans.naturality_apply (join.univ A (join B C)).left φ ⟨x.1.1, hs'⟩ }
  right :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        have hs1' : x.1.1 ∈ (joinFiber (join.univ A (join B C)).p 1).obj (op ⦋n⦌) := by
          rw [join.univ_p, mem_joinFiber_iff]
          exact (mem_joinFiber_iff _ 1 x.1).1 x.2
        (join.univ B C).left.app (op ⦋n⦌)
          ⟨(join.univ A (join B C)).right.app (op ⦋n⦌) ⟨x.1.1, hs1'⟩,
            univ_right_mem_joinFiber_zero_of_rightP_zero x.1.2 hs1'⟩
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have hs1' : x.1.1 ∈ (joinFiber (join.univ A (join B C)).p 1).obj (op ⦋n⦌) := by
          rw [join.univ_p, mem_joinFiber_iff]
          exact (mem_joinFiber_iff _ 1 x.1).1 x.2
        have hnat1 := NatTrans.naturality_apply (join.univ A (join B C)).right φ ⟨x.1.1, hs1'⟩
        have hnat2 := NatTrans.naturality_apply (join.univ B C).left φ
          ⟨(join.univ A (join B C)).right.app (op ⦋n⦌) ⟨x.1.1, hs1'⟩,
            univ_right_mem_joinFiber_zero_of_rightP_zero x.1.2 hs1'⟩
        exact (congrArg ((join.univ B C).left.app (op ⦋m⦌)) (Subtype.ext hnat1)).trans hnat2 }

private def joinAssocRightData (A B C : SSet.{u}) :
    JoinData (join A (join B C)) (join A B) C where
  p := joinAssocRightP A B C
  left := join.homEquiv.symm (joinAssocRightLeftData A B C)
  right :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        (join.univ B C).right.app (op ⦋n⦌)
          ⟨(join.univ A (join B C)).right.app (op ⦋n⦌)
            ⟨x.1, mem_joinFiber_univ_one_of_rightP_one x.2⟩,
            univ_right_mem_joinFiber_one_of_rightP_one x.2⟩
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have hnat1 := NatTrans.naturality_apply (join.univ A (join B C)).right φ
          ⟨x.1, mem_joinFiber_univ_one_of_rightP_one x.2⟩
        have hnat2 := NatTrans.naturality_apply (join.univ B C).right φ
          ⟨(join.univ A (join B C)).right.app (op ⦋n⦌)
            ⟨x.1, mem_joinFiber_univ_one_of_rightP_one x.2⟩,
            univ_right_mem_joinFiber_one_of_rightP_one x.2⟩
        exact (congrArg ((join.univ B C).right.app (op ⦋m⦌)) (Subtype.ext hnat1)).trans hnat2 }

private lemma join_homEquiv_symm_comp_π {X K L : SSet.{u}} (d : JoinData X K L) :
    join.homEquiv.symm d ≫ join.π K L = d.p := by
  rw [← join.homEquiv_p, Equiv.apply_symm_apply]

private lemma univ_left_app_homEquiv_symm {X K L : SSet.{u}} (d : JoinData X K L)
    {n : SimplexCategoryᵒᵖ} (x : X.obj n)
    (hx : (join.homEquiv.symm d).app n x ∈ (joinFiber (join.univ K L).p 0).obj n)
    (hx' : x ∈ (joinFiber d.p 0).obj n) :
    (join.univ K L).left.app n ⟨(join.homEquiv.symm d).app n x, hx⟩ = d.left.app n ⟨x, hx'⟩ := by
  have heq : (join.univ K L).precomp (join.homEquiv.symm d) = d := by
    rw [← join.homEquiv_apply, Equiv.apply_symm_apply]
  have hpre := JoinData.precomp_left_app (join.univ K L) (join.homEquiv.symm d) x (by rwa [heq])
  exact hpre.symm.trans (JoinData.congr_left_app heq x (by rwa [heq]) hx')

private lemma univ_right_app_homEquiv_symm {X K L : SSet.{u}} (d : JoinData X K L)
    {n : SimplexCategoryᵒᵖ} (x : X.obj n)
    (hx : (join.homEquiv.symm d).app n x ∈ (joinFiber (join.univ K L).p 1).obj n)
    (hx' : x ∈ (joinFiber d.p 1).obj n) :
    (join.univ K L).right.app n ⟨(join.homEquiv.symm d).app n x, hx⟩ = d.right.app n ⟨x, hx'⟩ := by
  have heq : (join.univ K L).precomp (join.homEquiv.symm d) = d := by
    rw [← join.homEquiv_apply, Equiv.apply_symm_apply]
  have hpre := JoinData.precomp_right_app (join.univ K L) (join.homEquiv.symm d) x (by rwa [heq])
  exact hpre.symm.trans (JoinData.congr_right_app heq x (by rwa [heq]) hx')

private lemma univ_left_app_map {K L K' L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L')
    {n : SimplexCategoryᵒᵖ} (x : (join K L).obj n)
    (hx : (join.map f g).app n x ∈ (joinFiber (join.univ K' L').p 0).obj n)
    (hx' : x ∈ (joinFiber (join.univ K L).p 0).obj n) :
    (join.univ K' L').left.app n ⟨(join.map f g).app n x, hx⟩ =
      f.app n ((join.univ K L).left.app n ⟨x, hx'⟩) := by
  have heq : (join.univ K' L').precomp (join.map f g) = (join.univ K L).postcomp f g := by
    rw [← join.homEquiv_apply, ← Category.id_comp (join.map f g), join.homEquiv_comp_map,
      join.homEquiv_id]
  have hx'' : x ∈ (joinFiber ((join.univ K L).postcomp f g).p 0).obj n := by
    rwa [JoinData.postcomp_p]
  have hpre := JoinData.precomp_left_app (join.univ K' L') (join.map f g) x (by rwa [heq])
  exact hpre.symm.trans ((JoinData.congr_left_app heq x (by rwa [heq]) hx'').trans
    (JoinData.postcomp_left_app _ _ _ _ _))

private lemma univ_right_app_map {K L K' L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L')
    {n : SimplexCategoryᵒᵖ} (x : (join K L).obj n)
    (hx : (join.map f g).app n x ∈ (joinFiber (join.univ K' L').p 1).obj n)
    (hx' : x ∈ (joinFiber (join.univ K L).p 1).obj n) :
    (join.univ K' L').right.app n ⟨(join.map f g).app n x, hx⟩ =
      g.app n ((join.univ K L).right.app n ⟨x, hx'⟩) := by
  have heq : (join.univ K' L').precomp (join.map f g) = (join.univ K L).postcomp f g := by
    rw [← join.homEquiv_apply, ← Category.id_comp (join.map f g), join.homEquiv_comp_map,
      join.homEquiv_id]
  have hx'' : x ∈ (joinFiber ((join.univ K L).postcomp f g).p 1).obj n := by
    rwa [JoinData.postcomp_p]
  have hpre := JoinData.precomp_right_app (join.univ K' L') (join.map f g) x (by rwa [heq])
  exact hpre.symm.trans ((JoinData.congr_right_app heq x (by rwa [heq]) hx'').trans
    (JoinData.postcomp_right_app _ _ _ _ _))

private lemma joinAssocIso_hom_inv_id (A B C : SSet.{u}) :
    join.homEquiv.symm (joinAssocLeftData A B C) ≫ join.homEquiv.symm (joinAssocRightData A B C) =
      𝟙 (join (join A B) C) := by
  let toA := join.homEquiv.symm (joinAssocLeftData A B C)
  let ofA := join.homEquiv.symm (joinAssocRightData A B C)
  have htoπ : toA ≫ join.π A (join B C) = joinAssocLeftP A B C :=
    join_homEquiv_symm_comp_π _
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_id]
  have hofD : join.homEquiv ofA = joinAssocRightData A B C := Equiv.apply_symm_apply _ _
  rw [hofD]
  have hp : ((joinAssocRightData A B C).precomp toA).p = (join.univ (join A B) C).p := by
    rw [JoinData.precomp_p, join.univ_p]
    ext ⟨m⟩ s
    induction m using SimplexCategory.rec with | _ n =>
    apply stdSimplex.ext; intro j
    change joinAssocRightPVal (toA.app (op ⦋n⦌) s) j =
      ((join.π (join A B) C).app (op ⦋n⦌) s) j
    have hnat_v : (join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op
        (toA.app (op ⦋n⦌) s) =
        toA.app (op ⦋0⦌) ((join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s) :=
      (NatTrans.naturality_apply toA (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s).symm
    let v := (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s
    have hπv : ((join.π A (join B C)).app (op ⦋0⦌) (toA.app (op ⦋0⦌) v)) 0 =
        joinAssocLeftPVal v 0 := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app htoπ (op ⦋0⦌)) v
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) h1
    dsimp only [joinAssocRightPVal]
    simp only [hnat_v]
    rw [join_π_vertex s j]
    split_ifs with h1
    · have hv1 : v ∈ (joinFiber (joinAssocLeftP A B C) 1).obj (op ⦋0⦌) := by
        rw [mem_joinFiber_iff]; intro t; rw [Fin.eq_zero t, joinAssocLeftP_app_apply, ← hπv, h1]
      rw [univ_right_app_homEquiv_symm (joinAssocLeftData A B C) v _ hv1]
      change ((join.π B C).app (op ⦋0⦌)
          ((join.homEquiv.symm (joinAssocLeftRightData A B C)).app (op ⦋0⦌) ⟨v, hv1⟩)) 0 = _
      have hbc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (join_homEquiv_symm_comp_π (joinAssocLeftRightData A B C)) (op ⦋0⦌))
        ⟨v, hv1⟩
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) hbc
    · have h0 : joinAssocLeftPVal v 0 = 0 := by
        rw [← hπv]
        generalize ((join.π A (join B C)).app (op ⦋0⦌) (toA.app (op ⦋0⦌) v)) 0 = c at h1 ⊢
        fin_cases c
        · rfl
        · exact absurd rfl h1
      dsimp only [joinAssocLeftPVal] at h0
      have hconst : (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v := by
        have h1' : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
          ext x : 3; exact (Fin.eq_zero _).symm
        rw [h1', op_id, CategoryTheory.Functor.map_id]; rfl
      simp only [hconst] at h0
      by_contra hne
      have hne' : ((join.π (join A B) C).app (op ⦋0⦌) v) 0 ≠ 0 := Ne.symm hne
      simp only [hne', ↓reduceDIte] at h0
      exact absurd h0 (by decide)
  refine JoinData.ext hp ?_ ?_
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.precomp_left_app]
    have hs0 : toA.app (op ⦋n⦌) s ∈ (joinFiber (joinAssocRightP A B C) 0).obj (op ⦋n⦌) := hs
    let y0 : (joinFiber (joinAssocRightP A B C) 0 : SSet.{u}) _⦋n⦌ := ⟨toA.app (op ⦋n⦌) s, hs0⟩
    change (join.homEquiv.symm (joinAssocRightLeftData A B C)).app (op ⦋n⦌) y0 =
      (join.univ (join A B) C).left.app (op ⦋n⦌) ⟨s, hs'⟩
    apply join.objEquiv.injective
    rw [join.homEquiv_symm_app, Equiv.apply_symm_apply]
    have hobj : join.objEquiv ((join.univ (join A B) C).left.app (op ⦋n⦌) ⟨s, hs'⟩) =
        (join.univ A B).precomp (yonedaEquiv.symm ((join.univ (join A B) C).left.app (op ⦋n⦌)
          ⟨s, hs'⟩)) := (join.univ_precomp_yonedaEquiv_symm _).symm
    rw [hobj]
    have hpAB : ((joinAssocRightLeftData A B C).precomp (yonedaEquiv.symm y0)).p =
        ((join.univ A B).precomp
          (yonedaEquiv.symm ((join.univ (join A B) C).left.app (op ⦋n⦌) ⟨s, hs'⟩))).p := by
      apply yonedaEquiv.injective
      rw [JoinData.precomp_p, JoinData.precomp_p, join.univ_p (K := A) (L := B),
        yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply stdSimplex.ext; intro j
      change ((join.π A (join B C)).app (op ⦋n⦌) (toA.app (op ⦋n⦌) s)) j =
        ((join.π A B).app (op ⦋n⦌) ((join.univ (join A B) C).left.app (op ⦋n⦌) ⟨s, hs'⟩)) j
      have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z j)
        (ConcreteCategory.congr_hom (NatTrans.congr_app htoπ (op ⦋n⦌)) s)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
      rw [h1, joinAssocLeftP_app_apply]
      dsimp only [joinAssocLeftPVal]
      have hπ0 : ((join.π (join A B) C).app (op ⦋0⦌)
          ((join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 = 0 := by
        rw [← join_π_vertex s j]
        exact π_eq_zero_of_mem_univ_zero hs' j
      simp only [hπ0, ↓reduceDIte]
      rw [join_π_vertex _ j]
      have hnat := NatTrans.naturality_apply (join.univ (join A B) C).left
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op ⟨s, hs'⟩
      exact congrArg (fun z : (join A B) _⦋0⦌ ↦ ((join.π A B).app (op ⦋0⦌) z) 0) hnat
    refine JoinData.ext hpAB ?_ ?_
    · intro ⟨k⟩ x hx hx2
      induction k using SimplexCategory.rec with | _ d =>
      rw [JoinData.precomp_left_app, JoinData.precomp_left_app]
      have hmap_x : ((yonedaEquiv.symm y0).app (op ⦋d⦌) x).1 =
          toA.app (op ⦋d⦌) ((join (join A B) C).map (stdSimplex.objEquiv x).op s) := by
        rw [yonedaEquiv_symm_app]
        exact (NatTrans.naturality_apply toA (stdSimplex.objEquiv x).op s).symm
      let sx := (join (join A B) C).map (stdSimplex.objEquiv x).op s
      have hsx0 : sx ∈ (joinFiber (joinAssocLeftP A B C) 0).obj (op ⦋d⦌) := by
        rw [mem_joinFiber_iff]; intro t
        have h1 := (mem_joinFiber_iff _ 0 x).1 hx t
        have h2 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
          (ConcreteCategory.congr_hom (NatTrans.congr_app htoπ (op ⦋d⦌)) sx)
        rw [← h2]
        have h3 : ((join.π A (join B C)).app (op ⦋d⦌)
            ((yonedaEquiv.symm y0).app (op ⦋d⦌) x).1) t = 0 := h1
        rw [hmap_x] at h3
        exact h3
      have hstep := univ_left_app_homEquiv_symm (joinAssocLeftData A B C) sx
        (by
          rw [join.univ_p, mem_joinFiber_iff]; intro t
          have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
            (ConcreteCategory.congr_hom (NatTrans.congr_app htoπ (op ⦋d⦌)) sx)
          exact h1.trans ((mem_joinFiber_iff _ 0 sx).1 hsx0 t)) hsx0
      have hnat_u := NatTrans.naturality_apply (join.univ (join A B) C).left
        (stdSimplex.objEquiv x).op ⟨s, hs'⟩
      change (join.univ A (join B C)).left.app (op ⦋d⦌)
          ⟨((yonedaEquiv.symm y0).app (op ⦋d⦌) x).1, _⟩ =
        (join.univ A B).left.app (op ⦋d⦌)
          ⟨(join A B).map (stdSimplex.objEquiv x).op
            ((join.univ (join A B) C).left.app (op ⦋n⦌) ⟨s, hs'⟩), _⟩
      have hsub1 : (⟨((yonedaEquiv.symm y0).app (op ⦋d⦌) x).1,
          by
            rw [join.univ_p, mem_joinFiber_iff]
            exact (mem_joinFiber_iff _ 0 _).1 hx⟩ :
          (joinFiber (join.univ A (join B C)).p 0).obj (op ⦋d⦌)) =
          ⟨toA.app (op ⦋d⦌) sx, by
            rw [join.univ_p, mem_joinFiber_iff]; intro t
            have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
              (ConcreteCategory.congr_hom (NatTrans.congr_app htoπ (op ⦋d⦌)) sx)
            exact h1.trans ((mem_joinFiber_iff _ 0 sx).1 hsx0 t)⟩ :=
        Subtype.ext hmap_x
      rw [hsub1, hstep]
      exact congrArg ((join.univ A B).left.app (op ⦋d⦌)) (Subtype.ext hnat_u)
    · intro ⟨k⟩ x hx hx2
      induction k using SimplexCategory.rec with | _ d =>
      rw [JoinData.precomp_right_app, JoinData.precomp_right_app]
      have hmap_x : ((yonedaEquiv.symm y0).app (op ⦋d⦌) x).1 =
          toA.app (op ⦋d⦌) ((join (join A B) C).map (stdSimplex.objEquiv x).op s) := by
        rw [yonedaEquiv_symm_app]
        exact (NatTrans.naturality_apply toA (stdSimplex.objEquiv x).op s).symm
      let sx := (join (join A B) C).map (stdSimplex.objEquiv x).op s
      have hsx1 : sx ∈ (joinFiber (joinAssocLeftP A B C) 1).obj (op ⦋d⦌) := by
        rw [mem_joinFiber_iff]; intro t
        have h1 := (mem_joinFiber_iff _ 1 x).1 hx t
        have h2 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
          (ConcreteCategory.congr_hom (NatTrans.congr_app htoπ (op ⦋d⦌)) sx)
        rw [← h2]
        have h3 : ((join.π A (join B C)).app (op ⦋d⦌)
            ((yonedaEquiv.symm y0).app (op ⦋d⦌) x).1) t = 1 := h1
        rw [hmap_x] at h3
        exact h3
      have hsx_p0 : sx ∈ (joinFiber (join.univ (join A B) C).p 0).obj (op ⦋d⦌) :=
        (joinFiber (join.univ (join A B) C).p 0).map (stdSimplex.objEquiv x).op hs'
      have hstep1 := univ_right_app_homEquiv_symm (joinAssocLeftData A B C) sx
        (by
          rw [join.univ_p, mem_joinFiber_iff]; intro t
          have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
            (ConcreteCategory.congr_hom (NatTrans.congr_app htoπ (op ⦋d⦌)) sx)
          exact h1.trans ((mem_joinFiber_iff _ 1 sx).1 hsx1 t)) hsx1
      have hstep2 := univ_left_app_homEquiv_symm (joinAssocLeftRightData A B C) ⟨sx, hsx1⟩
        (by
          rw [join.univ_p, mem_joinFiber_iff]; intro t
          have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (join_homEquiv_symm_comp_π (joinAssocLeftRightData A B C))
                (op ⦋d⦌)) ⟨sx, hsx1⟩)
          exact h1.trans (π_eq_zero_of_mem_univ_zero hsx_p0 t))
        (by rw [mem_joinFiber_iff]; intro t; exact π_eq_zero_of_mem_univ_zero hsx_p0 t)
      have hnat_u := NatTrans.naturality_apply (join.univ (join A B) C).left
        (stdSimplex.objEquiv x).op ⟨s, hs'⟩
      change (join.univ B C).left.app (op ⦋d⦌)
          ⟨(join.univ A (join B C)).right.app (op ⦋d⦌)
            ⟨((yonedaEquiv.symm y0).app (op ⦋d⦌) x).1, _⟩, _⟩ =
        (join.univ A B).right.app (op ⦋d⦌)
          ⟨(join A B).map (stdSimplex.objEquiv x).op
            ((join.univ (join A B) C).left.app (op ⦋n⦌) ⟨s, hs'⟩), _⟩
      have hsub1 : (join.univ A (join B C)).right.app (op ⦋d⦌)
          ⟨((yonedaEquiv.symm y0).app (op ⦋d⦌) x).1,
            by
              rw [join.univ_p, mem_joinFiber_iff]
              exact (mem_joinFiber_iff _ 1 _).1 hx⟩ =
          (join.homEquiv.symm (joinAssocLeftRightData A B C)).app (op ⦋d⦌) ⟨sx, hsx1⟩ :=
        (congrArg ((join.univ A (join B C)).right.app (op ⦋d⦌))
          (Subtype.ext hmap_x)).trans hstep1
      exact (congrArg ((join.univ B C).left.app (op ⦋d⦌)) (Subtype.ext hsub1)).trans
        (hstep2.trans (congrArg ((join.univ A B).right.app (op ⦋d⦌)) (Subtype.ext hnat_u)))
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.precomp_right_app]
    have hs1 : s ∈ (joinFiber (joinAssocLeftP A B C) 1).obj (op ⦋n⦌) := by
      rw [mem_joinFiber_iff]; intro j
      rw [joinAssocLeftP_app_apply]
      dsimp only [joinAssocLeftPVal]
      have hπ1 : ((join.π (join A B) C).app (op ⦋0⦌)
          ((join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 = 1 := by
        rw [← join_π_vertex s j]; exact π_eq_one_of_mem_univ_one hs' j
      have hne : ((join.π (join A B) C).app (op ⦋0⦌)
          ((join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 ≠ 0 := by
        rw [hπ1]; decide
      simp only [hne, ↓reduceDIte]
    have hstep1 := univ_right_app_homEquiv_symm (joinAssocLeftData A B C) s
      (mem_joinFiber_univ_one_of_rightP_one hs) hs1
    have hstep2 := univ_right_app_homEquiv_symm (joinAssocLeftRightData A B C) ⟨s, hs1⟩
      (by
        rw [join.univ_p, mem_joinFiber_iff]; intro j
        have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z j)
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (join_homEquiv_symm_comp_π (joinAssocLeftRightData A B C))
              (op ⦋n⦌)) ⟨s, hs1⟩)
        exact h1.trans (π_eq_one_of_mem_univ_one hs' j))
      (by rw [mem_joinFiber_iff]; intro j; exact π_eq_one_of_mem_univ_one hs' j)
    change (join.univ B C).right.app (op ⦋n⦌)
        ⟨(join.univ A (join B C)).right.app (op ⦋n⦌) ⟨toA.app (op ⦋n⦌) s, _⟩, _⟩ =
      (join.univ (join A B) C).right.app (op ⦋n⦌) ⟨s, hs'⟩
    exact (congrArg ((join.univ B C).right.app (op ⦋n⦌)) (Subtype.ext hstep1)).trans hstep2

private lemma joinAssocIso_inv_hom_id (A B C : SSet.{u}) :
    join.homEquiv.symm (joinAssocRightData A B C) ≫ join.homEquiv.symm (joinAssocLeftData A B C) =
      𝟙 (join A (join B C)) := by
  let toA := join.homEquiv.symm (joinAssocLeftData A B C)
  let ofA := join.homEquiv.symm (joinAssocRightData A B C)
  have hofπ : ofA ≫ join.π (join A B) C = joinAssocRightP A B C :=
    join_homEquiv_symm_comp_π _
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_id]
  have htoD : join.homEquiv toA = joinAssocLeftData A B C := Equiv.apply_symm_apply _ _
  rw [htoD]
  have hp : ((joinAssocLeftData A B C).precomp ofA).p = (join.univ A (join B C)).p := by
    rw [JoinData.precomp_p, join.univ_p]
    ext ⟨m⟩ s
    induction m using SimplexCategory.rec with | _ n =>
    apply stdSimplex.ext; intro j
    change joinAssocLeftPVal (ofA.app (op ⦋n⦌) s) j =
      ((join.π A (join B C)).app (op ⦋n⦌) s) j
    have hnat_v : (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op
        (ofA.app (op ⦋n⦌) s) =
        ofA.app (op ⦋0⦌) ((join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s) :=
      (NatTrans.naturality_apply ofA (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s).symm
    let v := (join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s
    have hπv : ((join.π (join A B) C).app (op ⦋0⦌) (ofA.app (op ⦋0⦌) v)) 0 =
        joinAssocRightPVal v 0 := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hofπ (op ⦋0⦌)) v
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) h1
    dsimp only [joinAssocLeftPVal]
    simp only [hnat_v]
    rw [join_π_vertex s j]
    split_ifs with h0
    · have hv0 : v ∈ (joinFiber (joinAssocRightP A B C) 0).obj (op ⦋0⦌) := by
        rw [mem_joinFiber_iff]; intro t; rw [Fin.eq_zero t, joinAssocRightP_app_apply, ← hπv, h0]
      rw [univ_left_app_homEquiv_symm (joinAssocRightData A B C) v _ hv0]
      change ((join.π A B).app (op ⦋0⦌)
          ((join.homEquiv.symm (joinAssocRightLeftData A B C)).app (op ⦋0⦌) ⟨v, hv0⟩)) 0 = _
      have hab := ConcreteCategory.congr_hom
        (NatTrans.congr_app (join_homEquiv_symm_comp_π (joinAssocRightLeftData A B C)) (op ⦋0⦌))
        ⟨v, hv0⟩
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) hab
    · have h1 : joinAssocRightPVal v 0 = 1 := by
        rw [← hπv]
        generalize ((join.π (join A B) C).app (op ⦋0⦌) (ofA.app (op ⦋0⦌) v)) 0 = c at h0 ⊢
        fin_cases c
        · exact absurd rfl h0
        · rfl
      dsimp only [joinAssocRightPVal] at h1
      have hconst : (join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v := by
        have h1' : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
          ext x : 3; exact (Fin.eq_zero _).symm
        rw [h1', op_id, CategoryTheory.Functor.map_id]; rfl
      simp only [hconst] at h1
      by_contra hne
      have hne' : ((join.π A (join B C)).app (op ⦋0⦌) v) 0 ≠ 1 := Ne.symm hne
      simp only [hne', ↓reduceDIte] at h1
      exact absurd h1 (by decide)
  refine JoinData.ext hp ?_ ?_
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.precomp_left_app]
    have hs0 : s ∈ (joinFiber (joinAssocRightP A B C) 0).obj (op ⦋n⦌) := by
      rw [mem_joinFiber_iff]; intro j
      rw [joinAssocRightP_app_apply]
      dsimp only [joinAssocRightPVal]
      have hπ0 : ((join.π A (join B C)).app (op ⦋0⦌)
          ((join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 = 0 := by
        rw [← join_π_vertex s j]; exact π_eq_zero_of_mem_univ_zero hs' j
      have hne : ((join.π A (join B C)).app (op ⦋0⦌)
          ((join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 ≠ 1 := by
        rw [hπ0]; decide
      simp only [hne, ↓reduceDIte]
    have hstep1 := univ_left_app_homEquiv_symm (joinAssocRightData A B C) s
      (mem_joinFiber_univ_zero_of_leftP_zero hs) hs0
    have hstep2 := univ_left_app_homEquiv_symm (joinAssocRightLeftData A B C) ⟨s, hs0⟩
      (by
        rw [join.univ_p, mem_joinFiber_iff]; intro j
        have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z j)
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (join_homEquiv_symm_comp_π (joinAssocRightLeftData A B C))
              (op ⦋n⦌)) ⟨s, hs0⟩)
        exact h1.trans (π_eq_zero_of_mem_univ_zero hs' j))
      (by rw [mem_joinFiber_iff]; intro j; exact π_eq_zero_of_mem_univ_zero hs' j)
    change (join.univ A B).left.app (op ⦋n⦌)
        ⟨(join.univ (join A B) C).left.app (op ⦋n⦌) ⟨ofA.app (op ⦋n⦌) s, _⟩, _⟩ =
      (join.univ A (join B C)).left.app (op ⦋n⦌) ⟨s, hs'⟩
    exact (congrArg ((join.univ A B).left.app (op ⦋n⦌)) (Subtype.ext hstep1)).trans hstep2
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.precomp_right_app]
    have hs1 : ofA.app (op ⦋n⦌) s ∈ (joinFiber (joinAssocLeftP A B C) 1).obj (op ⦋n⦌) := hs
    let y1 : (joinFiber (joinAssocLeftP A B C) 1 : SSet.{u}) _⦋n⦌ := ⟨ofA.app (op ⦋n⦌) s, hs1⟩
    change (join.homEquiv.symm (joinAssocLeftRightData A B C)).app (op ⦋n⦌) y1 =
      (join.univ A (join B C)).right.app (op ⦋n⦌) ⟨s, hs'⟩
    apply join.objEquiv.injective
    rw [join.homEquiv_symm_app, Equiv.apply_symm_apply]
    have hobj : join.objEquiv ((join.univ A (join B C)).right.app (op ⦋n⦌) ⟨s, hs'⟩) =
        (join.univ B C).precomp (yonedaEquiv.symm ((join.univ A (join B C)).right.app (op ⦋n⦌)
          ⟨s, hs'⟩)) := (join.univ_precomp_yonedaEquiv_symm _).symm
    rw [hobj]
    have hpBC : ((joinAssocLeftRightData A B C).precomp (yonedaEquiv.symm y1)).p =
        ((join.univ B C).precomp
          (yonedaEquiv.symm ((join.univ A (join B C)).right.app (op ⦋n⦌) ⟨s, hs'⟩))).p := by
      apply yonedaEquiv.injective
      rw [JoinData.precomp_p, JoinData.precomp_p, join.univ_p (K := B) (L := C),
        yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply stdSimplex.ext; intro j
      change ((join.π (join A B) C).app (op ⦋n⦌) (ofA.app (op ⦋n⦌) s)) j =
        ((join.π B C).app (op ⦋n⦌) ((join.univ A (join B C)).right.app (op ⦋n⦌) ⟨s, hs'⟩)) j
      have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z j)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hofπ (op ⦋n⦌)) s)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
      rw [h1, joinAssocRightP_app_apply]
      dsimp only [joinAssocRightPVal]
      have hπ1 : ((join.π A (join B C)).app (op ⦋0⦌)
          ((join A (join B C)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)) 0 = 1 := by
        rw [← join_π_vertex s j]
        exact π_eq_one_of_mem_univ_one hs' j
      simp only [hπ1, ↓reduceDIte]
      rw [join_π_vertex _ j]
      have hnat := NatTrans.naturality_apply (join.univ A (join B C)).right
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op ⟨s, hs'⟩
      exact congrArg (fun z : (join B C) _⦋0⦌ ↦ ((join.π B C).app (op ⦋0⦌) z) 0) hnat
    refine JoinData.ext hpBC ?_ ?_
    · intro ⟨k⟩ x hx hx2
      induction k using SimplexCategory.rec with | _ d =>
      rw [JoinData.precomp_left_app, JoinData.precomp_left_app]
      have hmap_x : ((yonedaEquiv.symm y1).app (op ⦋d⦌) x).1 =
          ofA.app (op ⦋d⦌) ((join A (join B C)).map (stdSimplex.objEquiv x).op s) := by
        rw [yonedaEquiv_symm_app]
        exact (NatTrans.naturality_apply ofA (stdSimplex.objEquiv x).op s).symm
      let sx := (join A (join B C)).map (stdSimplex.objEquiv x).op s
      have hsx0 : sx ∈ (joinFiber (joinAssocRightP A B C) 0).obj (op ⦋d⦌) := by
        rw [mem_joinFiber_iff]; intro t
        have h1 := (mem_joinFiber_iff _ 0 x).1 hx t
        have h2 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hofπ (op ⦋d⦌)) sx)
        rw [← h2]
        have h3 : ((join.π (join A B) C).app (op ⦋d⦌)
            ((yonedaEquiv.symm y1).app (op ⦋d⦌) x).1) t = 0 := h1
        rw [hmap_x] at h3
        exact h3
      have hsx_p1 : sx ∈ (joinFiber (join.univ A (join B C)).p 1).obj (op ⦋d⦌) :=
        (joinFiber (join.univ A (join B C)).p 1).map (stdSimplex.objEquiv x).op hs'
      have hstep1 := univ_left_app_homEquiv_symm (joinAssocRightData A B C) sx
        (by
          rw [join.univ_p, mem_joinFiber_iff]; intro t
          have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hofπ (op ⦋d⦌)) sx)
          exact h1.trans ((mem_joinFiber_iff _ 0 sx).1 hsx0 t)) hsx0
      have hstep2 := univ_right_app_homEquiv_symm (joinAssocRightLeftData A B C) ⟨sx, hsx0⟩
        (by
          rw [join.univ_p, mem_joinFiber_iff]; intro t
          have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (join_homEquiv_symm_comp_π (joinAssocRightLeftData A B C))
                (op ⦋d⦌)) ⟨sx, hsx0⟩)
          exact h1.trans (π_eq_one_of_mem_univ_one hsx_p1 t))
        (by rw [mem_joinFiber_iff]; intro t; exact π_eq_one_of_mem_univ_one hsx_p1 t)
      have hnat_u := NatTrans.naturality_apply (join.univ A (join B C)).right
        (stdSimplex.objEquiv x).op ⟨s, hs'⟩
      change (join.univ A B).right.app (op ⦋d⦌)
          ⟨(join.univ (join A B) C).left.app (op ⦋d⦌)
            ⟨((yonedaEquiv.symm y1).app (op ⦋d⦌) x).1, _⟩, _⟩ =
        (join.univ B C).left.app (op ⦋d⦌)
          ⟨(join B C).map (stdSimplex.objEquiv x).op
            ((join.univ A (join B C)).right.app (op ⦋n⦌) ⟨s, hs'⟩), _⟩
      have hsub1 : (join.univ (join A B) C).left.app (op ⦋d⦌)
          ⟨((yonedaEquiv.symm y1).app (op ⦋d⦌) x).1,
            by
              rw [join.univ_p, mem_joinFiber_iff]
              exact (mem_joinFiber_iff _ 0 _).1 hx⟩ =
          (join.homEquiv.symm (joinAssocRightLeftData A B C)).app (op ⦋d⦌) ⟨sx, hsx0⟩ :=
        (congrArg ((join.univ (join A B) C).left.app (op ⦋d⦌))
          (Subtype.ext hmap_x)).trans hstep1
      exact (congrArg ((join.univ A B).right.app (op ⦋d⦌)) (Subtype.ext hsub1)).trans
        (hstep2.trans (congrArg ((join.univ B C).left.app (op ⦋d⦌)) (Subtype.ext hnat_u)))
    · intro ⟨k⟩ x hx hx2
      induction k using SimplexCategory.rec with | _ d =>
      rw [JoinData.precomp_right_app, JoinData.precomp_right_app]
      have hmap_x : ((yonedaEquiv.symm y1).app (op ⦋d⦌) x).1 =
          ofA.app (op ⦋d⦌) ((join A (join B C)).map (stdSimplex.objEquiv x).op s) := by
        rw [yonedaEquiv_symm_app]
        exact (NatTrans.naturality_apply ofA (stdSimplex.objEquiv x).op s).symm
      let sx := (join A (join B C)).map (stdSimplex.objEquiv x).op s
      have hsx1 : sx ∈ (joinFiber (joinAssocRightP A B C) 1).obj (op ⦋d⦌) := by
        rw [mem_joinFiber_iff]; intro t
        have h1 := (mem_joinFiber_iff _ 1 x).1 hx t
        have h2 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hofπ (op ⦋d⦌)) sx)
        rw [← h2]
        have h3 : ((join.π (join A B) C).app (op ⦋d⦌)
            ((yonedaEquiv.symm y1).app (op ⦋d⦌) x).1) t = 1 := h1
        rw [hmap_x] at h3
        exact h3
      have hstep := univ_right_app_homEquiv_symm (joinAssocRightData A B C) sx
        (by
          rw [join.univ_p, mem_joinFiber_iff]; intro t
          have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hofπ (op ⦋d⦌)) sx)
          exact h1.trans ((mem_joinFiber_iff _ 1 sx).1 hsx1 t)) hsx1
      have hnat_u := NatTrans.naturality_apply (join.univ A (join B C)).right
        (stdSimplex.objEquiv x).op ⟨s, hs'⟩
      change (join.univ (join A B) C).right.app (op ⦋d⦌)
          ⟨((yonedaEquiv.symm y1).app (op ⦋d⦌) x).1, _⟩ =
        (join.univ B C).right.app (op ⦋d⦌)
          ⟨(join B C).map (stdSimplex.objEquiv x).op
            ((join.univ A (join B C)).right.app (op ⦋n⦌) ⟨s, hs'⟩), _⟩
      have hsub1 : (⟨((yonedaEquiv.symm y1).app (op ⦋d⦌) x).1,
          by
            rw [join.univ_p, mem_joinFiber_iff]
            exact (mem_joinFiber_iff _ 1 _).1 hx⟩ :
          (joinFiber (join.univ (join A B) C).p 1).obj (op ⦋d⦌)) =
          ⟨ofA.app (op ⦋d⦌) sx, by
            rw [join.univ_p, mem_joinFiber_iff]; intro t
            have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z t)
              (ConcreteCategory.congr_hom (NatTrans.congr_app hofπ (op ⦋d⦌)) sx)
            exact h1.trans ((mem_joinFiber_iff _ 1 sx).1 hsx1 t)⟩ :=
        Subtype.ext hmap_x
      rw [hsub1, hstep]
      exact congrArg ((join.univ B C).right.app (op ⦋d⦌)) (Subtype.ext hnat_u)

/-- Associativity isomorphism `(A ⋆ B) ⋆ C ≅ A ⋆ (B ⋆ C)` for the simplicial join. -/
def joinAssocIso (A B C : SSet.{u}) : join (join A B) C ≅ join A (join B C) where
  hom := join.homEquiv.symm (joinAssocLeftData A B C)
  inv := join.homEquiv.symm (joinAssocRightData A B C)
  hom_inv_id := joinAssocIso_hom_inv_id A B C
  inv_hom_id := joinAssocIso_inv_hom_id A B C

lemma inl_comp_joinAssocIso_hom (A B C : SSet.{u}) :
    join.inl (join A B) C ≫ (joinAssocIso A B C).hom = join.map (𝟙 A) (join.inl B C) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, ← Category.id_comp (join.map _ _), join.homEquiv_comp_map,
    join.homEquiv_id]
  have hhom : join.homEquiv (joinAssocIso A B C).hom = joinAssocLeftData A B C :=
    Equiv.apply_symm_apply _ _
  rw [hhom]
  have hp : ((joinAssocLeftData A B C).precomp (join.inl (join A B) C)).p =
      ((join.univ A B).postcomp (𝟙 A) (join.inl B C)).p := by
    rw [JoinData.precomp_p, JoinData.postcomp_p, join.univ_p]
    ext ⟨m⟩ s
    induction m using SimplexCategory.rec with | _ n =>
    apply stdSimplex.ext; intro j
    change joinAssocLeftPVal ((join.inl (join A B) C).app (op ⦋n⦌) s) j =
      ((join.π A B).app (op ⦋n⦌) s) j
    have hnat : (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op
        ((join.inl (join A B) C).app (op ⦋n⦌) s) =
        (join.inl (join A B) C).app (op ⦋0⦌)
          ((join A B).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s) :=
      (NatTrans.naturality_apply (join.inl (join A B) C)
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s).symm
    let v := (join A B).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s
    have hπ0 : ((join.π (join A B) C).app (op ⦋0⦌) ((join.inl (join A B) C).app (op ⦋0⦌) v)) 0 =
        0 := by
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (join.inl_π (join A B) C) (op ⦋0⦌)) v
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) h1
    dsimp only [joinAssocLeftPVal]
    simp only [hnat]
    split_ifs with h0
    · rw [join.univ_left_app_inl_app v _, join_π_vertex s j]
    · exact absurd hπ0 h0
  refine JoinData.ext hp ?_ ?_
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.postcomp_p] at hs'
    rw [JoinData.precomp_left_app, JoinData.postcomp_left_app]
    change (join.univ A B).left.app (op ⦋n⦌)
        ⟨(join.univ (join A B) C).left.app (op ⦋n⦌)
          ⟨(join.inl (join A B) C).app (op ⦋n⦌) s, _⟩, _⟩ =
      (join.univ A B).left.app (op ⦋n⦌) ⟨s, hs'⟩
    exact congrArg ((join.univ A B).left.app (op ⦋n⦌))
      (Subtype.ext (join.univ_left_app_inl_app s _))
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.postcomp_p] at hs'
    rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
    let y : (joinFiber (joinAssocLeftP A B C) 1 : SSet.{u}) _⦋n⦌ :=
      ⟨(join.inl (join A B) C).app (op ⦋n⦌) s, hs⟩
    change (join.homEquiv.symm (joinAssocLeftRightData A B C)).app (op ⦋n⦌) y =
      (join.inl B C).app (op ⦋n⦌) ((join.univ A B).right.app (op ⦋n⦌) ⟨s, hs'⟩)
    apply join.objEquiv.injective
    rw [join.homEquiv_symm_app, Equiv.apply_symm_apply]
    have hobj : join.objEquiv ((join.inl B C).app (op ⦋n⦌) ((join.univ A B).right.app (op ⦋n⦌)
        ⟨s, hs'⟩)) =
        (join.homEquiv (join.inl B C)).precomp
          (yonedaEquiv.symm ((join.univ A B).right.app (op ⦋n⦌) ⟨s, hs'⟩)) := by
      rw [join.homEquiv_apply, JoinData.precomp_precomp, yonedaEquiv_symm_comp,
        join.univ_precomp_yonedaEquiv_symm]
    rw [hobj]
    have hpBC : ((joinAssocLeftRightData A B C).precomp (yonedaEquiv.symm y)).p =
        ((join.homEquiv (join.inl B C)).precomp
          (yonedaEquiv.symm ((join.univ A B).right.app (op ⦋n⦌) ⟨s, hs'⟩))).p := by
      apply yonedaEquiv.injective
      rw [JoinData.precomp_p, JoinData.precomp_p, join.homEquiv_p, join.inl_π,
        yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply stdSimplex.ext; intro j
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (join.inl_π (join A B) C) (op ⦋n⦌)) s
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z j) h1
    refine JoinData.ext hpBC ?_ ?_
    · intro ⟨k⟩ x hx hx2
      induction k using SimplexCategory.rec with | _ d =>
      rw [JoinData.precomp_left_app, JoinData.precomp_left_app]
      have hrhs : (join.homEquiv (join.inl B C)).left.app (op ⦋d⦌)
          ⟨(yonedaEquiv.symm ((join.univ A B).right.app (op ⦋n⦌) ⟨s, hs'⟩)).app (op ⦋d⦌) x,
            by rw [JoinData.precomp_p] at hx2; exact hx2⟩ =
          B.map (stdSimplex.objEquiv x).op ((join.univ A B).right.app (op ⦋n⦌) ⟨s, hs'⟩) :=
        (join.homEquiv_inl_left_app _ _).trans (yonedaEquiv_symm_app _ _)
      refine Eq.trans ?_ hrhs.symm
      have hmap_x : ((yonedaEquiv.symm y).app (op ⦋d⦌) x).1 =
          (join.inl (join A B) C).app (op ⦋d⦌) ((join A B).map (stdSimplex.objEquiv x).op s) := by
        rw [yonedaEquiv_symm_app]
        exact (NatTrans.naturality_apply (join.inl (join A B) C) (stdSimplex.objEquiv x).op s).symm
      have hmem_inl : (join.inl (join A B) C).app (op ⦋d⦌)
            ((join A B).map (stdSimplex.objEquiv x).op s) ∈
          (joinFiber (join.univ (join A B) C).p 0).obj (op ⦋d⦌) := by
        rw [join.univ_p, mem_joinFiber_iff]; intro j
        exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z j)
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (join.inl_π (join A B) C) (op ⦋d⦌)) _)
      change (join.univ A B).right.app (op ⦋d⦌)
          ⟨(join.univ (join A B) C).left.app (op ⦋d⦌) ⟨_, _⟩, _⟩ =
        B.map (stdSimplex.objEquiv x).op ((join.univ A B).right.app (op ⦋n⦌) ⟨s, hs'⟩)
      have hsub : (join.univ (join A B) C).left.app (op ⦋d⦌)
          ⟨((yonedaEquiv.symm y).app (op ⦋d⦌) x).1,
            by
              rw [join.univ_p, mem_joinFiber_iff]
              exact (mem_joinFiber_iff _ 0 _).1 hx⟩ =
          (join A B).map (stdSimplex.objEquiv x).op s :=
        (congrArg ((join.univ (join A B) C).left.app (op ⦋d⦌)) (Subtype.ext hmap_x)).trans
          (join.univ_left_app_inl_app _ hmem_inl)
      have hnat := NatTrans.naturality_apply (join.univ A B).right (stdSimplex.objEquiv x).op
        ⟨s, hs'⟩
      exact (congrArg ((join.univ A B).right.app (op ⦋d⦌)) (Subtype.ext hsub)).trans hnat
    · intro ⟨k⟩ x hx hx2
      exfalso
      have h1 := (mem_joinFiber_iff _ 1 x).1 hx2 0
      rw [JoinData.precomp_p, join.homEquiv_p, join.inl_π] at h1
      exact absurd (show (0 : Fin 2) = 1 from h1) (by decide)

lemma inl_comp_joinAssocIso_inv (A B C : SSet.{u}) :
    join.inl A (join B C) ≫ (joinAssocIso A B C).inv =
      join.inl A B ≫ join.inl (join A B) C := by
  rw [Iso.comp_inv_eq, Category.assoc, inl_comp_joinAssocIso_hom, join.inl_map, Category.id_comp]

lemma map_inl_id_comp_joinAssocIso_hom (A B C : SSet.{u}) :
    join.map (join.inl A B) (𝟙 C) ≫ (joinAssocIso A B C).hom =
      join.map (𝟙 A) (join.inr B C) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, ← Category.id_comp (join.map (𝟙 A) (join.inr B C)),
    join.homEquiv_comp_map, join.homEquiv_id]
  have hhom : join.homEquiv (joinAssocIso A B C).hom = joinAssocLeftData A B C :=
    Equiv.apply_symm_apply _ _
  rw [hhom]
  have hp : ((joinAssocLeftData A B C).precomp (join.map (join.inl A B) (𝟙 C))).p =
      ((join.univ A C).postcomp (𝟙 A) (join.inr B C)).p := by
    rw [JoinData.precomp_p, JoinData.postcomp_p, join.univ_p]
    ext ⟨m⟩ s
    induction m using SimplexCategory.rec with | _ n =>
    apply stdSimplex.ext; intro j
    change joinAssocLeftPVal ((join.map (join.inl A B) (𝟙 C)).app (op ⦋n⦌) s) j =
      ((join.π A C).app (op ⦋n⦌) s) j
    have hnat : (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op
        ((join.map (join.inl A B) (𝟙 C)).app (op ⦋n⦌) s) =
        (join.map (join.inl A B) (𝟙 C)).app (op ⦋0⦌)
          ((join A C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s) :=
      (NatTrans.naturality_apply (join.map (join.inl A B) (𝟙 C))
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s).symm
    let v := (join A C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s
    have hπeq : ((join.π (join A B) C).app (op ⦋0⦌)
        ((join.map (join.inl A B) (𝟙 C)).app (op ⦋0⦌) v)) 0 =
        ((join.π A C).app (op ⦋0⦌) v) 0 := by
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (join.map_π (join.inl A B) (𝟙 C)) (op ⦋0⦌)) v
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) h1
    dsimp only [joinAssocLeftPVal]
    simp only [hnat]
    rw [join_π_vertex s j]
    split_ifs with h0
    · have hv0 : v ∈ (joinFiber (join.univ A C).p 0).obj (op ⦋0⦌) :=
        mem_joinFiber_univ_zero_obj₀ (hπeq.symm.trans h0)
      have hleft := univ_left_app_map (join.inl A B) (𝟙 C) v
        (mem_joinFiber_univ_zero_obj₀ h0) hv0
      rw [hleft]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (join.inl_π A B) (op ⦋0⦌))
        ((join.univ A C).left.app (op ⦋0⦌) ⟨v, hv0⟩)
      exact (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) h2).trans (hπeq.symm.trans h0).symm
    · rw [hπeq] at h0
      generalize ((join.π A C).app (op ⦋0⦌) v) 0 = c at h0 ⊢
      fin_cases c
      · exact absurd rfl h0
      · rfl
  refine JoinData.ext hp ?_ ?_
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.postcomp_p] at hs'
    rw [JoinData.precomp_left_app, JoinData.postcomp_left_app]
    have hleft := univ_left_app_map (join.inl A B) (𝟙 C) s
      (mem_joinFiber_univ_zero_of_leftP_zero hs) hs'
    have hmem_inl : (join.inl A B).app (op ⦋n⦌) ((join.univ A C).left.app (op ⦋n⦌) ⟨s, hs'⟩) ∈
        (joinFiber (join.univ A B).p 0).obj (op ⦋n⦌) := by
      rw [join.univ_p, mem_joinFiber_iff]; intro j
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z j)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (join.inl_π A B) (op ⦋n⦌)) _)
    change (join.univ A B).left.app (op ⦋n⦌)
        ⟨(join.univ (join A B) C).left.app (op ⦋n⦌) ⟨_, _⟩, _⟩ =
      (join.univ A C).left.app (op ⦋n⦌) ⟨s, hs'⟩
    exact (congrArg ((join.univ A B).left.app (op ⦋n⦌)) (Subtype.ext hleft)).trans
      (join.univ_left_app_inl_app _ hmem_inl)
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.postcomp_p] at hs'
    rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
    let y : (joinFiber (joinAssocLeftP A B C) 1 : SSet.{u}) _⦋n⦌ :=
      ⟨(join.map (join.inl A B) (𝟙 C)).app (op ⦋n⦌) s, hs⟩
    change (join.homEquiv.symm (joinAssocLeftRightData A B C)).app (op ⦋n⦌) y =
      (join.inr B C).app (op ⦋n⦌) ((join.univ A C).right.app (op ⦋n⦌) ⟨s, hs'⟩)
    apply join.objEquiv.injective
    rw [join.homEquiv_symm_app, Equiv.apply_symm_apply]
    have hobj : join.objEquiv ((join.inr B C).app (op ⦋n⦌) ((join.univ A C).right.app (op ⦋n⦌)
        ⟨s, hs'⟩)) =
        (join.homEquiv (join.inr B C)).precomp
          (yonedaEquiv.symm ((join.univ A C).right.app (op ⦋n⦌) ⟨s, hs'⟩)) := by
      rw [join.homEquiv_apply, JoinData.precomp_precomp, yonedaEquiv_symm_comp,
        join.univ_precomp_yonedaEquiv_symm]
    rw [hobj]
    have hpBC : ((joinAssocLeftRightData A B C).precomp (yonedaEquiv.symm y)).p =
        ((join.homEquiv (join.inr B C)).precomp
          (yonedaEquiv.symm ((join.univ A C).right.app (op ⦋n⦌) ⟨s, hs'⟩))).p := by
      apply yonedaEquiv.injective
      rw [JoinData.precomp_p, JoinData.precomp_p, join.homEquiv_p, join.inr_π,
        yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply stdSimplex.ext; intro j
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (join.map_π (join.inl A B) (𝟙 C)) (op ⦋n⦌)) s
      exact (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z j) h1).trans
        (π_eq_one_of_mem_univ_one hs' j)
    refine JoinData.ext hpBC ?_ ?_
    · intro ⟨k⟩ x hx hx2
      exfalso
      have h1 := (mem_joinFiber_iff _ 0 x).1 hx2 0
      rw [JoinData.precomp_p, join.homEquiv_p, join.inr_π] at h1
      exact absurd (show (1 : Fin 2) = 0 from h1) (by decide)
    · intro ⟨k⟩ x hx hx2
      induction k using SimplexCategory.rec with | _ d =>
      rw [JoinData.precomp_right_app, JoinData.precomp_right_app]
      have hrhs : (join.homEquiv (join.inr B C)).right.app (op ⦋d⦌)
          ⟨(yonedaEquiv.symm ((join.univ A C).right.app (op ⦋n⦌) ⟨s, hs'⟩)).app (op ⦋d⦌) x,
            by rw [JoinData.precomp_p] at hx2; exact hx2⟩ =
          C.map (stdSimplex.objEquiv x).op ((join.univ A C).right.app (op ⦋n⦌) ⟨s, hs'⟩) :=
        (join.homEquiv_inr_right_app _ _).trans (yonedaEquiv_symm_app _ _)
      refine Eq.trans ?_ hrhs.symm
      have hmap_x : ((yonedaEquiv.symm y).app (op ⦋d⦌) x).1 =
          (join.map (join.inl A B) (𝟙 C)).app (op ⦋d⦌)
            ((join A C).map (stdSimplex.objEquiv x).op s) := by
        rw [yonedaEquiv_symm_app]
        exact (NatTrans.naturality_apply (join.map (join.inl A B) (𝟙 C))
          (stdSimplex.objEquiv x).op s).symm
      let sx := (join A C).map (stdSimplex.objEquiv x).op s
      have hsx1 : sx ∈ (joinFiber (join.univ A C).p 1).obj (op ⦋d⦌) :=
        (joinFiber (join.univ A C).p 1).map (stdSimplex.objEquiv x).op hs'
      have hright := univ_right_app_map (join.inl A B) (𝟙 C) sx
        (by
          rw [join.univ_p, mem_joinFiber_iff]; intro j
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app (join.map_π (join.inl A B) (𝟙 C)) (op ⦋d⦌)) sx
          exact (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z j) h1).trans
            (π_eq_one_of_mem_univ_one hsx1 j)) hsx1
      have hnat := NatTrans.naturality_apply (join.univ A C).right (stdSimplex.objEquiv x).op
        ⟨s, hs'⟩
      change (join.univ (join A B) C).right.app (op ⦋d⦌) ⟨_, _⟩ =
        C.map (stdSimplex.objEquiv x).op ((join.univ A C).right.app (op ⦋n⦌) ⟨s, hs'⟩)
      exact (congrArg ((join.univ (join A B) C).right.app (op ⦋d⦌)) (Subtype.ext hmap_x)).trans
        (hright.trans hnat)

lemma map_id_inr_comp_joinAssocIso_inv (A B C : SSet.{u}) :
    join.map (𝟙 A) (join.inr B C) ≫ (joinAssocIso A B C).inv =
      join.map (join.inl A B) (𝟙 C) := by
  rw [Iso.comp_inv_eq, map_inl_id_comp_joinAssocIso_hom]

lemma joinAssocIso_hom_naturality_right {A B C C' : SSet.{u}} (f : C ⟶ C') :
    join.map (𝟙 (join A B)) f ≫ (joinAssocIso A B C').hom =
      (joinAssocIso A B C).hom ≫ join.map (𝟙 A) (join.map (𝟙 B) f) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp_map]
  have hhom : join.homEquiv (joinAssocIso A B C).hom = joinAssocLeftData A B C :=
    Equiv.apply_symm_apply _ _
  have hhom' : join.homEquiv (joinAssocIso A B C').hom = joinAssocLeftData A B C' :=
    Equiv.apply_symm_apply _ _
  rw [hhom, hhom']
  have hp : ((joinAssocLeftData A B C').precomp (join.map (𝟙 (join A B)) f)).p =
      ((joinAssocLeftData A B C).postcomp (𝟙 A) (join.map (𝟙 B) f)).p := by
    rw [JoinData.precomp_p, JoinData.postcomp_p]
    ext ⟨m⟩ s
    induction m using SimplexCategory.rec with | _ n =>
    apply stdSimplex.ext; intro j
    change joinAssocLeftPVal ((join.map (𝟙 (join A B)) f).app (op ⦋n⦌) s) j =
      joinAssocLeftPVal s j
    have hnat : (join (join A B) C').map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op
        ((join.map (𝟙 (join A B)) f).app (op ⦋n⦌) s) =
        (join.map (𝟙 (join A B)) f).app (op ⦋0⦌)
          ((join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s) :=
      (NatTrans.naturality_apply (join.map (𝟙 (join A B)) f)
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s).symm
    let v := (join (join A B) C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s
    have hπeq : ((join.π (join A B) C').app (op ⦋0⦌)
        ((join.map (𝟙 (join A B)) f).app (op ⦋0⦌) v)) 0 =
        ((join.π (join A B) C).app (op ⦋0⦌) v) 0 := by
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (join.map_π (𝟙 (join A B)) f) (op ⦋0⦌)) v
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) h1
    dsimp only [joinAssocLeftPVal]
    simp only [hnat]
    split_ifs with h1 h2 h2
    · have hleft := univ_left_app_map (𝟙 (join A B)) f v
        (mem_joinFiber_univ_zero_obj₀ h1) (mem_joinFiber_univ_zero_obj₀ h2)
      exact congrArg (fun z : (join A B) _⦋0⦌ ↦ ((join.π A B).app (op ⦋0⦌) z) 0) hleft
    · exact absurd (hπeq.symm.trans h1) h2
    · exact absurd (hπeq.trans h2) h1
    · rfl
  refine JoinData.ext hp ?_ ?_
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.postcomp_p] at hs'
    rw [JoinData.precomp_left_app, JoinData.postcomp_left_app]
    have hleft := univ_left_app_map (𝟙 (join A B)) f s
      (mem_joinFiber_univ_zero_of_leftP_zero hs) (mem_joinFiber_univ_zero_of_leftP_zero hs')
    change (join.univ A B).left.app (op ⦋n⦌) ⟨_, _⟩ = (join.univ A B).left.app (op ⦋n⦌) ⟨_, _⟩
    exact congrArg ((join.univ A B).left.app (op ⦋n⦌)) (Subtype.ext hleft)
  · intro ⟨m⟩ s hs hs'
    induction m using SimplexCategory.rec with | _ n =>
    rw [JoinData.postcomp_p] at hs'
    rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
    let yf : (joinFiber (joinAssocLeftP A B C') 1 : SSet.{u}) _⦋n⦌ :=
      ⟨(join.map (𝟙 (join A B)) f).app (op ⦋n⦌) s, hs⟩
    let ys : (joinFiber (joinAssocLeftP A B C) 1 : SSet.{u}) _⦋n⦌ := ⟨s, hs'⟩
    change (join.homEquiv.symm (joinAssocLeftRightData A B C')).app (op ⦋n⦌) yf =
      (join.map (𝟙 B) f).app (op ⦋n⦌)
        ((join.homEquiv.symm (joinAssocLeftRightData A B C)).app (op ⦋n⦌) ys)
    apply join.objEquiv.injective
    rw [join.objEquiv_map_app, join.homEquiv_symm_app, join.homEquiv_symm_app,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hpBC : ((joinAssocLeftRightData A B C').precomp (yonedaEquiv.symm yf)).p =
        (((joinAssocLeftRightData A B C).precomp (yonedaEquiv.symm ys)).postcomp
          (𝟙 B) f).p := by
      apply yonedaEquiv.injective
      rw [JoinData.postcomp_p, JoinData.precomp_p, JoinData.precomp_p,
        yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (join.map_π (𝟙 (join A B)) f) (op ⦋n⦌)) s
    refine JoinData.ext hpBC ?_ ?_
    · intro ⟨k⟩ x hx hx2
      induction k using SimplexCategory.rec with | _ d =>
      rw [JoinData.postcomp_left_app, JoinData.precomp_left_app, JoinData.precomp_left_app]
      have hmap_x : ((yonedaEquiv.symm yf).app (op ⦋d⦌) x).1 =
          (join.map (𝟙 (join A B)) f).app (op ⦋d⦌)
            ((join (join A B) C).map (stdSimplex.objEquiv x).op s) := by
        rw [yonedaEquiv_symm_app]
        exact (NatTrans.naturality_apply (join.map (𝟙 (join A B)) f)
          (stdSimplex.objEquiv x).op s).symm
      let sx := (join (join A B) C).map (stdSimplex.objEquiv x).op s
      have hsx0 : sx ∈ (joinFiber (join.univ (join A B) C).p 0).obj (op ⦋d⦌) := by
        rw [join.univ_p, mem_joinFiber_iff]; intro j
        have h1 := (mem_joinFiber_iff _ 0 x).1 hx2 j
        rw [JoinData.postcomp_p, JoinData.precomp_p] at h1
        change ((join.π (join A B) C).app (op ⦋d⦌)
            ((yonedaEquiv.symm ys).app (op ⦋d⦌) x).1) j = 0 at h1
        rw [yonedaEquiv_symm_app] at h1
        exact h1
      have hleft := univ_left_app_map (𝟙 (join A B)) f sx
        (by
          rw [join.univ_p, mem_joinFiber_iff]; intro j
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app (join.map_π (𝟙 (join A B)) f) (op ⦋d⦌)) sx
          exact (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z j) h1).trans
            (π_eq_zero_of_mem_univ_zero hsx0 j)) hsx0
      have hmap_ys : ((yonedaEquiv.symm ys).app (op ⦋d⦌) x).1 = sx := by
        rw [yonedaEquiv_symm_app]; rfl
      change (join.univ A B).right.app (op ⦋d⦌) ⟨_, _⟩ = (join.univ A B).right.app (op ⦋d⦌) ⟨_, _⟩
      exact congrArg ((join.univ A B).right.app (op ⦋d⦌))
        (Subtype.ext ((congrArg ((join.univ (join A B) C').left.app (op ⦋d⦌))
          (Subtype.ext hmap_x)).trans (hleft.trans
            (congrArg ((join.univ (join A B) C).left.app (op ⦋d⦌)) (Subtype.ext hmap_ys.symm)))))
    · intro ⟨k⟩ x hx hx2
      induction k using SimplexCategory.rec with | _ d =>
      rw [JoinData.postcomp_right_app, JoinData.precomp_right_app, JoinData.precomp_right_app]
      have hmap_x : ((yonedaEquiv.symm yf).app (op ⦋d⦌) x).1 =
          (join.map (𝟙 (join A B)) f).app (op ⦋d⦌)
            ((join (join A B) C).map (stdSimplex.objEquiv x).op s) := by
        rw [yonedaEquiv_symm_app]
        exact (NatTrans.naturality_apply (join.map (𝟙 (join A B)) f)
          (stdSimplex.objEquiv x).op s).symm
      let sx := (join (join A B) C).map (stdSimplex.objEquiv x).op s
      have hsx1 : sx ∈ (joinFiber (join.univ (join A B) C).p 1).obj (op ⦋d⦌) := by
        rw [join.univ_p, mem_joinFiber_iff]; intro j
        have h1 := (mem_joinFiber_iff _ 1 x).1 hx2 j
        rw [JoinData.postcomp_p, JoinData.precomp_p] at h1
        change ((join.π (join A B) C).app (op ⦋d⦌)
            ((yonedaEquiv.symm ys).app (op ⦋d⦌) x).1) j = 1 at h1
        rw [yonedaEquiv_symm_app] at h1
        exact h1
      have hright := univ_right_app_map (𝟙 (join A B)) f sx
        (by
          rw [join.univ_p, mem_joinFiber_iff]; intro j
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app (join.map_π (𝟙 (join A B)) f) (op ⦋d⦌)) sx
          exact (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ z j) h1).trans
            (π_eq_one_of_mem_univ_one hsx1 j)) hsx1
      have hmap_ys : ((yonedaEquiv.symm ys).app (op ⦋d⦌) x).1 = sx := by
        rw [yonedaEquiv_symm_app]; rfl
      change (join.univ (join A B) C').right.app (op ⦋d⦌) ⟨_, _⟩ =
        f.app (op ⦋d⦌) ((join.univ (join A B) C).right.app (op ⦋d⦌) ⟨_, _⟩)
      exact (congrArg ((join.univ (join A B) C').right.app (op ⦋d⦌))
        (Subtype.ext hmap_x)).trans (hright.trans (congrArg (f.app (op ⦋d⦌))
          (congrArg ((join.univ (join A B) C).right.app (op ⦋d⦌)) (Subtype.ext hmap_ys.symm))))

lemma joinAssocIso_inv_naturality_right {A B C C' : SSet.{u}} (f : C ⟶ C') :
    join.map (𝟙 A) (join.map (𝟙 B) f) ≫ (joinAssocIso A B C').inv =
      (joinAssocIso A B C).inv ≫ join.map (𝟙 (join A B)) f := by
  rw [Iso.comp_inv_eq, Category.assoc, joinAssocIso_hom_naturality_right, Iso.inv_hom_id_assoc]

end JoinAssoc

end SSet
