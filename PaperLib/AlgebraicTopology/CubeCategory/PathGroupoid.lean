module

public import PaperLib.AlgebraicTopology.CubeCategory.Reedy

/-!
# Iterated Boundary and Open-Box Sections and Natural Path Combinators

This module constructs iterated boundary and open-box presheaves `IterBoundary` and
`IterOpenBox` on `CategoryTheory.CubeSet`, proves natural section theorems in dimensions
`k ≥ 2` for Kan homotopy sets and `k ≥ 1` for Kan cubical sets, and establishes natural
path inversion, normalized path concatenation, and Kan homotopy `0`-type `2`-cell filling.

## Main declarations

* `CategoryTheory.CubeSet.IterBoundaryObj`, `CategoryTheory.CubeSet.IterBoundary`,
  `CategoryTheory.CubeSet.iterBoundaryMap`, `CategoryTheory.CubeSet.exists_section_iterBoundary`:
  iterated boundary presheaves and natural boundary sections in dimensions `k ≥ 2` for Kan
  homotopy sets.
* `CategoryTheory.CubeSet.IterOpenBoxObj`, `CategoryTheory.CubeSet.IterOpenBox`,
  `CategoryTheory.CubeSet.iterOpenBoxMap`, `CategoryTheory.CubeSet.exists_section_iterOpenBox_rel`,
  `CategoryTheory.CubeSet.exists_section_iterOpenBox`:
  iterated open-box presheaves and natural open-box sections in dimensions `k ≥ 1` for Kan
  cubical sets.
* `CategoryTheory.CubeSet.PathPullback`, `CategoryTheory.CubeSet.pathSymmMap`,
  `CategoryTheory.CubeSet.pathConcatMap`, `CategoryTheory.CubeSet.Homotopy.symm`,
  `CategoryTheory.CubeSet.Homotopy.trans`, `CategoryTheory.CubeSet.Homotopy.trans_refl_right`,
  `CategoryTheory.CubeSet.Homotopy.sqOfEqEndpoints`:
  composable path pullbacks, natural path symmetry, normalized natural path concatenation, and
  natural `2`-cell fillers for parallel homotopies in Kan homotopy sets.
-/

public section

universe u

namespace CategoryTheory

open Opposite

namespace CubeSet

private lemma congr_app_apply {X Y : CubeSet.{u}} {α β : X ⟶ Y} (h : α = β) (m : Cubeᵒᵖ)
    (x : X.obj m) : α.app m x = β.app m x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h m) x

private lemma map_id_op {X : CubeSet.{u}} (c : Cube) (x : X.obj (op c)) :
    X.map (op (𝟙 c)) x = x :=
  ConcreteCategory.congr_hom (X.map_id (op c)) x

private lemma map_comp_op {X : CubeSet.{u}} {a b c : Cube} (f : a ⟶ b) (g : b ⟶ c)
    (x : X.obj (op c)) :
    X.map (op f) (X.map (op g) x) = X.map (op (f ≫ g)) x := by
  rw [← Functor.map_comp_apply]
  rfl

private lemma sumHom_face_face_compat {m q : Nat} {k₁ k₂ : Fin (q + 1)} (hk : k₁ ≤ k₂)
    (ε₁ ε₂ : Bool) :
    Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face q k₁ ε₁) ≫
        Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face (q + 1) k₂.succ ε₂) =
      Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face q k₂ ε₂) ≫
        Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face (q + 1) k₁.castSucc ε₁) := by
  rw [← Cube.sumHom_comp, ← Cube.sumHom_comp, Category.id_comp,
    Cube.face_comp_face hk ε₁ ε₂]

private lemma sumHom_id_face_eqToHom {a b N : Nat} (hN : a + b = N) (i : Fin (b + 1))
    (j : Fin (N + 1)) (hj : j.val = a + i.val) (ε : Bool) :
    Cube.sumHom (𝟙 (Cube.mk a)) (Cube.face b i ε) ≫
        eqToHom (congrArg Cube.mk (by omega : a + (b + 1) = N + 1)) =
      eqToHom (congrArg Cube.mk hN) ≫ Cube.face N j ε := by
  subst hN
  have hj' : j = Fin.natAdd a i := Fin.ext (by simp [hj])
  rw [hj', Cube.sumHom_id_face]
  simp

private lemma sumHom_face_id_eqToHom {a b N : Nat} (hN : a + b = N) (i : Fin (a + 1))
    (j : Fin (N + 1)) (hj : j.val = i.val) (ε : Bool) :
    Cube.sumHom (Cube.face a i ε) (𝟙 (Cube.mk b)) ≫
        eqToHom (congrArg Cube.mk (by omega : (a + 1) + b = N + 1)) =
      eqToHom (congrArg Cube.mk hN) ≫ Cube.face N j ε := by
  subst hN
  have hj' : j = ⟨i.val, by omega⟩ := Fin.ext hj
  rw [hj', ← Cube.sumHom_face_id a b i ε]
  simp

private lemma map_eqToHom_cancel {Y : CubeSet.{u}} {a b : Nat} (h : a = b)
    (y : Y.obj (op (Cube.mk a))) :
    Y.map (op (eqToHom (congrArg Cube.mk h)))
      (Y.map (op (eqToHom (congrArg Cube.mk h.symm))) y) = y := by
  subst h
  simp only [eqToHom_refl]
  rw [map_id_op, map_id_op]

private lemma map_eqToHom_face_left {Y : CubeSet.{u}} {a b q : Nat}
    (h1 : (a + 1) + b = q + 1) (h2 : a + b = q)
    (i : Fin (a + 1)) (k : Fin (q + 1)) (hk : k.val = i.val) (ε : Bool)
    (y : Y.obj (op (Cube.mk ((a + 1) + b)))) :
    Y.map (op (Cube.face q k ε))
        (Y.map (op (eqToHom (congrArg Cube.mk h1.symm))) y) =
      Y.map (op (eqToHom (congrArg Cube.mk h2.symm)))
        (Y.map (op (Cube.sumHom (Cube.face a i ε) (𝟙 (Cube.mk b)))) y) := by
  subst h2
  rw [map_comp_op, map_comp_op]
  refine congrArg (fun φ => Y.map (op φ) y) ?_
  have h := sumHom_face_id_eqToHom (rfl : a + b = a + b) i k hk ε
  simp only [eqToHom_refl, Category.id_comp] at h ⊢
  rw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma map_eqToHom_face_right {Y : CubeSet.{u}} {a b q : Nat}
    (h1 : a + (b + 1) = q + 1) (h2 : a + b = q)
    (j : Fin (b + 1)) (k : Fin (q + 1)) (hk : k.val = a + j.val) (ε : Bool)
    (y : Y.obj (op (Cube.mk (a + (b + 1))))) :
    Y.map (op (Cube.face q k ε))
        (Y.map (op (eqToHom (congrArg Cube.mk h1.symm))) y) =
      Y.map (op (eqToHom (congrArg Cube.mk h2.symm)))
        (Y.map (op (Cube.sumHom (𝟙 (Cube.mk a)) (Cube.face b j ε))) y) := by
  subst h2
  rw [map_comp_op, map_comp_op]
  refine congrArg (fun φ => Y.map (op φ) y) ?_
  have h := sumHom_id_face_eqToHom (rfl : a + b = a + b) j k hk ε
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

/-! ### 1. Iterated Boundary Presheaves and Natural Sections -/

/-- An `m`-cell of the `(r + 1)`-boundary presheaf `IterBoundary r Y` (`∂ P^(r + 1) Y`):
`2 * (r + 1)` compatible `r`-path faces over `[m]`. -/
@[ext]
structure IterBoundaryObj (m r : Nat) (Y : CubeSet.{u}) : Type u where
  /-- The `(r + 1)` pairs of opposite path-coordinate faces. -/
  face : Fin (r + 1) → Bool → Y.obj (op (Cube.mk (m + r)))
  /-- Compatibility of adjacent path-coordinate faces. -/
  compat : ∀ {q : Nat} (hr : r = q + 1) (k₁ k₂ : Fin (q + 1)), k₁ ≤ k₂ → ∀ (ε₁ ε₂ : Bool),
    Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (faceCast hr k₁ ε₁)))
        (face ⟨k₂.val + 1, by omega⟩ ε₂) =
      Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (faceCast hr k₂ ε₂)))
        (face ⟨k₁.val, by omega⟩ ε₁)

/-- The `(r + 1)`-boundary presheaf `IterBoundary r Y : CubeSet.{u}` (`∂ P^(r + 1) Y`). -/
abbrev IterBoundary (r : Nat) (Y : CubeSet.{u}) : CubeSet.{u} where
  obj m := IterBoundaryObj m.unop.dim r Y
  map {m₁ m₂} φ := TypeCat.ofHom fun b =>
    { face := fun i ε => Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk r)))) (b.face i ε)
      compat := fun {q} hr k₁ k₂ hk ε₁ ε₂ => by
        subst hr
        simp only [faceCast_rfl]
        rw [map_comp_op, map_comp_op, ← Cube.sumHom_comp, ← Cube.sumHom_comp,
          Category.id_comp, Category.comp_id]
        have hc := b.compat rfl k₁ k₂ hk ε₁ ε₂
        simp only [faceCast_rfl] at hc
        rw [← Category.id_comp (Cube.face q k₁ ε₁), ← Category.comp_id φ.unop,
          Cube.sumHom_comp, ← map_comp_op, hc, map_comp_op, ← Cube.sumHom_comp,
          Category.comp_id, Category.id_comp, Category.comp_id] }
  map_id m := by
    ext b i ε
    change Y.map (op (Cube.sumHom (𝟙 m.unop) (𝟙 (Cube.mk r)))) (b.face i ε) = b.face i ε
    rw [Cube.sumHom_id, map_id_op]
  map_comp f g := by
    ext b i ε
    change Y.map (op (Cube.sumHom (g.unop ≫ f.unop) (𝟙 (Cube.mk r)))) (b.face i ε) =
      Y.map (op (Cube.sumHom g.unop (𝟙 (Cube.mk r))))
        (Y.map (op (Cube.sumHom f.unop (𝟙 (Cube.mk r)))) (b.face i ε))
    rw [map_comp_op, Cube.sumHom_comp_left]

theorem IterBoundary_obj (r : Nat) (Y : CubeSet.{u}) (m : Cubeᵒᵖ) :
    (IterBoundary r Y).obj m = IterBoundaryObj m.unop.dim r Y := rfl

theorem IterBoundary_map_face (r : Nat) (Y : CubeSet.{u}) {m₁ m₂ : Cubeᵒᵖ} (φ : m₁ ⟶ m₂)
    (b : IterBoundaryObj m₁.unop.dim r Y) (i : Fin (r + 1)) (ε : Bool) :
    ((IterBoundary r Y).map φ b).face i ε =
      Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk r)))) (b.face i ε) := rfl

/-- Canonical restriction morphism `iterBoundaryMap r Y : P^(r + 1) Y ⟶ ∂ P^(r + 1) Y`. -/
@[expose]
def iterBoundaryMap (r : Nat) (Y : CubeSet.{u}) :
    (iterPathSpace (r + 1)).obj Y ⟶ IterBoundary r Y where
  app m := TypeCat.ofHom fun z =>
    { face := fun i ε => Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face r i ε))) z
      compat := fun {q} hr k₁ k₂ hk ε₁ ε₂ => by
        subst hr
        simp only [faceCast_rfl]
        rw [map_comp_op, map_comp_op]
        have hk2 : (⟨k₂.val + 1, by omega⟩ : Fin (q + 2)) = k₂.succ := Fin.ext rfl
        have hk1 : (⟨k₁.val, by omega⟩ : Fin (q + 2)) = k₁.castSucc := Fin.ext rfl
        rw [hk2, hk1, sumHom_face_face_compat hk ε₁ ε₂] }
  naturality m₁ m₂ φ := by
    ext z i ε
    change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m₂.unop.dim)) (Cube.face r i ε)))
        (Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk (r + 1))))) z) =
      Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk r))))
        (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m₁.unop.dim)) (Cube.face r i ε))) z)
    rw [map_comp_op, map_comp_op, ← Cube.sumHom_comp, ← Cube.sumHom_comp,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]

@[simp]
theorem iterBoundaryMap_app_face (r : Nat) (Y : CubeSet.{u}) (m : Cubeᵒᵖ)
    (z : Y.obj (op (Cube.mk (m.unop.dim + (r + 1))))) (i : Fin (r + 1)) (ε : Bool) :
    ((iterBoundaryMap r Y).app m z).face i ε =
      Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face r i ε))) z := rfl

private lemma glue_boundary_step {m' s : Nat} (Y : CubeSet.{u}) [IsHSet Y]
    (b : IterBoundaryObj (m' + 1) (s + 1) Y)
    (f : Boundary m' ((iterPathSpace (s + 2)).obj Y))
    (hmatch : ∀ (i : Fin (m' + 1)) (ε : Bool),
      (iterBoundaryMap (s + 1) Y).app (op (Cube.mk m')) (f.face i ε) =
        (IterBoundary (s + 1) Y).map (op (Cube.face m' i ε)) b) :
    ∃ e : ((iterPathSpace (s + 2)).obj Y).obj (op (Cube.mk (m' + 1))),
      (iterBoundaryMap (s + 1) Y).app (op (Cube.mk (m' + 1))) e = b ∧
        ∀ i ε, ((iterPathSpace (s + 2)).obj Y).map (op (Cube.face m' i ε)) e = f.face i ε := by
  let N := m' + s + 2
  have hNface : (m' + 1) + (s + 1) = N := by omega
  have hNbdry : m' + (s + 2) = N := by omega
  let gface : Fin (N + 1) → Bool → Y.obj (op (Cube.mk N)) := fun j ε =>
    if hj : j.val < m' + 1 then
      Y.map (op (eqToHom (congrArg Cube.mk hNbdry.symm))) (f.face ⟨j.val, hj⟩ ε)
    else
      Y.map (op (eqToHom (congrArg Cube.mk hNface.symm)))
        (b.face ⟨j.val - (m' + 1), by omega⟩ ε)
  have gface_lt : ∀ (j : Fin (N + 1)) (hj : j.val < m' + 1) (ε : Bool),
      gface j ε = Y.map (op (eqToHom (congrArg Cube.mk hNbdry.symm))) (f.face ⟨j.val, hj⟩ ε) := by
    intro j hj ε; dsimp only [gface]; split_ifs; rfl
  have gface_ge : ∀ (j : Fin (N + 1)) (hj : ¬ j.val < m' + 1) (ε : Bool),
      gface j ε = Y.map (op (eqToHom (congrArg Cube.mk hNface.symm)))
        (b.face ⟨j.val - (m' + 1), by omega⟩ ε) := by
    intro j hj ε; dsimp only [gface]; split_ifs; rfl
  have hcompat : ∀ {q : Nat} (hn : (m' + s + 1) + 1 = q + 1) (k₁ k₂ : Fin (q + 1)), k₁ ≤ k₂ →
      ∀ (ε₁ ε₂ : Bool),
      Y.map (op (faceCast hn k₁ ε₁)) (gface ⟨k₂.val + 1, by omega⟩ ε₂) =
        Y.map (op (faceCast hn k₂ ε₂)) (gface ⟨k₁.val, by omega⟩ ε₁) := by
    intro q hn k₁ k₂ hk ε₁ ε₂
    obtain rfl : q = m' + s + 1 := by omega
    simp only [faceCast_rfl]
    by_cases hk2 : k₂.val + 1 < m' + 1
    · have hk1 : k₁.val < m' + 1 := by omega
      rw [gface_lt _ hk2, gface_lt _ hk1]
      rcases m' with _ | r
      · omega
      · have hfc := f.compat rfl ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ hk ε₁ ε₂
        simp only [faceCast_rfl] at hfc
        have h1 := map_eqToHom_face_left (Y := Y) (a := r) (b := s + 2)
          (q := (r + 1) + s + 1) hNbdry (by omega) ⟨k₁.val, by omega⟩ k₁ rfl ε₁
          (f.face ⟨k₂.val + 1, hk2⟩ ε₂)
        have h2 := map_eqToHom_face_left (Y := Y) (a := r) (b := s + 2)
          (q := (r + 1) + s + 1) hNbdry (by omega) ⟨k₂.val, by omega⟩ k₂ rfl ε₂
          (f.face ⟨k₁.val, hk1⟩ ε₁)
        rw [h1, h2]
        exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk (by omega : r + (s + 2) =
          (r + 1) + s + 1).symm)))) hfc
    · by_cases hk1 : k₁.val < m' + 1
      · have hge2 : ¬ (⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val < m' + 1 := hk2
        rw [gface_ge _ hge2, gface_lt _ hk1]
        let i₁ : Fin (m' + 1) := ⟨k₁.val, hk1⟩
        let i₂ : Fin (s + 2) := ⟨k₂.val + 1 - (m' + 1), by omega⟩
        have hm := congrArg (fun z : IterBoundaryObj m' (s + 1) Y => z.face i₂ ε₂) (hmatch i₁ ε₁)
        change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m')) (Cube.face (s + 1) i₂ ε₂)))
            (f.face i₁ ε₁) =
          Y.map (op (Cube.sumHom (Cube.face m' i₁ ε₁) (𝟙 (Cube.mk (s + 1)))))
            (b.face i₂ ε₂) at hm
        have hL := map_eqToHom_face_left (Y := Y) (a := m') (b := s + 1)
          (q := m' + s + 1) hNface (by omega) i₁ k₁ rfl ε₁ (b.face i₂ ε₂)
        have hR := map_eqToHom_face_right (Y := Y) (a := m') (b := s + 1)
          (q := m' + s + 1) hNbdry (by omega) i₂ k₂ (by simp [i₂]; omega) ε₂ (f.face i₁ ε₁)
        rw [hL, hR]
        exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk
          (by omega : m' + (s + 1) = m' + s + 1).symm)))) hm.symm
      · have hge1 : ¬ (⟨k₁.val, by omega⟩ : Fin (N + 1)).val < m' + 1 := hk1
        have hge2 : ¬ (⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val < m' + 1 := hk2
        rw [gface_ge _ hge2, gface_ge _ hge1]
        let j₁ : Fin (s + 1) := ⟨k₁.val - (m' + 1), by omega⟩
        let j₂ : Fin (s + 1) := ⟨k₂.val - (m' + 1), by omega⟩
        have hbc := b.compat rfl j₁ j₂ (by simp [j₁, j₂]; omega) ε₁ ε₂
        simp only [faceCast_rfl] at hbc
        have hj1eq :
            (⟨(⟨k₁.val, by omega⟩ : Fin (N + 1)).val - (m' + 1), by omega⟩ : Fin (s + 2)) =
              ⟨j₁.val, by omega⟩ := Fin.ext rfl
        have hj2eq :
            (⟨(⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val - (m' + 1), by omega⟩ : Fin (s + 2)) =
              ⟨j₂.val + 1, by omega⟩ := Fin.ext (by simp [j₂]; omega)
        rw [hj1eq, hj2eq]
        have h1 := map_eqToHom_face_right (Y := Y) (a := m' + 1) (b := s)
          (q := m' + s + 1) hNface (by omega) ⟨j₁.val, by omega⟩ k₁ (by simp [j₁]; omega) ε₁
          (b.face ⟨j₂.val + 1, by omega⟩ ε₂)
        have h2 := map_eqToHom_face_right (Y := Y) (a := m' + 1) (b := s)
          (q := m' + s + 1) hNface (by omega) ⟨j₂.val, by omega⟩ k₂ (by simp [j₂]; omega) ε₂
          (b.face ⟨j₁.val, by omega⟩ ε₁)
        rw [h1, h2]
        exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk
          (by omega : (m' + 1) + s = m' + s + 1).symm)))) hbc
  obtain ⟨c, hc⟩ := IsHSet.fillBoundary (n := m' + s + 1)
    { face := gface, compat := hcompat }
  let e : ((iterPathSpace (s + 2)).obj Y).obj (op (Cube.mk (m' + 1))) :=
    Y.map (op (eqToHom (congrArg Cube.mk (by omega : (m' + 1) + (s + 2) = N + 1)))) c
  refine ⟨e, ?_, ?_⟩
  · ext i ε
    change Y.map (op (Cube.sumHom (𝟙 (Cube.mk (m' + 1))) (Cube.face (s + 1) i ε))) e = b.face i ε
    dsimp only [e]
    let j : Fin (N + 1) := ⟨(m' + 1) + i.val, by omega⟩
    have hj : ¬ j.val < m' + 1 := by simp [j]
    have hieq : (⟨j.val - (m' + 1), by omega⟩ : Fin (s + 2)) = i := Fin.ext (by simp [j])
    rw [map_comp_op, sumHom_id_face_eqToHom hNface i j (by simp [j]) ε, ← map_comp_op, hc j ε]
    dsimp only
    rw [gface_ge j hj ε, hieq, map_eqToHom_cancel hNface]
  · intro i ε
    change Y.map (op (Cube.sumHom (Cube.face m' i ε) (𝟙 (Cube.mk (s + 2))))) e = f.face i ε
    dsimp only [e]
    let j : Fin (N + 1) := ⟨i.val, by omega⟩
    have hj : j.val < m' + 1 := i.isLt
    have hieq : (⟨j.val, hj⟩ : Fin (m' + 1)) = i := Fin.ext rfl
    rw [map_comp_op, sumHom_face_id_eqToHom hNbdry i j rfl ε, ← map_comp_op, hc j ε]
    dsimp only
    rw [gface_lt j hj ε, hieq, map_eqToHom_cancel hNbdry]

/-- **Boundary Section Theorem (relative normalized form)**: for any Kan homotopy set `Y` and
`s : Nat` (dimension `k = s + 2 ≥ 2`),
`iterBoundaryMap (s + 1) Y : P^(s + 2) Y ⟶ ∂ P^(s + 2) Y` admits a natural section extending
any morphism-closed natural section `s₀` on `P`. -/
theorem exists_section_iterBoundary_rel (s : Nat) (Y : CubeSet.{u}) [IsHSet Y]
    (P : ∀ m : Nat, IterBoundaryObj m (s + 1) Y → Prop)
    (hP : ∀ {m m' : Nat} (φ : Cube.mk m' ⟶ Cube.mk m) (b : IterBoundaryObj m (s + 1) Y),
      P m b → P m' ((IterBoundary (s + 1) Y).map (op φ) b))
    (s₀ : ∀ m : Nat, IterBoundaryObj m (s + 1) Y → Y.obj (op (Cube.mk (m + (s + 2)))))
    (hs₀_sect : ∀ m b, P m b →
      (iterBoundaryMap (s + 1) Y).app (op (Cube.mk m)) (s₀ m b) = b)
    (hs₀_nat : ∀ {m m' : Nat} (φ : Cube.mk m' ⟶ Cube.mk m) (b : IterBoundaryObj m (s + 1) Y),
      P m b →
      ((iterPathSpace (s + 2)).obj Y).map (op φ) (s₀ m b) =
        s₀ m' ((IterBoundary (s + 1) Y).map (op φ) b)) :
    ∃ sec : IterBoundary (s + 1) Y ⟶ (iterPathSpace (s + 2)).obj Y,
      sec ≫ iterBoundaryMap (s + 1) Y = 𝟙 (IterBoundary (s + 1) Y) ∧
        ∀ (m : Nat) (b : IterBoundaryObj m (s + 1) Y),
          P m b → sec.app (op (Cube.mk m)) b = s₀ m b := by
  refine exists_section_of_reedyLift_rel (iterBoundaryMap (s + 1) Y) P hP s₀ hs₀_sect hs₀_nat
    ?_ (fun m' b f hf => glue_boundary_step Y b f (fun i ε => hf i ε))
  intro b
  let B : Boundary (s + 1) Y :=
    { face := fun i ε =>
        Y.map (op (eqToHom (congrArg Cube.mk (by omega : s + 1 = 0 + (s + 1))))) (b.face i ε)
      compat := fun {q} hr k₁ k₂ hk ε₁ ε₂ => by
        have hbc := b.compat hr k₁ k₂ hk ε₁ ε₂
        rw [map_comp_op, map_comp_op]
        have h1 : (faceCast hr k₁ ε₁ ≫
            eqToHom (congrArg Cube.mk (by omega : s + 1 = 0 + (s + 1)))) =
            (eqToHom (congrArg Cube.mk (by omega : q = 0 + q)) ≫
              Cube.sumHom (𝟙 (Cube.mk 0)) (faceCast hr k₁ ε₁)) := by
          obtain rfl : q = s := by omega
          simp only [faceCast_rfl]
          have h := sumHom_id_face_eqToHom (Nat.zero_add q) k₁ k₁ (by simp) ε₁
          have h' := congrArg
            (fun φ => eqToHom (congrArg Cube.mk (Nat.zero_add q).symm) ≫ φ ≫
              eqToHom (congrArg Cube.mk (Nat.zero_add (q + 1)).symm)) h
          simpa using h'.symm
        have h2 : (faceCast hr k₂ ε₂ ≫
            eqToHom (congrArg Cube.mk (by omega : s + 1 = 0 + (s + 1)))) =
            (eqToHom (congrArg Cube.mk (by omega : q = 0 + q)) ≫
              Cube.sumHom (𝟙 (Cube.mk 0)) (faceCast hr k₂ ε₂)) := by
          obtain rfl : q = s := by omega
          simp only [faceCast_rfl]
          have h := sumHom_id_face_eqToHom (Nat.zero_add q) k₂ k₂ (by simp) ε₂
          have h' := congrArg
            (fun φ => eqToHom (congrArg Cube.mk (Nat.zero_add q).symm) ≫ φ ≫
              eqToHom (congrArg Cube.mk (Nat.zero_add (q + 1)).symm)) h
          simpa using h'.symm
        rw [h1, h2, ← map_comp_op, ← map_comp_op, hbc] }
  obtain ⟨c, hc⟩ := IsHSet.fillBoundary B
  refine ⟨Y.map (op (eqToHom (congrArg Cube.mk (by omega : 0 + (s + 2) = s + 2)))) c, ?_⟩
  ext i ε
  change Y.map (op (Cube.sumHom (𝟙 (Cube.mk 0)) (Cube.face (s + 1) i ε)))
      (Y.map (op (eqToHom (congrArg Cube.mk (by omega : 0 + (s + 2) = s + 2)))) c) = b.face i ε
  rw [map_comp_op]
  have hc' := congrArg
    (Y.map (op (eqToHom (congrArg Cube.mk (by omega : 0 + (s + 1) = s + 1))))) (hc i ε)
  dsimp only [B] at hc'; rw [map_comp_op, map_comp_op] at hc'
  simp only [eqToHom_trans, eqToHom_refl] at hc'
  rw [sumHom_id_face_eqToHom (Nat.zero_add (s + 1)) i i (by simp) ε, hc', map_id_op]

/-- **Boundary Section Theorem**: for any Kan homotopy set `Y` and `s : Nat` (dimension
`k = s + 2 ≥ 2`), `iterBoundaryMap (s + 1) Y : P^(s + 2) Y ⟶ ∂ P^(s + 2) Y` admits a
natural section in `CubeSet.{u}`. -/
theorem exists_section_iterBoundary (s : Nat) (Y : CubeSet.{u}) [IsHSet Y] :
    ∃ sec : IterBoundary (s + 1) Y ⟶ (iterPathSpace (s + 2)).obj Y,
      sec ≫ iterBoundaryMap (s + 1) Y = 𝟙 (IterBoundary (s + 1) Y) := by
  obtain ⟨sec, hsec, _⟩ := exists_section_iterBoundary_rel s Y (fun _ _ => False)
    (fun _ _ h => h)
    (fun m b => Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.degen (s + 1) ⟨s + 1, by omega⟩)))
      (b.face 0 false))
    (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)
  exact ⟨sec, hsec⟩

/-! ### 2. Iterated Open-Box Presheaves and Relative Natural Sections -/

/-- An `m`-cell of the open `(r + 1)`-box presheaf `IterOpenBox r j₀ ε₀ Y` (`⊓^(r + 1)_{j₀, ε₀} Y`):
compatible `r`-path faces over `[m]` omitting `(j₀, ε₀)`. -/
@[ext]
structure IterOpenBoxObj (m r : Nat) (j₀ : Fin (r + 1)) (ε₀ : Bool) (Y : CubeSet.{u}) :
    Type u where
  /-- Available `r`-path faces `(i, ε) ≠ (j₀, ε₀)`. -/
  face : ∀ (i : Fin (r + 1)) (ε : Bool), (i, ε) ≠ (j₀, ε₀) → Y.obj (op (Cube.mk (m + r)))
  /-- Compatibility of adjacent path-coordinate faces. -/
  compat : ∀ {q : Nat} (hr : r = q + 1) (k₁ k₂ : Fin (q + 1)), k₁ ≤ k₂ → ∀ (ε₁ ε₂ : Bool)
    (h₁ : (⟨k₁.val, by omega⟩, ε₁) ≠ (j₀, ε₀))
    (h₂ : (⟨k₂.val + 1, by omega⟩, ε₂) ≠ (j₀, ε₀)),
    Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (faceCast hr k₁ ε₁)))
        (face ⟨k₂.val + 1, by omega⟩ ε₂ h₂) =
      Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (faceCast hr k₂ ε₂)))
        (face ⟨k₁.val, by omega⟩ ε₁ h₁)

/-- The open `(r + 1)`-box presheaf `IterOpenBox r j₀ ε₀ Y : CubeSet.{u}`. -/
abbrev IterOpenBox (r : Nat) (j₀ : Fin (r + 1)) (ε₀ : Bool) (Y : CubeSet.{u}) : CubeSet.{u} where
  obj m := IterOpenBoxObj m.unop.dim r j₀ ε₀ Y
  map {m₁ m₂} φ := TypeCat.ofHom fun b =>
    { face := fun i ε h => Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk r)))) (b.face i ε h)
      compat := fun {q} hr k₁ k₂ hk ε₁ ε₂ h₁ h₂ => by
        subst hr
        simp only [faceCast_rfl]
        rw [map_comp_op, map_comp_op, ← Cube.sumHom_comp, ← Cube.sumHom_comp,
          Category.id_comp, Category.comp_id]
        have hc := b.compat rfl k₁ k₂ hk ε₁ ε₂ h₁ h₂
        simp only [faceCast_rfl] at hc
        rw [← Category.id_comp (Cube.face q k₁ ε₁), ← Category.comp_id φ.unop,
          Cube.sumHom_comp, ← map_comp_op, hc, map_comp_op, ← Cube.sumHom_comp,
          Category.comp_id, Category.id_comp, Category.comp_id] }
  map_id m := by
    ext b i ε h
    change Y.map (op (Cube.sumHom (𝟙 m.unop) (𝟙 (Cube.mk r)))) (b.face i ε h) = b.face i ε h
    rw [Cube.sumHom_id, map_id_op]
  map_comp f g := by
    ext b i ε h
    change Y.map (op (Cube.sumHom (g.unop ≫ f.unop) (𝟙 (Cube.mk r)))) (b.face i ε h) =
      Y.map (op (Cube.sumHom g.unop (𝟙 (Cube.mk r))))
        (Y.map (op (Cube.sumHom f.unop (𝟙 (Cube.mk r)))) (b.face i ε h))
    rw [map_comp_op, Cube.sumHom_comp_left]

theorem IterOpenBox_obj (r : Nat) (j₀ : Fin (r + 1)) (ε₀ : Bool) (Y : CubeSet.{u}) (m : Cubeᵒᵖ) :
    (IterOpenBox r j₀ ε₀ Y).obj m = IterOpenBoxObj m.unop.dim r j₀ ε₀ Y := rfl

theorem IterOpenBox_map_face (r : Nat) (j₀ : Fin (r + 1)) (ε₀ : Bool) (Y : CubeSet.{u})
    {m₁ m₂ : Cubeᵒᵖ} (φ : m₁ ⟶ m₂) (b : IterOpenBoxObj m₁.unop.dim r j₀ ε₀ Y)
    (i : Fin (r + 1)) (ε : Bool) (h : (i, ε) ≠ (j₀, ε₀)) :
    ((IterOpenBox r j₀ ε₀ Y).map φ b).face i ε h =
      Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk r)))) (b.face i ε h) := rfl

/-- Canonical restriction morphism
`iterOpenBoxMap r j₀ ε₀ Y : P^(r + 1) Y ⟶ ⊓^(r + 1)_{j₀, ε₀} Y`. -/
@[expose]
def iterOpenBoxMap (r : Nat) (j₀ : Fin (r + 1)) (ε₀ : Bool) (Y : CubeSet.{u}) :
    (iterPathSpace (r + 1)).obj Y ⟶ IterOpenBox r j₀ ε₀ Y where
  app m := TypeCat.ofHom fun z =>
    { face := fun i ε _ => Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face r i ε))) z
      compat := fun {q} hr k₁ k₂ hk ε₁ ε₂ _ _ => by
        subst hr
        simp only [faceCast_rfl]
        rw [map_comp_op, map_comp_op]
        have hk2 : (⟨k₂.val + 1, by omega⟩ : Fin (q + 2)) = k₂.succ := Fin.ext rfl
        have hk1 : (⟨k₁.val, by omega⟩ : Fin (q + 2)) = k₁.castSucc := Fin.ext rfl
        rw [hk2, hk1, sumHom_face_face_compat hk ε₁ ε₂] }
  naturality m₁ m₂ φ := by
    ext z i ε h
    change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m₂.unop.dim)) (Cube.face r i ε)))
        (Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk (r + 1))))) z) =
      Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk r))))
        (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m₁.unop.dim)) (Cube.face r i ε))) z)
    rw [map_comp_op, map_comp_op, ← Cube.sumHom_comp, ← Cube.sumHom_comp,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]

@[simp]
theorem iterOpenBoxMap_app_face (r : Nat) (j₀ : Fin (r + 1)) (ε₀ : Bool) (Y : CubeSet.{u})
    (m : Cubeᵒᵖ) (z : Y.obj (op (Cube.mk (m.unop.dim + (r + 1)))))
    (i : Fin (r + 1)) (ε : Bool) (h : (i, ε) ≠ (j₀, ε₀)) :
    ((iterOpenBoxMap r j₀ ε₀ Y).app m z).face i ε h =
      Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face r i ε))) z := rfl

private lemma iterOpenBoxObj_face_congr {m r : Nat} {j₀ : Fin (r + 1)} {ε₀ : Bool}
    {Y : CubeSet.{u}} (b : IterOpenBoxObj m r j₀ ε₀ Y) {i₁ i₂ : Fin (r + 1)} (hi : i₁ = i₂)
    (ε : Bool) (h₁ : (i₁, ε) ≠ (j₀, ε₀)) (h₂ : (i₂, ε) ≠ (j₀, ε₀)) :
    b.face i₁ ε h₁ = b.face i₂ ε h₂ := by
  subst hi; rfl

private lemma glue_openBox_step {m' r : Nat} (j₀ : Fin (r + 1)) (ε₀ : Bool)
    (Y : CubeSet.{u}) [IsKan Y]
    (b : IterOpenBoxObj (m' + 1) r j₀ ε₀ Y)
    (f : Boundary m' ((iterPathSpace (r + 1)).obj Y))
    (hmatch : ∀ (i : Fin (m' + 1)) (ε : Bool),
      (iterOpenBoxMap r j₀ ε₀ Y).app (op (Cube.mk m')) (f.face i ε) =
        (IterOpenBox r j₀ ε₀ Y).map (op (Cube.face m' i ε)) b) :
    ∃ e : ((iterPathSpace (r + 1)).obj Y).obj (op (Cube.mk (m' + 1))),
      (iterOpenBoxMap r j₀ ε₀ Y).app (op (Cube.mk (m' + 1))) e = b ∧
        ∀ i ε, ((iterPathSpace (r + 1)).obj Y).map (op (Cube.face m' i ε)) e = f.face i ε := by
  let N := m' + r + 1
  have hNface : (m' + 1) + r = N := by omega
  have hNbdry : m' + (r + 1) = N := by omega
  let i₀ : Fin (N + 1) := ⟨(m' + 1) + j₀.val, by omega⟩
  let gface : ∀ (j : Fin (N + 1)) (ε : Bool), (j, ε) ≠ (i₀, ε₀) → Y.obj (op (Cube.mk N)) :=
    fun j ε hjne =>
      if hj : j.val < m' + 1 then
        Y.map (op (eqToHom (congrArg Cube.mk hNbdry.symm))) (f.face ⟨j.val, hj⟩ ε)
      else
        have hne' : ((⟨j.val - (m' + 1), by omega⟩ : Fin (r + 1)), ε) ≠ (j₀, ε₀) := by
          intro heq; apply hjne
          obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp heq
          exact Prod.ext (Fin.ext (by simp [i₀]; have := congrArg Fin.val h1; simp at this; omega))
            rfl
        Y.map (op (eqToHom (congrArg Cube.mk hNface.symm)))
          (b.face ⟨j.val - (m' + 1), by omega⟩ ε hne')
  have gface_lt : ∀ (j : Fin (N + 1)) (hj : j.val < m' + 1) (ε : Bool)
      (hjne : (j, ε) ≠ (i₀, ε₀)),
      gface j ε hjne =
        Y.map (op (eqToHom (congrArg Cube.mk hNbdry.symm))) (f.face ⟨j.val, hj⟩ ε) := by
    intro j hj ε _; dsimp only [gface]; split_ifs; rfl
  have gface_ge : ∀ (j : Fin (N + 1)) (hj : ¬ j.val < m' + 1) (ε : Bool)
      (hjne : (j, ε) ≠ (i₀, ε₀))
      (hne' : ((⟨j.val - (m' + 1), by omega⟩ : Fin (r + 1)), ε) ≠ (j₀, ε₀)),
      gface j ε hjne =
        Y.map (op (eqToHom (congrArg Cube.mk hNface.symm)))
          (b.face ⟨j.val - (m' + 1), by omega⟩ ε hne') := by
    intro j hj ε _ _; dsimp only [gface]; split_ifs; rfl
  have hcompat : ∀ {q : Nat} (hn : N = q + 1) (k₁ k₂ : Fin (q + 1)), k₁ ≤ k₂ →
      ∀ (ε₁ ε₂ : Bool)
      (h₁ : (⟨k₁.val, by omega⟩, ε₁) ≠ (i₀, ε₀))
      (h₂ : (⟨k₂.val + 1, by omega⟩, ε₂) ≠ (i₀, ε₀)),
      Y.map (op (faceCast hn k₁ ε₁)) (gface ⟨k₂.val + 1, by omega⟩ ε₂ h₂) =
        Y.map (op (faceCast hn k₂ ε₂)) (gface ⟨k₁.val, by omega⟩ ε₁ h₁) := by
    intro q hn k₁ k₂ hk ε₁ ε₂ h₁ h₂
    obtain rfl : q = m' + r := by omega
    simp only [faceCast_rfl]
    by_cases hk2 : k₂.val + 1 < m' + 1
    · have hk1 : k₁.val < m' + 1 := by omega
      rw [gface_lt _ hk2, gface_lt _ hk1]
      rcases m' with _ | s
      · omega
      · have hfc := f.compat rfl ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ hk ε₁ ε₂
        simp only [faceCast_rfl] at hfc
        have h1 := map_eqToHom_face_left (Y := Y) (a := s) (b := r + 1)
          (q := (s + 1) + r) hNbdry (by omega) ⟨k₁.val, by omega⟩ k₁ rfl ε₁
          (f.face ⟨k₂.val + 1, hk2⟩ ε₂)
        have h2 := map_eqToHom_face_left (Y := Y) (a := s) (b := r + 1)
          (q := (s + 1) + r) hNbdry (by omega) ⟨k₂.val, by omega⟩ k₂ rfl ε₂
          (f.face ⟨k₁.val, hk1⟩ ε₁)
        rw [h1, h2]
        exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk (by omega : s + (r + 1) =
          (s + 1) + r).symm)))) hfc
    · by_cases hk1 : k₁.val < m' + 1
      · have hge2 : ¬ (⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val < m' + 1 := hk2
        let i₁ : Fin (m' + 1) := ⟨k₁.val, hk1⟩
        let i₂ : Fin (r + 1) := ⟨k₂.val + 1 - (m' + 1), by omega⟩
        have hne2 : (i₂, ε₂) ≠ (j₀, ε₀) := by
          intro heq; apply h₂
          obtain ⟨h1', rfl⟩ := Prod.ext_iff.mp heq
          exact Prod.ext
            (Fin.ext (by simp [i₀]; have := congrArg Fin.val h1'; simp [i₂] at this; omega))
            rfl
        rw [gface_ge _ hge2 ε₂ h₂ hne2, gface_lt _ hk1]
        have hm := congrArg (fun z : IterOpenBoxObj m' r j₀ ε₀ Y => z.face i₂ ε₂ hne2)
          (hmatch i₁ ε₁)
        change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m')) (Cube.face r i₂ ε₂))) (f.face i₁ ε₁) =
          Y.map (op (Cube.sumHom (Cube.face m' i₁ ε₁) (𝟙 (Cube.mk r)))) (b.face i₂ ε₂ hne2) at hm
        have hL := map_eqToHom_face_left (Y := Y) (a := m') (b := r) (q := m' + r)
          hNface rfl i₁ k₁ rfl ε₁ (b.face i₂ ε₂ hne2)
        have hR := map_eqToHom_face_right (Y := Y) (a := m') (b := r) (q := m' + r)
          hNbdry rfl i₂ k₂ (by simp [i₂]; omega) ε₂ (f.face i₁ ε₁)
        rw [hL, hR]
        exact congrArg (Y.map (op (eqToHom rfl))) hm.symm
      · rcases r with _ | s
        · omega
        · have hge1 : ¬ (⟨k₁.val, by omega⟩ : Fin (N + 1)).val < m' + 1 := hk1
          have hge2 : ¬ (⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val < m' + 1 := hk2
          let j₁ : Fin (s + 1) := ⟨k₁.val - (m' + 1), by omega⟩
          let j₂ : Fin (s + 1) := ⟨k₂.val - (m' + 1), by omega⟩
          have hne1 : ((⟨j₁.val, by omega⟩ : Fin (s + 2)), ε₁) ≠ (j₀, ε₀) := by
            intro heq; apply h₁
            obtain ⟨h1', rfl⟩ := Prod.ext_iff.mp heq
            exact Prod.ext
              (Fin.ext (by simp [i₀]; have := congrArg Fin.val h1'; simp [j₁] at this; omega))
              rfl
          have hne2 : ((⟨j₂.val + 1, by omega⟩ : Fin (s + 2)), ε₂) ≠ (j₀, ε₀) := by
            intro heq; apply h₂
            obtain ⟨h1', rfl⟩ := Prod.ext_iff.mp heq
            exact Prod.ext
              (Fin.ext (by simp [i₀]; have := congrArg Fin.val h1'; simp [j₂] at this; omega))
              rfl
          have hne1' :
              ((⟨(⟨k₁.val, by omega⟩ : Fin (N + 1)).val - (m' + 1), by omega⟩ : Fin (s + 2)),
                ε₁) ≠ (j₀, ε₀) := by simpa [j₁] using hne1
          have hne2' :
              ((⟨(⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val - (m' + 1), by omega⟩ : Fin (s + 2)),
                ε₂) ≠ (j₀, ε₀) := by
            have heqidx :
                (⟨(⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val - (m' + 1), by omega⟩ : Fin (s + 2)) =
                  ⟨j₂.val + 1, by omega⟩ := Fin.ext (by simp [j₂]; omega)
            rw [heqidx]; exact hne2
          rw [gface_ge _ hge2 ε₂ h₂ hne2', gface_ge _ hge1 ε₁ h₁ hne1']
          have hbc := b.compat rfl j₁ j₂ (by simp [j₁, j₂]; omega) ε₁ ε₂ hne1 hne2
          simp only [faceCast_rfl] at hbc
          have hj1eq :
              b.face ⟨(⟨k₁.val, by omega⟩ : Fin (N + 1)).val - (m' + 1), by omega⟩ ε₁ hne1' =
                b.face ⟨j₁.val, by omega⟩ ε₁ hne1 :=
            iterOpenBoxObj_face_congr b (Fin.ext rfl) ε₁ hne1' hne1
          have hj2eq :
              b.face ⟨(⟨k₂.val + 1, by omega⟩ : Fin (N + 1)).val - (m' + 1), by omega⟩ ε₂ hne2' =
                b.face ⟨j₂.val + 1, by omega⟩ ε₂ hne2 :=
            iterOpenBoxObj_face_congr b (Fin.ext (by simp [j₂]; omega)) ε₂ hne2' hne2
          rw [hj1eq, hj2eq]
          have h1 := map_eqToHom_face_right (Y := Y) (a := m' + 1) (b := s)
            (q := m' + (s + 1)) hNface (by omega) ⟨j₁.val, by omega⟩ k₁ (by simp [j₁]; omega) ε₁
            (b.face ⟨j₂.val + 1, by omega⟩ ε₂ hne2)
          have h2 := map_eqToHom_face_right (Y := Y) (a := m' + 1) (b := s)
            (q := m' + (s + 1)) hNface (by omega) ⟨j₂.val, by omega⟩ k₂ (by simp [j₂]; omega) ε₂
            (b.face ⟨j₁.val, by omega⟩ ε₁ hne1)
          rw [h1, h2]
          exact congrArg (Y.map (op (eqToHom (congrArg Cube.mk
            (by omega : (m' + 1) + s = m' + (s + 1)).symm)))) hbc
  obtain ⟨c, hc⟩ := IsKan.fill (n := N) (i₀ := i₀) (ε₀ := ε₀)
    { face := gface, compat := hcompat }
  let e : ((iterPathSpace (r + 1)).obj Y).obj (op (Cube.mk (m' + 1))) :=
    Y.map (op (eqToHom (congrArg Cube.mk (by omega : (m' + 1) + (r + 1) = N + 1)))) c
  refine ⟨e, ?_, ?_⟩
  · ext i ε h
    change Y.map (op (Cube.sumHom (𝟙 (Cube.mk (m' + 1))) (Cube.face r i ε))) e = b.face i ε h
    dsimp only [e]
    let j : Fin (N + 1) := ⟨(m' + 1) + i.val, by omega⟩
    have hj : ¬ j.val < m' + 1 := by simp [j]
    have hjne : (j, ε) ≠ (i₀, ε₀) := by
      intro heq; apply h
      obtain ⟨h1', rfl⟩ := Prod.ext_iff.mp heq
      exact Prod.ext (Fin.ext (by have := congrArg Fin.val h1'; simp [j, i₀] at this; omega)) rfl
    have hieq : (⟨j.val - (m' + 1), by omega⟩ : Fin (r + 1)) = i := Fin.ext (by simp [j])
    have hne' : ((⟨j.val - (m' + 1), by omega⟩ : Fin (r + 1)), ε) ≠ (j₀, ε₀) :=
      fun heq => h (Prod.ext (hieq.symm.trans (Prod.ext_iff.mp heq).1) (Prod.ext_iff.mp heq).2)
    have hge := gface_ge j hj ε hjne hne'
    have hfaceeq : b.face ⟨j.val - (m' + 1), by omega⟩ ε hne' = b.face i ε h :=
      iterOpenBoxObj_face_congr b hieq ε hne' h
    rw [map_comp_op, sumHom_id_face_eqToHom hNface i j (by simp [j]) ε, ← map_comp_op,
      hc j ε hjne]
    dsimp only
    rw [hge, hfaceeq, map_eqToHom_cancel hNface]
  · intro i ε
    change Y.map (op (Cube.sumHom (Cube.face m' i ε) (𝟙 (Cube.mk (r + 1))))) e = f.face i ε
    dsimp only [e]
    let j : Fin (N + 1) := ⟨i.val, by omega⟩
    have hj : j.val < m' + 1 := i.isLt
    have hjne : (j, ε) ≠ (i₀, ε₀) := by
      intro heq
      have := congrArg Fin.val (Prod.ext_iff.mp heq).1
      simp [j, i₀] at this
      omega
    have hlt := gface_lt j hj ε hjne
    have hieq : (⟨j.val, hj⟩ : Fin (m' + 1)) = i := Fin.ext rfl
    rw [map_comp_op, sumHom_face_id_eqToHom hNbdry i j rfl ε, ← map_comp_op, hc j ε hjne]
    dsimp only
    rw [hlt, hieq, map_eqToHom_cancel hNbdry]

/-- **Open-Box Section Theorem (relative normalized form)**: for any Kan cubical set `Y` and
`r : Nat` (dimension `k = r + 1 ≥ 1`),
`iterOpenBoxMap r j₀ ε₀ Y : P^(r + 1) Y ⟶ ⊓^(r + 1)_{j₀, ε₀} Y`
admits a natural section extending any morphism-closed natural section `s₀` on `P`. -/
theorem exists_section_iterOpenBox_rel (r : Nat) (j₀ : Fin (r + 1)) (ε₀ : Bool)
    (Y : CubeSet.{u}) [IsKan Y]
    (P : ∀ m : Nat, IterOpenBoxObj m r j₀ ε₀ Y → Prop)
    (hP : ∀ {m m' : Nat} (φ : Cube.mk m' ⟶ Cube.mk m) (b : IterOpenBoxObj m r j₀ ε₀ Y),
      P m b → P m' ((IterOpenBox r j₀ ε₀ Y).map (op φ) b))
    (s₀ : ∀ m : Nat, IterOpenBoxObj m r j₀ ε₀ Y → Y.obj (op (Cube.mk (m + (r + 1)))))
    (hs₀_sect : ∀ m b, P m b →
      (iterOpenBoxMap r j₀ ε₀ Y).app (op (Cube.mk m)) (s₀ m b) = b)
    (hs₀_nat : ∀ {m m' : Nat} (φ : Cube.mk m' ⟶ Cube.mk m) (b : IterOpenBoxObj m r j₀ ε₀ Y),
      P m b →
      ((iterPathSpace (r + 1)).obj Y).map (op φ) (s₀ m b) =
        s₀ m' ((IterOpenBox r j₀ ε₀ Y).map (op φ) b)) :
    ∃ sec : IterOpenBox r j₀ ε₀ Y ⟶ (iterPathSpace (r + 1)).obj Y,
      sec ≫ iterOpenBoxMap r j₀ ε₀ Y = 𝟙 (IterOpenBox r j₀ ε₀ Y) ∧
        ∀ (m : Nat) (b : IterOpenBoxObj m r j₀ ε₀ Y),
          P m b → sec.app (op (Cube.mk m)) b = s₀ m b := by
  refine exists_section_of_reedyLift_rel (iterOpenBoxMap r j₀ ε₀ Y) P hP s₀ hs₀_sect hs₀_nat
    ?_ (fun m' b f hf => glue_openBox_step j₀ ε₀ Y b f (fun i ε => hf i ε))
  intro b
  let B : OpenBox r j₀ ε₀ Y :=
    { face := fun i ε h =>
        Y.map (op (eqToHom (congrArg Cube.mk (by omega : r = 0 + r)))) (b.face i ε h)
      compat := fun {q} hr k₁ k₂ hk ε₁ ε₂ h₁ h₂ => by
        have hbc := b.compat hr k₁ k₂ hk ε₁ ε₂ h₁ h₂
        rw [map_comp_op, map_comp_op]
        have h1 : (faceCast hr k₁ ε₁ ≫
            eqToHom (congrArg Cube.mk (by omega : r = 0 + r))) =
            (eqToHom (congrArg Cube.mk (by omega : q = 0 + q)) ≫
              Cube.sumHom (𝟙 (Cube.mk 0)) (faceCast hr k₁ ε₁)) := by
          subst hr
          simp only [faceCast_rfl]
          have h := sumHom_id_face_eqToHom (Nat.zero_add q) k₁ k₁ (by simp) ε₁
          have h' := congrArg
            (fun φ => eqToHom (congrArg Cube.mk (Nat.zero_add q).symm) ≫ φ ≫
              eqToHom (congrArg Cube.mk (Nat.zero_add (q + 1)).symm)) h
          simpa using h'.symm
        have h2 : (faceCast hr k₂ ε₂ ≫
            eqToHom (congrArg Cube.mk (by omega : r = 0 + r))) =
            (eqToHom (congrArg Cube.mk (by omega : q = 0 + q)) ≫
              Cube.sumHom (𝟙 (Cube.mk 0)) (faceCast hr k₂ ε₂)) := by
          subst hr
          simp only [faceCast_rfl]
          have h := sumHom_id_face_eqToHom (Nat.zero_add q) k₂ k₂ (by simp) ε₂
          have h' := congrArg
            (fun φ => eqToHom (congrArg Cube.mk (Nat.zero_add q).symm) ≫ φ ≫
              eqToHom (congrArg Cube.mk (Nat.zero_add (q + 1)).symm)) h
          simpa using h'.symm
        rw [h1, h2, ← map_comp_op, ← map_comp_op, hbc] }
  obtain ⟨c, hc⟩ := IsKan.fill B
  refine ⟨Y.map (op (eqToHom (congrArg Cube.mk (by omega : 0 + (r + 1) = r + 1)))) c, ?_⟩
  ext i ε h
  change Y.map (op (Cube.sumHom (𝟙 (Cube.mk 0)) (Cube.face r i ε)))
      (Y.map (op (eqToHom (congrArg Cube.mk (by omega : 0 + (r + 1) = r + 1)))) c) =
    b.face i ε h
  rw [map_comp_op]
  have hc' := congrArg
    (Y.map (op (eqToHom (congrArg Cube.mk (by omega : 0 + r = r))))) (hc i ε h)
  dsimp only [B] at hc'; rw [map_comp_op, map_comp_op] at hc'
  simp only [eqToHom_trans, eqToHom_refl] at hc'
  rw [sumHom_id_face_eqToHom (Nat.zero_add r) i i (by simp) ε, hc', map_id_op]

/-- **Open-Box Section Theorem**: for any Kan cubical set `Y` and `r : Nat`,
`iterOpenBoxMap r j₀ ε₀ Y : P^(r + 1) Y ⟶ ⊓^(r + 1)_{j₀, ε₀} Y` admits a natural section. -/
theorem exists_section_iterOpenBox (r : Nat) (j₀ : Fin (r + 1)) (ε₀ : Bool)
    (Y : CubeSet.{u}) [IsKan Y] :
    ∃ sec : IterOpenBox r j₀ ε₀ Y ⟶ (iterPathSpace (r + 1)).obj Y,
      sec ≫ iterOpenBoxMap r j₀ ε₀ Y = 𝟙 (IterOpenBox r j₀ ε₀ Y) := by
  have hne : ∀ ε₀ : Bool, (j₀, !ε₀) ≠ (j₀, ε₀) := by intro b; cases b <;> simp
  obtain ⟨sec, hsec, _⟩ := exists_section_iterOpenBox_rel r j₀ ε₀ Y (fun _ _ => False)
    (fun _ _ h => h)
    (fun m b => Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.degen r ⟨r, Nat.lt_succ_self r⟩)))
      (b.face j₀ (!ε₀) (hne ε₀)))
    (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)
  exact ⟨sec, hsec⟩

/-! ### 3. Natural Path Inversion, Normalized Concatenation, and Homotopy `2`-Cells -/

/-- An `m`-cell of `PathPullback Y` (`P Y ×_{d₁, d₀} P Y`): a composable pair of `m`-families
of paths in `Y` whose middle endpoints strictly coincide. -/
@[ext]
structure PathPullbackObj (m : Cubeᵒᵖ) (Y : CubeSet.{u}) : Type u where
  /-- First path family. -/
  fst : (pathSpace.obj Y).obj m
  /-- Second path family. -/
  snd : (pathSpace.obj Y).obj m
  /-- Endpoint matching `d₁(fst) = d₀(snd)`. -/
  match_endpoints : (d₁ Y).app m fst = (d₀ Y).app m snd

/-- The fiber product `P Y ×_{d₁, Y, d₀} P Y` of composable path families in `CubeSet.{u}`. -/
abbrev PathPullback (Y : CubeSet.{u}) : CubeSet.{u} where
  obj m := PathPullbackObj m Y
  map {m₁ m₂} φ := TypeCat.ofHom fun p =>
    { fst := (pathSpace.obj Y).map φ p.fst
      snd := (pathSpace.obj Y).map φ p.snd
      match_endpoints := by
        have h1 := ConcreteCategory.congr_hom ((d₁ Y).naturality φ) p.fst
        have h0 := ConcreteCategory.congr_hom ((d₀ Y).naturality φ) p.snd
        exact h1.trans ((congrArg (Y.map φ) p.match_endpoints).trans h0.symm) }
  map_id m := by
    ext p
    · exact ConcreteCategory.congr_hom ((pathSpace.obj Y).map_id m) p.fst
    · exact ConcreteCategory.congr_hom ((pathSpace.obj Y).map_id m) p.snd
  map_comp f g := by
    ext p
    · exact ConcreteCategory.congr_hom ((pathSpace.obj Y).map_comp f g) p.fst
    · exact ConcreteCategory.congr_hom ((pathSpace.obj Y).map_comp f g) p.snd

theorem PathPullback_obj (Y : CubeSet.{u}) (m : Cubeᵒᵖ) :
    (PathPullback Y).obj m = PathPullbackObj m Y := rfl

/-- First projection `pathPullbackFst Y : P Y ×_{d₁, d₀} P Y ⟶ P Y`. -/
@[expose]
def pathPullbackFst (Y : CubeSet.{u}) : PathPullback Y ⟶ pathSpace.obj Y where
  app _ := TypeCat.ofHom PathPullbackObj.fst
  naturality _ _ _ := rfl

/-- Second projection `pathPullbackSnd Y : P Y ×_{d₁, d₀} P Y ⟶ P Y`. -/
@[expose]
def pathPullbackSnd (Y : CubeSet.{u}) : PathPullback Y ⟶ pathSpace.obj Y where
  app _ := TypeCat.ofHom PathPullbackObj.snd
  naturality _ _ _ := rfl

/-- Universal pairing into `PathPullback Y` from `f, g : X ⟶ P Y` with `f ≫ d₁ Y = g ≫ d₀ Y`. -/
@[expose]
def pathPullbackLift {X Y : CubeSet.{u}} (f g : X ⟶ pathSpace.obj Y)
    (h : f ≫ d₁ Y = g ≫ d₀ Y) : X ⟶ PathPullback Y where
  app m := TypeCat.ofHom fun x =>
    { fst := f.app m x
      snd := g.app m x
      match_endpoints := ConcreteCategory.congr_hom (NatTrans.congr_app h m) x }
  naturality m₁ m₂ φ := by
    ext x
    · exact ConcreteCategory.congr_hom (f.naturality φ) x
    · exact ConcreteCategory.congr_hom (g.naturality φ) x

@[simp]
theorem pathPullbackLift_fst {X Y : CubeSet.{u}} (f g : X ⟶ pathSpace.obj Y)
    (h : f ≫ d₁ Y = g ≫ d₀ Y) :
    pathPullbackLift f g h ≫ pathPullbackFst Y = f := rfl

@[simp]
theorem pathPullbackLift_snd {X Y : CubeSet.{u}} (f g : X ⟶ pathSpace.obj Y)
    (h : f ≫ d₁ Y = g ≫ d₀ Y) :
    pathPullbackLift f g h ≫ pathPullbackSnd Y = g := rfl

private lemma d₀_app_eq_sumHom {Y : CubeSet.{u}} (m : Cubeᵒᵖ)
    (p : (pathSpace.obj Y).obj m) :
    (d₀ Y).app m p =
      Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false))) p := by
  have h : Cube.face m.unop.dim (Fin.last m.unop.dim) false =
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false) := by
    rw [Cube.sumHom_id_face]
    rfl
  exact congrArg (fun φ => Y.map φ.op p) h

private lemma d₁_app_eq_sumHom {Y : CubeSet.{u}} (m : Cubeᵒᵖ)
    (p : (pathSpace.obj Y).obj m) :
    (d₁ Y).app m p =
      Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true))) p := by
  have h : Cube.face m.unop.dim (Fin.last m.unop.dim) true =
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true) := by
    rw [Cube.sumHom_id_face]
    rfl
  exact congrArg (fun φ => Y.map φ.op p) h

private lemma reflMap_app_eq_sumHom {Y : CubeSet.{u}} (m : Cubeᵒᵖ)
    (a : Y.obj m) :
    (reflMap Y).app m a =
      Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.degen 0 0))) a := by
  have h : Cube.degen m.unop.dim (Fin.last m.unop.dim) =
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.degen 0 0) := by
    rw [Cube.sumHom_id_degen]
    rfl
  exact congrArg (fun φ => Y.map φ.op a) h

private lemma path_corner_refl_left_zero {Y : CubeSet.{u}} {m : Cubeᵒᵖ} (a : Y.obj m) :
    Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false)))
        ((reflMap Y).app m a) = a := by
  rw [← d₀_app_eq_sumHom]
  exact congr_app_apply (reflMap_d₀ Y) m a

private lemma path_corner_refl_left_one {Y : CubeSet.{u}} {m : Cubeᵒᵖ} (a : Y.obj m) :
    Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true)))
        ((reflMap Y).app m a) = a := by
  rw [← d₁_app_eq_sumHom]
  exact congr_app_apply (reflMap_d₁ Y) m a

private def pathSymmBox (Y : CubeSet.{u}) : pathSpace.obj Y ⟶ IterOpenBox 1 1 false Y where
  app m := TypeCat.ofHom fun p =>
    { face := fun i ε _ =>
        if i.val = 0 then
          if ε then p else (reflMap Y).app m ((d₁ Y).app m p)
        else
          (reflMap Y).app m ((d₁ Y).app m p)
      compat := fun {q} hr k₁ k₂ _ ε₁ ε₂ _ _ => by
        obtain rfl : q = 0 := by omega
        obtain rfl : k₁ = 0 := Fin.ext (by omega)
        obtain rfl : k₂ = 0 := Fin.ext (by omega)
        simp only [faceCast_rfl]
        cases ε₂ with
        | false => contradiction
        | true =>
          cases ε₁ with
          | false =>
            change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false)))
                ((reflMap Y).app m ((d₁ Y).app m p)) =
              Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true)))
                ((reflMap Y).app m ((d₁ Y).app m p))
            rw [path_corner_refl_left_zero, path_corner_refl_left_one]
          | true =>
            change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true)))
                ((reflMap Y).app m ((d₁ Y).app m p)) =
              Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true))) p
            rw [path_corner_refl_left_one, d₁_app_eq_sumHom] }
  naturality m₁ m₂ φ := by
    ext p i ε h
    rcases i with ⟨_ | _, hi⟩
    · cases ε
      · change (reflMap Y).app m₂ ((d₁ Y).app m₂ ((pathSpace.obj Y).map φ p)) =
          (pathSpace.obj Y).map φ ((reflMap Y).app m₁ ((d₁ Y).app m₁ p))
        have h1 := ConcreteCategory.congr_hom ((d₁ Y).naturality φ) p
        have h2 := ConcreteCategory.congr_hom ((reflMap Y).naturality φ) ((d₁ Y).app m₁ p)
        exact (congrArg ((reflMap Y).app m₂) h1).trans h2
      · rfl
    · change (reflMap Y).app m₂ ((d₁ Y).app m₂ ((pathSpace.obj Y).map φ p)) =
        (pathSpace.obj Y).map φ ((reflMap Y).app m₁ ((d₁ Y).app m₁ p))
      have h1 := ConcreteCategory.congr_hom ((d₁ Y).naturality φ) p
      have h2 := ConcreteCategory.congr_hom ((reflMap Y).naturality φ) ((d₁ Y).app m₁ p)
      exact (congrArg ((reflMap Y).app m₂) h1).trans h2

/-- Natural path-inversion morphism `pathSymmMap Y : P Y ⟶ P Y` on any Kan cubical set `Y`. -/
noncomputable def pathSymmMap (Y : CubeSet.{u}) [IsKan Y] : pathSpace.obj Y ⟶ pathSpace.obj Y :=
  pathSymmBox Y ≫ (exists_section_iterOpenBox 1 1 false Y).choose ≫
    { app := fun m => TypeCat.ofHom fun z =>
        Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 1 false))) z
      naturality := fun m₁ m₂ φ => by
        ext z
        change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m₂.unop.dim)) (Cube.face 1 1 false)))
            (Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk 2)))) z) =
          Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk 1))))
            (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m₁.unop.dim)) (Cube.face 1 1 false))) z)
        rw [map_comp_op, map_comp_op, ← Cube.sumHom_comp, ← Cube.sumHom_comp,
          Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id] }

@[simp]
theorem pathSymmMap_d₀ (Y : CubeSet.{u}) [IsKan Y] :
    pathSymmMap Y ≫ d₀ Y = d₁ Y := by
  ext m p
  dsimp only [pathSymmMap]
  set sec := (exists_section_iterOpenBox 1 1 false Y).choose
  have hsec := (exists_section_iterOpenBox 1 1 false Y).choose_spec
  set b := (pathSymmBox Y).app m p
  have h00 : Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 0 false)))
      (sec.app m b) = b.face 0 false (by simp) := by
    have := congr_app_apply hsec m b
    exact congrArg (fun z : IterOpenBoxObj m.unop.dim 1 1 false Y => z.face 0 false (by simp)) this
  change (d₀ Y).app m (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim))
      (Cube.face 1 1 false))) (sec.app m b)) = (d₁ Y).app m p
  have hcompat : Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false) ≫
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 1 false) =
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false) ≫
        Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 0 false) :=
    sumHom_face_face_compat (q := 0) (k₁ := 0) (k₂ := 0) (le_refl 0) false false
  rw [d₀_app_eq_sumHom, map_comp_op, hcompat, ← map_comp_op, h00]
  exact path_corner_refl_left_zero ((d₁ Y).app m p)

@[simp]
theorem pathSymmMap_d₁ (Y : CubeSet.{u}) [IsKan Y] :
    pathSymmMap Y ≫ d₁ Y = d₀ Y := by
  ext m p
  dsimp only [pathSymmMap]
  set sec := (exists_section_iterOpenBox 1 1 false Y).choose
  have hsec := (exists_section_iterOpenBox 1 1 false Y).choose_spec
  set b := (pathSymmBox Y).app m p
  have h01 : Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 0 true)))
      (sec.app m b) = b.face 0 true (by simp) := by
    have := congr_app_apply hsec m b
    exact congrArg (fun z : IterOpenBoxObj m.unop.dim 1 1 false Y => z.face 0 true (by simp)) this
  change (d₁ Y).app m (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim))
      (Cube.face 1 1 false))) (sec.app m b)) = (d₀ Y).app m p
  have hcompat : Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true) ≫
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 1 false) =
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false) ≫
        Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 0 true) :=
    sumHom_face_face_compat (q := 0) (k₁ := 0) (k₂ := 0) (le_refl 0) true false
  rw [d₁_app_eq_sumHom, map_comp_op, hcompat, ← map_comp_op, h01, d₀_app_eq_sumHom]
  rfl

private def pathConcatBox (Y : CubeSet.{u}) : PathPullback Y ⟶ IterOpenBox 1 1 true Y where
  app m := TypeCat.ofHom fun pq =>
    { face := fun i ε _ =>
        if i.val = 0 then
          if ε then pq.snd else (reflMap Y).app m ((d₀ Y).app m pq.fst)
        else
          pq.fst
      compat := fun {q} hr k₁ k₂ _ ε₁ ε₂ _ _ => by
        obtain rfl : q = 0 := by omega
        obtain rfl : k₁ = 0 := Fin.ext (by omega)
        obtain rfl : k₂ = 0 := Fin.ext (by omega)
        simp only [faceCast_rfl]
        cases ε₂ with
        | true => contradiction
        | false =>
          cases ε₁ with
          | false =>
            change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false))) pq.fst =
              Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false)))
                ((reflMap Y).app m ((d₀ Y).app m pq.fst))
            rw [path_corner_refl_left_zero, d₀_app_eq_sumHom]
          | true =>
            change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true))) pq.fst =
              Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false))) pq.snd
            rw [← d₁_app_eq_sumHom, ← d₀_app_eq_sumHom]
            exact pq.match_endpoints }
  naturality m₁ m₂ φ := by
    ext pq i ε h
    rcases i with ⟨_ | _, hi⟩
    · cases ε
      · change (reflMap Y).app m₂ ((d₀ Y).app m₂ ((pathSpace.obj Y).map φ pq.fst)) =
          (pathSpace.obj Y).map φ ((reflMap Y).app m₁ ((d₀ Y).app m₁ pq.fst))
        have h0 := ConcreteCategory.congr_hom ((d₀ Y).naturality φ) pq.fst
        have h2 := ConcreteCategory.congr_hom ((reflMap Y).naturality φ) ((d₀ Y).app m₁ pq.fst)
        exact (congrArg ((reflMap Y).app m₂) h0).trans h2
      · rfl
    · rfl

private lemma degen_one_face_zero {Y : CubeSet.{u}} (m : Nat) (ε : Bool)
    (p : Y.obj (op (Cube.mk (m + 1)))) :
    Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 1 0 ε)))
        (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.degen 1 ⟨1, by omega⟩))) p) =
      (reflMap Y).app (op (Cube.mk m))
        (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 0 0 ε))) p) := by
  rw [reflMap_app_eq_sumHom (op (Cube.mk m))]
  dsimp only [unop_op, Cube.mk_dim]
  rw [map_comp_op, map_comp_op, ← Cube.sumHom_comp, ← Cube.sumHom_comp]
  refine congrArg (fun φ => Y.map (op φ) p) ?_
  congr 1
  exact Cube.face_comp_degen_of_le (le_refl (0 : Fin 1)) ε

private lemma degen_one_face_one {Y : CubeSet.{u}} (m : Nat) (ε : Bool)
    (p : Y.obj (op (Cube.mk (m + 1)))) :
    Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 1 1 ε)))
        (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.degen 1 ⟨1, by omega⟩))) p) = p := by
  rw [map_comp_op, ← Cube.sumHom_comp]
  have hfg : (Cube.face 1 1 ε ≫ Cube.degen 1 ⟨1, by omega⟩) = 𝟙 (Cube.mk 1) := by
    ext j
    rcases j with ⟨j, hj⟩
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    simp
  rw [Category.comp_id, hfg, Cube.sumHom_id, map_id_op]

private def pathConcatRelPred (Y : CubeSet.{u}) (m : Nat)
    (b : IterOpenBoxObj m 1 1 true Y) : Prop :=
  ∃ p : (pathSpace.obj Y).obj (op (Cube.mk m)),
    b = (pathConcatBox Y).app (op (Cube.mk m))
      ⟨p, (reflMap Y).app (op (Cube.mk m)) ((d₁ Y).app (op (Cube.mk m)) p),
        (congr_app_apply (reflMap_d₀ Y) (op (Cube.mk m)) _).symm⟩

private def pathConcatRelSec (Y : CubeSet.{u}) (m : Nat)
    (b : IterOpenBoxObj m 1 1 true Y) : Y.obj (op (Cube.mk (m + 2))) :=
  Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.degen 1 ⟨1, by omega⟩)))
    (b.face 1 false (by simp))

private theorem exists_pathConcatBoxSec (Y : CubeSet.{u}) [IsKan Y] :
    ∃ sec : IterOpenBox 1 1 true Y ⟶ (iterPathSpace 2).obj Y,
      sec ≫ iterOpenBoxMap 1 1 true Y = 𝟙 (IterOpenBox 1 1 true Y) ∧
        ∀ (m : Nat) (b : IterOpenBoxObj m 1 1 true Y),
          pathConcatRelPred Y m b → sec.app (op (Cube.mk m)) b = pathConcatRelSec Y m b := by
  refine exists_section_iterOpenBox_rel 1 1 true Y (pathConcatRelPred Y) ?_
    (pathConcatRelSec Y) ?_ ?_
  · rintro m m' φ b ⟨p, rfl⟩
    refine ⟨(pathSpace.obj Y).map (op φ) p, ?_⟩
    have hnat := ConcreteCategory.congr_hom ((pathConcatBox Y).naturality (op φ))
      ⟨p, (reflMap Y).app (op (Cube.mk m)) ((d₁ Y).app (op (Cube.mk m)) p),
        (congr_app_apply (reflMap_d₀ Y) (op (Cube.mk m)) _).symm⟩
    refine hnat.symm.trans (congrArg ((pathConcatBox Y).app (op (Cube.mk m'))) ?_)
    ext
    · rfl
    · change (pathSpace.obj Y).map (op φ)
          ((reflMap Y).app (op (Cube.mk m)) ((d₁ Y).app (op (Cube.mk m)) p)) =
        (reflMap Y).app (op (Cube.mk m'))
          ((d₁ Y).app (op (Cube.mk m')) ((pathSpace.obj Y).map (op φ) p))
      exact ((congrArg ((reflMap Y).app (op (Cube.mk m')))
          (ConcreteCategory.congr_hom ((d₁ Y).naturality (op φ)) p)).trans
        (ConcreteCategory.congr_hom ((reflMap Y).naturality (op φ)) _)).symm
  · rintro m b ⟨p, rfl⟩
    ext i ε h
    change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 1 i ε)))
        (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.degen 1 ⟨1, by omega⟩))) p) =
      if i.val = 0 then
        if ε then (reflMap Y).app (op (Cube.mk m)) ((d₁ Y).app (op (Cube.mk m)) p)
        else (reflMap Y).app (op (Cube.mk m)) ((d₀ Y).app (op (Cube.mk m)) p)
      else p
    rcases i with ⟨_ | n, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
      rw [hi0]
      cases ε
      · change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 1 0 false)))
            (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.degen 1 ⟨1, by omega⟩))) p) =
          (reflMap Y).app (op (Cube.mk m)) ((d₀ Y).app (op (Cube.mk m)) p)
        rw [d₀_app_eq_sumHom]
        exact degen_one_face_zero m false p
      · change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.face 1 0 true)))
            (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.degen 1 ⟨1, by omega⟩))) p) =
          (reflMap Y).app (op (Cube.mk m)) ((d₁ Y).app (op (Cube.mk m)) p)
        rw [d₁_app_eq_sumHom]
        exact degen_one_face_zero m true p
    · obtain rfl : n = 0 := by omega
      have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
      rw [hi1]
      cases ε
      · exact degen_one_face_one m false p
      · exact False.elim (h rfl)
  · intro m m' φ b _
    change Y.map (op (Cube.sumHom φ (𝟙 (Cube.mk 2))))
        (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m)) (Cube.degen 1 ⟨1, by omega⟩)))
          (b.face 1 false (by simp))) =
      Y.map (op (Cube.sumHom (𝟙 (Cube.mk m')) (Cube.degen 1 ⟨1, by omega⟩)))
        (Y.map (op (Cube.sumHom φ (𝟙 (Cube.mk 1)))) (b.face 1 false (by simp)))
    rw [map_comp_op, map_comp_op, ← Cube.sumHom_comp, ← Cube.sumHom_comp,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]

/-- Normalized natural path-concatenation morphism `pathConcatMap Y : P Y ×_{d₁, d₀} P Y ⟶ P Y`
on any Kan cubical set `Y`, satisfying strict right-reflexivity `p · refl(d₁ p) = p`. -/
noncomputable def pathConcatMap (Y : CubeSet.{u}) [IsKan Y] :
    PathPullback Y ⟶ pathSpace.obj Y :=
  pathConcatBox Y ≫ (exists_pathConcatBoxSec Y).choose ≫
    { app := fun m => TypeCat.ofHom fun z =>
        Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 1 true))) z
      naturality := fun m₁ m₂ φ => by
        ext z
        change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m₂.unop.dim)) (Cube.face 1 1 true)))
            (Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk 2)))) z) =
          Y.map (op (Cube.sumHom φ.unop (𝟙 (Cube.mk 1))))
            (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m₁.unop.dim)) (Cube.face 1 1 true))) z)
        rw [map_comp_op, map_comp_op, ← Cube.sumHom_comp, ← Cube.sumHom_comp,
          Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id] }

@[simp]
theorem pathConcatMap_d₀ (Y : CubeSet.{u}) [IsKan Y] :
    pathConcatMap Y ≫ d₀ Y = pathPullbackFst Y ≫ d₀ Y := by
  ext m pq
  dsimp only [pathConcatMap]
  set sec := (exists_pathConcatBoxSec Y).choose
  have hsec := (exists_pathConcatBoxSec Y).choose_spec.1
  set b := (pathConcatBox Y).app m pq
  have h00 : Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 0 false)))
      (sec.app m b) = b.face 0 false (by simp) := by
    have := congr_app_apply hsec m b
    exact congrArg (fun z : IterOpenBoxObj m.unop.dim 1 1 true Y => z.face 0 false (by simp)) this
  change (d₀ Y).app m (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim))
      (Cube.face 1 1 true))) (sec.app m b)) = (d₀ Y).app m pq.fst
  have hcompat : Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false) ≫
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 1 true) =
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true) ≫
        Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 0 false) :=
    sumHom_face_face_compat (q := 0) (k₁ := 0) (k₂ := 0) (le_refl 0) false true
  rw [d₀_app_eq_sumHom, map_comp_op, hcompat, ← map_comp_op, h00]
  exact path_corner_refl_left_one ((d₀ Y).app m pq.fst)

@[simp]
theorem pathConcatMap_d₁ (Y : CubeSet.{u}) [IsKan Y] :
    pathConcatMap Y ≫ d₁ Y = pathPullbackSnd Y ≫ d₁ Y := by
  ext m pq
  dsimp only [pathConcatMap]
  set sec := (exists_pathConcatBoxSec Y).choose
  have hsec := (exists_pathConcatBoxSec Y).choose_spec.1
  set b := (pathConcatBox Y).app m pq
  have h01 : Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 0 true)))
      (sec.app m b) = b.face 0 true (by simp) := by
    have := congr_app_apply hsec m b
    exact congrArg (fun z : IterOpenBoxObj m.unop.dim 1 1 true Y => z.face 0 true (by simp)) this
  change (d₁ Y).app m (Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim))
      (Cube.face 1 1 true))) (sec.app m b)) = (d₁ Y).app m pq.snd
  have hcompat : Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true) ≫
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 1 true) =
      Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true) ≫
        Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 1 0 true) :=
    sumHom_face_face_compat (q := 0) (k₁ := 0) (k₂ := 0) (le_refl 0) true true
  rw [d₁_app_eq_sumHom, map_comp_op, hcompat, ← map_comp_op, h01, d₁_app_eq_sumHom]
  rfl

/-- Strict right-unit law for natural path concatenation: concatenating any path family `f` with
`f ≫ d₁ Y ≫ reflMap Y` yields `f` strictly. -/
@[simp]
theorem pathConcatMap_refl_right {X Y : CubeSet.{u}} [IsKan Y] (f : X ⟶ pathSpace.obj Y) :
    pathPullbackLift f (f ≫ d₁ Y ≫ reflMap Y) (by simp) ≫ pathConcatMap Y = f := by
  ext m x
  rcases m with ⟨⟨d⟩⟩
  have hrel := (exists_pathConcatBoxSec Y).choose_spec.2
    d ((pathConcatBox Y).app (op (Cube.mk d))
      ⟨f.app (op (Cube.mk d)) x, (reflMap Y).app (op (Cube.mk d))
        ((d₁ Y).app (op (Cube.mk d)) (f.app (op (Cube.mk d)) x)),
        (congr_app_apply (reflMap_d₀ Y) (op (Cube.mk d)) _).symm⟩) ⟨f.app (op (Cube.mk d)) x, rfl⟩
  change Y.map (op (Cube.sumHom (𝟙 (Cube.mk d)) (Cube.face 1 1 true)))
      ((exists_pathConcatBoxSec Y).choose.app (op (Cube.mk d))
        ((pathConcatBox Y).app (op (Cube.mk d))
          ⟨f.app (op (Cube.mk d)) x, (reflMap Y).app (op (Cube.mk d))
            ((d₁ Y).app (op (Cube.mk d)) (f.app (op (Cube.mk d)) x)),
            (congr_app_apply (reflMap_d₀ Y) (op (Cube.mk d)) _).symm⟩)) =
    f.app (op (Cube.mk d)) x
  rw [hrel]
  exact degen_one_face_one d true (f.app (op (Cube.mk d)) x)

/-- Natural path inversion for homotopies `H : Homotopy f g` into a Kan cubical set `Y`. -/
noncomputable def Homotopy.symm {X Y : CubeSet.{u}} [IsKan Y] {f g : X ⟶ Y}
    (H : Homotopy f g) : Homotopy g f where
  hom := H.hom ≫ pathSymmMap Y
  hom_d₀ := by rw [Category.assoc, pathSymmMap_d₀, H.hom_d₁]
  hom_d₁ := by rw [Category.assoc, pathSymmMap_d₁, H.hom_d₀]

/-- Strict left-whiskering naturality of `Homotopy.symm`. -/
@[simp]
theorem Homotopy.symm_whiskerLeft {W X Y : CubeSet.{u}} [IsKan Y]
    {f g : X ⟶ Y} (H : Homotopy f g) (k : W ⟶ X) :
    (H.whiskerLeft k).symm = H.symm.whiskerLeft k := by
  ext : 1
  exact Category.assoc k H.hom (pathSymmMap Y)

/-- Normalized natural path concatenation for homotopies `H₁ : Homotopy f g` and
`H₂ : Homotopy g h` into a Kan cubical set `Y`. -/
noncomputable def Homotopy.trans {X Y : CubeSet.{u}} [IsKan Y] {f g h : X ⟶ Y}
    (H₁ : Homotopy f g) (H₂ : Homotopy g h) : Homotopy f h where
  hom := pathPullbackLift H₁.hom H₂.hom (H₁.hom_d₁.trans H₂.hom_d₀.symm) ≫ pathConcatMap Y
  hom_d₀ := by
    rw [Category.assoc, pathConcatMap_d₀, ← Category.assoc, pathPullbackLift_fst, H₁.hom_d₀]
  hom_d₁ := by
    rw [Category.assoc, pathConcatMap_d₁, ← Category.assoc, pathPullbackLift_snd, H₂.hom_d₁]

/-- Strict right-unit law for homotopy concatenation: `H.trans (Homotopy.refl g) = H`. -/
@[simp]
theorem Homotopy.trans_refl_right {X Y : CubeSet.{u}} [IsKan Y] {f g : X ⟶ Y}
    (H : Homotopy f g) :
    H.trans (Homotopy.refl g) = H := by
  ext : 1
  change pathPullbackLift H.hom (g ≫ reflMap Y) _ ≫ pathConcatMap Y = H.hom
  have hg : g ≫ reflMap Y = H.hom ≫ d₁ Y ≫ reflMap Y := by rw [← Category.assoc, H.hom_d₁]
  have heq : pathPullbackLift H.hom (g ≫ reflMap Y)
      (H.hom_d₁.trans (Homotopy.refl g).hom_d₀.symm) =
      pathPullbackLift H.hom (H.hom ≫ d₁ Y ≫ reflMap Y) (by simp) := by
    ext m x
    · rfl
    · exact congr_app_apply hg m x
  rw [heq, pathConcatMap_refl_right]

/-- Strict left-whiskering naturality of `Homotopy.trans`. -/
@[simp]
theorem Homotopy.trans_whiskerLeft {W X Y : CubeSet.{u}} [IsKan Y]
    {f g h : X ⟶ Y} (H₁ : Homotopy f g) (H₂ : Homotopy g h) (k : W ⟶ X) :
    (H₁.whiskerLeft k).trans (H₂.whiskerLeft k) = (H₁.trans H₂).whiskerLeft k := by
  ext : 1
  change pathPullbackLift (k ≫ H₁.hom) (k ≫ H₂.hom) _ ≫ pathConcatMap Y =
    k ≫ (pathPullbackLift H₁.hom H₂.hom _ ≫ pathConcatMap Y)
  rw [← Category.assoc]
  congr 1

/-- In any Kan homotopy `0`-type (`IsHSet Y`), any two parallel homotopies `H₁ H₂ : Homotopy f g`
are connected by a natural `2`-cube filler `X ⟶ P² Y` whose boundary faces are the constant
paths at `f` and `g` and the homotopies `H₁` and `H₂`. -/
noncomputable def Homotopy.sqOfEqEndpoints {X Y : CubeSet.{u}} [IsHSet Y]
    {f g : X ⟶ Y} (H₁ H₂ : Homotopy f g) :
    X ⟶ (iterPathSpace 2).obj Y :=
  let b : X ⟶ IterBoundary 1 Y :=
    { app := fun m => TypeCat.ofHom fun x =>
        { face := fun i ε =>
            if i.val = 0 then
              if ε then (reflMap Y).app m (g.app m x) else (reflMap Y).app m (f.app m x)
            else
              if ε then H₂.hom.app m x else H₁.hom.app m x
          compat := fun {q} hr k₁ k₂ _ ε₁ ε₂ => by
            obtain rfl : q = 0 := by omega
            obtain rfl : k₁ = 0 := Fin.ext (by omega)
            obtain rfl : k₂ = 0 := Fin.ext (by omega)
            simp only [faceCast_rfl]
            cases ε₂ with
            | false =>
              cases ε₁ with
              | false =>
                change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false)))
                    (H₁.hom.app m x) =
                  Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false)))
                    ((reflMap Y).app m (f.app m x))
                rw [← d₀_app_eq_sumHom, path_corner_refl_left_zero]
                exact congr_app_apply H₁.hom_d₀ m x
              | true =>
                change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true)))
                    (H₁.hom.app m x) =
                  Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false)))
                    ((reflMap Y).app m (g.app m x))
                rw [← d₁_app_eq_sumHom, path_corner_refl_left_zero]
                exact congr_app_apply H₁.hom_d₁ m x
            | true =>
              cases ε₁ with
              | false =>
                change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 false)))
                    (H₂.hom.app m x) =
                  Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true)))
                    ((reflMap Y).app m (f.app m x))
                rw [← d₀_app_eq_sumHom, path_corner_refl_left_one]
                exact congr_app_apply H₂.hom_d₀ m x
              | true =>
                change Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true)))
                    (H₂.hom.app m x) =
                  Y.map (op (Cube.sumHom (𝟙 (Cube.mk m.unop.dim)) (Cube.face 0 0 true)))
                    ((reflMap Y).app m (g.app m x))
                rw [← d₁_app_eq_sumHom, path_corner_refl_left_one]
                exact congr_app_apply H₂.hom_d₁ m x }
      naturality := fun m₁ m₂ φ => by
        ext x i ε
        rcases i with ⟨_ | _, hi⟩
        · cases ε
          · change (reflMap Y).app m₂ (f.app m₂ (X.map φ x)) =
              (pathSpace.obj Y).map φ ((reflMap Y).app m₁ (f.app m₁ x))
            have h1 := ConcreteCategory.congr_hom (f.naturality φ) x
            have h2 := ConcreteCategory.congr_hom ((reflMap Y).naturality φ) (f.app m₁ x)
            exact (congrArg ((reflMap Y).app m₂) h1).trans h2
          · change (reflMap Y).app m₂ (g.app m₂ (X.map φ x)) =
              (pathSpace.obj Y).map φ ((reflMap Y).app m₁ (g.app m₁ x))
            have h1 := ConcreteCategory.congr_hom (g.naturality φ) x
            have h2 := ConcreteCategory.congr_hom ((reflMap Y).naturality φ) (g.app m₁ x)
            exact (congrArg ((reflMap Y).app m₂) h1).trans h2
        · cases ε
          · exact ConcreteCategory.congr_hom (H₁.hom.naturality φ) x
          · exact ConcreteCategory.congr_hom (H₂.hom.naturality φ) x }
  b ≫ (exists_section_iterBoundary 0 Y).choose

end CubeSet

end CategoryTheory
