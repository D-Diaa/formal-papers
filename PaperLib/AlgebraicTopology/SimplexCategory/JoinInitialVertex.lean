module

public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex

/-!
# The join with an initial vertex in the simplex category

This file develops the endofunctor `SimplexCategory.joinInitialVertex : ⦋n⦌ ↦ ⦋0⦌ ⋆ ⦋n⦌ = ⦋n + 1⦌`
of `SimplexCategory`, dual to `SimplexCategory.joinVertex` (`⦋n⦌ ↦ ⦋n⦌ ⋆ ⦋0⦌`). It extends a
monotone map by fixing the initial vertex `0` and shifting all vertices of `m` by `Fin.succ`, so
it sends the coface and codegeneracy maps `δ i` and `σ i` to `δ i.succ` and `σ i.succ`. The
initial vertex `joinInitialVertexInl m : ⦋0⦌ ⟶ ⦋0⦌ ⋆ m` and the opposite-face inclusion
`joinInitialVertexInr m : m ⟶ ⦋0⦌ ⋆ m` (`δ 0`) are natural in `m`.

Via the covariant reversal involution `SimplexCategory.rev`, joining an initial vertex and joining
a final vertex are conjugate endofunctors: `rev ⋙ joinInitialVertex ≅ joinVertex ⋙ rev`,
`joinInitialVertex ⋙ rev ≅ rev ⋙ joinVertex`, `rev ⋙ joinInitialVertex ⋙ rev ≅ joinVertex`, and
`rev ⋙ joinVertex ⋙ rev ≅ joinInitialVertex`, with `rev` swapping the left and right join
inclusions.

For a simplicial object `X`, precomposing with `joinInitialVertex.op` yields the initial décalage
`joinInitialVertex.op ⋙ X`, whose `n`-simplices are definitionally `X _⦋n + 1⦌`, whose faces and
degeneracies are `X.δ i.succ` and `X.σ i.succ`, and whose augmentation
`SimplicialObject.decalageAugmentation X : joinInitialVertex.op ⋙ X ⟶ X` is given by `X.δ 0`.
Dually, the final décalage `joinVertex.op ⋙ X` carries the natural augmentation
`SimplicialObject.finalDecalageAugmentation X : joinVertex.op ⋙ X ⟶ X` given in degree `n` by
`X.δ (Fin.last (n + 1))`.

## Main declarations

* `SimplexCategory.hom_ext_zero_succ`: extensionality for morphisms out of `⦋m.len + 1⦌` via `0`
  and `Fin.succ`.
* `SimplexCategory.joinInitialVertex`: the endofunctor `⦋n⦌ ↦ ⦋0⦌ ⋆ ⦋n⦌ = ⦋n + 1⦌` of
  `SimplexCategory`.
* `SimplexCategory.joinInitialVertex_map_eq_tensorHomOf`: comparison of `joinInitialVertex.map f`
  with `AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) f`.
* `SimplexCategory.joinInitialVertexInl`, `SimplexCategory.joinInitialVertexInr`: the initial
  vertex and opposite-face inclusion into `⦋0⦌ ⋆ m`.
* `SimplexCategory.revCompJoinInitialVertexIso`, `SimplexCategory.joinInitialVertexCompRevIso`,
  `SimplexCategory.revCompJoinInitialVertexCompRevIso`,
  `SimplexCategory.revCompJoinVertexCompRevIso`: natural isomorphisms intertwining and conjugating
  `joinInitialVertex` and `joinVertex` by `SimplexCategory.rev`.
* `CategoryTheory.SimplicialObject.decalageAugmentation`,
  `CategoryTheory.SimplicialObject.finalDecalageAugmentation`: the natural augmentations
  `joinInitialVertex.op ⋙ X ⟶ X` and `joinVertex.op ⋙ X ⟶ X` given in degree `n` by `X.δ 0` and
  `X.δ (Fin.last (n + 1))`.
-/

public section

open CategoryTheory Opposite Simplicial

namespace SimplexCategory

/-- A morphism out of `⦋m.len + 1⦌` is determined by its value on the initial vertex `0` and its
values on the remaining `m.len + 1` successor vertices. -/
theorem hom_ext_zero_succ {m n : SimplexCategory} {f g : ⦋m.len + 1⦌ ⟶ n}
    (h₀ : f.toOrderHom 0 = g.toOrderHom 0)
    (h : ∀ i : Fin (m.len + 1), f.toOrderHom i.succ = g.toOrderHom i.succ) : f = g := by
  ext i : 3
  cases i using Fin.cases
  exacts [h₀, h _]

-- Exposed so that `(joinInitialVertex.op ⋙ X) _⦋n⦌` is definitionally `X _⦋n + 1⦌` downstream.
/-- The join `⦋0⦌ ⋆ m` with an initial vertex, as an endofunctor of `SimplexCategory`. It sends
`⦋n⦌` to `⦋n + 1⦌` and extends a monotone map by fixing `0` and shifting vertices by `Fin.succ`. -/
@[expose]
def joinInitialVertex : SimplexCategory ⥤ SimplexCategory where
  obj m := ⦋m.len + 1⦌
  map {m n} f := Hom.mk
    { toFun i := Fin.cases 0 (fun j ↦ (f.toOrderHom j).succ) i
      monotone' i j hij := by
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd hij (Fin.not_le.mpr (Fin.succ_pos _))
        · exact Fin.succ_le_succ_iff.mpr (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij)) }
  map_id m := hom_ext_zero_succ (m := m) rfl (fun _ ↦ rfl)
  map_comp f g := hom_ext_zero_succ rfl (fun _ ↦ rfl)

/-- On objects, `SimplexCategory.joinInitialVertex` sends `m` to `⦋m.len + 1⦌`. -/
@[simp]
theorem joinInitialVertex_obj (m : SimplexCategory) : joinInitialVertex.obj m = ⦋m.len + 1⦌ :=
  (rfl)

/-- For any morphism `f : m ⟶ n`, `joinInitialVertex.map f` fixes the initial vertex `0`. -/
@[simp, grind =]
theorem joinInitialVertex_map_zero {m n : SimplexCategory} (f : m ⟶ n) :
    (joinInitialVertex.map f).toOrderHom 0 = 0 :=
  (rfl)

/-- For any morphism `f : m ⟶ n`, `joinInitialVertex.map f` sends `i.succ` to `(f i).succ`. -/
@[simp, grind =]
theorem joinInitialVertex_map_succ {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (joinInitialVertex.map f).toOrderHom i.succ = (f.toOrderHom i).succ :=
  (rfl)

/-- `SimplexCategory.joinInitialVertex` agrees on morphisms with the monoidal join
`AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) f` up to the canonical object identifications
`⦋m.len + 1⦌ = ⦋0 + m.len + 1⦌`. -/
theorem joinInitialVertex_map_eq_tensorHomOf {m n : SimplexCategory} (f : m ⟶ n) :
    joinInitialVertex.map f =
      eqToHom (by simp) ≫ AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) f ≫ eqToHom (by simp) := by
  ext i : 3
  cases i using Fin.cases with
  | zero =>
    ext
    simp [AugmentedSimplexCategory.tensorHomOf, Fin.addCases, OrderHom.comp_coe,
      Function.comp_apply]
  | succ j =>
    change (f.toOrderHom ⟨j.val, j.isLt⟩).succ = _
    ext
    simp [AugmentedSimplexCategory.tensorHomOf, Fin.addCases, Fin.subNat, OrderHom.comp_coe,
      Function.comp_apply, Nat.add_comm 1]

/-- The initial vertex `0` of `⦋0⦌ ⋆ m`. -/
def joinInitialVertexInl (m : SimplexCategory) : ⦋0⦌ ⟶ joinInitialVertex.obj m :=
  const ⦋0⦌ ⦋m.len + 1⦌ 0

/-- Definition of `SimplexCategory.joinInitialVertexInl` as the constant morphism at `0`. -/
theorem joinInitialVertexInl_def (m : SimplexCategory) :
    joinInitialVertexInl m = const ⦋0⦌ ⦋m.len + 1⦌ 0 :=
  (rfl)

/-- On `⦋n⦌`, the initial vertex of the join is the vertex `0` of `⦋n + 1⦌`. -/
@[simp]
theorem joinInitialVertexInl_mk (n : ℕ) : joinInitialVertexInl ⦋n⦌ = const ⦋0⦌ ⦋n + 1⦌ 0 :=
  (rfl)

/-- The inclusion of `m` into `⦋0⦌ ⋆ m` as the `0`-th coface map opposite to the initial vertex. -/
def joinInitialVertexInr (m : SimplexCategory) : m ⟶ joinInitialVertex.obj m :=
  δ 0

/-- Definition of `SimplexCategory.joinInitialVertexInr` as the zeroth coface map `δ 0`. -/
theorem joinInitialVertexInr_def (m : SimplexCategory) :
    joinInitialVertexInr m = δ 0 :=
  (rfl)

/-- On `⦋n⦌`, the inclusion into the join with an initial vertex is the zeroth coface map `δ 0`. -/
@[simp]
theorem joinInitialVertexInr_mk (n : ℕ) : joinInitialVertexInr ⦋n⦌ = δ 0 :=
  (rfl)

/-- Joining an initial vertex is a faithful endofunctor of `SimplexCategory`. -/
instance : joinInitialVertex.Faithful where
  map_injective h := by
    ext i : 3
    exact Fin.succ_inj.mp (congr_toOrderHom_apply h i.succ)

/-- Joining a final vertex is a faithful endofunctor of `SimplexCategory`. -/
instance : joinVertex.Faithful where
  map_injective h := by
    ext i : 3
    have hi := congr_toOrderHom_apply h i.castSucc
    rw [joinVertex_map_castSucc, joinVertex_map_castSucc] at hi
    exact Fin.castSucc_inj.mp hi

/-- The join with an initial vertex sends the `i`-th coface map to the `(i + 1)`-st coface map. -/
@[simp]
theorem joinInitialVertex_map_δ {n : ℕ} (i : Fin (n + 2)) :
    joinInitialVertex.map (δ i) = δ i.succ :=
  hom_ext_zero_succ (m := ⦋n⦌)
    (Fin.succ_succAbove_zero i).symm
    (fun j ↦ (Fin.succ_succAbove_succ i j).symm)

/-- The join with an initial vertex sends the `i`-th codegeneracy map to the `(i + 1)`-st
codegeneracy map. -/
@[simp]
theorem joinInitialVertex_map_σ {n : ℕ} (i : Fin (n + 1)) :
    joinInitialVertex.map (σ i) = σ i.succ :=
  hom_ext_zero_succ (m := ⦋n + 1⦌)
    (Fin.predAbove_right_zero (i := i.succ)).symm
    (fun j ↦ (Fin.succ_predAbove_succ i j).symm)

/-- The join with an initial vertex preserves the initial vertex. -/
@[reassoc (attr := simp)]
theorem joinInitialVertexInl_comp_joinInitialVertex_map {m n : SimplexCategory} (f : m ⟶ n) :
    joinInitialVertexInl m ≫ joinInitialVertex.map f = joinInitialVertexInl n :=
  Hom.ext_zero_left _ _ (joinInitialVertex_map_zero f)

/-- The inclusion `m ⟶ ⦋0⦌ ⋆ m` is natural in `m`. -/
@[reassoc]
theorem joinInitialVertexInr_comp_joinInitialVertex_map {m n : SimplexCategory} (f : m ⟶ n) :
    joinInitialVertexInr m ≫ joinInitialVertex.map f = f ≫ joinInitialVertexInr n := by
  ext i : 3
  rfl

/-- Any coface map avoiding `0` preserves the initial vertex of the join. -/
theorem joinInitialVertexInl_comp_δ_succ {n : ℕ} (i : Fin (n + 2)) :
    joinInitialVertexInl ⦋n⦌ ≫ δ i.succ = joinInitialVertexInl ⦋n + 1⦌ :=
  (congrArg _ (joinInitialVertex_map_δ i)).symm.trans
    (joinInitialVertexInl_comp_joinInitialVertex_map (δ i))

/-- Collapsing `⦋n⦌` to its initial vertex `0` fixes the edge of `⦋0⦌ ⋆ ⦋n⦌` from the joined
initial vertex `0` to the vertex `1`. -/
theorem mkOfSucc_zero_comp_joinInitialVertex_map {n : ℕ} :
    mkOfSucc (0 : Fin (n + 1)) ≫
        joinInitialVertex.map (const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ 0) =
      mkOfSucc 0 := by
  let g : ⦋n⦌ ⟶ ⦋n⦌ := const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ 0
  have hg0 : g.toOrderHom 0 = 0 := by simp [g]
  have h0 : (mkOfSucc (0 : Fin (n + 1))).toOrderHom 0 = 0 :=
    (mkOfSucc_homToOrderHom_zero (0 : Fin (n + 1))).trans Fin.castSucc_zero
  have h1 : (mkOfSucc (0 : Fin (n + 1))).toOrderHom 1 = (0 : Fin (n + 1)).succ :=
    mkOfSucc_homToOrderHom_one (0 : Fin (n + 1))
  refine Hom.ext_one_left _ _ ?_ ?_
  · exact (congrArg (· 0) (comp_toOrderHom (mkOfSucc (0 : Fin (n + 1)))
        (joinInitialVertex.map g))).trans
      ((congrArg (joinInitialVertex.map g).toOrderHom h0).trans
        ((joinInitialVertex_map_zero g).trans h0.symm))
  · exact (congrArg (· 1) (comp_toOrderHom (mkOfSucc (0 : Fin (n + 1)))
        (joinInitialVertex.map g))).trans
      ((congrArg (joinInitialVertex.map g).toOrderHom h1).trans
        ((joinInitialVertex_map_succ g 0).trans
          ((congrArg Fin.succ hg0).trans h1.symm)))

/-- Collapsing `⦋n⦌` to its initial vertex `0` sends any edge between two successor vertices of
`⦋0⦌ ⋆ ⦋n⦌` to the constant edge at vertex `1`. -/
theorem mkOfSucc_succ_comp_joinInitialVertex_map {n : ℕ} (j : Fin n) :
    mkOfSucc j.succ ≫
        joinInitialVertex.map (const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ 0) =
      const ⦋1⦌ ⦋n⦌ 0 ≫ δ 0 := by
  let g : ⦋n⦌ ⟶ ⦋n⦌ := const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ 0
  have hg (i : Fin (n + 1)) : g.toOrderHom i = 0 := by simp [g]
  have hrhs (k : Fin 2) : (const ⦋1⦌ ⦋n⦌ 0 ≫ δ 0).toOrderHom k = (0 : Fin (n + 1)).succ := by
    simp [δ]
  refine Hom.ext_one_left _ _ ?_ ?_
  · exact (congrArg (· 0) (comp_toOrderHom (mkOfSucc j.succ) (joinInitialVertex.map g))).trans
      ((congrArg (joinInitialVertex.map g).toOrderHom
        ((mkOfSucc_homToOrderHom_zero j.succ).trans (Fin.succ_castSucc j).symm)).trans
        ((joinInitialVertex_map_succ g j.castSucc).trans
          ((congrArg Fin.succ (hg _)).trans (hrhs 0).symm)))
  · exact (congrArg (· 1) (comp_toOrderHom (mkOfSucc j.succ) (joinInitialVertex.map g))).trans
      ((congrArg (joinInitialVertex.map g).toOrderHom
        (mkOfSucc_homToOrderHom_one j.succ)).trans
        ((joinInitialVertex_map_succ g j.succ).trans
          ((congrArg Fin.succ (hg _)).trans (hrhs 1).symm)))

/-- Reversing a morphism obtained by joining an initial vertex agrees with joining a final vertex
to the reversed morphism. -/
theorem rev_map_joinInitialVertex_map {m n : SimplexCategory} (f : m ⟶ n) :
    rev.map (joinInitialVertex.map f) = joinVertex.map (rev.map f) :=
  hom_ext_castSucc_last (m := m)
    (fun i ↦
      (congrArg Fin.rev (congrArg (joinInitialVertex.map f).toOrderHom (Fin.rev_castSucc i))).trans
        ((Fin.rev_succ _).trans (joinVertex_map_castSucc (rev.map f) i).symm))
    ((congrArg Fin.rev
        (congrArg (joinInitialVertex.map f).toOrderHom (Fin.rev_last (m.len + 1)))).trans
      ((Fin.rev_zero (n.len + 1)).trans (joinVertex_map_last (rev.map f)).symm))

/-- Reversing a morphism obtained by joining a final vertex agrees with joining an initial vertex
to the reversed morphism. -/
theorem rev_map_joinVertex_map {m n : SimplexCategory} (f : m ⟶ n) :
    rev.map (joinVertex.map f) = joinInitialVertex.map (rev.map f) :=
  (((rev_map_rev_map _).symm.trans
      (congrArg rev.map (rev_map_joinInitialVertex_map (rev.map f)))).trans
    (congrArg (fun g ↦ rev.map (joinVertex.map g)) (rev_map_rev_map f))).symm

/-- Conjugating `joinVertex.map` by `SimplexCategory.rev` yields `joinInitialVertex.map`. -/
@[simp]
theorem rev_map_joinVertex_map_rev_map {m n : SimplexCategory} (f : m ⟶ n) :
    rev.map (joinVertex.map (rev.map f)) = joinInitialVertex.map f :=
  (rev_map_joinVertex_map (rev.map f)).trans (congrArg joinInitialVertex.map (rev_map_rev_map f))

/-- Conjugating `joinInitialVertex.map` by `SimplexCategory.rev` yields `joinVertex.map`. -/
@[simp]
theorem rev_map_joinInitialVertex_map_rev_map {m n : SimplexCategory} (f : m ⟶ n) :
    rev.map (joinInitialVertex.map (rev.map f)) = joinVertex.map f :=
  (rev_map_joinInitialVertex_map (rev.map f)).trans (congrArg joinVertex.map (rev_map_rev_map f))

/-- Natural isomorphism `joinInitialVertex ⋙ rev ≅ rev ⋙ joinVertex` witnessing that joining an
initial vertex followed by order reversal agrees with order reversal followed by joining a final
vertex, i.e., $(-)^{\mathrm{rev}} \circ C_0 \cong C_{\mathrm{last}} \circ (-)^{\mathrm{rev}}$ in
functional composition order (`C₀ = joinInitialVertex`, `C_last = joinVertex`). -/
def joinInitialVertexCompRevIso : joinInitialVertex ⋙ rev ≅ rev ⋙ joinVertex :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans ((rev_map_joinInitialVertex_map f).trans (Category.id_comp _).symm)

/-- The forward component of `joinInitialVertexCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem joinInitialVertexCompRevIso_hom_app (m : SimplexCategory) :
    joinInitialVertexCompRevIso.hom.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- The inverse component of `joinInitialVertexCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem joinInitialVertexCompRevIso_inv_app (m : SimplexCategory) :
    joinInitialVertexCompRevIso.inv.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- Natural isomorphism `rev ⋙ joinInitialVertex ≅ joinVertex ⋙ rev` witnessing that order
reversal followed by joining an initial vertex agrees with joining a final vertex followed by
order reversal, i.e.,
$C_0 \circ (-)^{\mathrm{rev}} \cong (-)^{\mathrm{rev}} \circ C_{\mathrm{last}}$ in functional
composition order (`C₀ = joinInitialVertex`, `C_last = joinVertex`). -/
def revCompJoinInitialVertexIso : rev ⋙ joinInitialVertex ≅ joinVertex ⋙ rev :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans ((rev_map_joinVertex_map f).symm.trans (Category.id_comp _).symm)

/-- The forward component of `revCompJoinInitialVertexIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompJoinInitialVertexIso_hom_app (m : SimplexCategory) :
    revCompJoinInitialVertexIso.hom.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- The inverse component of `revCompJoinInitialVertexIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompJoinInitialVertexIso_inv_app (m : SimplexCategory) :
    revCompJoinInitialVertexIso.inv.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- Natural isomorphism `rev ⋙ joinInitialVertex ⋙ rev ≅ joinVertex` expressing `joinVertex` as
the `rev`-conjugate of `joinInitialVertex`. -/
def revCompJoinInitialVertexCompRevIso : rev ⋙ joinInitialVertex ⋙ rev ≅ joinVertex :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans
      ((rev_map_joinInitialVertex_map_rev_map f).trans (Category.id_comp _).symm)

/-- The forward component of `revCompJoinInitialVertexCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompJoinInitialVertexCompRevIso_hom_app (m : SimplexCategory) :
    revCompJoinInitialVertexCompRevIso.hom.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- The inverse component of `revCompJoinInitialVertexCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompJoinInitialVertexCompRevIso_inv_app (m : SimplexCategory) :
    revCompJoinInitialVertexCompRevIso.inv.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- Natural isomorphism `rev ⋙ joinVertex ⋙ rev ≅ joinInitialVertex` expressing
`joinInitialVertex` as the `rev`-conjugate of `joinVertex`. -/
def revCompJoinVertexCompRevIso : rev ⋙ joinVertex ⋙ rev ≅ joinInitialVertex :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans
      ((rev_map_joinVertex_map_rev_map f).trans (Category.id_comp _).symm)

/-- The forward component of `revCompJoinVertexCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompJoinVertexCompRevIso_hom_app (m : SimplexCategory) :
    revCompJoinVertexCompRevIso.hom.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- The inverse component of `revCompJoinVertexCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompJoinVertexCompRevIso_inv_app (m : SimplexCategory) :
    revCompJoinVertexCompRevIso.inv.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- Reversal carries the initial vertex of `⦋0⦌ ⋆ m` to the final vertex of `m ⋆ ⦋0⦌`. -/
@[simp]
theorem rev_map_joinInitialVertexInl (m : SimplexCategory) :
    rev.map (joinInitialVertexInl m) = joinVertexInr m := by
  rcases m with ⟨n⟩
  rw [joinInitialVertexInl_mk, joinVertexInr_mk]
  exact Hom.ext_zero_left _ _ (Fin.rev_zero (n + 1))

/-- Reversal carries the opposite-face inclusion `m ⟶ ⦋0⦌ ⋆ m` to `m ⟶ m ⋆ ⦋0⦌`. -/
@[simp]
theorem rev_map_joinInitialVertexInr (m : SimplexCategory) :
    rev.map (joinInitialVertexInr m) = joinVertexInl m := by
  rcases m with ⟨n⟩
  exact (congrArg rev.map (joinInitialVertexInr_mk n)).trans
    ((rev_map_δ 0).trans ((congrArg δ (Fin.rev_zero (n + 1))).trans (joinVertexInl_mk n).symm))

/-- Reversal carries the opposite-face inclusion `m ⟶ m ⋆ ⦋0⦌` to `m ⟶ ⦋0⦌ ⋆ m`. -/
@[simp]
theorem rev_map_joinVertexInl (m : SimplexCategory) :
    rev.map (joinVertexInl m) = joinInitialVertexInr m :=
  (congrArg rev.map (rev_map_joinInitialVertexInr m)).symm.trans
    (rev_map_rev_map (joinInitialVertexInr m))

/-- Reversal carries the final vertex of `m ⋆ ⦋0⦌` to the initial vertex of `⦋0⦌ ⋆ m`. -/
@[simp]
theorem rev_map_joinVertexInr (m : SimplexCategory) :
    rev.map (joinVertexInr m) = joinInitialVertexInl m :=
  (congrArg rev.map (rev_map_joinInitialVertexInl m)).symm.trans
    (rev_map_rev_map (joinInitialVertexInl m))

end SimplexCategory

namespace CategoryTheory.SimplicialObject

open SimplexCategory

variable {C : Type*} [Category* C] (X : SimplicialObject C)

/-- The faces of the initial décalage `joinInitialVertex.op ⋙ X` are the faces of `X` avoiding
the initial vertex `0`. -/
theorem joinInitialVertex_op_comp_δ {n : ℕ} (i : Fin (n + 2)) :
    δ (joinInitialVertex.op ⋙ X) i = X.δ i.succ :=
  congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (joinInitialVertex_map_δ i)

/-- The degeneracies of the initial décalage `joinInitialVertex.op ⋙ X` are the degeneracies of
`X` fixing the initial vertex `0`. -/
theorem joinInitialVertex_op_comp_σ {n : ℕ} (i : Fin (n + 1)) :
    σ (joinInitialVertex.op ⋙ X) i = X.σ i.succ :=
  congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (joinInitialVertex_map_σ i)

/-- The natural augmentation `joinInitialVertex.op ⋙ X ⟶ X` of the initial décalage of `X`, given
in each degree by the zeroth face map forgetting the initial vertex. -/
def decalageAugmentation : joinInitialVertex.op ⋙ X ⟶ X where
  app m := X.map (joinInitialVertexInr m.unop).op
  naturality _ _ f :=
    (X.map_comp _ _).symm.trans
      ((congrArg (fun g ↦ X.map g.op)
          (joinInitialVertexInr_comp_joinInitialVertex_map f.unop)).trans
        (X.map_comp _ _))

/-- Componentwise definition of `CategoryTheory.SimplicialObject.decalageAugmentation`. -/
theorem decalageAugmentation_def (m : SimplexCategoryᵒᵖ) :
    (decalageAugmentation X).app m = X.map (joinInitialVertexInr m.unop).op :=
  (rfl)

/-- On `op ⦋n⦌`, the décalage augmentation is the zeroth face map `X.δ 0`. -/
@[simp]
theorem decalageAugmentation_app_op_mk (n : ℕ) :
    (decalageAugmentation X).app (op ⦋n⦌) = X.δ 0 :=
  (rfl)

/-- The natural augmentation `joinVertex.op ⋙ X ⟶ X` of the final décalage of `X`, given in each
degree by the last face map forgetting the final vertex. -/
def finalDecalageAugmentation : joinVertex.op ⋙ X ⟶ X where
  app m := X.map (joinVertexInl m.unop).op
  naturality _ _ f :=
    (X.map_comp _ _).symm.trans
      ((congrArg (fun g ↦ X.map g.op)
          (joinVertexInl_comp_joinVertex_map f.unop)).trans
        (X.map_comp _ _))

/-- Componentwise definition of `CategoryTheory.SimplicialObject.finalDecalageAugmentation`. -/
theorem finalDecalageAugmentation_def (m : SimplexCategoryᵒᵖ) :
    (finalDecalageAugmentation X).app m = X.map (joinVertexInl m.unop).op :=
  (rfl)

/-- On `op ⦋n⦌`, the final décalage augmentation is the last face map `X.δ (Fin.last (n + 1))`. -/
@[simp]
theorem finalDecalageAugmentation_app_op_mk (n : ℕ) :
    (finalDecalageAugmentation X).app (op ⦋n⦌) = X.δ (Fin.last (n + 1)) :=
  congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (joinVertexInl_mk n)

end CategoryTheory.SimplicialObject
