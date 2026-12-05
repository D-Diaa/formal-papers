/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Khovanov.Reidemeister.R3Algebra
public import PaperLib.KnotTheory.Khovanov.Reidemeister.R3LoopCorner

/-!
# Cube Splitting and Corner Isomorphisms for Reidemeister III

This module provides the cube-level infrastructure connecting the local tangle combinatorics of
`R3Tangle` / `R3LoopCorner` with the algebraic triple-cone contraction of `R3Algebra`:

- `threeFaceMappingConeIso`: splits an `(m + 3)`-cube complex shifted by `3` into the triple
  mapping cone `mappingCone (twoFaceDoubleConeMap (F.cubeFaceMapAt (Fin.last (m + 2))))`.
- `mapCubeFunctor`, `mapCubeFunctorCubeComplexIso`: reindexes a cube functor along any crossing
  bijection `e : Fin n ≃ Fin m'`.
- `r3Cube`, `r3CornerCube`, `r3Sub`: reindexed `(m + 3)`-cubes for `D` (`isDp = false`) and
  `D.reidemeisterThree c` (`isDp = true`), placing the three R3 triangle crossings at the last
  three coordinates in the order prescribed by `r3CrossPerm`.
- `r3CornerNatIso`, `r3CornerNatIso_edge_comm`, `r3CornerNatIso_trans`, `r3CornerNatIso_refl`:
  unified natural isomorphisms between loop-free corners and their saddle-commutation laws.
- `r3LoopBiprodIso`, `r3Edge_comp_projEps_eq_cornerNat`, `r3InclOne_comp_edge_eq_cornerNat`:
  direct-sum splitting `B01 ≅ B00 ⊞ B11` at the unique internal-loop corner and its contraction
  identities.

## References

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000),
  no. 3, 359–426, §5.3.
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, §3.5.3.
- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. **9** (2005),
  1443–1499, §4.3.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex Finset PiTensorProduct DualNumber
open TauCeti TauCeti.Khovanov TauCeti.PDCode
open scoped TensorProduct

namespace PaperLib.KhovanovReidemeister

universe u

private theorem moduleIso_hom_inv_apply {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
    (e : M ≅ N) (x : N) : e.hom (e.inv x) = x := by
  have h := congrArg (fun φ : N ⟶ N ↦ φ x) e.inv_hom_id
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.id_apply] using h

private theorem moduleIso_inv_hom_apply {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
    (e : M ≅ N) (x : M) : e.inv (e.hom x) = x := by
  have h := congrArg (fun φ : M ⟶ M ↦ φ x) e.hom_inv_id
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.id_apply] using h

/-! ### 1. Reindexing lemmas for `inclEpsLinear`, `inclOneLinear`, and `projOneLinear` -/

section ReindexSumHelpers

private theorem reindex_const_trans {ι₁ ι₂ ι₃ : Type*} (R : Type*) [CommRing R]
    (e₁ : ι₁ ≃ ι₂) (e₂ : ι₂ ≃ ι₃) (x : ⨂[R] _ : ι₁, R[ε]) :
    reindex R (fun _ ↦ R[ε]) e₂ (reindex R (fun _ ↦ R[ε]) e₁ x) =
      reindex R (fun _ ↦ R[ε]) (e₁.trans e₂) x :=
  PiTensorProduct.reindex_reindex (R := R) (s := fun _ ↦ R[ε]) e₁ e₂ x

private theorem reindex_sumCongr_inclEpsLinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : Type*) [CommRing R] (e : ι ≃ κ) (x : ⨂[R] _ : ι, R[ε]) :
    reindex R (fun _ ↦ R[ε]) (Equiv.sumCongr e (Equiv.refl Unit)) (inclEpsLinear R ι x) =
      inclEpsLinear R κ (reindex R (fun _ ↦ R[ε]) e x) := by
  have h : (reindex R (fun _ ↦ R[ε]) (Equiv.sumCongr e (Equiv.refl Unit))).toLinearMap.comp
      (inclEpsLinear R ι) = (inclEpsLinear R κ).comp (reindex R (fun _ ↦ R[ε]) e).toLinearMap := by
    refine (circleBasis R ι).ext fun l ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, inclEpsLinear_circleBasis,
      reindex_circleBasis]
    congr 1; funext s; cases s <;> rfl
  exact LinearMap.congr_fun h x

private theorem reindex_sumCongr_inclOneLinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : Type*) [CommRing R] (e : ι ≃ κ) (x : ⨂[R] _ : ι, R[ε]) :
    reindex R (fun _ ↦ R[ε]) (Equiv.sumCongr e (Equiv.refl Unit)) (inclOneLinear R ι x) =
      inclOneLinear R κ (reindex R (fun _ ↦ R[ε]) e x) := by
  have h : (reindex R (fun _ ↦ R[ε]) (Equiv.sumCongr e (Equiv.refl Unit))).toLinearMap.comp
      (inclOneLinear R ι) = (inclOneLinear R κ).comp (reindex R (fun _ ↦ R[ε]) e).toLinearMap := by
    refine (circleBasis R ι).ext fun l ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, inclOneLinear_circleBasis,
      reindex_circleBasis]
    congr 1; funext s; cases s <;> rfl
  exact LinearMap.congr_fun h x

private theorem reindex_symm_projOneLinear_sumCongr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : Type*) [CommRing R] (e : ι ≃ κ) (w : ⨂[R] _ : ι ⊕ Unit, R[ε]) :
    reindex R (fun _ ↦ R[ε]) e.symm
        (projOneLinear R κ (reindex R (fun _ ↦ R[ε]) (Equiv.sumCongr e (Equiv.refl Unit)) w)) =
      projOneLinear R ι w := by
  have h : (reindex R (fun _ ↦ R[ε]) e.symm).toLinearMap.comp
      ((projOneLinear R κ).comp
        (reindex R (fun _ ↦ R[ε]) (Equiv.sumCongr e (Equiv.refl Unit))).toLinearMap) =
      projOneLinear R ι := by
    refine (circleBasis R (ι ⊕ Unit)).ext fun l ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, reindex_circleBasis,
      projOneLinear_circleBasis, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Sum.map_inr, Function.comp_apply]
    split_ifs <;> simp [reindex_circleBasis, Function.comp_def]
  exact LinearMap.congr_fun h w

private theorem cubeComplexMap_zero' {m : ℕ} {R : Type u} [CommRing R]
    {F G : Finset (Fin m) ⥤ ModuleCat.{u} R} :
    NatTrans.cubeComplexMap (0 : F ⟶ G) = 0 :=
  add_right_cancel (b := NatTrans.cubeComplexMap (0 : F ⟶ G)) (by
    rw [zero_add, ← NatTrans.cubeComplexMap_add, zero_add])

end ReindexSumHelpers

/-! ### 3. R3 cube setup, corner isomorphisms, and loop-corner splitting -/

section R3CubeSetup

variable {n m : ℕ} (D : PDCode n) (hD : D.IsPlanar) (c : Fin 3 ↪ Fin n)
  (ht : D.HasReidemeisterThreeTriangle c)
  (extEquiv : { i : Fin n // i ∉ Set.range c } ≃ Fin m)
  (R : Type u) [CommRing R] (j : ℤ)

/-- Over-pair triple of `D` at the three triangle crossings `c 0, c 1, c 2`. -/
def r3Over : Sm3 := Sm3.ofFn fun k ↦ D.overPair (c k)

/-- The over-strand triple at an R3 triangle satisfies the acyclicity predicate. -/
theorem r3Over_acyclic (ht : D.HasReidemeisterThreeTriangle c) :
    r3Acyclic (r3Over D c) = true := by
  apply r3Acyclic_of_imp
  simpa only [r3Over, Sm3.apply_ofFn] using ((hasReidemeisterThreeTriangle_iff D c).mp ht).2.2.2

/-- Crossing reindexing equivalence for `r3Code D c isDp`. -/
def r3Equiv (isDp : Bool) : Fin n ≃ Fin (m + 3) :=
  r3FullEquiv c extEquiv (r3CrossPerm (r3Over D c) isDp)

/-- Reindexed `(m + 3)`-resolution cube of `r3Code D c isDp`. -/
def r3Cube (isDp : Bool) : Finset (Fin (m + 3)) ⥤ ModuleCat.{u} R :=
  mapCubeFunctor (r3Equiv D c extEquiv isDp)
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j)

/-- Chain-complex isomorphism from `(r3Code D c isDp).resolutionCube` to `r3Cube`. -/
def r3CubeComplexIso (isDp : Bool) :
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).cubeComplex ≅
      (r3Cube D hD c ht extEquiv R j isDp).cubeComplex :=
  mapCubeFunctorCubeComplexIso (r3Equiv D c extEquiv isDp) _

/-- Vertex subset of `Fin n` corresponding to corner `(a, b, c_bit)` and exterior subset `S`. -/
def r3Sub (isDp a b c_bit : Bool) (S : Finset (Fin m)) : Finset (Fin n) :=
  (r3Vert m a b c_bit S).map (r3Equiv D c extEquiv isDp).symm.toEmbedding

private theorem card_r3Sub (isDp a b c_bit : Bool) (S : Finset (Fin m)) :
    #(r3Sub D c extEquiv isDp a b c_bit S) = #S + c_bit.toNat + b.toNat + a.toNat := by
  simp [r3Sub, card_r3Vert]

private theorem mem_r3Sub_of_notMem (isDp a b c_bit : Bool) (S : Finset (Fin m))
    {i : Fin n} (hi : i ∉ Set.range c) :
    i ∈ r3Sub D c extEquiv isDp a b c_bit S ↔ extEquiv ⟨i, hi⟩ ∈ S := by
  simp only [r3Sub, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y = Fin.castAdd 3 (extEquiv ⟨(r3Equiv D c extEquiv isDp).symm y, hi⟩) := by
      rw [← r3FullEquiv_apply_notMem c extEquiv (r3CrossPerm (r3Over D c) isDp) hi]
      exact (Equiv.apply_symm_apply _ y).symm
    rw [hy'] at hy
    exact (mem_r3Vert_castAdd a b c_bit S _).mp hy
  · intro hS
    refine ⟨Fin.castAdd 3 (extEquiv ⟨i, hi⟩), (mem_r3Vert_castAdd a b c_bit S _).mpr hS, ?_⟩
    rw [r3Equiv, r3FullEquiv_symm_castAdd]
    simp

private theorem cubeState_r3Sub_outside (isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ : Bool)
    (S : Finset (Fin m)) (i : Fin n) (hi : i ∉ Set.range c) :
    cubeState (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ S) i =
      cubeState (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ S) i := by
  simp only [cubeState_apply, decide_eq_decide]
  rw [mem_r3Sub_of_notMem D c extEquiv isDp₁ a₁ b₁ c₁ S hi,
    mem_r3Sub_of_notMem D c extEquiv isDp₂ a₂ b₂ c₂ S hi]

private theorem mem_r3Sub_c (isDp a b c_bit : Bool) (S : Finset (Fin m)) (k : Fin 3) :
    c k ∈ r3Sub D c extEquiv isDp a b c_bit S ↔
      (match r3CrossPerm (r3Over D c) isDp k with
       | ⟨0, _⟩ => c_bit
       | ⟨1, _⟩ => b
       | ⟨2, _⟩ => a) = true := by
  simp only [r3Sub, Finset.mem_map, Equiv.coe_toEmbedding]
  have hck : (r3Equiv D c extEquiv isDp) (c k) = Fin.natAdd m (r3CrossPerm (r3Over D c) isDp k) :=
    r3FullEquiv_apply_c c extEquiv (r3CrossPerm (r3Over D c) isDp) k
  constructor
  · rintro ⟨y, hy, hyeq⟩
    have hy' : y = Fin.natAdd m (r3CrossPerm (r3Over D c) isDp k) := by
      rw [← hck, ← hyeq, Equiv.apply_symm_apply]
    rw [hy'] at hy
    generalize hp : r3CrossPerm (r3Over D c) isDp k = p at hy ⊢
    fin_cases p
    · exact (mem_r3Vert_natAdd_zero a b c_bit S).mp hy
    · exact (mem_r3Vert_natAdd_one a b c_bit S).mp hy
    · exact (mem_r3Vert_natAdd_two a b c_bit S).mp hy
  · intro hbit
    refine ⟨Fin.natAdd m (r3CrossPerm (r3Over D c) isDp k), ?_, ?_⟩
    · generalize hp : r3CrossPerm (r3Over D c) isDp k = p at hbit ⊢
      fin_cases p
      · exact (mem_r3Vert_natAdd_zero a b c_bit S).mpr hbit
      · exact (mem_r3Vert_natAdd_one a b c_bit S).mpr hbit
      · exact (mem_r3Vert_natAdd_two a b c_bit S).mpr hbit
    · rw [← hck, Equiv.symm_apply_apply]

private theorem r3Code_overPair_c (isDp : Bool) (k : Fin 3) :
    (r3Code D c isDp).overPair (c k) =
      if isDp then (r3Over D c).apply (![2, 1, 0] k) else (r3Over D c).apply k := by
  cases isDp
  · simp [r3Over]
  · simp only [r3Code_true, reidemeisterThree_overPair, ↓reduceIte, r3Over, Sm3.apply_ofFn]
    fin_cases k
    · simp
    · have h10 : c 1 ≠ c 0 := fun h ↦ absurd (c.injective h) (by decide)
      have h12 : c 1 ≠ c 2 := fun h ↦ absurd (c.injective h) (by decide)
      simp [Equiv.swap_apply_of_ne_of_ne h10 h12]
    · simp

private theorem r3LocalSm_r3Sub (isDp a b c_bit : Bool) (S : Finset (Fin m)) :
    r3LocalSm D c isDp (cubeState (r3Sub D c extEquiv isDp a b c_bit S)) =
      r3CornerSm (r3Over D c) isDp a b c_bit := by
  apply Sm3.ext
  intro k
  rw [r3LocalSm_apply, r3CornerSm_apply]
  have hmem := mem_r3Sub_c D c extEquiv isDp a b c_bit S k
  have hov := r3Code_overPair_c D c isDp k
  generalize hp : r3CrossPerm (r3Over D c) isDp k = p at hmem ⊢
  set bit : Bool := match p with | 0 => c_bit | 1 => b | 2 => a
  have hmem' : c k ∈ r3Sub D c extEquiv isDp a b c_bit S ↔ bit = true := by
    fin_cases p <;> simpa [bit] using hmem
  have hcs : cubeState (r3Sub D c extEquiv isDp a b c_bit S) (c k) = !bit := by
    rw [cubeState_apply]
    cases hbit : bit
    · have hnm : c k ∉ r3Sub D c extEquiv isDp a b c_bit S := by simp [hmem', hbit]
      simp [hnm]
    · have hm : c k ∈ r3Sub D c extEquiv isDp a b c_bit S := by simp [hmem', hbit]
      simp [hm]
  cases hbit : bit
  · rw [hbit] at hcs
    rw [smoothingChoice_of_true _ hcs, hov]
    fin_cases p <;> simp_all [bit]
  · rw [hbit] at hcs
    rw [smoothingChoice_of_false _ hcs, hov]
    fin_cases p <;> simp_all [bit]

private theorem r3Sub_insert_outside (isDp a b c_bit : Bool) (S : Finset (Fin m)) (x : Fin m) :
    r3Sub D c extEquiv isDp a b c_bit (insert x S) =
      insert (extEquiv.symm x).1 (r3Sub D c extEquiv isDp a b c_bit S) := by
  simp only [r3Sub, r3Vert_insert_castAdd, Finset.map_insert, Equiv.coe_toEmbedding]
  rw [r3Equiv, r3FullEquiv_symm_castAdd]

private theorem notMem_r3Sub_outside (isDp a b c_bit : Bool) {S : Finset (Fin m)} {x : Fin m}
    (hx : x ∉ S) : (extEquiv.symm x).1 ∉ r3Sub D c extEquiv isDp a b c_bit S := by
  rw [mem_r3Sub_of_notMem D c extEquiv isDp a b c_bit S (extEquiv.symm x).2]
  simpa using hx

/-- Flipping coordinate `c` inserts the 0-th ordered triangle crossing into `r3Sub`. -/
theorem r3Sub_flip_c (isDp a b : Bool) (S : Finset (Fin m)) :
    r3Sub D c extEquiv isDp a b true S =
      insert (c ((r3CrossPerm (r3Over D c) isDp).symm 0))
        (r3Sub D c extEquiv isDp a b false S) := by
  simp only [r3Sub, r3Vert_flip_c, Finset.map_insert, Equiv.coe_toEmbedding]
  rw [r3Equiv, r3FullEquiv_symm_natAdd]

/-- The 0-th ordered triangle crossing is not in `r3Sub ... a b false S`. -/
theorem notMem_r3Sub_flip_c (isDp a b : Bool) (S : Finset (Fin m)) :
    c ((r3CrossPerm (r3Over D c) isDp).symm 0) ∉ r3Sub D c extEquiv isDp a b false S := by
  rw [mem_r3Sub_c, Equiv.apply_symm_apply]; simp

/-- Flipping coordinate `b` inserts the 1-st ordered triangle crossing into `r3Sub`. -/
theorem r3Sub_flip_b (isDp a c_bit : Bool) (S : Finset (Fin m)) :
    r3Sub D c extEquiv isDp a true c_bit S =
      insert (c ((r3CrossPerm (r3Over D c) isDp).symm 1))
        (r3Sub D c extEquiv isDp a false c_bit S) := by
  simp only [r3Sub, r3Vert_flip_b, Finset.map_insert, Equiv.coe_toEmbedding]
  rw [r3Equiv, r3FullEquiv_symm_natAdd]

/-- The 1-st ordered triangle crossing is not in `r3Sub ... a false c_bit S`. -/
theorem notMem_r3Sub_flip_b (isDp a c_bit : Bool) (S : Finset (Fin m)) :
    c ((r3CrossPerm (r3Over D c) isDp).symm 1) ∉ r3Sub D c extEquiv isDp a false c_bit S := by
  rw [mem_r3Sub_c, Equiv.apply_symm_apply]; simp

/-- Flipping coordinate `a` inserts the 2-nd ordered triangle crossing into `r3Sub`. -/
theorem r3Sub_flip_a (isDp b c_bit : Bool) (S : Finset (Fin m)) :
    r3Sub D c extEquiv isDp true b c_bit S =
      insert (c ((r3CrossPerm (r3Over D c) isDp).symm 2))
        (r3Sub D c extEquiv isDp false b c_bit S) := by
  simp only [r3Sub, r3Vert_flip_a, Finset.map_insert, Equiv.coe_toEmbedding]
  rw [r3Equiv, r3FullEquiv_symm_natAdd]

/-- The 2-nd ordered triangle crossing is not in `r3Sub ... false b c_bit S`. -/
theorem notMem_r3Sub_flip_a (isDp b c_bit : Bool) (S : Finset (Fin m)) :
    c ((r3CrossPerm (r3Over D c) isDp).symm 2) ∉ r3Sub D c extEquiv isDp false b c_bit S := by
  rw [mem_r3Sub_c, Equiv.apply_symm_apply]; simp

/-- Canonical equality isomorphism identifying `(r3CornerCube (r3Cube ...)).obj S` with the
ambient `resolutionCube` object at `r3Sub`. -/
def r3CornerObjIso (isDp a b c_bit : Bool) (S : Finset (Fin m)) :
    (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) a b c_bit).obj S ≅
      ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).obj
        (r3Sub D c extEquiv isDp a b c_bit S) :=
  eqToIso (by rw [r3CornerCube_obj]; rfl)

private theorem r3CornerCube_map_eq (isDp a b c_bit : Bool) {S T : Finset (Fin m)} (f : S ⟶ T) :
    (r3CornerObjIso D hD c ht extEquiv R j isDp a b c_bit S).inv ≫
      (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) a b c_bit).map f ≫
      (r3CornerObjIso D hD c ht extEquiv R j isDp a b c_bit T).hom =
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).map
      (homOfLE (Finset.map_subset_map.mpr (r3Vert_mono a b c_bit (leOfHom f)))) :=
  r3CornerCube_map_mapCubeFunctor (r3Equiv D c extEquiv isDp)
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j) a b c_bit f

/-! #### 4a. Unified loop-free corner natural isomorphism -/

/-- Natural isomorphism between any two loop-free corners of `r3Cube` sharing the same vertex
cardinality offset and boundary-port matching. -/
def r3CornerNatIso (isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ : Bool)
    (hcard : a₁.toNat + b₁.toNat + c₁.toNat = a₂.toNat + b₂.toNat + c₂.toNat)
    (hlf₁ : r3LoopFree isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁ b₁ c₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂ b₂ c₂) = true)
    (hmatch : ∀ p, r3PortMatch isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁ b₁ c₁) p =
      r3PortMatch isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂ b₂ c₂) p) :
    r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₁) a₁ b₁ c₁ ≅
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₂) a₂ b₂ c₂ := by
  let hP₁ := r3Code_isPlanar D c ht.arcs hD isDp₁
  let hP₂ := r3Code_isPlanar D c ht.arcs hD isDp₂
  let isoAt (S : Finset (Fin m)) :
      (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₁) a₁ b₁ c₁).obj S ≅
        (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₂) a₂ b₂ c₂).obj S :=
    r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ S ≪≫
      ((r3Code D c isDp₁).resolutionCubeObjCongr hP₁ R j hP₂
        (tangleResolvedCircleEquiv D c ht.arcs isDp₁ isDp₂
          (cubeState (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ S))
          (cubeState (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ S))
          (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ S)
          (by rw [r3LocalSm_r3Sub]; exact hlf₁)
          (by rw [r3LocalSm_r3Sub]; exact hlf₂)
          (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmatch p))
        (by rw [card_r3Sub, card_r3Sub]; omega)).toModuleIso ≪≫
      (r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂ b₂ c₂ S).symm
  refine NatIso.ofComponents isoAt (fun {S T} f ↦ ?_)
  exact cube_nat_of_covBy R (fun U ↦ (isoAt U).hom) (fun {U V} hcov ↦ by
    obtain ⟨x, hxU, rfl⟩ := hcov.exists_finset_insert
    rw [← cancel_mono (r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂ b₂ c₂ (insert x U)).hom,
      ← cancel_epi (r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ U).inv]
    simp only [Category.assoc]
    have hle₁ : r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ U ⊆
        r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ (insert x U) := by
      rw [r3Sub_insert_outside]; exact Finset.subset_insert _ _
    have hle₂ : r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ U ⊆
        r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ (insert x U) := by
      rw [r3Sub_insert_outside]; exact Finset.subset_insert _ _
    have hL : (r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ U).inv ≫
        (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₁) a₁ b₁ c₁).map
          (homOfLE hcov.le) ≫ (isoAt (insert x U)).hom ≫
        (r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂ b₂ c₂ (insert x U)).hom =
      ((r3Code D c isDp₁).resolutionCube hP₁ R j).map (homOfLE hle₁) ≫
        ((r3Code D c isDp₁).resolutionCubeObjCongr hP₁ R j hP₂
          (tangleResolvedCircleEquiv D c ht.arcs isDp₁ isDp₂
            (cubeState (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ (insert x U)))
            (cubeState (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ (insert x U)))
            (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ (insert x U))
            (by rw [r3LocalSm_r3Sub]; exact hlf₁)
            (by rw [r3LocalSm_r3Sub]; exact hlf₂)
            (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmatch p))
          (by rw [card_r3Sub, card_r3Sub]; omega)).toModuleIso.hom := by
      have hsub := r3CornerCube_map_eq D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ (homOfLE hcov.le)
      dsimp only [isoAt, Iso.trans_hom, Iso.symm_hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [reassoc_of% hsub]
      congr 2
    have hR : (r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ U).inv ≫
        (isoAt U).hom ≫
        (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₂) a₂ b₂ c₂).map
          (homOfLE hcov.le) ≫
        (r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂ b₂ c₂ (insert x U)).hom =
      ((r3Code D c isDp₁).resolutionCubeObjCongr hP₁ R j hP₂
        (tangleResolvedCircleEquiv D c ht.arcs isDp₁ isDp₂
          (cubeState (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ U))
          (cubeState (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ U))
          (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ U)
          (by rw [r3LocalSm_r3Sub]; exact hlf₁)
          (by rw [r3LocalSm_r3Sub]; exact hlf₂)
          (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmatch p))
        (by rw [card_r3Sub, card_r3Sub]; omega)).toModuleIso.hom ≫
      ((r3Code D c isDp₂).resolutionCube hP₂ R j).map (homOfLE hle₂) := by
      have hsub := r3CornerCube_map_eq D hD c ht extEquiv R j isDp₂ a₂ b₂ c₂ (homOfLE hcov.le)
      dsimp only [isoAt, Iso.trans_hom, Iso.symm_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [hsub]
      congr 2
    rw [hL, hR]
    ext v
    apply (r3Code D c isDp₂).resolutionCubeι_injective hP₂ R j
      (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ (insert x U))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have h1 := (r3Code D c isDp₁).resolutionCubeι_resolutionCubeObjCongr hP₁ R j hP₂ (j' := j)
      (tangleResolvedCircleEquiv D c ht.arcs isDp₁ isDp₂
        (cubeState (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ (insert x U)))
        (cubeState (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ (insert x U)))
        (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ (insert x U))
        (by rw [r3LocalSm_r3Sub]; exact hlf₁)
        (by rw [r3LocalSm_r3Sub]; exact hlf₂)
        (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmatch p))
      (by rw [card_r3Sub, card_r3Sub]; omega)
    have h2 := (r3Code D c isDp₁).resolutionCubeι_resolutionCubeObjCongr hP₁ R j hP₂ (j' := j)
      (tangleResolvedCircleEquiv D c ht.arcs isDp₁ isDp₂
        (cubeState (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ U))
        (cubeState (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ U))
        (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ U)
        (by rw [r3LocalSm_r3Sub]; exact hlf₁)
        (by rw [r3LocalSm_r3Sub]; exact hlf₂)
        (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmatch p))
      (by rw [card_r3Sub, card_r3Sub]; omega)
    have hnm₁ := notMem_r3Sub_outside D c extEquiv isDp₁ a₁ b₁ c₁ hxU
    have hnm₂ := notMem_r3Sub_outside D c extEquiv isDp₂ a₂ b₂ c₂ hxU
    have hcov₁ : r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ U ⋖
        r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ (insert x U) := by
      rw [r3Sub_insert_outside]; exact Finset.covBy_insert hnm₁
    have hcov₂ : r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ U ⋖
        r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ (insert x U) := by
      rw [r3Sub_insert_outside]; exact Finset.covBy_insert hnm₂
    have hmem₁ : (extEquiv.symm x).1 ∈ r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ (insert x U) := by
      rw [r3Sub_insert_outside]; exact Finset.mem_insert_self _ _
    have hmem₂ : (extEquiv.symm x).1 ∈ r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ (insert x U) := by
      rw [r3Sub_insert_outside]; exact Finset.mem_insert_self _ _
    have hst₁ := cubeState_eq_of_covBy hcov₁ hnm₁ hmem₁
    have hc₁ := cubeState_ne_of_notMem_of_mem hnm₁ hmem₁
    have hst₂ := cubeState_eq_of_covBy hcov₂ hnm₂ hmem₂
    have hc₂ := cubeState_ne_of_notMem_of_mem hnm₂ hmem₂
    have he₁ (w) := congrArg (fun φ ↦ φ w)
      ((r3Code D c isDp₁).resolutionCube_map_homOfLE_comp_resolutionCubeι hP₁ R j
        (r3Sub_insert_outside D c extEquiv isDp₁ a₁ b₁ c₁ U x).symm hle₁ hst₁ hc₁
        (hP₁.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₁ hc₁))
    have he₂ (w) := congrArg (fun φ ↦ φ w)
      ((r3Code D c isDp₂).resolutionCube_map_homOfLE_comp_resolutionCubeι hP₂ R j
        (r3Sub_insert_outside D c extEquiv isDp₂ a₂ b₂ c₂ U x).symm hle₂ hst₂ hc₂
        (hP₂.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₂ hc₂))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at he₁ he₂
    simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_coe]
    change (r3Code D c isDp₂).resolutionCubeι hP₂ R j _ _ =
      (r3Code D c isDp₂).resolutionCubeι hP₂ R j _ _
    rw [h1, he₁, he₂, h2]
    exact LinearMap.congr_fun
      (tangleResolvedCircleEquiv_resolutionEdgeMap D c ht.arcs isDp₁ isDp₂
        hst₁ hc₁ (hP₁.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₁ hc₁)
        hst₂ hc₂ (hP₂.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₂ hc₂)
        (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ U)
        (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ (insert x U))
        (by rw [r3LocalSm_r3Sub]; exact hlf₁)
        (by rw [r3LocalSm_r3Sub]; exact hlf₂)
        (by rw [r3LocalSm_r3Sub]; exact hlf₁)
        (by rw [r3LocalSm_r3Sub]; exact hlf₂)
        (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmatch p)
        (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmatch p) R)
      ((r3Code D c isDp₁).resolutionCubeι hP₁ R j (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ U) v)) f

private theorem r3CornerNatIso_hom_comp_ι (isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ : Bool)
    (hcard : a₁.toNat + b₁.toNat + c₁.toNat = a₂.toNat + b₂.toNat + c₂.toNat)
    (hlf₁ : r3LoopFree isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁ b₁ c₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂ b₂ c₂) = true)
    (hmatch : ∀ p, r3PortMatch isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁ b₁ c₁) p =
      r3PortMatch isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂ b₂ c₂) p)
    (S : Finset (Fin m)) (x) :
    (r3Code D c isDp₂).resolutionCubeι (r3Code_isPlanar D c ht.arcs hD isDp₂) R j
        (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ S)
        ((r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂ b₂ c₂ S).hom
          ((r3CornerNatIso D hD c ht extEquiv R j isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂
            hcard hlf₁ hlf₂ hmatch).hom.app S x)) =
      reindex R (fun _ ↦ R[ε])
        (tangleResolvedCircleEquiv D c ht.arcs isDp₁ isDp₂
          (cubeState (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ S))
          (cubeState (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ S))
          (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ S)
          (by rw [r3LocalSm_r3Sub]; exact hlf₁)
          (by rw [r3LocalSm_r3Sub]; exact hlf₂)
          (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmatch p))
        ((r3Code D c isDp₁).resolutionCubeι (r3Code_isPlanar D c ht.arcs hD isDp₁) R j
          (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ S).hom x)) := by
  dsimp only [r3CornerNatIso, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [moduleIso_hom_inv_apply]
  exact (r3Code D c isDp₁).resolutionCubeι_resolutionCubeObjCongr _ R j _ (j' := j) _ _ _

/-- Generic single-edge commutation for `r3CornerNatIso`. -/
theorem r3CornerNatIso_edge_comm
    {isDp₁ isDp₂ a₁ b₁ c₁ a₁' b₁' c₁' a₂ b₂ c₂ a₂' b₂' c₂' : Bool}
    {e₁ : r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₁) a₁ b₁ c₁ ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₁) a₁' b₁' c₁'}
    {e₂ : r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₂) a₂ b₂ c₂ ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp₂) a₂' b₂' c₂'}
    {cr₁ cr₂ : Fin n}
    (hsub₁ : ∀ S, r3Sub D c extEquiv isDp₁ a₁' b₁' c₁' S =
      insert cr₁ (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ S))
    (hnm₁ : ∀ S, cr₁ ∉ r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ S)
    (he₁ : ∀ S, (r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ S).inv ≫ e₁.app S ≫
        (r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁' b₁' c₁' S).hom =
      ((r3Code D c isDp₁).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp₁) R j).map
        (homOfLE (by rw [hsub₁ S]; exact Finset.subset_insert _ _)))
    (hsub₂ : ∀ S, r3Sub D c extEquiv isDp₂ a₂' b₂' c₂' S =
      insert cr₂ (r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ S))
    (hnm₂ : ∀ S, cr₂ ∉ r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ S)
    (he₂ : ∀ S, (r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂ b₂ c₂ S).inv ≫ e₂.app S ≫
        (r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂' b₂' c₂' S).hom =
      ((r3Code D c isDp₂).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp₂) R j).map
        (homOfLE (by rw [hsub₂ S]; exact Finset.subset_insert _ _)))
    (hcs : a₁.toNat + b₁.toNat + c₁.toNat = a₂.toNat + b₂.toNat + c₂.toNat)
    (hct : a₁'.toNat + b₁'.toNat + c₁'.toNat = a₂'.toNat + b₂'.toNat + c₂'.toNat)
    (hlfs₁ : r3LoopFree isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁ b₁ c₁) = true)
    (hlfs₂ : r3LoopFree isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂ b₂ c₂) = true)
    (hlft₁ : r3LoopFree isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁' b₁' c₁') = true)
    (hlft₂ : r3LoopFree isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂' b₂' c₂') = true)
    (hms : ∀ p, r3PortMatch isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁ b₁ c₁) p =
      r3PortMatch isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂ b₂ c₂) p)
    (hmt : ∀ p, r3PortMatch isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁' b₁' c₁') p =
      r3PortMatch isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂' b₂' c₂') p) :
    e₁ ≫ (r3CornerNatIso D hD c ht extEquiv R j isDp₁ isDp₂ a₁' b₁' c₁' a₂' b₂' c₂'
        hct hlft₁ hlft₂ hmt).hom =
      (r3CornerNatIso D hD c ht extEquiv R j isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂
        hcs hlfs₁ hlfs₂ hms).hom ≫ e₂ := by
  let hP₁ := r3Code_isPlanar D c ht.arcs hD isDp₁
  let hP₂ := r3Code_isPlanar D c ht.arcs hD isDp₂
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂' b₂' c₂' S).toLinearEquiv.injective
  apply (r3Code D c isDp₂).resolutionCubeι_injective hP₂ R j
    (r3Sub D c extEquiv isDp₂ a₂' b₂' c₂' S)
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    Iso.toLinearEquiv_apply]
  rw [r3CornerNatIso_hom_comp_ι]
  have hle₁ : r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ S ⊆ r3Sub D c extEquiv isDp₁ a₁' b₁' c₁' S := by
    rw [hsub₁ S]; exact Finset.subset_insert _ _
  have hle₂ : r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ S ⊆ r3Sub D c extEquiv isDp₂ a₂' b₂' c₂' S := by
    rw [hsub₂ S]; exact Finset.subset_insert _ _
  have hcov₁ : r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ S ⋖
      r3Sub D c extEquiv isDp₁ a₁' b₁' c₁' S := by rw [hsub₁ S]; exact Finset.covBy_insert (hnm₁ S)
  have hcov₂ : r3Sub D c extEquiv isDp₂ a₂ b₂ c₂ S ⋖
      r3Sub D c extEquiv isDp₂ a₂' b₂' c₂' S := by rw [hsub₂ S]; exact Finset.covBy_insert (hnm₂ S)
  have hmem₁ : cr₁ ∈ r3Sub D c extEquiv isDp₁ a₁' b₁' c₁' S := by
    rw [hsub₁ S]; exact Finset.mem_insert_self _ _
  have hmem₂ : cr₂ ∈ r3Sub D c extEquiv isDp₂ a₂' b₂' c₂' S := by
    rw [hsub₂ S]; exact Finset.mem_insert_self _ _
  have hst₁ := cubeState_eq_of_covBy hcov₁ (hnm₁ S) hmem₁
  have hc₁ := cubeState_ne_of_notMem_of_mem (hnm₁ S) hmem₁
  have hst₂ := cubeState_eq_of_covBy hcov₂ (hnm₂ S) hmem₂
  have hc₂ := cubeState_ne_of_notMem_of_mem (hnm₂ S) hmem₂
  have hstep₁ : (r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁' b₁' c₁' S).hom (e₁.app S x) =
      ((r3Code D c isDp₁).resolutionCube hP₁ R j).map (homOfLE hle₁)
        ((r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ S).hom x) := by
    have h := congrArg (fun φ ↦ φ ((r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ S).hom x))
      (he₁ S)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [moduleIso_inv_hom_apply] at h
    exact h
  have hstep₂ : (r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂' b₂' c₂' S).hom
        (e₂.app S ((r3CornerNatIso D hD c ht extEquiv R j isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂
          hcs hlfs₁ hlfs₂ hms).hom.app S x)) =
      ((r3Code D c isDp₂).resolutionCube hP₂ R j).map (homOfLE hle₂)
        ((r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂ b₂ c₂ S).hom
          ((r3CornerNatIso D hD c ht extEquiv R j isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂
            hcs hlfs₁ hlfs₂ hms).hom.app S x)) := by
    have h := congrArg (fun φ ↦ φ ((r3CornerObjIso D hD c ht extEquiv R j isDp₂ a₂ b₂ c₂ S).hom
        ((r3CornerNatIso D hD c ht extEquiv R j isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂
          hcs hlfs₁ hlfs₂ hms).hom.app S x))) (he₂ S)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [moduleIso_inv_hom_apply] at h
    exact h
  rw [hstep₁, hstep₂]
  have hr₁ (w) := congrArg (fun φ ↦ φ w)
    ((r3Code D c isDp₁).resolutionCube_map_homOfLE_comp_resolutionCubeι hP₁ R j
      (hsub₁ S).symm hle₁ hst₁ hc₁
      (hP₁.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₁ hc₁))
  have hr₂ (w) := congrArg (fun φ ↦ φ w)
    ((r3Code D c isDp₂).resolutionCube_map_homOfLE_comp_resolutionCubeι hP₂ R j
      (hsub₂ S).symm hle₂ hst₂ hc₂
      (hP₂.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₂ hc₂))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hr₁ hr₂
  rw [hr₁, hr₂, r3CornerNatIso_hom_comp_ι]
  exact LinearMap.congr_fun
    (tangleResolvedCircleEquiv_resolutionEdgeMap D c ht.arcs isDp₁ isDp₂
      hst₁ hc₁ (hP₁.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₁ hc₁)
      hst₂ hc₂ (hP₂.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₂ hc₂)
      (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂ S)
      (cubeState_r3Sub_outside D c extEquiv isDp₁ isDp₂ a₁' b₁' c₁' a₂' b₂' c₂' S)
      (by rw [r3LocalSm_r3Sub]; exact hlfs₁)
      (by rw [r3LocalSm_r3Sub]; exact hlfs₂)
      (by rw [r3LocalSm_r3Sub]; exact hlft₁)
      (by rw [r3LocalSm_r3Sub]; exact hlft₂)
      (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hms p)
      (by intro p; rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmt p) R)
    ((r3Code D c isDp₁).resolutionCubeι hP₁ R j (r3Sub D c extEquiv isDp₁ a₁ b₁ c₁ S)
      ((r3CornerObjIso D hD c ht extEquiv R j isDp₁ a₁ b₁ c₁ S).hom x))

/-- Transitivity of `r3CornerNatIso`. -/
theorem r3CornerNatIso_trans
    {isDp₁ isDp₂ isDp₃ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : Bool}
    (hc₁₂ : a₁.toNat + b₁.toNat + c₁.toNat = a₂.toNat + b₂.toNat + c₂.toNat)
    (hc₂₃ : a₂.toNat + b₂.toNat + c₂.toNat = a₃.toNat + b₃.toNat + c₃.toNat)
    (hlf₁ : r3LoopFree isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁ b₁ c₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂ b₂ c₂) = true)
    (hlf₃ : r3LoopFree isDp₃ (r3CornerSm (r3Over D c) isDp₃ a₃ b₃ c₃) = true)
    (hm₁₂ : ∀ p, r3PortMatch isDp₁ (r3CornerSm (r3Over D c) isDp₁ a₁ b₁ c₁) p =
      r3PortMatch isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂ b₂ c₂) p)
    (hm₂₃ : ∀ p, r3PortMatch isDp₂ (r3CornerSm (r3Over D c) isDp₂ a₂ b₂ c₂) p =
      r3PortMatch isDp₃ (r3CornerSm (r3Over D c) isDp₃ a₃ b₃ c₃) p) :
    (r3CornerNatIso D hD c ht extEquiv R j isDp₁ isDp₂ a₁ b₁ c₁ a₂ b₂ c₂
        hc₁₂ hlf₁ hlf₂ hm₁₂).hom ≫
      (r3CornerNatIso D hD c ht extEquiv R j isDp₂ isDp₃ a₂ b₂ c₂ a₃ b₃ c₃
        hc₂₃ hlf₂ hlf₃ hm₂₃).hom =
    (r3CornerNatIso D hD c ht extEquiv R j isDp₁ isDp₃ a₁ b₁ c₁ a₃ b₃ c₃
      (hc₁₂.trans hc₂₃) hlf₁ hlf₃ (fun p ↦ (hm₁₂ p).trans (hm₂₃ p))).hom := by
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp₃ a₃ b₃ c₃ S).toLinearEquiv.injective
  apply (r3Code D c isDp₃).resolutionCubeι_injective (r3Code_isPlanar D c ht.arcs hD isDp₃) R j
    (r3Sub D c extEquiv isDp₃ a₃ b₃ c₃ S)
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    Iso.toLinearEquiv_apply]
  rw [r3CornerNatIso_hom_comp_ι, r3CornerNatIso_hom_comp_ι, r3CornerNatIso_hom_comp_ι,
    reindex_const_trans, tangleResolvedCircleEquiv_trans]

/-- Reflexivity of `r3CornerNatIso`. -/
theorem r3CornerNatIso_refl (isDp a b c_bit : Bool)
    (hlf : r3LoopFree isDp (r3CornerSm (r3Over D c) isDp a b c_bit) = true) :
    (r3CornerNatIso D hD c ht extEquiv R j isDp isDp a b c_bit a b c_bit
        rfl hlf hlf (fun _ ↦ rfl)).hom = 𝟙 _ := by
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp a b c_bit S).toLinearEquiv.injective
  apply (r3Code D c isDp).resolutionCubeι_injective (r3Code_isPlanar D c ht.arcs hD isDp) R j _
  simp only [NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply, Iso.toLinearEquiv_apply]
  rw [r3CornerNatIso_hom_comp_ι, tangleResolvedCircleEquiv_refl]
  simp

/-! #### 4b. Loop-corner `B01 ≅ B00 ⊞ B11` splitting -/

private def r3LoopEquiv00 (isDp : Bool) (S : Finset (Fin m)) :
    (r3Code D c isDp).ResolvedCircle
        (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false true S)) ≃
      (r3Code D c isDp).ResolvedCircle
        (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false false S)) ⊕ Unit :=
  tangleLoopResolvedCircleEquiv D c ht.arcs isDp
    (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false true S))
    (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false false S))
    (cubeState_r3Sub_outside D c extEquiv isDp isDp _ false true _ false false S)
    (by rw [r3LocalSm_r3Sub]; exact r3Corner_B01_eq_loopSm _ (r3Over_acyclic D c ht) isDp)
    (by
      rw [r3LocalSm_r3Sub]
      exact r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp _ false false (by simp))
    (fun p ↦ by
      rw [r3LocalSm_r3Sub, ← r3Corner_B01_eq_loopSm (r3Over D c) (r3Over_acyclic D c ht) isDp]
      exact (r3Corner_B00_B01_match _ (r3Over_acyclic D c ht) isDp p).symm)

private def r3LoopEquiv11 (isDp : Bool) (S : Finset (Fin m)) :
    (r3Code D c isDp).ResolvedCircle
        (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false true S)) ≃
      (r3Code D c isDp).ResolvedCircle
        (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) true true S)) ⊕ Unit :=
  tangleLoopResolvedCircleEquiv D c ht.arcs isDp
    (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false true S))
    (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) true true S))
    (cubeState_r3Sub_outside D c extEquiv isDp isDp _ false true _ true true S)
    (by rw [r3LocalSm_r3Sub]; exact r3Corner_B01_eq_loopSm _ (r3Over_acyclic D c ht) isDp)
    (by
      rw [r3LocalSm_r3Sub]
      exact r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp _ true true (by simp))
    (fun p ↦ by
      rw [r3LocalSm_r3Sub, ← r3Corner_B01_eq_loopSm (r3Over D c) (r3Over_acyclic D c ht) isDp]
      exact (r3Corner_B11_B01_match _ (r3Over_acyclic D c ht) isDp p).symm)

private def r3B00toB11Equiv (isDp : Bool) (S : Finset (Fin m)) :
    (r3Code D c isDp).ResolvedCircle
        (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false false S)) ≃
      (r3Code D c isDp).ResolvedCircle
        (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) true true S)) :=
  tangleResolvedCircleEquiv D c ht.arcs isDp isDp
    (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false false S))
    (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) true true S))
    (cubeState_r3Sub_outside D c extEquiv isDp isDp _ false false _ true true S)
    (by
      rw [r3LocalSm_r3Sub]
      exact r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp _ false false (by simp))
    (by
      rw [r3LocalSm_r3Sub]
      exact r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp _ true true (by simp))
    (fun p ↦ by
      rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub,
        r3Corner_B00_B01_match _ (r3Over_acyclic D c ht) isDp p,
        ← r3Corner_B11_B01_match _ (r3Over_acyclic D c ht) isDp p])

private theorem r3LoopEquiv11_eq (isDp : Bool) (S : Finset (Fin m)) :
    r3LoopEquiv11 D c ht extEquiv isDp S =
      (r3LoopEquiv00 D c ht extEquiv isDp S).trans
        (Equiv.sumCongr (r3B00toB11Equiv D c ht extEquiv isDp S) (Equiv.refl Unit)) := by
  ext C
  have hsm : r3LocalSm D c isDp
      (cubeState (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false true S)) = r3LoopSm := by
    rw [r3LocalSm_r3Sub]; exact r3Corner_B01_eq_loopSm _ (r3Over_acyclic D c ht) isDp
  rcases loop_resolvedCircle_cases D c ht.arcs isDp _ hsm C with
    ⟨u, rfl⟩ | ⟨i, hi, k, rfl⟩ | ⟨p, rfl⟩ | rfl
  · simp [r3LoopEquiv11, r3LoopEquiv00, r3B00toB11Equiv, tangleLoopResolvedCircleEquiv_inr,
      tangleResolvedCircleEquiv_inr]
  · simp only [r3LoopEquiv11, r3LoopEquiv00, r3B00toB11Equiv, Equiv.trans_apply]
    rw [tangleLoopResolvedCircleEquiv_inl_outside D c ht.arcs isDp _ _ _ _ _ _ hi,
      tangleLoopResolvedCircleEquiv_inl_outside D c ht.arcs isDp _ _ _ _ _ _ hi]
    simp only [Equiv.sumCongr_apply, Sum.map_inl]
    congr 1
    exact (tangleResolvedCircleEquiv_inl_outside D c ht.arcs isDp isDp _ _ _ _ _ _ hi k).symm
  · simp [r3LoopEquiv11, r3LoopEquiv00, r3B00toB11Equiv, tangleLoopResolvedCircleEquiv_inl_extHalf,
      tangleResolvedCircleEquiv_inl_extHalf]
  · simp [r3LoopEquiv11, r3LoopEquiv00, tangleLoopResolvedCircleEquiv_inl_loopRep]

private def r3LoopProjEpsApp (isDp : Bool) (S : Finset (Fin m)) :
    (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true).obj S ⟶
      (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp)
        (r3TIso (r3Over D c)) false false).obj S :=
  let t := r3TIso (r3Over D c)
  let hP := r3Code_isPlanar D c ht.arcs hD isDp
  let el := r3LoopEquiv00 D c ht extEquiv isDp S
  (r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom ≫
    ModuleCat.ofHom (
      ((r3Code D c isDp).resolutionCubeVertexEquiv hP R j
          (r3Sub D c extEquiv isDp t false false S)).symm.toLinearMap.comp <|
        (((projEpsLinear R _).comp (reindex R (fun _ ↦ R[ε]) el).toLinearMap).restrict
          fun x hx ↦ by
            have hx' := (isHomogeneous_reindex (R := R) el).map_mem hx
            have hmem := projEpsLinear_mem_piece R hx'
            have hdeg : j - (#(r3Sub D c extEquiv isDp t false true S) : ℤ) + 1 =
                j - (#(r3Sub D c extEquiv isDp t false false S) : ℤ) := by
              rw [card_r3Sub, card_r3Sub]; simp; omega
            simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, add_zero, hdeg] using hmem).comp
          ((r3Code D c isDp).resolutionCubeVertexEquiv hP R j
            (r3Sub D c extEquiv isDp t false true S)).toLinearMap) ≫
    (r3CornerObjIso D hD c ht extEquiv R j isDp t false false S).inv

private theorem r3LoopProjEpsApp_comp_ι (isDp : Bool) (S : Finset (Fin m)) (x) :
    let t := r3TIso (r3Over D c)
    let hP := r3Code_isPlanar D c ht.arcs hD isDp
    (r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false false S)
        ((r3CornerObjIso D hD c ht extEquiv R j isDp t false false S).hom
          (r3LoopProjEpsApp D hD c ht extEquiv R j isDp S x)) =
      projEpsLinear R _ (reindex R (fun _ ↦ R[ε]) (r3LoopEquiv00 D c ht extEquiv isDp S)
        ((r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false true S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom x))) := by
  dsimp only [r3LoopProjEpsApp]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [moduleIso_hom_inv_apply, ← coe_resolutionCubeVertexEquiv, ← coe_resolutionCubeVertexEquiv]
  simp

private def r3LoopInclEpsApp (isDp : Bool) (S : Finset (Fin m)) :
    (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false false).obj S ⟶
      (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true).obj S :=
  let t := r3TIso (r3Over D c)
  let hP := r3Code_isPlanar D c ht.arcs hD isDp
  let el := r3LoopEquiv00 D c ht extEquiv isDp S
  (r3CornerObjIso D hD c ht extEquiv R j isDp t false false S).hom ≫
    ModuleCat.ofHom (
      ((r3Code D c isDp).resolutionCubeVertexEquiv hP R j
          (r3Sub D c extEquiv isDp t false true S)).symm.toLinearMap.comp <|
        (((reindex R (fun _ ↦ R[ε]) el.symm).toLinearMap.comp (inclEpsLinear R _)).restrict
          fun x hx ↦ by
            have hdeg : j - (#(r3Sub D c extEquiv isDp t false false S) : ℤ) =
                (j - (#(r3Sub D c extEquiv isDp t false true S) : ℤ)) + 1 := by
              rw [card_r3Sub, card_r3Sub]; simp; omega
            have hx' : x ∈ (circleQuantumGrading R _).piece
                ((j - (#(r3Sub D c extEquiv isDp t false true S) : ℤ)) + 1) := by
              simpa only [hdeg] using hx
            simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, add_zero] using
              (isHomogeneous_reindex (R := R) el.symm).map_mem
                (inclEpsLinear_mem_piece R hx')).comp
          ((r3Code D c isDp).resolutionCubeVertexEquiv hP R j
            (r3Sub D c extEquiv isDp t false false S)).toLinearMap) ≫
    (r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).inv

private theorem r3LoopInclEpsApp_comp_ι (isDp : Bool) (S : Finset (Fin m)) (x) :
    let t := r3TIso (r3Over D c)
    let hP := r3Code_isPlanar D c ht.arcs hD isDp
    (r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false true S)
        ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom
          (r3LoopInclEpsApp D hD c ht extEquiv R j isDp S x)) =
      reindex R (fun _ ↦ R[ε]) (r3LoopEquiv00 D c ht extEquiv isDp S).symm
        (inclEpsLinear R _
          ((r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false false S)
            ((r3CornerObjIso D hD c ht extEquiv R j isDp t false false S).hom x))) := by
  dsimp only [r3LoopInclEpsApp]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [moduleIso_hom_inv_apply, ← coe_resolutionCubeVertexEquiv, ← coe_resolutionCubeVertexEquiv]
  simp

private def r3LoopProjOneApp (isDp : Bool) (S : Finset (Fin m)) :
    (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true).obj S ⟶
      (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) true true).obj S :=
  let t := r3TIso (r3Over D c)
  let hP := r3Code_isPlanar D c ht.arcs hD isDp
  let el := r3LoopEquiv11 D c ht extEquiv isDp S
  (r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom ≫
    ModuleCat.ofHom (
      ((r3Code D c isDp).resolutionCubeVertexEquiv hP R j
          (r3Sub D c extEquiv isDp t true true S)).symm.toLinearMap.comp <|
        (((projOneLinear R _).comp (reindex R (fun _ ↦ R[ε]) el).toLinearMap).restrict
          fun x hx ↦ by
            have hx' := (isHomogeneous_reindex (R := R) el).map_mem hx
            have hmem := projOneLinear_mem_piece R hx'
            have hdeg : j - (#(r3Sub D c extEquiv isDp t false true S) : ℤ) - 1 =
                j - (#(r3Sub D c extEquiv isDp t true true S) : ℤ) := by
              rw [card_r3Sub, card_r3Sub]; simp; omega
            simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, add_zero, hdeg] using hmem).comp
          ((r3Code D c isDp).resolutionCubeVertexEquiv hP R j
            (r3Sub D c extEquiv isDp t false true S)).toLinearMap) ≫
    (r3CornerObjIso D hD c ht extEquiv R j isDp t true true S).inv

private theorem r3LoopProjOneApp_comp_ι (isDp : Bool) (S : Finset (Fin m)) (x) :
    let t := r3TIso (r3Over D c)
    let hP := r3Code_isPlanar D c ht.arcs hD isDp
    (r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t true true S)
        ((r3CornerObjIso D hD c ht extEquiv R j isDp t true true S).hom
          (r3LoopProjOneApp D hD c ht extEquiv R j isDp S x)) =
      projOneLinear R _ (reindex R (fun _ ↦ R[ε]) (r3LoopEquiv11 D c ht extEquiv isDp S)
        ((r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false true S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom x))) := by
  dsimp only [r3LoopProjOneApp]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [moduleIso_hom_inv_apply, ← coe_resolutionCubeVertexEquiv, ← coe_resolutionCubeVertexEquiv]
  simp

private def r3LoopInclOneApp (isDp : Bool) (S : Finset (Fin m)) :
    (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) true true).obj S ⟶
      (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true).obj S :=
  let t := r3TIso (r3Over D c)
  let hP := r3Code_isPlanar D c ht.arcs hD isDp
  let el := r3LoopEquiv11 D c ht extEquiv isDp S
  (r3CornerObjIso D hD c ht extEquiv R j isDp t true true S).hom ≫
    ModuleCat.ofHom (
      ((r3Code D c isDp).resolutionCubeVertexEquiv hP R j
          (r3Sub D c extEquiv isDp t false true S)).symm.toLinearMap.comp <|
        (((reindex R (fun _ ↦ R[ε]) el.symm).toLinearMap.comp (inclOneLinear R _)).restrict
          fun x hx ↦ by
            have hdeg : j - (#(r3Sub D c extEquiv isDp t true true S) : ℤ) =
                (j - (#(r3Sub D c extEquiv isDp t false true S) : ℤ)) - 1 := by
              rw [card_r3Sub, card_r3Sub]; simp; omega
            have hx' : x ∈ (circleQuantumGrading R _).piece
                ((j - (#(r3Sub D c extEquiv isDp t false true S) : ℤ)) - 1) := by
              simpa only [hdeg] using hx
            simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, add_zero] using
              (isHomogeneous_reindex (R := R) el.symm).map_mem
                (inclOneLinear_mem_piece R hx')).comp
          ((r3Code D c isDp).resolutionCubeVertexEquiv hP R j
            (r3Sub D c extEquiv isDp t true true S)).toLinearMap) ≫
    (r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).inv

private theorem r3LoopInclOneApp_comp_ι (isDp : Bool) (S : Finset (Fin m)) (x) :
    let t := r3TIso (r3Over D c)
    let hP := r3Code_isPlanar D c ht.arcs hD isDp
    (r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false true S)
        ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom
          (r3LoopInclOneApp D hD c ht extEquiv R j isDp S x)) =
      reindex R (fun _ ↦ R[ε]) (r3LoopEquiv11 D c ht extEquiv isDp S).symm
        (inclOneLinear R _
          ((r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t true true S)
            ((r3CornerObjIso D hD c ht extEquiv R j isDp t true true S).hom x))) := by
  dsimp only [r3LoopInclOneApp]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [moduleIso_hom_inv_apply, ← coe_resolutionCubeVertexEquiv, ← coe_resolutionCubeVertexEquiv]
  simp

private theorem r3CornerCube_map_insert_ι (isDp a b c_bit : Bool) {S : Finset (Fin m)} {x : Fin m}
    (hx : x ∉ S) (v) :
    let hP := r3Code_isPlanar D c ht.arcs hD isDp
    let hnm := notMem_r3Sub_outside D c extEquiv isDp a b c_bit hx
    let hcov : r3Sub D c extEquiv isDp a b c_bit S ⋖
        r3Sub D c extEquiv isDp a b c_bit (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.covBy_insert hnm
    let hmem : (extEquiv.symm x).1 ∈ r3Sub D c extEquiv isDp a b c_bit (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.mem_insert_self _ _
    let hst := cubeState_eq_of_covBy hcov hnm hmem
    let hc := cubeState_ne_of_notMem_of_mem hnm hmem
    (r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp a b c_bit (insert x S))
        ((r3CornerObjIso D hD c ht extEquiv R j isDp a b c_bit (insert x S)).hom
          ((r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) a b c_bit).map
            (homOfLE (Finset.subset_insert x S)) v)) =
      (r3Code D c isDp).resolutionEdgeMap hst hc
        (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) R
        ((r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp a b c_bit S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp a b c_bit S).hom v)) := by
  intro hP hnm hcov hmem hst hc
  have hle : r3Sub D c extEquiv isDp a b c_bit S ⊆
      r3Sub D c extEquiv isDp a b c_bit (insert x S) := by
    rw [r3Sub_insert_outside]; exact Finset.subset_insert _ _
  have h1 := congrArg (fun φ ↦ φ ((r3CornerObjIso D hD c ht extEquiv R j isDp a b c_bit S).hom v))
    (r3CornerCube_map_eq D hD c ht extEquiv R j isDp a b c_bit (homOfLE (Finset.subset_insert x S)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [moduleIso_inv_hom_apply] at h1; rw [h1]
  have h2 (w) := congrArg (fun φ ↦ φ w)
    ((r3Code D c isDp).resolutionCube_map_homOfLE_comp_resolutionCubeι hP R j
      (r3Sub_insert_outside D c extEquiv isDp a b c_bit S x).symm hle hst hc
      (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h2
  exact h2 _

private theorem r3LoopEquiv00_edge_exterior (isDp : Bool) {S : Finset (Fin m)} {x : Fin m}
    (hxS : x ∉ S) :
    let t := r3TIso (r3Over D c)
    let hP := r3Code_isPlanar D c ht.arcs hD isDp
    let hnmL := notMem_r3Sub_outside D c extEquiv isDp t false true hxS
    let hcovL : r3Sub D c extEquiv isDp t false true S ⋖
        r3Sub D c extEquiv isDp t false true (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.covBy_insert hnmL
    let hmemL : (extEquiv.symm x).1 ∈ r3Sub D c extEquiv isDp t false true (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.mem_insert_self _ _
    let hstL := cubeState_eq_of_covBy hcovL hnmL hmemL
    let hcL := cubeState_ne_of_notMem_of_mem hnmL hmemL
    let hnmB := notMem_r3Sub_outside D c extEquiv isDp t false false hxS
    let hcovB : r3Sub D c extEquiv isDp t false false S ⋖
        r3Sub D c extEquiv isDp t false false (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.covBy_insert hnmB
    let hmemB : (extEquiv.symm x).1 ∈ r3Sub D c extEquiv isDp t false false (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.mem_insert_self _ _
    let hstB := cubeState_eq_of_covBy hcovB hnmB hmemB
    let hcB := cubeState_ne_of_notMem_of_mem hnmB hmemB
    (reindex R (fun _ ↦ R[ε]) (r3LoopEquiv00 D c ht extEquiv isDp (insert x S))).toLinearMap.comp
      (((r3Code D c isDp).resolutionEdgeMap hstL hcL
          (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hstL hcL) R).comp
        (reindex R (fun _ ↦ R[ε]) (r3LoopEquiv00 D c ht extEquiv isDp S).symm).toLinearMap) =
      if hs : #((r3Code D c isDp).circlesAt
          (cubeState (r3Sub D c extEquiv isDp t false false S)) (extEquiv.symm x).1) = 2 then
        (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map
          ((r3Code D c isDp).saddleResolvedCircleMap hstB
            (card_circlesAt_eq_one_of_card_circlesAt_eq_two _ hstB hcB hs))
          (id : Unit → Unit))).toLinearMap
      else
        fiberwiseSplit (R := R) (Sum.map ((r3Code D c isDp).saddleResolvedCircleMap
          (fun j hj ↦ (hstB j hj).symm) (card_circlesAt_eq_one_of_card_circlesAt_eq_two _
            (fun j hj ↦ (hstB j hj).symm) hcB.symm
            ((hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hstB hcB).resolve_left hs)))
          (id : Unit → Unit)) := by
  intro t hP hnmL hcovL hmemL hstL hcL hnmB hcovB hmemB hstB hcB
  exact tangleLoopResolvedCircleEquiv_resolutionEdgeMap_exterior D c ht.arcs isDp
    hstL hcL (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hstL hcL)
    hstB hcB (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hstB hcB)
    (cubeState_r3Sub_outside D c extEquiv isDp isDp t false true t false false S)
    (cubeState_r3Sub_outside D c extEquiv isDp isDp t false true t false false (insert x S))
    (by rw [r3LocalSm_r3Sub]; exact r3Corner_B01_eq_loopSm _ (r3Over_acyclic D c ht) isDp)
    (by rw [r3LocalSm_r3Sub]; exact r3Corner_B01_eq_loopSm _ (r3Over_acyclic D c ht) isDp)
    (by rw [r3LocalSm_r3Sub]
        exact r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp t false false (by simp))
    (by rw [r3LocalSm_r3Sub]
        exact r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp t false false (by simp))
    (fun p ↦ by
      rw [r3LocalSm_r3Sub, ← r3Corner_B01_eq_loopSm (r3Over D c) (r3Over_acyclic D c ht) isDp]
      exact (r3Corner_B00_B01_match _ (r3Over_acyclic D c ht) isDp p).symm)
    (fun p ↦ by
      rw [r3LocalSm_r3Sub, ← r3Corner_B01_eq_loopSm (r3Over D c) (r3Over_acyclic D c ht) isDp]
      exact (r3Corner_B00_B01_match _ (r3Over_acyclic D c ht) isDp p).symm) R

private theorem r3LoopEquiv11_edge_exterior (isDp : Bool) {S : Finset (Fin m)} {x : Fin m}
    (hxS : x ∉ S) :
    let t := r3TIso (r3Over D c)
    let hP := r3Code_isPlanar D c ht.arcs hD isDp
    let hnmL := notMem_r3Sub_outside D c extEquiv isDp t false true hxS
    let hcovL : r3Sub D c extEquiv isDp t false true S ⋖
        r3Sub D c extEquiv isDp t false true (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.covBy_insert hnmL
    let hmemL : (extEquiv.symm x).1 ∈ r3Sub D c extEquiv isDp t false true (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.mem_insert_self _ _
    let hstL := cubeState_eq_of_covBy hcovL hnmL hmemL
    let hcL := cubeState_ne_of_notMem_of_mem hnmL hmemL
    let hnmB := notMem_r3Sub_outside D c extEquiv isDp t true true hxS
    let hcovB : r3Sub D c extEquiv isDp t true true S ⋖
        r3Sub D c extEquiv isDp t true true (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.covBy_insert hnmB
    let hmemB : (extEquiv.symm x).1 ∈ r3Sub D c extEquiv isDp t true true (insert x S) := by
      rw [r3Sub_insert_outside]; exact Finset.mem_insert_self _ _
    let hstB := cubeState_eq_of_covBy hcovB hnmB hmemB
    let hcB := cubeState_ne_of_notMem_of_mem hnmB hmemB
    (reindex R (fun _ ↦ R[ε]) (r3LoopEquiv11 D c ht extEquiv isDp (insert x S))).toLinearMap.comp
      (((r3Code D c isDp).resolutionEdgeMap hstL hcL
          (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hstL hcL) R).comp
        (reindex R (fun _ ↦ R[ε]) (r3LoopEquiv11 D c ht extEquiv isDp S).symm).toLinearMap) =
      if hs : #((r3Code D c isDp).circlesAt
          (cubeState (r3Sub D c extEquiv isDp t true true S)) (extEquiv.symm x).1) = 2 then
        (fiberwiseMul (R := R) (A := fun _ ↦ R[ε]) (Sum.map
          ((r3Code D c isDp).saddleResolvedCircleMap hstB
            (card_circlesAt_eq_one_of_card_circlesAt_eq_two _ hstB hcB hs))
          (id : Unit → Unit))).toLinearMap
      else
        fiberwiseSplit (R := R) (Sum.map ((r3Code D c isDp).saddleResolvedCircleMap
          (fun j hj ↦ (hstB j hj).symm) (card_circlesAt_eq_one_of_card_circlesAt_eq_two _
            (fun j hj ↦ (hstB j hj).symm) hcB.symm
            ((hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hstB hcB).resolve_left hs)))
          (id : Unit → Unit)) := by
  intro t hP hnmL hcovL hmemL hstL hcL hnmB hcovB hmemB hstB hcB
  exact tangleLoopResolvedCircleEquiv_resolutionEdgeMap_exterior D c ht.arcs isDp
    hstL hcL (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hstL hcL)
    hstB hcB (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hstB hcB)
    (cubeState_r3Sub_outside D c extEquiv isDp isDp t false true t true true S)
    (cubeState_r3Sub_outside D c extEquiv isDp isDp t false true t true true (insert x S))
    (by rw [r3LocalSm_r3Sub]; exact r3Corner_B01_eq_loopSm _ (r3Over_acyclic D c ht) isDp)
    (by rw [r3LocalSm_r3Sub]; exact r3Corner_B01_eq_loopSm _ (r3Over_acyclic D c ht) isDp)
    (by rw [r3LocalSm_r3Sub]
        exact r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp t true true (by simp))
    (by rw [r3LocalSm_r3Sub]
        exact r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp t true true (by simp))
    (fun p ↦ by
      rw [r3LocalSm_r3Sub, ← r3Corner_B01_eq_loopSm (r3Over D c) (r3Over_acyclic D c ht) isDp]
      exact (r3Corner_B11_B01_match _ (r3Over_acyclic D c ht) isDp p).symm)
    (fun p ↦ by
      rw [r3LocalSm_r3Sub, ← r3Corner_B01_eq_loopSm (r3Over D c) (r3Over_acyclic D c ht) isDp]
      exact (r3Corner_B11_B01_match _ (r3Over_acyclic D c ht) isDp p).symm) R

include hD ht in
private theorem r3Sub_card_circlesAt_or (isDp a b c_bit : Bool) {S : Finset (Fin m)} {x : Fin m}
    (hxS : x ∉ S) :
    #((r3Code D c isDp).circlesAt (cubeState (r3Sub D c extEquiv isDp a b c_bit S))
        (extEquiv.symm x).1) = 2 ∨
      #((r3Code D c isDp).circlesAt (cubeState (r3Sub D c extEquiv isDp a b c_bit (insert x S)))
        (extEquiv.symm x).1) = 2 := by
  have hP := r3Code_isPlanar D c ht.arcs hD isDp
  have hnm := notMem_r3Sub_outside D c extEquiv isDp a b c_bit hxS
  have hcov : r3Sub D c extEquiv isDp a b c_bit S ⋖
      r3Sub D c extEquiv isDp a b c_bit (insert x S) := by
    rw [r3Sub_insert_outside]; exact Finset.covBy_insert hnm
  have hmem : (extEquiv.symm x).1 ∈ r3Sub D c extEquiv isDp a b c_bit (insert x S) := by
    rw [r3Sub_insert_outside]; exact Finset.mem_insert_self _ _
  exact hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two
    (cubeState_eq_of_covBy hcov hnm hmem) (cubeState_ne_of_notMem_of_mem hnm hmem)

/-- Natural projection `B01 ⟶ B00` onto the `X`-summand at the loop corner. -/
def r3LoopProjEpsNat (isDp : Bool) :
    r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false false where
  app := r3LoopProjEpsApp D hD c ht extEquiv R j isDp
  naturality _ _ f := cube_nat_of_covBy R (r3LoopProjEpsApp D hD c ht extEquiv R j isDp)
    (fun {S T} hcov ↦ by
      let t := r3TIso (r3Over D c)
      let hP := r3Code_isPlanar D c ht.arcs hD isDp
      obtain ⟨x, hxS, rfl⟩ := hcov.exists_finset_insert
      ext v
      apply (r3CornerObjIso D hD c ht extEquiv R j isDp t false false
        (insert x S)).toLinearEquiv.injective
      apply (r3Code D c isDp).resolutionCubeι_injective hP R j _
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.toLinearEquiv_apply]
      rw [r3LoopProjEpsApp_comp_ι,
        r3CornerCube_map_insert_ι D hD c ht extEquiv R j isDp t false true hxS,
        r3CornerCube_map_insert_ι D hD c ht extEquiv R j isDp t false false hxS,
        r3LoopProjEpsApp_comp_ι]
      set y := reindex R (fun _ ↦ R[ε]) (r3LoopEquiv00 D c ht extEquiv isDp S)
        ((r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false true S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom v))
      have hy : (r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false true S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom v) =
          reindex R (fun _ ↦ R[ε]) (r3LoopEquiv00 D c ht extEquiv isDp S).symm y := by
        simp [y, ← reindex_symm]
      rw [hy]
      have hedge := LinearMap.congr_fun
        (r3LoopEquiv00_edge_exterior D hD c ht extEquiv R isDp hxS) y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hedge
      rw [hedge]
      split_ifs with hs
      · rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionMergeMap _ _ _ R hs,
          resolutionMergeMap_def]
        exact LinearMap.congr_fun (projEpsLinear_comp_fiberwiseMul_sumMap R _) y
      · rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionSplitMap _ _ _ R
            ((r3Sub_card_circlesAt_or D hD c ht extEquiv isDp t false false hxS).resolve_left hs),
          resolutionSplitMap_def]
        exact LinearMap.congr_fun (projEpsLinear_comp_fiberwiseSplit_sumMap R _) y) f

/-- Natural inclusion `B00 ⟶ B01` of the `X`-summand at the loop corner. -/
def r3LoopInclEpsNat (isDp : Bool) :
    r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false false ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true where
  app := r3LoopInclEpsApp D hD c ht extEquiv R j isDp
  naturality _ _ f := cube_nat_of_covBy R (r3LoopInclEpsApp D hD c ht extEquiv R j isDp)
    (fun {S T} hcov ↦ by
      let t := r3TIso (r3Over D c)
      let hP := r3Code_isPlanar D c ht.arcs hD isDp
      obtain ⟨x, hxS, rfl⟩ := hcov.exists_finset_insert
      ext v
      apply (r3CornerObjIso D hD c ht extEquiv R j isDp t false true
        (insert x S)).toLinearEquiv.injective
      apply (r3Code D c isDp).resolutionCubeι_injective hP R j _
      apply (reindex R (fun _ ↦ R[ε]) (r3LoopEquiv00 D c ht extEquiv isDp (insert x S))).injective
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.toLinearEquiv_apply]
      rw [r3LoopInclEpsApp_comp_ι,
        ← reindex_symm (e := r3LoopEquiv00 D c ht extEquiv isDp (insert x S)),
        LinearEquiv.apply_symm_apply,
        r3CornerCube_map_insert_ι D hD c ht extEquiv R j isDp t false false hxS,
        r3CornerCube_map_insert_ι D hD c ht extEquiv R j isDp t false true hxS,
        r3LoopInclEpsApp_comp_ι]
      have hedge := LinearMap.congr_fun
        (r3LoopEquiv00_edge_exterior D hD c ht extEquiv R isDp hxS)
        (inclEpsLinear R _ ((r3Code D c isDp).resolutionCubeι hP R j
          (r3Sub D c extEquiv isDp t false false S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp t false false S).hom v)))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hedge
      rw [hedge]
      split_ifs with hs
      · rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionMergeMap _ _ _ R hs,
          resolutionMergeMap_def]
        exact (LinearMap.congr_fun (fiberwiseMul_sumMap_comp_inclEpsLinear R _) _).symm
      · rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionSplitMap _ _ _ R
            ((r3Sub_card_circlesAt_or D hD c ht extEquiv isDp t false false hxS).resolve_left hs),
          resolutionSplitMap_def]
        exact (LinearMap.congr_fun (fiberwiseSplit_sumMap_comp_inclEpsLinear R _) _).symm) f

/-- Natural projection `B01 ⟶ B11` onto the `1`-summand at the loop corner. -/
def r3LoopProjOneNat (isDp : Bool) :
    r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) true true where
  app := r3LoopProjOneApp D hD c ht extEquiv R j isDp
  naturality _ _ f := cube_nat_of_covBy R (r3LoopProjOneApp D hD c ht extEquiv R j isDp)
    (fun {S T} hcov ↦ by
      let t := r3TIso (r3Over D c)
      let hP := r3Code_isPlanar D c ht.arcs hD isDp
      obtain ⟨x, hxS, rfl⟩ := hcov.exists_finset_insert
      ext v
      apply (r3CornerObjIso D hD c ht extEquiv R j isDp t true true
        (insert x S)).toLinearEquiv.injective
      apply (r3Code D c isDp).resolutionCubeι_injective hP R j _
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.toLinearEquiv_apply]
      rw [r3LoopProjOneApp_comp_ι,
        r3CornerCube_map_insert_ι D hD c ht extEquiv R j isDp t false true hxS,
        r3CornerCube_map_insert_ι D hD c ht extEquiv R j isDp t true true hxS,
        r3LoopProjOneApp_comp_ι]
      set y := reindex R (fun _ ↦ R[ε]) (r3LoopEquiv11 D c ht extEquiv isDp S)
        ((r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false true S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom v))
      have hy : (r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t false true S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom v) =
          reindex R (fun _ ↦ R[ε]) (r3LoopEquiv11 D c ht extEquiv isDp S).symm y := by
        simp [y, ← reindex_symm]
      rw [hy]
      have hedge := LinearMap.congr_fun
        (r3LoopEquiv11_edge_exterior D hD c ht extEquiv R isDp hxS) y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hedge
      rw [hedge]
      split_ifs with hs
      · rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionMergeMap _ _ _ R hs,
          resolutionMergeMap_def]
        exact LinearMap.congr_fun (projOneLinear_comp_fiberwiseMul_sumMap R _) y
      · rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionSplitMap _ _ _ R
            ((r3Sub_card_circlesAt_or D hD c ht extEquiv isDp t true true hxS).resolve_left hs),
          resolutionSplitMap_def]
        exact LinearMap.congr_fun (projOneLinear_comp_fiberwiseSplit_sumMap R _) y) f

/-- Natural inclusion `B11 ⟶ B01` of the `1`-summand at the loop corner. -/
def r3LoopInclOneNat (isDp : Bool) :
    r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) true true ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true where
  app := r3LoopInclOneApp D hD c ht extEquiv R j isDp
  naturality _ _ f := cube_nat_of_covBy R (r3LoopInclOneApp D hD c ht extEquiv R j isDp)
    (fun {S T} hcov ↦ by
      let t := r3TIso (r3Over D c)
      let hP := r3Code_isPlanar D c ht.arcs hD isDp
      obtain ⟨x, hxS, rfl⟩ := hcov.exists_finset_insert
      ext v
      apply (r3CornerObjIso D hD c ht extEquiv R j isDp t false true
        (insert x S)).toLinearEquiv.injective
      apply (r3Code D c isDp).resolutionCubeι_injective hP R j _
      apply (reindex R (fun _ ↦ R[ε]) (r3LoopEquiv11 D c ht extEquiv isDp (insert x S))).injective
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.toLinearEquiv_apply]
      rw [r3LoopInclOneApp_comp_ι,
        ← reindex_symm (e := r3LoopEquiv11 D c ht extEquiv isDp (insert x S)),
        LinearEquiv.apply_symm_apply,
        r3CornerCube_map_insert_ι D hD c ht extEquiv R j isDp t true true hxS,
        r3CornerCube_map_insert_ι D hD c ht extEquiv R j isDp t false true hxS,
        r3LoopInclOneApp_comp_ι]
      have hedge := LinearMap.congr_fun
        (r3LoopEquiv11_edge_exterior D hD c ht extEquiv R isDp hxS)
        (inclOneLinear R _ ((r3Code D c isDp).resolutionCubeι hP R j
          (r3Sub D c extEquiv isDp t true true S)
          ((r3CornerObjIso D hD c ht extEquiv R j isDp t true true S).hom v)))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hedge
      rw [hedge]
      split_ifs with hs
      · rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionMergeMap _ _ _ R hs,
          resolutionMergeMap_def]
        exact (LinearMap.congr_fun (fiberwiseMul_sumMap_comp_inclOneLinear R _) _).symm
      · rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionSplitMap _ _ _ R
            ((r3Sub_card_circlesAt_or D hD c ht extEquiv isDp t true true hxS).resolve_left hs),
          resolutionSplitMap_def]
        exact (LinearMap.congr_fun (fiberwiseSplit_sumMap_comp_inclOneLinear R _) _).symm) f

private theorem r3LoopInclEps_comp_projEps (isDp : Bool) :
    r3LoopInclEpsNat D hD c ht extEquiv R j isDp ≫
      r3LoopProjEpsNat D hD c ht extEquiv R j isDp = 𝟙 _ := by
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp
    (r3TIso (r3Over D c)) false false S).toLinearEquiv.injective
  apply (r3Code D c isDp).resolutionCubeι_injective (r3Code_isPlanar D c ht.arcs hD isDp) R j _
  simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply, Iso.toLinearEquiv_apply, r3LoopInclEpsNat,
    r3LoopProjEpsNat]
  rw [r3LoopProjEpsApp_comp_ι, r3LoopInclEpsApp_comp_ι, ← reindex_symm,
    LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (projEpsLinear_comp_inclEpsLinear R) _

private theorem r3LoopInclOne_comp_projOne (isDp : Bool) :
    r3LoopInclOneNat D hD c ht extEquiv R j isDp ≫
      r3LoopProjOneNat D hD c ht extEquiv R j isDp = 𝟙 _ := by
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp
    (r3TIso (r3Over D c)) true true S).toLinearEquiv.injective
  apply (r3Code D c isDp).resolutionCubeι_injective (r3Code_isPlanar D c ht.arcs hD isDp) R j _
  simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply, Iso.toLinearEquiv_apply, r3LoopInclOneNat,
    r3LoopProjOneNat]
  rw [r3LoopProjOneApp_comp_ι, r3LoopInclOneApp_comp_ι, ← reindex_symm,
    LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (projOneLinear_comp_inclOneLinear R) _

private theorem r3LoopInclEps_comp_projOne (isDp : Bool) :
    r3LoopInclEpsNat D hD c ht extEquiv R j isDp ≫
      r3LoopProjOneNat D hD c ht extEquiv R j isDp = 0 := by
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp
    (r3TIso (r3Over D c)) true true S).toLinearEquiv.injective
  apply (r3Code D c isDp).resolutionCubeι_injective (r3Code_isPlanar D c ht.arcs hD isDp) R j _
  simp only [NatTrans.comp_app, NatTrans.app_zero, ModuleCat.hom_comp, ModuleCat.hom_zero,
    LinearMap.comp_apply, LinearMap.zero_apply, map_zero, Iso.toLinearEquiv_apply,
    r3LoopInclEpsNat, r3LoopProjOneNat]
  rw [r3LoopProjOneApp_comp_ι, r3LoopInclEpsApp_comp_ι,
    r3LoopEquiv11_eq D c ht extEquiv isDp S, ← reindex_const_trans, ← reindex_symm,
    LinearEquiv.apply_symm_apply, reindex_sumCongr_inclEpsLinear]
  exact LinearMap.congr_fun (projOneLinear_comp_inclEpsLinear R) _

private theorem r3LoopInclOne_comp_projEps (isDp : Bool) :
    r3LoopInclOneNat D hD c ht extEquiv R j isDp ≫
      r3LoopProjEpsNat D hD c ht extEquiv R j isDp = 0 := by
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp
    (r3TIso (r3Over D c)) false false S).toLinearEquiv.injective
  apply (r3Code D c isDp).resolutionCubeι_injective (r3Code_isPlanar D c ht.arcs hD isDp) R j _
  simp only [NatTrans.comp_app, NatTrans.app_zero, ModuleCat.hom_comp, ModuleCat.hom_zero,
    LinearMap.comp_apply, LinearMap.zero_apply, map_zero, Iso.toLinearEquiv_apply,
    r3LoopInclOneNat, r3LoopProjEpsNat]
  rw [r3LoopProjEpsApp_comp_ι, r3LoopInclOneApp_comp_ι,
    r3LoopEquiv11_eq D c ht extEquiv isDp S, Equiv.symm_trans, ← reindex_const_trans,
    ← reindex_symm, LinearEquiv.apply_symm_apply, Equiv.sumCongr_symm, Equiv.refl_symm,
    reindex_sumCongr_inclOneLinear]
  exact LinearMap.congr_fun (projEpsLinear_comp_inclOneLinear R) _

private theorem r3Loop_total_nat (isDp : Bool) :
    r3LoopProjEpsNat D hD c ht extEquiv R j isDp ≫
        r3LoopInclEpsNat D hD c ht extEquiv R j isDp +
      r3LoopProjOneNat D hD c ht extEquiv R j isDp ≫
        r3LoopInclOneNat D hD c ht extEquiv R j isDp = 𝟙 _ := by
  let t := r3TIso (r3Over D c)
  let hP := r3Code_isPlanar D c ht.arcs hD isDp
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).toLinearEquiv.injective
  apply (r3Code D c isDp).resolutionCubeι_injective hP R j _
  let el00 := r3LoopEquiv00 D c ht extEquiv isDp S
  apply (reindex R (fun _ ↦ R[ε]) el00).injective
  simp only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_add,
    ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_add, Iso.toLinearEquiv_apply, r3LoopProjEpsNat, r3LoopInclEpsNat,
    r3LoopProjOneNat, r3LoopInclOneNat]
  rw [r3LoopInclEpsApp_comp_ι, r3LoopProjEpsApp_comp_ι, r3LoopInclOneApp_comp_ι,
    r3LoopProjOneApp_comp_ι, ← reindex_symm (e := el00), LinearEquiv.apply_symm_apply,
    r3LoopEquiv11_eq D c ht extEquiv isDp S, Equiv.symm_trans, ← reindex_const_trans,
    ← reindex_symm (e := el00), LinearEquiv.apply_symm_apply, Equiv.sumCongr_symm,
    Equiv.refl_symm, reindex_sumCongr_inclOneLinear, ← reindex_const_trans,
    reindex_symm_projOneLinear_sumCongr]
  exact LinearMap.congr_fun
    (inclEpsLinear_comp_projEpsLinear_add_inclOneLinear_comp_projOneLinear (R := R)) _

/-- Direct-sum splitting `B01 ≅ B00 ⊞ B11` on cube complexes at the unique loop corner. -/
def r3LoopBiprodIso (isDp : Bool) :
    (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp)
        (r3TIso (r3Over D c)) false true).cubeComplex ≅
      (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp)
          (r3TIso (r3Over D c)) false false).cubeComplex ⊞
        (r3CornerCube (r3Cube D hD c ht extEquiv R j isDp)
          (r3TIso (r3Over D c)) true true).cubeComplex where
  hom := biprod.lift
    (NatTrans.cubeComplexMap (r3LoopProjEpsNat D hD c ht extEquiv R j isDp))
    (NatTrans.cubeComplexMap (r3LoopProjOneNat D hD c ht extEquiv R j isDp))
  inv := biprod.desc
    (NatTrans.cubeComplexMap (r3LoopInclEpsNat D hD c ht extEquiv R j isDp))
    (NatTrans.cubeComplexMap (r3LoopInclOneNat D hD c ht extEquiv R j isDp))
  hom_inv_id := by
    rw [biprod.lift_desc, ← NatTrans.cubeComplexMap_comp, ← NatTrans.cubeComplexMap_comp,
      ← NatTrans.cubeComplexMap_add, r3Loop_total_nat, NatTrans.cubeComplexMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [← NatTrans.cubeComplexMap_comp, r3LoopInclEps_comp_projEps, NatTrans.cubeComplexMap_id]
    · simp [← NatTrans.cubeComplexMap_comp, r3LoopInclEps_comp_projOne, cubeComplexMap_zero']
    · simp [← NatTrans.cubeComplexMap_comp, r3LoopInclOne_comp_projEps, cubeComplexMap_zero']
    · simp [← NatTrans.cubeComplexMap_comp, r3LoopInclOne_comp_projOne, NatTrans.cubeComplexMap_id]

/-- First projection of `r3LoopBiprodIso.hom` is `r3LoopProjEpsNat`. -/
@[simp] theorem r3LoopBiprodIso_hom_fst (isDp : Bool) :
    (r3LoopBiprodIso D hD c ht extEquiv R j isDp).hom ≫ biprod.fst =
      NatTrans.cubeComplexMap (r3LoopProjEpsNat D hD c ht extEquiv R j isDp) := by
  simp [r3LoopBiprodIso]

/-- Second inclusion composed with `r3LoopBiprodIso.inv` is `r3LoopInclOneNat`. -/
@[simp] theorem biprod_inr_r3LoopBiprodIso_inv (isDp : Bool) :
    biprod.inr ≫ (r3LoopBiprodIso D hD c ht extEquiv R j isDp).inv =
      NatTrans.cubeComplexMap (r3LoopInclOneNat D hD c ht extEquiv R j isDp) := by
  simp [r3LoopBiprodIso]

/-! #### 3c. Loop-corner edge identities (`fB ≫ projEps`, `inclOne ≫ hB`, `φ01`) -/

/-- Any incoming triangle edge into the loop corner `B01` followed by `r3LoopProjEpsNat` equals
the canonical corner isomorphism `r3CornerNatIso`. -/
theorem r3Edge_comp_projEps_eq_cornerNat
    {isDp a_s b_s c_s : Bool} {cr : Fin n}
    {edge : r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) a_s b_s c_s ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true}
    (hsub : ∀ S, r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false true S =
      insert cr (r3Sub D c extEquiv isDp a_s b_s c_s S))
    (hnm : ∀ S, cr ∉ r3Sub D c extEquiv isDp a_s b_s c_s S)
    (hedge : ∀ S, (r3CornerObjIso D hD c ht extEquiv R j isDp a_s b_s c_s S).inv ≫ edge.app S ≫
        (r3CornerObjIso D hD c ht extEquiv R j isDp (r3TIso (r3Over D c)) false true S).hom =
      ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).map
        (homOfLE (by rw [hsub S]; exact Finset.subset_insert _ _)))
    (hcard : a_s.toNat + b_s.toNat + c_s.toNat = (r3TIso (r3Over D c)).toNat + 0 + 0)
    (hlfs : r3LoopFree isDp (r3CornerSm (r3Over D c) isDp a_s b_s c_s) = true)
    (hms : ∀ p, r3PortMatch isDp (r3CornerSm (r3Over D c) isDp a_s b_s c_s) p =
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp (r3TIso (r3Over D c)) false false) p) :
    edge ≫ r3LoopProjEpsNat D hD c ht extEquiv R j isDp =
      (r3CornerNatIso D hD c ht extEquiv R j isDp isDp a_s b_s c_s
        (r3TIso (r3Over D c)) false false hcard hlfs
        (r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp _ false false (by simp))
        hms).hom := by
  let t := r3TIso (r3Over D c); let ho := r3Over_acyclic D c ht
  let hP := r3Code_isPlanar D c ht.arcs hD isDp
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp t false false S).toLinearEquiv.injective
  apply (r3Code D c isDp).resolutionCubeι_injective hP R j _
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    Iso.toLinearEquiv_apply, r3LoopProjEpsNat]
  rw [r3LoopProjEpsApp_comp_ι, r3CornerNatIso_hom_comp_ι]
  have hle : r3Sub D c extEquiv isDp a_s b_s c_s S ⊆ r3Sub D c extEquiv isDp t false true S := by
    rw [hsub S]; exact Finset.subset_insert _ _
  have hcov : r3Sub D c extEquiv isDp a_s b_s c_s S ⋖ r3Sub D c extEquiv isDp t false true S := by
    rw [hsub S]; exact Finset.covBy_insert (hnm S)
  have hmem : cr ∈ r3Sub D c extEquiv isDp t false true S := by
    rw [hsub S]; exact Finset.mem_insert_self _ _
  have hst := cubeState_eq_of_covBy hcov (hnm S) hmem
  have hc := cubeState_ne_of_notMem_of_mem (hnm S) hmem
  have hstep : (r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom (edge.app S x) =
      ((r3Code D c isDp).resolutionCube hP R j).map (homOfLE hle)
        ((r3CornerObjIso D hD c ht extEquiv R j isDp a_s b_s c_s S).hom x) := by
    have h := congrArg
      (fun φ ↦ φ ((r3CornerObjIso D hD c ht extEquiv R j isDp a_s b_s c_s S).hom x)) (hedge S)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [moduleIso_inv_hom_apply] at h; exact h
  rw [hstep]
  have hr (w) := congrArg (fun φ ↦ φ w)
    ((r3Code D c isDp).resolutionCube_map_homOfLE_comp_resolutionCubeι hP R j
      (hsub S).symm hle hst hc
      (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hr
  rw [hr]
  exact LinearMap.congr_fun
    (projEpsLinear_comp_reindex_tangleLoop_resolutionEdgeMap D c ht.arcs isDp
      hst hc (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
      (cubeState_r3Sub_outside D c extEquiv isDp isDp t false true t false false S)
      (cubeState_r3Sub_outside D c extEquiv isDp isDp a_s b_s c_s t false false S)
      (by rw [r3LocalSm_r3Sub]; exact r3Corner_B01_eq_loopSm _ ho isDp)
      (by rw [r3LocalSm_r3Sub]; exact r3Corner_loopFree_nonB01 _ ho isDp t false false (by simp))
      (by rw [r3LocalSm_r3Sub]; exact hlfs)
      (fun p ↦ by
        rw [r3LocalSm_r3Sub, ← r3Corner_B01_eq_loopSm (r3Over D c) ho isDp]
        exact (r3Corner_B00_B01_match _ ho isDp p).symm)
      (fun p ↦ by rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hms p) R)
    ((r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp a_s b_s c_s S)
      ((r3CornerObjIso D hD c ht extEquiv R j isDp a_s b_s c_s S).hom x))

/-- `r3LoopInclOneNat` followed by any outgoing triangle edge from the loop corner `B01` equals
the canonical corner isomorphism `r3CornerNatIso`. -/
theorem r3InclOne_comp_edge_eq_cornerNat
    {isDp a_t b_t c_t : Bool} {cr : Fin n}
    {edge : r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) (r3TIso (r3Over D c)) false true ⟶
      r3CornerCube (r3Cube D hD c ht extEquiv R j isDp) a_t b_t c_t}
    (hsub : ∀ S, r3Sub D c extEquiv isDp a_t b_t c_t S =
      insert cr (r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false true S))
    (hnm : ∀ S, cr ∉ r3Sub D c extEquiv isDp (r3TIso (r3Over D c)) false true S)
    (hedge : ∀ S,
        (r3CornerObjIso D hD c ht extEquiv R j isDp (r3TIso (r3Over D c)) false true S).inv ≫
          edge.app S ≫
          (r3CornerObjIso D hD c ht extEquiv R j isDp a_t b_t c_t S).hom =
      ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).map
        (homOfLE (by rw [hsub S]; exact Finset.subset_insert _ _)))
    (hcard : (r3TIso (r3Over D c)).toNat + 1 + 1 = a_t.toNat + b_t.toNat + c_t.toNat)
    (hlft : r3LoopFree isDp (r3CornerSm (r3Over D c) isDp a_t b_t c_t) = true)
    (hmt : ∀ p, r3PortMatch isDp (r3CornerSm (r3Over D c) isDp (r3TIso (r3Over D c)) true true) p =
      r3PortMatch isDp (r3CornerSm (r3Over D c) isDp a_t b_t c_t) p) :
    r3LoopInclOneNat D hD c ht extEquiv R j isDp ≫ edge =
      (r3CornerNatIso D hD c ht extEquiv R j isDp isDp
        (r3TIso (r3Over D c)) true true a_t b_t c_t hcard
        (r3Corner_loopFree_nonB01 _ (r3Over_acyclic D c ht) isDp _ true true (by simp))
        hlft hmt).hom := by
  let t := r3TIso (r3Over D c); let ho := r3Over_acyclic D c ht
  let hP := r3Code_isPlanar D c ht.arcs hD isDp
  ext S x
  apply (r3CornerObjIso D hD c ht extEquiv R j isDp a_t b_t c_t S).toLinearEquiv.injective
  apply (r3Code D c isDp).resolutionCubeι_injective hP R j _
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    Iso.toLinearEquiv_apply, r3LoopInclOneNat]
  rw [r3CornerNatIso_hom_comp_ι]
  have hle : r3Sub D c extEquiv isDp t false true S ⊆ r3Sub D c extEquiv isDp a_t b_t c_t S := by
    rw [hsub S]; exact Finset.subset_insert _ _
  have hcov : r3Sub D c extEquiv isDp t false true S ⋖ r3Sub D c extEquiv isDp a_t b_t c_t S := by
    rw [hsub S]; exact Finset.covBy_insert (hnm S)
  have hmem : cr ∈ r3Sub D c extEquiv isDp a_t b_t c_t S := by
    rw [hsub S]; exact Finset.mem_insert_self _ _
  have hst := cubeState_eq_of_covBy hcov (hnm S) hmem
  have hc := cubeState_ne_of_notMem_of_mem (hnm S) hmem
  have hstep : (r3CornerObjIso D hD c ht extEquiv R j isDp a_t b_t c_t S).hom
        (edge.app S (r3LoopInclOneApp D hD c ht extEquiv R j isDp S x)) =
      ((r3Code D c isDp).resolutionCube hP R j).map (homOfLE hle)
        ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom
          (r3LoopInclOneApp D hD c ht extEquiv R j isDp S x)) := by
    have h := congrArg (fun φ ↦ φ ((r3CornerObjIso D hD c ht extEquiv R j isDp t false true S).hom
        (r3LoopInclOneApp D hD c ht extEquiv R j isDp S x))) (hedge S)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [moduleIso_inv_hom_apply] at h; exact h
  rw [hstep]
  have hr (w) := congrArg (fun φ ↦ φ w)
    ((r3Code D c isDp).resolutionCube_map_homOfLE_comp_resolutionCubeι hP R j
      (hsub S).symm hle hst hc
      (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hr
  rw [hr, r3LoopInclOneApp_comp_ι]
  exact LinearMap.congr_fun
    (resolutionEdgeMap_comp_reindex_tangleLoop_symm_inclOne D c ht.arcs isDp
      hst hc (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
      (cubeState_r3Sub_outside D c extEquiv isDp isDp t false true t true true S)
      (cubeState_r3Sub_outside D c extEquiv isDp isDp t true true a_t b_t c_t S)
      (by rw [r3LocalSm_r3Sub]; exact r3Corner_B01_eq_loopSm _ ho isDp)
      (by rw [r3LocalSm_r3Sub]; exact r3Corner_loopFree_nonB01 _ ho isDp t true true (by simp))
      (by rw [r3LocalSm_r3Sub]; exact hlft)
      (fun p ↦ by
        rw [r3LocalSm_r3Sub, ← r3Corner_B01_eq_loopSm (r3Over D c) ho isDp]
        exact (r3Corner_B11_B01_match _ ho isDp p).symm)
      (fun p ↦ by rw [r3LocalSm_r3Sub, r3LocalSm_r3Sub]; exact hmt p) R)
    ((r3Code D c isDp).resolutionCubeι hP R j (r3Sub D c extEquiv isDp t true true S)
      ((r3CornerObjIso D hD c ht extEquiv R j isDp t true true S).hom x))

/-! #### 3d. Face-map evaluation lemmas -/

/-- Evaluation of the `c`-direction face map on `r3Cube`. -/
theorem faceMap_c_eq (isDp a b : Bool) (S : Finset (Fin m)) :
    (r3CornerObjIso D hD c ht extEquiv R j isDp a b false S).inv ≫
      ((cubeFaceAt b (cubeFaceAt a (r3Cube D hD c ht extEquiv R j isDp))).cubeFaceMapAt
        (Fin.last m)).app S ≫
      (r3CornerObjIso D hD c ht extEquiv R j isDp a b true S).hom =
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).map
      (homOfLE (by rw [r3Sub_flip_c]; exact Finset.subset_insert _ _)) :=
  r3CornerCube_faceMap_c_mapCubeFunctor (r3Equiv D c extEquiv isDp)
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j) a b S _

/-- Evaluation of the `b`-direction face map on `r3Cube`. -/
theorem faceMap_b_eq (isDp a c_bit : Bool) (S : Finset (Fin m)) :
    let eb := cubeFaceAtMap c_bit
      ((cubeFaceAt a (r3Cube D hD c ht extEquiv R j isDp)).cubeFaceMapAt (Fin.last (m + 1)))
    (r3CornerObjIso D hD c ht extEquiv R j isDp a false c_bit S).inv ≫ eb.app S ≫
      (r3CornerObjIso D hD c ht extEquiv R j isDp a true c_bit S).hom =
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).map
      (homOfLE (by rw [r3Sub_flip_b]; exact Finset.subset_insert _ _)) :=
  r3CornerCube_faceMap_b_mapCubeFunctor (r3Equiv D c extEquiv isDp)
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j) a c_bit S _

/-- Evaluation of the `a`-direction face map on `r3Cube`. -/
theorem faceMap_a_eq (isDp b c_bit : Bool) (S : Finset (Fin m)) :
    let ea := cubeFaceAtMap c_bit (cubeFaceAtMap b
      ((r3Cube D hD c ht extEquiv R j isDp).cubeFaceMapAt (Fin.last (m + 2))))
    (r3CornerObjIso D hD c ht extEquiv R j isDp false b c_bit S).inv ≫ ea.app S ≫
      (r3CornerObjIso D hD c ht extEquiv R j isDp true b c_bit S).hom =
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j).map
      (homOfLE (by rw [r3Sub_flip_a]; exact Finset.subset_insert _ _)) :=
  r3CornerCube_faceMap_a_mapCubeFunctor (r3Equiv D c extEquiv isDp)
    ((r3Code D c isDp).resolutionCube (r3Code_isPlanar D c ht.arcs hD isDp) R j) b c_bit S _

end R3CubeSetup

end PaperLib.KhovanovReidemeister

end
