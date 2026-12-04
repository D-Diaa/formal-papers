module

public import PaperLib.CategoryTheory.HigherToposAlgebra.FiberHomotopy
public import PaperLib.CategoryTheory.HigherToposAlgebra.JoinAssoc
public import PaperLib.CategoryTheory.HigherToposAlgebra.MappingSpaceBridge
public import PaperLib.CategoryTheory.HigherToposAlgebra.TrivialFibration

import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration
import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Join anodyneness and mapping spaces out of colimits

Combinatorial join-anodyne lifting results and the weak contractibility of mapping spaces out of a
colimit cocone when the mapping spaces out of all diagram vertices are weakly contractible.

## Main declarations

* `SSet.rlp_monomorphisms_slice_map_of_rightFibration`: if `q : P ⟶ B` is a right fibration,
  then `slice.map (𝟙 Δ[0]) q : P_{/p₀} ⟶ B_{/q(p₀)}` has the right lifting property with
  respect to all monomorphisms.
* `SSet.rightAnodyneExtensions_join_inr`, `SSet.leftAnodyneExtensions_join_inl`,
  `SSet.leftAnodyneExtensions_const_zero_stdSimplex`: cone inclusions `Δ[0] ⟶ U ⋆ Δ[0]` are
  right anodyne, `Δ[0] ⟶ Δ[0] ⋆ U` are left anodyne, and `const 0 : Δ[0] ⟶ Δ[k]` is left
  anodyne.
* `SSet.rlp_monomorphisms_coslice_map_inr`, `SSet.rlp_monomorphisms_coslice_map_inl_of_isColimit`:
  restriction maps from `E_{u/}` along `join.inr` and (for a colimit cocone) along `join.inl` are
  trivial fibrations.
* `SSet.isWeaklyContractible_leftMappingSpace_of_isColimit`: if `c` is a colimit cocone under
  `p : U ⟶ E` in a quasicategory `E` and `E.leftMappingSpace (p u) t` is weakly contractible for
  every vertex `u` of `U`, then `E.leftMappingSpace (coslice.π p c) t` is weakly contractible.
* `SSet.isColimit_of_rightFibration_preserves`: a right fibration that preserves colimits reflects
  colimits when the domain admits colimits.
-/

public section

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

section JoinStdSimplexHelpers

private lemma fiber_ι_comp {X B : SSet.{u}} (p : X ⟶ B) (b : B _⦋0⦌) :
    (fiber p b).ι ≫ p = const b :=
  (range_le_fiber_iff _ _ _).1 (by rintro _ _ ⟨x, rfl⟩; exact x.2)

private lemma mem_fiber_zero_iff {X B : SSet.{u}} (p : X ⟶ B) (b : B _⦋0⦌) (x : X _⦋0⦌) :
    x ∈ (fiber p b).obj (op ⦋0⦌) ↔ p.app (op ⦋0⦌) x = b := by
  rw [mem_fiber_iff]
  have hid : (⦋0⦌.const ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 ⦋0⦌ := by
    ext i; fin_cases i; rfl
  rw [hid, op_id, B.map_id, ConcreteCategory.id_apply]

private def zeroAddIso (n : ℕ) : (Δ[0 + n + 1] : SSet.{u}) ≅ Δ[n + 1] :=
  stdSimplex.mapIso
    { hom := SimplexCategory.mkHom ⟨fun i ↦ Fin.cast (by omega) i, fun _ _ h ↦ h⟩
      inv := SimplexCategory.mkHom ⟨fun i ↦ Fin.cast (by omega) i, fun _ _ h ↦ h⟩
      hom_inv_id := by ext i; rfl
      inv_hom_id := by ext i; rfl }

private noncomputable def joinZeroIso (n : ℕ) : join (Δ[0] : SSet.{u}) Δ[n] ≅ Δ[n + 1] :=
  join.stdSimplexIso 0 n ≪≫ zeroAddIso n

private lemma zeroAddIso_inv_app_apply {n d : ℕ} (x : (Δ[n + 1] : SSet.{u}) _⦋d⦌)
    (t : Fin (d + 1)) :
    (((zeroAddIso n).inv.app (op ⦋d⦌) x t : Fin (0 + n + 2)) : ℕ) = (x t : ℕ) :=
  rfl

private lemma zeroAddIso_hom_app_apply {n d : ℕ} (x : (Δ[0 + n + 1] : SSet.{u}) _⦋d⦌)
    (t : Fin (d + 1)) :
    (((zeroAddIso n).hom.app (op ⦋d⦌) x t : Fin (n + 2)) : ℕ) = (x t : ℕ) :=
  rfl

private noncomputable def joinMapIso {A A' B B' : SSet.{u}} (e₁ : A ≅ A') (e₂ : B ≅ B') :
    join A B ≅ join A' B' where
  hom := join.map e₁.hom e₂.hom
  inv := join.map e₁.inv e₂.inv
  hom_inv_id := by rw [← join.map_comp, e₁.hom_inv_id, e₂.hom_inv_id, join.map_id]
  inv_hom_id := by rw [← join.map_comp, e₁.inv_hom_id, e₂.inv_hom_id, join.map_id]

private lemma coslice_map_eq {K₁ K₂ X₁ X₂ : SSet.{u}}
    {p₁ : K₁ ⟶ X₁} {p₂ : K₂ ⟶ X₂}
    {f f' : K₂ ⟶ K₁} {g g' : X₁ ⟶ X₂} (hf : f = f') (hg : g = g')
    (h₁ : f ≫ p₁ ≫ g = p₂) (h₂ : f' ≫ p₁ ≫ g' = p₂) :
    coslice.map f g h₁ = coslice.map f' g' h₂ := by
  subst hf; subst hg; rfl

private lemma slice_map_eq {K₁ K₂ X₁ X₂ : SSet.{u}}
    {p₁ : K₁ ⟶ X₁} {p₂ : K₂ ⟶ X₂}
    {f f' : K₂ ⟶ K₁} {g g' : X₁ ⟶ X₂} (hf : f = f') (hg : g = g')
    (h₁ : f ≫ p₁ ≫ g = p₂) (h₂ : f' ≫ p₁ ≫ g' = p₂) :
    slice.map f g h₁ = slice.map f' g' h₂ := by
  subst hf; subst hg; rfl

private lemma coslice_map_eq_id {K X : SSet.{u}} {p : K ⟶ X} {f : K ⟶ K} {g : X ⟶ X}
    (hf : f = 𝟙 K) (hg : g = 𝟙 X) (h : f ≫ p ≫ g = p) :
    coslice.map f g h = 𝟙 (coslice p) :=
  (coslice_map_eq hf hg h (by rw [Category.id_comp, Category.comp_id])).trans (coslice.map_id _)

private lemma slice_map_eq_id {K X : SSet.{u}} {p : K ⟶ X} {f : K ⟶ K} {g : X ⟶ X}
    (hf : f = 𝟙 K) (hg : g = 𝟙 X) (h : f ≫ p ≫ g = p) :
    slice.map f g h = 𝟙 (slice p) :=
  (slice_map_eq hf hg h (by rw [Category.id_comp, Category.comp_id])).trans (slice.map_id _)

private lemma objEquiv_p {K L : SSet.{u}} {d : ℕ} (s : (join K L) _⦋d⦌) :
    (join.objEquiv s).p = yonedaEquiv.symm s ≫ join.π K L := by
  rw [← join.univ_precomp_yonedaEquiv_symm s, JoinData.precomp_p, join.univ_p]

private lemma inl_app_objEquiv_left_app {K L : SSet.{u}} {d a : ℕ}
    (s : (join K L) _⦋d⦌) (y : Δ[d] _⦋a⦌)
    (hy : y ∈ (joinFiber (join.objEquiv s).p 0).obj (op ⦋a⦌)) :
    (join.inl K L).app (op ⦋a⦌) ((join.objEquiv s).left.app (op ⦋a⦌) ⟨y, hy⟩) =
      (yonedaEquiv.symm s).app (op ⦋a⦌) y := by
  have he := (join.univ_precomp_yonedaEquiv_symm s).symm
  rw [JoinData.congr_left_app he y hy (by rwa [he] at hy), JoinData.precomp_left_app]
  exact join.inl_app_univ_left_app _ _

private lemma inr_app_objEquiv_right_app {K L : SSet.{u}} {d a : ℕ}
    (s : (join K L) _⦋d⦌) (y : Δ[d] _⦋a⦌)
    (hy : y ∈ (joinFiber (join.objEquiv s).p 1).obj (op ⦋a⦌)) :
    (join.inr K L).app (op ⦋a⦌) ((join.objEquiv s).right.app (op ⦋a⦌) ⟨y, hy⟩) =
      (yonedaEquiv.symm s).app (op ⦋a⦌) y := by
  have he := (join.univ_precomp_yonedaEquiv_symm s).symm
  rw [JoinData.congr_right_app he y hy (by rwa [he] at hy), JoinData.precomp_right_app]
  exact join.inr_app_univ_right_app _ _

private lemma mem_joinFiber_zero_of_stdSimplexIso_inv {n m d a : ℕ} (x : Δ[n + m + 1] _⦋d⦌)
    (y : Δ[d] _⦋a⦌) :
    y ∈ (joinFiber (join.objEquiv ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).p 0).obj
      (op ⦋a⦌) ↔ ∀ t : Fin (a + 1), (x (y t) : ℕ) ≤ n := by
  rw [mem_joinFiber_iff, objEquiv_p]
  have hp : yonedaEquiv.symm ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x) ≫
      join.π Δ[n] Δ[m] = yonedaEquiv.symm x ≫ (join.stdSimplexIso n m).inv ≫
        join.π Δ[n] Δ[m] := by
    rw [← yonedaEquiv_symm_comp, Category.assoc]
  rw [hp]
  constructor <;> intro h t
  · have h1 := h t
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.hom_app_apply,
      join.yonedaEquiv_stdSimplexIso_inv_comp_π, stdSimplex.hom_app_apply,
      Equiv.apply_symm_apply] at h1
    split_ifs at h1 with hle
    · exact hle
    · exact absurd h1 (by decide)
  · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.hom_app_apply,
      join.yonedaEquiv_stdSimplexIso_inv_comp_π, stdSimplex.hom_app_apply,
      Equiv.apply_symm_apply]
    split_ifs with hle
    · rfl
    · exact absurd (h t) hle

private lemma mem_joinFiber_one_of_stdSimplexIso_inv {n m d a : ℕ} (x : Δ[n + m + 1] _⦋d⦌)
    (y : Δ[d] _⦋a⦌) :
    y ∈ (joinFiber (join.objEquiv ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).p 1).obj
      (op ⦋a⦌) ↔ ∀ t : Fin (a + 1), n < (x (y t) : ℕ) := by
  rw [mem_joinFiber_iff, objEquiv_p]
  have hp : yonedaEquiv.symm ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x) ≫
      join.π Δ[n] Δ[m] = yonedaEquiv.symm x ≫ (join.stdSimplexIso n m).inv ≫
        join.π Δ[n] Δ[m] := by
    rw [← yonedaEquiv_symm_comp, Category.assoc]
  rw [hp]
  constructor <;> intro h t
  · have h1 := h t
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.hom_app_apply,
      join.yonedaEquiv_stdSimplexIso_inv_comp_π, stdSimplex.hom_app_apply,
      Equiv.apply_symm_apply] at h1
    split_ifs at h1 with hle
    · exact absurd h1 (by decide)
    · omega
  · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.hom_app_apply,
      join.yonedaEquiv_stdSimplexIso_inv_comp_π, stdSimplex.hom_app_apply,
      Equiv.apply_symm_apply]
    split_ifs with hle
    · have := h t; omega
    · rfl

private lemma objEquiv_left_app_apply_of_stdSimplexIso_inv {n m d a : ℕ}
    (x : Δ[n + m + 1] _⦋d⦌) (y : Δ[d] _⦋a⦌)
    (hy : y ∈ (joinFiber (join.objEquiv
      ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).p 0).obj (op ⦋a⦌)) (t : Fin (a + 1)) :
    (((join.objEquiv ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).left.app (op ⦋a⦌)
      ⟨y, hy⟩ t : Fin (n + 1)) : ℕ) = (x (y t) : ℕ) := by
  let u := (join.objEquiv ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).left.app
    (op ⦋a⦌) ⟨y, hy⟩
  have h1 := congrArg (fun f : (join Δ[n] Δ[m]) _⦋a⦌ ↦
    ((join.stdSimplexIso n m).hom.app (op ⦋a⦌) f t : ℕ))
    (inl_app_objEquiv_left_app ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x) y hy)
  have hL : ((join.stdSimplexIso n m).hom.app (op ⦋a⦌)
      ((join.inl Δ[n] Δ[m]).app (op ⦋a⦌) u) t : ℕ) = (u t : ℕ) := by
    change ((join.inl Δ[n] Δ[m] ≫ (join.stdSimplexIso n m).hom).app (op ⦋a⦌) u t : ℕ) =
      (u t : ℕ)
    rw [stdSimplex.hom_app_apply, join.yonedaEquiv_inl_comp_stdSimplexIso_hom, Fin.val_castLE]
  have hR : ((join.stdSimplexIso n m).hom.app (op ⦋a⦌)
      ((yonedaEquiv.symm
        ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).app (op ⦋a⦌) y) t : ℕ) =
      (x (y t) : ℕ) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← yonedaEquiv_symm_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, stdSimplex.hom_app_apply,
      Equiv.apply_symm_apply]
  exact hL.symm.trans (h1.trans hR)

private lemma objEquiv_right_app_apply_of_stdSimplexIso_inv {n m d a : ℕ}
    (x : Δ[n + m + 1] _⦋d⦌) (y : Δ[d] _⦋a⦌)
    (hy : y ∈ (joinFiber (join.objEquiv
      ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).p 1).obj (op ⦋a⦌)) (t : Fin (a + 1)) :
    n + 1 + (((join.objEquiv ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).right.app
      (op ⦋a⦌) ⟨y, hy⟩ t : Fin (m + 1)) : ℕ) = (x (y t) : ℕ) := by
  let u := (join.objEquiv ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).right.app
    (op ⦋a⦌) ⟨y, hy⟩
  have h1 := congrArg (fun f : (join Δ[n] Δ[m]) _⦋a⦌ ↦
    ((join.stdSimplexIso n m).hom.app (op ⦋a⦌) f t : ℕ))
    (inr_app_objEquiv_right_app ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x) y hy)
  have hL : ((join.stdSimplexIso n m).hom.app (op ⦋a⦌)
      ((join.inr Δ[n] Δ[m]).app (op ⦋a⦌) u) t : ℕ) = n + 1 + (u t : ℕ) := by
    change ((join.inr Δ[n] Δ[m] ≫ (join.stdSimplexIso n m).hom).app (op ⦋a⦌) u t : ℕ) =
      n + 1 + (u t : ℕ)
    rw [stdSimplex.hom_app_apply, join.yonedaEquiv_inr_comp_stdSimplexIso_hom, Fin.val_cast,
      Fin.val_natAdd]
  have hR : ((join.stdSimplexIso n m).hom.app (op ⦋a⦌)
      ((yonedaEquiv.symm
        ((join.stdSimplexIso n m).inv.app (op ⦋d⦌) x)).app (op ⦋a⦌) y) t : ℕ) =
      (x (y t) : ℕ) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← yonedaEquiv_symm_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, stdSimplex.hom_app_apply,
      Equiv.apply_symm_apply]
  exact hL.symm.trans (h1.trans hR)

private lemma preimage_range_join_map_boundary_id (n : ℕ) :
    (Subcomplex.range (join.map ∂Δ[n].ι (𝟙 (Δ[0] : SSet.{u})))).preimage
      (join.stdSimplexIso n 0).inv = Λ[n + 1, Fin.last (n + 1)] := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ d
  rw [Subcomplex.preimage_obj, Set.mem_preimage, join.mem_range_map_ι_id_iff,
    mem_horn_iff_notMem_range]
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have hhit : ∀ j : Fin (n + 1), ∃ t : Fin (d + 1), x t = j.castSucc := fun j ↦
      hall j.castSucc (Fin.ne_of_lt (Fin.castSucc_lt_last j))
    let t_of (j : Fin (n + 1)) : Fin (d + 1) := (hhit j).choose
    have ht_of (j : Fin (n + 1)) : x (t_of j) = j.castSucc := (hhit j).choose_spec
    have hmono : Monotone t_of := fun a b hab ↦ by
      by_contra hlt
      push Not at hlt
      have hle : x (t_of b) ≤ x (t_of a) := stdSimplex.monotone_apply x hlt.le
      rw [ht_of a, ht_of b] at hle
      have hba : b ≤ a := Fin.le_def.1 hle
      exact lt_irrefl _ (lt_of_lt_of_le hlt (by rw [le_antisymm hab hba]))
    let y : Δ[d] _⦋n⦌ := stdSimplex.objMk ⟨t_of, hmono⟩
    have hy_mem : y ∈ (joinFiber (join.objEquiv
        ((join.stdSimplexIso n 0).inv.app (op ⦋d⦌) x)).p 0).obj (op ⦋n⦌) := by
      rw [mem_joinFiber_zero_of_stdSimplexIso_inv]
      intro j
      change (x (t_of j) : ℕ) ≤ n
      rw [ht_of j, Fin.val_castSucc]
      omega
    have hy_bd := h (op ⦋n⦌) y hy_mem
    rw [mem_boundary_iff_notMem_range] at hy_bd
    obtain ⟨j, hj⟩ := hy_bd
    apply hj
    refine ⟨j, Fin.ext ?_⟩
    rw [@objEquiv_left_app_apply_of_stdSimplexIso_inv n 0 d n x y hy_mem j]
    change (x (t_of j) : ℕ) = (j : ℕ)
    rw [ht_of j, Fin.val_castSucc]
  · rintro ⟨k, hk, hkx⟩ c y hy
    induction c using Opposite.rec with | op c
    induction c using SimplexCategory.rec with | _ a
    rw [mem_boundary_iff_notMem_range]
    have hk_le : (k : ℕ) ≤ n := by
      have h1 := k.isLt
      have h2 : (k : ℕ) ≠ n + 1 := fun h ↦ hk (Fin.ext h)
      omega
    refine ⟨⟨k, by omega⟩, fun ⟨t, ht⟩ ↦ hkx ⟨y t, Fin.ext ?_⟩⟩
    have hval := @objEquiv_left_app_apply_of_stdSimplexIso_inv n 0 d a x y hy t
    rw [ht] at hval
    exact hval.symm

private lemma preimage_range_join_map_id_boundary (n : ℕ) :
    (Subcomplex.range (join.map (𝟙 (Δ[0] : SSet.{u})) ∂Δ[n].ι)).preimage
      (joinZeroIso n).inv = Λ[n + 1, 0] := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ d
  let x' : Δ[0 + n + 1] _⦋d⦌ := (zeroAddIso n).inv.app (op ⦋d⦌) x
  change ((join.stdSimplexIso 0 n).inv.app (op ⦋d⦌) x') ∈
      (Subcomplex.range (join.map (𝟙 Δ[0]) ∂Δ[n].ι)).obj (op ⦋d⦌) ↔
    x ∈ Λ[n + 1, 0].obj (op ⦋d⦌)
  rw [join.mem_range_map_id_ι_iff, mem_horn_iff_notMem_range]
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have hhit : ∀ j : Fin (n + 1), ∃ t : Fin (d + 1), x t = j.succ := fun j ↦
      hall j.succ (Fin.succ_ne_zero j)
    let t_of (j : Fin (n + 1)) : Fin (d + 1) := (hhit j).choose
    have ht_of (j : Fin (n + 1)) : x (t_of j) = j.succ := (hhit j).choose_spec
    have hmono : Monotone t_of := fun a b hab ↦ by
      by_contra hlt
      push Not at hlt
      have hle : x (t_of b) ≤ x (t_of a) := stdSimplex.monotone_apply x hlt.le
      rw [ht_of a, ht_of b] at hle
      have hba : b ≤ a := Fin.le_def.1 (Nat.le_of_succ_le_succ (Fin.le_def.1 hle))
      exact lt_irrefl _ (lt_of_lt_of_le hlt (by rw [le_antisymm hab hba]))
    let y : Δ[d] _⦋n⦌ := stdSimplex.objMk ⟨t_of, hmono⟩
    have hy_mem : y ∈ (joinFiber (join.objEquiv
        ((join.stdSimplexIso 0 n).inv.app (op ⦋d⦌) x')).p 1).obj (op ⦋n⦌) := by
      rw [mem_joinFiber_one_of_stdSimplexIso_inv]
      intro j
      change 0 < (x' (t_of j) : ℕ)
      rw [zeroAddIso_inv_app_apply, ht_of j, Fin.val_succ]
      omega
    have hy_bd := h (op ⦋n⦌) y hy_mem
    rw [mem_boundary_iff_notMem_range] at hy_bd
    obtain ⟨j, hj⟩ := hy_bd
    apply hj
    refine ⟨j, Fin.ext ?_⟩
    have hval := @objEquiv_right_app_apply_of_stdSimplexIso_inv 0 n d n x' y hy_mem j
    have hx' : (x' (y j) : ℕ) = (j : ℕ) + 1 := by
      change (x' (t_of j) : ℕ) = (j : ℕ) + 1
      rw [zeroAddIso_inv_app_apply, ht_of j, Fin.val_succ]
    omega
  · rintro ⟨k, hk, hkx⟩ c y hy
    induction c using Opposite.rec with | op c
    induction c using SimplexCategory.rec with | _ a
    rw [mem_boundary_iff_notMem_range]
    have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hk (Fin.ext h))
    refine ⟨⟨k - 1, by have := k.isLt; omega⟩,
      fun ⟨t, ht⟩ ↦ hkx ⟨y t, Fin.ext ?_⟩⟩
    have hval := @objEquiv_right_app_apply_of_stdSimplexIso_inv 0 n d a x' y hy t
    rw [ht, zeroAddIso_inv_app_apply] at hval
    simp only at hval
    omega

private lemma not_nonempty_boundary_zero : ¬ (∂Δ[0] : SSet.{u}).Nonempty := fun ⟨v⟩ ↦ by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range v.1).1 v.2
  exact hj ⟨0, Fin.ext (by omega)⟩

private lemma range_comp_of_isIso {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] :
    Subcomplex.range (f ≫ g) = Subcomplex.range g := by
  rw [Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]

private lemma preimage_image_iso_inv {X Y : SSet.{u}} (e : X ≅ Y) (A : Y.Subcomplex) :
    (A.image e.inv).preimage e.inv = A := by
  ext ⟨k⟩ x
  simp only [Subcomplex.preimage_obj, Subcomplex.image_obj, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have h := congrArg (e.hom.app (op k)) hxy
    simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id,
      NatTrans.id_app, ConcreteCategory.id_apply] at h
    rwa [← h]
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma preimage_range_join_map_boundary_zero_id (n : ℕ) :
    (Subcomplex.range (join.map ∂Δ[0].ι (𝟙 (Δ[n] : SSet.{u})))).preimage
      (joinZeroIso n).inv = stdSimplex.face ({0}ᶜ : Finset (Fin (n + 2))) := by
  have : IsIso (join.inr (∂Δ[0] : SSet.{u}) Δ[n]) := join.isIso_inr not_nonempty_boundary_zero
  have hrange : Subcomplex.range (join.map ∂Δ[0].ι (𝟙 (Δ[n] : SSet.{u}))) =
      Subcomplex.range (join.inr (Δ[0] : SSet.{u}) Δ[n]) := by
    have hcomp : join.inr (∂Δ[0] : SSet.{u}) Δ[n] ≫ join.map ∂Δ[0].ι (𝟙 Δ[n]) =
        join.inr (Δ[0] : SSet.{u}) Δ[n] := by
      rw [join.inr_map, Category.id_comp]
    rw [← hcomp]
    exact (range_comp_of_isIso _ _).symm
  rw [hrange]
  have hδ : join.inr (Δ[0] : SSet.{u}) Δ[n] =
      stdSimplex.δ (0 : Fin (n + 2)) ≫ (joinZeroIso n).inv := by
    rw [Iso.eq_comp_inv]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ Fin.ext ?_
    change (((join.inr Δ[0] Δ[n] ≫ (join.stdSimplexIso 0 n).hom) ≫
      (zeroAddIso n).hom).app (op ⦋n⦌) (yonedaEquiv (𝟙 Δ[n])) t : ℕ) = _
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, zeroAddIso_hom_app_apply,
      stdSimplex.hom_app_apply, join.yonedaEquiv_inr_comp_stdSimplexIso_hom,
      stdSimplex.yonedaEquiv_id_apply, ← Category.comp_id (stdSimplex.δ (0 : Fin (n + 2))),
      stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply, stdSimplex.yonedaEquiv_id_apply,
      Fin.val_cast, Fin.val_natAdd, Fin.succAbove_zero, Fin.val_succ]
    omega
  rw [hδ, Subcomplex.range_comp, preimage_image_iso_inv, stdSimplex.range_δ]

private lemma preimage_unionJoin_boundary_zero_boundary (n : ℕ) :
    (Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[n]).preimage
      (joinZeroIso n).inv = ∂Δ[n + 1] := by
  rw [Subcomplex.unionJoin_def, Subcomplex.preimage_max,
    preimage_range_join_map_boundary_zero_id n, preimage_range_join_map_id_boundary n]
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ d
  simp only [Subfunctor.max_obj, Set.mem_union, stdSimplex.mem_face_iff, mem_horn_iff_notMem_range,
    mem_boundary_iff_notMem_range, Finset.mem_compl, Finset.mem_singleton]
  constructor
  · rintro (h0 | ⟨j, _, hj⟩)
    · exact ⟨0, fun ⟨t, ht⟩ ↦ h0 t ht⟩
    · exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    by_cases h0 : j = 0
    · left
      subst h0
      intro t ht
      exact hj ⟨t, ht⟩
    · right
      exact ⟨j, h0, hj⟩

end JoinStdSimplexHelpers

section JoinAnodyne

/-- If `q : P ⟶ B` is a right fibration, then `slice.map (𝟙 Δ[0]) q` from `P_{/p₀}` to
`B_{/q(p₀)}` has the right lifting property with respect to all monomorphisms. -/
theorem rlp_monomorphisms_slice_map_of_rightFibration {P B : SSet.{u}} (q : P ⟶ B)
    [RightFibration q] (p₀ : P _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (slice.map (𝟙 (Δ[0] : SSet.{u})) q (by rw [Category.id_comp, const_comp]) :
        slice (const p₀) ⟶ slice (const (q.app (op ⦋0⦌) p₀))) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let E := join.stdSimplexIso.{u} n 0
  let R : (join (Δ[n] : SSet.{u}) Δ[0]).Subcomplex :=
    Subcomplex.range (join.map ∂Δ[n].ι (𝟙 (Δ[0] : SSet.{u})))
  have hR : R.preimage E.inv = Λ[n + 1, Fin.last (n + 1)] :=
    preimage_range_join_map_boundary_id n
  let I : (R : SSet.{u}) ≅ (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) :=
    Subcomplex.isoOfPreimageEq E hR
  let eR : join (∂Δ[n] : SSet.{u}) Δ[0] ≅ (R : SSet.{u}) :=
    asIso (Subcomplex.toRange (join.map ∂Δ[n].ι (𝟙 (Δ[0] : SSet.{u}))))
  let topMap : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ P :=
    I.inv ≫ eR.inv ≫ (slice.homEquiv a).1
  let botMap : (Δ[n + 1] : SSet.{u}) ⟶ B := E.inv ≫ (slice.homEquiv b).1
  have hcomm : topMap ≫ q = Λ[n + 1, Fin.last (n + 1)].ι ≫ botMap := by
    have hsq := congrArg (fun F ↦ (slice.homEquiv F).1) sq.w
    rw [slice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
      slice.homEquiv_comp_coe] at hsq
    dsimp [topMap, botMap]
    rw [Category.assoc, Category.assoc, hsq]
    have h1 : eR.inv ≫ join.map ∂Δ[n].ι (𝟙 Δ[0]) = R.ι := by
      rw [Iso.inv_comp_eq]; exact (Subcomplex.toRange_ι _).symm
    rw [reassoc_of% h1, Subcomplex.isoOfPreimageEq_inv_ι_assoc E hR]
  have : HasLiftingProperty Λ[n + 1, Fin.last (n + 1)].ι q :=
    (rightFibration_iff_hasLiftingProperty q).1 inferInstance (Fin.last (n + 1))
      (by rw [Fin.lt_def]; simp)
  let sq' : CommSq topMap Λ[n + 1, Fin.last (n + 1)].ι q botMap := ⟨hcomm⟩
  let τ : join (Δ[n] : SSet.{u}) Δ[0] ⟶ P := E.hom ≫ sq'.lift
  have hτ_bd : join.map ∂Δ[n].ι (𝟙 Δ[0]) ≫ τ = (slice.homEquiv a).1 := by
    have h1 : join.map ∂Δ[n].ι (𝟙 Δ[0]) ≫ E.hom =
        eR.hom ≫ I.hom ≫ Λ[n + 1, Fin.last (n + 1)].ι := by
      rw [← Subcomplex.toRange_ι (join.map ∂Δ[n].ι (𝟙 Δ[0])), Category.assoc,
        Subcomplex.isoOfPreimageEq_hom_ι E hR]
      rfl
    dsimp [τ]
    rw [reassoc_of% h1, sq'.fac_left]
    simp [topMap]
  have hτ_inr : join.inr (Δ[n] : SSet.{u}) Δ[0] ≫ τ = const p₀ := by
    calc join.inr Δ[n] Δ[0] ≫ τ
        = join.inr ∂Δ[n] Δ[0] ≫ join.map ∂Δ[n].ι (𝟙 Δ[0]) ≫ τ := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = const p₀ := by rw [hτ_bd, (slice.homEquiv a).2]
  have hτ_q : τ ≫ q = (slice.homEquiv b).1 := by
    dsimp [τ]; rw [Category.assoc, sq'.fac_right]; simp [botMap]
  refine ⟨⟨{ l := slice.homEquiv.symm ⟨τ, hτ_inr⟩
             fac_left := slice.hom_ext (by
               rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hτ_bd])
             fac_right := slice.hom_ext (by
               rw [slice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
                 Equiv.apply_symm_apply, hτ_q]) }⟩⟩

/-- If `q : P ⟶ B` is a left fibration, then `coslice.map (𝟙 Δ[0]) q` from `P_{p₀/}` to
`B_{q(p₀)/}` has the right lifting property with respect to all monomorphisms. -/
theorem rlp_monomorphisms_coslice_map_of_leftFibration {P B : SSet.{u}} (q : P ⟶ B)
    [LeftFibration q] (p₀ : P _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (coslice.map (𝟙 (Δ[0] : SSet.{u})) q (by rw [Category.id_comp, const_comp]) :
        coslice (const p₀) ⟶ coslice (const (q.app (op ⦋0⦌) p₀))) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let E := joinZeroIso.{u} n
  let R : (join (Δ[0] : SSet.{u}) Δ[n]).Subcomplex :=
    Subcomplex.range (join.map (𝟙 (Δ[0] : SSet.{u})) ∂Δ[n].ι)
  have hR : R.preimage E.inv = Λ[n + 1, 0] :=
    preimage_range_join_map_id_boundary n
  let I : (R : SSet.{u}) ≅ (Λ[n + 1, 0] : SSet.{u}) :=
    Subcomplex.isoOfPreimageEq E hR
  let eR : join (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ≅ (R : SSet.{u}) :=
    asIso (Subcomplex.toRange (join.map (𝟙 (Δ[0] : SSet.{u})) ∂Δ[n].ι))
  let topMap : (Λ[n + 1, 0] : SSet.{u}) ⟶ P :=
    I.inv ≫ eR.inv ≫ (coslice.homEquiv a).1
  let botMap : (Δ[n + 1] : SSet.{u}) ⟶ B := E.inv ≫ (coslice.homEquiv b).1
  have hcomm : topMap ≫ q = Λ[n + 1, 0].ι ≫ botMap := by
    have hsq := congrArg (fun F ↦ (coslice.homEquiv F).1) sq.w
    rw [coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
      coslice.homEquiv_comp_coe] at hsq
    dsimp [topMap, botMap]
    rw [Category.assoc, Category.assoc, hsq]
    have h1 : eR.inv ≫ join.map (𝟙 Δ[0]) ∂Δ[n].ι = R.ι := by
      rw [Iso.inv_comp_eq]; exact (Subcomplex.toRange_ι _).symm
    rw [reassoc_of% h1, Subcomplex.isoOfPreimageEq_inv_ι_assoc E hR]
  have : HasLiftingProperty Λ[n + 1, 0].ι q :=
    (leftFibration_iff_hasLiftingProperty q).1 inferInstance (0 : Fin (n + 2))
      (by rw [Fin.lt_def]; simp)
  let sq' : CommSq topMap Λ[n + 1, 0].ι q botMap := ⟨hcomm⟩
  let τ : join (Δ[0] : SSet.{u}) Δ[n] ⟶ P := E.hom ≫ sq'.lift
  have hτ_bd : join.map (𝟙 Δ[0]) ∂Δ[n].ι ≫ τ = (coslice.homEquiv a).1 := by
    have h1 : join.map (𝟙 Δ[0]) ∂Δ[n].ι ≫ E.hom =
        eR.hom ≫ I.hom ≫ Λ[n + 1, 0].ι := by
      rw [← Subcomplex.toRange_ι (join.map (𝟙 Δ[0]) ∂Δ[n].ι), Category.assoc,
        Subcomplex.isoOfPreimageEq_hom_ι E hR]
      rfl
    dsimp [τ]
    rw [reassoc_of% h1, sq'.fac_left]
    simp [topMap]
  have hτ_inl : join.inl (Δ[0] : SSet.{u}) Δ[n] ≫ τ = const p₀ := by
    calc join.inl Δ[0] Δ[n] ≫ τ
        = join.inl Δ[0] ∂Δ[n] ≫ join.map (𝟙 Δ[0]) ∂Δ[n].ι ≫ τ := by
          rw [join.inl_map_assoc, Category.id_comp]
      _ = const p₀ := by rw [hτ_bd, (coslice.homEquiv a).2]
  have hτ_q : τ ≫ q = (coslice.homEquiv b).1 := by
    dsimp [τ]; rw [Category.assoc, sq'.fac_right]; simp [botMap]
  refine ⟨⟨{ l := coslice.homEquiv.symm ⟨τ, hτ_inl⟩
             fac_left := coslice.hom_ext (by
               rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, hτ_bd])
             fac_right := coslice.hom_ext (by
               rw [coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
                 Equiv.apply_symm_apply, hτ_q]) }⟩⟩

/-- For every simplicial set `U`, the cone-vertex inclusion
`join.inr U Δ[0] : Δ[0] ⟶ U ⋆ Δ[0]` is a right anodyne extension. -/
theorem rightAnodyneExtensions_join_inr (U : SSet.{u}) :
    rightAnodyneExtensions (join.inr U (Δ[0] : SSet.{u})) := by
  rw [rightAnodyneExtensions_eq_llp]
  intro P B q hq
  have : RightFibration q := (rightFibration_iff q).2 hq
  refine ⟨fun {a b} sq ↦ ?_⟩
  let p₀ : P _⦋0⦌ := yonedaEquiv a
  have ha : a = const p₀ := by
    rw [← yonedaEquiv_symm_zero]; exact (yonedaEquiv.symm_apply_apply a).symm
  have hb : join.inr U Δ[0] ≫ b = const (q.app (op ⦋0⦌) p₀) := by
    rw [← sq.w, ha, const_comp]
  let m := slice.map (𝟙 (Δ[0] : SSet.{u})) q (by rw [Category.id_comp, const_comp] :
    𝟙 Δ[0] ≫ const p₀ ≫ q = const (q.app (op ⦋0⦌) p₀))
  have hm : (monomorphisms SSet.{u}).rlp m := rlp_monomorphisms_slice_map_of_rightFibration q p₀
  have : HasLiftingProperty (⊥ : U.Subcomplex).ι m :=
    hm _ (monomorphisms.infer_property (⊥ : U.Subcomplex).ι)
  let sq' : CommSq (Subcomplex.isInitialBot.to _) (⊥ : U.Subcomplex).ι m
      (slice.homEquiv.symm ⟨b, hb⟩) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let τ : join U Δ[0] ⟶ P := (slice.homEquiv sq'.lift).1
  refine ⟨⟨{ l := τ
             fac_left := by rw [(slice.homEquiv sq'.lift).2, ha]
             fac_right := by
               have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq'.fac_right
               rw [slice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
                 Equiv.apply_symm_apply] at h
               exact h }⟩⟩

/-- For every simplicial set `U`, the cone-vertex inclusion
`join.inl Δ[0] U : Δ[0] ⟶ Δ[0] ⋆ U` is a left anodyne extension. -/
theorem leftAnodyneExtensions_join_inl (U : SSet.{u}) :
    leftAnodyneExtensions (join.inl (Δ[0] : SSet.{u}) U) := by
  rw [leftAnodyneExtensions_eq_llp]
  intro P B q hq
  have : LeftFibration q := (leftFibration_iff q).2 hq
  refine ⟨fun {a b} sq ↦ ?_⟩
  let p₀ : P _⦋0⦌ := yonedaEquiv a
  have ha : a = const p₀ := by
    rw [← yonedaEquiv_symm_zero]; exact (yonedaEquiv.symm_apply_apply a).symm
  have hb : join.inl Δ[0] U ≫ b = const (q.app (op ⦋0⦌) p₀) := by
    rw [← sq.w, ha, const_comp]
  let m := coslice.map (𝟙 (Δ[0] : SSet.{u})) q (by rw [Category.id_comp, const_comp] :
    𝟙 Δ[0] ≫ const p₀ ≫ q = const (q.app (op ⦋0⦌) p₀))
  have hm : (monomorphisms SSet.{u}).rlp m := rlp_monomorphisms_coslice_map_of_leftFibration q p₀
  have : HasLiftingProperty (⊥ : U.Subcomplex).ι m :=
    hm _ (monomorphisms.infer_property (⊥ : U.Subcomplex).ι)
  let sq' : CommSq (Subcomplex.isInitialBot.to _) (⊥ : U.Subcomplex).ι m
      (coslice.homEquiv.symm ⟨b, hb⟩) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let τ : join Δ[0] U ⟶ P := (coslice.homEquiv sq'.lift).1
  refine ⟨⟨{ l := τ
             fac_left := by rw [(coslice.homEquiv sq'.lift).2, ha]
             fac_right := by
               have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq'.fac_right
               rw [coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
                 Equiv.apply_symm_apply] at h
               exact h }⟩⟩

/-- For every `k : ℕ`, the inclusion of the initial vertex `const 0 : Δ[0] ⟶ Δ[k]` is a left
anodyne extension. -/
theorem leftAnodyneExtensions_const_zero_stdSimplex (k : ℕ) :
    leftAnodyneExtensions
      (const (stdSimplex.obj₀Equiv.{u}.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[k]) := by
  cases k with
  | zero =>
    have h : (const (stdSimplex.obj₀Equiv.{u}.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
        𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h]; exact MorphismProperty.id_mem _ _
  | succ m =>
    have hcomp : join.inl (Δ[0] : SSet.{u}) Δ[m] ≫ (joinZeroIso m).hom =
        const (stdSimplex.obj₀Equiv.{u}.symm 0) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ Fin.ext ?_
      fin_cases t
      change (((join.inl Δ[0] Δ[m] ≫ (join.stdSimplexIso 0 m).hom) ≫
        (zeroAddIso m).hom).app (op ⦋0⦌) (yonedaEquiv (𝟙 Δ[0])) 0 : ℕ) = _
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, zeroAddIso_hom_app_apply,
        stdSimplex.hom_app_apply, join.yonedaEquiv_inl_comp_stdSimplexIso_hom, Fin.val_castLE]
      rfl
    rw [← hcomp]
    exact MorphismProperty.comp_mem _ _ _ (leftAnodyneExtensions_join_inl Δ[m])
      (MorphismProperty.of_isIso _ _)

private noncomputable def isTerminal_coslice_terminal (K : SSet.{u}) :
    IsTerminal (coslice (stdSimplex.isTerminalObj₀.from K)) :=
  IsTerminal.ofUniqueHom (fun _ ↦ coslice.homEquiv.symm
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun _ _ ↦ coslice.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Restriction of coslices along a monomorphism `j : L ⟶ K` in a quasicategory is a left
fibration. -/
theorem leftFibration_coslice_map {E K L : SSet.{u}} [Quasicategory E]
    (p : K ⟶ E) (j : L ⟶ K) [Mono j] :
    LeftFibration (coslice.map j (𝟙 E) (by rw [Category.comp_id]) :
      coslice p ⟶ coslice (j ≫ p)) := by
  let q : E ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from E
  have : InnerFibration q :=
    (quasicategory_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 ‹_›
  let r := coslice.restrictionMap j q p
  have : LeftFibration r := coslice.leftFibration_restrictionMap q p j
  have hT₁ : IsTerminal (coslice (p ≫ q)) := by
    rw [show p ≫ q = stdSimplex.isTerminalObj₀.from K from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact isTerminal_coslice_terminal K
  have hT₂ : IsTerminal (coslice (j ≫ p ≫ q)) := by
    rw [show j ≫ p ≫ q = stdSimplex.isTerminalObj₀.from L from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact isTerminal_coslice_terminal L
  let eT : coslice (p ≫ q) ≅ coslice (j ≫ p ≫ q) := IsTerminal.uniqueUpToIso hT₁ hT₂
  have : IsIso (coslice.map (p := p ≫ q) (q := j ≫ p ≫ q) j (𝟙 Δ[0]) (by simp)) := by
    rw [show coslice.map (p := p ≫ q) (q := j ≫ p ≫ q) j (𝟙 Δ[0]) (by simp) = eT.hom from
      hT₂.hom_ext _ _]
    infer_instance
  have : IsIso (Limits.pullback.fst
      (coslice.map (p := j ≫ p) (q := j ≫ p ≫ q) (𝟙 L) q (by simp))
      (coslice.map (p := p ≫ q) (q := j ≫ p ≫ q) j (𝟙 Δ[0]) (by simp))) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  have hfac : r ≫ Limits.pullback.fst _ _ =
      coslice.map j (𝟙 E) (by rw [Category.comp_id]) := by
    convert coslice.restrictionMap_fst j q p
  rw [← hfac]
  exact ⟨comp_mem _ _ _ (mem_leftFibrations r) (of_isIso _ _)⟩

/-- The projection `coslice.π p : coslice p ⟶ E` in a quasicategory is a left fibration. -/
theorem leftFibration_coslice_π {E K : SSet.{u}} [Quasicategory E] (p : K ⟶ E) :
    LeftFibration (coslice.π p) := by
  have hbot : ¬ ((⊥ : K.Subcomplex) : SSet.{u}).Nonempty := fun ⟨v⟩ ↦ v.2
  have : IsIso (coslice.π ((⊥ : K.Subcomplex).ι ≫ p)) := coslice.isIso_π _ hbot
  have hm : LeftFibration (coslice.map (⊥ : K.Subcomplex).ι (𝟙 E) (by rw [Category.comp_id]) :
      coslice p ⟶ coslice ((⊥ : K.Subcomplex).ι ≫ p)) :=
    leftFibration_coslice_map p (⊥ : K.Subcomplex).ι
  have hfac : coslice.π p =
      coslice.map (⊥ : K.Subcomplex).ι (𝟙 E) (by rw [Category.comp_id]) ≫
        coslice.π ((⊥ : K.Subcomplex).ι ≫ p) := by
    rw [coslice.map_π, Category.comp_id]
  rw [hfac]
  exact ⟨comp_mem _ _ _ (mem_leftFibrations _) (of_isIso _ _)⟩

/-- In a quasicategory `E`, for any cone `u : U ⋆ Δ[0] ⟶ E`, restriction along the cone-vertex
inclusion `join.inr U Δ[0] : Δ[0] ⟶ U ⋆ Δ[0]` is a trivial fibration
`E_{u/} ⟶ E_{u(∞)/}`. -/
theorem rlp_monomorphisms_coslice_map_inr {E U : SSet.{u}} [Quasicategory E]
    (u : join U (Δ[0] : SSet.{u}) ⟶ E) :
    (monomorphisms SSet.{u}).rlp
      (coslice.map (join.inr U (Δ[0] : SSet.{u})) (𝟙 E) (by rw [Category.comp_id]) :
        coslice u ⟶ coslice (join.inr U (Δ[0] : SSet.{u}) ≫ u)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let α : join (join U (Δ[0] : SSet.{u})) (∂Δ[m] : SSet.{u}) ⟶ E := (coslice.homEquiv a).1
  let β : join (Δ[0] : SSet.{u}) Δ[m] ⟶ E := (coslice.homEquiv b).1
  let q : Δ[m] ⟶ E := join.inr Δ[0] Δ[m] ≫ β
  have hsq : join.map (join.inr U Δ[0]) (𝟙 (∂Δ[m] : SSet.{u})) ≫ α =
      join.map (𝟙 Δ[0]) ∂Δ[m].ι ≫ β := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq.w
    rwa [coslice.homEquiv_comp_map_coe, Category.comp_id, coslice.homEquiv_comp_coe] at h
  have hα_inr : join.inr (join U Δ[0]) ∂Δ[m] ≫ α = ∂Δ[m].ι ≫ q := by
    calc join.inr (join U Δ[0]) ∂Δ[m] ≫ α
        = join.inr Δ[0] ∂Δ[m] ≫
            join.map (join.inr U Δ[0]) (𝟙 (∂Δ[m] : SSet.{u})) ≫ α := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = join.inr Δ[0] ∂Δ[m] ≫ join.map (𝟙 Δ[0]) ∂Δ[m].ι ≫ β := by rw [hsq]
      _ = ∂Δ[m].ι ≫ q := by rw [join.inr_map_assoc]
  let β_s : (Δ[0] : SSet.{u}) ⟶ slice q := slice.homEquiv.symm ⟨β, rfl⟩
  let α_s : join U (Δ[0] : SSet.{u}) ⟶ slice (∂Δ[m].ι ≫ q) :=
    slice.homEquiv.symm ⟨α, hα_inr⟩
  let r := slice.map ∂Δ[m].ι (𝟙 E)
    (by rw [Category.comp_id] : ∂Δ[m].ι ≫ q ≫ 𝟙 E = ∂Δ[m].ι ≫ q)
  have hcomm : join.inr U Δ[0] ≫ α_s = β_s ≫ r := slice.hom_ext (by
    rw [slice.homEquiv_comp_coe, slice.homEquiv_comp_map_coe, Category.comp_id,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hsq])
  have : HasLiftingProperty (join.inr U (Δ[0] : SSet.{u})) r :=
    (rightAnodyneExtensions_join_inr U).hasLiftingProperty r
  let sq' : CommSq β_s (join.inr U Δ[0]) r α_s := ⟨hcomm.symm⟩
  let τ : join (join U (Δ[0] : SSet.{u})) Δ[m] ⟶ E := (slice.homEquiv sq'.lift).1
  have hτ_right : join.map (𝟙 (join U Δ[0])) ∂Δ[m].ι ≫ τ = α := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq'.fac_right
    rwa [slice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] at h
  have hτ_left : join.map (join.inr U Δ[0]) (𝟙 Δ[m]) ≫ τ = β := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq'.fac_left
    rwa [slice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h
  have hτ_inl : join.inl (join U Δ[0]) Δ[m] ≫ τ = u := by
    calc join.inl (join U Δ[0]) Δ[m] ≫ τ
        = join.inl (join U Δ[0]) ∂Δ[m] ≫
            join.map (𝟙 (join U Δ[0])) ∂Δ[m].ι ≫ τ := by
          rw [join.inl_map_assoc, Category.id_comp]
      _ = u := by rw [hτ_right]; exact (coslice.homEquiv a).2
  refine ⟨⟨{ l := coslice.homEquiv.symm ⟨τ, hτ_inl⟩
             fac_left := coslice.hom_ext (by
               rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, hτ_right])
             fac_right := coslice.hom_ext (by
               rw [coslice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply,
                 hτ_left]) }⟩⟩

/-- In a quasicategory `E`, restriction
`slice (const t : Δ[k] ⟶ E) ⟶ slice (const t : Δ[0] ⟶ E)` along the initial vertex inclusion
`const 0 : Δ[0] ⟶ Δ[k]` is a trivial fibration. -/
theorem rlp_monomorphisms_slice_map_const_zero {E : SSet.{u}} [Quasicategory E]
    (t : E _⦋0⦌) (k : ℕ) :
    (monomorphisms SSet.{u}).rlp
      (slice.map (const (stdSimplex.obj₀Equiv.{u}.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[k]) (𝟙 E)
        (by rw [Category.comp_id, comp_const]) :
        slice (const t : Δ[k] ⟶ E) ⟶ slice (const t : Δ[0] ⟶ E)) := by
  let ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[k] := const (stdSimplex.obj₀Equiv.{u}.symm 0)
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let α : join (∂Δ[m] : SSet.{u}) Δ[k] ⟶ E := (slice.homEquiv a).1
  let β : join Δ[m] (Δ[0] : SSet.{u}) ⟶ E := (slice.homEquiv b).1
  let q : Δ[m] ⟶ E := join.inl Δ[m] Δ[0] ≫ β
  have hsq : join.map (𝟙 (∂Δ[m] : SSet.{u})) ι₀ ≫ α =
      join.map ∂Δ[m].ι (𝟙 Δ[0]) ≫ β := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq.w
    rwa [slice.homEquiv_comp_map_coe, Category.comp_id, slice.homEquiv_comp_coe] at h
  have hα_inl : join.inl ∂Δ[m] Δ[k] ≫ α = ∂Δ[m].ι ≫ q := by
    calc join.inl ∂Δ[m] Δ[k] ≫ α
        = join.inl ∂Δ[m] Δ[0] ≫ join.map (𝟙 (∂Δ[m] : SSet.{u})) ι₀ ≫ α := by
          rw [join.inl_map_assoc, Category.id_comp]
      _ = join.inl ∂Δ[m] Δ[0] ≫ join.map ∂Δ[m].ι (𝟙 Δ[0]) ≫ β := by rw [hsq]
      _ = ∂Δ[m].ι ≫ q := by rw [join.inl_map_assoc]
  let β_c : (Δ[0] : SSet.{u}) ⟶ coslice q := coslice.homEquiv.symm ⟨β, rfl⟩
  let α_c : Δ[k] ⟶ coslice (∂Δ[m].ι ≫ q) := coslice.homEquiv.symm ⟨α, hα_inl⟩
  let r := coslice.map ∂Δ[m].ι (𝟙 E)
    (by rw [Category.comp_id] : ∂Δ[m].ι ≫ q ≫ 𝟙 E = ∂Δ[m].ι ≫ q)
  have hcomm : ι₀ ≫ α_c = β_c ≫ r := coslice.hom_ext (by
    rw [coslice.homEquiv_comp_coe, coslice.homEquiv_comp_map_coe, Category.comp_id,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hsq])
  have : LeftFibration r := leftFibration_coslice_map q ∂Δ[m].ι
  have : HasLiftingProperty ι₀ r :=
    (leftAnodyneExtensions_const_zero_stdSimplex k).hasLiftingProperty r
  let sq' : CommSq β_c ι₀ r α_c := ⟨hcomm.symm⟩
  let τ : join Δ[m] Δ[k] ⟶ E := (coslice.homEquiv sq'.lift).1
  have hτ_right : join.map ∂Δ[m].ι (𝟙 Δ[k]) ≫ τ = α := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq'.fac_right
    rwa [coslice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] at h
  have hτ_left : join.map (𝟙 Δ[m]) ι₀ ≫ τ = β := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq'.fac_left
    rwa [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h
  have hτ_inr : join.inr Δ[m] Δ[k] ≫ τ = const t := by
    calc join.inr Δ[m] Δ[k] ≫ τ
        = join.inr ∂Δ[m] Δ[k] ≫ join.map ∂Δ[m].ι (𝟙 Δ[k]) ≫ τ := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = const t := by rw [hτ_right]; exact (slice.homEquiv a).2
  refine ⟨⟨{ l := slice.homEquiv.symm ⟨τ, hτ_inr⟩
             fac_left := slice.hom_ext (by
               rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hτ_right])
             fac_right := slice.hom_ext (by
               rw [slice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply,
                 hτ_left]) }⟩⟩

/-- In a quasicategory `E`, if `c` is a colimit cocone under `p : U ⟶ E` with associated cone
`u : U ⋆ Δ[0] ⟶ E`, then restriction along `join.inl U Δ[0] : U ⟶ U ⋆ Δ[0]` is a trivial
fibration `E_{u/} ⟶ E_{p/}`. -/
theorem rlp_monomorphisms_coslice_map_inl_of_isColimit {E U : SSet.{u}}
    {p : U ⟶ E} {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) :
    (monomorphisms SSet.{u}).rlp
      (coslice.map (join.inl U (Δ[0] : SSet.{u})) (𝟙 E)
        (by rw [Category.comp_id]; exact (coslice.objEquiv c).2) :
        coslice (coslice.objEquiv c).1 ⟶ coslice p) := by
  let u : join U (Δ[0] : SSet.{u}) ⟶ E := (coslice.objEquiv c).1
  have hu : join.inl U Δ[0] ≫ u = p := (coslice.objEquiv c).2
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let α : join (join U (Δ[0] : SSet.{u})) (∂Δ[m] : SSet.{u}) ⟶ E := (coslice.homEquiv a).1
  let β : join U Δ[m] ⟶ E := (coslice.homEquiv b).1
  have hsq : join.map (join.inl U Δ[0]) (𝟙 (∂Δ[m] : SSet.{u})) ≫ α =
      join.map (𝟙 U) ∂Δ[m].ι ≫ β := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq.w
    rwa [coslice.homEquiv_comp_map_coe, Category.comp_id, coslice.homEquiv_comp_coe] at h
  let α' : join U (join (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u})) ⟶ E :=
    (join.assocIso U Δ[0] ∂Δ[m]).inv ≫ α
  have hα'_inl : join.inl U (join Δ[0] ∂Δ[m]) ≫ α' = p := by
    dsimp [α']
    rw [← join.inl_inl_assocIso_hom_assoc, Iso.hom_inv_id_assoc, (coslice.homEquiv a).2, hu]
  let a_cos : join (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) ⟶ coslice p :=
    coslice.homEquiv.symm ⟨α', hα'_inl⟩
  have : IsIso (join.inr (∂Δ[0] : SSet.{u}) Δ[m]) := join.isIso_inr not_nonempty_boundary_zero
  have : IsIso (join.inr (∂Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u})) :=
    join.isIso_inr not_nonempty_boundary_zero
  let b_cos : join (∂Δ[0] : SSet.{u}) Δ[m] ⟶ coslice p :=
    inv (join.inr (∂Δ[0] : SSet.{u}) Δ[m]) ≫ b
  have hpo := Subcomplex.unionJoin.isPushout (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[m]
  have hglue : join.map (𝟙 (∂Δ[0] : SSet.{u})) ∂Δ[m].ι ≫ b_cos =
      join.map ∂Δ[0].ι (𝟙 (∂Δ[m] : SSet.{u})) ≫ a_cos := by
    rw [← cancel_epi (join.inr (∂Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}))]
    apply coslice.hom_ext
    have h1 : join.inr (∂Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) ≫
        join.map (𝟙 (∂Δ[0] : SSet.{u})) ∂Δ[m].ι ≫ b_cos = ∂Δ[m].ι ≫ b := by
      dsimp [b_cos]
      rw [join.inr_map_assoc, IsIso.hom_inv_id_assoc]
    have h2 : join.inr (∂Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) ≫
        join.map ∂Δ[0].ι (𝟙 (∂Δ[m] : SSet.{u})) ≫ a_cos =
        join.inr Δ[0] ∂Δ[m] ≫ a_cos := by
      rw [join.inr_map_assoc, Category.id_comp]
    rw [h1, h2, coslice.homEquiv_comp_coe, coslice.homEquiv_comp_coe, Equiv.apply_symm_apply]
    dsimp [α']
    rw [join.map_id_inr_assocIso_inv_assoc, hsq]
  let g_uj :
      (Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[m] : SSet.{u}) ⟶
        coslice p :=
    hpo.desc b_cos a_cos hglue
  let eBD : (∂Δ[m + 1] : SSet.{u}) ≅
      (Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[m] : SSet.{u}) :=
    (Subcomplex.isoOfPreimageEq (joinZeroIso m)
      (preimage_unionJoin_boundary_zero_boundary m)).symm
  let σ₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ coslice p := eBD.hom ≫ g_uj
  have hσ₀_0 : σ₀.app (op ⦋0⦌) (boundary.vertex m 0) = c := by
    let v₀ : (join (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u})) _⦋0⦌ :=
      (join.inl (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)
    have hpt : eBD.hom.app (op ⦋0⦌) (boundary.vertex m 0) =
        (Subcomplex.unionJoin.ι₂ (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[m]).app
          (op ⦋0⦌) v₀ := by
      apply Subtype.ext
      change ((eBD.hom ≫ (Subcomplex.unionJoin ∂Δ[0] ∂Δ[m]).ι).app (op ⦋0⦌)
          (boundary.vertex m 0)) =
        ((Subcomplex.unionJoin.ι₂ ∂Δ[0] ∂Δ[m] ≫
          (Subcomplex.unionJoin ∂Δ[0] ∂Δ[m]).ι).app (op ⦋0⦌) v₀)
      rw [Subcomplex.unionJoin.ι₂_ι]
      change ((Subcomplex.isoOfPreimageEq (joinZeroIso m)
          (preimage_unionJoin_boundary_zero_boundary m)).inv ≫
          (Subcomplex.unionJoin ∂Δ[0] ∂Δ[m]).ι).app (op ⦋0⦌) (boundary.vertex m 0) = _
      rw [Subcomplex.isoOfPreimageEq_inv_ι]
      apply (ConcreteCategory.bijective_of_isIso ((joinZeroIso m).hom.app (op ⦋0⦌))).1
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      dsimp [v₀]
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app, ← Category.assoc, join.inl_map, Category.id_comp]
      refine stdSimplex.ext _ _ fun t ↦ Fin.ext ?_
      fin_cases t
      have hL : ((∂Δ[m + 1].ι.app (op ⦋0⦌) (boundary.vertex.{u} m 0) 0 :
          Fin (m + 2)) : ℕ) = 0 := by
        change (((boundary.vertex.{u} m 0).val 0 : Fin (m + 2)) : ℕ) = 0
        rw [boundary.vertex_val]; rfl
      have hR : (((join.inl (Δ[0] : SSet.{u}) Δ[m] ≫ (joinZeroIso m).hom).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) 0 : Fin (m + 2)) : ℕ) = 0 := by
        dsimp only [joinZeroIso, Iso.trans_hom]
        rw [← Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply,
          zeroAddIso_hom_app_apply, stdSimplex.hom_app_apply,
          join.yonedaEquiv_inl_comp_stdSimplexIso_hom, Fin.val_castLE]
        rfl
      exact hL.trans hR.symm
    change g_uj.app (op ⦋0⦌) (eBD.hom.app (op ⦋0⦌) (boundary.vertex m 0)) = c
    rw [hpt, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      show Subcomplex.unionJoin.ι₂ (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[m] ≫ g_uj =
        a_cos from hpo.inr_desc b_cos a_cos hglue]
    apply coslice.objEquiv.injective
    apply Subtype.ext
    rw [coslice.objEquiv_app_coe, Equiv.apply_symm_apply]
    have hvy : yonedaEquiv.symm v₀ = join.inl (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      dsimp [v₀]
      change (join.inl (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) =
        (join.inl (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u})).app (op ⦋0⦌)
          (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
      congr 1
      exact stdSimplex.ext _ _ fun t ↦ Fin.ext (by omega)
    rw [hvy]
    dsimp [α']
    rw [join.map_id_inl_assocIso_inv_assoc, (coslice.homEquiv a).2]
  obtain ⟨σ, hσ⟩ := (isInitialVertex_iff c).1 ((coslice.isColimit_iff c).1 hc) σ₀ hσ₀_0
  let Φ : join (join U (Δ[0] : SSet.{u})) Δ[m] ≅ join U Δ[m + 1] :=
    join.assocIso U Δ[0] Δ[m] ≪≫ joinMapIso (Iso.refl U) (joinZeroIso m)
  let τ : join (join U (Δ[0] : SSet.{u})) Δ[m] ⟶ E := Φ.hom ≫ (coslice.homEquiv σ).1
  have hcomp_σ : eBD.inv ≫ ∂Δ[m + 1].ι ≫ σ = g_uj := by
    rw [← hσ]; dsimp [σ₀]; rw [Iso.inv_hom_id_assoc]
  have hτ_bd : join.map (𝟙 (join U Δ[0])) ∂Δ[m].ι ≫ τ = α := by
    have h1 : (join.map (𝟙 (Δ[0] : SSet.{u})) ∂Δ[m].ι ≫ (joinZeroIso m).hom) ≫ σ =
        a_cos := by
      have hcomm :
          Subcomplex.unionJoin.ι₂ (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[m] ≫
            eBD.inv ≫ ∂Δ[m + 1].ι =
          join.map (𝟙 (Δ[0] : SSet.{u})) ∂Δ[m].ι ≫ (joinZeroIso m).hom := by
        dsimp [eBD]
        rw [Subcomplex.isoOfPreimageEq_hom_ι, Subcomplex.unionJoin.ι₂_ι_assoc]
      calc (join.map (𝟙 Δ[0]) ∂Δ[m].ι ≫ (joinZeroIso m).hom) ≫ σ
          = (Subcomplex.unionJoin.ι₂ ∂Δ[0] ∂Δ[m] ≫
              eBD.inv ≫ ∂Δ[m + 1].ι) ≫ σ := by
            rw [hcomm]
        _ = Subcomplex.unionJoin.ι₂ ∂Δ[0] ∂Δ[m] ≫ g_uj := by
            rw [Category.assoc, Category.assoc, hcomp_σ]
        _ = a_cos := hpo.inr_desc b_cos a_cos hglue
    have h2 := congrArg (fun F ↦ (coslice.homEquiv F).1) h1
    rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h2
    dsimp [τ, Φ, joinMapIso]
    rw [← join.map_id (K := U) (L := (Δ[0] : SSet.{u})), Category.assoc,
      join.map_assocIso_hom_assoc, ← join.map_comp_assoc, Category.id_comp, h2]
    dsimp [α']
    rw [Iso.hom_inv_id_assoc]
  have hτ_inl : join.inl (join U Δ[0]) Δ[m] ≫ τ = u := by
    calc join.inl (join U Δ[0]) Δ[m] ≫ τ
        = join.inl (join U Δ[0]) ∂Δ[m] ≫
            join.map (𝟙 (join U Δ[0])) ∂Δ[m].ι ≫ τ := by
          rw [join.inl_map_assoc, Category.id_comp]
      _ = u := by rw [hτ_bd]; exact (coslice.homEquiv a).2
  have hτ_right : join.map (join.inl U Δ[0]) (𝟙 Δ[m]) ≫ τ = β := by
    have hcomm : join.inr (∂Δ[0] : SSet.{u}) Δ[m] ≫
        Subcomplex.unionJoin.ι₁ (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[m] ≫
        eBD.inv ≫ ∂Δ[m + 1].ι = join.inr Δ[0] Δ[m] ≫ (joinZeroIso m).hom := by
      dsimp [eBD]
      rw [Subcomplex.isoOfPreimageEq_hom_ι, Subcomplex.unionJoin.ι₁_ι_assoc,
        join.inr_map_assoc, Category.id_comp]
    have h1' : (join.inr Δ[0] Δ[m] ≫ (joinZeroIso m).hom) ≫ σ = b := by
      calc (join.inr Δ[0] Δ[m] ≫ (joinZeroIso m).hom) ≫ σ
          = join.inr (∂Δ[0] : SSet.{u}) Δ[m] ≫
              Subcomplex.unionJoin.ι₁ ∂Δ[0] ∂Δ[m] ≫
              eBD.inv ≫ ∂Δ[m + 1].ι ≫ σ := by
            rw [← hcomm, Category.assoc, Category.assoc, Category.assoc]
        _ = join.inr (∂Δ[0] : SSet.{u}) Δ[m] ≫ b_cos := by
            rw [hcomp_σ, hpo.inl_desc]
        _ = b := by dsimp [b_cos]; rw [IsIso.hom_inv_id_assoc]
    have h2 := congrArg (fun F ↦ (coslice.homEquiv F).1) h1'
    rw [coslice.homEquiv_comp_coe] at h2
    dsimp [τ, Φ, joinMapIso]
    rw [Category.assoc, join.map_inl_id_assocIso_hom_assoc, ← join.map_comp_assoc,
      Category.id_comp]
    exact h2
  refine ⟨⟨{ l := coslice.homEquiv.symm ⟨τ, hτ_inl⟩
             fac_left := coslice.hom_ext (by
               rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, hτ_bd])
             fac_right := coslice.hom_ext (by
               rw [coslice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply,
                 hτ_right]) }⟩⟩

/-- In a quasicategory `E`, if `x` is an initial vertex, then `coslice.π (const x)` is a trivial
fibration. -/
theorem rlp_monomorphisms_coslice_π_of_isInitialVertex {E : SSet.{u}}
    {x : E _⦋0⦌} (hx : E.IsInitialVertex x) :
    (monomorphisms SSet.{u}).rlp (coslice.π (const x : (Δ[0] : SSet.{u}) ⟶ E)) := by
  let pBot : ((⊥ : E.Subcomplex) : SSet.{u}) ⟶ E := Subcomplex.isInitialBot.to E
  have hbot : ¬ ((⊥ : E.Subcomplex) : SSet.{u}).Nonempty := fun ⟨v⟩ ↦ v.2
  have : IsIso (coslice.π pBot) := coslice.isIso_π pBot hbot
  let c : (coslice pBot) _⦋0⦌ := (inv (coslice.π pBot)).app (op ⦋0⦌) x
  have hc_π : (coslice.π pBot).app (op ⦋0⦌) c = x := by
    dsimp [c]; rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id]; rfl
  have hc : coslice.IsColimit pBot c := by
    rw [coslice.isColimit_iff_isInitialVertex_π pBot hbot, hc_π]; exact hx
  have htriv := rlp_monomorphisms_coslice_map_inl_of_isColimit hc
  have : IsIso (join.inr ((⊥ : E.Subcomplex) : SSet.{u}) (Δ[0] : SSet.{u})) :=
    join.isIso_inr hbot
  have hu : join.inr ((⊥ : E.Subcomplex) : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (coslice.objEquiv c).1 = const x := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_const, ← coslice.π_app, hc_π]
  let eCos : coslice (coslice.objEquiv c).1 ≅ coslice (const x : (Δ[0] : SSet.{u}) ⟶ E) :=
    { hom := coslice.map (join.inr _ Δ[0]) (𝟙 E) (by rw [Category.comp_id, hu])
      inv := coslice.map (inv (join.inr _ Δ[0])) (𝟙 E)
        (by rw [Category.comp_id, ← hu, IsIso.inv_hom_id_assoc])
      hom_inv_id := by
        rw [coslice.map_comp]
        exact coslice_map_eq_id (IsIso.inv_hom_id _) (Category.id_comp _) _
      inv_hom_id := by
        rw [coslice.map_comp]
        exact coslice_map_eq_id (IsIso.hom_inv_id _) (Category.id_comp _) _ }
  have hsq : eCos.hom ≫ coslice.π (const x : (Δ[0] : SSet.{u}) ⟶ E) =
      coslice.map (join.inl _ Δ[0]) (𝟙 E)
          (by rw [Category.comp_id]; exact (coslice.objEquiv c).2) ≫
        coslice.π pBot := by
    rw [coslice.map_π, coslice.map_π]
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (CategoryTheory.Arrow.isoMk eCos (asIso (coslice.π pBot)) hsq)).1 htriv

private lemma rlp_monomorphisms_fiberMap {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    (f : X ⟶ Y) (hf : f ≫ q = p) (b : B _⦋0⦌) (h : (monomorphisms SSet.{u}).rlp f) :
    (monomorphisms SSet.{u}).rlp
      (Subcomplex.lift ((fiber p b).ι ≫ f) (by rw [range_le_fiber_iff, Category.assoc, hf,
        fiber_ι_comp]) : (fiber p b : SSet.{u}) ⟶ (fiber q b : SSet.{u})) := by
  intro A B' i hi
  have : HasLiftingProperty i f := h i hi
  refine ⟨fun {a c} sq ↦ ?_⟩
  have hfl : Subcomplex.lift ((fiber p b).ι ≫ f)
      (by rw [range_le_fiber_iff, Category.assoc, hf, fiber_ι_comp]) ≫ (fiber q b).ι =
      (fiber p b).ι ≫ f :=
    Subcomplex.lift_ι _ _
  let sq' : CommSq (a ≫ (fiber p b).ι) i f (c ≫ (fiber q b).ι) :=
    ⟨by rw [Category.assoc, ← hfl, ← Category.assoc a, sq.w, Category.assoc]⟩
  have hmem : Subcomplex.range sq'.lift ≤ fiber p b := by
    have hcomp : sq'.lift ≫ p = sq'.lift ≫ f ≫ q := by rw [hf]
    rw [range_le_fiber_iff, hcomp, ← Category.assoc, sq'.fac_right, Category.assoc, fiber_ι_comp,
      comp_const]
  refine ⟨⟨{ l := Subcomplex.lift sq'.lift hmem
             fac_left := by
               rw [← cancel_mono (fiber p b).ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
             fac_right := by
               rw [← cancel_mono (fiber q b).ι, Category.assoc, Subcomplex.lift_ι,
                 Subcomplex.lift_ι_assoc, sq'.fac_right] }⟩⟩

private noncomputable def fiberPullbackSndIso {X Y B : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B)
    (y : Y _⦋0⦌) :
    (fiber (Limits.pullback.snd p q) y : SSet.{u}) ≅
      (fiber p (q.app (op ⦋0⦌) y) : SSet.{u}) where
  hom := Subcomplex.lift ((fiber (Limits.pullback.snd p q) y).ι ≫ Limits.pullback.fst p q) (by
    rw [range_le_fiber_iff, Category.assoc, Limits.pullback.condition, ← Category.assoc,
      fiber_ι_comp, const_comp])
  inv := Subcomplex.lift
    (Limits.pullback.lift (fiber p (q.app (op ⦋0⦌) y)).ι (const y)
      (by rw [const_comp, fiber_ι_comp]))
    (by rw [range_le_fiber_iff, Limits.pullback.lift_snd])
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Subcomplex.lift_ι]
    · rw [Category.assoc, Limits.pullback.lift_snd, comp_const, fiber_ι_comp]
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.id_comp, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Limits.pullback.lift_fst]

private lemma rightFibration_slice_map_const {E K L : SSet.{u}} [Quasicategory E]
    (t : E _⦋0⦌) (j : L ⟶ K) [Mono j] :
    RightFibration (slice.map j (𝟙 E) (by rw [Category.comp_id, comp_const]) :
      slice (const t : K ⟶ E) ⟶ slice (const t : L ⟶ E)) := by
  let e : slice (j ≫ (const t : K ⟶ E)) ≅ slice (const t : L ⟶ E) :=
    { hom := slice.map (𝟙 L) (𝟙 E) (by rw [Category.id_comp, Category.comp_id, comp_const])
      inv := slice.map (𝟙 L) (𝟙 E) (by rw [Category.id_comp, Category.comp_id, comp_const])
      hom_inv_id := by
        rw [slice.map_comp]
        exact slice_map_eq_id (Category.id_comp _) (Category.id_comp _) _
      inv_hom_id := by
        rw [slice.map_comp]
        exact slice_map_eq_id (Category.id_comp _) (Category.id_comp _) _ }
  have hfac : (slice.map j (𝟙 E) (by rw [Category.comp_id]) :
      slice (const t : K ⟶ E) ⟶ slice (j ≫ (const t : K ⟶ E))) ≫ e.hom =
      slice.map j (𝟙 E) (by rw [Category.comp_id, comp_const]) := by
    apply slice.hom_ext
    rw [← Category.id_comp (_ ≫ _), ← Category.assoc, slice.homEquiv_comp_map_coe,
      slice.homEquiv_comp_map_coe, ← Category.id_comp (slice.map j _ _),
      slice.homEquiv_comp_map_coe]
    simp [join.map_id]
  rw [← hfac]
  exact ⟨comp_mem _ _ _ (mem_rightFibrations _) (of_isIso _ _)⟩

private noncomputable def fiberSliceResIsoFiberRMap {E : SSet.{u}} (x t : E _⦋0⦌) (n : ℕ)
    (v : (slice (const t : (∂Δ[n] : SSet.{u}) ⟶ E)) _⦋0⦌)
    (hv : (slice.π (const t : (∂Δ[n] : SSet.{u}) ⟶ E)).app (op ⦋0⦌) v = x) :
    (fiber (slice.map ∂Δ[n].ι (𝟙 E) (by rw [Category.comp_id, comp_const]) :
        slice (const t : Δ[n] ⟶ E) ⟶ slice (const t : (∂Δ[n] : SSet.{u}) ⟶ E)) v :
        SSet.{u}) ≅
      (fiber (RMap x t ∂Δ[n].ι) ⟨v, (mem_fiber_zero_iff _ _ _).2 hv⟩ : SSet.{u}) := by
  let res := slice.map ∂Δ[n].ι (𝟙 E) (by rw [Category.comp_id, comp_const] :
    ∂Δ[n].ι ≫ (const t : Δ[n] ⟶ E) ≫ 𝟙 E = const t)
  let v₀ : (RSpace x t (∂Δ[n] : SSet.{u})) _⦋0⦌ :=
    ⟨v, (mem_fiber_zero_iff _ _ _).2 hv⟩
  have hconst_v : ∀ {Z : SSet.{u}}, (const v₀ : Z ⟶ RSpace x t (∂Δ[n] : SSet.{u})) ≫
      (fiber (slice.π (const t : (∂Δ[n] : SSet.{u}) ⟶ E)) x).ι = const v := by
    intro Z; rw [const_comp]; rfl
  let f₁ : (fiber res v : SSet.{u}) ⟶ RSpace x t Δ[n] :=
    Subcomplex.lift (fiber res v).ι (by
      rw [range_le_fiber_iff, ← Category.comp_id (slice.π (const t : Δ[n] ⟶ E)),
        ← slice.map_π ∂Δ[n].ι (𝟙 E) (by rw [Category.comp_id, comp_const]),
        ← Category.assoc, fiber_ι_comp, const_comp, hv])
  have hf₁_ι : f₁ ≫ (fiber (slice.π (const t : Δ[n] ⟶ E)) x).ι = (fiber res v).ι :=
    Subcomplex.lift_ι _ _
  let homM : (fiber res v : SSet.{u}) ⟶ (fiber (RMap x t ∂Δ[n].ι) v₀ : SSet.{u}) :=
    Subcomplex.lift f₁ (by
      rw [range_le_fiber_iff,
        ← cancel_mono (fiber (slice.π (const t : (∂Δ[n] : SSet.{u}) ⟶ E)) x).ι,
        Category.assoc, RMap_ι, ← Category.assoc, hf₁_ι, fiber_ι_comp]
      exact hconst_v.symm)
  let invM : (fiber (RMap x t ∂Δ[n].ι) v₀ : SSet.{u}) ⟶ (fiber res v : SSet.{u}) :=
    Subcomplex.lift
      ((fiber (RMap x t ∂Δ[n].ι) v₀).ι ≫
        (fiber (slice.π (const t : Δ[n] ⟶ E)) x).ι) (by
        rw [range_le_fiber_iff, Category.assoc, ← RMap_ι, ← Category.assoc, fiber_ι_comp,
          hconst_v])
  have hhom_ι : homM ≫ (fiber (RMap x t ∂Δ[n].ι) v₀).ι = f₁ := Subcomplex.lift_ι _ _
  have hinv_ι : invM ≫ (fiber res v).ι =
      (fiber (RMap x t ∂Δ[n].ι) v₀).ι ≫ (fiber (slice.π (const t : Δ[n] ⟶ E)) x).ι :=
    Subcomplex.lift_ι _ _
  exact
    { hom := homM
      inv := invM
      hom_inv_id := by
        rw [← cancel_mono (fiber res v).ι, Category.id_comp, Category.assoc, hinv_ι,
          reassoc_of% hhom_ι, hf₁_ι]
      inv_hom_id := by
        rw [← cancel_mono (fiber (RMap x t ∂Δ[n].ι) v₀).ι,
          ← cancel_mono (fiber (slice.π (const t : Δ[n] ⟶ E)) x).ι, Category.id_comp,
          Category.assoc, Category.assoc, reassoc_of% hhom_ι, hf₁_ι, hinv_ι] }

/-- **Mapping spaces out of a colimit**: if `c` is a colimit cocone under a diagram `p : U ⟶ E` in
a quasicategory `E` and `E.leftMappingSpace (p u) t` is weakly contractible for every vertex `u` of
`U`, then `E.leftMappingSpace (coslice.π p c) t` is weakly contractible. -/
theorem isWeaklyContractible_leftMappingSpace_of_isColimit {E U : SSet.{u}} [Quasicategory E]
    {p : U ⟶ E} {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) (t : E _⦋0⦌)
    (hpt : ∀ u : U _⦋0⦌, IsWeaklyContractible (E.leftMappingSpace (p.app (op ⦋0⦌) u) t)) :
    IsWeaklyContractible (E.leftMappingSpace ((coslice.π p).app (op ⦋0⦌) c) t) := by
  let x' : E _⦋0⦌ := (coslice.π p).app (op ⦋0⦌) c
  let u : join U (Δ[0] : SSet.{u}) ⟶ E := (coslice.objEquiv c).1
  have hu_inl : join.inl U Δ[0] ≫ u = p := (coslice.objEquiv c).2
  have hu_inr : join.inr U Δ[0] ≫ u = const x' := by
    apply yonedaEquiv.injective; rw [yonedaEquiv_const, ← coslice.π_app]
  let r_inr := coslice.map (join.inr U Δ[0]) (𝟙 E) (by rw [Category.comp_id, hu_inr])
  let r_inl := coslice.map (join.inl U Δ[0]) (𝟙 E) (by rw [Category.comp_id, hu_inl])
  have hr_inr : (monomorphisms SSet.{u}).rlp r_inr := by
    have h := rlp_monomorphisms_coslice_map_inr u
    let e : coslice (join.inr U Δ[0] ≫ u) ≅ coslice (const x' : (Δ[0] : SSet.{u}) ⟶ E) :=
      { hom := coslice.map (𝟙 Δ[0]) (𝟙 E)
          (by rw [Category.id_comp, Category.comp_id, hu_inr])
        inv := coslice.map (𝟙 Δ[0]) (𝟙 E)
          (by rw [Category.id_comp, Category.comp_id, hu_inr])
        hom_inv_id := by
          rw [coslice.map_comp]
          exact coslice_map_eq_id (Category.id_comp _) (Category.id_comp _) _
        inv_hom_id := by
          rw [coslice.map_comp]
          exact coslice_map_eq_id (Category.id_comp _) (Category.id_comp _) _ }
    let r_inr' : coslice u ⟶ coslice (join.inr U Δ[0] ≫ u) :=
      coslice.map (join.inr U Δ[0]) (𝟙 E) (by rw [Category.comp_id])
    have hsq : r_inr' ≫ e.hom = r_inr := by
      apply coslice.hom_ext
      rw [← Category.id_comp (_ ≫ _), ← Category.assoc, coslice.homEquiv_comp_map_coe,
        coslice.homEquiv_comp_map_coe, ← Category.id_comp r_inr,
        coslice.homEquiv_comp_map_coe]
      simp [join.map_id]
    exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (CategoryTheory.Arrow.isoMk
        (f := CategoryTheory.Arrow.mk r_inr')
        (g := CategoryTheory.Arrow.mk r_inr)
        (Iso.refl _) e (by simp [hsq]))).1 h
  have hr_inl : (monomorphisms SSet.{u}).rlp r_inl :=
    rlp_monomorphisms_coslice_map_inl_of_isColimit hc
  have hfib_p : (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (fiber (coslice.π p) t : SSet.{u})) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    let α : join U (∂Δ[n] : SSet.{u}) ⟶ E :=
      (coslice.homEquiv (a ≫ (fiber (coslice.π p) t).ι)).1
    have hα_inl : join.inl U ∂Δ[n] ≫ α = p := (coslice.homEquiv _).2
    have hα_inr : join.inr U ∂Δ[n] ≫ α = const t := by
      rw [← coslice.comp_π, Category.assoc, fiber_ι_comp, comp_const]
    let f' : U ⟶ slice (const t : (∂Δ[n] : SSet.{u}) ⟶ E) :=
      slice.homEquiv.symm ⟨α, hα_inr⟩
    have hf'_π : f' ≫ slice.π (const t : (∂Δ[n] : SSet.{u}) ⟶ E) = p := by
      rw [slice.comp_π, Equiv.apply_symm_apply, hα_inl]
    let res := slice.map ∂Δ[n].ι (𝟙 E) (by rw [Category.comp_id, comp_const] :
      ∂Δ[n].ι ≫ (const t : Δ[n] ⟶ E) ≫ 𝟙 E = const t)
    have : RightFibration res := rightFibration_slice_map_const t ∂Δ[n].ι
    let q := Limits.pullback.snd res f'
    have : RightFibration q :=
      ⟨rightFibrations.of_isPullback (IsPullback.of_hasPullback res f')
        (mem_rightFibrations res)⟩
    have hq_triv : (monomorphisms SSet.{u}).rlp q := by
      refine rlp_monomorphisms_of_rightFibration q fun v ↦ ?_
      have hv_π : (slice.π (const t : (∂Δ[n] : SSet.{u}) ⟶ E)).app (op ⦋0⦌)
          (f'.app (op ⦋0⦌) v) = p.app (op ⦋0⦌) v := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hf'_π]
      let e₁ := fiberPullbackSndIso res f' v
      let e₂ := fiberSliceResIsoFiberRMap (p.app (op ⦋0⦌) v) t n (f'.app (op ⦋0⦌) v) hv_π
      have hrmap := rlp_monomorphisms_RMap_boundary_of_isWeaklyContractible (hpt v) n
      let v₀ : (RSpace (p.app (op ⦋0⦌) v) t (∂Δ[n] : SSet.{u})) _⦋0⦌ :=
        ⟨f'.app (op ⦋0⦌) v, (mem_fiber_zero_iff _ _ _).2 hv_π⟩
      have hfib_triv : (monomorphisms SSet.{u}).rlp
          (stdSimplex.isTerminalObj₀.from
            (fiber (RMap (p.app (op ⦋0⦌) v) t ∂Δ[n].ι) v₀ : SSet.{u})) := by
        intro A B' i hi
        have : HasLiftingProperty i (RMap (p.app (op ⦋0⦌) v) t ∂Δ[n].ι) := hrmap i hi
        refine ⟨fun {f₁ f₂} sq₁ ↦ ?_⟩
        let sq₂ : CommSq (f₁ ≫ (fiber (RMap (p.app (op ⦋0⦌) v) t ∂Δ[n].ι) v₀).ι) i
            (RMap (p.app (op ⦋0⦌) v) t ∂Δ[n].ι) (const v₀) :=
          ⟨by rw [Category.assoc, fiber_ι_comp, comp_const, comp_const]⟩
        have hmem : Subcomplex.range sq₂.lift ≤
            fiber (RMap (p.app (op ⦋0⦌) v) t ∂Δ[n].ι) v₀ := by
          rw [range_le_fiber_iff, sq₂.fac_right]
        refine ⟨⟨{ l := Subcomplex.lift sq₂.lift hmem
                   fac_left := by
                     rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι,
                       sq₂.fac_left]
                   fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
      have : RightFibration (RMap (p.app (op ⦋0⦌) v) t ∂Δ[n].ι) := by
        rw [rightFibration_iff_hasLiftingProperty]
        intro k i _
        exact hrmap Λ[k, i].ι (MorphismProperty.monomorphisms.infer_property _)
      have : KanComplex (fiber (RMap (p.app (op ⦋0⦌) v) t ∂Δ[n].ι) v₀ : SSet.{u}) :=
        fiber.kanComplex_of_rightFibration (RMap (p.app (op ⦋0⦌) v) t ∂Δ[n].ι) v₀
      have : IsWeaklyContractible
          (fiber (RMap (p.app (op ⦋0⦌) v) t ∂Δ[n].ι) v₀ : SSet.{u}) :=
        isWeaklyContractible_of_weakEquivalence_terminal
          (modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms hfib_triv)
      exact IsWeaklyContractible.of_iso (e₁ ≪≫ e₂).symm
    have : IsSplitEpi q := isSplitEpi_of_rlp_monomorphisms hq_triv
    let g : U ⟶ slice (const t : Δ[n] ⟶ E) := section_ q ≫ Limits.pullback.fst res f'
    have hg : g ≫ res = f' := by
      dsimp [g]; rw [Category.assoc, Limits.pullback.condition, IsSplitEpi.id_assoc]
    let τ : join U Δ[n] ⟶ E := (slice.homEquiv g).1
    have hτ_bd : join.map (𝟙 U) ∂Δ[n].ι ≫ τ = α := by
      have h := congrArg (fun F ↦ (slice.homEquiv F).1) hg
      rwa [slice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] at h
    have hτ_inl : join.inl U Δ[n] ≫ τ = p := by
      calc join.inl U Δ[n] ≫ τ
          = join.inl U ∂Δ[n] ≫ join.map (𝟙 U) ∂Δ[n].ι ≫ τ := by
            rw [join.inl_map_assoc, Category.id_comp]
        _ = p := by rw [hτ_bd, hα_inl]
    let l' : Δ[n] ⟶ coslice p := coslice.homEquiv.symm ⟨τ, hτ_inl⟩
    have hl'_mem : Subcomplex.range l' ≤ fiber (coslice.π p) t := by
      rw [range_le_fiber_iff, coslice.comp_π, Equiv.apply_symm_apply]
      exact (slice.homEquiv g).2
    refine ⟨⟨{ l := Subcomplex.lift l' hl'_mem
               fac_left := by
                 rw [← cancel_mono (fiber (coslice.π p) t).ι,
                   Category.assoc, Subcomplex.lift_ι]
                 apply coslice.hom_ext
                 rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, hτ_bd]
               fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
  let f_inr : (fiber (coslice.π u) t : SSet.{u}) ⟶
      (fiber (coslice.π (const x')) t : SSet.{u}) :=
    Subcomplex.lift ((fiber (coslice.π u) t).ι ≫ r_inr) (by
      rw [range_le_fiber_iff, Category.assoc, coslice.map_π, Category.comp_id, fiber_ι_comp])
  let f_inl : (fiber (coslice.π u) t : SSet.{u}) ⟶ (fiber (coslice.π p) t : SSet.{u}) :=
    Subcomplex.lift ((fiber (coslice.π u) t).ι ≫ r_inl) (by
      rw [range_le_fiber_iff, Category.assoc, coslice.map_π, Category.comp_id, fiber_ι_comp])
  have hf_inr_triv : (monomorphisms SSet.{u}).rlp f_inr :=
    rlp_monomorphisms_fiberMap r_inr (by rw [coslice.map_π, Category.comp_id]) t hr_inr
  have hf_inl_triv : (monomorphisms SSet.{u}).rlp f_inl :=
    rlp_monomorphisms_fiberMap r_inl (by rw [coslice.map_π, Category.comp_id]) t hr_inl
  have hfib_u_triv : (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (fiber (coslice.π u) t : SSet.{u})) := by
    rw [show stdSimplex.isTerminalObj₀.from (fiber (coslice.π u) t : SSet.{u}) =
      f_inl ≫ stdSimplex.isTerminalObj₀.from (fiber (coslice.π p) t : SSet.{u}) from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hf_inl_triv hfib_p
  have hwe_u : WeakEquivalence
      (stdSimplex.isTerminalObj₀.from (fiber (coslice.π u) t : SSet.{u})) :=
    modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms hfib_u_triv
  have hwe_inr : WeakEquivalence f_inr :=
    modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms hf_inr_triv
  have hwe_x' : WeakEquivalence
      (stdSimplex.isTerminalObj₀.from
        (fiber (coslice.π (const x' : Δ[0] ⟶ E)) t : SSet.{u})) := by
    have hcomp : WeakEquivalence (f_inr ≫
        stdSimplex.isTerminalObj₀.from
          (fiber (coslice.π (const x' : Δ[0] ⟶ E)) t : SSet.{u})) := by
      rw [show f_inr ≫
            stdSimplex.isTerminalObj₀.from
              (fiber (coslice.π (const x' : Δ[0] ⟶ E)) t : SSet.{u}) =
          stdSimplex.isTerminalObj₀.from (fiber (coslice.π u) t : SSet.{u}) from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact hwe_u
    exact (weakEquivalence_iff _).2
      ((weakEquivalences SSet.{u}).of_precomp (W' := weakEquivalences SSet.{u}) f_inr _
        ((weakEquivalence_iff _).1 hwe_inr) ((weakEquivalence_iff _).1 hcomp))
  have hwe_lm : WeakEquivalence
      (stdSimplex.isTerminalObj₀.from (E.leftMappingSpace x' t : SSet.{u})) := by
    rw [show stdSimplex.isTerminalObj₀.from (E.leftMappingSpace x' t : SSet.{u}) =
      (leftMappingSpace.fiberCosliceIso x' t).hom ≫
        stdSimplex.isTerminalObj₀.from
          (fiber (coslice.π (const x' : Δ[0] ⟶ E)) t : SSet.{u}) from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u}).comp_mem _ _
      (of_isIso _ _) ((weakEquivalence_iff _).1 hwe_x'))
  exact isWeaklyContractible_of_weakEquivalence_terminal hwe_lm

private def hornOpObjEquiv (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ) :
    (opFunctor.obj (Λ[n, i] : SSet.{u})).obj d ≃ (Λ[n, i.rev] : SSet.{u}).obj d :=
  opObjEquiv.trans (Equiv.subtypeEquiv
    (opObjEquiv.symm.trans ((stdSimplex.opIso ⦋n⦌).app d).toEquiv) (fun x ↦ by
      have h := Set.ext_iff.mp (congrArg (fun A ↦ A.obj d) (op_horn.{u} i))
        ((stdSimplex.opIso ⦋n⦌).hom.app d (opObjEquiv.symm x))
      simpa only [Subcomplex.preimage_obj, Set.mem_preimage, Subcomplex.mem_op_obj_iff,
        Iso.hom_inv_id_app_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
        Iso.toEquiv_fun, Iso.app_hom] using h))

private def hornOpIso (n : ℕ) (i : Fin (n + 1)) :
    opFunctor.obj (Λ[n, i] : SSet.{u}) ≅ (Λ[n, i.rev] : SSet.{u}) :=
  NatIso.ofComponents (fun d ↦ (hornOpObjEquiv n i d).toIso) (by
    intro d e f
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply (stdSimplex.opIso ⦋n⦌).hom f
      (opObjEquiv.symm (opObjEquiv x).1))

private lemma hornOpIso_inv_opFunctor_map_ι (n : ℕ) (i : Fin (n + 1)) :
    (hornOpIso.{u} n i).inv ≫ opFunctor.map Λ[n, i].ι =
      Λ[n, i.rev].ι ≫ (stdSimplex.opIso ⦋n⦌).inv :=
  rfl

private lemma opOpIso_hom_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    opFunctor.map (opFunctor.map f) ≫ opFunctorCompOpFunctorIso.hom.app B =
      opFunctorCompOpFunctorIso.hom.app A ≫ f :=
  opFunctorCompOpFunctorIso.hom.naturality f

private lemma opOpIso_cancel {A B : SSet.{u}} (f : A ⟶ B) :
    opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map (opFunctor.map f) ≫
      opFunctorCompOpFunctorIso.hom.app B = f := by
  rw [opOpIso_hom_naturality, Iso.inv_hom_id_app_assoc]

private lemma rightFibration_opFunctor_map_of_leftFibration {X Y : SSet.{u}} (q : X ⟶ Y)
    [LeftFibration q] : RightFibration (opFunctor.map q) := by
  rw [rightFibration_iff_hasLiftingProperty]
  intro n i hi
  have hrev : i.rev < Fin.last n := by
    rw [Fin.lt_def, Fin.val_rev, Fin.val_last]
    have := Fin.lt_def.1 hi
    simp only [Fin.val_zero] at this
    omega
  have : HasLiftingProperty Λ[n, i.rev].ι q :=
    (leftFibration_iff_hasLiftingProperty q).1 ‹_› i.rev hrev
  refine ⟨fun {a b} sq ↦ ?_⟩
  let sq' : CommSq ((hornOpIso n i).inv ≫ opFunctor.map a ≫
        opFunctorCompOpFunctorIso.hom.app X)
      Λ[n, i.rev].ι q
      ((stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map b ≫
        opFunctorCompOpFunctorIso.hom.app Y) :=
    ⟨by
      rw [Category.assoc, Category.assoc, ← opOpIso_hom_naturality q,
        ← Functor.map_comp_assoc, sq.w, Functor.map_comp_assoc,
        ← Category.assoc (hornOpIso n i).inv, hornOpIso_inv_opFunctor_map_ι,
        Category.assoc]⟩
  let l : Δ[n] ⟶ X.op := (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map sq'.lift
  refine ⟨⟨{ l := l
             fac_left := by
               apply opFunctor.map_injective
               rw [Functor.map_comp, ← cancel_epi (hornOpIso n i).inv,
                 ← cancel_mono (opFunctorCompOpFunctorIso.hom.app X), Category.assoc,
                 Category.assoc, ← Category.assoc (hornOpIso n i).inv,
                 hornOpIso_inv_opFunctor_map_ι, Category.assoc]
               dsimp [l]
               rw [Functor.map_comp, Category.assoc,
                 stdSimplex.opIso_inv_comp_opFunctor_map_opIso_inv_assoc]
               erw [opOpIso_hom_naturality sq'.lift]
               rw [Iso.inv_hom_id_app_assoc, Category.assoc]
               exact sq'.fac_left
             fac_right := by
               apply opFunctor.map_injective
               rw [Functor.map_comp, ← cancel_epi (stdSimplex.opIso ⦋n⦌).inv,
                 ← cancel_mono (opFunctorCompOpFunctorIso.hom.app Y)]
               dsimp [l]
               rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
                 stdSimplex.opIso_inv_comp_opFunctor_map_opIso_inv_assoc,
                 opOpIso_hom_naturality q,
                 ← Category.assoc (opFunctor.map (opFunctor.map sq'.lift))]
               erw [opOpIso_hom_naturality sq'.lift]
               rw [Category.assoc, Iso.inv_hom_id_app_assoc]
               exact sq'.fac_right }⟩⟩

private lemma isEquivalence_opEquiv_iff {X : SSet.{u}} {x₀ x₁ : X _⦋0⦌}
    (e : X.Edge x₀ x₁) :
    (Edge.opEquiv e).IsEquivalence ↔ e.IsEquivalence := by
  constructor
  · intro he
    let I := he.invStruct
    exact ({ inv := Edge.opEquiv.symm I.inv
             homInvId := Edge.CompStruct.opEquiv.symm (by simpa using I.invHomId)
             invHomId := Edge.CompStruct.opEquiv.symm (by simpa using I.homInvId) } :
      e.InvStruct).isEquivalence
  · intro he
    let I := he.invStruct
    exact ({ inv := Edge.opEquiv I.inv
             homInvId := by simpa using Edge.CompStruct.opEquiv I.invHomId
             invHomId := by simpa using Edge.CompStruct.opEquiv I.homInvId } :
      (Edge.opEquiv e).InvStruct).isEquivalence

/-- Left fibrations from a quasicategory reflect equivalences. -/
theorem isEquivalence_map_iff_of_leftFibration {X Y : SSet.{u}} [Quasicategory X] (q : X ⟶ Y)
    [LeftFibration q] {x₀ x₁ : X _⦋0⦌} (e : X.Edge x₀ x₁) :
    (e.map q).IsEquivalence ↔ e.IsEquivalence := by
  have : Quasicategory X.op := (quasicategory_op_iff X).2 ‹_›
  have : RightFibration (opFunctor.map q) := rightFibration_opFunctor_map_of_leftFibration q
  have h_eq : (Edge.opEquiv (e.map q)).IsEquivalence ↔
      ((Edge.opEquiv e).map (opFunctor.map q)).IsEquivalence :=
    Edge.isEquivalence_iff_of_edge_eq (by simp [Edge.opEquiv_edge, Edge.map_edge]; rfl)
  rw [← isEquivalence_opEquiv_iff e, ← isEquivalence_opEquiv_iff (e.map q), h_eq]
  exact Edge.isEquivalence_map_iff_of_rightFibration (opFunctor.map q) (Edge.opEquiv e)

/-- A right fibration `q : E ⟶ C` between quasicategories that preserves colimits of a diagram
`p : K ⟶ E` reflects colimits of `p`, provided `p` admits a colimit in `E`. -/
theorem isColimit_of_rightFibration_preserves {E C K : SSet.{u}} [Quasicategory E]
    (q : E ⟶ C) [RightFibration q] (p : K ⟶ E) (c : (coslice p) _⦋0⦌)
    (hc_exists : ∃ c' : (coslice p) _⦋0⦌, coslice.IsColimit p c')
    (hpres : ∀ c' : (coslice p) _⦋0⦌, coslice.IsColimit p c' →
      coslice.IsColimit (p ≫ q)
        ((coslice.map (𝟙 K) q (Category.id_comp _)).app (op ⦋0⦌) c'))
    (hcq : coslice.IsColimit (p ≫ q)
      ((coslice.map (𝟙 K) q (Category.id_comp _)).app (op ⦋0⦌) c)) :
    coslice.IsColimit p c := by
  obtain ⟨c', hc'⟩ := hc_exists
  obtain ⟨e⟩ := hc'.nonempty_edge c
  let m := coslice.map (𝟙 K) q (Category.id_comp _ : 𝟙 K ≫ p ≫ q = p ≫ q)
  have he_m : (e.map m).IsEquivalence :=
    coslice.IsColimit.isEquivalence (hpres c' hc') hcq (e.map m)
  have he_πq : ((e.map (coslice.π p)).map q).IsEquivalence := by
    rw [Edge.isEquivalence_iff_of_edge_eq (e' := (e.map m).map (coslice.π (p ≫ q))) (by
      simp only [Edge.map_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, m,
        coslice.map_π])]
    exact he_m.map (coslice.π (p ≫ q))
  have he_π : (e.map (coslice.π p)).IsEquivalence :=
    (Edge.isEquivalence_map_iff_of_rightFibration q _).1 he_πq
  have : LeftFibration (coslice.π p) := leftFibration_coslice_π p
  have he : e.IsEquivalence := (isEquivalence_map_iff_of_leftFibration (coslice.π p) e).1 he_π
  have heq_v : AreEquivalentVertices (coslice p) c' c :=
    (areEquivalentVertices_iff (coslice p) c' c).2 ⟨e, he⟩
  have htriv : (monomorphisms SSet.{u}).rlp
      (coslice.π (const c' : (Δ[0] : SSet.{u}) ⟶ coslice p)) :=
    rlp_monomorphisms_coslice_π_of_isInitialVertex ((coslice.isColimit_iff c').1 hc')
  rw [coslice.isColimit_iff]
  refine isInitialVertex_of_forall_isWeaklyContractible_rightMappingSpace fun z ↦ ?_
  rw [isWeaklyContractible_rightMappingSpace_iff_leftMappingSpace,
    ← isWeaklyContractible_leftMappingSpace_iff_of_areEquivalentVertices heq_v]
  have hfib_triv : (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from
        (fiber (coslice.π (const c' : (Δ[0] : SSet.{u}) ⟶ coslice p)) z : SSet.{u})) := by
    intro A B' i hi
    have : HasLiftingProperty i (coslice.π (const c' : (Δ[0] : SSet.{u}) ⟶ coslice p)) :=
      htriv i hi
    refine ⟨fun {f₁ f₂} sq₁ ↦ ?_⟩
    let sq₂ : CommSq (f₁ ≫ (fiber (coslice.π (const c')) z).ι) i
        (coslice.π (const c' : (Δ[0] : SSet.{u}) ⟶ coslice p)) (const z) :=
      ⟨by rw [Category.assoc, fiber_ι_comp, comp_const, comp_const]⟩
    have hmem : Subcomplex.range sq₂.lift ≤ fiber (coslice.π (const c')) z := by
      rw [range_le_fiber_iff, sq₂.fac_right]
    refine ⟨⟨{ l := Subcomplex.lift sq₂.lift hmem
               fac_left := by
                 rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι,
                   sq₂.fac_left]
               fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
  have hlm_triv : (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from ((coslice p).leftMappingSpace c' z : SSet.{u})) :=
    ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (CategoryTheory.Arrow.isoMk (leftMappingSpace.fiberCosliceIso c' z) (Iso.refl Δ[0])
        (stdSimplex.isTerminalObj₀.hom_ext _ _))).2 hfib_triv
  exact (rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible _).1 hlm_triv

end JoinAnodyne

end SSet
