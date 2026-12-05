module

public import PaperLib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.CategoryTheory.Functor.OfSequence

import PaperLib.AlgebraicTopology.SimplicialObject.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder

/-!
# Kan's Extension Functor `Ex` and the `Ex^∞` Tower

This module develops Kan's right adjoint extension functor `SSet.ex : SSet.{u} ⥤ SSet.{u}` to
barycentric subdivision `SSet.sd`, Kan's natural embedding `SSet.toEx : 𝟭 SSet ⟶ SSet.ex`
(the right adjoint mate of Barratt's last-vertex transformation `SSet.lastVertex`),
and Kan's sequential colimit functor `SSet.exInfty : SSet.{u} ⥤ SSet.{u}`:

1. **Representable simplex equivalence and `toEx`**: `SSet.exObjEquiv` identifies `(ex.obj X) _⦋n⦌`
   with `SimplexCategory.sd.obj ⦋n⦌ ⟶ X`, bridged to `sdExAdjunction` and `stdSimplex.sdIso`.
   Transposing `SSet.lastVertex` yields `SSet.toEx`, characterized via counit and `sdLastVertex`.
2. **Iterated tower and `exInfty`**: `SSet.exIter` (`Ex^k`), transitions `SSet.exIterStep`,
   sequential diagram `SSet.exTower : ℕ ⥤ (SSet ⥤ SSet)`, colimit `SSet.exInfty` (with objectwise
   comparisons `SSet.exInftyIsoFlipCompColim`, `SSet.exInftyObjIsoColimit`), and `SSet.toExInfty`.
3. **Structural properties and sharpness**: limit and monomorphism preservation for `ex`,
   `exIter k`, and `exInfty`; explicit retraction `SSet.exSimplexRetraction`, universal monomorphism
   instances, degree-`0` and `π₀` equivalences, discrete rigidity (`constExIso`, `constExInftyIso`),
   and `Δ[1]` sharpness (`card ((ex.obj Δ[1]) _⦋1⦌) = 5 ≠ 3 = card (Δ[1] _⦋1⦌)`).

## Main declarations

- `SSet.exObjEquiv`, `SSet.exObjZeroEquiv`, `SSet.toEx`, `SSet.exSimplexRetraction`,
  `SSet.toExZeroEquiv`, `SSet.π₀ExEquiv`, `SSet.constExIso`, `SSet.exStdSimplexEquiv`.
- `SSet.exIter`, `SSet.exIterStep`, `SSet.exTower`, `SSet.exTowerObj`, `SSet.exInfty`,
  `SSet.exIterToExInfty`, `SSet.toExInfty`, `SSet.exInftyIsoFlipCompColim`,
  `SSet.exInftyObjIsoColimit`, `SSet.toExInftyZeroEquiv`, `SSet.π₀ExInftyEquiv`,
  `SSet.constExInftyIso`.
- `SSet.sd_map_toEx_counit`, `SSet.exObjEquiv_toEx_app_apply`, `SSet.mono_ex_map`,
  `SSet.instMonoToExApp`, `SSet.bijective_toEx_app_zero`, `SSet.bijective_mapπ₀_toEx`,
  `SSet.instIsIsoToExConst`, `SSet.card_ex_stdSimplex_one_one`,
  `SSet.not_isIso_toEx_stdSimplex_one`.
- `SSet.mono_exInfty_map`, `SSet.instMonoToExInftyApp`, `SSet.bijective_toExInfty_app_zero`,
  `SSet.bijective_mapπ₀_toExInfty`, `SSet.instIsIsoToExInftyConst`,
  `SSet.not_isIso_toExInfty_stdSimplex_one`.
-/

@[expose] public section

universe w' w u

open CategoryTheory Opposite Limits Simplicial PartialOrder

namespace PartialOrder.NonemptyFiniteChains

/-- An order isomorphism `P ≃o Q` induces an order isomorphism
`NonemptyFiniteChains P ≃o NonemptyFiniteChains Q` by elementwise image. -/
noncomputable def orderIsoCongr {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    NonemptyFiniteChains P ≃o NonemptyFiniteChains Q where
  toFun A := A.map e.toOrderEmbedding.toOrderHom
  invFun B := B.map e.symm.toOrderEmbedding.toOrderHom
  left_inv A := by
    ext x
    simp only [mem_map_iff]
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv B := by
    ext y
    simp only [mem_map_iff]
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  map_rel_iff' :=
    ⟨fun h x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := (mem_map_iff _ _ _).1 (h ((mem_map_iff _ _ _).2 ⟨x, hx, rfl⟩))
      exact e.injective hxy ▸ hy,
      fun h ↦ (orderHomMap e.toOrderEmbedding.toOrderHom).monotone h⟩

/-- Forward evaluation of `orderIsoCongr e` on a nonempty finite chain `A`. -/
@[simp, grind =] lemma orderIsoCongr_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q)
    (A : NonemptyFiniteChains P) : orderIsoCongr e A = A.map e.toOrderEmbedding.toOrderHom := rfl

/-- The inverse of `orderIsoCongr e` is `orderIsoCongr e.symm`. -/
@[simp, grind =] lemma orderIsoCongr_symm {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) :
    (orderIsoCongr e).symm = orderIsoCongr e.symm := rfl

/-- Equality of nonempty finite chains is decidable whenever equality on `P` is decidable. -/
instance instDecidableEqOfDecidableEq {P : Type*} [PartialOrder P] [DecidableEq P] :
    DecidableEq (NonemptyFiniteChains P) :=
  fun A B ↦ decidable_of_iff (A.finset = B.finset) NonemptyFiniteChains.ext_iff.symm

/-- Inclusion of nonempty finite chains is decidable whenever equality on `P` is decidable. -/
instance instDecidableLEOfDecidableEq {P : Type*} [PartialOrder P] [DecidableEq P] :
    DecidableRel (· ≤ · : NonemptyFiniteChains P → NonemptyFiniteChains P → Prop) :=
  fun A B ↦ inferInstanceAs (Decidable (A.finset ⊆ B.finset))

/-- On a linearly ordered set `L`, nonempty finite chains coincide order-isomorphically with
nonempty finite subsets of `L`. -/
def orderIsoNonemptyFinset (L : Type*) [LinearOrder L] :
    NonemptyFiniteChains L ≃o { s : Finset L // s.Nonempty } where
  toFun A := ⟨A.finset, A.nonempty⟩
  invFun s := ⟨s.1, s.2, fun a b ↦ le_total a.1 b.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The underlying `Finset` of `orderIsoNonemptyFinset L A` is `A.finset`. -/
@[simp, grind =] lemma orderIsoNonemptyFinset_apply_coe (L : Type*) [LinearOrder L]
    (A : NonemptyFiniteChains L) :
    (orderIsoNonemptyFinset L A).1 = A.finset := rfl

/-- The underlying `Finset` of `(orderIsoNonemptyFinset L).symm s` is `s.1`. -/
@[simp, grind =] lemma finset_orderIsoNonemptyFinset_symm (L : Type*) [LinearOrder L]
    (s : { s : Finset L // s.Nonempty }) :
    ((orderIsoNonemptyFinset L).symm s).finset = s.1 := rfl

/-- On a finite linearly ordered type, `NonemptyFiniteChains L` is a `Fintype` via
`orderIsoNonemptyFinset`. -/
instance instFintypeOfLinearOrder (L : Type*) [LinearOrder L] [Fintype L] :
    Fintype (NonemptyFiniteChains L) :=
  Fintype.ofEquiv { s : Finset L // s.Nonempty } (orderIsoNonemptyFinset L).toEquiv.symm

end PartialOrder.NonemptyFiniteChains

namespace OrderHom

/-- Order-preserving maps between finite preorders with decidable source equality and decidable
order relations form a `Fintype`. -/
@[instance_reducible]
def instFintypeOfPreorder {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    [DecidableRel (· ≤ · : Q → Q → Prop)] :
    Fintype (P →o Q) :=
  Fintype.ofEquiv { f : P → Q // ∀ a b, a ≤ b → f a ≤ f b }
    { toFun f := ⟨f.1, f.2⟩, invFun f := ⟨f.1, f.2⟩, left_inv _ := rfl, right_inv _ := rfl }

scoped[SimplicialSet] attribute [instance] OrderHom.instFintypeOfPreorder

end OrderHom

open scoped SimplicialSet

namespace SSet

private lemma map_prop_of_succ (F : ℕ ⥤ Type u)
    (P : ∀ {α β : Type u}, (α ⟶ β) → Prop)
    (hid : ∀ α, P (𝟙 α))
    (hcomp : ∀ {α β γ : Type u} {f : α ⟶ β} {g : β ⟶ γ}, P f → P g → P (f ≫ g))
    (hsucc : ∀ k, P (F.map (homOfLE (Nat.le_add_right k 1))))
    {i j : ℕ} (φ : i ⟶ j) : P (F.map φ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom φ)
  obtain rfl := Subsingleton.elim φ (homOfLE (Nat.le_add_right i d))
  induction d with
  | zero =>
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right i 0)) (𝟙 i), CategoryTheory.Functor.map_id]
    exact hid _
  | succ d ih =>
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right i (d + 1)))
      (homOfLE (Nat.le_add_right i d) ≫ homOfLE (Nat.le_add_right (i + d) 1)),
      CategoryTheory.Functor.map_comp]
    exact hcomp ih (hsucc (i + d))

private lemma isColimit_app_injective_of_injective_succ {F : ℕ ⥤ Type u} {t : Cocone F}
    (ht : IsColimit t)
    (hinj : ∀ k, Function.Injective (F.map (homOfLE (Nat.le_add_right k 1)))) (k : ℕ) :
    Function.Injective (t.ι.app k) := fun x y hxy ↦
  let ⟨_, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht x y).1 hxy
  map_prop_of_succ F (fun g ↦ Function.Injective g) (fun _ ↦ Function.injective_id)
    (fun hf hg ↦ hg.comp hf) hinj f hf

private lemma isColimit_app_bijective_of_bijective_succ {F : ℕ ⥤ Type u} {t : Cocone F}
    (ht : IsColimit t)
    (hbij : ∀ k, Function.Bijective (F.map (homOfLE (Nat.le_add_right k 1)))) (k : ℕ) :
    Function.Bijective (t.ι.app k) := by
  refine ⟨isColimit_app_injective_of_injective_succ ht (fun m ↦ (hbij m).1) k, fun z ↦ ?_⟩
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective F ht z
  rcases le_total k j with hkj | hjk
  · obtain ⟨x, rfl⟩ := (map_prop_of_succ F (fun g ↦ Function.Bijective g)
      (fun _ ↦ Function.bijective_id) (fun hf hg ↦ hg.comp hf) hbij (homOfLE hkj)).2 y
    exact ⟨x, (t.w_apply (homOfLE hkj) x).symm⟩
  · exact ⟨F.map (homOfLE hjk) y, t.w_apply (homOfLE hjk) y⟩

section ExAndToEx

/-- Natural bijection identifying `n`-simplices of Kan's extension simplicial set `ex.obj X` with
simplicial morphisms `SimplexCategory.sd.obj ⦋n⦌ ⟶ X`. -/
def exObjEquiv (X : SSet.{u}) (n : ℕ) :
    (ex.obj X) _⦋n⦌ ≃ (SimplexCategory.sd.obj ⦋n⦌ ⟶ X) :=
  Equiv.ulift

/-- Unfolding formula for `exObjEquiv X n` as `Equiv.ulift`. -/
lemma exObjEquiv_def (X : SSet.{u}) (n : ℕ) : exObjEquiv X n = Equiv.ulift := rfl

/-- Forward evaluation of `exObjEquiv X n` unwraps `ULift.down`. -/
@[grind =] lemma exObjEquiv_apply (X : SSet.{u}) (n : ℕ) (u : (ex.obj X) _⦋n⦌) :
    exObjEquiv X n u = u.down := rfl

/-- Inverse evaluation of `(exObjEquiv X n).symm` wraps `ULift.up`. -/
@[grind =] lemma exObjEquiv_symm_apply (X : SSet.{u}) (n : ℕ)
    (f : SimplexCategory.sd.obj ⦋n⦌ ⟶ X) : (exObjEquiv X n).symm f = ULift.up f := rfl

/-- Naturality of `exObjEquiv` with respect to morphisms `f : X ⟶ Y` in `SSet`. -/
@[simp, grind =] lemma exObjEquiv_ex_map_app {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (u : (ex.obj X) _⦋n⦌) :
    dsimp% exObjEquiv Y n ((ex.map f).app (op ⦋n⦌) u) = exObjEquiv X n u ≫ f := rfl

/-- Naturality of `(exObjEquiv · n).symm` with respect to postcomposition `f ≫ g`. -/
@[grind =] lemma exObjEquiv_symm_comp {X Y : SSet.{u}} {n : ℕ}
    (f : SimplexCategory.sd.obj ⦋n⦌ ⟶ X) (g : X ⟶ Y) :
    (exObjEquiv Y n).symm (f ≫ g) = (ex.map g).app (op ⦋n⦌) ((exObjEquiv X n).symm f) := rfl

/-- Naturality of `exObjEquiv` in the simplex dimension `⦋m⦌ ⟶ ⦋n⦌`. -/
@[simp, grind =] lemma exObjEquiv_obj_map (X : SSet.{u}) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (u : (ex.obj X) _⦋n⦌) :
    dsimp% exObjEquiv X m ((ex.obj X).map φ.op u) =
      SimplexCategory.sd.map φ ≫ exObjEquiv X n u := rfl

/-- Naturality of `(exObjEquiv X ·).symm` with respect to precomposition by `sd.map φ`. -/
@[grind =] lemma exObjEquiv_symm_sd_map_comp (X : SSet.{u}) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (f : SimplexCategory.sd.obj ⦋n⦌ ⟶ X) :
    (exObjEquiv X m).symm (SimplexCategory.sd.map φ ≫ f) =
      (ex.obj X).map φ.op ((exObjEquiv X n).symm f) := rfl

private lemma eq_id_of_iso_simplexCategory_sd
    (e₀ : SimplexCategory.sd.{u} ≅ SimplexCategory.sd.{u}) :
    e₀.hom = 𝟙 SimplexCategory.sd.{u} := by
  let P (k : ℕ) := NonemptyFiniteChains (ULift.{u} (Fin (k + 1)))
  let top (k : ℕ) : P k := ⟨Finset.univ, Finset.univ_nonempty, fun a b ↦ le_total a.1 b.1⟩
  let hhom (k : ℕ) : nerve (P k) ⟶ nerve (P k) := e₀.hom.app ⦋k⦌
  let hinv (k : ℕ) : nerve (P k) ⟶ nerve (P k) := e₀.inv.app ⦋k⦌
  have htop (k : ℕ) :
      nerveEquiv ((hhom k).app (op ⦋0⦌) (nerveEquiv.symm (top k))) = top k := by
    apply le_antisymm (fun _ _ ↦ Finset.mem_univ _)
    let pre : P k := nerveEquiv ((hinv k).app (op ⦋0⦌) (nerveEquiv.symm (top k)))
    have hle : pre ≤ top k := fun _ _ ↦ Finset.mem_univ _
    have hmono := nerve.le_of_edge (hhom k) (nerve.edgeMk (homOfLE hle))
    have hpre : (hhom k).app (op ⦋0⦌) (nerveEquiv.symm pre) = nerveEquiv.symm (top k) := by
      have h := ConcreteCategory.congr_hom (congr_app (e₀.inv_hom_id_app ⦋k⦌) (op ⦋0⦌))
        (nerveEquiv.symm (top k))
      change (hhom k).app (op ⦋0⦌) ((hinv k).app (op ⦋0⦌) (nerveEquiv.symm (top k))) =
        nerveEquiv.symm (top k) at h
      rw [show nerveEquiv.symm pre = (hinv k).app (op ⦋0⦌) (nerveEquiv.symm (top k)) from
        Equiv.symm_apply_apply nerveEquiv _]
      exact h
    rwa [hpre, Equiv.apply_symm_apply] at hmono
  refine NatTrans.ext (funext fun m ↦ ?_)
  induction m using SimplexCategory.rec with | _ n =>
  change hhom n = 𝟙 (nerve (P n))
  refine nerve.hom_ext_of_preorder fun x ↦ ?_
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective x
  let S : Finset (Fin (n + 1)) := A.finset.image ULift.down
  have hS : S.Nonempty := A.nonempty.image _
  have hcard : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hS.card_pos).symm
  let φ : ⦋S.card - 1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (S.orderEmbOfFin hcard).toOrderHom
  let mapφ : nerve (P (S.card - 1)) ⟶ nerve (P n) := SimplexCategory.sd.{u}.map φ
  let g : ULift.{u} (Fin ((S.card - 1) + 1)) →o ULift.{u} (Fin (n + 1)) :=
    (SimplexCategory.toPartOrd.{u}.map φ).hom
  have hφ : nerveEquiv (mapφ.app (op ⦋0⦌) (nerveEquiv.symm (top (S.card - 1)))) = A := by
    change (top (S.card - 1)).map g = A
    ext ⟨j⟩
    rw [NonemptyFiniteChains.mem_map_iff]
    refine ⟨?_, fun hj ↦ ?_⟩
    · rintro ⟨⟨i⟩, -, hi⟩
      have hmem : (S.orderEmbOfFin hcard) i ∈ S := Finset.orderEmbOfFin_mem S hcard i
      obtain ⟨⟨v⟩, hv, hv_eq⟩ := Finset.mem_image.1 hmem
      exact (hv_eq.trans (ULift.up.inj hi)) ▸ hv
    · have hdown : j ∈ (S : Set (Fin (n + 1))) := Finset.mem_image.2 ⟨ULift.up j, hj, rfl⟩
      rw [← Finset.range_orderEmbOfFin S hcard] at hdown
      obtain ⟨i, hi⟩ := hdown
      exact ⟨ULift.up i, Finset.mem_univ _, congrArg ULift.up hi⟩
  have hnat : (hhom n).app (op ⦋0⦌) (mapφ.app (op ⦋0⦌) (nerveEquiv.symm (top (S.card - 1)))) =
      mapφ.app (op ⦋0⦌) ((hhom (S.card - 1)).app (op ⦋0⦌) (nerveEquiv.symm (top (S.card - 1)))) :=
    ConcreteCategory.congr_hom (congr_app (e₀.hom.naturality φ) (op ⦋0⦌))
      (nerveEquiv.symm (top (S.card - 1)))
  have h1 : mapφ.app (op ⦋0⦌) (nerveEquiv.symm (top (S.card - 1))) = nerveEquiv.symm A :=
    nerveEquiv.injective (hφ.trans (Equiv.apply_symm_apply _ _).symm)
  have h2 : (hhom (S.card - 1)).app (op ⦋0⦌) (nerveEquiv.symm (top (S.card - 1))) =
      nerveEquiv.symm (top (S.card - 1)) :=
    nerveEquiv.injective ((htop _).trans (Equiv.apply_symm_apply _ _).symm)
  rw [h1, h2, h1] at hnat
  exact congrArg nerveEquiv hnat

/-- Compatibility of `exObjEquiv` with the adjunction `sdExAdjunction : sd ⊣ ex` and the model
isomorphism `stdSimplex.sdIso : stdSimplex ⋙ sd ≅ SimplexCategory.sd` at `z : P _⦋n⦌`. -/
lemma exObjEquiv_sdExAdjunction_homEquiv_app {P X : SSet.{u}} (f : sd.obj P ⟶ X)
    {n : ℕ} (z : P _⦋n⦌) :
    dsimp% exObjEquiv X n ((sdExAdjunction.homEquiv P X f).app (op ⦋n⦌) z) =
      stdSimplex.sdIso.inv.app ⦋n⦌ ≫ sd.map (yonedaEquiv.symm z) ≫ f := by
  have : sd.{u}.IsLeftKanExtension (L := uliftYoneda.{u}) stdSimplex.sdIso.inv :=
    inferInstanceAs (sd.{u}.IsLeftKanExtension stdSimplex.sdIso.inv)
  let adj₂ : sd.{u} ⊣ ex.{u} :=
    Presheaf.restrictedULiftYonedaAdjunction.{0} (L := sd.{u})
      (A := SimplexCategory.sd.{u}) stdSimplex.sdIso.inv
  let e : sd.{u} ≅ sd.{u} := sdExAdjunction.leftAdjointUniq adj₂
  let e₀ : SimplexCategory.sd.{u} ≅ SimplexCategory.sd.{u} :=
    stdSimplex.sdIso.symm ≪≫ Functor.isoWhiskerLeft stdSimplex e ≪≫ stdSimplex.sdIso
  have he₀ : e₀.hom = 𝟙 SimplexCategory.sd.{u} := eq_id_of_iso_simplexCategory_sd e₀
  have he : e.hom = 𝟙 sd.{u} := by
    refine sd.{u}.hom_ext_of_isLeftKanExtension stdSimplex.sdIso.inv e.hom (𝟙 sd.{u}) ?_
    have h := congrArg (· ≫ stdSimplex.sdIso.inv) he₀
    simpa [e₀, Category.assoc] using h
  have hunit : sdExAdjunction.unit.app P = adj₂.unit.app P := by
    simpa [e, he] using Adjunction.unit_leftAdjointUniq_hom_app sdExAdjunction adj₂ P
  have hhom : sdExAdjunction.homEquiv P X f = adj₂.homEquiv P X f := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hunit]
  rw [hhom]
  exact congrArg ULift.down
    (Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{0}
      (L := sd.{u}) (A := SimplexCategory.sd.{u}) stdSimplex.sdIso.inv f z)

/-- Compatibility of `exObjEquiv` with `yonedaEquiv`, `sdExAdjunction.homEquiv`, and
`stdSimplex.sdIso` on standard simplices `Δ[n]`. -/
lemma exObjEquiv_yonedaEquiv_sdExAdjunction_homEquiv {X : SSet.{u}} {n : ℕ}
    (f : sd.obj (Δ[n] : SSet.{u}) ⟶ X) :
    exObjEquiv X n (yonedaEquiv (sdExAdjunction.homEquiv Δ[n] X f)) =
      stdSimplex.sdIso.inv.app ⦋n⦌ ≫ f := by
  have h := exObjEquiv_sdExAdjunction_homEquiv_app f
    (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) : (Δ[n] : SSet.{u}) _⦋n⦌)
  rw [yonedaEquiv_symm_stdSimplex_id, CategoryTheory.Functor.map_id, Category.id_comp (f := f)] at h
  exact h

/-- Explicit formula expressing `exObjEquiv X n (yonedaEquiv g)` via the inverse transpose of
`g : Δ[n] ⟶ ex.obj X` across `sdExAdjunction` and `stdSimplex.sdIso.inv`. -/
lemma exObjEquiv_yonedaEquiv {X : SSet.{u}} {n : ℕ} (g : (Δ[n] : SSet.{u}) ⟶ ex.obj X) :
    exObjEquiv X n (yonedaEquiv g) =
      stdSimplex.sdIso.inv.app ⦋n⦌ ≫ (sdExAdjunction.homEquiv Δ[n] X).symm g := by
  conv_lhs => rw [← (sdExAdjunction.homEquiv Δ[n] X).apply_symm_apply g]
  exact exObjEquiv_yonedaEquiv_sdExAdjunction_homEquiv _

/-- Kan's canonical natural transformation `ρ : 𝟭 SSet ⟶ SSet.ex`, defined as the right adjoint
mate of Barratt's last-vertex transformation `SSet.lastVertex : SSet.sd ⟶ 𝟭 SSet` across
`SSet.sdExAdjunction : sd ⊣ ex`. -/
noncomputable def toEx : 𝟭 SSet.{u} ⟶ ex.{u} :=
  conjugateEquiv Adjunction.id sdExAdjunction lastVertex

/-- Unfolding formula for `toEx` as the conjugate of `lastVertex` across `sdExAdjunction`. -/
lemma toEx_def : toEx.{u} = conjugateEquiv Adjunction.id sdExAdjunction lastVertex := rfl

/-- Counit characterization of `toEx`: applying `sd` to `toEx.app X` followed by the counit of
`sdExAdjunction` recovers `lastVertex.app X`. -/
@[reassoc (attr := simp)] lemma sd_map_toEx_counit (X : SSet.{u}) :
    sd.map (toEx.app X) ≫ sdExAdjunction.counit.app X = lastVertex.app X := by simp [toEx]

/-- Unit characterization of `toEx`: `toEx.app X` equals the adjunction unit on `X` followed by
`ex.map (lastVertex.app X)`. -/
lemma toEx_app_eq_unit_comp_ex_lastVertex (X : SSet.{u}) :
    toEx.app X = sdExAdjunction.unit.app X ≫ ex.map (lastVertex.app X) := by simp [toEx]

/-- Simplex-level formula for Kan's transformation `toEx`: for every `x : X _⦋n⦌`, the
corresponding morphism `SimplexCategory.sd.obj ⦋n⦌ ⟶ X` under `exObjEquiv` is obtained by
precomposing `yonedaEquiv.symm x : Δ[n] ⟶ X` with `SimplexCategory.sdLastVertex.app ⦋n⦌`. -/
@[simp, grind =] lemma exObjEquiv_toEx_app_apply (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    dsimp% exObjEquiv X n ((toEx.app X).app (op ⦋n⦌) x) =
      SimplexCategory.sdLastVertex.app ⦋n⦌ ≫ yonedaEquiv.symm x := by
  have hx : (toEx.app X).app (op ⦋n⦌) x =
      yonedaEquiv (yonedaEquiv.symm x ≫ toEx.app X) := by
    rw [yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  rw [hx, exObjEquiv_yonedaEquiv]
  simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc,
    sd_map_toEx_counit, lastVertex.naturality, CategoryTheory.Functor.id_map,
    stdSimplex_sdIso_inv_lastVertex_app_assoc]

end ExAndToEx

section ExTowerAndInfty

/-- The `k`-fold iterate `Ex^k : SSet.{u} ⥤ SSet.{u}` of Kan's extension functor, defined
recursively by `exIter 0 = 𝟭 SSet` and `exIter (k + 1) = exIter k ⋙ ex`. -/
noncomputable def exIter : ℕ → SSet.{u} ⥤ SSet.{u}
  | 0 => 𝟭 SSet.{u}
  | k + 1 => exIter k ⋙ ex.{u}

/-- The `0`-th iterate `exIter 0` is the identity functor on `SSet`. -/
@[simp] lemma exIter_zero : exIter.{u} 0 = 𝟭 SSet.{u} := rfl

/-- The `(k + 1)`-th iterate `exIter (k + 1)` is `exIter k ⋙ ex`. -/
lemma exIter_succ (k : ℕ) : exIter.{u} (k + 1) = exIter.{u} k ⋙ ex.{u} := rfl

/-- Object action of `exIter 0` is the identity. -/
@[simp, grind =] lemma exIter_zero_obj (X : SSet.{u}) : (exIter.{u} 0).obj X = X := rfl

/-- Morphism action of `exIter 0` is the identity. -/
@[simp, grind =] lemma exIter_zero_map {X Y : SSet.{u}} (f : X ⟶ Y) :
    (exIter.{u} 0).map f = f := rfl

/-- Object action of `exIter (k + 1)` applies `ex.obj` to `(exIter k).obj X`. -/
@[simp, grind =] lemma exIter_succ_obj (k : ℕ) (X : SSet.{u}) :
    (exIter.{u} (k + 1)).obj X = ex.obj ((exIter.{u} k).obj X) := rfl

/-- Morphism action of `exIter (k + 1)` applies `ex.map` to `(exIter k).map f`. -/
@[simp, grind =] lemma exIter_succ_map (k : ℕ) {X Y : SSet.{u}} (f : X ⟶ Y) :
    (exIter.{u} (k + 1)).map f = ex.map ((exIter.{u} k).map f) := rfl

/-- Single-step transition natural transformation `Ex^k ⟶ Ex^{k+1}`. -/
noncomputable def exIterStep (k : ℕ) : exIter.{u} k ⟶ exIter.{u} (k + 1) :=
  Functor.whiskerLeft (exIter k) toEx

/-- Unfolding formula for `exIterStep k` as `Functor.whiskerLeft (exIter k) toEx`. -/
lemma exIterStep_def (k : ℕ) : exIterStep.{u} k = Functor.whiskerLeft (exIter k) toEx := rfl

/-- Component of `exIterStep k` at a simplicial set `X`. -/
@[simp, grind =] lemma exIterStep_app (k : ℕ) (X : SSet.{u}) :
    (exIterStep.{u} k).app X = toEx.app ((exIter k).obj X) := rfl

/-- Sequential tower `ℕ ⥤ (SSet.{u} ⥤ SSet.{u})` sending `k` to `Ex^k` via `exIterStep`. -/
noncomputable def exTower : ℕ ⥤ (SSet.{u} ⥤ SSet.{u}) := Functor.ofSequence exIterStep

/-- Unfolding formula for `exTower` as `Functor.ofSequence exIterStep`. -/
lemma exTower_def : exTower.{u} = Functor.ofSequence exIterStep := rfl

/-- The `k`-th object of `exTower` is `exIter k`. -/
@[simp, grind =] lemma exTower_obj (k : ℕ) : exTower.{u}.obj k = exIter.{u} k := rfl

/-- The single-step morphism `k ⟶ k + 1` in `exTower` is `exIterStep k`. -/
@[simp, grind =] lemma exTower_map_succ (k : ℕ) :
    exTower.{u}.map (homOfLE (Nat.le_add_right k 1)) = exIterStep.{u} k :=
  Functor.ofSequence_map_homOfLE_succ exIterStep k

/-- Objectwise sequential tower `ℕ ⥤ SSet.{u}` at `X`, sending `k` to `(exIter k).obj X`. -/
noncomputable def exTowerObj (X : SSet.{u}) : ℕ ⥤ SSet.{u} := exTower.{u}.flip.obj X

/-- Unfolding formula for `exTowerObj X` as `exTower.flip.obj X`. -/
lemma exTowerObj_def (X : SSet.{u}) : exTowerObj X = exTower.{u}.flip.obj X := rfl

/-- The `k`-th object of `exTowerObj X` is `(exIter k).obj X`. -/
@[simp, grind =] lemma exTowerObj_obj (X : SSet.{u}) (k : ℕ) :
    (exTowerObj X).obj k = (exIter k).obj X := rfl

/-- The single-step morphism `k ⟶ k + 1` in `exTowerObj X` is `toEx.app ((exIter k).obj X)`. -/
@[simp, grind =] lemma exTowerObj_map_succ (X : SSet.{u}) (k : ℕ) :
    (exTowerObj X).map (homOfLE (Nat.le_add_right k 1)) = toEx.app ((exIter k).obj X) := by
  simp [exTowerObj]

/-- Kan's sequential extension functor `Ex^∞ : SSet.{u} ⥤ SSet.{u}` (`colimit exTower`). -/
noncomputable def exInfty : SSet.{u} ⥤ SSet.{u} := colimit exTower.{u}

/-- Unfolding formula for `exInfty` as `colimit exTower`. -/
lemma exInfty_def : exInfty.{u} = colimit exTower.{u} := rfl

/-- The `k`-th colimit leg `Ex^k ⟶ Ex^∞` of Kan's sequential tower. -/
noncomputable def exIterToExInfty (k : ℕ) : exIter.{u} k ⟶ exInfty.{u} := colimit.ι exTower.{u} k

/-- Unfolding formula for `exIterToExInfty k` as `colimit.ι exTower k`. -/
lemma exIterToExInfty_def (k : ℕ) : exIterToExInfty.{u} k = colimit.ι exTower.{u} k := rfl

/-- Kan's canonical natural transformation `ρ^∞ : 𝟭 SSet ⟶ Ex^∞` (`k = 0` colimit leg). -/
noncomputable def toExInfty : 𝟭 SSet.{u} ⟶ exInfty.{u} := exIterToExInfty 0

/-- Unfolding formula for `toExInfty` as `exIterToExInfty 0`. -/
lemma toExInfty_def : toExInfty.{u} = exIterToExInfty 0 := rfl

/-- The `0`-th stage leg `exIterToExInfty 0` is `toExInfty`. -/
@[simp] lemma exIterToExInfty_zero : exIterToExInfty.{u} 0 = toExInfty.{u} := rfl

/-- Compatibility of stage colimit legs along a single step `exIterStep k`. -/
@[reassoc (attr := simp)] lemma exIterStep_exIterToExInfty (k : ℕ) :
    exIterStep.{u} k ≫ exIterToExInfty (k + 1) = exIterToExInfty k := by
  have hw := colimit.w exTower.{u} (homOfLE (Nat.le_add_right k 1))
  rw [exTower_map_succ] at hw
  exact hw

/-- Componentwise compatibility of stage colimit legs along `toEx.app ((exIter k).obj X)`. -/
@[simp, reassoc] lemma exIterStep_app_exIterToExInfty_app (k : ℕ) (X : SSet.{u}) :
    toEx.app ((exIter k).obj X) ≫ (exIterToExInfty (k + 1)).app X =
      (exIterToExInfty k).app X :=
  congr_app (exIterStep_exIterToExInfty k) X

/-- In particular, `toExInfty.app X` factors through `toEx.app X` via the stage-`1` colimit leg
`(exIterToExInfty 1).app X`. -/
@[reassoc] lemma toEx_app_exIterToExInfty_one_app (X : SSet.{u}) :
    toEx.app X ≫ (exIterToExInfty 1).app X = toExInfty.app X :=
  exIterStep_app_exIterToExInfty_app 0 X

/-- Canonical natural isomorphism identifying `exInfty = colimit exTower` with the objectwise
colimit functor `exTower.flip ⋙ colim`. -/
noncomputable def exInftyIsoFlipCompColim : exInfty.{u} ≅ exTower.{u}.flip ⋙ colim :=
  colimitIsoFlipCompColim exTower.{u}

/-- Canonical isomorphism identifying `exInfty.obj X` with `colimit (exTowerObj X)` for every
simplicial set `X`. -/
noncomputable def exInftyObjIsoColimit (X : SSet.{u}) :
    exInfty.obj X ≅ colimit (exTowerObj X) :=
  exInftyIsoFlipCompColim.app X

/-- The forward isomorphism `(exInftyObjIsoColimit X).hom` intertwines `(exIterToExInfty k).app X`
with the objectwise colimit leg `colimit.ι (exTowerObj X) k`. -/
@[reassoc (attr := simp)] lemma exIterToExInfty_app_exInftyObjIsoColimit_hom (k : ℕ)
    (X : SSet.{u}) :
    (exIterToExInfty k).app X ≫ (exInftyObjIsoColimit X).hom =
      colimit.ι (exTowerObj X) k := by
  change (colimit.ι exTower.{u} k).app X ≫
      (colimitObjIsoColimitCompEvaluation exTower.{u} X).hom ≫
      (HasColimit.isoOfNatIso (CategoryTheory.compEvaluation exTower.{u} X)).hom =
    colimit.ι (exTower.{u}.flip.obj X) k
  rw [colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc]
  exact HasColimit.ι_isoOfNatIso_hom (CategoryTheory.compEvaluation exTower.{u} X) k

/-- The inverse isomorphism `(exInftyObjIsoColimit X).inv` intertwines
`colimit.ι (exTowerObj X) k` with `(exIterToExInfty k).app X`. -/
@[reassoc (attr := simp)] lemma colimit_ι_exInftyObjIsoColimit_inv (k : ℕ) (X : SSet.{u}) :
    colimit.ι (exTowerObj X) k ≫ (exInftyObjIsoColimit X).inv =
      (exIterToExInfty k).app X := by
  change colimit.ι (exTower.{u}.flip.obj X) k ≫
      (HasColimit.isoOfNatIso (CategoryTheory.compEvaluation exTower.{u} X)).inv ≫
      (colimitObjIsoColimitCompEvaluation exTower.{u} X).inv =
    (colimit.ι exTower.{u} k).app X
  rw [HasColimit.ι_isoOfNatIso_inv_assoc, CategoryTheory.compEvaluation_inv_app]
  exact (Category.id_comp (X := (exTower.{u}.obj k).obj X) _).trans
    (colimitObjIsoColimitCompEvaluation_ι_inv exTower.{u} k X)

end ExTowerAndInfty

section ExProperties

/-- As the right adjoint of `SSet.sd`, Kan's functor `SSet.ex` preserves all limits of any size. -/
noncomputable instance instPreservesLimitsOfSizeEx :
    PreservesLimitsOfSize.{w', w} ex.{u} :=
  sdExAdjunction.rightAdjoint_preservesLimits

/-- Kan's functor `SSet.ex` preserves all monomorphisms. -/
noncomputable instance instPreservesMonomorphismsEx : ex.{u}.PreservesMonomorphisms := inferInstance

/-- Explicit theorem form of monomorphism preservation by `SSet.ex`. -/
theorem mono_ex_map {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] : Mono (ex.map f) := ex.map_mono f

/-- Explicit degree-`n` retraction `(ex.obj X) _⦋n⦌ → X _⦋n⦌` precomposing the representing morphism
`exObjEquiv X n u : SimplexCategory.sd.obj ⦋n⦌ ⟶ X` with the initial-segment section
`SimplexCategory.sdInitialSection n : Δ[n] ⟶ SimplexCategory.sd.obj ⦋n⦌`. -/
noncomputable def exSimplexRetraction (X : SSet.{u}) (n : ℕ) : (ex.obj X) _⦋n⦌ → X _⦋n⦌ :=
  fun u ↦ yonedaEquiv (SimplexCategory.sdInitialSection n ≫ exObjEquiv X n u)

/-- Unfolding formula for `exSimplexRetraction X n u`. -/
lemma exSimplexRetraction_def (X : SSet.{u}) (n : ℕ) (u : (ex.obj X) _⦋n⦌) :
    exSimplexRetraction X n u =
      yonedaEquiv (SimplexCategory.sdInitialSection n ≫ exObjEquiv X n u) := rfl

/-- For every `X : SSet` and `n : ℕ`, `exSimplexRetraction X n` is a left inverse to the degree-`n`
map `(toEx.app X).app (op ⦋n⦌)`. -/
@[simp, grind =] lemma exSimplexRetraction_toEx_app (X : SSet.{u}) (n : ℕ) (x : X _⦋n⦌) :
    dsimp% exSimplexRetraction X n ((toEx.app X).app (op ⦋n⦌) x) = x := by
  rw [exSimplexRetraction_def, exObjEquiv_toEx_app_apply,
    SimplexCategory.sdInitialSection_sdLastVertex_assoc, Equiv.apply_symm_apply]

/-- Evaluation at `[0]` identifies `(ex.obj X) _⦋0⦌` naturally with `X _⦋0⦌` via
`SimplexCategory.sdInitialSection 0` and `(toEx.app X).app (op ⦋0⦌)`. -/
noncomputable def exObjZeroEquiv (X : SSet.{u}) : (ex.obj X) _⦋0⦌ ≃ X _⦋0⦌ where
  toFun := exSimplexRetraction X 0
  invFun := (toEx.app X).app (op ⦋0⦌)
  left_inv u := by
    apply (exObjEquiv X 0).injective
    rw [exObjEquiv_toEx_app_apply, exSimplexRetraction_def, Equiv.symm_apply_apply,
      SimplexCategory.sdLastVertex_zero_sdInitialSection_assoc]
  right_inv := exSimplexRetraction_toEx_app X 0

/-- Forward evaluation of `exObjZeroEquiv X` as `exSimplexRetraction X 0`. -/
@[simp, grind =] lemma exObjZeroEquiv_apply (X : SSet.{u}) (u : (ex.obj X) _⦋0⦌) :
    exObjZeroEquiv X u = exSimplexRetraction X 0 u := rfl

/-- Inverse evaluation of `(exObjZeroEquiv X).symm` as `(toEx.app X).app (op ⦋0⦌)`. -/
@[simp, grind =] lemma exObjZeroEquiv_symm_apply (X : SSet.{u}) (x : X _⦋0⦌) :
    (exObjZeroEquiv X).symm x = (toEx.app X).app (op ⦋0⦌) x := rfl

/-- Naturality of `exObjZeroEquiv` with respect to morphisms `f : X ⟶ Y` in `SSet`. -/
@[simp, grind =] lemma exObjZeroEquiv_ex_map_app {X Y : SSet.{u}} (f : X ⟶ Y)
    (u : (ex.obj X) _⦋0⦌) :
    dsimp% exObjZeroEquiv Y ((ex.map f).app (op ⦋0⦌) u) = f.app (op ⦋0⦌) (exObjZeroEquiv X u) := by
  simp [exSimplexRetraction, yonedaEquiv_comp]

/-- In every simplex degree, `(toEx.app X).app m` is injective. -/
theorem injective_toEx_app_app (X : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((toEx.app X).app m) := by
  induction m using Opposite.rec with | op n =>
  induction n using SimplexCategory.rec with | _ n =>
  exact Function.LeftInverse.injective (exSimplexRetraction_toEx_app X n)

/-- Kan's embedding `toEx.app X : X ⟶ ex.obj X` is a monomorphism for every simplicial set `X`. -/
instance instMonoToExApp (X : SSet.{u}) : Mono (toEx.app X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  exact injective_toEx_app_app X m

/-- Bundled bijection `X _⦋0⦌ ≃ (ex.obj X) _⦋0⦌` induced in degree `0` by `toEx.app X`. -/
noncomputable def toExZeroEquiv (X : SSet.{u}) : X _⦋0⦌ ≃ (ex.obj X) _⦋0⦌ :=
  (exObjZeroEquiv X).symm

/-- Forward evaluation of `toExZeroEquiv X` as `(toEx.app X).app (op ⦋0⦌)`. -/
@[simp, grind =] lemma toExZeroEquiv_apply (X : SSet.{u}) (x : X _⦋0⦌) :
    toExZeroEquiv X x = (toEx.app X).app (op ⦋0⦌) x := rfl

/-- Inverse evaluation of `(toExZeroEquiv X).symm` as `exSimplexRetraction X 0`. -/
@[simp, grind =] lemma toExZeroEquiv_symm_apply (X : SSet.{u}) (u : (ex.obj X) _⦋0⦌) :
    (toExZeroEquiv X).symm u = exSimplexRetraction X 0 u := rfl

/-- In degree `0`, `toEx.app X` is bijective for every simplicial set `X`. -/
theorem bijective_toEx_app_zero (X : SSet.{u}) :
    Function.Bijective ((toEx.app X).app (op ⦋0⦌)) :=
  (toExZeroEquiv X).bijective

private noncomputable def constExInv (I : Type u) :
    ex.obj ((Functor.const SimplexCategoryᵒᵖ).obj I) ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj I where
  app m := ↾fun u ↦ (u.down.app (op ⦋0⦌))
    ((SimplexCategory.sdInitialSection m.unop.len).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  naturality m₁ _ φ := by
    induction m₁ using Opposite.rec with | op n₁ =>
    induction n₁ using SimplexCategory.rec with | _ d₁ =>
    ext u
    let g : SimplexCategory.sd.obj ⦋d₁⦌ ⟶ (Functor.const SimplexCategoryᵒᵖ).obj I := u.down
    let c := homConstEquiv I (SimplexCategory.sd.obj ⦋d₁⦌) g
    have hg : ∀ (v : (SimplexCategory.sd.obj ⦋d₁⦌) _⦋0⦌),
        g.app (op ⦋0⦌) v = c (π₀.mk v) := fun v ↦ (homConstEquiv_apply_mk I g v).symm
    change g.app (op ⦋0⦌) ((SimplexCategory.sd.map φ.unop).app (op ⦋0⦌) _) = g.app (op ⦋0⦌) _
    rw [hg, hg]
    exact congrArg c (Subsingleton.elim _ _)

/-- Canonical isomorphism `(Functor.const _).obj I ≅ ex.obj ((Functor.const _).obj I)` given by
`toEx.app` on any discrete simplicial set. -/
@[no_expose] noncomputable def constExIso (I : Type u) :
    (Functor.const SimplexCategoryᵒᵖ).obj I ≅
      ex.obj ((Functor.const SimplexCategoryᵒᵖ).obj I) where
  hom := toEx.app ((Functor.const SimplexCategoryᵒᵖ).obj I)
  inv := constExInv I
  hom_inv_id := by
    ext ⟨⟨n⟩⟩ i
    let C : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj I
    have h := exObjEquiv_toEx_app_apply C (n := n) i
    change ((exObjEquiv C n ((toEx.app C).app (op ⦋n⦌) i)).app (op ⦋0⦌)) _ = i
    rw [h]
    rfl
  inv_hom_id := by
    ext ⟨⟨n⟩⟩ u
    let C : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj I
    apply (exObjEquiv C n).injective
    have h := exObjEquiv_toEx_app_apply C (n := n) ((constExInv I).app (op ⦋n⦌) u)
    change exObjEquiv C n ((toEx.app C).app (op ⦋n⦌) ((constExInv I).app (op ⦋n⦌) u)) =
      exObjEquiv C n u
    rw [h]
    apply (homConstEquiv I (SimplexCategory.sd.obj ⦋n⦌)).injective
    ext c
    let v₀ : (SimplexCategory.sd.obj ⦋n⦌) _⦋0⦌ :=
      (SimplexCategory.sdInitialSection n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    rw [Subsingleton.elim c (π₀.mk v₀), homConstEquiv_apply_mk, homConstEquiv_apply_mk]
    rfl

/-- The forward morphism `(constExIso I).hom` is `toEx.app ((Functor.const _).obj I)`. -/
@[simp] lemma constExIso_hom (I : Type u) :
    (constExIso I).hom = toEx.app ((Functor.const SimplexCategoryᵒᵖ).obj I) := by rfl

/-- On every discrete (constant) simplicial set `(Functor.const _).obj I`, Kan's transformation
`toEx.app` is an isomorphism. -/
instance instIsIsoToExConst (I : Type u) :
    IsIso (toEx.app ((Functor.const SimplexCategoryᵒᵖ).obj I)) := by
  rw [← constExIso_hom I]
  infer_instance

/-- Bundled connected-components equivalence `π₀ X ≃ π₀ (ex.obj X)` induced by `toEx.app X`. -/
noncomputable def π₀ExEquiv (X : SSet.{u}) : π₀ X ≃ π₀ (ex.obj X) where
  toFun := mapπ₀ (toEx.app X)
  invFun := homConstEquiv (π₀ X) (ex.obj X) (ex.map (toπ₀ X) ≫ (constExIso (π₀ X)).inv)
  left_inv :=
    have hext : toEx.app X ≫ ex.map (toπ₀ X) ≫ (constExIso (π₀ X)).inv = toπ₀ X := by
      rw [← toEx.naturality_assoc, CategoryTheory.Functor.id_map, ← constExIso_hom,
        Iso.hom_inv_id, Category.comp_id]
    π₀.rec fun x ↦ by
      rw [mapπ₀_mk, homConstEquiv_apply_mk]
      simpa using ConcreteCategory.congr_hom (congr_app hext (op ⦋0⦌)) x
  right_inv :=
    have hext : toEx.app X ≫ ex.map (toπ₀ X) ≫ (constExIso (π₀ X)).inv = toπ₀ X := by
      rw [← toEx.naturality_assoc, CategoryTheory.Functor.id_map, ← constExIso_hom,
        Iso.hom_inv_id, Category.comp_id]
    π₀.rec fun u ↦ by
      obtain ⟨x, rfl⟩ := (bijective_toEx_app_zero X).2 u
      rw [homConstEquiv_apply_mk]
      have hx : (ex.map (toπ₀ X) ≫ (constExIso (π₀ X)).inv).app (op ⦋0⦌)
          ((toEx.app X).app (op ⦋0⦌) x) = π₀.mk x := by
        simpa using ConcreteCategory.congr_hom (congr_app hext (op ⦋0⦌)) x
      rw [hx, mapπ₀_mk]

/-- Kan's embedding `toEx.app X : X ⟶ ex.obj X` induces a bijection on connected components `π₀`
for every simplicial set `X`. -/
theorem bijective_mapπ₀_toEx (X : SSet.{u}) :
    Function.Bijective (mapπ₀ (toEx.app X)) :=
  (π₀ExEquiv X).bijective

/-- Forward evaluation of `π₀ExEquiv X` as `mapπ₀ (toEx.app X)`. -/
@[simp, grind =] lemma π₀ExEquiv_apply (X : SSet.{u}) (c : π₀ X) :
    π₀ExEquiv X c = mapπ₀ (toEx.app X) c := rfl

/-- Applying `(π₀ExEquiv X).symm` to the image of a vertex `x` under `toEx.app X` recovers
`π₀.mk x`. -/
@[simp, grind =] lemma π₀ExEquiv_symm_mk_toEx (X : SSet.{u}) (x : X _⦋0⦌) :
    dsimp% (π₀ExEquiv X).symm (π₀.mk ((toEx.app X).app (op ⦋0⦌) x)) = π₀.mk x := by
  rw [← mapπ₀_mk, ← π₀ExEquiv_apply, Equiv.symm_apply_apply]

/-- Naturality of `π₀ExEquiv` with respect to morphisms `f : X ⟶ Y` in `SSet`. -/
lemma π₀ExEquiv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (c : π₀ X) :
    mapπ₀ (ex.map f) (π₀ExEquiv X c) = π₀ExEquiv Y (mapπ₀ f c) := by
  rw [π₀ExEquiv_apply, π₀ExEquiv_apply, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply,
    ← toEx.naturality f, CategoryTheory.Functor.id_map]

/-- For every simplicial set `X`, `ex.obj X` is nonempty if and only if `X` is nonempty. -/
@[simp, grind =] lemma nonempty_ex_obj_iff (X : SSet.{u}) : (ex.obj X).Nonempty ↔ X.Nonempty :=
  ⟨fun ⟨u⟩ ↦ ⟨(toExZeroEquiv X).symm u⟩, fun ⟨x⟩ ↦ ⟨toExZeroEquiv X x⟩⟩

/-- Kan's extension functor `ex` preserves nonemptiness of simplicial sets. -/
instance instNonemptyExObj (X : SSet.{u}) [X.Nonempty] : (ex.obj X).Nonempty :=
  (nonempty_ex_obj_iff X).2 ‹_›

/-- Kan's extension functor `ex` preserves nontriviality of connected components `π₀`. -/
instance instNontrivialπ₀ExObj (X : SSet.{u}) [Nontrivial (π₀ X)] :
    Nontrivial (π₀ (ex.obj X)) :=
  (π₀ExEquiv X).injective.nontrivial

private lemma isPreconnected_ex_obj_iff (X : SSet.{u}) :
    (ex.obj X).IsPreconnected ↔ X.IsPreconnected :=
  (π₀ExEquiv X).symm.subsingleton_congr

/-- For every simplicial set `X`, `ex.obj X` is connected if and only if `X` is connected. -/
@[simp, grind =] lemma isConnected_ex_obj_iff (X : SSet.{u}) :
    (ex.obj X).IsConnected ↔ X.IsConnected := by
  rw [isConnected_iff, isConnected_iff, isPreconnected_ex_obj_iff, nonempty_ex_obj_iff]

end ExProperties

section ExStdSimplex

/-- Explicit equivalence identifying `m`-simplices of `ex.obj Δ[n]` (in any universe `u`) with
order-preserving maps `NonemptyFiniteChains (Fin (m + 1)) →o Fin (n + 1)`. -/
@[no_expose] noncomputable def exStdSimplexEquiv (m n : ℕ) :
    (ex.obj (Δ[n] : SSet.{u})) _⦋m⦌ ≃
      (NonemptyFiniteChains (Fin (m + 1)) →o Fin (n + 1)) :=
  let P := NonemptyFiniteChains (ULift.{u} (Fin (m + 1)))
  let Q := ULift.{u} (Fin (n + 1))
  let eNerve : (nerve P ⟶ nerve Q) ≃ (P →o Q) :=
    (nerveFunctor.fullyfaithful.homEquiv (X := Cat.of P) (Y := Cat.of Q)).symm.trans
      ((Cat.Hom.equivFunctor (Cat.of P) (Cat.of Q)).trans
        (OrderHom.equivFunctor (X := P) (Y := Q)).symm)
  (exObjEquiv (Δ[n] : SSet.{u}) m).trans <|
    (Iso.homCongr (Iso.refl _) (stdSimplex.isoNerve n)).trans <|
      eNerve.trans <|
        OrderIso.arrowCongr
          (NonemptyFiniteChains.orderIsoCongr
            (ULift.orderIso : ULift.{u} (Fin (m + 1)) ≃o Fin (m + 1)))
          (ULift.orderIso : ULift.{u} (Fin (n + 1)) ≃o Fin (n + 1))

/-- Every simplex set `Δ[n] _⦋m⦌` of a standard simplex is finite (`Fintype`). -/
instance instFintypeStdSimplexObj (m n : ℕ) : Fintype ((Δ[n] : SSet.{u}) _⦋m⦌) :=
  Fintype.ofEquiv (Fin (m + 1) →o Fin (n + 1))
    ((stdSimplex.objEquiv (n := ⦋n⦌) (m := op ⦋m⦌)).trans SimplexCategory.homEquivOrderHom).symm

/-- Every simplex set `(ex.obj Δ[n]) _⦋m⦌` of Kan's extension of a standard simplex is finite
(`Fintype`). -/
noncomputable instance instFintypeExStdSimplexObj (m n : ℕ) :
    Fintype ((ex.obj (Δ[n] : SSet.{u})) _⦋m⦌) :=
  Fintype.ofEquiv (NonemptyFiniteChains (Fin (m + 1)) →o Fin (n + 1))
    (exStdSimplexEquiv m n).symm

private lemma card_fin2_orderHom : Fintype.card (Fin 2 →o Fin 2) = 3 := by decide

private lemma card_chains_fin2_orderHom :
    Fintype.card (NonemptyFiniteChains (Fin 2) →o Fin 2) = 5 := by decide

/-- The standard `1`-simplex `Δ[1]` has exactly `3` simplices in degree `1`. -/
@[simp] theorem card_stdSimplex_one_one : Fintype.card ((Δ[1] : SSet.{u}) _⦋1⦌) = 3 := by
  rw [Fintype.card_congr
    ((stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).trans SimplexCategory.homEquivOrderHom)]
  exact card_fin2_orderHom

/-- Kan's extension `ex.obj Δ[1]` has exactly `5` simplices in degree `1`, corresponding to the
`5` order-preserving maps `NonemptyFiniteChains (Fin 2) →o Fin 2`. -/
@[simp] theorem card_ex_stdSimplex_one_one :
    Fintype.card ((ex.obj (Δ[1] : SSet.{u})) _⦋1⦌) = 5 := by
  rw [Fintype.card_congr (exStdSimplexEquiv.{u} 1 1)]
  exact card_chains_fin2_orderHom

/-- Nontriviality of `1`-simplices of `ex.obj Δ[1]`. -/
instance instNontrivialExStdSimplexOneOne :
    Nontrivial ((ex.obj (Δ[1] : SSet.{u})) _⦋1⦌) := by
  apply Fintype.one_lt_card_iff_nontrivial.1
  rw [card_ex_stdSimplex_one_one]
  omega

/-- Kan's embedding `toEx.app Δ[1] : Δ[1] ⟶ ex.obj Δ[1]` is not an isomorphism (`3 ≠ 5` in
degree `1`). -/
theorem not_isIso_toEx_stdSimplex_one : ¬ IsIso (toEx.app (Δ[1] : SSet.{u})) := by
  intro hiso
  let f₁ : (Δ[1] : SSet.{u}) _⦋1⦌ → (ex.obj (Δ[1] : SSet.{u})) _⦋1⦌ :=
    (toEx.app (Δ[1] : SSet.{u})).app (op ⦋1⦌)
  have hbij : Function.Bijective f₁ :=
    (ConcreteCategory.isIso_iff_bijective ((toEx.app (Δ[1] : SSet.{u})).app (op ⦋1⦌))).1
      inferInstance
  have hcard := Fintype.card_of_bijective hbij
  rw [card_stdSimplex_one_one, card_ex_stdSimplex_one_one] at hcard
  omega

end ExStdSimplex

section ExInftyProperties

/-- Every iterate `exIter k` (`Ex^k`) preserves all limits of any size. -/
noncomputable instance instPreservesLimitsOfSizeExIter (k : ℕ) :
    PreservesLimitsOfSize.{w', w} (exIter.{u} k) := by
  induction k with
  | zero => dsimp [exIter]; infer_instance
  | succ k ih => dsimp [exIter]; infer_instance

/-- The flipped sequential tower `exTower.flip : SSet.{u} ⥤ (ℕ ⥤ SSet.{u})` preserves all limits
because each evaluation `exIter k` preserves all limits. -/
noncomputable instance instPreservesLimitsOfSizeExTowerFlip :
    PreservesLimitsOfSize.{w', w} exTower.{u}.flip :=
  preservesLimits_of_evaluation exTower.{u}.flip fun k ↦
    preservesLimits_of_natIso (Iso.refl (exIter k))

/-- Filtered sequential colimits `colim : (ℕ ⥤ SSet.{u}) ⥤ SSet.{u}` preserve all finite limits. -/
noncomputable instance instPreservesFiniteLimitsColimNatSSet :
    PreservesFiniteLimits (colim : (ℕ ⥤ SSet.{u}) ⥤ SSet.{u}) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  infer_instance

/-- Kan's sequential colimit functor `Ex^∞` preserves all finite limits. -/
noncomputable instance instPreservesFiniteLimitsExInfty :
    PreservesFiniteLimits exInfty.{u} := by
  have : PreservesFiniteLimits exTower.{u}.flip := ⟨fun _ _ _ ↦ inferInstance⟩
  exact preservesFiniteLimits_of_natIso exInftyIsoFlipCompColim.symm

/-- Kan's sequential colimit functor `Ex^∞` preserves all monomorphisms. -/
noncomputable instance instPreservesMonomorphismsExInfty : exInfty.{u}.PreservesMonomorphisms :=
  inferInstance

/-- Explicit theorem form of monomorphism preservation by `SSet.exInfty`. -/
theorem mono_exInfty_map {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] : Mono (exInfty.map f) :=
  exInfty.map_mono f

/-- Every stage colimit leg `(exIterToExInfty k).app X : (exIter k).obj X ⟶ exInfty.obj X` is
degreewise injective. -/
theorem injective_exIterToExInfty_app_app (k : ℕ) (X : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Function.Injective (((exIterToExInfty k).app X).app m) := by
  let evalX := (CategoryTheory.evaluation (SSet.{u}) (SSet.{u})).obj X
  let evalm := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj m
  let hc := isColimitOfPreserves (evalX ⋙ evalm) (colimit.isColimit exTower.{u})
  refine isColimit_app_injective_of_injective_succ hc (fun j ↦ ?_) k
  change Function.Injective (((exTower.{u}.map (homOfLE (Nat.le_add_right j 1))).app X).app m)
  rw [exTower_map_succ]
  exact injective_toEx_app_app ((exIter j).obj X) m

/-- In every simplex degree, `(toExInfty.app X).app m` is injective. -/
theorem injective_toExInfty_app_app (X : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((toExInfty.app X).app m) :=
  injective_exIterToExInfty_app_app 0 X m

/-- Every stage colimit leg `(exIterToExInfty k).app X` is a monomorphism in `SSet`. -/
instance instMonoExIterToExInftyApp (k : ℕ) (X : SSet.{u}) :
    Mono ((exIterToExInfty k).app X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  exact injective_exIterToExInfty_app_app k X m

/-- Kan's sequential embedding `toExInfty.app X : X ⟶ exInfty.obj X` is a monomorphism. -/
instance instMonoToExInftyApp (X : SSet.{u}) : Mono (toExInfty.app X) :=
  instMonoExIterToExInftyApp 0 X

/-- Every stage colimit leg `(exIterToExInfty k).app X` is bijective in degree `0`. -/
theorem bijective_exIterToExInfty_app_zero (k : ℕ) (X : SSet.{u}) :
    Function.Bijective (((exIterToExInfty k).app X).app (op ⦋0⦌)) := by
  let evalX := (CategoryTheory.evaluation (SSet.{u}) (SSet.{u})).obj X
  let eval0 := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
  let hc := isColimitOfPreserves (evalX ⋙ eval0) (colimit.isColimit exTower.{u})
  refine isColimit_app_bijective_of_bijective_succ hc (fun j ↦ ?_) k
  change Function.Bijective
    (((exTower.{u}.map (homOfLE (Nat.le_add_right j 1))).app X).app (op ⦋0⦌))
  rw [exTower_map_succ]
  exact bijective_toEx_app_zero ((exIter j).obj X)

/-- In degree `0`, `toExInfty.app X : X _⦋0⦌ → (exInfty.obj X) _⦋0⦌` is bijective for every
simplicial set `X`. -/
theorem bijective_toExInfty_app_zero (X : SSet.{u}) :
    Function.Bijective ((toExInfty.app X).app (op ⦋0⦌)) :=
  bijective_exIterToExInfty_app_zero 0 X

/-- Bundled degree-`0` equivalence `X _⦋0⦌ ≃ (exInfty.obj X) _⦋0⦌` induced by `toExInfty.app X`. -/
noncomputable def toExInftyZeroEquiv (X : SSet.{u}) : X _⦋0⦌ ≃ (exInfty.obj X) _⦋0⦌ :=
  Equiv.ofBijective ((toExInfty.app X).app (op ⦋0⦌)) (bijective_toExInfty_app_zero X)

/-- Forward evaluation of `toExInftyZeroEquiv X` as `(toExInfty.app X).app (op ⦋0⦌)`. -/
@[simp, grind =] lemma toExInftyZeroEquiv_apply (X : SSet.{u}) (x : X _⦋0⦌) :
    toExInftyZeroEquiv X x = (toExInfty.app X).app (op ⦋0⦌) x := rfl

/-- Applying `(toExInftyZeroEquiv X).symm` to `(toExInfty.app X).app (op ⦋0⦌) x` recovers `x`. -/
@[simp, grind =] lemma toExInftyZeroEquiv_symm_toExInfty_app (X : SSet.{u}) (x : X _⦋0⦌) :
    dsimp% (toExInftyZeroEquiv X).symm ((toExInfty.app X).app (op ⦋0⦌) x) = x :=
  (toExInftyZeroEquiv X).symm_apply_apply x

/-- Adjunction `π₀Functor ⊣ Functor.const SimplexCategoryᵒᵖ` exhibiting connected components `π₀`
as left adjoint to the discrete simplicial set functor. -/
@[no_expose] noncomputable def π₀ConstAdjunction :
    π₀Functor.{u} ⊣ Functor.const SimplexCategoryᵒᵖ :=
  (SimplicialObject.piZeroConstAdj (Type u)).ofNatIsoLeft π₀FunctorIsoPiZero.symm

/-- As left adjoint to `Functor.const`, `π₀Functor` is a left adjoint and preserves all colimits. -/
noncomputable instance instIsLeftAdjointπ₀Functor : π₀Functor.{u}.IsLeftAdjoint :=
  π₀ConstAdjunction.isLeftAdjoint

/-- Every stage colimit leg `(exIterToExInfty k).app X` induces a bijection on `π₀`. -/
theorem bijective_mapπ₀_exIterToExInfty (k : ℕ) (X : SSet.{u}) :
    Function.Bijective (mapπ₀ ((exIterToExInfty k).app X)) := by
  let evalX := (CategoryTheory.evaluation (SSet.{u}) (SSet.{u})).obj X
  let hc := isColimitOfPreserves (evalX ⋙ π₀Functor.{u}) (colimit.isColimit exTower.{u})
  refine isColimit_app_bijective_of_bijective_succ hc (fun j ↦ ?_) k
  change Function.Bijective (mapπ₀ ((exTower.{u}.map (homOfLE (Nat.le_add_right j 1))).app X))
  rw [exTower_map_succ]
  exact bijective_mapπ₀_toEx ((exIter j).obj X)

/-- Kan's sequential embedding `toExInfty.app X : X ⟶ exInfty.obj X` induces a bijection on
connected components `π₀` for every simplicial set `X`. -/
theorem bijective_mapπ₀_toExInfty (X : SSet.{u}) :
    Function.Bijective (mapπ₀ (toExInfty.app X)) :=
  bijective_mapπ₀_exIterToExInfty 0 X

/-- Bundled connected-components equivalence `π₀ X ≃ π₀ (exInfty.obj X)` induced by
`toExInfty.app X`. -/
noncomputable def π₀ExInftyEquiv (X : SSet.{u}) : π₀ X ≃ π₀ (exInfty.obj X) :=
  Equiv.ofBijective (mapπ₀ (toExInfty.app X)) (bijective_mapπ₀_toExInfty X)

/-- Forward evaluation of `π₀ExInftyEquiv X` as `mapπ₀ (toExInfty.app X)`. -/
@[simp, grind =] lemma π₀ExInftyEquiv_apply (X : SSet.{u}) (c : π₀ X) :
    π₀ExInftyEquiv X c = mapπ₀ (toExInfty.app X) c := rfl

/-- Applying `(π₀ExInftyEquiv X).symm` to the image of `x` under `toExInfty.app X` recovers
`π₀.mk x`. -/
@[simp, grind =] lemma π₀ExInftyEquiv_symm_mk_toExInfty (X : SSet.{u}) (x : X _⦋0⦌) :
    dsimp% (π₀ExInftyEquiv X).symm (π₀.mk ((toExInfty.app X).app (op ⦋0⦌) x)) = π₀.mk x := by
  rw [← mapπ₀_mk, ← π₀ExInftyEquiv_apply, Equiv.symm_apply_apply]

/-- Naturality of `π₀ExInftyEquiv` with respect to morphisms `f : X ⟶ Y` in `SSet`. -/
lemma π₀ExInftyEquiv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (c : π₀ X) :
    mapπ₀ (exInfty.map f) (π₀ExInftyEquiv X c) = π₀ExInftyEquiv Y (mapπ₀ f c) := by
  rw [π₀ExInftyEquiv_apply, π₀ExInftyEquiv_apply, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply,
    ← toExInfty.naturality f, CategoryTheory.Functor.id_map]

/-- For every simplicial set `X`, `exInfty.obj X` is nonempty if and only if `X` is nonempty. -/
@[simp, grind =] lemma nonempty_exInfty_obj_iff (X : SSet.{u}) :
    (exInfty.obj X).Nonempty ↔ X.Nonempty :=
  ⟨fun ⟨u⟩ ↦ ⟨(toExInftyZeroEquiv X).symm u⟩, fun ⟨x⟩ ↦ ⟨toExInftyZeroEquiv X x⟩⟩

/-- Kan's sequential colimit functor `exInfty` preserves nonemptiness of simplicial sets. -/
instance instNonemptyExInftyObj (X : SSet.{u}) [X.Nonempty] : (exInfty.obj X).Nonempty :=
  (nonempty_exInfty_obj_iff X).2 ‹_›

/-- Kan's sequential colimit functor `exInfty` preserves nontriviality of connected components
`π₀`. -/
instance instNontrivialπ₀ExInftyObj (X : SSet.{u}) [Nontrivial (π₀ X)] :
    Nontrivial (π₀ (exInfty.obj X)) :=
  (π₀ExInftyEquiv X).injective.nontrivial

private lemma isPreconnected_exInfty_obj_iff (X : SSet.{u}) :
    (exInfty.obj X).IsPreconnected ↔ X.IsPreconnected :=
  (π₀ExInftyEquiv X).symm.subsingleton_congr

/-- For every simplicial set `X`, `exInfty.obj X` is connected if and only if `X` is connected. -/
@[simp, grind =] lemma isConnected_exInfty_obj_iff (X : SSet.{u}) :
    (exInfty.obj X).IsConnected ↔ X.IsConnected := by
  rw [isConnected_iff, isConnected_iff, isPreconnected_exInfty_obj_iff, nonempty_exInfty_obj_iff]

/-- Every transition `(exIterStep k).app` on a discrete simplicial set `(Functor.const _).obj I` is
an isomorphism. -/
instance instIsIsoExIterStepConst (k : ℕ) (I : Type u) :
    IsIso ((exIterStep k).app ((Functor.const SimplexCategoryᵒᵖ).obj I)) := by
  have hIso : Nonempty ((exIter k).obj ((Functor.const SimplexCategoryᵒᵖ).obj I) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj I) := by
    induction k with
    | zero => exact ⟨Iso.refl _⟩
    | succ k ih =>
      obtain ⟨ek⟩ := ih
      exact ⟨ex.mapIso ek ≪≫ (constExIso I).symm⟩
  obtain ⟨e⟩ := hIso
  change IsIso (toEx.app ((exIter k).obj ((Functor.const SimplexCategoryᵒᵖ).obj I)))
  have hnat := toEx.naturality e.hom
  rw [CategoryTheory.Functor.id_map] at hnat
  have hiso : IsIso (toEx.app ((exIter k).obj ((Functor.const SimplexCategoryᵒᵖ).obj I)) ≫
      ex.map e.hom) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (ex.map e.hom)

/-- On every discrete (constant) simplicial set `(Functor.const _).obj I`, Kan's sequential
embedding `toExInfty.app` is an isomorphism. -/
instance instIsIsoToExInftyConst (I : Type u) :
    IsIso (toExInfty.app ((Functor.const SimplexCategoryᵒᵖ).obj I)) := by
  let C := (Functor.const SimplexCategoryᵒᵖ).obj I
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  let evalC := (CategoryTheory.evaluation (SSet.{u}) (SSet.{u})).obj C
  let evaln := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)
  let hc := isColimitOfPreserves (evalC ⋙ evaln) (colimit.isColimit exTower.{u})
  refine isColimit_app_bijective_of_bijective_succ hc (fun j ↦ ?_) 0
  change Function.Bijective
    (((exTower.{u}.map (homOfLE (Nat.le_add_right j 1))).app C).app (op ⦋n⦌))
  rw [exTower_map_succ]
  exact (ConcreteCategory.isIso_iff_bijective
    (((exIterStep j).app C).app (op ⦋n⦌))).1 inferInstance

/-- Canonical isomorphism `(Functor.const _).obj I ≅ exInfty.obj ((Functor.const _).obj I)` given by
`toExInfty.app` on any discrete simplicial set. -/
noncomputable def constExInftyIso (I : Type u) :
    (Functor.const SimplexCategoryᵒᵖ).obj I ≅
      exInfty.obj ((Functor.const SimplexCategoryᵒᵖ).obj I) :=
  asIso (toExInfty.app ((Functor.const SimplexCategoryᵒᵖ).obj I))

/-- The forward morphism `(constExInftyIso I).hom` is `toExInfty.app ((Functor.const _).obj I)`. -/
@[simp] lemma constExInftyIso_hom (I : Type u) :
    (constExInftyIso I).hom = toExInfty.app ((Functor.const SimplexCategoryᵒᵖ).obj I) := rfl

/-- Kan's sequential embedding `toExInfty.app Δ[1] : Δ[1] ⟶ exInfty.obj Δ[1]` is not an
isomorphism: if it were, monomorphicity of `(exIterToExInfty 1).app Δ[1]` in
`toEx.app Δ[1] ≫ (exIterToExInfty 1).app Δ[1] = toExInfty.app Δ[1]` would force `toEx.app Δ[1]` to
be an isomorphism. -/
theorem not_isIso_toExInfty_stdSimplex_one : ¬ IsIso (toExInfty.app (Δ[1] : SSet.{u})) := by
  intro hiso
  let f : (Δ[1] : SSet.{u}) ⟶ ex.obj (Δ[1] : SSet.{u}) := toEx.app (Δ[1] : SSet.{u})
  let g : ex.obj (Δ[1] : SSet.{u}) ⟶ exInfty.obj (Δ[1] : SSet.{u}) :=
    (exIterToExInfty 1).app (Δ[1] : SSet.{u})
  have hg : Mono g := instMonoExIterToExInftyApp 1 (Δ[1] : SSet.{u})
  have hfg : IsIso (f ≫ g) := by
    change IsIso (toEx.app Δ[1] ≫ (exIterToExInfty 1).app Δ[1])
    rwa [toEx_app_exIterToExInfty_one_app]
  have : IsSplitEpi g := .mk' ⟨inv (f ≫ g) ≫ f, by simp⟩
  have : IsIso g := isIso_of_mono_of_isSplitEpi g
  exact not_isIso_toEx_stdSimplex_one (IsIso.of_isIso_comp_right f g)

/-- Nontriviality witness: `ex` and `exInfty` separate discrete simplicial sets (where `toEx` and
`toExInfty` are isomorphisms while preserving nontrivial `π₀`) from `Δ[1]` (where `toEx` and
`toExInfty` are monomorphisms with nontrivial `1`-simplices that are not isomorphisms). -/
theorem exists_nontrivial_ex_and_exInfty_separation :
    (Nontrivial (π₀ (ex.obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool))) ∧
      Nontrivial (π₀ (exInfty.obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool))) ∧
      IsIso (toEx.app ((Functor.const SimplexCategoryᵒᵖ).obj Bool)) ∧
      IsIso (toExInfty.app ((Functor.const SimplexCategoryᵒᵖ).obj Bool))) ∧
    (Nontrivial ((ex.obj (Δ[1] : SSet.{0})) _⦋1⦌) ∧
      Mono (toEx.app (Δ[1] : SSet.{0})) ∧
      Mono (toExInfty.app (Δ[1] : SSet.{0})) ∧
      ¬ IsIso (toEx.app (Δ[1] : SSet.{0})) ∧
      ¬ IsIso (toExInfty.app (Δ[1] : SSet.{0}))) := by
  have hbool : Nontrivial (π₀ ((Functor.const SimplexCategoryᵒᵖ).obj Bool)) :=
    (constπ₀Equiv Bool).symm.injective.nontrivial
  exact ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance,
      not_isIso_toEx_stdSimplex_one, not_isIso_toExInfty_stdSimplex_one⟩⟩

end ExInftyProperties

end SSet
