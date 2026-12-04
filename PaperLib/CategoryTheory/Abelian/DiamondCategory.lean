module

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Diamond Categories, Epimorphism Quotient Posets, and the Categorical Moment Problem

Develops outgoing epimorphism quotient posets, Sawin--Wood diamond categories, permanence under
equivalences, Cartesian products, and structured objects, and Rota--Möbius moment uniqueness under
standard Lean axioms.

- Literature: Will Sawin and Melanie Matchett Wood, *The moment problem for random objects in a
  category*, Invent. Math. **237** (2024), 349--440; companion spec.
- `\label{def:dc-epi-quotient}`: `CategoryTheory.EpiOut`, `CategoryTheory.EpiQuotient`,
  `CategoryTheory.EpiQuotient.mk`, `CategoryTheory.EpiQuotient.TargetIso`.
- `\label{prop:dc-epi-quotient-properties}`: `CategoryTheory.isIso_of_epi_endomorphism`,
  `CategoryTheory.epiSubtypeEquivTargetIsoProdAut`, `CategoryTheory.natCard_epi_eq_mul_aut`,
  `CategoryTheory.EpiQuotient.iicOrderIso`, `CategoryTheory.EpiQuotient.iccOrderIso`,
  `CategoryTheory.EpiQuotient.mu_comp_eq_mu_top`.
- `\label{def:dc-diamond-category}`: `CategoryTheory.IsDiamondCategory`,
  `CategoryTheory.IsoClass`, `CategoryTheory.isoClassMk`, `CategoryTheory.isoClassRep`,
  `CategoryTheory.IsDiamondCategory.latticeIcc`, `CategoryTheory.IsDiamondCategory.of_equivalence`.
- `\label{prop:dc-product-diamond}`: `CategoryTheory.Prod.epi_iff`,
  `CategoryTheory.epiQuotientProdOrderIso`, `CategoryTheory.IsDiamondCategory.prod`.
- `\label{prop:dc-structured-diamond}`: `CategoryTheory.StructuredObj`,
  `CategoryTheory.StructuredObj.equivElements`, `CategoryTheory.StructuredObj.epi_iff`,
  `CategoryTheory.StructuredObj.epiQuotientOrderIso`,
  `CategoryTheory.StructuredObj.isDiamondCategory`.
- `\label{def:dc-moments-well-behaved}`: `CategoryTheory.epiCount`, `CategoryTheory.autCard`,
  `CategoryTheory.MomentFunction`, `CategoryTheory.HasMoments`, `CategoryTheory.momentOf`,
  `CategoryTheory.absMuSum`, `CategoryTheory.signedMuSum`,
  `CategoryTheory.MomentFunction.IsWellBehaved`.
- `\label{prop:dc-product-structured-moments}`: `CategoryTheory.isoClassProdEquiv`,
  `CategoryTheory.HasMoments.prod`, `CategoryTheory.momentOf_prod`,
  `CategoryTheory.MomentFunction.IsWellBehaved.of_equivalence`,
  `CategoryTheory.MomentFunction.isWellBehaved_comp_isoClassEquiv_iff`,
  `CategoryTheory.MomentFunction.IsWellBehaved.prod`,
  `CategoryTheory.StructuredObj.pushforwardMoment`,
  `CategoryTheory.StructuredObj.isWellBehaved_iff_pushforwardMoment`.
- `\label{thm:dc-moment-uniqueness}`: `CategoryTheory.summable_signedMuSum_mul_momentOf`,
  `CategoryTheory.moment_inversion_eq`, `CategoryTheory.eq_of_momentOf_eq_of_isWellBehaved`,
  `CategoryTheory.PMF.eq_of_momentOf_eq_of_isWellBehaved`,
  `CategoryTheory.Discrete.instIsDiamondCategory`,
  `CategoryTheory.Lattice.instIsDiamondCategoryOfFinite`,
  `CategoryTheory.natCard_epiQuotient_bool_false`.

## Formalization notes

None.
-/

public section
namespace CategoryTheory
universe w v v₁ v₂ u u₁ u₂

/-! ### 1. Outgoing epimorphisms and quotient posets -/

section EpiQuotient
variable {C : Type u} [Category.{v, u} C]

/-- An outgoing epimorphism from `X : C`, bundling target, morphism, and `Epi` witness. -/
structure EpiOut (X : C) : Type (max u v) where
  /-- The target object of the outgoing epimorphism. -/
  target : C
  /-- The underlying morphism out of `X`. -/
  hom : X ⟶ target
  /-- Witness that `hom` is an epimorphism. -/
  [epi : Epi hom]
attribute [instance] EpiOut.epi

namespace EpiOut
/-- The identity morphism on `X` as an outgoing epimorphism. -/
abbrev id (X : C) : EpiOut X := ⟨X, 𝟙 X⟩
/-- Composition of `q : EpiOut X` with `g : EpiOut q.target`. -/
abbrev comp {X : C} (q : EpiOut X) (g : EpiOut q.target) : EpiOut X := ⟨g.target, q.hom ≫ g.hom⟩
/-- Factorization preorder on `EpiOut X`: `q₁ ≤ q₂` when `q₁.hom` factors through `q₂.hom`. -/
instance instPreorder (X : C) : Preorder (EpiOut X) where
  le q₁ q₂ := ∃ h : q₂.target ⟶ q₁.target, q₂.hom ≫ h = q₁.hom
  le_refl q := ⟨𝟙 q.target, Category.comp_id q.hom⟩
  le_trans _ _ _ := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ ≫ h₁, by rw [← Category.assoc, hh₂, hh₁]⟩
@[simp] theorem le_iff {X : C} {q₁ q₂ : EpiOut X} :
    q₁ ≤ q₂ ↔ ∃ h : q₂.target ⟶ q₁.target, q₂.hom ≫ h = q₁.hom := Iff.rfl
theorem epi_of_fac {X : C} {q₁ q₂ : EpiOut X} {h : q₂.target ⟶ q₁.target}
    (hh : q₂.hom ≫ h = q₁.hom) : Epi h :=
  have : Epi (q₂.hom ≫ h) := hh.symm ▸ q₁.epi; epi_of_epi q₂.hom h
theorem existsUnique_of_le {X : C} {q₁ q₂ : EpiOut X} (h : q₁ ≤ q₂) :
    ∃! f : q₂.target ⟶ q₁.target, q₂.hom ≫ f = q₁.hom :=
  let ⟨f, hf⟩ := h; ⟨f, hf, fun _ hg ↦ (cancel_epi q₂.hom).mp (hg.trans hf.symm)⟩
theorem antisymmRel_iff {X : C} {q₁ q₂ : EpiOut X} :
    AntisymmRel (· ≤ ·) q₁ q₂ ↔ ∃ e : q₂.target ≅ q₁.target, q₂.hom ≫ e.hom = q₁.hom :=
  ⟨fun ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ ↦ ⟨⟨f, g,
      (cancel_epi q₂.hom).mp (by rw [← Category.assoc, hf, hg, Category.comp_id]),
      (cancel_epi q₁.hom).mp (by rw [← Category.assoc, hg, hf, Category.comp_id])⟩, hf⟩,
    fun ⟨e, he⟩ ↦ ⟨⟨e.hom, he⟩, ⟨e.inv, by rw [← he, Category.assoc, e.hom_inv_id,
      Category.comp_id]⟩⟩⟩
end EpiOut

/-- Poset of epimorphism quotients of `X`, defined as the antisymmetrization of `EpiOut X`. -/
abbrev EpiQuotient (X : C) : Type (max u v) := Antisymmetrization (EpiOut X) (· ≤ ·)

namespace EpiQuotient
/-- Quotient class of an outgoing epimorphism in `EpiQuotient X`. -/
def mk {X : C} (q : EpiOut X) : EpiQuotient X := toAntisymmetrization (· ≤ ·) q
theorem mk_def {X : C} (q : EpiOut X) : mk q = toAntisymmetrization (· ≤ ·) q := by rfl
/-- Quotient class of a bare epimorphism `f : X ⟶ Y` in `EpiQuotient X`. -/
def mkHom {X Y : C} (f : X ⟶ Y) [Epi f] : EpiQuotient X := mk ⟨Y, f⟩
theorem mkHom_def {X Y : C} (f : X ⟶ Y) [Epi f] : mkHom f = mk ⟨Y, f⟩ := by rfl
theorem ind {X : C} {p : EpiQuotient X → Prop} (h : ∀ q : EpiOut X, p (mk q))
    (Q : EpiQuotient X) : p Q := Quot.ind h Q
@[simp, grind =] theorem mk_le_mk_iff {X : C} {q₁ q₂ : EpiOut X} :
    mk q₁ ≤ mk q₂ ↔ q₁ ≤ q₂ := by rfl
@[simp, grind =] theorem mk_eq_mk_iff {X : C} {q₁ q₂ : EpiOut X} :
    mk q₁ = mk q₂ ↔ ∃ e : q₂.target ≅ q₁.target, q₂.hom ≫ e.hom = q₁.hom :=
  (toAntisymmetrization_eq (· ≤ ·) q₁ q₂).trans EpiOut.antisymmRel_iff
/-- Top element of `EpiQuotient X`, represented by the identity epimorphism `𝟙 X`. -/
instance instOrderTop (X : C) : OrderTop (EpiQuotient X) where
  top := mk (EpiOut.id X)
  le_top := ind fun q ↦ mk_le_mk_iff.mpr ⟨q.hom, Category.id_comp q.hom⟩
@[simp] theorem mk_id (X : C) : mk (EpiOut.id X) = ⊤ := by rfl
@[simp] theorem mkHom_id (X : C) : mkHom (𝟙 X) = ⊤ := by rfl
/-- Every finite epimorphism quotient poset is a locally finite order. -/
noncomputable instance instLocallyFiniteOrder {X : C} [Finite (EpiQuotient X)] :
    LocallyFiniteOrder (EpiQuotient X) := by
  classical
  let _ := Fintype.ofFinite (EpiQuotient X); exact Fintype.toLocallyFiniteOrder
/-- Predicate asserting that the target of `Q : EpiQuotient X` is isomorphic to `G`. -/
def TargetIso {X : C} (Q : EpiQuotient X) (G : C) : Prop :=
  Quotient.liftOn' Q (fun q : EpiOut X ↦ Nonempty (q.target ≅ G)) fun _ _ h ↦ propext <|
    let ⟨e, _⟩ := EpiOut.antisymmRel_iff.mp h; ⟨fun ⟨i⟩ ↦ ⟨e ≪≫ i⟩, fun ⟨i⟩ ↦ ⟨e.symm ≪≫ i⟩⟩
@[simp, grind =] theorem targetIso_mk_iff {X : C} (q : EpiOut X) (G : C) :
    (mk q).TargetIso G ↔ Nonempty (q.target ≅ G) := by rfl
@[simp, grind =] theorem targetIso_mkHom_iff {X Y : C} (f : X ⟶ Y) [Epi f] (G : C) :
    (mkHom f).TargetIso G ↔ Nonempty (Y ≅ G) := by rw [mkHom_def, targetIso_mk_iff]
@[simp, grind =] theorem targetIso_top_iff {X G : C} :
    (⊤ : EpiQuotient X).TargetIso G ↔ Nonempty (X ≅ G) := by rfl
theorem targetIso_iff_exists_hom {X : C} {Q : EpiQuotient X} {G : C} :
    Q.TargetIso G ↔ ∃ f : {f : X ⟶ G // Epi f}, @mkHom C _ X G f.1 f.2 = Q := by
  induction Q using ind with | h q =>
  exact ⟨fun ⟨e⟩ ↦ ⟨⟨q.hom ≫ e.hom, epi_comp _ _⟩, mk_eq_mk_iff.mpr ⟨e, rfl⟩⟩,
    fun ⟨_, hEq⟩ ↦ ⟨(mk_eq_mk_iff.mp hEq).choose⟩⟩
theorem TargetIso.congr_right {X G₁ G₂ : C} {Q : EpiQuotient X} (e : G₁ ≅ G₂)
    (h : Q.TargetIso G₁) : Q.TargetIso G₂ := by
  induction Q using ind with | h q => exact let ⟨i⟩ := h; ⟨i ≪≫ e⟩
/-- Isomorphic source objects have order-isomorphic epimorphism quotient posets. -/
def congrIso {X₁ X₂ : C} (e : X₁ ≅ X₂) : EpiQuotient X₁ ≃o EpiQuotient X₂ where
  toFun Q := Quotient.liftOn' Q (fun q ↦ mk ⟨q.target, e.inv ≫ q.hom⟩) fun _ _ h ↦
    let ⟨i, hi⟩ := EpiOut.antisymmRel_iff.mp h; mk_eq_mk_iff.mpr ⟨i, by rw [Category.assoc, hi]⟩
  invFun Q := Quotient.liftOn' Q (fun q ↦ mk ⟨q.target, e.hom ≫ q.hom⟩) fun _ _ h ↦
    let ⟨i, hi⟩ := EpiOut.antisymmRel_iff.mp h; mk_eq_mk_iff.mpr ⟨i, by rw [Category.assoc, hi]⟩
  left_inv := ind fun _ ↦ mk_eq_mk_iff.mpr ⟨Iso.refl _, by simp⟩
  right_inv := ind fun _ ↦ mk_eq_mk_iff.mpr ⟨Iso.refl _, by simp⟩
  map_rel_iff' := @fun Q₁ Q₂ ↦ by
    induction Q₁ using ind with | h _ => ?_; induction Q₂ using ind with | h _ => ?_
    simp only [mk_le_mk_iff, EpiOut.le_iff]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, by simpa [← Category.assoc] using congrArg (e.hom ≫ ·) hh⟩,
      fun ⟨h, hh⟩ ↦ ⟨h, by rw [Category.assoc, hh]⟩⟩
theorem congrIso_top {X₁ X₂ : C} (e : X₁ ≅ X₂) : congrIso e ⊤ = ⊤ :=
  mk_eq_mk_iff.mpr ⟨e.symm, by simp⟩
@[simp] theorem targetIso_congrIso_iff {X₁ X₂ : C} (e : X₁ ≅ X₂) (Q : EpiQuotient X₁) (G : C) :
    (congrIso e Q).TargetIso G ↔ Q.TargetIso G := by induction Q using ind with | h _ => rfl
end EpiQuotient
/-- In a category with finite `EpiQuotient X`, every epimorphic endomorphism of `X` is an iso. -/
theorem isIso_of_epi_endomorphism {X : C} [Finite (EpiQuotient X)] (f : X ⟶ X) [Epi f] :
    IsIso f := by
  let iter : ℕ → (X ⟶ X) := Nat.rec (𝟙 X) fun _ g ↦ g ≫ f
  have hEpi : ∀ n, Epi (iter n) :=
    Nat.rec (inferInstanceAs (Epi (𝟙 X))) fun _ ih ↦ @epi_comp C _ _ _ _ _ ih f _
  let seq : ℕ → EpiQuotient X := fun n ↦ @EpiQuotient.mkHom C _ X X (iter n) (hEpi n)
  have hAnti : Antitone seq := antitone_nat_of_succ_le fun _ ↦
    EpiQuotient.mk_le_mk_iff.mpr ⟨f, rfl⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  obtain ⟨g, hg⟩ := EpiQuotient.mk_le_mk_iff.mp (heq ▸ hAnti (Nat.succ_le_of_lt hlt))
  have hfg : f ≫ g = 𝟙 X := (@cancel_epi C _ _ _ _ (iter i) (hEpi i) _ _).mp
    (by simpa [iter, Category.assoc] using hg)
  exact ⟨⟨g, hfg, (cancel_epi f).mp (by rw [← Category.assoc, hfg, Category.id_comp,
    Category.comp_id])⟩⟩
/-- Equivalence `{f : X ⟶ G // Epi f} ≃ {Q : EpiQuotient X // Q.TargetIso G} × (G ≅ G)`. -/
noncomputable def epiSubtypeEquivTargetIsoProdAut (X G : C) :
    {f : X ⟶ G // Epi f} ≃ {Q : EpiQuotient X // Q.TargetIso G} × (G ≅ G) := by
  let base (Q : {Q : EpiQuotient X // Q.TargetIso G}) :=
    (EpiQuotient.targetIso_iff_exists_hom.mp Q.2).choose
  have hBaseMk (Q) : @EpiQuotient.mkHom C _ X G (base Q).1 (base Q).2 = Q.1 :=
    (EpiQuotient.targetIso_iff_exists_hom.mp Q.2).choose_spec
  let mkSub (f : {f : X ⟶ G // Epi f}) : {Q : EpiQuotient X // Q.TargetIso G} :=
    ⟨@EpiQuotient.mkHom C _ X G f.1 f.2,
      (@EpiQuotient.targetIso_mkHom_iff C _ X G f.1 f.2 G).mpr ⟨Iso.refl G⟩⟩
  have hFactor (f : {f : X ⟶ G // Epi f}) : ∃ σ : G ≅ G, (base (mkSub f)).1 ≫ σ.hom = f.1 :=
    EpiQuotient.mk_eq_mk_iff.mp (hBaseMk (mkSub f)).symm
  refine ⟨fun f ↦ (mkSub f, (hFactor f).choose),
    fun ⟨Q, σ⟩ ↦ ⟨(base Q).1 ≫ σ.hom, @epi_comp C _ _ _ _ _ (base Q).2 _ inferInstance⟩,
    fun f ↦ Subtype.ext (hFactor f).choose_spec, fun ⟨Q, σ⟩ ↦ ?_⟩
  let f' : {f : X ⟶ G // Epi f} :=
    ⟨(base Q).1 ≫ σ.hom, @epi_comp C _ _ _ _ _ (base Q).2 _ inferInstance⟩
  have hQ : mkSub f' = Q := Subtype.ext <| (EpiQuotient.mk_eq_mk_iff.mpr ⟨σ, rfl⟩).trans (hBaseMk Q)
  have : Epi (base Q).1 := (base Q).2
  exact Prod.ext hQ <| Iso.ext <| (cancel_epi (base Q).1).mp <|
    (congrArg (fun x ↦ (base x).1 ≫ (hFactor f').choose.hom) hQ.symm).trans (hFactor f').choose_spec
/-- Free `Aut G`-orbit counting identity for epimorphisms `X ⟶ G`. -/
theorem natCard_epi_eq_mul_aut (X G : C) :
    Nat.card {f : X ⟶ G // Epi f} =
      Nat.card {Q : EpiQuotient X // Q.TargetIso G} * Nat.card (G ≅ G) := by
  rw [Nat.card_congr (epiSubtypeEquivTargetIsoProdAut X G), Nat.card_prod]
private theorem mu_congr_decEq {α 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] (d₁ d₂ : DecidableEq α) (x y : α) :
    @IncidenceAlgebra.mu 𝕜 α _ _ _ _ d₁ x y = @IncidenceAlgebra.mu 𝕜 α _ _ _ _ d₂ x y := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _; rfl
private theorem mu_embed {α β 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β] (f : α ↪o β)
    (hmap : ∀ x y, (Finset.Ico x y).map f.toEmbedding = Finset.Ico (f x) (f y)) (x y : α) :
    IncidenceAlgebra.mu 𝕜 (f x) (f y) = IncidenceAlgebra.mu 𝕜 x y := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (f.injective.ne hxy),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy, ← hmap x y, Finset.sum_map]
      congr 1; exact Finset.sum_congr rfl fun z hz ↦ let ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
        ih _ (hn ▸ Finset.card_lt_card
          (Finset.Icc_ssubset_Icc_right (hxz.trans hzy.le) le_rfl hzy)) z rfl
private theorem mu_orderIso {α β 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [PartialOrder β] [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    (e : α ≃o β) (x y : α) : IncidenceAlgebra.mu 𝕜 (e x) (e y) = IncidenceAlgebra.mu 𝕜 x y :=
  mu_embed e.toOrderEmbedding (fun x y ↦ by
    ext b; simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, OrderIso.coe_toOrderEmbedding,
      Finset.mem_Ico]
    exact ⟨fun ⟨a, ⟨h₁, h₂⟩, ha⟩ ↦ ha ▸ ⟨e.map_rel_iff.mpr h₁, e.lt_iff_lt.mpr h₂⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨e.symm b, ⟨e.le_symm_apply.mpr h₁, e.symm_apply_lt.mpr h₂⟩,
        e.apply_symm_apply b⟩⟩) x y
private theorem mu_subtype_ordConnected {α 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] {U : Set α} [DecidablePred (· ∈ U)]
    (hU : U.OrdConnected) (x y : U) :
    IncidenceAlgebra.mu 𝕜 x y = IncidenceAlgebra.mu 𝕜 x.1 y.1 :=
  (mu_embed (OrderEmbedding.subtype (· ∈ U)) (fun a b ↦
    Finset.map_subtype_embedding_Ico (· ∈ U) a b fun _ _ _ haz hzb ha hb ↦
      hU.out ha hb ⟨haz, hzb⟩) x y).symm
namespace EpiQuotient
private def iicFwd {X : C} (q : EpiOut X) (G : EpiQuotient q.target) : Set.Iic (mk q) :=
  Quotient.liftOn' G (fun g ↦ ⟨mk (q.comp g), mk_le_mk_iff.mpr ⟨g.hom, rfl⟩⟩) fun _ _ h ↦
    let ⟨e, he⟩ := EpiOut.antisymmRel_iff.mp h
    Subtype.ext <| mk_eq_mk_iff.mpr ⟨e, by rw [Category.assoc, he]⟩
/-- Precomposition with `q : EpiOut X` identifies `Set.Iic (mk q)` with `EpiQuotient q.target`. -/
noncomputable def iicOrderIso {X : C} (q : EpiOut X) : Set.Iic (mk q) ≃o EpiQuotient q.target := by
  have hMap (G₁ G₂ : EpiQuotient q.target) : iicFwd q G₁ ≤ iicFwd q G₂ ↔ G₁ ≤ G₂ := by
    induction G₁ using ind with | h _ => ?_; induction G₂ using ind with | h _ => ?_
    change mk (q.comp _) ≤ mk (q.comp _) ↔ _; simp only [mk_le_mk_iff, EpiOut.le_iff]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, (cancel_epi q.hom).mp (by simpa [Category.assoc] using hh)⟩,
      fun ⟨h, hh⟩ ↦ ⟨h, by rw [Category.assoc, hh]⟩⟩
  refine (RelIso.mk (Equiv.ofBijective (iicFwd q)
    ⟨fun _ _ h ↦ le_antisymm ((hMap _ _).mp h.le) ((hMap _ _).mp h.ge), by
      rintro ⟨R, hR⟩; induction R using ind with | h r => ?_
      obtain ⟨f, hf⟩ := mk_le_mk_iff.mp hR; have : Epi f := EpiOut.epi_of_fac hf
      exact ⟨mkHom f, Subtype.ext <| mk_eq_mk_iff.mpr ⟨Iso.refl _,
        (Category.comp_id r.hom).trans hf.symm⟩⟩⟩) @hMap).symm
@[simp] theorem iicOrderIso_symm_apply_coe {X : C} (q : EpiOut X) (g : EpiOut q.target) :
    ((iicOrderIso q).symm (mk g)).1 = mk (q.comp g) := by rfl
@[simp] theorem iicOrderIso_top {X : C} (q : EpiOut X) :
    iicOrderIso q ⟨mk q, Set.mem_Iic.mpr le_rfl⟩ = ⊤ := by
  apply (iicOrderIso q).symm.injective; ext; rw [(iicOrderIso q).symm_apply_apply]
  change (mk q : EpiQuotient X) = ((iicOrderIso q).symm (mk (EpiOut.id q.target))).1
  rw [iicOrderIso_symm_apply_coe]; exact mk_eq_mk_iff.mpr ⟨Iso.refl _, by simp⟩
@[simp] theorem targetIso_iicOrderIso_symm_iff {X : C} (q : EpiOut X) (G : EpiQuotient q.target)
    (D : C) : ((iicOrderIso q).symm G).1.TargetIso D ↔ G.TargetIso D := by
  induction G using ind with | h g => rw [iicOrderIso_symm_apply_coe]; rfl
/-- Interval factorization order isomorphism `[mk (q.comp g), mk q] ≃o [mk g, ⊤]`. -/
noncomputable def iccOrderIso {X : C} (q : EpiOut X) (g : EpiOut q.target) :
    Set.Icc (mk (q.comp g)) (mk q) ≃o Set.Icc (mk g) (⊤ : EpiQuotient q.target) where
  toFun R := ⟨iicOrderIso q ⟨R.1, R.2.2⟩, by
    rw [← (iicOrderIso q).symm.map_rel_iff, Subtype.mk_le_mk, iicOrderIso_symm_apply_coe,
      (iicOrderIso q).symm_apply_apply]; exact R.2.1, le_top⟩
  invFun S := ⟨((iicOrderIso q).symm S.1).1, by
    have h1 : ((iicOrderIso q).symm (mk g)).1 ≤ ((iicOrderIso q).symm S.1).1 :=
      (iicOrderIso q).symm.monotone S.2.1
    rwa [iicOrderIso_symm_apply_coe] at h1, ((iicOrderIso q).symm S.1).2⟩
  left_inv R := Subtype.ext (by simp)
  right_inv S := Subtype.ext ((iicOrderIso q).apply_symm_apply S.1)
  map_rel_iff' := @fun _ _ ↦ (iicOrderIso q).map_rel_iff
theorem finite_of_epiOut {X : C} [Finite (EpiQuotient X)] (q : EpiOut X) :
    Finite (EpiQuotient q.target) := Finite.of_equiv (Set.Iic (mk q)) (iicOrderIso q).toEquiv
/-- Interval factorization invariance of `IncidenceAlgebra.mu` on epimorphism quotient posets. -/
theorem mu_comp_eq_mu_top {X : C} [Finite (EpiQuotient X)] (q : EpiOut X) (g : EpiOut q.target)
    [dX : DecidableEq (EpiQuotient X)] [dY : DecidableEq (EpiQuotient q.target)] :
    let _ : Finite (EpiQuotient q.target) := finite_of_epiOut q
    IncidenceAlgebra.mu ℝ (mk (q.comp g)) (mk q) =
      IncidenceAlgebra.mu ℝ (mk g) (⊤ : EpiQuotient q.target) := by
  classical
  let _ : Finite (EpiQuotient q.target) := finite_of_epiOut q; let _ := dX; let _ := dY
  let a : Set.Iic (mk q) := ⟨mk (q.comp g), mk_le_mk_iff.mpr ⟨g.hom, rfl⟩⟩
  let b : Set.Iic (mk q) := ⟨mk q, Set.mem_Iic.mpr le_rfl⟩
  have ha : iicOrderIso q a = mk g := (iicOrderIso q).symm.injective <| by
    rw [(iicOrderIso q).symm_apply_apply]; exact Subtype.ext (iicOrderIso_symm_apply_coe q g).symm
  have h2 := mu_orderIso (𝕜 := ℝ) (iicOrderIso q) a b; rw [ha, iicOrderIso_top] at h2
  exact (mu_subtype_ordConnected (𝕜 := ℝ) Set.ordConnected_Iic a b).symm.trans h2.symm
theorem mu_iicOrderIso_symm_eq_mu_top {X : C} [Finite (EpiQuotient X)] (q : EpiOut X)
    (G : EpiQuotient q.target) [DecidableEq (EpiQuotient X)]
    [DecidableEq (EpiQuotient q.target)] :
    let _ : Finite (EpiQuotient q.target) := finite_of_epiOut q
    IncidenceAlgebra.mu ℝ ((iicOrderIso q).symm G).1 (mk q) =
      IncidenceAlgebra.mu ℝ G (⊤ : EpiQuotient q.target) := by
  induction G using ind with | h g => rw [iicOrderIso_symm_apply_coe]; exact mu_comp_eq_mu_top q g
end EpiQuotient
end EpiQuotient

/-! ### 2. Diamond categories, equivalences, products, and structured objects -/

section DiamondCategory

/-- A category `C` is a *diamond category* (Sawin--Wood) if it is essentially small at universe
`0`, has finite hom-sets and finite `EpiQuotient X`, and every interval in `EpiQuotient X` has
binary least upper and greatest lower bounds. -/
class IsDiamondCategory (C : Type u) [Category.{v, u} C] : Prop where
  /-- Essential smallness of `C` at universe `0`. -/
  essSmall : EssentiallySmall.{0} C
  /-- Finiteness of every morphism type `X ⟶ Y`. -/
  finite_hom : ∀ X Y : C, Finite (X ⟶ Y)
  /-- Finiteness of the epimorphism quotient poset `EpiQuotient X` for every object `X`. -/
  finite_epiQuotient : ∀ X : C, Finite (EpiQuotient X)
  /-- Existence of binary least upper bounds inside every interval of `EpiQuotient X`. -/
  has_lub_Icc : ∀ {X : C} {Q₁ Q₂ : EpiQuotient X} (A B : Set.Icc Q₁ Q₂),
    ∃ S : Set.Icc Q₁ Q₂, IsLUB {A, B} S
  /-- Existence of binary greatest lower bounds inside every interval of `EpiQuotient X`. -/
  has_glb_Icc : ∀ {X : C} {Q₁ Q₂ : EpiQuotient X} (A B : Set.Icc Q₁ Q₂),
    ∃ I : Set.Icc Q₁ Q₂, IsGLB {A, B} I

namespace IsDiamondCategory
/-- Essential smallness instance extracted from `IsDiamondCategory`. -/
instance instEssentiallySmall {C : Type u} [Category.{v, u} C] [IsDiamondCategory C] :
    EssentiallySmall.{0} C := IsDiamondCategory.essSmall
/-- Finite hom-set instance extracted from `IsDiamondCategory`. -/
instance instFiniteHom {C : Type u} [Category.{v, u} C] [IsDiamondCategory C] (X Y : C) :
    Finite (X ⟶ Y) := IsDiamondCategory.finite_hom X Y
/-- Finite isomorphism-set instance in a diamond category. -/
instance instFiniteIso {C : Type u} [Category.{v, u} C] [IsDiamondCategory C] (X Y : C) :
    Finite (X ≅ Y) := Finite.of_injective (fun e : X ≅ Y ↦ e.hom) fun _ _ h ↦ Iso.ext h
/-- Finite epimorphism quotient poset instance extracted from `IsDiamondCategory`. -/
instance instFiniteEpiQuotient {C : Type u} [Category.{v, u} C] [IsDiamondCategory C] (X : C) :
    Finite (EpiQuotient X) := IsDiamondCategory.finite_epiQuotient X
/-- Explicit lattice structure on any closed interval `Set.Icc Q₁ Q₂` of `EpiQuotient X`. -/
@[instance_reducible]
noncomputable def latticeIcc {C : Type u} [Category.{v, u} C] [IsDiamondCategory C] (X : C)
    (Q₁ Q₂ : EpiQuotient X) : Lattice (Set.Icc Q₁ Q₂) where
  __ := (inferInstance : PartialOrder (Set.Icc Q₁ Q₂))
  sup A B := (IsDiamondCategory.has_lub_Icc A B).choose
  le_sup_left A B := (IsDiamondCategory.has_lub_Icc A B).choose_spec.1 (by simp)
  le_sup_right A B := (IsDiamondCategory.has_lub_Icc A B).choose_spec.1 (by simp)
  sup_le _ _ _ _ _ := (IsDiamondCategory.has_lub_Icc _ _).choose_spec.2
    (by rintro _ (rfl | rfl) <;> assumption)
  inf A B := (IsDiamondCategory.has_glb_Icc A B).choose
  inf_le_left A B := (IsDiamondCategory.has_glb_Icc A B).choose_spec.1 (by simp)
  inf_le_right A B := (IsDiamondCategory.has_glb_Icc A B).choose_spec.1 (by simp)
  le_inf _ _ _ _ _ := (IsDiamondCategory.has_glb_Icc _ _).choose_spec.2
    (by rintro _ (rfl | rfl) <;> assumption)
end IsDiamondCategory
private theorem isLUB_pair_map {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β)
    {a b s : α} (h : IsLUB {a, b} s) : IsLUB {e a, e b} (e s) :=
  (by simp : e '' ({a, b} : Set α) = {e a, e b}) ▸ e.isLUB_image'.mpr h
private theorem isGLB_pair_map {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β)
    {a b i : α} (h : IsGLB {a, b} i) : IsGLB {e a, e b} (e i) :=
  (by simp : e '' ({a, b} : Set α) = {e a, e b}) ▸ e.isGLB_image'.mpr h
private def iccOrderIsoOfOrderIso {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β)
    (q₁ q₂ : α) : Set.Icc q₁ q₂ ≃o Set.Icc (e q₁) (e q₂) where
  toFun x := ⟨e x.1, e.monotone x.2.1, e.monotone x.2.2⟩
  invFun y := ⟨e.symm y.1, e.le_symm_apply.mpr y.2.1, e.symm_apply_le.mpr y.2.2⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_rel_iff' := @fun _ _ ↦ e.map_rel_iff
private theorem has_lub_Icc_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {q₁ q₂ : α} (A B : Set.Icc q₁ q₂)
    (h : ∃ S : Set.Icc (e q₁) (e q₂),
      IsLUB {iccOrderIsoOfOrderIso e q₁ q₂ A, iccOrderIsoOfOrderIso e q₁ q₂ B} S) :
    ∃ S : Set.Icc q₁ q₂, IsLUB {A, B} S :=
  let io := iccOrderIsoOfOrderIso e q₁ q₂; let ⟨S, hS⟩ := h
  ⟨io.symm S, by simpa [io] using isLUB_pair_map io.symm hS⟩
private theorem has_glb_Icc_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {q₁ q₂ : α} (A B : Set.Icc q₁ q₂)
    (h : ∃ I : Set.Icc (e q₁) (e q₂),
      IsGLB {iccOrderIsoOfOrderIso e q₁ q₂ A, iccOrderIsoOfOrderIso e q₁ q₂ B} I) :
    ∃ I : Set.Icc q₁ q₂, IsGLB {A, B} I :=
  let io := iccOrderIsoOfOrderIso e q₁ q₂; let ⟨I, hI⟩ := h
  ⟨io.symm I, by simpa [io] using isGLB_pair_map io.symm hI⟩
private theorem small_zero_of_finite (α : Type*) [Finite α] : Small.{0} α :=
  ⟨Fin (Nat.card α), ⟨Finite.equivFin α⟩⟩
/-- Small type of isomorphism classes of objects in an essentially small category `C`. -/
def IsoClass (C : Type u) [Category.{v, u} C] [EssentiallySmall.{0} C] : Type :=
  Shrink.{0} (Skeleton C)
theorem isoClass_def (C : Type u) [Category.{v, u} C] [EssentiallySmall.{0} C] :
    IsoClass C = Shrink.{0} (Skeleton C) := by rfl
/-- Isomorphism class of an object `X : C` in `IsoClass C`. -/
noncomputable def isoClassMk {C : Type u} [Category.{v, u} C] [EssentiallySmall.{0} C] (X : C) :
    IsoClass C := equivShrink (Skeleton C) (toSkeleton X)
/-- Chosen representative object in `C` of an isomorphism class `c : IsoClass C`. -/
noncomputable def isoClassRep {C : Type u} [Category.{v, u} C] [EssentiallySmall.{0} C]
    (c : IsoClass C) : C := (fromSkeleton C).obj ((equivShrink (Skeleton C)).symm c)
@[simp] theorem isoClassMk_isoClassRep {C : Type u} [Category.{v, u} C] [EssentiallySmall.{0} C]
    (c : IsoClass C) : isoClassMk (isoClassRep c) = c := by
  change equivShrink (Skeleton C) (toSkeleton ((fromSkeleton C).obj _)) = c
  rw [toSkeleton_fromSkeleton_obj]; exact Equiv.apply_symm_apply _ c
/-- Canonical isomorphism between `isoClassRep (isoClassMk X)` and `X`. -/
noncomputable def isoClassRepIso {C : Type u} [Category.{v, u} C] [EssentiallySmall.{0} C]
    (X : C) : isoClassRep (isoClassMk X) ≅ X := by
  change (fromSkeleton C).obj ((equivShrink (Skeleton C)).symm (equivShrink _ _)) ≅ X
  rw [Equiv.symm_apply_apply]; exact fromSkeletonToSkeletonIso X
@[simp, grind =] theorem isoClassMk_eq_iff {C : Type u} [Category.{v, u} C]
    [EssentiallySmall.{0} C] {X Y : C} : isoClassMk X = isoClassMk Y ↔ Nonempty (X ≅ Y) := by
  change equivShrink (Skeleton C) (toSkeleton X) = equivShrink (Skeleton C) (toSkeleton Y) ↔ _
  rw [Equiv.apply_eq_iff_eq, toSkeleton_eq_toSkeleton_iff]

section EquivalenceInvariance
variable {C : Type u₁} [Category.{v₁, u₁} C] {D : Type u₂} [Category.{v₂, u₂} D]
/-- Equivalence of categories induces a bijection on `IsoClass`. -/
noncomputable def Equivalence.isoClassEquiv [EssentiallySmall.{0} C] [EssentiallySmall.{0} D]
    (e : C ≌ D) : IsoClass C ≃ IsoClass D :=
  (equivShrink (Skeleton C)).symm.trans <|
    e.skeletonIsoCat.objEquiv.trans (equivShrink (Skeleton D))
@[simp] theorem Equivalence.isoClassEquiv_apply_mk [EssentiallySmall.{0} C]
    [EssentiallySmall.{0} D] (e : C ≌ D) (X : C) :
    e.isoClassEquiv (isoClassMk X) = isoClassMk (e.functor.obj X) := by
  change equivShrink (Skeleton D) (e.skeletonIsoCat.objEquiv ((equivShrink (Skeleton C)).symm
    (equivShrink (Skeleton C) (toSkeleton X)))) =
    equivShrink (Skeleton D) (toSkeleton (e.functor.obj X))
  rw [Equiv.symm_apply_apply]
  exact congrArg (equivShrink (Skeleton D)) (e.functor.mapSkeleton_obj_toSkeleton X)
/-- An equivalence of categories induces an order isomorphism on epimorphism quotient posets. -/
noncomputable def Equivalence.epiQuotientOrderIso (e : C ≌ D) (X : C) :
    EpiQuotient X ≃o EpiQuotient (e.functor.obj X) where
  toFun Q := Quotient.liftOn' Q
    (fun q ↦ EpiQuotient.mk ⟨e.functor.obj q.target, e.functor.map q.hom⟩) fun _ _ h ↦
      let ⟨i, hi⟩ := EpiOut.antisymmRel_iff.mp h
      EpiQuotient.mk_eq_mk_iff.mpr ⟨e.functor.mapIso i, by simp [← e.functor.map_comp, hi]⟩
  invFun Q := Quotient.liftOn' Q
    (fun q ↦ EpiQuotient.mk ⟨e.inverse.obj q.target, e.unitIso.hom.app X ≫ e.inverse.map q.hom⟩)
    fun _ _ h ↦ let ⟨i, hi⟩ := EpiOut.antisymmRel_iff.mp h
      EpiQuotient.mk_eq_mk_iff.mpr ⟨e.inverse.mapIso i,
        by simp [Category.assoc, ← e.inverse.map_comp, hi]⟩
  left_inv := EpiQuotient.ind fun _ ↦ EpiQuotient.mk_eq_mk_iff.mpr ⟨e.unitIso.app _, by simp⟩
  right_inv := EpiQuotient.ind fun q ↦ EpiQuotient.mk_eq_mk_iff.mpr
    ⟨(e.counitIso.app q.target).symm, by
      have hinv := e.counitIso.inv.naturality q.hom
      simp only [Functor.id_map, Functor.comp_map] at hinv
      change q.hom ≫ e.counitIso.inv.app q.target =
        e.functor.map (e.unitIso.hom.app X ≫ e.inverse.map q.hom)
      have htri := congrArg (· ≫ e.counitIso.inv.app (e.functor.obj X)) (e.functor_unitIso_comp X)
      simp only [Functor.comp_obj, Functor.id_obj, Category.assoc, Iso.hom_inv_id_app,
        Category.comp_id, Category.id_comp] at htri
      rw [hinv, e.functor.map_comp, ← htri]⟩
  map_rel_iff' := @fun Q₁ Q₂ ↦ by
    induction Q₁ using EpiQuotient.ind with | h _ => ?_
    induction Q₂ using EpiQuotient.ind with | h _ => ?_
    simp only [EpiQuotient.mk_le_mk_iff, EpiOut.le_iff]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨e.functor.preimage h,
        e.functor.map_injective (by rw [e.functor.map_comp, e.functor.map_preimage, hh])⟩,
      fun ⟨h, hh⟩ ↦ ⟨e.functor.map h, by rw [← e.functor.map_comp, hh]⟩⟩
theorem Equivalence.epiQuotientOrderIso_top (e : C ≌ D) (X : C) :
    e.epiQuotientOrderIso X ⊤ = ⊤ := EpiQuotient.mk_eq_mk_iff.mpr ⟨Iso.refl _, by simp⟩
@[simp] theorem Equivalence.targetIso_epiQuotientOrderIso_iff (e : C ≌ D) (X G : C)
    (Q : EpiQuotient X) :
    (e.epiQuotientOrderIso X Q).TargetIso (e.functor.obj G) ↔ Q.TargetIso G := by
  induction Q using EpiQuotient.ind with | h q =>
  change Nonempty (e.functor.obj q.target ≅ e.functor.obj G) ↔ Nonempty (q.target ≅ G)
  exact ⟨fun ⟨i⟩ ↦ ⟨e.functor.preimageIso i⟩, fun ⟨i⟩ ↦ ⟨e.functor.mapIso i⟩⟩
/-- Diamond categories are invariant under equivalence of categories. -/
theorem IsDiamondCategory.of_equivalence [IsDiamondCategory C] (e : C ≌ D) :
    IsDiamondCategory D where
  essSmall := (essentiallySmall_congr e).mp IsDiamondCategory.essSmall
  finite_hom _ _ := Finite.of_injective (e.inverse.map : _ → _) e.inverse.map_injective
  finite_epiQuotient X := Finite.of_equiv _ (e.symm.epiQuotientOrderIso X).symm.toEquiv
  has_lub_Icc A B := has_lub_Icc_of_orderIso (e.symm.epiQuotientOrderIso _) A B
    (IsDiamondCategory.has_lub_Icc _ _)
  has_glb_Icc A B := has_glb_Icc_of_orderIso (e.symm.epiQuotientOrderIso _) A B
    (IsDiamondCategory.has_glb_Icc _ _)
end EquivalenceInvariance

/-! #### Product diamond categories -/

section ProdDiamond
variable {C₁ : Type u₁} [Category.{v₁, u₁} C₁] {C₂ : Type u₂} [Category.{v₂, u₂} C₂]
/-- A morphism in `C₁ × C₂` is an epimorphism iff both components are epimorphisms. -/
theorem Prod.epi_iff {X Y : C₁ × C₂} (f : X ⟶ Y) : Epi f ↔ Epi f.1 ∧ Epi f.2 := by
  refine ⟨fun hf ↦ ⟨⟨fun {Z} g₁ h₁ hEq ↦ ?_⟩, ⟨fun {Z} g₂ h₂ hEq ↦ ?_⟩⟩, fun ⟨hf₁, hf₂⟩ ↦
    ⟨fun _ _ hEq ↦ Prod.hom_ext ((cancel_epi f.1).mp (congrArg _root_.Prod.fst hEq))
      ((cancel_epi f.2).mp (congrArg _root_.Prod.snd hEq))⟩⟩
  · have h : f ≫ ((g₁, 𝟙 Y.2) : Y ⟶ (Z, Y.2)) = f ≫ ((h₁, 𝟙 Y.2) : Y ⟶ (Z, Y.2)) :=
      Prod.hom_ext hEq rfl; exact congrArg _root_.Prod.fst ((cancel_epi f).mp h)
  · have h : f ≫ ((𝟙 Y.1, g₂) : Y ⟶ (Y.1, Z)) = f ≫ ((𝟙 Y.1, h₂) : Y ⟶ (Y.1, Z)) :=
      Prod.hom_ext rfl hEq; exact congrArg _root_.Prod.snd ((cancel_epi f).mp h)
/-- Order isomorphism `EpiQuotient X ≃o EpiQuotient X.1 × EpiQuotient X.2` in `C₁ × C₂`. -/
def epiQuotientProdOrderIso (X : C₁ × C₂) :
    EpiQuotient X ≃o EpiQuotient X.1 × EpiQuotient X.2 where
  toFun Q := Quotient.liftOn' Q
    (fun q : EpiOut X ↦
      (@EpiQuotient.mkHom C₁ _ X.1 q.target.1 q.hom.1 ((Prod.epi_iff q.hom).mp q.epi).1,
       @EpiQuotient.mkHom C₂ _ X.2 q.target.2 q.hom.2 ((Prod.epi_iff q.hom).mp q.epi).2))
    fun _ _ h ↦ let ⟨e, he⟩ := EpiOut.antisymmRel_iff.mp h
      _root_.Prod.ext
        (EpiQuotient.mk_eq_mk_iff.mpr ⟨(Prod.fst C₁ C₂).mapIso e, congrArg _root_.Prod.fst he⟩)
        (EpiQuotient.mk_eq_mk_iff.mpr ⟨(Prod.snd C₁ C₂).mapIso e, congrArg _root_.Prod.snd he⟩)
  invFun p := Quotient.liftOn₂' p.1 p.2
    (fun (q₁ : EpiOut X.1) (q₂ : EpiOut X.2) ↦
      @EpiQuotient.mkHom (C₁ × C₂) _ X (q₁.target, q₂.target) (q₁.hom, q₂.hom)
        ((Prod.epi_iff (X := X) (Y := (q₁.target, q₂.target)) (q₁.hom, q₂.hom)).mpr
          ⟨q₁.epi, q₂.epi⟩))
    fun _ _ _ _ h₁ h₂ ↦ let ⟨e₁, he₁⟩ := EpiOut.antisymmRel_iff.mp h₁
      let ⟨e₂, he₂⟩ := EpiOut.antisymmRel_iff.mp h₂
      EpiQuotient.mk_eq_mk_iff.mpr ⟨Iso.prod e₁ e₂, Prod.hom_ext he₁ he₂⟩
  left_inv := EpiQuotient.ind fun q ↦ EpiQuotient.mk_eq_mk_iff.mpr
    ⟨prod.etaIso q.target, Prod.hom_ext (Category.comp_id _) (Category.comp_id _)⟩
  right_inv := fun ⟨Q₁, Q₂⟩ ↦ by
    induction Q₁ using EpiQuotient.ind with | h _ => ?_
    induction Q₂ using EpiQuotient.ind with | h _ => rfl
  map_rel_iff' := @fun Q Q' ↦ by
    induction Q using EpiQuotient.ind with | h _ => ?_
    induction Q' using EpiQuotient.ind with | h _ => ?_
    simp only [_root_.Prod.le_def, EpiQuotient.mkHom_def, EpiQuotient.mk_le_mk_iff, EpiOut.le_iff]
    exact ⟨fun ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ ⟨(h₁, h₂), Prod.hom_ext hh₁ hh₂⟩,
      fun ⟨h, hh⟩ ↦ ⟨⟨h.1, congrArg _root_.Prod.fst hh⟩, ⟨h.2, congrArg _root_.Prod.snd hh⟩⟩⟩
theorem epiQuotientProdOrderIso_top (X : C₁ × C₂) :
    epiQuotientProdOrderIso X ⊤ = (⊤, ⊤) := by rfl
@[simp] theorem targetIso_epiQuotientProdOrderIso_iff (X G : C₁ × C₂) (Q : EpiQuotient X) :
    Q.TargetIso G ↔
      (epiQuotientProdOrderIso X Q).1.TargetIso G.1 ∧
        (epiQuotientProdOrderIso X Q).2.TargetIso G.2 := by
  induction Q using EpiQuotient.ind with | h q =>
  change Nonempty (q.target ≅ G) ↔ Nonempty (q.target.1 ≅ G.1) ∧ Nonempty (q.target.2 ≅ G.2)
  exact ⟨fun ⟨e⟩ ↦ ⟨⟨(Prod.fst C₁ C₂).mapIso e⟩, ⟨(Prod.snd C₁ C₂).mapIso e⟩⟩,
    fun ⟨⟨e₁⟩, ⟨e₂⟩⟩ ↦ ⟨(prod.etaIso q.target).symm ≪≫ Iso.prod e₁ e₂ ≪≫ prod.etaIso G⟩⟩
private theorem prod_has_lub_Icc {α₁ α₂ : Type*} [PartialOrder α₁] [PartialOrder α₂]
    {p₁ p₂ : α₁ × α₂} (A B : Set.Icc p₁ p₂)
    (h₁ : ∃ S : Set.Icc p₁.1 p₂.1,
      IsLUB {⟨A.1.1, A.2.1.1, A.2.2.1⟩, ⟨B.1.1, B.2.1.1, B.2.2.1⟩} S)
    (h₂ : ∃ S : Set.Icc p₁.2 p₂.2,
      IsLUB {⟨A.1.2, A.2.1.2, A.2.2.2⟩, ⟨B.1.2, B.2.1.2, B.2.2.2⟩} S) :
    ∃ S : Set.Icc p₁ p₂, IsLUB {A, B} S :=
  let ⟨S₁, hS₁⟩ := h₁; let ⟨S₂, hS₂⟩ := h₂
  ⟨⟨(S₁.1, S₂.1), ⟨S₁.2.1, S₂.2.1⟩, ⟨S₁.2.2, S₂.2.2⟩⟩,
    by rintro _ (rfl | rfl); exacts [⟨hS₁.1 (Or.inl rfl), hS₂.1 (Or.inl rfl)⟩,
      ⟨hS₁.1 (Or.inr rfl), hS₂.1 (Or.inr rfl)⟩],
    fun x hU ↦
      ⟨show S₁ ≤ ⟨x.1.1, x.2.1.1, x.2.2.1⟩ from
          hS₁.2 (by rintro _ (rfl | rfl); exacts [(hU (Or.inl rfl)).1, (hU (Or.inr rfl)).1]),
       show S₂ ≤ ⟨x.1.2, x.2.1.2, x.2.2.2⟩ from
          hS₂.2 (by rintro _ (rfl | rfl); exacts [(hU (Or.inl rfl)).2, (hU (Or.inr rfl)).2])⟩⟩
private theorem prod_has_glb_Icc {α₁ α₂ : Type*} [PartialOrder α₁] [PartialOrder α₂]
    {p₁ p₂ : α₁ × α₂} (A B : Set.Icc p₁ p₂)
    (h₁ : ∃ I : Set.Icc p₁.1 p₂.1,
      IsGLB {⟨A.1.1, A.2.1.1, A.2.2.1⟩, ⟨B.1.1, B.2.1.1, B.2.2.1⟩} I)
    (h₂ : ∃ I : Set.Icc p₁.2 p₂.2,
      IsGLB {⟨A.1.2, A.2.1.2, A.2.2.2⟩, ⟨B.1.2, B.2.1.2, B.2.2.2⟩} I) :
    ∃ I : Set.Icc p₁ p₂, IsGLB {A, B} I :=
  let ⟨I₁, hI₁⟩ := h₁; let ⟨I₂, hI₂⟩ := h₂
  ⟨⟨(I₁.1, I₂.1), ⟨I₁.2.1, I₂.2.1⟩, ⟨I₁.2.2, I₂.2.2⟩⟩,
    by rintro _ (rfl | rfl); exacts [⟨hI₁.1 (Or.inl rfl), hI₂.1 (Or.inl rfl)⟩,
      ⟨hI₁.1 (Or.inr rfl), hI₂.1 (Or.inr rfl)⟩],
    fun x hL ↦
      ⟨show ⟨x.1.1, x.2.1.1, x.2.2.1⟩ ≤ I₁ from
          hI₁.2 (by rintro _ (rfl | rfl); exacts [(hL (Or.inl rfl)).1, (hL (Or.inr rfl)).1]),
       show ⟨x.1.2, x.2.1.2, x.2.2.2⟩ ≤ I₂ from
          hI₂.2 (by rintro _ (rfl | rfl); exacts [(hL (Or.inl rfl)).2, (hL (Or.inr rfl)).2])⟩⟩
/-- The Cartesian product of two diamond categories is a diamond category. -/
instance IsDiamondCategory.prod [IsDiamondCategory C₁] [IsDiamondCategory C₂] :
    IsDiamondCategory (C₁ × C₂) where
  essSmall := by
    rw [essentiallySmall_iff]
    refine ⟨small_of_surjective (f := fun p : IsoClass C₁ × IsoClass C₂ ↦
        toSkeleton (isoClassRep p.1, isoClassRep p.2)) fun s ↦ ?_,
      ⟨fun X Y ↦ @small_zero_of_finite (X ⟶ Y)
        (inferInstanceAs (Finite ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2))))⟩⟩
    obtain ⟨X, rfl⟩ := Quotient.exists_rep s
    exact ⟨(isoClassMk X.1, isoClassMk X.2), congr_toSkeleton_of_iso
      (Iso.prod (isoClassRepIso X.1) (isoClassRepIso X.2) ≪≫ prod.etaIso X)⟩
  finite_hom X Y := inferInstanceAs (Finite ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  finite_epiQuotient X := Finite.of_equiv _ (epiQuotientProdOrderIso X).symm.toEquiv
  has_lub_Icc {X _ _} A B := has_lub_Icc_of_orderIso (epiQuotientProdOrderIso X) A B
    (prod_has_lub_Icc _ _ (IsDiamondCategory.has_lub_Icc _ _) (IsDiamondCategory.has_lub_Icc _ _))
  has_glb_Icc {X _ _} A B := has_glb_Icc_of_orderIso (epiQuotientProdOrderIso X) A B
    (prod_has_glb_Icc _ _ (IsDiamondCategory.has_glb_Icc _ _) (IsDiamondCategory.has_glb_Icc _ _))
end ProdDiamond

/-! #### Category of structured objects `(C, F)` -/

/-- An `F`-structured object over `C`, bundling `base : C` and `fiber : F.obj base`. -/
structure StructuredObj {C : Type u} [Category.{v, u} C] (F : C ⥤ Type w) : Type (max u w) where
  /-- The underlying object in `C`. -/
  base : C
  /-- The fiber element in `F.obj base`. -/
  fiber : F.obj base

namespace StructuredObj
variable {C : Type u} [Category.{v, u} C] {F : C ⥤ Type w}
/-- Morphisms in `StructuredObj F`: base morphisms mapping `X.fiber` to `Y.fiber` under `F`. -/
@[ext] structure Hom (X Y : StructuredObj F) : Type v where
  /-- The underlying morphism in `C`. -/
  hom : X.base ⟶ Y.base
  /-- Compatibility of `hom` with the fiber elements. -/
  map_fiber : F.map hom X.fiber = Y.fiber := by cat_disch
attribute [simp] Hom.map_fiber
/-- Category structure on `StructuredObj F`. -/
instance instCategory (F : C ⥤ Type w) : Category.{v} (StructuredObj F) where
  Hom := Hom; id X := { hom := 𝟙 X.base }; comp f g := { hom := f.hom ≫ g.hom }
@[simp] theorem id_hom (X : StructuredObj F) : (𝟙 X : X ⟶ X).hom = 𝟙 X.base := rfl
@[simp, reassoc] theorem comp_hom {X Y Z : StructuredObj F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl
@[ext] theorem hom_ext {X Y : StructuredObj F} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h
/-- Forgetful functor `StructuredObj F ⥤ C` projecting onto the base object. -/
@[expose] def forget (F : C ⥤ Type w) : StructuredObj F ⥤ C where
  obj X := X.base; map f := f.hom
@[simp] theorem forget_obj (F : C ⥤ Type w) (X : StructuredObj F) :
    (forget F).obj X = X.base := by rfl
@[simp] theorem forget_map (F : C ⥤ Type w) {X Y : StructuredObj F} (f : X ⟶ Y) :
    ((forget F).map f : X.base ⟶ Y.base) = f.hom := by rfl
/-- Faithfulness of the forgetful functor `StructuredObj F ⥤ C`. -/
instance instFaithfulForget (F : C ⥤ Type w) : (forget F).Faithful where
  map_injective h := hom_ext h
/-- Canonical equivalence identifying `StructuredObj F` with `F.Elements`. -/
def equivElements (F : C ⥤ Type w) : StructuredObj F ≌ F.Elements where
  functor := { obj := fun X ↦ ⟨X.fiber⟩, map := fun f ↦ ⟨f.hom, f.map_fiber⟩ }
  inverse := { obj := fun X ↦ ⟨X.obj, X.val⟩, map := fun f ↦ ⟨f.hom, f.map_val⟩ }
  unitIso := NatIso.ofComponents fun _ ↦ Iso.refl _
  counitIso := NatIso.ofComponents fun _ ↦ Iso.refl _
/-- Construct an isomorphism in `StructuredObj F` from a fiber-preserving base isomorphism. -/
def isoMk {X Y : StructuredObj F} (e : X.base ≅ Y.base) (he : F.map e.hom X.fiber = Y.fiber) :
    X ≅ Y where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by rw [← he, ← types_comp_apply (F.map e.hom) (F.map e.inv),
    ← F.map_comp, e.hom_inv_id, F.map_id, types_id_apply]⟩
@[simp] theorem isoMk_hom_hom {X Y : StructuredObj F} (e : X.base ≅ Y.base)
    (he : F.map e.hom X.fiber = Y.fiber) : (isoMk e he).hom.hom = e.hom := by rfl
@[simp] theorem isoMk_inv_hom {X Y : StructuredObj F} (e : X.base ≅ Y.base)
    (he : F.map e.hom X.fiber = Y.fiber) : (isoMk e he).inv.hom = e.inv := by rfl
/-- Equivalence between isomorphisms in `StructuredObj F` and fiber-preserving base isos. -/
def isoEquiv (X Y : StructuredObj F) :
    (X ≅ Y) ≃ {e : X.base ≅ Y.base // F.map e.hom X.fiber = Y.fiber} where
  toFun i := ⟨(forget F).mapIso i, i.hom.map_fiber⟩
  invFun e := isoMk e.1 e.2
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
/-- A morphism in `StructuredObj F` is an epimorphism iff its base morphism is an epimorphism. -/
theorem epi_iff {X Y : StructuredObj F} (f : X ⟶ Y) : Epi f ↔ Epi f.hom := by
  refine ⟨fun hf ↦ ⟨fun {Z} g₁ g₂ hEq ↦ ?_⟩,
    fun hf ↦ ⟨fun _ _ hEq ↦ hom_ext ((cancel_epi f.hom).mp (congrArg Hom.hom hEq))⟩⟩
  have hz : F.map g₁ Y.fiber = F.map g₂ Y.fiber := by
    rw [← f.map_fiber, ← types_comp_apply (F.map f.hom) (F.map g₁), ← F.map_comp, hEq,
      F.map_comp, types_comp_apply]
  exact congrArg Hom.hom ((cancel_epi f).mp
    (hom_ext hEq : f ≫ (⟨g₁, rfl⟩ : Y ⟶ ⟨Z, F.map g₁ Y.fiber⟩) = f ≫ ⟨g₂, hz.symm⟩))
/-- Order isomorphism `EpiQuotient X ≃o EpiQuotient X.base` for `X : StructuredObj F`. -/
def epiQuotientOrderIso (X : StructuredObj F) : EpiQuotient X ≃o EpiQuotient X.base where
  toFun Q := Quotient.liftOn' Q
    (fun q ↦ @EpiQuotient.mkHom C _ X.base q.target.base q.hom.hom ((epi_iff q.hom).mp q.epi))
    fun _ _ h ↦ let ⟨e, he⟩ := EpiOut.antisymmRel_iff.mp h
      EpiQuotient.mk_eq_mk_iff.mpr ⟨(forget F).mapIso e, congrArg Hom.hom he⟩
  invFun Q := Quotient.liftOn' Q
    (fun q ↦ @EpiQuotient.mkHom (StructuredObj F) _ X ⟨q.target, F.map q.hom X.fiber⟩
      ⟨q.hom, rfl⟩ ((epi_iff (X := X) (Y := ⟨q.target, F.map q.hom X.fiber⟩)
        ⟨q.hom, rfl⟩).mpr q.epi))
    fun _ _ h ↦ let ⟨e, he⟩ := EpiOut.antisymmRel_iff.mp h
      EpiQuotient.mk_eq_mk_iff.mpr ⟨isoMk e (by
        change F.map e.hom (F.map _ X.fiber) = F.map _ X.fiber
        rw [← types_comp_apply (F.map _), ← F.map_comp, he]), hom_ext he⟩
  left_inv := EpiQuotient.ind fun _ ↦ EpiQuotient.mk_eq_mk_iff.mpr
    ⟨isoMk (Iso.refl _) (by simp), hom_ext (Category.comp_id _)⟩
  right_inv := EpiQuotient.ind fun _ ↦ EpiQuotient.mk_eq_mk_iff.mpr ⟨Iso.refl _, Category.comp_id _⟩
  map_rel_iff' := @fun Q₁ Q₂ ↦ by
    induction Q₁ using EpiQuotient.ind with | h q₁ => ?_
    induction Q₂ using EpiQuotient.ind with | h q₂ => ?_
    simp only [EpiQuotient.mk_le_mk_iff, EpiOut.le_iff]
    refine ⟨fun ⟨h, hh⟩ ↦ ⟨⟨h, ?_⟩, hom_ext hh⟩, fun ⟨h, hh⟩ ↦ ⟨h.hom, congrArg Hom.hom hh⟩⟩
    rw [← q₂.hom.map_fiber, ← q₁.hom.map_fiber, ← types_comp_apply (F.map q₂.hom.hom),
      ← F.map_comp, hh]
theorem epiQuotientOrderIso_top (X : StructuredObj F) :
    epiQuotientOrderIso X ⊤ = ⊤ := by rfl
theorem targetIso_of_structuredObj {X G : StructuredObj F} {Q : EpiQuotient X}
    (h : Q.TargetIso G) : (epiQuotientOrderIso X Q).TargetIso G.base := by
  induction Q using EpiQuotient.ind with | h _ => exact ⟨(forget F).mapIso h.some⟩
theorem exists_fiber_targetIso_of_base (X : StructuredObj F) {Q : EpiQuotient X.base} {D : C}
    (h : Q.TargetIso D) : ∃ x₀ : F.obj D, ((epiQuotientOrderIso X).symm Q).TargetIso ⟨D, x₀⟩ := by
  induction Q using EpiQuotient.ind with
  | h q => obtain ⟨e⟩ := h; exact ⟨F.map e.hom (F.map q.hom X.fiber), ⟨isoMk e rfl⟩⟩
/-- `StructuredObj F` is a diamond category whenever `C` is and `F` has finite fibers. -/
instance isDiamondCategory [IsDiamondCategory C] (F : C ⥤ Type w) [∀ X, Finite (F.obj X)] :
    IsDiamondCategory (StructuredObj F) where
  essSmall := by
    rw [essentiallySmall_iff]; refine ⟨small_of_surjective
        (f := fun p : Σ c : IsoClass C, Fin (Nat.card (F.obj (isoClassRep c))) ↦
          toSkeleton ⟨isoClassRep p.1, (Finite.equivFin (F.obj (isoClassRep p.1))).symm p.2⟩)
        fun s ↦ ?_, locallySmall_of_faithful (forget F)⟩
    obtain ⟨X, rfl⟩ := Quotient.exists_rep s; let e := isoClassRepIso X.base
    refine ⟨⟨isoClassMk X.base, Finite.equivFin _ (F.map e.inv X.fiber)⟩,
      congr_toSkeleton_of_iso (isoMk e ?_)⟩
    change F.map e.hom ((Finite.equivFin _).symm (Finite.equivFin _ (F.map e.inv X.fiber))) =
      X.fiber
    rw [Equiv.symm_apply_apply, ← types_comp_apply (F.map e.inv), ← F.map_comp, e.inv_hom_id,
      F.map_id, types_id_apply]
  finite_hom X Y := Finite.of_injective (Hom.hom : (X ⟶ Y) → _) fun _ _ ↦ hom_ext
  finite_epiQuotient X := Finite.of_equiv _ (epiQuotientOrderIso X).symm.toEquiv
  has_lub_Icc A B := has_lub_Icc_of_orderIso (epiQuotientOrderIso _) A B
    (IsDiamondCategory.has_lub_Icc _ _)
  has_glb_Icc A B := has_glb_Icc_of_orderIso (epiQuotientOrderIso _) A B
    (IsDiamondCategory.has_glb_Icc _ _)
end StructuredObj
end DiamondCategory
private noncomputable abbrev fUniv (α : Type*) [Finite α] : Finset α :=
  (Set.toFinite (Set.univ : Set α)).toFinset

/-! ### 3. Moments, well-behavedness, products, pushforwards, and uniqueness -/

section Moments
/-- A categorical moment function on `C` assigns a real number to each isomorphism class. -/
abbrev MomentFunction (C : Type u) [Category.{v, u} C] [IsDiamondCategory C] : Type :=
  IsoClass C → ℝ
variable {C : Type u} [Category.{v, u} C] [IsDiamondCategory C]
/-- Number of epimorphisms from a representative of `c` to a representative of `d`. -/
noncomputable def epiCount (c d : IsoClass C) : ℕ :=
  Nat.card {f : isoClassRep c ⟶ isoClassRep d // Epi f}
theorem epiCount_def (c d : IsoClass C) :
    epiCount c d = Nat.card {f : isoClassRep c ⟶ isoClassRep d // Epi f} := by rfl
@[simp, grind =] theorem epiCount_isoClassMk (X Y : C) :
    epiCount (isoClassMk X) (isoClassMk Y) = Nat.card {f : X ⟶ Y // Epi f} :=
  let eX := isoClassRepIso X; let eY := isoClassRepIso Y; Nat.card_congr
    { toFun := fun f ↦ ⟨eX.inv ≫ f.1 ≫ eY.hom, @epi_comp C _ _ _ _ eX.inv inferInstance _
        (@epi_comp C _ _ _ _ f.1 f.2 eY.hom inferInstance)⟩
      invFun := fun g ↦ ⟨eX.hom ≫ g.1 ≫ eY.inv, @epi_comp C _ _ _ _ eX.hom inferInstance _
        (@epi_comp C _ _ _ _ g.1 g.2 eY.inv inferInstance)⟩
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp }
/-- Cardinality of the automorphism group of a representative of `c : IsoClass C`. -/
noncomputable def autCard (c : IsoClass C) : ℕ :=
  Nat.card (isoClassRep c ≅ isoClassRep c)
theorem autCard_def (c : IsoClass C) :
    autCard c = Nat.card (isoClassRep c ≅ isoClassRep c) := by rfl
@[simp, grind =] theorem autCard_isoClassMk (X : C) :
    autCard (isoClassMk X) = Nat.card (X ≅ X) :=
  let e := isoClassRepIso X; Nat.card_congr
    { toFun := fun σ ↦ e.symm ≪≫ σ ≪≫ e, invFun := fun τ ↦ e ≪≫ τ ≪≫ e.symm,
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp }
theorem autCard_pos (c : IsoClass C) : 0 < autCard c := @Nat.card_pos _ ⟨Iso.refl (isoClassRep c)⟩ _
/-- A mass function `p` has finite epimorphism moments if `∑' c, epiCount c d * p c` converges
for every `d : IsoClass C`. -/
def HasMoments (p : IsoClass C → ℝ) : Prop :=
  ∀ d : IsoClass C, Summable (fun c : IsoClass C ↦ (epiCount c d : ℝ) * p c)
theorem hasMoments_def (p : IsoClass C → ℝ) :
    HasMoments p = ∀ d : IsoClass C, Summable (fun c : IsoClass C ↦ (epiCount c d : ℝ) * p c) :=
  by rfl
@[simp, grind =] theorem hasMoments_iff {p : IsoClass C → ℝ} :
    HasMoments p ↔ ∀ d : IsoClass C, Summable (fun c : IsoClass C ↦ (epiCount c d : ℝ) * p c) :=
  by rfl
/-- The moment function generated by a mass function `p : IsoClass C → ℝ`. -/
noncomputable def momentOf (p : IsoClass C → ℝ) : MomentFunction C :=
  fun d ↦ ∑' c : IsoClass C, (epiCount c d : ℝ) * p c
theorem momentOf_def (p : IsoClass C → ℝ) :
    momentOf p = fun d : IsoClass C ↦ ∑' c : IsoClass C, (epiCount c d : ℝ) * p c := by rfl
@[simp, grind =] theorem momentOf_apply (p : IsoClass C → ℝ) (d : IsoClass C) :
    momentOf p d = ∑' c : IsoClass C, (epiCount c d : ℝ) * p c := by rfl
theorem momentOf_nonneg {p : IsoClass C → ℝ} (hp : ∀ c, 0 ≤ p c) (d : IsoClass C) :
    0 ≤ momentOf p d := tsum_nonneg fun c ↦ mul_nonneg (Nat.cast_nonneg _) (hp c)
/-- Sum of `|IncidenceAlgebra.mu ℝ Q ⊤|` over `Q : EpiQuotient (isoClassRep h)` targeting `d`. -/
noncomputable def absMuSum (d h : IsoClass C) : ℝ := by
  classical
  exact ∑ Q ∈ (Set.toFinite (Set.univ : Set (EpiQuotient (isoClassRep h)))).toFinset.filter
    (fun Q ↦ Q.TargetIso (isoClassRep d)), |IncidenceAlgebra.mu ℝ Q ⊤|
theorem absMuSum_def (d h : IsoClass C) [dEq : DecidableEq (EpiQuotient (isoClassRep h))]
    [dP : DecidablePred (fun Q : EpiQuotient (isoClassRep h) ↦ Q.TargetIso (isoClassRep d))] :
    absMuSum d h =
      ∑ Q ∈ (Set.toFinite (Set.univ : Set (EpiQuotient (isoClassRep h)))).toFinset.filter
        (fun Q ↦ Q.TargetIso (isoClassRep d)), |IncidenceAlgebra.mu ℝ Q ⊤| := by
  classical
  unfold absMuSum; exact Finset.sum_congr (by ext; simp only [Finset.mem_filter]) fun _ _ ↦
    congrArg abs (mu_congr_decEq _ dEq _ ⊤)
/-- Sum of signed Möbius values `IncidenceAlgebra.mu ℝ Q ⊤` over `Q` targeting `d`. -/
noncomputable def signedMuSum (d h : IsoClass C) : ℝ := by
  classical
  exact ∑ Q ∈ (Set.toFinite (Set.univ : Set (EpiQuotient (isoClassRep h)))).toFinset.filter
    (fun Q ↦ Q.TargetIso (isoClassRep d)), IncidenceAlgebra.mu ℝ Q ⊤
theorem signedMuSum_def (d h : IsoClass C) [dEq : DecidableEq (EpiQuotient (isoClassRep h))]
    [dP : DecidablePred (fun Q : EpiQuotient (isoClassRep h) ↦ Q.TargetIso (isoClassRep d))] :
    signedMuSum d h =
      ∑ Q ∈ (Set.toFinite (Set.univ : Set (EpiQuotient (isoClassRep h)))).toFinset.filter
        (fun Q ↦ Q.TargetIso (isoClassRep d)), IncidenceAlgebra.mu ℝ Q ⊤ := by
  classical
  unfold signedMuSum
  exact Finset.sum_congr (by ext; simp only [Finset.mem_filter]) fun _ _ ↦
    mu_congr_decEq _ dEq _ ⊤
private theorem sum_filter_eq_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    [Finite α] [Finite β] [LocallyFiniteOrder α] [LocallyFiniteOrder β]
    [DecidableEq α] [DecidableEq β] {P : α → Prop} {Q : β → Prop} [DecidablePred P]
    [DecidablePred Q] (e : α ≃o β) (b : α) (hPQ : ∀ a, P a ↔ Q (e a)) (φ : ℝ → ℝ) :
    ∑ a ∈ (fUniv α).filter P, φ (IncidenceAlgebra.mu ℝ a b) =
      ∑ a' ∈ (fUniv β).filter Q, φ (IncidenceAlgebra.mu ℝ a' (e b)) :=
  Finset.sum_bij (fun a _ ↦ e a)
    (fun a ha ↦ by simpa [Finset.mem_filter, ← hPQ a] using ha) (fun _ _ _ _ h ↦ e.injective h)
    (fun a' ha' ↦ ⟨e.symm a', by simpa [Finset.mem_filter, hPQ _] using ha', e.apply_symm_apply a'⟩)
    (fun a _ ↦ congrArg φ (mu_orderIso (𝕜 := ℝ) e a b).symm)
private theorem sum_targetIso_rep_eq (D H : C)
    [DecidableEq (EpiQuotient (isoClassRep (isoClassMk H)))]
    [DecidablePred (fun Q : EpiQuotient (isoClassRep (isoClassMk H)) ↦
      Q.TargetIso (isoClassRep (isoClassMk D)))]
    [DecidableEq (EpiQuotient H)]
    [DecidablePred (fun Q : EpiQuotient H ↦ Q.TargetIso D)] (φ : ℝ → ℝ) :
    ∑ Q ∈ (fUniv (EpiQuotient (isoClassRep (isoClassMk H)))).filter
        (fun Q ↦ Q.TargetIso (isoClassRep (isoClassMk D))), φ (IncidenceAlgebra.mu ℝ Q ⊤) =
      ∑ Q ∈ (fUniv (EpiQuotient H)).filter (fun Q ↦ Q.TargetIso D),
        φ (IncidenceAlgebra.mu ℝ Q ⊤) := by
  have h := sum_filter_eq_of_orderIso (P := fun Q ↦ Q.TargetIso (isoClassRep (isoClassMk D)))
    (Q := fun Q ↦ Q.TargetIso D) (EpiQuotient.congrIso (isoClassRepIso H)) ⊤ (fun Q ↦ by
      rw [EpiQuotient.targetIso_congrIso_iff]
      exact ⟨EpiQuotient.TargetIso.congr_right (isoClassRepIso D),
        EpiQuotient.TargetIso.congr_right (isoClassRepIso D).symm⟩) φ
  rwa [EpiQuotient.congrIso_top] at h
@[simp] theorem absMuSum_isoClassMk (D H : C) [dEq : DecidableEq (EpiQuotient H)]
    [dP : DecidablePred (fun Q : EpiQuotient H ↦ Q.TargetIso D)] :
    absMuSum (isoClassMk D) (isoClassMk H) =
      ∑ Q ∈ (Set.toFinite (Set.univ : Set (EpiQuotient H))).toFinset.filter
        (fun Q ↦ Q.TargetIso D), |IncidenceAlgebra.mu ℝ Q ⊤| := by
  rw [@absMuSum_def C _ _ (isoClassMk D) (isoClassMk H) (Classical.decEq _) (Classical.decPred _)]
  exact @sum_targetIso_rep_eq C _ _ D H (Classical.decEq _) (Classical.decPred _) dEq dP abs
@[simp] theorem signedMuSum_isoClassMk (D H : C) [dEq : DecidableEq (EpiQuotient H)]
    [dP : DecidablePred (fun Q : EpiQuotient H ↦ Q.TargetIso D)] :
    signedMuSum (isoClassMk D) (isoClassMk H) =
      ∑ Q ∈ (Set.toFinite (Set.univ : Set (EpiQuotient H))).toFinset.filter
        (fun Q ↦ Q.TargetIso D), IncidenceAlgebra.mu ℝ Q ⊤ := by
  rw [@signedMuSum_def C _ _ (isoClassMk D) (isoClassMk H)
    (Classical.decEq _) (Classical.decPred _)]
  exact @sum_targetIso_rep_eq C _ _ D H (Classical.decEq _) (Classical.decPred _) dEq dP id
theorem absMuSum_nonneg (d h : IsoClass C) : 0 ≤ absMuSum d h := by
  classical
  rw [absMuSum_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem abs_signedMuSum_le_absMuSum (d h : IsoClass C) : |signedMuSum d h| ≤ absMuSum d h := by
  classical
  rw [signedMuSum_def, absMuSum_def]; exact Finset.abs_sum_le_sum_abs _ _
/-- A moment function `M` is *well-behaved* (Sawin--Wood) if `∑' h, absMuSum d h / autCard h *
|M h|` converges for every `d : IsoClass C`. -/
def MomentFunction.IsWellBehaved (M : MomentFunction C) : Prop :=
  ∀ d : IsoClass C, Summable (fun h : IsoClass C ↦ absMuSum d h / (autCard h : ℝ) * |M h|)
theorem MomentFunction.isWellBehaved_def (M : MomentFunction C) :
    M.IsWellBehaved =
      ∀ d : IsoClass C, Summable (fun h : IsoClass C ↦ absMuSum d h / (autCard h : ℝ) * |M h|) :=
  by rfl
theorem MomentFunction.isWellBehaved_iff {M : MomentFunction C} :
    M.IsWellBehaved ↔ ∀ d : IsoClass C,
      Summable (fun h : IsoClass C ↦
        let _ := Classical.decEq (EpiQuotient (isoClassRep h))
        let _ := Classical.decPred
          (fun Q : EpiQuotient (isoClassRep h) ↦ Q.TargetIso (isoClassRep d))
        (∑ Q ∈ (Set.toFinite (Set.univ : Set (EpiQuotient (isoClassRep h)))).toFinset.filter
          (fun Q ↦ Q.TargetIso (isoClassRep d)), |IncidenceAlgebra.mu ℝ Q ⊤|) /
            (Nat.card (isoClassRep h ≅ isoClassRep h) : ℝ) * |M h|) := by
  classical
  simp_rw [isWellBehaved_def, absMuSum_def, autCard_def]
end Moments

/-! #### Equivalence invariance and product moment / well-behavedness formulas -/

section ProductAndEquivalenceMoments
private theorem summable_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) (hsf : Summable f) (hsg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) :=
  (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf p.1) (hg p.2))).mpr
    ⟨fun a ↦ hsg.mul_left (f a), by simpa [tsum_mul_left] using hsf.mul_right (∑' b, g b)⟩

section EquivMoments
variable {C : Type u₁} [Category.{v₁, u₁} C] {D : Type u₂} [Category.{v₂, u₂} D]
  [IsDiamondCategory C] [IsDiamondCategory D]
theorem Equivalence.absMuSum_isoClassEquiv (e : C ≌ D) (d h : IsoClass C) :
    absMuSum (e.isoClassEquiv d) (e.isoClassEquiv h) = absMuSum d h := by
  classical
  rw [← isoClassMk_isoClassRep d, ← isoClassMk_isoClassRep h, e.isoClassEquiv_apply_mk,
    e.isoClassEquiv_apply_mk, absMuSum_isoClassMk, absMuSum_isoClassMk]
  have hsum := sum_filter_eq_of_orderIso (P := fun Q ↦ Q.TargetIso (isoClassRep d))
    (Q := fun Q ↦ Q.TargetIso (e.functor.obj (isoClassRep d)))
    (e.epiQuotientOrderIso (isoClassRep h)) ⊤
    (fun Q ↦ (e.targetIso_epiQuotientOrderIso_iff (isoClassRep h) (isoClassRep d) Q).symm) abs
  rw [e.epiQuotientOrderIso_top] at hsum; exact hsum.symm
theorem Equivalence.autCard_isoClassEquiv (e : C ≌ D) (h : IsoClass C) :
    autCard (e.isoClassEquiv h) = autCard h := by
  rw [← isoClassMk_isoClassRep h, e.isoClassEquiv_apply_mk,
    autCard_isoClassMk, autCard_isoClassMk]
  exact Nat.card_congr
    { toFun := e.functor.preimageIso, invFun := e.functor.mapIso,
      left_inv := fun _ ↦ by ext; simp,
      right_inv := fun _ ↦ by ext; exact e.functor.map_injective (by simp) }
/-- Equivalence invariance of `MomentFunction.IsWellBehaved`. -/
theorem MomentFunction.isWellBehaved_comp_isoClassEquiv_iff (e : C ≌ D) (M : MomentFunction D) :
    MomentFunction.IsWellBehaved (M ∘ e.isoClassEquiv) ↔ M.IsWellBehaved := by
  refine ⟨fun h d ↦ ?_, fun h d₀ ↦ ?_⟩
  · obtain ⟨d₀, rfl⟩ := e.isoClassEquiv.surjective d; rw [← e.isoClassEquiv.summable_iff]
    simpa [Function.comp_def, e.absMuSum_isoClassEquiv, e.autCard_isoClassEquiv] using h d₀
  · simpa [Function.comp_def, e.absMuSum_isoClassEquiv, e.autCard_isoClassEquiv] using
      (e.isoClassEquiv.summable_iff).mpr (h (e.isoClassEquiv d₀))
/-- Transporting a well-behaved moment function along an equivalence of diamond categories. -/
theorem MomentFunction.IsWellBehaved.of_equivalence (e : C ≌ D) {M : MomentFunction C}
    (hM : M.IsWellBehaved) : MomentFunction.IsWellBehaved (M ∘ e.isoClassEquiv.symm) := by
  have heq : M = (M ∘ e.isoClassEquiv.symm) ∘ e.isoClassEquiv := by funext c; simp
  rwa [heq, MomentFunction.isWellBehaved_comp_isoClassEquiv_iff] at hM
end EquivMoments

section ProdMoments
variable {C₁ : Type u₁} [Category.{v₁, u₁} C₁] {C₂ : Type u₂} [Category.{v₂, u₂} C₂]
  [IsDiamondCategory C₁] [IsDiamondCategory C₂]
/-- Canonical bijection between `IsoClass (C₁ × C₂)` and `IsoClass C₁ × IsoClass C₂`. -/
noncomputable def isoClassProdEquiv : IsoClass (C₁ × C₂) ≃ IsoClass C₁ × IsoClass C₂ where
  toFun c := (isoClassMk (isoClassRep c).1, isoClassMk (isoClassRep c).2)
  invFun p := isoClassMk (isoClassRep p.1, isoClassRep p.2)
  left_inv c := (isoClassMk_eq_iff.mpr
    ⟨Iso.prod (isoClassRepIso _) (isoClassRepIso _) ≪≫ prod.etaIso _⟩).trans
      (isoClassMk_isoClassRep c)
  right_inv := fun ⟨c₁, c₂⟩ ↦ let h := isoClassRepIso (isoClassRep c₁, isoClassRep c₂)
    _root_.Prod.ext
      ((isoClassMk_eq_iff.mpr ⟨(Prod.fst C₁ C₂).mapIso h⟩).trans (isoClassMk_isoClassRep c₁))
      ((isoClassMk_eq_iff.mpr ⟨(Prod.snd C₁ C₂).mapIso h⟩).trans (isoClassMk_isoClassRep c₂))
@[simp] theorem isoClassProdEquiv_mk (X₁ : C₁) (X₂ : C₂) :
    isoClassProdEquiv (isoClassMk (X₁, X₂)) = (isoClassMk X₁, isoClassMk X₂) :=
  let h := isoClassRepIso (X₁, X₂)
  _root_.Prod.ext (isoClassMk_eq_iff.mpr ⟨(Prod.fst C₁ C₂).mapIso h⟩)
    (isoClassMk_eq_iff.mpr ⟨(Prod.snd C₁ C₂).mapIso h⟩)
@[simp] theorem isoClassProdEquiv_symm_mk (X₁ : C₁) (X₂ : C₂) :
    isoClassProdEquiv.symm (isoClassMk X₁, isoClassMk X₂) = isoClassMk (X₁, X₂) :=
  isoClassProdEquiv.injective (by rw [Equiv.apply_symm_apply, isoClassProdEquiv_mk])
theorem epiCount_prod (c d : IsoClass (C₁ × C₂)) :
    epiCount c d =
      epiCount (isoClassProdEquiv c).1 (isoClassProdEquiv d).1 *
        epiCount (isoClassProdEquiv c).2 (isoClassProdEquiv d).2 := by
  rw [← isoClassMk_isoClassRep c, ← isoClassMk_isoClassRep d]
  let X := isoClassRep c; let Y := isoClassRep d
  rw [show isoClassMk X = isoClassMk (X.1, X.2) from rfl,
    show isoClassMk Y = isoClassMk (Y.1, Y.2) from rfl, isoClassProdEquiv_mk,
    isoClassProdEquiv_mk, epiCount_isoClassMk, epiCount_isoClassMk, epiCount_isoClassMk,
    ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun f ↦
        (⟨f.1.1, ((Prod.epi_iff f.1).mp f.2).1⟩, ⟨f.1.2, ((Prod.epi_iff f.1).mp f.2).2⟩)
      invFun := fun ⟨f₁, f₂⟩ ↦ ⟨(f₁.1, f₂.1), (Prod.epi_iff (f₁.1, f₂.1)).mpr ⟨f₁.2, f₂.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
theorem autCard_prod (h : IsoClass (C₁ × C₂)) :
    autCard h = autCard (isoClassProdEquiv h).1 * autCard (isoClassProdEquiv h).2 := by
  rw [← isoClassMk_isoClassRep h]; let H := isoClassRep h
  rw [show isoClassMk H = isoClassMk (H.1, H.2) from rfl, isoClassProdEquiv_mk,
    autCard_isoClassMk, autCard_isoClassMk, autCard_isoClassMk, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun e ↦ ((Prod.fst C₁ C₂).mapIso e, (Prod.snd C₁ C₂).mapIso e)
      invFun := fun ⟨e₁, e₂⟩ ↦ Iso.prod e₁ e₂
      left_inv := fun _ ↦ by ext <;> rfl, right_inv := fun _ ↦ by ext <;> rfl }
/-- Product of nonnegative mass functions with finite moments has finite moments on `C₁ × C₂`. -/
theorem HasMoments.prod {p₁ : IsoClass C₁ → ℝ} {p₂ : IsoClass C₂ → ℝ} (hp₁ : ∀ c, 0 ≤ p₁ c)
    (hp₂ : ∀ c, 0 ≤ p₂ c) (hm₁ : HasMoments p₁) (hm₂ : HasMoments p₂) :
    HasMoments (fun c : IsoClass (C₁ × C₂) ↦
      p₁ (isoClassProdEquiv c).1 * p₂ (isoClassProdEquiv c).2) := fun d ↦ by
  have hSumm := summable_prod_mul_of_nonneg (fun q₁ ↦ mul_nonneg (Nat.cast_nonneg _) (hp₁ q₁))
    (fun q₂ ↦ mul_nonneg (Nat.cast_nonneg _) (hp₂ q₂))
    (hm₁ (isoClassProdEquiv d).1) (hm₂ (isoClassProdEquiv d).2)
  rw [← isoClassProdEquiv.symm.summable_iff]; refine hSumm.congr fun q ↦ ?_
  have hepi := epiCount_prod (isoClassProdEquiv.symm q) d
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hepi ⊢
  rw [hepi]; push_cast; ring
/-- Product moment formula: moments of a product mass function factor as marginal moments. -/
theorem momentOf_prod {p₁ : IsoClass C₁ → ℝ} {p₂ : IsoClass C₂ → ℝ} (hp₁ : ∀ c, 0 ≤ p₁ c)
    (hp₂ : ∀ c, 0 ≤ p₂ c) (hm₁ : HasMoments p₁) (hm₂ : HasMoments p₂) (d : IsoClass (C₁ × C₂)) :
    momentOf (fun c ↦ p₁ (isoClassProdEquiv c).1 * p₂ (isoClassProdEquiv c).2) d =
      momentOf p₁ (isoClassProdEquiv d).1 * momentOf p₂ (isoClassProdEquiv d).2 := by
  have hn₁ : Summable (fun c₁ ↦ ‖(epiCount c₁ (isoClassProdEquiv d).1 : ℝ) * p₁ c₁‖) :=
    (hm₁ _).congr fun c₁ ↦ (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp₁ c₁))).symm
  have hn₂ : Summable (fun c₂ ↦ ‖(epiCount c₂ (isoClassProdEquiv d).2 : ℝ) * p₂ c₂‖) :=
    (hm₂ _).congr fun c₂ ↦ (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp₂ c₂))).symm
  rw [momentOf_apply, momentOf_apply, momentOf_apply,
    tsum_mul_tsum_of_summable_norm hn₁ hn₂, ← isoClassProdEquiv.tsum_eq]
  exact tsum_congr fun c ↦ by rw [epiCount_prod c d]; push_cast; ring
theorem absMuSum_prod (d h : IsoClass (C₁ × C₂)) :
    absMuSum d h =
      absMuSum (isoClassProdEquiv d).1 (isoClassProdEquiv h).1 *
        absMuSum (isoClassProdEquiv d).2 (isoClassProdEquiv h).2 := by
  classical
  rw [← isoClassMk_isoClassRep d, ← isoClassMk_isoClassRep h]
  let D := isoClassRep d; let H := isoClassRep h
  rw [show isoClassMk D = isoClassMk (D.1, D.2) from rfl,
    show isoClassMk H = isoClassMk (H.1, H.2) from rfl, isoClassProdEquiv_mk,
    isoClassProdEquiv_mk, absMuSum_isoClassMk, absMuSum_isoClassMk, absMuSum_isoClassMk,
    Finset.sum_mul_sum, ← Finset.sum_product']
  let o := epiQuotientProdOrderIso (H.1, H.2); refine Finset.sum_bij (fun Q _ ↦ o Q)
    (fun Q hQ ↦ by
      simpa [Finset.mem_product, Finset.mem_filter, targetIso_epiQuotientProdOrderIso_iff] using hQ)
    (fun _ _ _ _ hEq ↦ o.injective hEq)
    (fun P hP ↦ ⟨o.symm P, by simpa [o, Finset.mem_filter, Finset.mem_product,
      targetIso_epiQuotientProdOrderIso_iff] using hP, o.apply_symm_apply P⟩)
    (fun Q _ ↦ by
      have hmu := mu_orderIso (𝕜 := ℝ) o Q ⊤
      rw [epiQuotientProdOrderIso_top, ← IncidenceAlgebra.mu_prod_mu,
        IncidenceAlgebra.prod_apply] at hmu
      rw [← hmu, abs_mul])
/-- Separable product well-behavedness on `C₁ × C₂`. -/
theorem MomentFunction.IsWellBehaved.prod {M₁ : MomentFunction C₁} {M₂ : MomentFunction C₂}
    (hM₁ : M₁.IsWellBehaved) (hM₂ : M₂.IsWellBehaved) :
    MomentFunction.IsWellBehaved
      (fun c : IsoClass (C₁ × C₂) ↦ M₁ (isoClassProdEquiv c).1 * M₂ (isoClassProdEquiv c).2) := by
  intro d
  have hSumm := summable_prod_mul_of_nonneg
    (fun q₁ ↦ mul_nonneg (div_nonneg (absMuSum_nonneg _ q₁) (Nat.cast_nonneg _)) (abs_nonneg _))
    (fun q₂ ↦ mul_nonneg (div_nonneg (absMuSum_nonneg _ q₂) (Nat.cast_nonneg _)) (abs_nonneg _))
    (hM₁ (isoClassProdEquiv d).1) (hM₂ (isoClassProdEquiv d).2)
  rw [← isoClassProdEquiv.symm.summable_iff]; refine hSumm.congr fun q ↦ ?_
  have habs := absMuSum_prod d (isoClassProdEquiv.symm q)
  have haut := autCard_prod (isoClassProdEquiv.symm q)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at habs haut ⊢
  rw [habs, haut, abs_mul, Nat.cast_mul]; ring
end ProdMoments
end ProductAndEquivalenceMoments

/-! #### Structured-object pushforward well-behavedness -/

section StructuredPushforward
namespace StructuredObj
variable {C : Type u} [Category.{v, u} C] [IsDiamondCategory C]
  (F : C ⥤ Type w) [∀ X, Finite (F.obj X)]
/-- Base isomorphism-class projection `IsoClass (StructuredObj F) → IsoClass C`. -/
noncomputable def projIsoClass (z : IsoClass (StructuredObj F)) : IsoClass C :=
  isoClassMk (isoClassRep z).base
@[simp] theorem projIsoClass_mk (X : StructuredObj F) :
    projIsoClass F (isoClassMk X) = isoClassMk X.base :=
  isoClassMk_eq_iff.mpr ⟨(forget F).mapIso (isoClassRepIso X)⟩
/-- Pushforward moment function `N : MomentFunction C` summing `M [(G, x)]` over `x : F.obj G`. -/
noncomputable def pushforwardMoment (M : MomentFunction (StructuredObj F)) : MomentFunction C := by
  classical
  exact fun c ↦ ∑ x ∈ (Set.toFinite (Set.univ : Set (F.obj (isoClassRep c)))).toFinset,
    M (isoClassMk ⟨isoClassRep c, x⟩)
theorem pushforwardMoment_def (M : MomentFunction (StructuredObj F)) :
    pushforwardMoment F M = fun c ↦
      ∑ x ∈ (Set.toFinite (Set.univ : Set (F.obj (isoClassRep c)))).toFinset,
        M (isoClassMk ⟨isoClassRep c, x⟩) := by classical rfl
@[simp] theorem pushforwardMoment_isoClassMk (M : MomentFunction (StructuredObj F)) (G : C) :
    pushforwardMoment F M (isoClassMk G) =
      ∑ x ∈ (Set.toFinite (Set.univ : Set (F.obj G))).toFinset, M (isoClassMk ⟨G, x⟩) := by
  classical
  rw [pushforwardMoment_def]; let e := isoClassRepIso G
  refine Finset.sum_bij (fun x _ ↦ F.map e.hom x) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ by simpa [← types_comp_apply, ← F.map_comp] using congrArg (F.map e.inv) h)
    (fun y _ ↦ ⟨F.map e.inv y, by simp, by simp [← types_comp_apply, ← F.map_comp]⟩)
    (fun _ _ ↦ congrArg M (isoClassMk_eq_iff.mpr ⟨isoMk e rfl⟩))
private theorem orbit_stabilizer_card {F : C ⥤ Type w} [∀ X, Finite (F.obj X)] (H : C)
    (y₀ : F.obj H) :
    Nat.card {y : F.obj H //
        isoClassMk (⟨H, y⟩ : StructuredObj F) = isoClassMk ⟨H, y₀⟩} *
      autCard (isoClassMk (⟨H, y₀⟩ : StructuredObj F)) = autCard (isoClassMk H) := by
  rw [autCard_isoClassMk, autCard_isoClassMk, Nat.card_congr (isoEquiv ⟨H, y₀⟩ ⟨H, y₀⟩),
    ← Nat.card_prod]
  let Orbit := {y : F.obj H // isoClassMk (⟨H, y⟩ : StructuredObj F) = isoClassMk ⟨H, y₀⟩}
  have hAct (u : Orbit) : ∃ σ : H ≅ H, F.map σ.hom y₀ = u.1 :=
    let ⟨i⟩ := isoClassMk_eq_iff.mp u.2.symm; ⟨(forget F).mapIso i, i.hom.map_fiber⟩
  let sec (u : Orbit) : H ≅ H := (hAct u).choose
  have hsec (u : Orbit) : F.map (sec u).hom y₀ = u.1 := (hAct u).choose_spec
  have hmk (σ : H ≅ H) :
      isoClassMk (⟨H, F.map σ.hom y₀⟩ : StructuredObj F) = isoClassMk ⟨H, y₀⟩ :=
    isoClassMk_eq_iff.mpr ⟨(@isoMk C _ F ⟨H, y₀⟩ ⟨H, F.map σ.hom y₀⟩ σ rfl).symm⟩
  refine Nat.card_congr
    { toFun := fun p : Orbit × {e : H ≅ H // F.map e.hom y₀ = y₀} ↦ p.2.1 ≪≫ sec p.1
      invFun := fun σ ↦ let u : Orbit := ⟨F.map σ.hom y₀, hmk σ⟩; (u, ⟨σ ≪≫ (sec u).symm, by
        change F.map (σ.hom ≫ (sec u).inv) y₀ = y₀
        rw [F.map_comp, types_comp_apply]; change F.map (sec u).inv u.1 = y₀
        rw [← hsec u, ← types_comp_apply (F.map (sec u).hom), ← F.map_comp,
          (sec u).hom_inv_id, F.map_id, types_id_apply]⟩)
      left_inv := fun ⟨u, τ⟩ ↦ by
        have hu : (⟨F.map (τ.1 ≪≫ sec u).hom y₀, hmk (τ.1 ≪≫ sec u)⟩ : Orbit) = u := by
          ext; change F.map (τ.1.hom ≫ (sec u).hom) y₀ = u.1
          rw [F.map_comp, types_comp_apply, τ.2, hsec u]
        refine _root_.Prod.ext hu (Subtype.ext <| Iso.ext ?_)
        change (τ.1.hom ≫ (sec u).hom) ≫ (sec _).inv = τ.1.hom
        rw [hu, Category.assoc, (sec u).hom_inv_id, Category.comp_id]
      right_inv := fun _ ↦ Iso.ext (by simp) }
private theorem exists_fiber_iso_of_proj {h : IsoClass C} {z : IsoClass (StructuredObj F)}
    (hz : projIsoClass F z = h) :
    ∃ y₀ : F.obj (isoClassRep h), isoClassMk (⟨isoClassRep h, y₀⟩ : StructuredObj F) = z := by
  rw [← isoClassMk_isoClassRep z] at hz ⊢; rw [projIsoClass_mk] at hz
  obtain ⟨e⟩ : Nonempty ((isoClassRep z).base ≅ isoClassRep h) := by
    rw [← isoClassMk_eq_iff, hz, isoClassMk_isoClassRep]
  exact ⟨F.map e.hom (isoClassRep z).fiber, isoClassMk_eq_iff.mpr ⟨(isoMk e rfl).symm⟩⟩
private theorem finite_fiber_projIsoClass (h : IsoClass C) :
    Finite {z : IsoClass (StructuredObj F) // projIsoClass F z = h} :=
  Finite.of_surjective (fun y : F.obj (isoClassRep h) ↦ (⟨isoClassMk ⟨isoClassRep h, y⟩,
    by simp⟩ : {z : IsoClass (StructuredObj F) // projIsoClass F z = h}))
    fun ⟨_, hz⟩ ↦ let ⟨y₀, hy₀⟩ := exists_fiber_iso_of_proj F hz; ⟨y₀, Subtype.ext hy₀⟩
private theorem sum_fiber_eq_sum_obj (h : IsoClass C) (Φ : IsoClass (StructuredObj F) → ℝ) :
    (∑' z : {z : IsoClass (StructuredObj F) | projIsoClass F z = h}, Φ z.1 / (autCard z.1 : ℝ)) =
    (∑ y ∈ fUniv (F.obj (isoClassRep h)), Φ (isoClassMk ⟨isoClassRep h, y⟩)) / (autCard h : ℝ) := by
  classical
  let H := isoClassRep h; let Fib := {z : IsoClass (StructuredObj F) | projIsoClass F z = h}
  have _ : Finite Fib := finite_fiber_projIsoClass F h; let _ : Fintype Fib := Fintype.ofFinite Fib
  let fibMap : F.obj H → Fib := fun y ↦ ⟨isoClassMk ⟨H, y⟩, by simp [Fib, H]⟩
  rw [tsum_fintype, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_fiberwise_of_maps_to
    (g := fibMap) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) (s := fUniv (F.obj H))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  obtain ⟨y₀, hy₀⟩ := exists_fiber_iso_of_proj F z.2
  obtain rfl : z = fibMap y₀ := Subtype.ext hy₀.symm
  let w₀ := isoClassMk (⟨H, y₀⟩ : StructuredObj F)
  let S := (fUniv (F.obj H)).filter (fun y ↦ fibMap y = fibMap y₀)
  have hcongr : ∑ y ∈ S, Φ (isoClassMk ⟨H, y⟩) * (autCard h : ℝ)⁻¹ =
      (S.card : ℝ) * (Φ w₀ * (autCard h : ℝ)⁻¹) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_congr rfl fun y hy ↦ by
      simp only [S, Finset.mem_filter, Subtype.ext_iff, fibMap] at hy; rw [hy.2]
  have hCardEq : S.card = Nat.card {y : F.obj H //
      isoClassMk (⟨H, y⟩ : StructuredObj F) = w₀} := by
    rw [← Nat.card_eq_finsetCard S]; exact Nat.card_congr
      { toFun := fun y ↦ ⟨y.1, congrArg Subtype.val (Finset.mem_filter.mp y.2).2⟩
        invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨by simp [fUniv], Subtype.ext y.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hOS := orbit_stabilizer_card H y₀; rw [isoClassMk_isoClassRep h, ← hCardEq] at hOS
  have hOSr : (S.card : ℝ) * (autCard w₀ : ℝ) = (autCard h : ℝ) := by exact_mod_cast hOS
  rw [hcongr]; change Φ w₀ / (autCard w₀ : ℝ) = _
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (autCard_pos _).ne'),
    show (S.card : ℝ) * (Φ w₀ * (autCard h : ℝ)⁻¹) * (autCard w₀ : ℝ) =
      (S.card : ℝ) * (autCard w₀ : ℝ) * (autCard h : ℝ)⁻¹ * Φ w₀ by ring,
    hOSr, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (autCard_pos h).ne'), one_mul]
private theorem absMuSum_structured_eq (W X : StructuredObj F)
    [dEq : DecidableEq (EpiQuotient X.base)]
    [DecidablePred (fun Q : EpiQuotient X.base ↦ ((epiQuotientOrderIso X).symm Q).TargetIso W)] :
    absMuSum (isoClassMk W) (isoClassMk X) =
      ∑ Q ∈ (fUniv (EpiQuotient X.base)).filter
        (fun Q ↦ ((epiQuotientOrderIso X).symm Q).TargetIso W), |IncidenceAlgebra.mu ℝ Q ⊤| := by
  classical
  rw [absMuSum_isoClassMk]
  have hsum := sum_filter_eq_of_orderIso (P := fun Q ↦ Q.TargetIso W)
    (Q := fun Q ↦ ((epiQuotientOrderIso X).symm Q).TargetIso W) (epiQuotientOrderIso X) ⊤
    (fun Q' ↦ by rw [(epiQuotientOrderIso X).symm_apply_apply]) abs
  rw [epiQuotientOrderIso_top] at hsum
  exact hsum.trans <| Finset.sum_congr (by ext; simp only [Finset.mem_filter]) fun _ _ ↦
    congrArg abs (mu_congr_decEq _ dEq _ ⊤)
private theorem summable_proj_partition (f : IsoClass (StructuredObj F) → ℝ) (hf : ∀ z, 0 ≤ f z) :
    Summable f ↔ Summable fun h : IsoClass C ↦
      ∑' z : {z : IsoClass (StructuredObj F) | projIsoClass F z = h}, f z.1 := by
  rw [summable_partition hf (s := fun h ↦ {z | projIsoClass F z = h})
    (fun z ↦ ⟨projIsoClass F z, rfl, fun _ hh ↦ hh.symm⟩)]
  exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨fun h ↦
    have : Finite {z : IsoClass (StructuredObj F) | projIsoClass F z = h} :=
      finite_fiber_projIsoClass F h
    Summable.of_finite, h2⟩⟩
private theorem absMuSum_le_sum_structured (D H : C) (y : F.obj H) :
    absMuSum (isoClassMk D) (isoClassMk H) ≤ ∑ x₀ ∈ fUniv (F.obj D),
      absMuSum (isoClassMk (⟨D, x₀⟩ : StructuredObj F))
        (isoClassMk (⟨H, y⟩ : StructuredObj F)) := by
  classical
  rw [absMuSum_isoClassMk]; simp_rw [absMuSum_structured_eq]
  calc ∑ Q ∈ (fUniv (EpiQuotient H)).filter (fun Q ↦ Q.TargetIso D), |IncidenceAlgebra.mu ℝ Q ⊤|
    _ ≤ ∑ Q ∈ fUniv (EpiQuotient H), ∑ x₀ ∈ fUniv (F.obj D),
          if ((epiQuotientOrderIso ⟨H, y⟩).symm Q).TargetIso ⟨D, x₀⟩ then
            |IncidenceAlgebra.mu ℝ Q ⊤| else 0 := by
        rw [Finset.sum_filter]; refine Finset.sum_le_sum fun Q _ ↦ ?_
        split_ifs with hQ
        · obtain ⟨x₀, hx₀⟩ := exists_fiber_targetIso_of_base (⟨H, y⟩ : StructuredObj F) hQ
          exact (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> positivity)
            (by simp [fUniv] : x₀ ∈ fUniv (F.obj D))).trans'
            (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hx₀ h])
        · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    _ = ∑ x₀ ∈ fUniv (F.obj D), ∑ Q ∈ (fUniv (EpiQuotient H)).filter
          (fun Q ↦ ((epiQuotientOrderIso ⟨H, y⟩).symm Q).TargetIso ⟨D, x₀⟩),
          |IncidenceAlgebra.mu ℝ Q ⊤| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
private theorem isWellBehaved_pushforwardMoment {M : MomentFunction (StructuredObj F)}
    (hM : ∀ z, 0 ≤ M z) (hMwb : M.IsWellBehaved) :
    (pushforwardMoment F M).IsWellBehaved := by
  classical
  intro d; let D := isoClassRep d
  let g (x₀ : F.obj D) (h : IsoClass C) : ℝ :=
    (∑ y ∈ fUniv (F.obj (isoClassRep h)),
      absMuSum (isoClassMk (⟨D, x₀⟩ : StructuredObj F))
        (isoClassMk (⟨isoClassRep h, y⟩ : StructuredObj F)) *
        M (isoClassMk (⟨isoClassRep h, y⟩ : StructuredObj F))) / (autCard h : ℝ)
  have hgSumm : ∀ x₀ ∈ fUniv (F.obj D), Summable (g x₀) := fun x₀ _ ↦ by
    let w₀ := isoClassMk (⟨D, x₀⟩ : StructuredObj F)
    refine ((summable_proj_partition F _ (fun z ↦ mul_nonneg
      (div_nonneg (absMuSum_nonneg w₀ z) (Nat.cast_nonneg _))
      (abs_nonneg (M z)))).mp (hMwb w₀)).congr fun h ↦ ?_
    simpa [abs_of_nonneg (hM _), mul_div_right_comm] using
      sum_fiber_eq_sum_obj F h (fun z ↦ absMuSum w₀ z * M z)
  refine Summable.of_nonneg_of_le
    (fun h ↦ mul_nonneg (div_nonneg (absMuSum_nonneg d h) (Nat.cast_nonneg _)) (abs_nonneg _))
    (fun h ↦ ?_) (summable_sum hgSumm)
  let H := isoClassRep h
  have hSumY : ∑ y ∈ fUniv (F.obj H), absMuSum d h * M (isoClassMk ⟨H, y⟩) ≤
      ∑ x₀ ∈ fUniv (F.obj D), ∑ y ∈ fUniv (F.obj H),
        absMuSum (isoClassMk (⟨D, x₀⟩ : StructuredObj F)) (isoClassMk ⟨H, y⟩) *
          M (isoClassMk ⟨H, y⟩) := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (hM _)
    rw [← isoClassMk_isoClassRep d, ← isoClassMk_isoClassRep h]
    exact absMuSum_le_sum_structured F D H y
  rw [abs_of_nonneg (by rw [pushforwardMoment_def]; exact Finset.sum_nonneg fun _ _ ↦ hM _),
    pushforwardMoment_def, div_eq_mul_inv, mul_right_comm]
  dsimp only; rw [Finset.mul_sum]
  simpa [g, div_eq_mul_inv, Finset.sum_mul] using
    mul_le_mul_of_nonneg_right hSumY (inv_nonneg.mpr (Nat.cast_nonneg (autCard h)))
private theorem isWellBehaved_of_pushforwardMoment {M : MomentFunction (StructuredObj F)}
    (hM : ∀ z, 0 ≤ M z) (hNwb : (pushforwardMoment F M).IsWellBehaved) :
    M.IsWellBehaved := by
  classical
  intro w₀; let d := isoClassMk (isoClassRep w₀).base
  have hBound (z : IsoClass (StructuredObj F)) : absMuSum w₀ z ≤ absMuSum d (projIsoClass F z) := by
    rw [← isoClassMk_isoClassRep z, ← isoClassMk_isoClassRep w₀, projIsoClass_mk,
      absMuSum_structured_eq, absMuSum_isoClassMk]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
    have hT := targetIso_of_structuredObj (by simpa [Finset.mem_filter] using hQ)
    rw [OrderIso.apply_symm_apply] at hT; simpa [Finset.mem_filter] using hT
  have hDomSumm : Summable (fun z : IsoClass (StructuredObj F) ↦
      absMuSum d (projIsoClass F z) / (autCard z : ℝ) * M z) := by
    rw [summable_proj_partition F _ (fun z ↦ mul_nonneg
      (div_nonneg (absMuSum_nonneg _ _) (Nat.cast_nonneg _)) (hM z))]
    refine (hNwb d).congr fun h ↦ ?_
    have hfib := sum_fiber_eq_sum_obj F h (fun z ↦ absMuSum d (projIsoClass F z) * M z)
    rw [abs_of_nonneg (by rw [pushforwardMoment_def]; exact Finset.sum_nonneg fun _ _ ↦ hM _),
      pushforwardMoment_def, div_mul_eq_mul_div, Finset.mul_sum]
    calc (∑ x ∈ fUniv (F.obj (isoClassRep h)),
          absMuSum d h * M (isoClassMk ⟨isoClassRep h, x⟩)) / (autCard h : ℝ)
      _ = (∑ y ∈ fUniv (F.obj (isoClassRep h)),
            absMuSum d (projIsoClass F (isoClassMk ⟨isoClassRep h, y⟩)) *
              M (isoClassMk ⟨isoClassRep h, y⟩)) / (autCard h : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun y _ ↦ by
            rw [projIsoClass_mk, isoClassMk_isoClassRep]
      _ = _ := by rw [← hfib]; exact tsum_congr fun _ ↦ mul_div_right_comm _ _ _
  refine Summable.of_nonneg_of_le
    (fun z ↦ mul_nonneg (div_nonneg (absMuSum_nonneg _ _) (Nat.cast_nonneg _)) (abs_nonneg _))
    (fun z ↦ ?_) hDomSumm
  rw [abs_of_nonneg (hM z)]; exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hBound z) (Nat.cast_nonneg _)) (hM z)
/-- A nonnegative `M` on `StructuredObj F` is well-behaved iff its pushforward on `C` is. -/
theorem isWellBehaved_iff_pushforwardMoment {M : MomentFunction (StructuredObj F)}
    (hM : ∀ z, 0 ≤ M z) :
    M.IsWellBehaved ↔ (pushforwardMoment F M).IsWellBehaved :=
  ⟨isWellBehaved_pushforwardMoment F hM, isWellBehaved_of_pushforwardMoment F hM⟩
end StructuredObj
end StructuredPushforward

/-! #### Möbius inversion and moment uniqueness -/

section Uniqueness
variable {C : Type u} [Category.{v, u} C] [IsDiamondCategory C]
/-- Absolute summability of the Möbius inversion series for any well-behaved moment function. -/
theorem summable_signedMuSum_mul_momentOf {M : MomentFunction C} (hWB : M.IsWellBehaved)
    (d : IsoClass C) :
    Summable (fun h : IsoClass C ↦ signedMuSum d h / (autCard h : ℝ) * M h) :=
  Summable.of_norm_bounded (hWB d) fun h ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]; exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_signedMuSum_le_absMuSum d h) (Nat.cast_nonneg _))
      (abs_nonneg _)
private theorem summable_signedMuSum_mul_momentOf_prod {p : IsoClass C → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hm : HasMoments p) (hWB : (momentOf p).IsWellBehaved) (d : IsoClass C) :
    Summable (fun q : IsoClass C × IsoClass C ↦
      signedMuSum d q.1 / (autCard q.1 : ℝ) * ((epiCount q.2 q.1 : ℝ) * p q.2)) := by
  let aTerm : IsoClass C × IsoClass C → ℝ := fun q ↦
    absMuSum d q.1 / (autCard q.1 : ℝ) * ((epiCount q.2 q.1 : ℝ) * p q.2)
  have h1 (h : IsoClass C) : Summable (fun c : IsoClass C ↦ aTerm (h, c)) :=
    (hasMoments_iff.mp hm h).mul_left (absMuSum d h / (autCard h : ℝ))
  have h2 : Summable (fun h : IsoClass C ↦ ∑' c : IsoClass C, aTerm (h, c)) :=
    (hWB d).congr fun h ↦ by
      simp only [aTerm, tsum_mul_left, ← momentOf_apply, abs_of_nonneg (momentOf_nonneg hp h)]
  have hA : Summable aTerm :=
    (summable_prod_of_nonneg fun q ↦ mul_nonneg (div_nonneg (absMuSum_nonneg d q.1)
      (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (hp q.2))).mpr ⟨h1, h2⟩
  refine Summable.of_norm_bounded hA fun ⟨h, c⟩ ↦ ?_
  simp only [aTerm, Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg (hp c)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (abs_signedMuSum_le_absMuSum d h) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (hp c))
private noncomputable def targetIsoClass {X : C} (P : EpiQuotient X) : IsoClass C :=
  Quotient.liftOn' P (fun q : EpiOut X ↦ isoClassMk q.target) fun _ _ h ↦
    isoClassMk_eq_iff.mpr ⟨(EpiOut.antisymmRel_iff.mp h).choose.symm⟩
private theorem targetIso_iff_targetIsoClass {X : C} (P : EpiQuotient X) (h : IsoClass C) :
    P.TargetIso (isoClassRep h) ↔ targetIsoClass P = h := by
  induction P using EpiQuotient.ind with | h q =>
  change Nonempty (q.target ≅ isoClassRep h) ↔ isoClassMk q.target = h
  rw [← isoClassMk_eq_iff, isoClassMk_isoClassRep]
private theorem signedMuSum_eq_sum_Iic (D : C) {X : C} (P : EpiQuotient X)
    [dEq : DecidableEq (EpiQuotient X)]
    [∀ P' : EpiQuotient X, DecidablePred (fun R : EpiQuotient X ↦ R ≤ P' ∧ R.TargetIso D)] :
    signedMuSum (isoClassMk D) (targetIsoClass P) =
      ∑ R ∈ (fUniv (EpiQuotient X)).filter (fun R ↦ R ≤ P ∧ R.TargetIso D),
        IncidenceAlgebra.mu ℝ R P := by
  classical
  induction P using EpiQuotient.ind with | h q =>
  change signedMuSum (isoClassMk D) (isoClassMk q.target) = _; rw [signedMuSum_isoClassMk]
  let io := EpiQuotient.iicOrderIso q; refine Finset.sum_bij (fun G _ ↦ (io.symm G).1)
    (fun G hG ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and] at hG ⊢
      exact ⟨(io.symm G).2, (EpiQuotient.targetIso_iicOrderIso_symm_iff q G D).mpr hG⟩)
    (fun _ _ _ _ hEq ↦ io.symm.injective (Subtype.ext hEq))
    (fun R hR ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and] at hR
      have hT : ((io.symm (io ⟨R, hR.1⟩)).1).TargetIso D := by
        simpa [io.symm_apply_apply] using hR.2
      exact ⟨io ⟨R, hR.1⟩, Finset.mem_filter.mpr
        ⟨by simp, (EpiQuotient.targetIso_iicOrderIso_symm_iff q _ D).mp hT⟩,
        congrArg Subtype.val (io.symm_apply_apply ⟨R, hR.1⟩)⟩)
    (fun G _ ↦ (EpiQuotient.mu_iicOrderIso_symm_eq_mu_top q G).symm.trans
      (mu_congr_decEq _ dEq _ _))
private theorem sum_filter_le_mu_eq_ite {α : Type*} [PartialOrder α] [Finite α]
    [LocallyFiniteOrder α] [OrderTop α] [DecidableEq α] (Q : α → Prop) [DecidablePred Q]
    [∀ R P : α, Decidable (R ≤ P ∧ Q R)] :
    ∑ P ∈ fUniv α, ∑ R ∈ (fUniv α).filter (fun R ↦ R ≤ P ∧ Q R), IncidenceAlgebra.mu ℝ R P =
      if Q ⊤ then (1 : ℝ) else 0 := by
  classical
  have hSwap : (∑ P ∈ fUniv α, ∑ R ∈ (fUniv α).filter (fun R ↦ R ≤ P ∧ Q R),
        IncidenceAlgebra.mu ℝ R P) =
      ∑ R ∈ (fUniv α).filter Q, ∑ P ∈ Finset.Icc R ⊤, IncidenceAlgebra.mu ℝ R P := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R _ ↦ ?_
    split_ifs with hR
    · simp_rw [hR, and_true, ← Finset.sum_filter]; congr 1; ext P; simp [fUniv]
    · exact Finset.sum_eq_zero fun P _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hR
  rw [hSwap]; simp_rw [IncidenceAlgebra.sum_Icc_mu_right]; split_ifs with hQT
  · rw [Finset.sum_eq_single ⊤ (fun R _ hR ↦ by simp [hR])
      (fun h ↦ absurd (by simp [fUniv, hQT]) h)]; simp
  · exact Finset.sum_eq_zero fun R hR ↦ by
      simp [show R ≠ ⊤ from fun hEq ↦ hQT (hEq ▸ (Finset.mem_filter.mp hR).2)]
private theorem moment_inversion_inner_coeff (c d : IsoClass C) [DecidableEq (IsoClass C)] :
    (∑' h : IsoClass C, signedMuSum d h / (autCard h : ℝ) * (epiCount c h : ℝ)) =
      if c = d then 1 else 0 := by
  classical
  let X := isoClassRep c; let univX := fUniv (EpiQuotient X)
  have hTerm (h : IsoClass C) :
      signedMuSum d h / (autCard h : ℝ) * (epiCount c h : ℝ) =
        ∑ P ∈ univX.filter (fun P ↦ targetIsoClass P = h),
          ∑ R ∈ univX.filter (fun R ↦ R ≤ P ∧ R.TargetIso (isoClassRep d)),
            IncidenceAlgebra.mu ℝ R P := by
    have hSubCard : Nat.card {P : EpiQuotient X // P.TargetIso (isoClassRep h)} =
        (univX.filter (fun P ↦ targetIsoClass P = h)).card := by
      rw [← Nat.card_eq_finsetCard]; exact Nat.card_congr
        { toFun := fun P ↦ ⟨P.1, by simp [univX, (targetIso_iff_targetIsoClass P.1 h).mp P.2]⟩
          invFun := fun P ↦
            ⟨P.1, (targetIso_iff_targetIsoClass P.1 h).mpr (Finset.mem_filter.mp P.2).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hEpi : (epiCount c h : ℝ) / (autCard h : ℝ) =
        ((univX.filter (fun P ↦ targetIsoClass P = h)).card : ℝ) := by
      rw [epiCount_def, autCard_def, natCard_epi_eq_mul_aut X (isoClassRep h), hSubCard,
        Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (autCard_pos h).ne')]
    have hSumP : ∑ P ∈ univX.filter (fun P ↦ targetIsoClass P = h),
        ∑ R ∈ univX.filter (fun R ↦ R ≤ P ∧ R.TargetIso (isoClassRep d)),
          IncidenceAlgebra.mu ℝ R P =
        ((univX.filter (fun P ↦ targetIsoClass P = h)).card : ℝ) * signedMuSum d h := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun P hP ↦ ?_
      have hEq := (signedMuSum_eq_sum_Iic (isoClassRep d) P).symm
      rw [isoClassMk_isoClassRep d, (Finset.mem_filter.mp hP).2] at hEq; exact hEq
    rw [hSumP, ← hEpi]; ring
  simp_rw [hTerm]
  rw [tsum_eq_sum (s := univX.image targetIsoClass) fun h hh ↦ by
      rw [Finset.filter_eq_empty_iff.mpr fun P hP hEq ↦ hh (Finset.mem_image.mpr ⟨P, hP, hEq⟩),
        Finset.sum_empty],
    Finset.sum_fiberwise_of_maps_to (g := targetIsoClass) fun _ hP ↦ Finset.mem_image_of_mem _ hP,
    sum_filter_le_mu_eq_ite (α := EpiQuotient X) (fun R ↦ R.TargetIso (isoClassRep d))]
  have hTopIff : (⊤ : EpiQuotient X).TargetIso (isoClassRep d) ↔ c = d := by
    simp only [X, EpiQuotient.targetIso_top_iff, ← isoClassMk_eq_iff, isoClassMk_isoClassRep]
  by_cases hcd : c = d <;> simp [hTopIff, hcd]
/-- Explicit Rota--Möbius inversion recovering a nonnegative mass function `p` from `momentOf p`. -/
theorem moment_inversion_eq {p : IsoClass C → ℝ} (hp : ∀ c, 0 ≤ p c) (hm : HasMoments p)
    (hWB : (momentOf p).IsWellBehaved) (d : IsoClass C) :
    p d = ∑' h : IsoClass C, signedMuSum d h / (autCard h : ℝ) * momentOf p h := by
  classical
  have hSumm := summable_signedMuSum_mul_momentOf_prod hp hm hWB d
  rw [show (∑' h : IsoClass C, signedMuSum d h / (autCard h : ℝ) * momentOf p h) =
      ∑' c : IsoClass C, ∑' h : IsoClass C,
        signedMuSum d h / (autCard h : ℝ) * ((epiCount c h : ℝ) * p c) by
      simp_rw [momentOf_apply, ← tsum_mul_left]; exact hSumm.tsum_comm.symm]
  have hInner (c : IsoClass C) :
      (∑' h : IsoClass C, signedMuSum d h / (autCard h : ℝ) * ((epiCount c h : ℝ) * p c)) =
        if c = d then p d else 0 := by
    rw [show (∑' h : IsoClass C, signedMuSum d h / (autCard h : ℝ) * ((epiCount c h : ℝ) * p c)) =
        (∑' h : IsoClass C, signedMuSum d h / (autCard h : ℝ) * (epiCount c h : ℝ)) * p c by
        rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring,
      moment_inversion_inner_coeff c d]
    split_ifs with hcd <;> simp [hcd]
  simp_rw [hInner, tsum_ite_eq]
/-- **Moment uniqueness in diamond categories** (Sawin--Wood): two nonnegative mass functions on
`IsoClass C` with finite moments and equal well-behaved moment functions are equal. -/
theorem eq_of_momentOf_eq_of_isWellBehaved {p₁ p₂ : IsoClass C → ℝ} {M : MomentFunction C}
    (hp₁ : ∀ c, 0 ≤ p₁ c) (hp₂ : ∀ c, 0 ≤ p₂ c) (hm₁ : HasMoments p₁) (hm₂ : HasMoments p₂)
    (hM₁ : momentOf p₁ = M) (hM₂ : momentOf p₂ = M) (hWB : M.IsWellBehaved) : p₁ = p₂ :=
  funext fun d ↦ by
    rw [moment_inversion_eq hp₁ hm₁ (hM₁.symm ▸ hWB) d,
      moment_inversion_eq hp₂ hm₂ (hM₂.symm ▸ hWB) d, hM₁, hM₂]
/-- Probability-mass-function uniqueness corollary for `PMF (IsoClass C)`. -/
theorem PMF.eq_of_momentOf_eq_of_isWellBehaved {ν₁ ν₂ : PMF (IsoClass C)} {M : MomentFunction C}
    (hm₁ : HasMoments (fun c ↦ (ν₁ c).toReal)) (hm₂ : HasMoments (fun c ↦ (ν₂ c).toReal))
    (hM₁ : momentOf (fun c ↦ (ν₁ c).toReal) = M) (hM₂ : momentOf (fun c ↦ (ν₂ c).toReal) = M)
    (hWB : M.IsWellBehaved) : ν₁ = ν₂ :=
  PMF.ext fun c ↦ (ENNReal.toReal_eq_toReal_iff' (ν₁.apply_ne_top c) (ν₂.apply_ne_top c)).mp <|
    congrFun (CategoryTheory.eq_of_momentOf_eq_of_isWellBehaved
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hm₁ hm₂ hM₁ hM₂ hWB) c
end Uniqueness

/-! ### 4. Concrete diamond category instances and non-vacuity witnesses -/

section Examples
private theorem subsingleton_epiQuotient_discrete {α : Type u} (X : Discrete α) :
    Subsingleton (EpiQuotient X) :=
  ⟨EpiQuotient.ind fun q₁ ↦ EpiQuotient.ind fun q₂ ↦
    have h₁ : q₁.target = X := Discrete.ext (Discrete.eq_of_hom q₁.hom).symm
    have h₂ : q₂.target = X := Discrete.ext (Discrete.eq_of_hom q₂.hom).symm
    le_antisymm
      (EpiQuotient.mk_le_mk_iff.mpr ⟨eqToHom (h₂.trans h₁.symm), Subsingleton.elim _ _⟩)
      (EpiQuotient.mk_le_mk_iff.mpr ⟨eqToHom (h₁.trans h₂.symm), Subsingleton.elim _ _⟩)⟩
/-- Every finite discrete category is a diamond category. -/
instance Discrete.instIsDiamondCategory {α : Type u} [Finite α] :
    IsDiamondCategory (Discrete α) where
  essSmall := @Discrete.essentiallySmallOfSmall α (small_zero_of_finite α)
  finite_hom _ _ := inferInstance
  finite_epiQuotient X := @Finite.of_subsingleton _ (subsingleton_epiQuotient_discrete X)
  has_lub_Icc {X _ _} A B := have := subsingleton_epiQuotient_discrete X
    ⟨A, by obtain rfl : A = B := Subtype.ext (Subsingleton.elim A.1 B.1); simp⟩
  has_glb_Icc {X _ _} A B := have := subsingleton_epiQuotient_discrete X
    ⟨A, by obtain rfl : A = B := Subtype.ext (Subsingleton.elim A.1 B.1); simp⟩
/-- Order isomorphism `EpiQuotient x ≃o (Set.Ici x)ᵒᵈ` in a thin preorder category. -/
def Preorder.epiQuotientOrderIsoIciDual {α : Type u} [PartialOrder α] (x : α) :
    EpiQuotient x ≃o (Set.Ici x)ᵒᵈ where
  toFun Q := Quotient.liftOn' Q (fun q : EpiOut x ↦ OrderDual.toDual ⟨q.target, leOfHom q.hom⟩)
    fun _ _ h ↦ let ⟨e, _⟩ := EpiOut.antisymmRel_iff.mp h
      congrArg OrderDual.toDual (Subtype.ext (le_antisymm (leOfHom e.inv) (leOfHom e.hom)))
  invFun y := @EpiQuotient.mkHom α _ x (OrderDual.ofDual y).1 (homOfLE (OrderDual.ofDual y).2)
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  left_inv := EpiQuotient.ind fun _ ↦
    EpiQuotient.mk_eq_mk_iff.mpr ⟨Iso.refl _, Subsingleton.elim _ _⟩
  right_inv _ := rfl
  map_rel_iff' := @fun Q₁ Q₂ ↦ by
    induction Q₁ using EpiQuotient.ind with | h _ => ?_
    induction Q₂ using EpiQuotient.ind with | h _ => ?_
    simp only [EpiQuotient.mk_le_mk_iff, EpiOut.le_iff]
    exact ⟨fun h ↦ ⟨homOfLE h, Subsingleton.elim _ _⟩, fun ⟨h, _⟩ ↦ leOfHom h⟩
/-- Every finite lattice, viewed as a thin preorder category, is a diamond category. -/
instance Lattice.instIsDiamondCategoryOfFinite {α : Type u} [Lattice α] [Finite α] :
    IsDiamondCategory α where
  essSmall := @essentiallySmall_of_small_of_locallySmall α _ (small_zero_of_finite α) inferInstance
  finite_hom _ _ := Finite.of_subsingleton
  finite_epiQuotient x := Finite.of_equiv _ (Preorder.epiQuotientOrderIsoIciDual x).symm.toEquiv
  has_lub_Icc {x Q₁ Q₂} A B :=
    let e := Preorder.epiQuotientOrderIsoIciDual x; let io := iccOrderIsoOfOrderIso e Q₁ Q₂
    has_lub_Icc_of_orderIso e A B
      ⟨⟨OrderDual.toDual ⟨(OrderDual.ofDual (io A).1).1 ⊓ (OrderDual.ofDual (io B).1).1,
          le_inf (OrderDual.ofDual (io A).1).2 (OrderDual.ofDual (io B).1).2⟩,
          inf_le_of_left_le (io A).2.1, le_inf (io A).2.2 (io B).2.2⟩,
        ⟨(by rintro _ (rfl | rfl); exacts [inf_le_left, inf_le_right]),
          fun _ hU ↦ le_inf (hU (Or.inl rfl)) (hU (Or.inr rfl))⟩⟩
  has_glb_Icc {x Q₁ Q₂} A B :=
    let e := Preorder.epiQuotientOrderIsoIciDual x; let io := iccOrderIsoOfOrderIso e Q₁ Q₂
    has_glb_Icc_of_orderIso e A B
      ⟨⟨OrderDual.toDual ⟨(OrderDual.ofDual (io A).1).1 ⊔ (OrderDual.ofDual (io B).1).1,
          le_sup_of_le_left (OrderDual.ofDual (io A).1).2⟩,
          sup_le (io A).2.1 (io B).2.1, le_sup_of_le_left (io A).2.2⟩,
        ⟨(by rintro _ (rfl | rfl); exacts [le_sup_left, le_sup_right]),
          fun _ hL ↦ sup_le (hL (Or.inl rfl)) (hL (Or.inr rfl))⟩⟩
/-- Non-vacuity witness on `Bool`: `EpiQuotient false` has cardinality `2` and Möbius value `-1`. -/
theorem natCard_epiQuotient_bool_false :
    let _ := Classical.decEq (EpiQuotient false)
    Nat.card (EpiQuotient false) = 2 ∧
      ∃ Q : EpiQuotient false, Q < ⊤ ∧ IncidenceAlgebra.mu ℝ Q ⊤ = -1 := by
  classical
  have eBool : (Set.Ici false)ᵒᵈ ≃ Bool := OrderDual.ofDual.trans
    { toFun := Subtype.val, invFun := fun b ↦ ⟨b, Bool.false_le b⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hCard : Nat.card (EpiQuotient false) = 2 := by
    rw [Nat.card_congr (Preorder.epiQuotientOrderIsoIciDual false).toEquiv, Nat.card_congr eBool]
    simp
  let Q : EpiQuotient false := @EpiQuotient.mkHom Bool _ false true (homOfLE (Bool.false_le true))
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hne : Q ≠ ⊤ := fun hEq ↦ Bool.false_ne_true (le_antisymm (Bool.false_le true)
    (leOfHom (EpiQuotient.mk_eq_mk_iff.mp hEq).choose.inv))
  have hlt : Q < ⊤ := lt_of_le_of_ne le_top hne
  have hIco : Finset.Ico Q (⊤ : EpiQuotient false) = {Q} := by
    ext R; simp only [Finset.mem_Ico, Finset.mem_singleton]
    refine ⟨fun ⟨_, hRtop⟩ ↦ ?_, fun hR ↦ ⟨hR.ge, hR ▸ hlt⟩⟩
    induction R using EpiQuotient.ind with | h r => ?_
    cases hb : r.target
    · exact absurd (EpiQuotient.mk_eq_mk_iff.mpr ⟨eqToIso hb.symm, Subsingleton.elim _ _⟩) hRtop.ne
    · exact EpiQuotient.mk_eq_mk_iff.mpr ⟨eqToIso hb.symm, Subsingleton.elim _ _⟩
  exact ⟨hCard, Q, hlt, by rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hne, hIco,
    Finset.sum_singleton, IncidenceAlgebra.mu_self]⟩
end Examples
end CategoryTheory
