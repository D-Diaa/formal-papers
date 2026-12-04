module

public import PaperLib.AlgebraicTopology.SimplicialSet.CommutativeNerve
public import PaperLib.AlgebraicTopology.SimplicialSet.PrincipalBundle.Classification

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Bundle Morphisms, Five-Term Exact Sequence, and Commutative Nerve Bundles

This module builds on `PaperLib.AlgebraicTopology.SimplicialSet.PrincipalBundle.Classification`
to establish:

1. **Equivariant bundle morphisms and `Z¹(X; A)`-torsor structure**: existence of an
   `NA`-equivariant morphism covering `f : X ⟶ Y` iff `f*([B₂]) = [B₁]`, unique descent of any
   `NA`-equivariant total-space map to the base, and the free transitive action of normalized
   `1`-cocycles `Z¹(X; A)` on `PrincipalBundle.Hom B₁ B₂ f`.
2. **Low-degree five-term exact sequence for `NA ⟶ X_γ ⟶ X`**: over a `0`-reduced base `X`,
   canonical identification `NormalizedCohomology (nerveAddGroup A) A 1 ≃+ (A →+ A)`, the
   transgression homomorphism `d₂ : (A →+ A) →+ NormalizedCohomology X A 2` with
   `d₂(id_A) = [γ]`, and exactness of
   `0 → H¹(X; A) → H¹(X_γ; A) → (A →+ A) → H²(X; A) → H²(X_γ; A)`.
3. **Central commutative-nerve principal bundle**: when `J ∈ Subgroup.center G` has exact finite
   order `d > 0`, `commutativeNerve d G ⟶ barCommutativeNerve d G J hJc` is a principal
   `N(ZMod d)`-bundle with classifying class
   `γ_{G, d} ∈ NormalizedCohomology (N̄(ℤ_d, G)) (ZMod d) 2`, and any map
   `X_γ ⟶ commutativeNerve d G` over a `0`-reduced base commuting with fiber inclusions
   is automatically `N(ZMod d)`-equivariant.

## Main declarations

* `SSet.PrincipalBundle.exists_hom_iff`, `SSet.PrincipalBundle.exists_hom_iff_cohomology`,
  `SSet.PrincipalBundle.existsUnique_base_of_equivariant`, `SSet.PrincipalBundle.Hom.vadd`,
  `SSet.PrincipalBundle.hom_torsor`:
  cohomological existence criterion, unique base descent, and `Z¹(X; A)`-torsor structure on
  equivariant bundle morphisms.
* `SSet.nerveAddGroupCohomologyOneEquiv`, `SSet.twistedProduct.fiberRes`,
  `SSet.twistedProduct.transgression`, `SSet.twistedProduct.transgression_id`,
  `SSet.twistedProduct.proj_pullback_one_injective`,
  `SSet.twistedProduct.exact_cohomology_one`, `SSet.twistedProduct.exact_hom`,
  `SSet.twistedProduct.id_mem_range_fiberRes_iff`,
  `SSet.twistedProduct.exact_cohomology_two`,
  `SSet.twistedProduct.proj_pullback_two_mk_eq_zero`:
  the five-term exact sequence and transgression for `NA ⟶ X_γ ⟶ X`.
* `SSet.barCommutativeNerve.toPrincipalBundle`,
  `SSet.barCommutativeNerve.classifyingClass`,
  `SSet.barCommutativeNerve.exists_iso_twistedProduct`,
  `SSet.twistedProduct.equivariant_of_fiberIncl_comp_eq`:
  principal `N(ZMod d)`-bundle structure on `N(ℤ_d, G) ⟶ N̄(ℤ_d, G)` and automatic equivariance.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace SSet

section BundleMorphisms

namespace PrincipalBundle

variable {X Y : SSet.{u}} {A : Type u} [AddCommGroup A]

/-- An `NA`-equivariant bundle morphism `B₁ → B₂` covering `f : X ⟶ Y` exists iff
`f*([B₂]) = [B₁]` in `NormalizedCohomology X A 2`. -/
theorem exists_hom_iff (B₁ : PrincipalBundle X A) (B₂ : PrincipalBundle Y A) (f : X ⟶ Y) :
    Nonempty (Hom B₁ B₂ f) ↔
      normalizedCohomologyPullback f 2 B₂.classifyingClass = B₁.classifyingClass := by
  rw [(homPullbackEquiv B₁ B₂ f).nonempty_congr]
  have hiso : Nonempty (Hom B₁ (B₂.pullback f) (𝟙 X)) ↔ Nonempty (Iso B₁ (B₂.pullback f)) :=
    ⟨fun ⟨F⟩ ↦ ⟨F.toIso⟩, fun ⟨e⟩ ↦ ⟨e.hom⟩⟩
  rw [hiso, iso_iff_classifyingClass_eq, classifyingClass_pullback, eq_comm]

/-- Unnormalized `Cohomology X A 2` version of `exists_hom_iff`. -/
theorem exists_hom_iff_cohomology (B₁ : PrincipalBundle X A) (B₂ : PrincipalBundle Y A)
    (f : X ⟶ Y) :
    Nonempty (Hom B₁ B₂ f) ↔
      cohomologyPullback f 2 (normalizedCohomologyEquivTwo Y A B₂.classifyingClass) =
        normalizedCohomologyEquivTwo X A B₁.classifyingClass := by
  rw [exists_hom_iff]
  have hnat : cohomologyPullback f 2 (normalizedCohomologyEquivTwo Y A B₂.classifyingClass) =
      normalizedCohomologyEquivTwo X A
        (normalizedCohomologyPullback f 2 B₂.classifyingClass) := by
    obtain ⟨c, hc⟩ := normalizedCohomologyMk_surjective 2 B₂.classifyingClass
    rw [← hc]; rfl
  rw [hnat]
  exact ((normalizedCohomologyEquivTwo X A).injective.eq_iff).symm

/-- Every `NA`-equivariant map `F : B₁.total ⟶ B₂.total` descends to a unique base map `f : X ⟶ Y`
covered by `F`. -/
theorem existsUnique_base_of_equivariant (B₁ : PrincipalBundle X A) (B₂ : PrincipalBundle Y A)
    (F : B₁.total ⟶ B₂.total)
    (heqv : ∀ (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{u} A).obj n) (p : B₁.total.obj n),
      F.app n (B₁.act n a p) = B₂.act n a (F.app n p)) :
    ∃! f : X ⟶ Y, F ≫ B₂.proj = B₁.proj ≫ f := by
  have hindep : ∀ (n : SimplexCategoryᵒᵖ) (p q : B₁.total.obj n),
      B₁.proj.app n p = B₁.proj.app n q →
        B₂.proj.app n (F.app n p) = B₂.proj.app n (F.app n q) := fun n p q hpq ↦ by
    rw [← B₁.act_diff hpq, heqv, B₂.proj_act]
  let f : X ⟶ Y :=
    { app n := ↾fun x ↦ B₂.proj.app n (F.app n (B₁.proj_surjective n x).choose)
      naturality n m φ := by
        apply ConcreteCategory.hom_ext; intro x
        let p := (B₁.proj_surjective n x).choose
        have hp : B₁.proj.app n p = x := (B₁.proj_surjective n x).choose_spec
        let q := (B₁.proj_surjective m (X.map φ x)).choose
        have hq : B₁.proj.app m q = X.map φ x := (B₁.proj_surjective m (X.map φ x)).choose_spec
        have hpq : B₁.proj.app m q = B₁.proj.app m (B₁.total.map φ p) := by
          rw [hq, NatTrans.naturality_apply B₁.proj φ p, hp]
        change B₂.proj.app m (F.app m q) = Y.map φ (B₂.proj.app n (F.app n p))
        rw [hindep m q _ hpq, NatTrans.naturality_apply F φ p,
          NatTrans.naturality_apply B₂.proj φ (F.app n p)] }
  have hcomm : F ≫ B₂.proj = B₁.proj ≫ f := by
    ext n p
    exact hindep n p _ (B₁.proj_surjective n (B₁.proj.app n p)).choose_spec.symm
  refine ⟨f, hcomm, fun g hg ↦ ?_⟩
  ext n x
  obtain ⟨p, rfl⟩ := B₁.proj_surjective n x
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg n) p).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hcomm n) p)

/-- Action of a normalized `1`-cocycle `c ∈ Z¹(X; A)` on bundle morphisms `Hom B₁ B₂ f`. -/
def Hom.vadd {B₁ : PrincipalBundle X A} {B₂ : PrincipalBundle Y A} {f : X ⟶ Y}
    (c : normalizedCocycleSubgroup X A 1) (F : Hom B₁ B₂ f) : Hom B₁ B₂ f where
  toHom :=
    { app := fun ⟨n⟩ ↦ ↾fun p : B₁.total.obj (op n) ↦
        B₂.act (op ⦋n.len⦌)
          (twistedProduct.cochainOneSimplex c.1.1 (B₁.proj.app (op ⦋n.len⦌) p))
          (F.toHom.app (op n) p)
      naturality := fun ⟨n⟩ ⟨m⟩ φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        have hc0 : coboundary c.1.1 = 0 := (mem_normalizedCocycleSubgroup_iff).mp c.2
        have hsub := twistedProduct.cochainOneSimplex_sub_map c.1.1
          (φ : op ⦋n.len⦌ ⟶ op ⦋m.len⦌) (B₁.proj.app (op ⦋n.len⦌) p)
        have htw0 : twistMap (0 : Cochain X A 2) φ.unop (B₁.proj.app (op ⦋n.len⦌) p) = 0 := by
          apply nerveAddGroup.ext_eval; intro i j hij; rw [twistMap_eval]; exact sub_self 0
        rw [hc0, htw0, sub_eq_zero] at hsub
        have hproj : B₁.proj.app (op ⦋m.len⦌) (B₁.total.map φ p) =
            X.map (φ : op ⦋n.len⦌ ⟶ op ⦋m.len⦌) (B₁.proj.app (op ⦋n.len⦌) p) :=
          NatTrans.naturality_apply B₁.proj φ p
        change B₂.act (op ⦋m.len⦌)
            (twistedProduct.cochainOneSimplex c.1.1 (B₁.proj.app (op ⦋m.len⦌) (B₁.total.map φ p)))
            (F.toHom.app (op m) (B₁.total.map φ p)) =
          B₂.total.map φ (B₂.act (op ⦋n.len⦌)
            (twistedProduct.cochainOneSimplex c.1.1 (B₁.proj.app (op ⦋n.len⦌) p))
            (F.toHom.app (op n) p))
        rw [hproj, hsub, NatTrans.naturality_apply F.toHom φ p, B₂.map_act] }
  comm := by
    ext ⟨n⟩ p
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app F.comm (op n)) p
    change B₂.proj.app (op ⦋n.len⦌) (B₂.act (op ⦋n.len⦌) _ (F.toHom.app (op n) p)) = _
    rw [B₂.proj_act]; exact hc
  equivariant := fun ⟨n⟩ a p ↦ by
    have hp : B₁.proj.app (op ⦋n.len⦌) (B₁.act (op n) a p) = B₁.proj.app (op ⦋n.len⦌) p :=
      B₁.proj_act (op n) a p
    change B₂.act (op ⦋n.len⦌)
        (twistedProduct.cochainOneSimplex c.1.1 (B₁.proj.app (op ⦋n.len⦌) (B₁.act (op n) a p)))
        (F.toHom.app (op n) (B₁.act (op n) a p)) =
      B₂.act (op n) a (B₂.act (op ⦋n.len⦌)
        (twistedProduct.cochainOneSimplex c.1.1 (B₁.proj.app (op ⦋n.len⦌) p))
        (F.toHom.app (op n) p))
    rw [hp, F.equivariant, ← B₂.add_act, ← B₂.add_act, add_comm]

/-- For a fixed base map `f : X ⟶ Y`, any two bundle morphisms `F₁, F₂ : Hom B₁ B₂ f` differ by a
unique normalized `1`-cocycle `c ∈ Z¹(X; A)` (`Hom B₁ B₂ f` is a `Z¹(X; A)`-torsor when nonempty).
-/
theorem hom_torsor {B₁ : PrincipalBundle X A} {B₂ : PrincipalBundle Y A} {f : X ⟶ Y}
    (F₁ F₂ : Hom B₁ B₂ f) :
    ∃! c : normalizedCocycleSubgroup X A 1, Hom.vadd c F₁ = F₂ := by
  have hfib : ∀ {n : SimplexCategoryᵒᵖ} (p : B₁.total.obj n),
      B₂.proj.app n (F₁.toHom.app n p) = B₂.proj.app n (F₂.toHom.app n p) := fun {n} p ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app F₁.comm n) p).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app F₂.comm n) p).symm
  have hindep : ∀ {n : SimplexCategoryᵒᵖ} {p q : B₁.total.obj n}
      (hpq : B₁.proj.app n p = B₁.proj.app n q),
      B₂.diff (hfib p) = B₂.diff (hfib q) := fun {n} {p q} hpq ↦ by
    apply B₂.eq_diff_of_act_eq (hfib q)
    rw [← B₁.act_diff hpq, F₁.equivariant, F₂.equivariant, ← B₂.add_act, add_comm, B₂.add_act,
      B₂.act_diff (hfib p)]
  let dMap : ∀ n : SimplexCategoryᵒᵖ, X.obj n → (nerveAddGroup.{u} A).obj n :=
    fun n x ↦ B₂.diff (hfib (B₁.proj_surjective n x).choose)
  have hd_lift : ∀ {n : SimplexCategoryᵒᵖ} (p : B₁.total.obj n),
      dMap n (B₁.proj.app n p) = B₂.diff (hfib p) := fun {n} p ↦
    hindep (B₁.proj_surjective n (B₁.proj.app n p)).choose_spec
  have hd_nat : ∀ {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : X.obj n),
      dMap m (X.map φ x) = (nerveAddGroup.{u} A).map φ (dMap n x) := fun {n m} φ x ↦ by
    obtain ⟨p, rfl⟩ := B₁.proj_surjective n x
    rw [← NatTrans.naturality_apply B₁.proj φ p, hd_lift, hd_lift]
    symm; apply B₂.eq_diff_of_act_eq (hfib (B₁.total.map φ p))
    rw [NatTrans.naturality_apply F₁.toHom φ p, ← B₂.map_act, B₂.act_diff (hfib p),
      ← NatTrans.naturality_apply F₂.toHom φ p]
  let α : Cochain X A 1 := fun e ↦ nerveAddGroup.edgeEquiv (dMap (op ⦋1⦌) e)
  have hα_norm : IsNormalizedCochain α := by
    rw [isNormalizedCochain_one_iff]; intro v
    change nerveAddGroup.edgeEquiv (dMap (op ⦋1⦌) (X.map (SimplexCategory.σ (0 : Fin 1)).op v)) = 0
    rw [hd_nat (SimplexCategory.σ (0 : Fin 1)).op v,
      show dMap (op ⦋0⦌) v = 0 from Subsingleton.elim _ _, nerveAddGroup.map_zero, map_zero]
  have hd_eq : ∀ {n : ℕ} (x : X _⦋n⦌),
      dMap (op ⦋n⦌) x = twistedProduct.cochainOneSimplex α x := fun {n} x ↦ by
    apply nerveAddGroup.ext_eval; intro i j hij
    rw [nerveAddGroup.eval_eq_sub_zero, twistedProduct.cochainOneSimplex_eval]
    have hk : ∀ k : Fin (n + 1),
        nerveAddGroup.eval (dMap (op ⦋n⦌) x) 0 k (Fin.zero_le k) =
          α (X.map (SimplexCategory.mkOfLe (0 : Fin (n + 1)) k (Fin.zero_le k)).op x) := fun k ↦ by
      have hn := hd_nat (SimplexCategory.mkOfLe (0 : Fin (n + 1)) k (Fin.zero_le k)).op x
      exact (congrArg nerveAddGroup.edgeEquiv hn).symm
    rw [hk j, hk i]
  have hα_coc : coboundary α = 0 := by
    funext τ
    have hsub := twistedProduct.cochainOneSimplex_sub_map α (SimplexCategory.δ (0 : Fin 3)).op τ
    rw [← hd_eq (X.map (SimplexCategory.δ (0 : Fin 3)).op τ), ← hd_eq τ,
      hd_nat (SimplexCategory.δ (0 : Fin 3)).op τ, sub_self] at hsub
    have htw : twistMap (coboundary α) (SimplexCategory.δ (0 : Fin 3)) τ =
        nerveAddGroup.edgeEquiv.symm (coboundary α τ) :=
      twistingFunc_two (isNormalizedCochain_coboundary hα_norm) τ
    have h0 := congrArg nerveAddGroup.edgeEquiv (hsub.trans htw)
    rw [map_zero, AddEquiv.apply_symm_apply] at h0
    exact h0.symm
  refine ⟨⟨⟨α, hα_norm⟩, (mem_normalizedCocycleSubgroup_iff).mpr hα_coc⟩, ?_, ?_⟩
  · ext ⟨n⟩ p
    change B₂.act (op ⦋n.len⦌)
        (twistedProduct.cochainOneSimplex α (B₁.proj.app (op ⦋n.len⦌) p))
        (F₁.toHom.app (op n) p) = F₂.toHom.app (op n) p
    rw [← hd_eq, hd_lift]; exact B₂.act_diff (hfib p)
  · intro c hc
    apply Subtype.ext; apply Subtype.ext; funext e
    obtain ⟨p, hp⟩ := B₁.proj_surjective (op ⦋1⦌) e
    have hce := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.toHom hc) (op ⦋1⦌)) p
    change B₂.act (op ⦋1⦌) (twistedProduct.cochainOneSimplex c.1.1 (B₁.proj.app (op ⦋1⦌) p))
        (F₁.toHom.app (op ⦋1⦌) p) = F₂.toHom.app (op ⦋1⦌) p at hce
    have heq := B₂.eq_diff_of_act_eq (hfib p) hce
    rw [← hd_lift p, hp] at heq
    have hco : nerveAddGroup.edgeEquiv (twistedProduct.cochainOneSimplex c.1.1 e) = c.1.1 e := by
      change nerveAddGroup.eval (twistedProduct.cochainOneSimplex c.1.1 e) 0 1 (by decide) = c.1.1 e
      rw [twistedProduct.cochainOneSimplex_eval,
        show SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl,
        op_id, X.map_id,
        show SimplexCategory.mkOfLe (0 : Fin 2) 0 le_rfl =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by
            ext k; fin_cases k <;> rfl, op_comp, Functor.map_comp]
      have hn := (isNormalizedCochain_one_iff c.1.1).mp c.1.2
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)
      change c.1.1 e - c.1.1 (X.σ 0 (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)) = c.1.1 e
      rw [hn, sub_zero]
    exact hco.symm.trans (congrArg nerveAddGroup.edgeEquiv heq)

end PrincipalBundle
end BundleMorphisms

section FiveTermSequence

private lemma normalizedCoboundarySubgroup_one_eq_bot {Z : SSet.{u}} [Subsingleton (Z _⦋0⦌)]
    (A : Type v) [AddCommGroup A] :
    normalizedCoboundarySubgroup Z A 1 = ⊥ := by
  rw [eq_bot_iff]; rintro c ⟨b, rfl⟩; rw [AddSubgroup.mem_bot]
  apply Subtype.ext; funext e
  change coboundary b.1 e = 0
  rw [coboundary_zero_apply, show Z.δ 0 e = Z.δ 1 e from Subsingleton.elim _ _, sub_self]

private lemma normalizedCohomologyMk_one_injective {Z : SSet.{u}} [Subsingleton (Z _⦋0⦌)]
    {A : Type v} [AddCommGroup A] :
    Function.Injective (normalizedCohomologyMk (X := Z) (A := A) (n := 1)) := fun x y hxy ↦ by
  rw [← sub_eq_zero, ← map_sub, normalizedCohomologyMk_eq_zero_iff,
    normalizedCoboundarySubgroup_one_eq_bot, AddSubgroup.mem_bot] at hxy
  exact sub_eq_zero.mp (Subtype.ext hxy)

/-- Canonical additive equivalence `NormalizedCohomology (nerveAddGroup A) A 1 ≃+ (A →+ A)`. -/
def nerveAddGroupCohomologyOneEquiv (A : Type u) [AddCommGroup A] :
    NormalizedCohomology (nerveAddGroup.{u} A) A 1 ≃+ (A →+ A) where
  toFun :=
    QuotientAddGroup.lift (normalizedCoboundaryRangeInCocycle (nerveAddGroup.{u} A) A 1)
      { toFun c :=
          { toFun a := c.1.1 (nerveAddGroup.edgeEquiv.symm a)
            map_zero' := by
              rw [← nerveAddGroup.σ_zero_zero]
              exact (isNormalizedCochain_one_iff c.1.1).mp c.1.2 0
            map_add' x y := by
              have h := congrFun ((mem_normalizedCocycleSubgroup_iff).mp c.2)
                (nerveAddGroup.mk₂ x y)
              rw [coboundary_one_apply, nerveAddGroup.δ₀_mk₂, nerveAddGroup.δ₁_mk₂,
                nerveAddGroup.δ₂_mk₂] at h
              change _ - _ + _ = 0 at h
              exact eq_of_sub_eq_zero (by rw [show c.1.1 (nerveAddGroup.edgeEquiv.symm (x + y)) -
                (c.1.1 (nerveAddGroup.edgeEquiv.symm x) +
                  c.1.1 (nerveAddGroup.edgeEquiv.symm y)) =
                -(c.1.1 (nerveAddGroup.edgeEquiv.symm y) -
                  c.1.1 (nerveAddGroup.edgeEquiv.symm (x + y)) +
                  c.1.1 (nerveAddGroup.edgeEquiv.symm x)) by abel, h, neg_zero]) }
        map_zero' := by ext; rfl
        map_add' _ _ := by ext; rfl }
      (fun c hc ↦ by
        have hc0 : c = 0 := Subtype.ext (by
          change c.1 ∈ (⊥ : AddSubgroup _)
          rwa [← normalizedCoboundarySubgroup_one_eq_bot A])
        rw [hc0]; exact AddSubgroup.zero_mem _)
  invFun φ := normalizedCohomologyMk
    ⟨⟨fun e ↦ φ (nerveAddGroup.edgeEquiv e),
      (isNormalizedCochain_one_iff _).mpr fun v ↦ by
        rw [Subsingleton.elim v 0, nerveAddGroup.σ_zero_zero, AddEquiv.apply_symm_apply, map_zero]⟩,
      (mem_normalizedCocycleSubgroup_iff).mpr (by
        funext τ; rw [coboundary_one_apply]
        change φ (nerveAddGroup.eval τ 1 2 (by decide)) -
          φ (nerveAddGroup.eval τ 0 2 (by decide)) +
          φ (nerveAddGroup.eval τ 0 1 (by decide)) = 0
        rw [← nerveAddGroup.eval_add τ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2),
          map_add]; abel)⟩
  left_inv z := by
    obtain ⟨c, rfl⟩ := normalizedCohomologyMk_surjective 1 z
    apply congrArg normalizedCohomologyMk
    apply Subtype.ext; apply Subtype.ext; funext e
    change c.1.1 (nerveAddGroup.edgeEquiv.symm (nerveAddGroup.edgeEquiv e)) = c.1.1 e
    rw [AddEquiv.symm_apply_apply]
  right_inv φ := by
    ext a
    change φ (nerveAddGroup.edgeEquiv (nerveAddGroup.edgeEquiv.symm a)) = φ a
    rw [AddEquiv.apply_symm_apply]
  map_add' _ _ := map_add _ _ _

@[simp]
lemma nerveAddGroupCohomologyOneEquiv_mk {A : Type u} [AddCommGroup A]
    (c : normalizedCocycleSubgroup (nerveAddGroup.{u} A) A 1) (a : A) :
    nerveAddGroupCohomologyOneEquiv A (normalizedCohomologyMk c) a =
      c.1.1 (nerveAddGroup.edgeEquiv.symm a) := rfl

namespace twistedProduct

variable {X : SSet.{u}} {A : Type u} [AddCommGroup A]

instance instSubsingletonZeroObj [Subsingleton (X _⦋0⦌)] {γ : Cochain X A 2}
    {hγ_norm : IsNormalizedCochain γ} {hγ_cocycle : coboundary γ = 0} :
    Subsingleton ((twistedProduct X A γ hγ_norm hγ_cocycle) _⦋0⦌) :=
  inferInstanceAs (Subsingleton ((nerveAddGroup.{u} A) _⦋0⦌ × X _⦋0⦌))

/-- Fiber restriction `i* : NormalizedCohomology (twistedProduct X A γ) A 1 →+ (A →+ A)` at `x₀`. -/
def fiberRes (x₀ : X _⦋0⦌) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    NormalizedCohomology (twistedProduct X A γ hγ_norm hγ_cocycle) A 1 →+ (A →+ A) :=
  (nerveAddGroupCohomologyOneEquiv A).toAddMonoidHom.comp
    (normalizedCohomologyPullback (fiberIncl x₀ γ hγ_norm hγ_cocycle) 1)

@[simp]
lemma fiberRes_mk (x₀ : X _⦋0⦌) (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0)
    (c : normalizedCocycleSubgroup (twistedProduct X A γ hγ_norm hγ_cocycle) A 1) (a : A) :
    fiberRes x₀ γ hγ_norm hγ_cocycle (normalizedCohomologyMk c) a =
      c.1.1 ((fiberIncl x₀ γ hγ_norm hγ_cocycle).app (op ⦋1⦌) (nerveAddGroup.edgeEquiv.symm a)) :=
  rfl

/-- Transgression homomorphism `d₂ : (A →+ A) →+ NormalizedCohomology X A 2` sending `φ` to
`[φ ∘ γ]`. -/
def transgression (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    (A →+ A) →+ NormalizedCohomology X A 2 where
  toFun φ := normalizedCohomologyMk
    ⟨⟨fun σ ↦ φ (γ σ), fun σ hσ ↦ by dsimp; rw [hγ_norm σ hσ, map_zero]⟩,
      (mem_normalizedCocycleSubgroup_iff).mpr (by
        funext τ
        have h := congrArg φ (congrFun hγ_cocycle τ)
        change φ (coboundary γ τ) = φ 0 at h
        rw [coboundary_two_apply, map_zero, map_sub, map_add, map_sub] at h
        change coboundary (fun σ ↦ φ (γ σ)) τ = 0
        rw [coboundary_two_apply]; exact h)⟩
  map_zero' := by
    have h0 : (⟨⟨fun σ ↦ (0 : A →+ A) (γ σ), _⟩, _⟩ : normalizedCocycleSubgroup X A 2) = 0 :=
      Subtype.ext (Subtype.ext (funext fun _ ↦ rfl))
    rw [h0]; exact map_zero _
  map_add' φ ψ := by
    rw [← map_add]; apply congrArg normalizedCohomologyMk
    exact Subtype.ext (Subtype.ext (funext fun _ ↦ rfl))

/-- Definitional formula for `transgression` on an endomorphism `φ : A →+ A`. -/
lemma transgression_apply (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) (φ : A →+ A) :
    transgression γ hγ_norm hγ_cocycle φ =
      normalizedCohomologyMk
        ⟨⟨fun σ ↦ φ (γ σ), fun σ hσ ↦ by dsimp; rw [hγ_norm σ hσ, map_zero]⟩,
          (mem_normalizedCocycleSubgroup_iff).mpr (by
            funext τ
            have h := congrArg φ (congrFun hγ_cocycle τ)
            change φ (coboundary γ τ) = φ 0 at h
            rw [coboundary_two_apply, map_zero, map_sub, map_add, map_sub] at h
            change coboundary (fun σ ↦ φ (γ σ)) τ = 0
            rw [coboundary_two_apply]; exact h)⟩ := rfl

/-- Transgression sends `AddMonoidHom.id A` to the classifying class `[γ]`. -/
theorem transgression_id (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    transgression γ hγ_norm hγ_cocycle (AddMonoidHom.id A) =
      normalizedCohomologyMk ⟨⟨γ, hγ_norm⟩,
        (mem_normalizedCocycleSubgroup_iff).mpr hγ_cocycle⟩ := by
  rw [transgression_apply]
  apply congrArg normalizedCohomologyMk
  exact Subtype.ext (Subtype.ext rfl)

private lemma const_one_zero_eq_σ_zero (x₀ : X _⦋0⦌) :
    X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀ = X.σ 0 x₀ := by
  have heq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
    ext k; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [heq]; rfl

private lemma coboundary_mk₂_zero_σ_one [Subsingleton (X _⦋0⦌)] (x₀ : X _⦋0⦌)
    {γ : Cochain X A 2} (hγ_norm : IsNormalizedCochain γ) {hγ_cocycle : coboundary γ = 0}
    (β : Cochain (twistedProduct X A γ hγ_norm hγ_cocycle) A 1) (a : A) (e : X _⦋1⦌) :
    coboundary β ((nerveAddGroup.mk₂ 0 a, X.σ 1 e) :
        (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋2⦌) =
      β ((nerveAddGroup.edgeEquiv.symm a, X.σ 0 x₀) :
        (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋1⦌) -
      β ((nerveAddGroup.edgeEquiv.symm a, e) :
        (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋1⦌) +
      β ((0, e) : (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋1⦌) := by
  let T := twistedProduct X A γ hγ_norm hγ_cocycle
  let s : T _⦋2⦌ := (nerveAddGroup.mk₂ 0 a, X.σ 1 e)
  change coboundary β s = _
  rw [coboundary_one_apply]
  have hd0 : T.δ 0 s = ((nerveAddGroup.edgeEquiv.symm a, X.σ 0 x₀) : T _⦋1⦌) := by
    change T.δ 0 (nerveAddGroup.mk₂ 0 a, X.σ 1 e) = _
    rw [δ_zero_apply]
    refine Prod.ext ?_ ?_
    · change twistingFunc γ (X.σ 1 e) + (nerveAddGroup.{u} A).δ 0 (nerveAddGroup.mk₂ 0 a) = _
      rw [twistingFunc_two hγ_norm (X.σ 1 e),
        ((isNormalizedCochain_two_iff γ).mp hγ_norm).2 e, map_zero, zero_add, nerveAddGroup.δ₀_mk₂]
    · change X.δ 0 (X.σ 1 e) = X.σ 0 x₀
      have hdx : X.δ 0 (X.σ 1 e) = X.σ 0 (X.δ 0 e) :=
        X.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e
      rw [hdx, Subsingleton.elim (X.δ 0 e) x₀]
  have hd1 : T.δ 1 s = ((nerveAddGroup.edgeEquiv.symm a, e) : T _⦋1⦌) := by
    change T.δ (0 : Fin 2).succ (nerveAddGroup.mk₂ 0 a, X.σ 1 e) = _
    rw [δ_succ_apply]
    exact Prod.ext ((nerveAddGroup.δ₁_mk₂ 0 a).trans (by rw [zero_add]))
      (X.δ_comp_σ_self_apply (1 : Fin 2) e)
  have hd2 : T.δ 2 s = ((0, e) : T _⦋1⦌) := by
    change T.δ (1 : Fin 2).succ (nerveAddGroup.mk₂ 0 a, X.σ 1 e) = _
    rw [δ_succ_apply]
    exact Prod.ext ((nerveAddGroup.δ₂_mk₂ 0 a).trans (map_zero _))
      (X.δ_comp_σ_succ_apply (1 : Fin 2) e)
  rw [hd0, hd1, hd2]

private lemma coboundary_zero_fst {γ : Cochain X A 2} (hγ_norm : IsNormalizedCochain γ)
    {hγ_cocycle : coboundary γ = 0}
    (β : Cochain (twistedProduct X A γ hγ_norm hγ_cocycle) A 1) (τ : X _⦋2⦌) :
    coboundary β ((0, τ) : (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋2⦌) =
      β ((nerveAddGroup.edgeEquiv.symm (γ τ), X.δ 0 τ) :
        (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋1⦌) -
      β ((0, X.δ 1 τ) : (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋1⦌) +
      β ((0, X.δ 2 τ) : (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋1⦌) := by
  let T := twistedProduct X A γ hγ_norm hγ_cocycle
  let s : T _⦋2⦌ := (0, τ)
  change coboundary β s = _
  rw [coboundary_one_apply]
  have hd0 : T.δ 0 s = ((nerveAddGroup.edgeEquiv.symm (γ τ), X.δ 0 τ) : T _⦋1⦌) := by
    change T.δ 0 (0, τ) = _
    rw [δ_zero_apply]
    refine Prod.ext ?_ rfl
    change twistingFunc γ τ + (nerveAddGroup.{u} A).δ 0 0 = _
    rw [twistingFunc_two hγ_norm τ,
      show (nerveAddGroup.{u} A).δ 0 (0 : (nerveAddGroup.{u} A) _⦋2⦌) = 0 from
        nerveAddGroup.map_zero _, add_zero]
  have hd1 : T.δ 1 s = ((0, X.δ 1 τ) : T _⦋1⦌) := by
    change T.δ (0 : Fin 2).succ (0, τ) = _
    rw [δ_succ_apply]; exact Prod.ext (nerveAddGroup.map_zero _) rfl
  have hd2 : T.δ 2 s = ((0, X.δ 2 τ) : T _⦋1⦌) := by
    change T.δ (1 : Fin 2).succ (0, τ) = _
    rw [δ_succ_apply]; exact Prod.ext (nerveAddGroup.map_zero _) rfl
  rw [hd0, hd1, hd2]

private lemma σ_zero_zero_fst {γ : Cochain X A 2} {hγ_norm : IsNormalizedCochain γ}
    {hγ_cocycle : coboundary γ = 0} (v : X _⦋0⦌) :
    ((0, X.σ 0 v) : (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋1⦌) =
      (twistedProduct X A γ hγ_norm hγ_cocycle).σ 0
        ((0, v) : (twistedProduct X A γ hγ_norm hγ_cocycle) _⦋0⦌) := by
  rw [σ_apply]; exact Prod.ext (nerveAddGroup.map_zero _).symm rfl

/-- Five-term exact sequence (step 1): `proj* : H¹(X; A) →+ H¹(X_γ; A)` is injective for
`0`-reduced `X`. -/
theorem proj_pullback_one_injective [Subsingleton (X _⦋0⦌)] (γ : Cochain X A 2)
    (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0) :
    Function.Injective
      (normalizedCohomologyPullback (proj γ hγ_norm hγ_cocycle) (A := A) 1) := by
  intro x y hxy
  obtain ⟨cx, rfl⟩ := normalizedCohomologyMk_surjective 1 x
  obtain ⟨cy, rfl⟩ := normalizedCohomologyMk_surjective 1 y
  have hinj := normalizedCohomologyMk_one_injective hxy
  apply congrArg normalizedCohomologyMk; apply Subtype.ext; apply Subtype.ext; funext e
  exact congrFun (congrArg (fun c : normalizedCocycleSubgroup _ A 1 ↦ c.1.1) hinj) (0, e)

/-- Five-term exact sequence (step 2): `ker(i*) = range(proj*)` in `H¹(X_γ; A)` for `0`-reduced
`X`. -/
theorem exact_cohomology_one [Subsingleton (X _⦋0⦌)] (x₀ : X _⦋0⦌) (γ : Cochain X A 2)
    (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0) :
    (fiberRes x₀ γ hγ_norm hγ_cocycle).ker =
      (normalizedCohomologyPullback (proj γ hγ_norm hγ_cocycle) 1).range := by
  let T := twistedProduct X A γ hγ_norm hγ_cocycle
  have hconst := const_one_zero_eq_σ_zero x₀
  ext z; constructor
  · intro hz
    obtain ⟨c, rfl⟩ := normalizedCohomologyMk_surjective 1 z
    have hf0 : ∀ a : A,
        c.1.1 ((nerveAddGroup.edgeEquiv.symm a, X.σ 0 x₀) : T _⦋1⦌) = 0 := fun a ↦ by
      have ha := congrFun (congrArg DFunLike.coe hz) a
      rw [fiberRes_mk] at ha
      change c.1.1 ((nerveAddGroup.edgeEquiv.symm a,
        X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀) : T _⦋1⦌) = 0 at ha
      rwa [hconst] at ha
    have hproj_eq : ∀ (a : (nerveAddGroup.{u} A) _⦋1⦌) (e : X _⦋1⦌),
        c.1.1 ((a, e) : T _⦋1⦌) = c.1.1 ((0, e) : T _⦋1⦌) := fun a e ↦ by
      have hw := congrFun ((mem_normalizedCocycleSubgroup_iff).mp c.2)
        ((nerveAddGroup.mk₂ 0 (nerveAddGroup.edgeEquiv a), X.σ 1 e) : T _⦋2⦌)
      change coboundary c.1.1 ((nerveAddGroup.mk₂ 0 (nerveAddGroup.edgeEquiv a), X.σ 1 e) :
          T _⦋2⦌) = 0 at hw
      rw [coboundary_mk₂_zero_σ_one x₀ hγ_norm c.1.1, hf0, AddEquiv.symm_apply_apply] at hw
      exact eq_of_sub_eq_zero (by
        rw [show c.1.1 ((a, e) : T _⦋1⦌) - c.1.1 ((0, e) : T _⦋1⦌) =
            -(0 - c.1.1 ((a, e) : T _⦋1⦌) + c.1.1 ((0, e) : T _⦋1⦌)) by abel, hw, neg_zero])
    let c₀ : Cochain X A 1 := fun e ↦ c.1.1 ((0, e) : T _⦋1⦌)
    have hc₀_norm : IsNormalizedCochain c₀ := (isNormalizedCochain_one_iff c₀).mpr fun v ↦ by
      change c.1.1 ((0, X.σ 0 v) : T _⦋1⦌) = 0
      rw [σ_zero_zero_fst]; exact (isNormalizedCochain_one_iff c.1.1).mp c.1.2 ((0, v) : T _⦋0⦌)
    have hc₀_coc : coboundary c₀ = 0 := by
      funext τ
      have hτ : coboundary c.1.1 ((0, τ) : T _⦋2⦌) = 0 :=
        congrFun ((mem_normalizedCocycleSubgroup_iff).mp c.2) ((0, τ) : T _⦋2⦌)
      rw [coboundary_zero_fst hγ_norm c.1.1 τ, hproj_eq _ (X.δ 0 τ)] at hτ
      rw [coboundary_one_apply]; exact hτ
    refine ⟨normalizedCohomologyMk ⟨⟨c₀, hc₀_norm⟩,
      (mem_normalizedCocycleSubgroup_iff).mpr hc₀_coc⟩, ?_⟩
    rw [normalizedCohomologyPullback_mk]; apply congrArg normalizedCohomologyMk
    apply Subtype.ext; apply Subtype.ext; funext ⟨a, e⟩; exact (hproj_eq a e).symm
  · rintro ⟨w, rfl⟩
    obtain ⟨c₀, rfl⟩ := normalizedCohomologyMk_surjective 1 w
    rw [AddMonoidHom.mem_ker]; ext a
    rw [normalizedCohomologyPullback_mk, fiberRes_mk]
    change c₀.1.1 (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀) = 0
    rw [hconst]; exact (isNormalizedCochain_one_iff c₀.1.1).mp c₀.1.2 x₀

/-- Five-term exact sequence (step 3): `ker(d₂) = range(i*)` in `A →+ A` for `0`-reduced `X`. -/
theorem exact_hom [Subsingleton (X _⦋0⦌)] (x₀ : X _⦋0⦌) (γ : Cochain X A 2)
    (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0) :
    (transgression γ hγ_norm hγ_cocycle).ker = (fiberRes x₀ γ hγ_norm hγ_cocycle).range := by
  let T := twistedProduct X A γ hγ_norm hγ_cocycle
  have hconst := const_one_zero_eq_σ_zero x₀
  ext φ; constructor
  · intro hφ
    rw [AddMonoidHom.mem_ker, transgression_apply, normalizedCohomologyMk_eq_zero_iff] at hφ
    obtain ⟨α, hα⟩ := hφ
    have hα' : coboundary α.1 = fun σ ↦ φ (γ σ) := congrArg Subtype.val hα
    let c : Cochain T A 1 := fun p ↦ φ (nerveAddGroup.edgeEquiv p.1) - α.1 p.2
    have hc_norm : IsNormalizedCochain c := (isNormalizedCochain_one_iff c).mpr fun ⟨v₁, v₂⟩ ↦ by
      rw [σ_apply, Subsingleton.elim v₁ 0, nerveAddGroup.σ_zero_zero]
      change φ (nerveAddGroup.edgeEquiv (nerveAddGroup.edgeEquiv.symm 0)) - α.1 (X.σ 0 v₂) = 0
      rw [AddEquiv.apply_symm_apply, map_zero, (isNormalizedCochain_one_iff α.1).mp α.2 v₂,
        sub_zero]
    have hc_coc : coboundary c = 0 := by
      funext s; rcases s with ⟨a, τ⟩
      let s' : T _⦋2⦌ := (a, τ)
      change coboundary c s' = 0
      rw [coboundary_one_apply]
      have hd0 : T.δ 0 s' = ((nerveAddGroup.edgeEquiv.symm (γ τ) +
          (nerveAddGroup.{u} A).δ 0 a, X.δ 0 τ) : T _⦋1⦌) := by
        change T.δ 0 (a, τ) = _
        rw [δ_zero_apply, twistingFunc_two hγ_norm τ]
      have hd1 : T.δ 1 s' = (((nerveAddGroup.{u} A).δ 1 a, X.δ 1 τ) : T _⦋1⦌) :=
        δ_succ_apply (0 : Fin 2) a τ
      have hd2 : T.δ 2 s' = (((nerveAddGroup.{u} A).δ 2 a, X.δ 2 τ) : T _⦋1⦌) :=
        δ_succ_apply (1 : Fin 2) a τ
      have ha : nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 2 a) +
          nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 0 a) =
          nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 1 a) :=
        nerveAddGroup.eval_add a (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
      have hcb := congrFun hα' τ; rw [coboundary_one_apply] at hcb
      have hc_def : ∀ q : T _⦋1⦌, c q = φ (nerveAddGroup.edgeEquiv q.1) - α.1 q.2 := fun _ ↦ rfl
      rw [hc_def, hc_def, hc_def, hd0, hd1, hd2]
      change (φ (nerveAddGroup.edgeEquiv (nerveAddGroup.edgeEquiv.symm (γ τ) +
            (nerveAddGroup.{u} A).δ 0 a)) - α.1 (X.δ 0 τ)) -
          (φ (nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 1 a)) - α.1 (X.δ 1 τ)) +
          (φ (nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 2 a)) - α.1 (X.δ 2 τ)) = 0
      rw [map_add, AddEquiv.apply_symm_apply, map_add, ← ha, map_add]
      have hcb' : α.1 (X.δ 0 τ) - α.1 (X.δ 1 τ) + α.1 (X.δ 2 τ) = φ (γ τ) := hcb
      rw [← hcb']; abel
    refine ⟨normalizedCohomologyMk ⟨⟨c, hc_norm⟩,
      (mem_normalizedCocycleSubgroup_iff).mpr hc_coc⟩, ?_⟩
    ext b; rw [fiberRes_mk]
    change φ (nerveAddGroup.edgeEquiv (nerveAddGroup.edgeEquiv.symm b)) -
      α.1 (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀) = φ b
    rw [AddEquiv.apply_symm_apply, hconst, (isNormalizedCochain_one_iff α.1).mp α.2 x₀, sub_zero]
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := normalizedCohomologyMk_surjective 1 z
    let ψ := fiberRes x₀ γ hγ_norm hγ_cocycle (normalizedCohomologyMk c)
    have hψ : ∀ a : A, ψ a = c.1.1 ((nerveAddGroup.edgeEquiv.symm a, X.σ 0 x₀) : T _⦋1⦌) :=
      fun a ↦ by
        rw [show ψ a = c.1.1 ((nerveAddGroup.edgeEquiv.symm a,
          X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀) : T _⦋1⦌) from rfl, hconst]
    have hdecomp : ∀ (a : A) (e : X _⦋1⦌),
        c.1.1 ((nerveAddGroup.edgeEquiv.symm a, e) : T _⦋1⦌) =
          ψ a + c.1.1 ((0, e) : T _⦋1⦌) := fun a e ↦ by
      have hw : coboundary c.1.1 ((nerveAddGroup.mk₂ 0 a, X.σ 1 e) : T _⦋2⦌) = 0 :=
        congrFun ((mem_normalizedCocycleSubgroup_iff).mp c.2)
          ((nerveAddGroup.mk₂ 0 a, X.σ 1 e) : T _⦋2⦌)
      rw [coboundary_mk₂_zero_σ_one x₀ hγ_norm c.1.1, ← hψ a] at hw
      exact eq_of_sub_eq_zero (by
        rw [show c.1.1 ((nerveAddGroup.edgeEquiv.symm a, e) : T _⦋1⦌) -
            (ψ a + c.1.1 ((0, e) : T _⦋1⦌)) =
          -(ψ a - c.1.1 ((nerveAddGroup.edgeEquiv.symm a, e) : T _⦋1⦌) +
            c.1.1 ((0, e) : T _⦋1⦌)) by abel, hw, neg_zero])
    let α : Cochain X A 1 := fun e ↦ -c.1.1 ((0, e) : T _⦋1⦌)
    have hα_norm : IsNormalizedCochain α := (isNormalizedCochain_one_iff α).mpr fun v ↦ by
      change -c.1.1 ((0, X.σ 0 v) : T _⦋1⦌) = 0
      rw [σ_zero_zero_fst (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle) v,
        (isNormalizedCochain_one_iff c.1.1).mp c.1.2 ((0, v) : T _⦋0⦌), neg_zero]
    rw [AddMonoidHom.mem_ker, transgression_apply, normalizedCohomologyMk_eq_zero_iff]
    refine ⟨⟨α, hα_norm⟩, Subtype.ext ?_⟩
    funext τ; change coboundary α τ = ψ (γ τ)
    have hτ : coboundary c.1.1 ((0, τ) : T _⦋2⦌) = 0 :=
      congrFun ((mem_normalizedCocycleSubgroup_iff).mp c.2) ((0, τ) : T _⦋2⦌)
    rw [coboundary_zero_fst hγ_norm c.1.1 τ, hdecomp (γ τ) (X.δ 0 τ)] at hτ
    rw [coboundary_one_apply]; dsimp [α]
    exact eq_of_sub_eq_zero (by
      rw [show (-c.1.1 ((0, X.δ 0 τ) : T _⦋1⦌) - -c.1.1 ((0, X.δ 1 τ) : T _⦋1⦌) +
            -c.1.1 ((0, X.δ 2 τ) : T _⦋1⦌)) - ψ (γ τ) =
        -((ψ (γ τ) + c.1.1 ((0, X.δ 0 τ) : T _⦋1⦌)) - c.1.1 ((0, X.δ 1 τ) : T _⦋1⦌) +
          c.1.1 ((0, X.δ 2 τ) : T _⦋1⦌)) by abel, hτ, neg_zero])

/-- Corollary of `exact_hom` and `transgression_id`: `AddMonoidHom.id A` lies in the image of
`fiberRes x₀` iff `[γ] = 0` in `NormalizedCohomology X A 2`. -/
theorem id_mem_range_fiberRes_iff [Subsingleton (X _⦋0⦌)] (x₀ : X _⦋0⦌) (γ : Cochain X A 2)
    (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0) :
    AddMonoidHom.id A ∈ (fiberRes x₀ γ hγ_norm hγ_cocycle).range ↔
      normalizedCohomologyMk (X := X) (A := A)
        ⟨⟨γ, hγ_norm⟩, (mem_normalizedCocycleSubgroup_iff).mpr hγ_cocycle⟩ = 0 := by
  rw [← exact_hom x₀ γ hγ_norm hγ_cocycle, AddMonoidHom.mem_ker, transgression_id]

/-- Five-term exact sequence (step 4): `ker(proj* : H²(X; A) →+ H²(X_γ; A)) = range(d₂)` for
`0`-reduced `X`. -/
theorem exact_cohomology_two [Subsingleton (X _⦋0⦌)] (x₀ : X _⦋0⦌) (γ : Cochain X A 2)
    (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0) :
    (normalizedCohomologyPullback (proj γ hγ_norm hγ_cocycle) (A := A) 2).ker =
      (transgression γ hγ_norm hγ_cocycle).range := by
  let T := twistedProduct X A γ hγ_norm hγ_cocycle
  ext w; constructor
  · intro hw
    obtain ⟨ω, rfl⟩ := normalizedCohomologyMk_surjective 2 w
    rw [AddMonoidHom.mem_ker, normalizedCohomologyPullback_mk,
      normalizedCohomologyMk_eq_zero_iff] at hw
    obtain ⟨β, hβ⟩ := hw
    have hβ' : coboundary β.1 = cochainPullback (proj γ hγ_norm hγ_cocycle) 2 ω.1.1 :=
      congrArg Subtype.val hβ
    let φ : A →+ A :=
      { toFun a := β.1 ((nerveAddGroup.edgeEquiv.symm a, X.σ 0 x₀) : T _⦋1⦌)
        map_zero' := by
          have hσ : ((nerveAddGroup.edgeEquiv.symm (0 : A), X.σ 0 x₀) : T _⦋1⦌) =
              T.σ 0 ((0, x₀) : T _⦋0⦌) := by
            rw [σ_apply]; exact Prod.ext nerveAddGroup.σ_zero_zero.symm rfl
          rw [hσ]; exact (isNormalizedCochain_one_iff β.1).mp β.2 ((0, x₀) : T _⦋0⦌)
        map_add' a₁ a₂ := by
          let s : T _⦋2⦌ := (nerveAddGroup.mk₂ a₁ a₂, X.σ 0 (X.σ 0 x₀))
          have h := congrFun hβ' s
          rw [coboundary_one_apply, cochainPullback_apply] at h
          have hrs : ω.1.1 ((proj γ hγ_norm hγ_cocycle).app (op ⦋2⦌) s) = 0 :=
            ((isNormalizedCochain_two_iff ω.1.1).mp ω.1.2).1 (X.σ 0 x₀)
          have hd0 : T.δ 0 s = ((nerveAddGroup.edgeEquiv.symm a₂, X.σ 0 x₀) : T _⦋1⦌) := by
            change T.δ 0 (nerveAddGroup.mk₂ a₁ a₂, X.σ 0 (X.σ 0 x₀)) = _
            rw [δ_zero_apply]
            refine Prod.ext ?_ (X.δ_comp_σ_self_apply (0 : Fin 2) _)
            rw [twistingFunc_two hγ_norm _, ((isNormalizedCochain_two_iff γ).mp hγ_norm).1 _,
              map_zero, zero_add, nerveAddGroup.δ₀_mk₂]
          have hd1 : T.δ 1 s = ((nerveAddGroup.edgeEquiv.symm (a₁ + a₂), X.σ 0 x₀) : T _⦋1⦌) := by
            change T.δ (0 : Fin 2).succ (nerveAddGroup.mk₂ a₁ a₂, X.σ 0 (X.σ 0 x₀)) = _
            rw [δ_succ_apply]
            exact Prod.ext (nerveAddGroup.δ₁_mk₂ a₁ a₂) (X.δ_comp_σ_succ_apply (0 : Fin 2) _)
          have hd2 : T.δ 2 s = ((nerveAddGroup.edgeEquiv.symm a₁, X.σ 0 x₀) : T _⦋1⦌) := by
            change T.δ (1 : Fin 2).succ (nerveAddGroup.mk₂ a₁ a₂, X.σ 0 (X.σ 0 x₀)) = _
            have hσ : X.σ 0 (X.σ 0 x₀) = X.σ 1 (X.σ 0 x₀) :=
              X.σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl x₀
            rw [δ_succ_apply]
            refine Prod.ext (nerveAddGroup.δ₂_mk₂ a₁ a₂) ?_
            change X.δ 2 (X.σ 0 (X.σ 0 x₀)) = X.σ 0 x₀
            rw [hσ]; exact X.δ_comp_σ_succ_apply (1 : Fin 2) _
          rw [hrs, hd0, hd1, hd2] at h
          exact eq_of_sub_eq_zero (by
            rw [show β.1 ((nerveAddGroup.edgeEquiv.symm (a₁ + a₂), X.σ 0 x₀) : T _⦋1⦌) -
                (β.1 ((nerveAddGroup.edgeEquiv.symm a₁, X.σ 0 x₀) : T _⦋1⦌) +
                  β.1 ((nerveAddGroup.edgeEquiv.symm a₂, X.σ 0 x₀) : T _⦋1⦌)) =
              -(β.1 ((nerveAddGroup.edgeEquiv.symm a₂, X.σ 0 x₀) : T _⦋1⦌) -
                β.1 ((nerveAddGroup.edgeEquiv.symm (a₁ + a₂), X.σ 0 x₀) : T _⦋1⦌) +
                β.1 ((nerveAddGroup.edgeEquiv.symm a₁, X.σ 0 x₀) : T _⦋1⦌)) by abel,
              h, neg_zero]) }
    have hdecomp : ∀ (a : A) (e : X _⦋1⦌),
        β.1 ((nerveAddGroup.edgeEquiv.symm a, e) : T _⦋1⦌) =
          φ a + β.1 ((0, e) : T _⦋1⦌) := fun a e ↦ by
      let s : T _⦋2⦌ := (nerveAddGroup.mk₂ 0 a, X.σ 1 e)
      have hw' := congrFun hβ' s
      rw [cochainPullback_apply] at hw'
      have hrs : ω.1.1 ((proj γ hγ_norm hγ_cocycle).app (op ⦋2⦌) s) = 0 :=
        ((isNormalizedCochain_two_iff ω.1.1).mp ω.1.2).2 e
      rw [coboundary_mk₂_zero_σ_one x₀ hγ_norm β.1, hrs] at hw'
      exact eq_of_sub_eq_zero (by
        rw [show β.1 ((nerveAddGroup.edgeEquiv.symm a, e) : T _⦋1⦌) -
            (φ a + β.1 ((0, e) : T _⦋1⦌)) =
          -(φ a - β.1 ((nerveAddGroup.edgeEquiv.symm a, e) : T _⦋1⦌) +
            β.1 ((0, e) : T _⦋1⦌)) by abel,
          show φ a - β.1 ((nerveAddGroup.edgeEquiv.symm a, e) : T _⦋1⦌) +
            β.1 ((0, e) : T _⦋1⦌) = 0 from hw', neg_zero])
    let α : Cochain X A 1 := fun e ↦ -β.1 ((0, e) : T _⦋1⦌)
    have hα_norm : IsNormalizedCochain α := (isNormalizedCochain_one_iff α).mpr fun v ↦ by
      change -β.1 ((0, X.σ 0 v) : T _⦋1⦌) = 0
      rw [σ_zero_zero_fst (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle) v,
        (isNormalizedCochain_one_iff β.1).mp β.2 ((0, v) : T _⦋0⦌), neg_zero]
    refine ⟨φ, ?_⟩
    rw [transgression_apply, ← sub_eq_zero, ← map_sub, normalizedCohomologyMk_eq_zero_iff]
    refine ⟨⟨α, hα_norm⟩, Subtype.ext ?_⟩
    funext τ; change coboundary α τ = φ (γ τ) - ω.1.1 τ
    have hτ : coboundary β.1 ((0, τ) : T _⦋2⦌) = ω.1.1 τ :=
      (congrFun hβ' ((0, τ) : T _⦋2⦌)).trans rfl
    rw [coboundary_zero_fst hγ_norm β.1 τ, hdecomp (γ τ) (X.δ 0 τ)] at hτ
    rw [coboundary_one_apply]; dsimp [α]
    exact eq_of_sub_eq_zero (by
      rw [show (-β.1 ((0, X.δ 0 τ) : T _⦋1⦌) - -β.1 ((0, X.δ 1 τ) : T _⦋1⦌) +
            -β.1 ((0, X.δ 2 τ) : T _⦋1⦌)) - (φ (γ τ) - ω.1.1 τ) =
        -(((φ (γ τ) + β.1 ((0, X.δ 0 τ) : T _⦋1⦌)) - β.1 ((0, X.δ 1 τ) : T _⦋1⦌) +
          β.1 ((0, X.δ 2 τ) : T _⦋1⦌)) - ω.1.1 τ) by abel,
        sub_eq_zero.mpr hτ, neg_zero])
  · rintro ⟨φ, rfl⟩
    rw [AddMonoidHom.mem_ker, transgression_apply, normalizedCohomologyPullback_mk,
      normalizedCohomologyMk_eq_zero_iff]
    let β : Cochain T A 1 := fun p ↦ φ (nerveAddGroup.edgeEquiv p.1)
    have hβ_norm : IsNormalizedCochain β := (isNormalizedCochain_one_iff β).mpr fun ⟨v₁, v₂⟩ ↦ by
      rw [σ_apply, Subsingleton.elim v₁ 0, nerveAddGroup.σ_zero_zero]
      change φ (nerveAddGroup.edgeEquiv (nerveAddGroup.edgeEquiv.symm 0)) = 0
      rw [AddEquiv.apply_symm_apply, map_zero]
    refine ⟨⟨β, hβ_norm⟩, Subtype.ext ?_⟩
    funext s; rcases s with ⟨a, τ⟩
    let s' : T _⦋2⦌ := (a, τ)
    change coboundary β s' = φ (γ τ)
    rw [coboundary_one_apply]
    have hd0 : (T.δ 0 s').1 = nerveAddGroup.edgeEquiv.symm (γ τ) + (nerveAddGroup.{u} A).δ 0 a := by
      change (T.δ 0 (a, τ)).1 = _
      rw [δ_zero_apply, twistingFunc_two hγ_norm τ]
    have hd1 : (T.δ 1 s').1 = (nerveAddGroup.{u} A).δ 1 a :=
      congrArg Prod.fst (δ_succ_apply (0 : Fin 2) a τ)
    have hd2 : (T.δ 2 s').1 = (nerveAddGroup.{u} A).δ 2 a :=
      congrArg Prod.fst (δ_succ_apply (1 : Fin 2) a τ)
    have ha : nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 2 a) +
        nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 0 a) =
        nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 1 a) :=
      nerveAddGroup.eval_add a (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
    have hβ_def : ∀ q : T _⦋1⦌, β q = φ (nerveAddGroup.edgeEquiv q.1) := fun _ ↦ rfl
    rw [hβ_def, hβ_def, hβ_def, hd0, hd1, hd2, map_add, AddEquiv.apply_symm_apply, map_add, ← ha,
      map_add]
    abel

/-- Pulling `[γ]` back along `proj : X_γ ⟶ X` yields `0` in `NormalizedCohomology X_γ A 2`. -/
theorem proj_pullback_two_mk_eq_zero (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    normalizedCohomologyPullback (proj γ hγ_norm hγ_cocycle) 2
        (normalizedCohomologyMk ⟨⟨γ, hγ_norm⟩,
          (mem_normalizedCocycleSubgroup_iff).mpr hγ_cocycle⟩) = 0 := by
  let T := twistedProduct X A γ hγ_norm hγ_cocycle
  rw [normalizedCohomologyPullback_mk, normalizedCohomologyMk_eq_zero_iff]
  let β : Cochain T A 1 := fun p ↦ nerveAddGroup.edgeEquiv p.1
  have hβ_norm : IsNormalizedCochain β := (isNormalizedCochain_one_iff β).mpr fun ⟨v₁, v₂⟩ ↦ by
    rw [σ_apply, Subsingleton.elim v₁ 0, nerveAddGroup.σ_zero_zero]
    exact AddEquiv.apply_symm_apply _ _
  refine ⟨⟨β, hβ_norm⟩, Subtype.ext ?_⟩
  funext s; rcases s with ⟨a, τ⟩
  let s' : T _⦋2⦌ := (a, τ)
  change coboundary β s' = γ τ
  rw [coboundary_one_apply]
  have hd0 : (T.δ 0 s').1 = nerveAddGroup.edgeEquiv.symm (γ τ) + (nerveAddGroup.{u} A).δ 0 a := by
    change (T.δ 0 (a, τ)).1 = _
    rw [δ_zero_apply, twistingFunc_two hγ_norm τ]
  have hd1 : (T.δ 1 s').1 = (nerveAddGroup.{u} A).δ 1 a :=
    congrArg Prod.fst (δ_succ_apply (0 : Fin 2) a τ)
  have hd2 : (T.δ 2 s').1 = (nerveAddGroup.{u} A).δ 2 a :=
    congrArg Prod.fst (δ_succ_apply (1 : Fin 2) a τ)
  have ha : nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 2 a) +
      nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 0 a) =
      nerveAddGroup.edgeEquiv ((nerveAddGroup.{u} A).δ 1 a) :=
    nerveAddGroup.eval_add a (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
  have hβ_def : ∀ q : T _⦋1⦌, β q = nerveAddGroup.edgeEquiv q.1 := fun _ ↦ rfl
  rw [hβ_def, hβ_def, hβ_def, hd0, hd1, hd2, map_add, AddEquiv.apply_symm_apply, ← ha]
  abel

end twistedProduct
end FiveTermSequence

section CommutativeNerveBundle

private lemma zmodPowHom_injective_of_orderOf {d : ℕ} {G : Type u} [Group G] {J : G} (hd : 0 < d)
    (hord : orderOf J = d) :
    Function.Injective (zmodPowHom d J (hord ▸ pow_orderOf_eq_one J)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  intro a b hab
  change J ^ (Multiplicative.toAdd a).val = J ^ (Multiplicative.toAdd b).val at hab
  have hle : ∀ {u v : ℕ}, u ≤ v → v < m + 1 → J ^ u = J ^ v → u = v := fun {u v} huv hv hpow ↦ by
    have hsub : J ^ (v - u) = 1 := by
      have hmul : J ^ (v - u) * J ^ u = 1 * J ^ u := by
        rw [one_mul, ← pow_add, Nat.sub_add_cancel huv, hpow.symm]
      exact mul_right_cancel hmul
    have hdvd : m.succ ∣ v - u := by rw [← hord]; exact orderOf_dvd_iff_pow_eq_one.mpr hsub
    have hlt : v - u < m.succ := Nat.lt_of_le_of_lt (Nat.sub_le v u) hv
    have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  apply Multiplicative.toAdd.injective; apply ZMod.val_injective
  rcases le_total (Multiplicative.toAdd a).val (Multiplicative.toAdd b).val with h | h
  · exact hle h (ZMod.val_lt _) hab
  · exact (hle h (ZMod.val_lt _) hab.symm).symm

private lemma zmodPowHom_ofAdd_intCast {d : ℕ} {G : Type u} [Group G] {J : G} (hd : 0 < d)
    (hJd : J ^ d = 1) (k : ℤ) :
    zmodPowHom d J hJd (Multiplicative.ofAdd (k : ZMod d)) = J ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  change J ^ (k : ZMod (m + 1)).val = J ^ k
  rw [← zpow_natCast, ZMod.val_intCast]
  have hdiv : ((m + 1 : ℕ) : ℤ) * (k / ((m + 1 : ℕ) : ℤ)) + k % ((m + 1 : ℕ) : ℤ) = k :=
    Int.mul_ediv_add_emod k ((m + 1 : ℕ) : ℤ)
  conv_rhs => rw [← hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, hJd, one_zpow, one_mul]

private lemma intervalProd_mul_of_center {n : ℕ} {G : Type u} [Group G] (c g : Fin n → G)
    (hc : ∀ i, c i ∈ Subgroup.center G) (a b : ℕ) :
    intervalProd (fun i ↦ c i * g i) a b = intervalProd c a b * intervalProd g a b := by
  suffices h : ∀ l : List (Fin n),
      (l.map fun i ↦ c i * g i).prod = (l.map c).prod * (l.map g).prod from
    h ((List.finRange n).filter fun k ↦ a ≤ k.val && k.val < b)
  intro l; induction l with
  | nil => simp
  | cons x xs ih =>
      have hcomm : Commute ((xs.map c).prod) (g x) :=
        (commute_list_prod_left fun y hy ↦ by
          rw [List.mem_map] at hy; obtain ⟨i, _, rfl⟩ := hy
          exact Subgroup.mem_center_iff.mp (hc i) (g x)).symm
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
        List.prod_cons, ih, mul_assoc, ← mul_assoc (g x), hcomm.symm.eq, mul_assoc, mul_assoc]

namespace barCommutativeNerve

/-- Degreewise `N(ZMod d)`-action on `commutativeNerve d G` by central powers of `J`. -/
def centralAct (d : ℕ) (G : Type) [Group G] (J : G) (hJc : J ∈ Subgroup.center G) (hd : 0 < d)
    (hJd : J ^ d = 1) (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{0} (ZMod d)).obj n)
    (x : (commutativeNerve d G).obj n) : (commutativeNerve d G).obj n :=
  have hz_center : ∀ c : Multiplicative (ZMod d), zmodPowHom d J hJd c ∈ Subgroup.center G :=
    fun c ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
      exact Subgroup.pow_mem _ hJc (Multiplicative.toAdd c).val
  { coords k := zmodPowHom d J hJd (a.map' k.val (k.val + 1)).down * x.coords k
    pow_eq_one k := by
      have hcomm : Commute (zmodPowHom d J hJd (a.map' k.val (k.val + 1)).down) (x.coords k) :=
        (Subgroup.mem_center_iff.mp (hz_center _) (x.coords k)).symm
      rw [hcomm.mul_pow, zmodPowHom_pow_eq_one d J hJd _, x.pow_eq_one k, one_mul]
    commute i j := by
      have hci : ∀ g : G, Commute (zmodPowHom d J hJd (a.map' i.val (i.val + 1)).down) g :=
        fun g ↦ (Subgroup.mem_center_iff.mp (hz_center _) g).symm
      have hcj : ∀ g : G, Commute g (zmodPowHom d J hJd (a.map' j.val (j.val + 1)).down) :=
        fun g ↦ Subgroup.mem_center_iff.mp (hz_center _) g
      exact ((hci _).mul_right (hci _)).mul_left
        ((hcj (x.coords i)).mul_right (x.commute i j)) }

@[simp]
lemma centralAct_coords (d : ℕ) (G : Type) [Group G] (J : G) (hJc : J ∈ Subgroup.center G)
    (hd : 0 < d) (hJd : J ^ d = 1) (n : SimplexCategoryᵒᵖ)
    (a : (nerveAddGroup.{0} (ZMod d)).obj n) (x : (commutativeNerve d G).obj n)
    (k : Fin n.unop.len) :
    (centralAct d G J hJc hd hJd n a x).coords k =
      zmodPowHom d J hJd (a.map' k.val (k.val + 1)).down * x.coords k := rfl

/-- When `J ∈ Subgroup.center G` has exact order `d > 0`, the quotient map
`barCommutativeNerve.mk d G J hJc : commutativeNerve d G ⟶ barCommutativeNerve d G J hJc` is a
principal `N(ZMod d)`-bundle. -/
def toPrincipalBundle (d : ℕ) (G : Type) [Group G] (J : G) (hJc : J ∈ Subgroup.center G)
    (hd : 0 < d) (hord : orderOf J = d) :
    PrincipalBundle (barCommutativeNerve d G J hJc) (ZMod d) where
  total := commutativeNerve d G
  proj := mk d G J hJc
  proj_surjective := mk_surjective d G J hJc
  act := centralAct d G J hJc hd (hord ▸ pow_orderOf_eq_one J)
  proj_act n a x := by
    refine @Quotient.sound' _ (barCommutativeNerveSetoid d G J n.unop.len) _ _ fun k ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    refine ⟨-((Multiplicative.toAdd (a.map' k.val (k.val + 1)).down).val : ℤ), ?_⟩
    change x.coords k =
      J ^ (-((Multiplicative.toAdd (a.map' k.val (k.val + 1)).down).val : ℤ)) *
        (J ^ (Multiplicative.toAdd (a.map' k.val (k.val + 1)).down).val * x.coords k)
    rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel, one_mul]
  zero_act n x := by
    apply CommutativeNerveSimplex.ext; funext k
    change zmodPowHom d J _ (Multiplicative.ofAdd 0) * x.coords k = x.coords k
    rw [ofAdd_zero, map_one, one_mul]
  add_act n a b x := by
    apply CommutativeNerveSimplex.ext; funext k
    change zmodPowHom d J _
        (Multiplicative.ofAdd (nerveAddGroup.eval a k.castSucc k.succ (Fin.castSucc_le_succ k) +
          nerveAddGroup.eval b k.castSucc k.succ (Fin.castSucc_le_succ k))) * x.coords k =
      zmodPowHom d J _ _ * (zmodPowHom d J _ _ * x.coords k)
    rw [ofAdd_add, map_mul, mul_assoc]; rfl
  map_act {m n} φ a x := by
    let hJd : J ^ d = 1 := hord ▸ pow_orderOf_eq_one J
    have hz_center : ∀ c : Multiplicative (ZMod d), zmodPowHom d J hJd c ∈ Subgroup.center G :=
      fun c ↦ by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
        exact Subgroup.pow_mem _ hJc (Multiplicative.toAdd c).val
    apply CommutativeNerveSimplex.ext; funext k
    have hnat := congrArg (fun s : CommutativeNerveSimplex d G n.unop.len ↦ s.coords k)
      (NatTrans.naturality_apply (commutativeNerve.iotaCentral d J hJd) φ a)
    let c : Fin m.unop.len → G := fun r ↦ zmodPowHom d J hJd (a.map' r.val (r.val + 1)).down
    change intervalProd (fun r ↦ c r * x.coords r)
        (φ.unop.toOrderHom k.castSucc).val (φ.unop.toOrderHom k.succ).val =
      zmodPowHom d J hJd (((nerveAddGroup.{0} (ZMod d)).map φ a).map' k.val (k.val + 1)).down *
        intervalProd x.coords (φ.unop.toOrderHom k.castSucc).val (φ.unop.toOrderHom k.succ).val
    rw [intervalProd_mul_of_center c x.coords (fun r ↦ hz_center _)]
    exact congrArg (· * _) hnat.symm
  existsUnique_act {n p q} hpq := by
    let hJd : J ^ d = 1 := hord ▸ pow_orderOf_eq_one J
    have hrel := @Quotient.exact' _ (barCommutativeNerveSetoid d G J n.unop.len) p q hpq
    let v : Fin n.unop.len → ZMod d := fun k ↦ ((hrel k).choose : ZMod d)
    let a₀ : (nerveAddGroup.{0} (ZMod d)).obj n :=
      (nerveAddGroupSimplexEquiv.{0} (A := ZMod d) n.unop.len).symm v
    have ha₀ : ∀ k : Fin n.unop.len,
        (a₀.map' k.val (k.val + 1)).down = Multiplicative.ofAdd (v k) := fun k ↦
      Multiplicative.toAdd.injective (congrFun
        ((nerveAddGroupSimplexEquiv.{0} (A := ZMod d) n.unop.len).apply_symm_apply v) k)
    refine ⟨a₀, ?_, fun b hb ↦ ?_⟩
    · apply CommutativeNerveSimplex.ext; funext k
      change zmodPowHom d J hJd (a₀.map' k.val (k.val + 1)).down * p.coords k = q.coords k
      rw [ha₀ k, zmodPowHom_ofAdd_intCast hd hJd, ← (hrel k).choose_spec]
    · apply (nerveAddGroupSimplexEquiv.{0} (A := ZMod d) n.unop.len).injective; funext k
      have hbk := congrArg (fun s : CommutativeNerveSimplex d G n.unop.len ↦ s.coords k) hb
      change zmodPowHom d J hJd (b.map' k.val (k.val + 1)).down * p.coords k = q.coords k at hbk
      have ha₀k : zmodPowHom d J hJd (a₀.map' k.val (k.val + 1)).down * p.coords k =
          q.coords k := by
        rw [ha₀ k, zmodPowHom_ofAdd_intCast hd hJd, ← (hrel k).choose_spec]
      exact congrArg Multiplicative.toAdd
        (zmodPowHom_injective_of_orderOf hd hord (mul_right_cancel (hbk.trans ha₀k.symm)))

/-- Canonical classifying cohomology class `γ_{G, d} ∈ NormalizedCohomology (N̄(ℤ_d, G)) (ZMod d) 2`
of `N(ℤ_d, G) ⟶ N̄(ℤ_d, G)`. -/
noncomputable def classifyingClass (d : ℕ) (G : Type) [Group G] (J : G)
    (hJc : J ∈ Subgroup.center G) (hd : 0 < d) (hord : orderOf J = d) :
    NormalizedCohomology (barCommutativeNerve d G J hJc) (ZMod d) 2 :=
  (toPrincipalBundle d G J hJc hd hord).classifyingClass

/-- `commutativeNerve d G` is isomorphic as a principal `N(ZMod d)`-bundle over
`barCommutativeNerve d G J hJc` to a twisted product `twistedProduct (barCommutativeNerve ...)`. -/
theorem exists_iso_twistedProduct (d : ℕ) (G : Type) [Group G] (J : G)
    (hJc : J ∈ Subgroup.center G) (hd : 0 < d) (hord : orderOf J = d) :
    ∃ (γ : Cochain (barCommutativeNerve d G J hJc) (ZMod d) 2)
      (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0),
      Nonempty (PrincipalBundle.Iso (twistedProduct.toPrincipalBundle γ hγ_norm hγ_cocycle)
        (toPrincipalBundle d G J hJc hd hord)) :=
  (toPrincipalBundle d G J hJc hd hord).exists_iso_twistedProduct

end barCommutativeNerve

private lemma equivariant_deg_one_of_fiberIncl_comp_eq {X : SSet.{0}} [Subsingleton (X _⦋0⦌)]
    (x₀ : X _⦋0⦌) {d : ℕ} {G : Type} [Group G] {J : G} (hJd : J ^ d = 1)
    {γ : Cochain X (ZMod d) 2} {hγ_norm : IsNormalizedCochain γ} {hγ_cocycle : coboundary γ = 0}
    (F : twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle ⟶ commutativeNerve d G)
    (hfib : twistedProduct.fiberIncl x₀ γ hγ_norm hγ_cocycle ≫ F =
      commutativeNerve.iotaCentral d J hJd)
    (b : (nerveAddGroup.{0} (ZMod d)) _⦋1⦌)
    (q : (twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle) _⦋1⦌) :
    (F.app (op ⦋1⦌) (twistedProduct.act (op ⦋1⦌) b q)).coords 0 =
      zmodPowHom d J hJd (Multiplicative.ofAdd (nerveAddGroup.edgeEquiv b)) *
        (F.app (op ⦋1⦌) q).coords 0 := by
  let θ : pi1 (twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle) →* G :=
    (pi1NerveAdjunctionEquiv _ G).symm (F ≫ commutativeNerve.toNerve d G)
  have hθ_of : ∀ r : (twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle) _⦋1⦌,
      θ (pi1.of r) = (F.app (op ⦋1⦌) r).coords 0 := fun r ↦
    (pi1NerveAdjunctionEquiv_symm_of (F ≫ commutativeNerve.toNerve d G) r).trans
      (commutativeNerve.edgeElem_toNerve_app (F.app (op ⦋1⦌) r))
  have hθ_cent : ∀ c : Multiplicative (ZMod d),
      θ (twistedProduct.centralHom x₀ γ hγ_norm hγ_cocycle c) = zmodPowHom d J hJd c := fun c ↦ by
    let q : (twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle) _⦋1⦌ :=
      (nerveAddGroup.edgeEquiv.symm (Multiplicative.toAdd c), X.σ 0 x₀)
    have hq_eq : twistedProduct.centralHom x₀ γ hγ_norm hγ_cocycle c = pi1.of q := rfl
    rw [hq_eq, hθ_of q]
    have hq : q = (twistedProduct.fiberIncl x₀ γ hγ_norm hγ_cocycle).app (op ⦋1⦌)
        (nerveAddGroup.edgeEquiv.symm (Multiplicative.toAdd c)) :=
      Prod.ext rfl (twistedProduct.const_one_zero_eq_σ_zero x₀).symm
    rw [hq]
    have hf := congrArg (fun s : CommutativeNerveSimplex d G 1 ↦ s.coords 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfib (op ⦋1⦌))
        (nerveAddGroup.edgeEquiv.symm (Multiplicative.toAdd c)))
    exact hf.trans (congrArg (zmodPowHom d J hJd) (Multiplicative.toAdd.injective
      (nerveAddGroup.eval_edgeEquiv_symm (Multiplicative.toAdd c))))
  rcases q with ⟨q₁, e⟩
  have hgen : ∀ u : ZMod d,
      θ (twistedProduct.pi1Gen γ hγ_norm hγ_cocycle u e) =
        zmodPowHom d J hJd (Multiplicative.ofAdd u) *
          θ (twistedProduct.pi1Gen γ hγ_norm hγ_cocycle 0 e) := fun u ↦ by
    have htgt := (twistedProduct.pi1Gen_eq_tgt_mul (γ := γ) (hγ_norm := hγ_norm)
      (hγ_cocycle := hγ_cocycle) u e).symm
    rw [Subsingleton.elim (X.δ 0 e) x₀] at htgt
    have hcent_u : twistedProduct.pi1Gen γ hγ_norm hγ_cocycle u (X.σ 0 x₀) =
        twistedProduct.centralHom x₀ γ hγ_norm hγ_cocycle (Multiplicative.ofAdd u) := rfl
    rw [htgt, map_mul, hcent_u, hθ_cent]
  let q' : (twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle) _⦋1⦌ := (q₁, e)
  let bq : (twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle) _⦋1⦌ :=
    twistedProduct.act (X := X) (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle)
      (op ⦋1⦌) b q'
  rw [← hθ_of bq, ← hθ_of q']
  have hbq : pi1.of bq =
      twistedProduct.pi1Gen γ hγ_norm hγ_cocycle (nerveAddGroup.edgeEquiv (b + q₁)) e :=
    congrArg pi1.of (Prod.ext (nerveAddGroup.edgeEquiv.symm_apply_apply _).symm rfl)
  have hq' : pi1.of q' =
      twistedProduct.pi1Gen γ hγ_norm hγ_cocycle (nerveAddGroup.edgeEquiv q₁) e :=
    congrArg pi1.of (Prod.ext (nerveAddGroup.edgeEquiv.symm_apply_apply _).symm rfl)
  rw [hbq, hq', hgen (nerveAddGroup.edgeEquiv (b + q₁)), hgen (nerveAddGroup.edgeEquiv q₁),
    map_add, ofAdd_add, map_mul, mul_assoc]

/-- Over a `0`-reduced base `X`, any simplicial map `F : X_γ ⟶ commutativeNerve d G` commuting
with `fiberIncl x₀` and `iotaCentral` is automatically `N(ZMod d)`-equivariant. -/
theorem twistedProduct.equivariant_of_fiberIncl_comp_eq {X : SSet.{0}} [Subsingleton (X _⦋0⦌)]
    (x₀ : X _⦋0⦌) {d : ℕ} {G : Type} [Group G] {J : G} (hJc : J ∈ Subgroup.center G)
    (hd : 0 < d) (hord : orderOf J = d) {γ : Cochain X (ZMod d) 2}
    {hγ_norm : IsNormalizedCochain γ} {hγ_cocycle : coboundary γ = 0}
    (F : twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle ⟶ commutativeNerve d G)
    (hfib : twistedProduct.fiberIncl x₀ γ hγ_norm hγ_cocycle ≫ F =
      commutativeNerve.iotaCentral d J (hord ▸ pow_orderOf_eq_one J))
    (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{0} (ZMod d)).obj n)
    (p : (twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle).obj n) :
    F.app n (twistedProduct.act n a p) =
      (barCommutativeNerve.toPrincipalBundle d G J hJc hd hord).act n a (F.app n p) := by
  apply CommutativeNerveSimplex.ext; funext k
  let α : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe k.castSucc k.succ (Fin.castSucc_le_succ k)
  let ap : (twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle).obj n :=
    twistedProduct.act (X := X) (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle) n a p
  have hcoord : ∀ y : (commutativeNerve d G).obj n,
      y.coords k = ((commutativeNerve d G).map α.op y).coords 0 := fun y ↦
    (intervalProd_succ_eq y.coords k).symm
  have hrhs : ((barCommutativeNerve.toPrincipalBundle d G J hJc hd hord).act n a
      (F.app n p)).coords k =
      zmodPowHom d J (hord ▸ pow_orderOf_eq_one J) (a.map' k.val (k.val + 1)).down *
        (F.app n p).coords k := rfl
  have hmap_edge : Multiplicative.ofAdd
      (nerveAddGroup.edgeEquiv ((nerveAddGroup.{0} (ZMod d)).map α.op a)) =
      (a.map' k.val (k.val + 1)).down := by
    apply Multiplicative.toAdd.injective
    rfl
  have hma : (twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle).map α.op ap =
      twistedProduct.act (X := X) (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle)
        (op ⦋1⦌) ((nerveAddGroup.{0} (ZMod d)).map α.op a)
        ((twistedProduct X (ZMod d) γ hγ_norm hγ_cocycle).map α.op p) :=
    twistedProduct.map_act (X := X) (γ := γ) (hγ_norm := hγ_norm) (hγ_cocycle := hγ_cocycle)
      α.op a p
  change (F.app n ap).coords k = _
  rw [hrhs, hcoord (F.app n ap), ← NatTrans.naturality_apply F α.op ap, hma,
    equivariant_deg_one_of_fiberIncl_comp_eq x₀ (hord ▸ pow_orderOf_eq_one J) F hfib,
    hmap_edge, NatTrans.naturality_apply F α.op p, ← hcoord (F.app n p)]

end CommutativeNerveBundle

end SSet
