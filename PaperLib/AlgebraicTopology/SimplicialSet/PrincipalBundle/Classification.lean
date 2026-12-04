module

public import PaperLib.AlgebraicTopology.SimplicialSet.TwistedProduct

import Mathlib.Tactic.Abel

/-!
# Principal Simplicial `NA`-Bundles and Classification by `H²(X; A)`

This module defines principal `NA`-bundles over a simplicial set `X` (`SSet.PrincipalBundle X A`),
establishes the normalized cohomology comparison isomorphisms in degrees `1` and `2`
(`NormalizedCohomology X A n ≃+ Cohomology X A n`), proves that every principal `NA`-bundle is
isomorphic over `𝟙 X` to a twisted Cartesian product `twistedProduct X A γ` (and is in particular
a Kan fibration), and proves the classification theorem identifying isomorphism classes of
principal `NA`-bundles with `NormalizedCohomology X A 2` and `Cohomology X A 2` naturally under
pullback.

## Main declarations

* `SSet.normalizedCohomologyEquivOne`, `SSet.normalizedCohomologyEquivTwo`:
  canonical additive equivalences `NormalizedCohomology X A n ≃+ Cohomology X A n` (`n = 1, 2`).
* `SSet.PrincipalBundle`, `SSet.twistedProduct.toPrincipalBundle`, `SSet.PrincipalBundle.Hom`,
  `SSet.PrincipalBundle.Iso`, `SSet.PrincipalBundle.pullback`,
  `SSet.PrincipalBundle.homPullbackEquiv`, `SSet.PrincipalBundle.pullbackTwistedProductIso`:
  principal `NA`-bundles in `SSet.{u}`, equivariant bundle morphisms (automatically isomorphisms
  over `𝟙 X`), pullbacks, and the canonical bundle structure on `twistedProduct X A γ`.
* `SSet.PrincipalBundle.exists_iso_twistedProduct`,
  `SSet.PrincipalBundle.homTwistedProductEquivSection`,
  `SSet.PrincipalBundle.twistedProduct_iso_iff`,
  `SSet.PrincipalBundle.twistedProduct_iso_iff_cohomology`,
  `SSet.PrincipalBundle.fibration_proj`:
  twisted-product presentation, section bijection for morphisms between twisted products,
  cohomological isomorphism criterion, and Kan fibration permanence.
* `SSet.PrincipalBundle.IsoClass`, `SSet.PrincipalBundle.classifyingClass`,
  `SSet.PrincipalBundle.iso_iff_classifyingClass_eq`,
  `SSet.PrincipalBundle.classifyingClass_pullback`,
  `SSet.PrincipalBundle.classificationEquiv`,
  `SSet.PrincipalBundle.classificationCohomologyEquiv`,
  `SSet.instNontrivialPrincipalBundleIsoClassZModTwo`:
  classifying cohomology class, pullback naturality, classification bijections, and nontriviality
  witness on `nerveAddGroup (ZMod 2)`.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace SSet

section NormalizedComparison

section

variable {X : SSet.{u}} {A : Type v} [AddCommGroup A]

/-- Every `1`-cocycle is automatically normalized. -/
lemma isNormalizedCochain_of_cocycle_one {c : Cochain X A 1} (hc : coboundary c = 0) :
    IsNormalizedCochain c := by
  rw [isNormalizedCochain_one_iff]; intro v
  have h := congrFun hc (X.σ 0 (X.σ 0 v)); rw [coboundary_one_apply] at h
  have hd0 : X.δ 0 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := X.δ_comp_σ_self_apply (0 : Fin 2) _
  have hd1 : X.δ 1 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := X.δ_comp_σ_succ_apply (0 : Fin 2) _
  have hd2 : X.δ 2 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := by
    have hσ := X.σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl v
    change X.σ 0 (X.σ 0 v) = X.σ 1 (X.σ 0 v) at hσ
    rw [hσ]; exact X.δ_comp_σ_succ_apply (1 : Fin 2) _
  rw [hd0, hd1, hd2, sub_self, zero_add] at h
  exact h

/-- Every `2`-cocycle `c` becomes normalized after subtracting `coboundary (fun e ↦ c (X.σ 0 e))`.
-/
lemma isNormalizedCochain_sub_coboundary_two {c : Cochain X A 2} (hc : coboundary c = 0) :
    IsNormalizedCochain (c - coboundary (fun e : X _⦋1⦌ ↦ c (X.σ 0 e))) := by
  let β : Cochain X A 1 := fun e ↦ c (X.σ 0 e)
  have h0 : ∀ e : X _⦋1⦌, (c - coboundary β) (X.σ 0 e) = 0 := fun e ↦ by
    have h := congrFun hc (X.σ 0 (X.σ 0 e)); rw [coboundary_two_apply] at h
    have hd0 : X.δ 0 (X.σ 0 (X.σ 0 e)) = X.σ 0 e := X.δ_comp_σ_self_apply (0 : Fin 3) _
    have hd1 : X.δ 1 (X.σ 0 (X.σ 0 e)) = X.σ 0 e := X.δ_comp_σ_succ_apply (0 : Fin 3) _
    have hd2 : X.δ 2 (X.σ 0 (X.σ 0 e)) = X.σ 0 (X.δ 1 (X.σ 0 e)) :=
      X.δ_comp_σ_of_gt'_apply (i := (2 : Fin 4)) (j := (0 : Fin 3)) (by decide) _
    have hd3 : X.δ 3 (X.σ 0 (X.σ 0 e)) = X.σ 0 (X.δ 2 (X.σ 0 e)) :=
      X.δ_comp_σ_of_gt'_apply (i := (3 : Fin 4)) (j := (0 : Fin 3)) (by decide) _
    have he0 : X.δ 0 (X.σ 0 e) = e := X.δ_comp_σ_self_apply (0 : Fin 2) e
    have he1 : X.δ 1 (X.σ 0 e) = e := X.δ_comp_σ_succ_apply (0 : Fin 2) e
    have he2 : X.δ 2 (X.σ 0 e) = X.σ 0 (X.δ 1 e) :=
      X.δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) e
    change _ - _ + _ - _ = 0 at h
    rw [hd0, hd1, hd2, hd3, he1, he2, sub_self, zero_add, sub_eq_zero] at h
    change c (X.σ 0 e) - coboundary β (X.σ 0 e) = 0
    rw [coboundary_one_apply, he0, he1, he2]
    change c (X.σ 0 e) - (β e - β e + c _) = 0
    rw [sub_self, zero_add, ← h, sub_self]
  rw [isNormalizedCochain_two_iff]; refine ⟨h0, fun e ↦ ?_⟩
  let c' : Cochain X A 2 := c - coboundary β
  have h : coboundary c' (X.σ 2 (X.σ 1 e)) = 0 :=
    congrFun (by change coboundary c' = 0; rw [map_sub, coboundary_coboundary, hc, sub_zero]) _
  rw [coboundary_two_apply] at h
  have hd0 : X.δ 0 (X.σ 2 (X.σ 1 e)) = X.σ 1 (X.δ 0 (X.σ 1 e)) :=
    X.δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide) _
  have hd1 : X.δ 1 (X.σ 2 (X.σ 1 e)) = X.σ 1 (X.δ 1 (X.σ 1 e)) :=
    X.δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := (1 : Fin 2)) le_rfl _
  have hd2 : X.δ 2 (X.σ 2 (X.σ 1 e)) = X.σ 1 e := X.δ_comp_σ_self_apply (2 : Fin 3) _
  have hd3 : X.δ 3 (X.σ 2 (X.σ 1 e)) = X.σ 1 e := X.δ_comp_σ_succ_apply (2 : Fin 3) _
  have he0 : X.δ 0 (X.σ 1 e) = X.σ 0 (X.δ 0 e) :=
    X.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e
  have he1 : X.δ 1 (X.σ 1 e) = e := X.δ_comp_σ_self_apply (1 : Fin 2) e
  have hσ : X.σ 1 (X.σ 0 (X.δ 0 e)) = X.σ 0 (X.σ 0 (X.δ 0 e)) :=
    (X.σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl (X.δ 0 e)).symm
  rw [hd0, hd1, hd2, hd3, he0, he1, hσ] at h
  have h0' : c' (X.σ 0 (X.σ 0 (X.δ 0 e))) = 0 := h0 (X.σ 0 (X.δ 0 e))
  rw [h0'] at h
  exact neg_eq_zero.mp (by
    rwa [← show 0 - c' (X.σ 1 e) + c' (X.σ 1 e) - c' (X.σ 1 e) = -c' (X.σ 1 e) by abel])

end

/-- Canonical additive equivalence `NormalizedCohomology X A 1 ≃+ Cohomology X A 1`. -/
noncomputable def normalizedCohomologyEquivOne (X : SSet.{u}) (A : Type v) [AddCommGroup A] :
    NormalizedCohomology X A 1 ≃+ Cohomology X A 1 :=
  AddEquiv.ofBijective (normalizedCohomologyToCohomology X A 1)
    ⟨fun x y hxy ↦ by
      obtain ⟨cx, rfl⟩ := normalizedCohomologyMk_surjective 1 x
      obtain ⟨cy, rfl⟩ := normalizedCohomologyMk_surjective 1 y
      obtain ⟨b, hb⟩ := (cohomologyMk_eq_zero_iff _).mp
        (show cohomologyMk (⟨cx.1.1, (mem_normalizedCocycleSubgroup_iff).mp cx.2⟩ -
            ⟨cy.1.1, (mem_normalizedCocycleSubgroup_iff).mp cy.2⟩) = 0 by
          rw [map_sub, sub_eq_zero]; exact hxy)
      rw [← sub_eq_zero, ← map_sub, normalizedCohomologyMk_eq_zero_iff]
      exact ⟨⟨b, isNormalizedCochain_zero_dim b⟩, Subtype.ext hb⟩,
     fun z ↦ by
      obtain ⟨c, rfl⟩ := cohomologyMk_surjective 1 z
      exact ⟨normalizedCohomologyMk ⟨⟨c.1, isNormalizedCochain_of_cocycle_one c.2⟩,
        (mem_normalizedCocycleSubgroup_iff).mpr c.2⟩, rfl⟩⟩

/-- Canonical additive equivalence `NormalizedCohomology X A 2 ≃+ Cohomology X A 2`. -/
noncomputable def normalizedCohomologyEquivTwo (X : SSet.{u}) (A : Type v) [AddCommGroup A] :
    NormalizedCohomology X A 2 ≃+ Cohomology X A 2 :=
  AddEquiv.ofBijective (normalizedCohomologyToCohomology X A 2)
    ⟨fun x y hxy ↦ by
      obtain ⟨cx, rfl⟩ := normalizedCohomologyMk_surjective 2 x
      obtain ⟨cy, rfl⟩ := normalizedCohomologyMk_surjective 2 y
      obtain ⟨b, hb⟩ := (cohomologyMk_eq_zero_iff _).mp
        (show cohomologyMk (⟨cx.1.1, (mem_normalizedCocycleSubgroup_iff).mp cx.2⟩ -
            ⟨cy.1.1, (mem_normalizedCocycleSubgroup_iff).mp cy.2⟩) = 0 by
          rw [map_sub, sub_eq_zero]; exact hxy)
      have hb' : coboundary b = cx.1.1 - cy.1.1 := hb
      have hbn : IsNormalizedCochain b := by
        rw [isNormalizedCochain_one_iff]; intro v
        have h := congrFun hb' (X.σ 0 (X.σ 0 v)); rw [coboundary_one_apply] at h
        have hd0 : X.δ 0 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := X.δ_comp_σ_self_apply (0 : Fin 2) _
        have hd1 : X.δ 1 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := X.δ_comp_σ_succ_apply (0 : Fin 2) _
        have hd2 : X.δ 2 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := by
          have hσ := X.σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl v
          change X.σ 0 (X.σ 0 v) = X.σ 1 (X.σ 0 v) at hσ
          rw [hσ]; exact X.δ_comp_σ_succ_apply (1 : Fin 2) _
        change b _ - b _ + b _ = cx.1.1 _ - cy.1.1 _ at h
        rw [hd0, hd1, hd2, cx.1.2 _ (X.σ_mem_degenerate 0 _), cy.1.2 _ (X.σ_mem_degenerate 0 _),
          sub_self, sub_self, zero_add] at h
        exact h
      rw [← sub_eq_zero, ← map_sub, normalizedCohomologyMk_eq_zero_iff]
      exact ⟨⟨b, hbn⟩, Subtype.ext hb'⟩,
     fun z ↦ by
      obtain ⟨c, rfl⟩ := cohomologyMk_surjective 2 z
      let β : Cochain X A 1 := fun e ↦ c.1 (X.σ 0 e)
      have hc'_coc : coboundary (c.1 - coboundary β) = 0 := by
        rw [map_sub, coboundary_coboundary, c.2, sub_zero]
      refine ⟨normalizedCohomologyMk
        ⟨⟨c.1 - coboundary β, isNormalizedCochain_sub_coboundary_two c.2⟩,
          (mem_normalizedCocycleSubgroup_iff).mpr hc'_coc⟩, ?_⟩
      change cohomologyMk ⟨c.1 - coboundary β, hc'_coc⟩ = cohomologyMk c
      rw [← sub_eq_zero, ← map_sub, cohomologyMk_eq_zero_iff]
      exact ⟨-β, by change coboundary (-β) = c.1 - coboundary β - c.1; rw [map_neg]; abel⟩⟩

end NormalizedComparison

section BundleStructure

/-- A principal `NA`-bundle over `X` in `SSet.{u}`, where `NA = nerveAddGroup.{u} A`: a simplicial
set `total` with a degreewise surjective projection `proj : total ⟶ X` and a simplicial left
action `act` of `NA` that is free and transitive on every fiber of `proj`. -/
structure PrincipalBundle (X : SSet.{u}) (A : Type u) [AddCommGroup A] where
  /-- The total simplicial set of the principal bundle. -/
  total : SSet.{u}
  /-- The bundle projection morphism `total ⟶ X`. -/
  proj : total ⟶ X
  /-- The bundle projection is surjective in every simplicial degree. -/
  proj_surjective : ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (proj.app n)
  /-- The degreewise left action of `nerveAddGroup A` on `total`. -/
  act : ∀ n : SimplexCategoryᵒᵖ, (nerveAddGroup.{u} A).obj n → total.obj n → total.obj n
  /-- The `NA`-action preserves fibers of `proj`. -/
  proj_act : ∀ (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{u} A).obj n) (p : total.obj n),
    proj.app n (act n a p) = proj.app n p
  /-- The zero simplex acts trivially. -/
  zero_act : ∀ (n : SimplexCategoryᵒᵖ) (p : total.obj n), act n 0 p = p
  /-- Additivity of the degreewise `NA`-action. -/
  add_act : ∀ (n : SimplexCategoryᵒᵖ) (a b : (nerveAddGroup.{u} A).obj n) (p : total.obj n),
    act n (a + b) p = act n a (act n b p)
  /-- Compatibility of the action with simplicial structure maps. -/
  map_act : ∀ {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (a : (nerveAddGroup.{u} A).obj m)
    (p : total.obj m),
    total.map φ (act m a p) = act n ((nerveAddGroup.{u} A).map φ a) (total.map φ p)
  /-- The `NA`-action is simply transitive on every fiber of `proj`. -/
  existsUnique_act : ∀ {n : SimplexCategoryᵒᵖ} {p q : total.obj n},
    proj.app n p = proj.app n q → ∃! a : (nerveAddGroup.{u} A).obj n, act n a p = q

/-- Every `twistedProduct X A γ` is canonically a `PrincipalBundle X A`. -/
def twistedProduct.toPrincipalBundle {X : SSet.{u}} {A : Type u} [AddCommGroup A]
    (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0) :
    PrincipalBundle X A where
  total := twistedProduct X A γ hγ_norm hγ_cocycle
  proj := twistedProduct.proj γ hγ_norm hγ_cocycle
  proj_surjective := twistedProduct.proj_surjective γ hγ_norm hγ_cocycle
  act := twistedProduct.act
  proj_act := twistedProduct.proj_act
  zero_act := twistedProduct.zero_act
  add_act := twistedProduct.add_act
  map_act := twistedProduct.map_act
  existsUnique_act := twistedProduct.act_unique_of_proj_eq _

namespace PrincipalBundle

variable {X Y Z : SSet.{u}} {A : Type u} [AddCommGroup A]

/-- Unique fiber difference `diff B hpq ∈ NA_n` satisfying `B.act n (B.diff hpq) p = q`. -/
noncomputable def diff (B : PrincipalBundle X A) {n : SimplexCategoryᵒᵖ} {p q : B.total.obj n}
    (hpq : B.proj.app n p = B.proj.app n q) : (nerveAddGroup.{u} A).obj n :=
  (B.existsUnique_act hpq).choose

@[simp]
lemma act_diff (B : PrincipalBundle X A) {n : SimplexCategoryᵒᵖ} {p q : B.total.obj n}
    (hpq : B.proj.app n p = B.proj.app n q) : B.act n (B.diff hpq) p = q :=
  (B.existsUnique_act hpq).choose_spec.1

lemma eq_diff_of_act_eq (B : PrincipalBundle X A) {n : SimplexCategoryᵒᵖ} {p q : B.total.obj n}
    (hpq : B.proj.app n p = B.proj.app n q) {a : (nerveAddGroup.{u} A).obj n}
    (ha : B.act n a p = q) : a = B.diff hpq :=
  (B.existsUnique_act hpq).choose_spec.2 a ha

lemma diff_self (B : PrincipalBundle X A) {n : SimplexCategoryᵒᵖ} (p : B.total.obj n) :
    B.diff (rfl : B.proj.app n p = B.proj.app n p) = 0 :=
  (B.eq_diff_of_act_eq rfl (B.zero_act n p)).symm

lemma act_injective (B : PrincipalBundle X A) (n : SimplexCategoryᵒᵖ) (p : B.total.obj n) :
    Function.Injective fun a ↦ B.act n a p := fun a b hab ↦ by
  have h : B.proj.app n p = B.proj.app n (B.act n b p) := (B.proj_act n b p).symm
  exact (B.eq_diff_of_act_eq h hab).trans (B.eq_diff_of_act_eq h rfl).symm

/-- An `NA`-equivariant morphism of principal `NA`-bundles `B₁ → B₂` covering `f : X ⟶ Y`. -/
@[ext]
structure Hom (B₁ : PrincipalBundle X A) (B₂ : PrincipalBundle Y A) (f : X ⟶ Y) where
  /-- The underlying morphism of total simplicial sets. -/
  toHom : B₁.total ⟶ B₂.total
  /-- Compatibility with the bundle projections over `f`. -/
  comm : toHom ≫ B₂.proj = B₁.proj ≫ f
  /-- Equivariance with respect to the degreewise `NA`-actions. -/
  equivariant : ∀ (n : SimplexCategoryᵒᵖ) (a : (nerveAddGroup.{u} A).obj n) (p : B₁.total.obj n),
    toHom.app n (B₁.act n a p) = B₂.act n a (toHom.app n p)

/-- Identity bundle morphism covering `𝟙 X`. -/
def Hom.id (B : PrincipalBundle X A) : Hom B B (𝟙 X) where
  toHom := 𝟙 B.total
  comm := (Category.id_comp B.proj).trans (Category.comp_id B.proj).symm
  equivariant _ _ _ := rfl

/-- Composition of equivariant bundle morphisms. -/
def Hom.comp {B₁ : PrincipalBundle X A} {B₂ : PrincipalBundle Y A} {B₃ : PrincipalBundle Z A}
    {f : X ⟶ Y} {g : Y ⟶ Z} (F : Hom B₁ B₂ f) (G : Hom B₂ B₃ g) : Hom B₁ B₃ (f ≫ g) where
  toHom := F.toHom ≫ G.toHom
  comm := by rw [Category.assoc, G.comm, ← Category.assoc, F.comm, Category.assoc]
  equivariant n a p := by
    change G.toHom.app n (F.toHom.app n (B₁.act n a p)) =
      B₃.act n a (G.toHom.app n (F.toHom.app n p))
    rw [F.equivariant, G.equivariant]

/-- Every `NA`-equivariant morphism `Hom B₁ B₂ (𝟙 X)` over `X` is degreewise bijective. -/
theorem Hom.bijective_app {B₁ B₂ : PrincipalBundle X A} (F : Hom B₁ B₂ (𝟙 X))
    (n : SimplexCategoryᵒᵖ) : Function.Bijective (F.toHom.app n) := by
  have hproj : ∀ p : B₁.total.obj n, B₂.proj.app n (F.toHom.app n p) = B₁.proj.app n p := fun p ↦ by
    simpa using ConcreteCategory.congr_hom (NatTrans.congr_app F.comm n) p
  refine ⟨fun p q hpq ↦ ?_, fun r ↦ ?_⟩
  · have hbase : B₁.proj.app n p = B₁.proj.app n q := by rw [← hproj p, hpq, hproj q]
    have hact := congrArg (F.toHom.app n) (B₁.act_diff hbase)
    rw [F.equivariant, hpq] at hact
    have hd0 : B₁.diff hbase = 0 :=
      B₂.act_injective n (F.toHom.app n q) (hact.trans (B₂.zero_act n _).symm)
    rw [← B₁.act_diff hbase, hd0, B₁.zero_act]
  · obtain ⟨p, hp⟩ := B₁.proj_surjective n (B₂.proj.app n r)
    have hbase : B₂.proj.app n (F.toHom.app n p) = B₂.proj.app n r := (hproj p).trans hp
    exact ⟨B₁.act n (B₂.diff hbase) p, (F.equivariant n _ p).trans (B₂.act_diff hbase)⟩

/-- Inverse of an `NA`-equivariant bundle morphism over `X`. -/
noncomputable def Hom.symm {B₁ B₂ : PrincipalBundle X A} (F : Hom B₁ B₂ (𝟙 X)) :
    Hom B₂ B₁ (𝟙 X) where
  toHom :=
    { app n := ↾(Equiv.ofBijective _ (F.bijective_app n)).symm
      naturality n m φ := by
        apply ConcreteCategory.hom_ext; intro q
        let eN := Equiv.ofBijective _ (F.bijective_app n)
        let eM := Equiv.ofBijective _ (F.bijective_app m)
        apply eM.injective
        have hnat := NatTrans.naturality_apply F.toHom φ (eN.symm q)
        change eM (eM.symm (B₂.total.map φ q)) = F.toHom.app m (B₁.total.map φ (eN.symm q))
        rw [eM.apply_symm_apply, hnat]
        exact congrArg (B₂.total.map φ) (eN.apply_symm_apply q).symm }
  comm := by
    ext n q; let eN := Equiv.ofBijective _ (F.bijective_app n)
    have hcomm : B₂.proj.app n (F.toHom.app n (eN.symm q)) = B₁.proj.app n (eN.symm q) := by
      simpa [Category.comp_id] using ConcreteCategory.congr_hom (NatTrans.congr_app F.comm n)
        (eN.symm q)
    change B₁.proj.app n (eN.symm q) = B₂.proj.app n q
    rw [← hcomm]; exact congrArg (B₂.proj.app n) (eN.apply_symm_apply q)
  equivariant n a q := by
    let eN := Equiv.ofBijective _ (F.bijective_app n)
    apply eN.injective
    change eN (eN.symm (B₂.act n a q)) = F.toHom.app n (B₁.act n a (eN.symm q))
    rw [eN.apply_symm_apply, F.equivariant]
    exact congrArg (B₂.act n a) (eN.apply_symm_apply q).symm

/-- An `NA`-equivariant isomorphism between principal `NA`-bundles over `X`. -/
structure Iso (B₁ B₂ : PrincipalBundle X A) where
  /-- The forward bundle morphism over `𝟙 X`. -/
  hom : Hom B₁ B₂ (𝟙 X)
  /-- The inverse bundle morphism over `𝟙 X`. -/
  inv : Hom B₂ B₁ (𝟙 X)
  /-- Left-inverse identity on total spaces. -/
  hom_inv_id : hom.toHom ≫ inv.toHom = 𝟙 B₁.total
  /-- Right-inverse identity on total spaces. -/
  inv_hom_id : inv.toHom ≫ hom.toHom = 𝟙 B₂.total

/-- Every `Hom B₁ B₂ (𝟙 X)` upgrades automatically to a `PrincipalBundle.Iso B₁ B₂`. -/
noncomputable def Hom.toIso {B₁ B₂ : PrincipalBundle X A} (F : Hom B₁ B₂ (𝟙 X)) : Iso B₁ B₂ where
  hom := F
  inv := F.symm
  hom_inv_id := by
    ext n p
    exact (Equiv.ofBijective _ (F.bijective_app n)).symm_apply_apply p
  inv_hom_id := by
    ext n q
    exact (Equiv.ofBijective _ (F.bijective_app n)).apply_symm_apply q

/-- Reflexivity of `PrincipalBundle.Iso`. -/
def Iso.refl (B : PrincipalBundle X A) : Iso B B :=
  ⟨Hom.id B, Hom.id B, Category.id_comp _, Category.id_comp _⟩

/-- Symmetry of `PrincipalBundle.Iso`. -/
def Iso.symm {B₁ B₂ : PrincipalBundle X A} (e : Iso B₁ B₂) : Iso B₂ B₁ :=
  ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩

/-- Transitivity of `PrincipalBundle.Iso`. -/
def Iso.trans {B₁ B₂ B₃ : PrincipalBundle X A} (e₁ : Iso B₁ B₂) (e₂ : Iso B₂ B₃) : Iso B₁ B₃ where
  hom := { (e₁.hom.comp e₂.hom) with comm := by simpa using (e₁.hom.comp e₂.hom).comm }
  inv := { (e₂.inv.comp e₁.inv) with comm := by simpa using (e₂.inv.comp e₁.inv).comm }
  hom_inv_id := by
    change (e₁.hom.toHom ≫ e₂.hom.toHom) ≫ (e₂.inv.toHom ≫ e₁.inv.toHom) = _
    rw [Category.assoc, ← Category.assoc e₂.hom.toHom, e₂.hom_inv_id, Category.id_comp,
      e₁.hom_inv_id]
  inv_hom_id := by
    change (e₂.inv.toHom ≫ e₁.inv.toHom) ≫ (e₁.hom.toHom ≫ e₂.hom.toHom) = _
    rw [Category.assoc, ← Category.assoc e₁.inv.toHom, e₁.inv_hom_id, Category.id_comp,
      e₂.inv_hom_id]

/-- Explicit pullback of a `PrincipalBundle Y A` along `f : X ⟶ Y`. -/
def pullback (B : PrincipalBundle Y A) (f : X ⟶ Y) : PrincipalBundle X A where
  total :=
    { obj n := { p : B.total.obj n × X.obj n // B.proj.app n p.1 = f.app n p.2 }
      map φ := ↾fun p ↦ ⟨(B.total.map φ p.1.1, X.map φ p.1.2), by
        change B.proj.app _ (B.total.map φ p.1.1) = f.app _ (X.map φ p.1.2)
        rw [NatTrans.naturality_apply B.proj φ, p.2, ← NatTrans.naturality_apply f φ]⟩
      map_id n := by
        apply ConcreteCategory.hom_ext; intro p; exact Subtype.ext (Prod.ext
          (ConcreteCategory.congr_hom (B.total.map_id n) p.1.1)
          (ConcreteCategory.congr_hom (X.map_id n) p.1.2))
      map_comp φ ψ := by
        apply ConcreteCategory.hom_ext; intro p; exact Subtype.ext (Prod.ext
          (ConcreteCategory.congr_hom (B.total.map_comp φ ψ) p.1.1)
          (ConcreteCategory.congr_hom (X.map_comp φ ψ) p.1.2)) }
  proj := { app _ := ↾fun p ↦ p.1.2, naturality _ _ _ := rfl }
  proj_surjective n x := let ⟨e, he⟩ := B.proj_surjective n (f.app n x); ⟨⟨(e, x), he⟩, rfl⟩
  act n a p := ⟨(B.act n a p.1.1, p.1.2), (B.proj_act n a p.1.1).trans p.2⟩
  proj_act _ _ _ := rfl
  zero_act n p := Subtype.ext (Prod.ext (B.zero_act n p.1.1) rfl)
  add_act n a b p := Subtype.ext (Prod.ext (B.add_act n a b p.1.1) rfl)
  map_act φ a p := Subtype.ext (Prod.ext (B.map_act φ a p.1.1) rfl)
  existsUnique_act {n p q} hpq := by
    have hpq' : p.1.2 = q.1.2 := hpq
    have hproj : B.proj.app n p.1.1 = B.proj.app n q.1.1 :=
      p.2.trans ((congrArg (f.app n) hpq').trans q.2.symm)
    obtain ⟨a, ha, hu⟩ := B.existsUnique_act hproj
    exact ⟨a, Subtype.ext (Prod.ext ha hpq'), fun b hb ↦ hu b (congrArg (fun r ↦ r.1.1) hb)⟩

/-- Canonical bundle morphism `(B.pullback f) → B` covering `f : X ⟶ Y`. -/
def pullbackHom (B : PrincipalBundle Y A) (f : X ⟶ Y) : Hom (B.pullback f) B f where
  toHom :=
    { app n := ↾fun (p : { p : B.total.obj n × X.obj n // B.proj.app n p.1 = f.app n p.2 }) ↦ p.1.1
      naturality _ _ _ := rfl }
  comm := by ext n p; exact p.2
  equivariant _ _ _ := rfl

/-- Universal bijection: `Hom B₁ B₂ f ≃ Hom B₁ (B₂.pullback f) (𝟙 X)`. -/
def homPullbackEquiv (B₁ : PrincipalBundle X A) (B₂ : PrincipalBundle Y A) (f : X ⟶ Y) :
    Hom B₁ B₂ f ≃ Hom B₁ (B₂.pullback f) (𝟙 X) where
  toFun F :=
    { toHom :=
        { app n := ↾fun p : B₁.total.obj n ↦
            (⟨(F.toHom.app n p, B₁.proj.app n p),
              ConcreteCategory.congr_hom (NatTrans.congr_app F.comm n) p⟩ :
              { q : B₂.total.obj n × X.obj n // B₂.proj.app n q.1 = f.app n q.2 })
          naturality n m φ := by
            apply ConcreteCategory.hom_ext; intro p; refine Subtype.ext (Prod.ext ?_ ?_)
            · exact NatTrans.naturality_apply F.toHom φ p
            · exact NatTrans.naturality_apply B₁.proj φ p }
      comm := by
        ext n p; exact (Category.comp_id B₁.proj |> fun h ↦
          ConcreteCategory.congr_hom (NatTrans.congr_app h n) p).symm
      equivariant n a p := Subtype.ext (Prod.ext (F.equivariant n a p) (B₁.proj_act n a p)) }
  invFun G :=
    { (G.comp (B₂.pullbackHom f)) with
      comm := by rw [(G.comp (B₂.pullbackHom f)).comm, Category.id_comp] }
  left_inv _ := by ext n p; rfl
  right_inv G := by
    ext n p; refine Subtype.ext (Prod.ext rfl ?_)
    have hc := ConcreteCategory.congr_hom
      (NatTrans.congr_app (G.comm.trans (Category.comp_id B₁.proj)) n) p
    exact hc.symm

/-- Pullback of `twistedProduct Y A γ` along `f : X ⟶ Y` is canonically isomorphic to
`twistedProduct X A (cochainPullback f 2 γ)`. -/
noncomputable def pullbackTwistedProductIso (f : X ⟶ Y) (γ : Cochain Y A 2)
    (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0) :
    Iso (twistedProduct.toPrincipalBundle (cochainPullback f 2 γ)
          (isNormalizedCochain_cochainPullback f hγ_norm)
          (by rw [← cochainPullback_coboundary, hγ_cocycle, map_zero]))
        ((twistedProduct.toPrincipalBundle γ hγ_norm hγ_cocycle).pullback f) :=
  ((homPullbackEquiv _ _ f)
    { toHom := twistedProduct.pullbackMap f γ hγ_norm hγ_cocycle
      comm := twistedProduct.pullbackMap_comp_proj f γ hγ_norm hγ_cocycle
      equivariant := fun _ _ _ ↦ rfl }).toIso

end PrincipalBundle
end BundleStructure

section Classification

namespace PrincipalBundle

section

variable {X Y : SSet.{u}} {A : Type u} [AddCommGroup A]

private lemma eq_of_proj_eq_zero (B : PrincipalBundle X A) {p q : B.total _⦋0⦌}
    (h : B.proj.app (op ⦋0⦌) p = B.proj.app (op ⦋0⦌) q) : p = q := by
  rw [← B.act_diff h, Subsingleton.elim (B.diff h) 0, B.zero_act]

private noncomputable def rawLift (B : PrincipalBundle X A) {n : ℕ} (x : X _⦋n⦌) : B.total _⦋n⦌ :=
  (B.proj_surjective (op ⦋n⦌) x).choose

private lemma proj_rawLift (B : PrincipalBundle X A) {n : ℕ} (x : X _⦋n⦌) :
    B.proj.app (op ⦋n⦌) (B.rawLift x) = x :=
  (B.proj_surjective (op ⦋n⦌) x).choose_spec

private noncomputable def baseSec (B : PrincipalBundle X A) : ∀ {n : ℕ}, X _⦋n⦌ → B.total _⦋n⦌
  | 1, e =>
      @dite _ (∃ v : X _⦋0⦌, X.σ 0 v = e) (Classical.propDecidable _)
        (fun h ↦ B.total.σ 0 (B.rawLift h.choose)) (fun _ ↦ B.rawLift e)
  | _, x => B.rawLift x

private lemma proj_baseSec (B : PrincipalBundle X A) :
    ∀ {n : ℕ} (x : X _⦋n⦌), B.proj.app (op ⦋n⦌) (B.baseSec x) = x
  | 0, x => B.proj_rawLift x
  | 1, e => by
      by_cases h : ∃ v : X _⦋0⦌, X.σ 0 v = e
      · have hs : B.baseSec e = B.total.σ 0 (B.rawLift h.choose) :=
          dite_eq_left_of_eq_true (eq_true h)
        rw [hs, SSet.σ_naturality_apply B.proj (0 : Fin 1), B.proj_rawLift]; exact h.choose_spec
      · have hs : B.baseSec e = B.rawLift e := dite_eq_right_of_eq_false (eq_false h)
        rw [hs]; exact B.proj_rawLift e
  | _ + 2, x => B.proj_rawLift x

private noncomputable def secPot (B : PrincipalBundle X A) {n : ℕ} (x : X _⦋n⦌)
    (k : Fin (n + 1)) : A :=
  let α := SimplexCategory.mkOfLe (0 : Fin (n + 1)) k (Fin.zero_le k)
  nerveAddGroup.edgeEquiv (B.diff (p := B.baseSec (X.map α.op x))
    (q := B.total.map α.op (B.baseSec x))
    ((B.proj_baseSec _).trans ((NatTrans.naturality_apply B.proj α.op _).trans
      (congrArg (X.map α.op) (B.proj_baseSec x))).symm))

private noncomputable def normSec (B : PrincipalBundle X A) {n : ℕ} (x : X _⦋n⦌) : B.total _⦋n⦌ :=
  B.act (op ⦋n⦌) (-nerveAddGroup.ofPotential (B.secPot x)) (B.baseSec x)

private lemma proj_normSec (B : PrincipalBundle X A) {n : ℕ} (x : X _⦋n⦌) :
    B.proj.app (op ⦋n⦌) (B.normSec x) = x :=
  (B.proj_act _ _ _).trans (B.proj_baseSec x)

private lemma normSec_map_of_zero (B : PrincipalBundle X A) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (hφ : φ.toOrderHom 0 = 0) (x : X _⦋n⦌) :
    B.total.map φ.op (B.normSec x) = B.normSec (X.map φ.op x) := by
  have hbase : B.proj.app (op ⦋m⦌) (B.baseSec (X.map φ.op x)) =
      B.proj.app (op ⦋m⦌) (B.total.map φ.op (B.baseSec x)) :=
    (B.proj_baseSec _).trans ((NatTrans.naturality_apply B.proj φ.op _).trans
      (congrArg (X.map φ.op) (B.proj_baseSec x))).symm
  let c := B.diff hbase
  have hact : B.total.map φ.op (B.baseSec x) = B.act (op ⦋m⦌) c (B.baseSec (X.map φ.op x)) :=
    (B.act_diff hbase).symm
  have hc0k : ∀ k : Fin (m + 1), nerveAddGroup.eval c 0 k (Fin.zero_le k) =
      B.secPot x (φ.toOrderHom k) - B.secPot (X.map φ.op x) k := fun k ↦ by
    let αk := SimplexCategory.mkOfLe (0 : Fin (m + 1)) k (Fin.zero_le k)
    let βk := SimplexCategory.mkOfLe (0 : Fin (n + 1)) (φ.toOrderHom k) (Fin.zero_le _)
    have hcomp : αk ≫ φ = βk := by
      ext t; fin_cases t
      · change (φ.toOrderHom 0).val = 0; rw [hφ]; rfl
      · rfl
    have hmap := congrArg (B.total.map αk.op) hact
    rw [simplexMap_comp αk φ βk hcomp (B.baseSec x), B.map_act] at hmap
    have hd1 : B.total.map αk.op (B.baseSec (X.map φ.op x)) =
        B.act (op ⦋1⦌) (nerveAddGroup.edgeEquiv.symm (B.secPot (X.map φ.op x) k))
          (B.baseSec (X.map βk.op x)) := by
      have hd := (B.act_diff (p := B.baseSec (X.map αk.op (X.map φ.op x)))
        (q := B.total.map αk.op (B.baseSec (X.map φ.op x)))
        ((B.proj_baseSec _).trans ((NatTrans.naturality_apply B.proj αk.op _).trans
          (congrArg (X.map αk.op) (B.proj_baseSec _))).symm)).symm
      rw [← nerveAddGroup.edgeEquiv.symm_apply_apply (B.diff _)] at hd
      change B.total.map αk.op (B.baseSec (X.map φ.op x)) =
        B.act (op ⦋1⦌) (nerveAddGroup.edgeEquiv.symm (B.secPot (X.map φ.op x) k))
          (B.baseSec (X.map αk.op (X.map φ.op x))) at hd
      rwa [simplexMap_comp αk φ βk hcomp x] at hd
    have hd2 : B.total.map βk.op (B.baseSec x) =
        B.act (op ⦋1⦌) (nerveAddGroup.edgeEquiv.symm (B.secPot x (φ.toOrderHom k)))
          (B.baseSec (X.map βk.op x)) := by
      have hd := (B.act_diff (p := B.baseSec (X.map βk.op x))
        (q := B.total.map βk.op (B.baseSec x))
        ((B.proj_baseSec _).trans ((NatTrans.naturality_apply B.proj βk.op _).trans
          (congrArg (X.map βk.op) (B.proj_baseSec _))).symm)).symm
      rwa [← nerveAddGroup.edgeEquiv.symm_apply_apply (B.diff _)] at hd
    rw [hd1, hd2, ← B.add_act] at hmap
    have heq := congrArg nerveAddGroup.edgeEquiv (B.act_injective (op ⦋1⦌) _ hmap)
    simp only [map_add, AddEquiv.apply_symm_apply] at heq
    exact eq_sub_of_add_eq heq.symm
  unfold normSec
  rw [B.map_act, hact, ← B.add_act]; congr 1
  apply nerveAddGroup.ext_eval; intro i j hij
  rw [nerveAddGroup.eval_add_simp, nerveAddGroup.eval_map, nerveAddGroup.eval_neg,
    nerveAddGroup.eval_ofPotential, nerveAddGroup.eval_eq_sub_zero c, hc0k j, hc0k i,
    nerveAddGroup.eval_neg, nerveAddGroup.eval_ofPotential]
  change -(B.secPot x (φ.toOrderHom j) - B.secPot x (φ.toOrderHom i)) +
      (B.secPot x (φ.toOrderHom j) - B.secPot (X.map φ.op x) j -
        (B.secPot x (φ.toOrderHom i) - B.secPot (X.map φ.op x) i)) =
    -(B.secPot (X.map φ.op x) j - B.secPot (X.map φ.op x) i)
  abel

private noncomputable def secCocycle (B : PrincipalBundle X A) : Cochain X A 2 := fun σ ↦
  nerveAddGroup.edgeEquiv (B.diff (p := B.normSec (X.δ 0 σ)) (q := B.total.δ 0 (B.normSec σ))
    ((B.proj_normSec _).trans ((SSet.δ_naturality_apply B.proj 0 _).trans
      (congrArg (X.δ 0) (B.proj_normSec σ))).symm))

private lemma normSec_δ_zero_two (B : PrincipalBundle X A) (σ : X _⦋2⦌) :
    B.total.δ 0 (B.normSec σ) =
      B.act (op ⦋1⦌) (nerveAddGroup.edgeEquiv.symm (B.secCocycle σ)) (B.normSec (X.δ 0 σ)) := by
  have hd := (B.act_diff (p := B.normSec (X.δ 0 σ)) (q := B.total.δ 0 (B.normSec σ))
    ((B.proj_normSec _).trans ((SSet.δ_naturality_apply B.proj 0 _).trans
      (congrArg (X.δ 0) (B.proj_normSec σ))).symm)).symm
  rwa [← nerveAddGroup.edgeEquiv.symm_apply_apply (B.diff _)] at hd

private lemma isNormalizedCochain_secCocycle (B : PrincipalBundle X A) :
    IsNormalizedCochain B.secCocycle := by
  have h1 : ∀ e : X _⦋1⦌, B.total.δ 0 (B.normSec e) = B.normSec (X.δ 0 e) := fun e ↦
    B.eq_of_proj_eq_zero (((SSet.δ_naturality_apply B.proj 0 _).trans
      (congrArg (X.δ 0) (B.proj_normSec e))).trans (B.proj_normSec _).symm)
  rw [isNormalizedCochain_two_iff]; constructor <;> intro e
  · have hσ0 : B.normSec (X.σ 0 e) = B.total.σ 0 (B.normSec e) :=
      (B.normSec_map_of_zero (SimplexCategory.σ (0 : Fin 2)) rfl e).symm
    have hd0 : B.total.δ 0 (B.normSec (X.σ 0 e)) = B.normSec (X.δ 0 (X.σ 0 e)) := by
      have ht : B.total.δ 0 (B.total.σ 0 (B.normSec e)) = B.normSec e :=
        B.total.δ_comp_σ_self_apply (0 : Fin 2) (B.normSec e)
      have hx : X.δ 0 (X.σ 0 e) = e := X.δ_comp_σ_self_apply (0 : Fin 2) e
      rw [hσ0, ht, hx]
    have hact := (B.zero_act (op ⦋1⦌) (B.normSec (X.δ 0 (X.σ 0 e)))).trans
      (hd0.symm.trans (B.normSec_δ_zero_two (X.σ 0 e)))
    simpa using (congrArg nerveAddGroup.edgeEquiv (B.act_injective (op ⦋1⦌) _ hact)).symm
  · have hσ1 : B.normSec (X.σ 1 e) = B.total.σ 1 (B.normSec e) :=
      (B.normSec_map_of_zero (SimplexCategory.σ (1 : Fin 2)) rfl e).symm
    have hd1 : B.total.δ 0 (B.normSec (X.σ 1 e)) = B.normSec (X.δ 0 (X.σ 1 e)) := by
      have ht : B.total.δ 0 (B.total.σ 1 (B.normSec e)) = B.total.σ 0 (B.total.δ 0 (B.normSec e)) :=
        B.total.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl (B.normSec e)
      have hx : X.δ 0 (X.σ 1 e) = X.σ 0 (X.δ 0 e) :=
        X.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e
      rw [hσ1, ht, h1 e, hx]
      exact B.normSec_map_of_zero (SimplexCategory.σ (0 : Fin 1)) rfl (X.δ 0 e)
    have hact := (B.zero_act (op ⦋1⦌) (B.normSec (X.δ 0 (X.σ 1 e)))).trans
      (hd1.symm.trans (B.normSec_δ_zero_two (X.σ 1 e)))
    simpa using (congrArg nerveAddGroup.edgeEquiv (B.act_injective (op ⦋1⦌) _ hact)).symm

private lemma normSec_map (B : PrincipalBundle X A) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    B.total.map φ.op (B.normSec x) =
      B.act (op ⦋m⦌) (twistMap B.secCocycle φ x) (B.normSec (X.map φ.op x)) := by
  have hbase : B.proj.app (op ⦋m⦌) (B.normSec (X.map φ.op x)) =
      B.proj.app (op ⦋m⦌) (B.total.map φ.op (B.normSec x)) :=
    (B.proj_normSec _).trans ((NatTrans.naturality_apply B.proj φ.op _).trans
      (congrArg (X.map φ.op) (B.proj_normSec x))).symm
  let θ := B.diff hbase
  have hact' : B.total.map φ.op (B.normSec x) = B.act (op ⦋m⦌) θ (B.normSec (X.map φ.op x)) :=
    (B.act_diff hbase).symm
  have hθ0k : ∀ k : Fin (m + 1), nerveAddGroup.eval θ 0 k (Fin.zero_le k) =
      B.secCocycle (X.map (SimplexCategory.mkOfLeComp (0 : Fin (n + 1)) (φ.toOrderHom 0)
        (φ.toOrderHom k) (Fin.zero_le _)
        (φ.toOrderHom.monotone (Fin.zero_le k))).op x) := fun k ↦ by
    let αk := SimplexCategory.mkOfLe (0 : Fin (m + 1)) k (Fin.zero_le k)
    let μk := SimplexCategory.mkOfLeComp (0 : Fin (n + 1)) (φ.toOrderHom 0) (φ.toOrderHom k)
      (Fin.zero_le _) (φ.toOrderHom.monotone (Fin.zero_le k))
    let βk : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe (φ.toOrderHom 0) (φ.toOrderHom k)
      (φ.toOrderHom.monotone (Fin.zero_le k))
    have hcomp1 : αk ≫ φ = βk := by ext t; fin_cases t <;> rfl
    have hcomp2 : SimplexCategory.δ (0 : Fin 3) ≫ μk = βk := by ext t; fin_cases t <;> rfl
    have hmap := congrArg (B.total.map αk.op) hact'
    rw [B.map_act, B.normSec_map_of_zero αk rfl, simplexMap_comp αk φ βk hcomp1 x,
      simplexMap_comp αk φ βk hcomp1 (B.normSec x),
      ← simplexMap_comp (SimplexCategory.δ (0 : Fin 3)) μk βk hcomp2 (B.normSec x),
      B.normSec_map_of_zero μk rfl x] at hmap
    have hd0 : B.total.map (SimplexCategory.δ (0 : Fin 3)).op (B.normSec (X.map μk.op x)) =
        B.act (op ⦋1⦌) (nerveAddGroup.edgeEquiv.symm (B.secCocycle (X.map μk.op x)))
          (B.normSec (X.map βk.op x)) := by
      have h : B.total.map (SimplexCategory.δ (0 : Fin 3)).op (B.normSec (X.map μk.op x)) =
          B.act (op ⦋1⦌) (nerveAddGroup.edgeEquiv.symm (B.secCocycle (X.map μk.op x)))
            (B.normSec (X.map (SimplexCategory.δ (0 : Fin 3)).op (X.map μk.op x))) :=
        B.normSec_δ_zero_two (X.map μk.op x)
      rwa [simplexMap_comp (SimplexCategory.δ (0 : Fin 3)) μk βk hcomp2 x] at h
    rw [hd0] at hmap
    have heq := congrArg nerveAddGroup.edgeEquiv (B.act_injective (op ⦋1⦌) _ hmap.symm)
    rw [AddEquiv.apply_symm_apply] at heq
    exact heq
  rw [hact']; congr 1
  apply nerveAddGroup.ext_eval; intro i j hij
  rw [nerveAddGroup.eval_eq_sub_zero θ, hθ0k j, hθ0k i, twistMap_eval]

private lemma coboundary_secCocycle (B : PrincipalBundle X A) : coboundary B.secCocycle = 0 := by
  funext τ; rw [coboundary_two_apply]
  have hcomp : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) =
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) :=
    SimplexCategory.δ_comp_δ (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl
  have hlhs : B.total.δ 0 (B.total.δ 0 (B.normSec τ)) =
      B.act (op ⦋1⦌) ((nerveAddGroup.{u} A).δ 0
          (twistMap B.secCocycle (SimplexCategory.δ (0 : Fin 4)) τ) +
        nerveAddGroup.edgeEquiv.symm (B.secCocycle (X.δ 0 τ))) (B.normSec (X.δ 0 (X.δ 0 τ))) := by
    have hm := B.normSec_map (SimplexCategory.δ (0 : Fin 4)) τ
    change B.total.δ 0 (B.normSec τ) =
      B.act (op ⦋2⦌) (twistMap B.secCocycle (SimplexCategory.δ (0 : Fin 4)) τ)
        (B.normSec (X.δ 0 τ)) at hm
    have hma := B.map_act (SimplexCategory.δ (0 : Fin 3)).op
      (twistMap B.secCocycle (SimplexCategory.δ (0 : Fin 4)) τ) (B.normSec (X.δ 0 τ))
    change B.total.δ 0 (B.act (op ⦋2⦌) _ _) =
      B.act (op ⦋1⦌) ((nerveAddGroup.{u} A).δ 0 _) (B.total.δ 0 (B.normSec (X.δ 0 τ))) at hma
    rw [hm, hma, B.normSec_δ_zero_two, ← B.add_act]
  have hrhs : B.total.δ 0 (B.total.δ 1 (B.normSec τ)) =
      B.act (op ⦋1⦌) (nerveAddGroup.edgeEquiv.symm (B.secCocycle (X.δ 1 τ)))
        (B.normSec (X.δ 0 (X.δ 1 τ))) := by
    have hm := B.normSec_map_of_zero (SimplexCategory.δ (1 : Fin 4)) rfl τ
    change B.total.δ 1 (B.normSec τ) = B.normSec (X.δ 1 τ) at hm
    rw [hm, B.normSec_δ_zero_two]
  have heqT : B.total.δ 0 (B.total.δ 0 (B.normSec τ)) =
      B.total.δ 0 (B.total.δ 1 (B.normSec τ)) :=
    (simplexMap_comp _ _ _ rfl (B.normSec τ)).trans
      ((congrArg (fun f ↦ B.total.map f.op (B.normSec τ)) hcomp).trans
        (simplexMap_comp _ _ _ rfl (B.normSec τ)).symm)
  have heqX : X.δ 0 (X.δ 0 τ) = X.δ 0 (X.δ 1 τ) :=
    (simplexMap_comp _ _ _ rfl τ).trans
      ((congrArg (fun f ↦ X.map f.op τ) hcomp).trans (simplexMap_comp _ _ _ rfl τ).symm)
  rw [hlhs, hrhs, heqX] at heqT
  have hcoef := congrArg nerveAddGroup.edgeEquiv (B.act_injective (op ⦋1⦌) _ heqT)
  simp only [map_add, AddEquiv.apply_symm_apply] at hcoef
  have htw : nerveAddGroup.edgeEquiv
      ((nerveAddGroup.{u} A).δ 0 (twistMap B.secCocycle (SimplexCategory.δ (0 : Fin 4)) τ)) =
      B.secCocycle (X.δ 2 τ) - B.secCocycle (X.δ 3 τ) := by
    change nerveAddGroup.eval (twistMap B.secCocycle (SimplexCategory.δ (0 : Fin 4)) τ) 1 2
      (by decide) = _
    rw [twistMap_eval,
      show SimplexCategory.mkOfLeComp (0 : Fin 4)
        ((SimplexCategory.δ (0 : Fin 4)).toOrderHom 0)
        ((SimplexCategory.δ (0 : Fin 4)).toOrderHom 2) (Fin.zero_le _)
        ((SimplexCategory.δ (0 : Fin 4)).toOrderHom.monotone (Fin.zero_le _)) =
        SimplexCategory.δ (2 : Fin 4) by ext k; fin_cases k <;> rfl,
      show SimplexCategory.mkOfLeComp (0 : Fin 4)
        ((SimplexCategory.δ (0 : Fin 4)).toOrderHom 0)
        ((SimplexCategory.δ (0 : Fin 4)).toOrderHom 1) (Fin.zero_le _)
        ((SimplexCategory.δ (0 : Fin 4)).toOrderHom.monotone (Fin.zero_le _)) =
        SimplexCategory.δ (3 : Fin 4) by ext k; fin_cases k <;> rfl]; rfl
  rw [htw] at hcoef
  have hcoef' : (B.secCocycle (X.δ 2 τ) - B.secCocycle (X.δ 3 τ)) + B.secCocycle (X.δ 0 τ) =
      B.secCocycle (X.δ 1 τ) := hcoef
  change _ - _ + _ - _ = 0; rw [← hcoef']; abel

private noncomputable def secIso (B : PrincipalBundle X A) :
    Iso (twistedProduct.toPrincipalBundle B.secCocycle B.isNormalizedCochain_secCocycle
      B.coboundary_secCocycle) B :=
  Hom.toIso
    { toHom :=
        { app := fun n ↦ ↾fun (p : (nerveAddGroup.{u} A).obj n × X.obj n) ↦
            B.act n p.1 (B.normSec (n := n.unop.len) p.2)
          naturality := fun ⟨n⟩ ⟨m⟩ φ ↦ by
            apply ConcreteCategory.hom_ext
            intro (p : (nerveAddGroup.{u} A).obj (op n) × X.obj (op n))
            change B.act (op m) (twistMap B.secCocycle φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1)
                (B.normSec (n := m.len) (X.map φ p.2)) =
              B.total.map φ (B.act (op n) p.1 (B.normSec (n := n.len) p.2))
            have hm := B.normSec_map (m := m.len) (n := n.len) φ.unop p.2
            change B.total.map φ (B.normSec (n := n.len) p.2) =
              B.act (op m) (twistMap B.secCocycle φ.unop p.2)
                (B.normSec (n := m.len) (X.map φ p.2)) at hm
            rw [B.map_act, hm, ← B.add_act, add_comm] }
      comm := by
        ext ⟨n⟩ (p : (nerveAddGroup.{u} A).obj (op n) × X.obj (op n))
        change B.proj.app (op n) (B.act (op n) p.1 (B.normSec (n := n.len) p.2)) = p.2
        rw [B.proj_act]; exact B.proj_normSec (n := n.len) p.2
      equivariant := fun ⟨n⟩ a p ↦ B.add_act (op n) a p.1 (B.normSec (n := n.len) p.2) }

/-- Every `PrincipalBundle X A` is isomorphic over `X` to `twistedProduct X A γ` for a normalized
`2`-cocycle `γ`. -/
theorem exists_iso_twistedProduct (B : PrincipalBundle X A) :
    ∃ (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ) (hγ_cocycle : coboundary γ = 0),
      Nonempty (Iso (twistedProduct.toPrincipalBundle γ hγ_norm hγ_cocycle) B) :=
  ⟨B.secCocycle, B.isNormalizedCochain_secCocycle, B.coboundary_secCocycle, ⟨B.secIso⟩⟩

/-- Bundle morphisms `twistedProduct X A γ₁ → twistedProduct X A γ₂` over `𝟙 X` are in bijection
with sections of `twistedProduct X A (γ₂ - γ₁)`. -/
def homTwistedProductEquivSection {γ₁ γ₂ : Cochain X A 2} (h₁_norm : IsNormalizedCochain γ₁)
    (h₁_cocycle : coboundary γ₁ = 0) (h₂_norm : IsNormalizedCochain γ₂)
    (h₂_cocycle : coboundary γ₂ = 0) :
    Hom (twistedProduct.toPrincipalBundle γ₁ h₁_norm h₁_cocycle)
        (twistedProduct.toPrincipalBundle γ₂ h₂_norm h₂_cocycle) (𝟙 X) ≃
      {s : X ⟶ twistedProduct X A (γ₂ - γ₁)
        (by
          rw [sub_eq_add_neg]
          exact isNormalizedCochain_add h₂_norm (isNormalizedCochain_neg h₁_norm))
        (by rw [map_sub, h₂_cocycle, h₁_cocycle, sub_zero]) //
        s ≫ twistedProduct.proj (γ₂ - γ₁) _ _ = 𝟙 X} where
  toFun F :=
    let z0 : ∀ n : SimplexCategoryᵒᵖ, X.obj n →
        (twistedProduct.toPrincipalBundle γ₁ h₁_norm h₁_cocycle).total.obj n :=
      fun _ x ↦ (0, x)
    ⟨{ app n := ↾fun x ↦ ((F.toHom.app n (z0 n x)).1, x)
       naturality n m φ := by
         apply ConcreteCategory.hom_ext; intro x; refine Prod.ext ?_ rfl
         have hnat := congrArg Prod.fst (NatTrans.naturality_apply F.toHom φ (z0 n x))
         have hsnd : (F.toHom.app n (z0 n x)).2 = x := by
           have hc := ConcreteCategory.congr_hom
             (NatTrans.congr_app (F.comm.trans (Category.comp_id _)) n) (z0 n x)
           simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
           exact hc
         change (F.toHom.app m (twistMap γ₁ φ.unop x + (nerveAddGroup.{u} A).map φ 0,
             X.map φ x)).1 =
           twistMap γ₂ φ.unop (F.toHom.app n (z0 n x)).2 +
             (nerveAddGroup.{u} A).map φ (F.toHom.app n (z0 n x)).1 at hnat
         rw [nerveAddGroup.map_zero, add_zero, hsnd] at hnat
         have heqv := congrArg Prod.fst
           (F.equivariant m (twistMap γ₁ φ.unop x) (z0 m (X.map φ x)))
         change (F.toHom.app m (twistMap γ₁ φ.unop x + 0, X.map φ x)).1 =
           twistMap γ₁ φ.unop x + (F.toHom.app m (z0 m (X.map φ x))).1 at heqv
         rw [add_zero] at heqv; rw [heqv] at hnat
         have htw : twistMap (γ₂ - γ₁) φ.unop x =
             twistMap γ₂ φ.unop x - twistMap γ₁ φ.unop x :=
           nerveAddGroup.ext_eval fun i j hij ↦ by
             rw [twistMap_eval, nerveAddGroup.eval_sub, twistMap_eval, twistMap_eval]
             change (γ₂ _ - γ₁ _) - (γ₂ _ - γ₁ _) = _; abel
         change (F.toHom.app m (z0 m (X.map φ x))).1 =
           twistMap (γ₂ - γ₁) φ.unop x + (nerveAddGroup.{u} A).map φ (F.toHom.app n (z0 n x)).1
         rw [htw]; apply eq_of_sub_eq_zero
         rw [show (F.toHom.app m (z0 m (X.map φ x))).1 -
             (twistMap γ₂ φ.unop x - twistMap γ₁ φ.unop x +
               (nerveAddGroup.{u} A).map φ (F.toHom.app n (z0 n x)).1) =
           (twistMap γ₁ φ.unop x + (F.toHom.app m (z0 m (X.map φ x))).1) -
             (twistMap γ₂ φ.unop x + (nerveAddGroup.{u} A).map φ (F.toHom.app n (z0 n x)).1)
           by abel, hnat, sub_self] },
     by ext n x; rfl⟩
  invFun s :=
    { toHom :=
        { app n := ↾fun (p : (nerveAddGroup.{u} A).obj n × X.obj n) ↦
            (p.1 + (s.1.app n p.2).1, p.2)
          naturality n m φ := by
            apply ConcreteCategory.hom_ext
            intro (p : (nerveAddGroup.{u} A).obj n × X.obj n); refine Prod.ext ?_ rfl
            have hs_nat := congrArg Prod.fst (NatTrans.naturality_apply s.1 φ p.2)
            have hs_snd : (s.1.app n p.2).2 = p.2 := by
              simpa [twistedProduct.proj_app] using
                ConcreteCategory.congr_hom (NatTrans.congr_app s.2 n) p.2
            change (s.1.app m (X.map φ p.2)).1 =
              twistMap (γ₂ - γ₁) φ.unop (s.1.app n p.2).2 +
                (nerveAddGroup.{u} A).map φ (s.1.app n p.2).1 at hs_nat
            rw [hs_snd] at hs_nat
            have htw : twistMap (γ₂ - γ₁) φ.unop p.2 =
                twistMap γ₂ φ.unop p.2 - twistMap γ₁ φ.unop p.2 :=
              nerveAddGroup.ext_eval fun i j hij ↦ by
                rw [twistMap_eval, nerveAddGroup.eval_sub, twistMap_eval, twistMap_eval]
                change (γ₂ _ - γ₁ _) - (γ₂ _ - γ₁ _) = _; abel
            change twistMap γ₁ φ.unop p.2 + (nerveAddGroup.{u} A).map φ p.1 +
                (s.1.app m (X.map φ p.2)).1 =
              twistMap γ₂ φ.unop p.2 + (nerveAddGroup.{u} A).map φ (p.1 + (s.1.app n p.2).1)
            rw [hs_nat, htw, nerveAddGroup.map_add]; abel }
      comm := by
        ext n (p : (nerveAddGroup.{u} A).obj n × X.obj n)
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (Category.comp_id
            (twistedProduct.toPrincipalBundle γ₁ h₁_norm h₁_cocycle).proj) n) p).symm
      equivariant n a (p : (nerveAddGroup.{u} A).obj n × X.obj n) :=
        Prod.ext (add_assoc a p.1 _) rfl }
  left_inv F := by
    ext n (p : (nerveAddGroup.{u} A).obj n × X.obj n)
    let p0 : (twistedProduct.toPrincipalBundle γ₁ h₁_norm h₁_cocycle).total.obj n := (0, p.2)
    have heqv := F.equivariant n p.1 p0
    rw [show (twistedProduct.toPrincipalBundle γ₁ h₁_norm h₁_cocycle).act n p.1 p0 = p from
      Prod.ext (add_zero p.1) rfl] at heqv
    have hsnd : (F.toHom.app n p0).2 = p.2 := by
      have hc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (F.comm.trans (Category.comp_id _)) n) p0
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
      exact hc
    change (p.1 + (F.toHom.app n p0).1, p.2) = F.toHom.app n p
    rw [heqv]; exact Prod.ext rfl hsnd.symm
  right_inv s := by
    apply Subtype.ext; ext n x
    have hs_snd : (s.1.app n x).2 = x := by
      simpa [twistedProduct.proj_app] using ConcreteCategory.congr_hom (NatTrans.congr_app s.2 n) x
    exact Prod.ext (zero_add _) hs_snd.symm

/-- Two twisted products `twistedProduct X A γ₁` and `twistedProduct X A γ₂` are isomorphic as
principal `NA`-bundles over `X` iff `[γ₁] = [γ₂]` in `NormalizedCohomology X A 2`. -/
theorem twistedProduct_iso_iff {γ₁ γ₂ : Cochain X A 2} (h₁_norm : IsNormalizedCochain γ₁)
    (h₁_cocycle : coboundary γ₁ = 0) (h₂_norm : IsNormalizedCochain γ₂)
    (h₂_cocycle : coboundary γ₂ = 0) :
    Nonempty (Iso (twistedProduct.toPrincipalBundle γ₁ h₁_norm h₁_cocycle)
      (twistedProduct.toPrincipalBundle γ₂ h₂_norm h₂_cocycle)) ↔
      normalizedCohomologyMk (X := X) (A := A)
          ⟨⟨γ₁, h₁_norm⟩, (mem_normalizedCocycleSubgroup_iff).mpr h₁_cocycle⟩ =
        normalizedCohomologyMk (X := X) (A := A)
          ⟨⟨γ₂, h₂_norm⟩, (mem_normalizedCocycleSubgroup_iff).mpr h₂_cocycle⟩ := by
  have hnonempty : Nonempty (Iso (twistedProduct.toPrincipalBundle γ₁ h₁_norm h₁_cocycle)
        (twistedProduct.toPrincipalBundle γ₂ h₂_norm h₂_cocycle)) ↔
      Nonempty (Hom (twistedProduct.toPrincipalBundle γ₁ h₁_norm h₁_cocycle)
        (twistedProduct.toPrincipalBundle γ₂ h₂_norm h₂_cocycle) (𝟙 X)) :=
    ⟨fun ⟨e⟩ ↦ ⟨e.hom⟩, fun ⟨F⟩ ↦ ⟨F.toIso⟩⟩
  rw [hnonempty,
    (homTwistedProductEquivSection h₁_norm h₁_cocycle h₂_norm h₂_cocycle).nonempty_congr,
    nonempty_subtype, twistedProduct.exists_section_iff]
  let c₁ : normalizedCocycleSubgroup X A 2 :=
    ⟨⟨γ₁, h₁_norm⟩, (mem_normalizedCocycleSubgroup_iff).mpr h₁_cocycle⟩
  let c₂ : normalizedCocycleSubgroup X A 2 :=
    ⟨⟨γ₂, h₂_norm⟩, (mem_normalizedCocycleSubgroup_iff).mpr h₂_cocycle⟩
  rw [show (⟨⟨γ₂ - γ₁, _⟩, _⟩ : normalizedCocycleSubgroup X A 2) = c₂ - c₁ from
    Subtype.ext (Subtype.ext rfl), map_sub, sub_eq_zero, eq_comm]

/-- Unnormalized `H²` version of `twistedProduct_iso_iff`. -/
theorem twistedProduct_iso_iff_cohomology {γ₁ γ₂ : Cochain X A 2}
    (h₁_norm : IsNormalizedCochain γ₁) (h₁_cocycle : coboundary γ₁ = 0)
    (h₂_norm : IsNormalizedCochain γ₂) (h₂_cocycle : coboundary γ₂ = 0) :
    Nonempty (Iso (twistedProduct.toPrincipalBundle γ₁ h₁_norm h₁_cocycle)
      (twistedProduct.toPrincipalBundle γ₂ h₂_norm h₂_cocycle)) ↔
      cohomologyMk (X := X) (A := A) ⟨γ₁, h₁_cocycle⟩ =
        cohomologyMk (X := X) (A := A) ⟨γ₂, h₂_cocycle⟩ := by
  rw [twistedProduct_iso_iff]
  exact (normalizedCohomologyEquivTwo X A).injective.eq_iff.symm

/-- Every `PrincipalBundle X A` projection `B.proj` is a Kan fibration. -/
theorem fibration_proj (B : PrincipalBundle X A) : HomotopicalAlgebra.Fibration B.proj := by
  obtain ⟨γ, hn, hc, ⟨e⟩⟩ := B.exists_iso_twistedProduct
  have hfib := twistedProduct.fibration_proj γ hn hc
  let isoTotal : twistedProduct X A γ hn hc ≅ B.total :=
    { hom := e.hom.toHom, inv := e.inv.toHom,
      hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }
  have : IsIso isoTotal.inv := isoTotal.isIso_inv
  have hcomm : isoTotal.inv ≫ twistedProduct.proj γ hn hc = B.proj :=
    e.inv.comm.trans (Category.comp_id B.proj)
  rw [← hcomm, HomotopicalAlgebra.fibration_iff]
  rw [HomotopicalAlgebra.fibration_iff] at hfib
  exact MorphismProperty.comp_mem _ isoTotal.inv (twistedProduct.proj γ hn hc)
    (MorphismProperty.of_isIso _ isoTotal.inv) hfib

end

/-- Isomorphism setoid on `PrincipalBundle X A`. -/
def isoSetoid (X : SSet.{u}) (A : Type u) [AddCommGroup A] : Setoid (PrincipalBundle X A) where
  r B₁ B₂ := Nonempty (Iso B₁ B₂)
  iseqv := ⟨fun B ↦ ⟨Iso.refl B⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- The type of isomorphism classes of principal `NA`-bundles over `X`. -/
def IsoClass (X : SSet.{u}) (A : Type u) [AddCommGroup A] : Type (u + 1) :=
  Quotient (isoSetoid X A)

section

variable {X Y : SSet.{u}} {A : Type u} [AddCommGroup A]

/-- Classifying cohomology class `B.classifyingClass : NormalizedCohomology X A 2` of a principal
`NA`-bundle `B`. -/
noncomputable def classifyingClass (B : PrincipalBundle X A) : NormalizedCohomology X A 2 :=
  let h := B.exists_iso_twistedProduct
  normalizedCohomologyMk ⟨⟨h.choose, h.choose_spec.choose⟩,
    (mem_normalizedCocycleSubgroup_iff).mpr h.choose_spec.choose_spec.choose⟩

@[simp]
lemma classifyingClass_twistedProduct (γ : Cochain X A 2) (hγ_norm : IsNormalizedCochain γ)
    (hγ_cocycle : coboundary γ = 0) :
    (twistedProduct.toPrincipalBundle γ hγ_norm hγ_cocycle).classifyingClass =
      normalizedCohomologyMk ⟨⟨γ, hγ_norm⟩,
        (mem_normalizedCocycleSubgroup_iff).mpr hγ_cocycle⟩ := by
  let B := twistedProduct.toPrincipalBundle γ hγ_norm hγ_cocycle
  let h := B.exists_iso_twistedProduct
  exact (twistedProduct_iso_iff h.choose_spec.choose h.choose_spec.choose_spec.choose
    hγ_norm hγ_cocycle).mp h.choose_spec.choose_spec.choose_spec

/-- Two principal `NA`-bundles over `X` are isomorphic iff their classifying classes in
`NormalizedCohomology X A 2` agree. -/
theorem iso_iff_classifyingClass_eq (B₁ B₂ : PrincipalBundle X A) :
    Nonempty (Iso B₁ B₂) ↔ B₁.classifyingClass = B₂.classifyingClass := by
  let h₁ := B₁.exists_iso_twistedProduct
  let h₂ := B₂.exists_iso_twistedProduct
  obtain ⟨e₁⟩ := h₁.choose_spec.choose_spec.choose_spec
  obtain ⟨e₂⟩ := h₂.choose_spec.choose_spec.choose_spec
  have htw : Nonempty (Iso B₁ B₂) ↔
      Nonempty (Iso (twistedProduct.toPrincipalBundle h₁.choose h₁.choose_spec.choose
          h₁.choose_spec.choose_spec.choose)
        (twistedProduct.toPrincipalBundle h₂.choose h₂.choose_spec.choose
          h₂.choose_spec.choose_spec.choose)) :=
    ⟨fun ⟨e⟩ ↦ ⟨(e₁.trans e).trans e₂.symm⟩, fun ⟨e⟩ ↦ ⟨(e₁.symm.trans e).trans e₂⟩⟩
  rw [htw, twistedProduct_iso_iff]
  rfl

/-- Pullback naturality of `classifyingClass`. -/
theorem classifyingClass_pullback (B : PrincipalBundle Y A) (f : X ⟶ Y) :
    (B.pullback f).classifyingClass = normalizedCohomologyPullback f 2 B.classifyingClass := by
  let h := B.exists_iso_twistedProduct
  let γ := h.choose
  have hn : IsNormalizedCochain γ := h.choose_spec.choose
  have hc : coboundary γ = 0 := h.choose_spec.choose_spec.choose
  obtain ⟨e⟩ := h.choose_spec.choose_spec.choose_spec
  let T := twistedProduct.toPrincipalBundle γ hn hc
  have hpb : Iso (T.pullback f) (B.pullback f) :=
    Hom.toIso ((homPullbackEquiv (T.pullback f) B f)
      { ((T.pullbackHom f).comp e.hom) with
        comm := by rw [((T.pullbackHom f).comp e.hom).comm, Category.comp_id] })
  have htw : Iso (twistedProduct.toPrincipalBundle (cochainPullback f 2 γ)
      (isNormalizedCochain_cochainPullback f hn)
      (by rw [← cochainPullback_coboundary, hc, map_zero]))
      (B.pullback f) :=
    (pullbackTwistedProductIso f γ hn hc).trans hpb
  have heq := (iso_iff_classifyingClass_eq _ (B.pullback f)).mp ⟨htw⟩
  rw [← heq, classifyingClass_twistedProduct]
  rfl

end

/-- Classification Theorem: isomorphism classes of principal `NA`-bundles over `X` are in canonical
bijection with `NormalizedCohomology X A 2`. -/
noncomputable def classificationEquiv (X : SSet.{u}) (A : Type u) [AddCommGroup A] :
    IsoClass X A ≃ NormalizedCohomology X A 2 :=
  Equiv.ofBijective
    (Quotient.lift (fun B : PrincipalBundle X A ↦ B.classifyingClass)
      (fun B₁ B₂ h ↦ (iso_iff_classifyingClass_eq B₁ B₂).mp h))
    ⟨Quotient.ind₂ fun B₁ B₂ h ↦ Quotient.sound ((iso_iff_classifyingClass_eq B₁ B₂).mpr h),
     fun c ↦ by
       obtain ⟨γ, rfl⟩ := normalizedCohomologyMk_surjective 2 c
       let B₀ := twistedProduct.toPrincipalBundle γ.1.1 γ.1.2
         ((mem_normalizedCocycleSubgroup_iff).mp γ.2)
       exact ⟨Quotient.mk (isoSetoid X A) B₀, classifyingClass_twistedProduct γ.1.1 γ.1.2 _⟩⟩

@[simp]
lemma classificationEquiv_mk {X : SSet.{u}} {A : Type u} [AddCommGroup A]
    (B : PrincipalBundle X A) :
    classificationEquiv X A (Quotient.mk (isoSetoid X A) B) = B.classifyingClass := rfl

/-- Classification Theorem (unnormalized `Cohomology X A 2` form). -/
noncomputable def classificationCohomologyEquiv (X : SSet.{u}) (A : Type u) [AddCommGroup A] :
    IsoClass X A ≃ Cohomology X A 2 :=
  (classificationEquiv X A).trans (normalizedCohomologyEquivTwo X A).toEquiv

@[simp]
lemma classificationCohomologyEquiv_mk {X : SSet.{u}} {A : Type u} [AddCommGroup A]
    (B : PrincipalBundle X A) :
    classificationCohomologyEquiv X A (Quotient.mk (isoSetoid X A) B) =
      normalizedCohomologyEquivTwo X A B.classifyingClass := rfl

end PrincipalBundle
end Classification

section Witnesses

/-- Non-vacuity witness: `IsoClass (nerveAddGroup (ZMod 2)) (ZMod 2)` is nontrivial (trivial
bundle vs twisted bundle with total-space `π₁ ≅ ℤ/4ℤ`). -/
instance instNontrivialPrincipalBundleIsoClassZModTwo :
    Nontrivial (PrincipalBundle.IsoClass (nerveAddGroup.{0} (ZMod 2)) (ZMod 2)) := by
  let B₀ := twistedProduct.toPrincipalBundle
    (0 : Cochain (nerveAddGroup.{0} (ZMod 2)) (ZMod 2) 2) isNormalizedCochain_zero (map_zero _)
  let B₁ := twistedProduct.toPrincipalBundle zmodTwoNontrivialCocycle
    isNormalizedCochain_zmodTwoNontrivialCocycle coboundary_zmodTwoNontrivialCocycle
  refine ⟨⟨Quotient.mk _ B₀, Quotient.mk _ B₁, fun h ↦ ?_⟩⟩
  have hiso : Nonempty (PrincipalBundle.Iso B₀ B₁) := Quotient.exact h
  rw [PrincipalBundle.twistedProduct_iso_iff] at hiso
  have hmk0 : normalizedCohomologyMk (X := nerveAddGroup.{0} (ZMod 2)) (A := ZMod 2) (n := 2)
      ⟨⟨0, isNormalizedCochain_zero⟩,
        (mem_normalizedCocycleSubgroup_iff).mpr (map_zero _)⟩ = 0 :=
    map_zero (normalizedCohomologyMk (X := nerveAddGroup.{0} (ZMod 2)) (A := ZMod 2) (n := 2))
  have hz0 : normalizedCohomologyMk (X := nerveAddGroup.{0} (ZMod 2)) (A := ZMod 2) (n := 2)
      ⟨⟨zmodTwoNontrivialCocycle, isNormalizedCochain_zmodTwoNontrivialCocycle⟩,
        (mem_normalizedCocycleSubgroup_iff).mpr coboundary_zmodTwoNontrivialCocycle⟩ = 0 :=
    hiso.symm.trans hmk0
  obtain ⟨s, hs⟩ := (twistedProduct.exists_section_iff zmodTwoNontrivialCocycle
    isNormalizedCochain_zmodTwoNontrivialCocycle coboundary_zmodTwoNontrivialCocycle).mpr hz0
  obtain ⟨α, hα⟩ := twistedProduct.sectionEquiv _ _ _ ⟨s, hs⟩
  have h11 := congrFun hα (nerveAddGroup.mk₂ (1 : ZMod 2) 1)
  rw [coboundary_one_apply, nerveAddGroup.δ₀_mk₂, nerveAddGroup.δ₁_mk₂, nerveAddGroup.δ₂_mk₂,
    show (1 : ZMod 2) + 1 = 0 by decide, ← nerveAddGroup.σ_zero_zero,
    (isNormalizedCochain_one_iff α.1).mp α.2 0] at h11
  have hlhs : α.1 (nerveAddGroup.edgeEquiv.symm 1) - 0 +
      α.1 (nerveAddGroup.edgeEquiv.symm 1) = 0 :=
    (by decide : ∀ a : ZMod 2, a - 0 + a = 0) _
  rw [hlhs] at h11
  exact zero_ne_one (h11.trans (by decide :
    zmodTwoNontrivialCocycle (nerveAddGroup.mk₂ (1 : ZMod 2) 1) = 1))

end Witnesses

end SSet
