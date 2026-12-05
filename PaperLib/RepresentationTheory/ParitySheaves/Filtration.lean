module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Cellular Filtrations and Noetherian Hom-Module Finiteness

This module develops finite standard and costandard cellular filtrations in arbitrary categories by
open-closed excision dévissage over finite sets of strata and single-stratum canonical truncation
towers, upgrades additive linear adjunctions to `Λ`-linear equivalences on morphism modules, and
establishes finite generation of morphism and endomorphism modules over Noetherian commutative
rings along double filtrations.

## Main declarations

- `CategoryTheory.IsFilteredBy`, `CategoryTheory.isFilteredBy_of_truncationTower`,
  `CategoryTheory.isFilteredBy_of_finite_support_excision`,
  `CategoryTheory.isFilteredBy_standard_of_finite_support`,
  `CategoryTheory.isFilteredBy_costandard_of_finite_support`
- `CategoryTheory.right_adjoint_linear`, `CategoryTheory.adjHomLinearEquiv`,
  `CategoryTheory.homShriekPushStarPushDiagLinearEquiv`,
  `CategoryTheory.hom_shriekPush_starPush_finite_of_adjunction`
- `CategoryTheory.hom_finite_of_isFilteredBy_right`, `CategoryTheory.hom_finite_of_isFilteredBy`,
  `CategoryTheory.end_finite_of_isFilteredBy`,
  `CategoryTheory.hom_finite_of_adjunction_and_isFilteredBy`,
  `CategoryTheory.end_module_finite_of_filtration`
-/

public section

namespace CategoryTheory

section CellularFiltrations

section Ambient

variable {C : Type*} [Category* C]

/-- Inductive predicate asserting that `K : C` admits a finite filtration by objects satisfying `P`
with respect to an extension relation `IsExt A B C'`. -/
inductive IsFilteredBy (IsExt : C → C → C → Prop) (P : C → Prop) : C → Prop
  /-- Every zero object is trivially filtered by `P`. -/
  | zero {Z : C} : Limits.IsZero Z → IsFilteredBy IsExt P Z
  /-- Any generator object satisfying `P` is filtered by `P`. -/
  | base {A : C} : P A → IsFilteredBy IsExt P A
  /-- Categorical isomorphism preserves `IsFilteredBy`. -/
  | iso {A B : C} : (A ≅ B) → IsFilteredBy IsExt P A → IsFilteredBy IsExt P B
  /-- Extension closure along `IsExt A B C'`. -/
  | ext {A B C' : C} :
      IsExt A B C' → IsFilteredBy IsExt P A → IsFilteredBy IsExt P C' → IsFilteredBy IsExt P B

/-- Monotonicity of `IsFilteredBy` in the generator predicate `P`. -/
lemma IsFilteredBy.mono {IsExt : C → C → C → Prop} {P Q : C → Prop}
    (hPQ : ∀ A : C, P A → Q A) {K : C} (hK : IsFilteredBy IsExt P K) :
    IsFilteredBy IsExt Q K := by
  induction hK with
  | zero hZ => exact .zero hZ
  | base hA => exact .base (hPQ _ hA)
  | iso e _ ih => exact .iso e ih
  | ext hExt _ _ ihA ihC => exact .ext hExt ihA ihC

/-- Transitivity of `IsFilteredBy` when every `Q`-generator is filtered by `P`. -/
lemma IsFilteredBy.trans {IsExt : C → C → C → Prop} {P Q : C → Prop}
    (hQP : ∀ A : C, Q A → IsFilteredBy IsExt P A) {K : C} (hK : IsFilteredBy IsExt Q K) :
    IsFilteredBy IsExt P K := by
  induction hK with
  | zero hZ => exact .zero hZ
  | base hA => exact hQP _ hA
  | iso e _ ih => exact .iso e ih
  | ext hExt _ _ ihA ihC => exact .ext hExt ihA ihC

/-- Single-stratum canonical truncation induction along a finite tower `0 = τ 0, ..., τ m ≅ W`. -/
lemma isFilteredBy_of_truncationTower {IsExt : C → C → C → Prop} {P : C → Prop}
    (m : ℕ) (τ G : ℕ → C) (hτ0 : Limits.IsZero (τ 0)) (hG : ∀ k < m, P (G k))
    (hStep : ∀ k < m, IsExt (τ k) (τ (k + 1)) (G k) ∨ IsExt (G k) (τ (k + 1)) (τ k))
    {W : C} (eW : τ m ≅ W) : IsFilteredBy IsExt P W := by
  have hStage : ∀ k ≤ m, IsFilteredBy IsExt P (τ k) := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ .zero hτ0
    | succ k ih =>
      intro hk; exact (hStep k hk).elim
        (fun hL ↦ .ext hL (ih (Nat.le_of_lt hk)) (.base (hG k hk)))
        (fun hR ↦ .ext hR (.base (hG k hk)) (ih (Nat.le_of_lt hk)))
  exact .iso eW (hStage m le_rfl)

end Ambient

section FiniteSupport

variable {X C : Type*} [Category* C] {IsExt : C → C → C → Prop}

/-- Finite-support open-closed excision dévissage over a finite set of strata `S : Finset X`. -/
lemma isFilteredBy_of_finite_support_excision {P : C → Prop} (SuppOn : Finset X → C → Prop)
    (hEmpty : ∀ K : C, SuppOn ∅ K → Limits.IsZero K)
    (hExcision : ∀ (S : Finset X) (μ : X) (hμ : μ ∉ S) (K : C), SuppOn (S.cons μ hμ) K →
      ∃ (M K' : C), IsFilteredBy IsExt P M ∧ SuppOn S K' ∧ (IsExt M K K' ∨ IsExt K' K M))
    (S : Finset X) {K : C} (hK : SuppOn S K) : IsFilteredBy IsExt P K := by
  classical
  induction S using Finset.induction_on generalizing K with
  | empty => exact .zero (hEmpty K hK)
  | insert μ S hμ ih =>
    rw [← Finset.cons_eq_insert μ S hμ] at hK
    rcases hExcision S μ hμ K hK with ⟨M, K', hM, hK', hL | hR⟩
    · exact .ext hL hM (ih hK')
    · exact .ext hR (ih hK') hM

/-- Standard filtration dévissage combining finite-support excision with single-stratum truncation
towers in `IsStdObj`. -/
lemma isFilteredBy_standard_of_finite_support {IsStdObj : C → Prop} (SuppOn : Finset X → C → Prop)
    (hEmpty : ∀ K : C, SuppOn ∅ K → Limits.IsZero K)
    (hStdTower : ∀ (S : Finset X) (μ : X) (hμ : μ ∉ S) (K : C), SuppOn (S.cons μ hμ) K →
      ∃ (M K' : C) (m : ℕ) (τ G : ℕ → C),
        Limits.IsZero (τ 0) ∧ (∀ k < m, IsStdObj (G k)) ∧
        (∀ k < m, IsExt (τ k) (τ (k + 1)) (G k) ∨ IsExt (G k) (τ (k + 1)) (τ k)) ∧
        Nonempty (τ m ≅ M) ∧ SuppOn S K' ∧ (IsExt M K K' ∨ IsExt K' K M))
    (S : Finset X) {K : C} (hK : SuppOn S K) : IsFilteredBy IsExt IsStdObj K := by
  refine isFilteredBy_of_finite_support_excision SuppOn hEmpty (fun S' μ hμ K₀ hK₀ ↦ ?_) S hK
  rcases hStdTower S' μ hμ K₀ hK₀ with ⟨M, K', m, τ, G, hτ0, hG, hStep, ⟨eM⟩, hK', hExt⟩
  exact ⟨M, K', isFilteredBy_of_truncationTower m τ G hτ0 hG hStep eM, hK', hExt⟩

/-- Costandard filtration dévissage combining finite-support excision with single-stratum
truncation towers in `IsCostdObj`. -/
lemma isFilteredBy_costandard_of_finite_support {IsCostdObj : C → Prop}
    (SuppOn : Finset X → C → Prop) (hEmpty : ∀ K : C, SuppOn ∅ K → Limits.IsZero K)
    (hCostdTower : ∀ (S : Finset X) (μ : X) (hμ : μ ∉ S) (K : C), SuppOn (S.cons μ hμ) K →
      ∃ (M K' : C) (m : ℕ) (τ G : ℕ → C),
        Limits.IsZero (τ 0) ∧ (∀ k < m, IsCostdObj (G k)) ∧
        (∀ k < m, IsExt (τ k) (τ (k + 1)) (G k) ∨ IsExt (G k) (τ (k + 1)) (τ k)) ∧
        Nonempty (τ m ≅ M) ∧ SuppOn S K' ∧ (IsExt M K K' ∨ IsExt K' K M))
    (S : Finset X) {K : C} (hK : SuppOn S K) : IsFilteredBy IsExt IsCostdObj K :=
  isFilteredBy_standard_of_finite_support SuppOn hEmpty hCostdTower S hK

end FiniteSupport

/-- `Discrete.mk 2` is filtered by `{A | A.as = 1}` under `B.as = A.as + C'.as` on `Discrete ℤ`. -/
lemma isFilteredBy_discrete_two :
    IsFilteredBy (fun A B C' : Discrete ℤ ↦ B.as = A.as + C'.as)
      (fun A : Discrete ℤ ↦ A.as = 1) (Discrete.mk 2) :=
  .ext (A := Discrete.mk 1) (C' := Discrete.mk 1) rfl (.base rfl) (.base rfl)

/-- `Discrete.mk 1` is not filtered by `{A | Even A.as}` under `B.as = A.as + C'.as`. -/
lemma not_isFilteredBy_discrete_one :
    ¬ IsFilteredBy (fun A B C' : Discrete ℤ ↦ B.as = A.as + C'.as)
        (fun A : Discrete ℤ ↦ Even A.as) (Discrete.mk 1) := by
  have hAll : ∀ X : Discrete ℤ,
      IsFilteredBy (fun A B C' : Discrete ℤ ↦ B.as = A.as + C'.as)
        (fun A : Discrete ℤ ↦ Even A.as) X → Even X.as := fun X h ↦ by
    induction h with
    | @zero Z hZ => rw [Discrete.eq_of_hom (hZ.1 (Discrete.mk 0)).some.default]; exact Even.zero
    | base hA => exact hA
    | iso e _ ih => rwa [← Discrete.eq_of_hom e.hom]
    | ext hExt _ _ ihA ihC => rw [hExt]; exact ihA.add ihC
  intro h1; rcases hAll (Discrete.mk 1) h1 with ⟨k, hk⟩; dsimp at hk; omega

end CellularFiltrations

/-- Off-diagonal vanishing of `Hom((shriekPush μ).obj L, (starPush μ').obj M)` from adjunction and
zero pullback. -/
lemma hom_shriekPush_starPush_subsingleton_of_ne {X C D : Type*} [Category* C] [Category* D]
    (shriekPush : X → (D ⥤ C)) (starPull : X → (C ⥤ D)) (starPush : X → (D ⥤ C))
    {μ μ' : X} (adj : starPull μ' ⊣ starPush μ') {L M : D}
    (hZero : Limits.IsZero ((starPull μ').obj ((shriekPush μ).obj L))) :
    Subsingleton ((shriekPush μ).obj L ⟶ (starPush μ').obj M) :=
  have : Subsingleton ((starPull μ').obj ((shriekPush μ).obj L) ⟶ M) :=
    ⟨fun f g ↦ hZero.eq_of_src f g⟩
  (adj.homEquiv ((shriekPush μ).obj L) M).symm.injective.subsingleton

section LinearAdjunction

variable {Λ C D : Type*} [Semiring Λ] [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [Linear Λ C] [Linear Λ D]

/-- The right adjoint of a `Λ`-linear additive functor is automatically `Λ`-linear. -/
lemma right_adjoint_linear {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive] [F.Linear Λ] :
    G.Linear Λ where
  map_smul {_ _} f r := by
    have := adj.right_adjoint_additive
    apply (adj.homEquiv _ _).symm.injective; simp [Adjunction.homEquiv_counit]

/-- Upgrade of `Adjunction.homEquiv` to a `Λ`-linear equivalence `(F.obj X ⟶ Y) ≃ₗ[Λ] (X ⟶ G.obj Y)`
for an additive `Λ`-linear left adjoint `F ⊣ G`. -/
def adjHomLinearEquiv {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive] [F.Linear Λ]
    (X : C) (Y : D) : (F.obj X ⟶ Y) ≃ₗ[Λ] (X ⟶ G.obj Y) :=
  have := adj.right_adjoint_additive
  have := right_adjoint_linear (Λ := Λ) adj
  { adj.homEquiv X Y with
    map_add' := adj.homAddEquiv_add X Y
    map_smul' := fun _ _ ↦ by simp [Adjunction.homEquiv_unit] }

lemma adjHomLinearEquiv_def {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive] [F.Linear Λ]
    (X : C) (Y : D) :
    (adjHomLinearEquiv (Λ := Λ) adj X Y : (F.obj X ⟶ Y) → (X ⟶ G.obj Y)) =
      adj.homEquiv X Y := (rfl)

@[simp] lemma adjHomLinearEquiv_apply {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Additive] [F.Linear Λ] (X : C) (Y : D) (f : F.obj X ⟶ Y) :
    adjHomLinearEquiv (Λ := Λ) adj X Y f = adj.homEquiv X Y f := (rfl)

@[simp] lemma adjHomLinearEquiv_symm_apply {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Additive] [F.Linear Λ] (X : C) (Y : D) (g : X ⟶ G.obj Y) :
    (adjHomLinearEquiv (Λ := Λ) adj X Y).symm g = (adj.homEquiv X Y).symm g := (rfl)

end LinearAdjunction

section IsoHomLinearEquiv

variable {Λ C : Type*} [Semiring Λ] [Category* C] [Preadditive C] [Linear Λ C]

/-- Precomposition with `e.inv` for `e : A ≅ A'` as a `Λ`-linear equivalence on Hom modules. -/
def isoPrecompLinearEquiv {A A' : C} (e : A ≅ A') (B : C) : (A ⟶ B) ≃ₗ[Λ] (A' ⟶ B) where
  toFun f := e.inv ≫ f
  invFun g := e.hom ≫ g
  map_add' f g := Preadditive.comp_add _ _ _ e.inv f g
  map_smul' _ _ := by simp
  left_inv _ := by simp [← Category.assoc]
  right_inv _ := by simp [← Category.assoc]

lemma isoPrecompLinearEquiv_def {A A' : C} (e : A ≅ A') (B : C) :
    (isoPrecompLinearEquiv (Λ := Λ) e B : (A ⟶ B) → (A' ⟶ B)) = fun f ↦ e.inv ≫ f := (rfl)

@[simp] lemma isoPrecompLinearEquiv_apply {A A' : C} (e : A ≅ A') (B : C) (f : A ⟶ B) :
    isoPrecompLinearEquiv (Λ := Λ) e B f = e.inv ≫ f := (rfl)

@[simp] lemma isoPrecompLinearEquiv_symm_apply {A A' : C} (e : A ≅ A') (B : C) (g : A' ⟶ B) :
    (isoPrecompLinearEquiv (Λ := Λ) e B).symm g = e.hom ≫ g := (rfl)

/-- Postcomposition with `e.hom` for `e : B ≅ B'` as a `Λ`-linear equivalence on Hom modules. -/
def isoPostcompLinearEquiv (A : C) {B B' : C} (e : B ≅ B') : (A ⟶ B) ≃ₗ[Λ] (A ⟶ B') where
  toFun f := f ≫ e.hom
  invFun g := g ≫ e.inv
  map_add' f g := Preadditive.add_comp _ _ _ f g e.hom
  map_smul' _ _ := by simp
  left_inv _ := by simp
  right_inv _ := by simp

lemma isoPostcompLinearEquiv_def (A : C) {B B' : C} (e : B ≅ B') :
    (isoPostcompLinearEquiv (Λ := Λ) A e : (A ⟶ B) → (A ⟶ B')) = fun f ↦ f ≫ e.hom := (rfl)

@[simp] lemma isoPostcompLinearEquiv_apply (A : C) {B B' : C} (e : B ≅ B') (f : A ⟶ B) :
    isoPostcompLinearEquiv (Λ := Λ) A e f = f ≫ e.hom := (rfl)

@[simp] lemma isoPostcompLinearEquiv_symm_apply (A : C) {B B' : C} (e : B ≅ B') (g : A ⟶ B') :
    (isoPostcompLinearEquiv (Λ := Λ) A e).symm g = g ≫ e.inv := (rfl)

end IsoHomLinearEquiv

section DiagEquiv

variable {Λ X C D : Type*} [Semiring Λ]
  [Category* C] [Preadditive C] [Linear Λ C] [Category* D] [Preadditive D] [Linear Λ D]
  (shriekPush : X → (D ⥤ C)) (starPull : X → (C ⥤ D)) (starPush : X → (D ⥤ C)) (μ : X)
  [(starPull μ).Additive] [(starPull μ).Linear Λ] (adj : starPull μ ⊣ starPush μ) {L M : D}
  (diagIso : (starPull μ).obj ((shriekPush μ).obj L) ≅ L)

/-- Diagonal stratum `Λ`-linear Hom equivalence induced by `starPull μ ⊣ starPush μ` and
`(starPull μ).obj ((shriekPush μ).obj L) ≅ L`. -/
def homShriekPushStarPushDiagLinearEquiv :
    ((shriekPush μ).obj L ⟶ (starPush μ).obj M) ≃ₗ[Λ] (L ⟶ M) :=
  (adjHomLinearEquiv (Λ := Λ) adj ((shriekPush μ).obj L) M).symm.trans
    (isoPrecompLinearEquiv diagIso M)

lemma homShriekPushStarPushDiagLinearEquiv_def :
    homShriekPushStarPushDiagLinearEquiv (Λ := Λ) shriekPush starPull starPush μ adj diagIso =
      (adjHomLinearEquiv (Λ := Λ) adj ((shriekPush μ).obj L) M).symm.trans
        (isoPrecompLinearEquiv diagIso M) := (rfl)

@[simp] lemma homShriekPushStarPushDiagLinearEquiv_apply
    (f : (shriekPush μ).obj L ⟶ (starPush μ).obj M) :
    homShriekPushStarPushDiagLinearEquiv (Λ := Λ) shriekPush starPull starPush μ adj diagIso f =
      diagIso.inv ≫ (adj.homEquiv ((shriekPush μ).obj L) M).symm f := (rfl)

@[simp] lemma homShriekPushStarPushDiagLinearEquiv_symm_apply (g : L ⟶ M) :
    (homShriekPushStarPushDiagLinearEquiv (Λ := Λ)
      shriekPush starPull starPush μ adj diagIso).symm g =
      adj.homEquiv ((shriekPush μ).obj L) M (diagIso.hom ≫ g) := (rfl)

end DiagEquiv

/-- Finite generation of `Hom((shriekPush μ).obj L, (starPush μ').obj M)` from `starPull μ' ⊣
starPush μ'`, off-diagonal pullback vanishing, diagonal isomorphism, and finite `L ⟶ M`. -/
lemma hom_shriekPush_starPush_finite_of_adjunction {Λ X C D : Type*} [CommRing Λ]
    [Category* C] [Preadditive C] [Linear Λ C] [Category* D] [Preadditive D] [Linear Λ D]
    (shriekPush : X → (D ⥤ C)) (starPull : X → (C ⥤ D)) (starPush : X → (D ⥤ C))
    [∀ μ' : X, (starPull μ').Additive] [∀ μ' : X, (starPull μ').Linear Λ]
    (adj : ∀ μ' : X, starPull μ' ⊣ starPush μ') (μ μ' : X) (L M : D)
    (hZero_ne : μ ≠ μ' → Limits.IsZero ((starPull μ').obj ((shriekPush μ).obj L)))
    (diagIso : (starPull μ).obj ((shriekPush μ).obj L) ≅ L) [Module.Finite Λ (L ⟶ M)] :
    Module.Finite Λ ((shriekPush μ).obj L ⟶ (starPush μ').obj M) := by
  by_cases h : μ = μ'
  · subst h
    exact Module.Finite.equiv
      (homShriekPushStarPushDiagLinearEquiv shriekPush starPull starPush μ (adj μ) diagIso).symm
  · have := hom_shriekPush_starPush_subsingleton_of_ne shriekPush starPull starPush (adj μ')
      (M := M) (hZero_ne h)
    infer_instance

private lemma module_finite_of_exact {Λ A B C : Type*} [CommRing Λ] [IsNoetherianRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    [Module.Finite Λ A] [Module.Finite Λ C] (f : A →ₗ[Λ] B) (g : B →ₗ[Λ] C)
    (hfg : Function.Exact f g) : Module.Finite Λ B :=
  have := isNoetherian_of_range_eq_ker f g (LinearMap.exact_iff.1 hfg).symm; inferInstance

section NoetherianDevissage

variable {Λ C : Type*} [CommRing Λ] [IsNoetherianRing Λ]
  [Category* C] [Preadditive C] [Linear Λ C] {IsExt : C → C → C → Prop}

/-- Covariant Hom dévissage over a Noetherian commutative ring `Λ` along `IsFilteredBy`. -/
lemma hom_finite_of_isFilteredBy_right {IsCostdObj : C → Prop}
    (hCovExact : ∀ {A B C' : C}, IsExt A B C' → ∀ P : C,
      ∃ (f : (P ⟶ A) →ₗ[Λ] (P ⟶ B)) (g : (P ⟶ B) →ₗ[Λ] (P ⟶ C')), Function.Exact f g)
    (P : C) (hBase : ∀ M : C, IsCostdObj M → Module.Finite Λ (P ⟶ M))
    {K' : C} (hK' : IsFilteredBy IsExt IsCostdObj K') : Module.Finite Λ (P ⟶ K') := by
  induction hK' with
  | @zero Z hZ => have : Subsingleton (P ⟶ Z) := ⟨fun f g ↦ hZ.eq_of_tgt f g⟩; infer_instance
  | base hM => exact hBase _ hM
  | iso e _ ih =>
    have : Module.Finite Λ _ := ih; exact Module.Finite.equiv (isoPostcompLinearEquiv P e)
  | ext hExt _ _ ihA ihC =>
    have : Module.Finite Λ _ := ihA; have : Module.Finite Λ _ := ihC
    rcases hCovExact hExt P with ⟨f, g, hfg⟩; exact module_finite_of_exact f g hfg

/-- Double filtration dévissage for `K ⟶ K'` over a Noetherian commutative ring `Λ`. -/
lemma hom_finite_of_isFilteredBy {IsStdObj IsCostdObj : C → Prop}
    (hContraExact : ∀ {A B C' : C}, IsExt A B C' → ∀ Y : C,
      ∃ (f : (C' ⟶ Y) →ₗ[Λ] (B ⟶ Y)) (g : (B ⟶ Y) →ₗ[Λ] (A ⟶ Y)), Function.Exact f g)
    (hCovExact : ∀ {A B C' : C}, IsExt A B C' → ∀ P : C,
      ∃ (f : (P ⟶ A) →ₗ[Λ] (P ⟶ B)) (g : (P ⟶ B) →ₗ[Λ] (P ⟶ C')), Function.Exact f g)
    (hStdCostd : ∀ L M : C, IsStdObj L → IsCostdObj M → Module.Finite Λ (L ⟶ M))
    {K K' : C} (hK : IsFilteredBy IsExt IsStdObj K) (hK' : IsFilteredBy IsExt IsCostdObj K') :
    Module.Finite Λ (K ⟶ K') := by
  induction hK with
  | @zero Z hZ => have : Subsingleton (Z ⟶ K') := ⟨fun f g ↦ hZ.eq_of_src f g⟩; infer_instance
  | base hL =>
    exact hom_finite_of_isFilteredBy_right hCovExact _ (fun M hM ↦ hStdCostd _ M hL hM) hK'
  | iso e _ ih =>
    have : Module.Finite Λ _ := ih; exact Module.Finite.equiv (isoPrecompLinearEquiv e K')
  | ext hExt _ _ ihA ihC =>
    have : Module.Finite Λ _ := ihA; have : Module.Finite Λ _ := ihC
    rcases hContraExact hExt K' with ⟨f, g, hfg⟩; exact module_finite_of_exact f g hfg

/-- Finite generation of the endomorphism module `K ⟶ K` for `K` admitting standard and costandard
filtrations over a Noetherian commutative ring `Λ`. -/
lemma end_finite_of_isFilteredBy {IsStdObj IsCostdObj : C → Prop}
    (hContraExact : ∀ {A B C' : C}, IsExt A B C' → ∀ Y : C,
      ∃ (f : (C' ⟶ Y) →ₗ[Λ] (B ⟶ Y)) (g : (B ⟶ Y) →ₗ[Λ] (A ⟶ Y)), Function.Exact f g)
    (hCovExact : ∀ {A B C' : C}, IsExt A B C' → ∀ P : C,
      ∃ (f : (P ⟶ A) →ₗ[Λ] (P ⟶ B)) (g : (P ⟶ B) →ₗ[Λ] (P ⟶ C')), Function.Exact f g)
    (hStdCostd : ∀ L M : C, IsStdObj L → IsCostdObj M → Module.Finite Λ (L ⟶ M))
    {K : C} (hK_std : IsFilteredBy IsExt IsStdObj K)
    (hK_costd : IsFilteredBy IsExt IsCostdObj K) : Module.Finite Λ (K ⟶ K) :=
  hom_finite_of_isFilteredBy hContraExact hCovExact hStdCostd hK_std hK_costd

end NoetherianDevissage

/-- Combined stratum adjunction and double filtration dévissage proving `Module.Finite Λ (K ⟶ K')`
over a Noetherian commutative ring `Λ`. -/
lemma hom_finite_of_adjunction_and_isFilteredBy {Λ X C D : Type*} [CommRing Λ] [IsNoetherianRing Λ]
    [Category* C] [Preadditive C] [Linear Λ C] [Category* D] [Preadditive D] [Linear Λ D]
    (shriekPush : X → (D ⥤ C)) (starPull : X → (C ⥤ D)) (starPush : X → (D ⥤ C))
    [∀ μ' : X, (starPull μ').Additive] [∀ μ' : X, (starPull μ').Linear Λ]
    (adj : ∀ μ' : X, starPull μ' ⊣ starPush μ')
    (hZero_ne : ∀ {μ μ' : X} (L : D),
      μ ≠ μ' → Limits.IsZero ((starPull μ').obj ((shriekPush μ).obj L)))
    (diagIso : ∀ (μ : X) (L : D), (starPull μ).obj ((shriekPush μ).obj L) ≅ L)
    [∀ L M : D, Module.Finite Λ (L ⟶ M)] {IsExt : C → C → C → Prop}
    (hContraExact : ∀ {A B C' : C}, IsExt A B C' → ∀ Y : C,
      ∃ (f : (C' ⟶ Y) →ₗ[Λ] (B ⟶ Y)) (g : (B ⟶ Y) →ₗ[Λ] (A ⟶ Y)), Function.Exact f g)
    (hCovExact : ∀ {A B C' : C}, IsExt A B C' → ∀ P : C,
      ∃ (f : (P ⟶ A) →ₗ[Λ] (P ⟶ B)) (g : (P ⟶ B) →ₗ[Λ] (P ⟶ C')), Function.Exact f g)
    {K K' : C}
    (hK : IsFilteredBy IsExt (fun A ↦ ∃ (μ : X) (L : D), A = (shriekPush μ).obj L) K)
    (hK' : IsFilteredBy IsExt (fun B ↦ ∃ (μ' : X) (M : D), B = (starPush μ').obj M) K') :
    Module.Finite Λ (K ⟶ K') := by
  refine hom_finite_of_isFilteredBy hContraExact hCovExact ?_ hK hK'
  rintro _ _ ⟨μ, L, rfl⟩ ⟨μ', M, rfl⟩
  exact hom_shriekPush_starPush_finite_of_adjunction shriekPush starPull starPush adj
    μ μ' L M (hZero_ne L) (diagIso μ L)

/-- Finite generation along a tower `M 0, ..., M n` with exact steps `A k →ₗ[Λ] M (k + 1) →ₗ[Λ] M k`
over a Noetherian commutative ring `Λ`. -/
lemma end_module_finite_of_filtration {Λ : Type*} [CommRing Λ] [IsNoetherianRing Λ]
    (M A : ℕ → Type*) [∀ k, AddCommGroup (M k)] [∀ k, Module Λ (M k)]
    [∀ k, AddCommGroup (A k)] [∀ k, Module Λ (A k)]
    [Module.Finite Λ (M 0)] [∀ k, Module.Finite Λ (A k)]
    (f : ∀ k, A k →ₗ[Λ] M (k + 1)) (g : ∀ k, M (k + 1) →ₗ[Λ] M k)
    (hexact : ∀ k, Function.Exact (f k) (g k)) (n : ℕ) : Module.Finite Λ (M n) := by
  induction n with
  | zero => infer_instance
  | succ k ih => exact module_finite_of_exact (f k) (g k) (hexact k)


end CategoryTheory
