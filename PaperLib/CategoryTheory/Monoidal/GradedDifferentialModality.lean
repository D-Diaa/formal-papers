module

public import PaperLib.Algebra.Semiring.OrderedRig
public import PaperLib.CategoryTheory.Monoidal.Semiadditive
public import Mathlib.Data.Multiset.Bind

/-!
# Graded and Filtered Differential Modalities and Higher Deriving Transformations

In categorical linear logic and differential category theory (Blute, Cockett, and Seely 2006;
Gagnon, Lemay, and Vienney), a *differential modality* on a symmetric monoidal semiadditive
category equips an endofunctor `!` with a comonad structure `(m, u)`, pointwise cocommutative
comonoid structure `(Δ, ε)` preserved by `m`, and a deriving transformation `∂ : !A ⊗ A ⟶ !A`
satisfying the linear, Leibniz product, chain, and symmetry rules. Grading over a rig `R` and
filtering over an `Algebra.OrderedRig R` refine these operations by degree.

This module develops:
1. **Graded comonads and cocommutative graded comonoids**:
   `CategoryTheory.GradedComonad` and `CategoryTheory.CocommGradedComonoid` on general categories
   and symmetric monoidal categories, together with derived left counitality.
2. **Graded, filtered, and ungraded differential modalities and morphisms**:
   `CategoryTheory.GradedDifferentialModality`, `CategoryTheory.FilteredDifferentialModality`,
   `CategoryTheory.DifferentialModality`, their `ρ`-graded and `ρ`-filtered morphisms, discrete
   filtration over `Algebra.DiscreteRig R`, and the equivalence between `DifferentialModality C`
   and `GradedDifferentialModality PUnit C`.
3. **Higher-order deriving transformations and iterated comultiplication**:
   recursive higher deriving transformations `CategoryTheory.DifferentialModality.higherDeriving`
   (`∂^n`), naturality, the addition law `∂^{k+l}`, left-step recursion, the constant rule
   `∂ ≫ ε = 0`, the second-order linear rule `∂^2 ≫ u = 0`, full `S_n` permutation invariance, and
   iterated comultiplication `CategoryTheory.DifferentialModality.iteratedComul` (`Δ^n`) with both
   left and right recursions.
4. **The relational multiset differential modality**:
   `CategoryTheory.RelCat.multisetDifferentialModality` on `RelCat` with Cartesian-product tensor
   and union addition, together with a non-degeneracy theorem `∂ ≠ 0`.

## Main declarations

- `CategoryTheory.GradedComonad`, `CategoryTheory.CocommGradedComonoid` (`counit_left`): graded
  comonads and cocommutative graded comonoids.
- `CategoryTheory.GradedDifferentialModality` (`Hom`, `toDiscreteFiltered`),
  `CategoryTheory.FilteredDifferentialModality` (`Hom`),
  `CategoryTheory.DifferentialModality` (`equivGradedPUnit`, `toFilteredPUnit`): graded, filtered,
  and ungraded differential modalities.
- `CategoryTheory.DifferentialModality.higherDeriving` (`higherDerivingNatTrans`,
  `higherDeriving_add`, `higherDeriving_succ_left`, `deriv_counit`, `higherDeriving_two_u`,
  `higherDeriving_permBraidingPow`), `CategoryTheory.DifferentialModality.iteratedComul`
  (`iteratedComul_succ_right`): higher-order deriving calculus and iterated comultiplication.
- `CategoryTheory.RelCat.multisetFunctor`, `CategoryTheory.RelCat.multisetDifferentialModality`,
  `CategoryTheory.RelCat.multisetDifferentialModality_deriv_ne_zero`: relational multiset model.
-/

@[expose] public section

universe v u u₁ u₂ u₃

namespace CategoryTheory

open Category MonoidalCategory

/-! ### 1. Graded comonads and cocommutative graded comonoids -/

/-- An `R`-graded comonad on a category `C`, consisting of endofunctors `F r` (`!_r`), digging
natural transformations `m r s : F (r * s) ⟶ F s ⋙ F r` (`!_{rs} A ⟶ !_r (!_s A)`), and a
dereliction `u : F 1 ⟶ 𝟭 C` satisfying graded coassociativity and graded counitality. -/
structure GradedComonad (R : Type u₁) [Semiring R] (C : Type u) [Category.{v} C] where
  /-- Underlying `R`-indexed family of endofunctors `!_r : C ⥤ C`. -/
  F : R → C ⥤ C
  /-- Graded digging natural transformations `m_{r, s} : !_{r * s} ⟶ !_s ⋙ !_r`. -/
  m : ∀ r s : R, F (r * s) ⟶ F s ⋙ F r
  /-- Graded dereliction natural transformation `u : !_1 ⟶ 𝟭 C`. -/
  u : F 1 ⟶ 𝟭 C
  /-- Graded coassociativity of `m` up to `mul_assoc`. -/
  m_assoc : ∀ (r s t : R) (A : C),
    (m (r * s) t).app A ≫ (m r s).app ((F t).obj A) =
      eqToHom (congrArg (fun x ↦ (F x).obj A) (mul_assoc r s t)) ≫
        (m r (s * t)).app A ≫ (F r).map ((m s t).app A)
  /-- Right graded counitality `m_{r, 1, A} ≫ !_r(u_A) = id` up to `mul_one`. -/
  m_u_right : ∀ (r : R) (A : C),
    (m r 1).app A ≫ (F r).map (u.app A) =
      eqToHom (congrArg (fun x ↦ (F x).obj A) (mul_one r))
  /-- Left graded counitality `m_{1, r, A} ≫ u_{!_r A} = id` up to `one_mul`. -/
  m_u_left : ∀ (r : R) (A : C),
    (m 1 r).app A ≫ u.app ((F r).obj A) =
      eqToHom (congrArg (fun x ↦ (F x).obj A) (one_mul r))

/-- A cocommutative `R`-graded comonoid in a symmetric monoidal category `C`, consisting of objects
`obj r` (`M_r`), comultiplications `comul r s : M_{r + s} ⟶ M_r ⊗ M_s`, and a counit
`counit : M_0 ⟶ 𝟙_ C` satisfying graded coassociativity, right counitality, and cocommutativity. -/
structure CocommGradedComonoid (R : Type u₁) [AddCommMonoid R]
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] where
  /-- Underlying `R`-graded family of objects `M_r`. -/
  obj : R → C
  /-- Graded comultiplication morphisms `Δ_{r, s} : M_{r + s} ⟶ M_r ⊗ M_s`. -/
  comul : ∀ r s : R, obj (r + s) ⟶ obj r ⊗ obj s
  /-- Graded counit morphism `ε : M_0 ⟶ 𝟙_ C`. -/
  counit : obj 0 ⟶ 𝟙_ C
  /-- Graded coassociativity of `comul` up to `add_assoc` and the monoidal associator. -/
  coassoc : ∀ r s t : R,
    comul (r + s) t ≫ (comul r s ▷ obj t) ≫ (α_ (obj r) (obj s) (obj t)).hom =
      eqToHom (congrArg obj (add_assoc r s t)) ≫ comul r (s + t) ≫ (obj r ◁ comul s t)
  /-- Right graded counitality `Δ_{r, 0} ≫ (M_r ◁ ε) ≫ ρ_{M_r} = id` up to `add_zero`. -/
  counit_right : ∀ r : R,
    comul r 0 ≫ (obj r ◁ counit) ≫ (ρ_ (obj r)).hom = eqToHom (congrArg obj (add_zero r))
  /-- Graded cocommutativity `Δ_{r, s} ≫ β_{M_r, M_s} = Δ_{s, r}` up to `add_comm`. -/
  cocomm : ∀ r s : R,
    comul r s ≫ (β_ (obj r) (obj s)).hom = eqToHom (congrArg obj (add_comm r s)) ≫ comul s r

/-- Derived left graded counitality `Δ_{0, r} ≫ (ε ▷ M_r) ≫ λ_{M_r} = id` for any cocommutative
`R`-graded comonoid. -/
theorem CocommGradedComonoid.counit_left {R : Type u₁} [AddCommMonoid R]
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (M : CocommGradedComonoid R C) (r : R) :
    M.comul 0 r ≫ (M.counit ▷ M.obj r) ≫ (λ_ (M.obj r)).hom =
      eqToHom (congrArg M.obj (zero_add r)) := by
  have hsymm : M.comul 0 r =
      eqToHom (congrArg M.obj (add_comm 0 r)) ≫ M.comul r 0 ≫ (β_ (M.obj r) (M.obj 0)).hom := by
    rw [M.cocomm r 0, eqToHom_trans_assoc, eqToHom_refl, id_comp]
  have hbraid : (β_ (M.obj r) (M.obj 0)).hom ≫ (M.counit ▷ M.obj r) =
      (M.obj r ◁ M.counit) ≫ (β_ (M.obj r) (𝟙_ C)).hom :=
    (BraidedCategory.braiding_naturality_right (M.obj r) M.counit).symm
  have hunit := braiding_leftUnitor (M.obj r)
  rw [hsymm]; simp only [assoc]
  rw [reassoc_of% hbraid, hunit, M.counit_right r, eqToHom_trans]

/-! ### 2. Graded and filtered differential modalities and their morphisms -/

/-- An `R`-graded differential modality on a symmetric monoidal semiadditive category `C`. -/
structure GradedDifferentialModality (R : Type u₁) [Semiring R]
    (C : Type u) [Category.{v} C] [SemiadditiveCategory C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalSemiadditive C] extends GradedComonad R C where
  /-- Graded comultiplication natural transformations `Δ_{r, s} : !_{r + s} ⟶ !_r ⊗ !_s`. -/
  comul : ∀ r s : R, F (r + s) ⟶ functorTensorObj (F r) (F s)
  /-- Graded counit natural transformation `ε : !_0 ⟶ const (𝟙_ C)`. -/
  counit : F 0 ⟶ functorTensorUnit C C
  /-- Graded deriving natural transformations `∂_r : !_r ⊗ Id ⟶ !_{r + 1}`. -/
  deriv : ∀ r : R, functorTensorObj (F r) (𝟭 C) ⟶ F (r + 1)
  /-- Pointwise coassociativity of `comul`. -/
  comul_coassoc : ∀ (r s t : R) (A : C),
    (comul (r + s) t).app A ≫ ((comul r s).app A ▷ (F t).obj A) ≫
        (α_ ((F r).obj A) ((F s).obj A) ((F t).obj A)).hom =
      eqToHom (congrArg (fun x ↦ (F x).obj A) (add_assoc r s t)) ≫
        (comul r (s + t)).app A ≫ ((F r).obj A ◁ (comul s t).app A)
  /-- Pointwise right counitality of `comul` and `counit`. -/
  comul_counit_right : ∀ (r : R) (A : C),
    (comul r 0).app A ≫ ((F r).obj A ◁ counit.app A) ≫ (ρ_ ((F r).obj A)).hom =
      eqToHom (congrArg (fun x ↦ (F x).obj A) (add_zero r))
  /-- Pointwise cocommutativity of `comul`. -/
  comul_cocomm : ∀ (r s : R) (A : C),
    (comul r s).app A ≫ (β_ ((F r).obj A) ((F s).obj A)).hom =
      eqToHom (congrArg (fun x ↦ (F x).obj A) (add_comm r s)) ≫ (comul s r).app A
  /-- Preservation of comultiplication by digging `m`. -/
  m_comul : ∀ (r s t : R) (A : C),
    (m (r + s) t).app A ≫ (comul r s).app ((F t).obj A) =
      eqToHom (congrArg (fun x ↦ (F x).obj A) (right_distrib r s t)) ≫
        (comul (r * t) (s * t)).app A ≫ ((m r t).app A ⊗ₘ (m s t).app A)
  /-- Preservation of counit by digging `m`. -/
  m_counit : ∀ (r : R) (A : C),
    (m 0 r).app A ≫ counit.app ((F r).obj A) =
      eqToHom (congrArg (fun x ↦ (F x).obj A) (zero_mul r)) ≫ counit.app A
  /-- Linear rule `∂_0 ≫ u = (ε ▷ A) ≫ λ_A` up to `zero_add 1`. -/
  deriv_u : ∀ A : C,
    (deriv 0).app A ≫ eqToHom (congrArg (fun x ↦ (F x).obj A) (zero_add (1 : R))) ≫ u.app A =
      (counit.app A ▷ A) ≫ (λ_ A).hom
  /-- Graded Leibniz product rule for `∂_{r + s + 1} ≫ Δ_{r + 1, s + 1}`. -/
  deriv_comul : ∀ (r s : R) (A : C),
    (deriv (r + s + 1)).app A ≫
        eqToHom (congrArg (fun x ↦ (F x).obj A) (by ac_rfl)) ≫
        (comul (r + 1) (s + 1)).app A =
      eqToHom (congrArg (fun x ↦ (F x).obj A ⊗ A) (add_right_comm r s 1)) ≫
          ((comul (r + 1) s).app A ▷ A) ≫
          (α_ ((F (r + 1)).obj A) ((F s).obj A) A).hom ≫
          ((F (r + 1)).obj A ◁ (deriv s).app A) +
        eqToHom (congrArg (fun x ↦ (F x).obj A ⊗ A) (add_assoc r s 1)) ≫
          ((comul r (s + 1)).app A ▷ A) ≫
          (α_ ((F r).obj A) ((F (s + 1)).obj A) A).hom ≫
          ((F r).obj A ◁ (β_ ((F (s + 1)).obj A) A).hom) ≫
          (α_ ((F r).obj A) A ((F (s + 1)).obj A)).inv ≫
          ((deriv r).app A ▷ (F (s + 1)).obj A)
  /-- Graded chain rule for `∂_{s * t + s + t} ≫ m_{s + 1, t + 1}`. -/
  deriv_m : ∀ (s t : R) (A : C),
    (deriv (s * t + s + t)).app A ≫
        eqToHom (congrArg (fun x ↦ (F x).obj A) (by
          calc s * t + s + t + 1
              = (s * t + s * 1) + 1 * (t + 1) := by rw [mul_one, one_mul, add_assoc]
            _ = s * (t + 1) + 1 * (t + 1) := by rw [← mul_add]
            _ = (s + 1) * (t + 1) := (add_mul s 1 (t + 1)).symm)) ≫
        (m (s + 1) (t + 1)).app A =
      ((comul (s * t + s) t).app A ▷ A) ≫
        (α_ ((F (s * t + s)).obj A) ((F t).obj A) A).hom ≫
        ((eqToHom (congrArg (fun x ↦ (F x).obj A) (by rw [mul_add, mul_one])) ≫
            (m s (t + 1)).app A) ⊗ₘ
          (deriv t).app A) ≫
        (deriv s).app ((F (t + 1)).obj A)
  /-- Graded symmetry rule `(1 ◁ β_{A, A}) ≫ (∂_r ▷ A) ≫ ∂_{r + 1} = (∂_r ▷ A) ≫ ∂_{r + 1}`. -/
  deriv_symm : ∀ (r : R) (A : C),
    (α_ ((F r).obj A) A A).hom ≫ ((F r).obj A ◁ (β_ A A).hom) ≫ (α_ ((F r).obj A) A A).inv ≫
        ((deriv r).app A ▷ A) ≫ (deriv (r + 1)).app A =
      ((deriv r).app A ▷ A) ≫ (deriv (r + 1)).app A

namespace GradedDifferentialModality

section Basic

variable {R : Type u₁} [Semiring R] {S : Type u₂} [Semiring S] {T : Type u₃} [Semiring T]
  {C : Type u} [Category.{v} C] [SemiadditiveCategory C] [MonoidalCategory C]
  [SymmetricCategory C] [MonoidalSemiadditive C]

/-- Pointwise cocommutative `R`-graded comonoid associated to an object `A : C`. -/
def toCocommGradedComonoid (M : GradedDifferentialModality R C) (A : C) :
    CocommGradedComonoid R C where
  obj r := (M.F r).obj A
  comul r s := (M.comul r s).app A
  counit := M.counit.app A
  coassoc r s t := M.comul_coassoc r s t A
  counit_right r := M.comul_counit_right r A
  cocomm r s := M.comul_cocomm r s A

/-- Derived left graded counitality for a `GradedDifferentialModality`. -/
theorem comul_counit_left (M : GradedDifferentialModality R C) (r : R) (A : C) :
    (M.comul 0 r).app A ≫ (M.counit.app A ▷ (M.F r).obj A) ≫ (λ_ ((M.F r).obj A)).hom =
      eqToHom (congrArg (fun x ↦ (M.F x).obj A) (zero_add r)) :=
  (M.toCocommGradedComonoid A).counit_left r

/-- A `ρ`-graded morphism of graded differential modalities along a semiring homomorphism
`ρ : S →+* R`, consisting of natural transformations `app r : M.F (ρ r) ⟶ M'.F r` intertwining
`m`, `u`, `comul`, `counit`, and `deriv`. -/
structure Hom (M : GradedDifferentialModality R C) (M' : GradedDifferentialModality S C)
    (ρ : S →+* R) where
  /-- Underlying family of natural transformations `ϕ_r : !_{ρ(r)} ⟶ !'_r`. -/
  app : ∀ r : S, M.F (ρ r) ⟶ M'.F r
  /-- Compatibility with graded digging `m`. -/
  map_m : ∀ (r s : S) (A : C),
    eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_mul ρ r s)) ≫
        (M.m (ρ r) (ρ s)).app A ≫ (natBullet (app r) (app s)).app A =
      (app (r * s)).app A ≫ (M'.m r s).app A
  /-- Compatibility with graded dereliction `u`. -/
  map_u : ∀ A : C,
    eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_one ρ).symm) ≫
        (app 1).app A ≫ M'.u.app A =
      M.u.app A
  /-- Compatibility with graded comultiplication `comul`. -/
  map_comul : ∀ (r s : S) (A : C),
    eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_add ρ r s)) ≫
        (M.comul (ρ r) (ρ s)).app A ≫ ((app r).app A ⊗ₘ (app s).app A) =
      (app (r + s)).app A ≫ (M'.comul r s).app A
  /-- Compatibility with graded counit `counit`. -/
  map_counit : ∀ A : C,
    eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_zero ρ).symm) ≫
        (app 0).app A ≫ M'.counit.app A =
      M.counit.app A
  /-- Compatibility with graded deriving transformations `deriv`. -/
  map_deriv : ∀ (n : S) (A : C),
    ((app n).app A ▷ A) ≫ (M'.deriv n).app A =
      (M.deriv (ρ n)).app A ≫
        eqToHom (congrArg (fun x ↦ (M.F x).obj A) (by rw [map_add, map_one])) ≫
        (app (n + 1)).app A

/-- Identity graded morphism of a `GradedDifferentialModality` along `RingHom.id R`. -/
def Hom.id (M : GradedDifferentialModality R C) : Hom M M (RingHom.id R) where
  app r := 𝟙 (M.F r)
  map_m r s A := by simp [natBullet_app_alt]
  map_u A := by simp
  map_comul r s A := by simp
  map_counit A := by simp
  map_deriv n A := by simp

omit [SemiadditiveCategory C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalSemiadditive C] in
private lemma indexed_eqToHom_comp {α : Type*} (X Y : α → C) (g : ∀ a, X a ⟶ Y a)
    {a₁ a₂ : α} (h : a₁ = a₂) :
    eqToHom (congrArg X h) ≫ g a₂ = g a₁ ≫ eqToHom (congrArg Y h) := by
  cases h
  simp

/-- Composition of graded morphisms along composable semiring homomorphisms. -/
def Hom.comp {M : GradedDifferentialModality R C} {M' : GradedDifferentialModality S C}
    {M'' : GradedDifferentialModality T C} {ρ : S →+* R} {σ : T →+* S}
    (ϕ : Hom M M' ρ) (ψ : Hom M' M'' σ) : Hom M M'' (ρ.comp σ) where
  app t := ϕ.app (σ t) ≫ ψ.app t
  map_m t₁ t₂ A := by
    have h1 := ϕ.map_m (σ t₁) (σ t₂) A
    have h2 := ψ.map_m t₁ t₂ A
    have hbul : (natBullet (ϕ.app (σ t₁) ≫ ψ.app t₁) (ϕ.app (σ t₂) ≫ ψ.app t₂)).app A =
        (natBullet (ϕ.app (σ t₁)) (ϕ.app (σ t₂))).app A ≫
          (natBullet (ψ.app t₁) (ψ.app t₂)).app A := by
      simp only [natBullet_app_alt, NatTrans.comp_app, Functor.map_comp, assoc]
      rw [← assoc ((M'.F (σ t₁)).map ((ϕ.app (σ t₂)).app A)), (ψ.app t₁).naturality, assoc]
    have hnat : eqToHom (congrArg (fun s ↦ (M.F (ρ s)).obj A) (map_mul σ t₁ t₂)) ≫
        (ϕ.app (σ t₁ * σ t₂)).app A =
        (ϕ.app (σ (t₁ * t₂))).app A ≫
          eqToHom (congrArg (fun s ↦ (M'.F s).obj A) (map_mul σ t₁ t₂)) :=
      indexed_eqToHom_comp _ _ (fun s ↦ (ϕ.app s).app A) (map_mul σ t₁ t₂)
    have heq : eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_mul (ρ.comp σ) t₁ t₂)) =
        eqToHom (congrArg (fun s ↦ (M.F (ρ s)).obj A) (map_mul σ t₁ t₂)) ≫
          eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_mul ρ (σ t₁) (σ t₂))) := by
      simp
    simp only [RingHom.comp_apply, NatTrans.comp_app]
    rw [hbul, heq]
    simp only [assoc]
    rw [reassoc_of% h1, reassoc_of% hnat, h2]
  map_u A := by
    have hnat : eqToHom (congrArg (fun s ↦ (M.F (ρ s)).obj A) (map_one σ).symm) ≫
        (ϕ.app (σ 1)).app A =
        (ϕ.app 1).app A ≫
          eqToHom (congrArg (fun s ↦ (M'.F s).obj A) (map_one σ).symm) :=
      indexed_eqToHom_comp _ _ (fun s ↦ (ϕ.app s).app A) (map_one σ).symm
    have heq : eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_one (ρ.comp σ)).symm) =
        eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_one ρ).symm) ≫
          eqToHom (congrArg (fun s ↦ (M.F (ρ s)).obj A) (map_one σ).symm) := by
      simp
    simp only [NatTrans.comp_app, heq, assoc]
    rw [reassoc_of% hnat, ψ.map_u A, ϕ.map_u A]
  map_comul t₁ t₂ A := by
    have h1 := ϕ.map_comul (σ t₁) (σ t₂) A
    have h2 := ψ.map_comul t₁ t₂ A
    have hnat : eqToHom (congrArg (fun s ↦ (M.F (ρ s)).obj A) (map_add σ t₁ t₂)) ≫
        (ϕ.app (σ t₁ + σ t₂)).app A =
        (ϕ.app (σ (t₁ + t₂))).app A ≫
          eqToHom (congrArg (fun s ↦ (M'.F s).obj A) (map_add σ t₁ t₂)) :=
      indexed_eqToHom_comp _ _ (fun s ↦ (ϕ.app s).app A) (map_add σ t₁ t₂)
    have heq : eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_add (ρ.comp σ) t₁ t₂)) =
        eqToHom (congrArg (fun s ↦ (M.F (ρ s)).obj A) (map_add σ t₁ t₂)) ≫
          eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_add ρ (σ t₁) (σ t₂))) := by
      simp
    simp only [RingHom.comp_apply, NatTrans.comp_app]
    rw [← tensorHom_comp_tensorHom, heq]
    simp only [assoc]
    rw [reassoc_of% h1, reassoc_of% hnat, h2]
  map_counit A := by
    have hnat : eqToHom (congrArg (fun s ↦ (M.F (ρ s)).obj A) (map_zero σ).symm) ≫
        (ϕ.app (σ 0)).app A =
        (ϕ.app 0).app A ≫
          eqToHom (congrArg (fun s ↦ (M'.F s).obj A) (map_zero σ).symm) :=
      indexed_eqToHom_comp _ _ (fun s ↦ (ϕ.app s).app A) (map_zero σ).symm
    have heq : eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_zero (ρ.comp σ)).symm) =
        eqToHom (congrArg (fun x ↦ (M.F x).obj A) (map_zero ρ).symm) ≫
          eqToHom (congrArg (fun s ↦ (M.F (ρ s)).obj A) (map_zero σ).symm) := by
      simp
    simp only [NatTrans.comp_app, heq, assoc]
    rw [reassoc_of% hnat, ψ.map_counit A, ϕ.map_counit A]
  map_deriv n A := by
    have h1 := ϕ.map_deriv (σ n) A
    have h2 := ψ.map_deriv n A
    have hidx : σ n + 1 = σ (n + 1) := by rw [map_add, map_one]
    have hnat : (ϕ.app (σ n + 1)).app A ≫
        eqToHom (congrArg (fun s ↦ (M'.F s).obj A) hidx) =
        eqToHom (congrArg (fun s ↦ (M.F (ρ s)).obj A) hidx) ≫
          (ϕ.app (σ (n + 1))).app A :=
      (indexed_eqToHom_comp _ _ (fun s ↦ (ϕ.app s).app A) hidx).symm
    simp only [RingHom.comp_apply, NatTrans.comp_app, comp_whiskerRight_assoc]
    rw [h2, reassoc_of% h1, reassoc_of% hnat]
    simp only [eqToHom_trans_assoc]

end Basic

end GradedDifferentialModality

/-- An `R`-filtered differential modality over an ordered rig `(R, ≤)` (`Algebra.OrderedRig R`),
equipping an `R`-graded differential modality with transition natural transformations
`t h : F a ⟶ F b` for `h : b ≤ a` compatible with reflexivity, transitivity, `comul`, `m`, and
`deriv`. -/
structure FilteredDifferentialModality (R : Type u₁) [Semiring R] [PartialOrder R]
    [Algebra.OrderedRig R] (C : Type u) [Category.{v} C] [SemiadditiveCategory C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalSemiadditive C]
    extends GradedDifferentialModality R C where
  /-- Transition natural transformations `t_{a, b} : !_a ⟶ !_b` for `b ≤ a`. -/
  t : ∀ {a b : R}, b ≤ a → (F a ⟶ F b)
  /-- Identity law `t_{a, a} = 𝟙 (!_a)`. -/
  t_refl : ∀ a : R, t (le_refl a) = 𝟙 (F a)
  /-- Functoriality law `t_{a, b} ≫ t_{b, c} = t_{a, c}` for `c ≤ b ≤ a`. -/
  t_trans : ∀ {a b c : R} (hab : b ≤ a) (hbc : c ≤ b), t hab ≫ t hbc = t (le_trans hbc hab)
  /-- Compatibility of transition maps with `comul`. -/
  t_comul : ∀ {a b c d : R} (hac : c ≤ a) (hbd : d ≤ b),
    t (Algebra.OrderedRig.add_le_add_of_le hac hbd) ≫ comul c d =
      comul a b ≫ natTensor (t hac) (t hbd)
  /-- Compatibility of transition maps with `m`. -/
  t_m : ∀ {a b c d : R} (hac : c ≤ a) (hbd : d ≤ b),
    t (Algebra.OrderedRig.mul_le_mul_of_le hac hbd) ≫ m c d =
      m a b ≫ natBullet (t hac) (t hbd)
  /-- Compatibility of transition maps with `deriv`. -/
  t_deriv : ∀ {a b : R} (hab : b ≤ a),
    natTensor (t hab) (𝟙 (𝟭 C)) ≫ deriv b =
      deriv a ≫ t (Algebra.OrderedRig.add_le_add_of_le hab (le_refl 1))

namespace FilteredDifferentialModality

section Basic

variable {R : Type u₁} [Semiring R] [PartialOrder R] [Algebra.OrderedRig R]
  {S : Type u₂} [Semiring S] [PartialOrder S] [Algebra.OrderedRig S]
  {T : Type u₃} [Semiring T] [PartialOrder T] [Algebra.OrderedRig T]
  {C : Type u} [Category.{v} C] [SemiadditiveCategory C] [MonoidalCategory C]
  [SymmetricCategory C] [MonoidalSemiadditive C]

/-- A `ρ`-filtered morphism of filtered differential modalities along an ordered rig homomorphism
`ρ : Algebra.OrderedRigHom S R`. -/
structure Hom (M : FilteredDifferentialModality R C) (M' : FilteredDifferentialModality S C)
    (ρ : Algebra.OrderedRigHom S R)
    extends GradedDifferentialModality.Hom M.toGradedDifferentialModality
      M'.toGradedDifferentialModality ρ.toRingHom where
  /-- Compatibility with filtration transition maps `t_{ρ(r), ρ(s)}` and `t'_{r, s}` for `s ≤ r`. -/
  map_t : ∀ {r s : S} (hsr : s ≤ r),
    M.t (ρ.monotone' hsr) ≫ app s = app r ≫ M'.t hsr

/-- Identity filtered morphism along `Algebra.OrderedRigHom.id R`. -/
def Hom.id (M : FilteredDifferentialModality R C) :
    Hom M M (Algebra.OrderedRigHom.id R) where
  toHom := GradedDifferentialModality.Hom.id M.toGradedDifferentialModality
  map_t _ := by
    change M.t _ ≫ 𝟙 _ = 𝟙 _ ≫ M.t _
    rw [comp_id, id_comp]

/-- Composition of filtered morphisms along composable ordered rig homomorphisms. -/
def Hom.comp {M : FilteredDifferentialModality R C} {M' : FilteredDifferentialModality S C}
    {M'' : FilteredDifferentialModality T C} {ρ : Algebra.OrderedRigHom S R}
    {σ : Algebra.OrderedRigHom T S} (ϕ : Hom M M' ρ) (ψ : Hom M' M'' σ) :
    Hom M M'' (ρ.comp σ) where
  toHom := ϕ.toHom.comp ψ.toHom
  map_t hsr := by
    change M.t _ ≫ (ϕ.app _ ≫ ψ.app _) = (ϕ.app _ ≫ ψ.app _) ≫ M''.t hsr
    rw [← assoc, ϕ.map_t (σ.monotone' hsr), assoc, ψ.map_t hsr, assoc]

end Basic

end FilteredDifferentialModality

/-- Equipping any rig `R` with the discrete order (`Algebra.DiscreteRig R`) turns every `R`-graded
differential modality into a `DiscreteRig R`-filtered differential modality. -/
def GradedDifferentialModality.toDiscreteFiltered {R : Type u₁} [Semiring R]
    {C : Type u} [Category.{v} C] [SemiadditiveCategory C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalSemiadditive C] (M : GradedDifferentialModality R C) :
    FilteredDifferentialModality (Algebra.DiscreteRig R) C where
  F r := M.F r.val
  m r s := M.m r.val s.val
  u := M.u
  m_assoc r s t A := M.m_assoc r.val s.val t.val A
  m_u_right r A := M.m_u_right r.val A
  m_u_left r A := M.m_u_left r.val A
  comul r s := M.comul r.val s.val
  counit := M.counit
  deriv r := M.deriv r.val
  comul_coassoc r s t A := M.comul_coassoc r.val s.val t.val A
  comul_counit_right r A := M.comul_counit_right r.val A
  comul_cocomm r s A := M.comul_cocomm r.val s.val A
  m_comul r s t A := M.m_comul r.val s.val t.val A
  m_counit r A := M.m_counit r.val A
  deriv_u A := M.deriv_u A
  deriv_comul r s A := M.deriv_comul r.val s.val A
  deriv_m s t A := M.deriv_m s.val t.val A
  deriv_symm r A := M.deriv_symm r.val A
  t {a b} h := eqToHom (congrArg (fun x : Algebra.DiscreteRig R ↦ M.F x.val) h.symm)
  t_refl _ := by simp
  t_trans hab hbc := by rcases hab with rfl; rcases hbc with rfl; simp
  t_comul hac hbd := by rcases hac with rfl; rcases hbd with rfl; ext A; simp
  t_m hac hbd := by rcases hac with rfl; rcases hbd with rfl; ext A; simp [natBullet_app_alt]
  t_deriv hab := by rcases hab with rfl; ext A; simp

/-! ### 3. Ungraded differential modalities and trivial-rig equivalence -/

/-- An (ungraded) differential modality `(!, m, u, Δ, ε, ∂)` on a symmetric monoidal semiadditive
category `C`. -/
structure DifferentialModality (C : Type u) [Category.{v} C] [SemiadditiveCategory C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalSemiadditive C] where
  /-- Underlying exponential endofunctor `! : C ⥤ C`. -/
  F : C ⥤ C
  /-- Digging natural transformation `m : ! ⟶ ! ⋙ !`. -/
  m : F ⟶ F ⋙ F
  /-- Dereliction natural transformation `u : ! ⟶ 𝟭 C`. -/
  u : F ⟶ 𝟭 C
  /-- Comultiplication natural transformation `Δ : ! ⟶ ! ⊗ !`. -/
  comul : F ⟶ functorTensorObj F F
  /-- Counit natural transformation `ε : ! ⟶ const (𝟙_ C)`. -/
  counit : F ⟶ functorTensorUnit C C
  /-- Deriving natural transformation `∂ : ! ⊗ Id ⟶ !`. -/
  deriv : functorTensorObj F (𝟭 C) ⟶ F
  /-- Comonad coassociativity `m_A ≫ m_{!A} = m_A ≫ !(m_A)`. -/
  m_assoc : ∀ A : C, m.app A ≫ m.app (F.obj A) = m.app A ≫ F.map (m.app A)
  /-- Right comonad counitality `m_A ≫ !(u_A) = 𝟙 (!A)`. -/
  m_u_right : ∀ A : C, m.app A ≫ F.map (u.app A) = 𝟙 (F.obj A)
  /-- Left comonad counitality `m_A ≫ u_{!A} = 𝟙 (!A)`. -/
  m_u_left : ∀ A : C, m.app A ≫ u.app (F.obj A) = 𝟙 (F.obj A)
  /-- Pointwise coassociativity of `Δ_A`. -/
  comul_coassoc : ∀ A : C,
    comul.app A ≫ (comul.app A ▷ F.obj A) ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).hom =
      comul.app A ≫ (F.obj A ◁ comul.app A)
  /-- Pointwise right counitality of `Δ_A` and `ε_A`. -/
  comul_counit_right : ∀ A : C,
    comul.app A ≫ (F.obj A ◁ counit.app A) ≫ (ρ_ (F.obj A)).hom = 𝟙 (F.obj A)
  /-- Pointwise cocommutativity of `Δ_A`. -/
  comul_cocomm : ∀ A : C, comul.app A ≫ (β_ (F.obj A) (F.obj A)).hom = comul.app A
  /-- Preservation of `Δ` by digging `m`. -/
  m_comul : ∀ A : C, m.app A ≫ comul.app (F.obj A) = comul.app A ≫ (m.app A ⊗ₘ m.app A)
  /-- Preservation of `ε` by digging `m`. -/
  m_counit : ∀ A : C, m.app A ≫ counit.app (F.obj A) = counit.app A
  /-- Linear rule `∂_A ≫ u_A = (ε_A ▷ A) ≫ λ_A`. -/
  deriv_u : ∀ A : C, deriv.app A ≫ u.app A = (counit.app A ▷ A) ≫ (λ_ A).hom
  /-- Leibniz product rule for `∂_A ≫ Δ_A`. -/
  deriv_comul : ∀ A : C,
    deriv.app A ≫ comul.app A =
      (comul.app A ▷ A) ≫ (α_ (F.obj A) (F.obj A) A).hom ≫ (F.obj A ◁ deriv.app A) +
        (comul.app A ▷ A) ≫ (α_ (F.obj A) (F.obj A) A).hom ≫
          (F.obj A ◁ (β_ (F.obj A) A).hom) ≫ (α_ (F.obj A) A (F.obj A)).inv ≫
          (deriv.app A ▷ F.obj A)
  /-- Chain rule for `∂_A ≫ m_A`. -/
  deriv_m : ∀ A : C,
    deriv.app A ≫ m.app A =
      (comul.app A ▷ A) ≫ (α_ (F.obj A) (F.obj A) A).hom ≫ (m.app A ⊗ₘ deriv.app A) ≫
        deriv.app (F.obj A)
  /-- Symmetry rule `(1 ◁ β_{A, A}) ≫ (∂_A ▷ A) ≫ ∂_A = (∂_A ▷ A) ≫ ∂_A`. -/
  deriv_symm : ∀ A : C,
    (α_ (F.obj A) A A).hom ≫ (F.obj A ◁ (β_ A A).hom) ≫ (α_ (F.obj A) A A).inv ≫
        (deriv.app A ▷ A) ≫ deriv.app A =
      (deriv.app A ▷ A) ≫ deriv.app A

namespace DifferentialModality

section BridgesAndCalculus

variable {C : Type u} [Category.{v} C] [SemiadditiveCategory C] [MonoidalCategory C]
  [SymmetricCategory C] [MonoidalSemiadditive C]

/-- Viewing a `DifferentialModality C` as a `PUnit`-graded differential modality over the trivial
rig `PUnit`. -/
@[reducible] def toGradedPUnit (M : DifferentialModality C) :
    GradedDifferentialModality PUnit.{u₁ + 1} C where
  F _ := M.F
  m _ _ := M.m
  u := M.u
  m_assoc _ _ _ A := by simp [M.m_assoc A]
  m_u_right _ A := by simp [M.m_u_right A]
  m_u_left _ A := by simp [M.m_u_left A]
  comul _ _ := M.comul
  counit := M.counit
  deriv _ := M.deriv
  comul_coassoc _ _ _ A := by simp [M.comul_coassoc A]
  comul_counit_right _ A := by simp [M.comul_counit_right A]
  comul_cocomm _ _ A := by simp [M.comul_cocomm A]
  m_comul _ _ _ A := by simp [M.m_comul A]
  m_counit _ A := by simp [M.m_counit A]
  deriv_u A := by simp [M.deriv_u A]
  deriv_comul _ _ A := by simp [M.deriv_comul A]
  deriv_m _ _ A := by simp [M.deriv_m A]
  deriv_symm _ A := M.deriv_symm A

/-- Extracting a `DifferentialModality C` from a `PUnit`-graded differential modality. -/
def ofGradedPUnit (M : GradedDifferentialModality PUnit.{u₁ + 1} C) : DifferentialModality C where
  F := M.F PUnit.unit
  m := M.m PUnit.unit PUnit.unit
  u := M.u
  comul := M.comul PUnit.unit PUnit.unit
  counit := M.counit
  deriv := M.deriv PUnit.unit
  m_assoc A := by
    have hmul : ∀ x y : PUnit.{u₁ + 1}, x * y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [hmul, eqToHom_refl, id_comp] using M.m_assoc PUnit.unit PUnit.unit PUnit.unit A
  m_u_right A := by
    have h1 : (1 : PUnit.{u₁ + 1}) = PUnit.unit := rfl
    have hmul : ∀ x y : PUnit.{u₁ + 1}, x * y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [hmul, h1, eqToHom_refl] using M.m_u_right PUnit.unit A
  m_u_left A := by
    have h1 : (1 : PUnit.{u₁ + 1}) = PUnit.unit := rfl
    have hmul : ∀ x y : PUnit.{u₁ + 1}, x * y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [hmul, h1, eqToHom_refl] using M.m_u_left PUnit.unit A
  comul_coassoc A := by
    have hadd : ∀ x y : PUnit.{u₁ + 1}, x + y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [hadd, eqToHom_refl, id_comp] using
      M.comul_coassoc PUnit.unit PUnit.unit PUnit.unit A
  comul_counit_right A := by
    have h0 : (0 : PUnit.{u₁ + 1}) = PUnit.unit := rfl
    have hadd : ∀ x y : PUnit.{u₁ + 1}, x + y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [hadd, h0, eqToHom_refl] using M.comul_counit_right PUnit.unit A
  comul_cocomm A := by
    have hadd : ∀ x y : PUnit.{u₁ + 1}, x + y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [hadd, eqToHom_refl, id_comp] using M.comul_cocomm PUnit.unit PUnit.unit A
  m_comul A := by
    have hadd : ∀ x y : PUnit.{u₁ + 1}, x + y = PUnit.unit := fun _ _ ↦ rfl
    have hmul : ∀ x y : PUnit.{u₁ + 1}, x * y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [hadd, hmul, eqToHom_refl, id_comp] using
      M.m_comul PUnit.unit PUnit.unit PUnit.unit A
  m_counit A := by
    have h0 : (0 : PUnit.{u₁ + 1}) = PUnit.unit := rfl
    have hmul : ∀ x y : PUnit.{u₁ + 1}, x * y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [hmul, h0, eqToHom_refl, id_comp] using M.m_counit PUnit.unit A
  deriv_u A := by
    have h0 : (0 : PUnit.{u₁ + 1}) = PUnit.unit := rfl
    have h1 : (1 : PUnit.{u₁ + 1}) = PUnit.unit := rfl
    have hadd : ∀ x y : PUnit.{u₁ + 1}, x + y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [h0, h1, hadd, eqToHom_refl, id_comp] using M.deriv_u A
  deriv_comul A := by
    have h1 : (1 : PUnit.{u₁ + 1}) = PUnit.unit := rfl
    have hadd : ∀ x y : PUnit.{u₁ + 1}, x + y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [h1, hadd, eqToHom_refl, id_comp] using M.deriv_comul PUnit.unit PUnit.unit A
  deriv_m A := by
    have h1 : (1 : PUnit.{u₁ + 1}) = PUnit.unit := rfl
    have hadd : ∀ x y : PUnit.{u₁ + 1}, x + y = PUnit.unit := fun _ _ ↦ rfl
    have hmul : ∀ x y : PUnit.{u₁ + 1}, x * y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [h1, hadd, hmul, eqToHom_refl, id_comp] using M.deriv_m PUnit.unit PUnit.unit A
  deriv_symm A := by
    have h1 : (1 : PUnit.{u₁ + 1}) = PUnit.unit := rfl
    have hadd : ∀ x y : PUnit.{u₁ + 1}, x + y = PUnit.unit := fun _ _ ↦ rfl
    simpa only [h1, hadd] using M.deriv_symm PUnit.unit A

/-- Canonical equivalence between ungraded differential modalities and `PUnit`-graded differential
modalities over the trivial rig `PUnit`. -/
def equivGradedPUnit : DifferentialModality C ≃ GradedDifferentialModality PUnit.{u₁ + 1} C where
  toFun := toGradedPUnit
  invFun := ofGradedPUnit
  left_inv _ := rfl
  right_inv M := by
    cases M with
    | mk toGC comul counit deriv _ _ _ _ _ _ _ _ _ =>
      cases toGC with
      | mk F m u _ _ _ =>
        obtain ⟨F₀, rfl⟩ : ∃ F₀, F = fun _ ↦ F₀ := ⟨F PUnit.unit, funext fun ⟨⟩ ↦ rfl⟩
        obtain ⟨m₀, rfl⟩ : ∃ m₀, m = fun _ _ ↦ m₀ :=
          ⟨m PUnit.unit PUnit.unit, funext fun ⟨⟩ ↦ funext fun ⟨⟩ ↦ rfl⟩
        obtain ⟨c₀, rfl⟩ : ∃ c₀, comul = fun _ _ ↦ c₀ :=
          ⟨comul PUnit.unit PUnit.unit, funext fun ⟨⟩ ↦ funext fun ⟨⟩ ↦ rfl⟩
        obtain ⟨d₀, rfl⟩ : ∃ d₀, deriv = fun _ ↦ d₀ := ⟨deriv PUnit.unit, funext fun ⟨⟩ ↦ rfl⟩
        rfl

/-- Derived left counitality `Δ_A ≫ (ε_A ▷ !A) ≫ λ_{!A} = 𝟙 (!A)` for a `DifferentialModality`. -/
theorem counit_left (M : DifferentialModality C) (A : C) :
    M.comul.app A ≫ (M.counit.app A ▷ M.F.obj A) ≫ (λ_ (M.F.obj A)).hom = 𝟙 (M.F.obj A) := by
  simpa using (toGradedPUnit.{v, u, 0} M).comul_counit_left PUnit.unit A

/-- Canonical `PUnit`-filtered differential modality associated to an ungraded
`DifferentialModality C`. -/
def toFilteredPUnit (M : DifferentialModality C) :
    FilteredDifferentialModality PUnit.{u₁ + 1} C where
  toGradedDifferentialModality := M.toGradedPUnit
  t _ := 𝟙 M.F
  t_refl _ := rfl
  t_trans _ _ := comp_id _
  t_comul _ _ := by simp
  t_m _ _ := by
    ext A
    simp
  t_deriv _ := by simp

/-! ### 4. Higher-order deriving transformations and iterated comultiplication -/

/-- Recursive `n`-th higher deriving transformation `∂^n_A : !A ⊗ tensorPowObj A n ⟶ !A`, with
`∂^0_A = (ρ_{!A}).hom` and `∂^{n+1}_A = α⁻¹ ≫ (∂^n_A ▷ A) ≫ ∂_A`. -/
def higherDeriving (M : DifferentialModality C) :
    ∀ (n : ℕ) (A : C), M.F.obj A ⊗ tensorPowObj A n ⟶ M.F.obj A
  | 0, A => (ρ_ (M.F.obj A)).hom
  | n + 1, A =>
    (α_ (M.F.obj A) (tensorPowObj A n) A).inv ≫ (higherDeriving M n A ▷ A) ≫ M.deriv.app A

@[simp, grind =]
theorem higherDeriving_zero (M : DifferentialModality C) (A : C) :
    M.higherDeriving 0 A = (ρ_ (M.F.obj A)).hom :=
  rfl

@[simp, grind =]
theorem higherDeriving_succ (M : DifferentialModality C) (n : ℕ) (A : C) :
    M.higherDeriving (n + 1) A =
      (α_ (M.F.obj A) (tensorPowObj A n) A).inv ≫ (M.higherDeriving n A ▷ A) ≫ M.deriv.app A :=
  rfl

/-- Explicit simplification of `∂^1_A : !A ⊗ (𝟙_ C ⊗ A) ⟶ !A` via the left unitor. -/
theorem higherDeriving_one (M : DifferentialModality C) (A : C) :
    M.higherDeriving 1 A = (M.F.obj A ◁ (λ_ A).hom) ≫ M.deriv.app A := by
  change (α_ (M.F.obj A) (𝟙_ C) A).inv ≫ ((ρ_ (M.F.obj A)).hom ▷ A) ≫ M.deriv.app A =
    (M.F.obj A ◁ (λ_ A).hom) ≫ M.deriv.app A
  rw [triangle_assoc_comp_right_assoc]

/-- Naturality of `∂^n` with respect to any morphism `f : A ⟶ B`. -/
@[reassoc]
theorem higherDeriving_naturality (M : DifferentialModality C) :
    ∀ (n : ℕ) {A B : C} (f : A ⟶ B),
      (M.F.map f ⊗ₘ tensorPowMap f n) ≫ M.higherDeriving n B =
        M.higherDeriving n A ≫ M.F.map f
  | 0, A, B, f => by
    change (M.F.map f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (M.F.obj B)).hom =
      (ρ_ (M.F.obj A)).hom ≫ M.F.map f
    rw [tensorHom_id, rightUnitor_naturality]
  | n + 1, A, B, f => by
    change (M.F.map f ⊗ₘ (tensorPowMap f n ⊗ₘ f)) ≫
        ((α_ (M.F.obj B) (tensorPowObj B n) B).inv ≫ (M.higherDeriving n B ▷ B) ≫ M.deriv.app B) =
      ((α_ (M.F.obj A) (tensorPowObj A n) A).inv ≫ (M.higherDeriving n A ▷ A) ≫ M.deriv.app A) ≫
        M.F.map f
    rw [associator_inv_naturality_assoc]
    simp only [assoc]
    congr 1
    have hd := M.deriv.naturality f
    simp only [Functor.id_map] at hd
    calc ((M.F.map f ⊗ₘ tensorPowMap f n) ⊗ₘ f) ≫ (M.higherDeriving n B ▷ B) ≫ M.deriv.app B
        = (((M.F.map f ⊗ₘ tensorPowMap f n) ≫ M.higherDeriving n B) ⊗ₘ (f ≫ 𝟙 B)) ≫
            M.deriv.app B := by
          rw [← assoc, ← tensorHom_id, tensorHom_comp_tensorHom]
      _ = ((M.higherDeriving n A ≫ M.F.map f) ⊗ₘ (𝟙 A ≫ f)) ≫ M.deriv.app B := by
          rw [higherDeriving_naturality M n f, comp_id, id_comp]
      _ = (M.higherDeriving n A ▷ A) ≫ (M.F.map f ⊗ₘ f) ≫ M.deriv.app B := by
          rw [← tensorHom_comp_tensorHom, tensorHom_id, assoc]
      _ = (M.higherDeriving n A ▷ A) ≫ M.deriv.app A ≫ M.F.map f := by
          rw [hd]

/-- `∂^n` packaged as a natural transformation from `functorTensorObj M.F (tensorPowObj · n)` to
`M.F`. -/
def higherDerivingNatTrans (M : DifferentialModality C) (n : ℕ) :
    functorTensorObj M.F
      { obj := fun A ↦ tensorPowObj A n
        map := fun f ↦ tensorPowMap f n
        map_id := fun A ↦ tensorPowMap_id A n
        map_comp := fun f g ↦ tensorPowMap_comp f g n } ⟶ M.F where
  app A := M.higherDeriving n A
  naturality _ _ f := M.higherDeriving_naturality n f

@[simp]
theorem higherDerivingNatTrans_app (M : DifferentialModality C) (n : ℕ) (A : C) :
    (M.higherDerivingNatTrans n).app A = M.higherDeriving n A :=
  rfl

/-- Addition law `∂^{k + l} = (1 ◁ iso_{k, l}) ≫ α⁻¹ ≫ (∂^k ▷ A^{\otimes l}) ≫ ∂^l` in any
symmetric monoidal semiadditive category. -/
theorem higherDeriving_add (M : DifferentialModality C) (A : C) (k : ℕ) :
    ∀ l : ℕ,
      M.higherDeriving (k + l) A =
        (M.F.obj A ◁ (tensorPowAddIso A k l).hom) ≫
          (α_ (M.F.obj A) (tensorPowObj A k) (tensorPowObj A l)).inv ≫
          (M.higherDeriving k A ▷ tensorPowObj A l) ≫
          M.higherDeriving l A
  | 0 => by
    simp only [Nat.add_zero, tensorPowAddIso_zero, Iso.symm_hom, tensorPowObj_zero,
      higherDeriving_zero]
    rw [rightUnitor_naturality, whiskerLeft_rightUnitor_inv_assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc]
  | l + 1 => by
    have ih := M.higherDeriving_add A k l
    change (α_ (M.F.obj A) (tensorPowObj A (k + l)) A).inv ≫
        (M.higherDeriving (k + l) A ▷ A) ≫ M.deriv.app A =
      (M.F.obj A ◁ (((tensorPowAddIso A k l).hom ⊗ₘ 𝟙 A) ≫
          (α_ (tensorPowObj A k) (tensorPowObj A l) A).hom)) ≫
        (α_ (M.F.obj A) (tensorPowObj A k) (tensorPowObj A l ⊗ A)).inv ≫
        (M.higherDeriving k A ▷ (tensorPowObj A l ⊗ A)) ≫
        ((α_ (M.F.obj A) (tensorPowObj A l) A).inv ≫ (M.higherDeriving l A ▷ A) ≫ M.deriv.app A)
    rw [ih]
    simp only [tensorHom_id, comp_whiskerRight, assoc]
    have hnat1 :
        (α_ (M.F.obj A) (tensorPowObj A (k + l)) A).inv ≫
          ((M.F.obj A ◁ (tensorPowAddIso A k l).hom) ▷ A) =
        (M.F.obj A ◁ ((tensorPowAddIso A k l).hom ▷ A)) ≫
          (α_ (M.F.obj A) (tensorPowObj A k ⊗ tensorPowObj A l) A).inv := by
      simp
    rw [reassoc_of% hnat1, whiskerLeft_comp, assoc]
    congr 1
    rw [← pentagon_hom_inv_inv_inv_inv_assoc]
    congr 1
    congr 1
    have hnat2 :
        (α_ (M.F.obj A ⊗ tensorPowObj A k) (tensorPowObj A l) A).inv ≫
          ((M.higherDeriving k A ▷ tensorPowObj A l) ▷ A) =
        (M.higherDeriving k A ▷ (tensorPowObj A l ⊗ A)) ≫
          (α_ (M.F.obj A) (tensorPowObj A l) A).inv := by
      simp
    rw [← reassoc_of% hnat2]

private lemma higherDeriving_congr_deg (M : DifferentialModality C) (A : C)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    M.higherDeriving m₁ A =
      eqToHom (congrArg (fun m ↦ M.F.obj A ⊗ tensorPowObj A m) h) ≫ M.higherDeriving m₂ A := by
  cases h
  simp

/-- Left-step recursion `∂^{k + 1} = (1 ◁ iso_{1, k}) ≫ α⁻¹ ≫ (∂^1 ▷ A^{\otimes k}) ≫ ∂^k`. -/
theorem higherDeriving_succ_left (M : DifferentialModality C) (A : C) (k : ℕ) :
    M.higherDeriving (k + 1) A =
      eqToHom (congrArg (fun m ↦ M.F.obj A ⊗ tensorPowObj A m) (Nat.add_comm k 1)) ≫
        (M.F.obj A ◁ (tensorPowAddIso A 1 k).hom) ≫
        (α_ (M.F.obj A) (tensorPowObj A 1) (tensorPowObj A k)).inv ≫
        (M.higherDeriving 1 A ▷ tensorPowObj A k) ≫
        M.higherDeriving k A := by
  rw [higherDeriving_congr_deg M A (Nat.add_comm k 1), M.higherDeriving_add A 1 k]

/-- Constant rule `∂_A ≫ ε_A = 0`, valid in every symmetric monoidal semiadditive category without
additive cancellation. -/
@[reassoc, simp]
theorem deriv_counit (M : DifferentialModality C) (A : C) :
    M.deriv.app A ≫ M.counit.app A = 0 := by
  have hc : M.F.map (0 : A ⟶ A) ≫ M.counit.app A = M.counit.app A :=
    (M.counit.naturality (0 : A ⟶ A)).trans (comp_id _)
  have hd := M.deriv.naturality (0 : A ⟶ A)
  simp only [Functor.id_map] at hd
  calc M.deriv.app A ≫ M.counit.app A
      = M.deriv.app A ≫ M.F.map (0 : A ⟶ A) ≫ M.counit.app A := by rw [hc]
    _ = (M.F.map (0 : A ⟶ A) ⊗ₘ (0 : A ⟶ A)) ≫ M.deriv.app A ≫ M.counit.app A := by
        rw [← assoc, ← hd, assoc]
    _ = 0 := by
        rw [MonoidalSemiadditive.tensor_zero, SemiadditiveCategory.zero_comp]

/-- Second-order linear rule `∂^2_A ≫ u_A = 0`. -/
@[reassoc]
theorem higherDeriving_two_u (M : DifferentialModality C) (A : C) :
    M.higherDeriving 2 A ≫ M.u.app A = 0 := by
  change ((α_ (M.F.obj A) (tensorPowObj A 1) A).inv ≫ (M.higherDeriving 1 A ▷ A) ≫ M.deriv.app A) ≫
      M.u.app A = 0
  rw [assoc, assoc, M.deriv_u A, ← assoc (M.higherDeriving 1 A ▷ A),
    ← comp_whiskerRight]
  have hd1 : M.higherDeriving 1 A ≫ M.counit.app A = 0 :=
    (congrArg (· ≫ M.counit.app A) (M.higherDeriving_one A)).trans (by
      change ((M.F.obj A ◁ (λ_ A).hom) ≫ M.deriv.app A) ≫ M.counit.app A = 0
      rw [assoc, M.deriv_counit, SemiadditiveCategory.comp_zero])
  rw [hd1, MonoidalSemiadditive.zero_whiskerRight, SemiadditiveCategory.zero_comp,
    SemiadditiveCategory.comp_zero]

private lemma whiskerLeft_tensorExtractLast_last (M : DifferentialModality C) (A : C) (m : ℕ) :
    (M.F.obj A ◁ (tensorExtractLast (Fin.last m) (fun _ : Fin (m + 1) ↦ A)).hom) ≫
      M.higherDeriving (m + 1) A = M.higherDeriving (m + 1) A := by
  have hid : (tensorExtractLast (Fin.last m) (fun _ : Fin (m + 1) ↦ A)).hom =
      𝟙 (tensorPowObj A (m + 1)) :=
    (tensorExtractLast_last (fun _ : Fin (m + 1) ↦ A)).trans (eqToHom_refl _ _)
  exact (congrArg (fun f ↦ (M.F.obj A ◁ f) ≫ M.higherDeriving (m + 1) A) hid).trans
    ((congrArg (· ≫ M.higherDeriving (m + 1) A) (whiskerLeft_id (M.F.obj A) _)).trans
      (id_comp _))

/-- Invariance of `∂^{n + 1}_A` under extracting any tensor factor `i : Fin (n + 1)` to the
rightmost slot. -/
@[reassoc]
theorem higherDeriving_tensorExtractLast (M : DifferentialModality C) (A : C) :
    ∀ {n : ℕ} (i : Fin (n + 1)),
      (M.F.obj A ◁ (tensorExtractLast i (fun _ : Fin (n + 1) ↦ A)).hom) ≫
        M.higherDeriving (n + 1) A = M.higherDeriving (n + 1) A
  | 0, i => by
    obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
    exact whiskerLeft_tensorExtractLast_last M A 0
  | n + 1, i => by
    refine i.lastCases (whiskerLeft_tensorExtractLast_last M A (n + 1)) (fun j ↦ ?_)
    have hex :
        (tensorExtractLast j.castSucc (fun _ : Fin (n + 2) ↦ A)).hom =
          ((tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom ▷ A) ≫
            (α_ (tensorPowObj A n) A A).hom ≫
            (tensorPowObj A n ◁ (β_ A A).hom) ≫
            (α_ (tensorPowObj A n) A A).inv := by
      have hunf : tensorExtractLast j.castSucc (fun _ : Fin (n + 2) ↦ A) =
          (j.castSucc).lastCases _ _ := rfl
      rw [hunf, Fin.lastCases_castSucc]
      change ((tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom ⊗ₘ 𝟙 A) ≫
          (α_ (tensorPowObj A n) A A).hom ≫
          (tensorPowObj A n ◁ (β_ A A).hom) ≫
          (α_ (tensorPowObj A n) A A).inv ≫
          (eqToHom rfl ⊗ₘ 𝟙 A) = _
      rw [tensorHom_id, eqToHom_refl, id_tensorHom_id, comp_id]
    refine (congrArg (fun f ↦ (M.F.obj A ◁ f) ≫ M.higherDeriving (n + 2) A) hex).trans ?_
    change (M.F.obj A ◁
          (((tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom ▷ A) ≫
            (α_ (tensorPowObj A n) A A).hom ≫
            (tensorPowObj A n ◁ (β_ A A).hom) ≫
            (α_ (tensorPowObj A n) A A).inv)) ≫
        ((α_ (M.F.obj A) (tensorPowObj A n ⊗ A) A).inv ≫
          (((α_ (M.F.obj A) (tensorPowObj A n) A).inv ≫
              (M.higherDeriving n A ▷ A) ≫ M.deriv.app A) ▷ A) ≫
          M.deriv.app A) =
      (α_ (M.F.obj A) (tensorPowObj A (n + 1)) A).inv ≫
        (M.higherDeriving (n + 1) A ▷ A) ≫ M.deriv.app A
    rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp]
    simp only [comp_whiskerRight, assoc]
    have hswap :
        (M.F.obj A ◁ (α_ (tensorPowObj A n) A A).hom) ≫
          (M.F.obj A ◁ (tensorPowObj A n ◁ (β_ A A).hom)) ≫
          (M.F.obj A ◁ (α_ (tensorPowObj A n) A A).inv) ≫
          (α_ (M.F.obj A) (tensorPowObj A n ⊗ A) A).inv ≫
          ((α_ (M.F.obj A) (tensorPowObj A n) A).inv ▷ A) ≫
          ((M.higherDeriving n A ▷ A) ▷ A) ≫
          (M.deriv.app A ▷ A) ≫ M.deriv.app A =
        (α_ (M.F.obj A) (tensorPowObj A n ⊗ A) A).inv ≫
          ((α_ (M.F.obj A) (tensorPowObj A n) A).inv ▷ A) ≫
          ((M.higherDeriving n A ▷ A) ▷ A) ≫
          (M.deriv.app A ▷ A) ≫ M.deriv.app A := by
      rw [pentagon_inv_assoc]
      have hnat1 :
          (M.F.obj A ◁ (tensorPowObj A n ◁ (β_ A A).hom)) ≫
            (α_ (M.F.obj A) (tensorPowObj A n) (A ⊗ A)).inv =
          (α_ (M.F.obj A) (tensorPowObj A n) (A ⊗ A)).inv ≫
            ((M.F.obj A ⊗ tensorPowObj A n) ◁ (β_ A A).hom) := by
        simp
      rw [reassoc_of% hnat1]
      have hnat2 :
          (α_ (M.F.obj A ⊗ tensorPowObj A n) A A).inv ≫ ((M.higherDeriving n A ▷ A) ▷ A) =
            (M.higherDeriving n A ▷ (A ⊗ A)) ≫ (α_ (M.F.obj A) A A).inv := by
        simp
      rw [reassoc_of% hnat2]
      rw [whisker_exchange_assoc (M.higherDeriving n A) (β_ A A).hom]
      have hsymm_tail :
          (M.F.obj A ◁ (β_ A A).hom) ≫ (α_ (M.F.obj A) A A).inv ≫
            (M.deriv.app A ▷ A) ≫ M.deriv.app A =
          (α_ (M.F.obj A) A A).inv ≫ (M.deriv.app A ▷ A) ≫ M.deriv.app A := by
        rw [← Iso.inv_hom_id_assoc (α_ (M.F.obj A) A A) ((M.F.obj A ◁ (β_ A A).hom) ≫ _),
          M.deriv_symm A]
      rw [hsymm_tail, ← reassoc_of% hnat2, pentagon_hom_inv_inv_inv_inv_assoc]
    rw [hswap]
    have hnat0 :
        (M.F.obj A ◁ ((tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom ▷ A)) ≫
          (α_ (M.F.obj A) (tensorPowObj A n ⊗ A) A).inv =
        (α_ (M.F.obj A) (tensorPowObj A (n + 1)) A).inv ≫
          ((M.F.obj A ◁ (tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom) ▷ A) := by
      simp
    rw [reassoc_of% hnat0]
    congr 1
    have ih := M.higherDeriving_tensorExtractLast A j
    have ih_w :
        ((M.F.obj A ◁ (tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom) ▷ A) ≫
          ((α_ (M.F.obj A) (tensorPowObj A n) A).inv ▷ A) ≫
          ((M.higherDeriving n A ▷ A) ▷ A) ≫
          (M.deriv.app A ▷ A) =
        M.higherDeriving (n + 1) A ▷ A := by
      refine Eq.trans ?_ (congrArg (fun g ↦ g ▷ A) ih)
      change _ = (((M.F.obj A ◁ (tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom) ≫
          ((α_ (M.F.obj A) (tensorPowObj A n) A).inv ≫
            (M.higherDeriving n A ▷ A) ≫ M.deriv.app A)) ▷ A)
      simp only [comp_whiskerRight]
    rw [reassoc_of% ih_w]

/-- Higher-order symmetry (interchange) rule: `(1_{!A} ◁ permBraidingPow σ A) ≫ ∂^n_A = ∂^n_A` for
every permutation `σ : Equiv.Perm (Fin n)`. -/
@[reassoc, simp]
theorem higherDeriving_permBraidingPow (M : DifferentialModality C) (A : C) :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)),
      (M.F.obj A ◁ permBraidingPow σ A) ≫ M.higherDeriving n A = M.higherDeriving n A
  | 0, σ => by
    change (M.F.obj A ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ (M.F.obj A)).hom = (ρ_ (M.F.obj A)).hom
    rw [whiskerLeft_id, id_comp]
  | n + 1, σ => by
    have hpb :
        permBraidingPow σ A =
          (tensorExtractLast (σ.symm (Fin.last n)) (fun _ : Fin (n + 1) ↦ A)).hom ≫
            (permBraidingPow (permRestrictLast σ) A ▷ A) := by
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (comp_id _))
      change ((tensorExtractLast (σ.symm (Fin.last n)) (fun _ : Fin (n + 1) ↦ A)).hom ≫
          (permBraidingPow (permRestrictLast σ) A ⊗ₘ 𝟙 A) ≫ eqToHom rfl) = _
      rw [tensorHom_id]
      exact congrArg₂ CategoryStruct.comp rfl
        (congrArg₂ CategoryStruct.comp rfl (eqToHom_refl _ _))
    refine (congrArg (fun f ↦ (M.F.obj A ◁ f) ≫ M.higherDeriving (n + 1) A) hpb).trans ?_
    change (M.F.obj A ◁
          ((tensorExtractLast (σ.symm (Fin.last n)) (fun _ : Fin (n + 1) ↦ A)).hom ≫
            (permBraidingPow (permRestrictLast σ) A ▷ A))) ≫
        ((α_ (M.F.obj A) (tensorPowObj A n) A).inv ≫
          (M.higherDeriving n A ▷ A) ≫ M.deriv.app A) =
      M.higherDeriving (n + 1) A
    rw [whiskerLeft_comp, assoc]
    have hnat :
        (M.F.obj A ◁ (permBraidingPow (permRestrictLast σ) A ▷ A)) ≫
          (α_ (M.F.obj A) (tensorPowObj A n) A).inv =
        (α_ (M.F.obj A) (tensorPowObj A n) A).inv ≫
          ((M.F.obj A ◁ permBraidingPow (permRestrictLast σ) A) ▷ A) := by
      simp
    rw [reassoc_of% hnat, ← comp_whiskerRight_assoc,
      M.higherDeriving_permBraidingPow A (permRestrictLast σ)]
    exact M.higherDeriving_tensorExtractLast A (σ.symm (Fin.last n))

/-- Recursive `n`-fold iterated comultiplication `Δ^n_A : !A ⟶ tensorPowObj (!A) n`, with
`Δ^0_A = ε_A` and `Δ^{n+1}_A = Δ_A ≫ (Δ^n_A ▷ !A)`. -/
def iteratedComul (M : DifferentialModality C) :
    ∀ (n : ℕ) (A : C), M.F.obj A ⟶ tensorPowObj (M.F.obj A) n
  | 0, A => M.counit.app A
  | n + 1, A => M.comul.app A ≫ (iteratedComul M n A ▷ M.F.obj A)

@[simp, grind =]
theorem iteratedComul_zero (M : DifferentialModality C) (A : C) :
    M.iteratedComul 0 A = M.counit.app A :=
  rfl

@[simp, grind =]
theorem iteratedComul_succ (M : DifferentialModality C) (n : ℕ) (A : C) :
    M.iteratedComul (n + 1) A = M.comul.app A ≫ (M.iteratedComul n A ▷ M.F.obj A) :=
  rfl

/-- At `n = 1`, `Δ^1_A : !A ⟶ 𝟙_ C ⊗ !A` coincides with `(λ_{!A}).inv`. -/
theorem iteratedComul_one (M : DifferentialModality C) (A : C) :
    M.iteratedComul 1 A = (λ_ (M.F.obj A)).inv := by
  change M.comul.app A ≫ (M.counit.app A ▷ M.F.obj A) = (λ_ (M.F.obj A)).inv
  rw [← cancel_mono (λ_ (M.F.obj A)).hom, Iso.inv_hom_id, assoc, M.counit_left A]

/-- Naturality of `Δ^n` with respect to any morphism `f : A ⟶ B`. -/
@[reassoc]
theorem iteratedComul_naturality (M : DifferentialModality C) :
    ∀ (n : ℕ) {A B : C} (f : A ⟶ B),
      M.F.map f ≫ M.iteratedComul n B =
        M.iteratedComul n A ≫ tensorPowMap (M.F.map f) n
  | 0, A, B, f => by
    change M.F.map f ≫ M.counit.app B = M.counit.app A ≫ 𝟙 (𝟙_ C)
    simp
  | n + 1, A, B, f => by
    change M.F.map f ≫ (M.comul.app B ≫ (M.iteratedComul n B ▷ M.F.obj B)) =
      (M.comul.app A ≫ (M.iteratedComul n A ▷ M.F.obj A)) ≫
        (tensorPowMap (M.F.map f) n ⊗ₘ M.F.map f)
    have hc : M.F.map f ≫ M.comul.app B = M.comul.app A ≫ (M.F.map f ⊗ₘ M.F.map f) :=
      M.comul.naturality f
    rw [← assoc, hc, assoc, assoc]
    congr 1
    calc (M.F.map f ⊗ₘ M.F.map f) ≫ (M.iteratedComul n B ▷ M.F.obj B)
        = (M.F.map f ≫ M.iteratedComul n B) ⊗ₘ (M.F.map f ≫ 𝟙 (M.F.obj B)) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom]
      _ = (M.iteratedComul n A ≫ tensorPowMap (M.F.map f) n) ⊗ₘ (𝟙 (M.F.obj A) ≫ M.F.map f) := by
          rw [M.iteratedComul_naturality n f, comp_id, id_comp]
      _ = (M.iteratedComul n A ▷ M.F.obj A) ≫ (tensorPowMap (M.F.map f) n ⊗ₘ M.F.map f) := by
          rw [← tensorHom_comp_tensorHom, tensorHom_id]

/-- Right-recursive characterization `Δ^{n + 2}_A = Δ^{n + 1}_A ≫ (1 ◁ Δ_A) ≫ α⁻¹` for every
`n : ℕ`. -/
theorem iteratedComul_succ_right (M : DifferentialModality C) (n : ℕ) (A : C) :
    M.iteratedComul (n + 2) A =
      M.iteratedComul (n + 1) A ≫
        (tensorPowObj (M.F.obj A) n ◁ M.comul.app A) ≫
        (α_ (tensorPowObj (M.F.obj A) n) (M.F.obj A) (M.F.obj A)).inv := by
  change M.comul.app A ≫ ((M.comul.app A ≫ (M.iteratedComul n A ▷ M.F.obj A)) ▷ M.F.obj A) =
    (M.comul.app A ≫ (M.iteratedComul n A ▷ M.F.obj A)) ≫
      (tensorPowObj (M.F.obj A) n ◁ M.comul.app A) ≫
      (α_ (tensorPowObj (M.F.obj A) n) (M.F.obj A) (M.F.obj A)).inv
  have hnat :
      (M.iteratedComul n A ▷ (M.F.obj A ⊗ M.F.obj A)) ≫
        (α_ (tensorPowObj (M.F.obj A) n) (M.F.obj A) (M.F.obj A)).inv =
      (α_ (M.F.obj A) (M.F.obj A) (M.F.obj A)).inv ≫
        ((M.iteratedComul n A ▷ M.F.obj A) ▷ M.F.obj A) := by
    simp
  symm
  rw [assoc, ← whisker_exchange_assoc, hnat, ← assoc (M.comul.app A), ← M.comul_coassoc A]
  simp only [assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

end BridgesAndCalculus

end DifferentialModality

/-! ### 5. The relational multiset differential modality -/

namespace RelCat

section MultisetModality

private lemma multiset_rel_comp {α β γ : Type u} (r : α → β → Prop) (s : β → γ → Prop)
    {M : Multiset α} {P : Multiset γ} :
    Multiset.Rel (fun x z ↦ ∃ y, r x y ∧ s y z) M P ↔
      ∃ N : Multiset β, Multiset.Rel r M N ∧ Multiset.Rel s N P := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0, .zero, .zero⟩
    | cons hxz _ ih =>
      rcases hxz with ⟨y, hxy, hyz⟩
      rcases ih with ⟨N, h1, h2⟩
      exact ⟨y ::ₘ N, .cons hxy h1, .cons hyz h2⟩
  · rintro ⟨N, h1, h2⟩
    induction N using Multiset.induction_on generalizing M P with
    | empty =>
      rw [Multiset.rel_zero_right.mp h1, Multiset.rel_zero_left.mp h2]
      exact .zero
    | cons y N ih =>
      rcases Multiset.rel_cons_right.mp h1 with ⟨x, M', hxy, hM', rfl⟩
      rcases Multiset.rel_cons_left.mp h2 with ⟨z, P', hyz, hP', rfl⟩
      exact .cons ⟨y, hxy, hyz⟩ (ih hM' hP')

private lemma multiset_rel_singleton_right {α β : Type u} (r : α → β → Prop)
    {M : Multiset α} {y : β} :
    Multiset.Rel r M (y ::ₘ 0) ↔ ∃ x, r x y ∧ M = x ::ₘ 0 := by
  rw [Multiset.rel_cons_right]
  constructor
  · rintro ⟨x, M', hxy, h0, rfl⟩
    rw [Multiset.rel_zero_right.mp h0]
    exact ⟨x, hxy, rfl⟩
  · rintro ⟨x, hxy, rfl⟩
    exact ⟨x, 0, hxy, .zero, rfl⟩

private lemma multiset_rel_join_right {α β : Type u} (r : α → β → Prop) :
    ∀ {NN : Multiset (Multiset β)} {M : Multiset α},
      Multiset.Rel r M NN.join →
        ∃ MM : Multiset (Multiset α), M = MM.join ∧ Multiset.Rel (Multiset.Rel r) MM NN := by
  intro NN
  induction NN using Multiset.induction_on with
  | empty =>
    intro M h
    simp only [Multiset.join_zero, Multiset.rel_zero_right] at h
    exact ⟨0, h, .zero⟩
  | cons n₀ NN ih =>
    intro M h
    rw [Multiset.join_cons, Multiset.rel_add_right] at h
    rcases h with ⟨m₀, m', hm₀, hm', rfl⟩
    rcases ih hm' with ⟨MM', rfl, hMM'⟩
    exact ⟨m₀ ::ₘ MM', (Multiset.join_cons m₀ MM').symm, .cons hm₀ hMM'⟩

private lemma multiset_rel_graph {α β : Type u} (g : β → α) {s : Multiset α} {t : Multiset β} :
    Multiset.Rel (fun a b ↦ a = g b) s t ↔ s = t.map g := by
  induction t using Multiset.induction_on generalizing s with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.map_cons, Multiset.rel_cons_right]
    constructor
    · rintro ⟨a, s', rfl, hs', rfl⟩
      rw [ih.mp hs']
    · intro h
      subst h
      exact ⟨g b, t.map g, rfl, ih.mpr rfl, rfl⟩

private lemma multiset_join_map_join {α : Type u} (NNN : Multiset (Multiset (Multiset α))) :
    (NNN.map Multiset.join).join = NNN.join.join := by
  induction NNN using Multiset.induction_on with
  | empty => rfl
  | cons NN NNN ih => simp [ih]

private lemma multiset_join_map_singleton {α : Type u} (M : Multiset α) :
    (M.map (fun x : α ↦ x ::ₘ (0 : Multiset α))).join = M := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons x M ih =>
    rw [Multiset.map_cons, Multiset.join_cons, ih, Multiset.cons_zero, Multiset.singleton_add]

/-- Finite-multiset endofunctor on `RelCat.{u}`, acting on objects by `Multiset` and on binary
relations by `Multiset.Rel`. -/
@[reducible] def multisetFunctor : RelCat.{u} ⥤ RelCat.{u} where
  obj X := Multiset (@id (Type u) X)
  map f := .ofRel { p | Multiset.Rel (fun x y ↦ (x, y) ∈ f.rel) p.1 p.2 }
  map_id _ := Hom.ext _ _ <| Set.ext fun ⟨_, _⟩ ↦ Multiset.rel_eq
  map_comp f g := by
    refine Hom.ext _ _ <| Set.ext fun ⟨M, P⟩ ↦ ?_
    change Multiset.Rel (fun x z ↦ ∃ y, (x, y) ∈ f.rel ∧ (y, z) ∈ g.rel) M P ↔
      ∃ N, Multiset.Rel (fun x y ↦ (x, y) ∈ f.rel) M N ∧
        Multiset.Rel (fun y z ↦ (y, z) ∈ g.rel) N P
    exact multiset_rel_comp (fun x y ↦ (x, y) ∈ f.rel) (fun y z ↦ (y, z) ∈ g.rel)

open scoped RelCatProdMonoidal in
/-- Canonical multiset differential modality `(Multiset, m, u, Δ, ε, ∂)` on `RelCat.{u}` equipped
with union addition and Cartesian-product tensor. -/
def multisetDifferentialModality : DifferentialModality RelCat.{u} where
  F := multisetFunctor
  m :=
    { app := fun X ↦ .ofRel { p |
        (p.1 : Multiset (@id (Type u) X)) =
          (p.2 : Multiset (Multiset (@id (Type u) X))).join }
      naturality := fun X Y f ↦ Hom.ext _ _ <| Set.ext fun ⟨M, NN⟩ ↦ by
        let α := @id (Type u) X
        let β := @id (Type u) Y
        change (∃ M' : Multiset β,
            Multiset.Rel (fun x y ↦ (x, y) ∈ f.rel) (M : Multiset α) M' ∧
            M' = (NN : Multiset (Multiset β)).join) ↔
          ∃ MM : Multiset (Multiset α),
            (M : Multiset α) = MM.join ∧
            Multiset.Rel (Multiset.Rel fun x y ↦ (x, y) ∈ f.rel) MM NN
        constructor
        · rintro ⟨_, hrel, rfl⟩
          exact multiset_rel_join_right _ hrel
        · rintro ⟨MM, hM, hMM⟩
          rw [hM]
          exact ⟨(NN : Multiset (Multiset β)).join, Multiset.rel_join hMM, rfl⟩ }
  u :=
    { app := fun X ↦ .ofRel { p |
        (show Multiset (@id (Type u) X) from p.1) =
          (show @id (Type u) X from p.2) ::ₘ (0 : Multiset (@id (Type u) X)) }
      naturality := fun X Y f ↦ Hom.ext _ _ <| Set.ext fun ⟨M, y⟩ ↦ by
        let α := @id (Type u) X
        let β := @id (Type u) Y
        change (∃ M' : Multiset β,
            Multiset.Rel (fun a b ↦ (a, b) ∈ f.rel) (show Multiset α from M) M' ∧
            M' = (show β from y) ::ₘ (0 : Multiset β)) ↔
          ∃ x : α, (show Multiset α from M) = x ::ₘ (0 : Multiset α) ∧ (x, y) ∈ f.rel
        constructor
        · rintro ⟨_, hrel, rfl⟩
          rcases (multiset_rel_singleton_right _).mp hrel with ⟨x, hxy, hM⟩
          exact ⟨x, hM, hxy⟩
        · rintro ⟨x, hM, hxy⟩
          rw [hM]
          exact ⟨(show β from y) ::ₘ (0 : Multiset β),
            (multiset_rel_singleton_right _).mpr ⟨x, hxy, rfl⟩, rfl⟩ }
  comul :=
    { app := fun X ↦ .ofRel { p |
        (show Multiset (@id (Type u) X) from p.1) =
          (show Multiset (@id (Type u) X) from p.2.1) +
            (show Multiset (@id (Type u) X) from p.2.2) }
      naturality := fun X Y f ↦ Hom.ext _ _ <| Set.ext fun ⟨M, ⟨N₁, N₂⟩⟩ ↦ by
        let α := @id (Type u) X
        let β := @id (Type u) Y
        change (∃ M' : Multiset β,
            Multiset.Rel (fun a b ↦ (a, b) ∈ f.rel) (show Multiset α from M) M' ∧
            M' = (show Multiset β from N₁) + (show Multiset β from N₂)) ↔
          ∃ P : Multiset α × Multiset α, (show Multiset α from M) = P.1 + P.2 ∧
            (Multiset.Rel (fun a b ↦ (a, b) ∈ f.rel) P.1 N₁ ∧
              Multiset.Rel (fun a b ↦ (a, b) ∈ f.rel) P.2 N₂)
        constructor
        · rintro ⟨_, hrel, rfl⟩
          rcases Multiset.rel_add_right.mp hrel with ⟨M₁, M₂, h1, h2, hM⟩
          exact ⟨(M₁, M₂), hM, h1, h2⟩
        · rintro ⟨⟨M₁, M₂⟩, hM, h1, h2⟩
          rw [hM]
          exact ⟨(show Multiset β from N₁) + (show Multiset β from N₂),
            Multiset.rel_add_right.mpr ⟨M₁, M₂, h1, h2, rfl⟩, rfl⟩ }
  counit :=
    { app := fun X ↦ .ofRel { p |
        (show Multiset (@id (Type u) X) from p.1) = (0 : Multiset (@id (Type u) X)) }
      naturality := fun X Y f ↦ Hom.ext _ _ <| Set.ext fun ⟨M, ⟨⟨⟩⟩⟩ ↦ by
        let α := @id (Type u) X
        let β := @id (Type u) Y
        change (∃ M' : Multiset β,
            Multiset.Rel (fun a b ↦ (a, b) ∈ f.rel) (show Multiset α from M) M' ∧
            M' = (0 : Multiset β)) ↔
          ∃ u : ULift.{u, 0} PUnit, (show Multiset α from M) = 0 ∧ u = ULift.up PUnit.unit
        constructor
        · rintro ⟨_, hrel, rfl⟩
          exact ⟨ULift.up PUnit.unit, Multiset.rel_zero_right.mp hrel, rfl⟩
        · rintro ⟨_, hM, _⟩
          rw [hM]
          exact ⟨(0 : Multiset β), .zero, rfl⟩ }
  deriv :=
    { app := fun X ↦ .ofRel { p |
        (p.1.2 : @id (Type u) X) ::ₘ (p.1.1 : Multiset (@id (Type u) X)) =
          (p.2 : Multiset (@id (Type u) X)) }
      naturality := fun X Y f ↦ Hom.ext _ _ <| Set.ext fun ⟨⟨M, x⟩, N⟩ ↦ by
        let α := @id (Type u) X
        let β := @id (Type u) Y
        change (∃ P : Multiset β × β,
            (Multiset.Rel (fun a b ↦ (a, b) ∈ f.rel) (M : Multiset α) P.1 ∧ (x, P.2) ∈ f.rel) ∧
            P.2 ::ₘ P.1 = (N : Multiset β)) ↔
          ∃ M' : Multiset α, (x : α) ::ₘ (M : Multiset α) = M' ∧
            Multiset.Rel (fun a b ↦ (a, b) ∈ f.rel) M' N
        constructor
        · rintro ⟨⟨N₀, y⟩, ⟨hM, hxy⟩, rfl⟩
          exact ⟨(x : α) ::ₘ M, rfl, .cons hxy hM⟩
        · rintro ⟨_, rfl, hrel⟩
          rcases Multiset.rel_cons_left.mp hrel with ⟨y, N₀, hxy, hM, hN⟩
          exact ⟨(N₀, y), ⟨hM, hxy⟩, hN.symm⟩ }
  m_assoc X := Hom.ext _ _ <| Set.ext fun ⟨(M₀ : Multiset (@id (Type u) X)),
      (NNN₀ : Multiset (Multiset (Multiset (@id (Type u) X))))⟩ ↦ by
    change (∃ NN : Multiset (Multiset (@id (Type u) X)), M₀ = NN.join ∧ NN = NNN₀.join) ↔
      ∃ NN : Multiset (Multiset (@id (Type u) X)),
        M₀ = NN.join ∧ Multiset.Rel (fun P Q : Multiset _ ↦ P = Q.join) NN NNN₀
    exact ⟨fun ⟨_, hM, rfl⟩ ↦ ⟨NNN₀.map Multiset.join,
        hM.trans (multiset_join_map_join NNN₀).symm, (multiset_rel_graph _).mpr rfl⟩,
      fun ⟨NN, hM, hrel⟩ ↦ by
        rw [hM, (multiset_rel_graph _).mp hrel, multiset_join_map_join]
        exact ⟨NNN₀.join, rfl, rfl⟩⟩
  m_u_right X := Hom.ext _ _ <| Set.ext fun ⟨(M₀ : Multiset (@id (Type u) X)),
      (M'₀ : Multiset (@id (Type u) X))⟩ ↦ by
    change (∃ NN : Multiset (Multiset (@id (Type u) X)), M₀ = NN.join ∧
        Multiset.Rel (fun (P : Multiset (@id (Type u) X)) x ↦ P = x ::ₘ 0) NN M'₀) ↔ M₀ = M'₀
    exact ⟨fun ⟨NN, hM, hrel⟩ ↦ by
        rw [hM, (multiset_rel_graph _).mp hrel, multiset_join_map_singleton],
      fun h ↦ by
        rw [h]
        exact ⟨M'₀.map (fun x ↦ x ::ₘ 0), (multiset_join_map_singleton M'₀).symm,
          (multiset_rel_graph _).mpr rfl⟩⟩
  m_u_left X := Hom.ext _ _ <| Set.ext fun ⟨(M₀ : Multiset (@id (Type u) X)),
      (M'₀ : Multiset (@id (Type u) X))⟩ ↦ by
    change (∃ NN : Multiset (Multiset (@id (Type u) X)), M₀ = NN.join ∧ NN = M'₀ ::ₘ 0) ↔ M₀ = M'₀
    exact ⟨fun ⟨_, hM, rfl⟩ ↦ hM.trans ((Multiset.join_cons M'₀ 0).trans (add_zero M'₀)),
      fun h ↦ ⟨M'₀ ::ₘ 0, h.trans ((Multiset.join_cons M'₀ 0).trans (add_zero M'₀)).symm, rfl⟩⟩
  comul_coassoc X := Hom.ext _ _ <| Set.ext fun ⟨(M₀ : Multiset (@id (Type u) X)),
      ⟨(M₁₀ : Multiset (@id (Type u) X)), ⟨(M₂₀ : Multiset (@id (Type u) X)),
        (M₃₀ : Multiset (@id (Type u) X))⟩⟩⟩ ↦ by
    let α := @id (Type u) X
    change (∃ P : Multiset α × Multiset α, M₀ = P.1 + P.2 ∧
        ∃ Q : (Multiset α × Multiset α) × Multiset α, (P.1 = Q.1.1 + Q.1.2 ∧ P.2 = Q.2) ∧
          (Q.1.1, (Q.1.2, Q.2)) = (M₁₀, (M₂₀, M₃₀))) ↔
      ∃ R : Multiset α × Multiset α, M₀ = R.1 + R.2 ∧ (R.1 = M₁₀ ∧ R.2 = M₂₀ + M₃₀)
    constructor
    · rintro ⟨⟨p₁, p₂⟩, hM, ⟨⟨q₁, q₂⟩, q₃⟩, ⟨hp₁, hp₂⟩, heq⟩
      dsimp only at hM hp₁ hp₂ heq
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hq₁, hq₂, hq₃⟩
      exact ⟨(M₁₀, M₂₀ + M₃₀), by rw [hM, hp₁, hp₂, hq₁, hq₂, hq₃, add_assoc], rfl, rfl⟩
    · rintro ⟨⟨r₁, r₂⟩, hM, hr₁, hr₂⟩
      dsimp only at hM hr₁ hr₂
      exact ⟨(M₁₀ + M₂₀, M₃₀), by rw [hM, hr₁, hr₂, add_assoc],
        ((M₁₀, M₂₀), M₃₀), ⟨rfl, rfl⟩, rfl⟩
  comul_counit_right X := Hom.ext _ _ <| Set.ext fun ⟨(M₀ : Multiset (@id (Type u) X)),
      (M'₀ : Multiset (@id (Type u) X))⟩ ↦ by
    let α := @id (Type u) X
    change (∃ P : Multiset α × Multiset α, M₀ = P.1 + P.2 ∧
        ∃ Q : Multiset α × ULift.{u, 0} PUnit, (P.1 = Q.1 ∧ P.2 = 0) ∧ Q.1 = M'₀) ↔ M₀ = M'₀
    exact ⟨fun ⟨⟨_, _⟩, hM, ⟨_, _⟩, ⟨rfl, rfl⟩, rfl⟩ ↦ hM.trans (add_zero M'₀),
      fun h ↦ ⟨(M'₀, 0), h.trans (add_zero M'₀).symm, (M'₀, ULift.up PUnit.unit), ⟨rfl, rfl⟩, rfl⟩⟩
  comul_cocomm X := Hom.ext _ _ <| Set.ext fun ⟨(M₀ : Multiset (@id (Type u) X)),
      ⟨(M₁₀ : Multiset (@id (Type u) X)), (M₂₀ : Multiset (@id (Type u) X))⟩⟩ ↦ by
    let α := @id (Type u) X
    change (∃ P : Multiset α × Multiset α, M₀ = P.1 + P.2 ∧ (P.2, P.1) = (M₁₀, M₂₀)) ↔
      M₀ = M₁₀ + M₂₀
    refine ⟨fun ⟨⟨p₁, p₂⟩, hM, heq⟩ ↦ ?_, fun h ↦ ⟨(M₂₀, M₁₀), h.trans (add_comm M₁₀ M₂₀), rfl⟩⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    exact hM.trans (add_comm p₁ p₂)
  m_comul X := Hom.ext _ _ <| Set.ext fun ⟨(M₀ : Multiset (@id (Type u) X)),
      ⟨(NN₁₀ : Multiset (Multiset (@id (Type u) X))),
        (NN₂₀ : Multiset (Multiset (@id (Type u) X)))⟩⟩ ↦ by
    let α := @id (Type u) X
    change (∃ NN : Multiset (Multiset α), M₀ = NN.join ∧ NN = NN₁₀ + NN₂₀) ↔
      ∃ P : Multiset α × Multiset α, M₀ = P.1 + P.2 ∧ (P.1 = NN₁₀.join ∧ P.2 = NN₂₀.join)
    exact ⟨fun ⟨_, hM, rfl⟩ ↦
        ⟨(NN₁₀.join, NN₂₀.join), hM.trans (Multiset.join_add NN₁₀ NN₂₀), rfl, rfl⟩,
      fun ⟨⟨_, _⟩, hM, rfl, rfl⟩ ↦ ⟨NN₁₀ + NN₂₀, hM.trans (Multiset.join_add NN₁₀ NN₂₀).symm, rfl⟩⟩
  m_counit X := Hom.ext _ _ <| Set.ext fun ⟨(M₀ : Multiset (@id (Type u) X)), ⟨⟨⟩⟩⟩ ↦ by
    change (∃ NN : Multiset (Multiset (@id (Type u) X)), M₀ = NN.join ∧ NN = 0) ↔ M₀ = 0
    exact ⟨fun ⟨_, hM, rfl⟩ ↦ hM, fun h ↦ ⟨0, h, rfl⟩⟩
  deriv_u X := Hom.ext _ _ <| Set.ext fun ⟨⟨(M₀ : Multiset (@id (Type u) X)),
      (x₀ : @id (Type u) X)⟩, (y₀ : @id (Type u) X)⟩ ↦ by
    let α := @id (Type u) X
    change (∃ N : Multiset α, x₀ ::ₘ M₀ = N ∧ N = y₀ ::ₘ 0) ↔
      ∃ P : ULift.{u, 0} PUnit × α, (M₀ = 0 ∧ x₀ = P.2) ∧ P.2 = y₀
    refine ⟨fun ⟨_, rfl, h⟩ ↦ ?_,
      fun ⟨⟨_, _⟩, ⟨hM, hx⟩, hxy⟩ ↦ ⟨y₀ ::ₘ 0, congrArg₂ Multiset.cons (hx.trans hxy) hM, rfl⟩⟩
    rw [Multiset.cons_eq_cons] at h
    rcases h with ⟨hxy, hM⟩ | ⟨_, cs, _, hcs⟩
    · exact ⟨(ULift.up PUnit.unit, x₀), ⟨hM, rfl⟩, hxy⟩
    · exact absurd hcs.symm Multiset.cons_ne_zero
  deriv_comul X := Hom.ext _ _ <| Set.ext fun ⟨⟨(M₀ : Multiset (@id (Type u) X)),
      (x₀ : @id (Type u) X)⟩, ⟨(N₁₀ : Multiset (@id (Type u) X)),
        (N₂₀ : Multiset (@id (Type u) X))⟩⟩ ↦ by
    let α := @id (Type u) X
    change (∃ N : Multiset α, x₀ ::ₘ M₀ = N ∧ N = N₁₀ + N₂₀) ↔
      (∃ P : (Multiset α × Multiset α) × α, (M₀ = P.1.1 + P.1.2 ∧ x₀ = P.2) ∧
        ∃ Q : Multiset α × (Multiset α × α), (P.1.1, (P.1.2, P.2)) = Q ∧
          (Q.1 = N₁₀ ∧ Q.2.2 ::ₘ Q.2.1 = N₂₀)) ∨
      (∃ P : (Multiset α × Multiset α) × α, (M₀ = P.1.1 + P.1.2 ∧ x₀ = P.2) ∧
        ∃ Q : Multiset α × (Multiset α × α), (P.1.1, (P.1.2, P.2)) = Q ∧
          ∃ R : Multiset α × (α × Multiset α), (Q.1 = R.1 ∧ (Q.2.2, Q.2.1) = R.2) ∧
            ∃ S : (Multiset α × α) × Multiset α, R = (S.1.1, (S.1.2, S.2)) ∧
              (S.1.2 ::ₘ S.1.1 = N₁₀ ∧ S.2 = N₂₀))
    constructor
    · rintro ⟨_, rfl, h⟩
      rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self x₀ M₀) with hx₁ | hx₂
      · rcases Multiset.exists_cons_of_mem hx₁ with ⟨M₁, hN₁⟩
        rw [hN₁, Multiset.cons_add, Multiset.cons_inj_right] at h
        exact Or.inr ⟨((M₁, N₂₀), x₀), ⟨h, rfl⟩, (M₁, (N₂₀, x₀)), rfl, (M₁, (x₀, N₂₀)),
          ⟨rfl, rfl⟩, ((M₁, x₀), N₂₀), rfl, hN₁.symm, rfl⟩
      · rcases Multiset.exists_cons_of_mem hx₂ with ⟨M₂, hN₂⟩
        rw [hN₂, Multiset.add_cons, Multiset.cons_inj_right] at h
        exact Or.inl ⟨((N₁₀, M₂), x₀), ⟨h, rfl⟩, (N₁₀, (M₂, x₀)), rfl, rfl, hN₂.symm⟩
    · rintro (⟨⟨⟨M₁, M₂⟩, _⟩, ⟨hM, hx⟩, ⟨_, _, _⟩, hQ, rfl, hN₂⟩ |
          ⟨⟨⟨M₁, M₂⟩, _⟩, ⟨hM, hx⟩, ⟨_, _, _⟩, hQ, ⟨_, _, _⟩, ⟨hR₁, hR₂⟩, ⟨⟨_, _⟩, _⟩, hS,
            hN₁, hN₂⟩)
      · simp only [Prod.mk.injEq] at hQ; rcases hQ with ⟨rfl, rfl, rfl⟩
        rw [hM, hx, ← hN₂]; exact ⟨_, rfl, (Multiset.add_cons _ M₁ M₂).symm⟩
      · simp only [Prod.mk.injEq] at hQ hR₂ hS
        rcases hQ with ⟨rfl, rfl, rfl⟩; rcases hR₁ with rfl
        rcases hR₂ with ⟨rfl, rfl⟩; rcases hS with ⟨rfl, rfl, rfl⟩
        rw [hM, hx, ← hN₁, ← hN₂]; exact ⟨_, rfl, (Multiset.cons_add _ M₁ M₂).symm⟩
  deriv_m X := Hom.ext _ _ <| Set.ext fun ⟨⟨(M₀ : Multiset (@id (Type u) X)),
      (x₀ : @id (Type u) X)⟩, (NN₀ : Multiset (Multiset (@id (Type u) X)))⟩ ↦ by
    let α := @id (Type u) X
    change (∃ N : Multiset α, x₀ ::ₘ M₀ = N ∧ N = NN₀.join) ↔
      ∃ P : (Multiset α × Multiset α) × α, (M₀ = P.1.1 + P.1.2 ∧ x₀ = P.2) ∧
        ∃ Q : Multiset α × (Multiset α × α), (P.1.1, (P.1.2, P.2)) = Q ∧
          ∃ R : Multiset (Multiset α) × Multiset α,
            (Q.1 = R.1.join ∧ Q.2.2 ::ₘ Q.2.1 = R.2) ∧ R.2 ::ₘ R.1 = NN₀
    constructor
    · rintro ⟨_, rfl, h⟩
      rcases Multiset.mem_join.mp (h ▸ Multiset.mem_cons_self x₀ M₀) with ⟨N₂, hN₂, hxN₂⟩
      rcases Multiset.exists_cons_of_mem hN₂ with ⟨NN₁, hNN⟩
      rcases Multiset.exists_cons_of_mem hxN₂ with ⟨M₂, hN₂'⟩
      rw [hNN, hN₂', Multiset.join_cons, Multiset.cons_add, Multiset.cons_inj_right,
        add_comm M₂ NN₁.join] at h
      exact ⟨((NN₁.join, M₂), x₀), ⟨h, rfl⟩, (NN₁.join, (M₂, x₀)), rfl, (NN₁, x₀ ::ₘ M₂),
        ⟨rfl, rfl⟩, (hN₂' ▸ hNN).symm⟩
    · rintro ⟨⟨⟨M₁, M₂⟩, _⟩, ⟨hM, hx⟩, ⟨_, _, _⟩, hQ, ⟨NN₁, N₂⟩, ⟨h1, rfl⟩, hNN⟩
      simp only [Prod.mk.injEq] at hQ; rcases hQ with ⟨rfl, rfl, rfl⟩
      rw [hM, hx, h1, ← hNN]
      exact ⟨_, rfl, by rw [Multiset.join_cons, add_comm NN₁.join M₂, Multiset.cons_add]⟩
  deriv_symm X := Hom.ext _ _ <| Set.ext fun ⟨⟨⟨(M₀ : Multiset (@id (Type u) X)),
      (x₀ : @id (Type u) X)⟩, (y₀ : @id (Type u) X)⟩, (N₀ : Multiset (@id (Type u) X))⟩ ↦ by
    let α := @id (Type u) X
    change (∃ A₁ : Multiset α × (α × α), (M₀, (x₀, y₀)) = A₁ ∧
        ∃ A₂ : Multiset α × (α × α), (A₁.1 = A₂.1 ∧ (A₁.2.2, A₁.2.1) = A₂.2) ∧
          ∃ A₃ : (Multiset α × α) × α, A₂ = (A₃.1.1, (A₃.1.2, A₃.2)) ∧
            ∃ A₄ : Multiset α × α, (A₃.1.2 ::ₘ A₃.1.1 = A₄.1 ∧ A₃.2 = A₄.2) ∧
              A₄.2 ::ₘ A₄.1 = N₀) ↔
      ∃ B₁ : Multiset α × α, (x₀ ::ₘ M₀ = B₁.1 ∧ y₀ = B₁.2) ∧ B₁.2 ::ₘ B₁.1 = N₀
    constructor
    · rintro ⟨⟨_, _, _⟩, h1, ⟨_, _, _⟩, ⟨rfl, h2⟩, ⟨⟨_, _⟩, _⟩, h3, ⟨_, _⟩, ⟨rfl, rfl⟩, hN⟩
      simp only [Prod.mk.injEq] at h1 h2 h3
      rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rcases h3 with ⟨rfl, rfl, rfl⟩
      exact ⟨(x₀ ::ₘ M₀, y₀), ⟨rfl, rfl⟩, (Multiset.cons_swap y₀ x₀ M₀).trans hN⟩
    · rintro ⟨⟨_, _⟩, ⟨rfl, rfl⟩, hN⟩
      exact ⟨(M₀, (x₀, y₀)), rfl, (M₀, (y₀, x₀)), ⟨rfl, rfl⟩,
        ((M₀, y₀), x₀), rfl, (y₀ ::ₘ M₀, x₀), ⟨rfl, rfl⟩, (Multiset.cons_swap x₀ y₀ M₀).trans hN⟩

open scoped RelCatProdMonoidal in
/-- Non-degeneracy of the multiset differential modality on `RelCat.{u}`: its deriving
transformation is non-zero. -/
theorem multisetDifferentialModality_deriv_ne_zero :
    multisetDifferentialModality.{u}.deriv.app (ULift.{u, 0} PUnit) ≠ 0 := by
  intro h
  let U : RelCat.{u} := ULift.{u, 0} PUnit
  let u₀ : ULift.{u, 0} PUnit := ULift.up PUnit.unit
  have hmem :
      (((0 : Multiset (ULift.{u, 0} PUnit)), u₀),
        u₀ ::ₘ (0 : Multiset (ULift.{u, 0} PUnit))) ∈
      Hom.rel (multisetDifferentialModality.{u}.deriv.app U) :=
    rfl
  rw [h, zero_rel] at hmem
  exact hmem

end MultisetModality

end RelCat

end CategoryTheory
