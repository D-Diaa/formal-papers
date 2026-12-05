module

public import TauCeti.AlgebraicTopology.Singular.Pontryagin.Exterior

import TauCeti.Algebra.Category.ModuleCat.Monoidal.TensorMk

/-!
# Graded Pontryagin Homology Structure and Unitality

For a monoid object `G` in `TopCat` and a commutative ring `k`, the Eilenberg–Zilber singular
homology cross product followed by multiplication in `G` equips the external direct sum
`⨁ n : ℕ, PontryaginHomology k G n` with an associative, unital, `ℕ`-graded `k`-algebra structure.

Building on `TauCeti.AlgebraicTopology.Singular.Pontryagin.Basic` and
`TauCeti.AlgebraicTopology.Singular.Pontryagin.Exterior`, this module establishes:

1. **Unitality of the bilinear Pontryagin product**: the degree-zero identity class
   `TopCat.pontryaginUnit`, its naturality under monoid object morphisms, left and right unitality
   (`TopCat.pontryaginMul_zero_left`, `TopCat.pontryaginMul_zero_right`), degree-zero product on
   vertex classes (`TopCat.pontryaginMul_singularHomology₀Section`), and the uniform step
   recurrence `TopCat.pontryaginMultilinear_succ_apply`.
2. **Graded `k`-module and graded `k`-algebra structure**: the wrapper structure
   `TopCat.PontryaginHomology` with its `AddCommGroup`, `Module k`, `linearEquiv`, functorial
   degreewise `map`, and non-orphan `GradedMonoid.GOne`, `GradedMonoid.GMul`,
   `GradedMonoid.GMonoid`, `DirectSum.GRing`, and `DirectSum.GAlgebra k` instances.

## Main declarations

* `TopCat.pontryaginUnit`, `TopCat.pontryaginUnit_def`,
  `TopCat.singularHomologyFunctor_map_pontryaginUnit`
* `TopCat.pontryaginMul_zero_left`, `TopCat.pontryaginMul_zero_right`,
  `TopCat.pontryaginMul_singularHomology₀Section`, `TopCat.pontryaginMultilinear_succ_apply`
* `TopCat.PontryaginHomology`, `TopCat.PontryaginHomology.linearEquiv`,
  `TopCat.PontryaginHomology.map`
* `TopCat.PontryaginHomology.instGOne`, `TopCat.PontryaginHomology.instGMul`,
  `TopCat.PontryaginHomology.instGMonoid`, `TopCat.PontryaginHomology.instGRing`,
  `TopCat.PontryaginHomology.instGAlgebra`
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Limits AlgebraicTopology HomologicalComplex MonObj
open TensorProduct DirectSum
open scoped Simplicial

universe u

namespace TopCat

section Unitality
variable (k : Type u) [CommRing k] (G : TopCat.{u}) [MonObj G]

/-- The homology class `[e_G] ∈ H₀(G; k)` of the unit point `e_G = η_G(*)` of `G`. -/
def pontryaginUnit : ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (𝟙_ _)).obj G :=
  TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (η[G] PUnit.unit) (1 : k)

/-- Explicit formula for `TopCat.pontryaginUnit` as the degree-zero section at `η_G(*)`. -/
theorem pontryaginUnit_def :
    pontryaginUnit k G =
      TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (η[G] PUnit.unit) (1 : k) := rfl

variable {k G}

/-- Pushing `TopCat.pontryaginUnit` forward along `f : G ⟶ G'` `[IsMonHom f]` preserves it. -/
@[simp, grind =]
theorem singularHomologyFunctor_map_pontryaginUnit {G' : TopCat.{u}} [MonObj G'] (f : G ⟶ G')
    [IsMonHom f] :
    ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (𝟙_ _)).map f (pontryaginUnit k G) =
      pontryaginUnit k G' := by
  rw [pontryaginUnit_def, pontryaginUnit_def, ← CategoryTheory.comp_apply,
    TauCeti.singularHomology₀Section_naturality]
  exact congrArg (fun x ↦ TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) x (1 : k))
    (congrArg (fun g : 𝟙_ TopCat.{u} ⟶ G' ↦ g PUnit.unit) (IsMonHom.one_hom f))

private lemma singularHomologyMap_snd_cross_section_left (X Y : TopCat.{u}) (x₀ : X) (n : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj Y) :
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
        (CartesianMonoidalCategory.snd X Y)
      (((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ (𝟙_ _)).hom).app (X ⊗ Y)
        (singularHomologyCross X Y (𝟙_ (ModuleCat.{u} k)) (𝟙_ _) 0 n n (zero_add n)
          ((TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) x₀ (1 : k)) ⊗ₜ a))) = a := by
  let R : ModuleCat.{u} k := 𝟙_ (ModuleCat.{u} k)
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (((toSSet.obj Y).chainComplex R).homologyπ n)) a
  let v₀ : (toSSet.obj X) _⦋0⦌ := toSSetObj₀Equiv.symm x₀
  let z₀ : ((toSSet.obj X).chainComplex R).cycles 0 :=
    (((toSSet.obj X).chainComplex R).liftCycles
      ((toSSet.obj X).ιChainComplex v₀) 0 (by simp) (by simp)) (1 : k)
  have hz₀ : TauCeti.singularHomology₀Section R x₀ (1 : k) =
      ((toSSet.obj X).chainComplex R).homologyπ 0 z₀ := by
    rw [TauCeti.singularHomology₀Section_def, SSet.ιHomology₀_def]; rfl
  have hz₀_i : ((toSSet.obj X).chainComplex R).iCycles 0 z₀ =
      (toSSet.obj X).ιChainComplex (R := R) v₀ (1 : k) :=
    ConcreteCategory.congr_hom (liftCycles_i ((toSSet.obj X).chainComplex R)
      ((toSSet.obj X).ιChainComplex v₀) 0 (by simp) (by simp)) (1 : k)
  let φ : (toSSet.obj X).chainComplex R ⊗ (toSSet.obj Y).chainComplex R ⟶
      (toSSet.obj Y).chainComplex R :=
    shuffle X Y R R ≫ ((SSet.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ R).hom).app
      (toSSet.obj (X ⊗ Y)) ≫ SSet.chainComplexMap (toSSet.map (CartesianMonoidalCategory.snd X Y)) R
  have hchain : TauCeti.ModuleCat.tensorMk (((toSSet.obj X).chainComplex R).iCycles 0 z₀) ≫
      ιTensorObj ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex R) 0 n n
        (zero_add n) ≫ φ.f n = 𝟙 _ := by
    rw [hz₀_i]
    refine SSet.chainComplex_hom_ext (X := toSSet.obj Y) (R := R) fun y ↦ ?_
    have hy : (toSSet.obj Y).ιChainComplex (R := R) y ≫
        TauCeti.ModuleCat.tensorMk ((toSSet.obj X).ιChainComplex (R := R) v₀ (1 : k)) =
        TauCeti.ModuleCat.tensorMk (1 : R) ≫
          ((toSSet.obj X).ιChainComplex v₀ ⊗ₘ (toSSet.obj Y).ιChainComplex y) :=
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ by simp [TauCeti.ModuleCat.tensorMk_apply])
    have hu : TauCeti.ModuleCat.tensorMk (1 : R) ≫ (λ_ R).hom = 𝟙 R :=
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ by
        change (λ_ R).hom (TauCeti.ModuleCat.tensorMk (1 : R) s) = s
        rw [TauCeti.ModuleCat.tensorMk_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
          one_smul])
    simp only [φ, HomologicalComplex.comp_f, Category.comp_id]
    rw [reassoc_of% hy, ← SSet.chainComplexMap_f_chainComplexFunctor_map_app_f,
      ιChainComplex_tensorHom_ιChainComplex_shuffle_f_snd_assoc,
      SSet.ιChainComplex_chainComplexFunctor_map_app_f, reassoc_of% hu]
  have hcycles : TauCeti.ModuleCat.tensorMk z₀ ≫
      cyclesCross ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex R) 0 n n
        (zero_add n) ≫ cyclesMap φ n = 𝟙 _ := by
    rw [← cancel_mono (((toSSet.obj Y).chainComplex R).iCycles n), Category.id_comp, Category.assoc,
      Category.assoc, cyclesMap_i]
    have hc : cyclesCross ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex R) 0 n n
        (zero_add n) ≫ (((toSSet.obj X).chainComplex R) ⊗
          ((toSSet.obj Y).chainComplex R)).iCycles n =
        (iCycles _ 0 ⊗ₘ iCycles _ n) ≫ ιTensorObj _ _ 0 n n (zero_add n) :=
      cyclesCross_iCycles _ _ 0 n n (zero_add n)
    have htm : TauCeti.ModuleCat.tensorMk z₀ ≫
        (((toSSet.obj X).chainComplex R).iCycles 0 ⊗ₘ ((toSSet.obj Y).chainComplex R).iCycles n) =
        ((toSSet.obj Y).chainComplex R).iCycles n ≫
          TauCeti.ModuleCat.tensorMk (((toSSet.obj X).chainComplex R).iCycles 0 z₀) := by
      ext v; simp [TauCeti.ModuleCat.tensorMk_apply]
    rw [reassoc_of% hc, reassoc_of% htm, hchain, Category.comp_id]
  have hcomp : (((toSSet.obj X).chainComplex R).homologyπ 0 ⊗ₘ
      ((toSSet.obj Y).chainComplex R).homologyπ n) ≫
      (singularHomologyCross X Y R R 0 n n (zero_add n) ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ R).hom).app (X ⊗ Y) ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map
          (CartesianMonoidalCategory.snd X Y)) =
      cyclesCross ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex R) 0 n n
        (zero_add n) ≫ cyclesMap φ n ≫ ((toSSet.obj Y).chainComplex R).homologyπ n := by
    refine ((Category.assoc _ _ _).symm.trans
      (homologyπ_tensorHom_singularHomologyCross X Y R R 0 n n (zero_add n) =≫ _)).trans ?_
    refine (Category.assoc _ _ _).trans (_ ≫= (Category.assoc _ _ _).trans ?_)
    simp only [φ]; rw [cyclesMap_comp_assoc, cyclesMap_comp_assoc]
    exact _ ≫= ((homologyπ_naturality_assoc _ n _).trans (_ ≫= homologyπ_naturality _ n))
  have heval := ConcreteCategory.congr_hom hcomp (z₀ ⊗ₜ z)
  have hcyc_eval := ConcreteCategory.congr_hom
    (hcycles =≫ ((toSSet.obj Y).chainComplex R).homologyπ n) z
  simp only [Category.id_comp, Category.assoc, CategoryTheory.comp_apply,
    TauCeti.ModuleCat.tensorMk_apply] at hcyc_eval
  simp only [CategoryTheory.comp_apply] at heval
  rw [hz₀]; exact heval.trans hcyc_eval

variable (k G) in
/-- **Left unitality of the bilinear Pontryagin product**: `[e_G] * a = a` for `a ∈ Hₙ(G; k)`. -/
@[simp, grind =]
theorem pontryaginMul_zero_left (n : ℕ) (h : 0 + n = n := zero_add n)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :
    pontryaginMul k G 0 n n h (pontryaginUnit k G) a = a := by
  have hsec : pontryaginUnit k G =
      ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (𝟙_ _)).map η[G]
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) PUnit.unit (1 : k)) := by
    rw [pontryaginUnit_def, ← CategoryTheory.comp_apply,
      TauCeti.singularHomology₀Section_naturality]
  have ha : a = ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map (𝟙 G) a := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.id_apply]
  conv_lhs => rw [hsec, ha]
  rw [pontryaginMul_map_map, tensorHom_id, MonObj.one_mul]
  exact singularHomologyMap_snd_cross_section_left (𝟙_ TopCat.{u}) G PUnit.unit n a

variable (k G) in
/-- **Right unitality of the bilinear Pontryagin product**: `a * [e_G] = a` for `a ∈ Hₙ(G; k)`. -/
@[simp, grind =]
theorem pontryaginMul_zero_right (n : ℕ) (h : n + 0 = n := add_zero n)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :
    pontryaginMul k G n 0 n h a (pontryaginUnit k G) = a := by
  have hsec : pontryaginUnit k G =
      ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (𝟙_ _)).map η[G]
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) PUnit.unit (1 : k)) := by
    rw [pontryaginUnit_def, ← CategoryTheory.comp_apply,
      TauCeti.singularHomology₀Section_naturality]
  have ha : a = ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map (𝟙 G) a := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.id_apply]
  conv_lhs => rw [hsec, ha]
  rw [pontryaginMul_map_map, id_tensorHom, MonObj.mul_one]
  have hρ : (ρ_ G).hom =
      (β_ G (𝟙_ TopCat.{u})).hom ≫ CartesianMonoidalCategory.snd (𝟙_ TopCat.{u}) G := rfl
  rw [hρ, Functor.map_comp, CategoryTheory.comp_apply]
  have hcomm := congrArg (fun f ↦ f (a ⊗ₜ
    TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) PUnit.unit (1 : k)))
    (singularHomologyCross_comp_map_leftUnitor_comp_map_braiding
      (C := ModuleCat.{u} k) G (𝟙_ TopCat.{u}) n 0 n h)
  simp only [mul_zero, pow_zero, one_smul, CategoryTheory.comp_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply] at hcomm
  rw [hcomm]; exact singularHomologyMap_snd_cross_section_left (𝟙_ TopCat.{u}) G PUnit.unit n a

variable (k G) in
/-- In degree zero, the Pontryagin product of `[x]` and `[y]` is `[μ_G(x, y)]`. -/
theorem pontryaginMul_singularHomology₀Section (x y : G) :
    pontryaginMul k G 0 0 0 rfl
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) x (1 : k))
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) y (1 : k)) =
      TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (μ[G] ((x, y) : G ⊗ G)) (1 : k) := by
  let cx : 𝟙_ TopCat.{u} ⟶ G := TopCat.ofHom (ContinuousMap.const _ x)
  let cy : 𝟙_ TopCat.{u} ⟶ G := TopCat.ofHom (ContinuousMap.const _ y)
  have hx : TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) x (1 : k) =
      ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (𝟙_ _)).map cx
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) PUnit.unit (1 : k)) := by
    rw [← CategoryTheory.comp_apply, TauCeti.singularHomology₀Section_naturality]; rfl
  have hy : TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) y (1 : k) =
      ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (𝟙_ _)).map cy
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) PUnit.unit (1 : k)) := by
    rw [← CategoryTheory.comp_apply, TauCeti.singularHomology₀Section_naturality]; rfl
  have hfac : (cx ⊗ₘ cy) ≫ μ[G] =
      CartesianMonoidalCategory.snd (𝟙_ TopCat.{u}) (𝟙_ TopCat.{u}) ≫
        TopCat.ofHom (ContinuousMap.const _ (μ[G] ((x, y) : G ⊗ G))) := by ext p; rfl
  rw [hx, hy, pontryaginMul_map_map, hfac, Functor.map_comp, CategoryTheory.comp_apply,
    singularHomologyMap_snd_cross_section_left (𝟙_ TopCat.{u}) (𝟙_ TopCat.{u}) PUnit.unit 0,
    ← CategoryTheory.comp_apply, TauCeti.singularHomology₀Section_naturality]
  rfl

/-- Uniform step recurrence for `TopCat.pontryaginMultilinear` across all `n : ℕ`. -/
theorem pontryaginMultilinear_succ_apply {n : ℕ}
    (v : Fin (n + 1) → ((singularHomologyFunctor (ModuleCat.{u} k) 1).obj (𝟙_ _)).obj G) :
    pontryaginMultilinear k G (n + 1) v =
      pontryaginMul k G 1 n (n + 1) (Nat.add_comm 1 n) (v 0)
        (pontryaginMultilinear k G n (Fin.tail v)) := by
  cases n with
  | zero =>
    rw [pontryaginMultilinear_one_apply, pontryaginMultilinear_zero_apply, ← pontryaginUnit_def,
      pontryaginMul_zero_right k G 1 (Nat.add_comm 1 0)]
  | succ n => exact pontryaginMultilinear_add_two_apply n v
end Unitality

section GradedAlgebra

/-- Wrapper around `Hₙ(G; k)` providing non-orphan `DirectSum.GRing` and `DirectSum.GAlgebra k`
instances on `⨁ n : ℕ, PontryaginHomology k G n` when `G` is a monoid object in `TopCat`. -/
@[ext]
structure PontryaginHomology (k : Type u) [CommRing k] (G : TopCat.{u}) (n : ℕ) where
  /-- Construct a graded component element from a singular homology class in degree `n`. -/
  ofHomology ::
  /-- The underlying singular homology class in `Hₙ(G; k)`. -/
  val : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G

namespace PontryaginHomology

section Module
variable {k : Type u} [CommRing k] {G : TopCat.{u}} {n : ℕ}

/-- Constructor round-trip on `PontryaginHomology`. -/
@[simp, grind =] theorem ofHomology_val (a : PontryaginHomology k G n) : ofHomology a.val = a := rfl

/-- Injectivity of `PontryaginHomology.val`. -/
theorem val_injective :
    Function.Injective (val : PontryaginHomology k G n →
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :=
  fun _ _ ↦ PontryaginHomology.ext

/-- Additive commutative group structure on `PontryaginHomology k G n` inherited from `Hₙ(G; k)`,
routing `ℕ`- and `ℤ`-actions through `k` so `Module ℤ` agrees definitionally with `toIntModule`. -/
instance instAddCommGroup : AddCommGroup (PontryaginHomology k G n) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := PontryaginHomology.ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := PontryaginHomology.ext (zero_add a.val)
  add_zero a := PontryaginHomology.ext (add_zero a.val)
  nsmul m a := ⟨(m : k) • a.val⟩
  nsmul_zero a := PontryaginHomology.ext (by
    change ((0 : ℕ) : k) • a.val = 0; rw [Nat.cast_zero, zero_smul])
  nsmul_succ m a := PontryaginHomology.ext (by
    change ((m + 1 : ℕ) : k) • a.val = (m : k) • a.val + a.val
    rw [Nat.cast_succ, add_smul, one_smul])
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := PontryaginHomology.ext (sub_eq_add_neg a.val b.val)
  zsmul z a := ⟨(z : k) • a.val⟩
  zsmul_zero' a := PontryaginHomology.ext (by
    change ((0 : ℤ) : k) • a.val = 0; rw [Int.cast_zero, zero_smul])
  zsmul_succ' m a := PontryaginHomology.ext (by
    change (((m.succ : ℕ) : ℤ) : k) • a.val = ((m : ℤ) : k) • a.val + a.val
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' m a := PontryaginHomology.ext (by
    change (Int.negSucc m : k) • a.val = -((((m.succ : ℕ) : ℤ) : k) • a.val)
    rw [Int.cast_negSucc, Int.cast_natCast, neg_smul])
  neg_add_cancel a := PontryaginHomology.ext (neg_add_cancel a.val)
  add_comm a b := PontryaginHomology.ext (add_comm a.val b.val)

/-- `k`-module structure on `PontryaginHomology k G n` inherited from `Hₙ(G; k)`. -/
instance instModule : Module k (PontryaginHomology k G n) where
  smul r a := ⟨r • a.val⟩
  one_smul a := PontryaginHomology.ext (one_smul k a.val)
  mul_smul r s a := PontryaginHomology.ext (mul_smul r s a.val)
  smul_zero r := PontryaginHomology.ext (smul_zero r)
  smul_add r a b := PontryaginHomology.ext (smul_add r a.val b.val)
  add_smul r s a := PontryaginHomology.ext (add_smul r s a.val)
  zero_smul a := PontryaginHomology.ext (zero_smul k a.val)

/-- `val` of `0` in `PontryaginHomology`. -/
@[simp, grind =] theorem val_zero : (0 : PontryaginHomology k G n).val = 0 := rfl

/-- `val` of addition in `PontryaginHomology`. -/
@[simp, grind =] theorem val_add (a b : PontryaginHomology k G n) : (a + b).val = a.val + b.val :=
  rfl

/-- `val` of negation in `PontryaginHomology`. -/
@[simp, grind =] theorem val_neg (a : PontryaginHomology k G n) : (-a).val = -a.val := rfl

/-- `val` of subtraction in `PontryaginHomology`. -/
@[simp, grind =] theorem val_sub (a b : PontryaginHomology k G n) : (a - b).val = a.val - b.val :=
  rfl

/-- `val` of scalar multiplication in `PontryaginHomology`. -/
@[simp, grind =] theorem val_smul (r : k) (a : PontryaginHomology k G n) :
    (r • a).val = r • a.val := rfl

/-- `val` of `ℕ`-scalar multiplication in `PontryaginHomology`. -/
@[simp, grind =] theorem val_nsmul (m : ℕ) (a : PontryaginHomology k G n) :
    (m • a).val = m • a.val := Nat.cast_smul_eq_nsmul k m a.val

/-- `val` of `ℤ`-scalar multiplication in `PontryaginHomology`. -/
@[simp, grind =] theorem val_zsmul (z : ℤ) (a : PontryaginHomology k G n) :
    (z • a).val = z • a.val := Int.cast_smul_eq_zsmul k z a.val

/-- `ofHomology` sends `0` to `0`. -/
@[simp, grind =] theorem ofHomology_zero :
    ofHomology (0 : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) = 0 := rfl

/-- `ofHomology` preserves addition. -/
@[simp, grind =] theorem ofHomology_add
    (a b : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :
    ofHomology (a + b) = ofHomology a + ofHomology b := rfl

/-- `ofHomology` preserves negation. -/
@[simp, grind =] theorem ofHomology_neg
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :
    ofHomology (-a) = -ofHomology a := rfl

/-- `ofHomology` preserves subtraction. -/
@[simp, grind =] theorem ofHomology_sub
    (a b : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :
    ofHomology (a - b) = ofHomology a - ofHomology b := rfl

/-- `ofHomology` commutes with `ℕ`-scalar multiplication. -/
@[simp, grind =] theorem ofHomology_nsmul (m : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :
    ofHomology (m • a) = m • ofHomology a :=
  PontryaginHomology.ext (Nat.cast_smul_eq_nsmul k m a).symm

/-- `ofHomology` commutes with `ℤ`-scalar multiplication. -/
@[simp, grind =] theorem ofHomology_zsmul (z : ℤ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :
    ofHomology (z • a) = z • ofHomology a :=
  PontryaginHomology.ext (Int.cast_smul_eq_zsmul k z a).symm

/-- `ofHomology` commutes with `k`-scalar multiplication. -/
@[simp, grind =] theorem ofHomology_smul (r : k)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :
    ofHomology (r • a) = r • ofHomology a := rfl

variable (k G n) in
/-- Canonical `k`-linear equivalence between `PontryaginHomology k G n` and `Hₙ(G; k)`. -/
def linearEquiv :
    PontryaginHomology k G n ≃ₗ[k]
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G where
  toFun := val
  invFun := ofHomology
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `PontryaginHomology.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_apply (a : PontryaginHomology k G n) :
    linearEquiv k G n a = a.val := rfl

/-- Inverse evaluation of `PontryaginHomology.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_symm_apply
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G) :
    (linearEquiv k G n).symm a = ofHomology a := rfl

/-- `Subsingleton` transport from `Hₙ(G; k)` to `PontryaginHomology k G n`. -/
instance instSubsingleton
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G)] :
    Subsingleton (PontryaginHomology k G n) := (linearEquiv k G n).toEquiv.subsingleton

/-- `Nontrivial` transport from `Hₙ(G; k)` to `PontryaginHomology k G n`. -/
instance instNontrivial
    [Nontrivial (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G)] :
    Nontrivial (PontryaginHomology k G n) := (linearEquiv k G n).symm.injective.nontrivial

/-- Freeness of `PontryaginHomology k G n` when `Hₙ(G; k)` is free over `k`. -/
instance instModuleFree
    [Module.Free k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G)] :
    Module.Free k (PontryaginHomology k G n) := Module.Free.of_equiv (linearEquiv k G n).symm

/-- Finite generation of `PontryaginHomology k G n` when `Hₙ(G; k)` is finitely generated. -/
instance instModuleFinite
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj G)] :
    Module.Finite k (PontryaginHomology k G n) := Module.Finite.equiv (linearEquiv k G n).symm

/-- Induced `k`-linear map on `PontryaginHomology` in degree `n` from `f : X ⟶ Y`. -/
def map {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    PontryaginHomology k X n →ₗ[k] PontryaginHomology k Y n :=
  (linearEquiv k Y n).symm.toLinearMap ∘ₗ
    (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map f).hom ∘ₗ
      (linearEquiv k X n).toLinearMap

/-- Underlying homology class of `PontryaginHomology.map f n a`. -/
@[simp, grind =] theorem val_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (a : PontryaginHomology k X n) :
    (map (k := k) f n a).val =
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map f a.val := rfl

/-- Evaluation of `PontryaginHomology.map` on `ofHomology a`. -/
@[simp, grind =] theorem map_ofHomology {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj X) :
    map (k := k) f n (ofHomology a) =
      ofHomology (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map f a) := rfl

/-- Identity functoriality of `PontryaginHomology.map`. -/
@[simp, grind =] theorem map_id (X : TopCat.{u}) (n : ℕ) :
    map (k := k) (𝟙 X) n = LinearMap.id := by ext a; simp

/-- Composition functoriality of `PontryaginHomology.map`. -/
@[simp, grind =] theorem map_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    map (k := k) (f ≫ g) n = (map (k := k) g n).comp (map (k := k) f n) := by ext a; simp
end Module

section GradedStructure
variable (k : Type u) [CommRing k] (G : TopCat.{u}) [MonObj G]

/-- Homogeneous unit of `PontryaginHomology k G`, given by `pontryaginUnit k G ∈ H₀(G; k)`. -/
instance instGOne : GradedMonoid.GOne (PontryaginHomology k G) where
  one := ofHomology (pontryaginUnit k G)

/-- Homogeneous multiplication of `PontryaginHomology k G`, given by `TopCat.pontryaginMul`. -/
instance instGMul : GradedMonoid.GMul (PontryaginHomology k G) where
  mul {p q} a b := ofHomology (pontryaginMul k G p q (p + q) rfl a.val b.val)

variable {k G}

/-- Explicit formula for `GradedMonoid.GOne.one` in `PontryaginHomology k G 0`. -/
@[simp, grind =] theorem gOne_one :
    (GradedMonoid.GOne.one : PontryaginHomology k G 0) = ofHomology (pontryaginUnit k G) := rfl

/-- Explicit formula for `GradedMonoid.GMul.mul` on `PontryaginHomology k G`. -/
@[simp, grind =] theorem gMul_mul {p q : ℕ} (a : PontryaginHomology k G p)
    (b : PontryaginHomology k G q) :
    GradedMonoid.GMul.mul a b = ofHomology (pontryaginMul k G p q (p + q) rfl a.val b.val) := rfl

private lemma gradedMonoid_mk_pontryaginMul {p q n m : ℕ} (h : p + q = n) (h' : p + q = m)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj G)
    (b : ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj G) :
    GradedMonoid.mk (A := PontryaginHomology k G) n (ofHomology (pontryaginMul k G p q n h a b)) =
      GradedMonoid.mk m (ofHomology (pontryaginMul k G p q m h' a b)) := by
  subst h; subst h'; rfl

variable (k G) in
/-- Graded monoid structure on `PontryaginHomology k G`. -/
instance instGMonoid : GradedMonoid.GMonoid (PontryaginHomology k G) where
  one_mul := fun ⟨n, a⟩ ↦ by
    refine (gradedMonoid_mk_pontryaginMul rfl (zero_add n) (pontryaginUnit k G) a.val).trans ?_
    rw [pontryaginMul_zero_left k G n (zero_add n)]; rfl
  mul_one := fun ⟨n, a⟩ ↦ by
    refine (gradedMonoid_mk_pontryaginMul rfl (add_zero n) a.val (pontryaginUnit k G)).trans ?_
    rw [pontryaginMul_zero_right k G n (add_zero n)]; rfl
  mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ ↦ by
    change GradedMonoid.mk ((p + q) + r)
        (ofHomology (pontryaginMul k G (p + q) r ((p + q) + r) rfl
          (pontryaginMul k G p q (p + q) rfl a.val b.val) c.val)) =
      GradedMonoid.mk (p + (q + r))
        (ofHomology (pontryaginMul k G p (q + r) (p + (q + r)) rfl
          a.val (pontryaginMul k G q r (q + r) rfl b.val c.val)))
    refine (gradedMonoid_mk_pontryaginMul rfl (add_assoc p q r)
      (pontryaginMul k G p q (p + q) rfl a.val b.val) c.val).trans ?_
    rw [pontryaginMul_assoc p q r (p + q) (q + r) (p + (q + r)) rfl rfl (add_assoc p q r) rfl]

variable (k G) in
/-- Graded ring structure on `PontryaginHomology k G`. -/
instance instGRing : DirectSum.GRing (PontryaginHomology k G) where
  mul_zero {p q} a := PontryaginHomology.ext (map_zero (pontryaginMul k G p q (p + q) rfl a.val))
  zero_mul {p q} b :=
    PontryaginHomology.ext (LinearMap.map_zero₂ (pontryaginMul k G p q (p + q) rfl) b.val)
  mul_add {p q} a b c :=
    PontryaginHomology.ext (map_add (pontryaginMul k G p q (p + q) rfl a.val) b.val c.val)
  add_mul {p q} a b c :=
    PontryaginHomology.ext
      (LinearMap.map_add₂ (pontryaginMul k G p q (p + q) rfl) a.val b.val c.val)
  natCast n := (n : k) • GradedMonoid.GOne.one
  natCast_zero := by rw [Nat.cast_zero, zero_smul]
  natCast_succ n := by rw [Nat.cast_succ, add_smul, one_smul]
  intCast z := (z : k) • GradedMonoid.GOne.one
  intCast_ofNat n := by rw [Int.cast_natCast]
  intCast_negSucc_ofNat n := by rw [Int.cast_negSucc, neg_smul]

variable (k G) in
/-- Graded `k`-algebra structure on `PontryaginHomology k G`. -/
instance instGAlgebra : DirectSum.GAlgebra k (PontryaginHomology k G) where
  toFun :=
    { toFun r := r • GradedMonoid.GOne.one
      map_zero' := zero_smul k _
      map_add' r s := add_smul r s _ }
  map_one := one_smul k _
  map_mul r s := by
    refine congrArg (GradedMonoid.mk 0) (PontryaginHomology.ext ?_)
    change (r * s) • pontryaginUnit k G =
      pontryaginMul k G 0 0 0 rfl (r • pontryaginUnit k G) (s • pontryaginUnit k G)
    rw [map_smul, map_smul, LinearMap.smul_apply,
      pontryaginMul_zero_left k G 0 (zero_add 0), mul_comm r s, mul_smul]
  commutes r := fun ⟨n, a⟩ ↦ by
    change GradedMonoid.mk (0 + n)
        (ofHomology (pontryaginMul k G 0 n (0 + n) rfl (r • pontryaginUnit k G) a.val)) =
      GradedMonoid.mk (n + 0)
        (ofHomology (pontryaginMul k G n 0 (n + 0) rfl a.val (r • pontryaginUnit k G)))
    have hL : GradedMonoid.mk (A := PontryaginHomology k G) (0 + n)
        (ofHomology (pontryaginMul k G 0 n (0 + n) rfl (r • pontryaginUnit k G) a.val)) =
        GradedMonoid.mk n (r • a) := by
      refine (gradedMonoid_mk_pontryaginMul rfl (zero_add n) _ _).trans ?_
      rw [map_smul, LinearMap.smul_apply, pontryaginMul_zero_left k G n (zero_add n)]; rfl
    have hR : GradedMonoid.mk (A := PontryaginHomology k G) (n + 0)
        (ofHomology (pontryaginMul k G n 0 (n + 0) rfl a.val (r • pontryaginUnit k G))) =
        GradedMonoid.mk n (r • a) := by
      refine (gradedMonoid_mk_pontryaginMul rfl (add_zero n) _ _).trans ?_
      rw [map_smul, pontryaginMul_zero_right k G n (add_zero n)]; rfl
    exact hL.trans hR.symm
  smul_def r := fun ⟨n, a⟩ ↦ by
    change GradedMonoid.mk n (r • a) =
      GradedMonoid.mk (0 + n)
        (ofHomology (pontryaginMul k G 0 n (0 + n) rfl (r • pontryaginUnit k G) a.val))
    refine Eq.symm ((gradedMonoid_mk_pontryaginMul rfl (zero_add n) _ _).trans ?_)
    rw [map_smul, LinearMap.smul_apply, pontryaginMul_zero_left k G n (zero_add n)]; rfl
end GradedStructure

end PontryaginHomology
end GradedAlgebra

end TopCat

end
end
