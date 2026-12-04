/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Equivariant.MackeyOperations
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.Index

/-!
# Dress–Green and Tambara Functors on Finite Groups

Under standard Lean axioms, this module develops multiplicative equivariant Mackey algebra
extending `PaperLib.AlgebraicTopology.Equivariant.MackeyFunctor`:

1. **Dress–Green functors and Frobenius reciprocity**:
   `PaperLib.AlgebraicTopology.EquivariantMackey.GreenFunctor` and
   `PaperLib.AlgebraicTopology.EquivariantMackey.CommGreenFunctor` over a commutative semiring `R`
   and finite group `G`, ring structures on subgroup evaluations, left and right Frobenius
   projection formulas, index elements `tr(1)`, and constant Green functor instantiations.
2. **Tambara functors and multiplicative norms**:
   `PaperLib.AlgebraicTopology.EquivariantMackey.TambaraFunctor` with covariant multiplicative norm
   maps `norm` preserving `0`, `1`, and multiplication, compatible with conjugation, satisfying the
   multiplicative double-coset Mackey decomposition for `res ∘ norm` and Tambara's exponential
   norm-of-sum distributivity law `norm_add`, bundled `MonoidHom` norms on `TambaraObj`, and
   explicit strict separation between additive transfer and multiplicative Tambara norm on `C₂`.

## Main declarations

* `PaperLib.AlgebraicTopology.EquivariantMackey.GreenFunctor`,
  `PaperLib.AlgebraicTopology.EquivariantMackey.GreenFunctor.Hom`,
  `PaperLib.AlgebraicTopology.EquivariantMackey.CommGreenFunctor`,
  `PaperLib.AlgebraicTopology.EquivariantMackey.GreenFunctor.semiringOfObj`,
  `PaperLib.AlgebraicTopology.EquivariantMackey.GreenFunctor.const`:
  Dress–Green functors and Frobenius reciprocity.
* `PaperLib.AlgebraicTopology.EquivariantMackey.TambaraFunctor`,
  `PaperLib.AlgebraicTopology.EquivariantMackey.TambaraFunctor.Hom`,
  `PaperLib.AlgebraicTopology.EquivariantMackey.TambaraFunctor.TambaraObj`,
  `PaperLib.AlgebraicTopology.EquivariantMackey.TambaraFunctor.normMonoidHom`,
  `PaperLib.AlgebraicTopology.EquivariantMackey.TambaraFunctor.const`,
  `PaperLib.AlgebraicTopology.EquivariantMackey.TambaraFunctor.const_norm_ne_tr_zmod2`:
  Tambara functors and separation.

## References

* J. A. Green (1971), *Axiomatic representation theory for finite groups*,
  J. Pure Appl. Algebra 1 (1971), 41–77, doi:10.1016/0022-4049(71)90011-9.
* A. W. M. Dress (1973), *Contributions to the theory of induced representations*,
  Lecture Notes in Math. 342, Springer-Verlag, 1973, 183–240, doi:10.1007/bfb0073727.
* L. G. Lewis Jr., J. P. May, and M. Steinberger (1986),
  *Equivariant Stable Homotopy Theory*, Lecture Notes in Math. 1213, Springer-Verlag, 1986,
  doi:10.1007/bfb0075778.
* D. Tambara (1993), *On multiplicative transfer*, Comm. Algebra 21 (1993), 1393–1420,
  doi:10.1080/00927879308824627.
* S. Schwede (2018), *Global Homotopy Theory*, New Math. Monogr. 34,
  Cambridge Univ. Press, 2018, doi:10.1017/9781108349161.
-/

public section

open CategoryTheory TauCeti
open _root_.AlgebraicTopology (MackeyFunctor map_conj_inf_map_conj_inv_eq)

universe v u w

namespace PaperLib.AlgebraicTopology.EquivariantMackey

/-! ### 1. Dress–Green Functors and Frobenius Reciprocity -/

/-- A **Dress–Green functor** for a finite group `G` over a commutative semiring `R` is a
`MackeyFunctor R G` equipped with associative unital `R`-bilinear multiplications on each value
`obj H` such that restriction and conjugation preserve units and products and additive transfers
satisfy left and right Frobenius projection formulas. -/
structure GreenFunctor (R : Type v) [CommSemiring R] (G : Type u) [Group G] [Finite G]
    extends MackeyFunctor.{v, u, w} R G where
  /-- Multiplicative unit in `obj H` for each subgroup `H ≤ G`. -/
  one : ∀ H : Subgroup G, obj H
  /-- `R`-bilinear multiplication on `obj H` for each subgroup `H ≤ G`. -/
  mul : ∀ H : Subgroup G, obj H →ₗ[R] obj H →ₗ[R] obj H
  /-- Left identity law on `obj H`. -/
  one_mul : ∀ (H : Subgroup G) (x : obj H), mul H (one H) x = x
  /-- Right identity law on `obj H`. -/
  mul_one : ∀ (H : Subgroup G) (x : obj H), mul H x (one H) = x
  /-- Associativity of multiplication on `obj H`. -/
  mul_assoc : ∀ (H : Subgroup G) (x y z : obj H),
    mul H (mul H x y) z = mul H x (mul H y z)
  /-- Restriction preserves multiplicative units. -/
  res_map_one : ∀ {H K : Subgroup G} (h : H ≤ K), res h (one K) = one H
  /-- Restriction is multiplicative. -/
  res_map_mul : ∀ {H K : Subgroup G} (h : H ≤ K) (x y : obj K),
    res h (mul K x y) = mul H (res h x) (res h y)
  /-- Conjugation preserves multiplicative units. -/
  conj_map_one : ∀ {H K : Subgroup G} (g : G) (h : H.map (MulAut.conj g).toMonoidHom = K),
    conj g h (one H) = one K
  /-- Conjugation is multiplicative. -/
  conj_map_mul : ∀ {H K : Subgroup G} (g : G) (h : H.map (MulAut.conj g).toMonoidHom = K)
    (x y : obj H), conj g h (mul H x y) = mul K (conj g h x) (conj g h y)
  /-- Right Frobenius reciprocity (projection formula): `tr(x · res(y)) = tr(x) · y`. -/
  tr_mul_res : ∀ {H K : Subgroup G} (h : H ≤ K) (x : obj H) (y : obj K),
    tr h (mul H x (res h y)) = mul K (tr h x) y
  /-- Left Frobenius reciprocity (projection formula): `tr(res(y) · x) = y · tr(x)`. -/
  tr_res_mul : ∀ {H K : Subgroup G} (h : H ≤ K) (x : obj H) (y : obj K),
    tr h (mul H (res h y) x) = mul K y (tr h x)

attribute [simp] GreenFunctor.one_mul GreenFunctor.mul_one GreenFunctor.res_map_one
  GreenFunctor.conj_map_one

/-- A **commutative Green functor** is a `GreenFunctor R G` whose multiplication on every subgroup
value `obj H` is commutative. -/
structure CommGreenFunctor (R : Type v) [CommSemiring R] (G : Type u) [Group G] [Finite G]
    extends GreenFunctor.{v, u, w} R G where
  /-- Commutativity of multiplication on each `obj H`. -/
  mul_comm : ∀ (H : Subgroup G) (x y : obj H), mul H x y = mul H y x

namespace GreenFunctor

section SemiringAPI

variable {R : Type v} [CommSemiring R] {G : Type u} [Group G] [Finite G]

/-- Morphism of Dress–Green functors: a morphism of underlying Mackey functors preserving units and
products at every subgroup `H ≤ G`. -/
@[ext]
structure Hom (Γ₁ Γ₂ : GreenFunctor.{v, u, w} R G)
    extends MackeyFunctor.Hom Γ₁.toMackeyFunctor Γ₂.toMackeyFunctor where
  /-- Preservation of levelwise units. -/
  map_one : ∀ H : Subgroup G, app H (Γ₁.one H) = Γ₂.one H
  /-- Preservation of levelwise products. -/
  map_mul : ∀ (H : Subgroup G) (x y : Γ₁.obj H),
    app H (Γ₁.mul H x y) = Γ₂.mul H (app H x) (app H y)

/-- Identity morphism of a Green functor. -/
def Hom.id (Γ : GreenFunctor.{v, u, w} R G) : Hom Γ Γ where
  toHom := MackeyFunctor.Hom.id Γ.toMackeyFunctor
  map_one _ := rfl
  map_mul _ _ _ := rfl

/-- Composition of morphisms of Green functors. -/
def Hom.comp {Γ₁ Γ₂ Γ₃ : GreenFunctor.{v, u, w} R G} (f : Hom Γ₁ Γ₂) (g : Hom Γ₂ Γ₃) :
    Hom Γ₁ Γ₃ where
  toHom := f.toHom.comp g.toHom
  map_one H := by
    rw [MackeyFunctor.Hom.comp_app, LinearMap.comp_apply, f.map_one H, g.map_one H]
  map_mul H x y := by
    simp [MackeyFunctor.Hom.comp_app, f.map_mul H x y, g.map_mul H]

/-- Category structure on `GreenFunctor R G`. -/
instance instCategory : Category (GreenFunctor.{v, u, w} R G) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := by exact Hom.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  comp_id _ := by exact Hom.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  assoc _ _ _ := by exact Hom.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- Canonical semiring structure on `Γ.obj H` induced by a `GreenFunctor`. -/
@[expose, instance_reducible]
def semiringOfObj (Γ : GreenFunctor.{v, u, w} R G) (H : Subgroup G) : Semiring (Γ.obj H) :=
  { Γ.toMackeyFunctor.addCommMonoid H with
    one := Γ.one H
    mul := fun x y ↦ Γ.mul H x y
    zero_mul := fun x ↦ by
      let _ := Γ.toMackeyFunctor.addCommMonoid H
      let _ := Γ.toMackeyFunctor.module H
      change (Γ.mul H 0) x = 0
      rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x ↦ by
      let _ := Γ.toMackeyFunctor.addCommMonoid H
      let _ := Γ.toMackeyFunctor.module H
      exact map_zero (Γ.mul H x)
    left_distrib := fun x y z ↦ by
      let _ := Γ.toMackeyFunctor.addCommMonoid H
      let _ := Γ.toMackeyFunctor.module H
      exact map_add (Γ.mul H x) y z
    right_distrib := fun x y z ↦ by
      let _ := Γ.toMackeyFunctor.addCommMonoid H
      let _ := Γ.toMackeyFunctor.module H
      change (Γ.mul H (x + y)) z = (Γ.mul H x) z + (Γ.mul H y) z
      rw [map_add, LinearMap.add_apply]
    one_mul := Γ.one_mul H
    mul_one := Γ.mul_one H
    mul_assoc := Γ.mul_assoc H }

/-- Relative index element `tr_H^K(1_H) ∈ Γ.obj K` for `H ≤ K`. -/
def indexElem (Γ : GreenFunctor.{v, u, w} R G) {H K : Subgroup G} (h : H ≤ K) : Γ.obj K :=
  Γ.tr h (Γ.one H)

/-- Unfolding formula for `GreenFunctor.indexElem`. -/
theorem indexElem_def (Γ : GreenFunctor.{v, u, w} R G) {H K : Subgroup G} (h : H ≤ K) :
    Γ.indexElem h = Γ.tr h (Γ.one H) := by rfl

/-- Left multiplication by `tr_H^K(1_H)` equals `tr_H^K ∘ res_H^K`. -/
theorem mul_indexElem_left (Γ : GreenFunctor.{v, u, w} R G) {H K : Subgroup G} (h : H ≤ K)
    (y : Γ.obj K) : Γ.mul K (Γ.indexElem h) y = Γ.tr h (Γ.res h y) := by
  rw [indexElem_def, ← Γ.tr_mul_res h (Γ.one H) y, Γ.one_mul]

/-- Right multiplication by `tr_H^K(1_H)` equals `tr_H^K ∘ res_H^K`. -/
theorem mul_indexElem_right (Γ : GreenFunctor.{v, u, w} R G) {H K : Subgroup G} (h : H ≤ K)
    (y : Γ.obj K) : Γ.mul K y (Γ.indexElem h) = Γ.tr h (Γ.res h y) := by
  rw [indexElem_def, ← Γ.tr_res_mul h (Γ.one H) y, Γ.mul_one]

end SemiringAPI

/-- Double-coset relative-index sum identity for `H, K ≤ L` in a finite group `G`. -/
theorem relIndex_doubleCoset_sum {G : Type u} [Group G] [Finite G]
    {H K L : Subgroup G} (hKL : K ≤ L) :
    H.relIndex L = ∑ᶠ D : DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L),
      (K ⊓ H.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom).relIndex K := by
  let _ : Fintype (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) :=
    Fintype.ofFinite _
  have hrel : (H.subgroupOf L).index = H.relIndex L := rfl
  have hmack : ∀ s : L, TauCeti.mackeySubgroup s (H.subgroupOf L) (K.subgroupOf L) =
      (K ⊓ H.map (MulAut.conj (s : G)).toMonoidHom).subgroupOf L := fun s ↦ by
    ext x
    simp only [TauCeti.mem_mackeySubgroup_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
      Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun ⟨hxK, hxH⟩ ↦ ⟨hxK, (s : G)⁻¹ * (x : G) * (s : G), ?_, ?_⟩,
      fun ⟨hxK, y, hyH, hyx⟩ ↦ ⟨hxK, ?_⟩⟩
    · simpa [Subgroup.mem_subgroupOf] using hxH
    · calc
        (s : G) * ((s : G)⁻¹ * (x : G) * (s : G)) * (s : G)⁻¹
            = ((s : G) * ((s : G)⁻¹ * ((x : G) * ((s : G) * (s : G)⁻¹)))) := by
              simp only [_root_.mul_assoc]
        _ = x := by rw [mul_inv_cancel, _root_.mul_one, mul_inv_cancel_left]
    · have hsy : ((s⁻¹ * x * s : L) : G) = y := by
        change (s : G)⁻¹ * (x : G) * (s : G) = y
        rw [← hyx]
        calc
          (s : G)⁻¹ * ((s : G) * y * (s : G)⁻¹) * (s : G)
              = ((s : G)⁻¹ * ((s : G) * (y * ((s : G)⁻¹ * (s : G))))) := by
                simp only [_root_.mul_assoc]
          _ = y := by rw [inv_mul_cancel, _root_.mul_one, inv_mul_cancel_left]
      change ((s⁻¹ * x * s : L) : G) ∈ H
      rw [hsy]
      exact hyH
  rw [finsum_eq_sum_of_fintype, ← hrel,
    TauCeti.index_eq_sum_relIndex_mackeySubgroup (H.subgroupOf L) (K.subgroupOf L)]
  exact Finset.sum_congr rfl fun D _ ↦ by
    rw [hmack (Quotient.out D), Subgroup.relIndex_subgroupOf hKL]

/-- Constant Dress–Green functor associated to an `R`-algebra `A`. -/
@[expose]
noncomputable def const (R : Type v) [CommSemiring R] (G : Type u) [Group G] [Finite G]
    (A : Type w) [Semiring A] [Algebra R A] : GreenFunctor.{v, u, w} R G where
  obj _ := A
  res _ := LinearMap.id
  tr {K H} _ := K.relIndex H • LinearMap.id
  conj _ _ := LinearMap.id
  res_refl _ := rfl
  res_comp _ _ := rfl
  tr_refl _ := by simp
  tr_comp {J K H} hJK hKH := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← mul_smul, mul_comm, Subgroup.relIndex_mul_relIndex J K H hJK hKH]
  conj_one _ _ := rfl
  conj_mul _ _ _ _ _ := rfl
  conj_mem _ _ := rfl
  conj_res _ _ _ _ _ := rfl
  conj_tr {K H K' H'} g _ hK hH _ := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.smul_apply]
    rw [← hK, ← hH, Subgroup.relIndex_map_map_of_injective K H (MulAut.conj g).injective]
  mackey {H K L} _ hKL := by
    let _ : Fintype (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) :=
      Fintype.ofFinite _
    rw [LinearMap.id_comp, finsum_eq_sum_of_fintype, relIndex_doubleCoset_sum hKL,
      finsum_eq_sum_of_fintype]
    ext a
    simp [LinearMap.sum_apply, Finset.sum_smul]
  one _ := (1 : A)
  mul _ := LinearMap.mul R A
  one_mul _ x := _root_.one_mul x
  mul_one _ x := _root_.mul_one x
  mul_assoc _ x y z := _root_.mul_assoc x y z
  res_map_one _ := rfl
  res_map_mul _ _ _ := rfl
  conj_map_one _ _ := rfl
  conj_map_mul _ _ _ _ := rfl
  tr_mul_res {H K} _ x y := by
    change H.relIndex K • (x * y) = (H.relIndex K • x) * y
    induction H.relIndex K with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul, add_mul, ih]
  tr_res_mul {H K} _ x y := by
    change H.relIndex K • (y * x) = y * (H.relIndex K • x)
    induction H.relIndex K with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul, mul_add, ih]

end GreenFunctor

namespace CommGreenFunctor

/-- Canonical commutative semiring structure on `Γ.obj H` for a `CommGreenFunctor`. -/
@[expose, instance_reducible]
def commSemiringOfObj {R : Type v} [CommSemiring R] {G : Type u} [Group G] [Finite G]
    (Γ : CommGreenFunctor.{v, u, w} R G) (H : Subgroup G) : CommSemiring (Γ.obj H) :=
  { Γ.toGreenFunctor.semiringOfObj H with
    mul_comm := fun x y ↦ Γ.mul_comm H x y }

/-- Canonical commutative ring structure on `Γ.obj H` for a `ℤ`-valued `CommGreenFunctor`. -/
@[expose, instance_reducible]
def commRingOfIntObj {G : Type u} [Group G] [Finite G]
    (Γ : CommGreenFunctor.{0, u, w} ℤ G) (H : Subgroup G) : CommRing (Γ.obj H) :=
  { MackeyFunctor.instAddCommGroupObj Γ.toMackeyFunctor H with
    one := Γ.one H
    mul := fun x y ↦ Γ.mul H x y
    zero_mul := fun x ↦ by
      let _ := Γ.toMackeyFunctor.addCommMonoid H
      let _ := Γ.toMackeyFunctor.module H
      change (Γ.mul H 0) x = 0
      rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x ↦ by
      let _ := Γ.toMackeyFunctor.addCommMonoid H
      let _ := Γ.toMackeyFunctor.module H
      exact map_zero (Γ.mul H x)
    left_distrib := fun x y z ↦ by
      let _ := Γ.toMackeyFunctor.addCommMonoid H
      let _ := Γ.toMackeyFunctor.module H
      exact map_add (Γ.mul H x) y z
    right_distrib := fun x y z ↦ by
      let _ := Γ.toMackeyFunctor.addCommMonoid H
      let _ := Γ.toMackeyFunctor.module H
      change (Γ.mul H (x + y)) z = (Γ.mul H x) z + (Γ.mul H y) z
      rw [map_add, LinearMap.add_apply]
    one_mul := Γ.one_mul H
    mul_one := Γ.mul_one H
    mul_assoc := Γ.mul_assoc H
    mul_comm := Γ.mul_comm H }

/-- Constant commutative Green functor associated to a commutative `R`-algebra `A`. -/
@[expose]
noncomputable def const (R : Type v) [CommSemiring R] (G : Type u) [Group G] [Finite G]
    (A : Type w) [CommSemiring A] [Algebra R A] : CommGreenFunctor.{v, u, w} R G where
  toGreenFunctor := GreenFunctor.const R G A
  mul_comm _ (x y : A) := _root_.mul_comm x y

end CommGreenFunctor

/-! ### 2. Tambara Functors and Multiplicative Norms on Finite Groups -/

section Tambara

/-- Canonical `K`-action on binary colorings `(K / H) → Bool` used in Tambara distributivity. -/
@[expose, instance_reducible]
def tambaraColorAction {G : Type u} [Group G] (H K : Subgroup G) :
    MulAction ↥K ((↥K ⧸ H.subgroupOf K) → Bool) where
  smul k φ q := φ (k⁻¹ • q)
  one_smul φ := funext fun q ↦ by change φ ((1 : ↥K)⁻¹ • q) = φ q; rw [inv_one, one_smul]
  mul_smul k₁ k₂ φ := funext fun q ↦ by
    change φ ((k₁ * k₂)⁻¹ • q) = φ (k₂⁻¹ • k₁⁻¹ • q); rw [mul_inv_rev, mul_smul]

/-- Evaluation of the left-translation action `tambaraColorAction`. -/
theorem tambaraColorAction_smul_apply {G : Type u} [Group G] (H K : Subgroup G)
    (k : ↥K) (φ : (↥K ⧸ H.subgroupOf K) → Bool) (q : ↥K ⧸ H.subgroupOf K) :
    let _ : MulAction ↥K ((↥K ⧸ H.subgroupOf K) → Bool) := tambaraColorAction H K
    (k • φ) q = φ (k⁻¹ • q) := rfl

/-- A **Tambara functor** on a finite group `G` refines a `ℤ`-valued `CommGreenFunctor` with
covariant multiplicative norm maps `norm : obj H → obj K` (`H ≤ K`) preserving `0`, `1`, and
multiplication, compatible with conjugation, satisfying the multiplicative double-coset Mackey
formula for `res ∘ norm`, and satisfying Tambara's additive-multiplicative distributivity formula
`norm_add` for `norm (x + y)`. -/
structure TambaraFunctor (G : Type u) [Group G] [Finite G]
    extends CommGreenFunctor.{0, u, w} ℤ G where
  /-- Multiplicative norm along a subgroup inclusion `H ≤ K`. -/
  norm : ∀ {H K : Subgroup G}, H ≤ K → obj H → obj K
  /-- Multiplicative norms preserve `0` (as `[K : H] ≥ 1`). -/
  norm_zero : ∀ {H K : Subgroup G} (h : H ≤ K),
    let _ : CommRing (obj H) := toCommGreenFunctor.commRingOfIntObj H
    let _ : CommRing (obj K) := toCommGreenFunctor.commRingOfIntObj K
    norm h 0 = 0
  /-- Multiplicative norms preserve `1`. -/
  norm_one : ∀ {H K : Subgroup G} (h : H ≤ K), norm h (one H) = one K
  /-- Multiplicative norms preserve products. -/
  norm_mul : ∀ {H K : Subgroup G} (h : H ≤ K) (x y : obj H),
    norm h (mul H x y) = mul K (norm h x) (norm h y)
  /-- Tambara's additive-multiplicative distributivity law for `norm h (x + y)`. -/
  norm_add : ∀ {H K : Subgroup G} (h : H ≤ K) (x y : obj H),
    let _ : AddCommMonoid (obj H) := toMackeyFunctor.addCommMonoid H
    let _ : AddCommMonoid (obj K) := toMackeyFunctor.addCommMonoid K
    let _ : MulAction ↥K ((↥K ⧸ H.subgroupOf K) → Bool) := tambaraColorAction H K
    norm h (x + y) =
      ∑ᶠ O : Quotient (MulAction.orbitRel ↥K ((↥K ⧸ H.subgroupOf K) → Bool)),
        let φ : (↥K ⧸ H.subgroupOf K) → Bool := Quotient.out O
        let L : Subgroup G := (MulAction.stabilizer ↥K φ).map K.subtype
        let _ : CommRing (obj L) := toCommGreenFunctor.commRingOfIntObj L
        tr (Subgroup.map_subtype_le (MulAction.stabilizer ↥K φ))
          (∏ᶠ D : DoubleCoset.Quotient (L.subgroupOf K : Set K) (H.subgroupOf K),
            let s : G := (Quotient.out D : K)
            norm inf_le_left
              (conj s (map_conj_inf_map_conj_inv_eq H L s)
                (res inf_le_left
                  (if φ (QuotientGroup.mk (Quotient.out D : K)) then x else y))))
  /-- Identity functoriality of multiplicative norms. -/
  norm_refl : ∀ (H : Subgroup G) (x : obj H), norm (le_rfl : H ≤ H) x = x
  /-- Transitivity of multiplicative norms across `H ≤ K ≤ L`. -/
  norm_trans : ∀ {H K L : Subgroup G} (hHK : H ≤ K) (hKL : K ≤ L) (x : obj H),
    norm hKL (norm hHK x) = norm (hHK.trans hKL) x
  /-- Conjugation intertwines multiplicative norms. -/
  conj_norm : ∀ {H K H' K' : Subgroup G} (g : G) (hHK : H ≤ K) (hH'K' : H' ≤ K')
    (hH : H.map (MulAut.conj g).toMonoidHom = H')
    (hK : K.map (MulAut.conj g).toMonoidHom = K') (x : obj H),
    conj g hK (norm hHK x) = norm hH'K' (conj g hH x)
  /-- Multiplicative double-coset Mackey decomposition for `res hBC (norm hAC x)`. -/
  res_norm_mackey : ∀ {A B C : Subgroup G} (hAC : A ≤ C) (hBC : B ≤ C) (x : obj A),
    let _ : CommRing (obj B) := toCommGreenFunctor.commRingOfIntObj B
    res hBC (norm hAC x) =
      ∏ᶠ D : DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C),
        let s : G := (Quotient.out D : C)
        norm inf_le_left
          (conj s (map_conj_inf_map_conj_inv_eq A B s) (res inf_le_left x))

namespace TambaraFunctor

section General

variable {G : Type u} [Group G] [Finite G]

/-- Morphism of Tambara functors: a morphism of underlying Green functors commuting with all
multiplicative norms. -/
@[ext]
structure Hom (T₁ T₂ : TambaraFunctor.{u, w} G)
    extends toGreenHom : GreenFunctor.Hom T₁.toGreenFunctor T₂.toGreenFunctor where
  /-- Commutation with multiplicative norms. -/
  map_norm : ∀ {H K : Subgroup G} (h : H ≤ K) (x : T₁.obj H),
    app K (T₁.norm h x) = T₂.norm h (app H x)

/-- Identity morphism of a Tambara functor. -/
def Hom.id (T : TambaraFunctor.{u, w} G) : Hom T T where
  toGreenHom := GreenFunctor.Hom.id T.toGreenFunctor
  map_norm _ _ := rfl

/-- Composition of morphisms of Tambara functors. -/
def Hom.comp {T₁ T₂ T₃ : TambaraFunctor.{u, w} G} (f : Hom T₁ T₂) (g : Hom T₂ T₃) :
    Hom T₁ T₃ where
  toGreenHom := f.toGreenHom.comp g.toGreenHom
  map_norm {H K} h x := by
    change (f.toHom.comp g.toHom).app K (T₁.norm h x) =
      T₃.norm h ((f.toHom.comp g.toHom).app H x)
    rw [MackeyFunctor.Hom.comp_app, MackeyFunctor.Hom.comp_app, LinearMap.comp_apply,
      LinearMap.comp_apply, f.map_norm h x, g.map_norm h]

/-- Category structure on `TambaraFunctor G`. -/
instance instCategory : Category (TambaraFunctor.{u, w} G) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := by exact Hom.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  comp_id _ := by exact Hom.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  assoc _ _ _ := by exact Hom.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- Type wrapper equipping `T.obj H` with its canonical `CommRing` instance. -/
@[expose]
def TambaraObj (T : TambaraFunctor.{u, w} G) (H : Subgroup G) : Type w := T.obj H

/-- Canonical `CommRing` structure on `TambaraObj T H`. -/
instance instCommRingTambaraObj (T : TambaraFunctor.{u, w} G) (H : Subgroup G) :
    CommRing (TambaraObj T H) :=
  T.toCommGreenFunctor.commRingOfIntObj H

/-- Bundled multiplicative `MonoidHom` associated to `T.norm h` on `TambaraObj`. -/
def normMonoidHom (T : TambaraFunctor.{u, w} G) {H K : Subgroup G} (h : H ≤ K) :
    TambaraObj T H →* TambaraObj T K where
  toFun := T.norm h
  map_one' := T.norm_one h
  map_mul' := T.norm_mul h

/-- Multiplicative double-coset relative-index product identity in any commutative monoid `M`:
`∏_{B s A ⊆ C} m^{[B : B ⊓ s A s⁻¹]} = m^{[C : A]}`. -/
theorem prod_doubleCoset_relIndex {A B C : Subgroup G} (_hAC : A ≤ C) (hBC : B ≤ C)
    {M : Type w} [CommMonoid M] (m : M) :
    (∏ᶠ D : DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C),
        m ^ ((B ⊓ A.map (MulAut.conj ((Quotient.out D : C) : G)).toMonoidHom).relIndex B)) =
      m ^ (A.relIndex C) := by
  let _ : Fintype (DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C)) :=
    Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum := GreenFunctor.relIndex_doubleCoset_sum (H := A) hBC
  rw [finsum_eq_sum_of_fintype] at hsum
  exact hsum.symm

end General

private theorem const_norm_add_formula {G : Type u} [Group G] [Finite G]
    {A : Type w} [CommRing A] {H K : Subgroup G} (_hHK : H ≤ K) (x y : A) :
    let _ : MulAction ↥K ((↥K ⧸ H.subgroupOf K) → Bool) := tambaraColorAction H K
    (x + y) ^ H.relIndex K =
      ∑ᶠ O : Quotient (MulAction.orbitRel ↥K ((↥K ⧸ H.subgroupOf K) → Bool)),
        let φ : (↥K ⧸ H.subgroupOf K) → Bool := Quotient.out O
        let L : Subgroup G := (MulAction.stabilizer ↥K φ).map K.subtype
        L.relIndex K •
          (∏ᶠ D : DoubleCoset.Quotient (L.subgroupOf K : Set K) (H.subgroupOf K),
            (if φ (QuotientGroup.mk (Quotient.out D : K)) then x else y) ^
              (L ⊓ H.map (MulAut.conj ((Quotient.out D : K) : G)).toMonoidHom).relIndex L) := by
  classical
  let _ : MulAction ↥K ((↥K ⧸ H.subgroupOf K) → Bool) := tambaraColorAction H K
  let Q := ↥K ⧸ H.subgroupOf K
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (Q → Bool) := Fintype.ofFinite (Q → Bool)
  let _ : Fintype (Quotient (MulAction.orbitRel ↥K (Q → Bool))) := Fintype.ofFinite _
  have hexp : (x + y) ^ H.relIndex K =
      ∑ φ : Q → Bool, ∏ q : Q, (if φ q then x else y) := by
    have hcard : H.relIndex K = Fintype.card Q := Nat.card_eq_fintype_card
    rw [hcard, ← Finset.card_univ, ← Finset.prod_const]
    have hadd := Fintype.prod_add (fun _ : Q ↦ x) (fun _ : Q ↦ y)
    let hpow : Finset Q ≃ (Q → Bool) :=
      { toFun := fun s q ↦ decide (q ∈ s)
        invFun := fun φ ↦ Finset.univ.filter (fun q ↦ φ q = true)
        left_inv := fun s ↦ by ext q; simp
        right_inv := fun φ ↦ by ext q; simp }
    refine hadd.trans (Fintype.sum_equiv hpow _ _ fun s ↦ ?_)
    have hp := Finset.prod_piecewise (Finset.univ : Finset Q) s (fun _ ↦ x) (fun _ ↦ y)
    simp only [Finset.univ_inter] at hp
    have hc : (∏ _q ∈ s, x) * ∏ _q ∈ sᶜ, y =
        ∏ q : Q, s.piecewise (fun _ ↦ x) (fun _ ↦ y) q := by
      rw [Finset.compl_eq_univ_sdiff]; exact hp.symm
    refine hc.trans (Finset.prod_congr rfl fun q _ ↦ ?_)
    change s.piecewise (fun _ ↦ x) (fun _ ↦ y) q = if decide (q ∈ s) = true then x else y
    by_cases hq : q ∈ s <;> simp [Finset.piecewise, hq]
  have hprod_smul : ∀ (k : ↥K) (ψ : Q → Bool),
      (∏ q : Q, (if (k • ψ) q then x else y)) = ∏ q : Q, (if ψ q then x else y) := fun k ψ ↦ by
    let ek : Q ≃ Q := MulAction.toPerm k⁻¹
    exact Fintype.prod_equiv ek _ _ fun q ↦ by
      rw [tambaraColorAction_smul_apply]; rfl
  have horb_sum : (∑ φ : Q → Bool, ∏ q : Q, (if φ q then x else y)) =
      ∑ᶠ O : Quotient (MulAction.orbitRel ↥K (Q → Bool)),
        let φ := Quotient.out O
        ((MulAction.stabilizer ↥K φ).map K.subtype).relIndex K •
          ∏ q : Q, (if φ q then x else y) := by
    rw [finsum_eq_sum_of_fintype]
    let eSig := MulAction.selfEquivSigmaOrbits ↥K (Q → Bool)
    let fSig : (ω : Quotient (MulAction.orbitRel ↥K (Q → Bool))) ×
        ↑(MulAction.orbit ↥K (Quotient.out ω)) → A :=
      fun ⟨_, ω⟩ ↦ ∏ q : Q, (if ω.1 q then x else y)
    have hsplit : (∑ φ : Q → Bool, ∏ q : Q, (if φ q then x else y)) =
        ∑ O : Quotient (MulAction.orbitRel ↥K (Q → Bool)),
          ∑ ω : ↑(MulAction.orbit ↥K (Quotient.out O)),
            ∏ q : Q, (if ω.1 q then x else y) :=
      (Fintype.sum_equiv eSig _ fSig fun _ ↦ rfl).trans (Fintype.sum_sigma fSig)
    refine hsplit.trans (Finset.sum_congr rfl fun O _ ↦ ?_)
    let φ := Quotient.out O
    have hconst : ∀ ω : ↑(MulAction.orbit ↥K φ),
        (∏ q : Q, (if ω.1 q then x else y)) = ∏ q : Q, (if φ q then x else y) := by
      intro ⟨ψ, k, hk⟩
      have hk' : ψ = k • φ := hk.symm
      subst hk'; exact hprod_smul k φ
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    congr 1
    have hc1 : Nat.card (MulAction.orbit ↥K φ) =
        Nat.card (↥K ⧸ MulAction.stabilizer ↥K φ) :=
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer ↥K φ)
    have hc2 : ((MulAction.stabilizer ↥K φ).map K.subtype).subgroupOf K =
        MulAction.stabilizer ↥K φ := by ext z; simp [Subgroup.mem_subgroupOf]
    exact hc1.trans (congrArg Subgroup.index hc2.symm)
  have hdc_prod : ∀ φ : Q → Bool,
      let L : Subgroup G := (MulAction.stabilizer ↥K φ).map K.subtype
      (∏ᶠ D : DoubleCoset.Quotient (L.subgroupOf K : Set K) (H.subgroupOf K),
        (if φ (QuotientGroup.mk (Quotient.out D : K)) then x else y) ^
          (L ⊓ H.map (MulAut.conj ((Quotient.out D : K) : G)).toMonoidHom).relIndex L) =
      ∏ q : Q, (if φ q then x else y) := by
    intro φ L
    let _ : Fintype (DoubleCoset.Quotient (L.subgroupOf K : Set K) (H.subgroupOf K)) :=
      Fintype.ofFinite _
    let _ : MulAction ↥(L.subgroupOf K) Q :=
      MulAction.compHom Q (L.subgroupOf K).subtype
    have hinv_phi : ∀ (l : ↥(L.subgroupOf K)) (q : Q), φ ((l : ↥K) • q) = φ q := fun l q ↦ by
      have hl : (l : ↥K) ∈ MulAction.stabilizer ↥K φ := by
        have hmem : ((l : ↥K) : G) ∈ L := l.2
        rcases hmem with ⟨k, hk, hkg⟩
        exact (Subtype.ext hkg) ▸ hk
      have hact := congrFun hl ((l : ↥K) • q)
      rw [tambaraColorAction_smul_apply, inv_smul_smul] at hact
      exact hact.symm
    let toDC : Q → DoubleCoset.Quotient (L.subgroupOf K : Set K) (H.subgroupOf K) :=
      Quotient.lift (fun k : ↥K ↦ DoubleCoset.mk (L.subgroupOf K) (H.subgroupOf K) k)
        (fun k₁ k₂ hk ↦ DoubleCoset.eq.mpr ⟨1, one_mem _, (k₁⁻¹ * k₂), by
          simpa [QuotientGroup.leftRel_apply] using hk, by group⟩)
    have hfiber : ∀ D : DoubleCoset.Quotient (L.subgroupOf K : Set K) (H.subgroupOf K),
        (∏ q ∈ Finset.univ.filter (fun q ↦ toDC q = D), (if φ q then x else y)) =
          (if φ (QuotientGroup.mk (Quotient.out D : K)) then x else y) ^
            (L ⊓ H.map (MulAut.conj ((Quotient.out D : K) : G)).toMonoidHom).relIndex L := by
      intro D
      let qD : Q := QuotientGroup.mk (Quotient.out D : K)
      have hconstD : ∀ q ∈ Finset.univ.filter (fun q ↦ toDC q = D), φ q = φ qD := by
        intro q hq
        rw [Finset.mem_filter] at hq
        induction q using QuotientGroup.induction_on with | H k =>
        have hd : DoubleCoset.mk (L.subgroupOf K) (H.subgroupOf K) k =
            DoubleCoset.mk (L.subgroupOf K) (H.subgroupOf K) (Quotient.out D : K) := by
          simpa [toDC] using hq.2.trans (DoubleCoset.out_eq' D).symm
        rcases DoubleCoset.eq.mp hd with ⟨l, hl, h, hh, hlk⟩
        have hql : qD = l • (QuotientGroup.mk k : Q) := by
          change QuotientGroup.mk (Quotient.out D : K) = QuotientGroup.mk (l * k)
          rw [hlk, mul_assoc]
          exact QuotientGroup.eq.mpr (by
            have hinv0 : (l * (k * h))⁻¹ * (l * k) = h⁻¹ := by group
            rw [hinv0]; exact inv_mem hh)
        rw [hql]; exact (hinv_phi ⟨l, hl⟩ (QuotientGroup.mk k)).symm
      have hprod_const : (∏ q ∈ Finset.univ.filter (fun q ↦ toDC q = D),
            (if φ q then x else y)) =
          (if φ qD then x else y) ^ (Finset.univ.filter (fun q ↦ toDC q = D)).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun q hq ↦ by rw [hconstD q hq]
      rw [hprod_const]; congr 1
      have hcardEq : (Finset.univ.filter (fun q ↦ toDC q = D)).card =
          Nat.card (MulAction.orbit ↥(L.subgroupOf K) qD) := by
        have hcoe : (Finset.univ.filter (fun q ↦ toDC q = D)).card =
            Nat.card { q : Q // toDC q = D } := by
          rw [Nat.card_eq_fintype_card]
          exact (Fintype.card_subtype (fun q ↦ toDC q = D)).symm
        rw [hcoe]
        refine Nat.card_congr ⟨fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
        · induction q using QuotientGroup.induction_on with | H k =>
          have hd : DoubleCoset.mk (L.subgroupOf K) (H.subgroupOf K) k =
              DoubleCoset.mk (L.subgroupOf K) (H.subgroupOf K) (Quotient.out D : K) := by
            simpa [toDC] using hq.trans (DoubleCoset.out_eq' D).symm
          rcases DoubleCoset.eq.mp hd with ⟨l, hl, h, hh, hlk⟩
          refine ⟨⟨l⁻¹, inv_mem hl⟩, ?_⟩
          change QuotientGroup.mk (l⁻¹ * (Quotient.out D : K)) = QuotientGroup.mk k
          rw [hlk]
          exact QuotientGroup.eq.mpr (by
            have hhh : (l⁻¹ * (l * k * h))⁻¹ * k = h⁻¹ := by group
            rw [hhh]; exact inv_mem hh)
        · rcases hq with ⟨⟨l, hl⟩, rfl⟩
          change toDC (QuotientGroup.mk (l * Quotient.out D)) = D
          have hql : toDC (QuotientGroup.mk (l * Quotient.out D)) =
              DoubleCoset.mk (L.subgroupOf K) (H.subgroupOf K) (l * Quotient.out D) := rfl
          have heq : DoubleCoset.mk (L.subgroupOf K) (H.subgroupOf K) (l * Quotient.out D) =
              DoubleCoset.mk (L.subgroupOf K) (H.subgroupOf K) (Quotient.out D) :=
            DoubleCoset.eq.mpr ⟨l⁻¹, inv_mem hl, 1, one_mem _, by group⟩
          exact hql.trans (heq.trans (DoubleCoset.out_eq' D))
      rw [hcardEq, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer ↥(L.subgroupOf K) qD)]
      have hst : MulAction.stabilizer ↥(L.subgroupOf K) qD =
          ((L ⊓ H.map (MulAut.conj ((Quotient.out D : K) : G)).toMonoidHom).subgroupOf K).subgroupOf
            (L.subgroupOf K) := by
        ext ⟨l, hl⟩
        simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
          Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        change QuotientGroup.mk (l * Quotient.out D) = QuotientGroup.mk (Quotient.out D) ↔ _
        rw [QuotientGroup.eq]
        constructor
        · intro hmem
          refine ⟨hl, ((Quotient.out D : K) : G)⁻¹ * (l : G) * ((Quotient.out D : K) : G),
            ?_, ?_⟩
          · have hh : (Quotient.out D : K)⁻¹ * l⁻¹ * (Quotient.out D : K) ∈ H.subgroupOf K := by
              have hm : (l * Quotient.out D)⁻¹ * Quotient.out D ∈ H.subgroupOf K := hmem
              have hinv0 : (l * Quotient.out D)⁻¹ * Quotient.out D =
                  (Quotient.out D : K)⁻¹ * l⁻¹ * (Quotient.out D : K) := by group
              exact hinv0 ▸ hm
            have hh' := inv_mem hh
            have hinv' : ((Quotient.out D : K)⁻¹ * l⁻¹ * (Quotient.out D : K))⁻¹ =
                (Quotient.out D : K)⁻¹ * l * (Quotient.out D : K) := by group
            rw [hinv'] at hh'
            exact hh'
          · group
        · rintro ⟨_, y, hyH, hy⟩
          have hinv : (Quotient.out D : K)⁻¹ * l⁻¹ * (Quotient.out D : K) ∈ H.subgroupOf K := by
            rw [Subgroup.mem_subgroupOf]
            change ((Quotient.out D : K) : G)⁻¹ * (l : G)⁻¹ * ((Quotient.out D : K) : G) ∈ H
            have hy' : (l : G)⁻¹ =
                ((Quotient.out D : K) : G) * y⁻¹ * ((Quotient.out D : K) : G)⁻¹ := by
              rw [← hy]; group
            rw [hy']
            simpa [mul_assoc] using inv_mem hyH
          have hinv' : (l * Quotient.out D)⁻¹ * Quotient.out D =
              (Quotient.out D : K)⁻¹ * l⁻¹ * (Quotient.out D : K) := by group
          rwa [hinv']
      have hidx1 : Nat.card (↥(L.subgroupOf K) ⧸ MulAction.stabilizer ↥(L.subgroupOf K) qD) =
          (MulAction.stabilizer ↥(L.subgroupOf K) qD).index := rfl
      rw [hidx1, hst]
      have hKL : L ≤ K := by intro g hg; rcases hg with ⟨k, _, rfl⟩; exact k.2
      exact Subgroup.relIndex_subgroupOf
        (H := L ⊓ H.map (MulAut.conj ((Quotient.out D : K) : G)).toMonoidHom) hKL
    rw [finprod_eq_prod_of_fintype]
    rw [← Finset.prod_fiberwise_of_maps_to (fun q _ ↦ Finset.mem_univ (toDC q))
      (fun q ↦ if φ q then x else y)]
    exact (Finset.prod_congr rfl fun D _ ↦ hfiber D).symm
  exact hexp.trans (horb_sum.trans
    (finsum_congr fun O ↦ congrArg _ (hdc_prod (Quotient.out O)).symm))

/-- Constant Tambara functor associated to a commutative ring `A`, with `norm_H^K(a) = a^{[K : H]}`
given by powering by the subgroup relative index `H.relIndex K`. -/
@[expose]
noncomputable def const (G : Type u) [Group G] [Finite G] (A : Type w) [instA : CommRing A] :
    TambaraFunctor.{u, w} G where
  toCommGreenFunctor := CommGreenFunctor.const ℤ G A
  norm {H K} _ (a : A) := (a ^ H.relIndex K : A)
  norm_zero {H K} _ := by
    let _ : Fintype (↥K ⧸ H.subgroupOf K) := Fintype.ofFinite _
    have hpos : 0 < H.relIndex K := by
      change 0 < Nat.card (↥K ⧸ H.subgroupOf K)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩
    change (0 : A) ^ H.relIndex K = (0 : A)
    exact zero_pow (Nat.ne_of_gt hpos)
  norm_one {H K} _ := by
    change (1 : A) ^ H.relIndex K = (1 : A)
    exact one_pow (H.relIndex K)
  norm_mul {H K} _ (x y : A) := mul_pow x y (H.relIndex K)
  norm_add {H K} hHK (x y : A) := by
    let _ : AddCommMonoid A := (CommGreenFunctor.const ℤ G A).toMackeyFunctor.addCommMonoid H
    let _ : AddCommMonoid A := (CommGreenFunctor.const ℤ G A).toMackeyFunctor.addCommMonoid K
    let _ : MulAction ↥K ((↥K ⧸ H.subgroupOf K) → Bool) := tambaraColorAction H K
    let powA : A → ℕ → A :=
      @HPow.hPow A ℕ A (@instHPow A ℕ (@NPow.toPow A instA.toCommSemiring.toMonoid.toNPow))
    have hmain := const_norm_add_formula (G := G) (A := A) hHK x y
    change powA (x + y) (H.relIndex K) = _
    refine hmain.trans (finsum_congr fun O ↦ ?_)
    let φ := Quotient.out O
    let L : Subgroup G := (MulAction.stabilizer ↥K φ).map K.subtype
    let QDC := DoubleCoset.Quotient (L.subgroupOf K : Set K) (H.subgroupOf K)
    let Rloc : CommMonoid A :=
      ((CommGreenFunctor.const ℤ G A).commRingOfIntObj L).toCommMonoid
    let eM : @MulEquiv A A Rloc.toMul instA.toCommSemiring.toCommMonoid.toMul :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl }
    let fDC : QDC → A := fun D ↦
      powA (if φ (QuotientGroup.mk (Quotient.out D : K)) then x else y)
        ((L ⊓ H.map (MulAut.conj ((Quotient.out D : K) : G)).toMonoidHom).relIndex L)
    have hfp : @finprod A QDC Rloc fDC = @finprod A QDC instA.toCommSemiring.toCommMonoid fDC :=
      @MulEquiv.map_finprod A A QDC Rloc instA.toCommSemiring.toCommMonoid eM fDC
    change L.relIndex K • @finprod A QDC instA.toCommSemiring.toCommMonoid fDC =
      ((CommGreenFunctor.const ℤ G A).tr (Subgroup.map_subtype_le _)
        (@finprod A QDC Rloc fDC) : A)
    rw [hfp]; rfl
  norm_refl H (x : A) := by
    change (x ^ H.relIndex H : A) = x
    rw [Subgroup.relIndex_self, pow_one]
  norm_trans {H K L} hHK hKL (x : A) := by
    change ((x ^ H.relIndex K : A) ^ K.relIndex L : A) = (x ^ H.relIndex L : A)
    rw [← pow_mul, Subgroup.relIndex_mul_relIndex H K L hHK hKL]
  conj_norm {H K H' K'} g _ _ hH hK (x : A) := by
    change (x ^ H.relIndex K : A) = (x ^ H'.relIndex K' : A)
    rw [← hH, ← hK, Subgroup.relIndex_map_map_of_injective H K (MulAut.conj g).injective]
  res_norm_mackey {A' B' C'} hAC hBC (x : A) := by
    let Q := DoubleCoset.Quotient (B'.subgroupOf C' : Set C') (A'.subgroupOf C')
    let powA : A → ℕ → A :=
      @HPow.hPow A ℕ A (@instHPow A ℕ (@NPow.toPow A instA.toCommSemiring.toMonoid.toNPow))
    let f : Q → A := fun D ↦
      powA x ((B' ⊓ A'.map (MulAut.conj ((Quotient.out D : C') : G)).toMonoidHom).relIndex B')
    let Rloc : CommMonoid A := ((CommGreenFunctor.const ℤ G A).commRingOfIntObj B').toCommMonoid
    let e : @MulEquiv A A Rloc.toMul instA.toCommSemiring.toCommMonoid.toMul :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hm : @finprod A Q Rloc f = @finprod A Q instA.toCommSemiring.toCommMonoid f :=
      @MulEquiv.map_finprod A A Q Rloc instA.toCommSemiring.toCommMonoid e f
    have hp : @finprod A Q instA.toCommSemiring.toCommMonoid f = powA x (A'.relIndex C') :=
      @prod_doubleCoset_relIndex G _ _ A' B' C' hAC hBC A instA.toCommSemiring.toCommMonoid x
    change powA x (A'.relIndex C') = @finprod A Q Rloc f
    exact hp.symm.trans hm.symm

/-- Evaluation of the multiplicative norm on `TambaraFunctor.const G A`. -/
@[simp, grind =]
theorem const_norm_apply (G : Type u) [Group G] [Finite G] (A : Type w) [CommRing A]
    {H K : Subgroup G} (h : H ≤ K) (a : A) :
    (const G A).norm h a = a ^ H.relIndex K := rfl

/-- On `C₂ = Multiplicative (ZMod 2)` and `ℤ`, the multiplicative Tambara norm `⊥ ≤ ⊤` sends `3`
to `3² = 9` whereas the additive transfer sends `3` to `2 · 3 = 6`, strictly separating `norm` from
`tr`. -/
theorem const_norm_ne_tr_zmod2 :
    (const (Multiplicative (ZMod 2)) ℤ).norm
        (bot_le : (⊥ : Subgroup (Multiplicative (ZMod 2))) ≤ ⊤) (3 : ℤ) ≠
      (const (Multiplicative (ZMod 2)) ℤ).tr
        (bot_le : (⊥ : Subgroup (Multiplicative (ZMod 2))) ≤ ⊤) (3 : ℤ) := by
  have hrel : (⊥ : Subgroup (Multiplicative (ZMod 2))).relIndex ⊤ = 2 := by
    rw [Subgroup.relIndex_top_right, Subgroup.index_bot]
    simp
  rw [const_norm_apply]
  change (3 : ℤ) ^ (⊥ : Subgroup (Multiplicative (ZMod 2))).relIndex ⊤ ≠
    ((⊥ : Subgroup (Multiplicative (ZMod 2))).relIndex ⊤) • (3 : ℤ)
  rw [hrel]
  decide

end TambaraFunctor

end Tambara

end PaperLib.AlgebraicTopology.EquivariantMackey
