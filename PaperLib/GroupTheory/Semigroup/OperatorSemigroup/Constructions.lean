module

public import PaperLib.GroupTheory.Semigroup.OperatorSemigroup.Defs
public import PaperLib.GroupTheory.Semigroup.OperatorSemigroup.ThetaMorphism
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Closure
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Continuous

/-!
# Concrete Operator Semigroups and Operator-Relation Morphisms

This module constructs standard algebraic, topological, and differential examples of unary
operator semigroups and operator-relation morphisms:

1. **Polynomial evaluation operator semigroups (`polyEvalSemigroup`)**: identification of
   singleton spans with `Algebra.adjoin`, equivalence of `T`-morphisms with `B`-algebra
   homomorphisms (and automorphisms/isomorphisms in the algebraic and finite separable cases),
   and characterization of `arrowUpper` and `biArrowClass` for algebraic and transcendental
   elements.
2. **Polynomial evaluation `θ`-relations (`polyEvalThetaRel`)**: lifting base-ring
   homomorphisms and field isomorphisms to `θ`-morphisms between singleton spans.
3. **Topological closure operator semigroups (`closureSemigroup`, `closureThetaRel`)**:
   equivalence of continuity of self-maps and general maps `X → Y` with `T`-morphisms and
   `θ`-morphisms via `inducedClosureMap`, plus functional `graphOn` characterization and a
   separation example on `Fin 2` where no functional `θ` exists.
4. **Differential ring operator semigroups (`derivationSemigroup`, `derivationThetaRel`)**:
   characterization of differential ideals via `tSpan` and of differential ring homomorphisms
   via `IsThetaMorphism`, plus functional `graphOn` characterization and a separation example
   comparing `(ℤ, 0)` with `(ℤ[X], d/dX)`.
-/

public section

namespace Semigroup.OperatorSemigroup

/-! ### 1. Polynomial Evaluation Operator Semigroups -/

section PolyEval

section Basic

/-- The operator semigroup on a `B`-algebra `F` consisting of all polynomial evaluation maps
`a ↦ Polynomial.aeval a p` for `p : Polynomial B`. -/
def polyEvalSemigroup (B F : Type*) [CommSemiring B] [Semiring F] [Algebra B F] :
    OperatorSemigroup F where
  carrier := {f : F → F | ∃ p : Polynomial B, f = fun a ↦ Polynomial.aeval a p}
  comp_mem' := by
    rintro f g ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨p.comp q, funext fun a ↦ ?_⟩
    exact (Polynomial.aeval_comp a).symm

/-- Definitional equation for `polyEvalSemigroup`. -/
theorem polyEvalSemigroup_def (B F : Type*) [CommSemiring B] [Semiring F] [Algebra B F] :
    (polyEvalSemigroup B F : Set (F → F)) =
      {f : F → F | ∃ p : Polynomial B, f = fun a ↦ Polynomial.aeval a p} := by
  rfl

theorem mem_polyEvalSemigroup_iff {B F : Type*} [CommSemiring B] [Semiring F]
    [Algebra B F] {f : F → F} :
    f ∈ polyEvalSemigroup B F ↔ ∃ p : Polynomial B, f = fun a ↦ Polynomial.aeval a p := by
  rfl

/-- The identity map belongs to `polyEvalSemigroup B F` (via `Polynomial.X`). -/
theorem id_mem_polyEvalSemigroup (B F : Type*) [CommSemiring B] [Semiring F] [Algebra B F] :
    _root_.id ∈ polyEvalSemigroup B F :=
  ⟨Polynomial.X, funext fun a ↦ by simp⟩

end Basic

section CommRingSpan

variable {B F : Type*} [CommRing B] [CommRing F] [Algebra B F]

/-- The `polyEvalSemigroup B F`-span of a singleton `{u}` equals the underlying set of the
subalgebra `Algebra.adjoin B {u}`. -/
theorem tSpan_singleton_polyEvalSemigroup (u : F) :
    (polyEvalSemigroup B F).tSpan {u} = (Algebra.adjoin B {u} : Set F) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  ext a
  simp only [mem_tSpan_iff, mem_polyEvalSemigroup_iff, Set.mem_singleton_iff,
    SetLike.mem_coe, AlgHom.mem_range]
  constructor
  · rintro ⟨f, ⟨p, rfl⟩, v, rfl, rfl⟩
    exact ⟨p, rfl⟩
  · rintro ⟨p, hp⟩
    exact ⟨fun a ↦ Polynomial.aeval a p, ⟨p, rfl⟩, u, rfl, hp⟩

/-- Characterization of `T`-morphisms between singleton spans of `polyEvalSemigroup B F` as
maps induced by `B`-algebra homomorphisms `Algebra.adjoin B {u} →ₐ[B] Algebra.adjoin B {v}`. -/
theorem isTMorphism_polyEvalSemigroup_iff_algHom {u v : F}
    (σ : (polyEvalSemigroup B F).tSpan {u} → (polyEvalSemigroup B F).tSpan {v}) :
    (polyEvalSemigroup B F).IsTMorphism
        ((polyEvalSemigroup B F).tSpan {u}) ((polyEvalSemigroup B F).tSpan {v}) σ ↔
      ∃ f : Algebra.adjoin B {u} →ₐ[B] Algebra.adjoin B {v},
        ∀ x : (polyEvalSemigroup B F).tSpan {u},
          (σ x : F) = f ⟨x.1, (tSpan_singleton_polyEvalSemigroup (B := B) u).subset x.2⟩ := by
  let S₁ := (polyEvalSemigroup B F).tSpan {u}
  let S₂ := (polyEvalSemigroup B F).tSpan {v}
  have hS₁ : (polyEvalSemigroup B F).IsTSpace S₁ := (polyEvalSemigroup B F).isTSpace_tSpan {u}
  have hS₂ : (polyEvalSemigroup B F).IsTSpace S₂ := (polyEvalSemigroup B F).isTSpace_tSpan {v}
  have hadj : ∀ {w a : F}, a ∈ Algebra.adjoin B {w} → a ∈ (polyEvalSemigroup B F).tSpan {w} :=
    fun ha ↦ (tSpan_singleton_polyEvalSemigroup (B := B) _).symm.subset ha
  have hsub : ∀ {w : F} {x : (polyEvalSemigroup B F).tSpan {w}},
      x.1 ∈ Algebra.adjoin B {w} :=
    fun {w} {x} ↦ (tSpan_singleton_polyEvalSemigroup (B := B) w).subset x.2
  constructor
  · intro hσ
    have hu : u ∈ S₁ := subset_tSpan_of_id_mem (id_mem_polyEvalSemigroup B F) {u} rfl
    let w : F := (σ ⟨u, hu⟩ : F)
    have hpoly : ∀ p : Polynomial B, ∀ hp : Polynomial.aeval u p ∈ S₁,
        (σ ⟨Polynomial.aeval u p, hp⟩ : F) = Polynomial.aeval w p := by
      intro p hp
      have hpT : (fun a ↦ Polynomial.aeval a p) ∈ polyEvalSemigroup B F := ⟨p, rfl⟩
      exact hσ.coe_apply hpT ⟨u, hu⟩
    have hσ_eq : ∀ {a b : F} (ha : a ∈ S₁) (hb : b ∈ S₁), a = b →
        (σ ⟨a, ha⟩ : F) = (σ ⟨b, hb⟩ : F) := by
      rintro a b ha hb rfl
      rfl
    have hp_mem : ∀ r : Polynomial B, Polynomial.aeval u r ∈ S₁ := fun r ↦
      hadj (by rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]; exact ⟨r, rfl⟩)
    let toF : Algebra.adjoin B {u} → Algebra.adjoin B {v} := fun x ↦
      ⟨(σ ⟨x.1, hadj x.2⟩ : F), hsub⟩
    have hmap_add : ∀ x y : Algebra.adjoin B {u}, toF (x + y) = toF x + toF y := by
      intro x y
      obtain ⟨p, hp⟩ : ∃ p : Polynomial B, Polynomial.aeval u p = x.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using x.2
      obtain ⟨q, hq⟩ : ∃ q : Polynomial B, Polynomial.aeval u q = y.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using y.2
      apply Subtype.ext
      have hxy : (x + y : Algebra.adjoin B {u}).1 = Polynomial.aeval u (p + q) := by
        change x.1 + y.1 = _; rw [← hp, ← hq, map_add]
      have hx' : (x : F) = Polynomial.aeval u p := hp.symm
      have hy' : (y : F) = Polynomial.aeval u q := hq.symm
      change (σ ⟨(x + y : Algebra.adjoin B {u}).1, _⟩ : F) =
        (σ ⟨x.1, _⟩ : F) + (σ ⟨y.1, _⟩ : F)
      rw [hσ_eq _ (hp_mem (p + q)) hxy, hσ_eq _ (hp_mem p) hx', hσ_eq _ (hp_mem q) hy',
        hpoly (p + q) _, hpoly p _, hpoly q _, map_add]
    have hmap_mul : ∀ x y : Algebra.adjoin B {u}, toF (x * y) = toF x * toF y := by
      intro x y
      obtain ⟨p, hp⟩ : ∃ p : Polynomial B, Polynomial.aeval u p = x.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using x.2
      obtain ⟨q, hq⟩ : ∃ q : Polynomial B, Polynomial.aeval u q = y.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using y.2
      apply Subtype.ext
      have hxy : (x * y : Algebra.adjoin B {u}).1 = Polynomial.aeval u (p * q) := by
        change x.1 * y.1 = _; rw [← hp, ← hq, map_mul]
      have hx' : (x : F) = Polynomial.aeval u p := hp.symm
      have hy' : (y : F) = Polynomial.aeval u q := hq.symm
      change (σ ⟨(x * y : Algebra.adjoin B {u}).1, _⟩ : F) =
        (σ ⟨x.1, _⟩ : F) * (σ ⟨y.1, _⟩ : F)
      rw [hσ_eq _ (hp_mem (p * q)) hxy, hσ_eq _ (hp_mem p) hx', hσ_eq _ (hp_mem q) hy',
        hpoly (p * q) _, hpoly p _, hpoly q _, map_mul]
    have hcomm : ∀ c : B, toF (algebraMap B (Algebra.adjoin B {u}) c) =
        algebraMap B (Algebra.adjoin B {v}) c := by
      intro c
      apply Subtype.ext
      have hc : (algebraMap B (Algebra.adjoin B {u}) c : F) =
          Polynomial.aeval u (Polynomial.C c) := by
        change algebraMap B F c = _; simp
      change (σ ⟨(algebraMap B (Algebra.adjoin B {u}) c : F), _⟩ : F) = algebraMap B F c
      rw [hσ_eq _ (hp_mem (Polynomial.C c)) hc, hpoly (Polynomial.C c) _]
      simp
    refine ⟨{ toFun := toF
              map_one' := by simpa using hcomm 1
              map_mul' := hmap_mul
              map_zero' := by simpa using hcomm 0
              map_add' := hmap_add
              commutes' := hcomm }, fun x ↦ rfl⟩
  · rintro ⟨f, hf⟩
    rw [isTMorphism_iff_of_isTSpace hS₁ hS₂]
    rintro g ⟨p, rfl⟩ a
    have hmem : Polynomial.aeval a.1 p =
        ((Polynomial.aeval (⟨a.1, hsub⟩ : Algebra.adjoin B {u}) p :
          Algebra.adjoin B {u}) : F) := by
      simp
    rw [hf ⟨Polynomial.aeval a.1 p, hS₁.apply_mem a.2 ⟨p, rfl⟩⟩, hf a]
    have harg : (⟨(⟨Polynomial.aeval a.1 p, hS₁.apply_mem a.2 ⟨p, rfl⟩⟩ : S₁).1,
        (tSpan_singleton_polyEvalSemigroup (B := B) u).subset
          (hS₁.apply_mem a.2 ⟨p, rfl⟩)⟩ : Algebra.adjoin B {u}) =
        Polynomial.aeval ⟨a.1, hsub⟩ p :=
      Subtype.ext hmem
    rw [harg, ← Polynomial.aeval_algHom_apply f ⟨a.1, hsub⟩ p]
    simp

/-- Characterization of `T`-morphisms between singleton spans of `polyEvalSemigroup B F` as
maps preserving `+`, `*`, and fixing `algebraMap B F c` for all `c : B`. -/
theorem isTMorphism_polyEvalSemigroup_iff_ringHom_fixing {u v : F}
    (σ : (polyEvalSemigroup B F).tSpan {u} → (polyEvalSemigroup B F).tSpan {v}) :
    (polyEvalSemigroup B F).IsTMorphism
        ((polyEvalSemigroup B F).tSpan {u}) ((polyEvalSemigroup B F).tSpan {v}) σ ↔
      (∀ x y : (polyEvalSemigroup B F).tSpan {u},
        (σ ⟨x.1 + y.1, (tSpan_singleton_polyEvalSemigroup (B := B) u).symm.subset
          ((Algebra.adjoin B {u}).add_mem
            ((tSpan_singleton_polyEvalSemigroup (B := B) u).subset x.2)
            ((tSpan_singleton_polyEvalSemigroup (B := B) u).subset y.2))⟩ : F) =
          (σ x : F) + (σ y : F)) ∧
      (∀ x y : (polyEvalSemigroup B F).tSpan {u},
        (σ ⟨x.1 * y.1, (tSpan_singleton_polyEvalSemigroup (B := B) u).symm.subset
          ((Algebra.adjoin B {u}).mul_mem
            ((tSpan_singleton_polyEvalSemigroup (B := B) u).subset x.2)
            ((tSpan_singleton_polyEvalSemigroup (B := B) u).subset y.2))⟩ : F) =
          (σ x : F) * (σ y : F)) ∧
      (∀ c : B,
        (σ ⟨algebraMap B F c, (tSpan_singleton_polyEvalSemigroup (B := B) u).symm.subset
          ((Algebra.adjoin B {u}).algebraMap_mem c)⟩ : F) = algebraMap B F c) := by
  rw [isTMorphism_polyEvalSemigroup_iff_algHom]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun c ↦ ?_⟩
    · rw [hf, hf x, hf y]
      exact congrArg Subtype.val (map_add f ⟨x.1, _⟩ ⟨y.1, _⟩)
    · rw [hf, hf x, hf y]
      exact congrArg Subtype.val (map_mul f ⟨x.1, _⟩ ⟨y.1, _⟩)
    · rw [hf]
      have hcomm : f ⟨algebraMap B F c, (Algebra.adjoin B {u}).algebraMap_mem c⟩ =
          algebraMap B (Algebra.adjoin B {v}) c := f.commutes c
      exact congrArg Subtype.val hcomm
  · rintro ⟨hadd, hmul, hmap⟩
    let toF : Algebra.adjoin B {u} → Algebra.adjoin B {v} := fun x ↦
      ⟨(σ ⟨x.1, (tSpan_singleton_polyEvalSemigroup (B := B) u).symm.subset x.2⟩ : F),
        (tSpan_singleton_polyEvalSemigroup (B := B) v).subset (Subtype.prop _)⟩
    refine ⟨{ toFun := toF
              map_one' := Subtype.ext (by simpa [toF] using hmap 1)
              map_mul' := fun x y ↦ Subtype.ext (hmul ⟨x.1, _⟩ ⟨y.1, _⟩)
              map_zero' := Subtype.ext (by simpa [toF] using hmap 0)
              map_add' := fun x y ↦ Subtype.ext (hadd ⟨x.1, _⟩ ⟨y.1, _⟩)
              commutes' := fun c ↦ Subtype.ext (hmap c) }, fun x ↦ rfl⟩

end CommRingSpan

section FieldSpan

variable {B F : Type*} [Field B] [Field F] [Algebra B F]

private noncomputable def adjoinFieldEquivSubalgebra (u : F) (hu : IsAlgebraic B u) :
    IntermediateField.adjoin B {u} ≃ₐ[B] Algebra.adjoin B {u} :=
  Subalgebra.equivOfEq _ _ (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hu)

/-- When `u, v : F` are algebraic over a field `B` with minimal polynomials of the same degree,
a `polyEvalSemigroup B F`-morphism `tSpan {u} → tSpan {v}` is equivalently induced by a
`B`-algebra isomorphism `Algebra.adjoin B {u} ≃ₐ[B] Algebra.adjoin B {v}`. -/
theorem isTMorphism_polyEvalSemigroup_iff_algEquiv {u v : F}
    (hu : IsAlgebraic B u) (hv : IsAlgebraic B v)
    (hdeg : (minpoly B u).natDegree = (minpoly B v).natDegree)
    (σ : (polyEvalSemigroup B F).tSpan {u} → (polyEvalSemigroup B F).tSpan {v}) :
    (polyEvalSemigroup B F).IsTMorphism
        ((polyEvalSemigroup B F).tSpan {u}) ((polyEvalSemigroup B F).tSpan {v}) σ ↔
      ∃ e : Algebra.adjoin B {u} ≃ₐ[B] Algebra.adjoin B {v},
        ∀ x : (polyEvalSemigroup B F).tSpan {u},
          (σ x : F) = e ⟨x.1, (tSpan_singleton_polyEvalSemigroup (B := B) u).subset x.2⟩ := by
  rw [isTMorphism_polyEvalSemigroup_iff_algHom]
  constructor
  · rintro ⟨f, hf⟩
    let e₁ := adjoinFieldEquivSubalgebra u hu
    let e₂ := adjoinFieldEquivSubalgebra v hv
    let f' : IntermediateField.adjoin B {u} →ₐ[B] IntermediateField.adjoin B {v} :=
      e₂.symm.toAlgHom.comp (f.comp e₁.toAlgHom)
    have hfin_u : Module.finrank B (IntermediateField.adjoin B {u}) = (minpoly B u).natDegree :=
      IntermediateField.adjoin.finrank hu.isIntegral
    have hfin_v : Module.finrank B (IntermediateField.adjoin B {v}) = (minpoly B v).natDegree :=
      IntermediateField.adjoin.finrank hv.isIntegral
    have : FiniteDimensional B (IntermediateField.adjoin B {u}) :=
      IntermediateField.adjoin.finiteDimensional hu.isIntegral
    have : FiniteDimensional B (IntermediateField.adjoin B {v}) :=
      IntermediateField.adjoin.finiteDimensional hv.isIntegral
    have hinj : Function.Injective f' := f'.injective
    have hsurj : Function.Surjective f' :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := f'.toLinearMap) (hfin_u.trans (hdeg.trans hfin_v.symm))).mp hinj
    let e' : IntermediateField.adjoin B {u} ≃ₐ[B] IntermediateField.adjoin B {v} :=
      AlgEquiv.ofBijective f' ⟨hinj, hsurj⟩
    refine ⟨e₁.symm.trans (e'.trans e₂), fun x ↦ ?_⟩
    rw [hf x]
    have he' : ∀ a, e' a = f' a := fun a ↦ AlgEquiv.ofBijective_apply f' ⟨hinj, hsurj⟩ a
    have hval : (e₁.symm.trans (e'.trans e₂))
          ⟨x.1, (tSpan_singleton_polyEvalSemigroup (B := B) u).subset x.2⟩ =
        f ⟨x.1, (tSpan_singleton_polyEvalSemigroup (B := B) u).subset x.2⟩ := by
      dsimp only [AlgEquiv.trans_apply]
      rw [he']
      simp [f', e₁, e₂]
    rw [hval]
  · rintro ⟨e, he⟩
    exact ⟨e.toAlgHom, he⟩

/-- In a finite separable field extension `F / B`, there exists a primitive element `u : F`
whose `polyEvalSemigroup B F`-span is all of `F`. -/
theorem exists_primitive_tSpan_polyEvalSemigroup
    [FiniteDimensional B F] [Algebra.IsSeparable B F] :
    ∃ u : F, (polyEvalSemigroup B F).tSpan {u} = Set.univ := by
  obtain ⟨u, hu⟩ := Field.exists_primitive_element B F
  have halg : IsAlgebraic B u := (Algebra.IsAlgebraic.of_finite B F).isAlgebraic u
  refine ⟨u, ?_⟩
  rw [tSpan_singleton_polyEvalSemigroup,
    ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg, hu]
  rfl

/-- On a finite separable field extension `F / B`, a `polyEvalSemigroup B F`-endomorphism of
`Set.univ` is equivalently induced by a `B`-algebra automorphism `F ≃ₐ[B] F`. -/
theorem isTMorphism_polyEvalSemigroup_univ_iff_algEquiv
    [FiniteDimensional B F] [Algebra.IsSeparable B F]
    (σ : ↥(Set.univ : Set F) → ↥(Set.univ : Set F)) :
    (polyEvalSemigroup B F).IsTMorphism Set.univ Set.univ σ ↔
      ∃ e : F ≃ₐ[B] F, ∀ x : ↥(Set.univ : Set F), (σ x : F) = e x.1 := by
  obtain ⟨u, hu_span⟩ := exists_primitive_tSpan_polyEvalSemigroup (B := B) (F := F)
  have halg : IsAlgebraic B u := (Algebra.IsAlgebraic.of_finite B F).isAlgebraic u
  have hadj_top : Algebra.adjoin B {u} = ⊤ := by
    rw [← SetLike.coe_set_eq, ← tSpan_singleton_polyEvalSemigroup, hu_span]; rfl
  let topEq : Algebra.adjoin B {u} ≃ₐ[B] F :=
    (Subalgebra.equivOfEq _ _ hadj_top).trans Subalgebra.topEquiv
  let eSet : ↥((polyEvalSemigroup B F).tSpan {u}) ≃ ↥(Set.univ : Set F) :=
    ⟨fun a ↦ ⟨a.1, hu_span ▸ a.2⟩, fun b ↦ ⟨b.1, hu_span.symm ▸ b.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σ' : ↥((polyEvalSemigroup B F).tSpan {u}) → ↥((polyEvalSemigroup B F).tSpan {u}) :=
    eSet.symm ∘ σ ∘ eSet
  have hmorph : (polyEvalSemigroup B F).IsTMorphism Set.univ Set.univ σ ↔
      (polyEvalSemigroup B F).IsTMorphism
        ((polyEvalSemigroup B F).tSpan {u}) ((polyEvalSemigroup B F).tSpan {u}) σ' := by
    have hS₁ : (polyEvalSemigroup B F).IsTSpace Set.univ :=
      hu_span ▸ (polyEvalSemigroup B F).isTSpace_tSpan {u}
    have hS₂ := (polyEvalSemigroup B F).isTSpace_tSpan {u}
    rw [isTMorphism_iff_of_isTSpace hS₁ hS₁, isTMorphism_iff_of_isTSpace hS₂ hS₂]
    constructor
    · intro h f hf a
      exact h f hf (eSet a)
    · intro h f hf a
      exact h f hf (eSet.symm a)
  rw [hmorph, isTMorphism_polyEvalSemigroup_iff_algEquiv halg halg rfl]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨topEq.symm.trans (e.trans topEq), fun x ↦ ?_⟩
    have hx := he (eSet.symm x)
    simpa [σ', eSet, topEq] using hx
  · rintro ⟨e, he⟩
    refine ⟨topEq.trans (e.trans topEq.symm), fun x ↦ ?_⟩
    have hx := he (eSet x)
    simpa [σ', eSet, topEq] using hx

/-- For an algebraic element `u : F` over a field `B`, `arrowUpper` of `polyEvalSemigroup B F`
at `u` is the set of roots of `minpoly B u` in `F`. The `IsAlgebraic` hypothesis is retained for
mathematical clarity (in Mathlib, `minpoly B u = 0` for transcendental `u`, so both sides equal
`Set.univ` even without it). -/
theorem arrowUpper_polyEvalSemigroup_of_isAlgebraic {u : F} (_hu : IsAlgebraic B u) :
    arrowUpper (polyEvalSemigroup B F : Set (F → F)) u =
      {w : F | Polynomial.aeval w (minpoly B u) = 0} := by
  ext w
  simp only [mem_arrowUpper_iff, SetLike.mem_coe, mem_polyEvalSemigroup_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    have heq := h (fun a ↦ Polynomial.aeval a (minpoly B u)) ⟨minpoly B u, rfl⟩
      (fun a ↦ Polynomial.aeval a (0 : Polynomial B)) ⟨0, rfl⟩ (by simp [minpoly.aeval])
    simpa using heq
  · rintro hw f ⟨p, rfl⟩ g ⟨q, rfl⟩ hpq
    have hsub : Polynomial.aeval u (p - q) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hpq
    rcases minpoly.dvd B u hsub with ⟨r, hr⟩
    have hwsub : Polynomial.aeval w (p - q) = 0 := by
      rw [hr, map_mul, hw, zero_mul]
    rw [map_sub, sub_eq_zero] at hwsub
    exact hwsub

/-- For an algebraic element `u : F` over a field `B`, `biArrowClass` of
`polyEvalSemigroup B F` at `u` equals the set of roots of `minpoly B u` in `F`. -/
theorem biArrowClass_polyEvalSemigroup_of_isAlgebraic {u : F} (hu : IsAlgebraic B u) :
    biArrowClass (polyEvalSemigroup B F : Set (F → F)) u =
      {w : F | Polynomial.aeval w (minpoly B u) = 0} := by
  ext w
  simp only [mem_biArrowClass_iff, biArrowSingle_iff, Set.mem_ofPred_eq]
  rw [arrowSingle_iff, ← mem_arrowUpper_iff (v := w),
    arrowUpper_polyEvalSemigroup_of_isAlgebraic hu, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, ?_⟩⟩
  have hne : minpoly B u ≠ 0 := minpoly.ne_zero hu.isIntegral
  have hwalg : IsAlgebraic B w := ⟨minpoly B u, hne, hw⟩
  have hirr_u : Irreducible (minpoly B u) := minpoly.irreducible hu.isIntegral
  have hmon_w : (minpoly B w).Monic := minpoly.monic hwalg.isIntegral
  have hdvd_w : minpoly B w ∣ minpoly B u := minpoly.dvd B w hw
  have hmin_eq : minpoly B w = minpoly B u := by
    rcases hirr_u.dvd_iff.mp hdvd_w with hunit | hassoc
    · exact absurd (minpoly.natDegree_pos hwalg.isIntegral)
        (not_lt.mpr (le_of_eq (Polynomial.natDegree_eq_zero_of_isUnit hunit)))
    · exact Polynomial.eq_of_monic_of_associated hmon_w (minpoly.monic hu.isIntegral) hassoc.symm
  rw [arrowSingle_iff, ← mem_arrowUpper_iff, arrowUpper_polyEvalSemigroup_of_isAlgebraic hwalg,
    Set.mem_ofPred_eq, hmin_eq, minpoly.aeval]

/-- For a transcendental element `u : F` over a field `B`, `arrowUpper` of
`polyEvalSemigroup B F` at `u` is all of `F`. -/
theorem arrowUpper_polyEvalSemigroup_of_transcendental {u : F} (hu : Transcendental B u) :
    arrowUpper (polyEvalSemigroup B F : Set (F → F)) u = Set.univ := by
  ext w
  simp only [mem_arrowUpper_iff, SetLike.mem_coe, mem_polyEvalSemigroup_iff, Set.mem_univ,
    iff_true]
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
  have hpq' : p = q := (transcendental_iff_injective.mp hu) hpq
  subst hpq'; rfl

/-- For a transcendental element `u : F` over a field `B`, `biArrowClass` of
`polyEvalSemigroup B F` at `u` is the set of all transcendental elements of `F` over `B`. -/
theorem biArrowClass_polyEvalSemigroup_of_transcendental {u : F} (hu : Transcendental B u) :
    biArrowClass (polyEvalSemigroup B F : Set (F → F)) u = {v : F | Transcendental B v} := by
  ext v
  simp only [mem_biArrowClass_iff, biArrowSingle_iff, Set.mem_ofPred_eq]
  rw [arrowSingle_iff, ← mem_arrowUpper_iff (v := v),
    arrowUpper_polyEvalSemigroup_of_transcendental hu]
  simp only [Set.mem_univ, true_and]
  constructor
  · intro hv
    rw [transcendental_iff]
    intro p hp
    have h0 : (Polynomial.aeval v p : F) = Polynomial.aeval v (0 : Polynomial B) := by
      simpa using hp
    have heq := (arrowSingle_iff.mp hv) (fun a ↦ Polynomial.aeval a p)
      (mem_polyEvalSemigroup_iff.mpr ⟨p, rfl⟩) (fun a ↦ Polynomial.aeval a (0 : Polynomial B))
      (mem_polyEvalSemigroup_iff.mpr ⟨0, rfl⟩) h0
    rw [map_zero] at heq
    exact transcendental_iff.mp hu p heq
  · intro hv
    rw [arrowSingle_iff, ← mem_arrowUpper_iff, arrowUpper_polyEvalSemigroup_of_transcendental hv]
    trivial

end FieldSpan

end PolyEval

/-! ### 2. Polynomial Evaluation `θ`-Relation -/

section PolyEvalTheta

section RingRel

variable {B F B' F' : Type*} [CommRing B] [CommRing F] [Algebra B F]
  [CommRing B'] [CommRing F'] [Algebra B' F']

/-- Operator relation between `polyEvalSemigroup B F` and `polyEvalSemigroup B' F'` induced by
a ring homomorphism `φ : B →+* B'`, pairing evaluation of `p` with evaluation of `p.map φ`. -/
def polyEvalThetaRel (φ : B →+* B') : Set ((F → F) × (F' → F')) :=
  {(f, g) | ∃ p : Polynomial B,
    f = (fun a ↦ Polynomial.aeval a p) ∧ g = (fun a' ↦ Polynomial.aeval a' (p.map φ))}

/-- Definitional equation for `polyEvalThetaRel`. -/
theorem polyEvalThetaRel_def (φ : B →+* B') :
    polyEvalThetaRel (F := F) (F' := F') φ =
      {(f, g) | ∃ p : Polynomial B,
        f = (fun a ↦ Polynomial.aeval a p) ∧ g = (fun a' ↦ Polynomial.aeval a' (p.map φ))} := by
  rfl

theorem mem_polyEvalThetaRel_iff (φ : B →+* B') {f : F → F} {g : F' → F'} :
    (f, g) ∈ polyEvalThetaRel φ ↔ ∃ p : Polynomial B,
      f = (fun a ↦ Polynomial.aeval a p) ∧ g = (fun a' ↦ Polynomial.aeval a' (p.map φ)) := by
  rfl

/-- `polyEvalThetaRel φ` is contained in `polyEvalSemigroup B F ×ˢ polyEvalSemigroup B' F'`. -/
theorem polyEvalThetaRel_subset_prod (φ : B →+* B') :
    polyEvalThetaRel (F := F) (F' := F') φ ⊆
      (polyEvalSemigroup B F : Set (F → F)) ×ˢ (polyEvalSemigroup B' F' : Set (F' → F')) := by
  rintro ⟨f, g⟩ ⟨p, rfl, rfl⟩
  exact ⟨⟨p, rfl⟩, ⟨p.map φ, rfl⟩⟩

/-- The first projection of `polyEvalThetaRel φ` equals `polyEvalSemigroup B F`. -/
theorem fst_image_polyEvalThetaRel (φ : B →+* B') :
    Prod.fst '' polyEvalThetaRel (F := F) (F' := F') φ =
      (polyEvalSemigroup B F : Set (F → F)) := by
  ext f
  simp only [Set.mem_image, Prod.exists, mem_polyEvalThetaRel_iff, SetLike.mem_coe,
    mem_polyEvalSemigroup_iff]
  constructor
  · rintro ⟨_, g, ⟨p, rfl, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, ⟨p, rfl, rfl⟩, rfl⟩

/-- Characterization of `polyEvalThetaRel φ`-morphisms between singleton spans as maps induced
by ring homomorphisms `Algebra.adjoin B {u} →+* Algebra.adjoin B' {u'}` extending `φ`. -/
theorem isThetaMorphism_polyEvalThetaRel_iff_ringHom (φ : B →+* B') (u : F) (u' : F')
    (ψ : (polyEvalSemigroup B F).tSpan {u} → (polyEvalSemigroup B' F').tSpan {u'}) :
    IsThetaMorphism (polyEvalSemigroup B F) (polyEvalSemigroup B' F')
        (polyEvalThetaRel φ) ((polyEvalSemigroup B F).tSpan {u})
        ((polyEvalSemigroup B' F').tSpan {u'}) ψ ↔
      ∃ g : Algebra.adjoin B {u} →+* Algebra.adjoin B' {u'},
        (∀ c : B, (g ⟨algebraMap B F c, (Algebra.adjoin B {u}).algebraMap_mem c⟩ : F') =
          algebraMap B' F' (φ c)) ∧
        ∀ x : (polyEvalSemigroup B F).tSpan {u},
          (ψ x : F') = g ⟨x.1, (tSpan_singleton_polyEvalSemigroup (B := B) u).subset x.2⟩ := by
  let S₁ := (polyEvalSemigroup B F).tSpan {u}
  let S₂ := (polyEvalSemigroup B' F').tSpan {u'}
  have hS₁ : (polyEvalSemigroup B F).IsTSpace S₁ := (polyEvalSemigroup B F).isTSpace_tSpan {u}
  have hS₂ : (polyEvalSemigroup B' F').IsTSpace S₂ := (polyEvalSemigroup B' F').isTSpace_tSpan {u'}
  have hadj : ∀ {a : F}, a ∈ Algebra.adjoin B {u} → a ∈ S₁ :=
    fun ha ↦ (tSpan_singleton_polyEvalSemigroup (B := B) u).symm.subset ha
  have hsub : ∀ {x : S₁}, x.1 ∈ Algebra.adjoin B {u} :=
    fun {x} ↦ (tSpan_singleton_polyEvalSemigroup (B := B) u).subset x.2
  have hsub' : ∀ {y : S₂}, y.1 ∈ Algebra.adjoin B' {u'} :=
    fun {y} ↦ (tSpan_singleton_polyEvalSemigroup (B := B') u').subset y.2
  rw [isThetaMorphism_iff_of_isTSpace hS₁ hS₂ (polyEvalThetaRel_subset_prod φ)]
  constructor
  · intro hψ
    have hu : u ∈ S₁ := subset_tSpan_of_id_mem (id_mem_polyEvalSemigroup B F) {u} rfl
    let w : F' := (ψ ⟨u, hu⟩ : F')
    have hpoly : ∀ p : Polynomial B, ∀ hp : Polynomial.aeval u p ∈ S₁,
        (ψ ⟨Polynomial.aeval u p, hp⟩ : F') = Polynomial.aeval w (p.map φ) := by
      intro p hp
      have hfg : (fun a ↦ Polynomial.aeval a p, fun a' ↦ Polynomial.aeval a' (p.map φ)) ∈
          polyEvalThetaRel (F := F) (F' := F') φ := ⟨p, rfl, rfl⟩
      exact hψ hfg ⟨u, hu⟩
    have hψ_eq : ∀ {a b : F} (ha : a ∈ S₁) (hb : b ∈ S₁), a = b →
        (ψ ⟨a, ha⟩ : F') = (ψ ⟨b, hb⟩ : F') := by
      rintro a b ha hb rfl
      rfl
    have hp_mem : ∀ r : Polynomial B, Polynomial.aeval u r ∈ S₁ := fun r ↦
      hadj (by rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]; exact ⟨r, rfl⟩)
    let toF : Algebra.adjoin B {u} → Algebra.adjoin B' {u'} := fun x ↦
      ⟨(ψ ⟨x.1, hadj x.2⟩ : F'), hsub'⟩
    have hmap_add : ∀ x y : Algebra.adjoin B {u}, toF (x + y) = toF x + toF y := by
      intro x y
      obtain ⟨p, hp⟩ : ∃ p : Polynomial B, Polynomial.aeval u p = x.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using x.2
      obtain ⟨q, hq⟩ : ∃ q : Polynomial B, Polynomial.aeval u q = y.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using y.2
      apply Subtype.ext
      have hxy : (x + y : Algebra.adjoin B {u}).1 = Polynomial.aeval u (p + q) := by
        change x.1 + y.1 = _; rw [← hp, ← hq, map_add]
      have hx' : (x : F) = Polynomial.aeval u p := hp.symm
      have hy' : (y : F) = Polynomial.aeval u q := hq.symm
      change (ψ ⟨(x + y : Algebra.adjoin B {u}).1, _⟩ : F') =
        (ψ ⟨x.1, _⟩ : F') + (ψ ⟨y.1, _⟩ : F')
      rw [hψ_eq _ (hp_mem (p + q)) hxy, hψ_eq _ (hp_mem p) hx', hψ_eq _ (hp_mem q) hy',
        hpoly (p + q) _, hpoly p _, hpoly q _, Polynomial.map_add, map_add]
    have hmap_mul : ∀ x y : Algebra.adjoin B {u}, toF (x * y) = toF x * toF y := by
      intro x y
      obtain ⟨p, hp⟩ : ∃ p : Polynomial B, Polynomial.aeval u p = x.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using x.2
      obtain ⟨q, hq⟩ : ∃ q : Polynomial B, Polynomial.aeval u q = y.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using y.2
      apply Subtype.ext
      have hxy : (x * y : Algebra.adjoin B {u}).1 = Polynomial.aeval u (p * q) := by
        change x.1 * y.1 = _; rw [← hp, ← hq, map_mul]
      have hx' : (x : F) = Polynomial.aeval u p := hp.symm
      have hy' : (y : F) = Polynomial.aeval u q := hq.symm
      change (ψ ⟨(x * y : Algebra.adjoin B {u}).1, _⟩ : F') =
        (ψ ⟨x.1, _⟩ : F') * (ψ ⟨y.1, _⟩ : F')
      rw [hψ_eq _ (hp_mem (p * q)) hxy, hψ_eq _ (hp_mem p) hx', hψ_eq _ (hp_mem q) hy',
        hpoly (p * q) _, hpoly p _, hpoly q _, Polynomial.map_mul, map_mul]
    have hcomm : ∀ c : B,
        (toF ⟨algebraMap B F c, (Algebra.adjoin B {u}).algebraMap_mem c⟩ : F') =
          algebraMap B' F' (φ c) := by
      intro c
      have hc : algebraMap B F c = Polynomial.aeval u (Polynomial.C c) := by simp
      change (ψ ⟨algebraMap B F c, _⟩ : F') = algebraMap B' F' (φ c)
      rw [hψ_eq _ (hp_mem (Polynomial.C c)) hc, hpoly (Polynomial.C c) _]
      simp
    have h1 : (1 : Algebra.adjoin B {u}) =
        ⟨algebraMap B F 1, (Algebra.adjoin B {u}).algebraMap_mem 1⟩ := Subtype.ext (by simp)
    have h0 : (0 : Algebra.adjoin B {u}) =
        ⟨algebraMap B F 0, (Algebra.adjoin B {u}).algebraMap_mem 0⟩ := Subtype.ext (by simp)
    refine ⟨{ toFun := toF
              map_one' := by rw [h1]; exact Subtype.ext (by simpa using hcomm 1)
              map_mul' := hmap_mul
              map_zero' := by rw [h0]; exact Subtype.ext (by simpa using hcomm 0)
              map_add' := hmap_add }, hcomm, fun x ↦ rfl⟩
  · rintro ⟨g, hcomm, hψ⟩
    rintro f₁ f₂ ⟨p, rfl, rfl⟩ a
    let g_ext : Algebra.adjoin B {u} →+* F' := (Algebra.adjoin B' {u'}).val.toRingHom.comp g
    have haeval : ∀ q : Polynomial B,
        g_ext (Polynomial.aeval ⟨a.1, hsub⟩ q) =
          Polynomial.aeval (g_ext ⟨a.1, hsub⟩) (q.map φ) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        simp only [map_add, Polynomial.map_add, ih₁, ih₂]
      | monomial n c =>
        simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow]
        have hc : g_ext (algebraMap B (Algebra.adjoin B {u}) c) = algebraMap B' F' (φ c) :=
          hcomm c
        rw [hc]
    have hmem : Polynomial.aeval a.1 p =
        ((Polynomial.aeval (⟨a.1, hsub⟩ : Algebra.adjoin B {u}) p :
          Algebra.adjoin B {u}) : F) := by
      simp
    have h1 := hψ ⟨Polynomial.aeval a.1 p, hS₁.apply_mem a.2 ⟨p, rfl⟩⟩
    have h2 := hψ a
    have harg : (⟨(⟨Polynomial.aeval a.1 p, hS₁.apply_mem a.2 ⟨p, rfl⟩⟩ : S₁).1,
        (tSpan_singleton_polyEvalSemigroup (B := B) u).subset
          (hS₁.apply_mem a.2 ⟨p, rfl⟩)⟩ : Algebra.adjoin B {u}) =
        Polynomial.aeval ⟨a.1, hsub⟩ p :=
      Subtype.ext hmem
    rw [h1, h2, harg]
    exact haeval p

end RingRel

section FieldRel

variable {B F B' F' : Type*} [Field B] [Field F] [Algebra B F]
  [Field B'] [Field F'] [Algebra B' F']

/-- When `φ : B ≃+* B'` is a field isomorphism and `u : F`, `u' : F'` are algebraic with
minimal polynomials of the same degree, `polyEvalThetaRel φ.toRingHom`-morphisms between
`tSpan {u}` and `tSpan {u'}` correspond to ring isomorphisms
`Algebra.adjoin B {u} ≃+* Algebra.adjoin B' {u'}` extending `φ`. -/
theorem isThetaMorphism_polyEvalThetaRel_iff_ringEquiv (φ : B ≃+* B') (u : F) (u' : F')
    (hu : IsAlgebraic B u) (hu' : IsAlgebraic B' u')
    (hdeg : (minpoly B u).natDegree = (minpoly B' u').natDegree)
    (ψ : (polyEvalSemigroup B F).tSpan {u} → (polyEvalSemigroup B' F').tSpan {u'}) :
    IsThetaMorphism (polyEvalSemigroup B F) (polyEvalSemigroup B' F')
        (polyEvalThetaRel φ.toRingHom) ((polyEvalSemigroup B F).tSpan {u})
        ((polyEvalSemigroup B' F').tSpan {u'}) ψ ↔
      ∃ g : Algebra.adjoin B {u} ≃+* Algebra.adjoin B' {u'},
        (∀ c : B, (g ⟨algebraMap B F c, (Algebra.adjoin B {u}).algebraMap_mem c⟩ : F') =
          algebraMap B' F' (φ c)) ∧
        ∀ x : (polyEvalSemigroup B F).tSpan {u},
          (ψ x : F') = g ⟨x.1, (tSpan_singleton_polyEvalSemigroup (B := B) u).subset x.2⟩ := by
  rw [isThetaMorphism_polyEvalThetaRel_iff_ringHom]
  constructor
  · rintro ⟨g, hcomm, hψ⟩
    let e₁ := adjoinFieldEquivSubalgebra u hu
    let e₂ := adjoinFieldEquivSubalgebra u' hu'
    let g_fld : IntermediateField.adjoin B {u} →+* IntermediateField.adjoin B' {u'} :=
      e₂.symm.toRingHom.comp (g.comp e₁.toRingHom)
    have hinj_fld : Function.Injective g_fld := RingHom.injective g_fld
    have hinj : Function.Injective g := by
      intro x y hxy
      have hxy' : g_fld (e₁.symm x) = g_fld (e₁.symm y) := by
        simp [g_fld, hxy]
      exact e₁.symm.injective (hinj_fld hxy')
    have hmap_any : ∀ (z : Algebra.adjoin B {u}) (p : Polynomial B),
        (g (Polynomial.aeval z p) : F') =
          Polynomial.aeval (g z : F') (p.map φ.toRingHom) := by
      intro z p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, map_add, Subalgebra.coe_add, ih₁, ih₂, Polynomial.map_add, map_add]
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow,
          Subalgebra.coe_mul, Subalgebra.coe_pow]
        have hcz : (g (algebraMap B (Algebra.adjoin B {u}) c) : F') = algebraMap B' F' (φ c) :=
          hcomm c
        rw [hcz, Polynomial.aeval_monomial]
        rfl
    let u_mem : Algebra.adjoin B {u} := ⟨u, Algebra.subset_adjoin rfl⟩
    let w : F' := (g u_mem : F')
    have hw_in : w ∈ Algebra.adjoin B' {u'} := (g u_mem).2
    have hmap_poly : ∀ p : Polynomial B,
        (g ⟨Polynomial.aeval u p, by
          rw [Algebra.adjoin_singleton_eq_range_aeval B u]; exact ⟨p, rfl⟩⟩ : F') =
          Polynomial.aeval w (p.map φ.toRingHom) := by
      intro p
      have heq : (⟨Polynomial.aeval u p, by
            rw [Algebra.adjoin_singleton_eq_range_aeval B u]; exact ⟨p, rfl⟩⟩ :
            Algebra.adjoin B {u}) = Polynomial.aeval u_mem p := by
        apply Subtype.ext
        simp [u_mem]
      rw [heq]
      exact hmap_any u_mem p
    let q : Polynomial B' := (minpoly B u).map φ.toRingHom
    have hq_root : Polynomial.aeval w q = 0 := by
      have h0 : Polynomial.aeval u (minpoly B u) = 0 := minpoly.aeval B u
      have hg0 : (g ⟨Polynomial.aeval u (minpoly B u), by
          rw [Algebra.adjoin_singleton_eq_range_aeval B u]; exact ⟨minpoly B u, rfl⟩⟩ :
          F') = 0 := by
        have hzero : (⟨Polynomial.aeval u (minpoly B u), by
            rw [Algebra.adjoin_singleton_eq_range_aeval B u]; exact ⟨minpoly B u, rfl⟩⟩ :
            Algebra.adjoin B {u}) = 0 := Subtype.ext h0
        rw [hzero, map_zero, ZeroMemClass.coe_zero]
      rw [hmap_poly (minpoly B u)] at hg0
      exact hg0
    have hq_monic : q.Monic := (minpoly.monic hu.isIntegral).map φ.toRingHom
    have hq_irr : Irreducible q :=
      (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ)).mpr (minpoly.irreducible hu.isIntegral)
    have hq_eq : q = minpoly B' w := by
      have heq := minpoly.Irreducible.eq_minpoly hq_irr hq_root
      have hlc : q.leadingCoeff = 1 := hq_monic.leadingCoeff
      rw [hlc, map_one, one_mul] at heq
      exact heq
    have hw_alg : IsAlgebraic B' w := ⟨q, hq_monic.ne_zero, hq_root⟩
    have hdeg_w : (minpoly B' w).natDegree = (minpoly B' u').natDegree := by
      rw [← hq_eq, Polynomial.natDegree_map_eq_of_injective φ.injective, hdeg]
    have hw_if : w ∈ IntermediateField.adjoin B' {u'} := by
      rw [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hu']
      exact hw_in
    have hle : IntermediateField.adjoin B' {w} ≤ IntermediateField.adjoin B' {u'} :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hw_if)
    have : FiniteDimensional B' (IntermediateField.adjoin B' {w}) :=
      IntermediateField.adjoin.finiteDimensional hw_alg.isIntegral
    have : FiniteDimensional B' (IntermediateField.adjoin B' {u'}) :=
      IntermediateField.adjoin.finiteDimensional hu'.isIntegral
    have hfin_eq : Module.finrank B' (IntermediateField.adjoin B' {w}) =
        Module.finrank B' (IntermediateField.adjoin B' {u'}) := by
      rw [IntermediateField.adjoin.finrank hw_alg.isIntegral,
        IntermediateField.adjoin.finrank hu'.isIntegral, hdeg_w]
    have hsub_le : (IntermediateField.adjoin B' {w}).toSubmodule ≤
        (IntermediateField.adjoin B' {u'}).toSubmodule := hle
    have hsub_eq : (IntermediateField.adjoin B' {w}).toSubmodule =
        (IntermediateField.adjoin B' {u'}).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hsub_le hfin_eq
    have hu'_mem_w : u' ∈ Algebra.adjoin B' {w} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hw_alg,
        IntermediateField.mem_toSubalgebra]
      change u' ∈ (IntermediateField.adjoin B' {w}).toSubmodule
      rw [hsub_eq]
      exact IntermediateField.mem_adjoin_simple_self B' u'
    have hu'_range : ∃ z : Algebra.adjoin B {u}, (g z : F') = u' := by
      obtain ⟨r, hr⟩ : ∃ r : Polynomial B', Polynomial.aeval w r = u' := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using hu'_mem_w
      refine ⟨⟨Polynomial.aeval u (r.map φ.symm.toRingHom), by
        rw [Algebra.adjoin_singleton_eq_range_aeval B u]; exact ⟨_, rfl⟩⟩, ?_⟩
      rw [hmap_poly]
      have hrmap : (r.map φ.symm.toRingHom).map φ.toRingHom = r := by
        ext n; simp
      rw [hrmap]
      exact hr
    have hsurj : Function.Surjective g := by
      intro y
      obtain ⟨s, hs⟩ : ∃ s : Polynomial B', Polynomial.aeval u' s = y.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using y.2
      obtain ⟨z, hz⟩ := hu'_range
      refine ⟨Polynomial.aeval z (s.map φ.symm.toRingHom), Subtype.ext ?_⟩
      rw [hmap_any z (s.map φ.symm.toRingHom), hz]
      have hsmap : (s.map φ.symm.toRingHom).map φ.toRingHom = s := by
        ext n; simp
      rw [hsmap]
      exact hs
    exact ⟨RingEquiv.ofBijective g ⟨hinj, hsurj⟩, hcomm, hψ⟩
  · rintro ⟨g, hcomm, hψ⟩
    exact ⟨g.toRingHom, hcomm, hψ⟩

end FieldRel

end PolyEvalTheta

/-! ### 3. Topological Closure Operator Semigroups -/

section Closure

section ClosureBasic

/-- The operator semigroup on `Set X` consisting of the identity map and topological closure. -/
def closureSemigroup (X : Type*) [TopologicalSpace X] : OperatorSemigroup (Set X) where
  carrier := {_root_.id, closure}
  comp_mem' := by
    rintro f g (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr (funext fun s ↦ closure_closure)

/-- Definitional equation for `closureSemigroup`. -/
theorem closureSemigroup_def (X : Type*) [TopologicalSpace X] :
    (closureSemigroup X : Set (Set X → Set X)) = {_root_.id, closure} := by
  rfl

@[simp, grind =] theorem mem_closureSemigroup_iff {X : Type*} [TopologicalSpace X]
    {f : Set X → Set X} :
    f ∈ closureSemigroup X ↔ f = _root_.id ∨ f = closure := by
  rfl

/-- The identity map belongs to `closureSemigroup X`. -/
theorem id_mem_closureSemigroup (X : Type*) [TopologicalSpace X] :
    _root_.id ∈ closureSemigroup X :=
  Or.inl rfl

/-- The topological closure operator belongs to `closureSemigroup X`. -/
theorem closure_mem_closureSemigroup (X : Type*) [TopologicalSpace X] :
    closure ∈ closureSemigroup X :=
  Or.inr rfl

/-- The `closureSemigroup X`-span of `Set.univ` is `Set.univ`. -/
theorem tSpan_univ_closureSemigroup (X : Type*) [TopologicalSpace X] :
    (closureSemigroup X).tSpan Set.univ = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun A ↦
    mem_tSpan_iff.mpr ⟨_root_.id, id_mem_closureSemigroup X, A, Set.mem_univ A, rfl⟩

/-- `Set.univ` is a `closureSemigroup X`-space. -/
theorem isTSpace_univ_closureSemigroup (X : Type*) [TopologicalSpace X] :
    (closureSemigroup X).IsTSpace Set.univ :=
  isTSpace_iff.mpr ⟨Set.univ, tSpan_univ_closureSemigroup X⟩

end ClosureBasic

section ClosureMorphism

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The induced map on subsets `Set X → Set Y` associated with `p : X → Y`, sending closed sets
`A` to `closure (p '' A)` and non-closed sets `A` to `p '' A`. -/
noncomputable def inducedClosureMap (p : X → Y) (A : Set X) : Set Y := by
  classical
  exact if IsClosed A then closure (p '' A) else p '' A

/-- Value of `inducedClosureMap p A` when `A` is closed. -/
@[simp] theorem inducedClosureMap_of_isClosed (p : X → Y) {A : Set X} (hA : IsClosed A) :
    inducedClosureMap p A = closure (p '' A) := by
  classical
  unfold inducedClosureMap
  exact ite_eq_left_iff.mpr fun h ↦ absurd hA h

/-- Value of `inducedClosureMap p A` when `A` is not closed. -/
theorem inducedClosureMap_of_not_isClosed (p : X → Y) {A : Set X} (hA : ¬ IsClosed A) :
    inducedClosureMap p A = p '' A := by
  classical
  unfold inducedClosureMap
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hA

/-- Definitional equation for `inducedClosureMap`. -/
theorem inducedClosureMap_def (p : X → Y) (A : Set X) [Decidable (IsClosed A)] :
    inducedClosureMap p A = if IsClosed A then closure (p '' A) else p '' A := by
  by_cases hA : IsClosed A
  · rw [inducedClosureMap_of_isClosed p hA]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hA h).symm
  · rw [inducedClosureMap_of_not_isClosed p hA]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hA).symm

/-- `inducedClosureMap p ∅ = ∅`. -/
theorem inducedClosureMap_empty (p : X → Y) :
    inducedClosureMap p ∅ = ∅ := by
  simp

private lemma closure_inducedClosureMap (p : X → Y) (A : Set X) :
    closure (inducedClosureMap p A) = closure (p '' A) := by
  by_cases hA : IsClosed A
  · rw [inducedClosureMap_of_isClosed p hA, closure_closure]
  · rw [inducedClosureMap_of_not_isClosed p hA]

end

/-- A self-map `p : X → X` is continuous iff `inducedClosureMap p` induces a
`closureSemigroup X`-morphism on `Set.univ`. -/
theorem continuous_iff_isTMorphism_inducedClosureMap {X : Type*} [TopologicalSpace X]
    (p : X → X) :
    Continuous p ↔
      (closureSemigroup X).IsTMorphism Set.univ Set.univ
        (fun A : ↥(Set.univ : Set (Set X)) ↦ ⟨inducedClosureMap p A.1, Set.mem_univ _⟩) := by
  have hU := isTSpace_univ_closureSemigroup X
  rw [isTMorphism_iff_of_isTSpace hU hU]
  constructor
  · intro hp f hf A
    rcases mem_closureSemigroup_iff.mp hf with rfl | rfl
    · rfl
    · change inducedClosureMap p (closure A.1) = closure (inducedClosureMap p A.1)
      rw [inducedClosureMap_of_isClosed p isClosed_closure, closure_inducedClosureMap,
        closure_image_closure hp]
  · intro h
    rw [continuous_iff_image_closure_subset_closure_image]
    intro A
    have hA : inducedClosureMap p (closure A) = closure (inducedClosureMap p A) :=
      h closure (closure_mem_closureSemigroup X) ⟨A, Set.mem_univ A⟩
    rw [inducedClosureMap_of_isClosed p isClosed_closure, closure_inducedClosureMap] at hA
    exact hA ▸ subset_closure

end ClosureMorphism

section ClosureTheta

/-- The operator relation pairing `id` with `id` and `closure` with `closure` between
`closureSemigroup X` and `closureSemigroup Y`. -/
def closureThetaRel (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set ((Set X → Set X) × (Set Y → Set Y)) :=
  {(_root_.id, _root_.id), (closure, closure)}

/-- Definitional equation for `closureThetaRel`. -/
theorem closureThetaRel_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    closureThetaRel X Y = {(_root_.id, _root_.id), (closure, closure)} := by
  rfl

@[simp, grind =] theorem mem_closureThetaRel_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : Set X → Set X} {g : Set Y → Set Y} :
    (f, g) ∈ closureThetaRel X Y ↔
      (f = _root_.id ∧ g = _root_.id) ∨ (f = closure ∧ g = closure) := by
  simp [closureThetaRel_def]

/-- `closureThetaRel X Y` is contained in `closureSemigroup X ×ˢ closureSemigroup Y`. -/
theorem closureThetaRel_subset_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    closureThetaRel X Y ⊆
      (closureSemigroup X : Set (Set X → Set X)) ×ˢ
        (closureSemigroup Y : Set (Set Y → Set Y)) := by
  rintro ⟨f, g⟩ hfg
  rcases mem_closureThetaRel_iff.mp hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨id_mem_closureSemigroup X, id_mem_closureSemigroup Y⟩
  · exact ⟨closure_mem_closureSemigroup X, closure_mem_closureSemigroup Y⟩

/-- The first projection of `closureThetaRel X Y` equals `closureSemigroup X`. -/
theorem fst_image_closureThetaRel (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Prod.fst '' closureThetaRel X Y = (closureSemigroup X : Set (Set X → Set X)) := by
  ext f
  simp only [Set.mem_image, Prod.exists, mem_closureThetaRel_iff, SetLike.mem_coe,
    mem_closureSemigroup_iff]
  constructor
  · rintro ⟨_, g, ⟨rfl, _⟩ | ⟨rfl, _⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_root_.id, _root_.id, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨closure, closure, Or.inr ⟨rfl, rfl⟩, rfl⟩

/-- `closureThetaRel X Y` is unconditionally `θ`-distributive on the family of closed subsets
of `Y`. -/
theorem isThetaDistributive_closureThetaRel_isClosed (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    IsThetaDistributive (closureThetaRel X Y) {B : Set Y | IsClosed B} := by
  rw [isThetaDistributive_iff]
  intro f hf g hg B hB
  have hB' : IsClosed B := hB
  have hmem : ∀ {h : Set X → Set X} {B₀ : Set Y}, h ∈ closureSemigroup X → IsClosed B₀ →
      B₀ ∈ thetaEval (closureThetaRel X Y) h B₀ := by
    intro h B₀ hh hB₀
    refine mem_thetaEval_iff.mpr ⟨?_, fun g' hg' ↦ ?_⟩
    · rcases mem_closureSemigroup_iff.mp hh with rfl | rfl
      · exact ⟨_root_.id, mem_closureThetaRel_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨closure, mem_closureThetaRel_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩
    · rcases mem_closureThetaRel_iff.mp hg' with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rfl
      · exact hB₀.closure_eq
  rw [fst_image_closureThetaRel] at hf hg
  exact ⟨B, B, hmem hg hB', hmem hf hB', hmem ((closureSemigroup X).comp_mem hf hg) hB'⟩

/-- `closureThetaRel X Y` is `θ`-distributive on `Set.univ` whenever `closure = id` on `Set X`
implies `closure = id` on `Set Y`. -/
theorem isThetaDistributive_closureThetaRel (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y]
    (hXY : (closure : Set X → Set X) = _root_.id → (closure : Set Y → Set Y) = _root_.id) :
    IsThetaDistributive (closureThetaRel X Y) Set.univ := by
  have hid : ∀ B : Set Y, B ∈ thetaEval (closureThetaRel X Y) _root_.id B := by
    intro B
    refine mem_thetaEval_iff.mpr ⟨⟨_root_.id, mem_closureThetaRel_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩,
      fun g hg ↦ ?_⟩
    rcases mem_closureThetaRel_iff.mp hg with ⟨_, rfl⟩ | ⟨hclosX, rfl⟩
    · rfl
    · rw [hXY hclosX.symm]; rfl
  have hclos : ∀ B : Set Y, closure B ∈ thetaEval (closureThetaRel X Y) closure B := by
    intro B
    refine mem_thetaEval_iff.mpr ⟨⟨closure, mem_closureThetaRel_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩,
      fun g hg ↦ ?_⟩
    rcases mem_closureThetaRel_iff.mp hg with ⟨hclosX, rfl⟩ | ⟨_, rfl⟩
    · rw [hXY hclosX]
    · rfl
  rw [isThetaDistributive_iff]
  intro f hf g hg B _
  rw [fst_image_closureThetaRel] at hf hg
  rcases mem_closureSemigroup_iff.mp hf with rfl | rfl <;>
    rcases mem_closureSemigroup_iff.mp hg with rfl | rfl
  · exact ⟨B, B, hid B, hid B, hid B⟩
  · exact ⟨closure B, closure B, hclos B, hid (closure B), hclos B⟩
  · exact ⟨B, closure B, hid B, hclos B, hclos B⟩
  · refine ⟨closure B, closure B, hclos B, ?_, ?_⟩
    · simpa [closure_closure] using hclos (closure B)
    · have hcc : (closure ∘ closure : Set X → Set X) = closure :=
        funext fun s ↦ closure_closure
      rw [hcc]
      exact hclos B

/-- A map `p : X → Y` between topological spaces is continuous iff `inducedClosureMap p` is
a `(closureThetaRel X Y)`-morphism on `Set.univ`. -/
theorem continuous_iff_isThetaMorphism_closureThetaRel {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (p : X → Y) :
    Continuous p ↔
      IsThetaMorphism (closureSemigroup X) (closureSemigroup Y) (closureThetaRel X Y)
        Set.univ Set.univ
        (fun A : ↥(Set.univ : Set (Set X)) ↦ ⟨inducedClosureMap p A.1, Set.mem_univ _⟩) := by
  rw [isThetaMorphism_iff_of_isTSpace (isTSpace_univ_closureSemigroup X)
    (isTSpace_univ_closureSemigroup Y) (closureThetaRel_subset_prod X Y)]
  constructor
  · intro hp f g hfg A
    rcases mem_closureThetaRel_iff.mp hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · change inducedClosureMap p (closure A.1) = closure (inducedClosureMap p A.1)
      rw [inducedClosureMap_of_isClosed p isClosed_closure, closure_inducedClosureMap,
        closure_image_closure hp]
  · intro h
    rw [continuous_iff_image_closure_subset_closure_image]
    intro A
    have hA : inducedClosureMap p (closure A) = closure (inducedClosureMap p A) :=
      h (mem_closureThetaRel_iff.mpr (Or.inr ⟨rfl, rfl⟩)) ⟨A, Set.mem_univ A⟩
    rw [inducedClosureMap_of_isClosed p isClosed_closure, closure_inducedClosureMap] at hA
    exact hA ▸ subset_closure

/-- Functional `graphOn` characterization of continuity when `θ : (Set X → Set X) → (Set Y →
Set Y)` sends `id ↦ id` and `closure ↦ closure`. -/
theorem continuous_iff_isThetaMorphism_closure_graphOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (p : X → Y)
    (θ : (Set X → Set X) → (Set Y → Set Y))
    (hid : θ _root_.id = _root_.id) (hclos : θ closure = closure) :
    Continuous p ↔
      IsThetaMorphism (closureSemigroup X) (closureSemigroup Y)
        ((closureSemigroup X : Set (Set X → Set X)).graphOn θ) Set.univ Set.univ
        (fun A : ↥(Set.univ : Set (Set X)) ↦ ⟨inducedClosureMap p A.1, Set.mem_univ _⟩) := by
  have hθ_img : θ '' (closureSemigroup X : Set (Set X → Set X)) ⊆
      (closureSemigroup Y : Set (Set Y → Set Y)) := by
    rintro _ ⟨f, hf, rfl⟩
    rcases mem_closureSemigroup_iff.mp hf with rfl | rfl
    · rw [hid]; exact id_mem_closureSemigroup Y
    · rw [hclos]; exact closure_mem_closureSemigroup Y
  rw [isThetaMorphism_graphOn_iff hθ_img]
  constructor
  · intro hp
    refine ⟨isTSpace_univ_closureSemigroup X, isTSpace_univ_closureSemigroup Y, ?_⟩
    intro f hf A _
    rcases mem_closureSemigroup_iff.mp hf with rfl | rfl
    · change inducedClosureMap p A.1 = θ _root_.id (inducedClosureMap p A.1)
      rw [hid]; rfl
    · change inducedClosureMap p (closure A.1) = θ closure (inducedClosureMap p A.1)
      rw [hclos, inducedClosureMap_of_isClosed p isClosed_closure, closure_inducedClosureMap,
        closure_image_closure hp]
  · rintro ⟨_, _, h⟩
    rw [continuous_iff_image_closure_subset_closure_image]
    intro A
    have hA : inducedClosureMap p (closure A) = θ closure (inducedClosureMap p A) :=
      h closure (closure_mem_closureSemigroup X) ⟨A, Set.mem_univ A⟩ (Set.mem_univ _)
    rw [hclos, inducedClosureMap_of_isClosed p isClosed_closure, closure_inducedClosureMap] at hA
    exact hA ▸ subset_closure

/-- Separation example showing that `closureThetaRel` succeeds between discrete and indiscrete
`Fin 2` while no functional `θ : (Set X → Set X) → (Set Y → Set Y)` can send both `id ↦ id`
and `closure ↦ closure`. -/
theorem exists_closureSemigroup_not_exists_theta_fun :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      (∃ p : X → Y, Continuous p ∧
        IsThetaMorphism (closureSemigroup X) (closureSemigroup Y) (closureThetaRel X Y)
          Set.univ Set.univ
          (fun A : ↥(Set.univ : Set (Set X)) ↦ ⟨inducedClosureMap p A.1, Set.mem_univ _⟩)) ∧
      ¬ ∃ θ : (Set X → Set X) → (Set Y → Set Y),
        θ _root_.id = _root_.id ∧ θ closure = closure := by
  have hX_clos : @closure (Fin 2) (⊥ : TopologicalSpace (Fin 2)) = _root_.id :=
    funext fun s ↦ @IsClosed.closure_eq (Fin 2) ⊥ s ⟨trivial⟩
  let tX : TopologicalSpace (Fin 2) := ⊥
  let tY : TopologicalSpace (Fin 2) := ⊤
  refine ⟨Fin 2, Fin 2, tX, tY, ⟨_root_.id, continuous_top, ?_⟩, ?_⟩
  · exact (@continuous_iff_isThetaMorphism_closureThetaRel (Fin 2) (Fin 2) tX tY _root_.id).mp
      continuous_top
  · rintro ⟨θ, hid, hclos⟩
    have hY_eq : @closure (Fin 2) tY = _root_.id := by
      rw [← hclos, hX_clos, hid]
    have hclosed0 : @IsClosed (Fin 2) tY {0} :=
      (@closure_eq_iff_isClosed (Fin 2) tY {0}).mp (congrFun hY_eq {0})
    have hopen : @IsOpen (Fin 2) tY ({0}ᶜ) := hclosed0.isOpen_compl
    rcases (@TopologicalSpace.isOpen_top_iff (Fin 2) ({0}ᶜ)).mp hopen with hempty | huniv
    · have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2))ᶜ := by decide
      rw [hempty] at h1
      exact h1
    · have h0 : (0 : Fin 2) ∈ ({0} : Set (Fin 2))ᶜ := by
        rw [huniv]; exact Set.mem_univ 0
      exact h0 rfl

end ClosureTheta

end Closure

/-! ### 4. Differential Ring Operator Semigroups -/

section Derivation

section DerivationBasic

variable {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]

/-- The operator semigroup on `R` generated by the iterates `(d : R → R)^[n]` of a
`𝕜`-derivation `d : Derivation 𝕜 R R`. -/
def derivationSemigroup (d : Derivation 𝕜 R R) : OperatorSemigroup R where
  carrier := {f : R → R | ∃ n : ℕ, f = (d : R → R)^[n]}
  comp_mem' := by
    rintro f g ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, (Function.iterate_add _ m n).symm⟩

/-- Definitional equation for `derivationSemigroup`. -/
theorem derivationSemigroup_def (d : Derivation 𝕜 R R) :
    (derivationSemigroup d : Set (R → R)) = {f : R → R | ∃ n : ℕ, f = (d : R → R)^[n]} := by
  rfl

theorem mem_derivationSemigroup_iff (d : Derivation 𝕜 R R) {f : R → R} :
    f ∈ derivationSemigroup d ↔ ∃ n : ℕ, f = (d : R → R)^[n] := by
  rfl

/-- The identity map belongs to `derivationSemigroup d` (at `n = 0`). -/
theorem id_mem_derivationSemigroup (d : Derivation 𝕜 R R) :
    _root_.id ∈ derivationSemigroup d :=
  ⟨0, rfl⟩

/-- The `derivationSemigroup d`-span of `Set.univ` is `Set.univ`. -/
theorem tSpan_univ_derivationSemigroup (d : Derivation 𝕜 R R) :
    (derivationSemigroup d).tSpan Set.univ = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun a ↦
    mem_tSpan_iff.mpr ⟨_root_.id, id_mem_derivationSemigroup d, a, Set.mem_univ a, rfl⟩

/-- `Set.univ` is a `derivationSemigroup d`-space. -/
theorem isTSpace_univ_derivationSemigroup (d : Derivation 𝕜 R R) :
    (derivationSemigroup d).IsTSpace Set.univ :=
  isTSpace_iff.mpr ⟨Set.univ, tSpan_univ_derivationSemigroup d⟩

/-- An ideal `I : Ideal R` equals its `derivationSemigroup d`-span iff `I` is a differential
ideal (`∀ a ∈ I, d a ∈ I`). -/
theorem tSpan_derivationSemigroup_eq_self_iff (d : Derivation 𝕜 R R) (I : Ideal R) :
    (derivationSemigroup d).tSpan (I : Set R) = (I : Set R) ↔ ∀ a ∈ I, d a ∈ I := by
  constructor
  · intro hI a ha
    rw [← SetLike.mem_coe, ← hI]
    exact mem_tSpan_iff.mpr ⟨(d : R → R)^[1], ⟨1, rfl⟩, a, ha, rfl⟩
  · intro hd
    have hpow : ∀ (n : ℕ) (a : R), a ∈ I → (d : R → R)^[n] a ∈ I := by
      intro n a ha
      induction n generalizing a with
      | zero => exact ha
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hd _ (ih a ha)
    refine Set.Subset.antisymm ?_
      (subset_tSpan_of_id_mem (id_mem_derivationSemigroup d) (I : Set R))
    rintro x hx
    obtain ⟨f, ⟨n, rfl⟩, a, ha, rfl⟩ := mem_tSpan_iff.mp hx
    exact hpow n a ha

end DerivationBasic

section DerivationTheta

variable {𝕜₁ R₁ 𝕜₂ R₂ : Type*} [CommRing 𝕜₁] [CommRing R₁] [Algebra 𝕜₁ R₁]
  [CommRing 𝕜₂] [CommRing R₂] [Algebra 𝕜₂ R₂]

/-- The operator relation pairing `(d₁ : R₁ → R₁)^[n]` with `(d₂ : R₂ → R₂)^[n]` for `n : ℕ`. -/
def derivationThetaRel (d₁ : Derivation 𝕜₁ R₁ R₁) (d₂ : Derivation 𝕜₂ R₂ R₂) :
    Set ((R₁ → R₁) × (R₂ → R₂)) :=
  {p | ∃ n : ℕ, p = ((d₁ : R₁ → R₁)^[n], (d₂ : R₂ → R₂)^[n])}

/-- Definitional equation for `derivationThetaRel`. -/
theorem derivationThetaRel_def (d₁ : Derivation 𝕜₁ R₁ R₁) (d₂ : Derivation 𝕜₂ R₂ R₂) :
    derivationThetaRel d₁ d₂ =
      {p | ∃ n : ℕ, p = ((d₁ : R₁ → R₁)^[n], (d₂ : R₂ → R₂)^[n])} := by
  rfl

@[simp, grind =] theorem mem_derivationThetaRel_iff (d₁ : Derivation 𝕜₁ R₁ R₁)
    (d₂ : Derivation 𝕜₂ R₂ R₂) {f : R₁ → R₁} {g : R₂ → R₂} :
    (f, g) ∈ derivationThetaRel d₁ d₂ ↔
      ∃ n : ℕ, f = (d₁ : R₁ → R₁)^[n] ∧ g = (d₂ : R₂ → R₂)^[n] := by
  simp [derivationThetaRel_def, Prod.mk.injEq]

/-- `derivationThetaRel d₁ d₂` is contained in
`derivationSemigroup d₁ ×ˢ derivationSemigroup d₂`. -/
theorem derivationThetaRel_subset_prod (d₁ : Derivation 𝕜₁ R₁ R₁) (d₂ : Derivation 𝕜₂ R₂ R₂) :
    derivationThetaRel d₁ d₂ ⊆
      (derivationSemigroup d₁ : Set (R₁ → R₁)) ×ˢ (derivationSemigroup d₂ : Set (R₂ → R₂)) := by
  rintro ⟨f, g⟩ hfg
  rcases mem_derivationThetaRel_iff d₁ d₂ |>.mp hfg with ⟨n, rfl, rfl⟩
  exact ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩

/-- The first projection of `derivationThetaRel d₁ d₂` equals `derivationSemigroup d₁`. -/
theorem fst_image_derivationThetaRel (d₁ : Derivation 𝕜₁ R₁ R₁) (d₂ : Derivation 𝕜₂ R₂ R₂) :
    Prod.fst '' derivationThetaRel d₁ d₂ = (derivationSemigroup d₁ : Set (R₁ → R₁)) := by
  ext f
  simp only [Set.mem_image, Prod.exists, mem_derivationThetaRel_iff, SetLike.mem_coe,
    mem_derivationSemigroup_iff]
  constructor
  · rintro ⟨_, g, ⟨n, rfl, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨_, _, ⟨n, rfl, rfl⟩, rfl⟩

/-- `derivationThetaRel d₁ d₂` is `θ`-distributive on `Set.univ` whenever equality of iterates of
`d₁` implies equality of the corresponding iterates of `d₂`. -/
theorem isThetaDistributive_derivationThetaRel (d₁ : Derivation 𝕜₁ R₁ R₁) (d₂ : Derivation 𝕜₂ R₂ R₂)
    (hfunc : ∀ m n : ℕ, (d₁ : R₁ → R₁)^[m] = (d₁ : R₁ → R₁)^[n] →
      (d₂ : R₂ → R₂)^[m] = (d₂ : R₂ → R₂)^[n]) :
    IsThetaDistributive (derivationThetaRel d₁ d₂) Set.univ := by
  have heval : ∀ (n : ℕ) (a : R₂),
      (d₂ : R₂ → R₂)^[n] a ∈ thetaEval (derivationThetaRel d₁ d₂) ((d₁ : R₁ → R₁)^[n]) a := by
    intro n a
    refine mem_thetaEval_iff.mpr
      ⟨⟨(d₂ : R₂ → R₂)^[n], (mem_derivationThetaRel_iff d₁ d₂).mpr ⟨n, rfl, rfl⟩⟩, fun g hg ↦ ?_⟩
    rcases (mem_derivationThetaRel_iff d₁ d₂).mp hg with ⟨m, hm1, hm2⟩
    rw [hm2, hfunc m n hm1.symm]
  rw [isThetaDistributive_iff]
  intro f hf g hg a _
  rw [fst_image_derivationThetaRel] at hf hg
  rcases mem_derivationSemigroup_iff d₁ |>.mp hf with ⟨m, rfl⟩
  rcases mem_derivationSemigroup_iff d₁ |>.mp hg with ⟨n, rfl⟩
  refine ⟨(d₂ : R₂ → R₂)^[n] a, (d₂ : R₂ → R₂)^[m] ((d₂ : R₂ → R₂)^[n] a),
    heval n a, heval m ((d₂ : R₂ → R₂)^[n] a), ?_⟩
  rw [← Function.iterate_add_apply (d₂ : R₂ → R₂) m n a,
    ← Function.iterate_add (d₁ : R₁ → R₁) m n]
  exact heval (m + n) a

/-- A ring homomorphism `φ : R₁ →+* R₂` commutes with derivations `d₁` and `d₂` iff it induces
a `(derivationThetaRel d₁ d₂)`-morphism on `Set.univ`. -/
theorem ringHom_commutes_derivation_iff_isThetaMorphism
    (d₁ : Derivation 𝕜₁ R₁ R₁) (d₂ : Derivation 𝕜₂ R₂ R₂) (φ : R₁ →+* R₂) :
    (∀ a : R₁, φ (d₁ a) = d₂ (φ a)) ↔
      IsThetaMorphism (derivationSemigroup d₁) (derivationSemigroup d₂)
        (derivationThetaRel d₁ d₂) Set.univ Set.univ
        (fun a : ↥(Set.univ : Set R₁) ↦ ⟨φ a.1, Set.mem_univ _⟩) := by
  rw [isThetaMorphism_iff_of_isTSpace (isTSpace_univ_derivationSemigroup d₁)
    (isTSpace_univ_derivationSemigroup d₂) (derivationThetaRel_subset_prod d₁ d₂)]
  constructor
  · intro hφ f g hfg a
    have hpow : ∀ (n : ℕ) (x : R₁), φ ((d₁ : R₁ → R₁)^[n] x) = (d₂ : R₂ → R₂)^[n] (φ x) := by
      intro n x
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hφ, ih x]
    rcases (mem_derivationThetaRel_iff d₁ d₂).mp hfg with ⟨n, rfl, rfl⟩
    exact hpow n a.1
  · intro h a
    have h1 := h ((mem_derivationThetaRel_iff d₁ d₂).mpr ⟨1, rfl, rfl⟩) ⟨a, Set.mem_univ a⟩
    simpa using h1

/-- Functional `graphOn` characterization of differential ring homomorphisms when
`θ : (R₁ → R₁) → (R₂ → R₂)` sends `d₁^[n] ↦ d₂^[n]` for all `n : ℕ`. -/
theorem ringHom_commutes_derivation_iff_isThetaMorphism_graphOn
    (d₁ : Derivation 𝕜₁ R₁ R₁) (d₂ : Derivation 𝕜₂ R₂ R₂) (φ : R₁ →+* R₂)
    (θ : (R₁ → R₁) → (R₂ → R₂))
    (hθ : ∀ n : ℕ, θ ((d₁ : R₁ → R₁)^[n]) = (d₂ : R₂ → R₂)^[n]) :
    (∀ a : R₁, φ (d₁ a) = d₂ (φ a)) ↔
      IsThetaMorphism (derivationSemigroup d₁) (derivationSemigroup d₂)
        ((derivationSemigroup d₁ : Set (R₁ → R₁)).graphOn θ) Set.univ Set.univ
        (fun a : ↥(Set.univ : Set R₁) ↦ ⟨φ a.1, Set.mem_univ _⟩) := by
  have hθ_img : θ '' (derivationSemigroup d₁ : Set (R₁ → R₁)) ⊆
      (derivationSemigroup d₂ : Set (R₂ → R₂)) := by
    rintro _ ⟨f, ⟨n, rfl⟩, rfl⟩
    rw [hθ n]
    exact ⟨n, rfl⟩
  rw [isThetaMorphism_graphOn_iff hθ_img]
  constructor
  · intro hφ
    refine ⟨isTSpace_univ_derivationSemigroup d₁, isTSpace_univ_derivationSemigroup d₂, ?_⟩
    have hpow : ∀ (n : ℕ) (x : R₁), φ ((d₁ : R₁ → R₁)^[n] x) = (d₂ : R₂ → R₂)^[n] (φ x) := by
      intro n x
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hφ, ih x]
    rintro f ⟨n, rfl⟩ a -
    change φ ((d₁ : R₁ → R₁)^[n] a.1) = θ ((d₁ : R₁ → R₁)^[n]) (φ a.1)
    rw [hθ n]
    exact hpow n a.1
  · rintro ⟨_, _, h⟩ a
    have h1 := h ((d₁ : R₁ → R₁)^[1]) ⟨1, rfl⟩ ⟨a, Set.mem_univ a⟩ (Set.mem_univ _)
    change φ (d₁ a) = θ ((d₁ : R₁ → R₁)^[1]) (φ a) at h1
    rw [hθ 1] at h1
    simpa using h1

/-- Concrete `0`-axiom separation comparing `(ℤ, 0)` with `(ℤ[X], derivative')`: the canonical
inclusion `Polynomial.C : ℤ →+* ℤ[X]` is a `derivationThetaRel`-morphism, whereas no function
`θ : (ℤ → ℤ) → (ℤ[X] → ℤ[X])` can send `d₁^[n] ↦ d₂^[n]` for all `n : ℕ`. -/
theorem exists_derivationSemigroup_not_exists_theta_fun :
    ∃ (𝕜₁ R₁ 𝕜₂ R₂ : Type) (_ : CommRing 𝕜₁) (_ : CommRing R₁) (_ : Algebra 𝕜₁ R₁)
      (_ : CommRing 𝕜₂) (_ : CommRing R₂) (_ : Algebra 𝕜₂ R₂)
      (d₁ : Derivation 𝕜₁ R₁ R₁) (d₂ : Derivation 𝕜₂ R₂ R₂),
      (∃ φ : R₁ →+* R₂,
        IsThetaMorphism (derivationSemigroup d₁) (derivationSemigroup d₂)
          (derivationThetaRel d₁ d₂) Set.univ Set.univ
          (fun a : ↥(Set.univ : Set R₁) ↦ ⟨φ a.1, Set.mem_univ _⟩)) ∧
      ¬ ∃ θ : (R₁ → R₁) → (R₂ → R₂),
        ∀ n : ℕ, θ ((d₁ : R₁ → R₁)^[n]) = (d₂ : R₂ → R₂)^[n] := by
  let d₁ : Derivation ℤ ℤ ℤ := 0
  let d₂ : Derivation ℤ (Polynomial ℤ) (Polynomial ℤ) := Polynomial.derivative'
  refine ⟨ℤ, ℤ, ℤ, Polynomial ℤ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, d₁, d₂, ⟨Polynomial.C, ?_⟩, ?_⟩
  · refine (ringHom_commutes_derivation_iff_isThetaMorphism d₁ d₂ Polynomial.C).mp fun a ↦ ?_
    change Polynomial.C (0 : ℤ) = Polynomial.derivative (Polynomial.C a)
    simp
  · rintro ⟨θ, hθ⟩
    have hd1 : (d₁ : ℤ → ℤ)^[1] = (d₁ : ℤ → ℤ)^[2] := by
      ext a
      change (0 : ℤ) = (0 : ℤ)
      rfl
    have heq : (d₂ : Polynomial ℤ → Polynomial ℤ)^[1] =
        (d₂ : Polynomial ℤ → Polynomial ℤ)^[2] := by
      rw [← hθ 1, ← hθ 2, hd1]
    have hX := congrFun heq Polynomial.X
    change Polynomial.derivative (Polynomial.X : Polynomial ℤ) =
      Polynomial.derivative (Polynomial.derivative (Polynomial.X : Polynomial ℤ)) at hX
    simp at hX

end DerivationTheta

end Derivation

end Semigroup.OperatorSemigroup
