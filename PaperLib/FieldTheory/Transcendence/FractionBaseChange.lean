/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Transcendental Base Change of Finite Field Extension Degree

This module establishes transcendental base-change invariance and descent of finite field extension
degree under adjoining arbitrary polynomial indeterminates.

Given a field extension `F / E` and an arbitrary index type `α`, the canonical field embedding
`mvPolyFracMap E F α : FractionRing (MvPolynomial α E) →+* FractionRing (MvPolynomial α F)` has
field range `mvPolyFracSubfield E F α`, and `[F : E] < ∞` holds if and only if
`FractionRing (MvPolynomial α F)` is finite over `mvPolyFracSubfield E F α`, with exact degree
equality `[Frac(F[X_α]) : Frac(E[X_α])] = [F : E]`.

## Main definitions

* `PaperLib.FieldTheory.Transcendence.mvPolyFracMap`: canonical ring embedding
  `FractionRing (MvPolynomial α E) →+* FractionRing (MvPolynomial α F)` induced by `algebraMap E F`.
* `PaperLib.FieldTheory.Transcendence.mvPolyFracSubfield`: field range of `mvPolyFracMap E F α`
  inside `FractionRing (MvPolynomial α F)`.

## Main results

* `PaperLib.FieldTheory.Transcendence.submodule_eq_top_of_mul_closed`: a finite-dimensional
  `E`-subspace of a field `F` containing `1`, closed under multiplication, and containing a
  subring `R` with `IsFractionRing R F` equals `⊤`.
* `PaperLib.FieldTheory.Transcendence.linearIndependent_mvPolyFracSubfield`: persistence of
  `E`-linear independence over `mvPolyFracSubfield E F α`.
* `PaperLib.FieldTheory.Transcendence.finrank_mvPolyFracSubfield_of_finite`: ascent of finiteness
  and exact degree `[Frac(F[X_α]) : mvPolyFracSubfield E F α] = [F : E]`.
* `PaperLib.FieldTheory.Transcendence.module_finite_and_finrank_of_mvPolyFracSubfield`: converse
  base-change descent from `FractionRing (MvPolynomial α F) / mvPolyFracSubfield E F α` to `F / E`.
* `PaperLib.FieldTheory.Transcendence.module_finite_and_finrank_of_ringEquiv`: transport of
  `Module.Finite` and `Module.finrank` along a ring equivalence preserving subfields.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics **211**, Springer, 2002,
  DOI `10.1007/978-1-4613-0041-0`.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer-Verlag, 1995, DOI `10.1007/978-1-4612-5350-1`.
* N. Bourbaki, *Algebra. II. Chapters 4--7*, Elements of Mathematics, Springer-Verlag, 1990,
  ISBN `3-540-19375-8`.
-/

public section

open MvPolynomial

namespace PaperLib.FieldTheory.Transcendence

section TranscendentalBaseChange

/-- A finite-dimensional `E`-subspace `V` of a field `F` that contains `1`, is closed under
multiplication, and contains a subring `R` with `IsFractionRing R F` must equal `⊤`. -/
theorem submodule_eq_top_of_mul_closed {E F R : Type*} [Field E] [Field F] [Algebra E F]
    [CommRing R] [IsDomain R] [Algebra R F] [IsFractionRing R F]
    (V : Submodule E F) [Module.Finite E V]
    (h1 : (1 : F) ∈ V) (hmul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V)
    (hR : ∀ r : R, algebraMap R F r ∈ V) :
    V = ⊤ := by
  have hinv : ∀ x ∈ V, x⁻¹ ∈ V := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [V.zero_mem]
    · let L : V →ₗ[E] V :=
        { toFun := fun y ↦ ⟨x * y.1, hmul x hx y.1 y.2⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add x y₁.1 y₂.1)
          map_smul' := fun c y ↦ Subtype.ext (by
            change x * (c • y.1) = c • (x * y.1)
            rw [Algebra.smul_def, Algebra.smul_def]; ring) }
      have hLinj : Function.Injective L := fun y₁ y₂ hy ↦
        Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val hy))
      have hLsurj : Function.Surjective L := LinearMap.surjective_of_injective hLinj
      obtain ⟨z, hz⟩ := hLsurj ⟨1, h1⟩
      have hxz : x * z.1 = 1 := congrArg Subtype.val hz
      have hzeq : x⁻¹ = z.1 := by
        calc x⁻¹ = x⁻¹ * (x * z.1) := by rw [hxz, mul_one]
          _ = (x⁻¹ * x) * z.1 := by ring
          _ = z.1 := by rw [inv_mul_cancel₀ hx0, one_mul]
      rw [hzeq]
      exact z.2
  rw [eq_top_iff]
  intro y _
  obtain ⟨⟨num, den⟩, hfrac⟩ := IsLocalization.surj (nonZeroDivisors R) y
  have hden_ne : algebraMap R F den.1 ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
      (nonZeroDivisors.ne_zero den.2)
  have hy_eq : y = algebraMap R F num * (algebraMap R F den.1)⁻¹ := by
    rw [← hfrac, mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
  rw [hy_eq]
  exact hmul _ (hR num) _ (hinv _ (hR den.1))

/-- Canonical ring embedding `Frac(E[X_α]) →+* Frac(F[X_α])` induced by `algebraMap E F`. -/
@[expose] noncomputable def mvPolyFracMap (E F : Type*) [Field E] [Field F] [Algebra E F]
    (α : Type*) :
    FractionRing (MvPolynomial α E) →+* FractionRing (MvPolynomial α F) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial α F) (FractionRing (MvPolynomial α F))).comp
      (MvPolynomial.map (algebraMap E F)))
    ((IsFractionRing.injective (MvPolynomial α F) (FractionRing (MvPolynomial α F))).comp
      (MvPolynomial.map_injective (algebraMap E F) (RingHom.injective _)))

/-- On a polynomial `p : MvPolynomial α E`, `mvPolyFracMap E F α` agrees with coefficientwise base
change `MvPolynomial.map (algebraMap E F)`. -/
@[simp]
theorem mvPolyFracMap_algebraMap (E F : Type*) [Field E] [Field F] [Algebra E F] (α : Type*)
    (p : MvPolynomial α E) :
    mvPolyFracMap E F α (algebraMap (MvPolynomial α E) (FractionRing (MvPolynomial α E)) p) =
      algebraMap (MvPolynomial α F) (FractionRing (MvPolynomial α F))
        (MvPolynomial.map (algebraMap E F) p) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (MvPolynomial α F) (FractionRing (MvPolynomial α F))).comp
      (MvPolynomial.map (algebraMap E F)))
    ((IsFractionRing.injective (MvPolynomial α F) (FractionRing (MvPolynomial α F))).comp
      (MvPolynomial.map_injective (algebraMap E F) (RingHom.injective _))) p

/-- On base scalars `c : E`, `mvPolyFracMap E F α` agrees with `algebraMap E F`. -/
theorem mvPolyFracMap_algebraMap_base (E F : Type*) [Field E] [Field F] [Algebra E F] (α : Type*)
    (c : E) :
    mvPolyFracMap E F α (algebraMap E (FractionRing (MvPolynomial α E)) c) =
      algebraMap F (FractionRing (MvPolynomial α F)) (algebraMap E F c) := by
  rw [IsScalarTower.algebraMap_apply E (MvPolynomial α E),
    mvPolyFracMap_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F (MvPolynomial α F)]

/-- Image of `Frac(E[X_α])` inside `Frac(F[X_α])` as a subfield. -/
@[expose] noncomputable def mvPolyFracSubfield (E F : Type*) [Field E] [Field F] [Algebra E F]
    (α : Type*) :
    Subfield (FractionRing (MvPolynomial α F)) :=
  (mvPolyFracMap E F α).fieldRange

/-- Any `E`-linearly independent family in `F` remains linearly independent over
`mvPolyFracSubfield E F α` inside `Frac(F[X_α])`. -/
theorem linearIndependent_mvPolyFracSubfield {E F : Type*} [Field E] [Field F] [Algebra E F]
    (α : Type*) {ι : Type*} {v : ι → F} (hv : LinearIndependent E v) :
    LinearIndependent (mvPolyFracSubfield E F α)
      (fun i ↦ algebraMap F (FractionRing (MvPolynomial α F)) (v i)) := by
  classical
  let KE := FractionRing (MvPolynomial α E)
  let KF := FractionRing (MvPolynomial α F)
  let E' := mvPolyFracSubfield E F α
  rw [linearIndependent_iff']
  intro s c hc
  have hpre : ∀ i : ι, ∃ a : KE, mvPolyFracMap E F α a = (c i).1 := fun i ↦ (c i).2
  choose a ha using hpre
  have hfrac : ∀ i : ι, ∃ p : MvPolynomial α E × nonZeroDivisors (MvPolynomial α E),
      a i * algebraMap (MvPolynomial α E) KE p.2.1 = algebraMap (MvPolynomial α E) KE p.1 :=
    fun i ↦ IsLocalization.surj (nonZeroDivisors (MvPolynomial α E)) (a i)
  choose frac hfrac using hfrac
  let Q : MvPolynomial α E := ∏ j ∈ s, (frac j).2.1
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (frac j).2.2
  let P : ι → MvPolynomial α E :=
    fun i ↦ (frac i).1 * ∏ j ∈ s.erase i, (frac j).2.1
  have hP_eq : ∀ i ∈ s, a i * algebraMap (MvPolynomial α E) KE Q =
      algebraMap (MvPolynomial α E) KE (P i) := by
    intro i hi
    have hQsplit : Q = (frac i).2.1 * ∏ j ∈ s.erase i, (frac j).2.1 :=
      (Finset.mul_prod_erase s (fun j ↦ (frac j).2.1) hi).symm
    rw [hQsplit, map_mul, ← mul_assoc, hfrac i, ← map_mul]
  have hsum_zero : ∑ i ∈ s, MvPolynomial.map (algebraMap E F) (P i) * C (v i) = 0 := by
    apply IsFractionRing.injective (MvPolynomial α F) KF
    rw [map_zero, map_sum]
    have hmul0 : mvPolyFracMap E F α (algebraMap (MvPolynomial α E) KE Q) *
        (∑ i ∈ s, (c i).1 * algebraMap F KF (v i)) = 0 := by
      have hc' : ∑ i ∈ s, (c i).1 * algebraMap F KF (v i) = 0 := hc
      rw [hc', mul_zero]
    rw [Finset.mul_sum] at hmul0
    rw [← hmul0]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_mul, ← mvPolyFracMap_algebraMap, ← hP_eq i hi, map_mul, ha i]
    have hCv : algebraMap (MvPolynomial α F) KF (C (v i)) = algebraMap F KF (v i) := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F (MvPolynomial α F)]
    rw [hCv]
    ring
  have hP_zero : ∀ i ∈ s, P i = 0 := by
    have hcoeff : ∀ (m : α →₀ ℕ) (i : ι), i ∈ s → (P i).coeff m = 0 := by
      intro m
      have hlin : ∑ i ∈ s, ((P i).coeff m) • v i = 0 := by
        have hm := congrArg (fun f : MvPolynomial α F ↦ f.coeff m) hsum_zero
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum] at hm
        rw [← hm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm, coeff_C_mul, coeff_map, mul_comm, Algebra.smul_def]
      exact (linearIndependent_iff'.mp hv) s (fun i ↦ (P i).coeff m) hlin
    intro i hi
    ext m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact hcoeff m i hi
  intro i hi
  apply Subtype.ext
  change (c i).1 = 0
  rw [← ha i]
  have hQ_KE_ne : algebraMap (MvPolynomial α E) KE Q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne
  have ha0 : a i = 0 := by
    have h1 := hP_eq i hi
    rw [hP_zero i hi, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hQ_KE_ne
  rw [ha0, map_zero]

/-- If `[F : E] < ∞`, then `Frac(F[X_α])` is finite over `mvPolyFracSubfield E F α` of the exact
same degree `[F : E]`. -/
theorem finrank_mvPolyFracSubfield_of_finite {E F : Type*} [Field E] [Field F] [Algebra E F]
    [Module.Finite E F] (α : Type*) :
    Module.Finite (mvPolyFracSubfield E F α) (FractionRing (MvPolynomial α F)) ∧
    Module.finrank (mvPolyFracSubfield E F α) (FractionRing (MvPolynomial α F)) =
      Module.finrank E F := by
  let KE := FractionRing (MvPolynomial α E)
  let KF := FractionRing (MvPolynomial α F)
  let E' := mvPolyFracSubfield E F α
  let b := Module.finBasis E F
  let w : Fin (Module.finrank E F) → KF := fun i ↦ algebraMap F KF (b i)
  have hw_li : LinearIndependent E' w := linearIndependent_mvPolyFracSubfield α b.linearIndependent
  let V : Submodule E' KF := Submodule.span E' (Set.range w)
  have hV_fin : Module.Finite E' V :=
    Module.Finite.of_fg (Submodule.fg_span (Set.finite_range w))
  have hF_mem : ∀ x : F, algebraMap F KF x ∈ V := by
    intro x
    have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [hx, map_sum]
    refine V.sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    let c : E' := ⟨mvPolyFracMap E F α (algebraMap E KE (b.repr x i)), ⟨_, rfl⟩⟩
    have hc : algebraMap F KF (algebraMap E F (b.repr x i)) = c.1 :=
      (mvPolyFracMap_algebraMap_base E F α (b.repr x i)).symm
    rw [hc]
    exact V.smul_mem c (Submodule.subset_span ⟨i, rfl⟩)
  have hV_mul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        change algebraMap F KF (b i) * algebraMap F KF (b j) ∈ V
        rw [← map_mul]
        exact hF_mem (b i * b j)
      · rw [mul_zero]; exact V.zero_mem
      · intro y₁ y₂ _ _ h1 h2; rw [mul_add]; exact V.add_mem h1 h2
      · intro c y _ hy'
        rw [Algebra.smul_def, ← mul_assoc, mul_comm (w i), mul_assoc, ← Algebra.smul_def]
        exact V.smul_mem c hy'
    · intro y _; rw [zero_mul]; exact V.zero_mem
    · intro x₁ x₂ _ _ h1 h2 y hy; rw [add_mul]; exact V.add_mem (h1 y hy) (h2 y hy)
    · intro c x _ hx' y hy
      rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
      exact V.smul_mem c (hx' y hy)
  have hV_poly : ∀ P : MvPolynomial α F, algebraMap (MvPolynomial α F) KF P ∈ V := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F (MvPolynomial α F)]
      exact hF_mem c
    | add p q hp hq => rw [map_add]; exact V.add_mem hp hq
    | mul_X p a hp =>
      rw [map_mul]
      have hXa : algebraMap (MvPolynomial α F) KF (X a) ∈ V := by
        let c : E' := ⟨mvPolyFracMap E F α (algebraMap (MvPolynomial α E) KE (X a)), ⟨_, rfl⟩⟩
        have hc : algebraMap (MvPolynomial α F) KF (X a) = c • (1 : KF) := by
          rw [Algebra.smul_def, mul_one]
          change _ = mvPolyFracMap E F α (algebraMap (MvPolynomial α E) KE (X a))
          rw [mvPolyFracMap_algebraMap, map_X]
        rw [hc]
        exact V.smul_mem c (by simpa using hF_mem 1)
      exact hV_mul _ hp _ hXa
  have hV_top : V = ⊤ :=
    submodule_eq_top_of_mul_closed V (by simpa using hF_mem 1) hV_mul hV_poly
  let b' : Module.Basis (Fin (Module.finrank E F)) E' KF :=
    Module.Basis.mk hw_li (by rw [← hV_top])
  exact ⟨Module.Finite.of_basis b', by rw [Module.finrank_eq_card_basis b', Fintype.card_fin]⟩

/-- Converse base-change descent: if `Frac(F[X_α])` is finite over `mvPolyFracSubfield E F α`,
then `F` is finite over `E` of the exact same degree. -/
theorem module_finite_and_finrank_of_mvPolyFracSubfield {E F : Type*} [Field E] [Field F]
    [Algebra E F] (α : Type*)
    [Module.Finite (mvPolyFracSubfield E F α) (FractionRing (MvPolynomial α F))] :
    Module.Finite E F ∧
    Module.finrank E F =
      Module.finrank (mvPolyFracSubfield E F α) (FractionRing (MvPolynomial α F)) := by
  let d := Module.finrank (mvPolyFracSubfield E F α) (FractionRing (MvPolynomial α F))
  have hfin : Module.Finite E F := by
    by_contra hnot
    have hex : ∀ k : ℕ, ∃ v : Fin k → F, LinearIndependent E v := by
      intro k
      induction k with
      | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih
        have hne_top : Submodule.span E (Set.range v) ≠ ⊤ := by
          intro htop
          have : Module.Finite E (⊤ : Submodule E F) := by
            rw [← htop]
            exact Module.Finite.of_fg (Submodule.fg_span (Set.finite_range v))
          exact hnot (Module.Finite.equiv (Submodule.topEquiv (R := E) (M := F)))
        obtain ⟨x, hx⟩ : ∃ x : F, x ∉ Submodule.span E (Set.range v) := by
          by_contra hall
          push Not at hall
          exact hne_top (eq_top_iff.mpr fun y _ ↦ hall y)
        refine ⟨Fin.snoc v x, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hc
        have hclast : c (Fin.last k) = 0 := by
          by_contra hne
          have hxmem : x ∈ Submodule.span E (Set.range v) := by
            have h1 : c (Fin.last k) • x = -(∑ i : Fin k, c i.castSucc • v i) := by
              have hc' : ∑ i : Fin k, c i.castSucc • v i + c (Fin.last k) • x = 0 := by
                simpa [Fin.snoc_castSucc] using hc
              exact eq_neg_of_add_eq_zero_right hc'
            have h2 : x = (c (Fin.last k))⁻¹ • (-(∑ i : Fin k, c i.castSucc • v i)) := by
              rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
            rw [h2]
            refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_))
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          exact hx hxmem
        have hrest : ∀ i : Fin k, c i.castSucc = 0 := by
          have hc0 : ∑ i : Fin k, c i.castSucc • v i = 0 := by
            simpa [Fin.snoc_castSucc, hclast] using hc
          exact Fintype.linearIndependent_iff.mp hv (fun i ↦ c i.castSucc) hc0
        intro i
        refine Fin.lastCases hclast (fun j ↦ hrest j) i
    obtain ⟨v, hv⟩ := hex (d + 1)
    have hli := linearIndependent_mvPolyFracSubfield α hv
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact absurd hle (Nat.not_succ_le_self d)
  exact ⟨hfin, (finrank_mvPolyFracSubfield_of_finite α).2.symm⟩

/-- Transporting `Module.Finite` and `Module.finrank` of a subfield extension along a ring
equivalence `e : F₁ ≃+* F₂`. -/
theorem module_finite_and_finrank_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (L₁ : Subfield F₁) (L₂ : Subfield F₂)
    (he : ∀ x : F₁, x ∈ L₁ ↔ e x ∈ L₂) [Module.Finite L₁ F₁] :
    Module.Finite L₂ F₂ ∧ Module.finrank L₂ F₂ = Module.finrank L₁ F₁ := by
  let b := Module.finBasis L₁ F₁
  let w : Fin (Module.finrank L₁ F₁) → F₂ := fun i ↦ e (b i)
  have hw_li : LinearIndependent L₂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpre : ∀ i, e.symm (c i).1 ∈ L₁ := fun i ↦ (he _).mpr (by simp [(c i).2])
    let c₁ : Fin (Module.finrank L₁ F₁) → L₁ := fun i ↦ ⟨e.symm (c i).1, hpre i⟩
    have hc₁ : ∑ i, c₁ i • b i = 0 := by
      apply e.injective
      rw [map_zero, map_sum]
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change e ((c₁ i).1 * b i) = (c i).1 * e (b i)
      dsimp only [c₁]
      rw [map_mul, e.apply_symm_apply]
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent c₁ hc₁
    intro i
    apply Subtype.ext
    have hi : e.symm (c i).1 = 0 := congrArg Subtype.val (h0 i)
    simpa using congrArg e hi
  have hw_span : Submodule.span L₂ (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hx : e.symm y = ∑ i, b.repr (e.symm y) i • b i := (b.sum_repr (e.symm y)).symm
    have hy : y = ∑ i, (⟨e (b.repr (e.symm y) i).1,
        (he _).mp (b.repr (e.symm y) i).2⟩ : L₂) • w i := by
      calc y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e (∑ i, (b.repr (e.symm y) i).1 * b i) := congrArg e hx
        _ = ∑ i, e (b.repr (e.symm y) i).1 * e (b i) := by rw [map_sum]; simp [map_mul]
        _ = _ := rfl
    rw [hy]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₂ : Module.Basis (Fin (Module.finrank L₁ F₁)) L₂ F₂ :=
    Module.Basis.mk hw_li (by rw [hw_span])
  exact ⟨Module.Finite.of_basis b₂, by rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin]⟩

-- Non-vacuity check over `ℚ`: adjoining one indeterminate preserves finiteness and degree `1`.
example :
    Module.Finite (mvPolyFracSubfield ℚ ℚ (Fin 1)) (FractionRing (MvPolynomial (Fin 1) ℚ)) ∧
    Module.finrank (mvPolyFracSubfield ℚ ℚ (Fin 1))
      (FractionRing (MvPolynomial (Fin 1) ℚ)) = 1 := by
  simpa only [Module.finrank_self] using
    finrank_mvPolyFracSubfield_of_finite (E := ℚ) (F := ℚ) (Fin 1)

end TranscendentalBaseChange

end PaperLib.FieldTheory.Transcendence
