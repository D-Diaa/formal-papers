/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.HopfAlgebroid.HTensor

/-!
# Monoidal Coherence of the Matrix Tensor Product and $\mathcal{H}$-Hopf Algebroids

This module establishes the monoidal structure of the matrix tensor product
$\mathcal{A} \widetilde{\otimes} \mathcal{B}$ over a base field $M$—namely the canonical
associator $(\mathcal{A} \widetilde{\otimes} \mathcal{B}) \widetilde{\otimes} \mathcal{C}
\simeq_{\mathcal{H}} \mathcal{A} \widetilde{\otimes} (\mathcal{B} \widetilde{\otimes}
\mathcal{C})$ and the canonical left and right unit isomorphisms
$\mathcal{A} \simeq_{\mathcal{H}} \mathcal{D} \widetilde{\otimes} \mathcal{A}$ and
$\mathcal{A} \simeq_{\mathcal{H}} \mathcal{A} \widetilde{\otimes} \mathcal{D}$—and defines
Etingof–Varchenko $\mathcal{H}$-Hopf algebroids, proving that the shift-operator algebra
$\mathcal{D}$ is canonically an $\mathcal{H}$-Hopf algebroid.

## Main declarations

* `HopfAlgebroid.HTensor.assoc`: the canonical associator $\mathcal{H}$-algebra isomorphism
  $(\mathcal{A} \widetilde{\otimes} \mathcal{B}) \widetilde{\otimes} \mathcal{C}
  \simeq_{\mathcal{H}} \mathcal{A} \widetilde{\otimes} (\mathcal{B} \widetilde{\otimes}
  \mathcal{C})$.
* `HopfAlgebroid.HTensor.rightUnitEquiv`, `HopfAlgebroid.HTensor.leftUnitEquiv`: the canonical
  unit isomorphisms $\mathcal{A} \simeq_{\mathcal{H}} \mathcal{A} \widetilde{\otimes} \mathcal{D}$
  and $\mathcal{A} \simeq_{\mathcal{H}} \mathcal{D} \widetilde{\otimes} \mathcal{A}$.
* `HopfAlgebroid.HHopfAlgebroid`: an Etingof–Varchenko $\mathcal{H}$-Hopf algebroid
  $(\mathcal{A}, \varepsilon, \Delta, S)$.
* `HopfAlgebroid.ShiftAlgebra.instHHopfAlgebroid`: the canonical $\mathcal{H}$-Hopf algebroid
  structure on $\mathcal{D}$.
-/

public section

open scoped DirectSum TensorProduct

namespace HopfAlgebroid

namespace HTensor

/-! ### Associator $(\mathcal{A} \widetilde{\otimes} \mathcal{B}) \widetilde{\otimes} \mathcal{C}
\simeq_{\mathcal{H}} \mathcal{A} \widetilde{\otimes} (\mathcal{B} \widetilde{\otimes}
\mathcal{C})$ -/

private noncomputable def assocInnerR {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    (δ β : W) (c : GradeL R W M T C δ β) :
    HTensor R W M T A B →ₗ[R] HTensor R W M T A (HTensor R W M T B C) :=
  liftLinear
    (fun α γ δ' ↦
      if h : δ' = δ then
        LinearMap.mk₂ R
          (fun (a : GradeR R W M T A α γ) (b : GradeL R W M T B γ δ') ↦
            tmul a.property
              (tmul_mem_grade
                (cast (congrArg (b.val ∈ HAlgebra.grade (R := R) (W := W) (M := M) T γ ·) h)
                  b.property)
                c.property))
          (fun a₁ a₂ b ↦ by
            change tmul _ _ = tmul _ _ + tmul _ _
            exact tmul_add_left _ _ _)
          (fun r a b ↦ by
            change tmul _ _ = r • tmul _ _
            exact tmul_smul_left r _ _)
          (fun a b₁ b₂ ↦ by
            subst h
            change tmul a.property
              (tmul_mem_grade (add_mem b₁.property b₂.property) c.property) = _
            simp_rw [tmul_add_left b₁.property b₂.property c.property]
            exact tmul_add_right _ _ _)
          (fun r a b ↦ by
            subst h
            change tmul a.property
              (tmul_mem_grade (Submodule.smul_mem _ r b.property) c.property) = _
            simp_rw [tmul_smul_left r b.property c.property]
            exact tmul_smul_right r _ _)
      else 0)
    (fun α γ δ' f a b ↦ by
      split_ifs with h
      · subst h
        change tmul (HAlgebra.μR_mul_mem a.property f) (tmul_mem_grade b.property c.property) =
          tmul a.property (tmul_mem_grade (HAlgebra.μL_mul_mem b.property f) c.property)
        rw [tmul_μR_eq_μL a.property (tmul_mem_grade b.property c.property) f]
        have hμ : HAlgebra.μL (R := R) (W := W) (M := M) T f * tmul b.property c.property =
            tmul (HAlgebra.μL_mul_mem b.property f) c.property := by
          change μL R W M T B C f * tmul b.property c.property = _
          rw [μL_apply, tmul_mul_tmul]
          simp_rw [zero_add, one_mul]
        simp_rw [hμ]
      · rfl)

private theorem assocInnerR_tmul_same {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    {α γ δ β : W} {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ δ)
    (c : GradeL R W M T C δ β) :
    assocInnerR δ β c (tmul ha hb) = tmul ha (tmul_mem_grade hb c.property) := by
  simp only [assocInnerR, liftLinear_tmul, dite_true, LinearMap.mk₂_apply]

private theorem assocInnerR_tmul_ne {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    {α γ δ' δ β : W} (h : δ' ≠ δ) {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ δ')
    (c : GradeL R W M T C δ β) :
    assocInnerR δ β c (tmul ha hb) = 0 := by
  simp only [assocInnerR, liftLinear_tmul, dite_eq_right_of_eq_false (eq_false h),
    LinearMap.zero_apply]

/-- Underlying linear map of the forward associator `(A ⊗̃ B) ⊗̃ C →ₗ[R] A ⊗̃ (B ⊗̃ C)`. -/
private noncomputable def assocToLinear (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B]
    (C : Type*) [Ring C] [Algebra R C] [HAlgebra R W M T C] :
    HTensor R W M T (HTensor R W M T A B) C →ₗ[R]
      HTensor R W M T A (HTensor R W M T B C) :=
  liftLinear
    (fun α δ β ↦
      LinearMap.mk₂ R
        (fun (ab : GradeR R W M T (HTensor R W M T A B) α δ) (c : GradeL R W M T C δ β) ↦
          assocInnerR δ β c ab.val)
        (fun ab₁ ab₂ c ↦ map_add (assocInnerR δ β c) ab₁.val ab₂.val)
        (fun r ab c ↦ map_smul (assocInnerR δ β c) r ab.val)
        (fun ab c₁ c₂ ↦ by
          induction ab.val using induction_on with
          | h0 => simp
          | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
          | htmul α' γ' δ' a b ha hb =>
            by_cases h : δ' = δ
            · subst h
              rw [assocInnerR_tmul_same ha hb (c₁ + c₂), assocInnerR_tmul_same ha hb c₁,
                assocInnerR_tmul_same ha hb c₂]
              change tmul ha (tmul_mem_grade hb (add_mem c₁.property c₂.property)) = _
              simp_rw [tmul_add_right hb c₁.property c₂.property]
              exact tmul_add_right _ _ _
            · simp [assocInnerR_tmul_ne h])
        (fun r ab c ↦ by
          induction ab.val using induction_on with
          | h0 => simp
          | hadd x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
          | htmul α' γ' δ' a b ha hb =>
            by_cases h : δ' = δ
            · subst h
              rw [assocInnerR_tmul_same ha hb (r • c), assocInnerR_tmul_same ha hb c]
              change tmul ha (tmul_mem_grade hb (Submodule.smul_mem _ r c.property)) = _
              simp_rw [tmul_smul_right r hb c.property]
              exact tmul_smul_right r _ _
            · simp [assocInnerR_tmul_ne h]))
    (fun α δ β f ab c ↦ by
      rcases ab with ⟨ab, hab⟩
      induction hab using induction_on_grade with
      | h0 =>
        change assocInnerR δ β c (μR R W M T A B f * 0) = assocInnerR δ β (f • c) 0
        simp
      | hadd x₁ x₂ hx₁ hx₂ h₁ h₂ =>
        change assocInnerR δ β c (μR R W M T A B f * (x₁ + x₂)) =
          assocInnerR δ β (f • c) (x₁ + x₂)
        rw [mul_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | htmul γ a b ha hb =>
        change assocInnerR δ β c (μR R W M T A B f * tmul ha hb) =
          assocInnerR δ β (f • c) (tmul ha hb)
        rw [μR_apply, tmul_mul_tmul]
        simp_rw [zero_add, one_mul]
        rw [assocInnerR_tmul_same ha (HAlgebra.μR_mul_mem hb f) c,
          assocInnerR_tmul_same ha hb (f • c)]
        have hbal := tmul_μR_eq_μL hb c.property f
        change tmul ha (tmul_mem_grade (HAlgebra.μR_mul_mem hb f) c.property) =
          tmul ha (tmul_mem_grade hb (HAlgebra.μL_mul_mem c.property f))
        simp_rw [hbal])

private theorem assocToLinear_tmul {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    {α γ δ β : W} {a : A} {b : B} {c : C}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ δ)
    (hc : c ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) δ β) :
    assocToLinear R W M T A B C (tmul (tmul_mem_grade ha hb) hc) =
      tmul ha (tmul_mem_grade hb hc) := by
  simp only [assocToLinear, liftLinear_tmul, LinearMap.mk₂_apply]
  exact assocInnerR_tmul_same ha hb ⟨c, hc⟩

/-- Forward morphism `(A ⊗̃ B) ⊗̃ C →_H A ⊗̃ (B ⊗̃ C)` of the associator. -/
private noncomputable def assocToHom (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B]
    (C : Type*) [Ring C] [Algebra R C] [HAlgebra R W M T C] :
    HAlgebraHom R W M T
      (HTensor R W M T (HTensor R W M T A B) C)
      (HTensor R W M T A (HTensor R W M T B C)) where
  toAlgHom :=
    { toFun := assocToLinear R W M T A B C
      map_one' :=
        assocToLinear_tmul HAlgebra.one_mem_grade HAlgebra.one_mem_grade HAlgebra.one_mem_grade
      map_mul' := fun x y ↦ by
        induction x using induction_on with
        | h0 => simp
        | hadd x₁ x₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
        | htmul α₁ δ₁ β₁ ab₁ c₁ hab₁ hc₁ =>
          induction hab₁ using induction_on_grade with
          | h0 => simp
          | hadd u₁ u₂ hu₁ hu₂ h₁ h₂ =>
            rw [tmul_add_left hu₁ hu₂ hc₁, add_mul, map_add, map_add, add_mul, h₁, h₂]
          | htmul γ₁ a₁ b₁ ha₁ hb₁ =>
            induction y using induction_on with
            | h0 => simp
            | hadd y₁ y₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
            | htmul α₂ δ₂ β₂ ab₂ c₂ hab₂ hc₂ =>
              induction hab₂ using induction_on_grade with
              | h0 => simp
              | hadd v₁ v₂ hv₁ hv₂ h₁ h₂ =>
                rw [tmul_add_left hv₁ hv₂ hc₂, mul_add, map_add, map_add, mul_add, h₁, h₂]
              | htmul γ₂ a₂ b₂ ha₂ hb₂ =>
                rw [tmul_mul_tmul, assocToLinear_tmul ha₁ hb₁ hc₁,
                  assocToLinear_tmul ha₂ hb₂ hc₂]
                simp_rw [tmul_mul_tmul]
                exact assocToLinear_tmul (HAlgebra.mul_mem_grade ha₁ ha₂)
                  (HAlgebra.mul_mem_grade hb₁ hb₂) (HAlgebra.mul_mem_grade hc₁ hc₂)
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]
        exact congrArg (r • ·) (assocToLinear_tmul
          HAlgebra.one_mem_grade HAlgebra.one_mem_grade HAlgebra.one_mem_grade) }
  map_grade' := fun {α β x} hx ↦ by
    induction hx using induction_on_grade with
    | h0 =>
      change assocToLinear R W M T A B C 0 ∈ grade α β; rw [map_zero]; exact zero_mem _
    | hadd x₁ x₂ _ _ h₁ h₂ =>
      change assocToLinear R W M T A B C (x₁ + x₂) ∈ grade α β
      rw [map_add]; exact add_mem h₁ h₂
    | htmul δ ab c hab hc =>
      induction hab using induction_on_grade with
      | h0 =>
        change assocToLinear R W M T A B C (tmul _ hc) ∈ grade α β
        rw [tmul_zero_left, map_zero]; exact zero_mem _
      | hadd u₁ u₂ hu₁ hu₂ h₁ h₂ =>
        change assocToLinear R W M T A B C (tmul (add_mem hu₁ hu₂) hc) ∈ grade α β
        rw [tmul_add_left hu₁ hu₂ hc, map_add]; exact add_mem h₁ h₂
      | htmul γ a b ha hb =>
        change assocToLinear R W M T A B C (tmul (tmul_mem_grade ha hb) hc) ∈ grade α β
        rw [assocToLinear_tmul ha hb hc]
        exact tmul_mem_grade ha (tmul_mem_grade hb hc)
  map_μL' := fun f ↦
    assocToLinear_tmul (HAlgebra.μL_mem_grade f) HAlgebra.one_mem_grade HAlgebra.one_mem_grade
  map_μR' := fun f ↦
    assocToLinear_tmul HAlgebra.one_mem_grade HAlgebra.one_mem_grade (HAlgebra.μR_mem_grade f)

private theorem assocToHom_tmul {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    {α γ δ β : W} {a : A} {b : B} {c : C}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ δ)
    (hc : c ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) δ β) :
    assocToHom R W M T A B C (tmul (tmul_mem_grade ha hb) hc) =
      tmul ha (tmul_mem_grade hb hc) :=
  assocToLinear_tmul ha hb hc

private noncomputable def assocInnerL {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    (α γ : W) (a : GradeR R W M T A α γ) :
    HTensor R W M T B C →ₗ[R] HTensor R W M T (HTensor R W M T A B) C :=
  liftLinear
    (fun γ' δ β ↦
      if h : γ' = γ then
        LinearMap.mk₂ R
          (fun (b : GradeR R W M T B γ' δ) (c : GradeL R W M T C δ β) ↦
            tmul
              (tmul_mem_grade a.property
                (cast (congrArg (b.val ∈ HAlgebra.grade (R := R) (W := W) (M := M) T · δ) h)
                  b.property))
              c.property)
          (fun b₁ b₂ c ↦ by
            subst h
            change tmul (tmul_mem_grade a.property (add_mem b₁.property b₂.property))
              c.property = _
            simp_rw [tmul_add_right a.property b₁.property b₂.property]
            exact tmul_add_left _ _ _)
          (fun r b c ↦ by
            subst h
            change tmul (tmul_mem_grade a.property (Submodule.smul_mem _ r b.property))
              c.property = _
            simp_rw [tmul_smul_right r a.property b.property]
            exact tmul_smul_left r _ _)
          (fun b c₁ c₂ ↦ by
            change tmul _ _ = tmul _ _ + tmul _ _
            exact tmul_add_right _ _ _)
          (fun r b c ↦ by
            change tmul _ _ = r • tmul _ _
            exact tmul_smul_right r _ _)
      else 0)
    (fun γ' δ β f b c ↦ by
      split_ifs with h
      · subst h
        change tmul (tmul_mem_grade a.property (HAlgebra.μR_mul_mem b.property f)) c.property =
          tmul (tmul_mem_grade a.property b.property) (HAlgebra.μL_mul_mem c.property f)
        rw [← tmul_μR_eq_μL (tmul_mem_grade a.property b.property) c.property f]
        have hμ : HAlgebra.μR (R := R) (W := W) (M := M) T f * tmul a.property b.property =
            tmul a.property (HAlgebra.μR_mul_mem b.property f) := by
          change μR R W M T A B f * tmul a.property b.property = _
          rw [μR_apply, tmul_mul_tmul]
          simp_rw [zero_add, one_mul]
        simp_rw [hμ]
      · rfl)

private theorem assocInnerL_tmul_same {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    {α γ δ β : W} (a : GradeR R W M T A α γ) {b : B} {c : C}
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ δ)
    (hc : c ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) δ β) :
    assocInnerL α γ a (tmul hb hc) = tmul (tmul_mem_grade a.property hb) hc := by
  simp only [assocInnerL, liftLinear_tmul, dite_true, LinearMap.mk₂_apply]

private theorem assocInnerL_tmul_ne {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    {α γ γ' δ β : W} (h : γ' ≠ γ) (a : GradeR R W M T A α γ) {b : B} {c : C}
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ' δ)
    (hc : c ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) δ β) :
    assocInnerL α γ a (tmul hb hc) = 0 := by
  simp only [assocInnerL, liftLinear_tmul, dite_eq_right_of_eq_false (eq_false h),
    LinearMap.zero_apply]

private noncomputable def assocInvLinear (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B]
    (C : Type*) [Ring C] [Algebra R C] [HAlgebra R W M T C] :
    HTensor R W M T A (HTensor R W M T B C) →ₗ[R]
      HTensor R W M T (HTensor R W M T A B) C :=
  liftLinear
    (fun α γ β ↦
      LinearMap.mk₂ R
        (fun (a : GradeR R W M T A α γ) (bc : GradeL R W M T (HTensor R W M T B C) γ β) ↦
          assocInnerL α γ a bc.val)
        (fun a₁ a₂ bc ↦ by
          induction bc.val using induction_on with
          | h0 => simp
          | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
          | htmul γ' δ' β' b c hb hc =>
            by_cases h : γ' = γ
            · subst h
              rw [assocInnerL_tmul_same (a₁ + a₂) hb hc, assocInnerL_tmul_same a₁ hb hc,
                assocInnerL_tmul_same a₂ hb hc]
              change tmul (tmul_mem_grade (add_mem a₁.property a₂.property) hb) hc = _
              simp_rw [tmul_add_left a₁.property a₂.property hb]
              exact tmul_add_left _ _ _
            · simp [assocInnerL_tmul_ne h])
        (fun r a bc ↦ by
          induction bc.val using induction_on with
          | h0 => simp
          | hadd x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
          | htmul γ' δ' β' b c hb hc =>
            by_cases h : γ' = γ
            · subst h
              rw [assocInnerL_tmul_same (r • a) hb hc, assocInnerL_tmul_same a hb hc]
              change tmul (tmul_mem_grade (Submodule.smul_mem _ r a.property) hb) hc = _
              simp_rw [tmul_smul_left r a.property hb]
              exact tmul_smul_left r _ _
            · simp [assocInnerL_tmul_ne h])
        (fun a bc₁ bc₂ ↦ map_add (assocInnerL α γ a) bc₁.val bc₂.val)
        (fun r a bc ↦ map_smul (assocInnerL α γ a) r bc.val))
    (fun α γ β f a bc ↦ by
      rcases bc with ⟨bc, hbc⟩
      induction hbc using induction_on_grade with
      | h0 =>
        change assocInnerL α γ (f • a) 0 = assocInnerL α γ a (μL R W M T B C f * 0)
        simp
      | hadd x₁ x₂ hx₁ hx₂ h₁ h₂ =>
        change assocInnerL α γ (f • a) (x₁ + x₂) =
          assocInnerL α γ a (μL R W M T B C f * (x₁ + x₂))
        rw [mul_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | htmul δ b c hb hc =>
        change assocInnerL α γ (f • a) (tmul hb hc) =
          assocInnerL α γ a (μL R W M T B C f * tmul hb hc)
        rw [μL_apply, tmul_mul_tmul]
        simp_rw [zero_add, one_mul]
        rw [assocInnerL_tmul_same (f • a) hb hc,
          assocInnerL_tmul_same a (HAlgebra.μL_mul_mem hb f) hc]
        have hbal := tmul_μR_eq_μL a.property hb f
        change tmul (tmul_mem_grade (HAlgebra.μR_mul_mem a.property f) hb) hc =
          tmul (tmul_mem_grade a.property (HAlgebra.μL_mul_mem hb f)) hc
        simp_rw [hbal])

private theorem assocInvLinear_tmul {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    {α γ δ β : W} {a : A} {b : B} {c : C}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ δ)
    (hc : c ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) δ β) :
    assocInvLinear R W M T A B C (tmul ha (tmul_mem_grade hb hc)) =
      tmul (tmul_mem_grade ha hb) hc := by
  simp only [assocInvLinear, liftLinear_tmul, LinearMap.mk₂_apply]
  exact assocInnerL_tmul_same ⟨a, ha⟩ hb hc

/-- Inverse morphism `A ⊗̃ (B ⊗̃ C) →_H (A ⊗̃ B) ⊗̃ C` of the associator. -/
private noncomputable def assocInvHom (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B]
    (C : Type*) [Ring C] [Algebra R C] [HAlgebra R W M T C] :
    HAlgebraHom R W M T
      (HTensor R W M T A (HTensor R W M T B C))
      (HTensor R W M T (HTensor R W M T A B) C) where
  toAlgHom :=
    { toFun := assocInvLinear R W M T A B C
      map_one' :=
        assocInvLinear_tmul HAlgebra.one_mem_grade HAlgebra.one_mem_grade HAlgebra.one_mem_grade
      map_mul' := fun x y ↦ by
        induction x using induction_on with
        | h0 => simp
        | hadd x₁ x₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
        | htmul α₁ γ₁ β₁ a₁ bc₁ ha₁ hbc₁ =>
          induction hbc₁ using induction_on_grade with
          | h0 => simp
          | hadd u₁ u₂ hu₁ hu₂ h₁ h₂ =>
            rw [tmul_add_right ha₁ hu₁ hu₂, add_mul, map_add, map_add, add_mul, h₁, h₂]
          | htmul δ₁ b₁ c₁ hb₁ hc₁ =>
            induction y using induction_on with
            | h0 => simp
            | hadd y₁ y₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
            | htmul α₂ γ₂ β₂ a₂ bc₂ ha₂ hbc₂ =>
              induction hbc₂ using induction_on_grade with
              | h0 => simp
              | hadd v₁ v₂ hv₁ hv₂ h₁ h₂ =>
                rw [tmul_add_right ha₂ hv₁ hv₂, mul_add, map_add, map_add, mul_add, h₁, h₂]
              | htmul δ₂ b₂ c₂ hb₂ hc₂ =>
                rw [tmul_mul_tmul, assocInvLinear_tmul ha₁ hb₁ hc₁,
                  assocInvLinear_tmul ha₂ hb₂ hc₂]
                simp_rw [tmul_mul_tmul]
                exact assocInvLinear_tmul (HAlgebra.mul_mem_grade ha₁ ha₂)
                  (HAlgebra.mul_mem_grade hb₁ hb₂) (HAlgebra.mul_mem_grade hc₁ hc₂)
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]
        exact congrArg (r • ·) (assocInvLinear_tmul
          HAlgebra.one_mem_grade HAlgebra.one_mem_grade HAlgebra.one_mem_grade) }
  map_grade' := fun {α β x} hx ↦ by
    induction hx using induction_on_grade with
    | h0 =>
      change assocInvLinear R W M T A B C 0 ∈ grade α β; rw [map_zero]; exact zero_mem _
    | hadd x₁ x₂ _ _ h₁ h₂ =>
      change assocInvLinear R W M T A B C (x₁ + x₂) ∈ grade α β
      rw [map_add]; exact add_mem h₁ h₂
    | htmul γ a bc ha hbc =>
      induction hbc using induction_on_grade with
      | h0 =>
        change assocInvLinear R W M T A B C (tmul ha _) ∈ grade α β
        rw [tmul_zero_right, map_zero]; exact zero_mem _
      | hadd u₁ u₂ hu₁ hu₂ h₁ h₂ =>
        change assocInvLinear R W M T A B C (tmul ha (add_mem hu₁ hu₂)) ∈ grade α β
        rw [tmul_add_right ha hu₁ hu₂, map_add]; exact add_mem h₁ h₂
      | htmul δ b c hb hc =>
        change assocInvLinear R W M T A B C (tmul ha (tmul_mem_grade hb hc)) ∈ grade α β
        rw [assocInvLinear_tmul ha hb hc]
        exact tmul_mem_grade (tmul_mem_grade ha hb) hc
  map_μL' := fun f ↦
    assocInvLinear_tmul (HAlgebra.μL_mem_grade f) HAlgebra.one_mem_grade HAlgebra.one_mem_grade
  map_μR' := fun f ↦
    assocInvLinear_tmul HAlgebra.one_mem_grade HAlgebra.one_mem_grade (HAlgebra.μR_mem_grade f)

private theorem assocInvHom_tmul {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
    {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]
    {α γ δ β : W} {a : A} {b : B} {c : C}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ δ)
    (hc : c ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) δ β) :
    assocInvHom R W M T A B C (tmul ha (tmul_mem_grade hb hc)) =
      tmul (tmul_mem_grade ha hb) hc :=
  assocInvLinear_tmul ha hb hc

/-- The canonical associator `H`-algebra isomorphism `(A ⊗̃ B) ⊗̃ C ≃_H A ⊗̃ (B ⊗̃ C)`. -/
noncomputable def assoc (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [Field M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B]
    (C : Type*) [Ring C] [Algebra R C] [HAlgebra R W M T C] :
    HAlgebraEquiv R W M T
      (HTensor R W M T (HTensor R W M T A B) C)
      (HTensor R W M T A (HTensor R W M T B C)) :=
  HAlgebraEquiv.ofHAlgebraHom (assocToHom R W M T A B C) (assocInvHom R W M T A B C)
    (by
      apply HAlgebraHom.ext; intro x
      induction x using induction_on with
      | h0 => simp
      | hadd x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | htmul α δ β ab c hab hc =>
        induction hab using induction_on_grade with
        | h0 => simp
        | hadd u₁ u₂ hu₁ hu₂ h₁ h₂ =>
          rw [tmul_add_left hu₁ hu₂ hc, map_add, map_add, h₁, h₂]
        | htmul γ a b ha hb =>
          simp only [HAlgebraHom.comp_apply, HAlgebraHom.id_apply, assocToHom_tmul,
            assocInvHom_tmul])
    (by
      apply HAlgebraHom.ext; intro x
      induction x using induction_on with
      | h0 => simp
      | hadd x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | htmul α γ β a bc ha hbc =>
        induction hbc using induction_on_grade with
        | h0 => simp
        | hadd u₁ u₂ hu₁ hu₂ h₁ h₂ =>
          rw [tmul_add_right ha hu₁ hu₂, map_add, map_add, h₁, h₂]
        | htmul δ b c hb hc =>
          simp only [HAlgebraHom.comp_apply, HAlgebraHom.id_apply, assocInvHom_tmul,
            assocToHom_tmul])

section AssocLemmas

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
  {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
  {C : Type*} [Ring C] [Algebra R C] [HAlgebra R W M T C]

@[simp, grind =]
theorem assoc_tmul {α γ δ β : W} {a : A} {b : B} {c : C}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ δ)
    (hc : c ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) δ β) :
    assoc R W M T A B C (tmul (tmul_mem_grade ha hb) hc) = tmul ha (tmul_mem_grade hb hc) :=
  assocToHom_tmul ha hb hc

@[simp, grind =]
theorem assoc_symm_tmul {α γ δ β : W} {a : A} {b : B} {c : C}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ δ)
    (hc : c ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) δ β) :
    (assoc R W M T A B C).symm (tmul ha (tmul_mem_grade hb hc)) =
      tmul (tmul_mem_grade ha hb) hc :=
  assocInvHom_tmul ha hb hc

end AssocLemmas

/-! ### Canonical Unit Isomorphisms $A \simeq_{\mathcal{H}} A \widetilde{\otimes} \mathcal{D}$ and
$A \simeq_{\mathcal{H}} \mathcal{D} \widetilde{\otimes} A$ -/

private noncomputable def rightUnitToHom (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M)) (A : Type*) [Ring A] [Algebra R A]
    [HAlgebra R W M T A] :
    HAlgebraHom R W M T A (HTensor R W M T A (ShiftAlgebra R W M T)) :=
  let lm : A →ₗ[R] HTensor R W M T A (ShiftAlgebra R W M T) :=
    (DirectSum.toModule R (W × W) (HTensor R W M T A (ShiftAlgebra R W M T)) fun p ↦
      { toFun := fun a ↦ tmul a.2 (ShiftAlgebra.single_mem_grade p.2 (1 : M))
        map_add' := fun a₁ a₂ ↦ tmul_add_left a₁.2 a₂.2 _
        map_smul' := fun r a ↦ tmul_smul_left r a.2 _ }).comp
      (HAlgebra.decompose R W M T A).toLinearMap
  have hlm : ∀ {α β : W} {a : A}
      (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β),
      lm a = tmul ha (ShiftAlgebra.single_mem_grade β (1 : M)) := by
    intro α β a ha
    simp only [lm, LinearMap.comp_apply, LinearEquiv.coe_coe, HAlgebra.decompose_of_mem ha,
      DirectSum.toModule_lof]
    rfl
  { toAlgHom :=
      { toFun := lm
        map_one' := hlm HAlgebra.one_mem_grade
        map_mul' := fun a b ↦ by
          refine HAlgebra.induction_on R W M T (P := fun x ↦ lm (x * b) = lm x * lm b)
            (by simp) ?_ (fun x₁ x₂ h₁ h₂ ↦ by rw [add_mul, map_add, map_add, add_mul, h₁, h₂]) a
          intro α₁ β₁ x hx
          refine HAlgebra.induction_on R W M T (P := fun y ↦ lm (x * y) = lm x * lm y)
            (by simp) ?_ (fun y₁ y₂ h₁ h₂ ↦ by rw [mul_add, map_add, map_add, mul_add, h₁, h₂]) b
          intro α₂ β₂ y hy
          rw [hlm (HAlgebra.mul_mem_grade hx hy), hlm hx, hlm hy, tmul_mul_tmul]
          simp_rw [ShiftAlgebra.single_mul_single, map_one, mul_one]
        map_zero' := map_zero lm
        map_add' := map_add lm
        commutes' := fun r ↦ by
          change lm (algebraMap R A r) = r • 1
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hlm HAlgebra.one_mem_grade]
          rfl }
    map_grade' := fun {α β a} ha ↦ by
      change lm a ∈ grade α β
      rw [hlm ha]
      exact tmul_mem_grade ha (ShiftAlgebra.single_mem_grade β 1)
    map_μL' := fun f ↦ hlm (HAlgebra.μL_mem_grade f)
    map_μR' := fun f ↦ by
      change lm (HAlgebra.μR (R := R) (W := W) (M := M) T f) =
        μR R W M T A (ShiftAlgebra R W M T) f
      rw [hlm (HAlgebra.μR_mem_grade f)]
      have h2 := tmul_μR_eq_μL
        (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := A))
        (ShiftAlgebra.single_mem_grade (R := R) (T := T) (0 : W) (1 : M)) f
      simpa [μR_apply] using h2 }

private theorem rightUnitToHom_of_mem {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)} {A : Type*} [Ring A] [Algebra R A]
    [HAlgebra R W M T A] {α β : W} {a : A}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β) :
    rightUnitToHom R W M T A a =
      tmul ha (ShiftAlgebra.single_mem_grade (R := R) (T := T) β (1 : M)) := by
  change (rightUnitToHom R W M T A).toAlgHom a = _
  dsimp only [rightUnitToHom]
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, HAlgebra.decompose_of_mem ha, DirectSum.toModule_lof]
  rfl

private noncomputable def rightUnitInvHom (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M)) (A : Type*) [Ring A] [Algebra R A]
    [HAlgebra R W M T A] :
    HAlgebraHom R W M T (HTensor R W M T A (ShiftAlgebra R W M T)) A :=
  let lm : HTensor R W M T A (ShiftAlgebra R W M T) →ₗ[R] A :=
    liftLinear
      (fun α γ β ↦
        LinearMap.mk₂ R
          (fun (a : GradeR R W M T A α γ)
               (d : GradeL R W M T (ShiftAlgebra R W M T) γ β) ↦
            HAlgebra.μR (R := R) (W := W) (M := M) T (d.val.coeff γ) * a.val)
          (fun a₁ a₂ d ↦ mul_add _ _ _)
          (fun r a d ↦ mul_smul_comm r _ _)
          (fun a d₁ d₂ ↦ by
            change HAlgebra.μR (R := R) (W := W) (M := M) T (d₁.val.coeff γ + d₂.val.coeff γ) *
              a.val = _
            rw [map_add, add_mul])
          (fun r a d ↦ by
            change HAlgebra.μR (R := R) (W := W) (M := M) T (r • d.val.coeff γ) * a.val = _
            rw [map_smul, smul_mul_assoc]))
      (fun α γ β f a d ↦ by
        change HAlgebra.μR (R := R) (W := W) (M := M) T (d.val.coeff γ) *
            (HAlgebra.μR (R := R) (W := W) (M := M) T f * a.val) =
          HAlgebra.μR (R := R) (W := W) (M := M) T
            ((ShiftAlgebra.single 0 f * d.val).coeff γ) * a.val
        rw [ShiftAlgebra.coeff_single_zero_mul, ← mul_assoc, ← map_mul, mul_comm])
  { toAlgHom :=
      { toFun := lm
        map_one' := by
          change lm (tmul HAlgebra.one_mem_grade (ShiftAlgebra.single_mem_grade 0 (1 : M))) = 1
          simp only [lm, liftLinear_tmul, LinearMap.mk₂_apply, ShiftAlgebra.coeff_single_same,
            map_one, one_mul]
        map_mul' := fun x y ↦ by
          induction x using induction_on with
          | h0 => simp
          | hadd x₁ x₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
          | htmul α₁ γ₁ β₁ a d₁ ha hd₁ =>
            induction y using induction_on with
            | h0 => simp
            | hadd y₁ y₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
            | htmul α₂ γ₂ β₂ b d₂ hb hd₂ =>
              by_cases h1 : γ₁ = β₁
              · subst h1
                obtain ⟨f, rfl⟩ := (ShiftAlgebra.mem_grade_self_iff γ₁ d₁).mp hd₁
                by_cases h2 : γ₂ = β₂
                · subst h2
                  obtain ⟨g, rfl⟩ := (ShiftAlgebra.mem_grade_self_iff γ₂ d₂).mp hd₂
                  simp only [tmul_mul_tmul, lm, liftLinear_tmul, LinearMap.mk₂_apply,
                    ShiftAlgebra.single_mul_single, ShiftAlgebra.coeff_single_same, map_mul]
                  calc HAlgebra.μR (R := R) (W := W) (M := M) T f *
                          HAlgebra.μR (R := R) (W := W) (M := M) T (shift T (-γ₁) g) * (a * b)
                      = HAlgebra.μR (R := R) (W := W) (M := M) T f *
                          (HAlgebra.μR (R := R) (W := W) (M := M) T (shift T (-γ₁) g) * a) * b := by
                          simp [mul_assoc]
                    _ = HAlgebra.μR (R := R) (W := W) (M := M) T f *
                          (a * HAlgebra.μR (R := R) (W := W) (M := M) T g) * b := by
                          rw [HAlgebra.mul_μR_eq ha g]
                    _ = HAlgebra.μR (R := R) (W := W) (M := M) T f * a *
                          (HAlgebra.μR (R := R) (W := W) (M := M) T g * b) := by
                          simp [mul_assoc]
                · have h0 : d₂ = 0 := (ShiftAlgebra.mem_grade_of_ne_iff h2 d₂).mp hd₂
                  subst h0; simp [tmul_zero_right]
              · have h0 : d₁ = 0 := (ShiftAlgebra.mem_grade_of_ne_iff h1 d₁).mp hd₁
                subst h0; simp [tmul_zero_right]
        map_zero' := map_zero lm
        map_add' := map_add lm
        commutes' := fun r ↦ by
          change lm (r • 1) = algebraMap R A r
          rw [map_smul, Algebra.algebraMap_eq_smul_one]
          congr 1
          change lm (tmul HAlgebra.one_mem_grade (ShiftAlgebra.single_mem_grade 0 (1 : M))) = 1
          simp only [lm, liftLinear_tmul, LinearMap.mk₂_apply, ShiftAlgebra.coeff_single_same,
            map_one, one_mul] }
    map_grade' := by
      intro α β x hx
      induction hx using induction_on_grade with
      | h0 =>
        change lm 0 ∈ HAlgebra.grade (R := R) (W := W) (M := M) T α β
        rw [map_zero]; exact zero_mem _
      | hadd x₁ x₂ _ _ h₁ h₂ =>
        change lm (x₁ + x₂) ∈ HAlgebra.grade (R := R) (W := W) (M := M) T α β
        rw [map_add]; exact add_mem h₁ h₂
      | htmul γ a d ha hd =>
        by_cases h : γ = β
        · subst h
          change lm (tmul ha hd) ∈ HAlgebra.grade (R := R) (W := W) (M := M) T α γ
          simp only [lm, liftLinear_tmul, LinearMap.mk₂_apply]
          exact HAlgebra.μR_mul_mem ha _
        · have h0 : d = 0 := (ShiftAlgebra.mem_grade_of_ne_iff h d).mp hd
          subst h0
          change lm (tmul ha hd) ∈ HAlgebra.grade (R := R) (W := W) (M := M) T α β
          rw [tmul_zero_right, map_zero]; exact zero_mem _
    map_μL' := fun f ↦ by
      change lm (μL R W M T A (ShiftAlgebra R W M T) f) =
        HAlgebra.μL (R := R) (W := W) (M := M) T f
      simp only [μL_apply, lm, liftLinear_tmul, LinearMap.mk₂_apply, ShiftAlgebra.one_eq_single,
        ShiftAlgebra.coeff_single_same, map_one, one_mul]
    map_μR' := fun f ↦ by
      change lm (μR R W M T A (ShiftAlgebra R W M T) f) =
        HAlgebra.μR (R := R) (W := W) (M := M) T f
      simp only [μR_apply, lm, liftLinear_tmul, LinearMap.mk₂_apply, ShiftAlgebra.μR_apply,
        ShiftAlgebra.coeff_single_same, mul_one] }

private theorem rightUnitInvHom_tmul {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)} {A : Type*} [Ring A] [Algebra R A]
    [HAlgebra R W M T A] {α γ β : W} {a : A} {d : ShiftAlgebra R W M T}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hd : d ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    rightUnitInvHom R W M T A (tmul ha hd) =
      HAlgebra.μR (R := R) (W := W) (M := M) T (d.coeff γ) * a := by
  change (rightUnitInvHom R W M T A).toAlgHom (tmul ha hd) = _
  dsimp only [rightUnitInvHom]
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, liftLinear_tmul,
    LinearMap.mk₂_apply]

/-- Canonical right unit isomorphism `A ≃_H A ⊗̃ 𝒟` of `H`-algebras. -/
noncomputable def rightUnitEquiv (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M)) (A : Type*) [Ring A] [Algebra R A]
    [HAlgebra R W M T A] :
    HAlgebraEquiv R W M T A (HTensor R W M T A (ShiftAlgebra R W M T)) :=
  HAlgebraEquiv.ofHAlgebraHom (rightUnitToHom R W M T A) (rightUnitInvHom R W M T A)
    (HAlgebraHom.ext_grade fun α β a ha ↦ by
      rw [HAlgebraHom.comp_apply, HAlgebraHom.id_apply, rightUnitToHom_of_mem ha,
        rightUnitInvHom_tmul, ShiftAlgebra.coeff_single_same, map_one, one_mul])
    (by
      apply HAlgebraHom.ext; intro x
      induction x using induction_on with
      | h0 => simp
      | hadd x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | htmul α γ β a d ha hd =>
        by_cases h : γ = β
        · subst h
          obtain ⟨f, rfl⟩ := (ShiftAlgebra.mem_grade_self_iff γ d).mp hd
          rw [HAlgebraHom.comp_apply, HAlgebraHom.id_apply, rightUnitInvHom_tmul ha hd,
            ShiftAlgebra.coeff_single_same, rightUnitToHom_of_mem (HAlgebra.μR_mul_mem ha f),
            tmul_μR_eq_μL ha (ShiftAlgebra.single_mem_grade γ 1) f]
          have hμ : HAlgebra.μL (R := R) (W := W) (M := M) T f *
              ShiftAlgebra.single (R := R) (T := T) γ (1 : M) =
              ShiftAlgebra.single γ f := by
            change ShiftAlgebra.single 0 f * ShiftAlgebra.single γ 1 = _
            simp
          simp_rw [hμ]
        · have h0 : d = 0 := (ShiftAlgebra.mem_grade_of_ne_iff h d).mp hd
          subst h0; simp [tmul_zero_right])

private noncomputable def leftUnitToHom (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M)) (A : Type*) [Ring A] [Algebra R A]
    [HAlgebra R W M T A] :
    HAlgebraHom R W M T A (HTensor R W M T (ShiftAlgebra R W M T) A) :=
  let lm : A →ₗ[R] HTensor R W M T (ShiftAlgebra R W M T) A :=
    (DirectSum.toModule R (W × W) (HTensor R W M T (ShiftAlgebra R W M T) A) fun p ↦
      { toFun := fun a ↦ tmul (ShiftAlgebra.single_mem_grade p.1 (1 : M)) a.2
        map_add' := fun a₁ a₂ ↦ tmul_add_right _ a₁.2 a₂.2
        map_smul' := fun r a ↦ tmul_smul_right r _ a.2 }).comp
      (HAlgebra.decompose R W M T A).toLinearMap
  have hlm : ∀ {α β : W} {a : A}
      (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β),
      lm a = tmul (ShiftAlgebra.single_mem_grade α (1 : M)) ha := by
    intro α β a ha
    simp only [lm, LinearMap.comp_apply, LinearEquiv.coe_coe, HAlgebra.decompose_of_mem ha,
      DirectSum.toModule_lof]
    rfl
  { toAlgHom :=
      { toFun := lm
        map_one' := hlm HAlgebra.one_mem_grade
        map_mul' := fun a b ↦ by
          refine HAlgebra.induction_on R W M T (P := fun x ↦ lm (x * b) = lm x * lm b)
            (by simp) ?_ (fun x₁ x₂ h₁ h₂ ↦ by rw [add_mul, map_add, map_add, add_mul, h₁, h₂]) a
          intro α₁ β₁ x hx
          refine HAlgebra.induction_on R W M T (P := fun y ↦ lm (x * y) = lm x * lm y)
            (by simp) ?_ (fun y₁ y₂ h₁ h₂ ↦ by rw [mul_add, map_add, map_add, mul_add, h₁, h₂]) b
          intro α₂ β₂ y hy
          rw [hlm (HAlgebra.mul_mem_grade hx hy), hlm hx, hlm hy, tmul_mul_tmul]
          simp_rw [ShiftAlgebra.single_mul_single, map_one, mul_one]
        map_zero' := map_zero lm
        map_add' := map_add lm
        commutes' := fun r ↦ by
          change lm (algebraMap R A r) = r • 1
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hlm HAlgebra.one_mem_grade]
          rfl }
    map_grade' := fun {α β a} ha ↦ by
      change lm a ∈ grade α β
      rw [hlm ha]
      exact tmul_mem_grade (ShiftAlgebra.single_mem_grade α 1) ha
    map_μL' := fun f ↦ by
      change lm (HAlgebra.μL (R := R) (W := W) (M := M) T f) =
        μL R W M T (ShiftAlgebra R W M T) A f
      rw [hlm (HAlgebra.μL_mem_grade f)]
      have h2 := (tmul_μR_eq_μL
        (ShiftAlgebra.single_mem_grade (R := R) (T := T) (0 : W) (1 : M))
        (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := A)) f).symm
      simpa [μL_apply] using h2
    map_μR' := fun f ↦ hlm (HAlgebra.μR_mem_grade f) }

private theorem leftUnitToHom_of_mem {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)} {A : Type*} [Ring A] [Algebra R A]
    [HAlgebra R W M T A] {α β : W} {a : A}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β) :
    leftUnitToHom R W M T A a =
      tmul (ShiftAlgebra.single_mem_grade (R := R) (T := T) α (1 : M)) ha := by
  change (leftUnitToHom R W M T A).toAlgHom a = _
  dsimp only [leftUnitToHom]
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, HAlgebra.decompose_of_mem ha, DirectSum.toModule_lof]
  rfl

private noncomputable def leftUnitInvHom (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M)) (A : Type*) [Ring A] [Algebra R A]
    [HAlgebra R W M T A] :
    HAlgebraHom R W M T (HTensor R W M T (ShiftAlgebra R W M T) A) A :=
  let lm : HTensor R W M T (ShiftAlgebra R W M T) A →ₗ[R] A :=
    liftLinear
      (fun α γ β ↦
        LinearMap.mk₂ R
          (fun (d : GradeR R W M T (ShiftAlgebra R W M T) α γ)
               (a : GradeL R W M T A γ β) ↦
            HAlgebra.μL (R := R) (W := W) (M := M) T (d.val.coeff γ) * a.val)
          (fun d₁ d₂ a ↦ by
            change HAlgebra.μL (R := R) (W := W) (M := M) T (d₁.val.coeff γ + d₂.val.coeff γ) *
              a.val = _
            rw [map_add, add_mul])
          (fun r d a ↦ by
            change HAlgebra.μL (R := R) (W := W) (M := M) T (r • d.val.coeff γ) * a.val = _
            rw [map_smul, smul_mul_assoc])
          (fun d a₁ a₂ ↦ mul_add _ _ _)
          (fun r d a ↦ mul_smul_comm r _ _))
      (fun α γ β f d a ↦ by
        change HAlgebra.μL (R := R) (W := W) (M := M) T
            ((ShiftAlgebra.single 0 f * d.val).coeff γ) * a.val =
          HAlgebra.μL (R := R) (W := W) (M := M) T (d.val.coeff γ) *
            (HAlgebra.μL (R := R) (W := W) (M := M) T f * a.val)
        rw [ShiftAlgebra.coeff_single_zero_mul, ← mul_assoc, ← map_mul, mul_comm])
  { toAlgHom :=
      { toFun := lm
        map_one' := by
          change lm (tmul (ShiftAlgebra.single_mem_grade 0 (1 : M)) HAlgebra.one_mem_grade) = 1
          simp only [lm, liftLinear_tmul, LinearMap.mk₂_apply, ShiftAlgebra.coeff_single_same,
            map_one, one_mul]
        map_mul' := fun x y ↦ by
          induction x using induction_on with
          | h0 => simp
          | hadd x₁ x₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
          | htmul α₁ γ₁ β₁ d₁ a hd₁ ha =>
            induction y using induction_on with
            | h0 => simp
            | hadd y₁ y₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
            | htmul α₂ γ₂ β₂ d₂ b hd₂ hb =>
              by_cases h1 : α₁ = γ₁
              · subst h1
                obtain ⟨f, rfl⟩ := (ShiftAlgebra.mem_grade_self_iff α₁ d₁).mp hd₁
                by_cases h2 : α₂ = γ₂
                · subst h2
                  obtain ⟨g, rfl⟩ := (ShiftAlgebra.mem_grade_self_iff α₂ d₂).mp hd₂
                  simp only [tmul_mul_tmul, lm, liftLinear_tmul, LinearMap.mk₂_apply,
                    ShiftAlgebra.single_mul_single, ShiftAlgebra.coeff_single_same, map_mul]
                  calc HAlgebra.μL (R := R) (W := W) (M := M) T f *
                          HAlgebra.μL (R := R) (W := W) (M := M) T (shift T (-α₁) g) * (a * b)
                      = HAlgebra.μL (R := R) (W := W) (M := M) T f *
                          (HAlgebra.μL (R := R) (W := W) (M := M) T (shift T (-α₁) g) * a) * b := by
                          simp [mul_assoc]
                    _ = HAlgebra.μL (R := R) (W := W) (M := M) T f *
                          (a * HAlgebra.μL (R := R) (W := W) (M := M) T g) * b := by
                          rw [HAlgebra.mul_μL_eq ha g]
                    _ = HAlgebra.μL (R := R) (W := W) (M := M) T f * a *
                          (HAlgebra.μL (R := R) (W := W) (M := M) T g * b) := by
                          simp [mul_assoc]
                · have h0 : d₂ = 0 := (ShiftAlgebra.mem_grade_of_ne_iff h2 d₂).mp hd₂
                  subst h0; simp [tmul_zero_left]
              · have h0 : d₁ = 0 := (ShiftAlgebra.mem_grade_of_ne_iff h1 d₁).mp hd₁
                subst h0; simp [tmul_zero_left]
        map_zero' := map_zero lm
        map_add' := map_add lm
        commutes' := fun r ↦ by
          change lm (r • 1) = algebraMap R A r
          rw [map_smul, Algebra.algebraMap_eq_smul_one]
          congr 1
          change lm (tmul (ShiftAlgebra.single_mem_grade 0 (1 : M)) HAlgebra.one_mem_grade) = 1
          simp only [lm, liftLinear_tmul, LinearMap.mk₂_apply, ShiftAlgebra.coeff_single_same,
            map_one, one_mul] }
    map_grade' := by
      intro α β x hx
      induction hx using induction_on_grade with
      | h0 =>
        change lm 0 ∈ HAlgebra.grade (R := R) (W := W) (M := M) T α β
        rw [map_zero]; exact zero_mem _
      | hadd x₁ x₂ _ _ h₁ h₂ =>
        change lm (x₁ + x₂) ∈ HAlgebra.grade (R := R) (W := W) (M := M) T α β
        rw [map_add]; exact add_mem h₁ h₂
      | htmul γ d a hd ha =>
        by_cases h : α = γ
        · subst h
          change lm (tmul hd ha) ∈ HAlgebra.grade (R := R) (W := W) (M := M) T α β
          simp only [lm, liftLinear_tmul, LinearMap.mk₂_apply]
          exact HAlgebra.μL_mul_mem ha _
        · have h0 : d = 0 := (ShiftAlgebra.mem_grade_of_ne_iff h d).mp hd
          subst h0
          change lm (tmul hd ha) ∈ HAlgebra.grade (R := R) (W := W) (M := M) T α β
          rw [tmul_zero_left, map_zero]; exact zero_mem _
    map_μL' := fun f ↦ by
      change lm (μL R W M T (ShiftAlgebra R W M T) A f) =
        HAlgebra.μL (R := R) (W := W) (M := M) T f
      simp only [μL_apply, lm, liftLinear_tmul, LinearMap.mk₂_apply, ShiftAlgebra.μL_apply,
        ShiftAlgebra.coeff_single_same, mul_one]
    map_μR' := fun f ↦ by
      change lm (μR R W M T (ShiftAlgebra R W M T) A f) =
        HAlgebra.μR (R := R) (W := W) (M := M) T f
      simp only [μR_apply, lm, liftLinear_tmul, LinearMap.mk₂_apply, ShiftAlgebra.one_eq_single,
        ShiftAlgebra.coeff_single_same, map_one, one_mul] }

private theorem leftUnitInvHom_tmul {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)} {A : Type*} [Ring A] [Algebra R A]
    [HAlgebra R W M T A] {α γ β : W} {d : ShiftAlgebra R W M T} {a : A}
    (hd : d ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    leftUnitInvHom R W M T A (tmul hd ha) =
      HAlgebra.μL (R := R) (W := W) (M := M) T (d.coeff γ) * a := by
  change (leftUnitInvHom R W M T A).toAlgHom (tmul hd ha) = _
  dsimp only [leftUnitInvHom]
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, liftLinear_tmul,
    LinearMap.mk₂_apply]

/-- Canonical left unit isomorphism `A ≃_H 𝒟 ⊗̃ A` of `H`-algebras. -/
noncomputable def leftUnitEquiv (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M)) (A : Type*) [Ring A] [Algebra R A]
    [HAlgebra R W M T A] :
    HAlgebraEquiv R W M T A (HTensor R W M T (ShiftAlgebra R W M T) A) :=
  HAlgebraEquiv.ofHAlgebraHom (leftUnitToHom R W M T A) (leftUnitInvHom R W M T A)
    (HAlgebraHom.ext_grade fun α β a ha ↦ by
      rw [HAlgebraHom.comp_apply, HAlgebraHom.id_apply, leftUnitToHom_of_mem ha,
        leftUnitInvHom_tmul, ShiftAlgebra.coeff_single_same, map_one, one_mul])
    (by
      apply HAlgebraHom.ext; intro x
      induction x using induction_on with
      | h0 => simp
      | hadd x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | htmul α γ β d a hd ha =>
        by_cases h : α = γ
        · subst h
          obtain ⟨f, rfl⟩ := (ShiftAlgebra.mem_grade_self_iff α d).mp hd
          rw [HAlgebraHom.comp_apply, HAlgebraHom.id_apply, leftUnitInvHom_tmul hd ha,
            ShiftAlgebra.coeff_single_same, leftUnitToHom_of_mem (HAlgebra.μL_mul_mem ha f),
            ← tmul_μR_eq_μL (ShiftAlgebra.single_mem_grade α 1) ha f]
          have hμ : HAlgebra.μR (R := R) (W := W) (M := M) T f *
              ShiftAlgebra.single (R := R) (T := T) α (1 : M) =
              ShiftAlgebra.single α f := by
            change ShiftAlgebra.single 0 f * ShiftAlgebra.single α 1 = _
            simp
          simp_rw [hμ]
        · have h0 : d = 0 := (ShiftAlgebra.mem_grade_of_ne_iff h d).mp hd
          subst h0; simp [tmul_zero_left])

section UnitLemmas

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]

theorem rightUnitEquiv_of_mem {α β : W} {a : A}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β) :
    rightUnitEquiv R W M T A a =
      tmul ha (ShiftAlgebra.single_mem_grade (R := R) (T := T) β (1 : M)) :=
  rightUnitToHom_of_mem ha

@[simp, grind =]
theorem rightUnitEquiv_symm_tmul {α β : W} {a : A} (f : M)
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β) :
    (rightUnitEquiv R W M T A).symm
      (tmul ha (ShiftAlgebra.single_mem_grade (R := R) (T := T) β f)) =
      HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f * a := by
  change rightUnitInvHom R W M T A (tmul ha (ShiftAlgebra.single_mem_grade β f)) = _
  rw [rightUnitInvHom_tmul, ShiftAlgebra.coeff_single_same]

theorem leftUnitEquiv_of_mem {α β : W} {a : A}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β) :
    leftUnitEquiv R W M T A a =
      tmul (ShiftAlgebra.single_mem_grade (R := R) (T := T) α (1 : M)) ha :=
  leftUnitToHom_of_mem ha

@[simp, grind =]
theorem leftUnitEquiv_symm_tmul {α β : W} (f : M) {a : A}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α β) :
    (leftUnitEquiv R W M T A).symm
      (tmul (ShiftAlgebra.single_mem_grade (R := R) (T := T) α f) ha) =
      HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f * a := by
  change leftUnitInvHom R W M T A (tmul (ShiftAlgebra.single_mem_grade α f) ha) = _
  rw [leftUnitInvHom_tmul, ShiftAlgebra.coeff_single_same]

end UnitLemmas

end HTensor

/-! ### $\mathcal{H}$-Hopf Algebroids -/

/-- An Etingof–Varchenko `H`-Hopf algebroid over `(R, W, M, T)`: an `H`-algebra `A` equipped with
`H`-algebra morphisms `counit : A →_H 𝒟` and `comul : A →_H A ⊗̃ A` satisfying coassociativity
and left/right counitality, together with an antipode `S : A →ₐ[R] Aᵐᵒᵖ` swapping the left
and right moment maps. -/
class HHopfAlgebroid (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [Field M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A] where
  /-- The counit `ε : A →_H 𝒟`. -/
  counit : HAlgebraHom R W M T A (ShiftAlgebra R W M T)
  /-- The comultiplication `Δ : A →_H A ⊗̃ A`. -/
  comul : HAlgebraHom R W M T A (HTensor R W M T A A)
  /-- Coassociativity `assoc ∘ (Δ ⊗̃ id) ∘ Δ = (id ⊗̃ Δ) ∘ Δ`. -/
  coassoc :
    (HTensor.assoc R W M T A A A).toHAlgebraHom.comp
      ((HTensor.map comul (HAlgebraHom.id R W M T A)).comp comul) =
    (HTensor.map (HAlgebraHom.id R W M T A) comul).comp comul
  /-- Left counitality `(ε ⊗̃ id) ∘ Δ = leftUnit`. -/
  counit_left :
    (HTensor.map counit (HAlgebraHom.id R W M T A)).comp comul =
    (HTensor.leftUnitEquiv R W M T A).toHAlgebraHom
  /-- Right counitality `(id ⊗̃ ε) ∘ Δ = rightUnit`. -/
  counit_right :
    (HTensor.map (HAlgebraHom.id R W M T A) counit).comp comul =
    (HTensor.rightUnitEquiv R W M T A).toHAlgebraHom
  /-- The antipode `S : A →ₐ[R] Aᵐᵒᵖ`. -/
  antipode : A →ₐ[R] Aᵐᵒᵖ
  /-- The antipode sends `μ_l(f)` to `μ_r(f)`. -/
  antipode_μL : ∀ f : M,
    MulOpposite.unop (antipode (HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f)) =
      HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f
  /-- The antipode sends `μ_r(f)` to `μ_l(f)`. -/
  antipode_μR : ∀ f : M,
    MulOpposite.unop (antipode (HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f)) =
      HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f

namespace ShiftAlgebra

/-- The shift-operator `H`-algebra `𝒟` is canonically an `H`-Hopf algebroid with
`ε = id`, `Δ = leftUnitEquiv = rightUnitEquiv`, and `S(f · T_{-α}) = (T_α f) · T_α`. -/
noncomputable instance instHHopfAlgebroid {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M]
    {T : Multiplicative W →* (M ≃ₐ[R] M)} :
    HHopfAlgebroid R W M T (ShiftAlgebra R W M T) where
  counit := HAlgebraHom.id R W M T (ShiftAlgebra R W M T)
  comul := (HTensor.leftUnitEquiv R W M T (ShiftAlgebra R W M T)).toHAlgebraHom
  coassoc := by
    apply HAlgebraHom.ext_grade
    intro α β a ha
    by_cases h : α = β
    · subst h
      obtain ⟨f, rfl⟩ := (mem_grade_self_iff α a).mp ha
      have h1 : single (R := R) (T := T) α (1 : M) ∈
          HAlgebra.grade (R := R) (W := W) (M := M) T α α :=
        single_mem_grade α (1 : M)
      simp only [HAlgebraHom.comp_apply, HAlgebraEquiv.toHAlgebraHom_apply,
        HTensor.leftUnitEquiv_of_mem ha, HTensor.map_tmul, HAlgebraHom.id_apply,
        HTensor.leftUnitEquiv_of_mem h1, HTensor.assoc_tmul]
    · have h0 : a = 0 := (mem_grade_of_ne_iff h a).mp ha
      subst h0; simp
  counit_left := by
    rw [HTensor.map_id, HAlgebraHom.id_comp]
  counit_right := by
    rw [HTensor.map_id, HAlgebraHom.id_comp]
    apply HAlgebraHom.ext_grade
    intro α β a ha
    by_cases h : α = β
    · subst h
      obtain ⟨f, rfl⟩ := (mem_grade_self_iff α a).mp ha
      have h1 : single (R := R) (T := T) α (1 : M) ∈
          HAlgebra.grade (R := R) (W := W) (M := M) T α α :=
        single_mem_grade α (1 : M)
      simp only [HAlgebraEquiv.toHAlgebraHom_apply, HTensor.leftUnitEquiv_of_mem ha,
        HTensor.rightUnitEquiv_of_mem ha]
      have hbal := HTensor.tmul_μR_eq_μL h1 h1 f
      simpa using hbal.symm
    · have h0 : a = 0 := (mem_grade_of_ne_iff h a).mp ha
      subst h0; simp
  antipode := antipode R W M T
  antipode_μL f := by simp
  antipode_μR f := by simp

end ShiftAlgebra

end HopfAlgebroid
