/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SemidirectProduct.MonoidSchreier

/-!
# Classification of Schreier Split Extensions via Semidirect Products

This module establishes the Martins-Ferreira--Montoli--Sobral bijection between isomorphism
classes of Schreier split extensions in `MonCat` and monoid actions by endomorphisms, together
with twisted multiplicativity of the Schreier retraction `q` and positive/negative non-group
witnesses. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `MonCat.SchreierSplitExt.action`: the monoid action `Y →* Monoid.End X` induced by a
  `SchreierSplitExt X Y`.
* `MonCat.semidirectSchreierSplitExt`: the canonical `SchreierSplitExt X Y` associated to an
  action `φ : Y →* Monoid.End X` on middle object `of (X ⋊ₘ[φ] Y)`.
* `MonCat.SchreierSplitExt.fromSemidirectHom`, `MonCat.SchreierSplitExt.toSemidirectHom`,
  `MonCat.SchreierSplitExt.semidirectMulEquiv`, `MonCat.SchreierSplitExt.isoSemidirect`:
  canonical monoid homomorphisms, multiplicative equivalence, and extension isomorphism between
  `semidirectSchreierSplitExt X Y E.action` and `E`.
* `MonCat.SchreierSplitExt.isoSetoid`: setoid of isomorphism classes on `SchreierSplitExt X Y`.
* `MonCat.schreierSplitExtIsoEquivAction`: bijection between isomorphism classes of
  `SchreierSplitExt X Y` and `Y →* Monoid.End X`.
* `MonCat.natSemidirectSchreierSplitExt`: explicit Schreier split extension built from `(ℕ, *, 1)`
  acting on `Multiplicative ℕ` via `Monoid.natPowEndHom`.

## Main results

* `MonCat.SchreierSplitExt.s_mul_k_eq_action`: commutation identity
  `E.s y * E.k x = E.k (E.action y x) * E.s y`.
* `MonCat.q_semidirectSchreierSplitExt`, `MonCat.action_semidirectSchreierSplitExt`,
  `MonCat.action_eq_of_iso`: retraction, action recovery, and isomorphism invariance.
* `MonCat.SchreierSplitExt.q_one`, `MonCat.SchreierSplitExt.q_mul`: unitality and twisted
  multiplicativity law for the Schreier retraction `q`.
* `MonCat.exists_nontrivial_nonGroup_schreierSplitExt`: non-group positive witness on
  `(Multiplicative ℕ, ℕ)`.
* `MonCat.exists_splitShortExact_cokernel_not_isSchreierPoint`: split short exact sequence in
  `MonCat` whose projection is a categorical cokernel yet fails to be a Schreier point.

## References

* N. Martins-Ferreira, A. Montoli, and M. Sobral, *Semidirect products and crossed modules in
  monoids with operations*, J. Pure Appl. Algebra **217** (2013), no. 2, 334--347.
* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics **5**, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2, MR1712872.
* J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series **12**, Oxford University Press, 1995, ISBN 0-19-851194-9.

## Tags

Schreier split extension, semidirect product, monoid action, classification, MonCat
-/

public section

namespace MonCat
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Monoid
universe u

section Classification
variable {X Y : MonCat.{u}}

namespace SchreierSplitExt

/-- The monoid action `Y →* Monoid.End X` associated to a `SchreierSplitExt X Y`, given by
`y ↦ (x ↦ E.q (E.s y * E.k x))`. -/
@[expose]
noncomputable def action (E : SchreierSplitExt X Y) : Y →* Monoid.End X :=
  Monoid.isMonoidActionEquivMonoidEndHom ⟨fun y x ↦ E.q (E.s y * E.k x), by
    refine ⟨fun x ↦ ?_, fun y₁ y₂ x ↦ ?_, fun y ↦ ?_, fun y x₁ x₂ ↦ ?_⟩
    · dsimp only
      rw [map_one, one_mul, E.q_k]
    · dsimp only
      refine (E.eq_q_of_eq ?_).symm
      have hp : E.p (E.s (y₁ * y₂) * E.k x) = y₁ * y₂ := by
        rw [map_mul, E.p_s, E.p_k, mul_one]
      calc
        E.s (y₁ * y₂) * E.k x
            = E.s y₁ * (E.s y₂ * E.k x) := by rw [map_mul E.s.hom, mul_assoc]
        _ = E.s y₁ * (E.k (E.q (E.s y₂ * E.k x)) * E.s y₂) := by
          conv_lhs => rw [E.s_mul_k y₂ x]
        _ = (E.s y₁ * E.k (E.q (E.s y₂ * E.k x))) * E.s y₂ := by rw [← mul_assoc]
        _ = (E.k (E.q (E.s y₁ * E.k (E.q (E.s y₂ * E.k x)))) * E.s y₁) * E.s y₂ := by
          conv_lhs => rw [E.s_mul_k y₁ _]
        _ = E.k (E.q (E.s y₁ * E.k (E.q (E.s y₂ * E.k x)))) *
              E.s (E.p (E.s (y₁ * y₂) * E.k x)) := by
          rw [hp, mul_assoc, ← map_mul E.s.hom]
    · dsimp only
      rw [map_one, mul_one, E.q_s]
    · dsimp only
      refine (E.eq_q_of_eq ?_).symm
      have hp : E.p (E.s y * E.k (x₁ * x₂)) = y := by
        rw [map_mul, E.p_s, E.p_k, mul_one]
      calc
        E.s y * E.k (x₁ * x₂)
            = (E.s y * E.k x₁) * E.k x₂ := by rw [map_mul E.k.hom, ← mul_assoc]
        _ = (E.k (E.q (E.s y * E.k x₁)) * E.s y) * E.k x₂ := by
          conv_lhs => rw [E.s_mul_k y x₁]
        _ = E.k (E.q (E.s y * E.k x₁)) * (E.s y * E.k x₂) := by rw [mul_assoc]
        _ = E.k (E.q (E.s y * E.k x₁)) * (E.k (E.q (E.s y * E.k x₂)) * E.s y) := by
          conv_lhs => rw [E.s_mul_k y x₂]
        _ = E.k (E.q (E.s y * E.k x₁) * E.q (E.s y * E.k x₂)) *
              E.s (E.p (E.s y * E.k (x₁ * x₂))) := by
          rw [hp, ← mul_assoc, ← map_mul E.k.hom]⟩

/-- Evaluation of `E.action y` on `x : X` is `E.q (E.s y * E.k x)`. -/
@[simp] lemma action_apply (E : SchreierSplitExt X Y) (y : Y) (x : X) :
    E.action y x = E.q (E.s y * E.k x) := rfl

/-- Commutation relation expressed via `E.action`: `E.s y * E.k x = E.k (E.action y x) * E.s y`. -/
lemma s_mul_k_eq_action (E : SchreierSplitExt X Y) (y : Y) (x : X) :
    E.s y * E.k x = E.k (E.action y x) * E.s y := E.s_mul_k y x

end SchreierSplitExt

/-- The canonical `SchreierSplitExt X Y` associated to an action `φ : Y →* Monoid.End X`, with
middle monoid `of (X ⋊ₘ[φ] Y)`. -/
@[expose]
noncomputable def semidirectSchreierSplitExt (X Y : MonCat.{u}) (φ : Y →* Monoid.End X) :
    SchreierSplitExt X Y where
  Z := of (X ⋊ₘ[φ] Y)
  k := ofHom Monoid.SemidirectProduct.inl
  p := ofHom Monoid.SemidirectProduct.rightHom
  s := ofHom Monoid.SemidirectProduct.inr
  w := by
    ext x
    simp only [coe_comp, Function.comp_apply, hom_ofHom,
      Monoid.SemidirectProduct.rightHom_inl, zero_apply]
  sec := by
    ext y
    simp only [coe_comp, Function.comp_apply, hom_ofHom,
      Monoid.SemidirectProduct.rightHom_inr, coe_id, id_eq]
  isKernel :=
    have right_eq_one :
        ∀ {W : MonCat.{u}} (g : W ⟶ of (X ⋊ₘ[φ] Y)),
          g ≫ ofHom Monoid.SemidirectProduct.rightHom = 0 → ∀ w : W, (g w).right = 1 :=
      fun g hg w ↦ by
        simpa only [coe_comp, Function.comp_apply, hom_ofHom,
          Monoid.SemidirectProduct.rightHom_apply, zero_apply] using
          ConcreteCategory.congr_hom hg w
    KernelFork.IsLimit.ofι _ _
      (fun {W} g hg ↦ ofHom
        { toFun := fun w ↦ (g w).left
          map_one' := by simp only [map_one, Monoid.SemidirectProduct.one_left]
          map_mul' := fun w₁ w₂ ↦ by
            simp only [map_mul, Monoid.SemidirectProduct.mul_left, right_eq_one g hg w₁,
              map_one, Monoid.End.coe_one, id_eq] })
      (fun {W} g hg ↦ by
        ext w
        · rfl
        · change (Monoid.SemidirectProduct.inl (g w).left : X ⋊ₘ[φ] Y).right = (g w).right
          rw [Monoid.SemidirectProduct.right_inl, right_eq_one g hg w])
      (fun {W} _ _ _ hm ↦ by
        ext w
        exact congrArg Monoid.SemidirectProduct.left (ConcreteCategory.congr_hom hm w))
  existsUnique_q := by
    refine ⟨Monoid.SemidirectProduct.left,
      fun z ↦ (Monoid.SemidirectProduct.inl_left_mul_inr_right z).symm, fun q' hq' ↦ ?_⟩
    ext z
    have hz := congrArg Monoid.SemidirectProduct.left (hq' z)
    change z.left = (Monoid.SemidirectProduct.inl (q' z) * Monoid.SemidirectProduct.inr
      (Monoid.SemidirectProduct.rightHom z : Y) : X ⋊ₘ[φ] Y).left at hz
    simpa only [Monoid.SemidirectProduct.mul_left, Monoid.SemidirectProduct.left_inl,
      Monoid.SemidirectProduct.right_inl, map_one, Monoid.End.coe_one, id_eq,
      Monoid.SemidirectProduct.left_inr, mul_one] using hz.symm

/-- The unique Schreier retraction of `semidirectSchreierSplitExt X Y φ` is
`Monoid.SemidirectProduct.left`. -/
@[simp] lemma q_semidirectSchreierSplitExt (X Y : MonCat.{u}) (φ : Y →* Monoid.End X) :
    (semidirectSchreierSplitExt X Y φ).q = Monoid.SemidirectProduct.left := by
  ext z
  exact ((semidirectSchreierSplitExt X Y φ).eq_q_of_eq
    (Monoid.SemidirectProduct.inl_left_mul_inr_right z).symm).symm

namespace SchreierSplitExt

/-- The canonical monoid homomorphism `(X ⋊ₘ[E.action] Y) →* E.Z` sending `⟨x, y⟩` to
`E.k x * E.s y`. -/
@[expose]
noncomputable def fromSemidirectHom (E : SchreierSplitExt X Y) : (X ⋊ₘ[E.action] Y) →* E.Z :=
  Monoid.SemidirectProduct.lift E.k.hom E.s.hom fun y x ↦ E.s_mul_k_eq_action y x

/-- Evaluation of `E.fromSemidirectHom` at `z : X ⋊ₘ[E.action] Y`. -/
@[simp] lemma fromSemidirectHom_apply (E : SchreierSplitExt X Y) (z : X ⋊ₘ[E.action] Y) :
    E.fromSemidirectHom z = E.k z.left * E.s z.right := rfl

/-- The canonical monoid homomorphism `E.Z →* (X ⋊ₘ[E.action] Y)` sending `z` to
`⟨E.q z, E.p z⟩`. -/
@[expose]
noncomputable def toSemidirectHom (E : SchreierSplitExt X Y) : E.Z →* (X ⋊ₘ[E.action] Y) where
  toFun z := ⟨E.q z, E.p z⟩
  map_one' := by
    ext
    · rw [← map_one E.k.hom, E.q_k]; rfl
    · exact map_one E.p.hom
  map_mul' z₁ z₂ := by
    ext
    · refine (E.eq_q_of_eq ?_).symm
      calc z₁ * z₂
        _ = (E.k (E.q z₁) * E.s (E.p z₁)) * (E.k (E.q z₂) * E.s (E.p z₂)) := by
          rw [← E.q_spec z₁, ← E.q_spec z₂]
        _ = E.k (E.q z₁) * ((E.k (E.action (E.p z₁) (E.q z₂)) * E.s (E.p z₁)) * E.s (E.p z₂)) := by
          rw [mul_assoc, ← mul_assoc (E.s _), E.s_mul_k_eq_action]
        _ = E.k (E.q z₁ * E.action (E.p z₁) (E.q z₂)) * E.s (E.p (z₁ * z₂)) := by
          simp only [mul_assoc, map_mul]
    · exact map_mul E.p.hom z₁ z₂

/-- Evaluation of `E.toSemidirectHom` at `z : E.Z`. -/
@[simp] lemma toSemidirectHom_apply (E : SchreierSplitExt X Y) (z : E.Z) :
    E.toSemidirectHom z = ⟨E.q z, E.p z⟩ := rfl

/-- The Schreier retraction preserves the identity element: `E.q 1 = 1`. -/
@[simp] lemma q_one (E : SchreierSplitExt X Y) : E.q 1 = 1 :=
  congrArg Monoid.SemidirectProduct.left (map_one E.toSemidirectHom)

/-- Twisted multiplicativity of the Schreier retraction:
`E.q (z₁ * z₂) = E.q z₁ * E.action (E.p z₁) (E.q z₂)`. -/
lemma q_mul (E : SchreierSplitExt X Y) (z₁ z₂ : E.Z) :
    E.q (z₁ * z₂) = E.q z₁ * E.action (E.p z₁) (E.q z₂) :=
  congrArg Monoid.SemidirectProduct.left (map_mul E.toSemidirectHom z₁ z₂)

/-- The canonical multiplicative isomorphism `(X ⋊ₘ[E.action] Y) ≃* E.Z` for any
`E : SchreierSplitExt X Y`. -/
@[expose]
noncomputable def semidirectMulEquiv (E : SchreierSplitExt X Y) : (X ⋊ₘ[E.action] Y) ≃* E.Z where
  toFun := E.fromSemidirectHom
  invFun := E.toSemidirectHom
  left_inv z := by
    rw [toSemidirectHom_apply, fromSemidirectHom_apply]
    ext
    · exact E.q_k_mul_s z.left z.right
    · simp only [map_mul, p_k, p_s, one_mul]
  right_inv z := by simp only [fromSemidirectHom_apply, toSemidirectHom_apply, ← E.q_spec z]
  map_mul' := E.fromSemidirectHom.map_mul

/-- Forward evaluation of `E.semidirectMulEquiv` at `z : X ⋊ₘ[E.action] Y`. -/
@[simp] lemma semidirectMulEquiv_apply (E : SchreierSplitExt X Y) (z : X ⋊ₘ[E.action] Y) :
    E.semidirectMulEquiv z = E.k z.left * E.s z.right := rfl

/-- Inverse evaluation of `E.semidirectMulEquiv` at `z : E.Z`. -/
@[simp] lemma semidirectMulEquiv_symm_apply (E : SchreierSplitExt X Y) (z : E.Z) :
    E.semidirectMulEquiv.symm z = ⟨E.q z, E.p z⟩ := rfl

/-- Canonical isomorphism `semidirectSchreierSplitExt X Y E.action ≅ E` in
`SchreierSplitExt X Y`. -/
@[expose]
noncomputable def isoSemidirect (E : SchreierSplitExt X Y) :
    semidirectSchreierSplitExt X Y E.action ≅ E where
  hom :=
    { hom := ofHom E.fromSemidirectHom
      k_comp := by
        ext x
        change E.k x * E.s 1 = E.k x
        simp only [map_one, mul_one]
      comp_p := by
        ext z
        change E.p (E.k z.left * E.s z.right) = z.right
        simp only [map_mul, p_k, p_s, one_mul]
      s_comp := by
        ext y
        change E.k 1 * E.s y = E.s y
        simp only [map_one, one_mul] }
  inv :=
    { hom := ofHom E.toSemidirectHom
      k_comp := by
        ext x
        change (⟨E.q (E.k x), E.p (E.k x)⟩ : X ⋊ₘ[E.action] Y) = ⟨x, 1⟩
        simp only [q_k, p_k]
      comp_p := by ext z; rfl
      s_comp := by
        ext y
        change (⟨E.q (E.s y), E.p (E.s y)⟩ : X ⋊ₘ[E.action] Y) = ⟨1, y⟩
        simp only [q_s, p_s] }
  hom_inv_id := hom_ext (by ext z; exact E.semidirectMulEquiv.left_inv z)
  inv_hom_id := hom_ext (by ext z; exact E.semidirectMulEquiv.right_inv z)

/-- Setoid of isomorphism classes on `SchreierSplitExt X Y`. -/
@[expose]
def isoSetoid (X Y : MonCat.{u}) : Setoid (SchreierSplitExt X Y) where
  r E₁ E₂ := Nonempty (E₁ ≅ E₂)
  iseqv := ⟨fun E ↦ ⟨Iso.refl E⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩

end SchreierSplitExt

/-- The action induced by `semidirectSchreierSplitExt X Y φ` equals `φ`. -/
@[simp] lemma action_semidirectSchreierSplitExt (X Y : MonCat.{u}) (φ : Y →* Monoid.End X) :
    (semidirectSchreierSplitExt X Y φ).action = φ := by
  ext y x
  rw [SchreierSplitExt.action_apply, q_semidirectSchreierSplitExt]
  exact congrArg Monoid.SemidirectProduct.left (Monoid.SemidirectProduct.inr_mul_inl_eq_mk y x)

/-- Isomorphic Schreier split extensions induce equal actions `Y →* Monoid.End X`. -/
lemma action_eq_of_iso {E₁ E₂ : SchreierSplitExt X Y} (e : E₁ ≅ E₂) : E₁.action = E₂.action := by
  ext y x
  have h1 := congrArg e.hom.hom (E₁.s_mul_k_eq_action y x)
  rw [map_mul, map_mul, e.hom.s_comp_apply, e.hom.k_comp_apply, e.hom.k_comp_apply] at h1
  have hcomm : E₂.s y * E₂.k x = E₂.k (E₁.action y x) * E₂.s (E₂.p (E₂.s y * E₂.k x)) := by
    rwa [map_mul, E₂.p_s, E₂.p_k, mul_one]
  exact E₂.eq_q_of_eq hcomm

/-- The Martins-Ferreira--Montoli--Sobral bijection between isomorphism classes of Schreier
split extensions `SchreierSplitExt X Y` and monoid actions `Y →* Monoid.End X`. -/
@[expose]
noncomputable def schreierSplitExtIsoEquivAction (X Y : MonCat.{u}) :
    Quotient (SchreierSplitExt.isoSetoid X Y) ≃ (Y →* Monoid.End X) where
  toFun := Quotient.lift (fun E : SchreierSplitExt X Y ↦ E.action) fun _ _ ⟨e⟩ ↦ action_eq_of_iso e
  invFun φ := Quotient.mk _ (semidirectSchreierSplitExt X Y φ)
  left_inv := Quotient.ind fun E ↦ by
    change Quotient.mk _ (semidirectSchreierSplitExt X Y E.action) = Quotient.mk _ E
    exact Quotient.sound ⟨E.isoSemidirect⟩
  right_inv φ := action_semidirectSchreierSplitExt X Y φ

/-- Evaluation of `schreierSplitExtIsoEquivAction X Y` at an isomorphism class `⟦E⟧`. -/
@[simp] lemma schreierSplitExtIsoEquivAction_mk (E : SchreierSplitExt X Y) :
    schreierSplitExtIsoEquivAction X Y (Quotient.mk _ E) = E.action := rfl

/-- Evaluation of `(schreierSplitExtIsoEquivAction X Y).symm` at an action `φ`. -/
@[simp] lemma schreierSplitExtIsoEquivAction_symm_apply (X Y : MonCat.{u})
    (φ : Y →* Monoid.End X) : (schreierSplitExtIsoEquivAction X Y).symm φ =
      Quotient.mk _ (semidirectSchreierSplitExt X Y φ) := rfl

end Classification

/-! ### Concrete Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Positive non-group Schreier split extension built from `(ℕ, *, 1)` acting on
`Multiplicative ℕ` via `Monoid.natPowEndHom`. -/
@[expose]
noncomputable def natSemidirectSchreierSplitExt : SchreierSplitExt (of (Multiplicative ℕ)) (of ℕ) :=
  semidirectSchreierSplitExt (of (Multiplicative ℕ)) (of ℕ) Monoid.natPowEndHom

/-- Positive non-group witness: there exist nontrivial monoids `X` and `Y`, neither of which is a
group (both have non-unit elements), admitting a Schreier split extension with nontrivial
action. -/
theorem exists_nontrivial_nonGroup_schreierSplitExt :
    ∃ (X Y : MonCat.{0}) (E : SchreierSplitExt X Y),
      Nontrivial X ∧ Nontrivial Y ∧
      (¬ ∀ x : X, IsUnit x) ∧ (¬ ∀ y : Y, IsUnit y) ∧ E.action ≠ 1 := by
  refine ⟨of (Multiplicative ℕ), of ℕ, natSemidirectSchreierSplitExt, ?_, inferInstance, ?_, ?_, ?_⟩
  · exact ⟨⟨1, Multiplicative.ofAdd (1 : ℕ), fun h ↦ absurd
      (congrArg (Multiplicative.toAdd : Multiplicative ℕ → ℕ) h) (by decide)⟩⟩
  · intro hunit
    rcases hunit (Multiplicative.ofAdd (1 : ℕ)) with ⟨u, hu⟩
    have hinv : (u : Multiplicative ℕ) * (u⁻¹ : (Multiplicative ℕ)ˣ).1 = 1 := u.mul_inv
    rw [hu] at hinv
    have h1 : 1 + Multiplicative.toAdd (u⁻¹ : (Multiplicative ℕ)ˣ).1 = 0 :=
      congrArg (Multiplicative.toAdd : Multiplicative ℕ → ℕ) hinv
    omega
  · intro hunit
    have h2 : (2 : ℕ) = 1 := Nat.isUnit_iff.mp (hunit (2 : ℕ))
    exact absurd h2 (by decide)
  · intro h1
    have happ := DFunLike.congr_fun
      (DFunLike.congr_fun h1 (2 : ℕ)) (Multiplicative.ofAdd (1 : ℕ))
    rw [natSemidirectSchreierSplitExt, action_semidirectSchreierSplitExt] at happ
    exact absurd (congrArg (Multiplicative.toAdd : Multiplicative ℕ → ℕ) happ) (by decide)

private inductive MaxChain3 | zero | one | two deriving DecidableEq

private instance instMonoidMaxChain3 : Monoid MaxChain3 where
  mul x y := match x, y with
    | .two, _ => .two
    | _, .two => .two
    | .one, _ => .one
    | _, .one => .one
    | .zero, .zero => .zero
  one := .zero
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl

private inductive MaxPair01 | zero | one deriving DecidableEq

private instance instMonoidMaxPair01 : Monoid MaxPair01 where
  mul x y := match x, y with
    | .one, _ => .one
    | _, .one => .one
    | .zero, .zero => .zero
  one := .zero
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl

private inductive MaxPair02 | zero | two deriving DecidableEq

private instance instMonoidMaxPair02 : Monoid MaxPair02 where
  mul x y := match x, y with
    | .two, _ => .two
    | _, .two => .two
    | .zero, .zero => .zero
  one := .zero
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl

/-- Negative sharpness witness: on the finite idempotent monoids `Z = ({0, 1, 2}, max, 0)`,
`Y = ({0, 2}, max, 0)`, and `X = ({0, 1}, max, 0)`, the natural inclusion and collapse maps form a
split short exact sequence in `MonCat` in which `p` is also the categorical cokernel of `k`, yet
`(p, s)` is not a Schreier point (the factorization map `q : Z → X` is not unique). -/
theorem exists_splitShortExact_cokernel_not_isSchreierPoint :
    ∃ (S : CategoryTheory.SplitShortExact MonCat.{0}),
      Nontrivial S.K ∧ Nontrivial S.B ∧
      (∀ x : S.K, x * x = x) ∧ (∀ z : S.A, z * z = z) ∧ (∀ y : S.B, y * y = y) ∧
      Nonempty (IsColimit (CokernelCofork.ofπ S.f S.w)) ∧ ¬ IsSchreierPoint S.f S.s := by
  -- Step 1: Define the kernel inclusion `k`, projection `p`, and splitting `s`.
  let k : of MaxPair01 ⟶ of MaxChain3 := ofHom
    { toFun := fun x ↦ match x with | .zero => .zero | .one => .one
      map_one' := rfl
      map_mul' := fun x₁ x₂ ↦ by cases x₁ <;> cases x₂ <;> rfl }
  let p : of MaxChain3 ⟶ of MaxPair02 := ofHom
    { toFun := fun z ↦ match z with | .zero => .zero | .one => .zero | .two => .two
      map_one' := rfl
      map_mul' := fun z₁ z₂ ↦ by cases z₁ <;> cases z₂ <;> rfl }
  let s : of MaxPair02 ⟶ of MaxChain3 := ofHom
    { toFun := fun y ↦ match y with | .zero => .zero | .two => .two
      map_one' := rfl
      map_mul' := fun y₁ y₂ ↦ by cases y₁ <;> cases y₂ <;> rfl }
  -- Step 2: Verify split short exactness and that `p` is a categorical cokernel of `k`.
  have hw : k ≫ p = 0 := by
    ext x
    cases x <;> simp only [hom_comp, MonoidHom.comp_apply, zero_hom, MonoidHom.one_apply] <;> rfl
  have hsec : s ≫ p = 𝟙 (of MaxPair02) := by ext y; cases y <;> rfl
  have hker : IsLimit (KernelFork.ofι k hw) :=
    ((isKernel_iff k p hw).mpr ⟨fun x₁ x₂ hx ↦ by cases x₁ <;> cases x₂ <;> simp_all [k],
      fun z ↦ by
        cases z
        · exact ⟨fun _ ↦ ⟨.zero, rfl⟩, fun _ ↦ rfl⟩
        · exact ⟨fun _ ↦ ⟨.one, rfl⟩, fun _ ↦ rfl⟩
        · exact ⟨(fun h ↦ nomatch h), fun ⟨x, hx⟩ ↦ by cases x <;> exact nomatch hx⟩⟩).some
  let S : SplitShortExact MonCat.{0} :=
    { K := of MaxPair01, A := of MaxChain3, B := of MaxPair02
      k := k, f := p, s := s, w := hw, isKernel := hker, sec := hsec }
  have hcoker : IsColimit (CokernelCofork.ofπ S.f S.w) :=
    CokernelCofork.IsColimit.ofπ S.f S.w (fun {W} g _ ↦ S.s ≫ g)
      (fun {W} g hg ↦ by
        ext z
        cases z
        · rfl
        · have hg1 : (S.k ≫ g) .one = 1 := by
            simpa only [zero_apply] using ConcreteCategory.congr_hom hg .one
          have hg0 : g .zero = 1 := map_one g.hom
          change g .zero = g .one
          rw [hg0, ← hg1]; rfl
        · rfl)
      (fun {W} _ _ m hm ↦ by rw [← hm, ← assoc, S.sec, id_comp])
  -- Step 3: Exhibit two distinct Schreier factorizations `q₁ ≠ q₂` at `z = .two`.
  refine ⟨S, ⟨⟨.zero, .one, fun h ↦ nomatch h⟩⟩, ⟨⟨.zero, .two, fun h ↦ nomatch h⟩⟩,
    fun x ↦ by cases x <;> rfl, fun z ↦ by cases z <;> rfl, fun y ↦ by cases y <;> rfl,
    ⟨hcoker⟩, fun hsch ↦ ?_⟩
  rcases hsch.2 S.k S.w S.isKernel with ⟨q, _, hq_uniq⟩
  let q₁ : MaxChain3 → MaxPair01 := fun z ↦
    match z with | .zero => .zero | .one => .one | .two => .zero
  let q₂ : MaxChain3 → MaxPair01 := fun z ↦
    match z with | .zero => .zero | .one => .one | .two => .one
  exact MaxPair01.noConfusion (congr_fun ((hq_uniq q₁ fun z ↦ by cases z <;> rfl).trans
    (hq_uniq q₂ fun z ↦ by cases z <;> rfl).symm) .two)

end Witnesses
end MonCat
