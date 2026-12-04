module

public import PaperLib.RepresentationTheory.Semilinear.Basic
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Semilinear Equivalences, Simple Semilinear Representations, and Schur's Lemma

Building on `PaperLib.RepresentationTheory.Semilinear.Basic`, this module develops bundled
`A`-linear `G`-equivariant isomorphisms (`Representation.SemilinearEquiv`), transport of
`A`-semilinearity and `G`-invariant subspaces across `SemilinearEquiv`, simple `A`-semilinear
representations (`Representation.IsSimpleSemilinear`), Schur's lemma over arbitrary rings `A`, and
concrete non-vacuity and non-tautology witnesses via complex conjugation on `ℂ`.

## Main declarations

* `Representation.SemilinearEquiv`: bundled `A`-linear `G`-equivariant isomorphism `V₁ ≃ₗ[A] V₂`,
  with reflexivity, symmetry, transitivity, `ofBijective`, `monoidInvariantsEquiv`,
  `invariantsEquiv`, and transfer of `IsSemilinear` and `IsSimpleSemilinear`.
* `Representation.IsSimpleSemilinear`: simplicity of a representation with respect to `G`-stable
  `A`-submodules (`⊥` or `⊤` on a nontrivial carrier), automatic over division rings `K`.
* `Representation.IsSimpleSemilinear.surjective_of_ne_zero`,
  `Representation.IsSimpleSemilinear.injective_of_ne_zero`,
  `Representation.IsSimpleSemilinear.bijective_of_ne_zero`,
  `Representation.IsSimpleSemilinear.semilinearEquivOfNeZero`,
  `Representation.IsSimpleSemilinear.isUnit_semilinearEndSubring_of_ne_zero`,
  `Representation.instDivisionRingSemilinearEndSubring`: Schur's lemma and the intertwining
  endomorphism division ring `End_{A, G}(V)` for simple `A`-semilinear representations.
* `Representation.exists_nontrivial_isSimpleSemilinear_not_linear`,
  `Representation.exists_nontrivial_not_isSemilinear`,
  `Representation.exists_nontrivial_isSemilinear_not_isSimpleSemilinear`,
  `Representation.exists_nontrivial_isSemilinearSubmodule_and_not`,
  `Representation.exists_nontrivial_isSemilinearIntertwining_and_not`: domain-authentic
  non-vacuity and non-tautology witnesses on `ℂ` and `ℂ × ℂ`.
-/

public section

namespace Representation

/-! ### 4. Bundled `A`-linear `G`-equivariant equivalences (`SemilinearEquiv`) -/

section SemilinearEquiv

variable {k G V₁ V₂ V₃ : Type*} (A : Type*) [Semiring k] [Semiring A] [Monoid G]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂]
  [AddCommMonoid V₃] [Module k V₃] [Module A V₃]

/-- Bundled `A`-linear `G`-equivariant equivalence between two representations `ρ₁` and `ρ₂`. -/
structure SemilinearEquiv (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    extends V₁ ≃ₗ[A] V₂ where
  /-- Equivariance of the underlying `A`-linear equivalence with respect to the `G`-actions. -/
  isIntertwining' : ∀ (g : G) (v : V₁), toLinearEquiv (ρ₁ g v) = ρ₂ g (toLinearEquiv v)

namespace SemilinearEquiv

variable {A}
variable {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} {ρ₃ : Representation k G V₃}

/-- Injectivity of the projection `SemilinearEquiv.toLinearEquiv`. -/
theorem toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : SemilinearEquiv A ρ₁ ρ₂ → V₁ ≃ₗ[A] V₂) := by
  rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
  congr

/-- `EquivLike` instance coercing `SemilinearEquiv A ρ₁ ρ₂` to `V₁ → V₂`. -/
instance instEquivLike : EquivLike (SemilinearEquiv A ρ₁ ρ₂) V₁ V₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' _ _ h _ := toLinearEquiv_injective (DFunLike.coe_injective h)

/-- `LinearEquivClass` instance witnessing `A`-linearity of `SemilinearEquiv A ρ₁ ρ₂`. -/
instance instLinearEquivClass : LinearEquivClass (SemilinearEquiv A ρ₁ ρ₂) A V₁ V₂ where
  map_add e := map_add e.toLinearEquiv
  map_smulₛₗ e := map_smulₛₗ e.toLinearEquiv

/-- Extensionality for `SemilinearEquiv`: two equivalences with equal underlying functions agree. -/
@[ext]
theorem ext {e₁ e₂ : SemilinearEquiv A ρ₁ ρ₂} (h : ∀ v : V₁, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion of `e.toLinearEquiv` to a function agrees with coercion of `e`. -/
@[simp]
theorem coe_toLinearEquiv (e : SemilinearEquiv A ρ₁ ρ₂) : ⇑e.toLinearEquiv = e :=
  (rfl)

/-- Coercion of `⟨e, h⟩ : SemilinearEquiv A ρ₁ ρ₂` to a function agrees with `e`. -/
@[simp]
theorem coe_mk (e : V₁ ≃ₗ[A] V₂) (h) : ⇑(⟨e, h⟩ : SemilinearEquiv A ρ₁ ρ₂) = e :=
  (rfl)

/-- Intertwining property `e (ρ₁ g v) = ρ₂ g (e v)` for `e : SemilinearEquiv A ρ₁ ρ₂`. -/
@[simp, grind =]
theorem map_apply (e : SemilinearEquiv A ρ₁ ρ₂) (g : G) (v : V₁) :
    e (ρ₁ g v) = ρ₂ g (e v) :=
  e.isIntertwining' g v

/-- The underlying `A`-linear map of `e : SemilinearEquiv A ρ₁ ρ₂` satisfies
`IsSemilinearIntertwining ρ₁ ρ₂`. -/
theorem isSemilinearIntertwining (e : SemilinearEquiv A ρ₁ ρ₂) :
    IsSemilinearIntertwining ρ₁ ρ₂ e.toLinearEquiv.toLinearMap :=
  (isSemilinearIntertwining_iff _ _ _).mpr e.map_apply

variable (A ρ₁) in
/-- Identity `SemilinearEquiv` on a representation `ρ₁`. -/
@[refl]
def refl : SemilinearEquiv A ρ₁ ρ₁ where
  toLinearEquiv := LinearEquiv.refl A V₁
  isIntertwining' _ _ := rfl

/-- Evaluation formula for `SemilinearEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (v : V₁) : refl A ρ₁ v = v :=
  (rfl)

/-- Inverse `SemilinearEquiv` of `e : SemilinearEquiv A ρ₁ ρ₂`. -/
@[symm]
def symm (e : SemilinearEquiv A ρ₁ ρ₂) : SemilinearEquiv A ρ₂ ρ₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  isIntertwining' g w := e.toLinearEquiv.injective <| by
    rw [e.toLinearEquiv.apply_symm_apply, e.isIntertwining', e.toLinearEquiv.apply_symm_apply]

/-- Involution law `e.symm.symm = e` for `SemilinearEquiv`. -/
@[simp, grind =]
theorem symm_symm (e : SemilinearEquiv A ρ₁ ρ₂) : e.symm.symm = e :=
  (rfl)

/-- Right-inverse cancellation `e (e.symm w) = w` for `SemilinearEquiv`. -/
@[simp, grind =]
theorem apply_symm_apply (e : SemilinearEquiv A ρ₁ ρ₂) (w : V₂) : e (e.symm w) = w :=
  e.toLinearEquiv.apply_symm_apply w

/-- Left-inverse cancellation `e.symm (e v) = v` for `SemilinearEquiv`. -/
@[simp, grind =]
theorem symm_apply_apply (e : SemilinearEquiv A ρ₁ ρ₂) (v : V₁) : e.symm (e v) = v :=
  e.toLinearEquiv.symm_apply_apply v

/-- Underlying `LinearEquiv` of `e.symm` is `e.toLinearEquiv.symm`. -/
@[simp]
theorem toLinearEquiv_symm (e : SemilinearEquiv A ρ₁ ρ₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm :=
  (rfl)

/-- Intertwining property `e.symm (ρ₂ g w) = ρ₁ g (e.symm w)` for `e.symm`. -/
theorem symm_map_apply (e : SemilinearEquiv A ρ₁ ρ₂) (g : G) (w : V₂) :
    e.symm (ρ₂ g w) = ρ₁ g (e.symm w) :=
  e.symm.map_apply g w

/-- Composition of bundled `A`-linear `G`-equivariant equivalences. -/
@[trans]
def trans (e₁₂ : SemilinearEquiv A ρ₁ ρ₂) (e₂₃ : SemilinearEquiv A ρ₂ ρ₃) :
    SemilinearEquiv A ρ₁ ρ₃ where
  toLinearEquiv := e₁₂.toLinearEquiv.trans e₂₃.toLinearEquiv
  isIntertwining' g v := by
    simp only [LinearEquiv.trans_apply, coe_toLinearEquiv, e₁₂.map_apply, e₂₃.map_apply]

/-- Evaluation formula for `SemilinearEquiv.trans`. -/
@[simp, grind =]
theorem trans_apply (e₁₂ : SemilinearEquiv A ρ₁ ρ₂) (e₂₃ : SemilinearEquiv A ρ₂ ρ₃) (v : V₁) :
    e₁₂.trans e₂₃ v = e₂₃ (e₁₂ v) :=
  (rfl)

/-- Promote a bijective `A`-linear `G`-intertwining map `f : V₁ →ₗ[A] V₂` to a bundled
`SemilinearEquiv A ρ₁ ρ₂`. -/
noncomputable def ofBijective (f : V₁ →ₗ[A] V₂) (hf : Function.Bijective f)
    (h_int : IsSemilinearIntertwining ρ₁ ρ₂ f) : SemilinearEquiv A ρ₁ ρ₂ where
  toLinearEquiv := LinearEquiv.ofBijective f hf
  isIntertwining' := (isSemilinearIntertwining_iff _ _ _).mp h_int

/-- Evaluation formula for `SemilinearEquiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : V₁ →ₗ[A] V₂) (hf : Function.Bijective f)
    (h_int : IsSemilinearIntertwining ρ₁ ρ₂ f) (v : V₁) :
    ofBijective f hf h_int v = f v :=
  (rfl)

/-- An `A`-linear `G`-equivariant equivalence preserves `Module.finrank` over `A`. -/
theorem finrank_eq (e : SemilinearEquiv A ρ₁ ρ₂) :
    Module.finrank A V₁ = Module.finrank A V₂ :=
  e.toLinearEquiv.finrank_eq

/-- Transfer `IsSemilinear A` forward along `e : SemilinearEquiv A ρ₁ ρ₂`. -/
theorem isSemilinear [MulSemiringAction G A] (e : SemilinearEquiv A ρ₁ ρ₂) [ρ₁.IsSemilinear A] :
    ρ₂.IsSemilinear A where
  apply_smul g a w := by
    rw [← e.apply_symm_apply w, ← map_smul, ← e.map_apply, IsSemilinear.apply_smul,
      map_smul, e.map_apply, e.apply_symm_apply]

/-- Equivalence of `IsSemilinear A` across `e : SemilinearEquiv A ρ₁ ρ₂`. -/
theorem isSemilinear_iff [MulSemiringAction G A] (e : SemilinearEquiv A ρ₁ ρ₂) :
    ρ₁.IsSemilinear A ↔ ρ₂.IsSemilinear A :=
  ⟨fun h ↦ @isSemilinear _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e h,
   fun h ↦ @isSemilinear _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e.symm h⟩

end SemilinearEquiv

end SemilinearEquiv

section SemilinearEquivMonoidInvariants

variable {k G A V₁ V₂ : Type*} [Semiring k] [Semiring A] [Monoid G]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁] [SMul k A] [IsScalarTower k A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂] [IsScalarTower k A V₂]
  {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}

namespace SemilinearEquiv

/-- Over arbitrary semirings and monoids, an `A`-linear `G`-equivariant equivalence
`e : SemilinearEquiv A ρ₁ ρ₂` restricts to a `k`-linear equivalence
`ρ₁.monoidInvariants ≃ₗ[k] ρ₂.monoidInvariants` on `G`-invariant submodules. -/
def monoidInvariantsEquiv (e : SemilinearEquiv A ρ₁ ρ₂) :
    ρ₁.monoidInvariants ≃ₗ[k] ρ₂.monoidInvariants where
  toFun v := ⟨e v.1, (ρ₂.mem_monoidInvariants _).mpr fun g ↦ by
    rw [← e.map_apply, (ρ₁.mem_monoidInvariants v.1).mp v.2 g]⟩
  invFun w := ⟨e.symm w.1, (ρ₁.mem_monoidInvariants _).mpr fun g ↦ by
    rw [← e.symm_map_apply, (ρ₂.mem_monoidInvariants w.1).mp w.2 g]⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_add' v₁ v₂ := Subtype.ext (map_add e v₁.1 v₂.1)
  map_smul' r v := Subtype.ext <| by
    change e (r • v.1) = r • e v.1
    rw [← smul_one_smul A r v.1, map_smul, smul_one_smul]

/-- Ambient vector formula for `SemilinearEquiv.monoidInvariantsEquiv`. -/
@[simp, grind =]
theorem coe_monoidInvariantsEquiv_apply (e : SemilinearEquiv A ρ₁ ρ₂)
    (v : ρ₁.monoidInvariants) :
    (e.monoidInvariantsEquiv v : V₂) = e v.1 :=
  (rfl)

/-- Ambient vector formula for `(SemilinearEquiv.monoidInvariantsEquiv e).symm`. -/
@[simp, grind =]
theorem coe_monoidInvariantsEquiv_symm_apply (e : SemilinearEquiv A ρ₁ ρ₂)
    (w : ρ₂.monoidInvariants) :
    (e.monoidInvariantsEquiv.symm w : V₁) = e.symm w.1 :=
  (rfl)

end SemilinearEquiv

end SemilinearEquivMonoidInvariants

section SemilinearEquivInvariants

variable {k G A V₁ V₂ : Type*} [CommRing k] [Semiring A] [Group G]
  [AddCommGroup V₁] [Module k V₁] [Module A V₁] [SMul k A] [IsScalarTower k A V₁]
  [AddCommGroup V₂] [Module k V₂] [Module A V₂] [IsScalarTower k A V₂]
  {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}

namespace SemilinearEquiv

/-- An `A`-linear `G`-equivariant equivalence `e : SemilinearEquiv A ρ₁ ρ₂` restricts to a
`k`-linear equivalence `ρ₁.invariants ≃ₗ[k] ρ₂.invariants` on `G`-invariant subspaces. -/
def invariantsEquiv (e : SemilinearEquiv A ρ₁ ρ₂) : ρ₁.invariants ≃ₗ[k] ρ₂.invariants where
  toFun v := ⟨e v.1, fun g ↦ by rw [← e.map_apply, v.2 g]⟩
  invFun w := ⟨e.symm w.1, fun g ↦ by rw [← e.symm_map_apply, w.2 g]⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_add' v₁ v₂ := Subtype.ext (map_add e v₁.1 v₂.1)
  map_smul' r v := Subtype.ext <| by
    change e (r • v.1) = r • e v.1
    rw [← smul_one_smul A r v.1, map_smul, smul_one_smul]

/-- Ambient vector formula for `SemilinearEquiv.invariantsEquiv`. -/
@[simp, grind =]
theorem coe_invariantsEquiv_apply (e : SemilinearEquiv A ρ₁ ρ₂) (v : ρ₁.invariants) :
    (e.invariantsEquiv v : V₂) = e v.1 :=
  (rfl)

/-- Ambient vector formula for `(SemilinearEquiv.invariantsEquiv e).symm`. -/
@[simp, grind =]
theorem coe_invariantsEquiv_symm_apply (e : SemilinearEquiv A ρ₁ ρ₂) (w : ρ₂.invariants) :
    (e.invariantsEquiv.symm w : V₁) = e.symm w.1 :=
  (rfl)

end SemilinearEquiv

end SemilinearEquivInvariants

/-! ### 5. Simple semilinear representations and Schur's lemma -/

section SimpleSemilinear

variable {k G V₁ V₂ : Type*} [Semiring k] [Monoid G]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

/-- Simplicity of a representation `ρ : Representation k G V₁` with respect to `G`-stable
`A`-submodules: `V₁` is nontrivial and every `G`-stable `A`-submodule of `V₁` is `⊥` or `⊤`. -/
class IsSimpleSemilinear (A : Type*) [Semiring A] [Module A V₁]
    (ρ : Representation k G V₁) : Prop where
  /-- The underlying module `V₁` is nontrivial. -/
  nontrivial : Nontrivial V₁
  /-- Every `G`-stable `A`-submodule of `V₁` is either `⊥` or `⊤`. -/
  eq_bot_or_eq_top : ∀ {U : Submodule A V₁}, ρ.IsSemilinearSubmodule U → U = ⊥ ∨ U = ⊤

/-- Characterization of `Representation.IsSimpleSemilinear`. -/
@[simp, grind =]
theorem isSimpleSemilinear_iff (A : Type*) [Semiring A] [Module A V₁]
    (ρ : Representation k G V₁) :
    ρ.IsSimpleSemilinear A ↔
      Nontrivial V₁ ∧ ∀ {U : Submodule A V₁}, ρ.IsSemilinearSubmodule U → U = ⊥ ∨ U = ⊤ :=
  ⟨fun h ↦ ⟨h.nontrivial, h.eq_bot_or_eq_top⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every representation on a division ring `K` (viewed as a left `K`-module over itself) is
`K`-semilinearly simple. -/
instance instIsSimpleSemilinearDivisionRing {K : Type*} [DivisionRing K] [Module k K]
    (ρ : Representation k G K) : ρ.IsSimpleSemilinear K where
  nontrivial := inferInstance
  eq_bot_or_eq_top {U} hU := by
    by_cases h : ∃ x ∈ U, x ≠ 0
    · obtain ⟨x, hx, hx0⟩ := h
      right
      rw [eq_top_iff]
      intro y _
      have h1 : x⁻¹ • ρ 1 x ∈ U := U.smul_mem x⁻¹ ((isSemilinearSubmodule_iff _ _).mp hU 1 x hx)
      rw [map_one, one_apply_eq_self, smul_eq_mul, inv_mul_cancel₀ hx0] at h1
      simpa using U.smul_mem y h1
    · left
      push Not at h
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      exact h x hx

namespace SemilinearEquiv

/-- Transfer `IsSimpleSemilinear A` forward across `e : SemilinearEquiv A ρ₁ ρ₂`. -/
theorem isSimpleSemilinear {A : Type*} [Semiring A] [Module A V₁] [Module A V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (e : SemilinearEquiv A ρ₁ ρ₂) [h : ρ₁.IsSimpleSemilinear A] :
    ρ₂.IsSimpleSemilinear A where
  nontrivial :=
    have := h.nontrivial
    e.toLinearEquiv.symm.toEquiv.nontrivial
  eq_bot_or_eq_top {U} hU := by
    have hcomap : ρ₁.IsSemilinearSubmodule (U.comap e.toLinearEquiv.toLinearMap) :=
      (isSemilinearSubmodule_iff _ _).mpr fun g v hv ↦ by
      rw [Submodule.mem_comap] at hv ⊢
      simpa [e.map_apply] using (isSemilinearSubmodule_iff _ _).mp hU g (e v) hv
    rcases h.eq_bot_or_eq_top hcomap with hbot | htop
    · left
      rw [eq_bot_iff]
      intro w hw
      have hw' : e.symm w ∈ U.comap e.toLinearEquiv.toLinearMap := by
        simp [Submodule.mem_comap, hw]
      rw [hbot, Submodule.mem_bot] at hw'
      simpa using congrArg e hw'
    · right
      rw [eq_top_iff]
      intro w _
      have hw' : e.symm w ∈ U.comap e.toLinearEquiv.toLinearMap := by
        rw [htop]
        exact Submodule.mem_top
      simpa [Submodule.mem_comap] using hw'

/-- Equivalence of `IsSimpleSemilinear A` across `e : SemilinearEquiv A ρ₁ ρ₂`. -/
theorem isSimpleSemilinear_iff {A : Type*} [Semiring A] [Module A V₁] [Module A V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : SemilinearEquiv A ρ₁ ρ₂) :
    ρ₁.IsSimpleSemilinear A ↔ ρ₂.IsSimpleSemilinear A :=
  ⟨fun h ↦ by have := h; exact e.isSimpleSemilinear,
   fun h ↦ by have := h; exact e.symm.isSimpleSemilinear⟩

end SemilinearEquiv

/-- Surjective half of Schur's lemma: any nonzero `A`-linear `G`-intertwiner into an
`A`-semilinearly simple target is surjective. -/
theorem IsSimpleSemilinear.surjective_of_ne_zero {A : Type*} [Semiring A]
    [Module A V₁] [Module A V₂] {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    [h₂ : ρ₂.IsSimpleSemilinear A] {f : V₁ →ₗ[A] V₂}
    (h_int : IsSemilinearIntertwining ρ₁ ρ₂ f) (hf : f ≠ 0) :
    Function.Surjective f := by
  rcases h₂.eq_bot_or_eq_top h_int.range with hbot | htop
  · exact False.elim (hf (LinearMap.range_eq_bot.mp hbot))
  · exact LinearMap.range_eq_top.mp htop

end SimpleSemilinear

section Schur

variable {k G A V₁ V₂ : Type*} [Semiring k] [Ring A] [Monoid G]
  [AddCommGroup V₁] [Module k V₁] [Module A V₁]
  [AddCommGroup V₂] [Module k V₂] [Module A V₂]

/-- Injective half of Schur's lemma: any nonzero `A`-linear `G`-intertwiner out of an
`A`-semilinearly simple source module over a ring `A` is injective. -/
theorem IsSimpleSemilinear.injective_of_ne_zero {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} [h₁ : ρ₁.IsSimpleSemilinear A] {f : V₁ →ₗ[A] V₂}
    (h_int : IsSemilinearIntertwining ρ₁ ρ₂ f) (hf : f ≠ 0) :
    Function.Injective f := by
  rcases h₁.eq_bot_or_eq_top h_int.ker with hbot | htop
  · exact LinearMap.ker_eq_bot.mp hbot
  · exact False.elim (hf (LinearMap.ker_eq_top.mp htop))

/-- Semilinear Schur's lemma: every nonzero `A`-linear `G`-intertwiner between simple
`A`-semilinear representations is bijective. -/
theorem IsSimpleSemilinear.bijective_of_ne_zero {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} [IsSimpleSemilinear A ρ₁] [IsSimpleSemilinear A ρ₂]
    {f : V₁ →ₗ[A] V₂} (h_int : IsSemilinearIntertwining ρ₁ ρ₂ f) (hf : f ≠ 0) :
    Function.Bijective f :=
  ⟨IsSimpleSemilinear.injective_of_ne_zero h_int hf,
   IsSimpleSemilinear.surjective_of_ne_zero h_int hf⟩

/-- Semilinear Schur's lemma (bundled): every nonzero `A`-linear `G`-intertwiner between simple
`A`-semilinear representations promotes to a `SemilinearEquiv A ρ₁ ρ₂`. -/
noncomputable def IsSimpleSemilinear.semilinearEquivOfNeZero {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} [IsSimpleSemilinear A ρ₁] [IsSimpleSemilinear A ρ₂]
    {f : V₁ →ₗ[A] V₂} (h_int : IsSemilinearIntertwining ρ₁ ρ₂ f) (hf : f ≠ 0) :
    SemilinearEquiv A ρ₁ ρ₂ :=
  SemilinearEquiv.ofBijective f (IsSimpleSemilinear.bijective_of_ne_zero h_int hf) h_int

/-- Evaluation formula for `IsSimpleSemilinear.semilinearEquivOfNeZero`. -/
@[simp, grind =]
theorem IsSimpleSemilinear.semilinearEquivOfNeZero_apply {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} [IsSimpleSemilinear A ρ₁] [IsSimpleSemilinear A ρ₂]
    {f : V₁ →ₗ[A] V₂} (h_int : IsSemilinearIntertwining ρ₁ ρ₂ f) (hf : f ≠ 0) (v : V₁) :
    IsSimpleSemilinear.semilinearEquivOfNeZero h_int hf v = f v := by
  rw [IsSimpleSemilinear.semilinearEquivOfNeZero, SemilinearEquiv.ofBijective_apply]

/-- Nontriviality of the intertwining endomorphism ring `End_{A, G}(V₁)` when `ρ₁` is simple. -/
instance instNontrivialSemilinearEndSubring (ρ₁ : Representation k G V₁)
    [h₁ : IsSimpleSemilinear A ρ₁] : Nontrivial (ρ₁.semilinearEndSubring A) := by
  have := h₁.nontrivial
  refine ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg Subtype.val h01)⟩⟩

/-- In the intertwining endomorphism ring `End_{A, G}(V₁)` of a simple `A`-semilinear
representation, every nonzero endomorphism is a two-sided unit. -/
theorem IsSimpleSemilinear.isUnit_semilinearEndSubring_of_ne_zero {ρ₁ : Representation k G V₁}
    [IsSimpleSemilinear A ρ₁] {f : ρ₁.semilinearEndSubring A} (hf : f ≠ 0) :
    IsUnit f := by
  have hf_val : (f : Module.End A V₁) ≠ 0 := fun h0 ↦ hf (Subtype.ext h0)
  have hf_int : IsSemilinearIntertwining ρ₁ ρ₁ f.1 :=
    (mem_semilinearEndSubring_iff (ρ := ρ₁)).mp f.2
  let e : SemilinearEquiv A ρ₁ ρ₁ := IsSimpleSemilinear.semilinearEquivOfNeZero hf_int hf_val
  let g : ρ₁.semilinearEndSubring A :=
    ⟨e.symm.toLinearEquiv.toLinearMap,
      (mem_semilinearEndSubring_iff (ρ := ρ₁)).mpr e.symm.isSemilinearIntertwining⟩
  refine ⟨⟨f, g, Subtype.ext (LinearMap.ext fun v ↦ ?_),
    Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩, rfl⟩
  · change f.1 (e.symm v) = v
    have hfv : f.1 (e.symm v) = e (e.symm v) :=
      (IsSimpleSemilinear.semilinearEquivOfNeZero_apply hf_int hf_val (e.symm v)).symm
    rw [hfv, e.apply_symm_apply]
  · change e.symm (f.1 v) = v
    have hfv : f.1 v = e v :=
      (IsSimpleSemilinear.semilinearEquivOfNeZero_apply hf_int hf_val v).symm
    rw [hfv, e.symm_apply_apply]

/-- Schur's lemma (division ring form): for any simple `A`-semilinear representation `ρ₁`, the
ring `End_{A, G}(V₁)` (`ρ₁.semilinearEndSubring A`) is a division ring. -/
noncomputable instance instDivisionRingSemilinearEndSubring (ρ₁ : Representation k G V₁)
    [IsSimpleSemilinear A ρ₁] : DivisionRing (ρ₁.semilinearEndSubring A) :=
  DivisionRing.ofIsUnitOrEqZero fun f ↦ by
    by_cases hf : f = 0
    · exact Or.inr hf
    · exact Or.inl (IsSimpleSemilinear.isUnit_semilinearEndSubring_of_ne_zero hf)

end Schur

/-! ### 6. Non-vacuity and non-tautology witnesses via complex conjugation on `ℂ` -/

section Witnesses

/-- The Galois representation `ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ` is `ℂ`-semilinear and simple,
yet genuinely not `ℂ`-linear because complex conjugation negates `Complex.I`. -/
theorem not_complex_linear_ofMulSemiringAction :
    ¬ ∀ (g : ℂ ≃ₐ[ℝ] ℂ) (a v : ℂ),
        ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ g (a • v) =
          a • ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ g v := by
  intro hlin
  have hI := congrArg Complex.im (hlin Complex.conjAe Complex.I 1)
  simp at hI
  linarith

/-- Active non-vacuity witness on nontrivial `ℂ`: `ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ` is
simultaneously `ℂ`-semilinear, `ℂ`-semilinearly simple, and not `ℂ`-linear. -/
theorem exists_nontrivial_isSimpleSemilinear_not_linear :
    ∃ ρ : Representation ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ,
      Nontrivial ℂ ∧ ρ.IsSemilinear ℂ ∧ ρ.IsSimpleSemilinear ℂ ∧
        ¬ ∀ (g : ℂ ≃ₐ[ℝ] ℂ) (a v : ℂ), ρ g (a • v) = a • ρ g v :=
  ⟨ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ, inferInstance, inferInstance, inferInstance,
    not_complex_linear_ofMulSemiringAction⟩

/-- Non-tautology witness for `IsSemilinear`: the trivial `ℝ`-linear representation of
`ℂ ≃ₐ[ℝ] ℂ` on nontrivial `ℂ` is not `ℂ`-semilinear. -/
theorem not_isSemilinear_trivial_complex :
    ¬ (Representation.trivial ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).IsSemilinear ℂ := by
  intro hsemi
  have hI := congrArg Complex.im (hsemi.apply_smul Complex.conjAe Complex.I 1)
  simp at hI
  linarith

/-- Non-tautology existential witness on nontrivial `ℂ`: there exists an `ℝ`-linear representation
of `ℂ ≃ₐ[ℝ] ℂ` on `ℂ` that fails `IsSemilinear ℂ`. -/
theorem exists_nontrivial_not_isSemilinear :
    ∃ ρ : Representation ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ, Nontrivial ℂ ∧ ¬ ρ.IsSemilinear ℂ :=
  ⟨Representation.trivial ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ, inferInstance, not_isSemilinear_trivial_complex⟩

/-- Non-tautology witness for `IsSimpleSemilinear`: the direct sum of two copies of
`ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ` on nontrivial `ℂ × ℂ` is `ℂ`-semilinear but not simple. -/
theorem not_isSimpleSemilinear_prod_complex :
    ¬ ((ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).prod
        (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)).IsSimpleSemilinear ℂ := by
  intro hsimple
  let ρ := (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).prod (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)
  let U : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
  have hU : ρ.IsSemilinearSubmodule U := (isSemilinearSubmodule_iff _ _).mpr fun g x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.snd_apply] at hx ⊢
    simp [ρ, hx]
  rcases hsimple.eq_bot_or_eq_top hU with hbot | htop
  · have hmem : ((1 : ℂ), (0 : ℂ)) ∈ U := by simp [U]
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · have hmem : ((0 : ℂ), (1 : ℂ)) ∈ U := by
      rw [htop]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.snd_apply] at hmem
    exact one_ne_zero hmem

/-- Active non-tautology witness on nontrivial `ℂ × ℂ`: there exists a `ℂ`-semilinear
representation on `ℂ × ℂ` that fails `IsSimpleSemilinear ℂ`. -/
theorem exists_nontrivial_isSemilinear_not_isSimpleSemilinear :
    ∃ ρ : Representation ℝ (ℂ ≃ₐ[ℝ] ℂ) (ℂ × ℂ),
      Nontrivial (ℂ × ℂ) ∧ ρ.IsSemilinear ℂ ∧ ¬ ρ.IsSimpleSemilinear ℂ :=
  ⟨(ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).prod (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ),
    inferInstance, inferInstance, not_isSimpleSemilinear_prod_complex⟩

/-- Positive and negative `[Nontrivial]` separation witnesses for `IsSemilinearSubmodule` on
`ℂ × ℂ`: the first-coordinate line `ℂ × {0}` is stable under coordinatewise conjugation, whereas
the complex line `ℂ · (1, I)` is a `ℂ`-submodule that fails `IsSemilinearSubmodule`. -/
theorem exists_nontrivial_isSemilinearSubmodule_and_not :
    let ρ := (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).prod
      (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)
    Nontrivial (ℂ × ℂ) ∧
      (∃ U : Submodule ℂ (ℂ × ℂ), U ≠ ⊥ ∧ U ≠ ⊤ ∧ ρ.IsSemilinearSubmodule U) ∧
      (∃ W : Submodule ℂ (ℂ × ℂ), ¬ ρ.IsSemilinearSubmodule W) := by
  let ρ := (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).prod
    (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)
  let U : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
  let W : Submodule ℂ (ℂ × ℂ) := Submodule.span ℂ {((1 : ℂ), Complex.I)}
  refine ⟨inferInstance, ⟨U, ?_, ?_, ?_⟩, ⟨W, ?_⟩⟩
  · intro hbot
    have hmem : ((1 : ℂ), (0 : ℂ)) ∈ U := by simp [U]
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · intro htop
    have hmem : ((0 : ℂ), (1 : ℂ)) ∈ U := by
      rw [htop]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.snd_apply] at hmem
    exact one_ne_zero hmem
  · exact (isSemilinearSubmodule_iff _ _).mpr fun g x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.snd_apply] at hx ⊢
      simpa [ρ] using hx
  · intro hW
    have hmem : ρ Complex.conjAe (1, Complex.I) ∈ W :=
      (isSemilinearSubmodule_iff _ _).mp hW Complex.conjAe (1, Complex.I)
        (Submodule.subset_span (Set.mem_singleton _))
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc1 : c = 1 := by
      have := congrArg Prod.fst hc
      simpa [ρ] using this
    have hc2 := congrArg Prod.snd hc
    rw [hc1, one_smul] at hc2
    have him := congrArg Complex.im hc2
    simp [ρ] at him
    linarith

/-- Positive and negative `[Nontrivial]` separation witnesses for `IsSemilinearIntertwining` on
`ℂ`: `LinearMap.id` is a nonzero `ℂ`-linear Galois intertwiner on `ℂ` (whose intertwining
endomorphism ring `End_{ℂ, Gal(ℂ/ℝ)}(ℂ)` is a division ring), whereas left multiplication by
`Complex.I` is `ℂ`-linear yet fails `IsSemilinearIntertwining`. -/
theorem exists_nontrivial_isSemilinearIntertwining_and_not :
    let ρ := ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ
    Nontrivial ℂ ∧
      (∃ f : ℂ →ₗ[ℂ] ℂ, f ≠ 0 ∧ IsSemilinearIntertwining ρ ρ f) ∧
      (∃ f : ℂ →ₗ[ℂ] ℂ, ¬ IsSemilinearIntertwining ρ ρ f) := by
  let ρ := ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ
  refine ⟨inferInstance, ⟨LinearMap.id, ?_, isSemilinearIntertwining_id ρ⟩,
    ⟨LinearMap.mulLeft ℂ Complex.I, ?_⟩⟩
  · intro hid
    have h1 := DFunLike.congr_fun hid 1
    simp at h1
  · intro hint
    have h1 := (isSemilinearIntertwining_iff ρ ρ _).mp hint Complex.conjAe 1
    have him := congrArg Complex.im h1
    simp [ρ] at him
    linarith

end Witnesses

end Representation
