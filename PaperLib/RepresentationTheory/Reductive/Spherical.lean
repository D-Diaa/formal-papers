module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.RingTheory.Idempotents.Module
import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Idempotent Hecke Corners, Spherical Modules, and Eigencharacter Classification

For an associative unital algebra `A` over a commutative ring `R` and an idempotent `e : A`,
`IsIdempotentElem.Corner` (`e A e`) acts on `IsIdempotentElem.sphericalSubmodule R e V`
(`{v : V | e • v = v} = e • V`) for every left `A`-module `V`, functorially along `A`-linear maps
and equivalences via `IsIdempotentElem.sphericalSubmoduleMap` and
`IsIdempotentElem.sphericalSubmoduleCongr`.

We prove the Green--Bernstein classification of simple `e`-spherical `A`-modules via the maximal
kernel `IsIdempotentElem.sphericalKernel` and simple quotient
`IsIdempotentElem.sphericalSimpleQuotient`, and establish Hilbert-Nullstellensatz
one-dimensionality and eigencharacter parameterization (`IsIdempotentElem.sphericalChar`) over an
algebraically closed field when `e A e` is commutative and of finite type.

## Main declarations

* `IsIdempotentElem.sphericalSubmodule`, `IsIdempotentElem.sphericalSubmoduleMap`,
  `IsIdempotentElem.sphericalSubmoduleCongr`, `IsIdempotentElem.isSimpleModule_sphericalSubmodule`
* `IsIdempotentElem.sphericalKernel`, `IsIdempotentElem.sphericalSimpleQuotient`,
  `IsIdempotentElem.instIsSimpleModuleSphericalSimpleQuotient`,
  `IsIdempotentElem.sphericalSimpleQuotientEquiv`,
  `IsIdempotentElem.nonempty_linearEquiv_iff_sphericalSubmodule`
* `IsIdempotentElem.instIsMaximalKerOfAlgHom`,
  `IsIdempotentElem.sphericalSubmodule_finite_and_finrank_eq_one`,
  `IsIdempotentElem.sphericalChar`, `IsIdempotentElem.nonempty_linearEquiv_iff_sphericalChar_eq`
* `IsIdempotentElem.exists_matrix_fin_two_spherical_witness`: domain-authentic `[Nontrivial]`
  positive and negative witnesses on `Matrix (Fin 2) (Fin 2) ℚ`.
-/

public section

open scoped Pointwise

namespace IsIdempotentElem
/-- For an idempotent `e : A`, `a ∈ Subsemigroup.corner e` if and only if `e * a * e = a`. -/
theorem mem_corner_iff_mul_mul {A : Type*} [Semigroup A] {e : A} (he : IsIdempotentElem e)
    {a : A} : a ∈ Subsemigroup.corner e ↔ e * a * e = a := by
  rw [Subsemigroup.mem_corner_iff he]
  exact ⟨fun ⟨hl, hr⟩ ↦ by rw [hl, hr], fun h ↦
    ⟨by rw [← h, ← mul_assoc, ← mul_assoc, he.eq], by rw [← h, mul_assoc, he.eq]⟩⟩

section SphericalSubmodule
variable (R : Type*) [Semiring R] {A : Type*} [Semiring A] (e : A)
  (V : Type*) [AddCommMonoid V] [Module R V] [Module A V] [SMulCommClass A R V]

/-- The `e`-spherical `R`-submodule `{v : V | e • v = v}` of `V`. -/
def sphericalSubmodule : Submodule R V where
  carrier := {v : V | e • v = v}
  zero_mem' := smul_zero e
  add_mem' {x y} hx hy := by change e • (x + y) = x + y; rw [smul_add, hx, hy]
  smul_mem' r x hx := by change e • (r • x) = r • x; rw [smul_comm e r x, hx]

variable {R e V}

/-- Definitional unfolding of the carrier of `IsIdempotentElem.sphericalSubmodule`. -/
theorem sphericalSubmodule_def : (sphericalSubmodule R e V : Set V) = {v : V | e • v = v} := (rfl)

/-- Membership characterization for `IsIdempotentElem.sphericalSubmodule`. -/
@[simp, grind =]
theorem mem_sphericalSubmodule_iff {v : V} : v ∈ sphericalSubmodule R e V ↔ e • v = v := (Iff.rfl)

/-- Applying an idempotent `e` projects any vector of `V` into `sphericalSubmodule R e V`. -/
theorem smul_mem_sphericalSubmodule (he : IsIdempotentElem e) (v : V) :
    e • v ∈ sphericalSubmodule R e V := by rw [mem_sphericalSubmodule_iff, ← mul_smul, he.eq]

/-- For an idempotent `e`, `{v : V | e • v = v}` equals the range of `v ↦ e • v`. -/
theorem sphericalSubmodule_eq_range (he : IsIdempotentElem e) :
    sphericalSubmodule R e V = LinearMap.range (DistribSMul.toLinearMap R V e) :=
  Submodule.ext fun v ↦ ⟨fun hv ↦ ⟨v, mem_sphericalSubmodule_iff.mp hv⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ he.smul_mem_sphericalSubmodule w⟩

/-- For an idempotent `e`, `sphericalSubmodule R e V` coincides with `e • ⊤`. -/
theorem sphericalSubmodule_eq_smul_top (he : IsIdempotentElem e) :
    sphericalSubmodule R e V = e • (⊤ : Submodule R V) :=
  Submodule.ext fun _ ↦ mem_sphericalSubmodule_iff.trans he.mem_smul_top_iff_smul_eq_self.symm

/-- Left scalar multiplication of the corner ring `he.Corner` on `sphericalSubmodule R e V`. -/
instance instSMulCornerSphericalSubmodule (he : IsIdempotentElem e) :
    SMul he.Corner (sphericalSubmodule R e V) where
  smul b v := ⟨b.1 • (v : V), by rw [mem_sphericalSubmodule_iff, ← mul_smul, he.mul_corner_val]⟩

/-- Coercion of the corner action `(b • v : sphericalSubmodule R e V)` to `V`. -/
@[simp, grind =]
theorem coe_corner_smul {he : IsIdempotentElem e} (b : he.Corner)
    (v : sphericalSubmodule R e V) :
    ((b • v : sphericalSubmodule R e V) : V) = b.1 • (v : V) := (rfl)

/-- Left `he.Corner`-module structure on `sphericalSubmodule R e V` restricting the `A`-action. -/
instance instModuleCornerSphericalSubmodule (he : IsIdempotentElem e) :
    Module he.Corner (sphericalSubmodule R e V) where
  one_smul v := Subtype.ext (mem_sphericalSubmodule_iff.mp v.2)
  mul_smul b c v := Subtype.ext (mul_smul b.1 c.1 (v : V))
  smul_zero b := Subtype.ext (smul_zero b.1)
  smul_add b x y := Subtype.ext (smul_add b.1 (x : V) (y : V))
  add_smul b c v := Subtype.ext (add_smul b.1 c.1 (v : V))
  zero_smul v := Subtype.ext (zero_smul A (v : V))

/-- The `he.Corner`-action and `R`-action on `sphericalSubmodule R e V` commute. -/
instance instSMulCommClassCornerSphericalSubmodule (he : IsIdempotentElem e) :
    SMulCommClass he.Corner R (sphericalSubmodule R e V) where
  smul_comm b r v := Subtype.ext (smul_comm b.1 r (v : V))
end SphericalSubmodule

section SphericalAlgebra
variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A] {e : A}
  {V₁ V₂ V₃ : Type*} [AddCommMonoid V₁] [Module R V₁] [Module A V₁] [IsScalarTower R A V₁]
  [AddCommMonoid V₂] [Module R V₂] [Module A V₂] [IsScalarTower R A V₂]
  [AddCommMonoid V₃] [Module R V₃] [Module A V₃] [IsScalarTower R A V₃]

/-- Scalar compatibility `IsScalarTower R he.Corner (sphericalSubmodule R e V₁)` over `R`. -/
instance instIsScalarTowerCornerSphericalSubmodule (he : IsIdempotentElem e) :
    IsScalarTower R he.Corner (sphericalSubmodule R e V₁) where
  smul_assoc r b v := Subtype.ext <| by
    rw [coe_corner_smul, Submodule.coe_smul_of_tower, coe_corner_smul, Corner.val_smul, smul_assoc]

variable (R) in
/-- Restriction of an `A`-linear map `V₁ →ₗ[A] V₂` to a `he.Corner`-linear map on `V_{j,e}`. -/
def sphericalSubmoduleMap (he : IsIdempotentElem e) (f : V₁ →ₗ[A] V₂) :
    sphericalSubmodule R e V₁ →ₗ[he.Corner] sphericalSubmodule R e V₂ where
  toFun v := ⟨f (v : V₁), by
    rw [mem_sphericalSubmodule_iff, ← f.map_smul, mem_sphericalSubmodule_iff.mp v.2]⟩
  map_add' x y := Subtype.ext (f.map_add (x : V₁) (y : V₁))
  map_smul' b v := Subtype.ext (f.map_smul b.1 (v : V₁))

/-- Definitional unfolding of `IsIdempotentElem.sphericalSubmoduleMap`. -/
theorem sphericalSubmoduleMap_def {he : IsIdempotentElem e} (f : V₁ →ₗ[A] V₂)
    (v : sphericalSubmodule R e V₁) :
    sphericalSubmoduleMap R he f v =
      ⟨f (v : V₁), by
        rw [mem_sphericalSubmodule_iff, ← f.map_smul, mem_sphericalSubmodule_iff.mp v.2]⟩ := (rfl)

/-- Coercion of `IsIdempotentElem.sphericalSubmoduleMap` applied to `v`. -/
@[simp, grind =]
theorem coe_sphericalSubmoduleMap_apply {he : IsIdempotentElem e} (f : V₁ →ₗ[A] V₂)
    (v : sphericalSubmodule R e V₁) :
    ((sphericalSubmoduleMap R he f v : sphericalSubmodule R e V₂) : V₂) = f (v : V₁) := (rfl)

/-- `IsIdempotentElem.sphericalSubmoduleMap` preserves the identity linear map. -/
@[simp]
theorem sphericalSubmoduleMap_id {he : IsIdempotentElem e} :
    sphericalSubmoduleMap R he (LinearMap.id : V₁ →ₗ[A] V₁) = LinearMap.id :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- `IsIdempotentElem.sphericalSubmoduleMap` preserves composition of `A`-linear maps. -/
@[simp]
theorem sphericalSubmoduleMap_comp {he : IsIdempotentElem e}
    (g : V₂ →ₗ[A] V₃) (f : V₁ →ₗ[A] V₂) :
    sphericalSubmoduleMap R he (g.comp f) =
      (sphericalSubmoduleMap R he g).comp (sphericalSubmoduleMap R he f) :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

variable (R) in
/-- Restriction of an `A`-linear equivalence `V₁ ≃ₗ[A] V₂` to `he.Corner`-modules `V_{j,e}`. -/
def sphericalSubmoduleCongr (he : IsIdempotentElem e) (φ : V₁ ≃ₗ[A] V₂) :
    sphericalSubmodule R e V₁ ≃ₗ[he.Corner] sphericalSubmodule R e V₂ where
  __ := sphericalSubmoduleMap R he φ.toLinearMap
  invFun := sphericalSubmoduleMap R he φ.symm.toLinearMap
  left_inv v := Subtype.ext (φ.symm_apply_apply (v : V₁))
  right_inv v := Subtype.ext (φ.apply_symm_apply (v : V₂))

/-- Definitional unfolding of the underlying linear map of
`IsIdempotentElem.sphericalSubmoduleCongr`. -/
theorem sphericalSubmoduleCongr_def {he : IsIdempotentElem e} (φ : V₁ ≃ₗ[A] V₂) :
    (sphericalSubmoduleCongr R he φ).toLinearMap =
      sphericalSubmoduleMap R he φ.toLinearMap := (rfl)

/-- Coercion of `IsIdempotentElem.sphericalSubmoduleCongr` applied to `v`. -/
@[simp, grind =]
theorem coe_sphericalSubmoduleCongr_apply {he : IsIdempotentElem e} (φ : V₁ ≃ₗ[A] V₂)
    (v : sphericalSubmodule R e V₁) :
    ((sphericalSubmoduleCongr R he φ v : sphericalSubmodule R e V₂) : V₂) = φ (v : V₁) := (rfl)

/-- Symmetry of `IsIdempotentElem.sphericalSubmoduleCongr`. -/
@[simp, grind =]
theorem sphericalSubmoduleCongr_symm {he : IsIdempotentElem e} (φ : V₁ ≃ₗ[A] V₂) :
    (sphericalSubmoduleCongr R he φ).symm = sphericalSubmoduleCongr R he φ.symm := (rfl)

/-- Coercion of the inverse of `IsIdempotentElem.sphericalSubmoduleCongr` applied to `v`. -/
theorem coe_sphericalSubmoduleCongr_symm_apply {he : IsIdempotentElem e} (φ : V₁ ≃ₗ[A] V₂)
    (v : sphericalSubmodule R e V₂) :
    (((sphericalSubmoduleCongr R he φ).symm v : sphericalSubmodule R e V₁) : V₁) =
      φ.symm (v : V₂) := (rfl)

/-- `IsIdempotentElem.sphericalSubmoduleCongr` preserves the identity equivalence. -/
@[simp]
theorem sphericalSubmoduleCongr_refl {he : IsIdempotentElem e} :
    sphericalSubmoduleCongr R he (LinearEquiv.refl A V₁) =
      LinearEquiv.refl he.Corner (sphericalSubmodule R e V₁) :=
  LinearEquiv.ext fun _ ↦ Subtype.ext rfl

/-- `IsIdempotentElem.sphericalSubmoduleCongr` preserves composition of equivalences. -/
@[simp]
theorem sphericalSubmoduleCongr_trans {he : IsIdempotentElem e}
    (φ : V₁ ≃ₗ[A] V₂) (ψ : V₂ ≃ₗ[A] V₃) :
    sphericalSubmoduleCongr R he (φ.trans ψ) =
      (sphericalSubmoduleCongr R he φ).trans (sphericalSubmoduleCongr R he ψ) :=
  LinearEquiv.ext fun _ ↦ Subtype.ext rfl
end SphericalAlgebra

section GreenBernstein
variable {A : Type*} [Ring A] {e : A}

/-- If `V` is a simple left `A`-module whose `e`-spherical submodule is nontrivial, then
`sphericalSubmodule R e V` is a simple left `he.Corner`-module. -/
theorem isSimpleModule_sphericalSubmodule {R : Type*} [Ring R] {he : IsIdempotentElem e}
    {V : Type*} [AddCommGroup V] [Module R V] [Module A V] [SMulCommClass A R V]
    [IsSimpleModule A V] [Nontrivial (sphericalSubmodule R e V)] :
    IsSimpleModule he.Corner (sphericalSubmodule R e V) := by
  rw [isSimpleModule_iff]
  refine ⟨fun W ↦ or_iff_not_imp_left.mpr fun hW ↦ eq_top_iff.mpr fun w _ ↦ ?_⟩
  obtain ⟨v₀, hv₀W, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨a, ha⟩ :=
    IsSimpleModule.toSpanSingleton_surjective A (ZeroMemClass.coe_eq_zero.not.mpr hv₀) (w : V)
  have hbw : he.compress a • v₀ = w := Subtype.ext <| by
    rw [coe_corner_smul, val_compress, mul_smul, mul_smul, mem_sphericalSubmodule_iff.mp v₀.2]
    change e • (LinearMap.toSpanSingleton A V (v₀ : V) a) = (w : V)
    rw [ha, mem_sphericalSubmodule_iff.mp w.2]
  exact hbw ▸ W.smul_mem (he.compress a) hv₀W

/-- Canonical inclusion of `he.Corner` (`e A e`) into `Ideal.span {e}` (`A e`). -/
def cornerToLeftIdeal (he : IsIdempotentElem e) (b : he.Corner) : (Ideal.span {e} : Ideal A) :=
  ⟨b.1, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (he.corner_val_mul b)⟩

/-- Coercion of `IsIdempotentElem.cornerToLeftIdeal` to `A`. -/
@[simp, grind =]
theorem coe_cornerToLeftIdeal {he : IsIdempotentElem e} (b : he.Corner) :
    (he.cornerToLeftIdeal b : A) = b.1 := (rfl)

/-- For `x ∈ Ideal.span {e}` and `a : A`, `(he.compress (a * x)).1 = e * a * x`. -/
theorem val_compress_mul_of_mem_span_singleton (he : IsIdempotentElem e) {x : A}
    (hx : x ∈ (Ideal.span {e} : Ideal A)) (a : A) : (he.compress (a * x)).1 = e * a * x := by
  rw [val_compress, ← mul_assoc e a x, mul_assoc (e * a) x e,
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx]

/-- Given a left ideal `𝔪` of `he.Corner`, `he.sphericalKernel 𝔪` is the left `A`-submodule
`J(𝔪) = {x ∈ A e | ∀ a : A, e a x ∈ 𝔪}` of `A e = Ideal.span {e}`. -/
def sphericalKernel (he : IsIdempotentElem e) (𝔪 : Ideal he.Corner) :
    Submodule A (Ideal.span {e} : Ideal A) where
  carrier := {x : (Ideal.span {e} : Ideal A) | ∀ a : A, he.compress (a * (x : A)) ∈ 𝔪}
  zero_mem' _ := by simp
  add_mem' {x y} hx hy a := by
    change he.compress (a * ((x : A) + (y : A))) ∈ 𝔪
    rw [mul_add, he.compress_add]; exact 𝔪.add_mem (hx a) (hy a)
  smul_mem' r x hx a := by
    change he.compress (a * (r * (x : A))) ∈ 𝔪; rw [← mul_assoc]; exact hx (a * r)

/-- Definitional unfolding of the carrier of `IsIdempotentElem.sphericalKernel`. -/
theorem sphericalKernel_def (he : IsIdempotentElem e) (𝔪 : Ideal he.Corner) :
    (he.sphericalKernel 𝔪 : Set (Ideal.span {e} : Ideal A)) =
      {x : (Ideal.span {e} : Ideal A) | ∀ a : A, he.compress (a * (x : A)) ∈ 𝔪} := (rfl)

/-- Membership characterization for `IsIdempotentElem.sphericalKernel`. -/
@[simp, grind =]
theorem mem_sphericalKernel_iff {he : IsIdempotentElem e} {𝔪 : Ideal he.Corner}
    {x : (Ideal.span {e} : Ideal A)} :
    x ∈ he.sphericalKernel 𝔪 ↔ ∀ a : A, he.compress (a * (x : A)) ∈ 𝔪 := (Iff.rfl)

/-- Intersection identity `J(𝔪) ∩ B = 𝔪`: `b ∈ he.Corner` lies in `J(𝔪)` iff `b ∈ 𝔪`. -/
@[grind =]
theorem cornerToLeftIdeal_mem_sphericalKernel_iff {he : IsIdempotentElem e}
    {𝔪 : Ideal he.Corner} {b : he.Corner} :
    he.cornerToLeftIdeal b ∈ he.sphericalKernel 𝔪 ↔ b ∈ 𝔪 := by
  rw [mem_sphericalKernel_iff]
  refine ⟨fun h ↦ by simpa [coe_cornerToLeftIdeal] using h 1, fun hb a ↦ ?_⟩
  have hab : he.compress (a * (he.cornerToLeftIdeal b : A)) = he.compress a * b := Subtype.ext <| by
    rw [Corner.val_mul, val_compress, val_compress, coe_cornerToLeftIdeal]
    calc
      e * (a * b.1) * e = (e * a) * (b.1 * e) := by simp only [mul_assoc]
      _ = (e * a) * (e * b.1) := by rw [he.corner_val_mul b, he.mul_corner_val b]
      _ = (e * a * e) * b.1 := by simp only [mul_assoc]
  exact hab ▸ 𝔪.mul_mem_left (he.compress a) hb

/-- Set-level intersection identity `J(𝔪) ∩ B = 𝔪` along `cornerToLeftIdeal`. -/
theorem preimage_cornerToLeftIdeal_sphericalKernel (he : IsIdempotentElem e)
    (𝔪 : Ideal he.Corner) :
    he.cornerToLeftIdeal ⁻¹' (he.sphericalKernel 𝔪 : Set (Ideal.span {e} : Ideal A)) =
      (𝔪 : Set he.Corner) :=
  Set.ext fun _ ↦ cornerToLeftIdeal_mem_sphericalKernel_iff

/-- When `𝔪` is a maximal proper left ideal of `he.Corner`, `he.sphericalKernel 𝔪` is a maximal
proper left `A`-submodule of `Ideal.span {e}`. -/
theorem isCoatom_sphericalKernel {he : IsIdempotentElem e} (𝔪 : Ideal he.Corner) [𝔪.IsMaximal] :
    IsCoatom (he.sphericalKernel 𝔪) := by
  refine ⟨fun htop ↦ ?_, fun K hJK ↦ ?_⟩
  · have h1 : (1 : he.Corner) ∈ 𝔪 := by
      rw [← cornerToLeftIdeal_mem_sphericalKernel_iff, htop]; exact Submodule.mem_top
    exact Ideal.IsMaximal.ne_top ‹_› ((Ideal.eq_top_iff_one 𝔪).mpr h1)
  · obtain ⟨x, hxK, hxJ⟩ := IsConcreteLE.exists_of_lt hJK
    rw [mem_sphericalKernel_iff] at hxJ; push Not at hxJ
    obtain ⟨a₀, ha₀⟩ := hxJ
    set b₀ : he.Corner := he.compress (a₀ * (x : A))
    have hsup : 𝔪 ⊔ Ideal.span {b₀} = ⊤ :=
      (Ideal.isMaximal_def.mp ‹_›).2 (𝔪 ⊔ Ideal.span {b₀})
        (lt_of_le_of_ne le_sup_left fun h ↦
          ha₀ (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self b₀)))
    have h1 : (1 : he.Corner) ∈ 𝔪 ⊔ Ideal.span {b₀} := hsup ▸ Submodule.mem_top
    obtain ⟨m, hm, n, hn, hmn⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hn
    rw [eq_top_iff]; intro y _
    have hmK : he.cornerToLeftIdeal m ∈ K :=
      hJK.le (cornerToLeftIdeal_mem_sphericalKernel_iff.mpr hm)
    have hy : y = (y : A) • he.cornerToLeftIdeal m + ((y : A) * c.1 * a₀) • x := Subtype.ext <| by
      have hye := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp y.2
      have hmnc : m.1 + c.1 * (e * a₀ * (x : A)) = e := by
        have hv := congrArg Subtype.val hmn
        rwa [Corner.val_add, Corner.val_mul,
          he.val_compress_mul_of_mem_span_singleton x.2 a₀, Corner.val_one] at hv
      have hcalc : (y : A) = (y : A) * m.1 + ((y : A) * c.1 * a₀) * (x : A) := by
        calc
          (y : A) = (y : A) * (m.1 + c.1 * (e * a₀ * (x : A))) := by rw [hmnc, hye]
          _ = (y : A) * m.1 + ((y : A) * (c.1 * e) * a₀) * (x : A) := by
            simp only [mul_add, mul_assoc]
          _ = (y : A) * m.1 + ((y : A) * c.1 * a₀) * (x : A) := by rw [he.corner_val_mul c]
      simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, coe_cornerToLeftIdeal,
        smul_eq_mul] using hcalc
    exact hy ▸ K.add_mem (K.smul_mem (y : A) hmK) (K.smul_mem ((y : A) * c.1 * a₀) hxK)

/-- The quotient `L(𝔪) = (A e) ⧸ J(𝔪)` attached to a left ideal `𝔪` of `he.Corner`. -/
abbrev sphericalSimpleQuotient (he : IsIdempotentElem e) (𝔪 : Ideal he.Corner) : Type _ :=
  (Ideal.span {e} : Ideal A) ⧸ he.sphericalKernel 𝔪

/-- For any maximal left ideal `𝔪` of `he.Corner`, `he.sphericalSimpleQuotient 𝔪` is simple. -/
instance instIsSimpleModuleSphericalSimpleQuotient {he : IsIdempotentElem e}
    (𝔪 : Ideal he.Corner) [𝔪.IsMaximal] :
    IsSimpleModule A (he.sphericalSimpleQuotient 𝔪) :=
  isSimpleModule_iff_isCoatom.mpr (isCoatom_sphericalKernel 𝔪)

/-- Named theorem form of `instIsSimpleModuleSphericalSimpleQuotient`: for any maximal left ideal
`𝔪` of `he.Corner`, `he.sphericalSimpleQuotient 𝔪` is a simple left `A`-module. -/
theorem isSimpleModule_sphericalSimpleQuotient {he : IsIdempotentElem e}
    (𝔪 : Ideal he.Corner) [𝔪.IsMaximal] :
    IsSimpleModule A (he.sphericalSimpleQuotient 𝔪) :=
  inferInstance

section QuotientEquiv
variable (R : Type*) [CommRing R] [Algebra R A]

/-- Canonical `he.Corner`-linear isomorphism `(he.Corner ⧸ 𝔪) ≃ₗ[he.Corner] L(𝔪)_e` sending
`b + 𝔪` to `b + J(𝔪)`, with explicit inverse `x + J(𝔪) ↦ e x e + 𝔪`. -/
def sphericalSimpleQuotientEquiv (he : IsIdempotentElem e) (𝔪 : Ideal he.Corner) :
    (he.Corner ⧸ 𝔪) ≃ₗ[he.Corner] sphericalSubmodule R e (he.sphericalSimpleQuotient 𝔪) where
  toFun := Quotient.lift
    (fun b : he.Corner ↦ ⟨Submodule.Quotient.mk (he.cornerToLeftIdeal b), by
      rw [mem_sphericalSubmodule_iff, ← Submodule.Quotient.mk_smul]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      simpa only [Submodule.coe_smul_of_tower, coe_cornerToLeftIdeal, smul_eq_mul] using
        he.mul_corner_val b⟩)
    fun b₁ b₂ h ↦ Subtype.ext <| by
      rw [Submodule.Quotient.eq]
      have hsub : he.cornerToLeftIdeal b₁ - he.cornerToLeftIdeal b₂ =
          he.cornerToLeftIdeal (b₁ - b₂) := Subtype.ext (by simp)
      exact (hsub ▸ cornerToLeftIdeal_mem_sphericalKernel_iff).mpr
        ((Submodule.quotientRel_def 𝔪).mp h)
  map_add' := by
    rintro ⟨b₁⟩ ⟨b₂⟩; apply Subtype.ext
    change Submodule.Quotient.mk (he.cornerToLeftIdeal (b₁ + b₂)) =
      Submodule.Quotient.mk (he.cornerToLeftIdeal b₁) +
        Submodule.Quotient.mk (he.cornerToLeftIdeal b₂)
    rw [← Submodule.Quotient.mk_add]; exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
  map_smul' := by
    rintro c ⟨b⟩; apply Subtype.ext
    change Submodule.Quotient.mk (he.cornerToLeftIdeal (c * b)) =
      c.1 • Submodule.Quotient.mk (he.cornerToLeftIdeal b)
    rw [← Submodule.Quotient.mk_smul]; exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
  invFun v := Quotient.lift
    (fun x : (Ideal.span {e} : Ideal A) ↦
      (Submodule.Quotient.mk (he.compress (x : A)) : he.Corner ⧸ 𝔪))
    (fun x₁ x₂ h ↦ by
      rw [Submodule.Quotient.eq]
      have h1 := (mem_sphericalKernel_iff.mp
        ((Submodule.quotientRel_def (he.sphericalKernel 𝔪)).mp h)) 1
      have hdiff : he.compress (1 * ((x₁ - x₂ : (Ideal.span {e} : Ideal A)) : A)) =
          he.compress (x₁ : A) - he.compress (x₂ : A) := Subtype.ext (by simp [mul_sub, sub_mul])
      rwa [hdiff] at h1)
    (v : he.sphericalSimpleQuotient 𝔪)
  left_inv := by
    rintro ⟨b⟩
    change Submodule.Quotient.mk (he.compress (he.cornerToLeftIdeal b : A)) =
      Submodule.Quotient.mk b
    rw [coe_cornerToLeftIdeal, he.compress_val]
  right_inv := by
    rintro ⟨⟨x⟩, hx⟩; apply Subtype.ext
    have hx' : e • (Submodule.Quotient.mk x : he.sphericalSimpleQuotient 𝔪) =
        Submodule.Quotient.mk x := mem_sphericalSubmodule_iff.mp hx
    have hce : he.cornerToLeftIdeal (he.compress (x : A)) = e • x := Subtype.ext <| by
      simpa [one_mul] using he.val_compress_mul_of_mem_span_singleton x.2 1
    change Submodule.Quotient.mk (he.cornerToLeftIdeal (he.compress (x : A))) =
      (Submodule.Quotient.mk x : he.sphericalSimpleQuotient 𝔪)
    rw [hce, Submodule.Quotient.mk_smul, hx']

/-- Coercion of the forward image of `IsIdempotentElem.sphericalSimpleQuotientEquiv` on `b + 𝔪`. -/
@[simp, grind =]
theorem coe_sphericalSimpleQuotientEquiv_mk {he : IsIdempotentElem e} (𝔪 : Ideal he.Corner)
    (b : he.Corner) :
    ((he.sphericalSimpleQuotientEquiv R 𝔪 (Submodule.Quotient.mk b) :
        sphericalSubmodule R e (he.sphericalSimpleQuotient 𝔪)) :
      he.sphericalSimpleQuotient 𝔪) = Submodule.Quotient.mk (he.cornerToLeftIdeal b) := (rfl)

/-- Inverse evaluation of `IsIdempotentElem.sphericalSimpleQuotientEquiv` on a spherical coset. -/
@[simp, grind =]
theorem sphericalSimpleQuotientEquiv_symm_apply {he : IsIdempotentElem e} (𝔪 : Ideal he.Corner)
    (x : (Ideal.span {e} : Ideal A))
    (hx : Submodule.Quotient.mk x ∈ sphericalSubmodule R e (he.sphericalSimpleQuotient 𝔪)) :
    (he.sphericalSimpleQuotientEquiv R 𝔪).symm ⟨Submodule.Quotient.mk x, hx⟩ =
      Submodule.Quotient.mk (he.compress (x : A)) := (rfl)

/-- When `𝔪` is maximal in `he.Corner`, `sphericalSubmodule R e L(𝔪)` is nontrivial. -/
instance instNontrivialSphericalSubmoduleSphericalSimpleQuotient {he : IsIdempotentElem e}
    (𝔪 : Ideal he.Corner) [𝔪.IsMaximal] :
    Nontrivial (sphericalSubmodule R e (he.sphericalSimpleQuotient 𝔪)) := by
  have : IsSimpleModule he.Corner (he.Corner ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp ‹_›)
  have : Nontrivial (he.Corner ⧸ 𝔪) := IsSimpleModule.nontrivial he.Corner (he.Corner ⧸ 𝔪)
  exact (he.sphericalSimpleQuotientEquiv R 𝔪).symm.toEquiv.nontrivial

private def leftIdealEvalHom {V : Type*} [AddCommGroup V] [Module R V] [Module A V]
    [IsScalarTower R A V] (v : sphericalSubmodule R e V) : (Ideal.span {e} : Ideal A) →ₗ[A] V :=
  (LinearMap.toSpanSingleton A V (v : V)).comp (Ideal.span {e} : Ideal A).subtype

private theorem leftIdealEvalHom_surjective {V : Type*} [AddCommGroup V] [Module R V]
    [Module A V] [IsScalarTower R A V] [IsSimpleModule A V]
    {v : sphericalSubmodule R e V} (hv : v ≠ 0) :
    Function.Surjective (leftIdealEvalHom (R := R) v) := fun z ↦ by
  obtain ⟨a, ha⟩ :=
    IsSimpleModule.toSpanSingleton_surjective A (ZeroMemClass.coe_eq_zero.not.mpr hv) z
  refine ⟨⟨a * e, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩, ?_⟩
  change (a * e) • (v : V) = z; rw [mul_smul, mem_sphericalSubmodule_iff.mp v.2]; exact ha

private theorem mem_ker_leftIdealEvalHom_iff (he : IsIdempotentElem e)
    {V : Type*} [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    [IsSimpleModule A V] {v : sphericalSubmodule R e V} (hv : v ≠ 0)
    (y : (Ideal.span {e} : Ideal A)) :
    y ∈ LinearMap.ker (leftIdealEvalHom (R := R) v) ↔
      ∀ a : A, he.compress (a * (y : A)) • v = 0 := by
  rw [LinearMap.mem_ker]; change (y : A) • (v : V) = 0 ↔ _
  refine ⟨fun hy a ↦ Subtype.ext ?_, fun h ↦ by_contra fun hy ↦ ?_⟩
  · rw [coe_corner_smul, ZeroMemClass.coe_zero,
      he.val_compress_mul_of_mem_span_singleton y.2 a, mul_smul, hy, smul_zero]
  · obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hy (v : V)
    have hv0 : (he.compress (a * (y : A)) • v : sphericalSubmodule R e V) = v := Subtype.ext <| by
      rw [coe_corner_smul, he.val_compress_mul_of_mem_span_singleton y.2 a,
        mul_assoc e a (y : A), mul_smul, mul_smul]
      change e • (LinearMap.toSpanSingleton A V ((y : A) • (v : V)) a) = (v : V)
      rw [ha, mem_sphericalSubmodule_iff.mp v.2]
    exact hv (hv0 ▸ h a)

/-- Two simple left `A`-modules with nontrivial `e`-spherical submodules are isomorphic over `A`
if and only if their `e`-spherical submodules are isomorphic over `he.Corner`. -/
theorem nonempty_linearEquiv_iff_sphericalSubmodule {he : IsIdempotentElem e}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [Module A V₁] [IsScalarTower R A V₁]
    [AddCommGroup V₂] [Module R V₂] [Module A V₂] [IsScalarTower R A V₂]
    [IsSimpleModule A V₁] [IsSimpleModule A V₂] [Nontrivial (sphericalSubmodule R e V₁)] :
    Nonempty (V₁ ≃ₗ[A] V₂) ↔
      Nonempty (sphericalSubmodule R e V₁ ≃ₗ[he.Corner] sphericalSubmodule R e V₂) := by
  refine ⟨fun ⟨ψ⟩ ↦ ⟨sphericalSubmoduleCongr R he ψ⟩, fun ⟨φ⟩ ↦ ?_⟩
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : sphericalSubmodule R e V₁)
  have hv₂ : φ v₁ ≠ 0 := fun h0 ↦ hv₁ (φ.map_eq_zero_iff.mp h0)
  have hker : LinearMap.ker (leftIdealEvalHom (R := R) v₁) =
      LinearMap.ker (leftIdealEvalHom (R := R) (φ v₁)) := Submodule.ext fun y ↦ by
    rw [mem_ker_leftIdealEvalHom_iff R he hv₁ y, mem_ker_leftIdealEvalHom_iff R he hv₂ y]
    exact forall_congr' fun _ ↦ by rw [← φ.map_eq_zero_iff, LinearEquiv.map_smul]
  exact ⟨(LinearMap.quotKerEquivOfSurjective _ (leftIdealEvalHom_surjective R hv₁)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (LinearMap.quotKerEquivOfSurjective _ (leftIdealEvalHom_surjective R hv₂)))⟩
end QuotientEquiv
end GreenBernstein

section AlgClosed
/-- The kernel of any `k`-algebra character `ω : he.Corner →ₐ[k] k` over a field `k` is a maximal
left ideal of `he.Corner`. -/
instance instIsMaximalKerOfAlgHom {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
    {e : A} {he : IsIdempotentElem e} (ω : he.Corner →ₐ[k] k) :
    (RingHom.ker ω).IsMaximal := by
  rw [Ideal.isMaximal_def]
  refine ⟨fun htop ↦ ?_, fun I hI ↦ ?_⟩
  · have h1 : (1 : he.Corner) ∈ RingHom.ker ω := htop.symm ▸ Submodule.mem_top
    exact one_ne_zero (α := k) ((map_one ω).symm.trans h1)
  · obtain ⟨b, hbI, hbker⟩ := IsConcreteLE.exists_of_lt hI
    have hωb : ω b ≠ 0 := hbker
    have hmem : 1 - algebraMap k he.Corner (ω b)⁻¹ * b ∈ RingHom.ker ω := by
      rw [RingHom.mem_ker]; change ω (1 - algebraMap k he.Corner (ω b)⁻¹ * b) = 0
      rw [map_sub, map_one, map_mul, ω.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        inv_mul_cancel₀ hωb, sub_self]
    rw [Ideal.eq_top_iff_one, ← sub_add_cancel 1 (algebraMap k he.Corner (ω b)⁻¹ * b)]
    exact I.add_mem (hI.le hmem) (I.mul_mem_left _ hbI)

variable (k : Type*) [Field k] [IsAlgClosed k] {A : Type*} [Ring A] [Algebra k A] {e : A}

private def centerCornerAlgEquiv (he : IsIdempotentElem e)
    (hcomm : ∀ a b : he.Corner, a * b = b * a) :
    ↥(Subalgebra.center k he.Corner) ≃ₐ[k] he.Corner where
  toFun x := x.1
  invFun b := ⟨b, Subalgebra.mem_center_iff.mpr fun a ↦ hcomm a b⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl

private theorem exists_algHom_residue {C : Type*} [CommRing C] [Algebra k C]
    [Algebra.FiniteType k C] (𝔪 : Ideal C) [𝔪.IsMaximal] : Nonempty ((C ⧸ 𝔪) ≃ₐ[k] k) := by
  let _ : Field (C ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : Module.Finite k (C ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing k (C ⧸ 𝔪)
  let ι : (C ⧸ 𝔪) →ₐ[k] k := IsAlgClosed.lift
  exact ⟨AlgEquiv.ofBijective ι ⟨ι.injective, fun x ↦ ⟨algebraMap k (C ⧸ 𝔪) x, ι.commutes x⟩⟩⟩

private theorem exists_linearEquiv_and_algHom_of_comm {C M : Type*} [CommRing C] [Algebra k C]
    [Algebra.FiniteType k C] (he : IsIdempotentElem e) [AddCommGroup M] [Module k M]
    [Module he.Corner M] [IsScalarTower k he.Corner M] (eC : C ≃ₐ[k] he.Corner) (v₀ : M)
    (hsurj : ∀ w : M, ∃ b : he.Corner, b • v₀ = w)
    (𝔪B : Ideal he.Corner) [𝔪B.IsMaximal] (h𝔪B : ∀ b : he.Corner, b ∈ 𝔪B ↔ b • v₀ = 0) :
    Nonempty (M ≃ₗ[k] k) ∧
      ∃ ω : he.Corner →ₐ[k] k, ∀ b : he.Corner, b - algebraMap k he.Corner (ω b) ∈ 𝔪B := by
  let evC : C →ₗ[k] M :=
    { toFun c := eC c • v₀, map_add' := fun _ _ ↦ by rw [map_add, add_smul],
      map_smul' := fun _ _ ↦ by rw [map_smul, RingHom.id_apply, smul_assoc] }
  have hevC : Function.Surjective evC := fun w ↦ by
    obtain ⟨b, hb⟩ := hsurj w
    exact ⟨eC.symm b, by change eC (eC.symm b) • v₀ = w; rw [eC.apply_symm_apply]; exact hb⟩
  let 𝔪C : Ideal C := 𝔪B.comap eC.toRingHom
  have _ : 𝔪C.IsMaximal := by
    rw [Ideal.isMaximal_def]
    refine ⟨fun htop ↦ Ideal.IsMaximal.ne_top ‹𝔪B.IsMaximal› ?_, fun J hJ ↦ ?_⟩
    · rw [Ideal.eq_top_iff_one]
      have h1 : (1 : C) ∈ 𝔪C := htop ▸ Submodule.mem_top; simpa [𝔪C, map_one] using h1
    · obtain ⟨c, hcJ, hc𝔪⟩ := IsConcreteLE.exists_of_lt hJ
      have hcB : eC c ∉ 𝔪B := hc𝔪
      have hsupB : 𝔪B ⊔ Ideal.span {eC c} = ⊤ :=
        (Ideal.isMaximal_def.mp ‹𝔪B.IsMaximal›).2 _
          (lt_of_le_of_ne le_sup_left fun h ↦
            hcB (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self (eC c))))
      have h1B : (1 : he.Corner) ∈ 𝔪B ⊔ Ideal.span {eC c} := hsupB ▸ Submodule.mem_top
      obtain ⟨m, hm, n, hn, hmn⟩ := Submodule.mem_sup.mp h1B
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hn
      have h1C : eC.symm m + eC.symm d * c = 1 :=
        eC.injective (by simpa [map_add, map_mul] using hmn)
      rw [Ideal.eq_top_iff_one, ← h1C]
      exact J.add_mem (hJ.le (by change eC (eC.symm m) ∈ 𝔪B; simpa using hm))
        (J.mul_mem_left _ hcJ)
  obtain ⟨eqvK⟩ := exists_algHom_residue k 𝔪C
  have hker : LinearMap.ker evC = 𝔪C.restrictScalars k := Submodule.ext fun c ↦ (h𝔪B (eC c)).symm
  let quotRes : ((C ⧸ 𝔪C.restrictScalars k) ≃ₗ[k] (C ⧸ 𝔪C)) :=
    { toFun := Quotient.map' id fun _ _ h ↦ h, map_add' := Quotient.ind₂' fun _ _ ↦ rfl,
      map_smul' := fun _ ↦ Quotient.ind' fun _ ↦ rfl, invFun := Quotient.map' id fun _ _ h ↦ h,
      left_inv := Quotient.ind' fun _ ↦ rfl, right_inv := Quotient.ind' fun _ ↦ rfl }
  let eqvM : M ≃ₗ[k] k := (LinearMap.quotKerEquivOfSurjective evC hevC).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (quotRes.trans eqvK.toLinearEquiv))
  let ω : he.Corner →ₐ[k] k := (eqvK.toAlgHom.comp (Ideal.Quotient.mkₐ k 𝔪C)).comp eC.symm.toAlgHom
  refine ⟨⟨eqvM⟩, ω, fun b ↦ ?_⟩
  have hmemC : eC.symm b - algebraMap k C (ω b) ∈ 𝔪C := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact eqvK.injective (eqvK.commutes (ω b)).symm
  have : eC (eC.symm b - algebraMap k C (ω b)) ∈ 𝔪B := hmemC
  simpa [map_sub, AlgEquiv.commutes] using this

private theorem exists_linearEquiv_and_algHom (he : IsIdempotentElem e)
    [Algebra.FiniteType k he.Corner] (hcomm : ∀ a b : he.Corner, a * b = b * a)
    (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] [Nontrivial (sphericalSubmodule k e V)] :
    Nonempty (sphericalSubmodule k e V ≃ₗ[k] k) ∧
      ∃ ω : he.Corner →ₐ[k] k,
        ∀ (b : he.Corner) (v : sphericalSubmodule k e V), b • v = ω b • v := by
  have : IsSimpleModule he.Corner (sphericalSubmodule k e V) :=
    isSimpleModule_sphericalSubmodule (R := k) (he := he)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : sphericalSubmodule k e V)
  let eC := centerCornerAlgEquiv k he hcomm
  have hFT : Algebra.FiniteType k ↥(Subalgebra.center k he.Corner) :=
    Algebra.FiniteType.equiv ‹_› eC.symm
  let 𝔪B : Ideal he.Corner :=
    LinearMap.ker (LinearMap.toSpanSingleton he.Corner (sphericalSubmodule k e V) v₀)
  have : 𝔪B.IsMaximal := IsSimpleModule.ker_toSpanSingleton_isMaximal he.Corner hv₀
  have hsurj : ∀ w : sphericalSubmodule k e V, ∃ b : he.Corner, b • v₀ = w :=
    IsSimpleModule.toSpanSingleton_surjective he.Corner hv₀
  obtain ⟨hEqv, ω, hω_mem⟩ := @exists_linearEquiv_and_algHom_of_comm k _ _ A _ _ e
    ↥(Subalgebra.center k he.Corner) (sphericalSubmodule k e V) _ _ hFT he _ _ _ _
    eC v₀ hsurj 𝔪B ‹_› (fun _ ↦ Iff.rfl)
  refine ⟨hEqv, ω, fun b v ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hsurj v
  have hkill : b • v₀ = ω b • v₀ := by
    have h0 : (b - algebraMap k he.Corner (ω b)) • v₀ = 0 := hω_mem b
    rw [sub_smul, algebraMap_smul] at h0; exact sub_eq_zero.mp h0
  rw [smul_smul b c v₀, hcomm b c, ← smul_smul c b v₀, hkill, smul_comm c (ω b) v₀]

/-- Over an algebraically closed field `k`, when the corner `he.Corner` is commutative and of
finite type over `k`, the spherical submodule of any simple left `A`-module `V` with `V_e ≠ 0`
is finite-dimensional over `k` of dimension `1`. -/
theorem sphericalSubmodule_finite_and_finrank_eq_one (he : IsIdempotentElem e)
    [Algebra.FiniteType k he.Corner] (hcomm : ∀ a b : he.Corner, a * b = b * a)
    (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] [Nontrivial (sphericalSubmodule k e V)] :
    Module.Finite k (sphericalSubmodule k e V) ∧
      Module.finrank k (sphericalSubmodule k e V) = 1 := by
  obtain ⟨⟨eqv⟩, -⟩ := exists_linearEquiv_and_algHom k he hcomm V
  exact ⟨Module.Finite.equiv eqv.symm, eqv.finrank_eq.trans (Module.finrank_self k)⟩

/-- Over an algebraically closed field `k`, when `he.Corner` is commutative and of finite type
over `k`, there exists a unique `k`-algebra homomorphism `ω : he.Corner →ₐ[k] k` acting by
`b • v = ω b • v` on `sphericalSubmodule k e V`. -/
theorem existsUnique_sphericalChar (he : IsIdempotentElem e)
    [Algebra.FiniteType k he.Corner] (hcomm : ∀ a b : he.Corner, a * b = b * a)
    (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] [Nontrivial (sphericalSubmodule k e V)] :
    ∃! ω : he.Corner →ₐ[k] k,
      ∀ (b : he.Corner) (v : sphericalSubmodule k e V), b • v = ω b • v := by
  obtain ⟨-, ω, hω⟩ := exists_linearEquiv_and_algHom k he hcomm V
  refine ⟨ω, hω, fun ω' hω' ↦ AlgHom.ext fun b ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : sphericalSubmodule k e V)
  have hsub : (ω' b - ω b) • v₀ = 0 := by rw [sub_smul, ← hω' b v₀, ← hω b v₀, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)

/-- The unique spherical eigencharacter `he.Corner →ₐ[k] k` attached to a simple left `A`-module
`V` with nontrivial `e`-spherical subspace over an algebraically closed field `k`. -/
noncomputable def sphericalChar (he : IsIdempotentElem e)
    [Algebra.FiniteType k he.Corner] (hcomm : ∀ a b : he.Corner, a * b = b * a)
    (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] [Nontrivial (sphericalSubmodule k e V)] : he.Corner →ₐ[k] k :=
  (existsUnique_sphericalChar k he hcomm V).choose

/-- Eigenvalue action of the spherical eigencharacter `IsIdempotentElem.sphericalChar` on the
`e`-spherical submodule. -/
@[simp, grind =]
theorem sphericalChar_smul {he : IsIdempotentElem e} [Algebra.FiniteType k he.Corner]
    (hcomm : ∀ a b : he.Corner, a * b = b * a)
    (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] [Nontrivial (sphericalSubmodule k e V)]
    (b : he.Corner) (v : sphericalSubmodule k e V) :
    b • v = sphericalChar k he hcomm V b • v :=
  (existsUnique_sphericalChar k he hcomm V).choose_spec.1 b v

/-- Uniqueness characterization of `sphericalChar`. -/
theorem eq_sphericalChar_of_smul_eq {he : IsIdempotentElem e} [Algebra.FiniteType k he.Corner]
    (hcomm : ∀ a b : he.Corner, a * b = b * a)
    {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] [Nontrivial (sphericalSubmodule k e V)] {ω : he.Corner →ₐ[k] k}
    (hω : ∀ (b : he.Corner) (v : sphericalSubmodule k e V), b • v = ω b • v) :
    ω = sphericalChar k he hcomm V :=
  (existsUnique_sphericalChar k he hcomm V).choose_spec.2 ω hω

/-- Surjectivity of `sphericalChar`: every `k`-algebra homomorphism `ω : he.Corner →ₐ[k] k` arises
as the spherical eigencharacter of
`he.sphericalSimpleQuotient (RingHom.ker ω)`. -/
@[simp]
theorem sphericalChar_sphericalSimpleQuotient_ker (he : IsIdempotentElem e)
    [Algebra.FiniteType k he.Corner] (hcomm : ∀ a b : he.Corner, a * b = b * a)
    (ω : he.Corner →ₐ[k] k) :
    sphericalChar k he hcomm
      (he.sphericalSimpleQuotient (RingHom.ker ω)) = ω := by
  symm; refine eq_sphericalChar_of_smul_eq k hcomm fun b v ↦ ?_
  set eqv := he.sphericalSimpleQuotientEquiv k (RingHom.ker ω)
  obtain ⟨⟨c⟩, rfl⟩ := eqv.surjective v
  have hker : b - algebraMap k he.Corner (ω b) ∈ RingHom.ker ω := by
    rw [RingHom.mem_ker]; change ω (b - algebraMap k he.Corner (ω b)) = 0
    rw [map_sub, ω.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hquot : (Submodule.Quotient.mk (b * c) :
      he.Corner ⧸ RingHom.ker ω) = ω b • Submodule.Quotient.mk c := by
    rw [← algebraMap_smul he.Corner (ω b) (Submodule.Quotient.mk c), ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Submodule.Quotient.eq]
    have hmul : b * c - algebraMap k he.Corner (ω b) * c =
        c * (b - algebraMap k he.Corner (ω b)) := by
      rw [mul_sub, hcomm b c, hcomm (algebraMap k he.Corner (ω b)) c]
    exact hmul ▸ (RingHom.ker ω).mul_mem_left c hker
  calc
    b • eqv (Submodule.Quotient.mk c) = eqv (Submodule.Quotient.mk (b * c)) :=
      (eqv.map_smul b _).symm
    _ = eqv (ω b • Submodule.Quotient.mk c) := by rw [hquot]
    _ = ω b • eqv (Submodule.Quotient.mk c) := by
      rw [← algebraMap_smul he.Corner (ω b), eqv.map_smul, algebraMap_smul]

/-- Over an algebraically closed field `k`, two simple left `A`-modules with nontrivial
`e`-spherical subspaces are isomorphic over `A` iff their spherical eigencharacters agree. -/
theorem nonempty_linearEquiv_iff_sphericalChar_eq {he : IsIdempotentElem e}
    [Algebra.FiniteType k he.Corner] (hcomm : ∀ a b : he.Corner, a * b = b * a)
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁] [Module A V₁] [IsScalarTower k A V₁]
    [AddCommGroup V₂] [Module k V₂] [Module A V₂] [IsScalarTower k A V₂]
    [IsSimpleModule A V₁] [IsSimpleModule A V₂]
    [Nontrivial (sphericalSubmodule k e V₁)] [Nontrivial (sphericalSubmodule k e V₂)] :
    Nonempty (V₁ ≃ₗ[A] V₂) ↔
      sphericalChar k he hcomm V₁ = sphericalChar k he hcomm V₂ := by
  rw [nonempty_linearEquiv_iff_sphericalSubmodule (R := k) (he := he)]
  refine ⟨fun ⟨φ⟩ ↦ eq_sphericalChar_of_smul_eq k hcomm fun b v₂ ↦ ?_, fun hω ↦ ?_⟩
  · obtain ⟨v₁, rfl⟩ := φ.surjective v₂
    rw [← φ.map_smul, sphericalChar_smul k hcomm V₁, ← algebraMap_smul he.Corner,
      φ.map_smul, algebraMap_smul]
  · obtain ⟨⟨e₁⟩, -⟩ := exists_linearEquiv_and_algHom k he hcomm V₁
    obtain ⟨⟨e₂⟩, -⟩ := exists_linearEquiv_and_algHom k he hcomm V₂
    set ψ : sphericalSubmodule k e V₁ ≃ₗ[k] sphericalSubmodule k e V₂ := e₁.trans e₂.symm
    refine ⟨{ ψ with
      map_smul' := fun b v ↦ by
        change ψ (b • v) = b • ψ v
        rw [sphericalChar_smul k hcomm V₁ b v, sphericalChar_smul k hcomm V₂ b (ψ v),
          hω, ψ.map_smul] }⟩
end AlgClosed

/-- Nontrivial witness on `Matrix (Fin 2) (Fin 2) ℚ` with idempotent `E_{00} = Matrix.single 0 0 1`:
`sphericalSubmodule ℚ E_{00} (Matrix (Fin 2) (Fin 2) ℚ)` is nontrivial and proper, and `L(ker ω)`
is a simple left `Matrix (Fin 2) (Fin 2) ℚ`-module with nontrivial spherical submodule. -/
theorem exists_matrix_fin_two_spherical_witness :
    ∃ (e : Matrix (Fin 2) (Fin 2) ℚ) (he : IsIdempotentElem e) (𝔪 : Ideal he.Corner),
      𝔪.IsMaximal ∧
      (∃ a : Matrix (Fin 2) (Fin 2) ℚ, a ≠ 0 ∧
        a ∈ sphericalSubmodule ℚ e (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      (∃ b : Matrix (Fin 2) (Fin 2) ℚ,
        b ∉ sphericalSubmodule ℚ e (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      IsSimpleModule (Matrix (Fin 2) (Fin 2) ℚ) (he.sphericalSimpleQuotient 𝔪) ∧
      Nontrivial (sphericalSubmodule ℚ e (he.sphericalSimpleQuotient 𝔪)) := by
  let e : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  have he : IsIdempotentElem e := by rw [IsIdempotentElem, Matrix.single_mul_single_same, mul_one]
  let ω : he.Corner →ₐ[ℚ] ℚ :=
    { toFun b := b.1 0 0, map_one' := by change e 0 0 = 1; simp [e],
      map_mul' := fun x y ↦ by
        have h1 : x.1 0 1 = 0 := by
          have := congrFun (congrFun (he.corner_val_mul x) 0) 1
          simpa [e, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
        change (x.1 * y.1) 0 0 = x.1 0 0 * y.1 0 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, h1, zero_mul, add_zero],
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun r ↦ by change (r • e) 0 0 = r; simp [e] }
  have hmax : (RingHom.ker ω).IsMaximal := instIsMaximalKerOfAlgHom (he := he) ω
  refine ⟨e, he, RingHom.ker ω, hmax, ?_, ?_, inferInstance, inferInstance⟩
  · exact ⟨e, fun h0 ↦ one_ne_zero (by simpa [e] using congrFun (congrFun h0 0) 0 : (1 : ℚ) = 0),
      by rw [mem_sphericalSubmodule_iff, smul_eq_mul]; exact he.eq⟩
  · refine ⟨Matrix.single 1 0 1, fun h ↦ ?_⟩
    rw [mem_sphericalSubmodule_iff, smul_eq_mul] at h
    have h10 := congrFun (congrFun h 1) 0
    have hlhs : (e * Matrix.single (1 : Fin 2) 0 (1 : ℚ)) 1 0 = 0 := by simp [e, Matrix.mul_apply]
    exact zero_ne_one (hlhs.symm.trans (h10.trans (by simp)))
end IsIdempotentElem
