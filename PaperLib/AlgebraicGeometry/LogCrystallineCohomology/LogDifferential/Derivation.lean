module

public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.LogStructure.BoundaryChart
public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.LogStructure.KatoLog

/-!
# Relative Logarithmic Derivations and Logification Invariance

Kato's relative logarithmic derivations `(D, dlog)` over commutative rings and monoids,
functoriality of Kato logification, `B`-module structure and pushforward/pullback calculus,
comparison with ordinary derivations on trivial logarithmic structures, and Kato logification
invariance.

## Main declarations

- `MonoidHom.Logification.map`: functorial pushforward `α₀.Logification →* β.Logification`.
- `LogDerivation`, `LogDerivation.ext`, `LogDerivation.map_preLog`, `LogDerivation.map_base`,
  `LogDerivation.dlog_mul`, `LogDerivation.dlog_pow`, `LogDerivation.map_pow`,
  `LogDerivation.dlog_units_inv`, `LogDerivation.dlog_eq_of_eq_unit`: relative logarithmic
  derivations `(D, dlog)` and their basic calculus.
- `LogDerivation.compLinearMap`, `LogDerivation.comap`: covariant `B`-linear pushforward and
  contravariant pullback of relative logarithmic derivations.
- `LogDerivation.trivialLogEquiv`, `LogDerivation.logificationEquiv`: comparison with ordinary
  `Derivation A B E` on trivial logarithmic structures and invariance under Kato logification.
-/

public section

namespace MonoidHom
section LogificationFunctoriality
variable {M₀ M N R₀ R S : Type*} [CommMonoid M₀] [CommMonoid M] [CommMonoid N]
  [CommMonoid R₀] [CommMonoid R] [CommMonoid S]

/-- Functorial pushforward `α₀.Logification →* β.Logification` for `β.comp f₀ = φ.comp α₀`. -/
def Logification.map {α₀ : M₀ →* R₀} {β : M →* R} (φ : R₀ →* R) (f₀ : M₀ →* M)
    (h : β.comp f₀ = φ.comp α₀) : α₀.Logification →* β.Logification :=
  α₀.logifyCon.lift ((β.toLogification.comp f₀).comp (.fst M₀ R₀ˣ) *
      (β.unitsToLogification.comp (Units.map φ)).comp (.snd M₀ R₀ˣ))
    fun x y ⟨h₁, h₂, hu₁, hu₂, hm, hr⟩ ↦ by
      change β.toLogification (f₀ x.1) * β.unitsToLogification (Units.map φ x.2) =
        β.toLogification (f₀ y.1) * β.unitsToLogification (Units.map φ y.2)
      rw [β.toLogification_mul_unitsToLogification, β.toLogification_mul_unitsToLogification]
      have hbf : ∀ m₀, β (f₀ m₀) = φ (α₀ m₀) := DFunLike.congr_fun h
      refine β.logifyCon.eq.mpr ⟨f₀ h₁, f₀ h₂, (hbf h₁).symm ▸ hu₁.map φ,
        (hbf h₂).symm ▸ hu₂.map φ, by simpa [← map_mul] using congrArg f₀ hm, ?_⟩
      change φ x.2 * β (f₀ h₂) = φ y.2 * β (f₀ h₁); rw [hbf, hbf, ← map_mul, hr, map_mul]

/-- Evaluating `MonoidHom.Logification.map φ f₀ h` at `α₀.toLogification m₀` yields
`β.toLogification (f₀ m₀)`. -/
@[simp, grind =] theorem Logification.map_toLogification {α₀ : M₀ →* R₀} {β : M →* R}
    (φ : R₀ →* R) (f₀ : M₀ →* M) (h : β.comp f₀ = φ.comp α₀) (m₀ : M₀) :
    Logification.map φ f₀ h (α₀.toLogification m₀) = β.toLogification (f₀ m₀) := by
  change β.toLogification (f₀ m₀) * β.unitsToLogification (Units.map φ 1) = _; simp

/-- Evaluating `MonoidHom.Logification.map φ f₀ h` at `α₀.unitsToLogification u₀` yields
`β.unitsToLogification (Units.map φ u₀)`. -/
@[simp, grind =] theorem Logification.map_unitsToLogification {α₀ : M₀ →* R₀} {β : M →* R}
    (φ : R₀ →* R) (f₀ : M₀ →* M) (h : β.comp f₀ = φ.comp α₀) (u₀ : R₀ˣ) :
    Logification.map φ f₀ h (α₀.unitsToLogification u₀) =
      β.unitsToLogification (Units.map φ u₀) := by
  change β.toLogification (f₀ 1) * β.unitsToLogification (Units.map φ u₀) = _; simp

/-- Compatibility of `MonoidHom.Logification.map φ f₀ h` with `α₀.logify` and `β.logify`. -/
@[simp] theorem Logification.logify_comp_map {α₀ : M₀ →* R₀} {β : M →* R} (φ : R₀ →* R)
    (f₀ : M₀ →* M) (h : β.comp f₀ = φ.comp α₀) :
    β.logify.comp (Logification.map φ f₀ h) = φ.comp α₀.logify :=
  Logification.hom_ext (by ext m₀; simpa using DFunLike.congr_fun h m₀) (by ext; simp)

/-- `MonoidHom.Logification.map` sends the identity morphism on `α` to `MonoidHom.id`. -/
@[simp] theorem Logification.map_id (α : M →* R) :
    Logification.map (.id R) (.id M) rfl = .id α.Logification :=
  Logification.hom_ext (by ext; simp) (by ext; simp)

/-- `MonoidHom.Logification.map` preserves composition of compatible pre-logarithmic morphisms. -/
theorem Logification.map_comp {α₀ : M₀ →* R₀} {β : M →* R} {γ : N →* S} (ψ : R →* S)
    (φ : R₀ →* R) (g : M →* N) (f₀ : M₀ →* M) (h₁ : β.comp f₀ = φ.comp α₀)
    (h₂ : γ.comp g = ψ.comp β) : Logification.map (ψ.comp φ) (g.comp f₀)
      (by rw [← comp_assoc, h₂, comp_assoc, h₁, ← comp_assoc]) =
    (Logification.map ψ g h₂).comp (Logification.map φ f₀ h₁) :=
  Logification.hom_ext (by ext; simp) (by ext; simp [Units.map_comp])
end LogificationFunctoriality
end MonoidHom

/-- A *relative logarithmic derivation* of `(B, M, β)` over `(A, M₀, f₀)` into `E` pairs an
`A`-derivation `toDerivation : Derivation A B E` with `dlog : Additive M →+ E` satisfying
`toDerivation (β m) = β m • dlog m` (`m : M`) and `dlog (f₀ m₀) = 0` (`m₀ : M₀`). -/
structure LogDerivation (A B : Type*) {M₀ M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommMonoid M₀] [CommMonoid M] (β : M →* B) (f₀ : M₀ →* M) (E : Type*)
    [AddCommGroup E] [Module A E] [Module B E] where
  /-- The underlying `A`-derivation `B → E`. -/
  toDerivation : Derivation A B E
  /-- The logarithmic differential homomorphism `(M, *) → (E, +)` on `Additive M`. -/
  dlog : Additive M →+ E
  /-- Logarithmic Leibniz compatibility `D (β m) = β m • dlog m` for all `m : M`. -/
  map_preLog' : ∀ m : M, toDerivation (β m) = β m • dlog (Additive.ofMul m)
  /-- Vanishing of `dlog` along the base monoid homomorphism `f₀ : M₀ →* M`. -/
  map_base' : ∀ m₀ : M₀, dlog (Additive.ofMul (f₀ m₀)) = 0

namespace LogDerivation
section Basic
variable {A B M₀ M E E' E'' : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [CommMonoid M₀] [CommMonoid M] {β : M →* B} {f₀ : M₀ →* M}
  [AddCommGroup E] [Module A E] [Module B E] [AddCommGroup E'] [Module A E'] [Module B E']
  [AddCommGroup E''] [Module A E''] [Module B E'']

/-- Extensionality for `LogDerivation` by values on `B` and `M`. -/
@[ext] theorem ext {D₁ D₂ : LogDerivation A B β f₀ E}
    (hD : ∀ b, D₁.toDerivation b = D₂.toDerivation b)
    (hdlog : ∀ m, D₁.dlog (Additive.ofMul m) = D₂.dlog (Additive.ofMul m)) : D₁ = D₂ := by
  cases D₁; cases D₂; congr 1; exacts [Derivation.ext hD, AddMonoidHom.ext fun _ ↦ hdlog _]

/-- Logarithmic Leibniz compatibility:
`D.toDerivation (β m) = β m • D.dlog (Additive.ofMul m)`. -/
@[simp, grind =] theorem map_preLog (D : LogDerivation A B β f₀ E) (m : M) :
    D.toDerivation (β m) = β m • D.dlog (Additive.ofMul m) := D.map_preLog' m

/-- `D.dlog` vanishes on the image of `f₀ : M₀ →* M`. -/
@[simp, grind =] theorem map_base (D : LogDerivation A B β f₀ E) (m₀ : M₀) :
    D.dlog (Additive.ofMul (f₀ m₀)) = 0 := D.map_base' m₀

/-- `LogDerivation.dlog` converts monoid multiplication in `M` into addition in `E`. -/
theorem dlog_mul (D : LogDerivation A B β f₀ E) (m₁ m₂ : M) : D.dlog (Additive.ofMul (m₁ * m₂)) =
    D.dlog (Additive.ofMul m₁) + D.dlog (Additive.ofMul m₂) := by rw [ofMul_mul, map_add]

/-- `LogDerivation.dlog` converts natural-number powers in `M` into `ℕ`-multiples in `E`. -/
theorem dlog_pow (D : LogDerivation A B β f₀ E) (m : M) (n : ℕ) :
    D.dlog (Additive.ofMul (m ^ n)) = n • D.dlog (Additive.ofMul m) := by rw [ofMul_pow, map_nsmul]

/-- Evaluating `toDerivation` on `β m ^ n` yields `n • (β m ^ n • dlog m)` for all `n : ℕ`. -/
theorem map_pow (D : LogDerivation A B β f₀ E) (m : M) (n : ℕ) :
    D.toDerivation (β m ^ n) = n • (β m ^ n • D.dlog (Additive.ofMul m)) := by
  rw [← _root_.map_pow β m n, D.map_preLog, D.dlog_pow, _root_.map_pow β m n, smul_comm]

/-- `LogDerivation.dlog` sends unit inverses `u⁻¹` to negations `-D.dlog (Additive.ofMul u)`. -/
@[simp, grind =] theorem dlog_units_inv (D : LogDerivation A B β f₀ E) (u : Mˣ) :
    D.dlog (Additive.ofMul (↑u⁻¹ : M)) = -D.dlog (Additive.ofMul (u : M)) :=
  eq_neg_of_add_eq_zero_left (by rw [← D.dlog_mul, u.inv_mul, ofMul_one, map_zero])

/-- Whenever `β m` equals a unit `(u : B)` in `B`, `D.dlog m = u⁻¹ • D.toDerivation u`. -/
theorem dlog_eq_of_eq_unit (D : LogDerivation A B β f₀ E) {m : M} {u : Bˣ} (hu : β m = u) :
    D.dlog (Additive.ofMul m) = (u⁻¹ : Bˣ) • D.toDerivation (u : B) := by
  have hpre := D.map_preLog m; rw [hu] at hpre
  rw [show D.dlog (Additive.ofMul m) = ((↑u⁻¹ : B) * (u : B)) • D.dlog (Additive.ofMul m) by simp,
    mul_smul, ← hpre, Units.smul_def]

/-- Zero relative logarithmic derivation `(0, 0)`. -/
instance instZero : Zero (LogDerivation A B β f₀ E) := ⟨⟨0, 0, fun _ ↦ by simp, fun _ ↦ rfl⟩⟩

/-- `LogDerivation A B β f₀ E` is inhabited by `0`. -/
instance instInhabited : Inhabited (LogDerivation A B β f₀ E) := ⟨0⟩

/-- Pointwise addition of relative logarithmic derivations. -/
instance instAdd : Add (LogDerivation A B β f₀ E) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toDerivation + D₂.toDerivation, D₁.dlog + D₂.dlog,
    fun _ ↦ by simp [smul_add], fun _ ↦ by simp⟩⟩

/-- Pointwise negation of a relative logarithmic derivation. -/
instance instNeg : Neg (LogDerivation A B β f₀ E) :=
  ⟨fun D ↦ ⟨-D.toDerivation, -D.dlog, fun m ↦ by
    change -D.toDerivation (β m) = _; rw [D.map_preLog]; exact (smul_neg _ _).symm,
    fun _ ↦ by simp⟩⟩

/-- Pointwise subtraction of relative logarithmic derivations. -/
instance instSub : Sub (LogDerivation A B β f₀ E) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toDerivation - D₂.toDerivation, D₁.dlog - D₂.dlog, fun m ↦ by
    change D₁.toDerivation (β m) - D₂.toDerivation (β m) = _
    rw [D₁.map_preLog, D₂.map_preLog]; exact (smul_sub _ _ _).symm, fun _ ↦ by simp⟩⟩

/-- Pointwise scalar action on `LogDerivation A B β f₀ E`. -/
instance instSMul {S : Type*} [Monoid S] [DistribMulAction S E] [SMulCommClass A S E]
    [SMulCommClass S B E] : SMul S (LogDerivation A B β f₀ E) :=
  ⟨fun s D ↦ ⟨s • D.toDerivation, s • D.dlog, fun m ↦ by
    change s • D.toDerivation (β m) = _; rw [D.map_preLog]; exact smul_comm _ _ _, fun _ ↦ by simp⟩⟩

/-- The underlying `A`-derivation of `0 : LogDerivation A B β f₀ E` is `0`. -/
@[simp, grind =] theorem zero_toDerivation :
    (0 : LogDerivation A B β f₀ E).toDerivation = 0 := by rfl

/-- The logarithmic differential of `0 : LogDerivation A B β f₀ E` is `0`. -/
@[simp, grind =] theorem zero_dlog : (0 : LogDerivation A B β f₀ E).dlog = 0 := by rfl

/-- The underlying `A`-derivation of `D₁ + D₂` is `D₁.toDerivation + D₂.toDerivation`. -/
@[simp, grind =] theorem add_toDerivation (D₁ D₂ : LogDerivation A B β f₀ E) :
    (D₁ + D₂).toDerivation = D₁.toDerivation + D₂.toDerivation := by rfl

/-- The logarithmic differential of `D₁ + D₂` is `D₁.dlog + D₂.dlog`. -/
@[simp, grind =] theorem add_dlog (D₁ D₂ : LogDerivation A B β f₀ E) :
    (D₁ + D₂).dlog = D₁.dlog + D₂.dlog := by rfl

/-- The underlying `A`-derivation of `-D` is `-D.toDerivation`. -/
@[simp, grind =] theorem neg_toDerivation (D : LogDerivation A B β f₀ E) :
    (-D).toDerivation = -D.toDerivation := by rfl

/-- The logarithmic differential of `-D` is `-D.dlog`. -/
@[simp, grind =] theorem neg_dlog (D : LogDerivation A B β f₀ E) : (-D).dlog = -D.dlog := by rfl

/-- The underlying `A`-derivation of `D₁ - D₂` is `D₁.toDerivation - D₂.toDerivation`. -/
@[simp, grind =] theorem sub_toDerivation (D₁ D₂ : LogDerivation A B β f₀ E) :
    (D₁ - D₂).toDerivation = D₁.toDerivation - D₂.toDerivation := by rfl

/-- The logarithmic differential of `D₁ - D₂` is `D₁.dlog - D₂.dlog`. -/
@[simp, grind =] theorem sub_dlog (D₁ D₂ : LogDerivation A B β f₀ E) :
    (D₁ - D₂).dlog = D₁.dlog - D₂.dlog := by rfl

/-- The underlying `A`-derivation of `s • D` is `s • D.toDerivation`. -/
@[simp, grind =] theorem smul_toDerivation {S : Type*} [Monoid S] [DistribMulAction S E]
    [SMulCommClass A S E] [SMulCommClass S B E] (s : S) (D : LogDerivation A B β f₀ E) :
    (s • D).toDerivation = s • D.toDerivation := by rfl

/-- The logarithmic differential of `s • D` is `s • D.dlog`. -/
@[simp, grind =] theorem smul_dlog {S : Type*} [Monoid S] [DistribMulAction S E]
    [SMulCommClass A S E] [SMulCommClass S B E] (s : S) (D : LogDerivation A B β f₀ E) :
    (s • D).dlog = s • D.dlog := by rfl

/-- Additive commutative group structure on `LogDerivation A B β f₀ E`. -/
instance instAddCommGroup : AddCommGroup (LogDerivation A B β f₀ E) :=
  Function.Injective.addCommGroup (fun D ↦ (D.toDerivation, D.dlog))
    (fun _ _ h ↦ ext (Derivation.ext_iff.mp (Prod.mk.inj h).1)
      fun _ ↦ DFunLike.congr_fun (Prod.mk.inj h).2 _)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `LogDerivation A B β f₀ E`. -/
instance instModule {S : Type*} [Semiring S] [Module S E] [SMulCommClass A S E]
    [SMulCommClass S B E] : Module S (LogDerivation A B β f₀ E) :=
  Function.Injective.module S ⟨⟨fun D ↦ (D.toDerivation, D.dlog), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ ext (Derivation.ext_iff.mp (Prod.mk.inj h).1)
      fun _ ↦ DFunLike.congr_fun (Prod.mk.inj h).2 _) (fun _ _ ↦ rfl)

/-- Canonical `B`-module structure on `LogDerivation A B β f₀ E` under `[IsScalarTower A B E]`. -/
instance instModuleBase [IsScalarTower A B E] : Module B (LogDerivation A B β f₀ E) := inferInstance

/-- Canonical `A`-`B` scalar tower on `LogDerivation A B β f₀ E` under `[IsScalarTower A B E]`. -/
instance instIsScalarTowerBase [IsScalarTower A B E] :
    IsScalarTower A B (LogDerivation A B β f₀ E) := ⟨fun _ _ _ ↦ by ext <;> simp [smul_assoc]⟩

/-- Covariant `B`-linear pushforward of relative logarithmic derivations along `h : E →ₗ[B] E'`. -/
def compLinearMap [IsScalarTower A B E] [IsScalarTower A B E'] (h : E →ₗ[B] E') :
    LogDerivation A B β f₀ E →ₗ[B] LogDerivation A B β f₀ E' where
  toFun D := ⟨h.compDer D.toDerivation, h.toAddMonoidHom.comp D.dlog, fun m ↦ by
    change h (D.toDerivation (β m)) = β m • h (D.dlog (Additive.ofMul m))
    rw [D.map_preLog, h.map_smul], fun _ ↦ by simp⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The underlying `A`-derivation of `compLinearMap h D` is `h.compDer D.toDerivation`. -/
@[simp, grind =] theorem compLinearMap_toDerivation [IsScalarTower A B E] [IsScalarTower A B E']
    (h : E →ₗ[B] E') (D : LogDerivation A B β f₀ E) :
    (compLinearMap h D).toDerivation = h.compDer D.toDerivation := by rfl

/-- The logarithmic differential of `compLinearMap h D` is `h.toAddMonoidHom.comp D.dlog`. -/
@[simp, grind =] theorem compLinearMap_dlog [IsScalarTower A B E] [IsScalarTower A B E']
    (h : E →ₗ[B] E') (D : LogDerivation A B β f₀ E) :
    (compLinearMap h D).dlog = h.toAddMonoidHom.comp D.dlog := by rfl

/-- Pushing forward along `LinearMap.id` gives the identity map on `LogDerivation`. -/
@[simp] theorem compLinearMap_id [IsScalarTower A B E] :
    compLinearMap (A := A) (β := β) (f₀ := f₀) (.id : E →ₗ[B] E) = .id :=
  LinearMap.ext fun _ ↦ ext (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Functoriality of `LogDerivation.compLinearMap` under composition of `B`-linear maps. -/
theorem compLinearMap_comp [IsScalarTower A B E] [IsScalarTower A B E'] [IsScalarTower A B E'']
    (h₂ : E' →ₗ[B] E'') (h₁ : E →ₗ[B] E') :
    compLinearMap (A := A) (β := β) (f₀ := f₀) (h₂.comp h₁) =
      (compLinearMap h₂).comp (compLinearMap h₁) :=
  LinearMap.ext fun _ ↦ ext (fun _ ↦ rfl) (fun _ ↦ rfl)

private def unitDlog (d : Derivation A B E) : Additive Bˣ →+ E where
  toFun u := (u.toMul⁻¹ : Bˣ) • d (u.toMul : B)
  map_zero' := by simp
  map_add' u₁ u₂ := by
    change ((u₁.toMul * u₂.toMul)⁻¹ : Bˣ) • d ((u₁.toMul : B) * (u₂.toMul : B)) = _
    rw [d.leibniz, _root_.mul_inv_rev, Units.smul_def, Units.smul_def, Units.smul_def,
      Units.val_mul, smul_add, smul_smul, smul_smul, mul_assoc, u₁.toMul.inv_mul, mul_one,
      mul_right_comm (↑u₂.toMul⁻¹ : B), u₂.toMul.inv_mul, one_mul, add_comm]
end Basic

section Pullback
variable {A A' B C M₀ M₀' M N E : Type*} [CommRing A] [CommRing A'] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A' C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [CommMonoid M₀] [CommMonoid M₀'] [CommMonoid M] [CommMonoid N]
  {β : M →* B} {f₀ : M₀ →* M} {γ : N →* C} {g₀ : M₀' →* N}
  [AddCommGroup E] [Module A E] [Module A' E] [Module B E] [Module C E] [IsScalarTower B C E]

/-- Contravariant pullback of a relative logarithmic derivation along `(A, M₀) → (B, M)` to
`(A', M₀') → (C, N)`. -/
def comap [Algebra A A'] [IsScalarTower A A' C] [IsScalarTower A C E] (u₀ : M₀ →* M₀') (u : M →* N)
    (hγ : ∀ m, γ (u m) = algebraMap B C (β m)) (hu₀ : ∀ m₀, u (f₀ m₀) = g₀ (u₀ m₀))
    (D : LogDerivation A' C γ g₀ E) : LogDerivation A B β f₀ E where
  toDerivation :=
    { toFun := fun b ↦ D.toDerivation (algebraMap B C b)
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun a b ↦ by
        change D.toDerivation (algebraMap B C (a • b)) = a • D.toDerivation (algebraMap B C b)
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B C,
          IsScalarTower.algebraMap_apply A A' C, D.toDerivation.leibniz,
          D.toDerivation.map_algebraMap, smul_zero, add_zero,
          ← IsScalarTower.algebraMap_apply A A' C, IsScalarTower.algebraMap_smul]
      map_one_eq_zero' := by simp
      leibniz' := fun b₁ b₂ ↦ by
        change D.toDerivation (algebraMap B C (b₁ * b₂)) =
          b₁ • D.toDerivation (algebraMap B C b₂) + b₂ • D.toDerivation (algebraMap B C b₁)
        rw [map_mul, D.toDerivation.leibniz, IsScalarTower.algebraMap_smul,
          IsScalarTower.algebraMap_smul] }
  dlog := D.dlog.comp u.toAdditiveRight
  map_preLog' m := by
    change D.toDerivation (algebraMap B C (β m)) = β m • D.dlog (Additive.ofMul (u m))
    rw [← hγ m, D.map_preLog, hγ m, IsScalarTower.algebraMap_smul]
  map_base' m₀ := by change D.dlog (Additive.ofMul (u (f₀ m₀))) = 0; rw [hu₀ m₀, D.map_base]

/-- The underlying derivation of `comap u₀ u hγ hu₀ D` evaluates `b : B` as
`D.toDerivation (algebraMap B C b)`. -/
@[simp, grind =] theorem comap_toDerivation_apply [Algebra A A'] [IsScalarTower A A' C]
    [IsScalarTower A C E] (u₀ : M₀ →* M₀') (u : M →* N) (hγ : ∀ m, γ (u m) = algebraMap B C (β m))
    (hu₀ : ∀ m₀, u (f₀ m₀) = g₀ (u₀ m₀)) (D : LogDerivation A' C γ g₀ E) (b : B) :
    (comap (A := A) (B := B) (β := β) (f₀ := f₀) u₀ u hγ hu₀ D).toDerivation b =
      D.toDerivation (algebraMap B C b) := by rfl

/-- The logarithmic differential of `comap u₀ u hγ hu₀ D` evaluates `m : M` as
`D.dlog (Additive.ofMul (u m))`. -/
@[simp, grind =] theorem comap_dlog_apply [Algebra A A'] [IsScalarTower A A' C]
    [IsScalarTower A C E] (u₀ : M₀ →* M₀') (u : M →* N) (hγ : ∀ m, γ (u m) = algebraMap B C (β m))
    (hu₀ : ∀ m₀, u (f₀ m₀) = g₀ (u₀ m₀)) (D : LogDerivation A' C γ g₀ E) (m : M) :
    (comap (A := A) (B := B) (β := β) (f₀ := f₀) u₀ u hγ hu₀ D).dlog (Additive.ofMul m) =
      D.dlog (Additive.ofMul (u m)) := by rfl
end Pullback

section TowerEquivs
variable {A B M₀ M E : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [CommMonoid M₀] [CommMonoid M] {β : M →* B} {f₀ : M₀ →* M}
  [AddCommGroup E] [Module A E] [Module B E] [IsScalarTower A B E]

/-- **Trivial logarithmic derivation equivalence**: `(B, Bˣ)` over `(A, Aˣ)` vs `Derivation`. -/
def trivialLogEquiv :
    LogDerivation A B (Units.coeHom B) (Units.map (algebraMap A B : A →* B)) E ≃ₗ[B]
      Derivation A B E where
  toFun D := D.toDerivation
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun d := ⟨d, unitDlog d,
    fun u ↦ by
      change d u = (u : B) • ((u⁻¹ : Bˣ) • d u)
      rw [Units.smul_def, smul_smul, u.mul_inv, one_smul],
    fun a ↦ by
      change ((Units.map (algebraMap A B : A →* B) a)⁻¹ : Bˣ) • d (algebraMap A B (a : A)) = 0
      rw [d.map_algebraMap, smul_zero]⟩
  left_inv D := ext (fun _ ↦ rfl) (fun _ ↦ (D.dlog_eq_of_eq_unit rfl).symm)
  right_inv _ := rfl

/-- Forward evaluation of `trivialLogEquiv` forgets `dlog` and returns `D.toDerivation`. -/
@[simp, grind =] theorem trivialLogEquiv_apply
    (D : LogDerivation A B (Units.coeHom B) (Units.map (algebraMap A B : A →* B)) E) :
    trivialLogEquiv D = D.toDerivation := by rfl

/-- The underlying `A`-derivation of `trivialLogEquiv.symm d` is `d`. -/
@[simp, grind =] theorem trivialLogEquiv_symm_toDerivation (d : Derivation A B E) :
    (trivialLogEquiv.symm d :
      LogDerivation A B (Units.coeHom B) (Units.map (algebraMap A B : A →* B)) E).toDerivation =
      d := by rfl

/-- Evaluating the logarithmic differential of `trivialLogEquiv.symm d` at a unit `u : Bˣ`
yields `(u⁻¹ : Bˣ) • d (u : B)`. -/
@[simp, grind =] theorem trivialLogEquiv_symm_dlog (d : Derivation A B E) (u : Bˣ) :
    (trivialLogEquiv.symm d :
      LogDerivation A B (Units.coeHom B) (Units.map (algebraMap A B : A →* B)) E).dlog
        (Additive.ofMul u) = (u⁻¹ : Bˣ) • d (u : B) := by rfl

private def logifyDlog (D : LogDerivation A B β f₀ E) : Additive β.Logification →+ E :=
  (β.logifyCon.lift ((D.dlog.toMultiplicative.comp (.fst M Bˣ)) *
      ((unitDlog D.toDerivation).toMultiplicative.comp (.snd M Bˣ)))
    fun x y ⟨h₁, h₂, hu₁, hu₂, hm, hr⟩ ↦ Multiplicative.toAdd.injective <| by
      change D.dlog (Additive.ofMul x.1) + (x.2⁻¹ : Bˣ) • D.toDerivation x.2 =
        D.dlog (Additive.ofMul y.1) + (y.2⁻¹ : Bˣ) • D.toDerivation y.2
      have hdm : D.dlog (Additive.ofMul x.1) + (hu₁.unit⁻¹ : Bˣ) • D.toDerivation hu₁.unit =
          D.dlog (Additive.ofMul y.1) + (hu₂.unit⁻¹ : Bˣ) • D.toDerivation hu₂.unit := by
        rw [← D.dlog_eq_of_eq_unit hu₁.unit_spec.symm, ← D.dlog_eq_of_eq_unit hu₂.unit_spec.symm,
          ← D.dlog_mul, ← D.dlog_mul, hm]
      have hdu : (x.2⁻¹ : Bˣ) • D.toDerivation x.2 + (hu₂.unit⁻¹ : Bˣ) • D.toDerivation hu₂.unit =
          (y.2⁻¹ : Bˣ) • D.toDerivation y.2 + (hu₁.unit⁻¹ : Bˣ) • D.toDerivation hu₁.unit := by
        change unitDlog D.toDerivation (Additive.ofMul x.2) +
            unitDlog D.toDerivation (Additive.ofMul hu₂.unit) =
          unitDlog D.toDerivation (Additive.ofMul y.2) +
            unitDlog D.toDerivation (Additive.ofMul hu₁.unit)
        rw [← map_add, ← ofMul_mul,
          show x.2 * hu₂.unit = y.2 * hu₁.unit from
            Units.ext (by simpa only [Units.val_mul, IsUnit.unit_spec] using hr),
          ofMul_mul, map_add]
      exact add_right_cancel (b := (hu₁.unit⁻¹ : Bˣ) • D.toDerivation hu₁.unit +
        (hu₂.unit⁻¹ : Bˣ) • D.toDerivation hu₂.unit) (by
        calc (D.dlog (Additive.ofMul x.1) + (x.2⁻¹ : Bˣ) • D.toDerivation x.2) + _
            = (D.dlog (Additive.ofMul x.1) + (hu₁.unit⁻¹ : Bˣ) • D.toDerivation hu₁.unit) +
                ((x.2⁻¹ : Bˣ) • D.toDerivation x.2 +
                  (hu₂.unit⁻¹ : Bˣ) • D.toDerivation hu₂.unit) := by abel
          _ = (D.dlog (Additive.ofMul y.1) + (hu₂.unit⁻¹ : Bˣ) • D.toDerivation hu₂.unit) +
                ((y.2⁻¹ : Bˣ) • D.toDerivation y.2 +
                  (hu₁.unit⁻¹ : Bˣ) • D.toDerivation hu₁.unit) := by rw [hdm, hdu]
          _ = _ := by abel)).toAdditive

omit [IsScalarTower A B E] in
private lemma logifyDlog_to (D : LogDerivation A B β f₀ E) (m : M) :
    logifyDlog D (Additive.ofMul (β.toLogification m)) = D.dlog (Additive.ofMul m) := by
  change D.dlog (Additive.ofMul m) + (1⁻¹ : Bˣ) • D.toDerivation ((1 : Bˣ) : B) = _; simp

omit [IsScalarTower A B E] in
private lemma logifyDlog_units (D : LogDerivation A B β f₀ E) (u : Bˣ) :
    logifyDlog D (Additive.ofMul (β.unitsToLogification u)) = (u⁻¹ : Bˣ) • D.toDerivation u := by
  change D.dlog (Additive.ofMul 1) + (u⁻¹ : Bˣ) • D.toDerivation (u : B) = _; simp

/-- **Logification invariance of logarithmic derivations**: pulling back along `β.toLogification`
defines a `B`-linear isomorphism on relative logarithmic derivations. -/
noncomputable def logificationEquiv {α₀ : M₀ →* A}
    (h : β.comp f₀ = (algebraMap A B : A →* B).comp α₀) :
    LogDerivation A B β.logify (MonoidHom.Logification.map (algebraMap A B : A →* B) f₀ h) E ≃ₗ[
      B] LogDerivation A B β f₀ E where
  toFun := comap α₀.toLogification β.toLogification (fun m ↦ β.logify_toLogification m)
    (fun m₀ ↦ (MonoidHom.Logification.map_toLogification _ f₀ h m₀).symm)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  invFun D := ⟨D.toDerivation, logifyDlog D,
    fun q ↦ by
      obtain ⟨m, u, rfl⟩ := β.exists_rep_logification q
      rw [β.toLogification_mul_unitsToLogification, β.logify_mk', D.toDerivation.leibniz,
        D.map_preLog]
      change β m • D.toDerivation u + (u : B) • (β m • D.dlog (Additive.ofMul m)) =
        (β m * u) • (D.dlog (Additive.ofMul m) + (u⁻¹ : Bˣ) • D.toDerivation u)
      rw [smul_add, Units.smul_def, smul_smul (β m * (u : B)), mul_assoc, u.mul_inv, mul_one,
        smul_smul, mul_comm (u : B) (β m), add_comm],
    fun q₀ ↦ by
      obtain ⟨m₀, u₀, rfl⟩ := α₀.exists_rep_logification q₀
      rw [map_mul, ofMul_mul, map_add, MonoidHom.Logification.map_toLogification,
        MonoidHom.Logification.map_unitsToLogification, logifyDlog_to, D.map_base, logifyDlog_units]
      change (0 : E) + ((Units.map (algebraMap A B : A →* B) u₀)⁻¹ : Bˣ) •
        D.toDerivation (algebraMap A B (u₀ : A)) = 0
      rw [D.toDerivation.map_algebraMap, smul_zero, add_zero]⟩
  left_inv DLog := ext (fun _ ↦ rfl) fun q ↦ by
    obtain ⟨m, u, rfl⟩ := β.exists_rep_logification q
    rw [ofMul_mul, map_add, map_add, logifyDlog_to, logifyDlog_units,
      DLog.dlog_eq_of_eq_unit (β.logify_unitsToLogification u)]; rfl
  right_inv D := ext (fun _ ↦ rfl) (logifyDlog_to D)

/-- The underlying `A`-derivation of `logificationEquiv h DLog` equals `DLog.toDerivation`. -/
@[simp, grind =] theorem logificationEquiv_toDerivation {α₀ : M₀ →* A}
    (h : β.comp f₀ = (algebraMap A B : A →* B).comp α₀) (DLog : LogDerivation A B β.logify
      (MonoidHom.Logification.map (algebraMap A B : A →* B) f₀ h) E) :
    (logificationEquiv (E := E) h DLog).toDerivation = DLog.toDerivation :=
  Derivation.ext fun _ ↦ rfl

/-- Evaluating `(logificationEquiv h DLog).dlog` at `m : M` yields
`DLog.dlog (Additive.ofMul (β.toLogification m))`. -/
@[simp, grind =] theorem logificationEquiv_dlog {α₀ : M₀ →* A}
    (h : β.comp f₀ = (algebraMap A B : A →* B).comp α₀) (DLog : LogDerivation A B β.logify
      (MonoidHom.Logification.map (algebraMap A B : A →* B) f₀ h) E) (m : M) :
    (logificationEquiv (E := E) h DLog).dlog (Additive.ofMul m) =
      DLog.dlog (Additive.ofMul (β.toLogification m)) := by rfl

/-- The underlying `A`-derivation of `(logificationEquiv h).symm D` is `D.toDerivation`. -/
@[simp, grind =] theorem logificationEquiv_symm_toDerivation {α₀ : M₀ →* A}
    (h : β.comp f₀ = (algebraMap A B : A →* B).comp α₀) (D : LogDerivation A B β f₀ E) :
    ((logificationEquiv (E := E) h).symm D).toDerivation = D.toDerivation := by rfl

/-- Evaluating `((logificationEquiv h).symm D).dlog` at `β.toLogification m` recovers
`D.dlog (Additive.ofMul m)`. -/
@[simp, grind =] theorem logificationEquiv_symm_dlog_toLogification {α₀ : M₀ →* A}
    (h : β.comp f₀ = (algebraMap A B : A →* B).comp α₀) (D : LogDerivation A B β f₀ E) (m : M) :
    ((logificationEquiv (E := E) h).symm D).dlog (Additive.ofMul (β.toLogification m)) =
      D.dlog (Additive.ofMul m) := logifyDlog_to D m

/-- Evaluating `((logificationEquiv h).symm D).dlog` at `β.unitsToLogification u` yields
`(u⁻¹ : Bˣ) • D.toDerivation (u : B)`. -/
@[simp, grind =] theorem logificationEquiv_symm_dlog_unitsToLogification {α₀ : M₀ →* A}
    (h : β.comp f₀ = (algebraMap A B : A →* B).comp α₀) (D : LogDerivation A B β f₀ E) (u : Bˣ) :
    ((logificationEquiv (E := E) h).symm D).dlog (Additive.ofMul (β.unitsToLogification u)) =
      (u⁻¹ : Bˣ) • D.toDerivation (u : B) := logifyDlog_units D u
end TowerEquivs
end LogDerivation
