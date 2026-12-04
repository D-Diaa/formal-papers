module

public import PaperLib.AlgebraicGeometry.Modules.Connection.Basic

/-!
# Higgs Fields, Bundled Higgs Modules, `p`-Curvature Higgs Modules, and Algebraic Witnesses

Let `A` be a commutative ring, let `Ω` be an `A`-module of coefficients, and let `E` be an
`A`-module. A Higgs field `θ : Ω →ₗ[A] Module.End A E` is an `A`-linear family of pairwise
commuting endomorphisms (`θ ∧ θ = 0`). Bundled as `AlgebraicGeometry.HiggsModule A Ω E`, Higgs
modules admit contravariant pullback `comap`, transport along `A`-linear equivalences
`ofLinearEquiv`, nilpotence levels `HasNilpotenceLevel N`, nilpotence `IsNilpotentHiggs`, and
canonical Jordan/identity models. For any integrable algebraic `R`-connection in prime
characteristic `p`, Katz's `p`-curvature operators assemble into coordinate and single-derivation
`HiggsModule`s. This module also provides `[Nontrivial]` algebraic separation witnesses for
`IsHiggsField`, `IsNilpotentHiggs`, and `ModuleConnection.IsIntegrable`.

## Main declarations

* `AlgebraicGeometry.IsHiggsField`, `AlgebraicGeometry.isHiggsField_iff_lie_eq_zero`,
  `AlgebraicGeometry.HiggsModule`, `AlgebraicGeometry.HiggsModule.equivSubtype`,
  `AlgebraicGeometry.HiggsModule.comap`, `AlgebraicGeometry.HiggsModule.ofLinearEquiv`,
  `AlgebraicGeometry.HiggsModule.HasNilpotenceLevel`,
  `AlgebraicGeometry.HiggsModule.IsNilpotentHiggs`: Higgs fields, bundled Higgs modules,
  functoriality, and nilpotence levels.
* `AlgebraicGeometry.HiggsModule.jordanHiggsModule`,
  `AlgebraicGeometry.HiggsModule.idHiggsModule`,
  `AlgebraicGeometry.ModuleConnection.pCurvatureCoordHiggsModule`,
  `AlgebraicGeometry.ModuleConnection.pCurvatureSingleHiggsModule`: canonical Jordan and identity
  Higgs models and integrable `p`-curvature Higgs modules.
* `AlgebraicGeometry.exists_isHiggsField`, `AlgebraicGeometry.exists_not_isHiggsField`,
  `AlgebraicGeometry.ModuleConnection.nonIntegrableMvPolyConnection`,
  `AlgebraicGeometry.ModuleConnection.not_isIntegrable_nonIntegrableMvPolyConnection`: algebraic
  separation witnesses.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### Higgs fields, bundled Higgs modules, nilpotence levels, and `p`-curvature Higgs modules -/

section HiggsModules

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An `A`-linear map `θ : Ω →ₗ[A] Module.End A E` is a Higgs field if all endomorphisms
`θ ω` pairwise commute (`θ ∧ θ = 0`). -/
def IsHiggsField {A Ω E : Type*} [CommRing A] [AddCommGroup Ω] [Module A Ω]
    [AddCommGroup E] [Module A E] (θ : Ω →ₗ[A] Module.End A E) : Prop :=
  ∀ ω₁ ω₂ : Ω, Commute (θ ω₁) (θ ω₂)

/-- Definitional unfolding of `IsHiggsField`. -/
theorem isHiggsField_def {A Ω E : Type*} [CommRing A] [AddCommGroup Ω] [Module A Ω]
    [AddCommGroup E] [Module A E] (θ : Ω →ₗ[A] Module.End A E) :
    IsHiggsField θ = (∀ ω₁ ω₂ : Ω, Commute (θ ω₁) (θ ω₂)) := rfl

/-- Characterization of `IsHiggsField` as pairwise commutativity of the operators `θ ω`. -/
@[grind =] theorem isHiggsField_iff {A Ω E : Type*} [CommRing A] [AddCommGroup Ω] [Module A Ω]
    [AddCommGroup E] [Module A E] (θ : Ω →ₗ[A] Module.End A E) :
    IsHiggsField θ ↔ ∀ ω₁ ω₂ : Ω, Commute (θ ω₁) (θ ω₂) := Iff.rfl

/-- Commutator characterization `∀ ω₁ ω₂, ⁅θ ω₁, θ ω₂⁆ = 0` of `IsHiggsField`. -/
theorem isHiggsField_iff_lie_eq_zero {A Ω E : Type*} [CommRing A] [AddCommGroup Ω]
    [Module A Ω] [AddCommGroup E] [Module A E] (θ : Ω →ₗ[A] Module.End A E) :
    IsHiggsField θ ↔ ∀ ω₁ ω₂ : Ω, ⁅θ ω₁, θ ω₂⁆ = 0 := by
  simp only [isHiggsField_iff, commute_iff_eq, Ring.lie_def, sub_eq_zero]

/-- Bundled `A`-linear Higgs module over `(A, Ω)` on an `A`-module `E`, consisting of an `A`-linear
Higgs field `theta : Ω →ₗ[A] Module.End A E` whose operators pairwise commute. -/
structure HiggsModule (A Ω E : Type*) [CommRing A] [AddCommGroup Ω] [Module A Ω]
    [AddCommGroup E] [Module A E] where
  /-- The underlying `A`-linear Higgs field `Ω →ₗ[A] Module.End A E`. -/
  theta : Ω →ₗ[A] Module.End A E
  /-- Pairwise commutativity `Commute (theta ω₁) (theta ω₂)` for all `ω₁, ω₂ : Ω`. -/
  commute_theta : ∀ ω₁ ω₂ : Ω, Commute (theta ω₁) (theta ω₂)

namespace HiggsModule

section General

variable {A Ω E : Type*} [CommRing A] [AddCommGroup Ω] [Module A Ω] [AddCommGroup E] [Module A E]

/-- Function-like coercion sending `H : HiggsModule A Ω E` and `ω : Ω` to `H.theta ω`. -/
instance instFunLike : FunLike (HiggsModule A Ω E) Ω (Module.End A E) where
  coe H := H.theta
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr; exact DFunLike.coe_injective h

/-- `A`-linear map class instance on `HiggsModule A Ω E`. -/
instance instLinearMapClass : LinearMapClass (HiggsModule A Ω E) A Ω (Module.End A E) where
  map_add H := H.theta.map_add'
  map_smulₛₗ H := H.theta.map_smul'

/-- Extensionality for `HiggsModule`: two Higgs modules are equal if their operators agree on every
coefficient `ω : Ω` and element `e : E`. -/
@[ext] theorem ext {H₁ H₂ : HiggsModule A Ω E}
    (h : ∀ (ω : Ω) (e : E), H₁ ω e = H₂ ω e) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ fun ω ↦ LinearMap.ext (h ω)

/-- Function coercion of a `HiggsModule` constructed via `HiggsModule.mk`. -/
@[simp, grind =] theorem coe_mk (θ : Ω →ₗ[A] Module.End A E) (hcomm) :
    ⇑(⟨θ, hcomm⟩ : HiggsModule A Ω E) = θ := rfl

/-- The underlying `A`-linear field `H.theta` agrees with the `LinearMapClass` coercion of `H`. -/
@[grind =] theorem theta_eq_coe (H : HiggsModule A Ω E) :
    H.theta = (H : Ω →ₗ[A] Module.End A E) := rfl

/-- Pairwise commutativity `Commute (H ω₁) (H ω₂)` of the operators of a `HiggsModule`. -/
theorem commute (H : HiggsModule A Ω E) (ω₁ ω₂ : Ω) : Commute (H ω₁) (H ω₂) :=
  H.commute_theta ω₁ ω₂

/-- Commutator vanishing `⁅H ω₁, H ω₂⁆ = 0` for a `HiggsModule`. -/
@[simp, grind =] theorem lie_apply (H : HiggsModule A Ω E) (ω₁ ω₂ : Ω) :
    ⁅H ω₁, H ω₂⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]; exact H.commute ω₁ ω₂

/-- The underlying linear map `H.theta` of any `HiggsModule` satisfies `IsHiggsField`. -/
theorem isHiggsField (H : HiggsModule A Ω E) : IsHiggsField H.theta := H.commute_theta

variable (A Ω E) in
/-- Canonical equivalence between `HiggsModule A Ω E` and `{ θ // IsHiggsField θ }`. -/
def equivSubtype : HiggsModule A Ω E ≃ { θ : Ω →ₗ[A] Module.End A E // IsHiggsField θ } :=
  ⟨fun H ↦ ⟨H.theta, H.isHiggsField⟩, fun s ↦ ⟨s.1, s.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Underlying linear map of `HiggsModule.equivSubtype A Ω E H`. -/
@[simp, grind =] theorem equivSubtype_apply_coe (H : HiggsModule A Ω E) :
    (equivSubtype A Ω E H : Ω →ₗ[A] Module.End A E) = H.theta := rfl

/-- Evaluation of `(HiggsModule.equivSubtype A Ω E).symm` on a coefficient `ω : Ω`. -/
@[simp, grind =] theorem equivSubtype_symm_apply
    (s : { θ : Ω →ₗ[A] Module.End A E // IsHiggsField θ }) (ω : Ω) :
    (equivSubtype A Ω E).symm s ω = s.1 ω := rfl

/-- Contravariant pullback of a `HiggsModule` along `g : Ω' →ₗ[A] Ω` on coefficients. -/
def comap {Ω' : Type*} [AddCommGroup Ω'] [Module A Ω'] (g : Ω' →ₗ[A] Ω)
    (H : HiggsModule A Ω E) : HiggsModule A Ω' E :=
  ⟨H.theta.comp g, fun ω₁ ω₂ ↦ H.commute (g ω₁) (g ω₂)⟩

/-- Evaluation of the pulled-back Higgs module `H.comap g` on a coefficient `ω' : Ω'`. -/
@[simp, grind =] theorem comap_apply {Ω' : Type*} [AddCommGroup Ω'] [Module A Ω']
    (g : Ω' →ₗ[A] Ω) (H : HiggsModule A Ω E) (ω' : Ω') : H.comap g ω' = H (g ω') := rfl

/-- Pullback of a `HiggsModule` along `LinearMap.id` is the identity. -/
@[simp, grind =] theorem comap_id (H : HiggsModule A Ω E) : H.comap LinearMap.id = H := by
  ext ω e; rfl

/-- Contravariant functoriality of `HiggsModule.comap` under composition of `A`-linear maps. -/
theorem comap_comp {Ω' Ω'' : Type*} [AddCommGroup Ω'] [Module A Ω']
    [AddCommGroup Ω''] [Module A Ω''] (g₂ : Ω'' →ₗ[A] Ω') (g₁ : Ω' →ₗ[A] Ω)
    (H : HiggsModule A Ω E) : H.comap (g₁.comp g₂) = (H.comap g₁).comap g₂ := by
  ext ω'' e; rfl

/-- Transport a `HiggsModule A Ω E` along an `A`-linear module equivalence `e : E ≃ₗ[A] E'`. -/
def ofLinearEquiv {E' : Type*} [AddCommGroup E'] [Module A E'] (H : HiggsModule A Ω E)
    (e : E ≃ₗ[A] E') : HiggsModule A Ω E' where
  theta := {
    toFun := fun ω ↦ e.toLinearMap ∘ₗ H ω ∘ₗ e.symm.toLinearMap
    map_add' := fun ω₁ ω₂ ↦ LinearMap.ext fun x ↦ by simp
    map_smul' := fun a ω ↦ LinearMap.ext fun x ↦ by simp }
  commute_theta ω₁ ω₂ := by
    rw [commute_iff_eq]
    refine LinearMap.ext fun x ↦ ?_
    have hc := LinearMap.congr_fun (H.commute ω₁ ω₂).eq (e.symm x)
    simp only [_root_.mul_apply_eq_comp] at hc; simp [hc]

/-- Evaluation of `HiggsModule.ofLinearEquiv` by conjugation along `e : E ≃ₗ[A] E'`. -/
@[simp, grind =] theorem ofLinearEquiv_apply {E' : Type*} [AddCommGroup E'] [Module A E']
    (H : HiggsModule A Ω E) (e : E ≃ₗ[A] E') (ω : Ω) (x : E') :
    H.ofLinearEquiv e ω x = e (H ω (e.symm x)) := rfl

/-- Transport of a `HiggsModule` along `LinearEquiv.refl A E` is the identity. -/
@[simp, grind =] theorem ofLinearEquiv_refl (H : HiggsModule A Ω E) :
    H.ofLinearEquiv (LinearEquiv.refl A E) = H := by ext ω e; rfl

/-- Transport of a `HiggsModule` along `e₁.trans e₂` equals iterated transport. -/
theorem ofLinearEquiv_trans {E' E'' : Type*} [AddCommGroup E'] [Module A E']
    [AddCommGroup E''] [Module A E''] (H : HiggsModule A Ω E) (e₁ : E ≃ₗ[A] E')
    (e₂ : E' ≃ₗ[A] E'') :
    H.ofLinearEquiv (e₁.trans e₂) = (H.ofLinearEquiv e₁).ofLinearEquiv e₂ := by
  ext ω x; rfl

/-- A `HiggsModule` has nilpotence level at most `N` (`N : ℕ`) if `(H ω) ^ (N + 1) = 0` in
`Module.End A E` for every `ω : Ω`. -/
def HasNilpotenceLevel (H : HiggsModule A Ω E) (N : ℕ) : Prop := ∀ ω : Ω, H ω ^ (N + 1) = 0

/-- Definitional unfolding of `HiggsModule.HasNilpotenceLevel`. -/
theorem hasNilpotenceLevel_def (H : HiggsModule A Ω E) (N : ℕ) :
    H.HasNilpotenceLevel N = (∀ ω : Ω, H ω ^ (N + 1) = 0) := rfl

/-- Characterization of `HiggsModule.HasNilpotenceLevel` as vanishing of `(N + 1)`-st powers. -/
@[grind =] theorem hasNilpotenceLevel_iff (H : HiggsModule A Ω E) (N : ℕ) :
    H.HasNilpotenceLevel N ↔ ∀ ω : Ω, H ω ^ (N + 1) = 0 := Iff.rfl

/-- Monotonicity of `HiggsModule.HasNilpotenceLevel` in the level bound `N`. -/
theorem HasNilpotenceLevel.mono {H : HiggsModule A Ω E} {N M : ℕ}
    (hN : H.HasNilpotenceLevel N) (hNM : N ≤ M) : H.HasNilpotenceLevel M := fun ω ↦ by
  obtain ⟨k, rfl⟩ : ∃ k, M = N + k := ⟨M - N, (Nat.add_sub_of_le hNM).symm⟩
  rw [Nat.add_right_comm, pow_add, hN ω, zero_mul]

/-- Pullback `HiggsModule.comap` preserves `HasNilpotenceLevel N`. -/
theorem HasNilpotenceLevel.comap {Ω' : Type*} [AddCommGroup Ω'] [Module A Ω']
    (g : Ω' →ₗ[A] Ω) {H : HiggsModule A Ω E} {N : ℕ} (hN : H.HasNilpotenceLevel N) :
    (H.comap g).HasNilpotenceLevel N := fun ω' ↦ hN (g ω')

/-- Transport `HiggsModule.ofLinearEquiv` preserves and reflects `HasNilpotenceLevel N`. -/
@[simp, grind =] theorem hasNilpotenceLevel_ofLinearEquiv_iff {E' : Type*} [AddCommGroup E']
    [Module A E'] (H : HiggsModule A Ω E) (e : E ≃ₗ[A] E') (N : ℕ) :
    (H.ofLinearEquiv e).HasNilpotenceLevel N ↔ H.HasNilpotenceLevel N := by
  have hk : ∀ (k : ℕ) (ω : Ω) (x : E'),
      ((H.ofLinearEquiv e ω) ^ k) x = e (((H ω) ^ k) (e.symm x)) := fun k ↦ by
    induction k with
    | zero => intro ω x; simp
    | succ k ih =>
      intro ω x
      rw [pow_succ', _root_.mul_apply_eq_comp, ofLinearEquiv_apply, ih, e.symm_apply_apply,
        ← _root_.mul_apply_eq_comp, ← pow_succ']
  refine ⟨fun h ω ↦ LinearMap.ext fun y ↦ ?_, fun h ω ↦ LinearMap.ext fun x ↦ ?_⟩
  · have hx := LinearMap.congr_fun (h ω) (e y)
    rw [hk (N + 1) ω (e y), e.symm_apply_apply, LinearMap.zero_apply] at hx
    exact e.injective (hx.trans e.map_zero.symm)
  · rw [hk (N + 1) ω x, h ω, LinearMap.zero_apply, e.map_zero, LinearMap.zero_apply]

/-- A `HiggsModule` is nilpotent if it has nilpotence level at most `N` for some `N : ℕ`. -/
def IsNilpotentHiggs (H : HiggsModule A Ω E) : Prop := ∃ N : ℕ, H.HasNilpotenceLevel N

/-- Definitional unfolding of `HiggsModule.IsNilpotentHiggs`. -/
theorem isNilpotentHiggs_def (H : HiggsModule A Ω E) :
    H.IsNilpotentHiggs = (∃ N : ℕ, H.HasNilpotenceLevel N) := rfl

/-- Characterization of `HiggsModule.IsNilpotentHiggs` as existence of a finite nilpotence level. -/
@[grind =] theorem isNilpotentHiggs_iff (H : HiggsModule A Ω E) :
    H.IsNilpotentHiggs ↔ ∃ N : ℕ, H.HasNilpotenceLevel N := Iff.rfl

/-- Any `HiggsModule` of nilpotence level at most `N` satisfies `IsNilpotentHiggs`. -/
theorem HasNilpotenceLevel.isNilpotentHiggs {H : HiggsModule A Ω E} {N : ℕ}
    (hN : H.HasNilpotenceLevel N) : H.IsNilpotentHiggs := ⟨N, hN⟩

/-- Pullback `HiggsModule.comap` preserves `IsNilpotentHiggs`. -/
theorem IsNilpotentHiggs.comap {Ω' : Type*} [AddCommGroup Ω'] [Module A Ω']
    (g : Ω' →ₗ[A] Ω) {H : HiggsModule A Ω E} (h : H.IsNilpotentHiggs) :
    (H.comap g).IsNilpotentHiggs := by
  obtain ⟨N, hN⟩ := h; exact ⟨N, hN.comap g⟩

/-- Transport `HiggsModule.ofLinearEquiv` preserves and reflects `IsNilpotentHiggs`. -/
@[simp, grind =] theorem isNilpotentHiggs_ofLinearEquiv_iff {E' : Type*} [AddCommGroup E']
    [Module A E'] (H : HiggsModule A Ω E) (e : E ≃ₗ[A] E') :
    (H.ofLinearEquiv e).IsNilpotentHiggs ↔ H.IsNilpotentHiggs :=
  exists_congr fun N ↦ H.hasNilpotenceLevel_ofLinearEquiv_iff e N

end General

section CanonicalModels

variable {A : Type*} [CommRing A]

/-- The rank-`2` nilpotent Jordan Higgs module on `A × A` scaled by `t : A`, acting via
`(a, (x, y)) ↦ (0, a * t * x)`. -/
def jordanHiggsModule (t : A) : HiggsModule A A (A × A) where
  theta := {
    toFun := fun a ↦ {
      toFun := fun xy ↦ (0, a * t * xy.1)
      map_add' := fun xy₁ xy₂ ↦ by ext <;> simp [mul_add]
      map_smul' := fun r xy ↦ by ext <;> simp [smul_eq_mul]; ring }
    map_add' := fun a₁ a₂ ↦ LinearMap.ext fun xy ↦ by ext <;> simp [add_mul]
    map_smul' := fun r a ↦ LinearMap.ext fun xy ↦ by ext <;> simp [smul_eq_mul]; ring }
  commute_theta _ _ := by rw [commute_iff_eq]; exact LinearMap.ext fun xy ↦ by ext <;> simp

/-- Evaluation of `HiggsModule.jordanHiggsModule` on a scalar `a : A` and pair `xy : A × A`. -/
@[simp, grind =] theorem jordanHiggsModule_apply (t a : A) (xy : A × A) :
    jordanHiggsModule t a xy = (0, a * t * xy.1) := rfl

/-- Every `jordanHiggsModule t` has nilpotence level `1`. -/
theorem hasNilpotenceLevel_one_jordanHiggsModule (t : A) :
    (jordanHiggsModule t).HasNilpotenceLevel 1 :=
  fun _ ↦ LinearMap.ext fun xy ↦ by ext <;> simp [pow_two]

/-- Every `jordanHiggsModule t` is nilpotent. -/
theorem isNilpotentHiggs_jordanHiggsModule (t : A) : (jordanHiggsModule t).IsNilpotentHiggs :=
  (hasNilpotenceLevel_one_jordanHiggsModule t).isNilpotentHiggs

/-- Whenever `t ≠ 0`, `jordanHiggsModule t 1` is a nonzero endomorphism of `A × A`. -/
theorem jordanHiggsModule_one_ne_zero {t : A} (ht : t ≠ 0) :
    jordanHiggsModule t 1 ≠ 0 := fun h ↦
  ht (by simpa using congrArg Prod.snd (LinearMap.congr_fun h (1, 0)))

variable (A) in
/-- The rank-`1` multiplication Higgs module `(a, x) ↦ a * x` on `A`. -/
def idHiggsModule : HiggsModule A A A where
  theta := LinearMap.mul A A
  commute_theta a₁ a₂ := by
    rw [commute_iff_eq]
    exact LinearMap.ext fun x ↦ by
      simp only [_root_.mul_apply_eq_comp, LinearMap.mul_apply']; ring

/-- Evaluation of `HiggsModule.idHiggsModule` on scalars `a, x : A`. -/
@[simp, grind =] theorem idHiggsModule_apply (a x : A) : idHiggsModule A a x = a * x := rfl

/-- Over any nontrivial commutative ring `A`, `idHiggsModule A` fails `IsNilpotentHiggs`. -/
theorem not_isNilpotentHiggs_idHiggsModule [Nontrivial A] :
    ¬ (idHiggsModule A).IsNilpotentHiggs := by
  rintro ⟨N, hpow⟩
  have hid : idHiggsModule A 1 = 1 := LinearMap.ext fun x ↦ by simp
  have h1 : ((idHiggsModule A 1 ^ (N + 1)) 1) = 1 := by rw [hid, one_pow, one_apply_eq_self]
  rw [hpow 1, LinearMap.zero_apply] at h1; exact zero_ne_one h1

end CanonicalModels

end HiggsModule

namespace ModuleConnection

variable {R A E I : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
  (p : ℕ) [Fact p.Prime] [CharP A p]

/-- Coordinate `p`-curvature `HiggsModule A (I → A) E` induced by an integrable connection `conn`
along a finite family `D : I → Derivation R A A`, acting by
`ω ↦ ∑ i, ω i • conn.pCurvature p (D i)`. -/
def pCurvatureCoordHiggsModule {conn : ModuleConnection R A E} (hconn : conn.IsIntegrable)
    [Fintype I] (D : I → Derivation R A A) : HiggsModule A (I → A) E where
  theta := {
    toFun := fun ω ↦ ∑ i, ω i • conn.pCurvature p (D i)
    map_add' := fun ω₁ ω₂ ↦ by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c ω ↦ by simp [Pi.smul_apply, mul_smul, Finset.smul_sum] }
  commute_theta ω₁ ω₂ :=
    Commute.sum_left Finset.univ _ _ fun i _ ↦ Commute.sum_right Finset.univ _ _ fun j _ ↦
      ((conn.commute_pCurvature p hconn (D i) (D j)).smul_left (ω₁ i)).smul_right (ω₂ j)

/-- Evaluation of `ModuleConnection.pCurvatureCoordHiggsModule` on a coordinate tuple
`ω : I → A`. -/
@[simp, grind =] theorem pCurvatureCoordHiggsModule_apply {conn : ModuleConnection R A E}
    (hconn : conn.IsIntegrable) [Fintype I] (D : I → Derivation R A A) (ω : I → A) :
    conn.pCurvatureCoordHiggsModule p hconn D ω = ∑ i, ω i • conn.pCurvature p (D i) := rfl

/-- Single-derivation `p`-curvature `HiggsModule A A E` induced by an integrable connection `conn`
along `D : Derivation R A A`, acting by `a ↦ a • conn.pCurvature p D`. -/
def pCurvatureSingleHiggsModule {conn : ModuleConnection R A E} (hconn : conn.IsIntegrable)
    (D : Derivation R A A) : HiggsModule A A E where
  theta := {
    toFun := fun a ↦ a • conn.pCurvature p D
    map_add' := fun a₁ a₂ ↦ add_smul a₁ a₂ _
    map_smul' := fun c a ↦ by simp [mul_smul] }
  commute_theta a₁ a₂ := ((conn.commute_pCurvature p hconn D D).smul_left a₁).smul_right a₂

/-- Evaluation of `ModuleConnection.pCurvatureSingleHiggsModule` on a scalar `a : A`. -/
@[simp, grind =] theorem pCurvatureSingleHiggsModule_apply {conn : ModuleConnection R A E}
    (hconn : conn.IsIntegrable) (D : Derivation R A A) (a : A) :
    conn.pCurvatureSingleHiggsModule p hconn D a = a • conn.pCurvature p D := rfl

end ModuleConnection

end HiggsModules

/-! ### Algebraic separation witnesses (`IsHiggsField`, `IsNilpotentHiggs`, `IsIntegrable`) -/

section AlgebraicWitnesses

/-- Over any nontrivial commutative ring `A`, there exists a nonzero `A`-linear map
`A →ₗ[A] Module.End A (A × A)` satisfying `IsHiggsField`. -/
theorem exists_isHiggsField (A : Type*) [CommRing A] [Nontrivial A] :
    ∃ θ : A →ₗ[A] Module.End A (A × A), θ ≠ 0 ∧ IsHiggsField θ :=
  ⟨(HiggsModule.jordanHiggsModule (1 : A)).theta, fun h0 ↦
    HiggsModule.jordanHiggsModule_one_ne_zero one_ne_zero (LinearMap.congr_fun h0 1),
    (HiggsModule.jordanHiggsModule (1 : A)).isHiggsField⟩

/-- Over any nontrivial commutative ring `A`, there exists an `A`-linear map
`(A × A) →ₗ[A] Module.End A (A × A)` failing `IsHiggsField`. -/
theorem exists_not_isHiggsField (A : Type*) [CommRing A] [Nontrivial A] :
    ∃ θ : (A × A) →ₗ[A] Module.End A (A × A), ¬ IsHiggsField θ := by
  let θ : (A × A) →ₗ[A] Module.End A (A × A) :=
    { toFun := fun uv ↦
        { toFun := fun xy ↦ (uv.1 * xy.2, uv.2 * xy.1)
          map_add' := fun xy₁ xy₂ ↦ by ext <;> simp [mul_add]
          map_smul' := fun a xy ↦ by ext <;> simp [smul_eq_mul, mul_left_comm] }
      map_add' := fun uv₁ uv₂ ↦ LinearMap.ext fun xy ↦ by ext <;> simp [add_mul]
      map_smul' := fun a uv ↦ LinearMap.ext fun xy ↦ by ext <;> simp [smul_eq_mul, mul_assoc] }
  refine ⟨θ, fun hH ↦ ?_⟩
  have h10 := congrArg Prod.fst (LinearMap.congr_fun (hH (1, 0) (0, 1)).eq (1, 0))
  simp [θ] at h10

namespace ModuleConnection

/-- The connection `d + X₀ d X₁` on `MvPolynomial (Fin 2) K`, sending `D` to
`f ↦ MvPolynomial.X 0 * D (MvPolynomial.X 1) * f + D f`. -/
noncomputable def nonIntegrableMvPolyConnection (K : Type*) [CommRing K] :
    ModuleConnection K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) where
  toLinearMap :=
    { toFun := fun D ↦
        LinearMap.mulLeft K (MvPolynomial.X 0 * D (MvPolynomial.X 1)) + D.toLinearMap
      map_add' := fun D₁ D₂ ↦ LinearMap.ext fun f ↦ by
        simp only [add_apply, LinearMap.add_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe]
        ring
      map_smul' := fun r D ↦ LinearMap.ext fun f ↦ by
        change MvPolynomial.X 0 * (r • D) (MvPolynomial.X 1) * f + (r • D) f =
          r • (MvPolynomial.X 0 * D (MvPolynomial.X 1) * f + D f)
        simp only [smul_apply, Algebra.smul_def]; ring }
  map_smul_left' a D f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, smul_apply, smul_eq_mul]; ring
  leibniz' D a f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, Derivation.bracket_eq_fun, smul_eq_mul, D.leibniz]; ring

/-- Evaluation of `ModuleConnection.nonIntegrableMvPolyConnection` on a derivation `D` and
polynomial `f`. -/
@[simp, grind =] theorem nonIntegrableMvPolyConnection_apply (K : Type*) [CommRing K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (f : MvPolynomial (Fin 2) K) :
    nonIntegrableMvPolyConnection K D f = MvPolynomial.X 0 * D (MvPolynomial.X 1) * f + D f := rfl

/-- Over any nontrivial commutative ring `K`, the connection `d + X₀ d X₁` on
`MvPolynomial (Fin 2) K` fails `ModuleConnection.IsIntegrable`. -/
theorem not_isIntegrable_nonIntegrableMvPolyConnection (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ (nonIntegrableMvPolyConnection K).IsIntegrable := by
  intro hint
  have hcomm : ⁅MvPolynomial.pderiv (R := K) (0 : Fin 2),
      MvPolynomial.pderiv (R := K) (1 : Fin 2)⁆ = 0 :=
    Derivation.ext fun P ↦ by
      rw [Derivation.commutator_apply, MvPolynomial.pderiv_comm, sub_self, zero_apply]
  have hne01 : (1 : Fin 2) ≠ 0 := by decide
  have h1 := LinearMap.congr_fun
    ((isIntegrable_iff _).mp hint (MvPolynomial.pderiv (0 : Fin 2))
      (MvPolynomial.pderiv (1 : Fin 2))) 1
  rw [hcomm, map_zero, LinearMap.zero_apply] at h1
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    nonIntegrableMvPolyConnection_apply, Derivation.map_one_eq_zero, map_zero,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hne01, mul_one, mul_zero, zero_mul,
    add_zero, zero_add, sub_zero] at h1
  exact zero_ne_one h1

end ModuleConnection

end AlgebraicWitnesses

end AlgebraicGeometry
