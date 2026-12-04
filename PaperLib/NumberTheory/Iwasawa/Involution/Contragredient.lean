module

public import PaperLib.NumberTheory.Iwasawa.Involution.Basic
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

/-!
# Contragredient Twists of Formal Power-Series Modules

For a commutative ring `R` and an `R⟦X⟧`-module `M`, the contragredient twist
`Iwasawa.Contragredient R M` (denoted `M^ι`) keeps the same underlying additive group and base
`R`-module structure while twisting scalar multiplication by `f ∈ R⟦X⟧` through
`Iwasawa.involution R f`. This module constructs the carrier, the additive identification
`Iwasawa.toContragredient`, the `(involution R)`-semilinear equivalence
`Iwasawa.ofContragredientSemilinearEquiv`, and the canonical `R⟦X⟧`-linear involutivity equivalence
`Iwasawa.contragredientContragredientEquiv : (M^ι)^ι ≃ₗ[R⟦X⟧] M`, and proves that contragredient
twisting preserves finite generation, torsion, and pseudo-nullity while pulling back annihilators
and characteristic ideals along `Iwasawa.involution R`.

## Main declarations

* `Iwasawa.Contragredient`: the contragredient `R⟦X⟧`-module twist `M^ι`.
* `Iwasawa.toContragredient`: canonical additive equivalence `M ≃+ Contragredient R M`.
* `Iwasawa.ofContragredientSemilinearEquiv`: `(involution R)`-semilinear equivalence
  `Contragredient R M ≃ₛₗ[involution R] M`.
* `Iwasawa.contragredientContragredientEquiv`: canonical `R⟦X⟧`-linear equivalence
  `Contragredient R (Contragredient R M) ≃ₗ[R⟦X⟧] M`.
* `Iwasawa.annihilator_contragredient`, `Iwasawa.moduleFinite_contragredient_iff`,
  `Iwasawa.isTorsion_contragredient_iff`, `Iwasawa.isPseudoNull_contragredient_iff`,
  `Iwasawa.charIdeal_contragredient`: structural invariance and ideal pullback laws for `M^ι`.
* `Iwasawa.contragredient_powerSeries_witness`: `[Nontrivial]` witness showing that
  `Contragredient R R⟦X⟧` is nontrivial and genuinely twists the `X`-action over any nontrivial `R`.
-/

public section

open scoped PowerSeries

namespace Iwasawa

section Contragredient

/-- The contragredient (Iwasawa-involuted) module `M^ι` attached to a coefficient type `R` and
carrier `M`. When `M` is an `R⟦X⟧`-module, `f ∈ R⟦X⟧` acts via `involution R f`. -/
@[ext]
structure Contragredient (R : Type*) (M : Type*) where
  /-- Extracts the underlying element of `M` from `Contragredient R M`. -/
  ofContragredient : M

/-- `Contragredient R M` inherits `Inhabited` from `M`. -/
instance instInhabitedContragredient (R M : Type*) [Inhabited M] : Inhabited (Contragredient R M) :=
  ⟨⟨default⟩⟩

/-- `Contragredient R M` inherits `Subsingleton` from `M`. -/
instance instSubsingletonContragredient (R M : Type*) [Subsingleton M] :
    Subsingleton (Contragredient R M) :=
  ⟨fun x y ↦ Contragredient.ext (Subsingleton.elim x.ofContragredient y.ofContragredient)⟩

/-- `Contragredient R M` inherits `Nontrivial` from `M`. -/
instance instNontrivialContragredient (R M : Type*) [Nontrivial M] :
    Nontrivial (Contragredient R M) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne M
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg Contragredient.ofContragredient h)⟩⟩

/-- Additive commutative monoid structure on `Contragredient R M` inherited from `M`. -/
instance instAddCommMonoidContragredient (R M : Type*) [AddCommMonoid M] :
    AddCommMonoid (Contragredient R M) where
  zero := ⟨0⟩
  add x y := ⟨x.ofContragredient + y.ofContragredient⟩
  nsmul n x := ⟨n • x.ofContragredient⟩
  add_assoc _ _ _ := Contragredient.ext (add_assoc _ _ _)
  zero_add _ := Contragredient.ext (zero_add _)
  add_zero _ := Contragredient.ext (add_zero _)
  nsmul_zero _ := Contragredient.ext (zero_nsmul _)
  nsmul_succ _ _ := Contragredient.ext (succ_nsmul _ _)
  add_comm _ _ := Contragredient.ext (add_comm _ _)

/-- Additive commutative group structure on `Contragredient R M` inherited from `M`. -/
instance instAddCommGroupContragredient (R M : Type*) [AddCommGroup M] :
    AddCommGroup (Contragredient R M) where
  neg x := ⟨-x.ofContragredient⟩
  sub x y := ⟨x.ofContragredient - y.ofContragredient⟩
  zsmul n x := ⟨n • x.ofContragredient⟩
  sub_eq_add_neg _ _ := Contragredient.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := Contragredient.ext (zero_zsmul _)
  zsmul_succ' n x := Contragredient.ext (SubNegMonoid.zsmul_succ' n x.ofContragredient)
  zsmul_neg' n x := Contragredient.ext (SubNegMonoid.zsmul_neg' n x.ofContragredient)
  neg_add_cancel _ := Contragredient.ext (neg_add_cancel _)

/-- Unwrapping the zero element of `Contragredient R M` yields `0 : M`. -/
@[simp, grind =]
theorem ofContragredient_zero (R M : Type*) [AddCommMonoid M] :
    (0 : Contragredient R M).ofContragredient = 0 :=
  (rfl)

/-- Canonical additive equivalence `M ≃+ Contragredient R M` identifying the underlying additive
carriers. -/
def toContragredient (R : Type*) {M : Type*} [AddCommMonoid M] : M ≃+ Contragredient R M where
  toFun m := ⟨m⟩
  invFun := Contragredient.ofContragredient
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional expansion of `Iwasawa.toContragredient`. -/
theorem toContragredient_def (R : Type*) {M : Type*} [AddCommMonoid M] (m : M) :
    toContragredient R m = ⟨m⟩ :=
  (rfl)

/-- Unwrapping `toContragredient R m` recovers `m`. -/
@[simp, grind =]
theorem ofContragredient_toContragredient (R : Type*) {M : Type*} [AddCommMonoid M] (m : M) :
    (toContragredient R m).ofContragredient = m :=
  (rfl)

/-- Wrapping `x.ofContragredient` via `toContragredient R` recovers `x`. -/
@[simp, grind =]
theorem toContragredient_ofContragredient (R : Type*) {M : Type*} [AddCommMonoid M]
    (x : Contragredient R M) : toContragredient R x.ofContragredient = x :=
  (rfl)

/-- Applying `(toContragredient R).symm` evaluates to `Contragredient.ofContragredient`. -/
@[simp, grind =]
theorem toContragredient_symm_apply (R : Type*) {M : Type*} [AddCommMonoid M]
    (x : Contragredient R M) : (toContragredient R).symm x = x.ofContragredient :=
  (rfl)

/-- Base `R`-module structure on `Contragredient R M` inherited untwisted from `M`. -/
instance instModuleBaseContragredient (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M]
    [Module R M] : Module R (Contragredient R M) where
  smul r x := ⟨r • x.ofContragredient⟩
  one_smul x := Contragredient.ext (one_smul R x.ofContragredient)
  mul_smul r s x := Contragredient.ext (mul_smul r s x.ofContragredient)
  smul_zero r := Contragredient.ext (smul_zero r)
  smul_add r x y := Contragredient.ext (smul_add r x.ofContragredient y.ofContragredient)
  add_smul r s x := Contragredient.ext (add_smul r s x.ofContragredient)
  zero_smul x := Contragredient.ext (zero_smul R x.ofContragredient)

/-- The base `R`-action on `Contragredient R M` commutes untwisted with `toContragredient R`. -/
@[simp, grind =]
theorem base_smul_toContragredient {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] (r : R) (m : M) : r • toContragredient R m = toContragredient R (r • m) :=
  (rfl)

section PowerSeriesModule

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M]

/-- Twisted `R⟦X⟧` scalar action on `Contragredient R M`, where `f ∈ R⟦X⟧` acts through
`involution R f`. -/
noncomputable instance instSMulContragredient : SMul R⟦X⟧ (Contragredient R M) where
  smul f x := ⟨involution R f • x.ofContragredient⟩

/-- Twisted `R⟦X⟧`-module structure on `Contragredient R M` induced by `Iwasawa.involution R`. -/
noncomputable instance instModuleContragredient : Module R⟦X⟧ (Contragredient R M) where
  one_smul x := Contragredient.ext (by change involution R 1 • x.ofContragredient = _; simp)
  mul_smul f g x := Contragredient.ext (by
    change involution R (f * g) • x.ofContragredient =
      involution R f • (involution R g • x.ofContragredient)
    rw [map_mul, mul_smul])
  smul_zero f := Contragredient.ext (smul_zero (involution R f))
  smul_add f x y := Contragredient.ext (smul_add (involution R f) _ _)
  add_smul f g x := Contragredient.ext (by
    change involution R (f + g) • x.ofContragredient =
      involution R f • x.ofContragredient + involution R g • x.ofContragredient
    rw [map_add, add_smul])
  zero_smul x := Contragredient.ext (by change involution R 0 • x.ofContragredient = 0; simp)

variable {R M} in
/-- Scalar action formula on `Contragredient R M`: `f • toContragredient R m` equals
`toContragredient R (involution R f • m)`. -/
@[simp, grind =]
theorem smul_toContragredient (f : R⟦X⟧) (m : M) :
    f • toContragredient R m = toContragredient R (involution R f • m) :=
  (rfl)

variable {R M} in
/-- Unwrapping `f • x` in `Contragredient R M` yields `involution R f • x.ofContragredient`. -/
@[simp, grind =]
theorem ofContragredient_smul (f : R⟦X⟧) (x : Contragredient R M) :
    (f • x).ofContragredient = involution R f • x.ofContragredient :=
  (rfl)

variable {R M} in
/-- Unwrapping `Contragredient R M` via `(toContragredient R).symm` intertwines scalar
multiplication by `f ∈ R⟦X⟧` with `involution R f`. -/
@[grind =]
theorem toContragredient_symm_smul (f : R⟦X⟧) (x : Contragredient R M) :
    (toContragredient R).symm (f • x) = involution R f • (toContragredient R).symm x :=
  (rfl)

/-- Compatibility of the untwisted `R`-action and the twisted `R⟦X⟧`-action on
`Contragredient R M`. -/
instance instIsScalarTowerContragredient [Module R M] [IsScalarTower R R⟦X⟧ M] :
    IsScalarTower R R⟦X⟧ (Contragredient R M) where
  smul_assoc r f x := Contragredient.ext (by
    change involution R (r • f) • x.ofContragredient = r • (involution R f • x.ofContragredient)
    rw [map_smul, smul_assoc])

/-- Unwrapping `Contragredient R M` defines an `(involution R)`-semilinear equivalence onto `M`. -/
noncomputable def ofContragredientSemilinearEquiv :
    Contragredient R M ≃ₛₗ[(involution R : R⟦X⟧ →+* R⟦X⟧)] M where
  toFun := Contragredient.ofContragredient
  invFun m := ⟨m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Applying `ofContragredientSemilinearEquiv R M` evaluates to
`Contragredient.ofContragredient`. -/
@[simp, grind =]
theorem ofContragredientSemilinearEquiv_apply (x : Contragredient R M) :
    ofContragredientSemilinearEquiv R M x = x.ofContragredient :=
  (rfl)

/-- Applying `(ofContragredientSemilinearEquiv R M).symm` evaluates to `toContragredient R`. -/
@[simp, grind =]
theorem ofContragredientSemilinearEquiv_symm_apply (m : M) :
    (ofContragredientSemilinearEquiv R M).symm m = toContragredient R m :=
  (rfl)

/-- Applying `Contragredient R` twice recovers `M` up to canonical `R⟦X⟧`-linear equivalence. -/
noncomputable def contragredientContragredientEquiv :
    Contragredient R (Contragredient R M) ≃ₗ[R⟦X⟧] M where
  toFun x := x.ofContragredient.ofContragredient
  invFun m := toContragredient R (toContragredient R m)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by simp only [ofContragredient_smul, involution_involution, RingHom.id_apply]

/-- Applying `contragredientContragredientEquiv R M` unwraps both contragredient layers. -/
@[simp, grind =]
theorem contragredientContragredientEquiv_apply (x : Contragredient R (Contragredient R M)) :
    contragredientContragredientEquiv R M x = x.ofContragredient.ofContragredient :=
  (rfl)

/-- Applying `(contragredientContragredientEquiv R M).symm` wraps `m` twice via
`toContragredient R`. -/
@[simp, grind =]
theorem contragredientContragredientEquiv_symm_apply (m : M) :
    (contragredientContragredientEquiv R M).symm m =
      toContragredient R (toContragredient R m) :=
  (rfl)

/-- The annihilator of `Contragredient R M` is the preimage of `Module.annihilator R⟦X⟧ M` under
`involution R`. -/
theorem annihilator_contragredient :
    Module.annihilator R⟦X⟧ (Contragredient R M) =
      (Module.annihilator R⟦X⟧ M).comap (involution R : R⟦X⟧ →+* R⟦X⟧) := by
  ext f
  simp only [Module.mem_annihilator, Ideal.mem_comap]
  refine ⟨fun h m ↦ ?_, fun h x ↦ Contragredient.ext ?_⟩
  · simpa using congrArg Contragredient.ofContragredient (h (toContragredient R m))
  · simpa using h x.ofContragredient

private theorem finite_contragredient_of_finite [hM : Module.Finite R⟦X⟧ M] :
    Module.Finite R⟦X⟧ (Contragredient R M) := by
  classical
  obtain ⟨s, hs⟩ := hM.fg_top
  refine ⟨⟨s.image (toContragredient R), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hx : x.ofContragredient ∈ Submodule.span R⟦X⟧ (s : Set M) := hs ▸ Submodule.mem_top
  rw [Finset.coe_image, ← toContragredient_ofContragredient R x]
  refine Submodule.span_induction (fun m hm ↦ Submodule.subset_span ⟨m, hm, rfl⟩)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun f m _ hm ↦ ?_) hx
  have hsmul : involution R f • toContragredient R m = toContragredient R (f • m) := by
    rw [smul_toContragredient, involution_involution]
  rw [← hsmul]
  exact Submodule.smul_mem _ (involution R f) hm

/-- If `M` is finitely generated over `R⟦X⟧`, then so is `Contragredient R M`. -/
instance instModuleFiniteContragredient [Module.Finite R⟦X⟧ M] :
    Module.Finite R⟦X⟧ (Contragredient R M) :=
  finite_contragredient_of_finite R M

/-- `Contragredient R M` is finitely generated over `R⟦X⟧` if and only if `M` is. -/
@[simp, grind =]
theorem moduleFinite_contragredient_iff :
    Module.Finite R⟦X⟧ (Contragredient R M) ↔ Module.Finite R⟦X⟧ M :=
  ⟨fun _ ↦
    let _ := finite_contragredient_of_finite R (Contragredient R M)
    Module.Finite.equiv (contragredientContragredientEquiv R M),
   fun _ ↦ finite_contragredient_of_finite R M⟩

private theorem isTorsion_contragredient_of_isTorsion (hM : Module.IsTorsion R⟦X⟧ M) :
    Module.IsTorsion R⟦X⟧ (Contragredient R M) := by
  intro x
  obtain ⟨⟨a, ha⟩, hax⟩ := @hM x.ofContragredient
  refine ⟨⟨involution R a, involution_mem_nonZeroDivisors R ha⟩, Contragredient.ext ?_⟩
  simpa [Submonoid.smul_def, involution_involution] using hax

/-- `Contragredient R M` is a torsion `R⟦X⟧`-module if and only if `M` is. -/
theorem isTorsion_contragredient_iff :
    Module.IsTorsion R⟦X⟧ (Contragredient R M) ↔ Module.IsTorsion R⟦X⟧ M :=
  ⟨fun h ↦ (isTorsion_contragredient_of_isTorsion R _ h).of_surjective
      (contragredientContragredientEquiv R M).surjective,
   isTorsion_contragredient_of_isTorsion R M⟩

private theorem isPseudoNull_contragredient_of_isPseudoNull
    (hM : TauCeti.Iwasawa.IsPseudoNull R⟦X⟧ M) :
    TauCeti.Iwasawa.IsPseudoNull R⟦X⟧ (Contragredient R M) := by
  have _ : Module.Finite R⟦X⟧ M := hM.finite
  rw [TauCeti.Iwasawa.isPseudoNull_iff_annihilator] at hM ⊢
  intro 𝔭 h𝔭
  rw [annihilator_contragredient] at h𝔭
  let σe : R⟦X⟧ ≃+* R⟦X⟧ := (involution R).toRingEquiv
  have hle : Module.annihilator R⟦X⟧ M ≤ 𝔭.asIdeal.comap σe := fun f hf ↦ by
    have hf' : involution R f ∈
        (Module.annihilator R⟦X⟧ M).comap (involution R : R⟦X⟧ →+* R⟦X⟧) := by
      simpa [Ideal.mem_comap] using hf
    simpa [Ideal.mem_comap, σe] using h𝔭 hf'
  have hht := hM ⟨𝔭.asIdeal.comap σe, Ideal.IsPrime.comap _⟩ hle
  dsimp only at hht
  rwa [σe.height_comap] at hht

/-- `Contragredient R M` is pseudo-null over `R⟦X⟧` if and only if `M` is. -/
@[simp, grind =]
theorem isPseudoNull_contragredient_iff :
    TauCeti.Iwasawa.IsPseudoNull R⟦X⟧ (Contragredient R M) ↔
      TauCeti.Iwasawa.IsPseudoNull R⟦X⟧ M :=
  ⟨fun h ↦ (isPseudoNull_contragredient_of_isPseudoNull R _ h).of_surjective
      (contragredientContragredientEquiv R M).toLinearMap
      (contragredientContragredientEquiv R M).surjective,
   isPseudoNull_contragredient_of_isPseudoNull R M⟩

/-- The characteristic ideal of `Contragredient R M` is the preimage of `charIdeal R⟦X⟧ M` under
`involution R`. -/
theorem charIdeal_contragredient :
    TauCeti.Iwasawa.charIdeal R⟦X⟧ (Contragredient R M) =
      (TauCeti.Iwasawa.charIdeal R⟦X⟧ M).comap (involution R : R⟦X⟧ →+* R⟦X⟧) :=
  (ofContragredientSemilinearEquiv R M).charIdeal_eq_comap

end PowerSeriesModule

/-- Concrete `[Nontrivial]` witness: over every nontrivial commutative ring `R`, the contragredient
module `Contragredient R R⟦X⟧` is nontrivial and its twisted `X`-action genuinely differs from the
untwisted action on `R⟦X⟧`. -/
theorem contragredient_powerSeries_witness (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (Contragredient R R⟦X⟧) ∧
      (PowerSeries.X : R⟦X⟧) • toContragredient R (1 : R⟦X⟧) ≠
        toContragredient R ((PowerSeries.X : R⟦X⟧) • (1 : R⟦X⟧)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hX : involutionParam R = PowerSeries.X := by
    simpa [smul_eq_mul] using congrArg Contragredient.ofContragredient h
  have hmul : (1 + PowerSeries.X) * (PowerSeries.X : R⟦X⟧) = -PowerSeries.X :=
    hX ▸ one_add_X_mul_involutionParam R
  have h2 := congrArg (PowerSeries.coeff (R := R) 2) hmul
  rw [add_mul, one_mul, ← sq, map_add, map_neg, PowerSeries.coeff_X, PowerSeries.coeff_X_pow_self]
    at h2
  simp at h2

end Contragredient

end Iwasawa
