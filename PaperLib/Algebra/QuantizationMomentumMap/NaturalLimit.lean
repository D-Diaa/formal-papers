module

public import PaperLib.Algebra.QuantizationMomentumMap.SemiclassicalLimit
public import PaperLib.RingTheory.Poisson.Ideals.Basic
public import TauCeti.Algebra.OreExtension.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Detection
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Natural Maps, Parameter Saturation, and Semiclassical Ideal Pushforwards

This module develops quotient, saturation, and natural specialization infrastructure for
semiclassical limits of deformations (`[Oh12]`, `arXiv:1607.03322` §1):

1. **Two-sided quotient algebra maps and central-regular quotients**:
   `TwoSidedIdeal.Quotient.mkAlgHom` lifts `mkRingHom` to `A →ₐ[R] A ⧸ I` with kernel
   `ker_mkAlgHom`, `commRingOfCommutatorMem` gives `A ⧸ I` a diamond-free `CommRing` structure
   when commutators lie in `I`, and `AlgHom.isCentralRegularQuantization_of_ker_eq_span` builds
   `AlgHom.IsCentralRegularQuantization`.
2. **Parameter saturation and Oh's ideal pushforward**:
   `TwoSidedIdeal.IsParamSaturated I ħ` states `∀ c, ħ * c ∈ I → c ∈ I`, with lattice/morphism
   closure (`isParamSaturated_comap_of_isUnit`, `isParamSaturated_of_isUnit_image`), and
   `AlgHom.IsCentralRegularQuantization.map_isPoissonIdeal` pushes `ħ`-saturated ideals to
   Poisson ideals under `hπ.semiclassicalPoissonBracket`.
3. **Oh's natural maps and Laurent-basis injectivity**:
   For `π_fam : (μ : ι) → A →ₐ[R₀] F μ` and `π₁ : A →ₐ[R₀] P`, we construct `Algebra.prodSpec`
   (`γ`), `Algebra.specLimitMap` (`Γ`), and `Algebra.hatSpecLimitMap` (`\widehat{Γ}`), prove
   Poisson-ideal pushforward (`hatSpecLimitMap_map_isPoissonIdeal`), and deduce joint injectivity
   (`pi_injective_of_laurentBasis`, `prodSpec_injective_of_laurentBasis`) via
   `RingHom.laurent_eval₂_family_injective`.
4. **`[Nontrivial R]` positive and negative saturation witnesses**:
   On `ReesDiffOre R g = (R[t])[f][e; id, t * g ∂/∂f]` specializing modulo `t` to `R[f][e]`,
   `g = f` exhibits a proper nonzero `t`-saturated ideal mapping to a proper nonzero Poisson
   ideal over `[Nontrivial R]`, while `g = 1` shows `TwoSidedIdeal.span {e ^ 2, t * e}` is not
   `t`-saturated and maps to `Ideal.span {e ^ 2}`, failing to be Poisson when `(2 : R) ≠ 0`.

## Main declarations

- `TwoSidedIdeal.Quotient.mkAlgHom`, `TwoSidedIdeal.Quotient.commRingOfCommutatorMem`,
  `TwoSidedIdeal.asIdeal_span_singleton_of_mem_center`,
  `AlgHom.isCentralRegularQuantization_of_ker_eq_span`,
  `AlgHom.isCentralRegularQuantization_mkAlgHom_span`.
- `TwoSidedIdeal.IsParamSaturated`, `TwoSidedIdeal.isParamSaturated_comap_of_isUnit`,
  `TwoSidedIdeal.isParamSaturated_of_isUnit_image`,
  `AlgHom.IsCentralRegularQuantization.mem_map_iff_of_surjective`,
  `AlgHom.IsCentralRegularQuantization.map_isPoissonIdeal`.
- `Algebra.prodSpec`, `Algebra.specLimitMap`, `Algebra.hatSpecLimitMap`,
  `Algebra.hatSpecLimitMap_map_isPoissonIdeal`,
  `Algebra.hatSpecLimitMap_map_isPoissonIdeal_of_lift`,
  `Algebra.pi_injective_of_laurentBasis`, `Algebra.prodSpec_injective_of_laurentBasis`,
  `Algebra.prodSpec_injective_of_laurentBasis_semilinear`.
- `Algebra.ReesDiffOre`, `Algebra.reesDiffSpecializationZero`,
  `Algebra.isCentralRegularQuantization_reesDiffSpecializationZero`,
  `Algebra.exists_isParamSaturated_map_isPoissonIdeal_nontrivial`,
  `Algebra.not_isParamSaturated_span_weyl_sq_param`,
  `Algebra.not_isPoissonIdeal_map_span_weyl_sq_param`,
  `Algebra.not_isPoissonIdeal_map_span_weyl_sq_param_rat`.
-/

public section

/-! ### 1. Two-sided ideal quotient algebra maps and central-regular quantizations -/

namespace TwoSidedIdeal

namespace Quotient

section QuotientAlgHom

variable (R : Type*) {A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Canonical `R`-algebra quotient homomorphism `A →ₐ[R] A ⧸ I` modulo `I`. -/
def mkAlgHom (I : TwoSidedIdeal A) : A →ₐ[R] A ⧸ I where
  __ := mkRingHom I
  commutes' r := by
    change mkRingHom I (algebraMap R A r) = algebraMap R (A ⧸ I) r
    rw [coe_mkRingHom, ← idealQuotientMk_asIdeal_eq_mk]
    exact Ideal.Quotient.mk_algebraMap R I.asIdeal r

/-- Pointwise evaluation of `TwoSidedIdeal.Quotient.mkAlgHom`. -/
@[simp, grind =]
theorem mkAlgHom_apply (I : TwoSidedIdeal A) (a : A) : mkAlgHom R I a = mk I a := by
  change mkRingHom I a = mk I a; rw [coe_mkRingHom]

/-- Coercion of `TwoSidedIdeal.Quotient.mkAlgHom R I` to a ring homomorphism gives `mkRingHom I`. -/
@[simp]
theorem mkAlgHom_toRingHom (I : TwoSidedIdeal A) :
    (mkAlgHom R I : A →+* A ⧸ I) = mkRingHom I := by
  ext a; rw [AlgHom.coe_toRingHom, mkAlgHom_apply, coe_mkRingHom]

/-- Surjectivity of `TwoSidedIdeal.Quotient.mkAlgHom`. -/
theorem mkAlgHom_surjective (I : TwoSidedIdeal A) : Function.Surjective (mkAlgHom R I) := by
  intro y; obtain ⟨a, rfl⟩ := mk_surjective I y; exact ⟨a, mkAlgHom_apply R I a⟩

/-- The ring-homomorphism kernel of `TwoSidedIdeal.Quotient.mkAlgHom R I` equals `I.asIdeal`. -/
@[grind =]
theorem ker_mkAlgHom (I : TwoSidedIdeal A) :
    RingHom.ker (mkAlgHom R I : A →+* A ⧸ I) = I.asIdeal := by
  ext x; rw [RingHom.mem_ker, mkAlgHom_toRingHom, coe_mkRingHom, eq_zero_iff_mem, mem_asIdeal]

/-- The two-sided ideal kernel of `TwoSidedIdeal.Quotient.mkAlgHom R I` equals `I`. -/
@[simp, grind =]
theorem twoSidedIdeal_ker_mkAlgHom (I : TwoSidedIdeal A) :
    TwoSidedIdeal.ker (mkAlgHom R I) = I := by
  ext x; rw [TwoSidedIdeal.mem_ker, mkAlgHom_apply, eq_zero_iff_mem]

end QuotientAlgHom

/-- Non-instance `CommRing (A ⧸ I)` inheriting `Ring` directly from `Quotient.ring I`
when every commutator `x * y - y * x` lies in `I`. -/
@[expose, instance_reducible]
def commRingOfCommutatorMem {A : Type*} [Ring A] (I : TwoSidedIdeal A)
    (hcomm : ∀ x y : A, x * y - y * x ∈ I) : CommRing (A ⧸ I) where
  __ := ring I
  mul_comm := Quotient.forall.mpr fun x ↦ Quotient.forall.mpr fun y ↦ by
    rw [← map_mul, ← map_mul, Quotient.eq]; exact hcomm x y

example {A : Type*} [Ring A] (I : TwoSidedIdeal A) (hcomm : ∀ x y : A, x * y - y * x ∈ I) :
    (commRingOfCommutatorMem I hcomm).toRing = ring I := by
  with_reducible_and_instances rfl

end Quotient

/-- For any central element `ħ ∈ Subalgebra.center R A`, `(TwoSidedIdeal.span {ħ}).asIdeal`
coincides with `Ideal.span {ħ}`. -/
theorem asIdeal_span_singleton_of_mem_center (R : Type*) {A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {ħ : A} (hcent : ħ ∈ Subalgebra.center R A) :
    (TwoSidedIdeal.span {ħ}).asIdeal = Ideal.span {ħ} := by
  have htwo : (Ideal.span {ħ}).IsTwoSided := by
    refine ⟨fun {a} b ha ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [mul_assoc, ← Subalgebra.mem_center_iff.mp hcent b, ← mul_assoc]
    exact Ideal.mem_span_singleton'.mpr ⟨r * b, rfl⟩
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · have hle : TwoSidedIdeal.span {ħ} ≤ (Ideal.span {ħ}).toTwoSided :=
      TwoSidedIdeal.span_le.mpr <| by
        rintro _ rfl; exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton_self _)
    exact fun x hx ↦ Ideal.mem_toTwoSided.mp (hle (TwoSidedIdeal.mem_asIdeal.mp hx))
  · rintro _ rfl
    exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_singleton _))

end TwoSidedIdeal

namespace AlgHom

/-- Constructor for `AlgHom.IsCentralRegularQuantization` from centrality, left-regularity,
surjectivity of `π : A →ₐ[R] P`, and `RingHom.ker π = Ideal.span {ħ}`. -/
theorem isCentralRegularQuantization_of_ker_eq_span {R A P : Type*} [CommRing R] [Ring A]
    [Algebra R A] [CommRing P] [Algebra R P] {π : A →ₐ[R] P} {ħ : A}
    (hcent : ħ ∈ Subalgebra.center R A) (hinj : Function.Injective (fun x : A ↦ ħ * x))
    (hsurj : Function.Surjective π) (hker : RingHom.ker (π : A →+* P) = Ideal.span {ħ}) :
    π.IsCentralRegularQuantization ħ :=
  isCentralRegularQuantization_iff.mpr ⟨hcent, hinj, hsurj, hker⟩

/-- For a central left-regular `ħ : A` whose commutators lie in `TwoSidedIdeal.span {ħ}`,
`TwoSidedIdeal.Quotient.mkAlgHom R (TwoSidedIdeal.span {ħ})` is a central-regular quantization of
`A ⧸ TwoSidedIdeal.span {ħ}` equipped with `commRingOfCommutatorMem`. -/
theorem isCentralRegularQuantization_mkAlgHom_span {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {ħ : A} (hcent : ħ ∈ Subalgebra.center R A)
    (hinj : Function.Injective (fun x : A ↦ ħ * x))
    (hcomm : ∀ x y : A, x * y - y * x ∈ TwoSidedIdeal.span {ħ}) :
    let _ : CommRing (A ⧸ TwoSidedIdeal.span {ħ}) :=
      TwoSidedIdeal.Quotient.commRingOfCommutatorMem (TwoSidedIdeal.span {ħ}) hcomm
    IsCentralRegularQuantization (R := R) (P := A ⧸ TwoSidedIdeal.span {ħ})
      (TwoSidedIdeal.Quotient.mkAlgHom R (TwoSidedIdeal.span {ħ})) ħ := by
  let _ : CommRing (A ⧸ TwoSidedIdeal.span {ħ}) :=
    TwoSidedIdeal.Quotient.commRingOfCommutatorMem (TwoSidedIdeal.span {ħ}) hcomm
  refine isCentralRegularQuantization_of_ker_eq_span hcent hinj
    (TwoSidedIdeal.Quotient.mkAlgHom_surjective R (TwoSidedIdeal.span {ħ})) ?_
  rw [TwoSidedIdeal.Quotient.ker_mkAlgHom,
    TwoSidedIdeal.asIdeal_span_singleton_of_mem_center R hcent]

end AlgHom

/-! ### 2. Parameter saturation and Oh's ideal pushforward -/

namespace TwoSidedIdeal

section ParamSaturated

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- A two-sided ideal `I` is **`ħ`-saturated** if `ħ * c ∈ I → c ∈ I`. -/
def IsParamSaturated (I : TwoSidedIdeal A) (ħ : A) : Prop := ∀ c : A, ħ * c ∈ I → c ∈ I

/-- Definitional unfolding of `TwoSidedIdeal.IsParamSaturated`. -/
theorem isParamSaturated_def (I : TwoSidedIdeal A) (ħ : A) :
    I.IsParamSaturated ħ = (∀ c : A, ħ * c ∈ I → c ∈ I) := (rfl)

/-- Pointwise characterization of `TwoSidedIdeal.IsParamSaturated`. -/
@[grind =]
theorem isParamSaturated_iff {I : TwoSidedIdeal A} {ħ : A} :
    I.IsParamSaturated ħ ↔ ∀ c : A, ħ * c ∈ I → c ∈ I := Iff.rfl

/-- Membership extraction `c ∈ I` from `ħ * c ∈ I` under `I.IsParamSaturated ħ`. -/
theorem IsParamSaturated.mem_of_mul_mem {I : TwoSidedIdeal A} {ħ : A}
    (hI : I.IsParamSaturated ħ) {c : A} (hc : ħ * c ∈ I) : c ∈ I := hI c hc

/-- Equivalence `ħ * c ∈ I ↔ c ∈ I` for an `ħ`-saturated two-sided ideal `I`. -/
theorem IsParamSaturated.mul_mem_iff {I : TwoSidedIdeal A} {ħ : A}
    (hI : I.IsParamSaturated ħ) {c : A} : ħ * c ∈ I ↔ c ∈ I :=
  ⟨hI c, fun hc ↦ I.mul_mem_left ħ c hc⟩

/-- Right-multiplication saturation `c * ħ ∈ I → c ∈ I` when `ħ` commutes with `c`. -/
theorem IsParamSaturated.mem_of_mul_mem_right {I : TwoSidedIdeal A} {ħ : A}
    (hI : I.IsParamSaturated ħ) {c : A} (hcomm : Commute ħ c) (hc : c * ħ ∈ I) : c ∈ I :=
  hI c (hcomm.eq ▸ hc)

/-- The unit two-sided ideal `⊤` is `ħ`-saturated for every `ħ : A`. -/
theorem isParamSaturated_top (ħ : A) : (⊤ : TwoSidedIdeal A).IsParamSaturated ħ :=
  fun _ _ ↦ mem_top A

/-- `⊥` is `ħ`-saturated iff `c ↦ ħ * c` has trivial kernel. -/
theorem isParamSaturated_bot_iff {ħ : A} :
    (⊥ : TwoSidedIdeal A).IsParamSaturated ħ ↔ ∀ c : A, ħ * c = 0 → c = 0 := Iff.rfl

/-- `⊥` is `ħ`-saturated iff left multiplication by `ħ` is injective. -/
theorem isParamSaturated_bot_iff_injective {A : Type*} [NonUnitalRing A] {ħ : A} :
    (⊥ : TwoSidedIdeal A).IsParamSaturated ħ ↔ Function.Injective (fun c : A ↦ ħ * c) := by
  refine ⟨fun h a b hab ↦ ?_, fun h c hc ↦ h (((mem_bot A).mp hc).trans (mul_zero ħ).symm)⟩
  rw [← sub_eq_zero]; exact h (a - b) ((mem_bot A).mpr (by rw [mul_sub, sub_eq_zero.mpr hab]))

/-- Arbitrary infimum `sInf 𝒮` of `ħ`-saturated two-sided ideals is `ħ`-saturated. -/
theorem isParamSaturated_sInf {𝒮 : Set (TwoSidedIdeal A)} {ħ : A}
    (h𝒮 : ∀ I ∈ 𝒮, I.IsParamSaturated ħ) : (sInf 𝒮).IsParamSaturated ħ := by
  intro c hc; rw [mem_sInf] at hc ⊢; exact fun I hI ↦ h𝒮 I hI c (hc I hI)

/-- Indexed infimum `⨅ i, I i` of `ħ`-saturated two-sided ideals is `ħ`-saturated. -/
theorem isParamSaturated_iInf {ι : Sort*} {I : ι → TwoSidedIdeal A} {ħ : A}
    (hI : ∀ i, (I i).IsParamSaturated ħ) : (⨅ i, I i).IsParamSaturated ħ :=
  isParamSaturated_sInf <| by rintro _ ⟨i, rfl⟩; exact hI i

/-- Binary intersection `I ⊓ J` of `ħ`-saturated two-sided ideals is `ħ`-saturated. -/
theorem IsParamSaturated.inf {I J : TwoSidedIdeal A} {ħ : A}
    (hI : I.IsParamSaturated ħ) (hJ : J.IsParamSaturated ħ) : (I ⊓ J).IsParamSaturated ħ :=
  fun _ hc ↦ ⟨hI _ hc.1, hJ _ hc.2⟩

/-- Pullback `J.comap f` of an `f ħ`-saturated two-sided ideal is `ħ`-saturated. -/
theorem IsParamSaturated.comap {B F : Type*} [NonUnitalNonAssocRing B] [FunLike F A B]
    [NonUnitalRingHomClass F A B] (f : F) {J : TwoSidedIdeal B} {ħ : A}
    (hJ : J.IsParamSaturated (f ħ)) : (J.comap f).IsParamSaturated ħ := by
  intro c hc; rw [mem_comap] at hc ⊢; exact hJ (f c) (by simpa only [map_mul] using hc)

private lemma mem_map_iff_of_surjective {B F : Type*} [NonUnitalNonAssocRing B] [FunLike F A B]
    [NonUnitalRingHomClass F A B] (f : F) (hf : Function.Surjective f) {I : TwoSidedIdeal A}
    {y : B} : y ∈ I.map f ↔ ∃ x ∈ I, f x = y := by
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ hxy ▸ subset_span ⟨x, hx, rfl⟩⟩
  induction hy using span_induction with
  | mem _ hz => exact hz
  | zero => exact ⟨0, I.zero_mem, map_zero f⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨x, hx, rfl⟩ := ihx; obtain ⟨w, hw, rfl⟩ := ihy
    exact ⟨x + w, I.add_mem hx hw, map_add f x w⟩
  | neg _ _ ih => obtain ⟨x, hx, rfl⟩ := ih; exact ⟨-x, I.neg_mem hx, map_neg f x⟩
  | left_absorb c _ _ ih =>
    obtain ⟨a, ha⟩ := hf c; obtain ⟨x, hx, hxy⟩ := ih
    exact ⟨a * x, I.mul_mem_left a x hx, by rw [map_mul, ha, hxy]⟩
  | right_absorb c _ _ ih =>
    obtain ⟨a, ha⟩ := hf c; obtain ⟨x, hx, hxy⟩ := ih
    exact ⟨x * a, I.mul_mem_right x a hx, by rw [map_mul, hxy, ha]⟩

/-- Pushforward `I.map f` along a surjective `f : A →ₙ+* B` is `f ħ`-saturated when `I` is
`ħ`-saturated and `ker f ≤ I`. -/
theorem IsParamSaturated.map_of_surjective {B F : Type*} [NonUnitalNonAssocRing B]
    [FunLike F A B] [NonUnitalRingHomClass F A B] (f : F) (hf : Function.Surjective f)
    {I : TwoSidedIdeal A} {ħ : A} (hker : ker f ≤ I) (hI : I.IsParamSaturated ħ) :
    (I.map f).IsParamSaturated (f ħ) := by
  intro y hy; obtain ⟨c, rfl⟩ := hf y; rw [mem_map_iff_of_surjective f hf] at hy ⊢
  obtain ⟨a, ha, haeq⟩ := hy
  have hsub : ħ * c - a ∈ ker f := by rw [mem_ker, map_sub, map_mul, haeq, sub_self]
  exact ⟨c, hI c (by simpa only [sub_add_cancel] using I.add_mem (hker hsub) ha), rfl⟩

end ParamSaturated

section ParamSaturatedUnital

variable {A : Type*} [Ring A]

/-- Ring-equivalence invariance of `TwoSidedIdeal.IsParamSaturated`. -/
theorem isParamSaturated_map_ringEquiv_iff {B : Type*} [Ring B] (e : A ≃+* B)
    {I : TwoSidedIdeal A} {ħ : A} :
    (I.map (e : A →+* B)).IsParamSaturated (e ħ) ↔ I.IsParamSaturated ħ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_of_surjective (e : A →+* B) e.surjective fun x hx ↦ ?_⟩
  · have hcomap : (I.map (e : A →+* B)).comap (e : A →+* B) = I := by
      ext x; rw [mem_comap, mem_map_iff_of_surjective (e : A →+* B) e.surjective]
      exact ⟨fun ⟨a, ha, hae⟩ ↦ e.injective hae ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
    exact hcomap ▸ h.comap (e : A →+* B)
  · rw [mem_ker] at hx; exact (e.injective (by simpa using hx) : x = 0) ▸ I.zero_mem

/-- Iterated power saturation `ħ ^ n * c ∈ I ↔ c ∈ I` for an `ħ`-saturated ideal. -/
theorem IsParamSaturated.pow_mul_mem_iff {I : TwoSidedIdeal A} {ħ : A}
    (hI : I.IsParamSaturated ħ) (n : ℕ) {c : A} : ħ ^ n * c ∈ I ↔ c ∈ I := by
  refine ⟨fun h ↦ ?_, fun hc ↦ I.mul_mem_left (ħ ^ n) c hc⟩
  induction n with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ n ih => rw [pow_succ', mul_assoc] at h; exact ih (hI (ħ ^ n * c) h)

/-- Pullback of any two-sided ideal along `f : A →+* B` sending `ħ` to a unit is `ħ`-saturated. -/
theorem isParamSaturated_comap_of_isUnit {B F : Type*} [Ring B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (J : TwoSidedIdeal B) {ħ : A} (hu : IsUnit (f ħ)) :
    (J.comap f).IsParamSaturated ħ := by
  obtain ⟨u, hu⟩ := hu; intro c hc
  rw [mem_comap, map_mul, ← hu] at hc; rw [mem_comap]
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    J.mul_mem_left (u⁻¹ : Bˣ) (↑u * f c) hc

/-- If `(I.map f).comap f ≤ I` and `IsUnit (f ħ)`, then `I` is `ħ`-saturated. -/
theorem isParamSaturated_of_isUnit_image {B F : Type*} [Ring B] [FunLike F A B]
    [RingHomClass F A B] (f : F) {I : TwoSidedIdeal A} {ħ : A}
    (hcomap : (I.map f).comap f ≤ I) (hu : IsUnit (f ħ)) : I.IsParamSaturated ħ := by
  intro c hc
  have hmem : ħ * c ∈ (I.map f).comap f := by
    rw [mem_comap]; exact subset_span ⟨ħ * c, hc, rfl⟩
  exact hcomap ((isParamSaturated_comap_of_isUnit f (I.map f) hu) c hmem)

end ParamSaturatedUnital

end TwoSidedIdeal

namespace AlgHom

namespace IsCentralRegularQuantization

variable {R A P : Type*} [CommRing R] [Ring A] [Algebra R A] [CommRing P] [Algebra R P]

/-- Membership in `I.asIdeal.map (π : A →+* P)` equals the set-theoretic image `π '' I`. -/
theorem mem_map_iff_of_surjective {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) (I : TwoSidedIdeal A) {x : P} :
    x ∈ I.asIdeal.map (π : A →+* P) ↔ ∃ a ∈ I, π a = x := by
  rw [Ideal.mem_map_iff_of_surjective (π : A →+* P) hπ.surjective]
  simp only [TwoSidedIdeal.mem_asIdeal, AlgHom.coe_toRingHom]

/-- An `ħ`-saturated two-sided ideal `I` is closed under `hπ.commutatorDiv a b` for `b ∈ I`. -/
theorem commutatorDiv_mem_of_isParamSaturated {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) {I : TwoSidedIdeal A} (hI : I.IsParamSaturated ħ)
    (a : A) {b : A} (hb : b ∈ I) : hπ.commutatorDiv a b ∈ I := by
  refine hI (hπ.commutatorDiv a b) ?_; rw [hπ.mul_commutatorDiv]
  exact I.sub_mem (I.mul_mem_left a b hb) (I.mul_mem_right b a hb)

/-- Oh's ideal pushforward (`[Oh12, Thm 1.4]`): if `I` is `ħ`-saturated, then
`I.asIdeal.map (π : A →+* P)` is a Poisson ideal for `hπ.semiclassicalPoissonBracket`. -/
theorem map_isPoissonIdeal {π : A →ₐ[R] P} {ħ : A}
    (hπ : π.IsCentralRegularQuantization ħ) {I : TwoSidedIdeal A} (hI : I.IsParamSaturated ħ) :
    hπ.semiclassicalPoissonBracket.IsPoissonIdeal (I.asIdeal.map (π : A →+* P)) := by
  rw [LinearMap.isPoissonIdeal_iff]; intro f g hg
  obtain ⟨a, rfl⟩ := hπ.surjective f
  obtain ⟨b, hb, rfl⟩ := (hπ.mem_map_iff_of_surjective I).mp hg
  rw [hπ.semiclassicalPoissonBracket_mk]
  exact Ideal.mem_map_of_mem (π : A →+* P) (hπ.commutatorDiv_mem_of_isParamSaturated hI a hb)

end IsCentralRegularQuantization

end AlgHom

/-! ### 3. Oh's natural maps and Laurent-basis injectivity -/

namespace Algebra

section NaturalMaps

variable {R₀ ι A P : Type*} {F : ι → Type*} [CommSemiring R₀] [Semiring A] [Algebra R₀ A]
  [∀ μ, Semiring (F μ)] [∀ μ, Algebra R₀ (F μ)] [Semiring P] [Algebra R₀ P]

/-- Product specialization homomorphism `γ : A →ₐ[R₀] Π μ : ι, F μ`. -/
def prodSpec (π_fam : (μ : ι) → A →ₐ[R₀] F μ) : A →ₐ[R₀] Π μ : ι, F μ :=
  AlgHom.pi π_fam

/-- Componentwise evaluation of `Algebra.prodSpec`. -/
@[simp, grind =]
theorem prodSpec_apply (π_fam : (μ : ι) → A →ₐ[R₀] F μ) (a : A) (μ : ι) :
    prodSpec π_fam a μ = π_fam μ a := (rfl)

end NaturalMaps

/-- For unital rings, `Algebra.prodSpec π_fam` is injective iff the joint kernel is trivial. -/
theorem prodSpec_injective_iff {R₀ ι A : Type*} {F : ι → Type*} [CommSemiring R₀] [Ring A]
    [Algebra R₀ A] [∀ μ, Ring (F μ)] [∀ μ, Algebra R₀ (F μ)]
    (π_fam : (μ : ι) → A →ₐ[R₀] F μ) :
    Function.Injective (prodSpec π_fam) ↔ ∀ a : A, (∀ μ : ι, π_fam μ a = 0) → a = 0 := by
  refine ⟨fun hinj a ha ↦ hinj (funext fun μ ↦ by simp [ha μ]), fun h a₁ a₂ ha ↦ ?_⟩
  rw [← sub_eq_zero]; refine h (a₁ - a₂) fun μ ↦ ?_
  rw [map_sub, sub_eq_zero]; exact congrFun ha μ

section NaturalMapLimits

variable {R₀ ι A P : Type*} {F : ι → Type*} [CommSemiring R₀] [Semiring A] [Algebra R₀ A]
  [∀ μ, Semiring (F μ)] [∀ μ, Algebra R₀ (F μ)] [Semiring P] [Algebra R₀ P]

/-- Oh's limit map `Γ = π₁ ∘ γ⁻¹ : (prodSpec π_fam).range →ₐ[R₀] P`. -/
noncomputable def specLimitMap (π_fam : (μ : ι) → A →ₐ[R₀] F μ) (π₁ : A →ₐ[R₀] P)
    (hinj : Function.Injective (prodSpec π_fam)) : (prodSpec π_fam).range →ₐ[R₀] P :=
  π₁.comp (AlgEquiv.ofInjective (prodSpec π_fam) hinj).symm.toAlgHom

/-- Evaluation of `Algebra.specLimitMap` on `⟨prodSpec π_fam a, ha⟩`. -/
@[simp, grind =]
theorem specLimitMap_apply (π_fam : (μ : ι) → A →ₐ[R₀] F μ) (π₁ : A →ₐ[R₀] P)
    (hinj : Function.Injective (prodSpec π_fam)) (a : A)
    (ha : prodSpec π_fam a ∈ (prodSpec π_fam).range := (prodSpec π_fam).mem_range_self a) :
    specLimitMap π_fam π₁ hinj ⟨prodSpec π_fam a, ha⟩ = π₁ a := by
  have heq : AlgEquiv.ofInjective (prodSpec π_fam) hinj a = ⟨prodSpec π_fam a, ha⟩ :=
    Subtype.ext (AlgEquiv.ofInjective_apply (prodSpec π_fam) hinj a)
  rw [specLimitMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← heq, AlgEquiv.symm_apply_apply]

/-- Evaluation of `Algebra.specLimitMap` on `x` equal to `prodSpec π_fam a`. -/
theorem specLimitMap_apply_of_eq {π_fam : (μ : ι) → A →ₐ[R₀] F μ} {π₁ : A →ₐ[R₀] P}
    {hinj : Function.Injective (prodSpec π_fam)} {x : (prodSpec π_fam).range} {a : A}
    (hx : (x : Π μ, F μ) = prodSpec π_fam a) : specLimitMap π_fam π₁ hinj x = π₁ a := by
  have hsub : x = ⟨prodSpec π_fam a, (prodSpec π_fam).mem_range_self a⟩ := Subtype.ext hx
  rw [hsub, specLimitMap_apply]

/-- Factorization `(specLimitMap π_fam π₁ hinj).comp (prodSpec π_fam).rangeRestrict = π₁`. -/
theorem specLimitMap_comp_rangeRestrict (π_fam : (μ : ι) → A →ₐ[R₀] F μ) (π₁ : A →ₐ[R₀] P)
    (hinj : Function.Injective (prodSpec π_fam)) :
    (specLimitMap π_fam π₁ hinj).comp (prodSpec π_fam).rangeRestrict = π₁ := by
  ext a; exact specLimitMap_apply_of_eq (AlgHom.coe_codRestrict _ _ _ a)

/-- Uniqueness of `Algebra.specLimitMap`. -/
theorem eq_specLimitMap_iff (π_fam : (μ : ι) → A →ₐ[R₀] F μ) (π₁ : A →ₐ[R₀] P)
    (hinj : Function.Injective (prodSpec π_fam)) {g : (prodSpec π_fam).range →ₐ[R₀] P} :
    g = specLimitMap π_fam π₁ hinj ↔ g.comp (prodSpec π_fam).rangeRestrict = π₁ := by
  refine ⟨fun hg ↦ hg ▸ specLimitMap_comp_rangeRestrict π_fam π₁ hinj, fun hg ↦ ?_⟩
  ext ⟨y, a, hy⟩
  have hsub : (⟨y, ⟨a, hy⟩⟩ : (prodSpec π_fam).range) = (prodSpec π_fam).rangeRestrict a :=
    Subtype.ext hy.symm
  rw [hsub, specLimitMap_apply_of_eq (AlgHom.coe_codRestrict _ _ _ a)]
  exact AlgHom.congr_fun hg a

/-- Surjectivity of `Algebra.specLimitMap` whenever `π₁` is surjective. -/
theorem specLimitMap_surjective (π_fam : (μ : ι) → A →ₐ[R₀] F μ) (π₁ : A →ₐ[R₀] P)
    (hinj : Function.Injective (prodSpec π_fam)) (hsurj : Function.Surjective π₁) :
    Function.Surjective (specLimitMap π_fam π₁ hinj) := fun p ↦
  let ⟨a, ha⟩ := hsurj p
  ⟨⟨prodSpec π_fam a, (prodSpec π_fam).mem_range_self a⟩, by rw [specLimitMap_apply, ha]⟩

/-- Oh's natural map `\widehat{Γ} = Γ ∘ \widehat{} : B →ₐ[R₀] P`. -/
noncomputable def hatSpecLimitMap {B : Type*} [Semiring B] [Algebra R₀ B]
    {π_fam : (μ : ι) → A →ₐ[R₀] F μ} (σ : B →ₐ[R₀] Π μ : ι, F μ) (π₁ : A →ₐ[R₀] P)
    (hinj : Function.Injective (prodSpec π_fam)) (hle : σ.range ≤ (prodSpec π_fam).range) :
    B →ₐ[R₀] P :=
  (specLimitMap π_fam π₁ hinj).comp
    (σ.codRestrict (prodSpec π_fam).range fun b ↦ hle (σ.mem_range_self b))

/-- Evaluation of `Algebra.hatSpecLimitMap` on `b : B` when `prodSpec π_fam a = σ b`. -/
theorem hatSpecLimitMap_apply {B : Type*} [Semiring B] [Algebra R₀ B]
    {π_fam : (μ : ι) → A →ₐ[R₀] F μ} {σ : B →ₐ[R₀] Π μ : ι, F μ} {π₁ : A →ₐ[R₀] P}
    {hinj : Function.Injective (prodSpec π_fam)} {hle : σ.range ≤ (prodSpec π_fam).range}
    {b : B} {a : A} (h : prodSpec π_fam a = σ b) :
    hatSpecLimitMap σ π₁ hinj hle b = π₁ a :=
  specLimitMap_apply_of_eq h.symm

/-- Algebra-homomorphism composition law for `Algebra.hatSpecLimitMap`. -/
theorem hatSpecLimitMap_comp {B : Type*} [Semiring B] [Algebra R₀ B]
    {π_fam : (μ : ι) → A →ₐ[R₀] F μ} (σ : B →ₐ[R₀] Π μ : ι, F μ) (π₁ : A →ₐ[R₀] P)
    (hinj : Function.Injective (prodSpec π_fam)) (hle : σ.range ≤ (prodSpec π_fam).range)
    {φ : B →ₐ[R₀] A} (hφ : (prodSpec π_fam).comp φ = σ) :
    hatSpecLimitMap σ π₁ hinj hle = π₁.comp φ :=
  AlgHom.ext fun b ↦ hatSpecLimitMap_apply (AlgHom.congr_fun hφ b)

/-- Ring-homomorphism composition law for `Algebra.hatSpecLimitMap`. -/
theorem hatSpecLimitMap_toRingHom_comp {B : Type*} [Semiring B] [Algebra R₀ B]
    {π_fam : (μ : ι) → A →ₐ[R₀] F μ} (σ : B →ₐ[R₀] Π μ : ι, F μ) (π₁ : A →ₐ[R₀] P)
    (hinj : Function.Injective (prodSpec π_fam)) (hle : σ.range ≤ (prodSpec π_fam).range)
    {φ : B →+* A} (hφ : ∀ b : B, prodSpec π_fam (φ b) = σ b) :
    (hatSpecLimitMap σ π₁ hinj hle : B →+* P) = (π₁ : A →+* P).comp φ :=
  RingHom.ext fun b ↦ hatSpecLimitMap_apply (hle := hle) (hφ b)

/-- Surjectivity of `Algebra.hatSpecLimitMap` when `π₁` is surjective and
`(prodSpec π_fam).range ≤ σ.range`. -/
theorem hatSpecLimitMap_surjective {B : Type*} [Semiring B] [Algebra R₀ B]
    {π_fam : (μ : ι) → A →ₐ[R₀] F μ} (σ : B →ₐ[R₀] Π μ : ι, F μ) (π₁ : A →ₐ[R₀] P)
    (hinj : Function.Injective (prodSpec π_fam)) (hle : σ.range ≤ (prodSpec π_fam).range)
    (hsurj : Function.Surjective π₁) (hge : (prodSpec π_fam).range ≤ σ.range) :
    Function.Surjective (hatSpecLimitMap σ π₁ hinj hle) := by
  intro p; obtain ⟨a, rfl⟩ := hsurj p
  obtain ⟨b, hb⟩ := hge ((prodSpec π_fam).mem_range_self a)
  exact ⟨b, hatSpecLimitMap_apply hb.symm⟩

end NaturalMapLimits

private lemma asIdeal_span_map_le {A C : Type*} [Ring A] [CommRing C] (φ : A →+* C) (G : Set A)
    (J : Ideal C) (hG : ∀ g ∈ G, φ g ∈ J) : (TwoSidedIdeal.span G).asIdeal.map φ ≤ J := by
  refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
  change x ∈ TwoSidedIdeal.span G at hx; rw [Ideal.mem_comap]
  induction hx using TwoSidedIdeal.span_induction with
  | mem _ hz => exact hG _ hz
  | zero => rw [map_zero]; exact J.zero_mem
  | add _ _ _ _ ihx ihy => rw [map_add]; exact J.add_mem ihx ihy
  | neg _ _ ihx => rw [map_neg]; exact J.neg_mem ihx
  | left_absorb _ _ _ ihx => rw [map_mul]; exact J.mul_mem_left _ ihx
  | right_absorb _ _ _ ihx => rw [map_mul]; exact J.mul_mem_right _ ihx

section NaturalMapPoisson

variable {R₀ ι A P B : Type*} {F : ι → Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
  [∀ μ, Ring (F μ)] [∀ μ, Algebra R₀ (F μ)] [CommRing P] [Algebra R₀ P]
  [Ring B] [Algebra R₀ B]

/-- Ideal pushforward along `hatSpecLimitMap`: when `π₁` is a central-regular quantization with
parameter `ħ` and `J : TwoSidedIdeal B` has matching limit image with an `ħ`-saturated
`I : TwoSidedIdeal A`, `J.asIdeal.map hatSpecLimitMap` is a Poisson ideal. -/
theorem hatSpecLimitMap_map_isPoissonIdeal {π_fam : (μ : ι) → A →ₐ[R₀] F μ}
    (σ : B →ₐ[R₀] Π μ : ι, F μ) {π₁ : A →ₐ[R₀] P} {ħ : A}
    (hπ₁ : π₁.IsCentralRegularQuantization ħ)
    (hinj : Function.Injective (prodSpec π_fam)) (hle : σ.range ≤ (prodSpec π_fam).range)
    {J : TwoSidedIdeal B} {I : TwoSidedIdeal A} (hI : I.IsParamSaturated ħ)
    (hJI : ∀ b ∈ J, ∃ a ∈ I, prodSpec π_fam a = σ b)
    (hIJ : ∀ a ∈ I, π₁ a ∈ J.asIdeal.map (hatSpecLimitMap σ π₁ hinj hle : B →+* P)) :
    hπ₁.semiclassicalPoissonBracket.IsPoissonIdeal
      (J.asIdeal.map (hatSpecLimitMap σ π₁ hinj hle : B →+* P)) := by
  have heq : J.asIdeal.map (hatSpecLimitMap σ π₁ hinj hle : B →+* P) =
      I.asIdeal.map (π₁ : A →+* P) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun b hb ↦ ?_)
      (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
    · obtain ⟨a, haI, haeq⟩ := hJI b (TwoSidedIdeal.mem_asIdeal.mp hb)
      rw [Ideal.mem_comap, RingHom.coe_coe, hatSpecLimitMap_apply haeq]
      exact Ideal.mem_map_of_mem (π₁ : A →+* P) (TwoSidedIdeal.mem_asIdeal.mpr haI)
    · exact hIJ a (TwoSidedIdeal.mem_asIdeal.mp ha)
  rw [heq]; exact hπ₁.map_isPoissonIdeal hI

/-- Specialization of `hatSpecLimitMap_map_isPoissonIdeal` via a ring homomorphism lift
`φ : B →+* A` satisfying `prodSpec π_fam (φ b) = σ b`, whenever `J.map φ` is `ħ`-saturated. -/
theorem hatSpecLimitMap_map_isPoissonIdeal_of_lift {π_fam : (μ : ι) → A →ₐ[R₀] F μ}
    (σ : B →ₐ[R₀] Π μ : ι, F μ) {π₁ : A →ₐ[R₀] P} {ħ : A}
    (hπ₁ : π₁.IsCentralRegularQuantization ħ)
    (hinj : Function.Injective (prodSpec π_fam)) (hle : σ.range ≤ (prodSpec π_fam).range)
    (φ : B →+* A) (hφ : ∀ b : B, prodSpec π_fam (φ b) = σ b)
    {J : TwoSidedIdeal B} (hSat : (J.map φ).IsParamSaturated ħ) :
    hπ₁.semiclassicalPoissonBracket.IsPoissonIdeal
      (J.asIdeal.map (hatSpecLimitMap σ π₁ hinj hle : B →+* P)) := by
  have hle_map : (J.map φ).asIdeal.map (π₁ : A →+* P) ≤
      J.asIdeal.map (hatSpecLimitMap σ π₁ hinj hle : B →+* P) :=
    asIdeal_span_map_le (π₁ : A →+* P) _ _ fun a ⟨b, hb, hab⟩ ↦ by
      rw [← hab, RingHom.coe_coe, ← hatSpecLimitMap_apply (hle := hle) (hφ b)]
      exact Ideal.mem_map_of_mem _ (TwoSidedIdeal.mem_asIdeal.mpr hb)
  exact hatSpecLimitMap_map_isPoissonIdeal σ hπ₁ hinj hle hSat
    (fun b hb ↦ ⟨φ b, TwoSidedIdeal.subset_span ⟨b, hb, rfl⟩, hφ b⟩)
    (fun a ha ↦ hle_map
      (Ideal.mem_map_of_mem (π₁ : A →+* P) (TwoSidedIdeal.mem_asIdeal.mpr ha)))

end NaturalMapPoisson

section LaurentInjectivity

open LaurentPolynomial

/-- Joint injectivity of `π : (i : ι) → A → F i` when `A` has an `S[T;T⁻¹]`-basis `b` over a
domain `S`, `(Set.range μ).Infinite`, and each `π i` expands evaluated basis coordinates against
an `S`-linearly independent family `v i : κ → F i`. -/
theorem pi_injective_of_laurentBasis {S ι κ A : Type*} {F : ι → Type*}
    [CommRing S] [IsDomain S] [AddCommMonoid A] [Module S[T;T⁻¹] A]
    [∀ i, AddCommMonoid (F i)] [∀ i, Module S (F i)]
    (μ : ι → Sˣ) (hμ : (Set.range μ).Infinite) (b : Module.Basis κ S[T;T⁻¹] A)
    (v : (i : ι) → κ → F i) (hv : ∀ i : ι, LinearIndependent S (v i))
    (π : (i : ι) → A → F i)
    (hπ : ∀ (i : ι) (a : A),
      π i a = (b.repr a).sum fun k p ↦ (eval₂ (RingHom.id S) (μ i) p) • v i k) :
    Function.Injective (fun a i ↦ π i a) := by
  intro a₁ a₂ hpi
  have heval : ∀ (k : κ) (i : ι), eval₂ (RingHom.id S) (μ i) (b.repr a₁ k) =
      eval₂ (RingHom.id S) (μ i) (b.repr a₂ k) := by
    intro k i
    let ev : S[T;T⁻¹] →+* S := eval₂ (RingHom.id S) (μ i)
    have hsum :
        Finsupp.linearCombination S (v i) ((b.repr a₁).mapRange ev (map_zero ev)) =
          Finsupp.linearCombination S (v i) ((b.repr a₂).mapRange ev (map_zero ev)) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun k' c ↦ c • v i k')
          (fun k' ↦ zero_smul S (v i k')),
        Finsupp.sum_mapRange_index (h := fun k' c ↦ c • v i k')
          (fun k' ↦ zero_smul S (v i k')), ← hπ i a₁, ← hπ i a₂]
      exact congrFun hpi i
    exact DFunLike.congr_fun
      ((linearIndependent_iff_injective_finsuppLinearCombination.mp (hv i)) hsum) k
  exact b.repr.injective <| Finsupp.ext fun k ↦
    RingHom.laurent_eval₂_family_injective (RingHom.id S) Function.injective_id μ hμ
      (funext (heval k))

/-- Injectivity of `Algebra.prodSpec π_fam` (`[Oh12, Lemma 1.2]`) from an `S[T;T⁻¹]`-basis `b`
and an infinite family of units `μ : ι → Sˣ`. -/
theorem prodSpec_injective_of_laurentBasis {R₀ S ι κ A : Type*} {F : ι → Type*}
    [CommSemiring R₀] [CommRing S] [IsDomain S] [Semiring A] [Algebra R₀ A]
    [Module S[T;T⁻¹] A] [∀ i, Semiring (F i)] [∀ i, Algebra R₀ (F i)] [∀ i, Module S (F i)]
    (μ : ι → Sˣ) (hμ : (Set.range μ).Infinite) (b : Module.Basis κ S[T;T⁻¹] A)
    (v : (i : ι) → κ → F i) (hv : ∀ i : ι, LinearIndependent S (v i))
    (π_fam : (i : ι) → A →ₐ[R₀] F i)
    (hπ : ∀ (i : ι) (a : A),
      π_fam i a = (b.repr a).sum fun k p ↦ (eval₂ (RingHom.id S) (μ i) p) • v i k) :
    Function.Injective (prodSpec π_fam) := by
  have hinj := pi_injective_of_laurentBasis μ hμ b v hv (fun i a ↦ π_fam i a) hπ
  exact fun a₁ a₂ ha ↦ hinj (funext fun i ↦ congrFun ha i)

/-- Semilinear variant of `Algebra.prodSpec_injective_of_laurentBasis`. -/
theorem prodSpec_injective_of_laurentBasis_semilinear {R₀ S ι κ A : Type*} {F : ι → Type*}
    [CommSemiring R₀] [CommRing S] [IsDomain S] [Semiring A] [Algebra R₀ A]
    [Module S[T;T⁻¹] A] [∀ i, Semiring (F i)] [∀ i, Algebra R₀ (F i)] [∀ i, Module S (F i)]
    (μ : ι → Sˣ) (hμ : (Set.range μ).Infinite) (b : Module.Basis κ S[T;T⁻¹] A)
    (π_fam : (i : ι) → A →ₐ[R₀] F i)
    (hsmul : ∀ (i : ι) (p : S[T;T⁻¹]) (a : A),
      π_fam i (p • a) = (eval₂ (RingHom.id S) (μ i) p) • π_fam i a)
    (hv : ∀ i : ι, LinearIndependent S (fun k ↦ π_fam i (b k))) :
    Function.Injective (prodSpec π_fam) := by
  refine prodSpec_injective_of_laurentBasis μ hμ b (fun i k ↦ π_fam i (b k)) hv π_fam
    fun i a ↦ ?_
  calc
    π_fam i a = π_fam i ((b.repr a).sum fun k p ↦ p • b k) := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    _ = (b.repr a).sum fun k p ↦ π_fam i (p • b k) := by rw [Finsupp.sum, map_sum]; rfl
    _ = (b.repr a).sum fun k p ↦ (eval₂ (RingHom.id S) (μ i) p) • π_fam i (b k) :=
      Finset.sum_congr rfl fun k _ ↦ hsmul i (b.repr a k) (b k)

end LaurentInjectivity

end Algebra

/-! ### 4. `[Nontrivial R]` positive and negative saturation witnesses -/

namespace Algebra

section SeparationWitnesses

open Polynomial TauCeti

/-- Skew derivation `t * g * ∂/∂f` on `(R[t])[f]` for `g : (R[t])[f]`, where `t = C X`. -/
noncomputable def reesDiffDerivation (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) :
    SigmaDerivation (AlgHom.id R (Polynomial (Polynomial R))) where
  toFun p := C (X : Polynomial R) * g * derivative p
  map_add' p q := by rw [derivative_add, mul_add]
  map_smul' r p := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, algebraMap_apply,
      algebraMap_apply, derivative_C_mul]; ring
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AlgHom.id_apply, derivative_mul]; ring
  map_one' := by simp only [LinearMap.coe_mk, AddHom.coe_mk, derivative_one, mul_zero]

/-- Parametric differential Ore extension `(R[t])[f][e; id, t * g ∂/∂f]`. -/
abbrev ReesDiffOre (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) : Type _ :=
  OreExtension (AlgHom.id R (Polynomial (Polynomial R))) (reesDiffDerivation R g)

/-- The deformation parameter `t` inside `ReesDiffOre R g`. -/
noncomputable def reesDiffParam (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) :
    ReesDiffOre R g := OreExtension.C (C (X : Polynomial R))

/-- The polynomial coordinate generator `f` inside `ReesDiffOre R g`. -/
noncomputable def reesDiffF (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) :
    ReesDiffOre R g := OreExtension.C (X : Polynomial (Polynomial R))

/-- The differential Ore variable `e` inside `ReesDiffOre R g`. -/
noncomputable def reesDiffE (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) :
    ReesDiffOre R g := OreExtension.X

@[simp]
private theorem reesDiffDerivation_apply {R : Type*} [CommRing R]
    (g p : Polynomial (Polynomial R)) :
    reesDiffDerivation R g p = C (X : Polynomial R) * g * derivative p := (rfl)

/-- Ore commutation relation `e * f - f * e = t * C g` in `ReesDiffOre R g`. -/
theorem reesDiffE_mul_reesDiffF_sub {R : Type*} [CommRing R] (g : Polynomial (Polynomial R)) :
    reesDiffE R g * reesDiffF R g - reesDiffF R g * reesDiffE R g =
      reesDiffParam R g * OreExtension.C g := by
  have h := OreExtension.X_mul_C (σ := AlgHom.id R (Polynomial (Polynomial R)))
    (δ := reesDiffDerivation R g) X
  rw [AlgHom.id_apply, reesDiffDerivation_apply, derivative_X, mul_one, OreExtension.C_mul] at h
  exact sub_eq_of_eq_add' h

/-- Centrality of `reesDiffParam R g` in `ReesDiffOre R g`. -/
theorem reesDiffParam_mem_center (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) :
    reesDiffParam R g ∈ Subalgebra.center R (ReesDiffOre R g) := by
  rw [Subalgebra.mem_center_iff]; intro p
  induction p using OreExtension.induction_on_mul with
  | C a => rw [reesDiffParam, ← OreExtension.C_mul, ← OreExtension.C_mul, mul_comm]
  | X =>
    have h := OreExtension.X_mul_C (σ := AlgHom.id R (Polynomial (Polynomial R)))
      (δ := reesDiffDerivation R g) (C X)
    simp only [AlgHom.id_apply, reesDiffDerivation_apply, derivative_C, mul_zero,
      map_zero, add_zero] at h
    simpa only [reesDiffParam] using h
  | add _ _ ha hb => rw [mul_add, add_mul, ha, hb]
  | mul a _ ha hb => rw [mul_assoc a, hb, ← mul_assoc, ha, mul_assoc]

/-- Left-regularity of `reesDiffParam R g` on `ReesDiffOre R g`. -/
theorem reesDiffParam_mul_injective (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) :
    Function.Injective (fun p : ReesDiffOre R g ↦ reesDiffParam R g * p) := by
  intro p q hpq; apply OreExtension.ext; intro n; ext m k
  have hc := congrArg (fun z : ReesDiffOre R g ↦ ((OreExtension.coeff z n).coeff m).coeff
    (k + 1)) hpq
  simpa only [reesDiffParam, OreExtension.coeff_C_mul, coeff_C_mul, coeff_X_mul] using hc

private noncomputable def reesDiffLift {R : Type*} [CommRing R] (g : Polynomial (Polynomial R))
    (φ : Polynomial (Polynomial R) →ₐ[R] Polynomial R)
    (hφ : ∀ a : Polynomial (Polynomial R), φ (reesDiffDerivation R g a) = 0) :
    ReesDiffOre R g →ₐ[R] Polynomial (Polynomial R) :=
  OreExtension.liftAlgHom (CAlgHom.comp φ) X fun a ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, CAlgHom_apply,
      CAlgHom_apply, CAlgHom_apply, AlgHom.id_apply, hφ a, map_zero, add_zero, mul_comm]

private theorem coeff_reesDiffLift {R : Type*} [CommRing R] {g : Polynomial (Polynomial R)}
    {φ : Polynomial (Polynomial R) →ₐ[R] Polynomial R}
    (hφ : ∀ a, φ (reesDiffDerivation R g a) = 0) (p : ReesDiffOre R g) (n : ℕ) :
    (reesDiffLift g φ hφ p).coeff n = φ (OreExtension.coeff p n) := by
  induction p using OreExtension.induction_on with
  | zero => simp
  | add k a q _ _ ih =>
    have hmon : reesDiffLift g φ hφ (OreExtension.monomial k a) = monomial k (φ a) := by
      rw [← OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, reesDiffLift,
        OreExtension.liftAlgHom_C, OreExtension.liftAlgHom_X, AlgHom.comp_apply,
        CAlgHom_apply, C_mul_X_pow_eq_monomial]
    rw [map_add, coeff_add, OreExtension.coeff_add, map_add, ih, hmon,
      coeff_monomial, OreExtension.coeff_monomial]
    split_ifs <;> simp [*]

private lemma reesDiffOre_exists_C_mul {R : Type*} [CommRing R] {g c : Polynomial (Polynomial R)}
    {p : ReesDiffOre R g} (h : ∀ n, ∃ a, c * a = OreExtension.coeff p n) :
    ∃ q : ReesDiffOre R g, OreExtension.C c * q = p := by
  classical
  choose a ha using h
  refine ⟨∑ n ∈ p.toFinsupp.support, OreExtension.monomial n (a n), OreExtension.ext fun n ↦ ?_⟩
  rw [OreExtension.coeff_C_mul, OreExtension.finsetSum_coeff]
  simp only [OreExtension.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hn
  · exact ha n
  · rw [mul_zero, OreExtension.coeff_def, Finsupp.notMem_support_iff.mp hn]

/-- Semiclassical zero-parameter specialization `ReesDiffOre R g →ₐ[R] R[f][e]` (`t ↦ 0`). -/
noncomputable def reesDiffSpecializationZero (R : Type*) [CommRing R]
    (g : Polynomial (Polynomial R)) : ReesDiffOre R g →ₐ[R] Polynomial (Polynomial R) :=
  reesDiffLift g (mapAlgHom (aeval (0 : R))) fun a ↦ by
    rw [reesDiffDerivation_apply, map_mul, map_mul, coe_mapAlgHom, map_C,
      AlgHom.coe_toRingHom, aeval_X, C_0, zero_mul, zero_mul]

/-- Evaluation of `reesDiffSpecializationZero R g` on `t`, `f`, and `e`. -/
@[simp, grind =]
theorem reesDiffSpecializationZero_param (R : Type*) [CommRing R]
    (g : Polynomial (Polynomial R)) :
    reesDiffSpecializationZero R g (reesDiffParam R g) = 0 := by
  rw [reesDiffParam, reesDiffSpecializationZero, reesDiffLift, OreExtension.liftAlgHom_C,
    AlgHom.comp_apply, CAlgHom_apply, coe_mapAlgHom, map_C, AlgHom.coe_toRingHom, aeval_X,
    C_0, C_0]

@[simp, grind =]
theorem reesDiffSpecializationZero_f (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) :
    reesDiffSpecializationZero R g (reesDiffF R g) = C X := by
  rw [reesDiffF, reesDiffSpecializationZero, reesDiffLift, OreExtension.liftAlgHom_C,
    AlgHom.comp_apply, CAlgHom_apply, coe_mapAlgHom, map_X]

@[simp, grind =]
theorem reesDiffSpecializationZero_e (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) :
    reesDiffSpecializationZero R g (reesDiffE R g) = X := by
  rw [reesDiffE, reesDiffSpecializationZero, reesDiffLift, OreExtension.liftAlgHom_X]

/-- Surjectivity of `reesDiffSpecializationZero R g` onto `Polynomial (Polynomial R)`. -/
theorem reesDiffSpecializationZero_surjective (R : Type*) [CommRing R]
    (g : Polynomial (Polynomial R)) : Function.Surjective (reesDiffSpecializationZero R g) := by
  intro q
  refine ⟨∑ n ∈ q.support, OreExtension.monomial n ((q.coeff n).map C),
    AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_⟩
  rw [reesDiffSpecializationZero, coeff_reesDiffLift, OreExtension.finsetSum_coeff]
  simp only [OreExtension.coeff_monomial, apply_ite (mapAlgHom _), map_zero, Finset.sum_ite_eq']
  split_ifs with hn
  · refine AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ ?_
    rw [coe_mapAlgHom, coeff_map, coeff_map, AlgHom.coe_toRingHom, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
  · exact (notMem_support_iff.mp hn).symm

/-- Kernel identification `RingHom.ker (reesDiffSpecializationZero R g) = Ideal.span {t}`. -/
theorem ker_reesDiffSpecializationZero (R : Type*) [CommRing R] (g : Polynomial (Polynomial R)) :
    RingHom.ker (reesDiffSpecializationZero R g : ReesDiffOre R g →+* Polynomial (Polynomial R)) =
      Ideal.span {reesDiffParam R g} := by
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at hp
    obtain ⟨q, hpq⟩ := reesDiffOre_exists_C_mul (c := C X) (p := p) fun n ↦
      ⟨∑ m ∈ (OreExtension.coeff p n).support, monomial m ((OreExtension.coeff p n).coeff m).divX,
        AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ by
          rw [coeff_C_mul, ← lcoeff_apply, map_sum]
          simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
          split_ifs with hm
          · have h0 := congrArg (fun z : Polynomial (Polynomial R) ↦ (z.coeff n).coeff m) hp
            rw [coeff_zero, coeff_zero, reesDiffSpecializationZero, coeff_reesDiffLift,
              coe_mapAlgHom, coeff_map, AlgHom.coe_toRingHom, aeval_def, eval₂_at_zero,
              Algebra.algebraMap_self, RingHom.id_apply] at h0
            simpa [h0] using X_mul_divX_add ((OreExtension.coeff p n).coeff m)
          · rw [mul_zero, notMem_support_iff.mp hm]⟩
    rw [Ideal.mem_span_singleton']
    exact ⟨q, (Subalgebra.mem_center_iff.mp (reesDiffParam_mem_center R g) q).trans hpq⟩
  · rintro _ rfl; exact reesDiffSpecializationZero_param R g

/-- `reesDiffSpecializationZero R g` is a central-regular quantization with parameter `t`. -/
theorem isCentralRegularQuantization_reesDiffSpecializationZero (R : Type*) [CommRing R]
    (g : Polynomial (Polynomial R)) :
    (reesDiffSpecializationZero R g).IsCentralRegularQuantization (reesDiffParam R g) :=
  AlgHom.isCentralRegularQuantization_of_ker_eq_span (reesDiffParam_mem_center R g)
    (reesDiffParam_mul_injective R g) (reesDiffSpecializationZero_surjective R g)
    (ker_reesDiffSpecializationZero R g)

/-- Semiclassical bracket `{e, f} = π (C g)` under `reesDiffSpecializationZero R g`. -/
theorem semiclassicalPoissonBracket_reesDiffSpecializationZero_e_f (R : Type*) [CommRing R]
    (g : Polynomial (Polynomial R)) :
    (isCentralRegularQuantization_reesDiffSpecializationZero R g).semiclassicalPoissonBracket
        X (C X) = reesDiffSpecializationZero R g (OreExtension.C g) := by
  let hπ := isCentralRegularQuantization_reesDiffSpecializationZero R g
  have hdiv : hπ.commutatorDiv (reesDiffE R g) (reesDiffF R g) = OreExtension.C g :=
    (hπ.eq_commutatorDiv_iff.mpr (reesDiffE_mul_reesDiffF_sub g).symm).symm
  rw [← reesDiffSpecializationZero_e R g, ← reesDiffSpecializationZero_f R g,
    hπ.semiclassicalPoissonBracket_mk, hdiv]

private noncomputable def evalZeroBaseAlgHom (R : Type*) [CommRing R] :
    Polynomial (Polynomial R) →ₐ[R] Polynomial R where
  __ := evalRingHom (0 : Polynomial R)
  commutes' r := by
    change eval (0 : Polynomial R) (algebraMap R (Polynomial (Polynomial R)) r) =
      algebraMap R (Polynomial R) r
    rw [algebraMap_apply, eval_C]

private noncomputable def reesLogEvalFZero (R : Type*) [CommRing R] :
    ReesDiffOre R X →ₐ[R] Polynomial (Polynomial R) :=
  reesDiffLift X (evalZeroBaseAlgHom R) fun a ↦ by
    change eval (0 : Polynomial R) (reesDiffDerivation R X a) = 0
    rw [reesDiffDerivation_apply, eval_mul, eval_mul, eval_X, mul_zero, zero_mul]

private theorem reesLogEvalFZero_C {R : Type*} [CommRing R] (a : Polynomial (Polynomial R)) :
    reesLogEvalFZero R (OreExtension.C a) = C (eval (0 : Polynomial R) a) := by
  rw [reesLogEvalFZero, reesDiffLift, OreExtension.liftAlgHom_C, AlgHom.comp_apply, CAlgHom_apply]
  rfl

private theorem span_reesDiffF_eq_ker {R : Type*} [CommRing R] :
    TwoSidedIdeal.span {reesDiffF R X} = TwoSidedIdeal.ker (reesLogEvalFZero R) := by
  refine le_antisymm (TwoSidedIdeal.span_le.mpr ?_) fun p hp ↦ ?_
  · rintro _ rfl
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, reesDiffF, reesLogEvalFZero_C, eval_X, C_0]
  · rw [TwoSidedIdeal.mem_ker] at hp
    obtain ⟨q, hpq⟩ := reesDiffOre_exists_C_mul (c := X) (p := p) fun n ↦
      ⟨(OreExtension.coeff p n).divX, by
        have h0 := congrArg (fun z : Polynomial (Polynomial R) ↦ z.coeff n) hp
        rw [coeff_zero, reesLogEvalFZero, coeff_reesDiffLift] at h0
        change eval (0 : Polynomial R) (OreExtension.coeff p n) = 0 at h0
        rw [← coeff_zero_eq_eval_zero] at h0
        simpa [h0] using X_mul_divX_add (OreExtension.coeff p n)⟩
    exact hpq ▸ TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.subset_span (Set.mem_singleton (reesDiffF R X)))

/-- Positive witness: on `ReesDiffOre R X`, `TwoSidedIdeal.span {f}` is `t`-saturated. -/
theorem isParamSaturated_span_reesDiffF (R : Type*) [CommRing R] :
    (TwoSidedIdeal.span {reesDiffF R X}).IsParamSaturated (reesDiffParam R X) := by
  have hparam : reesLogEvalFZero R (reesDiffParam R X) = C X := by
    rw [reesDiffParam, reesLogEvalFZero_C, eval_C]
  rw [span_reesDiffF_eq_ker]; intro q hq
  rw [TwoSidedIdeal.mem_ker, map_mul, hparam] at hq; rw [TwoSidedIdeal.mem_ker]
  ext n k
  have hn := congrArg (fun z : Polynomial (Polynomial R) ↦ (z.coeff n).coeff (k + 1)) hq
  simpa only [coeff_C_mul, coeff_X_mul, coeff_zero] using hn

/-- Under `reesDiffSpecializationZero R X`, `TwoSidedIdeal.span {f}` maps onto
`Ideal.span {C X} ⊆ R[f][e]`. -/
theorem map_span_reesDiffF_eq (R : Type*) [CommRing R] :
    (TwoSidedIdeal.span {reesDiffF R X}).asIdeal.map
        (reesDiffSpecializationZero R X : ReesDiffOre R X →+* Polynomial (Polynomial R)) =
      Ideal.span {C (X : Polynomial R)} := by
  refine le_antisymm (asIdeal_span_map_le _ _ _ ?_) (Ideal.span_le.mpr ?_)
  · rintro _ rfl; rw [AlgHom.coe_toRingHom, reesDiffSpecializationZero_f]
    exact Ideal.mem_span_singleton_self _
  · rintro _ rfl; rw [← reesDiffSpecializationZero_f R X]
    exact Ideal.mem_map_of_mem _
      (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_singleton _)))

/-- Positive witness over `[Nontrivial R]`: on `ReesDiffOre R X`,
`I := TwoSidedIdeal.span {f}` is proper, nonzero, and `t`-saturated, and `I.asIdeal.map π` in
`R[f][e]` is a proper nonzero Poisson ideal. -/
theorem exists_isParamSaturated_map_isPoissonIdeal_nontrivial (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ (I : TwoSidedIdeal (ReesDiffOre R X)),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.IsParamSaturated (reesDiffParam R X) ∧
        let P_I := I.asIdeal.map
          (reesDiffSpecializationZero R X : ReesDiffOre R X →+* Polynomial (Polynomial R))
        P_I ≠ ⊥ ∧ P_I ≠ ⊤ ∧
          (isCentralRegularQuantization_reesDiffSpecializationZero R
            X).semiclassicalPoissonBracket.IsPoissonIdeal P_I := by
  have hI_sat := isParamSaturated_span_reesDiffF R
  have hI_poiss :=
    (isCentralRegularQuantization_reesDiffSpecializationZero R X).map_isPoissonIdeal hI_sat
  have hmap := map_span_reesDiffF_eq R
  have hPI_ne_bot : Ideal.span {C (X : Polynomial R)} ≠ ⊥ := fun hbot ↦ by
    have hx : C (X : Polynomial R) = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self _)
    simpa using congrArg (fun z : Polynomial (Polynomial R) ↦ (z.coeff 0).coeff 1) hx
  have hPI_ne_top : Ideal.span {C (X : Polynomial R)} ≠ ⊤ := fun htop ↦ by
    obtain ⟨_, hq⟩ := Ideal.mem_span_singleton.mp
      (htop ▸ Submodule.mem_top : (1 : Polynomial (Polynomial R)) ∈ _)
    simpa using congrArg (fun z : Polynomial (Polynomial R) ↦ (z.coeff 0).coeff 0) hq
  refine ⟨TwoSidedIdeal.span {reesDiffF R X},
    fun hbot ↦ hPI_ne_bot (by rw [← hmap, hbot, TwoSidedIdeal.bot_asIdeal, Ideal.map_bot]),
    fun htop ↦ hPI_ne_top (by rw [← hmap, htop, TwoSidedIdeal.top_asIdeal, Ideal.map_top]),
    hI_sat, hmap ▸ hPI_ne_bot, hmap ▸ hPI_ne_top, hI_poiss⟩

/-- Under `reesDiffSpecializationZero R 1`, `TwoSidedIdeal.span {e ^ 2, t * e}` maps onto
`Ideal.span {X ^ 2} ⊆ R[f][e]`. -/
theorem map_span_weyl_sq_param_eq (R : Type*) [CommRing R] :
    (TwoSidedIdeal.span {reesDiffE R 1 ^ 2, reesDiffParam R 1 * reesDiffE R 1}).asIdeal.map
        (reesDiffSpecializationZero R 1 : ReesDiffOre R 1 →+* Polynomial (Polynomial R)) =
      Ideal.span {(X : Polynomial (Polynomial R)) ^ 2} := by
  refine le_antisymm (asIdeal_span_map_le _ _ _ ?_) (Ideal.span_le.mpr ?_)
  · rintro _ (rfl | rfl)
    · simp only [AlgHom.coe_toRingHom, map_pow, reesDiffSpecializationZero_e]
      exact Ideal.mem_span_singleton_self _
    · simp only [AlgHom.coe_toRingHom, map_mul, reesDiffSpecializationZero_param, zero_mul]
      exact Ideal.zero_mem _
  · rintro _ rfl; rw [← reesDiffSpecializationZero_e R 1, ← map_pow]
    exact Ideal.mem_map_of_mem _
      (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Or.inl rfl)))

/-- Negative saturation witness: `TwoSidedIdeal.span {e ^ 2, t * e}` is **not** `t`-saturated. -/
theorem not_isParamSaturated_span_weyl_sq_param (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ (TwoSidedIdeal.span
        {reesDiffE R 1 ^ 2, reesDiffParam R 1 * reesDiffE R 1}).IsParamSaturated
      (reesDiffParam R 1) := by
  intro hsat
  have hmem : (X : Polynomial (Polynomial R)) ∈
      Ideal.span {(X : Polynomial (Polynomial R)) ^ 2} := by
    rw [← map_span_weyl_sq_param_eq R, ← reesDiffSpecializationZero_e R 1]
    exact Ideal.mem_map_of_mem _ (TwoSidedIdeal.mem_asIdeal.mpr
      (hsat (reesDiffE R 1) (TwoSidedIdeal.subset_span (Or.inr rfl))))
  obtain ⟨_, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have h1 := congrArg (fun z : Polynomial (Polynomial R) ↦ z.coeff 1) hq
  rw [coeff_X_one, sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero] at h1
  exact one_ne_zero h1

/-- Negative sharpness witness: on `ReesDiffOre R 1` with `(2 : R) ≠ 0`, the image of
`TwoSidedIdeal.span {e ^ 2, t * e}` is `Ideal.span {e ^ 2}`, which is **not** a Poisson ideal. -/
theorem not_isPoissonIdeal_map_span_weyl_sq_param (R : Type*) [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ (isCentralRegularQuantization_reesDiffSpecializationZero R
        1).semiclassicalPoissonBracket.IsPoissonIdeal
      ((TwoSidedIdeal.span {reesDiffE R 1 ^ 2, reesDiffParam R 1 * reesDiffE R 1}).asIdeal.map
        (reesDiffSpecializationZero R 1 : ReesDiffOre R 1 →+* Polynomial (Polynomial R))) := by
  rw [map_span_weyl_sq_param_eq R]; intro hpoiss; rw [LinearMap.isPoissonIdeal_iff] at hpoiss
  let hπ := isCentralRegularQuantization_reesDiffSpecializationZero R 1
  have hB := hpoiss (C X) ((X : Polynomial (Polynomial R)) ^ 2) (Ideal.mem_span_singleton_self _)
  have hcalc : hπ.semiclassicalPoissonBracket (C X) ((X : Polynomial (Polynomial R)) ^ 2) =
      -(2 * (X : Polynomial (Polynomial R))) := by
    have hef : hπ.semiclassicalPoissonBracket X (C X) = 1 := by
      simpa using semiclassicalPoissonBracket_reesDiffSpecializationZero_e_f R 1
    have hfe : hπ.semiclassicalPoissonBracket (C X) X = -1 := by
      rw [hπ.isPoissonBracket_semiclassicalPoissonBracket.skew, hef]
    rw [sq, hπ.isPoissonBracket_semiclassicalPoissonBracket.leibniz_right, hfe]; ring
  rw [hcalc, Ideal.neg_mem_iff] at hB
  obtain ⟨_, hq⟩ := Ideal.mem_span_singleton.mp hB
  have hcoeff1 := congrArg (fun z : Polynomial (Polynomial R) ↦ (z.coeff 1).coeff 0) hq
  have h2X : ((2 * (X : Polynomial (Polynomial R))).coeff 1).coeff 0 = (2 : R) := by
    rw [two_mul, coeff_add, coeff_X_one, coeff_add, AddMonoidAlgebra.coeff_one_zero,
      one_add_one_eq_two]
  rw [h2X, sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero, coeff_zero] at hcoeff1
  exact h2 hcoeff1

/-- Negative sharpness witness over any `[Nontrivial R]` with `[Invertible (2 : R)]`. -/
theorem not_isPoissonIdeal_map_span_weyl_sq_param_of_invertible (R : Type*) [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] :
    ¬ (TwoSidedIdeal.span
        {reesDiffE R 1 ^ 2, reesDiffParam R 1 * reesDiffE R 1}).IsParamSaturated
        (reesDiffParam R 1) ∧
      ¬ (isCentralRegularQuantization_reesDiffSpecializationZero R
          1).semiclassicalPoissonBracket.IsPoissonIdeal
        ((TwoSidedIdeal.span {reesDiffE R 1 ^ 2, reesDiffParam R 1 * reesDiffE R 1}).asIdeal.map
          (reesDiffSpecializationZero R 1 : ReesDiffOre R 1 →+* Polynomial (Polynomial R))) :=
  ⟨not_isParamSaturated_span_weyl_sq_param R,
    not_isPoissonIdeal_map_span_weyl_sq_param R fun h2 ↦
      one_ne_zero (α := R) (by simpa [h2] using (mul_invOf_self (2 : R)).symm)⟩

/-- Concrete rational specialization of the sharpness witness on `ReesDiffOre ℚ 1`. -/
theorem not_isPoissonIdeal_map_span_weyl_sq_param_rat :
    ¬ (TwoSidedIdeal.span
        {reesDiffE ℚ 1 ^ 2, reesDiffParam ℚ 1 * reesDiffE ℚ 1}).IsParamSaturated
        (reesDiffParam ℚ 1) ∧
      ¬ (isCentralRegularQuantization_reesDiffSpecializationZero ℚ
          1).semiclassicalPoissonBracket.IsPoissonIdeal
        ((TwoSidedIdeal.span
            {reesDiffE ℚ 1 ^ 2, reesDiffParam ℚ 1 * reesDiffE ℚ 1}).asIdeal.map
          (reesDiffSpecializationZero ℚ 1 :
            ReesDiffOre ℚ 1 →+* Polynomial (Polynomial ℚ))) :=
  not_isPoissonIdeal_map_span_weyl_sq_param_of_invertible ℚ

end SeparationWitnesses

end Algebra

end
