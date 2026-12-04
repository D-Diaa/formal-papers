module

public import PaperLib.RingTheory.Artinian.GorensteinSocle

import PaperLib.RingTheory.Gorenstein.CanonicalModule
import PaperLib.RingTheory.Ideal.TrivSqZeroExt.Ideal

/-!
# Self-Duality and Nagata–Reiten Idealization

Let `(R, 𝔪)` be a commutative local ring and `ω` a symmetric `R`-bimodule (`TrivSqZeroExt R ω`
denotes the Nagata idealization `R ⋉ ω` on `R ⊕ ω` with multiplication
`(r, u) * (r', u') = (r * r', r • u' + r' • u)` and projection
`TrivSqZeroExt.fstHom R R ω : R ⋉ ω →ₐ[R] R`).

Building on `PaperLib.RingTheory.Gorenstein.CanonicalModule` (`Module.IsCanonicalModule`,
`IsLocalRing.IsGorensteinArtin`, `Ideal.socle`, `Module.IsCanonicalModule.nonempty_linearEquiv`,
`Module.IsCanonicalModule.faithfulSMul`, `Module.IsCanonicalModule.lsmul_bijective`, and
`Module.IsCanonicalModule.length_eq_length_self`) and
`PaperLib.RingTheory.Ideal.TrivSqZeroExt.Ideal` (`TrivSqZeroExt.kerIdealLinearEquiv`,
`TrivSqZeroExt.quotientKerIdealRingEquiv`), this module establishes:

1. **Self-duality characterization of Artinian Gorenstein local rings**: over a commutative
   Artinian local ring `(R, 𝔪)` admitting a canonical module `ω`, `R` is Gorenstein Artinian if
   and only if `R` is `R`-linearly isomorphic to `ω`, assembled into the five-way equivalence
   `Module.IsCanonicalModule.isGorensteinArtin_self_duality_tfae` connecting
   `IsLocalRing.IsGorensteinArtin R`, `Nonempty (R ≃ₗ[R] ω)`, socle length `= 1`, socle length
   `≤ 1`, and `Module.Baer R R`.
2. **Length, Baer descent, and socle identification on `TrivSqZeroExt R ω`**: composition length
   formulas `TrivSqZeroExt.length_ker_fstHom`, `TrivSqZeroExt.length_quotient_ker_fstHom`, and
   `TrivSqZeroExt.length_self_eq_add`, Baer descent `TrivSqZeroExt.baer_of_baer_self`, and over a
   local ring `(R, 𝔪)` with faithful `ω` the socle membership criterion
   `TrivSqZeroExt.mem_socle_maximalIdeal_iff_of_faithfulSMul`, `R`-linear socle equivalence
   `TrivSqZeroExt.inrSocleLinearEquiv`, and length invariance
   `TrivSqZeroExt.length_socle_maximalIdeal_eq_of_faithfulSMul`.
3. **Nagata's principle of idealization and Reiten's converse theorem**: over a local ring `R`,
   Reiten's converse `TrivSqZeroExt.isCanonicalModule_of_isCanonicalModule_self` descends
   self-canonicality of `R ⋉ ω` to `Module.IsCanonicalModule R ω` for finitely generated faithful
   `ω`; over an Artinian local ring `R`, Nagata's forward direction proves
   `TrivSqZeroExt.baer_self`, `TrivSqZeroExt.isGorensteinArtin`,
   `TrivSqZeroExt.isCanonicalModule_self`,
   and `TrivSqZeroExt.length_self_eq_two_mul`, yielding the full Nagata–Reiten equivalences
   `TrivSqZeroExt.isCanonicalModule_self_iff` and
   `TrivSqZeroExt.isGorensteinArtin_iff_isCanonicalModule`, together with `[Nontrivial]` positive
   and negative witnesses on `DualNumber K` and `TrivSqZeroExt K (K × K)`.

## Main declarations

- `Module.IsCanonicalModule.isGorensteinArtin_iff_nonempty_linearEquiv_self`,
  `Module.IsCanonicalModule.nonempty_linearEquiv_self_iff_length_socle_eq_one`,
  `Module.IsCanonicalModule.nonempty_linearEquiv_self_iff_length_socle_le_one`,
  `Module.IsCanonicalModule.nonempty_linearEquiv_self_iff_baer_self`,
  `Module.IsCanonicalModule.isGorensteinArtin_self_duality_tfae`: self-duality characterizations
  and five-way `List.TFAE` for Artinian Gorenstein local rings with canonical module `ω`.
- `TrivSqZeroExt.length_ker_fstHom`, `TrivSqZeroExt.length_quotient_ker_fstHom`,
  `TrivSqZeroExt.length_self_eq_add`, `TrivSqZeroExt.baer_of_baer_self`: length additivity and
  Baer descent on `TrivSqZeroExt R ω`.
- `TrivSqZeroExt.mem_socle_maximalIdeal_iff_of_faithfulSMul`,
  `TrivSqZeroExt.inrSocleLinearEquiv`,
  `TrivSqZeroExt.length_socle_maximalIdeal_eq_of_faithfulSMul`: maximal-ideal socle identification
  and socle length preservation on `TrivSqZeroExt R ω` for faithful `ω`.
- `TrivSqZeroExt.isCanonicalModule_of_isCanonicalModule_self`, `TrivSqZeroExt.baer_self`,
  `TrivSqZeroExt.isGorensteinArtin`, `TrivSqZeroExt.isCanonicalModule_self`,
  `TrivSqZeroExt.isCanonicalModule_self_iff`,
  `TrivSqZeroExt.isGorensteinArtin_iff_isCanonicalModule`,
  `TrivSqZeroExt.length_self_eq_two_mul`: Nagata's principle of idealization, Reiten's converse,
  and length doubling.
- `DualNumber.isCanonicalModule_self`, `TrivSqZeroExt.not_isCanonicalModule_self_prod_self`,
  `DualNumber.isCanonicalModule_self_rat`,
  `TrivSqZeroExt.not_isCanonicalModule_self_prod_self_rat`: positive and negative `[Nontrivial]`
  self-canonicality witnesses.
-/

@[expose] public section

open MulOpposite

section SelfDualityCharacterization

namespace Module.IsCanonicalModule

variable {R ω : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [AddCommGroup ω] [Module R ω] (hω : Module.IsCanonicalModule R ω)

include hω

/-- Over a commutative Artinian local ring `R` admitting a canonical module `ω`, `R` is an
Artinian Gorenstein local ring if and only if `R` is `R`-linearly isomorphic to `ω`. -/
theorem isGorensteinArtin_iff_nonempty_linearEquiv_self :
    IsLocalRing.IsGorensteinArtin R ↔ Nonempty (R ≃ₗ[R] ω) :=
  ⟨fun hG ↦
    ((IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin R).mpr hG).nonempty_linearEquiv hω,
   fun ⟨e⟩ ↦ (IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin R).mp
    (hω.of_linearEquiv e.symm)⟩

/-- Over a commutative Artinian local ring `R` with canonical module `ω`, `R` is `R`-linearly
isomorphic to `ω` if and only if `(IsLocalRing.maximalIdeal R).socle R` has `R`-module length
`1`. -/
theorem nonempty_linearEquiv_self_iff_length_socle_eq_one :
    Nonempty (R ≃ₗ[R] ω) ↔ Module.length R ((IsLocalRing.maximalIdeal R).socle R) = 1 := by
  rw [← hω.isGorensteinArtin_iff_nonempty_linearEquiv_self, IsLocalRing.isGorensteinArtin_iff]

/-- Over a commutative Artinian local ring `R` with canonical module `ω`, `R` is `R`-linearly
isomorphic to `ω` if and only if `(IsLocalRing.maximalIdeal R).socle R` has `R`-module length at
most `1`. -/
theorem nonempty_linearEquiv_self_iff_length_socle_le_one :
    Nonempty (R ≃ₗ[R] ω) ↔ Module.length R ((IsLocalRing.maximalIdeal R).socle R) ≤ 1 := by
  rw [hω.nonempty_linearEquiv_self_iff_length_socle_eq_one]
  exact ⟨le_of_eq, fun hle ↦ le_antisymm hle Ideal.one_le_length_socle_maximalIdeal⟩

/-- Over a commutative Artinian local ring `R` with canonical module `ω`, `R` is `R`-linearly
isomorphic to `ω` if and only if `R` satisfies Baer's injectivity criterion over itself. -/
theorem nonempty_linearEquiv_self_iff_baer_self :
    Nonempty (R ≃ₗ[R] ω) ↔ Module.Baer R R := by
  rw [← hω.isGorensteinArtin_iff_nonempty_linearEquiv_self, IsLocalRing.isGorensteinArtin_iff_baer]

/-- **Self-duality characterization of Artinian Gorenstein local rings.** For a commutative
Artinian local ring `(R, 𝔪)` admitting a canonical module `ω`, the following five conditions are
equivalent:
1. `R` is an Artinian Gorenstein local ring (`IsLocalRing.IsGorensteinArtin R`);
2. `R` is `R`-linearly isomorphic to `ω` (`Nonempty (R ≃ₗ[R] ω)`);
3. `Module.length R ((IsLocalRing.maximalIdeal R).socle R) = 1`;
4. `Module.length R ((IsLocalRing.maximalIdeal R).socle R) ≤ 1`;
5. `R` satisfies Baer's injectivity criterion over itself (`Module.Baer R R`). -/
theorem isGorensteinArtin_self_duality_tfae :
    List.TFAE
      [IsLocalRing.IsGorensteinArtin R,
       Nonempty (R ≃ₗ[R] ω),
       Module.length R ((IsLocalRing.maximalIdeal R).socle R) = 1,
       Module.length R ((IsLocalRing.maximalIdeal R).socle R) ≤ 1,
       Module.Baer R R] := by
  tfae_have 1 ↔ 2 := hω.isGorensteinArtin_iff_nonempty_linearEquiv_self
  tfae_have 2 ↔ 3 := hω.nonempty_linearEquiv_self_iff_length_socle_eq_one
  tfae_have 2 ↔ 4 := hω.nonempty_linearEquiv_self_iff_length_socle_le_one
  tfae_have 2 ↔ 5 := hω.nonempty_linearEquiv_self_iff_baer_self
  tfae_finish

end Module.IsCanonicalModule

end SelfDualityCharacterization

section IdealizationLengthAndBaer

namespace TrivSqZeroExt

open PaperLib.TrivSqZeroExt (kerIdealLinearEquiv quotientKerIdealRingEquiv)

variable {R ω : Type*} [CommRing R] [AddCommGroup ω] [Module R ω]
  [Module Rᵐᵒᵖ ω] [IsCentralScalar R ω]

/-- The first-coordinate `R`-algebra projection `TrivSqZeroExt.fstHom R R ω` on `TrivSqZeroExt R ω`
is surjective. -/
theorem fstHom_surjective : Function.Surjective (fstHom R R ω) :=
  fun r ↦ ⟨inl r, rfl⟩

/-- Over any commutative ring `R`, the augmentation kernel `RingHom.ker (fstHom R R ω)` has the
same `Module.length` over `TrivSqZeroExt R ω` as `ω` has over `R`. -/
theorem length_ker_fstHom :
    Module.length (TrivSqZeroExt R ω) (RingHom.ker (fstHom R R ω)) = Module.length R ω := by
  let σ : TrivSqZeroExt R ω →+* R := (fstHom R R ω).toRingHom
  have : RingHomSurjective σ := ⟨fstHom_surjective⟩
  let f : kerIdeal R ω →ₛₗ[σ] ω :=
    { toFun := kerIdealLinearEquiv R ω
      map_add' := map_add _
      map_smul' := fun a x ↦ by
        have hx : x.1.fst = 0 := x.2
        simp [σ, hx] }
  exact LinearMap.length_eq_of_bijective f (kerIdealLinearEquiv R ω).bijective

/-- Over any commutative ring `R`, the quotient `TrivSqZeroExt R ω ⧸ RingHom.ker (fstHom R R ω)`
has `(TrivSqZeroExt R ω)`-module length equal to `Module.length R R`. -/
theorem length_quotient_ker_fstHom :
    Module.length (TrivSqZeroExt R ω) (TrivSqZeroExt R ω ⧸ RingHom.ker (fstHom R R ω)) =
      Module.length R R := by
  let σ : TrivSqZeroExt R ω →+* R := (fstHom R R ω).toRingHom
  have : RingHomSurjective σ := ⟨fstHom_surjective⟩
  let g : (TrivSqZeroExt R ω ⧸ kerIdeal R ω) →ₛₗ[σ] R :=
    { toFun := quotientKerIdealRingEquiv R ω
      map_add' := map_add (quotientKerIdealRingEquiv R ω)
      map_smul' := fun s x ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact map_mul σ s a }
  exact LinearMap.length_eq_of_bijective g (quotientKerIdealRingEquiv R ω).bijective

/-- Over any commutative ring `R`, the total composition length of `TrivSqZeroExt R ω` over itself
equals `Module.length R R + Module.length R ω`. -/
theorem length_self_eq_add :
    Module.length (TrivSqZeroExt R ω) (TrivSqZeroExt R ω) =
      Module.length R R + Module.length R ω := by
  rw [← Submodule.length_add_length_quotient (RingHom.ker (fstHom R R ω)),
    length_ker_fstHom, length_quotient_ker_fstHom, add_comm]

/-- **Baer descent from idealization.** Over any commutative ring `R`, if `TrivSqZeroExt R ω`
satisfies Baer's injectivity criterion over itself, then `ω` satisfies `Module.Baer R ω`. -/
theorem baer_of_baer_self (hB : Module.Baer (TrivSqZeroExt R ω) (TrivSqZeroExt R ω)) :
    Module.Baer R ω := by
  intro I g
  let J : Ideal (TrivSqZeroExt R ω) := I.comap (fstHom R R ω).toRingHom
  let G : J →ₗ[TrivSqZeroExt R ω] TrivSqZeroExt R ω :=
    { toFun := fun x ↦ inr (g ⟨x.1.fst, x.2⟩)
      map_add' := fun x y ↦ by
        have hxy : (⟨(x + y).1.fst, (x + y).2⟩ : I) = ⟨x.1.fst, x.2⟩ + ⟨y.1.fst, y.2⟩ := rfl
        rw [hxy, map_add, inr_add]
      map_smul' := fun s x ↦ by
        have hsx : (⟨(s • x).1.fst, (s • x).2⟩ : I) = s.fst • ⟨x.1.fst, x.2⟩ := rfl
        rw [RingHom.id_apply, hsx, map_smul]
        ext <;> simp }
  obtain ⟨Ψ, hΨ⟩ := hB J G
  refine ⟨(sndHom R ω).comp
    ((Ψ.restrictScalars R).comp (Algebra.linearMap R (TrivSqZeroExt R ω))), fun a ha ↦ ?_⟩
  simpa [G, algebraMap_eq_inl] using congrArg snd (hΨ (algebraMap R (TrivSqZeroExt R ω) a) ha)

end TrivSqZeroExt

end IdealizationLengthAndBaer

section NagataReitenIdealization

namespace TrivSqZeroExt

variable {R ω : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup ω] [Module R ω]
  [Module Rᵐᵒᵖ ω] [IsCentralScalar R ω]

/-- Over a commutative local ring `(R, 𝔪)` with a faithful `R`-module `ω`, an element
`x : TrivSqZeroExt R ω` belongs to the maximal-ideal socle
`(IsLocalRing.maximalIdeal (TrivSqZeroExt R ω)).socle (TrivSqZeroExt R ω)` if and only if
`x.fst = 0` and `x.snd ∈ (IsLocalRing.maximalIdeal R).socle ω`. -/
theorem mem_socle_maximalIdeal_iff_of_faithfulSMul [FaithfulSMul R ω] (x : TrivSqZeroExt R ω) :
    x ∈ (IsLocalRing.maximalIdeal (TrivSqZeroExt R ω)).socle (TrivSqZeroExt R ω) ↔
      x.fst = 0 ∧ x.snd ∈ (IsLocalRing.maximalIdeal R).socle ω := by
  rw [Ideal.mem_socle_iff]
  refine ⟨fun hx ↦ ⟨?_, fun r hr ↦ ?_⟩, fun ⟨hfst, hsnd⟩ s hs ↦ ?_⟩
  · refine eq_of_smul_eq_smul (α := ω) fun u ↦ ?_
    have hu : inr u ∈ IsLocalRing.maximalIdeal (TrivSqZeroExt R ω) := by
      rw [mem_maximalIdeal_iff, fst_inr]
      exact (IsLocalRing.maximalIdeal R).zero_mem
    simpa [op_smul_eq_smul] using congrArg snd (hx (inr u) hu)
  · have hr' : inl r ∈ IsLocalRing.maximalIdeal (TrivSqZeroExt R ω) := by simpa using hr
    simpa using congrArg snd (hx (inl r) hr')
  · ext
    · simp [hfst]
    · simp [hfst, hsnd s.fst (mem_maximalIdeal_iff.mp hs)]

/-- Over a commutative local ring `(R, 𝔪)` with a faithful `R`-module `ω`, `TrivSqZeroExt.inr`
restricts to a canonical `R`-linear equivalence from `(IsLocalRing.maximalIdeal R).socle ω` onto
`(IsLocalRing.maximalIdeal (TrivSqZeroExt R ω)).socle (TrivSqZeroExt R ω)`. -/
def inrSocleLinearEquiv [FaithfulSMul R ω] :
    (IsLocalRing.maximalIdeal R).socle ω ≃ₗ[R]
      (IsLocalRing.maximalIdeal (TrivSqZeroExt R ω)).socle (TrivSqZeroExt R ω) where
  toFun u := ⟨inr u.1, (mem_socle_maximalIdeal_iff_of_faithfulSMul _).mpr ⟨rfl, u.2⟩⟩
  invFun x := ⟨x.1.snd, ((mem_socle_maximalIdeal_iff_of_faithfulSMul x.1).mp x.2).2⟩
  left_inv _ := by ext; rfl
  right_inv x := Subtype.ext (TrivSqZeroExt.ext
    (((mem_socle_maximalIdeal_iff_of_faithfulSMul x.1).mp x.2).1).symm rfl)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Coercion of `TrivSqZeroExt.inrSocleLinearEquiv u` to `TrivSqZeroExt R ω` evaluates to
`inr u.1`. -/
@[simp, grind =]
theorem coe_inrSocleLinearEquiv_apply [FaithfulSMul R ω]
    (u : (IsLocalRing.maximalIdeal R).socle ω) :
    (inrSocleLinearEquiv u : TrivSqZeroExt R ω) = inr u.1 :=
  rfl

/-- Coercion of `(TrivSqZeroExt.inrSocleLinearEquiv).symm x` to `ω` evaluates to `x.1.snd`. -/
@[simp, grind =]
theorem coe_inrSocleLinearEquiv_symm_apply [FaithfulSMul R ω]
    (x : (IsLocalRing.maximalIdeal (TrivSqZeroExt R ω)).socle (TrivSqZeroExt R ω)) :
    (inrSocleLinearEquiv.symm x : ω) = x.1.snd :=
  rfl

/-- Over a commutative local ring `(R, 𝔪)` with a faithful `R`-module `ω`, the maximal-ideal socle
of `TrivSqZeroExt R ω` over itself has the same `Module.length` as
`(IsLocalRing.maximalIdeal R).socle ω` over `R`. -/
theorem length_socle_maximalIdeal_eq_of_faithfulSMul [FaithfulSMul R ω] :
    Module.length (TrivSqZeroExt R ω)
        ((IsLocalRing.maximalIdeal (TrivSqZeroExt R ω)).socle (TrivSqZeroExt R ω)) =
      Module.length R ((IsLocalRing.maximalIdeal R).socle ω) := by
  let σ : TrivSqZeroExt R ω →+* R := (fstHom R R ω).toRingHom
  have : RingHomSurjective σ := ⟨fstHom_surjective⟩
  let f : (IsLocalRing.maximalIdeal (TrivSqZeroExt R ω)).socle (TrivSqZeroExt R ω) →ₛₗ[σ]
      (IsLocalRing.maximalIdeal R).socle ω :=
    { toFun := inrSocleLinearEquiv.symm
      map_add' := map_add _
      map_smul' := fun s x ↦ by
        have hx : x.1.fst = 0 := ((mem_socle_maximalIdeal_iff_of_faithfulSMul x.1).mp x.2).1
        ext
        simp [σ, hx] }
  exact LinearMap.length_eq_of_bijective f inrSocleLinearEquiv.symm.bijective

/-- **Reiten's converse theorem.** Over a commutative local ring `R`, if `ω` is a finitely
generated faithful `R`-module such that `TrivSqZeroExt R ω` is a canonical module over itself, then
`ω` is a canonical module of `R`. -/
theorem isCanonicalModule_of_isCanonicalModule_self [FaithfulSMul R ω] [Module.Finite R ω]
    (hS : Module.IsCanonicalModule (TrivSqZeroExt R ω) (TrivSqZeroExt R ω)) :
    Module.IsCanonicalModule R ω := by
  have : IsArtinianRing (TrivSqZeroExt R ω) := hS.isArtinianRing
  let _ : Algebra (TrivSqZeroExt R ω) R := (fstHom R R ω).toRingHom.toAlgebra
  have : Module.Finite (TrivSqZeroExt R ω) R :=
    Module.Finite.of_surjective (Algebra.linearMap (TrivSqZeroExt R ω) R) fstHom_surjective
  have hArtR : IsArtinianRing R := IsArtinianRing.of_finite (TrivSqZeroExt R ω) R
  exact ⟨hArtR, inferInstance, baer_of_baer_self hS.baer, by
    rw [← length_socle_maximalIdeal_eq_of_faithfulSMul, hS.length_socle_eq_one]⟩

variable [IsArtinianRing R]

/-- If `ω` is a canonical module of a commutative Artinian local ring `R`, then the Nagata
idealization `TrivSqZeroExt R ω` satisfies Baer's injectivity criterion over itself. -/
theorem baer_self (hω : Module.IsCanonicalModule R ω) :
    Module.Baer (TrivSqZeroExt R ω) (TrivSqZeroExt R ω) := by
  have := hω.faithfulSMul
  intro J g
  obtain ⟨Φ, hΦ⟩ := hω.baer.extension_property (J.subtype.restrictScalars R)
    (Submodule.subtype_injective J) (sndHom R ω ∘ₗ g.restrictScalars R)
  obtain ⟨r₀, hr₀⟩ := hω.lsmul_bijective.2 (Φ ∘ₗ inrHom R ω)
  let x₀ : TrivSqZeroExt R ω := inl r₀ + inr (Φ 1)
  have hΦ_eq : ∀ z : TrivSqZeroExt R ω, Φ z = (x₀ * z).snd := fun z ↦ by
    have hz : z = z.fst • (1 : TrivSqZeroExt R ω) + inr z.snd := by ext <;> simp
    conv_lhs => rw [hz]
    have hinr : Φ (inr z.snd) = r₀ • z.snd := by
      simpa using (DFunLike.congr_fun hr₀ z.snd).symm
    rw [map_add, map_smul, hinr]
    simp [x₀, op_smul_eq_smul, add_comm]
  refine ⟨LinearMap.toSpanSingleton (TrivSqZeroExt R ω) (TrivSqZeroExt R ω) x₀, fun a ha ↦ ?_⟩
  have hsnd : ∀ z : TrivSqZeroExt R ω,
      (LinearMap.toSpanSingleton (TrivSqZeroExt R ω) (TrivSqZeroExt R ω) x₀ a * z).snd =
        (g ⟨a, ha⟩ * z).snd := fun z ↦ by
    have hza : z * a ∈ J := J.mul_mem_left z ha
    have h1 : Φ (z * a) = (g ⟨z * a, hza⟩).snd := DFunLike.congr_fun hΦ ⟨z * a, hza⟩
    have h2 : (⟨z * a, hza⟩ : J) = z • (⟨a, ha⟩ : J) := Subtype.ext rfl
    have h3 : (g ⟨z * a, hza⟩).snd = (g ⟨a, ha⟩ * z).snd := by
      rw [h2, LinearMap.map_smul, smul_eq_mul, mul_comm]
    calc (LinearMap.toSpanSingleton (TrivSqZeroExt R ω) (TrivSqZeroExt R ω) x₀ a * z).snd
      _ = (x₀ * (z * a)).snd := by
        simp [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = Φ (z * a) := (hΦ_eq (z * a)).symm
      _ = (g ⟨a, ha⟩ * z).snd := h1.trans h3
  ext
  · exact eq_of_smul_eq_smul (α := ω) fun u ↦ by simpa using hsnd (inr u)
  · simpa using hsnd 1

/-- **Nagata's principle of idealization.** If `ω` is a canonical module of a commutative Artinian
local ring `R`, then `TrivSqZeroExt R ω` is an Artinian Gorenstein local ring. -/
theorem isGorensteinArtin (hω : Module.IsCanonicalModule R ω) :
    IsLocalRing.IsGorensteinArtin (TrivSqZeroExt R ω) := by
  have := hω.finite
  have := hω.faithfulSMul
  have : IsArtinianRing (TrivSqZeroExt R ω) := IsArtinianRing.of_finite R (TrivSqZeroExt R ω)
  rw [IsLocalRing.isGorensteinArtin_iff, length_socle_maximalIdeal_eq_of_faithfulSMul,
    hω.length_socle_eq_one]

/-- If `ω` is a canonical module of a commutative Artinian local ring `R`, then `TrivSqZeroExt R ω`
is a canonical module over itself. -/
theorem isCanonicalModule_self (hω : Module.IsCanonicalModule R ω) :
    Module.IsCanonicalModule (TrivSqZeroExt R ω) (TrivSqZeroExt R ω) := by
  have := hω.finite
  have := hω.faithfulSMul
  have : IsArtinianRing (TrivSqZeroExt R ω) := IsArtinianRing.of_finite R (TrivSqZeroExt R ω)
  refine ⟨inferInstance, inferInstance, baer_self hω, ?_⟩
  rw [length_socle_maximalIdeal_eq_of_faithfulSMul, hω.length_socle_eq_one]

/-- **Nagata–Reiten equivalence (canonical module form).** For a finitely generated faithful
`R`-module `ω` over a commutative Artinian local ring `R`, `TrivSqZeroExt R ω` is a canonical
module over itself if and only if `ω` is a canonical module of `R`. -/
theorem isCanonicalModule_self_iff [FaithfulSMul R ω] [Module.Finite R ω] :
    Module.IsCanonicalModule (TrivSqZeroExt R ω) (TrivSqZeroExt R ω) ↔
      Module.IsCanonicalModule R ω :=
  ⟨isCanonicalModule_of_isCanonicalModule_self, isCanonicalModule_self⟩

/-- **Nagata–Reiten equivalence (Gorenstein Artinian form).** For a finitely generated faithful
`R`-module `ω` over a commutative Artinian local ring `R`, `TrivSqZeroExt R ω` is an Artinian
Gorenstein local ring if and only if `ω` is a canonical module of `R`. -/
theorem isGorensteinArtin_iff_isCanonicalModule [FaithfulSMul R ω] [Module.Finite R ω] :
    IsLocalRing.IsGorensteinArtin (TrivSqZeroExt R ω) ↔ Module.IsCanonicalModule R ω := by
  have : IsArtinianRing (TrivSqZeroExt R ω) := IsArtinianRing.of_finite R (TrivSqZeroExt R ω)
  rw [← IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin, isCanonicalModule_self_iff]

/-- If `ω` is a canonical module of a commutative Artinian local ring `R`, then the augmentation
kernel `RingHom.ker (fstHom R R ω)` has `(TrivSqZeroExt R ω)`-module length equal to
`Module.length R R`. -/
theorem length_ker_fstHom_of_isCanonicalModule (hω : Module.IsCanonicalModule R ω) :
    Module.length (TrivSqZeroExt R ω) (RingHom.ker (fstHom R R ω)) = Module.length R R := by
  rw [length_ker_fstHom, hω.length_eq_length_self]

/-- If `ω` is a canonical module of a commutative Artinian local ring `R`, then the total
composition length of `TrivSqZeroExt R ω` over itself equals `2 * Module.length R R`. -/
theorem length_self_eq_two_mul (hω : Module.IsCanonicalModule R ω) :
    Module.length (TrivSqZeroExt R ω) (TrivSqZeroExt R ω) = 2 * Module.length R R := by
  rw [length_self_eq_add, hω.length_eq_length_self, ← two_mul]

end TrivSqZeroExt

end NagataReitenIdealization

section GorensteinWitnesses

section FieldWitnesses

variable (K : Type*) [Field K]

/-- Over a field `K`, the maximal ideal of `TrivSqZeroExt K V` coincides with the augmentation
kernel `RingHom.ker (TrivSqZeroExt.fstHom K K V)`. -/
theorem TrivSqZeroExt.maximalIdeal_eq_ker_fstHom_of_field (V : Type*) [AddCommGroup V]
    [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] :
    IsLocalRing.maximalIdeal (TrivSqZeroExt K V) = RingHom.ker (TrivSqZeroExt.fstHom K K V) := by
  ext x
  rw [TrivSqZeroExt.mem_maximalIdeal_iff, IsLocalRing.maximalIdeal_eq_bot, Submodule.mem_bot,
    ← PaperLib.TrivSqZeroExt.kerIdeal_def, PaperLib.TrivSqZeroExt.mem_kerIdeal_iff]

/-- Positive witness: over any field `K`, the dual numbers `DualNumber K = K ⋉ K` form a canonical
module over themselves. -/
theorem DualNumber.isCanonicalModule_self :
    Module.IsCanonicalModule (DualNumber K) (DualNumber K) :=
  TrivSqZeroExt.isCanonicalModule_self (Module.isCanonicalModule_self_of_field K)

/-- Negative nontrivial witness: over any field `K`, the `3`-dimensional Artinian local `K`-algebra
`TrivSqZeroExt K (K × K)` is not a canonical module over itself. -/
theorem TrivSqZeroExt.not_isCanonicalModule_self_prod_self :
    ¬ Module.IsCanonicalModule (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K)) :=
  mt (IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin _).mp
    (TrivSqZeroExt.not_isGorensteinArtin_prod_self K)

end FieldWitnesses

/-- Concrete `[Nontrivial]` positive witness: `DualNumber ℚ` is a canonical module over itself. -/
theorem DualNumber.isCanonicalModule_self_rat :
    Module.IsCanonicalModule (DualNumber ℚ) (DualNumber ℚ) :=
  DualNumber.isCanonicalModule_self ℚ

/-- Concrete `[Nontrivial]` negative witness: `TrivSqZeroExt ℚ (ℚ × ℚ)` is an Artinian local ring
that is not a canonical module over itself. -/
theorem TrivSqZeroExt.not_isCanonicalModule_self_prod_self_rat :
    ¬ Module.IsCanonicalModule (TrivSqZeroExt ℚ (ℚ × ℚ)) (TrivSqZeroExt ℚ (ℚ × ℚ)) :=
  TrivSqZeroExt.not_isCanonicalModule_self_prod_self ℚ

end GorensteinWitnesses
