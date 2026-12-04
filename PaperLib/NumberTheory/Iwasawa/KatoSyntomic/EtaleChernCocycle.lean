module

public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Étale Crossed Cocycles, Soulé Tate Twisting, and Iwasawa Quotient Towers

In Kato's cyclotomic Euler system (K. Kato, *Astérisque* **295**, 2004, §§8.1–8.4, §13) and
Soulé's étale Chern twist-shifting method (C. Soulé, *Invent. Math.* **55**, 1979, 251–295,
K. Rubin, *Euler Systems*, 2000, Ch. II), Galois cohomology classes interact through:
1. Crossed 1-cocycles `EtaleCocycle R G M`, principal coboundaries `etaleCoboundary R G M` with
   kernel `etaleInvariants R G M`, first cohomology `EtaleFirstCohomology R G M`, restriction
   `resCohomology`, equivariant functoriality `congrCohomology`, and Sah's vanishing criterion.
2. Tate-twisted modules `TateTwisted χ r M`, iterated twists `tateTwistedAddEquiv`, and Soulé's
   twist-shifting equivalence `souleTwistShiftEquiv` and `souleKerCohomologyEquiv` on `χ.ker`.
3. Cyclotomic Iwasawa layers `IwasawaQuotLayer R p n = R[X] ⧸ Ideal.span {Iwasawa.omegaPoly p R n}`
   with projections `layerTransition` and relative-norm transfers `layerNormMul`.
4. Concrete `0`-axiom producers on `(ZMod 9)ˣ` (`card_zmodNine_units`) and non-abelian
   `DihedralGroup 3` (`card_dihedralThree`, `dihedralThree_noncomm`), plus sharpness theorems.
-/

@[expose] public section

open Polynomial

namespace NumberTheory.Iwasawa.KatoSyntomic.EtaleChernCocycle

section EtaleCocycles

variable (R G M : Type*) [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- The `R`-submodule `M^G` of `G`-invariant elements `{m ∈ M | ∀ g : G, g • m = m}`. -/
def etaleInvariants : Submodule R M where
  carrier := MulAction.fixedPoints G M
  add_mem' {x y} hx hy g := by
    change g • (x + y) = x + y
    rw [smul_add, hx g, hy g]
  zero_mem' g := smul_zero g
  smul_mem' r {x} hx g := by
    change g • (r • x) = r • x
    rw [smul_comm g r x, hx g]

variable {R G M} in
/-- An element `m : M` belongs to `etaleInvariants R G M` if and only if every `g : G` fixes `m`. -/
theorem mem_etaleInvariants {m : M} : m ∈ etaleInvariants R G M ↔ ∀ g : G, g • m = m := Iff.rfl

/-- The underlying set of `etaleInvariants R G M` coincides with `MulAction.fixedPoints G M`. -/
theorem coe_etaleInvariants_eq_fixedPoints :
    (etaleInvariants R G M : Set M) = MulAction.fixedPoints G M := rfl

/-- `etaleInvariants R G M = ⊤` if and only if `G` acts trivially on every element of `M`. -/
theorem etaleInvariants_eq_top_iff :
    etaleInvariants R G M = ⊤ ↔ ∀ (g : G) (m : M), g • m = m := by
  rw [Submodule.eq_top_iff']
  exact ⟨fun h g m ↦ h m g, fun h m g ↦ h g m⟩

/-- The `R`-submodule of crossed 1-cocycles `z : G → M` satisfying `z (g * h) = z g + g • z h`. -/
def etaleCocycleSubmodule : Submodule R (G → M) where
  carrier := {z : G → M | ∀ g h : G, z (g * h) = z g + g • z h}
  add_mem' {z₁ z₂} hz₁ hz₂ g h := by
    change z₁ (g * h) + z₂ (g * h) = (z₁ g + z₂ g) + g • (z₁ h + z₂ h)
    rw [hz₁ g h, hz₂ g h, smul_add]
    abel
  zero_mem' g h := by
    change (0 : M) = 0 + g • (0 : M)
    rw [smul_zero, add_zero]
  smul_mem' r {z} hz g h := by
    change r • z (g * h) = r • z g + g • (r • z h)
    rw [hz g h, smul_add, smul_comm g r (z h)]

variable {R G M} in
/-- Membership in `etaleCocycleSubmodule R G M` is the crossed 1-cocycle law. -/
theorem mem_etaleCocycleSubmodule {z : G → M} :
    z ∈ etaleCocycleSubmodule R G M ↔ ∀ g h : G, z (g * h) = z g + g • z h := Iff.rfl

/-- The `R`-module `Z¹(G, M)` of crossed 1-cocycles `z : G → M` satisfying
`z (g * h) = z g + g • z h` for all `g, h : G`. -/
def EtaleCocycle : Type _ := ↥(etaleCocycleSubmodule R G M)

/-- Additive commutative group structure on `EtaleCocycle R G M`. -/
scoped instance instAddCommGroupEtaleCocycle : AddCommGroup (EtaleCocycle R G M) :=
  Submodule.addCommGroup (etaleCocycleSubmodule R G M)

/-- `R`-module structure on `EtaleCocycle R G M`. -/
scoped instance instModuleEtaleCocycle : Module R (EtaleCocycle R G M) :=
  Submodule.module (etaleCocycleSubmodule R G M)

/-- Coercion from crossed 1-cocycles `EtaleCocycle R G M` to functions `G → M`. -/
scoped instance instFunLikeEtaleCocycle : DFunLike (EtaleCocycle R G M) G (fun _ ↦ M) where
  coe z := z.1
  coe_injective _ _ h := Subtype.ext h

variable {G M} in
/-- Constructs an `EtaleCocycle R G M` from `f : G → M` and `∀ g h, f (g * h) = f g + g • f h`. -/
def EtaleCocycle.ofFun (f : G → M)
    (hf : ∀ g h : G, f (g * h) = f g + g • f h) : EtaleCocycle R G M := ⟨f, hf⟩

variable {G M} in
/-- Evaluating `EtaleCocycle.ofFun R f hf` at `g : G` returns `f g`. -/
theorem EtaleCocycle.ofFun_apply (f : G → M)
    (hf : ∀ g h : G, f (g * h) = f g + g • f h) (g : G) : EtaleCocycle.ofFun R f hf g = f g := rfl

variable {R G M} in
/-- Extensionality for crossed 1-cocycles: equality holds iff values agree on every `g : G`. -/
theorem EtaleCocycle.ext {z₁ z₂ : EtaleCocycle R G M}
    (h : ∀ g : G, z₁ g = z₂ g) : z₁ = z₂ := DFunLike.ext z₁ z₂ h

variable {R G M} in
/-- Every `z : EtaleCocycle R G M` satisfies `z (g * h) = z g + g • z h`. -/
theorem EtaleCocycle.map_mul (z : EtaleCocycle R G M) (g h : G) :
    z (g * h) = z g + g • z h := z.2 g h

variable {R G M} in
/-- Every crossed 1-cocycle vanishes at the group identity `1 : G`. -/
theorem EtaleCocycle.map_one (z : EtaleCocycle R G M) : z 1 = 0 := by
  have h1 : z (1 * 1) = z 1 + (1 : G) • z 1 := z.map_mul 1 1
  rw [mul_one, one_smul] at h1
  exact left_eq_add.mp h1

variable {R G M} in
/-- Inversion identity `g • z g⁻¹ = -z g` for a crossed 1-cocycle `z`. -/
theorem EtaleCocycle.smul_map_inv (z : EtaleCocycle R G M) (g : G) :
    g • z g⁻¹ = -z g := by
  have hinv : z (g * g⁻¹) = z g + g • z g⁻¹ := z.map_mul g g⁻¹
  rw [mul_inv_cancel, z.map_one] at hinv
  exact eq_neg_of_add_eq_zero_right hinv.symm

variable {R G M} in
/-- Inversion formula `z g⁻¹ = -(g⁻¹ • z g)` for a crossed 1-cocycle `z`. -/
theorem EtaleCocycle.map_inv (z : EtaleCocycle R G M) (g : G) :
    z g⁻¹ = -(g⁻¹ • z g) := by
  have h := congrArg (fun m : M ↦ g⁻¹ • m) (z.smul_map_inv g)
  rw [inv_smul_smul, smul_neg] at h
  exact h

variable {R G M} in
/-- Pointwise evaluation of the zero cocycle `0 : EtaleCocycle R G M`. -/
theorem EtaleCocycle.zero_apply (g : G) : (0 : EtaleCocycle R G M) g = 0 := rfl

variable {R G M} in
/-- Pointwise evaluation of the sum of two crossed 1-cocycles. -/
theorem EtaleCocycle.add_apply (z₁ z₂ : EtaleCocycle R G M) (g : G) :
    (z₁ + z₂) g = z₁ g + z₂ g := rfl

variable {R G M} in
/-- Pointwise evaluation of the negation of a crossed 1-cocycle. -/
theorem EtaleCocycle.neg_apply (z : EtaleCocycle R G M) (g : G) : (-z) g = -z g := rfl

variable {R G M} in
/-- Pointwise evaluation of the difference of two crossed 1-cocycles. -/
theorem EtaleCocycle.sub_apply (z₁ z₂ : EtaleCocycle R G M) (g : G) :
    (z₁ - z₂) g = z₁ g - z₂ g := rfl

variable {R G M} in
/-- Pointwise evaluation of scalar multiplication on `EtaleCocycle R G M`. -/
theorem EtaleCocycle.smul_apply (r : R) (z : EtaleCocycle R G M) (g : G) :
    (r • z) g = r • z g := rfl

end EtaleCocycles

section FirstCohomology

variable (R G M : Type*) [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- The principal 1-coboundary `R`-linear map `∂⁰ : M →ₗ[R] EtaleCocycle R G M` sending `m : M` to
`g ↦ g • m - m`. -/
def etaleCoboundary : M →ₗ[R] EtaleCocycle R G M where
  toFun m := EtaleCocycle.ofFun R (fun g ↦ g • m - m) fun g h ↦ by
    rw [mul_smul, smul_sub]
    abel
  map_add' m₁ m₂ := EtaleCocycle.ext fun g ↦ by
    change g • (m₁ + m₂) - (m₁ + m₂) = (g • m₁ - m₁) + (g • m₂ - m₂)
    rw [smul_add]
    abel
  map_smul' r m := EtaleCocycle.ext fun g ↦ by
    change g • (r • m) - r • m = r • (g • m - m)
    rw [smul_sub, smul_comm g r m]

variable {R G M} in
/-- Evaluating `etaleCoboundary R G M m` at `g : G` yields `g • m - m`. -/
@[scoped simp]
theorem etaleCoboundary_apply (m : M) (g : G) : etaleCoboundary R G M m g = g • m - m := rfl

variable {R G M} in
/-- `m ∈ LinearMap.ker (etaleCoboundary R G M)` if and only if `∀ g : G, g • m = m`. -/
theorem mem_ker_etaleCoboundary {m : M} :
    m ∈ LinearMap.ker (etaleCoboundary R G M) ↔ ∀ g : G, g • m = m := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hm g
    have hg : etaleCoboundary R G M m g = 0 := by
      rw [hm, EtaleCocycle.zero_apply]
    rw [etaleCoboundary_apply, sub_eq_zero] at hg
    exact hg
  · intro hm
    exact EtaleCocycle.ext fun g ↦ by
      rw [etaleCoboundary_apply, hm g, sub_self, EtaleCocycle.zero_apply]

/-- The kernel of `etaleCoboundary R G M` equals `etaleInvariants R G M`. -/
theorem ker_etaleCoboundary :
    LinearMap.ker (etaleCoboundary R G M) = etaleInvariants R G M := by
  ext m
  exact mem_ker_etaleCoboundary

/-- `etaleCoboundary R G M` is injective if and only if `etaleInvariants R G M = ⊥`. -/
theorem etaleCoboundary_injective_iff :
    Function.Injective (etaleCoboundary R G M) ↔ etaleInvariants R G M = ⊥ := by
  rw [← LinearMap.ker_eq_bot, ker_etaleCoboundary]

/-- `etaleCoboundary R G M = 0` if and only if `etaleInvariants R G M = ⊤`. -/
theorem etaleCoboundary_eq_zero_iff :
    etaleCoboundary R G M = 0 ↔ etaleInvariants R G M = ⊤ := by
  rw [← LinearMap.ker_eq_top, ker_etaleCoboundary]

/-- The first étale (or discrete Galois) cohomology `R`-module `H¹(G, M)`, defined as the quotient
of `EtaleCocycle R G M` by `LinearMap.range (etaleCoboundary R G M)`. -/
def EtaleFirstCohomology : Type _ := EtaleCocycle R G M ⧸ LinearMap.range (etaleCoboundary R G M)

/-- Additive commutative group structure on `EtaleFirstCohomology R G M`. -/
scoped instance instAddCommGroupEtaleFirstCohomology :
    AddCommGroup (EtaleFirstCohomology R G M) :=
  Submodule.Quotient.addCommGroup (LinearMap.range (etaleCoboundary R G M))

/-- `R`-module structure on `EtaleFirstCohomology R G M`. -/
scoped instance instModuleEtaleFirstCohomology : Module R (EtaleFirstCohomology R G M) :=
  Submodule.Quotient.module (LinearMap.range (etaleCoboundary R G M))

/-- Canonical `R`-linear projection `Z¹(G, M) →ₗ[R] H¹(G, M)` modulo principal 1-coboundaries. -/
def cohomologyMk : EtaleCocycle R G M →ₗ[R] EtaleFirstCohomology R G M :=
  Submodule.mkQ (LinearMap.range (etaleCoboundary R G M))

/-- The cohomology class projection `cohomologyMk R G M` is surjective. -/
theorem cohomologyMk_surjective : Function.Surjective (cohomologyMk R G M) :=
  Submodule.mkQ_surjective (LinearMap.range (etaleCoboundary R G M))

/-- The kernel of `cohomologyMk R G M` is `LinearMap.range (etaleCoboundary R G M)`. -/
theorem ker_cohomologyMk :
    LinearMap.ker (cohomologyMk R G M) = LinearMap.range (etaleCoboundary R G M) :=
  Submodule.ker_mkQ (LinearMap.range (etaleCoboundary R G M))

/-- Every principal 1-coboundary vanishes in `EtaleFirstCohomology R G M`. -/
@[scoped simp]
theorem cohomologyMk_etaleCoboundary (m : M) : cohomologyMk R G M (etaleCoboundary R G M m) = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.mpr (LinearMap.mem_range_self (etaleCoboundary R G M) m)

/-- Composing `cohomologyMk R G M` with `etaleCoboundary R G M` gives `0`. -/
theorem cohomologyMk_comp_etaleCoboundary :
    (cohomologyMk R G M).comp (etaleCoboundary R G M) = 0 := by
  ext m
  exact cohomologyMk_etaleCoboundary R G M m

variable {R G M} in
/-- `cohomologyMk R G M z = 0` iff `z` lies in the image of `etaleCoboundary R G M`. -/
theorem cohomologyMk_eq_zero_iff {z : EtaleCocycle R G M} :
    cohomologyMk R G M z = 0 ↔ ∃ m : M, etaleCoboundary R G M m = z := by
  rw [← LinearMap.mem_ker, ker_cohomologyMk, LinearMap.mem_range]

variable {R G M} in
/-- Two 1-cocycles define the same cohomology class iff their difference is a coboundary. -/
theorem cohomologyMk_eq_iff {z₁ z₂ : EtaleCocycle R G M} :
    cohomologyMk R G M z₁ = cohomologyMk R G M z₂ ↔
      ∃ m : M, etaleCoboundary R G M m = z₁ - z₂ := by
  rw [← sub_eq_zero, ← map_sub, cohomologyMk_eq_zero_iff]

variable {R G M} in
/-- **Sah's central cocycle identity** (Rubin, *Euler Systems*, Lemma B.2.6): if `c : G` is central
and acts on `M` as scalar `u : R`, then `(u - 1) • z = etaleCoboundary R G M (z c)`. -/
theorem sah_central_cocycle_eq_coboundary {c : G} (hc : ∀ g : G, c * g = g * c)
    {u : R} (hu : ∀ m : M, c • m = u • m) (z : EtaleCocycle R G M) :
    (u - 1) • z = etaleCoboundary R G M (z c) := by
  refine EtaleCocycle.ext fun g ↦ ?_
  have hcomm : z (c * g) = z (g * c) := congrArg z (hc g)
  rw [z.map_mul c g, z.map_mul g c, hu (z g)] at hcomm
  rw [EtaleCocycle.smul_apply, etaleCoboundary_apply, sub_smul, one_smul]
  have hsub : z c + (u • z g - z g) = z c + (g • z c - z c) := by
    calc
      z c + (u • z g - z g) = (z c + u • z g) - z g := by abel
      _ = (z g + g • z c) - z g := by rw [hcomm]
      _ = z c + (g • z c - z c) := by abel
  exact add_left_cancel hsub

variable {R G M} in
/-- **Sah's scalar annihilation on `H¹`**: if a central `c : G` acts on `M` by scalar `u : R`,
then `u - 1` annihilates every `x : EtaleFirstCohomology R G M`. -/
theorem sah_scalar_annihilator {c : G} (hc : ∀ g : G, c * g = g * c)
    {u : R} (hu : ∀ m : M, c • m = u • m) (x : EtaleFirstCohomology R G M) :
    (u - 1) • x = 0 := by
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective R G M x
  rw [← LinearMap.map_smul, sah_central_cocycle_eq_coboundary hc hu z,
    cohomologyMk_etaleCoboundary]

variable {R G M} in
/-- **Sah's vanishing criterion for `H¹`**: if a central `c : G` acts on `M` by scalar `u : R` with
`IsUnit (u - 1)`, then `EtaleFirstCohomology R G M` is a `Subsingleton`. -/
theorem sah_subsingleton_of_isUnit {c : G} (hc : ∀ g : G, c * g = g * c)
    {u : R} (hu : ∀ m : M, c • m = u • m) (hunit : IsUnit (u - 1)) :
    Subsingleton (EtaleFirstCohomology R G M) := by
  refine Subsingleton.intro fun x y ↦ ?_
  obtain ⟨v, hv⟩ := hunit
  have hzero : (u - 1) • (x - y) = 0 := sah_scalar_annihilator hc hu (x - y)
  have hmul : (↑v⁻¹ : R) • ((u - 1) • (x - y)) = 0 := by
    rw [hzero, smul_zero]
  rw [smul_smul, ← hv, Units.inv_mul, one_smul, sub_eq_zero] at hmul
  exact hmul

end FirstCohomology

section RestrictionAndFunctoriality

variable (R : Type*) [CommRing R]

section GroupRestriction

variable {H G M : Type*} [Group H] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction H M] [SMulCommClass H R M] [DistribMulAction G M] [SMulCommClass G R M]

/-- Restriction of crossed 1-cocycles along a compatible `φ : H →* G`. -/
def resCocycle (φ : H →* G) (hφ : ∀ (h : H) (m : M), h • m = φ h • m) :
    EtaleCocycle R G M →ₗ[R] EtaleCocycle R H M where
  toFun z := EtaleCocycle.ofFun R (fun h ↦ z (φ h)) fun h₁ h₂ ↦ by
    rw [map_mul, z.map_mul (φ h₁) (φ h₂), hφ h₁ (z (φ h₂))]
  map_add' _ _ := EtaleCocycle.ext fun _ ↦ rfl
  map_smul' _ _ := EtaleCocycle.ext fun _ ↦ rfl

variable {R} in
/-- Evaluating `resCocycle R φ hφ z` at `h : H` gives `z (φ h)`. -/
@[scoped simp]
theorem resCocycle_apply (φ : H →* G) (hφ : ∀ (h : H) (m : M), h • m = φ h • m)
    (z : EtaleCocycle R G M) (h : H) : resCocycle R φ hφ z h = z (φ h) := rfl

/-- Restriction of cocycles commutes strictly with principal 1-coboundaries. -/
theorem resCocycle_comp_etaleCoboundary (φ : H →* G) (hφ : ∀ (h : H) (m : M), h • m = φ h • m) :
    (resCocycle R φ hφ).comp (etaleCoboundary R G M) = etaleCoboundary R H M := by
  ext m
  refine EtaleCocycle.ext fun h ↦ ?_
  rw [LinearMap.comp_apply, resCocycle_apply, etaleCoboundary_apply, etaleCoboundary_apply,
    hφ h m]

/-- Restriction homomorphism `Res : H¹(G, M) →ₗ[R] H¹(H, M)` along `φ : H →* G`. -/
def resCohomology (φ : H →* G) (hφ : ∀ (h : H) (m : M), h • m = φ h • m) :
    EtaleFirstCohomology R G M →ₗ[R] EtaleFirstCohomology R H M :=
  Submodule.mapQ (LinearMap.range (etaleCoboundary R G M))
    (LinearMap.range (etaleCoboundary R H M)) (resCocycle R φ hφ) (by
      rintro _ ⟨m, rfl⟩
      refine Submodule.mem_comap.mpr ⟨m, ?_⟩
      exact (LinearMap.congr_fun (resCocycle_comp_etaleCoboundary R φ hφ) m).symm)

variable {R} in
/-- Evaluating `resCohomology` on `cohomologyMk R G M z` gives `cohomologyMk` of `resCocycle`. -/
@[scoped simp]
theorem resCohomology_mk (φ : H →* G) (hφ : ∀ (h : H) (m : M), h • m = φ h • m)
    (z : EtaleCocycle R G M) :
    resCohomology R φ hφ (cohomologyMk R G M z) = cohomologyMk R H M (resCocycle R φ hφ z) := rfl

end GroupRestriction

/-- Restriction along `MonoidHom.id G` is the identity `R`-linear map on `EtaleFirstCohomology`. -/
theorem resCohomology_id (G M : Type*) [Group G] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] :
    resCohomology R (MonoidHom.id G) (fun _ _ ↦ rfl) =
      LinearMap.id (R := R) (M := EtaleFirstCohomology R G M) := by
  ext x
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective R G M x
  exact rfl

/-- Contravariant functoriality of `resCohomology` under composition of group homomorphisms. -/
theorem resCohomology_comp {K H G M : Type*} [Group K] [Group H] [Group G] [AddCommGroup M]
    [Module R M] [DistribMulAction K M] [SMulCommClass K R M] [DistribMulAction H M]
    [SMulCommClass H R M] [DistribMulAction G M] [SMulCommClass G R M]
    (ψ : K →* H) (hψ : ∀ (k : K) (m : M), k • m = ψ k • m)
    (φ : H →* G) (hφ : ∀ (h : H) (m : M), h • m = φ h • m) :
    (resCohomology R ψ hψ).comp (resCohomology R φ hφ) = resCohomology R (φ.comp ψ)
        (fun k m ↦ by rw [hψ k m, hφ (ψ k) m, MonoidHom.comp_apply]) := by
  ext x
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective R G M x
  exact rfl

/-- Canonical restriction `H¹(G, M) →ₗ[R] H¹(S, M)` to any subgroup `S : Subgroup G`. -/
def subgroupResCohomology {G : Type*} [Group G] (S : Subgroup G) (M : Type*) [AddCommGroup M]
    [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    EtaleFirstCohomology R G M →ₗ[R] EtaleFirstCohomology R S M :=
  resCohomology R S.subtype (fun _ _ ↦ rfl)

section CoefficientFunctoriality

variable (G : Type*) [Group G] {M N : Type*} [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M] [AddCommGroup N] [Module R N]
  [DistribMulAction G N] [SMulCommClass G R N]

/-- Pushforward of crossed 1-cocycles along a `G`-equivariant `R`-linear map `f : M →ₗ[R] N`. -/
def mapCocycle (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    EtaleCocycle R G M →ₗ[R] EtaleCocycle R G N where
  toFun z := EtaleCocycle.ofFun R (fun g ↦ f (z g)) fun g h ↦ by
    rw [z.map_mul g h, map_add, hf g (z h)]
  map_add' z₁ z₂ := EtaleCocycle.ext fun g ↦ map_add f (z₁ g) (z₂ g)
  map_smul' r z := EtaleCocycle.ext fun g ↦ LinearMap.map_smul f r (z g)

variable {R} in
/-- Evaluating `mapCocycle R G f hf z` at `g : G` yields `f (z g)`. -/
@[scoped simp]
theorem mapCocycle_apply (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)
    (z : EtaleCocycle R G M) (g : G) : mapCocycle R G f hf z g = f (z g) := rfl

/-- Pushforward of cocycles along `f` intertwines principal 1-coboundaries. -/
theorem mapCocycle_comp_etaleCoboundary (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    (mapCocycle R G f hf).comp (etaleCoboundary R G M) = (etaleCoboundary R G N).comp f := by
  ext m
  refine EtaleCocycle.ext fun g ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapCocycle_apply, etaleCoboundary_apply,
    etaleCoboundary_apply, map_sub, hf g m]

/-- Covariant functoriality `H¹(G, M) →ₗ[R] H¹(G, N)` along a `G`-equivariant `R`-linear map `f`. -/
def mapCohomology (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    EtaleFirstCohomology R G M →ₗ[R] EtaleFirstCohomology R G N :=
  Submodule.mapQ (LinearMap.range (etaleCoboundary R G M))
    (LinearMap.range (etaleCoboundary R G N)) (mapCocycle R G f hf) (by
      rintro _ ⟨m, rfl⟩
      refine Submodule.mem_comap.mpr ⟨f m, ?_⟩
      exact (LinearMap.congr_fun (mapCocycle_comp_etaleCoboundary R G f hf) m).symm)

variable {R} in
/-- Evaluating `mapCohomology` on `cohomologyMk R G M z` projects `mapCocycle R G f hf z`. -/
@[scoped simp]
theorem mapCohomology_mk (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)
    (z : EtaleCocycle R G M) : mapCohomology R G f hf (cohomologyMk R G M z) =
      cohomologyMk R G N (mapCocycle R G f hf z) := rfl

/-- Equivariant `e : M ≃ₗ[R] N` induces `EtaleCocycle R G M ≃ₗ[R] EtaleCocycle R G N`. -/
def congrCocycle (e : M ≃ₗ[R] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    EtaleCocycle R G M ≃ₗ[R] EtaleCocycle R G N where
  toLinearMap := mapCocycle R G e.toLinearMap he
  invFun := mapCocycle R G e.symm.toLinearMap fun g n ↦ by
    have h1 : e (g • e.symm n) = g • e (e.symm n) := he g (e.symm n)
    rw [e.apply_symm_apply] at h1
    exact e.symm_apply_eq.mpr h1.symm
  left_inv z := EtaleCocycle.ext fun g ↦ e.symm_apply_apply (z g)
  right_inv z := EtaleCocycle.ext fun g ↦ e.apply_symm_apply (z g)

/-- Equivariant `e : M ≃ₗ[R] N` induces an isomorphism on `EtaleFirstCohomology`. -/
def congrCohomology (e : M ≃ₗ[R] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    EtaleFirstCohomology R G M ≃ₗ[R] EtaleFirstCohomology R G N where
  toLinearMap := mapCohomology R G e.toLinearMap he
  invFun := mapCohomology R G e.symm.toLinearMap fun g n ↦ by
    have h1 : e (g • e.symm n) = g • e (e.symm n) := he g (e.symm n)
    rw [e.apply_symm_apply] at h1
    exact e.symm_apply_eq.mpr h1.symm
  left_inv x := by
    obtain ⟨z, rfl⟩ := cohomologyMk_surjective R G M x
    change mapCohomology R G e.symm.toLinearMap _
        (mapCohomology R G e.toLinearMap he (cohomologyMk R G M z)) = cohomologyMk R G M z
    rw [mapCohomology_mk, mapCohomology_mk]
    exact congrArg (cohomologyMk R G M) (EtaleCocycle.ext fun g ↦ e.symm_apply_apply (z g))
  right_inv x := by
    obtain ⟨z, rfl⟩ := cohomologyMk_surjective R G N x
    change mapCohomology R G e.toLinearMap he
        (mapCohomology R G e.symm.toLinearMap _ (cohomologyMk R G N z)) = cohomologyMk R G N z
    rw [mapCohomology_mk, mapCohomology_mk]
    exact congrArg (cohomologyMk R G N) (EtaleCocycle.ext fun g ↦ e.apply_symm_apply (z g))

end CoefficientFunctoriality

/-- Type wrapper equipping an `R`-module `M` with the trivial `G`-action `g • m = m`. -/
structure TrivialAction (G M : Type*) where
  /-- Wraps an element of `M` inside `TrivialAction G M`. -/
  ofVal ::
  /-- Underlying element of `M`. -/
  val : M

/-- Extensionality for `TrivialAction G M`. -/
theorem TrivialAction.ext {G M : Type*} {x y : TrivialAction G M}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  exact congrArg TrivialAction.ofVal h

/-- Additive commutative group structure on `TrivialAction G M`. -/
scoped instance instAddCommGroupTrivialAction {G M : Type*} [AddCommGroup M] :
    AddCommGroup (TrivialAction G M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := TrivialAction.ext (add_assoc x.val y.val z.val)
  zero_add x := TrivialAction.ext (zero_add x.val)
  add_zero x := TrivialAction.ext (add_zero x.val)
  nsmul_zero x := TrivialAction.ext (zero_smul ℕ x.val)
  nsmul_succ n x := TrivialAction.ext (succ_nsmul x.val n)
  sub_eq_add_neg x y := TrivialAction.ext (sub_eq_add_neg x.val y.val)
  zsmul_zero' x := TrivialAction.ext (zero_smul ℤ x.val)
  zsmul_succ' n x := TrivialAction.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := TrivialAction.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := TrivialAction.ext (neg_add_cancel x.val)
  add_comm x y := TrivialAction.ext (add_comm x.val y.val)

/-- `R`-module structure on `TrivialAction G M`. -/
scoped instance instModuleTrivialAction {G M : Type*} [AddCommGroup M] [Module R M] :
    Module R (TrivialAction G M) where
  smul r x := ⟨r • x.val⟩
  one_smul x := TrivialAction.ext (one_smul R x.val)
  mul_smul r s x := TrivialAction.ext (mul_smul r s x.val)
  smul_zero r := TrivialAction.ext (smul_zero r)
  smul_add r x y := TrivialAction.ext (smul_add r x.val y.val)
  add_smul r s x := TrivialAction.ext (add_smul r s x.val)
  zero_smul x := TrivialAction.ext (zero_smul R x.val)

/-- Trivial `G`-scalar multiplication on `TrivialAction G M`. -/
scoped instance (priority := high) instSMulTrivialAction {G M : Type*} :
    SMul G (TrivialAction G M) where
  smul _ x := x

/-- Trivial distributive multiplicative action of `G` on `TrivialAction G M`. -/
scoped instance (priority := high) instDistribMulActionTrivialAction {G M : Type*} [Group G]
    [AddCommGroup M] : DistribMulAction G (TrivialAction G M) where
  smul := SMul.smul
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Scalar actions of `G` and `R` commute on `TrivialAction G M`. -/
scoped instance (priority := high) instSMulCommClassTrivialAction {G M : Type*}
    [AddCommGroup M] [Module R M] : SMulCommClass G R (TrivialAction G M) where
  smul_comm _ _ _ := rfl

/-- On `TrivialAction G M`, every element is `G`-invariant (`etaleInvariants = ⊤`). -/
theorem etaleInvariants_trivialAction_eq_top (G M : Type*) [Group G] [AddCommGroup M]
    [Module R M] : etaleInvariants R G (TrivialAction G M) = ⊤ :=
  (etaleInvariants_eq_top_iff R G (TrivialAction G M)).mpr fun _ _ ↦ rfl

/-- On `TrivialAction G M`, the principal 1-coboundary map vanishes identically. -/
theorem etaleCoboundary_trivialAction_eq_zero (G M : Type*) [Group G] [AddCommGroup M]
    [Module R M] : etaleCoboundary R G (TrivialAction G M) = 0 :=
  (etaleCoboundary_eq_zero_iff R G (TrivialAction G M)).mpr
    (etaleInvariants_trivialAction_eq_top R G M)

end RestrictionAndFunctoriality

section TateTwists

/-- The `r`-th Tate-twisted `G`-module `M(χ^r)` attached to `χ : G →* Rˣ`, `r : ℤ`, and `M`,
equipped with `g •_r m = ((χ g) ^ r : R) • (g • m)`. -/
structure TateTwisted {R G : Type*} [CommRing R] [Group G]
    (χ : G →* Rˣ) (r : ℤ) (M : Type*) where
  /-- Wraps an element of `M` inside `TateTwisted χ r M`. -/
  ofUntwisted ::
  /-- Underlying element of the untwisted module `M`. -/
  val : M

variable {R G : Type*} [CommRing R] [Group G]

/-- Extensionality for `TateTwisted χ r M`. -/
theorem TateTwisted.ext {χ : G →* Rˣ} {r : ℤ} {M : Type*}
    {x y : TateTwisted χ r M} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  exact congrArg TateTwisted.ofUntwisted h

/-- Additive commutative group structure on `TateTwisted χ r M`. -/
scoped instance instAddCommGroupTateTwisted (χ : G →* Rˣ) (r : ℤ) (M : Type*) [AddCommGroup M] :
    AddCommGroup (TateTwisted χ r M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := TateTwisted.ext (add_assoc x.val y.val z.val)
  zero_add x := TateTwisted.ext (zero_add x.val)
  add_zero x := TateTwisted.ext (add_zero x.val)
  nsmul_zero x := TateTwisted.ext (zero_smul ℕ x.val)
  nsmul_succ n x := TateTwisted.ext (succ_nsmul x.val n)
  sub_eq_add_neg x y := TateTwisted.ext (sub_eq_add_neg x.val y.val)
  zsmul_zero' x := TateTwisted.ext (zero_smul ℤ x.val)
  zsmul_succ' n x := TateTwisted.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := TateTwisted.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := TateTwisted.ext (neg_add_cancel x.val)
  add_comm x y := TateTwisted.ext (add_comm x.val y.val)

/-- `R`-module structure on `TateTwisted χ r M` inherited from `M`. -/
scoped instance instModuleTateTwisted (χ : G →* Rˣ) (r : ℤ) (M : Type*)
    [AddCommGroup M] [Module R M] : Module R (TateTwisted χ r M) where
  smul a x := ⟨a • x.val⟩
  one_smul x := TateTwisted.ext (one_smul R x.val)
  mul_smul a b x := TateTwisted.ext (mul_smul a b x.val)
  smul_zero a := TateTwisted.ext (smul_zero a)
  smul_add a x y := TateTwisted.ext (smul_add a x.val y.val)
  add_smul a b x := TateTwisted.ext (add_smul a b x.val)
  zero_smul x := TateTwisted.ext (zero_smul R x.val)

/-- Twisted `G`-scalar multiplication `g •_r m = ((χ g) ^ r : R) • (g • m)`. -/
scoped instance (priority := high) instSMulTateTwisted (χ : G →* Rˣ) (r : ℤ) (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction G M] :
    SMul G (TateTwisted χ r M) where
  smul g x := ⟨(((χ g) ^ r : Rˣ) : R) • (g • x.val)⟩

/-- Twisted distributive multiplicative `G`-action on `TateTwisted χ r M`. -/
scoped instance (priority := high) instDistribMulActionTateTwisted (χ : G →* Rˣ) (r : ℤ) (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    DistribMulAction G (TateTwisted χ r M) where
  smul := SMul.smul
  one_smul x := TateTwisted.ext (by
    change (((χ 1) ^ r : Rˣ) : R) • ((1 : G) • x.val) = x.val
    rw [map_one, one_zpow, Units.val_one, one_smul, one_smul])
  mul_smul g h x := TateTwisted.ext (by
    change (((χ (g * h)) ^ r : Rˣ) : R) • ((g * h) • x.val) =
      (((χ g) ^ r : Rˣ) : R) • (g • ((((χ h) ^ r : Rˣ) : R) • (h • x.val)))
    rw [map_mul, mul_zpow, Units.val_mul, smul_comm g (((χ h) ^ r : Rˣ) : R) (h • x.val),
      smul_smul, ← mul_smul])
  smul_zero g := TateTwisted.ext (by
    change (((χ g) ^ r : Rˣ) : R) • (g • (0 : M)) = 0
    rw [smul_zero, smul_zero])
  smul_add g x y := TateTwisted.ext (by
    change (((χ g) ^ r : Rˣ) : R) • (g • (x.val + y.val)) =
      (((χ g) ^ r : Rˣ) : R) • (g • x.val) + (((χ g) ^ r : Rˣ) : R) • (g • y.val)
    rw [smul_add, smul_add])

/-- Commutativity of the twisted `G`-action and `R`-scalar action on `TateTwisted χ r M`. -/
scoped instance (priority := high) instSMulCommClassTateTwisted (χ : G →* Rˣ) (r : ℤ) (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    SMulCommClass G R (TateTwisted χ r M) where
  smul_comm g a x := TateTwisted.ext (by
    change (((χ g) ^ r : Rˣ) : R) • (g • (a • x.val)) = a • ((((χ g) ^ r : Rˣ) : R) • (g • x.val))
    rw [smul_comm g a x.val, smul_smul, mul_comm, smul_smul])

/-- Explicit coordinate formula for the `G`-action on `TateTwisted χ r M`. -/
theorem TateTwisted.val_smul (χ : G →* Rˣ) (r : ℤ) {M : Type*} [AddCommGroup M] [Module R M]
    [DistribMulAction G M] (g : G) (x : TateTwisted χ r M) :
    (g • x).val = (((χ g) ^ r : Rˣ) : R) • (g • x.val) := rfl

/-- Underlying `R`-linear equivalence `TateTwisted χ 0 M ≃ₗ[R] M` for the zero-th Tate twist. -/
def tateTwistedZeroEquiv (χ : G →* Rˣ) (M : Type*) [AddCommGroup M] [Module R M] :
    TateTwisted χ 0 M ≃ₗ[R] M where
  toFun x := x.val
  invFun m := ⟨m⟩
  left_inv _ := TateTwisted.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `tateTwistedZeroEquiv χ M` is `G`-equivariant on all of `G`. -/
theorem tateTwistedZeroEquiv_smul (χ : G →* Rˣ) (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction G M] (g : G) (x : TateTwisted χ 0 M) :
    tateTwistedZeroEquiv χ M (g • x) = g • tateTwistedZeroEquiv χ M x := by
  change (((χ g) ^ (0 : ℤ) : Rˣ) : R) • (g • x.val) = g • x.val
  rw [zpow_zero, Units.val_one, one_smul]

/-- Induced `R`-linear isomorphism `H¹(G, M(χ^0)) ≃ₗ[R] H¹(G, M)` on first cohomology. -/
def tateTwistedZeroCohomologyEquiv (χ : G →* Rˣ) (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] :
    EtaleFirstCohomology R G (TateTwisted χ 0 M) ≃ₗ[R] EtaleFirstCohomology R G M :=
  congrCohomology R G (tateTwistedZeroEquiv χ M) (tateTwistedZeroEquiv_smul χ M)

/-- Canonical `R`-linear equivalence `TateTwisted χ r (TateTwisted χ s M) ≃ₗ[R]
TateTwisted χ (r + s) M` for iterated Tate twists. -/
def tateTwistedAddEquiv (χ : G →* Rˣ) (r s : ℤ) (M : Type*) [AddCommGroup M] [Module R M] :
    TateTwisted χ r (TateTwisted χ s M) ≃ₗ[R] TateTwisted χ (r + s) M where
  toFun x := ⟨x.val.val⟩
  invFun y := ⟨⟨y.val⟩⟩
  left_inv _ := TateTwisted.ext (TateTwisted.ext rfl)
  right_inv _ := TateTwisted.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `tateTwistedAddEquiv χ r s M` is `G`-equivariant for every `g : G`. -/
theorem tateTwistedAddEquiv_smul (χ : G →* Rˣ) (r s : ℤ) (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M]
    (g : G) (x : TateTwisted χ r (TateTwisted χ s M)) :
    tateTwistedAddEquiv χ r s M (g • x) = g • tateTwistedAddEquiv χ r s M x := by
  refine TateTwisted.ext ?_
  change (((χ g) ^ r : Rˣ) : R) • ((((χ g) ^ s : Rˣ) : R) • (g • x.val.val)) =
    (((χ g) ^ (r + s) : Rˣ) : R) • (g • x.val.val)
  rw [smul_smul, ← Units.val_mul, ← zpow_add]

/-- Induced `R`-linear isomorphism `H¹(G, (M(χ^s))(χ^r)) ≃ₗ[R] H¹(G, M(χ^(r + s)))`. -/
def tateTwistedAddCohomologyEquiv (χ : G →* Rˣ) (r s : ℤ) (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] :
    EtaleFirstCohomology R G (TateTwisted χ r (TateTwisted χ s M)) ≃ₗ[R]
      EtaleFirstCohomology R G (TateTwisted χ (r + s) M) :=
  congrCohomology R G (tateTwistedAddEquiv χ r s M) (tateTwistedAddEquiv_smul χ r s M)

/-- Inverse-twist cancellation equivalence `TateTwisted χ r (TateTwisted χ (-r) M) ≃ₗ[R] M`. -/
def tateTwistedCancelEquiv (χ : G →* Rˣ) (r : ℤ) (M : Type*) [AddCommGroup M] [Module R M] :
    TateTwisted χ r (TateTwisted χ (-r) M) ≃ₗ[R] M where
  toFun x := x.val.val
  invFun m := ⟨⟨m⟩⟩
  left_inv _ := TateTwisted.ext (TateTwisted.ext rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `G`-equivariance of `tateTwistedCancelEquiv χ r M`. -/
theorem tateTwistedCancelEquiv_smul (χ : G →* Rˣ) (r : ℤ) (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M]
    (g : G) (x : TateTwisted χ r (TateTwisted χ (-r) M)) :
    tateTwistedCancelEquiv χ r M (g • x) = g • tateTwistedCancelEquiv χ r M x := by
  change (((χ g) ^ r : Rˣ) : R) • ((((χ g) ^ (-r) : Rˣ) : R) • (g • x.val.val)) = g • x.val.val
  rw [smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]

end TateTwists

section SouleTwistShifting

variable {R G : Type*} [CommRing R] [Group G]

/-- **Soulé's twist-shifting `R`-linear equivalence** `TateTwisted χ j M ≃ₗ[R] M` (C. Soulé,
*Invent. Math.* **55**, 1979, K. Kato, *Astérisque* **295**, 2004, §8.4), which becomes
equivariant upon restricting `G` to `χ.ker`. -/
def souleTwistShiftEquiv (χ : G →* Rˣ) (j : ℤ) (M : Type*) [AddCommGroup M] [Module R M] :
    TateTwisted χ j M ≃ₗ[R] M where
  toFun x := x.val
  invFun m := ⟨m⟩
  left_inv _ := TateTwisted.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over any subgroup `H ≤ χ.ker`, `souleTwistShiftEquiv χ j M` is `H`-equivariant. -/
theorem souleTwistShiftEquiv_smul_of_le_ker (χ : G →* Rˣ) {H : Subgroup G} (hH : H ≤ χ.ker)
    (j : ℤ) (M : Type*) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (h : H) (x : TateTwisted χ j M) :
    souleTwistShiftEquiv χ j M (h • x) = h • souleTwistShiftEquiv χ j M x := by
  have hker : χ (h : G) = 1 := MonoidHom.mem_ker.mp (hH h.2)
  change (((χ (h : G)) ^ j : Rˣ) : R) • ((h : G) • x.val) = (h : G) • x.val
  rw [hker, one_zpow, Units.val_one, one_smul]

/-- Over `χ.ker`, `souleTwistShiftEquiv χ j M` is `χ.ker`-equivariant for every `j : ℤ`. -/
theorem souleTwistShiftEquiv_ker_smul (χ : G →* Rˣ) (j : ℤ) (M : Type*) [AddCommGroup M]
    [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (h : χ.ker) (x : TateTwisted χ j M) :
    souleTwistShiftEquiv χ j M (h • x) = h • souleTwistShiftEquiv χ j M x :=
  souleTwistShiftEquiv_smul_of_le_ker χ (le_refl χ.ker) j M h x

/-- Induced `R`-linear equivalence on crossed 1-cocycles over `χ.ker`. -/
def souleKerCocycleEquiv (χ : G →* Rˣ) (j : ℤ) (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] :
    EtaleCocycle R χ.ker (TateTwisted χ j M) ≃ₗ[R] EtaleCocycle R χ.ker M :=
  congrCocycle R χ.ker (souleTwistShiftEquiv χ j M) (souleTwistShiftEquiv_ker_smul χ j M)

/-- **Soulé's subgroup twist-shifting cohomology isomorphism** for any `H ≤ χ.ker`. -/
def souleSubgroupCohomologyEquiv (χ : G →* Rˣ) {H : Subgroup G} (hH : H ≤ χ.ker) (j : ℤ)
    (M : Type*) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    EtaleFirstCohomology R H (TateTwisted χ j M) ≃ₗ[R] EtaleFirstCohomology R H M :=
  congrCohomology R H (souleTwistShiftEquiv χ j M) (souleTwistShiftEquiv_smul_of_le_ker χ hH j M)

/-- **Soulé's twist-shifting isomorphism on `H¹(ker χ, -)`**: `TateTwisted χ j M` has first
cohomology over `χ.ker` canonically `R`-linearly isomorphic to that of `M`. -/
def souleKerCohomologyEquiv (χ : G →* Rˣ) (j : ℤ) (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] :
    EtaleFirstCohomology R χ.ker (TateTwisted χ j M) ≃ₗ[R] EtaleFirstCohomology R χ.ker M :=
  souleSubgroupCohomologyEquiv χ (le_refl χ.ker) j M

/-- Soulé's restricted twist-shifting homomorphism `H¹(G, M) →ₗ[R] H¹(ker χ, M(χ^j))`. -/
def souleRestrictedTwistMap (χ : G →* Rˣ) (j : ℤ) (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] :
    EtaleFirstCohomology R G M →ₗ[R] EtaleFirstCohomology R χ.ker (TateTwisted χ j M) :=
  (souleKerCohomologyEquiv χ j M).symm.toLinearMap.comp (subgroupResCohomology R χ.ker M)

/-- Explicit cocycle formula for `souleRestrictedTwistMap χ j M` on `cohomologyMk R G M z`. -/
theorem souleRestrictedTwistMap_mk (χ : G →* Rˣ) (j : ℤ) (M : Type*) [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] (z : EtaleCocycle R G M) :
    souleRestrictedTwistMap χ j M (cohomologyMk R G M z) =
      cohomologyMk R χ.ker (TateTwisted χ j M)
        ((souleKerCocycleEquiv χ j M).symm (resCocycle R χ.ker.subtype (fun _ _ ↦ rfl) z)) := rfl

end SouleTwistShifting

section IwasawaQuotientTower

variable (R : Type*) [CommRing R] (p : ℕ)

/-- Level-`n` finite cyclotomic Iwasawa quotient algebra `R[X] ⧸ (ω_{p, n}(X))`. -/
abbrev IwasawaQuotLayer (n : ℕ) : Type _ := R[X] ⧸ Ideal.span {Iwasawa.omegaPoly p R n}

/-- Canonical quotient ring homomorphism `R[X] →+* IwasawaQuotLayer R p n`. -/
noncomputable def layerMk (n : ℕ) : R[X] →+* IwasawaQuotLayer R p n :=
  Ideal.Quotient.mk (Ideal.span {Iwasawa.omegaPoly p R n})

/-- `layerMk R p n` is surjective. -/
theorem layerMk_surjective (n : ℕ) : Function.Surjective (layerMk R p n) :=
  Ideal.Quotient.mk_surjective

/-- `layerMk R p n` annihilates `Iwasawa.omegaPoly p R n`. -/
@[scoped simp]
theorem layerMk_omegaPoly (n : ℕ) : layerMk R p n (Iwasawa.omegaPoly p R n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (Iwasawa.omegaPoly p R n))

/-- Every polynomial in `Ideal.span {Iwasawa.omegaPoly p R n}` evaluates to `0` at `X = 0`. -/
theorem eval_zero_eq_zero_of_mem_span_omegaPoly (n : ℕ) {f : R[X]}
    (hf : f ∈ Ideal.span {Iwasawa.omegaPoly p R n}) : f.eval 0 = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [Polynomial.eval_mul, Iwasawa.eval_zero_omegaPoly, zero_mul]

/-- Canonical augmentation ring homomorphism `IwasawaQuotLayer R p n →+* R` (`X ↦ 0`). -/
noncomputable def layerAugmentation (n : ℕ) : IwasawaQuotLayer R p n →+* R :=
  Ideal.Quotient.lift (Ideal.span {Iwasawa.omegaPoly p R n}) (Polynomial.evalRingHom (0 : R))
    fun _ hf ↦ eval_zero_eq_zero_of_mem_span_omegaPoly R p n hf

/-- Evaluating `layerAugmentation R p n` on `layerMk R p n f` returns `f.eval 0`. -/
@[scoped simp]
theorem layerAugmentation_mk (n : ℕ) (f : R[X]) :
    layerAugmentation R p n (layerMk R p n f) = f.eval 0 := rfl

/-- `layerAugmentation R p n` is surjective, split by `Polynomial.C`. -/
theorem layerAugmentation_surjective (n : ℕ) : Function.Surjective (layerAugmentation R p n) :=
  fun r ↦ ⟨layerMk R p n (Polynomial.C r), by rw [layerAugmentation_mk, Polynomial.eval_C]⟩

/-- At level `0`, `layerAugmentation R p 0` gives `IwasawaQuotLayer R p 0 ≃+* R`. -/
noncomputable def layerZeroEquiv : IwasawaQuotLayer R p 0 ≃+* R where
  toFun := layerAugmentation R p 0
  invFun r := layerMk R p 0 (Polynomial.C r)
  left_inv x := by
    obtain ⟨f, rfl⟩ := layerMk_surjective R p 0 x
    rw [layerAugmentation_mk]
    change Ideal.Quotient.mk _ (Polynomial.C (f.eval 0)) = Ideal.Quotient.mk _ f
    rw [Ideal.Quotient.eq, Iwasawa.omegaPoly_zero, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  right_inv r := by
    rw [layerAugmentation_mk, Polynomial.eval_C]
  map_mul' := map_mul (layerAugmentation R p 0)
  map_add' := map_add (layerAugmentation R p 0)

/-- Antitone ideal containment `(ω_{p, n}) ≤ (ω_{p, m})` for `m ≤ n` via `nuPoly_mul_omegaPoly`. -/
theorem span_omegaPoly_antitone [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    Ideal.span {Iwasawa.omegaPoly p R n} ≤ Ideal.span {Iwasawa.omegaPoly p R m} := by
  rw [Ideal.span_singleton_le_span_singleton]
  exact ⟨Iwasawa.nuPoly p R m n, by rw [mul_comm, Iwasawa.nuPoly_mul_omegaPoly p R h]⟩

/-- Canonical transition ring homomorphism `IwasawaQuotLayer R p n →+* IwasawaQuotLayer R p m` for
`m ≤ n`. -/
noncomputable def layerTransition [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    IwasawaQuotLayer R p n →+* IwasawaQuotLayer R p m :=
  Ideal.Quotient.factor (span_omegaPoly_antitone R p h)

/-- `layerTransition R p h` reduces polynomial representatives modulo `ω_{p, m}`. -/
@[scoped simp]
theorem layerTransition_mk [Fact p.Prime] {m n : ℕ} (h : m ≤ n) (f : R[X]) :
    layerTransition R p h (layerMk R p n f) = layerMk R p m f := rfl

/-- Every transition map `layerTransition R p h` is surjective. -/
theorem layerTransition_surjective [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (layerTransition R p h) := fun x ↦ by
  obtain ⟨f, rfl⟩ := layerMk_surjective R p m x
  exact ⟨layerMk R p n f, rfl⟩

/-- At `m = n`, `layerTransition R p (le_refl n)` is the identity ring homomorphism. -/
@[scoped simp]
theorem layerTransition_self [Fact p.Prime] (n : ℕ) :
    layerTransition R p (le_refl n) = RingHom.id (IwasawaQuotLayer R p n) := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := layerMk_surjective R p n x
  exact rfl

/-- Tower functoriality `(layerTransition hkm) ∘ (layerTransition hmn)` for `k ≤ m ≤ n`. -/
theorem layerTransition_comp [Fact p.Prime] {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (layerTransition R p hkm).comp (layerTransition R p hmn) =
      layerTransition R p (le_trans hkm hmn) := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := layerMk_surjective R p n x
  exact rfl

/-- Transition homomorphisms commute with `layerAugmentation`. -/
theorem layerAugmentation_comp_transition [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    (layerAugmentation R p m).comp (layerTransition R p h) = layerAugmentation R p n := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := layerMk_surjective R p n x
  exact rfl

/-- Multiplication by `Iwasawa.nuPoly p R m n` maps `(ω_{p, m})` into `(ω_{p, n})` for `m ≤ n`. -/
theorem nuPoly_mul_mem_span_omegaPoly [Fact p.Prime] {m n : ℕ} (h : m ≤ n) {f : R[X]}
    (hf : f ∈ Ideal.span {Iwasawa.omegaPoly p R m}) :
    Iwasawa.nuPoly p R m n * f ∈ Ideal.span {Iwasawa.omegaPoly p R n} := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [Ideal.mem_span_singleton]
  refine ⟨q, ?_⟩
  rw [← mul_assoc, Iwasawa.nuPoly_mul_omegaPoly p R h]

/-- Relative-norm transfer `R`-linear map `IwasawaQuotLayer R p m →ₗ[R] IwasawaQuotLayer R p n` for
`m ≤ n`, induced by multiplying representatives by `Iwasawa.nuPoly p R m n`. -/
noncomputable def layerNormMul [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    IwasawaQuotLayer R p m →ₗ[R] IwasawaQuotLayer R p n where
  toFun x := Quot.liftOn x (fun f ↦ layerMk R p n (Iwasawa.nuPoly p R m n * f)) fun a b hab ↦ by
    rw [← sub_eq_zero, ← map_sub, ← mul_sub, layerMk, Ideal.Quotient.eq_zero_iff_mem]
    exact nuPoly_mul_mem_span_omegaPoly R p h
      ((Submodule.quotientRel_def (Ideal.span {Iwasawa.omegaPoly p R m})).mp hab)
  map_add' x y := by
    obtain ⟨a, rfl⟩ := layerMk_surjective R p m x
    obtain ⟨b, rfl⟩ := layerMk_surjective R p m y
    change layerMk R p n (Iwasawa.nuPoly p R m n * (a + b)) =
      layerMk R p n (Iwasawa.nuPoly p R m n * a) + layerMk R p n (Iwasawa.nuPoly p R m n * b)
    rw [mul_add, map_add]
  map_smul' r x := by
    obtain ⟨a, rfl⟩ := layerMk_surjective R p m x
    change layerMk R p n (Iwasawa.nuPoly p R m n * (r • a)) =
      r • layerMk R p n (Iwasawa.nuPoly p R m n * a)
    rw [mul_smul_comm]
    exact rfl

/-- Evaluating `layerNormMul R p h` on `layerMk R p m f` multiplies `f` by `nuPoly p R m n`. -/
@[scoped simp]
theorem layerNormMul_mk [Fact p.Prime] {m n : ℕ} (h : m ≤ n) (f : R[X]) :
    layerNormMul R p h (layerMk R p m f) = layerMk R p n (Iwasawa.nuPoly p R m n * f) := rfl

/-- At `m = n`, `layerNormMul R p (le_refl n)` is the identity `R`-linear map. -/
@[scoped simp]
theorem layerNormMul_self [Fact p.Prime] (n : ℕ) :
    layerNormMul R p (le_refl n) = LinearMap.id (R := R) (M := IwasawaQuotLayer R p n) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := layerMk_surjective R p n x
  rw [LinearMap.id_apply, layerNormMul_mk, Iwasawa.nuPoly_self, one_mul]

/-- **Tower associativity of relative-norm multiplication** for `k ≤ m ≤ n` via
`Iwasawa.nuPoly_mul_nuPoly`. -/
theorem layerNormMul_comp [Fact p.Prime] {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (layerNormMul R p hmn).comp (layerNormMul R p hkm) =
      layerNormMul R p (le_trans hkm hmn) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := layerMk_surjective R p k x
  rw [LinearMap.comp_apply, layerNormMul_mk, layerNormMul_mk, layerNormMul_mk, ← mul_assoc,
    mul_comm (Iwasawa.nuPoly p R m n) (Iwasawa.nuPoly p R k m),
    Iwasawa.nuPoly_mul_nuPoly p R hkm hmn]

/-- **Augmentation scaling of `layerTransition ∘ layerNormMul`**: for `m ≤ n`, `layerNormMul`
followed by `layerTransition` scales `layerAugmentation` at `X = 0` by `p ^ (n - m)`. -/
theorem layerAugmentation_transition_normMul [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    (x : IwasawaQuotLayer R p m) :
    layerAugmentation R p m (layerTransition R p h (layerNormMul R p h x)) =
      (p : R) ^ (n - m) * layerAugmentation R p m x := by
  obtain ⟨f, rfl⟩ := layerMk_surjective R p m x
  rw [layerNormMul_mk, layerTransition_mk, layerAugmentation_mk, layerAugmentation_mk,
    Polynomial.eval_mul, Iwasawa.eval_zero_nuPoly p R m n]

/-- At level `m = 0`, `layerTransition ∘ layerNormMul` acts on `IwasawaQuotLayer R p 0` as scalar
multiplication by `(p : R) ^ n`. -/
theorem layerTransition_normMul_zero [Fact p.Prime] (n : ℕ) (x : IwasawaQuotLayer R p 0) :
    layerTransition R p (Nat.zero_le n) (layerNormMul R p (Nat.zero_le n) x) =
      ((p : R) ^ n) • x := by
  apply (layerZeroEquiv R p).injective
  have hlhs : layerZeroEquiv R p
      (layerTransition R p (Nat.zero_le n) (layerNormMul R p (Nat.zero_le n) x)) =
      (p : R) ^ n * layerAugmentation R p 0 x := by
    change layerAugmentation R p 0
        (layerTransition R p (Nat.zero_le n) (layerNormMul R p (Nat.zero_le n) x)) =
      (p : R) ^ n * layerAugmentation R p 0 x
    rw [layerAugmentation_transition_normMul R p (Nat.zero_le n) x, Nat.sub_zero]
  rw [hlhs]
  obtain ⟨f, rfl⟩ := layerMk_surjective R p 0 x
  change (p : R) ^ n * layerAugmentation R p 0 (layerMk R p 0 f) =
    layerAugmentation R p 0 (layerMk R p 0 (((p : R) ^ n) • f))
  rw [layerAugmentation_mk, layerAugmentation_mk, Polynomial.eval_smul, smul_eq_mul]

end IwasawaQuotientTower

section CyclotomicModNineProducer

/-- The cyclotomic Galois group `(ZMod 9)ˣ` at `p = 3`, level `2` has cardinality `6`. -/
theorem card_zmodNine_units : Fintype.card (ZMod 9)ˣ = 6 := by decide

/-- The primitive root `2 mod 9` as a unit in `(ZMod 9)ˣ`. -/
def unitTwoModNine : (ZMod 9)ˣ := ⟨2, 5, by decide, by decide⟩

/-- The wild `1 + 3 ℤ/9ℤ` generator `4 mod 9` as a unit in `(ZMod 9)ˣ`. -/
def unitFourModNine : (ZMod 9)ˣ := ⟨4, 7, by decide, by decide⟩

/-- Complex conjugation `-1 = 8 mod 9` as a unit in `(ZMod 9)ˣ`. -/
def unitEightModNine : (ZMod 9)ˣ := ⟨8, 8, by decide, by decide⟩

/-- Teichmüller cubing character `(ZMod 9)ˣ →* (ZMod 9)ˣ` (`u ↦ u ^ 3`) lifting mod-`3` units. -/
def teichmullerModNine : (ZMod 9)ˣ →* (ZMod 9)ˣ where
  toFun u := u ^ 3
  map_one' := one_pow 3
  map_mul' u v := mul_pow u v 3

/-- `teichmullerModNine.ker` equals `(ZMod.unitsMap (3 ∣ 9)).ker`. -/
theorem ker_teichmullerModNine_eq_ker_modThree :
    teichmullerModNine.ker = (ZMod.unitsMap (by decide : 3 ∣ 9)).ker := by
  ext u
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  revert u
  decide

/-- `unitFourModNine` (`4 ≡ 1 mod 3`) lies in `teichmullerModNine.ker`. -/
theorem unitFourModNine_mem_ker_teichmuller :
    unitFourModNine ∈ teichmullerModNine.ker := by
  rw [MonoidHom.mem_ker]
  decide

/-- Concrete `(ZMod 9)ˣ`-module `ZModNineUntwisted`, defined as the `(-1)`-st Tate twist of the
faithful unit module `ZMod 9`. -/
abbrev ZModNineUntwisted : Type := TateTwisted (MonoidHom.id (ZMod 9)ˣ) (-1) (ZMod 9)

/-- Every `u : (ZMod 9)ˣ` acts trivially on `ZModNineUntwisted`. -/
theorem zmodNineUntwisted_smul (u : (ZMod 9)ˣ) (x : ZModNineUntwisted) :
    u • x = x := by
  refine TateTwisted.ext ?_
  change ((((MonoidHom.id (ZMod 9)ˣ u) ^ (-1 : ℤ) : (ZMod 9)ˣ) : ZMod 9) *
    ((u : ZMod 9) * x.val)) = x.val
  rw [MonoidHom.id_apply, zpow_neg_one, ← mul_assoc, Units.inv_mul, one_mul]

/-- Every principal 1-coboundary on `ZModNineUntwisted` vanishes identically. -/
theorem etaleCoboundary_zmodNineUntwisted_eq_zero :
    etaleCoboundary (ZMod 9) (ZMod 9)ˣ ZModNineUntwisted = 0 := by
  rw [etaleCoboundary_eq_zero_iff, etaleInvariants_eq_top_iff]
  exact zmodNineUntwisted_smul

/-- Explicit 3-adic logarithm 1-cocycle `u ↦ ⟨u² - 1⟩` on `(ZMod 9)ˣ`. -/
def zmodNineLogCocycle : EtaleCocycle (ZMod 9) (ZMod 9)ˣ ZModNineUntwisted :=
  EtaleCocycle.ofFun (ZMod 9) (fun u ↦ ⟨(u : ZMod 9) ^ 2 - 1⟩) fun u v ↦ by
    rw [zmodNineUntwisted_smul]
    refine TateTwisted.ext ?_
    change ((u * v : (ZMod 9)ˣ) : ZMod 9) ^ 2 - 1 =
      ((u : ZMod 9) ^ 2 - 1) + ((v : ZMod 9) ^ 2 - 1)
    revert u v
    decide

/-- Cohomology class of `zmodNineLogCocycle` in `EtaleFirstCohomology`. -/
def zmodNineLogClass : EtaleFirstCohomology (ZMod 9) (ZMod 9)ˣ ZModNineUntwisted :=
  cohomologyMk (ZMod 9) (ZMod 9)ˣ ZModNineUntwisted zmodNineLogCocycle

/-- `zmodNineLogCocycle` is not a principal 1-coboundary on `(ZMod 9)ˣ`. -/
theorem zmodNineLogCocycle_not_mem_coboundary : zmodNineLogCocycle ∉
      LinearMap.range (etaleCoboundary (ZMod 9) (ZMod 9)ˣ ZModNineUntwisted) := by
  rintro ⟨m, hm⟩
  rw [etaleCoboundary_zmodNineUntwisted_eq_zero, LinearMap.zero_apply] at hm
  have hval : (zmodNineLogCocycle unitTwoModNine).val = (0 : ZModNineUntwisted).val :=
    congrArg TateTwisted.val (congrArg (fun z ↦ z unitTwoModNine) hm.symm)
  exact absurd hval (by decide)

/-- `zmodNineLogClass` is non-zero in `EtaleFirstCohomology`. -/
theorem zmodNineLogClass_ne_zero : zmodNineLogClass ≠ 0 := by
  intro hzero
  rw [zmodNineLogClass, cohomologyMk_eq_zero_iff] at hzero
  exact zmodNineLogCocycle_not_mem_coboundary hzero

/-- `EtaleFirstCohomology (ZMod 9) (ZMod 9)ˣ ZModNineUntwisted` is nontrivial. -/
theorem nontrivial_cohomology_zmodNineUntwisted :
    Nontrivial (EtaleFirstCohomology (ZMod 9) (ZMod 9)ˣ ZModNineUntwisted) :=
  ⟨⟨zmodNineLogClass, 0, zmodNineLogClass_ne_zero⟩⟩

/-- `zmodNineLogClass` is killed by `3 : ZMod 9`, exhibiting exact `3`-torsion in `H¹`. -/
theorem three_smul_zmodNineLogClass : (3 : ZMod 9) • zmodNineLogClass = 0 := by
  rw [zmodNineLogClass, ← LinearMap.map_smul, cohomologyMk_eq_zero_iff]
  refine ⟨0, ?_⟩
  rw [map_zero]
  refine EtaleCocycle.ext fun u ↦ (TateTwisted.ext ?_).symm
  change (3 : ZMod 9) * ((u : ZMod 9) ^ 2 - 1) = 0
  revert u
  decide

/-- Concrete Soulé-twisted cohomology class over `teichmullerModNine.ker` for every `j : ℤ`. -/
def zmodNineSouleTwistedClass (j : ℤ) : EtaleFirstCohomology (ZMod 9) teichmullerModNine.ker
      (TateTwisted teichmullerModNine j ZModNineUntwisted) :=
  souleRestrictedTwistMap teichmullerModNine j ZModNineUntwisted zmodNineLogClass

/-- For every twist `j : ℤ`, `zmodNineSouleTwistedClass j` is non-zero in `EtaleFirstCohomology`
over `teichmullerModNine.ker`. -/
theorem zmodNineSouleTwistedClass_ne_zero (j : ℤ) :
    zmodNineSouleTwistedClass j ≠ 0 := by
  intro hj
  rw [zmodNineSouleTwistedClass, zmodNineLogClass, souleRestrictedTwistMap_mk,
    cohomologyMk_eq_zero_iff] at hj
  obtain ⟨m, hm⟩ := hj
  let h4 : teichmullerModNine.ker := ⟨unitFourModNine, unitFourModNine_mem_ker_teichmuller⟩
  have hfour := congrArg (fun z ↦ (z h4).val.val) hm
  have hcob : (etaleCoboundary (ZMod 9) teichmullerModNine.ker
      (TateTwisted teichmullerModNine j ZModNineUntwisted) m h4).val.val = 0 := by
    have hker : (h4 • m).val = h4 • m.val :=
      souleTwistShiftEquiv_ker_smul teichmullerModNine j ZModNineUntwisted h4 m
    change (h4 • m).val.val - m.val.val = 0
    rw [hker]
    change (unitFourModNine • m.val).val - m.val.val = 0
    rw [zmodNineUntwisted_smul, sub_self]
  rw [hcob] at hfour
  change (0 : ZMod 9) = (unitFourModNine : ZMod 9) ^ 2 - 1 at hfour
  exact absurd hfour (by decide)

end CyclotomicModNineProducer

section DihedralSignProducer

/-- The symmetric group `S₃ ≅ DihedralGroup 3` has cardinality `6`. -/
theorem card_dihedralThree : Fintype.card (DihedralGroup 3) = 6 := by decide

/-- `DihedralGroup 3` is genuinely non-abelian: `r 1` and `sr 0` do not commute. -/
theorem dihedralThree_noncomm : DihedralGroup.r (1 : ZMod 3) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide

/-- Sign character `DihedralGroup 3 →* ℤˣ` sending rotations `r i` to `1` and reflections `sr i`
to `-1`. -/
def dihedralSignChar : DihedralGroup 3 →* ℤˣ where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => -1
  map_one' := rfl
  map_mul' g h := by
    cases g with
    | r i =>
      cases h with
      | r j =>
        rw [DihedralGroup.r_mul_r, mul_one]
      | sr j =>
        rw [DihedralGroup.r_mul_sr, one_mul]
    | sr i =>
      cases h with
      | r j =>
        rw [DihedralGroup.sr_mul_r, mul_one]
      | sr j =>
        rw [DihedralGroup.sr_mul_sr]
        change (1 : ℤˣ) = (-1 : ℤˣ) * (-1 : ℤˣ)
        decide

/-- Integral sign-twisted `DihedralGroup 3`-module `ℤ(sgn)`. -/
abbrev DihedralSignModule : Type :=
  TateTwisted dihedralSignChar 1 (TrivialAction (DihedralGroup 3) ℤ)

/-- Rotations `DihedralGroup.r i` act as the identity on `DihedralSignModule`. -/
theorem dihedralSignModule_r_smul (i : ZMod 3) (x : DihedralSignModule) :
    DihedralGroup.r i • x = x := by
  refine TateTwisted.ext (TrivialAction.ext ?_)
  change (1 : ℤ) * x.val.val = x.val.val
  exact one_mul x.val.val

/-- Reflections `DihedralGroup.sr i` negate elements of `DihedralSignModule`. -/
theorem dihedralSignModule_sr_smul (i : ZMod 3) (x : DihedralSignModule) :
    (DihedralGroup.sr i • x).val.val = -x.val.val := by
  change (-1 : ℤ) * x.val.val = -x.val.val
  exact neg_one_mul x.val.val

/-- Explicit crossed 1-cocycle on non-abelian `DihedralGroup 3` valued in `DihedralSignModule`,
mapping rotations `r i` to `0` and reflections `sr i` to `1`. -/
def dihedralSignCocycle : EtaleCocycle ℤ (DihedralGroup 3) DihedralSignModule :=
  EtaleCocycle.ofFun ℤ (fun | DihedralGroup.r _ => ⟨⟨0⟩⟩ | DihedralGroup.sr _ => ⟨⟨1⟩⟩)
    fun g h ↦ by
      cases g with
      | r _ =>
        cases h with
        | r _ => rfl
        | sr _ => rfl
      | sr _ =>
        cases h with
        | r _ => rfl
        | sr _ => rfl

/-- Cohomology class of `dihedralSignCocycle` in `EtaleFirstCohomology`. -/
def dihedralSignClass : EtaleFirstCohomology ℤ (DihedralGroup 3) DihedralSignModule :=
  cohomologyMk ℤ (DihedralGroup 3) DihedralSignModule dihedralSignCocycle

/-- `dihedralSignClass` is non-zero because every principal coboundary evaluates to `-2 * m` at
`sr 0`, whereas `dihedralSignCocycle (sr 0)` has value `1`. -/
theorem dihedralSignClass_ne_zero : dihedralSignClass ≠ 0 := by
  intro hzero
  rw [dihedralSignClass, cohomologyMk_eq_zero_iff] at hzero
  obtain ⟨m, hm⟩ := hzero
  have hsr : (etaleCoboundary ℤ (DihedralGroup 3) DihedralSignModule m
      (DihedralGroup.sr 0)).val.val = (dihedralSignCocycle (DihedralGroup.sr 0)).val.val :=
    congrArg (fun x : DihedralSignModule ↦ x.val.val)
      (congrArg (fun z ↦ z (DihedralGroup.sr 0)) hm)
  have hcob : (etaleCoboundary ℤ (DihedralGroup 3) DihedralSignModule m
      (DihedralGroup.sr 0)).val.val = -m.val.val - m.val.val := by
    change (DihedralGroup.sr 0 • m).val.val - m.val.val = -m.val.val - m.val.val
    rw [dihedralSignModule_sr_smul]
  rw [hcob] at hsr
  change -m.val.val - m.val.val = 1 at hsr
  omega

/-- Doubling `dihedralSignCocycle` yields `etaleCoboundary ... ⟨⟨-1⟩⟩`. -/
theorem two_smul_dihedralSignCocycle_eq_coboundary : (2 : ℤ) • dihedralSignCocycle =
      etaleCoboundary ℤ (DihedralGroup 3) DihedralSignModule ⟨⟨-1⟩⟩ := by
  refine EtaleCocycle.ext fun g ↦ TateTwisted.ext (TrivialAction.ext ?_)
  cases g with
  | r i =>
    change (2 : ℤ) * 0 = (1 : ℤ) * (-1) - (-1)
    omega
  | sr i =>
    change (2 : ℤ) * 1 = (-1 : ℤ) * (-1) - (-1)
    omega

/-- `dihedralSignClass` is annihilated by `2 : ℤ`, establishing a non-trivial `2`-torsion class in
`EtaleFirstCohomology` over non-abelian `DihedralGroup 3`. -/
theorem two_smul_dihedralSignClass : (2 : ℤ) • dihedralSignClass = 0 := by
  have hmap : cohomologyMk ℤ (DihedralGroup 3) DihedralSignModule ((2 : ℤ) • dihedralSignCocycle) =
      (2 : ℤ) • dihedralSignClass :=
    map_zsmul (cohomologyMk ℤ (DihedralGroup 3) DihedralSignModule) 2 dihedralSignCocycle
  rw [← hmap, two_smul_dihedralSignCocycle_eq_coboundary, cohomologyMk_etaleCoboundary]

/-- `EtaleFirstCohomology ℤ (DihedralGroup 3) DihedralSignModule` is nontrivial. -/
theorem nontrivial_cohomology_dihedralSignModule :
    Nontrivial (EtaleFirstCohomology ℤ (DihedralGroup 3) DihedralSignModule) :=
  ⟨⟨dihedralSignClass, 0, dihedralSignClass_ne_zero⟩⟩

end DihedralSignProducer

section SharpnessAndCounterexamples

/-- Untwisted `(ZMod 5)ˣ`-module `ZMod 5` with trivial Galois action. -/
abbrev ZModFiveUntwisted : Type := TrivialAction (ZMod 5)ˣ (ZMod 5)

/-- First cyclotomic Tate twist `(ZMod 5)(χ)` over the full group `(ZMod 5)ˣ`. -/
abbrev ZModFiveTwisted : Type := TateTwisted (MonoidHom.id (ZMod 5)ˣ) 1 ZModFiveUntwisted

/-- Primitive root `2 mod 5` as a unit in `(ZMod 5)ˣ`. -/
def unitTwoModFive : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- Sharpness #1a: untwisted `ZModFiveUntwisted` has nonzero `(ZMod 5)ˣ`-invariants. -/
theorem nontrivial_invariants_zmodFiveUntwisted :
    Nontrivial (etaleInvariants (ZMod 5) (ZMod 5)ˣ ZModFiveUntwisted) := by
  refine ⟨⟨⟨⟨1⟩, fun _ ↦ rfl⟩, 0, ?_⟩⟩
  intro h
  have hval : (1 : ZMod 5) = 0 := congrArg (fun x ↦ x.1.val) h
  exact absurd hval (by decide)

/-- Sharpness #1b: over full `(ZMod 5)ˣ`, `ZModFiveTwisted` has zero invariants (`= ⊥`). -/
theorem etaleInvariants_zmodFiveTwisted_eq_bot :
    etaleInvariants (ZMod 5) (ZMod 5)ˣ ZModFiveTwisted = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have htwo : unitTwoModFive • x = x := hx unitTwoModFive
  have hval : (2 : ZMod 5) * x.val.val = x.val.val :=
    congrArg (fun y : ZModFiveTwisted ↦ y.val.val) htwo
  have hall : ∀ v : ZMod 5, (2 : ZMod 5) * v = v → v = 0 := by decide
  exact TateTwisted.ext (TrivialAction.ext (hall x.val.val hval))

/-- Sharpness #1c: no `(ZMod 5)ˣ`-equivariant `(ZMod 5)`-linear map from `ZModFiveUntwisted` to
`ZModFiveTwisted` is injective, proving restriction to `ker χ` is strictly required! -/
theorem not_injective_equivariant_zmodFive_twist
    (f : ZModFiveUntwisted →ₗ[ZMod 5] ZModFiveTwisted)
    (hf : ∀ (u : (ZMod 5)ˣ) (x : ZModFiveUntwisted), f (u • x) = u • f x) :
    ¬ Function.Injective f := by
  intro hinj
  have hinv : f ⟨1⟩ ∈ etaleInvariants (ZMod 5) (ZMod 5)ˣ ZModFiveTwisted := fun u ↦ by
    rw [← hf u ⟨1⟩]
    exact rfl
  rw [etaleInvariants_zmodFiveTwisted_eq_bot, Submodule.mem_bot] at hinv
  have h0 : (⟨1⟩ : ZModFiveUntwisted) = 0 := hinj (hinv.trans (map_zero f).symm)
  exact absurd (congrArg TrivialAction.val h0) (by decide)

/-- Concrete non-zero principal 1-coboundary on `DihedralGroup 3`. -/
def dihedralPrincipalCoboundary : EtaleCocycle ℤ (DihedralGroup 3) DihedralSignModule :=
  etaleCoboundary ℤ (DihedralGroup 3) DihedralSignModule ⟨⟨1⟩⟩

/-- Sharpness #2a: `dihedralPrincipalCoboundary` is non-zero in `EtaleCocycle`. -/
theorem dihedralPrincipalCoboundary_ne_zero : dihedralPrincipalCoboundary ≠ 0 := by
  intro hzero
  have hsr : (dihedralPrincipalCoboundary (DihedralGroup.sr 0)).val.val = 0 :=
    congrArg (fun x : DihedralSignModule ↦ x.val.val)
      (congrArg (fun z ↦ z (DihedralGroup.sr 0)) hzero)
  have hval : (dihedralPrincipalCoboundary (DihedralGroup.sr 0)).val.val = -2 := by
    change (-1 : ℤ) * 1 - 1 = -2
    omega
  rw [hval] at hsr
  omega

/-- Sharpness #2b: `dihedralPrincipalCoboundary` vanishes in `EtaleFirstCohomology`. -/
theorem cohomologyMk_dihedralPrincipalCoboundary :
    cohomologyMk ℤ (DihedralGroup 3) DihedralSignModule dihedralPrincipalCoboundary = 0 :=
  cohomologyMk_etaleCoboundary ℤ (DihedralGroup 3) DihedralSignModule ⟨⟨1⟩⟩

/-- Sharpness #2c (Sah vanishing on faithful `ZMod 9`): `EtaleFirstCohomology` of `(ZMod 9)ˣ`
acting naturally on `ZMod 9` is a `Subsingleton` (`8 - 1 = 7` is invertible mod `9`). -/
theorem subsingleton_cohomology_faithful_zmodNine :
    Subsingleton (EtaleFirstCohomology (ZMod 9) (ZMod 9)ˣ (ZMod 9)) := sah_subsingleton_of_isUnit
    (c := unitEightModNine)
    (fun g ↦ mul_comm unitEightModNine g)
    (u := (8 : ZMod 9))
    (fun _ ↦ rfl)
    ⟨⟨7, 4, by decide, by decide⟩, by decide⟩

/-- Sharpness #3a: at `p = 3` over `ℤ`, `layerNormMul` from level `0` to level `1` satisfies
`layerNormMul 1 ≠ 1`, so `layerNormMul` is not a ring homomorphism. -/
theorem layerNormMul_three_zero_one_one_ne_one :
    layerNormMul ℤ 3 (Nat.zero_le 1) 1 ≠ 1 := by
  intro heq
  have haug := congrArg (layerAugmentation ℤ 3 1) heq
  change layerAugmentation ℤ 3 1 (layerNormMul ℤ 3 (Nat.zero_le 1) (layerMk ℤ 3 0 1)) =
    layerAugmentation ℤ 3 1 (layerMk ℤ 3 1 1) at haug
  rw [layerNormMul_mk, mul_one, layerAugmentation_mk, layerAugmentation_mk,
    Iwasawa.eval_zero_nuPoly, Polynomial.eval_one] at haug
  norm_num at haug

/-- Sharpness #3b: `layerTransition ℤ 3 (0 ≤ 1)` has non-trivial kernel (`layerMk ℤ 3 1 X ≠ 0`
while `layerTransition` maps it to `0` at level `0`). -/
theorem layerTransition_three_zero_one_not_injective : layerMk ℤ 3 1 Polynomial.X ≠ 0 ∧
      layerTransition ℤ 3 (Nat.zero_le 1) (layerMk ℤ 3 1 Polynomial.X) = 0 := by
  constructor
  · intro hX
    have hmem : (Polynomial.X : ℤ[X]) ∈ Ideal.span {Iwasawa.omegaPoly 3 ℤ 1} :=
      Ideal.Quotient.eq_zero_iff_mem.mp hX
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hev := congrArg (Polynomial.eval (1 : ℤ)) hq
    rw [Polynomial.eval_X, Polynomial.eval_mul, Iwasawa.omegaPoly_three_one] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat] at hev
    omega
  · rw [layerTransition_mk, ← Iwasawa.omegaPoly_zero 3 ℤ, layerMk_omegaPoly]

end SharpnessAndCounterexamples

end NumberTheory.Iwasawa.KatoSyntomic.EtaleChernCocycle
