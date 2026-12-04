module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group

/-!
# Crossed Group 1-Cocycles, First Cohomology, and Semidirect Splittings

Algebraic theory of crossed `1`-cocycles (derivations), `1`-coboundaries, `G`-invariants
`H⁰(G, M)`, and first group cohomology `H¹(G, M)` over commutative rings `R`, together with
contravariant restriction, covariant equivariant coefficient change, inner-conjugation triviality
on `H¹(G, M)`, trivial-action homomorphism specialization, semidirect-product section bijections,
and unconditional cyclic-group cohomology calculations, following J.-P. Serre, *Trees* (1980),
Chapter II, §1.4, and K. A. Ribet, *Invent. Math.* **100** (1990), 431–476.

## Main declarations

- `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.CrossedCocycle`: crossed `1`-cocycles
  `z : G → M` satisfying `z (g * h) = z g + g • z h`, equipped with an `R`-module structure.
- `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.coboundaryMap`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.coboundarySubmodule`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.invariantSubmodule`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.FirstCohomology`: principal `1`-cocycles
  `m ↦ (g ↦ g • m - m)`, `G`-invariants `M^G`, and `H¹(G, M) = Z¹(G, M) / B¹(G, M)`.
- `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.resCocycle`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.resH1`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.mapCoeffCocycle`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.mapCoeffH1`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.conj_act_trivial_on_H1`: functorial
  restriction, equivariant pushforward, and inner-conjugation invariance on `H¹(G, M)`.
- `firstCohomologyEquivAddMonoidHomOfTrivial`:
  `R`-linear isomorphism `H¹(G, M) ≃ₗ[R] (Additive G →+ M)` for trivial `G`-actions.
- `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.CocycleSemidirect`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.crossedCocycleSplittingEquiv`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.splittingOfCocycle_add_coboundaryMap`:
  semidirect-product carrier `M ⋊ G`, exact section bijection, and `M`-conjugation law.
- `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.TrivialMod`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.firstCohomologyMulIntEquiv`,
  `NumberTheory.GaloisRepresentations.CrossedGroupCocycle.zmodIdCocycle`: unconditional cyclic
  cohomology producers on `Multiplicative ℤ` and `Multiplicative (ZMod n)`.

## Source correspondence

- Subsection `\label{subsec:rll-crossed-group-cocycle}` in companion exposition
  `CrossedGroupCocycle.tex`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.CrossedGroupCocycle

/-!
## 1. Crossed 1-Cocycles and Their `R`-Module Structure
-/

/-- A crossed `1`-cocycle (derivation) from a group `G` into an `R`-linear `G`-representation `M`,
consisting of a map `z : G → M` satisfying `z (g * h) = z g + g • z h` for all `g, h : G`. -/
structure CrossedCocycle (R G M : Type*) [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] where
  /-- Underlying function `G → M` of a crossed `1`-cocycle. -/
  toFun : G → M
  /-- Crossed homomorphism identity `z (g * h) = z g + g • z h`. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g + g • toFun h

section BasicAPI

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- Scoped `FunLike` coercion from `CrossedCocycle R G M` to functions `G → M`. -/
scoped instance instFunLikeCrossedCocycle : FunLike (CrossedCocycle R G M) G M where
  coe z := z.toFun
  coe_injective := fun z₁ z₂ h ↦ by
    cases z₁
    cases z₂
    congr

/-- Coercion of `CrossedCocycle.mk` evaluates directly to the underlying map. -/
theorem CrossedCocycle.coe_mk (f : G → M)
    (hf : ∀ g h : G, f (g * h) = f g + g • f h) (g : G) :
    (CrossedCocycle.mk (R := R) f hf : G → M) g = f g :=
  rfl

/-- Extensionality for crossed `1`-cocycles: two cocycles coincide iff they agree pointwise. -/
@[ext]
theorem CrossedCocycle.ext {z₁ z₂ : CrossedCocycle R G M}
    (h : ∀ g : G, z₁ g = z₂ g) : z₁ = z₂ :=
  DFunLike.ext z₁ z₂ h

/-- Crossed homomorphism identity `z (g * h) = z g + g • z h` for `z : CrossedCocycle R G M`. -/
theorem CrossedCocycle.map_mul (z : CrossedCocycle R G M) (g h : G) :
    z (g * h) = z g + g • z h :=
  z.map_mul' g h

/-- Every crossed `1`-cocycle vanishes at the group identity `1 : G`. -/
theorem CrossedCocycle.map_one (z : CrossedCocycle R G M) : z 1 = 0 := by
  have h := z.map_mul 1 1
  rw [one_mul, one_smul] at h
  exact left_eq_add.mp h

/-- Value of a crossed `1`-cocycle on an inverse element: `z g⁻¹ = -(g⁻¹ • z g)`. -/
theorem CrossedCocycle.map_inv (z : CrossedCocycle R G M) (g : G) :
    z g⁻¹ = -(g⁻¹ • z g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← z.map_mul g⁻¹ g, inv_mul_cancel]
  exact z.map_one

/-- Scaled inverse identity `g • z g⁻¹ = -z g` for a crossed `1`-cocycle `z`. -/
theorem CrossedCocycle.smul_map_inv (z : CrossedCocycle R G M) (g : G) :
    g • z g⁻¹ = -z g := by
  rw [z.map_inv, smul_neg, smul_inv_smul]

/-- Quotient-product formula `z (g * h⁻¹) = z g - (g * h⁻¹) • z h` for a crossed `1`-cocycle. -/
theorem CrossedCocycle.map_mul_inv (z : CrossedCocycle R G M) (g h : G) :
    z (g * h⁻¹) = z g - (g * h⁻¹) • z h := by
  rw [z.map_mul, z.map_inv, smul_neg, mul_smul, sub_eq_add_neg]

/-- Zero crossed `1`-cocycle sending every group element to `0`. -/
scoped instance instZeroCrossedCocycle : Zero (CrossedCocycle R G M) where
  zero :=
    { toFun := fun _ ↦ 0
      map_mul' := fun g _ ↦ by
        rw [smul_zero, add_zero] }

/-- Pointwise sum of two crossed `1`-cocycles. -/
scoped instance instAddCrossedCocycle : Add (CrossedCocycle R G M) where
  add z₁ z₂ :=
    { toFun := fun g ↦ z₁ g + z₂ g
      map_mul' := fun g h ↦ by
        rw [z₁.map_mul, z₂.map_mul, smul_add, add_add_add_comm] }

/-- Pointwise negation of a crossed `1`-cocycle. -/
scoped instance instNegCrossedCocycle : Neg (CrossedCocycle R G M) where
  neg z :=
    { toFun := fun g ↦ -z g
      map_mul' := fun g h ↦ by
        rw [z.map_mul, smul_neg, neg_add] }

/-- Pointwise difference of two crossed `1`-cocycles. -/
scoped instance instSubCrossedCocycle : Sub (CrossedCocycle R G M) where
  sub z₁ z₂ :=
    { toFun := fun g ↦ z₁ g - z₂ g
      map_mul' := fun g h ↦ by
        rw [z₁.map_mul, z₂.map_mul, smul_sub, sub_add_sub_comm] }

/-- Pointwise `ℕ`-scalar multiplication on crossed `1`-cocycles. -/
scoped instance instNSMulCrossedCocycle : SMul ℕ (CrossedCocycle R G M) where
  smul n z :=
    { toFun := fun g ↦ n • z g
      map_mul' := fun g h ↦ by
        rw [z.map_mul, nsmul_add, smul_comm n g (z h)] }

/-- Pointwise `ℤ`-scalar multiplication on crossed `1`-cocycles. -/
scoped instance instZSMulCrossedCocycle : SMul ℤ (CrossedCocycle R G M) where
  smul n z :=
    { toFun := fun g ↦ n • z g
      map_mul' := fun g h ↦ by
        rw [z.map_mul, zsmul_add, smul_comm n g (z h)] }

/-- Pointwise `R`-scalar multiplication on crossed `1`-cocycles, using `SMulCommClass G R M`. -/
scoped instance instSMulCrossedCocycle : SMul R (CrossedCocycle R G M) where
  smul r z :=
    { toFun := fun g ↦ r • z g
      map_mul' := fun g h ↦ by
        rw [z.map_mul, smul_add, smul_comm g r (z h)] }

/-- Pointwise evaluation of the zero cocycle is `0`. -/
theorem CrossedCocycle.zero_apply (g : G) : (0 : CrossedCocycle R G M) g = 0 :=
  rfl

/-- Pointwise evaluation of `z₁ + z₂` is `z₁ g + z₂ g`. -/
theorem CrossedCocycle.add_apply (z₁ z₂ : CrossedCocycle R G M) (g : G) :
    (z₁ + z₂) g = z₁ g + z₂ g :=
  rfl

/-- Pointwise evaluation of `-z` is `-z g`. -/
theorem CrossedCocycle.neg_apply (z : CrossedCocycle R G M) (g : G) :
    (-z) g = -z g :=
  rfl

/-- Pointwise evaluation of `z₁ - z₂` is `z₁ g - z₂ g`. -/
theorem CrossedCocycle.sub_apply (z₁ z₂ : CrossedCocycle R G M) (g : G) :
    (z₁ - z₂) g = z₁ g - z₂ g :=
  rfl

/-- Pointwise evaluation of `r • z` is `r • z g`. -/
theorem CrossedCocycle.smul_apply (r : R) (z : CrossedCocycle R G M) (g : G) :
    (r • z) g = r • z g :=
  rfl

/-- Scoped additive commutative group structure on `CrossedCocycle R G M`. -/
scoped instance instAddCommGroupCrossedCocycle : AddCommGroup (CrossedCocycle R G M) :=
  Function.Injective.addCommGroup
    (fun z : CrossedCocycle R G M ↦ (z : G → M))
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Scoped `R`-module structure on `CrossedCocycle R G M`. -/
scoped instance instModuleCrossedCocycle : Module R (CrossedCocycle R G M) :=
  Function.Injective.module R
    { toFun := fun z : CrossedCocycle R G M ↦ (z : G → M)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective (fun _ _ ↦ rfl)

variable (R G M) in
/-- Evaluation at `g : G` as an `R`-linear map `CrossedCocycle R G M →ₗ[R] M`. -/
def evalCocycleLinear (g : G) : CrossedCocycle R G M →ₗ[R] M where
  toFun z := z g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation linear map `evalCocycleLinear` applies `z` to `g`. -/
@[simp]
theorem evalCocycleLinear_apply (g : G) (z : CrossedCocycle R G M) :
    evalCocycleLinear R G M g z = z g :=
  rfl

end BasicAPI

/-!
## 2. Coboundaries, Invariants, and First Cohomology `H¹(G, M)`
-/

section FirstCohomology

variable (R G M : Type*) [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- Principal crossed `1`-cocycle (coboundary) `g ↦ g • m - m` associated to `m : M`. -/
def coboundaryCocycle (m : M) : CrossedCocycle R G M where
  toFun g := g • m - m
  map_mul' g h := by
    rw [mul_smul, smul_sub]
    abel

/-- Evaluating `coboundaryCocycle R G M m` at `g` gives `g • m - m`. -/
@[simp]
theorem coboundaryCocycle_apply (m : M) (g : G) :
    coboundaryCocycle R G M m g = g • m - m :=
  rfl

/-- The `R`-linear coboundary map `M →ₗ[R] CrossedCocycle R G M` sending `m` to `g ↦ g • m - m`. -/
def coboundaryMap : M →ₗ[R] CrossedCocycle R G M where
  toFun := coboundaryCocycle R G M
  map_add' m₁ m₂ := by
    ext g
    change g • (m₁ + m₂) - (m₁ + m₂) = (g • m₁ - m₁) + (g • m₂ - m₂)
    rw [smul_add]
    abel
  map_smul' r m := by
    ext g
    change g • (r • m) - r • m = r • (g • m - m)
    rw [smul_comm g r m, smul_sub]

/-- Evaluating `coboundaryMap R G M m` at `g` yields `g • m - m`. -/
@[simp]
theorem coboundaryMap_apply (m : M) (g : G) :
    coboundaryMap R G M m g = g • m - m :=
  rfl

/-- The `R`-submodule `B¹(G, M)` of `1`-coboundaries inside `CrossedCocycle R G M`. -/
def coboundarySubmodule : Submodule R (CrossedCocycle R G M) :=
  LinearMap.range (coboundaryMap R G M)

variable {R G M} in
/-- Membership in `coboundarySubmodule R G M` means being of the form `coboundaryMap R G M m`. -/
theorem mem_coboundarySubmodule_iff (z : CrossedCocycle R G M) :
    z ∈ coboundarySubmodule R G M ↔ ∃ m : M, coboundaryMap R G M m = z :=
  Iff.rfl

/-- Zeroth cohomology `H⁰(G, M) = M^G` realized as the `G`-invariant `R`-submodule of `M`. -/
def invariantSubmodule : Submodule R M where
  carrier := {m : M | ∀ g : G, g • m = m}
  add_mem' {m₁ m₂} hm₁ hm₂ g := by
    rw [smul_add, hm₁ g, hm₂ g]
  zero_mem' g := smul_zero g
  smul_mem' r {m} hm g := by
    rw [smul_comm g r m, hm g]

variable {R G M} in
/-- An element `m : M` lies in `invariantSubmodule R G M` iff `g • m = m` for all `g : G`. -/
theorem mem_invariantSubmodule_iff (m : M) :
    m ∈ invariantSubmodule R G M ↔ ∀ g : G, g • m = m :=
  Iff.rfl

/-- Exactness at `M`: the kernel of `coboundaryMap R G M` equals `invariantSubmodule R G M`. -/
theorem ker_coboundaryMap_eq_invariantSubmodule :
    LinearMap.ker (coboundaryMap R G M) = invariantSubmodule R G M := by
  ext m
  rw [LinearMap.mem_ker, mem_invariantSubmodule_iff]
  constructor
  · intro hm g
    have hg : (coboundaryMap R G M m) g = 0 := by
      rw [hm]
      rfl
    rw [coboundaryMap_apply, sub_eq_zero] at hg
    exact hg
  · intro hm
    ext g
    rw [coboundaryMap_apply, hm g, sub_self, CrossedCocycle.zero_apply]

/-- First group cohomology `H¹(G, M)` as an `R`-module, defined as the quotient of crossed
`1`-cocycles `CrossedCocycle R G M` by principal `1`-coboundaries `coboundarySubmodule R G M`. -/
def FirstCohomology : Type _ :=
  CrossedCocycle R G M ⧸ coboundarySubmodule R G M

/-- Scoped additive commutative group structure on `FirstCohomology R G M`. -/
scoped instance instAddCommGroupFirstCohomology : AddCommGroup (FirstCohomology R G M) := by
  delta FirstCohomology
  infer_instance

/-- Scoped `R`-module structure on `FirstCohomology R G M`. -/
scoped instance instModuleFirstCohomology : Module R (FirstCohomology R G M) := by
  delta FirstCohomology
  infer_instance

variable {R G M} in
/-- Canonical `R`-linear projection `CrossedCocycle R G M →ₗ[R] FirstCohomology R G M`. -/
def mkH1 : CrossedCocycle R G M →ₗ[R] FirstCohomology R G M :=
  Submodule.mkQ (coboundarySubmodule R G M)

/-- The cohomology class projection `mkH1` is surjective. -/
theorem mkH1_surjective :
    Function.Surjective (mkH1 (R := R) (G := G) (M := M)) :=
  Submodule.mkQ_surjective (coboundarySubmodule R G M)

/-- The kernel of `mkH1` is precisely `coboundarySubmodule R G M`. -/
theorem ker_mkH1 :
    LinearMap.ker (mkH1 (R := R) (G := G) (M := M)) = coboundarySubmodule R G M :=
  Submodule.ker_mkQ (coboundarySubmodule R G M)

variable {R G M} in
/-- Every coboundary `coboundaryMap R G M m` maps to `0` in `FirstCohomology R G M`. -/
@[simp]
theorem mkH1_coboundaryMap (m : M) : mkH1 (coboundaryMap R G M m) = 0 := by
  rw [← LinearMap.mem_ker, ker_mkH1, mem_coboundarySubmodule_iff]
  exact ⟨m, rfl⟩

variable {R G M} in
/-- A crossed `1`-cocycle represents `0` in `FirstCohomology R G M` iff it is a coboundary. -/
theorem mkH1_eq_zero_iff (z : CrossedCocycle R G M) :
    mkH1 z = 0 ↔ ∃ m : M, coboundaryMap R G M m = z := by
  rw [← LinearMap.mem_ker, ker_mkH1, mem_coboundarySubmodule_iff]

variable {R G M} in
/-- Two crossed `1`-cocycles define the same cohomology class iff their difference is a
coboundary. -/
theorem mkH1_eq_iff (z₁ z₂ : CrossedCocycle R G M) :
    mkH1 z₁ = mkH1 z₂ ↔ ∃ m : M, coboundaryMap R G M m = z₁ - z₂ := by
  rw [← sub_eq_zero, ← map_sub, mkH1_eq_zero_iff]

variable {R G M} in
/-- Quotient induction principle for `FirstCohomology R G M`. -/
theorem FirstCohomology.induction_on
    {p : FirstCohomology R G M → Prop} (c : FirstCohomology R G M)
    (h : ∀ z : CrossedCocycle R G M, p (mkH1 z)) : p c :=
  Submodule.Quotient.induction_on (coboundarySubmodule R G M) c h

end FirstCohomology

/-!
## 3. Functoriality, Inner-Conjugation Invariance, and Trivial-Action Specialization
-/

section Functoriality

variable {R G H K M N : Type*} [CommRing R] [Group G] [Group H] [Group K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [DistribMulAction G M] [SMulCommClass G R M]
  [DistribMulAction H M] [SMulCommClass H R M]
  [DistribMulAction K M] [SMulCommClass K R M]
  [DistribMulAction G N] [SMulCommClass G R N]

variable (R) in
/-- Contravariant restriction of crossed `1`-cocycles along a compatible `φ : H →* G`. -/
def resCocycle (φ : H →* G) (hφ : ∀ (h : H) (m : M), φ h • m = h • m) :
    CrossedCocycle R G M →ₗ[R] CrossedCocycle R H M where
  toFun z := ⟨fun h ↦ z (φ h), fun h₁ h₂ ↦ by rw [map_mul, z.map_mul, hφ h₁ (z (φ h₂))]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `resCocycle R φ hφ z` at `h : H` equals `z (φ h)`. -/
@[simp]
theorem resCocycle_apply (φ : H →* G) (hφ : ∀ (h : H) (m : M), φ h • m = h • m)
    (z : CrossedCocycle R G M) (h : H) :
    resCocycle R φ hφ z h = z (φ h) :=
  rfl

/-- Restriction along `φ : H →* G` intertwines `coboundaryMap` on `G` and `H`. -/
theorem resCocycle_coboundaryMap (φ : H →* G) (hφ : ∀ (h : H) (m : M), φ h • m = h • m)
    (m : M) :
    resCocycle R φ hφ (coboundaryMap R G M m) = coboundaryMap R H M m := by
  ext h
  rw [resCocycle_apply, coboundaryMap_apply, coboundaryMap_apply, hφ h m]

variable (R) in
/-- Contravariant restriction map `FirstCohomology R G M →ₗ[R] FirstCohomology R H M`. -/
def resH1 (φ : H →* G) (hφ : ∀ (h : H) (m : M), φ h • m = h • m) :
    FirstCohomology R G M →ₗ[R] FirstCohomology R H M :=
  Submodule.mapQ (coboundarySubmodule R G M) (coboundarySubmodule R H M) (resCocycle R φ hφ)
    (by
      rintro z ⟨m, rfl⟩
      exact ⟨m, (resCocycle_coboundaryMap φ hφ m).symm⟩)

/-- Action of `resH1` on a cohomology class `mkH1 z`. -/
@[simp]
theorem resH1_mkH1 (φ : H →* G) (hφ : ∀ (h : H) (m : M), φ h • m = h • m)
    (z : CrossedCocycle R G M) :
    resH1 R φ hφ (mkH1 z) = mkH1 (resCocycle R φ hφ z) :=
  rfl

/-- Functorial identity law for `resCocycle`. -/
theorem resCocycle_id :
    resCocycle R (MonoidHom.id G) (fun (_ : G) (_ : M) ↦ rfl) = LinearMap.id := by
  ext z g
  rfl

/-- Functorial identity law for `resH1`. -/
theorem resH1_id :
    resH1 R (MonoidHom.id G) (fun (_ : G) (_ : M) ↦ rfl) = LinearMap.id := by
  ext c
  rcases mkH1_surjective R G M c with ⟨z, rfl⟩
  rw [resH1_mkH1, resCocycle_id]
  rfl

/-- Contravariant composition law for `resCocycle` along `K →* H →* G`. -/
theorem resCocycle_comp (φ : H →* G) (ψ : K →* H)
    (hφ : ∀ (h : H) (m : M), φ h • m = h • m) (hψ : ∀ (k : K) (m : M), ψ k • m = k • m)
    (hφψ : ∀ (k : K) (m : M), (φ.comp ψ) k • m = k • m) :
    resCocycle R (φ.comp ψ) hφψ = (resCocycle R ψ hψ).comp (resCocycle R φ hφ) := by
  ext z k
  rfl

/-- Contravariant composition law for `resH1` along `K →* H →* G`. -/
theorem resH1_comp (φ : H →* G) (ψ : K →* H)
    (hφ : ∀ (h : H) (m : M), φ h • m = h • m) (hψ : ∀ (k : K) (m : M), ψ k • m = k • m)
    (hφψ : ∀ (k : K) (m : M), (φ.comp ψ) k • m = k • m) :
    resH1 R (φ.comp ψ) hφψ = (resH1 R ψ hψ).comp (resH1 R φ hφ) := by
  ext c
  rcases mkH1_surjective R G M c with ⟨z, rfl⟩
  rw [resH1_mkH1, LinearMap.comp_apply, resH1_mkH1, resH1_mkH1,
    resCocycle_comp φ ψ hφ hψ hφψ]
  rfl

variable (G) in
/-- Covariant pushforward of crossed `1`-cocycles along a `G`-equivariant `R`-linear map
`f : M →ₗ[R] N`. -/
def mapCoeffCocycle (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    CrossedCocycle R G M →ₗ[R] CrossedCocycle R G N where
  toFun z :=
    { toFun := fun g ↦ f (z g)
      map_mul' := fun g h ↦ by
        rw [z.map_mul, map_add, hf g (z h)] }
  map_add' z₁ z₂ := by
    ext g
    exact map_add f (z₁ g) (z₂ g)
  map_smul' r z := by
    ext g
    exact map_smul f r (z g)

/-- Pointwise evaluation of `mapCoeffCocycle G f hf z` at `g` is `f (z g)`. -/
@[simp]
theorem mapCoeffCocycle_apply (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)
    (z : CrossedCocycle R G M) (g : G) :
    mapCoeffCocycle G f hf z g = f (z g) :=
  rfl

variable (G) in
/-- Covariant pushforward on `FirstCohomology` induced by a `G`-equivariant `R`-linear map. -/
def mapCoeffH1 (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    FirstCohomology R G M →ₗ[R] FirstCohomology R G N :=
  Submodule.mapQ (coboundarySubmodule R G M) (coboundarySubmodule R G N)
    (mapCoeffCocycle G f hf)
    (by
      rintro z ⟨m, rfl⟩
      refine ⟨f m, ?_⟩
      ext g
      rw [coboundaryMap_apply, mapCoeffCocycle_apply, coboundaryMap_apply, map_sub, hf g m])

/-- Action of `mapCoeffH1` on `mkH1 z`. -/
@[simp]
theorem mapCoeffH1_mkH1 (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)
    (z : CrossedCocycle R G M) :
    mapCoeffH1 G f hf (mkH1 z) = mkH1 (mapCoeffCocycle G f hf z) :=
  rfl

variable (R G M) in
/-- Inner-conjugation endomorphism on crossed `1`-cocycles sending `z` to
`g ↦ γ • z (γ⁻¹ * g * γ)`. -/
def conjCocycle (γ : G) : CrossedCocycle R G M →ₗ[R] CrossedCocycle R G M where
  toFun z :=
    { toFun := fun g ↦ γ • z (γ⁻¹ * g * γ)
      map_mul' := fun g h ↦ by
        have hmul : γ⁻¹ * (g * h) * γ = (γ⁻¹ * g * γ) * (γ⁻¹ * h * γ) := by group
        have hcancel : γ * (γ⁻¹ * g * γ) = g * γ := by group
        rw [hmul, z.map_mul, smul_add, ← mul_smul, hcancel, mul_smul] }
  map_add' z₁ z₂ := by
    ext g
    exact smul_add γ (z₁ (γ⁻¹ * g * γ)) (z₂ (γ⁻¹ * g * γ))
  map_smul' r z := by
    ext g
    exact smul_comm γ r (z (γ⁻¹ * g * γ))

/-- Pointwise formula `(conjCocycle R G M γ z) g = γ • z (γ⁻¹ * g * γ)`. -/
@[simp]
theorem conjCocycle_apply (γ : G) (z : CrossedCocycle R G M) (g : G) :
    conjCocycle R G M γ z g = γ • z (γ⁻¹ * g * γ) :=
  rfl

/-- Fundamental inner-conjugation coboundary identity:
`conjCocycle R G M γ z - z = coboundaryMap R G M (z γ)`. -/
theorem conjCocycle_sub_self (γ : G) (z : CrossedCocycle R G M) :
    conjCocycle R G M γ z - z = coboundaryMap R G M (z γ) := by
  ext g
  have hrel : γ * (γ⁻¹ * g * γ) = g * γ := by group
  have hcoc : z (γ * (γ⁻¹ * g * γ)) = z (g * γ) := congrArg z hrel
  rw [z.map_mul γ (γ⁻¹ * g * γ), z.map_mul g γ] at hcoc
  rw [CrossedCocycle.sub_apply, conjCocycle_apply, coboundaryMap_apply]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (γ • _), hcoc, add_comm])

variable (R G M) in
/-- Inner-conjugation endomorphism induced on `FirstCohomology R G M` by `γ : G`. -/
def conjH1 (γ : G) : FirstCohomology R G M →ₗ[R] FirstCohomology R G M :=
  Submodule.mapQ (coboundarySubmodule R G M) (coboundarySubmodule R G M) (conjCocycle R G M γ)
    (by
      rintro z ⟨m, rfl⟩
      refine ⟨γ • m, ?_⟩
      ext g
      have hcancel : γ * (γ⁻¹ * g * γ) = g * γ := by group
      rw [coboundaryMap_apply, conjCocycle_apply, coboundaryMap_apply, smul_sub,
        ← mul_smul γ (γ⁻¹ * g * γ) m, hcancel, mul_smul])

/-- Action of `conjH1` on `mkH1 z`. -/
@[simp]
theorem conjH1_mkH1 (γ : G) (z : CrossedCocycle R G M) :
    conjH1 R G M γ (mkH1 z) = mkH1 (conjCocycle R G M γ z) :=
  rfl

/-- Inner conjugation acts trivially on `FirstCohomology R G M`. -/
theorem conj_act_trivial_on_H1 (γ : G) : conjH1 R G M γ = LinearMap.id := by
  ext c
  rcases mkH1_surjective R G M c with ⟨z, rfl⟩
  rw [conjH1_mkH1, LinearMap.id_apply, mkH1_eq_iff]
  exact ⟨z γ, (conjCocycle_sub_self γ z).symm⟩

/-!
### Trivial-Action Specialization: `H¹(G, M) ≃ₗ[R] (Additive G →+ M)`
-/

/-- When `G` acts trivially on `M`, `coboundaryMap R G M` vanishes identically. -/
theorem coboundaryMap_eq_zero_of_trivial (h_triv : ∀ (g : G) (m : M), g • m = m) :
    coboundaryMap R G M = 0 := by
  ext m g
  rw [coboundaryMap_apply, h_triv g m, sub_self]
  rfl

/-- When `G` acts trivially on `M`, `coboundarySubmodule R G M` is `⊥`. -/
theorem coboundarySubmodule_eq_bot_of_trivial (h_triv : ∀ (g : G) (m : M), g • m = m) :
    coboundarySubmodule R G M = ⊥ := by
  unfold coboundarySubmodule
  rw [coboundaryMap_eq_zero_of_trivial h_triv, LinearMap.range_zero]

/-- When `G` acts trivially on `M`, every element of `M` is `G`-invariant (`M^G = ⊤`). -/
theorem invariantSubmodule_eq_top_of_trivial (h_triv : ∀ (g : G) (m : M), g • m = m) :
    invariantSubmodule R G M = ⊤ := by
  ext m
  rw [mem_invariantSubmodule_iff]
  exact ⟨fun _ ↦ trivial, fun _ g ↦ h_triv g m⟩

/-- For trivial `G`-action on `M`, `CrossedCocycle R G M ≃ₗ[R] (Additive G →+ M)`. -/
def crossedCocycleEquivAddMonoidHomOfTrivial (h_triv : ∀ (g : G) (m : M), g • m = m) :
    CrossedCocycle R G M ≃ₗ[R] (Additive G →+ M) where
  toFun z :=
    { toFun := fun x ↦ z (Additive.toMul x)
      map_zero' := z.map_one
      map_add' := fun x y ↦ by
        change z (Additive.toMul x * Additive.toMul y) = _
        rw [z.map_mul, h_triv] }
  invFun f :=
    { toFun := fun g ↦ f (Additive.ofMul g)
      map_mul' := fun g₁ g₂ ↦ by
        rw [h_triv]
        exact f.map_add (Additive.ofMul g₁) (Additive.ofMul g₂) }
  left_inv _ := by
    ext g
    rfl
  right_inv _ := by
    ext x
    rfl
  map_add' _ _ := by
    ext x
    rfl
  map_smul' _ _ := by
    ext x
    rfl

/-- For trivial `G`-action on `M`, `FirstCohomology R G M ≃ₗ[R] CrossedCocycle R G M`. -/
noncomputable def firstCohomologyEquivCocycleOfTrivial
    (h_triv : ∀ (g : G) (m : M), g • m = m) :
    FirstCohomology R G M ≃ₗ[R] CrossedCocycle R G M :=
  Submodule.quotEquivOfEqBot (coboundarySubmodule R G M)
    (coboundarySubmodule_eq_bot_of_trivial h_triv)

/-- For trivial `G`-action on `M`, `FirstCohomology R G M ≃ₗ[R] (Additive G →+ M)`. -/
noncomputable def firstCohomologyEquivAddMonoidHomOfTrivial
    (h_triv : ∀ (g : G) (m : M), g • m = m) :
    FirstCohomology R G M ≃ₗ[R] (Additive G →+ M) :=
  (firstCohomologyEquivCocycleOfTrivial h_triv).trans
    (crossedCocycleEquivAddMonoidHomOfTrivial h_triv)

/-- Evaluating `firstCohomologyEquivAddMonoidHomOfTrivial` on `mkH1 z` at `Additive.ofMul g`. -/
theorem firstCohomologyEquivAddMonoidHomOfTrivial_mkH1_apply
    (h_triv : ∀ (g : G) (m : M), g • m = m) (z : CrossedCocycle R G M) (g : G) :
    firstCohomologyEquivAddMonoidHomOfTrivial h_triv (mkH1 z) (Additive.ofMul g) = z g := by
  change (firstCohomologyEquivCocycleOfTrivial h_triv (mkH1 z)) g = z g
  have hsymm : (firstCohomologyEquivCocycleOfTrivial h_triv).symm z = mkH1 z := rfl
  rw [← hsymm, LinearEquiv.apply_symm_apply]

/-- For trivial `G`-action on `M`, restriction along `MulAut.conj γ` is the identity on `H¹`. -/
theorem resH1_mulAutConj_of_trivial (h_triv : ∀ (g : G) (m : M), g • m = m) (γ : G) :
    resH1 R (MulAut.conj γ).toMonoidHom
      (fun g m ↦ (h_triv _ m).trans (h_triv g m).symm) = LinearMap.id := by
  ext c
  rcases mkH1_surjective R G M c with ⟨z, rfl⟩
  rw [resH1_mkH1, LinearMap.id_apply]
  apply congrArg mkH1
  ext g
  change z (γ * g * γ⁻¹) = z g
  rw [z.map_mul, z.map_mul, h_triv, h_triv, z.map_inv, h_triv]
  abel

end Functoriality

/-!
## 4. Semidirect-Product Carrier `M ⋊ G` and Exact Splitting Bijection
-/

section SemidirectSplitting

/-- Semidirect-product group carrier `M ⋊ G` for a `G`-module `M`, with multiplication
`(m₁, g₁) * (m₂, g₂) = (m₁ + g₁ • m₂, g₁ * g₂)`. -/
@[ext]
structure CocycleSemidirect (G M : Type*) where
  /-- Normal additive subgroup component in `M`. -/
  fst : M
  /-- Quotient group component in `G`. -/
  snd : G

section SemidirectGroup

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Identity element `(0, 1)` of `CocycleSemidirect G M`. -/
scoped instance instOneCocycleSemidirect : One (CocycleSemidirect G M) where
  one := ⟨0, 1⟩

/-- Semidirect multiplication `(m₁, g₁) * (m₂, g₂) = (m₁ + g₁ • m₂, g₁ * g₂)`. -/
scoped instance instMulCocycleSemidirect : Mul (CocycleSemidirect G M) where
  mul x y := ⟨x.fst + x.snd • y.fst, x.snd * y.snd⟩

/-- Semidirect group inverse `(m, g)⁻¹ = (-(g⁻¹ • m), g⁻¹)`. -/
scoped instance instInvCocycleSemidirect : Inv (CocycleSemidirect G M) where
  inv x := ⟨-(x.snd⁻¹ • x.fst), x.snd⁻¹⟩

/-- Scoped `Group` structure on `CocycleSemidirect G M`. -/
scoped instance instGroupCocycleSemidirect : Group (CocycleSemidirect G M) where
  mul_assoc a b c := by
    ext
    · change (a.fst + a.snd • b.fst) + (a.snd * b.snd) • c.fst =
        a.fst + a.snd • (b.fst + b.snd • c.fst)
      rw [smul_add, mul_smul, add_assoc]
    · exact mul_assoc a.snd b.snd c.snd
  one_mul a := by
    ext
    · change 0 + (1 : G) • a.fst = a.fst
      rw [one_smul, zero_add]
    · exact one_mul a.snd
  mul_one a := by
    ext
    · change a.fst + a.snd • (0 : M) = a.fst
      rw [smul_zero, add_zero]
    · exact mul_one a.snd
  inv_mul_cancel a := by
    ext
    · exact neg_add_cancel (a.snd⁻¹ • a.fst)
    · exact inv_mul_cancel a.snd

variable (G M) in
/-- Normal-subgroup inclusion `Multiplicative M →* CocycleSemidirect G M` (`m ↦ (m, 1)`). -/
def semidirectInl : Multiplicative M →* CocycleSemidirect G M where
  toFun m := ⟨Multiplicative.toAdd m, 1⟩
  map_one' := rfl
  map_mul' m₁ m₂ := by
    ext
    · change Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂ =
        Multiplicative.toAdd m₁ + (1 : G) • Multiplicative.toAdd m₂
      rw [one_smul]
    · exact (one_mul (1 : G)).symm

variable (G M) in
/-- Canonical group projection `CocycleSemidirect G M →* G` onto the second factor. -/
def semidirectProj : CocycleSemidirect G M →* G where
  toFun x := x.snd
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluating `semidirectProj G M` returns `x.snd`. -/
@[simp]
theorem semidirectProj_apply (x : CocycleSemidirect G M) :
    semidirectProj G M x = x.snd :=
  rfl

variable (G M) in
/-- Trivial zero-cocycle group section `G →* CocycleSemidirect G M` sending `g` to `(0, g)`. -/
def semidirectInr : G →* CocycleSemidirect G M where
  toFun g := ⟨0, g⟩
  map_one' := rfl
  map_mul' g _ := by
    ext
    · change (0 : M) = 0 + g • 0
      rw [smul_zero, add_zero]
    · rfl

/-- The zero-cocycle section `semidirectInr G M` splits `semidirectProj G M`. -/
theorem semidirectProj_comp_semidirectInr :
    (semidirectProj G M).comp (semidirectInr G M) = MonoidHom.id G := by
  ext g
  rfl

end SemidirectGroup

section SplittingBijection

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- Group homomorphism `G →* CocycleSemidirect G M` sending `g` to `(z g, g)` attached to `z`. -/
def splittingOfCocycle (z : CrossedCocycle R G M) : G →* CocycleSemidirect G M where
  toFun g := ⟨z g, g⟩
  map_one' := by
    ext
    · exact z.map_one
    · rfl
  map_mul' g h := by
    ext
    · exact z.map_mul g h
    · rfl

/-- First component of `splittingOfCocycle z g` is `z g`. -/
@[simp]
theorem splittingOfCocycle_fst (z : CrossedCocycle R G M) (g : G) :
    (splittingOfCocycle z g).fst = z g :=
  rfl

/-- Second component of `splittingOfCocycle z g` is `g`. -/
@[simp]
theorem splittingOfCocycle_snd (z : CrossedCocycle R G M) (g : G) :
    (splittingOfCocycle z g).snd = g :=
  rfl

/-- Every `splittingOfCocycle z` splits `semidirectProj G M`. -/
theorem semidirectProj_comp_splittingOfCocycle (z : CrossedCocycle R G M) :
    (semidirectProj G M).comp (splittingOfCocycle z) = MonoidHom.id G := by
  ext g
  rfl

/-- Adding a coboundary `coboundaryMap R G M m` corresponds to conjugating the semidirect section
`splittingOfCocycle z` by `(-m, 1)` inside `CocycleSemidirect G M`. -/
theorem splittingOfCocycle_add_coboundaryMap (z : CrossedCocycle R G M) (m : M) (g : G) :
    splittingOfCocycle (z + coboundaryMap R G M m) g =
      (⟨-m, 1⟩ : CocycleSemidirect G M) * splittingOfCocycle z g * ⟨m, 1⟩ := by
  ext
  · change z g + (g • m - m) = (-m + (1 : G) • z g) + (1 * g) • m
    rw [one_smul, one_mul]
    abel
  · change g = 1 * g * 1
    group

variable (R) in
/-- Crossed `1`-cocycle extracted from any group section `s : G →* CocycleSemidirect G M`. -/
def cocycleOfSplitting (s : G →* CocycleSemidirect G M)
    (hs : (semidirectProj G M).comp s = MonoidHom.id G) : CrossedCocycle R G M where
  toFun g := (s g).fst
  map_mul' g h := by
    have hmul := congrArg CocycleSemidirect.fst (s.map_mul g h)
    have hsnd : (s g).snd = g := DFunLike.congr_fun hs g
    change (s (g * h)).fst = (s g).fst + g • (s h).fst
    rw [hmul]
    change (s g).fst + (s g).snd • (s h).fst = (s g).fst + g • (s h).fst
    rw [hsnd]

/-- Pointwise evaluation of `cocycleOfSplitting R s hs` at `g` is `(s g).fst`. -/
@[simp]
theorem cocycleOfSplitting_apply (s : G →* CocycleSemidirect G M)
    (hs : (semidirectProj G M).comp s = MonoidHom.id G) (g : G) :
    cocycleOfSplitting R s hs g = (s g).fst :=
  rfl

variable (R G M) in
/-- Exact bijection between `CrossedCocycle R G M` and sections of `semidirectProj G M`. -/
def crossedCocycleSplittingEquiv :
    CrossedCocycle R G M ≃
      {s : G →* CocycleSemidirect G M // (semidirectProj G M).comp s = MonoidHom.id G} where
  toFun z := ⟨splittingOfCocycle z, semidirectProj_comp_splittingOfCocycle z⟩
  invFun s := cocycleOfSplitting R s.1 s.2
  left_inv _ := by
    ext g
    rfl
  right_inv s := by
    rcases s with ⟨s, hs⟩
    apply Subtype.ext
    ext g
    · rfl
    · exact (DFunLike.congr_fun hs g).symm

end SplittingBijection

end SemidirectSplitting

/-!
## 5. Subsingleton Vanishing and Concrete Cyclic Group Cohomology Producers
-/

section CyclicProducers

/-- Every crossed `1`-cocycle on a subsingleton group `G` vanishes identically. -/
scoped instance instSubsingletonCrossedCocycleOfSubsingleton {R G M : Type*} [CommRing R]
    [Group G] [Subsingleton G] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] :
    Subsingleton (CrossedCocycle R G M) where
  allEq z₁ z₂ := by
    ext g
    have hg : g = 1 := Subsingleton.elim g 1
    rw [hg, z₁.map_one, z₂.map_one]

/-- First group cohomology `FirstCohomology R G M` of a subsingleton group `G` vanishes. -/
scoped instance instSubsingletonFirstCohomologyOfSubsingleton {R G M : Type*} [CommRing R]
    [Group G] [Subsingleton G] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] :
    Subsingleton (FirstCohomology R G M) where
  allEq c₁ c₂ := by
    rcases mkH1_surjective R G M c₁ with ⟨z₁, rfl⟩
    rcases mkH1_surjective R G M c₂ with ⟨z₂, rfl⟩
    exact congrArg mkH1 (Subsingleton.elim z₁ z₂)

/-- One-field wrapper equipping any `R`-module `M` with the trivial `G`-action `g • m = m`. -/
@[ext]
structure TrivialMod (M : Type*) where
  /-- Underlying element of `M`. -/
  val : M

section TrivialModInstances

variable {R G M : Type*} [CommRing R] [Monoid G] [AddCommGroup M] [Module R M]

/-- Zero element of `TrivialMod M`. -/
scoped instance instZeroTrivialMod : Zero (TrivialMod M) := ⟨⟨0⟩⟩

/-- Addition on `TrivialMod M`. -/
scoped instance instAddTrivialMod : Add (TrivialMod M) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

/-- Negation on `TrivialMod M`. -/
scoped instance instNegTrivialMod : Neg (TrivialMod M) := ⟨fun a ↦ ⟨-a.val⟩⟩

/-- Subtraction on `TrivialMod M`. -/
scoped instance instSubTrivialMod : Sub (TrivialMod M) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

/-- `ℕ`-scalar multiplication on `TrivialMod M`. -/
scoped instance instNSMulTrivialMod : SMul ℕ (TrivialMod M) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

/-- `ℤ`-scalar multiplication on `TrivialMod M`. -/
scoped instance instZSMulTrivialMod : SMul ℤ (TrivialMod M) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

/-- Scoped additive commutative group structure on `TrivialMod M`. -/
scoped instance instAddCommGroupTrivialMod : AddCommGroup (TrivialMod M) :=
  Function.Injective.addCommGroup TrivialMod.val
    (fun _ _ h ↦ TrivialMod.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-scalar multiplication on `TrivialMod M`. -/
scoped instance instRSMulTrivialMod : SMul R (TrivialMod M) := ⟨fun r a ↦ ⟨r • a.val⟩⟩

/-- Scoped `R`-module structure on `TrivialMod M`. -/
scoped instance instModuleTrivialMod : Module R (TrivialMod M) :=
  Function.Injective.module R ⟨⟨TrivialMod.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ TrivialMod.ext h) (fun _ _ ↦ rfl)

/-- Scoped trivial `DistribMulAction G (TrivialMod M)` for every monoid `G`. -/
scoped instance instDistribMulActionTrivialMod : DistribMulAction G (TrivialMod M) where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Scoped `SMulCommClass G R (TrivialMod M)` for the trivial `G`-action. -/
scoped instance instSMulCommClassTrivialMod : SMulCommClass G R (TrivialMod M) where
  smul_comm _ _ _ := rfl

end TrivialModInstances

/-- Canonical `R`-linear identification `TrivialMod M ≃ₗ[R] M`. -/
def trivialModLinearEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    TrivialMod M ≃ₗ[R] M where
  toFun m := m.val
  invFun m := ⟨m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unconditional crossed `1`-cocycle on `Multiplicative ℤ` sending `ofAdd n` to `⟨n • m⟩`. -/
def freeIntCocycle (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (m : M) :
    CrossedCocycle R (Multiplicative ℤ) (TrivialMod M) where
  toFun g := ⟨Multiplicative.toAdd g • m⟩
  map_mul' g h := TrivialMod.ext (add_zsmul m (Multiplicative.toAdd g) (Multiplicative.toAdd h))

/-- Every cocycle on `Multiplicative ℤ` with trivial action obeys `z g = toAdd g • z (ofAdd 1)`. -/
theorem crossedCocycle_mulInt_eq_zsmul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (z : CrossedCocycle R (Multiplicative ℤ) (TrivialMod M)) (g : Multiplicative ℤ) :
    (z g).val = Multiplicative.toAdd g • (z (Multiplicative.ofAdd 1)).val := by
  have hrec : ∀ n : ℤ,
      (z (Multiplicative.ofAdd n)).val = n • (z (Multiplicative.ofAdd 1)).val := by
    intro n
    refine Int.induction_on n ?_ ?_ ?_
    · change (z 1).val = (0 : ℤ) • (z (Multiplicative.ofAdd 1)).val
      rw [zero_zsmul, z.map_one]
      rfl
    · intro k ih
      have hmul : Multiplicative.ofAdd ((k : ℤ) + 1) =
          Multiplicative.ofAdd (k : ℤ) * Multiplicative.ofAdd 1 := rfl
      rw [hmul, z.map_mul]
      change (z (Multiplicative.ofAdd (k : ℤ))).val + (z (Multiplicative.ofAdd 1)).val = _
      rw [ih, add_zsmul, one_zsmul]
    · intro k ih
      have hmul : Multiplicative.ofAdd (-(k : ℤ) - 1) =
          Multiplicative.ofAdd (-(k : ℤ)) * (Multiplicative.ofAdd 1)⁻¹ := by
        change Multiplicative.ofAdd (-(k : ℤ) - 1) = Multiplicative.ofAdd (-(k : ℤ) + -1)
        rw [sub_eq_add_neg]
      rw [hmul, z.map_mul, z.map_inv]
      change (z (Multiplicative.ofAdd (-(k : ℤ)))).val +
        -(z (Multiplicative.ofAdd 1)).val = _
      rw [ih, sub_zsmul, one_zsmul]
  exact hrec (Multiplicative.toAdd g)

/-- Evaluation at `Multiplicative.ofAdd 1` gives an `R`-linear isomorphism
`CrossedCocycle R (Multiplicative ℤ) (TrivialMod M) ≃ₗ[R] M`. -/
def crossedCocycleMulIntEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    CrossedCocycle R (Multiplicative ℤ) (TrivialMod M) ≃ₗ[R] M where
  toFun z := (z (Multiplicative.ofAdd 1)).val
  invFun := freeIntCocycle R M
  left_inv z := by
    ext g
    exact (crossedCocycle_mulInt_eq_zsmul z g).symm
  right_inv m := one_zsmul m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `R`-linear isomorphism
`FirstCohomology R (Multiplicative ℤ) (TrivialMod M) ≃ₗ[R] M`. -/
noncomputable def firstCohomologyMulIntEquiv (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] :
    FirstCohomology R (Multiplicative ℤ) (TrivialMod M) ≃ₗ[R] M :=
  (firstCohomologyEquivCocycleOfTrivial (fun _ _ ↦ rfl)).trans (crossedCocycleMulIntEquiv R M)

/-- Ring specialization `FirstCohomology ℤ (Multiplicative ℤ) (TrivialMod S) ≃ₗ[ℤ] S`. -/
noncomputable def firstCohomologyMulIntEquivInt (S : Type*) [CommRing S] :
    FirstCohomology ℤ (Multiplicative ℤ) (TrivialMod S) ≃ₗ[ℤ] S :=
  firstCohomologyMulIntEquiv ℤ S

/-- Non-trivial semidirect section on `Multiplicative ℤ` distinct from `semidirectInr`. -/
theorem splittingOfCocycle_freeInt_ne_semidirectInr :
    splittingOfCocycle (freeIntCocycle ℤ ℤ 1) ≠
      semidirectInr (Multiplicative ℤ) (TrivialMod ℤ) := by
  intro h
  have h1 := congrArg (fun s : Multiplicative ℤ →*
    CocycleSemidirect (Multiplicative ℤ) (TrivialMod ℤ) ↦
      (s (Multiplicative.ofAdd 1)).fst.val) h
  change (1 : ℤ) = 0 at h1
  exact one_ne_zero h1

/-- Unconditional cyclic-group crossed `1`-cocycle on `Multiplicative (ZMod n)` sending `g` to
`⟨Multiplicative.toAdd g⟩`. -/
def zmodIdCocycle (n : ℕ) :
    CrossedCocycle (ZMod n) (Multiplicative (ZMod n)) (TrivialMod (ZMod n)) where
  toFun g := ⟨Multiplicative.toAdd g⟩
  map_mul' _ _ := rfl

/-- On `ZMod 2`, `zmodIdCocycle 2` defines a non-zero cohomology class in `FirstCohomology`. -/
theorem mkH1_zmodIdCocycle_two_ne_zero : mkH1 (zmodIdCocycle 2) ≠ 0 := by
  intro h
  rcases (mkH1_eq_zero_iff _).mp h with ⟨m, hm⟩
  have h1 := congrArg (fun z ↦ (z (Multiplicative.ofAdd 1)).val) hm
  change m.val - m.val = (1 : ZMod 2) at h1
  rw [sub_self] at h1
  exact zero_ne_one h1

end CyclicProducers

end NumberTheory.GaloisRepresentations.CrossedGroupCocycle
