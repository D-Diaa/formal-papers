module

public import PaperLib.RingTheory.Localization.Amalgamation.Ring
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Amalgamated Modules Along an Ideal and Module Duplication

Given commutative rings `R₁` and `R₂`, a ring homomorphism `f : R₁ →+* R₂`, an `R₁`-module `M`, an
`R₂`-module `N`, an `f`-semilinear map `φ : M →ₛₗ[f] N`, and an ideal `J : Ideal R₂`, the
*amalgamation of `M` and `N` along `J` with respect to `φ`* is the `(R₁ ⋈^f J)`-module
`M ⋈^φ J := {(m, n) ∈ M × N | n - φ m ∈ J • ⊤}` equipped with coordinatewise scalar action
`(r₁, r₂) • (m, n) = (r₁ • m, r₂ • n)`. When `R₁ = R₂ = R`, `M = N`, `f = RingHom.id R`, and
`φ = LinearMap.id`, this specializes to the *duplication* `M ⋈ J` of an `R`-module `M` along `J`.

## Main definitions

- `PaperLib.Module.amalgamatedModule`, `PaperLib.Module.amalgamation`,
  `PaperLib.Module.instModuleAmalgamation`, `PaperLib.Module.amalgamationMk`: the amalgamated
  module `M ⋈^φ J` over `PaperLib.Ring.amalgamation f J`, its coordinatewise scalar multiplication,
  and canonical element constructor `(m, φ m + n)`.
- `PaperLib.Module.amalgamatedModuleRingHomEquiv`: canonical `(PaperLib.Ring.amalgamation f J)`-
  linear isomorphism bridging `PaperLib.Module.amalgamatedModule f.toSemilinearMap J` with
  `PaperLib.Ring.amalgamation f J`.
- `PaperLib.Module.amalgamationFstMap`, `PaperLib.Module.amalgamationImageSum`,
  `PaperLib.Module.amalgamationSndMap`: the semilinear first projection `M ⋈^φ J →ₛₗ M`, the
  image-sum submodule `φ(M) + J N` over `PaperLib.Ring.imagePlusIdeal f J`, and the second
  projection onto `φ(M) + J N`.
- `PaperLib.Submodule.amalgamationLeft`, `PaperLib.Submodule.amalgamationRight`: left and right
  pullback submodules of `M ⋈^φ J` along the two coordinate projections.
- `PaperLib.Module.amalgamationQuotientMap`, `PaperLib.Module.amalgamationQuotientAddEquiv`: the
  semilinear quotient comparison map and canonical additive isomorphism
  `(M ⋈^φ J) ⧸ (F ⋈^φ J) ≃+ M ⧸ F`.
- `PaperLib.Module.duplication`, `PaperLib.Module.amalgamationImageSumIdEquiv`,
  `PaperLib.Submodule.duplicationLeft`, `PaperLib.Submodule.duplicationRight`: specialization to
  `φ = LinearMap.id` over `PaperLib.Ring.duplication R J`.

## Main results

- `PaperLib.Module.amalgamatedModule_toSemilinearMap_eq_toAddSubgroup`: additive-subgroup
  identification with `PaperLib.Ring.amalgamation f J`.
- `PaperLib.Module.amalgamationFstMap_surjective`, `PaperLib.Module.ker_amalgamationFstMap`,
  `PaperLib.Module.amalgamationSndMap_surjective`, `PaperLib.Module.ker_amalgamationSndMap`:
  surjectivity and kernel descriptions `{0} × (J • ⊤)` and `φ⁻¹(J • ⊤) × {0}`.
- `PaperLib.Module.amalgamationQuotientMap_bijective`,
  `PaperLib.Module.amalgamationQuotientAddEquiv_smul`,
  `PaperLib.Module.amalgamationQuotientAddEquiv_symm_smul`: bijectivity and scalar-compatibility
  laws for `(M ⋈^φ J) ⧸ (F ⋈^φ J) ≃+ M ⧸ F`.

## References

- El Mehdi Bouba, Najib Mahdou, and Mohammed Tamekkante, *Duplication of a module along an ideal*,
  Acta Mathematica Academiae Scientiarum Hungaricae (2017), DOI: `10.1007/s10474-017-0775-6`.
- Marco D'Anna, Carmelo Antonio Finocchiaro, and Marco Fontana, *Amalgamated algebras along an
  ideal*, in *Commutative Algebra and its Applications*, De Gruyter, 2009, pp. 155–172,
  DOI: `10.1515/9783110213188.155`.
-/

public section

namespace PaperLib.Module

section Amalgamation

variable {R₁ R₂ M N : Type*} [CommRing R₁] [CommRing R₂]
  [AddCommGroup M] [AddCommGroup N] [Module R₁ M] [Module R₂ N]
  {f : R₁ →+* R₂}

/-- The amalgamated additive subgroup `M ⋈^φ J ≤ M × N` associated to an `f`-semilinear map
`φ : M →ₛₗ[f] N` and an ideal `J : Ideal R₂`, consisting of pairs `(m, n)` with
`n - φ m ∈ J • (⊤ : Submodule R₂ N)`. -/
@[expose] def amalgamatedModule (φ : M →ₛₗ[f] N) (J : Ideal R₂) : AddSubgroup (M × N) where
  carrier := {p : M × N | p.2 - φ p.1 ∈ J • (⊤ : Submodule R₂ N)}
  add_mem' {a b} ha hb := by
    change (a.2 + b.2) - φ (a.1 + b.1) ∈ J • (⊤ : Submodule R₂ N)
    have hEq : (a.2 + b.2) - φ (a.1 + b.1) = (a.2 - φ a.1) + (b.2 - φ b.1) := by
      rw [map_add]
      abel
    rw [hEq]
    exact (J • (⊤ : Submodule R₂ N)).add_mem ha hb
  zero_mem' := by
    change (0 : N) - φ 0 ∈ J • (⊤ : Submodule R₂ N)
    rw [map_zero, sub_self]
    exact (J • (⊤ : Submodule R₂ N)).zero_mem
  neg_mem' {a} ha := by
    change -a.2 - φ (-a.1) ∈ J • (⊤ : Submodule R₂ N)
    have hEq : -a.2 - φ (-a.1) = -(a.2 - φ a.1) := by
      rw [map_neg]
      abel
    rw [hEq]
    exact (J • (⊤ : Submodule R₂ N)).neg_mem ha

/-- Carrier characterization of `PaperLib.Module.amalgamatedModule φ J` as a subset of `M × N`. -/
theorem amalgamatedModule_def (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    (amalgamatedModule φ J : Set (M × N)) =
      {p : M × N | p.2 - φ p.1 ∈ J • (⊤ : Submodule R₂ N)} :=
  rfl

@[simp, grind =]
theorem mem_amalgamatedModule_iff {φ : M →ₛₗ[f] N} {J : Ideal R₂} {p : M × N} :
    p ∈ amalgamatedModule φ J ↔ p.2 - φ p.1 ∈ J • (⊤ : Submodule R₂ N) :=
  Iff.rfl

/-- A pair `p : M × N` belongs to `PaperLib.Module.amalgamatedModule φ J` if and only if
`p = (m, φ m + n)` for some `m : M` and `n ∈ J • (⊤ : Submodule R₂ N)`. -/
theorem exists_eq_of_mem_amalgamatedModule {φ : M →ₛₗ[f] N} {J : Ideal R₂} {p : M × N} :
    p ∈ amalgamatedModule φ J ↔
      ∃ m : M, ∃ n ∈ J • (⊤ : Submodule R₂ N), p = (m, φ m + n) := by
  constructor
  · intro hp
    refine ⟨p.1, p.2 - φ p.1, hp, ?_⟩
    ext
    · rfl
    · exact (add_sub_cancel (φ p.1) p.2).symm
  · rintro ⟨m, n, hn, rfl⟩
    rw [mem_amalgamatedModule_iff, add_sub_cancel_left]
    exact hn

/-- Transparent abbreviation for `PaperLib.Module.amalgamatedModule`. -/
abbrev amalgamation (φ : M →ₛₗ[f] N) (J : Ideal R₂) : AddSubgroup (M × N) :=
  amalgamatedModule φ J

/-- Carrier characterization forwarding to `PaperLib.Module.amalgamatedModule_def`. -/
theorem amalgamation_def (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    (amalgamation φ J : Set (M × N)) =
      {p : M × N | p.2 - φ p.1 ∈ J • (⊤ : Submodule R₂ N)} :=
  amalgamatedModule_def φ J

/-- Membership characterization forwarding to `PaperLib.Module.mem_amalgamatedModule_iff`. -/
theorem mem_amalgamation_iff {φ : M →ₛₗ[f] N} {J : Ideal R₂} {p : M × N} :
    p ∈ amalgamation φ J ↔ p.2 - φ p.1 ∈ J • (⊤ : Submodule R₂ N) :=
  mem_amalgamatedModule_iff

/-- Additive decomposition forwarding to `PaperLib.Module.exists_eq_of_mem_amalgamatedModule`. -/
theorem exists_eq_of_mem_amalgamation {φ : M →ₛₗ[f] N} {J : Ideal R₂} {p : M × N} :
    p ∈ amalgamation φ J ↔
      ∃ m : M, ∃ n ∈ J • (⊤ : Submodule R₂ N), p = (m, φ m + n) :=
  exists_eq_of_mem_amalgamatedModule

/-- Canonical constructor `(m, φ m + n)` for an element of `PaperLib.Module.amalgamatedModule φ J`
from `m : M` and `n ∈ J • (⊤ : Submodule R₂ N)`. -/
def amalgamationMk (φ : M →ₛₗ[f] N) (J : Ideal R₂) (m : M) (n : N)
    (hn : n ∈ J • (⊤ : Submodule R₂ N)) : amalgamatedModule φ J :=
  ⟨(m, φ m + n), by
    rw [mem_amalgamatedModule_iff, add_sub_cancel_left]
    exact hn⟩

/-- Definitional unfolding of `PaperLib.Module.amalgamationMk`. -/
theorem amalgamationMk_def (φ : M →ₛₗ[f] N) (J : Ideal R₂) (m : M) (n : N)
    (hn : n ∈ J • (⊤ : Submodule R₂ N)) :
    (amalgamationMk φ J m n hn : M × N) = (m, φ m + n) := by
  rfl

@[simp, grind =]
theorem coe_amalgamationMk {φ : M →ₛₗ[f] N} {J : Ideal R₂} (m : M) (n : N)
    (hn : n ∈ J • (⊤ : Submodule R₂ N)) :
    (amalgamationMk φ J m n hn : M × N) = (m, φ m + n) := by
  rfl

theorem amalgamationMk_fst {φ : M →ₛₗ[f] N} {J : Ideal R₂} (m : M) (n : N)
    (hn : n ∈ J • (⊤ : Submodule R₂ N)) :
    (amalgamationMk φ J m n hn).1.1 = m := by
  rfl

theorem amalgamationMk_snd {φ : M →ₛₗ[f] N} {J : Ideal R₂} (m : M) (n : N)
    (hn : n ∈ J • (⊤ : Submodule R₂ N)) :
    (amalgamationMk φ J m n hn).1.2 = φ m + n := by
  rfl

/-- Coordinatewise `(PaperLib.Ring.amalgamation f J)`-module structure on
`PaperLib.Module.amalgamatedModule φ J`, where `r • p` acts as `(r.1.1 • p.1.1, r.1.2 • p.1.2)`. -/
instance instModuleAmalgamation (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    Module (Ring.amalgamation f J) (amalgamatedModule φ J) where
  smul r p := ⟨(r.1.1 • p.1.1, r.1.2 • p.1.2), by
    change r.1.2 • p.1.2 - φ (r.1.1 • p.1.1) ∈ J • (⊤ : Submodule R₂ N)
    have hEq : r.1.2 • p.1.2 - φ (r.1.1 • p.1.1) =
        (r.1.2 - f r.1.1) • p.1.2 + f r.1.1 • (p.1.2 - φ p.1.1) := by
      rw [φ.map_smulₛₗ, sub_smul, smul_sub, sub_add_sub_cancel]
    rw [hEq]
    exact (J • (⊤ : Submodule R₂ N)).add_mem
      (Submodule.smul_mem_smul r.2 Submodule.mem_top)
      ((J • (⊤ : Submodule R₂ N)).smul_mem (f r.1.1) p.2)⟩
  one_smul p := Subtype.ext <| Prod.ext (one_smul R₁ p.1.1) (one_smul R₂ p.1.2)
  mul_smul r s p := Subtype.ext <| Prod.ext (mul_smul r.1.1 s.1.1 p.1.1)
    (mul_smul r.1.2 s.1.2 p.1.2)
  smul_zero r := Subtype.ext <| Prod.ext (smul_zero r.1.1) (smul_zero r.1.2)
  smul_add r p q := Subtype.ext <| Prod.ext (smul_add r.1.1 p.1.1 q.1.1)
    (smul_add r.1.2 p.1.2 q.1.2)
  add_smul r s p := Subtype.ext <| Prod.ext (add_smul r.1.1 s.1.1 p.1.1)
    (add_smul r.1.2 s.1.2 p.1.2)
  zero_smul p := Subtype.ext <| Prod.ext (zero_smul R₁ p.1.1) (zero_smul R₂ p.1.2)

@[simp, grind =]
theorem amalgamation_smul_coe {φ : M →ₛₗ[f] N} {J : Ideal R₂}
    (r : Ring.amalgamation f J) (p : amalgamatedModule φ J) :
    ((r • p : amalgamatedModule φ J) : M × N) = (r.1.1 • p.1.1, r.1.2 • p.1.2) :=
  rfl

/-- First-coordinate projection `M ⋈^φ J →ₛₗ[PaperLib.Ring.amalgamationFstHom f J] M` sending
`(m, n)` to `m`. -/
@[expose] def amalgamationFstMap (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    amalgamatedModule φ J →ₛₗ[Ring.amalgamationFstHom f J] M where
  toFun p := p.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `PaperLib.Module.amalgamationFstMap φ J` on underlying
additive monoids. -/
theorem amalgamationFstMap_def (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    (amalgamationFstMap φ J).toAddMonoidHom =
      (AddMonoidHom.fst M N).comp (amalgamatedModule φ J).subtype :=
  rfl

@[simp, grind =]
theorem amalgamationFstMap_apply {φ : M →ₛₗ[f] N} {J : Ideal R₂} (p : amalgamatedModule φ J) :
    amalgamationFstMap φ J p = p.1.1 :=
  rfl

/-- The first-coordinate projection `PaperLib.Module.amalgamationFstMap φ J` is surjective, with
additive section `m ↦ (m, φ m)`. -/
theorem amalgamationFstMap_surjective (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    Function.Surjective (amalgamationFstMap φ J) :=
  fun m ↦ ⟨amalgamationMk φ J m 0 (Submodule.zero_mem _), by rfl⟩

/-- Carrier description of `LinearMap.ker (PaperLib.Module.amalgamationFstMap φ J)` as
`{0} × (J • ⊤)`. -/
theorem ker_amalgamationFstMap (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    (LinearMap.ker (amalgamationFstMap φ J) : Set (amalgamatedModule φ J)) =
      {p : amalgamatedModule φ J | p.1.1 = 0 ∧ p.1.2 ∈ J • (⊤ : Submodule R₂ N)} := by
  ext p
  rw [SetLike.mem_coe, LinearMap.mem_ker, amalgamationFstMap_apply]
  refine ⟨fun hp ↦ ⟨hp, ?_⟩, fun hp ↦ hp.1⟩
  have hmem : p.1.2 - φ p.1.1 ∈ J • (⊤ : Submodule R₂ N) := p.2
  rwa [hp, map_zero, sub_zero] at hmem

/-- Coordinate characterization of membership in
`LinearMap.ker (PaperLib.Module.amalgamationFstMap φ J)`. -/
theorem mem_ker_amalgamationFstMap_iff {φ : M →ₛₗ[f] N} {J : Ideal R₂}
    {p : amalgamatedModule φ J} :
    p ∈ LinearMap.ker (amalgamationFstMap φ J) ↔
      p.1.1 = 0 ∧ p.1.2 ∈ J • (⊤ : Submodule R₂ N) := by
  rw [← SetLike.mem_coe, ker_amalgamationFstMap]
  rfl

/-- The `(PaperLib.Ring.imagePlusIdeal f J)`-submodule `φ(M) + J N` of `N`, consisting of all
`y : N` congruent to `φ m` modulo `J • (⊤ : Submodule R₂ N)` for some `m : M`. -/
@[expose] def amalgamationImageSum (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    Submodule (Ring.imagePlusIdeal f J) N where
  carrier := {y : N | ∃ m : M, y - φ m ∈ J • (⊤ : Submodule R₂ N)}
  add_mem' := by
    rintro a b ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    refine ⟨m₁ + m₂, ?_⟩
    have hEq : (a + b) - φ (m₁ + m₂) = (a - φ m₁) + (b - φ m₂) := by
      rw [map_add]
      abel
    rw [hEq]
    exact (J • (⊤ : Submodule R₂ N)).add_mem hm₁ hm₂
  zero_mem' := ⟨0, by rw [map_zero, sub_self]; exact (J • (⊤ : Submodule R₂ N)).zero_mem⟩
  smul_mem' := by
    rintro ⟨r₂, r₁, hr⟩ y ⟨m, hm⟩
    refine ⟨r₁ • m, ?_⟩
    change r₂ • y - φ (r₁ • m) ∈ J • (⊤ : Submodule R₂ N)
    have hEq : r₂ • y - φ (r₁ • m) = (r₂ - f r₁) • y + f r₁ • (y - φ m) := by
      rw [φ.map_smulₛₗ, sub_smul, smul_sub, sub_add_sub_cancel]
    rw [hEq]
    exact (J • (⊤ : Submodule R₂ N)).add_mem
      (Submodule.smul_mem_smul hr Submodule.mem_top)
      ((J • (⊤ : Submodule R₂ N)).smul_mem (f r₁) hm)

/-- Carrier characterization of `PaperLib.Module.amalgamationImageSum φ J` as a subset of `N`. -/
theorem amalgamationImageSum_def (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    (amalgamationImageSum φ J : Set N) =
      {y : N | ∃ m : M, y - φ m ∈ J • (⊤ : Submodule R₂ N)} :=
  rfl

theorem mem_amalgamationImageSum_iff {φ : M →ₛₗ[f] N} {J : Ideal R₂} {y : N} :
    y ∈ amalgamationImageSum φ J ↔ ∃ m : M, y - φ m ∈ J • (⊤ : Submodule R₂ N) :=
  Iff.rfl

/-- An element `y : N` belongs to `PaperLib.Module.amalgamationImageSum φ J` if and only if
`y = φ m + n` for some `m : M` and `n ∈ J • (⊤ : Submodule R₂ N)`. -/
theorem exists_eq_of_mem_amalgamationImageSum {φ : M →ₛₗ[f] N} {J : Ideal R₂} {y : N} :
    y ∈ amalgamationImageSum φ J ↔
      ∃ m : M, ∃ n ∈ J • (⊤ : Submodule R₂ N), y = φ m + n := by
  constructor
  · rintro ⟨m, hn⟩
    exact ⟨m, y - φ m, hn, (add_sub_cancel (φ m) y).symm⟩
  · rintro ⟨m, n, hn, rfl⟩
    exact ⟨m, by rwa [add_sub_cancel_left]⟩

/-- Second-coordinate projection
`M ⋈^φ J →ₛₗ[PaperLib.Ring.amalgamationSndHom f J] PaperLib.Module.amalgamationImageSum φ J`
sending `(m, n)` to `n`. -/
@[expose] def amalgamationSndMap (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    amalgamatedModule φ J →ₛₗ[Ring.amalgamationSndHom f J] amalgamationImageSum φ J where
  toFun p := ⟨p.1.2, p.1.1, p.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Definitional characterization of `PaperLib.Module.amalgamationSndMap φ J` after composing with
the submodule inclusion into `N`. -/
theorem amalgamationSndMap_def (φ : M →ₛₗ[f] N) (J : Ideal R₂) (p : amalgamatedModule φ J) :
    ((amalgamationSndMap φ J p : amalgamationImageSum φ J) : N) = p.1.2 :=
  rfl

@[simp, grind =]
theorem amalgamationSndMap_apply {φ : M →ₛₗ[f] N} {J : Ideal R₂} (p : amalgamatedModule φ J) :
    (amalgamationSndMap φ J p : N) = p.1.2 :=
  rfl

/-- The second-coordinate projection `PaperLib.Module.amalgamationSndMap φ J` onto
`PaperLib.Module.amalgamationImageSum φ J` is surjective. -/
theorem amalgamationSndMap_surjective (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    Function.Surjective (amalgamationSndMap φ J) := by
  rintro ⟨y, hy⟩
  obtain ⟨m, n, hn, rfl⟩ := exists_eq_of_mem_amalgamationImageSum.mp hy
  exact ⟨amalgamationMk φ J m n hn, Subtype.ext (by rfl)⟩

/-- Carrier description of `LinearMap.ker (PaperLib.Module.amalgamationSndMap φ J)` as
`φ⁻¹(J • ⊤) × {0}`. -/
theorem ker_amalgamationSndMap (φ : M →ₛₗ[f] N) (J : Ideal R₂) :
    (LinearMap.ker (amalgamationSndMap φ J) : Set (amalgamatedModule φ J)) =
      {p : amalgamatedModule φ J | p.1.1 ∈ (J • (⊤ : Submodule R₂ N)).comap φ ∧ p.1.2 = 0} := by
  ext p
  rw [SetLike.mem_coe, LinearMap.mem_ker, Subtype.ext_iff, amalgamationSndMap_apply,
    Submodule.coe_zero]
  refine ⟨fun hp ↦ ⟨?_, hp⟩, fun hp ↦ hp.2⟩
  rw [Submodule.mem_comap]
  have hmem : p.1.2 - φ p.1.1 ∈ J • (⊤ : Submodule R₂ N) := p.2
  rw [hp, zero_sub] at hmem
  exact (J • (⊤ : Submodule R₂ N)).neg_mem_iff.mp hmem

/-- Coordinate characterization of membership in
`LinearMap.ker (PaperLib.Module.amalgamationSndMap φ J)`. -/
theorem mem_ker_amalgamationSndMap_iff {φ : M →ₛₗ[f] N} {J : Ideal R₂}
    {p : amalgamatedModule φ J} :
    p ∈ LinearMap.ker (amalgamationSndMap φ J) ↔
      p.1.1 ∈ (J • (⊤ : Submodule R₂ N)).comap φ ∧ p.1.2 = 0 := by
  rw [← SetLike.mem_coe, ker_amalgamationSndMap]
  rfl

end Amalgamation

section RingBridge

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]

private lemma mem_smul_top_iff_mem_ideal (J : Ideal R₂) (x : R₂) :
    x ∈ J • (⊤ : Submodule R₂ R₂) ↔ x ∈ J := by
  constructor
  · intro hx
    exact (Submodule.smul_le.mpr fun j hj r _ ↦ J.mul_mem_right r hj) hx
  · intro hx
    simpa only [smul_eq_mul, mul_one] using
      Submodule.smul_mem_smul hx (Submodule.mem_top (x := (1 : R₂)))

/-- When `M = R₁`, `N = R₂`, and `φ = f.toSemilinearMap`, the amalgamated module
`PaperLib.Module.amalgamatedModule f.toSemilinearMap J` coincides as an additive subgroup of
`R₁ × R₂` with `(PaperLib.Ring.amalgamation f J).toAddSubgroup`. -/
theorem amalgamatedModule_toSemilinearMap_eq_toAddSubgroup
    (f : R₁ →+* R₂) (J : Ideal R₂) :
    amalgamatedModule f.toSemilinearMap J = (Ring.amalgamation f J).toAddSubgroup := by
  ext x
  change x.2 - f x.1 ∈ J • (⊤ : Submodule R₂ R₂) ↔ x.2 - f x.1 ∈ J
  exact mem_smul_top_iff_mem_ideal J (x.2 - f x.1)

/-- Canonical `(PaperLib.Ring.amalgamation f J)`-linear isomorphism identifying the regular module
amalgamation `PaperLib.Module.amalgamatedModule f.toSemilinearMap J` with the amalgamated algebra
`PaperLib.Ring.amalgamation f J` viewed as a module over itself. -/
def amalgamatedModuleRingHomEquiv (f : R₁ →+* R₂) (J : Ideal R₂) :
    amalgamatedModule f.toSemilinearMap J ≃ₗ[Ring.amalgamation f J]
      Ring.amalgamation f J where
  toFun x := ⟨x.1, (Submodule.smul_le.mpr fun j hj r _ ↦ J.mul_mem_right r hj) x.2⟩
  invFun x := ⟨x.1, by
    change x.1.2 - f x.1.1 ∈ J • (⊤ : Submodule R₂ R₂)
    simpa only [smul_eq_mul, mul_one] using
      Submodule.smul_mem_smul x.2 (Submodule.mem_top (x := (1 : R₂)))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Definitional characterization of `PaperLib.Module.amalgamatedModuleRingHomEquiv` on underlying
pairs. -/
theorem amalgamatedModuleRingHomEquiv_def (f : R₁ →+* R₂) (J : Ideal R₂)
    (x : amalgamatedModule f.toSemilinearMap J) :
    ((amalgamatedModuleRingHomEquiv f J x : Ring.amalgamation f J) : R₁ × R₂) = x.1 := by
  rfl

@[simp, grind =]
theorem amalgamatedModuleRingHomEquiv_apply {f : R₁ →+* R₂} {J : Ideal R₂}
    (x : amalgamatedModule f.toSemilinearMap J) :
    ((amalgamatedModuleRingHomEquiv f J x : Ring.amalgamation f J) : R₁ × R₂) = x.1 := by
  rfl

@[simp, grind =]
theorem amalgamatedModuleRingHomEquiv_symm_apply {f : R₁ →+* R₂} {J : Ideal R₂}
    (x : Ring.amalgamation f J) :
    (((amalgamatedModuleRingHomEquiv f J).symm x :
      amalgamatedModule f.toSemilinearMap J) : R₁ × R₂) = x.1 := by
  rfl

end RingBridge

end PaperLib.Module

namespace PaperLib.Submodule

section AmalgamationSubmodules

variable {R₁ R₂ M N : Type*} [CommRing R₁] [CommRing R₂]
  [AddCommGroup M] [AddCommGroup N] [Module R₁ M] [Module R₂ N]
  {f : R₁ →+* R₂}

/-- Left amalgamated submodule `F ⋈^φ J` of `PaperLib.Module.amalgamatedModule φ J` associated to
an `R₁`-submodule `F` of `M`, defined as `F.comap (PaperLib.Module.amalgamationFstMap φ J)`. -/
@[expose] def amalgamationLeft (φ : M →ₛₗ[f] N) (J : Ideal R₂) (F : Submodule R₁ M) :
    Submodule (Ring.amalgamation f J) (Module.amalgamatedModule φ J) :=
  F.comap (Module.amalgamationFstMap φ J)

/-- Definitional unfolding of `PaperLib.Submodule.amalgamationLeft`. -/
theorem amalgamationLeft_def (φ : M →ₛₗ[f] N) (J : Ideal R₂) (F : Submodule R₁ M) :
    amalgamationLeft φ J F = F.comap (Module.amalgamationFstMap φ J) := by
  rfl

@[simp, grind =]
theorem mem_amalgamationLeft_iff {φ : M →ₛₗ[f] N} {J : Ideal R₂} {F : Submodule R₁ M}
    {p : Module.amalgamatedModule φ J} :
    p ∈ amalgamationLeft φ J F ↔ p.1.1 ∈ F := by
  rfl

/-- Every left amalgamated submodule `PaperLib.Submodule.amalgamationLeft φ J F` contains the
kernel of `PaperLib.Module.amalgamationFstMap φ J`. -/
theorem ker_amalgamationFstMap_le_amalgamationLeft (φ : M →ₛₗ[f] N) (J : Ideal R₂)
    (F : Submodule R₁ M) :
    LinearMap.ker (Module.amalgamationFstMap φ J) ≤ amalgamationLeft φ J F :=
  fun _ hp ↦ by
    rw [mem_amalgamationLeft_iff]
    rw [LinearMap.mem_ker, Module.amalgamationFstMap_apply] at hp
    rw [hp]
    exact F.zero_mem

/-- `PaperLib.Submodule.amalgamationLeft φ J F` equals `⊤` if and only if `F = ⊤`. -/
@[simp, grind =]
theorem amalgamationLeft_eq_top_iff {φ : M →ₛₗ[f] N} {J : Ideal R₂} {F : Submodule R₁ M} :
    amalgamationLeft φ J F = ⊤ ↔ F = ⊤ := by
  rw [eq_top_iff, eq_top_iff]
  constructor
  · intro h m _
    exact h (Submodule.mem_top (x := Module.amalgamationMk φ J m 0 (Submodule.zero_mem _)))
  · intro h p _
    exact h (Submodule.mem_top (x := p.1.1))

/-- Right amalgamated submodule `N̄₂^φ` of `PaperLib.Module.amalgamatedModule φ J` associated to a
submodule `N₂` of `PaperLib.Module.amalgamationImageSum φ J`, defined as
`N₂.comap (PaperLib.Module.amalgamationSndMap φ J)`. -/
def amalgamationRight (φ : M →ₛₗ[f] N) (J : Ideal R₂)
    (N₂ : Submodule (Ring.imagePlusIdeal f J) (Module.amalgamationImageSum φ J)) :
    Submodule (Ring.amalgamation f J) (Module.amalgamatedModule φ J) :=
  N₂.comap (Module.amalgamationSndMap φ J)

/-- Definitional unfolding of `PaperLib.Submodule.amalgamationRight`. -/
theorem amalgamationRight_def (φ : M →ₛₗ[f] N) (J : Ideal R₂)
    (N₂ : Submodule (Ring.imagePlusIdeal f J) (Module.amalgamationImageSum φ J)) :
    amalgamationRight φ J N₂ = N₂.comap (Module.amalgamationSndMap φ J) := by
  rfl

@[simp, grind =]
theorem mem_amalgamationRight_iff {φ : M →ₛₗ[f] N} {J : Ideal R₂}
    {N₂ : Submodule (Ring.imagePlusIdeal f J) (Module.amalgamationImageSum φ J)}
    {p : Module.amalgamatedModule φ J} :
    p ∈ amalgamationRight φ J N₂ ↔ Module.amalgamationSndMap φ J p ∈ N₂ := by
  rfl

/-- Every right amalgamated submodule `PaperLib.Submodule.amalgamationRight φ J N₂` contains the
kernel of `PaperLib.Module.amalgamationSndMap φ J`. -/
theorem ker_amalgamationSndMap_le_amalgamationRight (φ : M →ₛₗ[f] N) (J : Ideal R₂)
    (N₂ : Submodule (Ring.imagePlusIdeal f J) (Module.amalgamationImageSum φ J)) :
    LinearMap.ker (Module.amalgamationSndMap φ J) ≤ amalgamationRight φ J N₂ :=
  fun _ hp ↦ by
    rw [mem_amalgamationRight_iff]
    rw [LinearMap.mem_ker] at hp
    rw [hp]
    exact N₂.zero_mem

/-- Pushing `PaperLib.Submodule.amalgamationRight φ J N₂` forward along the surjective projection
`PaperLib.Module.amalgamationSndMap φ J` recovers `N₂`. -/
@[simp, grind =]
theorem map_amalgamationSndMap_amalgamationRight (φ : M →ₛₗ[f] N) (J : Ideal R₂)
    (N₂ : Submodule (Ring.imagePlusIdeal f J) (Module.amalgamationImageSum φ J)) :
    (amalgamationRight φ J N₂).map (Module.amalgamationSndMap φ J) = N₂ := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hy
    obtain ⟨p, rfl⟩ := Module.amalgamationSndMap_surjective φ J y
    exact ⟨p, hy, rfl⟩

/-- `PaperLib.Submodule.amalgamationRight φ J N₂` equals `⊤` if and only if `N₂ = ⊤`. -/
@[simp, grind =]
theorem amalgamationRight_eq_top_iff {φ : M →ₛₗ[f] N} {J : Ideal R₂}
    {N₂ : Submodule (Ring.imagePlusIdeal f J) (Module.amalgamationImageSum φ J)} :
    amalgamationRight φ J N₂ = ⊤ ↔ N₂ = ⊤ := by
  constructor
  · intro h
    rw [← map_amalgamationSndMap_amalgamationRight φ J N₂, h, eq_top_iff]
    rintro y _
    obtain ⟨p, rfl⟩ := Module.amalgamationSndMap_surjective φ J y
    exact ⟨p, Submodule.mem_top, rfl⟩
  · rintro rfl
    ext
    simp

end AmalgamationSubmodules

end PaperLib.Submodule

namespace PaperLib.Module

section Quotients

variable {R₁ R₂ M N : Type*} [CommRing R₁] [CommRing R₂]
  [AddCommGroup M] [AddCommGroup N] [Module R₁ M] [Module R₂ N]
  {f : R₁ →+* R₂}

/-- Canonical `PaperLib.Ring.amalgamationFstHom`-semilinear quotient map
`(M ⋈^φ J) ⧸ (F ⋈^φ J) →ₛₗ[PaperLib.Ring.amalgamationFstHom f J] M ⧸ F` induced by
`PaperLib.Module.amalgamationFstMap φ J`. -/
def amalgamationQuotientMap (φ : M →ₛₗ[f] N) (J : Ideal R₂) (F : Submodule R₁ M) :
    (amalgamatedModule φ J ⧸ Submodule.amalgamationLeft φ J F) →ₛₗ[Ring.amalgamationFstHom f J]
      (M ⧸ F) :=
  Submodule.mapQ (Submodule.amalgamationLeft φ J F) F (amalgamationFstMap φ J) le_rfl

/-- Definitional unfolding of `PaperLib.Module.amalgamationQuotientMap`. -/
theorem amalgamationQuotientMap_def (φ : M →ₛₗ[f] N) (J : Ideal R₂) (F : Submodule R₁ M) :
    amalgamationQuotientMap φ J F =
      Submodule.mapQ (Submodule.amalgamationLeft φ J F) F (amalgamationFstMap φ J) le_rfl := by
  rfl

@[simp, grind =]
theorem amalgamationQuotientMap_mk {φ : M →ₛₗ[f] N} {J : Ideal R₂} {F : Submodule R₁ M}
    (p : amalgamatedModule φ J) :
    amalgamationQuotientMap φ J F (Submodule.Quotient.mk p) = Submodule.Quotient.mk p.1.1 := by
  rfl

/-- The canonical semilinear quotient map `PaperLib.Module.amalgamationQuotientMap φ J F` is
bijective. -/
theorem amalgamationQuotientMap_bijective (φ : M →ₛₗ[f] N) (J : Ideal R₂) (F : Submodule R₁ M) :
    Function.Bijective (amalgamationQuotientMap φ J F) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q
    refine Submodule.Quotient.induction_on _ q fun p hp ↦ ?_
    rw [LinearMap.mem_ker, amalgamationQuotientMap_mk, Submodule.Quotient.mk_eq_zero] at hp
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_amalgamationLeft_iff]
    exact hp
  · intro y
    refine Submodule.Quotient.induction_on _ y fun m ↦ ?_
    exact ⟨Submodule.Quotient.mk (amalgamationMk φ J m 0 (Submodule.zero_mem _)), by rfl⟩

/-- Canonical additive group isomorphism `(M ⋈^φ J) ⧸ (F ⋈^φ J) ≃+ M ⧸ F` whose forward map is
`PaperLib.Module.amalgamationQuotientMap φ J F` and whose inverse lifts `m + F` to
`(m, φ m) + (F ⋈^φ J)`. -/
def amalgamationQuotientAddEquiv (φ : M →ₛₗ[f] N) (J : Ideal R₂) (F : Submodule R₁ M) :
    (amalgamatedModule φ J ⧸ Submodule.amalgamationLeft φ J F) ≃+ (M ⧸ F) where
  toFun := amalgamationQuotientMap φ J F
  invFun := QuotientAddGroup.lift F.toAddSubgroup
    ((Submodule.amalgamationLeft φ J F).mkQ.toAddMonoidHom.comp
      { toFun m := amalgamationMk φ J m 0 (Submodule.zero_mem _)
        map_zero' := by ext <;> simp
        map_add' m₁ m₂ := by ext <;> simp [map_add] })
    (fun m hm ↦ by
      change Submodule.Quotient.mk (amalgamationMk φ J m 0 (Submodule.zero_mem _)) =
        (0 : amalgamatedModule φ J ⧸ Submodule.amalgamationLeft φ J F)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_amalgamationLeft_iff]
      exact hm)
  left_inv q := Submodule.Quotient.induction_on _ q fun p ↦ by
    change Submodule.Quotient.mk (amalgamationMk φ J p.1.1 0 (Submodule.zero_mem _)) =
      Submodule.Quotient.mk p
    rw [Submodule.Quotient.eq, Submodule.mem_amalgamationLeft_iff]
    change p.1.1 - p.1.1 ∈ F
    rw [sub_self]
    exact F.zero_mem
  right_inv y := Submodule.Quotient.induction_on _ y fun _ ↦ rfl
  map_add' := map_add (amalgamationQuotientMap φ J F)

/-- Definitional characterization of the forward additive homomorphism of
`PaperLib.Module.amalgamationQuotientAddEquiv φ J F`. -/
theorem amalgamationQuotientAddEquiv_def (φ : M →ₛₗ[f] N) (J : Ideal R₂) (F : Submodule R₁ M) :
    (amalgamationQuotientAddEquiv φ J F).toAddMonoidHom =
      (amalgamationQuotientMap φ J F).toAddMonoidHom := by
  rfl

@[simp, grind =]
theorem amalgamationQuotientAddEquiv_apply {φ : M →ₛₗ[f] N} {J : Ideal R₂} {F : Submodule R₁ M}
    (q : amalgamatedModule φ J ⧸ Submodule.amalgamationLeft φ J F) :
    amalgamationQuotientAddEquiv φ J F q = amalgamationQuotientMap φ J F q := by
  rfl

@[simp, grind =]
theorem amalgamationQuotientAddEquiv_symm_mk {φ : M →ₛₗ[f] N} {J : Ideal R₂} {F : Submodule R₁ M}
    (m : M) :
    (amalgamationQuotientAddEquiv φ J F).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (amalgamationMk φ J m 0 (Submodule.zero_mem _)) := by
  rfl

/-- Scalar compatibility of `PaperLib.Module.amalgamationQuotientAddEquiv`: acting by
`r : R₁ ⋈^f J` on `q` corresponds to acting by `PaperLib.Ring.amalgamationFstHom f J r` on the
image in `M ⧸ F`. -/
theorem amalgamationQuotientAddEquiv_smul {φ : M →ₛₗ[f] N} {J : Ideal R₂} {F : Submodule R₁ M}
    (r : Ring.amalgamation f J) (q : amalgamatedModule φ J ⧸ Submodule.amalgamationLeft φ J F) :
    amalgamationQuotientAddEquiv φ J F (r • q) =
      Ring.amalgamationFstHom f J r • amalgamationQuotientAddEquiv φ J F q :=
  (amalgamationQuotientMap φ J F).map_smulₛₗ r q

/-- Inverse scalar compatibility of `PaperLib.Module.amalgamationQuotientAddEquiv`: pulling back
`PaperLib.Ring.amalgamationFstHom f J r • y` along
`(PaperLib.Module.amalgamationQuotientAddEquiv φ J F).symm` equals
`r • (PaperLib.Module.amalgamationQuotientAddEquiv φ J F).symm y`. -/
theorem amalgamationQuotientAddEquiv_symm_smul {φ : M →ₛₗ[f] N} {J : Ideal R₂}
    {F : Submodule R₁ M} (r : Ring.amalgamation f J) (y : M ⧸ F) :
    (amalgamationQuotientAddEquiv φ J F).symm (Ring.amalgamationFstHom f J r • y) =
      r • (amalgamationQuotientAddEquiv φ J F).symm y := by
  apply (amalgamationQuotientAddEquiv φ J F).injective
  rw [AddEquiv.apply_symm_apply, amalgamationQuotientAddEquiv_smul, AddEquiv.apply_symm_apply]

end Quotients

section Duplication

variable {R : Type*} [CommRing R]

/-- The amalgamated duplication `M ⋈ J` of an `R`-module `M` along an ideal `J : Ideal R`, defined
as `PaperLib.Module.amalgamatedModule (LinearMap.id : M →ₗ[R] M) J`. -/
@[expose] def duplication (M : Type*) [AddCommGroup M] [Module R M] (J : Ideal R) :
    AddSubgroup (M × M) :=
  amalgamatedModule (LinearMap.id : M →ₗ[R] M) J

/-- Definitional unfolding of `PaperLib.Module.duplication M J`. -/
theorem duplication_def (M : Type*) [AddCommGroup M] [Module R M] (J : Ideal R) :
    duplication M J = amalgamatedModule (LinearMap.id : M →ₗ[R] M) J :=
  rfl

@[simp, grind =]
theorem mem_duplication_iff {M : Type*} [AddCommGroup M] [Module R M] {J : Ideal R} {p : M × M} :
    p ∈ duplication M J ↔ p.2 - p.1 ∈ J • (⊤ : Submodule R M) :=
  Iff.rfl

/-- `(PaperLib.Ring.duplication R J)`-module instance on `PaperLib.Module.duplication M J`
inherited from `PaperLib.Module.instModuleAmalgamation`. -/
instance instModuleDuplication (M : Type*) [AddCommGroup M] [Module R M] (J : Ideal R) :
    Module (Ring.duplication R J) (duplication M J) :=
  instModuleAmalgamation (LinearMap.id : M →ₗ[R] M) J

/-- For `φ = LinearMap.id : M →ₗ[R] M`, the image-sum submodule
`PaperLib.Module.amalgamationImageSum (LinearMap.id : M →ₗ[R] M) J` is canonically semilinearly
isomorphic to `M` along `PaperLib.Ring.imagePlusIdealIdEquiv R J`. -/
def amalgamationImageSumIdEquiv (M : Type*) [AddCommGroup M] [Module R M] (J : Ideal R) :
    amalgamationImageSum (LinearMap.id : M →ₗ[R] M) J
      ≃ₛₗ[(Ring.imagePlusIdealIdEquiv R J : Ring.imagePlusIdeal (RingHom.id R) J →+* R)] M where
  toFun y := y.1
  invFun m := ⟨m, m, by
    rw [LinearMap.id_apply, sub_self]
    exact (J • (⊤ : Submodule R M)).zero_mem⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `PaperLib.Module.amalgamationImageSumIdEquiv M J` on
elements. -/
theorem amalgamationImageSumIdEquiv_def (M : Type*) [AddCommGroup M] [Module R M] (J : Ideal R)
    (y : amalgamationImageSum (LinearMap.id : M →ₗ[R] M) J) :
    amalgamationImageSumIdEquiv M J y = (y : M) := by
  rfl

@[simp, grind =]
theorem amalgamationImageSumIdEquiv_apply {M : Type*} [AddCommGroup M] [Module R M] {J : Ideal R}
    (y : amalgamationImageSum (LinearMap.id : M →ₗ[R] M) J) :
    amalgamationImageSumIdEquiv M J y = (y : M) := by
  rfl

@[simp, grind =]
theorem amalgamationImageSumIdEquiv_symm_apply {M : Type*} [AddCommGroup M] [Module R M]
    {J : Ideal R} (m : M) :
    ((amalgamationImageSumIdEquiv M J).symm m : M) = m := by
  rfl

end Duplication

end PaperLib.Module

namespace PaperLib.Submodule

section DuplicationSubmodules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Left duplicated submodule `F ⋈ J` of `PaperLib.Module.duplication M J` associated to an
`R`-submodule `F` of `M`, consisting of pairs `(m₁, m₂) ∈ M ⋈ J` with `m₁ ∈ F`. -/
def duplicationLeft (J : Ideal R) (F : Submodule R M) :
    Submodule (Ring.duplication R J) (Module.duplication M J) :=
  amalgamationLeft (LinearMap.id : M →ₗ[R] M) J F

/-- Definitional unfolding of `PaperLib.Submodule.duplicationLeft`. -/
theorem duplicationLeft_def (J : Ideal R) (F : Submodule R M) :
    duplicationLeft J F = amalgamationLeft (LinearMap.id : M →ₗ[R] M) J F := by
  rfl

@[simp, grind =]
theorem mem_duplicationLeft_iff {J : Ideal R} {F : Submodule R M}
    {p : Module.duplication M J} :
    p ∈ duplicationLeft J F ↔ p.1.1 ∈ F := by
  rfl

/-- Right duplicated submodule `N̄₂` of `PaperLib.Module.duplication M J` associated directly to an
`R`-submodule `N₂` of `M`, consisting of pairs `(m₁, m₂) ∈ M ⋈ J` with `m₂ ∈ N₂`. -/
def duplicationRight (J : Ideal R) (N₂ : Submodule R M) :
    Submodule (Ring.duplication R J) (Module.duplication M J) where
  carrier := {p : Module.duplication M J | p.1.2 ∈ N₂}
  add_mem' {_ _} ha hb := N₂.add_mem ha hb
  zero_mem' := N₂.zero_mem
  smul_mem' r _ hp := N₂.smul_mem r.1.2 hp

/-- Carrier characterization of `PaperLib.Submodule.duplicationRight`. -/
theorem duplicationRight_def (J : Ideal R) (N₂ : Submodule R M) :
    (duplicationRight J N₂ : Set (Module.duplication M J)) =
      {p : Module.duplication M J | p.1.2 ∈ N₂} := by
  rfl

@[simp, grind =]
theorem mem_duplicationRight_iff {J : Ideal R} {N₂ : Submodule R M}
    {p : Module.duplication M J} :
    p ∈ duplicationRight J N₂ ↔ p.1.2 ∈ N₂ := by
  rfl

/-- Under `PaperLib.Module.amalgamationImageSumIdEquiv M J`,
`PaperLib.Submodule.duplicationRight J N₂` coincides with
`PaperLib.Submodule.amalgamationRight (LinearMap.id : M →ₗ[R] M) J` applied to the preimage of
`N₂`. -/
theorem duplicationRight_eq_amalgamationRight (J : Ideal R) (N₂ : Submodule R M) :
    duplicationRight J N₂ =
      amalgamationRight (LinearMap.id : M →ₗ[R] M) J
        (N₂.comap (Module.amalgamationImageSumIdEquiv M J).toLinearMap) := by
  rfl

end DuplicationSubmodules

end PaperLib.Submodule

namespace PaperLib.Module

section ConcreteWitnesses

/-- Canonical `Int.castRingHom (ZMod 6)`-semilinear reduction map `ℤ →ₛₗ ZMod 6`. -/
private def intToZModSixSemilinear : ℤ →ₛₗ[Int.castRingHom (ZMod 6)] ZMod 6 where
  toFun n := (n : ZMod 6)
  map_add' := Int.cast_add
  map_smul' r n := by
    change ((r * n : ℤ) : ZMod 6) = (r : ZMod 6) * (n : ZMod 6)
    exact Int.cast_mul r n

private theorem intToZModSixSemilinear_apply (n : ℤ) :
    intToZModSixSemilinear n = (n : ZMod 6) :=
  rfl

/-- The amalgamated module `ℤ ⋈^φ (2)` along `intToZModSixSemilinear` and
`Ideal.span {(2 : ZMod 6)}` is a strict proper additive subgroup of `ℤ × ZMod 6`. -/
private theorem intZModSixAmalgamation_ne_top :
    amalgamatedModule intToZModSixSemilinear (Ideal.span {(2 : ZMod 6)}) ≠ ⊤ := by
  intro htop
  have hmem : ((1 : ℤ), (0 : ZMod 6)) ∈
      amalgamatedModule intToZModSixSemilinear (Ideal.span {(2 : ZMod 6)}) := by
    rw [htop]
    exact AddSubgroup.mem_top _
  rw [mem_amalgamatedModule_iff] at hmem
  have hle : Ideal.span {(2 : ZMod 6)} • (⊤ : Submodule (ZMod 6) (ZMod 6)) ≤
      Ideal.span {(2 : ZMod 6)} :=
    Submodule.smul_le.mpr fun j hj r _ ↦ (Ideal.span {(2 : ZMod 6)}).mul_mem_right r hj
  have hspan : (0 : ZMod 6) - intToZModSixSemilinear 1 ∈ Ideal.span {(2 : ZMod 6)} := hle hmem
  rw [intToZModSixSemilinear_apply, Ideal.mem_span_singleton] at hspan
  obtain ⟨c, hc⟩ := hspan
  revert c hc
  decide

/-- The first-projection kernel of `ℤ ⋈^φ (2)` is nonzero, witnessed by `(0, 2)`. -/
private theorem ker_amalgamationFstMap_intZModSix_ne_bot :
    LinearMap.ker
      (amalgamationFstMap intToZModSixSemilinear (Ideal.span {(2 : ZMod 6)})) ≠ ⊥ := by
  intro hbot
  have h2 : (2 : ZMod 6) ∈ Ideal.span {(2 : ZMod 6)} • (⊤ : Submodule (ZMod 6) (ZMod 6)) := by
    have hmem2 : (2 : ZMod 6) ∈ Ideal.span {(2 : ZMod 6)} :=
      Ideal.subset_span (Set.mem_singleton (2 : ZMod 6))
    simpa only [smul_eq_mul, mul_one] using
      Submodule.smul_mem_smul hmem2 (Submodule.mem_top (x := (1 : ZMod 6)))
  let w := amalgamationMk intToZModSixSemilinear (Ideal.span {(2 : ZMod 6)}) 0 (2 : ZMod 6) h2
  have hw_ker : w ∈ LinearMap.ker
      (amalgamationFstMap intToZModSixSemilinear (Ideal.span {(2 : ZMod 6)})) := by
    rw [LinearMap.mem_ker, amalgamationFstMap_apply]
    rfl
  rw [hbot, Submodule.mem_bot] at hw_ker
  have hw2 : (2 : ZMod 6) = 0 := congrArg (·.1.2) hw_ker
  exact absurd hw2 (by decide)

/-- The second-projection kernel of `ℤ ⋈^φ (2)` is also nonzero, witnessed by `(2, 0)`. -/
private theorem ker_amalgamationSndMap_intZModSix_ne_bot :
    LinearMap.ker
      (amalgamationSndMap intToZModSixSemilinear (Ideal.span {(2 : ZMod 6)})) ≠ ⊥ := by
  intro hbot
  have hm2 : (0 : ZMod 6) - intToZModSixSemilinear 2 ∈
      Ideal.span {(2 : ZMod 6)} • (⊤ : Submodule (ZMod 6) (ZMod 6)) := by
    have hmem : (-2 : ZMod 6) ∈ Ideal.span {(2 : ZMod 6)} :=
      (Ideal.span {(2 : ZMod 6)}).neg_mem (Ideal.subset_span (Set.mem_singleton (2 : ZMod 6)))
    have hEq : (0 : ZMod 6) - intToZModSixSemilinear 2 = (-2 : ZMod 6) • (1 : ZMod 6) := by
      simp [intToZModSixSemilinear_apply]
    rw [hEq]
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  let w : amalgamatedModule intToZModSixSemilinear (Ideal.span {(2 : ZMod 6)}) := ⟨(2, 0), hm2⟩
  have hw_ker : w ∈ LinearMap.ker
      (amalgamationSndMap intToZModSixSemilinear (Ideal.span {(2 : ZMod 6)})) := by
    rw [LinearMap.mem_ker]
    exact Subtype.ext rfl
  rw [hbot, Submodule.mem_bot] at hw_ker
  have hw1 : (2 : ℤ) = 0 := congrArg (·.1.1) hw_ker
  omega

end ConcreteWitnesses

end PaperLib.Module

namespace PaperLib.Submodule

section ConcreteWitnesses

/-- In the duplicated `ℤ`-module `PaperLib.Module.duplication ℤ (Ideal.span {(2 : ℤ)})`, the left
and right duplicated submodules associated to `Ideal.span {(3 : ℤ)}` are distinct, witnessed by
`(3, 1)`. -/
private theorem duplicationLeft_ne_duplicationRight_int :
    duplicationLeft (Ideal.span {(2 : ℤ)}) (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) ≠
      duplicationRight (Ideal.span {(2 : ℤ)}) (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) := by
  intro hEq
  have hm2 : (1 : ℤ) - 3 ∈ Ideal.span {(2 : ℤ)} • (⊤ : Submodule ℤ ℤ) := by
    have hmem : (-2 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
      (Ideal.span {(2 : ℤ)}).neg_mem (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
    have hEq2 : (1 : ℤ) - 3 = (-2 : ℤ) • (1 : ℤ) := by simp
    rw [hEq2]
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  let p : Module.duplication ℤ (Ideal.span {(2 : ℤ)}) := ⟨(3, 1), hm2⟩
  have hpL : p ∈ duplicationLeft (Ideal.span {(2 : ℤ)}) (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) := by
    rw [mem_duplicationLeft_iff]
    exact Ideal.subset_span (Set.mem_singleton (3 : ℤ))
  rw [hEq, mem_duplicationRight_iff, Ideal.mem_span_singleton] at hpL
  obtain ⟨k, hk⟩ := hpL
  change (1 : ℤ) = 3 * k at hk
  omega

end ConcreteWitnesses

end PaperLib.Submodule
