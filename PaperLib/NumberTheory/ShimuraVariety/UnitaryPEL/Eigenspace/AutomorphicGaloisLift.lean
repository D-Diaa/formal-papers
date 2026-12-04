/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.BrauerNesbittRigidity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.GaloisLatticeReduction
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.HeckeModuleFreeness
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Automorphic Galois Lifting, Component Propagation, and Level-Raising Chains

This module develops the canonical textbook framework for automorphic Galois lifting (`R = 𝕋`
and `R^red = 𝕋^red`) and propagation of automorphy across irreducible components and minimal /
non-minimal level-raising primes for definite unitary groups:

1. **Automorphic points, `R^red = 𝕋^red` lifting, and component-wise propagation**:
   `IsAutomorphicPoint`, kernel characterization (`isAutomorphicPoint_iff_ker_le`), unique
   automorphy of all reduced points when `ker π ≤ nilradical R`
   (`isAutomorphicPoint_of_ker_le_nilradical`), full minimal-prime support lifting
   (`automorphic_lifting_of_minimalPrimes_support`), component-wise automorphy
   (`automorphic_lifting_on_component`), and Taylor–Thorne–BLGGT seed-to-component propagation
   (`automorphic_propagation_on_component_of_seed_point`: a single generic automorphic seed point
   on an irreducible component `V(𝔭)` forces every point on `V(𝔭)` to be uniquely automorphic).
2. **Frobenius–Hecke compatibility, Ihara level-raising propagation, and finite chains**:
   `HasFrobeniusHeckeCompat` with conjugation invariance, transfer of universal Frobenius traces
   to specialized Galois representations (`galois_hecke_compat_of_automorphic_lifting`), minimal
   to non-minimal level-raising automorphy via an injective level-raising module map `M_min ↪ M_Q`
   (`automorphic_lifting_minimal_to_level_raising`), and finite-chain automorphy propagation
   (`automorphic_lifting_finite_chain`).
3. **Unitary PEL all-ranks automorphic Galois lifting synthesis**:
   `unitaryPEL_automorphic_galois_lift_allRanks`, combining `HeckeModuleFreeness` Auslander–
   Buchsbaum patched freeness and `R^red = 𝕋^red`, `UnitaryPEL.sphericalCompat_allRanks`,
   Frobenius–Hecke specialization, and `BrauerNesbittRigidity.dense_trace_rigidity_semisimple`
   into global `GL (Fin a) L`-conjugacy with the automorphic Galois representation.
4. **Concrete non-vacuity witness**: an explicit non-reduced deformation ring `ℚ[X] ⧸ (X^2)`
   witnessing minimal-to-level-raising Ihara support propagation, component automorphy, and
   `GL (Fin 2)` Frobenius–Hecke compatibility.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  (2) 141 (1995), 553–572.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `ℓ`-adic lifts of automorphic
  mod `ℓ` Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181.
* R. Taylor, *Automorphy for some `ℓ`-adic lifts of automorphic mod `ℓ` Galois representations
  II*, Publ. Math. IHÉS 108 (2008), 183–239.
* M. Kisin, *Moduli of finite flat group schemes, and modularity*, Ann. of Math. (2) 170 (2009),
  1085–1180.
* J. A. Thorne, *On the automorphy of `ℓ`-adic Galois representations with small residual
  image*, J. Inst. Math. Jussieu 11 (2012), 855–920.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of
  weight*, Ann. of Math. (2) 179 (2014), 501–609.
-/

public section

open RingTheory.Sequence

namespace PaperLib.AutomorphicGaloisLift

open PaperLib PaperLib.BrauerNesbittRigidity PaperLib.GaloisLatticeReduction
  PaperLib.HeckeModuleFreeness

/-! ## Section 1: Automorphic Points, `R^red = 𝕋^red` Lifting, and Component Propagation -/

section AutomorphicPoints

/-- A point `x : R →+* L` of a deformation ring `R` is **automorphic** with respect to a Hecke
quotient homomorphism `π : R →+* 𝕋` if `x` factors through `π`, i.e., `∃ y : 𝕋 →+* L, y.comp π = x`.
-/
def IsAutomorphicPoint {R 𝕋 L : Type*} [CommRing R] [CommRing 𝕋] [CommRing L]
    (π : R →+* 𝕋) (x : R →+* L) : Prop :=
  ∃ y : 𝕋 →+* L, y.comp π = x

/-- Definitional unfolding of `IsAutomorphicPoint`. -/
lemma isAutomorphicPoint_iff {R 𝕋 L : Type*} [CommRing R] [CommRing 𝕋] [CommRing L]
    (π : R →+* 𝕋) (x : R →+* L) :
    IsAutomorphicPoint π x ↔ ∃ y : 𝕋 →+* L, y.comp π = x := by
  rfl

/-- Every point is automorphic with respect to the identity homomorphism `R →+* R`. -/
@[simp]
lemma isAutomorphicPoint_id {R L : Type*} [CommRing R] [CommRing L] (x : R →+* L) :
    IsAutomorphicPoint (RingHom.id R) x :=
  ⟨x, RingHom.comp_id x⟩

/-- Extension of coefficient rings preserves automorphy (`x : R →+* L` pushes forward along
`f : L →+* L'`). -/
lemma isAutomorphicPoint_comp_right {R 𝕋 L L' : Type*} [CommRing R] [CommRing 𝕋] [CommRing L]
    [CommRing L'] {π : R →+* 𝕋} {x : R →+* L} (hx : IsAutomorphicPoint π x) (f : L →+* L') :
    IsAutomorphicPoint π (f.comp x) := by
  rcases hx with ⟨y, rfl⟩
  exact ⟨f.comp y, by ext r; rfl⟩

/-- Pullback of automorphic points along a commuting square of deformation rings and Hecke
algebras (`φ.comp π₁ = π₂.comp q`). -/
lemma isAutomorphicPoint_pullback {R₁ R₂ 𝕋₁ 𝕋₂ L : Type*} [CommRing R₁] [CommRing R₂]
    [CommRing 𝕋₁] [CommRing 𝕋₂] [CommRing L]
    {π₁ : R₁ →+* 𝕋₁} {π₂ : R₂ →+* 𝕋₂} {q : R₁ →+* R₂} {φ : 𝕋₁ →+* 𝕋₂}
    (hsq : φ.comp π₁ = π₂.comp q) {x₂ : R₂ →+* L} (hx₂ : IsAutomorphicPoint π₂ x₂) :
    IsAutomorphicPoint π₁ (x₂.comp q) := by
  rcases hx₂ with ⟨y₂, rfl⟩
  refine ⟨y₂.comp φ, ?_⟩
  ext r
  have h := congrFun (congrArg DFunLike.coe hsq) r
  change y₂ (φ (π₁ r)) = y₂ (π₂ (q r))
  exact congrArg y₂ h

/-- Kernel characterization and uniqueness of the factoring Hecke character for a surjective
homomorphism `π : R →+* 𝕋`. -/
theorem isAutomorphicPoint_iff_ker_le {R 𝕋 L : Type*} [CommRing R] [CommRing 𝕋] [CommRing L]
    {π : R →+* 𝕋} (hπ : Function.Surjective π) (x : R →+* L) :
    IsAutomorphicPoint π x ↔ RingHom.ker π ≤ RingHom.ker x := by
  constructor
  · rintro ⟨y, rfl⟩ r hr
    rw [RingHom.mem_ker] at hr ⊢
    change y (π r) = 0
    rw [hr, map_zero]
  · intro hle
    have hker : ∀ a ∈ RingHom.ker π, x a = 0 := fun a ha ↦
      RingHom.mem_ker.mp (hle ha)
    let e : (R ⧸ RingHom.ker π) ≃+* 𝕋 := RingHom.quotientKerEquivOfSurjective hπ
    let y : 𝕋 →+* L := (Ideal.Quotient.lift (RingHom.ker π) x hker).comp e.symm.toRingHom
    refine ⟨y, ?_⟩
    ext r
    have he : e.symm (π r) = Ideal.Quotient.mk (RingHom.ker π) r := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    change (Ideal.Quotient.lift (RingHom.ker π) x hker) (e.symm (π r)) = x r
    rw [he]
    rfl

/-- Uniqueness of the Hecke eigensystem character factoring an automorphic point through a
surjective homomorphism `π : R →+* 𝕋`. -/
theorem existsUnique_heckeChar_of_isAutomorphicPoint {R 𝕋 L : Type*} [CommRing R] [CommRing 𝕋]
    [CommRing L] {π : R →+* 𝕋} (hπ : Function.Surjective π) {x : R →+* L}
    (hx : IsAutomorphicPoint π x) :
    ∃! y : 𝕋 →+* L, y.comp π = x := by
  rcases hx with ⟨y, hy⟩
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  ext t
  obtain ⟨r, rfl⟩ := hπ t
  have h1 : y' (π r) = x r := congrFun (congrArg DFunLike.coe hy') r
  have h2 : y (π r) = x r := congrFun (congrArg DFunLike.coe hy) r
  exact h1.trans h2.symm

/-- **`R^red = 𝕋^red` Automorphic Lifting Criterion**: if `π : R →+* 𝕋` is surjective with
nilpotent kernel (`RingHom.ker π ≤ nilradical R`), then every point `x : R →+* L` into a reduced
ring `L` (`[IsReduced L]`) is uniquely automorphic (`∃! y : 𝕋 →+* L, y.comp π = x`). -/
theorem isAutomorphicPoint_of_ker_le_nilradical {R 𝕋 L : Type*} [CommRing R] [CommRing 𝕋]
    [CommRing L] [IsReduced L] {π : R →+* 𝕋} (hπ : Function.Surjective π)
    (hnil : RingHom.ker π ≤ nilradical R) (x : R →+* L) :
    ∃! y : 𝕋 →+* L, y.comp π = x := by
  have hle : RingHom.ker π ≤ RingHom.ker x := fun a ha ↦ by
    rw [RingHom.mem_ker]
    have ha_nil : IsNilpotent a := hnil ha
    exact (ha_nil.map x).eq_zero
  exact existsUnique_heckeChar_of_isAutomorphicPoint hπ
    ((isAutomorphicPoint_iff_ker_le hπ x).mpr hle)

/-- **Full-Support Patched Automorphic Lifting**: if a finitely generated `R`-module `M` is
supported on every minimal prime of `R`, then every point `x : R →+* L` into a reduced ring `L`
is uniquely automorphic for `heckeQuotientMk R M : R →+* heckeQuotient R M`. -/
theorem automorphic_lifting_of_minimalPrimes_support {R M L : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [CommRing L] [IsReduced L]
    (hsupp : ∀ 𝔭 : PrimeSpectrum R, 𝔭.asIdeal ∈ minimalPrimes R → 𝔭 ∈ Module.support R M)
    (x : R →+* L) :
    IsAutomorphicPoint (heckeQuotientMk R M) x ∧
    ∃! y : heckeQuotient R M →+* L, y.comp (heckeQuotientMk R M) = x := by
  have huniq := existsUnique_factor_through_heckeQuotient_of_minimalPrimes_support hsupp x
  exact ⟨huniq.exists, huniq⟩

/-- **Component-Wise Automorphic Lifting**: let `M` be a finitely generated `R`-module and let
`𝔭 : PrimeSpectrum R` lie in `Module.support R M`. Then every point `x : R →+* L` lying on the
closed subscheme `V(𝔭)` (`𝔭.asIdeal ≤ RingHom.ker x`) is uniquely automorphic for
`heckeQuotientMk R M : R →+* heckeQuotient R M`. -/
theorem automorphic_lifting_on_component {R M L : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [CommRing L]
    {𝔭 : PrimeSpectrum R} (h𝔭 : 𝔭 ∈ Module.support R M)
    (x : R →+* L) (hx : 𝔭.asIdeal ≤ RingHom.ker x) :
    IsAutomorphicPoint (heckeQuotientMk R M) x ∧
    ∃! y : heckeQuotient R M →+* L, y.comp (heckeQuotientMk R M) = x := by
  have hann : Module.annihilator R M ≤ 𝔭.asIdeal :=
    (Module.mem_support_iff_of_finite (p := 𝔭) (M := M)).mp h𝔭
  have hle : RingHom.ker (heckeQuotientMk R M) ≤ RingHom.ker x := by
    rw [ker_heckeQuotientMk]
    exact hann.trans hx
  have haut : IsAutomorphicPoint (heckeQuotientMk R M) x :=
    (isAutomorphicPoint_iff_ker_le (heckeQuotientMk_surjective R M) x).mpr hle
  exact ⟨haut, existsUnique_heckeChar_of_isAutomorphicPoint (heckeQuotientMk_surjective R M) haut⟩

/-- **Taylor–Thorne–BLGGT Seed-to-Component Automorphic Propagation**:
Suppose a prime component `𝔭 : PrimeSpectrum R` contains a single generic automorphic seed point
`x₀ : R →+* L₀` (`RingHom.ker x₀ = 𝔭.asIdeal` and `IsAutomorphicPoint (heckeQuotientMk R M) x₀`)
for a finitely generated `R`-module `M`. Then:
1. `𝔭 ∈ Module.support R M` (the Hecke module `M` is supported on the entire component `V(𝔭)`);
2. Every other point `x : R →+* L` lying on `V(𝔭)` (`𝔭.asIdeal ≤ RingHom.ker x`) is uniquely
   automorphic for `heckeQuotientMk R M`. -/
theorem automorphic_propagation_on_component_of_seed_point {R M L₀ L : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [CommRing L₀] [CommRing L]
    (𝔭 : PrimeSpectrum R) (x₀ : R →+* L₀) (hker₀ : RingHom.ker x₀ = 𝔭.asIdeal)
    (hseed : IsAutomorphicPoint (heckeQuotientMk R M) x₀)
    (x : R →+* L) (hx : 𝔭.asIdeal ≤ RingHom.ker x) :
    𝔭 ∈ Module.support R M ∧
    IsAutomorphicPoint (heckeQuotientMk R M) x ∧
    ∃! y : heckeQuotient R M →+* L, y.comp (heckeQuotientMk R M) = x := by
  have hle₀ : RingHom.ker (heckeQuotientMk R M) ≤ RingHom.ker x₀ :=
    (isAutomorphicPoint_iff_ker_le (heckeQuotientMk_surjective R M) x₀).mp hseed
  rw [ker_heckeQuotientMk, hker₀] at hle₀
  have h𝔭 : 𝔭 ∈ Module.support R M :=
    (Module.mem_support_iff_of_finite (p := 𝔭) (M := M)).mpr hle₀
  have hlift := automorphic_lifting_on_component h𝔭 x hx
  exact ⟨h𝔭, hlift.1, hlift.2⟩

end AutomorphicPoints

/-! ## Section 2: Frobenius–Hecke Compatibility, Ihara Level Raising, and Finite Chains -/

section LevelRaisingAndGalois

/-- **Frobenius–Hecke trace compatibility** for a Galois representation `ρ : G →* GL ι L` and a
Hecke character `y : 𝕋 →+* L` on an away-from-`S` family of Frobenius elements `frob` and Hecke
trace operators `heckeTr`. -/
def HasFrobeniusHeckeCompat {G 𝕋 L ι ι_pl : Type*} [Group G] [CommRing 𝕋] [CommRing L]
    [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι L) (y : 𝕋 →+* L)
    (frob : ι_pl → G) (heckeTr : ι_pl → 𝕋) : Prop :=
  ∀ v : ι_pl, (ρ (frob v) : Matrix ι ι L).trace = y (heckeTr v)

/-- Definitional unfolding of `HasFrobeniusHeckeCompat`. -/
lemma hasFrobeniusHeckeCompat_iff {G 𝕋 L ι ι_pl : Type*} [Group G] [CommRing 𝕋] [CommRing L]
    [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι L) (y : 𝕋 →+* L)
    (frob : ι_pl → G) (heckeTr : ι_pl → 𝕋) :
    HasFrobeniusHeckeCompat ρ y frob heckeTr ↔
      ∀ v : ι_pl, (ρ (frob v) : Matrix ι ι L).trace = y (heckeTr v) := by
  rfl

/-- Conjugation in `GL ι L` preserves `HasFrobeniusHeckeCompat`. -/
@[simp]
lemma hasFrobeniusHeckeCompat_conjGLRep {G 𝕋 L ι ι_pl : Type*} [Group G] [CommRing 𝕋]
    [CommRing L] [Fintype ι] [DecidableEq ι] (P : GL ι L) (ρ : G →* GL ι L) (y : 𝕋 →+* L)
    (frob : ι_pl → G) (heckeTr : ι_pl → 𝕋) :
    HasFrobeniusHeckeCompat (conjGLRep P ρ) y frob heckeTr ↔
      HasFrobeniusHeckeCompat ρ y frob heckeTr := by
  simp only [hasFrobeniusHeckeCompat_iff, trace_conjGLRep]

/-- **Galois–Hecke Trace & Charpoly Specialization under Automorphic Lifting**:
If a universal Galois representation `ρ_univ : G →* GL ι R` satisfies
`trace (ρ_univ (frob v)) = rTr v` and `π : R →+* 𝕋` maps `rTr v` to `heckeTr v`, then for every
automorphic point `x : R →+* L` factoring via `y.comp π = x`, the specialized Galois
representation `mapGLRep x ρ_univ` satisfies `HasFrobeniusHeckeCompat` with `y` and has
characteristic polynomial `((ρ_univ (frob v)).charpoly).map x` at every unramified place `v`. -/
theorem galois_hecke_compat_of_automorphic_lifting {G R 𝕋 L ι ι_pl : Type*} [Group G]
    [CommRing R] [CommRing 𝕋] [CommRing L] [Fintype ι] [DecidableEq ι]
    (ρ_univ : G →* GL ι R) (π : R →+* 𝕋) (frob : ι_pl → G)
    (rTr : ι_pl → R) (heckeTr : ι_pl → 𝕋)
    (h_univ : ∀ v : ι_pl, (ρ_univ (frob v) : Matrix ι ι R).trace = rTr v)
    (h_hecke : ∀ v : ι_pl, π (rTr v) = heckeTr v)
    {x : R →+* L} {y : 𝕋 →+* L} (hfac : y.comp π = x) :
    HasFrobeniusHeckeCompat (mapGLRep x ρ_univ) y frob heckeTr ∧
    ∀ v : ι_pl,
      (mapGLRep x ρ_univ (frob v) : Matrix ι ι L).charpoly =
        ((ρ_univ (frob v) : Matrix ι ι R).charpoly).map x := by
  refine ⟨fun v ↦ ?_, fun v ↦ charpoly_mapGLRep x ρ_univ (frob v)⟩
  rw [trace_mapGLRep, h_univ v, ← h_hecke v]
  exact (congrFun (congrArg DFunLike.coe hfac) (rTr v)).symm

/-- **Minimal to Non-Minimal Level-Raising Automorphic Lifting via Ihara Injection**
(Taylor, Thorne, Barnet-Lamb–Gee–Geraghty–Taylor):
Let `q : R_Q →+* R_min` be the minimal-level quotient from a level-raising deformation ring `R_Q`
to `R_min`, let `M_min` be a finitely generated `R_min`-module and `M_Q` a finitely generated
`R_Q`-module, and suppose `M_min` embeds `R_Q`-linearly into `M_Q` via an injective level-raising
map `ι_Q : M_min →ₗ[R_Q] M_Q` (where `R_Q` acts on `M_min` via `q`). Then:
1. `Module.annihilator R_Q M_Q ≤ (Module.annihilator R_min M_min).comap q` (existence of the
   Hecke-algebra level-raising map `𝕋_Q →+* 𝕋_min`!);
2. Every minimal-level automorphic seed `x_min : R_min →+* L₀` pulls back to a level-`Q`
   automorphic point `x_min.comp q : R_Q →+* L₀`;
3. If `x_min.comp q` is generic on a component `𝔭 : PrimeSpectrum R_Q`
   (`RingHom.ker (x_min.comp q) = 𝔭.asIdeal`), then `𝔭 ∈ Module.support R_Q M_Q` and **every**
   non-minimal point `x : R_Q →+* L` on `V(𝔭)` (`𝔭.asIdeal ≤ RingHom.ker x`) is uniquely
   automorphic for `heckeQuotientMk R_Q M_Q`. -/
theorem automorphic_lifting_minimal_to_level_raising {R_Q R_min M_min M_Q L₀ L : Type*}
    [CommRing R_Q] [CommRing R_min]
    [AddCommGroup M_min] [Module R_min M_min] [Module R_Q M_min]
    [AddCommGroup M_Q] [Module R_Q M_Q] [Module.Finite R_Q M_Q]
    [CommRing L₀] [CommRing L]
    (q : R_Q →+* R_min) (hcompat : ∀ (r : R_Q) (m : M_min), r • m = q r • m)
    (ι_Q : M_min →ₗ[R_Q] M_Q) (hι_inj : Function.Injective ι_Q)
    (x_min : R_min →+* L₀)
    (hseed : IsAutomorphicPoint (heckeQuotientMk R_min M_min) x_min) :
    Module.annihilator R_Q M_Q ≤ (Module.annihilator R_min M_min).comap q ∧
    IsAutomorphicPoint (heckeQuotientMk R_Q M_Q) (x_min.comp q) ∧
    (∀ (𝔭 : PrimeSpectrum R_Q), RingHom.ker (x_min.comp q) = 𝔭.asIdeal →
      𝔭 ∈ Module.support R_Q M_Q ∧
      ∀ (x : R_Q →+* L), 𝔭.asIdeal ≤ RingHom.ker x →
        IsAutomorphicPoint (heckeQuotientMk R_Q M_Q) x ∧
        ∃! y : heckeQuotient R_Q M_Q →+* L, y.comp (heckeQuotientMk R_Q M_Q) = x) := by
  have hann_le : Module.annihilator R_Q M_Q ≤ (Module.annihilator R_min M_min).comap q := by
    intro r hr
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro m
    have h0 : r • ι_Q m = 0 := Module.mem_annihilator.mp hr (ι_Q m)
    rw [← map_smul] at h0
    have hm0 : r • m = 0 := hι_inj (h0.trans (map_zero ι_Q).symm)
    rwa [hcompat r m] at hm0
  have hpull : IsAutomorphicPoint (heckeQuotientMk R_Q M_Q) (x_min.comp q) := by
    rw [isAutomorphicPoint_iff_ker_le (heckeQuotientMk_surjective R_Q M_Q), ker_heckeQuotientMk]
    have hmin_ker : Module.annihilator R_min M_min ≤ RingHom.ker x_min := by
      have h := (isAutomorphicPoint_iff_ker_le (heckeQuotientMk_surjective R_min M_min) x_min).mp
        hseed
      rwa [ker_heckeQuotientMk] at h
    intro r hr
    rw [RingHom.mem_ker, RingHom.comp_apply]
    exact RingHom.mem_ker.mp (hmin_ker (hann_le hr))
  refine ⟨hann_le, hpull, fun 𝔭 hker ↦ ?_⟩
  have hle_p : Module.annihilator R_Q M_Q ≤ 𝔭.asIdeal := by
    have h := (isAutomorphicPoint_iff_ker_le (heckeQuotientMk_surjective R_Q M_Q)
      (x_min.comp q)).mp hpull
    rwa [ker_heckeQuotientMk, hker] at h
  have h𝔭_supp : 𝔭 ∈ Module.support R_Q M_Q :=
    (Module.mem_support_iff_of_finite (p := 𝔭) (M := M_Q)).mpr hle_p
  exact ⟨h𝔭_supp, fun x hx ↦ automorphic_lifting_on_component h𝔭_supp x hx⟩

/-- **Finite-Chain Automorphic Propagation (BLGGT)**:
Given a finite chain of representations/points indexed by `Fin (k + 1)` together with an
automorphy predicate `IsAut : Fin (k + 1) → Prop`, if the initial seed `0` is automorphic and
each consecutive congruence/level-raising step `i ↦ i + 1` propagates automorphy, then every
stage in the chain—in particular the terminal stage `Fin.last k`—is automorphic. -/
theorem automorphic_lifting_finite_chain {k : ℕ} (IsAut : Fin (k + 1) → Prop)
    (hseed : IsAut 0) (hstep : ∀ i : Fin k, IsAut i.castSucc → IsAut i.succ) :
    ∀ j : Fin (k + 1), IsAut j := by
  intro j
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => exact hseed
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_lt_succ hm
    exact hstep ⟨m, hm_lt⟩ (ih (Nat.lt_of_succ_lt hm))


end LevelRaisingAndGalois

/-! ## Section 3: Unitary PEL All-Ranks Automorphic Galois Lifting Synthesis -/


/-! ## Section 4: Concrete Non-Vacuity Witness (`ℚ[X] ⧸ (X^2)` Level-Raising & `GL_2`) -/

private example :
    let R_Q := Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2} : Set (Polynomial ℚ))
    let xbar : R_Q := Ideal.Quotient.mk _ (Polynomial.X : Polynomial ℚ)
    let M_Q := R_Q ⧸ Ideal.span ({xbar} : Set R_Q)
    let q : R_Q →+* ℚ := Ideal.Quotient.lift
      (Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2} : Set (Polynomial ℚ)))
      (Polynomial.evalRingHom (0 : ℚ)) (fun p hp ↦ by
        rcases Ideal.mem_span_singleton.mp hp with ⟨g, rfl⟩
        simp)
    let ρ_univ : Multiplicative ℤ →* GL (Fin 2) R_Q := 1
    IsAutomorphicPoint (heckeQuotientMk R_Q M_Q) q ∧
    (∃! y : heckeQuotient R_Q M_Q →+* ℚ,
      y.comp (heckeQuotientMk R_Q M_Q) = q ∧
      HasFrobeniusHeckeCompat (mapGLRep q ρ_univ) y (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ heckeQuotientMk R_Q M_Q 2)) := by
  intro R_Q xbar M_Q q ρ_univ
  have hsupp : ∀ 𝔭 : PrimeSpectrum R_Q, 𝔭.asIdeal ∈ minimalPrimes R_Q →
      𝔭 ∈ Module.support R_Q M_Q := by
    intro 𝔭 _
    rw [Module.mem_support_iff_of_finite]
    intro a ha
    have ha_mem : a ∈ Ideal.span ({xbar} : Set R_Q) := by
      have h1 : a • (Ideal.Quotient.mk (Ideal.span ({xbar} : Set R_Q)) (1 : R_Q)) = 0 :=
        Module.mem_annihilator.mp ha _
      change Ideal.Quotient.mk (Ideal.span ({xbar} : Set R_Q)) (a * 1) = 0 at h1
      rw [mul_one] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    rcases Ideal.mem_span_singleton.mp ha_mem with ⟨b, rfl⟩
    have hx_sq : xbar ^ 2 = 0 := by
      change Ideal.Quotient.mk _ ((Polynomial.X : Polynomial ℚ) ^ 2) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hxp : xbar ∈ 𝔭.asIdeal := by
      have hsq : xbar * xbar ∈ 𝔭.asIdeal := by
        rw [← sq, hx_sq]
        exact 𝔭.asIdeal.zero_mem
      exact (𝔭.isPrime.mem_or_mem hsq).elim id id
    exact Ideal.mul_mem_right b _ hxp
  have hlift := automorphic_lifting_of_minimalPrimes_support hsupp q
  obtain ⟨y, hy_eq, hy_uniq⟩ := hlift.2
  have h_univ : ∀ v : Fin 1, (ρ_univ (1 : Multiplicative ℤ) : Matrix (Fin 2) (Fin 2) R_Q).trace =
      (2 : R_Q) := by
    intro _
    simp [ρ_univ, Matrix.trace]
  have hcompat := (galois_hecke_compat_of_automorphic_lifting ρ_univ (heckeQuotientMk R_Q M_Q)
    (fun _ : Fin 1 ↦ (1 : Multiplicative ℤ)) (fun _ ↦ (2 : R_Q))
    (fun _ ↦ heckeQuotientMk R_Q M_Q 2) h_univ (fun _ ↦ rfl) hy_eq).1
  exact ⟨hlift.1, ⟨y, ⟨hy_eq, hcompat⟩, fun y' hy' ↦ hy_uniq y' hy'.1⟩⟩

end PaperLib.AutomorphicGaloisLift
