/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.DeRham

/-!
# Brieskorn Modules and Milnor Quotient Comparison

Building on the algebraic de Rham complex and Koszul division lemma from `DeRham`, we define the
Brieskorn submodules `B(f) ⊆ Z'(f) ⊆ Ω^{n + 1}` and Brieskorn modules `H'(f) ⊆ H''(f)` equipped
with compatible `Polynomial k`- and `PowerSeries k`-module structures, prove injectivity of the
canonical inclusion `H'(f) →ₗ[k[X]] H''(f)`, identify `H'(f)` with
`Ωⁿ ⧸ (df ∧ Ω^{n - 1} + dΩ^{n - 1})` under weak regularity, and establish the `k[X]`-linear
isomorphism `(H''(f) ⧸ H'(f)) ≃ₗ[k[X]] (O ⧸ J_δ(f))` together with equality of `k`-module lengths.

## Main declarations

- `Brieskorn.brieskornB`, `Brieskorn.brieskornZPrime`, `Brieskorn.BrieskornHPrime`,
  `Brieskorn.BrieskornHDoublePrime`, `Brieskorn.brieskornIncl`, `Brieskorn.brieskornIncl_injective`
- `Brieskorn.brieskornHPrimeEquivQuotKernel`, `Brieskorn.brieskornQuotEquivTopQuot`,
  `Brieskorn.topQuotEquivMilnor`, `Brieskorn.brieskornQuotEquivMilnor`,
  `Brieskorn.length_brieskornQuot_eq`, `Brieskorn.cubicWitness_brieskornQuot_nontrivial`
-/

@[expose] public section

open scoped BigOperators Polynomial
open CliffordAlgebra

namespace Brieskorn

/-! ### 1. Brieskorn Modules `H'(f) ⊆ H''(f)` -/

section BrieskornModules

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}

/-- The `k`-submodule `B(f) ⊆ Ω^{n + 1}` (`⊥` at `n = 0`, `df ∧ d(Ω^{n - 1})` at `n ≥ 1`). -/
noncomputable def brieskornB (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Submodule k (⋀[O]^(n + 1) (Fin (n + 1) → O)) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range (((dfWedge δ f (m + 1)).restrictScalars k).comp (deRhamDiffPow δ m))

/-- In dimension `n = 0`, the Brieskorn submodule `brieskornB δ f` is `⊥`. -/
@[simp, grind =]
theorem brieskornB_zero (δ : Fin 1 → Derivation k O O) (f : O) : brieskornB δ f = ⊥ := rfl

/-- Membership characterization of `brieskornB δ f` in dimension `m + 1`. -/
theorem mem_brieskornB_succ_iff {m : ℕ} (δ : Fin (m + 2) → Derivation k O O) (f : O)
    (ω : ⋀[O]^(m + 2) (Fin (m + 2) → O)) : ω ∈ brieskornB δ f ↔
      ∃ β : ⋀[O]^m (Fin (m + 2) → O), df δ f * deRhamDiff δ β.1 = ω.1 := by
  simp [brieskornB, Subtype.ext_iff]

/-- The `k`-submodule `Z'(f) = df ∧ Ωⁿ ⊆ Ω^{n + 1}`. -/
noncomputable def brieskornZPrime (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Submodule k (⋀[O]^(n + 1) (Fin (n + 1) → O)) :=
  (LinearMap.range (dfWedge δ f n)).restrictScalars k

/-- Membership characterization of `brieskornZPrime δ f`. -/
theorem mem_brieskornZPrime_iff (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    ω ∈ brieskornZPrime δ f ↔ ∃ η : ⋀[O]^n (Fin (n + 1) → O), dfWedge δ f n η = ω := Iff.rfl

/-- The Brieskorn submodule `brieskornB δ f` is contained in `brieskornZPrime δ f`. -/
theorem brieskornB_le_brieskornZPrime (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    brieskornB δ f ≤ brieskornZPrime δ f := by
  cases n with
  | zero => exact bot_le
  | succ _ => exact LinearMap.range_comp_le_range _ _

/-- Stability of `brieskornB δ f` under scalar multiplication by `Polynomial.aeval f P`. -/
theorem aeval_smul_mem_brieskornB (δ : Fin (n + 1) → Derivation k O O) (f : O) (P : k[X])
    {ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)} (hω : ω ∈ brieskornB δ f) :
    Polynomial.aeval f P • ω ∈ brieskornB δ f := by
  cases n with
  | zero => rw [brieskornB_zero, Submodule.mem_bot] at hω ⊢; rw [hω, smul_zero]
  | succ _ =>
    rw [mem_brieskornB_succ_iff] at hω ⊢; obtain ⟨β, hβ⟩ := hω
    refine ⟨Polynomial.aeval f P • β, ?_⟩
    rw [Submodule.coe_smul, Submodule.coe_smul, deRhamDiff_smul,
      df_def δ (Polynomial.aeval f P), deRhamDiff_aeval, mul_add, smul_mul_assoc,
      mul_smul_comm, ← mul_assoc, df_mul_df, zero_mul, smul_zero, zero_add, mul_smul_comm, hβ]

/-- Stability of `brieskornZPrime δ f` under scalar multiplication by `Polynomial.aeval f P`. -/
theorem aeval_smul_mem_brieskornZPrime (δ : Fin (n + 1) → Derivation k O O) (f : O) (P : k[X])
    {ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)} (hω : ω ∈ brieskornZPrime δ f) :
    Polynomial.aeval f P • ω ∈ brieskornZPrime δ f := by
  obtain ⟨η, rfl⟩ := hω; exact ⟨Polynomial.aeval f P • η, map_smul (dfWedge δ f n) _ η⟩

/-- Instance-reducible `Module R (M ⧸ p)` induced by `φ : R →+* O` preserving `p`. -/
@[instance_reducible]
noncomputable def quotModuleOfRingHom {R M : Type*} [CommRing R] [AddCommGroup M] [Module k M]
    [Module O M] [IsScalarTower k O M] (p : Submodule k M) (φ : R →+* O)
    (hφ : ∀ (r : R) {x : M}, x ∈ p → φ r • x ∈ p) : Module R (M ⧸ p) where
  smul r q := Submodule.mapQ p p ((LinearMap.lsmul O M (φ r)).restrictScalars k)
    (fun _ hx ↦ hφ r hx) q
  one_smul q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective p q
    change p.mkQ (φ 1 • x) = p.mkQ x; rw [map_one, one_smul]
  mul_smul r s q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective p q
    change p.mkQ (φ (r * s) • x) = p.mkQ (φ r • (φ s • x)); rw [map_mul, mul_smul]
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul r s q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective p q
    change p.mkQ (φ (r + s) • x) = p.mkQ (φ r • x) + p.mkQ (φ s • x)
    rw [map_add, add_smul, map_add]
  zero_smul q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective p q
    change p.mkQ (φ 0 • x) = 0; rw [map_zero, zero_smul, map_zero]

/-- The upper Brieskorn module `H''(f) = Ω^{n + 1} ⧸ B(f)`. -/
@[ext] structure BrieskornHDoublePrime (δ : Fin (n + 1) → Derivation k O O) (f : O) where
  /-- The underlying quotient class in `Ω^{n + 1} ⧸ B(f)`. -/
  val : ⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ brieskornB δ f

/-- Equivalence between `BrieskornHDoublePrime δ f` and `Ω^{n + 1} ⧸ B(f)`. -/
def equivHDoublePrime (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    BrieskornHDoublePrime δ f ≃ (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ brieskornB δ f) :=
  ⟨fun x ↦ x.val, fun q ↦ ⟨q⟩, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `equivHDoublePrime δ f` on an element of `BrieskornHDoublePrime δ f`. -/
@[simp, grind =] theorem equivHDoublePrime_apply (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (x : BrieskornHDoublePrime δ f) : equivHDoublePrime δ f x = x.val := rfl

/-- Evaluation of `(equivHDoublePrime δ f).symm` on a quotient class in `Ω^{n + 1} ⧸ B(f)`. -/
@[simp, grind =] theorem equivHDoublePrime_symm_apply (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (q : ⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ brieskornB δ f) :
    (equivHDoublePrime δ f).symm q = ⟨q⟩ := rfl

/-- Additive group structure on `BrieskornHDoublePrime δ f`. -/
noncomputable scoped instance instAddCommGroupBrieskornHDoublePrime
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : AddCommGroup (BrieskornHDoublePrime δ f) :=
  (equivHDoublePrime δ f).addCommGroup

/-- `k`-module structure on `BrieskornHDoublePrime δ f`. -/
noncomputable scoped instance instModuleKBrieskornHDoublePrime
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k (BrieskornHDoublePrime δ f) :=
  (equivHDoublePrime δ f).addEquiv.module k

/-- The canonical `k`-linear quotient projection `Ω^{n + 1} →ₗ[k] H''(f)`. -/
noncomputable def mkHDoublePrime (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    ⋀[O]^(n + 1) (Fin (n + 1) → O) →ₗ[k] BrieskornHDoublePrime δ f where
  toFun ω := ⟨(brieskornB δ f).mkQ ω⟩
  map_add' x y := BrieskornHDoublePrime.ext (map_add _ x y)
  map_smul' c x := BrieskornHDoublePrime.ext (map_smul _ c x)

/-- The canonical quotient projection `mkHDoublePrime δ f : Ω^{n + 1} → BrieskornHDoublePrime δ f`
is surjective. -/
theorem mkHDoublePrime_surjective (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Function.Surjective (mkHDoublePrime δ f) := by
  rintro ⟨q⟩; obtain ⟨ω, rfl⟩ := Submodule.mkQ_surjective _ q; exact ⟨ω, rfl⟩

/-- Kernel criterion for `mkHDoublePrime δ f`: `[ω] = 0` iff `ω ∈ brieskornB δ f`. -/
@[simp, grind =] theorem mkHDoublePrime_eq_zero_iff (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) : mkHDoublePrime δ f ω = 0 ↔ ω ∈ brieskornB δ f :=
  BrieskornHDoublePrime.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)

/-- Instance-reducible `Module R (BrieskornHDoublePrime δ f)` from `φ : R →+* O`. -/
@[instance_reducible] noncomputable def hDoublePrimeModuleOfRingHom {R : Type*} [CommRing R]
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (φ : R →+* O)
    (hφ : ∀ (r : R) {ω}, ω ∈ brieskornB δ f → φ r • ω ∈ brieskornB δ f) :
    Module R (BrieskornHDoublePrime δ f) :=
  let : Module R (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ brieskornB δ f) :=
    quotModuleOfRingHom (k := k) (O := O) (brieskornB δ f) φ hφ
  (equivHDoublePrime δ f).addEquiv.module R

/-- `Polynomial k`-module structure on `BrieskornHDoublePrime δ f` via `P • [ω] = [P(f) • ω]`. -/
noncomputable scoped instance instModulePolyBrieskornHDoublePrime
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k[X] (BrieskornHDoublePrime δ f) :=
  hDoublePrimeModuleOfRingHom δ f (Polynomial.aeval f).toRingHom (aeval_smul_mem_brieskornB δ f)

/-- Action of `Polynomial k` on `mkHDoublePrime δ f ω` by evaluation at `f`. -/
@[simp, grind =]
theorem poly_smul_mkHDoublePrime (δ : Fin (n + 1) → Derivation k O O) (f : O) (P : k[X])
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    P • mkHDoublePrime δ f ω = mkHDoublePrime δ f (Polynomial.aeval f P • ω) := rfl

/-- Compatibility of `k` and `Polynomial k` scalar actions on `BrieskornHDoublePrime δ f`. -/
scoped instance instIsScalarTowerPolyBrieskornHDoublePrime
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    IsScalarTower k k[X] (BrieskornHDoublePrime δ f) where
  smul_assoc c P v := by
    obtain ⟨ω, rfl⟩ := mkHDoublePrime_surjective δ f v
    rw [poly_smul_mkHDoublePrime, poly_smul_mkHDoublePrime, AlgHom.map_smul_of_tower,
      smul_assoc, map_smul]

/-- The lower Brieskorn module `H'(f) = (df ∧ Ωⁿ) ⧸ B(f)`. -/
@[ext] structure BrieskornHPrime (δ : Fin (n + 1) → Derivation k O O) (f : O) where
  /-- The underlying quotient class in `(df ∧ Ωⁿ) ⧸ B(f)`. -/
  val : ↥(brieskornZPrime δ f) ⧸ (brieskornB δ f).comap (brieskornZPrime δ f).subtype

/-- Equivalence between `BrieskornHPrime δ f` and `Z'(f) ⧸ B(f)`. -/
def equivHPrime (δ : Fin (n + 1) → Derivation k O O) (f : O) : BrieskornHPrime δ f ≃
      (↥(brieskornZPrime δ f) ⧸ (brieskornB δ f).comap (brieskornZPrime δ f).subtype) :=
  ⟨fun x ↦ x.val, fun q ↦ ⟨q⟩, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `equivHPrime δ f` on an element of `BrieskornHPrime δ f`. -/
@[simp, grind =] theorem equivHPrime_apply (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (x : BrieskornHPrime δ f) : equivHPrime δ f x = x.val := rfl

/-- Evaluation of `(equivHPrime δ f).symm` on a quotient class in `Z'(f) ⧸ B(f)`. -/
@[simp, grind =] theorem equivHPrime_symm_apply (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (q : ↥(brieskornZPrime δ f) ⧸ (brieskornB δ f).comap (brieskornZPrime δ f).subtype) :
    (equivHPrime δ f).symm q = ⟨q⟩ := rfl

/-- Additive group structure on `BrieskornHPrime δ f`. -/
noncomputable scoped instance instAddCommGroupBrieskornHPrime
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : AddCommGroup (BrieskornHPrime δ f) :=
  (equivHPrime δ f).addCommGroup

/-- `k`-module structure on `BrieskornHPrime δ f`. -/
noncomputable scoped instance instModuleKBrieskornHPrime
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k (BrieskornHPrime δ f) :=
  (equivHPrime δ f).addEquiv.module k

/-- The canonical `k`-linear surjection `Ωⁿ →ₗ[k] H'(f)` sending `η` to `[df ∧ η]`. -/
noncomputable def mkHPrime (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    ⋀[O]^n (Fin (n + 1) → O) →ₗ[k] BrieskornHPrime δ f where
  toFun η :=
    ⟨((brieskornB δ f).comap (brieskornZPrime δ f).subtype).mkQ ⟨dfWedge δ f n η, ⟨η, rfl⟩⟩⟩
  map_add' η₁ η₂ := BrieskornHPrime.ext (by
    have hadd : (⟨dfWedge δ f n (η₁ + η₂), ⟨η₁ + η₂, rfl⟩⟩ : ↥(brieskornZPrime δ f)) =
        ⟨dfWedge δ f n η₁, ⟨η₁, rfl⟩⟩ + ⟨dfWedge δ f n η₂, ⟨η₂, rfl⟩⟩ :=
      Subtype.ext (map_add (dfWedge δ f n) η₁ η₂)
    exact congrArg ((brieskornB δ f).comap (brieskornZPrime δ f).subtype).mkQ hadd)
  map_smul' c η := BrieskornHPrime.ext (by
    have hval : dfWedge δ f n (c • η) = c • dfWedge δ f n η := by
      rw [← IsScalarTower.algebraMap_smul O c η, map_smul, IsScalarTower.algebraMap_smul]
    have hsmul : (⟨dfWedge δ f n (c • η), ⟨c • η, rfl⟩⟩ : ↥(brieskornZPrime δ f)) =
        c • ⟨dfWedge δ f n η, ⟨η, rfl⟩⟩ := Subtype.ext hval
    exact congrArg ((brieskornB δ f).comap (brieskornZPrime δ f).subtype).mkQ hsmul)

/-- The canonical quotient projection `mkHPrime δ f : Ωⁿ → BrieskornHPrime δ f` is surjective. -/
theorem mkHPrime_surjective (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Function.Surjective (mkHPrime δ f) := by rintro ⟨⟨⟨_, η, rfl⟩⟩⟩; exact ⟨η, rfl⟩

/-- Kernel criterion for `mkHPrime δ f`: `[df ∧ η] = 0` iff `df ∧ η ∈ brieskornB δ f`. -/
@[simp, grind =] theorem mkHPrime_eq_zero_iff (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (η : ⋀[O]^n (Fin (n + 1) → O)) : mkHPrime δ f η = 0 ↔ dfWedge δ f n η ∈ brieskornB δ f :=
  BrieskornHPrime.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)

/-- Instance-reducible `Module R (BrieskornHPrime δ f)` from `φ : R →+* O`. -/
@[instance_reducible] noncomputable def hPrimeModuleOfRingHom {R : Type*} [CommRing R]
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (φ : R →+* O)
    (hφ : ∀ (r : R) {ω}, ω ∈ brieskornB δ f → φ r • ω ∈ brieskornB δ f) :
    Module R (BrieskornHPrime δ f) :=
  let : Module O ↥(brieskornZPrime δ f) := (LinearMap.range (dfWedge δ f n)).module
  have : IsScalarTower k O ↥(brieskornZPrime δ f) := ⟨fun c r z ↦ Subtype.ext (smul_assoc c r z.1)⟩
  let : Module R (↥(brieskornZPrime δ f) ⧸
      (brieskornB δ f).comap (brieskornZPrime δ f).subtype) :=
    quotModuleOfRingHom (k := k) (O := O) ((brieskornB δ f).comap (brieskornZPrime δ f).subtype) φ
      (fun r _ hz ↦ hφ r hz)
  (equivHPrime δ f).addEquiv.module R

/-- `Polynomial k`-module structure on `BrieskornHPrime δ f` via `P • [df ∧ η] = [df ∧ P(f)η]`. -/
noncomputable scoped instance instModulePolyBrieskornHPrime
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k[X] (BrieskornHPrime δ f) :=
  hPrimeModuleOfRingHom δ f (Polynomial.aeval f).toRingHom (aeval_smul_mem_brieskornB δ f)

/-- Action of `Polynomial k` on `mkHPrime δ f η` by evaluation at `f`. -/
@[simp, grind =] theorem poly_smul_mkHPrime (δ : Fin (n + 1) → Derivation k O O) (f : O) (P : k[X])
    (η : ⋀[O]^n (Fin (n + 1) → O)) :
    P • mkHPrime δ f η = mkHPrime δ f (Polynomial.aeval f P • η) := by
  refine BrieskornHPrime.ext ((Submodule.Quotient.eq _).mpr ?_)
  change Polynomial.aeval f P • dfWedge δ f n η - dfWedge δ f n (Polynomial.aeval f P • η) ∈
    brieskornB δ f
  rw [map_smul, sub_self]; exact zero_mem _

/-- Compatibility of `k` and `Polynomial k` scalar actions on `BrieskornHPrime δ f`. -/
scoped instance instIsScalarTowerPolyBrieskornHPrime (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    IsScalarTower k k[X] (BrieskornHPrime δ f) where
  smul_assoc c P u := by
    obtain ⟨η, rfl⟩ := mkHPrime_surjective δ f u
    rw [poly_smul_mkHPrime, poly_smul_mkHPrime, AlgHom.map_smul_of_tower, smul_assoc, map_smul]

/-- The canonical injective `k[X]`-linear inclusion `H'(f) →ₗ[k[X]] H''(f)`. -/
noncomputable def brieskornIncl (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    BrieskornHPrime δ f →ₗ[k[X]] BrieskornHDoublePrime δ f where
  toFun u := ⟨Submodule.mapQ ((brieskornB δ f).comap (brieskornZPrime δ f).subtype)
    (brieskornB δ f) (brieskornZPrime δ f).subtype le_rfl u.val⟩
  map_add' u₁ u₂ := BrieskornHDoublePrime.ext (map_add _ u₁.val u₂.val)
  map_smul' P u := by
    obtain ⟨η, rfl⟩ := mkHPrime_surjective δ f u
    rw [RingHom.id_apply, poly_smul_mkHPrime]
    change mkHDoublePrime δ f (dfWedge δ f n (Polynomial.aeval f P • η)) =
      P • mkHDoublePrime δ f (dfWedge δ f n η)
    rw [map_smul, poly_smul_mkHDoublePrime]

/-- Action of `brieskornIncl δ f` on `mkHPrime δ f η`. -/
@[simp, grind =] theorem brieskornIncl_mkHPrime (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (η : ⋀[O]^n (Fin (n + 1) → O)) :
    brieskornIncl δ f (mkHPrime δ f η) = mkHDoublePrime δ f (dfWedge δ f n η) := rfl

/-- The inclusion `brieskornIncl : H'(f) →ₗ[k[X]] H''(f)` is injective. -/
theorem brieskornIncl_injective (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Function.Injective (brieskornIncl δ f) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu
  obtain ⟨η, rfl⟩ := mkHPrime_surjective δ f u
  rw [LinearMap.mem_ker, brieskornIncl_mkHPrime, mkHDoublePrime_eq_zero_iff] at hu
  rwa [Submodule.mem_bot, mkHPrime_eq_zero_iff]

/-- A class `mkHDoublePrime δ f ω` lies in the range of `brieskornIncl δ f` iff
`ω ∈ brieskornZPrime δ f`. -/
@[grind =] theorem mem_range_brieskornIncl_iff (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    mkHDoublePrime δ f ω ∈ LinearMap.range (brieskornIncl δ f) ↔ ω ∈ brieskornZPrime δ f := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨η, rfl⟩ := mkHPrime_surjective δ f u
    rw [eq_comm, brieskornIncl_mkHPrime, ← sub_eq_zero, ← map_sub, mkHDoublePrime_eq_zero_iff] at hu
    simpa using add_mem (brieskornB_le_brieskornZPrime δ f hu) ⟨η, rfl⟩
  · rintro ⟨η, rfl⟩; exact ⟨mkHPrime δ f η, brieskornIncl_mkHPrime δ f η⟩

end BrieskornModules

section PowerSeriesAction

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Stability of `brieskornB` under scalar multiplication by `PowerSeries.subst f g`. -/
theorem subst_smul_mem_brieskornB {f : MvPowerSeries (Fin (n + 1)) k}
    (hf : PowerSeries.HasSubst f) (g : PowerSeries k)
    {ω : ⋀[MvPowerSeries (Fin (n + 1)) k]^(n + 1) (Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k)}
    (hω : ω ∈ brieskornB (fun i ↦ MvPowerSeries.pderiv i) f) :
    PowerSeries.subst f g • ω ∈ brieskornB (fun i ↦ MvPowerSeries.pderiv i) f := by
  cases n with
  | zero => rw [brieskornB_zero, Submodule.mem_bot] at hω ⊢; rw [hω, smul_zero]
  | succ _ =>
    rw [mem_brieskornB_succ_iff] at hω ⊢; obtain ⟨β, hβ⟩ := hω
    refine ⟨PowerSeries.subst f g • β, ?_⟩
    rw [Submodule.coe_smul, Submodule.coe_smul, deRhamDiff_smul,
      df_def _ (PowerSeries.subst f g), deRhamDiff_subst hf, mul_add, smul_mul_assoc,
      mul_smul_comm, ← mul_assoc, df_mul_df, zero_mul, smul_zero, zero_add, mul_smul_comm, hβ]

/-- Ring homomorphism `PowerSeries k →+* MvPowerSeries (Fin (n + 1)) k` given by `subst f`. -/
noncomputable def substRingHom {f : MvPowerSeries (Fin (n + 1)) k}
    (hf : PowerSeries.HasSubst f) : PowerSeries k →+* MvPowerSeries (Fin (n + 1)) k where
  toFun g := PowerSeries.subst f g
  map_one' := by rw [← PowerSeries.coe_substAlgHom (R := k) hf, map_one]
  map_mul' := PowerSeries.subst_mul hf
  map_zero' := by rw [← PowerSeries.coe_substAlgHom (R := k) hf, map_zero]
  map_add' := PowerSeries.subst_add hf

private theorem subst_coe_polynomial {f : MvPowerSeries (Fin (n + 1)) k}
    (hf : PowerSeries.HasSubst f) (P : k[X]) :
    PowerSeries.subst f (P : PowerSeries k) = Polynomial.aeval f P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add, PowerSeries.subst_add hf, hp, hq, map_add]
  | monomial d c =>
    have hX : PowerSeries.subst f (PowerSeries.X : PowerSeries k) = f := by
      simpa [PowerSeries.subst_def, PowerSeries.X] using MvPowerSeries.subst_X hf.const ()
    have hmon : (Polynomial.monomial d c : k[X]) = c • Polynomial.X ^ d := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [hmon, Polynomial.coe_smul, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.subst_smul hf, PowerSeries.subst_pow hf, hX, map_smul, map_pow,
      Polynomial.aeval_X]

/-- `PowerSeries k`-module structure on `BrieskornHDoublePrime` for `[Fact (HasSubst f)]`. -/
noncomputable scoped instance instModulePowerSeriesBrieskornHDoublePrime
    (f : MvPowerSeries (Fin (n + 1)) k) [hf : Fact (PowerSeries.HasSubst f)] :
    Module (PowerSeries k) (BrieskornHDoublePrime (fun i ↦ MvPowerSeries.pderiv i) f) :=
  hDoublePrimeModuleOfRingHom (fun i ↦ MvPowerSeries.pderiv i) f
    (substRingHom hf.out) (subst_smul_mem_brieskornB hf.out)

/-- Action of `PowerSeries k` on `mkHDoublePrime _ f ω` via substitution at `f`. -/
@[simp, grind =] theorem powerSeries_smul_mkHDoublePrime (f : MvPowerSeries (Fin (n + 1)) k)
    [Fact (PowerSeries.HasSubst f)] (g : PowerSeries k)
    (ω : ⋀[MvPowerSeries (Fin (n + 1)) k]^(n + 1) (Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k)) :
    g • mkHDoublePrime (fun i ↦ MvPowerSeries.pderiv i) f ω =
      mkHDoublePrime (fun i ↦ MvPowerSeries.pderiv i) f (PowerSeries.subst f g • ω) := rfl

/-- Compatibility of `k` and `PowerSeries k` scalar actions on `BrieskornHDoublePrime`. -/
scoped instance instIsScalarTowerKPowerSeriesBrieskornHDoublePrime
    (f : MvPowerSeries (Fin (n + 1)) k) [hf : Fact (PowerSeries.HasSubst f)] :
    IsScalarTower k (PowerSeries k)
      (BrieskornHDoublePrime (fun i ↦ MvPowerSeries.pderiv i) f) where
  smul_assoc c g v := by
    obtain ⟨ω, rfl⟩ := mkHDoublePrime_surjective (fun i ↦ MvPowerSeries.pderiv i) f v
    rw [powerSeries_smul_mkHDoublePrime, powerSeries_smul_mkHDoublePrime,
      PowerSeries.subst_smul hf.out, smul_assoc, map_smul]

/-- Compatibility of `Polynomial k` and `PowerSeries k` actions on `BrieskornHDoublePrime`. -/
scoped instance instIsScalarTowerPolyPowerSeriesBrieskornHDoublePrime
    (f : MvPowerSeries (Fin (n + 1)) k) [hf : Fact (PowerSeries.HasSubst f)] :
    IsScalarTower k[X] (PowerSeries k)
      (BrieskornHDoublePrime (fun i ↦ MvPowerSeries.pderiv i) f) where
  smul_assoc P g v := by
    obtain ⟨ω, rfl⟩ := mkHDoublePrime_surjective (fun i ↦ MvPowerSeries.pderiv i) f v
    change ((P : PowerSeries k) * g) • mkHDoublePrime _ f ω = P • (g • mkHDoublePrime _ f ω)
    rw [powerSeries_smul_mkHDoublePrime, powerSeries_smul_mkHDoublePrime,
      poly_smul_mkHDoublePrime, PowerSeries.subst_mul hf.out, subst_coe_polynomial hf.out, mul_smul]

/-- `PowerSeries k`-module structure on `BrieskornHPrime` for `[Fact (HasSubst f)]`. -/
noncomputable scoped instance instModulePowerSeriesBrieskornHPrime
    (f : MvPowerSeries (Fin (n + 1)) k) [hf : Fact (PowerSeries.HasSubst f)] :
    Module (PowerSeries k) (BrieskornHPrime (fun i ↦ MvPowerSeries.pderiv i) f) :=
  hPrimeModuleOfRingHom (fun i ↦ MvPowerSeries.pderiv i) f
    (substRingHom hf.out) (subst_smul_mem_brieskornB hf.out)

/-- Action of `PowerSeries k` on `mkHPrime _ f η` via substitution at `f`. -/
@[simp, grind =] theorem powerSeries_smul_mkHPrime (f : MvPowerSeries (Fin (n + 1)) k)
    [Fact (PowerSeries.HasSubst f)] (g : PowerSeries k)
    (η : ⋀[MvPowerSeries (Fin (n + 1)) k]^n (Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k)) :
    g • mkHPrime (fun i ↦ MvPowerSeries.pderiv i) f η =
      mkHPrime (fun i ↦ MvPowerSeries.pderiv i) f (PowerSeries.subst f g • η) := by
  refine BrieskornHPrime.ext ((Submodule.Quotient.eq _).mpr ?_)
  change PowerSeries.subst f g • dfWedge (fun i ↦ MvPowerSeries.pderiv i) f n η -
    dfWedge (fun i ↦ MvPowerSeries.pderiv i) f n (PowerSeries.subst f g • η) ∈ brieskornB _ f
  rw [map_smul, sub_self]; exact zero_mem _

/-- Compatibility of `k` and `PowerSeries k` scalar actions on `BrieskornHPrime`. -/
scoped instance instIsScalarTowerKPowerSeriesBrieskornHPrime
    (f : MvPowerSeries (Fin (n + 1)) k) [hf : Fact (PowerSeries.HasSubst f)] :
    IsScalarTower k (PowerSeries k) (BrieskornHPrime (fun i ↦ MvPowerSeries.pderiv i) f) where
  smul_assoc c g u := by
    obtain ⟨η, rfl⟩ := mkHPrime_surjective (fun i ↦ MvPowerSeries.pderiv i) f u
    rw [powerSeries_smul_mkHPrime, powerSeries_smul_mkHPrime,
      PowerSeries.subst_smul hf.out, smul_assoc, map_smul]

/-- Compatibility of `Polynomial k` and `PowerSeries k` scalar actions on `BrieskornHPrime`. -/
scoped instance instIsScalarTowerPolyPowerSeriesBrieskornHPrime
    (f : MvPowerSeries (Fin (n + 1)) k) [hf : Fact (PowerSeries.HasSubst f)] :
    IsScalarTower k[X] (PowerSeries k) (BrieskornHPrime (fun i ↦ MvPowerSeries.pderiv i) f) where
  smul_assoc P g u := by
    obtain ⟨η, rfl⟩ := mkHPrime_surjective (fun i ↦ MvPowerSeries.pderiv i) f u
    change ((P : PowerSeries k) * g) • mkHPrime _ f η = P • (g • mkHPrime _ f η)
    rw [powerSeries_smul_mkHPrime, powerSeries_smul_mkHPrime, poly_smul_mkHPrime,
      PowerSeries.subst_mul hf.out, subst_coe_polynomial hf.out, mul_smul]

/-- Compatibility of `brieskornIncl` with the `PowerSeries k` scalar action. -/
@[simp, grind =] theorem brieskornIncl_powerSeries_smul (f : MvPowerSeries (Fin (n + 1)) k)
    [Fact (PowerSeries.HasSubst f)] (g : PowerSeries k)
    (u : BrieskornHPrime (fun i ↦ MvPowerSeries.pderiv i) f) :
    brieskornIncl (fun i ↦ MvPowerSeries.pderiv i) f (g • u) =
      g • brieskornIncl (fun i ↦ MvPowerSeries.pderiv i) f u := by
  let δ : Fin (n + 1) → Derivation k (MvPowerSeries (Fin (n + 1)) k)
      (MvPowerSeries (Fin (n + 1)) k) := fun i ↦ MvPowerSeries.pderiv i
  obtain ⟨η, rfl⟩ := mkHPrime_surjective δ f u
  rw [powerSeries_smul_mkHPrime, brieskornIncl_mkHPrime, brieskornIncl_mkHPrime,
    powerSeries_smul_mkHDoublePrime, map_smul]

end PowerSeriesAction

section BrieskornQuotients

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}

/-- The `k`-submodule `K_{n - 1}(f) ⊆ Ωⁿ` (`⊥` at `n = 0`,
`df ∧ Ω^{n - 1} + d(Ω^{n - 1})` at `n ≥ 1`). -/
noncomputable def brieskornKernel (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Submodule k (⋀[O]^n (Fin (n + 1) → O)) :=
  match n with
  | 0 => ⊥
  | m + 1 =>
    (LinearMap.range (dfWedge δ f m)).restrictScalars k ⊔ LinearMap.range (deRhamDiffPow δ m)

/-- In dimension `n = 0`, `brieskornKernel δ f` is `⊥`. -/
@[simp, grind =] theorem brieskornKernel_zero (δ : Fin 1 → Derivation k O O) (f : O) :
    brieskornKernel δ f = ⊥ := rfl

/-- Membership characterization of `brieskornKernel δ f` in dimension `m + 1`. -/
theorem mem_brieskornKernel_succ_iff {m : ℕ} (δ : Fin (m + 2) → Derivation k O O) (f : O)
    (η : ⋀[O]^(m + 1) (Fin (m + 2) → O)) : η ∈ brieskornKernel δ f ↔
      ∃ (α β : ⋀[O]^m (Fin (m + 2) → O)), dfWedge δ f m α + deRhamDiffPow δ m β = η := by
  rw [brieskornKernel, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩; exact ⟨α, β, rfl⟩
  · rintro ⟨α, β, rfl⟩; exact ⟨dfWedge δ f m α, ⟨α, rfl⟩, deRhamDiffPow δ m β, ⟨β, rfl⟩, rfl⟩

/-- Stability of `brieskornKernel δ f` under scalar multiplication by `Polynomial.aeval f P`. -/
theorem aeval_smul_mem_brieskornKernel (δ : Fin (n + 1) → Derivation k O O) (f : O) (P : k[X])
    {η : ⋀[O]^n (Fin (n + 1) → O)} (hη : η ∈ brieskornKernel δ f) :
    Polynomial.aeval f P • η ∈ brieskornKernel δ f := by
  cases n with
  | zero => rw [brieskornKernel_zero, Submodule.mem_bot] at hη ⊢; rw [hη, smul_zero]
  | succ _ =>
    rw [mem_brieskornKernel_succ_iff] at hη ⊢; obtain ⟨α, β, rfl⟩ := hη
    refine ⟨Polynomial.aeval f P • α - Polynomial.aeval f (Polynomial.derivative P) • β,
      Polynomial.aeval f P • β, Subtype.ext ?_⟩
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
      coe_dfWedge_apply, coe_deRhamDiffPow_apply, deRhamDiff_smul, df_def δ (Polynomial.aeval f P),
      deRhamDiff_aeval, smul_add, smul_mul_assoc]; abel

/-- `Polynomial k`-module structure on `Ωⁿ ⧸ brieskornKernel δ f`. -/
noncomputable scoped instance instModulePolyQuotBrieskornKernel
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Module k[X] (⋀[O]^n (Fin (n + 1) → O) ⧸ brieskornKernel δ f) :=
  quotModuleOfRingHom (k := k) (O := O) (brieskornKernel δ f) (Polynomial.aeval f).toRingHom
    (aeval_smul_mem_brieskornKernel δ f)

/-- Compatibility of `k` and `Polynomial k` actions on `Ωⁿ ⧸ brieskornKernel δ f`. -/
scoped instance instIsScalarTowerPolyQuotBrieskornKernel
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    IsScalarTower k k[X] (⋀[O]^n (Fin (n + 1) → O) ⧸ brieskornKernel δ f) where
  smul_assoc c P q := by
    obtain ⟨η, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.Quotient.mk (Polynomial.aeval f (c • P) • η) =
      c • Submodule.Quotient.mk (Polynomial.aeval f P • η)
    rw [AlgHom.map_smul_of_tower, smul_assoc, Submodule.Quotient.mk_smul]

/-- When `(δ₀f, …, δₙf)` is weakly `O`-regular, `η ↦ [df ∧ η]` induces a `k[X]`-linear isomorphism
`Ωⁿ ⧸ K_{n - 1}(f) ≃ₗ[k[X]] H'(f)`. -/
noncomputable def brieskornHPrimeEquivQuotKernel {δ : Fin (n + 1) → Derivation k O O} {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) :
    (⋀[O]^n (Fin (n + 1) → O) ⧸ brieskornKernel δ f) ≃ₗ[k[X]] BrieskornHPrime δ f := by
  have hker : LinearMap.ker (mkHPrime δ f) = brieskornKernel δ f := by
    ext η; rw [LinearMap.mem_ker, mkHPrime_eq_zero_iff]
    cases n with
    | zero =>
      rw [brieskornB_zero, brieskornKernel_zero, Submodule.mem_bot, Submodule.mem_bot]
      exact ⟨fun h ↦ eq_zero_of_df_mul_eq_zero hreg (by simpa using congrArg Subtype.val h),
        fun h ↦ by simp [h]⟩
    | succ m =>
      rw [mem_brieskornB_succ_iff, mem_brieskornKernel_succ_iff]; constructor
      · rintro ⟨β, hβ⟩
        have hdiv : df δ f * (η - deRhamDiffPow δ m β).1 = 0 := by
          rw [Submodule.coe_sub, mul_sub, coe_deRhamDiffPow_apply, hβ, coe_dfWedge_apply, sub_self]
        obtain ⟨α, hα⟩ := exists_df_mul_eq_of_df_mul_eq_zero hreg (by omega) le_rfl hdiv
        exact ⟨α, β, Subtype.ext (by
          rw [Submodule.coe_add, coe_dfWedge_apply, ← hα, Submodule.coe_sub, sub_add_cancel])⟩
      · rintro ⟨α, β, rfl⟩
        exact ⟨β, by rw [coe_dfWedge_apply, Submodule.coe_add, coe_dfWedge_apply,
          coe_deRhamDiffPow_apply, mul_add, ← mul_assoc, df_mul_df, zero_mul, zero_add]⟩
  let eK : (⋀[O]^n (Fin (n + 1) → O) ⧸ brieskornKernel δ f) ≃ₗ[k] BrieskornHPrime δ f :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective (mkHPrime δ f) (mkHPrime_surjective δ f))
  exact
    { toFun := eK, invFun := eK.symm, left_inv := eK.left_inv, right_inv := eK.right_inv
      map_add' := eK.map_add, map_smul' := fun P q ↦ by
        obtain ⟨η, rfl⟩ := Submodule.mkQ_surjective _ q
        exact (poly_smul_mkHPrime δ f P η).symm }

/-- Action of `brieskornHPrimeEquivQuotKernel hreg` on `Submodule.Quotient.mk η`. -/
@[simp, grind =]
theorem brieskornHPrimeEquivQuotKernel_mk {δ : Fin (n + 1) → Derivation k O O} {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    (η : ⋀[O]^n (Fin (n + 1) → O)) :
    brieskornHPrimeEquivQuotKernel hreg (Submodule.Quotient.mk η) = mkHPrime δ f η := rfl

/-- `Polynomial k`-module structure on `Ω^{n + 1} ⧸ brieskornZPrime δ f`. -/
noncomputable scoped instance instModulePolyQuotBrieskornZPrime
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Module k[X] (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ brieskornZPrime δ f) :=
  quotModuleOfRingHom (k := k) (O := O) (brieskornZPrime δ f) (Polynomial.aeval f).toRingHom
    (aeval_smul_mem_brieskornZPrime δ f)

/-- Compatibility of `k` and `Polynomial k` actions on `Ω^{n + 1} ⧸ brieskornZPrime δ f`. -/
scoped instance instIsScalarTowerPolyQuotBrieskornZPrime
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    IsScalarTower k k[X] (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ brieskornZPrime δ f) where
  smul_assoc c P q := by
    obtain ⟨ω, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.Quotient.mk (Polynomial.aeval f (c • P) • ω) =
      c • Submodule.Quotient.mk (Polynomial.aeval f P • ω)
    rw [AlgHom.map_smul_of_tower, smul_assoc, Submodule.Quotient.mk_smul]

/-- `Polynomial k`-module structure on the Milnor algebra `O ⧸ Ideal.span (range (δ · f))`. -/
noncomputable scoped instance instModulePolyMilnorQuot
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Module k[X] (O ⧸ Ideal.span (Set.range fun i ↦ δ i f)) :=
  Module.compHom (O ⧸ Ideal.span (Set.range fun i ↦ δ i f)) (Polynomial.aeval f).toRingHom

/-- Compatibility of `k` and `Polynomial k` actions on the Milnor algebra. -/
scoped instance instIsScalarTowerPolyMilnorQuot (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    IsScalarTower k k[X] (O ⧸ Ideal.span (Set.range fun i ↦ δ i f)) where
  smul_assoc c P q := by
    change Polynomial.aeval f (c • P) • q = c • (Polynomial.aeval f P • q)
    rw [AlgHom.map_smul_of_tower, smul_assoc]

/-- Canonical `k[X]`-linear isomorphism `(H''(f) ⧸ H'(f)) ≃ₗ[k[X]] Ω^{n + 1} ⧸ (df ∧ Ωⁿ)`. -/
noncomputable def brieskornQuotEquivTopQuot (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (BrieskornHDoublePrime δ f ⧸ LinearMap.range (brieskornIncl δ f)) ≃ₗ[k[X]]
      (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ brieskornZPrime δ f) := by
  let qMap : BrieskornHDoublePrime δ f →ₗ[k[X]]
      (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ brieskornZPrime δ f) :=
    { toFun := fun v ↦ Submodule.factor (brieskornB_le_brieskornZPrime δ f) v.val
      map_add' := fun v₁ v₂ ↦ map_add _ v₁.val v₂.val
      map_smul' := fun P v ↦ by obtain ⟨ω, rfl⟩ := mkHDoublePrime_surjective δ f v; rfl }
  have hsurj : Function.Surjective qMap := fun q ↦ by
    obtain ⟨ω, rfl⟩ := Submodule.mkQ_surjective (brieskornZPrime δ f) q
    exact ⟨mkHDoublePrime δ f ω, rfl⟩
  have hker : LinearMap.ker qMap = LinearMap.range (brieskornIncl δ f) := by
    ext v; obtain ⟨ω, rfl⟩ := mkHDoublePrime_surjective δ f v
    rw [LinearMap.mem_ker, mem_range_brieskornIncl_iff]
    exact Submodule.Quotient.mk_eq_zero (brieskornZPrime δ f)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective qMap hsurj)

/-- Action of `brieskornQuotEquivTopQuot δ f` on a quotient class of `mkHDoublePrime δ f ω`. -/
@[simp, grind =] theorem brieskornQuotEquivTopQuot_mk (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    brieskornQuotEquivTopQuot δ f (Submodule.Quotient.mk (mkHDoublePrime δ f ω)) =
      Submodule.Quotient.mk ω := rfl

/-- The standard volume top form `dz₀ ∧ ⋯ ∧ dzₙ` in `⋀[O]^(n + 1) (Fin (n + 1) → O)`. -/
noncomputable def volForm : ⋀[O]^(n + 1) (Fin (n + 1) → O) :=
  (Pi.basisFun O (Fin (n + 1))).exteriorPower (n + 1)
    (Set.powersetCard.ofCard (Finset.card_fin (n + 1)))

/-- Definitional formula for `volForm`. -/
theorem volForm_def : (volForm : ⋀[O]^(n + 1) (Fin (n + 1) → O)) =
      (Pi.basisFun O (Fin (n + 1))).exteriorPower (n + 1)
        (Set.powersetCard.ofCard (Finset.card_fin (n + 1))) := rfl

/-- The volume form `volForm` coerces to the top exterior basis element `extBasis Finset.univ`. -/
@[simp, grind =] theorem coe_volForm :
    ((volForm : ⋀[O]^(n + 1) (Fin (n + 1) → O)) : ExteriorAlgebra O (Fin (n + 1) → O)) =
      extBasis Finset.univ := by
  rw [volForm_def, extBasis_def, ← ExteriorAlgebra.basis_eq_coe_basis]; rfl

/-- The `O`-linear isomorphism `O ≃ₗ[O] ⋀[O]^(n + 1) (Fin (n + 1) → O)` (`h ↦ h • volForm`). -/
noncomputable def topFormEquiv : O ≃ₗ[O] ⋀[O]^(n + 1) (Fin (n + 1) → O) where
  toFun h := h • volForm
  map_add' h₁ h₂ := add_smul h₁ h₂ volForm
  map_smul' _ _ := by simp [mul_smul]
  invFun ω := ((Pi.basisFun O (Fin (n + 1))).exteriorPower (n + 1)).repr ω
    (Set.powersetCard.ofCard (Finset.card_fin (n + 1)))
  left_inv _ := by simp [volForm_def]
  right_inv ω := by
    let B := (Pi.basisFun O (Fin (n + 1))).exteriorPower (n + 1)
    let u : Set.powersetCard (Fin (n + 1)) (n + 1) :=
      Set.powersetCard.ofCard (Finset.card_fin (n + 1))
    have huniv : ∀ s : Set.powersetCard (Fin (n + 1)) (n + 1), s = u := fun s ↦
      Subtype.ext (Finset.eq_univ_of_card s.1 (by simp [Fintype.card_fin]))
    conv_rhs => rw [← B.sum_repr ω]
    rw [Finset.sum_eq_single u (fun s _ hs ↦ absurd (huniv s) hs)
      (fun hu ↦ absurd (Finset.mem_univ u) hu)]; rfl

/-- Evaluation of `topFormEquiv` on `h : O`. -/
@[simp, grind =] theorem topFormEquiv_apply (h : O) :
    (topFormEquiv h : ⋀[O]^(n + 1) (Fin (n + 1) → O)) = h • volForm := rfl

/-- The top-form equivalence `topFormEquiv` maps the Jacobian ideal `(δ₀f, …, δₙf)` onto
`df ∧ Ωⁿ`. -/
theorem map_topFormEquiv_jacobian (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Submodule.map (topFormEquiv (O := O) (n := n)).toLinearMap
        (Ideal.span (Set.range fun i ↦ δ i f)) = LinearMap.range (dfWedge δ f n) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Ideal.span_le]; rintro _ ⟨i, rfl⟩
    change topFormEquiv (δ i f) ∈ LinearMap.range (dfWedge δ f n)
    have hcard : (Finset.univ.erase i).card = n := by simp
    have hmem_erase : (extBasis (Finset.univ.erase i) : ExteriorAlgebra O (Fin (n + 1) → O)) ∈
          ⋀[O]^n (Fin (n + 1) → O) := by
      have hm := extBasis_mem_exteriorPower (O := O) (Finset.univ.erase i); rwa [hcard] at hm
    let η₀ : ⋀[O]^n (Fin (n + 1) → O) :=
      ⟨TauCeti.ExteriorAlgebra.basisEraseSign i Finset.univ • extBasis (Finset.univ.erase i), by
        rw [Units.smul_def]; exact zsmul_mem hmem_erase _⟩
    refine ⟨η₀, Subtype.ext ?_⟩
    rw [coe_dfWedge_apply, df_eq_sum, Finset.sum_mul, topFormEquiv_apply, Submodule.coe_smul,
      coe_volForm, Finset.sum_eq_single i]
    · simp only [η₀, smul_mul_assoc, mul_smul_comm]
      rw [← extBasis_singleton, extBasis_def,
        TauCeti.ExteriorAlgebra.basis_singleton_mul_basis_erase _ i Finset.univ
          (Finset.mem_univ i), ← extBasis_def, smul_comm _ (δ i f), smul_smul,
        Int.units_mul_self, one_smul]
    · intro j _ hji; simp only [η₀, smul_mul_assoc, mul_smul_comm]
      rw [dz_def, extBasis_def, ← Pi.basisFun_apply O (Fin (n + 1)) j,
        TauCeti.ExteriorAlgebra.ι_mul_basis,
        ite_eq_left (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), smul_zero, smul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · rintro _ ⟨η, rfl⟩
    let c := (topFormEquiv (O := O) (n := n)).symm (dfWedge δ f n η)
    refine ⟨c, ?_, (topFormEquiv (O := O) (n := n)).apply_symm_apply _⟩
    have hc : dfWedge δ f n η = ∑ i : Fin (n + 1), δ i f •
        ⟨dz i * η.1, TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ η.2⟩ := Subtype.ext (by
        rw [coe_dfWedge_apply, df_eq_sum, Finset.sum_mul, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc _ _ _)
    have hce : c = ∑ i : Fin (n + 1), (topFormEquiv (O := O) (n := n)).symm
          ⟨dz i * η.1, TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ η.2⟩ * δ i f := by
      simp only [c, hc, map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [hce]
    exact sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Canonical `k[X]`-linear isomorphism `Ω^{n + 1} ⧸ (df ∧ Ωⁿ) ≃ₗ[k[X]] O ⧸ J_δ(f)`. -/
noncomputable def topQuotEquivMilnor (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ brieskornZPrime δ f) ≃ₗ[k[X]]
      (O ⧸ Ideal.span (Set.range fun i ↦ δ i f)) := by
  let eO : (O ⧸ Ideal.span (Set.range fun i ↦ δ i f)) ≃ₗ[O]
      (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ LinearMap.range (dfWedge δ f n)) :=
    Submodule.Quotient.equiv _ _ (topFormEquiv (O := O) (n := n)) (map_topFormEquiv_jacobian δ f)
  exact
    { toFun := eO.symm, invFun := eO, left_inv := eO.right_inv, right_inv := eO.left_inv
      map_add' := eO.symm.map_add, map_smul' := fun P q ↦ by
        obtain ⟨ω, rfl⟩ := Submodule.mkQ_surjective (brieskornZPrime δ f) q
        obtain ⟨h, rfl⟩ := (topFormEquiv (O := O) (n := n)).surjective ω
        have hsmul : P • (brieskornZPrime δ f).mkQ (topFormEquiv h) =
            (brieskornZPrime δ f).mkQ (topFormEquiv (Polynomial.aeval f P * h)) := by
          change Submodule.Quotient.mk (Polynomial.aeval f P • topFormEquiv (n := n) h) =
            Submodule.Quotient.mk (topFormEquiv (n := n) (Polynomial.aeval f P * h))
          rw [← smul_eq_mul, map_smul]
        rw [RingHom.id_apply, hsmul]
        have h1 : eO.symm ((LinearMap.range (dfWedge δ f n)).mkQ (topFormEquiv h)) =
            Ideal.Quotient.mk _ h := eO.symm_apply_apply (Ideal.Quotient.mk _ h)
        have h2 : eO.symm ((LinearMap.range (dfWedge δ f n)).mkQ
            (topFormEquiv (Polynomial.aeval f P * h))) =
            Ideal.Quotient.mk _ (Polynomial.aeval f P * h) :=
          eO.symm_apply_apply (Ideal.Quotient.mk _ (Polynomial.aeval f P * h))
        exact h2.trans (congrArg (P • ·) h1).symm }

/-- Action of `(topQuotEquivMilnor δ f).symm` on a Milnor-algebra quotient class. -/
@[simp, grind =]
theorem topQuotEquivMilnor_symm_mk (δ : Fin (n + 1) → Derivation k O O) (f : O) (h : O) :
    (topQuotEquivMilnor δ f).symm (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ δ i f)) h) =
      Submodule.Quotient.mk (h • volForm) := rfl

/-- Canonical `k[X]`-linear isomorphism `(H''(f) ⧸ H'(f)) ≃ₗ[k[X]] O ⧸ J_δ(f)`. -/
noncomputable def brieskornQuotEquivMilnor (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (BrieskornHDoublePrime δ f ⧸ LinearMap.range (brieskornIncl δ f)) ≃ₗ[k[X]]
      (O ⧸ Ideal.span (Set.range fun i ↦ δ i f)) :=
  (brieskornQuotEquivTopQuot δ f).trans (topQuotEquivMilnor δ f)

/-- Definitional formula for `brieskornQuotEquivMilnor δ f`. -/
theorem brieskornQuotEquivMilnor_def (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    brieskornQuotEquivMilnor δ f =
      (brieskornQuotEquivTopQuot δ f).trans (topQuotEquivMilnor δ f) := rfl

/-- Action of `brieskornQuotEquivMilnor δ f` on the class of `h • volForm`. -/
@[simp, grind =]
theorem brieskornQuotEquivMilnor_mk_volForm (δ : Fin (n + 1) → Derivation k O O) (f : O) (h : O) :
    brieskornQuotEquivMilnor δ f (Submodule.Quotient.mk (mkHDoublePrime δ f (h • volForm))) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ δ i f)) h := by
  rw [brieskornQuotEquivMilnor_def, LinearEquiv.trans_apply, brieskornQuotEquivTopQuot_mk,
    ← topQuotEquivMilnor_symm_mk, LinearEquiv.apply_symm_apply]

/-- Action of `(brieskornQuotEquivMilnor δ f).symm` on a Milnor-algebra quotient class. -/
@[simp, grind =]
theorem brieskornQuotEquivMilnor_symm_mkMilnor (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (h : O) :
    (brieskornQuotEquivMilnor δ f).symm
        (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ δ i f)) h) =
      Submodule.Quotient.mk (mkHDoublePrime δ f (h • volForm)) :=
  (brieskornQuotEquivMilnor δ f).symm_apply_eq.mpr
    (brieskornQuotEquivMilnor_mk_volForm δ f h).symm

/-- The `k`-module length of `H''(f) ⧸ H'(f)` equals the `k`-module length of `O ⧸ J_δ(f)`. -/
theorem length_brieskornQuot_eq (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Module.length k (BrieskornHDoublePrime δ f ⧸ LinearMap.range (brieskornIncl δ f)) =
      Module.length k (O ⧸ Ideal.span (Set.range fun i ↦ δ i f)) :=
  ((brieskornQuotEquivMilnor δ f).restrictScalars k).length_eq

end BrieskornQuotients


/-! ### 2. Nontrivial Brieskorn Quotient Witness over `ℚ` -/

section Witness

/-- The Brieskorn quotient `H''(cubicWitness) ⧸ H'(cubicWitness)` is `[Nontrivial]`. -/
theorem cubicWitness_brieskornQuot_nontrivial : Nontrivial
      (BrieskornHDoublePrime (fun i : Fin 2 ↦ MvPolynomial.pderiv i) cubicWitness ⧸
        LinearMap.range (brieskornIncl (fun i : Fin 2 ↦ MvPolynomial.pderiv i) cubicWitness)) := by
  let J := Ideal.span (Set.range fun i : Fin 2 ↦ MvPolynomial.pderiv i cubicWitness)
  have h1not : (1 : MvPolynomial (Fin 2) ℚ) ∉ J := fun h1 ↦ by
    have htop : J = ⊤ := Ideal.eq_top_of_isUnit_mem J h1 isUnit_one
    have hle : J ≤ RingHom.ker (MvPolynomial.constantCoeff (R := ℚ) (σ := Fin 2)) := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;>
        simp [RingHom.mem_ker, cubicWitness_pderiv]
    have h0 : MvPolynomial.constantCoeff (1 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hle (htop.symm ▸ Submodule.mem_top)
    norm_num at h0
  have : Nontrivial (MvPolynomial (Fin 2) ℚ ⧸ J) :=
    Submodule.Quotient.nontrivial_iff.mpr (fun h ↦ h1not (h.symm ▸ Submodule.mem_top))
  exact (brieskornQuotEquivMilnor (fun i : Fin 2 ↦ MvPolynomial.pderiv i)
    cubicWitness).toEquiv.nontrivial

end Witness

end Brieskorn
