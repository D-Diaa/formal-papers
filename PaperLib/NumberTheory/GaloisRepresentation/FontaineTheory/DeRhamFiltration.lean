/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FontaineIwasawa.FontainePeriodRings
public import PaperLib.RingTheory.Perfectoid.DeRhamPeriod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Adic Filtrations, Graded Tate Twists, and Galois Equivariance on Fontaine's de Rham Rings

Under standard Lean axioms, this module develops the ideal-adic filtration, truncated and graded
quotient isomorphisms, Hodge–Tate graded twists with tensor multiplicativity for discrete valuation
ring fraction fields, and Galois equivariance of Fontaine's period map `fontaineThetaDeRham` and
filtrations on `BDeRhamPlus R p` and `BDeRham R p`:

1. **Separated multiplicative adic filtration and graded quotients**: `adicFiltration`,
   `adicFiltration_antitone`, `adicFiltration_mul_le`, `iInf_adicFiltration_eq_bot`,
   `adicQuotientEquiv`, `adicFiltration_eq_map_pow`, `adicGraded`, `idealPowGraded`,
   `adicGradedEquivIdealPowGraded`, `adicGradedEquivQuotient`, `rank_adicGraded_eq_one`, together
   with `filBDeRhamPlus`, `ker_fontaineThetaDeRham_eq_filBDeRhamPlus_one`, and
   `surjective_fontaineThetaDeRham_iff`.
2. **One-dimensional Hodge–Tate graded twists and tensor multiplicativity**:
   `canonicalDvrFiltration`, `dvrGraded`, `dvrGradedEquivResidueField`, `rank_dvrGraded_eq_one`,
   `dvrGradedEquivBHT`, `dvrGradedMul`, and `dvrGradedTensorEquiv`.
3. **Galois equivariance of `fontaineThetaDeRham` and filtration invariance**:
   `wittInvPGaloisEquiv`, `invertPGaloisEquiv`, `fontaineThetaInvertP_wittInvPGaloisEquiv`,
   `map_ker_fontaineThetaInvertP_wittInvPGaloisEquiv`, `bDeRhamPlusGaloisEquiv`,
   `fontaineThetaDeRham_bDeRhamPlusGaloisEquiv`, `bDeRhamPlusGaloisEquiv_mem_filBDeRhamPlus_iff`,
   `bDeRhamGaloisEquiv`, and `dvrFiltration_ringEquiv_mem_iff`.
-/

public section

universe u

open Ideal TauCeti.Perfectoid
open scoped nonZeroDivisors TensorProduct

namespace PaperLib.FontaineTheory.DeRhamValuation

/-- Transports an `IsField` structure across a ring isomorphism. -/
theorem isField_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (hf : IsField R) : IsField S where
  exists_pair_ne := by
    obtain ⟨x, y, hxy⟩ := hf.exists_pair_ne
    exact ⟨e x, e y, fun h ↦ hxy (e.injective h)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    have ha' : e.symm a ≠ 0 := fun h0 ↦ ha (by
      rw [← e.apply_symm_apply a, h0, map_zero])
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel ha'
    refine ⟨e b, ?_⟩
    calc a * e b
        = e (e.symm a) * e b := by rw [e.apply_symm_apply]
      _ = e (e.symm a * b) := (map_mul e _ _).symm
      _ = 1 := by rw [hb, map_one]

/-- Promotes an `A`-linear isomorphism between `(A ⧸ I)`-modules to an `(A ⧸ I)`-linear
isomorphism. -/
@[expose]
noncomputable def promoteQuotLinearEquiv {A : Type*} [CommRing A] {I : Ideal A} {M N : Type*}
    [AddCommGroup M] [Module A M] [Module (A ⧸ I) M] [IsScalarTower A (A ⧸ I) M]
    [AddCommGroup N] [Module A N] [Module (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N]
    (e : M ≃ₗ[A] N) : M ≃ₗ[A ⧸ I] N where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add'
  map_smul' q m := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change e ((algebraMap A (A ⧸ I) a) • m) = (algebraMap A (A ⧸ I) a) • e m
    rw [algebraMap_smul, algebraMap_smul, e.map_smul]

/-! ### 1. Separated multiplicative adic filtration and graded quotients -/

section AdicFiltration

variable {A : Type u} [CommRing A]

/-- The `k`-th ideal-adic filtration step `Fil^k (AdicCompletion I A) = ker(evalₐ I k)`. -/
@[expose] noncomputable def adicFiltration (I : Ideal A) (k : ℕ) : Ideal (AdicCompletion I A) :=
  RingHom.ker (AdicCompletion.evalₐ I k).toRingHom

/-- Membership in `adicFiltration I k` is vanishing under `AdicCompletion.evalₐ I k`. -/
@[simp]
theorem mem_adicFiltration_iff {I : Ideal A} {k : ℕ} {x : AdicCompletion I A} :
    x ∈ adicFiltration I k ↔ AdicCompletion.evalₐ I k x = 0 :=
  Iff.rfl

/-- Membership in `adicFiltration I k` is equivalent to vanishing under `AdicCompletion.eval`. -/
theorem mem_adicFiltration_iff_eval {I : Ideal A} {k : ℕ} {x : AdicCompletion I A} :
    x ∈ adicFiltration I k ↔ AdicCompletion.eval I A k x = 0 := by
  rw [mem_adicFiltration_iff]
  have hle1 : I ^ k ≤ (I ^ k • ⊤ : Ideal A) := by
    intro a ha
    simpa using ha
  have hle2 : (I ^ k • ⊤ : Ideal A) ≤ I ^ k := by
    intro a ha
    simpa using ha
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← AdicCompletion.factor_evalₐ_eq_eval I x hle1, hx, map_zero]
  · rw [← AdicCompletion.factor_eval_eq_evalₐ I x hle2, hx, map_zero]

/-- An element `a : A` maps into `adicFiltration I k` if and only if `a ∈ I ^ k`. -/
theorem of_mem_adicFiltration_iff {I : Ideal A} {k : ℕ} {a : A} :
    AdicCompletion.of I A a ∈ adicFiltration I k ↔ a ∈ I ^ k := by
  rw [mem_adicFiltration_iff, AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]

/-- Exhaustiveness at `k = 0`: `Fil^0 (AdicCompletion I A) = ⊤`. -/
@[simp]
theorem adicFiltration_zero (I : Ideal A) : adicFiltration I 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_adicFiltration_iff]
  have : Subsingleton (A ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
  exact Subsingleton.elim _ _

/-- `Fil^1 (AdicCompletion I A)` coincides with `ker(evalOneₐ I)`. -/
theorem adicFiltration_one_eq_ker_evalOne (I : Ideal A) :
    adicFiltration I 1 = RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom := by
  ext x
  rw [mem_adicFiltration_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hinj : Function.Injective (Ideal.Quotient.factor (show I ^ 1 ≤ I by simp)) := by
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.Quotient.factor_ker]
    exact Ideal.map_mk_eq_bot_of_le (by simp)
  rw [← AdicCompletion.factorₐ_evalₐ_one]
  exact (map_eq_zero_iff _ hinj).symm

/-- Transition compatibility of `AdicCompletion.evalₐ` along `Ideal.Quotient.factorPow`. -/
theorem factorPow_evalₐ {I : Ideal A} {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | h f =>
    change Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n (AdicCompletion.mkₐ I f)) =
      AdicCompletion.evalₐ I m (AdicCompletion.mkₐ I f)
    rw [AdicCompletion.evalₐ_mkₐ, AdicCompletion.evalₐ_mkₐ]
    change Ideal.Quotient.mk (I ^ m) (f.val n) = Ideal.Quotient.mk (I ^ m) (f.val m)
    exact AdicCompletion.Ideal.mk_eq_mk I hmn f

/-- `adicFiltration I` is decreasing: `m ≤ n → Fil^n ≤ Fil^m`. -/
theorem adicFiltration_antitone (I : Ideal A) : Antitone (adicFiltration I) := by
  intro m n hmn x hx
  rw [mem_adicFiltration_iff] at hx ⊢
  rw [← factorPow_evalₐ hmn x, hx, map_zero]

/-- Multiplicative compatibility `Fil^m * Fil^n ≤ Fil^(m + n)` of `adicFiltration`. -/
theorem adicFiltration_mul_le (I : Ideal A) (m n : ℕ) :
    adicFiltration I m * adicFiltration I n ≤ adicFiltration I (m + n) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  rw [mem_adicFiltration_iff, map_mul]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (m + n) x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (m + n) y)
  have ha_mem : a ∈ I ^ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 := factorPow_evalₐ (Nat.le_add_right m n) x
    rw [← ha, mem_adicFiltration_iff.mp hx] at h1
    exact h1
  have hb_mem : b ∈ I ^ n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h2 := factorPow_evalₐ (Nat.le_add_left n m) y
    rw [← hb, mem_adicFiltration_iff.mp hy] at h2
    exact h2
  rw [← ha, ← hb, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_add]
  exact Ideal.mul_mem_mul ha_mem hb_mem

/-- Separatedness `⨅ k, Fil^k = ⊥` of `adicFiltration` for any ideal `I`. -/
theorem iInf_adicFiltration_eq_bot (I : Ideal A) : (⨅ k : ℕ, adicFiltration I k) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  exact AdicCompletion.ext_evalₐ fun k ↦ by
    simpa [mem_adicFiltration_iff] using (Ideal.mem_iInf.mp hx) k

/-- Canonical ring isomorphism `(AdicCompletion I A) ⧸ Fil^k ≃+* A ⧸ I ^ k`. -/
@[expose] noncomputable def adicQuotientEquiv (I : Ideal A) (k : ℕ) :
    (AdicCompletion I A ⧸ adicFiltration I k) ≃+* (A ⧸ I ^ k) :=
  RingHom.quotientKerEquivOfSurjective (AdicCompletion.surjective_evalₐ I k)

/-- `adicQuotientEquiv I k` evaluates quotient classes via `AdicCompletion.evalₐ I k`. -/
@[simp]
theorem adicQuotientEquiv_mk (I : Ideal A) (k : ℕ) (x : AdicCompletion I A) :
    adicQuotientEquiv I k (Ideal.Quotient.mk _ x) = AdicCompletion.evalₐ I k x :=
  rfl

/-- Inverse of `adicQuotientEquiv I k` on quotient classes in `A ⧸ I ^ k`. -/
@[simp]
theorem adicQuotientEquiv_symm_mk (I : Ideal A) (k : ℕ) (a : A) :
    (adicQuotientEquiv I k).symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (AdicCompletion.of I A a) := by
  apply (adicQuotientEquiv I k).injective
  rw [RingEquiv.apply_symm_apply, adicQuotientEquiv_mk, AdicCompletion.evalₐ_of]

/-- When `I` is finitely generated, `adicFiltration I k = (I.map (algebraMap A _)) ^ k`. -/
theorem adicFiltration_eq_map_pow {I : Ideal A} (hfg : I.FG) (k : ℕ) :
    adicFiltration I k = (I.map (algebraMap A (AdicCompletion I A))) ^ k := by
  ext x
  rw [mem_adicFiltration_iff_eval, ← LinearMap.mem_ker,
    ← AdicCompletion.pow_smul_top_eq_ker_eval hfg, Ideal.smul_top_eq_map,
    Submodule.restrictScalars_mem, Ideal.map_pow]

/-- For a principal ideal `(ξ)`, `adicFiltration (span {ξ}) k = span {of _ A ξ ^ k}`. -/
theorem adicFiltration_span_singleton (ξ : A) (k : ℕ) :
    adicFiltration (span {ξ}) k =
      span {(AdicCompletion.of (span {ξ}) A ξ) ^ k} := by
  rw [adicFiltration_eq_map_pow (Submodule.fg_span_singleton ξ), Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_pow, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- `adicFiltration I k` viewed as an `A`-submodule of `AdicCompletion I A`. -/
noncomputable abbrev adicFilSubmodule (I : Ideal A) (k : ℕ) : Submodule A (AdicCompletion I A) :=
  (adicFiltration I k).restrictScalars A

/-- The `k`-th adic graded piece `Fil^k / Fil^(k + 1)` of `AdicCompletion I A`. -/
abbrev adicGraded (I : Ideal A) (k : ℕ) : Type u :=
  ↥(adicFilSubmodule I k) ⧸
    Submodule.comap (adicFilSubmodule I k).subtype (adicFilSubmodule I (k + 1))

/-- The `k`-th algebraic graded piece `I ^ k / I ^ (k + 1)` of `(A, I)`. -/
abbrev idealPowGraded (I : Ideal A) (k : ℕ) : Type u :=
  ↥(I ^ k : Submodule A A) ⧸
    Submodule.comap (I ^ k : Submodule A A).subtype (I ^ (k + 1) : Submodule A A)

private lemma smul_mem_adicFilSubmodule_succ {I : Ideal A} {k : ℕ} {a : A} (ha : a ∈ I)
    (x : adicFilSubmodule I k) :
    a • x ∈ Submodule.comap (adicFilSubmodule I k).subtype (adicFilSubmodule I (k + 1)) := by
  rw [Submodule.mem_comap]
  change (a • x.1) ∈ adicFiltration I (k + 1)
  rw [Algebra.smul_def, show k + 1 = 1 + k by omega]
  refine adicFiltration_mul_le I 1 k (Ideal.mul_mem_mul ?_ x.2)
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    of_mem_adicFiltration_iff, pow_one]
  exact ha

/-- Canonical `A ⧸ I`-scalar action on `adicGraded I k`. -/
noncomputable scoped instance instSMulQuotientAdicGraded (I : Ideal A) (k : ℕ) :
    SMul (A ⧸ I) (adicGraded I k) where
  smul q z :=
    Quotient.liftOn' q (· • z) fun a b hab ↦ by
      rw [Submodule.quotientRel_def] at hab
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact smul_mem_adicFilSubmodule_succ hab x

/-- Canonical `A ⧸ I`-module structure on `adicGraded I k`. -/
noncomputable scoped instance instModuleQuotientAdicGraded (I : Ideal A) (k : ℕ) :
    Module (A ⧸ I) (adicGraded I k) :=
  Function.Surjective.moduleLeft (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (fun _ _ ↦ rfl)

/-- Scalar tower compatibility `IsScalarTower A (A ⧸ I) (adicGraded I k)`. -/
noncomputable scoped instance instIsScalarTowerAdicGraded (I : Ideal A) (k : ℕ) :
    IsScalarTower A (A ⧸ I) (adicGraded I k) :=
  ⟨fun a q z ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact mul_smul a b z⟩

/-- Canonical `A ⧸ I`-scalar action on `idealPowGraded I k`. -/
noncomputable scoped instance instSMulQuotientIdealPowGraded (I : Ideal A) (k : ℕ) :
    SMul (A ⧸ I) (idealPowGraded I k) where
  smul q z :=
    Quotient.liftOn' q (· • z) fun a b hab ↦ by
      rw [Submodule.quotientRel_def] at hab
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap]
      change (a - b) * x.1 ∈ I ^ (k + 1)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hab x.2

/-- Canonical `A ⧸ I`-module structure on `idealPowGraded I k`. -/
noncomputable scoped instance instModuleQuotientIdealPowGraded (I : Ideal A) (k : ℕ) :
    Module (A ⧸ I) (idealPowGraded I k) :=
  Function.Surjective.moduleLeft (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (fun _ _ ↦ rfl)

/-- Scalar tower compatibility `IsScalarTower A (A ⧸ I) (idealPowGraded I k)`. -/
noncomputable scoped instance instIsScalarTowerIdealPowGraded (I : Ideal A) (k : ℕ) :
    IsScalarTower A (A ⧸ I) (idealPowGraded I k) :=
  ⟨fun a q z ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact mul_smul a b z⟩

/-- Canonical `(A ⧸ I)`-linear isomorphism `adicGraded I k ≃ₗ[A ⧸ I] idealPowGraded I k`. -/
@[expose] noncomputable def adicGradedEquivIdealPowGraded (I : Ideal A) (k : ℕ) :
    adicGraded I k ≃ₗ[A ⧸ I] idealPowGraded I k := by
  let toGr : ↥(I ^ k : Submodule A A) →ₗ[A] adicGraded I k :=
    { toFun x := Submodule.Quotient.mk ⟨AdicCompletion.of I A x.1,
        (of_mem_adicFiltration_iff (I := I) (k := k)).mpr x.2⟩
      map_add' _ _ := by
        rw [← Submodule.Quotient.mk_add]
        rfl
      map_smul' _ _ := by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        rfl }
  have hker : LinearMap.ker toGr =
      Submodule.comap (I ^ k : Submodule A A).subtype (I ^ (k + 1) : Submodule A A) := by
    ext x
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = (0 : adicGraded I k) ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_comap]
    exact of_mem_adicFiltration_iff
  have hsurj : Function.Surjective toGr := by
    intro z
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (k + 1) x)
    have ha_mem : a ∈ I ^ k := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 := factorPow_evalₐ (Nat.le_succ k) x
      rw [← ha, mem_adicFiltration_iff.mp hx] at h1
      exact h1
    refine ⟨⟨a, ha_mem⟩, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    change AdicCompletion.of I A a - x ∈ adicFiltration I (k + 1)
    rw [mem_adicFiltration_iff, map_sub, AdicCompletion.evalₐ_of, ha, sub_self]
  exact (promoteQuotLinearEquiv
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective toGr hsurj))).symm

/-- For a non-zero-divisor `ξ ∈ A⁰`, multiplication by `ξ ^ k` induces an `(A ⧸ span {ξ})`-linear
isomorphism `idealPowGraded (span {ξ}) k ≃ₗ[A ⧸ span {ξ}] (A ⧸ span {ξ})`. -/
@[expose] noncomputable def idealPowGradedEquivQuotient {ξ : A} (hreg : ξ ∈ A⁰) (k : ℕ) :
    idealPowGraded (span {ξ}) k ≃ₗ[A ⧸ span {ξ}] (A ⧸ span {ξ}) := by
  let mulPow : A →ₗ[A] idealPowGraded (span {ξ}) k :=
    { toFun a := Submodule.Quotient.mk ⟨ξ ^ k * a, by
        rw [Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr ⟨a, rfl⟩⟩
      map_add' a b := by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        ext
        exact mul_add (ξ ^ k) a b
      map_smul' r a := by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1
        ext
        change ξ ^ k * (r * a) = r * (ξ ^ k * a)
        ring }
  have hker : LinearMap.ker mulPow = span {ξ} := by
    ext a
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = (0 : idealPowGraded (span {ξ}) k) ↔ a ∈ span {ξ}
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change ξ ^ k * a ∈ (span {ξ}) ^ (k + 1) ↔ a ∈ span {ξ}
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨b, by
      rw [hb, pow_succ]
      ring⟩⟩
    have hpow_reg : ξ ^ k ∈ A⁰ := Submonoid.pow_mem A⁰ hreg k
    have hzero : ξ ^ k * (a - ξ * b) = 0 := by
      calc ξ ^ k * (a - ξ * b)
          = ξ ^ k * a - ξ ^ (k + 1) * b := by
            rw [pow_succ]
            ring
        _ = 0 := sub_eq_zero.mpr hb
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hpow_reg).1 (a - ξ * b) hzero)
  have hsurj : Function.Surjective mulPow := by
    intro z
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, rfl⟩
  exact (promoteQuotLinearEquiv
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective mulPow hsurj))).symm

/-- For `ξ ∈ A⁰`, `adicGraded (span {ξ}) k` is `(A ⧸ span {ξ})`-linearly isomorphic to
`A ⧸ span {ξ}`. -/
@[expose] noncomputable def adicGradedEquivQuotient {ξ : A} (hreg : ξ ∈ A⁰) (k : ℕ) :
    adicGraded (span {ξ}) k ≃ₗ[A ⧸ span {ξ}] (A ⧸ span {ξ}) :=
  (adicGradedEquivIdealPowGraded (span {ξ}) k).trans (idealPowGradedEquivQuotient hreg k)

/-- For any `ξ ∈ A⁰`, `adicGraded (span {ξ}) k` has module rank `1` over `A ⧸ span {ξ}`. -/
theorem rank_adicGraded_eq_one {ξ : A} (hreg : ξ ∈ A⁰) (k : ℕ) :
    Module.rank (A ⧸ span {ξ}) (adicGraded (span {ξ}) k) = 1 := by
  rw [(adicGradedEquivQuotient hreg k).rank_eq]
  exact CommSemiring.rank_self (A ⧸ span {ξ})

end AdicFiltration

section BDeRhamPlusFiltration

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The `(ker θ[1/p])`-adic filtration `Fil^k BDeRhamPlus R p` (`k : ℕ`). -/
@[expose] noncomputable def filBDeRhamPlus (k : ℕ) : Ideal (BDeRhamPlus R p) :=
  adicFiltration (RingHom.ker (fontaineThetaInvertP R p)) k

/-- Membership in `filBDeRhamPlus R p k` is vanishing under `evalₐ _ k`. -/
@[simp]
theorem mem_filBDeRhamPlus_iff {k : ℕ} {x : BDeRhamPlus R p} :
    x ∈ filBDeRhamPlus R p k ↔
      AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) k x = 0 :=
  Iff.rfl

/-- Exhaustiveness `Fil^0 BDeRhamPlus R p = ⊤`. -/
@[simp]
theorem filBDeRhamPlus_zero : filBDeRhamPlus R p 0 = ⊤ :=
  adicFiltration_zero _

/-- Monotonicity `m ≤ n → Fil^n BDeRhamPlus ≤ Fil^m BDeRhamPlus`. -/
theorem filBDeRhamPlus_antitone : Antitone (filBDeRhamPlus R p) :=
  adicFiltration_antitone _

/-- Multiplicative compatibility `Fil^m * Fil^n ≤ Fil^(m + n)` on `BDeRhamPlus R p`. -/
theorem filBDeRhamPlus_mul_le (m n : ℕ) :
    filBDeRhamPlus R p m * filBDeRhamPlus R p n ≤ filBDeRhamPlus R p (m + n) :=
  adicFiltration_mul_le _ m n

/-- Separatedness `⨅ k, Fil^k BDeRhamPlus R p = ⊥`. -/
theorem iInf_filBDeRhamPlus_eq_bot : (⨅ k : ℕ, filBDeRhamPlus R p k) = ⊥ :=
  iInf_adicFiltration_eq_bot _

/-- Unconditionally, `ker(fontaineThetaDeRham R p)` equals `filBDeRhamPlus R p 1`. -/
@[simp]
theorem ker_fontaineThetaDeRham_eq_filBDeRhamPlus_one :
    RingHom.ker (fontaineThetaDeRham R p) = filBDeRhamPlus R p 1 := by
  ext x
  have hdef : fontaineThetaDeRham R p x =
      RingHom.kerLift (fontaineThetaInvertP R p)
        (AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p)) x) := by
    rw [fontaineThetaDeRham_def]
    rfl
  rw [RingHom.mem_ker, hdef,
    map_eq_zero_iff _ (RingHom.kerLift_injective (fontaineThetaInvertP R p))]
  change x ∈ RingHom.ker (AdicCompletion.evalOneₐ _).toRingHom ↔ _
  rw [← adicFiltration_one_eq_ker_evalOne]
  rfl

/-- `fontaineThetaDeRham R p` is surjective if and only if `fontaineThetaInvertP R p` is
surjective. -/
theorem surjective_fontaineThetaDeRham_iff :
    Function.Surjective (fontaineThetaDeRham R p) ↔
      Function.Surjective (fontaineThetaInvertP R p) := by
  refine ⟨fun hsurj y ↦ ?_, fun hsurj y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    have hdef : fontaineThetaDeRham R p x =
        RingHom.kerLift (fontaineThetaInvertP R p)
          (AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p)) x) := by
      rw [fontaineThetaDeRham_def]
      rfl
    rw [hdef]
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p)) x)
    exact ⟨z, by rw [← hz, RingHom.kerLift_mk]⟩
  · obtain ⟨z, rfl⟩ := hsurj y
    exact ⟨AdicCompletion.of _ _ z, fontaineThetaDeRham_of R p z⟩

/-- The localizing submonoid of `BDeRhamPlus R p` generated by images of principal generators of
`ker(fontaineThetaInvertP R p)`, matching the definition of `BDeRham R p`. -/
noncomputable abbrev bDeRhamGenSubmonoid : Submonoid (BDeRhamPlus R p) :=
  Submonoid.closure (M := BDeRhamPlus R p)
    (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
      {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}})

end BDeRhamPlusFiltration

/-! ### 2. One-dimensional Hodge–Tate graded twists and tensor multiplicativity -/

section DVRGradedTwists

/-- Uniformizer-independent canonical DVR filtration on a fraction field `L` of `D`. -/
@[expose] noncomputable def canonicalDvrFiltration (D L : Type u) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [Field L] [Algebra D L] (i : ℤ) : Submodule D L :=
  PadicHodge.dvrFiltration (L := L)
    (Classical.choose (IsDiscreteValuationRing.exists_irreducible D)) i

/-- `canonicalDvrFiltration D L i` agrees with `PadicHodge.dvrFiltration ϖ i` for any irreducible
uniformizer `ϖ : D`. -/
theorem canonicalDvrFiltration_eq_dvrFiltration {D L : Type u} [CommRing D]
    [IsDomain D] [IsDiscreteValuationRing D] [Field L] [Algebra D L] [IsFractionRing D L]
    {ϖ : D} (hϖ : Irreducible ϖ) (i : ℤ) :
    canonicalDvrFiltration D L i = PadicHodge.dvrFiltration (L := L) ϖ i :=
  PadicHodge.dvrFiltration_eq_of_irreducible (L := L)
    (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible D)) hϖ i

/-- The `i`-th graded piece `gr^i L = Fil^i L / Fil^(i + 1) L` of a DVR fraction field `L`. -/
abbrev dvrGraded (D L : Type u) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Algebra D L] (i : ℤ) : Type u :=
  ↥(canonicalDvrFiltration D L i) ⧸
    Submodule.comap (canonicalDvrFiltration D L i).subtype (canonicalDvrFiltration D L (i + 1))

section DVRGradedInstances

variable {D L : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [Field L] [Algebra D L] [IsFractionRing D L]

private lemma smul_maximalIdeal_mem_canonicalDvrFiltration_succ {i : ℤ}
    {m : D} (hm : m ∈ IsLocalRing.maximalIdeal D) (x : canonicalDvrFiltration D L i) :
    m • x ∈ Submodule.comap (canonicalDvrFiltration D L i).subtype
      (canonicalDvrFiltration D L (i + 1)) := by
  let ϖ := Classical.choose (IsDiscreteValuationRing.exists_irreducible D)
  have hϖ : Irreducible ϖ := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible D)
  rw [Submodule.mem_comap]
  change (m • x.1) ∈ PadicHodge.dvrFiltration (L := L) ϖ (i + 1)
  obtain ⟨a, ha⟩ := PadicHodge.mem_dvrFiltration_iff.mp x.2
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
  obtain ⟨c, rfl⟩ := hm
  refine PadicHodge.mem_dvrFiltration_iff.mpr ⟨c * a, ?_⟩
  have hϖ0 : algebraMap D L ϖ ≠ 0 :=
    fun h ↦ hϖ.ne_zero (IsFractionRing.injective D L (h.trans (map_zero _).symm))
  rw [Algebra.smul_def, ← ha, Algebra.smul_def, Algebra.smul_def, zpow_add₀ hϖ0, zpow_one,
    map_mul, map_mul]
  ring

/-- Canonical `ResidueField D`-scalar action on `dvrGraded D L i`. -/
noncomputable scoped instance instSMulResidueFieldDvrGraded (i : ℤ) :
    SMul (IsLocalRing.ResidueField D) (dvrGraded D L i) where
  smul q z :=
    Quotient.liftOn' q (· • z) fun a b hab ↦ by
      rw [Submodule.quotientRel_def] at hab
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact smul_maximalIdeal_mem_canonicalDvrFiltration_succ hab x

/-- Canonical `ResidueField D`-vector space structure on `dvrGraded D L i`. -/
noncomputable scoped instance instModuleResidueFieldDvrGraded (i : ℤ) :
    Module (IsLocalRing.ResidueField D) (dvrGraded D L i) :=
  Function.Surjective.moduleLeft (Ideal.Quotient.mk (IsLocalRing.maximalIdeal D))
    Ideal.Quotient.mk_surjective (fun _ _ ↦ rfl)

/-- Scalar tower compatibility `IsScalarTower D (ResidueField D) (dvrGraded D L i)`. -/
noncomputable scoped instance instIsScalarTowerDvrGraded (i : ℤ) :
    IsScalarTower D (IsLocalRing.ResidueField D) (dvrGraded D L i) :=
  ⟨fun d q z ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact mul_smul d b z⟩

/-- Scalar multiplication by `IsLocalRing.residue D a` on `dvrGraded D L i` agrees with `a • z`. -/
theorem residue_smul_dvrGraded (i : ℤ) (a : D) (z : dvrGraded D L i) :
    IsLocalRing.residue D a • z = a • z :=
  rfl

/-- Canonical basis class `[ϖ ^ i]` of `dvrGraded D L i` associated to an irreducible uniformizer
`ϖ : D`. -/
@[expose]
noncomputable def dvrGradedBasisElem {ϖ : D} (hϖ : Irreducible ϖ) (i : ℤ) : dvrGraded D L i :=
  Submodule.Quotient.mk ⟨(1 : D) • (algebraMap D L ϖ) ^ i, by
    rw [canonicalDvrFiltration_eq_dvrFiltration hϖ i]
    exact PadicHodge.mem_dvrFiltration_iff.mpr ⟨1, rfl⟩⟩

/-- Explicit `ResidueField D`-linear isomorphism
`dvrGraded D L i ≃ₗ[IsLocalRing.ResidueField D] IsLocalRing.ResidueField D` associated to any
irreducible uniformizer `ϖ : D`. -/
@[expose] noncomputable def dvrGradedEquivResidueField {ϖ : D} (hϖ : Irreducible ϖ) (i : ℤ) :
    dvrGraded D L i ≃ₗ[IsLocalRing.ResidueField D] IsLocalRing.ResidueField D := by
  let f : IsLocalRing.ResidueField D →ₗ[IsLocalRing.ResidueField D] dvrGraded D L i :=
    LinearMap.toSpanSingleton (IsLocalRing.ResidueField D) (dvrGraded D L i)
      (dvrGradedBasisElem (L := L) hϖ i)
  have hf_res : ∀ a : D, f (IsLocalRing.residue D a) =
      Submodule.Quotient.mk ⟨a • (algebraMap D L ϖ) ^ i, by
        rw [canonicalDvrFiltration_eq_dvrFiltration hϖ i]
        exact PadicHodge.mem_dvrFiltration_iff.mpr ⟨a, rfl⟩⟩ := by
    intro a
    change IsLocalRing.residue D a • dvrGradedBasisElem (L := L) hϖ i = _
    rw [residue_smul_dvrGraded]
    unfold dvrGradedBasisElem
    rw [← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change a • ((1 : D) • (algebraMap D L ϖ) ^ i) = a • (algebraMap D L ϖ) ^ i
    rw [← mul_smul, mul_one]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective q
    rw [LinearMap.mem_ker, hf_res a] at hq
    change Submodule.Quotient.mk _ = (0 : dvrGraded D L i) at hq
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
    change a • (algebraMap D L ϖ) ^ i ∈ canonicalDvrFiltration D L (i + 1) at hq
    rw [canonicalDvrFiltration_eq_dvrFiltration hϖ (i + 1),
      PadicHodge.mem_dvrFiltration_iff] at hq
    obtain ⟨b, hb⟩ := hq
    have hϖ0 : algebraMap D L ϖ ≠ 0 :=
      fun h ↦ hϖ.ne_zero (IsFractionRing.injective D L (h.trans (map_zero _).symm))
    have hab : a = ϖ * b := by
      apply IsFractionRing.injective D L
      apply mul_right_cancel₀ (zpow_ne_zero i hϖ0)
      rw [Algebra.smul_def, Algebra.smul_def, zpow_add₀ hϖ0, zpow_one] at hb
      rw [map_mul]
      calc algebraMap D L a * algebraMap D L ϖ ^ i
          = algebraMap D L b * (algebraMap D L ϖ ^ i * algebraMap D L ϖ) := hb.symm
        _ = algebraMap D L ϖ * algebraMap D L b * algebraMap D L ϖ ^ i := by ring
    rw [Submodule.mem_bot, IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq,
      Ideal.mem_span_singleton]
    exact ⟨b, hab⟩
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [canonicalDvrFiltration_eq_dvrFiltration hϖ i] at hx
    obtain ⟨a, ha⟩ := PadicHodge.mem_dvrFiltration_iff.mp hx
    refine ⟨IsLocalRing.residue D a, ?_⟩
    rw [hf_res a]
    exact congrArg Submodule.Quotient.mk (Subtype.ext ha)
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- Inverse of `dvrGradedEquivResidueField` sends `residue D a` to `[a • ϖ ^ i]`. -/
@[simp]
theorem dvrGradedEquivResidueField_symm_residue {ϖ : D} (hϖ : Irreducible ϖ) (i : ℤ) (a : D) :
    (dvrGradedEquivResidueField (L := L) hϖ i).symm (IsLocalRing.residue D a) =
      Submodule.Quotient.mk ⟨a • (algebraMap D L ϖ) ^ i, by
        rw [canonicalDvrFiltration_eq_dvrFiltration hϖ i]
        exact PadicHodge.mem_dvrFiltration_iff.mpr ⟨a, rfl⟩⟩ := by
  change IsLocalRing.residue D a • dvrGradedBasisElem (L := L) hϖ i = _
  rw [residue_smul_dvrGraded]
  unfold dvrGradedBasisElem
  rw [← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change a • ((1 : D) • (algebraMap D L ϖ) ^ i) = a • (algebraMap D L ϖ) ^ i
  rw [← mul_smul, mul_one]

/-- `dvrGradedEquivResidueField` sends `[a • ϖ ^ i]` to `IsLocalRing.residue D a`. -/
theorem dvrGradedEquivResidueField_mk {ϖ : D} (hϖ : Irreducible ϖ) (i : ℤ) (a : D)
    (ha : a • (algebraMap D L ϖ) ^ i ∈ canonicalDvrFiltration D L i) :
    dvrGradedEquivResidueField (L := L) hϖ i
        (Submodule.Quotient.mk ⟨a • (algebraMap D L ϖ) ^ i, ha⟩) =
      IsLocalRing.residue D a := by
  apply (dvrGradedEquivResidueField (L := L) hϖ i).symm.injective
  rw [LinearEquiv.symm_apply_apply, dvrGradedEquivResidueField_symm_residue]

/-- `dvrGraded D L i` is a `1`-dimensional vector space over `IsLocalRing.ResidueField D`. -/
theorem rank_dvrGraded_eq_one (i : ℤ) :
    Module.rank (IsLocalRing.ResidueField D) (dvrGraded D L i) = 1 := by
  have hϖ := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible D)
  rw [(dvrGradedEquivResidueField (L := L) hϖ i).rank_eq]
  exact CommSemiring.rank_self (IsLocalRing.ResidueField D)

/-- Canonical `ResidueField D`-linear Tate-twist isomorphism identifying `dvrGraded D L i` with
the `i`-th Hodge–Tate graded component `(ResidueField D) · t ^ i`. -/
@[expose] noncomputable def dvrGradedEquivBHT {ϖ : D} (hϖ : Irreducible ϖ) (i : ℤ) :
    dvrGraded D L i ≃ₗ[IsLocalRing.ResidueField D]
      PadicHodge.bhtGradedSubmodule (IsLocalRing.ResidueField D) i :=
  (dvrGradedEquivResidueField (L := L) hϖ i).trans
    (PadicHodge.bhtGradedEquiv (IsLocalRing.ResidueField D) i)

/-- Bilinear graded multiplication `gr^i L →ₗ gr^j L →ₗ gr^(i + j) L` over `ResidueField D`
induced by multiplication in `L`. -/
@[expose] noncomputable def dvrGradedMul {ϖ : D} (hϖ : Irreducible ϖ) (i j : ℤ) :
    dvrGraded D L i →ₗ[IsLocalRing.ResidueField D]
      dvrGraded D L j →ₗ[IsLocalRing.ResidueField D] dvrGraded D L (i + j) := by
  let ei := dvrGradedEquivResidueField (L := L) hϖ i
  let ej := dvrGradedEquivResidueField (L := L) hϖ j
  let eij := dvrGradedEquivResidueField (L := L) hϖ (i + j)
  exact LinearMap.mk₂ (IsLocalRing.ResidueField D)
    (fun x y ↦ eij.symm (ei x * ej y))
    (fun x₁ x₂ y ↦ by rw [map_add, add_mul, map_add])
    (fun c x y ↦ by rw [map_smul, smul_eq_mul, mul_assoc, ← smul_eq_mul, map_smul])
    (fun x y₁ y₂ ↦ by rw [map_add, mul_add, map_add])
    (fun c x y ↦ by rw [map_smul, smul_eq_mul, mul_left_comm, ← smul_eq_mul, map_smul])

/-- Explicit formula for `dvrGradedMul` on representative classes `[a • ϖ ^ i]` and
`[b • ϖ ^ j]`. -/
theorem dvrGradedMul_mk {ϖ : D} (hϖ : Irreducible ϖ) (i j : ℤ) (a b : D)
    (ha : a • (algebraMap D L ϖ) ^ i ∈ canonicalDvrFiltration D L i)
    (hb : b • (algebraMap D L ϖ) ^ j ∈ canonicalDvrFiltration D L j)
    (hab : (a * b) • (algebraMap D L ϖ) ^ (i + j) ∈ canonicalDvrFiltration D L (i + j)) :
    dvrGradedMul (L := L) hϖ i j
      (Submodule.Quotient.mk ⟨a • (algebraMap D L ϖ) ^ i, ha⟩)
      (Submodule.Quotient.mk ⟨b • (algebraMap D L ϖ) ^ j, hb⟩) =
      Submodule.Quotient.mk ⟨(a * b) • (algebraMap D L ϖ) ^ (i + j), hab⟩ := by
  apply (dvrGradedEquivResidueField (L := L) hϖ (i + j)).injective
  change (dvrGradedEquivResidueField (L := L) hϖ (i + j))
      ((dvrGradedEquivResidueField (L := L) hϖ (i + j)).symm
        (dvrGradedEquivResidueField (L := L) hϖ i _ *
          dvrGradedEquivResidueField (L := L) hϖ j _)) = _
  rw [LinearEquiv.apply_symm_apply, dvrGradedEquivResidueField_mk,
    dvrGradedEquivResidueField_mk, dvrGradedEquivResidueField_mk, map_mul]

/-- Canonical `ResidueField D`-linear tensor-product isomorphism
`gr^i L ⊗[ResidueField D] gr^j L ≃ₗ[ResidueField D] gr^(i + j) L`. -/
@[expose] noncomputable def dvrGradedTensorEquiv {ϖ : D} (hϖ : Irreducible ϖ) (i j : ℤ) :
    (dvrGraded D L i ⊗[IsLocalRing.ResidueField D] dvrGraded D L j)
      ≃ₗ[IsLocalRing.ResidueField D] dvrGraded D L (i + j) :=
  (TensorProduct.congr (dvrGradedEquivResidueField (L := L) hϖ i)
    (dvrGradedEquivResidueField (L := L) hϖ j)).trans
    ((TensorProduct.lid (IsLocalRing.ResidueField D) (IsLocalRing.ResidueField D)).trans
      (dvrGradedEquivResidueField (L := L) hϖ (i + j)).symm)

/-- `dvrGradedTensorEquiv` evaluates pure tensors `x ⊗ₜ y` via `dvrGradedMul`. -/
@[simp]
theorem dvrGradedTensorEquiv_tmul {ϖ : D} (hϖ : Irreducible ϖ) (i j : ℤ)
    (x : dvrGraded D L i) (y : dvrGraded D L j) :
    dvrGradedTensorEquiv (L := L) hϖ i j (x ⊗ₜ[IsLocalRing.ResidueField D] y) =
      dvrGradedMul (L := L) hϖ i j x y := by
  change (dvrGradedEquivResidueField (L := L) hϖ (i + j)).symm
      (dvrGradedEquivResidueField (L := L) hϖ i x •
        dvrGradedEquivResidueField (L := L) hϖ j y) = _
  rw [smul_eq_mul]
  rfl

end DVRGradedInstances

end DVRGradedTwists

/-! ### 3. Galois equivariance of `fontaineThetaDeRham` and filtration invariance -/

section GaloisEquivariance

/-- Functorial ring homomorphism between `Localization.Away` rings along `f x = y`. -/
@[expose] noncomputable def localizationAwayMapRingHom {A B : Type*} [CommRing A] [CommRing B]
    (x : A) (y : B) (f : A →+* B) (hxy : f x = y) :
    Localization.Away x →+* Localization.Away y :=
  IsLocalization.Away.lift x (g := (algebraMap B (Localization.Away y)).comp f) (by
    rw [RingHom.comp_apply, hxy]
    exact IsLocalization.Away.algebraMap_isUnit y)

/-- `localizationAwayMapRingHom` commutes with `algebraMap`. -/
@[simp]
theorem localizationAwayMapRingHom_algebraMap {A B : Type*} [CommRing A] [CommRing B]
    (x : A) (y : B) (f : A →+* B) (hxy : f x = y) (a : A) :
    localizationAwayMapRingHom x y f hxy (algebraMap A (Localization.Away x) a) =
      algebraMap B (Localization.Away y) (f a) := by
  unfold localizationAwayMapRingHom
  exact IsLocalization.Away.lift_eq x _ a

/-- Composition of two `localizationAwayMapRingHom` maps whose underlying maps are inverse is the
identity. -/
theorem localizationAwayMapRingHom_comp_eq_id {A : Type*} [CommRing A] (x : A)
    (g f : A →+* A) (hgx : g x = x) (hfx : f x = x) (hfg : ∀ a : A, g (f a) = a) :
    (localizationAwayMapRingHom x x g hgx).comp (localizationAwayMapRingHom x x f hfx) =
      RingHom.id (Localization.Away x) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  apply RingHom.ext
  intro a
  simp [localizationAwayMapRingHom_algebraMap, hfg a]

/-- Functorial ring endomorphism on `AdicCompletion I A` induced by `f : A →+* A` with
`I.map f ≤ I`. -/
@[expose] noncomputable def adicCompletionMapRingHom {A : Type*} [CommRing A] (I : Ideal A)
    (f : A →+* A) (hI : I.map f ≤ I) :
    AdicCompletion I A →+* AdicCompletion I A :=
  AdicCompletion.liftRingHom I
    (fun n ↦ (Ideal.quotientMap (I ^ n) f (by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      exact Ideal.pow_right_mono hI n)).comp (AdicCompletion.evalₐ I n).toRingHom)
    (fun {m n} hmn ↦ by
      ext x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← factorPow_evalₐ hmn x]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
      rw [← ha]
      rfl)

/-- Projection formula for `adicCompletionMapRingHom` under `AdicCompletion.evalₐ`. -/
@[simp]
theorem evalₐ_adicCompletionMapRingHom {A : Type*} [CommRing A] (I : Ideal A)
    (f : A →+* A) (hI : I.map f ≤ I) (n : ℕ) (x : AdicCompletion I A) :
    AdicCompletion.evalₐ I n (adicCompletionMapRingHom I f hI x) =
      Ideal.quotientMap (I ^ n) f
        (by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
          exact Ideal.pow_right_mono hI n)
        (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftRingHom I _ _ n x

/-- `adicCompletionMapRingHom` intertwines `AdicCompletion.of` with `f`. -/
@[simp]
theorem adicCompletionMapRingHom_of {A : Type*} [CommRing A] (I : Ideal A)
    (f : A →+* A) (hI : I.map f ≤ I) (a : A) :
    adicCompletionMapRingHom I f hI (AdicCompletion.of I A a) = AdicCompletion.of I A (f a) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_adicCompletionMapRingHom, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of,
    Ideal.quotientMap_mk]

/-- Composition of two `adicCompletionMapRingHom` maps whose underlying maps are inverse is the
identity. -/
theorem adicCompletionMapRingHom_comp_eq_id {A : Type*} [CommRing A] (I : Ideal A)
    (g f : A →+* A) (hg : I.map g ≤ I) (hf : I.map f ≤ I) (hgf : ∀ a : A, g (f a) = a) :
    (adicCompletionMapRingHom I g hg).comp (adicCompletionMapRingHom I f hf) =
      RingHom.id (AdicCompletion I A) := by
  apply RingHom.ext
  intro x
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  simp only [RingHom.comp_apply, RingHom.id_apply, evalₐ_adicCompletionMapRingHom]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, hgf a]

section BaseGaloisActions

variable (p : ℕ) (G : Type*) (R : Type u) [Group G] [CommRing R] [MulSemiringAction G R]

/-- Semilinear Galois ring automorphism on `Localization.Away (p : R)` induced by `g : G`. -/
@[expose] noncomputable def invertPGaloisEquiv (g : G) :
    Localization.Away (p : R) ≃+* Localization.Away (p : R) :=
  RingEquiv.ofRingHom
    (localizationAwayMapRingHom _ _ (MulSemiringAction.toRingHom G R g) (map_natCast _ p))
    (localizationAwayMapRingHom _ _ (MulSemiringAction.toRingHom G R g⁻¹) (map_natCast _ p))
    (localizationAwayMapRingHom_comp_eq_id (p : R) _ _ _ _ fun r ↦ by simp)
    (localizationAwayMapRingHom_comp_eq_id (p : R) _ _ _ _ fun r ↦ by simp)

/-- `invertPGaloisEquiv` acts by `g • r` on `algebraMap R (Localization.Away (p : R)) r`. -/
@[simp]
theorem invertPGaloisEquiv_algebraMap (g : G) (r : R) :
    invertPGaloisEquiv p G R g (algebraMap _ _ r) = algebraMap _ _ (g • r) :=
  localizationAwayMapRingHom_algebraMap (p : R) (p : R) (MulSemiringAction.toRingHom G R g)
    (map_natCast _ p) r

variable [Fact p.Prime] [Fact ¬IsUnit (p : R)]

/-- Semilinear Galois ring automorphism on `W(R♭)[1/p]` induced by `g : G`. -/
@[expose] noncomputable def wittInvPGaloisEquiv (g : G) :
    Localization.Away (p : WittVector p (PreTilt R p)) ≃+*
      Localization.Away (p : WittVector p (PreTilt R p)) :=
  RingEquiv.ofRingHom
    (localizationAwayMapRingHom _ _ (PadicHodge.ainfGaloisEquiv p G R g).toRingHom
      (map_natCast _ p))
    (localizationAwayMapRingHom _ _ (PadicHodge.ainfGaloisEquiv p G R g⁻¹).toRingHom
      (map_natCast _ p))
    (localizationAwayMapRingHom_comp_eq_id (p : WittVector p (PreTilt R p)) _ _ _ _ fun w ↦ by
      change PadicHodge.ainfGaloisEquiv p G R g (PadicHodge.ainfGaloisEquiv p G R g⁻¹ w) = w
      rw [← PadicHodge.ainfGaloisEquiv_mul, mul_inv_cancel, PadicHodge.ainfGaloisEquiv_one]
      rfl)
    (localizationAwayMapRingHom_comp_eq_id (p : WittVector p (PreTilt R p)) _ _ _ _ fun w ↦ by
      change PadicHodge.ainfGaloisEquiv p G R g⁻¹ (PadicHodge.ainfGaloisEquiv p G R g w) = w
      rw [← PadicHodge.ainfGaloisEquiv_mul, inv_mul_cancel, PadicHodge.ainfGaloisEquiv_one]
      rfl)

/-- `wittInvPGaloisEquiv` intertwines `algebraMap` with `PadicHodge.ainfGaloisEquiv`. -/
@[simp]
theorem wittInvPGaloisEquiv_algebraMap (g : G) (w : WittVector p (PreTilt R p)) :
    wittInvPGaloisEquiv p G R g (algebraMap _ _ w) =
      algebraMap _ _ (PadicHodge.ainfGaloisEquiv p G R g w) :=
  localizationAwayMapRingHom_algebraMap (p : WittVector p (PreTilt R p))
    (p : WittVector p (PreTilt R p)) (PadicHodge.ainfGaloisEquiv p G R g).toRingHom
    (map_natCast _ p) w

/-- Group multiplication law for `wittInvPGaloisEquiv`. -/
theorem wittInvPGaloisEquiv_mul_apply (g h : G)
    (z : Localization.Away (p : WittVector p (PreTilt R p))) :
    wittInvPGaloisEquiv p G R g (wittInvPGaloisEquiv p G R h z) =
      wittInvPGaloisEquiv p G R (g * h) z := by
  have heq : (wittInvPGaloisEquiv p G R g).toRingHom.comp
      (wittInvPGaloisEquiv p G R h).toRingHom =
      (wittInvPGaloisEquiv p G R (g * h)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
    apply RingHom.ext
    intro w
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      wittInvPGaloisEquiv_algebraMap, PadicHodge.ainfGaloisEquiv_mul]
  exact RingHom.congr_fun heq z

/-- Identity group action law for `wittInvPGaloisEquiv`. -/
theorem wittInvPGaloisEquiv_one_apply
    (z : Localization.Away (p : WittVector p (PreTilt R p))) :
    wittInvPGaloisEquiv p G R (1 : G) z = z := by
  have heq : (wittInvPGaloisEquiv p G R (1 : G)).toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
    apply RingHom.ext
    intro w
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      wittInvPGaloisEquiv_algebraMap, PadicHodge.ainfGaloisEquiv_one, RingEquiv.refl_apply,
      RingHom.id_apply]
  exact RingHom.congr_fun heq z

variable [IsAdicComplete (span {(p : R)}) R]

/-- Galois equivariance of `fontaineThetaInvertP R p`. -/
theorem fontaineThetaInvertP_wittInvPGaloisEquiv (g : G)
    (z : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThetaInvertP R p (wittInvPGaloisEquiv p G R g z) =
      invertPGaloisEquiv p G R g (fontaineThetaInvertP R p z) := by
  have heq : (fontaineThetaInvertP R p).comp (wittInvPGaloisEquiv p G R g).toRingHom =
      (invertPGaloisEquiv p G R g).toRingHom.comp (fontaineThetaInvertP R p) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
    apply RingHom.ext
    intro w
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      wittInvPGaloisEquiv_algebraMap, fontaineThetaInvertP_algebraMap,
      invertPGaloisEquiv_algebraMap]
    rw [PadicHodge.fontaineTheta_ainfGaloisEquiv]
  exact RingHom.congr_fun heq z

/-- Every `g : G` maps `ker(fontaineThetaInvertP R p)` onto itself. -/
theorem map_ker_fontaineThetaInvertP_wittInvPGaloisEquiv (g : G) :
    (RingHom.ker (fontaineThetaInvertP R p)).map (wittInvPGaloisEquiv p G R g).toRingHom =
      RingHom.ker (fontaineThetaInvertP R p) := by
  ext z
  rw [Ideal.mem_map_iff_of_surjective (wittInvPGaloisEquiv p G R g).toRingHom
    (wittInvPGaloisEquiv p G R g).surjective]
  refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [RingHom.mem_ker] at hy ⊢
    rw [← hyz, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      fontaineThetaInvertP_wittInvPGaloisEquiv, hy, map_zero]
  · refine ⟨(wittInvPGaloisEquiv p G R g).symm z, ?_, by simp⟩
    rw [RingHom.mem_ker] at hz ⊢
    apply (invertPGaloisEquiv p G R g).injective
    rw [map_zero, ← fontaineThetaInvertP_wittInvPGaloisEquiv, RingEquiv.apply_symm_apply, hz]

/-- Semilinear Galois ring automorphism on `BDeRhamPlus R p` induced by `g : G`. -/
@[expose] noncomputable def bDeRhamPlusGaloisEquiv (g : G) : BDeRhamPlus R p ≃+* BDeRhamPlus R p :=
  RingEquiv.ofRingHom
    (adicCompletionMapRingHom (RingHom.ker (fontaineThetaInvertP R p))
      (wittInvPGaloisEquiv p G R g).toRingHom
      (map_ker_fontaineThetaInvertP_wittInvPGaloisEquiv p G R g).le)
    (adicCompletionMapRingHom (RingHom.ker (fontaineThetaInvertP R p))
      (wittInvPGaloisEquiv p G R g⁻¹).toRingHom
      (map_ker_fontaineThetaInvertP_wittInvPGaloisEquiv p G R g⁻¹).le)
    (adicCompletionMapRingHom_comp_eq_id (RingHom.ker (fontaineThetaInvertP R p)) _ _ _ _
      fun z ↦ by
        change wittInvPGaloisEquiv p G R g (wittInvPGaloisEquiv p G R g⁻¹ z) = z
        rw [wittInvPGaloisEquiv_mul_apply, mul_inv_cancel, wittInvPGaloisEquiv_one_apply])
    (adicCompletionMapRingHom_comp_eq_id (RingHom.ker (fontaineThetaInvertP R p)) _ _ _ _
      fun z ↦ by
        change wittInvPGaloisEquiv p G R g⁻¹ (wittInvPGaloisEquiv p G R g z) = z
        rw [wittInvPGaloisEquiv_mul_apply, inv_mul_cancel, wittInvPGaloisEquiv_one_apply])

/-- Projection formula for `bDeRhamPlusGaloisEquiv` under `AdicCompletion.evalₐ`. -/
theorem evalₐ_bDeRhamPlusGaloisEquiv (g : G) (n : ℕ) (x : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n
        (bDeRhamPlusGaloisEquiv p G R g x) =
      Ideal.quotientMap ((RingHom.ker (fontaineThetaInvertP R p)) ^ n)
        (wittInvPGaloisEquiv p G R g).toRingHom
        (by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
          exact Ideal.pow_right_mono
            (map_ker_fontaineThetaInvertP_wittInvPGaloisEquiv p G R g).le n)
        (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x) :=
  evalₐ_adicCompletionMapRingHom (RingHom.ker (fontaineThetaInvertP R p))
    (wittInvPGaloisEquiv p G R g).toRingHom
    (map_ker_fontaineThetaInvertP_wittInvPGaloisEquiv p G R g).le n x

/-- Group multiplication law for `bDeRhamPlusGaloisEquiv`. -/
theorem bDeRhamPlusGaloisEquiv_mul_apply (g h : G) (x : BDeRhamPlus R p) :
    bDeRhamPlusGaloisEquiv p G R g (bDeRhamPlusGaloisEquiv p G R h x) =
      bDeRhamPlusGaloisEquiv p G R (g * h) x := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  refine AdicCompletion.ext_evalₐ (I := I) fun n ↦ ?_
  rw [evalₐ_bDeRhamPlusGaloisEquiv, evalₐ_bDeRhamPlusGaloisEquiv, evalₐ_bDeRhamPlusGaloisEquiv]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← hz, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk (I ^ n)) (wittInvPGaloisEquiv_mul_apply p G R g h z)

/-- Identity group action law for `bDeRhamPlusGaloisEquiv`. -/
theorem bDeRhamPlusGaloisEquiv_one_apply (x : BDeRhamPlus R p) :
    bDeRhamPlusGaloisEquiv p G R (1 : G) x = x := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  refine AdicCompletion.ext_evalₐ (I := I) fun n ↦ ?_
  rw [evalₐ_bDeRhamPlusGaloisEquiv]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← hz, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk (I ^ n)) (wittInvPGaloisEquiv_one_apply p G R z)

/-- `bDeRhamPlusGaloisEquiv` intertwines `AdicCompletion.of` with `wittInvPGaloisEquiv`. -/
@[simp]
theorem bDeRhamPlusGaloisEquiv_of (g : G)
    (z : Localization.Away (p : WittVector p (PreTilt R p))) :
    bDeRhamPlusGaloisEquiv p G R g
        (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ z) =
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _
        (wittInvPGaloisEquiv p G R g z) :=
  adicCompletionMapRingHom_of (RingHom.ker (fontaineThetaInvertP R p))
    (wittInvPGaloisEquiv p G R g).toRingHom
    (map_ker_fontaineThetaInvertP_wittInvPGaloisEquiv p G R g).le z

/-- Galois equivariance `θ_dR(g • x) = g • θ_dR(x)` of `fontaineThetaDeRham R p`. -/
theorem fontaineThetaDeRham_bDeRhamPlusGaloisEquiv (g : G) (x : BDeRhamPlus R p) :
    fontaineThetaDeRham R p (bDeRhamPlusGaloisEquiv p G R g x) =
      invertPGaloisEquiv p G R g (fontaineThetaDeRham R p x) := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  let x' : AdicCompletion I (Localization.Away (p : WittVector p (PreTilt R p))) := x
  have hdef1 : fontaineThetaDeRham R p (bDeRhamPlusGaloisEquiv p G R g x) =
      RingHom.kerLift (fontaineThetaInvertP R p)
        (Ideal.Quotient.factor (show I ^ 1 ≤ I by simp)
          (AdicCompletion.evalₐ I 1 (bDeRhamPlusGaloisEquiv p G R g x))) := by
    rw [fontaineThetaDeRham_def]
    rfl
  have hdef2 : fontaineThetaDeRham R p x =
      RingHom.kerLift (fontaineThetaInvertP R p)
        (Ideal.Quotient.factor (show I ^ 1 ≤ I by simp) (AdicCompletion.evalₐ I 1 x')) := by
    rw [fontaineThetaDeRham_def]
    rfl
  rw [hdef1, hdef2, evalₐ_bDeRhamPlusGaloisEquiv]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 x')
  rw [← hz, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
    RingHom.kerLift_mk, RingHom.kerLift_mk]
  exact fontaineThetaInvertP_wittInvPGaloisEquiv p G R g z

/-- Every filtration step `filBDeRhamPlus R p k` is preserved by `bDeRhamPlusGaloisEquiv`. -/
theorem bDeRhamPlusGaloisEquiv_mem_filBDeRhamPlus_iff (g : G) (k : ℕ) (x : BDeRhamPlus R p) :
    bDeRhamPlusGaloisEquiv p G R g x ∈ filBDeRhamPlus R p k ↔ x ∈ filBDeRhamPlus R p k := by
  have himp : ∀ (h : G) (y : BDeRhamPlus R p),
      y ∈ filBDeRhamPlus R p k → bDeRhamPlusGaloisEquiv p G R h y ∈ filBDeRhamPlus R p k := by
    intro h y hy
    rw [mem_filBDeRhamPlus_iff] at hy ⊢
    rw [evalₐ_bDeRhamPlusGaloisEquiv, hy, map_zero]
  refine ⟨fun hx ↦ ?_, himp g x⟩
  have hinv := himp g⁻¹ _ hx
  rwa [bDeRhamPlusGaloisEquiv_mul_apply, inv_mul_cancel, bDeRhamPlusGaloisEquiv_one_apply] at hinv

/-- Every `g : G` maps `bDeRhamGenSubmonoid R p` into itself. -/
theorem bDeRhamPlusGaloisEquiv_mem_bDeRhamGenSubmonoid (g : G) :
    bDeRhamGenSubmonoid R p ≤
      (bDeRhamGenSubmonoid R p).comap (bDeRhamPlusGaloisEquiv p G R g).toRingHom := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨a, ha, rfl⟩
  change bDeRhamPlusGaloisEquiv p G R g
      (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ a) ∈
    bDeRhamGenSubmonoid R p
  rw [bDeRhamPlusGaloisEquiv_of]
  refine Submonoid.subset_closure ⟨wittInvPGaloisEquiv p G R g a, ?_, rfl⟩
  calc RingHom.ker (fontaineThetaInvertP R p)
      = (RingHom.ker (fontaineThetaInvertP R p)).map
          (wittInvPGaloisEquiv p G R g).toRingHom :=
        (map_ker_fontaineThetaInvertP_wittInvPGaloisEquiv p G R g).symm
    _ = (span {a}).map (wittInvPGaloisEquiv p G R g).toRingHom := by rw [ha]
    _ = span {wittInvPGaloisEquiv p G R g a} := by
        rw [Ideal.map_span, Set.image_singleton]
        rfl

/-- Semilinear Galois ring automorphism on `BDeRham R p` induced by `g : G`. -/
@[expose] noncomputable def bDeRhamGaloisEquiv (g : G) : BDeRham R p ≃+* BDeRham R p :=
  RingEquiv.ofRingHom
    (IsLocalization.map (S := BDeRham R p) (BDeRham R p)
      (bDeRhamPlusGaloisEquiv p G R g).toRingHom
      (bDeRhamPlusGaloisEquiv_mem_bDeRhamGenSubmonoid p G R g))
    (IsLocalization.map (S := BDeRham R p) (BDeRham R p)
      (bDeRhamPlusGaloisEquiv p G R g⁻¹).toRingHom
      (bDeRhamPlusGaloisEquiv_mem_bDeRhamGenSubmonoid p G R g⁻¹))
    (by
      apply IsLocalization.ringHom_ext (bDeRhamGenSubmonoid R p)
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [IsLocalization.map_eq (S := BDeRham R p) (Q := BDeRham R p),
        IsLocalization.map_eq (S := BDeRham R p) (Q := BDeRham R p)]
      change algebraMap (BDeRhamPlus R p) (BDeRham R p)
          (bDeRhamPlusGaloisEquiv p G R g (bDeRhamPlusGaloisEquiv p G R g⁻¹ x)) =
        algebraMap (BDeRhamPlus R p) (BDeRham R p) x
      rw [bDeRhamPlusGaloisEquiv_mul_apply, mul_inv_cancel, bDeRhamPlusGaloisEquiv_one_apply])
    (by
      apply IsLocalization.ringHom_ext (bDeRhamGenSubmonoid R p)
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [IsLocalization.map_eq (S := BDeRham R p) (Q := BDeRham R p),
        IsLocalization.map_eq (S := BDeRham R p) (Q := BDeRham R p)]
      change algebraMap (BDeRhamPlus R p) (BDeRham R p)
          (bDeRhamPlusGaloisEquiv p G R g⁻¹ (bDeRhamPlusGaloisEquiv p G R g x)) =
        algebraMap (BDeRhamPlus R p) (BDeRham R p) x
      rw [bDeRhamPlusGaloisEquiv_mul_apply, inv_mul_cancel, bDeRhamPlusGaloisEquiv_one_apply])

/-- `bDeRhamGaloisEquiv` commutes with `algebraMap (BDeRhamPlus R p) (BDeRham R p)`. -/
@[simp]
theorem bDeRhamGaloisEquiv_algebraMap (g : G) (x : BDeRhamPlus R p) :
    bDeRhamGaloisEquiv p G R g (algebraMap (BDeRhamPlus R p) (BDeRham R p) x) =
      algebraMap (BDeRhamPlus R p) (BDeRham R p) (bDeRhamPlusGaloisEquiv p G R g x) :=
  IsLocalization.map_eq (S := BDeRham R p) (Q := BDeRham R p)
    (bDeRhamPlusGaloisEquiv_mem_bDeRhamGenSubmonoid p G R g) x

end BaseGaloisActions

/-- Any compatible pair of ring automorphisms `(σD, σL)` of a discrete valuation ring `D` and its
fraction field `L` preserves every step `PadicHodge.dvrFiltration ϖ i` (`i : ℤ`). -/
theorem dvrFiltration_ringEquiv_mem_iff {D L : Type u} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [Field L] [Algebra D L] [IsFractionRing D L]
    {ϖ : D} (hϖ : Irreducible ϖ) (σD : D ≃+* D) (σL : L ≃+* L)
    (hcomm : ∀ d : D, σL (algebraMap D L d) = algebraMap D L (σD d)) (i : ℤ) (x : L) :
    σL x ∈ PadicHodge.dvrFiltration (L := L) ϖ i ↔
      x ∈ PadicHodge.dvrFiltration (L := L) ϖ i := by
  have himp : ∀ (τD : D ≃+* D) (τL : L ≃+* L),
      (∀ d : D, τL (algebraMap D L d) = algebraMap D L (τD d)) →
        ∀ y : L, y ∈ PadicHodge.dvrFiltration (L := L) ϖ i →
          τL y ∈ PadicHodge.dvrFiltration (L := L) ϖ i := by
    intro τD τL hτ y hy
    have hτϖ : Irreducible (τD ϖ) := by
      refine ⟨fun hu ↦ hϖ.not_isUnit ?_, fun a b hab ↦ ?_⟩
      · have hu' : IsUnit (τD.symm (τD ϖ)) := τD.symm.toRingHom.isUnit_map hu
        rwa [RingEquiv.symm_apply_apply] at hu'
      · have hab' : ϖ = τD.symm a * τD.symm b := by
          apply τD.injective
          simpa [map_mul] using hab
        rcases hϖ.isUnit_or_isUnit hab' with ha | hb
        · left
          simpa using τD.toRingHom.isUnit_map ha
        · right
          simpa using τD.toRingHom.isUnit_map hb
    rw [PadicHodge.dvrFiltration_eq_of_irreducible (L := L) hϖ hτϖ i]
    obtain ⟨a, rfl⟩ := PadicHodge.mem_dvrFiltration_iff.mp hy
    refine PadicHodge.mem_dvrFiltration_iff.mpr ⟨τD a, ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_zpow₀, hτ, hτ]
  refine ⟨fun hx ↦ ?_, himp σD σL hcomm x⟩
  have hsymm : ∀ d : D, σL.symm (algebraMap D L d) = algebraMap D L (σD.symm d) := by
    intro d
    apply σL.injective
    rw [RingEquiv.apply_symm_apply, hcomm, RingEquiv.apply_symm_apply]
  simpa using himp σD.symm σL.symm hsymm (σL x) hx

end GaloisEquivariance

end PaperLib.FontaineTheory.DeRhamValuation
