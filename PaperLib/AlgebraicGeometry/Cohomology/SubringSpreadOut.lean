module

public import PaperLib.AlgebraicGeometry.Cohomology.GradedNoetherNorm
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.Localization
public import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Spreading Out Graded Rings and Cyclic Steps Over Subrings

Helpers for adjoining finite sets and inverses to finitely generated `ℤ`-subrings of a field `K`,
generic flatness of polynomial quotients, base-change equivalences for multivariate polynomial
quotients, and spreading out homogeneous cyclic ideal steps with fiber-uniform exactness.

## Main declarations

* `AlgebraicGeometry.mvPolynomialQuotientBaseChangeEquiv`
* `AlgebraicGeometry.finiteType_sup_closure_finset`
* `AlgebraicGeometry.isLocalization_away_adjoin_inv`
* `AlgebraicGeometry.exists_subring_flat_quotient`
* `AlgebraicGeometry.exists_subring_spreadOut_cyclic_step`
-/

public section

open DirectSum Polynomial MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### 4. Finitely Generated `ℤ`-Subrings of `K` and Spreading Out -/

section BaseChange

/-- Base change of a multivariate polynomial quotient: for any commutative `A`-algebra `B` and
ideal `I ⊆ A[X]`, `B ⊗[A] (A[X] ⧸ I) ≃ₐ[B] B[X] ⧸ I.map (map (algebraMap A B))`. -/
noncomputable def mvPolynomialQuotientBaseChangeEquiv {σ A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] (I : Ideal (MvPolynomial σ A)) :
    (B ⊗[A] (MvPolynomial σ A ⧸ I)) ≃ₐ[B]
      (MvPolynomial σ B ⧸ I.map (MvPolynomial.map (algebraMap A B))) := by
  let I_B : Ideal (MvPolynomial σ B) := I.map (MvPolynomial.map (algebraMap A B))
  let toB : (MvPolynomial σ A ⧸ I) →ₐ[A] (MvPolynomial σ B ⧸ I_B) :=
    Ideal.Quotient.liftₐ I
      (((Ideal.Quotient.mkₐ B I_B).restrictScalars A).comp
        (MvPolynomial.mapAlgHom (Algebra.ofId A B)))
      fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
  let fwdA : (B ⊗[A] (MvPolynomial σ A ⧸ I)) →ₐ[A] (MvPolynomial σ B ⧸ I_B) :=
    Algebra.TensorProduct.lift ((Algebra.ofId B _).restrictScalars A) toB
      fun _ _ ↦ Commute.all _ _
  let fwd : (B ⊗[A] (MvPolynomial σ A ⧸ I)) →ₐ[B] (MvPolynomial σ B ⧸ I_B) :=
    { toRingHom := fwdA.toRingHom
      commutes' := fun b ↦ by
        change fwdA (b ⊗ₜ[A] (1 : MvPolynomial σ A ⧸ I)) = algebraMap B _ b
        simp [fwdA] }
  let evB : MvPolynomial σ B →ₐ[B] (B ⊗[A] (MvPolynomial σ A ⧸ I)) :=
    MvPolynomial.aeval fun i ↦ (1 : B) ⊗ₜ[A] Ideal.Quotient.mk I (MvPolynomial.X i)
  have hevB_map : ∀ p : MvPolynomial σ A,
      evB (MvPolynomial.map (algebraMap A B) p) = (1 : B) ⊗ₜ[A] Ideal.Quotient.mk I p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
      change (algebraMap A B a) ⊗ₜ[A] (1 : MvPolynomial σ A ⧸ I) =
        (1 : B) ⊗ₜ[A] Ideal.Quotient.mk I (MvPolynomial.C a)
      rw [← mul_one (algebraMap A B a), ← Algebra.smul_def, TensorProduct.smul_tmul]
      congr 1
      change Ideal.Quotient.mk I (a • (1 : MvPolynomial σ A)) =
        Ideal.Quotient.mk I (MvPolynomial.C a)
      rw [MvPolynomial.smul_eq_C_mul, mul_one]
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, map_add, TensorProduct.tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, MvPolynomial.map_X, hp, MvPolynomial.aeval_X]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hker : I_B ≤ RingHom.ker evB.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change evB (MvPolynomial.map (algebraMap A B) p) = 0
    rw [hevB_map p, Ideal.Quotient.eq_zero_iff_mem.mpr hp, TensorProduct.tmul_zero]
  let bwd : (MvPolynomial σ B ⧸ I_B) →ₐ[B] (B ⊗[A] (MvPolynomial σ A ⧸ I)) :=
    Ideal.Quotient.liftₐ I_B evB fun p hp ↦ hker hp
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change fwd (bwd (Ideal.Quotient.mk I_B (MvPolynomial.X i))) =
      Ideal.Quotient.mk I_B (MvPolynomial.X i)
    have hb : bwd (Ideal.Quotient.mk I_B (MvPolynomial.X i)) =
        (1 : B) ⊗ₜ[A] Ideal.Quotient.mk I (MvPolynomial.X i) :=
      MvPolynomial.aeval_X _ i
    rw [hb]
    change (1 : MvPolynomial σ B ⧸ I_B) *
      Ideal.Quotient.mk I_B (MvPolynomial.map (algebraMap A B) (MvPolynomial.X i)) =
      Ideal.Quotient.mk I_B (MvPolynomial.X i)
    rw [one_mul, MvPolynomial.map_X]
  · apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change bwd (fwd (b ⊗ₜ[A] Ideal.Quotient.mk I p)) = b ⊗ₜ[A] Ideal.Quotient.mk I p
      have hfwd : fwd (b ⊗ₜ[A] Ideal.Quotient.mk I p) =
          b • Ideal.Quotient.mk I_B (MvPolynomial.map (algebraMap A B) p) := by
        change Ideal.Quotient.mk I_B (MvPolynomial.C b) *
            Ideal.Quotient.mk I_B (MvPolynomial.map (algebraMap A B) p) =
          Ideal.Quotient.mk I_B (b • MvPolynomial.map (algebraMap A B) p)
        rw [← map_mul, MvPolynomial.smul_eq_C_mul]
      rw [hfwd, map_smul]
      change b • evB (MvPolynomial.map (algebraMap A B) p) = b ⊗ₜ[A] Ideal.Quotient.mk I p
      rw [hevB_map p]
      simp [TensorProduct.smul_tmul']
    | add z₁ z₂ h₁ h₂ =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at h₁ h₂ ⊢
      rw [map_add, map_add, h₁, h₂]

theorem mvPolynomialQuotientBaseChangeEquiv_tmul {σ A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] (I : Ideal (MvPolynomial σ A))
    (b : B) (p : MvPolynomial σ A) :
    mvPolynomialQuotientBaseChangeEquiv I (b ⊗ₜ[A] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap A B)))
        (MvPolynomial.C b * MvPolynomial.map (algebraMap A B) p) := by
  change Ideal.Quotient.mk _ (MvPolynomial.C b) *
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap A B) p) = _
  rw [← map_mul]

/-- If the base-changed multiplication-by-`g` map `B ⊗[A] (A[X]/C) → B ⊗[A] (A[X]/L)` is
injective, then `(L_B : g_B) ⊆ C_B`. -/
theorem mem_ideal_map_of_lTensor_mulRight_injective {σ A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B]
    {C L : Ideal (MvPolynomial σ A)} {g : MvPolynomial σ A}
    (μ : (MvPolynomial σ A ⧸ C) →ₗ[A] (MvPolynomial σ A ⧸ L))
    (hμ : ∀ p : MvPolynomial σ A, μ (Ideal.Quotient.mk C p) = Ideal.Quotient.mk L (p * g))
    (hinj : Function.Injective (μ.lTensor B))
    (f : MvPolynomial σ B)
    (hfg : f * MvPolynomial.map (algebraMap A B) g ∈ L.map (MvPolynomial.map (algebraMap A B))) :
    f ∈ C.map (MvPolynomial.map (algebraMap A B)) := by
  let eC := mvPolynomialQuotientBaseChangeEquiv (A := A) (B := B) C
  let eL := mvPolynomialQuotientBaseChangeEquiv (A := A) (B := B) L
  let C_B := C.map (MvPolynomial.map (algebraMap A B))
  let L_B := L.map (MvPolynomial.map (algebraMap A B))
  let g_B := MvPolynomial.map (algebraMap A B) g
  have hstep : ∀ z : B ⊗[A] (MvPolynomial σ A ⧸ C),
      ∀ q : MvPolynomial σ B, eC z = Ideal.Quotient.mk C_B q →
        eL (μ.lTensor B z) = Ideal.Quotient.mk L_B (q * g_B) := by
    intro z
    have hmul : ∀ z : B ⊗[A] (MvPolynomial σ A ⧸ C),
        ∃ q : MvPolynomial σ B, eC z = Ideal.Quotient.mk C_B q ∧
          eL (μ.lTensor B z) = Ideal.Quotient.mk L_B (q * g_B) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul b x =>
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        refine ⟨MvPolynomial.C b * MvPolynomial.map (algebraMap A B) p, ?_, ?_⟩
        · exact mvPolynomialQuotientBaseChangeEquiv_tmul C b p
        · rw [LinearMap.lTensor_tmul, hμ]
          dsimp only [eL]
          rw [mvPolynomialQuotientBaseChangeEquiv_tmul,
            map_mul (MvPolynomial.map (algebraMap A B)), mul_assoc]
      | add z₁ z₂ h₁ h₂ =>
        obtain ⟨q₁, hq₁, hL₁⟩ := h₁
        obtain ⟨q₂, hq₂, hL₂⟩ := h₂
        refine ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂, map_add], ?_⟩
        rw [map_add, map_add, hL₁, hL₂, add_mul, map_add]
    intro q hq
    obtain ⟨q₀, hq₀, hL₀⟩ := hmul z
    have hdiff : q - q₀ ∈ C_B := Ideal.Quotient.eq.mp (hq.symm.trans hq₀)
    have hCL : C * Ideal.span {g} ≤ L := by
      rw [Ideal.mul_le]
      intro c hc y hy
      rw [Ideal.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      have h0 : μ (Ideal.Quotient.mk C c) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero]
      rw [hμ, Ideal.Quotient.eq_zero_iff_mem] at h0
      have : c * (g * r) = r * (c * g) := by ring
      rw [this]
      exact L.mul_mem_left r h0
    have hCL_B : C_B * Ideal.span {g_B} ≤ L_B := by
      have : Ideal.span {g_B} = (Ideal.span {g}).map (MvPolynomial.map (algebraMap A B)) := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [this, ← Ideal.map_mul]
      exact Ideal.map_mono hCL
    have hdiffg : (q - q₀) * g_B ∈ L_B :=
      hCL_B (Ideal.mul_mem_mul hdiff (Ideal.mem_span_singleton_self g_B))
    rw [hL₀, Ideal.Quotient.eq, ← sub_mul]
    have hneg : (q₀ - q) * g_B = -((q - q₀) * g_B) := by ring
    rw [hneg]
    exact L_B.neg_mem hdiffg
  let z := eC.symm (Ideal.Quotient.mk C_B f)
  have hz : eL (μ.lTensor B z) = 0 := by
    rw [hstep z f (eC.apply_symm_apply _)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfg
  have hμz : μ.lTensor B z = 0 := eL.injective (hz.trans (map_zero eL).symm)
  have hz0 : z = 0 := hinj (hμz.trans (map_zero _).symm)
  have hf0 : Ideal.Quotient.mk C_B f = 0 := by
    rw [← eC.apply_symm_apply (Ideal.Quotient.mk C_B f)]
    change eC z = 0
    rw [hz0, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hf0

end BaseChange

section SubringSpreadOut

variable {K : Type u} [Field K]

/-- A subring generated over a finite-type `ℤ`-subring by a finite set is finite-type over `ℤ`.
-/
theorem finiteType_sup_closure_finset (R : Subring K) [Algebra.FiniteType ℤ R] (T : Finset K) :
    Algebra.FiniteType ℤ ↥(R ⊔ Subring.closure (T : Set K)) := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  let R' := R ⊔ Subring.closure (T : Set K)
  let sR : Finset R' := S.image fun x ↦ ⟨x.1, (le_sup_left : R ≤ R') x.2⟩
  let sT : Finset R' := T.attach.image fun x ↦
    ⟨x.1, (le_sup_right : Subring.closure (T : Set K) ≤ R') (Subring.subset_closure x.2)⟩
  refine ⟨⟨sR ∪ sT, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  -- Show `R' ≤ (adjoin ℤ (sR ∪ sT)).map R'.subtype` as subrings of `K`.
  let A : Subalgebra ℤ R' := Algebra.adjoin ℤ ((sR ∪ sT : Finset R') : Set R')
  have hsub : R' ≤ A.toSubring.map R'.subtype := by
    refine sup_le ?_ (Subring.closure_le.mpr ?_)
    · intro r hr
      have hrS : (⟨r, hr⟩ : R) ∈ Algebra.adjoin ℤ (S : Set R) := hS.symm ▸ Algebra.mem_top
      -- Map `Algebra.adjoin ℤ S` along `R → R'`.
      let ι : R →ₐ[ℤ] R' :=
        { toFun := fun y ↦ ⟨y.1, (le_sup_left : R ≤ R') y.2⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      have hmemA : ι ⟨r, hr⟩ ∈ A := by
        have hle : (Algebra.adjoin ℤ (S : Set R)).map ι ≤ A := by
          rw [AlgHom.map_adjoin]
          refine Algebra.adjoin_mono ?_
          rintro _ ⟨y, hy, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_left sT
            (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
        exact hle ⟨⟨r, hr⟩, hrS, rfl⟩
      exact ⟨ι ⟨r, hr⟩, hmemA, rfl⟩
    · intro t ht
      have hmemA : (⟨t, (le_sup_right : Subring.closure (T : Set K) ≤ R')
          (Subring.subset_closure ht)⟩ : R') ∈ A :=
        Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right sR
          (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩)))
      exact ⟨_, hmemA, rfl⟩
  obtain ⟨y, hyA, hyx⟩ := hsub hx
  have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
  exact hy_eq ▸ hyA

/-- Adjoining a single element `x ∈ K` to a finitely generated `ℤ`-subring `R ⊆ K` remains
finitely generated over `ℤ`. -/
private theorem finiteType_sup_closure_singleton (R : Subring K) [Algebra.FiniteType ℤ R]
    (x : K) :
    Algebra.FiniteType ℤ (R ⊔ Subring.closure ({x} : Set K) : Subring K) := by
  have h : (R ⊔ Subring.closure ({x} : Set K) : Subring K) =
      (R ⊔ Subring.closure (({x} : Finset K) : Set K) : Subring K) := by
    rw [Finset.coe_singleton]
  exact h ▸ finiteType_sup_closure_finset R {x}

/-- Adjoining `a⁻¹` inside `K` to a subring `R ⊆ K` forms the away localization `R[a⁻¹]`. -/
theorem isLocalization_away_adjoin_inv (R : Subring K) {a : R} (ha : a ≠ 0) :
    let R' : Subring K := R ⊔ Subring.closure {(a : K)⁻¹}
    let _ : Algebra R R' := (Subring.inclusion (le_sup_left : R ≤ R')).toAlgebra
    IsLocalization.Away a R' := by
  let R' : Subring K := R ⊔ Subring.closure {(a : K)⁻¹}
  let ι : R →+* R' := Subring.inclusion (le_sup_left : R ≤ R')
  let _ : Algebra R R' := ι.toAlgebra
  have haK : (a : K) ≠ 0 := fun h ↦ ha (Subtype.ext h)
  have hunit : IsUnit (algebraMap R R' a) := by
    let inva : R' := ⟨(a : K)⁻¹,
      (le_sup_right : Subring.closure {(a : K)⁻¹} ≤ R') (Subring.subset_closure rfl)⟩
    exact isUnit_iff_exists_inv.mpr ⟨inva, Subtype.ext (mul_inv_cancel₀ haK)⟩
  refine IsLocalization.Away.mk a ?_ ?_ ?_
  · exact hunit
  · rintro ⟨x, hx⟩
    -- Every element of `R ⊔ closure {a⁻¹}` has the form `r * (a⁻¹)^n` for `r ∈ R, n ∈ ℕ`.
    let S : Subring K :=
      { carrier := {y : K | ∃ (r : R) (n : ℕ), y = (r : K) * ((a : K)⁻¹) ^ n}
        mul_mem' := by
          rintro _ _ ⟨r₁, n₁, rfl⟩ ⟨r₂, n₂, rfl⟩
          exact ⟨r₁ * r₂, n₁ + n₂, by push_cast; rw [pow_add]; ring⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨r₁, n₁, rfl⟩ ⟨r₂, n₂, rfl⟩
          refine ⟨r₁ * a ^ n₂ + r₂ * a ^ n₁, n₁ + n₂, ?_⟩
          push_cast
          rw [pow_add, add_mul]
          congr 1
          · calc (r₁ : K) * (a : K)⁻¹ ^ n₁
                = (r₁ : K) * ((a : K) ^ n₂ * (a : K)⁻¹ ^ n₂) * (a : K)⁻¹ ^ n₁ := by
                  rw [← mul_pow, mul_inv_cancel₀ haK, one_pow, mul_one]
              _ = (r₁ : K) * (a : K) ^ n₂ * ((a : K)⁻¹ ^ n₁ * (a : K)⁻¹ ^ n₂) := by ring
          · calc (r₂ : K) * (a : K)⁻¹ ^ n₂
                = (r₂ : K) * ((a : K) ^ n₁ * (a : K)⁻¹ ^ n₁) * (a : K)⁻¹ ^ n₂ := by
                  rw [← mul_pow, mul_inv_cancel₀ haK, one_pow, mul_one]
              _ = (r₂ : K) * (a : K) ^ n₁ * ((a : K)⁻¹ ^ n₁ * (a : K)⁻¹ ^ n₂) := by ring
        zero_mem' := ⟨0, 0, by simp⟩
        neg_mem' := by
          rintro _ ⟨r, n, rfl⟩
          exact ⟨-r, n, by push_cast; ring⟩ }
    have hR'le : R' ≤ S := by
      refine sup_le ?_ (Subring.closure_le.mpr ?_)
      · intro r hr
        exact ⟨⟨r, hr⟩, 0, by simp⟩
      · intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact ⟨1, 1, by simp⟩
    obtain ⟨r, n, hrn⟩ := hR'le hx
    refine ⟨n, r, Subtype.ext ?_⟩
    change (x : K) * (a : K) ^ n = (r : K)
    rw [hrn, mul_assoc, ← mul_pow, inv_mul_cancel₀ haK, one_pow, mul_one]
  · intro x y hxy
    refine ⟨0, ?_⟩
    simp only [pow_zero, one_mul]
    have hxy' : (x : K) = (y : K) := congrArg (Subtype.val : R' → K) hxy
    exact Subtype.ext hxy'

/-- **Generic flatness for polynomial quotients over a finite-type `ℤ`-subring `R ⊆ K`**:
inverting a nonzero `a ∈ R` makes `R'[X₀, …, X_N] ⧸ I_{R'}` flat over `R'`. -/
theorem exists_subring_flat_quotient (R : Subring K) [Algebra.FiniteType ℤ R]
    {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) R)) :
    ∃ (a : R) (_ : a ≠ 0),
      let R' : Subring K := R ⊔ Subring.closure {(a : K)⁻¹}
      let ι : R →+* R' := Subring.inclusion (le_sup_left : R ≤ R')
      Module.Flat R' (MvPolynomial (Fin (N + 1)) R' ⧸ I.map (MvPolynomial.map ι)) := by
  classical
  have hNoeth : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let B := MvPolynomial (Fin (N + 1)) R ⧸ I
  have hBFT : Algebra.FiniteType R B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R I) Ideal.Quotient.mk_surjective
  have hmin : (⊥ : Ideal R) ∈ minimalPrimes R :=
    IsDomain.minimalPrimes_eq_singleton_bot (R := R) ▸ rfl
  have hnhds : Module.freeLocus R B ∈ nhds (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) :=
    Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := R) (B := B) B hmin
  obtain ⟨_, ⟨a, rfl⟩, ha0, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).mem_nhds_iff.mp hnhds
  have hane : a ≠ 0 := by
    intro h0
    have : a ∈ (⊥ : Ideal R) := by rw [h0]; exact Ideal.zero_mem _
    exact ha0 this
  let R' : Subring K := R ⊔ Subring.closure {(a : K)⁻¹}
  let ι : R →+* R' := Subring.inclusion (le_sup_left : R ≤ R')
  let _ : Algebra R R' := ι.toAlgebra
  have hloc : IsLocalization.Away a R' := isLocalization_away_adjoin_inv R hane
  refine ⟨a, hane, ?_⟩
  let B' := MvPolynomial (Fin (N + 1)) R' ⧸ I.map (MvPolynomial.map ι)
  let eB' : (R' ⊗[R] B) ≃ₗ[R'] B' :=
    (mvPolynomialQuotientBaseChangeEquiv (A := R) (B := R') I).toLinearEquiv
  suffices hflatM : Module.Flat R' (R' ⊗[R] B) from Module.Flat.of_linearEquiv eB'.symm
  apply Module.flat_of_localized_maximal
  intro Q hQ
  let P : Ideal R := Q.comap ι
  have hPprime : P.IsPrime := Ideal.IsPrime.comap ι
  have haP : a ∉ P := fun haP' ↦ hQ.ne_top
    (Ideal.eq_top_of_isUnit_mem Q haP' (IsLocalization.Away.algebraMap_isUnit a))
  have _ : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl B) :=
    hsub (show (⟨P, hPprime⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen a from haP)
  let fPQ : Localization.AtPrime P →+* Localization.AtPrime Q :=
    IsLocalization.map (Localization.AtPrime Q) ι
      (show P.primeCompl ≤ Q.primeCompl.comap ι from fun _ hr ↦ hr)
  let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) := fPQ.toAlgebra
  have _ : IsScalarTower R (Localization.AtPrime P) (Localization.AtPrime Q) :=
    ⟨fun r p q ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      congr 1
      change fPQ (algebraMap R (Localization.AtPrime P) r) =
        algebraMap R (Localization.AtPrime Q) r
      exact IsLocalization.map_eq _ r⟩
  let eP : (Localization.AtPrime P ⊗[R] B) ≃ₗ[Localization.AtPrime P]
      LocalizedModule P.primeCompl B :=
    ((isLocalizedModule_iff_isBaseChange P.primeCompl (Localization.AtPrime P)
      (LocalizedModule.mkLinearMap P.primeCompl B)).mp inferInstance).equiv
  have _ : Module.Flat (Localization.AtPrime P) (Localization.AtPrime P ⊗[R] B) :=
    Module.Flat.of_linearEquiv eP
  let e1 : (Localization.AtPrime Q ⊗[Localization.AtPrime P] (Localization.AtPrime P ⊗[R] B))
      ≃ₗ[Localization.AtPrime Q] (Localization.AtPrime Q ⊗[R] B) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange (↥R) (Localization.AtPrime P)
      (Localization.AtPrime Q) (Localization.AtPrime Q) B
  let e2 : (Localization.AtPrime Q ⊗[R'] (R' ⊗[R] B)) ≃ₗ[Localization.AtPrime Q]
      (Localization.AtPrime Q ⊗[R] B) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange (↥R) (↥R')
      (Localization.AtPrime Q) (Localization.AtPrime Q) B
  let eQ : (Localization.AtPrime Q ⊗[R'] (R' ⊗[R] B)) ≃ₗ[Localization.AtPrime Q]
      LocalizedModule Q.primeCompl (R' ⊗[R] B) :=
    ((isLocalizedModule_iff_isBaseChange Q.primeCompl (Localization.AtPrime Q)
      (LocalizedModule.mkLinearMap Q.primeCompl (R' ⊗[R] B))).mp inferInstance).equiv
  have hflatQ : Module.Flat (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (R' ⊗[R] B)) :=
    Module.Flat.of_linearEquiv ((e1.trans e2.symm).trans eQ).symm
  exact (Module.flat_iff_of_isLocalization (Localization.AtPrime Q) Q.primeCompl _).mp hflatQ

/-- Composition law for mapping ideals of multivariate polynomials along ring homomorphisms. -/
private theorem ideal_map_mvPolynomial_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {σ : Type*} (f : A →+* B) (g : B →+* C) (I : Ideal (MvPolynomial σ A)) :
    (I.map (MvPolynomial.map f)).map (MvPolynomial.map g) =
      I.map (MvPolynomial.map (g.comp f)) := by
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun p ↦ MvPolynomial.map_map f g p

/-- Lift a polynomial `p ∈ K[X]` whose coefficients lie in a subring `R₁ ⊆ K` to `R₁[X]`,
preserving homogeneity. -/
private theorem exists_lift_mvPolynomial (R₁ : Subring K) {N : ℕ}
    (p : MvPolynomial (Fin (N + 1)) K) (hp : ∀ s ∈ p.support, p.coeff s ∈ R₁) :
    ∃ q : MvPolynomial (Fin (N + 1)) R₁,
      MvPolynomial.map R₁.subtype q = p ∧
      (∀ d, p ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d →
        q ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁ d) := by
  classical
  let q : MvPolynomial (Fin (N + 1)) R₁ :=
    ∑ s ∈ p.support.attach, MvPolynomial.monomial s.1 ⟨p.coeff s.1, hp s.1 s.2⟩
  have hmap : MvPolynomial.map R₁.subtype q = p := by
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum p]
    rw [← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [MvPolynomial.map_monomial]; rfl
  refine ⟨q, hmap, fun d hdeg s hs ↦ ?_⟩
  have hmem : p.coeff s ≠ 0 := by
    intro h0
    apply hs
    have := congrArg (fun f ↦ f.coeff s) hmap
    rw [MvPolynomial.coeff_map, h0] at this
    exact Subtype.ext this
  exact hdeg hmem

/-- If `f ∈ R₁[X]` maps into `C₁.map (MvPolynomial.map R₁.subtype)` inside `K[X]`, then some
nonzero scalar `a ∈ R₁` satisfies `C a * f ∈ C₁`. -/
private theorem exists_annihilator_of_mem_ideal_map_subtype (R₁ : Subring K) {N : ℕ}
    (C₁ : Ideal (MvPolynomial (Fin (N + 1)) R₁))
    (f : MvPolynomial (Fin (N + 1)) R₁)
    (hfK : MvPolynomial.map R₁.subtype f ∈ C₁.map (MvPolynomial.map R₁.subtype)) :
    ∃ a : R₁, a ≠ 0 ∧ MvPolynomial.C a * f ∈ C₁ := by
  classical
  let F₁ := FractionRing R₁
  let iF : F₁ →+* K := IsFractionRing.lift (g := R₁.subtype) Subtype.val_injective
  let _ : Algebra F₁ K := iF.toAlgebra
  have htower : IsScalarTower R₁ F₁ K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change (r : K) = iF (algebraMap R₁ F₁ r)
    exact (IsFractionRing.lift_algebraMap (g := R₁.subtype) Subtype.val_injective r).symm
  have hex_ret : ∃ ρ : K →ₗ[F₁] F₁, ρ 1 = 1 := by
    let b := Module.Basis.ofVectorSpace F₁ K
    have h1ne : (1 : K) ≠ 0 := one_ne_zero
    obtain ⟨j, hj⟩ : ∃ j, b.repr 1 j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h1ne (b.repr.injective (by rw [map_zero]; exact Finsupp.ext hall))
    refine ⟨(b.repr 1 j)⁻¹ • b.coord j, ?_⟩
    simp [inv_mul_cancel₀ hj]
  obtain ⟨ρ, hρ1⟩ := hex_ret
  rw [Ideal.map, Submodule.mem_span_iff_exists_finset_subset] at hfK
  obtain ⟨gcoef, T', hT'sub, _, hsum⟩ := hfK
  choose cpre hcpre hcpreEq using fun t : T' ↦ hT'sub t.2
  let ρPoly (p : MvPolynomial (Fin (N + 1)) K) : MvPolynomial (Fin (N + 1)) F₁ :=
    ∑ s ∈ p.support, MvPolynomial.monomial s (ρ (p.coeff s))
  have hρPoly_coeff : ∀ p s, (ρPoly p).coeff s = ρ (p.coeff s) := by
    intro p s
    simp only [ρPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]
  have hρPoly_add : ∀ p₁ p₂, ρPoly (p₁ + p₂) = ρPoly p₁ + ρPoly p₂ := fun p₁ p₂ ↦ by
    ext s; simp [hρPoly_coeff, map_add]
  have hρPoly_sum : ∀ {ι : Type u} (s : Finset ι) (h : ι → MvPolynomial (Fin (N + 1)) K),
      ρPoly (∑ i ∈ s, h i) = ∑ i ∈ s, ρPoly (h i) := by
    intro ι s h
    induction s using Finset.induction_on with
    | empty => ext t; simp [hρPoly_coeff]
    | insert i t hi iht => rw [Finset.sum_insert hi, hρPoly_add, iht, Finset.sum_insert hi]
  have hρPoly_mul_map : ∀ (p : MvPolynomial (Fin (N + 1)) K) (q : MvPolynomial (Fin (N + 1)) R₁),
      ρPoly (p * MvPolynomial.map R₁.subtype q) =
        ρPoly p * MvPolynomial.map (algebraMap R₁ F₁) q := by
    intro p q
    ext s
    rw [hρPoly_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [hρPoly_coeff, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    have hsmul : p.coeff ab.1 * (R₁.subtype (q.coeff ab.2)) =
        algebraMap R₁ F₁ (q.coeff ab.2) • p.coeff ab.1 := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply R₁ F₁ K, mul_comm]; rfl
    rw [hsmul, map_smul, smul_eq_mul, mul_comm]
  have hρPoly_map : ∀ q : MvPolynomial (Fin (N + 1)) R₁,
      ρPoly (MvPolynomial.map R₁.subtype q) = MvPolynomial.map (algebraMap R₁ F₁) q := by
    intro q
    ext s
    rw [hρPoly_coeff, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    have : R₁.subtype (q.coeff s) = algebraMap R₁ F₁ (q.coeff s) • (1 : K) := by
      rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply R₁ F₁ K]; rfl
    rw [this, map_smul, hρ1, smul_eq_mul, mul_one]
  have hF₁_eq : MvPolynomial.map (algebraMap R₁ F₁) f =
      ∑ t ∈ T'.attach, ρPoly (gcoef t.1) * MvPolynomial.map (algebraMap R₁ F₁) (cpre t) := by
    rw [← hρPoly_map f, ← hsum, hρPoly_sum T', ← Finset.sum_attach T']
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_eq_mul, ← hcpreEq t, hρPoly_mul_map]
  have hclearF : ∀ t : T', ∃ (d : R₁) (_ : d ≠ 0) (q : MvPolynomial (Fin (N + 1)) R₁),
      MvPolynomial.map (algebraMap R₁ F₁) q =
        MvPolynomial.C (algebraMap R₁ F₁ d) * ρPoly (gcoef t.1) := by
    intro t
    choose pair hden using fun s : (ρPoly (gcoef t.1)).support ↦
      IsLocalization.mk'_surjective (nonZeroDivisors R₁) ((ρPoly (gcoef t.1)).coeff s.1)
    let d : R₁ := ∏ s ∈ (ρPoly (gcoef t.1)).support.attach, ((pair s).2 : R₁)
    have hdne : d ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ nonZeroDivisors.ne_zero (pair s).2.2
    let q : MvPolynomial (Fin (N + 1)) R₁ :=
      ∑ s ∈ (ρPoly (gcoef t.1)).support.attach,
        MvPolynomial.monomial s.1
          ((pair s).1 * ∏ u ∈ (ρPoly (gcoef t.1)).support.attach.erase s, ((pair u).2 : R₁))
    refine ⟨d, hdne, q, ?_⟩
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum (ρPoly (gcoef t.1)), Finset.mul_sum]
    rw [← Finset.sum_attach (ρPoly (gcoef t.1)).support]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
    congr 1
    have hsplit : d = ((pair s).2 : R₁) *
        ∏ u ∈ (ρPoly (gcoef t.1)).support.attach.erase s, ((pair u).2 : R₁) :=
      (Finset.mul_prod_erase _ (fun u ↦ ((pair u).2 : R₁)) (Finset.mem_attach _ s)).symm
    rw [hsplit, map_mul, map_mul, ← hden s, mul_comm (algebraMap R₁ F₁ ((pair s).2 : R₁)),
      mul_assoc, IsLocalization.mk'_spec', mul_comm]
  choose dvec hdne qvec hqvec using hclearF
  let a : R₁ := ∏ t ∈ T'.attach, dvec t
  have hane : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ hdne t
  refine ⟨a, hane, ?_⟩
  have hEq : MvPolynomial.C a * f = ∑ t ∈ T'.attach,
      (MvPolynomial.C (∏ u ∈ T'.attach.erase t, dvec u) * qvec t) * cpre t := by
    apply MvPolynomial.map_injective (algebraMap R₁ F₁) (IsFractionRing.injective R₁ F₁)
    rw [map_mul, MvPolynomial.map_C, hF₁_eq, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_mul, map_mul, MvPolynomial.map_C, hqvec t]
    have hsplit : a = dvec t * ∏ u ∈ T'.attach.erase t, dvec u :=
      (Finset.mul_prod_erase _ dvec (Finset.mem_attach _ t)).symm
    rw [hsplit, map_mul, map_mul]
    ring
  rw [hEq]
  exact C₁.sum_mem fun t _ ↦ C₁.mul_mem_left _ (hcpre t)

/-- Step 1 of spreading out a cyclic step: lift `g_K` and homogeneous generators of `C_K` together
with witness equations `C₁ * ⟨g₁⟩ ≤ L₁` into a finitely generated `ℤ`-subring `R₁ ≥ R`. -/
private theorem exists_subring_lift_colon_step (R : Subring K) [Algebra.FiniteType ℤ R]
    {N e : ℕ}
    (L_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (g_K : MvPolynomial (Fin (N + 1)) K)
    (hg_K : g_K ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K e)
    (C_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (hcol : C_K.toIdeal =
      (L_R.toIdeal.map (MvPolynomial.map R.subtype)).colon (Ideal.span {g_K})) :
    ∃ (R₁ : Subring K) (_ : R ≤ R₁) (_ : Algebra.FiniteType ℤ R₁)
      (g₁ : MvPolynomial (Fin (N + 1)) R₁)
      (_ : g₁ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁ e)
      (_ : MvPolynomial.map R₁.subtype g₁ = g_K)
      (C₁ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁))
      (_ : C₁.toIdeal.map (MvPolynomial.map R₁.subtype) = C_K.toIdeal),
      C₁.toIdeal * Ideal.span {g₁} ≤
        L_R.toIdeal.map (MvPolynomial.map (Subring.inclusion ‹R ≤ R₁›)) := by
  classical
  obtain ⟨cList, hcList⟩ := exists_homogeneous_generators
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) C_K
  let L_K : Ideal (MvPolynomial (Fin (N + 1)) K) := L_R.toIdeal.map (MvPolynomial.map R.subtype)
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨lGens, hlGens⟩ := IsNoetherian.noetherian L_R.toIdeal
  have hLK_span : L_K = Ideal.span ((lGens.image (MvPolynomial.map R.subtype) : Finset _) :
      Set (MvPolynomial (Fin (N + 1)) K)) := by
    dsimp only [L_K]
    rw [← hlGens, Ideal.map_span, Finset.coe_image]
  have hwitness : ∀ p ∈ cList, ∃ w : lGens → MvPolynomial (Fin (N + 1)) K,
      (p.2 : MvPolynomial (Fin (N + 1)) K) * g_K =
        ∑ l : lGens, w l * MvPolynomial.map R.subtype l.1 := by
    intro p hp
    have hpC : (p.2 : MvPolynomial (Fin (N + 1)) K) ∈ C_K.toIdeal := by
      rw [hcList]
      exact Ideal.subset_span (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hmemL : (p.2 : MvPolynomial (Fin (N + 1)) K) * g_K ∈ L_K := by
      rw [hcol, Submodule.mem_colon] at hpC
      simpa [smul_eq_mul, mul_comm] using hpC g_K (Ideal.mem_span_singleton_self g_K)
    rw [hLK_span] at hmemL
    have hmem' : (p.2 : MvPolynomial (Fin (N + 1)) K) * g_K ∈
        Submodule.span (MvPolynomial (Fin (N + 1)) K)
          (Set.range fun l : lGens ↦ MvPolynomial.map R.subtype l.1) := by
      have hr : Set.range (fun l : lGens ↦ MvPolynomial.map R.subtype l.1) =
          (lGens.image (MvPolynomial.map R.subtype) : Set (MvPolynomial (Fin (N + 1)) K)) := by
        ext x; simp
      rwa [hr]
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem'
    exact ⟨w, hw.symm⟩
  let coeffSet (p : MvPolynomial (Fin (N + 1)) K) : Finset K := p.support.image p.coeff
  choose wfun hwfun using fun p : {p // p ∈ cList} ↦ hwitness p.1 p.2
  let T : Finset K :=
    coeffSet g_K ∪
      (cList.toFinset.attach.biUnion fun p ↦
        coeffSet p.1.2 ∪ Finset.univ.biUnion fun l : lGens ↦
          coeffSet (wfun ⟨p.1, List.mem_toFinset.mp p.2⟩ l))
  let R₁ : Subring K := R ⊔ Subring.closure (T : Set K)
  have hR₁_le : R ≤ R₁ := le_sup_left
  have hR₁_ft : Algebra.FiniteType ℤ R₁ := finiteType_sup_closure_finset R T
  obtain ⟨g₁, hg₁_map, hg₁_hom⟩ := exists_lift_mvPolynomial R₁ g_K fun s hs ↦
    (le_sup_right : Subring.closure (T : Set K) ≤ R₁) (Subring.subset_closure
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)))
  have hg₁_deg : g₁ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁ e := hg₁_hom e hg_K
  have hcLift_ex : ∀ p : {p // p ∈ cList}, ∃ q : MvPolynomial (Fin (N + 1)) R₁,
      MvPolynomial.map R₁.subtype q = p.1.2 ∧
      q ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁ p.1.1 := fun p ↦ by
    obtain ⟨q, hqm, hqh⟩ := exists_lift_mvPolynomial R₁ p.1.2 fun s hs ↦
      (le_sup_right : Subring.closure (T : Set K) ≤ R₁) (Subring.subset_closure
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨⟨p.1, List.mem_toFinset.mpr p.2⟩, Finset.mem_attach _ _,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)⟩)))
    exact ⟨q, hqm, hqh p.1.1 p.1.2.2⟩
  choose cLift hcLift_map hcLift_hom using hcLift_ex
  let C₁ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁) :=
    ⟨Ideal.span (Set.range cLift), Ideal.homogeneous_span _ _ fun _ hx ↦ by
      rcases hx with ⟨p, rfl⟩; exact ⟨p.1.1, hcLift_hom p⟩⟩
  have hC₁_map : C₁.toIdeal.map (MvPolynomial.map R₁.subtype) = C_K.toIdeal := by
    rw [hcList]
    change (Ideal.span (Set.range cLift)).map (MvPolynomial.map R₁.subtype) = _
    rw [Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p.1, p.2, (hcLift_map p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨cLift ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, hcLift_map ⟨p, hp⟩⟩
  let ι₁ : R →+* R₁ := Subring.inclusion hR₁_le
  let L₁ : Ideal (MvPolynomial (Fin (N + 1)) R₁) := L_R.toIdeal.map (MvPolynomial.map ι₁)
  refine ⟨R₁, hR₁_le, hR₁_ft, g₁, hg₁_deg, hg₁_map, C₁, hC₁_map, ?_⟩
  rw [Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_span_singleton] at hy
  obtain ⟨q, rfl⟩ := hy
  have hmul : x * (g₁ * q) = q * (x * g₁) := by ring
  rw [hmul]
  refine L₁.mul_mem_left q ?_
  change x ∈ Ideal.span (Set.range cLift) at hx
  refine Submodule.span_induction (p := fun z _ ↦ z * g₁ ∈ L₁) ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [smul_eq_mul, mul_assoc]; exact L₁.mul_mem_left r ha) hx
  rintro _ ⟨p, rfl⟩
  have hwLift_ex : ∀ l : lGens, ∃ q : MvPolynomial (Fin (N + 1)) R₁,
      MvPolynomial.map R₁.subtype q = wfun p l := fun l ↦ by
    obtain ⟨q, hqm, _⟩ := exists_lift_mvPolynomial R₁ (wfun p l) fun s hs ↦
      (le_sup_right : Subring.closure (T : Set K) ≤ R₁) (Subring.subset_closure
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨⟨p.1, List.mem_toFinset.mpr p.2⟩, Finset.mem_attach _ _,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨l, Finset.mem_univ l, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩)⟩)))
    exact ⟨q, hqm⟩
  choose wLift hwLift using hwLift_ex
  have hEq : cLift p * g₁ = ∑ l : lGens, wLift l * MvPolynomial.map ι₁ l.1 := by
    apply MvPolynomial.map_injective R₁.subtype Subtype.val_injective
    rw [map_mul, hcLift_map, hg₁_map, map_sum, hwfun p]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, hwLift l, MvPolynomial.map_map]
    rfl
  rw [hEq]
  refine L₁.sum_mem fun l _ ↦ L₁.mul_mem_left _ (Ideal.mem_map_of_mem _ ?_)
  exact hlGens ▸ Ideal.subset_span l.2

/-- If `0 → A[X]/C --(· g)--> A[X]/L → A[X]/(L ⊔ ⟨g⟩) → 0` is exact and the quotient
`A[X]/(L ⊔ ⟨g⟩)` is flat over `A`, then for every ring homomorphism `φ : A →+* B`,
`f * g_B ∈ L_B ↔ f ∈ C_B`. -/
private theorem baseChange_colon_iff_of_flat_quotient {A B : Type u} [CommRing A] [CommRing B]
    {N : ℕ}
    (C L : Ideal (MvPolynomial (Fin (N + 1)) A)) (g : MvPolynomial (Fin (N + 1)) A)
    (hCg : C * Ideal.span {g} ≤ L)
    (hinj : ∀ f : MvPolynomial (Fin (N + 1)) A, f * g ∈ L → f ∈ C)
    (hflat : Module.Flat A (MvPolynomial (Fin (N + 1)) A ⧸ (L ⊔ Ideal.span {g})))
    (φ : A →+* B) (f : MvPolynomial (Fin (N + 1)) B) :
    f * MvPolynomial.map φ g ∈ L.map (MvPolynomial.map φ) ↔ f ∈ C.map (MvPolynomial.map φ) := by
  let _ : Algebra A B := φ.toAlgebra
  let L' : Ideal (MvPolynomial (Fin (N + 1)) A) := L ⊔ Ideal.span {g}
  constructor
  · intro hfg
    let μ : (MvPolynomial (Fin (N + 1)) A ⧸ C) →ₗ[A] (MvPolynomial (Fin (N + 1)) A ⧸ L) :=
      (C.liftQ (L.mkQ ∘ₗ LinearMap.mulRight _ g) fun c hc ↦ by
        change Ideal.Quotient.mk L (c * g) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hCg (Ideal.mul_mem_mul hc (Ideal.mem_span_singleton_self g))).restrictScalars A
    let π : (MvPolynomial (Fin (N + 1)) A ⧸ L) →ₗ[A] (MvPolynomial (Fin (N + 1)) A ⧸ L') :=
      (L.liftQ L'.mkQ fun c hc ↦ by
        change Ideal.Quotient.mk L' c = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact (le_sup_left : L ≤ L') hc).restrictScalars A
    have hμ_inj : Function.Injective μ := by
      intro x y hxy
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq]
      apply hinj
      rw [sub_mul, ← Ideal.Quotient.eq]
      exact hxy
    have hπ_surj : Function.Surjective π := fun y ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk L p, rfl⟩
    have hexact : Function.Exact μ π := by
      intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      constructor
      · intro hp
        have hp' : p ∈ L ⊔ Ideal.span {g} := Ideal.Quotient.eq_zero_iff_mem.mp hp
        rw [Submodule.mem_sup] at hp'
        obtain ⟨l, hl, s, hs, rfl⟩ := hp'
        rw [Ideal.mem_span_singleton] at hs
        obtain ⟨q, rfl⟩ := hs
        refine ⟨Ideal.Quotient.mk C q, ?_⟩
        change Ideal.Quotient.mk L (q * g) = Ideal.Quotient.mk L (l + g * q)
        rw [Ideal.Quotient.eq]
        have hsub : q * g - (l + g * q) = -l := by ring
        rw [hsub]
        exact L.neg_mem hl
      · rintro ⟨x, hx⟩
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hpq : q * g - p ∈ L := Ideal.Quotient.eq.mp hx
        have hp_mem : p ∈ L' := by
          have h1 : q * g ∈ L' :=
            (le_sup_right : Ideal.span {g} ≤ L')
              (Ideal.mul_mem_left _ q (Ideal.mem_span_singleton_self g))
          have h2 : q * g - p ∈ L' := (le_sup_left : L ≤ L') hpq
          simpa using L'.sub_mem h1 h2
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
    have hinjB : Function.Injective (μ.lTensor B) :=
      LinearMap.lTensor_injective_of_exact_of_flat π hπ_surj μ hμ_inj hexact B
    exact mem_ideal_map_of_lTensor_mulRight_injective (A := A) (B := B) μ (fun _ ↦ rfl) hinjB f hfg
  · intro hf
    have hle : C.map (MvPolynomial.map φ) * Ideal.span {MvPolynomial.map φ g} ≤
        L.map (MvPolynomial.map φ) := by
      have : Ideal.span {MvPolynomial.map φ g} = (Ideal.span {g}).map (MvPolynomial.map φ) := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [this, ← Ideal.map_mul]
      exact Ideal.map_mono hCg
    exact hle (Ideal.mul_mem_mul hf (Ideal.mem_span_singleton_self _))

/-- Spread out a single homogeneous cyclic step
`0 → (K[X]/C)(-e) --(· g)--> K[X]/L → K[X]/L' → 0` to an enlarged finite-type `ℤ`-subring `R' ≥ R`
in `K` such that over **every** commutative `R'`-algebra `B` (via any ring hom `R' →+* B`), the
base-changed sequence `0 → B[X]/C_B --(· g_B)--> B[X]/L_B → B[X]/L'_B → 0` is exact. -/
theorem exists_subring_spreadOut_cyclic_step (R : Subring K) [Algebra.FiniteType ℤ R]
    {N e : ℕ}
    (L_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (g_K : MvPolynomial (Fin (N + 1)) K)
    (hg_K : g_K ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K e)
    (C_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (hcol : C_K.toIdeal =
      (L_R.toIdeal.map (MvPolynomial.map R.subtype)).colon (Ideal.span {g_K})) :
    ∃ (R' : Subring K) (_ : R ≤ R') (_ : Algebra.FiniteType ℤ R')
      (g_R' : MvPolynomial (Fin (N + 1)) R')
      (_ : g_R' ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' e)
      (_ : MvPolynomial.map R'.subtype g_R' = g_K)
      (C_R' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R'))
      (_ : C_R'.toIdeal.map (MvPolynomial.map R'.subtype) = C_K.toIdeal),
      let ι : R →+* R' := Subring.inclusion ‹R ≤ R'›
      let L_R' : Ideal (MvPolynomial (Fin (N + 1)) R') := L_R.toIdeal.map (MvPolynomial.map ι)
      C_R'.toIdeal * Ideal.span {g_R'} ≤ L_R' ∧
      (∀ (B : Type u) [CommRing B] (φ : R' →+* B),
        let L_B := L_R'.map (MvPolynomial.map φ)
        let C_B := C_R'.toIdeal.map (MvPolynomial.map φ)
        let g_B := MvPolynomial.map φ g_R'
        ∀ f : MvPolynomial (Fin (N + 1)) B, f * g_B ∈ L_B ↔ f ∈ C_B) := by
  classical
  -- Step 1: Lift `g_K` and `C_K` with witness relations into a finite-type `ℤ`-subring `R₁ ≥ R`.
  obtain ⟨R₁, hR₁_le, hR₁_ft, g₁, hg₁_deg, hg₁_map, C₁, hC₁_map, hC₁g₁⟩ :=
    exists_subring_lift_colon_step R L_R g_K hg_K C_K hcol
  have _ : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing ℤ R₁
  let L_K : Ideal (MvPolynomial (Fin (N + 1)) K) := L_R.toIdeal.map (MvPolynomial.map R.subtype)
  let ι₁ : R →+* R₁ := Subring.inclusion hR₁_le
  let L₁ : Ideal (MvPolynomial (Fin (N + 1)) R₁) := L_R.toIdeal.map (MvPolynomial.map ι₁)
  -- Step 2: Kill `ker(μ₁' : R₁[X]/C₁ → R₁[X]/L₁)` by inverting one nonzero `a₁ ∈ R₁`.
  let μ₁' : (MvPolynomial (Fin (N + 1)) R₁ ⧸ C₁.toIdeal) →ₗ[MvPolynomial (Fin (N + 1)) R₁]
      (MvPolynomial (Fin (N + 1)) R₁ ⧸ L₁) :=
    C₁.toIdeal.liftQ (L₁.mkQ ∘ₗ LinearMap.mulRight _ g₁)
      (fun c hc ↦ by
        change Ideal.Quotient.mk L₁ (c * g₁) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hC₁g₁ (Ideal.mul_mem_mul hc (Ideal.mem_span_singleton_self g₁)))
  have hker_fg : (LinearMap.ker μ₁').FG := IsNoetherian.noetherian _
  obtain ⟨kerS, hkerS⟩ := hker_fg
  have hkill : ∀ q ∈ kerS, ∃ a : R₁, a ≠ 0 ∧ (a : R₁) • q = 0 := by
    intro q hq
    have hqker : q ∈ LinearMap.ker μ₁' := hkerS ▸ Submodule.subset_span hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hfg : f * g₁ ∈ L₁ := by
      change Ideal.Quotient.mk L₁ (f * g₁) = 0 at hqker
      exact Ideal.Quotient.eq_zero_iff_mem.mp hqker
    have hfK : MvPolynomial.map R₁.subtype f ∈ C₁.toIdeal.map (MvPolynomial.map R₁.subtype) := by
      rw [hC₁_map, hcol, Submodule.mem_colon]
      intro y hy
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      have hsub : L₁.map (MvPolynomial.map R₁.subtype) = L_K :=
        ideal_map_mvPolynomial_map ι₁ R₁.subtype L_R.toIdeal
      have hmul : MvPolynomial.map R₁.subtype f • (g_K * r) =
          r * MvPolynomial.map R₁.subtype (f * g₁) := by
        rw [smul_eq_mul, map_mul, hg₁_map]
        ring
      rw [hmul, ← show L₁.map (MvPolynomial.map R₁.subtype) =
          L_R.toIdeal.map (MvPolynomial.map R.subtype) from hsub]
      exact Ideal.mul_mem_left _ r (Ideal.mem_map_of_mem _ hfg)
    obtain ⟨a, hane, haf⟩ := exists_annihilator_of_mem_ideal_map_subtype R₁ C₁.toIdeal f hfK
    refine ⟨a, hane, ?_⟩
    change Ideal.Quotient.mk C₁.toIdeal (a • f) = 0
    rw [MvPolynomial.smul_eq_C_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr haf
  choose avec hane hakill using fun q : kerS ↦ hkill q.1 q.2
  let a₁ : R₁ := ∏ q ∈ kerS.attach, avec q
  have ha₁_ne : a₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ hane q
  let R₂ : Subring K := R₁ ⊔ Subring.closure {(a₁ : K)⁻¹}
  have hR₁R₂ : R₁ ≤ R₂ := le_sup_left
  have hR₂_ft : Algebra.FiniteType ℤ R₂ := finiteType_sup_closure_singleton R₁ (a₁ : K)⁻¹
  let ι₁₂ : R₁ →+* R₂ := Subring.inclusion hR₁R₂
  let _ : Algebra R₁ R₂ := ι₁₂.toAlgebra
  have hloc₁₂ : IsLocalization.Away a₁ R₂ := isLocalization_away_adjoin_inv R₁ ha₁_ne
  -- Step 3: Make `R₂[X] / (L₂ ⊔ ⟨g₂⟩)` flat by inverting one more `a₂ ∈ R₂ \ {0}`.
  let L₂ : Ideal (MvPolynomial (Fin (N + 1)) R₂) := L₁.map (MvPolynomial.map ι₁₂)
  let g₂ : MvPolynomial (Fin (N + 1)) R₂ := MvPolynomial.map ι₁₂ g₁
  obtain ⟨a₂, ha₂_ne, hflat⟩ := exists_subring_flat_quotient R₂ (L₂ ⊔ Ideal.span {g₂})
  let R' : Subring K := R₂ ⊔ Subring.closure {(a₂ : K)⁻¹}
  have hR₂R' : R₂ ≤ R' := le_sup_left
  have hRR' : R ≤ R' := hR₁_le.trans (hR₁R₂.trans hR₂R')
  have hR'_ft : Algebra.FiniteType ℤ R' := finiteType_sup_closure_singleton R₂ (a₂ : K)⁻¹
  let ι₂' : R₂ →+* R' := Subring.inclusion hR₂R'
  let ι₁' : R₁ →+* R' := ι₂'.comp ι₁₂
  let ι : R →+* R' := Subring.inclusion hRR'
  let _ : Algebra R₂ R' := ι₂'.toAlgebra
  let _ : Algebra R₁ R' := ι₁'.toAlgebra
  have _ : IsScalarTower R₁ R₂ R' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hloc₂' : IsLocalization.Away a₂ R' := isLocalization_away_adjoin_inv R₂ ha₂_ne
  have hflat₁' : Module.Flat R₁ R' :=
    have _ : Module.Flat R₁ R₂ := IsLocalization.flat R₂ (Submonoid.powers a₁)
    have _ : Module.Flat R₂ R' := IsLocalization.flat R' (Submonoid.powers a₂)
    Module.Flat.trans R₁ R₂ R'
  let g_R' : MvPolynomial (Fin (N + 1)) R' := MvPolynomial.map ι₁' g₁
  have hg_R'_deg : g_R' ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' e :=
    MvPolynomial.IsHomogeneous.map hg₁_deg ι₁'
  have hg_R'_map : MvPolynomial.map R'.subtype g_R' = g_K := by
    rw [MvPolynomial.map_map]
    exact hg₁_map
  let C_R' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R') :=
    ⟨C₁.toIdeal.map (MvPolynomial.map ι₁'), by
      obtain ⟨gs, hgs⟩ := exists_homogeneous_generators
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₁) C₁
      rw [hgs, Ideal.map_span]
      refine Ideal.homogeneous_span _ _ ?_
      rintro _ ⟨_, hmem, rfl⟩
      rw [Set.mem_ofPred_eq, List.mem_map] at hmem
      obtain ⟨p, _, rfl⟩ := hmem
      exact ⟨p.1, MvPolynomial.IsHomogeneous.map p.2.2 ι₁'⟩⟩
  have hC_R'_map : C_R'.toIdeal.map (MvPolynomial.map R'.subtype) = C_K.toIdeal := by
    change (C₁.toIdeal.map (MvPolynomial.map ι₁')).map (MvPolynomial.map R'.subtype) = _
    rw [ideal_map_mvPolynomial_map]
    exact hC₁_map
  let L_R' : Ideal (MvPolynomial (Fin (N + 1)) R') := L_R.toIdeal.map (MvPolynomial.map ι)
  have hL_R'_eq : L_R' = L₁.map (MvPolynomial.map ι₁') :=
    (ideal_map_mvPolynomial_map ι₁ ι₁' L_R.toIdeal).symm
  have hC_R'_g : C_R'.toIdeal * Ideal.span {g_R'} ≤ L_R' := by
    rw [hL_R'_eq]
    have : Ideal.span {g_R'} = (Ideal.span {g₁}).map (MvPolynomial.map ι₁') := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [this, ← Ideal.map_mul]
    exact Ideal.map_mono hC₁g₁
  -- Verify `0 → R'[X]/C_R' --(· g_R')--> R'[X]/L_R' → R'[X]/(L_R' ⊔ ⟨g_R'⟩) → 0` is exact!
  let L'_R' : Ideal (MvPolynomial (Fin (N + 1)) R') := L_R' ⊔ Ideal.span {g_R'}
  have hL'_eq : L'_R' = (L₂ ⊔ Ideal.span {g₂}).map (MvPolynomial.map ι₂') := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    dsimp only [L'_R']
    congr 1
    · rw [hL_R'_eq]
      exact (ideal_map_mvPolynomial_map ι₁₂ ι₂' L₁).symm
    · dsimp only [g_R', g₂]
      rw [MvPolynomial.map_map]
  have hflatL' : Module.Flat R' (MvPolynomial (Fin (N + 1)) R' ⧸ L'_R') := by
    rwa [hL'_eq]
  have hμ'_inj : ∀ f : MvPolynomial (Fin (N + 1)) R', f * g_R' ∈ L_R' → f ∈ C_R'.toIdeal := by
    have hμ'base : Function.Injective ((μ₁'.restrictScalars R₁).lTensor R') := by
      have hker_zero : ∀ z : R' ⊗[R₁] ((LinearMap.ker μ₁').restrictScalars R₁), z = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul r' x =>
          have hx : x.1 ∈ Submodule.span (MvPolynomial (Fin (N + 1)) R₁) (kerS : Set _) := by
            have hx0 : x.1 ∈ LinearMap.ker μ₁' := x.2
            rwa [hkerS]
          have hkill_a₁ : a₁ • x.1 = 0 := by
            refine Submodule.span_induction (p := fun y _ ↦ a₁ • y = 0) ?_ (by simp)
              (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [smul_add, h₁, h₂, add_zero])
              (fun p y _ hy ↦ by rw [smul_comm, hy, smul_zero]) hx
            intro y hy
            have hsplit : a₁ = avec ⟨y, hy⟩ * ∏ u ∈ kerS.attach.erase ⟨y, hy⟩, avec u :=
              (Finset.mul_prod_erase _ avec (Finset.mem_attach _ ⟨y, hy⟩)).symm
            rw [hsplit, mul_comm, mul_smul, hakill ⟨y, hy⟩, smul_zero]
          obtain ⟨u, hu⟩ : IsUnit (ι₁' a₁) :=
            (IsLocalization.Away.algebraMap_isUnit (S := R₂) a₁).map ι₂'
          have : r' ⊗ₜ[R₁] x = (r' * ((u⁻¹ : (↥R')ˣ) : ↥R')) ⊗ₜ[R₁] (a₁ • x) := by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
            change r' ⊗ₜ[R₁] x =
              (ι₁' a₁ * (r' * ((u⁻¹ : (↥R')ˣ) : ↥R'))) ⊗ₜ[R₁] x
            have hmul1 : ι₁' a₁ * (r' * ((u⁻¹ : (↥R')ˣ) : ↥R')) = r' := by
              rw [← hu]
              calc (u : ↥R') * (r' * ((u⁻¹ : (↥R')ˣ) : ↥R'))
                  = r' * ((u : ↥R') * ((u⁻¹ : (↥R')ˣ) : ↥R')) := by ring
                _ = r' := by rw [Units.mul_inv, mul_one]
            rw [hmul1]
          rw [this, show a₁ • x = 0 from Subtype.ext hkill_a₁, TensorProduct.tmul_zero]
        | add z₁ z₂ h₁ h₂ => rw [h₁, h₂, add_zero]
      have hker_eq : LinearMap.ker ((μ₁'.restrictScalars R₁).lTensor R') = ⊥ := by
        rw [eq_bot_iff]
        intro z hz
        have hexact : Function.Exact ((LinearMap.ker μ₁').restrictScalars R₁).subtype
            (μ₁'.restrictScalars R₁) := fun x ↦ by
          change μ₁' x = 0 ↔ x ∈ Set.range ((LinearMap.ker μ₁').restrictScalars R₁).subtype
          constructor
          · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
          · rintro ⟨⟨_, hy⟩, rfl⟩; exact hy
        have hlt2 : Function.Exact
            ((((LinearMap.ker μ₁').restrictScalars R₁).subtype).lTensor R')
            ((μ₁'.restrictScalars R₁).lTensor R') :=
          Module.Flat.lTensor_exact R' hexact
        obtain ⟨w, rfl⟩ := (hlt2 z).mp hz
        rw [hker_zero w, map_zero]
        exact Submodule.zero_mem _
      exact LinearMap.ker_eq_bot.mp hker_eq
    intro f hfg
    have hfg' : f * MvPolynomial.map (algebraMap R₁ R') g₁ ∈
        L₁.map (MvPolynomial.map (algebraMap R₁ R')) := by
      change f * MvPolynomial.map ι₁' g₁ ∈ L₁.map (MvPolynomial.map ι₁')
      rw [← hL_R'_eq]
      exact hfg
    exact mem_ideal_map_of_lTensor_mulRight_injective (A := R₁) (B := R')
      (μ₁'.restrictScalars R₁) (fun _ ↦ rfl) hμ'base f hfg'
  refine ⟨R', hRR', hR'_ft, g_R', hg_R'_deg, hg_R'_map, C_R', hC_R'_map, hC_R'_g, ?_⟩
  intro B _ φ
  exact baseChange_colon_iff_of_flat_quotient C_R'.toIdeal L_R' g_R' hC_R'_g hμ'_inj hflatL' φ

end SubringSpreadOut

end AlgebraicGeometry
