/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveDeltaAlgebra
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceChart
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularBlowupDim

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.Ideal.AffineBlowup
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Local 1D `δ`-Drop and 3D Space-Curve Strict-Transform Chart Geometry

This file proves the dimension-free 1-dimensional local domain `δ`-drop theorem and the 3D
strict-transform chart geometry, closed-point existence, and N-1 preservation theorems needed by
`SpaceCurveOrder.lean` and `SpaceCurveDelta.lean`:

1. **Dimension-free 1D local domain blowup `δ`-drop** (`isN1_of_ringEquiv`,
   `sum_delta_over_localizations_lt`):
   For a 1-dimensional N-1 local domain `(A, 𝔪)` that is not regular, the canonical endomorphism
   overring `E = End_A(𝔪)` satisfies `A < E ≤ Ã = integralClosure A K` and `E ≤ B` for every
   local overring `B` containing `End_A(𝔪)`. Using the conductor of `Ã` over `A` and the Chinese
   Remainder Theorem on the semilocal Dedekind domain `Ã`, the intersection `R = Ã ∩ ⋂_{B ∈ ℬ} B`
   satisfies `E ≤ R ≤ Ã` and localizes to every `B ∈ ℬ` at pairwise distinct maximal ideals,
   yielding `∑_{B ∈ ℬ} deltaInvariant B < deltaInvariant A` via
   `CurveDeltaAlgebra.sum_deltaInvariant_atPrime_lt`.

2. **3D strict-transform chart geometry and N-1 preservation**
   (`affineBlowup_dim3_strictTransform_props`, `strictTransformSubalgebra_props`,
   `exists_strictTransform_closed_point_dim3`, `isN1_strictTransform_dim3`):
   Specializes to a 3D regular local ring `S` with height-2 N-1 prime `p`.
-/

@[expose] public section

open IsLocalRing TauCeti.Localization

namespace AlgebraicGeometry

universe u

/-! ### Section 1: Dimension-free 1D local domain blowup `δ`-drop and N-1 stability -/

section LocalDomainDeltaDrop

/-- Transport `TauCeti.Ring.IsN1` along a ring isomorphism between domains. -/
theorem isN1_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁]
    [CommRing R₂] [IsDomain R₂] [TauCeti.Ring.IsN1 R₂] (e : R₁ ≃+* R₂) :
    TauCeti.Ring.IsN1 R₁ := by
  classical
  let K := FractionRing R₂
  let _ : Algebra R₁ K := ((algebraMap R₂ K).comp e.toRingHom).toAlgebra
  have _ : FaithfulSMul R₁ K :=
    (faithfulSMul_iff_algebraMap_injective R₁ K).mpr fun _ _ h ↦
      e.injective (IsFractionRing.injective R₂ K h)
  have _ : IsFractionRing R₁ K := IsFractionRing.of_field R₁ K fun z ↦ by
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective R₂ z
    exact ⟨e.symm x, e.symm y, by
      change algebraMap R₂ K x / algebraMap R₂ K y =
        algebraMap R₂ K (e (e.symm x)) / algebraMap R₂ K (e (e.symm y))
      simp⟩
  have _ : Module.Finite R₂ (integralClosure R₂ K) :=
    TauCeti.Ring.IsN1.finite_integralClosure K
  have hEq : (integralClosure R₁ K : Set K) = (integralClosure R₂ K : Set K) := Set.ext fun z ↦
    ⟨fun ⟨f, hfm, hfe⟩ ↦ ⟨f.map e.toRingHom, hfm.map _, by rw [Polynomial.eval₂_map]; exact hfe⟩,
     fun ⟨f, hfm, hfe⟩ ↦ ⟨f.map e.symm.toRingHom, hfm.map _, by
       rw [Polynomial.eval₂_map]
       convert hfe using 2
       ext x
       exact congrArg (algebraMap R₂ K) (e.apply_symm_apply x)⟩⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R₂) (M := integralClosure R₂ K)
  let s₁ : Finset (integralClosure R₁ K) :=
    s.image (fun x ↦ ⟨x.1, (Set.ext_iff.mp hEq x.1).mpr x.2⟩)
  have _ : Module.Finite R₁ (integralClosure R₁ K) := Module.finite_def.mpr
    ⟨s₁, eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦
      Submodule.span_induction
        (p := fun x _ ↦ (⟨x.1, (Set.ext_iff.mp hEq x.1).mpr x.2⟩ : integralClosure R₁ K) ∈
          Submodule.span R₁ (s₁ : Set (integralClosure R₁ K)))
        (fun _ hx ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))
        (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
        (fun b x _ hx ↦ by
          have : (⟨(b • x : integralClosure R₂ K).1,
              (Set.ext_iff.mp hEq (b • x).1).mpr (b • x).2⟩ : integralClosure R₁ K) =
              (e.symm b) • ⟨x.1, (Set.ext_iff.mp hEq x.1).mpr x.2⟩ := Subtype.ext (by
            change (b • x : integralClosure R₂ K).1 =
              ((e.symm b) • (⟨x.1, (Set.ext_iff.mp hEq x.1).mpr x.2⟩ : integralClosure R₁ K)).1
            rw [Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_mul]
            change algebraMap R₂ K b * x.1 = algebraMap R₂ K (e (e.symm b)) * x.1
            simp)
          rw [this]; exact Submodule.smul_mem _ _ hx)
        (hs.symm ▸ Submodule.mem_top :
          (⟨z, (Set.ext_iff.mp hEq z).mp hz⟩ : integralClosure R₂ K) ∈ _)⟩
  exact TauCeti.Ring.IsN1.of_finite_integralClosure K

private lemma le_ringKrullDim_of_ltSeries {R : Type u} [CommRing R]
    (s : LTSeries (PrimeSpectrum R)) : (s.length : WithBot ℕ∞) ≤ ringKrullDim R := by
  have _ : Nonempty (PrimeSpectrum R) := ⟨s 0⟩
  rw [ringKrullDim, Order.krullDim_eq_iSup_length]
  exact WithBot.coe_le_coe.mpr
    (le_iSup (fun t : LTSeries (PrimeSpectrum R) ↦ (t.length : ℕ∞)) s)

theorem maximal_ne_bot_of_dim_one {R : Type u} [CommRing R] (hdim : ringKrullDim R = 1)
    {M : Ideal R} (hM : M.IsMaximal) : M ≠ ⊥ := fun h0 ↦ by
  have h0' : (⊥ : Ideal R).IsMaximal := h0 ▸ hM
  have hf : IsField R := (RingEquiv.quotientBot R).symm.toMulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient ⊥).mp h0')
  rw [ringKrullDim_eq_zero_of_isField hf] at hdim; exact absurd hdim (by decide)

private lemma maximalIdeal_ne_bot_of_dim_one {R : Type u} [CommRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) : maximalIdeal R ≠ ⊥ :=
  maximal_ne_bot_of_dim_one hdim (IsLocalRing.maximalIdeal.isMaximal R)

private lemma isFractionRing_of_subalgebra {A : Type u} [CommRing A] [IsDomain A]
    (S : Subalgebra A (FractionRing A)) :
    have _ : FaithfulSMul S (FractionRing A) :=
      (faithfulSMul_iff_algebraMap_injective S (FractionRing A)).mpr Subtype.val_injective
    IsFractionRing S (FractionRing A) :=
  IsFractionRing.of_field S (FractionRing A) fun z ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
    exact ⟨algebraMap A S a, algebraMap A S b, rfl⟩

/-- In a DVR `V`, divisibility is total: for any `u v : V`, either `u ∣ v` or `v ∣ u`. -/
theorem dvr_dvd_total {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (u v : V) : (u ∣ v) ∨ (v ∣ u) := by
  by_cases hu : u = 0
  · exact Or.inr (hu ▸ dvd_zero v)
  by_cases hv : v = 0
  · exact Or.inl (hv ▸ dvd_zero u)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨k₁, u₁, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hu hϖ
  obtain ⟨k₂, u₂, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hv hϖ
  rcases le_total k₁ k₂ with hle | hle
  · refine Or.inl ⟨↑u₁⁻¹ * ↑u₂ * ϖ ^ (k₂ - k₁), ?_⟩
    rw [show ↑u₁ * ϖ ^ k₁ * (↑u₁⁻¹ * ↑u₂ * ϖ ^ (k₂ - k₁)) =
        (↑u₁ * ↑u₁⁻¹) * ↑u₂ * (ϖ ^ k₁ * ϖ ^ (k₂ - k₁)) by ring,
      Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_cancel' hle]
  · refine Or.inr ⟨↑u₂⁻¹ * ↑u₁ * ϖ ^ (k₁ - k₂), ?_⟩
    rw [show ↑u₂ * ϖ ^ k₂ * (↑u₂⁻¹ * ↑u₁ * ϖ ^ (k₁ - k₂)) =
        (↑u₂ * ↑u₂⁻¹) * ↑u₁ * (ϖ ^ k₂ * ϖ ^ (k₁ - k₂)) by ring,
      Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_cancel' hle]

/-- A maximal ideal of the integral closure `Ã` of a 1D Noetherian local N-1 domain `A` in `K` is
nonzero, and `Ã` is a 1D Noetherian Dedekind domain with finitely many maximal ideals. -/
theorem integralClosure_dedekind_and_finite_max {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [TauCeti.Ring.IsN1 A] (hdim : ringKrullDim A = 1) :
    let K := FractionRing A
    let A_ic := integralClosure A K
    Module.Finite A A_ic ∧ IsNoetherianRing A_ic ∧ IsFractionRing A_ic K ∧
    Algebra.IsIntegral A A_ic ∧ FaithfulSMul A A_ic ∧ ringKrullDim A_ic = 1 ∧
    IsDedekindDomain A_ic ∧ Set.Finite { M : Ideal A_ic | M.IsMaximal } := by
  intro K A_ic
  have hfin : Module.Finite A A_ic := TauCeti.Ring.IsN1.finite_integralClosure K
  have hnoeth : IsNoetherianRing A_ic := IsNoetherianRing.of_finite A A_ic
  have hfrac : IsFractionRing A_ic K := integralClosure.isFractionRing_of_finite_extension K K
  have hint : Algebra.IsIntegral A A_ic := Algebra.IsIntegral.of_finite A A_ic
  have hfaith : FaithfulSMul A A_ic :=
    (faithfulSMul_iff_algebraMap_injective A A_ic).mpr fun _ _ h ↦
      IsFractionRing.injective A K (congrArg Subtype.val h)
  have hdim_ic : ringKrullDim A_ic = 1 := by
    rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A) (S := A_ic)]; exact hdim
  have hdimLE : Ring.DimensionLEOne A_ic := ⟨fun {q} hq0 hq_prime ↦ by
    by_contra hnot
    obtain ⟨m, hm_max, hqm⟩ := Ideal.exists_le_maximal q hq_prime.ne_top
    have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A_ic := le_ringKrullDim_of_ltSeries (R := A_ic)
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨q, hq_prime⟩, ⟨m, hm_max.isPrime⟩]
        step := fun i ↦ by
          fin_cases i
          · exact bot_lt_iff_ne_bot.mpr hq0
          · exact lt_of_le_of_ne hqm fun h ↦ hnot (h ▸ hm_max) }
    rw [hdim_ic] at h2; exact absurd h2 (by decide)⟩
  have hded : IsDedekindDomain A_ic :=
    (isDedekindDomain_iff A_ic K).mpr ⟨inferInstance, inferInstance, hdimLE,
      fun {_} hx ↦ IsIntegrallyClosedIn.isIntegral_iff.mp hx⟩
  have hfin_max : Set.Finite { M : Ideal A_ic | M.IsMaximal } := by
    let I₀ : Ideal A_ic := (maximalIdeal A).map (algebraMap A A_ic)
    have hI₀_ne : I₀ ≠ ⊥ := fun hbot ↦ by
      obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (maximalIdeal_ne_bot_of_dim_one hdim)
      have h0 : algebraMap A A_ic m = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ hm)
      exact hm0 (IsFractionRing.injective A K ((congrArg Subtype.val h0).trans (map_zero _).symm))
    refine (I₀.finite_minimalPrimes_of_isNoetherianRing A_ic).subset fun M hM ↦ ?_
    have _ : M.IsMaximal := hM
    have hM_comap : M.comap (algebraMap A A_ic) = maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
        (algebraMap A A_ic) (Algebra.IsIntegral.isIntegral (R := A)) M)
    refine ⟨⟨hM.isPrime, Ideal.map_le_iff_le_comap.mpr hM_comap.ge⟩, fun P ⟨hP, hI₀P⟩ hPM ↦ ?_⟩
    have hP0 : P ≠ ⊥ := fun h0 ↦ hI₀_ne (le_bot_iff.mp (h0 ▸ hI₀P))
    exact ((hdimLE.maximalOfPrime hP0 hP).eq_of_le hM.ne_top hPM).ge
  exact ⟨hfin, hnoeth, hfrac, hint, hfaith, hdim_ic, hded, hfin_max⟩

/-- Existence of a nonzero conductor element `c ∈ A` clearing denominators of `Ã` into `A`. -/
private lemma exists_conductor_elem {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [TauCeti.Ring.IsN1 A] :
    ∃ c : A, c ≠ 0 ∧
      ∀ y ∈ integralClosure A (FractionRing A),
        ∃ a : A, algebraMap A (FractionRing A) c * y = algebraMap A (FractionRing A) a := by
  classical
  let K := FractionRing A
  let A_ic := integralClosure A K
  have _ : Module.Finite A A_ic := TauCeti.Ring.IsN1.finite_integralClosure K
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := A_ic)
  have hrep : ∀ y : A_ic, ∃ a b : A, b ≠ 0 ∧
      algebraMap A K b * y.1 = algebraMap A K a := fun y ↦ by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A y.1
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK0 : algebraMap A K b ≠ 0 := fun h0 ↦
      hb0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
    exact ⟨a, b, hb0, by rw [← hab, mul_div_cancel₀ _ hbK0]⟩
  choose num den hden0 hden_eq using hrep
  let c : A := ∏ y ∈ s, den y
  refine ⟨c, Finset.prod_ne_zero_iff.mpr fun y _ ↦ hden0 y, fun z hz ↦ ?_⟩
  have hmem : (⟨z, hz⟩ : A_ic) ∈ Submodule.span A (s : Set A_ic) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction
    (p := fun w _ ↦ ∃ a : A, algebraMap A K c * w.1 = algebraMap A K a)
    (fun y hy ↦ ⟨(∏ w ∈ s.erase y, den w) * num y, by
      have hc_eq : c = (∏ w ∈ s.erase y, den w) * den y := by
        dsimp only [c]; rw [mul_comm, Finset.mul_prod_erase s den hy]
      rw [hc_eq, map_mul, mul_assoc, hden_eq y, ← map_mul]⟩)
    ⟨0, by simp⟩
    (fun _ _ _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂, by
      change algebraMap A K c * (_ + _) = _; rw [mul_add, ha₁, ha₂, map_add]⟩)
    (fun r w _ ⟨a, ha⟩ ↦ ⟨r * a, by
      rw [Subalgebra.coe_smul, Algebra.smul_def, ← mul_assoc,
        mul_comm (algebraMap A K c), mul_assoc, ha, ← map_mul]⟩) hmem

/-- Product subalgebra `B · Ã ⊆ K` generated as a `B`-module by `Ã` inside `K`. -/
noncomputable def prodSubalgebra {A : Type u} [CommRing A]
    (B : Subalgebra A (FractionRing A)) : Subalgebra A (FractionRing A) where
  carrier := (Submodule.span B (integralClosure A (FractionRing A) : Set (FractionRing A)) :
    Set (FractionRing A))
  mul_mem' {x y} hx hy := Submodule.span_induction₂
    (p := fun x y _ _ ↦ x * y ∈
      Submodule.span B (integralClosure A (FractionRing A) : Set (FractionRing A)))
    (fun _ _ hu hv ↦ Submodule.subset_span (mul_mem hu hv))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2)
    (fun _ _ _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2)
    (fun b u v _ _ h ↦ by change (b.1 * u) * v ∈ _; rw [mul_assoc]; exact Submodule.smul_mem _ b h)
    (fun b u v _ _ h ↦ by
      change u * (b.1 * v) ∈ _
      rw [← mul_assoc, mul_comm u b.1, mul_assoc]; exact Submodule.smul_mem _ b h) hx hy
  one_mem' := Submodule.subset_span (one_mem (integralClosure A (FractionRing A)))
  add_mem' hx hy := Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' a := by
    have : algebraMap A (FractionRing A) a = (algebraMap A B a) • (1 : FractionRing A) := by
      change algebraMap A (FractionRing A) a = algebraMap A (FractionRing A) a * 1; rw [mul_one]
    rw [this]
    exact Submodule.smul_mem _ (algebraMap A B a)
      (Submodule.subset_span (one_mem (integralClosure A (FractionRing A))))

@[simp]
theorem mem_prodSubalgebra_iff {A : Type u} [CommRing A]
    (B : Subalgebra A (FractionRing A)) {x : FractionRing A} :
    x ∈ prodSubalgebra B ↔
      x ∈ Submodule.span B (integralClosure A (FractionRing A) : Set (FractionRing A)) :=
  Iff.rfl

private lemma le_prodSubalgebra_left {A : Type u} [CommRing A]
    (B : Subalgebra A (FractionRing A)) : B ≤ prodSubalgebra B := fun b hb ↦ by
  have : b = (⟨b, hb⟩ : B) • (1 : FractionRing A) := (mul_one b).symm
  change b ∈ Submodule.span B _; rw [this]
  exact Submodule.smul_mem _ (⟨b, hb⟩ : B)
    (Submodule.subset_span (one_mem (integralClosure A (FractionRing A))))

private lemma le_prodSubalgebra_right {A : Type u} [CommRing A]
    (B : Subalgebra A (FractionRing A)) :
    integralClosure A (FractionRing A) ≤ prodSubalgebra B := fun _ hy ↦ Submodule.subset_span hy

private lemma conductor_mul_mem_of_mem_prodSubalgebra {A : Type u} [CommRing A]
    (B : Subalgebra A (FractionRing A)) {c : A}
    (hc : ∀ y ∈ integralClosure A (FractionRing A),
      ∃ a : A, algebraMap A (FractionRing A) c * y = algebraMap A (FractionRing A) a)
    {z : FractionRing A} (hz : z ∈ prodSubalgebra B) :
    algebraMap A (FractionRing A) c * z ∈ B :=
  Submodule.span_induction (p := fun w _ ↦ algebraMap A (FractionRing A) c * w ∈ B)
    (fun y hy ↦ by obtain ⟨a, ha⟩ := hc y hy; rw [ha]; exact B.algebraMap_mem a)
    (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact B.add_mem h1 h2)
    (fun b w _ hw ↦ by
      change algebraMap A (FractionRing A) c * (b.1 * w) ∈ B
      rw [← mul_assoc, mul_comm (algebraMap A (FractionRing A) c) b.1, mul_assoc]
      exact B.mul_mem b.2 hw) hz

/-- `prodSubalgebra B` is a finite `B`-module when `IsN1 A`. -/
private lemma finite_prodSubalgebra {A : Type u} [CommRing A]
    [TauCeti.Ring.IsN1 A] (B : Subalgebra A (FractionRing A)) :
    let T := prodSubalgebra B
    let _ : Algebra B T := (Subalgebra.inclusion (le_prodSubalgebra_left B)).toRingHom.toAlgebra
    Module.Finite B T := by
  classical
  intro T _
  let K := FractionRing A
  let A_ic := integralClosure A K
  have _ : Module.Finite A A_ic := TauCeti.Ring.IsN1.finite_integralClosure K
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := A_ic)
  let sT : Finset T := s.image (fun y ↦ ⟨y.1, le_prodSubalgebra_right B y.2⟩)
  refine Module.finite_def.mpr ⟨sT, eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦ ?_⟩
  refine Submodule.span_induction
    (p := fun x hx ↦ (⟨x, hx⟩ : T) ∈ Submodule.span B (sT : Set T))
    (fun y hy ↦ Submodule.span_induction
      (p := fun u _ ↦
        (⟨u.1, le_prodSubalgebra_right B u.2⟩ : T) ∈ Submodule.span B (sT : Set T))
      (fun _ hu ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu)))
      (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
      (fun a u _ hu ↦ by
        have : (⟨(a • u : A_ic).1, le_prodSubalgebra_right B (a • u).2⟩ : T) =
            (algebraMap A B a) • ⟨u.1, le_prodSubalgebra_right B u.2⟩ := Subtype.ext (by
          change (a • u : A_ic).1 =
            ((algebraMap A B a) • (⟨u.1, le_prodSubalgebra_right B u.2⟩ : T)).1
          rw [Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_mul]
          rfl)
        rw [this]; exact Submodule.smul_mem _ _ hu)
      (hs.symm ▸ Submodule.mem_top : (⟨y, hy⟩ : A_ic) ∈ _))
    (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
    (fun b _ _ hx ↦ Submodule.smul_mem _ b hx) (hz : z ∈ Submodule.span B (A_ic : Set K))

/-- If `V` is a DVR inside its fraction field `K` and `W = T_N` dominates `V` inside `K`,
then `W = V`. -/
private lemma eq_of_dvr_le_loc {A_ic T K : Type u} [CommRing A_ic] [IsDomain A_ic]
    [CommRing T] [IsDomain T] [Field K] [Algebra A_ic K] [IsFractionRing A_ic K]
    [Algebra T K] [IsFractionRing T K] [Algebra A_ic T] [IsScalarTower A_ic T K]
    {M : Ideal A_ic} [M.IsPrime] {N : Ideal T} [N.IsPrime]
    (hMN : N.comap (algebraMap A_ic T) = M)
    (hdvr : IsDiscreteValuationRing (Localization.subalgebra.ofField K M.primeCompl
      (primeCompl_le_nonZeroDivisors M))) :
    (Localization.subalgebra.ofField K N.primeCompl (primeCompl_le_nonZeroDivisors N) : Set K) =
      (Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M) :
        Set K) := by
  let V := Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)
  let W := Localization.subalgebra.ofField K N.primeCompl (primeCompl_le_nonZeroDivisors N)
  have _ : IsLocalRing V := IsLocalization.AtPrime.isLocalRing V M
  have _ : IsLocalRing W := IsLocalization.AtPrime.isLocalRing W N
  have hle : (V : Set K) ⊆ (W : Set K) := by
    rintro z ⟨a, s, hs, rfl⟩
    exact ⟨algebraMap A_ic T a, algebraMap A_ic T s, fun h ↦ hs (hMN ▸ h),
      by simp [IsScalarTower.algebraMap_apply A_ic T K]⟩
  refine Set.Subset.antisymm (fun z hzW ↦ ?_) hle
  by_contra hzV
  have hinv_V : z⁻¹ ∈ V := by
    by_contra hinv
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective V z
    have ha0 : a ≠ 0 := fun h0 ↦ hzV (by rw [← hab, h0, map_zero, zero_div]; exact zero_mem V)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have haK0 : (a : K) ≠ 0 := fun h0 ↦ ha0 (Subtype.ext h0)
    have hbK0 : (b : K) ≠ 0 := fun h0 ↦ hb0 (Subtype.ext h0)
    rcases dvr_dvd_total a b with ⟨w, hw⟩ | ⟨w, hw⟩
    · apply hinv
      have hEq : z⁻¹ = (w : K) := by
        rw [← hab, inv_div]; change (b : K) / (a : K) = (w : K)
        rw [congrArg Subtype.val hw, Subalgebra.coe_mul, mul_div_cancel_left₀ _ haK0]
      exact hEq ▸ w.2
    · apply hzV
      have hEq : z = (w : K) := by
        rw [← hab]; change (a : K) / (b : K) = (w : K)
        rw [congrArg Subtype.val hw, Subalgebra.coe_mul, mul_div_cancel_left₀ _ hbK0]
      exact hEq ▸ w.2
  have hz0 : z ≠ 0 := fun h0 ↦ hzV (h0 ▸ zero_mem V)
  have hinv_maxV : (⟨z⁻¹, hinv_V⟩ : V) ∈ maximalIdeal V := by
    rw [IsLocalRing.mem_maximalIdeal]
    rintro ⟨u, hu_eq⟩
    have hEq : (u⁻¹ : Vˣ).1.1 = z := mul_left_cancel₀ (inv_ne_zero hz0) (by
      have h1 := congrArg Subtype.val (show (⟨z⁻¹, hinv_V⟩ : V) * (u⁻¹ : Vˣ).1 = 1 by
        rw [← hu_eq, Units.mul_inv])
      change z⁻¹ * (u⁻¹ : Vˣ).1.1 = 1 at h1; rw [h1, inv_mul_cancel₀ hz0])
    exact hzV (hEq ▸ (u⁻¹ : Vˣ).1.2)
  have hinv_maxW : (⟨z⁻¹, hle hinv_V⟩ : W) ∈ maximalIdeal W := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M V] at hinv_maxV
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal N W]
    let fVW : V →+* W :=
      { toFun := fun v ↦ ⟨v.1, hle v.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hsub : (M.map (algebraMap A_ic V)).map fVW ≤ N.map (algebraMap T W) := by
      rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro a ha
      have hcomp : (fVW.comp (algebraMap A_ic V)) a = algebraMap T W (algebraMap A_ic T a) :=
        Subtype.ext (IsScalarTower.algebraMap_apply A_ic T K a)
      rw [Ideal.mem_comap, hcomp]; exact Ideal.mem_map_of_mem _ (hMN.ge ha)
    exact hsub (Ideal.mem_map_of_mem fVW hinv_maxV)
  have h1_maxW : (1 : W) ∈ maximalIdeal W := by
    have h1 : (1 : W) = ⟨z, hzW⟩ * ⟨z⁻¹, hle hinv_V⟩ := Subtype.ext (mul_inv_cancel₀ hz0).symm
    exact h1 ▸ (maximalIdeal W).mul_mem_left ⟨z, hzW⟩ hinv_maxW
  exact (IsLocalRing.maximalIdeal.isMaximal W).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1_maxW isUnit_one)

/-- Helper with opaque Dedekind domain `D` to avoid nested-`Subalgebra` typeclass search. -/
private lemma isIntegral_mem_dvr_of_le {D K : Type u} [CommRing D] [IsDedekindDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (hdimD : ringKrullDim D = 1) (B : Subring K) (M : Ideal D) [M.IsMaximal]
    (hsub : (B : Set K) ⊆ (Localization.subalgebra.ofField K M.primeCompl
      (primeCompl_le_nonZeroDivisors M) : Set K)) {z : K} (hz : _root_.IsIntegral B z) :
    z ∈ Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M) := by
  let V := Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)
  have _ : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D
      (maximal_ne_bot_of_dim_one hdimD (inferInstance : M.IsMaximal)) V
  have _ : FaithfulSMul V K := (faithfulSMul_iff_algebraMap_injective V K).mpr Subtype.val_injective
  have _ : IsFractionRing V K := IsFractionRing.of_field V K fun w ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective D w
    exact ⟨algebraMap D V a, algebraMap D V b, rfl⟩
  obtain ⟨p, hp_m, hp_e⟩ := hz
  have hzV : _root_.IsIntegral V z := ⟨p.map (Subring.inclusion (show B ≤ V.toSubring from hsub)),
    hp_m.map _, by rw [Polynomial.eval₂_map]; exact hp_e⟩
  obtain ⟨v, hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzV
  exact hv ▸ v.2

/-- For any 1D Noetherian local subalgebra `B ≤ K` dominating `A`, `prodSubalgebra B` equals
`integralClosure B K`, giving `IsN1 B`, existence of a dominating DVR `V_M`, and the intersection
characterization of `prodSubalgebra B`. -/
theorem prodSubalgebra_props {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [TauCeti.Ring.IsN1 A] (hdim : ringKrullDim A = 1)
    (B : Subalgebra A (FractionRing A)) [IsLocalRing B]
    (hdom : ∀ a ∈ maximalIdeal A, algebraMap A B a ∈ maximalIdeal B) :
    let K := FractionRing A
    let A_ic := integralClosure A K
    let T := prodSubalgebra B
    TauCeti.Ring.IsN1 B ∧
    (∃ (M : Ideal A_ic) (_ : M.IsMaximal),
      (B : Set K) ⊆ (Localization.subalgebra.ofField K M.primeCompl
        (primeCompl_le_nonZeroDivisors M) : Set K)) ∧
    (∀ z : K,
      (∀ (M : Ideal A_ic) [M.IsMaximal],
        (B : Set K) ⊆ (Localization.subalgebra.ofField K M.primeCompl
          (primeCompl_le_nonZeroDivisors M) : Set K) →
        z ∈ Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)) →
      z ∈ T) := by
  intro K A_ic T
  obtain ⟨_, _, _, _, _, hdim_ic, hded_ic, _⟩ := integralClosure_dedekind_and_finite_max hdim
  have _ : FaithfulSMul B K :=
    (faithfulSMul_iff_algebraMap_injective B K).mpr Subtype.val_injective
  have _ : IsFractionRing B K := isFractionRing_of_subalgebra B
  let _ : Algebra B T := (Subalgebra.inclusion (le_prodSubalgebra_left B)).toRingHom.toAlgebra
  let _ : Algebra A_ic T := (Subalgebra.inclusion (le_prodSubalgebra_right B)).toRingHom.toAlgebra
  have _ : IsScalarTower A_ic T K := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower B T K := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Module.Finite B T := finite_prodSubalgebra B
  have _ : Algebra.IsIntegral B T := Algebra.IsIntegral.of_finite B T
  have _ : FaithfulSMul T K :=
    (faithfulSMul_iff_algebraMap_injective T K).mpr Subtype.val_injective
  have _ : IsFractionRing T K := isFractionRing_of_subalgebra T
  have hloc_eq : ∀ (N : Ideal T) [N.IsMaximal],
      let M := N.comap (algebraMap A_ic T)
      ∃ (_ : M.IsMaximal),
      (B : Set K) ⊆ (Localization.subalgebra.ofField K M.primeCompl
        (primeCompl_le_nonZeroDivisors M) : Set K) ∧
      (Localization.subalgebra.ofField K N.primeCompl (primeCompl_le_nonZeroDivisors N) : Set K) =
        (Localization.subalgebra.ofField K M.primeCompl
          (primeCompl_le_nonZeroDivisors M) : Set K) := by
    intro N hN M
    have hNB : N.comap (algebraMap B T) = maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
        (algebraMap B T) (Algebra.IsIntegral.isIntegral (R := B)) N)
    have hM_ne : M ≠ ⊥ := fun h0 ↦ by
      obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (maximalIdeal_ne_bot_of_dim_one hdim)
      have hm_in_M : algebraMap A A_ic m ∈ M := by
        change algebraMap A_ic T (algebraMap A A_ic m) ∈ N
        rw [show algebraMap A_ic T (algebraMap A A_ic m) = algebraMap B T (algebraMap A B m)
          from Subtype.ext rfl]
        exact hNB.ge (hdom m hm)
      rw [h0, Ideal.mem_bot] at hm_in_M
      exact hm0 (IsFractionRing.injective A K
        ((congrArg Subtype.val hm_in_M).trans (map_zero _).symm))
    have hM_max : M.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hM_ne (N.comap_isPrime _)
    have hdvr : IsDiscreteValuationRing (Localization.subalgebra.ofField K M.primeCompl
        (primeCompl_le_nonZeroDivisors M)) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A_ic hM_ne _
    have hEq := eq_of_dvr_le_loc (A_ic := A_ic) (T := T) (K := K) (M := M) (N := N) rfl hdvr
    refine ⟨hM_max, fun b hb ↦ ?_, hEq⟩
    rw [← hEq]
    exact (Localization.subalgebra.ofField K N.primeCompl
      (primeCompl_le_nonZeroDivisors N)).algebraMap_mem ⟨b, le_prodSubalgebra_left B hb⟩
  have hexM : ∃ (M : Ideal A_ic) (_ : M.IsMaximal),
      (B : Set K) ⊆ (Localization.subalgebra.ofField K M.primeCompl
        (primeCompl_le_nonZeroDivisors M) : Set K) := by
    obtain ⟨N, hN⟩ := Ideal.exists_maximal T
    obtain ⟨hM_max, hB_sub, _⟩ := hloc_eq N
    exact ⟨N.comap (algebraMap A_ic T), hM_max, hB_sub⟩
  have hinter : ∀ z : K,
      (∀ (M : Ideal A_ic) [M.IsMaximal],
        (B : Set K) ⊆ (Localization.subalgebra.ofField K M.primeCompl
          (primeCompl_le_nonZeroDivisors M) : Set K) →
        z ∈ Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)) →
      z ∈ T := fun z hz ↦ by
    suffices ∃ w : T, algebraMap T K w = z by obtain ⟨w, rfl⟩ := this; exact w.2
    refine mem_of_forall_maximal_mem_localization fun N hN ↦ ?_
    obtain ⟨hM_max, hB_sub, hEq⟩ := hloc_eq N
    obtain ⟨w, s, hs, hsw⟩ := (Set.ext_iff.mp hEq z).mpr (hz _ hB_sub)
    have hs0 : (s : K) ≠ 0 := fun h0 ↦ hs (by rw [show s = 0 from Subtype.ext h0]; exact N.zero_mem)
    refine ⟨s, hs, w, ?_⟩
    change (s : K) * z = (w : K); rw [hsw]
    change (s : K) * ((w : K) * (s : K)⁻¹) = (w : K)
    rw [mul_comm (w : K), ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  have hT_eq_ic : (T : Set K) = (integralClosure B K : Set K) := Set.ext fun z ↦
    ⟨fun hz ↦ (Algebra.IsIntegral.isIntegral (R := B) (⟨z, hz⟩ : T)).map
        (IsScalarTower.toAlgHom B T K),
     fun hz ↦ hinter z fun M _ hsub ↦
       isIntegral_mem_dvr_of_le (D := A_ic) hdim_ic B.toSubring M hsub hz⟩
  let eT : T ≃ₗ[B] integralClosure B K :=
    { toFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hT_eq_ic x.1).mp x.2⟩
      invFun := fun y ↦ ⟨y.1, (Set.ext_iff.mp hT_eq_ic y.1).mpr y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have _ : Module.Finite B (integralClosure B K) := Module.Finite.equiv eT
  exact ⟨TauCeti.Ring.IsN1.of_finite_integralClosure K, hexM, hinter⟩

/-- In a 1D Noetherian local domain `V`, every nonzero `r` has `(maximalIdeal V)^k ≤ (r)`. -/
private lemma exists_pow_maximalIdeal_le_span_singleton {V : Type u} [CommRing V] [IsDomain V]
    [IsLocalRing V] [IsNoetherianRing V] (hdimV : ringKrullDim V = 1) {r : V} (hr0 : r ≠ 0) :
    ∃ k : ℕ, maximalIdeal V ^ k ≤ Ideal.span {r} := by
  have hle_rad : maximalIdeal V ≤ (Ideal.span {r}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hrP, hP⟩ ↦ ?_
    have hP0 : P ≠ ⊥ := fun h0 ↦ hr0 (Ideal.mem_bot.mp (h0 ▸ hrP (Ideal.mem_span_singleton_self r)))
    have hP_max : P.IsMaximal := by
      by_contra hnot
      have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim V := le_ringKrullDim_of_ltSeries (R := V)
        { length := 2
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨P, hP⟩,
            ⟨maximalIdeal V, (IsLocalRing.maximalIdeal.isMaximal V).isPrime⟩]
          step := fun i ↦ by
            fin_cases i
            · exact bot_lt_iff_ne_bot.mpr hP0
            · exact lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP.ne_top)
                fun h ↦ hnot (h ▸ IsLocalRing.maximalIdeal.isMaximal V) }
      rw [hdimV] at h2; exact absurd h2 (by decide)
    exact (IsLocalRing.eq_maximalIdeal hP_max).ge
  exact Ideal.exists_pow_le_of_le_radical_of_fg hle_rad (IsNoetherian.noetherian _)

/-- Opaque-Dedekind helper: for a maximal ideal `M` of a 1D Dedekind domain `D` and `r ≠ 0`,
`M^k / r ⊆ D_M` for sufficiently large `k`. -/
private lemma exists_pow_div_mem_of_dedekind {D K : Type u} [CommRing D] [IsDedekindDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (hdimD : ringKrullDim D = 1) (M : Ideal D) [M.IsMaximal] {r : D} (hr0 : r ≠ 0) :
    ∃ k : ℕ, ∀ y ∈ M ^ k,
      algebraMap D K y / algebraMap D K r ∈
        Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M) := by
  let VM := Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)
  have _ : IsDiscreteValuationRing VM :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D
      (maximal_ne_bot_of_dim_one hdimD (inferInstance : M.IsMaximal)) VM
  have hrK0 : algebraMap D K r ≠ 0 := fun h0 ↦
    hr0 (IsFractionRing.injective D K (h0.trans (map_zero _).symm))
  have hrVM0 : algebraMap D VM r ≠ 0 := fun h0 ↦ hrK0 (congrArg Subtype.val h0)
  obtain ⟨k, hk⟩ := exists_pow_maximalIdeal_le_span_singleton
    (IsDiscreteValuationRing.ringKrullDim_eq_one (R := VM)) hrVM0
  refine ⟨k, fun y hy ↦ ?_⟩
  have hy_pow : algebraMap D VM y ∈ maximalIdeal VM ^ k := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M VM, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hy
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hk hy_pow)
  have hwK : algebraMap D K y = algebraMap D K r * (w : K) := by
    have := congrArg Subtype.val hw
    simpa [Subalgebra.coe_mul] using this
  exact (show algebraMap D K y / algebraMap D K r = (w : K) by
    rw [hwK, mul_div_cancel_left₀ _ hrK0]) ▸ w.2

/-- Length of a module over a ring `B` is bounded above by its length over a subring `A`. -/
private lemma length_le_of_addEquiv_smul {A B : Type u} [CommRing A] [CommRing B]
    {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module A N]
    (f : A →+* B) (e : M ≃+ N) (he : ∀ (a : A) (x : M), e (f a • x) = a • e x) :
    Module.length B M ≤ Module.length A N := by
  unfold Module.length
  rw [← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot]
  exact Order.krullDim_le_of_orderEmbedding
    ({ toFun := fun S : Submodule B M ↦
         { carrier := e '' (S : Set M)
           add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
                          exact ⟨x + y, S.add_mem hx hy, map_add e x y⟩
           zero_mem' := ⟨0, S.zero_mem, map_zero e⟩
           smul_mem' := by rintro a _ ⟨x, hx, rfl⟩
                           exact ⟨f a • x, S.smul_mem (f a) hx, he a x⟩ }
       inj' := fun S₁ S₂ h ↦ Submodule.ext fun x ↦ by
         have h1 : e x ∈ e '' (S₁ : Set M) ↔ e x ∈ e '' (S₂ : Set M) :=
           eq_iff_iff.mp (congrArg (fun P : Submodule A N ↦ e x ∈ P) h)
         rwa [e.injective.mem_set_image, e.injective.mem_set_image] at h1
       map_rel_iff' := fun {S₁ S₂} ↦ Set.image_subset_image_iff e.injective } :
      Submodule B M ↪o Submodule A N)

/-- Intersection subalgebra `Ã ∩ ⋂_{i ∈ s} B i` inside `FractionRing A`. -/
private noncomputable def interSubalgebra {A : Type u} [CommRing A]
    {ι : Type*} (s : Finset ι) (B : ι → Subalgebra A (FractionRing A)) :
    Subalgebra A (FractionRing A) where
  carrier := { z | z ∈ integralClosure A (FractionRing A) ∧ ∀ i ∈ s, z ∈ B i }
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun i hi ↦ mul_mem (hx.2 i hi) (hy.2 i hi)⟩
  one_mem' := ⟨one_mem _, fun _ _ ↦ one_mem _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun i hi ↦ add_mem (hx.2 i hi) (hy.2 i hi)⟩
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ zero_mem _⟩
  algebraMap_mem' a := ⟨(integralClosure A _).algebraMap_mem a, fun i _ ↦ (B i).algebraMap_mem a⟩

/-- Strict normalization-colength drop for a strictly larger subring `A < R ≤ Ã` inside `K`. -/
private lemma length_integralClosure_quot_lt_of_overring {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [TauCeti.Ring.IsN1 A] (hdim : ringKrullDim A = 1)
    (R : Subalgebra A (FractionRing A)) (hR_le : R ≤ integralClosure A (FractionRing A))
    {u₀ : FractionRing A} (hu₀_R : u₀ ∈ R)
    (hu₀_not_A : u₀ ∉ Set.range (algebraMap A (FractionRing A))) :
    let K := FractionRing A
    Module.length R (integralClosure R K ⧸
      LinearMap.range (Algebra.linearMap R (integralClosure R K))) < (deltaInvariant A : ℕ∞) := by
  intro K
  let A_ic := integralClosure A K
  let Q_A := A_ic ⧸ LinearMap.range (Algebra.linearMap A A_ic)
  let Q_R := integralClosure R K ⧸ LinearMap.range (Algebra.linearMap R (integralClosure R K))
  have hlen_QA_ne : Module.length A Q_A ≠ ⊤ := length_integralClosure_quot_ne_top hdim.le K
  have hIC_eq : (integralClosure R K : Set K) = (A_ic : Set K) :=
    integralClosure_subalgebra_eq_of_le_integralClosure R hR_le
  let L_A : Submodule A A_ic := LinearMap.range (Algebra.linearMap A A_ic)
  let L_R : Submodule A A_ic :=
    { carrier := { z : A_ic | z.1 ∈ R }
      add_mem' := fun hx hy ↦ R.add_mem hx hy, zero_mem' := zero_mem R
      smul_mem' := fun a z hz ↦ by
        change (a • z : A_ic).1 ∈ R; rw [Subalgebra.coe_smul, Algebra.smul_def]
        exact mul_mem (R.algebraMap_mem a) hz }
  have hLA_le_LR : L_A ≤ L_R := fun _ ⟨a, ha⟩ ↦ ha ▸ R.algebraMap_mem a
  let subLR : Submodule A Q_A := L_R.map L_A.mkQ
  have hsub_ne : subLR ≠ ⊥ := fun hbot ↦ by
    have hmem : L_A.mkQ ⟨u₀, hR_le hu₀_R⟩ ∈ subLR := Submodule.mem_map_of_mem hu₀_R
    rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
    obtain ⟨a, ha⟩ := hmem; exact hu₀_not_A ⟨a, congrArg Subtype.val ha⟩
  have hlt_A : Module.length A (Q_A ⧸ subLR) < Module.length A Q_A := by
    have hadd := Module.length_eq_add_of_exact subLR.subtype subLR.mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ subLR)
    have hpos : 0 < Module.length A subLR := by
      rw [Module.length_pos_iff]
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne
      exact ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    have hne : Module.length A (Q_A ⧸ subLR) ≠ ⊤ := fun h ↦ hlen_QA_ne (by rw [hadd, h, add_top])
    have hne1 : Module.length A subLR ≠ ⊤ := fun h ↦ hlen_QA_ne (by rw [hadd, h, top_add])
    rw [hadd]
    exact lt_of_le_of_ne le_add_self fun heq ↦ by
      rw [← ENat.natCast_toNat hne, ← ENat.natCast_toNat hne1, ← Nat.cast_add,
        Nat.cast_inj] at heq
      have hposN : 0 < (Module.length A subLR).toNat := by
        rwa [← Nat.cast_lt (α := ℕ∞), Nat.cast_zero, ENat.natCast_toNat hne1]
      omega
  have hlt_QRA : Module.length A (A_ic ⧸ L_R) < Module.length A Q_A := by
    rwa [(Submodule.quotientQuotientEquivQuotient L_A L_R hLA_le_LR).length_eq] at hlt_A
  let eIC : integralClosure R K ≃+ A_ic :=
    { toFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hIC_eq x.1).mp x.2⟩
      invFun := fun y ↦ ⟨y.1, (Set.ext_iff.mp hIC_eq y.1).mpr y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  let N_R : Submodule R (integralClosure R K) :=
    LinearMap.range (Algebra.linearMap R (integralClosure R K))
  let eIdent : Q_R ≃+ (A_ic ⧸ L_R) :=
    { toFun := Quotient.lift (fun x : integralClosure R K ↦ L_R.mkQ (eIC x)) fun x y hxy ↦
        Quotient.sound (QuotientAddGroup.leftRel_apply.mpr (by
          obtain ⟨r, hr⟩ := QuotientAddGroup.leftRel_apply.mp hxy
          change (-eIC x + eIC y).1 ∈ R
          rw [show (-eIC x + eIC y).1 = (-x + y).1 from rfl, ← hr]; exact r.2))
      invFun := Quotient.lift (fun y : A_ic ↦ N_R.mkQ (eIC.symm y)) fun _ _ hy ↦
        Quotient.sound (QuotientAddGroup.leftRel_apply.mpr
          ⟨⟨_, QuotientAddGroup.leftRel_apply.mp hy⟩, Subtype.ext rfl⟩)
      left_inv := fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
      right_inv := fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
      map_add' := fun z₁ z₂ ↦ Quotient.inductionOn₂' z₁ z₂ fun _ _ ↦ rfl }
  have hlt_R : Module.length R Q_R < Module.length A Q_A :=
    lt_of_le_of_lt (length_le_of_addEquiv_smul (algebraMap A R) eIdent fun a z ↦
      Quotient.inductionOn' z fun x ↦ congrArg L_R.mkQ (Subtype.ext
        ((congrArg Subtype.val (Algebra.smul_def (algebraMap A R a) x)).trans
          (congrArg Subtype.val (Algebra.smul_def a (eIC x))).symm)))
      hlt_QRA
  change Module.length R Q_R < ((Module.length A Q_A).toNat : ℕ∞)
  rwa [ENat.natCast_toNat hlen_QA_ne]

/-- **Dimension-free 1D local domain blowup `δ`-drop theorem**:
Let `(A, 𝔪)` be a 1-dimensional Noetherian local N-1 domain that is NOT regular, and let `ℬ` be a
finite family of 1-dimensional Noetherian local subalgebras `B ≤ K = FractionRing A` containing `A`
such that every `B ∈ ℬ` dominates `A` and contains `End_A(𝔪)`, and no `V_M` (`M ∈ Max(Ã)`) contains
two distinct `B₁, B₂ ∈ ℬ`. Then `∑ B ∈ ℬ, deltaInvariant B < deltaInvariant A`. -/
theorem sum_delta_over_localizations_lt {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [TauCeti.Ring.IsN1 A]
    (hdim : ringKrullDim A = 1) (hsing : ¬ IsRegularLocalRing A)
    {ι : Type*} (s : Finset ι)
    (B : ι → Subalgebra A (FractionRing A))
    (hloc : ∀ i ∈ s, IsLocalRing (B i))
    (hnoeth : ∀ i ∈ s, IsNoetherianRing (B i))
    (hdom : ∀ i (hi : i ∈ s), ∀ a ∈ maximalIdeal A,
      let _ := hloc i hi
      algebraMap A (B i) a ∈ maximalIdeal (B i))
    (hend : ∀ i ∈ s, ∀ u : FractionRing A,
      (∀ m ∈ maximalIdeal A, ∃ m' ∈ maximalIdeal A,
        u * algebraMap A (FractionRing A) m = algebraMap A (FractionRing A) m') → u ∈ B i)
    (hdisjM : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ (M : Ideal (integralClosure A (FractionRing A))) [M.IsMaximal],
        (B i : Set (FractionRing A)) ⊆
          (Localization.subalgebra.ofField (FractionRing A) M.primeCompl
            (primeCompl_le_nonZeroDivisors M) : Set (FractionRing A)) →
        (B j : Set (FractionRing A)) ⊆
          (Localization.subalgebra.ofField (FractionRing A) M.primeCompl
            (primeCompl_le_nonZeroDivisors M) : Set (FractionRing A)) → False) :
    ∑ i ∈ s, deltaInvariant (B i) < deltaInvariant A := by
  classical
  let K := FractionRing A
  let A_ic := integralClosure A K
  obtain ⟨_, _, _, _, _, hdim_ic, hded_ic, hfin_max⟩ := integralClosure_dedekind_and_finite_max hdim
  obtain ⟨u₀, hu₀_not_A, hu₀_end⟩ := exists_endomorphism_maximalIdeal_notMem hdim hsing K
  obtain ⟨a₀, ha₀_m, ha₀_0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (maximalIdeal_ne_bot_of_dim_one hdim)
  obtain ⟨c, hc0, hc_cond⟩ := exists_conductor_elem (A := A)
  have hu₀_ic : u₀ ∈ A_ic := by
    let M_sub : Submodule A K := Submodule.map (Algebra.linearMap A K) (maximalIdeal A)
    have hM_ne : M_sub ≠ ⊥ := fun hbot ↦ by
      have hm : algebraMap A K a₀ ∈ M_sub := ⟨a₀, ha₀_m, rfl⟩
      rw [hbot, Submodule.mem_bot] at hm
      exact ha₀_0 (IsFractionRing.injective A K (hm.trans (map_zero _).symm))
    exact isIntegral_of_smul_mem_submodule M_sub hM_ne ((IsNoetherian.noetherian _).map _) u₀
      fun _ ⟨m, hm, hm_eq⟩ ↦ by
        obtain ⟨m', hm', h⟩ := hu₀_end m hm
        exact ⟨m', hm', by change algebraMap A K m' = u₀ * _; rw [← hm_eq]; exact h.symm⟩
  let R := interSubalgebra s B
  have hR_le : R ≤ A_ic := fun _ hz ↦ hz.1
  have hu₀_R : u₀ ∈ R := ⟨hu₀_ic, fun i hi ↦ hend i hi u₀ hu₀_end⟩
  have _ : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr Subtype.val_injective
  have _ : IsFractionRing R K := isFractionRing_of_subalgebra R
  have hlen_lt := length_integralClosure_quot_lt_of_overring hdim R hR_le hu₀_R hu₀_not_A
  have _ : Algebra.IsIntegral A R :=
    ⟨fun r ↦ (isIntegral_algHom_iff (Subalgebra.val R) Subtype.val_injective).mp r.2.1⟩
  let maxFin : Finset (Ideal A_ic) := hfin_max.toFinset
  have hR_loc : ∀ i (hi : i ∈ s),
      let _ := hloc i hi
      let inc : R →+* B i :=
        (Subalgebra.inclusion (show R ≤ B i from fun _ hz ↦ hz.2 i hi)).toRingHom
      let 𝔫 : Ideal R := (maximalIdeal (B i)).comap inc
      have _ : 𝔫.IsPrime := (IsLocalRing.maximalIdeal.isMaximal (B i)).isPrime.comap inc
      𝔫.IsMaximal ∧
      (Localization.subalgebra.ofField K 𝔫.primeCompl (primeCompl_le_nonZeroDivisors 𝔫) : Set K) =
        (B i : Set K) := by
    intro i hi _ inc 𝔫 _
    have _ : IsNoetherianRing (B i) := hnoeth i hi
    have h𝔫_comapA : 𝔫.comap (algebraMap A R) = maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
        ((‹𝔫.IsPrime›.comap (algebraMap A R)).ne_top) (fun a ha ↦ hdom i hi a ha) ▸
        IsLocalRing.maximalIdeal.isMaximal A)
    have h𝔫_max : 𝔫.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A R)
      (Algebra.IsIntegral.isIntegral (R := A)) 𝔫
      (h𝔫_comapA.symm ▸ IsLocalRing.maximalIdeal.isMaximal A)
    refine ⟨h𝔫_max, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨r, t, ht, rfl⟩
      obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp ht
      have ht0 : (t : K) ≠ 0 := fun h0 ↦
        ht (by rw [show t = 0 from Subtype.ext h0]; exact 𝔫.zero_mem)
      have hinv : ((u⁻¹ : (B i)ˣ).1 : K) = (t : K)⁻¹ := mul_left_cancel₀ ht0 (by
        have h1 := congrArg Subtype.val
          (show inc t * (u⁻¹ : (B i)ˣ).1 = 1 by rw [← hu, Units.mul_inv])
        exact h1.trans (mul_inv_cancel₀ ht0).symm)
      have hEq : (r : K) * (t : K)⁻¹ = ((inc r * (u⁻¹ : (B i)ˣ).1 : B i) : K) := by
        change (r : K) * (t : K)⁻¹ = (r : K) * ((u⁻¹ : (B i)ˣ).1 : K); rw [hinv]
      exact hEq ▸ (inc r * (u⁻¹ : (B i)ˣ).1).2
    · intro x hxBi
      let U : Finset (Ideal A_ic) := maxFin.filter fun M ↦
        ∀ (hM : M.IsMaximal), (B i : Set K) ⊆
          (Localization.subalgebra.ofField K M.primeCompl
            (primeCompl_le_nonZeroDivisors M) : Set K)
      let Vset : Finset (Ideal A_ic) := maxFin.filter fun M ↦
        ¬ (∀ (hM : M.IsMaximal), (B i : Set K) ⊆
          (Localization.subalgebra.ofField K M.primeCompl
            (primeCompl_le_nonZeroDivisors M) : Set K))
      obtain ⟨α, β, hβ, hαβ⟩ := IsFractionRing.div_surjective A_ic x
      have hβ0 : β ≠ 0 := nonZeroDivisors.ne_zero hβ
      have hβK0 : (β : K) ≠ 0 := fun h0 ↦ hβ0 (Subtype.ext h0)
      have hcK0 : algebraMap A K c ≠ 0 := fun h0 ↦
        hc0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
      have ha₀K0 : algebraMap A K a₀ ≠ 0 := fun h0 ↦
        ha₀_0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
      have hca0 : algebraMap A A_ic (c * a₀) ≠ 0 := fun h0 ↦
        mul_ne_zero hc0 ha₀_0 (IsFractionRing.injective A K
          ((congrArg Subtype.val h0).trans (map_zero _).symm))
      have hcβ0 : algebraMap A A_ic c * β ≠ 0 :=
        mul_ne_zero (fun h0 ↦ hcK0 (congrArg Subtype.val h0)) hβ0
      choose kU hkU using fun M : { M // M ∈ U } ↦
        let _ : M.1.IsMaximal := hfin_max.mem_toFinset.mp (Finset.mem_filter.mp M.2).1
        exists_pow_div_mem_of_dedekind (D := A_ic) (K := K) hdim_ic M.1 hca0
      choose kV hkV using fun M : { M // M ∈ Vset } ↦
        let _ : M.1.IsMaximal := hfin_max.mem_toFinset.mp (Finset.mem_filter.mp M.2).1
        exists_pow_div_mem_of_dedekind (D := A_ic) (K := K) hdim_ic M.1 hcβ0
      let N : ℕ := max (Finset.univ.sup kU) (Finset.univ.sup kV)
      have hcop : IsCoprime (∏ M ∈ U, M ^ N) (∏ M ∈ Vset, M ^ N) :=
        IsCoprime.prod_left fun M₁ hM₁ ↦ IsCoprime.prod_right fun M₂ hM₂ ↦
          (Ideal.isCoprime_iff_sup_eq.mpr
            ((hfin_max.mem_toFinset.mp (Finset.mem_filter.mp hM₁).1).coprime_of_ne
              (hfin_max.mem_toFinset.mp (Finset.mem_filter.mp hM₂).1) fun h ↦
              (Finset.mem_filter.mp hM₂).2 (h ▸ (Finset.mem_filter.mp hM₁).2))).pow
      obtain ⟨u_crt, hu_crt, s_crt, hs_crt, hus_eq⟩ := Submodule.mem_sup.mp
        (show (1 : A_ic) ∈ (∏ M ∈ U, M ^ N) ⊔ (∏ M ∈ Vset, M ^ N) by rw [hcop.sup_eq]; trivial)
      have husK : (u_crt : K) + (s_crt : K) = 1 := congrArg Subtype.val hus_eq
      have hu_in_Bi : ∃ hu : (u_crt : K) ∈ B i,
          (⟨(u_crt : K), hu⟩ : B i) ∈ maximalIdeal (B i) := by
        have hdiv_T : (u_crt : K) / (algebraMap A K c * algebraMap A K a₀) ∈
            prodSubalgebra (B i) := by
          refine (prodSubalgebra_props hdim (B i) (hdom i hi)).2.2 _ fun M hM hBM ↦ ?_
          have hMU : M ∈ U := Finset.mem_filter.mpr ⟨hfin_max.mem_toFinset.mpr hM, fun _ ↦ hBM⟩
          let Mu : { M // M ∈ U } := ⟨M, hMU⟩
          have hu_pow : u_crt ∈ M ^ kU Mu := Ideal.pow_le_pow_right
            ((Finset.le_sup (Finset.mem_univ Mu)).trans (le_max_left _ _))
            ((Ideal.prod_le_inf.trans (Finset.inf_le hMU)) hu_crt)
          simpa [map_mul] using hkU Mu u_crt hu_pow
        have hmul_Bi : (u_crt : K) / algebraMap A K a₀ ∈ B i := by
          have h1 := conductor_mul_mem_of_mem_prodSubalgebra (B i) hc_cond hdiv_T
          rwa [show algebraMap A K c * ((u_crt : K) / (algebraMap A K c * algebraMap A K a₀)) =
            (u_crt : K) / algebraMap A K a₀ by field_simp [hcK0, ha₀K0]] at h1
        have hu_eq : (u_crt : K) = algebraMap A K a₀ * ((u_crt : K) / algebraMap A K a₀) := by
          field_simp [ha₀K0]
        have hu_Bi : (u_crt : K) ∈ B i := hu_eq ▸ mul_mem ((B i).algebraMap_mem a₀) hmul_Bi
        refine ⟨hu_Bi, ?_⟩
        rw [show (⟨(u_crt : K), hu_Bi⟩ : B i) =
            algebraMap A (B i) a₀ * ⟨(u_crt : K) / algebraMap A K a₀, hmul_Bi⟩
          from Subtype.ext hu_eq]
        exact (maximalIdeal (B i)).mul_mem_right _ (hdom i hi a₀ ha₀_m)
      obtain ⟨hu_Bi, hu_mBi⟩ := hu_in_Bi
      have hs_Bi : (s_crt : K) ∈ B i := by
        rw [show (s_crt : K) = 1 - (u_crt : K) from eq_sub_of_add_eq' husK]
        exact sub_mem (one_mem _) hu_Bi
      have hs_not_mBi : (⟨(s_crt : K), hs_Bi⟩ : B i) ∉ maximalIdeal (B i) := fun hm ↦
        (IsLocalRing.maximalIdeal.isMaximal (B i)).ne_top (Ideal.eq_top_of_isUnit_mem _
          ((Subtype.ext husK.symm :
            (1 : B i) = ⟨(u_crt : K), hu_Bi⟩ + ⟨(s_crt : K), hs_Bi⟩) ▸
            (maximalIdeal (B i)).add_mem hu_mBi hm) isUnit_one)
      have hs_V_div : ∀ (M : Ideal A_ic) [M.IsMaximal], M ∈ Vset →
          (s_crt : K) / (algebraMap A K c * (β : K)) ∈
            Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M) :=
        fun M _ hMV ↦ by
          let Mv : { M // M ∈ Vset } := ⟨M, hMV⟩
          have hs_pow : s_crt ∈ M ^ kV Mv := Ideal.pow_le_pow_right
            ((Finset.le_sup (Finset.mem_univ Mv)).trans (le_max_right _ _))
            ((Ideal.prod_le_inf.trans (Finset.inf_le hMV)) hs_crt)
          simpa [map_mul] using hkV Mv s_crt hs_pow
      have hs_Bj : ∀ j ∈ s, (s_crt : K) ∈ B j ∧ (s_crt : K) * x ∈ B j := fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; exact ⟨hs_Bi, mul_mem hs_Bi hxBi⟩
        have _ := hloc j hj; have _ := hnoeth j hj
        have hsub_V : ∀ (M : Ideal A_ic) [M.IsMaximal], (B j : Set K) ⊆
            (Localization.subalgebra.ofField K M.primeCompl
              (primeCompl_le_nonZeroDivisors M) : Set K) → M ∈ Vset := fun M hM hBM ↦
          Finset.mem_filter.mpr ⟨hfin_max.mem_toFinset.mpr hM,
            fun hBiM ↦ hdisjM i hi j hj (Ne.symm hji) M (hBiM hM) hBM⟩
        have h1 := conductor_mul_mem_of_mem_prodSubalgebra (B j) hc_cond
          ((prodSubalgebra_props hdim (B j) (hdom j hj)).2.2 _ fun M _ hBM ↦
            (show (s_crt : K) / algebraMap A K c =
                (β : K) * ((s_crt : K) / (algebraMap A K c * (β : K)))
              by field_simp [hcK0, hβK0]) ▸ mul_mem
              ((Localization.subalgebra.ofField K M.primeCompl
                (primeCompl_le_nonZeroDivisors M)).algebraMap_mem β)
              (hs_V_div M (hsub_V M hBM)))
        have h2 := conductor_mul_mem_of_mem_prodSubalgebra (B j) hc_cond
          ((prodSubalgebra_props hdim (B j) (hdom j hj)).2.2 _ fun M _ hBM ↦
            (show ((s_crt : K) * x) / algebraMap A K c =
                (α : K) * ((s_crt : K) / (algebraMap A K c * (β : K))) by
              rw [← hαβ]; change ((s_crt : K) * ((α : K) / (β : K))) / algebraMap A K c = _
              field_simp [hcK0, hβK0]) ▸ mul_mem
              ((Localization.subalgebra.ofField K M.primeCompl
                (primeCompl_le_nonZeroDivisors M)).algebraMap_mem α)
              (hs_V_div M (hsub_V M hBM)))
        rw [mul_div_cancel₀ _ hcK0] at h1 h2; exact ⟨h1, h2⟩
      have hsx_ic : (s_crt : K) * x ∈ A_ic := by
        suffices ∃ w : A_ic, algebraMap A_ic K w = (s_crt : K) * x by
          obtain ⟨w, hw⟩ := this; exact hw ▸ w.2
        refine mem_of_forall_maximal_mem_localization fun M hM ↦ ?_
        have _ : M.IsMaximal := hM
        have hsx_VM : (s_crt : K) * x ∈
            Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M) := by
          by_cases hMU : M ∈ U
          · exact mul_mem ((Localization.subalgebra.ofField K M.primeCompl
              (primeCompl_le_nonZeroDivisors M)).algebraMap_mem s_crt)
              ((Finset.mem_filter.mp hMU).2 hM hxBi)
          · have hMV : M ∈ Vset := Finset.mem_filter.mpr ⟨hfin_max.mem_toFinset.mpr hM, fun h ↦
              hMU (Finset.mem_filter.mpr ⟨hfin_max.mem_toFinset.mpr hM, h⟩)⟩
            exact (show (s_crt : K) * x = (algebraMap A K c * (α : K)) *
                ((s_crt : K) / (algebraMap A K c * (β : K))) by
              rw [← hαβ]; change (s_crt : K) * ((α : K) / (β : K)) = _
              field_simp [hcK0, hβK0]) ▸
              mul_mem ((Localization.subalgebra.ofField K M.primeCompl
                (primeCompl_le_nonZeroDivisors M)).algebraMap_mem (algebraMap A A_ic c * α))
                (hs_V_div M hMV)
        obtain ⟨w, t, ht, htw⟩ := hsx_VM
        have ht0 : (t : K) ≠ 0 := fun h0 ↦
          ht (by rw [show t = 0 from Subtype.ext h0]; exact M.zero_mem)
        refine ⟨t, ht, w, ?_⟩
        change (t : K) * ((s_crt : K) * x) = (w : K); rw [htw]
        change (t : K) * ((w : K) * (t : K)⁻¹) = (w : K)
        rw [mul_comm (w : K), ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
      let s_R : R := ⟨(s_crt : K), s_crt.2, fun j hj ↦ (hs_Bj j hj).1⟩
      let sx_R : R := ⟨(s_crt : K) * x, hsx_ic, fun j hj ↦ (hs_Bj j hj).2⟩
      have hsK0 : (s_crt : K) ≠ 0 := fun h0 ↦
        hs_not_mBi (by
          rw [show (⟨(s_crt : K), hs_Bi⟩ : B i) = 0 from Subtype.ext h0]
          exact (maximalIdeal (B i)).zero_mem)
      exact ⟨sx_R, s_R, hs_not_mBi,
        by change x = ((s_crt : K) * x) * (s_crt : K)⁻¹; field_simp [hsK0]⟩
  -- Step C: Assemble `S_R ⊆ PrimeSpectrum R` and apply `sum_deltaInvariant_atPrime_lt`.
  let f : { i // i ∈ s } → PrimeSpectrum R := fun i ↦
    let _ := hloc i.1 i.2
    let inc : R →+* B i.1 :=
      (Subalgebra.inclusion (show R ≤ B i.1 from fun _ hz ↦ hz.2 i.1 i.2)).toRingHom
    ⟨(maximalIdeal (B i.1)).comap inc,
      (IsLocalRing.maximalIdeal.isMaximal (B i.1)).isPrime.comap inc⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hBi_eq_Bj : (B i.1 : Set K) = (B j.1 : Set K) := by
      have hi_eq := (hR_loc i.1 i.2).2
      have hj_eq := (hR_loc j.1 j.2).2
      change (Localization.subalgebra.ofField K (f i).asIdeal.primeCompl
        (primeCompl_le_nonZeroDivisors (f i).asIdeal) : Set K) = (B i.1 : Set K) at hi_eq
      change (Localization.subalgebra.ofField K (f j).asIdeal.primeCompl
        (primeCompl_le_nonZeroDivisors (f j).asIdeal) : Set K) = (B j.1 : Set K) at hj_eq
      rw [← hi_eq, ← hj_eq]
      exact congrArg (fun P : PrimeSpectrum R ↦
        (Localization.subalgebra.ofField K P.asIdeal.primeCompl
          (primeCompl_le_nonZeroDivisors P.asIdeal) : Set K)) hij
    have _ := hloc i.1 i.2; have _ := hnoeth i.1 i.2
    obtain ⟨M, _, hBi_sub⟩ := (prodSubalgebra_props hdim (B i.1) (hdom i.1 i.2)).2.1
    exact hdisjM i.1 i.2 j.1 j.2 (fun h ↦ hne (Subtype.ext h)) M hBi_sub (hBi_eq_Bj ▸ hBi_sub)
  have hf_delta : ∀ i : { i // i ∈ s },
      deltaInvariant (Localization.AtPrime (f i).asIdeal) = deltaInvariant (B i.1) := fun i ↦ by
    let eSub : Localization.subalgebra.ofField K (f i).asIdeal.primeCompl
        (primeCompl_le_nonZeroDivisors (f i).asIdeal) ≃+* B i.1 :=
      { toFun := fun y ↦ ⟨y.1, (Set.ext_iff.mp (hR_loc i.1 i.2).2 y.1).mp y.2⟩
        invFun := fun y ↦ ⟨y.1, (Set.ext_iff.mp (hR_loc i.1 i.2).2 y.1).mpr y.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
    exact deltaInvariant_eq_of_ringEquiv
      ((IsLocalization.algEquiv (f i).asIdeal.primeCompl
        (Localization.AtPrime (f i).asIdeal) _).toRingEquiv.trans eSub)
  let S_R : Finset (PrimeSpectrum R) := Finset.univ.image f
  have hlt := sum_deltaInvariant_atPrime_lt (D := ↥R) (K := K) hlen_lt S_R
    (fun 𝔫 h𝔫 ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h𝔫; exact (hR_loc i.1 i.2).1)
  rw [Finset.sum_image (fun i _ j _ h ↦ hf_inj h)] at hlt
  have hsum : ∑ i : { i // i ∈ s }, deltaInvariant (Localization.AtPrime (f i).asIdeal) =
      ∑ i ∈ s, deltaInvariant (B i) := by
    rw [← Finset.sum_coe_sort s]; exact Finset.sum_congr rfl fun i _ ↦ hf_delta i
  rwa [hsum] at hlt

end LocalDomainDeltaDrop

/-! ### Section 2: 3D strict-transform chart geometry, closed points, and N-1 preservation -/

section Dim3CurveCharts

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

private lemma span_paramTuple_image_lt_three {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    maximalIdeal S = Ideal.span (paramTuple u v z '' {j : Fin 3 | (j : ℕ) < 3}) := by
  rw [← span_range_paramTuple hspan]; congr 1; ext x
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j.2, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩

/-- Lifting maximal-ideal membership from `S ⧸ p` back to `S`. -/
theorem mem_maximalIdeal_of_mk_mem {p : Ideal S} [p.IsPrime] [IsLocalRing (S ⧸ p)] {r : S}
    (hr : Ideal.Quotient.mk p r ∈ maximalIdeal (S ⧸ p)) : r ∈ maximalIdeal S := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
    Ideal.Quotient.mk_surjective] at hr
  obtain ⟨r', hr', hrr'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hr
  have hsub : r - r' ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hrr', sub_self])
  rw [show r = r' + (r - r') by ring]
  exact (maximalIdeal S).add_mem hr' (IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top hsub)

/-- Maximal-ideal membership is invariant under `Subalgebra.restrictScalars`. -/
theorem restrictScalars_mem_maximalIdeal_iff {A K : Type u} [CommRing A] [CommRing K]
    [Algebra A K] {C : Type u} [CommRing C] [Algebra C K] [Algebra A C] [IsScalarTower A C K]
    (B : Subalgebra C K) [IsLocalRing B] [IsLocalRing (B.restrictScalars A)]
    {x : K} (hx : x ∈ B) :
    (⟨x, hx⟩ : B.restrictScalars A) ∈ maximalIdeal (B.restrictScalars A) ↔
      (⟨x, hx⟩ : B) ∈ maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal]
  constructor <;> intro h hu <;> apply h <;> obtain ⟨u, hu_eq⟩ := hu
  · exact ⟨⟨⟨u.1.1, u.1.2⟩, ⟨u.2.1, u.2.2⟩, Subtype.ext (congrArg Subtype.val u.3),
      Subtype.ext (congrArg Subtype.val u.4)⟩, Subtype.ext (congrArg Subtype.val hu_eq)⟩
  · exact ⟨⟨⟨u.1.1, u.1.2⟩, ⟨u.2.1, u.2.2⟩, Subtype.ext (congrArg Subtype.val u.3),
      Subtype.ext (congrArg Subtype.val u.4)⟩, Subtype.ext (congrArg Subtype.val hu_eq)⟩

/-- `FractionRing (S ⧸ p)` is the fraction field of the image of `affineBlowupToFractionRing`. -/
theorem isFractionRing_affineBlowupRange {a : S} {p : Ideal S} [p.IsPrime] (hap : a ∉ p) :
    let φ := affineBlowupToFractionRing p hap
    have _ : FaithfulSMul φ.range (FractionRing (S ⧸ p)) :=
      (faithfulSMul_iff_algebraMap_injective φ.range _).mpr Subtype.val_injective
    IsFractionRing φ.range (FractionRing (S ⧸ p)) := by
  intro φ _
  exact IsFractionRing.of_field φ.range (FractionRing (S ⧸ p)) fun w ↦ by
    obtain ⟨c₁, c₂, _, rfl⟩ := IsFractionRing.div_surjective (S ⧸ p) w
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
    exact ⟨⟨_, ⟨algebraMap S _ r₁, affineBlowupToFractionRing_algebraMap p hap r₁⟩⟩,
      ⟨_, ⟨algebraMap S _ r₂, affineBlowupToFractionRing_algebraMap p hap r₂⟩⟩, rfl⟩

/-- Opaque-domain helper: in a domain `B` of Krull dimension `≤ 3` containing a strict chain
`⊥ < p₁ < p_B < Q` of primes, `Q` is maximal, `ringKrullDim B_Q = 3`, and
`ringKrullDim (B_Q ⧸ p_B · B_Q) = 1`. Keeping `B` opaque prevents typeclass unfolding of
`affineBlowup`. -/
private lemma dim_props_of_chain_in_dim_le_three {B : Type u} [CommRing B] [IsDomain B]
    (hdimB : ringKrullDim B ≤ 3) {p₁ p_B Q : Ideal B}
    (hp₁_prime : p₁.IsPrime) (hpB_prime : p_B.IsPrime) (hQ : Q.IsPrime)
    (hp₁_ne_bot : p₁ ≠ ⊥) (hp₁_lt_pB : p₁ < p_B) (hpQ : p_B < Q) :
    Q.IsMaximal ∧ ringKrullDim (Localization.AtPrime Q) = 3 ∧
      ringKrullDim (Localization.AtPrime Q ⧸
        p_B.map (algebraMap B (Localization.AtPrime Q))) = 1 := by
  have _ : Q.IsPrime := hQ
  have hQ_max : Q.IsMaximal := by
    by_contra hnot
    obtain ⟨M, hM_max, hQM⟩ := Ideal.exists_le_maximal Q hQ.ne_top
    have h4 : (4 : WithBot ℕ∞) ≤ ringKrullDim B := le_ringKrullDim_of_ltSeries (R := B)
      { length := 4
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p₁, hp₁_prime⟩, ⟨p_B, hpB_prime⟩,
          ⟨Q, hQ⟩, ⟨M, hM_max.isPrime⟩]
        step := fun i ↦ by
          fin_cases i
          · exact bot_lt_iff_ne_bot.mpr hp₁_ne_bot
          · exact hp₁_lt_pB
          · exact hpQ
          · exact lt_of_le_of_ne hQM fun h ↦ hnot (h ▸ hM_max) }
    exact absurd (h4.trans hdimB) (by decide)
  let B_Q := Localization.AtPrime Q
  have hmap_prime : ∀ (P : Ideal B), P.IsPrime → P ≤ Q → (P.map (algebraMap B B_Q)).IsPrime :=
    fun P hP hPQ ↦ IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl B_Q P hP
      (Set.disjoint_left.mpr fun _ hx hP' ↦ hx (hPQ hP'))
  have hmap_strict : ∀ (P₁ P₂ : Ideal B), P₁.IsPrime → P₂.IsPrime → P₁ < P₂ → P₂ ≤ Q →
      P₁.map (algebraMap B B_Q) < P₂.map (algebraMap B B_Q) := fun P₁ P₂ h1 h2 hlt h2Q ↦
    lt_of_le_of_ne (Ideal.map_mono hlt.le) fun hEq ↦ hlt.ne (by
      have hu1 := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl B_Q h1
        (Set.disjoint_left.mpr fun _ hx hP' ↦ hx (h2Q (hlt.le hP')))
      have hu2 := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl B_Q h2
        (Set.disjoint_left.mpr fun _ hx hP' ↦ hx (h2Q hP'))
      ext x
      have hx1 := SetLike.ext_iff.mp hu1 x
      have hx2 := SetLike.ext_iff.mp hu2 x
      exact hx1.symm.trans
        ((by rw [hEq] : x ∈ (P₁.map _).under B ↔ x ∈ (P₂.map _).under B).trans hx2))
  have hdimQ : ringKrullDim B_Q = 3 := le_antisymm
    ((ringKrullDim_localization_le Q.primeCompl B_Q).trans hdimB) (le_ringKrullDim_of_ltSeries
      { length := 3
        toFun := ![⟨(⊥ : Ideal B).map (algebraMap B B_Q), hmap_prime ⊥ Ideal.isPrime_bot bot_le⟩,
          ⟨p₁.map (algebraMap B B_Q), hmap_prime p₁ hp₁_prime (hp₁_lt_pB.trans hpQ).le⟩,
          ⟨p_B.map (algebraMap B B_Q), hmap_prime p_B hpB_prime hpQ.le⟩,
          ⟨Q.map (algebraMap B B_Q), hmap_prime Q hQ le_rfl⟩]
        step := fun i ↦ by
          fin_cases i
          · exact hmap_strict ⊥ p₁ Ideal.isPrime_bot hp₁_prime
              (bot_lt_iff_ne_bot.mpr hp₁_ne_bot) (hp₁_lt_pB.trans hpQ).le
          · exact hmap_strict p₁ p_B hp₁_prime hpB_prime hp₁_lt_pB hpQ.le
          · exact hmap_strict p_B Q hpB_prime hQ hpQ le_rfl })
  let p_Q : Ideal B_Q := p_B.map (algebraMap B B_Q)
  have hpQ_prime : p_Q.IsPrime := hmap_prime p_B hpB_prime hpQ.le
  have _ : IsDomain (B_Q ⧸ p_Q) := (Ideal.Quotient.isDomain_iff_prime p_Q).mpr hpQ_prime
  have _ : Nonempty (PrimeSpectrum (B_Q ⧸ p_Q)) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  have hdim_quot : ringKrullDim (B_Q ⧸ p_Q) = 1 := le_antisymm (by
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun ser ↦ ?_)
    by_contra hgt
    have h2 : 2 ≤ ser.length := by
      cases hn : ser.length with
      | zero => rw [hn] at hgt; exact absurd (by decide) hgt
      | succ n => cases n with
        | zero => rw [hn] at hgt; exact absurd (by decide) hgt
        | succ m => omega
    let lift : PrimeSpectrum (B_Q ⧸ p_Q) → Ideal B := fun q ↦
      (q.asIdeal.comap (Ideal.Quotient.mk p_Q)).comap (algebraMap B B_Q)
    have hlift_strict : ∀ q₁ q₂, q₁ < q₂ → lift q₁ < lift q₂ := fun q₁ q₂ hlt ↦
      lt_of_le_of_ne (Ideal.comap_mono (Ideal.comap_mono hlt.le)) fun hEq ↦
        hlt.ne (PrimeSpectrum.ext (by
          have hcomap_eq : q₁.asIdeal.comap (Ideal.Quotient.mk p_Q) =
              q₂.asIdeal.comap (Ideal.Quotient.mk p_Q) := by
            rw [← IsLocalization.map_under Q.primeCompl B_Q (q₁.asIdeal.comap _),
              ← IsLocalization.map_under Q.primeCompl B_Q (q₂.asIdeal.comap _)]
            exact congrArg (Ideal.map (algebraMap B B_Q)) hEq
          rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q₁.asIdeal,
            ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q₂.asIdeal,
            hcomap_eq]))
    let q₀ := ser ⟨0, by omega⟩; let q₁ := ser ⟨1, by omega⟩; let q₂ := ser ⟨2, by omega⟩
    have hlift_ge : p_B ≤ lift q₀ := fun b hb ↦ by
      change Ideal.Quotient.mk p_Q (algebraMap B B_Q b) ∈ q₀.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hb)]
      exact q₀.asIdeal.zero_mem
    have h4 : (4 : WithBot ℕ∞) ≤ ringKrullDim B := le_ringKrullDim_of_ltSeries (R := B)
      { length := 4
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p₁, hp₁_prime⟩,
          ⟨lift q₀, (q₀.isPrime.comap _).comap _⟩, ⟨lift q₁, (q₁.isPrime.comap _).comap _⟩,
          ⟨lift q₂, (q₂.isPrime.comap _).comap _⟩]
        step := fun i ↦ by
          fin_cases i
          · exact bot_lt_iff_ne_bot.mpr hp₁_ne_bot
          · exact lt_of_lt_of_le hp₁_lt_pB hlift_ge
          · exact hlift_strict q₀ q₁ (ser.strictMono (Fin.mk_lt_mk.mpr (by omega)))
          · exact hlift_strict q₁ q₂ (ser.strictMono (Fin.mk_lt_mk.mpr (by omega))) }
    exact absurd (h4.trans hdimB) (by decide)) (by
    have hpQ_lt : p_Q < maximalIdeal B_Q := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q B_Q]
      exact hmap_strict p_B Q hpB_prime hQ hpQ le_rfl
    let mQ : Ideal (B_Q ⧸ p_Q) := (maximalIdeal B_Q).map (Ideal.Quotient.mk p_Q)
    have hmQ_prime : mQ.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hpQ_lt.le)
    have hmQ_ne : mQ ≠ ⊥ := fun h0 ↦ hpQ_lt.ne (le_antisymm hpQ_lt.le fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp (h0 ▸ Ideal.mem_map_of_mem _ hx)))
    have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (B_Q ⧸ p_Q) :=
      le_ringKrullDim_of_ltSeries (R := B_Q ⧸ p_Q)
        { length := 1, toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨mQ, hmQ_prime⟩]
          step := fun i ↦ by fin_cases i; exact bot_lt_iff_ne_bot.mpr hmQ_ne }
    exact h1)
  exact ⟨hQ_max, hdimQ, hdim_quot⟩

/-- Basic dimension and chain properties of a height-2 prime `p` (`ringKrullDim (S ⧸ p) = 1`)
on an affine blowup chart `B_a = (maximalIdeal S).affineBlowup a (Localization.Away a)` of a
3-dimensional regular local ring `S`. -/
theorem affineBlowup_dim3_strictTransform_props (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3)
    (p : Ideal S) [p.IsPrime] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    (hap : paramTuple u v z j ∉ p) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    let p_B := affineBlowupStrictTransformPrime p hap
    ringKrullDim B ≤ 3 ∧
    (∀ (Q : Ideal B) [Q.IsPrime], p_B < Q →
      Q.IsMaximal ∧ ringKrullDim (Localization.AtPrime Q) = 3 ∧
      ringKrullDim (Localization.AtPrime Q ⧸
        p_B.map (algebraMap B (Localization.AtPrime Q))) = 1) ∧
    Set.Finite { Q : { Q : PrimeSpectrum B // p_B ≤ Q.asIdeal } |
      algebraMap S B a ∈ Q.1.asIdeal } := by
  classical
  intro a B p_B
  have hdimB : ringKrullDim B ≤ 3 :=
    ringKrullDim_affineBlowup_of_regularSystem_le (le_refl 3)
      (span_range_paramTuple hspan) (spanFinrank_maximalIdeal_eq_three hdim)
      (span_paramTuple_image_lt_three hspan) j
  have ham : a ∈ maximalIdeal S := span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hap (show a ∈ p by rw [h0]; exact p.zero_mem)
  have hpow : Submonoid.powers a ≤ nonZeroDivisors S := fun _ ⟨n, hn⟩ ↦
    hn ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) n
  have _ : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hpow
  have _ : IsDomain B := Subalgebra.isDomain B
  have hp_ht : p.height = 2 := by
    have hcm := TauCeti.IsRegularLocalRing.isCohenMacaulay.height_add_ringKrullDim_quotient p
    rw [hp_dim, hdim] at hcm
    cases hh : p.height with
    | top => rw [hh] at hcm; exact absurd hcm (by decide)
    | coe n =>
      rw [hh] at hcm
      have hn : n + 1 = 3 := by
        have h1 : ((n + 1 : ℕ) : WithBot ℕ∞) = ((3 : ℕ) : WithBot ℕ∞) := by simpa using hcm
        exact Nat.cast_injective (WithBot.coe_injective h1)
      exact congrArg Nat.cast (show n = 2 by omega)
  obtain ⟨p₀, hp₀_prime, hp₀_ne, hp₀_lt_p⟩ : ∃ p₀ : Ideal S, p₀.IsPrime ∧ p₀ ≠ ⊥ ∧ p₀ < p := by
    have hht2 : Order.height (⟨p, ‹p.IsPrime›⟩ : PrimeSpectrum S) = (1 : ℕ) + 1 := by
      rw [← PrimeSpectrum.height_eq_orderHeight ⟨p, ‹p.IsPrime›⟩]; exact hp_ht
    obtain ⟨_, ⟨q, hq_lt, hq_ht⟩, _⟩ := (Order.height_eq_coe_add_one_iff).mp hht2
    have hq_ht1 : q.asIdeal.height = 1 :=
      (PrimeSpectrum.height_eq_orderHeight q).trans hq_ht
    exact ⟨q.asIdeal, q.isPrime, Ideal.ne_bot_of_height_eq_one hq_ht1, hq_lt⟩
  have _ : p₀.IsPrime := hp₀_prime
  have ha_not_p₀ : a ∉ p₀ := fun h ↦ hap (hp₀_lt_p.le h)
  let p₁ : Ideal B := affineBlowupStrictTransformPrime p₀ ha_not_p₀
  have hp₁_prime : p₁.IsPrime := affineBlowupStrictTransformPrime_isPrime p₀ ha_not_p₀
  have hp₁_ne_bot : p₁ ≠ ⊥ := fun h0 ↦ by
    obtain ⟨x, hxp₀, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp₀_ne
    have h1 : p₀ = p₁.comap (algebraMap S B) :=
      (affineBlowupStrictTransformPrime_comap p₀ ha_not_p₀).symm
    rw [h0] at h1
    have hxB0 : algebraMap S B x = 0 :=
      Ideal.mem_bot.mp (by rw [← Ideal.mem_comap, ← h1]; exact hxp₀)
    exact hx0 (IsLocalization.injective (Localization.Away a) hpow
      ((congrArg Subtype.val hxB0).trans (map_zero _).symm))
  have hp₁_lt_pB : p₁ < p_B := by
    refine lt_of_le_of_ne (fun b hb ↦ ?_) fun hEq ↦ hp₀_lt_p.ne (by
      have h1 : p₁.comap (algebraMap S B) = p₀ :=
        affineBlowupStrictTransformPrime_comap p₀ ha_not_p₀
      have h2 : p_B.comap (algebraMap S B) = p := affineBlowupStrictTransformPrime_comap p hap
      rw [← h1, ← h2, hEq])
    obtain ⟨k, w, _, hbk⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away a) ham).mp b.2
    have hbkB : algebraMap S B a ^ k * b = algebraMap S B w := Subtype.ext (by
      simpa [Subalgebra.coe_mul, Subalgebra.coe_pow] using hbk)
    have hwp : w ∈ p := hp₀_lt_p.le ((affineBlowupStrictTransformPrime_comap p₀ ha_not_p₀).le
      (show algebraMap S B w ∈ p₁ from hbkB ▸ p₁.mul_mem_left _ hb))
    exact ((affineBlowupStrictTransformPrime_isPrime p hap).mem_or_mem
      (show algebraMap S B a ^ k * b ∈ p_B from
        hbkB.symm ▸ (affineBlowupStrictTransformPrime_comap p hap).ge hwp)).resolve_left fun hpow ↦
        notMem_affineBlowupStrictTransformPrime_param p hap
          ((affineBlowupStrictTransformPrime_isPrime p hap).mem_of_pow_mem k hpow)
  have hQ_props : ∀ (Q : Ideal B) [Q.IsPrime], p_B < Q →
      Q.IsMaximal ∧ ringKrullDim (Localization.AtPrime Q) = 3 ∧
      ringKrullDim (Localization.AtPrime Q ⧸
        p_B.map (algebraMap B (Localization.AtPrime Q))) = 1 := fun Q hQ hpQ ↦
    dim_props_of_chain_in_dim_le_three hdimB hp₁_prime
      (affineBlowupStrictTransformPrime_isPrime p hap) hQ hp₁_ne_bot hp₁_lt_pB hpQ
  have _ : IsRegularRing B := isRegularRing_pointBlowup hdim hspan j
  let J : Ideal B := p_B ⊔ Ideal.span {algebraMap S B a}
  have hfin : Set.Finite { Q : { Q : PrimeSpectrum B // p_B ≤ Q.asIdeal } |
      algebraMap S B a ∈ Q.1.asIdeal } := by
    have hinj : Function.Injective
        (fun Q : { Q : PrimeSpectrum B // p_B ≤ Q.asIdeal } ↦ Q.1.asIdeal) :=
      fun _ _ h ↦ Subtype.ext (PrimeSpectrum.ext h)
    refine Set.Finite.of_finite_image ((J.finite_minimalPrimes_of_isNoetherianRing B).subset ?_)
      hinj.injOn
    rintro _ ⟨Q, haQ, rfl⟩
    refine ⟨⟨Q.1.isPrime, sup_le Q.2 ((Ideal.span_singleton_le_iff_mem _).mpr haQ)⟩,
      fun P ⟨hP, hJP⟩ hPQ ↦ ?_⟩
    have _ : P.IsPrime := hP
    have hp_lt_P : p_B < P := lt_of_le_of_ne (le_sup_left.trans hJP) fun hEq ↦ by
      have haP : algebraMap S B a ∈ P := (le_sup_right.trans hJP) (Ideal.mem_span_singleton_self _)
      rw [← hEq] at haP
      exact notMem_affineBlowupStrictTransformPrime_param p hap haP
    exact ((hQ_props P hp_lt_P).1.eq_of_le Q.1.isPrime.ne_top hPQ).ge
  exact ⟨hdimB, hQ_props, hfin⟩

/-- The localized strict-transform subalgebra `(B_a)_Q ⧸ p_a` realized directly as a
`Subalgebra (S ⧸ p) (FractionRing (S ⧸ p))`. -/
noncomputable def strictTransformSubalgebra {a : S} {p : Ideal S} [p.IsPrime] (hap : a ∉ p)
    (Q : Ideal ((maximalIdeal S).affineBlowup a (Localization.Away a))) [Q.IsPrime]
    (hpQ : affineBlowupStrictTransformPrime p hap ≤ Q) :
    Subalgebra (S ⧸ p) (FractionRing (S ⧸ p)) :=
  let φ := affineBlowupToFractionRing p hap
  have _ : FaithfulSMul φ.range (FractionRing (S ⧸ p)) :=
    (faithfulSMul_iff_algebraMap_injective φ.range _).mpr Subtype.val_injective
  have _ : IsFractionRing φ.range (FractionRing (S ⧸ p)) := isFractionRing_affineBlowupRange hap
  let q : Ideal φ.range := Q.map φ.rangeRestrict
  have _ : q.IsPrime := Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective
    (fun _ hb ↦ hpQ (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
  let Vq := Localization.subalgebra.ofField (FractionRing (S ⧸ p)) q.primeCompl
    (primeCompl_le_nonZeroDivisors q)
  { carrier := (Vq : Set (FractionRing (S ⧸ p)))
    mul_mem' := Vq.mul_mem', one_mem' := Vq.one_mem',
    add_mem' := Vq.add_mem', zero_mem' := Vq.zero_mem',
    algebraMap_mem' := fun c ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (affineBlowupToFractionRing_algebraMap p hap r).symm ▸
        Vq.algebraMap_mem (φ.rangeRestrict (algebraMap S _ r)) }

/-- Canonical ring equivalence between `strictTransformSubalgebra` and the localization of
`φ.range` at `q = Q.map φ.rangeRestrict` inside `FractionRing (S ⧸ p)`. -/
noncomputable def strictTransformSubalgebraEquivLoc {a : S} {p : Ideal S} [p.IsPrime]
    (hap : a ∉ p) (Q : Ideal ((maximalIdeal S).affineBlowup a (Localization.Away a))) [Q.IsPrime]
    (hpQ : affineBlowupStrictTransformPrime p hap ≤ Q) :
    let φ := affineBlowupToFractionRing p hap
    have _ : FaithfulSMul φ.range (FractionRing (S ⧸ p)) :=
      (faithfulSMul_iff_algebraMap_injective φ.range _).mpr Subtype.val_injective
    have _ : IsFractionRing φ.range (FractionRing (S ⧸ p)) := isFractionRing_affineBlowupRange hap
    let q : Ideal φ.range := Q.map φ.rangeRestrict
    have _ : q.IsPrime := Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective
      (fun _ hb ↦ hpQ (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
    Localization.subalgebra.ofField (FractionRing (S ⧸ p)) q.primeCompl
      (primeCompl_le_nonZeroDivisors q) ≃+* strictTransformSubalgebra hap Q hpQ :=
  { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
    map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }

@[simp]
theorem strictTransformSubalgebraEquivLoc_val {a : S} {p : Ideal S} [p.IsPrime]
    (hap : a ∉ p) (Q : Ideal ((maximalIdeal S).affineBlowup a (Localization.Away a))) [Q.IsPrime]
    (hpQ : affineBlowupStrictTransformPrime p hap ≤ Q) (x) :
    ((strictTransformSubalgebraEquivLoc hap Q hpQ x : strictTransformSubalgebra hap Q hpQ) :
      FractionRing (S ⧸ p)) = x.1 :=
  rfl

@[simp]
theorem strictTransformSubalgebraEquivLoc_symm_val {a : S} {p : Ideal S} [p.IsPrime]
    (hap : a ∉ p) (Q : Ideal ((maximalIdeal S).affineBlowup a (Localization.Away a))) [Q.IsPrime]
    (hpQ : affineBlowupStrictTransformPrime p hap ≤ Q)
    (x : strictTransformSubalgebra hap Q hpQ) :
    ((strictTransformSubalgebraEquivLoc hap Q hpQ).symm x : FractionRing (S ⧸ p)) = x.1 :=
  rfl

/-- Shared local-subalgebra identification of `(B_j)_Q ⧸ p_j` inside `FractionRing (S ⧸ p)`. -/
theorem strictTransformSubalgebra_props (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3)
    (p : Ideal S) [p.IsPrime] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    (hap : paramTuple u v z j ∉ p)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j)))) [Q.IsPrime]
    (hpQ : affineBlowupStrictTransformPrime p hap ≤ Q)
    (haQ : algebraMap S _ (paramTuple u v z j) ∈ Q) :
    let Bq_sub := strictTransformSubalgebra hap Q hpQ
    have _ : IsLocalRing (S ⧸ p) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    Nonempty ((Localization.AtPrime Q ⧸
      (affineBlowupStrictTransformPrime p hap).map (algebraMap _ (Localization.AtPrime Q))) ≃+*
      Bq_sub) ∧
    IsLocalRing Bq_sub ∧ IsNoetherianRing Bq_sub ∧ ringKrullDim Bq_sub = 1 ∧
    (∀ (_ : IsLocalRing Bq_sub) (c : S ⧸ p), c ∈ maximalIdeal (S ⧸ p) →
      algebraMap (S ⧸ p) Bq_sub c ∈ maximalIdeal Bq_sub) := by
  intro Bq_sub _
  let φ := affineBlowupToFractionRing p hap
  have _ : FaithfulSMul φ.range (FractionRing (S ⧸ p)) :=
    (faithfulSMul_iff_algebraMap_injective φ.range _).mpr Subtype.val_injective
  have _ : IsFractionRing φ.range (FractionRing (S ⧸ p)) := isFractionRing_affineBlowupRange hap
  let q : Ideal φ.range := Q.map φ.rangeRestrict
  have _ : q.IsPrime := Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective
    (fun _ hb ↦ hpQ (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
  let Vq := Localization.subalgebra.ofField (FractionRing (S ⧸ p)) q.primeCompl
    (primeCompl_le_nonZeroDivisors q)
  have hne0 := localization_quotient_equiv_subalgebra φ Q hpQ
  let e0 := Classical.choice hne0
  let eLoc := strictTransformSubalgebraEquivLoc hap Q hpQ
  let eBq : (Localization.AtPrime Q ⧸
      (affineBlowupStrictTransformPrime p hap).map (algebraMap _ (Localization.AtPrime Q))) ≃+*
      Bq_sub := e0.trans eLoc
  have hne : Nonempty _ := ⟨eBq⟩
  have _ : IsRegularRing ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j))) := isRegularRing_pointBlowup hdim hspan j
  have _ : IsLocalRing Vq := IsLocalization.AtPrime.isLocalRing Vq q
  have hloc : IsLocalRing Bq_sub := IsLocalRing.of_surjective' eLoc.toRingHom eLoc.surjective
  have hnoeth : IsNoetherianRing Bq_sub := isNoetherianRing_of_ringEquiv _ eBq
  have hp_lt_Q : affineBlowupStrictTransformPrime p hap < Q := lt_of_le_of_ne hpQ fun hEq ↦
    notMem_affineBlowupStrictTransformPrime_param p hap (hEq ▸ haQ)
  have hdim_Bq : ringKrullDim Bq_sub = 1 := (ringKrullDim_eq_of_ringEquiv eBq.symm).trans
    ((affineBlowup_dim3_strictTransform_props hdim hspan j p hp_dim hap).2.1 Q hp_lt_Q).2.2
  have hdom : ∀ (h : IsLocalRing Bq_sub) (c : S ⧸ p), c ∈ maximalIdeal (S ⧸ p) →
      algebraMap (S ⧸ p) Bq_sub c ∈ maximalIdeal Bq_sub := fun h c hc ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hrm : r ∈ maximalIdeal S := mem_maximalIdeal_of_mk_mem hc
    have hrQ : algebraMap S ((maximalIdeal S).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j))) r ∈ Q := by
      have hmul : algebraMap S ((maximalIdeal S).affineBlowup (paramTuple u v z j)
            (Localization.Away (paramTuple u v z j))) r =
          algebraMap S _ (paramTuple u v z j) *
            ⟨divBy r (paramTuple u v z j), Ideal.divBy_mem_affineBlowup hrm⟩ :=
        Subtype.ext (algebraMap_mul_divBy r _).symm
      rw [hmul]; exact Q.mul_mem_right _ haQ
    have hmem := (IsLocalization.AtPrime.to_map_mem_maximal_iff Vq q
      (φ.rangeRestrict (algebraMap S _ r))).mpr (Ideal.mem_map_of_mem _ hrQ)
    have hmap : eLoc (algebraMap φ.range Vq (φ.rangeRestrict (algebraMap S _ r))) =
        algebraMap (S ⧸ p) Bq_sub (Ideal.Quotient.mk p r) :=
      Subtype.ext (affineBlowupToFractionRing_algebraMap p hap r)
    rw [← hmap, ← IsLocalRing.map_maximalIdeal_of_surjective eLoc.toRingHom eLoc.surjective]
    exact Ideal.mem_map_of_mem _ hmem
  exact ⟨hne, hloc, hnoeth, hdim_Bq, hdom⟩

end Dim3CurveCharts

end AlgebraicGeometry
