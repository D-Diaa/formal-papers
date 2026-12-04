/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3BertiniField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Algebraic Bertini Irreducibility: Shear Subfield Closure

This module proves that for an algebraically closed field `k` of characteristic zero and a finite
extension `K / k(x, y)`:
- `mem_range_shearHom_of_isIntegral`: the shear subfield `k(T, y - T x)` is algebraically closed
  in `K(T)`.
- `irreducible_map_shearHom`: any monic irreducible polynomial over `k(T, u)` remains irreducible
  over `K(T)` along `shearHom k K`.
-/

public section

open Polynomial MvPolynomial CategoryTheory
open TauCeti

namespace AlgebraicGeometry.K3Projective

noncomputable section

section ShearSubfieldClosure

/-- Every finite place `w` of a finite extension `L / k(T, y - T x)` inside `K(T)` is unramified
over `k(T, y - T x)`. -/
private lemma ramificationIdx_eq_one_of_finite {k K : Type*} [Field k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) K]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin 2) k)) K]
    [Algebra (RatFunc k) (RatFunc K)]
    [Algebra (RatFunc (RatFunc k)) (RatFunc K)]
    [IsScalarTower (RatFunc k) (RatFunc (RatFunc k)) (RatFunc K)]
    (hAlg_kT : algebraMap (RatFunc k) (RatFunc K) = ratFuncMapHom k K)
    (hAlg_F₁ : algebraMap (RatFunc (RatFunc k)) (RatFunc K) = shearHom k K)
    (L : IntermediateField (RatFunc (RatFunc k)) (RatFunc K))
    [FiniteDimensional (RatFunc (RatFunc k)) L]
    [IsScalarTower (RatFunc k) L (RatFunc K)]
    (w : Place (RatFunc k) L)
    (hw_fin : w.restrict (RatFunc k) (RatFunc (RatFunc k)) ≠ Place.infty (RatFunc k)) :
    Place.ramificationIdx (RatFunc (RatFunc k)) w = 1 := by
  let R₂ := MvPolynomial (Fin 2) k
  let K₀ := FractionRing R₂
  let kT := RatFunc k
  let F₁ := RatFunc kT
  let KT := RatFunc K
  let x : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 0))
  let y : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 1))
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (w.restrict kT F₁) with
    hinf | ⟨q, hq, hres⟩
  · exact absurd hinf hw_fin
  obtain ⟨G, c, hc0, hG_map, hHK_sqf⟩ := exists_primPart_shear_squarefree (K := K) hq
  let H_R₂ : R₂[X] := shearPolyEquiv k (Polynomial.C G)
  let H_K : K[X] := (H_R₂.map (algebraMap R₂ K₀)).map (algebraMap K₀ K)
  change Squarefree H_K at hHK_sqf
  -- Compute `w.ord g_L = e` where `g_L` is the image of `G` in `L`.
  let g_F₁ : F₁ := algebraMap kT[X] F₁ (G.map (algebraMap k[X] kT))
  let g_L : L := algebraMap F₁ L g_F₁
  have hq_unif : (Place.adicOfIrreducible hq).ord (algebraMap kT[X] F₁ q) = 1 :=
    (Place.adicOfIrreducible hq).isUniformizer_iff_ord_eq_one.mp
      (Place.isUniformizer_adicOfIrreducible hq)
  have hg_F₁_ne : g_F₁ ≠ 0 := by
    have hne : G.map (algebraMap k[X] kT) ≠ 0 := by
      change G.map (algebraMap k[X] (RatFunc k)) ≠ 0
      rw [hG_map]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hq.ne_zero
    exact (map_ne_zero_iff _ (IsFractionRing.injective kT[X] F₁)).mpr hne
  have hord_g_F₁ : (w.restrict kT F₁).ord g_F₁ = 1 := by
    rw [hres]
    have hg_eq : g_F₁ = algebraMap kT F₁ c * algebraMap kT[X] F₁ q := by
      change algebraMap kT[X] F₁ (G.map (algebraMap k[X] (RatFunc k))) = _
      rw [hG_map, map_mul, RatFunc.algebraMap_C]
      rfl
    rw [hg_eq, (Place.adicOfIrreducible hq).ord_mul
      ((map_ne_zero_iff _ (algebraMap kT F₁).injective).mpr hc0)
      ((map_ne_zero_iff _ (IsFractionRing.injective kT[X] F₁)).mpr hq.ne_zero),
      (Place.adicOfIrreducible hq).ord_algebraMap, zero_add, hq_unif]
  let e : ℕ := Place.ramificationIdx F₁ w
  have hord_g_L : w.ord g_L = (e : ℤ) := by
    have h := Place.ord_algebraMap_restrict kT F₁ w g_F₁
    rw [hord_g_F₁, mul_one] at h
    exact h
  have hg_L_ne : g_L ≠ 0 := (map_ne_zero_iff _ (algebraMap F₁ L).injective).mpr hg_F₁_ne
  obtain ⟨π, hπ_unif⟩ := w.exists_isUniformizer
  obtain ⟨u₀, hu₀⟩ := w.exists_eq_zpow_mul_unit hπ_unif hg_L_ne
  rw [hord_g_L, zpow_natCast] at hu₀
  have hπ_ord : w.ord π = 1 := w.isUniformizer_iff_ord_eq_one.mp hπ_unif
  have hπ_ne : π ≠ 0 := fun h0 ↦ by rw [h0, w.ord_zero] at hπ_ord; omega
  have hπ_mem : π ∈ w.integers := w.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hπ_max : (⟨π, hπ_mem⟩ : w.integers) ∈ IsLocalRing.maximalIdeal w.integers := by
    rw [w.mem_maximalIdeal_iff_ord_pos hπ_ne]
    change 0 < w.ord π
    omega
  -- Show `g_L` maps to `algebraMap K[X] KT H_K` in `KT`.
  have hg_KT : (g_L : KT) = algebraMap K[X] KT H_K := by
    have h1 : (g_L : KT) = shearHom k K g_F₁ := by
      change algebraMap L KT (algebraMap F₁ L g_F₁) = shearHom k K g_F₁
      rw [← IsScalarTower.algebraMap_apply F₁ L KT, hAlg_F₁]
    rw [h1]
    have hev := shearHom_algebraMap k K (G.map (algebraMap k[X] kT))
    change shearHom k K (algebraMap kT[X] F₁ (G.map (algebraMap k[X] kT))) = _
    rw [hev]
    let lhs : k[X][X] →+* KT :=
      (Polynomial.eval₂RingHom (ratFuncMapHom k K)
        (RatFunc.C y - RatFunc.X * RatFunc.C x)).comp
        (Polynomial.mapRingHom (algebraMap k[X] kT))
    let rhs : k[X][X] →+* KT :=
      (((algebraMap K[X] KT).comp (Polynomial.mapRingHom (algebraMap K₀ K))).comp
        (Polynomial.mapRingHom (algebraMap R₂ K₀))).comp
        ((shearPolyEquiv k).toRingHom.comp Polynomial.C)
    change lhs G = rhs G
    congr 1
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext a
        simp only [lhs, rhs, kT, KT, R₂, K₀, RingHom.comp_apply, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          RatFunc.algebraMap_C, ratFuncMapHom_C, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, shearPolyEquiv_C_C, MvPolynomial.C_eq_algebraMap,
          ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k)
            (FractionRing (MvPolynomial (Fin 2) k)),
          ← IsScalarTower.algebraMap_apply k (FractionRing (MvPolynomial (Fin 2) k)) K]
      · simp only [lhs, rhs, kT, KT, R₂, K₀, RingHom.comp_apply, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          RatFunc.algebraMap_X, ratFuncMapHom_X, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, shearPolyEquiv_C_C, Polynomial.map_X]
    · simp only [lhs, rhs, kT, KT, R₂, K₀, x, y, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, shearPolyEquiv_C_X,
        Polynomial.map_C, map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        mul_comm (RatFunc.X : RatFunc K)]
  -- Embed `O_w[X]` into `KT` via `X ↦ RatFunc.C x`; this is injective since `x` is
  -- transcendental over `F₁` and `L / F₁` is algebraic.
  have hx_trans : Function.Injective
      (Polynomial.eval₂RingHom (algebraMap L KT) (RatFunc.C x)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    have halg_L : IsAlgebraic L (RatFunc.C x) :=
      ⟨r, hr0, by simpa [Polynomial.aeval_def] using hr⟩
    have _ : Algebra.IsIntegral F₁ L := Algebra.IsIntegral.of_finite F₁ L
    have halg_F₁ : IsAlgebraic F₁ (RatFunc.C x) :=
      isAlgebraic_iff_isIntegral.mpr
        (isIntegral_trans (R := F₁) (A := L) (RatFunc.C x)
          ((isAlgebraic_iff_isIntegral (K := L)).mp halg_L))
    obtain ⟨r₁, hr₁0, hr₁⟩ := halg_F₁
    rw [Polynomial.aeval_def] at hr₁
    have hr₁' : Polynomial.eval₂RingHom (shearHom k K) (RatFunc.C x) r₁ = 0 := by
      rw [Polynomial.coe_eval₂RingHom, ← hAlg_F₁]
      exact hr₁
    exact hr₁0 (transcendental_C_x_over_shearHom k K (hr₁'.trans (map_zero _).symm))
  let ιO : w.integers →+* KT := (algebraMap L KT).comp w.integers.subtype
  let evO : w.integers[X] →+* KT := Polynomial.eval₂RingHom ιO (RatFunc.C x)
  have hevO_inj : Function.Injective evO := by
    have hfac : evO = (Polynomial.eval₂RingHom (algebraMap L KT) (RatFunc.C x)).comp
        (Polynomial.mapRingHom w.integers.subtype) := by
      apply Polynomial.ringHom_ext'
      · ext a; simp [evO, ιO]
      · simp [evO]
    rw [hfac]
    exact hx_trans.comp (Polynomial.map_injective _ Subtype.val_injective)
  -- Push the prime ideal `(π) O_w[X]` to the subring `A := evO.range ≤ KT`.
  let A : Subring KT := evO.range
  let eOA : w.integers[X] ≃+* A :=
    RingEquiv.ofBijective evO.rangeRestrict
      ⟨fun a b h ↦ hevO_inj (congrArg Subtype.val h), evO.rangeRestrict_surjective⟩
  let quotW : w.integers →+* w.ResidueField := IsLocalRing.residue w.integers
  let redPoly : w.integers[X] →+* w.ResidueField[X] := Polynomial.mapRingHom quotW
  let P_O : Ideal w.integers[X] := RingHom.ker redPoly
  have _ : P_O.IsPrime := RingHom.ker_isPrime redPoly
  let P_A : Ideal A := Ideal.map eOA.toRingHom P_O
  have _ : P_A.IsPrime := Ideal.map_isPrime_of_equiv eOA
  -- Extend `LocalSubring.ofPrime A P_A` to a valuation subring `W : ValuationSubring KT`.
  obtain ⟨W, hAW⟩ := (LocalSubring.ofPrime A P_A).exists_le_valuationSubring
  have hA_le_W : A ≤ W.toSubring := (LocalSubring.le_ofPrime A P_A).trans hAW.1
  have hO_le_W : ∀ z : w.integers, (z : KT) ∈ W := fun z ↦
    hA_le_W ⟨Polynomial.C z, by simp only [evO, ιO, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RingHom.comp_apply]; rfl⟩
  have hT_mem_W : (RatFunc.X : KT) ∈ W := by
    have hT_int : algebraMap kT L (RatFunc.X : kT) ∈ w.integers := w.algebraMap_mem_integers _
    have hT_eq : ((⟨algebraMap kT L (RatFunc.X : kT), hT_int⟩ : w.integers) : KT) =
        (RatFunc.X : KT) := by
      change algebraMap L KT (algebraMap kT L (RatFunc.X : kT)) = RatFunc.X
      rw [← IsScalarTower.algebraMap_apply kT L KT, hAlg_kT]
      exact ratFuncMapHom_X k K
    rw [← hT_eq]
    exact hO_le_W _
  -- Show `π ∈ IsLocalRing.maximalIdeal W` and `(u₀ : KT)` is a unit in `W`.
  have hπ_in_PA : (⟨(π : KT), ⟨Polynomial.C ⟨π, hπ_mem⟩, by
      simp only [evO, ιO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingHom.comp_apply]; rfl⟩⟩ : A) ∈ P_A := by
    dsimp only [P_A]
    rw [Ideal.mem_map_iff_of_surjective eOA.toRingHom eOA.surjective]
    refine ⟨Polynomial.C ⟨π, hπ_mem⟩, ?_, Subtype.ext (by
      change evO (Polynomial.C ⟨π, hπ_mem⟩) = (π : KT)
      simp only [evO, ιO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
      rfl)⟩
    rw [RingHom.mem_ker]
    change (Polynomial.C ⟨π, hπ_mem⟩).map quotW = 0
    rw [Polynomial.map_C, (IsLocalRing.residue_eq_zero_iff _).mpr hπ_max, Polynomial.C_0]
  have hπ_mem_W : (π : KT) ∈ W := hO_le_W ⟨π, hπ_mem⟩
  have hπ_max_W : (⟨(π : KT), hπ_mem_W⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hloc : IsLocalHom (Subring.inclusion hAW.1) := hAW.2
    let π_A : A := ⟨(π : KT), ⟨Polynomial.C ⟨π, hπ_mem⟩, by
      simp only [evO, ιO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingHom.comp_apply]; rfl⟩⟩
    let π_loc : (LocalSubring.ofPrime A P_A).toSubring :=
      ⟨(π : KT), LocalSubring.le_ofPrime A P_A π_A.2⟩
    have hu_loc : IsUnit π_loc := hloc.map_nonunit π_loc hu
    have hmax_loc : algebraMap A (LocalSubring.ofPrime A P_A).toSubring π_A ∈
        IsLocalRing.maximalIdeal (LocalSubring.ofPrime A P_A).toSubring := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P_A
        (LocalSubring.ofPrime A P_A).toSubring]
      exact Ideal.mem_map_of_mem _ hπ_in_PA
    exact (IsLocalRing.mem_maximalIdeal π_loc).mp hmax_loc hu_loc
  have hu₀_unit_W : IsUnit (⟨((u₀ : w.integers) : KT), hO_le_W u₀.1⟩ : W) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨((u₀⁻¹ : w.integersˣ) : KT), hO_le_W (u₀⁻¹).1⟩, ?_⟩
    ext
    change algebraMap L KT ((u₀ : w.integers) : L) *
        algebraMap L KT (((u₀⁻¹ : w.integersˣ) : w.integers) : L) = 1
    rw [← map_mul, ← Subring.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one]
  -- Show every nonzero `f ∈ R₂` maps to a unit in `W`, hence `K₀ ⊆ W`, hence `K ⊆ W`.
  have hu_int : algebraMap F₁ L (RatFunc.X : F₁) ∈ w.integers := by
    have hX_v : (RatFunc.X : F₁) ∈ (w.restrict kT F₁).integers := by
      rw [hres]
      exact Place.X_mem_integers_adicOfIrreducible hq
    rw [Place.mem_integers_iff_ord_nonneg, Place.ord_algebraMap_restrict kT F₁ w (RatFunc.X : F₁)]
    have h1 : 0 ≤ (w.restrict kT F₁).ord (RatFunc.X : F₁) :=
      (w.restrict kT F₁).mem_integers_iff_ord_nonneg.mp hX_v
    exact mul_nonneg (Nat.cast_nonneg _) h1
  let u_O : w.integers := ⟨algebraMap F₁ L (RatFunc.X : F₁), hu_int⟩
  let t_O : w.integers := ⟨algebraMap kT L (RatFunc.X : kT), w.algebraMap_mem_integers _⟩
  have hf_unit_W : ∀ f : R₂, f ≠ 0 →
      ∃ hmem : RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ f)) ∈ W,
        IsUnit (⟨RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ f)), hmem⟩ : W) := by
    have hpf : ∀ f : R₂, ∃ p_f : w.integers[X],
        evO p_f = RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ f)) ∧
        (f ≠ 0 → redPoly p_f ≠ 0) := by
      intro f
      let k_to_O : k →+* w.integers :=
        RingHom.codRestrict ((algebraMap kT L).comp (algebraMap k kT)) w.integers.toSubring
          (fun a ↦ w.algebraMap_mem_integers (algebraMap k kT a))
      let p_f : w.integers[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp k_to_O)
        ![Polynomial.X, Polynomial.C t_O * Polynomial.X + Polynomial.C u_O] f
      refine ⟨p_f, ?_, ?_⟩
      · let lhs : MvPolynomial (Fin 2) k →+* KT :=
          evO.comp (MvPolynomial.eval₂Hom (Polynomial.C.comp k_to_O)
            ![Polynomial.X, Polynomial.C t_O * Polynomial.X + Polynomial.C u_O])
        let rhs : MvPolynomial (Fin 2) k →+* KT :=
          (algebraMap K KT).comp ((algebraMap K₀ K).comp (algebraMap (MvPolynomial (Fin 2) k) K₀))
        change lhs f = rhs f
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro a
          have hL : lhs (MvPolynomial.C a) =
              algebraMap L KT (algebraMap kT L (algebraMap k kT a)) := by
            simp only [lhs, evO, ιO, k_to_O, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
            rfl
          have hR : rhs (MvPolynomial.C a) = RatFunc.C (algebraMap k K a) := by
            simp only [rhs, RingHom.comp_apply, MvPolynomial.C_eq_algebraMap,
              ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) K₀,
              ← IsScalarTower.algebraMap_apply k K₀ K]
            exact RatFunc.algebraMap_C _
          rw [hL, hR, ← IsScalarTower.algebraMap_apply kT L KT, hAlg_kT]
          exact ratFuncMapHom_C k K a
        · intro i
          fin_cases i
          · change lhs (MvPolynomial.X 0) = rhs (MvPolynomial.X 0)
            simp only [lhs, rhs, evO, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
              Fin.isValue, Matrix.cons_val_zero, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
            exact (RatFunc.algebraMap_C x).symm
          · change lhs (MvPolynomial.X 1) = rhs (MvPolynomial.X 1)
            have hL : lhs (MvPolynomial.X 1) =
                algebraMap L KT (algebraMap kT L (RatFunc.X : kT)) * RatFunc.C x +
                  algebraMap L KT (algebraMap F₁ L (RatFunc.X : F₁)) := by
              simp only [lhs, evO, ιO, t_O, u_O, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
                Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
                Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
                Polynomial.eval₂_C, Polynomial.eval₂_X]
              rfl
            have hT' : algebraMap L KT (algebraMap kT L (RatFunc.X : kT)) = (RatFunc.X : KT) := by
              rw [← IsScalarTower.algebraMap_apply kT L KT, hAlg_kT]
              exact ratFuncMapHom_X k K
            have hu' : algebraMap L KT (algebraMap F₁ L (RatFunc.X : F₁)) =
                RatFunc.C y - RatFunc.X * RatFunc.C x := by
              rw [← IsScalarTower.algebraMap_apply F₁ L KT, hAlg_F₁]
              exact shearHom_X k K
            have hR : rhs (MvPolynomial.X 1) = RatFunc.C y := RatFunc.algebraMap_C y
            rw [hL, hT', hu', hR]
            ring
      · intro hf0
        let kX_to_κ : k[X] →+* w.ResidueField :=
          (quotW.comp (RingHom.codRestrict (algebraMap kT L) w.integers.toSubring
            w.algebraMap_mem_integers)).comp (algebraMap k[X] kT)
        have hkX_inj : Function.Injective kX_to_κ :=
          (RingHom.injective (quotW.comp (RingHom.codRestrict (algebraMap kT L)
            w.integers.toSubring w.algebraMap_mem_integers))).comp
            (IsFractionRing.injective k[X] kT)
        have hred_eq : redPoly p_f =
            MvPolynomial.eval₂Hom (Polynomial.C.comp (kX_to_κ.comp Polynomial.C))
              ![Polynomial.X, Polynomial.C (kX_to_κ Polynomial.X) * Polynomial.X +
                Polynomial.C (quotW u_O)] f := by
          let lhs : MvPolynomial (Fin 2) k →+* w.ResidueField[X] :=
            redPoly.comp (MvPolynomial.eval₂Hom (Polynomial.C.comp k_to_O)
              ![Polynomial.X, Polynomial.C t_O * Polynomial.X + Polynomial.C u_O])
          change lhs f = _
          congr 1
          apply MvPolynomial.ringHom_ext
          · intro a
            simp only [lhs, redPoly, kX_to_κ, k_to_O, RingHom.comp_apply,
              MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
            congr 2
          · intro i
            fin_cases i
            · change lhs (MvPolynomial.X 0) = _
              simp [lhs, redPoly]
            · change lhs (MvPolynomial.X 1) =
                MvPolynomial.eval₂Hom (Polynomial.C.comp (kX_to_κ.comp Polynomial.C))
                  ![Polynomial.X, Polynomial.C (kX_to_κ Polynomial.X) * Polynomial.X +
                    Polynomial.C (quotW u_O)] (MvPolynomial.X 1)
              simp only [lhs, redPoly, kX_to_κ, t_O, RingHom.comp_apply,
                MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
                Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
                Polynomial.map_C, Polynomial.map_X]
              congr 3
        intro hzero
        have hcoeff0 : (redPoly p_f).coeff f.totalDegree = 0 := by
          rw [hzero, Polynomial.coeff_zero]
        rw [hred_eq] at hcoeff0
        exact mvPoly_shear_coeff_totalDegree_ne_zero kX_to_κ hkX_inj (quotW u_O) hf0 hcoeff0
    intro f hf0
    obtain ⟨p_f, hp_ev, hp_red⟩ := hpf f
    have hf_A : RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ f)) ∈ A := ⟨p_f, hp_ev⟩
    have hf_not_PA : (⟨RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ f)), hf_A⟩ : A) ∉ P_A := by
      intro hmem
      dsimp only [P_A] at hmem
      rw [Ideal.mem_map_iff_of_surjective eOA.toRingHom eOA.surjective] at hmem
      obtain ⟨p', hp'_ker, hp'_eq⟩ := hmem
      have hp_eq : p' = p_f := eOA.injective (hp'_eq.trans (Subtype.ext hp_ev.symm))
      rw [hp_eq] at hp'_ker
      exact hp_red hf0 (RingHom.mem_ker.mp hp'_ker)
    have hu_loc : IsUnit (⟨RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ f)),
        LocalSubring.le_ofPrime A P_A hf_A⟩ : (LocalSubring.ofPrime A P_A).toSubring) :=
      IsLocalization.map_units (LocalSubring.ofPrime A P_A).toSubring
        (⟨⟨_, hf_A⟩, hf_not_PA⟩ : P_A.primeCompl)
    exact ⟨hA_le_W hf_A, hu_loc.map (Subring.inclusion hAW.1)⟩
  -- Deduce `RatFunc.C z ∈ W` for every `z ∈ K`, hence `K[X] ⊆ W`.
  have hK₀_le_W : ∀ z : K₀, RatFunc.C (algebraMap K₀ K z) ∈ W := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R₂) z
    have hb0 : (b : R₂) ≠ 0 := nonZeroDivisors.ne_zero hb
    rw [map_div₀, map_div₀]
    have ha_mem : RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ a)) ∈ W := by
      rcases eq_or_ne a 0 with rfl | ha0
      · simp [zero_mem]
      · exact (hf_unit_W a ha0).1
    obtain ⟨_, hb_unit⟩ := hf_unit_W b hb0
    have hb_inv_mem : (RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ b)))⁻¹ ∈ W := by
      obtain ⟨v, hv⟩ := hb_unit
      have hmul : (v⁻¹ : Wˣ).1.1 = (RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ b)))⁻¹ := by
        have hv' : (v : KT) = RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ b)) :=
          congrArg Subtype.val hv
        have h1 : (v⁻¹ : Wˣ).1.1 * (v : KT) = 1 := by
          exact_mod_cast congrArg Subtype.val v.inv_mul
        rw [hv'] at h1
        exact eq_inv_of_mul_eq_one_left h1
      rw [← hmul]
      exact (v⁻¹ : Wˣ).1.2
    rw [div_eq_mul_inv]
    exact W.toSubring.mul_mem ha_mem hb_inv_mem
  have hK_le_W : ∀ z : K, RatFunc.C z ∈ W := by
    intro z
    have hz_int : IsIntegral K₀ z := Algebra.IsIntegral.isIntegral z
    obtain ⟨p, hp_monic, hpz⟩ := hz_int
    have hCz_int : IsIntegral W (RatFunc.C z) := by
      let coeffW : ℕ → W := fun i ↦ ⟨RatFunc.C (algebraMap K₀ K (p.coeff i)), hK₀_le_W _⟩
      let pW : W[X] := ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (coeffW i) * Polynomial.X ^ i
      have hpW_map : pW.map (algebraMap W KT) =
          p.map ((algebraMap K KT).comp (algebraMap K₀ K)) := by
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_map]
        simp only [pW, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq]
        split_ifs with hi
        · rfl
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
            simp only [Finset.mem_range, not_lt] at hi; omega), map_zero, map_zero]
      have hpW_monic : pW.Monic := by
        have hinj : Function.Injective (algebraMap W KT) := Subtype.val_injective
        have hmap_monic : (pW.map (algebraMap W KT)).Monic := by
          rw [hpW_map]
          exact hp_monic.map _
        exact hinj.monic_map_iff.mpr hmap_monic
      refine ⟨pW, hpW_monic, ?_⟩
      rw [Polynomial.eval₂_eq_eval_map, hpW_map, Polynomial.eval_map]
      have heq : Polynomial.eval₂ ((algebraMap K KT).comp (algebraMap K₀ K)) (RatFunc.C z) p =
          RatFunc.C (Polynomial.eval₂ (algebraMap K₀ K) z p) :=
        (Polynomial.hom_eval₂ p (algebraMap K₀ K) (algebraMap K KT) z).symm
      rw [heq, hpz, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hCz_int
    exact hy ▸ y.2
  have hKX_le_W : ∀ p : K[X], algebraMap K[X] KT p ∈ W := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact W.toSubring.add_mem ih₁ ih₂
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      exact W.toSubring.mul_mem (hK_le_W a) (W.toSubring.pow_mem hT_mem_W n)
  -- Pull `maximalIdeal W` back to `K[X]`: it is a nonzero prime ideal `(q_K)` of the PID `K[X]`.
  let ιKX : K[X] →+* W := RingHom.codRestrict (algebraMap K[X] KT) W.toSubring hKX_le_W
  let Q : Ideal K[X] := (IsLocalRing.maximalIdeal W).comap ιKX
  have _ : Q.IsPrime := Ideal.IsPrime.comap ιKX
  have hHK_in_Q : H_K ∈ Q := by
    rw [Ideal.mem_comap]
    have hHK_eq : ιKX H_K =
        (⟨(π : KT), hπ_mem_W⟩ : W) ^ e * ⟨((u₀ : w.integers) : KT), hO_le_W u₀.1⟩ := by
      ext
      simp only [ιKX, RingHom.codRestrict_apply]
      change algebraMap K[X] KT H_K = (π : KT) ^ e * ((u₀ : w.integers) : KT)
      rw [← hg_KT]
      have hu₀' : algebraMap L KT g_L =
          algebraMap L KT π ^ e * algebraMap L KT ((u₀ : w.integers) : L) := by
        simpa only [map_mul, map_pow] using congrArg (algebraMap L KT) hu₀
      exact hu₀'
    rw [hHK_eq]
    have he_pos : 0 < e := Place.ramificationIdx_pos F₁ w
    have hπe_max : (⟨(π : KT), hπ_mem_W⟩ : W) ^ e ∈ IsLocalRing.maximalIdeal W := by
      obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero he_pos.ne'
      rw [he', pow_succ]
      exact Ideal.mul_mem_left _ _ hπ_max_W
    exact Ideal.mul_mem_right _ _ hπe_max
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hHK_in_Q
    exact hHK_sqf.ne_zero hHK_in_Q
  obtain ⟨q_K, hq_K_gen⟩ := IsPrincipalIdealRing.principal Q
  change Q = Ideal.span {q_K} at hq_K_gen
  have hq_K_prime : Prime q_K := by
    rw [← Ideal.span_singleton_prime]
    · rw [← hq_K_gen]; exact inferInstance
    · intro h0
      rw [h0, Ideal.span_singleton_zero] at hq_K_gen
      exact hQ_ne_bot hq_K_gen
  have hq_K_irred : Irreducible q_K := hq_K_prime.irreducible
  -- The discrete valuation ring `V := (Place.adicOfIrreducible hq_K_irred).integers` satisfies
  -- `V.toLocalSubring ≤ W.toLocalSubring`, hence `V = W` by maximality of valuation rings!
  let P_K : Place K KT := Place.adicOfIrreducible hq_K_irred
  let V : ValuationSubring KT := P_K.integers
  have hV_le_W : V.toLocalSubring ≤ W.toLocalSubring := by
    have hsub : V.toSubring ≤ W.toSubring := by
      intro z hz
      rw [← RatFunc.num_div_denom z]
      have hd_not_dvd : ¬ (q_K ∣ z.denom) := by
        intro hdvd
        have hcop := RatFunc.isCoprime_num_denom z
        have hn_not_dvd : ¬ (q_K ∣ z.num) := fun hdn ↦
          hq_K_irred.not_isUnit (hcop.isUnit_of_dvd' hdn hdvd)
        have hnum_ne : z.num ≠ 0 := fun h0 ↦ hn_not_dvd (by rw [h0]; exact dvd_zero _)
        have hnum_KT_ne : algebraMap K[X] KT z.num ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective K[X] KT)).mpr hnum_ne
        have hden_KT_ne : algebraMap K[X] KT z.denom ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective K[X] KT)).mpr (RatFunc.denom_ne_zero z)
        have hord_n : P_K.ord (algebraMap K[X] KT z.num) = 0 := by
          have hge : 0 ≤ P_K.ord (algebraMap K[X] KT z.num) :=
            P_K.mem_integers_iff_ord_nonneg.mp (by
              have h := Place.exists_algebraMap_notMem_integers_iff_eq_infty (P := P_K)
              by_contra hnot
              exact Place.adicOfIrreducible_ne_infty hq_K_irred (h.mp ⟨z.num, hnot⟩))
          have hle : P_K.ord (algebraMap K[X] KT z.num) ≤ 0 := by
            by_contra hpos
            push Not at hpos
            have hval : P_K.valuation (algebraMap K[X] KT z.num) < 1 :=
              (P_K.valuation_lt_one_iff_ord_pos hnum_KT_ne).mpr hpos
            rw [Place.valuation_adicOfIrreducible] at hval
            have hmem_p :=
              (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
                (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq_K_irred) z.num).mp hval
            rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal,
              Ideal.mem_span_singleton] at hmem_p
            exact hn_not_dvd hmem_p
          omega
        have hord_d : 0 < P_K.ord (algebraMap K[X] KT z.denom) := by
          have hval : P_K.valuation (algebraMap K[X] KT z.denom) < 1 := by
            rw [Place.valuation_adicOfIrreducible]
            refine (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
              (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq_K_irred) z.denom).mpr ?_
            rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal,
              Ideal.mem_span_singleton]
            exact hdvd
          exact (P_K.valuation_lt_one_iff_ord_pos hden_KT_ne).mp hval
        have hord_z : P_K.ord z < 0 := by
          rw [← RatFunc.num_div_denom z, P_K.ord_div hnum_KT_ne hden_KT_ne]
          omega
        have hge0 := P_K.mem_integers_iff_ord_nonneg.mp hz
        omega
      have hd_not_Q : z.denom ∉ Q := by
        rw [hq_K_gen, Ideal.mem_span_singleton]; exact hd_not_dvd
      have hd_unit : IsUnit (ιKX z.denom) := by
        by_contra hnu
        exact hd_not_Q ((IsLocalRing.mem_maximalIdeal (ιKX z.denom)).mpr hnu)
      rw [div_eq_mul_inv]
      refine W.toSubring.mul_mem (hKX_le_W z.num) ?_
      obtain ⟨v, hv⟩ := hd_unit
      have hinv : (v⁻¹ : Wˣ).1.1 = (algebraMap K[X] KT z.denom)⁻¹ := by
        have hv' : (v : KT) = algebraMap K[X] KT z.denom := congrArg Subtype.val hv
        have h1 : (v⁻¹ : Wˣ).1.1 * (v : KT) = 1 := by
          exact_mod_cast congrArg Subtype.val v.inv_mul
        rw [hv'] at h1
        exact eq_inv_of_mul_eq_one_left h1
      rw [← hinv]
      exact (v⁻¹ : Wˣ).1.2
    refine ⟨hsub, ⟨fun z hz ↦ ?_⟩⟩
    by_contra hnotu
    have hmax_V : z ∈ IsLocalRing.maximalIdeal V :=
      (IsLocalRing.mem_maximalIdeal z).mpr hnotu
    rcases eq_or_ne (z : KT) 0 with h0 | hz0
    · have hz_zero : z = 0 := Subtype.ext h0
      rw [hz_zero, map_zero] at hz
      exact not_isUnit_zero hz
    · have hord_pos : 0 < P_K.ord (z : KT) := (P_K.mem_maximalIdeal_iff_ord_pos hz0).mp hmax_V
      have hnum0 : (z : KT).num ≠ 0 := RatFunc.num_ne_zero hz0
      have hnum_KT_ne : algebraMap K[X] KT (z : KT).num ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective K[X] KT)).mpr hnum0
      have hden_KT_ne : algebraMap K[X] KT (z : KT).denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective K[X] KT)).mpr (RatFunc.denom_ne_zero _)
      have hq_dvd_num : q_K ∣ (z : KT).num := by
        have hord_d : 0 ≤ P_K.ord (algebraMap K[X] KT (z : KT).denom) :=
          P_K.mem_integers_iff_ord_nonneg.mp (by
            have h := Place.exists_algebraMap_notMem_integers_iff_eq_infty (P := P_K)
            by_contra hnot
            exact Place.adicOfIrreducible_ne_infty hq_K_irred (h.mp ⟨(z : KT).denom, hnot⟩))
        have hord_num : 0 < P_K.ord (algebraMap K[X] KT (z : KT).num) := by
          have hd := P_K.ord_div hnum_KT_ne hden_KT_ne
          rw [RatFunc.num_div_denom] at hd
          omega
        have hval : P_K.valuation (algebraMap K[X] KT (z : KT).num) < 1 :=
          (P_K.valuation_lt_one_iff_ord_pos hnum_KT_ne).mpr hord_num
        rw [Place.valuation_adicOfIrreducible] at hval
        have hmem_p :=
          (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
            (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq_K_irred) (z : KT).num).mp hval
        rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal,
          Ideal.mem_span_singleton] at hmem_p
        exact hmem_p
      have hnum_Q : (z : KT).num ∈ Q := by
        rw [hq_K_gen, Ideal.mem_span_singleton]; exact hq_dvd_num
      have hmul_W : (⟨(z : KT), hsub z.2⟩ : W) * ιKX (z : KT).denom = ιKX (z : KT).num := by
        ext
        change (z : KT) * algebraMap K[X] KT (z : KT).denom = algebraMap K[X] KT (z : KT).num
        calc (z : KT) * algebraMap K[X] KT (z : KT).denom
            = (algebraMap K[X] KT (z : KT).num / algebraMap K[X] KT (z : KT).denom) *
                algebraMap K[X] KT (z : KT).denom := by rw [RatFunc.num_div_denom]
          _ = algebraMap K[X] KT (z : KT).num := div_mul_cancel₀ _ hden_KT_ne
      have hnum_max_W : ιKX (z : KT).num ∈ IsLocalRing.maximalIdeal W := hnum_Q
      rw [← hmul_W] at hnum_max_W
      rcases (IsLocalRing.maximalIdeal.isMaximal W).isPrime.mem_or_mem hnum_max_W with h1 | h2
      · exact (IsLocalRing.mem_maximalIdeal (⟨(z : KT), hsub z.2⟩ : W)).mp h1 hz
      · have hd_dvd : q_K ∣ (z : KT).denom := by
          have : (z : KT).denom ∈ Q := h2
          rwa [hq_K_gen, Ideal.mem_span_singleton] at this
        exact hq_K_irred.not_isUnit
          ((RatFunc.isCoprime_num_denom (z : KT)).isUnit_of_dvd' hq_dvd_num hd_dvd)
  have hVW : V = W :=
    ValuationSubring.toLocalSubring_injective (V.isMax_toLocalSubring.eq_of_le hV_le_W)
  -- Now read off `e = 1` from `H_K = π ^ e * u₀` using `Squarefree H_K` and `V = W`!
  have hq_dvd_HK : q_K ∣ H_K := by
    rwa [hq_K_gen, Ideal.mem_span_singleton] at hHK_in_Q
  obtain ⟨H', hH'⟩ := hq_dvd_HK
  have hq_not_dvd_H' : ¬ (q_K ∣ H') := by
    intro hdvd
    obtain ⟨H'', hH''⟩ := hdvd
    exact hq_K_irred.not_isUnit (hHK_sqf q_K ⟨H'', by rw [hH', hH'']; ring⟩)
  have hH'_ne : H' ≠ 0 := fun h0 ↦ hHK_sqf.ne_zero (by rw [hH', h0, mul_zero])
  have hord_qK : P_K.ord (algebraMap K[X] KT q_K) = 1 :=
    P_K.isUniformizer_iff_ord_eq_one.mp (Place.isUniformizer_adicOfIrreducible hq_K_irred)
  have hord_H' : P_K.ord (algebraMap K[X] KT H') = 0 := by
    have hH'_not_Q : H' ∉ Q := by
      rw [hq_K_gen, Ideal.mem_span_singleton]; exact hq_not_dvd_H'
    have hH'_unit_W : IsUnit (ιKX H') := by
      by_contra hnu
      exact hH'_not_Q ((IsLocalRing.mem_maximalIdeal (ιKX H')).mpr hnu)
    have hH'_unit_V : IsUnit (⟨algebraMap K[X] KT H', hVW ▸ hKX_le_W H'⟩ : V) := by
      subst hVW
      exact hH'_unit_W
    exact (P_K.isUnit_iff_ord_eq_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] KT)).mpr hH'_ne)).mp hH'_unit_V
  have hord_HK : P_K.ord (algebraMap K[X] KT H_K) = 1 := by
    rw [hH', map_mul, P_K.ord_mul
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] KT)).mpr hq_K_irred.ne_zero)
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] KT)).mpr hH'_ne),
      hord_qK, hord_H', add_zero]
  have hord_π : 1 ≤ P_K.ord (π : KT) := by
    have hπ_max_V : (⟨(π : KT), hVW ▸ hπ_mem_W⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
      subst hVW
      exact hπ_max_W
    have hπKT_ne : (π : KT) ≠ 0 := (map_ne_zero_iff _ (algebraMap L KT).injective).mpr hπ_ne
    have hpos := (P_K.mem_maximalIdeal_iff_ord_pos hπKT_ne).mp hπ_max_V
    change 0 < P_K.ord (π : KT) at hpos
    omega
  have hord_u₀ : P_K.ord ((u₀ : w.integers) : KT) = 0 := by
    have hu₀_V : IsUnit (⟨((u₀ : w.integers) : KT), hVW ▸ hO_le_W u₀.1⟩ : V) := by
      subst hVW
      exact hu₀_unit_W
    have hu₀_ne : ((u₀ : w.integers) : KT) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap L KT).injective).mpr (by
        intro h0
        have : (u₀ : w.integers) = 0 := Subtype.ext h0
        exact u₀.isUnit.ne_zero this)
    exact (P_K.isUnit_iff_ord_eq_zero hu₀_ne).mp hu₀_V
  have hHK_eq' : algebraMap K[X] KT H_K = (π : KT) ^ e * ((u₀ : w.integers) : KT) := by
    rw [← hg_KT]
    have hu₀' : algebraMap L KT g_L =
        algebraMap L KT π ^ e * algebraMap L KT ((u₀ : w.integers) : L) := by
      simpa only [map_mul, map_pow] using congrArg (algebraMap L KT) hu₀
    exact hu₀'
  have hπKT_ne : (π : KT) ≠ 0 := (map_ne_zero_iff _ (algebraMap L KT).injective).mpr hπ_ne
  have hu₀_ne : ((u₀ : w.integers) : KT) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap L KT).injective).mpr
      (fun h0 ↦ u₀.isUnit.ne_zero (Subtype.ext h0))
  rw [hHK_eq', P_K.ord_mul (pow_ne_zero e hπKT_ne) hu₀_ne, P_K.ord_pow, hord_u₀,
    add_zero] at hord_HK
  have he_pos : 0 < e := Place.ramificationIdx_pos F₁ w
  have hle : (e : ℤ) * 1 ≤ (e : ℤ) * P_K.ord (π : KT) :=
    mul_le_mul_of_nonneg_left hord_π (Nat.cast_nonneg e)
  rw [hord_HK, mul_one] at hle
  change e = 1
  omega

/-- **Shear Subfield Closure Theorem:** for an algebraically closed field `k` of characteristic
zero and a finite extension `K / k(x, y)`, the shear subfield `k(T, y - T x)` is algebraically
closed in `K(T)`. -/
theorem mem_range_shearHom_of_isIntegral {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) K]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin 2) k)) K]
    {α : RatFunc K}
    (hα : ∃ Q : (RatFunc (RatFunc k))[X], Q ≠ 0 ∧ Q.eval₂ (shearHom k K) α = 0) :
    α ∈ Set.range (shearHom k K) := by
  let kT := RatFunc k
  let F₁ := RatFunc kT
  let KT := RatFunc K
  let _ : Algebra kT KT := (ratFuncMapHom k K).toAlgebra
  let _ : Algebra F₁ KT := (shearHom k K).toAlgebra
  have _ : IsScalarTower kT F₁ KT := IsScalarTower.of_algebraMap_eq' (by
    ext a
    exact (shearHom_C k K a).symm)
  have hα_int : IsIntegral F₁ α := by
    rw [← isAlgebraic_iff_isIntegral]
    obtain ⟨Q, hQ0, hQα⟩ := hα
    exact ⟨Q, hQ0, by rw [Polynomial.aeval_def]; exact hQα⟩
  -- Adjoin `α` to `F₁` inside `KT` to get a finite extension `L / F₁`.
  let L : IntermediateField F₁ KT := IntermediateField.adjoin F₁ ({α} : Set KT)
  have _ : FiniteDimensional F₁ L := IntermediateField.adjoin.finiteDimensional hα_int
  have _ : CharZero kT := charZero_of_injective_algebraMap (algebraMap k kT).injective
  have _ : IsScalarTower kT L KT :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply kT F₁ L, ← IsScalarTower.algebraMap_apply F₁ L KT,
        ← IsScalarTower.algebraMap_apply kT F₁ KT]
  -- Constant field `kT` is algebraically closed in `L` (by Part 1).
  have hkT_L : IsIntegrallyClosedIn kT L :=
    ⟨(algebraMap kT L).injective, fun {z} ↦ ⟨fun hz ↦ by
      have hzKT : IsIntegral kT (z : KT) := hz.map (IsScalarTower.toAlgHom kT L KT)
      obtain ⟨Q, hQ_monic, hQz⟩ := hzKT
      obtain ⟨a, ha⟩ := mem_range_ratFuncMapHom_of_isIntegral (k := k) (K := K)
        ⟨Q, hQ_monic.ne_zero, hQz⟩
      refine ⟨a, Subtype.ext ?_⟩
      change (algebraMap L KT) (algebraMap kT L a) = (z : KT)
      rw [← IsScalarTower.algebraMap_apply kT L KT]
      exact ha,
      fun ⟨a, ha⟩ ↦ ha ▸ isIntegral_algebraMap⟩⟩
  have hunram : ∀ w : Place kT L, w.restrict kT F₁ ≠ Place.infty kT →
      Place.ramificationIdx F₁ w = 1 :=
    fun w hw_fin ↦ ramificationIdx_eq_one_of_finite (k := k) (K := K) rfl rfl L w hw_fin
  -- By Hurwitz (Part 2), `[L : F₁] = 1`, hence `α ∈ F₁ = Set.range (shearHom k K)`.
  have hfin1 : Module.finrank F₁ L = 1 :=
    hurwitz_finrank_eq_one_of_unramified_finite hkT_L hunram
  have hbot : L = ⊥ :=
    IntermediateField.finrank_eq_one_iff.mp hfin1
  have hmem : α ∈ (⊥ : IntermediateField F₁ KT) := by
    rw [← hbot]
    exact IntermediateField.mem_adjoin_simple_self F₁ α
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hmem
  exact ⟨r, hr⟩

/-- Every coefficient of a product `∏_{α ∈ s} (X - C α)` whose roots are integral over `F` is
integral over `F`. -/
private lemma coeff_prod_X_sub_C_isIntegral {F Ω : Type*} [CommRing F] [CommRing Ω]
    [Algebra F Ω] (s : Multiset Ω) (hs : ∀ α ∈ s, IsIntegral F α) (n : ℕ) :
    IsIntegral F ((s.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod.coeff n) := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hα : IsIntegral F α := hs α (Multiset.mem_cons_self α s)
    have ih' : ∀ m, IsIntegral F ((s.map (fun β ↦ Polynomial.X - Polynomial.C β)).prod.coeff m) :=
      fun m ↦ ih (fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)) m
    set q := (s.map (fun β ↦ Polynomial.X - Polynomial.C β)).prod
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases n with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub]
      exact (hα.mul (ih' 0)).neg
    | succ m =>
      rw [Polynomial.coeff_X_mul]
      exact (ih' m).sub (hα.mul (ih' (m + 1)))

/-- Any monic irreducible polynomial over `F₁ = k(T, U)` stays irreducible over `KT = K(T)`
along `shearHom k K`. -/
theorem irreducible_map_shearHom {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) K]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin 2) k)) K]
    {m : (RatFunc (RatFunc k))[X]} (hm_mon : m.Monic) (hm_irred : Irreducible m) :
    Irreducible (m.map (shearHom k K)) := by
  let F₁ := RatFunc (RatFunc k)
  let KT := RatFunc K
  let _ : Algebra F₁ KT := (shearHom k K).toAlgebra
  have hmon_map : (m.map (shearHom k K)).Monic := hm_mon.map _
  have hm_deg : 1 ≤ m.natDegree := by
    by_contra hlt
    have h0 : m.natDegree = 0 := by omega
    have h1 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0
    exact hm_irred.not_isUnit (h1 ▸ isUnit_one)
  have hmem_of_dvd : ∀ f : KT[X], f.Monic → f ∣ m.map (shearHom k K) →
      ∀ i, f.coeff i ∈ Set.range (shearHom k K) := by
    intro f hf_mon hfdvd i
    let Ω := AlgebraicClosure KT
    let _ : Algebra F₁ Ω := ((algebraMap KT Ω).comp (shearHom k K)).toAlgebra
    have hfΩ_eq : f.map (algebraMap KT Ω) =
        ((f.map (algebraMap KT Ω)).roots.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod :=
      (IsAlgClosed.splits (f.map (algebraMap KT Ω))).eq_prod_roots_of_monic (hf_mon.map _)
    have hroots : ∀ α ∈ (f.map (algebraMap KT Ω)).roots, IsIntegral F₁ α := by
      intro α hα
      have hfα : (f.map (algebraMap KT Ω)).eval α = 0 :=
        (Polynomial.mem_roots (hf_mon.map (algebraMap KT Ω)).ne_zero).mp hα
      obtain ⟨g, hg⟩ := hfdvd
      have hmα : (m.map (algebraMap F₁ Ω)).eval α = 0 := by
        have hcomp : m.map (algebraMap F₁ Ω) = (m.map (shearHom k K)).map (algebraMap KT Ω) := by
          rw [Polynomial.map_map]; rfl
        rw [hcomp, hg, Polynomial.map_mul, Polynomial.eval_mul, hfα, zero_mul]
      rw [← isAlgebraic_iff_isIntegral]
      exact ⟨m, hm_mon.ne_zero, by simpa [Polynomial.aeval_def, Polynomial.eval_map] using hmα⟩
    have hci_Ω : IsIntegral F₁ (algebraMap KT Ω (f.coeff i)) := by
      have hc : algebraMap KT Ω (f.coeff i) = (f.map (algebraMap KT Ω)).coeff i :=
        (Polynomial.coeff_map _ _).symm
      rw [hc, hfΩ_eq]
      exact coeff_prod_X_sub_C_isIntegral _ hroots i
    rw [← isAlgebraic_iff_isIntegral] at hci_Ω
    obtain ⟨Q, hQ0, hQci⟩ := hci_Ω
    have hQci_KT : Q.eval₂ (shearHom k K) (f.coeff i) = 0 := by
      apply (algebraMap KT Ω).injective
      rw [map_zero]
      have hhom := Polynomial.hom_eval₂ Q (shearHom k K) (algebraMap KT Ω) (f.coeff i)
      rw [hhom]
      rw [Polynomial.aeval_def] at hQci
      exact hQci
    exact mem_range_shearHom_of_isIntegral ⟨Q, hQ0, hQci_KT⟩
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg0 : (m.map (shearHom k K)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hm_mon.natDegree_map] at hdeg0
    omega
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha_nu, hb_nu⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hmon_map.ne_zero (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hmon_map.ne_zero (by rw [hab, h0, mul_zero])
    have ha_deg : 1 ≤ a.natDegree := by
      by_contra h0
      have hz : a.natDegree = 0 := by omega
      have ha_c0 : a.coeff 0 ≠ 0 := fun h ↦
        ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hz, h, Polynomial.C_0])
      exact ha_nu (Polynomial.isUnit_iff.mpr
        ⟨a.coeff 0, isUnit_iff_ne_zero.mpr ha_c0, (Polynomial.eq_C_of_natDegree_eq_zero hz).symm⟩)
    have hb_deg : 1 ≤ b.natDegree := by
      by_contra h0
      have hz : b.natDegree = 0 := by omega
      have hb_c0 : b.coeff 0 ≠ 0 := fun h ↦
        hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hz, h, Polynomial.C_0])
      exact hb_nu (Polynomial.isUnit_iff.mpr
        ⟨b.coeff 0, isUnit_iff_ne_zero.mpr hb_c0, (Polynomial.eq_C_of_natDegree_eq_zero hz).symm⟩)
    let a' : KT[X] := Polynomial.C a.leadingCoeff⁻¹ * a
    let b' : KT[X] := Polynomial.C a.leadingCoeff * b
    have ha'_mon : a'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0)]
    have hab' : m.map (shearHom k K) = a' * b' := by
      dsimp only [a', b']
      calc m.map (shearHom k K)
          = a * b := hab
        _ = (Polynomial.C a.leadingCoeff⁻¹ * Polynomial.C a.leadingCoeff) * (a * b) := by
            rw [← Polynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0),
              Polynomial.C_1, one_mul]
        _ = (Polynomial.C a.leadingCoeff⁻¹ * a) * (Polynomial.C a.leadingCoeff * b) := by ring
    have hb'_mon : b'.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hab'
      rw [hmon_map.leadingCoeff, Polynomial.leadingCoeff_mul, ha'_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hlift : ∀ f : KT[X], f.Monic → f ∣ m.map (shearHom k K) →
        ∃ f₀ : F₁[X], f₀.map (shearHom k K) = f := by
      intro f hf_mon hfdvd
      let c : ℕ → F₁ := fun i ↦ Classical.choose (hmem_of_dvd f hf_mon hfdvd i)
      have hc : ∀ i, shearHom k K (c i) = f.coeff i :=
        fun i ↦ Classical.choose_spec (hmem_of_dvd f hf_mon hfdvd i)
      refine ⟨∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (c i), ?_⟩
      ext n
      rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      by_cases hn : n ≤ f.natDegree
      · rw [Finset.sum_eq_single n]
        · simp [hc n]
        · intro i _ hin; simp [hin]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
      · rw [Finset.sum_eq_zero, map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        intro i hi
        have hin : i ≠ n := by have := Finset.mem_range.mp hi; omega
        simp [hin]
    obtain ⟨a₀, ha₀⟩ := hlift a' ha'_mon ⟨b', hab'⟩
    obtain ⟨b₀, hb₀⟩ := hlift b' hb'_mon ⟨a', by rw [hab', mul_comm]⟩
    have hm_eq : m = a₀ * b₀ :=
      Polynomial.map_injective (shearHom k K) (shearHom k K).injective
        (by rw [Polynomial.map_mul, ha₀, hb₀, hab'])
    have ha₀_deg : a₀.natDegree = a.natDegree := by
      have h1 : a₀.natDegree = a'.natDegree := by
        rw [← ha₀, Polynomial.natDegree_map_eq_of_injective (shearHom k K).injective]
      rw [h1, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0))]
    have hb₀_deg : b₀.natDegree = b.natDegree := by
      have h1 : b₀.natDegree = b'.natDegree := by
        rw [← hb₀, Polynomial.natDegree_map_eq_of_injective (shearHom k K).injective]
      rw [h1, Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr ha0)]
    rcases hm_irred.isUnit_or_isUnit hm_eq with ha₀u | hb₀u
    · have := Polynomial.natDegree_eq_zero_of_isUnit ha₀u; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hb₀u; omega

end ShearSubfieldClosure

end

end AlgebraicGeometry.K3Projective
