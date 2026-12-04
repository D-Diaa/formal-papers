/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainChart
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LimitAspect
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ResidueValuation

/-!
# Special-Fiber Points and Canonical Specialization on Twisted Elliptic Chains

This module constructs the canonical specialization map
`TwistedChainSpec.spec : Place (LaurentSeries K) D.F → ChainSpecialPoint K E D.g` from places of
the twisted elliptic chain function field `D.F` to points of the special-fiber elliptic chain
`ChainSpecialPoint K E D.g`, and characterizes `placeSpecRes Q` on the finite chart `D.finChart`
and the infinite chart `D.infChart`.

## Main declarations

* `AlgebraicGeometry.placeEval` and `AlgebraicGeometry.placeEvalHom`: canonical `K`-valued
  evaluation of regular functions on an elliptic function field `E / K` at a place `P`.
* `AlgebraicGeometry.ellipticAffRing` and `AlgebraicGeometry.exists_special_point_of_ringHom`:
  classification of `K`-algebra homomorphisms `twistedFinChart →+* K` as evaluations at finite
  special-fiber points `(i, P)` (`P ≠ O`).
* `AlgebraicGeometry.TwistedChainSpec` and `AlgebraicGeometry.TwistedChainSpec.spec`: bundled data
  and canonical specialization map `Place (LaurentSeries K) D.F → ChainSpecialPoint K E D.g`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section SpecialFiberPoints

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : IsFunctionField K E) (O : Place K E)

/-- The canonical evaluation `E → K` of a regular function `f ∈ P.integers` at a place `P` of
`E / K` (over algebraically closed `K`, `P.ResidueField ≃ K`). -/
noncomputable def placeEval (P : Place K E) (f : E) : K := by
  classical
  exact if f ∈ P.integers then
    (placeLaurentHom hE P
      (P.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec P.exists_isUniformizer)) f).coeff 0
  else 0

/-- `placeEval` agrees with the `0`-th Laurent coefficient for ANY uniformizer `u` of `P`. -/
theorem placeEval_eq_coeff_zero (P : Place K E) {u : E} (hu : P.ord u = 1)
    {f : E} (hf : f ∈ P.integers) :
    placeEval hE P f = (placeLaurentHom hE P hu f).coeff 0 := by
  classical
  simp only [placeEval, hf, ↓reduceIte]
  set u0 := Classical.choose P.exists_isUniformizer
  have hu0 : P.ord u0 = 1 :=
    P.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec P.exists_isUniformizer)
  set c0 := (placeLaurentHom hE P hu0 f).coeff 0
  set c1 := (placeLaurentHom hE P hu f).coeff 0
  have halgC : ∀ c : K, algebraMap K (LaurentSeries K) c = HahnSeries.C c := fun c ↦ by
    ext t; rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.C_apply]
    cases t with
    | ofNat n =>
      change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)).coeff (n : ℤ) =
        (HahnSeries.single (0 : ℤ) c).coeff (n : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C, HahnSeries.coeff_single]
      by_cases hn : n = 0
      · subst hn; simp
      · simp
    | negSucc n =>
      rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n), HahnSeries.coeff_single_of_ne]
      exact Int.negSucc_ne_zero n
  by_contra hne
  have hdiff0 : 1 ≤ P.ord (f - algebraMap K E c0) := by
    by_cases h0 : f - algebraMap K E c0 = 0
    · exfalso
      have h1 : placeLaurentHom hE P hu f = HahnSeries.C c0 := by
        rw [sub_eq_zero.mp h0, AlgHom.commutes, halgC]
      have h2 := congrArg (fun s : LaurentSeries K ↦ s.coeff 0) h1
      exact hne (by simpa [c1, HahnSeries.C_apply, HahnSeries.coeff_single_same] using h2.symm)
    · rw [← order_placeLaurentHom hE P hu0 h0]
      have hsub : placeLaurentHom hE P hu0 (f - algebraMap K E c0) =
          placeLaurentHom hE P hu0 f - HahnSeries.C c0 := by
        rw [map_sub, AlgHom.commutes, halgC]
      rw [hsub]
      by_contra hlt; push Not at hlt
      have hneL : placeLaurentHom hE P hu0 f - HahnSeries.C c0 ≠ 0 := by
        rw [← hsub]
        exact fun hc ↦ h0 (injective_placeLaurentHom hE P hu0 (hc.trans (map_zero _).symm))
      have hc := HahnSeries.coeff_order_eq_zero.not.mpr hneL
      set t := (placeLaurentHom hE P hu0 f - HahnSeries.C c0).order
      rw [HahnSeries.coeff_sub] at hc
      by_cases ht0 : t = 0
      · rw [ht0, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self] at hc; exact hc rfl
      · have hord_f : f = 0 ∨ 0 ≤ (placeLaurentHom hE P hu0 f).order := by
          by_cases hf0 : f = 0
          · exact Or.inl hf0
          · right; rw [order_placeLaurentHom hE P hu0 hf0]
            exact P.mem_integers_iff_ord_nonneg.mp hf
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne ht0, sub_zero] at hc
        rcases hord_f with rfl | hnn
        · simp at hc
        · exact hc (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by omega) hnn))
  have h1 : (placeLaurentHom hE P hu (f - algebraMap K E c0)).coeff 0 = 0 := by
    by_cases h0 : f - algebraMap K E c0 = 0
    · rw [h0, map_zero, HahnSeries.coeff_zero]
    · exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE P hu h0 (by omega)
  have h2 : (placeLaurentHom hE P hu (f - algebraMap K E c0)).coeff 0 = c1 - c0 := by
    rw [map_sub, AlgHom.commutes, halgC, HahnSeries.coeff_sub, HahnSeries.C_apply,
      HahnSeries.coeff_single_same]
  exact hne (sub_eq_zero.mp (h2.symm.trans h1)).symm

/-- `placeEval hE P` is a ring homomorphism on `P.integers`. -/
noncomputable def placeEvalHom (P : Place K E) : P.integers →+* K :=
  have hu0 : P.ord (Classical.choose P.exists_isUniformizer) = 1 :=
    P.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec P.exists_isUniformizer)
  { toFun := fun f ↦ placeEval hE P f.1
    map_one' := by
      change placeEval hE P 1 = 1
      rw [placeEval_eq_coeff_zero hE P hu0 (one_mem _), map_one]
      change (HahnSeries.single (0 : ℤ) (1 : K)).coeff 0 = 1
      rw [HahnSeries.coeff_single_same]
    map_zero' := by
      change placeEval hE P 0 = 0
      rw [placeEval_eq_coeff_zero hE P hu0 (zero_mem _), map_zero, HahnSeries.coeff_zero]
    map_add' := fun a b ↦ by
      change placeEval hE P (a.1 + b.1) = placeEval hE P a.1 + placeEval hE P b.1
      rw [placeEval_eq_coeff_zero hE P hu0 (add_mem a.2 b.2),
        placeEval_eq_coeff_zero hE P hu0 a.2, placeEval_eq_coeff_zero hE P hu0 b.2,
        map_add, HahnSeries.coeff_add]
    map_mul' := fun a b ↦ by
      change placeEval hE P (a.1 * b.1) = placeEval hE P a.1 * placeEval hE P b.1
      rw [placeEval_eq_coeff_zero hE P hu0 (mul_mem a.2 b.2),
        placeEval_eq_coeff_zero hE P hu0 a.2, placeEval_eq_coeff_zero hE P hu0 b.2,
        map_mul, HahnSeries.coeff_mul]
      have hnn : ∀ x : P.integers, x.1 = 0 ∨ 0 ≤ (placeLaurentHom hE P hu0 x.1).order := fun x ↦ by
        by_cases hx0 : x.1 = 0
        · exact Or.inl hx0
        · right; rw [order_placeLaurentHom hE P hu0 hx0]
          exact P.mem_integers_iff_ord_nonneg.mp x.2
      have hzero : ∀ ij : ℤ × ℤ, ij.1 + ij.2 = 0 → ij ≠ (0, 0) →
          (placeLaurentHom hE P hu0 a.1).coeff ij.1 *
            (placeLaurentHom hE P hu0 b.1).coeff ij.2 = 0 := fun ⟨i, j⟩ hij hne ↦ by
        have hi0 : i ≠ 0 := fun h ↦ hne (Prod.ext h (by omega))
        rcases lt_or_gt_of_ne hi0 with hlt | hgt
        · rcases hnn a with ha0 | han
          · simp [ha0]
          · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt han), zero_mul]
        · rcases hnn b with hb0 | hbn
          · simp [hb0]
          · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by omega) hbn), mul_zero]
      rw [Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
      · intro ij hij hne
        exact hzero ij (Finset.mem_antidiagonal.mp hij).2.2 hne
      · intro hnot
        have h1 := (Finset.mem_antidiagonal (a := (0 : ℤ))).not.mp hnot
        by_cases ha0 : (placeLaurentHom hE P hu0 a.1).coeff 0 = 0
        · rw [ha0, zero_mul]
        · by_cases hb0 : (placeLaurentHom hE P hu0 b.1).coeff 0 = 0
          · rw [hb0, mul_zero]
          · exfalso; exact h1 ⟨ha0, hb0, zero_add 0⟩ }

@[simp]
theorem placeEvalHom_apply (P : Place K E) (f : P.integers) :
    placeEvalHom hE P f = placeEval hE P f.1 :=
  rfl

/-- The affine ring `O_E(E \ {O})` of functions on `E` regular away from `O`. -/
noncomputable def ellipticAffRing : Subring E where
  carrier := { f : E | ∀ P : Place K E, P ≠ O → f ∈ P.integers }
  mul_mem' ha hb P hP := mul_mem (ha P hP) (hb P hP)
  one_mem' P _ := one_mem P.integers
  add_mem' ha hb P hP := add_mem (ha P hP) (hb P hP)
  zero_mem' P _ := zero_mem P.integers
  neg_mem' ha P hP := neg_mem (ha P hP)

omit [IsAlgClosed K] in
/-- Every element of `L_E(N · O)` lies in `ellipticAffRing`. -/
theorem mem_ellipticAffRing_of_mem_riemannRochSpace {N : ℕ} {f : E}
    (hf : f ∈ riemannRochSpace ((N : ℤ) • WeilDivisor.ofPoint O)) :
    f ∈ ellipticAffRing O := by
  intro P hPO
  by_cases hf0 : f = 0
  · exact hf0 ▸ zero_mem P.integers
  · rw [P.mem_integers_iff_ord_nonneg]
    have h := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
    have hc : (((N : ℤ) • WeilDivisor.ofPoint O).coeff P) = 0 := by
      change (N : ℤ) * (WeilDivisor.ofPoint O).coeff P = 0
      rw [WeilDivisor.coeff_ofPoint_of_ne hPO, mul_zero]
    rw [hc, neg_zero] at h; exact h

omit [IsAlgClosed K] in
include hE in
/-- Every element of `ellipticAffRing O` is integral over `K[fE]` whenever `fE ∈ ellipticAffRing O`
has a pole at `O`. -/
theorem isIntegral_ellipticAffRing_over_poly {fE : E}
    (hfE_pole : O.ord fE < 0) (a : ellipticAffRing O) :
    ∃ P : Polynomial (Polynomial K), P.Monic ∧
      Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K E) fE) a.1 P = 0 := by
  let R : Subring E := (Polynomial.eval₂RingHom (algebraMap K E) fE).range
  have hfE_ne : fE ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at hfE_pole; omega
  have ha_int : _root_.IsIntegral (↥R) a.1 := by
    let IC : Subring E := (_root_.integralClosure (↥R) E).toSubring
    have hIC_eq : IC = ⨅ V : { V : ValuationSubring E // IC ≤ V.toSubring }, V.1.toSubring :=
      Subring.eq_iInf_of_isIntegrallyClosedIn (R := IC)
    have hmem : a.1 ∈ IC := by
      rw [hIC_eq, Subring.mem_iInf]; rintro ⟨V, hIC_V⟩
      have hRV : R ≤ V.toSubring :=
        le_trans (fun r hr ↦ isIntegral_algebraMap (x := (⟨r, hr⟩ : R))) hIC_V
      by_cases hVtop : V = ⊤
      · change a.1 ∈ V.toSubring; rw [hVtop]; trivial
      · have hK : ∀ c : K, algebraMap K E c ∈ V := fun c ↦ hRV ⟨Polynomial.C c, by simp⟩
        let P := Place.ofValuationSubring hE hK hVtop
        have hPeq : P.integers = V := Place.integers_ofValuationSubring hE hK hVtop
        have hPO : P ≠ O := by
          intro hEq
          have hfEV : fE ∈ V := hRV ⟨Polynomial.X, by simp⟩
          have hfEO : fE ∈ O.integers := by rw [← hEq, hPeq]; exact hfEV
          have hnn := O.mem_integers_iff_ord_nonneg.mp hfEO
          omega
        change a.1 ∈ V.toSubring
        rw [← hPeq]
        exact a.2 P hPO
    exact hmem
  obtain ⟨Q, hQmon, hQeval⟩ := ha_int
  have hlift : ∀ n : ℕ, ∃ p : Polynomial K,
      Polynomial.eval₂ (algebraMap K E) fE p = (Q.coeff n).1 := fun n ↦ (Q.coeff n).2
  choose qf hqf using hlift
  let P : Polynomial (Polynomial K) :=
    Polynomial.X ^ Q.natDegree +
      ∑ n ∈ Finset.range Q.natDegree, Polynomial.C (qf n) * Polynomial.X ^ n
  have hQdeg_pos : 0 < Q.natDegree := by
    by_contra h0
    have hd0 : Q.natDegree = 0 := by omega
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQmon hd0
    rw [hQ1, Polynomial.eval₂_one] at hQeval; exact one_ne_zero hQeval
  have hPmon : P.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hQdeg_pos, fun n hn ↦ ?_⟩
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (Finset.mem_range.mp hn)
  refine ⟨P, hPmon, ?_⟩
  have hP_eval : Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K E) fE) a.1 P =
      Polynomial.eval₂ (algebraMap (↥R) E) a.1 Q := by
    let evF := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K E) fE) a.1
    change evF P = _
    simp only [P, map_add, map_pow, map_sum, map_mul, evF, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      change Polynomial.eval₂ (algebraMap K E) fE (qf n) * a.1 ^ n = (Q.coeff n).1 * a.1 ^ n
      rw [hqf n]
    · change a.1 ^ Q.natDegree = (Q.coeff Q.natDegree).1 * a.1 ^ Q.natDegree
      rw [hQmon.coeff_natDegree]; simp
  rw [hP_eval]; exact hQeval

variable {p q : Place K E} {up uq : E} (hup : p.ord up = 1) (huq : q.ord uq = 1)

/-- **Special-fiber point classification**: for any ring homomorphism `φ : twistedFinChart →+* K`
sending `PowerSeries K` scalars to their constant coefficients, there exist a component `i : Fin g`
and a place `P : Place K E` with `P ≠ O` such that for every `s ∈ twistedChainRing`,
`φ (twistedChainRingToField s) = placeEval hE P (constantCoeff (s i))`. -/
theorem exists_special_point_of_ringHom {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace ((ellipticPoleDegree K : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE)
    (φ : twistedFinChart hE O hup huq he u₀ g →+* K)
    (hφPS : ∀ c : PowerSeries K,
      φ ⟨algebraMap (LaurentSeries K) _ (HahnSeries.ofPowerSeries ℤ K c),
        ⟨algebraMap (PowerSeries K) _ c, twistedChainRingToField_algebraMap hE O hup huq he u₀ c⟩⟩ =
        PowerSeries.constantCoeff c) :
    ∃ (i : Fin g) (P : Place K E), P ≠ O ∧
      ∀ s : twistedChainRing hE O hup huq he u₀ g,
        φ ⟨twistedChainRingToField hE O hup huq he u₀ s, ⟨s, rfl⟩⟩ =
          placeEval hE P (PowerSeries.constantCoeff (s.1 i)) := by
  classical
  let φF := twistedChainRingToField hE O hup huq he u₀ (g := g)
  let S := Fin g → ellipticAffRing O
  have hpre : ∀ z : twistedFinChart hE O hup huq he u₀ g,
      ∃ s : twistedChainRing hE O hup huq he u₀ g, φF s = z.1 := fun z ↦ z.2
  let pre : twistedFinChart hE O hup huq he u₀ g → twistedChainRing hE O hup huq he u₀ g :=
    fun z ↦ Classical.choose (hpre z)
  have hpre_eq : ∀ z, φF (pre z) = z.1 := fun z ↦ Classical.choose_spec (hpre z)
  have hpre_mk : ∀ s, pre ⟨φF s, ⟨s, rfl⟩⟩ = s := fun s ↦
    injective_twistedChainRingToField hE O hup huq he u₀ (hpre_eq ⟨φF s, ⟨s, rfl⟩⟩)
  let ev0 : twistedFinChart hE O hup huq he u₀ g →+* S :=
    { toFun := fun z i ↦
        ⟨PowerSeries.constantCoeff ((pre z).1 i), by
          obtain ⟨m, hm⟩ := (pre z).2
          exact mem_ellipticAffRing_of_mem_riemannRochSpace O
            ((constantCoeff_mem_chainSpecialSpace_of_twisted hE O hup huq he u₀ hm).1 i)⟩
      map_one' := by
        funext i; apply Subtype.ext; dsimp only
        have h1 : pre 1 = 1 :=
          injective_twistedChainRingToField hE O hup huq he u₀
            ((hpre_eq 1).trans (map_one φF).symm)
        rw [h1]; change PowerSeries.constantCoeff (1 : PowerSeries E) = 1; simp
      map_zero' := by
        funext i; apply Subtype.ext; dsimp only
        have h0 : pre 0 = 0 :=
          injective_twistedChainRingToField hE O hup huq he u₀
            ((hpre_eq 0).trans (map_zero φF).symm)
        rw [h0]; change PowerSeries.constantCoeff (0 : PowerSeries E) = 0; simp
      map_add' := fun a b ↦ by
        funext i; apply Subtype.ext; dsimp only
        have hab : pre (a + b) = pre a + pre b :=
          injective_twistedChainRingToField hE O hup huq he u₀ (by
            rw [hpre_eq (a + b), RingHom.map_add φF (pre a) (pre b), hpre_eq a, hpre_eq b]; rfl)
        rw [hab]
        change PowerSeries.constantCoeff ((pre a).1 i + (pre b).1 i) =
          PowerSeries.constantCoeff ((pre a).1 i) + PowerSeries.constantCoeff ((pre b).1 i)
        rw [map_add]
      map_mul' := fun a b ↦ by
        funext i; apply Subtype.ext; dsimp only
        have hab : pre (a * b) = pre a * pre b :=
          injective_twistedChainRingToField hE O hup huq he u₀ (by
            rw [hpre_eq (a * b), RingHom.map_mul φF (pre a) (pre b), hpre_eq a, hpre_eq b]; rfl)
        rw [hab]
        change PowerSeries.constantCoeff ((pre a).1 i * (pre b).1 i) =
          PowerSeries.constantCoeff ((pre a).1 i) * PowerSeries.constantCoeff ((pre b).1 i)
        rw [map_mul] }
  have hev0_apply : ∀ (s : twistedChainRing hE O hup huq he u₀ g) (i : Fin g),
      (ev0 ⟨φF s, ⟨s, rfl⟩⟩ i).1 = PowerSeries.constantCoeff (s.1 i) := fun s i ↦ by
    change PowerSeries.constantCoeff ((pre ⟨φF s, ⟨s, rfl⟩⟩).1 i) = _
    rw [hpre_mk]
  let R0 : Subring S := ev0.range
  have hφ_ker : RingHom.ker ev0 ≤ RingHom.ker φ := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    let s := pre z
    have hs_eq : φF s = z.1 := hpre_eq z
    have hs0 : ∀ i : Fin g, PowerSeries.constantCoeff (s.1 i) = 0 := fun i ↦ by
      have h1 := congrArg (fun w : S ↦ (w i).1) hz
      have h2 : z = ⟨φF s, ⟨s, rfl⟩⟩ := Subtype.ext hs_eq.symm
      rw [h2, hev0_apply] at h1; exact h1
    obtain ⟨m, hm⟩ := s.2
    obtain ⟨s', hs'_mem, hs_shift⟩ :=
      exists_shift_of_constantCoeff_eq_zero_twisted hE O hup huq he u₀ hm hs0
    have hmul : z =
        ⟨algebraMap (LaurentSeries K) _ (HahnSeries.ofPowerSeries ℤ K PowerSeries.X),
          ⟨algebraMap (PowerSeries K) _ PowerSeries.X,
            twistedChainRingToField_algebraMap hE O hup huq he u₀ PowerSeries.X⟩⟩ *
        ⟨φF ⟨s', ⟨m, hs'_mem⟩⟩, ⟨_, rfl⟩⟩ := by
      apply Subtype.ext
      change z.1 =
        algebraMap (LaurentSeries K) _ (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) *
          φF ⟨s', ⟨m, hs'_mem⟩⟩
      rw [← hs_eq, ← twistedChainRingToField_algebraMap hE O hup huq he u₀ PowerSeries.X]
      change φF s = φF (algebraMap (PowerSeries K) _ PowerSeries.X) * φF ⟨s', ⟨m, hs'_mem⟩⟩
      rw [← map_mul φF]; congr 1; apply Subtype.ext
      rw [hs_shift, Algebra.smul_def]; rfl
    rw [hmul, map_mul, hφPS PowerSeries.X, PowerSeries.constantCoeff_X, zero_mul]
  let liftR0 : R0 → twistedFinChart hE O hup huq he u₀ g := fun r ↦ Classical.choose r.2
  have hliftR0 : ∀ r : R0, ev0 (liftR0 r) = r.1 := fun r ↦ Classical.choose_spec r.2
  let φ0 : R0 →+* K :=
    { toFun := fun r ↦ φ (liftR0 r)
      map_one' := by
        have h1 : liftR0 1 - 1 ∈ RingHom.ker ev0 := by
          rw [RingHom.mem_ker, map_sub, hliftR0 1, map_one]; exact sub_self 1
        have h2 := hφ_ker h1; rw [RingHom.mem_ker, map_sub, map_one] at h2
        exact sub_eq_zero.mp h2
      map_zero' := by
        have h0 : liftR0 0 ∈ RingHom.ker ev0 := by
          rw [RingHom.mem_ker, hliftR0 0]; rfl
        exact hφ_ker h0
      map_add' := fun a b ↦ by
        have h : liftR0 (a + b) - (liftR0 a + liftR0 b) ∈ RingHom.ker ev0 := by
          rw [RingHom.mem_ker, map_sub, map_add, hliftR0 (a + b), hliftR0 a, hliftR0 b]
          exact sub_self (a.1 + b.1)
        have h2 := hφ_ker h; rw [RingHom.mem_ker, map_sub, map_add] at h2
        exact sub_eq_zero.mp h2
      map_mul' := fun a b ↦ by
        have h : liftR0 (a * b) - liftR0 a * liftR0 b ∈ RingHom.ker ev0 := by
          rw [RingHom.mem_ker, map_sub, map_mul, hliftR0 (a * b), hliftR0 a, hliftR0 b]
          exact sub_self (a.1 * b.1)
        have h2 := hφ_ker h; rw [RingHom.mem_ker, map_sub, map_mul] at h2
        exact sub_eq_zero.mp h2 }
  have hφ0_apply : ∀ z : twistedFinChart hE O hup huq he u₀ g,
      φ0 ⟨ev0 z, ⟨z, rfl⟩⟩ = φ z := fun z ↦ by
    have h : liftR0 ⟨ev0 z, ⟨z, rfl⟩⟩ - z ∈ RingHom.ker ev0 := by
      rw [RingHom.mem_ker, map_sub, hliftR0, sub_self]
    have h2 := hφ_ker h; rw [RingHom.mem_ker, map_sub] at h2
    exact sub_eq_zero.mp h2
  have hfE_aff : fE ∈ ellipticAffRing O := mem_ellipticAffRing_of_mem_riemannRochSpace O hfE_mem
  have hfE_pole : O.ord fE < 0 := by rw [hfE_ord]; have := four_le_ellipticPoleDegree K; omega
  have hS_int : Algebra.IsIntegral R0 S := ⟨fun w ↦ by
    have hcomp : ∀ i : Fin g, ∃ P : Polynomial (Polynomial K), P.Monic ∧
        Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K E) fE) (w i).1 P = 0 := fun i ↦
      isIntegral_ellipticAffRing_over_poly hE O hfE_pole (w i)
    choose P hPmon hPeval using hcomp
    let Ptot : Polynomial (Polynomial K) := ∏ i : Fin g, P i
    have hPtot_mon : Ptot.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hPmon i
    let fS : R0 := ⟨ev0 ⟨φF ⟨xChain, ⟨1, hx_mem⟩⟩, ⟨_, rfl⟩⟩, ⟨_, rfl⟩⟩
    have hfS_val : ∀ i : Fin g, (fS.1 i).1 = fE := fun i ↦ by
      change (ev0 ⟨φF ⟨xChain, ⟨1, hx_mem⟩⟩, ⟨_, rfl⟩⟩ i).1 = fE
      rw [hev0_apply, hx_const i]
    let cFin : K → twistedFinChart hE O hup huq he u₀ g := fun c ↦
      ⟨φF (algebraMap (PowerSeries K) _ (PowerSeries.C c)), ⟨_, rfl⟩⟩
    have hcFin_val : ∀ (c : K) (i : Fin g), (ev0 (cFin c) i).1 = algebraMap K E c := fun c i ↦ by
      rw [hev0_apply]
      change PowerSeries.constantCoeff (PowerSeries.map (algebraMap K E) (PowerSeries.C c)) = _
      rw [PowerSeries.map_C, PowerSeries.constantCoeff_C]
    let cR0 : K →+* R0 :=
      { toFun := fun c ↦ ⟨ev0 (cFin c), ⟨cFin c, rfl⟩⟩
        map_one' := Subtype.ext (funext fun i ↦ Subtype.ext (by
          change (ev0 (cFin 1) i).1 = 1; rw [hcFin_val, map_one]))
        map_mul' := fun a b ↦ Subtype.ext (funext fun i ↦ Subtype.ext (by
          change (ev0 (cFin (a * b)) i).1 = (ev0 (cFin a) i).1 * (ev0 (cFin b) i).1
          rw [hcFin_val, hcFin_val, hcFin_val, map_mul]))
        map_zero' := Subtype.ext (funext fun i ↦ Subtype.ext (by
          change (ev0 (cFin 0) i).1 = 0; rw [hcFin_val, map_zero]))
        map_add' := fun a b ↦ Subtype.ext (funext fun i ↦ Subtype.ext (by
          change (ev0 (cFin (a + b)) i).1 = (ev0 (cFin a) i).1 + (ev0 (cFin b) i).1
          rw [hcFin_val, hcFin_val, hcFin_val, map_add])) }
    let liftPoly : Polynomial K →+* R0 := Polynomial.eval₂RingHom cR0 fS
    refine ⟨Ptot.map liftPoly, hPtot_mon.map liftPoly, ?_⟩
    rw [Polynomial.eval₂_map]
    funext i; apply Subtype.ext
    let ev1 : S →+* E := (ellipticAffRing O).subtype.comp (Pi.evalRingHom _ i)
    have hcomp1 : ev1.comp (R0.subtype.comp liftPoly) =
        Polynomial.eval₂RingHom (algebraMap K E) fE := by
      apply Polynomial.ringHom_ext'
      · ext c
        simp only [ev1, liftPoly, RingHom.coe_comp, Subring.coe_subtype, Function.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact hcFin_val c i
      · simp only [ev1, liftPoly, RingHom.coe_comp, Subring.coe_subtype, Function.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        exact hfS_val i
    change ev1 (Polynomial.eval₂ (R0.subtype.comp liftPoly) w Ptot) = 0
    rw [Polynomial.hom_eval₂, hcomp1]
    change Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K E) fE) (w i).1
      (∏ j : Fin g, P j) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hPeval i)⟩
  have hker_prime : (RingHom.ker φ0).IsPrime := RingHom.ker_isPrime φ0
  have hbot_le : (⊥ : Ideal S).under R0 ≤ RingHom.ker φ0 := by
    intro r hr
    have hr0 : r = 0 := Subtype.ext hr
    rw [hr0]; exact (RingHom.ker φ0).zero_mem
  obtain ⟨𝔓, -, h𝔓_prime, h𝔓_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := R0) (S := S) (RingHom.ker φ0) ⊥ hbot_le
  have hprod0 :
      ∏ j : Fin g, (fun k : Fin g ↦ if k = j then (0 : ellipticAffRing O) else 1) = 0 := by
    funext j; simp only [Finset.prod_apply, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hprod_mem : (∏ j : Fin g,
      (fun k : Fin g ↦ if k = j then (0 : ellipticAffRing O) else 1)) ∈ 𝔓 :=
    hprod0 ▸ 𝔓.zero_mem
  obtain ⟨i, -, hi_mem⟩ := h𝔓_prime.prod_mem_iff.mp hprod_mem
  let e_i : S := fun k ↦ if k = i then 1 else 0
  have h1_sub : 1 - e_i ∈ 𝔓 := by
    have heq : 1 - e_i = (fun k : Fin g ↦ if k = i then (0 : ellipticAffRing O) else 1) := by
      funext k; change (1 : ellipticAffRing O) - (if k = i then 1 else 0) = _
      split_ifs <;> simp
    rwa [heq]
  let I : Ideal (ellipticAffRing O) :=
    { carrier := { a : ellipticAffRing O | (fun k : Fin g ↦ if k = i then a else 0) ∈ 𝔓 }
      add_mem' := fun {a b} ha hb ↦ by
        have h : (fun k : Fin g ↦ if k = i then a + b else (0 : ellipticAffRing O)) =
            (fun k ↦ if k = i then a else 0) + (fun k ↦ if k = i then b else 0) := by
          funext k; change _ = (if k = i then a else (0 : ellipticAffRing O)) +
            (if k = i then b else 0)
          split_ifs <;> simp
        change (fun k : Fin g ↦ if k = i then a + b else 0) ∈ 𝔓
        rw [h]; exact 𝔓.add_mem ha hb
      zero_mem' := by
        have h : (fun k : Fin g ↦ if k = i then (0 : ellipticAffRing O) else 0) = 0 := by
          funext k; split_ifs <;> rfl
        change (fun k : Fin g ↦ if k = i then (0 : ellipticAffRing O) else 0) ∈ 𝔓
        rw [h]; exact 𝔓.zero_mem
      smul_mem' := fun c a ha ↦ by
        have h : (fun k : Fin g ↦ if k = i then c * a else (0 : ellipticAffRing O)) =
            (fun _ ↦ c) * (fun k ↦ if k = i then a else 0) := by
          funext k; change _ = c * (if k = i then a else (0 : ellipticAffRing O))
          split_ifs <;> simp
        change (fun k : Fin g ↦ if k = i then c * a else 0) ∈ 𝔓
        rw [h]; exact 𝔓.mul_mem_left _ ha }
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have he1 : e_i ∈ 𝔓 := by
      have hmem1 : (1 : ellipticAffRing O) ∈ I := htop.symm ▸ Submodule.mem_top
      exact hmem1
    have hone : (1 : S) ∈ 𝔓 := by simpa using 𝔓.add_mem h1_sub he1
    exact h𝔓_prime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 hone isUnit_one)
  obtain ⟨B, hAB, hI_nonunits⟩ := Ideal.image_subset_nonunits_valuationSubring I hI_ne_top
  have hK_B : ∀ c : K, algebraMap K E c ∈ B := fun c ↦
    hAB (fun P _ ↦ P.algebraMap_mem_integers c)
  have hev_const : ∀ (c : K) (k : Fin g),
      (ev0 ⟨algebraMap (LaurentSeries K) _ (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)),
        ⟨algebraMap (PowerSeries K) _ (PowerSeries.C c),
          twistedChainRingToField_algebraMap hE O hup huq he u₀ (PowerSeries.C c)⟩⟩ k).1 =
        algebraMap K E c := fun c k ↦ by
    have hEq : (⟨algebraMap (LaurentSeries K) _ (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)),
        ⟨algebraMap (PowerSeries K) _ (PowerSeries.C c),
          twistedChainRingToField_algebraMap hE O hup huq he u₀ (PowerSeries.C c)⟩⟩ :
        twistedFinChart hE O hup huq he u₀ g) =
        ⟨φF (algebraMap (PowerSeries K) _ (PowerSeries.C c)), ⟨_, rfl⟩⟩ :=
      Subtype.ext (twistedChainRingToField_algebraMap hE O hup huq he u₀ (PowerSeries.C c)).symm
    rw [hEq, hev0_apply]
    change PowerSeries.constantCoeff (PowerSeries.map (algebraMap K E) (PowerSeries.C c)) = _
    rw [PowerSeries.map_C, PowerSeries.constantCoeff_C]
  have hφ_x_mem : ⟨fE - algebraMap K E
      (φ ⟨φF ⟨xChain, ⟨1, hx_mem⟩⟩, ⟨_, rfl⟩⟩),
      sub_mem hfE_aff (fun P _ ↦ P.algebraMap_mem_integers _)⟩ ∈ I := by
    set cx := φ ⟨φF ⟨xChain, ⟨1, hx_mem⟩⟩, ⟨_, rfl⟩⟩
    let z : twistedFinChart hE O hup huq he u₀ g :=
      ⟨φF ⟨xChain, ⟨1, hx_mem⟩⟩, ⟨_, rfl⟩⟩ -
      ⟨algebraMap (LaurentSeries K) _ (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C cx)),
        ⟨algebraMap (PowerSeries K) _ (PowerSeries.C cx),
          twistedChainRingToField_algebraMap hE O hup huq he u₀ (PowerSeries.C cx)⟩⟩
    have hz_𝔓 : ev0 z ∈ 𝔓 := by
      have hz_ker : ⟨ev0 z, ⟨z, rfl⟩⟩ ∈ RingHom.ker φ0 := by
        rw [RingHom.mem_ker, hφ0_apply, map_sub, hφPS, PowerSeries.constantCoeff_C, sub_self]
      have h1 : ⟨ev0 z, ⟨z, rfl⟩⟩ ∈ Ideal.under (↥R0) 𝔓 := h𝔓_under.symm ▸ hz_ker
      exact h1
    have hev_z : ∀ k : Fin g, (ev0 z k).1 = fE - algebraMap K E cx := fun k ↦ by
      rw [show ev0 z = ev0 _ - ev0 _ from map_sub ev0 _ _]
      change (ev0 _ k).1 - (ev0 _ k).1 = _
      rw [hev0_apply, hx_const k, hev_const]
    have hmul : (fun k : Fin g ↦ if k = i then
        (⟨fE - algebraMap K E cx, sub_mem hfE_aff (fun P _ ↦ P.algebraMap_mem_integers _)⟩ :
          ellipticAffRing O) else 0) = e_i * ev0 z := by
      funext k; apply Subtype.ext; dsimp only [e_i, Pi.mul_apply]
      split_ifs with hk
      · rw [hk]
        change fE - algebraMap K E cx = ((if i = i then (1 : ellipticAffRing O) else 0) * ev0 z i).1
        simp [hev_z]
      · change (0 : E) = ((if k = i then (1 : ellipticAffRing O) else 0) * ev0 z k).1
        simp [hk]
    change (fun k : Fin g ↦ if k = i then _ else 0) ∈ 𝔓
    rw [hmul]; exact 𝔓.mul_mem_left _ hz_𝔓
  have hB_ne_top : B ≠ ⊤ := by
    intro htop
    set cx := φ ⟨φF ⟨xChain, ⟨1, hx_mem⟩⟩, ⟨_, rfl⟩⟩
    have hne : fE - algebraMap K E cx ≠ 0 := by
      intro h0
      have heq : fE = algebraMap K E cx := sub_eq_zero.mp h0
      have hord : 0 ≤ O.ord fE := by
        rw [heq]; exact O.mem_integers_iff_ord_nonneg.mp (O.algebraMap_mem_integers cx)
      omega
    have hnu := hI_nonunits ⟨_, hφ_x_mem, rfl⟩
    have hinv : (fE - algebraMap K E cx)⁻¹ ∈ B := by rw [htop]; trivial
    have hlt1 : B.valuation (fE - algebraMap K E cx) < 1 := hnu
    have hle1 : B.valuation (fE - algebraMap K E cx)⁻¹ ≤ 1 := B.valuation_le_one ⟨_, hinv⟩
    have hmul1 : B.valuation (fE - algebraMap K E cx) *
        B.valuation (fE - algebraMap K E cx)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hne, map_one]
    have hlt_prod : B.valuation (fE - algebraMap K E cx) *
        B.valuation (fE - algebraMap K E cx)⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_mul' le_rfl hle1) (by simpa using hlt1)
    exact lt_irrefl 1 (hmul1 ▸ hlt_prod)
  let P := Place.ofValuationSubring hE hK_B hB_ne_top
  have hPeq : P.integers = B := Place.integers_ofValuationSubring hE hK_B hB_ne_top
  have hPO : P ≠ O := by
    intro hEq; subst hEq
    have hfEP : fE ∈ P.integers := hPeq.symm ▸ hAB hfE_aff
    have hnn := P.mem_integers_iff_ord_nonneg.mp hfEP
    have := four_le_ellipticPoleDegree K
    omega
  refine ⟨i, P, hPO, fun s ↦ ?_⟩
  set cs := φ ⟨φF s, ⟨s, rfl⟩⟩
  let z : twistedFinChart hE O hup huq he u₀ g :=
    ⟨φF s, ⟨s, rfl⟩⟩ -
    ⟨algebraMap (LaurentSeries K) _ (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C cs)),
      ⟨algebraMap (PowerSeries K) _ (PowerSeries.C cs),
        twistedChainRingToField_algebraMap hE O hup huq he u₀ (PowerSeries.C cs)⟩⟩
  have hz_𝔓 : ev0 z ∈ 𝔓 := by
    have hz_ker : ⟨ev0 z, ⟨z, rfl⟩⟩ ∈ RingHom.ker φ0 := by
      rw [RingHom.mem_ker, hφ0_apply, map_sub, hφPS, PowerSeries.constantCoeff_C, sub_self]
    have h1 : ⟨ev0 z, ⟨z, rfl⟩⟩ ∈ Ideal.under (↥R0) 𝔓 := h𝔓_under.symm ▸ hz_ker
    exact h1
  have hmemI : ev0 z i ∈ I := by
    have hmul : (fun k : Fin g ↦ if k = i then ev0 z i else 0) = e_i * ev0 z := by
      funext k; change _ = (if k = i then (1 : ellipticAffRing O) else 0) * ev0 z k
      split_ifs with hk <;> simp [hk]
    change (fun k : Fin g ↦ if k = i then ev0 z i else 0) ∈ 𝔓
    rw [hmul]; exact 𝔓.mul_mem_left _ hz_𝔓
  have hnu := hI_nonunits ⟨ev0 z i, hmemI, rfl⟩
  have hev_zi : (ev0 z i).1 = PowerSeries.constantCoeff (s.1 i) - algebraMap K E cs := by
    rw [show ev0 z = ev0 _ - ev0 _ from map_sub ev0 _ _]
    change (ev0 _ i).1 - (ev0 _ i).1 = _
    rw [hev0_apply, hev_const]
  have hs_reg : PowerSeries.constantCoeff (s.1 i) ∈ P.integers := by
    obtain ⟨m, hm⟩ := s.2
    exact mem_ellipticAffRing_of_mem_riemannRochSpace O
      ((constantCoeff_mem_chainSpecialSpace_of_twisted hE O hup huq he u₀ hm).1 i) P hPO
  have hsub_reg : PowerSeries.constantCoeff (s.1 i) - algebraMap K E cs ∈ P.integers :=
    sub_mem hs_reg (P.algebraMap_mem_integers cs)
  have huP : P.ord (Classical.choose P.exists_isUniformizer) = 1 :=
    P.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec P.exists_isUniformizer)
  have hval_sub : placeEvalHom hE P ⟨PowerSeries.constantCoeff (s.1 i) - algebraMap K E cs,
      hsub_reg⟩ = 0 := by
    change placeEval hE P _ = 0
    rw [placeEval_eq_coeff_zero hE P huP hsub_reg]
    by_cases h0 : PowerSeries.constantCoeff (s.1 i) - algebraMap K E cs = 0
    · rw [h0, map_zero, HahnSeries.coeff_zero]
    · have hord_pos : 1 ≤ P.ord (PowerSeries.constantCoeff (s.1 i) - algebraMap K E cs) := by
        by_contra hlt; push Not at hlt
        have hord0 : P.ord (PowerSeries.constantCoeff (s.1 i) - algebraMap K E cs) = 0 :=
          le_antisymm (by omega) (P.mem_integers_iff_ord_nonneg.mp hsub_reg)
        have hunit := (P.isUnit_iff_ord_eq_zero (x := ⟨_, hsub_reg⟩) h0).mpr hord0
        obtain ⟨u, hu⟩ := hunit
        have h1 := congrArg (fun x : P.integers ↦ x.1) (Units.mul_inv u)
        change u.1.1 * (u⁻¹ : P.integersˣ).1.1 = 1 at h1
        rw [hu] at h1
        have hinv_eq : (PowerSeries.constantCoeff (s.1 i) - algebraMap K E cs)⁻¹ =
            (u⁻¹ : P.integersˣ).1.1 := by
          rw [← mul_one ((PowerSeries.constantCoeff (s.1 i) - algebraMap K E cs)⁻¹),
            ← h1, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
        have hinv_B : ((ev0 z i).1)⁻¹ ∈ B := by
          rw [hev_zi, hinv_eq, ← hPeq]; exact (u⁻¹ : P.integersˣ).1.2
        have hne_z : (ev0 z i).1 ≠ 0 := hev_zi.symm ▸ h0
        have hlt1 : B.valuation (ev0 z i).1 < 1 := hnu
        have hle1 : B.valuation ((ev0 z i).1)⁻¹ ≤ 1 := B.valuation_le_one ⟨_, hinv_B⟩
        have hmul1 : B.valuation (ev0 z i).1 * B.valuation ((ev0 z i).1)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hne_z, map_one]
        have hlt_prod : B.valuation (ev0 z i).1 * B.valuation ((ev0 z i).1)⁻¹ < 1 :=
          lt_of_le_of_lt (mul_le_mul' le_rfl hle1) (by simpa using hlt1)
        exact lt_irrefl 1 (hmul1 ▸ hlt_prod)
      exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE P huP h0 (by omega)
  have h1 : placeEvalHom hE P ⟨PowerSeries.constantCoeff (s.1 i), hs_reg⟩ -
      placeEvalHom hE P ⟨algebraMap K E cs, P.algebraMap_mem_integers cs⟩ = 0 := by
    rw [← map_sub]; exact hval_sub
  have h2 : placeEvalHom hE P ⟨algebraMap K E cs, P.algebraMap_mem_integers cs⟩ = cs := by
    change placeEval hE P (algebraMap K E cs) = cs
    rw [placeEval_eq_coeff_zero hE P huP (P.algebraMap_mem_integers cs), AlgHom.commutes,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]
    change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C cs)).coeff ((0 : ℕ) : ℤ) = cs
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_C]
  exact (sub_eq_zero.mp (h2 ▸ h1)).symm

end SpecialFiberPoints

section SpecializationMap

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : IsFunctionField K E) (O : Place K E) {p q : Place K E} {up uq : E}
variable (hup : p.ord up = 1) (huq : q.ord uq = 1)

/-- Component-separating lift `e_j ∈ twistedChainSectionSpace 1` with constant term `fE` on
component `j` and `0` on all other components `i ≠ j`. -/
theorem exists_component_separator (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ}
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace ((ellipticPoleDegree K : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE) (j : Fin g) :
    ∃ ej ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1,
      ∀ i : Fin g, PowerSeries.constantCoeff (ej i) = if i = j then fE else 0 := by
  classical
  have hfE_ne : fE ≠ 0 := by
    intro h0; rw [h0, Place.ord_zero] at hfE_ord
    have := four_le_ellipticPoleDegree K; omega
  have hfp0 : (placeLaurentHom hE p hup fE).coeff 0 = 0 :=
    coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup hfE_ne (by omega)
  have hfq0 : (placeLaurentHom hE q huq fE).coeff 0 = 0 :=
    coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq hfE_ne (by omega)
  have hs0 : (fun i : Fin g ↦ if i = j then fE else 0) ∈ chainSpecialSpace hE O hup huq g 1 := by
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; simpa using hfE_mem
      · simp only [hij, ↓reduceIte]; exact Submodule.zero_mem _
    · dsimp only
      split_ifs <;> simp [hfp0, hfq0]
  exact exists_twistedChainSection_lift hE O hup huq hgE hOp hOq hpq he u₀ le_rfl hs0

end SpecializationMap

/-- Bundle of the canonical setup data for a twisted elliptic chain function field `F / K⸨T⸩`. -/
structure TwistedChainSpec (K E : Type u) [Field K] [IsAlgClosed K] [Field E] [Algebra K E] where
  hE : IsFunctionField K E
  hgE : genus K E = 1
  /-- Base pole place `O` on the elliptic function field `E`. -/
  O : Place K E
  /-- Left gluing place `p` on `E`. -/
  p : Place K E
  /-- Right gluing place `q` on `E`. -/
  q : Place K E
  /-- Uniformizer at `p`. -/
  up : E
  /-- Uniformizer at `q`. -/
  uq : E
  hup : p.ord up = 1
  huq : q.ord uq = 1
  hOp : O ≠ p
  hOq : O ≠ q
  hpq : p ≠ q
  /-- Node thickness `e ≥ 1` of the `A_{e-1}` chain singularities. -/
  e : ℕ
  he : 1 ≤ e
  /-- Power-series unit twist `u₀ ∈ K⟦T⟧ˣ` at the nodes. -/
  u₀ : (PowerSeries K)ˣ
  /-- Number of elliptic components (genus `g ≥ 1`). -/
  g : ℕ
  hg : NeZero g
  /-- Elliptic base function `fE ∈ L_E(d₀ O)` with `O.ord fE = -d₀`. -/
  fE : E
  hfE_mem : fE ∈ riemannRochSpace ((ellipticPoleDegree K : ℤ) • WeilDivisor.ofPoint O)
  hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ)
  hfE_p : 1 ≤ p.ord fE
  hfE_q : 1 ≤ q.ord fE
  /-- Untwisted (`e = 1`) chain section lifting `fE` on every component. -/
  xChain₁ : Fin g → PowerSeries E
  hx_mem₁ : xChain₁ ∈ chainSectionSpace hE O hup huq le_rfl g 1
  hx_const₁ : ∀ i : Fin g, PowerSeries.constantCoeff (xChain₁ i) = fE

namespace TwistedChainSpec

attribute [instance] TwistedChainSpec.hg

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (D : TwistedChainSpec K E)

/-- The twisted base section `xChain`. -/
noncomputable def xChain : Fin D.g → PowerSeries E :=
  fun i ↦ substUnitPow D.he D.u₀ (D.xChain₁ i)

theorem xChain_mem :
    D.xChain ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g 1 :=
  pullback_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.hx_mem₁

theorem xChain_const (i : Fin D.g) : PowerSeries.constantCoeff (D.xChain i) = D.fE := by
  simp [xChain, constantCoeff_substUnitPow, D.hx_const₁ i]

/-- The twisted chain function field `F`. -/
abbrev F : Type u := twistedChainField D.hE D.O D.hup D.huq D.he D.u₀ D.g

/-- Function-field structure on `D.F`. -/
theorem isFunctionField : IsFunctionField (LaurentSeries K) D.F :=
  (isFunctionField_twistedChainField D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
    D.hfE_mem D.hfE_ord D.hfE_p D.hfE_q D.hx_mem₁ D.hx_const₁).2.2

/-- The ring map `twistedChainRing →+* D.F`. -/
noncomputable abbrev toF :
    twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g →+* D.F :=
  twistedChainRingToField D.hE D.O D.hup D.huq D.he D.u₀

/-- The element `xF ∈ D.F` corresponding to `D.xChain`. -/
noncomputable def xF : D.F :=
  D.toF ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩

theorem xF_ne_zero : D.xF ≠ 0 := by
  have hg : 0 < D.g := Nat.pos_of_ne_zero (NeZero.ne D.g)
  intro h0
  have h1 := congrArg (twistedChainEval D.hE D.O D.hup D.huq D.he D.u₀ ⟨0, hg⟩) h0
  rw [xF, twistedChainEval_twistedChainRingToField, map_zero] at h1
  have h2 := congrArg PowerSeries.constantCoeff
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h1.trans (map_zero _).symm))
  rw [D.xChain_const ⟨0, hg⟩, map_zero] at h2
  have hord := D.hfE_ord; rw [h2, Place.ord_zero] at hord
  have := four_le_ellipticPoleDegree K; omega

/-- The finite chart `R_fin ⊆ D.F`. -/
noncomputable abbrev finChart : Subring D.F :=
  twistedFinChart D.hE D.O D.hup D.huq D.he D.u₀ D.g

/-- The infinite chart `R_inf ⊆ D.F`. -/
noncomputable abbrev infChart : Subring D.F :=
  twistedInfChart D.hE D.O D.hup D.huq D.he D.u₀ D.xChain_mem

theorem isNoetherianRing_finChart : IsNoetherianRing D.finChart :=
  (charts_noetherian_and_valuation_cover D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
    D.hfE_mem D.hfE_ord D.hfE_p D.hfE_q D.xChain_mem D.xChain_const).1

theorem isNoetherianRing_infChart : IsNoetherianRing D.infChart :=
  (charts_noetherian_and_valuation_cover D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
    D.hfE_mem D.hfE_ord D.hfE_p D.hfE_q D.xChain_mem D.xChain_const).2.1

theorem finChart_le_placeSpecSubring {Q : Place (LaurentSeries K) D.F}
    (hx : D.xF ∈ placeSpecSubring D.isFunctionField Q) :
    D.finChart ≤ (placeSpecSubring D.isFunctionField Q).toSubring :=
  (charts_noetherian_and_valuation_cover D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
    D.hfE_mem D.hfE_ord D.hfE_p D.hfE_q D.xChain_mem D.xChain_const).2.2.1
    (placeSpecSubring D.isFunctionField Q)
    (algebraMap_powerSeries_mem_placeSpecSubring D.isFunctionField Q) hx

theorem infChart_le_placeSpecSubring {Q : Place (LaurentSeries K) D.F}
    (hx : D.xF⁻¹ ∈ placeSpecSubring D.isFunctionField Q) :
    D.infChart ≤ (placeSpecSubring D.isFunctionField Q).toSubring :=
  (charts_noetherian_and_valuation_cover D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
    D.hfE_mem D.hfE_ord D.hfE_p D.hfE_q D.xChain_mem D.xChain_const).2.2.2
    (placeSpecSubring D.isFunctionField Q)
    (algebraMap_powerSeries_mem_placeSpecSubring D.isFunctionField Q) hx

/-- Chosen component separator `sepSec j ∈ twistedChainSectionSpace 1` for each `j : Fin D.g`. -/
noncomputable def sepSec (j : Fin D.g) : Fin D.g → PowerSeries E :=
  Classical.choose (exists_component_separator D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq
    D.he D.u₀ D.hfE_mem D.hfE_ord D.hfE_p D.hfE_q j)

theorem sepSec_mem (j : Fin D.g) :
    D.sepSec j ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g 1 :=
  (Classical.choose_spec (exists_component_separator D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq
    D.he D.u₀ D.hfE_mem D.hfE_ord D.hfE_p D.hfE_q j)).1

theorem sepSec_const (j i : Fin D.g) :
    PowerSeries.constantCoeff (D.sepSec j i) = if i = j then D.fE else 0 :=
  (Classical.choose_spec (exists_component_separator D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq
    D.he D.u₀ D.hfE_mem D.hfE_ord D.hfE_p D.hfE_q j)).2 i

/-- The infinite-chart idempotent ratio `sepRatio j = sepSec j / xF ∈ D.infChart`. -/
noncomputable def sepRatio (j : Fin D.g) : D.F :=
  D.toF ⟨D.sepSec j, ⟨1, D.sepSec_mem j⟩⟩ * D.xF⁻¹

theorem sepRatio_mem_infChart (j : Fin D.g) : D.sepRatio j ∈ D.infChart :=
  ⟨1, D.sepSec j, D.sepSec_mem j, by
    change D.sepRatio j * D.xF ^ 1 = D.toF ⟨D.sepSec j, ⟨1, D.sepSec_mem j⟩⟩
    rw [sepRatio, pow_one, mul_assoc, inv_mul_cancel₀ D.xF_ne_zero, mul_one]⟩

/-- When `xF⁻¹ ∈ placeSpecSubring Q`, there is a unique component `i : Fin D.g` with
`placeSpecRes Q (sepRatio i) = 1` (and `0` for `j ≠ i`). -/
theorem existsUnique_inf_component {Q : Place (LaurentSeries K) D.F}
    (hx : D.xF⁻¹ ∈ placeSpecSubring D.isFunctionField Q) :
    ∃! i : Fin D.g,
      placeSpecRes D.isFunctionField Q
        ⟨D.sepRatio i, D.infChart_le_placeSpecSubring hx (D.sepRatio_mem_infChart i)⟩ = 1 := by
  classical
  let hinf := D.infChart_le_placeSpecSubring hx
  have hsum_res : ∑ j : Fin D.g, placeSpecRes D.isFunctionField Q
      ⟨D.sepRatio j, hinf (D.sepRatio_mem_infChart j)⟩ = 1 := by
    let s0 : Fin D.g → PowerSeries E := (∑ j : Fin D.g, D.sepSec j) - D.xChain
    have hs0_mem : s0 ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g 1 :=
      Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ ↦ D.sepSec_mem j) D.xChain_mem
    have hs0_c : ∀ i : Fin D.g, PowerSeries.constantCoeff (s0 i) = 0 := fun i ↦ by
      simp only [s0, Pi.sub_apply, Finset.sum_apply, map_sub, map_sum, D.sepSec_const,
        D.xChain_const]
      rw [Finset.sum_ite_eq Finset.univ i (fun _ ↦ D.fE)]
      simp
    obtain ⟨s', hs'_mem, hs'_eq⟩ :=
      exists_shift_of_constantCoeff_eq_zero_twisted D.hE D.O D.hup D.huq D.he D.u₀ hs0_mem hs0_c
    have hr'_inf : D.toF ⟨s', ⟨1, hs'_mem⟩⟩ * D.xF⁻¹ ∈ D.infChart :=
      ⟨1, s', hs'_mem, by
        change (D.toF ⟨s', ⟨1, hs'_mem⟩⟩ * D.xF⁻¹) * D.xF ^ 1 = D.toF ⟨s', ⟨1, hs'_mem⟩⟩
        rw [pow_one, mul_assoc, inv_mul_cancel₀ D.xF_ne_zero, mul_one]⟩
    have hring : (⟨s0, ⟨1, hs0_mem⟩⟩ : twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) =
        algebraMap (PowerSeries K) _ PowerSeries.X * ⟨s', ⟨1, hs'_mem⟩⟩ := by
      apply Subtype.ext; change s0 = _; rw [hs'_eq, Algebra.smul_def]; rfl
    have hF_s0 : D.toF ⟨s0, ⟨1, hs0_mem⟩⟩ =
        (∑ j : Fin D.g, D.toF ⟨D.sepSec j, ⟨1, D.sepSec_mem j⟩⟩) - D.xF := by
      rw [← map_sum D.toF, xF, ← map_sub D.toF]; congr 1; apply Subtype.ext
      let valHom := (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g).val
      change s0 = valHom (∑ j : Fin D.g, _) - D.xChain
      rw [map_sum]; rfl
    have h1 := congrArg D.toF hring
    rw [hF_s0, map_mul D.toF, twistedChainRingToField_algebraMap] at h1
    have hsum_eq : (∑ j : Fin D.g, D.sepRatio j) - 1 =
        algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) *
          (D.toF ⟨s', ⟨1, hs'_mem⟩⟩ * D.xF⁻¹) := by
      calc (∑ j : Fin D.g, D.sepRatio j) - 1
          = ((∑ j : Fin D.g, D.toF ⟨D.sepSec j, ⟨1, D.sepSec_mem j⟩⟩) - D.xF) * D.xF⁻¹ := by
            simp only [sepRatio, sub_mul, Finset.sum_mul, mul_inv_cancel₀ D.xF_ne_zero]
        _ = _ := by rw [h1, mul_assoc]
    have hsub : (∑ j : Fin D.g, (⟨D.sepRatio j, hinf (D.sepRatio_mem_infChart j)⟩ :
          placeSpecSubring D.isFunctionField Q)) - 1 =
        ⟨algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K PowerSeries.X),
          algebraMap_powerSeries_mem_placeSpecSubring D.isFunctionField Q PowerSeries.X⟩ *
        ⟨_, hinf hr'_inf⟩ := by
      apply Subtype.ext
      let subHom := (placeSpecSubring D.isFunctionField Q).toSubring.subtype
      change subHom (∑ j : Fin D.g, _) - 1 = _
      rw [map_sum]; exact hsum_eq
    have hres := congrArg (placeSpecRes D.isFunctionField Q) hsub
    rw [map_sub, map_sum, map_one, map_mul, placeSpecRes_powerSeries, PowerSeries.constantCoeff_X,
      zero_mul] at hres
    exact sub_eq_zero.mp hres
  have horth : ∀ j k : Fin D.g, j ≠ k →
      placeSpecRes D.isFunctionField Q ⟨D.sepRatio j, hinf (D.sepRatio_mem_infChart j)⟩ *
        placeSpecRes D.isFunctionField Q ⟨D.sepRatio k, hinf (D.sepRatio_mem_infChart k)⟩ = 0 := by
    intro j k hjk
    have hprod_mem : D.sepSec j * D.sepSec k ∈
        twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g 2 :=
      mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀
        (D.sepSec_mem j) (D.sepSec_mem k)
    have hprod_c : ∀ i : Fin D.g, PowerSeries.constantCoeff ((D.sepSec j * D.sepSec k) i) = 0 := by
      intro i
      simp only [Pi.mul_apply, map_mul, D.sepSec_const]
      split_ifs with h1 h2
      · exfalso; exact hjk (h1.symm.trans h2)
      · simp
      · simp
      · simp
    obtain ⟨w, hw_mem, hw_eq⟩ :=
      exists_shift_of_constantCoeff_eq_zero_twisted D.hE D.O D.hup D.huq D.he D.u₀
        hprod_mem hprod_c
    have hw_inf : D.toF ⟨w, ⟨2, hw_mem⟩⟩ * (D.xF ^ 2)⁻¹ ∈ D.infChart :=
      ⟨2, w, hw_mem, by
        change (D.toF ⟨w, ⟨2, hw_mem⟩⟩ * (D.xF ^ 2)⁻¹) * D.xF ^ 2 = D.toF ⟨w, ⟨2, hw_mem⟩⟩
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 D.xF_ne_zero), mul_one]⟩
    have hmul : (⟨D.sepRatio j, hinf (D.sepRatio_mem_infChart j)⟩ :
          placeSpecSubring D.isFunctionField Q) *
        ⟨D.sepRatio k, hinf (D.sepRatio_mem_infChart k)⟩ =
        ⟨algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K PowerSeries.X),
          algebraMap_powerSeries_mem_placeSpecSubring D.isFunctionField Q PowerSeries.X⟩ *
        ⟨_, hinf hw_inf⟩ := by
      apply Subtype.ext
      change D.sepRatio j * D.sepRatio k =
        algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) *
          (D.toF ⟨w, ⟨2, hw_mem⟩⟩ * (D.xF ^ 2)⁻¹)
      have hring : (⟨D.sepSec j * D.sepSec k, ⟨2, hprod_mem⟩⟩ :
          twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) =
          algebraMap (PowerSeries K) _ PowerSeries.X * ⟨w, ⟨2, hw_mem⟩⟩ := by
        apply Subtype.ext; change D.sepSec j * D.sepSec k = _; rw [hw_eq, Algebra.smul_def]; rfl
      have h1 := congrArg D.toF hring
      rw [map_mul D.toF, twistedChainRingToField_algebraMap] at h1
      calc D.sepRatio j * D.sepRatio k
          = (D.toF ⟨D.sepSec j, ⟨1, D.sepSec_mem j⟩⟩ *
              D.toF ⟨D.sepSec k, ⟨1, D.sepSec_mem k⟩⟩) * (D.xF ^ 2)⁻¹ := by
            simp only [sepRatio, pow_two, mul_inv]; ring
        _ = D.toF ⟨D.sepSec j * D.sepSec k, ⟨2, hprod_mem⟩⟩ * (D.xF ^ 2)⁻¹ := by
            rw [← map_mul D.toF]; rfl
        _ = _ := by rw [h1, mul_assoc]
    have hres := congrArg (placeSpecRes D.isFunctionField Q) hmul
    rw [map_mul, map_mul, placeSpecRes_powerSeries, PowerSeries.constantCoeff_X, zero_mul] at hres
    exact hres
  have hne0 : ∃ i : Fin D.g,
      placeSpecRes D.isFunctionField Q ⟨D.sepRatio i, hinf (D.sepRatio_mem_infChart i)⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    rw [Finset.sum_eq_zero (fun j _ ↦ hall j)] at hsum_res
    exact zero_ne_one hsum_res
  obtain ⟨i, hi_ne⟩ := hne0
  have hother0 : ∀ j : Fin D.g, j ≠ i →
      placeSpecRes D.isFunctionField Q ⟨D.sepRatio j, hinf (D.sepRatio_mem_infChart j)⟩ = 0 :=
    fun j hji ↦ (mul_eq_zero.mp (horth j i hji)).resolve_right hi_ne
  have hi_one : placeSpecRes D.isFunctionField Q
      ⟨D.sepRatio i, hinf (D.sepRatio_mem_infChart i)⟩ = 1 := by
    rw [← hsum_res, Finset.sum_eq_single i (fun j _ hji ↦ hother0 j hji)
      (fun h ↦ absurd (Finset.mem_univ i) h)]
  refine ⟨i, hi_one, fun j hj ↦ ?_⟩
  by_contra hji
  exact one_ne_zero (hj.symm.trans (hother0 j hji))

/-- Convert a finite point `(i, P)` (`P ≠ O`) into a canonical `ChainSpecialPoint K E D.g`,
identifying `(i, q)` with `.node i hi` (`i + 1 < g`) and `(i, p)` with `.node (i - 1) _`
(`0 < i`). -/
noncomputable def toChainSpecialPoint (i : Fin D.g) (P : Place K E) :
    ChainSpecialPoint K E D.g := by
  classical
  exact if hq : P = D.q ∧ i.1 + 1 < D.g then .node i.1 hq.2
  else if hp : P = D.p ∧ 0 < i.1 then .node (i.1 - 1) (by omega)
  else .smooth i P

/-- Canonical specialization map `Place (LaurentSeries K) D.F → ChainSpecialPoint K E D.g`. -/
noncomputable def spec (Q : Place (LaurentSeries K) D.F) : ChainSpecialPoint K E D.g := by
  classical
  exact if hx : D.xF ∈ placeSpecSubring D.isFunctionField Q then
    let φ : D.finChart →+* K :=
      (placeSpecRes D.isFunctionField Q).comp
        (Subring.inclusion (D.finChart_le_placeSpecSubring hx))
    have hφPS : ∀ c : PowerSeries K,
        φ ⟨algebraMap (LaurentSeries K) _ (HahnSeries.ofPowerSeries ℤ K c),
          ⟨algebraMap (PowerSeries K) _ c,
            twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ c⟩⟩ =
          PowerSeries.constantCoeff c := fun c ↦
      placeSpecRes_powerSeries D.isFunctionField Q c
    let hex := exists_special_point_of_ringHom D.hE D.O D.hup D.huq D.he D.u₀
      D.hfE_mem D.hfE_ord D.xChain_mem D.xChain_const φ hφPS
    D.toChainSpecialPoint (Classical.choose hex) (Classical.choose (Classical.choose_spec hex))
  else
    have hxinv : D.xF⁻¹ ∈ placeSpecSubring D.isFunctionField Q :=
      ((placeSpecSubring D.isFunctionField Q).mem_or_inv_mem D.xF).resolve_left hx
    .smooth (Classical.choose (D.existsUnique_inf_component hxinv).exists) D.O

theorem spec_ne_p (Q : Place (LaurentSeries K) D.F) (i : Fin D.g) (P : Place K E)
    (hQ : D.spec Q = .smooth i P) : i.1 = 0 ∨ P ≠ D.p := by
  classical
  unfold spec at hQ
  split_ifs at hQ with hx
  · dsimp only [toChainSpecialPoint] at hQ
    split_ifs at hQ with hq hp
    · have ⟨hi, hP⟩ := ChainSpecialPoint.smooth.inj hQ
      rw [← hi, ← hP]
      by_cases hPp : P = D.p
      · left; by_contra h0; exact hp ⟨hP.trans hPp, by rw [hi]; omega⟩
      · exact Or.inr (fun h ↦ hPp (hP.symm.trans h))
  · have ⟨_, hP⟩ := ChainSpecialPoint.smooth.inj hQ
    rw [← hP]; exact Or.inr D.hOp

theorem spec_ne_q (Q : Place (LaurentSeries K) D.F) (i : Fin D.g) (P : Place K E)
    (hQ : D.spec Q = .smooth i P) : i.1 + 1 = D.g ∨ P ≠ D.q := by
  classical
  unfold spec at hQ
  split_ifs at hQ with hx
  · dsimp only [toChainSpecialPoint] at hQ
    split_ifs at hQ with hq hp
    · have ⟨hi, hP⟩ := ChainSpecialPoint.smooth.inj hQ
      rw [← hi, ← hP]
      by_cases hPq : P = D.q
      · left; by_contra hlt; exact hq ⟨hP.trans hPq, by rw [hi]; omega⟩
      · exact Or.inr (fun h ↦ hPq (hP.symm.trans h))
  · have ⟨_, hP⟩ := ChainSpecialPoint.smooth.inj hQ
    rw [← hP]; exact Or.inr D.hOq

/-- Private helper: `placeSpecRes Q` restricted to `D.finChart` acts on `PowerSeries K` by
`PowerSeries.constantCoeff`. -/
private lemma placeSpecRes_finChart_powerSeries {Q : Place (LaurentSeries K) D.F}
    (hx : D.xF ∈ placeSpecSubring D.isFunctionField Q) (c : PowerSeries K) :
    ((placeSpecRes D.isFunctionField Q).comp
        (Subring.inclusion (D.finChart_le_placeSpecSubring hx)))
      ⟨algebraMap (LaurentSeries K) _ (HahnSeries.ofPowerSeries ℤ K c),
        ⟨algebraMap (PowerSeries K) _ c,
          twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ c⟩⟩ =
      PowerSeries.constantCoeff c :=
  placeSpecRes_powerSeries D.isFunctionField Q c

/-- Characterization of `placeSpecRes Q` on `D.finChart` when `D.spec Q = .smooth i P`
(`P ≠ O`). -/
theorem placeSpecRes_fin_of_spec_smooth {Q : Place (LaurentSeries K) D.F}
    {i : Fin D.g} {P : Place K E} (hPO : P ≠ D.O) (hQ : D.spec Q = .smooth i P) :
    ∃ hx : D.xF ∈ placeSpecSubring D.isFunctionField Q,
      ∀ s : twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g,
        placeSpecRes D.isFunctionField Q
          ⟨D.toF s, D.finChart_le_placeSpecSubring hx ⟨s, rfl⟩⟩ =
          placeEval D.hE P (PowerSeries.constantCoeff (s.1 i)) := by
  classical
  have hx : D.xF ∈ placeSpecSubring D.isFunctionField Q := by
    by_contra hnot
    unfold spec at hQ; rw [dite_eq_right_of_eq_false (eq_false hnot)] at hQ
    have ⟨_, hP⟩ := ChainSpecialPoint.smooth.inj hQ
    exact hPO hP.symm
  refine ⟨hx, fun s ↦ ?_⟩
  unfold spec at hQ
  rw [dite_eq_left_of_eq_true (eq_true hx)] at hQ
  set φ : D.finChart →+* K :=
    (placeSpecRes D.isFunctionField Q).comp
      (Subring.inclusion (D.finChart_le_placeSpecSubring hx))
  set hex := exists_special_point_of_ringHom D.hE D.O D.hup D.huq D.he D.u₀
    D.hfE_mem D.hfE_ord D.xChain_mem D.xChain_const φ (D.placeSpecRes_finChart_powerSeries hx)
  set i0 := Classical.choose hex
  set P0 := Classical.choose (Classical.choose_spec hex)
  have hspec0 := Classical.choose_spec (Classical.choose_spec hex)
  change D.toChainSpecialPoint i0 P0 = .smooth i P at hQ
  dsimp only [toChainSpecialPoint] at hQ
  split_ifs at hQ with hq hp
  · have ⟨hi, hP⟩ := ChainSpecialPoint.smooth.inj hQ
    rw [← hi, ← hP]; exact hspec0.2 s

/-- Characterization of `placeSpecRes Q` on `D.finChart` when `D.spec Q = .node i hi`. -/
theorem placeSpecRes_fin_of_spec_node {Q : Place (LaurentSeries K) D.F}
    {i : ℕ} {hi : i + 1 < D.g} (hQ : D.spec Q = .node i hi) :
    ∃ hx : D.xF ∈ placeSpecSubring D.isFunctionField Q,
      ∀ s : twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g,
        placeSpecRes D.isFunctionField Q
          ⟨D.toF s, D.finChart_le_placeSpecSubring hx ⟨s, rfl⟩⟩ =
          placeEval D.hE D.q (PowerSeries.constantCoeff (s.1 ⟨i, by omega⟩)) := by
  classical
  have hx : D.xF ∈ placeSpecSubring D.isFunctionField Q := by
    by_contra hnot
    unfold spec at hQ; rw [dite_eq_right_of_eq_false (eq_false hnot)] at hQ; cases hQ
  refine ⟨hx, fun s ↦ ?_⟩
  unfold spec at hQ
  rw [dite_eq_left_of_eq_true (eq_true hx)] at hQ
  set φ : D.finChart →+* K :=
    (placeSpecRes D.isFunctionField Q).comp
      (Subring.inclusion (D.finChart_le_placeSpecSubring hx))
  set hex := exists_special_point_of_ringHom D.hE D.O D.hup D.huq D.he D.u₀
    D.hfE_mem D.hfE_ord D.xChain_mem D.xChain_const φ (D.placeSpecRes_finChart_powerSeries hx)
  set i0 := Classical.choose hex
  set P0 := Classical.choose (Classical.choose_spec hex)
  have hspec0 := Classical.choose_spec (Classical.choose_spec hex)
  change D.toChainSpecialPoint i0 P0 = .node i hi at hQ
  dsimp only [toChainSpecialPoint] at hQ
  split_ifs at hQ with hq hp
  · have hi_eq : i0.1 = i := ChainSpecialPoint.node.inj hQ
    have hi0 : i0 = ⟨i, by omega⟩ := Fin.ext hi_eq
    have hval := hspec0.2 s
    change φ ⟨D.toF s, ⟨s, rfl⟩⟩ = placeEval D.hE P0 (PowerSeries.constantCoeff (s.1 i0)) at hval
    rw [hi0, hq.1] at hval; exact hval
  · have hi_eq : i0.1 - 1 = i := ChainSpecialPoint.node.inj hQ
    have hi0 : i0 = ⟨i + 1, hi⟩ := Fin.ext (by have := hp.2; change i0.1 = i + 1; omega)
    have hval := hspec0.2 s
    change φ ⟨D.toF s, ⟨s, rfl⟩⟩ = placeEval D.hE P0 (PowerSeries.constantCoeff (s.1 i0)) at hval
    rw [hi0, hp.1] at hval
    change φ ⟨D.toF s, ⟨s, rfl⟩⟩ = _
    rw [hval]
    obtain ⟨m, hm⟩ := s.2
    have hcs := constantCoeff_mem_chainSpecialSpace_of_twisted D.hE D.O D.hup D.huq D.he D.u₀ hm
    have hp_reg : PowerSeries.constantCoeff (s.1 ⟨i + 1, hi⟩) ∈ D.p.integers :=
      mem_ellipticAffRing_of_mem_riemannRochSpace D.O (hcs.1 ⟨i + 1, hi⟩) D.p D.hOp.symm
    have hq_reg : PowerSeries.constantCoeff (s.1 ⟨i, by omega⟩) ∈ D.q.integers :=
      mem_ellipticAffRing_of_mem_riemannRochSpace D.O (hcs.1 ⟨i, by omega⟩) D.q D.hOq.symm
    rw [placeEval_eq_coeff_zero D.hE D.p D.hup hp_reg,
      placeEval_eq_coeff_zero D.hE D.q D.huq hq_reg, (hcs.2 i hi).symm]

/-- Characterization of `D.spec Q = .smooth i D.O`: `xF ∉ placeSpecSubring Q` and
`placeSpecRes Q (sepRatio i) = 1`. -/
theorem spec_smooth_O_iff {Q : Place (LaurentSeries K) D.F} {i : Fin D.g} :
    D.spec Q = .smooth i D.O ↔
      ∃ hx : D.xF ∉ placeSpecSubring D.isFunctionField Q,
        have hxinv := ((placeSpecSubring D.isFunctionField Q).mem_or_inv_mem D.xF).resolve_left hx
        placeSpecRes D.isFunctionField Q
          ⟨D.sepRatio i, D.infChart_le_placeSpecSubring hxinv (D.sepRatio_mem_infChart i)⟩ = 1 := by
  classical
  constructor
  · intro hQ
    have hx : D.xF ∉ placeSpecSubring D.isFunctionField Q := by
      intro hx'
      unfold spec at hQ
      rw [dite_eq_left_of_eq_true (eq_true hx')] at hQ
      set φ : D.finChart →+* K :=
        (placeSpecRes D.isFunctionField Q).comp
          (Subring.inclusion (D.finChart_le_placeSpecSubring hx'))
      set hex := exists_special_point_of_ringHom D.hE D.O D.hup D.huq D.he D.u₀
        D.hfE_mem D.hfE_ord D.xChain_mem D.xChain_const φ
        (D.placeSpecRes_finChart_powerSeries hx')
      have hneO : Classical.choose (Classical.choose_spec hex) ≠ D.O :=
        (Classical.choose_spec (Classical.choose_spec hex)).1
      change D.toChainSpecialPoint _ _ = .smooth i D.O at hQ
      dsimp only [toChainSpecialPoint] at hQ
      split_ifs at hQ
      exact hneO (ChainSpecialPoint.smooth.inj hQ).2
    refine ⟨hx, ?_⟩
    unfold spec at hQ
    rw [dite_eq_right_of_eq_false (eq_false hx)] at hQ
    have hi := (ChainSpecialPoint.smooth.inj hQ).1
    rw [← hi]
    have hxinv := ((placeSpecSubring D.isFunctionField Q).mem_or_inv_mem D.xF).resolve_left hx
    exact Classical.choose_spec (D.existsUnique_inf_component hxinv).exists
  · rintro ⟨hx, hres1⟩
    unfold spec
    rw [dite_eq_right_of_eq_false (eq_false hx)]
    dsimp only
    have hxinv := ((placeSpecSubring D.isFunctionField Q).mem_or_inv_mem D.xF).resolve_left hx
    have heq := (D.existsUnique_inf_component hxinv).unique
      (Classical.choose_spec (D.existsUnique_inf_component hxinv).exists) hres1
    rw [heq]

end TwistedChainSpec

end AlgebraicGeometry
