module

public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.HurwitzBernoulliStep
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.CuspDivisorLattice
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.CyclotomicNormUnit
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.EtaleChernCocycle
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.SiegelFormalUnit
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.SteinbergNormTower

/-!
# Algebraic Modular-Curve Siegel Symbols and Norm-Compatible Beilinson Towers

Under standard Lean axioms, this module combines algebraic Siegel units, cyclotomic norm towers,
and étale Chern–Soulé cohomology into an end-to-end
algebraic theory of modular-curve Siegel units, cuspidal Bernoulli valuations, cyclotomic root norm
specializations, Beilinson--Siegel $(c, d)$-Steinberg symbol towers, and Tate-twisted étale
Chern--Soulé and Iwasawa quotient-layer realizations, following K. Kato (2004), *Astérisque*
**295**, §§1.1--2.9 and §§8.1--8.4, D. Kubert & S. Lang (1981), *Modular Units*, A. Beilinson
(1985), *J. Soviet Math.* **30**, and C. Soulé (1979), *Invent. Math.* **55**:

1. **Cuspidal Valuations, Bernoulli Numerators, and Formal Siegel $q$-Units**: exact equality of
   `siegelSmoothedOrd` and `katoSiegelQValInt`, equivalence of `Nat.Coprime c 6` with integrality,
   `katoSmoothingOp` duality on `PrimCuspVec N`, `cuspDivisorSiegelQUnit`, `smoothedDedekindQUnit`,
   and projective distribution invariance along $N p \to N$.
2. **Cyclotomic Norm Specializations and Beilinson--Siegel $(c, d)$-Steinberg Towers**: trace laws
   for `smoothedCyclotomicFormalQUnit`, Sinnott--Kato Milnor $K_2$ identities, DVR cusp tame
   residue vanishing, and `beilinsonSiegelTowerSeq` stabilization into `normCompatibleSubmodule`
   with Satake factor $\alpha_p^{-1}(1 - \alpha_p)(1 - \beta_p)$ and $(c, d)$-symmetry.
3. **Étale Chern--Soulé Cohomology and Iwasawa Realization**: `tateTwistedLinearMap`,
   cohomological $(c, d)$-cancellation, `towerChernLimitHom`, `souleKerCohomologyEquiv` and Sah
   compatibility, `towerIwasawaLimitHom`, and `iwasawaCyclotomicEvalHom`.
4. **Concrete Ground Producers and Sharpness**: $0$-axiom realizations in ranks $24$ and $8$
   paired with sharpness counterexamples refuting weakened hypotheses.
-/

@[expose] public section

namespace NumberTheory.Iwasawa.AlgebraicSiegelSymbol

open Finset Polynomial NumberTheory.Iwasawa.KatoSyntomic
open HurwitzBernoulliStep CuspDivisorLattice CyclotomicNormUnit
open EtaleChernCocycle SiegelFormalUnit SteinbergNormTower
open scoped Polynomial TauCeti TensorProduct
open scoped HurwitzBernoulliStep CuspDivisorLattice CyclotomicNormUnit
open scoped EtaleChernCocycle SiegelFormalUnit SiegelFormalUnit.FormalQUnit SteinbergNormTower

/-! ### 1. Cuspidal Divisor Valuations, Bernoulli Numerators, and Formal Siegel `q`-Units -/

section CuspidalBernoulliSiegelBridge

private lemma val_natCast_mul_eq_mod (c : ℕ) {N : ℕ} (a : ZMod N) :
    ((c : ZMod N) * a).val = (c * a.val) % N := by
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]

private lemma ord_prod_finset {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → FormalQUnit R) : (∏ i ∈ s, f i).ord = ∑ i ∈ s, (f i).ord := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => rw [Finset.prod_insert his, FormalQUnit.ord_mul, ih, Finset.sum_insert his]

private lemma oneUnit_prod_finset {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → FormalQUnit R) : (∏ i ∈ s, f i).oneUnit = ∏ i ∈ s, (f i).oneUnit := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, FormalQUnit.oneUnit_mul, ih, Finset.prod_insert his]

/-- Universal rational identity identifying `siegelSmoothedOrdNum c N a.val` with
`6 * N ^ 2 * katoSiegelBernoulli2 c a` for all `c : ℕ` and `a : ZMod N` (`[NeZero N]`). -/
theorem siegelSmoothedOrdNum_cast_eq_six_mul_sq_katoSiegelBernoulli2 (c N : ℕ) [NeZero N]
    (a : ZMod N) :
    (siegelSmoothedOrdNum c N a.val : ℚ) = 6 * (N : ℚ) ^ 2 * katoSiegelBernoulli2 c a := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmod : ((c : ℤ) * (a.val : ℤ)) % (N : ℤ) = (((c : ZMod N) * a).val : ℤ) := by
    rw [← Int.natCast_mul, ← Int.natCast_emod, ← val_natCast_mul_eq_mod c a]
  dsimp [siegelSmoothedOrdNum]
  rw [hmod]
  push_cast
  rw [katoSiegelBernoulli2, bernoulliMod_two, bernoulliMod_two, zmodFracRep, zmodFracRep]
  field_simp [hN]
  ring

/-- When `Nat.Coprime c 6`, `siegelSmoothedOrdNum c N a.val` factors over `ℤ` as `12 * N` times
`katoSiegelQValInt c a`. -/
theorem siegelSmoothedOrdNum_eq_twelve_mul_katoSiegelQValInt {c : ℕ} (hc : Nat.Coprime c 6)
    {N : ℕ} [NeZero N] (a : ZMod N) :
    siegelSmoothedOrdNum c N a.val = 12 * (N : ℤ) * katoSiegelQValInt c a := by
  apply Int.cast_injective (α := ℚ)
  rw [siegelSmoothedOrdNum_cast_eq_six_mul_sq_katoSiegelBernoulli2]
  push_cast
  rw [← half_level_mul_katoSiegelBernoulli2_eq_intCast hc a]
  ring

/-- Exact equality between `siegelSmoothedOrd c N a.val` and `katoSiegelQValInt c a`
whenever `Nat.Coprime c 6` and `[NeZero N]`. -/
theorem siegelSmoothedOrd_eq_katoSiegelQValInt {c : ℕ} (hc : Nat.Coprime c 6)
    {N : ℕ} [NeZero N] (a : ZMod N) :
    siegelSmoothedOrd c N a.val = katoSiegelQValInt c a := by
  have h12N : (12 * (N : ℤ)) ≠ 0 := mul_ne_zero (by decide) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [siegelSmoothedOrd, ite_eq_right (NeZero.ne N),
    siegelSmoothedOrdNum_eq_twelve_mul_katoSiegelQValInt hc a, Int.mul_ediv_cancel_left _ h12N]

/-- For every commutative ring `R` and `Nat.Coprime c 6`, the cuspidal order `ord` of
`smoothedSiegelQUnit R c N a.val` equals `katoSiegelQValInt c a`. -/
theorem ord_smoothedSiegelQUnit_eq_katoSiegelQValInt (R : Type*) [CommRing R] {c : ℕ}
    (hc : Nat.Coprime c 6) {N : ℕ} [NeZero N] (a : ZMod N) :
    (smoothedSiegelQUnit R c N a.val).ord = katoSiegelQValInt c a :=
  siegelSmoothedOrd_eq_katoSiegelQValInt hc a

/-- Weight-`2` Eisenstein constant-term compatibility for `smoothedSiegelQUnit` (`Coprime c 6`). -/
theorem constantCoeff_eisenstein_smoothedSiegelQUnit (R : Type*) [CommRing R] {c : ℕ}
    (hc : Nat.Coprime c 6) {N : ℕ} [NeZero N] (a : ZMod N) :
    PowerSeries.constantCoeff (eisensteinQSeries (smoothedSiegelQUnit R c N a.val)) =
      (katoSiegelQValInt c a : R) := by
  rw [constantCoeff_eisensteinQSeries, ord_smoothedSiegelQUnit_eq_katoSiegelQValInt R hc a]

/-- Rational weight-`2` Eisenstein constant-term formula recovering `(N / 2) * katoSiegelBernoulli2`
from `smoothedSiegelQUnit ℚ c N a.val` when `Nat.Coprime c 6`. -/
theorem constantCoeff_eisenstein_smoothedSiegelQUnit_rat {c : ℕ} (hc : Nat.Coprime c 6)
    {N : ℕ} [NeZero N] (a : ZMod N) :
    PowerSeries.constantCoeff (eisensteinQSeries (smoothedSiegelQUnit ℚ c N a.val)) =
      ((N : ℚ) / 2) * katoSiegelBernoulli2 c a := by
  rw [constantCoeff_eisenstein_smoothedSiegelQUnit ℚ hc a,
    ← half_level_mul_katoSiegelBernoulli2_eq_intCast hc a]

/-- When `Nat.Coprime N 6` (`[NeZero N]`), `(12 * N)` divides `siegelSmoothedOrdNum c N r` if and
only if `Nat.Coprime c 6`. -/
theorem twelve_mul_dvd_siegelSmoothedOrdNum_iff_coprime_six {N : ℕ} [NeZero N]
    (hN6 : Nat.Coprime N 6) (c r : ℕ) :
    (12 * (N : ℤ)) ∣ siegelSmoothedOrdNum c N r ↔ Nat.Coprime c 6 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨fun hdvd ↦ ?_, fun hc ↦ twelve_mul_dvd_siegelSmoothedOrdNum hc⟩
  by_contra hnc
  exact not_twelve_mul_dvd_siegelSmoothedOrdNum_of_not_coprime_six hNpos hN6 hnc hdvd

/-- Exact integrality equivalence across `HurwitzBernoulliStep` and `SiegelFormalUnit` when
`Nat.Coprime N 6` (`[NeZero N]`). -/
theorem half_level_bernoulli_den_eq_one_iff_coprime_six_and_dvd {N : ℕ} [NeZero N]
    (hN6 : Nat.Coprime N 6) (c : ℕ) (a : ZMod N) :
    ((((N : ℚ) / 2) * katoSiegelBernoulli2 c a).den = 1 ↔ Nat.Coprime c 6) ∧
    ((((N : ℚ) / 2) * katoSiegelBernoulli2 c a).den = 1 ↔
      (12 * (N : ℤ)) ∣ siegelSmoothedOrdNum c N a.val) := by
  have hiff_ord := twelve_mul_dvd_siegelSmoothedOrdNum_iff_coprime_six hN6 c a.val
  have hden_iff : (((N : ℚ) / 2) * katoSiegelBernoulli2 c a).den = 1 ↔ Nat.Coprime c 6 := by
    refine ⟨fun hden ↦ hiff_ord.mp ?_, fun hc ↦ half_level_mul_katoSiegelBernoulli2_den_eq_one hc a⟩
    let q : ℚ := ((N : ℚ) / 2) * katoSiegelBernoulli2 c a
    let m : ℤ := q.num
    have hq : q = (m : ℚ) := by
      have hnd := Rat.num_div_den q
      rw [hden, Nat.cast_one, div_one] at hnd
      exact hnd.symm
    have hcast : (siegelSmoothedOrdNum c N a.val : ℚ) = ((12 * (N : ℤ) * m : ℤ) : ℚ) := by
      rw [siegelSmoothedOrdNum_cast_eq_six_mul_sq_katoSiegelBernoulli2]
      push_cast
      have h6 : 6 * (N : ℚ) ^ 2 * katoSiegelBernoulli2 c a = 12 * (N : ℚ) * q := by
        dsimp [q]
        ring
      rw [h6, hq]
    exact ⟨m, Int.cast_injective hcast⟩
  exact ⟨hden_iff, hden_iff.trans hiff_ord.symm⟩

/-- `(c, d)`-commutation symmetry of cuspidal orders of `smoothedSiegelQUnit` (`Coprime c, d 6`). -/
theorem ord_smoothedSiegelQUnit_comm (R : Type*) [CommRing R] {c d : ℕ}
    (hc : Nat.Coprime c 6) (hd : Nat.Coprime d 6) {N : ℕ} [NeZero N] (a : ZMod N) :
    (d : ℤ) ^ 2 * (smoothedSiegelQUnit R c N a.val).ord -
        (smoothedSiegelQUnit R c N ((d : ZMod N) * a).val).ord =
      (c : ℤ) ^ 2 * (smoothedSiegelQUnit R d N a.val).ord -
        (smoothedSiegelQUnit R d N ((c : ZMod N) * a).val).ord := by
  rw [ord_smoothedSiegelQUnit_eq_katoSiegelQValInt R hc a,
    ord_smoothedSiegelQUnit_eq_katoSiegelQValInt R hc ((d : ZMod N) * a),
    ord_smoothedSiegelQUnit_eq_katoSiegelQValInt R hd a,
    ord_smoothedSiegelQUnit_eq_katoSiegelQValInt R hd ((c : ZMod N) * a)]
  exact katoSiegelQValInt_comm hc hd a

/-- Kato's `c`-smoothed formal Dedekind--Siegel `q`-unit `q^((c^2 - 1)/12) · E_c`. -/
noncomputable def smoothedDedekindQUnit (R : Type*) [CommRing R] (c : ℕ) : FormalQUnit R where
  ord := ((c : ℤ) ^ 2 - 1) / 12
  oneUnit := smoothedEulerProduct R c 1

/-- Unfolding of the cuspidal order and `1`-unit factor of `smoothedDedekindQUnit`. -/
theorem smoothedDedekindQUnit_def (R : Type*) [CommRing R] (c : ℕ) :
    (smoothedDedekindQUnit R c).ord = ((c : ℤ) ^ 2 - 1) / 12 ∧
      (smoothedDedekindQUnit R c).oneUnit = smoothedEulerProduct R c 1 := ⟨rfl, rfl⟩

/-- At `0 : ZMod N`, `katoSiegelQValInt c 0` equals `N * (smoothedDedekindQUnit ℤ c).ord`. -/
theorem katoSiegelQValInt_zero_eq_level_mul_dedekind_ord (c N : ℕ) :
    katoSiegelQValInt c (0 : ZMod N) = (N : ℤ) * (smoothedDedekindQUnit ℤ c).ord := by
  have hv0 : (0 : ZMod N).val = 0 := ZMod.val_zero
  have hq0 : euclidQuot c (0 : ZMod N) = 0 := by rw [euclidQuot, hv0, mul_zero, Nat.zero_div]
  rw [katoSiegelQValInt, hv0, hq0]
  simp [smoothedDedekindQUnit]

/-- Full Fourier expansion of `eisensteinQSeries (smoothedDedekindQUnit R c)` for `c > 0`. -/
theorem coeff_eisenstein_smoothedDedekindQUnit (R : Type*) [CommRing R] {c : ℕ} (hc : 0 < c) :
    PowerSeries.constantCoeff (eisensteinQSeries (smoothedDedekindQUnit R c)) =
      ((((c : ℤ) ^ 2 - 1) / 12 : ℤ) : R) ∧
      ∀ {n : ℕ}, 0 < n → PowerSeries.coeff n (eisensteinQSeries (smoothedDedekindQUnit R c)) =
        -(smoothedDivisorSum c n : R) := by
  refine ⟨constantCoeff_eisensteinQSeries (smoothedDedekindQUnit R c), fun {n} hn ↦ ?_⟩
  rw [coeff_eisensteinQSeries_of_pos _ hn]
  exact coeff_qLogDeriv_smoothedEulerProduct_one R hc hn

/-- Weight-`k` periodic Bernoulli function pulled back along `PrimCuspVec.fst`. -/
noncomputable def cuspBernoulliFun (k N : ℕ) [NeZero N] (v : PrimCuspVec N) : ℚ :=
  bernoulliMod k v.fst

/-- Definitional expansion of `cuspBernoulliFun`. -/
theorem cuspBernoulliFun_apply (k N : ℕ) [NeZero N] (v : PrimCuspVec N) :
    cuspBernoulliFun k N v = bernoulliMod k v.fst := rfl

/-- Applying `katoSmoothingOp N ℚ u⁻¹ (c : ℤ)` to `cuspBernoulliFun 2 N` when
`(u : ZMod N) = (c : ZMod N)` recovers `katoSiegelBernoulli2 c v.fst`. -/
theorem katoSmoothingOp_inv_cuspBernoulliFun_two {N : ℕ} [NeZero N] (c : ℕ) (u : (ZMod N)ˣ)
    (hu : (u : ZMod N) = (c : ZMod N)) (v : PrimCuspVec N) :
    katoSmoothingOp N ℚ u⁻¹ (c : ℤ) (cuspBernoulliFun 2 N) v = katoSiegelBernoulli2 c v.fst := by
  have hsmul : (u⁻¹⁻¹ • v).fst = (c : ZMod N) * v.fst := by
    rw [inv_inv]
    change ((u • v).val).1 = (c : ZMod N) * v.fst
    rw [units_smul_val, hu]
    rfl
  rw [katoSmoothingOp_apply, cuspBernoulliFun_apply, cuspBernoulliFun_apply, hsmul,
    Int.cast_natCast, katoSiegelBernoulli2]

/-- **Kato's Smoothing Adjointness Formula**: pairing `katoSmoothingOp N ℚ u c D` against
`bernoulliMod 2` equals pairing `D` against `katoSiegelBernoulli2 c`. -/
theorem sum_katoSmoothingOp_mul_bernoulliMod_two {N : ℕ} [NeZero N] (c : ℕ) (u : (ZMod N)ˣ)
    (hu : (u : ZMod N) = (c : ZMod N)) (D : PrimCuspVec N → ℚ) :
    (∑ v : PrimCuspVec N, katoSmoothingOp N ℚ u (c : ℤ) D v * bernoulliMod 2 v.fst) =
      ∑ v : PrimCuspVec N, D v * katoSiegelBernoulli2 c v.fst := by
  simp only [katoSmoothingOp_apply, sub_mul, Finset.sum_sub_distrib, katoSiegelBernoulli2, mul_sub]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    push_cast
    ring
  · let e : PrimCuspVec N ≃ PrimCuspVec N := MulAction.toPerm u
    rw [← Equiv.sum_comp e (fun v ↦ D (u⁻¹ • v) * bernoulliMod 2 v.fst)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hfst : (u • w).fst = (c : ZMod N) * w.fst := by
      change ((u • w).val).1 = (c : ZMod N) * w.fst
      rw [units_smul_val, hu]
      rfl
    change D (u⁻¹ • (u • w)) * bernoulliMod 2 (u • w).fst = _
    rw [inv_smul_smul, hfst]

/-- On `degZeroCuspDivisor N ℚ`, the cusp constant `B_2(0) = 1 / 6` cancels identically in the
weight-`2` Bernoulli divisor valuation pairing (Kubert--Lang, *Modular Units*, Ch. 2). -/
theorem sum_degZero_mul_bernoulliMod_two {N : ℕ} [NeZero N] {D : PrimCuspVec N → ℚ}
    (hD : D ∈ degZeroCuspDivisor N ℚ) :
    (∑ v : PrimCuspVec N, D v * bernoulliMod 2 v.fst) =
      ∑ v : PrimCuspVec N, D v * ((zmodFracRep N v.fst) ^ 2 - zmodFracRep N v.fst) := by
  rw [mem_degZeroCuspDivisor_iff, cuspDivisorDeg_apply] at hD
  have hexp : (∑ v : PrimCuspVec N, D v * bernoulliMod 2 v.fst) =
      (∑ v : PrimCuspVec N, D v * ((zmodFracRep N v.fst) ^ 2 - zmodFracRep N v.fst)) +
        (∑ v : PrimCuspVec N, D v) * (1 / 6 : ℚ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [bernoulliMod_two]
    ring
  rw [hexp, hD, zero_mul, add_zero]

/-- Formal Siegel `q_N`-unit attached to a cuspidal divisor `D : PrimCuspVec N → ℤ`. -/
noncomputable def cuspDivisorSiegelQUnit (R : Type*) [CommRing R] (c N : ℕ) [NeZero N]
    (D : PrimCuspVec N → ℤ) : FormalQUnit R :=
  ∏ v : PrimCuspVec N, (smoothedSiegelQUnit R c N v.fst.val) ^ (D v)

/-- Unfolding formula for `cuspDivisorSiegelQUnit`. -/
theorem cuspDivisorSiegelQUnit_def (R : Type*) [CommRing R] (c N : ℕ) [NeZero N]
    (D : PrimCuspVec N → ℤ) :
    cuspDivisorSiegelQUnit R c N D =
      ∏ v : PrimCuspVec N, (smoothedSiegelQUnit R c N v.fst.val) ^ (D v) := rfl

/-- Homomorphism laws (`0`, `+`, point-mass `cuspDelta`) for `cuspDivisorSiegelQUnit`. -/
theorem cuspDivisorSiegelQUnit_hom_laws (R : Type*) [CommRing R] (c N : ℕ) [NeZero N]
    (D₁ D₂ : PrimCuspVec N → ℤ) (v₀ : PrimCuspVec N) :
    cuspDivisorSiegelQUnit R c N 0 = 1 ∧
      cuspDivisorSiegelQUnit R c N (D₁ + D₂) =
        cuspDivisorSiegelQUnit R c N D₁ * cuspDivisorSiegelQUnit R c N D₂ ∧
      cuspDivisorSiegelQUnit R c N (cuspDelta ℤ v₀) = smoothedSiegelQUnit R c N v₀.fst.val := by
  refine ⟨by simp [cuspDivisorSiegelQUnit], ?_, ?_⟩
  · simp only [cuspDivisorSiegelQUnit, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  · rw [cuspDivisorSiegelQUnit, Finset.prod_eq_single v₀]
    · simp [cuspDelta]
    · intro w _ hw
      rw [cuspDelta_apply_of_ne ℤ hw, zpow_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ v₀))

/-- Cuspidal order and Eisenstein `q`-series of `cuspDivisorSiegelQUnit` (`Coprime c 6`). -/
theorem ord_and_eisenstein_cuspDivisorSiegelQUnit (R : Type*) [CommRing R] {c : ℕ}
    (hc : Nat.Coprime c 6) {N : ℕ} [NeZero N] (D : PrimCuspVec N → ℤ) :
    (cuspDivisorSiegelQUnit R c N D).ord =
        (∑ v : PrimCuspVec N, D v * katoSiegelQValInt c v.fst) ∧
      eisensteinQSeries (cuspDivisorSiegelQUnit R c N D) =
        ∑ v : PrimCuspVec N, D v • eisensteinQSeries (smoothedSiegelQUnit R c N v.fst.val) := by
  refine ⟨?_, ?_⟩
  · rw [cuspDivisorSiegelQUnit_def, ord_prod_finset]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [FormalQUnit.ord_zpow, ord_smoothedSiegelQUnit_eq_katoSiegelQValInt R hc v.fst,
      zsmul_eq_mul, Int.cast_id]
  · rw [cuspDivisorSiegelQUnit_def, eisensteinQSeries_prod]
    exact Finset.sum_congr rfl fun v _ ↦ eisensteinQSeries_zpow _ (D v)

/-- First-coordinate projection compatibility between `primCuspProj` and `levelProj`, paired with
push-pull duality of `cuspPushforward` and `cuspPullback` along `N * p → N`. -/
theorem primCuspProj_fst_and_push_pull_duality (N p : ℕ) [NeZero N] [NeZero p]
    (R : Type*) [CommRing R] (v₀ : PrimCuspVec (N * p))
    (D : PrimCuspVec (N * p) → R) (E : PrimCuspVec N → R) :
    (primCuspProj N p v₀).fst = levelProj N p v₀.fst ∧
      (∑ w : PrimCuspVec N, cuspPushforward N p R D w * E w) =
        ∑ v : PrimCuspVec (N * p), D v * cuspPullback N p R E v := by
  refine ⟨rfl, ?_⟩
  simp only [cuspPushforward_apply, cuspPullback_apply, Finset.sum_mul]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := primCuspProj N p) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  rw [mem_primCuspFiber_iff.mp hv]

/-- Projective distribution invariance of `(smoothedSiegelQUnit R c _ b.val).ord` and its
Eisenstein constant coefficient along `ZMod (N * p) → ZMod N` (`Coprime c 6`, `Coprime c p`). -/
theorem isDistributionStep_ord_and_eisenstein_smoothedSiegelQUnit (R : Type*) [CommRing R]
    (N p : ℕ) [NeZero N] [NeZero p] {c : ℕ} (hc6 : Nat.Coprime c 6) (hcp : Nat.Coprime c p) :
    IsDistributionStep N p
        (fun b : ZMod (N * p) ↦ (smoothedSiegelQUnit R c (N * p) b.val).ord)
        (fun a : ZMod N ↦ (smoothedSiegelQUnit R c N a.val).ord) ∧
      ∀ a : ZMod N,
        PowerSeries.constantCoeff
            (eisensteinQSeries (∏ b ∈ levelFiber N p a, smoothedSiegelQUnit R c (N * p) b.val)) =
          PowerSeries.constantCoeff (eisensteinQSeries (smoothedSiegelQUnit R c N a.val)) := by
  have hdist : IsDistributionStep N p
      (fun b : ZMod (N * p) ↦ (smoothedSiegelQUnit R c (N * p) b.val).ord)
      (fun a : ZMod N ↦ (smoothedSiegelQUnit R c N a.val).ord) := fun a ↦ by
    simp only [ord_smoothedSiegelQUnit_eq_katoSiegelQValInt R hc6]
    exact isDistributionStep_katoSiegelQValInt N p hc6 hcp a
  refine ⟨hdist, fun a ↦ ?_⟩
  rw [eisensteinQSeries_prod, map_sum]
  simp only [constantCoeff_eisenstein_smoothedSiegelQUnit R hc6]
  rw [← Int.cast_sum, isDistributionStep_katoSiegelQValInt N p hc6 hcp a]

end CuspidalBernoulliSiegelBridge

/-! ### 2. Cyclotomic Root Norm Specialization & Beilinson--Siegel `(c, d)`-Steinberg Towers -/

section CyclotomicAndBeilinsonSiegelTowers

/-- Formal Laurent `q`-unit packaging `ord = m` with `smoothedEulerQFactor A c d a`. -/
noncomputable def smoothedCyclotomicFormalQUnit (A : Type*) [CommRing A] (m : ℤ) (c d : ℕ)
    (a : A) : FormalQUnit A where
  ord := m
  oneUnit := smoothedEulerQFactor A c d a

/-- Unfolding of `smoothedCyclotomicFormalQUnit`. -/
theorem smoothedCyclotomicFormalQUnit_def (A : Type*) [CommRing A] (m : ℤ) (c d : ℕ) (a : A) :
    (smoothedCyclotomicFormalQUnit A m c d a).ord = m ∧
      (smoothedCyclotomicFormalQUnit A m c d a).oneUnit = smoothedEulerQFactor A c d a :=
  ⟨rfl, rfl⟩

/-- `p`-fold cyclotomic norm identity for `smoothedCyclotomicFormalQUnit` and its logarithmic
weight-`2` Eisenstein trace formula when `Nat.Coprime c p`. -/
theorem prod_and_eisenstein_smoothedCyclotomicFormalQUnit {A : Type*} [CommRing A] [IsDomain A]
    {c p : ℕ} (hp : 0 < p) (hcp : Nat.Coprime c p) {ζ : A} (hζ : IsPrimitiveRoot ζ p)
    (m : ℤ) (d : ℕ) (a : A) :
    (∏ j ∈ Finset.range p, smoothedCyclotomicFormalQUnit A m c d (ζ ^ j * a)) =
        vpFormalQUnit p (smoothedCyclotomicFormalQUnit A m c d (a ^ p)) ∧
      (∑ j ∈ Finset.range p,
          eisensteinQSeries (smoothedCyclotomicFormalQUnit A m c d (ζ ^ j * a))) =
        p • vpSeries p (eisensteinQSeries (smoothedCyclotomicFormalQUnit A m c d (a ^ p))) := by
  have hprod : (∏ j ∈ Finset.range p, smoothedCyclotomicFormalQUnit A m c d (ζ ^ j * a)) =
      vpFormalQUnit p (smoothedCyclotomicFormalQUnit A m c d (a ^ p)) := by
    refine FormalQUnit.ext ?_ ?_
    · rw [ord_prod_finset]
      change (∑ _j ∈ Finset.range p, m) = (p : ℤ) * m
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · rw [oneUnit_prod_finset]
      change (∏ j ∈ Finset.range p, smoothedEulerQFactor A c d (ζ ^ j * a)) =
        vpSeriesUnit p (smoothedEulerQFactor A c d (a ^ p))
      rw [prod_smoothedEulerQFactor_primitiveRoot hp hcp hζ d a]
      simp only [smoothedEulerQFactor, map_mul, map_pow, map_inv]
      rw [vpSeriesUnit_eulerQFactor hp d (a ^ p),
        vpSeriesUnit_eulerQFactor hp (c * d) ((a ^ p) ^ c),
        show p * (c * d) = c * (p * d) by ring]
  refine ⟨hprod, ?_⟩
  rw [← eisensteinQSeries_prod, hprod, eisensteinQSeries_vpFormalQUnit]

/-- Sinnott--Kato ramified Milnor $K_2$ norm identity pairing `cyclotomicRatioUnit` against `v`. -/
theorem sum_milnorSymbolTwo_cyclotomicRatioUnit_ramified {F : Type*} [Field F] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) {ξ : F} (hξ : IsPrimitiveRoot ξ (p * m)) {c a : ℕ}
    (hc : Nat.Coprime c (p * m)) (ha : ¬ m ∣ a) (v : Fˣ) :
    (∑ j ∈ Finset.range p,
        TauCeti.milnorSymbolTwo F
          (cyclotomicRatioUnit hξ hc (not_dvd_add_mul_of_not_dvd ha j)) v) =
      TauCeti.milnorSymbolTwo F
        (cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos hm hξ)
          hc.coprime_mul_left_right ha) v := by
  let L : Additive Fˣ →ₗ[ℤ] TauCeti.MilnorKGroup F 2 :=
    (milnorSymbolTwoBilin F).flip (Additive.ofMul v)
  have hnorm := congrArg Additive.ofMul (prod_cyclotomicRatioUnit_ramified hp hm hξ hc ha)
  rw [ofMul_prod] at hnorm
  have hmap := congrArg L hnorm
  rw [map_sum] at hmap
  exact hmap

/-- Sinnott--Kato unramified Milnor $K_2$ Euler-factor identity (`Nat.Coprime p m`) yielding
`(1 - Frob_p⁻¹)` on Milnor symbols in `TauCeti.MilnorKGroup F 2`. -/
theorem sum_milnorSymbolTwo_cyclotomicRatioUnit_unramified {F : Type*} [Field F] {p m : ℕ}
    (hp : p.Prime) (hm : 2 ≤ m) (hpm : Nat.Coprime p m) {ξ : F}
    (hξ : IsPrimitiveRoot ξ (p * m)) {c a : ℕ} (hc : Nat.Coprime c (p * m))
    (hap : Nat.Coprime a p) (ha : ¬ m ∣ a) (v : Fˣ) :
    (∑ j ∈ ((Finset.range p).erase (unramifiedFrobIndex p m)).attach,
        TauCeti.milnorSymbolTwo F
          (cyclotomicRatioUnit hξ hc
            (not_dvd_mul_of_coprime
              (coprime_one_add_mul_of_mem_erase_unramifiedFrobIndex hp hpm j.2)
              (fun hdvd ↦ ha ((dvd_mul_left m p).trans hdvd)))) v) =
      TauCeti.milnorSymbolTwo F
          (cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ)
            hc.coprime_mul_left_right ha) v -
        TauCeti.milnorSymbolTwo F
          (cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ)
            hc.coprime_mul_left_right
            (not_dvd_mul_of_coprime (coprime_coprimeModInv_left hpm) ha)) v := by
  let L : Additive Fˣ →ₗ[ℤ] TauCeti.MilnorKGroup F 2 :=
    (milnorSymbolTwoBilin F).flip (Additive.ofMul v)
  have hmap := congrArg L (sum_additive_cyclotomicRatioUnit_unramified hp hm hpm hξ hc hap ha)
  rw [map_sum, map_sub] at hmap
  exact hmap

/-- Because `24 ∣ c^2 - 1` when `Nat.Coprime c 6`, `katoSiegelQValInt c 0` is always `Even`. -/
theorem even_katoSiegelQValInt_zero {c : ℕ} (hc : Nat.Coprime c 6) (N : ℕ) :
    Even (katoSiegelQValInt c (0 : ZMod N)) := by
  rcases twenty_four_dvd_sq_sub_one hc with ⟨t, ht⟩
  rw [katoSiegelQValInt_zero_eq_level_mul_dedekind_ord]
  dsimp [smoothedDedekindQUnit]
  have hdiv : ((c : ℤ) ^ 2 - 1) / 12 = 2 * t := by
    rw [ht, show (24 : ℤ) * t = 12 * (2 * t) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (12 : ℤ) ≠ 0)]
  rw [hdiv]
  exact ⟨(N : ℤ) * t, by ring⟩

/-- **DVR Cusp Tame Boundary Vanishing of `(c, d)`-Smoothed Siegel Symbols**: over any DVR `R_dvr`
with fraction field `K`, irreducible uniformizer `ϖ`, and cusp `1`-units `u, v`, the Milnor tame
residue vanishes at the `0`-cusp (`Coprime c 6`) and whenever the order product is `Even`. -/
theorem milnorKTameHom_smoothedSiegel_eq_zero
    (R_dvr : Type*) [CommRing R_dvr] [IsDomain R_dvr] [IsDiscreteValuationRing R_dvr]
    (K : Type*) [Field K] [Algebra R_dvr K] [IsFractionRing R_dvr K]
    {ϖ : R_dvr} (hϖ : Irreducible ϖ) (hπ : algebraMap R_dvr K ϖ ≠ 0)
    {u v : R_dvrˣ} (hu : IsCuspOneUnit R_dvr u) (hv : IsCuspOneUnit R_dvr v)
    {c d N M : ℕ} [NeZero N] [NeZero M] (hc : Nat.Coprime c 6) (hd : Nat.Coprime d 6)
    (a : ZMod N) (b : ZMod M) :
    TauCeti.milnorKTameHom R_dvr K
        (TauCeti.milnorSymbolTwo K
          (Units.mk0 (algebraMap R_dvr K ϖ) hπ ^
              (smoothedSiegelQUnit ℤ c N (0 : ZMod N).val).ord *
            Units.map (algebraMap R_dvr K : R_dvr →* K) u)
          (Units.mk0 (algebraMap R_dvr K ϖ) hπ ^ (smoothedSiegelQUnit ℤ d M b.val).ord *
            Units.map (algebraMap R_dvr K : R_dvr →* K) v)) = 0 ∧
      (Even ((smoothedSiegelQUnit ℤ c N a.val).ord * (smoothedSiegelQUnit ℤ d M b.val).ord) →
        TauCeti.milnorKTameHom R_dvr K
          (TauCeti.milnorSymbolTwo K
            (Units.mk0 (algebraMap R_dvr K ϖ) hπ ^ (smoothedSiegelQUnit ℤ c N a.val).ord *
              Units.map (algebraMap R_dvr K : R_dvr →* K) u)
            (Units.mk0 (algebraMap R_dvr K ϖ) hπ ^ (smoothedSiegelQUnit ℤ d M b.val).ord *
              Units.map (algebraMap R_dvr K : R_dvr →* K) v)) = 0) := by
  refine ⟨?_, fun hev ↦
    milnorKTameHom_zpow_irreducible_mul_cuspOneUnits_of_even R_dvr K hϖ hπ hu hv hev⟩
  rw [ord_smoothedSiegelQUnit_eq_katoSiegelQValInt ℤ hc (0 : ZMod N),
    ord_smoothedSiegelQUnit_eq_katoSiegelQValInt ℤ hd b]
  exact milnorKTameHom_zpow_irreducible_mul_cuspOneUnits_of_even R_dvr K hϖ hπ hu hv
    ((even_katoSiegelQValInt_zero hc N).mul_right _)

section TowerCalculus

variable {R G₁ G₂ : Type*} {M₁ M₂ K : ℕ → Type*} [CommRing R]
  [∀ n, AddCommGroup (M₁ n)] [∀ n, Module R (M₁ n)]
  [∀ n, AddCommGroup (M₂ n)] [∀ n, Module R (M₂ n)]
  [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]

/-- Levelwise `(c, d)`-smoothed **Beilinson--Siegel symbol tower sequence** assembling `x_n ∈ M₁ n`
and `y_n ∈ M₂ n` via `smoothedSiegelPair (B n) c α_c d β_d`. -/
def beilinsonSiegelTowerSeq [Group G₁] [Group G₂]
    [∀ n, DistribMulAction G₁ (M₁ n)] [∀ n, DistribMulAction G₂ (M₂ n)]
    (B : ∀ n : ℕ, M₁ n →ₗ[R] M₂ n →ₗ[R] K n) (c : G₁) (α_c : R) (d : G₂) (β_d : R)
    (x : ∀ n : ℕ, M₁ n) (y : ∀ n : ℕ, M₂ n) (n : ℕ) : K n :=
  smoothedSiegelPair (B n) c α_c d β_d (x n) (y n)

/-- Pointwise evaluation of `beilinsonSiegelTowerSeq`. -/
theorem beilinsonSiegelTowerSeq_apply [Group G₁] [Group G₂]
    [∀ n, DistribMulAction G₁ (M₁ n)] [∀ n, DistribMulAction G₂ (M₂ n)]
    (B : ∀ n : ℕ, M₁ n →ₗ[R] M₂ n →ₗ[R] K n) (c : G₁) (α_c : R) (d : G₂) (β_d : R)
    (x : ∀ n : ℕ, M₁ n) (y : ∀ n : ℕ, M₂ n) (n : ℕ) :
    beilinsonSiegelTowerSeq B c α_c d β_d x y n =
      smoothedSiegelPair (B n) c α_c d β_d (x n) (y n) := rfl

private lemma map_left_right_diamond_smoothing {K₁ K₂ : Type*} [Group G₁] [Group G₂]
    [AddCommGroup K₁] [Module R K₁] [DistribMulAction (G₁ × G₂) K₁] [SMulCommClass (G₁ × G₂) R K₁]
    [AddCommGroup K₂] [Module R K₂] [DistribMulAction (G₁ × G₂) K₂] [SMulCommClass (G₁ × G₂) R K₂]
    (f : K₁ →ₗ[R] K₂) (hf : ∀ (g : G₁ × G₂) (z : K₁), f (g • z) = g • f z)
    (c : G₁) (α_c : R) (d : G₂) (β_d : R) (z : K₁) :
    f (leftDiamondSmoothingOp R G₂ K₁ α_c c (rightDiamondSmoothingOp R G₁ K₁ β_d d z)) =
      leftDiamondSmoothingOp R G₂ K₂ α_c c (rightDiamondSmoothingOp R G₁ K₂ β_d d (f z)) := by
  rw [leftDiamondSmoothingOp_apply, rightDiamondSmoothingOp_apply, leftDiamondSmoothingOp_apply,
    rightDiamondSmoothingOp_apply, map_sub, map_smul, hf (c, 1), map_sub, map_smul, hf (1, d)]

private lemma unramifiedEulerOperator_smul {K₀ : Type*} [Group G₁] [Group G₂]
    [AddCommGroup K₀] [Module R K₀] [DistribMulAction (G₁ × G₂) K₀] [SMulCommClass (G₁ × G₂) R K₀]
    {T_p σ_p : K₀ →ₗ[R] K₀}
    (hT : ∀ (g : G₁ × G₂) (z : K₀), T_p (g • z) = g • T_p z)
    (hσ : ∀ (g : G₁ × G₂) (z : K₀), σ_p (g • z) = g • σ_p z)
    (p : ℕ) (g : G₁ × G₂) (z : K₀) :
    unramifiedEulerOperator T_p σ_p p (g • z) = g • unramifiedEulerOperator T_p σ_p p z := by
  change (g • z - T_p (g • z)) + (p : R) • σ_p (g • z) = g • ((z - T_p z) + (p : R) • σ_p z)
  rw [hT g z, hσ g z, smul_add, smul_sub, smul_comm g (p : R) (σ_p z)]

/-- `(G₁ × G₂)`-equivariant pairings and Hecke operators transfer `IsUpTowerSequence` and
`IsKatoZetaTowerSequence` to `beilinsonSiegelTowerSeq`. -/
theorem isUp_and_isKatoZeta_beilinsonSiegelTowerSeq [Group G₁] [Group G₂]
    [∀ n, DistribMulAction G₁ (M₁ n)] [∀ n, DistribMulAction G₂ (M₂ n)]
    [∀ n, DistribMulAction (G₁ × G₂) (K n)] [∀ n, SMulCommClass (G₁ × G₂) R (K n)]
    {B : ∀ n : ℕ, M₁ n →ₗ[R] M₂ n →ₗ[R] K n}
    (hB : ∀ n : ℕ, IsDiamondEquivariantSymbol G₁ G₂ (B n))
    {N_step : ∀ n : ℕ, K (n + 1) →ₗ[R] K n}
    (hN : ∀ (n : ℕ) (g : G₁ × G₂) (z : K (n + 1)), N_step n (g • z) = g • N_step n z)
    {U_p : ∀ n : ℕ, K n →ₗ[R] K n}
    (hU : ∀ (n : ℕ) (g : G₁ × G₂) (z : K n), U_p n (g • z) = g • U_p n z)
    {T_p σ_p : K 0 →ₗ[R] K 0}
    (hT : ∀ (g : G₁ × G₂) (z : K 0), T_p (g • z) = g • T_p z)
    (hσ : ∀ (g : G₁ × G₂) (z : K 0), σ_p (g • z) = g • σ_p z)
    (p : ℕ) (c : G₁) (α_c : R) (d : G₂) (β_d : R) (x : ∀ n : ℕ, M₁ n) (y : ∀ n : ℕ, M₂ n) :
    (IsUpTowerSequence N_step U_p (fun n ↦ B n (x n) (y n)) →
      IsUpTowerSequence N_step U_p (beilinsonSiegelTowerSeq B c α_c d β_d x y)) ∧
    (IsKatoZetaTowerSequence N_step T_p σ_p p U_p (fun n ↦ B n (x n) (y n)) →
      IsKatoZetaTowerSequence N_step T_p σ_p p U_p
        (beilinsonSiegelTowerSeq B c α_c d β_d x y)) := by
  refine ⟨fun hup n ↦ ?_, fun hkato ↦ ⟨?_, fun n ↦ ?_⟩⟩
  · rw [beilinsonSiegelTowerSeq_apply, beilinsonSiegelTowerSeq_apply,
      (hB (n + 1)).smoothedSiegelPair_eq_diamond_ops, (hB n).smoothedSiegelPair_eq_diamond_ops,
      map_left_right_diamond_smoothing (N_step n) (hN n), hup n,
      ← map_left_right_diamond_smoothing (U_p n) (hU n)]
  · rw [beilinsonSiegelTowerSeq_apply, beilinsonSiegelTowerSeq_apply,
      (hB 1).smoothedSiegelPair_eq_diamond_ops, (hB 0).smoothedSiegelPair_eq_diamond_ops,
      map_left_right_diamond_smoothing (N_step 0) (hN 0), hkato.1,
      ← map_left_right_diamond_smoothing _ (unramifiedEulerOperator_smul hT hσ p)]
  · rw [beilinsonSiegelTowerSeq_apply, beilinsonSiegelTowerSeq_apply,
      (hB (n + 2)).smoothedSiegelPair_eq_diamond_ops,
      (hB (n + 1)).smoothedSiegelPair_eq_diamond_ops,
      map_left_right_diamond_smoothing (N_step (n + 1)) (hN (n + 1)), hkato.2 n,
      ← map_left_right_diamond_smoothing (U_p (n + 1)) (hU (n + 1))]

/-- **End-to-End Beilinson--Siegel Tower Stabilization, Satake Factorization, and `(c, d)`
Symmetry Theorem** (Kato 2004, Prop. 2.4 & Thm. 2.6). -/
theorem katoStabilized_beilinsonSiegelTower_laws [CommGroup G₁] [CommGroup G₂]
    [∀ n, DistribMulAction G₁ (M₁ n)] [∀ n, SMulCommClass G₁ R (M₁ n)]
    [∀ n, DistribMulAction G₂ (M₂ n)] [∀ n, SMulCommClass G₂ R (M₂ n)]
    [∀ n, DistribMulAction (G₁ × G₂) (K n)] [∀ n, SMulCommClass (G₁ × G₂) R (K n)]
    {B : ∀ n : ℕ, M₁ n →ₗ[R] M₂ n →ₗ[R] K n}
    (hB : ∀ n : ℕ, IsDiamondEquivariantSymbol G₁ G₂ (B n))
    {N_step : ∀ n : ℕ, K (n + 1) →ₗ[R] K n}
    (hN : ∀ (n : ℕ) (g : G₁ × G₂) (z : K (n + 1)), N_step n (g • z) = g • N_step n z)
    {U_p : ∀ n : ℕ, K n →ₗ[R] K n}
    (hU : ∀ (n : ℕ) (g : G₁ × G₂) (z : K n), U_p n (g • z) = g • U_p n z)
    {T_p σ_p : K 0 →ₗ[R] K 0}
    (hT_eq : ∀ (g : G₁ × G₂) (z : K 0), T_p (g • z) = g • T_p z)
    (hσ_eq : ∀ (g : G₁ × G₂) (z : K 0), σ_p (g • z) = g • σ_p z)
    (p : ℕ) (α_p : Rˣ) (β_p : R) (c c' : G₁) (α_c α_c' : R) (d d' : G₂) (β_d β_d' : R)
    {x : ∀ n : ℕ, M₁ n} {y : ∀ n : ℕ, M₂ n}
    (hkato : IsKatoZetaTowerSequence N_step T_p σ_p p U_p (fun n ↦ B n (x n) (y n)))
    (heig : ∀ n : ℕ, U_p (n + 1) (B (n + 1) (x (n + 1)) (y (n + 1))) =
      (α_p : R) • B (n + 1) (x (n + 1)) (y (n + 1)))
    (hT0 : T_p (B 0 (x 0) (y 0)) = ((α_p : R) + β_p) • B 0 (x 0) (y 0))
    (hσ0 : (p : R) • σ_p (B 0 (x 0) (y 0)) = ((α_p : R) * β_p) • B 0 (x 0) (y 0)) :
    katoStabilizedSeq T_p σ_p p α_p (beilinsonSiegelTowerSeq B c α_c d β_d x y) ∈
      normCompatibleSubmodule R K N_step ∧
    katoStabilizedSeq T_p σ_p p α_p (beilinsonSiegelTowerSeq B c α_c d β_d x y) 0 =
      (((α_p⁻¹ : Rˣ) : R) * ((1 - (α_p : R)) * (1 - β_p))) •
        smoothedSiegelPair (B 0) c α_c d β_d (x 0) (y 0) ∧
    ∀ n : ℕ,
      leftDiamondSmoothingOp R G₂ (K n) α_c' c'
        (rightDiamondSmoothingOp R G₁ (K n) β_d' d'
          (katoStabilizedSeq T_p σ_p p α_p (beilinsonSiegelTowerSeq B c α_c d β_d x y) n)) =
      leftDiamondSmoothingOp R G₂ (K n) α_c c
        (rightDiamondSmoothingOp R G₁ (K n) β_d d
          (katoStabilizedSeq T_p σ_p p α_p (beilinsonSiegelTowerSeq B c' α_c' d' β_d' x y) n)) := by
  have hkato_cd :=
    (isUp_and_isKatoZeta_beilinsonSiegelTowerSeq hB hN hU hT_eq hσ_eq p c α_c d β_d x y).2 hkato
  have heig_cd : ∀ n : ℕ, U_p (n + 1) (beilinsonSiegelTowerSeq B c α_c d β_d x y (n + 1)) =
      (α_p : R) • beilinsonSiegelTowerSeq B c α_c d β_d x y (n + 1) := fun n ↦ by
    rw [beilinsonSiegelTowerSeq_apply, (hB (n + 1)).smoothedSiegelPair_eq_diamond_ops,
      map_left_right_diamond_smoothing (U_p (n + 1)) (hU (n + 1)), heig n,
      LinearMap.map_smul, LinearMap.map_smul]
  have hT0_cd : T_p (beilinsonSiegelTowerSeq B c α_c d β_d x y 0) =
      ((α_p : R) + β_p) • beilinsonSiegelTowerSeq B c α_c d β_d x y 0 := by
    rw [beilinsonSiegelTowerSeq_apply, (hB 0).smoothedSiegelPair_eq_diamond_ops,
      map_left_right_diamond_smoothing T_p hT_eq, hT0, LinearMap.map_smul, LinearMap.map_smul]
  have hσ0_cd : (p : R) • σ_p (beilinsonSiegelTowerSeq B c α_c d β_d x y 0) =
      ((α_p : R) * β_p) • beilinsonSiegelTowerSeq B c α_c d β_d x y 0 := by
    rw [beilinsonSiegelTowerSeq_apply, (hB 0).smoothedSiegelPair_eq_diamond_ops,
      map_left_right_diamond_smoothing σ_p hσ_eq,
      ← LinearMap.map_smul, ← LinearMap.map_smul, hσ0, LinearMap.map_smul, LinearMap.map_smul]
  refine ⟨katoStabilizedSeq_mem_normCompatibleSubmodule hkato_cd α_p heig_cd,
    katoStabilizedSeq_zero_eigen_factorization T_p σ_p p α_p β_p _ hT0_cd hσ0_cd, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [katoStabilizedSeq_zero, katoStabilizedSeq_zero,
      LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      ← map_left_right_diamond_smoothing _ (unramifiedEulerOperator_smul hT_eq hσ_eq p),
      ← map_left_right_diamond_smoothing _ (unramifiedEulerOperator_smul hT_eq hσ_eq p),
      beilinsonSiegelTowerSeq_apply, beilinsonSiegelTowerSeq_apply,
      smoothedSiegelPair_comm_cancellation (hB 0)]
  | succ m =>
    rw [katoStabilizedSeq_succ, katoStabilizedSeq_succ,
      LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      beilinsonSiegelTowerSeq_apply, beilinsonSiegelTowerSeq_apply,
      smoothedSiegelPair_comm_cancellation (hB (m + 1))]

end TowerCalculus

end CyclotomicAndBeilinsonSiegelTowers

/-! ### 3. Étale Chern--Soulé Cohomology & Cyclotomic Iwasawa Layer Realization -/

section EtaleChernSouleAndIwasawaLayers

/-- `R`-linear functorial lift of `f : M →ₗ[R] N` to `r`-th Tate twists `TateTwisted χ r M`. -/
def tateTwistedLinearMap {R Γ M N : Type*} [CommRing R] [Group Γ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (χ : Γ →* Rˣ) (r : ℤ) (f : M →ₗ[R] N) : TateTwisted χ r M →ₗ[R] TateTwisted χ r N where
  toFun x := ⟨f x.val⟩
  map_add' x y := TateTwisted.ext (map_add f x.val y.val)
  map_smul' a x := TateTwisted.ext (map_smul f a x.val)

/-- Underlying coordinate evaluation of `tateTwistedLinearMap`. -/
theorem tateTwistedLinearMap_val {R Γ M N : Type*} [CommRing R] [Group Γ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (χ : Γ →* Rˣ) (r : ℤ) (f : M →ₗ[R] N) (x : TateTwisted χ r M) :
    (tateTwistedLinearMap χ r f x).val = f x.val := rfl

/-- Any `Γ`-equivariant `R`-linear map lifts `Γ`-equivariantly to `TateTwisted χ r M`. -/
theorem tateTwistedLinearMap_smul {R Γ M N : Type*} [CommRing R] [Group Γ]
    [AddCommGroup M] [Module R M] [DistribMulAction Γ M]
    [AddCommGroup N] [Module R N] [DistribMulAction Γ N]
    (χ : Γ →* Rˣ) (r : ℤ) (f : M →ₗ[R] N) (hf : ∀ (γ : Γ) (m : M), f (γ • m) = γ • f m)
    (γ : Γ) (x : TateTwisted χ r M) :
    tateTwistedLinearMap χ r f (γ • x) = γ • tateTwistedLinearMap χ r f x := by
  refine TateTwisted.ext ?_
  change f ((((χ γ) ^ r : Rˣ) : R) • (γ • x.val)) = (((χ γ) ^ r : Rˣ) : R) • (γ • f x.val)
  rw [map_smul, hf γ x.val]

/-- Left `(c, 1)`-diamond smoothing on `EtaleFirstCohomology R Γ (TateTwisted χ r M)`. -/
def cohomologyLeftDiamondOp (R Γ G₂ M : Type*) {G₁ : Type*} [CommRing R] [Group Γ] [Group G₁]
    [Group G₂] [AddCommGroup M] [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M]
    [DistribMulAction (G₁ × G₂) M] [SMulCommClass (G₁ × G₂) R M] [SMulCommClass (G₁ × G₂) Γ M]
    (χ : Γ →* Rˣ) (r : ℤ) (α_c : R) (c : G₁) :
    EtaleFirstCohomology R Γ (TateTwisted χ r M) →ₗ[R]
      EtaleFirstCohomology R Γ (TateTwisted χ r M) :=
  mapCohomology R Γ (tateTwistedLinearMap χ r (leftDiamondSmoothingOp R G₂ M α_c c))
    (tateTwistedLinearMap_smul χ r _ fun γ m ↦ by
      rw [leftDiamondSmoothingOp_apply, leftDiamondSmoothingOp_apply, smul_sub,
        smul_comm γ α_c m, smul_comm (c, (1 : G₂)) γ m])

/-- Right `(1, d)`-diamond smoothing on `EtaleFirstCohomology R Γ (TateTwisted χ r M)`. -/
def cohomologyRightDiamondOp (R Γ G₁ M : Type*) {G₂ : Type*} [CommRing R] [Group Γ] [Group G₁]
    [Group G₂] [AddCommGroup M] [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M]
    [DistribMulAction (G₁ × G₂) M] [SMulCommClass (G₁ × G₂) R M] [SMulCommClass (G₁ × G₂) Γ M]
    (χ : Γ →* Rˣ) (r : ℤ) (β_d : R) (d : G₂) :
    EtaleFirstCohomology R Γ (TateTwisted χ r M) →ₗ[R]
      EtaleFirstCohomology R Γ (TateTwisted χ r M) :=
  mapCohomology R Γ (tateTwistedLinearMap χ r (rightDiamondSmoothingOp R G₁ M β_d d))
    (tateTwistedLinearMap_smul χ r _ fun γ m ↦ by
      rw [rightDiamondSmoothingOp_apply, rightDiamondSmoothingOp_apply, smul_sub,
        smul_comm γ β_d m, smul_comm ((1 : G₁), d) γ m])

/-- Commutation of `cohomologyLeftDiamondOp` and `cohomologyRightDiamondOp`. -/
theorem cohomologyLeftDiamondOp_comm_rightDiamondOp (R Γ M : Type*) {G₁ G₂ : Type*}
    [CommRing R] [Group Γ] [Group G₁] [Group G₂]
    [AddCommGroup M] [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M]
    [DistribMulAction (G₁ × G₂) M] [SMulCommClass (G₁ × G₂) R M] [SMulCommClass (G₁ × G₂) Γ M]
    (χ : Γ →* Rˣ) (r : ℤ) (α_c : R) (c : G₁) (β_d : R) (d : G₂) :
    (cohomologyLeftDiamondOp R Γ G₂ M χ r α_c c).comp
        (cohomologyRightDiamondOp R Γ G₁ M χ r β_d d) =
      (cohomologyRightDiamondOp R Γ G₁ M χ r β_d d).comp
        (cohomologyLeftDiamondOp R Γ G₂ M χ r α_c c) := by
  ext w
  obtain ⟨z, rfl⟩ := cohomologyMk_surjective R Γ (TateTwisted χ r M) w
  simp only [LinearMap.comp_apply, cohomologyLeftDiamondOp, cohomologyRightDiamondOp,
    mapCohomology_mk]
  refine congrArg (cohomologyMk R Γ (TateTwisted χ r M))
    (EtaleCocycle.ext fun γ ↦ TateTwisted.ext ?_)
  simpa only [mapCocycle_apply, tateTwistedLinearMap_val, LinearMap.comp_apply] using
    LinearMap.congr_fun (leftDiamondSmoothingOp_rightDiamondSmoothingOp_comm R M α_c c β_d d)
      (z γ).val

section SingleLevelChern

variable {R Γ G₁ G₂ K M : Type*} [CommRing R] [Group Γ]
  [AddCommGroup M] [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M]

/-- `R`-linear étale Chern realization homomorphism `K →ₗ[R] EtaleFirstCohomology R Γ (TateTwisted
χ r M)` induced by projecting `c_coc` modulo principal coboundaries. -/
def etaleChernCohomologyHom [AddCommGroup K] [Module R K] (χ : Γ →* Rˣ) (r : ℤ)
    (c_coc : K →ₗ[R] EtaleCocycle R Γ (TateTwisted χ r M)) :
    K →ₗ[R] EtaleFirstCohomology R Γ (TateTwisted χ r M) :=
  (cohomologyMk R Γ (TateTwisted χ r M)).comp c_coc

/-- Unfolding formula for `etaleChernCohomologyHom`. -/
theorem etaleChernCohomologyHom_apply [AddCommGroup K] [Module R K] (χ : Γ →* Rˣ) (r : ℤ)
    (c_coc : K →ₗ[R] EtaleCocycle R Γ (TateTwisted χ r M)) (z : K) :
    etaleChernCohomologyHom χ r c_coc z = cohomologyMk R Γ (TateTwisted χ r M) (c_coc z) := rfl

private lemma cohomologyLeftDiamondOp_chern [Group G₁] [Group G₂]
    [AddCommGroup K] [Module R K] [DistribMulAction (G₁ × G₂) K] [SMulCommClass (G₁ × G₂) R K]
    [DistribMulAction (G₁ × G₂) M] [SMulCommClass (G₁ × G₂) R M] [SMulCommClass (G₁ × G₂) Γ M]
    (χ : Γ →* Rˣ) (r : ℤ) {c_coc : K →ₗ[R] EtaleCocycle R Γ (TateTwisted χ r M)}
    (hc_eq : ∀ (g : G₁ × G₂) (z : K) (γ : Γ), (c_coc (g • z) γ).val = g • (c_coc z γ).val)
    (α_c : R) (c : G₁) (z : K) :
    cohomologyLeftDiamondOp R Γ G₂ M χ r α_c c (etaleChernCohomologyHom χ r c_coc z) =
      etaleChernCohomologyHom χ r c_coc (leftDiamondSmoothingOp R G₂ K α_c c z) := by
  simp only [cohomologyLeftDiamondOp, etaleChernCohomologyHom_apply, mapCohomology_mk]
  refine congrArg (cohomologyMk R Γ (TateTwisted χ r M))
    (EtaleCocycle.ext fun γ ↦ TateTwisted.ext ?_)
  rw [mapCocycle_apply, tateTwistedLinearMap_val, leftDiamondSmoothingOp_apply,
    leftDiamondSmoothingOp_apply, map_sub, map_smul, EtaleCocycle.sub_apply,
    EtaleCocycle.smul_apply]
  change α_c • (c_coc z γ).val - (c, (1 : G₂)) • (c_coc z γ).val =
    α_c • (c_coc z γ).val - (c_coc ((c, (1 : G₂)) • z) γ).val
  rw [hc_eq (c, (1 : G₂)) z γ]

private lemma cohomologyRightDiamondOp_chern [Group G₁] [Group G₂]
    [AddCommGroup K] [Module R K] [DistribMulAction (G₁ × G₂) K] [SMulCommClass (G₁ × G₂) R K]
    [DistribMulAction (G₁ × G₂) M] [SMulCommClass (G₁ × G₂) R M] [SMulCommClass (G₁ × G₂) Γ M]
    (χ : Γ →* Rˣ) (r : ℤ) {c_coc : K →ₗ[R] EtaleCocycle R Γ (TateTwisted χ r M)}
    (hc_eq : ∀ (g : G₁ × G₂) (z : K) (γ : Γ), (c_coc (g • z) γ).val = g • (c_coc z γ).val)
    (β_d : R) (d : G₂) (z : K) :
    cohomologyRightDiamondOp R Γ G₁ M χ r β_d d (etaleChernCohomologyHom χ r c_coc z) =
      etaleChernCohomologyHom χ r c_coc (rightDiamondSmoothingOp R G₁ K β_d d z) := by
  simp only [cohomologyRightDiamondOp, etaleChernCohomologyHom_apply, mapCohomology_mk]
  refine congrArg (cohomologyMk R Γ (TateTwisted χ r M))
    (EtaleCocycle.ext fun γ ↦ TateTwisted.ext ?_)
  rw [mapCocycle_apply, tateTwistedLinearMap_val, rightDiamondSmoothingOp_apply,
    rightDiamondSmoothingOp_apply, map_sub, map_smul, EtaleCocycle.sub_apply,
    EtaleCocycle.smul_apply]
  change β_d • (c_coc z γ).val - ((1 : G₁), d) • (c_coc z γ).val =
    β_d • (c_coc z γ).val - (c_coc (((1 : G₁), d) • z) γ).val
  rw [hc_eq ((1 : G₁), d) z γ]

/-- **Cohomological `(c, d)`-Beilinson--Siegel Cancellation Theorem**: under `(G₁ × G₂)`-equivariant
Chern cocycle realization, `smoothedSiegelPair` satisfies `(c, d) ↔ (c', d')` symmetry in `H^1`. -/
theorem etaleChernCohomology_smoothedSiegelPair_cancellation {M₁ M₂ : Type*}
    [CommGroup G₁] [CommGroup G₂]
    [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁] [SMulCommClass G₁ R M₁]
    [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂] [SMulCommClass G₂ R M₂]
    [AddCommGroup K] [Module R K] [DistribMulAction (G₁ × G₂) K] [SMulCommClass (G₁ × G₂) R K]
    [DistribMulAction (G₁ × G₂) M] [SMulCommClass (G₁ × G₂) R M] [SMulCommClass (G₁ × G₂) Γ M]
    (χ : Γ →* Rˣ) (r : ℤ) {c_coc : K →ₗ[R] EtaleCocycle R Γ (TateTwisted χ r M)}
    (hc_eq : ∀ (g : G₁ × G₂) (z : K) (γ : Γ), (c_coc (g • z) γ).val = g • (c_coc z γ).val)
    {B : M₁ →ₗ[R] M₂ →ₗ[R] K} (hB : IsDiamondEquivariantSymbol G₁ G₂ B)
    (c c' : G₁) (α_c α_c' : R) (d d' : G₂) (β_d β_d' : R) (x : M₁) (y : M₂) :
    cohomologyLeftDiamondOp R Γ G₂ M χ r α_c' c'
        (cohomologyRightDiamondOp R Γ G₁ M χ r β_d' d'
          (etaleChernCohomologyHom χ r c_coc (smoothedSiegelPair B c α_c d β_d x y))) =
      cohomologyLeftDiamondOp R Γ G₂ M χ r α_c c
        (cohomologyRightDiamondOp R Γ G₁ M χ r β_d d
          (etaleChernCohomologyHom χ r c_coc (smoothedSiegelPair B c' α_c' d' β_d' x y))) := by
  rw [cohomologyRightDiamondOp_chern χ r hc_eq, cohomologyLeftDiamondOp_chern χ r hc_eq,
    cohomologyRightDiamondOp_chern χ r hc_eq, cohomologyLeftDiamondOp_chern χ r hc_eq,
    smoothedSiegelPair_comm_cancellation hB]

/-- **Soulé Twist-Shifting Compatibility & Sah Central Annihilation on Étale Chern Classes**. -/
theorem soule_twist_and_sah_chern_compatibility [Group G₁] [Group G₂]
    [AddCommGroup K] [Module R K]
    [DistribMulAction (G₁ × G₂) M] [SMulCommClass (G₁ × G₂) R M] [SMulCommClass (G₁ × G₂) Γ M]
    (χ : Γ →* Rˣ) (r : ℤ) (c_untw : K →ₗ[R] EtaleCocycle R Γ M)
    (c_coc : K →ₗ[R] EtaleCocycle R Γ (TateTwisted χ r M)) (α_c : R) (c : G₁) (z : K) :
    souleKerCohomologyEquiv χ r M (souleRestrictedTwistMap χ r M (cohomologyMk R Γ M (c_untw z))) =
      subgroupResCohomology R χ.ker M (cohomologyMk R Γ M (c_untw z)) ∧
    (souleKerCohomologyEquiv χ r M).toLinearMap.comp
        (mapCohomology R χ.ker (tateTwistedLinearMap χ r (leftDiamondSmoothingOp R G₂ M α_c c))
          (fun h x ↦ tateTwistedLinearMap_smul χ r _
            (fun γ m ↦ by
              rw [leftDiamondSmoothingOp_apply, leftDiamondSmoothingOp_apply, smul_sub,
                smul_comm γ α_c m, smul_comm (c, (1 : G₂)) γ m])
            (h : Γ) x)) =
      (mapCohomology R χ.ker (leftDiamondSmoothingOp R G₂ M α_c c)
          (fun h m ↦ by
            change leftDiamondSmoothingOp R G₂ M α_c c ((h : Γ) • m) =
              (h : Γ) • leftDiamondSmoothingOp R G₂ M α_c c m
            rw [leftDiamondSmoothingOp_apply, leftDiamondSmoothingOp_apply, smul_sub,
              smul_comm (h : Γ) α_c m, smul_comm (c, (1 : G₂)) (h : Γ) m])).comp
        (souleKerCohomologyEquiv χ r M).toLinearMap ∧
    ∀ {γ₀ : Γ} (_hcent : ∀ γ : Γ, γ₀ * γ = γ * γ₀) {u : R} (_hu : ∀ m : M, γ₀ • m = u • m),
      ((((χ γ₀) ^ r : Rˣ) : R) * u - 1) • etaleChernCohomologyHom χ r c_coc z = 0 ∧
        (IsUnit ((((χ γ₀) ^ r : Rˣ) : R) * u - 1) → etaleChernCohomologyHom χ r c_coc z = 0) := by
  refine ⟨LinearEquiv.apply_symm_apply (souleKerCohomologyEquiv χ r M) _, ?_,
    fun {γ₀} hcent {u} hu ↦ ?_⟩
  · ext w
    obtain ⟨ζ, rfl⟩ := cohomologyMk_surjective R χ.ker (TateTwisted χ r M) w
    rfl
  · have hact : ∀ x : TateTwisted χ r M, γ₀ • x = ((((χ γ₀) ^ r : Rˣ) : R) * u) • x := fun x ↦ by
      refine TateTwisted.ext ?_
      change (((χ γ₀) ^ r : Rˣ) : R) • (γ₀ • x.val) = ((((χ γ₀) ^ r : Rˣ) : R) * u) • x.val
      rw [hu x.val, smul_smul]
    refine ⟨sah_scalar_annihilator hcent hact (etaleChernCohomologyHom χ r c_coc z), fun hunit ↦ ?_⟩
    have hsub := sah_subsingleton_of_isUnit hcent hact hunit
    exact Subsingleton.elim _ 0

end SingleLevelChern

section TowerChernRealization

variable {R : Type*} [CommRing R]
  {K Γ M : ℕ → Type*} [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]
  [∀ n, Group (Γ n)] [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  [∀ n, DistribMulAction (Γ n) (M n)] [∀ n, SMulCommClass (Γ n) R (M n)]

/-- Level-`n` `R`-linear Chern realization homomorphism sending `normCompatibleSubmodule R K N_step`
into `EtaleFirstCohomology R (Γ n) (TateTwisted (χ n) r (M n))`. -/
def towerChernLevelHom (N_step : ∀ n : ℕ, K (n + 1) →ₗ[R] K n)
    (χ : ∀ n : ℕ, Γ n →* Rˣ) (r : ℤ)
    (c_lvl : ∀ n : ℕ, K n →ₗ[R] EtaleCocycle R (Γ n) (TateTwisted (χ n) r (M n))) (n : ℕ) :
    normCompatibleSubmodule R K N_step →ₗ[R]
      EtaleFirstCohomology R (Γ n) (TateTwisted (χ n) r (M n)) :=
  (etaleChernCohomologyHom (χ n) r (c_lvl n)).comp (normLimitProj R K N_step n)

/-- Projective-limit `R`-linear Chern realization mapping norm-compatible Siegel--Steinberg symbol
sequences into norm-compatible Tate-twisted étale cohomology towers. -/
def towerChernLimitHom (N_step : ∀ n : ℕ, K (n + 1) →ₗ[R] K n)
    (χ : ∀ n : ℕ, Γ n →* Rˣ) (r : ℤ)
    (c_lvl : ∀ n : ℕ, K n →ₗ[R] EtaleCocycle R (Γ n) (TateTwisted (χ n) r (M n)))
    (cor : ∀ n : ℕ, EtaleFirstCohomology R (Γ (n + 1)) (TateTwisted (χ (n + 1)) r (M (n + 1))) →ₗ[R]
      EtaleFirstCohomology R (Γ n) (TateTwisted (χ n) r (M n)))
    (hcor : ∀ n : ℕ, (cor n).comp (etaleChernCohomologyHom (χ (n + 1)) r (c_lvl (n + 1))) =
      (etaleChernCohomologyHom (χ n) r (c_lvl n)).comp (N_step n)) :
    normCompatibleSubmodule R K N_step →ₗ[R]
      normCompatibleSubmodule R
        (fun n ↦ EtaleFirstCohomology R (Γ n) (TateTwisted (χ n) r (M n))) cor where
  toFun z := ⟨fun n ↦ towerChernLevelHom N_step χ r c_lvl n z, fun n ↦ by
    have hc := LinearMap.congr_fun (hcor n) (z.1 (n + 1))
    simp only [LinearMap.comp_apply] at hc
    change cor n (etaleChernCohomologyHom (χ (n + 1)) r (c_lvl (n + 1)) (z.1 (n + 1))) =
      etaleChernCohomologyHom (χ n) r (c_lvl n) (z.1 n)
    rw [hc, z.2 n]⟩
  map_add' z₁ z₂ :=
    Subtype.ext (funext fun n ↦ map_add (towerChernLevelHom N_step χ r c_lvl n) z₁ z₂)
  map_smul' a z :=
    Subtype.ext (funext fun n ↦ map_smul (towerChernLevelHom N_step χ r c_lvl n) a z)

/-- Multi-step corestriction compatibility of `towerChernLevelHom` and `towerChernLimitHom`. -/
theorem iteratedNormAdd_towerChernLevelHom (N_step : ∀ n : ℕ, K (n + 1) →ₗ[R] K n)
    (χ : ∀ n : ℕ, Γ n →* Rˣ) (r : ℤ)
    (c_lvl : ∀ n : ℕ, K n →ₗ[R] EtaleCocycle R (Γ n) (TateTwisted (χ n) r (M n)))
    (cor : ∀ n : ℕ, EtaleFirstCohomology R (Γ (n + 1)) (TateTwisted (χ (n + 1)) r (M (n + 1))) →ₗ[R]
      EtaleFirstCohomology R (Γ n) (TateTwisted (χ n) r (M n)))
    (hcor : ∀ n : ℕ, (cor n).comp (etaleChernCohomologyHom (χ (n + 1)) r (c_lvl (n + 1))) =
      (etaleChernCohomologyHom (χ n) r (c_lvl n)).comp (N_step n))
    (z : normCompatibleSubmodule R K N_step) (m d : ℕ) :
    (towerChernLimitHom N_step χ r c_lvl cor hcor z).1 m =
        towerChernLevelHom N_step χ r c_lvl m z ∧
      iteratedNormAdd (K := fun n ↦ EtaleFirstCohomology R (Γ n) (TateTwisted (χ n) r (M n)))
          cor m d (towerChernLevelHom N_step χ r c_lvl (m + d) z) =
        towerChernLevelHom N_step χ r c_lvl m z :=
  ⟨rfl, iteratedNormAdd_eq_of_mem_normCompatibleSubmodule
    (towerChernLimitHom N_step χ r c_lvl cor hcor z).2 m d⟩

end TowerChernRealization

/-- `R`-linear transition homomorphism `IwasawaQuotLayer R p n →ₗ[R] IwasawaQuotLayer R p m`
(`m ≤ n`) induced by `layerTransition`. -/
noncomputable def layerTransitionLinear (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (h : m ≤ n) : IwasawaQuotLayer R p n →ₗ[R] IwasawaQuotLayer R p m where
  toFun := layerTransition R p h
  map_add' := map_add (layerTransition R p h)
  map_smul' r x := by
    obtain ⟨f, rfl⟩ := layerMk_surjective R p n x
    change layerTransition R p h (layerMk R p n (r • f)) = r • layerMk R p m f
    rw [layerTransition_mk]
    rfl

/-- Step transition `R`-linear map `IwasawaQuotLayer R p (n + 1) →ₗ[R] IwasawaQuotLayer R p n`. -/
noncomputable def iwasawaLayerStep (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IwasawaQuotLayer R p (n + 1) →ₗ[R] IwasawaQuotLayer R p n :=
  layerTransitionLinear R p (Nat.le_succ n)

/-- Iterating `iwasawaLayerStep R p` over `d` steps coincides with `layerTransitionLinear`. -/
theorem iteratedNormAdd_iwasawaLayerStep (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    (m d : ℕ) :
    iteratedNormAdd (K := IwasawaQuotLayer R p) (iwasawaLayerStep R p) m d =
      layerTransitionLinear R p (Nat.le_add_right m d) := by
  induction d with
  | zero =>
    refine LinearMap.ext fun x ↦ ?_
    change x = layerTransition R p (le_refl m) x
    rw [layerTransition_self]
    rfl
  | succ k ih =>
    refine LinearMap.ext fun x ↦ ?_
    rw [iteratedNormAdd_succ, LinearMap.comp_apply, ih]
    change layerTransition R p (Nat.le_add_right m k)
        (layerTransition R p (Nat.le_succ (m + k)) x) =
      layerTransition R p (Nat.le_add_right m (k + 1)) x
    exact RingHom.congr_fun
      (layerTransition_comp R p (Nat.le_add_right m k) (Nat.le_succ (m + k))) x

/-- Level-`n` Iwasawa quotient-layer realization mapping `normCompatibleSubmodule` into
`IwasawaQuotLayer R p n`. -/
noncomputable def towerIwasawaLayerHom {R : Type*} [CommRing R] (p : ℕ)
    {K : ℕ → Type*} [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]
    (N_step : ∀ n : ℕ, K (n + 1) →ₗ[R] K n)
    (Φ : ∀ n : ℕ, K n →ₗ[R] IwasawaQuotLayer R p n) (n : ℕ) :
    normCompatibleSubmodule R K N_step →ₗ[R] IwasawaQuotLayer R p n :=
  (Φ n).comp (normLimitProj R K N_step n)

/-- Projective-limit Iwasawa quotient-layer realization into `normCompatibleSubmodule` of
`IwasawaQuotLayer R p`. -/
noncomputable def towerIwasawaLimitHom {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    {K : ℕ → Type*} [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]
    (N_step : ∀ n : ℕ, K (n + 1) →ₗ[R] K n)
    (Φ : ∀ n : ℕ, K n →ₗ[R] IwasawaQuotLayer R p n)
    (hΦ : ∀ n : ℕ, (iwasawaLayerStep R p n).comp (Φ (n + 1)) = (Φ n).comp (N_step n)) :
    normCompatibleSubmodule R K N_step →ₗ[R]
      normCompatibleSubmodule R (IwasawaQuotLayer R p) (iwasawaLayerStep R p) where
  toFun z := ⟨fun n ↦ towerIwasawaLayerHom p N_step Φ n z, fun n ↦ by
    have hc := LinearMap.congr_fun (hΦ n) (z.1 (n + 1))
    simp only [LinearMap.comp_apply] at hc
    change iwasawaLayerStep R p n (Φ (n + 1) (z.1 (n + 1))) = Φ n (z.1 n)
    rw [hc, z.2 n]⟩
  map_add' z₁ z₂ := Subtype.ext (funext fun n ↦ map_add (towerIwasawaLayerHom p N_step Φ n) z₁ z₂)
  map_smul' a z := Subtype.ext (funext fun n ↦ map_smul (towerIwasawaLayerHom p N_step Φ n) a z)

/-- Multi-level `layerTransition`, `layerAugmentation`, and `layerNormMul` laws for
`towerIwasawaLayerHom`. -/
theorem towerIwasawa_transition_and_normMul_laws {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    {K : ℕ → Type*} [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]
    (N_step : ∀ n : ℕ, K (n + 1) →ₗ[R] K n)
    (Φ : ∀ n : ℕ, K n →ₗ[R] IwasawaQuotLayer R p n)
    (hΦ : ∀ n : ℕ, (iwasawaLayerStep R p n).comp (Φ (n + 1)) = (Φ n).comp (N_step n))
    (z : normCompatibleSubmodule R K N_step) {m n : ℕ} (hmn : m ≤ n) :
    layerTransition R p hmn (towerIwasawaLayerHom p N_step Φ n z) =
        towerIwasawaLayerHom p N_step Φ m z ∧
      layerAugmentation R p n (towerIwasawaLayerHom p N_step Φ n z) =
        layerAugmentation R p 0 (towerIwasawaLayerHom p N_step Φ 0 z) ∧
      layerAugmentation R p m
          (layerTransition R p hmn (layerNormMul R p hmn (towerIwasawaLayerHom p N_step Φ m z))) =
        (p : R) ^ (n - m) * layerAugmentation R p 0 (towerIwasawaLayerHom p N_step Φ 0 z) := by
  have hmem := (towerIwasawaLimitHom p N_step Φ hΦ z).2
  have htrans : ∀ {a b : ℕ} (hab : a ≤ b),
      layerTransition R p hab (towerIwasawaLayerHom p N_step Φ b z) =
        towerIwasawaLayerHom p N_step Φ a z := fun {a b} hab ↦ by
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_of_le hab).symm⟩
    have hit := iteratedNormAdd_eq_of_mem_normCompatibleSubmodule
      (K := IwasawaQuotLayer R p) hmem a d
    rw [iteratedNormAdd_iwasawaLayerStep] at hit
    exact hit
  have haug : ∀ k : ℕ, layerAugmentation R p k (towerIwasawaLayerHom p N_step Φ k z) =
      layerAugmentation R p 0 (towerIwasawaLayerHom p N_step Φ 0 z) := fun k ↦ by
    rw [← htrans (Nat.zero_le k)]
    exact (RingHom.congr_fun (layerAugmentation_comp_transition R p (Nat.zero_le k)) _).symm
  refine ⟨htrans hmn, haug n, ?_⟩
  rw [layerAugmentation_transition_normMul R p hmn, haug m]

/-- Cyclotomic specialization ring homomorphism `IwasawaQuotLayer A p n →+* A` sending
`layerMk A p n f` to `f.eval (ζ - 1)` whenever `ζ ^ (p ^ n) = 1`. -/
noncomputable def iwasawaCyclotomicEvalHom (p : ℕ) {A : Type*} [CommRing A] (n : ℕ)
    {ζ : A} (hζ : ζ ^ (p ^ n) = 1) : IwasawaQuotLayer A p n →+* A :=
  Ideal.Quotient.lift (Ideal.span {Iwasawa.omegaPoly p A n}) (Polynomial.evalRingHom (ζ - 1))
    (fun f hf ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      change (Iwasawa.omegaPoly p A n * q).eval (ζ - 1) = 0
      rw [Polynomial.eval_mul, eval_sub_one_omegaPoly_eq_zero_of_pow_eq_one p n hζ, zero_mul])

/-- Evaluating `iwasawaCyclotomicEvalHom` on `layerMk A p n f` yields `f.eval (ζ - 1)`. -/
@[scoped simp]
theorem iwasawaCyclotomicEvalHom_mk (p : ℕ) {A : Type*} [CommRing A] (n : ℕ)
    {ζ : A} (hζ : ζ ^ (p ^ n) = 1) (f : A[X]) :
    iwasawaCyclotomicEvalHom p n hζ (layerMk A p n f) = f.eval (ζ - 1) := rfl

/-- Cyclotomic geometric-sum specialization and primitive-root annihilation of `layerNormMul`
under `iwasawaCyclotomicEvalHom`. -/
theorem iwasawaCyclotomicEvalHom_layerNormMul_laws (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    (k d : ℕ) (f : A[X]) :
    (∀ {ζ : A} (hζ : ζ ^ (p ^ (k + d)) = 1),
      iwasawaCyclotomicEvalHom p (k + d) hζ
          (layerNormMul A p (Nat.le_add_right k d) (layerMk A p k f)) =
        cyclotomicGeomSum ζ (p ^ d) (p ^ k) * f.eval (ζ - 1)) ∧
    (∀ [IsDomain A] {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (k + (d + 1))))
        (x : IwasawaQuotLayer A p k),
      iwasawaCyclotomicEvalHom p (k + (d + 1)) hζ.pow_eq_one
          (layerNormMul A p (Nat.le_add_right k (d + 1)) x) = 0) := by
  refine ⟨fun {ζ} hζ ↦ ?_, fun {hdom} {ζ} hζ x ↦ ?_⟩
  · rw [layerNormMul_mk, iwasawaCyclotomicEvalHom_mk, Polynomial.eval_mul]
    have hev := eval_pow_sub_one_nuPoly_eq_cyclotomicGeomSum p k d ζ 1
    rw [pow_one, one_mul] at hev
    rw [hev]
  · obtain ⟨g, rfl⟩ := layerMk_surjective A p k x
    rw [layerNormMul_mk, iwasawaCyclotomicEvalHom_mk, Polynomial.eval_mul,
      eval_sub_one_nuPoly_eq_zero_of_isPrimitiveRoot p k d hζ, zero_mul]

end EtaleChernSouleAndIwasawaLayers

/-! ### 4. Concrete Non-Isomorphic Examples -/

section ConcreteProducers

/-- Canonical diamond generator `2 mod 5` in `(ZMod 5)ˣ` with inverse `3 mod 5`. -/
def unitTwoFive : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- Canonical diamond generator `3 mod 7` in `(ZMod 7)ˣ` with inverse `5 mod 7`. -/
def unitThreeSeven : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

private lemma modFiveSevenSmoothedBase_coord_two_three (R : Type*) [CommRing R] :
    modFiveSevenBasisEquiv R (modFiveSevenSmoothedBase R) (unitTwoFive, unitThreeSeven) = 1 := by
  let B := tensorSymbolBilin R (SiegelUnitModule R (ZMod 5)ˣ) (SiegelUnitModule R (ZMod 7)ˣ)
  have hpure : ∀ (g₁ : (ZMod 5)ˣ) (g₂ : (ZMod 7)ˣ),
      modFiveSevenBasisEquiv R (B (siegelUnitSingle R g₁ 1) (siegelUnitSingle R g₂ 1)) =
        Finsupp.single (g₁, g₂) 1 := fun g₁ g₂ ↦ by
    have hb : B (siegelUnitSingle R g₁ 1) (siegelUnitSingle R g₂ 1) =
        modFiveSevenBasis R (g₁, g₂) := by
      simp [B, modFiveSevenBasis, Module.Basis.map_apply, Module.Basis.tensorProduct_apply,
        siegelUnitSingle, siegelUnitLinearEquiv, tensorSymbolLinearEquiv, tensorSymbolBilin_apply]
    rw [hb, modFiveSevenBasisEquiv, Module.Basis.repr_self]
  have hc_act : unitTwoFive • siegelUnitSingle R (1 : (ZMod 5)ˣ) 1 =
      siegelUnitSingle R unitTwoFive 1 := by
    apply SiegelUnitModule.ext
    change Finsupp.mapDomain (unitTwoFive * ·) (Finsupp.single 1 1) = Finsupp.single unitTwoFive 1
    rw [Finsupp.mapDomain_single, mul_one]
  have hd_act : unitThreeSeven • siegelUnitSingle R (1 : (ZMod 7)ˣ) 1 =
      siegelUnitSingle R unitThreeSeven 1 := by
    apply SiegelUnitModule.ext
    change Finsupp.mapDomain (unitThreeSeven * ·) (Finsupp.single 1 1) =
      Finsupp.single unitThreeSeven 1
    rw [Finsupp.mapDomain_single, mul_one]
  have hexp : modFiveSevenSmoothedBase R =
      ((9 : R) * (4 : R)) • B (siegelUnitSingle R 1 1) (siegelUnitSingle R 1 1) -
        (4 : R) • B (siegelUnitSingle R 1 1) (siegelUnitSingle R unitThreeSeven 1) -
        (9 : R) • B (siegelUnitSingle R unitTwoFive 1) (siegelUnitSingle R 1 1) +
        B (siegelUnitSingle R unitTwoFive 1) (siegelUnitSingle R unitThreeSeven 1) := by
    change B ((4 : R) • siegelUnitSingle R 1 1 - unitTwoFive • siegelUnitSingle R 1 1)
      ((9 : R) • siegelUnitSingle R 1 1 - unitThreeSeven • siegelUnitSingle R 1 1) = _
    rw [hc_act, hd_act]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_smul]
    abel
  have hne11 : ((unitTwoFive, unitThreeSeven) : (ZMod 5)ˣ × (ZMod 7)ˣ) ≠ (1, 1) := by decide
  have hne1d : ((unitTwoFive, unitThreeSeven) : (ZMod 5)ˣ × (ZMod 7)ˣ) ≠
      (1, unitThreeSeven) := by decide
  have hnec1 : ((unitTwoFive, unitThreeSeven) : (ZMod 5)ˣ × (ZMod 7)ˣ) ≠
      (unitTwoFive, 1) := by decide
  rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, hpure, hpure, hpure, hpure]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finsupp.single_eq_of_ne hne11, Finsupp.single_eq_of_ne hne1d,
    Finsupp.single_eq_of_ne hnec1, Finsupp.single_eq_same]
  ring

/-- `ℤ`-linear realization homomorphism sending `ModFiveSevenSymbolModule ℤ` into
`TauCeti.MilnorKGroup ℚ 2` along coordinate `(unitTwoFive, unitThreeSeven)` times `{5, 2}`. -/
noncomputable def modFiveSevenToMilnorK2 :
    ModFiveSevenSymbolModule ℤ →ₗ[ℤ] TauCeti.MilnorKGroup ℚ 2 where
  toFun w := (modFiveSevenBasisEquiv ℤ w (unitTwoFive, unitThreeSeven)) •
    TauCeti.milnorSymbolTwo ℚ fiveRatUnit twoRatUnit
  map_add' w₁ w₂ := by rw [map_add, Finsupp.add_apply, add_smul]
  map_smul' r w := by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]

/-- Explicit `ZMod 9`-linear étale Chern cocycle map from `ModFiveSevenSymbolModule (ZMod 9)` into
`EtaleCocycle (ZMod 9) (ZMod 9)ˣ ZModNineUntwisted` via `zmodNineLogCocycle`. -/
noncomputable def modFiveSevenModNineCocycleHom :
    ModFiveSevenSymbolModule (ZMod 9) →ₗ[ZMod 9]
      EtaleCocycle (ZMod 9) (ZMod 9)ˣ ZModNineUntwisted where
  toFun w := (modFiveSevenBasisEquiv (ZMod 9) w (unitTwoFive, unitThreeSeven)) • zmodNineLogCocycle
  map_add' w₁ w₂ := by rw [map_add, Finsupp.add_apply, add_smul]
  map_smul' r w := by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]

/-- Level-`n` `ℚ`-linear realization from `normCompatibleSubmodule` of `ModFiveSevenSymbolModule ℚ`
into `IwasawaQuotLayer ℚ 3 n` via level-`0` coordinate `(unitTwoFive, unitThreeSeven)`. -/
noncomputable def modFiveSevenTowerIwasawaHom (n : ℕ) :
    normCompatibleSubmodule ℚ (fun _ ↦ ModFiveSevenSymbolModule ℚ) modFiveSevenNormStep →ₗ[ℚ]
      IwasawaQuotLayer ℚ 3 n where
  toFun z := layerMk ℚ 3 n
    (Polynomial.C (modFiveSevenBasisEquiv ℚ (z.1 0) (unitTwoFive, unitThreeSeven)))
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂).1 0 = z₁.1 0 + z₂.1 0 from rfl, map_add, Finsupp.add_apply,
      Polynomial.C_add, map_add]
  map_smul' r z := by
    change layerMk ℚ 3 n (Polynomial.C _) = r • layerMk ℚ 3 n (Polynomial.C _)
    rw [show (r • z).1 0 = r • z.1 0 from rfl, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hsmulC : Polynomial.C
        (r * modFiveSevenBasisEquiv ℚ (z.1 0) (unitTwoFive, unitThreeSeven)) =
        r • Polynomial.C (modFiveSevenBasisEquiv ℚ (z.1 0) (unitTwoFive, unitThreeSeven)) := by
      rw [Polynomial.smul_C, smul_eq_mul]
    rw [hsmulC]
    rfl

/-- **Concrete Producer 1 (Rank-`24` Modular `(5, 7)` / Level-`5` Arithmetic Realization)**:
Concrete verification combining `PrimCuspVec 5`, `integralSiegelQUnitC7N5`, `(5, 3, 7)` distribution
invariance, `ModFiveSevenSymbolModule`, `{5, 2} ≠ 0`, `(ZMod 9)ˣ` Soulé cohomology, and `p = 3`
Iwasawa layers. -/
theorem modular_five_seven_siegelTower_example :
    (Fintype.card (PrimCuspVec 5) = 24 ∧ concreteSmoothedFive ∈ degZeroCuspDivisor 5 ℤ ∧
      concreteSmoothedFive ≠ 0) ∧
    (integralSiegelQUnitC7N5.ord = katoSiegelQValInt 7 (1 : ZMod 5) ∧
      PowerSeries.constantCoeff (eisensteinQSeries integralSiegelQUnitC7N5) = 1 ∧
      PowerSeries.coeff 1 (eisensteinQSeries integralSiegelQUnitC7N5) = -49 ∧
      PowerSeries.coeff 2 (eisensteinQSeries integralSiegelQUnitC7N5) = -47 ∧
      IsDistributionStep 5 3
        (fun b : ZMod (5 * 3) ↦ (smoothedSiegelQUnit ℤ 7 (5 * 3) b.val).ord)
        (fun a : ZMod 5 ↦ (smoothedSiegelQUnit ℤ 7 5 a.val).ord)) ∧
    (Fintype.card ((ZMod 5)ˣ × (ZMod 7)ˣ) = 24 ∧
      modFiveSevenToMilnorK2 (modFiveSevenSmoothedBase ℤ) =
        TauCeti.milnorSymbolTwo ℚ fiveRatUnit twoRatUnit ∧
      modFiveSevenToMilnorK2 (modFiveSevenSmoothedBase ℤ) ≠ 0) ∧
    (etaleChernCohomologyHom (MonoidHom.id (ZMod 9)ˣ) (-1) modFiveSevenModNineCocycleHom
        (modFiveSevenSmoothedBase (ZMod 9)) ≠ 0 ∧
      ∀ j : ℤ, souleRestrictedTwistMap teichmullerModNine j ZModNineUntwisted
        (etaleChernCohomologyHom (MonoidHom.id (ZMod 9)ˣ) (-1) modFiveSevenModNineCocycleHom
          (modFiveSevenSmoothedBase (ZMod 9))) ≠ 0) ∧
    ∀ n : ℕ,
      let z_lim : normCompatibleSubmodule ℚ (fun _ ↦ ModFiveSevenSymbolModule ℚ)
          modFiveSevenNormStep :=
        ⟨ordinaryStabilizedSeq (Units.mk0 (3 : ℚ) (by norm_num)) modFiveSevenTowerSeq,
          modFiveSeven_stabilized_mem_normCompatibleSubmodule⟩
      layerAugmentation ℚ 3 n (modFiveSevenTowerIwasawaHom n z_lim) = 1 ∧
        @layerTransition ℚ _ 3 ⟨by decide⟩ n (n + 1) (Nat.le_succ n)
          (modFiveSevenTowerIwasawaHom (n + 1) z_lim) = modFiveSevenTowerIwasawaHom n z_lim := by
  have hmilnor : modFiveSevenToMilnorK2 (modFiveSevenSmoothedBase ℤ) =
      TauCeti.milnorSymbolTwo ℚ fiveRatUnit twoRatUnit := by
    dsimp [modFiveSevenToMilnorK2]
    rw [modFiveSevenSmoothedBase_coord_two_three ℤ, one_smul]
  have hchern9 : etaleChernCohomologyHom (MonoidHom.id (ZMod 9)ˣ) (-1) modFiveSevenModNineCocycleHom
      (modFiveSevenSmoothedBase (ZMod 9)) = zmodNineLogClass := by
    rw [etaleChernCohomologyHom_apply]
    dsimp [modFiveSevenModNineCocycleHom]
    rw [modFiveSevenSmoothedBase_coord_two_three (ZMod 9), one_smul]
    rfl
  refine ⟨⟨card_primCuspVec_five, concreteSmoothedFive_mem.1, concreteSmoothedFive_mem.2⟩,
    ⟨ord_smoothedSiegelQUnit_eq_katoSiegelQValInt ℤ (by decide) (1 : ZMod 5),
      constantCoeff_eisenstein_integralSiegelQUnitC7N5,
      coeff_one_eisenstein_integralSiegelQUnitC7N5,
      coeff_two_eisenstein_integralSiegelQUnitC7N5,
      (isDistributionStep_ord_and_eisenstein_smoothedSiegelQUnit ℤ 5 3
        (by decide) (by decide)).1⟩,
    ⟨card_modFiveSeven_index_eq_twenty_four.1, hmilnor,
      hmilnor.symm ▸ milnorSymbolTwo_five_two_ne_zero⟩,
    ⟨hchern9.symm ▸ zmodNineLogClass_ne_zero, fun j ↦ ?_⟩, fun n ↦ ?_⟩
  · rw [hchern9]
    exact zmodNineSouleTwistedClass_ne_zero j
  · intro z_lim
    have hz0 : z_lim.1 0 = modFiveSevenSmoothedBase ℚ := by
      change ordinaryStabilizedSeq _ modFiveSevenTowerSeq 0 = _
      rw [ordinaryStabilizedSeq_zero, modFiveSevenTowerSeq, pow_zero, one_smul, pow_zero, one_smul]
    refine ⟨?_, @layerTransition_mk ℚ _ 3 ⟨by decide⟩ n (n + 1) (Nat.le_succ n) _⟩
    change layerAugmentation ℚ 3 n (layerMk ℚ 3 n
      (Polynomial.C (modFiveSevenBasisEquiv ℚ (z_lim.1 0) (unitTwoFive, unitThreeSeven)))) = 1
    rw [layerAugmentation_mk, Polynomial.eval_C, hz0, modFiveSevenSmoothedBase_coord_two_three ℚ]

/-- Explicit `R`-basis of size `8` on `ModThreeFiveSymbolModule R`. -/
noncomputable def modThreeFiveBasis (R : Type*) [CommRing R] :
    Module.Basis ((ZMod 3)ˣ × (ZMod 5)ˣ) R (ModThreeFiveSymbolModule R) :=
  let b₃ := (Finsupp.basisSingleOne (R := R) (ι := (ZMod 3)ˣ)).map
    (siegelUnitLinearEquiv R (ZMod 3)ˣ).symm
  let b₅ := (Finsupp.basisSingleOne (R := R) (ι := (ZMod 5)ˣ)).map
    (siegelUnitLinearEquiv R (ZMod 5)ˣ).symm
  (b₃.tensorProduct b₅).map
    (tensorSymbolLinearEquiv R (SiegelUnitModule R (ZMod 3)ˣ) (SiegelUnitModule R (ZMod 5)ˣ)).symm

/-- Coordinate equivalence `ModThreeFiveSymbolModule R ≃ₗ[R] (((ZMod 3)ˣ × (ZMod 5)ˣ) →₀ R)`. -/
noncomputable def modThreeFiveBasisEquiv (R : Type*) [CommRing R] :
    ModThreeFiveSymbolModule R ≃ₗ[R] (((ZMod 3)ˣ × (ZMod 5)ˣ) →₀ R) :=
  (modThreeFiveBasis R).repr

private lemma modThreeFiveBasis_one_one (R : Type*) [CommRing R] :
    tensorSymbolBilin R _ _ (siegelUnitSingle R (1 : (ZMod 3)ˣ) 1)
      (siegelUnitSingle R (1 : (ZMod 5)ˣ) 1) = modThreeFiveBasis R (1, 1) := by
  simp [modThreeFiveBasis, Module.Basis.map_apply, Module.Basis.tensorProduct_apply,
    siegelUnitSingle, siegelUnitLinearEquiv, tensorSymbolLinearEquiv, tensorSymbolBilin_apply]

/-- `ℤ`-linear Chern realization mapping `ModThreeFiveSymbolModule ℤ` into twisted cohomology
`EtaleFirstCohomology ℤ (DihedralGroup 3) DihedralSignModule` over non-abelian `DihedralGroup 3`. -/
noncomputable def modThreeFiveDihedralChernHom :
    ModThreeFiveSymbolModule ℤ →ₗ[ℤ]
      EtaleFirstCohomology ℤ (DihedralGroup 3) DihedralSignModule where
  toFun w := (modThreeFiveBasisEquiv ℤ w (1, 1)) • dihedralSignClass
  map_add' w₁ w₂ := by rw [map_add, Finsupp.add_apply, add_smul]
  map_smul' r w := by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]

/-- **Concrete Producer 2 (Degree-`2` Cyclotomic `ℚ(ζ₃)` + Composite `m = 15` + Rank-`8` Tower +
Non-Abelian `DihedralGroup 3` Realization)**. -/
theorem cyclotomic_fifteen_dihedral_chern_example :
    ((Polynomial.cyclotomic 3 ℚ).degree = 2 ∧
      (∀ a : CyclotomicThreeField,
        (∏ j ∈ Finset.range 3, cyclotomicThreeQUnit j a) =
          vpFormalQUnit 3 (cyclotomicThreeQUnit 0 (a ^ 3)) ∧
        (∑ j ∈ Finset.range 3, eisensteinQSeries (cyclotomicThreeQUnit j a)) =
          3 • vpSeries 3 (eisensteinQSeries (cyclotomicThreeQUnit 0 (a ^ 3)))) ∧
      PowerSeries.coeff 1 (eisensteinQSeries (cyclotomicThreeQUnit 1 1)) ≠ 0) ∧
    (IsUnit (1 - zetaFifteenInt) ∧ compositeCircularUnitFifteen ≠ 1 ∧
      compositeCircularUnitFifteen ≠ -1 ∧
      (circularElem zetaFifteenInt 1 * circularElem zetaFifteenInt 11) *
        circularElem (zetaFifteenInt ^ 3) 2 = circularElem (zetaFifteenInt ^ 3) 1) ∧
    (Fintype.card ((ZMod 3)ˣ × (ZMod 5)ˣ) = 8 ∧
      Fintype.card ((ZMod 3)ˣ × (ZMod 5)ˣ) ≠ Fintype.card ((ZMod 5)ˣ × (ZMod 7)ˣ) ∧
      katoStabilizedSeq 0 ((2 : ℚ) • LinearMap.id) 2 (Units.mk0 (5 : ℚ) (by norm_num))
          modThreeFiveKatoTowerSeq ∈
        normCompatibleSubmodule ℚ (fun _ ↦ ModThreeFiveSymbolModule ℚ) (fun _ ↦ LinearMap.id) ∧
      katoStabilizedSeq 0 ((2 : ℚ) • LinearMap.id) 2 (Units.mk0 (5 : ℚ) (by norm_num))
          modThreeFiveKatoTowerSeq 0 ≠ 0) ∧
    (Fintype.card (DihedralGroup 3) = 6 ∧
      DihedralGroup.r (1 : ZMod 3) * DihedralGroup.sr 0 ≠
        DihedralGroup.sr 0 * DihedralGroup.r 1 ∧
      modThreeFiveDihedralChernHom
          (tensorSymbolBilin ℤ _ _ (siegelUnitSingle ℤ (1 : (ZMod 3)ˣ) 1)
            (siegelUnitSingle ℤ (1 : (ZMod 5)ˣ) 1)) = dihedralSignClass ∧
      modThreeFiveDihedralChernHom
          (tensorSymbolBilin ℤ _ _ (siegelUnitSingle ℤ (1 : (ZMod 3)ˣ) 1)
            (siegelUnitSingle ℤ (1 : (ZMod 5)ˣ) 1)) ≠ 0) := by
  have hnorm3 : ∀ a : CyclotomicThreeField,
      (∏ j ∈ Finset.range 3, cyclotomicThreeQUnit j a) =
          vpFormalQUnit 3 (cyclotomicThreeQUnit 0 (a ^ 3)) ∧
        (∑ j ∈ Finset.range 3, eisensteinQSeries (cyclotomicThreeQUnit j a)) =
          3 • vpSeries 3 (eisensteinQSeries (cyclotomicThreeQUnit 0 (a ^ 3))) := fun a ↦ by
    have hp := prod_cyclotomicThreeQUnit_eq_vpFormalQUnit a
    refine ⟨hp, ?_⟩
    rw [← eisensteinQSeries_prod, hp, eisensteinQSeries_vpFormalQUnit]
  have hstab_mem : katoStabilizedSeq 0 ((2 : ℚ) • LinearMap.id) 2
      (Units.mk0 (5 : ℚ) (by norm_num)) modThreeFiveKatoTowerSeq ∈
      normCompatibleSubmodule ℚ (fun _ ↦ ModThreeFiveSymbolModule ℚ) (fun _ ↦ LinearMap.id) :=
    katoStabilizedSeq_mem_normCompatibleSubmodule isKatoZetaTowerSequence_modThreeFiveKatoTowerSeq
      (Units.mk0 (5 : ℚ) (by norm_num)) (fun _ ↦ rfl)
  have hstab_ne0 : katoStabilizedSeq 0 ((2 : ℚ) • LinearMap.id) 2
      (Units.mk0 (5 : ℚ) (by norm_num)) modThreeFiveKatoTowerSeq 0 ≠ 0 := by
    intro hz0
    have h0eq : katoStabilizedSeq 0 ((2 : ℚ) • LinearMap.id) 2
        (Units.mk0 (5 : ℚ) (by norm_num)) modThreeFiveKatoTowerSeq 0 =
        modThreeFiveBasis ℚ (1, 1) := by
      rw [katoStabilizedSeq_zero]
      change ((5 : ℚ)⁻¹) • unramifiedEulerOperator 0 ((2 : ℚ) • LinearMap.id) 2
        (modThreeFiveTowerSeq 0) = _
      simp only [unramifiedEulerOperator_def, LinearMap.add_apply, sub_zero, LinearMap.id_apply,
        LinearMap.smul_apply, modThreeFiveTowerSeq, pow_zero, one_smul]
      rw [modThreeFiveBasis_one_one ℚ, smul_smul]
      have h14 : (1 : ℚ) + ((2 : ℕ) : ℚ) * 2 = 5 := by norm_num
      have hsum5 : modThreeFiveBasis ℚ (1, 1) + (((2 : ℕ) : ℚ) * 2) • modThreeFiveBasis ℚ (1, 1) =
          (5 : ℚ) • modThreeFiveBasis ℚ (1, 1) := by rw [← h14, add_smul, one_smul]
      rw [hsum5, smul_smul]
      norm_num
    rw [h0eq] at hz0
    have hc1 := congrArg (fun w ↦ modThreeFiveBasisEquiv ℚ w (1, 1)) hz0
    rw [modThreeFiveBasisEquiv, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
      Finsupp.zero_apply] at hc1
    exact one_ne_zero hc1
  have hdih : modThreeFiveDihedralChernHom
      (tensorSymbolBilin ℤ _ _ (siegelUnitSingle ℤ (1 : (ZMod 3)ˣ) 1)
        (siegelUnitSingle ℤ (1 : (ZMod 5)ˣ) 1)) = dihedralSignClass := by
    dsimp [modThreeFiveDihedralChernHom]
    rw [modThreeFiveBasis_one_one ℤ, modThreeFiveBasisEquiv, Module.Basis.repr_self,
      Finsupp.single_eq_same, one_smul]
  exact ⟨⟨degree_cyclotomic_three_rat, hnorm3, coeff_one_eisenstein_cyclotomicThreeQUnit_ne_zero⟩,
    ⟨isUnit_one_sub_zetaFifteenInt_and_ne_pm_one.1,
      isUnit_one_sub_zetaFifteenInt_and_ne_pm_one.2.1,
      isUnit_one_sub_zetaFifteenInt_and_ne_pm_one.2.2, unramified_norm_zetaFifteenInt⟩,
    ⟨by decide, by decide, hstab_mem, hstab_ne0⟩,
    ⟨card_dihedralThree, dihedralThree_noncomm, hdih, hdih.symm ▸ dihedralSignClass_ne_zero⟩⟩

end ConcreteProducers

/-! ### 5. Hypothesis-Sharpness Counterexamples -/

section HypothesisSharpness

/-- **Sharpness Theorem A (Simultaneous Failure of `(c, 6) = 1` Integrality & Single-Group
Diagonal Action)** at `c = 2, 3`, `N = 5`, `a = 1 : ZMod 5` and on `ZMod 5`. -/
theorem sharpness_coprime_six_and_diagonal_action_modFive :
    ((((5 : ℚ) / 2) * katoSiegelBernoulli2 2 (1 : ZMod 5)).den = 4 ∧
      ¬ ((60 : ℤ) ∣ siegelSmoothedOrdNum 2 5 1)) ∧
    ((((5 : ℚ) / 2) * katoSiegelBernoulli2 3 (1 : ZMod 5)).den = 3 ∧
      ¬ ((60 : ℤ) ∣ siegelSmoothedOrdNum 3 5 1)) ∧
    (siegelSmoothedOrd 2 5 1 : ℚ) ≠ ((5 : ℚ) / 2) * katoSiegelBernoulli2 2 (1 : ZMod 5) ∧
    ¬ ∃ act : (ZMod 5)ˣ → ZMod 5 → ZMod 5,
      (∀ (g : (ZMod 5)ˣ) (x y : ZMod 5), act g (LinearMap.mul (ZMod 5) (ZMod 5) x y) =
        LinearMap.mul (ZMod 5) (ZMod 5) (g • x) (g • y)) ∧
      (∀ (g : (ZMod 5)ˣ) (x y : ZMod 5), act g (LinearMap.mul (ZMod 5) (ZMod 5) x y) =
        LinearMap.mul (ZMod 5) (ZMod 5) (g • x) y) := by
  refine ⟨⟨sharpness_non_integral_c_eq_two.2.2.2,
      not_sixty_dvd_siegelSmoothedOrdNum_two_and_three.1⟩,
    ⟨sharpness_non_integral_c_eq_three.2.2.2,
      not_sixty_dvd_siegelSmoothedOrdNum_two_and_three.2⟩,
    ?_, no_single_group_action_both_diag_and_left_modFive⟩
  have hord0 : siegelSmoothedOrd 2 5 1 = 0 := by decide
  rw [hord0, sharpness_non_integral_c_eq_two.2.1]
  norm_num

/-- **Sharpness Theorem B (Simultaneous Non-Unit `U_p` Obstructions & Soulé Twist Failure Outside
`χ.ker`)** for `α_p = 0`, `α_p = 5 ∉ ℤˣ`, and `(ZMod 5)ˣ`. -/
theorem sharpness_nonunit_up_and_soule_outside_ker :
    (IsUpTowerSequence (fun _ : ℕ ↦ (0 : ℤ →ₗ[ℤ] ℤ)) (fun _ : ℕ ↦ (0 : ℤ →ₗ[ℤ] ℤ))
        (fun n : ℕ ↦ if n = 0 then (1 : ℤ) else 0) ∧
      ¬ ∃ z_tilde ∈ normCompatibleSubmodule ℤ (fun _ : ℕ ↦ ℤ) (fun _ : ℕ ↦ (0 : ℤ →ₗ[ℤ] ℤ)),
        z_tilde 0 = (1 : ℤ)) ∧
    (IsUpTowerSequence (fun _ : ℕ ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
        (fun _ : ℕ ↦ (5 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (fun n : ℕ ↦ (5 : ℤ) ^ n) ∧
      ¬ ∃ c : ℕ → ℤ, (fun n : ℕ ↦ c n * (5 : ℤ) ^ n) ∈
          normCompatibleSubmodule ℤ (fun _ : ℕ ↦ ℤ) (fun _ : ℕ ↦ LinearMap.id) ∧
        c 0 * (5 : ℤ) ^ 0 = 1) ∧
    souleTwistShiftEquiv (MonoidHom.id (ZMod 5)ˣ) 1 ZModFiveUntwisted
        (EtaleChernCocycle.unitTwoModFive • (⟨⟨1⟩⟩ : ZModFiveTwisted)) ≠
      EtaleChernCocycle.unitTwoModFive • souleTwistShiftEquiv (MonoidHom.id (ZMod 5)ˣ) 1
        ZModFiveUntwisted (⟨⟨1⟩⟩ : ZModFiveTwisted) ∧
    ∀ f : ZModFiveUntwisted →ₗ[ZMod 5] ZModFiveTwisted,
      (∀ (u : (ZMod 5)ˣ) (x : ZModFiveUntwisted), f (u • x) = u • f x) →
        ¬ Function.Injective f := by
  refine ⟨⟨zero_up_eigenvalue_tower_isUpTowerSequence.1,
      zero_up_eigenvalue_obstructs_norm_stabilization rfl one_ne_zero⟩,
    nonunit_five_int_up_obstructs_integral_stabilization,
    ?_, fun f hf ↦ not_injective_equivariant_zmodFive_twist f hf⟩
  intro heq
  have hval : (2 : ZMod 5) * 1 = 1 := congrArg TrivialAction.val heq
  exact absurd hval (by decide)

/-- **Sharpness Theorem C (Simultaneous Non-Coprime Prime Smoothing Failure, Unramified Missing
Euler Factor, and Iwasawa Transition Kernel)** at `c = p = N = 5`, `m = 15`, and `p = 3`. -/
theorem sharpness_noncoprime_prime_and_iwasawa_kernel :
    (¬ IsDistributionStep 5 5 (katoSiegelQValInt 5) (katoSiegelQValInt 5) ∧
      cyclotomicGeomSum zetaFiveRat 5 1 = 0) ∧
    circularElem zetaFifteenInt 1 * circularElem zetaFifteenInt 11 ≠
      circularElem (zetaFifteenInt ^ 3) 1 ∧
    (layerMk ℤ 3 1 Polynomial.X ≠ 0 ∧
      layerTransition ℤ 3 (Nat.zero_le 1) (layerMk ℤ 3 1 Polynomial.X) = 0) ∧
    layerNormMul ℤ 3 (Nat.zero_le 1) 1 ≠ 1 :=
  ⟨⟨not_isDistributionStep_katoSiegelQValInt_five_five_five,
      not_isUnit_cyclotomicGeomSum_zetaFiveRat_five_one.1⟩,
    unramified_partial_prod_zetaFifteenInt_ne_base,
    layerTransition_three_zero_one_not_injective,
    layerNormMul_three_zero_one_one_ne_one⟩

end HypothesisSharpness

end NumberTheory.Iwasawa.AlgebraicSiegelSymbol
