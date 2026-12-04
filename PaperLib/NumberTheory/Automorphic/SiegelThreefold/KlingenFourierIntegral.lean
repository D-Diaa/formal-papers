/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Spinor Hecke Action on Siegel--Klingen $q$-Expansions and Wiles--Hida Congruences

Develops the explicit unramified scalar-weight Andrianov spherical spinor Hecke operator
$T_{\mathrm{spin}, k, \chi}(q)$ on formal genus-$2$ Siegel $q$-expansions, proves its full
$\mathrm{SL}_2(\mathbb{Z})$-equivariance at every prime $q$, proves exact compatibility with the
Klingen ($\Phi_1$) and Siegel ($\Phi_0$) boundary constant-term homomorphisms, derives both Siegel
and Klingen Eisenstein spinor eigenvalues, establishes denominator-cleared integrality and
Wiles--Hida congruence ideal inclusions, proves modulo-$\mathfrak{p}^r$ spinor eigenvalue
congruences for cuspidal eigenforms over any Dedekind domain, and constructs explicit non-vacuity
realizations together with sharpness counterexamples.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion.matAct` and
  `SiegelQExp.IsSL2Invariant`: the right congruence action $T \mapsto M^{\mathsf{T}} T M$ of
  $M_2(\mathbb{Z})$ on $\Lambda_2^+$ and $\mathrm{SL}_2(\mathbb{Z})$-invariance on `SiegelQExp R`.
* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral.gl2HeckeOp`:
  classical unramified $\mathrm{GL}_2$ Hecke operator $T_{\mathrm{GL}_2, k, \chi}(q)$ on
  `PowerSeries R`.
* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral.spinorHeckeOp`:
  explicit unramified scalar-weight Andrianov spherical spinor Hecke operator
  $T_{\mathrm{spin}, k, \chi}(q)$ on `SiegelQExp R`.
* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral`:
  `siegelEisensteinEigenvalue` gives the Siegel Eisenstein spinor eigenvalue
  $(1 + q^{k - 2} \chi_q)(1 + q^{k - 1} \chi_q)$.
* `PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral.hidaCongruenceIdeal`:
  Wiles--Hida congruence ideal $\lambda(\mathrm{Ann}_{\mathbb{T}}(\ker \lambda)) \subseteq
  \mathcal{O}$.

## Main results

* `spinorHeckeOp_isSL2Invariant` and `spinorHeckeOp_swap_diag_eq`: full
  $\mathrm{SL}_2(\mathbb{Z})$-equivariance of $T_{\mathrm{spin}, k, \chi}(q)$ at every prime $q$.
* `phi1_spinorHeckeOp` and `phi0_spinorHeckeOp`: exact Klingen and Siegel boundary compatibility
  $\Phi_1(T_{\mathrm{spin}, k, \chi}(q) F) =
  (1 + q^{k - 2} \chi_q) T_{\mathrm{GL}_2, k, \chi}(q)(\Phi_1 F)$ and
  $\Phi_0(T_{\mathrm{spin}, k, \chi}(q) F) =
  (1 + q^{k - 2} \chi_q)(1 + q^{k - 1} \chi_q) \Phi_0(F)$.
* `spinorEigenvalue_of_regular_phi0` and `spinorEigenvalue_of_klingen_phi1_eigenform`: exact
  Siegel Eisenstein and Klingen Eisenstein spinor eigenvalues.
* `hidaCongruenceIdeal_le_of_cuspidal_congruence` and
  `cuspidal_spinor_eigenvalue_congruence_mod_pow`: Wiles--Hida congruence ideal inclusion and
  modulo-$\mathfrak{p}^r$ cuspidal spinor eigenvalue congruence over any Dedekind domain.
* `exists_congruent_cuspidal_siegel_pair_int`,
  `spinor_congruence_fails_without_regular_constantTerm`, and
  `spinor_congruence_fails_without_primitivity`: non-vacuity and sharpness results.

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin (1987).
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse Math. Grenzgeb.
  (3) **22**, Springer, Berlin (1990).
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin
  (1983).
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan **11**, Iwanami Shoten / Princeton Univ. Press (1971).
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular
  Threefolds*, Lecture Notes in Math. **1968**, Springer, Berlin (2009).
* E. Urban, *Selmer groups and the Eisenstein--Klingen ideal*, Duke Math. J. **106** (2001),
  485--525.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) **141**
  (1995), 443--551.
-/

public section

open scoped BigOperators
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral

/-! ### 1. Matrix Transformations, $\mathrm{SL}_2(\mathbb{Z})$-Action, and Spinor Hecke Operator -/

section HeckeOperators

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Classical $\mathrm{GL}_2$ unramified Hecke operator $T_{\mathrm{GL}_2, k, \chi}(q)$ on formal
genus-$1$ $q$-expansions `PowerSeries R`. -/
@[expose]
noncomputable def gl2HeckeOp (k : ℕ) (χq : R) (q : ℕ) : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun n ↦
    PowerSeries.coeff (q * n) f +
      if q ∣ n then (q : R) ^ (k - 1) * χq * PowerSeries.coeff (n / q) f else 0
  map_add' f g := by
    ext n; simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> ring
  map_smul' c f := by
    ext n; simp only [PowerSeries.coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Coefficient formula for `gl2HeckeOp`. -/
@[simp]
theorem coeff_gl2HeckeOp (k : ℕ) (χq : R) (q : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (gl2HeckeOp k χq q f) =
      PowerSeries.coeff (q * n) f +
        if q ∣ n then (q : R) ^ (k - 1) * χq * PowerSeries.coeff (n / q) f else 0 := by
  change PowerSeries.coeff n (PowerSeries.mk fun m ↦
    PowerSeries.coeff (q * m) f +
      if q ∣ m then (q : R) ^ (k - 1) * χq * PowerSeries.coeff (m / q) f else 0) = _
  exact PowerSeries.coeff_mk n _

/-- Constant term of `gl2HeckeOp k χq q f` is $(1 + q^{k - 1} \chi_q) a(0; f)$. -/
theorem constantCoeff_gl2HeckeOp (k : ℕ) (χq : R) (q : ℕ) (f : PowerSeries R) :
    PowerSeries.constantCoeff (gl2HeckeOp k χq q f) =
      (1 + (q : R) ^ (k - 1) * χq) * PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_gl2HeckeOp]
  simp only [mul_zero, dvd_zero, ↓reduceIte, Nat.zero_div,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  ring

/-- Explicit unramified scalar-weight Andrianov spherical spinor Hecke operator
$T_{\mathrm{spin}, k, \chi}(q)$ on formal genus-$2$ Siegel $q$-expansions `SiegelQExp R` at scalar
Siegel weight $k \ge 2$ and central Nebentypus character value $\chi_q \in R$ (Andrianov 1987,
Thm. 3.3.1; Freitag 1983, Kap. IV). All $q + 1$ coset representatives of
$\mathrm{GL}_2(\mathbb{Z}) \backslash \mathrm{GL}_2(\mathbb{Z})\mathrm{diag}(1, q)
\mathrm{GL}_2(\mathbb{Z})$ carry the common scalar weight $q^{k - 2} \chi_q$, ensuring full
$\mathrm{SL}_2(\mathbb{Z})$-equivariance at every prime $q$. -/
@[expose]
def spinorHeckeOp (k : ℕ) (χq : R) (q : ℕ) : SiegelQExp R →ₗ[R] SiegelQExp R where
  toFun F :=
    if hq : 0 < q then
      ⟨fun T ↦
        F.coeff (scaleMat q T) +
        (q : R) ^ (k - 2) * χq *
          ((if hm : q ∣ T.m then F.coeff (divMMat q T hm) else 0) +
            ∑ c : Fin q,
              (if hc : (q : ℤ) ∣ shearN c.1 T then
                F.coeff (shearDivNMat hq c.1 T hc)
              else 0)) +
        (if hall : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
          (q : R) ^ (2 * k - 3) * χq ^ 2 *
            F.coeff (divAllMat hq T hall.1 hall.2.1 hall.2.2)
        else 0)⟩
    else 0
  map_add' F G := by
    by_cases hq : 0 < q
    · ext T
      simp only [hq, ↓reduceDIte, SiegelQExp.coeff_add]
      have hsum :
          (∑ c : Fin q,
            if hc : (q : ℤ) ∣ shearN c.1 T then
              F.coeff (shearDivNMat hq c.1 T hc) + G.coeff (shearDivNMat hq c.1 T hc)
            else 0) =
          (∑ c : Fin q,
            if hc : (q : ℤ) ∣ shearN c.1 T then F.coeff (shearDivNMat hq c.1 T hc) else 0) +
          (∑ c : Fin q,
            if hc : (q : ℤ) ∣ shearN c.1 T then G.coeff (shearDivNMat hq c.1 T hc) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs <;> simp
      rw [hsum]
      split_ifs <;> ring
    · simp [hq]
  map_smul' a F := by
    by_cases hq : 0 < q
    · ext T
      simp only [hq, ↓reduceDIte, SiegelQExp.coeff_smul, RingHom.id_apply]
      have hsum :
          (∑ c : Fin q,
            if hc : (q : ℤ) ∣ shearN c.1 T then
              a * F.coeff (shearDivNMat hq c.1 T hc)
            else 0) =
          a * ∑ c : Fin q,
            if hc : (q : ℤ) ∣ shearN c.1 T then F.coeff (shearDivNMat hq c.1 T hc) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs <;> ring
      rw [hsum]
      split_ifs <;> ring
    · simp [hq]

/-- Coefficient formula for `spinorHeckeOp` when $0 < q$. -/
theorem coeff_spinorHeckeOp {q : ℕ} (hq : 0 < q) (k : ℕ) (χq : R)
    (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (spinorHeckeOp k χq q F).coeff T =
      F.coeff (scaleMat q T) +
      (q : R) ^ (k - 2) * χq *
        ((if hm : q ∣ T.m then F.coeff (divMMat q T hm) else 0) +
          ∑ c : Fin q,
            (if hc : (q : ℤ) ∣ shearN c.1 T then F.coeff (shearDivNMat hq c.1 T hc) else 0)) +
      (if hall : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
        (q : R) ^ (2 * k - 3) * χq ^ 2 *
          F.coeff (divAllMat hq T hall.1 hall.2.1 hall.2.2)
      else 0) := by
  change (if h : 0 < q then _ else (0 : SiegelQExp R)).coeff T = _
  rw [dite_eq_left hq]

/-- Base change commutes with the unramified scalar-weight spherical spinor Hecke operator. -/
theorem map_spinorHeckeOp (f : R →+* S) (k : ℕ) (χq : R) (q : ℕ) (F : SiegelQExp R) :
    SiegelQExp.map f (spinorHeckeOp k χq q F) =
      spinorHeckeOp k (f χq) q (SiegelQExp.map f F) := by
  by_cases hq : 0 < q
  · ext T
    rw [SiegelQExp.coeff_map, coeff_spinorHeckeOp hq, coeff_spinorHeckeOp hq]
    simp only [map_add, map_mul, map_pow, map_natCast, map_sum, SiegelQExp.coeff_map]
    congr 1
    · congr 1
      congr 1
      congr 1
      · split_ifs <;> simp
      · refine Finset.sum_congr rfl fun c _ ↦ ?_; split_ifs <;> simp
    · split_ifs <;> simp [map_mul, map_pow]
  · ext T
    change f ((if h : 0 < q then _ else (0 : SiegelQExp R)).coeff T) =
      (if h : 0 < q then _ else (0 : SiegelQExp S)).coeff T
    simp [hq]

/-- `spinorHeckeOp` preserves cuspidality (`SiegelQExp.IsCuspidal`). -/
theorem isCuspidal_spinorHeckeOp {q : ℕ} (hq : 0 < q) (k : ℕ) (χq : R)
    {F : SiegelQExp R} (hF : SiegelQExp.IsCuspidal F) :
    SiegelQExp.IsCuspidal (spinorHeckeOp k χq q F) := by
  intro T hT
  have hdisc0 : T.disc4 = 0 := by
    by_contra hne
    exact hT ((HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mpr (Nat.pos_of_ne_zero hne))
  rw [coeff_spinorHeckeOp hq]
  have h1 : F.coeff (scaleMat q T) = 0 := by
    apply hF; rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, disc4_scaleMat, hdisc0]; simp
  have h2 : (if hm : q ∣ T.m then F.coeff (divMMat q T hm) else 0) = 0 := by
    split_ifs with hm
    · apply hF; rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, disc4_divMMat, hdisc0]; simp
    · rfl
  have h3 : (∑ c : Fin q,
      if hc : (q : ℤ) ∣ shearN c.1 T then F.coeff (shearDivNMat hq c.1 T hc) else 0) = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with hc
    · apply hF; rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, disc4_shearDivNMat, hdisc0]; simp
    · rfl
  have h4 : (if hall : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
      (q : R) ^ (2 * k - 3) * χq ^ 2 *
        F.coeff (divAllMat hq T hall.1 hall.2.1 hall.2.2) else 0) = 0 := by
    split_ifs with hall
    · have hdiv0 : (divAllMat hq T hall.1 hall.2.1 hall.2.2).disc4 = 0 := by
        have hmul := disc4_divAllMat_mul hq T hall.1 hall.2.1 hall.2.2
        rw [hdisc0] at hmul
        exact (Nat.mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (Nat.ne_of_gt hq))
      have h0 : F.coeff (divAllMat hq T hall.1 hall.2.1 hall.2.2) = 0 := by
        apply hF; rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, hdiv0]; simp
      rw [h0, mul_zero]
    · rfl
  rw [h1, h2, h3, h4]; ring

/-- `spinorHeckeOp` preserves modulo-$I$ congruences on the strictly positive-definite cone
$\Lambda_2^{>0}$. -/
theorem posDef_congruence_spinorHeckeOp {q : ℕ} (hq : 0 < q) (k : ℕ) (χq : R)
    (I : Ideal R) {F G : SiegelQExp R}
    (hcong : ∀ T : HalfIntSym2Pos, T.IsPosDef → F.coeff T - G.coeff T ∈ I)
    {T : HalfIntSym2Pos} (hT : T.IsPosDef) :
    (spinorHeckeOp k χq q F).coeff T - (spinorHeckeOp k χq q G).coeff T ∈ I := by
  have hdisc_pos : 0 < T.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mp hT
  rw [← SiegelQExp.coeff_sub, ← map_sub, coeff_spinorHeckeOp hq]
  refine I.add_mem (I.add_mem ?_ (I.mul_mem_left _ (I.add_mem ?_ (I.sum_mem fun c _ ↦ ?_)))) ?_
  · apply hcong
    rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, disc4_scaleMat]
    exact Nat.mul_pos (pow_pos hq 2) hdisc_pos
  · split_ifs with hm
    · exact hcong _ (by rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, disc4_divMMat]; exact hdisc_pos)
    · exact I.zero_mem
  · split_ifs with hc
    · exact hcong _
        (by rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, disc4_shearDivNMat]; exact hdisc_pos)
    · exact I.zero_mem
  · split_ifs with hall
    · refine I.mul_mem_left _ (hcong _ ?_)
      rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos]
      have hmul := disc4_divAllMat_mul hq T hall.1 hall.2.1 hall.2.2
      by_contra h0
      have hzero : (divAllMat hq T hall.1 hall.2.1 hall.2.2).disc4 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hzero, mul_zero] at hmul; omega
    · exact I.zero_mem

private def matActM (M : ℤ × ℤ × ℤ × ℤ) (T : HalfIntSym2Pos) : HalfIntSym2Pos :=
  matAct M.1 M.2.1 M.2.2.1 M.2.2.2 T

private def matMul (M₁ M₂ : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (M₁.1 * M₂.1 + M₁.2.1 * M₂.2.2.1, M₁.1 * M₂.2.1 + M₁.2.1 * M₂.2.2.2,
    M₁.2.2.1 * M₂.1 + M₁.2.2.2 * M₂.2.2.1, M₁.2.2.1 * M₂.2.1 + M₁.2.2.2 * M₂.2.2.2)

private def cosetMat (q : ℕ) : Option (Fin q) → ℤ × ℤ × ℤ × ℤ
  | none => ((q : ℤ), 0, 0, 1)
  | some c => (1, 0, (c.1 : ℤ), (q : ℤ))

private theorem divAll_matAct_of_divAll (q : ℕ) (a b c d : ℤ) (T : HalfIntSym2Pos)
    (h : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m) :
    q ∣ (matAct a b c d T).n ∧ (q : ℤ) ∣ (matAct a b c d T).r ∧ q ∣ (matAct a b c d T).m := by
  have hn : (q : ℤ) ∣ (T.n : ℤ) := Int.natCast_dvd_natCast.mpr h.1
  have hm : (q : ℤ) ∣ (T.m : ℤ) := Int.natCast_dvd_natCast.mpr h.2.2
  refine ⟨Int.natCast_dvd_natCast.mp ?_, ?_, Int.natCast_dvd_natCast.mp ?_⟩
  · rw [matAct_n_cast]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right h.2.1 _))
      (dvd_mul_of_dvd_right hm _)
  · rw [matAct_r]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right h.2.1 _))
      (dvd_mul_of_dvd_right hm _)
  · rw [matAct_m_cast]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right h.2.1 _))
      (dvd_mul_of_dvd_right hm _)

private theorem divAll_matAct_iff_of_det_one (q : ℕ) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (T : HalfIntSym2Pos) :
    (q ∣ (matAct a b c d T).n ∧ (q : ℤ) ∣ (matAct a b c d T).r ∧ q ∣ (matAct a b c d T).m) ↔
      (q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m) := by
  refine ⟨fun h ↦ ?_, divAll_matAct_of_divAll q a b c d T⟩
  have hback := divAll_matAct_of_divAll q d (-b) (-c) a (matAct a b c d T) h
  have hid : matAct d (-b) (-c) a (matAct a b c d T) = T := by
    rw [matAct_comp]
    have h1 : a * d + b * -c = 1 := by linarith
    have h2 : a * -b + b * a = 0 := by ring
    have h3 : c * d + d * -c = 0 := by ring
    have h4 : c * -b + d * a = 1 := by linarith
    rw [h1, h2, h3, h4, matAct_id]
  rwa [hid] at hback

private theorem divAllMat_matAct_of_det_one {q : ℕ} (hq : 0 < q) (a b c d : ℤ)
    (T : HalfIntSym2Pos)
    (h : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m)
    (h' : q ∣ (matAct a b c d T).n ∧ (q : ℤ) ∣ (matAct a b c d T).r ∧ q ∣ (matAct a b c d T).m) :
    divAllMat hq (matAct a b c d T) h'.1 h'.2.1 h'.2.2 =
      matAct a b c d (divAllMat hq T h.1 h.2.1 h.2.2) := by
  apply scaleMat_injective hq
  rw [scaleMat_divAllMat, ← matAct_scaleMat, scaleMat_divAllMat]

private noncomputable def mobiusCoset (q : ℕ) [Fact q.Prime] (a b c d : ℤ) :
    Option (Fin q) → Option (Fin q)
  | none =>
      if (b : ZMod q) = 0 then none
      else some ⟨((d : ZMod q) * (b : ZMod q)⁻¹).val, ZMod.val_lt _⟩
  | some c₀ =>
      if (a : ZMod q) + (b : ZMod q) * (c₀.1 : ZMod q) = 0 then none
      else some ⟨(((c : ZMod q) + (d : ZMod q) * (c₀.1 : ZMod q)) *
        ((a : ZMod q) + (b : ZMod q) * (c₀.1 : ZMod q))⁻¹).val, ZMod.val_lt _⟩

private theorem mobiusCoset_left_inv (q : ℕ) [Fact q.Prime] (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (x : Option (Fin q)) :
    mobiusCoset q d (-b) (-c) a (mobiusCoset q a b c d x) = x := by
  have hdetZ : (a : ZMod q) * (d : ZMod q) - (b : ZMod q) * (c : ZMod q) = 1 := by
    have := congrArg (Int.cast (R := ZMod q)) hdet; simpa using this
  cases x with
  | none =>
    unfold mobiusCoset
    by_cases hb : (b : ZMod q) = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      have hcast : (((((d : ZMod q) * (b : ZMod q)⁻¹).val : ℕ) : ZMod q)) =
          (d : ZMod q) * (b : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
      have hden : (d : ZMod q) + ((-b : ℤ) : ZMod q) *
          ((((d : ZMod q) * (b : ZMod q)⁻¹).val : ℕ) : ZMod q) = 0 := by
        rw [hcast, Int.cast_neg]; field_simp [hb]; ring
      exact ite_eq_left hden
  | some c₀ =>
    unfold mobiusCoset
    by_cases hu : (a : ZMod q) + (b : ZMod q) * (c₀.1 : ZMod q) = 0
    · simp only [hu, ↓reduceIte]
      have hb : (b : ZMod q) ≠ 0 := fun hb0 ↦ by
        have ha0 : (a : ZMod q) = 0 := by simpa [hb0] using hu
        rw [ha0, hb0] at hdetZ; norm_num at hdetZ
      have hnb : ((-b : ℤ) : ZMod q) ≠ 0 := by simpa [Int.cast_neg] using hb
      simp only [hnb, ↓reduceIte]
      congr 1; apply Fin.ext
      have hval : (a : ZMod q) * (-(b : ZMod q))⁻¹ = (c₀.1 : ZMod q) := by
        have h1 : (a : ZMod q) = -(b : ZMod q) * (c₀.1 : ZMod q) := by linear_combination hu
        rw [h1, mul_comm (-(b : ZMod q)), mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hb), mul_one]
      have hc0 : ((c₀.1 : ZMod q).val) = c₀.1 := ZMod.val_natCast_of_lt c₀.2
      change ((a : ZMod q) * ((-b : ℤ) : ZMod q)⁻¹).val = c₀.1
      rw [Int.cast_neg, hval, hc0]
    · simp only [hu, ↓reduceIte]
      set u : ZMod q := (a : ZMod q) + (b : ZMod q) * (c₀.1 : ZMod q)
      set v : ZMod q := (c : ZMod q) + (d : ZMod q) * (c₀.1 : ZMod q)
      have hcast : (((v * u⁻¹).val : ℕ) : ZMod q) = v * u⁻¹ := ZMod.natCast_zmod_val _
      have hden : (d : ZMod q) + (-(b : ZMod q)) * (v * u⁻¹) = u⁻¹ := by
        have hnum : (d : ZMod q) * u - (b : ZMod q) * v = 1 := by
          dsimp only [u, v]; linear_combination hdetZ
        calc (d : ZMod q) + (-(b : ZMod q)) * (v * u⁻¹)
            = ((d : ZMod q) * u - (b : ZMod q) * v) * u⁻¹ := by field_simp [hu]; ring
          _ = u⁻¹ := by rw [hnum, one_mul]
      have hnum2 : (-(c : ZMod q)) + (a : ZMod q) * (v * u⁻¹) = (c₀.1 : ZMod q) * u⁻¹ := by
        have hnum : (-(c : ZMod q)) * u + (a : ZMod q) * v = (c₀.1 : ZMod q) := by
          dsimp only [u, v]; linear_combination (c₀.1 : ZMod q) * hdetZ
        calc (-(c : ZMod q)) + (a : ZMod q) * (v * u⁻¹)
            = ((-(c : ZMod q)) * u + (a : ZMod q) * v) * u⁻¹ := by field_simp [hu]
          _ = (c₀.1 : ZMod q) * u⁻¹ := by rw [hnum]
      have hden_ne : (d : ZMod q) + ((-b : ℤ) : ZMod q) * (((v * u⁻¹).val : ℕ) : ZMod q) ≠ 0 := by
        rw [Int.cast_neg, hcast, hden]; exact inv_ne_zero hu
      rw [ite_eq_right hden_ne]
      congr 1; apply Fin.ext
      have hratio : ((-(c : ZMod q)) + (a : ZMod q) * (v * u⁻¹)) *
          ((d : ZMod q) + (-(b : ZMod q)) * (v * u⁻¹))⁻¹ = (c₀.1 : ZMod q) := by
        rw [hnum2, hden, inv_inv, mul_assoc, inv_mul_cancel₀ hu, mul_one]
      have hc0 : ((c₀.1 : ZMod q).val) = c₀.1 := ZMod.val_natCast_of_lt c₀.2
      change ((((-c : ℤ) : ZMod q) + (a : ZMod q) * (((v * u⁻¹).val : ℕ) : ZMod q)) *
        ((d : ZMod q) + ((-b : ℤ) : ZMod q) * (((v * u⁻¹).val : ℕ) : ZMod q))⁻¹).val = c₀.1
      rw [Int.cast_neg, Int.cast_neg, hcast, hratio, hc0]

private theorem cosetMat_mul_sl2 (q : ℕ) [Fact q.Prime] (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (x : Option (Fin q)) :
    ∃ γ : ℤ × ℤ × ℤ × ℤ,
      γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1 = 1 ∧
      matMul (a, b, c, d) (cosetMat q x) = matMul (cosetMat q (mobiusCoset q a b c d x)) γ := by
  cases x with
  | none =>
    unfold mobiusCoset cosetMat
    by_cases hb : (b : ZMod q) = 0
    · simp only [hb, ↓reduceIte]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hb
      refine ⟨(a, k, (q : ℤ) * c, d), ?_, ?_⟩
      · dsimp only
        calc a * d - k * ((q : ℤ) * c) = a * d - ((q : ℤ) * k) * c := by ring
          _ = a * d - b * c := by rw [← hk]
          _ = 1 := hdet
      · simp only [matMul, Prod.mk.injEq]; refine ⟨by ring, ?_, by ring, by ring⟩; linarith
    · simp only [hb, ↓reduceIte]
      set c' : ℤ := (((d : ZMod q) * (b : ZMod q)⁻¹).val : ℤ)
      have hc'Z : (c' : ZMod q) = (d : ZMod q) * (b : ZMod q)⁻¹ := by
        simp [c']
      have hdvd : (q : ℤ) ∣ d - c' * b := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_mul, hc'Z]
        field_simp [hb]; ring
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨((q : ℤ) * a, b, c - c' * a, k), ?_, ?_⟩
      · dsimp only
        have hqk : (q : ℤ) * k = d - c' * b := hk.symm
        calc (q : ℤ) * a * k - b * (c - c' * a)
            = a * ((q : ℤ) * k + c' * b) - b * c := by ring
          _ = a * d - b * c := by rw [hqk]; ring
          _ = 1 := hdet
      · simp only [matMul, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring, by linarith⟩
  | some c₀ =>
    unfold mobiusCoset cosetMat
    by_cases hu : (a : ZMod q) + (b : ZMod q) * (c₀.1 : ZMod q) = 0
    · simp only [hu, ↓reduceIte]
      have hu' : ((a + b * (c₀.1 : ℤ) : ℤ) : ZMod q) = 0 := by push_cast; exact hu
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b * (c₀.1 : ℤ)) q).mp hu'
      refine ⟨(k, b, c + d * (c₀.1 : ℤ), (q : ℤ) * d), ?_, ?_⟩
      · dsimp only
        calc k * ((q : ℤ) * d) - b * (c + d * (c₀.1 : ℤ))
            = ((q : ℤ) * k - b * (c₀.1 : ℤ)) * d - b * c := by ring
          _ = a * d - b * c := by rw [← hk]; ring
          _ = 1 := hdet
      · simp only [matMul, Prod.mk.injEq]
        exact ⟨by linarith, by ring, by ring, by ring⟩
    · simp only [hu, ↓reduceIte]
      set c' : ℤ := ((((c : ZMod q) + (d : ZMod q) * (c₀.1 : ZMod q)) *
        ((a : ZMod q) + (b : ZMod q) * (c₀.1 : ZMod q))⁻¹).val : ℤ)
      have hc'Z : (c' : ZMod q) = ((c : ZMod q) + (d : ZMod q) * (c₀.1 : ZMod q)) *
          ((a : ZMod q) + (b : ZMod q) * (c₀.1 : ZMod q))⁻¹ := by
        simp [c']
      have hdvd : (q : ℤ) ∣ (c + d * (c₀.1 : ℤ)) - c' * (a + b * (c₀.1 : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hc'Z]
        rw [mul_assoc, inv_mul_cancel₀ hu, mul_one, sub_self]
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(a + b * (c₀.1 : ℤ), (q : ℤ) * b, k, d - c' * b), ?_, ?_⟩
      · dsimp only
        have hqk : (q : ℤ) * k = (c + d * (c₀.1 : ℤ)) - c' * (a + b * (c₀.1 : ℤ)) := hk.symm
        calc (a + b * (c₀.1 : ℤ)) * (d - c' * b) - (q : ℤ) * b * k
            = (a + b * (c₀.1 : ℤ)) * (d - c' * b) - b * ((q : ℤ) * k) := by ring
          _ = a * d - b * c := by rw [hqk]; ring
          _ = 1 := hdet
      · simp only [matMul, Prod.mk.injEq]
        exact ⟨by ring, by ring, by linarith, by ring⟩

/-- **Full $\mathrm{SL}_2(\mathbb{Z})$-Equivariance of the Andrianov Scalar-Weight Spinor Hecke
Operator**: for every prime $q$, every scalar weight $k \in \mathbb{N}$, and every central
character value $\chi_q \in R$, if $F \in R\llbracket \Lambda_2^+ \rrbracket$ is
$\mathrm{SL}_2(\mathbb{Z})$-invariant then so is $T_{\mathrm{spin}, k, \chi}(q) F$. -/
theorem spinorHeckeOp_isSL2Invariant {q : ℕ} (hq : q.Prime) (k : ℕ) (χq : R)
    {F : SiegelQExp R} (hF : SiegelQExp.IsSL2Invariant F) :
    SiegelQExp.IsSL2Invariant (spinorHeckeOp k χq q F) := by
  have _ : Fact q.Prime := ⟨hq⟩
  intro a b c d hdet T
  have hq0 : 0 < q := hq.pos
  rw [coeff_spinorHeckeOp hq0, coeff_spinorHeckeOp hq0]
  have h1 : F.coeff (scaleMat q (matAct a b c d T)) = F.coeff (scaleMat q T) := by
    rw [← matAct_scaleMat]; exact hF a b c d hdet (scaleMat q T)
  have h4 :
      (if hall : q ∣ (matAct a b c d T).n ∧ (q : ℤ) ∣ (matAct a b c d T).r ∧
          q ∣ (matAct a b c d T).m then
        (q : R) ^ (2 * k - 3) * χq ^ 2 *
          F.coeff (divAllMat hq0 (matAct a b c d T) hall.1 hall.2.1 hall.2.2)
      else 0) =
      if hall : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
        (q : R) ^ (2 * k - 3) * χq ^ 2 * F.coeff (divAllMat hq0 T hall.1 hall.2.1 hall.2.2)
      else 0 := by
    have hiff := divAll_matAct_iff_of_det_one q a b c d hdet T
    by_cases hall : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m
    · have hall' := hiff.mpr hall
      rw [dite_eq_left hall', dite_eq_left hall,
        divAllMat_matAct_of_det_one hq0 a b c d T hall hall', hF a b c d hdet]
    · have hall' : ¬ (q ∣ (matAct a b c d T).n ∧ (q : ℤ) ∣ (matAct a b c d T).r ∧
          q ∣ (matAct a b c d T).m) := fun h ↦ hall (hiff.mp h)
      rw [dite_eq_right hall', dite_eq_right hall]
  have hmid_rewrite : ∀ U : HalfIntSym2Pos,
      (if hm : q ∣ U.m then F.coeff (divMMat q U hm) else 0) +
        ∑ j : Fin q,
          (if hc : (q : ℤ) ∣ shearN j.1 U then F.coeff (shearDivNMat hq0 j.1 U hc) else 0) =
      ∑ x : Option (Fin q),
        if h : q ∣ (matActM (cosetMat q x) U).n ∧ (q : ℤ) ∣ (matActM (cosetMat q x) U).r ∧
            q ∣ (matActM (cosetMat q x) U).m then
          F.coeff (divAllMat hq0 (matActM (cosetMat q x) U) h.1 h.2.1 h.2.2)
        else 0 := fun U ↦ by
    rw [Fintype.sum_option]
    congr 1
    · have hiff : (q ∣ (matActM (cosetMat q none) U).n ∧
          (q : ℤ) ∣ (matActM (cosetMat q none) U).r ∧
          q ∣ (matActM (cosetMat q none) U).m) ↔ q ∣ U.m := by
        constructor
        · intro h
          have hm : ((matAct (q : ℤ) 0 0 1 U).m : ℤ) = (U.m : ℤ) := by
            rw [matAct_m_cast]; ring
          exact Int.natCast_inj.mp hm ▸ h.2.2
        · intro hm
          change q ∣ (matAct (q : ℤ) 0 0 1 U).n ∧ (q : ℤ) ∣ (matAct (q : ℤ) 0 0 1 U).r ∧
            q ∣ (matAct (q : ℤ) 0 0 1 U).m
          rw [← scaleMat_divMMat q U hm]
          exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
      by_cases hm : q ∣ U.m
      · have h' := hiff.mpr hm
        rw [dite_eq_left hm, dite_eq_left h']
        congr 1; apply scaleMat_injective hq0
        rw [scaleMat_divMMat, scaleMat_divAllMat]; rfl
      · have h' : ¬ (q ∣ (matActM (cosetMat q none) U).n ∧
            (q : ℤ) ∣ (matActM (cosetMat q none) U).r ∧
            q ∣ (matActM (cosetMat q none) U).m) := fun h ↦ hm (hiff.mp h)
        rw [dite_eq_right hm, dite_eq_right h']
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : (q ∣ (matActM (cosetMat q (some j)) U).n ∧
          (q : ℤ) ∣ (matActM (cosetMat q (some j)) U).r ∧
          q ∣ (matActM (cosetMat q (some j)) U).m) ↔ (q : ℤ) ∣ shearN j.1 U := by
        constructor
        · intro h
          have hn : ((matAct 1 0 (j.1 : ℤ) (q : ℤ) U).n : ℤ) = shearN j.1 U := by
            rw [matAct_n_cast, shearN_eq]; ring
          rw [← hn]; exact Int.natCast_dvd_natCast.mpr h.1
        · intro hc
          change q ∣ (matAct 1 0 (j.1 : ℤ) (q : ℤ) U).n ∧
            (q : ℤ) ∣ (matAct 1 0 (j.1 : ℤ) (q : ℤ) U).r ∧
            q ∣ (matAct 1 0 (j.1 : ℤ) (q : ℤ) U).m
          rw [← scaleMat_shearDivNMat hq0 j.1 U hc]
          exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
      by_cases hc : (q : ℤ) ∣ shearN j.1 U
      · have h' := hiff.mpr hc
        rw [dite_eq_left hc, dite_eq_left h']
        congr 1; apply scaleMat_injective hq0
        rw [scaleMat_shearDivNMat, scaleMat_divAllMat]; rfl
      · have h' : ¬ (q ∣ (matActM (cosetMat q (some j)) U).n ∧
            (q : ℤ) ∣ (matActM (cosetMat q (some j)) U).r ∧
            q ∣ (matActM (cosetMat q (some j)) U).m) := fun h ↦ hc (hiff.mp h)
        rw [dite_eq_right hc, dite_eq_right h']
  have hdet_inv : d * a - (-b) * (-c) = 1 := by linarith
  let e : Option (Fin q) ≃ Option (Fin q) :=
    { toFun := mobiusCoset q a b c d
      invFun := mobiusCoset q d (-b) (-c) a
      left_inv := mobiusCoset_left_inv q a b c d hdet
      right_inv := fun x ↦ by
        have h := mobiusCoset_left_inv q d (-b) (-c) a hdet_inv x
        simpa only [neg_neg] using h }
  have hmid :
      (if hm : q ∣ (matAct a b c d T).m then F.coeff (divMMat q (matAct a b c d T) hm) else 0) +
        ∑ j : Fin q, (if hc : (q : ℤ) ∣ shearN j.1 (matAct a b c d T) then
          F.coeff (shearDivNMat hq0 j.1 (matAct a b c d T) hc) else 0) =
      (if hm : q ∣ T.m then F.coeff (divMMat q T hm) else 0) +
        ∑ j : Fin q, (if hc : (q : ℤ) ∣ shearN j.1 T then
          F.coeff (shearDivNMat hq0 j.1 T hc) else 0) := by
    rw [hmid_rewrite, hmid_rewrite]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    obtain ⟨⟨γ₁, γ₂, γ₃, γ₄⟩, hγdet, hmul⟩ := cosetMat_mul_sl2 q a b c d hdet x
    have hact : matActM (cosetMat q x) (matAct a b c d T) =
        matAct γ₁ γ₂ γ₃ γ₄ (matActM (cosetMat q (e x)) T) := by
      have hL : matActM (cosetMat q x) (matAct a b c d T) =
          matActM (matMul (a, b, c, d) (cosetMat q x)) T :=
        matAct_comp _ _ _ _ _ _ _ _ T
      have hR : matAct γ₁ γ₂ γ₃ γ₄ (matActM (cosetMat q (e x)) T) =
          matActM (matMul (cosetMat q (e x)) (γ₁, γ₂, γ₃, γ₄)) T :=
        matAct_comp _ _ _ _ _ _ _ _ T
      rw [hL, hR, hmul]; rfl
    simp_rw [hact]
    have hiff := divAll_matAct_iff_of_det_one q γ₁ γ₂ γ₃ γ₄ hγdet (matActM (cosetMat q (e x)) T)
    by_cases h : q ∣ (matActM (cosetMat q (e x)) T).n ∧
        (q : ℤ) ∣ (matActM (cosetMat q (e x)) T).r ∧
        q ∣ (matActM (cosetMat q (e x)) T).m
    · have h' := hiff.mpr h
      rw [dite_eq_left h', dite_eq_left h,
        divAllMat_matAct_of_det_one hq0 γ₁ γ₂ γ₃ γ₄ _ h h', hF γ₁ γ₂ γ₃ γ₄ hγdet]
    · have h' : ¬ (q ∣ (matAct γ₁ γ₂ γ₃ γ₄ (matActM (cosetMat q (e x)) T)).n ∧
          (q : ℤ) ∣ (matAct γ₁ γ₂ γ₃ γ₄ (matActM (cosetMat q (e x)) T)).r ∧
          q ∣ (matAct γ₁ γ₂ γ₃ γ₄ (matActM (cosetMat q (e x)) T)).m) := fun hx ↦ h (hiff.mp hx)
      rw [dite_eq_right h', dite_eq_right h]
  rw [h1, hmid, h4]

/-- Concrete Weyl-swap equivariance corollary: for every prime $q$ and every
$\mathrm{SL}_2(\mathbb{Z})$-invariant expansion $F$, $T_{\mathrm{spin}, k, \chi}(q) F$ takes
equal values on the Weyl-conjugate matrices $\mathrm{diag}(1, q)$ and $\mathrm{diag}(q, 1)$. -/
theorem spinorHeckeOp_swap_diag_eq {q : ℕ} (hq : q.Prime) (k : ℕ) (χq : R)
    {F : SiegelQExp R} (hF : SiegelQExp.IsSL2Invariant F) :
    (spinorHeckeOp k χq q F).coeff (HalfIntSym2Pos.mk 1 0 q (by positivity)) =
      (spinorHeckeOp k χq q F).coeff (HalfIntSym2Pos.mk q 0 1 (by positivity)) := by
  have hswap : matAct 0 (-1) 1 0 (HalfIntSym2Pos.mk q 0 1 (by positivity)) =
      HalfIntSym2Pos.mk 1 0 q (by positivity) := by
    ext
    · exact Int.natCast_inj.mp (by rw [matAct_n_cast]; simp)
    · simp [matAct_r]
    · exact Int.natCast_inj.mp (by rw [matAct_m_cast]; simp)
  rw [← hswap]
  exact spinorHeckeOp_isSL2Invariant hq k χq hF 0 (-1) 1 0 (by norm_num) _

/-- **Master Klingen Compatibility Theorem**: for every scalar weight $k \ge 2$ and $0 < q$,
$$\Phi_1\bigl(T_{\mathrm{spin}, k, \chi}(q) F\bigr) =
  (1 + q^{k - 2} \chi_q) \cdot T_{\mathrm{GL}_2, k, \chi}(q)(\Phi_1 F).$$ -/
theorem phi1_spinorHeckeOp {q : ℕ} (hq : 0 < q) {k : ℕ} (hk : 2 ≤ k)
    (χq : R) (F : SiegelQExp R) :
    SiegelQExp.phi1 (spinorHeckeOp k χq q F) =
      (1 + (q : R) ^ (k - 2) * χq) • gl2HeckeOp k χq q (SiegelQExp.phi1 F) := by
  ext n
  rw [SiegelQExp.coeff_phi1, coeff_spinorHeckeOp hq, map_smul, smul_eq_mul, coeff_gl2HeckeOp,
    SiegelQExp.coeff_phi1]
  have hscale : scaleMat q (HalfIntSym2Pos.klingenDiag n) =
      HalfIntSym2Pos.klingenDiag (q * n) := by ext <;> simp
  have hm0 : q ∣ (HalfIntSym2Pos.klingenDiag n).m := dvd_zero q
  have hdivM : divMMat q (HalfIntSym2Pos.klingenDiag n) hm0 =
      HalfIntSym2Pos.klingenDiag (q * n) := by ext <;> simp
  have hshear : ∀ c : Fin q,
      shearN c.1 (HalfIntSym2Pos.klingenDiag n) = (n : ℤ) := fun _ ↦ by simp [shearN_eq]
  have hsum :
      (∑ c : Fin q,
        if hc : (q : ℤ) ∣ shearN c.1 (HalfIntSym2Pos.klingenDiag n) then
          F.coeff (shearDivNMat hq c.1 (HalfIntSym2Pos.klingenDiag n) hc)
        else 0) =
      if q ∣ n then (q : R) * F.coeff (HalfIntSym2Pos.klingenDiag (n / q)) else 0 := by
    by_cases hqn : q ∣ n
    · have hqz : (q : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hqn
      rw [ite_eq_left hqn]
      have heach : ∀ c : Fin q,
          (if hc : (q : ℤ) ∣ shearN c.1 (HalfIntSym2Pos.klingenDiag n) then
            F.coeff (shearDivNMat hq c.1 (HalfIntSym2Pos.klingenDiag n) hc)
          else 0) = F.coeff (HalfIntSym2Pos.klingenDiag (n / q)) := fun c ↦ by
        have hc : (q : ℤ) ∣ shearN c.1 (HalfIntSym2Pos.klingenDiag n) := by rw [hshear c]; exact hqz
        rw [dite_eq_left hc]; congr 1
      simp [heach]
    · rw [ite_eq_right hqn]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnot : ¬ (q : ℤ) ∣ shearN c.1 (HalfIntSym2Pos.klingenDiag n) := by
        rw [hshear c]; exact fun h ↦ hqn (Int.natCast_dvd_natCast.mp h)
      rw [dite_eq_right hnot]
  have hall_eq :
      (if hall : q ∣ (HalfIntSym2Pos.klingenDiag n).n ∧
          (q : ℤ) ∣ (HalfIntSym2Pos.klingenDiag n).r ∧
          q ∣ (HalfIntSym2Pos.klingenDiag n).m then
        (q : R) ^ (2 * k - 3) * χq ^ 2 *
          F.coeff (divAllMat hq (HalfIntSym2Pos.klingenDiag n) hall.1 hall.2.1 hall.2.2)
      else 0) =
      if q ∣ n then
        (q : R) ^ (2 * k - 3) * χq ^ 2 * F.coeff (HalfIntSym2Pos.klingenDiag (n / q))
      else 0 := by
    by_cases hqn : q ∣ n
    · have hall : q ∣ (HalfIntSym2Pos.klingenDiag n).n ∧
          (q : ℤ) ∣ (HalfIntSym2Pos.klingenDiag n).r ∧
          q ∣ (HalfIntSym2Pos.klingenDiag n).m := ⟨hqn, dvd_zero _, dvd_zero _⟩
      rw [dite_eq_left hall, ite_eq_left hqn]
      congr 2; ext <;> simp
    · have hnot : ¬ (q ∣ (HalfIntSym2Pos.klingenDiag n).n ∧
          (q : ℤ) ∣ (HalfIntSym2Pos.klingenDiag n).r ∧
          q ∣ (HalfIntSym2Pos.klingenDiag n).m) := fun h ↦ hqn h.1
      rw [dite_eq_right hnot, ite_eq_right hqn]
  rw [hscale, dite_eq_left hm0, hdivM, hsum, hall_eq]
  have hpow1 : (q : R) ^ (k - 2) * (q : R) = (q : R) ^ (k - 1) := by
    rw [← pow_succ]; congr 1; omega
  have hpow2 : (q : R) ^ (k - 2) * (q : R) ^ (k - 1) = (q : R) ^ (2 * k - 3) := by
    rw [← pow_add]; congr 1; omega
  by_cases hqn : q ∣ n
  · rw [ite_eq_left hqn, ite_eq_left hqn, ite_eq_left hqn, SiegelQExp.coeff_phi1]
    calc F.coeff (HalfIntSym2Pos.klingenDiag (q * n)) +
          (q : R) ^ (k - 2) * χq *
            (F.coeff (HalfIntSym2Pos.klingenDiag (q * n)) +
              (q : R) * F.coeff (HalfIntSym2Pos.klingenDiag (n / q))) +
          (q : R) ^ (2 * k - 3) * χq ^ 2 * F.coeff (HalfIntSym2Pos.klingenDiag (n / q))
        = (1 + (q : R) ^ (k - 2) * χq) * F.coeff (HalfIntSym2Pos.klingenDiag (q * n)) +
          ((q : R) ^ (k - 2) * (q : R)) * χq * F.coeff (HalfIntSym2Pos.klingenDiag (n / q)) +
          ((q : R) ^ (k - 2) * (q : R) ^ (k - 1)) * χq ^ 2 *
            F.coeff (HalfIntSym2Pos.klingenDiag (n / q)) := by
            rw [hpow2]; ring
      _ = (1 + (q : R) ^ (k - 2) * χq) *
            (F.coeff (HalfIntSym2Pos.klingenDiag (q * n)) +
              (q : R) ^ (k - 1) * χq * F.coeff (HalfIntSym2Pos.klingenDiag (n / q))) := by
            rw [hpow1]; ring
  · rw [ite_eq_right hqn, ite_eq_right hqn, ite_eq_right hqn]; ring

/-- **Exact Siegel Constant-Term Action ($\Phi_0$)**: for all $k \ge 2$ and $0 < q$,
$\Phi_0(T_{\mathrm{spin}, k, \chi}(q) F) =
(1 + q^{k - 2} \chi_q)(1 + q^{k - 1} \chi_q) \Phi_0(F)$. -/
theorem phi0_spinorHeckeOp {q : ℕ} (hq : 0 < q) {k : ℕ} (hk : 2 ≤ k)
    (χq : R) (F : SiegelQExp R) :
    SiegelQExp.phi0 (spinorHeckeOp k χq q F) =
      (1 + (q : R) ^ (k - 2) * χq) * (1 + (q : R) ^ (k - 1) * χq) * SiegelQExp.phi0 F := by
  rw [← SiegelQExp.constantCoeff_phi1, phi1_spinorHeckeOp hq hk,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_smul, smul_eq_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_gl2HeckeOp,
    SiegelQExp.constantCoeff_phi1]
  ring

/-- Scalar-weight Siegel Eisenstein spinor eigenvalue polynomial at weight $k \ge 2$:
$1 + q^{k - 2} \chi_q + q^{k - 1} \chi_q + q^{2 k - 3} \chi_q^2$. -/
@[expose]
def siegelEisensteinEigenvalue (k : ℕ) (χq : R) (q : ℕ) : R :=
  1 + (q : R) ^ (k - 2) * χq + (q : R) ^ (k - 1) * χq + (q : R) ^ (2 * k - 3) * χq ^ 2

/-- Factorization of `siegelEisensteinEigenvalue` for $k \ge 2$. -/
theorem siegelEisensteinEigenvalue_eq_mul {k : ℕ} (hk : 2 ≤ k) (χq : R) (q : ℕ) :
    siegelEisensteinEigenvalue k χq q =
      (1 + (q : R) ^ (k - 2) * χq) * (1 + (q : R) ^ (k - 1) * χq) := by
  unfold siegelEisensteinEigenvalue
  have hpow : (q : R) ^ (k - 2) * (q : R) ^ (k - 1) = (q : R) ^ (2 * k - 3) := by
    rw [← pow_add]; congr 1; omega
  rw [← hpow]; ring

/-- **Siegel Eisenstein Spinor Eigenvalue from Regular Constant Term**: if
$E \in R\llbracket \Lambda_2^+ \rrbracket$ is a $T_{\mathrm{spin}, k, \chi}(q)$-eigenform with
regular (non-zero-divisor) constant term $\eta = \Phi_0(E) \in R$ (as holds for scalar-weight
Siegel Eisenstein series $E_k^{(2)}$ of even weight $k \ge 4$), then its spinor eigenvalue equals
$(1 + q^{k - 2} \chi_q)(1 + q^{k - 1} \chi_q)$ identically in $R$. -/
theorem spinorEigenvalue_of_regular_phi0 {q : ℕ} (hq : 0 < q) {k : ℕ} (hk : 2 ≤ k)
    (χq lamE : R) {E : SiegelQExp R}
    (hreg : IsRegular (SiegelQExp.phi0 E))
    (heig : spinorHeckeOp k χq q E = lamE • E) :
    lamE = siegelEisensteinEigenvalue k χq q := by
  have h0 : SiegelQExp.phi0 (spinorHeckeOp k χq q E) = SiegelQExp.phi0 (lamE • E) :=
    congrArg SiegelQExp.phi0 heig
  rw [phi0_spinorHeckeOp hq hk χq E, ← siegelEisensteinEigenvalue_eq_mul hk,
    map_smul, smul_eq_mul] at h0
  exact hreg.right h0.symm

/-- **Klingen Eisenstein Spinor Eigenvalue from $\Phi_1$-Eigenform**: without requiring
$\Phi_0(E) \ne 0$ (applying in particular to genuine Klingen Eisenstein lifts $E_k^K(f)$ of
weight-$k$ elliptic cusp forms $f$, where $\Phi_0(E_k^K(f)) = 0$ and $\Phi_1(E_k^K(f)) = f$), if
$\Phi_1(E)$ is a $T_{\mathrm{GL}_2, k, \chi}(q)$-eigenform with eigenvalue $a_f$ and some regular
Fourier coefficient $a(n_0; \Phi_1 E)$, then the spinor eigenvalue of $E$ equals
$(1 + q^{k - 2} \chi_q) a_f$. -/
theorem spinorEigenvalue_of_klingen_phi1_eigenform {q : ℕ} (hq : 0 < q) {k : ℕ} (hk : 2 ≤ k)
    (χq lamE a_f : R) {E : SiegelQExp R}
    (heig : spinorHeckeOp k χq q E = lamE • E)
    (hgl2 : gl2HeckeOp k χq q (SiegelQExp.phi1 E) = a_f • SiegelQExp.phi1 E)
    {n₀ : ℕ} (hreg : IsRegular (PowerSeries.coeff n₀ (SiegelQExp.phi1 E))) :
    lamE = (1 + (q : R) ^ (k - 2) * χq) * a_f := by
  have h1 : SiegelQExp.phi1 (spinorHeckeOp k χq q E) = SiegelQExp.phi1 (lamE • E) :=
    congrArg SiegelQExp.phi1 heig
  rw [phi1_spinorHeckeOp hq hk χq E, hgl2, smul_smul, map_smul] at h1
  have hc := congrArg (PowerSeries.coeff n₀) h1
  simp only [map_smul, smul_eq_mul] at hc
  exact hreg.right hc.symm

end HeckeOperators

/-! ### 2. Denominator Clearing, Wiles--Hida Congruence Ideals, and Cuspidal Congruences -/

section DenominatorClearingAndCongruences

variable {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K]

/-- Denominator-cleared integral Siegel $q$-expansion attached to a $K$-valued formal expansion
$E_{\mathrm{norm}}$ whose $\eta$-scaled coefficients lie in the image of $\mathcal{O} \to K$. -/
@[expose]
noncomputable def denomClear (E_norm : SiegelQExp K) (η : 𝒪)
    (hint : ∀ T : HalfIntSym2Pos, ∃ c : 𝒪, algebraMap 𝒪 K c = algebraMap 𝒪 K η * E_norm.coeff T) :
    SiegelQExp 𝒪 :=
  ⟨fun T ↦ Classical.choose (hint T)⟩

/-- Base change of `denomClear E_norm η hint` to $K$ equals $\eta \cdot E_{\mathrm{norm}}$. -/
theorem map_denomClear (E_norm : SiegelQExp K) (η : 𝒪)
    (hint : ∀ T : HalfIntSym2Pos, ∃ c : 𝒪, algebraMap 𝒪 K c = algebraMap 𝒪 K η * E_norm.coeff T) :
    SiegelQExp.map (algebraMap 𝒪 K) (denomClear E_norm η hint) =
      (algebraMap 𝒪 K η) • E_norm := by
  ext T; exact Classical.choose_spec (hint T)

/-- If $\Phi_0(E_{\mathrm{norm}}) = 1$ and $\mathcal{O} \to K$ is injective, then the constant
term of `denomClear E_norm η hint` equals $\eta$. -/
theorem phi0_denomClear (hinj : Function.Injective (algebraMap 𝒪 K))
    (E_norm : SiegelQExp K) (η : 𝒪) (h0 : SiegelQExp.phi0 E_norm = 1)
    (hint : ∀ T : HalfIntSym2Pos, ∃ c : 𝒪, algebraMap 𝒪 K c = algebraMap 𝒪 K η * E_norm.coeff T) :
    SiegelQExp.phi0 (denomClear E_norm η hint) = η := by
  apply hinj
  rw [← SiegelQExp.phi0_map, map_denomClear, map_smul, smul_eq_mul, h0, mul_one]

/-- Denominator-cleared eigenforms inherit exact integral spinor Hecke eigenvalues from
$E_{\mathrm{norm}}$ whenever $\mathcal{O} \to K$ is injective. -/
theorem spinorHeckeOp_denomClear (hinj : Function.Injective (algebraMap 𝒪 K))
    (k : ℕ) (χq lamE : 𝒪) (q : ℕ)
    (E_norm : SiegelQExp K) (η : 𝒪)
    (hint : ∀ T : HalfIntSym2Pos, ∃ c : 𝒪, algebraMap 𝒪 K c = algebraMap 𝒪 K η * E_norm.coeff T)
    (heig : spinorHeckeOp k (algebraMap 𝒪 K χq) q E_norm = (algebraMap 𝒪 K lamE) • E_norm) :
    spinorHeckeOp k χq q (denomClear E_norm η hint) = lamE • denomClear E_norm η hint := by
  ext T
  apply hinj
  have hL : algebraMap 𝒪 K ((spinorHeckeOp k χq q (denomClear E_norm η hint)).coeff T) =
      (SiegelQExp.map (algebraMap 𝒪 K)
        (spinorHeckeOp k χq q (denomClear E_norm η hint))).coeff T := rfl
  have hR : algebraMap 𝒪 K ((lamE • denomClear E_norm η hint).coeff T) =
      (algebraMap 𝒪 K lamE) * ((algebraMap 𝒪 K η) * E_norm.coeff T) := by
    rw [SiegelQExp.coeff_smul, map_mul, ← SiegelQExp.coeff_map, map_denomClear,
      SiegelQExp.coeff_smul]
  rw [hL, map_spinorHeckeOp, map_denomClear, map_smul, heig, hR]
  simp only [SiegelQExp.coeff_smul]; ring

/-- Augmentation kernel ideal $I_\lambda = \ker(\lambda : \mathbb{T} \to \mathcal{O})$. -/
@[expose]
def augIdeal {𝕋 : Type*} [CommRing 𝕋] [Algebra 𝒪 𝕋] (lam : 𝕋 →ₐ[𝒪] 𝒪) : Ideal 𝕋 :=
  RingHom.ker lam.toRingHom

/-- Wiles--Hida congruence ideal $\eta_\lambda = \lambda(\mathrm{Ann}_{\mathbb{T}}(I_\lambda))
\subseteq \mathcal{O}$. -/
@[expose]
def hidaCongruenceIdeal {𝕋 : Type*} [CommRing 𝕋] [Algebra 𝒪 𝕋] (lam : 𝕋 →ₐ[𝒪] 𝒪) : Ideal 𝒪 :=
  Ideal.map lam.toRingHom (augIdeal lam).annihilator

/-- **Wiles--Hida Congruence Kernel Identity**: the kernel of the composite
$\mathcal{O} \to \mathbb{T} \twoheadrightarrow \mathbb{T} / (\mathrm{Ann}_{\mathbb{T}}(I_\lambda)
+ I_\lambda)$ equals the Wiles--Hida congruence ideal $\eta_\lambda$. -/
theorem ker_algebraMap_quot_ann_sup_augIdeal_eq_hidaCongruenceIdeal
    {𝕋 : Type*} [CommRing 𝕋] [Algebra 𝒪 𝕋] (lam : 𝕋 →ₐ[𝒪] 𝒪) :
    RingHom.ker ((Ideal.Quotient.mk ((augIdeal lam).annihilator ⊔ augIdeal lam)).comp
      (algebraMap 𝒪 𝕋)) = hidaCongruenceIdeal lam := by
  ext c
  simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    Submodule.mem_sup, hidaCongruenceIdeal]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    have hb0 : lam b = 0 := RingHom.mem_ker.mp hb
    have hc : lam a = c := by
      have h := congrArg lam hab; rw [map_add, lam.commutes, hb0, add_zero] at h; exact h
    rw [← hc]; exact Ideal.mem_map_of_mem lam.toRingHom ha
  · intro hc
    have hsurj : Function.Surjective lam.toRingHom := fun x ↦ ⟨algebraMap 𝒪 𝕋 x, lam.commutes x⟩
    rw [Ideal.mem_map_iff_of_surjective lam.toRingHom hsurj] at hc
    rcases hc with ⟨a, ha, rfl⟩
    refine ⟨a, ha, algebraMap 𝒪 𝕋 (lam a) - a, ?_, ?_⟩
    · change lam (algebraMap 𝒪 𝕋 (lam a) - a) = 0; rw [map_sub, lam.commutes]; simp
    · change a + (algebraMap 𝒪 𝕋 (lam a) - a) = algebraMap 𝒪 𝕋 (lam a); ring

/-- **Wiles--Hida Congruence Ideal Inclusion from a Cuspidal Hecke Eigencharacter**: if a
cuspidal $\mathcal{O}$-algebra homomorphism $\lambda_{\mathrm{cusp}} : \mathbb{T} \to \mathcal{O}$
annihilates $\mathrm{Ann}_{\mathbb{T}}(I_\lambda)$ and agrees with $\lambda$ modulo an ideal
$\mathfrak{a} \subseteq \mathcal{O}$, then $\eta_\lambda \subseteq \mathfrak{a}$. -/
theorem hidaCongruenceIdeal_le_of_cuspidal_eigenchar_congruence
    {𝕋 : Type*} [CommRing 𝕋] [Algebra 𝒪 𝕋]
    (lam lamCusp : 𝕋 →ₐ[𝒪] 𝒪) (𝔞 : Ideal 𝒪)
    (hkill : (augIdeal lam).annihilator ≤ RingHom.ker lamCusp.toRingHom)
    (hcong : ∀ t : 𝕋, lamCusp t - lam t ∈ 𝔞) :
    hidaCongruenceIdeal lam ≤ 𝔞 := by
  rw [hidaCongruenceIdeal, Ideal.map_le_iff_le_comap]
  intro t ht
  rw [Ideal.mem_comap]
  have hmem := hcong t
  rw [show lamCusp t = 0 from hkill ht, zero_sub] at hmem
  exact neg_neg (lam t) ▸ 𝔞.neg_mem hmem

/-- Cancellation of a factor outside a maximal ideal $\mathfrak{p}$ modulo $\mathfrak{p}^r$
in any commutative ring. -/
theorem mem_pow_of_mul_mem_pow_of_not_mem_maximal
    (𝔭 : Ideal 𝒪) [𝔭.IsMaximal] (r : ℕ) {a b : 𝒪}
    (hb : b ∉ 𝔭) (hab : a * b ∈ 𝔭 ^ r) :
    a ∈ 𝔭 ^ r := by
  have hcop_p : IsCoprime (Ideal.span {b}) 𝔭 := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have heq : Ideal.span {b} ⊔ 𝔭 = 𝔭 :=
      (Ideal.IsMaximal.eq_of_le ‹𝔭.IsMaximal› hne le_sup_right).symm
    exact hb ((heq ▸ le_sup_left : Ideal.span {b} ≤ 𝔭) (Ideal.subset_span rfl))
  have hcop : IsCoprime (Ideal.span {b}) (𝔭 ^ r) := hcop_p.pow_right
  rw [Ideal.isCoprime_iff_exists] at hcop
  rcases hcop with ⟨u, hu, v, hv, huv⟩
  rcases Ideal.mem_span_singleton.mp hu with ⟨s, hs⟩
  have heq : a = s * (a * b) + a * v := by
    calc a = a * (u + v) := by rw [huv, mul_one]
      _ = a * (b * s) + a * v := by rw [hs]; ring
      _ = s * (a * b) + a * v := by ring
  rw [heq]
  exact (𝔭 ^ r).add_mem ((𝔭 ^ r).mul_mem_left s hab) ((𝔭 ^ r).mul_mem_left a hv)

/-- **Wiles--Hida Congruence Ideal Inclusion from a $q$-Expansion Congruence**: if $\mathbb{T}$
acts $\mathcal{O}$-linearly on $E \in \mathcal{O}\llbracket \Lambda_2^+ \rrbracket$ via
$\lambda$, kills a cusp form $C$ on $\mathrm{Ann}_{\mathbb{T}}(I_\lambda)$, preserves
modulo-$\mathfrak{p}^r$ congruences on $\Lambda_2^{>0}$, and $E \equiv C \pmod{\mathfrak{p}^r}$ on
$\Lambda_2^{>0}$ with $a(T_0; E) \notin \mathfrak{p}$ for a maximal ideal $\mathfrak{p}$, then
$\eta_\lambda \subseteq \mathfrak{p}^r$. -/
theorem hidaCongruenceIdeal_le_of_cuspidal_congruence
    {𝕋 : Type*} [CommRing 𝕋] [Algebra 𝒪 𝕋]
    (act : 𝕋 → SiegelQExp 𝒪 → SiegelQExp 𝒪)
    (lam : 𝕋 →ₐ[𝒪] 𝒪) (E C : SiegelQExp 𝒪)
    (𝔭 : Ideal 𝒪) [𝔭.IsMaximal] (r : ℕ)
    (hE : ∀ t : 𝕋, act t E = lam t • E)
    (hC : ∀ t ∈ (augIdeal lam).annihilator, act t C = 0)
    (hact_cong : ∀ t : 𝕋, ∀ T : HalfIntSym2Pos, T.IsPosDef →
      (act t E).coeff T - (act t C).coeff T ∈ 𝔭 ^ r)
    {T₀ : HalfIntSym2Pos} (hT₀ : T₀.IsPosDef)
    (hprim : E.coeff T₀ ∉ 𝔭) :
    hidaCongruenceIdeal lam ≤ 𝔭 ^ r := by
  rw [hidaCongruenceIdeal, Ideal.map_le_iff_le_comap]
  intro t ht
  rw [Ideal.mem_comap]
  have hmul : lam t * E.coeff T₀ ∈ 𝔭 ^ r := by
    have h1 := hact_cong t T₀ hT₀
    rw [hE t, hC t ht, SiegelQExp.coeff_smul, SiegelQExp.coeff_zero, sub_zero] at h1
    exact h1
  exact mem_pow_of_mul_mem_pow_of_not_mem_maximal 𝔭 r hprim hmul

/-- **Pointwise Spinor Hecke Eigenvalue Congruence Modulo $\mathfrak{p}^r$**:
over any commutative ring $\mathcal{O}$ with a maximal ideal $\mathfrak{p}$, for scalar weight
$k \ge 2$ and $q > 0$, if $E \in \mathcal{O}\llbracket \Lambda_2^+ \rrbracket$ is a
$T_{\mathrm{spin}, k, \chi}(q)$-eigenform with regular constant term $\eta = \Phi_0(E)$, and
$F \in \mathcal{O}\llbracket \Lambda_2^+ \rrbracket$ is a $T_{\mathrm{spin}, k, \chi}(q)$-eigenform
congruent to $E$ modulo $\mathfrak{p}^r$ on $\Lambda_2^{>0}$ with a $\mathfrak{p}$-primitive
coefficient $a(T_0; F) \notin \mathfrak{p}$, then
$a_F - \lambda_{\mathrm{Siegel}}(k, \chi_q, q) \in \mathfrak{p}^r$. -/
theorem cuspidal_spinor_eigenvalue_congruence_at_prime
    (𝔭 : Ideal 𝒪) [𝔭.IsMaximal] (r : ℕ) {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q)
    (χq lamE aF : 𝒪) {E F : SiegelQExp 𝒪}
    (hreg : IsRegular (SiegelQExp.phi0 E))
    (hE_eig : spinorHeckeOp k χq q E = lamE • E)
    (hF_eig : spinorHeckeOp k χq q F = aF • F)
    (hcong : ∀ T : HalfIntSym2Pos, T.IsPosDef → F.coeff T - E.coeff T ∈ 𝔭 ^ r)
    {T₀ : HalfIntSym2Pos} (hT₀ : T₀.IsPosDef) (hprim : F.coeff T₀ ∉ 𝔭) :
    aF - siegelEisensteinEigenvalue k χq q ∈ 𝔭 ^ r := by
  have hlamE : lamE = siegelEisensteinEigenvalue k χq q :=
    spinorEigenvalue_of_regular_phi0 hq hk χq lamE hreg hE_eig
  rw [← hlamE]
  have hT_cong := posDef_congruence_spinorHeckeOp hq k χq (𝔭 ^ r) hcong hT₀
  rw [hF_eig, hE_eig, SiegelQExp.coeff_smul, SiegelQExp.coeff_smul] at hT_cong
  have hdiff : (aF - lamE) * F.coeff T₀ ∈ 𝔭 ^ r := by
    have hsplit : (aF - lamE) * F.coeff T₀ =
        (aF * F.coeff T₀ - lamE * E.coeff T₀) - lamE * (F.coeff T₀ - E.coeff T₀) := by ring
    rw [hsplit]
    exact (𝔭 ^ r).sub_mem hT_cong ((𝔭 ^ r).mul_mem_left lamE (hcong T₀ hT₀))
  exact mem_pow_of_mul_mem_pow_of_not_mem_maximal 𝔭 r hprim hdiff

/-- **Full-Level Unramified Spinor Hecke Congruence over a Dedekind Domain**:
over any Dedekind domain $\mathcal{O}$ with a nonzero prime ideal $\mathfrak{p} \in
\mathrm{HeightOneSpectrum}(\mathcal{O})$, when $E \in \mathcal{O}\llbracket \Lambda_2^+ \rrbracket$
has nonzero constant term $\eta = \Phi_0(E) \ne 0$, every cuspidal eigenform $F$ congruent to $E$
modulo $\mathfrak{p}^r$ on $\Lambda_2^{>0}$ with $a(T_0; F) \notin \mathfrak{p}$ satisfies
$a_{\mathrm{spin}}(q; F) - \lambda_{\mathrm{Siegel}}(k, \chi(q), q) \in \mathfrak{p}^r$ for all
unramified primes $q \nmid N$. -/
theorem cuspidal_spinor_eigenvalue_congruence_mod_pow
    [IsDedekindDomain 𝒪] (𝔭 : IsDedekindDomain.HeightOneSpectrum 𝒪) (r N : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (χ lamE aF : ℕ → 𝒪) {E F : SiegelQExp 𝒪}
    (hη : SiegelQExp.phi0 E ≠ 0)
    (hE_eig : ∀ {q : ℕ}, q.Prime → ¬ q ∣ N → spinorHeckeOp k (χ q) q E = lamE q • E)
    (hF_eig : ∀ {q : ℕ}, q.Prime → ¬ q ∣ N → spinorHeckeOp k (χ q) q F = aF q • F)
    (hcong : ∀ T : HalfIntSym2Pos, T.IsPosDef → F.coeff T - E.coeff T ∈ 𝔭.asIdeal ^ r)
    {T₀ : HalfIntSym2Pos} (hT₀ : T₀.IsPosDef) (hprim : F.coeff T₀ ∉ 𝔭.asIdeal)
    {q : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N) :
    aF q - siegelEisensteinEigenvalue k (χ q) q ∈ 𝔭.asIdeal ^ r := by
  have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  exact cuspidal_spinor_eigenvalue_congruence_at_prime 𝔭.asIdeal r hk hq.pos
    (χ q) (lamE q) (aF q) (isRegular_iff_ne_zero.mpr hη)
    (hE_eig hq hqN) (hF_eig hq hqN) hcong hT₀ hprim

/-- Corollary for full $\Lambda_2^+$-congruence: automatically yields both
$\eta = \Phi_0(E) \in \mathfrak{p}^r$ (when $F$ is cuspidal) and the spinor Hecke eigenvalue
congruence at every unramified prime $q \nmid N$. -/
theorem cuspidal_spinor_congruence_and_constantTerm_mem_of_full_congruence
    [IsDedekindDomain 𝒪] (𝔭 : IsDedekindDomain.HeightOneSpectrum 𝒪) (r N : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (χ lamE aF : ℕ → 𝒪) {E F : SiegelQExp 𝒪}
    (hη : SiegelQExp.phi0 E ≠ 0) (hF_cusp : SiegelQExp.IsCuspidal F)
    (hE_eig : ∀ {q : ℕ}, q.Prime → ¬ q ∣ N → spinorHeckeOp k (χ q) q E = lamE q • E)
    (hF_eig : ∀ {q : ℕ}, q.Prime → ¬ q ∣ N → spinorHeckeOp k (χ q) q F = aF q • F)
    (hcong : SiegelQExp.map (Ideal.Quotient.mk (𝔭.asIdeal ^ r)) F =
      SiegelQExp.map (Ideal.Quotient.mk (𝔭.asIdeal ^ r)) E)
    {T₀ : HalfIntSym2Pos} (hT₀ : T₀.IsPosDef) (hprim : F.coeff T₀ ∉ 𝔭.asIdeal) :
    SiegelQExp.phi0 E ∈ 𝔭.asIdeal ^ r ∧
      ∀ {q : ℕ}, q.Prime → ¬ q ∣ N →
        aF q - siegelEisensteinEigenvalue k (χ q) q ∈ 𝔭.asIdeal ^ r := by
  have hall := (SiegelQExp.map_quotientMk_eq_iff (𝔭.asIdeal ^ r) F E).mp hcong
  refine ⟨?_, fun hq hqN ↦ cuspidal_spinor_eigenvalue_congruence_mod_pow 𝔭 r N hk χ lamE aF hη
    hE_eig hF_eig (fun T _ ↦ hall T) hT₀ hprim hq hqN⟩
  have h0 := hall 0
  rw [← SiegelQExp.phi0_apply, ← SiegelQExp.phi0_apply,
    SiegelQExp.phi0_eq_zero_of_isCuspidal hF_cusp, zero_sub] at h0
  exact neg_neg (SiegelQExp.phi0 E) ▸ (𝔭.asIdeal ^ r).neg_mem h0

end DenominatorClearingAndCongruences

/-! ### 3. Formal Cuspidal Eigenform Realization, Non-Vacuity, and Sharpness Counterexamples -/

section RealizationAndSharpness

variable {R : Type*} [CommRing R]

/-- Constant expansion `SiegelQExp.C η` is a simultaneous eigenform of `spinorHeckeOp` at every
$0 < q$ and $k \ge 2$ with eigenvalue `siegelEisensteinEigenvalue k χq q`. -/
theorem spinorHeckeOp_C {q : ℕ} (hq : 0 < q) {k : ℕ} (hk : 2 ≤ k) (χq η : R) :
    spinorHeckeOp k χq q (SiegelQExp.C η) =
      siegelEisensteinEigenvalue k χq q • SiegelQExp.C η := by
  ext T
  by_cases hT : T = 0
  · subst hT
    rw [SiegelQExp.coeff_smul, SiegelQExp.coeff_C_zero, ← SiegelQExp.phi0_apply,
      phi0_spinorHeckeOp hq hk, ← siegelEisensteinEigenvalue_eq_mul hk,
      SiegelQExp.phi0_apply, SiegelQExp.coeff_C_zero]
  · rw [SiegelQExp.coeff_smul, SiegelQExp.coeff_C, ite_eq_right hT, mul_zero,
      coeff_spinorHeckeOp hq]
    have h1 : scaleMat q T ≠ 0 := fun h0 ↦ hT <| by
      have hn : T.n = 0 := (Nat.mul_eq_zero.mp (congrArg HalfIntSym2Pos.n h0)).resolve_left hq.ne'
      have hm : T.m = 0 := (Nat.mul_eq_zero.mp (congrArg HalfIntSym2Pos.m h0)).resolve_left hq.ne'
      ext <;> simp [hn, hm, HalfIntSym2Pos.r_eq_zero_of_m_eq_zero hm]
    have h2 : (if hm : q ∣ T.m then (SiegelQExp.C η).coeff (divMMat q T hm) else 0) = 0 := by
      split_ifs with hm
      · have hne : divMMat q T hm ≠ 0 := fun h0 ↦ hT <| by
          have hn : T.n = 0 :=
            (Nat.mul_eq_zero.mp (congrArg HalfIntSym2Pos.n h0)).resolve_left hq.ne'
          have hm0 : T.m = 0 := by
            rw [← Nat.mul_div_cancel' hm, show T.m / q = 0 from congrArg HalfIntSym2Pos.m h0,
              mul_zero]
          ext <;> simp [hn, hm0, HalfIntSym2Pos.r_eq_zero_of_m_eq_zero hm0]
        simp [hne]
      · rfl
    have h3 : (∑ c : Fin q,
        if hc : (q : ℤ) ∣ shearN c.1 T then
          (SiegelQExp.C η).coeff (shearDivNMat hq c.1 T hc) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with hc
      · have hne : shearDivNMat hq c.1 T hc ≠ 0 := fun h0 ↦ hT <| by
          have hm0 : T.m = 0 :=
            (Nat.mul_eq_zero.mp (congrArg HalfIntSym2Pos.m h0)).resolve_left hq.ne'
          have hr0 : T.r = 0 := HalfIntSym2Pos.r_eq_zero_of_m_eq_zero hm0
          have hn0 : T.n = 0 := by
            have hdiv0 : (shearN c.1 T / (q : ℤ)).toNat = 0 := congrArg HalfIntSym2Pos.n h0
            have hnn := Int.ediv_nonneg (shearN_nonneg c.1 T) (Int.natCast_nonneg q)
            have hdivz : shearN c.1 T / (q : ℤ) = 0 := by
              have := Int.toNat_of_nonneg hnn; omega
            have hmul := Int.mul_ediv_cancel' hc
            have hsh : shearN c.1 T = (T.n : ℤ) := by simp [shearN_eq, hm0, hr0]
            rw [hdivz, mul_zero, hsh] at hmul
            exact_mod_cast hmul.symm
          ext <;> simp [hn0, hr0, hm0]
        simp [hne]
      · rfl
    have h4 : (if hall : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
        (q : R) ^ (2 * k - 3) * χq ^ 2 *
          (SiegelQExp.C η).coeff (divAllMat hq T hall.1 hall.2.1 hall.2.2) else 0) = 0 := by
      split_ifs with hall
      · have hne : divAllMat hq T hall.1 hall.2.1 hall.2.2 ≠ 0 := fun h0 ↦ hT <| by
          have hs := scaleMat_divAllMat hq T hall.1 hall.2.1 hall.2.2
          rw [h0] at hs; rw [← hs]; ext <;> simp
        simp [hne]
      · rfl
    rw [SiegelQExp.coeff_C, ite_eq_right h1, h2, h3, h4]; ring

private def cuspidalEigenCoeffAux (k : ℕ) (χq lam : R) {q : ℕ} (hq : 2 ≤ q)
    (seed : HalfIntSym2Pos → R) (T' : HalfIntSym2Pos) : R :=
  if hpos : 0 < T'.disc4 then
    if hall : q ∣ T'.n ∧ (q : ℤ) ∣ T'.r ∧ q ∣ T'.m then
      let hq0 : 0 < q := by omega
      let T : HalfIntSym2Pos := divAllMat hq0 T' hall.1 hall.2.1 hall.2.2
      have hdisc_lt : T.disc4 < T'.disc4 := by
        have hmul : q ^ 2 * T.disc4 = T'.disc4 :=
          disc4_divAllMat_mul hq0 T' hall.1 hall.2.1 hall.2.2
        have hT_pos : 0 < T.disc4 := by
          by_contra h0
          have hz : T.disc4 = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hmul; omega
        have hq2 : 2 ≤ q ^ 2 := by nlinarith
        nlinarith
      lam * cuspidalEigenCoeffAux k χq lam hq seed T -
        (q : R) ^ (k - 2) * χq *
          ((if hm : q ∣ T.m then
            have hdiscM : (divMMat q T hm).disc4 < T'.disc4 := by rw [disc4_divMMat]; exact hdisc_lt
            cuspidalEigenCoeffAux k χq lam hq seed (divMMat q T hm)
          else 0) +
          ∑ c : Fin q,
            (if hc : (q : ℤ) ∣ shearN c.1 T then
              have hdiscS : (shearDivNMat hq0 c.1 T hc).disc4 < T'.disc4 := by
                rw [disc4_shearDivNMat]; exact hdisc_lt
              cuspidalEigenCoeffAux k χq lam hq seed (shearDivNMat hq0 c.1 T hc)
            else 0)) -
        (if hallT : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
          have hdiscA : (divAllMat hq0 T hallT.1 hallT.2.1 hallT.2.2).disc4 < T'.disc4 := by
            have hmT := disc4_divAllMat_mul hq0 T hallT.1 hallT.2.1 hallT.2.2
            have hq2 : 1 ≤ q ^ 2 := by nlinarith
            have hle : (divAllMat hq0 T hallT.1 hallT.2.1 hallT.2.2).disc4 ≤ T.disc4 := by nlinarith
            exact lt_of_le_of_lt hle hdisc_lt
          (q : R) ^ (2 * k - 3) * χq ^ 2 *
            cuspidalEigenCoeffAux k χq lam hq seed
              (divAllMat hq0 T hallT.1 hallT.2.1 hallT.2.2)
        else 0)
    else seed T'
  else 0
termination_by T'.disc4

/-- Explicit formal cuspidal $T_{\mathrm{spin}, k, \chi}(q)$-eigenform with prescribed eigenvalue
$\lambda \in R$ and arbitrary $q$-primitive seed values on $\Lambda_2^{>0}$, constructed by
well-founded recursion on $\mathrm{disc}_4(T)$. -/
def cuspidalEigenformOfSeed (k : ℕ) (χq lam : R) {q : ℕ} (hq : 2 ≤ q)
    (seed : HalfIntSym2Pos → R) : SiegelQExp R :=
  ⟨cuspidalEigenCoeffAux k χq lam hq seed⟩

/-- `cuspidalEigenformOfSeed` is cuspidal. -/
theorem isCuspidal_cuspidalEigenformOfSeed (k : ℕ) (χq lam : R) {q : ℕ} (hq : 2 ≤ q)
    (seed : HalfIntSym2Pos → R) :
    SiegelQExp.IsCuspidal (cuspidalEigenformOfSeed k χq lam hq seed) := by
  intro T hT
  have h0 : ¬ 0 < T.disc4 := fun hpos ↦ hT ((HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mpr hpos)
  change cuspidalEigenCoeffAux k χq lam hq seed T = 0
  rw [cuspidalEigenCoeffAux, dite_eq_right h0]

/-- On any $q$-primitive positive-definite matrix $T \in \Lambda_2^{>0}$,
`cuspidalEigenformOfSeed` agrees with `seed T`. -/
theorem coeff_cuspidalEigenformOfSeed_of_primitive (k : ℕ) (χq lam : R) {q : ℕ} (hq : 2 ≤ q)
    (seed : HalfIntSym2Pos → R) {T : HalfIntSym2Pos} (hT : T.IsPosDef)
    (hprim : ¬ (q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m)) :
    (cuspidalEigenformOfSeed k χq lam hq seed).coeff T = seed T := by
  have hpos : 0 < T.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mp hT
  change cuspidalEigenCoeffAux k χq lam hq seed T = seed T
  rw [cuspidalEigenCoeffAux, dite_eq_left hpos, dite_eq_right hprim]

/-- `cuspidalEigenformOfSeed` is an exact `spinorHeckeOp`-eigenform with eigenvalue $\lambda$. -/
theorem spinorHeckeOp_cuspidalEigenformOfSeed (k : ℕ) (χq lam : R) {q : ℕ} (hq : 2 ≤ q)
    (seed : HalfIntSym2Pos → R) :
    spinorHeckeOp k χq q (cuspidalEigenformOfSeed k χq lam hq seed) =
      lam • cuspidalEigenformOfSeed k χq lam hq seed := by
  have hq0 : 0 < q := by omega
  ext T
  by_cases hT : T.IsPosDef
  · have hdisc_pos : 0 < T.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mp hT
    have hscale_pos : 0 < (scaleMat q T).disc4 := by
      rw [disc4_scaleMat]; exact Nat.mul_pos (pow_pos hq0 2) hdisc_pos
    have hall_scale : q ∣ (scaleMat q T).n ∧ (q : ℤ) ∣ (scaleMat q T).r ∧
        q ∣ (scaleMat q T).m := ⟨dvd_mul_right q T.n, dvd_mul_right (q : ℤ) T.r,
          dvd_mul_right q T.m⟩
    have hdiv_scale : divAllMat hq0 (scaleMat q T) hall_scale.1 hall_scale.2.1 hall_scale.2.2 =
        T := by
      ext
      · exact Nat.mul_div_right T.n hq0
      · exact Int.mul_ediv_cancel_left T.r (Int.natCast_ne_zero.mpr hq0.ne')
      · exact Nat.mul_div_right T.m hq0
    rw [coeff_spinorHeckeOp hq0, SiegelQExp.coeff_smul]
    set F := cuspidalEigenformOfSeed k χq lam hq seed
    have hscale_eval :
        F.coeff (scaleMat q T) =
          lam * F.coeff T -
            (q : R) ^ (k - 2) * χq *
              ((if hm : q ∣ T.m then F.coeff (divMMat q T hm) else 0) +
                ∑ c : Fin q,
                  (if hc : (q : ℤ) ∣ shearN c.1 T then
                    F.coeff (shearDivNMat hq0 c.1 T hc) else 0)) -
            (if hallT : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
              (q : R) ^ (2 * k - 3) * χq ^ 2 *
                F.coeff (divAllMat hq0 T hallT.1 hallT.2.1 hallT.2.2) else 0) := by
      change cuspidalEigenCoeffAux k χq lam hq seed (scaleMat q T) = _
      rw [cuspidalEigenCoeffAux, dite_eq_left hscale_pos, dite_eq_left hall_scale]
      dsimp only; simp only [hdiv_scale]; rfl
    rw [hscale_eval]; ring
  · have hcusp := isCuspidal_cuspidalEigenformOfSeed k χq lam hq seed
    rw [isCuspidal_spinorHeckeOp hq0 k χq hcusp T hT, SiegelQExp.coeff_smul, hcusp T hT, mul_zero]

/-- Two `cuspidalEigenformOfSeed` expansions sharing the same seed and congruent eigenvalues
modulo an ideal $I \subseteq R$ are congruent modulo $I$ on all of $\Lambda_2^+$. -/
theorem cuspidalEigenformOfSeed_congruence (k : ℕ) (χq lam₁ lam₂ : R) {q : ℕ} (hq : 2 ≤ q)
    (seed : HalfIntSym2Pos → R) (I : Ideal R) (hlam : lam₁ - lam₂ ∈ I) :
    ∀ T : HalfIntSym2Pos,
      (cuspidalEigenformOfSeed k χq lam₁ hq seed).coeff T -
        (cuspidalEigenformOfSeed k χq lam₂ hq seed).coeff T ∈ I := by
  have hq0 : 0 < q := by omega
  suffices ∀ d : ℕ, ∀ T : HalfIntSym2Pos, T.disc4 = d →
      (cuspidalEigenformOfSeed k χq lam₁ hq seed).coeff T -
        (cuspidalEigenformOfSeed k χq lam₂ hq seed).coeff T ∈ I from
    fun T ↦ this T.disc4 T rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T' hTd
    by_cases hpos : 0 < T'.disc4
    · by_cases hall : q ∣ T'.n ∧ (q : ℤ) ∣ T'.r ∧ q ∣ T'.m
      · let T := divAllMat hq0 T' hall.1 hall.2.1 hall.2.2
        have hdisc_lt : T.disc4 < d := by
          have hmul := disc4_divAllMat_mul hq0 T' hall.1 hall.2.1 hall.2.2
          have hT_pos : 0 < T.disc4 := by
            by_contra h0
            have hz : T.disc4 = 0 := Nat.eq_zero_of_not_pos h0
            rw [hz, mul_zero] at hmul; omega
          have hq2 : 2 ≤ q ^ 2 := by nlinarith
          nlinarith
        change cuspidalEigenCoeffAux k χq lam₁ hq seed T' -
          cuspidalEigenCoeffAux k χq lam₂ hq seed T' ∈ I
        rw [cuspidalEigenCoeffAux, dite_eq_left hpos, dite_eq_left hall,
          cuspidalEigenCoeffAux, dite_eq_left hpos, dite_eq_left hall]
        dsimp only
        set F₁ := cuspidalEigenformOfSeed k χq lam₁ hq seed
        set F₂ := cuspidalEigenformOfSeed k χq lam₂ hq seed
        set t1₁ := (q : R) ^ (k - 2) * χq *
          ((if hm : q ∣ T.m then F₁.coeff (divMMat q T hm) else 0) +
            ∑ c : Fin q,
              if hc : (q : ℤ) ∣ shearN c.1 T then F₁.coeff (shearDivNMat hq0 c.1 T hc) else 0)
        set t1₂ := (q : R) ^ (k - 2) * χq *
          ((if hm : q ∣ T.m then F₂.coeff (divMMat q T hm) else 0) +
            ∑ c : Fin q,
              if hc : (q : ℤ) ∣ shearN c.1 T then F₂.coeff (shearDivNMat hq0 c.1 T hc) else 0)
        set t2₁ := if hallT : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
          (q : R) ^ (2 * k - 3) * χq ^ 2 *
            F₁.coeff (divAllMat hq0 T hallT.1 hallT.2.1 hallT.2.2) else 0
        set t2₂ := if hallT : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
          (q : R) ^ (2 * k - 3) * χq ^ 2 *
            F₂.coeff (divAllMat hq0 T hallT.1 hallT.2.1 hallT.2.2) else 0
        have hterm0 : lam₁ * F₁.coeff T - lam₂ * F₂.coeff T ∈ I := by
          have hsp : lam₁ * F₁.coeff T - lam₂ * F₂.coeff T =
              (lam₁ - lam₂) * F₁.coeff T + lam₂ * (F₁.coeff T - F₂.coeff T) := by ring
          rw [hsp]
          exact I.add_mem (I.mul_mem_right _ hlam)
            (I.mul_mem_left _ (ih T.disc4 hdisc_lt T rfl))
        have hterm1 : t1₁ - t1₂ ∈ I := by
          change _ * (_ + _) - _ * (_ + _) ∈ I
          rw [← mul_sub]
          refine I.mul_mem_left _ ?_
          have hadd_sub : ∀ x₁ y₁ x₂ y₂ : R, (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) :=
            fun _ _ _ _ ↦ by ring
          rw [hadd_sub]
          refine I.add_mem ?_ ?_
          · split_ifs with hm
            · refine ih (divMMat q T hm).disc4 ?_ _ rfl; rw [disc4_divMMat]; exact hdisc_lt
            · simp
          · rw [← Finset.sum_sub_distrib]
            refine I.sum_mem fun c _ ↦ ?_
            split_ifs with hc
            · refine ih (shearDivNMat hq0 c.1 T hc).disc4 ?_ _ rfl
              rw [disc4_shearDivNMat]; exact hdisc_lt
            · simp
        have hterm2 : t2₁ - t2₂ ∈ I := by
          change (if hallT : _ then _ else 0) - (if hallT : _ then _ else 0) ∈ I
          split_ifs with hallT
          · rw [← mul_sub]
            refine I.mul_mem_left _ (ih (divAllMat hq0 T hallT.1 hallT.2.1 hallT.2.2).disc4 ?_
              _ rfl)
            have hmT := disc4_divAllMat_mul hq0 T hallT.1 hallT.2.1 hallT.2.2
            have hq2 : 1 ≤ q ^ 2 := by nlinarith
            have hle : (divAllMat hq0 T hallT.1 hallT.2.1 hallT.2.2).disc4 ≤ T.disc4 := by nlinarith
            exact lt_of_le_of_lt hle hdisc_lt
          · simp
        have hcomb : (lam₁ * F₁.coeff T - t1₁ - t2₁) - (lam₂ * F₂.coeff T - t1₂ - t2₂) =
            (lam₁ * F₁.coeff T - lam₂ * F₂.coeff T) - (t1₁ - t1₂) - (t2₁ - t2₂) := by ring
        change (lam₁ * F₁.coeff T - t1₁ - t2₁) - (lam₂ * F₂.coeff T - t1₂ - t2₂) ∈ I
        rw [hcomb]
        exact I.sub_mem (I.sub_mem hterm0 hterm1) hterm2
      · change cuspidalEigenCoeffAux k χq lam₁ hq seed T' -
          cuspidalEigenCoeffAux k χq lam₂ hq seed T' ∈ I
        rw [cuspidalEigenCoeffAux, dite_eq_left hpos, dite_eq_right hall,
          cuspidalEigenCoeffAux, dite_eq_left hpos, dite_eq_right hall, sub_self]
        exact I.zero_mem
    · change cuspidalEigenCoeffAux k χq lam₁ hq seed T' -
        cuspidalEigenCoeffAux k χq lam₂ hq seed T' ∈ I
      rw [cuspidalEigenCoeffAux, dite_eq_right hpos,
        cuspidalEigenCoeffAux, dite_eq_right hpos, sub_self]
      exact I.zero_mem

/-- **Concrete Non-Vacuity and Exact Exponent Sharpness over $\mathbb{Z}$**: for every prime $p$,
every prime $q$, every exponent $r \ge 0$, every scalar weight $k \ge 2$, and every $\chi_q \in
\mathbb{Z}$, there exist explicit integral expansions $E, F \in \mathbb{Z}\llbracket \Lambda_2^+
\rrbracket$ with regular constant term $\Phi_0(E) = p^r$, primitive cuspidal $F$, full
$\Lambda_2^+$-congruence modulo $(p)^r$, and exact spinor eigenvalue difference
$p^r \in (p)^r \setminus (p)^{r + 1}$. -/
theorem exists_congruent_cuspidal_siegel_pair_int
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (r : ℕ) {k : ℕ} (hk : 2 ≤ k) (χq : ℤ) :
    ∃ (E F : SiegelQExp ℤ) (lamE aF : ℤ),
      SiegelQExp.phi0 E = (p : ℤ) ^ r ∧
      IsRegular (SiegelQExp.phi0 E) ∧
      SiegelQExp.IsCuspidal F ∧
      F.coeff HalfIntSym2Pos.diagOne = 1 ∧
      spinorHeckeOp k χq q E = lamE • E ∧
      spinorHeckeOp k χq q F = aF • F ∧
      SiegelQExp.map (Ideal.Quotient.mk ((Ideal.span {(p : ℤ)}) ^ r)) F =
        SiegelQExp.map (Ideal.Quotient.mk ((Ideal.span {(p : ℤ)}) ^ r)) E ∧
      aF - siegelEisensteinEigenvalue k χq q ∈ (Ideal.span {(p : ℤ)}) ^ r ∧
      aF - siegelEisensteinEigenvalue k χq q ∉ (Ideal.span {(p : ℤ)}) ^ (r + 1) := by
  let lamE : ℤ := siegelEisensteinEigenvalue k χq q
  let aF : ℤ := lamE + (p : ℤ) ^ r
  let seed : HalfIntSym2Pos → ℤ := fun _ ↦ 1
  let E_cusp : SiegelQExp ℤ := cuspidalEigenformOfSeed k χq lamE hq.two_le seed
  let E : SiegelQExp ℤ := SiegelQExp.C ((p : ℤ) ^ r) + E_cusp
  let F : SiegelQExp ℤ := cuspidalEigenformOfSeed k χq aF hq.two_le seed
  have hE_cusp : SiegelQExp.IsCuspidal E_cusp :=
    isCuspidal_cuspidalEigenformOfSeed k χq lamE hq.two_le seed
  have hF_cusp : SiegelQExp.IsCuspidal F :=
    isCuspidal_cuspidalEigenformOfSeed k χq aF hq.two_le seed
  have hphi0_E : SiegelQExp.phi0 E = (p : ℤ) ^ r := by
    change SiegelQExp.phi0 (SiegelQExp.C ((p : ℤ) ^ r) + E_cusp) = (p : ℤ) ^ r
    rw [map_add, SiegelQExp.phi0_eq_zero_of_isCuspidal hE_cusp, add_zero]
    exact SiegelQExp.coeff_C_zero _
  have hη_ne : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hnot_dvd : ¬ (q ∣ HalfIntSym2Pos.diagOne.n ∧
      (q : ℤ) ∣ HalfIntSym2Pos.diagOne.r ∧ q ∣ HalfIntSym2Pos.diagOne.m) := fun h ↦
    hq.not_dvd_one h.1
  have hF_one : F.coeff HalfIntSym2Pos.diagOne = 1 :=
    coeff_cuspidalEigenformOfSeed_of_primitive k χq aF hq.two_le seed
      HalfIntSym2Pos.isPosDef_diagOne hnot_dvd
  have hE_eig : spinorHeckeOp k χq q E = lamE • E := by
    change spinorHeckeOp k χq q (SiegelQExp.C ((p : ℤ) ^ r) + E_cusp) =
      lamE • (SiegelQExp.C ((p : ℤ) ^ r) + E_cusp)
    rw [map_add, spinorHeckeOp_C hq.pos hk χq ((p : ℤ) ^ r),
      spinorHeckeOp_cuspidalEigenformOfSeed, smul_add]
  have hF_eig : spinorHeckeOp k χq q F = aF • F :=
    spinorHeckeOp_cuspidalEigenformOfSeed k χq aF hq.two_le seed
  have hpr_mem : (p : ℤ) ^ r ∈ (Ideal.span {(p : ℤ)}) ^ r := by
    rw [Ideal.span_singleton_pow]; exact Ideal.subset_span rfl
  have hdiff_mem : aF - lamE ∈ (Ideal.span {(p : ℤ)}) ^ r := by
    have : aF - lamE = (p : ℤ) ^ r := by ring
    rw [this]; exact hpr_mem
  have hcong : SiegelQExp.map (Ideal.Quotient.mk ((Ideal.span {(p : ℤ)}) ^ r)) F =
      SiegelQExp.map (Ideal.Quotient.mk ((Ideal.span {(p : ℤ)}) ^ r)) E := by
    rw [SiegelQExp.map_quotientMk_eq_iff]
    intro T
    have hcusp_cong := cuspidalEigenformOfSeed_congruence k χq aF lamE hq.two_le seed
      ((Ideal.span {(p : ℤ)}) ^ r) hdiff_mem T
    change F.coeff T - ((SiegelQExp.C ((p : ℤ) ^ r)).coeff T + E_cusp.coeff T) ∈
      (Ideal.span {(p : ℤ)}) ^ r
    have hsp : F.coeff T - ((SiegelQExp.C ((p : ℤ) ^ r)).coeff T + E_cusp.coeff T) =
        (F.coeff T - E_cusp.coeff T) - (SiegelQExp.C ((p : ℤ) ^ r)).coeff T := by ring
    rw [hsp]
    refine ((Ideal.span {(p : ℤ)}) ^ r).sub_mem hcusp_cong ?_
    by_cases hT0 : T = 0
    · subst hT0; simpa using hpr_mem
    · simp [hT0]
  have hnot_mem : aF - lamE ∉ (Ideal.span {(p : ℤ)}) ^ (r + 1) := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hsub : aF - lamE = (p : ℤ) ^ r := by ring
    rw [hsub]
    rintro ⟨c, hc⟩
    rw [pow_succ, mul_assoc] at hc
    have h1 : (1 : ℤ) = (p : ℤ) * c :=
      mul_left_cancel₀ hη_ne (by simpa using hc : (p : ℤ) ^ r * 1 = (p : ℤ) ^ r * ((p : ℤ) * c))
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨c, h1⟩)
  exact ⟨E, F, lamE, aF, hphi0_E, isRegular_iff_ne_zero.mpr (hphi0_E ▸ hη_ne), hF_cusp, hF_one,
    hE_eig, hF_eig, hcong, hdiff_mem, hnot_mem⟩

/-- **Sharpness of Regularity (`IsRegular η`)**: over $\mathcal{O} = \mathbb{Z}/4\mathbb{Z}$ with
maximal ideal $\mathfrak{p} = (2)$ and $r = 2$, the nonzero zero-divisor $\eta = \overline{2}$
admits a $T_{\mathrm{spin}, k, \chi}(q)$-eigenform $E$ and a primitive cuspidal eigenform $F$
congruent to $E$ modulo $\mathfrak{p}^2 = (0)$ on $\Lambda_2^{>0}$ whose spinor eigenvalue differs
from $\lambda_{\mathrm{Siegel}}(k, \chi_q, q)$ by $\overline{2} \notin \mathfrak{p}^2$. -/
theorem spinor_congruence_fails_without_regular_constantTerm
    {q : ℕ} (hq : q.Prime) {k : ℕ} (hk : 2 ≤ k) (χq : ZMod 4) :
    let 𝔭 : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    ∃ (E F : SiegelQExp (ZMod 4)) (lamE aF : ZMod 4),
      SiegelQExp.phi0 E = (2 : ZMod 4) ∧
      SiegelQExp.phi0 E ≠ 0 ∧
      SiegelQExp.IsCuspidal F ∧
      F.coeff HalfIntSym2Pos.diagOne = 1 ∧
      spinorHeckeOp k χq q E = lamE • E ∧
      spinorHeckeOp k χq q F = aF • F ∧
      (∀ T : HalfIntSym2Pos, T.IsPosDef → F.coeff T - E.coeff T ∈ 𝔭 ^ 2) ∧
      aF - siegelEisensteinEigenvalue k χq q ∉ 𝔭 ^ 2 := by
  intro 𝔭
  let lam0 : ZMod 4 := siegelEisensteinEigenvalue k χq q
  let lamBad : ZMod 4 := lam0 + (2 : ZMod 4)
  let seed : HalfIntSym2Pos → ZMod 4 := fun _ ↦ 1
  let F : SiegelQExp (ZMod 4) := cuspidalEigenformOfSeed k χq lamBad hq.two_le seed
  let E : SiegelQExp (ZMod 4) := SiegelQExp.C (2 : ZMod 4) + F
  have hF_cusp : SiegelQExp.IsCuspidal F :=
    isCuspidal_cuspidalEigenformOfSeed k χq lamBad hq.two_le seed
  have hF_eig : spinorHeckeOp k χq q F = lamBad • F :=
    spinorHeckeOp_cuspidalEigenformOfSeed k χq lamBad hq.two_le seed
  have h2_mul : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by
    change ((2 * 2 : ℕ) : ZMod 4) = 0; exact ZMod.natCast_self 4
  have hC_eig : spinorHeckeOp k χq q (SiegelQExp.C (2 : ZMod 4)) =
      lamBad • SiegelQExp.C (2 : ZMod 4) := by
    rw [spinorHeckeOp_C hq.pos hk χq (2 : ZMod 4)]
    ext T
    by_cases hT : T = 0
    · subst hT
      simp only [SiegelQExp.coeff_smul, SiegelQExp.coeff_C_zero, lamBad, lam0, add_mul, h2_mul,
        add_zero]
    · simp [hT]
  have hE_eig : spinorHeckeOp k χq q E = lamBad • E := by
    change spinorHeckeOp k χq q (SiegelQExp.C (2 : ZMod 4) + F) =
      lamBad • (SiegelQExp.C (2 : ZMod 4) + F)
    rw [map_add, hC_eig, hF_eig, smul_add]
  have hphi0_E : SiegelQExp.phi0 E = (2 : ZMod 4) := by
    change SiegelQExp.phi0 (SiegelQExp.C (2 : ZMod 4) + F) = (2 : ZMod 4)
    rw [map_add, SiegelQExp.phi0_eq_zero_of_isCuspidal hF_cusp, add_zero]
    exact SiegelQExp.coeff_C_zero _
  have h2_ne0 : (2 : ZMod 4) ≠ 0 := fun h ↦ by
    have hdvd : 4 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 4).mp h; omega
  have hnot_dvd : ¬ (q ∣ HalfIntSym2Pos.diagOne.n ∧
      (q : ℤ) ∣ HalfIntSym2Pos.diagOne.r ∧ q ∣ HalfIntSym2Pos.diagOne.m) := fun h ↦
    hq.not_dvd_one h.1
  have hF_one : F.coeff HalfIntSym2Pos.diagOne = 1 :=
    coeff_cuspidalEigenformOfSeed_of_primitive k χq lamBad hq.two_le seed
      HalfIntSym2Pos.isPosDef_diagOne hnot_dvd
  have hp2_bot : 𝔭 ^ 2 = ⊥ := by
    change (Ideal.span {(2 : ZMod 4)}) ^ 2 = ⊥
    rw [Ideal.span_singleton_pow, sq, h2_mul, Ideal.span_singleton_zero]
  refine ⟨E, F, lamBad, lamBad, hphi0_E, hphi0_E ▸ h2_ne0, hF_cusp, hF_one, hE_eig, hF_eig, ?_, ?_⟩
  · intro T hT
    have hT0 : T ≠ 0 := fun h0 ↦ by
      subst h0
      have hdisc : ((0 : HalfIntSym2Pos).disc4 : ℤ) = 0 := by rw [HalfIntSym2Pos.disc4_cast]; simp
      have hpos := (HalfIntSym2Pos.isPosDef_iff_disc4_pos 0).mp hT; omega
    change F.coeff T - ((SiegelQExp.C (2 : ZMod 4)).coeff T + F.coeff T) ∈ 𝔭 ^ 2
    rw [SiegelQExp.coeff_C, ite_eq_right hT0, zero_add, sub_self]
    exact (𝔭 ^ 2).zero_mem
  · rw [hp2_bot, Ideal.mem_bot]
    have hsub : lamBad - lam0 = (2 : ZMod 4) := by ring
    rw [hsub]; exact h2_ne0

/-- **Sharpness of $\mathfrak{p}$-Primitivity ($a(T_0; F) \notin \mathfrak{p}$)**: over
$\mathcal{O} = \mathbb{Z}$, for any primes $p, q$, $r \ge 1$, and $k \ge 2$, dropping
$\mathfrak{p}$-primitivity allows a nonzero cuspidal eigenform $F = p^r \cdot F_0$ (with
$a(I_2; F) = p^r \ne 0$ and every coefficient in $(p)$) congruent to $E = C(p^r)$ modulo $(p)^r$ on
all of $\Lambda_2^+$ whose spinor eigenvalue differs from $\lambda_{\mathrm{Siegel}}(k, \chi_q, q)$
by $1 \notin (p)$. -/
theorem spinor_congruence_fails_without_primitivity
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (r : ℕ) (hr : 1 ≤ r) {k : ℕ} (hk : 2 ≤ k) (χq : ℤ) :
    ∃ (E F : SiegelQExp ℤ) (lamE aF : ℤ),
      SiegelQExp.phi0 E = (p : ℤ) ^ r ∧
      IsRegular (SiegelQExp.phi0 E) ∧
      SiegelQExp.IsCuspidal F ∧
      F.coeff HalfIntSym2Pos.diagOne = (p : ℤ) ^ r ∧
      F ≠ 0 ∧
      (∀ T : HalfIntSym2Pos, F.coeff T ∈ Ideal.span {(p : ℤ)}) ∧
      spinorHeckeOp k χq q E = lamE • E ∧
      spinorHeckeOp k χq q F = aF • F ∧
      SiegelQExp.map (Ideal.Quotient.mk ((Ideal.span {(p : ℤ)}) ^ r)) F =
        SiegelQExp.map (Ideal.Quotient.mk ((Ideal.span {(p : ℤ)}) ^ r)) E ∧
      aF - siegelEisensteinEigenvalue k χq q ∉ Ideal.span {(p : ℤ)} := by
  let lamE : ℤ := siegelEisensteinEigenvalue k χq q
  let aF : ℤ := lamE + 1
  let seed : HalfIntSym2Pos → ℤ := fun _ ↦ 1
  let E : SiegelQExp ℤ := SiegelQExp.C ((p : ℤ) ^ r)
  let F₀ : SiegelQExp ℤ := cuspidalEigenformOfSeed k χq aF hq.two_le seed
  let F : SiegelQExp ℤ := ((p : ℤ) ^ r) • F₀
  have hη_ne : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hF_cusp : SiegelQExp.IsCuspidal F :=
    SiegelQExp.isCuspidal_smul ((p : ℤ) ^ r)
      (isCuspidal_cuspidalEigenformOfSeed k χq aF hq.two_le seed)
  have hnot_dvd : ¬ (q ∣ HalfIntSym2Pos.diagOne.n ∧
      (q : ℤ) ∣ HalfIntSym2Pos.diagOne.r ∧ q ∣ HalfIntSym2Pos.diagOne.m) := fun h ↦
    hq.not_dvd_one h.1
  have hF_diag : F.coeff HalfIntSym2Pos.diagOne = (p : ℤ) ^ r := by
    change (p : ℤ) ^ r * F₀.coeff HalfIntSym2Pos.diagOne = (p : ℤ) ^ r
    rw [coeff_cuspidalEigenformOfSeed_of_primitive k χq aF hq.two_le seed
      HalfIntSym2Pos.isPosDef_diagOne hnot_dvd, mul_one]
  have hF_ne0 : F ≠ 0 := fun h0 ↦ hη_ne (hF_diag ▸ congrArg (fun G : SiegelQExp ℤ ↦
    G.coeff HalfIntSym2Pos.diagOne) h0)
  have hE_eig : spinorHeckeOp k χq q E = lamE • E := spinorHeckeOp_C hq.pos hk χq ((p : ℤ) ^ r)
  have hF_eig : spinorHeckeOp k χq q F = aF • F := by
    change spinorHeckeOp k χq q (((p : ℤ) ^ r) • F₀) = aF • (((p : ℤ) ^ r) • F₀)
    rw [map_smul, spinorHeckeOp_cuspidalEigenformOfSeed, smul_comm]
  have hpr_mem : (p : ℤ) ^ r ∈ (Ideal.span {(p : ℤ)}) ^ r := by
    rw [Ideal.span_singleton_pow]; exact Ideal.subset_span rfl
  have hF_mem_p : ∀ T : HalfIntSym2Pos, F.coeff T ∈ Ideal.span {(p : ℤ)} := fun T ↦ by
    change (p : ℤ) ^ r * F₀.coeff T ∈ Ideal.span {(p : ℤ)}
    have hpow_le : (Ideal.span {(p : ℤ)}) ^ r ≤ Ideal.span {(p : ℤ)} :=
      Ideal.pow_le_self (by omega)
    exact (Ideal.span {(p : ℤ)}).mul_mem_right _ (hpow_le hpr_mem)
  have hcong : SiegelQExp.map (Ideal.Quotient.mk ((Ideal.span {(p : ℤ)}) ^ r)) F =
      SiegelQExp.map (Ideal.Quotient.mk ((Ideal.span {(p : ℤ)}) ^ r)) E := by
    rw [SiegelQExp.map_quotientMk_eq_iff]
    intro T
    refine ((Ideal.span {(p : ℤ)}) ^ r).sub_mem ?_ ?_
    · change (p : ℤ) ^ r * F₀.coeff T ∈ (Ideal.span {(p : ℤ)}) ^ r
      exact ((Ideal.span {(p : ℤ)}) ^ r).mul_mem_right _ hpr_mem
    · by_cases hT0 : T = 0
      · subst hT0; simpa [E] using hpr_mem
      · simp [E, hT0]
  have hnot_mem : aF - lamE ∉ Ideal.span {(p : ℤ)} := by
    have h1 : aF - lamE = 1 := by ring
    rw [h1, Ideal.mem_span_singleton]
    intro hdvd; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  have hphi0_E : SiegelQExp.phi0 E = (p : ℤ) ^ r := SiegelQExp.coeff_C_zero _
  exact ⟨E, F, lamE, aF, hphi0_E, isRegular_iff_ne_zero.mpr (hphi0_E ▸ hη_ne), hF_cusp, hF_diag,
    hF_ne0, hF_mem_p, hE_eig, hF_eig, hcong, hnot_mem⟩

end RealizationAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral

end
