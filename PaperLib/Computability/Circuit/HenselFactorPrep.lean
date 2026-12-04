/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Monicization, Coprime Specialization, and Homogenization for Hensel Lifting

This module prepares a multivariate polynomial factorization $f = g^e h$ in $F[X_0, \dots, X_m]$
over a field $F$ of characteristic zero (with $\mathrm{IsRelPrime}\ g\ h$ and $\deg g \ge 1$) for
single-factor bivariate Hensel lifting:

1. A linear shear $X_{i+1} \mapsto X_{i+1} + \alpha_i X_0$ monicizes $g$ in $Y = X_0$ to degree
   $d = \deg g$ while giving $h$ a nonzero constant leading coefficient in $Y$.
2. Gauss's lemma over the UFD $F[X_1, \dots, X_m]$ and nonvanishing of the Sylvester resultant
   produce a translation point $\beta \in F^m$ where the specialized univariate factors
   $g_0(Y), h_0(Y) \in F[Y]$ remain coprime.
3. Homogenizing $X_i \mapsto \beta_i + t X_i$ yields bivariate polynomials $G, H \in (R[t])[Y]$
   with $G$ monic of $Y$-degree $d$, $t$-degree at most $d$, Bézout inverse $u_0 \in F[Y]$ modulo
   $(t, G)$, and explicit affine recovery of $g$ from $G|_{t=1}$.

## Main definitions

* `PaperLib.Computability.affineShiftFwd`, `PaperLib.Computability.affineShiftInv`: mutually
  inverse affine changes of variables $(Y, X_i) \leftrightarrow (Y, \beta_i + \alpha_i Y + X_i)$.
* `PaperLib.Computability.bivarHomLift`: the $F$-algebra homomorphism
  $F[X_0, \dots, X_m] \to (F[X_1, \dots, X_m][t])[Y]$ sending $X_0 \mapsto Y$ and
  $X_{i+1} \mapsto \beta_i + \alpha_i Y + t X_i$.

## Main results

* `PaperLib.Computability.isCoprime_fractionRing_of_isRelPrime`: Gauss's lemma transferring
  `IsRelPrime` in $R[Y]$ (over a UFD $R$) to `IsCoprime` over `FractionRing R`.
* `PaperLib.Computability.exists_bivar_hensel_prep`: existence of $(\alpha, \beta, c, G, H, u_0)$
  satisfying all monicity, degree, factorization, coprimality, and affine-recovery properties.

## References

* E. Kaltofen (1987), *Single-factor Hensel lifting and its application to the straight-line
  complexity of certain polynomials*, in Proceedings of the Nineteenth Annual ACM Symposium on
  Theory of Computing (STOC '87), pp. 443–452, `doi:10.1145/28395.28443`.
* P. Bürgisser (2000), *Completeness and Reduction in Algebraic Complexity Theory*, Algorithms and
  Computation in Mathematics, vol. 7, Springer, Section 7.2, `doi:10.1007/978-3-662-04179-6`.
-/

public section

namespace PaperLib.Computability

open scoped BigOperators

/-! ### Affine variable changes and bivariate homogenization map -/

/-- Forward affine change of variables on `Fin (m + 1)`:
`X 0 ↦ X 0` and `X i.succ ↦ C (β i) + C (α i) * X 0 + X i.succ`. -/
noncomputable def affineShiftFwd {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
  Fin.cases (MvPolynomial.X 0) fun i ↦
    MvPolynomial.C (β i) + MvPolynomial.C (α i) * MvPolynomial.X 0 + MvPolynomial.X i.succ

/-- Inverse affine change of variables on `Fin (m + 1)`:
`X 0 ↦ X 0` and `X i.succ ↦ X i.succ - C (α i) * X 0 - C (β i)`. -/
@[expose] noncomputable def affineShiftInv {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
  Fin.cases (MvPolynomial.X 0) fun i ↦
    MvPolynomial.X i.succ - MvPolynomial.C (α i) * MvPolynomial.X 0 - MvPolynomial.C (β i)

/-- `affineShiftInv α β 0 = X 0`. -/
@[simp]
theorem affineShiftInv_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) :
    affineShiftInv α β 0 = MvPolynomial.X 0 := by
  simp [affineShiftInv]

/-- `affineShiftInv α β i.succ = X i.succ - C (α i) * X 0 - C (β i)`. -/
@[simp]
theorem affineShiftInv_succ {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) (i : Fin m) :
    affineShiftInv α β i.succ =
      MvPolynomial.X i.succ - MvPolynomial.C (α i) * MvPolynomial.X 0 - MvPolynomial.C (β i) := by
  simp [affineShiftInv]

/-- `aeval (affineShiftInv α β)` is a left inverse to `aeval (affineShiftFwd α β)`. -/
theorem aeval_affineShiftInv_fwd {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    MvPolynomial.aeval (affineShiftInv α β) (MvPolynomial.aeval (affineShiftFwd α β) p) = p := by
  have hcomp :
      (MvPolynomial.aeval (affineShiftInv α β)).comp (MvPolynomial.aeval (affineShiftFwd α β)) =
        AlgHom.id F (MvPolynomial (Fin (m + 1)) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [affineShiftFwd, affineShiftInv]
    · intro j
      simp [affineShiftFwd, affineShiftInv]
      ring
  exact AlgHom.congr_fun hcomp p

/-- Bivariate homogenization homomorphism
`F[X₀, …, Xₘ] →ₐ[F] (F[X₁, …, Xₘ][t])[Y]` sending
`X 0 ↦ Y` and `X i.succ ↦ β i + α i * Y + t * X i`. -/
noncomputable def bivarHomLift {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) :
    MvPolynomial (Fin (m + 1)) F →ₐ[F] Polynomial (Polynomial (MvPolynomial (Fin m) F)) :=
  MvPolynomial.aeval (Fin.cases Polynomial.X fun i ↦
    Polynomial.C (Polynomial.C (MvPolynomial.C (β i)) + Polynomial.monomial 1 (MvPolynomial.X i)) +
      Polynomial.C (Polynomial.C (MvPolynomial.C (α i))) * Polynomial.X)

@[simp]
theorem bivarHomLift_X_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) :
    bivarHomLift α β (MvPolynomial.X 0) = Polynomial.X := by
  simp [bivarHomLift]

@[simp]
theorem bivarHomLift_X_succ {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) (i : Fin m) :
    bivarHomLift α β (MvPolynomial.X i.succ) =
      Polynomial.C (Polynomial.C (MvPolynomial.C (β i)) +
        Polynomial.monomial 1 (MvPolynomial.X i)) +
        Polynomial.C (Polynomial.C (MvPolynomial.C (α i))) * Polynomial.X := by
  simp [bivarHomLift]

/-! ### Private algebraic lemmas: nonzero evaluations, top-degree shear, and Gauss's lemma -/

private lemma exists_eval_ne_zero_charZero {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {p : MvPolynomial (Fin m) F} (hp : p ≠ 0) :
    ∃ x : Fin m → F, MvPolynomial.eval x p ≠ 0 := by
  classical
  let S : Finset F := (Finset.range (p.totalDegree + 1)).image (Nat.cast : ℕ → F)
  have hcard : p.totalDegree < S.card := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨x, _, hx⟩ := MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hp hcard
  exact ⟨x, hx⟩

private lemma exists_shear_top_ne_zero {F : Type*} [Field F] {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) F} (hp : p ≠ 0) :
    MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  set d := p.totalDegree
  have hmem : ∃ s ∈ p.support, s.sum (fun _ k ↦ k) = d := by
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image p.support (fun s ↦ s.sum fun _ k ↦ k) hne
    refine ⟨s, hs, le_antisymm ?_ ?_⟩
    · exact Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ ↦ s.sum fun _ k ↦ k) hs
    · exact Finset.sup_le fun t ht ↦ hmax t ht
  obtain ⟨s, hs, hsd⟩ := hmem
  let tail : (Fin (m + 1) →₀ ℕ) → (Fin m →₀ ℕ) :=
    fun t ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ t i.succ)
  have htail_apply (t : Fin (m + 1) →₀ ℕ) (i : Fin m) : tail t i = t i.succ := by
    simp [tail]
  have hsum_split (t : Fin (m + 1) →₀ ℕ) :
      t.sum (fun _ k ↦ k) = t 0 + (tail t).sum (fun _ k ↦ k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Fin.sum_univ_succ]
    simp [htail_apply]
  have hev_mon (t : Fin (m + 1) →₀ ℕ) (a : F) :
      MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
        (MvPolynomial.monomial t a) = MvPolynomial.monomial (tail t) a := by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
    simp [htail_apply]
  set q := MvPolynomial.homogeneousComponent d p
  intro hzero
  have hcoeff := congrArg (fun r : MvPolynomial (Fin m) F ↦ r.coeff (tail s)) hzero
  rw [AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [q.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff
  have hsd' : Finsupp.degree s = d := hsd
  have hsingle : (∑ t ∈ q.support,
      (MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
        (MvPolynomial.monomial t (q.coeff t))).coeff (tail s)) = p.coeff s := by
    have hsq : s ∈ q.support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent,
        ite_eq_left hsd']
      exact MvPolynomial.mem_support_iff.mp hs
    rw [Finset.sum_eq_single s]
    · rw [hev_mon, MvPolynomial.coeff_monomial, ite_eq_left rfl,
        MvPolynomial.coeff_homogeneousComponent, ite_eq_left hsd']
    · intro t ht hts
      rw [hev_mon, MvPolynomial.coeff_monomial]
      have htd : t.sum (fun _ k ↦ k) = d := by
        have hnz := MvPolynomial.mem_support_iff.mp ht
        rw [MvPolynomial.coeff_homogeneousComponent] at hnz
        by_contra hne
        exact hnz (ite_eq_right hne)
      have hne_tail : tail t ≠ tail s := by
        intro heq
        apply hts
        ext j
        refine Fin.cases ?_ ?_ j
        · have h1 := hsum_split t; have h2 := hsum_split s
          rw [heq] at h1; omega
        · intro i
          have := congrArg (fun f : Fin m →₀ ℕ ↦ f i) heq
          simpa [htail_apply] using this
      simp [hne_tail]
    · intro hnot; exact absurd hsq hnot
  rw [hsingle] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hs hcoeff

/-- Gauss's lemma transferring `IsRelPrime` in `R[Y]` (over a UFD `R`) to `IsCoprime` over
`FractionRing R`. -/
theorem isCoprime_fractionRing_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {P Q : Polynomial R} (hP : P.IsPrimitive)
    (hrel : IsRelPrime P Q) :
    IsCoprime (P.map (algebraMap R (FractionRing R))) (Q.map (algebraMap R (FractionRing R))) := by
  classical
  let _ : NormalizationMonoid R :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  rw [← isRelPrime_iff_isCoprime]
  intro d hdP hdQ
  have hP0 : P ≠ 0 := hP.ne_zero
  have hPK0 : P.map ι ≠ 0 := by
    intro h0
    exact hP0 ((Polynomial.map_injective ι (IsFractionRing.injective R K)) (by simpa using h0))
  have hd0 : d ≠ 0 := fun h ↦ hPK0 (by simpa [h] using hdP)
  obtain ⟨s, hs_eq⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (d.support.image d.coeff)
  -- Build a polynomial `r ∈ R[Y]` with `r.map ι = C (ι s) * d`
  have hr_exists : ∃ (s : nonZeroDivisors R) (r : Polynomial R),
      r.map ι = Polynomial.C (ι s) * d := by
    refine ⟨s, ∑ i ∈ d.support, Polynomial.monomial i
        (if hi : i ∈ d.support then
          Classical.choose (hs_eq (d.coeff i) (Finset.mem_image_of_mem _ hi))
        else 0), ?_⟩
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, map_sum]
    by_cases hj : j ∈ d.support
    · rw [Finset.sum_eq_single j]
      · simp only [Polynomial.coeff_monomial, hj, ↓reduceDIte]
        have hspec := Classical.choose_spec (hs_eq (d.coeff j) (Finset.mem_image_of_mem _ hj))
        simpa [Algebra.smul_def, ι] using hspec
      · intro b _ hbj; simp [hbj]
      · intro hnot; exact absurd hj hnot
    · have hd_zero : d.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [hd_zero, mul_zero]
      exact Finset.sum_eq_zero fun b hb ↦ by
        have hbj : b ≠ j := fun h ↦ hj (h ▸ hb)
        simp [hbj]
  obtain ⟨s, r, hr_map⟩ := hr_exists
  have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have hsK0 : ι s ≠ 0 := fun h0 ↦ hs0 (IsFractionRing.injective R K (h0.trans (map_zero ι).symm))
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hr_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hsK0) hd0 hr_map.symm
  let p := r.primPart
  have hp_prim : p.IsPrimitive := Polynomial.isPrimitive_primPart r
  have hp_map_dvd : p.map ι ∣ d := by
    have hr_eq : Polynomial.C r.content * p = r := r.eq_C_content_mul_primPart.symm
    have hcont0 : r.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hr0
    have hcontK0 : ι r.content ≠ 0 :=
      fun h0 ↦ hcont0 (IsFractionRing.injective R K (h0.trans (map_zero ι).symm))
    have h1 : Polynomial.C (ι r.content) * p.map ι = Polynomial.C (ι s) * d := by
      rw [← Polynomial.map_C, ← Polynomial.map_mul, hr_eq, hr_map]
    refine ⟨Polynomial.C ((ι s)⁻¹ * ι r.content), ?_⟩
    have h2 : Polynomial.C (ι s) * (p.map ι * Polynomial.C ((ι s)⁻¹ * ι r.content)) =
        Polynomial.C (ι s) * d := by
      rw [← h1]
      have : Polynomial.C (ι s) * Polynomial.C ((ι s)⁻¹ * ι r.content) =
          Polynomial.C (ι r.content) := by
        rw [← Polynomial.C_mul, ← mul_assoc, mul_inv_cancel₀ hsK0, one_mul]
      calc Polynomial.C (ι s) * (p.map ι * Polynomial.C ((ι s)⁻¹ * ι r.content))
          = (Polynomial.C (ι s) * Polynomial.C ((ι s)⁻¹ * ι r.content)) * p.map ι := by ring
        _ = Polynomial.C (ι r.content) * p.map ι := by rw [this]
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hsK0) h2.symm
  have hd_dvd_p : d ∣ p.map ι := by
    have hr_eq : Polynomial.C r.content * p = r := r.eq_C_content_mul_primPart.symm
    have hcont0 : r.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hr0
    have hcontK0 : ι r.content ≠ 0 :=
      fun h0 ↦ hcont0 (IsFractionRing.injective R K (h0.trans (map_zero ι).symm))
    have h1 : Polynomial.C (ι r.content) * p.map ι = Polynomial.C (ι s) * d := by
      rw [← Polynomial.map_C, ← Polynomial.map_mul, hr_eq, hr_map]
    refine ⟨Polynomial.C ((ι r.content)⁻¹ * ι s), ?_⟩
    have h2 : Polynomial.C (ι r.content) * (d * Polynomial.C ((ι r.content)⁻¹ * ι s)) =
        Polynomial.C (ι r.content) * p.map ι := by
      rw [h1]
      have : Polynomial.C (ι r.content) * Polynomial.C ((ι r.content)⁻¹ * ι s) =
          Polynomial.C (ι s) := by
        rw [← Polynomial.C_mul, ← mul_assoc, mul_inv_cancel₀ hcontK0, one_mul]
      calc Polynomial.C (ι r.content) * (d * Polynomial.C ((ι r.content)⁻¹ * ι s))
          = (Polynomial.C (ι r.content) * Polynomial.C ((ι r.content)⁻¹ * ι s)) * d := by ring
        _ = Polynomial.C (ι s) * d := by rw [this]
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcontK0) h2.symm
  have hp_dvd_P : p ∣ P :=
    hp_prim.dvd_of_fraction_map_dvd_fraction_map (hp_map_dvd.trans hdP)
  have hp_dvd_Q : p ∣ Q :=
    hp_prim.dvd_of_fraction_map_dvd_fraction_map (hp_map_dvd.trans hdQ)
  have hp_unit : IsUnit p := hrel hp_dvd_P hp_dvd_Q
  exact isUnit_of_dvd_unit hd_dvd_p (hp_unit.map (Polynomial.mapRingHom ι))

private lemma totalDegree_aeval_linear_le {F : Type*} [CommRing F] {m : ℕ}
    (f : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial (Fin (m + 1)) F) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum p.support _).trans ?_
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  have hC : (algebraMap F (MvPolynomial (Fin (m + 1)) F) (p.coeff s)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C (p.coeff s)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hprod : (s.prod fun i k ↦ f i ^ k).totalDegree ≤ s.sum fun _ k ↦ k := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans (by have := hf i; nlinarith)
  have hle : s.sum (fun _ k ↦ k) ≤ p.totalDegree :=
    Finset.le_sup (f := fun t : Fin (m + 1) →₀ ℕ ↦ t.sum fun _ k ↦ k) hs
  omega

private lemma coeff_top_shear {F : Type*} [Field F] {m : ℕ}
    (α : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    let shear : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
      Fin.cases (MvPolynomial.X 0) fun i ↦
        MvPolynomial.X i.succ + MvPolynomial.C (α i) * MvPolynomial.X 0
    (MvPolynomial.finSuccEquiv F m (MvPolynomial.aeval shear p)).coeff p.totalDegree =
      MvPolynomial.C (MvPolynomial.eval α
        (MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
          (MvPolynomial.homogeneousComponent p.totalDegree p))) := by
  classical
  intro shear
  set d := p.totalDegree
  have hdeg_shear : (MvPolynomial.aeval shear p).totalDegree ≤ d := by
    refine totalDegree_aeval_linear_le shear (fun i ↦ ?_) p
    refine Fin.cases ?_ ?_ i
    · simp [shear, MvPolynomial.totalDegree_X]
    · intro j
      simp only [shear, Fin.cases_succ]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp [MvPolynomial.totalDegree_X]
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp [MvPolynomial.totalDegree_X]
  set Q := MvPolynomial.finSuccEquiv F m (MvPolynomial.aeval shear p)
  have hQ_const : (Q.coeff d).totalDegree = 0 := by
    by_cases h0 : Q.coeff d = 0
    · simp [h0]
    · have hle : (Q.coeff d).totalDegree + d ≤ (MvPolynomial.aeval shear p).totalDegree :=
        MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (MvPolynomial.aeval shear p) d h0
      omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ_const]
  congr 1
  -- Evaluate `X_i = 0` to extract the constant coefficient of `Q.coeff d`
  have h0_eq : (Q.coeff d).coeff 0 =
      ((Q.map (MvPolynomial.eval (0 : Fin m → F))).coeff d) := by
    rw [Polynomial.coeff_map, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [h0_eq]
  have hmap_eq : Q.map (MvPolynomial.eval (0 : Fin m → F)) =
      MvPolynomial.aeval (Fin.cases (Polynomial.X : Polynomial F)
        fun i ↦ Polynomial.C (α i) * Polynomial.X) p := by
    have hfinC (a : F) : MvPolynomial.finSuccEquiv F m (MvPolynomial.C a) =
        Polynomial.C (MvPolynomial.C a) := by
      simp [MvPolynomial.finSuccEquiv_apply]
    have hcomp :
        (Polynomial.mapRingHom (MvPolynomial.eval (0 : Fin m → F))).comp
          ((MvPolynomial.finSuccEquiv F m).toRingHom.comp
            (MvPolynomial.aeval (R := F) shear).toRingHom) =
        (MvPolynomial.aeval (R := F) (Fin.cases (Polynomial.X : Polynomial F)
          fun i ↦ Polynomial.C (α i) * Polynomial.X)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [hfinC, Polynomial.map_C]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [shear, MvPolynomial.finSuccEquiv_X_zero]
        · intro j
          simp [shear, hfinC, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_zero,
            Polynomial.map_C]
    exact RingHom.congr_fun hcomp p
  rw [hmap_eq]
  -- Expand `p = ∑ s ∈ p.support, monomial s (coeff s p)`
  have hev_mon (s : Fin (m + 1) →₀ ℕ) (a : F) :
      MvPolynomial.aeval (Fin.cases (Polynomial.X : Polynomial F)
          fun i ↦ Polynomial.C (α i) * Polynomial.X)
        (MvPolynomial.monomial s a) =
      Polynomial.monomial (s.sum fun _ k ↦ k)
        (a * ∏ i : Fin m, α i ^ s i.succ) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_pow, Finset.prod_mul_distrib,
      ← Polynomial.C_pow]
    have hprodC : (∏ i : Fin m, Polynomial.C (α i ^ s i.succ)) =
        Polynomial.C (∏ i : Fin m, α i ^ s i.succ) := by
      rw [map_prod]
    have hprodX : (∏ i : Fin m, (Polynomial.X : Polynomial F) ^ s i.succ) =
        Polynomial.X ^ (∑ i : Fin m, s i.succ) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprodC, hprodX, ← Polynomial.C_mul_X_pow_eq_monomial, pow_add, Polynomial.C_mul]
    change Polynomial.C a * (Polynomial.X ^ s 0 * (Polynomial.C (∏ i : Fin m, α i ^ s i.succ) *
      Polynomial.X ^ ∑ i : Fin m, s i.succ)) = _
    ring
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  have hrhs : MvPolynomial.eval α
      (MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
        (MvPolynomial.homogeneousComponent d p)) =
      ∑ s ∈ p.support, if Finsupp.degree s = d then
        p.coeff s * ∏ i : Fin m, α i ^ s i.succ else 0 := by
    rw [MvPolynomial.homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hsd
    · rw [MvPolynomial.aeval_monomial, map_mul,
        show algebraMap F (MvPolynomial (Fin m) F) (p.coeff s) =
          MvPolynomial.C (p.coeff s) from rfl,
        MvPolynomial.eval_C, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod,
        Fin.prod_univ_succ]
      simp [map_pow]
    · rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hev_mon, Polynomial.coeff_monomial, Finsupp.single_apply]; rfl

/-! ### Main preparation theorem for single-factor bivariate Hensel lifting -/

/-- **Bivariate Hensel-lifting preparation**: over a field `F` of characteristic zero, given
`f = g ^ e * h` in `MvPolynomial (Fin (m + 1)) F` with `1 ≤ g.totalDegree`, `h ≠ 0`, and
`IsRelPrime g h`, there exist affine parameters `α β : Fin m → F`, a nonzero scalar `c : F`,
bivariate lifts `G H : Polynomial (Polynomial (MvPolynomial (Fin m) F))`, and a univariate
Bézout inverse `u₀ : Polynomial F` such that:
1. `bivarHomLift α β f = G ^ e * H`;
2. `G` is monic of `Y`-degree `d = g.totalDegree` (`G.coeff d = 1` and `∀ j > d, G.coeff j = 0`);
3. every `Y`-coefficient of `G` has `t`-degree `≤ d`;
4. `u₀` has degree `< d` and satisfies `u₀ * H|_{t=0} ≡ 1 (mod G|_{t=0})` in `F[Y]`;
5. `aeval (affineShiftFwd α β) g` is recovered from `G` by summing `t`-coefficients `0..d` and
   evaluating in `Y = X 0`. -/
theorem exists_bivar_hensel_prep {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {f g h : MvPolynomial (Fin (m + 1)) F} {e : ℕ}
    (hg_deg : 1 ≤ g.totalDegree) (hh0 : h ≠ 0)
    (hrel : IsRelPrime g h) (hfe : f = g ^ e * h) :
    let d := g.totalDegree
    ∃ (α β : Fin m → F) (c : F)
      (G H : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (u₀ : Polynomial F),
      c ≠ 0 ∧
      bivarHomLift α β f = G ^ e * H ∧
      (∀ j > d, G.coeff j = 0) ∧
      G.coeff d = 1 ∧
      (∀ j i, d < i → (G.coeff j).coeff i = 0) ∧
      (∀ j, (G.coeff j).coeff 0 =
        MvPolynomial.C (MvPolynomial.eval (0 : Fin m → F) ((G.coeff j).coeff 0))) ∧
      (∀ j, (H.coeff j).coeff 0 =
        MvPolynomial.C (MvPolynomial.eval (0 : Fin m → F) ((H.coeff j).coeff 0))) ∧
      (∀ j ≥ d, u₀.coeff j = 0) ∧
      (∃ v₀ : Polynomial F,
        u₀ * H.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) +
        v₀ * G.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) = 1) ∧
      MvPolynomial.aeval (affineShiftFwd α β) g =
        MvPolynomial.C c * ∑ j ∈ Finset.range (d + 1),
          (∑ i ∈ Finset.range (d + 1), MvPolynomial.rename Fin.succ ((G.coeff j).coeff i)) *
            (MvPolynomial.X 0) ^ j := by
  classical
  intro d
  have hg0 : g ≠ 0 := by intro h0; simp [h0] at hg_deg
  -- Step 1: Choose monicizing shear `α : Fin m → F`
  let evS : MvPolynomial (Fin (m + 1)) F →ₐ[F] MvPolynomial (Fin m) F :=
    MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) F) MvPolynomial.X)
  have hg_top_ne : evS (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0 :=
    exists_shear_top_ne_zero hg0
  have hh_top_ne : evS (MvPolynomial.homogeneousComponent h.totalDegree h) ≠ 0 :=
    exists_shear_top_ne_zero hh0
  obtain ⟨α, hα_prod⟩ := exists_eval_ne_zero_charZero (mul_ne_zero hg_top_ne hh_top_ne)
  rw [map_mul] at hα_prod
  have hc_ne : MvPolynomial.eval α (evS (MvPolynomial.homogeneousComponent g.totalDegree g)) ≠ 0 :=
    left_ne_zero_of_mul hα_prod
  have hch_ne : MvPolynomial.eval α (evS (MvPolynomial.homogeneousComponent h.totalDegree h)) ≠ 0 :=
    right_ne_zero_of_mul hα_prod
  set c := MvPolynomial.eval α (evS (MvPolynomial.homogeneousComponent g.totalDegree g))
  set ch := MvPolynomial.eval α (evS (MvPolynomial.homogeneousComponent h.totalDegree h))
  -- Sheared polynomials `g₁, h₁` in `F[X₀, …, Xₘ]` and `G₁, H₁` in `R[Y]`
  let shear : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
    Fin.cases (MvPolynomial.X 0) fun i ↦
      MvPolynomial.X i.succ + MvPolynomial.C (α i) * MvPolynomial.X 0
  let shearInv : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
    Fin.cases (MvPolynomial.X 0) fun i ↦
      MvPolynomial.X i.succ - MvPolynomial.C (α i) * MvPolynomial.X 0
  have hshear_lr :
      (MvPolynomial.aeval (R := F) shearInv).toRingHom.comp
        (MvPolynomial.aeval (R := F) shear).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; refine Fin.cases ?_ ?_ i
      · simp [shear, shearInv]
      · intro j; simp [shear, shearInv]
  have hshear_rl :
      (MvPolynomial.aeval (R := F) shear).toRingHom.comp
        (MvPolynomial.aeval (R := F) shearInv).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; refine Fin.cases ?_ ?_ i
      · simp [shear, shearInv]
      · intro j; simp [shear, shearInv]
  let shearEquiv : MvPolynomial (Fin (m + 1)) F ≃+* MvPolynomial (Fin (m + 1)) F :=
    { toFun := MvPolynomial.aeval shear
      invFun := MvPolynomial.aeval shearInv
      left_inv := fun p ↦ RingHom.congr_fun hshear_lr p
      right_inv := fun p ↦ RingHom.congr_fun hshear_rl p
      map_mul' := map_mul _
      map_add' := map_add _ }
  let g₁ : MvPolynomial (Fin (m + 1)) F := MvPolynomial.C c⁻¹ * shearEquiv g
  let h₁ : MvPolynomial (Fin (m + 1)) F := MvPolynomial.C (c ^ e) * shearEquiv h
  let G₁ : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m g₁
  let H₁ : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m h₁
  have hfinC (a : F) : MvPolynomial.finSuccEquiv F m (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  have hshear_deg : ∀ p : MvPolynomial (Fin (m + 1)) F,
      (shearEquiv p).totalDegree ≤ p.totalDegree :=
    fun p ↦ totalDegree_aeval_linear_le shear (fun i ↦ by
      refine Fin.cases ?_ ?_ i
      · simp [shear, MvPolynomial.totalDegree_X]
      · intro j; simp only [shear, Fin.cases_succ]
        refine (MvPolynomial.totalDegree_add _ _).trans
          (max_le (by simp [MvPolynomial.totalDegree_X]) ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])) p
  have hg₁_deg : g₁.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC : (MvPolynomial.C c⁻¹ : MvPolynomial (Fin (m + 1)) F).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    rw [hC, zero_add]
    exact hshear_deg g
  have hh₁_deg : h₁.totalDegree ≤ h.totalDegree := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC : (MvPolynomial.C (c ^ e) : MvPolynomial (Fin (m + 1)) F).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    rw [hC, zero_add]
    exact hshear_deg h
  have hG₁_gt : ∀ j > d, G₁.coeff j = 0 := fun j hj ↦ by
    by_contra hnz
    have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le g₁ j hnz
    omega
  have hG₁_top : G₁.coeff d = 1 := by
    have hcoeff_c : G₁ = Polynomial.C (MvPolynomial.C c⁻¹) *
        MvPolynomial.finSuccEquiv F m (MvPolynomial.aeval shear g) := by
      dsimp only [G₁, g₁]; rw [map_mul, hfinC]; rfl
    rw [hcoeff_c, Polynomial.coeff_C_mul, coeff_top_shear α g]
    change MvPolynomial.C c⁻¹ * MvPolynomial.C c = 1
    rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  have hG₁_natDeg : G₁.natDegree = d := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hG₁_gt) ?_
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hG₁_top]; exact one_ne_zero)
  have hG₁_monic : G₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG₁_natDeg, hG₁_top]
  have hH₁_gt : ∀ j > h.totalDegree, H₁.coeff j = 0 := fun j hj ↦ by
    by_contra hnz
    have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le h₁ j hnz
    omega
  have hH₁_top : H₁.coeff h.totalDegree = MvPolynomial.C (c ^ e * ch) := by
    have hcoeff_c : H₁ = Polynomial.C (MvPolynomial.C (c ^ e)) *
        MvPolynomial.finSuccEquiv F m (MvPolynomial.aeval shear h) := by
      dsimp only [H₁, h₁]; rw [map_mul, hfinC]; rfl
    rw [hcoeff_c, Polynomial.coeff_C_mul, coeff_top_shear α h]
    change MvPolynomial.C (c ^ e) * MvPolynomial.C ch = MvPolynomial.C (c ^ e * ch)
    rw [map_mul]
  have hH₁_top_ne : c ^ e * ch ≠ 0 := mul_ne_zero (pow_ne_zero e hc_ne) hch_ne
  have hH₁_natDeg : H₁.natDegree = h.totalDegree := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hH₁_gt) ?_
    exact Polynomial.le_natDegree_of_ne_zero
      (by rw [hH₁_top]; exact MvPolynomial.C_ne_zero.mpr hH₁_top_ne)
  -- Step 2: `IsRelPrime G₁ H₁`, Gauss's lemma, and resultant nonvanishing → pick `β`
  have hrel₁ : IsRelPrime G₁ H₁ := by
    have hrel_sh : IsRelPrime (shearEquiv g) (shearEquiv h) := by
      intro x hxg hxh
      have hunit : IsUnit (shearEquiv.symm x) :=
        hrel (by simpa using map_dvd shearEquiv.symm hxg)
          (by simpa using map_dvd shearEquiv.symm hxh)
      simpa using hunit.map shearEquiv
    have hu1 : IsUnit (MvPolynomial.C c⁻¹ : MvPolynomial (Fin (m + 1)) F) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hc_ne)).map MvPolynomial.C
    have hu2 : IsUnit (MvPolynomial.C (c ^ e) : MvPolynomial (Fin (m + 1)) F) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero e hc_ne)).map MvPolynomial.C
    have hrel_gh : IsRelPrime g₁ h₁ := fun x hx1 hx2 ↦
      hrel_sh (hu1.dvd_mul_left.mp hx1) (hu2.dvd_mul_left.mp hx2)
    intro x hxG hxH
    let efs := (MvPolynomial.finSuccEquiv F m).toRingEquiv
    have hunit : IsUnit (efs.symm x) :=
      hrel_gh (by simpa [G₁, efs] using map_dvd efs.symm hxG)
        (by simpa [H₁, efs] using map_dvd efs.symm hxH)
    simpa using hunit.map efs
  let R := MvPolynomial (Fin m) F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hcop_K : IsCoprime (G₁.map ι) (H₁.map ι) :=
    isCoprime_fractionRing_of_isRelPrime hG₁_monic.isPrimitive hrel₁
  have hres_ne : Polynomial.resultant G₁ H₁ ≠ 0 := by
    intro hzero
    have hdegG : (G₁.map ι).natDegree = G₁.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) G₁
    have hdegH : (H₁.map ι).natDegree = H₁.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) H₁
    have hmap_res : Polynomial.resultant (G₁.map ι) (H₁.map ι) = 0 := by
      change Polynomial.resultant (G₁.map ι) (H₁.map ι)
        (G₁.map ι).natDegree (H₁.map ι).natDegree = 0
      rw [hdegG, hdegH, Polynomial.resultant_map_map, hzero, map_zero]
    have hnotcop := (Polynomial.resultant_eq_zero_iff.mp hmap_res).2
    exact hnotcop hcop_K
  obtain ⟨β, hβ_res⟩ := exists_eval_ne_zero_charZero hres_ne
  -- Verify `IsCoprime (G₁.map (eval β)) (H₁.map (eval β))` in `F[Y]`
  have hGβ_deg : (G₁.map (MvPolynomial.eval β)).natDegree = G₁.natDegree := by
    rw [hG₁_natDeg]
    refine le_antisymm (Polynomial.natDegree_map_le.trans hG₁_natDeg.le) ?_
    exact Polynomial.le_natDegree_of_ne_zero (by
      rw [Polynomial.coeff_map, hG₁_top, map_one]; exact one_ne_zero)
  have hHβ_deg : (H₁.map (MvPolynomial.eval β)).natDegree = H₁.natDegree := by
    rw [hH₁_natDeg]
    refine le_antisymm (Polynomial.natDegree_map_le.trans hH₁_natDeg.le) ?_
    exact Polynomial.le_natDegree_of_ne_zero (by
      rw [Polynomial.coeff_map, hH₁_top, MvPolynomial.eval_C]; exact hH₁_top_ne)
  have hcop_β : IsCoprime (G₁.map (MvPolynomial.eval β)) (H₁.map (MvPolynomial.eval β)) := by
    by_contra hnot
    have hzero : Polynomial.resultant (G₁.map (MvPolynomial.eval β))
        (H₁.map (MvPolynomial.eval β)) = 0 := by
      rw [Polynomial.resultant_eq_zero_iff]
      refine ⟨Or.inl ?_, hnot⟩
      intro h0
      have := congrArg (fun p : Polynomial F ↦ p.coeff d) h0
      rw [Polynomial.coeff_map, hG₁_top, map_one, Polynomial.coeff_zero] at this
      exact one_ne_zero this
    have hmap_eq : Polynomial.resultant (G₁.map (MvPolynomial.eval β))
        (H₁.map (MvPolynomial.eval β)) = MvPolynomial.eval β (Polynomial.resultant G₁ H₁) := by
      change Polynomial.resultant (G₁.map (MvPolynomial.eval β)) (H₁.map (MvPolynomial.eval β))
        (G₁.map (MvPolynomial.eval β)).natDegree (H₁.map (MvPolynomial.eval β)).natDegree = _
      rw [hGβ_deg, hHβ_deg, Polynomial.resultant_map_map]
    exact hβ_res (hmap_eq.symm.trans hzero)
  -- Step 3: Define `G, H ∈ R[t][Y]` via `bivarHomLift α β`
  let G := Polynomial.C (Polynomial.C (MvPolynomial.C c⁻¹)) * bivarHomLift α β g
  let H := Polynomial.C (Polynomial.C (MvPolynomial.C (c ^ e))) * bivarHomLift α β h
  let homR : R →+* Polynomial R :=
    (MvPolynomial.aeval (fun i : Fin m ↦
      Polynomial.C (MvPolynomial.C (β i)) + Polynomial.monomial 1 (MvPolynomial.X i))).toRingHom
  have hhomR_C (a : F) : homR (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
    change MvPolynomial.aeval _ (MvPolynomial.C a) = _
    rw [MvPolynomial.aeval_C]; rfl
  have hlift_eq : ∀ p : MvPolynomial (Fin (m + 1)) F,
      bivarHomLift α β p = (MvPolynomial.finSuccEquiv F m (shearEquiv p)).map homR := by
    have hcomp :
        (bivarHomLift α β).toRingHom =
          (Polynomial.mapRingHom homR).comp
            ((MvPolynomial.finSuccEquiv F m).toRingHom.comp shearEquiv.toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, bivarHomLift, MvPolynomial.aeval_C, Polynomial.coe_mapRingHom]
        change Polynomial.C (Polynomial.C (MvPolynomial.C a)) =
          Polynomial.map homR
            (MvPolynomial.finSuccEquiv F m (MvPolynomial.aeval shear (MvPolynomial.C a)))
        rw [MvPolynomial.aeval_C,
          show algebraMap F (MvPolynomial (Fin (m + 1)) F) a = MvPolynomial.C a from rfl,
          hfinC, Polynomial.map_C, hhomR_C]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, bivarHomLift, MvPolynomial.aeval_X, Fin.cases_zero,
            Polynomial.coe_mapRingHom]
          change Polynomial.X =
            Polynomial.map homR
              (MvPolynomial.finSuccEquiv F m (MvPolynomial.aeval shear (MvPolynomial.X 0)))
          simp [shear, MvPolynomial.finSuccEquiv_X_zero]
        · intro j
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, bivarHomLift, MvPolynomial.aeval_X, Fin.cases_succ,
            Polynomial.coe_mapRingHom]
          change Polynomial.C (Polynomial.C (MvPolynomial.C (β j)) +
              Polynomial.monomial 1 (MvPolynomial.X j)) +
              Polynomial.C (Polynomial.C (MvPolynomial.C (α j))) * Polynomial.X =
            Polynomial.map homR
              (MvPolynomial.finSuccEquiv F m (MvPolynomial.aeval shear (MvPolynomial.X j.succ)))
          rw [MvPolynomial.aeval_X]
          simp only [shear, Fin.cases_succ, map_add, map_mul, hfinC,
            MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_zero,
            Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hhomR_C]
          dsimp only [homR]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
            Polynomial.C_add]
    intro p; exact RingHom.congr_fun hcomp p
  have hG_map : G = G₁.map homR := by
    have h1 : G₁ = Polynomial.C (MvPolynomial.C c⁻¹) *
        MvPolynomial.finSuccEquiv F m (shearEquiv g) := by
      dsimp only [G₁, g₁]; rw [map_mul, hfinC]
    rw [h1, Polynomial.map_mul, Polynomial.map_C, hhomR_C, ← hlift_eq g]
  have hH_map : H = H₁.map homR := by
    have h1 : H₁ = Polynomial.C (MvPolynomial.C (c ^ e)) *
        MvPolynomial.finSuccEquiv F m (shearEquiv h) := by
      dsimp only [H₁, h₁]; rw [map_mul, hfinC]
    rw [h1, Polynomial.map_mul, Polynomial.map_C, hhomR_C, ← hlift_eq h]
  -- Check `homR` preserves `t`-degree ≤ `totalDegree`
  have hhomR_deg : ∀ (p : R) (i : ℕ), p.totalDegree < i → (homR p).coeff i = 0 := by
    intro p i hi
    have hnd : (homR p).natDegree ≤ p.totalDegree := by
      conv_lhs => rw [p.as_sum, map_sum]
      refine (Polynomial.natDegree_sum_le p.support _).trans ?_
      refine Finset.sup_le fun s hs ↦ ?_
      change (MvPolynomial.aeval (fun j : Fin m ↦
        Polynomial.C (MvPolynomial.C (β j)) + Polynomial.monomial 1 (MvPolynomial.X j))
          (MvPolynomial.monomial s (p.coeff s))).natDegree ≤ p.totalDegree
      rw [MvPolynomial.aeval_monomial]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hC0 : (algebraMap F (Polynomial R) (p.coeff s)).natDegree = 0 := by
        change (Polynomial.C (MvPolynomial.C (p.coeff s))).natDegree = 0
        exact Polynomial.natDegree_C _
      rw [hC0, zero_add, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hsum : (∑ j : Fin m, ((Polynomial.C (MvPolynomial.C (β j)) +
          Polynomial.monomial 1 (MvPolynomial.X j)) ^ s j).natDegree) ≤
          ∑ j : Fin m, s j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine (Polynomial.natDegree_pow_le).trans ?_
        have hlin : (Polynomial.C (MvPolynomial.C (β j)) +
            Polynomial.monomial 1 (MvPolynomial.X j)).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact Polynomial.natDegree_monomial_le _
        nlinarith
      refine hsum.trans ?_
      rw [← Finsupp.sum_fintype s (fun _ k ↦ k) (fun _ ↦ rfl)]
      exact Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t.sum fun _ k ↦ k) hs
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hnd hi)
  -- Step 4: Construct `u₀` of degree `< d` from `hcop_β`
  obtain ⟨vRaw, uRaw, huv⟩ := hcop_β
  let G₀ : Polynomial F := G₁.map (MvPolynomial.eval β)
  let H₀ : Polynomial F := H₁.map (MvPolynomial.eval β)
  have hG₀_monic : G₀.Monic := hG₁_monic.map (MvPolynomial.eval β)
  let u₀ : Polynomial F := uRaw %ₘ G₀
  let q₀ : Polynomial F := uRaw /ₘ G₀
  have hu₀_deg : ∀ j ≥ d, u₀.coeff j = 0 := fun j hj ↦ by
    have hlt : u₀.degree < G₀.degree := Polynomial.degree_modByMonic_lt uRaw hG₀_monic
    have hGd : G₀.degree = (d : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hG₀_monic.ne_zero, hGβ_deg, hG₁_natDeg]
    rw [hGd] at hlt
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hj))
  have huv₀ : u₀ * H₀ + (vRaw + q₀ * H₀) * G₀ = 1 := by
    have hdiv : uRaw = u₀ + G₀ * q₀ := (Polynomial.modByMonic_add_div uRaw G₀).symm
    calc u₀ * H₀ + (vRaw + q₀ * H₀) * G₀
        = (u₀ + G₀ * q₀) * H₀ + vRaw * G₀ := by ring
      _ = uRaw * H₀ + vRaw * G₀ := by rw [← hdiv]
      _ = vRaw * G₀ + uRaw * H₀ := by ring
      _ = 1 := huv
  -- Check `evalRingHom 0 ∘ homR = C ∘ eval β`
  have hev0_const : (Polynomial.evalRingHom 0).comp homR =
      (MvPolynomial.C : F →+* R).comp (MvPolynomial.eval β) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, hhomR_C,
        Polynomial.eval_C, MvPolynomial.eval_C]
    · intro j; simp [homR]
  have hev0_homR :
      (MvPolynomial.eval (0 : Fin m → F)).comp ((Polynomial.evalRingHom 0).comp homR) =
        MvPolynomial.eval β := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, hhomR_C,
        Polynomial.eval_C, MvPolynomial.eval_C]
    · intro j; simp [homR]
  have hG_ev0 :
      G.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) = G₀ := by
    rw [hG_map, Polynomial.map_map, RingHom.comp_assoc, hev0_homR]
  have hH_ev0 :
      H.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) = H₀ := by
    rw [hH_map, Polynomial.map_map, RingHom.comp_assoc, hev0_homR]
  -- Step 5: Assemble all conclusions
  refine ⟨α, β, c, G, H, u₀, hc_ne, ?_, ?_, ?_, ?_, ?_, ?_, hu₀_deg, ⟨vRaw + q₀ * H₀, ?_⟩, ?_⟩
  · rw [hfe, map_mul, map_pow]
    have hinv : (Polynomial.C (Polynomial.C (MvPolynomial.C c⁻¹)) :
          Polynomial (Polynomial R)) ^ e *
        Polynomial.C (Polynomial.C (MvPolynomial.C (c ^ e))) = 1 := by
      simp only [← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero e hc_ne), map_one]
    calc bivarHomLift α β g ^ e * bivarHomLift α β h
        = 1 * (bivarHomLift α β g ^ e * bivarHomLift α β h) := (one_mul _).symm
      _ = (Polynomial.C (Polynomial.C (MvPolynomial.C c⁻¹)) ^ e *
            Polynomial.C (Polynomial.C (MvPolynomial.C (c ^ e)))) *
            (bivarHomLift α β g ^ e * bivarHomLift α β h) := by rw [hinv]
      _ = G ^ e * H := by dsimp only [G, H]; rw [mul_pow]; ring
  · intro j hj; rw [hG_map, Polynomial.coeff_map, hG₁_gt j hj, map_zero]
  · rw [hG_map, Polynomial.coeff_map, hG₁_top, map_one]
  · intro j i hi
    rw [hG_map, Polynomial.coeff_map]
    by_cases h0 : G₁.coeff j = 0
    · simp [h0]
    · have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le g₁ j h0
      change (G₁.coeff j).totalDegree + j ≤ g₁.totalDegree at hle
      exact hhomR_deg (G₁.coeff j) i (by omega)
  · intro j
    rw [hG_map, Polynomial.coeff_map]
    have h0 := RingHom.congr_fun hev0_const (G₁.coeff j)
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom] at h0
    rw [Polynomial.coeff_zero_eq_eval_zero, h0, MvPolynomial.eval_C]
  · intro j
    rw [hH_map, Polynomial.coeff_map]
    have h0 := RingHom.congr_fun hev0_const (H₁.coeff j)
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom] at h0
    rw [Polynomial.coeff_zero_eq_eval_zero, h0, MvPolynomial.eval_C]
  · rw [hG_ev0, hH_ev0]; exact huv₀
  · -- Recovery of `aeval (affineShiftFwd α β) g` by setting `t = 1` and evaluating `Y = X 0`
    let ev1Y : Polynomial (Polynomial R) →+* MvPolynomial (Fin (m + 1)) F :=
      Polynomial.eval₂RingHom
        ((MvPolynomial.rename Fin.succ).toRingHom.comp (Polynomial.evalRingHom 1))
        (MvPolynomial.X 0)
    have hev1Y_lift : ∀ p : MvPolynomial (Fin (m + 1)) F,
        ev1Y (bivarHomLift α β p) = MvPolynomial.aeval (affineShiftFwd α β) p := by
      have hcomp :
          ev1Y.comp (bivarHomLift α β).toRingHom =
            (MvPolynomial.aeval (affineShiftFwd α β)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [ev1Y, bivarHomLift]
        · intro i; refine Fin.cases ?_ ?_ i
          · simp [ev1Y, bivarHomLift, affineShiftFwd]
          · intro j; simp [ev1Y, bivarHomLift, affineShiftFwd]; ring
      intro p; exact RingHom.congr_fun hcomp p
    have hev1Y_G : MvPolynomial.C c * ev1Y G = MvPolynomial.aeval (affineShiftFwd α β) g := by
      rw [← hev1Y_lift g]
      dsimp only [G]
      rw [map_mul]
      have hC : ev1Y (Polynomial.C (Polynomial.C (MvPolynomial.C c⁻¹))) = MvPolynomial.C c⁻¹ := by
        simp [ev1Y]
      rw [hC, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
    rw [← hev1Y_G]
    congr 1
    have hG_deg : G.natDegree ≤ d :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
        rw [hG_map, Polynomial.coeff_map, hG₁_gt j hj, map_zero]
    dsimp only [ev1Y]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hG_deg)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hGj_deg : (G.coeff j).natDegree ≤ d :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        rw [hG_map, Polynomial.coeff_map]
        by_cases h0 : G₁.coeff j = 0
        · simp [h0]
        · have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le g₁ j h0
          change (G₁.coeff j).totalDegree + j ≤ g₁.totalDegree at hle
          exact hhomR_deg (G₁.coeff j) i (by omega)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hGj_deg),
      one_pow, mul_one, map_sum]

end PaperLib.Computability
