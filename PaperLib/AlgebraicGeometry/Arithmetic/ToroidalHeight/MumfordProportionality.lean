module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
public import
  PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle
public import
  PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.LogChernIntersection
public import
  PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.HilbertShimuraVolume
public import
  PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hirzebruch--Mumford Proportionality Core on Toroidal Compactifications

Standalone algebraic, Chern--Weil, and toroidal proportionality core for equivariant homogeneous
vector bundles on Hermitian symmetric domains $D = G/K$, their compact duals $D^\vee = G_c/K$,
and finite-volume arithmetic quotients $\Gamma \backslash D$ (Hirzebruch 1958; Borel--Hirzebruch
1958; Mumford 1977; Burgos Gil--Kramer--Kühn 2007). Analytic good-metric current representation
lives in a separate companion module.

1. **Invariant Curvature Polynomials & Cartan Duality** (`chernWeight`, `hirzebruchSign`,
   `aeval_cartanDual_of_isWeightedHomogeneous`, `aeval_neg_of_isHomogeneous`,
   `chernPolyOfSymmetric`, `chernPolyOfSymmetric_unique`,
   `isWeightedHomogeneous_chernPolyOfSymmetric`): Chern-weighted homogeneous and symmetric
   curvature-root polynomials via the Fundamental Theorem of Symmetric Polynomials, proving
   $P(\Theta_D) = (-1)^m P(\Theta_{D^\vee})$ over any $\mathbb{R}$-algebra.
2. **Hermitian Symmetric Pairs & Homogeneous Bundles** (`HermitianSymmetricPair`,
   `HomogeneousBundle`, `IsCartanDualBundle`, `HomogeneousBundle.ofCurvatureRoots`,
   `HomogeneousBundle.detBundle`, `HomogeneousBundle.tensorPower`,
   `HomogeneousBundle.mapAlgHom`, `HomogeneousBundle.dualChernNumber`): data-only carriers (zero
   `Prop` fields) with Cartan duality predicates, bundle functoriality, and dual Chern numbers.
3. **Arithmetic Quotients & Chern--Weil Proportionality** (`ArithmeticQuotient`,
   `proportionalityFactor`, `chernWeilIntegral`, `chernWeilIntegral_proportionality`,
   `chernWeilIntegral_proportionality_symmetric`, `chernWeilIntegral_cross_mul_eq_dual`,
   `chernWeilIntegral_ratio_eq_dual_ratio`, `orbifoldEulerChar`, `chernWeilIntegral_mapAlgHom`,
   `toroidalSelfHeight_metricTwist_proportional`, `toroidal_blowup_metricTwist_proportional`,
   `toroidal_fan_refinement_proportionality`): proves
   $\int_{\Gamma \backslash D} P(c(\overline{E})) = (-1)^{\dim D}
   \frac{\mathrm{vol}(\Gamma \backslash D)}{\mathrm{vol}(D^\vee)} \int_{D^\vee} P(c(E^\vee))$,
   ratio invariance, covering multiplicativity, Euler normalization, and dimension-locked bridges
   to `GoodHermitianBundle`, `LogChernIntersection`, and `HilbertShimuraVolume`.
4. **Unitary Ball ($U(n, 1)$) & Siegel ($Sp_{2g}$) Specializations**: closed formulas for
   $\deg(\omega^d)$ on ball quotients ($\mathbb{P}^n$), Hilbert modular surfaces
   ($\mathbb{P}^1 \times \mathbb{P}^1$), and Siegel varieties ($\mathrm{LG}(g, 2g)$).
5. **Closed Evaluations & Sharpness Checks**: zero-binder evaluations for
   $\mathbb{H}/\mathbb{P}^1$, $B^2/\mathbb{P}^2$, and $\mathfrak{H}_2/\mathrm{LG}(2, 4)$, plus
   sharpness counterexamples for Cartan sign reversal, top-weight homogeneity, positive dual
   volume, nonzero dual Euler characteristic, and pre-log-log / boundary orthogonality.
-/

public section

open scoped BigOperators Nat
open AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle
open AlgebraicGeometry.Arakelov.ToroidalHeight.LogChernIntersection
open AlgebraicGeometry.Arakelov.ToroidalHeight.HilbertShimuraVolume

namespace PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight.MumfordProportionality

universe u

/-! ### Section 1: Invariant Curvature Polynomials, Chern Weights, and Cartan Duality -/

/-- Chern weight function on formal Chern class variables $c_1, \dots, c_r$: $w(j) = j + 1$. -/
@[expose] def chernWeight (r : ℕ) (j : Fin r) : ℕ := j.val + 1
/-- Hirzebruch's dimension sign factor $(-1)^d \in \mathbb{R}$ for complex dimension $d$. -/
@[expose] def hirzebruchSign (d : ℕ) : ℝ := (-1 : ℝ) ^ d
/-- Hirzebruch sign reverses under incrementing the complex dimension by $1$. -/
theorem hirzebruchSign_succ (d : ℕ) : hirzebruchSign (d + 1) = -hirzebruchSign d := by
  simp [hirzebruchSign, pow_succ]
/-- Multiplicativity of Hirzebruch's sign under products of Hermitian symmetric domains. -/
theorem hirzebruchSign_add (d₁ d₂ : ℕ) :
    hirzebruchSign (d₁ + d₂) = hirzebruchSign d₁ * hirzebruchSign d₂ := by
  simp [hirzebruchSign, pow_add]
/-- Involution law $(-1)^d \cdot (-1)^d = 1$ for Hirzebruch's sign factor. -/
@[scoped simp] theorem hirzebruchSign_mul_self (d : ℕ) :
    hirzebruchSign d * hirzebruchSign d = 1 := by
  rw [hirzebruchSign, ← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨d, two_mul d⟩
/-- Hirzebruch's sign factor is always nonzero. -/
theorem hirzebruchSign_ne_zero (d : ℕ) : hirzebruchSign d ≠ 0 := by simp [hirzebruchSign]
private lemma hirzebruchSign_cancel (d : ℕ) (a b : ℝ) :
    hirzebruchSign d * a * (hirzebruchSign d * b) = a * b := by
  calc hirzebruchSign d * a * (hirzebruchSign d * b)
      = (hirzebruchSign d * hirzebruchSign d) * (a * b) := by ring
    _ = a * b := by rw [hirzebruchSign_mul_self, one_mul]

/-- Every elementary symmetric polynomial $e_k(X_0, \dots, X_{r-1})$ is homogeneous of degree
$k$. -/
theorem isHomogeneous_esymm (r k : ℕ) : (MvPolynomial.esymm (Fin r) ℝ k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  simpa [hcard] using MvPolynomial.IsHomogeneous.prod s
    (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin r) ℝ)) (fun _ ↦ 1)
    (fun i _ ↦ MvPolynomial.isHomogeneous_X ℝ i)

/-- General weighted scaling law: scaling $X_j \mapsto t^{w(j)} c_j$ scales any weight-$m$
polynomial by $t^m$ in any commutative $\mathbb{R}$-algebra. -/
theorem aeval_scale_of_isWeightedHomogeneous_gen {r m : ℕ} {A : Type u} [CommRing A] [Algebra ℝ A]
    {w : Fin r → ℕ} {P : MvPolynomial (Fin r) ℝ} (hP : P.IsWeightedHomogeneous w m)
    (t : A) (c : Fin r → A) :
    MvPolynomial.aeval (fun j ↦ t ^ w j * c j) P = t ^ m * MvPolynomial.aeval c P := by
  refine MvPolynomial.IsWeightedHomogeneous.induction_on (motive := fun q _ ↦
    MvPolynomial.aeval (fun j ↦ t ^ w j * c j) q = t ^ m * MvPolynomial.aeval c q) ?_ ?_ ?_ hP
  · simp
  · intro p q _ _ hp hq; rw [map_add, map_add, hp, hq, mul_add]
  · intro d a hd
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    have hprod : d.prod (fun j e ↦ (t ^ w j * c j) ^ e) =
        t ^ (Finsupp.weight w d) * d.prod (fun j e ↦ c j ^ e) := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
      simp_rw [mul_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [hprod, hd]; ring

/-- Chern-weighted scaling law: $P(t c_1, t^2 c_2, \dots, t^r c_r) = t^m P(c_1, \dots, c_r)$. -/
theorem aeval_scale_of_isWeightedHomogeneous {r m : ℕ} {A : Type u} [CommRing A] [Algebra ℝ A]
    {P : MvPolynomial (Fin r) ℝ} (hP : P.IsWeightedHomogeneous (chernWeight r) m)
    (t : A) (c : Fin r → A) :
    MvPolynomial.aeval (fun j ↦ t ^ (j.val + 1) * c j) P = t ^ m * MvPolynomial.aeval c P :=
  aeval_scale_of_isWeightedHomogeneous_gen hP t c

/-- **Cartan Duality Sign Law for Chern-Weighted Polynomials**: replacing $c_k$ by $(-1)^k c_k$
multiplies any Chern-weighted homogeneous polynomial of weight $m$ by $(-1)^m$. -/
theorem aeval_cartanDual_of_isWeightedHomogeneous {r m : ℕ} {A : Type u} [CommRing A]
    [Algebra ℝ A] {P : MvPolynomial (Fin r) ℝ}
    (hP : P.IsWeightedHomogeneous (chernWeight r) m) (c : Fin r → A) :
    MvPolynomial.aeval (fun j ↦ (-1 : A) ^ (j.val + 1) * c j) P =
      (-1 : A) ^ m * MvPolynomial.aeval c P :=
  aeval_scale_of_isWeightedHomogeneous hP (-1 : A) c

/-- Homogeneous scaling law for curvature-root polynomials: $Q(t\theta) = t^m Q(\theta)$. -/
theorem aeval_scale_of_isHomogeneous {r m : ℕ} {A : Type u} [CommRing A] [Algebra ℝ A]
    {Q : MvPolynomial (Fin r) ℝ} (hQ : Q.IsHomogeneous m) (t : A) (θ : Fin r → A) :
    MvPolynomial.aeval (fun i ↦ t * θ i) Q = t ^ m * MvPolynomial.aeval θ Q := by
  simpa only [pow_one] using
    aeval_scale_of_isWeightedHomogeneous_gen (w := fun _ : Fin r ↦ (1 : ℕ)) hQ t θ

/-- **Cartan Duality Sign Law for Homogeneous Curvature Polynomials**: $Q(-\theta) =
(-1)^m Q(\theta)$ for every degree-$m$ homogeneous polynomial $Q$. -/
theorem aeval_neg_of_isHomogeneous {r m : ℕ} {A : Type u} [CommRing A] [Algebra ℝ A]
    {Q : MvPolynomial (Fin r) ℝ} (hQ : Q.IsHomogeneous m) (θ : Fin r → A) :
    MvPolynomial.aeval (fun i ↦ -θ i) Q = (-1 : A) ^ m * MvPolynomial.aeval θ Q := by
  simpa using aeval_scale_of_isHomogeneous hQ (-1 : A) θ

/-- Elementary symmetric polynomials reverse sign by $(-1)^k$ under $\theta \mapsto -\theta$. -/
theorem aeval_esymm_neg {r k : ℕ} {A : Type u} [CommRing A] [Algebra ℝ A] (θ : Fin r → A) :
    MvPolynomial.aeval (fun i ↦ -θ i) (MvPolynomial.esymm (Fin r) ℝ k) =
      (-1 : A) ^ k * MvPolynomial.aeval θ (MvPolynomial.esymm (Fin r) ℝ k) :=
  aeval_neg_of_isHomogeneous (isHomogeneous_esymm r k) θ

/-- Bridge to `AlgebraicTopology.chernClass`: $c_k(\theta)$ agrees with `MvPolynomial.esymm`. -/
theorem chernClass_eq_aeval_esymm {r : ℕ} {A : Type u} [CommRing A] [Algebra ℝ A]
    (θ : Fin r → A) (k : ℕ) :
    AlgebraicTopology.chernClass θ k = MvPolynomial.aeval θ (MvPolynomial.esymm (Fin r) ℝ k) := by
  rw [AlgebraicTopology.chernClass_def, AlgebraicTopology.totalChernPoly_def,
    MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hpoly : (∏ i : Fin r, (1 + Polynomial.C (θ i) * Polynomial.X) : Polynomial A) =
      ((Finset.univ.val.map θ).map fun a ↦ (Polynomial.X * Polynomial.C a + 1)).prod := by
    rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [Function.comp_apply]; ring
  rw [hpoly]
  have hcoeff : ∀ (s : Multiset A) (j : ℕ),
      (s.map fun a ↦ (Polynomial.X * Polynomial.C a + 1 : Polynomial A)).prod.coeff j =
        s.esymm j := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro j; cases j with
      | zero => simp
      | succ n =>
        rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one,
          ite_eq_right (fun h ↦ (Nat.succ_ne_zero n h).elim), Multiset.esymm,
          Multiset.powersetCard_zero_right, Multiset.map_zero, Multiset.sum_zero]
    | cons a s ih =>
      intro j; rw [Multiset.map_cons, Multiset.prod_cons]
      cases j with
      | zero =>
        rw [Multiset.esymm_zero, add_mul, one_mul, Polynomial.coeff_add, mul_assoc,
          Polynomial.coeff_X_mul_zero, zero_add]
        simpa [Multiset.esymm_zero] using ih 0
      | succ n =>
        rw [Multiset.esymm_cons, add_mul, one_mul, Polynomial.coeff_add, mul_assoc,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, ih n, ih (n + 1), add_comm]
  exact hcoeff (Finset.univ.val.map θ) k

/-- Cartan duality matches `AlgebraicTopology.dualChernSeq` on negated Chern roots. -/
theorem dualChernSeq_chernClass_eq_neg {r : ℕ} {A : Type u} [CommRing A] [Algebra ℝ A]
    (θ : Fin r → A) (k : ℕ) :
    AlgebraicTopology.dualChernSeq (AlgebraicTopology.chernClass θ) k =
      AlgebraicTopology.chernClass (fun i ↦ -θ i) k := by
  rw [AlgebraicTopology.dualChernSeq_apply, chernClass_eq_aeval_esymm,
    chernClass_eq_aeval_esymm, aeval_esymm_neg]

/-- Unique Chern-class polynomial $P \in \mathbb{R}[C_1, \dots, C_r]$ representing a symmetric
curvature-root polynomial $Q \in \mathbb{R}[X_0, \dots, X_{r-1}]^{S_r}$. -/
noncomputable def chernPolyOfSymmetric {r : ℕ} (Q : MvPolynomial (Fin r) ℝ)
    (hQ : Q.IsSymmetric) : MvPolynomial (Fin r) ℝ :=
  (MvPolynomial.esymmAlgEquiv (Fin r) ℝ (Fintype.card_fin r)).symm ⟨Q, hQ⟩

/-- Applying `MvPolynomial.esymmAlgHom` to a Chern-weighted homogeneous polynomial of weight $m$
yields a homogeneous symmetric polynomial of degree $m$. -/
theorem isHomogeneous_esymmAlgHom_of_isWeightedHomogeneous {r m : ℕ}
    {P : MvPolynomial (Fin r) ℝ} (hP : P.IsWeightedHomogeneous (chernWeight r) m) :
    ((MvPolynomial.esymmAlgHom (Fin r) ℝ r P : MvPolynomial (Fin r) ℝ)).IsHomogeneous m := by
  refine MvPolynomial.IsWeightedHomogeneous.induction_on (motive := fun q _ ↦
    ((MvPolynomial.esymmAlgHom (Fin r) ℝ r q : MvPolynomial (Fin r) ℝ)).IsHomogeneous m)
    ?_ ?_ ?_ hP
  · simpa using MvPolynomial.isHomogeneous_zero (Fin r) ℝ m
  · intro p q _ _ hp hq; simpa [map_add] using hp.add hq
  · intro d a hd
    have hmon : (MvPolynomial.esymmAlgHom (Fin r) ℝ r (MvPolynomial.monomial d a) :
        MvPolynomial (Fin r) ℝ) = MvPolynomial.C a * ∏ j ∈ d.support,
          (MvPolynomial.esymm (Fin r) ℝ (j.val + 1)) ^ (d j) := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      simp [MvPolynomial.esymmAlgHom]
    rw [hmon]
    have hprod := MvPolynomial.IsHomogeneous.prod d.support
      (fun j ↦ (MvPolynomial.esymm (Fin r) ℝ (j.val + 1)) ^ (d j))
      (fun j ↦ (j.val + 1) * d j) fun j _ ↦ (isHomogeneous_esymm r (j.val + 1)).pow (d j)
    have hsum : ∑ j ∈ d.support, (j.val + 1) * d j = m := by
      rw [← hd, Finsupp.weight_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [chernWeight, smul_eq_mul, mul_comm]
    rw [hsum] at hprod; exact hprod.C_mul a

private lemma sum_range_weightedHomogeneousComponent {r : ℕ} (P : MvPolynomial (Fin r) ℝ) :
    ∑ k ∈ Finset.range (P.weightedTotalDegree (chernWeight r) + 1),
      MvPolynomial.weightedHomogeneousComponent (chernWeight r) k P = P := by
  have hsub : Function.support (fun k ↦ MvPolynomial.weightedHomogeneousComponent
      (chernWeight r) k P) ⊆ ↑(Finset.range (P.weightedTotalDegree (chernWeight r) + 1)) := by
    intro k hk
    rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt; push Not at hlt
    exact hk (MvPolynomial.weightedHomogeneousComponent_eq_zero (w := chernWeight r) k P
      (Nat.lt_of_succ_le hlt))
  rw [← finsum_eq_sum_of_support_subset _ hsub]
  exact MvPolynomial.finsum_weightedHomogeneousComponent (chernWeight r) P

/-- **Graded Fundamental Theorem of Symmetric Polynomials**: any symmetric homogeneous degree-$m$
polynomial $Q$ maps to a Chern-weighted homogeneous polynomial `chernPolyOfSymmetric Q hQ` of
weight $m$. -/
theorem isWeightedHomogeneous_chernPolyOfSymmetric {r m : ℕ}
    {Q : MvPolynomial (Fin r) ℝ} (hQsym : Q.IsSymmetric) (hQhom : Q.IsHomogeneous m) :
    (chernPolyOfSymmetric Q hQsym).IsWeightedHomogeneous (chernWeight r) m := by
  set P := chernPolyOfSymmetric Q hQsym
  have hPQ : (MvPolynomial.esymmAlgHom (Fin r) ℝ r P : MvPolynomial (Fin r) ℝ) = Q :=
    congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin r) ℝ (Fintype.card_fin r)).apply_symm_apply ⟨Q, hQsym⟩)
  set N := P.weightedTotalDegree (chernWeight r)
  have hcomp_zero : ∀ j : ℕ, j ≠ m →
      MvPolynomial.weightedHomogeneousComponent (chernWeight r) j P = 0 := by
    intro j hjm
    by_cases hjN : j < N + 1
    · have hdecomp : Q = ∑ k ∈ Finset.range (N + 1),
          (MvPolynomial.esymmAlgHom (Fin r) ℝ r
            (MvPolynomial.weightedHomogeneousComponent (chernWeight r) k P) :
            MvPolynomial (Fin r) ℝ) := by
        rw [← hPQ]
        conv_lhs => rw [← sum_range_weightedHomogeneousComponent P]
        rw [map_sum]; exact map_sum (Subalgebra.val _) _ _
      have hQj : MvPolynomial.homogeneousComponent j Q = 0 :=
        MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_ne j hQhom hjm
      have hsumj : MvPolynomial.homogeneousComponent j Q =
          (MvPolynomial.esymmAlgHom (Fin r) ℝ r
            (MvPolynomial.weightedHomogeneousComponent (chernWeight r) j P) :
            MvPolynomial (Fin r) ℝ) := by
        rw [hdecomp, map_sum, Finset.sum_eq_single j]
        · exact MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same
            (isHomogeneous_esymmAlgHom_of_isWeightedHomogeneous
              (MvPolynomial.weightedHomogeneousComponent_mem (chernWeight r) P j))
        · intro k _ hkj
          exact MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_ne j
            (isHomogeneous_esymmAlgHom_of_isWeightedHomogeneous
              (MvPolynomial.weightedHomogeneousComponent_mem (chernWeight r) P k))
            (Ne.symm hkj)
        · intro hnot; exact (hnot (Finset.mem_range.mpr hjN)).elim
      have heval0 : MvPolynomial.esymmAlgHom (Fin r) ℝ r
          (MvPolynomial.weightedHomogeneousComponent (chernWeight r) j P) = 0 :=
        Subtype.ext (by simpa [hQj] using hsumj.symm)
      exact MvPolynomial.esymmAlgHom_injective ℝ (le_of_eq (Fintype.card_fin r).symm)
        (by simpa [map_zero] using heval0)
    · push Not at hjN
      exact MvPolynomial.weightedHomogeneousComponent_eq_zero (w := chernWeight r) j P
        (Nat.lt_of_succ_le hjN)
  have hPeq : P = MvPolynomial.weightedHomogeneousComponent (chernWeight r) m P := by
    by_cases hmN : m < N + 1
    · conv_lhs => rw [← sum_range_weightedHomogeneousComponent P]
      rw [Finset.sum_eq_single m]
      · intro k _ hkm; exact hcomp_zero k hkm
      · intro hnot; exact (hnot (Finset.mem_range.mpr hmN)).elim
    · push Not at hmN
      have hP0 : P = 0 := by
        rw [← sum_range_weightedHomogeneousComponent P]
        exact Finset.sum_eq_zero fun k hk ↦
          hcomp_zero k (Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hmN))
      simp [hP0]
  rw [hPeq]; exact MvPolynomial.weightedHomogeneousComponent_mem (chernWeight r) P m

/-- Evaluating `chernPolyOfSymmetric Q hQ` on elementary symmetric Chern classes recovers
evaluating $Q$ directly on curvature roots $\theta$. -/
theorem aeval_chernPolyOfSymmetric {r : ℕ} {A : Type u} [CommRing A] [Algebra ℝ A]
    (Q : MvPolynomial (Fin r) ℝ) (hQ : Q.IsSymmetric) (θ : Fin r → A) :
    MvPolynomial.aeval (fun j : Fin r ↦ MvPolynomial.aeval θ
      (MvPolynomial.esymm (Fin r) ℝ (j.val + 1))) (chernPolyOfSymmetric Q hQ) =
      MvPolynomial.aeval θ Q := by
  have hPQ : (MvPolynomial.esymmAlgHom (Fin r) ℝ r (chernPolyOfSymmetric Q hQ) :
      MvPolynomial (Fin r) ℝ) = Q :=
    congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin r) ℝ (Fintype.card_fin r)).apply_symm_apply ⟨Q, hQ⟩)
  conv_rhs => rw [← hPQ]
  change MvPolynomial.aeval (fun j : Fin r ↦
      MvPolynomial.aeval θ (MvPolynomial.esymm (Fin r) ℝ (j.val + 1)))
      (chernPolyOfSymmetric Q hQ) =
    (MvPolynomial.aeval θ).comp
      ((Subalgebra.val _).comp (MvPolynomial.esymmAlgHom (Fin r) ℝ r))
      (chernPolyOfSymmetric Q hQ)
  congr 1; ext j; simp [MvPolynomial.esymmAlgHom]

/-- **Uniqueness of the Chern-Class Polynomial Representation**: `chernPolyOfSymmetric Q hQ` is
the unique polynomial $P \in \mathbb{R}[C_1, \dots, C_r]$ satisfying
$P(e_1, \dots, e_r) = Q$. -/
theorem chernPolyOfSymmetric_unique {r : ℕ} {Q : MvPolynomial (Fin r) ℝ} (hQ : Q.IsSymmetric)
    {P : MvPolynomial (Fin r) ℝ}
    (hP : (MvPolynomial.esymmAlgHom (Fin r) ℝ r P : MvPolynomial (Fin r) ℝ) = Q) :
    P = chernPolyOfSymmetric Q hQ := by
  apply MvPolynomial.esymmAlgHom_injective ℝ (le_of_eq (Fintype.card_fin r).symm)
  have hPQ : MvPolynomial.esymmAlgHom (Fin r) ℝ r (chernPolyOfSymmetric Q hQ) = ⟨Q, hQ⟩ :=
    (MvPolynomial.esymmAlgEquiv (Fin r) ℝ (Fintype.card_fin r)).apply_symm_apply ⟨Q, hQ⟩
  exact (Subtype.ext hP).trans hPQ.symm

/-! ### Section 2: Hermitian Symmetric Pairs and Equivariant Homogeneous Bundles -/

/-- Pure-data specification of a Hermitian symmetric domain $D = G/K$ paired with its compact
dual $D^\vee = G_c/K$. -/
structure HermitianSymmetricPair where
  /-- Complex dimension $d = \dim_{\mathbb{C}} D = \dim_{\mathbb{C}} D^\vee$. -/
  complexDim : ℕ
  /-- Compact dual volume $\mathrm{vol}(D^\vee)$ under the matched invariant volume form. -/
  compactDualVol : ℝ
  /-- Topological Euler characteristic $\chi(D^\vee) = \int_{D^\vee} c_d(T_{D^\vee})$. -/
  compactDualEuler : ℤ

/-- Product of two Hermitian symmetric pairs $(D_1, D_1^\vee) \times (D_2, D_2^\vee)$. -/
@[expose] def HermitianSymmetricPair.prod
    (S₁ S₂ : HermitianSymmetricPair) : HermitianSymmetricPair where
  complexDim := S₁.complexDim + S₂.complexDim
  compactDualVol := S₁.compactDualVol * S₂.compactDualVol
  compactDualEuler := S₁.compactDualEuler * S₂.compactDualEuler

/-- Pure-data carrier for an equivariant homogeneous vector bundle pair $(E, E^\vee)$ of rank $r$
over $(D = G/K, D^\vee = G_c/K)$ with Chern forms in $A$ and matched top-form density $\tau$. -/
structure HomogeneousBundle (S : HermitianSymmetricPair) (r : ℕ) (A : Type u)
    [CommRing A] [Algebra ℝ A] where
  /-- Invariant Chern forms $c_1(\overline{E}), \dots, c_r(\overline{E}) \in A$ on $D = G/K$. -/
  domainChern : Fin r → A
  /-- Invariant Chern forms $c_1(E^\vee), \dots, c_r(E^\vee) \in A$ on $D^\vee = G_c/K$. -/
  dualChern : Fin r → A
  /-- Basepoint top-degree density $\tau : A \to_{\mathbb{R}} \mathbb{R}$ matching $\mu_D$ and
  $\mu^\vee$. -/
  topDensity : A →ₗ[ℝ] ℝ

/-- Cartan duality predicate: $c_k(\Theta_D) = (-1)^k c_k(\Theta_{D^\vee})$ for
$k = 1, \dots, r$. -/
@[expose] def IsCartanDualBundle {S : HermitianSymmetricPair} {r : ℕ} {A : Type u}
    [CommRing A] [Algebra ℝ A] (E : HomogeneousBundle S r A) : Prop :=
  ∀ j : Fin r, E.domainChern j = (-1 : A) ^ (j.val + 1) * E.dualChern j

namespace HomogeneousBundle

variable {S : HermitianSymmetricPair} {r : ℕ} {A : Type u} [CommRing A] [Algebra ℝ A]

/-- Evaluation $P(c_1(\overline{E}), \dots, c_r(\overline{E})) \in A$ on $D = G/K$. -/
@[expose] noncomputable def domainChernForm (E : HomogeneousBundle S r A)
    (P : MvPolynomial (Fin r) ℝ) : A := MvPolynomial.aeval E.domainChern P
/-- Evaluation $P(c_1(E^\vee), \dots, c_r(E^\vee)) \in A$ on $D^\vee = G_c/K$. -/
@[expose] noncomputable def dualChernForm (E : HomogeneousBundle S r A)
    (P : MvPolynomial (Fin r) ℝ) : A := MvPolynomial.aeval E.dualChern P
/-- Compact-dual top Chern number $\int_{D^\vee} P(c(E^\vee))$. -/
@[expose] noncomputable def dualChernNumber (E : HomogeneousBundle S r A)
    (P : MvPolynomial (Fin r) ℝ) : ℝ := S.compactDualVol * E.topDensity (E.dualChernForm P)
/-- Constructs a Cartan-dual bundle pair from compact-dual curvature roots $\theta^\vee$. -/
@[expose] noncomputable def ofCurvatureRoots (S : HermitianSymmetricPair) (θDual : Fin r → A)
    (topDensity : A →ₗ[ℝ] ℝ) : HomogeneousBundle S r A where
  domainChern j := MvPolynomial.aeval (fun i ↦ -θDual i) (MvPolynomial.esymm (Fin r) ℝ (j.val + 1))
  dualChern j := MvPolynomial.aeval θDual (MvPolynomial.esymm (Fin r) ℝ (j.val + 1))
  topDensity := topDensity
/-- Every bundle constructed from negated curvature roots satisfies Cartan duality. -/
theorem isCartanDualBundle_ofCurvatureRoots (S : HermitianSymmetricPair) (θDual : Fin r → A)
    (topDensity : A →ₗ[ℝ] ℝ) :
    IsCartanDualBundle (ofCurvatureRoots S θDual topDensity) := fun _ ↦ aeval_esymm_neg θDual
/-- Dual vector bundle pair $(E^*, (E^\vee)^*)$ reversing Chern class signs by $(-1)^k$. -/
@[expose] def dual (E : HomogeneousBundle S r A) : HomogeneousBundle S r A where
  domainChern j := (-1 : A) ^ (j.val + 1) * E.domainChern j
  dualChern j := (-1 : A) ^ (j.val + 1) * E.dualChern j
  topDensity := E.topDensity
/-- Cartan duality is preserved under dualizing vector bundles. -/
theorem isCartanDualBundle_dual {E : HomogeneousBundle S r A} (hE : IsCartanDualBundle E) :
    IsCartanDualBundle E.dual := fun j ↦ by simp only [dual, hE j]
/-- Determinant line bundle $\det(E)$ of a positive-rank homogeneous vector bundle $E$. -/
@[expose] def detBundle {n : ℕ} (E : HomogeneousBundle S (n + 1) A) : HomogeneousBundle S 1 A where
  domainChern _ := E.domainChern 0
  dualChern _ := E.dualChern 0
  topDensity := E.topDensity
/-- Determinant line bundles inherit Cartan duality. -/
theorem isCartanDualBundle_detBundle {n : ℕ} {E : HomogeneousBundle S (n + 1) A}
    (hE : IsCartanDualBundle E) : IsCartanDualBundle E.detBundle := fun j ↦ by
  obtain rfl : j = 0 := Subsingleton.elim j 0; exact hE 0
/-- Integer tensor power $L^{\otimes k}$ of a rank-$1$ homogeneous line bundle $L$. -/
@[expose] def tensorPower (L : HomogeneousBundle S 1 A) (k : ℤ) : HomogeneousBundle S 1 A where
  domainChern j := (k : A) * L.domainChern j
  dualChern j := (k : A) * L.dualChern j
  topDensity := L.topDensity
/-- Cartan duality is preserved under integer tensor powers of line bundles. -/
theorem isCartanDualBundle_tensorPower {L : HomogeneousBundle S 1 A}
    (hL : IsCartanDualBundle L) (k : ℤ) : IsCartanDualBundle (L.tensorPower k) := fun j ↦ by
  simp only [tensorPower, hL j]; ring
/-- Pullback of a homogeneous bundle along an $\mathbb{R}$-algebra homomorphism
$f : A \to_{\mathbb{R}} B$ with target top-degree density $\widetilde{\tau}$. -/
@[expose] def mapAlgHom {B : Type u} [CommRing B] [Algebra ℝ B] (E : HomogeneousBundle S r A)
    (f : A →ₐ[ℝ] B) (topDensityUp : B →ₗ[ℝ] ℝ) : HomogeneousBundle S r B where
  domainChern j := f (E.domainChern j)
  dualChern j := f (E.dualChern j)
  topDensity := topDensityUp
/-- Cartan duality is preserved under pullback along any $\mathbb{R}$-algebra homomorphism. -/
theorem isCartanDualBundle_mapAlgHom {B : Type u} [CommRing B] [Algebra ℝ B]
    {E : HomogeneousBundle S r A} (hE : IsCartanDualBundle E)
    (f : A →ₐ[ℝ] B) (topDensityUp : B →ₗ[ℝ] ℝ) :
    IsCartanDualBundle (E.mapAlgHom f topDensityUp) := fun j ↦ by
  simp only [mapAlgHom, hE j, map_mul, map_pow, map_neg, map_one]
/-- Compact-dual Chern numbers are invariant under pullback with pushforward-compatible top
density $\widetilde{\tau} \circ f = \tau$. -/
theorem dualChernNumber_mapAlgHom {B : Type u} [CommRing B] [Algebra ℝ B]
    (E : HomogeneousBundle S r A) (f : A →ₐ[ℝ] B) (topDensityUp : B →ₗ[ℝ] ℝ)
    (hpush : ∀ u : A, topDensityUp (f u) = E.topDensity u) (P : MvPolynomial (Fin r) ℝ) :
    (E.mapAlgHom f topDensityUp).dualChernNumber P = E.dualChernNumber P := by
  have hcomp : MvPolynomial.aeval (fun j ↦ f (E.dualChern j)) =
      f.comp (MvPolynomial.aeval E.dualChern) := by ext j; simp
  simp only [dualChernNumber, dualChernForm, mapAlgHom, hcomp, AlgHom.comp_apply, hpush]

/-- **Invariant Curvature Form Cartan Duality**: $P(c(\Theta_D)) = (-1)^m P(c(\Theta_{D^\vee}))$
for any Chern-weighted homogeneous polynomial $P$ of weight $m$. -/
theorem domainChernForm_eq_cartanDual {m : ℕ} {E : HomogeneousBundle S r A}
    (hE : IsCartanDualBundle E) {P : MvPolynomial (Fin r) ℝ}
    (hP : P.IsWeightedHomogeneous (chernWeight r) m) :
    E.domainChernForm P = (-1 : A) ^ m * E.dualChernForm P := by
  rw [domainChernForm, dualChernForm, show E.domainChern = fun j ↦ (-1 : A) ^ (j.val + 1) *
    E.dualChern j from funext hE]
  exact aeval_cartanDual_of_isWeightedHomogeneous hP E.dualChern

/-- **Top-Degree Density Cartan Duality**: $\tau(P(c(\overline{E}))) = (-1)^d
\tau(P(c(E^\vee)))$ for top-weight polynomials $P$. -/
theorem topDensity_domainChernForm_eq {E : HomogeneousBundle S r A}
    (hE : IsCartanDualBundle E) {P : MvPolynomial (Fin r) ℝ}
    (hP : P.IsWeightedHomogeneous (chernWeight r) S.complexDim) :
    E.topDensity (E.domainChernForm P) =
      hirzebruchSign S.complexDim * E.topDensity (E.dualChernForm P) := by
  rw [domainChernForm_eq_cartanDual hE hP]
  have hsmul : (-1 : A) ^ S.complexDim * E.dualChernForm P =
      hirzebruchSign S.complexDim • E.dualChernForm P := by
    rw [hirzebruchSign, Algebra.smul_def, map_pow, map_neg, map_one]
  rw [hsmul, map_smul, smul_eq_mul]

/-- The top Chern monomial $c_1^d$ on $\det(E)$ matches $C_1^d$ on $E$. -/
theorem dualChernNumber_detBundle_pow {n : ℕ} (E : HomogeneousBundle S (n + 1) A) (d : ℕ) :
    E.detBundle.dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ d) =
      E.dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℝ) ^ d) := by
  simp [dualChernNumber, dualChernForm, detBundle]

/-- Scaling law $\int_{D^\vee} c_1((L^\vee)^{\otimes k})^d = k^d \int_{D^\vee} c_1(L^\vee)^d$. -/
theorem dualChernNumber_tensorPower_line (L : HomogeneousBundle S 1 A) (k : ℤ) (d : ℕ) :
    (L.tensorPower k).dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ d) =
      (k : ℝ) ^ d * L.dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ d) := by
  simp only [dualChernNumber, dualChernForm, tensorPower, map_pow, MvPolynomial.aeval_X, mul_pow]
  have hsmul : (k : A) ^ d * L.dualChern 0 ^ d = ((k : ℝ) ^ d) • (L.dualChern 0 ^ d) := by
    rw [Algebra.smul_def, map_pow, map_intCast]
  rw [hsmul, map_smul, smul_eq_mul]; ring

/-- The pure first-Chern power $C_1^d$ is Chern-weighted homogeneous of weight $d$. -/
theorem isWeightedHomogeneous_firstChern_pow (r d : ℕ) [NeZero r] :
    ((MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) ℝ) ^ d).IsWeightedHomogeneous
      (chernWeight r) d := by
  simpa [chernWeight] using (MvPolynomial.isWeightedHomogeneous_X (R := ℝ) (chernWeight r)
    (0 : Fin r)).pow d

/-- The top Chern variable $C_r$ is Chern-weighted homogeneous of weight $r$. -/
theorem isWeightedHomogeneous_topChern (r : ℕ) [NeZero r] :
    (MvPolynomial.X (⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ : Fin r) :
      MvPolynomial (Fin r) ℝ).IsWeightedHomogeneous (chernWeight r) r := by
  have hval : r - 1 + 1 = r := Nat.sub_add_cancel NeZero.one_le
  simpa [chernWeight, hval] using MvPolynomial.isWeightedHomogeneous_X (R := ℝ) (chernWeight r)
    (⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ : Fin r)

end HomogeneousBundle

/-! ### Section 3: Arithmetic Quotients and Invariant Chern--Weil Proportionality -/

/-- Pure-data carrier for a finite-volume arithmetic quotient $\Gamma \backslash D$. -/
structure ArithmeticQuotient (S : HermitianSymmetricPair) where
  /-- Finite invariant volume $\mathrm{vol}(\Gamma \backslash D)$ under $\mu_D$. -/
  quotientVol : ℝ
/-- Predicate asserting strictly positive finite volume $\mathrm{vol}(\Gamma \backslash D) > 0$. -/
@[expose] def IsFinitePositiveVolume {S : HermitianSymmetricPair}
    (X : ArithmeticQuotient S) : Prop := 0 < X.quotientVol
/-- Finite-index covering quotient $\Gamma' \backslash D \to \Gamma \backslash D$ of degree $N$. -/
@[expose] def ArithmeticQuotient.finiteIndexCover {S : HermitianSymmetricPair}
    (X : ArithmeticQuotient S) (N : ℕ) : ArithmeticQuotient S where
  quotientVol := (N : ℝ) * X.quotientVol
/-- Hirzebruch's signed proportionality constant $\lambda(\Gamma \backslash D) =
(-1)^{\dim_{\mathbb{C}} D} \frac{\mathrm{vol}(\Gamma \backslash D)}{\mathrm{vol}(D^\vee)}$. -/
@[expose] noncomputable def proportionalityFactor {S : HermitianSymmetricPair}
    (X : ArithmeticQuotient S) : ℝ :=
  hirzebruchSign S.complexDim * (X.quotientVol / S.compactDualVol)
/-- Invariant Chern--Weil integral $\int_{\Gamma \backslash D} P(c(\overline{E}))$. -/
@[expose] noncomputable def chernWeilIntegral {S : HermitianSymmetricPair} {r : ℕ} {A : Type u}
    [CommRing A] [Algebra ℝ A] (X : ArithmeticQuotient S) (E : HomogeneousBundle S r A)
    (P : MvPolynomial (Fin r) ℝ) : ℝ := X.quotientVol * E.topDensity (E.domainChernForm P)
/-- **Invariant Chern--Weil Proportionality Theorem (Hirzebruch 1958; Mumford 1977)**:
$\int_{\Gamma \backslash D} P(c(\overline{E})) = \lambda(\Gamma \backslash D)
\int_{D^\vee} P(c(E^\vee))$ for any weight-$d$ Chern polynomial $P$. -/
theorem chernWeilIntegral_proportionality {S : HermitianSymmetricPair} {r : ℕ} {A : Type u}
    [CommRing A] [Algebra ℝ A] (hS : 0 < S.compactDualVol) (X : ArithmeticQuotient S)
    {E : HomogeneousBundle S r A} (hE : IsCartanDualBundle E) {P : MvPolynomial (Fin r) ℝ}
    (hP : P.IsWeightedHomogeneous (chernWeight r) S.complexDim) :
    chernWeilIntegral X E P = proportionalityFactor X * E.dualChernNumber P := by
  have hvol : S.compactDualVol ≠ 0 := ne_of_gt hS
  rw [chernWeilIntegral, E.topDensity_domainChernForm_eq hE hP, proportionalityFactor,
    HomogeneousBundle.dualChernNumber]
  field_simp [hvol]
/-- **Invariant Chern--Weil Proportionality for Symmetric Curvature Polynomials**. -/
theorem chernWeilIntegral_proportionality_symmetric {S : HermitianSymmetricPair} {r : ℕ}
    {A : Type u} [CommRing A] [Algebra ℝ A] (hS : 0 < S.compactDualVol)
    (X : ArithmeticQuotient S) {E : HomogeneousBundle S r A} (hE : IsCartanDualBundle E)
    {Q : MvPolynomial (Fin r) ℝ} (hQsym : Q.IsSymmetric) (hQhom : Q.IsHomogeneous S.complexDim) :
    chernWeilIntegral X E (chernPolyOfSymmetric Q hQsym) =
      proportionalityFactor X * E.dualChernNumber (chernPolyOfSymmetric Q hQsym) :=
  chernWeilIntegral_proportionality hS X hE
    (isWeightedHomogeneous_chernPolyOfSymmetric hQsym hQhom)
/-- **Denominator-Free Cross-Multiplication Proportionality**: valid for all top-weight Chern
polynomials without nonvanishing hypotheses on the denominator or $\mathrm{vol}(X)$. -/
theorem chernWeilIntegral_cross_mul_eq_dual {S : HermitianSymmetricPair} {r : ℕ} {A : Type u}
    [CommRing A] [Algebra ℝ A] (hS : 0 < S.compactDualVol) (X : ArithmeticQuotient S)
    {E : HomogeneousBundle S r A} (hE : IsCartanDualBundle E)
    {P₁ P₂ : MvPolynomial (Fin r) ℝ}
    (hP₁ : P₁.IsWeightedHomogeneous (chernWeight r) S.complexDim)
    (hP₂ : P₂.IsWeightedHomogeneous (chernWeight r) S.complexDim) :
    chernWeilIntegral X E P₁ * E.dualChernNumber P₂ =
      E.dualChernNumber P₁ * chernWeilIntegral X E P₂ := by
  rw [chernWeilIntegral_proportionality hS X hE hP₁,
    chernWeilIntegral_proportionality hS X hE hP₂]; ring
/-- **Hirzebruch Proportionality of Chern-Number Ratios**: when $\mathrm{vol}(X) > 0$ and
$\int_{D^\vee} P_2(c(E^\vee)) \neq 0$, ratios of top-weight Chern--Weil integrals on
$\Gamma \backslash D$ equal the corresponding compact-dual ratios. -/
theorem chernWeilIntegral_ratio_eq_dual_ratio {S : HermitianSymmetricPair} {r : ℕ} {A : Type u}
    [CommRing A] [Algebra ℝ A] (hS : 0 < S.compactDualVol) {X : ArithmeticQuotient S}
    (hX : IsFinitePositiveVolume X) {E : HomogeneousBundle S r A} (hE : IsCartanDualBundle E)
    {P₁ P₂ : MvPolynomial (Fin r) ℝ}
    (hP₁ : P₁.IsWeightedHomogeneous (chernWeight r) S.complexDim)
    (hP₂ : P₂.IsWeightedHomogeneous (chernWeight r) S.complexDim)
    (hne₂ : E.dualChernNumber P₂ ≠ 0) :
    chernWeilIntegral X E P₁ / chernWeilIntegral X E P₂ =
      E.dualChernNumber P₁ / E.dualChernNumber P₂ := by
  rw [chernWeilIntegral_proportionality hS X hE hP₁,
    chernWeilIntegral_proportionality hS X hE hP₂]
  have hfac : proportionalityFactor X ≠ 0 :=
    mul_ne_zero (hirzebruchSign_ne_zero _) (div_ne_zero (ne_of_gt hX) (ne_of_gt hS))
  rw [div_eq_div_iff (mul_ne_zero hfac hne₂) hne₂]; ring
/-- Multiplicativity of Chern--Weil integrals under finite-index subgroup covers of degree $N$. -/
theorem chernWeilIntegral_finiteIndexCover {S : HermitianSymmetricPair} {r : ℕ} {A : Type u}
    [CommRing A] [Algebra ℝ A] (X : ArithmeticQuotient S) (N : ℕ) (E : HomogeneousBundle S r A)
    (P : MvPolynomial (Fin r) ℝ) :
    chernWeilIntegral (X.finiteIndexCover N) E P = (N : ℝ) * chernWeilIntegral X E P := by
  simp [chernWeilIntegral, ArithmeticQuotient.finiteIndexCover, mul_assoc]
/-- Tensor-power scaling of $\int_{\Gamma \backslash D} c_1(\overline{L}^{\otimes k})^d$. -/
theorem chernWeilIntegral_tensorPower_line {S : HermitianSymmetricPair} {A : Type u}
    [CommRing A] [Algebra ℝ A] (hS : 0 < S.compactDualVol) (X : ArithmeticQuotient S)
    {L : HomogeneousBundle S 1 A} (hL : IsCartanDualBundle L) (k : ℤ) :
    chernWeilIntegral X (L.tensorPower k)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim) =
      (k : ℝ) ^ S.complexDim * (proportionalityFactor X *
        L.dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim)) := by
  rw [chernWeilIntegral_proportionality hS X (L.isCartanDualBundle_tensorPower hL k)
    (HomogeneousBundle.isWeightedHomogeneous_firstChern_pow 1 S.complexDim),
    L.dualChernNumber_tensorPower_line k S.complexDim]
  ring
/-- Orbifold Gauss--Bonnet Euler characteristic $\chi_{\mathrm{orb}}(\Gamma \backslash D)$. -/
@[expose] noncomputable def orbifoldEulerChar {S : HermitianSymmetricPair}
    (X : ArithmeticQuotient S) : ℝ := proportionalityFactor X * (S.compactDualEuler : ℝ)
/-- **Euler-Normalized Hirzebruch Proportionality** when $\chi(D^\vee) \neq 0$. -/
theorem chernWeilIntegral_eq_orbifoldEulerChar_ratio {S : HermitianSymmetricPair} {r : ℕ}
    {A : Type u} [CommRing A] [Algebra ℝ A] (hS : 0 < S.compactDualVol)
    (hχ : S.compactDualEuler ≠ 0) (X : ArithmeticQuotient S) {E : HomogeneousBundle S r A}
    (hE : IsCartanDualBundle E) {P : MvPolynomial (Fin r) ℝ}
    (hP : P.IsWeightedHomogeneous (chernWeight r) S.complexDim) :
    chernWeilIntegral X E P =
      (orbifoldEulerChar X / (S.compactDualEuler : ℝ)) * E.dualChernNumber P := by
  have hχR : (S.compactDualEuler : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hχ
  rw [chernWeilIntegral_proportionality hS X hE hP, orbifoldEulerChar, mul_div_cancel_right₀ _ hχR]
/-- **Cohomology Pullback Invariance of Chern--Weil Proportionality**: pulling back a
Cartan-dual bundle along an $\mathbb{R}$-algebra homomorphism $f : A \to_{\mathbb{R}} B$
with pushforward-compatible top density $\widetilde{\tau} \circ f = \tau$ preserves its
top-weight Chern--Weil integrals and proportionality identity. -/
theorem chernWeilIntegral_mapAlgHom {S : HermitianSymmetricPair} {r : ℕ} {A B : Type u}
    [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (hS : 0 < S.compactDualVol)
    (X : ArithmeticQuotient S) {E : HomogeneousBundle S r A} (hE : IsCartanDualBundle E)
    (f : A →ₐ[ℝ] B) (topDensityUp : B →ₗ[ℝ] ℝ)
    (hpush : ∀ u : A, topDensityUp (f u) = E.topDensity u) {P : MvPolynomial (Fin r) ℝ}
    (hP : P.IsWeightedHomogeneous (chernWeight r) S.complexDim) :
    chernWeilIntegral X (E.mapAlgHom f topDensityUp) P = chernWeilIntegral X E P ∧
      chernWeilIntegral X (E.mapAlgHom f topDensityUp) P =
        proportionalityFactor X * E.dualChernNumber P := by
  have hup := chernWeilIntegral_proportionality hS X
    (E.isCartanDualBundle_mapAlgHom hE f topDensityUp) hP
  rw [E.dualChernNumber_mapAlgHom f topDensityUp hpush P] at hup
  exact ⟨hup.trans (chernWeilIntegral_proportionality hS X hE hP).symm, hup⟩

/-- **Logarithmic Arakelov Metric-Twist Shift via Proportionality**: in a `LogChernPairingRing`,
rescaling $\overline{L}$ by $e^{-c/2}$ shifts `toroidalSelfHeight` by $\frac{(d+1)c}{2}$ times
the Mumford-proportional top geometric degree. -/
theorem toroidalSelfHeight_metricTwist_proportional {S : HermitianSymmetricPair} {A : Type u}
    [CommRing A] [Algebra ℝ A] {R : Type u} [CommRing R] [Algebra ℝ R]
    (C : LogChernPairingRing R) (hS : 0 < S.compactDualVol) (X : ArithmeticQuotient S)
    {L : HomogeneousBundle S 1 A} (hL : IsCartanDualBundle L) (Z x : R) (c : ℝ)
    (hgeom : C.geomDeg (Z * x ^ S.complexDim) =
      chernWeilIntegral X L ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim)) :
    toroidalSelfHeight S.complexDim C.arithDeg Z (x + C.constClass c) =
      toroidalSelfHeight S.complexDim C.arithDeg Z x +
        (((S.complexDim : ℝ) + 1) * c / 2) * (proportionalityFactor X *
          L.dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim)) := by
  rw [toroidalSelfHeight_metricTwist, hgeom, chernWeilIntegral_proportionality hS X hL
    (HomogeneousBundle.isWeightedHomogeneous_firstChern_pow 1 S.complexDim)]

/-- **Dimension-Locked Toroidal Blow-Up Compatibility for Geometric Degrees and Metric Twists**:
a birational `ToroidalBlowupPullback` between `LogChernPairingRing`s preserves the dimension-$d$
generic-fiber geometric degree (derived via the constant-class pairing) and preserves the
$(d+1)$-fold arithmetic self-height metric-twist shift at $d = \dim_{\mathbb{C}} D$. -/
theorem toroidal_blowup_metricTwist_proportional {S : HermitianSymmetricPair} {A : Type u}
    [CommRing A] [Algebra ℝ A] {R Rtilde : Type u} [CommRing R] [Algebra ℝ R]
    [CommRing Rtilde] [Algebra ℝ Rtilde] (C : LogChernPairingRing R)
    (Ctilde : LogChernPairingRing Rtilde) {s : ℕ} (B : ToroidalBlowupPullback R Rtilde s)
    (hdown : B.degDown = C.arithDeg) (hup : B.degUp = Ctilde.arithDeg)
    (hconst : ∀ c : ℝ, B.pullback (C.constClass c) = Ctilde.constClass c)
    (hS : 0 < S.compactDualVol) (X : ArithmeticQuotient S) {L : HomogeneousBundle S 1 A}
    (hL : IsCartanDualBundle L) (Z x : R) (c : ℝ)
    (hgeom : C.geomDeg (Z * x ^ S.complexDim) =
      chernWeilIntegral X L ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim)) :
    Ctilde.geomDeg (B.pullback Z * B.pullback x ^ S.complexDim) =
        proportionalityFactor X *
          L.dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim) ∧
      toroidalSelfHeight S.complexDim Ctilde.arithDeg (B.pullback Z)
          (B.pullback x + Ctilde.constClass c) =
        toroidalSelfHeight S.complexDim C.arithDeg Z x +
          (((S.complexDim : ℝ) + 1) * c / 2) * (proportionalityFactor X *
            L.dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim)) := by
  have hgeom_pull : Ctilde.geomDeg (B.pullback Z * B.pullback x ^ S.complexDim) =
      C.geomDeg (Z * x ^ S.complexDim) := by
    have h1 := Ctilde.arithDeg_mul_constClass (B.pullback (Z * x ^ S.complexDim)) 2
    have h2 := C.arithDeg_mul_constClass (Z * x ^ S.complexDim) 2
    rw [← hup, ← hconst 2, ← map_mul B.pullback, B.degUp_pullback, hdown] at h1
    rw [← map_pow B.pullback, ← map_mul B.pullback]; linarith
  have hgeom_up : Ctilde.geomDeg (B.pullback Z * B.pullback x ^ S.complexDim) =
      chernWeilIntegral X L ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim) :=
    hgeom_pull.trans hgeom
  refine ⟨hgeom_up.trans (chernWeilIntegral_proportionality hS X hL
    (HomogeneousBundle.isWeightedHomogeneous_firstChern_pow 1 S.complexDim)), ?_⟩
  rw [toroidalSelfHeight_metricTwist_proportional Ctilde hS X hL
    (B.pullback Z) (B.pullback x) c hgeom_up]
  have hht : toroidalSelfHeight S.complexDim Ctilde.arithDeg (B.pullback Z) (B.pullback x) =
      toroidalSelfHeight S.complexDim C.arithDeg Z x := by
    rw [← hup, ← hdown]
    exact toroidalChernHeight_pullback_eq B S.complexDim Z (fun _ ↦ x)
  rw [hht]

/-- **Toroidal Fan Refinement Invariance of Mumford-Proportional Geometric Degrees**: in complex
dimension $d = \dim_{\mathbb{C}} D$, any unimodular fan refinement
$\rho : \overline{X}_{\Sigma'} \to \overline{X}_\Sigma$ preserves geometric top degrees and yields
$k^d \lambda(X) \int_{D^\vee} c_1(L^\vee)^d$ for pure Baily--Borel pullbacks. -/
theorem toroidal_fan_refinement_proportionality {S : HermitianSymmetricPair} {A : Type u}
    [CommRing A] [Algebra ℝ A] {m m' : ℕ} (ρ : ToroidalRefinementMorphism S.complexDim m m')
    (hS : 0 < S.compactDualVol) (X : ArithmeticQuotient S) {L : HomogeneousBundle S 1 A}
    (hL : IsCartanDualBundle L) (k : ℤ) (c : Fin m → ℝ) :
    let vol₁ := chernWeilIntegral X L
      ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim)
    toroidalTopGeometricDegree (d := S.complexDim) ρ.targetMatrix vol₁ k (ρ.pullbackBoundary c) =
        toroidalTopGeometricDegree (d := S.complexDim) ρ.sourceMatrix vol₁ k c ∧
      toroidalTopGeometricDegree (d := S.complexDim) ρ.targetMatrix vol₁ k (ρ.pullbackBoundary 0) =
        (k : ℝ) ^ S.complexDim * (proportionalityFactor X *
          L.dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim)) := by
  dsimp only
  have hinv := toroidal_fan_refinement_volume_invariant ρ
    (chernWeilIntegral X L ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim)) k c
  refine ⟨hinv.1, ?_⟩
  rw [hinv.2, chernWeilIntegral_proportionality hS X hL
    (HomogeneousBundle.isWeightedHomogeneous_firstChern_pow 1 S.complexDim)]

/-! ### Section 4: Unitary Ball Quotients $U(n, 1)$ and Hilbert Modular Products -/

private lemma coeff_neg_X_pow (n : ℕ) :
    ((-Polynomial.X : Polynomial ℝ) ^ n).coeff n = (-1 : ℝ) ^ n := by
  rw [neg_eq_neg_one_mul, mul_pow,
    show (-1 : Polynomial ℝ) ^ n = Polynomial.C ((-1 : ℝ) ^ n) by simp,
    Polynomial.coeff_C_mul_X_pow]
  simp

/-- Hermitian symmetric pair $(B^n, \mathbb{P}^n)$ for $U(n, 1)$ with $\chi(\mathbb{P}^n) =
n + 1$. -/
@[expose] def unitaryBallPair (n : ℕ) (volPn : ℝ) : HermitianSymmetricPair where
  complexDim := n
  compactDualVol := volPn
  compactDualEuler := (n + 1 : ℤ)
/-- Fundamental weight-$1$ Hodge determinant bundle $\omega$ on $B^n$, dual to
$\mathcal{O}_{\mathbb{P}^n}(-1)$ ($c_1 = -h$) on $\mathbb{P}^n$. -/
@[expose] noncomputable def unitaryBallHodgeBundle (n : ℕ) (volPn : ℝ) :
    HomogeneousBundle (unitaryBallPair n volPn) 1 (Polynomial ℝ) where
  domainChern := ![Polynomial.X]
  dualChern := ![-Polynomial.X]
  topDensity := (1 / volPn) • Polynomial.lcoeff ℝ n
/-- The unitary ball Hodge line bundle satisfies Cartan duality unconditionally. -/
theorem isCartanDualBundle_unitaryBallHodgeBundle (n : ℕ) (volPn : ℝ) :
    IsCartanDualBundle (unitaryBallHodgeBundle n volPn) := fun j ↦ by
  obtain rfl : j = 0 := Subsingleton.elim j 0; simp [unitaryBallHodgeBundle]
/-- Compact-dual top Chern number $\int_{\mathbb{P}^n} c_1(\mathcal{O}(-1))^n = (-1)^n$. -/
theorem unitaryBallHodgeBundle_dualChernNumber {n : ℕ} {volPn : ℝ} (hvol : 0 < volPn) :
    (unitaryBallHodgeBundle n volPn).dualChernNumber
      ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ n) = (-1 : ℝ) ^ n := by
  have hne : volPn ≠ 0 := ne_of_gt hvol
  simp only [HomogeneousBundle.dualChernNumber, HomogeneousBundle.dualChernForm,
    unitaryBallHodgeBundle, unitaryBallPair, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    LinearMap.smul_apply, Polynomial.lcoeff_apply, smul_eq_mul, coeff_neg_X_pow]
  field_simp [hne]
/-- **Unitary Ball $U(n, 1)$ Hodge Degree Formula**. -/
theorem unitaryBall_hodge_degree_formula {n : ℕ} {volPn : ℝ} (hvol : 0 < volPn)
    (X : ArithmeticQuotient (unitaryBallPair n volPn)) (k : ℤ) :
    chernWeilIntegral X ((unitaryBallHodgeBundle n volPn).tensorPower k)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ n) =
      (k : ℝ) ^ n * (X.quotientVol / volPn) := by
  refine (chernWeilIntegral_tensorPower_line hvol X
    (isCartanDualBundle_unitaryBallHodgeBundle n volPn) k).trans ?_
  change (k : ℝ) ^ n * (proportionalityFactor X * (unitaryBallHodgeBundle n volPn).dualChernNumber
    ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ n)) = _
  rw [unitaryBallHodgeBundle_dualChernNumber hvol, proportionalityFactor]
  change (k : ℝ) ^ n * (hirzebruchSign n * (X.quotientVol / volPn) * hirzebruchSign n) = _
  rw [show hirzebruchSign n * (X.quotientVol / volPn) * hirzebruchSign n =
    hirzebruchSign n * (X.quotientVol / volPn) * (hirzebruchSign n * 1) by ring,
    hirzebruchSign_cancel, mul_one]
/-- Holomorphic tangent bundle pair $(T_{B^n}, T_{\mathbb{P}^n})$ with $c_k(T_{\mathbb{P}^n}) =
\binom{n+1}{k} h^k$. -/
@[expose] noncomputable def unitaryBallTangentBundle (n : ℕ) (volPn : ℝ) :
    HomogeneousBundle (unitaryBallPair n volPn) n (Polynomial ℝ) where
  domainChern j := Polynomial.C (((-1 : ℝ) ^ (j.val + 1)) * (Nat.choose (n + 1) (j.val + 1) : ℝ)) *
    Polynomial.X ^ (j.val + 1)
  dualChern j := Polynomial.C (Nat.choose (n + 1) (j.val + 1) : ℝ) * Polynomial.X ^ (j.val + 1)
  topDensity := (1 / volPn) • Polynomial.lcoeff ℝ n
/-- The unitary ball tangent bundle satisfies Cartan duality unconditionally. -/
theorem isCartanDualBundle_unitaryBallTangentBundle (n : ℕ) (volPn : ℝ) :
    IsCartanDualBundle (unitaryBallTangentBundle n volPn) := fun j ↦ by
  simp only [unitaryBallTangentBundle, map_mul, map_pow, map_neg, map_one]; ring
/-- Compact-dual top Chern number $c_1(T_{\mathbb{P}^n})^n = (n + 1)^n$. -/
theorem unitaryBallTangent_dual_c1_pow {n : ℕ} [NeZero n] {volPn : ℝ} (hvol : 0 < volPn) :
    (unitaryBallTangentBundle n volPn).dualChernNumber
        ((MvPolynomial.X (0 : Fin n) : MvPolynomial (Fin n) ℝ) ^ n) = ((n : ℝ) + 1) ^ n := by
  have hne : volPn ≠ 0 := ne_of_gt hvol
  simp only [HomogeneousBundle.dualChernNumber, HomogeneousBundle.dualChernForm,
    unitaryBallTangentBundle, unitaryBallPair, map_pow, MvPolynomial.aeval_X, LinearMap.smul_apply,
    Polynomial.lcoeff_apply, smul_eq_mul, Fin.val_zero, zero_add, pow_one, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one]
  rw [mul_pow, ← map_pow, Polynomial.coeff_C_mul_X_pow]; simp only [↓reduceIte]; field_simp [hne]
/-- Compact-dual top Chern number $c_n(T_{\mathbb{P}^n}) = n + 1 = \chi(\mathbb{P}^n)$. -/
theorem unitaryBallTangent_dual_cn {n : ℕ} [NeZero n] {volPn : ℝ} (hvol : 0 < volPn) :
    (unitaryBallTangentBundle n volPn).dualChernNumber
        (MvPolynomial.X (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) :
          MvPolynomial (Fin n) ℝ) = (n : ℝ) + 1 := by
  have hne : volPn ≠ 0 := ne_of_gt hvol
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel NeZero.one_le
  simp only [HomogeneousBundle.dualChernNumber, HomogeneousBundle.dualChernForm,
    unitaryBallTangentBundle, unitaryBallPair, MvPolynomial.aeval_X, LinearMap.smul_apply,
    Polynomial.lcoeff_apply, smul_eq_mul, hsub, Nat.choose_succ_self_right, Nat.cast_add,
    Nat.cast_one]
  rw [Polynomial.coeff_C_mul_X_pow]; simp only [↓reduceIte]; field_simp [hne]

/-- **Bogomolov--Miyaoka--Yau Chern Proportionality on $U(n, 1)$ Ball Quotients**:
$c_n(T_X) = \chi_{\mathrm{orb}}(X)$ and $c_1(T_X)^n = (n + 1)^{n - 1} c_n(T_X)$. -/
theorem unitaryBall_miyaokaYau_chern_ratio {n : ℕ} [NeZero n] {volPn : ℝ} (hvol : 0 < volPn)
    (X : ArithmeticQuotient (unitaryBallPair n volPn)) :
    let T := unitaryBallTangentBundle n volPn
    let c1n := chernWeilIntegral X T ((MvPolynomial.X (0 : Fin n) : MvPolynomial (Fin n) ℝ) ^ n)
    let cn := chernWeilIntegral X T
      (MvPolynomial.X (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) :
        MvPolynomial (Fin n) ℝ)
    cn = orbifoldEulerChar X ∧ c1n = ((n : ℝ) + 1) ^ (n - 1) * cn := by
  dsimp only
  have h1 := chernWeilIntegral_proportionality hvol X
    (isCartanDualBundle_unitaryBallTangentBundle n volPn)
    (HomogeneousBundle.isWeightedHomogeneous_firstChern_pow n n)
  have h2 := chernWeilIntegral_proportionality hvol X
    (isCartanDualBundle_unitaryBallTangentBundle n volPn)
    (HomogeneousBundle.isWeightedHomogeneous_topChern n)
  rw [unitaryBallTangent_dual_c1_pow hvol] at h1; rw [unitaryBallTangent_dual_cn hvol] at h2
  refine ⟨by rw [h2, orbifoldEulerChar]; simp [unitaryBallPair], ?_⟩
  rw [h1, h2]
  have hpow : ((n : ℝ) + 1) ^ n = ((n : ℝ) + 1) ^ (n - 1) * ((n : ℝ) + 1) := by
    calc ((n : ℝ) + 1) ^ n = ((n : ℝ) + 1) ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel NeZero.one_le]
      _ = ((n : ℝ) + 1) ^ (n - 1) * ((n : ℝ) + 1) := pow_succ _ _
  rw [hpow]; ring

/-- **Euler-to-Hodge Identity on $U(n, 1)$ Ball Quotients**:
$\deg(\omega^n) = \frac{(-1)^n}{n + 1} \chi_{\mathrm{orb}}(\Gamma \backslash B^n)$. -/
theorem unitaryBall_hodge_eq_euler_div {n : ℕ} {volPn : ℝ} (hvol : 0 < volPn)
    (X : ArithmeticQuotient (unitaryBallPair n volPn)) :
    chernWeilIntegral X (unitaryBallHodgeBundle n volPn)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ n) =
      (hirzebruchSign n / ((n : ℝ) + 1)) * orbifoldEulerChar X := by
  have h1 := unitaryBall_hodge_degree_formula hvol X 1
  simp only [HomogeneousBundle.tensorPower, Int.cast_one, one_mul, one_pow] at h1
  rw [h1, orbifoldEulerChar, proportionalityFactor]
  change X.quotientVol / volPn = hirzebruchSign n / ((n : ℝ) + 1) *
    (hirzebruchSign n * (X.quotientVol / volPn) * ((n + 1 : ℤ) : ℝ))
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [show hirzebruchSign n / ((n : ℝ) + 1) *
        (hirzebruchSign n * (X.quotientVol / volPn) * ((n : ℝ) + 1)) =
      hirzebruchSign n * (1 / ((n : ℝ) + 1)) *
        (hirzebruchSign n * ((X.quotientVol / volPn) * ((n : ℝ) + 1))) by ring,
    hirzebruchSign_cancel]
  field_simp [hpos]

/-- **Bridge to `GoodHermitianBundle` on $\mathbb{H} = B^1$ ($\mathbb{P}^1$)**: on any index-$N$
cover $X_N$ of $\mathrm{PSL}_2(\mathbb{Z}) \backslash \mathbb{H}$, the weight-$12m$ Petersson
pre-log-log bundle `peterssonBundle (12 * m) ((N : ℤ) * m)` has zero boundary Lelong residue,
Poincaré curvature density $\frac{12m}{4\pi}$, and exact coupled interior algebraic degree
`interiorChernDeg = N * m` equal to its $n = 1$ Chern--Weil proportionality integral. -/
theorem peterssonBundle_proportionality_dimOne (m : ℤ) (N : ℕ) :
    let X : ArithmeticQuotient (unitaryBallPair 1 (4 * Real.pi)) :=
      (⟨Real.pi / 3⟩ : ArithmeticQuotient (unitaryBallPair 1 (4 * Real.pi))).finiteIndexCover N
    let P : PreLogLogHermitianSheaf 1 := peterssonBundle (12 * m) ((N : ℤ) * m)
    P.boundaryLelongResidue = 0 ∧
      (∀ t : Fin 1 → ℝ, IsPolydiskPoint 1 t →
        P.chernCurvatureDensity t * ((t 0) ^ 2 * (logInv (t 0)) ^ 2) =
          ((12 * m : ℤ) : ℝ) / (4 * Real.pi)) ∧
      chernWeilIntegral X ((unitaryBallHodgeBundle 1 (4 * Real.pi)).tensorPower (12 * m))
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 1) =
        (P.interiorChernDeg : ℝ) ∧
      (P.interiorChernDeg : ℝ) = (((12 * m : ℤ) : ℝ) / (4 * Real.pi)) * X.quotientVol := by
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hdeg : ((peterssonBundle (12 * m) ((N : ℤ) * m)).interiorChernDeg : ℝ) =
      (N : ℝ) * (m : ℝ) := by
    change (((N : ℤ) * m : ℤ) : ℝ) = (N : ℝ) * (m : ℝ); push_cast; rfl
  refine ⟨PreLogLogHermitianSheaf.boundaryLelongResidue_eq_zero _, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [chernCurvatureDensity_peterssonBundle (12 * m) ((N : ℤ) * m) ht]
    have ht0 : t 0 ≠ 0 := ne_of_gt (ht 0).1
    have hlog : logInv (t 0) ≠ 0 := ne_of_gt (logInv_pos_of_mem_Ioo (ht.mem_Ioo_exp_neg_one 0))
    field_simp [ht0, hlog, hpi]
  · rw [unitaryBall_hodge_degree_formula h4pi _ (12 * m), hdeg]
    simp only [ArithmeticQuotient.finiteIndexCover]
    push_cast; field_simp [hpi]; ring
  · rw [hdeg]
    simp only [ArithmeticQuotient.finiteIndexCover]
    push_cast; field_simp [hpi]; ring

/-- **Bridge to `HilbertShimuraVolume` on $D = \mathbb{H}^2$ ($D^\vee = \mathbb{P}^1 \times
\mathbb{P}^1$)**: computes $\int_{\mathbb{P}^1 \times \mathbb{P}^1} c_1(\mathcal{O}(-1,-1))^2 = 2$
and recovers `mumford_hilbert_volume_proportionality` via `chernWeilIntegral_proportionality`. -/
theorem hilbertModularSurface_proportionality_eq {m : ℕ} (C : HirzebruchCuspChain m)
    (ν : ℚ) (hν : 0 < ν) (hBB : ℝ) (k : ℤ) :
    let S := (unitaryBallPair 1 1).prod (unitaryBallPair 1 1)
    let X : ArithmeticQuotient S := ⟨(ν : ℝ)⟩
    let L : HomogeneousBundle S 1 (Polynomial ℝ) :=
      { domainChern := ![Polynomial.X], dualChern := ![-Polynomial.X]
        topDensity := (2 : ℝ) • Polynomial.lcoeff ℝ 2 }
    IsCartanDualBundle L ∧
      L.dualChernNumber ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim) = 2 ∧
      (BailyBorelPullbackSheaf.purePullback C ν hν hBB k).geometricSelfIntersection =
        chernWeilIntegral X (L.tensorPower k)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim) ∧
      orbifoldEulerChar X =
        ((BailyBorelPullbackSheaf.purePullback C ν hν hBB 1).eulerVolume : ℝ) := by
  dsimp only
  set S := (unitaryBallPair 1 1).prod (unitaryBallPair 1 1)
  set X : ArithmeticQuotient S := ⟨(ν : ℝ)⟩
  set L : HomogeneousBundle S 1 (Polynomial ℝ) :=
    { domainChern := ![Polynomial.X], dualChern := ![-Polynomial.X]
      topDensity := (2 : ℝ) • Polynomial.lcoeff ℝ 2 }
  have hS : 0 < S.compactDualVol := by
    simp [S, HermitianSymmetricPair.prod, unitaryBallPair]
  have hL : IsCartanDualBundle L := fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0; simp [L]
  have hdual : L.dualChernNumber
      ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ S.complexDim) = 2 := by
    have hdim : S.complexDim = 2 := rfl
    rw [hdim]
    simp only [HomogeneousBundle.dualChernNumber, HomogeneousBundle.dualChernForm, L, S,
      HermitianSymmetricPair.prod, unitaryBallPair, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, LinearMap.smul_apply, Polynomial.lcoeff_apply, smul_eq_mul,
      coeff_neg_X_pow]
    norm_num
  refine ⟨hL, hdual, ?_, ?_⟩
  · rw [chernWeilIntegral_proportionality hS X (L.isCartanDualBundle_tensorPower hL k)
      (HomogeneousBundle.isWeightedHomogeneous_firstChern_pow 1 S.complexDim),
      L.dualChernNumber_tensorPower_line k S.complexDim, hdual,
      (mumford_hilbert_volume_proportionality C ν hν hBB k).1]
    simp only [proportionalityFactor, S, X, HermitianSymmetricPair.prod, unitaryBallPair,
      hirzebruchSign]
    norm_num; ring
  · have h1 := mumford_hilbert_volume_proportionality C ν hν hBB 1
    dsimp only at h1
    norm_num at h1
    have hvol : ((BailyBorelPullbackSheaf.purePullback C ν hν hBB 1).eulerVolume : ℝ) =
        4 * (ν : ℝ) := by linarith [h1.1, h1.2]
    rw [hvol]
    simp only [orbifoldEulerChar, proportionalityFactor, S, X, HermitianSymmetricPair.prod,
      unitaryBallPair, hirzebruchSign]
    push_cast; ring

/-! ### Section 5: Siegel Upper Half-Space $Sp_{2g}$ and $\mathrm{LG}(g, 2g)$ -/

/-- Complex dimension $d_g = g(g + 1) / 2$ of $\mathfrak{H}_g = Sp_{2g}(\mathbb{R}) / U(g)$. -/
@[expose] def siegelDim (g : ℕ) : ℕ := g * (g + 1) / 2
/-- Exact doubled dimension identity $2 d_g = g(g + 1)$. -/
theorem two_mul_siegelDim (g : ℕ) : 2 * siegelDim g = g * (g + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self g
  have hdiv : g * (g + 1) / 2 = k := by omega
  rw [siegelDim, hdiv, hk]; ring
/-- Double-factorial denominator $\prod_{a=0}^{g-1} (2a + 1)!!$ for $\mathrm{LG}(g, 2g)$. -/
@[expose] def lagrangianGrassmannianDenom (g : ℕ) : ℕ :=
  ∏ a ∈ Finset.range g, (2 * a + 1)‼
/-- Strict positivity of `lagrangianGrassmannianDenom g`. -/
theorem lagrangianGrassmannianDenom_pos (g : ℕ) : 0 < lagrangianGrassmannianDenom g :=
  Finset.prod_pos fun a _ ↦ Nat.doubleFactorial_pos (2 * a + 1)
/-- Plücker degree $\deg_{\mathrm{LG}(g, 2g)}(h^{d_g}) =
d_g! / \prod_{a=0}^{g-1} (2a + 1)!!$ of $\mathrm{LG}(g, 2g)$. -/
@[expose] noncomputable def lagrangianGrassmannianDegree (g : ℕ) : ℝ :=
  ((siegelDim g).factorial : ℝ) / (lagrangianGrassmannianDenom g : ℝ)
/-- Strict positivity of $\deg_{\mathrm{LG}(g, 2g)}(h^{d_g})$. -/
theorem lagrangianGrassmannianDegree_pos (g : ℕ) : 0 < lagrangianGrassmannianDegree g :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (lagrangianGrassmannianDenom_pos g))
/-- **Weyl-Dimension Factorial Equivalence for $\mathrm{LG}(g, 2g)$**. -/
theorem lagrangianGrassmannianDegree_eq_weyl_formula (g : ℕ) :
    lagrangianGrassmannianDegree g =
      ((siegelDim g).factorial : ℝ) * (∏ a ∈ Finset.range g, ((2 ^ a * a ! : ℕ) : ℝ)) /
        (∏ a ∈ Finset.range g, (((2 * a + 1)! : ℕ) : ℝ)) := by
  have hprod : (∏ a ∈ Finset.range g, (2 ^ a * a !)) * lagrangianGrassmannianDenom g =
      ∏ a ∈ Finset.range g, (2 * a + 1)! := by
    rw [lagrangianGrassmannianDenom, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [← Nat.doubleFactorial_two_mul a, mul_comm, ← Nat.factorial_eq_mul_doubleFactorial (2 * a)]
  have hden1 : (lagrangianGrassmannianDenom g : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lagrangianGrassmannianDenom_pos g))
  have hden2 : (∏ a ∈ Finset.range g, (((2 * a + 1)! : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprodR : (∏ a ∈ Finset.range g, ((2 ^ a * a ! : ℕ) : ℝ)) *
      (lagrangianGrassmannianDenom g : ℝ) =
      ∏ a ∈ Finset.range g, (((2 * a + 1)! : ℕ) : ℝ) := by exact_mod_cast hprod
  rw [lagrangianGrassmannianDegree, div_eq_div_iff hden1 hden2, ← hprodR]; ring
/-- Exact Plücker degrees of $\mathrm{LG}(g, 2g)$ for $g = 1, 2, 3, 4$: $1, 2, 16, 768$. -/
theorem lagrangianGrassmannianDegree_low_genera :
    lagrangianGrassmannianDegree 1 = 1 ∧ lagrangianGrassmannianDegree 2 = 2 ∧
      lagrangianGrassmannianDegree 3 = 16 ∧ lagrangianGrassmannianDegree 4 = 768 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [lagrangianGrassmannianDegree, lagrangianGrassmannianDenom, siegelDim,
      Finset.prod_range_succ, Nat.factorial, Nat.doubleFactorial]
/-- Hermitian symmetric pair $(\mathfrak{H}_g, \mathrm{LG}(g, 2g))$ for $Sp_{2g}$. -/
@[expose] def siegelPair (g : ℕ) (volLG : ℝ) : HermitianSymmetricPair where
  complexDim := siegelDim g
  compactDualVol := volLG
  compactDualEuler := (2 ^ g : ℤ)
/-- Hodge determinant bundle $\omega = \det(\mathcal{H})$ on $\mathfrak{H}_g$, dual to
$\det(S)$ ($c_1 = -h$) on $\mathrm{LG}(g, 2g)$. -/
@[expose] noncomputable def siegelHodgeDetBundle (g : ℕ) (volLG : ℝ) :
    HomogeneousBundle (siegelPair g volLG) 1 (Polynomial ℝ) where
  domainChern := ![Polynomial.X]
  dualChern := ![-Polynomial.X]
  topDensity := (lagrangianGrassmannianDegree g / volLG) • Polynomial.lcoeff ℝ (siegelDim g)
/-- The Siegel Hodge determinant line bundle satisfies Cartan duality unconditionally. -/
theorem isCartanDualBundle_siegelHodgeDetBundle (g : ℕ) (volLG : ℝ) :
    IsCartanDualBundle (siegelHodgeDetBundle g volLG) := fun j ↦ by
  obtain rfl : j = 0 := Subsingleton.elim j 0; simp [siegelHodgeDetBundle]
/-- Compact-dual top Chern number $\int_{\mathrm{LG}(g, 2g)} c_1(\det S)^{d_g}$. -/
theorem siegelHodgeDetBundle_dualChernNumber {g : ℕ} {volLG : ℝ} (hvol : 0 < volLG) :
    (siegelHodgeDetBundle g volLG).dualChernNumber
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ siegelDim g) =
      hirzebruchSign (siegelDim g) * lagrangianGrassmannianDegree g := by
  have hne : volLG ≠ 0 := ne_of_gt hvol
  simp only [HomogeneousBundle.dualChernNumber, HomogeneousBundle.dualChernForm,
    siegelHodgeDetBundle, siegelPair, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    LinearMap.smul_apply, Polynomial.lcoeff_apply, smul_eq_mul, coeff_neg_X_pow, hirzebruchSign]
  field_simp [hne]
/-- **Siegel $Sp_{2g}$ Hodge Determinant Degree Formula**. -/
theorem siegel_hodge_det_degree_formula {g : ℕ} {volLG : ℝ} (hvol : 0 < volLG)
    (X : ArithmeticQuotient (siegelPair g volLG)) (k : ℤ) :
    chernWeilIntegral X ((siegelHodgeDetBundle g volLG).tensorPower k)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ siegelDim g) =
      (k : ℝ) ^ siegelDim g * (X.quotientVol / volLG) * lagrangianGrassmannianDegree g := by
  refine (chernWeilIntegral_tensorPower_line hvol X
    (isCartanDualBundle_siegelHodgeDetBundle g volLG) k).trans ?_
  change (k : ℝ) ^ siegelDim g * (proportionalityFactor X *
    (siegelHodgeDetBundle g volLG).dualChernNumber
      ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ siegelDim g)) = _
  rw [siegelHodgeDetBundle_dualChernNumber hvol, proportionalityFactor]
  change (k : ℝ) ^ siegelDim g * (hirzebruchSign (siegelDim g) * (X.quotientVol / volLG) *
    (hirzebruchSign (siegelDim g) * lagrangianGrassmannianDegree g)) = _
  rw [hirzebruchSign_cancel, mul_assoc]
/-- **Siegel Log-Canonical Top Degree Formula** for $K_{\overline{\mathcal{A}}_g}(D) =
\omega^{\otimes (g + 1)}$. -/
theorem siegel_logCanonical_degree_formula {g : ℕ} {volLG : ℝ} (hvol : 0 < volLG)
    (X : ArithmeticQuotient (siegelPair g volLG)) :
    chernWeilIntegral X ((siegelHodgeDetBundle g volLG).tensorPower (g + 1 : ℤ))
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ siegelDim g) =
      ((g : ℝ) + 1) ^ siegelDim g * (X.quotientVol / volLG) *
        lagrangianGrassmannianDegree g := by
  simpa using siegel_hodge_det_degree_formula hvol X (g + 1 : ℤ)

/-- **Siegel Hodge-to-Euler Proportionality Ratio**:
$\deg(\omega^{d_g}) = (-1)^{d_g} \frac{\mathrm{degLG}(g)}{2^g}
\chi_{\mathrm{orb}}(\Gamma \backslash \mathfrak{H}_g)$. -/
theorem siegel_hodge_det_eq_euler_ratio {g : ℕ} {volLG : ℝ} (hvol : 0 < volLG)
    (X : ArithmeticQuotient (siegelPair g volLG)) :
    chernWeilIntegral X (siegelHodgeDetBundle g volLG)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ siegelDim g) =
      hirzebruchSign (siegelDim g) * (lagrangianGrassmannianDegree g / (2 : ℝ) ^ g) *
        orbifoldEulerChar X := by
  have h1 := siegel_hodge_det_degree_formula hvol X 1
  simp only [HomogeneousBundle.tensorPower, Int.cast_one, one_mul, one_pow] at h1
  rw [h1, orbifoldEulerChar, proportionalityFactor]
  change (X.quotientVol / volLG) * lagrangianGrassmannianDegree g =
    hirzebruchSign (siegelDim g) * (lagrangianGrassmannianDegree g / (2 : ℝ) ^ g) *
      (hirzebruchSign (siegelDim g) * (X.quotientVol / volLG) * ((2 ^ g : ℤ) : ℝ))
  have h2g : (2 : ℝ) ^ g ≠ 0 := by positivity
  push_cast
  rw [show hirzebruchSign (siegelDim g) * (lagrangianGrassmannianDegree g / (2 : ℝ) ^ g) *
        (hirzebruchSign (siegelDim g) * (X.quotientVol / volLG) * (2 : ℝ) ^ g) =
      hirzebruchSign (siegelDim g) * (lagrangianGrassmannianDegree g / (2 : ℝ) ^ g) *
        (hirzebruchSign (siegelDim g) * ((X.quotientVol / volLG) * (2 : ℝ) ^ g)) by ring,
    hirzebruchSign_cancel]
  field_simp [h2g]

/-! ### Section 6: Concrete Zero-Binder Evaluations and Sharpness Checks -/

/-- **Modular Curve Evaluation ($\mathrm{PSL}_2(\mathbb{Z}) \backslash \mathbb{H}$ /
$\mathbb{P}^1$)**: verifies $\lambda = -1/12$, $\chi_{\mathrm{orb}} = -1/6$, $\deg(\omega) =
1/12$, $\deg(\omega^{\otimes 2}) = 1/6$, Ramanujan $\deg(\omega^{\otimes 12}) = 1$, and
$U(1, 1) = Sp_2$ agreement. -/
theorem modularCurveSL2Z_proportionality :
    let S := unitaryBallPair 1 (4 * Real.pi)
    let X : ArithmeticQuotient S := ⟨Real.pi / 3⟩
    let ω := unitaryBallHodgeBundle 1 (4 * Real.pi)
    let Xsp : ArithmeticQuotient (siegelPair 1 (4 * Real.pi)) := ⟨Real.pi / 3⟩
    0 < S.compactDualVol ∧ IsFinitePositiveVolume X ∧
      proportionalityFactor X = -(1 / 12 : ℝ) ∧ orbifoldEulerChar X = -(1 / 6 : ℝ) ∧
      chernWeilIntegral X (ω.tensorPower 1) ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 1) =
        1 / 12 ∧
      chernWeilIntegral X (ω.tensorPower 2) ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 1) =
        1 / 6 ∧
      chernWeilIntegral X (ω.tensorPower 12) ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 1) =
        1 ∧
      chernWeilIntegral Xsp ((siegelHodgeDetBundle 1 (4 * Real.pi)).tensorPower 1)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 1) = 1 / 12 := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hX : IsFinitePositiveVolume (⟨Real.pi / 3⟩ :
      ArithmeticQuotient (unitaryBallPair 1 (4 * Real.pi))) := by change 0 < Real.pi / 3; positivity
  refine ⟨h4pi, hX, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [proportionalityFactor, unitaryBallPair, hirzebruchSign]; field_simp [hne]; norm_num
  · simp only [orbifoldEulerChar, proportionalityFactor, unitaryBallPair, hirzebruchSign]
    push_cast; field_simp [hne]; norm_num
  · rw [unitaryBall_hodge_degree_formula h4pi _ 1]; field_simp [hne]; norm_num
  · rw [unitaryBall_hodge_degree_formula h4pi _ 2]; field_simp [hne]; norm_num
  · rw [unitaryBall_hodge_degree_formula h4pi _ 12]; field_simp [hne]; norm_num
  · have h := siegel_hodge_det_degree_formula h4pi
      (⟨Real.pi / 3⟩ : ArithmeticQuotient (siegelPair 1 (4 * Real.pi))) 1
    rw [show siegelDim 1 = 1 from rfl, lagrangianGrassmannianDegree_low_genera.1] at h
    rw [h]; field_simp [hne]; norm_num

/-- **Complex Ball Surface Evaluation ($B^2$ / $\mathbb{P}^2$)**: verifies
$\chi_{\mathrm{orb}} = 3$, $c_2 = 3$, $c_1^2 = 9 = 3 c_2$ (Miyaoka--Yau), $\deg(\omega^2) = 1$,
and $\deg(K^2) = 9$. -/
theorem ballSurfaceB2_proportionality :
    let S := unitaryBallPair 2 1
    let X : ArithmeticQuotient S := ⟨1⟩
    let T := unitaryBallTangentBundle 2 1
    let ω := unitaryBallHodgeBundle 2 1
    let c1sq := chernWeilIntegral X T ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2)
    let c2 := chernWeilIntegral X T (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ)
    0 < S.compactDualVol ∧ IsFinitePositiveVolume X ∧
      orbifoldEulerChar X = 3 ∧ c2 = 3 ∧ c1sq = 9 ∧ c1sq = 3 * c2 ∧
      chernWeilIntegral X (ω.tensorPower 1) ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 2) =
        1 ∧
      chernWeilIntegral X (ω.tensorPower 3) ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 2) =
        9 := by
  dsimp only
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hmy := unitaryBall_miyaokaYau_chern_ratio (n := 2) h1
    (⟨1⟩ : ArithmeticQuotient (unitaryBallPair 2 1))
  have hχ : orbifoldEulerChar (⟨1⟩ : ArithmeticQuotient (unitaryBallPair 2 1)) = 3 := by
    simp [orbifoldEulerChar, proportionalityFactor, unitaryBallPair, hirzebruchSign]
  refine ⟨h1, h1, hχ, hmy.1.trans hχ, ?_, ?_, ?_, ?_⟩
  · rw [hmy.2, hmy.1, hχ]; norm_num
  · rw [hmy.2]; norm_num
  · rw [unitaryBall_hodge_degree_formula h1 _ 1]; norm_num
  · rw [unitaryBall_hodge_degree_formula h1 _ 3]; norm_num

/-- **Siegel Threefold Evaluation ($Sp_4(\mathbb{Z}) \backslash \mathfrak{H}_2$ /
$\mathrm{LG}(2, 4)$)**: verifies $\chi_{\mathrm{orb}} = -1/1440$, $\deg(\omega^3) = 1/2880$, and
$\deg(K_{\overline{\mathcal{A}}_2}(D)^3) = 3/320$. -/
theorem siegelThreefoldSp4_proportionality :
    let S := siegelPair 2 1
    let X : ArithmeticQuotient S := ⟨1 / 5760⟩
    0 < S.compactDualVol ∧ IsFinitePositiveVolume X ∧
      orbifoldEulerChar X = -(1 / 1440 : ℝ) ∧
      chernWeilIntegral X (siegelHodgeDetBundle 2 1)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 3) = 1 / 2880 ∧
      chernWeilIntegral X ((siegelHodgeDetBundle 2 1).tensorPower 3)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 3) = 3 / 320 := by
  dsimp only
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hX : IsFinitePositiveVolume (⟨1 / 5760⟩ : ArithmeticQuotient (siegelPair 2 1)) := by
    change (0 : ℝ) < 1 / 5760; norm_num
  have hχ : orbifoldEulerChar (⟨1 / 5760⟩ : ArithmeticQuotient (siegelPair 2 1)) =
      -(1 / 1440 : ℝ) := by
    simp only [orbifoldEulerChar, proportionalityFactor, siegelPair, siegelDim, hirzebruchSign]
    norm_num
  refine ⟨h1, hX, hχ, ?_, ?_⟩
  · have h := siegel_hodge_det_eq_euler_ratio h1
      (⟨1 / 5760⟩ : ArithmeticQuotient (siegelPair 2 1))
    rw [show siegelDim 2 = 3 from rfl, lagrangianGrassmannianDegree_low_genera.2.1, hχ] at h
    rw [h]; norm_num [hirzebruchSign]
  · have h := siegel_logCanonical_degree_formula h1
      (⟨1 / 5760⟩ : ArithmeticQuotient (siegelPair 2 1))
    rw [show siegelDim 2 = 3 from rfl, lagrangianGrassmannianDegree_low_genera.2.1] at h
    norm_num at h; exact h

/-- **Sharpness Check 1 (Cartan Sign Reversal Necessity)**: omitting Cartan duality in $d = 1$
gives $-1/12 \neq 1/12$. -/
theorem proportionality_fails_without_cartanDualSign :
    let S := unitaryBallPair 1 (4 * Real.pi)
    let X : ArithmeticQuotient S := ⟨Real.pi / 3⟩
    let Ebad : HomogeneousBundle S 1 (Polynomial ℝ) :=
      { domainChern := ![-Polynomial.X], dualChern := ![-Polynomial.X]
        topDensity := (1 / (4 * Real.pi)) • Polynomial.lcoeff ℝ 1 }
    let P : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
    ¬ IsCartanDualBundle Ebad ∧ chernWeilIntegral X Ebad P = -(1 / 12 : ℝ) ∧
      proportionalityFactor X * Ebad.dualChernNumber P = 1 / 12 ∧
      chernWeilIntegral X Ebad P ≠ proportionalityFactor X * Ebad.dualChernNumber P := by
  dsimp only
  have hne : Real.pi ≠ 0 := Real.pi_ne_zero
  set Ebad : HomogeneousBundle (unitaryBallPair 1 (4 * Real.pi)) 1 (Polynomial ℝ) :=
    { domainChern := ![-Polynomial.X], dualChern := ![-Polynomial.X]
      topDensity := (1 / (4 * Real.pi)) • Polynomial.lcoeff ℝ 1 }
  have hnot : ¬ IsCartanDualBundle Ebad := fun h ↦ by
    have h0 := h 0
    simp only [Ebad, Matrix.cons_val_zero, Fin.val_zero, zero_add, pow_one, neg_one_mul,
      neg_neg] at h0
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0; norm_num at hc
  have hlhs : chernWeilIntegral (⟨Real.pi / 3⟩ : ArithmeticQuotient _) Ebad
      (MvPolynomial.X 0) = -(1 / 12 : ℝ) := by
    simp only [Ebad, chernWeilIntegral, HomogeneousBundle.domainChernForm, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, LinearMap.smul_apply, Polynomial.lcoeff_apply, smul_eq_mul,
      Polynomial.coeff_neg, Polynomial.coeff_X_one]
    field_simp [hne]; ring
  have hrhs : proportionalityFactor (⟨Real.pi / 3⟩ : ArithmeticQuotient
      (unitaryBallPair 1 (4 * Real.pi))) * Ebad.dualChernNumber (MvPolynomial.X 0) = 1 / 12 := by
    simp only [Ebad, proportionalityFactor, HomogeneousBundle.dualChernNumber,
      HomogeneousBundle.dualChernForm, unitaryBallPair, hirzebruchSign, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, LinearMap.smul_apply, Polynomial.lcoeff_apply, smul_eq_mul,
      Polynomial.coeff_neg, Polynomial.coeff_X_one]
    field_simp [hne]; ring
  refine ⟨hnot, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- **Sharpness Check 2 (Top-Weight Homogeneity Necessity)**: the mixed-weight polynomial
$C_1 + C_1^2$ violates both `IsWeightedHomogeneous` of weight $2$ and Cartan sign scaling on
$B^2 / \mathbb{P}^2$. -/
theorem proportionality_fails_for_mixed_weight_polynomial :
    let ω := unitaryBallHodgeBundle 2 1
    let Pmix : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 + (MvPolynomial.X 0) ^ 2
    ¬ Pmix.IsWeightedHomogeneous (chernWeight 1) 2 ∧
      ω.domainChernForm Pmix ≠ (-1 : Polynomial ℝ) ^ 2 * ω.dualChernForm Pmix := by
  dsimp only
  refine ⟨fun h ↦ ?_, fun heq ↦ ?_⟩
  · have hcoeff : (MvPolynomial.X 0 + (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 2).coeff
        (Finsupp.single (0 : Fin 1) 1) ≠ 0 := by
      have hne : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single (0 : Fin 1) 1 := fun heq ↦ by
        have h0 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq; simp at h0
      have hadd := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add
        (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)
        ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2)) (Finsupp.single 0 1)
      rw [Finsupp.add_apply] at hadd
      rw [hadd, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_X, MvPolynomial.coeff_monomial]
      simp [hne]
    have hw := h hcoeff; simp [Finsupp.weight_apply, chernWeight] at hw
  · simp only [HomogeneousBundle.domainChernForm, HomogeneousBundle.dualChernForm,
      unitaryBallHodgeBundle, map_add, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero] at heq
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) heq; norm_num at hc

/-- **Sharpness Check 3 (Mumford Good Metric & Boundary Orthogonality Necessity)**:
anomalous Lelong potentials fail `IsPreLogLogHermitianMetric` with zero interior curvature, and
nonzero boundary twists strictly drop the self-intersection below the Mumford-proportional
value. -/
theorem proportionality_broken_by_anomalous_lelong_or_boundary_twist :
    let L := BailyBorelPullbackSheaf.purePullback chainWitnessA1 (1 / 12) (by norm_num) 1 2
    (lelongSlopeVec 1 (logSingularPotential 1 0 1) 0 = 2 ∧
      ¬ IsPreLogLogHermitianMetric 1 (logSingularPotential 1 0 1) ∧
      ∀ t : Fin 1 → ℝ, IsPolydiskPoint 1 t →
        smoothCurvatureDensity (logSingularPotential 1 0 1) t = 0) ∧
      (L.twistByBoundary ![1]).geometricSelfIntersection < L.geometricSelfIntersection := by
  dsimp only
  have hgood := not_isPreLogLogHermitianMetric_logSingularPotential (r := 1) 0 (α₀ := 1) one_ne_zero
  have htw := boundaryTwist_selfIntersection_strict_lt chainWitnessA1 (1 / 12) (by norm_num) 1 2
    (c := ![1]) (fun h ↦ by have h0 := congrFun h 0; norm_num at h0)
  exact ⟨⟨by simpa using hgood.1, hgood.2.2.1, hgood.2.2.2⟩, htw.2⟩

/-- **Sharpness Check 4 (Positive Compact-Dual Volume Necessity)**: when $\mathrm{vol}(D^\vee) =
0$, all other hypotheses of `chernWeilIntegral_proportionality` hold yet the identity fails
($1 \neq 0$). -/
theorem proportionality_fails_when_dualVol_zero :
    let S : HermitianSymmetricPair := ⟨1, 0, 2⟩
    let X : ArithmeticQuotient S := ⟨1⟩
    let E : HomogeneousBundle S 1 (Polynomial ℝ) :=
      { domainChern := ![Polynomial.X], dualChern := ![-Polynomial.X]
        topDensity := Polynomial.lcoeff ℝ 1 }
    let P : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
    ¬ (0 < S.compactDualVol) ∧ IsFinitePositiveVolume X ∧ IsCartanDualBundle E ∧
      P.IsWeightedHomogeneous (chernWeight 1) S.complexDim ∧
      chernWeilIntegral X E P = 1 ∧ proportionalityFactor X * E.dualChernNumber P = 0 ∧
      chernWeilIntegral X E P ≠ proportionalityFactor X * E.dualChernNumber P := by
  dsimp only
  refine ⟨lt_irrefl 0, zero_lt_one,
    fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp,
    by simpa using HomogeneousBundle.isWeightedHomogeneous_firstChern_pow 1 1, ?_, ?_, ?_⟩
  · simp [chernWeilIntegral, HomogeneousBundle.domainChernForm]
  · simp [proportionalityFactor, HomogeneousBundle.dualChernNumber]
  · simp [chernWeilIntegral, HomogeneousBundle.domainChernForm, proportionalityFactor,
      HomogeneousBundle.dualChernNumber]

/-- **Sharpness Check 5 (Nonzero Dual Euler Characteristic Necessity)**: when $\chi(D^\vee) = 0$,
all other hypotheses of `chernWeilIntegral_eq_orbifoldEulerChar_ratio` hold yet the Euler-ratio
formula fails ($1 \neq 0$). -/
theorem euler_ratio_fails_when_dualEuler_zero :
    let S : HermitianSymmetricPair := ⟨1, 1, 0⟩
    let X : ArithmeticQuotient S := ⟨1⟩
    let E : HomogeneousBundle S 1 (Polynomial ℝ) :=
      { domainChern := ![Polynomial.X], dualChern := ![-Polynomial.X]
        topDensity := Polynomial.lcoeff ℝ 1 }
    let P : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
    0 < S.compactDualVol ∧ S.compactDualEuler = 0 ∧ IsFinitePositiveVolume X ∧
      IsCartanDualBundle E ∧ P.IsWeightedHomogeneous (chernWeight 1) S.complexDim ∧
      chernWeilIntegral X E P = 1 ∧
      (orbifoldEulerChar X / (S.compactDualEuler : ℝ)) * E.dualChernNumber P = 0 ∧
      chernWeilIntegral X E P ≠
        (orbifoldEulerChar X / (S.compactDualEuler : ℝ)) * E.dualChernNumber P := by
  dsimp only
  refine ⟨zero_lt_one, rfl, zero_lt_one,
    fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp,
    by simpa using HomogeneousBundle.isWeightedHomogeneous_firstChern_pow 1 1, ?_, ?_, ?_⟩
  · simp [chernWeilIntegral, HomogeneousBundle.domainChernForm]
  · simp [orbifoldEulerChar]
  · simp [chernWeilIntegral, HomogeneousBundle.domainChernForm, orbifoldEulerChar]

end PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight.MumfordProportionality
