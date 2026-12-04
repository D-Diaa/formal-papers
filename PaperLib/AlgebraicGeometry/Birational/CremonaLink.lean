/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Threefold.Basic
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Projective Effectivity Thresholds, Point Multiplicities, and Scroll Cremona Obstructions

Following Corti and Mella, we formalize projective adjoint thresholds, algebraic point
multiplicities on $\mathbb{P}^n_K$ via `TauCeti`'s multivariate Taylor shift `MvPolynomial.taylor`
and order of vanishing `MvPolynomial.orderAt`, projective hypersurface closed subschemes, threefold
Cremona groupoid operations on $\mathbb{P}^3_K$, and the Noether–Fano discrepancy identity proving
non-simplifiability of surfaces of degree $d > 5$ with ordinary scroll singularities. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Birational.projectiveAdjointDegree`,
  `PaperLib.AlgebraicGeometry.Birational.projectiveEffectivityThreshold`,
  `PaperLib.AlgebraicGeometry.Birational.pointBlowupDiscrepancy`,
  `PaperLib.AlgebraicGeometry.Birational.canonicalThresholdDiscrepancy`,
  `PaperLib.AlgebraicGeometry.Birational.IsPointBlowupCanonical`,
  `PaperLib.AlgebraicGeometry.Birational.HasOrdinaryScrollSingularities`: adjoint degrees,
  thresholds, point-blowup discrepancies, canonicality, and ordinary scroll singularities.
* `PaperLib.AlgebraicGeometry.Birational.vectorPointMultiplicity`,
  `PaperLib.AlgebraicGeometry.Birational.projectivePointMultiplicity`: algebraic point multiplicity
  on $K^{n+1}$ and $\mathbb{P}^n(K)$ via `MvPolynomial.taylor`.
* `PaperLib.AlgebraicGeometry.Birational.projectiveHypersurfaceIdeal`,
  `PaperLib.AlgebraicGeometry.Birational.projectiveHypersurface`,
  `PaperLib.AlgebraicGeometry.Birational.projectiveHypersurfaceι`: principal homogeneous ideal,
  projective hypersurface closed subscheme $V_+(F) \hookrightarrow \mathbb{P}^n_K$, and canonical
  closed immersion over $\mathrm{Spec}(K)$.
* `PaperLib.AlgebraicGeometry.Birational.IsThreefoldCremona`,
  `PaperLib.AlgebraicGeometry.Birational.projectiveThreeChartSwapCremona`,
  `PaperLib.AlgebraicGeometry.Birational.chartSemilinearPartialIso`: threefold Cremona
  transformations on $\mathbb{P}^3_K$ over $K$, affine chart swap, and semilinear non-example.
* `PaperLib.AlgebraicGeometry.Birational.projectiveQuadricConePoly`,
  `PaperLib.AlgebraicGeometry.Birational.sexticScrollPoly`,
  `PaperLib.AlgebraicGeometry.Birational.sexticNonCanonicalPoly`,
  `PaperLib.AlgebraicGeometry.Birational.projectiveThreeVertex`: quadric-cone and sextic
  scroll/non-canonical witnesses and coordinate vertices in $\mathbb{P}^3(K)$.

## Main results

* `PaperLib.AlgebraicGeometry.Birational.isLUB_projectiveAdjointDegree_nonneg`,
  `PaperLib.AlgebraicGeometry.Birational.HasOrdinaryScrollSingularities.isPointBlowupCanonical`:
  least upper bound characterization of the effectivity threshold and scroll canonicality for
  $d > 5$.
* `PaperLib.AlgebraicGeometry.Birational.homogeneousComponent_taylor_self`,
  `PaperLib.AlgebraicGeometry.Birational.homogeneousComponent_taylor_units_smul`,
  `PaperLib.AlgebraicGeometry.Birational.vectorPointMultiplicity_eq_orderAt_toNat`,
  `PaperLib.AlgebraicGeometry.Birational.projectivePointMultiplicity_mk_eq_iff`,
  `PaperLib.AlgebraicGeometry.Birational.projectivePointMultiplicity_le_degree`: Taylor-shift
  scaling laws, bridge to `MvPolynomial.orderAt`, representative invariance, and degree bound.
* `PaperLib.AlgebraicGeometry.Birational.isThreefoldCremona_refl`,
  `PaperLib.AlgebraicGeometry.Birational.IsThreefoldCremona.symm`,
  `PaperLib.AlgebraicGeometry.Birational.IsThreefoldCremona.trans`,
  `PaperLib.AlgebraicGeometry.Birational.exists_isThreefoldCremona_ne_refl`,
  `PaperLib.AlgebraicGeometry.Birational.exists_not_isThreefoldCremona_complex`: groupoid closure
  and positive/negative examples of threefold Cremona transformations.
* `PaperLib.AlgebraicGeometry.Birational.noether_fano_discrepancy_sum`,
  `PaperLib.AlgebraicGeometry.Birational.exists_gt_half_of_degree_lt`,
  `PaperLib.AlgebraicGeometry.Birational.not_degree_lt_of_hasOrdinaryScrollSingularities`,
  `PaperLib.AlgebraicGeometry.Birational.exists_quadricConePoly_degree_lowering_relation`,
  `PaperLib.AlgebraicGeometry.Birational.not_degree_lt_sexticScrollPoly`,
  `PaperLib.AlgebraicGeometry.Birational.not_isPointBlowupCanonical_sexticNonCanonicalPoly`:
  Noether–Fano discrepancy identity, Mella's scroll non-simplifiability for $d > 5$, and
  characteristic-free quadric-cone and sextic examples.

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York–Heidelberg, Ch. I, §§1–4 and Ch. II, §7, ISBN 0-387-90244-9, MR463157.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics,
  Springer, New York, ISBN 978-0-387-94268-1, doi:10.1007/978-1-4612-5350-1.
* A. Corti, *Singularities of linear systems and 3-fold birational geometry* (2000), in
  *Explicit Birational Geometry of 3-Folds*, London Math. Soc. Lecture Note Ser. 281, Cambridge
  University Press, Cambridge.
* A. Corti and M. Mella, *Birational geometry of terminal quartic 3-folds, I* (2004), Amer. J.
  Math.
* M. Mella, *Birational geometry of quartic 3-folds II: the importance of being
  $\mathbb{Q}$-factorial* (2004), Math. Ann.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

local notation3 "MvPoly" K:arg n:arg => MvPolynomial (Fin (n + 1)) K
local notation3 "HomPolyIdeal" K:arg n:arg =>
  HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
local notation3 "ProjPts" K:arg n:arg => Projectivization K (Fin (n + 1) → K)
local notation3 "ThreefoldPartialIso" K:arg =>
  (projectiveThreeSpace K).PartialIso (projectiveThreeSpace K)

namespace PaperLib.AlgebraicGeometry.Birational

section EffectivityAndDiscrepancy

/-- Projective adjoint hyperplane degree $\delta(n, d, m) := d - m(n + 1) \in \mathbb{Q}$. -/
def projectiveAdjointDegree (n : ℕ) (d m : ℚ) : ℚ := d - m * ((n : ℚ) + 1)

/-- Definitional unfolding of `projectiveAdjointDegree`. -/
theorem projectiveAdjointDegree_def (n : ℕ) (d m : ℚ) :
    projectiveAdjointDegree n d m = d - m * ((n : ℚ) + 1) := by rfl

/-- At multiplicity $0$, `projectiveAdjointDegree n d 0` equals $d$. -/
@[simp, grind =] theorem projectiveAdjointDegree_zero_right (n : ℕ) (d : ℚ) :
    projectiveAdjointDegree n d 0 = d := by
  rw [projectiveAdjointDegree_def, zero_mul, sub_zero]

/-- Projective effectivity threshold $\lambda(n, d) := \frac{d}{n + 1} \in \mathbb{Q}$. -/
def projectiveEffectivityThreshold (n : ℕ) (d : ℚ) : ℚ := d / ((n : ℚ) + 1)

/-- Definitional unfolding of `projectiveEffectivityThreshold`. -/
theorem projectiveEffectivityThreshold_def (n : ℕ) (d : ℚ) :
    projectiveEffectivityThreshold n d = d / ((n : ℚ) + 1) := by rfl

/-- The effectivity threshold vanishes at degree $0$. -/
@[simp, grind =] theorem projectiveEffectivityThreshold_zero (n : ℕ) :
    projectiveEffectivityThreshold n 0 = 0 := by
  rw [projectiveEffectivityThreshold_def, zero_div]

/-- Evaluating `projectiveAdjointDegree` at the effectivity threshold yields $0$. -/
@[simp, grind =] theorem projectiveAdjointDegree_effectivityThreshold (n : ℕ) (d : ℚ) :
    projectiveAdjointDegree n d (projectiveEffectivityThreshold n d) = 0 := by
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [projectiveAdjointDegree_def, projectiveEffectivityThreshold_def, div_mul_cancel₀ _ hn,
    sub_self]

/-- Nonnegativity $\delta(n, d, m) \ge 0$ holds if and only if $m \le \lambda(n, d)$. -/
@[simp, grind =] theorem projectiveAdjointDegree_nonneg_iff (n : ℕ) (d m : ℚ) :
    0 ≤ projectiveAdjointDegree n d m ↔ m ≤ projectiveEffectivityThreshold n d := by
  have hn : 0 < (n : ℚ) + 1 := by positivity
  rw [projectiveAdjointDegree_def, projectiveEffectivityThreshold_def, sub_nonneg, le_div_iff₀ hn]

/-- $\lambda(n, d)$ is the least upper bound of $\{m \mid \delta(n, d, m) \ge 0\}$. -/
theorem isLUB_projectiveAdjointDegree_nonneg (n : ℕ) (d : ℚ) :
    IsLUB {m : ℚ | 0 ≤ projectiveAdjointDegree n d m} (projectiveEffectivityThreshold n d) := by
  have h : {m : ℚ | 0 ≤ projectiveAdjointDegree n d m} =
      Set.Iic (projectiveEffectivityThreshold n d) := by
    ext m
    simp
  exact h ▸ isLUB_Iic

/-- Point-blowup discrepancy $a_p(c) := 2 - c m_p \in \mathbb{Q}$ on $\mathbb{P}^3_K$. -/
def pointBlowupDiscrepancy (c m_p : ℚ) : ℚ := 2 - c * m_p

/-- Definitional unfolding of `pointBlowupDiscrepancy`. -/
theorem pointBlowupDiscrepancy_def (c m_p : ℚ) :
    pointBlowupDiscrepancy c m_p = 2 - c * m_p := by rfl

/-- At coefficient $c = 0$, the point-blowup discrepancy on $\mathbb{P}^3_K$ equals $2$. -/
@[simp, grind =] theorem pointBlowupDiscrepancy_zero_left (m_p : ℚ) :
    pointBlowupDiscrepancy 0 m_p = 2 := by
  rw [pointBlowupDiscrepancy_def, zero_mul, sub_zero]

/-- At multiplicity $m_p = 0$, the point-blowup discrepancy on $\mathbb{P}^3_K$ equals $2$. -/
@[simp, grind =] theorem pointBlowupDiscrepancy_zero_right (c : ℚ) :
    pointBlowupDiscrepancy c 0 = 2 := by
  rw [pointBlowupDiscrepancy_def, mul_zero, sub_zero]

/-- Canonical-threshold discrepancy $a_p(4 / d) := 2 - \frac{4}{d} m_p \in \mathbb{Q}$
($d > 0$). -/
def canonicalThresholdDiscrepancy (d m_p : ℚ) : ℚ := 2 - (4 / d) * m_p

/-- Definitional unfolding of `canonicalThresholdDiscrepancy`. -/
theorem canonicalThresholdDiscrepancy_def (d m_p : ℚ) :
    canonicalThresholdDiscrepancy d m_p = 2 - (4 / d) * m_p := by rfl

/-- Identification of `canonicalThresholdDiscrepancy` with `pointBlowupDiscrepancy (4 / d)`. -/
theorem canonicalThresholdDiscrepancy_eq_pointBlowupDiscrepancy (d m_p : ℚ) :
    canonicalThresholdDiscrepancy d m_p = pointBlowupDiscrepancy (4 / d) m_p := by rfl

/-- At multiplicity $m_p = 0$, `canonicalThresholdDiscrepancy d 0` equals $2$. -/
@[simp, grind =] theorem canonicalThresholdDiscrepancy_zero_right (d : ℚ) :
    canonicalThresholdDiscrepancy d 0 = 2 := by
  rw [canonicalThresholdDiscrepancy_def, mul_zero, sub_zero]

/-- For $d > 0$, the inverse $\mathbb{P}^3_K$ threshold $\lambda(3, d)^{-1}$ is $\frac{4}{d}$. -/
theorem inv_projectiveEffectivityThreshold_three {d : ℚ} (hd : 0 < d) :
    (projectiveEffectivityThreshold 3 d)⁻¹ = 4 / d := by
  have hd0 : d ≠ 0 := hd.ne'
  rw [projectiveEffectivityThreshold_def]
  field_simp [hd0]
  ring

/-- For $d > 0$, $a_p(4 / d) = 2 - \frac{4}{d} m_p < 0$ holds iff $\frac{d}{2} < m_p$. -/
theorem pointBlowupDiscrepancy_four_div_neg_iff {d m_p : ℚ} (hd : 0 < d) :
    pointBlowupDiscrepancy (4 / d) m_p < 0 ↔ d / 2 < m_p := by
  rw [pointBlowupDiscrepancy_def, sub_neg, div_mul_eq_mul_div, lt_div_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- For $d > 0$, `canonicalThresholdDiscrepancy d m_p < 0` holds iff $\frac{d}{2} < m_p$. -/
theorem canonicalThresholdDiscrepancy_neg_iff {d m_p : ℚ} (hd : 0 < d) :
    canonicalThresholdDiscrepancy d m_p < 0 ↔ d / 2 < m_p :=
  pointBlowupDiscrepancy_four_div_neg_iff hd

/-- For $d > 0$, $0 \le a_p(4 / d)$ holds if and only if $m_p \le \frac{d}{2}$. -/
theorem canonicalThresholdDiscrepancy_nonneg_iff {d m_p : ℚ} (hd : 0 < d) :
    0 ≤ canonicalThresholdDiscrepancy d m_p ↔ m_p ≤ d / 2 := by
  rw [← not_lt, canonicalThresholdDiscrepancy_neg_iff hd, not_lt]

/-- Point-blowup canonicality along $P$: $d > 0$ and $2 - \frac{4}{d} m_p \ge 0$ for $p \in P$. -/
def IsPointBlowupCanonical {P : Type*} (d : ℚ) (m : P → ℚ) : Prop :=
  0 < d ∧ ∀ p : P, 0 ≤ 2 - (4 / d) * m p

/-- Definitional characterization of `IsPointBlowupCanonical`. -/
@[grind =] theorem isPointBlowupCanonical_iff {P : Type*} (d : ℚ) (m : P → ℚ) :
    IsPointBlowupCanonical d m ↔ 0 < d ∧ ∀ p : P, 0 ≤ 2 - (4 / d) * m p := Iff.rfl

/-- Characterization of `IsPointBlowupCanonical d m` via $m_p \le \frac{d}{2}$. -/
theorem isPointBlowupCanonical_iff_le_half {P : Type*} (d : ℚ) (m : P → ℚ) :
    IsPointBlowupCanonical d m ↔ 0 < d ∧ ∀ p : P, m p ≤ d / 2 := by
  rw [isPointBlowupCanonical_iff]
  exact ⟨fun ⟨hd, hm⟩ ↦ ⟨hd, fun p ↦ (canonicalThresholdDiscrepancy_nonneg_iff hd).mp (hm p)⟩,
    fun ⟨hd, hm⟩ ↦ ⟨hd, fun p ↦ (canonicalThresholdDiscrepancy_nonneg_iff hd).mpr (hm p)⟩⟩

/-- Ordinary scroll singularities along $P$: $m_p \le 3$ for every $p \in P$. -/
def HasOrdinaryScrollSingularities {P : Type*} (m : P → ℕ) : Prop := ∀ p : P, m p ≤ 3

/-- Definitional characterization of `HasOrdinaryScrollSingularities`. -/
@[grind =] theorem hasOrdinaryScrollSingularities_iff {P : Type*} (m : P → ℕ) :
    HasOrdinaryScrollSingularities m ↔ ∀ p : P, m p ≤ 3 := Iff.rfl

/-- Every integer degree $d > 5$ with ordinary scroll singularities ($m_p \le 3$) is canonical. -/
theorem HasOrdinaryScrollSingularities.isPointBlowupCanonical {P : Type*} {d : ℕ} {m : P → ℕ}
    (hd : 5 < d) (hm : HasOrdinaryScrollSingularities m) :
    IsPointBlowupCanonical (d : ℚ) (fun p ↦ (m p : ℚ)) := by
  have hd6 : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hd
  rw [isPointBlowupCanonical_iff_le_half]
  exact ⟨by linarith, fun p ↦ by have hmp : (m p : ℚ) ≤ 3 := (by exact_mod_cast hm p); linarith⟩

/-- Positive separation witness on `ℤ` for scroll singularities and canonicality at degree $6$. -/
theorem exists_hasOrdinaryScrollSingularities_and_canonical :
    ∃ m : ℤ → ℕ, HasOrdinaryScrollSingularities m ∧
      IsPointBlowupCanonical (6 : ℚ) (fun p ↦ (m p : ℚ)) :=
  ⟨fun _ ↦ 3, fun _ ↦ le_rfl,
    HasOrdinaryScrollSingularities.isPointBlowupCanonical (d := 6) (by decide) fun _ ↦ le_rfl⟩

/-- Negative separation witness on `ℤ` refuting scroll singularities and canonicality at $6$. -/
theorem exists_not_hasOrdinaryScrollSingularities_and_not_canonical :
    ∃ m : ℤ → ℕ, ¬ HasOrdinaryScrollSingularities m ∧
      ¬ IsPointBlowupCanonical (6 : ℚ) (fun p ↦ (m p : ℚ)) := by
  refine ⟨fun _ ↦ 4, fun h ↦ absurd (h 0) (by decide), fun h ↦ ?_⟩
  have h0 := ((isPointBlowupCanonical_iff_le_half (6 : ℚ) _).mp h).2 0
  norm_num at h0

end EffectivityAndDiscrepancy

section TaylorMultiplicityRing

variable {K : Type*} [CommRing K] {n : ℕ}

private lemma homogeneousComponent_add_mul_of_totalDegree_le {m k : ℕ}
    {P Q : MvPoly K n} (hP : P.totalDegree ≤ m) (hQ : Q.totalDegree ≤ k) :
    homogeneousComponent (m + k) (P * Q) = homogeneousComponent m P * homogeneousComponent k Q := by
  ext e
  rw [coeff_homogeneousComponent]
  by_cases he : e.degree = m + k
  · simp only [he, ↓reduceIte, coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : x.1.degree + x.2.degree = m + k := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, he]
    by_cases h1 : P.coeff x.1 = 0 <;> [simp [coeff_homogeneousComponent, h1]; skip]
    by_cases h2 : Q.coeff x.2 = 0 <;> [simp [coeff_homogeneousComponent, h2]; skip]
    have hle1 : x.1.degree ≤ m := (Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ ↦
        s.sum fun _ c ↦ c) (mem_support_iff.mpr h1)).trans hP
    have hle2 : x.2.degree ≤ k := (Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ ↦
        s.sum fun _ c ↦ c) (mem_support_iff.mpr h2)).trans hQ
    simp [coeff_homogeneousComponent, show x.1.degree = m by omega, show x.2.degree = k by omega]
  · simp only [he, ↓reduceIte]
    exact (((homogeneousComponent_isHomogeneous m P).mul
      (homogeneousComponent_isHomogeneous k Q)).coeff_eq_zero he).symm

private lemma topComponent_taylor_monomial (v : Fin (n + 1) → K)
    (s : Fin (n + 1) →₀ ℕ) (a : K) :
    homogeneousComponent s.degree (MvPolynomial.taylor v (monomial s a)) = monomial s a := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add i b f hif hb ih =>
    have h1_deg : (MvPolynomial.taylor v (MvPolynomial.X i)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_taylor_le v _).trans (isHomogeneous_X K i).totalDegree_le
    have hX_deg (m : ℕ) : (MvPolynomial.taylor v (MvPolynomial.X i ^ m)).totalDegree ≤ m :=
      (MvPolynomial.totalDegree_taylor_le v _).trans (isHomogeneous_X_pow i m).totalDegree_le
    have hf_deg : (MvPolynomial.taylor v (monomial f a)).totalDegree ≤ f.degree :=
      (MvPolynomial.totalDegree_taylor_le v _).trans (totalDegree_monomial_le f a)
    have hX_top : homogeneousComponent b (MvPolynomial.taylor v (MvPolynomial.X i ^ b)) =
        MvPolynomial.X i ^ b := by
      clear hf_deg hb hif ih f a
      induction b with
      | zero => simp
      | succ b ihb =>
        have h1_top : homogeneousComponent 1 (MvPolynomial.taylor v (MvPolynomial.X i)) =
            MvPolynomial.X i := by
          rw [MvPolynomial.taylor_X, map_add, homogeneousComponent_of_mem (isHomogeneous_X K i),
            homogeneousComponent_of_mem (isHomogeneous_C _ (v i))]
          simp
        rw [pow_succ, map_mul, homogeneousComponent_add_mul_of_totalDegree_le (hX_deg b) h1_deg,
          ihb, h1_top]
    rw [monomial_single_add, map_add, Finsupp.degree_single, map_mul,
      homogeneousComponent_add_mul_of_totalDegree_le (hX_deg b) hf_deg, hX_top, ih]

section ImplicitPolyRing

variable {d : ℕ} {F : MvPoly K n}

/-- For homogeneous $F$ of degree $d$, `MvPolynomial.taylor v F` has total degree at most $d$. -/
theorem totalDegree_taylor_le_of_isHomogeneous (hF : F.IsHomogeneous d)
    (v : Fin (n + 1) → K) : (MvPolynomial.taylor v F).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_taylor_le v F).trans hF.totalDegree_le

/-- For homogeneous $F$ of degree $d$, the degree-$d$ Taylor component $(F(v + W))_d$ equals $F$. -/
@[scoped simp, scoped grind =] theorem homogeneousComponent_taylor_self (hF : F.IsHomogeneous d)
    (v : Fin (n + 1) → K) : homogeneousComponent d (MvPolynomial.taylor v F) = F := by
  classical
  conv_lhs => rw [← F.support_sum_monomial_coeff]
  rw [map_sum, map_sum]
  refine (Finset.sum_congr rfl fun s hs ↦ ?_).trans F.support_sum_monomial_coeff
  rw [← (hF.degree_eq_sum_deg_support hs).symm]
  exact topComponent_taylor_monomial v s (F.coeff s)

/-- For homogeneous $F$ of degree $d$ and $r > d$, $(F(v + W))_r = 0$. -/
theorem homogeneousComponent_taylor_eq_zero_of_gt {r : ℕ} (hF : F.IsHomogeneous d)
    (hr : d < r) (v : Fin (n + 1) → K) : homogeneousComponent r (MvPolynomial.taylor v F) = 0 :=
  homogeneousComponent_eq_zero _ _ ((totalDegree_taylor_le_of_isHomogeneous hF v).trans_lt hr)

end ImplicitPolyRing

private lemma homogeneousComponent_aeval_C_mul_X (c : K) (r : ℕ) (P : MvPoly K n) :
    homogeneousComponent r (aeval (fun i ↦ MvPolynomial.C c * MvPolynomial.X i) P) =
      c ^ r • homogeneousComponent r P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum, map_sum]
  have hterm (m : ℕ) : homogeneousComponent r
      (aeval (fun i ↦ MvPolynomial.C c * MvPolynomial.X i) (homogeneousComponent m P)) =
      if r = m then c ^ r • homogeneousComponent r P else 0 := by
    have hsmul : (fun i ↦ MvPolynomial.C c * MvPolynomial.X i : Fin (n + 1) → MvPoly K n) =
        c • MvPolynomial.X := by
      ext i
      simp [smul_eq_C_mul]
    rw [hsmul, (homogeneousComponent_isHomogeneous m P).aeval_smul_of_algebra MvPolynomial.X c,
      aeval_X_left, AlgHom.id_apply, LinearMap.map_smul,
      homogeneousComponent_of_mem (homogeneousComponent_mem m P)]
    split_ifs with hrm <;> [subst hrm; simp]
    rfl
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hlt
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), smul_zero]

/-- Polynomial scaling identity $c^r (F(c v + W))_r = c^d (F(v + W))_r$ for homogeneous $F$. -/
theorem smul_homogeneousComponent_taylor_smul {d : ℕ} {F : MvPoly K n}
    (hF : F.IsHomogeneous d) (c : K) (v : Fin (n + 1) → K) (r : ℕ) :
    c ^ r • homogeneousComponent r (MvPolynomial.taylor (c • v) F) =
      c ^ d • homogeneousComponent r (MvPolynomial.taylor v F) := by
  rw [← homogeneousComponent_aeval_C_mul_X c r (MvPolynomial.taylor (c • v) F),
    MvPolynomial.taylor_apply, MvPolynomial.comp_aeval_apply]
  have hfun : (fun i : Fin (n + 1) ↦ aeval (fun j ↦ MvPolynomial.C c * MvPolynomial.X j)
      (MvPolynomial.X i + MvPolynomial.C ((c • v) i))) =
      c • fun i : Fin (n + 1) ↦ MvPolynomial.X i + MvPolynomial.C (v i) := by
    ext i
    simp [smul_eq_C_mul]
  rw [hfun, hF.aeval_smul_of_algebra, LinearMap.map_smul, MvPolynomial.taylor_apply]

/-- Algebraic point multiplicity $\inf \{r \in \mathbb{N} \mid (F(v + W))_r \neq 0\}$ at $v$. -/
noncomputable def vectorPointMultiplicity (v : Fin (n + 1) → K) (F : MvPoly K n) : ℕ :=
  sInf {r : ℕ | homogeneousComponent r (MvPolynomial.taylor v F) ≠ 0}

/-- Definitional unfolding of `vectorPointMultiplicity`. -/
theorem vectorPointMultiplicity_def (v : Fin (n + 1) → K) (F : MvPoly K n) :
    vectorPointMultiplicity v F =
      sInf {r : ℕ | homogeneousComponent r (MvPolynomial.taylor v F) ≠ 0} := by rfl

/-- For every nonzero $F$, $\{r \in \mathbb{N} \mid (F(v + W))_r \neq 0\}$ is nonempty. -/
theorem nonempty_homogeneousComponent_taylor_ne_zero (v : Fin (n + 1) → K) {F : MvPoly K n}
    (hF0 : F ≠ 0) : {r : ℕ | homogeneousComponent r (MvPolynomial.taylor v F) ≠ 0}.Nonempty :=
  ⟨(MvPolynomial.taylor v F).totalDegree,
    MvPolynomial.homogeneousComponent_totalDegree_ne_zero _
      (MvPolynomial.taylor_eq_zero.not.mpr hF0)⟩

/-- For $F \neq 0$, the Taylor component at `vectorPointMultiplicity v F` is nonzero. -/
theorem homogeneousComponent_taylor_vectorPointMultiplicity_ne_zero (v : Fin (n + 1) → K)
    {F : MvPoly K n} (hF0 : F ≠ 0) :
    homogeneousComponent (vectorPointMultiplicity v F) (MvPolynomial.taylor v F) ≠ 0 :=
  Nat.sInf_mem (nonempty_homogeneousComponent_taylor_ne_zero v hF0)

/-- Lower-bound characterization: for $F \neq 0$, $m \le \mathrm{mult}_v(F)$ iff
$(F(v + W))_r = 0$ for all $r < m$. -/
theorem le_vectorPointMultiplicity_iff {m : ℕ} (v : Fin (n + 1) → K) {F : MvPoly K n}
    (hF0 : F ≠ 0) : m ≤ vectorPointMultiplicity v F ↔
      ∀ r < m, homogeneousComponent r (MvPolynomial.taylor v F) = 0 := by
  rw [vectorPointMultiplicity_def]
  refine ⟨fun hm r hr ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hne
    have hmem : r ∈ {k : ℕ | homogeneousComponent k (MvPolynomial.taylor v F) ≠ 0} := hne
    have hle := Nat.sInf_le hmem
    omega
  · exact le_csInf (nonempty_homogeneousComponent_taylor_ne_zero v hF0) fun r hr ↦ by
      by_contra hlt
      exact hr (hall r (Nat.lt_of_not_ge hlt))

/-- Exact characterization: for $F \neq 0$, $\mathrm{mult}_v(F) = m$ iff $(F(v + W))_m \neq 0$ and
$(F(v + W))_r = 0$ for all $r < m$. -/
theorem vectorPointMultiplicity_eq_iff {m : ℕ} (v : Fin (n + 1) → K) {F : MvPoly K n}
    (hF0 : F ≠ 0) :
    vectorPointMultiplicity v F = m ↔
      homogeneousComponent m (MvPolynomial.taylor v F) ≠ 0 ∧
        ∀ r < m, homogeneousComponent r (MvPolynomial.taylor v F) = 0 := by
  refine ⟨?_, fun ⟨hm, hall⟩ ↦ le_antisymm
    (Nat.sInf_le (s := {k : ℕ | homogeneousComponent k (MvPolynomial.taylor v F) ≠ 0}) hm)
    ((le_vectorPointMultiplicity_iff v hF0).mpr hall)⟩
  rintro rfl
  exact ⟨homogeneousComponent_taylor_vectorPointMultiplicity_ne_zero v hF0,
    (le_vectorPointMultiplicity_iff v hF0).mp le_rfl⟩

/-- For nonzero homogeneous $F$ of degree $d$, $\mathrm{mult}_v(F) \le d$. -/
theorem vectorPointMultiplicity_le_degree {d : ℕ} {F : MvPoly K n} (hF : F.IsHomogeneous d)
    (hF0 : F ≠ 0) (v : Fin (n + 1) → K) : vectorPointMultiplicity v F ≤ d :=
  Nat.sInf_le (by rw [Set.mem_ofPred_eq, homogeneousComponent_taylor_self hF v]; exact hF0)

private lemma homogeneousComponent_eq_zero_iff_coeff (r : ℕ) (P : MvPoly K n) :
    homogeneousComponent r P = 0 ↔ ∀ e : Fin (n + 1) →₀ ℕ, e.degree = r → P.coeff e = 0 := by
  rw [MvPolynomial.ext_iff]
  refine ⟨fun h e he ↦ ?_, fun h e ↦ ?_⟩
  · have := h e
    simpa [coeff_homogeneousComponent, he] using this
  · rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with he
    · exact h e he
    · rfl

/-- For nonzero $F$, `F.orderAt v` in `TauCeti` agrees with `vectorPointMultiplicity v F`. -/
theorem orderAt_eq_vectorPointMultiplicity (v : Fin (n + 1) → K) {F : MvPoly K n}
    (hF0 : F ≠ 0) : F.orderAt v = vectorPointMultiplicity v F := by
  rw [MvPolynomial.orderAt_eq_coe_iff]
  have hspec := (vectorPointMultiplicity_eq_iff v hF0).mp rfl
  refine ⟨?_, fun d hd ↦ (homogeneousComponent_eq_zero_iff_coeff d.degree _).mp
    (hspec.2 d.degree hd) d rfl⟩
  by_contra hnone
  push Not at hnone
  exact hspec.1 ((homogeneousComponent_eq_zero_iff_coeff _ _).mpr fun e he ↦
    by_contra fun hc ↦ hnone e hc he)

/-- Unconditional identification `vectorPointMultiplicity v F = (F.orderAt v).toNat`. -/
theorem vectorPointMultiplicity_eq_orderAt_toNat (v : Fin (n + 1) → K) (F : MvPoly K n) :
    vectorPointMultiplicity v F = (F.orderAt v).toNat := by
  by_cases hF0 : F = 0
  · subst hF0
    simp [vectorPointMultiplicity_def]
  · rw [orderAt_eq_vectorPointMultiplicity v hF0]
    rfl

end TaylorMultiplicityRing

section TaylorMultiplicityField

variable {K : Type*} [Field K] {n d : ℕ}

section ImplicitPoly

variable {F : MvPoly K n}

/-- For homogeneous $F$ of degree $d$, $c \in K^\times$, and $r \le d$,
$(F(c v + W))_r = c^{d - r} (F(v + W))_r$. -/
theorem homogeneousComponent_taylor_units_smul {r : ℕ} (hF : F.IsHomogeneous d) (hr : r ≤ d)
    (c : Kˣ) (v : Fin (n + 1) → K) :
    homogeneousComponent r (MvPolynomial.taylor (c • v) F) =
      (c : K) ^ (d - r) • homogeneousComponent r (MvPolynomial.taylor v F) := by
  have hc0 : (c : K) ^ r ≠ 0 := pow_ne_zero r c.ne_zero
  have hpow : (c : K) ^ r * (c : K) ^ (d - r) = (c : K) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hscale : (c : K) ^ r • homogeneousComponent r (MvPolynomial.taylor ((c : K) • v) F) =
      (c : K) ^ r • ((c : K) ^ (d - r) • homogeneousComponent r (MvPolynomial.taylor v F)) := by
    rw [smul_smul, hpow, ← smul_homogeneousComponent_taylor_smul hF (c : K) v r]
  rw [Units.smul_def]
  simpa [smul_smul, inv_mul_cancel₀ hc0] using congrArg (((c : K) ^ r)⁻¹ • ·) hscale

/-- Vanishing of $(F(v + W))_r$ is invariant under scaling $v$ by any unit $c \in K^\times$. -/
theorem homogeneousComponent_taylor_units_smul_eq_zero_iff {r : ℕ} (hF : F.IsHomogeneous d)
    (c : Kˣ) (v : Fin (n + 1) → K) :
    homogeneousComponent r (MvPolynomial.taylor (c • v) F) = 0 ↔
      homogeneousComponent r (MvPolynomial.taylor v F) = 0 := by
  by_cases hr : r ≤ d
  · rw [homogeneousComponent_taylor_units_smul hF hr c v,
      smul_eq_zero_iff_right (pow_ne_zero (d - r) c.ne_zero)]
  · have hgt : d < r := Nat.lt_of_not_ge hr
    rw [homogeneousComponent_taylor_eq_zero_of_gt hF hgt,
      homogeneousComponent_taylor_eq_zero_of_gt hF hgt]

/-- For homogeneous $F$ of degree $d$, `vectorPointMultiplicity v F` is unit-scale invariant. -/
theorem vectorPointMultiplicity_units_smul (hF : F.IsHomogeneous d) (c : Kˣ)
    (v : Fin (n + 1) → K) : vectorPointMultiplicity (c • v) F = vectorPointMultiplicity v F := by
  rw [vectorPointMultiplicity_def, vectorPointMultiplicity_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, ne_eq, homogeneousComponent_taylor_units_smul_eq_zero_iff hF c v]

/-- Scale invariance of `vectorPointMultiplicity` across nonzero scalar multiples in $K^{n + 1}$. -/
theorem vectorPointMultiplicity_smul_subtype (hF : F.IsHomogeneous d)
    (a b : {w : Fin (n + 1) → K // w ≠ 0}) (t : K) (hab : (a : Fin (n + 1) → K) = t • b.1) :
    vectorPointMultiplicity a.1 F = vectorPointMultiplicity b.1 F := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hab
    exact a.2 hab
  have hu : a.1 = Units.mk0 t ht • b.1 := hab
  rw [hu, vectorPointMultiplicity_units_smul hF]

end ImplicitPoly

/-- Algebraic point multiplicity $\mathrm{mult}_x(F) \in \mathbb{N}$ at $x \in \mathbb{P}^n(K)$. -/
noncomputable def projectivePointMultiplicity (F : MvPoly K n) (hF : F.IsHomogeneous d)
    (x : ProjPts K n) : ℕ :=
  Projectivization.lift (fun v : {w : Fin (n + 1) → K // w ≠ 0} ↦ vectorPointMultiplicity v.1 F)
    (vectorPointMultiplicity_smul_subtype hF) x

/-- Definitional unfolding of `projectivePointMultiplicity`. -/
theorem projectivePointMultiplicity_def (F : MvPoly K n) (hF : F.IsHomogeneous d)
    (x : ProjPts K n) :
    projectivePointMultiplicity F hF x = Projectivization.lift
      (fun v : {w : Fin (n + 1) → K // w ≠ 0} ↦ vectorPointMultiplicity v.1 F)
      (vectorPointMultiplicity_smul_subtype hF) x := by rfl

/-- Evaluating `projectivePointMultiplicity` at a projectivized vector `[v]` yields
`vectorPointMultiplicity v F`. -/
@[simp, grind =] theorem projectivePointMultiplicity_mk (F : MvPoly K n) (hF : F.IsHomogeneous d)
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    projectivePointMultiplicity F hF (.mk K v hv) = vectorPointMultiplicity v F := by rfl

section ProjectiveProps

variable {F : MvPoly K n}

/-- Representative-independence of $(F(v + W))_r = 0$ ($r < m$) on $\mathbb{P}^n(K)$. -/
theorem forall_lt_homogeneousComponent_taylor_eq_zero_iff_of_mk_eq {m : ℕ}
    (hF : F.IsHomogeneous d) {v w : Fin (n + 1) → K} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : Projectivization.mk K v hv = Projectivization.mk K w hw) :
    (∀ r < m, homogeneousComponent r (MvPolynomial.taylor v F) = 0) ↔
      ∀ r < m, homogeneousComponent r (MvPolynomial.taylor w F) = 0 := by
  obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff K v w hv hw).mp hvw
  exact ⟨fun h r hr ↦ (homogeneousComponent_taylor_units_smul_eq_zero_iff hF c w).mp (h r hr),
    fun h r hr ↦ (homogeneousComponent_taylor_units_smul_eq_zero_iff hF c w).mpr (h r hr)⟩

/-- Representative-independence of `vectorPointMultiplicity` on $\mathbb{P}^n(K)$. -/
theorem vectorPointMultiplicity_eq_of_mk_eq (hF : F.IsHomogeneous d) {v w : Fin (n + 1) → K}
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : Projectivization.mk K v hv = Projectivization.mk K w hw) :
    vectorPointMultiplicity v F = vectorPointMultiplicity w F := by
  rw [← projectivePointMultiplicity_mk F hF hv, hvw, projectivePointMultiplicity_mk]

/-- Lower-bound characterization: for nonzero homogeneous $F$, $m \le \mathrm{mult}_{[v]}(F)$ iff
$(F(v + W))_r = 0$ for all $r < m$. -/
theorem le_projectivePointMultiplicity_mk_iff {m : ℕ} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    m ≤ projectivePointMultiplicity F hF (Projectivization.mk K v hv) ↔
      ∀ r < m, homogeneousComponent r (MvPolynomial.taylor v F) = 0 :=
  le_vectorPointMultiplicity_iff v hF0

/-- Exact characterization: for nonzero homogeneous $F$, $\mathrm{mult}_{[v]}(F) = m$ iff
$(F(v + W))_m \neq 0$ and $(F(v + W))_r = 0$ for all $r < m$. -/
theorem projectivePointMultiplicity_mk_eq_iff {m : ℕ} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    projectivePointMultiplicity F hF (Projectivization.mk K v hv) = m ↔
      homogeneousComponent m (MvPolynomial.taylor v F) ≠ 0 ∧
        ∀ r < m, homogeneousComponent r (MvPolynomial.taylor v F) = 0 :=
  vectorPointMultiplicity_eq_iff v hF0

/-- Lower-bound characterization of $\mathrm{mult}_x(F)$ at $x \in \mathbb{P}^n(K)$ via `x.rep`. -/
theorem le_projectivePointMultiplicity_iff {m : ℕ} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (x : ProjPts K n) :
    m ≤ projectivePointMultiplicity F hF x ↔
      ∀ r < m, homogeneousComponent r (MvPolynomial.taylor x.rep F) = 0 := by
  conv_lhs => rw [← x.mk_rep]
  exact le_projectivePointMultiplicity_mk_iff hF hF0 x.rep_ne_zero

/-- Exact characterization of $\mathrm{mult}_x(F)$ at $x \in \mathbb{P}^n(K)$ via `x.rep`. -/
theorem projectivePointMultiplicity_eq_iff {m : ℕ} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (x : ProjPts K n) :
    projectivePointMultiplicity F hF x = m ↔
      homogeneousComponent m (MvPolynomial.taylor x.rep F) ≠ 0 ∧
        ∀ r < m, homogeneousComponent r (MvPolynomial.taylor x.rep F) = 0 := by
  conv_lhs => rw [← x.mk_rep]
  exact projectivePointMultiplicity_mk_eq_iff hF hF0 x.rep_ne_zero

/-- For nonzero homogeneous $F$ of degree $d$, $\mathrm{mult}_x(F) \le d$. -/
theorem projectivePointMultiplicity_le_degree (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (x : ProjPts K n) : projectivePointMultiplicity F hF x ≤ d := by
  induction x using Projectivization.ind with
  | h v hv => exact vectorPointMultiplicity_le_degree hF hF0 v

end ProjectiveProps

end TaylorMultiplicityField

section ProjectiveHypersurface

variable (K : Type u) [CommRing K] {n d : ℕ} (F : MvPoly K n) (hF : F.IsHomogeneous d)

/-- Principal homogeneous ideal $(F) \subseteq K[X_0, \dots, X_n]$ generated by homogeneous $F$. -/
@[expose] noncomputable def projectiveHypersurfaceIdeal : HomPolyIdeal K n :=
  ⟨Ideal.span {F}, Ideal.homogeneous_span _ _ fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ⟨d, hF⟩⟩

/-- Definitional unfolding of `projectiveHypersurfaceIdeal`. -/
theorem projectiveHypersurfaceIdeal_def : projectiveHypersurfaceIdeal K F hF = ⟨Ideal.span {F},
    Ideal.homogeneous_span _ _ fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ⟨d, hF⟩⟩ := rfl

/-- The underlying ideal of `projectiveHypersurfaceIdeal K F hF` is `Ideal.span {F}`. -/
@[simp, grind =] theorem toIdeal_projectiveHypersurfaceIdeal :
    (projectiveHypersurfaceIdeal K F hF).toIdeal = Ideal.span {F} := rfl

/-- Projective hypersurface closed subscheme
$V_+(F) := \mathrm{Proj}(K[X_0, \dots, X_n] / (F)) \subseteq \mathbb{P}^n_K$. -/
@[expose] noncomputable def projectiveHypersurface : Scheme.{u} :=
  Proj (projectiveHypersurfaceIdeal K F hF).quotientGrading

/-- Definitional unfolding of `projectiveHypersurface`. -/
theorem projectiveHypersurface_def :
    projectiveHypersurface K F hF = Proj (projectiveHypersurfaceIdeal K F hF).quotientGrading := rfl

/-- Canonical `Spec K`-scheme structure on `projectiveHypersurface K F hF`. -/
noncomputable instance instOverProjectiveHypersurface :
    (projectiveHypersurface K F hF).Over (Spec (.of K)) :=
  inferInstanceAs ((Proj (projectiveHypersurfaceIdeal K F hF).quotientGrading).Over (Spec (.of K)))

/-- Every projective hypersurface `projectiveHypersurface K F hF` is proper over `Spec K`. -/
instance instIsProperProjectiveHypersurfaceOver :
    IsProper (projectiveHypersurface K F hF ↘ Spec (.of K)) := inferInstanceAs
  (IsProper (Proj (projectiveHypersurfaceIdeal K F hF).quotientGrading ↘ Spec (.of K)))

/-- Canonical closed immersion $V_+(F) \hookrightarrow \mathbb{P}^n_K$ over $\mathrm{Spec}(K)$. -/
noncomputable def projectiveHypersurfaceι :
    projectiveHypersurface K F hF ⟶ projectiveSpace K n :=
  let I0 : HomPolyIdeal K n := ⊥
  let IF := projectiveHypersurfaceIdeal K F hF
  Proj.map ({ toRingHom := Ideal.quotientMap IF.toIdeal (RingHom.id _) bot_le
              map_mem := fun hx ↦ by
                obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
                simpa only [Ideal.quotientMap_mk, RingHom.id_apply] using
                  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ IF.toIdeal hp } :
      I0.quotientGrading →+*ᵍ IF.quotientGrading)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (Ideal.quotientMap_surjective (H := bot_le) Function.surjective_id))

/-- `projectiveHypersurfaceι K F hF` is a closed immersion into `projectiveSpace K n`. -/
instance instIsClosedImmersionProjectiveHypersurfaceι :
    IsClosedImmersion (projectiveHypersurfaceι K F hF) :=
  Proj.isClosedImmersion_map _ _
    (Ideal.quotientMap_surjective (H := bot_le) Function.surjective_id)

/-- `projectiveHypersurfaceι K F hF` commutes with the structure morphisms to `Spec K`. -/
instance instIsOverProjectiveHypersurfaceι :
    Scheme.Hom.IsOver (projectiveHypersurfaceι K F hF) (Spec (.of K)) where
  comp_over := by
    rw [over_projectiveSpace]
    refine Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ?_
    change Ideal.quotientMap (projectiveHypersurfaceIdeal K F hF).toIdeal (RingHom.id _) bot_le
      (Ideal.Quotient.mk _ (algebraMap K _ r)) = Ideal.Quotient.mk _ (algebraMap K _ r)
    rw [Ideal.quotientMap_mk, RingHom.id_apply]

/-- Every projective hypersurface `projectiveHypersurface K F hF` is projective over `K`. -/
instance instIsProjectiveOverProjectiveHypersurface :
    (projectiveHypersurface K F hF).IsProjectiveOver K :=
  Scheme.IsProjectiveOver.of_isClosedImmersion K (projectiveHypersurfaceι K F hF)

end ProjectiveHypersurface

section ThreefoldCremona

section ExplicitField

variable (K : Type u) [Field K]

/-- A threefold Cremona transformation $\Phi : \mathbb{P}^3_K \dashrightarrow \mathbb{P}^3_K$ over
$K$ is a partial scheme self-isomorphism of `projectiveThreeSpace K` over `Spec K`. -/
def IsThreefoldCremona (Φ : ThreefoldPartialIso K) : Prop :=
  Φ.IsOver (projectiveThreeSpace K ↘ Spec (.of K)) (projectiveThreeSpace K ↘ Spec (.of K))

/-- Definitional unfolding of `IsThreefoldCremona`. -/
theorem isThreefoldCremona_def (Φ : ThreefoldPartialIso K) : IsThreefoldCremona K Φ ↔
    Φ.IsOver (projectiveThreeSpace K ↘ Spec (.of K)) (projectiveThreeSpace K ↘ Spec (.of K)) :=
  Iff.rfl

/-- Commutative-triangle characterization of `IsThreefoldCremona` over `Spec K`. -/
@[grind =] theorem isThreefoldCremona_iff (Φ : ThreefoldPartialIso K) :
    IsThreefoldCremona K Φ ↔ Φ.iso.hom ≫ Φ.target.ι ≫ (projectiveThreeSpace K ↘ Spec (.of K)) =
      Φ.source.ι ≫ (projectiveThreeSpace K ↘ Spec (.of K)) := Iff.rfl

/-- Identity partial isomorphism $\mathrm{id}_{\mathbb{P}^3_K}$ is a threefold Cremona map. -/
@[grind .] theorem isThreefoldCremona_refl :
    IsThreefoldCremona K (Scheme.PartialIso.refl (projectiveThreeSpace K)) := Category.id_comp _

/-- Every standard affine chart $D_+(X_i)$ is dense in `projectiveSpace K n` over a field `K`. -/
theorem dense_projectiveSpaceBasicOpen (n : ℕ) (i : Fin (n + 1)) :
    Dense (projectiveSpaceBasicOpen K n i : Set (projectiveSpace K n)) := by
  obtain ⟨q⟩ : Nonempty (Spec (.of (MvPolynomial (Fin n) K))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (MvPolynomial (Fin n) K)))
  let x := (projectiveSpaceChartIsoSpec K n i).inv q
  exact (projectiveSpaceBasicOpen K n i).isOpen.dense ⟨x.1, x.2⟩

private lemma projectiveSpaceBasicOpen_ne_top {n : ℕ} (i k : Fin (n + 1)) (hne : k ≠ i) :
    projectiveSpaceBasicOpen K n i ≠ ⊤ := by
  intro htop
  have hrange : projectiveSpaceChartEmbedding K n k 0 ∈
      Set.range (projectiveSpaceChartEmbedding K n i) := by
    rw [range_projectiveSpaceChartEmbedding, Set.mem_ofPred_eq, htop]
    trivial
  rw [projectiveSpaceChartEmbedding_mem_range_iff] at hrange
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
  rw [← hj, Fin.insertNth_apply_succAbove] at hrange
  exact hrange rfl

/-- Non-identity threefold Cremona transformation on $\mathbb{P}^3_K$ identifying $D_+(X_0)$ with
$D_+(X_1)$ via `projectiveSpaceChartIsoSpec`. -/
noncomputable def projectiveThreeChartSwapCremona : ThreefoldPartialIso K where
  source := projectiveSpaceBasicOpen K 3 0
  dense_source := dense_projectiveSpaceBasicOpen K 3 0
  target := projectiveSpaceBasicOpen K 3 1
  dense_target := dense_projectiveSpaceBasicOpen K 3 1
  iso := projectiveSpaceChartIsoSpec K 3 0 ≪≫ (projectiveSpaceChartIsoSpec K 3 1).symm

/-- Source and target open subschemes of `projectiveThreeChartSwapCremona`. -/
theorem projectiveThreeChartSwapCremona_def :
    (projectiveThreeChartSwapCremona K).source = projectiveSpaceBasicOpen K 3 0 ∧
      (projectiveThreeChartSwapCremona K).target = projectiveSpaceBasicOpen K 3 1 := ⟨rfl, rfl⟩

/-- `projectiveThreeChartSwapCremona K` is a threefold Cremona transformation over $K$. -/
theorem isThreefoldCremona_projectiveThreeChartSwapCremona :
    IsThreefoldCremona K (projectiveThreeChartSwapCremona K) := by
  rw [isThreefoldCremona_iff]
  change ((projectiveSpaceChartIsoSpec K 3 0).hom ≫ (projectiveSpaceChartIsoSpec K 3 1).inv) ≫
    projectiveSpaceChartι K 3 1 ≫ (projectiveSpace K 3 ↘ Spec (.of K)) =
    projectiveSpaceChartι K 3 0 ≫ (projectiveSpace K 3 ↘ Spec (.of K))
  have := instIsOverProjectiveSpaceChartι K 3 0
  have := instIsOverProjectiveSpaceChartι K 3 1
  have := instIsOverProjectiveSpaceChartIsoSpecHom K 3 0
  have := instIsOverProjectiveSpaceChartIsoSpecInv K 3 1
  rw [Category.assoc, comp_over (projectiveSpaceChartι K 3 1) (Spec (.of K)),
    comp_over (projectiveSpaceChartIsoSpec K 3 1).inv (Spec (.of K)),
    comp_over (projectiveSpaceChartIsoSpec K 3 0).hom (Spec (.of K)),
    comp_over (projectiveSpaceChartι K 3 0) (Spec (.of K))]

/-- `projectiveThreeChartSwapCremona K` is distinct from `Scheme.PartialIso.refl`. -/
theorem projectiveThreeChartSwapCremona_ne_refl :
    projectiveThreeChartSwapCremona K ≠ Scheme.PartialIso.refl (projectiveThreeSpace K) := fun h ↦
  projectiveSpaceBasicOpen_ne_top K 0 1 (by decide) (congrArg Scheme.PartialIso.source h)

/-- Over every field $K$, `projectiveThreeSpace K` admits a non-identity threefold Cremona map. -/
theorem exists_isThreefoldCremona_ne_refl : ∃ Φ : ThreefoldPartialIso K,
    IsThreefoldCremona K Φ ∧ Φ ≠ Scheme.PartialIso.refl (projectiveThreeSpace K) :=
  ⟨projectiveThreeChartSwapCremona K, isThreefoldCremona_projectiveThreeChartSwapCremona K,
    projectiveThreeChartSwapCremona_ne_refl K⟩

/-- Partial self-isomorphisms of `projectiveThreeSpace K` form a nontrivial type over every `K`. -/
scoped instance instNontrivialPartialIsoProjectiveThreeSpace :
    Nontrivial (ThreefoldPartialIso K) :=
  ⟨projectiveThreeChartSwapCremona K, Scheme.PartialIso.refl (projectiveThreeSpace K),
    projectiveThreeChartSwapCremona_ne_refl K⟩

end ExplicitField

section ImplicitField

variable {K : Type u} [Field K]

/-- Threefold Cremona transformations over $K$ are closed under `Scheme.PartialIso.symm`. -/
theorem IsThreefoldCremona.symm {Φ : ThreefoldPartialIso K} (hΦ : IsThreefoldCremona K Φ) :
    IsThreefoldCremona K Φ.symm := Scheme.PartialIso.IsOver.symm hΦ

/-- Inversion preserves and reflects `IsThreefoldCremona`. -/
@[grind =] theorem isThreefoldCremona_symm_iff (Φ : ThreefoldPartialIso K) :
    IsThreefoldCremona K Φ.symm ↔ IsThreefoldCremona K Φ := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- On irreducible $\mathbb{P}^3_K$, $\Phi.\mathrm{target} \cap \Psi.\mathrm{source}$ is dense. -/
theorem dense_target_inf_source_projectiveThreeSpace (Φ Ψ : ThreefoldPartialIso K) :
    Dense ((Φ.target ⊓ Ψ.source : (projectiveThreeSpace K).Opens) : Set (projectiveThreeSpace K)) :=
  Φ.dense_target.inter_of_isOpen_right Ψ.dense_source Ψ.source.isOpen

/-- Explicit source $\varphi^{-1}(V \cap U')$ and target $\varphi'(V \cap U')$ of `Φ.trans Ψ`. -/
theorem trans_source_and_target_eq (Φ Ψ : ThreefoldPartialIso K) :
    (Φ.trans Ψ).source = Φ.source.ι ''ᵁ Φ.iso.inv ''ᵁ Φ.target.ι ⁻¹ᵁ (Φ.target ⊓ Ψ.source) ∧
      (Φ.trans Ψ).target = Ψ.target.ι ''ᵁ Ψ.iso.hom ''ᵁ Ψ.source.ι ⁻¹ᵁ (Φ.target ⊓ Ψ.source) :=
  ⟨rfl, rfl⟩

/-- Threefold Cremona transformations over $K$ are closed under composition `Φ.trans Ψ`. -/
theorem IsThreefoldCremona.trans {Φ Ψ : ThreefoldPartialIso K} (hΦ : IsThreefoldCremona K Φ)
    (hΨ : IsThreefoldCremona K Ψ) : IsThreefoldCremona K (Φ.trans Ψ) :=
  Scheme.PartialIso.IsOver.trans hΦ hΨ

private noncomputable def specMvPolynomialRingAutIso (σ : K ≃+* K) :
    Spec (.of (MvPoly K 2)) ≅ Spec (.of (MvPoly K 2)) where
  hom := Spec.map (CommRingCat.ofHom (mapEquiv (Fin 3) σ).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (mapEquiv (Fin 3) σ.symm).toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (mapEquiv (Fin 3) σ).toRingHom.comp (mapEquiv (Fin 3) σ.symm).toRingHom =
        RingHom.id _ := RingHom.ext fun p ↦ (mapEquiv (Fin 3) σ).apply_symm_apply p
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (mapEquiv (Fin 3) σ.symm).toRingHom.comp (mapEquiv (Fin 3) σ).toRingHom =
        RingHom.id _ := RingHom.ext fun p ↦ (mapEquiv (Fin 3) σ).symm_apply_apply p
    rw [h, CommRingCat.ofHom_id, Spec.map_id]

/-- Partial self-isomorphism of `projectiveThreeSpace K` on $D_+(X_0)$ induced by $\sigma$. -/
noncomputable def chartSemilinearPartialIso (σ : K ≃+* K) : ThreefoldPartialIso K where
  source := projectiveSpaceBasicOpen K 3 0
  dense_source := dense_projectiveSpaceBasicOpen K 3 0
  target := projectiveSpaceBasicOpen K 3 0
  dense_target := dense_projectiveSpaceBasicOpen K 3 0
  iso := projectiveSpaceChartIsoSpec K 3 0 ≪≫ specMvPolynomialRingAutIso σ ≪≫
    (projectiveSpaceChartIsoSpec K 3 0).symm

/-- Any nontrivial field automorphism $\sigma : K \simeq_{+\ast} K$ ($\sigma(a) \neq a$) induces a
partial scheme self-isomorphism of `projectiveThreeSpace K` failing `IsThreefoldCremona`. -/
theorem not_isThreefoldCremona_chartSemilinearPartialIso (σ : K ≃+* K) {a : K} (ha : σ a ≠ a) :
    ¬ IsThreefoldCremona K (chartSemilinearPartialIso σ) := by
  intro hOver
  rw [isThreefoldCremona_iff] at hOver
  have hOver' : ((projectiveSpaceChartIsoSpec K 3 0).hom ≫ (specMvPolynomialRingAutIso σ).hom ≫
      (projectiveSpaceChartIsoSpec K 3 0).inv) ≫
      projectiveSpaceChartι K 3 0 ≫ (projectiveSpace K 3 ↘ Spec (.of K)) =
      projectiveSpaceChartι K 3 0 ≫ (projectiveSpace K 3 ↘ Spec (.of K)) := hOver
  have := instIsOverProjectiveSpaceChartι K 3 0
  have := instIsOverProjectiveSpaceChartIsoSpecInv K 3 0
  have h1 := congrArg ((projectiveSpaceChartIsoSpec K 3 0).inv ≫ ·) hOver'
  dsimp only [specMvPolynomialRingAutIso] at h1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    comp_over (projectiveSpaceChartι K 3 0) (Spec (.of K)),
    comp_over (projectiveSpaceChartIsoSpec K 3 0).inv (Spec (.of K)),
    specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h1
  have heval := congrArg (eval 0) (ConcreteCategory.congr_hom (Spec.map_injective h1) a)
  exact ha (by simpa [algebraMap_eq] using heval)

end ImplicitField

/-- Negative witness on `projectiveThreeSpace ℂ`: complex conjugation on $D_+(X_0)$ is a partial
scheme self-isomorphism of $\mathbb{P}^3_{\mathbb{C}}$ failing `IsThreefoldCremona ℂ`. -/
theorem exists_not_isThreefoldCremona_complex :
    ∃ Φ : ThreefoldPartialIso ℂ, ¬ IsThreefoldCremona ℂ Φ :=
  ⟨chartSemilinearPartialIso Complex.conjAe.toRingEquiv,
    not_isThreefoldCremona_chartSemilinearPartialIso Complex.conjAe.toRingEquiv
      (a := Complex.I) (fun h ↦ by
        have him := congrArg Complex.im h
        have hval : (Complex.conjAe.toRingEquiv Complex.I).im = -1 := by simp
        rw [hval, Complex.I_im] at him
        norm_num at him)⟩

end ThreefoldCremona

section NoetherFanoScrollObstruction

/-- Identity Noether–Fano curve relation: every $d \ge 1$ and $m : P \to \mathbb{N}$ admits
$(k, \mu, d') = (1, 0, d)$. -/
theorem noether_fano_identity_relation {P : Type*} {d : ℕ} (hd : 1 ≤ d) (m : P → ℕ) :
    1 ≤ d ∧ 1 ≤ (1 : ℕ) ∧
      -4 * ((1 : ℕ) : ℤ) + 2 * (∑ p ∈ (0 : P →₀ ℕ).support, ((0 : P →₀ ℕ) p : ℤ)) = -4 ∧
      ((1 : ℕ) : ℤ) * (d : ℤ) -
        (∑ p ∈ (0 : P →₀ ℕ).support, ((0 : P →₀ ℕ) p : ℤ) * (m p : ℤ)) = (d : ℤ) := by
  refine ⟨hd, le_rfl, ?_, ?_⟩ <;> simp

private lemma vectorPointMultiplicity_eq_of_decomp {K : Type*} [CommRing K] {n m : ℕ}
    {v : Fin (n + 1) → K} {F P R : MvPoly K n} (hF0 : F ≠ 0) (hPm : P.IsHomogeneous m)
    (hP0 : P ≠ 0) (hshift : MvPolynomial.taylor v F = P + R)
    (hR : ∀ r ≤ m, homogeneousComponent r R = 0) : vectorPointMultiplicity v F = m := by
  rw [vectorPointMultiplicity_eq_iff v hF0, hshift]
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [map_add, homogeneousComponent_eq_self hPm, hR m le_rfl, add_zero]
    exact hP0
  · rw [map_add, homogeneousComponent_of_mem hPm, hR r hr.le]
    simp [hr.ne]

/-- Defining polynomial $H_{\mathrm{cone}} := X_1 X_2 - X_3^2$ of the quadric cone in
$\mathbb{P}^3_K$. -/
noncomputable def projectiveQuadricConePoly (K : Type u) [CommRing K] : MvPoly K 3 :=
  MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3 ^ 2

/-- Definitional unfolding of `projectiveQuadricConePoly`. -/
theorem projectiveQuadricConePoly_def (K : Type u) [CommRing K] :
    projectiveQuadricConePoly K = MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3 ^ 2 := by
  rfl

/-- `projectiveQuadricConePoly K` is homogeneous of degree $2$. -/
theorem projectiveQuadricConePoly_isHomogeneous (K : Type u) [CommRing K] :
    (projectiveQuadricConePoly K).IsHomogeneous 2 :=
  ((isHomogeneous_X K (1 : Fin 4)).mul (isHomogeneous_X K (2 : Fin 4))).sub
    (isHomogeneous_X_pow (3 : Fin 4) 2)

/-- Over any nontrivial commutative ring `K`, `projectiveQuadricConePoly K` is nonzero. -/
theorem projectiveQuadricConePoly_ne_zero (K : Type u) [CommRing K] [Nontrivial K] :
    projectiveQuadricConePoly K ≠ 0 := fun h0 ↦ by
  simpa [projectiveQuadricConePoly_def] using congrArg (eval ![0, 1, 1, 0]) h0

section GeneralRelations

variable {P : Type*} {d d' k : ℕ} {m : P → ℕ} {μ : P →₀ ℕ}

/-- **Noether–Fano discrepancy identity**: $\sum_p \mu_p (2 - \frac{4}{d} m_p) = -4 + 4 d' / d$. -/
theorem noether_fano_discrepancy_sum (hd : 1 ≤ d)
    (hcan : -4 * (k : ℤ) + 2 * (∑ p ∈ μ.support, (μ p : ℤ)) = -4)
    (hstrict : (k : ℤ) * (d : ℤ) - (∑ p ∈ μ.support, (μ p : ℤ) * (m p : ℤ)) = (d' : ℤ)) :
    ∑ p ∈ μ.support, (μ p : ℚ) * (2 - (4 / (d : ℚ)) * (m p : ℚ)) = -4 + 4 * (d' : ℚ) / (d : ℚ) := by
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hcanQ : -4 * (k : ℚ) + 2 * (∑ p ∈ μ.support, (μ p : ℚ)) = -4 := by exact_mod_cast hcan
  have hstrictQ : (k : ℚ) * (d : ℚ) - (∑ p ∈ μ.support, (μ p : ℚ) * (m p : ℚ)) = (d' : ℚ) := by
    exact_mod_cast hstrict
  have hcongr : ∑ p ∈ μ.support, (μ p : ℚ) * (2 - (4 / (d : ℚ)) * (m p : ℚ)) =
      ∑ p ∈ μ.support, ((μ p : ℚ) * 2 - (4 / (d : ℚ)) * ((μ p : ℚ) * (m p : ℚ))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum1 : 2 * (∑ p ∈ μ.support, (μ p : ℚ)) = 4 * (k : ℚ) - 4 := by linarith
  have hsum2 : ∑ p ∈ μ.support, (μ p : ℚ) * (m p : ℚ) = (k : ℚ) * (d : ℚ) - (d' : ℚ) := by
    linarith
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ (2 : ℚ), ← Finset.mul_sum,
    hsum1, hsum2]
  field_simp [hd0]
  ring

/-- **Non-canonical center forced by degree lowering**: if $d' < d$, some $p \in \mathrm{supp}(\mu)$
satisfies $\mu_p > 0$ and $m_p > \frac{d}{2}$. -/
theorem exists_gt_half_of_degree_lt
    (hcan : -4 * (k : ℤ) + 2 * (∑ p ∈ μ.support, (μ p : ℤ)) = -4)
    (hstrict : (k : ℤ) * (d : ℤ) - (∑ p ∈ μ.support, (μ p : ℤ) * (m p : ℤ)) = (d' : ℤ))
    (hdd' : d' < d) : ∃ p ∈ μ.support, 0 < μ p ∧ (d : ℚ) / 2 < (m p : ℚ) := by
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt ((Nat.zero_le d').trans_lt hdd')
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast (Nat.zero_le d').trans_lt hdd'
  have hdd'Q : (d' : ℚ) < (d : ℚ) := by exact_mod_cast hdd'
  have hsum_neg : ∑ p ∈ μ.support, (μ p : ℚ) * (2 - (4 / (d : ℚ)) * (m p : ℚ)) < 0 := by
    rw [noether_fano_discrepancy_sum hd1 hcan hstrict]
    have hdiv : 4 * (d' : ℚ) / (d : ℚ) < 4 := by
      rw [div_lt_iff₀ hdQ]
      linarith
    linarith
  by_contra hall
  push Not at hall
  have hsum_nonneg : 0 ≤ ∑ p ∈ μ.support, (μ p : ℚ) * (2 - (4 / (d : ℚ)) * (m p : ℚ)) :=
    Finset.sum_nonneg fun p hp ↦ mul_nonneg (Nat.cast_nonneg (μ p)) <|
      (canonicalThresholdDiscrepancy_nonneg_iff hdQ).mpr <|
        hall p hp (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
  linarith

/-- Whenever $d' < d$ in a Noether–Fano curve relation, $(d, m)$ fails `IsPointBlowupCanonical`. -/
theorem not_isPointBlowupCanonical_of_degree_lt
    (hcan : -4 * (k : ℤ) + 2 * (∑ p ∈ μ.support, (μ p : ℤ)) = -4)
    (hstrict : (k : ℤ) * (d : ℤ) - (∑ p ∈ μ.support, (μ p : ℤ) * (m p : ℤ)) = (d' : ℤ))
    (hdd' : d' < d) : ¬ IsPointBlowupCanonical (d : ℚ) (fun p ↦ (m p : ℚ)) := by
  obtain ⟨p, -, -, hgt⟩ := exists_gt_half_of_degree_lt hcan hstrict hdd'
  rw [isPointBlowupCanonical_iff_le_half]
  rintro ⟨-, hle⟩
  linarith [hle p]

/-- **Mella's scroll non-simplifiability**: if $d > 5$ and $m_p \le 3$, $\neg (d' < d)$. -/
theorem not_degree_lt_of_hasOrdinaryScrollSingularities (hd : 5 < d)
    (hm : HasOrdinaryScrollSingularities m)
    (hcan : -4 * (k : ℤ) + 2 * (∑ p ∈ μ.support, (μ p : ℤ)) = -4)
    (hstrict : (k : ℤ) * (d : ℤ) - (∑ p ∈ μ.support, (μ p : ℤ) * (m p : ℤ)) = (d' : ℤ)) :
    ¬ d' < d := fun hlt ↦
  not_isPointBlowupCanonical_of_degree_lt hcan hstrict hlt (hm.isPointBlowupCanonical hd)

end GeneralRelations

/-- Characteristic-free sextic scroll witness $F := X_0^3 X_2^3 + X_1^3 X_3^3$. -/
noncomputable def sexticScrollPoly (K : Type u) [CommSemiring K] : MvPoly K 3 :=
  MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 ^ 3 + MvPolynomial.X 1 ^ 3 * MvPolynomial.X 3 ^ 3

/-- Definitional unfolding of `sexticScrollPoly`. -/
theorem sexticScrollPoly_def (K : Type u) [CommSemiring K] :
    sexticScrollPoly K = MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 ^ 3 +
      MvPolynomial.X 1 ^ 3 * MvPolynomial.X 3 ^ 3 := by rfl

/-- `sexticScrollPoly K` is homogeneous of degree $6$. -/
theorem sexticScrollPoly_isHomogeneous (K : Type u) [CommSemiring K] :
    (sexticScrollPoly K).IsHomogeneous 6 :=
  ((isHomogeneous_X_pow (0 : Fin 4) 3).mul (isHomogeneous_X_pow (2 : Fin 4) 3)).add
    ((isHomogeneous_X_pow (1 : Fin 4) 3).mul (isHomogeneous_X_pow (3 : Fin 4) 3))

/-- Over any nontrivial commutative semiring `K`, `sexticScrollPoly K` is nonzero. -/
theorem sexticScrollPoly_ne_zero (K : Type u) [CommSemiring K] [Nontrivial K] :
    sexticScrollPoly K ≠ 0 := fun h0 ↦ by
  simpa [sexticScrollPoly_def] using congrArg (eval ![1, 0, 1, 0]) h0

/-- Non-canonical sextic witness $G := X_0^2 X_1^4 + X_2^6 \in K[X_0, X_1, X_2, X_3]$. -/
noncomputable def sexticNonCanonicalPoly (K : Type u) [CommSemiring K] : MvPoly K 3 :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 6

/-- Definitional unfolding of `sexticNonCanonicalPoly`. -/
theorem sexticNonCanonicalPoly_def (K : Type u) [CommSemiring K] :
    sexticNonCanonicalPoly K =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 6 := by rfl

/-- `sexticNonCanonicalPoly K` is homogeneous of degree $6$. -/
theorem sexticNonCanonicalPoly_isHomogeneous (K : Type u) [CommSemiring K] :
    (sexticNonCanonicalPoly K).IsHomogeneous 6 :=
  ((isHomogeneous_X_pow (0 : Fin 4) 2).mul (isHomogeneous_X_pow (1 : Fin 4) 4)).add
    (isHomogeneous_X_pow (2 : Fin 4) 6)

/-- Over any nontrivial commutative semiring `K`, `sexticNonCanonicalPoly K` is nonzero. -/
theorem sexticNonCanonicalPoly_ne_zero (K : Type u) [CommSemiring K] [Nontrivial K] :
    sexticNonCanonicalPoly K ≠ 0 := fun h0 ↦ by
  simpa [sexticNonCanonicalPoly_def] using congrArg (eval ![0, 0, 1, 0]) h0

private lemma evalLine_coeff_eq_homogeneousComponent_coeff {K : Type*} [CommRing K] {n : ℕ}
    (j : Fin (n + 1)) (r : ℕ) (P : MvPoly K n) :
    (aeval (fun i : Fin (n + 1) ↦ if i = j then (Polynomial.X : Polynomial K) else 0) P).coeff r =
      (homogeneousComponent r P).coeff (Finsupp.single j r) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [coeff_homogeneousComponent, Finsupp.degree_single]
    by_cases hs : s = Finsupp.single j r
    · subst hs
      simp [aeval_monomial, Finsupp.prod_single_index, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
    · have hcoeff0 : (monomial s a).coeff (Finsupp.single j r) = 0 := by
        rw [coeff_monomial]
        simp [hs]
      rw [hcoeff0, ite_self]
      by_cases hsupp : ∀ k, k ≠ j → s k = 0
      · have hs_eq : s = Finsupp.single j (s j) := by
          ext k
          rcases eq_or_ne k j with rfl | hkj <;> [simp; simp [hkj, hsupp k hkj]]
        have hr_ne : r ≠ s j := fun hr ↦ hs (hs_eq.trans (hr ▸ rfl))
        rw [hs_eq, aeval_monomial, Finsupp.prod_single_index (by simp)]
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hr_ne]
      · push Not at hsupp
        obtain ⟨k, hkj, hsk⟩ := hsupp
        have hprod : (s.prod fun i e ↦
            (if i = j then (Polynomial.X : Polynomial K) else 0) ^ e) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsk) (by simp [hkj, zero_pow hsk])
        rw [aeval_monomial, hprod, mul_zero, Polynomial.coeff_zero]
  | add P Q hP hQ => simp [map_add, hP, hQ]

private lemma coeff_three_cube_add_const {K : Type*} [CommRing K] (a b c : K) :
    (Polynomial.C a ^ 3 * (Polynomial.C b + Polynomial.X) ^ 3 + Polynomial.C c).coeff 3 =
      a ^ 3 := by
  have hexp : (Polynomial.C a) ^ 3 * (Polynomial.C b + Polynomial.X) ^ 3 + Polynomial.C c =
      Polynomial.C (a ^ 3 * b ^ 3 + c) + Polynomial.C (3 * a ^ 3 * b ^ 2) * Polynomial.X +
        Polynomial.C (3 * a ^ 3 * b) * Polynomial.X ^ 2 +
          Polynomial.C (a ^ 3) * Polynomial.X ^ 3 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma sexticScrollPoly_evalLine_coeff_three {K : Type u} [CommRing K] (v : Fin 4 → K)
    (j : Fin 4) : (aeval (fun i : Fin 4 ↦ Polynomial.C (v i) +
      if i = j then (Polynomial.X : Polynomial K) else 0) (sexticScrollPoly K)).coeff 3 =
      v (j + 2) ^ 3 := by
  rw [sexticScrollPoly_def]
  simp only [map_add, map_mul, map_pow, aeval_X]
  fin_cases j <;> simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, add_zero]
  · rw [mul_comm ((Polynomial.C (v 0) + Polynomial.X) ^ 3), ← map_pow Polynomial.C (v 1),
      ← map_pow Polynomial.C (v 3), ← map_mul]
    exact coeff_three_cube_add_const (v 2) (v 0) (v 1 ^ 3 * v 3 ^ 3)
  · rw [add_comm, mul_comm ((Polynomial.C (v 1) + Polynomial.X) ^ 3),
      ← map_pow Polynomial.C (v 0), ← map_pow Polynomial.C (v 2), ← map_mul]
    exact coeff_three_cube_add_const (v 3) (v 1) (v 0 ^ 3 * v 2 ^ 3)
  · rw [← map_pow Polynomial.C (v 1), ← map_pow Polynomial.C (v 3), ← map_mul]
    exact coeff_three_cube_add_const (v 0) (v 2) (v 1 ^ 3 * v 3 ^ 3)
  · rw [add_comm, ← map_pow Polynomial.C (v 0), ← map_pow Polynomial.C (v 2), ← map_mul]
    exact coeff_three_cube_add_const (v 1) (v 3) (v 0 ^ 3 * v 2 ^ 3)

private lemma homogeneousComponent_three_taylor_sexticScrollPoly_ne_zero
    {K : Type u} [Field K] {v : Fin 4 → K} (hv : v ≠ 0) :
    homogeneousComponent 3 (MvPolynomial.taylor v (sexticScrollPoly K)) ≠ 0 := by
  intro h0
  apply hv
  ext i
  have hpow0 (j : Fin 4) : v (j + 2) ^ 3 = 0 := by
    rw [← sexticScrollPoly_evalLine_coeff_three v j]
    have hcomp : aeval (fun k : Fin 4 ↦ if k = j then (Polynomial.X : Polynomial K) else 0)
        (MvPolynomial.taylor v (sexticScrollPoly K)) = aeval (fun k : Fin 4 ↦ Polynomial.C (v k) +
        if k = j then (Polynomial.X : Polynomial K) else 0) (sexticScrollPoly K) := by
      rw [MvPolynomial.taylor_apply, MvPolynomial.comp_aeval_apply]
      congr 1
      ext k
      simp [add_comm]
    rw [← hcomp, evalLine_coeff_eq_homogeneousComponent_coeff, h0]
    simp
  have hcube {x : K} (hx : x ^ 3 = 0) : x = 0 := (pow_eq_zero_iff (by decide)).mp hx
  fin_cases i <;> first | exact hcube (hpow0 2) | exact hcube (hpow0 3) |
    exact hcube (hpow0 0) | exact hcube (hpow0 1)

section ThreefoldFieldWitnesses

variable (K : Type u) [Field K]

/-- The $i$-th coordinate vertex $[0 : \dots : 1 : \dots : 0] \in \mathbb{P}^3(K)$. -/
def projectiveThreeVertex (i : Fin 4) : ProjPts K 3 :=
  .mk K (Pi.single i 1) (Pi.single_ne_zero_iff.mpr one_ne_zero)

/-- Definitional unfolding of `projectiveThreeVertex`. -/
theorem projectiveThreeVertex_def (i : Fin 4) :
    projectiveThreeVertex K i =
      .mk K (Pi.single i 1) (Pi.single_ne_zero_iff.mpr one_ne_zero) := by rfl

/-- The four coordinate vertices in $\mathbb{P}^3(K)$ are pairwise distinct. -/
theorem projectiveThreeVertex_injective : Function.Injective (projectiveThreeVertex K) := by
  intro i j h
  by_contra hij
  rw [projectiveThreeVertex_def, projectiveThreeVertex_def, Projectivization.mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  have hi := congrFun hc i
  rw [Pi.smul_apply, Units.smul_def, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hij,
    mul_zero] at hi
  exact zero_ne_one hi

/-- `Projectivization K (Fin 4 → K)` is nontrivial over every field `K`. -/
scoped instance instNontrivialProjectivizationFinFour : Nontrivial (ProjPts K 3) :=
  ⟨projectiveThreeVertex K 0, projectiveThreeVertex K 1,
    fun h ↦ absurd ((projectiveThreeVertex_injective K) h) (by decide)⟩

/-- At the cone vertex $p_0 = [1 : 0 : 0 : 0]$, $\mathrm{mult}_{p_0}(X_1 X_2 - X_3^2) = 2$. -/
theorem projectivePointMultiplicity_quadricConePoly_vertex_zero :
    projectivePointMultiplicity (projectiveQuadricConePoly K)
      (projectiveQuadricConePoly_isHomogeneous K) (projectiveThreeVertex K 0) = 2 := by
  rw [projectiveThreeVertex_def, projectivePointMultiplicity_mk]
  refine vectorPointMultiplicity_eq_of_decomp (projectiveQuadricConePoly_ne_zero K)
    (projectiveQuadricConePoly_isHomogeneous K) (projectiveQuadricConePoly_ne_zero K)
    (R := 0) ?_ fun _ _ ↦ map_zero _
  simp [projectiveQuadricConePoly_def]

/-- At the smooth point $p_1 = [0 : 1 : 0 : 0]$, $\mathrm{mult}_{p_1}(X_1 X_2 - X_3^2) = 1$. -/
theorem projectivePointMultiplicity_quadricConePoly_vertex_one :
    projectivePointMultiplicity (projectiveQuadricConePoly K)
      (projectiveQuadricConePoly_isHomogeneous K) (projectiveThreeVertex K 1) = 1 := by
  rw [projectiveThreeVertex_def, projectivePointMultiplicity_mk]
  have hX2 : (MvPolynomial.X 2 : MvPoly K 3) ≠ 0 := fun h ↦ by
    simpa using congrArg (eval ![0, 0, 1, 0]) h
  refine vectorPointMultiplicity_eq_of_decomp (projectiveQuadricConePoly_ne_zero K)
    (isHomogeneous_X K 2) hX2 (R := projectiveQuadricConePoly K) ?_ fun r hr ↦ ?_
  · simp only [projectiveQuadricConePoly_def, map_sub, map_mul, MvPolynomial.taylor_X,
      Pi.single_eq_same, Pi.single_apply, Fin.reduceEq, ↓reduceIte, map_one, map_zero, add_zero,
      map_pow]
    ring
  · rw [homogeneousComponent_of_mem (projectiveQuadricConePoly_isHomogeneous K)]
    simp [show r ≠ 2 by omega]

/-- Quadric-cone degree-lowering witness on $\mathbb{P}^3_K$: $k = 2$ and
$\mu = \mathbf{e}_{p_0} + \mathbf{e}_{p_1}$ lower degree $d = 2$ to $d' = 1 < 2$. -/
theorem exists_quadricConePoly_degree_lowering_relation : ∃ μ : ProjPts K 3 →₀ ℕ,
    let m := projectivePointMultiplicity (projectiveQuadricConePoly K)
      (projectiveQuadricConePoly_isHomogeneous K)
    μ = Finsupp.single (projectiveThreeVertex K 0) 1 +
          Finsupp.single (projectiveThreeVertex K 1) 1 ∧
      -4 * ((2 : ℕ) : ℤ) + 2 * (∑ p ∈ μ.support, (μ p : ℤ)) = -4 ∧
      ((2 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) - (∑ p ∈ μ.support, (μ p : ℤ) * (m p : ℤ)) = ((1 : ℕ) : ℤ) ∧
      (1 : ℕ) < 2 := by
  classical
  let p₀ := projectiveThreeVertex K 0
  let p₁ := projectiveThreeVertex K 1
  have hp01 : p₀ ≠ p₁ := fun h ↦ absurd ((projectiveThreeVertex_injective K) h) (by decide)
  let μ : ProjPts K 3 →₀ ℕ := Finsupp.single p₀ 1 + Finsupp.single p₁ 1
  have hsupp : μ.support = {p₀, p₁} := by
    ext x
    simp only [μ, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne x p₀ with rfl | hx0
    · simp [hp01]
    rcases eq_or_ne x p₁ with rfl | hx1
    · simp [hp01]
    simp [Ne.symm hx0, Ne.symm hx1, hx0, hx1]
  have hμ : μ p₀ = 1 ∧ μ p₁ = 1 := ⟨by simp [μ, hp01.symm], by simp [μ, hp01]⟩
  refine ⟨μ, rfl, ?_, ?_, by decide⟩
  · rw [hsupp, Finset.sum_pair hp01, hμ.1, hμ.2]
    norm_num
  · rw [hsupp, Finset.sum_pair hp01, hμ.1, hμ.2,
      projectivePointMultiplicity_quadricConePoly_vertex_zero K,
      projectivePointMultiplicity_quadricConePoly_vertex_one K]
    norm_num

/-- Over every field $K$ (in arbitrary characteristic), $F = X_0^3 X_2^3 + X_1^3 X_3^3$ satisfies
$\mathrm{mult}_x(F) \le 3$ for every $x \in \mathbb{P}^3(K)$. -/
theorem projectivePointMultiplicity_sexticScrollPoly_le_three (x : ProjPts K 3) :
    projectivePointMultiplicity (sexticScrollPoly K) (sexticScrollPoly_isHomogeneous K) x ≤ 3 := by
  induction x using Projectivization.ind with
  | h v hv => exact Nat.sInf_le (homogeneousComponent_three_taylor_sexticScrollPoly_ne_zero hv)

/-- `sexticScrollPoly K` has ordinary scroll singularities on $\mathbb{P}^3(K)$. -/
theorem hasOrdinaryScrollSingularities_sexticScrollPoly : HasOrdinaryScrollSingularities
    (projectivePointMultiplicity (sexticScrollPoly K) (sexticScrollPoly_isHomogeneous K)) :=
  projectivePointMultiplicity_sexticScrollPoly_le_three K

/-- The sextic $F = X_0^3 X_2^3 + X_1^3 X_3^3$ on $\mathbb{P}^3_K$ is point-blowup canonical. -/
theorem isPointBlowupCanonical_sexticScrollPoly :
    IsPointBlowupCanonical (6 : ℚ) (fun x : ProjPts K 3 ↦
      (projectivePointMultiplicity (sexticScrollPoly K)
        (sexticScrollPoly_isHomogeneous K) x : ℚ)) :=
  (hasOrdinaryScrollSingularities_sexticScrollPoly K).isPointBlowupCanonical (d := 6) (by decide)

/-- The sextic $F = X_0^3 X_2^3 + X_1^3 X_3^3$ on $\mathbb{P}^3_K$ cannot have its degree lowered
below $6$ by any Noether–Fano curve-intersection relation. -/
theorem not_degree_lt_sexticScrollPoly {d' k : ℕ} {μ : ProjPts K 3 →₀ ℕ}
    (hcan : -4 * (k : ℤ) + 2 * (∑ p ∈ μ.support, (μ p : ℤ)) = -4)
    (hstrict : (k : ℤ) * ((6 : ℕ) : ℤ) - (∑ p ∈ μ.support, (μ p : ℤ) *
      (projectivePointMultiplicity (sexticScrollPoly K)
        (sexticScrollPoly_isHomogeneous K) p : ℤ)) = (d' : ℤ)) : ¬ d' < 6 :=
  not_degree_lt_of_hasOrdinaryScrollSingularities (by decide)
    (hasOrdinaryScrollSingularities_sexticScrollPoly K) hcan hstrict

/-- At $p_0 = [1 : 0 : 0 : 0] \in \mathbb{P}^3(K)$, $G = X_0^2 X_1^4 + X_2^6$ has exact algebraic
point multiplicity $4 > \frac{6}{2}$. -/
theorem projectivePointMultiplicity_sexticNonCanonicalPoly_vertex_zero :
    projectivePointMultiplicity (sexticNonCanonicalPoly K)
      (sexticNonCanonicalPoly_isHomogeneous K) (projectiveThreeVertex K 0) = 4 := by
  rw [projectiveThreeVertex_def, projectivePointMultiplicity_mk]
  let P4 : MvPoly K 3 := MvPolynomial.X 1 ^ 4
  let P5 : MvPoly K 3 := MvPolynomial.C 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4)
  have hP40 : P4 ≠ 0 := fun h ↦ by simpa [P4] using congrArg (eval ![0, 1, 0, 0]) h
  have hP5 : P5.IsHomogeneous 5 := ((isHomogeneous_X K (0 : Fin 4)).mul
    (isHomogeneous_X_pow (1 : Fin 4) 4)).C_mul 2
  refine vectorPointMultiplicity_eq_of_decomp (sexticNonCanonicalPoly_ne_zero K)
    (isHomogeneous_X_pow (1 : Fin 4) 4) hP40 (R := P5 + sexticNonCanonicalPoly K) ?_ fun r hr ↦ ?_
  · simp only [sexticNonCanonicalPoly_def, P5, map_add, map_mul, map_pow, MvPolynomial.taylor_X,
      Pi.single_eq_same, Pi.single_apply, Fin.reduceEq, ↓reduceIte, map_one, map_zero, add_zero,
      map_ofNat]
    ring
  · rw [map_add, homogeneousComponent_of_mem hP5,
      homogeneousComponent_of_mem (sexticNonCanonicalPoly_isHomogeneous K)]
    simp [show r ≠ 5 by omega, show r ≠ 6 by omega]

/-- $G = X_0^2 X_1^4 + X_2^6$ fails `HasOrdinaryScrollSingularities` on $\mathbb{P}^3(K)$. -/
theorem not_hasOrdinaryScrollSingularities_sexticNonCanonicalPoly :
    ¬ HasOrdinaryScrollSingularities
      (projectivePointMultiplicity (sexticNonCanonicalPoly K)
        (sexticNonCanonicalPoly_isHomogeneous K)) := fun h ↦ by
  have h0 := projectivePointMultiplicity_sexticNonCanonicalPoly_vertex_zero K ▸
    h (projectiveThreeVertex K 0)
  exact absurd h0 (by decide)

/-- $G = X_0^2 X_1^4 + X_2^6$ fails `IsPointBlowupCanonical` at $d = 6$ along $\mathbb{P}^3(K)$. -/
theorem not_isPointBlowupCanonical_sexticNonCanonicalPoly :
    ¬ IsPointBlowupCanonical (6 : ℚ) (fun x : ProjPts K 3 ↦ (projectivePointMultiplicity
      (sexticNonCanonicalPoly K) (sexticNonCanonicalPoly_isHomogeneous K) x : ℚ)) := by
  rw [isPointBlowupCanonical_iff_le_half]
  rintro ⟨-, h⟩
  have h0 := h (projectiveThreeVertex K 0)
  rw [projectivePointMultiplicity_sexticNonCanonicalPoly_vertex_zero K] at h0
  norm_num at h0

end ThreefoldFieldWitnesses

/-- Two coordinate vertices `projectiveThreeVertex K i` and `projectiveThreeVertex K j` coincide
if and only if `i = j`. -/
@[simp, grind =] theorem projectiveThreeVertex_inj {K : Type u} [Field K] {i j : Fin 4} :
    projectiveThreeVertex K i = projectiveThreeVertex K j ↔ i = j :=
  (projectiveThreeVertex_injective K).eq_iff

end NoetherFanoScrollObstruction

end PaperLib.AlgebraicGeometry.Birational

end
