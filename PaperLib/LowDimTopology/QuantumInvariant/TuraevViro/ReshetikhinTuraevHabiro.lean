/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.LowDimTopology.QuantumInvariant.QuantumSkeinTQFT
public import PaperLib.RingTheory.HabiroRing.NumberField

import Mathlib.Tactic
import TauCeti.QuantumGroups.QuantumInteger.Real

/-!
# Habiro Universal Colored Jones Series, $q$-Holonomicity, and Modular WRT Invariants

This module develops generalized Habiro series over $\mathcal{H}_A$, Habiro's universal invariant
of the figure-eight knot $4_1$ and its root-of-unity specialization to the colored Jones polynomial
and Kashaev's positive norm-square state sum, quantum Weyl $q$-holonomicity (`IsQHolonomic`) with a
cubic degree-growth obstruction, modular Witten–Reshetikhin–Turaev (`WRT`) invariants of $S^3$ and
$\Sigma_g \times S^1$ together with Turaev–Walker Deligne-double norm-square identities on
`CategoryTheory.ModularFusionRing`, and the exact $\mathrm{SU}(2)_r$ trigonometric closed form of
`QuantumSkein.turaevViroQuantumDimSq`.

## Main definitions

* `PaperLib.TuraevViro.habiroSeriesOfSeq`: coherent Habiro series $\sum_{k=0}^\infty f_k (q; q)_k$
  attached to an arbitrary sequence `f : ℕ → HabiroRing A`.
* `PaperLib.TuraevViro.rootUnit`: canonical unit structure on an `N`-th root of unity.
* `PaperLib.TuraevViro.figureEightColoredJones`, `PaperLib.TuraevViro.figureEightHabiroTerm`,
  `PaperLib.TuraevViro.figureEightHabiro`, `PaperLib.TuraevViro.kashaevStateSum`: colored Jones
  polynomial $J_N(4_1; q)$, Habiro's universal series $\widehat{J}_{4_1} \in \mathcal{H}_A$, and
  Kashaev's real state sum at roots of unity.
* `PaperLib.TuraevViro.laurentQUnit`, `PaperLib.TuraevViro.evalQuantumShift`,
  `PaperLib.TuraevViro.IsQHolonomic`: quantum Weyl shift evaluation and Garoufalidis–Lê
  $q$-holonomicity predicate on color-indexed Laurent-polynomial sequences.
* `PaperLib.TuraevViro.modularWrtS3`, `PaperLib.TuraevViro.modularWrtSurfaceTimesCircle`:
  modular Witten–Reshetikhin–Turaev invariants of $S^3$ and $\Sigma_g \times S^1$.

## Main results

* `PaperLib.TuraevViro.evalAtRoot_figureEightHabiro_eq_coloredJones`,
  `PaperLib.TuraevViro.evalAtRoot_figureEightHabiro_complex_norm_sq`,
  `PaperLib.TuraevViro.kashaevStateSum_one_le`,
  `PaperLib.TuraevViro.one_lt_kashaevStateSum_of_ne_one`: root-of-unity specialization of
  $\widehat{J}_{4_1}$ to $J_N(4_1; \zeta)$ and Kashaev's positive norm-square state sum.
* `PaperLib.TuraevViro.not_injective_habiro_augmentation_int`: non-injectivity of the augmentation
  $\varepsilon_{\mathbb{Z}} : \mathcal{H}_{\mathbb{Z}} \to \mathbb{Z}$.
* `PaperLib.TuraevViro.isQHolonomic_const`, `PaperLib.TuraevViro.isQHolonomic_geometric_T`,
  `PaperLib.TuraevViro.isQHolonomic_qInt`, `PaperLib.TuraevViro.not_isQHolonomic_cubic_T`:
  closure examples and cubic degree-growth obstruction for $q$-holonomicity.
* `PaperLib.TuraevViro.modularWrtS3_deligneDouble`,
  `PaperLib.TuraevViro.modularWrtSurfaceTimesCircle_zero`,
  `PaperLib.TuraevViro.modularWrtSurfaceTimesCircle_one`,
  `PaperLib.TuraevViro.modularWrtSurfaceTimesCircle_deligneDouble`,
  `PaperLib.TuraevViro.deligneDouble_sMatrix_diag`,
  `PaperLib.TuraevViro.deligneDouble_twist_diag`: Turaev–Walker Deligne-double norm-square
  identities.
* `PaperLib.TuraevViro.sum_sin_sq_pi_div`,
  `PaperLib.TuraevViro.turaevViroQuantumDimSq_eq_div_sin_sq`,
  `PaperLib.TuraevViro.turaevViroQuantumDimSq_ne_zero`: exact $\mathrm{SU}(2)_r$ sine-square
  orthogonality and squared global quantum dimension closed form.

## References

* K. Habiro, *A unified Witten–Reshetikhin–Turaev invariant for integral homology spheres*,
  Invent. Math. **171** (2008), no. 1, 1–81, DOI:10.1007/s00222-007-0071-0.
* G. Masbaum, *Skein-theoretical derivation of some formulas of Habiro*,
  Algebr. Geom. Topol. **3** (2003), 537–556, DOI:10.2140/agt.2003.3.537.
* R. M. Kashaev, *The hyperbolic volume of knots from the quantum dilogarithm*,
  Lett. Math. Phys. **39** (1997), no. 3, 269–275, DOI:10.1023/A:1007364912784.
* H. Murakami and J. Murakami, *The colored Jones polynomials and the simplicial volume of a knot*,
  Acta Math. **186** (2001), no. 1, 85–104, DOI:10.1007/BF02392716.
* S. Garoufalidis and T. T. Q. Lê, *The colored Jones function is $q$-holonomic*,
  Geom. Topol. **9** (2005), 1253–1293, DOI:10.2140/gt.2005.9.1253.
* N. Reshetikhin and V. G. Turaev, *Invariants of $3$-manifolds via link polynomials and quantum
  groups*, Invent. Math. **103** (1991), no. 1, 547–597, DOI:10.1007/BF01239527.
* V. G. Turaev and O. Ya. Viro, *State sum invariants of $3$-manifolds and quantum $6j$-symbols*,
  Topology **31** (1992), no. 4, 865–902, DOI:10.1016/0040-9383(92)90015-A.
* V. G. Turaev, *Quantum Invariants of Knots and $3$-Manifolds*, 2nd rev. ed., De Gruyter, 2010,
  DOI:10.1515/9783110221848.
-/

public section

noncomputable section

open scoped BigOperators Polynomial LaurentPolynomial
namespace PaperLib.TuraevViro

/-! ### 1. Generalized Habiro Series, Colored Jones of $4_1$, and Kashaev State Sum -/

section HabiroFigureEight

private def habiroSeriesLevel {A : Type*} [CommRing A] (f : ℕ → HabiroRing A)
    (n : ℕ) : HabiroRing.LevelQuotient A n :=
  ∑ k ∈ Finset.range n,
    HabiroRing.evalLevel A n (f k * QAnalogue.qPochhammer (HabiroRing.q A) (HabiroRing.q A) k)

private lemma transitionMap_habiroSeriesLevel {A : Type*} [CommRing A] (f : ℕ → HabiroRing A)
    {m n : ℕ} (h : m ≤ n) :
    HabiroRing.transitionMap A h (habiroSeriesLevel f n) = habiroSeriesLevel f m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [habiroSeriesLevel, habiroSeriesLevel, map_sum, Finset.sum_range_add]
  have htail : ∑ i ∈ Finset.range d,
      HabiroRing.transitionMap A h
        (HabiroRing.evalLevel A (m + d)
          (f (m + i) * QAnalogue.qPochhammer (HabiroRing.q A) (HabiroRing.q A) (m + i))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [HabiroRing.transitionMap_evalLevel, map_mul,
        HabiroRing.evalLevel_qPochhammer_eq_zero_of_le A (Nat.le_add_right m i), mul_zero]
  rw [htail, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ HabiroRing.transitionMap_evalLevel h _

/-- Coherent Habiro series $\sum_{k=0}^\infty f_k (q; q)_k \in \mathcal{H}_A$ attached to an
arbitrary coefficient sequence `f : ℕ → HabiroRing A` (allowing negative powers of `q`). -/
def habiroSeriesOfSeq {A : Type*} [CommRing A] (f : ℕ → HabiroRing A) : HabiroRing A :=
  ⟨habiroSeriesLevel f, fun _ _ h ↦ transitionMap_habiroSeriesLevel f h⟩

/-- Level-`n` projection of `habiroSeriesOfSeq f`. -/
@[simp, grind =]
theorem evalLevel_habiroSeriesOfSeq {A : Type*} [CommRing A] (f : ℕ → HabiroRing A) (n : ℕ) :
    HabiroRing.evalLevel A n (habiroSeriesOfSeq f) =
      ∑ k ∈ Finset.range n,
        HabiroRing.evalLevel A n
          (f k * QAnalogue.qPochhammer (HabiroRing.q A) (HabiroRing.q A) k) := by
  rw [HabiroRing.evalLevel_def]
  rfl

/-- On polynomial coefficient sequences, `habiroSeriesOfSeq` agrees with `HabiroRing.series`. -/
theorem habiroSeriesOfSeq_algebraMap_polynomial {A : Type*} [CommRing A] (c : ℕ → A[X]) :
    habiroSeriesOfSeq (fun k ↦ algebraMap A[X] (HabiroRing A) (c k)) = HabiroRing.series c := by
  ext n; rw [evalLevel_habiroSeriesOfSeq]
  exact (HabiroRing.evalLevel_series_eq_sum_of_le c (le_refl n)).symm

/-- Root-of-unity evaluation of `habiroSeriesOfSeq f` truncates to a finite sum of length `m`. -/
@[simp, grind =]
theorem evalAtRoot_habiroSeriesOfSeq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) (f : ℕ → HabiroRing A) :
    HabiroRing.evalAtRoot A hm hζ (habiroSeriesOfSeq f) =
      ∑ k ∈ Finset.range m,
        HabiroRing.evalAtRoot A hm hζ (f k) * QAnalogue.qPochhammer ζ ζ k := by
  let S : HabiroRing A :=
    ∑ k ∈ Finset.range m, f k * QAnalogue.qPochhammer (HabiroRing.q A) (HabiroRing.q A) k
  have hlev : HabiroRing.evalLevel A m (habiroSeriesOfSeq f) = HabiroRing.evalLevel A m S := by
    rw [evalLevel_habiroSeriesOfSeq, map_sum]
  have hev : HabiroRing.evalAtRoot A hm hζ (habiroSeriesOfSeq f) =
      HabiroRing.evalAtRoot A hm hζ S := by
    simp only [HabiroRing.evalAtRoot_def, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hlev]
  rw [hev, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, ← HabiroRing.algebraMap_polyQPochhammer,
    HabiroRing.evalAtRoot_algebraMap_polynomial, QAnalogue.aeval_polyQPochhammer]

/-- At an `m`-th root of unity `ζ`, `evalAtRoot A hm hζ (qInv A) * ζ = 1`. -/
@[simp, grind =]
theorem evalAtRoot_qInv_mul_self {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) :
    HabiroRing.evalAtRoot A hm hζ (HabiroRing.qInv A) * ζ = 1 := by
  have h := congrArg (HabiroRing.evalAtRoot A hm hζ) (HabiroRing.qInv_mul_q A)
  rwa [map_mul, map_one, HabiroRing.evalAtRoot_q] at h

/-- Explicit formula `evalAtRoot A hm hζ (qInv A) = ζ ^ (m - 1)` at an `m`-th root of unity. -/
theorem evalAtRoot_qInv_eq_pow {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) :
    HabiroRing.evalAtRoot A hm hζ (HabiroRing.qInv A) = ζ ^ (m - 1) := by
  have hpow : ζ * ζ ^ (m - 1) = 1 := by
    rw [← pow_succ', show m - 1 + 1 = m by omega, hζ]
  calc HabiroRing.evalAtRoot A hm hζ (HabiroRing.qInv A)
      = HabiroRing.evalAtRoot A hm hζ (HabiroRing.qInv A) * (ζ * ζ ^ (m - 1)) := by
        rw [hpow, mul_one]
    _ = (HabiroRing.evalAtRoot A hm hζ (HabiroRing.qInv A) * ζ) * ζ ^ (m - 1) := by ring
    _ = ζ ^ (m - 1) := by rw [evalAtRoot_qInv_mul_self, one_mul]

/-- Bundled unit structure on an `N`-th root of unity `ζ ∈ B` (`0 < N`, `ζ ^ N = 1`) with explicit
inverse `ζ ^ (N - 1)`. -/
@[expose]
def rootUnit {B : Type*} [CommRing B] {N : ℕ} (hN : 0 < N) {ζ : B} (hζ : ζ ^ N = 1) : Bˣ where
  val := ζ
  inv := ζ ^ (N - 1)
  val_inv := by rw [← pow_succ', show N - 1 + 1 = N by omega, hζ]
  inv_val := by rw [← pow_succ, show N - 1 + 1 = N by omega, hζ]

@[simp]
private lemma coe_rootUnit {B : Type*} [CommRing B] {N : ℕ} (hN : 0 < N) {ζ : B}
    (hζ : ζ ^ N = 1) : ((rootUnit hN hζ : Bˣ) : B) = ζ := rfl

@[simp]
private lemma coe_rootUnit_inv {B : Type*} [CommRing B] {N : ℕ} (hN : 0 < N) {ζ : B}
    (hζ : ζ ^ N = 1) : (((rootUnit hN hζ)⁻¹ : Bˣ) : B) = ζ ^ (N - 1) := rfl

/-- Normalized `N`-colored Jones polynomial $J_N(4_1; q) \in \mathbb{Z}[q^{\pm 1}]$ of the
figure-eight knot $4_1$:
$$J_N(4_1; q) = \sum_{k=0}^{N-1} \prod_{i=0}^{k-1} (q^N + q^{-N} - q^{i+1} - q^{-(i+1)}).$$ -/
@[expose]
def figureEightColoredJones (N : ℕ) : LaurentPolynomial ℤ :=
  ∑ k ∈ Finset.range N,
    ∏ i ∈ Finset.range k,
      (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
        LaurentPolynomial.T ((i : ℤ) + 1) - LaurentPolynomial.T (-((i : ℤ) + 1)))

/-- Boundary convention `figureEightColoredJones 0 = 0`. -/
@[simp, grind =]
theorem figureEightColoredJones_zero : figureEightColoredJones 0 = 0 := by
  simp [figureEightColoredJones]

/-- Unknot-color normalization `J_1(4_1; q) = 1`. -/
@[simp, grind =]
theorem figureEightColoredJones_one : figureEightColoredJones 1 = 1 := by
  simp [figureEightColoredJones]

/-- At `N = 2`, `figureEightColoredJones 2` recovers the ordinary Jones polynomial
$V_{4_1}(q) = q^2 - q + 1 - q^{-1} + q^{-2}$. -/
theorem figureEightColoredJones_two :
    figureEightColoredJones 2 =
      LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 -
        LaurentPolynomial.T (-1) + LaurentPolynomial.T (-2) := by
  rw [figureEightColoredJones, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.prod_range_zero, Finset.prod_range_one]
  norm_num
  rw [← LaurentPolynomial.T_zero]
  abel

/-- Amphicheiral mirror symmetry `invert (J_N(4_1; q)) = J_N(4_1; q)` for all `N : ℕ`. -/
@[simp]
theorem invert_figureEightColoredJones (N : ℕ) :
    LaurentPolynomial.invert (figureEightColoredJones N) = figureEightColoredJones N := by
  rw [figureEightColoredJones, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_sub, map_add, LaurentPolynomial.invert_T, neg_neg]
  abel

/-- Augmentation `J_N(4_1; 1) = 1` for every color `N ≥ 1`. -/
@[simp]
theorem evalOne_figureEightColoredJones {N : ℕ} (hN : 1 ≤ N) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) (figureEightColoredJones N) = 1 := by
  rw [figureEightColoredJones, show N = (N - 1) + 1 by omega, Finset.sum_range_succ', map_add,
    map_sum, Finset.prod_range_zero, map_one]
  have hzero : ∑ k ∈ Finset.range (N - 1),
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
        (∏ i ∈ Finset.range (k + 1),
          (LaurentPolynomial.T (((N - 1) + 1 : ℕ) : ℤ) +
            LaurentPolynomial.T (-(((N - 1) + 1 : ℕ) : ℤ)) -
            LaurentPolynomial.T ((i : ℤ) + 1) - LaurentPolynomial.T (-((i : ℤ) + 1)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Finset.prod_range_succ', map_mul]
      simp
  rw [hzero, zero_add]

/-- `k`-th Habiro coefficient $(-1)^k q^{-k(k+1)/2} (q; q)_k \in \mathcal{H}_A$ of the figure-eight
knot. -/
@[expose]
def figureEightHabiroTerm (A : Type*) [CommRing A] (k : ℕ) : HabiroRing A :=
  (-1 : HabiroRing A) ^ k * HabiroRing.qInv A ^ (k * (k + 1) / 2) *
    QAnalogue.qPochhammer (HabiroRing.q A) (HabiroRing.q A) k

/-- **Habiro's Universal Invariant of the Figure-Eight Knot**
$\widehat{J}_{4_1} = \sum_{k=0}^\infty (-1)^k q^{-k(k+1)/2} (q; q)_k^2 \in \mathcal{H}_A$. -/
@[expose]
def figureEightHabiro (A : Type*) [CommRing A] : HabiroRing A :=
  habiroSeriesOfSeq (figureEightHabiroTerm A)

/-- Augmentation $\varepsilon_A(\widehat{J}_{4_1}) = 1$ at $q = 1$. -/
@[simp, grind =]
theorem augmentation_figureEightHabiro (A : Type*) [CommRing A] :
    HabiroRing.augmentation A (figureEightHabiro A) = 1 := by
  rw [HabiroRing.augmentation_def, figureEightHabiro, evalAtRoot_habiroSeriesOfSeq,
    Finset.sum_range_one, figureEightHabiroTerm]
  simp

/-- The classical augmentation `HabiroRing.augmentation ℤ : HabiroRing ℤ →ₐ[ℤ] ℤ` at `q = 1`
is not injective (`kontsevichSeries ℤ ≠ 1` yet both augment to `1`). -/
theorem not_injective_habiro_augmentation_int :
    ¬ Function.Injective (HabiroRing.augmentation ℤ) := by
  intro hinj
  have heq : HabiroRing.augmentation ℤ (HabiroRing.kontsevichSeries ℤ) =
      HabiroRing.augmentation ℤ 1 := by
    rw [HabiroRing.augmentation_kontsevichSeries, map_one]
  have hk1 : HabiroRing.kontsevichSeries ℤ = algebraMap ℤ (HabiroRing ℤ) 1 := by
    rw [map_one]; exact hinj heq
  exact HabiroRing.kontsevichSeries_not_mem_range_algebraMap ⟨1, hk1.symm⟩

private lemma neg_inv_pow_mul_qPochhammer_sq {B : Type*} [CommRing B] (u : Bˣ) (k : ℕ) :
    (-1 : B) ^ k * ((u⁻¹ : Bˣ) : B) ^ (k * (k + 1) / 2) *
        QAnalogue.qPochhammer (u : B) (u : B) k ^ 2 =
      ∏ i ∈ Finset.range k,
        ((1 : B) - ((u ^ ((i : ℤ) + 1) : Bˣ) : B)) *
          ((1 : B) - ((u ^ (-((i : ℤ) + 1)) : Bˣ) : B)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      rw [show (m + 1) * (m + 1 + 1) = m * (m + 1) + (m + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by decide)]
    have hyx : ((u⁻¹ : Bˣ) : B) ^ (m + 1) * (u : B) ^ (m + 1) = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    have hfac : -(((u⁻¹ : Bˣ) : B) ^ (m + 1)) * (1 - (u : B) ^ (m + 1)) ^ 2 =
        (1 - (u : B) ^ (m + 1)) * (1 - ((u⁻¹ : Bˣ) : B) ^ (m + 1)) := by
      calc -(((u⁻¹ : Bˣ) : B) ^ (m + 1)) * (1 - (u : B) ^ (m + 1)) ^ 2
          = (1 - (u : B) ^ (m + 1)) *
              (((u⁻¹ : Bˣ) : B) ^ (m + 1) * (u : B) ^ (m + 1) - ((u⁻¹ : Bˣ) : B) ^ (m + 1)) := by
            ring
        _ = (1 - (u : B) ^ (m + 1)) * (1 - ((u⁻¹ : Bˣ) : B) ^ (m + 1)) := by rw [hyx]
    have hpos : ((u ^ ((m : ℤ) + 1) : Bˣ) : B) = (u : B) ^ (m + 1) := by
      rw [← Nat.cast_add_one, zpow_natCast, Units.val_pow_eq_pow_val]
    have hneg : ((u ^ (-((m : ℤ) + 1)) : Bˣ) : B) = ((u⁻¹ : Bˣ) : B) ^ (m + 1) := by
      rw [← Nat.cast_add_one, zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [htri, pow_succ (-1 : B), pow_add (((u⁻¹ : Bˣ) : B)), QAnalogue.qPochhammer_succ_right,
      ← pow_succ' (u : B) m, mul_pow,
      show (-1 : B) ^ m * -1 * (((u⁻¹ : Bˣ) : B) ^ (m * (m + 1) / 2) *
          ((u⁻¹ : Bˣ) : B) ^ (m + 1)) *
          (QAnalogue.qPochhammer (u : B) (u : B) m ^ 2 * (1 - (u : B) ^ (m + 1)) ^ 2) =
        ((-1 : B) ^ m * ((u⁻¹ : Bˣ) : B) ^ (m * (m + 1) / 2) *
          QAnalogue.qPochhammer (u : B) (u : B) m ^ 2) *
          (-(((u⁻¹ : Bˣ) : B) ^ (m + 1)) * (1 - (u : B) ^ (m + 1)) ^ 2) by ring,
      ih, hfac, Finset.prod_range_succ, hpos, hneg]

/-- **Habiro Root-of-Unity Specialization for $4_1$**: over every commutative ring `B`, evaluating
`figureEightHabiro ℤ` at any `N`-th root of unity `ζ ∈ B` (`N ≥ 1`, `ζ ^ N = 1`) agrees with
evaluating `figureEightColoredJones N` at `rootUnit hN hζ`. -/
theorem evalAtRoot_figureEightHabiro_eq_coloredJones {B : Type*} [CommRing B]
    {N : ℕ} (hN : 0 < N) {ζ : B} (hζ : ζ ^ N = 1) :
    HabiroRing.evalAtRoot ℤ hN hζ (figureEightHabiro ℤ) =
      LaurentPolynomial.eval₂ (Int.castRingHom B) (rootUnit hN hζ) (figureEightColoredJones N) := by
  let u : Bˣ := rootUnit hN hζ
  change HabiroRing.evalAtRoot ℤ hN hζ (figureEightHabiro ℤ) =
    LaurentPolynomial.eval₂ (Int.castRingHom B) u (figureEightColoredJones N)
  have hqinv : HabiroRing.evalAtRoot ℤ hN hζ (HabiroRing.qInv ℤ) = ((u⁻¹ : Bˣ) : B) :=
    evalAtRoot_qInv_eq_pow hN hζ
  have huN : (u ^ (N : ℤ) : Bˣ) = 1 := by
    rw [zpow_natCast]; exact Units.ext (by simp [u, hζ])
  have huN_neg : (u ^ (-(N : ℤ)) : Bˣ) = 1 := by rw [zpow_neg, huN, inv_one]
  rw [figureEightHabiro, evalAtRoot_habiroSeriesOfSeq, figureEightColoredJones, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [figureEightHabiroTerm, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hqinv,
    ← HabiroRing.algebraMap_polyQPochhammer, HabiroRing.evalAtRoot_algebraMap_polynomial,
    QAnalogue.aeval_polyQPochhammer, show ζ = (u : B) from rfl,
    mul_assoc _ (QAnalogue.qPochhammer (u : B) (u : B) k), ← sq,
    neg_inv_pow_mul_qPochhammer_sq u k, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_sub, map_add, LaurentPolynomial.eval₂_T]
  have hprod1 : ((u ^ ((i : ℤ) + 1) : Bˣ) : B) * ((u ^ (-((i : ℤ) + 1)) : Bˣ) : B) = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [huN, huN_neg, Units.val_one]
  linear_combination hprod1

/-- Kashaev's real state sum $\langle 4_1 \rangle_{\zeta, N} = \sum_{k=0}^{N-1}
\prod_{i=0}^{k-1} \|1 - \zeta^{i+1}\|^2 \in \mathbb{R}$. -/
@[expose]
def kashaevStateSum (N : ℕ) (ζ : ℂ) : ℝ :=
  ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k, ‖1 - ζ ^ (i + 1)‖ ^ 2

/-- **Kashaev Unit-Circle Norm-Square Formula for $4_1$**: at any complex `N`-th root of unity
`ζ ∈ ℂ` (`N ≥ 1`, `ζ ^ N = 1`), `evalAtRoot ℤ hN hζ (figureEightHabiro ℤ)` equals the real positive
state sum `kashaevStateSum N ζ`. -/
theorem evalAtRoot_figureEightHabiro_complex_norm_sq {N : ℕ} (hN : 0 < N)
    {ζ : ℂ} (hζ : ζ ^ N = 1) :
    HabiroRing.evalAtRoot ℤ hN hζ (figureEightHabiro ℤ) = (kashaevStateSum N ζ : ℂ) := by
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζ hN
  let u : ℂˣ := rootUnit hN hζ
  have hu_inv : ((u⁻¹ : ℂˣ) : ℂ) = starRingEnd ℂ ζ := by
    apply u.isUnit.mul_left_cancel
    have h1 : (u : ℂ) * ((u⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv u
    have h2 : (u : ℂ) * starRingEnd ℂ ζ = 1 := by
      change ζ * starRingEnd ℂ ζ = 1
      rw [Complex.mul_conj', hnorm]; norm_num
    exact h1.trans h2.symm
  rw [evalAtRoot_figureEightHabiro_eq_coloredJones hN hζ, figureEightColoredJones, map_sum,
    kashaevStateSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_sub, map_add, LaurentPolynomial.eval₂_T]
  have huN : (u ^ (N : ℤ) : ℂˣ) = 1 := by
    rw [zpow_natCast]; exact Units.ext (by simp [u, hζ])
  have huN_neg : (u ^ (-(N : ℤ)) : ℂˣ) = 1 := by rw [zpow_neg, huN, inv_one]
  have hp : ((u ^ ((i : ℤ) + 1) : ℂˣ) : ℂ) = ζ ^ (i + 1) := by
    rw [← Nat.cast_add_one, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  have hm : ((u ^ (-((i : ℤ) + 1)) : ℂˣ) : ℂ) = starRingEnd ℂ (ζ ^ (i + 1)) := by
    rw [← Nat.cast_add_one, zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val, hu_inv,
      map_pow]
  rw [show rootUnit hN hζ = u from rfl, huN, huN_neg, Units.val_one, hp, hm]
  have hconj : (1 - ζ ^ (i + 1)) * (1 - starRingEnd ℂ (ζ ^ (i + 1))) =
      ((‖1 - ζ ^ (i + 1)‖ ^ 2 : ℝ) : ℂ) := by
    have hc := Complex.mul_conj' (1 - ζ ^ (i + 1))
    rwa [map_sub, map_one, ← Complex.ofReal_pow] at hc
  have h1 : ζ ^ (i + 1) * (starRingEnd ℂ) (ζ ^ (i + 1)) = 1 := by
    rw [Complex.mul_conj', norm_pow, hnorm]; norm_num
  linear_combination hconj - h1

/-- Nontriviality lower bound `1 ≤ kashaevStateSum N ζ` for every `N ≥ 1` and `ζ : ℂ`. -/
theorem kashaevStateSum_one_le {N : ℕ} (hN : 1 ≤ N) (ζ : ℂ) :
    1 ≤ kashaevStateSum N ζ := by
  rw [kashaevStateSum, show N = (N - 1) + 1 by omega, Finset.sum_range_succ',
    Finset.prod_range_zero]
  have hnn : 0 ≤ ∑ k ∈ Finset.range (N - 1), ∏ i ∈ Finset.range (k + 1), ‖1 - ζ ^ (i + 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Strict lower bound `1 < kashaevStateSum N ζ` whenever `2 ≤ N` and `ζ ≠ 1`. -/
theorem one_lt_kashaevStateSum_of_ne_one {N : ℕ} (hN : 2 ≤ N) {ζ : ℂ} (hζ1 : ζ ≠ 1) :
    1 < kashaevStateSum N ζ := by
  rw [kashaevStateSum, show N = (N - 2) + 2 by omega, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.prod_range_zero, Finset.prod_range_one, pow_one]
  have hpos : 0 < ‖1 - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hζ1.symm))
  have hnn : 0 ≤ ∑ k ∈ Finset.range (N - 2),
      ∏ i ∈ Finset.range (k + 2), ‖1 - ζ ^ (i + 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end HabiroFigureEight

/-! ### 2. Quantum Weyl $q$-Holonomicity and Cubic Degree-Growth Obstruction -/

section QHolonomic

/-- Canonical unit `q = T 1` in `LaurentPolynomial ℤ`. -/
@[expose]
def laurentQUnit : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

/-- Integer powers of `laurentQUnit` coerce to `LaurentPolynomial.T m`. -/
@[simp, grind =]
theorem coe_laurentQUnit_zpow (m : ℤ) :
    ((laurentQUnit ^ m : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, show (laurentQUnit : LaurentPolynomial ℤ) =
      LaurentPolynomial.T 1 from rfl, ← LaurentPolynomial.T_add]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, show ((laurentQUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) from rfl, ← LaurentPolynomial.T_add,
      sub_eq_add_neg]

/-- Evaluation of a quantum Weyl operator coefficient `c(q, Q) ∈ (ℤ[q±1])[Q±1]` at `Q = q^N`. -/
@[expose]
def evalQuantumShift (N : ℕ) (c : LaurentPolynomial (LaurentPolynomial ℤ)) :
    LaurentPolynomial ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (laurentQUnit ^ N) c

/-- **Garoufalidis–Lê $q$-Holonomicity Predicate**: a color-indexed sequence
`f : ℕ → LaurentPolynomial ℤ` is *$q$-holonomic* if it satisfies a nontrivial linear recurrence
$\sum_{k=0}^r c_k(q, q^N) f(N + k) = 0$ for all `N ≥ 1`. -/
@[expose]
def IsQHolonomic (f : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ (r : ℕ) (c : Fin (r + 1) → LaurentPolynomial (LaurentPolynomial ℤ)),
    (∃ k : Fin (r + 1), c k ≠ 0) ∧
    ∀ N : ℕ, 1 ≤ N → ∑ k : Fin (r + 1), evalQuantumShift N (c k) * f (N + k.val) = 0

/-- Every constant sequence `N ↦ p` is $q$-holonomic. -/
theorem isQHolonomic_const (p : LaurentPolynomial ℤ) : IsQHolonomic (fun _ ↦ p) := by
  refine ⟨1, ![-1, 1], ⟨1, by simp⟩, fun N _ ↦ ?_⟩
  rw [Fin.sum_univ_two]
  simp [evalQuantumShift]

/-- Every geometric Laurent-monomial sequence `N ↦ T (a * N + b)` is $q$-holonomic. -/
theorem isQHolonomic_geometric_T (a b : ℤ) :
    IsQHolonomic (fun N ↦ LaurentPolynomial.T (a * (N : ℤ) + b)) := by
  let ca : LaurentPolynomial (LaurentPolynomial ℤ) :=
    -LaurentPolynomial.C (LaurentPolynomial.T a : LaurentPolynomial ℤ)
  refine ⟨1, ![ca, 1], ⟨1, by simp⟩, fun N _ ↦ ?_⟩
  rw [Fin.sum_univ_two]
  change evalQuantumShift N ca * LaurentPolynomial.T (a * (N : ℤ) + b) +
    evalQuantumShift N 1 * LaurentPolynomial.T (a * ((N + 1 : ℕ) : ℤ) + b) = 0
  dsimp only [ca]
  rw [evalQuantumShift, evalQuantumShift, map_neg, LaurentPolynomial.eval₂_C, RingHom.id_apply,
    map_one, one_mul, neg_mul, ← LaurentPolynomial.T_add,
    show a + (a * (N : ℤ) + b) = a * ((N + 1 : ℕ) : ℤ) + b by push_cast; ring, neg_add_cancel]

/-- The $q$-integer sequence `N ↦ [N]_q` is $q$-holonomic via
`q [N]_q - (1 + q) [N + 1]_q + [N + 2]_q = 0`. -/
theorem isQHolonomic_qInt :
    IsQHolonomic (fun N ↦ QAnalogue.qInt (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) N) := by
  let q : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  refine ⟨2, ![LaurentPolynomial.C q, -LaurentPolynomial.C (1 + q), 1], ⟨2, by simp⟩,
    fun N _ ↦ ?_⟩
  rw [Fin.sum_univ_three]
  change evalQuantumShift N (LaurentPolynomial.C q) * QAnalogue.qInt q N +
    evalQuantumShift N (-LaurentPolynomial.C (1 + q)) * QAnalogue.qInt q (N + 1) +
    evalQuantumShift N 1 * QAnalogue.qInt q (N + 2) = 0
  rw [evalQuantumShift, evalQuantumShift, evalQuantumShift, map_neg, LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_C, RingHom.id_apply, RingHom.id_apply, map_one, one_mul,
    show N + 2 = N + 1 + 1 from rfl, QAnalogue.qInt_succ q (N + 1), pow_succ' q N,
    QAnalogue.qInt_succ q N]
  ring

private lemma coeff_mul_T (g : LaurentPolynomial ℤ) (d m : ℤ) :
    (g * LaurentPolynomial.T m).coeff (d + m) = g.coeff d := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | C_mul_T n a =>
    rw [LaurentPolynomial.mul_T_assoc, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single]
    by_cases h : n = d <;> simp [h]

private lemma eq_sum_coeff_support {R : Type*} [Semiring R] (p : LaurentPolynomial R) :
    p = ∑ b ∈ p.coeff.support, LaurentPolynomial.C (p.coeff b) * LaurentPolynomial.T b := by
  ext a
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_apply', Finset.sum_eq_single a, Finsupp.single_eq_same]
  · intro b _ hb; exact Finsupp.single_eq_of_ne' hb
  · intro ha; rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp ha]

private lemma evalQuantumShift_eq_sum (N : ℕ) (p : LaurentPolynomial (LaurentPolynomial ℤ)) :
    evalQuantumShift N p =
      ∑ b ∈ p.coeff.support, p.coeff b * LaurentPolynomial.T (b * (N : ℤ)) := by
  conv_lhs => rw [eq_sum_coeff_support p]
  rw [evalQuantumShift, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]
  congr 1
  rw [← zpow_natCast laurentQUnit N, ← zpow_mul, coe_laurentQUnit_zpow]
  congr 1; ring

private lemma evalQuantumShift_support_upper {N : ℕ}
    (p : LaurentPolynomial (LaurentPolynomial ℤ)) {d : ℤ}
    (hd : (evalQuantumShift N p).coeff d ≠ 0) :
    ∃ b ∈ p.coeff.support, d - b * (N : ℤ) ∈ (p.coeff b).coeff.support := by
  rw [evalQuantumShift_eq_sum] at hd
  have hex : ∃ b ∈ p.coeff.support,
      (p.coeff b * LaurentPolynomial.T (b * (N : ℤ))).coeff d ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, Classical.not_not] at hall
    apply hd
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    exact Finset.sum_eq_zero hall
  rcases hex with ⟨b, hb, hbd⟩
  refine ⟨b, hb, Finsupp.mem_support_iff.mpr ?_⟩
  have heq := coeff_mul_T (p.coeff b) (d - b * (N : ℤ)) (b * (N : ℤ))
  rw [sub_add_cancel] at heq
  rwa [← heq]

private lemma coeff_ne_zero_of_ne_zero {R : Type*} [Semiring R] {p : LaurentPolynomial R}
    (hp : p ≠ 0) : p.coeff ≠ 0 := fun hc ↦ hp (by ext a; simp [hc])

private lemma evalQuantumShift_lead_coeff {p : LaurentPolynomial (LaurentPolynomial ℤ)}
    (hp : p ≠ 0) :
    ∃ (a₀ b₀ : ℤ) (M : ℕ),
      ∀ N : ℕ, M ≤ N →
        (evalQuantumShift N p).coeff (a₀ + b₀ * (N : ℤ)) ≠ 0 ∧
        ∀ d : ℤ, (evalQuantumShift N p).coeff d ≠ 0 → d ≤ a₀ + b₀ * (N : ℤ) := by
  have hsupp : p.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (coeff_ne_zero_of_ne_zero hp)
  let b₀ : ℤ := p.coeff.support.max' hsupp
  have hb₀_mem : b₀ ∈ p.coeff.support := Finset.max'_mem p.coeff.support hsupp
  have hpb₀ : p.coeff b₀ ≠ 0 := Finsupp.mem_support_iff.mp hb₀_mem
  have hsupp_a : (p.coeff b₀).coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (coeff_ne_zero_of_ne_zero hpb₀)
  let a₀ : ℤ := (p.coeff b₀).coeff.support.max' hsupp_a
  have ha₀_mem : a₀ ∈ (p.coeff b₀).coeff.support := Finset.max'_mem _ hsupp_a
  let A : ℕ := 1 + ∑ b ∈ p.coeff.support, ∑ a ∈ (p.coeff b).coeff.support, a.natAbs
  have habs_le : ∀ b ∈ p.coeff.support, ∀ a ∈ (p.coeff b).coeff.support, |a| ≤ (A : ℤ) :=
    fun b hb a ha ↦ by
      have h1 : a.natAbs ≤ ∑ x ∈ (p.coeff b).coeff.support, x.natAbs :=
        Finset.single_le_sum (f := fun x ↦ x.natAbs) (fun _ _ ↦ Nat.zero_le _) ha
      have h2 : (∑ x ∈ (p.coeff b).coeff.support, x.natAbs) ≤
          ∑ y ∈ p.coeff.support, ∑ x ∈ (p.coeff y).coeff.support, x.natAbs :=
        Finset.single_le_sum
          (f := fun y ↦ ∑ x ∈ (p.coeff y).coeff.support, x.natAbs)
          (fun _ _ ↦ Nat.zero_le _) hb
      have h3 : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
      dsimp [A]; omega
  refine ⟨a₀, b₀, 2 * A + 1, fun N hNM ↦ ⟨?_, ?_⟩⟩
  · rw [evalQuantumShift_eq_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    have hother : ∀ b ∈ p.coeff.support, b ≠ b₀ →
        (p.coeff b * LaurentPolynomial.T (b * (N : ℤ))).coeff (a₀ + b₀ * (N : ℤ)) = 0 :=
      fun b hb hne ↦ by
        have hble : b ≤ b₀ - 1 := by
          have := Finset.le_max' p.coeff.support b hb; omega
        have hshift := coeff_mul_T (p.coeff b) (a₀ + (b₀ - b) * (N : ℤ)) (b * (N : ℤ))
        rw [show a₀ + (b₀ - b) * (N : ℤ) + b * (N : ℤ) = a₀ + b₀ * (N : ℤ) by ring] at hshift
        rw [hshift]
        by_contra hmem
        have habs := habs_le b hb _ (Finsupp.mem_support_iff.mpr hmem)
        have ha0_abs := habs_le b₀ hb₀_mem a₀ ha₀_mem
        rw [abs_le] at habs ha0_abs
        have hNge : (2 * (A : ℤ) + 1) ≤ (N : ℤ) := by exact_mod_cast hNM
        nlinarith [mul_le_mul_of_nonneg_left hNge (by omega : 0 ≤ b₀ - b)]
    rw [Finset.sum_eq_single b₀ hother (fun hnot ↦ absurd hb₀_mem hnot),
      coeff_mul_T (p.coeff b₀) a₀ (b₀ * (N : ℤ))]
    exact Finsupp.mem_support_iff.mp ha₀_mem
  · intro d hd
    obtain ⟨b, hb, hda⟩ := evalQuantumShift_support_upper p hd
    by_cases hbb : b = b₀
    · subst hbb
      have hale : d - b₀ * (N : ℤ) ≤ a₀ := Finset.le_max' _ _ hda
      linarith
    · have hble : b ≤ b₀ - 1 := by
        have := Finset.le_max' p.coeff.support b hb; omega
      have habs := habs_le b hb _ hda
      have ha0_abs := habs_le b₀ hb₀_mem a₀ ha₀_mem
      rw [abs_le] at habs ha0_abs
      have hNge : (2 * (A : ℤ) + 1) ≤ (N : ℤ) := by exact_mod_cast hNM
      nlinarith [mul_le_mul_of_nonneg_left hNge (by omega : 0 ≤ b₀ - b)]

/-- **Sharpness of `IsQHolonomic`**: the super-quadratic Laurent-monomial sequence
`N ↦ T (N ^ 3)` is *not* $q$-holonomic. -/
theorem not_isQHolonomic_cubic_T :
    ¬ IsQHolonomic (fun N ↦ LaurentPolynomial.T ((N : ℤ) ^ 3)) := by
  rintro ⟨r, c, ⟨k_wit, hk_wit⟩, hrec⟩
  classical
  let S : Finset (Fin (r + 1)) := Finset.univ.filter fun k ↦ c k ≠ 0
  have hSne : S.Nonempty := ⟨k_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_wit⟩⟩
  let k₀ : Fin (r + 1) := S.max' hSne
  have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hSne
  have hck₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  obtain ⟨a₀, b₀, M₀, hlead⟩ := evalQuantumShift_lead_coeff hck₀
  let B : ℕ := 1 + a₀.natAbs + b₀.natAbs +
    ∑ k : Fin (r + 1),
      ∑ b ∈ (c k).coeff.support, (b.natAbs + ∑ a ∈ ((c k).coeff b).coeff.support, a.natAbs)
  let N : ℕ := max M₀ (2 * B + 4) + 1
  have hNM₀ : M₀ ≤ N := by dsimp [N]; omega
  have hNB : 2 * B + 4 < N := by dsimp [N]; omega
  obtain ⟨hnz₀, _⟩ := hlead N hNM₀
  let D : ℤ := (a₀ + b₀ * (N : ℤ)) + ((N + k₀.val : ℕ) : ℤ) ^ 3
  have hsum0 := congrArg (fun f : LaurentPolynomial ℤ ↦ f.coeff D) (hrec N (by omega))
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hsum0
  have hother : ∀ k ∈ (Finset.univ : Finset (Fin (r + 1))), k ≠ k₀ →
      (evalQuantumShift N (c k) * LaurentPolynomial.T (((N + k.val : ℕ) : ℤ) ^ 3)).coeff D = 0 := by
    intro k _ hkne
    by_cases hck : c k = 0
    · simp [hck, evalQuantumShift]
    · have hk_lt : k < k₀ := lt_of_le_of_ne
        (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩)) hkne
      have hshift := coeff_mul_T (evalQuantumShift N (c k))
        (D - ((N + k.val : ℕ) : ℤ) ^ 3) (((N + k.val : ℕ) : ℤ) ^ 3)
      rw [sub_add_cancel] at hshift
      rw [hshift]
      by_contra hmem
      obtain ⟨b, hb, hda⟩ := evalQuantumShift_support_upper (c k) hmem
      have hb_le : b.natAbs ≤ B := by
        have h1 : b.natAbs ≤ b.natAbs + ∑ a ∈ ((c k).coeff b).coeff.support, a.natAbs :=
          Nat.le_add_right _ _
        have h2 : b.natAbs + (∑ a ∈ ((c k).coeff b).coeff.support, a.natAbs) ≤
            ∑ y ∈ (c k).coeff.support, (y.natAbs + ∑ a ∈ ((c k).coeff y).coeff.support, a.natAbs) :=
          Finset.single_le_sum
            (f := fun y ↦ y.natAbs + ∑ a ∈ ((c k).coeff y).coeff.support, a.natAbs)
            (fun _ _ ↦ Nat.zero_le _) hb
        have h3 : (∑ y ∈ (c k).coeff.support,
              (y.natAbs + ∑ a ∈ ((c k).coeff y).coeff.support, a.natAbs)) ≤
            ∑ j : Fin (r + 1), ∑ y ∈ (c j).coeff.support,
              (y.natAbs + ∑ a ∈ ((c j).coeff y).coeff.support, a.natAbs) :=
          Finset.single_le_sum
            (f := fun j ↦ ∑ y ∈ (c j).coeff.support,
              (y.natAbs + ∑ a ∈ ((c j).coeff y).coeff.support, a.natAbs))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        dsimp [B]; omega
      have ha_le : (D - ((N + k.val : ℕ) : ℤ) ^ 3 - b * (N : ℤ)).natAbs ≤ B := by
        have h1 : (D - ((N + k.val : ℕ) : ℤ) ^ 3 - b * (N : ℤ)).natAbs ≤
            ∑ a ∈ ((c k).coeff b).coeff.support, a.natAbs :=
          Finset.single_le_sum (f := fun a ↦ a.natAbs) (fun _ _ ↦ Nat.zero_le _) hda
        have h2 : (∑ a ∈ ((c k).coeff b).coeff.support, a.natAbs) ≤
            b.natAbs + ∑ a ∈ ((c k).coeff b).coeff.support, a.natAbs := Nat.le_add_left _ _
        have h3 : b.natAbs + (∑ a ∈ ((c k).coeff b).coeff.support, a.natAbs) ≤
            ∑ y ∈ (c k).coeff.support, (y.natAbs + ∑ a ∈ ((c k).coeff y).coeff.support, a.natAbs) :=
          Finset.single_le_sum
            (f := fun y ↦ y.natAbs + ∑ a ∈ ((c k).coeff y).coeff.support, a.natAbs)
            (fun _ _ ↦ Nat.zero_le _) hb
        have h4 : (∑ y ∈ (c k).coeff.support,
              (y.natAbs + ∑ a ∈ ((c k).coeff y).coeff.support, a.natAbs)) ≤
            ∑ j : Fin (r + 1), ∑ y ∈ (c j).coeff.support,
              (y.natAbs + ∑ a ∈ ((c j).coeff y).coeff.support, a.natAbs) :=
          Finset.single_le_sum
            (f := fun j ↦ ∑ y ∈ (c j).coeff.support,
              (y.natAbs + ∑ a ∈ ((c j).coeff y).coeff.support, a.natAbs))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 (Nat.le_add_left _ _))))
      have ha0_le : -((B : ℤ)) ≤ a₀ := by
        have : a₀.natAbs ≤ B := by dsimp only [B]; omega
        have : |a₀| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast this
        exact (abs_le.mp this).1
      have hb0_le : -((B : ℤ)) ≤ b₀ := by
        have : b₀.natAbs ≤ B := by dsimp only [B]; omega
        have : |b₀| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast this
        exact (abs_le.mp this).1
      have hb_int : b ≤ (B : ℤ) := by
        have : |b| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hb_le
        exact (abs_le.mp this).2
      have ha_int : D - ((N + k.val : ℕ) : ℤ) ^ 3 - b * (N : ℤ) ≤ (B : ℤ) := by
        have : |D - ((N + k.val : ℕ) : ℤ) ^ 3 - b * (N : ℤ)| ≤ (B : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast ha_le
        exact (abs_le.mp this).2
      have hk_le : ((N + k.val : ℕ) : ℤ) + 1 ≤ ((N + k₀.val : ℕ) : ℤ) := by
        have : k.val + 1 ≤ k₀.val := hk_lt
        omega
      have hcube : 3 * (N : ℤ) ^ 2 ≤
          ((N + k₀.val : ℕ) : ℤ) ^ 3 - ((N + k.val : ℕ) : ℤ) ^ 3 := by
        let u₁ : ℤ := ((N + k.val : ℕ) : ℤ)
        let u₂ : ℤ := ((N + k₀.val : ℕ) : ℤ)
        have huN : (N : ℤ) ≤ u₁ := by dsimp only [u₁]; omega
        have hu12 : u₁ + 1 ≤ u₂ := hk_le
        have hu_pow3 : (u₁ + 1) ^ 3 ≤ u₂ ^ 3 := pow_le_pow_left₀ (by omega) hu12 3
        have hu_pow2 : (N : ℤ) ^ 2 ≤ u₁ ^ 2 := pow_le_pow_left₀ (by omega) huN 2
        change 3 * (N : ℤ) ^ 2 ≤ u₂ ^ 3 - u₁ ^ 3
        linarith [show (u₁ + 1) ^ 3 - u₁ ^ 3 = 3 * u₁ ^ 2 + 3 * u₁ + 1 by ring]
      have hNB_int : 2 * (B : ℤ) + 4 < (N : ℤ) := by exact_mod_cast hNB
      have hNpos : (0 : ℤ) ≤ (N : ℤ) := by omega
      have hBpos : (0 : ℤ) ≤ (B : ℤ) := by omega
      change a₀ + b₀ * (N : ℤ) + ((N + k₀.val : ℕ) : ℤ) ^ 3 -
        ((N + k.val : ℕ) : ℤ) ^ 3 - b * (N : ℤ) ≤ (B : ℤ) at ha_int
      nlinarith [mul_le_mul_of_nonneg_right hb0_le hNpos,
        mul_le_mul_of_nonneg_right hb_int hNpos,
        mul_le_mul_of_nonneg_right hNB_int.le hNpos, hBpos]
  rw [Finset.sum_eq_single k₀ hother (fun hnot ↦ absurd (Finset.mem_univ k₀) hnot)] at hsum0
  have hmain := coeff_mul_T (evalQuantumShift N (c k₀))
    (a₀ + b₀ * (N : ℤ)) (((N + k₀.val : ℕ) : ℤ) ^ 3)
  exact hnz₀ (hmain.symm.trans hsum0)

end QHolonomic

/-! ### 3. Modular WRT Invariants and Turaev–Walker Deligne-Double Norm-Square Identities -/

section ModularDeligneDouble

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Anomaly-free modulus $\mathcal{D}(M)^{-1/2}$ of the Witten–Reshetikhin–Turaev $3$-sphere
invariant associated with a modular Verlinde fusion ring `M`. -/
@[expose]
def modularWrtS3 (M : CategoryTheory.ModularFusionRing I) : ℝ :=
  (Real.sqrt M.globalDim)⁻¹

/-- Strict positivity of `modularWrtS3 M`. -/
theorem modularWrtS3_pos (M : CategoryTheory.ModularFusionRing I) : 0 < modularWrtS3 M :=
  inv_pos.mpr (Real.sqrt_pos.mpr M.globalDim_pos)

/-- Squaring `modularWrtS3 M` yields `M.globalDim⁻¹`. -/
@[simp, grind =]
theorem sq_modularWrtS3 (M : CategoryTheory.ModularFusionRing I) :
    modularWrtS3 M ^ 2 = M.globalDim⁻¹ := by
  rw [modularWrtS3, inv_pow, Real.sq_sqrt M.globalDim_pos.le]

/-- **Turaev–Walker $S^3$ Norm-Square Identity**: the $S^3$ invariant of the Deligne quantum double
`M.deligneProd M.rev` equals `(modularWrtS3 M) ^ 2 = M.globalDim⁻¹`. -/
@[simp, grind =]
theorem modularWrtS3_deligneDouble (M : CategoryTheory.ModularFusionRing I) :
    modularWrtS3 (M.deligneProd M.rev) = modularWrtS3 M ^ 2 := by
  rw [modularWrtS3, CategoryTheory.ModularFusionRing.deligneProd_globalDim,
    CategoryTheory.ModularFusionRing.rev_globalDim, ← sq, Real.sqrt_sq M.globalDim_pos.le,
    sq_modularWrtS3]

/-- Verlinde state-sum invariant $\mathrm{WRT}_M(\Sigma_g \times S^1) = \sum_{i \in I}
(d_i / \sqrt{\mathcal{D}(M)})^{2 - 2g}$ of a genus-`g` surface times $S^1$. -/
@[expose]
def modularWrtSurfaceTimesCircle (M : CategoryTheory.ModularFusionRing I) (g : ℕ) : ℝ :=
  ∑ i : I, (M.qdim i / Real.sqrt M.globalDim) ^ (2 - 2 * (g : ℤ))

/-- At genus `g = 0` ($S^2 \times S^1$), `modularWrtSurfaceTimesCircle M 0 = 1`. -/
@[simp, grind =]
theorem modularWrtSurfaceTimesCircle_zero (M : CategoryTheory.ModularFusionRing I) :
    modularWrtSurfaceTimesCircle M 0 = 1 := by
  rw [modularWrtSurfaceTimesCircle, show (2 : ℤ) - 2 * ((0 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by norm_num]
  simp only [zpow_natCast, div_pow, Real.sq_sqrt M.globalDim_pos.le, ← Finset.sum_div,
    ← M.globalDim_def]
  exact div_self M.globalDim_ne_zero

/-- At genus `g = 1` ($T^3 = T^2 \times S^1$), `modularWrtSurfaceTimesCircle M 1 = |I|`. -/
@[simp, grind =]
theorem modularWrtSurfaceTimesCircle_one (M : CategoryTheory.ModularFusionRing I) :
    modularWrtSurfaceTimesCircle M 1 = (Fintype.card I : ℝ) := by
  rw [modularWrtSurfaceTimesCircle, show (2 : ℤ) - 2 * ((1 : ℕ) : ℤ) = 0 by norm_num]
  simp

/-- **Turaev–Walker $\Sigma_g \times S^1$ Norm-Square Theorem**: on the Deligne quantum double
`M.deligneProd M.rev`, the $\Sigma_g \times S^1$ invariant equals the square of
`modularWrtSurfaceTimesCircle M g` for every genus `g : ℕ`. -/
theorem modularWrtSurfaceTimesCircle_deligneDouble (M : CategoryTheory.ModularFusionRing I)
    (g : ℕ) :
    modularWrtSurfaceTimesCircle (M.deligneProd M.rev) g =
      modularWrtSurfaceTimesCircle M g ^ 2 := by
  have hsqrt : Real.sqrt (M.deligneProd M.rev).globalDim =
      Real.sqrt M.globalDim * Real.sqrt M.globalDim := by
    rw [CategoryTheory.ModularFusionRing.deligneProd_globalDim,
      CategoryTheory.ModularFusionRing.rev_globalDim, Real.sqrt_mul M.globalDim_pos.le]
  rw [modularWrtSurfaceTimesCircle, modularWrtSurfaceTimesCircle, sq,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [CategoryTheory.ModularFusionRing.deligneProd_qdim,
    CategoryTheory.ModularFusionRing.rev_qdim, hsqrt, mul_div_mul_comm, mul_zpow]

/-- Diagonal $S$-matrix entries of `M.deligneProd M.rev` equal `‖M.sMatrix i j‖ ^ 2`. -/
theorem deligneDouble_sMatrix_diag (M : CategoryTheory.ModularFusionRing I) (i j : I) :
    (M.deligneProd M.rev).sMatrix (i, i) (j, j) = ((‖M.sMatrix i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [CategoryTheory.ModularFusionRing.deligneProd_sMatrix,
    CategoryTheory.ModularFusionRing.rev_sMatrix, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow]

/-- Diagonal ribbon twists of `M.deligneProd M.rev` equal `1` (anomaly-free double). -/
@[grind =]
theorem deligneDouble_twist_diag (M : CategoryTheory.ModularFusionRing I) (i : I) :
    (M.deligneProd M.rev).twist (i, i) = 1 := by
  rw [CategoryTheory.ModularFusionRing.deligneProd_twist,
    CategoryTheory.ModularFusionRing.rev_twist, Complex.star_def, Complex.mul_conj',
    M.norm_twist i]
  norm_num

end ModularDeligneDouble

/-! ### 4. Exact $\mathrm{SU}(2)_r$ Sine-Square Orthogonality and Quantum Dimension Closed Form -/

section QuantumDimensionClosedForm

/-- Exact discrete sine-square identity $\sum_{j=0}^{r-1} \sin^2(j \pi / r) = r / 2$ for $r \ge 2$.
-/
theorem sum_sin_sq_pi_div {r : ℕ} (hr : 2 ≤ r) :
    (∑ j ∈ Finset.range r, Real.sin ((j : ℝ) * (Real.pi / r)) ^ 2) = (r : ℝ) / 2 := by
  set θ : ℝ := Real.pi / r
  have hr_pos : (0 : ℝ) < r := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hr_pos
  have hθ_lt_pi : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast hr)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  let f : ℕ → ℝ := fun j ↦ Real.sin ((2 * (j : ℝ) - 1) * θ)
  have hstep : ∀ j : ℕ, 4 * Real.sin θ * Real.sin ((j : ℝ) * θ) ^ 2 =
      2 * Real.sin θ - (f (j + 1) - f j) := fun j ↦ by
    dsimp [f]
    have ha1 : (2 * ((j + 1 : ℕ) : ℝ) - 1) * θ = 2 * ((j : ℝ) * θ) + θ := by push_cast; ring
    have ha0 : (2 * (j : ℝ) - 1) * θ = 2 * ((j : ℝ) * θ) - θ := by ring
    rw [ha1, ha0, Real.sin_add, Real.sin_sub, Real.sin_sq, Real.cos_two_mul]
    ring
  have hsum : 4 * Real.sin θ * (∑ j ∈ Finset.range r, Real.sin ((j : ℝ) * θ) ^ 2) =
      2 * (r : ℝ) * Real.sin θ - (f r - f 0) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub f r]
    ring
  have hfr : f r = f 0 := by
    dsimp [f, θ]
    have harg : (2 * (r : ℝ) - 1) * (Real.pi / r) = -(Real.pi / r) + 2 * Real.pi := by
      field_simp [hr_pos.ne']; ring
    have harg0 : (2 * ((0 : ℕ) : ℝ) - 1) * (Real.pi / r) = -(Real.pi / r) := by push_cast; ring
    rw [harg, harg0, Real.sin_add_two_pi]
  rw [hfr, sub_self, sub_zero] at hsum
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hsin_pos.ne')
  linarith

/-- **Exact Closed Form of the Level-`r` Quantum `𝔰𝔩₂` Squared Total Dimension**: for every
`r ≥ 2`, `QuantumSkein.turaevViroQuantumDimSq r = r / (2 sin²(π / r))`. -/
theorem turaevViroQuantumDimSq_eq_div_sin_sq {r : ℕ} (hr : 2 ≤ r) :
    QuantumSkein.turaevViroQuantumDimSq r =
      (((r : ℝ) / (2 * Real.sin (Real.pi / r) ^ 2) : ℝ) : ℂ) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / r) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hr_pos)
      (div_lt_self Real.pi_pos (by exact_mod_cast hr))
  have hterm : ∀ i : ℕ,
      turaevViroWeight (turaevViroRoot r) i ^ 2 =
        (((Real.sin (((i + 1 : ℕ) : ℝ) * (Real.pi / r)) / Real.sin (Real.pi / r)) ^ 2 : ℝ) :
          ℂ) := fun i ↦ by
    rw [turaevViroWeight_def, mul_pow, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow,
      one_mul, ← Nat.cast_add_one, quantumInteger_turaevViroRoot_natCast hr (i + 1),
      TauCeti.qInt_two_mul_cos hsin_pos.ne' (i + 1), Complex.ofReal_pow]
  have hsum_sin : (∑ i ∈ Finset.range (r - 1),
      Real.sin (((i + 1 : ℕ) : ℝ) * (Real.pi / r)) ^ 2) = (r : ℝ) / 2 := by
    have hs := sum_sin_sq_pi_div hr
    rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ'] at hs
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hs
    simpa [show (r - 1) + 1 = r by omega] using hs
  rw [QuantumSkein.turaevViroQuantumDimSq_def,
    Finset.sum_congr rfl fun i _ ↦ hterm i, ← Complex.ofReal_sum]
  congr 1
  simp only [div_pow, ← Finset.sum_div, hsum_sin]
  field_simp [hsin_pos.ne']

/-- For every level `r ≥ 2`, `QuantumSkein.turaevViroQuantumDimSq r ≠ 0`. -/
theorem turaevViroQuantumDimSq_ne_zero {r : ℕ} (hr : 2 ≤ r) :
    QuantumSkein.turaevViroQuantumDimSq r ≠ 0 := by
  rw [turaevViroQuantumDimSq_eq_div_sin_sq hr, ne_eq, Complex.ofReal_eq_zero]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / r) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hr_pos)
      (div_lt_self Real.pi_pos (by exact_mod_cast hr))
  exact (div_pos hr_pos (mul_pos (by norm_num) (sq_pos_of_pos hsin_pos))).ne'

end QuantumDimensionClosedForm

end PaperLib.TuraevViro

end
