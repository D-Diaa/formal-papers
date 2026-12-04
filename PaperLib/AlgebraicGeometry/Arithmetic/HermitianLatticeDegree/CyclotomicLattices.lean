/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.EllipticCurve.EisensteinCM
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.AdelicSiegelLemma
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SmallSectionBounds
public import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples

/-!
# Explicit Rank-One Bundles over `Spec ℤ` and Low-Degree Cyclotomic Hermitian Lattices

This module provides explicit, axiom-free instantiations of adelic Hermitian lattices over
low-discriminant base rings under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Rank-1 Hermitian line bundles $\mathcal{O}_{\mathbb{Z}}(\lambda)$ over
$\mathrm{Spec}\,\mathbb{Z}$**:
   `ozBundle`, with exact rank `1`, lattice $\mathbb{Z} \subset \mathbb{Q}$, place norm
   $|q| \exp(-\lambda)$, covolume $\exp(-\lambda)$, arithmetic degree and slope $\lambda$,
   bijective identification of `smallSections 1` with `[-⌊exp λ⌋, ⌊exp λ⌋] ∩ ℤ`, exact count
   `2 * Nat.floor (Real.exp lambda) + 1`, and concrete witnesses at `λ = Real.log 2` and `λ = 0`.
2. **Rings of integers and discriminants of $\mathbb{Q}(i)$ and $\mathbb{Q}(\zeta_3)$**:
   reuses the upstream `GaussianCounting` isomorphism
   `GaussianInt.gaussianIntEquivCyclotomicFour : GaussianInt ≃+* 𝓞 (CyclotomicField 4 ℚ)` and the
   `EisensteinCM` carrier `EisensteinInt` (`QuadraticAlgebra ℤ (-1) (-1)`), establishing
   `eisensteinRingOfIntegersEquiv : EisensteinInt ≃+* 𝓞 (CyclotomicField 3 ℚ)`, together with
   `|Δ_{\mathbb{Q}(i)}| = 4` and `Δ_{\mathbb{Q}(\zeta_3)} = -3`.
3. **Rank-2 Gaussian Hermitian lattices over $\mathbb{Z}[i]$**:
   `gaussianStandardRankTwo` and `gaussianRescaledRankTwo`, with exact covolumes `4` and
   `4 * r ^ 4`, dual degree negation, dual covolume `16 / E.covolume`, nontrivial small sections,
   and Bombieri–Vaaler linearly independent small sections.
4. **Rank-2 Eisenstein Hermitian lattices over $\mathbb{Z}[\zeta_3]$**:
   `eisensteinStandardRankTwo` and `eisensteinRescaledRankTwo`, with exact covolumes `3` and
   `3 * r ^ 4`, dual degree negation, dual covolume `9 / E.covolume`, nontrivial small sections,
   and Bombieri–Vaaler linearly independent small sections.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.ozBundle`,
  `PaperLib.AlgebraicGeometry.Hermitian.ozBundleSmallSectionsOneEquiv`.
- `PaperLib.AlgebraicGeometry.Hermitian.eisensteinRingOfIntegersEquiv`.
- `PaperLib.AlgebraicGeometry.Hermitian.gaussianStandardRankTwo`,
  `PaperLib.AlgebraicGeometry.Hermitian.gaussianRescaledRankTwo`,
  `PaperLib.AlgebraicGeometry.Hermitian.eisensteinStandardRankTwo`,
  `PaperLib.AlgebraicGeometry.Hermitian.eisensteinRescaledRankTwo`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.smallSectionCount_ozBundle_one`,
  `PaperLib.AlgebraicGeometry.Hermitian.logSmallSectionCount_ozBundle_one`.
- `PaperLib.AlgebraicGeometry.Hermitian.abs_discr_cyclotomicField_four`,
  `PaperLib.AlgebraicGeometry.Hermitian.discr_cyclotomicField_three`,
  `PaperLib.AlgebraicGeometry.Hermitian.abs_discr_cyclotomicField_three`.
- In `PaperLib.AlgebraicGeometry.Hermitian`:
  `covolume_gaussianRescaledRankTwo`, `covolume_dual_cyclotomicFour_of_rank_two`,
  `exists_linearIndependent_smallSections_gaussianRescaledRankTwo`,
  `covolume_eisensteinRescaledRankTwo`, `covolume_dual_cyclotomicThree_of_rank_two`, and
  `exists_linearIndependent_smallSections_eisensteinRescaledRankTwo`.

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

noncomputable section

public section

open IsDedekindDomain Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian

section RatHelpers

private lemma rat_infinitePlace_isReal (w : InfinitePlace ℚ) : w.IsReal := by
  have hsum : ∑ u : InfinitePlace ℚ, u.mult = 1 := by
    rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
  have hw_le : w.mult ≤ ∑ u : InfinitePlace ℚ, u.mult :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
  rcases w.isReal_or_isComplex with hr | hc
  · exact hr
  · have hm := InfinitePlace.mult_isComplex ⟨w, hc⟩
    change w.mult = 2 at hm
    omega

private lemma rat_infinitePlace_apply (w : InfinitePlace ℚ) (q : ℚ) : w q = |q| := by
  have hw := rat_infinitePlace_isReal w
  have hq : w.embedding_of_isReal hw q = (q : ℝ) := map_ratCast (w.embedding_of_isReal hw) q
  rw [← InfinitePlace.norm_embedding_of_isReal hw q, hq, Real.norm_eq_abs]
  push_cast; rfl

private lemma mem_one_rat_iff (q : ℚ) :
    q ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ).coeToSubmodule ↔ ∃ a : ℤ, (a : ℚ) = q := by
  rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp x.2
    exact ⟨a, by change (a : ℚ) = (x : ℚ); exact ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(a : 𝓞 ℚ), map_intCast _ a⟩

private lemma degree_ofInfinite_const_rat (lambda : ℝ) :
    (ArakelovDivisor.ofInfinite (fun _ : InfinitePlace ℚ ↦ lambda)).degree = lambda := by
  rw [ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, Module.finrank_self, Nat.cast_one, one_mul]

private lemma abs_rat_cast_le_exp_iff (a : ℤ) (lambda : ℝ) :
    |(a : ℝ)| ≤ Real.exp lambda ↔
      -(Nat.floor (Real.exp lambda) : ℤ) ≤ a ∧ a ≤ (Nat.floor (Real.exp lambda) : ℤ) := by
  have hexp : 0 ≤ Real.exp lambda := (Real.exp_pos lambda).le
  have hnat : |(a : ℝ)| = ((a.natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hnat, ← Nat.le_floor_iff hexp]
  constructor
  · intro h
    have h1 : (a.natAbs : ℤ) ≤ (Nat.floor (Real.exp lambda) : ℤ) := by exact_mod_cast h
    omega
  · intro ⟨hlo, hhi⟩
    have h1 : (a.natAbs : ℤ) ≤ (Nat.floor (Real.exp lambda) : ℤ) := by omega
    exact_mod_cast h1

end RatHelpers

section OzBundle

/-- The rank-one adelic Hermitian line bundle $\mathcal{O}_{\mathbb{Z}}(\lambda)$ over
$\mathrm{Spec}\,\mathbb{Z}$, with underlying $\mathbb{Z}$-lattice $\mathbb{Z} \subset \mathbb{Q}$
and archimedean norm $\lVert q \rVert_\infty = \lvert q \rvert e^{-\lambda}$. -/
def ozBundle (lambda : ℝ) : HermitianLattice ℚ ℚ :=
  HermitianLattice.ofArakelovDivisor (ArakelovDivisor.ofInfinite fun _ ↦ lambda)

/-- Definitional unfolding of `ozBundle`. -/
lemma ozBundle_def (lambda : ℝ) :
    ozBundle lambda =
      HermitianLattice.ofArakelovDivisor (ArakelovDivisor.ofInfinite fun _ ↦ lambda) := by
  unfold ozBundle; rfl

/-- Rank of `ozBundle lambda` is `1`. -/
@[simp]
theorem rank_ozBundle (lambda : ℝ) : (ozBundle lambda).rank = 1 := by
  rw [HermitianLattice.rank_def, Module.finrank_self]

/-- Underlying `ℤ`-lattice membership for `ozBundle lambda` inside `ℚ`. -/
theorem mem_ozBundle_lattice (lambda : ℝ) (q : ℚ) :
    q ∈ (ozBundle lambda).lattice ↔ ∃ a : ℤ, (a : ℚ) = q := by
  rw [ozBundle_def, HermitianLattice.ofArakelovDivisor_lattice,
    ArakelovDivisor.fractionalIdeal_ofInfinite, Units.val_one]
  exact mem_one_rat_iff q

/-- Archimedean norm formula `|q| * exp (-lambda)` on `ozBundle lambda`. -/
theorem placeNorm_ozBundle (lambda : ℝ) (w : InfinitePlace ℚ) (q : ℚ) :
    (ozBundle lambda).placeNorm w q = |q| * Real.exp (-lambda) := by
  rw [ozBundle_def, HermitianLattice.placeNorm_ofArakelovDivisor, ArakelovDivisor.archNormAt_def,
    ArakelovDivisor.ofInfinite_infPart, rat_infinitePlace_apply]

/-- Covolume of `ozBundle lambda` equals `Real.exp (-lambda)`. -/
@[simp]
theorem covolume_ozBundle (lambda : ℝ) :
    (ozBundle lambda).covolume = Real.exp (-lambda) := by
  rw [ozBundle_def, HermitianLattice.covolume_ofArakelovDivisor, degree_ofInfinite_const_rat,
    NumberField.discr_rat, Int.cast_one, abs_one, Real.sqrt_one, mul_one]

/-- Arakelov degree of `ozBundle lambda` equals `lambda`. -/
@[simp]
theorem arakelovDeg_ozBundle (lambda : ℝ) :
    (ozBundle lambda).arakelovDeg = lambda := by
  rw [ozBundle_def, HermitianLattice.arakelovDeg_ofArakelovDivisor, degree_ofInfinite_const_rat]

/-- Arakelov slope of `ozBundle lambda` equals `lambda`. -/
@[simp]
theorem muHat_ozBundle (lambda : ℝ) :
    (ozBundle lambda).muHat = lambda := by
  rw [HermitianLattice.muHat_def, arakelovDeg_ozBundle, rank_ozBundle, Nat.cast_one, div_one]

/-- Membership characterization for radius-1 small sections of `ozBundle lambda`. -/
theorem mem_smallSections_ozBundle_one (lambda : ℝ) (v : (ozBundle lambda).lattice) :
    v ∈ (ozBundle lambda).smallSections 1 ↔
      ∃ a : ℤ, (a : ℚ) = (v : ℚ) ∧
        -(Nat.floor (Real.exp lambda) : ℤ) ≤ a ∧ a ≤ (Nat.floor (Real.exp lambda) : ℤ) := by
  rw [HermitianLattice.mem_smallSections]
  obtain ⟨a, ha⟩ := (mem_ozBundle_lattice lambda (v : ℚ)).mp v.2
  constructor
  · intro hv
    refine ⟨a, ha, ?_⟩
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
    have hw := mul_le_mul_of_nonneg_right (hv w) (Real.exp_pos lambda).le
    rw [placeNorm_ozBundle, ← ha, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one, one_mul] at hw
    have hw' : |(a : ℝ)| ≤ Real.exp lambda := by
      simpa only [Rat.cast_intCast, Rat.cast_abs] using hw
    exact (abs_rat_cast_le_exp_iff a lambda).mp hw'
  · rintro ⟨b, hb, hlo, hhi⟩ w
    have hb_eq : b = a := by exact_mod_cast hb.trans ha.symm
    subst hb_eq
    have hw' : |(b : ℝ)| ≤ Real.exp lambda := (abs_rat_cast_le_exp_iff b lambda).mpr ⟨hlo, hhi⟩
    rw [placeNorm_ozBundle, ← ha]
    have hmul : |(b : ℝ)| * Real.exp (-lambda) ≤ Real.exp lambda * Real.exp (-lambda) :=
      mul_le_mul_of_nonneg_right hw' (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    simpa only [Rat.cast_abs, Rat.cast_intCast] using hmul

/-- Set equivalence between `{a : ℤ | |(a : ℝ)| ≤ Real.exp lambda}` and the closed integer
interval `[-⌊exp λ⌋, ⌊exp λ⌋]`. -/
theorem set_abs_le_exp_eq_Icc (lambda : ℝ) :
    {a : ℤ | |(a : ℝ)| ≤ Real.exp lambda} =
      (Finset.Icc (-(Nat.floor (Real.exp lambda) : ℤ))
        (Nat.floor (Real.exp lambda) : ℤ) : Set ℤ) := by
  ext a
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
  exact abs_rat_cast_le_exp_iff a lambda

/-- Explicit bijection between `(ozBundle lambda).smallSections 1` and
`{a : ℤ | |(a : ℝ)| ≤ Real.exp lambda}` (equivalently `Finset.Icc (-⌊exp λ⌋) ⌊exp λ⌋`). -/
def ozBundleSmallSectionsOneEquiv (lambda : ℝ) :
    (ozBundle lambda).smallSections 1 ≃ {a : ℤ | |(a : ℝ)| ≤ Real.exp lambda} where
  toFun v :=
    ⟨Classical.choose ((mem_smallSections_ozBundle_one lambda v.1).mp v.2), by
      have h := Classical.choose_spec ((mem_smallSections_ozBundle_one lambda v.1).mp v.2)
      exact (abs_rat_cast_le_exp_iff _ lambda).mpr h.2⟩
  invFun a :=
    ⟨⟨(a.1 : ℚ), (mem_ozBundle_lattice lambda (a.1 : ℚ)).mpr ⟨a.1, rfl⟩⟩,
      (mem_smallSections_ozBundle_one lambda _).mpr
        ⟨a.1, rfl, (abs_rat_cast_le_exp_iff a.1 lambda).mp a.2⟩⟩
  left_inv v := by
    ext1; ext1
    exact (Classical.choose_spec ((mem_smallSections_ozBundle_one lambda v.1).mp v.2)).1
  right_inv a := by
    apply Subtype.ext
    have h := (Classical.choose_spec ((mem_smallSections_ozBundle_one lambda
      ⟨(a.1 : ℚ), (mem_ozBundle_lattice lambda (a.1 : ℚ)).mpr ⟨a.1, rfl⟩⟩).mp
      ((mem_smallSections_ozBundle_one lambda _).mpr
        ⟨a.1, rfl, (abs_rat_cast_le_exp_iff a.1 lambda).mp a.2⟩))).1
    exact Int.cast_injective (α := ℚ) h

/-- Coercion of `ozBundleSmallSectionsOneEquiv` recovers the underlying rational section. -/
@[simp]
theorem coe_ozBundleSmallSectionsOneEquiv_apply (lambda : ℝ)
    (v : (ozBundle lambda).smallSections 1) :
    ((ozBundleSmallSectionsOneEquiv lambda v : ℤ) : ℚ) =
      ((v : (ozBundle lambda).lattice) : ℚ) :=
  (Classical.choose_spec ((mem_smallSections_ozBundle_one lambda v.1).mp v.2)).1

/-- Coercion of `ozBundleSmallSectionsOneEquiv.symm` equals the integer cast to `ℚ`. -/
@[simp]
theorem coe_ozBundleSmallSectionsOneEquiv_symm_apply (lambda : ℝ)
    (a : {a : ℤ | |(a : ℝ)| ≤ Real.exp lambda}) :
    (((ozBundleSmallSectionsOneEquiv lambda).symm a : (ozBundle lambda).lattice) : ℚ) =
      (a : ℤ) := by
  unfold ozBundleSmallSectionsOneEquiv; rfl

/-- Bijective identification of `(ozBundle lambda).smallSections 1` with the closed integer
interval `Finset.Icc (-⌊exp λ⌋) ⌊exp λ⌋`. -/
theorem smallSections_ozBundle_one (lambda : ℝ) :
    ∃ e : (ozBundle lambda).smallSections 1 ≃
        Finset.Icc (-(Nat.floor (Real.exp lambda) : ℤ)) (Nat.floor (Real.exp lambda) : ℤ),
      ∀ v, ((e v : ℤ) : ℚ) = ((v : (ozBundle lambda).lattice) : ℚ) := by
  let eIcc : {a : ℤ | |(a : ℝ)| ≤ Real.exp lambda} ≃
      Finset.Icc (-(Nat.floor (Real.exp lambda) : ℤ)) (Nat.floor (Real.exp lambda) : ℤ) :=
    { toFun := fun a ↦ ⟨a.1, by rw [← Finset.mem_coe, ← set_abs_le_exp_eq_Icc]; exact a.2⟩
      invFun := fun a ↦ ⟨a.1, by rw [set_abs_le_exp_eq_Icc]; exact Finset.mem_coe.mpr a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨(ozBundleSmallSectionsOneEquiv lambda).trans eIcc,
    fun v ↦ coe_ozBundleSmallSectionsOneEquiv_apply lambda v⟩

/-- Exact count of radius-1 small sections of `ozBundle lambda`:
`2 * Nat.floor (Real.exp lambda) + 1`. -/
@[simp]
theorem smallSectionCount_ozBundle_one (lambda : ℝ) :
    (ozBundle lambda).smallSectionCount 1 = 2 * Nat.floor (Real.exp lambda) + 1 := by
  rw [HermitianLattice.smallSectionCount_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (ozBundleSmallSectionsOneEquiv lambda), set_abs_le_exp_eq_Icc,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, Int.card_Icc]
  omega

/-- Logarithmic small-section count of `ozBundle lambda` at radius `1`. -/
@[simp]
theorem logSmallSectionCount_ozBundle_one (lambda : ℝ) :
    (ozBundle lambda).logSmallSectionCount 1 =
      Real.log (2 * (Nat.floor (Real.exp lambda) : ℝ) + 1) := by
  rw [HermitianLattice.logSmallSectionCount_def, smallSectionCount_ozBundle_one]
  push_cast; rfl

/-- Instantiated witness for `ozBundle` at `λ = log 2` and `λ = 0`. -/
private theorem ozBundle_witness :
    (ozBundle (Real.log 2)).rank = 1 ∧
    (ozBundle (Real.log 2)).arakelovDeg = Real.log 2 ∧
    (ozBundle (Real.log 2)).muHat = Real.log 2 ∧
    (ozBundle (Real.log 2)).covolume = 1 / 2 ∧
    (ozBundle (Real.log 2)).smallSectionCount 1 = 5 ∧
    (ozBundle (Real.log 2)).logSmallSectionCount 1 = Real.log 5 ∧
    (ozBundle 0).rank = 1 ∧
    (ozBundle 0).arakelovDeg = 0 ∧
    (ozBundle 0).muHat = 0 ∧
    (ozBundle 0).covolume = 1 ∧
    (ozBundle 0).smallSectionCount 1 = 3 ∧
    (ozBundle 0).logSmallSectionCount 1 = Real.log 3 := by
  have hcov2 : (ozBundle (Real.log 2)).covolume = 1 / 2 := by
    rw [covolume_ozBundle, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  have hcnt2 : (ozBundle (Real.log 2)).smallSectionCount 1 = 5 := by
    rw [smallSectionCount_ozBundle_one, Real.exp_log zero_lt_two]; norm_num
  have hlog2 : (ozBundle (Real.log 2)).logSmallSectionCount 1 = Real.log 5 := by
    rw [HermitianLattice.logSmallSectionCount_def, hcnt2]; norm_num
  have hcov0 : (ozBundle 0).covolume = 1 := by
    rw [covolume_ozBundle, neg_zero, Real.exp_zero]
  have hcnt0 : (ozBundle 0).smallSectionCount 1 = 3 := by
    rw [smallSectionCount_ozBundle_one, Real.exp_zero]; norm_num
  have hlog0 : (ozBundle 0).logSmallSectionCount 1 = Real.log 3 := by
    rw [HermitianLattice.logSmallSectionCount_def, hcnt0]; norm_num
  exact ⟨rank_ozBundle _, arakelovDeg_ozBundle _, muHat_ozBundle _, hcov2, hcnt2, hlog2,
    rank_ozBundle 0, arakelovDeg_ozBundle 0, muHat_ozBundle 0, hcov0, hcnt0, hlog0⟩

end OzBundle

section CyclotomicIdentifications

local instance instCyclotomicLatticesExtFour :
    IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 4 ℚ
  exact Subsingleton.elim _ _

local instance instCyclotomicLatticesExtThree :
    IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 3 ℚ
  exact Subsingleton.elim _ _

private lemma zeta_four_sq_eq_neg_one :
    (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) ^ 2 = -1 := by
  set ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have h4 : ζ ^ 4 = 1 := hζ.pow_eq_one
  have hne : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination h4
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))

private lemma zeta_three_sq_add_zeta_add_one :
    (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) ^ 2 +
      IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ) + 1 = 0 := by
  set ζ := IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hne : ζ ≠ 1 := hζ.ne_one (by decide)
  have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

/-- In `𝓞 (CyclotomicField 4 ℚ)`, the image of `Zsqrtd.sqrtd` under
`GaussianInt.gaussianIntEquivCyclotomicFour` squares to `-1`. -/
@[simp]
theorem gaussianIntEquivCyclotomicFour_sqrtd_sq :
    GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd ^ 2 = -1 := by
  have hsq : (Zsqrtd.sqrtd : GaussianInt) ^ 2 = -1 := by decide
  rw [← map_pow, hsq, map_neg, map_one]

/-- The image of `Zsqrtd.sqrtd` under `GaussianInt.gaussianIntEquivCyclotomicFour` is a
primitive 4th root of unity in `CyclotomicField 4 ℚ`. -/
theorem gaussianIntEquivCyclotomicFour_sqrtd_isPrimitiveRoot :
    IsPrimitiveRoot (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd :
      CyclotomicField 4 ℚ) 4 := by
  set iK : CyclotomicField 4 ℚ :=
    (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd : CyclotomicField 4 ℚ)
  have hisq : iK ^ 2 = -1 := by
    have h0 := congrArg (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ))
      gaussianIntEquivCyclotomicFour_sqrtd_sq
    rw [map_pow, map_neg, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h0
    exact h0
  have h4 : iK ^ 4 = 1 := by
    calc iK ^ 4 = (iK ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hisq]
      _ = 1 := by norm_num
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨h4, fun l hl ↦ ?_⟩
  by_contra hdvd
  have hmod : iK ^ (l % 4) = 1 := by
    have hl' : iK ^ (4 * (l / 4) + l % 4) = 1 := by rwa [Nat.div_add_mod]
    rwa [pow_add, pow_mul, h4, one_pow, one_mul] at hl'
  have hlt : l % 4 < 4 := Nat.mod_lt l (by norm_num)
  have hpos : 0 < l % 4 := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  rcases (by omega : l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3) with h1 | h2 | h3
  · rw [h1, pow_one] at hmod
    have := congrArg (· ^ 2) hmod
    rw [one_pow, hisq] at this
    norm_num at this
  · rw [h2, hisq] at hmod
    norm_num at hmod
  · rw [h3] at hmod
    have h1 : iK = 1 := by
      calc iK = iK * 1 := (mul_one iK).symm
        _ = iK * iK ^ 3 := by rw [hmod]
        _ = iK ^ 4 := by ring
        _ = 1 := h4
    have := congrArg (· ^ 2) h1
    rw [one_pow, hisq] at this
    norm_num at this

/-- Explicit coordinate formula `(GaussianInt.gaussianIntEquivCyclotomicFour ⟨a, b⟩ : K) =
a + b * i`. -/
@[simp]
theorem gaussianIntEquivCyclotomicFour_mk (a b : ℤ) :
    (GaussianInt.gaussianIntEquivCyclotomicFour ⟨a, b⟩ : CyclotomicField 4 ℚ) =
      (a : CyclotomicField 4 ℚ) + (b : CyclotomicField 4 ℚ) *
        (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd : CyclotomicField 4 ℚ) := by
  have hz : (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) + (b : GaussianInt) * Zsqrtd.sqrtd := by
    ext <;> simp
  rw [hz, map_add, map_mul, map_intCast, map_intCast]
  simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast]

/-- Canonical ring isomorphism $\mathbb{Z}[\omega] \simeq+* \mathcal{O}_{\mathbb{Q}(\zeta_3)}$
from `EisensteinInt` (`QuadraticAlgebra ℤ (-1) (-1)`) sending `QuadraticAlgebra.omega` to a
primitive cube root of unity in `CyclotomicField 3 ℚ`. -/
def eisensteinRingOfIntegersEquiv :
    EisensteinInt ≃+* 𝓞 (CyclotomicField 3 ℚ) := by
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  let ω₀ : 𝓞 (CyclotomicField 3 ℚ) := hζ.toInteger
  have hω₀ : ω₀ * ω₀ = (-1 : ℤ) • (1 : 𝓞 (CyclotomicField 3 ℚ)) + (-1 : ℤ) • ω₀ := by
    apply Subtype.ext
    have hωK : algebraMap (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ) hζ.toInteger =
        IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ) := rfl
    change (hζ.toInteger : CyclotomicField 3 ℚ) * (hζ.toInteger : CyclotomicField 3 ℚ) =
      algebraMap (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)
        ((-1 : ℤ) • (1 : 𝓞 (CyclotomicField 3 ℚ)) + (-1 : ℤ) • hζ.toInteger)
    rw [map_add, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_mul, map_intCast, map_one, hωK,
      NumberField.RingOfIntegers.coe_eq_algebraMap, hωK]
    linear_combination zeta_three_sq_add_zeta_add_one
  let φ : EisensteinInt →ₐ[ℤ] 𝓞 (CyclotomicField 3 ℚ) :=
    QuadraticAlgebra.lift ⟨ω₀, hω₀⟩
  have hinj : Function.Injective φ := by
    rw [QuadraticAlgebra.lift_injective_iff, LinearIndependent.pair_iff]
    intro a b hab
    have hωK : algebraMap (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ) hζ.toInteger =
        IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ) := rfl
    have hK : (a : CyclotomicField 3 ℚ) +
        (b : CyclotomicField 3 ℚ) * IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ) = 0 := by
      have hcoe := congrArg (algebraMap (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)) hab
      simp only [ω₀, map_add, zsmul_eq_mul, map_mul, map_intCast, mul_one, map_zero,
        hωK] at hcoe
      exact hcoe
    have hb0 : b = 0 := by
      by_contra hb
      have hbK : (b : CyclotomicField 3 ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
      let q : ℚ := -(a : ℚ) / (b : ℚ)
      have hζq : IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ) =
          algebraMap ℚ (CyclotomicField 3 ℚ) q := by
        rw [map_div₀, map_neg, map_intCast, map_intCast]
        have h' : (b : CyclotomicField 3 ℚ) *
            IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ) = -(a : CyclotomicField 3 ℚ) :=
          eq_neg_of_add_eq_zero_right hK
        rw [eq_div_iff hbK, mul_comm]
        exact h'
      have hquad : algebraMap ℚ (CyclotomicField 3 ℚ) (q ^ 2 + q + 1) = 0 := by
        simp only [map_add, map_pow, map_one, ← hζq]
        exact zeta_three_sq_add_zeta_add_one
      have hq0 : q ^ 2 + q + 1 = 0 :=
        (algebraMap ℚ (CyclotomicField 3 ℚ)).injective (hquad.trans (map_zero _).symm)
      nlinarith [sq_nonneg (2 * q + 1)]
    subst hb0
    simp only [zero_smul, add_zero, zsmul_one] at hab
    have ha0 : a = 0 := by
      have hcoe := congrArg (algebraMap (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)) hab
      simpa using hcoe
    exact ⟨ha0, rfl⟩
  have hsurj : Function.Surjective φ := by
    rw [QuadraticAlgebra.lift_surjective_iff]
    exact IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ
  exact (AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).toRingEquiv

/-- In `𝓞 (CyclotomicField 3 ℚ)`, the image of `ω` satisfies `ω^2 + ω + 1 = 0`. -/
@[simp]
theorem eisensteinRingOfIntegersEquiv_omega_sq :
    eisensteinRingOfIntegersEquiv QuadraticAlgebra.omega ^ 2 +
      eisensteinRingOfIntegersEquiv QuadraticAlgebra.omega + 1 = 0 := by
  simpa using congrArg eisensteinRingOfIntegersEquiv EisensteinInt.omega_sq_add_omega_add_one

/-- The image of `QuadraticAlgebra.omega` is a primitive 3rd root of unity in
`CyclotomicField 3 ℚ`. -/
theorem eisensteinRingOfIntegersEquiv_omega_isPrimitiveRoot :
    IsPrimitiveRoot (eisensteinRingOfIntegersEquiv QuadraticAlgebra.omega : CyclotomicField 3 ℚ)
      3 := by
  set ωK : CyclotomicField 3 ℚ :=
    (eisensteinRingOfIntegersEquiv QuadraticAlgebra.omega : CyclotomicField 3 ℚ)
  have hωsq : ωK ^ 2 + ωK + 1 = 0 := by
    have hcoe := congrArg (algebraMap (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ))
      eisensteinRingOfIntegersEquiv_omega_sq
    rw [map_add, map_add, map_pow, map_one, map_zero,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap] at hcoe
    exact hcoe
  have h3 : ωK ^ 3 = 1 := by linear_combination (ωK - 1) * hωsq
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨h3, fun l hl ↦ ?_⟩
  by_contra hdvd
  have hmod : ωK ^ (l % 3) = 1 := by
    have hl' : ωK ^ (3 * (l / 3) + l % 3) = 1 := by rwa [Nat.div_add_mod]
    rwa [pow_add, pow_mul, h3, one_pow, one_mul] at hl'
  have hlt : l % 3 < 3 := Nat.mod_lt l (by norm_num)
  have hpos : 0 < l % 3 := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hne1 : ωK ≠ 1 := fun h1 ↦ by rw [h1] at hωsq; norm_num at hωsq
  rcases (by omega : l % 3 = 1 ∨ l % 3 = 2) with h1 | h2
  · rw [h1, pow_one] at hmod; exact hne1 hmod
  · rw [h2] at hmod
    exact hne1 (by
      calc ωK = ωK * 1 := (mul_one ωK).symm
        _ = ωK * ωK ^ 2 := by rw [hmod]
        _ = ωK ^ 3 := by ring
        _ = 1 := h3)

/-- Explicit coordinate formula `(eisensteinRingOfIntegersEquiv ⟨a, b⟩ : K) = a + b * ω`. -/
@[simp]
theorem eisensteinRingOfIntegersEquiv_mk (a b : ℤ) :
    (eisensteinRingOfIntegersEquiv ⟨a, b⟩ : CyclotomicField 3 ℚ) =
      (a : CyclotomicField 3 ℚ) + (b : CyclotomicField 3 ℚ) *
        (eisensteinRingOfIntegersEquiv QuadraticAlgebra.omega : CyclotomicField 3 ℚ) := by
  have hz : (⟨a, b⟩ : EisensteinInt) =
      a • (1 : EisensteinInt) + b • QuadraticAlgebra.omega := by
    ext <;> simp
  rw [hz, map_add]
  simp only [zsmul_eq_mul, map_mul, map_intCast, mul_one,
    NumberField.RingOfIntegers.coe_eq_algebraMap, map_add]

/-- Absolute discriminant of the fourth cyclotomic field $\mathbb{Q}(i)$:
$\lvert \Delta_{\mathbb{Q}(i)} \rvert = 4$. -/
theorem abs_discr_cyclotomicField_four :
    |(NumberField.discr (CyclotomicField 4 ℚ) : ℝ)| = 4 := by
  rw [NumberField.WorkedExamples.discr_cyclotomicField_four]
  norm_num

/-- Signed discriminant of the third cyclotomic field $\mathbb{Q}(\zeta_3)$:
$\Delta_{\mathbb{Q}(\zeta_3)} = -3$. -/
theorem discr_cyclotomicField_three :
    NumberField.discr (CyclotomicField 3 ℚ) = -3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [IsCyclotomicExtension.Rat.discr_prime 3 (CyclotomicField 3 ℚ)]
  norm_num

/-- Absolute discriminant of the third cyclotomic field $\mathbb{Q}(\zeta_3)$:
$\lvert \Delta_{\mathbb{Q}(\zeta_3)} \rvert = 3$. -/
theorem abs_discr_cyclotomicField_three :
    |(NumberField.discr (CyclotomicField 3 ℚ) : ℝ)| = 3 := by
  rw [discr_cyclotomicField_three]
  norm_num

end CyclotomicIdentifications

section CyclotomicGeometryHelpers

local instance instCyclotomicLatticesExtFourGeom :
    IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 4 ℚ
  exact Subsingleton.elim _ _

local instance instCyclotomicLatticesExtThreeGeom :
    IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 3 ℚ
  exact Subsingleton.elim _ _

private lemma cyclotomicFour_finrank : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
  decide

private lemma cyclotomicThree_finrank : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank 3 (CyclotomicField 3 ℚ)]
  decide

private lemma cyclotomicFour_not_isReal (w : InfinitePlace (CyclotomicField 4 ℚ)) :
    ¬ w.IsReal := by
  intro hw
  let φ := w.embedding_of_isReal hw
  have hsq : φ (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) ^ 2 = -1 := by
    rw [← map_pow, zeta_four_sq_eq_neg_one, map_neg, map_one]
  nlinarith [sq_nonneg (φ (IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)))]

private lemma cyclotomicThree_not_isReal (w : InfinitePlace (CyclotomicField 3 ℚ)) :
    ¬ w.IsReal := by
  intro hw
  let φ := w.embedding_of_isReal hw
  have hquad : φ (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) ^ 2 +
      φ (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one φ, ← map_add, zeta_three_sq_add_zeta_add_one, map_zero]
  nlinarith [sq_nonneg (2 * φ (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) + 1)]

private lemma polydiscVolumeFactor_of_totally_complex_rank_two (K : Type*) [Field K]
    [NumberField K] (hfin : Module.finrank ℚ K = 2)
    (hnot : ∀ w : InfinitePlace K, ¬ w.IsReal) :
    polydiscVolumeFactor K 2 = 2 * Real.pi ^ 2 := by
  have hrp : nrRealPlaces K = 0 := by
    classical
    have : IsEmpty { w : InfinitePlace K // w.IsReal } := ⟨fun w ↦ hnot w.1 w.2⟩
    exact Fintype.card_eq_zero
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  rw [hfin, hrp, zero_add] at hsum
  have hcp : nrComplexPlaces K = 1 := by omega
  rw [polydiscVolumeFactor_def, hrp, hcp, pow_zero, one_mul, pow_one]
  norm_num; ring

private lemma prod_rpow_mult_rank_two {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (r : ℝ) :
    (∏ w : InfinitePlace K, r ^ (w.mult * 2)) = r ^ 4 := by
  rw [Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ w : InfinitePlace K, w.mult * 2 = 4 := by
    rw [← Finset.sum_mul, InfinitePlace.sum_mult_eq, hfin]
    norm_num
  rw [hsum]

private lemma sum_mult_log_const {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (r : ℝ) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log r) = 2 * Real.log r := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hfin, Nat.cast_two]

end CyclotomicGeometryHelpers

section GaussianRankTwo

/-- Standard rank-2 Gaussian adelic Hermitian lattice $\overline{\mathbb{Z}[i]}^{\oplus 2}$
over $\mathbb{Q}(i) = \mathrm{CyclotomicField}\ 4\ \mathbb{Q}$. -/
def gaussianStandardRankTwo :
    HermitianLattice (CyclotomicField 4 ℚ) (Fin 2 → CyclotomicField 4 ℚ) :=
  HermitianLattice.standardLattice (CyclotomicField 4 ℚ) 2

/-- Definitional unfolding of `gaussianStandardRankTwo`. -/
lemma gaussianStandardRankTwo_def :
    gaussianStandardRankTwo = HermitianLattice.standardLattice (CyclotomicField 4 ℚ) 2 := by
  unfold gaussianStandardRankTwo; rfl

/-- Rescaled rank-2 Gaussian adelic Hermitian lattice $\overline{\mathbb{Z}[i]}^{\oplus 2}$
with archimedean norm scaled uniformly by `r > 0`. -/
def gaussianRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    HermitianLattice (CyclotomicField 4 ℚ) (Fin 2 → CyclotomicField 4 ℚ) :=
  gaussianStandardRankTwo.scaleMetric (fun _ ↦ r) (fun _ ↦ hr)

/-- Definitional unfolding of `gaussianRescaledRankTwo`. -/
lemma gaussianRescaledRankTwo_def (r : ℝ) (hr : 0 < r) :
    gaussianRescaledRankTwo r hr =
      gaussianStandardRankTwo.scaleMetric (fun _ ↦ r) (fun _ ↦ hr) := by
  unfold gaussianRescaledRankTwo; rfl

/-- Rank of `gaussianStandardRankTwo` is `2`. -/
@[simp]
theorem rank_gaussianStandardRankTwo : gaussianStandardRankTwo.rank = 2 := by
  rw [HermitianLattice.rank_def, Module.finrank_fin_fun]

/-- Rank of `gaussianRescaledRankTwo r hr` is `2`. -/
@[simp]
theorem rank_gaussianRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (gaussianRescaledRankTwo r hr).rank = 2 := by
  rw [HermitianLattice.rank_def, Module.finrank_fin_fun]

/-- Coordinatewise `GaussianInt` (`ℤ[i]`) membership characterization of
`gaussianStandardRankTwo`. -/
theorem mem_gaussianStandardRankTwo_lattice (x : Fin 2 → CyclotomicField 4 ℚ) :
    x ∈ gaussianStandardRankTwo.lattice ↔
      ∀ j : Fin 2, ∃ z : GaussianInt,
        algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ)
          (GaussianInt.gaussianIntEquivCyclotomicFour z) = x j := by
  rw [gaussianStandardRankTwo_def, HermitianLattice.mem_standardLattice_lattice]
  refine forall_congr' fun j ↦ ?_
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨GaussianInt.gaussianIntEquivCyclotomicFour.symm a, ?_⟩
    simpa only [RingEquiv.apply_symm_apply] using ha
  · rintro ⟨z, hz⟩
    exact ⟨GaussianInt.gaussianIntEquivCyclotomicFour z, hz⟩

/-- Covolume of `gaussianStandardRankTwo` equals `4`. -/
@[simp]
theorem covolume_gaussianStandardRankTwo :
    gaussianStandardRankTwo.covolume = 4 := by
  rw [gaussianStandardRankTwo_def, HermitianLattice.covolume_standardLattice,
    abs_discr_cyclotomicField_four, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Arakelov degree of `gaussianStandardRankTwo` equals `0`. -/
@[simp]
theorem arakelovDeg_gaussianStandardRankTwo :
    gaussianStandardRankTwo.arakelovDeg = 0 := by
  rw [HermitianLattice.arakelovDeg_def, HermitianLattice.chiHat_def,
    covolume_gaussianStandardRankTwo, rank_gaussianStandardRankTwo, abs_discr_cyclotomicField_four]
  norm_num; ring

/-- Covolume of `gaussianRescaledRankTwo r hr` equals `4 * r ^ 4`. -/
@[simp]
theorem covolume_gaussianRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (gaussianRescaledRankTwo r hr).covolume = 4 * r ^ 4 := by
  rw [gaussianRescaledRankTwo_def, HermitianLattice.covolume_scaleMetric,
    rank_gaussianStandardRankTwo, covolume_gaussianStandardRankTwo,
    prod_rpow_mult_rank_two cyclotomicFour_finrank r]
  ring

/-- Arakelov degree of `gaussianRescaledRankTwo r hr` equals `-(4 * Real.log r)`. -/
@[simp]
theorem arakelovDeg_gaussianRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (gaussianRescaledRankTwo r hr).arakelovDeg = -(4 * Real.log r) := by
  rw [gaussianRescaledRankTwo_def, HermitianLattice.arakelovDeg_scaleMetric,
    arakelovDeg_gaussianStandardRankTwo, rank_gaussianStandardRankTwo,
    sum_mult_log_const cyclotomicFour_finrank r]
  ring

/-- Arakelov slope of `gaussianRescaledRankTwo r hr` equals `-(2 * Real.log r)`. -/
@[simp]
theorem muHat_gaussianRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (gaussianRescaledRankTwo r hr).muHat = -(2 * Real.log r) := by
  rw [HermitianLattice.muHat_def, arakelovDeg_gaussianRescaledRankTwo,
    rank_gaussianRescaledRankTwo]
  norm_num; ring

/-- Naive duality covolume relation for any rank-2 adelic Hermitian lattice over
$\mathbb{Q}(i)$: $\mathrm{covol}(\overline{E}^\vee) = 16 / \mathrm{covol}(\overline{E})$. -/
theorem covolume_dual_cyclotomicFour_of_rank_two {V : Type*} [AddCommGroup V]
    [Module (CyclotomicField 4 ℚ) V] [Module (𝓞 (CyclotomicField 4 ℚ)) V]
    [IsScalarTower (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ) V]
    (E : HermitianLattice (CyclotomicField 4 ℚ) V) (hrk : E.rank = 2) :
    E.dual.covolume = 16 / E.covolume := by
  rw [HermitianLattice.covolume_dual, hrk, abs_discr_cyclotomicField_four]
  norm_num

/-- Dual covolume of `gaussianStandardRankTwo` equals `4`. -/
theorem covolume_dual_gaussianStandardRankTwo :
    gaussianStandardRankTwo.dual.covolume = 4 := by
  rw [covolume_dual_cyclotomicFour_of_rank_two _ rank_gaussianStandardRankTwo,
    covolume_gaussianStandardRankTwo]
  norm_num

/-- Dual Arakelov degree of `gaussianStandardRankTwo` negates `arakelovDeg`. -/
theorem arakelovDeg_dual_gaussianStandardRankTwo :
    gaussianStandardRankTwo.dual.arakelovDeg = -gaussianStandardRankTwo.arakelovDeg :=
  HermitianLattice.arakelovDeg_dual _

/-- Dual covolume relation `(gaussianRescaledRankTwo r hr).dual.covolume = 16 / covolume`. -/
theorem covolume_dual_gaussianRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (gaussianRescaledRankTwo r hr).dual.covolume =
      16 / (gaussianRescaledRankTwo r hr).covolume :=
  covolume_dual_cyclotomicFour_of_rank_two _ (rank_gaussianRescaledRankTwo r hr)

/-- Dual Arakelov degree of `gaussianRescaledRankTwo r hr` negates `arakelovDeg`. -/
theorem arakelovDeg_dual_gaussianRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (gaussianRescaledRankTwo r hr).dual.arakelovDeg =
      -(gaussianRescaledRankTwo r hr).arakelovDeg :=
  HermitianLattice.arakelovDeg_dual _

/-- Explicit nonzero small section `(1, 0)` of `gaussianStandardRankTwo` at radius `1`. -/
theorem exists_nonzero_smallSections_gaussianStandardRankTwo :
    ∃ v : gaussianStandardRankTwo.lattice,
      v ≠ 0 ∧ v ∈ gaussianStandardRankTwo.smallSections 1 := by
  let v₀ : Fin 2 → CyclotomicField 4 ℚ := ![1, 0]
  have hv₀_mem : v₀ ∈ gaussianStandardRankTwo.lattice := by
    rw [gaussianStandardRankTwo_def, HermitianLattice.mem_standardLattice_lattice]
    intro j
    fin_cases j
    · exact ⟨1, by simp [v₀]⟩
    · exact ⟨0, by simp [v₀]⟩
  have hv₀_ne : (⟨v₀, hv₀_mem⟩ : gaussianStandardRankTwo.lattice) ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [v₀] at h0
  refine ⟨⟨v₀, hv₀_mem⟩, hv₀_ne, ?_⟩
  rw [HermitianLattice.mem_smallSections]
  intro w
  change gaussianStandardRankTwo.placeNorm w v₀ ≤ 1
  rw [← sq_le_sq₀ (HermitianLattice.placeNorm_nonneg _ w _) zero_le_one]
  have hsq : gaussianStandardRankTwo.placeNorm w v₀ ^ 2 =
      ∑ j : Fin 2, w (v₀ j) ^ 2 := by
    rw [gaussianStandardRankTwo_def, HermitianLattice.placeNorm_standardLattice_sq]
  rw [hsq]
  simp [v₀, Fin.sum_univ_two]

/-- `gaussianStandardRankTwo` has strictly more than one radius-1 small section. -/
theorem one_lt_smallSectionCount_gaussianStandardRankTwo :
    1 < gaussianStandardRankTwo.smallSectionCount 1 := by
  classical
  obtain ⟨v, hv0, hv_mem⟩ := exists_nonzero_smallSections_gaussianStandardRankTwo
  have hsub : ({0, v} : Finset gaussianStandardRankTwo.lattice) ⊆
      (gaussianStandardRankTwo.finite_smallSections 1).toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact gaussianStandardRankTwo.zero_mem_smallSections zero_le_one
    · exact hv_mem
  have hcard : ({0, v} : Finset gaussianStandardRankTwo.lattice).card = 2 :=
    Finset.card_pair hv0.symm
  rw [HermitianLattice.smallSectionCount_eq_card_toFinset]
  exact lt_of_lt_of_le (by omega) (Finset.card_le_card hsub)

/-- For `0 < r ≤ 1`, `gaussianRescaledRankTwo r hr` has strictly more than one radius-1 small
section. -/
theorem one_lt_smallSectionCount_gaussianRescaledRankTwo_of_le_one {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : 1 < (gaussianRescaledRankTwo r hr).smallSectionCount 1 := by
  classical
  let v₀ : Fin 2 → CyclotomicField 4 ℚ := ![1, 0]
  have hv₀_mem : v₀ ∈ (gaussianRescaledRankTwo r hr).lattice := by
    rw [gaussianRescaledRankTwo_def, HermitianLattice.scaleMetric_lattice,
      gaussianStandardRankTwo_def, HermitianLattice.mem_standardLattice_lattice]
    intro j
    fin_cases j
    · exact ⟨1, by simp [v₀]⟩
    · exact ⟨0, by simp [v₀]⟩
  let v : (gaussianRescaledRankTwo r hr).lattice := ⟨v₀, hv₀_mem⟩
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [v, v₀] at h0
  have hv_small : v ∈ (gaussianRescaledRankTwo r hr).smallSections 1 := by
    rw [HermitianLattice.mem_smallSections]
    intro w
    change (gaussianRescaledRankTwo r hr).placeNorm w v₀ ≤ 1
    have hsc : (gaussianRescaledRankTwo r hr).placeNorm w v₀ =
        r * gaussianStandardRankTwo.placeNorm w v₀ := by
      rw [gaussianRescaledRankTwo_def, HermitianLattice.placeNorm_scaleMetric]
    have hstd : gaussianStandardRankTwo.placeNorm w v₀ = 1 := by
      have hsq : gaussianStandardRankTwo.placeNorm w v₀ ^ 2 = 1 := by
        rw [gaussianStandardRankTwo_def, HermitianLattice.placeNorm_standardLattice_sq]
        simp [v₀, Fin.sum_univ_two]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by
        linarith [HermitianLattice.placeNorm_nonneg gaussianStandardRankTwo w v₀])
    simpa [hsc, hstd] using hr1
  have hsub : ({0, v} : Finset (gaussianRescaledRankTwo r hr).lattice) ⊆
      ((gaussianRescaledRankTwo r hr).finite_smallSections 1).toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (gaussianRescaledRankTwo r hr).zero_mem_smallSections zero_le_one
    · exact hv_small
  have hcard : ({0, v} : Finset (gaussianRescaledRankTwo r hr).lattice).card = 2 :=
    Finset.card_pair hv0.symm
  rw [HermitianLattice.smallSectionCount_eq_card_toFinset]
  exact lt_of_lt_of_le (by omega) (Finset.card_le_card hsub)

/-- Bombieri–Vaaler linearly independent small sections on `gaussianRescaledRankTwo r hr`. -/
theorem exists_linearIndependent_smallSections_gaussianRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    ∃ v : Fin 2 → (gaussianRescaledRankTwo r hr).lattice,
      LinearIndependent (CyclotomicField 4 ℚ) (fun k ↦ (v k : Fin 2 → CyclotomicField 4 ℚ)) ∧
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
            (gaussianRescaledRankTwo r hr).placeNorm w (v k : Fin 2 → CyclotomicField 4 ℚ))) ^
          2 ≤
        32 * r ^ 4 / Real.pi ^ 2 := by
  have hrk : (gaussianRescaledRankTwo r hr).rank = 2 := rank_gaussianRescaledRankTwo r hr
  obtain ⟨v, hv_li, hbd⟩ :=
    (gaussianRescaledRankTwo r hr).exists_linearIndependent_smallSections_prod_supNorm_le
      (by rw [hrk]; omega)
  let e : Fin 2 ≃ Fin (gaussianRescaledRankTwo r hr).rank := finCongr hrk.symm
  refine ⟨fun k ↦ v (e k), hv_li.comp e e.injective, ?_⟩
  have hprod :
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
            (gaussianRescaledRankTwo r hr).placeNorm w
              (v (e k) : Fin 2 → CyclotomicField 4 ℚ))) ^ 2 =
      ∏ k : Fin (gaussianRescaledRankTwo r hr).rank,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
            (gaussianRescaledRankTwo r hr).placeNorm w (v k : Fin 2 → CyclotomicField 4 ℚ))) ^
          Module.finrank ℚ (CyclotomicField 4 ℚ) := by
    rw [cyclotomicFour_finrank]
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [hprod]
  refine hbd.trans_eq ?_
  rw [hrk, cyclotomicFour_finrank, covolume_gaussianRescaledRankTwo r hr,
    polydiscVolumeFactor_of_totally_complex_rank_two _ cyclotomicFour_finrank
      cyclotomicFour_not_isReal]
  ring

/-- Instantiated witness for rank-2 Gaussian Hermitian lattices over `CyclotomicField 4 ℚ`:
exhibits both `gaussianStandardRankTwo` and `gaussianRescaledRankTwo (1 / 2)` with exact
covolumes, nonzero arithmetic degree, dual-lattice degree negation and covolumes, nontrivial
small sections, and Bombieri–Vaaler linearly independent small sections. -/
private theorem gaussian_rank_two_witness :
    gaussianStandardRankTwo.rank = 2 ∧
    gaussianStandardRankTwo.covolume = 4 ∧
    gaussianStandardRankTwo.arakelovDeg = 0 ∧
    gaussianStandardRankTwo.dual.covolume = 4 ∧
    gaussianStandardRankTwo.dual.arakelovDeg = -gaussianStandardRankTwo.arakelovDeg ∧
    1 < gaussianStandardRankTwo.smallSectionCount 1 ∧
    (gaussianRescaledRankTwo (1 / 2) (by norm_num)).rank = 2 ∧
    (gaussianRescaledRankTwo (1 / 2) (by norm_num)).covolume = 1 / 4 ∧
    (gaussianRescaledRankTwo (1 / 2) (by norm_num)).arakelovDeg = 4 * Real.log 2 ∧
    (gaussianRescaledRankTwo (1 / 2) (by norm_num)).arakelovDeg ≠ 0 ∧
    (gaussianRescaledRankTwo (1 / 2) (by norm_num)).dual.arakelovDeg = -(4 * Real.log 2) ∧
    (gaussianRescaledRankTwo (1 / 2) (by norm_num)).dual.covolume = 64 ∧
    1 < (gaussianRescaledRankTwo (1 / 2) (by norm_num)).smallSectionCount 1 ∧
    ∃ v : Fin 2 → (gaussianRescaledRankTwo (1 / 2) (by norm_num)).lattice,
      LinearIndependent (CyclotomicField 4 ℚ) (fun k ↦ (v k : Fin 2 → CyclotomicField 4 ℚ)) ∧
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
            (gaussianRescaledRankTwo (1 / 2) (by norm_num)).placeNorm w
              (v k : Fin 2 → CyclotomicField 4 ℚ))) ^ 2 ≤
        2 / Real.pi ^ 2 := by
  have hcov : (gaussianRescaledRankTwo (1 / 2) (by norm_num)).covolume = 1 / 4 := by
    rw [covolume_gaussianRescaledRankTwo]; norm_num
  have hdeg : (gaussianRescaledRankTwo (1 / 2) (by norm_num)).arakelovDeg = 4 * Real.log 2 := by
    rw [arakelovDeg_gaussianRescaledRankTwo, one_div, Real.log_inv]; ring
  have hdeg_ne : (gaussianRescaledRankTwo (1 / 2) (by norm_num)).arakelovDeg ≠ 0 := by
    rw [hdeg]
    exact mul_ne_zero (by norm_num) (Real.log_pos one_lt_two).ne'
  have hdual_deg : (gaussianRescaledRankTwo (1 / 2) (by norm_num)).dual.arakelovDeg =
      -(4 * Real.log 2) := by
    rw [arakelovDeg_dual_gaussianRescaledRankTwo, hdeg]
  have hdual_cov : (gaussianRescaledRankTwo (1 / 2) (by norm_num)).dual.covolume = 64 := by
    rw [covolume_dual_gaussianRescaledRankTwo, hcov]; norm_num
  obtain ⟨v, hv_li, hv_bd⟩ :=
    exists_linearIndependent_smallSections_gaussianRescaledRankTwo (1 / 2) (by norm_num)
  have hv_bd' :
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 4 ℚ) ↦
            (gaussianRescaledRankTwo (1 / 2) (by norm_num)).placeNorm w
              (v k : Fin 2 → CyclotomicField 4 ℚ))) ^ 2 ≤
        2 / Real.pi ^ 2 := by
    refine hv_bd.trans_eq (by ring)
  exact ⟨rank_gaussianStandardRankTwo, covolume_gaussianStandardRankTwo,
    arakelovDeg_gaussianStandardRankTwo, covolume_dual_gaussianStandardRankTwo,
    arakelovDeg_dual_gaussianStandardRankTwo, one_lt_smallSectionCount_gaussianStandardRankTwo,
    rank_gaussianRescaledRankTwo _ _, hcov, hdeg, hdeg_ne, hdual_deg, hdual_cov,
    one_lt_smallSectionCount_gaussianRescaledRankTwo_of_le_one (by norm_num) (by norm_num),
    ⟨v, hv_li, hv_bd'⟩⟩

end GaussianRankTwo

section EisensteinRankTwo

/-- Standard rank-2 Eisenstein adelic Hermitian lattice $\overline{\mathbb{Z}[\omega]}^{\oplus 2}$
over $\mathbb{Q}(\zeta_3) = \mathrm{CyclotomicField}\ 3\ \mathbb{Q}$. -/
def eisensteinStandardRankTwo :
    HermitianLattice (CyclotomicField 3 ℚ) (Fin 2 → CyclotomicField 3 ℚ) :=
  HermitianLattice.standardLattice (CyclotomicField 3 ℚ) 2

/-- Definitional unfolding of `eisensteinStandardRankTwo`. -/
lemma eisensteinStandardRankTwo_def :
    eisensteinStandardRankTwo = HermitianLattice.standardLattice (CyclotomicField 3 ℚ) 2 := by
  unfold eisensteinStandardRankTwo; rfl

/-- Rescaled rank-2 Eisenstein adelic Hermitian lattice
$\overline{\mathbb{Z}[\omega]}^{\oplus 2}$ with archimedean norm scaled uniformly by `r > 0`. -/
def eisensteinRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    HermitianLattice (CyclotomicField 3 ℚ) (Fin 2 → CyclotomicField 3 ℚ) :=
  eisensteinStandardRankTwo.scaleMetric (fun _ ↦ r) (fun _ ↦ hr)

/-- Definitional unfolding of `eisensteinRescaledRankTwo`. -/
lemma eisensteinRescaledRankTwo_def (r : ℝ) (hr : 0 < r) :
    eisensteinRescaledRankTwo r hr =
      eisensteinStandardRankTwo.scaleMetric (fun _ ↦ r) (fun _ ↦ hr) := by
  unfold eisensteinRescaledRankTwo; rfl

/-- Rank of `eisensteinStandardRankTwo` is `2`. -/
@[simp]
theorem rank_eisensteinStandardRankTwo : eisensteinStandardRankTwo.rank = 2 := by
  rw [HermitianLattice.rank_def, Module.finrank_fin_fun]

/-- Rank of `eisensteinRescaledRankTwo r hr` is `2`. -/
@[simp]
theorem rank_eisensteinRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (eisensteinRescaledRankTwo r hr).rank = 2 := by
  rw [HermitianLattice.rank_def, Module.finrank_fin_fun]

/-- Coordinatewise `EisensteinInt` (`ℤ[ω]`) membership characterization of
`eisensteinStandardRankTwo`. -/
theorem mem_eisensteinStandardRankTwo_lattice (x : Fin 2 → CyclotomicField 3 ℚ) :
    x ∈ eisensteinStandardRankTwo.lattice ↔
      ∀ j : Fin 2, ∃ z : EisensteinInt,
        algebraMap (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)
          (eisensteinRingOfIntegersEquiv z) = x j := by
  rw [eisensteinStandardRankTwo_def, HermitianLattice.mem_standardLattice_lattice]
  refine forall_congr' fun j ↦ ?_
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨eisensteinRingOfIntegersEquiv.symm a, ?_⟩
    simpa only [RingEquiv.apply_symm_apply] using ha
  · rintro ⟨z, hz⟩
    exact ⟨eisensteinRingOfIntegersEquiv z, hz⟩

/-- Covolume of `eisensteinStandardRankTwo` equals `3`. -/
@[simp]
theorem covolume_eisensteinStandardRankTwo :
    eisensteinStandardRankTwo.covolume = 3 := by
  rw [eisensteinStandardRankTwo_def, HermitianLattice.covolume_standardLattice,
    abs_discr_cyclotomicField_three, Real.sq_sqrt (by norm_num)]

/-- Arakelov degree of `eisensteinStandardRankTwo` equals `0`. -/
@[simp]
theorem arakelovDeg_eisensteinStandardRankTwo :
    eisensteinStandardRankTwo.arakelovDeg = 0 := by
  rw [HermitianLattice.arakelovDeg_def, HermitianLattice.chiHat_def,
    covolume_eisensteinStandardRankTwo, rank_eisensteinStandardRankTwo,
    abs_discr_cyclotomicField_three]
  norm_num; ring

/-- Covolume of `eisensteinRescaledRankTwo r hr` equals `3 * r ^ 4`. -/
@[simp]
theorem covolume_eisensteinRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (eisensteinRescaledRankTwo r hr).covolume = 3 * r ^ 4 := by
  rw [eisensteinRescaledRankTwo_def, HermitianLattice.covolume_scaleMetric,
    rank_eisensteinStandardRankTwo, covolume_eisensteinStandardRankTwo,
    prod_rpow_mult_rank_two cyclotomicThree_finrank r]
  ring

/-- Arakelov degree of `eisensteinRescaledRankTwo r hr` equals `-(4 * Real.log r)`. -/
@[simp]
theorem arakelovDeg_eisensteinRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (eisensteinRescaledRankTwo r hr).arakelovDeg = -(4 * Real.log r) := by
  rw [eisensteinRescaledRankTwo_def, HermitianLattice.arakelovDeg_scaleMetric,
    arakelovDeg_eisensteinStandardRankTwo, rank_eisensteinStandardRankTwo,
    sum_mult_log_const cyclotomicThree_finrank r]
  ring

/-- Arakelov slope of `eisensteinRescaledRankTwo r hr` equals `-(2 * Real.log r)`. -/
@[simp]
theorem muHat_eisensteinRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (eisensteinRescaledRankTwo r hr).muHat = -(2 * Real.log r) := by
  rw [HermitianLattice.muHat_def, arakelovDeg_eisensteinRescaledRankTwo,
    rank_eisensteinRescaledRankTwo]
  norm_num; ring

/-- Naive duality covolume relation for any rank-2 adelic Hermitian lattice over
$\mathbb{Q}(\zeta_3)$: $\mathrm{covol}(\overline{E}^\vee) = 9 / \mathrm{covol}(\overline{E})$. -/
theorem covolume_dual_cyclotomicThree_of_rank_two {V : Type*} [AddCommGroup V]
    [Module (CyclotomicField 3 ℚ) V] [Module (𝓞 (CyclotomicField 3 ℚ)) V]
    [IsScalarTower (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ) V]
    (E : HermitianLattice (CyclotomicField 3 ℚ) V) (hrk : E.rank = 2) :
    E.dual.covolume = 9 / E.covolume := by
  rw [HermitianLattice.covolume_dual, hrk, abs_discr_cyclotomicField_three]
  norm_num

/-- Dual covolume of `eisensteinStandardRankTwo` equals `3`. -/
theorem covolume_dual_eisensteinStandardRankTwo :
    eisensteinStandardRankTwo.dual.covolume = 3 := by
  rw [covolume_dual_cyclotomicThree_of_rank_two _ rank_eisensteinStandardRankTwo,
    covolume_eisensteinStandardRankTwo]
  norm_num

/-- Dual Arakelov degree of `eisensteinStandardRankTwo` negates `arakelovDeg`. -/
theorem arakelovDeg_dual_eisensteinStandardRankTwo :
    eisensteinStandardRankTwo.dual.arakelovDeg = -eisensteinStandardRankTwo.arakelovDeg :=
  HermitianLattice.arakelovDeg_dual _

/-- Dual covolume relation `(eisensteinRescaledRankTwo r hr).dual.covolume = 9 / covolume`. -/
theorem covolume_dual_eisensteinRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (eisensteinRescaledRankTwo r hr).dual.covolume =
      9 / (eisensteinRescaledRankTwo r hr).covolume :=
  covolume_dual_cyclotomicThree_of_rank_two _ (rank_eisensteinRescaledRankTwo r hr)

/-- Dual Arakelov degree of `eisensteinRescaledRankTwo r hr` negates `arakelovDeg`. -/
theorem arakelovDeg_dual_eisensteinRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    (eisensteinRescaledRankTwo r hr).dual.arakelovDeg =
      -(eisensteinRescaledRankTwo r hr).arakelovDeg :=
  HermitianLattice.arakelovDeg_dual _

/-- Explicit nonzero small section `(1, 0)` of `eisensteinStandardRankTwo` at radius `1`. -/
theorem exists_nonzero_smallSections_eisensteinStandardRankTwo :
    ∃ v : eisensteinStandardRankTwo.lattice,
      v ≠ 0 ∧ v ∈ eisensteinStandardRankTwo.smallSections 1 := by
  let v₀ : Fin 2 → CyclotomicField 3 ℚ := ![1, 0]
  have hv₀_mem : v₀ ∈ eisensteinStandardRankTwo.lattice := by
    rw [eisensteinStandardRankTwo_def, HermitianLattice.mem_standardLattice_lattice]
    intro j
    fin_cases j
    · exact ⟨1, by simp [v₀]⟩
    · exact ⟨0, by simp [v₀]⟩
  have hv₀_ne : (⟨v₀, hv₀_mem⟩ : eisensteinStandardRankTwo.lattice) ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [v₀] at h0
  refine ⟨⟨v₀, hv₀_mem⟩, hv₀_ne, ?_⟩
  rw [HermitianLattice.mem_smallSections]
  intro w
  change eisensteinStandardRankTwo.placeNorm w v₀ ≤ 1
  rw [← sq_le_sq₀ (HermitianLattice.placeNorm_nonneg _ w _) zero_le_one]
  have hsq : eisensteinStandardRankTwo.placeNorm w v₀ ^ 2 =
      ∑ j : Fin 2, w (v₀ j) ^ 2 := by
    rw [eisensteinStandardRankTwo_def, HermitianLattice.placeNorm_standardLattice_sq]
  rw [hsq]
  simp [v₀, Fin.sum_univ_two]

/-- `eisensteinStandardRankTwo` has strictly more than one radius-1 small section. -/
theorem one_lt_smallSectionCount_eisensteinStandardRankTwo :
    1 < eisensteinStandardRankTwo.smallSectionCount 1 := by
  classical
  obtain ⟨v, hv0, hv_mem⟩ := exists_nonzero_smallSections_eisensteinStandardRankTwo
  have hsub : ({0, v} : Finset eisensteinStandardRankTwo.lattice) ⊆
      (eisensteinStandardRankTwo.finite_smallSections 1).toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact eisensteinStandardRankTwo.zero_mem_smallSections zero_le_one
    · exact hv_mem
  have hcard : ({0, v} : Finset eisensteinStandardRankTwo.lattice).card = 2 :=
    Finset.card_pair hv0.symm
  rw [HermitianLattice.smallSectionCount_eq_card_toFinset]
  exact lt_of_lt_of_le (by omega) (Finset.card_le_card hsub)

/-- For `0 < r ≤ 1`, `eisensteinRescaledRankTwo r hr` has strictly more than one radius-1 small
section. -/
theorem one_lt_smallSectionCount_eisensteinRescaledRankTwo_of_le_one {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : 1 < (eisensteinRescaledRankTwo r hr).smallSectionCount 1 := by
  classical
  let v₀ : Fin 2 → CyclotomicField 3 ℚ := ![1, 0]
  have hv₀_mem : v₀ ∈ (eisensteinRescaledRankTwo r hr).lattice := by
    rw [eisensteinRescaledRankTwo_def, HermitianLattice.scaleMetric_lattice,
      eisensteinStandardRankTwo_def, HermitianLattice.mem_standardLattice_lattice]
    intro j
    fin_cases j
    · exact ⟨1, by simp [v₀]⟩
    · exact ⟨0, by simp [v₀]⟩
  let v : (eisensteinRescaledRankTwo r hr).lattice := ⟨v₀, hv₀_mem⟩
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [v, v₀] at h0
  have hv_small : v ∈ (eisensteinRescaledRankTwo r hr).smallSections 1 := by
    rw [HermitianLattice.mem_smallSections]
    intro w
    change (eisensteinRescaledRankTwo r hr).placeNorm w v₀ ≤ 1
    have hsc : (eisensteinRescaledRankTwo r hr).placeNorm w v₀ =
        r * eisensteinStandardRankTwo.placeNorm w v₀ := by
      rw [eisensteinRescaledRankTwo_def, HermitianLattice.placeNorm_scaleMetric]
    have hstd : eisensteinStandardRankTwo.placeNorm w v₀ = 1 := by
      have hsq : eisensteinStandardRankTwo.placeNorm w v₀ ^ 2 = 1 := by
        rw [eisensteinStandardRankTwo_def, HermitianLattice.placeNorm_standardLattice_sq]
        simp [v₀, Fin.sum_univ_two]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by
        linarith [HermitianLattice.placeNorm_nonneg eisensteinStandardRankTwo w v₀])
    simpa [hsc, hstd] using hr1
  have hsub : ({0, v} : Finset (eisensteinRescaledRankTwo r hr).lattice) ⊆
      ((eisensteinRescaledRankTwo r hr).finite_smallSections 1).toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (eisensteinRescaledRankTwo r hr).zero_mem_smallSections zero_le_one
    · exact hv_small
  have hcard : ({0, v} : Finset (eisensteinRescaledRankTwo r hr).lattice).card = 2 :=
    Finset.card_pair hv0.symm
  rw [HermitianLattice.smallSectionCount_eq_card_toFinset]
  exact lt_of_lt_of_le (by omega) (Finset.card_le_card hsub)

/-- Bombieri–Vaaler linearly independent small sections on `eisensteinRescaledRankTwo r hr`. -/
theorem exists_linearIndependent_smallSections_eisensteinRescaledRankTwo (r : ℝ) (hr : 0 < r) :
    ∃ v : Fin 2 → (eisensteinRescaledRankTwo r hr).lattice,
      LinearIndependent (CyclotomicField 3 ℚ) (fun k ↦ (v k : Fin 2 → CyclotomicField 3 ℚ)) ∧
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 3 ℚ) ↦
            (eisensteinRescaledRankTwo r hr).placeNorm w (v k : Fin 2 → CyclotomicField 3 ℚ))) ^
          2 ≤
        24 * r ^ 4 / Real.pi ^ 2 := by
  have hrk : (eisensteinRescaledRankTwo r hr).rank = 2 := rank_eisensteinRescaledRankTwo r hr
  obtain ⟨v, hv_li, hbd⟩ :=
    (eisensteinRescaledRankTwo r hr).exists_linearIndependent_smallSections_prod_supNorm_le
      (by rw [hrk]; omega)
  let e : Fin 2 ≃ Fin (eisensteinRescaledRankTwo r hr).rank := finCongr hrk.symm
  refine ⟨fun k ↦ v (e k), hv_li.comp e e.injective, ?_⟩
  have hprod :
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 3 ℚ) ↦
            (eisensteinRescaledRankTwo r hr).placeNorm w
              (v (e k) : Fin 2 → CyclotomicField 3 ℚ))) ^ 2 =
      ∏ k : Fin (eisensteinRescaledRankTwo r hr).rank,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 3 ℚ) ↦
            (eisensteinRescaledRankTwo r hr).placeNorm w (v k : Fin 2 → CyclotomicField 3 ℚ))) ^
          Module.finrank ℚ (CyclotomicField 3 ℚ) := by
    rw [cyclotomicThree_finrank]
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [hprod]
  refine hbd.trans_eq ?_
  rw [hrk, cyclotomicThree_finrank, covolume_eisensteinRescaledRankTwo r hr,
    polydiscVolumeFactor_of_totally_complex_rank_two _ cyclotomicThree_finrank
      cyclotomicThree_not_isReal]
  ring

/-- Instantiated witness for rank-2 Eisenstein Hermitian lattices over `CyclotomicField 3 ℚ`:
exhibits both `eisensteinStandardRankTwo` and `eisensteinRescaledRankTwo (1 / 2)` with exact
covolumes, nonzero arithmetic degree, dual-lattice degree negation and covolumes, nontrivial
small sections, and Bombieri–Vaaler linearly independent small sections. -/
private theorem eisenstein_rank_two_witness :
    eisensteinStandardRankTwo.rank = 2 ∧
    eisensteinStandardRankTwo.covolume = 3 ∧
    eisensteinStandardRankTwo.arakelovDeg = 0 ∧
    eisensteinStandardRankTwo.dual.covolume = 3 ∧
    eisensteinStandardRankTwo.dual.arakelovDeg = -eisensteinStandardRankTwo.arakelovDeg ∧
    1 < eisensteinStandardRankTwo.smallSectionCount 1 ∧
    (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).rank = 2 ∧
    (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).covolume = 3 / 16 ∧
    (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).arakelovDeg = 4 * Real.log 2 ∧
    (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).arakelovDeg ≠ 0 ∧
    (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).dual.arakelovDeg = -(4 * Real.log 2) ∧
    (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).dual.covolume = 48 ∧
    1 < (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).smallSectionCount 1 ∧
    ∃ v : Fin 2 → (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).lattice,
      LinearIndependent (CyclotomicField 3 ℚ) (fun k ↦ (v k : Fin 2 → CyclotomicField 3 ℚ)) ∧
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 3 ℚ) ↦
            (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).placeNorm w
              (v k : Fin 2 → CyclotomicField 3 ℚ))) ^ 2 ≤
        (3 / 2 : ℝ) / Real.pi ^ 2 := by
  have hcov : (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).covolume = 3 / 16 := by
    rw [covolume_eisensteinRescaledRankTwo]; norm_num
  have hdeg : (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).arakelovDeg = 4 * Real.log 2 := by
    rw [arakelovDeg_eisensteinRescaledRankTwo, one_div, Real.log_inv]; ring
  have hdeg_ne : (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).arakelovDeg ≠ 0 := by
    rw [hdeg]
    exact mul_ne_zero (by norm_num) (Real.log_pos one_lt_two).ne'
  have hdual_deg : (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).dual.arakelovDeg =
      -(4 * Real.log 2) := by
    rw [arakelovDeg_dual_eisensteinRescaledRankTwo, hdeg]
  have hdual_cov : (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).dual.covolume = 48 := by
    rw [covolume_dual_eisensteinRescaledRankTwo, hcov]; norm_num
  obtain ⟨v, hv_li, hv_bd⟩ :=
    exists_linearIndependent_smallSections_eisensteinRescaledRankTwo (1 / 2) (by norm_num)
  have hv_bd' :
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace (CyclotomicField 3 ℚ) ↦
            (eisensteinRescaledRankTwo (1 / 2) (by norm_num)).placeNorm w
              (v k : Fin 2 → CyclotomicField 3 ℚ))) ^ 2 ≤
        (3 / 2 : ℝ) / Real.pi ^ 2 := by
    refine hv_bd.trans_eq (by ring)
  exact ⟨rank_eisensteinStandardRankTwo, covolume_eisensteinStandardRankTwo,
    arakelovDeg_eisensteinStandardRankTwo, covolume_dual_eisensteinStandardRankTwo,
    arakelovDeg_dual_eisensteinStandardRankTwo, one_lt_smallSectionCount_eisensteinStandardRankTwo,
    rank_eisensteinRescaledRankTwo _ _, hcov, hdeg, hdeg_ne, hdual_deg, hdual_cov,
    one_lt_smallSectionCount_eisensteinRescaledRankTwo_of_le_one (by norm_num) (by norm_num),
    ⟨v, hv_li, hv_bd'⟩⟩

end EisensteinRankTwo

end PaperLib.AlgebraicGeometry.Hermitian
