module

public import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FrobeniusPeriodicBundle
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero

import TauCeti.AlgebraicGeometry.Curves.Cohomology

/-!
# Frobenius-Periodic Vector Bundles, `Pic⁰` Torsion, and Möbius Period Counting

For a scheme $X$ in prime characteristic $p$ (so that $p = 0$ in $\Gamma(X, \top)$), pullback along
the absolute Frobenius endomorphism $F_X : X \to X$ acts on fixed-rank vector-bundle isomorphism
classes $\mathrm{Vect}_r(X)$, raising line-bundle classes in $\mathrm{Pic}(X)$ to their $p$-th
tensor powers and preserving the étale-trivializable locus
$\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(X)$. Building on the foundational definitions and power laws
in `VectorBundle.EtaleVectorBundleDescent.FixedRankBundle`,
`VectorBundle.EtaleVectorBundleDescent.FrobeniusPeriodicBundle`,
and `TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero`, this module establishes:

* the fixed-point $(p^n - 1)$-torsion criterion $(F_X^{(n)})^*(a) = a \iff a^{p^n - 1} = 1$ in
  $\mathrm{Pic}(X)$ and on $\mathrm{Vect}_1(X)$, together with the canonical identifications of
  $F_X^{(n)}$-fixed line-bundle classes and $\mathrm{Per}_1^{\mid n}(X)$ with
  $\mathrm{Pic}^0(X)[p^n - 1]$ for $n > 0$ on proper integral curves whose codimension-one stalks
  are discrete valuation rings;
* invariance of `FixedRank.IsEtaleTrivializable` under $\mathcal{O}_X$-module isomorphisms and the
  restricted pullback and direct-sum maps on $\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(X)$;
* the minimal-period divisibility criterion for $(F_X^*)^{[n]}(c) = c$, the Lange–Stuhler
  cardinality identity on $\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(X)$ when every class in
  $\mathrm{Per}_r^{\mid n}(X)$ is étale-trivializable, finiteness inheritance along divisors, the
  divisor-sum partition $N_r^{\mid m}(X) = \sum_{t \mid m} N_r^{= t}(X)$, and Möbius inversion for
  $N_r^{= n}(X)$ in $\mathbb{Z}$ and $\mathbb{Q}$;
* rank-$0$ period-count formulas and `[Nontrivial]` positive and negative Frobenius-periodicity
  witnesses on $\mathbb{P}^1_{\mathbb{F}_p}$.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_iterateFrobenius_eq_self_iff`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.iterate_pullback_frobenius_eq_self_iff`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.iterate_frobeniusPullback_rank_one_eq_self_iff`:
  $(p^n - 1)$-torsion characterization of $n$-fold Frobenius fixed classes in $\mathrm{Pic}(X)$ and
  $\mathrm{Vect}_1(X)$.
* `TauCeti.AlgebraicGeometry.instFiniteDimensionalCohomologyTrivialOfIsCurveOver`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.iterateFrobeniusFixedEquivPicZeroTorsion`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.iterateFrobeniusFixedEquivCurvePicZeroTorsion`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.periodDividingSetRankOneEquivPicZeroTorsion`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.periodDividingSetRankOneEquivCurvePicZeroTorsion`:
  canonical bijections between $F_X^{(n)}$-fixed line-bundle / rank-one vector-bundle classes and
  $\mathrm{Pic}^0(X)[p^n - 1]$.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isEtaleTrivializable_congr_obj`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.etaleTrivializablePullback`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.etaleTrivializableDirectSum`:
  sheaf-isomorphism invariance and restricted pullback and direct sum on
  `etaleTrivializableSet`.
* `TauCeti.AlgebraicGeometry.VectorBundleClass.minimalFrobeniusPeriod_one`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.iterate_frobeniusPullback_eq_self_iff`,
  `VectorBundleClass.mem_periodDividingSet_iff_minimalFrobeniusPeriod_dvd` (in
  `TauCeti.AlgebraicGeometry`),
  `TauCeti.AlgebraicGeometry.VectorBundleClass.natCard_etaleTrivializableFrobeniusFixed_eq`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.finite_periodDividingSet_of_dvd`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.finite_exactPeriodSet_of_dvd`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.periodDividingCount_eq_sum_exactPeriodCount`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.exactPeriodCount_intCast_eq_sum_moebius_mul`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.exactPeriodCount_ratCast_eq_sum_moebius_mul`:
  Lange–Stuhler cardinality reduction, divisor-sum partition, and Möbius inversion in $\mathbb{Z}$
  and $\mathbb{Q}$.
* `TauCeti.AlgebraicGeometry.VectorBundleClass.periodDividingCount_rank_zero`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.exactPeriodCount_rank_zero_one`,
  `TauCeti.AlgebraicGeometry.VectorBundleClass.exactPeriodCount_rank_zero_of_one_lt`,
  `TauCeti.AlgebraicGeometry.projectiveLine.minimalFrobeniusPeriod_one_zmod`,
  `TauCeti.AlgebraicGeometry.projectiveLine.not_isFrobeniusPeriodic_twistingSheafClass_one_zmod`,
  `TauCeti.AlgebraicGeometry.projectiveLine.exists_isFrobeniusPeriodic_witnesses_zmod`:
  rank-$0$ counts and $\mathbb{P}^1_{\mathbb{F}_p}$ witnesses.
-/

public section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open PaperLib.AlgebraicGeometry (VectorBundleClass)

noncomputable section

/-! ### 1. Frobenius fixed line bundles and `Pic⁰(X)[p^n - 1]` on curves -/

/-- On a proper integral curve $X$ over a field $k$ whose codimension-one local rings are discrete
valuation rings, every cohomology group $H^i(X, \mathcal{O}_X)$ of the trivial invertible sheaf is
finite-dimensional over $k$. -/
instance instFiniteDimensionalCohomologyTrivialOfIsCurveOver (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))] (i : ℕ) :
    FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj i) := by
  have htriv : ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)).obj =
      (InvertibleSheaf.trivial X).obj := ObjectProperty.ιOfLE_obj_obj _ _
  exact htriv ▸ Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k
    ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)).obj i

private lemma prime_pow_sub_one_cast_ne_zero (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ n - 1 : ℕ) : ℤ) ≠ 0 := by
  have h2 : 2 ≤ p ^ n :=
    (pow_one 2).symm.trans_le ((Nat.pow_le_pow_right (by decide) hn).trans
      (Nat.pow_le_pow_left hp.out.two_le n))
  exact Nat.cast_ne_zero.mpr (by omega)

namespace LineBundleClass

section FrobeniusFixed

variable {X : Scheme.{u}}

/-- On a scheme $X$ in which the prime $p$ vanishes globally, for every $n \in \mathbb{N}$ (since
$p^n \ge 1$) a line-bundle class $a \in \mathrm{Pic}(X)$ is fixed by pullback along the $n$-fold
absolute Frobenius $F_X^{(n)} : X \to X$ if and only if $a^{p^n - 1} = 1$ in $\mathrm{Pic}(X)$. -/
theorem pullback_iterateFrobenius_eq_self_iff (p : ℕ) [hp : Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (a : LineBundleClass X) :
    pullback (X.iterateFrobenius p hX n) a = a ↔ a ^ (p ^ n - 1) = 1 := by
  rw [PaperLib.AlgebraicGeometry.LineBundleClass.pullback_iterateFrobenius]
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
  have hpow : a ^ (p ^ n) = a ^ (p ^ n - 1) * a := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]
  rw [hpow]
  exact ⟨fun h ↦ mul_right_cancel (h.trans (one_mul a).symm), fun h ↦ by rw [h, one_mul]⟩

/-- On a scheme $X$ in which the prime $p$ vanishes globally, for every $n \in \mathbb{N}$ a
line-bundle class $a \in \mathrm{Pic}(X)$ is fixed by the $n$-th iterate of single-step absolute
Frobenius pullback if and only if $a^{p^n - 1} = 1$ in $\mathrm{Pic}(X)$. -/
theorem iterate_pullback_frobenius_eq_self_iff (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (a : LineBundleClass X) :
    (pullback (X.frobenius p hX))^[n] a = a ↔ a ^ (p ^ n - 1) = 1 := by
  rw [PaperLib.AlgebraicGeometry.LineBundleClass.iterate_pullback_frobenius,
    ← PaperLib.AlgebraicGeometry.LineBundleClass.pullback_iterateFrobenius hX n a,
    pullback_iterateFrobenius_eq_self_iff p hX n a]

end FrobeniusFixed

section PicZeroTorsion

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [hdim : Fact (∀ y : X, coheight y ≤ 1)] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-- Canonical bijection between line-bundle classes in $\mathrm{Pic}(X)$ fixed by $F_X^{(n)}$
($n > 0$) and the $(p^n - 1)$-torsion subgroup $\mathrm{Pic}^0(X)[p^n - 1]$ on a proper integral
one-dimensional scheme over $k$ whose codimension-one stalks are discrete valuation rings and whose
$H^1(X, \mathcal{O}_X)$ is finite-dimensional. -/
def iterateFrobeniusFixedEquivPicZeroTorsion (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) {n : ℕ} (hn : 0 < n) :
    {a : LineBundleClass X // pullback (X.iterateFrobenius p hX n) a = a} ≃
      AddSubgroup.torsionBy (picZero k X) ((p ^ n - 1 : ℕ) : ℤ) :=
  let m : ℤ := (p ^ n - 1 : ℕ)
  have hm : m ≠ 0 := prime_pow_sub_one_cast_ne_zero p hn
  let e1 : {a : LineBundleClass X // pullback (X.iterateFrobenius p hX n) a = a} ≃
      AddSubgroup.torsionBy (Additive (LineBundleClass X)) m :=
    { toFun x := ⟨Additive.ofMul x.1, by
        change ((p ^ n - 1 : ℕ) : ℤ) • Additive.ofMul x.1 = 0
        rw [natCast_zsmul, ← ofMul_pow, ofMul_eq_zero]
        exact (pullback_iterateFrobenius_eq_self_iff p hX n x.1).mp x.2⟩
      invFun y := ⟨y.1.toMul, by
        rw [pullback_iterateFrobenius_eq_self_iff p hX n]
        have hy : ((p ^ n - 1 : ℕ) : ℤ) • y.1 = 0 := y.2
        rw [natCast_zsmul] at hy
        simpa [toMul_nsmul] using congrArg Additive.toMul hy⟩
      left_inv x := Subtype.ext rfl
      right_inv y := Subtype.ext rfl }
  e1.trans (picZeroTorsionAddEquiv k hm).symm.toEquiv

/-- Underlying Picard class of `iterateFrobeniusFixedEquivPicZeroTorsion k p hX hn x`. -/
@[simp, grind =]
theorem coe_iterateFrobeniusFixedEquivPicZeroTorsion_apply (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) {n : ℕ} (hn : 0 < n)
    (x : {a : LineBundleClass X // pullback (X.iterateFrobenius p hX n) a = a}) :
    ((iterateFrobeniusFixedEquivPicZeroTorsion k p hX hn x : picZero k X) :
      Additive (LineBundleClass X)) = Additive.ofMul x.1 := by
  simp [iterateFrobeniusFixedEquivPicZeroTorsion]

/-- Underlying `LineBundleClass` of
`(iterateFrobeniusFixedEquivPicZeroTorsion k p hX hn).symm y`. -/
@[simp, grind =]
theorem coe_iterateFrobeniusFixedEquivPicZeroTorsion_symm_apply (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) {n : ℕ} (hn : 0 < n)
    (y : AddSubgroup.torsionBy (picZero k X) ((p ^ n - 1 : ℕ) : ℤ)) :
    ((iterateFrobeniusFixedEquivPicZeroTorsion k p hX hn).symm y : LineBundleClass X) =
      ((y : picZero k X) : Additive (LineBundleClass X)).toMul := by
  simp [iterateFrobeniusFixedEquivPicZeroTorsion]

end PicZeroTorsion

section CurvePicZeroTorsion

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- On a proper integral curve $X$ over a field $k$ of prime characteristic $p$ whose
codimension-one local rings are discrete valuation rings, for every $n > 0$ the $F_X^{(n)}$-fixed
locus in $\mathrm{Pic}(X)$ is canonically in bijection with $\mathrm{Pic}^0(X)[p^n - 1]$. -/
def iterateFrobeniusFixedEquivCurvePicZeroTorsion
    (hX : (p : Γ(X, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (Scheme.natCast_spec_eq_zero (.of k)))
    {n : ℕ} (hn : 0 < n) :
    {a : LineBundleClass X // pullback (X.iterateFrobenius p hX n) a = a} ≃
      AddSubgroup.torsionBy
        (picZero k X (hX := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩))
        ((p ^ n - 1 : ℕ) : ℤ) :=
  iterateFrobeniusFixedEquivPicZeroTorsion k p hX hn
    (hdim := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩)

/-- Underlying Picard class of `iterateFrobeniusFixedEquivCurvePicZeroTorsion k p hX hn x`. -/
@[simp, grind =]
theorem coe_iterateFrobeniusFixedEquivCurvePicZeroTorsion_apply
    (hX : (p : Γ(X, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (Scheme.natCast_spec_eq_zero (.of k)))
    {n : ℕ} (hn : 0 < n)
    (x : {a : LineBundleClass X // pullback (X.iterateFrobenius p hX n) a = a}) :
    ((iterateFrobeniusFixedEquivCurvePicZeroTorsion k p hX hn x :
      picZero k X (hX := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩)) :
        Additive (LineBundleClass X)) = Additive.ofMul x.1 :=
  coe_iterateFrobeniusFixedEquivPicZeroTorsion_apply k p hX hn x
    (hdim := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩)

/-- Underlying `LineBundleClass` of
`(iterateFrobeniusFixedEquivCurvePicZeroTorsion k p hX hn).symm y`. -/
@[simp, grind =]
theorem coe_iterateFrobeniusFixedEquivCurvePicZeroTorsion_symm_apply
    (hX : (p : Γ(X, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (Scheme.natCast_spec_eq_zero (.of k)))
    {n : ℕ} (hn : 0 < n)
    (y : AddSubgroup.torsionBy
      (picZero k X (hX := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩))
      ((p ^ n - 1 : ℕ) : ℤ)) :
    ((iterateFrobeniusFixedEquivCurvePicZeroTorsion k p hX hn).symm y : LineBundleClass X) =
      ((y : picZero k X (hX := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩)) :
        Additive (LineBundleClass X)).toMul :=
  coe_iterateFrobeniusFixedEquivPicZeroTorsion_symm_apply k p hX hn y
    (hdim := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩)

end CurvePicZeroTorsion

end LineBundleClass

namespace VectorBundleClass

open PaperLib.AlgebraicGeometry.VectorBundleClass

section RankOnePicZero

/-- On a scheme $X$ in which the prime $p$ vanishes globally, for every $n \in \mathbb{N}$ a
rank-one vector-bundle class $c \in \mathrm{Vect}_1(X)$ is fixed by $(F_X^*)^{[n]}$ if and only if
its Picard image satisfies $\Phi_{\mathrm{Pic}, X}(c)^{p^n - 1} = 1$. -/
theorem iterate_frobeniusPullback_rank_one_eq_self_iff {X : Scheme.{u}} (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (c : VectorBundleClass X 1) :
    (frobeniusPullback X p hX 1)^[n] c = c ↔ (rankOneEquivPicard X c) ^ (p ^ n - 1) = 1 := by
  rw [← (rankOneEquivPicard X).injective.eq_iff, iterate_frobeniusPullback_apply,
    rankOneEquivPicard_pullback, LineBundleClass.pullback_iterateFrobenius_eq_self_iff p hX n]

/-- Canonical bijection identifying the rank-one period-dividing set
$\mathrm{Per}_1^{\mid n}(X)$ with $\{a \in \mathrm{Pic}(X) \mid (F_X^{(n)})^*(a) = a\}$
via `rankOneEquivPicard X`. -/
@[expose]
def periodDividingSetRankOneEquivPicardFixed (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    periodDividingSet X p hX 1 n ≃
      {a : LineBundleClass X // LineBundleClass.pullback (X.iterateFrobenius p hX n) a = a} :=
  Equiv.subtypeEquiv (rankOneEquivPicard X) fun c ↦ by
    rw [mem_periodDividingSet_iff, ← (rankOneEquivPicard X).injective.eq_iff,
      rankOneEquivPicard_pullback]

/-- Underlying `LineBundleClass` of `periodDividingSetRankOneEquivPicardFixed X p hX n x`. -/
@[simp, grind =]
theorem coe_periodDividingSetRankOneEquivPicardFixed_apply {X : Scheme.{u}} (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (x : periodDividingSet X p hX 1 n) :
    (periodDividingSetRankOneEquivPicardFixed X p hX n x : LineBundleClass X) =
      rankOneEquivPicard X x.1 :=
  rfl

/-- Underlying `VectorBundleClass` of
`(periodDividingSetRankOneEquivPicardFixed X p hX n).symm y`. -/
@[simp, grind =]
theorem coe_periodDividingSetRankOneEquivPicardFixed_symm_apply {X : Scheme.{u}} (p : ℕ)
    [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ)
    (y : {a : LineBundleClass X // LineBundleClass.pullback (X.iterateFrobenius p hX n) a = a}) :
    ((periodDividingSetRankOneEquivPicardFixed X p hX n).symm y : VectorBundleClass X 1) =
      (rankOneEquivPicard X).symm y.1 :=
  rfl

/-- Canonical bijection identifying the rank-one period-dividing set $\mathrm{Per}_1^{\mid n}(X)$
($n > 0$) with $\mathrm{Pic}^0(X)[p^n - 1]$ under the `PicZero` hypotheses. -/
def periodDividingSetRankOneEquivPicZeroTorsion (k : Type u) [Field k] {X : Scheme.{u}}
    [IsIntegral X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [Fact (∀ y : X, coheight y ≤ 1)] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {n : ℕ} (hn : 0 < n) :
    periodDividingSet X p hX 1 n ≃
      AddSubgroup.torsionBy (LineBundleClass.picZero k X) ((p ^ n - 1 : ℕ) : ℤ) :=
  (periodDividingSetRankOneEquivPicardFixed X p hX n).trans
    (LineBundleClass.iterateFrobeniusFixedEquivPicZeroTorsion k p hX hn)

/-- Underlying Picard class of `periodDividingSetRankOneEquivPicZeroTorsion k p hX hn x`. -/
@[simp, grind =]
theorem coe_periodDividingSetRankOneEquivPicZeroTorsion_apply (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [Fact (∀ y : X, coheight y ≤ 1)] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {n : ℕ} (hn : 0 < n)
    (x : periodDividingSet X p hX 1 n) :
    ((periodDividingSetRankOneEquivPicZeroTorsion k p hX hn x : LineBundleClass.picZero k X) :
      Additive (LineBundleClass X)) = Additive.ofMul (rankOneEquivPicard X x.1) := by
  simp [periodDividingSetRankOneEquivPicZeroTorsion]

/-- Underlying `VectorBundleClass` of
`(periodDividingSetRankOneEquivPicZeroTorsion k p hX hn).symm y`. -/
@[simp, grind =]
theorem coe_periodDividingSetRankOneEquivPicZeroTorsion_symm_apply (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [Fact (∀ y : X, coheight y ≤ 1)] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {n : ℕ} (hn : 0 < n)
    (y : AddSubgroup.torsionBy (LineBundleClass.picZero k X) ((p ^ n - 1 : ℕ) : ℤ)) :
    ((periodDividingSetRankOneEquivPicZeroTorsion k p hX hn).symm y : VectorBundleClass X 1) =
      (rankOneEquivPicard X).symm
        (((y : LineBundleClass.picZero k X) : Additive (LineBundleClass X)).toMul) := by
  simp [periodDividingSetRankOneEquivPicZeroTorsion]

/-- On a proper integral curve $X$ over a field $k$ of prime characteristic $p$ whose
codimension-one local rings are discrete valuation rings, for every $n > 0$ the rank-one
period-dividing set $\mathrm{Per}_1^{\mid n}(X)$ is canonically in bijection with
$\mathrm{Pic}^0(X)[p^n - 1]$. -/
def periodDividingSetRankOneEquivCurvePicZeroTorsion (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hX : (p : Γ(X, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (Scheme.natCast_spec_eq_zero (.of k)))
    {n : ℕ} (hn : 0 < n) :
    periodDividingSet X p hX 1 n ≃
      AddSubgroup.torsionBy
        (LineBundleClass.picZero k X (hX := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩))
        ((p ^ n - 1 : ℕ) : ℤ) :=
  let _ : Fact (∀ y : X, coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  periodDividingSetRankOneEquivPicZeroTorsion k p hX hn

/-- Underlying Picard class of `periodDividingSetRankOneEquivCurvePicZeroTorsion k p hX hn x`. -/
@[simp, grind =]
theorem coe_periodDividingSetRankOneEquivCurvePicZeroTorsion_apply (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hX : (p : Γ(X, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (Scheme.natCast_spec_eq_zero (.of k)))
    {n : ℕ} (hn : 0 < n) (x : periodDividingSet X p hX 1 n) :
    ((periodDividingSetRankOneEquivCurvePicZeroTorsion k p hX hn x :
      LineBundleClass.picZero k X (hX := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩)) :
        Additive (LineBundleClass X)) = Additive.ofMul (rankOneEquivPicard X x.1) := by
  let _ : Fact (∀ y : X, coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  exact coe_periodDividingSetRankOneEquivPicZeroTorsion_apply k p hX hn x

/-- Underlying `VectorBundleClass` of
`(periodDividingSetRankOneEquivCurvePicZeroTorsion k p hX hn).symm y`. -/
@[simp, grind =]
theorem coe_periodDividingSetRankOneEquivCurvePicZeroTorsion_symm_apply (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hX : (p : Γ(X, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (Scheme.natCast_spec_eq_zero (.of k)))
    {n : ℕ} (hn : 0 < n)
    (y : AddSubgroup.torsionBy
      (LineBundleClass.picZero k X (hX := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩))
      ((p ^ n - 1 : ℕ) : ℤ)) :
    ((periodDividingSetRankOneEquivCurvePicZeroTorsion k p hX hn).symm y : VectorBundleClass X 1) =
      (rankOneEquivPicard X).symm (((y : LineBundleClass.picZero k X
        (hX := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩)) :
          Additive (LineBundleClass X)).toMul) := by
  let _ : Fact (∀ y : X, coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  exact coe_periodDividingSetRankOneEquivPicZeroTorsion_symm_apply k p hX hn y

end RankOnePicZero

end VectorBundleClass

/-! ### 2. Closure operations on étale-trivializable vector bundles -/

namespace FiniteLocallyFreeSheaf.FixedRank

section EtaleClosure

variable {X : Scheme.{u}} {r : ℕ}

/-- For every scheme $X$ and rank $r \in \mathbb{N}$, the trivial bundle
$\mathcal{O}_X^{\oplus r}$ is étale-trivializable (via $\mathrm{id}_X : X \to X$). -/
theorem isEtaleTrivializable_free (X : Scheme.{u}) (r : ℕ) :
    PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsEtaleTrivializable (free X r) :=
  ⟨X, 𝟙 X, inferInstance,
    ⟨PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullbackFreeIso (𝟙 X) r⟩⟩

/-- Étale trivializability of fixed-rank vector bundles is invariant under isomorphism of
underlying $\mathcal{O}_X$-modules. -/
theorem isEtaleTrivializable_congr_obj {E₁ E₂ : FixedRank X r} (e : E₁.obj.obj ≅ E₂.obj.obj) :
    PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsEtaleTrivializable E₁ ↔
      PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsEtaleTrivializable E₂ :=
  PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isEtaleTrivializable_congr
    (ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e))

end EtaleClosure

end FiniteLocallyFreeSheaf.FixedRank

namespace VectorBundleClass

open PaperLib.AlgebraicGeometry.VectorBundleClass

section EtaleClosure

variable {X Z : Scheme.{u}} {r r₁ r₂ : ℕ}

/-- The trivial rank-$r$ class $1 = [\mathcal{O}_X^{\oplus r}]$ packaged as an element of the
étale-trivializable subtype $\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(X)$. -/
@[expose]
def etaleTrivializableOne (X : Scheme.{u}) (r : ℕ) : etaleTrivializableSet X r :=
  ⟨1, isEtaleTrivializable_one X r⟩

/-- Definitional unfolding of `etaleTrivializableOne`. -/
theorem etaleTrivializableOne_def (X : Scheme.{u}) (r : ℕ) :
    etaleTrivializableOne X r = ⟨1, isEtaleTrivializable_one X r⟩ :=
  rfl

/-- Coercion of `etaleTrivializableOne X r` to `VectorBundleClass X r` equals `1`. -/
@[simp, grind =]
theorem coe_etaleTrivializableOne (X : Scheme.{u}) (r : ℕ) :
    (etaleTrivializableOne X r : VectorBundleClass X r) = 1 :=
  rfl

/-- Contravariant pullback along any scheme morphism $g : Z \to X$ restricted to the
étale-trivializable subtype $\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(X) \to
\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(Z)$. -/
@[expose]
def etaleTrivializablePullback (g : Z ⟶ X) (c : etaleTrivializableSet X r) :
    etaleTrivializableSet Z r :=
  ⟨c.1.pullback g, c.2.pullback g⟩

/-- Definitional unfolding of `etaleTrivializablePullback`. -/
theorem etaleTrivializablePullback_def (g : Z ⟶ X) (c : etaleTrivializableSet X r) :
    etaleTrivializablePullback g c = ⟨c.1.pullback g, c.2.pullback g⟩ :=
  rfl

/-- Coercion of `etaleTrivializablePullback g c` to `VectorBundleClass Z r`. -/
@[simp, grind =]
theorem coe_etaleTrivializablePullback (g : Z ⟶ X) (c : etaleTrivializableSet X r) :
    (etaleTrivializablePullback g c : VectorBundleClass Z r) = c.1.pullback g :=
  rfl

/-- Pullback along the identity morphism `𝟙 X` acts trivially on `etaleTrivializableSet X r`. -/
@[simp, grind =]
theorem etaleTrivializablePullback_id (c : etaleTrivializableSet X r) :
    etaleTrivializablePullback (𝟙 X) c = c := by
  ext; simp

/-- Functoriality of `etaleTrivializablePullback` under composition `h ≫ g`. -/
@[simp, grind =]
theorem etaleTrivializablePullback_comp {W : Scheme.{u}} (h : W ⟶ Z) (g : Z ⟶ X)
    (c : etaleTrivializableSet X r) :
    etaleTrivializablePullback h (etaleTrivializablePullback g c) =
      etaleTrivializablePullback (h ≫ g) c := by
  ext; simp

/-- Pullback along `g : Z ⟶ X` sends the trivial étale class `1` to `1`. -/
@[simp, grind =]
theorem etaleTrivializablePullback_one (g : Z ⟶ X) :
    etaleTrivializablePullback g (etaleTrivializableOne X r) = etaleTrivializableOne Z r := by
  ext; simp

/-- Binary direct sum restricted to étale-trivializable vector-bundle classes
$\oplus : \mathrm{Vect}_{r_1}^{\mathrm{\acute{e}t}}(X) \times
\mathrm{Vect}_{r_2}^{\mathrm{\acute{e}t}}(X) \to
\mathrm{Vect}_{r_1 + r_2}^{\mathrm{\acute{e}t}}(X)$. -/
@[expose]
def etaleTrivializableDirectSum (c₁ : etaleTrivializableSet X r₁)
    (c₂ : etaleTrivializableSet X r₂) : etaleTrivializableSet X (r₁ + r₂) :=
  ⟨directSum c₁.1 c₂.1, c₁.2.directSum c₂.2⟩

/-- Definitional unfolding of `etaleTrivializableDirectSum`. -/
theorem etaleTrivializableDirectSum_def (c₁ : etaleTrivializableSet X r₁)
    (c₂ : etaleTrivializableSet X r₂) :
    etaleTrivializableDirectSum c₁ c₂ = ⟨directSum c₁.1 c₂.1, c₁.2.directSum c₂.2⟩ :=
  rfl

/-- Coercion of `etaleTrivializableDirectSum c₁ c₂` to `VectorBundleClass X (r₁ + r₂)`. -/
@[simp, grind =]
theorem coe_etaleTrivializableDirectSum (c₁ : etaleTrivializableSet X r₁)
    (c₂ : etaleTrivializableSet X r₂) :
    (etaleTrivializableDirectSum c₁ c₂ : VectorBundleClass X (r₁ + r₂)) =
      directSum c₁.1 c₂.1 :=
  rfl

/-- Pullback commutes with `etaleTrivializableDirectSum`. -/
@[simp, grind =]
theorem etaleTrivializablePullback_directSum (g : Z ⟶ X) (c₁ : etaleTrivializableSet X r₁)
    (c₂ : etaleTrivializableSet X r₂) :
    etaleTrivializablePullback g (etaleTrivializableDirectSum c₁ c₂) =
      etaleTrivializableDirectSum (etaleTrivializablePullback g c₁)
        (etaleTrivializablePullback g c₂) := by
  ext; simp

end EtaleClosure

/-! ### 3. Minimal-period divisibility, Lange–Stuhler reduction, and Möbius inversion -/

section MinimalPeriodCriteria

variable {X : Scheme.{u}} {r : ℕ} (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- The trivial rank-$r$ vector-bundle class $1 = [\mathcal{O}_X^{\oplus r}]$ is Frobenius-periodic
at every positive $n > 0$. -/
theorem isFrobeniusPeriodicAt_one {n : ℕ} (hn : 0 < n) :
    (1 : VectorBundleClass X r).IsFrobeniusPeriodicAt p hX n := by
  rw [isFrobeniusPeriodicAt_iff, pullback_one]
  exact ⟨hn, rfl⟩

/-- The trivial rank-$r$ vector-bundle class $1 = [\mathcal{O}_X^{\oplus r}]$ is
Frobenius-periodic. -/
theorem isFrobeniusPeriodic_one :
    (1 : VectorBundleClass X r).IsFrobeniusPeriodic p hX :=
  ⟨1, isFrobeniusPeriodicAt_one p hX Nat.one_pos⟩

/-- The trivial rank-$r$ vector-bundle class $1 = [\mathcal{O}_X^{\oplus r}]$ has minimal
Frobenius period $1$. -/
@[simp, grind =]
theorem minimalFrobeniusPeriod_one :
    (1 : VectorBundleClass X r).minimalFrobeniusPeriod p hX = 1 := by
  rw [minimalFrobeniusPeriod_eq_one_iff, pullback_one]

/-- For $n > 0$, a vector-bundle class $c \in \mathrm{Vect}_r(X)$ is fixed by $(F_X^*)^{[n]}$ if
and only if $c$ is Frobenius-periodic and $\mathrm{per}_F(c) \mid n$. -/
theorem iterate_frobeniusPullback_eq_self_iff {n : ℕ} (hn : 0 < n) (c : VectorBundleClass X r) :
    (frobeniusPullback X p hX r)^[n] c = c ↔
      c.IsFrobeniusPeriodic p hX ∧ c.minimalFrobeniusPeriod p hX ∣ n := by
  have hper : ((frobeniusPullback X p hX r)^[n] c = c) ↔
      Function.IsPeriodicPt (frobeniusPullback X p hX r) n c := Iff.rfl
  rw [hper, Function.isPeriodicPt_iff_minimalPeriod_dvd, ← minimalFrobeniusPeriod_def,
    ← minimalFrobeniusPeriod_pos_iff]
  exact ⟨fun hdvd ↦ ⟨Nat.pos_of_dvd_of_pos hdvd hn, hdvd⟩, fun ⟨_, hdvd⟩ ↦ hdvd⟩

end MinimalPeriodCriteria

section LangeStuhlerAndMoebius

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (r : ℕ)

/-- Membership in $\mathrm{Per}_r^{\mid n}(X)$ for $n > 0$ holds if and only if $c$ is
Frobenius-periodic and $\mathrm{per}_F(c) \mid n$. -/
theorem mem_periodDividingSet_iff_minimalFrobeniusPeriod_dvd {n : ℕ} (hn : 0 < n)
    {c : VectorBundleClass X r} :
    c ∈ periodDividingSet X p hX r n ↔
      c.IsFrobeniusPeriodic p hX ∧ c.minimalFrobeniusPeriod p hX ∣ n := by
  rw [periodDividingSet_def, Set.mem_ofPred_eq, iterate_frobeniusPullback_eq_self_iff p hX hn c]

/-- **Lange–Stuhler cardinality reduction**: whenever every class in $\mathrm{Per}_r^{\mid n}(X)$
is étale-trivializable, the number of $(F_X^*)^{[n]}$-fixed classes in
$\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(X)$ equals $N_r^{\mid n}(X)$. -/
theorem natCard_etaleTrivializableFrobeniusFixed_eq (n : ℕ)
    (hEt : ∀ c ∈ periodDividingSet X p hX r n, c.IsEtaleTrivializable) :
    Nat.card {c : etaleTrivializableSet X r //
      (etaleTrivializableFrobeniusMap X p hX r)^[n] c = c} =
      periodDividingCount X p hX r n := by
  rw [periodDividingCount_def]
  exact Nat.card_congr (etaleTrivializablePeriodDividingEquiv X p hX r n hEt)

/-- If $m \mid n$, then $\mathrm{Per}_r^{\mid m}(X) \subseteq \mathrm{Per}_r^{\mid n}(X)$. -/
theorem periodDividingSet_subset_of_dvd {m n : ℕ} (hm_dvd : m ∣ n) :
    periodDividingSet X p hX r m ⊆ periodDividingSet X p hX r n := by
  intro c hc
  obtain ⟨k, rfl⟩ := hm_dvd
  rw [periodDividingSet_def, Set.mem_ofPred_eq] at hc ⊢
  exact Function.IsPeriodicPt.mul_const hc k

/-- Every exact-period set $\mathrm{Per}_r^{= m}(X)$ is contained in the corresponding
period-dividing set $\mathrm{Per}_r^{\mid m}(X)$. -/
theorem exactPeriodSet_subset_periodDividingSet (m : ℕ) :
    exactPeriodSet X p hX r m ⊆ periodDividingSet X p hX r m := by
  rintro c ⟨hm, hper⟩
  rw [mem_periodDividingSet_iff_minimalFrobeniusPeriod_dvd X p hX r hm, hper]
  exact ⟨(minimalFrobeniusPeriod_pos_iff p hX).mp (hper ▸ hm), dvd_rfl⟩

/-- Finiteness of $\mathrm{Per}_r^{\mid n}(X)$ passes to $\mathrm{Per}_r^{\mid m}(X)$ for every
divisor $m \mid n$. -/
theorem finite_periodDividingSet_of_dvd {m n : ℕ}
    (hfin : (periodDividingSet X p hX r n).Finite) (hm_dvd : m ∣ n) :
    (periodDividingSet X p hX r m).Finite :=
  hfin.subset (periodDividingSet_subset_of_dvd X p hX r hm_dvd)

/-- Finiteness of $\mathrm{Per}_r^{\mid n}(X)$ passes to $\mathrm{Per}_r^{= m}(X)$ for every
divisor $m \mid n$. -/
theorem finite_exactPeriodSet_of_dvd {m n : ℕ}
    (hfin : (periodDividingSet X p hX r n).Finite) (hm_dvd : m ∣ n) :
    (exactPeriodSet X p hX r m).Finite :=
  (finite_periodDividingSet_of_dvd X p hX r hfin hm_dvd).subset
    (exactPeriodSet_subset_periodDividingSet X p hX r m)

/-- Disjointness of distinct exact-period sets $\mathrm{Per}_r^{= s}(X)$ and
$\mathrm{Per}_r^{= t}(X)$ for $s \neq t$. -/
theorem pairwiseDisjoint_exactPeriodSet :
    Pairwise (Function.onFun Disjoint (exactPeriodSet X p hX r)) := by
  intro s t hst
  refine Set.disjoint_left.mpr fun c hcs hct ↦ hst ?_
  rw [← hcs.2, ← hct.2]

/-- **Divisor-sum partition** of $N_r^{\mid m}(X)$: if $n > 0$, $\mathrm{Per}_r^{\mid n}(X)$ is
finite, and $m \mid n$, then $N_r^{\mid m}(X) = \sum_{t \in \mathrm{divisors}(m)} N_r^{= t}(X)$. -/
theorem periodDividingCount_eq_sum_exactPeriodCount {m n : ℕ} (hn : 0 < n)
    (hfin : (periodDividingSet X p hX r n).Finite) (hm_dvd : m ∣ n) :
    periodDividingCount X p hX r m =
      ∑ t ∈ Nat.divisors m, exactPeriodCount X p hX r t := by
  classical
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hn
  have hfin_m : (periodDividingSet X p hX r m).Finite :=
    finite_periodDividingSet_of_dvd X p hX r hfin hm_dvd
  have hmap : ∀ c ∈ hfin_m.toFinset, c.minimalFrobeniusPeriod p hX ∈ Nat.divisors m := by
    intro c hc
    have hmem := (mem_periodDividingSet_iff_minimalFrobeniusPeriod_dvd X p hX r hm).mp
      ((Set.Finite.mem_toFinset hfin_m).mp hc)
    exact Nat.mem_divisors.mpr ⟨hmem.2, hm.ne'⟩
  rw [periodDividingCount_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin_m,
    Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hfin_ex : (exactPeriodSet X p hX r t).Finite :=
    finite_exactPeriodSet_of_dvd X p hX r hfin ((Nat.dvd_of_mem_divisors ht).trans hm_dvd)
  rw [exactPeriodCount_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin_ex]
  congr 1
  ext c
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, mem_exactPeriodSet_iff]
  refine ⟨fun ⟨_, hct⟩ ↦ ⟨Nat.pos_of_mem_divisors ht, hct⟩, fun hc ↦ ⟨?_, hc.2⟩⟩
  exact periodDividingSet_subset_of_dvd X p hX r (Nat.dvd_of_mem_divisors ht)
    (exactPeriodSet_subset_periodDividingSet X p hX r t hc)

/-- Integer-cast form of the divisor-sum partition
$N_r^{\mid m}(X) = \sum_{t \mid m} N_r^{= t}(X)$ for $m \mid n$ ($n > 0$). -/
theorem periodDividingCount_intCast_eq_sum_exactPeriodCount {m n : ℕ} (hn : 0 < n)
    (hfin : (periodDividingSet X p hX r n).Finite) (hm_dvd : m ∣ n) :
    (periodDividingCount X p hX r m : ℤ) =
      ∑ t ∈ Nat.divisors m, (exactPeriodCount X p hX r t : ℤ) := by
  exact_mod_cast periodDividingCount_eq_sum_exactPeriodCount X p hX r hn hfin hm_dvd

/-- Rational-cast form of the divisor-sum partition
$N_r^{\mid m}(X) = \sum_{t \mid m} N_r^{= t}(X)$ for $m \mid n$ ($n > 0$). -/
theorem periodDividingCount_ratCast_eq_sum_exactPeriodCount {m n : ℕ} (hn : 0 < n)
    (hfin : (periodDividingSet X p hX r n).Finite) (hm_dvd : m ∣ n) :
    (periodDividingCount X p hX r m : ℚ) =
      ∑ t ∈ Nat.divisors m, (exactPeriodCount X p hX r t : ℚ) := by
  exact_mod_cast periodDividingCount_eq_sum_exactPeriodCount X p hX r hn hfin hm_dvd

/-- **Möbius inversion in $\mathbb{Z}$** for Frobenius-periodic vector-bundle counts: if $n > 0$
and $\mathrm{Per}_r^{\mid n}(X)$ is finite, then
$N_r^{= n}(X) = \sum_{t \mid n} \mu(n / t)\, N_r^{\mid t}(X)$ in $\mathbb{Z}$. -/
theorem exactPeriodCount_intCast_eq_sum_moebius_mul {n : ℕ} (hn : 0 < n)
    (hfin : (periodDividingSet X p hX r n).Finite) :
    (exactPeriodCount X p hX r n : ℤ) =
      ∑ t ∈ Nat.divisors n,
        ArithmeticFunction.moebius (n / t) * (periodDividingCount X p hX r t : ℤ) := by
  have hs : ∀ a b : ℕ, a ∣ b → b ∈ ({m : ℕ | m ∣ n} : Set ℕ) → a ∈ ({m : ℕ | m ∣ n} : Set ℕ) :=
    fun _ _ hab hbn ↦ hab.trans hbn
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℤ)
    (f := fun t ↦ (exactPeriodCount X p hX r t : ℤ))
    (g := fun t ↦ (periodDividingCount X p hX r t : ℤ))
    {m : ℕ | m ∣ n} hs).mp
      (fun m _ hm_dvd ↦
        (periodDividingCount_intCast_eq_sum_exactPeriodCount X p hX r hn hfin hm_dvd).symm)
      n hn dvd_rfl
  simp only [Int.cast_id] at hinv
  rw [← hinv, Nat.sum_divisorsAntidiagonal'
    (f := fun x y ↦ ArithmeticFunction.moebius x * (periodDividingCount X p hX r y : ℤ))]

/-- **Möbius inversion in $\mathbb{Q}$** for Frobenius-periodic vector-bundle counts: if $n > 0$
and $\mathrm{Per}_r^{\mid n}(X)$ is finite, then
$N_r^{= n}(X) = \sum_{t \mid n} \mu(n / t)\, N_r^{\mid t}(X)$ in $\mathbb{Q}$. -/
theorem exactPeriodCount_ratCast_eq_sum_moebius_mul {n : ℕ} (hn : 0 < n)
    (hfin : (periodDividingSet X p hX r n).Finite) :
    (exactPeriodCount X p hX r n : ℚ) =
      ∑ t ∈ Nat.divisors n,
        (ArithmeticFunction.moebius (n / t) : ℚ) * (periodDividingCount X p hX r t : ℚ) := by
  have hz := congrArg (Int.cast (R := ℚ))
    (exactPeriodCount_intCast_eq_sum_moebius_mul X p hX r hn hfin)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using hz

/-- At rank $r = 0$, the period-dividing set $\mathrm{Per}_0^{\mid n}(X)$ equals $\{1\}$ for every
$n \in \mathbb{N}$. -/
@[simp, grind =]
theorem periodDividingSet_rank_zero (n : ℕ) :
    periodDividingSet X p hX 0 n = {1} := by
  ext c
  rw [Set.mem_singleton_iff, Subsingleton.elim c 1]
  simp

/-- At rank $r = 0$, the period-dividing count $N_0^{\mid n}(X)$ equals $1$ for every
$n \in \mathbb{N}$. -/
@[simp, grind =]
theorem periodDividingCount_rank_zero (n : ℕ) :
    periodDividingCount X p hX 0 n = 1 := by
  rw [periodDividingCount_def, periodDividingSet_rank_zero, Nat.card_unique]

/-- At rank $r = 0$ and period $n = 1$, the exact-period count $N_0^{= 1}(X)$ equals $1$. -/
@[simp, grind =]
theorem exactPeriodCount_rank_zero_one :
    exactPeriodCount X p hX 0 1 = 1 := by
  have heq : exactPeriodSet X p hX 0 1 = {1} := by
    ext c
    rw [mem_exactPeriodSet_iff, Set.mem_singleton_iff, Subsingleton.elim c 1]
    simp
  rw [exactPeriodCount_def, heq, Nat.card_unique]

/-- At rank $r = 0$ and period $n > 1$, the exact-period count $N_0^{= n}(X)$ vanishes. -/
@[simp, grind =]
theorem exactPeriodCount_rank_zero_of_one_lt {n : ℕ} (hn : 1 < n) :
    exactPeriodCount X p hX 0 n = 0 := by
  have heq : exactPeriodSet X p hX 0 n = ∅ := by
    ext c
    rw [mem_exactPeriodSet_iff, Set.mem_empty_iff_false, iff_false, not_and,
      Subsingleton.elim c 1, minimalFrobeniusPeriod_one]
    exact fun _ ↦ hn.ne
  simp [exactPeriodCount_def, heq]

end LangeStuhlerAndMoebius

end VectorBundleClass

/-! ### 4. Projective-line `[Nontrivial]` and Frobenius-periodicity witnesses over `𝔽_p` -/

namespace projectiveLine

open PaperLib.AlgebraicGeometry.projectiveLine

section Witnesses

/-- On $X = \mathbb{P}^1_{\mathbb{F}_p}$ (`projectiveLine (ZMod p)` for prime $p$, which has
`[Nontrivial]` carrier), the trivial rank-one class $1 = [\mathcal{O}_X] \in \mathrm{Vect}_1(X)$ is
Frobenius-periodic of minimal Frobenius period $1$. -/
theorem minimalFrobeniusPeriod_one_zmod (p : ℕ) [Fact p.Prime]
    (hP : (p : Γ(projectiveLine (ZMod p), ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (projectiveLine (ZMod p) ↘ Spec (.of (ZMod p)))
        (Scheme.natCast_spec_eq_zero (.of (ZMod p)))) :
    (1 : VectorBundleClass (projectiveLine (ZMod p)) 1).IsFrobeniusPeriodic p hP ∧
      (1 : VectorBundleClass (projectiveLine (ZMod p)) 1).minimalFrobeniusPeriod p hP = 1 :=
  ⟨VectorBundleClass.isFrobeniusPeriodic_one p hP,
    VectorBundleClass.minimalFrobeniusPeriod_one p hP⟩

/-- Negative `[Nontrivial]` Frobenius-periodicity witness on $X = \mathbb{P}^1_{\mathbb{F}_p}$: the
twisting bundle class $[\mathcal{O}_X(1)] \in \mathrm{Vect}_1(\mathbb{P}^1_{\mathbb{F}_p})$ is not
Frobenius-periodic (and hence has minimal Frobenius period $0$). -/
theorem not_isFrobeniusPeriodic_twistingSheafClass_one_zmod (p : ℕ) [Fact p.Prime]
    (hP : (p : Γ(projectiveLine (ZMod p), ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (projectiveLine (ZMod p) ↘ Spec (.of (ZMod p)))
        (Scheme.natCast_spec_eq_zero (.of (ZMod p)))) :
    ¬ (twistingSheafClass (ZMod p) 1).IsFrobeniusPeriodic p hP ∧
      (twistingSheafClass (ZMod p) 1).minimalFrobeniusPeriod p hP = 0 := by
  have hnot := not_isFrobeniusPeriodic_twistingSheafClass_one (ZMod p) p hP
  refine ⟨hnot, Nat.eq_zero_of_not_pos fun hpos ↦ ?_⟩
  exact hnot ((VectorBundleClass.minimalFrobeniusPeriod_pos_iff p hP).mp hpos)

/-- Combined `[Nontrivial]` positive and negative Frobenius-periodicity witness on
$X = \mathbb{P}^1_{\mathbb{F}_p}$ (`projectiveLine (ZMod p)` for prime $p$): the carrier of
$\mathbb{P}^1_{\mathbb{F}_p}$ is nontrivial, the trivial rank-one class $1$ is Frobenius-periodic,
and the twisting bundle class $[\mathcal{O}_X(1)]$ is not Frobenius-periodic. -/
theorem exists_isFrobeniusPeriodic_witnesses_zmod (p : ℕ) [Fact p.Prime]
    (hP : (p : Γ(projectiveLine (ZMod p), ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (projectiveLine (ZMod p) ↘ Spec (.of (ZMod p)))
        (Scheme.natCast_spec_eq_zero (.of (ZMod p)))) :
    Nontrivial (projectiveLine (ZMod p)) ∧
      (1 : VectorBundleClass (projectiveLine (ZMod p)) 1).IsFrobeniusPeriodic p hP ∧
      ¬ (twistingSheafClass (ZMod p) 1).IsFrobeniusPeriodic p hP :=
  ⟨⟨⟨projectiveLine.infinity (ZMod p),
      (projectiveLine.polynomialChartι (ZMod p) 0).base (genericPoint _),
      fun h ↦ projectiveLine.infinity_notMem_range_polynomialChartι (ZMod p)
        ⟨genericPoint _, h.symm⟩⟩⟩,
    (minimalFrobeniusPeriod_one_zmod p hP).1,
    (not_isFrobeniusPeriodic_twistingSheafClass_one_zmod p hP).1⟩

end Witnesses

end projectiveLine

end

end TauCeti.AlgebraicGeometry
