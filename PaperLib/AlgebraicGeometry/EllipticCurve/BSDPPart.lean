module

public import PaperLib.AlgebraicGeometry.ModularCurve.RationalIsogeny.Basic
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularityLifting.EllipticModularity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.WorkedExamples
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime

import PaperLib.AlgebraicGeometry.EllipticCurve.SemistableSzpiro
import PaperLib.AlgebraicGeometry.ModularCurve.RationalIsogeny.Explicit
import PaperLib.NumberTheory.LSeries.Continuation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Group.Primary.Card

/-!
# The $p$-Part of the Birch–Swinnerton-Dyer Conjecture over $\mathbb{Q}$

This module formalizes the analytic rank, $p$-primary Shafarevich–Tate subgroup
$\mathrm{Sha}(E/\mathbb{Q})[p^\infty]$, $p$-primary algebraic Birch–Swinnerton-Dyer ratio,
$p$-part predicate `WeierstrassCurve.BSDPPart`, local good and multiplicative reduction predicates
at a rational prime $p$, and cyclic prime-degree isogeny predicates for elliptic curves:

1. **Analytic rank (`WeierstrassCurve.HasAnalyticRank`)**: existence of an analytic continuation
   $F$ of $L(E, s)$ to a connected open neighborhood $U \ni 1$ vanishing to order $r$ at $s = 1$,
   with uniqueness of germs via modularity (`WeierstrassCurve.HasAnalyticRank.unique`).
2. **$p$-primary Shafarevich–Tate group (`WeierstrassCurve.shaPPrimary`)**: the $p$-primary
   component $\mathrm{Sha}(E/\mathbb{Q})[p^\infty]$, finiteness from `[Finite E.sha]`, and the
   exact $p$-adic valuation identity $v_p(\#\mathrm{Sha}(E/\mathbb{Q})[p^\infty]) =
   v_p(\#\mathrm{Sha}(E/\mathbb{Q}))$.
3. **$p$-part of the Birch–Swinnerton-Dyer conjecture (`WeierstrassCurve.BSDPPart`)**: exact
   $p$-adic valuation agreement between the normalized leading Taylor coefficient
   $L^{(r)}(E, 1) / (r!\,\Omega(E)\,\mathrm{Reg}(E/\mathbb{Q}))$ and the $p$-primary algebraic
   ratio `WeierstrassCurve.bsdAlgebraicRatio`, together with the derivation from full BSD
   (`WeierstrassCurve.BirchSwinnertonDyer.bsdPPart`) and the global reconstruction theorem from all
   primes (`WeierstrassCurve.bsdQuotient_eq_of_forall_prime_bsdPPart`).
4. **Local reduction at a prime (`WeierstrassCurve.HasGoodReductionAt`,
   `WeierstrassCurve.HasMultiplicativeReductionAt`) and cyclic prime-degree isogenies
   (`WeierstrassCurve.HasCyclicPrimeIsogeny`)**: good and multiplicative reduction over
   $\mathbb{Z}_{(p)}$, disjointness, and cyclic prime-degree isogenies, with concrete standard-axiom
   positive and negative witnesses.

## Main declarations

* `WeierstrassCurve.HasAnalyticRank`, `WeierstrassCurve.hasAnalyticRank_def`,
  `WeierstrassCurve.hasAnalyticRank_iff`, `WeierstrassCurve.HasAnalyticRank.unique`
* `WeierstrassCurve.shaPPrimary`, `WeierstrassCurve.shaPPrimary_def`,
  `WeierstrassCurve.mem_shaPPrimary_iff`, `WeierstrassCurve.finite_shaPPrimary_of_finite`,
  `WeierstrassCurve.padicValNat_card_shaPPrimary_eq`
* `WeierstrassCurve.bsdAlgebraicRatio`, `WeierstrassCurve.bsdAlgebraicRatio_def`,
  `WeierstrassCurve.bsdAlgebraicRatio_pos`
* `WeierstrassCurve.BSDPPart`, `WeierstrassCurve.bsdPPart_def`,
  `WeierstrassCurve.bsdPPart_iff`, `WeierstrassCurve.BirchSwinnertonDyer.bsdPPart`,
  `WeierstrassCurve.bsdQuotient_eq_of_forall_prime_bsdPPart`
* `WeierstrassCurve.HasGoodReductionAt`, `WeierstrassCurve.hasGoodReductionAt_def`,
  `WeierstrassCurve.hasGoodReductionAt_iff`, `WeierstrassCurve.HasMultiplicativeReductionAt`,
  `WeierstrassCurve.hasMultiplicativeReductionAt_def`,
  `WeierstrassCurve.hasMultiplicativeReductionAt_iff`,
  `WeierstrassCurve.not_hasGoodReductionAt_and_hasMultiplicativeReductionAt`
* `WeierstrassCurve.HasCyclicPrimeIsogeny`, `WeierstrassCurve.hasCyclicPrimeIsogeny_def`,
  `WeierstrassCurve.hasCyclicPrimeIsogeny_iff`,
  `WeierstrassCurve.isCyclicOfDegree_of_hasCyclicPrimeIsogeny`
* Concrete positive and negative witnesses on `TauCeti.WorkedExamples.curve11a1`,
  `TauCeti.CurveX3SubX.curve`, `WeierstrassCurve.shortCurve`, and `padicValRat`.
-/

public section

open Filter Topology

namespace WeierstrassCurve

/-! ### 1. Analytic Rank and Continuation Uniqueness -/

/-- An elliptic curve `E` over `ℚ` has **analytic rank** `r` if `E.LFunction` admits an analytic
continuation `F` to a connected open set `U` containing `1` whose order of vanishing at `1`
equals `r`. -/
@[expose]
def HasAnalyticRank (E : WeierstrassCurve ℚ) (r : ℕ) : Prop :=
  ∃ (F : ℂ → ℂ) (U : Set ℂ),
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U ∧ 1 ∈ U ∧
      analyticOrderAt F 1 = (r : ℕ∞)

/-- Definitional unfolding of `WeierstrassCurve.HasAnalyticRank`. -/
theorem hasAnalyticRank_def (E : WeierstrassCurve ℚ) (r : ℕ) :
    E.HasAnalyticRank r =
      (∃ (F : ℂ → ℂ) (U : Set ℂ),
        LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U ∧ 1 ∈ U ∧
          analyticOrderAt F 1 = (r : ℕ∞)) :=
  rfl

/-- Equivalence characterizing `WeierstrassCurve.HasAnalyticRank`. -/
@[simp, grind =]
theorem hasAnalyticRank_iff (E : WeierstrassCurve ℚ) (r : ℕ) :
    E.HasAnalyticRank r ↔
      ∃ (F : ℂ → ℂ) (U : Set ℂ),
        LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U ∧ 1 ∈ U ∧
          analyticOrderAt F 1 = (r : ℕ∞) :=
  Iff.rfl

@[megatheorem_corollary]
private theorem eqOn_entireExtension_of_isContinuationOn (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {F : ℂ → ℂ} {U : Set ℂ} (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) :
    Set.EqOn F (LSeries.entireExtension ((↑) ∘ E.LFunction)) U :=
  hF.eqOn_of_subset E.hasEntireExtension_LFunction.isContinuationOn_entireExtension
    (Set.subset_univ _)

@[megatheorem_corollary]
private theorem analyticOrderAt_eq_entireExtension (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {F : ℂ → ℂ} {U : Set ℂ} (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U)
    (h₁ : 1 ∈ U) :
    analyticOrderAt F 1 = analyticOrderAt (LSeries.entireExtension ((↑) ∘ E.LFunction)) 1 :=
  analyticOrderAt_congr
    (eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) fun _ hz ↦
      eqOn_entireExtension_of_isContinuationOn E hF hz)

/-- The analytic rank of an elliptic curve `E` over `ℚ` is unique. -/
@[megatheorem_corollary]
theorem HasAnalyticRank.unique {E : WeierstrassCurve ℚ} [E.IsElliptic] {r₁ r₂ : ℕ}
    (h₁ : E.HasAnalyticRank r₁) (h₂ : E.HasAnalyticRank r₂) : r₁ = r₂ := by
  obtain ⟨F₁, U₁, hF₁, h1U₁, hord₁⟩ := h₁
  obtain ⟨F₂, U₂, hF₂, h1U₂, hord₂⟩ := h₂
  have h12 : analyticOrderAt F₁ 1 = analyticOrderAt F₂ 1 :=
    (analyticOrderAt_eq_entireExtension E hF₁ h1U₁).trans
      (analyticOrderAt_eq_entireExtension E hF₂ h1U₂).symm
  rw [hord₁, hord₂] at h12
  exact Nat.cast_injective h12

/-! ### 2. The $p$-Primary Shafarevich–Tate Subgroup -/

/-- The **$p$-primary Shafarevich–Tate subgroup** $\mathrm{Sha}(E/\mathbb{Q})[p^\infty]$ of an
elliptic curve `E` over `ℚ`, consisting of elements annihilated by a power of `p`. -/
@[expose]
noncomputable def shaPPrimary (E : WeierstrassCurve ℚ) (p : ℕ) :
    AddSubgroup E.sha :=
  AddCommGroup.primaryComponent E.sha p

/-- Definitional unfolding of `WeierstrassCurve.shaPPrimary`. -/
theorem shaPPrimary_def (E : WeierstrassCurve ℚ) (p : ℕ) :
    E.shaPPrimary p = AddCommGroup.primaryComponent E.sha p :=
  rfl

/-- Membership characterization for `WeierstrassCurve.shaPPrimary`: an element lies in
`E.shaPPrimary p` if and only if `p ^ n • x = 0` for some `n : ℕ`. -/
@[simp, grind =]
theorem mem_shaPPrimary_iff (E : WeierstrassCurve ℚ) (p : ℕ) (x : E.sha) :
    x ∈ E.shaPPrimary p ↔ ∃ n : ℕ, p ^ n • x = 0 :=
  AddCommGroup.mem_primaryComponent

/-- When `E.sha` is finite, its `p`-primary component `E.shaPPrimary p` is also finite. -/
theorem finite_shaPPrimary_of_finite (E : WeierstrassCurve ℚ) (p : ℕ)
    [Finite E.sha] : Finite (E.shaPPrimary p) :=
  Subtype.finite

/-- For a prime `p` and finite `E.sha`, the `p`-adic valuation of `#(E.shaPPrimary p)` equals
the `p`-adic valuation of `#E.sha`. -/
theorem padicValNat_card_shaPPrimary_eq (E : WeierstrassCurve ℚ)
    {p : ℕ} (hp : p.Prime) [Finite E.sha] :
    padicValNat p (Nat.card (E.shaPPrimary p)) = padicValNat p (Nat.card E.sha) := by
  have hcard : Nat.card (E.shaPPrimary p) = p ^ (Nat.card E.sha).factorization p := by
    rw [shaPPrimary_def]
    exact TauCeti.AddCommGroup.natCard_primaryComponent E.sha hp
  rw [hcard, Nat.padicValNat_def, Nat.padicValNat_def, multiplicity_base_pow hp.one_lt,
    Nat.factorization_def _ hp]

/-! ### 3. The $p$-Primary Algebraic BSD Ratio and `BSDPPart` -/

/-- The **$p$-primary algebraic Birch–Swinnerton-Dyer ratio** of an elliptic curve `E` over `ℚ`:
$\left(\prod_\ell c_\ell \cdot \#\mathrm{Sha}(E/\mathbb{Q})[p^\infty]\right) /
\#E(\mathbb{Q})_{\mathrm{tors}}^2$. -/
@[expose]
noncomputable def bsdAlgebraicRatio (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : ℚ :=
  (E.tamagawaProduct (R := ℤ) * Nat.card (E.shaPPrimary p) : ℚ) /
    (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℚ) ^ 2

/-- Definitional unfolding of `WeierstrassCurve.bsdAlgebraicRatio`. -/
theorem bsdAlgebraicRatio_def (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) :
    E.bsdAlgebraicRatio p =
      (E.tamagawaProduct (R := ℤ) * Nat.card (E.shaPPrimary p) : ℚ) /
        (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℚ) ^ 2 :=
  rfl

/-- When `E.shaPPrimary p` is finite, `E.bsdAlgebraicRatio p` is strictly positive. -/
theorem bsdAlgebraicRatio_pos (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ)
    [Finite (E.shaPPrimary p)] : 0 < E.bsdAlgebraicRatio p := by
  have := WeierstrassCurve.Affine.finite_torsion (W := E.toAffine)
  have hshaP_nonempty : Nonempty (E.shaPPrimary p) := ⟨0⟩
  have htors_nonempty : Nonempty (AddCommGroup.torsion E.toAffine.Point) := ⟨0⟩
  have htam_pos : 0 < E.tamagawaProduct (R := ℤ) := E.tamagawaProduct_pos (R := ℤ)
  have hshaP_pos : 0 < Nat.card (E.shaPPrimary p) := Nat.card_pos
  have htors_pos : 0 < Nat.card (AddCommGroup.torsion E.toAffine.Point) := Nat.card_pos
  rw [bsdAlgebraicRatio_def]
  positivity

/-- **The $p$-part of the Birch–Swinnerton-Dyer conjecture** for an elliptic curve `E` over `ℚ`:
for every continuation `F` of `E.LFunction` to a connected open set `U` containing `1`, letting
`r = analyticOrderNatAt F 1`, the $p$-primary Shafarevich–Tate group
$\mathrm{Sha}(E/\mathbb{Q})[p^\infty]$ is finite and the normalized leading Taylor coefficient
$(F^{(r)}(1) / r!) / (\Omega(E) \cdot \mathrm{Reg}(E/\mathbb{Q}))$ is a nonzero rational number
having the same $p$-adic valuation as `E.bsdAlgebraicRatio p`. -/
@[expose]
def BSDPPart (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : Prop :=
  ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → 1 ∈ U →
      let r := analyticOrderNatAt F 1
      Finite (E.shaPPrimary p) ∧
        ∃ q : ℚ, q ≠ 0 ∧
          (q : ℂ) = (iteratedDeriv r F 1 / (r.factorial : ℂ)) /
            ((E.minimalRealPeriod * E.toAffine.regulator : ℝ) : ℂ) ∧
          padicValRat p q = padicValRat p (E.bsdAlgebraicRatio p)

/-- Definitional unfolding of `WeierstrassCurve.BSDPPart`. -/
theorem bsdPPart_def (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) :
    E.BSDPPart p =
      (∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
        LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → 1 ∈ U →
          let r := analyticOrderNatAt F 1
          Finite (E.shaPPrimary p) ∧
            ∃ q : ℚ, q ≠ 0 ∧
              (q : ℂ) = (iteratedDeriv r F 1 / (r.factorial : ℂ)) /
                ((E.minimalRealPeriod * E.toAffine.regulator : ℝ) : ℂ) ∧
              padicValRat p q = padicValRat p (E.bsdAlgebraicRatio p)) :=
  rfl

/-- Logical equivalence characterizing `WeierstrassCurve.BSDPPart`. -/
@[simp, grind =]
theorem bsdPPart_iff (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) :
    E.BSDPPart p ↔
      ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
        LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → 1 ∈ U →
          let r := analyticOrderNatAt F 1
          Finite (E.shaPPrimary p) ∧
            ∃ q : ℚ, q ≠ 0 ∧
              (q : ℂ) = (iteratedDeriv r F 1 / (r.factorial : ℂ)) /
                ((E.minimalRealPeriod * E.toAffine.regulator : ℝ) : ℂ) ∧
              padicValRat p q = padicValRat p (E.bsdAlgebraicRatio p) :=
  Iff.rfl

private theorem padicValRat_fullAlgRatio_eq (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {p : ℕ} (hp : p.Prime) [Finite E.sha] :
    padicValRat p
        ((E.tamagawaProduct (R := ℤ) * Nat.card E.sha : ℚ) /
          (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℚ) ^ 2) =
      padicValRat p (E.bsdAlgebraicRatio p) := by
  have : Fact p.Prime := ⟨hp⟩
  have := WeierstrassCurve.Affine.finite_torsion (W := E.toAffine)
  have hsha_nonempty : Nonempty E.sha := ⟨0⟩
  have hshaP_nonempty : Nonempty (E.shaPPrimary p) := ⟨0⟩
  have htors_nonempty : Nonempty (AddCommGroup.torsion E.toAffine.Point) := ⟨0⟩
  have htam : (E.tamagawaProduct (R := ℤ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (E.tamagawaProduct_pos (R := ℤ)).ne'
  have hsha : (Nat.card E.sha : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hshaP : (Nat.card (E.shaPPrimary p) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have htors : (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℚ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [bsdAlgebraicRatio_def,
    padicValRat.div (mul_ne_zero htam hsha) htors,
    padicValRat.div (mul_ne_zero htam hshaP) htors,
    padicValRat.mul htam hsha, padicValRat.mul htam hshaP,
    ← padicValRat_of_nat (Nat.card E.sha),
    ← padicValRat_of_nat (Nat.card (E.shaPPrimary p)),
    ← Nat.padicValNat_def, ← Nat.padicValNat_def,
    padicValNat_card_shaPPrimary_eq E hp]

/-- **Full BSD implies the $p$-part of BSD for every prime $p$** when $\mathrm{Sha}(E/\mathbb{Q})$
is finite. -/
theorem BirchSwinnertonDyer.bsdPPart {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h : E.BirchSwinnertonDyer) [Finite E.sha] {p : ℕ} (hp : p.Prime) :
    E.BSDPPart p := by
  rw [bsdPPart_iff]
  intro F U hF h₁
  dsimp only
  have := WeierstrassCurve.Affine.finite_torsion (W := E.toAffine)
  have hfinP : Finite (E.shaPPrimary p) := E.finite_shaPPrimary_of_finite p
  refine ⟨hfinP, ?_⟩
  let q : ℚ := (E.tamagawaProduct (R := ℤ) * Nat.card E.sha : ℚ) /
    (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℚ) ^ 2
  have hsha_nonempty : Nonempty E.sha := ⟨0⟩
  have htors_nonempty : Nonempty (AddCommGroup.torsion E.toAffine.Point) := ⟨0⟩
  have htam_pos : 0 < E.tamagawaProduct (R := ℤ) := E.tamagawaProduct_pos (R := ℤ)
  have hsha_pos : 0 < Nat.card E.sha := Nat.card_pos
  have htors_pos : 0 < Nat.card (AddCommGroup.torsion E.toAffine.Point) := Nat.card_pos
  have hq_pos : 0 < q := by dsimp [q]; positivity
  refine ⟨q, hq_pos.ne', ?_, padicValRat_fullAlgRatio_eq E hp⟩
  have hlead := h.leadingCoeff_eq_bsdQuotient hF h₁
  have hperiod_pos : (0 : ℝ) < E.minimalRealPeriod * E.toAffine.regulator :=
    mul_pos E.minimalRealPeriod_pos E.toAffine.regulator_pos
  have hperiod_ne : ((E.minimalRealPeriod * E.toAffine.regulator : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hperiod_pos.ne'
  rw [hlead, E.bsdQuotient_def]
  have hreal : (q : ℝ) * (E.minimalRealPeriod * E.toAffine.regulator) =
      E.minimalRealPeriod * E.toAffine.regulator * Nat.card E.sha *
        E.tamagawaProduct (R := ℤ) /
          Nat.card (AddCommGroup.torsion E.toAffine.Point) ^ 2 := by
    dsimp [q]
    push_cast
    ring
  have hcomplex : ((q : ℂ) * ((E.minimalRealPeriod * E.toAffine.regulator : ℝ) : ℂ)) =
      ((E.minimalRealPeriod * E.toAffine.regulator * Nat.card E.sha *
        E.tamagawaProduct (R := ℤ) /
          Nat.card (AddCommGroup.torsion E.toAffine.Point) ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hreal
  exact (eq_div_iff hperiod_ne).mpr hcomplex

private theorem eq_one_of_pos_of_forall_prime_padicValRat_eq_zero {r : ℚ} (hr : 0 < r)
    (hval : ∀ p : ℕ, p.Prime → padicValRat p r = 0) : r = 1 := by
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  have hnum_ne : r.num ≠ 0 := hnum_pos.ne'
  have hnatAbs_ne : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum_ne
  have hden_ne : r.den ≠ 0 := r.den_nz
  have hval_split : ∀ p : ℕ, p.Prime →
      padicValInt p r.num = 0 ∧ multiplicity p r.den = 0 := by
    intro p hp
    rcases Rat.num_or_den_zero_padicVal r hp with hnum0 | hden0
    · refine ⟨hnum0, ?_⟩
      have hv := hval p hp
      rw [padicValRat_def, hnum0, Nat.cast_zero, zero_sub, neg_eq_zero, Nat.cast_eq_zero] at hv
      exact hv
    · refine ⟨?_, hden0⟩
      have hv := hval p hp
      rw [padicValRat_def, hden0, Nat.cast_zero, sub_zero, Nat.cast_eq_zero] at hv
      exact hv
  have hfac_num : ∀ p : ℕ, r.num.natAbs.factorization p = (1 : ℕ).factorization p := by
    intro p
    rw [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hp : p.Prime
    · rw [Nat.factorization_def _ hp, ← padicValInt.of_nat, Int.natCast_natAbs,
        abs_of_pos hnum_pos, (hval_split p hp).1]
    · rw [Nat.factorization_eq_zero_iff]
      exact Or.inl hp
  have hfac_den : ∀ p : ℕ, r.den.factorization p = (1 : ℕ).factorization p := by
    intro p
    rw [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hp : p.Prime
    · rw [Nat.factorization_def _ hp, (hval_split p hp).2]
    · rw [Nat.factorization_eq_zero_iff]
      exact Or.inl hp
  have hnum_abs_one : r.num.natAbs = 1 :=
    Nat.eq_of_factorization_eq hnatAbs_ne one_ne_zero hfac_num
  have hden_one : r.den = 1 := Nat.eq_of_factorization_eq hden_ne one_ne_zero hfac_den
  have hnum_one : r.num = 1 := by
    have := Int.natAbs_eq r.num
    omega
  exact Rat.ext hnum_one hden_one

private theorem eq_of_pos_of_forall_prime_padicValRat_eq {q₁ q₂ : ℚ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h : ∀ p : ℕ, p.Prime → padicValRat p q₁ = padicValRat p q₂) : q₁ = q₂ := by
  have hdiv_pos : 0 < q₁ / q₂ := div_pos hq₁ hq₂
  have hdiv_one : q₁ / q₂ = 1 := by
    refine eq_one_of_pos_of_forall_prime_padicValRat_eq_zero hdiv_pos fun p hp ↦ ?_
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.div hq₁.ne' hq₂.ne', h p hp, sub_self]
  exact (div_eq_one_iff_eq hq₂.ne').mp hdiv_one

/-- **Global BSD leading-coefficient reconstruction from all $p$-parts**: if
$\mathrm{Sha}(E/\mathbb{Q})$ is finite and a positive rational number $q$ satisfies
$v_p(q) = v_p(\mathrm{bsdAlgebraicRatio}_p(E))$ for every prime $p$, then
$q \cdot \Omega(E) \cdot \mathrm{Reg}(E/\mathbb{Q}) = \mathrm{bsdQuotient}(E)$. -/
theorem bsdQuotient_eq_of_forall_prime_bsdPPart (E : WeierstrassCurve ℚ) [E.IsElliptic]
    [Finite E.sha] {q : ℚ} (hq : 0 < q)
    (hp : ∀ p : ℕ, p.Prime → padicValRat p q = padicValRat p (E.bsdAlgebraicRatio p)) :
    (q : ℝ) * (E.minimalRealPeriod * E.toAffine.regulator) = E.bsdQuotient := by
  have := WeierstrassCurve.Affine.finite_torsion (W := E.toAffine)
  let qFull : ℚ := (E.tamagawaProduct (R := ℤ) * Nat.card E.sha : ℚ) /
    (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℚ) ^ 2
  have hsha_nonempty : Nonempty E.sha := ⟨0⟩
  have htors_nonempty : Nonempty (AddCommGroup.torsion E.toAffine.Point) := ⟨0⟩
  have htam_pos : 0 < E.tamagawaProduct (R := ℤ) := E.tamagawaProduct_pos (R := ℤ)
  have hsha_pos : 0 < Nat.card E.sha := Nat.card_pos
  have htors_pos : 0 < Nat.card (AddCommGroup.torsion E.toAffine.Point) := Nat.card_pos
  have hqFull_pos : 0 < qFull := by dsimp [qFull]; positivity
  have hq_eq : q = qFull := by
    refine eq_of_pos_of_forall_prime_padicValRat_eq hq hqFull_pos fun p hprime ↦ ?_
    exact (hp p hprime).trans (padicValRat_fullAlgRatio_eq E hprime).symm
  rw [hq_eq, E.bsdQuotient_def]
  dsimp [qFull]
  push_cast
  ring

/-! ### 4. Local Reduction at a Rational Prime and Cyclic Prime-Degree Isogenies -/

/-- The height-one prime ideal `(p)` in `Spec ℤ` attached to a rational prime `p`. -/
@[expose]
def intPrimeSpectrum (p : ℕ) [hp : Fact p.Prime] :
    IsDedekindDomain.HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)
  ne_bot := by simp [hp.out.ne_zero]

/-- An elliptic curve `E` over `ℚ` has **good reduction at a prime `p`** if its minimal model
over the localization $\mathbb{Z}_{(p)}$ has good reduction. -/
@[expose]
def HasGoodReductionAt (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : Prop :=
  (E.minimal (Localization.AtPrime (intPrimeSpectrum p).asIdeal)).HasGoodReduction
    (Localization.AtPrime (intPrimeSpectrum p).asIdeal)

/-- Definitional unfolding of `WeierstrassCurve.HasGoodReductionAt`. -/
theorem hasGoodReductionAt_def (E : WeierstrassCurve ℚ)
    (p : ℕ) [Fact p.Prime] :
    E.HasGoodReductionAt p =
      (E.minimal (Localization.AtPrime (intPrimeSpectrum p).asIdeal)).HasGoodReduction
        (Localization.AtPrime (intPrimeSpectrum p).asIdeal) :=
  rfl

/-- Logical equivalence characterizing `WeierstrassCurve.HasGoodReductionAt`. -/
@[simp, grind =]
theorem hasGoodReductionAt_iff (E : WeierstrassCurve ℚ)
    (p : ℕ) [Fact p.Prime] :
    E.HasGoodReductionAt p ↔
      (E.minimal (Localization.AtPrime (intPrimeSpectrum p).asIdeal)).HasGoodReduction
        (Localization.AtPrime (intPrimeSpectrum p).asIdeal) :=
  Iff.rfl

/-- An elliptic curve `E` over `ℚ` has **multiplicative reduction at a prime `p`** if its minimal
model over the localization $\mathbb{Z}_{(p)}$ has multiplicative reduction. -/
@[expose]
def HasMultiplicativeReductionAt (E : WeierstrassCurve ℚ)
    (p : ℕ) [Fact p.Prime] : Prop :=
  (E.minimal (Localization.AtPrime (intPrimeSpectrum p).asIdeal)).HasMultiplicativeReduction
    (Localization.AtPrime (intPrimeSpectrum p).asIdeal)

/-- Definitional unfolding of `WeierstrassCurve.HasMultiplicativeReductionAt`. -/
theorem hasMultiplicativeReductionAt_def (E : WeierstrassCurve ℚ)
    (p : ℕ) [Fact p.Prime] :
    E.HasMultiplicativeReductionAt p =
      (E.minimal (Localization.AtPrime (intPrimeSpectrum p).asIdeal)).HasMultiplicativeReduction
        (Localization.AtPrime (intPrimeSpectrum p).asIdeal) :=
  rfl

/-- Logical equivalence characterizing `WeierstrassCurve.HasMultiplicativeReductionAt`. -/
@[simp, grind =]
theorem hasMultiplicativeReductionAt_iff (E : WeierstrassCurve ℚ)
    (p : ℕ) [Fact p.Prime] :
    E.HasMultiplicativeReductionAt p ↔
      (E.minimal (Localization.AtPrime (intPrimeSpectrum p).asIdeal)).HasMultiplicativeReduction
        (Localization.AtPrime (intPrimeSpectrum p).asIdeal) :=
  Iff.rfl

/-- Good reduction and multiplicative reduction at the same prime `p` are mutually exclusive. -/
theorem not_hasGoodReductionAt_and_hasMultiplicativeReductionAt (E : WeierstrassCurve ℚ)
    (p : ℕ) [Fact p.Prime] :
    ¬ (E.HasGoodReductionAt p ∧ E.HasMultiplicativeReductionAt p) := by
  rintro ⟨hgood, hmult⟩
  exact hgood.not_hasMultiplicativeReduction
    (Localization.AtPrime (intPrimeSpectrum p).asIdeal) hmult

/-- An elliptic curve `E` over a field `F` **has a cyclic prime-degree isogeny of degree `p`** if
`p` is prime and there exists an elliptic curve `E'` over `F` and an `F`-isogeny `E → E'` of
degree `p`. -/
@[expose]
def HasCyclicPrimeIsogeny {F : Type*} [Field F] (E : WeierstrassCurve F)
    (p : ℕ) : Prop :=
  p.Prime ∧
    ∃ (E' : WeierstrassCurve F) (_ : E'.IsElliptic)
      (φ : TauCeti.Isogeny E.toAffine E'.toAffine), φ.degree = p

/-- Definitional unfolding of `WeierstrassCurve.HasCyclicPrimeIsogeny`. -/
theorem hasCyclicPrimeIsogeny_def {F : Type*} [Field F] (E : WeierstrassCurve F)
    (p : ℕ) :
    E.HasCyclicPrimeIsogeny p =
      (p.Prime ∧
        ∃ (E' : WeierstrassCurve F) (_ : E'.IsElliptic)
          (φ : TauCeti.Isogeny E.toAffine E'.toAffine), φ.degree = p) :=
  rfl

/-- Logical equivalence characterizing `WeierstrassCurve.HasCyclicPrimeIsogeny`. -/
@[simp, grind =]
theorem hasCyclicPrimeIsogeny_iff {F : Type*} [Field F] (E : WeierstrassCurve F)
    (p : ℕ) :
    E.HasCyclicPrimeIsogeny p ↔
      p.Prime ∧
        ∃ (E' : WeierstrassCurve F) (_ : E'.IsElliptic)
          (φ : TauCeti.Isogeny E.toAffine E'.toAffine), φ.degree = p :=
  Iff.rfl

/-- Any `F`-isogeny of prime degree `p` (with `p ≠ 0` in `F`) has cyclic geometric kernel in the
sense of `WeierstrassCurve.IsCyclicOfDegree`. -/
theorem isCyclicOfDegree_of_hasCyclicPrimeIsogeny {F : Type*} [Field F]
    {E : WeierstrassCurve F} [E.IsElliptic] {p : ℕ} (hpF : (p : F) ≠ 0)
    (h : E.HasCyclicPrimeIsogeny p) :
    ∃ (E' : WeierstrassCurve F) (_ : E'.IsElliptic)
      (φ : TauCeti.Isogeny E.toAffine E'.toAffine), IsCyclicOfDegree φ p := by
  obtain ⟨hp, E', hE', φ, hdeg⟩ := h
  exact ⟨E', hE', φ, IsCyclicOfDegree.of_prime φ hp hdeg hpF⟩

/-! ### 5. Unconditional Positive and Negative Witnesses -/

/-- Positive and negative reduction witnesses on Cremona curve `11a1`: `11a1` has good reduction
at `2` and multiplicative (hence not good) reduction at `11`. -/
theorem reductionAt_curve11a1_witnesses :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    (TauCeti.WorkedExamples.curve11a1.baseChange ℚ).HasGoodReductionAt 2 ∧
      ¬ (TauCeti.WorkedExamples.curve11a1.baseChange ℚ).HasGoodReductionAt 11 ∧
      (TauCeti.WorkedExamples.curve11a1.baseChange ℚ).HasMultiplicativeReductionAt 11 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h2 : (TauCeti.WorkedExamples.curve11a1.baseChange ℚ).HasGoodReductionAt 2 := by
    rw [hasGoodReductionAt_iff]
    rw [TauCeti.WorkedExamples.hasGoodReduction_curve11a1_iff]
    change (11 : ℤ) ∉ Ideal.span {(2 : ℤ)}
    rw [Ideal.mem_span_singleton]
    decide
  have h11 : (TauCeti.WorkedExamples.curve11a1.baseChange ℚ).HasMultiplicativeReductionAt 11 := by
    rw [hasMultiplicativeReductionAt_iff]
    exact TauCeti.WorkedExamples.hasMultiplicativeReduction_curve11a1
      (intPrimeSpectrum 11) (Ideal.mem_span_singleton_self _)
  exact ⟨h2, fun hg ↦ not_hasGoodReductionAt_and_hasMultiplicativeReductionAt _ 11 ⟨hg, h11⟩, h11⟩

/-- Negative good-reduction and multiplicative-reduction witnesses on `y² = x³ - x` at `p = 2`
(additive reduction at `2`). -/
theorem not_good_or_multiplicativeReductionAt_curveX3SubX_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ (TauCeti.CurveX3SubX.curve ℚ).HasGoodReductionAt 2 ∧
      ¬ (TauCeti.CurveX3SubX.curve ℚ).HasMultiplicativeReductionAt 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hv, hadd⟩ := hasAdditiveReduction_curveX3SubX_two
  have hadd' :
      ((TauCeti.CurveX3SubX.curve ℚ).minimal
        (Localization.AtPrime (intPrimeSpectrum 2).asIdeal)).HasAdditiveReduction
          (Localization.AtPrime (intPrimeSpectrum 2).asIdeal) := by
    have hv' : v = intPrimeSpectrum 2 := IsDedekindDomain.HeightOneSpectrum.ext hv
    rwa [← hv']
  exact ⟨fun hg ↦ hadd'.not_hasGoodReduction _ hg,
    fun hm ↦ hadd'.not_hasMultiplicativeReduction _ hm⟩

/-- Positive and negative `HasCyclicPrimeIsogeny` witnesses over `ℚ`: `y² = x³ + 1` admits a
cyclic `2`-isogeny via `veluDegTwo`, whereas `4` is not prime so `HasCyclicPrimeIsogeny E 4`
always fails. -/
theorem hasCyclicPrimeIsogeny_witnesses :
    let _ : (shortCurve (0 : ℚ) 1).IsElliptic := by
      rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
      norm_num
    (shortCurve (0 : ℚ) 1).HasCyclicPrimeIsogeny 2 ∧
      ¬ (shortCurve (0 : ℚ) 1).HasCyclicPrimeIsogeny 4 := by
  let hΔ : (shortCurve (0 : ℚ) 1).IsElliptic := by
    rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    norm_num
  have hx₀ : (-1 : ℚ) ^ 3 + 0 * (-1) + 1 = 0 := by norm_num
  have hcod := isElliptic_veluDegTwoCodomain hΔ hx₀
  refine ⟨⟨Nat.prime_two, _, hcod, veluDegTwo hx₀, degree_veluDegTwo hΔ hx₀⟩, fun h ↦ ?_⟩
  exact (by decide : ¬ Nat.Prime 4) h.1

/-- Positive and negative `padicValRat` equality witnesses illustrating the $p$-adic valuation
condition in `WeierstrassCurve.BSDPPart`: $6/5$ and $6/7$ agree in $2$-adic valuation ($v_2 = 1$),
whereas they differ in $5$-adic valuation ($v_5(6/5) = -1 \ne 0 = v_5(6/7)$). -/
theorem padicValRat_agreement_and_separation_witnesses :
    padicValRat 2 (6 / 5 : ℚ) = padicValRat 2 (6 / 7 : ℚ) ∧
      padicValRat 2 (6 / 5 : ℚ) = 1 ∧
      padicValRat 5 (6 / 5 : ℚ) ≠ padicValRat 5 (6 / 7 : ℚ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h2a : padicValRat 2 (6 / 5 : ℚ) = 1 := by
    rw [padicValRat_def]
    norm_num
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, padicValInt.of_nat,
      show (6 : ℕ) = 2 * 3 by norm_num, Nat.multiplicity_mul (by decide) (by decide),
      Nat.Prime.multiplicity_self, multiplicity_primes (by decide), multiplicity_primes (by decide)]
    norm_num
  have h2b : padicValRat 2 (6 / 7 : ℚ) = 1 := by
    rw [padicValRat_def]
    norm_num
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, padicValInt.of_nat,
      show (6 : ℕ) = 2 * 3 by norm_num, Nat.multiplicity_mul (by decide) (by decide),
      Nat.Prime.multiplicity_self, multiplicity_primes (by decide), multiplicity_primes (by decide)]
    norm_num
  have h5a : padicValRat 5 (6 / 5 : ℚ) = -1 := by
    rw [padicValRat_def]
    norm_num
  have h5b : padicValRat 5 (6 / 7 : ℚ) = 0 := by
    rw [padicValRat_def]
    norm_num
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, padicValInt.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide), multiplicity_primes (by decide)]
    norm_num
  refine ⟨h2a.trans h2b.symm, h2a, ?_⟩
  rw [h5a, h5b]
  decide

end WeierstrassCurve

end

