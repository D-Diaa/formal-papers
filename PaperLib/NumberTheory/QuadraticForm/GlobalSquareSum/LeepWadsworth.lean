module

public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.LocalField.Squares
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Algebra.Field.Shrink
import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.Global.Approximation.SquareClass
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.QuadraticForm.Global.Transport

/-!
# Leep--Wadsworth Prime Approximation Modulo Squares

Let $K$ be an algebraic number field with ring of integers $\mathcal{O}_K$, and let $S$ be a finite
set of nonzero prime ideals of $\mathcal{O}_K$. A foundational local-to-global step in the theory
of sums of squares and quadratic forms over global fields, due to Leep and Wadsworth
(Lemma 2.1 of D. B. Leep and A. R. Wadsworth, *The transfer ideal of quadratic forms and a
Hasse norm theorem mod squares*, Trans. Amer. Math. Soc. **315** (1989), 415--432; see also
their 1992 global square-sum applications), approximates any prescribed global unit $c \in K^\times$
(or any prescribed family of local square classes on $S$ and the real places of $K$) by a global
unit $b \in K^\times$ and a prime $\mathfrak{q} \notin S$ such that:

1. $\mathfrak{q} \notin S$;
2. $\mathrm{ord}_{\mathfrak{q}}(b) = 1$;
3. $\mathrm{ord}_{\mathfrak{p}}(b)$ is even at every finite place
   $\mathfrak{p} \notin S \cup \{\mathfrak{q}\}$;
4. $b$ and $c$ have the same sign at every real infinite place of $K$;
5. $b / c$ lies in the deep unit filtration step $U(K_v, 2 v(2) + 1) \subseteq (K_v^\times)^2$ at
   every $v \in S$.

We prove a strengthened quantitative version under standard Lean axioms at full universe
generality (`{K : Type*} [Field K] [NumberField K]`): the set of primes $\mathfrak{q} \notin S$
admitting such a witness $b \in K^\times$ contains a subset of **strictly positive Dirichlet
density** $\delta = 1 / [L : K] > 0$, cut out via the ray class field $L / K$ of modulus
$\mathfrak{m} = \prod_{v \in S} \mathfrak{p}_v^{2 v(2) + 1} \cdot \infty_{\mathbb{R}}$ and the
abelian Chebotarev density theorem. Combining this single-element theorem with weak approximation
in local square classes yields the full multi-place family version for arbitrary local targets on
$S$ and the real places of $K$.

## Main declarations

- `PaperLib.NumberField.IsLeepWadsworthSingleWitness`: single-unit Leep--Wadsworth witness
  predicate for $(S, c, \mathfrak{q}, b)$, with unfolding (`_def`,
  `isLeepWadsworthSingleWitness_iff`) and local square-class / sign projections
  (`isSquare_unitAtRealPlace_div`, `sign_embedding_eq`, `isSquare_unitAtFinitePlace_div`,
  `not_isSquare_unitAtFinitePlace_at`).
- `PaperLib.NumberField.IsLeepWadsworthFamilyWitness`: multi-place family witness predicate for
  prescribed local units on $S$ and the real places of $K$, bridged from single-unit witnesses via
  `PaperLib.NumberField.IsLeepWadsworthSingleWitness.toFamilyWitness`.
- `PaperLib.NumberField.exists_positiveDensity_leepWadsworth_single`,
  `PaperLib.NumberField.infinite_leepWadsworth_single`,
  `PaperLib.NumberField.exists_leepWadsworth_single`: positive-Dirichlet-density, infinitude, and
  existence of Leep--Wadsworth primes for a single global unit $c \in K^\times$.
- `PaperLib.NumberField.exists_positiveDensity_leepWadsworth_family`,
  `PaperLib.NumberField.infinite_leepWadsworth_family`,
  `PaperLib.NumberField.exists_leepWadsworth_family`: positive-Dirichlet-density, infinitude, and
  existence of Leep--Wadsworth primes for arbitrary prescribed local square classes on $S$ and real
  places.
- `PaperLib.NumberField.exists_positiveDensity_leepWadsworth_rat_dyadic_neg_three`,
  `PaperLib.NumberField.isLeepWadsworthSingleWitness_rat_dyadic_neg_three_nineteen`: concrete
  non-vacuity and explicit witness checks over $K = \mathbb{Q}$ at the dyadic place $S = \{(2)\}$
  with $c = -3$ and $b = -19$ ($\mathfrak{q} = (19)$).
-/

public section

open scoped NumberField nonZeroDivisors symmDiff WithZero
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace

namespace PaperLib.NumberField

/-! ### Automatic residue-field finiteness for height-one primes of `𝓞 K` -/

/-- For every number field `K` and height-one prime `v` of `𝓞 K`, the residue field
`𝓞 K ⧸ v.asIdeal` is finite. -/
local instance instFiniteQuotientRingOfIntegersAsIdeal {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Finite (𝓞 K ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-! ### Witness predicates and local square-class projections -/

section WitnessPredicates

variable {K : Type*} [Field K] [NumberField K]

/-- Single-unit Leep--Wadsworth witness predicate: for a finite set `S` of finite places of `K` and
a global unit `c : Kˣ`, a finite place `q` and a global unit `b : Kˣ` form a Leep--Wadsworth
witness when `q ∉ S`, `b` has normalized `q`-adic valuation `1`, `b` has even normalized valuation
at every finite place outside `insert q ↑S`, `b` and `c` have strictly positive product under every
real embedding of `K`, and `b / c` lies in the deep unit filtration step
`U(K_v, 2 * dyadicLevel K_v + 1)` at every `v ∈ S`. -/
@[expose]
def IsLeepWadsworthSingleWitness (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ)
    (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ) : Prop :=
  q ∉ S ∧
    (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
    (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
      Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd)) ∧
    (∀ w : {w : InfinitePlace K // w.IsReal},
      0 < embedding_of_isReal w.2 (b : K) * embedding_of_isReal w.2 (c : K)) ∧
    ∀ v ∈ S, v.unitAtFinitePlace (b / c) ∈
      TauCeti.unitFiltration (v.adicCompletion K)
        (2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1)

/-- Definitional expansion of `PaperLib.NumberField.IsLeepWadsworthSingleWitness`. -/
theorem isLeepWadsworthSingleWitness_def (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ)
    (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ) :
    IsLeepWadsworthSingleWitness S c q b =
      (q ∉ S ∧
        (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
        (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
          Even ((TauCeti.normalizedValuation (p.adicCompletion K)
            (p.unitAtFinitePlace b)).toAdd)) ∧
        (∀ w : {w : InfinitePlace K // w.IsReal},
          0 < embedding_of_isReal w.2 (b : K) * embedding_of_isReal w.2 (c : K)) ∧
        ∀ v ∈ S, v.unitAtFinitePlace (b / c) ∈
          TauCeti.unitFiltration (v.adicCompletion K)
            (2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1)) :=
  rfl

@[grind =]
theorem isLeepWadsworthSingleWitness_iff {S : Finset (HeightOneSpectrum (𝓞 K))} {c : Kˣ}
    {q : HeightOneSpectrum (𝓞 K)} {b : Kˣ} :
    IsLeepWadsworthSingleWitness S c q b ↔
      q ∉ S ∧
        (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
        (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
          Even ((TauCeti.normalizedValuation (p.adicCompletion K)
            (p.unitAtFinitePlace b)).toAdd)) ∧
        (∀ w : {w : InfinitePlace K // w.IsReal},
          0 < embedding_of_isReal w.2 (b : K) * embedding_of_isReal w.2 (c : K)) ∧
        ∀ v ∈ S, v.unitAtFinitePlace (b / c) ∈
          TauCeti.unitFiltration (v.adicCompletion K)
            (2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1) :=
  Iff.rfl

namespace IsLeepWadsworthSingleWitness

variable {S : Finset (HeightOneSpectrum (𝓞 K))} {c : Kˣ} {q : HeightOneSpectrum (𝓞 K)} {b : Kˣ}

/-- The witness prime `q` lies outside `S`. -/
theorem notMem (h : IsLeepWadsworthSingleWitness S c q b) : q ∉ S :=
  h.1

/-- At the witness prime `q`, `b` has normalized valuation `1`. -/
theorem toAdd_normalizedValuation_eq_one (h : IsLeepWadsworthSingleWitness S c q b) :
    (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 :=
  h.2.1

/-- At every finite place `p` outside `insert q ↑S`, `b` has even normalized valuation. -/
theorem even_toAdd_normalizedValuation_of_notMem (h : IsLeepWadsworthSingleWitness S c q b)
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K)))) :
    Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd) :=
  h.2.2.1 p hp

/-- At every finite place `p ≠ q` with `p ∉ S`, `b` has even normalized valuation. -/
theorem even_toAdd_normalizedValuation (h : IsLeepWadsworthSingleWitness S c q b)
    {p : HeightOneSpectrum (𝓞 K)} (hpq : p ≠ q) (hpS : p ∉ S) :
    Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd) :=
  h.even_toAdd_normalizedValuation_of_notMem (by simp [hpq, hpS])

/-- At every real infinite place `w`, the real embeddings of `b` and `c` have positive product. -/
theorem mul_embedding_pos (h : IsLeepWadsworthSingleWitness S c q b)
    (w : {w : InfinitePlace K // w.IsReal}) :
    0 < embedding_of_isReal w.2 (b : K) * embedding_of_isReal w.2 (c : K) :=
  h.2.2.2.1 w

/-- At every `v ∈ S`, the localized quotient `b / c` lies in the deep unit filtration step
`U(K_v, 2 * dyadicLevel K_v + 1)`. -/
theorem unitAtFinitePlace_div_mem_unitFiltration (h : IsLeepWadsworthSingleWitness S c q b)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    v.unitAtFinitePlace (b / c) ∈
      TauCeti.unitFiltration (v.adicCompletion K)
        (2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1) :=
  h.2.2.2.2 v hv

/-- At every real infinite place `w`, the ratio `unitAtRealPlace w b / unitAtRealPlace w c` is a
square in `ℝˣ`. -/
theorem isSquare_unitAtRealPlace_div (h : IsLeepWadsworthSingleWitness S c q b)
    (w : {w : InfinitePlace K // w.IsReal}) :
    IsSquare (TauCeti.unitAtRealPlace w b / TauCeti.unitAtRealPlace w c) := by
  rw [Units.isSquare_iff_pos, Units.val_div_eq_div_val, TauCeti.unitAtRealPlace_apply,
    TauCeti.unitAtRealPlace_apply]
  exact div_pos_iff.mpr ((mul_pos_iff.mp (h.mul_embedding_pos w)).imp id id)

/-- At every real infinite place `w`, `b` and `c` have equal `Real.sign` under `w`. -/
theorem sign_embedding_eq (h : IsLeepWadsworthSingleWitness S c q b)
    (w : {w : InfinitePlace K // w.IsReal}) :
    Real.sign (embedding_of_isReal w.2 (b : K)) =
      Real.sign (embedding_of_isReal w.2 (c : K)) := by
  rcases mul_pos_iff.mp (h.mul_embedding_pos w) with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · rw [Real.sign_of_pos hb, Real.sign_of_pos hc]
  · rw [Real.sign_of_neg hb, Real.sign_of_neg hc]

/-- At every `v ∈ S`, the localized ratio `v.unitAtFinitePlace b / v.unitAtFinitePlace c` is a
square in `(v.adicCompletion K)ˣ`. -/
theorem isSquare_unitAtFinitePlace_div (h : IsLeepWadsworthSingleWitness S c q b)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S) :
    IsSquare (v.unitAtFinitePlace b / v.unitAtFinitePlace c) := by
  rw [← map_div]
  exact Subgroup.mem_square.mp
    (TauCeti.unitFiltration_le_square two_ne_zero (h.unitAtFinitePlace_div_mem_unitFiltration hv))

/-- At the witness prime `q`, `q.unitAtFinitePlace b` is not a square in `(q.adicCompletion K)ˣ`
because its normalized valuation is `1` (odd). -/
theorem not_isSquare_unitAtFinitePlace_at (h : IsLeepWadsworthSingleWitness S c q b) :
    ¬ IsSquare (q.unitAtFinitePlace b) := by
  intro hsq
  have hev : Even ((TauCeti.normalizedValuation (q.adicCompletion K)
      (q.unitAtFinitePlace b)).toAdd) :=
    TauCeti.even_toAdd_normalizedValuation_of_isSquare hsq
  rw [h.toAdd_normalizedValuation_eq_one] at hev
  exact Int.not_even_one hev

end IsLeepWadsworthSingleWitness

/-- Multi-place family Leep--Wadsworth witness predicate: for a finite set `S` of finite places of
`K`, prescribed local units `γFin` on `S`, and prescribed real units `γReal` at the real places of
`K`, a finite place `q` and global unit `b : Kˣ` form a family witness when `q ∉ S`, `b` has
normalized `q`-adic valuation `1`, `b` has even normalized valuation outside `insert q ↑S`,
`unitAtRealPlace w b / γReal w` is a square at every real place `w`, and
`v.1.unitAtFinitePlace b / γFin v` is a square for every `v : S`. -/
@[expose]
def IsLeepWadsworthFamilyWitness (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.1.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ)
    (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ) : Prop :=
  q ∉ S ∧
    (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
    (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
      Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd)) ∧
    (∀ w : {w : InfinitePlace K // w.IsReal},
      IsSquare (TauCeti.unitAtRealPlace w b / γReal w)) ∧
    ∀ v : S, IsSquare (v.1.unitAtFinitePlace b / γFin v)

/-- Definitional expansion of `PaperLib.NumberField.IsLeepWadsworthFamilyWitness`. -/
theorem isLeepWadsworthFamilyWitness_def (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.1.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ)
    (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ) :
    IsLeepWadsworthFamilyWitness S γFin γReal q b =
      (q ∉ S ∧
        (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
        (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
          Even ((TauCeti.normalizedValuation (p.adicCompletion K)
            (p.unitAtFinitePlace b)).toAdd)) ∧
        (∀ w : {w : InfinitePlace K // w.IsReal},
          IsSquare (TauCeti.unitAtRealPlace w b / γReal w)) ∧
        ∀ v : S, IsSquare (v.1.unitAtFinitePlace b / γFin v)) :=
  rfl

@[grind =]
theorem isLeepWadsworthFamilyWitness_iff {S : Finset (HeightOneSpectrum (𝓞 K))}
    {γFin : ∀ v : S, (v.1.adicCompletion K)ˣ}
    {γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ}
    {q : HeightOneSpectrum (𝓞 K)} {b : Kˣ} :
    IsLeepWadsworthFamilyWitness S γFin γReal q b ↔
      q ∉ S ∧
        (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
        (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
          Even ((TauCeti.normalizedValuation (p.adicCompletion K)
            (p.unitAtFinitePlace b)).toAdd)) ∧
        (∀ w : {w : InfinitePlace K // w.IsReal},
          IsSquare (TauCeti.unitAtRealPlace w b / γReal w)) ∧
        ∀ v : S, IsSquare (v.1.unitAtFinitePlace b / γFin v) :=
  Iff.rfl

/-- Combining a single-unit Leep--Wadsworth witness for `c` with square-class approximations of
`(γFin, γReal)` by `c` yields a multi-place family witness for `(γFin, γReal)`. -/
theorem IsLeepWadsworthSingleWitness.toFamilyWitness
    {S : Finset (HeightOneSpectrum (𝓞 K))} {c : Kˣ}
    {γFin : ∀ v : S, (v.1.adicCompletion K)ˣ}
    {γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ}
    {q : HeightOneSpectrum (𝓞 K)} {b : Kˣ}
    (hb : IsLeepWadsworthSingleWitness S c q b)
    (hcFin : ∀ v : S, IsSquare (v.1.unitAtFinitePlace c / γFin v))
    (hcReal : ∀ w : {w : InfinitePlace K // w.IsReal},
      IsSquare (TauCeti.unitAtRealPlace w c / γReal w)) :
    IsLeepWadsworthFamilyWitness S γFin γReal q b := by
  refine ⟨hb.notMem, hb.toAdd_normalizedValuation_eq_one,
    fun p hp ↦ hb.even_toAdd_normalizedValuation_of_notMem hp, fun w ↦ ?_, fun v ↦ ?_⟩
  · rw [← div_mul_div_cancel (TauCeti.unitAtRealPlace w b) (TauCeti.unitAtRealPlace w c) (γReal w)]
    exact (hb.isSquare_unitAtRealPlace_div w).mul (hcReal w)
  · rw [← div_mul_div_cancel (v.1.unitAtFinitePlace b) (v.1.unitAtFinitePlace c) (γFin v)]
    exact (hb.isSquare_unitAtFinitePlace_div v.1 v.2).mul (hcFin v)

end WitnessPredicates

/-! ### Private valuation, ray-class, and universe-transport helpers -/

section PrivateHelpers

/-- On `v.unitAtFinitePlace u`, the normalized valuation of `v.adicCompletion K` cast to `ℤᵐ⁰`
is the inverse of `v.valuation K u`. -/
private theorem coe_normalizedValuation_unitAtFinitePlace
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u) : ℤᵐ⁰) =
      (v.valuation K (u : K))⁻¹ := by
  rw [← TauCeti.normalizedValuationWithZero_coe, v.normalizedValuationWithZero_adicCompletion,
    v.valued_unitAtFinitePlace]

/-- The additive normalized valuation of `v.unitAtFinitePlace u` equals the multiplicity of `v` in
the principal fractional ideal `(u)`. -/
private theorem toAdd_normalizedValuation_unitAtFinitePlace_eq_count
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u)).toAdd =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K)) := by
  have hexp :
      WithZero.exp (TauCeti.normalizedValuation (v.adicCompletion K)
          (v.unitAtFinitePlace u)).toAdd =
        (v.valuation K (u : K))⁻¹ := by
    rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
    exact coe_normalizedValuation_unitAtFinitePlace v u
  have hlog := congrArg WithZero.log hexp
  rw [WithZero.log_exp, WithZero.log_inv] at hlog
  rw [hlog, ← FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K v u,
    coe_toPrincipalIdeal]

/-- Nonvanishing of the additive normalized valuation of `v.unitAtFinitePlace u` is equivalent to
`v.valuation K u ≠ 1`. -/
private theorem toAdd_normalizedValuation_ne_zero_iff_valuation_ne_one
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u)).toAdd ≠ 0 ↔
      v.valuation K (u : K) ≠ 1 := by
  rw [ne_eq, ne_eq, toAdd_eq_zero, ← WithZero.coe_inj, WithZero.coe_one,
    coe_normalizedValuation_unitAtFinitePlace v u, inv_eq_one]

/-- Only finitely many finite places of `K` have nonzero normalized valuation on `u : Kˣ`. -/
private theorem finite_setOf_toAdd_normalizedValuation_ne_zero
    {K : Type*} [Field K] [NumberField K] (u : Kˣ) :
    {v : HeightOneSpectrum (𝓞 K) |
      (TauCeti.normalizedValuation (v.adicCompletion K)
        (v.unitAtFinitePlace u)).toAdd ≠ 0}.Finite := by
  refine (HeightOneSpectrum.finite_setOfPred_valuation_ne_one u.ne_zero).subset fun v hv ↦ ?_
  exact (toAdd_normalizedValuation_ne_zero_iff_valuation_ne_one v u).mp hv

/-- A prime element dividing a finite product divides one of the factors. -/
private theorem exists_mem_dvd_of_prime_dvd_prod {ι R : Type*} [CommSemiring R] {p : R}
    (hp : Prime p) {s : Finset ι} {f : ι → R} (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (hp.not_dvd_one (by simpa using hdvd))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_or_dvd hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, his, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩

/-- Divisibility between height-one prime ideals of a Dedekind domain forces equality of primes. -/
private theorem eq_of_asIdeal_dvd_asIdeal {R : Type*} [CommRing R] [IsDedekindDomain R]
    {p v : HeightOneSpectrum R} (h : p.asIdeal ∣ v.asIdeal) : p = v :=
  HeightOneSpectrum.ext (v.isMaximal.eq_of_le p.isPrime.ne_top (Ideal.dvd_iff_le.mp h)).symm

/-- For the product `∏ r ∈ T, r.asIdeal` times `q.asIdeal`, the fractional-ideal multiplicity at
any prime `p` is `(if p ∈ T then 1 else 0) + (if q = p then 1 else 0)`. -/
private theorem count_prod_asIdeal_mul_asIdeal {K : Type*} [Field K] [NumberField K]
    (T : Finset (HeightOneSpectrum (𝓞 K))) (q p : HeightOneSpectrum (𝓞 K))
    [DecidablePred (· ∈ T)] [DecidableEq (HeightOneSpectrum (𝓞 K))] :
    FractionalIdeal.count K p
        ((((∏ r ∈ T, r.asIdeal) * q.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) =
      (if p ∈ T then 1 else 0) + (if q = p then 1 else 0) := by
  have hcoe_prod : (((∏ r ∈ T, r.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) =
      ∏ r ∈ T, (r.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
    induction T using Finset.cons_induction with
    | empty => simp
    | cons r s hrs ih =>
      rw [Finset.prod_cons, Finset.prod_cons, FractionalIdeal.coeIdeal_mul, ih]
  have hprod_ne : (((∏ r ∈ T, r.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ ↦ r.ne_bot)
  have hq_ne : (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot
  have hsum : (∑ r ∈ T, FractionalIdeal.count K p (r.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) =
      if p ∈ T then 1 else 0 := by
    simp_rw [FractionalIdeal.count_maximal]
    simp
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K p hprod_ne hq_ne, hcoe_prod,
    FractionalIdeal.count_prod K p T (fun r ↦ (r.asIdeal : FractionalIdeal (𝓞 K)⁰ K))
      (fun r _ ↦ FractionalIdeal.coeIdeal_ne_zero.mpr r.ne_bot),
    FractionalIdeal.count_maximal, hsum]

/-- Single-unit Leep--Wadsworth theorem with positive Dirichlet density for `K₀ : Type`. -/
private theorem exists_positiveDensity_leepWadsworth_single_zero
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (S : Finset (HeightOneSpectrum (𝓞 K₀))) (c : K₀ˣ) :
    ∃ (P : Set (HeightOneSpectrum (𝓞 K₀))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, ∃ b : K₀ˣ, IsLeepWadsworthSingleWitness S c q b := by
  classical
  let expS (v : HeightOneSpectrum (𝓞 K₀)) : ℕ :=
    2 * TauCeti.dyadicLevel (v.adicCompletion K₀) two_ne_zero + 1
  have hm_ne_bot : (∏ v ∈ S, v.asIdeal ^ expS v : Ideal (𝓞 K₀)) ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero (expS v) v.ne_bot
  let 𝔪 : TauCeti.GlobalNumberFields.Modulus K₀ :=
    { finitePart := ∏ v ∈ S, v.asIdeal ^ expS v
      finitePart_ne_bot := hm_ne_bot
      infinitePart := (Set.finite_univ (α := {w : InfinitePlace K₀ // w.IsReal})).toFinset }
  have hsupp_sub : ∀ p ∈ 𝔪.support, p ∈ S := by
    intro p hp
    rw [TauCeti.GlobalNumberFields.Modulus.mem_support_iff] at hp
    obtain ⟨v, hvS, hpv⟩ := exists_mem_dvd_of_prime_dvd_prod p.prime hp
    exact (eq_of_asIdeal_dvd_asIdeal (p.prime.dvd_of_dvd_pow hpv)).symm ▸ hvS
  let S_c : Finset (HeightOneSpectrum (𝓞 K₀)) :=
    (finite_setOf_toAdd_normalizedValuation_ne_zero c).toFinset
  have hmem_Sc (p : HeightOneSpectrum (𝓞 K₀)) :
      p ∈ S_c ↔
        (TauCeti.normalizedValuation (p.adicCompletion K₀) (p.unitAtFinitePlace c)).toAdd ≠ 0 :=
    Set.Finite.mem_toFinset _
  let S_bad : Finset (HeightOneSpectrum (𝓞 K₀)) := S ∪ S_c
  let T_odd : Finset (HeightOneSpectrum (𝓞 K₀)) :=
    (S_c \ S).filter fun p ↦
      Odd ((TauCeti.normalizedValuation (p.adicCompletion K₀) (p.unitAtFinitePlace c)).toAdd)
  have hmem_Todd (p : HeightOneSpectrum (𝓞 K₀)) :
      p ∈ T_odd ↔ p ∉ S ∧
        Odd ((TauCeti.normalizedValuation (p.adicCompletion K₀)
          (p.unitAtFinitePlace c)).toAdd) := by
    simp only [T_odd, Finset.mem_filter, Finset.mem_sdiff, hmem_Sc]
    refine ⟨fun ⟨⟨_, hpS⟩, hodd⟩ ↦ ⟨hpS, hodd⟩, fun ⟨hpS, hodd⟩ ↦ ⟨⟨?_, hpS⟩, hodd⟩⟩
    rintro h0
    rw [h0] at hodd
    exact Int.not_odd_zero hodd
  let I₀ : Ideal (𝓞 K₀) := ∏ p ∈ T_odd, p.asIdeal
  have hI₀_mem : I₀ ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 := by
    rw [TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo,
      TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff]
    refine ⟨Finset.prod_ne_zero_iff.mpr fun p _ ↦ p.ne_bot, fun v hv hdvd ↦ ?_⟩
    obtain ⟨p, hpT, hvp⟩ := exists_mem_dvd_of_prime_dvd_prod v.prime hdvd
    have hvS : v ∈ S := hsupp_sub v hv
    have hpv : v = p := eq_of_asIdeal_dvd_asIdeal hvp
    exact (hmem_Todd p).mp hpT |>.1 (hpv ▸ hvS)
  let I₀' : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 := ⟨I₀, hI₀_mem⟩
  let γ : TauCeti.GlobalNumberFields.RayClassGroup 𝔪 :=
    (TauCeti.GlobalNumberFields.idealClass 𝔪 I₀')⁻¹
  let L := TauCeti.ClassFieldTheory.rayClassField 𝔪
  let σ : Gal(L/K₀) := TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪 γ
  let F : Set (HeightOneSpectrum (𝓞 K₀)) :=
    NumberField.Chebotarev.frobeniusPrimeSet K₀ L (ConjClasses.mk σ)
  let P₀ : Set (HeightOneSpectrum (𝓞 K₀)) := F \ (S_bad : Set (HeightOneSpectrum (𝓞 K₀)))
  have hF_dens : NumberField.Set.HasDirichletDensity F (1 / (Nat.card Gal(L/K₀) : ℝ)) :=
    NumberField.Chebotarev.hasDirichletDensity_abelianFrobenius K₀ L
      (fun ρ τ ↦ mul_comm' ρ τ) σ
  have hsymm_fin : (P₀ ∆ F).Finite := by
    refine S_bad.finite_toSet.subset fun p hp ↦ ?_
    rcases hp with ⟨hpP, hpF⟩ | ⟨hpF, hpP⟩
    · exact False.elim (hpF hpP.1)
    · by_contra hpBad
      exact hpP ⟨hpF, hpBad⟩
  have hP₀_dens : NumberField.Set.HasDirichletDensity P₀ (1 / (Nat.card Gal(L/K₀) : ℝ)) :=
    hF_dens.of_finite_symmDiff hsymm_fin
  have hcard_pos : 0 < Nat.card Gal(L/K₀) := by
    rw [IsGalois.card_aut_eq_finrank]
    exact Module.finrank_pos
  have hδ_pos : 0 < (1 / (Nat.card Gal(L/K₀) : ℝ)) := by positivity
  refine ⟨P₀, 1 / (Nat.card Gal(L/K₀) : ℝ), hδ_pos, hP₀_dens, fun q hq ↦ ?_⟩
  have hqF : q ∈ F := hq.1
  have hqBad : q ∉ S_bad := hq.2
  have hqS : q ∉ S := fun h ↦ hqBad (Finset.mem_union_left _ h)
  have hqc_zero :
      (TauCeti.normalizedValuation (q.adicCompletion K₀) (q.unitAtFinitePlace c)).toAdd = 0 := by
    by_contra hne
    exact hqBad (Finset.mem_union_right _ ((hmem_Sc q).mpr hne))
  have hq_mem : q.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 := by
    rw [TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo,
      TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff]
    refine ⟨q.ne_bot, fun v hv hdvd ↦ hqS ?_⟩
    exact (eq_of_asIdeal_dvd_asIdeal hdvd) ▸ hsupp_sub v hv
  let q' : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 := ⟨q.asIdeal, hq_mem⟩
  have : (q' : Ideal (𝓞 K₀)).IsMaximal := q.isMaximal
  obtain ⟨hur, hartin⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp hqF
  have hrec := TauCeti.ClassFieldTheory.rayClassArtinMap_idealClass
    (L := L) (TauCeti.ClassFieldTheory.isAdmissibleModulus_rayClassField 𝔪) q' hur
  rw [← TauCeti.ClassFieldTheory.rayClassArtinEquiv_apply, hartin] at hrec
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hrec)
  have hσ_eq : TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
      (TauCeti.GlobalNumberFields.idealClass 𝔪 q') = σ := by
    rw [← hg, mul_comm' g, mul_inv_cancel_right]
  have hcls_q : TauCeti.GlobalNumberFields.idealClass 𝔪 q' = γ :=
    (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪).injective hσ_eq
  have hcls_mul : TauCeti.GlobalNumberFields.idealClass 𝔪 (I₀' * q') = 1 := by
    rw [map_mul, hcls_q]
    exact mul_inv_cancel _
  obtain ⟨x, hxCongr, hxSpan⟩ :=
    (TauCeti.GlobalNumberFields.idealClass_eq_one_iff (I₀' * q')).mp hcls_mul
  refine ⟨c * x, hqS, ?_, ?_, ?_, ?_⟩
  · -- Valuation at `q` is `1`.
    have hqT : q ∉ T_odd := by
      rw [hmem_Todd, hqc_zero]
      exact fun ⟨_, hodd⟩ ↦ Int.not_odd_zero hodd
    rw [map_mul, map_mul, toAdd_mul, hqc_zero, zero_add,
      toAdd_normalizedValuation_unitAtFinitePlace_eq_count, ← hxSpan]
    change FractionalIdeal.count K₀ q
      ((((∏ r ∈ T_odd, r.asIdeal) * q.asIdeal : Ideal (𝓞 K₀)) : FractionalIdeal (𝓞 K₀)⁰ K₀)) = 1
    rw [count_prod_asIdeal_mul_asIdeal]
    simp [hqT]
  · -- Valuation at `p ∉ insert q ↑S` is even.
    intro p hp
    have hpq : p ≠ q := fun h ↦ hp (by rw [h]; exact Set.mem_insert q _)
    have hpS : p ∉ S := fun h ↦ hp (Set.mem_insert_of_mem q h)
    rw [map_mul, map_mul, toAdd_mul,
      toAdd_normalizedValuation_unitAtFinitePlace_eq_count p x, ← hxSpan]
    change Even ((TauCeti.normalizedValuation (p.adicCompletion K₀)
        (p.unitAtFinitePlace c)).toAdd +
      FractionalIdeal.count K₀ p
        ((((∏ r ∈ T_odd, r.asIdeal) * q.asIdeal : Ideal (𝓞 K₀)) : FractionalIdeal (𝓞 K₀)⁰ K₀)))
    rw [count_prod_asIdeal_mul_asIdeal, ite_eq_right hpq.symm, add_zero]
    by_cases hodd : Odd ((TauCeti.normalizedValuation (p.adicCompletion K₀)
        (p.unitAtFinitePlace c)).toAdd)
    · have hpT : p ∈ T_odd := (hmem_Todd p).mpr ⟨hpS, hodd⟩
      rw [ite_eq_left hpT]
      exact hodd.add_odd odd_one
    · have hpT : p ∉ T_odd := fun h ↦ hodd ((hmem_Todd p).mp h).2
      rw [ite_eq_right hpT, add_zero]
      exact Int.not_odd_iff_even.mp hodd
  · -- Real places: `x` is totally positive, so `(c * x) * c = c^2 * x > 0`.
    intro w
    have hw_mem : w ∈ 𝔪.infinitePart := (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)
    have hx_pos : 0 < embedding_of_isReal w.2 (x : K₀) := hxCongr.pos hw_mem
    have hc_ne : embedding_of_isReal w.2 (c : K₀) ≠ 0 := (map_ne_zero _).mpr c.ne_zero
    have hmul : embedding_of_isReal w.2 ((c * x : K₀ˣ) : K₀) * embedding_of_isReal w.2 (c : K₀) =
        embedding_of_isReal w.2 (c : K₀) ^ 2 * embedding_of_isReal w.2 (x : K₀) := by
      rw [Units.val_mul, map_mul]
      ring
    rw [hmul]
    exact mul_pos (sq_pos_of_ne_zero hc_ne) hx_pos
  · -- Deep unit congruence at every `v ∈ S`.
    intro v hv
    have hdvd_pow : v.asIdeal ^ expS v ∣ 𝔪.finitePart := Finset.dvd_prod_of_mem _ hv
    have hle_exp : expS v ≤ 𝔪.exponent v :=
      (TauCeti.GlobalNumberFields.Modulus.pow_dvd_finitePart_iff_le_exponent 𝔪 v).mp hdvd_pow
    have hv_dvd : v.asIdeal ∣ 𝔪.finitePart :=
      (dvd_pow_self v.asIdeal (Nat.succ_ne_zero _)).trans hdvd_pow
    have hx_val1 : Valued.v (v.unitAtFinitePlace x : v.adicCompletion K₀) = 1 := by
      rw [v.valued_unitAtFinitePlace]
      exact hxCongr.valuation_eq_one hv_dvd
    have hx_sub : Valued.v ((v.unitAtFinitePlace x : v.adicCompletion K₀) - 1) ≤
        WithZero.exp (-(𝔪.exponent v : ℤ)) := by
      have hmap : (v.unitAtFinitePlace x : v.adicCompletion K₀) - 1 =
          algebraMap K₀ (v.adicCompletion K₀) ((x : K₀) - 1) := by
        rw [v.unitAtFinitePlace_apply, map_sub, map_one]
      rw [hmap, algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation']
      exact hxCongr.valuation_sub_one_le hv_dvd
    have hx_filt : v.unitAtFinitePlace x ∈
        TauCeti.unitFiltration (v.adicCompletion K₀) (𝔪.exponent v) :=
      (v.mem_unitFiltration_adicCompletion_iff).mpr ⟨hx_val1, hx_sub⟩
    have hbc : c * x / c = x := mul_div_cancel_left c x
    rw [hbc]
    exact TauCeti.unitFiltration_antitone hle_exp hx_filt

/-- Valuation transport along `HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)`.
-/
private theorem valuation_equivOfRingEquiv_apply {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).valuation L (e x) =
      v.valuation K x := by
  have h := HeightOneSpectrum.valuation_ringEquivOfRingEquiv (K := K) (K' := L)
    (RingOfIntegers.mapRingEquiv e)
    (HeightOneSpectrum.asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) x
  rwa [RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv e] at h

/-- Normalized-valuation transport along `e : K ≃+* L`. -/
private theorem toAdd_normalizedValuation_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    (TauCeti.normalizedValuation
        ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion L)
        ((HeightOneSpectrum.equivOfRingEquiv
          (RingOfIntegers.mapRingEquiv e) v).unitAtFinitePlace (Units.map (e : K →* L) u))).toAdd =
      (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u)).toAdd := by
  set w := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v
  have hcoe :
      (TauCeti.normalizedValuation (w.adicCompletion L)
          (w.unitAtFinitePlace (Units.map (e : K →* L) u)) : ℤᵐ⁰) =
        (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u) : ℤᵐ⁰) := by
    rw [coe_normalizedValuation_unitAtFinitePlace, coe_normalizedValuation_unitAtFinitePlace]
    exact congrArg Inv.inv (valuation_equivOfRingEquiv_apply e v (u : K))
  exact Multiplicative.toAdd.injective (WithZero.coe_inj.mp hcoe)

/-- Dyadic-level transport along `e : K ≃+* L`. -/
private theorem dyadicLevel_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.dyadicLevel
        ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion L)
        two_ne_zero =
      TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero := by
  set w := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v
  rw [TauCeti.dyadicLevel_def, TauCeti.dyadicLevel_def]
  apply Nat.cast_injective (R := ℤ)
  rw [← TauCeti.toAdd_normalizedValuation_natCast (w.adicCompletion L) 2 two_ne_zero,
    ← TauCeti.toAdd_normalizedValuation_natCast (v.adicCompletion K) 2 two_ne_zero]
  have h2K : Units.mk0 ((2 : ℕ) : v.adicCompletion K) two_ne_zero =
      v.unitAtFinitePlace (Units.mk0 (2 : K) two_ne_zero) :=
    Units.ext (by simp [map_ofNat])
  have h2L : Units.mk0 ((2 : ℕ) : w.adicCompletion L) two_ne_zero =
      w.unitAtFinitePlace (Units.map (e : K →* L) (Units.mk0 (2 : K) two_ne_zero)) :=
    Units.ext (by simp [map_ofNat])
  rw [h2K, h2L]
  exact toAdd_normalizedValuation_equivOfRingEquiv e v (Units.mk0 (2 : K) two_ne_zero)

/-- Deep unit filtration membership transport along `e : K ≃+* L`. -/
private theorem unitAtFinitePlace_mem_unitFiltration_equivOfRingEquiv
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) (n : ℕ) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).unitAtFinitePlace
        (Units.map (e : K →* L) u) ∈
      TauCeti.unitFiltration
        ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion L)
        n ↔
      v.unitAtFinitePlace u ∈ TauCeti.unitFiltration (v.adicCompletion K) n := by
  set w := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v
  rw [w.mem_unitFiltration_adicCompletion_iff, v.mem_unitFiltration_adicCompletion_iff,
    w.valued_unitAtFinitePlace, v.valued_unitAtFinitePlace]
  have hsubL :
      Valued.v ((w.unitAtFinitePlace (Units.map (e : K →* L) u) : w.adicCompletion L) - 1) =
        w.valuation L (e ((u : K) - 1)) := by
    have hmap : (w.unitAtFinitePlace (Units.map (e : K →* L) u) : w.adicCompletion L) - 1 =
        algebraMap L (w.adicCompletion L) (e ((u : K) - 1)) := by
      simp [w.unitAtFinitePlace_apply]
    rw [hmap, algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation']
  have hsubK : Valued.v ((v.unitAtFinitePlace u : v.adicCompletion K) - 1) =
      v.valuation K ((u : K) - 1) := by
    have hmap : (v.unitAtFinitePlace u : v.adicCompletion K) - 1 =
        algebraMap K (v.adicCompletion K) ((u : K) - 1) := by
      rw [v.unitAtFinitePlace_apply, map_sub, map_one]
    rw [hmap, algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation']
  rw [hsubL, hsubK, valuation_equivOfRingEquiv_apply e v ((u : K) - 1)]
  change (w.valuation L (e (u : K)) = 1 ∧ _) ↔ _
  rw [valuation_equivOfRingEquiv_apply e v (u : K)]

/-- `primeIdealZetaSum` is invariant under pushing sets of height-one primes along `e : K ≃+* L`. -/
private theorem primeIdealZetaSum_image_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (A : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    NumberField.Set.primeIdealZetaSum
        (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) '' A) s =
      NumberField.Set.primeIdealZetaSum A s := by
  let eO := RingOfIntegers.mapRingEquiv e
  let ev := HeightOneSpectrum.equivOfRingEquiv eO
  let evA : A ≃ ↥(ev '' A) := ev.subtypeEquiv fun p ↦ by simp
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
    ← evA.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hnorm : Ideal.absNorm ((evA p).1.asIdeal) = Ideal.absNorm p.1.asIdeal := by
    change Ideal.absNorm (ev p.1).asIdeal = Ideal.absNorm p.1.asIdeal
    rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv eO p.1, Ideal.absNorm_map_of_ringEquiv]
  rw [hnorm]

/-- `HasDirichletDensity` is invariant under pushing sets of height-one primes along
`e : K ≃+* L`. -/
private theorem hasDirichletDensity_image_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) {A : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hA : NumberField.Set.HasDirichletDensity A δ) :
    NumberField.Set.HasDirichletDensity
      (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) '' A) δ := by
  let ev := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  rw [NumberField.Set.hasDirichletDensity_iff] at hA ⊢
  have huniv : NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 L))) =
      NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) := by
    ext s
    rw [← Set.image_univ_of_surjective ev.surjective]
    exact primeIdealZetaSum_image_equivOfRingEquiv e Set.univ s
  refine hA.congr fun s ↦ ?_
  rw [primeIdealZetaSum_image_equivOfRingEquiv e A s, huniv]

end PrivateHelpers

/-! ### Main Leep--Wadsworth theorems (single-unit and multi-place family versions) -/

section MainTheorems

variable {K : Type*} [Field K] [NumberField K]

/-- **Leep--Wadsworth prime approximation modulo squares with positive Dirichlet density
(single-unit version).** Let `K` be any number field, `S` a finite set of height-one primes of
`𝓞 K`, and `c : Kˣ` a global unit. There exists a set `P` of height-one primes of `𝓞 K` of
strictly positive Dirichlet density `δ > 0` such that every `q ∈ P` admits a global unit `b : Kˣ`
satisfying `IsLeepWadsworthSingleWitness S c q b`. -/
theorem exists_positiveDensity_leepWadsworth_single
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ) :
    ∃ (P : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, ∃ b : Kˣ, IsLeepWadsworthSingleWitness S c q b := by
  classical
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let K₀ : Type := Shrink.{0} K
  let e : K₀ ≃+* K := Shrink.ringEquiv K
  have : NumberField K₀ := .of_ringEquiv K K₀ e.symm
  let ev : HeightOneSpectrum (𝓞 K₀) ≃ HeightOneSpectrum (𝓞 K) :=
    HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  let ew : {w : InfinitePlace K₀ // w.IsReal} ≃ {w : InfinitePlace K // w.IsReal} :=
    InfinitePlace.realEquivOfRingEquiv e
  let S₀ : Finset (HeightOneSpectrum (𝓞 K₀)) := S.map ev.symm.toEmbedding
  let c₀ : K₀ˣ := Units.map (e.symm : K →* K₀) c
  have hc₀ : Units.map (e : K₀ →* K) c₀ = c := Units.ext (e.apply_symm_apply c)
  obtain ⟨P₀, δ, hδ, hP₀_dens, hP₀_wit⟩ :=
    exists_positiveDensity_leepWadsworth_single_zero S₀ c₀
  refine ⟨ev '' P₀, δ, hδ, hasDirichletDensity_image_equivOfRingEquiv e hP₀_dens, ?_⟩
  rintro _ ⟨q₀, hq₀P, rfl⟩
  obtain ⟨b₀, hb₀⟩ := hP₀_wit q₀ hq₀P
  refine ⟨Units.map (e : K₀ →* K) b₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    exact hb₀.notMem (Finset.mem_map.mpr ⟨ev q₀, hmem, ev.symm_apply_apply q₀⟩)
  · rw [toAdd_normalizedValuation_equivOfRingEquiv e q₀ b₀]
    exact hb₀.toAdd_normalizedValuation_eq_one
  · intro p hp
    obtain ⟨p₀, rfl⟩ := ev.surjective p
    have hp₀ : p₀ ∉ insert q₀ (S₀ : Set (HeightOneSpectrum (𝓞 K₀))) := by
      rintro (rfl | hp₀S)
      · exact hp (Set.mem_insert _ _)
      · obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hp₀S
        apply hp
        change ev (ev.symm v) ∈ insert (ev q₀) (S : Set (HeightOneSpectrum (𝓞 K)))
        rw [ev.apply_symm_apply]
        exact Set.mem_insert_of_mem _ hvS
    rw [toAdd_normalizedValuation_equivOfRingEquiv e p₀ b₀]
    exact hb₀.even_toAdd_normalizedValuation_of_notMem hp₀
  · intro w
    obtain ⟨w₀, rfl⟩ := ew.surjective w
    have hmul := hb₀.mul_embedding_pos w₀
    have hb_emb : embedding_of_isReal (ew w₀).2 ((Units.map (e : K₀ →* K) b₀ : Kˣ) : K) =
        embedding_of_isReal w₀.2 (b₀ : K₀) := by
      rw [← TauCeti.unitAtRealPlace_apply,
        TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ b₀,
        TauCeti.unitAtRealPlace_apply]
    have hc_emb : embedding_of_isReal (ew w₀).2 (c : K) =
        embedding_of_isReal w₀.2 (c₀ : K₀) := by
      rw [← hc₀, ← TauCeti.unitAtRealPlace_apply,
        TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ c₀,
        TauCeti.unitAtRealPlace_apply]
    rwa [hb_emb, hc_emb]
  · intro v hvS
    obtain ⟨v₀, rfl⟩ := ev.surjective v
    have hv₀S : v₀ ∈ S₀ := Finset.mem_map.mpr ⟨ev v₀, hvS, ev.symm_apply_apply v₀⟩
    rw [← hc₀, ← map_div (Units.map (e : K₀ →* K)), dyadicLevel_equivOfRingEquiv e v₀,
      unitAtFinitePlace_mem_unitFiltration_equivOfRingEquiv e v₀ (b₀ / c₀)]
    exact hb₀.unitAtFinitePlace_div_mem_unitFiltration hv₀S

/-- **Infinitely many Leep--Wadsworth primes (single-unit version).** For every finite set `S` of
height-one primes of `𝓞 K` and every global unit `c : Kˣ`, infinitely many primes `q` of `𝓞 K`
admit a global unit `b : Kˣ` satisfying `IsLeepWadsworthSingleWitness S c q b`. -/
theorem infinite_leepWadsworth_single
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ) :
    {q : HeightOneSpectrum (𝓞 K) | ∃ b : Kˣ, IsLeepWadsworthSingleWitness S c q b}.Infinite := by
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_leepWadsworth_single S c
  exact (hdens.infinite hδ.ne').mono hP

/-- **Existence of a Leep--Wadsworth prime and witness (single-unit version).** For every finite
set `S` of height-one primes of `𝓞 K` and every global unit `c : Kˣ`, there exist a prime `q` of
`𝓞 K` and a global unit `b : Kˣ` satisfying `IsLeepWadsworthSingleWitness S c q b`. -/
theorem exists_leepWadsworth_single
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ), IsLeepWadsworthSingleWitness S c q b := by
  obtain ⟨q, b, hqb⟩ := (infinite_leepWadsworth_single S c).nonempty
  exact ⟨q, b, hqb⟩

/-- **Leep--Wadsworth prime approximation modulo squares with positive Dirichlet density
(multi-place family version).** Let `K` be any number field, `S` a finite set of height-one primes
of `𝓞 K`, `γFin : ∀ v : S, (v.1.adicCompletion K)ˣ` prescribed local units on `S`, and
`γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ` prescribed real units at the real places of `K`.
There exists a set `P` of height-one primes of `𝓞 K` of strictly positive Dirichlet density `δ > 0`
such that every `q ∈ P` admits a global unit `b : Kˣ` satisfying
`IsLeepWadsworthFamilyWitness S γFin γReal q b`. -/
theorem exists_positiveDensity_leepWadsworth_family
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.1.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ) :
    ∃ (P : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, ∃ b : Kˣ, IsLeepWadsworthFamilyWitness S γFin γReal q b := by
  let TReal : Finset {w : InfinitePlace K // w.IsReal} :=
    (Set.finite_univ (α := {w : InfinitePlace K // w.IsReal})).toFinset
  obtain ⟨c, hcFin, hcReal⟩ :=
    TauCeti.GlobalNumberFields.exists_fieldUnit_isSquare_div_at_places S TReal γFin
      (fun w ↦ γReal w.1)
  have hcFin' (v : S) : IsSquare (v.1.unitAtFinitePlace c / γFin v) :=
    Units.isSquare_coe_iff.mp (by simpa [Units.val_div_eq_div_val] using hcFin v)
  have hcReal' (w : {w : InfinitePlace K // w.IsReal}) :
      IsSquare (TauCeti.unitAtRealPlace w c / γReal w) := by
    have hw : w ∈ TReal := (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)
    exact Units.isSquare_coe_iff.mp (by simpa [Units.val_div_eq_div_val] using hcReal ⟨w, hw⟩)
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_leepWadsworth_single S c
  refine ⟨P, δ, hδ, hdens, fun q hq ↦ ?_⟩
  obtain ⟨b, hb⟩ := hP q hq
  exact ⟨b, hb.toFamilyWitness hcFin' hcReal'⟩

/-- **Infinitely many Leep--Wadsworth primes (multi-place family version).** For every finite set
`S` of height-one primes of `𝓞 K` and prescribed local units `(γFin, γReal)`, infinitely many
primes `q` of `𝓞 K` admit a global unit `b : Kˣ` satisfying
`IsLeepWadsworthFamilyWitness S γFin γReal q b`. -/
theorem infinite_leepWadsworth_family
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.1.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ) :
    {q : HeightOneSpectrum (𝓞 K) |
      ∃ b : Kˣ, IsLeepWadsworthFamilyWitness S γFin γReal q b}.Infinite := by
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_leepWadsworth_family S γFin γReal
  exact (hdens.infinite hδ.ne').mono hP

/-- **Existence of a Leep--Wadsworth prime and witness (multi-place family version).** For every
finite set `S` of height-one primes of `𝓞 K` and prescribed local units `(γFin, γReal)`, there
exist a prime `q` of `𝓞 K` and a global unit `b : Kˣ` satisfying
`IsLeepWadsworthFamilyWitness S γFin γReal q b`. -/
theorem exists_leepWadsworth_family
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.1.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ),
      IsLeepWadsworthFamilyWitness S γFin γReal q b := by
  obtain ⟨q, b, hqb⟩ := (infinite_leepWadsworth_family S γFin γReal).nonempty
  exact ⟨q, b, hqb⟩

end MainTheorems

/-! ### Concrete non-vacuity and explicit dyadic witness over `ℚ` -/

section RatWitnesses

/-- Concrete intended-domain non-vacuity over `ℚ`: for the dyadic singleton `S = {(2)}` and
`c = -3 ∈ ℚˣ`, a positive-Dirichlet-density set of rational primes admits single-unit
Leep--Wadsworth witnesses matching `-3` modulo `8`-adic squares at `2` and in sign at the
archimedean place. -/
theorem exists_positiveDensity_leepWadsworth_rat_dyadic_neg_three :
    ∃ (P : Set (HeightOneSpectrum (𝓞 ℚ))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, ∃ b : ℚˣ,
        IsLeepWadsworthSingleWitness
          {(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩}
          (Units.mk0 (-3 : ℚ) (by norm_num)) q b :=
  exists_positiveDensity_leepWadsworth_single _ _

/-- Explicit nontrivial dyadic witness over `ℚ`: at `S = {(2)}` and `c = -3 ∈ ℚˣ`, the distinct
global unit `b = -19 ∈ ℚˣ` (`b ≠ c`) and the prime `q = (19)` satisfy
`IsLeepWadsworthSingleWitness {(2)} (-3) (19) (-19)` since `(-19) / (-3) = 19 / 3 = 1 + 16 / 3`
lies in the `2`-adic unit filtration at depth `3 = 2 * 1 + 1`. -/
theorem isLeepWadsworthSingleWitness_rat_dyadic_neg_three_nineteen :
    let v₂ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
    let v₁₉ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨19, by decide⟩
    let c : ℚˣ := Units.mk0 (-3 : ℚ) (by norm_num)
    let b : ℚˣ := Units.mk0 (-19 : ℚ) (by norm_num)
    b ≠ c ∧ IsLeepWadsworthSingleWitness {v₂} c v₁₉ b := by
  set v₂ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  set v₁₉ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨19, by decide⟩
  set c : ℚˣ := Units.mk0 (-3 : ℚ) (by norm_num)
  set b : ℚˣ := Units.mk0 (-19 : ℚ) (by norm_num)
  have hgen2 : Rat.HeightOneSpectrum.natGenerator v₂ = 2 :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _)
  have hgen19 : Rat.HeightOneSpectrum.natGenerator v₁₉ = 19 :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _)
  refine ⟨fun hbc ↦ by have h := congrArg Units.val hbc; norm_num [b, c] at h, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(19) ∉ {(2)}`.
    rw [Finset.mem_singleton]
    intro h
    have hgen := congrArg Rat.HeightOneSpectrum.natGenerator h
    rw [hgen19, hgen2] at hgen
    omega
  · -- `ord_{19}(-19) = 1`.
    have hval19 : v₁₉.valuation ℚ (-19 : ℚ) = WithZero.exp (-1 : ℤ) := by
      rw [Valuation.map_neg]
      simpa [hgen19] using Rat.HeightOneSpectrum.valuation_natGenerator v₁₉
    have hexp :
        WithZero.exp (TauCeti.normalizedValuation (v₁₉.adicCompletion ℚ)
            (v₁₉.unitAtFinitePlace b)).toAdd =
          WithZero.exp (1 : ℤ) := by
      rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd, coe_normalizedValuation_unitAtFinitePlace]
      change (v₁₉.valuation ℚ (-19 : ℚ))⁻¹ = WithZero.exp (1 : ℤ)
      rw [hval19, ← WithZero.exp_neg, neg_neg]
    exact WithZero.exp_injective hexp
  · -- For every `p ∉ {(19), (2)}`, `ord_p(-19) = 0` is even.
    intro p hp
    have hp_ne_19 : p ≠ v₁₉ := fun h ↦ hp (by rw [h]; exact Set.mem_insert v₁₉ _)
    have hval1 : p.valuation ℚ (-19 : ℚ) = 1 := by
      rw [Valuation.map_neg, show (19 : ℚ) = (Rat.HeightOneSpectrum.natGenerator v₁₉ : ℚ) by
        rw [hgen19]; norm_num]
      exact Rat.HeightOneSpectrum.valuation_natGenerator_of_ne hp_ne_19
    have hzero : (TauCeti.normalizedValuation (p.adicCompletion ℚ)
        (p.unitAtFinitePlace b)).toAdd = 0 := by
      by_contra hne
      exact ((toAdd_normalizedValuation_ne_zero_iff_valuation_ne_one p b).mp hne) hval1
    rw [hzero]
    exact Even.zero
  · -- Real place of `ℚ`: `(-19) * (-3) = 57 > 0`.
    intro w
    have hb_emb : embedding_of_isReal w.2 (b : ℚ) = -19 := by
      change embedding_of_isReal w.2 (-19 : ℚ) = -19
      simp
    have hc_emb : embedding_of_isReal w.2 (c : ℚ) = -3 := by
      change embedding_of_isReal w.2 (-3 : ℚ) = -3
      simp
    rw [hb_emb, hc_emb]
    norm_num
  · -- At `v₂`, `dyadicLevel = 1` and `b / c = 19 / 3 = 1 + 2^4 / 3 ∈ U(ℚ_2, 3)`.
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    have hval2 : v₂.valuation ℚ (2 : ℚ) = WithZero.exp (-1 : ℤ) := by
      simpa [hgen2] using Rat.HeightOneSpectrum.valuation_natGenerator v₂
    set v₃ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩
    have hgen3 : Rat.HeightOneSpectrum.natGenerator v₃ = 3 :=
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _)
    have hv₂_ne_v₃ : v₂ ≠ v₃ := fun h ↦ by
      have hg := congrArg Rat.HeightOneSpectrum.natGenerator h
      rw [hgen2, hgen3] at hg
      omega
    have hv₂_ne_v₁₉ : v₂ ≠ v₁₉ := fun h ↦ by
      have hg := congrArg Rat.HeightOneSpectrum.natGenerator h
      rw [hgen2, hgen19] at hg
      omega
    have hval3 : v₂.valuation ℚ (3 : ℚ) = 1 := by
      rw [show (3 : ℚ) = (Rat.HeightOneSpectrum.natGenerator v₃ : ℚ) by rw [hgen3]; norm_num]
      exact Rat.HeightOneSpectrum.valuation_natGenerator_of_ne hv₂_ne_v₃
    have hval19 : v₂.valuation ℚ (19 : ℚ) = 1 := by
      rw [show (19 : ℚ) = (Rat.HeightOneSpectrum.natGenerator v₁₉ : ℚ) by rw [hgen19]; norm_num]
      exact Rat.HeightOneSpectrum.valuation_natGenerator_of_ne hv₂_ne_v₁₉
    have hdyad : TauCeti.dyadicLevel (v₂.adicCompletion ℚ) two_ne_zero = 1 := by
      rw [TauCeti.dyadicLevel_def]
      apply Nat.cast_injective (R := ℤ)
      rw [← TauCeti.toAdd_normalizedValuation_natCast (v₂.adicCompletion ℚ) 2 two_ne_zero]
      have h2u : Units.mk0 ((2 : ℕ) : v₂.adicCompletion ℚ) two_ne_zero =
          v₂.unitAtFinitePlace (Units.mk0 (2 : ℚ) two_ne_zero) := Units.ext (by simp [map_ofNat])
      have hexp :
          WithZero.exp (TauCeti.normalizedValuation (v₂.adicCompletion ℚ)
              (Units.mk0 ((2 : ℕ) : v₂.adicCompletion ℚ) two_ne_zero)).toAdd =
            WithZero.exp (1 : ℤ) := by
        rw [h2u, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd,
          coe_normalizedValuation_unitAtFinitePlace, Units.val_mk0, hval2,
          ← WithZero.exp_neg, neg_neg]
      exact WithZero.exp_injective hexp
    rw [hdyad, v₂.mem_unitFiltration_adicCompletion_iff, v₂.valued_unitAtFinitePlace]
    have hbc_val : ((b / c : ℚˣ) : ℚ) = (19 : ℚ) / 3 := by norm_num [b, c]
    refine ⟨?_, ?_⟩
    · rw [hbc_val, Valuation.map_div, hval19, hval3, div_one]
    · let d : ℚˣ := Units.mk0 ((2 : ℚ) ^ 4 / 3) (by norm_num)
      have hsub_map : (v₂.unitAtFinitePlace (b / c) : v₂.adicCompletion ℚ) - 1 =
          (v₂.unitAtFinitePlace d : v₂.adicCompletion ℚ) := by
        rw [v₂.unitAtFinitePlace_apply, v₂.unitAtFinitePlace_apply, hbc_val, Units.val_mk0]
        simp only [map_div₀, map_pow, map_ofNat]
        norm_num
      rw [hsub_map, v₂.valued_unitAtFinitePlace, Units.val_mk0,
        Valuation.map_div, map_pow, hval2, hval3, div_one, ← WithZero.exp_nsmul]
      exact WithZero.exp_le_exp.mpr (by norm_num)

end RatWitnesses

end PaperLib.NumberField
