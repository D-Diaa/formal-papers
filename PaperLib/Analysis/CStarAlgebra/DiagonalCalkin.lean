module

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Rat.Denumerable
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Phillips's Non-Complementability Theorem and the Diagonal Calkin Subalgebra

This module proves Phillips's theorem (1940) via Whitley's elementary almost-disjoint family proof
(1966) that the closed ideal $c_0(\mathbb{N})$ is not complemented in the commutative unital
$C^*$-algebra $\ell^\infty(\mathbb{N}) = \mathbb{N} \to_b \mathbb{C}$, deduces that the quotient
map $\ell^\infty(\mathbb{N}) \to \ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$ admits no bounded
linear (hence no completely positive) right inverse, and transfers this obstruction to the diagonal
$C^*$-subalgebra $\mathcal{D} \cong \ell^\infty(\mathbb{N})$ inside
$\mathcal{B}(\ell^2(\mathbb{N}))$ and its Calkin image
$\pi_{\mathcal{Q}}(\mathcal{D}) \cong \ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$ inside
$\mathcal{Q}(\ell^2(\mathbb{N}))$.

In particular, these results provide canonical non-separable counterexamples demonstrating
that separability in the Choi--Effros lifting theorem and finite-dimensionality in operator-system
lifting theorems are strictly sharp.

## Main declarations

- `CStarAlgebra.c0TwoSidedIdeal`, `CStarAlgebra.mem_c0TwoSidedIdeal_iff`,
  `CStarAlgebra.instIsClosedC0TwoSidedIdeal`, `CStarAlgebra.LInfModC0`: the closed two-sided ideal
  $c_0(\mathbb{N}) \triangleleft (\mathbb{N} \to_b \mathbb{C})$ and its commutative unital quotient
  $C^*$-algebra $\ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$.
- `CStarAlgebra.almostDisjointNat`, `CStarAlgebra.infinite_almostDisjointNat`,
  `CStarAlgebra.finite_inter_almostDisjointNat`: an explicit uncountable family of infinite,
  pairwise almost-disjoint subsets of $\mathbb{N}$ indexed by $\mathbb{R}$.
- `CStarAlgebra.not_exists_continuousLinearMap_proj_c0`: Phillips's theorem via Whitley's proof
  that $c_0(\mathbb{N})$ admits no bounded $\mathbb{C}$-linear projection from
  $\mathbb{N} \to_b \mathbb{C}$.
- `CStarAlgebra.not_exists_continuousLinearMap_lift_lInfModC0`,
  `CStarAlgebra.not_exists_ucp_lift_lInfModC0`: nonexistence of bounded linear and unital
  completely positive lifts for the quotient
  $\mathbb{N} \to_b \mathbb{C} \twoheadrightarrow \ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$.
- `CStarAlgebra.diagEll2Hom`, `CStarAlgebra.diagExpectationCLM`,
  `CStarAlgebra.diagExpectationCLM_diagEll2Hom`,
  `CStarAlgebra.diagExpectationCLM_mem_c0_of_isCompactOperator`,
  `CStarAlgebra.isCompactOperator_diagEll2Hom_iff`: isometric diagonal embedding
  $(\mathbb{N} \to_b \mathbb{C}) \hookrightarrow \mathcal{B}(\ell^2(\mathbb{N}))$, contractive
  diagonal conditional expectation, and exact compact-operator characterization.
- `CStarAlgebra.diagSubalgebraEll2`, `CStarAlgebra.diagCalkinSubalgebra`,
  `CStarAlgebra.not_exists_continuousLinearMap_lift_diagCalkinSubalgebra`,
  `CStarAlgebra.not_exists_ucp_lift_diagSubalgebraEll2`: the abelian diagonal Calkin
  $C^*$-subalgebra and nonexistence of bounded linear or ucp lifts from it into
  $\mathcal{B}(\ell^2(\mathbb{N}))$.

## Source correspondence

Classical functional-analysis and $C^*$-algebra infrastructure (Phillips 1940, Whitley
1966) building on `PaperLib.Analysis.CStarAlgebra.Calkin` and
`PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension`.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction CStarAlgebra ComplexOrder ENNReal InnerProductSpace lp

namespace CStarAlgebra

/-! ### Section 1: The Closed Ideal $c_0(\mathbb{N})$ and the Quotient $\ell^\infty / c_0$ -/

section C0Ideal

/-- The two-sided ideal $c_0(\mathbb{N})$ inside the commutative unital $C^*$-algebra
$\mathbb{N} \to_b \mathbb{C}$, consisting of bounded complex sequences tending to $0$ at
infinity. -/
noncomputable def c0TwoSidedIdeal : TwoSidedIdeal (ℕ →ᵇ ℂ) :=
  TwoSidedIdeal.mk'
    {f : ℕ →ᵇ ℂ | Tendsto f atTop (𝓝 0)}
    tendsto_const_nhds
    (fun {x y} (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) ↦
      show Tendsto (fun n ↦ x n + y n) atTop (𝓝 0) by
        simpa only [add_zero] using hx.add hy)
    (fun {x} (hx : Tendsto x atTop (𝓝 0)) ↦
      show Tendsto (fun n ↦ -x n) atTop (𝓝 0) by
        simpa only [neg_zero] using hx.neg)
    (fun {a x} (hx : Tendsto x atTop (𝓝 0)) ↦
      show Tendsto (fun n ↦ a n * x n) atTop (𝓝 0) by
        rw [tendsto_zero_iff_norm_tendsto_zero] at hx ⊢
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by simpa only [mul_zero] using hx.const_mul ‖a‖)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm n) (norm_nonneg _))
    (fun {x b} (hx : Tendsto x atTop (𝓝 0)) ↦
      show Tendsto (fun n ↦ x n * b n) atTop (𝓝 0) by
        rw [tendsto_zero_iff_norm_tendsto_zero] at hx ⊢
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by simpa only [mul_zero] using hx.const_mul ‖b‖)
        rw [norm_mul, mul_comm ‖b‖]
        exact mul_le_mul_of_nonneg_left (b.norm_coe_le_norm n) (norm_nonneg _))

/-- Definitional characterization of `CStarAlgebra.c0TwoSidedIdeal`. -/
theorem c0TwoSidedIdeal_def (f : ℕ →ᵇ ℂ) :
    f ∈ c0TwoSidedIdeal ↔ Tendsto f atTop (𝓝 0) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

/-- Membership in `CStarAlgebra.c0TwoSidedIdeal` is convergence to `0` along `Filter.atTop`. -/
@[simp, grind =]
theorem mem_c0TwoSidedIdeal_iff {f : ℕ →ᵇ ℂ} :
    f ∈ c0TwoSidedIdeal ↔ Tendsto f atTop (𝓝 0) :=
  c0TwoSidedIdeal_def f

/-- The ideal `CStarAlgebra.c0TwoSidedIdeal` is norm-closed in `ℕ →ᵇ ℂ`. -/
instance instIsClosedC0TwoSidedIdeal : IsClosed (c0TwoSidedIdeal : Set (ℕ →ᵇ ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu huf
  rw [SetLike.mem_coe, mem_c0TwoSidedIdeal_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp huf (ε / 2) (half_pos hε)
  have huk : Tendsto (u k) atTop (𝓝 0) := mem_c0TwoSidedIdeal_iff.mp (hu k)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huk (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : ‖u k n - f n‖ < ε / 2 :=
    (BoundedContinuousFunction.norm_coe_le_norm (u k - f) n).trans_lt
      (by simpa [dist_eq_norm] using hk k le_rfl)
  have h2 : ‖u k n‖ < ε / 2 := by simpa [dist_zero_right] using hN n hn
  have h3 : ‖f n‖ ≤ ‖u k n‖ + ‖u k n - f n‖ := by
    calc ‖f n‖ = ‖u k n - (u k n - f n)‖ := by ring_nf
      _ ≤ ‖u k n‖ + ‖u k n - f n‖ := norm_sub_le _ _
  rw [dist_zero_right]
  linarith

/-- Positive and negative membership witnesses for `CStarAlgebra.c0TwoSidedIdeal`: `0 ∈ c₀` and
`1 ∉ c₀`. -/
theorem exists_mem_and_not_mem_c0TwoSidedIdeal :
    (∃ f : ℕ →ᵇ ℂ, f ∈ c0TwoSidedIdeal) ∧ (∃ f : ℕ →ᵇ ℂ, f ∉ c0TwoSidedIdeal) := by
  refine ⟨⟨0, c0TwoSidedIdeal.zero_mem⟩, ⟨1, fun h1 ↦ ?_⟩⟩
  have hlim : (1 : ℂ) = 0 :=
    tendsto_nhds_unique (f := (1 : ℕ →ᵇ ℂ)) tendsto_const_nhds (mem_c0TwoSidedIdeal_iff.mp h1)
  exact one_ne_zero hlim

/-- The commutative unital quotient $C^*$-algebra $\ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$. -/
abbrev LInfModC0 : Type := (ℕ →ᵇ ℂ) ⧸ c0TwoSidedIdeal

/-- Canonical `CommCStarAlgebra` structure on `CStarAlgebra.LInfModC0`. -/
noncomputable instance instCommCStarAlgebraLInfModC0 : CommCStarAlgebra LInfModC0 :=
  TwoSidedIdeal.Quotient.commCStarAlgebra c0TwoSidedIdeal

/-- Spectral `PartialOrder` on `CStarAlgebra.LInfModC0`. -/
noncomputable instance instPartialOrderLInfModC0 : PartialOrder LInfModC0 :=
  CStarAlgebra.spectralOrder LInfModC0

/-- Spectral `StarOrderedRing` on `CStarAlgebra.LInfModC0`. -/
instance instStarOrderedRingLInfModC0 : StarOrderedRing LInfModC0 :=
  CStarAlgebra.spectralOrderedRing LInfModC0

/-- Spectral `PartialOrder` on `ℕ →ᵇ ℂ`. -/
noncomputable instance instPartialOrderNatBCFComplex : PartialOrder (ℕ →ᵇ ℂ) :=
  CStarAlgebra.spectralOrder (ℕ →ᵇ ℂ)

/-- Spectral `StarOrderedRing` on `ℕ →ᵇ ℂ`. -/
instance instStarOrderedRingNatBCFComplex : StarOrderedRing (ℕ →ᵇ ℂ) :=
  CStarAlgebra.spectralOrderedRing (ℕ →ᵇ ℂ)

/-- `CStarAlgebra.LInfModC0` is nontrivial since `1 ∉ c0TwoSidedIdeal`. -/
instance instNontrivialLInfModC0 : Nontrivial LInfModC0 := by
  refine ⟨⟨TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal 1, 0, fun h ↦ ?_⟩⟩
  have h1 : (1 : ℕ →ᵇ ℂ) ∈ c0TwoSidedIdeal := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h
  exact one_ne_zero
    (tendsto_nhds_unique (f := (1 : ℕ →ᵇ ℂ)) tendsto_const_nhds (mem_c0TwoSidedIdeal_iff.mp h1))

end C0Ideal

/-! ### Section 2: Uncountable Almost-Disjoint Family and Whitley's Proof of Phillips's Theorem -/

section WhitleyPhillips

/-- For each real number $r$, choose a strictly increasing rational sequence converging to $r$. -/
noncomputable def approxRatSeq (r : ℝ) : ℕ → ℚ := fun n ↦
  Classical.choose (exists_rat_btwn (show r - (1 : ℝ) / ((n : ℝ) + 1) < r - (1 : ℝ) / ((n : ℝ) + 2)
    by
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
      have hdiv : (1 : ℝ) / ((n : ℝ) + 2) < (1 : ℝ) / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt h1 h2
      linarith))

private lemma approxRatSeq_mem (r : ℝ) (n : ℕ) :
    r - 1 / ((n : ℝ) + 1) < (approxRatSeq r n : ℝ) ∧
      (approxRatSeq r n : ℝ) < r - 1 / ((n : ℝ) + 2) :=
  Classical.choose_spec
    (exists_rat_btwn (show r - (1 : ℝ) / ((n : ℝ) + 1) < r - (1 : ℝ) / ((n : ℝ) + 2) by
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
      have hdiv : (1 : ℝ) / ((n : ℝ) + 2) < (1 : ℝ) / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt h1 h2
      linarith))

private lemma strictMono_approxRatSeq (r : ℝ) : StrictMono (approxRatSeq r) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h1 := (approxRatSeq_mem r n).2
  have h2 := (approxRatSeq_mem r (n + 1)).1
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast] at h2
  exact Rat.cast_lt.mp (h1.trans h2)

private lemma tendsto_approxRatSeq (r : ℝ) :
    Tendsto (fun n ↦ (approxRatSeq r n : ℝ)) atTop (𝓝 r) := by
  have h1 : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 2)) atTop (𝓝 r) := by
    have hshift : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hshift' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine hshift.congr fun n ↦ ?_
      push_cast; ring_nf
    simpa only [sub_zero] using tendsto_const_nhds.sub hshift'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
    (fun n ↦ (approxRatSeq_mem r n).1.le) (fun n ↦ (approxRatSeq_mem r n).2.le)

/-- An explicit uncountable family of infinite, pairwise almost-disjoint subsets of $\mathbb{N}$
indexed by $\mathbb{R}$, formed from rational sequences converging to each $r \in \mathbb{R}$
transported along `Denumerable.eqv ℚ`. -/
noncomputable def almostDisjointNat (r : ℝ) : Set ℕ :=
  Set.range fun n ↦ Denumerable.eqv ℚ (approxRatSeq r n)

/-- Definitional unfolding of `CStarAlgebra.almostDisjointNat`. -/
theorem almostDisjointNat_def (r : ℝ) :
    almostDisjointNat r = Set.range (fun n ↦ Denumerable.eqv ℚ (approxRatSeq r n)) :=
  rfl

/-- Every set `almostDisjointNat r` is infinite. -/
theorem infinite_almostDisjointNat (r : ℝ) : (almostDisjointNat r).Infinite :=
  Set.infinite_range_of_injective
    ((Denumerable.eqv ℚ).injective.comp (strictMono_approxRatSeq r).injective)

/-- Any two distinct sets `almostDisjointNat r₁` and `almostDisjointNat r₂` have finite
intersection. -/
theorem finite_inter_almostDisjointNat {r₁ r₂ : ℝ} (h : r₁ ≠ r₂) :
    (almostDisjointNat r₁ ∩ almostDisjointNat r₂).Finite := by
  have hpos : 0 < |r₁ - r₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp (tendsto_approxRatSeq r₁) (|r₁ - r₂| / 2) hpos
  obtain ⟨N₂, hN₂⟩ :=
    Metric.tendsto_atTop.mp (tendsto_approxRatSeq r₂) (|r₁ - r₂| / 2) hpos
  let f₁ : ℕ → ℕ := fun n ↦ Denumerable.eqv ℚ (approxRatSeq r₁ n)
  let f₂ : ℕ → ℕ := fun n ↦ Denumerable.eqv ℚ (approxRatSeq r₂ n)
  refine (((Finset.range N₁).image f₁ ∪ (Finset.range N₂).image f₂ : Finset ℕ).finite_toSet).subset
    ?_
  rintro x ⟨⟨n₁, rfl⟩, ⟨n₂, hn₂⟩⟩
  have hq : approxRatSeq r₂ n₂ = approxRatSeq r₁ n₁ := (Denumerable.eqv ℚ).injective hn₂
  by_cases h1 : n₁ < N₁
  · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨n₁, Finset.mem_range.mpr h1, rfl⟩))
  · by_cases h2 : n₂ < N₂
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨n₂, Finset.mem_range.mpr h2, hn₂⟩))
    · exfalso
      have hd1 : dist (approxRatSeq r₁ n₁ : ℝ) r₁ < |r₁ - r₂| / 2 :=
        hN₁ n₁ (Nat.le_of_not_lt h1)
      have hd2 : dist (approxRatSeq r₂ n₂ : ℝ) r₂ < |r₁ - r₂| / 2 :=
        hN₂ n₂ (Nat.le_of_not_lt h2)
      rw [hq] at hd2
      have htri : dist r₁ r₂ ≤ dist r₁ (approxRatSeq r₁ n₁ : ℝ) +
          dist (approxRatSeq r₁ n₁ : ℝ) r₂ := dist_triangle _ _ _
      rw [Real.dist_eq, dist_comm r₁ (approxRatSeq r₁ n₁ : ℝ)] at htri
      linarith

/-- Indicator function of a subset $S \subseteq \mathbb{N}$ in $\mathbb{N} \to_b \mathbb{C}$. -/
private noncomputable def natIndicatorBCF (S : Set ℕ) : ℕ →ᵇ ℂ := by
  classical
  exact BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n ↦ if n ∈ S then (1 : ℂ) else 0) 1 fun n ↦ by
      by_cases hn : n ∈ S <;> simp [hn]

private lemma natIndicatorBCF_apply (S : Set ℕ) (n : ℕ) [Decidable (n ∈ S)] :
    natIndicatorBCF S n = if n ∈ S then (1 : ℂ) else 0 := by
  classical
  simp only [natIndicatorBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
  by_cases hn : n ∈ S <;> simp [hn]

private lemma natIndicatorBCF_sub_mem_c0 {S B : Set ℕ} (hB : B.Finite) :
    natIndicatorBCF S - natIndicatorBCF (S \ B) ∈ c0TwoSidedIdeal := by
  classical
  rw [mem_c0TwoSidedIdeal_iff]
  refine tendsto_nhds_of_eventually_eq ?_
  have hfin : (B : Set ℕ).Finite := hB
  obtain ⟨N, hN⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  have hnB : n ∉ B := fun hmem ↦ (not_lt_of_ge (hN hmem)) hn
  change natIndicatorBCF S n - natIndicatorBCF (S \ B) n = 0
  rw [natIndicatorBCF_apply, natIndicatorBCF_apply]
  by_cases hnS : n ∈ S <;> simp [hnS, hnB]

private lemma natIndicatorBCF_not_mem_c0_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    natIndicatorBCF S ∉ c0TwoSidedIdeal := by
  classical
  intro hmem
  rw [mem_c0TwoSidedIdeal_iff, Metric.tendsto_atTop] at hmem
  obtain ⟨N, hN⟩ := hmem (1 / 2) (by norm_num)
  obtain ⟨n, hnS, hnN⟩ := hS.exists_gt N
  have hdist := hN n hnN.le
  rw [dist_zero_right, natIndicatorBCF_apply, ite_eq_left hnS, norm_one] at hdist
  norm_num at hdist

/-- **Phillips's theorem (1940), via Whitley's proof (1966)**: there is no bounded
$\mathbb{C}$-linear projection from $\mathbb{N} \to_b \mathbb{C}$ onto its closed ideal
$c_0(\mathbb{N})$. -/
theorem not_exists_continuousLinearMap_proj_c0 :
    ¬ ∃ P : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ),
      (∀ f, P f ∈ c0TwoSidedIdeal) ∧ (∀ f ∈ c0TwoSidedIdeal, P f = f) := by
  classical
  rintro ⟨P, hPrange, hPfix⟩
  let ψ : ℕ → (ℕ →ᵇ ℂ) →L[ℂ] ℂ := fun n ↦
    (BoundedContinuousFunction.evalCLM ℂ n).comp (P - ContinuousLinearMap.id ℂ (ℕ →ᵇ ℂ))
  have hψ_apply (n : ℕ) (f : ℕ →ᵇ ℂ) : ψ n f = P f n - f n := by
    simp [ψ]
  have hψ_c0 (n : ℕ) {f : ℕ →ᵇ ℂ} (hf : f ∈ c0TwoSidedIdeal) : ψ n f = 0 := by
    rw [hψ_apply, hPfix f hf, sub_self]
  have hψ_norm (n : ℕ) : ‖ψ n‖ ≤ ‖P‖ + 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    rw [hψ_apply]
    calc ‖P f n - f n‖ ≤ ‖P f n‖ + ‖f n‖ := norm_sub_le _ _
      _ ≤ ‖P f‖ + ‖f‖ := add_le_add ((P f).norm_coe_le_norm n) (f.norm_coe_le_norm n)
      _ ≤ ‖P‖ * ‖f‖ + ‖f‖ := add_le_add (P.le_opNorm f) le_rfl
      _ = (‖P‖ + 1) * ‖f‖ := by ring
  have hfinite_level (n k : ℕ) :
      {r : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖ψ n (natIndicatorBCF (almostDisjointNat r))‖}.Finite := by
    by_contra hinf
    let M : ℕ := Nat.floor (((k : ℝ) + 1) * (‖P‖ + 1)) + 1
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
    let B : Set ℕ :=
      ⋃ r₁ ∈ F, ⋃ r₂ ∈ F, if r₁ = r₂ then (∅ : Set ℕ) else
        almostDisjointNat r₁ ∩ almostDisjointNat r₂
    have hB_fin : B.Finite :=
      F.finite_toSet.biUnion fun r₁ _ ↦ F.finite_toSet.biUnion fun r₂ _ ↦ by
        by_cases h : r₁ = r₂
        · simp [h]
        · simpa [h] using finite_inter_almostDisjointNat h
    let S : ℝ → Set ℕ := fun r ↦ almostDisjointNat r \ B
    have hS_disj : (F : Set ℝ).PairwiseDisjoint S := fun r₁ hr₁ r₂ hr₂ hne ↦
      Set.disjoint_left.mpr fun m hm₁ hm₂ ↦ hm₁.2 <|
        Set.mem_biUnion hr₁ <| Set.mem_biUnion hr₂ <| by simp [hne, hm₁.1, hm₂.1]
    have hψ_eq (r : ℝ) :
        ψ n (natIndicatorBCF (S r)) = ψ n (natIndicatorBCF (almostDisjointNat r)) := by
      have hdiff : ψ n (natIndicatorBCF (almostDisjointNat r) - natIndicatorBCF (S r)) = 0 :=
        hψ_c0 n (natIndicatorBCF_sub_mem_c0 hB_fin)
      rw [map_sub, sub_eq_zero] at hdiff
      exact hdiff.symm
    let ε : ℝ → ℂ := fun r ↦
      if ψ n (natIndicatorBCF (S r)) = 0 then 0
      else ((‖ψ n (natIndicatorBCF (S r))‖ : ℝ) : ℂ) * (ψ n (natIndicatorBCF (S r)))⁻¹
    have hε_norm (r : ℝ) : ‖ε r‖ ≤ 1 := by
      dsimp only [ε]
      split_ifs with h0
      · simp
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0)]
    let g : ℕ →ᵇ ℂ := ∑ r ∈ F, ε r • natIndicatorBCF (S r)
    have hg_norm : ‖g‖ ≤ 1 := by
      refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun m ↦ ?_
      change ‖(∑ r ∈ F, ε r • natIndicatorBCF (S r)) m‖ ≤ 1
      have heval : (∑ r ∈ F, ε r • natIndicatorBCF (S r)) m =
          ∑ r ∈ F, ε r * natIndicatorBCF (S r) m := by
        simp
      rw [heval]
      by_cases hex : ∃ r ∈ F, m ∈ S r
      · obtain ⟨r₀, hr₀, hm₀⟩ := hex
        rw [Finset.sum_eq_single r₀
          (fun r hr hne ↦ by
            have hnot : m ∉ S r := Set.disjoint_left.mp (hS_disj hr₀ hr hne.symm) hm₀
            rw [natIndicatorBCF_apply, ite_eq_right hnot, mul_zero])
          (fun h ↦ (h hr₀).elim)]
        rw [natIndicatorBCF_apply, ite_eq_left hm₀, mul_one]
        exact hε_norm r₀
      · push Not at hex
        rw [Finset.sum_eq_zero fun r hr ↦ by
              rw [natIndicatorBCF_apply, ite_eq_right (hex r hr), mul_zero],
            norm_zero]
        exact zero_le_one
    have hψg : ψ n g = ((∑ r ∈ F, ‖ψ n (natIndicatorBCF (S r))‖ : ℝ) : ℂ) := by
      dsimp only [g]
      rw [map_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hpos : (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖ψ n (natIndicatorBCF (S r))‖ := by
        rw [hψ_eq r]; exact hFsub hr
      have hne0 : ψ n (natIndicatorBCF (S r)) ≠ 0 :=
        norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hpos).ne'
      simp only [map_smul, smul_eq_mul, ε, hne0, ↓reduceIte]
      rw [mul_assoc, inv_mul_cancel₀ hne0, mul_one]
    have hsum_le : (F.card : ℝ) * (1 / ((k : ℝ) + 1)) ≤ ‖P‖ + 1 := by
      calc (F.card : ℝ) * (1 / ((k : ℝ) + 1))
          = ∑ _r ∈ F, (1 : ℝ) / ((k : ℝ) + 1) := by simp
        _ ≤ ∑ r ∈ F, ‖ψ n (natIndicatorBCF (S r))‖ :=
            Finset.sum_le_sum fun r hr ↦ by rw [hψ_eq r]; exact hFsub hr
        _ = ‖((∑ r ∈ F, ‖ψ n (natIndicatorBCF (S r))‖ : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ = ‖ψ n g‖ := by rw [hψg]
        _ ≤ ‖ψ n‖ * ‖g‖ := (ψ n).le_opNorm g
        _ ≤ (‖P‖ + 1) * 1 := mul_le_mul (hψ_norm n) hg_norm (norm_nonneg g) (by positivity)
        _ = ‖P‖ + 1 := mul_one _
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcard_le : (F.card : ℝ) ≤ ((k : ℝ) + 1) * (‖P‖ + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le hkpos.le
      have hsimp : ((k : ℝ) + 1) * ((F.card : ℝ) * (1 / ((k : ℝ) + 1))) = (F.card : ℝ) := by
        field_simp [hkpos.ne']
      linarith
    have hgt : ((k : ℝ) + 1) * (‖P‖ + 1) < (F.card : ℝ) := by
      rw [hFcard]
      dsimp only [M]
      push_cast
      exact Nat.lt_floor_add_one (((k : ℝ) + 1) * (‖P‖ + 1))
    linarith
  let E : Set ℝ := ⋃ n : ℕ, ⋃ k : ℕ,
    {r : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖ψ n (natIndicatorBCF (almostDisjointNat r))‖}
  have hE_countable : E.Countable :=
    Set.countable_iUnion fun n ↦ Set.countable_iUnion fun k ↦ (hfinite_level n k).countable
  have hne_univ : E ≠ Set.univ := fun h ↦ Cardinal.not_countable_real (h ▸ hE_countable)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ ∉ E := by
    by_contra h
    push Not at h
    exact hne_univ (Set.eq_univ_of_forall h)
  have hPfix_r₀ : P (natIndicatorBCF (almostDisjointNat r₀)) =
      natIndicatorBCF (almostDisjointNat r₀) := by
    ext n
    suffices h0 : ψ n (natIndicatorBCF (almostDisjointNat r₀)) = 0 by
      exact sub_eq_zero.mp (by rwa [← hψ_apply])
    by_contra hne
    have hpos : 0 < ‖ψ n (natIndicatorBCF (almostDisjointNat r₀))‖ := norm_pos_iff.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact hr₀ (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, hk.le⟩⟩)
  have hmem : natIndicatorBCF (almostDisjointNat r₀) ∈ c0TwoSidedIdeal :=
    hPfix_r₀ ▸ hPrange (natIndicatorBCF (almostDisjointNat r₀))
  exact natIndicatorBCF_not_mem_c0_of_infinite (infinite_almostDisjointNat r₀) hmem

/-- **No bounded linear lift for $\ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$**: there is no
continuous $\mathbb{C}$-linear right inverse to the quotient $*$-homomorphism
`TwoSidedIdeal.Quotient.mkUnitalStarAlgHom c0TwoSidedIdeal`. -/
theorem not_exists_continuousLinearMap_lift_lInfModC0 :
    ¬ ∃ s : LInfModC0 →L[ℂ] (ℕ →ᵇ ℂ),
      ∀ q : LInfModC0, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom c0TwoSidedIdeal (s q) = q := by
  rintro ⟨s, hs⟩
  refine not_exists_continuousLinearMap_proj_c0 ?_
  let π : (ℕ →ᵇ ℂ) →L[ℂ] LInfModC0 :=
    (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom c0TwoSidedIdeal).toNonUnitalStarAlgHom
      |>.toContinuousLinearMap
  have hπ (f : ℕ →ᵇ ℂ) : π f = TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f := by
    rw [show π f =
          (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom c0TwoSidedIdeal).toNonUnitalStarAlgHom f
        from NonUnitalStarAlgHom.toContinuousLinearMap_apply _ f]
    rw [TwoSidedIdeal.Quotient.toNonUnitalStarAlgHom_mkUnitalStarAlgHom]
    exact TwoSidedIdeal.Quotient.mkStarAlgHom_apply c0TwoSidedIdeal f
  let P : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) := ContinuousLinearMap.id ℂ (ℕ →ᵇ ℂ) - s.comp π
  refine ⟨P, fun f ↦ ?_, fun f hf ↦ ?_⟩
  · have hq : TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal (P f) = 0 := by
      have hPf : P f = f - s (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f) := by
        simp [P, hπ]
      rw [hPf, map_sub]
      have hsf : TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal
          (s (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f)) =
          TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f := by
        simpa [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply] using
          hs (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f)
      rw [hsf, sub_self]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hq
  · have hπf : π f = 0 := by
      rw [hπ]
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hf
    simp [P, hπf]

/-- **No ucp lift for $\ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$**: with the canonical spectral
order on `LInfModC0` and `ℕ →ᵇ ℂ`, there is no unital completely positive $\mathbb{C}$-linear
right inverse to the quotient $*$-homomorphism
`TwoSidedIdeal.Quotient.mkUnitalStarAlgHom c0TwoSidedIdeal`. -/
theorem not_exists_ucp_lift_lInfModC0 :
    ¬ ∃ ψ : (⊤ : Submodule ℂ LInfModC0) →ₗ[ℂ] (ℕ →ᵇ ℂ),
      PaperLib.Submodule.IsCompletelyPositiveOn (⊤ : Submodule ℂ LInfModC0) ψ ∧
      ψ ⟨1, Submodule.mem_top⟩ = 1 ∧
      ∀ q : LInfModC0,
        TwoSidedIdeal.Quotient.mkUnitalStarAlgHom c0TwoSidedIdeal
          (ψ ⟨q, Submodule.mem_top⟩) = q := by
  rintro ⟨ψ, hψ_cp, -, hψ_lift⟩
  let Φ : LInfModC0 →CP (ℕ →ᵇ ℂ) :=
    { toLinearMap := ψ.comp (Submodule.topEquiv.symm.toLinearMap)
      map_cstarMatrix_nonneg' := fun {n} M hM ↦ by
        let M' : CStarMatrix (Fin n) (Fin n) (⊤ : Submodule ℂ LInfModC0) :=
          CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟨M i j, Submodule.mem_top⟩)
        have hM' : M'.map (⊤ : Submodule ℂ LInfModC0).subtype = M := by ext i j; rfl
        have hcp := hψ_cp n M' (hM'.symm ▸ hM)
        convert hcp using 1
        ext i j
        rfl }
  exact not_exists_continuousLinearMap_lift_lInfModC0
    ⟨Φ.toContinuousLinearMap, fun q ↦ hψ_lift q⟩

end WhitleyPhillips

/-! ### Section 3: Diagonal Embedding, Conditional Expectation, and Compact Characterization -/

section DiagonalOperators

/-- Standard orthonormal basis vector $e_n \in \ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def ell2Basis (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1

private lemma norm_ell2Basis (n : ℕ) : ‖ell2Basis n‖ = 1 := by
  simp [ell2Basis]

private lemma inner_ell2Basis_left (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪ell2Basis n, x⟫_ℂ = x n := by
  dsimp only [ell2Basis]
  rw [lp.inner_single_left]
  simp

private lemma inner_ell2Basis_right (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪x, ell2Basis n⟫_ℂ = star (x n) := by
  dsimp only [ell2Basis]
  rw [lp.inner_single_right]
  simp

private lemma tendsto_inner_ell2Basis_zero (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun n ↦ ⟪v, ell2Basis n⟫_ℂ) atTop (𝓝 0) := by
  have hsum : Summable (fun n ↦ ‖v n‖ ^ (2 : ℝ)) := by
    have hmem := lp.memℓp v
    simpa [Memℓp, ENNReal.toReal_ofNat] using hmem
  have hsq : Tendsto (fun n ↦ ‖v n‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ hsum.tendsto_cofinite_zero
  have hnorm : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    change Real.sqrt (‖v n‖ ^ (2 : ℝ)) = ‖v n‖
    rw [Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hnorm.congr fun n ↦ ?_
  rw [inner_ell2Basis_right, norm_star]

/-- The canonical isometric unital $*$-homomorphism
`CStarAlgebra.diagEll2Hom : (ℕ →ᵇ ℂ) →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)`
realizing bounded complex sequences as diagonal multiplication operators on $\ell^2(\mathbb{N})$. -/
noncomputable def diagEll2Hom :
    (ℕ →ᵇ ℂ) →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun f := lp.diagonalCLM (p := 2) ((lpBCFₗᵢ ℂ ℂ).symm f)
  map_one' := by
    have h1 : (lpBCFₗᵢ (α := ℕ) ℂ ℂ).symm 1 = 1 := by ext n; rfl
    rw [h1, lp.diagonalCLM_one]; rfl
  map_mul' f g := by
    have hfg : (lpBCFₗᵢ (α := ℕ) ℂ ℂ).symm (f * g) =
        (lpBCFₗᵢ ℂ ℂ).symm f * (lpBCFₗᵢ ℂ ℂ).symm g := by ext n; rfl
    rw [hfg, lp.diagonalCLM_mul]; rfl
  map_zero' := by
    rw [map_zero, lp.diagonalCLM_zero]
  map_add' f g := by
    rw [map_add, lp.diagonalCLM_add]
  commutes' c := by
    ext x n
    simp only [lp.diagonalCLM_apply, ContinuousLinearMap.algebraMap_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [lp.inner_eq_tsum, lp.diagonalCLM_apply]
    refine tsum_congr fun n ↦ ?_
    change ⟪star (f n) * x n, y n⟫_ℂ = ⟪x n, f n * y n⟫_ℂ
    simp [mul_left_comm, mul_comm]

/-- Definitional unfolding of `CStarAlgebra.diagEll2Hom`. -/
theorem diagEll2Hom_def (f : ℕ →ᵇ ℂ) :
    diagEll2Hom f = lp.diagonalCLM (p := 2) ((lpBCFₗᵢ ℂ ℂ).symm f) :=
  rfl

/-- Pointwise coordinate action of `CStarAlgebra.diagEll2Hom`. -/
@[simp, grind =]
theorem diagEll2Hom_apply (f : ℕ →ᵇ ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    diagEll2Hom f x n = f n * x n := by
  rw [diagEll2Hom_def, lp.diagonalCLM_apply]
  rfl

/-- `CStarAlgebra.diagEll2Hom` preserves operator norms: `‖diagEll2Hom f‖ = ‖f‖`. -/
@[simp]
theorem norm_diagEll2Hom (f : ℕ →ᵇ ℂ) : ‖diagEll2Hom f‖ = ‖f‖ := by
  rw [diagEll2Hom_def, lp.norm_diagonalCLM, (lpBCFₗᵢ ℂ ℂ).symm.norm_map]

/-- `CStarAlgebra.diagEll2Hom` is an isometry. -/
theorem isometry_diagEll2Hom : Isometry diagEll2Hom :=
  AddMonoidHomClass.isometry_of_norm diagEll2Hom norm_diagEll2Hom

/-- `CStarAlgebra.diagEll2Hom` is injective. -/
theorem injective_diagEll2Hom : Function.Injective diagEll2Hom :=
  isometry_diagEll2Hom.injective

/-- The contractive diagonal conditional expectation
`CStarAlgebra.diagExpectationCLM : (ℓ² →L[ℂ] ℓ²) →L[ℂ] (ℕ →ᵇ ℂ)`, mapping an operator $T$ to its
diagonal sequence $n \mapsto \langle e_n, T e_n \rangle$. -/
noncomputable def diagExpectationCLM :
    (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] (ℕ →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦
        BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun n ↦ ⟪ell2Basis n, T (ell2Basis n)⟫_ℂ) ‖T‖ fun n ↦ by
            calc ‖⟪ell2Basis n, T (ell2Basis n)⟫_ℂ‖
                ≤ ‖ell2Basis n‖ * ‖T (ell2Basis n)‖ := norm_inner_le_norm _ _
              _ ≤ 1 * (‖T‖ * ‖ell2Basis n‖) := by
                  rw [norm_ell2Basis]
                  exact mul_le_mul_of_nonneg_left
                    ((T.le_opNorm (ell2Basis n)).trans_eq (by rw [norm_ell2Basis])) zero_le_one
              _ = ‖T‖ := by rw [norm_ell2Basis, mul_one, one_mul]
      map_add' := fun S T ↦ by
        ext n
        simp [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      map_smul' := fun c T ↦ by
        ext n
        simp [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete] }
    1
    fun T ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg T)).mpr fun n ↦ ?_
      change ‖⟪ell2Basis n, T (ell2Basis n)⟫_ℂ‖ ≤ ‖T‖
      calc ‖⟪ell2Basis n, T (ell2Basis n)⟫_ℂ‖
          ≤ ‖ell2Basis n‖ * ‖T (ell2Basis n)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖T‖ * ‖ell2Basis n‖) := by
            rw [norm_ell2Basis]
            exact mul_le_mul_of_nonneg_left
              ((T.le_opNorm (ell2Basis n)).trans_eq (by rw [norm_ell2Basis])) zero_le_one
        _ = ‖T‖ := by rw [norm_ell2Basis, mul_one, one_mul]

/-- Pointwise evaluation of `CStarAlgebra.diagExpectationCLM`. -/
@[simp, grind =]
theorem diagExpectationCLM_apply (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    diagExpectationCLM T n = ⟪ell2Basis n, T (ell2Basis n)⟫_ℂ :=
  rfl

/-- `CStarAlgebra.diagExpectationCLM` is contractive (`‖diagExpectationCLM‖ ≤ 1`). -/
theorem norm_diagExpectationCLM_le : ‖diagExpectationCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `CStarAlgebra.diagExpectationCLM` is a left inverse to `CStarAlgebra.diagEll2Hom`. -/
@[simp]
theorem diagExpectationCLM_diagEll2Hom (f : ℕ →ᵇ ℂ) :
    diagExpectationCLM (diagEll2Hom f) = f := by
  ext n
  rw [diagExpectationCLM_apply, inner_ell2Basis_left, diagEll2Hom_apply]
  change f n * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) n = f n
  simp [lp.single_apply]

/-- Every bounded finite-rank operator on $\ell^2(\mathbb{N})$ has diagonal sequence in
`CStarAlgebra.c0TwoSidedIdeal`. -/
private lemma diagExpectationCLM_mem_c0_of_hasFiniteRange
    {R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hR : (R : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).HasFiniteRange) :
    diagExpectationCLM R ∈ c0TwoSidedIdeal := by
  rw [mem_c0TwoSidedIdeal_iff]
  let W : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    LinearMap.range (R : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
  have hW_fd : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hR
  let b := stdOrthonormalBasis ℂ W
  have hdiag (n : ℕ) : diagExpectationCLM R n =
      ∑ i, ⟪ell2Basis n, (b i : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ *
        ⟪(b i : lp (fun _ : ℕ ↦ ℂ) 2), R (ell2Basis n)⟫_ℂ := by
    have hmem : R (ell2Basis n) ∈ W := ⟨ell2Basis n, rfl⟩
    have hrepr : (⟨R (ell2Basis n), hmem⟩ : W) =
        ∑ i, ⟪b i, (⟨R (ell2Basis n), hmem⟩ : W)⟫_ℂ • b i := (b.sum_repr' _).symm
    have hval : R (ell2Basis n) =
        ∑ i, ⟪(b i : lp (fun _ : ℕ ↦ ℂ) 2), R (ell2Basis n)⟫_ℂ •
          (b i : lp (fun _ : ℕ ↦ ℂ) 2) := by
      have hc := congrArg Subtype.val hrepr
      simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_inner] using hc
    rw [diagExpectationCLM_apply]
    conv_lhs => rw [hval]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, mul_comm]
  have hterm (i : Fin (Module.finrank ℂ W)) :
      Tendsto (fun n ↦ ⟪ell2Basis n, (b i : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ *
        ⟪(b i : lp (fun _ : ℕ ↦ ℂ) 2), R (ell2Basis n)⟫_ℂ) atTop (𝓝 0) := by
    have hleft : Tendsto (fun n ↦ ⟪ell2Basis n, (b i : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ) atTop (𝓝 0) := by
      have h1 := tendsto_inner_ell2Basis_zero (b i : lp (fun _ : ℕ ↦ ℂ) 2)
      rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
      refine h1.congr fun n ↦ ?_
      exact norm_inner_symm _ _
    rw [tendsto_zero_iff_norm_tendsto_zero] at hleft ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hleft.const_mul ‖R‖)
    rw [norm_mul, mul_comm ‖R‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖⟪(b i : lp (fun _ : ℕ ↦ ℂ) 2), R (ell2Basis n)⟫_ℂ‖
        ≤ ‖(b i : lp (fun _ : ℕ ↦ ℂ) 2)‖ * ‖R (ell2Basis n)‖ := norm_inner_le_norm _ _
      _ = 1 * ‖R (ell2Basis n)‖ := by rw [Submodule.norm_coe, b.orthonormal.1 i]
      _ ≤ 1 * (‖R‖ * ‖ell2Basis n‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) zero_le_one
      _ = ‖R‖ := by rw [norm_ell2Basis, mul_one, one_mul]
  have hsum : Tendsto (fun n ↦ ∑ i, ⟪ell2Basis n, (b i : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ *
      ⟪(b i : lp (fun _ : ℕ ↦ ℂ) 2), R (ell2Basis n)⟫_ℂ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  exact hsum.congr fun n ↦ (hdiag n).symm

/-- Every compact operator $K \in \mathcal{K}(\ell^2(\mathbb{N}))$ has diagonal sequence in
`CStarAlgebra.c0TwoSidedIdeal`. -/
theorem diagExpectationCLM_mem_c0_of_isCompactOperator
    {K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hK : IsCompactOperator K) :
    diagExpectationCLM K ∈ c0TwoSidedIdeal := by
  have hmem : K ∈ closure {R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 |
      (R : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).HasFiniteRange} := by
    rw [← ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange]
    exact ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hK
  have himg : diagExpectationCLM K ∈
      closure (diagExpectationCLM ''
        {R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 |
          (R : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).HasFiniteRange}) :=
    image_closure_subset_closure_image diagExpectationCLM.continuous (Set.mem_image_of_mem _ hmem)
  refine instIsClosedC0TwoSidedIdeal.closure_subset (closure_mono ?_ himg)
  rintro _ ⟨R, hR, rfl⟩
  exact diagExpectationCLM_mem_c0_of_hasFiniteRange hR

/-- A diagonal multiplication operator `diagEll2Hom f` on $\ell^2(\mathbb{N})$ is compact if and
only if $f \in c_0(\mathbb{N})$. -/
@[simp]
theorem isCompactOperator_diagEll2Hom_iff (f : ℕ →ᵇ ℂ) :
    IsCompactOperator (diagEll2Hom f) ↔ f ∈ c0TwoSidedIdeal := by
  constructor
  · intro hK
    have hc0 := diagExpectationCLM_mem_c0_of_isCompactOperator hK
    rwa [diagExpectationCLM_diagEll2Hom] at hc0
  · intro hf
    rw [diagEll2Hom_def]
    refine lp.isCompactOperator_diagonalCLM (p := 2) ((lpBCFₗᵢ ℂ ℂ).symm f) ?_
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (mem_c0TwoSidedIdeal_iff.mp hf)

end DiagonalOperators

/-! ### Section 4: The Diagonal Calkin Subalgebra and Nonexistence of UCP Lifts -/

section DiagonalCalkin

/-- The closed abelian unital $C^*$-subalgebra of diagonal operators in
$\mathcal{B}(\ell^2(\mathbb{N}))$. -/
noncomputable def diagSubalgebraEll2 :
    StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  diagEll2Hom.range

/-- Definitional unfolding of `CStarAlgebra.diagSubalgebraEll2`. -/
theorem diagSubalgebraEll2_def : diagSubalgebraEll2 = diagEll2Hom.range := rfl

/-- Membership characterization for `CStarAlgebra.diagSubalgebraEll2`. -/
@[simp, grind =]
theorem mem_diagSubalgebraEll2_iff
    (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    T ∈ diagSubalgebraEll2 ↔ ∃ f : ℕ →ᵇ ℂ, diagEll2Hom f = T := Iff.rfl

/-- `CStarAlgebra.diagSubalgebraEll2` is closed in $\mathcal{B}(\ell^2(\mathbb{N}))$. -/
instance instIsClosedDiagSubalgebraEll2 :
    IsClosed (diagSubalgebraEll2 :
      Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :=
  diagEll2Hom.isClosed_range

/-- `CStarAlgebra.diagSubalgebraEll2` is commutative. -/
noncomputable instance instCommRingDiagSubalgebraEll2 : CommRing diagSubalgebraEll2 where
  mul_comm := by
    rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
    apply Subtype.ext
    change diagEll2Hom f * diagEll2Hom g = diagEll2Hom g * diagEll2Hom f
    rw [← map_mul, ← map_mul, mul_comm]

/-- `CStarAlgebra.diagSubalgebraEll2` is a commutative unital $C^*$-algebra. -/
noncomputable instance instCommCStarAlgebraDiagSubalgebraEll2 :
    CommCStarAlgebra diagSubalgebraEll2 :=
  { StarSubalgebra.cstarAlgebra diagSubalgebraEll2 with
    mul_comm := mul_comm }

/-- The composition of `CStarAlgebra.diagEll2Hom` with the Calkin quotient $*$-homomorphism
$\mathcal{B}(\ell^2(\mathbb{N})) \twoheadrightarrow \mathcal{Q}(\ell^2(\mathbb{N}))$. -/
noncomputable def diagCalkinHom :
    (ℕ →ᵇ ℂ) →⋆ₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  (ContinuousLinearMap.calkinStarAlgHom (lp (fun _ : ℕ ↦ ℂ) 2)).comp diagEll2Hom

/-- Definitional unfolding of `CStarAlgebra.diagCalkinHom`. -/
theorem diagCalkinHom_def (f : ℕ →ᵇ ℂ) :
    diagCalkinHom f =
      ContinuousLinearMap.calkinStarAlgHom (lp (fun _ : ℕ ↦ ℂ) 2) (diagEll2Hom f) :=
  rfl

/-- Pointwise action of `CStarAlgebra.diagCalkinHom`. -/
@[simp, grind =]
theorem diagCalkinHom_apply (f : ℕ →ᵇ ℂ) :
    diagCalkinHom f =
      ContinuousLinearMap.calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (diagEll2Hom f) :=
  ContinuousLinearMap.calkinStarAlgHom_apply (diagEll2Hom f)

/-- The kernel of `CStarAlgebra.diagCalkinHom` is precisely `CStarAlgebra.c0TwoSidedIdeal`. -/
@[simp]
theorem ker_diagCalkinHom : TwoSidedIdeal.ker diagCalkinHom = c0TwoSidedIdeal := by
  ext f
  rw [TwoSidedIdeal.mem_ker, diagCalkinHom_apply, ContinuousLinearMap.calkinMk_eq_zero_iff,
    isCompactOperator_diagEll2Hom_iff]

/-- Conjugate-linear involution on the Calkin algebra of $\ell^2(\mathbb{N})$ (compatibly with its
canonical `CStarAlgebra` structure). -/
instance instStarModuleCalkinEll2 :
    StarModule ℂ (ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  (ContinuousLinearMap.instCStarAlgebraCalkinAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)).toStarModule

/-- Spectral `PartialOrder` on the Calkin algebra $\mathcal{Q}(\ell^2(\mathbb{N}))$. -/
noncomputable instance instPartialOrderCalkinEll2 :
    PartialOrder (ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  CStarAlgebra.spectralOrder _

/-- Spectral `StarOrderedRing` on the Calkin algebra $\mathcal{Q}(\ell^2(\mathbb{N}))$. -/
instance instStarOrderedRingCalkinEll2 :
    StarOrderedRing (ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  CStarAlgebra.spectralOrderedRing _

/-- The image of the diagonal $C^*$-subalgebra in the Calkin algebra
$\mathcal{Q}(\ell^2(\mathbb{N}))$. -/
noncomputable def diagCalkinSubalgebra :
    StarSubalgebra ℂ (ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  diagCalkinHom.range

/-- Definitional unfolding of `CStarAlgebra.diagCalkinSubalgebra`. -/
theorem diagCalkinSubalgebra_def : diagCalkinSubalgebra = diagCalkinHom.range := rfl

/-- Membership characterization for `CStarAlgebra.diagCalkinSubalgebra`. -/
@[simp, grind =]
theorem mem_diagCalkinSubalgebra_iff
    (q : ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
    q ∈ diagCalkinSubalgebra ↔ ∃ f : ℕ →ᵇ ℂ, diagCalkinHom f = q := Iff.rfl

/-- `CStarAlgebra.diagCalkinSubalgebra` is closed in $\mathcal{Q}(\ell^2(\mathbb{N}))$. -/
instance instIsClosedDiagCalkinSubalgebra :
    IsClosed (diagCalkinSubalgebra :
      Set (ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) :=
  diagCalkinHom.isClosed_range

/-- `CStarAlgebra.diagCalkinSubalgebra` is commutative. -/
noncomputable instance instCommRingDiagCalkinSubalgebra : CommRing diagCalkinSubalgebra where
  mul_comm := by
    rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
    apply Subtype.ext
    change diagCalkinHom f * diagCalkinHom g = diagCalkinHom g * diagCalkinHom f
    rw [← map_mul, ← map_mul, mul_comm]

/-- `CStarAlgebra.diagCalkinSubalgebra` is a commutative unital $C^*$-algebra. -/
noncomputable instance instCommCStarAlgebraDiagCalkinSubalgebra :
    CommCStarAlgebra diagCalkinSubalgebra :=
  { StarSubalgebra.cstarAlgebra diagCalkinSubalgebra with
    mul_comm := mul_comm }

/-- The kernel of `CStarAlgebra.diagCalkinHom` is closed. -/
instance instIsClosedKerDiagCalkinHom :
    IsClosed (TwoSidedIdeal.ker diagCalkinHom : Set (ℕ →ᵇ ℂ)) :=
  NonUnitalStarAlgHom.isClosed_ker diagCalkinHom

/-- Canonical isometric unital $*$-isomorphism
$\ell^\infty(\mathbb{N}) / c_0(\mathbb{N}) \simeq_* \pi_{\mathcal{Q}}(\mathcal{D})$ onto the
diagonal Calkin $C^*$-subalgebra. -/
noncomputable def lInfModC0EquivDiagCalkin :
    LInfModC0 ≃⋆ₐ[ℂ] diagCalkinSubalgebra :=
  (TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq ker_diagCalkinHom.symm).trans
    diagCalkinHom.quotientKerEquivRange

/-- Action of `CStarAlgebra.lInfModC0EquivDiagCalkin` on quotient cosets. -/
@[simp]
theorem coe_lInfModC0EquivDiagCalkin_mk (f : ℕ →ᵇ ℂ) :
    (lInfModC0EquivDiagCalkin (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f) :
      ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) =
      diagCalkinHom f := by
  let e₁ := TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq ker_diagCalkinHom.symm
  have h1 : lInfModC0EquivDiagCalkin (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f) =
      diagCalkinHom.quotientKerEquivRange
        (e₁ (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f)) := rfl
  rw [h1]
  have h2 : e₁ (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker diagCalkinHom) f :=
    TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq_mk ker_diagCalkinHom.symm f
  rw [h2]
  exact StarAlgHom.coe_quotientKerEquivRange_mk diagCalkinHom f

/-- `CStarAlgebra.diagCalkinSubalgebra` is an operator system inside the Calkin algebra
$\mathcal{Q}(\ell^2(\mathbb{N}))$. -/
theorem isOperatorSystem_diagCalkinSubalgebra :
    PaperLib.Submodule.IsOperatorSystem diagCalkinSubalgebra.toSubmodule :=
  ⟨diagCalkinSubalgebra.one_mem, fun _ hx ↦ diagCalkinSubalgebra.star_mem' hx⟩

/-- **No bounded linear lift for the diagonal Calkin subalgebra**: there is no continuous
$\mathbb{C}$-linear map `ψ : diagCalkinSubalgebra →L[ℂ] (ℓ² →L[ℂ] ℓ²)` splitting the Calkin
projection on `diagCalkinSubalgebra`. -/
theorem not_exists_continuousLinearMap_lift_diagCalkinSubalgebra :
    ¬ ∃ ψ : diagCalkinSubalgebra →L[ℂ]
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      ∀ q : diagCalkinSubalgebra,
        ContinuousLinearMap.calkinStarAlgHom (lp (fun _ : ℕ ↦ ℂ) 2) (ψ q) = q := by
  rintro ⟨ψ, hψ⟩
  let eCLM : LInfModC0 →L[ℂ] diagCalkinSubalgebra :=
    lInfModC0EquivDiagCalkin.toStarAlgHom.toNonUnitalStarAlgHom.toContinuousLinearMap
  let s : LInfModC0 →L[ℂ] (ℕ →ᵇ ℂ) := diagExpectationCLM.comp (ψ.comp eCLM)
  refine not_exists_continuousLinearMap_lift_lInfModC0 ⟨s, fun q ↦ ?_⟩
  obtain ⟨f, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective c0TwoSidedIdeal q
  have hlift : ContinuousLinearMap.calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
      (ψ (lInfModC0EquivDiagCalkin (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f))) =
      ContinuousLinearMap.calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (diagEll2Hom f) := by
    have h1 := hψ (lInfModC0EquivDiagCalkin (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f))
    rw [ContinuousLinearMap.calkinStarAlgHom_apply, coe_lInfModC0EquivDiagCalkin_mk,
      diagCalkinHom_apply] at h1
    exact h1
  have hdiff_cpt : IsCompactOperator
      (ψ (lInfModC0EquivDiagCalkin (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f)) -
        diagEll2Hom f) :=
    ContinuousLinearMap.calkinMk_eq_iff.mp hlift
  have hdiff_c0 : diagExpectationCLM
      (ψ (lInfModC0EquivDiagCalkin (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f)) -
        diagEll2Hom f) ∈ c0TwoSidedIdeal :=
    diagExpectationCLM_mem_c0_of_isCompactOperator hdiff_cpt
  rw [map_sub, diagExpectationCLM_diagEll2Hom] at hdiff_c0
  have hs_apply : s (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f) =
      diagExpectationCLM
        (ψ (lInfModC0EquivDiagCalkin (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f))) := by
    change diagExpectationCLM (ψ (eCLM (TwoSidedIdeal.Quotient.mk c0TwoSidedIdeal f))) = _
    congr 2
  rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, hs_apply, ← sub_eq_zero, ← map_sub]
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hdiff_c0

/-- **No ucp lift for the diagonal Calkin subalgebra**: equipped with spectral order on the Calkin
algebra $\mathcal{Q}(\ell^2(\mathbb{N}))$, the abelian operator system
`diagCalkinSubalgebra.toSubmodule` has no unital completely positive lift to
$\mathcal{B}(\ell^2(\mathbb{N}))$ splitting `calkinStarAlgHom`. This demonstrates that
separability in the Choi--Effros lifting theorem and finite-dimensionality in operator-system
lifting theorems are strictly sharp. -/
theorem not_exists_ucp_lift_diagSubalgebraEll2 :
    ¬ ∃ ψ : diagCalkinSubalgebra.toSubmodule →ₗ[ℂ]
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      PaperLib.Submodule.IsCompletelyPositiveOn diagCalkinSubalgebra.toSubmodule ψ ∧
      ψ ⟨1, diagCalkinSubalgebra.one_mem⟩ = 1 ∧
      ∀ q : diagCalkinSubalgebra.toSubmodule,
        ContinuousLinearMap.calkinStarAlgHom (lp (fun _ : ℕ ↦ ℂ) 2) (ψ q) = q := by
  rintro ⟨ψ, hψ_cp, -, hψ_lift⟩
  obtain ⟨Φ, hΦ_ext⟩ := PaperLib.Submodule.exists_cp_extension_hilbert
    diagCalkinSubalgebra.toSubmodule isOperatorSystem_diagCalkinSubalgebra ψ hψ_cp
  let ψCLM : diagCalkinSubalgebra →L[ℂ]
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    Φ.toContinuousLinearMap.comp diagCalkinSubalgebra.toSubmodule.subtypeL
  refine not_exists_continuousLinearMap_lift_diagCalkinSubalgebra ⟨ψCLM, fun q ↦ ?_⟩
  have hval : ψCLM q = ψ ⟨q.1, q.2⟩ := hΦ_ext ⟨q.1, q.2⟩
  rw [hval]
  exact hψ_lift ⟨q.1, q.2⟩

end DiagonalCalkin

end CStarAlgebra

end
