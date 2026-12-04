module

public import PaperLib.Combinatorics.LatticePolytope.DiophantineCone
public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Linear Diophantine Reciprocity

This module proves Stanley's linear Diophantine reciprocity theorem for homogeneous integer linear
systems $\Phi \alpha = 0$ of full real row rank admitting a strictly positive integer solution.
Built on the joint half-open simplicial cone partition of `DiophantineCone`, we define the
multivariate and weighted univariate generating series (`LatticePolytope.diophantineNSeries`,
`LatticePolytope.diophantinePosSeries`, `LatticePolytope.diophantineGradedNSeries`,
`LatticePolytope.diophantineGradedPosSeries`) and the multivariate variable-inversion equivalence
(`LatticePolytope.mvInvXAlgEquiv`), prove multivariate reciprocity in
`FractionRing (MvPolynomial μ ℝ)` (`LatticePolytope.stanley_diophantine_reciprocity_mv`), deduce
weighted univariate graded reciprocity and the minimal positive-solution shift identity in
`RatFunc ℝ` (`LatticePolytope.stanley_diophantine_reciprocity_graded`,
`LatticePolytope.stanley_diophantine_reciprocity_graded_shift`), and establish concrete positive
and nonemptiness-sharpness witnesses.

## Main declarations

- `LatticePolytope.diophantineNSeries`, `LatticePolytope.diophantinePosSeries`,
  `LatticePolytope.diophantineGradedNSet`, `LatticePolytope.diophantineGradedPosSet`,
  `LatticePolytope.diophantineGradedNSeries`, `LatticePolytope.diophantineGradedPosSeries`:
  multivariate and weighted univariate Diophantine generating series.
- `LatticePolytope.mvInvXAlgEquiv`,
  `LatticePolytope.fractionRing_eq_of_toMvPowerSeries_mul_eq`: $K$-algebra involution
  $X_j \mapsto X_j^{-1}$ on `FractionRing (MvPolynomial μ K)` and uniqueness of rational
  representatives of multivariate formal power series.
- `LatticePolytope.stanley_diophantine_reciprocity_mv`: Stanley's multivariate linear Diophantine
  reciprocity theorem over `FractionRing (MvPolynomial μ ℝ)`.
- `LatticePolytope.stanley_diophantine_reciprocity_graded`,
  `LatticePolytope.stanley_diophantine_reciprocity_graded_shift`: weighted univariate graded
  reciprocity in `RatFunc ℝ` and minimal positive-solution shift identity.
- `LatticePolytope.diophantine_reciprocity_midpoint_witness`,
  `LatticePolytope.diophantine_reciprocity_empty_pos_witness`: concrete positive witness on
  $x_0 + x_1 - 2 x_2 = 0$ and sharpness witness on $x_0 + x_1 = 0$.

##, proved under standard Lean axioms
(cf. R. P. Stanley, *Linear homogeneous Diophantine equations and magic labelings of graphs*,
Duke Math. J. 40 (1973), 607--632; *Enumerative Combinatorics*, Vol. 1, Chapter 4):
- `\label{def:diophantine-series}`: `LatticePolytope.diophantineNSeries`,
  `LatticePolytope.diophantinePosSeries`, `LatticePolytope.diophantineGradedNSet`,
  `LatticePolytope.diophantineGradedPosSet`, `LatticePolytope.diophantineGradedNSeries`,
  `LatticePolytope.diophantineGradedPosSeries`, `LatticePolytope.mvInvXAlgEquiv`.
- `\label{thm:stanley-diophantine-reciprocity-mv}`:
  `LatticePolytope.fractionRing_eq_of_toMvPowerSeries_mul_eq`,
  `LatticePolytope.stanley_diophantine_reciprocity_mv`.
- `\label{cor:stanley-diophantine-reciprocity-graded}`:
  `LatticePolytope.stanley_diophantine_reciprocity_graded`,
  `LatticePolytope.stanley_diophantine_reciprocity_graded_shift`.
- `\label{prop:diophantine-reciprocity-witnesses}`:
  `LatticePolytope.diophantine_reciprocity_midpoint_witness`,
  `LatticePolytope.diophantine_reciprocity_empty_pos_witness`.
-/

public section

open Set Filter
open scoped Matrix Polynomial Topology

namespace LatticePolytope

/-! ### 1. Multivariate and graded Diophantine generating series -/

section SeriesDefs

/-- Multivariate formal power series $\sum_{\alpha \in \mathcal{S}_{\ge 0}(\Phi)} X^\alpha$ in
`MvPowerSeries μ ℝ`. -/
noncomputable def diophantineNSeries {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) :
    MvPowerSeries μ ℝ :=
  fun d ↦ @ite ℝ ((fun j ↦ d j) ∈ diophantineNSet Φ) (Classical.dec _) 1 0

/-- Definitional unfolding of `LatticePolytope.diophantineNSeries`. -/
theorem diophantineNSeries_def {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) :
    diophantineNSeries Φ =
      fun d ↦ @ite ℝ ((fun j ↦ d j) ∈ diophantineNSet Φ) (Classical.dec _) 1 0 := by rfl

/-- Coefficient of `diophantineNSeries Φ` at a solution exponent `d`. -/
@[simp, grind =]
theorem coeff_diophantineNSeries_of_mem {ρ μ : Type*} [Fintype μ] {Φ : Matrix ρ μ ℤ}
    {d : μ →₀ ℕ} (hd : (fun j ↦ d j) ∈ diophantineNSet Φ) :
    MvPowerSeries.coeff d (diophantineNSeries Φ) = 1 := by
  rw [MvPowerSeries.coeff_apply, diophantineNSeries_def]
  dsimp only; split_ifs; rfl

/-- Coefficient of `diophantineNSeries Φ` at a non-solution exponent `d`. -/
@[simp, grind =]
theorem coeff_diophantineNSeries_of_notMem {ρ μ : Type*} [Fintype μ] {Φ : Matrix ρ μ ℤ}
    {d : μ →₀ ℕ} (hd : (fun j ↦ d j) ∉ diophantineNSet Φ) :
    MvPowerSeries.coeff d (diophantineNSeries Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply, diophantineNSeries_def]
  dsimp only; split_ifs; rfl

/-- Multivariate formal power series $\sum_{\alpha \in \mathcal{S}_{> 0}(\Phi)} X^\alpha$ in
`MvPowerSeries μ ℝ`. -/
noncomputable def diophantinePosSeries {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) :
    MvPowerSeries μ ℝ :=
  fun d ↦ @ite ℝ ((fun j ↦ d j) ∈ diophantinePosSet Φ) (Classical.dec _) 1 0

/-- Definitional unfolding of `LatticePolytope.diophantinePosSeries`. -/
theorem diophantinePosSeries_def {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) :
    diophantinePosSeries Φ =
      fun d ↦ @ite ℝ ((fun j ↦ d j) ∈ diophantinePosSet Φ) (Classical.dec _) 1 0 := by rfl

/-- Coefficient of `diophantinePosSeries Φ` at a strictly positive solution exponent `d`. -/
@[simp, grind =]
theorem coeff_diophantinePosSeries_of_mem {ρ μ : Type*} [Fintype μ] {Φ : Matrix ρ μ ℤ}
    {d : μ →₀ ℕ} (hd : (fun j ↦ d j) ∈ diophantinePosSet Φ) :
    MvPowerSeries.coeff d (diophantinePosSeries Φ) = 1 := by
  rw [MvPowerSeries.coeff_apply, diophantinePosSeries_def]
  dsimp only; split_ifs; rfl

/-- Coefficient of `diophantinePosSeries Φ` at an exponent `d` outside `diophantinePosSet Φ`. -/
@[simp, grind =]
theorem coeff_diophantinePosSeries_of_notMem {ρ μ : Type*} [Fintype μ] {Φ : Matrix ρ μ ℤ}
    {d : μ →₀ ℕ} (hd : (fun j ↦ d j) ∉ diophantinePosSet Φ) :
    MvPowerSeries.coeff d (diophantinePosSeries Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply, diophantinePosSeries_def]
  dsimp only; split_ifs; rfl

/-- The $w$-graded degree-$n$ slice of nonnegative integer solutions to $\Phi \alpha = 0$. -/
def diophantineGradedNSet {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) (w : μ → ℕ) (n : ℕ) :
    Set (μ → ℕ) :=
  {α ∈ diophantineNSet Φ | ∑ j, w j * α j = n}

/-- Definitional unfolding of `LatticePolytope.diophantineGradedNSet`. -/
theorem diophantineGradedNSet_def {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) (w : μ → ℕ)
    (n : ℕ) :
    diophantineGradedNSet Φ w n = {α ∈ diophantineNSet Φ | ∑ j, w j * α j = n} := by rfl

/-- Membership characterization for `LatticePolytope.diophantineGradedNSet`. -/
@[simp, grind =]
theorem mem_diophantineGradedNSet_iff {ρ μ : Type*} [Fintype μ] {Φ : Matrix ρ μ ℤ} {w : μ → ℕ}
    {n : ℕ} {α : μ → ℕ} :
    α ∈ diophantineGradedNSet Φ w n ↔ α ∈ diophantineNSet Φ ∧ ∑ j, w j * α j = n := by rfl

/-- The $w$-graded degree-$n$ slice of strictly positive integer solutions to $\Phi \alpha = 0$. -/
def diophantineGradedPosSet {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) (w : μ → ℕ) (n : ℕ) :
    Set (μ → ℕ) :=
  {α ∈ diophantinePosSet Φ | ∑ j, w j * α j = n}

/-- Definitional unfolding of `LatticePolytope.diophantineGradedPosSet`. -/
theorem diophantineGradedPosSet_def {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) (w : μ → ℕ)
    (n : ℕ) :
    diophantineGradedPosSet Φ w n = {α ∈ diophantinePosSet Φ | ∑ j, w j * α j = n} := by rfl

/-- Membership characterization for `LatticePolytope.diophantineGradedPosSet`. -/
@[simp, grind =]
theorem mem_diophantineGradedPosSet_iff {ρ μ : Type*} [Fintype μ] {Φ : Matrix ρ μ ℤ}
    {w : μ → ℕ} {n : ℕ} {α : μ → ℕ} :
    α ∈ diophantineGradedPosSet Φ w n ↔ α ∈ diophantinePosSet Φ ∧ ∑ j, w j * α j = n := by rfl

/-- Univariate formal generating series $\sum_{n \ge 0} |\mathcal{S}_{\ge 0}(\Phi, w, n)| t^n$ in
`PowerSeries ℝ`. -/
noncomputable def diophantineGradedNSeries {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ)
    (w : μ → ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ ((diophantineGradedNSet Φ w n).ncard : ℝ)

/-- Definitional unfolding of `LatticePolytope.diophantineGradedNSeries`. -/
theorem diophantineGradedNSeries_def {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) (w : μ → ℕ) :
    diophantineGradedNSeries Φ w =
      PowerSeries.mk fun n ↦ ((diophantineGradedNSet Φ w n).ncard : ℝ) := by rfl

/-- Degree-$n$ coefficient of `diophantineGradedNSeries Φ w`. -/
@[simp]
theorem coeff_diophantineGradedNSeries {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ)
    (w : μ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (diophantineGradedNSeries Φ w) =
      ((diophantineGradedNSet Φ w n).ncard : ℝ) := by
  rw [diophantineGradedNSeries_def, PowerSeries.coeff_mk]

/-- Univariate formal generating series $\sum_{n \ge 0} |\mathcal{S}_{> 0}(\Phi, w, n)| t^n$ in
`PowerSeries ℝ`. -/
noncomputable def diophantineGradedPosSeries {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ)
    (w : μ → ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ ((diophantineGradedPosSet Φ w n).ncard : ℝ)

/-- Definitional unfolding of `LatticePolytope.diophantineGradedPosSeries`. -/
theorem diophantineGradedPosSeries_def {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ)
    (w : μ → ℕ) :
    diophantineGradedPosSeries Φ w =
      PowerSeries.mk fun n ↦ ((diophantineGradedPosSet Φ w n).ncard : ℝ) := by rfl

/-- Degree-$n$ coefficient of `diophantineGradedPosSeries Φ w`. -/
@[simp]
theorem coeff_diophantineGradedPosSeries {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ)
    (w : μ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (diophantineGradedPosSeries Φ w) =
      ((diophantineGradedPosSet Φ w n).ncard : ℝ) := by
  rw [diophantineGradedPosSeries_def, PowerSeries.coeff_mk]

end SeriesDefs

/-! ### 2. Multivariate variable-inversion equivalence and rational representative uniqueness -/

section MvInvX

private noncomputable def mvInvXPolyHom (μ K : Type*) [Field K] :
    MvPolynomial μ K →ₐ[K] FractionRing (MvPolynomial μ K) :=
  MvPolynomial.aeval fun j ↦
    (algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K)) (MvPolynomial.X j))⁻¹

private lemma mvInvXPolyHom_monomial_mul (μ K : Type*) [Field K] (d : μ →₀ ℕ) :
    mvInvXPolyHom μ K (MvPolynomial.monomial d 1) *
      algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K))
        (MvPolynomial.monomial d 1) = 1 := by
  classical
  let alg := algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K))
  refine Finsupp.induction d (by simp) fun j n f _ _ ih ↦ ?_
  have hX_ne : alg (MvPolynomial.X j) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero j)
  have hsplit : MvPolynomial.monomial (Finsupp.single j n + f) (1 : K) =
      MvPolynomial.X j ^ n * MvPolynomial.monomial f 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hsplit, map_mul, map_mul, map_pow, map_pow, mvInvXPolyHom, MvPolynomial.aeval_X]
  calc ((alg (MvPolynomial.X j))⁻¹ ^ n * mvInvXPolyHom μ K (MvPolynomial.monomial f 1)) *
        (alg (MvPolynomial.X j) ^ n * alg (MvPolynomial.monomial f 1))
      = ((alg (MvPolynomial.X j))⁻¹ * alg (MvPolynomial.X j)) ^ n *
          (mvInvXPolyHom μ K (MvPolynomial.monomial f 1) * alg (MvPolynomial.monomial f 1)) := by
        ring
    _ = 1 := by rw [inv_mul_cancel₀ hX_ne, one_pow, ih, mul_one]

private lemma mvInvXPolyHom_injective (μ K : Type*) [Field K] :
    Function.Injective (mvInvXPolyHom μ K) := by
  classical
  let alg := algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K))
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp; by_contra hp_ne
  let N : μ →₀ ℕ := p.support.sup id
  have hmul : mvInvXPolyHom μ K p * alg (MvPolynomial.monomial N 1) =
      alg (∑ d ∈ p.support, MvPolynomial.monomial (N - d) (p.coeff d)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hN : MvPolynomial.monomial N (1 : K) =
        MvPolynomial.monomial d 1 * MvPolynomial.monomial (N - d) 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (show d ≤ N from Finset.le_sup (f := id) hd)]
    have hC : mvInvXPolyHom μ K (MvPolynomial.C (p.coeff d)) =
        alg (MvPolynomial.C (p.coeff d)) := by
      rw [mvInvXPolyHom, MvPolynomial.aeval_C, MvPolynomial.C_eq_algebraMap]
      exact (IsScalarTower.algebraMap_apply K (MvPolynomial μ K) _ _).symm
    rw [← mul_one (p.coeff d), ← MvPolynomial.C_mul_monomial, ← MvPolynomial.C_mul_monomial, hN,
      map_mul, map_mul, map_mul, hC]
    calc (alg (MvPolynomial.C (p.coeff d)) * mvInvXPolyHom μ K (MvPolynomial.monomial d 1)) *
          (alg (MvPolynomial.monomial d 1) * alg (MvPolynomial.monomial (N - d) 1))
        = alg (MvPolynomial.C (p.coeff d)) *
            (mvInvXPolyHom μ K (MvPolynomial.monomial d 1) * alg (MvPolynomial.monomial d 1)) *
            alg (MvPolynomial.monomial (N - d) 1) := by ring
      _ = _ := by rw [mvInvXPolyHom_monomial_mul, mul_one]
  rw [hp, zero_mul] at hmul
  have hsum_zero : ∑ d ∈ p.support, MvPolynomial.monomial (N - d) (p.coeff d) = 0 :=
    IsFractionRing.injective (MvPolynomial μ K) (FractionRing (MvPolynomial μ K))
      (hmul.symm.trans (map_zero _).symm)
  obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hp_ne
  have hc₀ := congrArg (fun q : MvPolynomial μ K ↦ q.coeff (N - d₀)) hsum_zero
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum,
    Finset.sum_eq_single d₀] at hc₀
  · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc₀
    exact (MvPolynomial.mem_support_iff.mp hd₀) hc₀
  · intro d hd hne; rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hne
    ext j
    have hdj : d j ≤ N j := (Finset.le_sup (f := id) hd : d ≤ N) j
    have hd₀j : d₀ j ≤ N j := (Finset.le_sup (f := id) hd₀ : d₀ ≤ N) j
    have hsub := congrArg (fun f : μ →₀ ℕ ↦ f j) heq
    simp only [Finsupp.tsub_apply] at hsub
    omega
  · exact fun hnot ↦ absurd hd₀ hnot

private noncomputable def mvInvXEndHom (μ K : Type*) [Field K] :
    FractionRing (MvPolynomial μ K) →ₐ[K] FractionRing (MvPolynomial μ K) :=
  IsFractionRing.liftAlgHom (mvInvXPolyHom_injective μ K)

private lemma mvInvXEndHom_algebraMap (μ K : Type*) [Field K] (p : MvPolynomial μ K) :
    mvInvXEndHom μ K (algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K)) p) =
      mvInvXPolyHom μ K p :=
  IsFractionRing.lift_algebraMap (mvInvXPolyHom_injective μ K) p

private lemma mvInvXEndHom_comp_self (μ K : Type*) [Field K] :
    (mvInvXEndHom μ K).comp (mvInvXEndHom μ K) =
      AlgHom.id K (FractionRing (MvPolynomial μ K)) := by
  apply AlgHom.toRingHom_injective
  apply IsFractionRing.injective_comp_algebraMap (A := MvPolynomial μ K)
  let alg := IsScalarTower.toAlgHom K (MvPolynomial μ K) (FractionRing (MvPolynomial μ K))
  exact congrArg AlgHom.toRingHom (MvPolynomial.algHom_ext fun j ↦ by
    simp only [AlgHom.comp_apply, alg, IsScalarTower.toAlgHom_apply, mvInvXEndHom_algebraMap,
      mvInvXPolyHom, MvPolynomial.aeval_X, map_inv₀, inv_inv] :
    ((mvInvXEndHom μ K).comp (mvInvXEndHom μ K)).comp alg = alg)

/-- The $K$-algebra involution on `FractionRing (MvPolynomial μ K)` inverting every generator
`algebraMap _ _ (MvPolynomial.X j)`. -/
noncomputable def mvInvXAlgEquiv (μ K : Type*) [Field K] :
    FractionRing (MvPolynomial μ K) ≃ₐ[K] FractionRing (MvPolynomial μ K) :=
  AlgEquiv.ofAlgHom (mvInvXEndHom μ K) (mvInvXEndHom μ K)
    (mvInvXEndHom_comp_self μ K) (mvInvXEndHom_comp_self μ K)

/-- Image of `MvPolynomial.X j` under `LatticePolytope.mvInvXAlgEquiv`. -/
@[simp]
theorem mvInvXAlgEquiv_algebraMap_X (μ K : Type*) [Field K] (j : μ) :
    mvInvXAlgEquiv μ K
      (algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K)) (MvPolynomial.X j)) =
      (algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K)) (MvPolynomial.X j))⁻¹ := by
  change mvInvXEndHom μ K _ = _
  rw [mvInvXEndHom_algebraMap, mvInvXPolyHom, MvPolynomial.aeval_X]

/-- Action of `LatticePolytope.mvInvXAlgEquiv` on scalar polynomials `MvPolynomial.C c`. -/
@[simp]
theorem mvInvXAlgEquiv_algebraMap_C (μ K : Type*) [Field K] (c : K) :
    mvInvXAlgEquiv μ K
      (algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K)) (MvPolynomial.C c)) =
      algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K)) (MvPolynomial.C c) := by
  change mvInvXEndHom μ K _ = _
  rw [mvInvXEndHom_algebraMap, mvInvXPolyHom, MvPolynomial.aeval_C]; rfl

/-- `LatticePolytope.mvInvXAlgEquiv` is an involution. -/
@[simp]
theorem mvInvXAlgEquiv_apply_apply (μ K : Type*) [Field K]
    (f : FractionRing (MvPolynomial μ K)) :
    mvInvXAlgEquiv μ K (mvInvXAlgEquiv μ K f) = f :=
  DFunLike.congr_fun (mvInvXEndHom_comp_self μ K) f

/-- Symmetry of `LatticePolytope.mvInvXAlgEquiv` equals `mvInvXAlgEquiv` itself. -/
theorem mvInvXAlgEquiv_symm (μ K : Type*) [Field K] :
    (mvInvXAlgEquiv μ K).symm = mvInvXAlgEquiv μ K :=
  AlgEquiv.ext fun _ ↦ rfl

private lemma mvInvXAlgEquiv_algebraMap_monomial (μ K : Type*) [Field K] (d : μ →₀ ℕ) :
    mvInvXAlgEquiv μ K
      (algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K))
        (MvPolynomial.monomial d 1)) =
      (algebraMap (MvPolynomial μ K) (FractionRing (MvPolynomial μ K))
        (MvPolynomial.monomial d 1))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  change mvInvXEndHom μ K _ * _ = 1
  rw [mvInvXEndHom_algebraMap]; exact mvInvXPolyHom_monomial_mul μ K d

/-- Uniqueness of rational representatives in `FractionRing (MvPolynomial μ ℝ)` for a multivariate
formal power series `S`. -/
theorem fractionRing_eq_of_toMvPowerSeries_mul_eq {μ : Type*} {S : MvPowerSeries μ ℝ}
    {P₁ Q₁ P₂ Q₂ : MvPolynomial μ ℝ} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (h₁ : Q₁.toMvPowerSeries * S = P₁.toMvPowerSeries)
    (h₂ : Q₂.toMvPowerSeries * S = P₂.toMvPowerSeries) :
    algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) P₁ /
        algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) Q₁ =
      algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) P₂ /
        algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) Q₂ := by
  have hQ₁' : algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) Q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₁
  have hQ₂' : algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) Q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₂
  have hpoly : P₁ * Q₂ = P₂ * Q₁ := MvPolynomial.coe_injective μ ℝ <| by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← h₁, ← h₂]; ring
  rw [div_eq_div_iff hQ₁' hQ₂', ← map_mul, ← map_mul, hpoly]

end MvInvX

/-! ### 3. Stanley's multivariate linear Diophantine reciprocity theorem -/

section MultivariateReciprocity

private noncomputable def indMvSeries {μ : Type*} (S : Set (μ → ℕ)) : MvPowerSeries μ ℝ :=
  fun d ↦ @ite ℝ ((fun j ↦ d j) ∈ S) (Classical.dec _) 1 0

private lemma indMvSeries_apply {μ : Type*} (S : Set (μ → ℕ)) (d : μ →₀ ℕ) :
    MvPowerSeries.coeff d (indMvSeries S) =
      @ite ℝ ((fun j ↦ d j) ∈ S) (Classical.dec _) 1 0 := rfl

private lemma indMvSeries_eq_sum_of_partition {m : ℕ} {μ : Type*}
    {S : Set (μ → ℕ)} {C : Fin m → Set (μ → ℕ)}
    (hsub : ∀ k, C k ⊆ S) (hcov : ∀ α ∈ S, ∃! k, α ∈ C k) :
    indMvSeries S = ∑ k : Fin m, indMvSeries (C k) := by
  classical
  ext d; rw [map_sum, indMvSeries_apply]; simp_rw [indMvSeries_apply]
  by_cases hS : (fun j ↦ d j) ∈ S
  · obtain ⟨k₀, hk₀, huniq⟩ := hcov _ hS
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h, Finset.sum_eq_single k₀]
    · exact (ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h).symm
    · intro k _ hne; exact ite_eq_right_iff.mpr fun hk ↦ False.elim (hne (huniq k hk))
    · exact fun hm ↦ absurd (Finset.mem_univ k₀) hm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS, Finset.sum_eq_zero]
    exact fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦ False.elim (hS (hsub k hk))

private noncomputable def natMono {μ : Type*} [Fintype μ] (u : μ → ℕ) : MvPolynomial μ ℝ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) 1

private lemma natMono_zero {μ : Type*} [Fintype μ] : natMono (0 : μ → ℕ) = 1 := by
  have h0 : (Finsupp.equivFunOnFinite.symm (0 : μ → ℕ)) = 0 := by ext j; simp
  rw [natMono, h0, MvPolynomial.monomial_zero', map_one]

private lemma natMono_add {μ : Type*} [Fintype μ] (u₁ u₂ : μ → ℕ) :
    natMono (u₁ + u₂) = natMono u₁ * natMono u₂ := by
  have hfs : Finsupp.equivFunOnFinite.symm (u₁ + u₂) =
      Finsupp.equivFunOnFinite.symm u₁ + Finsupp.equivFunOnFinite.symm u₂ := by ext j; simp
  rw [natMono, natMono, natMono, hfs, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma constantCoeff_natMono_of_ne_zero {μ : Type*} [Fintype μ] {u : μ → ℕ}
    (hu : u ≠ 0) : MvPolynomial.constantCoeff (natMono u) = 0 := by
  classical
  rw [natMono, MvPolynomial.constantCoeff_monomial]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd (funext fun j ↦ by
    simpa using congrArg (fun f : μ →₀ ℕ ↦ f j) h0) hu

private lemma prod_one_sub_mul_indMvSeries_halfOpenIntCone {r : ℕ} {μ : Type*} [Fintype μ]
    {v : Fin r → (μ → ℕ)} (hlin : LinearIndependent ℝ (fun a (j : μ) ↦ (v a j : ℝ)))
    (T : Finset (Fin r)) :
    ((∏ a : Fin r, (1 - natMono (v a))).toMvPowerSeries) * indMvSeries (halfOpenIntCone v T) =
      (∑ β ∈ (finite_fundParallelepiped v T).toFinset, natMono β).toMvPowerSeries := by
  classical
  have hstep : ∀ A : Finset (Fin r),
      ((∏ a ∈ A, (1 - natMono (v a))).toMvPowerSeries) *
          indMvSeries (partialHalfOpenIntCone v T A) =
        indMvSeries (fundParallelepiped v T) := by
    intro A
    refine Finset.induction_on A (by simp [partialHalfOpenIntCone_empty]) fun a B ha ih ↦ ?_
    rw [Finset.prod_insert ha, MvPolynomial.coe_mul]
    suffices h1 : ((1 - natMono (v a)).toMvPowerSeries) *
        indMvSeries (partialHalfOpenIntCone v T (insert a B)) =
      indMvSeries (partialHalfOpenIntCone v T B) by
      rw [mul_assoc, mul_left_comm, h1, ih]
    ext d; let α : μ → ℕ := fun j ↦ d j; let u : μ →₀ ℕ := Finsupp.equivFunOnFinite.symm (v a)
    have hud : u ≤ d ↔ v a ≤ α :=
      ⟨fun h j ↦ by simpa [u, α] using h j, fun h j ↦ by simpa [u, α] using h j⟩
    have hcoe : (1 - natMono (v a)).toMvPowerSeries =
        (1 : MvPowerSeries μ ℝ) - MvPowerSeries.monomial u 1 := by
      change MvPolynomial.coeToMvPowerSeries.ringHom (1 - natMono (v a)) = _
      rw [map_sub, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply, natMono,
        MvPolynomial.coe_monomial]
    rw [hcoe, sub_mul, one_mul, map_sub]
    change MvPowerSeries.coeff d (indMvSeries (partialHalfOpenIntCone v T (insert a B))) -
        MvPowerSeries.coeff d (MvPowerSeries.monomial u 1 *
          indMvSeries (partialHalfOpenIntCone v T (insert a B))) =
      MvPowerSeries.coeff d (indMvSeries (partialHalfOpenIntCone v T B))
    rw [MvPowerSeries.coeff_monomial_mul, one_mul, indMvSeries_apply, indMvSeries_apply,
      indMvSeries_apply]
    have hsub_eq (hle : u ≤ d) : (fun j ↦ (d - u) j) + v a = α := by
      ext j; have hj : v a j ≤ d j := by simpa [u, α] using hud.mp hle j
      simp [u, α, Nat.sub_add_cancel hj]
    have hi1 (S : Set (μ → ℕ)) (γ : μ → ℕ) (hγ : γ ∈ S) :
        @ite ℝ (γ ∈ S) (Classical.dec _) 1 0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hγ h
    have hi0 (S : Set (μ → ℕ)) (γ : μ → ℕ) (hγ : γ ∉ S) :
        @ite ℝ (γ ∈ S) (Classical.dec _) 1 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hγ
    by_cases hB : α ∈ partialHalfOpenIntCone v T B
    · rw [hi1 _ α (partialHalfOpenIntCone_subset_insert v T B a hB), hi1 _ α hB]
      by_cases hle : u ≤ d
      · have hnot : (fun j ↦ (d - u) j) ∉ partialHalfOpenIntCone v T (insert a B) := fun hmem ↦
          ((partialHalfOpenIntCone_add_ray_iff hlin ha _).mp hmem).2 ((hsub_eq hle).symm ▸ hB)
        simp only [hle, ↓reduceIte, hi0 _ _ hnot, sub_zero]
      · simp only [hle, ↓reduceIte, sub_zero]
    · rw [hi0 _ α hB]; by_cases hins : α ∈ partialHalfOpenIntCone v T (insert a B)
      · have hle : u ≤ d := hud.mpr (le_of_mem_partialHalfOpenIntCone_diff ⟨hins, hB⟩)
        have hdiff : (fun j ↦ (d - u) j) + v a ∈
            partialHalfOpenIntCone v T (insert a B) \ partialHalfOpenIntCone v T B := by
          rw [hsub_eq hle]; exact ⟨hins, hB⟩
        have hmem := (partialHalfOpenIntCone_add_ray_iff hlin ha (fun j ↦ (d - u) j)).mpr hdiff
        rw [hi1 _ α hins, hi1 _ _ hmem]; simp only [hle, ↓reduceIte, sub_self]
      · rw [hi0 _ α hins]; by_cases hle : u ≤ d
        · have hnot : (fun j ↦ (d - u) j) ∉ partialHalfOpenIntCone v T (insert a B) := fun hmem ↦
            hins (hsub_eq hle ▸ ((partialHalfOpenIntCone_add_ray_iff hlin ha _).mp hmem).1)
          simp only [hle, ↓reduceIte, hi0 _ _ hnot, sub_zero]
        · simp only [hle, ↓reduceIte, sub_zero]
  rw [← partialHalfOpenIntCone_univ v T, hstep Finset.univ]; ext d; rw [indMvSeries_apply]
  change @ite ℝ ((fun j ↦ d j) ∈ fundParallelepiped v T) (Classical.dec _) 1 0 =
    (∑ β ∈ (finite_fundParallelepiped v T).toFinset, natMono β).coeff d
  rw [MvPolynomial.coeff_sum]
  simp only [natMono, MvPolynomial.coeff_monomial, Equiv.symm_apply_eq, Finset.sum_ite_eq',
    Set.Finite.mem_toFinset]
  rw [show (fun j ↦ d j) = Finsupp.equivFunOnFinite d from rfl]

private lemma sum_fundParallelepiped_compl_bij {r : ℕ} {μ : Type*} [Finite μ] {M : Type*}
    [AddCommMonoid M] (v : Fin r → (μ → ℕ)) (T : Finset (Fin r)) (f g : (μ → ℕ) → M)
    (hfg : ∀ β ∈ fundParallelepiped v T, f β = g (fun j ↦ (∑ a, v a j) - β j)) :
    ∑ β ∈ (finite_fundParallelepiped v T).toFinset, f β =
      ∑ γ ∈ (finite_fundParallelepiped v Tᶜ).toFinset, g γ := by
  classical
  refine Finset.sum_bij (fun β _ j ↦ (∑ a, v a j) - β j)
    (fun β hβ ↦ (finite_fundParallelepiped v Tᶜ).mem_toFinset.mpr
      (sub_mem_fundParallelepiped_compl ((finite_fundParallelepiped v T).mem_toFinset.mp hβ)))
    (fun β₁ hβ₁ β₂ hβ₂ heq ↦ funext fun j ↦ by
      have h₁ := fundParallelepiped_le_sum ((finite_fundParallelepiped v T).mem_toFinset.mp hβ₁) j
      have h₂ := fundParallelepiped_le_sum ((finite_fundParallelepiped v T).mem_toFinset.mp hβ₂) j
      have hj := congrArg (· j) heq; dsimp only at hj; omega)
    (fun γ hγ ↦ let hγ' := (finite_fundParallelepiped v Tᶜ).mem_toFinset.mp hγ
      ⟨fun j ↦ (∑ a, v a j) - γ j, (finite_fundParallelepiped v T).mem_toFinset.mpr
        (by simpa [compl_compl] using sub_mem_fundParallelepiped_compl hγ'),
        funext fun j ↦ by have hle := fundParallelepiped_le_sum hγ' j; dsimp only; omega⟩)
    (fun β hβ ↦ hfg β ((finite_fundParallelepiped v T).mem_toFinset.mp hβ))

private lemma mvInvX_cone_ratio {r : ℕ} {μ : Type*} [Fintype μ]
    {v : Fin r → (μ → ℕ)} (T : Finset (Fin r)) :
    let D : MvPolynomial μ ℝ := ∏ a : Fin r, (1 - natMono (v a))
    let P_T : MvPolynomial μ ℝ := ∑ β ∈ (finite_fundParallelepiped v T).toFinset, natMono β
    let P_Tc : MvPolynomial μ ℝ := ∑ γ ∈ (finite_fundParallelepiped v Tᶜ).toFinset, natMono γ
    algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) P_Tc /
        algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) D =
      (-1 : FractionRing (MvPolynomial μ ℝ)) ^ r *
        mvInvXAlgEquiv μ ℝ
          (algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) P_T /
            algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) D) := by
  classical
  intro D P_T P_Tc
  let alg := algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ))
  have hmono_ne (u : μ → ℕ) : alg (natMono u) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by simp [natMono])
  have hmono_inv (u : μ → ℕ) : mvInvXAlgEquiv μ ℝ (alg (natMono u)) = (alg (natMono u))⁻¹ :=
    mvInvXAlgEquiv_algebraMap_monomial μ ℝ _
  let V : μ → ℕ := fun j ↦ ∑ a : Fin r, v a j
  have hprod_mono : ∏ a : Fin r, alg (natMono (v a)) = alg (natMono V) := by
    rw [← map_prod]; congr 1; rw [show V = ∑ a : Fin r, v a by ext j; simp [V]]
    refine Finset.induction_on Finset.univ (by simp [natMono_zero]) fun a s ha ih ↦ ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha, natMono_add, ih]
  have hInv_D : mvInvXAlgEquiv μ ℝ (alg D) =
      (-1 : FractionRing (MvPolynomial μ ℝ)) ^ r * (alg (natMono V))⁻¹ * alg D := by
    have hfac (a : Fin r) : mvInvXAlgEquiv μ ℝ (alg (1 - natMono (v a))) =
        (-1 : FractionRing (MvPolynomial μ ℝ)) * (alg (natMono (v a)))⁻¹ *
          alg (1 - natMono (v a)) := by
      rw [map_sub, map_one, map_sub, map_one, hmono_inv]
      have hne := hmono_ne (v a); field_simp; ring
    simp only [D, map_prod, hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [mul_assoc, mul_assoc, Finset.prod_inv_distrib, hprod_mono, ← mul_assoc]
  have hInv_P : alg (natMono V) * mvInvXAlgEquiv μ ℝ (alg P_T) = alg P_Tc := by
    simp only [P_T, P_Tc, map_sum, Finset.mul_sum, hmono_inv]
    refine sum_fundParallelepiped_compl_bij v T _ _ fun β hβ ↦ ?_
    have hadd : (fun j ↦ V j - β j) + β = V := funext fun j ↦
      Nat.sub_add_cancel (fundParallelepiped_le_sum hβ j)
    have hmul_V : alg (natMono V) = alg (natMono (fun j ↦ V j - β j)) * alg (natMono β) := by
      conv_lhs => rw [← hadd, natMono_add, map_mul]
    rw [hmul_V, mul_assoc, mul_inv_cancel₀ (hmono_ne β), mul_one]
  have hsign_ne : (-1 : FractionRing (MvPolynomial μ ℝ)) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [map_div₀, hInv_D, ← mul_div_mul_left (mvInvXAlgEquiv μ ℝ (alg P_T)) _ (hmono_ne V), hInv_P,
    show alg (natMono V) * ((-1) ^ r * (alg (natMono V))⁻¹ * alg D) =
      (-1) ^ r * (alg (natMono V) * (alg (natMono V))⁻¹) * alg D by ring,
    mul_inv_cancel₀ (hmono_ne V), mul_one, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hsign_ne]

private lemma clear_denom_div_sum {m : ℕ} {A F : Type*} [CommRing A] [Field F] (alg : A →+* F)
    (D G : Fin m → A) (hD : ∀ k, alg (D k) ≠ 0) :
    alg (∑ k : Fin m, (∏ l ∈ Finset.univ.erase k, D l) * G k) / alg (∏ k : Fin m, D k) =
      ∑ k : Fin m, alg (G k) / alg (D k) := by
  rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hQ : alg (∏ k : Fin m, D k) = alg (∏ l ∈ Finset.univ.erase k, D l) * alg (D k) := by
    rw [← map_mul]; congr 1
    exact (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ k)).symm.trans (mul_comm _ _)
  have he : alg (∏ l ∈ Finset.univ.erase k, D l) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun l _ ↦ hD l
  rw [← div_eq_mul_inv, map_mul, hQ, mul_div_mul_left _ _ he]

/-- **Stanley's linear Diophantine reciprocity theorem (multivariate)**: for a full-row-rank
integer matrix $\Phi \in \mathbb{Z}^{\rho \times \mu}$ admitting at least one strictly positive
integer solution, both $F_{\ge 0}(\Phi; X)$ and $F_{> 0}(\Phi; X)$ are multivariate rational
functions with a common denominator $Q$ ($Q(0) = 1$) satisfying
$P_{> 0}(X) / Q(X) = (-1)^{|\mu| - |\rho|} (P_{\ge 0}/Q)(X^{-1})$. -/
theorem stanley_diophantine_reciprocity_mv {ρ μ : Type*} [Fintype ρ] [Fintype μ]
    (Φ : Matrix ρ μ ℤ) (hrank : (Φ.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ρ)
    (hpos : (diophantinePosSet Φ).Nonempty) :
    ∃ P_n P_pos Q : MvPolynomial μ ℝ,
      MvPolynomial.constantCoeff Q = 1 ∧
      Q.toMvPowerSeries * diophantineNSeries Φ = P_n.toMvPowerSeries ∧
      Q.toMvPowerSeries * diophantinePosSeries Φ = P_pos.toMvPowerSeries ∧
      algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) P_pos /
          algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) Q =
        (-1 : FractionRing (MvPolynomial μ ℝ)) ^ (Fintype.card μ - Fintype.card ρ) *
          mvInvXAlgEquiv μ ℝ
            (algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) P_n /
              algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ)) Q) := by
  classical
  by_cases hEmpty : IsEmpty μ
  · refine ⟨1, 1, 1, by simp, ?_, ?_, ?_⟩
    · ext d; obtain rfl := Subsingleton.elim d 0
      rw [MvPolynomial.coe_one, one_mul, coeff_diophantineNSeries_of_mem
        (mem_diophantineNSet_iff.mpr (by ext i; simp [Matrix.mulVec, dotProduct])),
        MvPowerSeries.coeff_one]; simp
    · ext d; obtain rfl := Subsingleton.elim d 0
      rw [MvPolynomial.coe_one, one_mul, coeff_diophantinePosSeries_of_mem
        (mem_diophantinePosSet_iff.mpr ⟨fun j ↦ IsEmpty.elim hEmpty j,
          by ext i; simp [Matrix.mulVec, dotProduct]⟩), MvPowerSeries.coeff_one]; simp
    · rw [Fintype.card_eq_zero, Nat.zero_sub, pow_zero, one_mul, map_one, div_one, map_one]
  · have : Nonempty μ := not_isEmpty_iff.mp hEmpty
    obtain ⟨m, r, v, S, _, hr, hv, hv_lin, hN_sub, hN_cov, hPos_sub, hPos_cov⟩ :=
      exists_diophantine_cone_decomp Φ hrank hpos
    let D : Fin m → MvPolynomial μ ℝ := fun k ↦ ∏ a : Fin r, (1 - natMono (v k a))
    let P_n_k : Fin m → MvPolynomial μ ℝ := fun k ↦
      ∑ β ∈ (finite_fundParallelepiped (v k) (S k)).toFinset, natMono β
    let P_pos_k : Fin m → MvPolynomial μ ℝ := fun k ↦
      ∑ γ ∈ (finite_fundParallelepiped (v k) (S k)ᶜ).toFinset, natMono γ
    let Q : MvPolynomial μ ℝ := ∏ k : Fin m, D k
    let P_n : MvPolynomial μ ℝ := ∑ k : Fin m, (∏ l ∈ Finset.univ.erase k, D l) * P_n_k k
    let P_pos : MvPolynomial μ ℝ := ∑ k : Fin m, (∏ l ∈ Finset.univ.erase k, D l) * P_pos_k k
    have hD_const (k : Fin m) : MvPolynomial.constantCoeff (D k) = 1 := by
      simp only [D, map_prod, map_sub, map_one]
      exact Finset.prod_eq_one fun a _ ↦ by
        rw [constantCoeff_natMono_of_ne_zero (hv k a).2, sub_zero]
    have hmul_part {S₀ : Set (μ → ℕ)} {T : Fin m → Finset (Fin r)}
        (hsub : ∀ k, halfOpenIntCone (v k) (T k) ⊆ S₀)
        (hcov : ∀ α ∈ S₀, ∃! k, α ∈ halfOpenIntCone (v k) (T k)) :
        Q.toMvPowerSeries * indMvSeries S₀ =
          (∑ k : Fin m, (∏ l ∈ Finset.univ.erase k, D l) *
            ∑ β ∈ (finite_fundParallelepiped (v k) (T k)).toFinset, natMono β).toMvPowerSeries := by
      rw [indMvSeries_eq_sum_of_partition hsub hcov, Finset.mul_sum]
      change _ = MvPolynomial.coeToMvPowerSeries.ringHom _; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hQ_split : Q = (∏ l ∈ Finset.univ.erase k, D l) * D k :=
        (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ k)).symm.trans (mul_comm _ _)
      change MvPolynomial.coeToMvPowerSeries.ringHom Q *
          indMvSeries (halfOpenIntCone (v k) (T k)) =
        MvPolynomial.coeToMvPowerSeries.ringHom (_ * _)
      rw [hQ_split, map_mul, map_mul, mul_assoc]
      exact congrArg _ (prod_one_sub_mul_indMvSeries_halfOpenIntCone (hv_lin k) (T k))
    let alg := algebraMap (MvPolynomial μ ℝ) (FractionRing (MvPolynomial μ ℝ))
    have hD_ne (k : Fin m) : alg (D k) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ by
        have := hD_const k; simp [h0] at this
    refine ⟨P_n, P_pos, Q,
      by simp only [Q, map_prod]; exact Finset.prod_eq_one fun k _ ↦ hD_const k,
      hmul_part hN_sub hN_cov, hmul_part hPos_sub hPos_cov, ?_⟩
    rw [clear_denom_div_sum alg D P_pos_k hD_ne, clear_denom_div_sum alg D P_n_k hD_ne,
      map_sum, Finset.mul_sum, ← hr]
    exact Finset.sum_congr rfl fun k _ ↦ mvInvX_cone_ratio (S k)

end MultivariateReciprocity

/-! ### 4. Weighted univariate graded specialization and minimal positive shift -/

section GradedReciprocity

private noncomputable def gradedSetSeries {μ : Type*} [Fintype μ]
    (C : Set (μ → ℕ)) (w : μ → ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ ({α ∈ C | ∑ j, w j * α j = n}.ncard : ℝ)

private lemma finite_gradedSlice_halfOpenIntCone {r : ℕ} {μ : Type*} [Fintype μ]
    {v : Fin r → (μ → ℕ)} {w : μ → ℕ} (hwv : ∀ a, 0 < ∑ j, w j * v a j)
    (T : Finset (Fin r)) (n : ℕ) :
    {α ∈ halfOpenIntCone v T | ∑ j, w j * α j = n}.Finite := by
  classical
  have hsub : {α ∈ halfOpenIntCone v T | ∑ j, w j * α j = n} ⊆
      (fun p : (μ → ℕ) × (Fin r → ℕ) ↦ p.1 + ∑ a, p.2 a • v a) ''
        (fundParallelepiped v T ×ˢ ↑(Fintype.piFinset fun _ : Fin r ↦ Finset.Iic n)) := by
    rintro α ⟨hα, hdeg⟩
    obtain ⟨β, hβ, m, rfl⟩ := (mem_halfOpenIntCone_iff_exists_fundParallelepiped T α).mp hα
    refine ⟨(β, m), ⟨hβ, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun a ↦ ?_)⟩, rfl⟩
    have h1 : m a * (∑ j, w j * v a j) ≤
        ∑ a' : Fin r, m a' * ∑ j, w j * v a' j :=
      Finset.single_le_sum (f := fun a' : Fin r ↦ m a' * ∑ j, w j * v a' j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    have h2 : ∑ a', m a' * ∑ j, w j * v a' j = ∑ j, w j * (∑ a', m a' • v a') j := by
      simp_rw [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ ↦ by ring
    have h3 : ∑ j, w j * (∑ a', m a' • v a') j ≤ ∑ j, w j * (β + ∑ a', m a' • v a') j :=
      Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have h4 : m a ≤ m a * ∑ j, w j * v a j := Nat.le_mul_of_pos_right _ (hwv a)
    rw [Finset.mem_Iic]; dsimp only at *; omega
  exact ((finite_fundParallelepiped v T).prod
    (Fintype.piFinset fun _ : Fin r ↦ Finset.Iic n).finite_toSet).image _ |>.subset hsub

private lemma gradedSetSeries_eq_sum_of_partition {m : ℕ} {μ : Type*} [Fintype μ]
    {S : Set (μ → ℕ)} {C : Fin m → Set (μ → ℕ)} {w : μ → ℕ}
    (hsub : ∀ k, C k ⊆ S) (hcov : ∀ α ∈ S, ∃! k, α ∈ C k)
    (hfin : ∀ k n, {α ∈ C k | ∑ j, w j * α j = n}.Finite) :
    gradedSetSeries S w = ∑ k : Fin m, gradedSetSeries (C k) w := by
  classical
  ext n; rw [map_sum]; simp only [gradedSetSeries, PowerSeries.coeff_mk]
  have hunion : {α ∈ S | ∑ j, w j * α j = n} =
      ↑(Finset.univ.biUnion fun k : Fin m ↦ (hfin k n).toFinset) := by
    ext α; simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
      Set.Finite.mem_toFinset]
    exact ⟨fun ⟨hα, hn⟩ ↦ let ⟨k, hk, _⟩ := hcov α hα; ⟨k, Finset.mem_univ k, hk, hn⟩,
      fun ⟨k, _, hk, hn⟩ ↦ ⟨hsub k hk, hn⟩⟩
  have hdisj : Pairwise fun k l : Fin m ↦
      Disjoint (hfin k n).toFinset (hfin l n).toFinset := by
    intro k l hkl; rw [Finset.disjoint_left]; intro α hk hl
    rw [Set.Finite.mem_toFinset] at hk hl
    exact hkl ((hcov α (hsub k hk.1)).unique hk.1 hl.1)
  rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion fun k _ l _ hne ↦ hdisj hne, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma prod_one_sub_mul_gradedSetSeries_halfOpenIntCone {r : ℕ} {μ : Type*} [Fintype μ]
    {v : Fin r → (μ → ℕ)} (hlin : LinearIndependent ℝ (fun a (j : μ) ↦ (v a j : ℝ)))
    {w : μ → ℕ} (hwv : ∀ a, 0 < ∑ j, w j * v a j) (T : Finset (Fin r)) :
    ((∏ a : Fin r, (1 - Polynomial.X ^ (∑ j, w j * v a j)) : ℝ[X]) : PowerSeries ℝ) *
        gradedSetSeries (halfOpenIntCone v T) w =
      ((∑ β ∈ (finite_fundParallelepiped v T).toFinset,
        Polynomial.X ^ (∑ j, w j * β j) : ℝ[X]) : PowerSeries ℝ) := by
  classical
  let deg : (μ → ℕ) → ℕ := fun α ↦ ∑ j, w j * α j
  have hdeg_add (α γ : μ → ℕ) : deg (α + γ) = deg α + deg γ := by
    simp [deg, mul_add, Finset.sum_add_distrib]
  have hfin_int := finite_gradedSlice_halfOpenIntCone hwv T
  have hfin_part (A : Finset (Fin r)) (n : ℕ) :
      {α ∈ partialHalfOpenIntCone v T A | deg α = n}.Finite :=
    (hfin_int n).subset fun α ⟨hα, hdeg⟩ ↦
      let ⟨β, hβ, m, _, hα'⟩ := mem_partialHalfOpenIntCone_iff.mp hα
      ⟨(mem_halfOpenIntCone_iff_exists_fundParallelepiped T α).mpr ⟨β, hβ, m, hα'⟩, hdeg⟩
  have hstep : ∀ A : Finset (Fin r),
      ((∏ a ∈ A, (1 - Polynomial.X ^ deg (v a)) : ℝ[X]) : PowerSeries ℝ) *
          gradedSetSeries (partialHalfOpenIntCone v T A) w =
        gradedSetSeries (fundParallelepiped v T) w := by
    intro A
    refine Finset.induction_on A (by simp [partialHalfOpenIntCone_empty]) fun a B ha ih ↦ ?_
    rw [Finset.prod_insert ha, Polynomial.coe_mul]
    suffices h1 : ((1 - Polynomial.X ^ deg (v a) : ℝ[X]) : PowerSeries ℝ) *
        gradedSetSeries (partialHalfOpenIntCone v T (insert a B)) w =
      gradedSetSeries (partialHalfOpenIntCone v T B) w by rw [mul_assoc, mul_left_comm, h1, ih]
    ext n
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, sub_mul,
      one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp only [gradedSetSeries, PowerSeries.coeff_mk]
    let S₁ : Set (μ → ℕ) := {α ∈ partialHalfOpenIntCone v T B | deg α = n}
    let S₂ : Set (μ → ℕ) :=
      {α ∈ partialHalfOpenIntCone v T (insert a B) \ partialHalfOpenIntCone v T B | deg α = n}
    have hunion : {α ∈ partialHalfOpenIntCone v T (insert a B) | deg α = n} = S₁ ∪ S₂ := by
      ext α; refine ⟨fun ⟨hins, hn⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hB : α ∈ partialHalfOpenIntCone v T B
        · exact Or.inl ⟨hB, hn⟩
        · exact Or.inr ⟨⟨hins, hB⟩, hn⟩
      · rcases h with ⟨hB, hn⟩ | ⟨⟨hins, _⟩, hn⟩
        · exact ⟨partialHalfOpenIntCone_subset_insert v T B a hB, hn⟩
        · exact ⟨hins, hn⟩
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.1.2 h₁.1
    have hncard_S₂ : S₂.ncard =
        if deg (v a) ≤ n
        then {γ ∈ partialHalfOpenIntCone v T (insert a B) | deg γ = n - deg (v a)}.ncard
        else 0 := by
      split_ifs with hle
      · have hbij : Set.BijOn (fun γ ↦ γ + v a)
            {γ ∈ partialHalfOpenIntCone v T (insert a B) | deg γ = n - deg (v a)} S₂ := by
          refine ⟨fun γ ⟨hγ, hdeg⟩ ↦ ⟨(partialHalfOpenIntCone_add_ray_iff hlin ha γ).mp hγ,
              by rw [hdeg_add, hdeg, Nat.sub_add_cancel hle]⟩,
            fun _ _ _ _ h ↦ add_right_cancel h, fun α ⟨hdiff, hdeg⟩ ↦ ?_⟩
          let γ : μ → ℕ := fun j ↦ α j - v a j
          have hγ_add : γ + v a = α := funext fun j ↦
            Nat.sub_add_cancel (le_of_mem_partialHalfOpenIntCone_diff hdiff j)
          refine ⟨γ, ⟨(partialHalfOpenIntCone_add_ray_iff hlin ha γ).mpr
            (hγ_add.symm ▸ hdiff), ?_⟩, hγ_add⟩
          have hadd : deg γ + deg (v a) = n := by rw [← hdeg_add, hγ_add, hdeg]
          omega
        exact hbij.ncard_eq.symm
      · have hS₂_empty : S₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun α ⟨hdiff, hdeg⟩ ↦ by
          have hvle : deg (v a) ≤ deg α :=
            Finset.sum_le_sum fun j _ ↦
              Nat.mul_le_mul_left _ (le_of_mem_partialHalfOpenIntCone_diff hdiff j)
          omega
        simp [hS₂_empty]
    have hsum_card :
        ({α ∈ partialHalfOpenIntCone v T (insert a B) | deg α = n} : Set (μ → ℕ)).ncard =
          S₁.ncard + S₂.ncard :=
      hunion ▸ Set.ncard_union_eq hdisj (hfin_part B n)
        ((hfin_part (insert a B) n).subset fun _ ⟨⟨h, _⟩, hn⟩ ↦ ⟨h, hn⟩)
    have hcast :
        ({α ∈ partialHalfOpenIntCone v T (insert a B) | deg α = n}.ncard : ℝ) =
          (S₁.ncard : ℝ) + (S₂.ncard : ℝ) := by exact_mod_cast hsum_card
    have hS2R : (S₂.ncard : ℝ) = if deg (v a) ≤ n then
        ({γ ∈ partialHalfOpenIntCone v T (insert a B) |
          deg γ = n - deg (v a)}.ncard : ℝ) else 0 := by
      rw [hncard_S₂]; split_ifs <;> simp
    change ({α ∈ partialHalfOpenIntCone v T (insert a B) | deg α = n}.ncard : ℝ) -
        (if deg (v a) ≤ n then
          ({γ ∈ partialHalfOpenIntCone v T (insert a B) | deg γ = n - deg (v a)}.ncard : ℝ)
        else 0) =
      (S₁.ncard : ℝ)
    linarith
  rw [← partialHalfOpenIntCone_univ v T, hstep Finset.univ]
  ext n; rw [gradedSetSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  change _ = (Polynomial.lcoeff ℝ n) _; rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  have hset : {β ∈ fundParallelepiped v T | deg β = n} =
      ↑((finite_fundParallelepiped v T).toFinset.filter fun β ↦ deg β = n) := by ext β; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by
    dsimp only [deg] at *
    by_cases h : (∑ j, w j * β j) = n
    · simp [h]
    · simp [h, mt Eq.symm h]

private lemma ratFunc_invX_cone_ratio {r : ℕ} {μ : Type*} [Fintype μ]
    {v : Fin r → (μ → ℕ)} {w : μ → ℕ} (T : Finset (Fin r)) :
    let D : ℝ[X] := ∏ a : Fin r, (1 - Polynomial.X ^ (∑ j, w j * v a j))
    let P_T : ℝ[X] :=
      ∑ β ∈ (finite_fundParallelepiped v T).toFinset, Polynomial.X ^ (∑ j, w j * β j)
    let P_Tc : ℝ[X] :=
      ∑ γ ∈ (finite_fundParallelepiped v Tᶜ).toFinset, Polynomial.X ^ (∑ j, w j * γ j)
    algebraMap ℝ[X] (RatFunc ℝ) P_Tc / algebraMap ℝ[X] (RatFunc ℝ) D =
      (-1 : RatFunc ℝ) ^ r *
        RatFunc.invXAlgEquiv ℝ
          (algebraMap ℝ[X] (RatFunc ℝ) P_T / algebraMap ℝ[X] (RatFunc ℝ) D) := by
  classical
  intro D P_T P_Tc
  let alg := algebraMap ℝ[X] (RatFunc ℝ)
  let V : μ → ℕ := fun j ↦ ∑ a : Fin r, v a j
  let deg : (μ → ℕ) → ℕ := fun α ↦ ∑ j, w j * α j
  have hX_inv (k : ℕ) : RatFunc.invXAlgEquiv ℝ (alg (Polynomial.X ^ k)) = (RatFunc.X ^ k)⁻¹ := by
    rw [map_pow, RatFunc.algebraMap_X, map_pow, RatFunc.invXAlgEquiv_X, inv_pow]
  have hW_sum : deg V = ∑ a : Fin r, deg (v a) := by
    simp only [deg, V, Finset.mul_sum]; exact Finset.sum_comm
  have hpow_prod : ∏ a : Fin r, (RatFunc.X : RatFunc ℝ) ^ deg (v a) = RatFunc.X ^ deg V := by
    rw [hW_sum]
    refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
  have hX_ne (k : ℕ) : (RatFunc.X : RatFunc ℝ) ^ k ≠ 0 := pow_ne_zero k RatFunc.X_ne_zero
  have hInv_D : RatFunc.invXAlgEquiv ℝ (alg D) =
      (-1 : RatFunc ℝ) ^ r * (RatFunc.X ^ deg V)⁻¹ * alg D := by
    have hfac (a : Fin r) :
        RatFunc.invXAlgEquiv ℝ (alg (1 - Polynomial.X ^ deg (v a) : ℝ[X])) =
          (-1 : RatFunc ℝ) * (RatFunc.X ^ deg (v a))⁻¹ *
            alg (1 - Polynomial.X ^ deg (v a) : ℝ[X]) := by
      have halg : alg (1 - Polynomial.X ^ deg (v a) : ℝ[X]) =
          1 - (RatFunc.X : RatFunc ℝ) ^ deg (v a) := by
        dsimp only [alg]; rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X]
      rw [halg, map_sub, map_one, map_pow, RatFunc.invXAlgEquiv_X, inv_pow]
      have hne := hX_ne (deg (v a)); field_simp; ring
    have hprod_eq :
        (∏ a : Fin r, RatFunc.invXAlgEquiv ℝ (alg (1 - Polynomial.X ^ deg (v a) : ℝ[X]))) =
          (-1 : RatFunc ℝ) ^ r * (RatFunc.X ^ deg V)⁻¹ * alg D := by
      rw [Finset.prod_congr rfl fun a _ ↦ hfac a, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_inv_distrib, hpow_prod, ← map_prod]
    dsimp only [D]
    change RatFunc.invXAlgEquiv ℝ (alg (∏ a : Fin r, (1 - Polynomial.X ^ deg (v a) : ℝ[X]))) = _
    conv_lhs => rw [map_prod, map_prod]
    exact hprod_eq
  have hInv_P : (RatFunc.X : RatFunc ℝ) ^ deg V * RatFunc.invXAlgEquiv ℝ (alg P_T) = alg P_Tc := by
    simp only [P_T, P_Tc, map_sum, Finset.mul_sum, hX_inv]
    refine sum_fundParallelepiped_compl_bij v T _ _ fun β hβ ↦ ?_
    have hdeg_add : deg (fun j ↦ V j - β j) + deg β = deg V := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle := fundParallelepiped_le_sum hβ j
      dsimp [V]; rw [← mul_add, Nat.sub_add_cancel hle]
    rw [← hdeg_add, pow_add, mul_assoc, mul_inv_cancel₀ (hX_ne (deg β)), mul_one,
      map_pow, RatFunc.algebraMap_X]
  have hsign_ne : (-1 : RatFunc ℝ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [map_div₀, hInv_D, ← mul_div_mul_left (RatFunc.invXAlgEquiv ℝ (alg P_T)) _ (hX_ne (deg V)),
    hInv_P, show (RatFunc.X : RatFunc ℝ) ^ deg V * ((-1) ^ r * (RatFunc.X ^ deg V)⁻¹ * alg D) =
      (-1) ^ r * (RatFunc.X ^ deg V * (RatFunc.X ^ deg V)⁻¹) * alg D by ring,
    mul_inv_cancel₀ (hX_ne (deg V)), mul_one, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hsign_ne]

/-- **Stanley's linear Diophantine reciprocity theorem (weighted graded specialization)**:
under positive grading `w` on $\mathcal{S}_{\ge 0}(\Phi)$, both univariate generating series
$G_{\ge 0}(\Phi, w; t)$ and $G_{> 0}(\Phi, w; t)$ are rational functions with a common
denominator $Q$ ($Q(0) = 1$) satisfying
$P_{> 0}(t) / Q(t) = (-1)^{|\mu| - |\rho|} (P_{\ge 0}/Q)(t^{-1})$. -/
theorem stanley_diophantine_reciprocity_graded {ρ μ : Type*} [Fintype ρ] [Fintype μ]
    (Φ : Matrix ρ μ ℤ) (hrank : (Φ.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ρ)
    (hpos : (diophantinePosSet Φ).Nonempty) (w : μ → ℕ)
    (hw : ∀ α ∈ diophantineNSet Φ, ∑ j, w j * α j = 0 → α = 0) :
    ∃ P_n P_pos Q : ℝ[X],
      Q.eval 0 = 1 ∧
      (Q : PowerSeries ℝ) * diophantineGradedNSeries Φ w = (P_n : PowerSeries ℝ) ∧
      (Q : PowerSeries ℝ) * diophantineGradedPosSeries Φ w = (P_pos : PowerSeries ℝ) ∧
      algebraMap ℝ[X] (RatFunc ℝ) P_pos / algebraMap ℝ[X] (RatFunc ℝ) Q =
        (-1 : RatFunc ℝ) ^ (Fintype.card μ - Fintype.card ρ) *
          RatFunc.invXAlgEquiv ℝ
            (algebraMap ℝ[X] (RatFunc ℝ) P_n / algebraMap ℝ[X] (RatFunc ℝ) Q) := by
  classical
  by_cases hEmpty : IsEmpty μ
  · refine ⟨1, 1, 1, by simp, ?_, ?_, ?_⟩
    · ext n; rcases n with _ | n
      · have hs : diophantineGradedNSet Φ w 0 = {0} := Set.eq_singleton_iff_unique_mem.mpr
          ⟨⟨mem_diophantineNSet_iff.mpr (by ext i; simp [Matrix.mulVec, dotProduct]), by simp⟩,
           fun _ _ ↦ Subsingleton.elim _ _⟩
        simp [hs]
      · have hs : diophantineGradedNSet Φ w (n + 1) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun α h ↦ by have := h.2; simp at this
        simp [hs]
    · ext n; rcases n with _ | n
      · have hs : diophantineGradedPosSet Φ w 0 = {0} := Set.eq_singleton_iff_unique_mem.mpr
          ⟨⟨mem_diophantinePosSet_iff.mpr ⟨fun j ↦ IsEmpty.elim hEmpty j,
              by ext i; simp [Matrix.mulVec, dotProduct]⟩, by simp⟩,
           fun _ _ ↦ Subsingleton.elim _ _⟩
        simp [hs]
      · have hs : diophantineGradedPosSet Φ w (n + 1) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun α h ↦ by have := h.2; simp at this
        simp [hs]
    · rw [Fintype.card_eq_zero, Nat.zero_sub, pow_zero, one_mul, map_one, div_one, map_one]
  · have : Nonempty μ := not_isEmpty_iff.mp hEmpty
    obtain ⟨m, r, v, S, _, hr, hv, hv_lin, hN_sub, hN_cov, hPos_sub, hPos_cov⟩ :=
      exists_diophantine_cone_decomp Φ hrank hpos
    have hwv (k : Fin m) (a : Fin r) : 0 < ∑ j, w j * v k a j :=
      Nat.pos_of_ne_zero fun h0 ↦ (hv k a).2 (hw (v k a) (hv k a).1 h0)
    let D : Fin m → ℝ[X] := fun k ↦ ∏ a : Fin r, (1 - Polynomial.X ^ (∑ j, w j * v k a j))
    let P_n_k : Fin m → ℝ[X] := fun k ↦
      ∑ β ∈ (finite_fundParallelepiped (v k) (S k)).toFinset, Polynomial.X ^ (∑ j, w j * β j)
    let P_pos_k : Fin m → ℝ[X] := fun k ↦
      ∑ γ ∈ (finite_fundParallelepiped (v k) (S k)ᶜ).toFinset, Polynomial.X ^ (∑ j, w j * γ j)
    let Q : ℝ[X] := ∏ k : Fin m, D k
    let P_n : ℝ[X] := ∑ k : Fin m, (∏ l ∈ Finset.univ.erase k, D l) * P_n_k k
    let P_pos : ℝ[X] := ∑ k : Fin m, (∏ l ∈ Finset.univ.erase k, D l) * P_pos_k k
    have hD_eval (k : Fin m) : (D k).eval 0 = 1 := by
      simp only [D, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.prod_eq_one fun a _ ↦ by rw [zero_pow (hwv k a).ne', sub_zero]
    have hmul_part {S₀ : Set (μ → ℕ)} {T : Fin m → Finset (Fin r)}
        (hsub : ∀ k, halfOpenIntCone (v k) (T k) ⊆ S₀)
        (hcov : ∀ α ∈ S₀, ∃! k, α ∈ halfOpenIntCone (v k) (T k)) :
        (Q : PowerSeries ℝ) * gradedSetSeries S₀ w =
          ((∑ k : Fin m, (∏ l ∈ Finset.univ.erase k, D l) *
            ∑ β ∈ (finite_fundParallelepiped (v k) (T k)).toFinset,
              Polynomial.X ^ (∑ j, w j * β j) : ℝ[X]) : PowerSeries ℝ) := by
      rw [gradedSetSeries_eq_sum_of_partition hsub hcov
        (fun k n ↦ finite_gradedSlice_halfOpenIntCone (hwv k) (T k) n), Finset.mul_sum]
      change _ = Polynomial.coeToPowerSeries.ringHom _; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hQ_split : Q = (∏ l ∈ Finset.univ.erase k, D l) * D k :=
        (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ k)).symm.trans (mul_comm _ _)
      change Polynomial.coeToPowerSeries.ringHom Q *
          gradedSetSeries (halfOpenIntCone (v k) (T k)) w =
        Polynomial.coeToPowerSeries.ringHom (_ * _)
      rw [hQ_split, map_mul, map_mul, mul_assoc]
      exact congrArg _ (prod_one_sub_mul_gradedSetSeries_halfOpenIntCone (hv_lin k) (hwv k) (T k))
    let alg := algebraMap ℝ[X] (RatFunc ℝ)
    have hD_ne (k : Fin m) : alg (D k) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ by
        have := hD_eval k; simp [h0] at this
    refine ⟨P_n, P_pos, Q,
      by simp only [Q, Polynomial.eval_prod]; exact Finset.prod_eq_one fun k _ ↦ hD_eval k,
      hmul_part hN_sub hN_cov, hmul_part hPos_sub hPos_cov, ?_⟩
    rw [clear_denom_div_sum alg D P_pos_k hD_ne, clear_denom_div_sum alg D P_n_k hD_ne,
      map_sum, Finset.mul_sum, ← hr]
    exact Finset.sum_congr rfl fun k _ ↦ ratFunc_invX_cone_ratio (S k)

/-- **Minimal positive-solution shift identity**: when $\beta \in \mathcal{S}_{> 0}(\Phi)$ is
coordinatewise minimal among all strictly positive solutions,
$G_{> 0}(\Phi, w; t) = t^{\deg_w(\beta)} G_{\ge 0}(\Phi, w; t)$ and every rational representative
$M/Q$ of $G_{\ge 0}(\Phi, w; t)$ satisfies
$t^{\deg_w(\beta)} M(t) / Q(t) = (-1)^{|\mu| - |\rho|} (M/Q)(t^{-1})$. -/
theorem stanley_diophantine_reciprocity_graded_shift {ρ μ : Type*} [Fintype ρ] [Fintype μ]
    (Φ : Matrix ρ μ ℤ) (hrank : (Φ.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ρ)
    (w : μ → ℕ) (hw : ∀ α ∈ diophantineNSet Φ, ∑ j, w j * α j = 0 → α = 0)
    {β : μ → ℕ} (hβ : β ∈ diophantinePosSet Φ)
    (hmin : ∀ α ∈ diophantinePosSet Φ, ∀ j, β j ≤ α j) :
    diophantineGradedPosSeries Φ w =
      PowerSeries.X ^ (∑ j, w j * β j) * diophantineGradedNSeries Φ w ∧
      ∀ {M Q : ℝ[X]}, Q ≠ 0 →
        (Q : PowerSeries ℝ) * diophantineGradedNSeries Φ w = (M : PowerSeries ℝ) →
        RatFunc.X ^ (∑ j, w j * β j) *
            (algebraMap ℝ[X] (RatFunc ℝ) M / algebraMap ℝ[X] (RatFunc ℝ) Q) =
          (-1 : RatFunc ℝ) ^ (Fintype.card μ - Fintype.card ρ) *
            RatFunc.invXAlgEquiv ℝ
              (algebraMap ℝ[X] (RatFunc ℝ) M / algebraMap ℝ[X] (RatFunc ℝ) Q) := by
  let B : ℕ := ∑ j, w j * β j
  have hshift : diophantineGradedPosSeries Φ w =
      PowerSeries.X ^ B * diophantineGradedNSeries Φ w := by
    ext n; rw [coeff_diophantineGradedPosSeries, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_diophantineGradedNSeries]
      have hbij : Set.BijOn (fun γ ↦ γ + β)
          (diophantineGradedNSet Φ w (n - B)) (diophantineGradedPosSet Φ w n) := by
        refine ⟨fun γ ⟨hγ, hdeg⟩ ↦ ⟨mem_diophantinePosSet_iff.mpr
            ⟨fun j ↦ Nat.add_pos_right _ ((mem_diophantinePosSet_iff.mp hβ).1 j), ?_⟩, ?_⟩,
          fun _ _ _ _ h ↦ add_right_cancel h, fun α ⟨hα, hdeg⟩ ↦ ?_⟩
        · have hadd : (fun j ↦ (((γ + β) j : ℝ))) =
              (fun j ↦ (γ j : ℝ)) + (fun j ↦ (β j : ℝ)) := by ext j; simp
          exact mem_diophantineNSet_iff.mp <| mem_diophantineNSet_iff_real.mpr <| by
            rw [hadd, Matrix.mulVec_add, mem_diophantineNSet_iff_real.mp hγ,
              mem_diophantineNSet_iff_real.mp
                (mem_diophantineNSet_iff.mpr (mem_diophantinePosSet_iff.mp hβ).2),
              add_zero]
        · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hdeg]
          exact Nat.sub_add_cancel hle
        · let γ : μ → ℕ := fun j ↦ α j - β j
          have hγ_add : γ + β = α := funext fun j ↦ Nat.sub_add_cancel (hmin α hα j)
          refine ⟨γ, ⟨mem_diophantineNSet_iff_real.mpr ?_, ?_⟩, hγ_add⟩
          · have hsub : (fun j ↦ (γ j : ℝ)) =
                (fun j ↦ (α j : ℝ)) - (fun j ↦ (β j : ℝ)) := by
              ext j; simp [γ, Nat.cast_sub (hmin α hα j)]
            rw [hsub, Matrix.mulVec_sub,
              mem_diophantineNSet_iff_real.mp
                (mem_diophantineNSet_iff.mpr (mem_diophantinePosSet_iff.mp hα).2),
              mem_diophantineNSet_iff_real.mp
                (mem_diophantineNSet_iff.mpr (mem_diophantinePosSet_iff.mp hβ).2),
              sub_self]
          · have hdeg' : ∑ j, w j * γ j + B = n := by
              rw [← hdeg, ← hγ_add]; simp only [B, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            omega
      exact congrArg Nat.cast hbij.ncard_eq.symm
    · have hempty : diophantineGradedPosSet Φ w n = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun α ⟨hα, hdeg⟩ ↦
          absurd (hdeg ▸ Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hmin α hα j)) ‹_›
      simp [hempty]
  refine ⟨hshift, fun {M Q} hQ hQM ↦ ?_⟩
  obtain ⟨P_n, P_pos, Q₀, hQ₀_eval, hQ₀_N, hQ₀_Pos, hrec₀⟩ :=
    stanley_diophantine_reciprocity_graded Φ hrank ⟨β, hβ⟩ w hw
  have hQ₀ : Q₀ ≠ 0 := fun h0 ↦ by simp [h0] at hQ₀_eval
  have hpoly1 : Q₀ * M = Q * P_n := Polynomial.coe_injective ℝ <| by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hQM, ← mul_assoc, mul_comm (Q₀ : PowerSeries ℝ),
      mul_assoc, hQ₀_N]
  have hpoly2 : P_pos = Polynomial.X ^ B * P_n := Polynomial.coe_injective ℝ <| by
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, ← hQ₀_N, ← mul_assoc,
      mul_comm (PowerSeries.X ^ B), mul_assoc, ← hshift, hQ₀_Pos]
  have hQ_alg : algebraMap ℝ[X] (RatFunc ℝ) Q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ
  have hQ₀_alg : algebraMap ℝ[X] (RatFunc ℝ) Q₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₀
  have hfrac : algebraMap ℝ[X] (RatFunc ℝ) M / algebraMap ℝ[X] (RatFunc ℝ) Q =
      algebraMap ℝ[X] (RatFunc ℝ) P_n / algebraMap ℝ[X] (RatFunc ℝ) Q₀ := by
    rw [div_eq_div_iff hQ_alg hQ₀_alg, ← map_mul, ← map_mul, mul_comm M, hpoly1, mul_comm P_n]
  rw [hfrac, ← mul_div_assoc, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul, ← hpoly2, hrec₀]

end GradedReciprocity

/-! ### 5. Concrete witnesses and nonemptiness sharpness -/

section Witnesses

/-- **Concrete positive witness**: for $\Phi = (1\; 1\; -2)$ and $w = (0, 0, 1)$,
$\beta = (1, 1, 1)$ is minimal in $\mathcal{S}_{> 0}(\Phi)$,
$|\mathcal{S}_{\ge 0}(\Phi, w, n)| = 2n + 1$, $(1 - t)^2 G_{\ge 0}(\Phi, w; t) = 1 + t$,
$G_{> 0}(\Phi, w; t) = t\, G_{\ge 0}(\Phi, w; t)$, and
$t (1 + t) / (1 - t)^2 = (-1)^{3 - 1} \iota_{\mathbb{R}}((1 + t)/(1 - t)^2)$. -/
theorem diophantine_reciprocity_midpoint_witness :
    let Φ : Matrix (Fin 1) (Fin 3) ℤ := !![1, 1, -2]
    let w : Fin 3 → ℕ := ![0, 0, 1]
    let β : Fin 3 → ℕ := ![1, 1, 1]
    (Φ.map (Int.cast : ℤ → ℝ)).rank = 1 ∧
    β ∈ diophantinePosSet Φ ∧
    (∀ α ∈ diophantinePosSet Φ, ∀ j, β j ≤ α j) ∧
    (∀ n : ℕ, (diophantineGradedNSet Φ w n).ncard = 2 * n + 1) ∧
    (((1 - Polynomial.X) ^ 2 : ℝ[X]) : PowerSeries ℝ) * diophantineGradedNSeries Φ w =
      ((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) ∧
    diophantineGradedPosSeries Φ w = PowerSeries.X * diophantineGradedNSeries Φ w ∧
    RatFunc.X * (algebraMap ℝ[X] (RatFunc ℝ) (1 + Polynomial.X) /
        algebraMap ℝ[X] (RatFunc ℝ) ((1 - Polynomial.X) ^ 2)) =
      (-1 : RatFunc ℝ) ^ (3 - 1) *
        RatFunc.invXAlgEquiv ℝ
          (algebraMap ℝ[X] (RatFunc ℝ) (1 + Polynomial.X) /
            algebraMap ℝ[X] (RatFunc ℝ) ((1 - Polynomial.X) ^ 2)) := by
  intro Φ w β
  have hrank : (Φ.map (Int.cast : ℤ → ℝ)).rank = 1 := by
    have hle : (Φ.map (Int.cast : ℤ → ℝ)).rank ≤ 1 := by
      simpa using (Φ.map (Int.cast : ℤ → ℝ)).rank_le_height
    have hne : (Φ.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, 0, 0] ≠ 0 := fun h0 ↦ by
      have h0' := congrArg (· 0) h0
      simp [Φ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0'
    have hpos_r : 0 < (Φ.map (Int.cast : ℤ → ℝ)).rank :=
      Module.finrank_pos_iff.mpr ⟨⟨_, ⟨![1, 0, 0], rfl⟩⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩
    omega
  have hβ : β ∈ diophantinePosSet Φ := mem_diophantinePosSet_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> decide,
      by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Φ, β, Fin.sum_univ_three]⟩
  have hmin : ∀ α ∈ diophantinePosSet Φ, ∀ j, β j ≤ α j := fun α hα j ↦ by
    fin_cases j <;> exact (mem_diophantinePosSet_iff.mp hα).1 _
  have hmem_N (α : Fin 3 → ℕ) : α ∈ diophantineNSet Φ ↔ α 0 + α 1 = 2 * α 2 := by
    rw [mem_diophantineNSet_iff]; constructor
    · intro h; have h0 := congrArg (· 0) h
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Φ] at h0; omega
    · intro h; ext i; fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Φ]; omega
  have hw : ∀ α ∈ diophantineNSet Φ, ∑ j, w j * α j = 0 → α = 0 := fun α hαN h0 ↦ by
    have hα2 : α 2 = 0 := by simpa [w, Fin.sum_univ_three] using h0
    have hsum := (hmem_N α).mp hαN
    ext j; fin_cases j <;> simp <;> omega
  have hcard (n : ℕ) : (diophantineGradedNSet Φ w n).ncard = 2 * n + 1 := by
    have hbij : Set.BijOn (fun k : ℕ ↦ (![k, 2 * n - k, n] : Fin 3 → ℕ))
        (Finset.range (2 * n + 1)) (diophantineGradedNSet Φ w n) := by
      refine ⟨fun k hk ↦ ?_, fun k₁ _ k₂ _ heq ↦ by simpa using congrArg (· 0) heq,
        fun α ⟨hαN, hdeg⟩ ↦ ?_⟩
      · have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact ⟨(hmem_N _).mpr (by simp; omega), by simp [w, Fin.sum_univ_three]⟩
      · have hα2 : α 2 = n := by simpa [w, Fin.sum_univ_three] using hdeg
        have hsum := (hmem_N α).mp hαN
        refine ⟨α 0, Finset.mem_range.mpr (by omega), ?_⟩
        ext j; fin_cases j <;> simp [hα2]; omega
    rw [← hbij.ncard_eq, Set.ncard_coe_finset, Finset.card_range]
  have hseries : (((1 - Polynomial.X) ^ 2 : ℝ[X]) : PowerSeries ℝ) * diophantineGradedNSeries Φ w =
      ((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) := by
    have hsq : (((1 - Polynomial.X) ^ 2 : ℝ[X]) : PowerSeries ℝ) =
        1 - (2 : ℝ) • PowerSeries.X ^ 1 + PowerSeries.X ^ 2 := by
      push_cast; simp only [two_smul]; ring
    rw [hsq, add_mul, sub_mul, one_mul, smul_mul_assoc]
    ext n; rcases n with _ | _ | k
    · simp only [map_add, map_sub, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
        show ¬ (1 : ℕ) ≤ 0 by omega, show ¬ (2 : ℕ) ≤ 0 by omega, ↓reduceIte,
        coeff_diophantineGradedNSeries, hcard, Polynomial.coeff_coe, Polynomial.coeff_add,
        Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
    · simp only [map_add, map_sub, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
        show ¬ (2 : ℕ) ≤ 1 by omega, show (1 : ℕ) ≤ 1 from le_rfl, ↓reduceIte, Nat.sub_self,
        coeff_diophantineGradedNSeries, hcard, Polynomial.coeff_coe, Polynomial.coeff_add,
        Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
    · simp only [map_add, map_sub, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
        show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
        coeff_diophantineGradedNSeries, hcard, Polynomial.coeff_coe, Polynomial.coeff_add,
        Polynomial.coeff_one, Polynomial.coeff_X]
      have hne0 : k + 2 ≠ 0 := by omega
      have hne1 : (1 : ℕ) ≠ k + 2 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      push_cast; ring
  have hB : ∑ j, w j * β j = 1 := by simp [w, β, Fin.sum_univ_three]
  have hne_Q : ((1 - Polynomial.X) ^ 2 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  obtain ⟨hshift, hrec⟩ := stanley_diophantine_reciprocity_graded_shift Φ hrank w hw hβ hmin
  rw [hB, pow_one] at hshift hrec
  exact ⟨hrank, hβ, hmin, hcard, hseries, hshift, hrec hne_Q hseries⟩

/-- **Nonemptiness-hypothesis sharpness witness**: for $\Phi = (1\; 1) \in \mathbb{Z}^{1 \times 2}$,
$\mathrm{rank}_{\mathbb{R}}(\Phi) = 1$ and $\mathcal{S}_{> 0}(\Phi) = \emptyset$, while
$\mathcal{S}_{\ge 0}(\Phi) = \{(0, 0)\}$ ($F_{\ge 0}(\Phi; X) = 1$, $F_{> 0}(\Phi; X) = 0$),
so no rational representation satisfies Stanley reciprocity with sign $(-1)^{2 - 1}$. -/
theorem diophantine_reciprocity_empty_pos_witness :
    let Φ : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]
    (Φ.map (Int.cast : ℤ → ℝ)).rank = 1 ∧
    diophantinePosSet Φ = ∅ ∧
    diophantineNSet Φ = {(0 : Fin 2 → ℕ)} ∧
    diophantineNSeries Φ = 1 ∧
    diophantinePosSeries Φ = 0 ∧
    ¬ ∃ P_n P_pos Q : MvPolynomial (Fin 2) ℝ,
      Q ≠ 0 ∧
      Q.toMvPowerSeries * diophantineNSeries Φ = P_n.toMvPowerSeries ∧
      Q.toMvPowerSeries * diophantinePosSeries Φ = P_pos.toMvPowerSeries ∧
      algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ)) P_pos /
          algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ)) Q =
        (-1 : FractionRing (MvPolynomial (Fin 2) ℝ)) ^ (2 - 1) *
          mvInvXAlgEquiv (Fin 2) ℝ
            (algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ)) P_n /
              algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ)) Q) := by
  intro Φ
  have hrank : (Φ.map (Int.cast : ℤ → ℝ)).rank = 1 := by
    have hle : (Φ.map (Int.cast : ℤ → ℝ)).rank ≤ 1 := by
      simpa using (Φ.map (Int.cast : ℤ → ℝ)).rank_le_height
    have hne : (Φ.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, 0] ≠ 0 := fun h0 ↦ by
      have h0' := congrArg (· 0) h0
      simp [Φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0'
    have hpos_r : 0 < (Φ.map (Int.cast : ℤ → ℝ)).rank :=
      Module.finrank_pos_iff.mpr ⟨⟨_, ⟨![1, 0], rfl⟩⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩
    omega
  have hN : diophantineNSet Φ = {(0 : Fin 2 → ℕ)} := by
    ext α; rw [mem_diophantineNSet_iff, Set.mem_singleton_iff]; constructor
    · intro h; have h0 := congrArg (· 0) h
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Φ] at h0
      ext j; fin_cases j <;> simp <;> omega
    · rintro rfl; ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Φ]
  have hPos : diophantinePosSet Φ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ by
    have hα0 : α = 0 := Set.mem_singleton_iff.mp
      (hN ▸ mem_diophantineNSet_iff.mpr (mem_diophantinePosSet_iff.mp hα).2)
    exact absurd (hα0 ▸ (mem_diophantinePosSet_iff.mp hα).1 0) (lt_irrefl 0)
  have hS_N : diophantineNSeries Φ = 1 := by
    ext d; by_cases hd : d = 0
    · subst hd; rw [coeff_diophantineNSeries_of_mem (by rw [hN]; rfl), MvPowerSeries.coeff_one]
      simp
    · have hnot : (fun j : Fin 2 ↦ d j) ∉ diophantineNSet Φ := fun hm ↦ hd <| by
        have h0 : (fun j : Fin 2 ↦ d j) = 0 := Set.mem_singleton_iff.mp (hN ▸ hm)
        ext j; exact congrArg (· j) h0
      rw [coeff_diophantineNSeries_of_notMem hnot, MvPowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h hd]
  have hS_Pos : diophantinePosSeries Φ = 0 := by
    ext d; rw [coeff_diophantinePosSeries_of_notMem (by rw [hPos]; exact Set.notMem_empty _),
      map_zero]
  refine ⟨hrank, hPos, hN, hS_N, hS_Pos, ?_⟩
  rintro ⟨P_n, P_pos, Q, hQ, hQN, hQPos, hrec⟩
  rw [hS_N, mul_one] at hQN; rw [hS_Pos, mul_zero] at hQPos
  have hPnQ : P_n = Q := (MvPolynomial.coe_injective (Fin 2) ℝ hQN).symm
  have hPp0 : P_pos = 0 := MvPolynomial.coe_injective (Fin 2) ℝ (by simpa using hQPos.symm)
  have hQ_alg : algebraMap (MvPolynomial (Fin 2) ℝ)
      (FractionRing (MvPolynomial (Fin 2) ℝ)) Q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ
  rw [hPnQ, hPp0, map_zero, zero_div, div_self hQ_alg, map_one, pow_one, mul_one] at hrec
  norm_num at hrec

end Witnesses

end LatticePolytope
