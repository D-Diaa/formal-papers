module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric Total-Variation Mixing of Finite Primitive Markov Chains

Quantitative geometric total-variation mixing for general (not necessarily reversible) finite
primitive — equivalently, irreducible and aperiodic — row-stochastic matrices via columnwise
Doeblin minorization (Levin, Peres, and Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
Theorem 4.9), together with dual normed-space expectation bounds and two-state examples.

## Main declarations

* `Matrix`:
  * `doeblinMass`, `doeblinMass_nonneg`, `doeblinMass_le_one`, `doeblinMass_pos_of_pos`,
    `tvDistVec_vecMul_le_one_sub_half_doeblinMass`.
  * `IsPrimitive.geomMixingRate`, `IsPrimitive.geomMixingRate_mem_Ioo`,
    `IsPrimitive.maxTvDist_le_two_mul_geomMixingRate_pow`,
    `IsPrimitive.tvDistVec_pow_row_le_two_mul_geomMixingRate_pow`,
    `IsPrimitive.exists_geometric_maxTvDist_bound`,
    `IsIrreducible.exists_geometric_tvDistVec_bound`.
  * `exists_geometric_tvDistVec_flipChainFinTwo`,
    `not_exists_geometric_tvDistVec_swapMatrixFinTwo`.
* `ProbabilityTheory`:
  * `norm_sum_smul_sub_le_two_mul_tvDistVec`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset

namespace Matrix

open ProbabilityTheory

/-! ### 1. Columnwise Doeblin minorization mass and one-block TV contraction -/

section Doeblin

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Columnwise Doeblin minorization mass $\delta(Q) = \sum_{y \in S} \min_{x \in S} Q_{x, y}$ of a
square matrix on a nonempty finite state space. -/
noncomputable def doeblinMass (Q : Matrix S S ℝ) : ℝ :=
  ∑ y : S, univ.inf' univ_nonempty (fun x : S ↦ Q x y)

theorem doeblinMass_def (Q : Matrix S S ℝ) :
    Q.doeblinMass = ∑ y : S, univ.inf' univ_nonempty (fun x : S ↦ Q x y) := by rfl

/-- For an entrywise nonnegative matrix $Q$, `0 ≤ Q.doeblinMass`. -/
theorem doeblinMass_nonneg {Q : Matrix S S ℝ} (hQ : ∀ x y : S, 0 ≤ Q x y) :
    0 ≤ Q.doeblinMass := by
  rw [doeblinMass_def]
  exact sum_nonneg fun y _ ↦ le_inf' univ_nonempty _ fun x _ ↦ hQ x y

/-- For a row-stochastic matrix $Q$, `Q.doeblinMass ≤ 1`. -/
theorem doeblinMass_le_one {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    Q.doeblinMass ≤ 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  rw [doeblinMass_def]
  calc ∑ y : S, univ.inf' univ_nonempty (fun x : S ↦ Q x y)
      ≤ ∑ y : S, Q x₀ y :=
        sum_le_sum fun y _ ↦ inf'_le (fun x : S ↦ Q x y) (mem_univ x₀)
    _ = 1 := hQ.row_sum x₀

/-- For an entrywise strictly positive matrix $Q$ on a nonempty finite set,
`0 < Q.doeblinMass`. -/
theorem doeblinMass_pos_of_pos {Q : Matrix S S ℝ} (hpos : ∀ x y : S, 0 < Q x y) :
    0 < Q.doeblinMass := by
  rw [doeblinMass_def]
  refine sum_pos (fun y _ ↦ ?_) univ_nonempty
  rw [lt_inf'_iff]
  exact fun x _ ↦ hpos x y

/-- One-step Doeblin contraction: for any row-stochastic matrix $Q$ on a nonempty finite state space
and any vectors $\mu, \nu : S \to \mathbb{R}$ with equal total mass, right multiplication by $Q$
contracts `tvDistVec` by at least $1 - \delta(Q) / 2$. -/
theorem tvDistVec_vecMul_le_one_sub_half_doeblinMass {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) {μ ν : S → ℝ} (heq : ∑ x : S, μ x = ∑ x : S, ν x) :
    tvDistVec (μ ᵥ* Q) (ν ᵥ* Q) ≤ (1 - Q.doeblinMass / 2) * tvDistVec μ ν := by
  set m : S → ℝ := fun y ↦ univ.inf' univ_nonempty (fun x : S ↦ Q x y)
  set η : ℝ := Q.doeblinMass / 2
  have hη_le : η ≤ 1 / 2 := by
    have h1 := doeblinMass_le_one hQ
    dsimp only [η]
    linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have hm_nn (y : S) : 0 ≤ m y := le_inf' univ_nonempty _ fun x _ ↦ hQ.nonneg x y
  have hm_le (x y : S) : m y ≤ Q x y := inf'_le (fun z : S ↦ Q z y) (mem_univ x)
  set R : Matrix S S ℝ := of fun x y ↦ (Q x y - m y / 2) / (1 - η)
  have hR : IsStochasticMatrix R := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [R, of_apply]
      exact div_nonneg (by linarith [hm_nn y, hm_le x y]) h1mη_pos.le
    · simp only [R, of_apply, ← sum_div]
      have hsum_m : ∑ y : S, m y / 2 = η := by
        simp only [η, doeblinMass_def, m, ← sum_div]
      rw [sum_sub_distrib, hQ.row_sum x, hsum_m, div_self h1mη_pos.ne']
  have hQ_eq (x y : S) : Q x y = m y / 2 + (1 - η) * R x y := by
    simp only [R, of_apply, mul_div_cancel₀ _ h1mη_pos.ne']
    ring
  have hdiff_zero : ∑ x : S, (μ x - ν x) = 0 := by rw [sum_sub_distrib, heq, sub_self]
  have hpoint (y : S) : (μ ᵥ* Q) y - (ν ᵥ* Q) y = (1 - η) * ((μ ᵥ* R) y - (ν ᵥ* R) y) := by
    simp only [vecMul, dotProduct, ← sum_sub_distrib, ← sub_mul]
    calc ∑ x : S, (μ x - ν x) * Q x y
        = ∑ x : S, ((μ x - ν x) * (m y / 2) + (1 - η) * ((μ x - ν x) * R x y)) :=
          sum_congr rfl fun x _ ↦ by rw [hQ_eq x y]; ring
      _ = (∑ x : S, (μ x - ν x)) * (m y / 2) + (1 - η) * ∑ x : S, (μ x - ν x) * R x y := by
          rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      _ = (1 - η) * ∑ x : S, (μ x - ν x) * R x y := by rw [hdiff_zero, zero_mul, zero_add]
  have htv_eq : tvDistVec (μ ᵥ* Q) (ν ᵥ* Q) = (1 - η) * tvDistVec (μ ᵥ* R) (ν ᵥ* R) := by
    simp only [tvDistVec_apply]
    calc (1 / 2 : ℝ) * ∑ y : S, |(μ ᵥ* Q) y - (ν ᵥ* Q) y|
        = (1 / 2 : ℝ) * ∑ y : S, ((1 - η) * |(μ ᵥ* R) y - (ν ᵥ* R) y|) := by
          congr 1; refine sum_congr rfl fun y _ ↦ ?_
          rw [hpoint y, abs_mul, abs_of_pos h1mη_pos]
      _ = (1 - η) * ((1 / 2 : ℝ) * ∑ y : S, |(μ ᵥ* R) y - (ν ᵥ* R) y|) := by
          rw [← mul_sum]; ring
  rw [htv_eq]
  exact mul_le_mul_of_nonneg_left (hR.tvDistVec_vecMul_le μ ν) h1mη_pos.le

end Doeblin

/-! ### 2. Quantitative geometric mixing for primitive and irreducible aperiodic matrices -/

section PrimitiveMixing

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Canonical per-step geometric total-variation mixing rate
$\rho(P) = (1 - \delta(P^k) / 2)^{1/k} \in (0, 1)$ associated with a primitive stochastic matrix
$P$ and its chosen primitivity exponent $k \ge 1$. -/
noncomputable def IsPrimitive.geomMixingRate {P : Matrix S S ℝ} (hPrim : P.IsPrimitive)
    (_hP : IsStochasticMatrix P) : ℝ :=
  let k := hPrim.exists_pos_pow.choose
  (1 - (P ^ k).doeblinMass / 2) ^ ((1 : ℝ) / (k : ℝ))

theorem IsPrimitive.geomMixingRate_def {P : Matrix S S ℝ} (hPrim : P.IsPrimitive)
    (hP : IsStochasticMatrix P) :
    hPrim.geomMixingRate hP =
      (1 - (P ^ hPrim.exists_pos_pow.choose).doeblinMass / 2) ^
        ((1 : ℝ) / (hPrim.exists_pos_pow.choose : ℝ)) := by rfl

/-- For any primitive row-stochastic matrix $P$, `hPrim.geomMixingRate hP ∈ Set.Ioo 0 1`. -/
theorem IsPrimitive.geomMixingRate_mem_Ioo {P : Matrix S S ℝ} (hPrim : P.IsPrimitive)
    (hP : IsStochasticMatrix P) : hPrim.geomMixingRate hP ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [IsPrimitive.geomMixingRate_def]
  set k := hPrim.exists_pos_pow.choose
  have hk_pos : 0 < k := hPrim.exists_pos_pow.choose_spec.1
  have hk_entry : ∀ x y : S, 0 < (P ^ k) x y := hPrim.exists_pos_pow.choose_spec.2
  have hPk_stoch : IsStochasticMatrix (P ^ k) := hP.pow k
  have hmass_pos : 0 < (P ^ k).doeblinMass := doeblinMass_pos_of_pos hk_entry
  have hmass_le : (P ^ k).doeblinMass ≤ 1 := doeblinMass_le_one hPk_stoch
  set θ : ℝ := 1 - (P ^ k).doeblinMass / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  have hk_rpos : 0 < (1 : ℝ) / (k : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hk_pos)
  exact ⟨Real.rpow_pos_of_pos hθ_pos _, Real.rpow_lt_one hθ_pos.le hθ_lt hk_rpos⟩

private lemma tvDistVec_vecMul_pow_mul_le {P : Matrix S S ℝ} (hPrim : P.IsPrimitive)
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    {ν : S → ℝ} (hν : IsProbDist ν) (q : ℕ) :
    let k := hPrim.exists_pos_pow.choose
    tvDistVec (ν ᵥ* P ^ (q * k)) π ≤ (1 - (P ^ k).doeblinMass / 2) ^ q := by
  intro k
  have hPk_stoch : IsStochasticMatrix (P ^ k) := hP.pow k
  have hπ_k : IsStationaryMeasure (P ^ k) π := hπ.pow k
  have hθ_nn : 0 ≤ 1 - (P ^ k).doeblinMass / 2 := by linarith [doeblinMass_le_one hPk_stoch]
  induction q with
  | zero =>
    simp only [zero_mul, pow_zero, Matrix.vecMul_one]
    exact tvDistVec_le_one hν hπ_prob
  | succ q ih =>
    have hνq : IsProbDist (ν ᵥ* P ^ (q * k)) := (hP.pow (q * k)).vecMul_isProbDist hν
    have hstep : ν ᵥ* P ^ ((q + 1) * k) = (ν ᵥ* P ^ (q * k)) ᵥ* P ^ k := by
      rw [Nat.add_mul, one_mul, pow_add, Matrix.vecMul_vecMul]
    rw [hstep, ← (isStationaryMeasure_iff (P ^ k) π).mp hπ_k]
    calc tvDistVec ((ν ᵥ* P ^ (q * k)) ᵥ* P ^ k) (π ᵥ* P ^ k)
        ≤ (1 - (P ^ k).doeblinMass / 2) * tvDistVec (ν ᵥ* P ^ (q * k)) π :=
          tvDistVec_vecMul_le_one_sub_half_doeblinMass hPk_stoch
            (hνq.sum_eq_one.trans hπ_prob.sum_eq_one.symm)
      _ ≤ (1 - (P ^ k).doeblinMass / 2) * (1 - (P ^ k).doeblinMass / 2) ^ q :=
          mul_le_mul_of_nonneg_left ih hθ_nn
      _ = (1 - (P ^ k).doeblinMass / 2) ^ (q + 1) := by rw [pow_succ']

/-- Quantitative geometric bound on worst-case total-variation distance with universal prefactor
`2`: for every primitive row-stochastic matrix $P$ and stationary distribution $\pi$,
`P.maxTvDist π t ≤ 2 * (hPrim.geomMixingRate hP) ^ t` for all $t \in \mathbb{N}$. -/
theorem IsPrimitive.maxTvDist_le_two_mul_geomMixingRate_pow {P : Matrix S S ℝ}
    (hPrim : P.IsPrimitive) (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) (t : ℕ) :
    P.maxTvDist π t ≤ 2 * (hPrim.geomMixingRate hP) ^ t := by
  have hρ := hPrim.geomMixingRate_mem_Ioo hP
  refine maxTvDist_le_of_forall (mul_nonneg (by norm_num) (pow_nonneg hρ.1.le t)) fun ν hν ↦ ?_
  set k := hPrim.exists_pos_pow.choose
  have hk_pos : 0 < k := hPrim.exists_pos_pow.choose_spec.1
  have hk_rpos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hPk_stoch : IsStochasticMatrix (P ^ k) := hP.pow k
  set θ : ℝ := 1 - (P ^ k).doeblinMass / 2
  have hθ_ge : 1 / 2 ≤ θ := by dsimp only [θ]; linarith [doeblinMass_le_one hPk_stoch]
  have hθ_pos : 0 < θ := by linarith
  have hθ_le_one : θ ≤ 1 := by
    dsimp only [θ]; linarith [doeblinMass_nonneg hPk_stoch.nonneg]
  set q : ℕ := t / k
  have hqk_le : q * k ≤ t := Nat.div_mul_le_self t k
  have ht_lt : t < (q + 1) * k := by
    calc t < k * (t / k + 1) := Nat.lt_mul_div_succ t hk_pos
      _ = (q + 1) * k := by rw [mul_comm]
  have hexp_le : (t : ℝ) / (k : ℝ) - 1 ≤ (q : ℝ) := by
    have ht_real : (t : ℝ) < ((q : ℝ) + 1) * (k : ℝ) := by exact_mod_cast ht_lt
    have hdiv : (t : ℝ) / (k : ℝ) ≤ (q : ℝ) + 1 := (div_le_iff₀ hk_rpos).mpr ht_real.le
    linarith
  have hanti := hP.tvDistVec_vecMul_pow_antitone hπ ν hqk_le
  have hblock := tvDistVec_vecMul_pow_mul_le hPrim hP hπ hπ_prob hν q
  have hpow_le : θ ^ q ≤ 2 * (hPrim.geomMixingRate hP) ^ t := by
    calc θ ^ q
        = θ ^ (q : ℝ) := (Real.rpow_natCast θ q).symm
      _ ≤ θ ^ ((t : ℝ) / (k : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_le_one hexp_le
      _ = θ ^ (-1 : ℝ) * θ ^ ((t : ℝ) / (k : ℝ)) := by
          rw [sub_eq_add_neg, add_comm, Real.rpow_add hθ_pos]
      _ ≤ 2 * θ ^ ((t : ℝ) / (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hθ_pos _).le
          rw [Real.rpow_neg_one]
          exact (inv_le_comm₀ hθ_pos (by norm_num)).mpr (by norm_num; exact hθ_ge)
      _ = 2 * (hPrim.geomMixingRate hP) ^ t := by
          congr 1
          rw [IsPrimitive.geomMixingRate_def, ← Real.rpow_natCast,
            ← Real.rpow_mul hθ_pos.le, one_div_mul_eq_div]
  exact (hanti.trans hblock).trans hpow_le

/-- Rowwise geometric total-variation bound from any initial state $s \in S$:
`tvDistVec ((P ^ t) s) π ≤ 2 * (hPrim.geomMixingRate hP) ^ t`. -/
theorem IsPrimitive.tvDistVec_pow_row_le_two_mul_geomMixingRate_pow {P : Matrix S S ℝ}
    (hPrim : P.IsPrimitive) (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) (t : ℕ) (s : S) :
    tvDistVec ((P ^ t) s) π ≤ 2 * (hPrim.geomMixingRate hP) ^ t := by
  have hrow : tvDistVec ((P ^ t) s) π ≤ P.maxTvDist π t := by
    rw [maxTvDist_eq_sup']
    exact le_sup' (fun x : S ↦ tvDistVec ((P ^ t) x) π) (mem_univ s)
  exact hrow.trans (hPrim.maxTvDist_le_two_mul_geomMixingRate_pow hP hπ hπ_prob t)

/-- Existential geometric total-variation mixing for primitive finite stochastic matrices. -/
theorem IsPrimitive.exists_geometric_maxTvDist_bound {P : Matrix S S ℝ} (hPrim : P.IsPrimitive)
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsStationaryMeasure P π)
    (hπ_prob : IsProbDist π) :
    ∃ c ≥ (1 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ, P.maxTvDist π t ≤ c * ρ ^ t :=
  ⟨2, by norm_num, hPrim.geomMixingRate hP, hPrim.geomMixingRate_mem_Ioo hP,
    hPrim.maxTvDist_le_two_mul_geomMixingRate_pow hP hπ hπ_prob⟩

/-- Quantitative geometric total-variation mixing for finite irreducible and aperiodic Markov chains
(Levin, Peres, and Wilmer, Theorem 4.9). -/
theorem IsIrreducible.exists_geometric_tvDistVec_bound {P : Matrix S S ℝ}
    (hIrr : P.IsIrreducible) (hAper : P.IsAperiodic) (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) :
    ∃ c ≥ (1 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (t : ℕ) (s : S), tvDistVec ((P ^ t) s) π ≤ c * ρ ^ t := by
  have hPrim : P.IsPrimitive := (isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAper⟩
  exact ⟨2, by norm_num, hPrim.geomMixingRate hP, hPrim.geomMixingRate_mem_Ioo hP,
    hPrim.tvDistVec_pow_row_le_two_mul_geomMixingRate_pow hP hπ hπ_prob⟩

end PrimitiveMixing

end Matrix

/-! ### 3. Normed-space expectation TV contraction -/

namespace ProbabilityTheory

/-- Dual total-variation bound for finite Bochner sums in any real normed space $E$: if
$\|f(s)\| \le B$ for all $s \in S$, then
$\|\sum_s \mu(s) f(s) - \sum_s \nu(s) f(s)\| \le 2 \, d_{\mathrm{TV}}(\mu, \nu) \, B$. -/
theorem norm_sum_smul_sub_le_two_mul_tvDistVec {S E : Type*} [Fintype S] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ ν : S → ℝ) (f : S → E) {B : ℝ} (hf : ∀ s : S, ‖f s‖ ≤ B) :
    ‖∑ s : S, μ s • f s - ∑ s : S, ν s • f s‖ ≤ 2 * tvDistVec μ ν * B := by
  rw [← sum_sub_distrib]
  calc ‖∑ s : S, (μ s • f s - ν s • f s)‖
      = ‖∑ s : S, (μ s - ν s) • f s‖ := by
        congr 1; exact sum_congr rfl fun s _ ↦ (sub_smul (μ s) (ν s) (f s)).symm
    _ ≤ ∑ s : S, ‖(μ s - ν s) • f s‖ := norm_sum_le univ _
    _ = ∑ s : S, |μ s - ν s| * ‖f s‖ :=
        sum_congr rfl fun s _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ s : S, |μ s - ν s| * B :=
        sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hf s) (abs_nonneg _)
    _ = (∑ s : S, |μ s - ν s|) * B := (sum_mul univ _ B).symm
    _ = 2 * tvDistVec μ ν * B := by
        rw [tvDistVec_apply]; ring

end ProbabilityTheory

/-! ### 4. Concrete two-state mixing and periodicity examples -/

namespace Matrix

open ProbabilityTheory

/-- The primitive two-state Markov chain `flipChainFinTwo` mixes geometrically in total variation
toward the uniform distribution `(1 / 2, 1 / 2)`. -/
theorem exists_geometric_tvDistVec_flipChainFinTwo :
    ∃ c ≥ (1 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (t : ℕ) (s : Fin 2),
        tvDistVec ((flipChainFinTwo ^ t) s) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ≤ c * ρ ^ t := by
  have hπ_prob : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num, by simp⟩
  have hπ_stat : IsStationaryMeasure flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    isReversibleMeasure_flipChainFinTwo.isStationaryMeasure isStochasticMatrix_flipChainFinTwo
  exact ⟨2, by norm_num,
    isPrimitive_flipChainFinTwo.geomMixingRate isStochasticMatrix_flipChainFinTwo,
    isPrimitive_flipChainFinTwo.geomMixingRate_mem_Ioo isStochasticMatrix_flipChainFinTwo,
    isPrimitive_flipChainFinTwo.tvDistVec_pow_row_le_two_mul_geomMixingRate_pow
      isStochasticMatrix_flipChainFinTwo hπ_stat hπ_prob⟩

/-- The irreducible periodic matrix `swapMatrixFinTwo` on `Fin 2` does not mix geometrically in
total variation toward its stationary distribution `(1 / 2, 1 / 2)`, showing that `IsAperiodic`
cannot be omitted in `IsIrreducible.exists_geometric_tvDistVec_bound`. -/
theorem not_exists_geometric_tvDistVec_swapMatrixFinTwo :
    ¬ ∃ c : ℝ, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (t : ℕ) (s : Fin 2),
          tvDistVec ((swapMatrixFinTwo ^ t) s) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ≤ c * ρ ^ t := by
  rintro ⟨c, ρ, ⟨hρ0, hρ1⟩, hbound⟩
  have htv_half (t : ℕ) :
      tvDistVec ((swapMatrixFinTwo ^ t) 0) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 / 2 := by
    have hpow : ∀ n : ℕ,
        (swapMatrixFinTwo ^ n) 0 =
          if Even n then (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0)
          else (fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0) := by
      intro n
      induction n with
      | zero =>
        ext j; fin_cases j <;> simp
      | succ n ih =>
        ext j
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
        have h0 := congr_fun ih 0
        have h1 := congr_fun ih 1
        by_cases hn : Even n <;> fin_cases j <;>
          simp [hn, Nat.even_add_one, h0, h1, swapMatrixFinTwo_apply]
    rw [hpow t, tvDistVec_apply, Fin.sum_univ_two]
    by_cases ht : Even t <;> simp [ht] <;> norm_num
  have htend : Tendsto (fun t : ℕ ↦ c * ρ ^ t) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
  obtain ⟨t, ht⟩ := (tendsto_order.mp htend).2 (1 / 2) (by norm_num) |>.exists
  have hle := hbound t 0
  rw [htv_half t] at hle
  linarith

end Matrix
