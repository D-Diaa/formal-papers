module

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainLP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ParametricLP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.RelativeValueIteration
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.LinearProgramming.ExtremePointSupport
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Constrained Markov Decision Processes: Strong Duality, Mixtures, and VI Bounds

Finite-state, finite-action constrained average-cost Markov decision processes (CMDPs) and
discounted value-iteration stopping bounds under standard Lean axioms:

1. **Occupancy measures and policy reconstruction**: `IsOccupancyMeasure`, `stationaryOccupancy`,
   and surjective policy reconstruction (`exists_stationary_policy_of_isOccupancyMeasure`).
2. **Extreme points of the occupancy polytope**: deterministic characterization
   (`exists_deterministic_of_mem_extremePoints_isOccupancyMeasure`).
3. **CMDP strong duality and Markov-strategy lower bound**: `cmdpLagrangianDualVal`, strong
   duality and complementary slackness (`cmdp_strong_duality_of_feasible`, Altman 1999, Cor. 12.2),
   and Cesàro `liminf` lower bounds (`le_liminf_cesaro_of_dual_ineq`).
4. **Optimal mixture of two deterministic policies**: general and unichain versions
   (`exists_optimal_mixture_of_two_deterministic_policies`, Beutler & Ross 1985, Thm. 4.4;
   `exists_optimal_mixture_of_two_deterministic_policies_unichain`).
5. **Discounted value-iteration stopping bounds**: `abs_mdpOptimalValue_sub_le_of_vi_diff` and
   `mdpPolicyValue_greedy_sub_mdpOptimalValue_le_of_vi_diff` (Puterman Thm. 6.3.1).
6. **Sharp `[Nontrivial]` witnesses**: strict mixture (`0 < η < 1`) and positive-threshold
   infeasibility on `absorbentUnichainMDP`.
-/

public section

open Filter Finset Topology
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### Part 1: Occupancy Measures and Policy Reconstruction -/

section OccupancyMeasures

variable {S A : Type*}

/-- A state-action vector `x : S × A → ℝ` is a stationary occupancy measure for transition kernel
`P` if it is primal-feasible for the augmented occupancy linear program
`unichainOccupancyLPMatrix P *ᵥ x = 1`, `x ≥ 0`. -/
def IsOccupancyMeasure [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (x : S × A → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x

/-- Definitional equality for `ProbabilityTheory.IsOccupancyMeasure`. -/
lemma isOccupancyMeasure_def [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (x : S × A → ℝ) :
    IsOccupancyMeasure P x =
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x := by rfl

/-- Characterization of `IsOccupancyMeasure P x` as nonnegativity, stationary flow conservation,
and unit total mass. -/
theorem isOccupancyMeasure_iff [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (x : S × A → ℝ) :
    IsOccupancyMeasure P x ↔
      (∀ sa, 0 ≤ x sa) ∧ (∀ i, ∑ a, x (i, a) = ∑ j, ∑ a, P j a i * x (j, a)) ∧
        ∑ sa, x sa = 1 :=
  isPrimalFeasible_unichainOccupancyLPMatrix_iff hP x

/-- State-action occupancy measure `μ(s) * π(s, a)` induced by a state distribution `μ` and a
stationary randomized policy matrix `π`. -/
def stationaryOccupancy (μ : S → ℝ) (π : Matrix S A ℝ) (sa : S × A) : ℝ :=
  μ sa.1 * π sa.1 sa.2

/-- Definitional equality for `ProbabilityTheory.stationaryOccupancy`. -/
lemma stationaryOccupancy_def (μ : S → ℝ) (π : Matrix S A ℝ) :
    stationaryOccupancy μ π = fun sa ↦ μ sa.1 * π sa.1 sa.2 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.stationaryOccupancy`. -/
@[simp, grind =]
lemma stationaryOccupancy_apply (μ : S → ℝ) (π : Matrix S A ℝ) (sa : S × A) :
    stationaryOccupancy μ π sa = μ sa.1 * π sa.1 sa.2 := by rfl

private lemma isStationaryMeasure_of_flow [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    {μ : S → ℝ} {π : Matrix S A ℝ} {x : S × A → ℝ}
    (hocc : stationaryOccupancy μ π = x) (hmarg : ∀ i, μ i = ∑ a, x (i, a))
    (hflow : ∀ i, ∑ a, x (i, a) = ∑ j, ∑ a, P j a i * x (j, a)) :
    IsStationaryMeasure (mdpPolicyTransitionMatrix P π) μ := by
  rw [isStationaryMeasure_iff]
  ext i
  rw [Matrix.vecMul, dotProduct]
  calc ∑ j : S, μ j * mdpPolicyTransitionMatrix P π j i
      = ∑ j : S, ∑ a : A, P j a i * stationaryOccupancy μ π (j, a) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [stationaryOccupancy_apply]; ring
    _ = ∑ j : S, ∑ a : A, P j a i * x (j, a) := by simp_rw [hocc]
    _ = μ i := (hflow i).symm.trans (hmarg i).symm

/-- Any stationary distribution `μ` of a row-stochastic policy `π` induces a valid occupancy
measure `stationaryOccupancy μ π`. -/
theorem isOccupancyMeasure_stationaryOccupancy [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {μ : S → ℝ} (hμ : IsProbDist μ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) μ) :
    IsOccupancyMeasure P (stationaryOccupancy μ π) := by
  have hS : Nonempty S := by
    by_contra hne; rw [not_nonempty_iff] at hne; have := hμ.sum_eq_one; simp at this
  have hmarg (s : S) : ∑ a : A, stationaryOccupancy μ π (s, a) = μ s := by
    simp_rw [stationaryOccupancy_apply, ← Finset.mul_sum, hπ.row_sum s, mul_one]
  rw [isOccupancyMeasure_iff hP]
  refine ⟨fun sa ↦ mul_nonneg (hμ.nonneg sa.1) (hπ.nonneg sa.1 sa.2), fun i ↦ ?_,
    by rw [Fintype.sum_prod_type]; simp_rw [hmarg]; exact hμ.sum_eq_one⟩
  rw [hmarg i]
  have hi := congrFun ((isStationaryMeasure_iff _ _).mp hstat) i
  rw [Matrix.vecMul, dotProduct] at hi
  rw [← hi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [stationaryOccupancy_apply]; ring

/-- **Policy reconstruction from occupancy measures:** every occupancy measure `x` of a general
finite MDP transition kernel arises as `stationaryOccupancy μ π` for a stationary probability
distribution `μ` and row-stochastic policy `π`. -/
theorem exists_stationary_policy_of_isOccupancyMeasure [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {x : S × A → ℝ} (hx : IsOccupancyMeasure P x) :
    ∃ (μ : S → ℝ) (π : Matrix S A ℝ),
      IsProbDist μ ∧ IsStochasticMatrix π ∧
      IsStationaryMeasure (mdpPolicyTransitionMatrix P π) μ ∧
      stationaryOccupancy μ π = x ∧
      ∀ s a, 0 < μ s → 0 < π s a → 0 < x (s, a) := by
  classical
  obtain ⟨hx_nn, hx_flow, hx_sum⟩ := (isOccupancyMeasure_iff hP x).mp hx
  let μ : S → ℝ := fun s ↦ ∑ a : A, x (s, a)
  have hμ_prob : IsProbDist μ := isProbDist_iff.mpr
    ⟨fun s ↦ Finset.sum_nonneg fun a _ ↦ hx_nn (s, a), by
      simpa [μ, Fintype.sum_prod_type] using hx_sum⟩
  let a₀ : A := Classical.arbitrary A
  let π : Matrix S A ℝ := Matrix.of fun s a ↦
    if 0 < μ s then x (s, a) / μ s else if a = a₀ then 1 else 0
  have hπ : IsStochasticMatrix π := (isStochasticMatrix_iff π).mpr
    ⟨fun s a ↦ by
      dsimp only [π, Matrix.of_apply]
      split_ifs with hs ha
      · exact div_nonneg (hx_nn (s, a)) hs.le
      · norm_num
      · norm_num,
    fun s ↦ by
      dsimp only [π, Matrix.of_apply]
      by_cases hs : 0 < μ s
      · simp only [hs, ↓reduceIte, ← Finset.sum_div]; exact div_self hs.ne'
      · simp [hs]⟩
  have hocc : stationaryOccupancy μ π = x := by
    funext ⟨s, a⟩
    rw [stationaryOccupancy_apply]; dsimp only [π, Matrix.of_apply]
    by_cases hs : 0 < μ s
    · simp only [hs, ↓reduceIte]; exact mul_div_cancel₀ _ hs.ne'
    · have hμ0 : μ s = 0 := le_antisymm (not_lt.mp hs) (hμ_prob.nonneg s)
      have hx0 : x (s, a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx_nn (s, b)).mp hμ0 a (Finset.mem_univ a)
      simp [hμ0, hx0]
  exact ⟨μ, π, hμ_prob, hπ, isStationaryMeasure_of_flow hocc (fun _ ↦ rfl) hx_flow, hocc,
    fun s a hμs hπsa ↦ by rw [← hocc, stationaryOccupancy_apply]; exact mul_pos hμs hπsa⟩

end OccupancyMeasures

/-! ### Part 2: Extreme Points of the Occupancy Polytope are Deterministic Policies -/

section ExtremePoints

variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]

/-- **Deterministic characterization of extreme occupancy measures:** every extreme point of the
occupancy polytope of a finite MDP transition kernel is induced by a deterministic stationary
decision rule `d : S → A` and an invariant probability distribution `μ`. -/
theorem exists_deterministic_of_mem_extremePoints_isOccupancyMeasure
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {x : S × A → ℝ}
    (hx : x ∈ (LinearProgramming.primalFeasibleSet
      (unichainOccupancyLPMatrix P) (1 : S → ℝ)).extremePoints ℝ) :
    ∃ (d : S → A) (μ : S → ℝ),
      IsProbDist μ ∧
      IsStationaryMeasure (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) μ ∧
      x = stationaryOccupancy μ (deterministicPolicyMatrix d) := by
  classical
  obtain ⟨hfeas, hli⟩ := (LinearProgramming.mem_extremePoints_primalFeasibleSet_iff).mp hx
  obtain ⟨hx_nn, hx_flow, hx_sum⟩ := (isOccupancyMeasure_iff hP x).mp hfeas
  let μ : S → ℝ := fun s ↦ ∑ a : A, x (s, a)
  have hμ_prob : IsProbDist μ := isProbDist_iff.mpr
    ⟨fun s ↦ Finset.sum_nonneg fun a _ ↦ hx_nn (s, a), by
      simpa [μ, Fintype.sum_prod_type] using hx_sum⟩
  let Spos : Finset S := Finset.univ.filter fun s ↦ 0 < μ s
  let supp : Finset (S × A) := Finset.univ.filter fun sa ↦ x sa ≠ 0
  have hSpos_ne : Spos.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ s : S, μ s = 0 := fun s ↦ by
      have hns : s ∉ Spos := by simp [hne]
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hns
      exact le_antisymm hns (hμ_prob.nonneg s)
    have h1 := hμ_prob.sum_eq_one; simp [h0] at h1
  have hSpos_card_ne : (Spos.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSpos_ne).ne'
  have hfst_mem : ∀ sa ∈ supp, sa.1 ∈ Spos := fun sa hsa ↦ by
    simp only [supp, Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hsa ⊢
    exact (lt_of_le_of_ne (hx_nn sa) (Ne.symm hsa)).trans_le
      (Finset.single_le_sum (fun b _ ↦ hx_nn (sa.1, b)) (Finset.mem_univ sa.2))
  have hP_zero : ∀ sa ∈ supp, ∀ i : S, i ∉ Spos → P sa.1 sa.2 i = 0 := fun sa hsa i hi ↦ by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hsa
    simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have hsum0 : ∑ j : S, ∑ a : A, P j a i * x (j, a) = 0 :=
      (hx_flow i).symm.trans (le_antisymm hi (hμ_prob.nonneg i))
    have hin : ∑ a : A, P sa.1 a i * x (sa.1, a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (hP.nonneg j a i) (hx_nn (j, a))).mp hsum0 sa.1 (Finset.mem_univ sa.1)
    have htm : P sa.1 sa.2 i * x sa = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        mul_nonneg (hP.nonneg sa.1 a i) (hx_nn (sa.1, a))).mp hin sa.2 (Finset.mem_univ sa.2)
    exact (mul_eq_zero.mp htm).resolve_right hsa
  have hcol_out : ∀ sa ∈ supp, ∀ i : S, i ∉ Spos → unichainOccupancyLPMatrix P i sa = 1 := by
    intro sa hsa i hi
    have hne : i ≠ sa.1 := fun heq ↦ hi (heq ▸ hfst_mem sa hsa)
    rw [unichainOccupancyLPMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      hP_zero sa hsa i hi]; ring
  have hcol_sum : ∀ sa ∈ supp,
      ∑ j ∈ Spos, unichainOccupancyLPMatrix P j sa = (Spos.card : ℝ) := fun sa hsa ↦ by
    simp_rw [unichainOccupancyLPMatrix_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ∑ j ∈ Spos, (if j = sa.1 then (1 : ℝ) else 0) = 1 := by simp [hfst_mem sa hsa]
    have h2 : ∑ j ∈ Spos, P sa.1 sa.2 j = 1 := by
      rw [← hP.sum_eq_one sa.1 sa.2]
      exact Finset.sum_subset (Finset.subset_univ Spos) fun j _ hj ↦ hP_zero sa hsa j hj
    rw [h1, h2]; ring
  let L : (Spos → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun u i ↦ if hi : i ∈ Spos then u ⟨i, hi⟩ else
        (Spos.card : ℝ)⁻¹ * ∑ j : Spos, u j
      map_add' := fun u v ↦ by
        ext i; dsimp only [Pi.add_apply]; split_ifs
        · rfl
        · rw [Finset.sum_add_distrib, mul_add]
      map_smul' := fun r u ↦ by
        ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
        · rfl
        · rw [← Finset.mul_sum]; ring }
  have hcol_eq : (fun j : {sa : S × A // x sa ≠ 0} ↦ fun i : S ↦
      unichainOccupancyLPMatrix P i j.1) =
      L ∘ (fun j : {sa : S × A // x sa ≠ 0} ↦ fun i : Spos ↦
        unichainOccupancyLPMatrix P i.1 j.1) := by
    funext j; ext i
    dsimp only [Function.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
    have hj : j.1 ∈ supp := by simp [supp, j.2]
    split_ifs with hi
    · rfl
    · rw [Finset.sum_coe_sort Spos (fun k ↦ unichainOccupancyLPMatrix P k j.1),
        hcol_sum j.1 hj, inv_mul_cancel₀ hSpos_card_ne, hcol_out j.1 hj i hi]
  rw [hcol_eq] at hli
  have hsupp_card_le : supp.card ≤ Spos.card := by
    have hcard : Fintype.card {sa : S × A // x sa ≠ 0} ≤ Fintype.card Spos := by
      simpa [Module.finrank_pi] using (LinearIndependent.of_comp L hli).fintype_card_le_finrank
    simpa [supp, Fintype.card_subtype] using hcard
  have himg_eq : supp.image Prod.fst = Spos := by
    ext s; simp only [Finset.mem_image]
    constructor
    · rintro ⟨sa, hsa, rfl⟩; exact hfst_mem sa hsa
    · intro hs
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hex : ∃ a : A, x (s, a) ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : μ s = 0 := Finset.sum_eq_zero fun a _ ↦ hall a
        linarith
      obtain ⟨a, ha⟩ := hex
      exact ⟨(s, a), by simp [supp, ha], rfl⟩
  have hinj : Set.InjOn Prod.fst (supp : Set (S × A)) :=
    Finset.card_image_iff.mp (le_antisymm Finset.card_image_le (himg_eq ▸ hsupp_card_le))
  have hex_u : ∀ s ∈ Spos, ∃ a : A, (s, a) ∈ supp := fun s hs ↦ by
    obtain ⟨⟨s', a⟩, hsa, heq⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hs)
    exact ⟨a, heq ▸ hsa⟩
  let d : S → A := fun s ↦ if hs : s ∈ Spos then (hex_u s hs).choose else Classical.arbitrary A
  have hocc_eq : x = stationaryOccupancy μ (deterministicPolicyMatrix d) := by
    funext ⟨s, a⟩
    rw [stationaryOccupancy_apply, deterministicPolicyMatrix_apply]
    by_cases hs : s ∈ Spos
    · have hd_mem : (s, d s) ∈ supp := by
        simpa only [d, dite_eq_left hs] using (hex_u s hs).choose_spec
      have hother : ∀ b : A, b ≠ d s → x (s, b) = 0 := fun b hne ↦ by
        by_contra hnz
        have hb_mem : (s, b) ∈ supp := by simp [supp, hnz]
        exact hne (congrArg Prod.snd (hinj hb_mem hd_mem rfl))
      have hμ_eq : μ s = x (s, d s) := by
        change ∑ b : A, x (s, b) = x (s, d s)
        rw [Finset.sum_eq_single (d s) (fun b _ hne ↦ hother b hne)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      split_ifs with ha
      · rw [mul_one, hμ_eq, ha]
      · rw [mul_zero]; exact hother a (Ne.symm ha)
    · simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
      have hμ0 : μ s = 0 := le_antisymm hs (hμ_prob.nonneg s)
      have hx0 : x (s, a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx_nn (s, b)).mp hμ0 a (Finset.mem_univ a)
      simp [hμ0, hx0]
  exact ⟨d, μ, hμ_prob, isStationaryMeasure_of_flow hocc_eq.symm (fun _ ↦ rfl) hx_flow, hocc_eq⟩

end ExtremePoints

/-! ### Part 3: CMDP Dual Value, Strong Duality, and Markov-Strategy Lower Bound -/

section CMDPStrongDuality

variable {S A : Type*}

/-- Lagrangian dual function of a single-constraint average-cost CMDP with primary cost `c₀`,
constraint cost `c₁`, budget threshold `c_max`, and Lagrange multiplier `lam`. -/
noncomputable def cmdpLagrangianDualVal [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) (c_max lam : ℝ) : ℝ :=
  sInf ((fun x ↦ (Function.uncurry c₀ + lam • Function.uncurry c₁) ⬝ᵥ x - lam * c_max) ''
    {x | IsOccupancyMeasure P x})

/-- Definitional equality for `ProbabilityTheory.cmdpLagrangianDualVal`. -/
lemma cmdpLagrangianDualVal_def [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) (c_max lam : ℝ) :
    cmdpLagrangianDualVal P c₀ c₁ c_max lam =
      sInf ((fun x ↦ (Function.uncurry c₀ + lam • Function.uncurry c₁) ⬝ᵥ x - lam * c_max) ''
        {x | IsOccupancyMeasure P x}) := by rfl

private lemma le_dotProduct_of_dual_ineq [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {c : S → A → ℝ} {θ : ℝ} {h : S → ℝ}
    (hdual : ∀ s a, θ + h s ≤ c s a + ∑ s', P s a s' * h s')
    {x : S × A → ℝ} (hx : IsOccupancyMeasure P x) :
    θ ≤ Function.uncurry c ⬝ᵥ x := by
  obtain ⟨hx_nn, hx_flow, hx_sum⟩ := (isOccupancyMeasure_iff hP x).mp hx
  have hsum_le : ∑ s : S, ∑ a : A, (θ + h s) * x (s, a) ≤
      ∑ s : S, ∑ a : A, (c s a + ∑ s', P s a s' * h s') * x (s, a) :=
    Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_right (hdual s a) (hx_nn (s, a))
  have hlhs : ∑ s : S, ∑ a : A, (θ + h s) * x (s, a) =
      θ + ∑ s : S, h s * (∑ a : A, x (s, a)) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Fintype.sum_prod_type x, hx_sum, mul_one]
  have hrhs : ∑ s : S, ∑ a : A, (c s a + ∑ s', P s a s' * h s') * x (s, a) =
      Function.uncurry c ⬝ᵥ x + ∑ s' : S, h s' * (∑ a : A, x (s', a)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [dotProduct, Fintype.sum_prod_type]; rfl
    · calc ∑ s : S, ∑ a : A, (∑ s' : S, P s a s' * h s') * x (s, a)
          = ∑ s : S, ∑ a : A, ∑ s' : S, h s' * (P s a s' * x (s, a)) :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = ∑ s : S, ∑ s' : S, ∑ a : A, h s' * (P s a s' * x (s, a)) :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
        _ = ∑ s' : S, ∑ s : S, ∑ a : A, h s' * (P s a s' * x (s, a)) := Finset.sum_comm
        _ = ∑ s' : S, h s' * (∑ a : A, x (s', a)) :=
            Finset.sum_congr rfl fun s' _ ↦ by simp_rw [← Finset.mul_sum, ← hx_flow s']
  linarith

private lemma bddBelow_dotProduct_occupancy [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (v : S × A → ℝ) :
    BddBelow ((fun x ↦ v ⬝ᵥ x) '' {x | IsOccupancyMeasure P x}) := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty v, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hx_nn, _, hx_sum⟩ := (isOccupancyMeasure_iff hP x).mp hx
  calc Finset.univ.inf' Finset.univ_nonempty v
      = (Finset.univ.inf' Finset.univ_nonempty v) * ∑ sa : S × A, x sa := by rw [hx_sum, mul_one]
    _ = ∑ sa : S × A, Finset.univ.inf' Finset.univ_nonempty v * x sa := Finset.mul_sum ..
    _ ≤ ∑ sa : S × A, v sa * x sa := Finset.sum_le_sum fun sa _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le v (Finset.mem_univ sa)) (hx_nn sa)

/-- **CMDP strong duality (Altman 1999, Cor. 12.2):** if a finite single-constraint average-cost
CMDP has a feasible occupancy measure, then primal and Lagrangian dual optima coincide, are
attained by a primal occupancy measure `xStar` and dual multiplier/bias `(lamStar, θStar, hStar)`,
and satisfy complementary slackness and the average-cost dual inequality. -/
theorem cmdp_strong_duality_of_feasible [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c₀ c₁ : S → A → ℝ) (c_max : ℝ)
    (hfeas : ∃ x, IsOccupancyMeasure P x ∧ Function.uncurry c₁ ⬝ᵥ x ≤ c_max) :
    ∃ (xStar : S × A → ℝ) (lamStar θStar : ℝ) (hStar : S → ℝ),
      (IsOccupancyMeasure P xStar ∧ Function.uncurry c₁ ⬝ᵥ xStar ≤ c_max) ∧
      0 ≤ lamStar ∧
      (∀ s a, θStar + hStar s ≤ c₀ s a + lamStar * c₁ s a + ∑ s', P s a s' * hStar s') ∧
      lamStar * (Function.uncurry c₁ ⬝ᵥ xStar - c_max) = 0 ∧
      Function.uncurry c₀ ⬝ᵥ xStar = θStar - lamStar * c_max ∧
      IsLeast ((Function.uncurry c₀ ⬝ᵥ ·) ''
        {x | IsOccupancyMeasure P x ∧ Function.uncurry c₁ ⬝ᵥ x ≤ c_max})
        (Function.uncurry c₀ ⬝ᵥ xStar) ∧
      IsGreatest (cmdpLagrangianDualVal P c₀ c₁ c_max '' Set.Ici (0 : ℝ))
        (Function.uncurry c₀ ⬝ᵥ xStar) := by
  let Aocc : Matrix S (S × A) ℝ := unichainOccupancyLPMatrix P
  let M : Matrix ((S ⊕ S) ⊕ Unit) (S × A) ℝ := Matrix.of fun r sa ↦ match r with
    | Sum.inl (Sum.inl i) => Aocc i sa
    | Sum.inl (Sum.inr i) => -Aocc i sa
    | Sum.inr () => -c₁ sa.1 sa.2
  let b : (S ⊕ S) ⊕ Unit → ℝ := fun r ↦ match r with
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr _) => -1
    | Sum.inr () => -c_max
  have hM_mulVec (x : S × A → ℝ) :
      (∀ i : S, (M *ᵥ x) (Sum.inl (Sum.inl i)) = (Aocc *ᵥ x) i) ∧
      (∀ i : S, (M *ᵥ x) (Sum.inl (Sum.inr i)) = -(Aocc *ᵥ x) i) ∧
      (M *ᵥ x) (Sum.inr ()) = -(Function.uncurry c₁ ⬝ᵥ x) :=
    ⟨fun _ ↦ rfl,
      fun _ ↦ by simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib],
      by simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib]; rfl⟩
  have hfeas_iff (x : S × A → ℝ) :
      LinearProgramming.IsIneqPrimalFeasible M b x ↔
        IsOccupancyMeasure P x ∧ Function.uncurry c₁ ⬝ᵥ x ≤ c_max := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, isOccupancyMeasure_def,
      LinearProgramming.isPrimalFeasible_iff]
    obtain ⟨h1, h2, h3⟩ := hM_mulVec x
    constructor
    · rintro ⟨hle, hnn⟩
      refine ⟨⟨funext fun i ↦ le_antisymm ?_ ?_, hnn⟩, ?_⟩
      · have := hle (Sum.inl (Sum.inr i)); rw [h2 i] at this; dsimp only [b] at this
        simp only [Pi.one_apply]; linarith
      · have := hle (Sum.inl (Sum.inl i)); rw [h1 i] at this; dsimp only [b] at this
        simpa using this
      · have := hle (Sum.inr ()); rw [h3] at this; dsimp only [b] at this; linarith
    · rintro ⟨⟨hAx, hnn⟩, hc₁⟩
      refine ⟨fun r ↦ ?_, hnn⟩
      rcases r with (i | i) | ⟨⟩
      · rw [h1 i, hAx]; dsimp only [b]; simp
      · rw [h2 i, hAx]; dsimp only [b]; simp
      · rw [h3]; dsimp only [b]; linarith
  have hfeasM : ∃ x, LinearProgramming.IsIneqPrimalFeasible M b x :=
    let ⟨x, hx⟩ := hfeas; ⟨x, (hfeas_iff x).mpr hx⟩
  have hbddM : BddBelow ((Function.uncurry c₀ ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible M b x}) := by
    obtain ⟨m, hm⟩ := bddBelow_dotProduct_occupancy hP (Function.uncurry c₀)
    exact ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact hm ⟨x, ((hfeas_iff x).mp hx).1, rfl⟩⟩
  obtain ⟨xStar, y, hxOpt, hyOpt, heq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeasM hbddM
  let g : S → ℝ := fun i ↦ y (Sum.inl (Sum.inl i)) - y (Sum.inl (Sum.inr i))
  let lamStar : ℝ := y (Sum.inr ())
  let θStar : ℝ := ∑ s : S, g s
  let hStar : S → ℝ := g
  have hxStar_feas : IsOccupancyMeasure P xStar ∧ Function.uncurry c₁ ⬝ᵥ xStar ≤ c_max :=
    (hfeas_iff xStar).mp hxOpt.isIneqPrimalFeasible
  have hlam_nn : 0 ≤ lamStar := hyOpt.isIneqDualFeasible.nonneg (Sum.inr ())
  have hMT_mulVec (s : S) (a : A) :
      (Mᵀ *ᵥ y) (s, a) =
        θStar + hStar s - ∑ s' : S, P s a s' * hStar s' - lamStar * c₁ s a := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    have hsum_g : ∑ i : S, Mᵀ (s, a) (Sum.inl (Sum.inl i)) * y (Sum.inl (Sum.inl i)) +
        ∑ i : S, Mᵀ (s, a) (Sum.inl (Sum.inr i)) * y (Sum.inl (Sum.inr i)) =
          (Aoccᵀ *ᵥ g) (s, a) := by
      rw [← Finset.sum_add_distrib, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Matrix.transpose_apply, M, Matrix.of_apply, g]; ring
    rw [hsum_g, transpose_unichainOccupancyLPMatrix_mulVec g (s, a)]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, lamStar, θStar, hStar]; ring
  have hdual : ∀ s a, θStar + hStar s ≤ c₀ s a + lamStar * c₁ s a + ∑ s', P s a s' * hStar s' := by
    intro s a; have hle := hyOpt.isIneqDualFeasible.le (s, a)
    rw [hMT_mulVec s a, Function.uncurry_apply_pair] at hle; linarith
  have hb_dot : b ⬝ᵥ y = θStar - lamStar * c_max := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    have h1 : ∑ i : S, b (Sum.inl (Sum.inl i)) * y (Sum.inl (Sum.inl i)) +
        ∑ i : S, b (Sum.inl (Sum.inr i)) * y (Sum.inl (Sum.inr i)) = θStar := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [b, g]; ring
    rw [h1]; simp only [b, lamStar]; ring
  have hobj_eq : Function.uncurry c₀ ⬝ᵥ xStar = θStar - lamStar * c_max := heq.trans hb_dot
  have hcs : lamStar * (Function.uncurry c₁ ⬝ᵥ xStar - c_max) = 0 := by
    have hcs_u := ((LinearProgramming.ineq_complementary_slackness_iff
      hxOpt.isIneqPrimalFeasible hyOpt.isIneqDualFeasible).mp heq).2 (Sum.inr ())
    rw [(hM_mulVec xStar).2.2] at hcs_u; dsimp only [b] at hcs_u
    change (-(Function.uncurry c₁ ⬝ᵥ xStar) - -c_max) * lamStar = 0 at hcs_u; linarith
  have hleast : IsLeast ((Function.uncurry c₀ ⬝ᵥ ·) ''
      {x | IsOccupancyMeasure P x ∧ Function.uncurry c₁ ⬝ᵥ x ≤ c_max})
      (Function.uncurry c₀ ⬝ᵥ xStar) :=
    ⟨⟨xStar, hxStar_feas, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact hxOpt.le_dotProduct ((hfeas_iff x).mpr hx)⟩
  have hdual_le (lam : ℝ) (hlam : 0 ≤ lam) :
      cmdpLagrangianDualVal P c₀ c₁ c_max lam ≤ Function.uncurry c₀ ⬝ᵥ xStar := by
    rw [cmdpLagrangianDualVal_def]
    obtain ⟨m, hm⟩ := bddBelow_dotProduct_occupancy hP
      (Function.uncurry c₀ + lam • Function.uncurry c₁)
    have hbdd_lam : BddBelow ((fun x ↦
        (Function.uncurry c₀ + lam • Function.uncurry c₁) ⬝ᵥ x - lam * c_max) ''
        {x | IsOccupancyMeasure P x}) :=
      ⟨m - lam * c_max, by rintro _ ⟨x, hx, rfl⟩; exact sub_le_sub_right (hm ⟨x, hx, rfl⟩) _⟩
    have hcsInf := csInf_le hbdd_lam ⟨xStar, hxStar_feas.1, rfl⟩
    have hlin : (Function.uncurry c₀ + lam • Function.uncurry c₁) ⬝ᵥ xStar - lam * c_max =
        Function.uncurry c₀ ⬝ᵥ xStar + lam * (Function.uncurry c₁ ⬝ᵥ xStar - c_max) := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    have hnp : lam * (Function.uncurry c₁ ⬝ᵥ xStar - c_max) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hxStar_feas.2)
    linarith
  have hdual_ge : Function.uncurry c₀ ⬝ᵥ xStar ≤ cmdpLagrangianDualVal P c₀ c₁ c_max lamStar := by
    rw [cmdpLagrangianDualVal_def]
    refine le_csInf ⟨_, ⟨xStar, hxStar_feas.1, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle : θStar ≤ Function.uncurry (c₀ + lamStar • c₁) ⬝ᵥ x :=
      le_dotProduct_of_dual_ineq hP
        (fun s a ↦ by simpa [Pi.add_apply, Pi.smul_apply] using hdual s a) hx
    have hfun : Function.uncurry (c₀ + lamStar • c₁) =
        Function.uncurry c₀ + lamStar • Function.uncurry c₁ := by
      ext ⟨s, a⟩; simp [Pi.add_apply, Pi.smul_apply]
    rw [hfun] at hle; linarith
  have hgreatest : IsGreatest (cmdpLagrangianDualVal P c₀ c₁ c_max '' Set.Ici (0 : ℝ))
      (Function.uncurry c₀ ⬝ᵥ xStar) :=
    ⟨⟨lamStar, hlam_nn, le_antisymm (hdual_le lamStar hlam_nn) hdual_ge⟩,
      by rintro _ ⟨lam, hlam, rfl⟩; exact hdual_le lam hlam⟩
  exact ⟨xStar, lamStar, θStar, hStar, hxStar_feas, hlam_nn, hdual, hcs, hobj_eq, hleast, hgreatest⟩

private lemma isMarkovExpectationOp_strategy_local [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ) (t : ℕ) :
    IsMarkovExpectationOp (mdpStrategyTransitionOp P σ t) := by
  induction t with
  | zero => exact IsMarkovExpectationOp.id
  | succ t ih =>
    have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP (hσ t)
    exact ih.comp ⟨fun _ _ huv s ↦ Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (huv s') (hM.nonneg s s'),
      fun s ↦ by simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hM.row_sum s⟩

private lemma sum_mdpStrategyTransitionOp_ge_of_dual_ineq [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {c : S → A → ℝ} {θ : ℝ} {h : S → ℝ}
    (hdual : ∀ s a, θ + h s ≤ c s a + ∑ s', P s a s' * h s')
    {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ) (T : ℕ) (s₀ : S) :
    (T : ℝ) * θ + h s₀ - mdpStrategyTransitionOp P σ T h s₀ ≤
      ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀ := by
  have hstep (t : ℕ) :
      θ + mdpStrategyTransitionOp P σ t h s₀ - mdpStrategyTransitionOp P σ (t + 1) h s₀ ≤
        mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀ := by
    have hpt : (fun _ : S ↦ θ) + h ≤
        mdpPolicyCost c (σ t) + mdpPolicyTransitionMatrix P (σ t) *ᵥ h := fun u ↦ by
      simp only [Pi.add_apply]
      calc θ + h u = ∑ a : A, (θ + h u) * σ t u a := by
            rw [← Finset.mul_sum, (hσ t).row_sum u, mul_one]
        _ ≤ ∑ a : A, (c u a + ∑ s' : S, P u a s' * h s') * σ t u a :=
            Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_right (hdual u a) ((hσ t).nonneg u a)
        _ = mdpPolicyCost c (σ t) u + (mdpPolicyTransitionMatrix P (σ t) *ᵥ h) u := by
            simp only [mdpPolicyCost_apply, Matrix.mulVec, dotProduct,
              mdpPolicyTransitionMatrix_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have hmono := (isMarkovExpectationOp_strategy_local hP hσ t).mono hpt s₀
    have hconst := (isMarkovExpectationOp_strategy_local hP hσ t).map_const θ s₀
    have hsucc : mdpStrategyTransitionOp P σ t (mdpPolicyTransitionMatrix P (σ t) *ᵥ h) s₀ =
        mdpStrategyTransitionOp P σ (t + 1) h s₀ :=
      (congr_fun (mdpStrategyTransitionOp_succ P σ t h) s₀).symm
    simp only [map_add, Pi.add_apply, hconst, hsucc] at hmono; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
  have htel : ∑ t ∈ Finset.range T,
      (θ + mdpStrategyTransitionOp P σ t h s₀ - mdpStrategyTransitionOp P σ (t + 1) h s₀) =
      (T : ℝ) * θ + h s₀ - mdpStrategyTransitionOp P σ T h s₀ := by
    have hre (t : ℕ) : θ + mdpStrategyTransitionOp P σ t h s₀ -
        mdpStrategyTransitionOp P σ (t + 1) h s₀ =
        θ + (mdpStrategyTransitionOp P σ t h s₀ - mdpStrategyTransitionOp P σ (t + 1) h s₀) := by
      ring
    simp_rw [hre, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub' (fun t ↦ mdpStrategyTransitionOp P σ t h s₀) T,
      mdpStrategyTransitionOp_zero]; ring
  rwa [htel] at hsum

/-- **Markov-strategy Cesàro lower bound from CMDP dual inequality:** any dual triple
`(lamStar, θStar, hStar)` with `0 ≤ lamStar` lower-bounds the Cesàro `liminf` Lagrangian cost of
every nonstationary Markov strategy `σ`, and whenever the strategy's Cesàro `limsup` constraint
cost is at most `c_max`, its Cesàro `liminf` primary cost is at least `θStar - lamStar * c_max`. -/
theorem le_liminf_cesaro_of_dual_ineq [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {c₀ c₁ : S → A → ℝ} {c_max lamStar θStar : ℝ} {hStar : S → ℝ}
    (hlam : 0 ≤ lamStar)
    (hdual : ∀ s a, θStar + hStar s ≤ c₀ s a + lamStar * c₁ s a + ∑ s', P s a s' * hStar s')
    {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ) (s₀ : S) :
    (θStar ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t
          (mdpPolicyCost (c₀ + lamStar • c₁) (σ t)) s₀) atTop) ∧
    (Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t
          (mdpPolicyCost c₁ (σ t)) s₀) atTop ≤ c_max →
      θStar - lamStar * c_max ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t
          (mdpPolicyCost c₀ (σ t)) s₀) atTop) := by
  have : Nonempty A := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (by rw [(hσ 0).row_sum s₀]; exact one_ne_zero))
  let cL : S → A → ℝ := c₀ + lamStar • c₁
  let gL : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) *
    ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost cL (σ t)) s₀
  let g₀ : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) *
    ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost c₀ (σ t)) s₀
  let g₁ : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) *
    ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost c₁ (σ t)) s₀
  have hBddL := isBoundedUnder_cesaro_mdpStrategyTransitionOp hP cL hσ s₀
  have hBdd₀ := isBoundedUnder_cesaro_mdpStrategyTransitionOp hP c₀ hσ s₀
  have hBdd₁ := isBoundedUnder_cesaro_mdpStrategyTransitionOp hP c₁ hσ s₀
  have hdual_cL : ∀ s a, θStar + hStar s ≤ cL s a + ∑ s', P s a s' * hStar s' := fun s a ↦ by
    simpa only [cL, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdual s a
  have hgL_low : ∀ T : ℕ, 1 ≤ T → θStar - 2 * ‖hStar‖ / (T : ℝ) ≤ gL T := fun T hT1 ↦ by
    have htel := sum_mdpStrategyTransitionOp_ge_of_dual_ineq hP hdual_cL hσ T s₀
    have hB (u : S) : |hStar u| ≤ ‖hStar‖ := Real.norm_eq_abs (hStar u) ▸ norm_le_pi_norm hStar u
    have h2 := (isMarkovExpectationOp_strategy_local hP hσ T).abs_apply_le hB s₀
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
    have hlow : (T : ℝ) * θStar - 2 * ‖hStar‖ ≤
        ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost cL (σ t)) s₀ := by
      linarith [(abs_le.mp (hB s₀)).1, (abs_le.mp h2).2]
    exact (by field_simp [hTpos.ne'] :
      θStar - 2 * ‖hStar‖ / (T : ℝ) = (1 / (T : ℝ)) * ((T : ℝ) * θStar - 2 * ‖hStar‖)).trans_le
      (mul_le_mul_of_nonneg_left hlow (by positivity))
  have hlim_err : Tendsto (fun T : ℕ ↦ θStar - 2 * ‖hStar‖ / (T : ℝ)) atTop (𝓝 θStar) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := θStar)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖hStar‖))
  have hpart1 : θStar ≤ Filter.liminf gL atTop := by
    refine le_of_forall_lt fun b hb ↦ lt_of_lt_of_le (by linarith : b < θStar - (θStar - b) / 2)
      (le_liminf_of_le hBddL.1.isCoboundedUnder_ge ?_)
    filter_upwards [hlim_err.eventually (eventually_gt_nhds (by linarith :
      θStar - (θStar - b) / 2 < θStar)), eventually_ge_atTop 1] with T hT hT1
    exact hT.le.trans (hgL_low T hT1)
  refine ⟨hpart1, fun hsup ↦ ?_⟩
  have hlin (T : ℕ) : gL T = g₀ T + lamStar * g₁ T := by
    have hterm (t : ℕ) :
        mdpStrategyTransitionOp P σ t (mdpPolicyCost cL (σ t)) s₀ =
          mdpStrategyTransitionOp P σ t (mdpPolicyCost c₀ (σ t)) s₀ +
            lamStar * mdpStrategyTransitionOp P σ t (mdpPolicyCost c₁ (σ t)) s₀ := by
      have hcost : mdpPolicyCost cL (σ t) =
          mdpPolicyCost c₀ (σ t) + lamStar • mdpPolicyCost c₁ (σ t) := by
        ext u; simp only [mdpPolicyCost_apply, cL, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hcost, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [gL, g₀, g₁, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hg0 : gL = g₀ := funext fun T ↦ by simpa using hlin T
    rw [zero_mul, sub_zero]; change θStar ≤ Filter.liminf g₀ atTop; rwa [← hg0]
  · refine le_of_forall_lt fun b hb ↦ ?_
    set δ : ℝ := (θStar - lamStar * c_max - b) / 3 with hδ_def
    have hδ_pos : 0 < δ := by linarith
    refine lt_of_lt_of_le (by linarith : b < b + δ)
      (le_liminf_of_le hBdd₀.1.isCoboundedUnder_ge ?_)
    have hevL : ∀ᶠ T : ℕ in atTop, θStar - δ ≤ gL T := by
      filter_upwards [hlim_err.eventually (eventually_gt_nhds (by linarith : θStar - δ < θStar)),
        eventually_ge_atTop 1] with T hT hT1
      exact hT.le.trans (hgL_low T hT1)
    have hev₁ : ∀ᶠ T : ℕ in atTop, g₁ T < c_max + δ / lamStar :=
      eventually_lt_of_limsup_lt
        (lt_of_le_of_lt hsup (lt_add_of_pos_right c_max (div_pos hδ_pos hlam_pos))) hBdd₁.1
    filter_upwards [hevL, hev₁] with T hTL hT1
    have hmul : lamStar * g₁ T < lamStar * c_max + δ := by
      have := mul_lt_mul_of_pos_left hT1 hlam_pos
      rwa [mul_add, mul_div_cancel₀ _ hlam_pos.ne'] at this
    linarith [hlin T]

end CMDPStrongDuality

/-! ### Part 4: Optimal Mixture of Two Deterministic Policies (Beutler & Ross 1985, Thm. 4.4) -/

section TwoPolicyMixture

variable {S A : Type*}

private lemma isCompact_primalFeasibleSet_occupancy [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) :
    IsCompact (LinearProgramming.primalFeasibleSet (unichainOccupancyLPMatrix P) (1 : S → ℝ)) := by
  have hsub : LinearProgramming.primalFeasibleSet (unichainOccupancyLPMatrix P) (1 : S → ℝ) ⊆
      Set.pi Set.univ fun _ : S × A ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx sa _
    obtain ⟨hx_nn, _, hx_sum⟩ := (isOccupancyMeasure_iff hP x).mp hx
    exact ⟨hx_nn sa,
      (Finset.single_le_sum (fun b _ ↦ hx_nn b) (Finset.mem_univ sa)).trans_eq hx_sum⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (LinearProgramming.isClosed_primalFeasibleSet _ _) hsub

private lemma extremePoints_minFace_subset {n : Type*} [Fintype n]
    {K : Set (n → ℝ)} {v : n → ℝ} {m : ℝ} (hmin : ∀ x ∈ K, m ≤ v ⬝ᵥ x) :
    ({x ∈ K | v ⬝ᵥ x = m}).extremePoints ℝ ⊆ K.extremePoints ℝ := by
  intro e ⟨⟨heK, hem⟩, he_ext⟩
  refine ⟨heK, fun x hxK y hyK ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hlin : a * (v ⬝ᵥ x) + b * (v ⬝ᵥ y) = m := by
    have h1 : v ⬝ᵥ (a • x + b • y) = m := hcomb.symm ▸ hem
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using h1
  have hm_id : a * m + b * m = m := by rw [← add_mul, hab, one_mul]
  have hxm : v ⬝ᵥ x = m := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne (hmin x hxK) (Ne.symm hne)) ha,
      mul_le_mul_of_nonneg_left (hmin y hyK) hb.le]
  have hym : v ⬝ᵥ y = m := by
    by_contra hne
    linarith [mul_le_mul_of_nonneg_left (hmin x hxK) ha.le,
      mul_lt_mul_of_pos_left (lt_of_le_of_ne (hmin y hyK) (Ne.symm hne)) hb]
  exact he_ext ⟨hxK, hxm⟩ ⟨hyK, hym⟩ ⟨a, b, ha, hb, hab, hcomb⟩

private lemma exists_extremePoint_minimizer_of_isCompact {n : Type*} [Fintype n]
    {K : Set (n → ℝ)} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (v : n → ℝ) :
    ∃ e ∈ K.extremePoints ℝ, ∀ x ∈ K, v ⬝ᵥ e ≤ v ⬝ᵥ x := by
  have hcont : Continuous (fun x : n → ℝ ↦ v ⬝ᵥ x) := by
    simp only [dotProduct]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  let F : Set (n → ℝ) := {x ∈ K | v ⬝ᵥ x = v ⬝ᵥ x₀}
  have hF_comp : IsCompact F :=
    hK_comp.of_isClosed_subset (hK_comp.isClosed.inter (isClosed_eq hcont continuous_const))
      fun _ hx ↦ hx.1
  obtain ⟨e, heF⟩ := hF_comp.extremePoints_nonempty ⟨x₀, hx₀K, rfl⟩
  exact ⟨e, extremePoints_minFace_subset (fun x hx ↦ hx₀_min hx) heF,
    fun x hx ↦ heF.1.2.symm ▸ hx₀_min hx⟩

/-- **Optimal mixture of two deterministic policies (Beutler & Ross 1985, Thm. 4.4):** every
feasible finite single-constraint average-cost CMDP has an optimal stationary randomized policy
`(μStar, πStar)` whose occupancy measure is a convex combination of two Lagrangian-optimal
deterministic stationary policies `(μMinus, dMinus)` and `(μPlus, dPlus)`. In particular, at every
recurrent state `s` (`0 < μStar s`), `πStar` assigns positive probability only to
`{dMinus s, dPlus s}`. -/
theorem exists_optimal_mixture_of_two_deterministic_policies [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c₀ c₁ : S → A → ℝ) (c_max : ℝ)
    (hfeas : ∃ x, IsOccupancyMeasure P x ∧ Function.uncurry c₁ ⬝ᵥ x ≤ c_max) :
    ∃ (lamStar η : ℝ) (dMinus dPlus : S → A) (μMinus μPlus μStar : S → ℝ) (πStar : Matrix S A ℝ),
      (0 ≤ lamStar ∧ 0 ≤ η ∧ η ≤ 1) ∧
      (IsProbDist μMinus ∧
        IsStationaryMeasure (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dMinus))
          μMinus) ∧
      (IsProbDist μPlus ∧
        IsStationaryMeasure (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dPlus))
          μPlus) ∧
      (IsProbDist μStar ∧ IsStochasticMatrix πStar ∧
        IsStationaryMeasure (mdpPolicyTransitionMatrix P πStar) μStar) ∧
      stationaryOccupancy μStar πStar =
        η • stationaryOccupancy μMinus (deterministicPolicyMatrix dMinus) +
          (1 - η) • stationaryOccupancy μPlus (deterministicPolicyMatrix dPlus) ∧
      (Function.uncurry c₀ + lamStar • Function.uncurry c₁) ⬝ᵥ
          stationaryOccupancy μMinus (deterministicPolicyMatrix dMinus) - lamStar * c_max =
        cmdpLagrangianDualVal P c₀ c₁ c_max lamStar ∧
      (Function.uncurry c₀ + lamStar • Function.uncurry c₁) ⬝ᵥ
          stationaryOccupancy μPlus (deterministicPolicyMatrix dPlus) - lamStar * c_max =
        cmdpLagrangianDualVal P c₀ c₁ c_max lamStar ∧
      (Function.uncurry c₁ ⬝ᵥ stationaryOccupancy μStar πStar ≤ c_max ∧
        lamStar * (Function.uncurry c₁ ⬝ᵥ stationaryOccupancy μStar πStar - c_max) = 0) ∧
      IsLeast ((Function.uncurry c₀ ⬝ᵥ ·) ''
        {x | IsOccupancyMeasure P x ∧ Function.uncurry c₁ ⬝ᵥ x ≤ c_max})
        (Function.uncurry c₀ ⬝ᵥ stationaryOccupancy μStar πStar) ∧
      (∀ s a, 0 < μStar s → 0 < πStar s a → a = dMinus s ∨ a = dPlus s) := by
  obtain ⟨xStar, lamStar, θStar, hStar, hxStar_feas, hlam_nn, hdual, hcs, hobj_eq, hleast,
    _⟩ := cmdp_strong_duality_of_feasible hP c₀ c₁ c_max hfeas
  let Ω : Set (S × A → ℝ) :=
    LinearProgramming.primalFeasibleSet (unichainOccupancyLPMatrix P) (1 : S → ℝ)
  let cL : S × A → ℝ := Function.uncurry c₀ + lamStar • Function.uncurry c₁
  have hθ_le : ∀ x ∈ Ω, θStar ≤ cL ⬝ᵥ x := fun x hx ↦ by
    have hdual' : ∀ s a, θStar + hStar s ≤
        (c₀ + lamStar • c₁) s a + ∑ s', P s a s' * hStar s' := fun s a ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdual s a
    have hle := le_dotProduct_of_dual_ineq hP hdual' hx
    have hfun : Function.uncurry (c₀ + lamStar • c₁) = cL := by
      ext ⟨s, a⟩; simp [cL, Pi.add_apply, Pi.smul_apply]
    rwa [hfun] at hle
  have hxStar_L : cL ⬝ᵥ xStar = θStar := by
    have hlin : cL ⬝ᵥ xStar = Function.uncurry c₀ ⬝ᵥ xStar +
        lamStar * (Function.uncurry c₁ ⬝ᵥ xStar) := by
      simp only [cL, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  have hdualVal_eq : cmdpLagrangianDualVal P c₀ c₁ c_max lamStar = θStar - lamStar * c_max := by
    rw [cmdpLagrangianDualVal_def]
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨xStar, hxStar_feas.1, rfl⟩⟩
      (by rintro _ ⟨x, hx, rfl⟩; linarith [hθ_le x hx]))
    have hbdd : BddBelow ((fun x ↦ cL ⬝ᵥ x - lamStar * c_max) '' {x | IsOccupancyMeasure P x}) :=
      ⟨θStar - lamStar * c_max, by rintro _ ⟨x, hx, rfl⟩; linarith [hθ_le x hx]⟩
    linarith [csInf_le hbdd ⟨xStar, hxStar_feas.1, rfl⟩]
  let F : Set (S × A → ℝ) := {x ∈ Ω | cL ⬝ᵥ x = θStar}
  have hΩ_comp : IsCompact Ω := isCompact_primalFeasibleSet_occupancy hP
  have hΩ_conv : Convex ℝ Ω := LinearProgramming.convex_primalFeasibleSet _ _
  have hcL_cont : Continuous (fun x : S × A → ℝ ↦ cL ⬝ᵥ x) := by
    simp only [dotProduct]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hF_comp : IsCompact F :=
    hΩ_comp.of_isClosed_subset (hΩ_comp.isClosed.inter (isClosed_eq hcL_cont continuous_const))
      fun _ hx ↦ hx.1
  have hF_conv : Convex ℝ F := fun x hx y hy a b ha hb hab ↦
    ⟨hΩ_conv hx.1 hy.1 ha hb hab, by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2,
        ← add_mul, hab, one_mul]⟩
  obtain ⟨ePlus, hePlus_Fext, hePlus_min⟩ :=
    exists_extremePoint_minimizer_of_isCompact hF_comp ⟨xStar, hxStar_feas.1, hxStar_L⟩
      (Function.uncurry c₁)
  obtain ⟨eMinus, heMinus_Fext, heMinus_max_neg⟩ :=
    exists_extremePoint_minimizer_of_isCompact hF_comp ⟨xStar, hxStar_feas.1, hxStar_L⟩
      (-Function.uncurry c₁)
  have hePlus_le : Function.uncurry c₁ ⬝ᵥ ePlus ≤ Function.uncurry c₁ ⬝ᵥ xStar :=
    hePlus_min xStar ⟨hxStar_feas.1, hxStar_L⟩
  have heMinus_ge : Function.uncurry c₁ ⬝ᵥ xStar ≤ Function.uncurry c₁ ⬝ᵥ eMinus := by
    have h := heMinus_max_neg xStar ⟨hxStar_feas.1, hxStar_L⟩; simp only [neg_dotProduct] at h
    linarith
  obtain ⟨dMinus, μMinus, hμMinus_prob, hμMinus_stat, heMinus_eq⟩ :=
    exists_deterministic_of_mem_extremePoints_isOccupancyMeasure hP
      (extremePoints_minFace_subset hθ_le heMinus_Fext)
  obtain ⟨dPlus, μPlus, hμPlus_prob, hμPlus_stat, hePlus_eq⟩ :=
    exists_deterministic_of_mem_extremePoints_isOccupancyMeasure hP
      (extremePoints_minFace_subset hθ_le hePlus_Fext)
  let vMinus : ℝ := Function.uncurry c₁ ⬝ᵥ eMinus
  let vPlus : ℝ := Function.uncurry c₁ ⬝ᵥ ePlus
  let vStar : ℝ := Function.uncurry c₁ ⬝ᵥ xStar
  let η : ℝ := if vMinus = vPlus then 1 else (vStar - vPlus) / (vMinus - vPlus)
  have hη_bounds : 0 ≤ η ∧ η ≤ 1 := by
    dsimp only [η]; split_ifs with hEq
    · constructor <;> norm_num
    · have hpos : 0 < vMinus - vPlus :=
        sub_pos.mpr (lt_of_le_of_ne (hePlus_le.trans heMinus_ge) (Ne.symm hEq))
      exact ⟨div_nonneg (sub_nonneg.mpr hePlus_le) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right heMinus_ge vPlus)⟩
  have hη_match : η * vMinus + (1 - η) * vPlus = vStar := by
    dsimp only [η]; split_ifs with hEq
    · have : vStar = vMinus := le_antisymm heMinus_ge (hEq ▸ hePlus_le); linarith
    · have hne : vMinus - vPlus ≠ 0 := sub_ne_zero.mpr hEq
      field_simp [hne]; ring
  let xMix : S × A → ℝ := η • eMinus + (1 - η) • ePlus
  have hxMix_F : xMix ∈ F :=
    hF_conv heMinus_Fext.1 hePlus_Fext.1 hη_bounds.1 (sub_nonneg.mpr hη_bounds.2)
      (add_sub_cancel _ _)
  have hxMix_c₁ : Function.uncurry c₁ ⬝ᵥ xMix = vStar := by
    simp only [xMix, dotProduct_add, dotProduct_smul, smul_eq_mul]; exact hη_match
  have hxMix_c₀ : Function.uncurry c₀ ⬝ᵥ xMix = Function.uncurry c₀ ⬝ᵥ xStar := by
    have hL_mix : Function.uncurry c₀ ⬝ᵥ xMix + lamStar * (Function.uncurry c₁ ⬝ᵥ xMix) =
        θStar := by simpa only [cL, add_dotProduct, smul_dotProduct, smul_eq_mul] using hxMix_F.2
    have hL_star : Function.uncurry c₀ ⬝ᵥ xStar + lamStar * vStar = θStar := by
      simpa only [cL, add_dotProduct, smul_dotProduct, smul_eq_mul] using hxStar_L
    rw [hxMix_c₁] at hL_mix; linarith
  obtain ⟨μStar, πStar, hμStar_prob, hπStar, hμStar_stat, hoccStar, hposStar⟩ :=
    exists_stationary_policy_of_isOccupancyMeasure hP hxMix_F.1
  have hsuppStar : ∀ s a, 0 < μStar s → 0 < πStar s a → a = dMinus s ∨ a = dPlus s := by
    intro s a hμs hπsa; by_contra hneither; push Not at hneither
    have hm0 : eMinus (s, a) = 0 := by
      rw [heMinus_eq, stationaryOccupancy_apply,
        deterministicPolicyMatrix_apply_of_ne dMinus (Ne.symm hneither.1), mul_zero]
    have hp0 : ePlus (s, a) = 0 := by
      rw [hePlus_eq, stationaryOccupancy_apply,
        deterministicPolicyMatrix_apply_of_ne dPlus (Ne.symm hneither.2), mul_zero]
    have hmix0 : xMix (s, a) = 0 := by simp [xMix, Pi.add_apply, Pi.smul_apply, hm0, hp0]
    linarith [hposStar s a hμs hπsa]
  refine ⟨lamStar, η, dMinus, dPlus, μMinus, μPlus, μStar, πStar,
    ⟨hlam_nn, hη_bounds.1, hη_bounds.2⟩, ⟨hμMinus_prob, hμMinus_stat⟩, ⟨hμPlus_prob, hμPlus_stat⟩,
    ⟨hμStar_prob, hπStar, hμStar_stat⟩, by rw [hoccStar, ← heMinus_eq, ← hePlus_eq],
    by rw [← heMinus_eq, hdualVal_eq]; linarith [heMinus_Fext.1.2],
    by rw [← hePlus_eq, hdualVal_eq]; linarith [hePlus_Fext.1.2],
    ⟨by rw [hoccStar, hxMix_c₁]; exact hxStar_feas.2, by rw [hoccStar, hxMix_c₁]; exact hcs⟩,
    by rw [hoccStar, hxMix_c₀]; exact hleast, hsuppStar⟩

/-- **Unichain specialization of the optimal two-policy mixture theorem:** in a unichain finite
MDP, every feasible single-constraint average-cost CMDP admits an optimal stationary randomized
policy `πStar` whose primary and constraint `policyAverageCost` values are convex combinations of
two Lagrangian-optimal deterministic rules `dMinus` and `dPlus`, and whose recurrent action support
at each state is contained in `{dMinus s, dPlus s}`. -/
theorem exists_optimal_mixture_of_two_deterministic_policies_unichain [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c₀ c₁ : S → A → ℝ) (c_max : ℝ)
    (hfeas : ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      policyAverageCost c₁ (hU.isUnichain_stochastic hπ) ≤ c_max) :
    ∃ (lamStar η : ℝ) (dMinus dPlus : S → A) (πStar : Matrix S A ℝ)
      (hπStar : IsStochasticMatrix πStar),
      (0 ≤ lamStar ∧ 0 ≤ η ∧ η ≤ 1) ∧
      policyAverageCost c₀ (hU.isUnichain_stochastic hπStar) =
        η * policyAverageCost c₀ (hU.isUnichain_deterministic dMinus) +
          (1 - η) * policyAverageCost c₀ (hU.isUnichain_deterministic dPlus) ∧
      policyAverageCost c₁ (hU.isUnichain_stochastic hπStar) =
        η * policyAverageCost c₁ (hU.isUnichain_deterministic dMinus) +
          (1 - η) * policyAverageCost c₁ (hU.isUnichain_deterministic dPlus) ∧
      policyAverageCost (c₀ + lamStar • c₁) (hU.isUnichain_deterministic dMinus) =
        optimalAverageCost hU (c₀ + lamStar • c₁) ∧
      policyAverageCost (c₀ + lamStar • c₁) (hU.isUnichain_deterministic dPlus) =
        optimalAverageCost hU (c₀ + lamStar • c₁) ∧
      (policyAverageCost c₁ (hU.isUnichain_stochastic hπStar) ≤ c_max ∧
        lamStar * (policyAverageCost c₁ (hU.isUnichain_stochastic hπStar) - c_max) = 0) ∧
      (∀ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        policyAverageCost c₁ (hU.isUnichain_stochastic hπ) ≤ c_max →
        policyAverageCost c₀ (hU.isUnichain_stochastic hπStar) ≤
          policyAverageCost c₀ (hU.isUnichain_stochastic hπ)) ∧
      (∀ s a, 0 < policyStationary (hU.isUnichain_stochastic hπStar) s →
        0 < πStar s a → a = dMinus s ∨ a = dPlus s) := by
  have : Nonempty S := hU.nonempty_state
  have hP : IsMDPTransitionKernel P := hU.isMDPTransitionKernel
  have hfeas_occ : ∃ x, IsOccupancyMeasure P x ∧ Function.uncurry c₁ ⬝ᵥ x ≤ c_max := by
    obtain ⟨π, hπ, hc₁⟩ := hfeas
    exact ⟨policyStateActionOccupancy (hU.isUnichain_stochastic hπ),
      isPrimalFeasible_policyStateActionOccupancy hP hπ (hU.isUnichain_stochastic hπ),
      by rwa [dotProduct_policyStateActionOccupancy]⟩
  obtain ⟨lamStar, η, dMinus, dPlus, μMinus, μPlus, μStar, πStar,
    ⟨hlam, hη0, hη1⟩, ⟨hμM_prob, hμM_stat⟩, ⟨hμP_prob, hμP_stat⟩,
    ⟨hμS_prob, hπStar, hμS_stat⟩, hmix, hoptM, hoptP, ⟨hc₁_le, hcs⟩, hleast, hsupp⟩ :=
    exists_optimal_mixture_of_two_deterministic_policies hP c₀ c₁ c_max hfeas_occ
  have hμM_eq := eq_policyStationary (hU.isUnichain_deterministic dMinus) hμM_prob hμM_stat
  have hμP_eq := eq_policyStationary (hU.isUnichain_deterministic dPlus) hμP_prob hμP_stat
  have hμS_eq := eq_policyStationary (hU.isUnichain_stochastic hπStar) hμS_prob hμS_stat
  have hoccM : stationaryOccupancy μMinus (deterministicPolicyMatrix dMinus) =
      policyStateActionOccupancy (hU.isUnichain_deterministic dMinus) := by
    ext sa; simp [stationaryOccupancy_apply, policyStateActionOccupancy_apply, hμM_eq]
  have hoccP : stationaryOccupancy μPlus (deterministicPolicyMatrix dPlus) =
      policyStateActionOccupancy (hU.isUnichain_deterministic dPlus) := by
    ext sa; simp [stationaryOccupancy_apply, policyStateActionOccupancy_apply, hμP_eq]
  have hoccS : stationaryOccupancy μStar πStar =
      policyStateActionOccupancy (hU.isUnichain_stochastic hπStar) := by
    ext sa; simp [stationaryOccupancy_apply, policyStateActionOccupancy_apply, hμS_eq]
  have hdot_mix (c : S → A → ℝ) :
      policyAverageCost c (hU.isUnichain_stochastic hπStar) =
        η * policyAverageCost c (hU.isUnichain_deterministic dMinus) +
          (1 - η) * policyAverageCost c (hU.isUnichain_deterministic dPlus) := by
    rw [← dotProduct_policyStateActionOccupancy c (hU.isUnichain_stochastic hπStar),
      ← hoccS, hmix, hoccM, hoccP, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul,
      dotProduct_policyStateActionOccupancy c (hU.isUnichain_deterministic dMinus),
      dotProduct_policyStateActionOccupancy c (hU.isUnichain_deterministic dPlus)]
  have hfun_cL : Function.uncurry c₀ + lamStar • Function.uncurry c₁ =
      Function.uncurry (c₀ + lamStar • c₁) := by
    ext ⟨s, a⟩; simp [Pi.add_apply, Pi.smul_apply]
  have hdual_eq_opt : cmdpLagrangianDualVal P c₀ c₁ c_max lamStar =
      optimalAverageCost hU (c₀ + lamStar • c₁) - lamStar * c_max := by
    rw [cmdpLagrangianDualVal_def]; simp_rw [hfun_cL]
    have hlu := isLeast_dotProduct_unichainOccupancyLP hU (c₀ + lamStar • c₁)
    have hls : IsLeast ((fun x ↦ Function.uncurry (c₀ + lamStar • c₁) ⬝ᵥ x - lamStar * c_max) ''
        {x | IsOccupancyMeasure P x})
        (optimalAverageCost hU (c₀ + lamStar • c₁) - lamStar * c_max) :=
      ⟨let ⟨x, hx, hxv⟩ := hlu.1; ⟨x, hx, by linarith⟩,
        by rintro _ ⟨x, hx, rfl⟩; linarith [hlu.2 ⟨x, hx, rfl⟩]⟩
    exact hls.csInf_eq
  rw [hoccM, hfun_cL, dotProduct_policyStateActionOccupancy, hdual_eq_opt] at hoptM
  rw [hoccP, hfun_cL, dotProduct_policyStateActionOccupancy, hdual_eq_opt] at hoptP
  rw [hoccS, dotProduct_policyStateActionOccupancy] at hc₁_le hcs
  refine ⟨lamStar, η, dMinus, dPlus, πStar, hπStar, ⟨hlam, hη0, hη1⟩,
    hdot_mix c₀, hdot_mix c₁, by linarith, by linarith, ⟨hc₁_le, hcs⟩, ?_,
    fun s a hμs hπsa ↦ hsupp s a (hμS_eq ▸ hμs) hπsa⟩
  intro π hπ hc₁π
  have hle := hleast.2 ⟨policyStateActionOccupancy (hU.isUnichain_stochastic hπ),
    ⟨isPrimalFeasible_policyStateActionOccupancy hP hπ (hU.isUnichain_stochastic hπ),
      by rwa [dotProduct_policyStateActionOccupancy]⟩, rfl⟩
  dsimp only at hle
  rwa [hoccS, dotProduct_policyStateActionOccupancy, dotProduct_policyStateActionOccupancy] at hle

end TwoPolicyMixture

/-! ### Part 5: Discounted Value Iteration Stopping Criterion (Puterman Thm. 6.3.1) -/

section ValueIterationBounds

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

private lemma dist_fixedPoint_le_of_contracting {α : Type*} [MetricSpace α]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {T : α → α} (hT : ContractingWith ⟨γ, hγ₀⟩ T)
    {xstar : α} (hfix : T xstar = xstar) (x : α) :
    dist (T x) xstar ≤ (γ / (1 - γ)) * dist (T x) x := by
  have hstep : dist (T x) xstar ≤ γ * (dist (T x) x + dist (T x) xstar) := calc
    dist (T x) xstar = dist (T x) (T xstar) := by rw [hfix]
    _ ≤ γ * dist x xstar := hT.2.dist_le_mul x xstar
    _ ≤ γ * (dist x (T x) + dist (T x) xstar) :=
      mul_le_mul_of_nonneg_left (dist_triangle x (T x) xstar) hγ₀
    _ = γ * (dist (T x) x + dist (T x) xstar) := by rw [dist_comm x (T x)]
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  calc dist (T x) xstar = ((1 - γ) * dist (T x) xstar) / (1 - γ) := by field_simp [h1m.ne']
    _ ≤ (γ * dist (T x) x) / (1 - γ) := div_le_div_of_nonneg_right (by linarith) h1m.le
    _ = (γ / (1 - γ)) * dist (T x) x := by ring

/-- **A posteriori Bellman value-iteration error bound (Puterman Thm. 6.3.1(a)):** if the
one-step Bellman residual `‖T V - V‖_∞ ≤ δ`, then `‖T V - V*‖_∞ ≤ (γ / (1 - γ)) * δ`. -/
theorem abs_mdpOptimalValue_sub_le_of_vi_diff {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (V : S → ℝ)
    (hδ : ∀ s, |mdpBellmanValueOp P c γ V s - V s| ≤ δ) (s : S) :
    |mdpBellmanValueOp P c γ V s - mdpOptimalValue P c γ s| ≤ (γ / (1 - γ)) * δ := by
  have hdist_le : dist (mdpBellmanValueOp P c γ V) V ≤ δ :=
    (dist_pi_le_iff ((abs_nonneg _).trans (hδ s))).mpr fun u ↦ by rw [Real.dist_eq]; exact hδ u
  have hfp := dist_fixedPoint_le_of_contracting hγ₀ hγ₁
    (contractingWith_mdpBellmanValueOp hP c hγ₀ hγ₁)
    (mdpBellmanValueOp_mdpOptimalValue hP c hγ₀ hγ₁) V
  calc |mdpBellmanValueOp P c γ V s - mdpOptimalValue P c γ s|
      = dist (mdpBellmanValueOp P c γ V s) (mdpOptimalValue P c γ s) := (Real.dist_eq _ _).symm
    _ ≤ dist (mdpBellmanValueOp P c γ V) (mdpOptimalValue P c γ) := dist_le_pi_dist _ _ s
    _ ≤ (γ / (1 - γ)) * dist (mdpBellmanValueOp P c γ V) V := hfp
    _ ≤ (γ / (1 - γ)) * δ :=
      mul_le_mul_of_nonneg_left hdist_le (div_nonneg hγ₀ (sub_pos.mpr hγ₁).le)

/-- **Discounted value-iteration ε-optimality stopping criterion (Puterman Thm. 6.3.1(b)):** if
`‖T V - V‖_∞ < ε * (1 - γ) / (2 * γ)` and `d` is greedy with respect to `V`, then the deterministic
policy `d` is strictly `ε`-optimal at every state: `V^d(s) - V*(s) < ε`. -/
theorem mdpPolicyValue_greedy_sub_mdpOptimalValue_le_of_vi_diff {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ ε : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε : 0 < ε) (V : S → ℝ)
    (hdiff : ∀ s, |mdpBellmanValueOp P c γ V s - V s| < ε * (1 - γ) / (2 * γ))
    {d : S → A}
    (hd : ∀ s, c s (d s) + γ * ∑ s', P s (d s) s' * V s' = mdpBellmanValueOp P c γ V s) (s : S) :
    mdpPolicyValue P c γ (deterministicPolicyMatrix d) s - mdpOptimalValue P c γ s < ε := by
  let πd : Matrix S A ℝ := deterministicPolicyMatrix d
  let T : (S → ℝ) → (S → ℝ) := mdpBellmanValueOp P c γ
  let Td : (S → ℝ) → (S → ℝ) := mdpPolicyBellmanOp P c γ πd
  have hTdV : Td V = T V := by
    ext u
    simp only [Td, T, πd, mdpPolicyBellmanOp_apply, mdpPolicyCost_deterministicPolicyMatrix,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix]; exact hd u
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hdist_lt : dist (T V) V < ε * (1 - γ) / (2 * γ) :=
    (dist_pi_lt_iff (by positivity)).mpr fun u ↦ by rw [Real.dist_eq]; exact hdiff u
  have hfp_opt := dist_fixedPoint_le_of_contracting hγ₀.le hγ₁
    (contractingWith_mdpBellmanValueOp hP c hγ₀.le hγ₁)
    (mdpBellmanValueOp_mdpOptimalValue hP c hγ₀.le hγ₁) V
  have hfp_pol := dist_fixedPoint_le_of_contracting hγ₀.le hγ₁
    (contractingWith_mdpPolicyBellmanOp hP c hγ₀.le hγ₁
      (isStochasticMatrix_deterministicPolicyMatrix d))
    (mdpPolicyBellmanOp_mdpPolicyValue hP c hγ₀.le hγ₁
      (isStochasticMatrix_deterministicPolicyMatrix d)) V
  change dist (Td V) (mdpPolicyValue P c γ πd) ≤ (γ / (1 - γ)) * dist (Td V) V at hfp_pol
  rw [hTdV] at hfp_pol
  have hdist_sub : dist (mdpPolicyValue P c γ πd) (mdpOptimalValue P c γ) ≤
      (2 * γ / (1 - γ)) * dist (T V) V := calc
    dist (mdpPolicyValue P c γ πd) (mdpOptimalValue P c γ)
        ≤ dist (mdpPolicyValue P c γ πd) (T V) + dist (T V) (mdpOptimalValue P c γ) :=
          dist_triangle _ _ _
    _ = dist (T V) (mdpPolicyValue P c γ πd) + dist (T V) (mdpOptimalValue P c γ) := by
          rw [dist_comm]
    _ ≤ (γ / (1 - γ)) * dist (T V) V + (γ / (1 - γ)) * dist (T V) V := add_le_add hfp_pol hfp_opt
    _ = (2 * γ / (1 - γ)) * dist (T V) V := by ring
  have hstrict : (2 * γ / (1 - γ)) * dist (T V) V < ε := by
    have hmul := mul_lt_mul_of_pos_left hdist_lt (by positivity : 0 < 2 * γ / (1 - γ))
    rwa [show (2 * γ / (1 - γ)) * (ε * (1 - γ) / (2 * γ)) = ε by
      field_simp [h1m.ne', hγ₀.ne']] at hmul
  calc mdpPolicyValue P c γ πd s - mdpOptimalValue P c γ s
      ≤ |mdpPolicyValue P c γ πd s - mdpOptimalValue P c γ s| := le_abs_self _
    _ = dist (mdpPolicyValue P c γ πd s) (mdpOptimalValue P c γ s) := (Real.dist_eq _ _).symm
    _ ≤ dist (mdpPolicyValue P c γ πd) (mdpOptimalValue P c γ) := dist_le_pi_dist _ _ s
    _ ≤ (2 * γ / (1 - γ)) * dist (T V) V := hdist_sub
    _ < ε := hstrict

end ValueIterationBounds

/-! ### Part 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma absorbentUnichainMDP_occupancy_eq (x : Fin 2 × Bool → ℝ)
    (hx : IsOccupancyMeasure absorbentUnichainMDP x) :
    x (0, false) = 0 ∧ x (0, true) = 0 ∧
      0 ≤ x (1, false) ∧ 0 ≤ x (1, true) ∧ x (1, false) + x (1, true) = 1 := by
  obtain ⟨hx_nn, hx_flow, hx_sum⟩ :=
    (isOccupancyMeasure_iff isMDPTransitionKernel_absorbentUnichainMDP x).mp hx
  have hflow0 := hx_flow 0
  simp only [Fin.sum_univ_two, Fintype.sum_bool, absorbentUnichainMDP_apply] at hflow0
  norm_num at hflow0
  have h0f : x (0, false) = 0 := by linarith [hx_nn (0, false), hx_nn (0, true)]
  have h0t : x (0, true) = 0 := by linarith [hx_nn (0, false), hx_nn (0, true)]
  rw [Fintype.sum_prod_type] at hx_sum
  simp only [Fin.sum_univ_two, Fintype.sum_bool, h0f, h0t] at hx_sum
  exact ⟨h0f, h0t, hx_nn (1, false), hx_nn (1, true), by linarith⟩

/-- **Sharp `[Nontrivial]` strict-mixture witness:** on `absorbentUnichainMDP` with primary cost
`paramSwitchBaseCost`, constraint cost `paramSwitchPerturbCost`, and budget `c_max = 1 / 2`, the
CMDP is feasible with optimal value `1 / 2`, strictly positive Lagrange multiplier `lamStar = 1`,
and unique optimal occupancy measure given by the strict half-and-half mixture (`η = 1 / 2`) of
the two deterministic policies `dMinus ≡ false` and `dPlus ≡ true`, strictly improving upon every
feasible deterministic policy. -/
theorem absorbentUnichainMDP_cmdp_strict_mixture_witness :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
    (∃ (lamStar η : ℝ) (dMinus dPlus : Fin 2 → Bool) (μMinus μPlus μStar : Fin 2 → ℝ)
        (πStar : Matrix (Fin 2) Bool ℝ),
      lamStar = 1 ∧ 0 < η ∧ η < 1 ∧
      IsProbDist μMinus ∧
      IsStationaryMeasure
        (mdpPolicyTransitionMatrix absorbentUnichainMDP (deterministicPolicyMatrix dMinus))
        μMinus ∧
      IsProbDist μPlus ∧
      IsStationaryMeasure
        (mdpPolicyTransitionMatrix absorbentUnichainMDP (deterministicPolicyMatrix dPlus))
        μPlus ∧
      IsProbDist μStar ∧ IsStochasticMatrix πStar ∧
      IsStationaryMeasure (mdpPolicyTransitionMatrix absorbentUnichainMDP πStar) μStar ∧
      stationaryOccupancy μStar πStar =
        η • stationaryOccupancy μMinus (deterministicPolicyMatrix dMinus) +
          (1 - η) • stationaryOccupancy μPlus (deterministicPolicyMatrix dPlus) ∧
      Function.uncurry paramSwitchPerturbCost ⬝ᵥ stationaryOccupancy μStar πStar = 1 / 2 ∧
      Function.uncurry paramSwitchBaseCost ⬝ᵥ stationaryOccupancy μStar πStar = 1 / 2 ∧
      IsLeast ((Function.uncurry paramSwitchBaseCost ⬝ᵥ ·) ''
        {x | IsOccupancyMeasure absorbentUnichainMDP x ∧
          Function.uncurry paramSwitchPerturbCost ⬝ᵥ x ≤ 1 / 2}) (1 / 2) ∧
      IsGreatest (cmdpLagrangianDualVal absorbentUnichainMDP paramSwitchBaseCost
        paramSwitchPerturbCost (1 / 2) '' Set.Ici (0 : ℝ)) (1 / 2)) ∧
    (∀ (d : Fin 2 → Bool) (μ : Fin 2 → ℝ),
      IsProbDist μ →
      IsStationaryMeasure
        (mdpPolicyTransitionMatrix absorbentUnichainMDP (deterministicPolicyMatrix d)) μ →
      Function.uncurry paramSwitchPerturbCost ⬝ᵥ
          stationaryOccupancy μ (deterministicPolicyMatrix d) ≤ 1 / 2 →
      1 ≤ Function.uncurry paramSwitchBaseCost ⬝ᵥ
          stationaryOccupancy μ (deterministicPolicyMatrix d)) := by
  let μ1 : Fin 2 → ℝ := fun s ↦ if s = 1 then 1 else 0
  let dF : Fin 2 → Bool := fun _ ↦ false
  let dT : Fin 2 → Bool := fun _ ↦ true
  let πHalf : Matrix (Fin 2) Bool ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
  have hμ1_prob : IsProbDist μ1 := isProbDist_iff.mpr
    ⟨fun s ↦ by fin_cases s <;> norm_num [μ1], by simp [μ1]⟩
  have hπHalf : IsStochasticMatrix πHalf := (isStochasticMatrix_iff πHalf).mpr
    ⟨fun _ _ ↦ by norm_num [πHalf], fun _ ↦ by simp [πHalf]⟩
  have hstat_any (π : Matrix (Fin 2) Bool ℝ) (hπ : IsStochasticMatrix π) :
      IsStationaryMeasure (mdpPolicyTransitionMatrix absorbentUnichainMDP π) μ1 := by
    rw [isStationaryMeasure_iff]; ext i
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · simp [μ1, mdpPolicyTransitionMatrix_apply, absorbentUnichainMDP_apply]
    · simp only [μ1, mdpPolicyTransitionMatrix_apply, absorbentUnichainMDP_apply]; norm_num
      simpa [Fintype.sum_bool] using hπ.row_sum 1
  have hstatF := hstat_any _ (isStochasticMatrix_deterministicPolicyMatrix dF)
  have hstatT := hstat_any _ (isStochasticMatrix_deterministicPolicyMatrix dT)
  have hstatHalf := hstat_any πHalf hπHalf
  have hoccHalf : IsOccupancyMeasure absorbentUnichainMDP (stationaryOccupancy μ1 πHalf) :=
    isOccupancyMeasure_stationaryOccupancy isMDPTransitionKernel_absorbentUnichainMDP
      hμ1_prob hπHalf hstatHalf
  have hmix : stationaryOccupancy μ1 πHalf =
      ((1 : ℝ) / 2) • stationaryOccupancy μ1 (deterministicPolicyMatrix dF) +
        (1 - (1 : ℝ) / 2) • stationaryOccupancy μ1 (deterministicPolicyMatrix dT) := by
    ext ⟨s, a⟩
    fin_cases s <;> cases a <;>
      simp [stationaryOccupancy_apply, μ1, πHalf, dF, dT, deterministicPolicyMatrix_apply]
    norm_num
  have hc0_half : Function.uncurry paramSwitchBaseCost ⬝ᵥ stationaryOccupancy μ1 πHalf = 1 / 2 := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp [stationaryOccupancy_apply, μ1, πHalf, paramSwitchBaseCost_apply]
  have hc1_half :
      Function.uncurry paramSwitchPerturbCost ⬝ᵥ stationaryOccupancy μ1 πHalf = 1 / 2 := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp [stationaryOccupancy_apply, μ1, πHalf, paramSwitchPerturbCost_apply]
  have hdot_eval (x : Fin 2 × Bool → ℝ) (hx : IsOccupancyMeasure absorbentUnichainMDP x) :
      Function.uncurry paramSwitchBaseCost ⬝ᵥ x = x (1, true) ∧
      Function.uncurry paramSwitchPerturbCost ⬝ᵥ x = x (1, false) := by
    obtain ⟨h0f, h0t, _, _, _⟩ := absorbentUnichainMDP_occupancy_eq x hx
    exact ⟨by rw [dotProduct, Fintype.sum_prod_type]
              simp [Fin.sum_univ_two, paramSwitchBaseCost_apply, h0f, h0t],
      by rw [dotProduct, Fintype.sum_prod_type]
         simp [Fin.sum_univ_two, paramSwitchPerturbCost_apply, h0f, h0t]⟩
  have hleast : IsLeast ((Function.uncurry paramSwitchBaseCost ⬝ᵥ ·) ''
      {x | IsOccupancyMeasure absorbentUnichainMDP x ∧
        Function.uncurry paramSwitchPerturbCost ⬝ᵥ x ≤ 1 / 2}) (1 / 2) := by
    refine ⟨⟨stationaryOccupancy μ1 πHalf, ⟨hoccHalf, hc1_half.le⟩, hc0_half⟩, ?_⟩
    rintro _ ⟨x, ⟨hx, hxc₁⟩, rfl⟩
    obtain ⟨_, _, _, _, hsum1⟩ := absorbentUnichainMDP_occupancy_eq x hx
    obtain ⟨hc0x, hc1x⟩ := hdot_eval x hx; linarith
  have hgreatest : IsGreatest (cmdpLagrangianDualVal absorbentUnichainMDP paramSwitchBaseCost
      paramSwitchPerturbCost (1 / 2) '' Set.Ici (0 : ℝ)) (1 / 2) := by
    obtain ⟨xS, _, _, _, _, _, _, _, _, hleastS, hgreatS⟩ := cmdp_strong_duality_of_feasible
      isMDPTransitionKernel_absorbentUnichainMDP paramSwitchBaseCost paramSwitchPerturbCost (1 / 2)
      ⟨stationaryOccupancy μ1 πHalf, hoccHalf, hc1_half.le⟩
    rwa [hleastS.unique hleast] at hgreatS
  refine ⟨inferInstance, inferInstance,
    ⟨1, 1 / 2, dF, dT, μ1, μ1, μ1, πHalf, rfl, by norm_num, by norm_num,
      hμ1_prob, hstatF, hμ1_prob, hstatT, hμ1_prob, hπHalf, hstatHalf,
      hmix, hc1_half, hc0_half, hleast, hgreatest⟩, ?_⟩
  intro d μ hμ hstat hc₁d
  have hocc_d := isOccupancyMeasure_stationaryOccupancy isMDPTransitionKernel_absorbentUnichainMDP
    hμ (isStochasticMatrix_deterministicPolicyMatrix d) hstat
  obtain ⟨_, _, _, _, hsum1⟩ := absorbentUnichainMDP_occupancy_eq _ hocc_d
  obtain ⟨hc0d, hc1d_eq⟩ := hdot_eval _ hocc_d
  cases hd1 : d 1
  · have ht0 : stationaryOccupancy μ (deterministicPolicyMatrix d) (1, true) = 0 := by
      simp [stationaryOccupancy_apply, deterministicPolicyMatrix_apply, hd1]
    linarith
  · have hf0 : stationaryOccupancy μ (deterministicPolicyMatrix d) (1, false) = 0 := by
      simp [stationaryOccupancy_apply, deterministicPolicyMatrix_apply, hd1]
    linarith

/-- **Sharp `[Nontrivial]` infeasibility witness:** on `absorbentUnichainMDP` with strictly
positive constraint cost `absorbentCost` (`≥ 1` everywhere) and positive budget `c_max = 1 / 2`,
the CMDP feasible occupancy set is empty. -/
theorem absorbentUnichainMDP_cmdp_infeasible_witness :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
    {x : Fin 2 × Bool → ℝ | IsOccupancyMeasure absorbentUnichainMDP x ∧
      Function.uncurry absorbentCost ⬝ᵥ x ≤ 1 / 2} = ∅ := by
  refine ⟨inferInstance, inferInstance, Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hc₁⟩ ↦ ?_⟩
  obtain ⟨hx_nn, _, hx_sum⟩ :=
    (isOccupancyMeasure_iff isMDPTransitionKernel_absorbentUnichainMDP x).mp hx
  have hge1 : ∀ sa : Fin 2 × Bool, (1 : ℝ) ≤ Function.uncurry absorbentCost sa := by
    rintro ⟨s, a⟩; fin_cases s <;> cases a <;> norm_num [absorbentCost_apply]
  have hdot_ge : (1 : ℝ) ≤ Function.uncurry absorbentCost ⬝ᵥ x := calc
    (1 : ℝ) = ∑ sa : Fin 2 × Bool, 1 * x sa := by simp [hx_sum]
    _ ≤ ∑ sa : Fin 2 × Bool, Function.uncurry absorbentCost sa * x sa :=
      Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_right (hge1 sa) (hx_nn sa)
  linarith

end Witnesses

end ProbabilityTheory
