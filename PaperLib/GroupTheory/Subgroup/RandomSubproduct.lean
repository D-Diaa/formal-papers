module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Subgroup Chain Length Bounds and Random Subproduct Generation

Group-theoretic and discrete probabilistic theory of finite subgroup chains,
Lagrange cardinality doubling and logarithmic chain-length bounds, uniform random subproducts and
random subsums, sequential fair-coin monadic sampling, single-step proper-subgroup escape, the
Babai--Cooperman--Finkelstein--Luks--Seress / Seress exponential tail bound for independent random
subproducts, asymptotic rate selection, and non-abelian extremality and sharpness witnesses on
`DihedralGroup 4`. Multiplicative declarations in `PaperLib.Subgroup` and `PaperLib.Group`
are paired via `@[to_additive]` with additive (not necessarily commutative) counterparts in
`PaperLib.AddSubgroup` and `PaperLib.AddGroup`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Subgroup.IsSubgroupChain`, `PaperLib.AddSubgroup.IsSubgroupChain`,
  `PaperLib.Subgroup.isSubgroupChain_def`, `PaperLib.Subgroup.isSubgroupChain_iff`,
  `PaperLib.Subgroup.isSubgroupChain_singleton`,
  `PaperLib.Subgroup.two_mul_natCard_le_of_lt`,
  `PaperLib.Subgroup.two_pow_card_sub_one_le_natCard`,
  `PaperLib.Subgroup.card_sub_one_le_logb_two_natCard`,
  `PaperLib.Subgroup.card_sub_one_le_of_natCard_le_two_pow`.
- `PaperLib.Group.HasSubgroupChainLengthLe`, `PaperLib.AddGroup.HasSubgroupChainLengthLe`,
  `PaperLib.Group.hasSubgroupChainLengthLe_def`,
  `PaperLib.Group.hasSubgroupChainLengthLe_iff`,
  `PaperLib.Group.hasSubgroupChainLengthLe_iff_forall_isChain`,
  `PaperLib.Group.HasSubgroupChainLengthLe.card_sub_one_le`,
  `PaperLib.Group.HasSubgroupChainLengthLe.mono`,
  `PaperLib.MulEquiv.hasSubgroupChainLengthLe_iff`,
  `PaperLib.AddEquiv.hasSubgroupChainLengthLe_iff`,
  `PaperLib.Group.HasSubgroupChainLengthLe.subgroup`,
  `PaperLib.Group.HasSubgroupChainLengthLe.of_surjective`,
  `PaperLib.Group.hasSubgroupChainLengthLe_zero_iff`,
  `PaperLib.Group.hasSubgroupChainLengthLe_of_natCard_le_two_pow`,
  `PaperLib.Group.hasSubgroupChainLengthLe_natLog_two_natCard`.
- `PaperLib.PMF.fairCoin`, `PaperLib.PMF.fairCoin_def`, `PaperLib.PMF.fairCoin_apply`,
  `PaperLib.PMF.eq_fairCoin_iff`, `PaperLib.PMF.uniformFinBool`,
  `PaperLib.PMF.uniformFinBool_def`, `PaperLib.PMF.uniformFinBool_apply`,
  `PaperLib.PMF.uniformFinBool_zero`, `PaperLib.PMF.uniformFinBool_succ`.
- `PaperLib.Group.subproduct`, `PaperLib.AddGroup.subsum`, `PaperLib.Group.subproductList`,
  `PaperLib.AddGroup.subsumList`, `PaperLib.Group.subproductList_ofFn`,
  `PaperLib.Group.subproductList_eq_subproduct`, `PaperLib.Group.subproduct_mem_closure`,
  `PaperLib.AddGroup.subsum_mem_closure`, `PaperLib.Group.randomSubproductPMF`,
  `PaperLib.AddGroup.randomSubsumPMF`, `PaperLib.Group.randomSubproductPMF_nil`,
  `PaperLib.Group.randomSubproductPMF_cons`,
  `PaperLib.Group.foldlM_coin_eq_map_mul_randomSubproductPMF`,
  `PaperLib.Group.foldlM_coin_one_eq_randomSubproductPMF`,
  `PaperLib.Group.foldlM_fairCoin_eq_map_mul_randomSubproductPMF`,
  `PaperLib.Group.foldlM_fairCoin_one_eq_randomSubproductPMF`,
  `PaperLib.Group.randomSubproductTuplePMF`, `PaperLib.AddGroup.randomSubsumTuplePMF`,
  `PaperLib.Group.mem_support_randomSubproductTuplePMF_length_and_closure`.
- `PaperLib.Group.one_half_le_randomSubproductPMF_not_mem_of_exists_not_mem`,
  `PaperLib.Group.one_half_le_randomSubproductPMF_not_mem`,
  `PaperLib.AddGroup.one_half_le_randomSubsumPMF_not_mem`,
  `PaperLib.Group.prob_not_closure_randomSubproductTuple_eq_top_le_half`,
  `PaperLib.Group.prob_not_closure_randomSubproductTuple_eq_top_le`,
  `PaperLib.AddGroup.prob_not_closure_randomSubsumTuple_eq_top_le`,
  `PaperLib.Group.one_sub_exp_le_prob_closure_randomSubproductTuple_eq_top`,
  `PaperLib.AddGroup.one_sub_exp_le_prob_closure_randomSubsumTuple_eq_top`,
  `PaperLib.Group.prob_not_closure_randomSubproductTuple_eq_top_le_of_natCard_le_two_pow`,
  `PaperLib.Real.tendsto_exp_subproductRate_atTop`,
  `PaperLib.Real.exists_nat_three_le_le_exp_subproductRate`,
  `PaperLib.Real.exp_neg_subproductRate_mul_le_one_div_pow`,
  `PaperLib.Group.exists_nat_three_le_prob_not_closure_randomSubproductTuple_le_one_div_pow`.
- `PaperLib.DihedralGroup.exists_mul_ne_comm_four`,
  `PaperLib.DihedralGroup.hasSubgroupChainLengthLe_four_three`,
  `PaperLib.DihedralGroup.strict_chain_length_three_four`,
  `PaperLib.DihedralGroup.not_hasSubgroupChainLengthLe_four_two`,
  `PaperLib.DihedralGroup.closure_r_one_sr_zero_four`,
  `PaperLib.DihedralGroup.closure_r_two_sr_zero_ne_top_four`,
  `PaperLib.DihedralGroup.randomSubproductPMF_r_two_sr_zero_not_mem_eq_zero`,
  `PaperLib.DihedralGroup.prob_not_closure_randomSubproductTuple_r_two_sr_zero_eq_one`.

## References

- Á. Seress, *Permutation Group Algorithms*, Cambridge University Press, 2003,
  doi:10.1017/CBO9780511546549.
- L. Babai, G. Cooperman, L. Finkelstein, E. Luks, and A. Seress, "Fast Monte Carlo algorithms
  for permutation groups", *Journal of Computer and System Sciences* 50(2):296–308, 1995,
  doi:10.1006/jcss.1995.1024.
-/

public section

namespace PaperLib

open scoped BigOperators ENNReal NNReal

/-! ### Group-Independent Arithmetic, Logarithmic, and Discrete-PMF Helpers -/

section ArithmeticAndPMFHelpers

private lemma nat_two_mul_le_of_ne {k m : ℕ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) : 2 * k ≤ k * m :=
  (Nat.mul_comm 2 k).trans_le (Nat.mul_le_mul_left k (by omega : 2 ≤ m))

private lemma nat_pow_le_two_mul_of_pred {n c : ℕ} (hn : 1 ≤ n) (hc : 2 ^ (n - 1) ≤ c) :
    2 ^ n ≤ 2 * c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [Nat.pow_succ'] using Nat.mul_le_mul_left 2 hc

private lemma real_le_logb_two_of_two_pow_le {m c : ℕ} (h : 2 ^ m ≤ c) :
    (m : ℝ) ≤ Real.logb 2 (c : ℝ) := by
  have hcast : (2 : ℝ) ^ m ≤ (c : ℝ) := by exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcast
  rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    at hlog

private lemma nat_le_of_two_pow_le_two_pow {a b : ℕ} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b :=
  (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h

namespace PMF

/-- The fair-coin probability mass function on `Bool`, assigning mass `2⁻¹` to each truth value. -/
@[expose] noncomputable def fairCoin : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Definitional unfolding of `PMF.fairCoin`. -/
theorem fairCoin_def :
    fairCoin = PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)) := rfl

/-- Evaluation of `PMF.fairCoin` at any Boolean `b`. -/
@[simp, grind =]
theorem fairCoin_apply (b : Bool) : fairCoin b = (2 : ℝ≥0∞)⁻¹ := rfl

/-- The support of `PMF.fairCoin` is `Set.univ`. -/
@[simp]
theorem support_fairCoin : fairCoin.support = Set.univ := by ext b; simp

/-- A `PMF Bool` coincides with `PMF.fairCoin` if and only if its mass at `true` equals `2⁻¹`. -/
theorem eq_fairCoin_iff {coin : PMF Bool} : coin = fairCoin ↔ coin true = (2 : ℝ≥0∞)⁻¹ := by
  refine ⟨fun h ↦ h ▸ rfl, fun htrue ↦ ?_⟩
  have hsum : coin true + coin false = 1 := by
    simpa [Fintype.sum_bool] using (tsum_fintype coin).symm.trans coin.tsum_coe
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by simpa [one_div] using ENNReal.add_halves 1
  rw [htrue, ← hhalf] at hsum
  have hfalse := (ENNReal.add_right_inj (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).mp hsum
  ext b; cases b <;> assumption

/-- The uniform probability mass function on `Fin n → Bool`, assigning mass `(2 ^ n)⁻¹` to each
bit-vector. -/
@[expose] noncomputable def uniformFinBool (n : ℕ) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun _ : Fin n → Bool ↦ ((2 : ℝ≥0∞) ^ n)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (pow_ne_zero n (by norm_num)) (ENNReal.pow_ne_top (by norm_num)))

/-- Definitional unfolding of `PMF.uniformFinBool`. -/
theorem uniformFinBool_def (n : ℕ) :
    uniformFinBool n = PMF.ofFintype (fun _ : Fin n → Bool ↦ ((2 : ℝ≥0∞) ^ n)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (pow_ne_zero n (by norm_num))
        (ENNReal.pow_ne_top (by norm_num))) := rfl

/-- Evaluation of `PMF.uniformFinBool n` at any bit-vector `b : Fin n → Bool`. -/
@[simp, grind =]
theorem uniformFinBool_apply (n : ℕ) (b : Fin n → Bool) :
    uniformFinBool n b = ((2 : ℝ≥0∞) ^ n)⁻¹ := rfl

/-- The support of `PMF.uniformFinBool n` is `Set.univ`. -/
@[simp]
theorem support_uniformFinBool (n : ℕ) : (uniformFinBool n).support = Set.univ := by ext b; simp

/-- At length `0`, `PMF.uniformFinBool 0` is `PMF.pure Fin.elim0`. -/
@[simp]
theorem uniformFinBool_zero : uniformFinBool 0 = PMF.pure Fin.elim0 := by
  ext b; obtain rfl : b = Fin.elim0 := Subsingleton.elim _ _; simp

/-- Recursive decomposition of `PMF.uniformFinBool (n + 1)` into a head fair coin flip and a tail
uniform draw. -/
theorem uniformFinBool_succ (n : ℕ) :
    uniformFinBool (n + 1) = fairCoin.bind fun b₀ ↦ (uniformFinBool n).map (Fin.cons b₀) := by
  ext v
  rw [uniformFinBool_apply, PMF.bind_apply, tsum_fintype]
  have hinner : ∀ b₀ : Bool,
      ((uniformFinBool n).map (Fin.cons b₀)) v = if b₀ = v 0 then ((2 : ℝ≥0∞) ^ n)⁻¹ else 0 := by
    intro b₀; classical
    rw [PMF.map_apply, tsum_fintype]
    by_cases hb₀ : b₀ = v 0
    · subst hb₀
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (Fin.tail v)]
      · simp [Fin.cons_self_tail]
      · intro w _ hw
        refine ite_eq_right fun hv ↦ False.elim (hw ?_)
        simpa [Fin.tail_cons] using congr_arg Fin.tail hv.symm
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hb₀, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun hv ↦ hb₀ ?_
      simpa using (congr_fun hv 0).symm
  simp_rw [fairCoin_apply, hinner, Fintype.sum_bool]
  cases h0 : v 0 <;>
    simp [pow_succ', ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))]

end PMF

private lemma pmf_bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a ↦ q.map (f a)) = q.bind fun b ↦ p.map (fun a ↦ f a b) := by
  simp only [← PMF.bind_pure_comp]; rw [PMF.bind_comm]; rfl

private lemma pmf_tsum_bind_mul {α β : Type*} (P : PMF α) (Q : α → PMF β) (φ : β → ℝ≥0∞) :
    ∑' b, (P.bind Q) b * φ b = ∑' a, P a * ∑' b, Q a b * φ b := by
  calc
    ∑' b, (P.bind Q) b * φ b = ∑' b, (∑' a, P a * Q a b) * φ b := by simp only [PMF.bind_apply]
    _ = ∑' b, ∑' a, P a * (Q a b * φ b) := tsum_congr fun _ ↦ by
        rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ ↦ mul_assoc _ _ _
    _ = ∑' a, ∑' b, P a * (Q a b * φ b) := tsum_comm
    _ = ∑' a, P a * ∑' b, Q a b * φ b := tsum_congr fun _ ↦ ENNReal.tsum_mul_left

private lemma pmf_tsum_map_mul {α β : Type*} (P : PMF α) (g : α → β) (φ : β → ℝ≥0∞) :
    ∑' b, (P.map g) b * φ b = ∑' a, P a * φ (g a) := by
  rw [← PMF.bind_pure_comp, pmf_tsum_bind_mul]
  refine tsum_congr fun a ↦ congr_arg (P a * ·) ?_
  classical
  rw [Function.comp_apply, tsum_eq_single (g a)]
  · simp
  · intro b hb; simp [hb]

private lemma pmf_toOuterMeasure_add_compl {α : Type*} (P : PMF α) (A : Set α) :
    P.toOuterMeasure A + P.toOuterMeasure Aᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  refine (tsum_congr fun x ↦ ?_).trans P.tsum_coe
  by_cases hx : x ∈ A <;> simp [hx]

private lemma pmf_one_sub_toReal_compl {α : Type*} (P : PMF α) (A : Set α) :
    (P.toOuterMeasure A).toReal = 1 - (P.toOuterMeasure Aᶜ).toReal := by
  have hne : ∀ B : Set α, P.toOuterMeasure B ≠ ⊤ := fun B ↦
    ne_of_lt (lt_of_le_of_lt (le_self_add.trans_eq (pmf_toOuterMeasure_add_compl P B))
      ENNReal.one_lt_top)
  have hsum := congr_arg ENNReal.toReal (pmf_toOuterMeasure_add_compl P A)
  rw [ENNReal.toReal_add (hne A) (hne Aᶜ), ENNReal.toReal_one] at hsum
  linarith

private lemma pmf_one_half_le_bind_of_pointwise {α β : Type*} (P : PMF α) (Q : α → PMF β)
    (E : Set β) (h : ∀ a ∈ P.support, (1 / 2 : ℝ≥0∞) ≤ (Q a).toOuterMeasure E) :
    (1 / 2 : ℝ≥0∞) ≤ (P.bind Q).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    (1 / 2 : ℝ≥0∞) = (∑' a, P a) * (1 / 2) := by rw [P.tsum_coe, one_mul]
    _ = ∑' a, P a * (1 / 2) := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' a, P a * (Q a).toOuterMeasure E := tsum_le_tsum fun a ↦ by
        by_cases hpa : P a = 0
        · simp [hpa]
        · exact mul_le_mul_of_nonneg_left (h a ((PMF.mem_support_iff P a).mpr hpa)) zero_le

private lemma pmf_one_half_le_fairCoin_bind {β : Type*} (Q : Bool → PMF β) (E : Set β)
    (ht : (1 / 2 : ℝ≥0∞) ≤ (Q true).toOuterMeasure E)
    (hf : (1 / 2 : ℝ≥0∞) ≤ (Q false).toOuterMeasure E) :
    (1 / 2 : ℝ≥0∞) ≤ (PMF.fairCoin.bind Q).toOuterMeasure E :=
  pmf_one_half_le_bind_of_pointwise PMF.fairCoin Q E fun b _ ↦ by cases b <;> assumption

private lemma pmf_one_half_le_fairCoin_map {β : Type*} (f : Bool → β) (E : Set β)
    (h : f true ∈ E ∨ f false ∈ E) : (1 / 2 : ℝ≥0∞) ≤ (PMF.fairCoin.map f).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_bool,
    one_div]
  rcases h with ht | hf
  · have ht' : true ∈ f ⁻¹' E := ht
    exact (by rw [Set.indicator_of_mem ht', PMF.fairCoin_apply] :
      (2 : ℝ≥0∞)⁻¹ ≤ (f ⁻¹' E).indicator PMF.fairCoin true).trans le_self_add
  · have hf' : false ∈ f ⁻¹' E := hf
    exact (by rw [Set.indicator_of_mem hf', PMF.fairCoin_apply] :
      (2 : ℝ≥0∞)⁻¹ ≤ (f ⁻¹' E).indicator PMF.fairCoin false).trans le_add_self

private lemma one_add_exp_neg_div_two_le_exp (u : ℝ) :
    (1 + Real.exp (-u)) / 2 ≤ Real.exp (-u / 2 + u ^ 2 / 8) := by
  have hcosh := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (u / 2))
    (Real.exp_nonneg (-(u / 2)))
  have hlhs : Real.exp (-(u / 2)) * Real.cosh (u / 2) = (1 + Real.exp (-u)) / 2 := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
    have h1 : -(u / 2) + u / 2 = 0 := by ring
    have h2 : -(u / 2) + -(u / 2) = -u := by ring
    rw [h1, h2, Real.exp_zero]
  have hrhs : Real.exp (-(u / 2)) * Real.exp ((u / 2) ^ 2 / 2) = Real.exp (-u / 2 + u ^ 2 / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

private lemma pmf_step_moment_le {α : Type*} (P : PMF α) (S : Set α) {u : ℝ} (hu : 0 ≤ u)
    (hS : (1 / 2 : ℝ≥0∞) ≤ P.toOuterMeasure S) :
    (∑' x, P x * ENNReal.ofReal
      (Real.exp (-u * ((@ite _ (x ∈ S) (Classical.propDecidable _) (1 : ℕ) 0 : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (Real.exp (-u / 2 + u ^ 2 / 8)) := by
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-u))
  have ha_le : a ≤ 1 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith))
  have hpoint : ∀ x : α,
      ENNReal.ofReal
        (Real.exp (-u * ((@ite _ (x ∈ S) (Classical.propDecidable _) (1 : ℕ) 0 : ℕ) : ℝ))) =
        a + Sᶜ.indicator (fun _ ↦ 1 - a) x := fun x ↦ by
    by_cases hx : x ∈ S
    · simp [hx, a]
    · have hxc : x ∈ Sᶜ := hx
      simp only [hx, ↓reduceIte, Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
        Set.indicator_of_mem hxc]
      exact (add_tsub_cancel_of_le ha_le).symm
  have hSc_le : P.toOuterMeasure Sᶜ ≤ 1 / 2 := by
    by_contra hlt; push Not at hlt
    have hstrict : (1 : ℝ≥0∞) < P.toOuterMeasure S + P.toOuterMeasure Sᶜ :=
      (ENNReal.add_halves 1).symm ▸ ENNReal.add_lt_add_of_le_of_lt (by norm_num) hS hlt
    exact hstrict.ne (pmf_toOuterMeasure_add_compl P S).symm
  have hsum_eq :
      (∑' x, P x * (a + Sᶜ.indicator (fun _ ↦ 1 - a) x)) = a + P.toOuterMeasure Sᶜ * (1 - a) := by
    simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, P.tsum_coe, one_mul]
    congr 1
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun x ↦ by by_cases hx : x ∈ Sᶜ <;> simp [hx]
  have hmid : a + (1 / 2 : ℝ≥0∞) * (1 - a) = ENNReal.ofReal ((1 + Real.exp (-u)) / 2) := by
    have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1a : 1 - a = ENNReal.ofReal (1 - Real.exp (-u)) := by
      simpa [a] using (ENNReal.ofReal_sub 1 (Real.exp_nonneg (-u))).symm
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by simp
    rw [h1a, hhalf, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg (by norm_num) (by linarith))]
    congr 1; ring
  calc
    (∑' x, P x * ENNReal.ofReal
        (Real.exp (-u * ((@ite _ (x ∈ S) (Classical.propDecidable _) (1 : ℕ) 0 : ℕ) : ℝ))))
      = a + P.toOuterMeasure Sᶜ * (1 - a) := by simp_rw [hpoint]; exact hsum_eq
    _ ≤ a + (1 / 2 : ℝ≥0∞) * (1 - a) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hSc_le zero_le) a
    _ = ENNReal.ofReal ((1 + Real.exp (-u)) / 2) := hmid
    _ ≤ ENNReal.ofReal (Real.exp (-u / 2 + u ^ 2 / 8)) :=
      ENNReal.ofReal_le_ofReal (one_add_exp_neg_div_two_le_exp u)

private lemma pmf_tuple_exp_steps_le {α : Type*} (q : PMF α) (tuplePMF : ℕ → PMF (List α))
    (h0 : tuplePMF 0 = PMF.pure [])
    (hsucc : ∀ N, tuplePMF (N + 1) = (tuplePMF N).bind fun xs ↦ q.map fun x ↦ xs ++ [x])
    (steps : List α → ℕ) (good : List α → Set α) (hsteps0 : steps [] = 0)
    (hsteps_snoc : ∀ xs x,
      steps (xs ++ [x]) = steps xs + @ite _ (x ∈ good xs) (Classical.propDecidable _) 1 0)
    (hgood : ∀ xs, (1 / 2 : ℝ≥0∞) ≤ q.toOuterMeasure (good xs)) {u : ℝ} (hu : 0 ≤ u) :
    ∀ N : ℕ,
      (∑' xs : List α, tuplePMF N xs * ENNReal.ofReal (Real.exp (-u * (steps xs : ℝ)))) ≤
        ENNReal.ofReal (Real.exp ((N : ℝ) * (-u / 2 + u ^ 2 / 8)))
  | 0 => by
      classical
      rw [h0, tsum_eq_single ([] : List α)]
      · simp [hsteps0]
      · intro xs hxs; simp [hxs]
  | N + 1 => by
      rw [hsucc N, pmf_tsum_bind_mul]
      have hinner : ∀ xs : List α,
          (∑' ys : List α, (q.map fun x ↦ xs ++ [x]) ys *
              ENNReal.ofReal (Real.exp (-u * (steps ys : ℝ)))) ≤
            ENNReal.ofReal (Real.exp (-u * (steps xs : ℝ))) *
              ENNReal.ofReal (Real.exp (-u / 2 + u ^ 2 / 8)) := fun xs ↦ by
        rw [pmf_tsum_map_mul]
        have hsplit : ∀ x : α,
            ENNReal.ofReal (Real.exp (-u * (steps (xs ++ [x]) : ℝ))) =
              ENNReal.ofReal (Real.exp (-u * (steps xs : ℝ))) *
                ENNReal.ofReal (Real.exp
                  (-u * ((@ite _ (x ∈ good xs) (Classical.propDecidable _) (1 : ℕ) 0 : ℕ) : ℝ))) :=
          fun x ↦ by
            rw [hsteps_snoc, Nat.cast_add, mul_add, Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_nonneg _)]
        simp_rw [hsplit]
        have hcomm : ∀ x : α,
            q x * (ENNReal.ofReal (Real.exp (-u * (steps xs : ℝ))) *
              ENNReal.ofReal (Real.exp
                (-u * ((@ite _ (x ∈ good xs) (Classical.propDecidable _) (1 : ℕ) 0 : ℕ) : ℝ)))) =
              ENNReal.ofReal (Real.exp (-u * (steps xs : ℝ))) * (q x *
                ENNReal.ofReal (Real.exp
                  (-u * ((@ite _ (x ∈ good xs) (Classical.propDecidable _) (1 : ℕ) 0 : ℕ) : ℝ)))) :=
          fun _ ↦ by ac_rfl
        simp_rw [hcomm, ENNReal.tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (pmf_step_moment_le q (good xs) hu (hgood xs)) zero_le
      have hexp_add : (N : ℝ) * (-u / 2 + u ^ 2 / 8) + (-u / 2 + u ^ 2 / 8) =
          ((N + 1 : ℕ) : ℝ) * (-u / 2 + u ^ 2 / 8) := by push_cast; ring
      calc
        (∑' xs : List α, tuplePMF N xs * ∑' ys : List α, (q.map fun x ↦ xs ++ [x]) ys *
            ENNReal.ofReal (Real.exp (-u * (steps ys : ℝ))))
          ≤ ∑' xs : List α, tuplePMF N xs * (ENNReal.ofReal (Real.exp (-u * (steps xs : ℝ))) *
              ENNReal.ofReal (Real.exp (-u / 2 + u ^ 2 / 8))) :=
            tsum_le_tsum fun xs ↦ mul_le_mul_of_nonneg_left (hinner xs) zero_le
        _ = (∑' xs : List α, tuplePMF N xs * ENNReal.ofReal (Real.exp (-u * (steps xs : ℝ)))) *
              ENNReal.ofReal (Real.exp (-u / 2 + u ^ 2 / 8)) := by
            simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
        _ ≤ ENNReal.ofReal (Real.exp ((N : ℝ) * (-u / 2 + u ^ 2 / 8))) *
              ENNReal.ofReal (Real.exp (-u / 2 + u ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_right
              (pmf_tuple_exp_steps_le q tuplePMF h0 hsucc steps good hsteps0 hsteps_snoc hgood hu N)
              zero_le
        _ = ENNReal.ofReal (Real.exp (((N + 1 : ℕ) : ℝ) * (-u / 2 + u ^ 2 / 8))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, hexp_add]

private lemma pmf_markov_exp_bound {α : Type*} (P : PMF α) (F : Set α) (steps : α → ℕ)
    {l N : ℕ} {u : ℝ} (hu : 0 ≤ u) (hF : ∀ x ∈ F, steps x ≤ l)
    (hmom : (∑' x, P x * ENNReal.ofReal (Real.exp (-u * (steps x : ℝ)))) ≤
      ENNReal.ofReal (Real.exp ((N : ℝ) * (-u / 2 + u ^ 2 / 8)))) :
    (P.toOuterMeasure F).toReal ≤ Real.exp ((N : ℝ) * (-u / 2 + u ^ 2 / 8) + u * (l : ℝ)) := by
  have hle_sum :
      P.toOuterMeasure F * ENNReal.ofReal (Real.exp (-u * (l : ℝ))) ≤
        ∑' x, P x * ENNReal.ofReal (Real.exp (-u * (steps x : ℝ))) := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ F
    · rw [Set.indicator_of_mem hx]
      have hxl : (steps x : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr (hF x hx)
      exact mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))) zero_le
    · simp [hx]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_sum.trans hmom)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  calc
    (P.toOuterMeasure F).toReal
      = (P.toOuterMeasure F).toReal * Real.exp (-u * (l : ℝ)) * Real.exp (u * (l : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        have h0 : -u * (l : ℝ) + u * (l : ℝ) = 0 := by ring
        rw [h0, Real.exp_zero, mul_one]
    _ ≤ Real.exp ((N : ℝ) * (-u / 2 + u ^ 2 / 8)) * Real.exp (u * (l : ℝ)) :=
      mul_le_mul_of_nonneg_right hreal (Real.exp_nonneg _)
    _ = Real.exp ((N : ℝ) * (-u / 2 + u ^ 2 / 8) + u * (l : ℝ)) := (Real.exp_add _ _).symm

private lemma subproduct_hoeffding_exponent_eq {k l : ℕ} (hk : 3 ≤ k) :
    let u : ℝ := 2 * (1 - 2 / (k : ℝ))
    ((k * l : ℕ) : ℝ) * (-u / 2 + u ^ 2 / 8) + u * (l : ℝ) =
      - (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (l : ℝ) / 2 := by
  intro u
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [u]; push_cast; field_simp [hk0]; ring

private lemma subproduct_hoeffding_half_le_quarter (k l : ℕ) :
    Real.exp (- (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (l : ℝ) / 2) ≤
      Real.exp (- (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (l : ℝ) / 4) := by
  apply Real.exp_le_exp.mpr
  have hnn : 0 ≤ (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (l : ℝ) := by positivity
  linarith

private lemma subproduct_hoeffding_u_nonneg {k : ℕ} (hk : 3 ≤ k) :
    0 ≤ 2 * (1 - 2 / (k : ℝ)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hdiv : 2 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

end ArithmeticAndPMFHelpers

/-! ### 1. Subgroup Chains and Subgroup Chain Length -/

namespace Subgroup

section Chains

variable {G : Type*} [Group G]

/-- A set `C` of subgroups of a group `G` is a *subgroup chain* if `C` is nonempty and totally
ordered by subgroup inclusion `(· ≤ ·)`. -/
@[expose, to_additive AddSubgroup.IsSubgroupChain
  /-- A set `C` of additive subgroups of an additive group `G` is a *subgroup chain* if `C` is
  nonempty and totally ordered by additive subgroup inclusion `(· ≤ ·)`. -/]
def IsSubgroupChain (C : Set (Subgroup G)) : Prop := C.Nonempty ∧ IsChain (· ≤ ·) C

/-- Definitional unfolding of `Subgroup.IsSubgroupChain`. -/
@[to_additive AddSubgroup.isSubgroupChain_def
  /-- Definitional unfolding of `AddSubgroup.IsSubgroupChain`. -/]
theorem isSubgroupChain_def (C : Set (Subgroup G)) :
    IsSubgroupChain C = (C.Nonempty ∧ IsChain (· ≤ ·) C) := rfl

/-- Characterization of `Subgroup.IsSubgroupChain`. -/
@[to_additive (attr := grind =) AddSubgroup.isSubgroupChain_iff
  /-- Characterization of `AddSubgroup.IsSubgroupChain`. -/]
theorem isSubgroupChain_iff {C : Set (Subgroup G)} :
    IsSubgroupChain C ↔ C.Nonempty ∧ IsChain (· ≤ ·) C := Iff.rfl

/-- Every singleton `{H}` is a subgroup chain. -/
@[to_additive AddSubgroup.isSubgroupChain_singleton
  /-- Every singleton `{H}` is an additive subgroup chain. -/]
theorem isSubgroupChain_singleton (H : Subgroup G) :
    IsSubgroupChain ({H} : Set (Subgroup G)) :=
  ⟨Set.singleton_nonempty H, Set.subsingleton_singleton.isChain⟩

/-- Nonemptiness extracted from `Subgroup.IsSubgroupChain`. -/
@[to_additive /-- Nonemptiness extracted from `AddSubgroup.IsSubgroupChain`. -/]
theorem IsSubgroupChain.nonempty {C : Set (Subgroup G)} (hC : IsSubgroupChain C) : C.Nonempty :=
  hC.1

/-- Total ordering under `(· ≤ ·)` extracted from `Subgroup.IsSubgroupChain`. -/
@[to_additive /-- Total ordering under `(· ≤ ·)` extracted from `AddSubgroup.IsSubgroupChain`. -/]
theorem IsSubgroupChain.isChain {C : Set (Subgroup G)} (hC : IsSubgroupChain C) :
    IsChain (· ≤ ·) C := hC.2

/-- In a finite group `G`, if `K < L` is a strict inclusion of subgroups, then
`2 * Nat.card K ≤ Nat.card L`. -/
@[to_additive AddSubgroup.two_mul_natCard_le_of_lt
  /-- In a finite additive group `G`, if `K < L` is a strict inclusion of additive subgroups, then
  `2 * Nat.card K ≤ Nat.card L`. -/]
theorem two_mul_natCard_le_of_lt [Finite G] {K L : Subgroup G} (hKL : K < L) :
    2 * Nat.card K ≤ Nat.card L := by
  have hcardK : Nat.card (K.subgroupOf L) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL.le).toEquiv
  have hne_top : K.subgroupOf L ≠ ⊤ := fun htop ↦ by
    obtain ⟨x, hxL, hxK⟩ := IsConcreteLE.exists_of_lt hKL
    exact hxK (Subgroup.mem_subgroupOf.mp (htop ▸ trivial : (⟨x, hxL⟩ : L) ∈ K.subgroupOf L))
  have hmul : Nat.card (K.subgroupOf L) * (K.subgroupOf L).index = Nat.card L :=
    Subgroup.card_mul_index (K.subgroupOf L)
  have hidx0 : (K.subgroupOf L).index ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul
    exact (Nat.card_pos (α := L)).ne hmul
  rw [← hcardK, ← hmul]
  exact nat_two_mul_le_of_ne hidx0 (mt Subgroup.index_eq_one.mp hne_top)

@[to_additive AddSubgroup.exists_max_mem_of_isChain]
private lemma exists_max_mem_of_isChain [Finite G] {C : Finset (Subgroup G)} (hCne : C.Nonempty)
    (hC : IsChain (· ≤ ·) (C : Set (Subgroup G))) : ∃ M ∈ C, ∀ H ∈ C, H ≤ M := by
  obtain ⟨M, hMC, hMmax⟩ := C.exists_max_image (fun H : Subgroup G ↦ Nat.card H) hCne
  refine ⟨M, hMC, fun H hHC ↦ ?_⟩
  rcases eq_or_ne H M with rfl | hne
  · exact le_rfl
  · rcases hC hHC hMC hne with hHM | hMH
    · exact hHM
    · exfalso
      have hdouble := two_mul_natCard_le_of_lt (lt_of_le_of_ne hMH hne.symm)
      have hle : Nat.card H ≤ Nat.card M := hMmax H hHC
      have hpos : 0 < Nat.card M := Nat.card_pos
      omega

@[to_additive AddSubgroup.two_pow_sub_one_le_max_natCard]
private lemma two_pow_sub_one_le_max_natCard [Finite G] :
    ∀ (n : ℕ) (C : Finset (Subgroup G)), C.card = n → C.Nonempty →
      IsChain (· ≤ ·) (C : Set (Subgroup G)) →
      ∀ M ∈ C, (∀ H ∈ C, H ≤ M) → 2 ^ (n - 1) ≤ Nat.card M
  | 0, _, hcard, hCne, _, _, _, _ => absurd hcard hCne.card_ne_zero
  | 1, _, _, _, _, M, _, _ => Nat.succ_le_of_lt (Nat.card_pos (α := M))
  | m + 2, C, hcard, _, hC, M, hMC, hMtop => by
      classical
      let C' : Finset (Subgroup G) := C.erase M
      have hcard' : C'.card = m + 1 := by rw [Finset.card_erase_of_mem hMC, hcard]; rfl
      have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
      have hC'chain : IsChain (· ≤ ·) (C' : Set (Subgroup G)) :=
        hC.mono fun _ hH ↦ Finset.mem_of_mem_erase hH
      obtain ⟨M', hM'C', hM'top⟩ := exists_max_mem_of_isChain hC'ne hC'chain
      have hih := two_pow_sub_one_le_max_natCard (m + 1) C' hcard' hC'ne hC'chain M' hM'C' hM'top
      have hM'M : M' < M := lt_of_le_of_ne (hMtop M' (Finset.mem_of_mem_erase hM'C'))
        (Finset.ne_of_mem_erase hM'C')
      exact (nat_pow_le_two_mul_of_pred (Nat.le_add_left 1 m) hih).trans
        (two_mul_natCard_le_of_lt hM'M)

/-- For any finite chain `C : Finset (Subgroup G)` of subgroups of a finite group `G`,
`2 ^ (C.card - 1) ≤ Nat.card G`. -/
@[to_additive AddSubgroup.two_pow_card_sub_one_le_natCard
  /-- For any finite chain `C : Finset (AddSubgroup G)` of additive subgroups of a finite additive
  group `G`, `2 ^ (C.card - 1) ≤ Nat.card G`. -/]
theorem two_pow_card_sub_one_le_natCard [Finite G] {C : Finset (Subgroup G)}
    (hC : IsChain (· ≤ ·) (C : Set (Subgroup G))) : 2 ^ (C.card - 1) ≤ Nat.card G := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact Nat.succ_le_of_lt (Nat.card_pos (α := G))
  · obtain ⟨M, hMC, hMtop⟩ := exists_max_mem_of_isChain hCne hC
    have hM := two_pow_sub_one_le_max_natCard C.card C rfl hCne hC M hMC hMtop
    have hMG : Nat.card M ≤ Nat.card G := by
      rw [← Subgroup.card_mul_index M]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 ↦ by
        have hm := Subgroup.card_mul_index M
        rw [h0, mul_zero] at hm
        exact (Nat.card_pos (α := G)).ne hm)
    exact hM.trans hMG

/-- For any finite chain `C : Finset (Subgroup G)` of subgroups of a finite group `G`, its length
`C.card - 1` is at most `Real.logb 2 (Nat.card G)`. -/
@[to_additive AddSubgroup.card_sub_one_le_logb_two_natCard
  /-- For any finite chain `C : Finset (AddSubgroup G)` of additive subgroups of a finite additive
  group `G`, its length `C.card - 1` is at most `Real.logb 2 (Nat.card G)`. -/]
theorem card_sub_one_le_logb_two_natCard [Finite G] {C : Finset (Subgroup G)}
    (hC : IsChain (· ≤ ·) (C : Set (Subgroup G))) :
    ((C.card - 1 : ℕ) : ℝ) ≤ Real.logb 2 (Nat.card G) :=
  real_le_logb_two_of_two_pow_le (two_pow_card_sub_one_le_natCard hC)

/-- If a finite group `G` satisfies `Nat.card G ≤ 2 ^ n`, then every finite chain
`C : Finset (Subgroup G)` of subgroups of `G` has length `C.card - 1 ≤ n`. -/
@[to_additive AddSubgroup.card_sub_one_le_of_natCard_le_two_pow
  /-- If a finite additive group `G` satisfies `Nat.card G ≤ 2 ^ n`, then every finite chain
  `C : Finset (AddSubgroup G)` of additive subgroups of `G` has length `C.card - 1 ≤ n`. -/]
theorem card_sub_one_le_of_natCard_le_two_pow [Finite G] {C : Finset (Subgroup G)}
    (hC : IsChain (· ≤ ·) (C : Set (Subgroup G))) {n : ℕ} (hcard : Nat.card G ≤ 2 ^ n) :
    C.card - 1 ≤ n :=
  nat_le_of_two_pow_le_two_pow ((two_pow_card_sub_one_le_natCard hC).trans hcard)

end Chains

end Subgroup

namespace Group

section ChainLength

/-- A group `G` has subgroup chain length at most `l` if every nonempty finite chain
`C : Finset (Subgroup G)` of subgroups of `G` satisfies `C.card - 1 ≤ l`. -/
@[expose, to_additive AddGroup.HasSubgroupChainLengthLe
  /-- An additive group `G` has additive subgroup chain length at most `l` if every nonempty finite
  chain `C : Finset (AddSubgroup G)` of additive subgroups of `G` satisfies `C.card - 1 ≤ l`. -/]
def HasSubgroupChainLengthLe (G : Type*) [Group G] (l : ℕ) : Prop :=
  ∀ C : Finset (Subgroup G),
    (C : Set (Subgroup G)).Nonempty → IsChain (· ≤ ·) (C : Set (Subgroup G)) → C.card - 1 ≤ l

/-- Definitional unfolding of `Group.HasSubgroupChainLengthLe`. -/
@[to_additive AddGroup.hasSubgroupChainLengthLe_def
  /-- Definitional unfolding of `AddGroup.HasSubgroupChainLengthLe`. -/]
theorem hasSubgroupChainLengthLe_def (G : Type*) [Group G] (l : ℕ) :
    HasSubgroupChainLengthLe G l =
      (∀ C : Finset (Subgroup G), (C : Set (Subgroup G)).Nonempty →
        IsChain (· ≤ ·) (C : Set (Subgroup G)) → C.card - 1 ≤ l) := rfl

variable {G H : Type*} [Group G] [Group H]

/-- Characterization of `Group.HasSubgroupChainLengthLe G l`. -/
@[to_additive AddGroup.hasSubgroupChainLengthLe_iff
  /-- Characterization of `AddGroup.HasSubgroupChainLengthLe G l`. -/]
theorem hasSubgroupChainLengthLe_iff {l : ℕ} :
    HasSubgroupChainLengthLe G l ↔
      ∀ C : Finset (Subgroup G), (C : Set (Subgroup G)).Nonempty →
        IsChain (· ≤ ·) (C : Set (Subgroup G)) → C.card - 1 ≤ l := Iff.rfl

/-- `Group.HasSubgroupChainLengthLe G l` holds iff `C.card - 1 ≤ l` for all finite chains `C`. -/
@[to_additive AddGroup.hasSubgroupChainLengthLe_iff_forall_isChain
  /-- `AddGroup.HasSubgroupChainLengthLe G l` holds iff `C.card - 1 ≤ l` for all finite chains
  `C`. -/]
theorem hasSubgroupChainLengthLe_iff_forall_isChain {l : ℕ} :
    HasSubgroupChainLengthLe G l ↔
      ∀ C : Finset (Subgroup G), IsChain (· ≤ ·) (C : Set (Subgroup G)) → C.card - 1 ≤ l := by
  refine ⟨fun h C hC ↦ ?_, fun h C _ hC ↦ h C hC⟩
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  · exact h C (Finset.coe_nonempty.mpr hCne) hC

/-- Eliminator applying `Group.HasSubgroupChainLengthLe G l` to any finite chain `C`. -/
@[to_additive AddGroup.HasSubgroupChainLengthLe.card_sub_one_le
  /-- Eliminator applying `AddGroup.HasSubgroupChainLengthLe G l` to any finite chain `C`. -/]
theorem HasSubgroupChainLengthLe.card_sub_one_le {l : ℕ} (hl : HasSubgroupChainLengthLe G l)
    {C : Finset (Subgroup G)} (hC : IsChain (· ≤ ·) (C : Set (Subgroup G))) : C.card - 1 ≤ l :=
  hasSubgroupChainLengthLe_iff_forall_isChain.mp hl C hC

/-- Monotonicity of `Group.HasSubgroupChainLengthLe` in `l`. -/
@[to_additive /-- Monotonicity of `AddGroup.HasSubgroupChainLengthLe` in `l`. -/]
theorem HasSubgroupChainLengthLe.mono {l₁ l₂ : ℕ} (h : HasSubgroupChainLengthLe G l₁)
    (hle : l₁ ≤ l₂) : HasSubgroupChainLengthLe G l₂ :=
  fun C hCne hC ↦ (h C hCne hC).trans hle

/-- Every subgroup `K : Subgroup G` inherits any subgroup chain-length bound of `G`. -/
@[to_additive
  /-- Every additive subgroup `K : AddSubgroup G` inherits any additive subgroup chain-length bound
  of `G`. -/]
theorem HasSubgroupChainLengthLe.subgroup (K : Subgroup G) {l : ℕ}
    (hl : HasSubgroupChainLengthLe G l) : HasSubgroupChainLengthLe K l := by
  rw [hasSubgroupChainLengthLe_iff_forall_isChain]
  intro C hC
  let emb : Subgroup K ↪ Subgroup G :=
    ⟨Subgroup.map K.subtype, Subgroup.map_injective K.subtype_injective⟩
  have hchain : IsChain (· ≤ ·) ((C.map emb : Finset (Subgroup G)) : Set (Subgroup G)) := by
    intro A hA B hB hne
    rcases Finset.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
    rcases hC hA₀ hB₀ (fun h ↦ hne (congr_arg emb h)) with hAB | hBA
    · exact Or.inl (Subgroup.map_mono hAB)
    · exact Or.inr (Subgroup.map_mono hBA)
  simpa [Finset.card_map] using hl.card_sub_one_le hchain

/-- Surjective group homomorphisms transfer subgroup chain-length bounds to the codomain. -/
@[to_additive
  /-- Surjective additive group homomorphisms transfer additive subgroup chain-length bounds to the
  codomain. -/]
theorem HasSubgroupChainLengthLe.of_surjective {f : G →* H} (hf : Function.Surjective f) {l : ℕ}
    (hl : HasSubgroupChainLengthLe G l) : HasSubgroupChainLengthLe H l := by
  rw [hasSubgroupChainLengthLe_iff_forall_isChain]
  intro C hC
  let emb : Subgroup H ↪ Subgroup G := ⟨Subgroup.comap f, Subgroup.comap_injective hf⟩
  have hchain : IsChain (· ≤ ·) ((C.map emb : Finset (Subgroup G)) : Set (Subgroup G)) := by
    intro A hA B hB hne
    rcases Finset.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
    rcases hC hA₀ hB₀ (fun h ↦ hne (congr_arg emb h)) with hAB | hBA
    · exact Or.inl (Subgroup.comap_mono hAB)
    · exact Or.inr (Subgroup.comap_mono hBA)
  simpa [Finset.card_map] using hl.card_sub_one_le hchain

end ChainLength

end Group

namespace MulEquiv

/-- Subgroup chain-length bounds transfer along group isomorphisms. -/
@[to_additive AddEquiv.hasSubgroupChainLengthLe_iff
  /-- Additive subgroup chain-length bounds transfer along additive group isomorphisms. -/]
theorem hasSubgroupChainLengthLe_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) {l : ℕ} :
    Group.HasSubgroupChainLengthLe G l ↔ Group.HasSubgroupChainLengthLe H l :=
  ⟨Group.HasSubgroupChainLengthLe.of_surjective (f := e.toMonoidHom) e.surjective,
    Group.HasSubgroupChainLengthLe.of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

end MulEquiv

namespace Group

section ChainLength

variable {G H : Type*} [Group G] [Group H]

/-- A group `G` has subgroup chain length at most `0` if and only if `G` is a subsingleton. -/
@[to_additive AddGroup.hasSubgroupChainLengthLe_zero_iff
  /-- An additive group `G` has additive subgroup chain length at most `0` if and only if `G` is a
  subsingleton. -/]
theorem hasSubgroupChainLengthLe_zero_iff : HasSubgroupChainLengthLe G 0 ↔ Subsingleton G := by
  constructor
  · intro h0; rw [subsingleton_iff_forall_eq 1]; intro g; by_contra hg1; classical
    have hbot_ne_top : (⊥ : Subgroup G) ≠ ⊤ := fun hbt ↦
      hg1 (Subgroup.mem_bot.mp (by rw [hbt]; trivial))
    let C : Finset (Subgroup G) := {⊥, ⊤}
    have hCne : (C : Set (Subgroup G)).Nonempty :=
      ⟨⊥, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
    have hCchain : IsChain (· ≤ ·) (C : Set (Subgroup G)) := by
      intro A hA B hB _
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp
    have hle := h0 C hCne hCchain
    rw [Finset.card_pair hbot_ne_top] at hle; omega
  · intro _ C _ _
    have hSub : Subsingleton (Subgroup G) := ⟨fun A B ↦ SetLike.ext fun x ↦ by
      rw [Subsingleton.elim x 1]; exact ⟨fun _ ↦ B.one_mem, fun _ ↦ A.one_mem⟩⟩
    have hcard : C.card ≤ 1 := Finset.card_le_one.mpr fun A _ B _ ↦ Subsingleton.elim A B
    omega

/-- Any finite group `G` with `Nat.card G ≤ 2 ^ n` has subgroup chain length at most `n`. -/
@[to_additive AddGroup.hasSubgroupChainLengthLe_of_natCard_le_two_pow
  /-- Any finite additive group `G` with `Nat.card G ≤ 2 ^ n` has additive subgroup chain length at
  most `n`. -/]
theorem hasSubgroupChainLengthLe_of_natCard_le_two_pow [Finite G] {n : ℕ}
    (hcard : Nat.card G ≤ 2 ^ n) : HasSubgroupChainLengthLe G n :=
  fun _ _ hC ↦ Subgroup.card_sub_one_le_of_natCard_le_two_pow hC hcard

/-- Every finite group `G` has subgroup chain length at most `Nat.log 2 (Nat.card G)`. -/
@[to_additive AddGroup.hasSubgroupChainLengthLe_natLog_two_natCard
  /-- Every finite additive group `G` has additive subgroup chain length at most
  `Nat.log 2 (Nat.card G)`. -/]
theorem hasSubgroupChainLengthLe_natLog_two_natCard [Finite G] :
    HasSubgroupChainLengthLe G (Nat.log 2 (Nat.card G)) :=
  fun _ _ hC ↦ Nat.le_log_of_pow_le (by norm_num : 1 < 2)
    (Subgroup.two_pow_card_sub_one_le_natCard hC)

end ChainLength

/-! ### 2. Random Subproducts, Random Subsums, and Sequential Coin-Flip Sampling -/

section SubproductMonoid

variable {G : Type*} [Monoid G]

/-- Ordered subproduct of `s : List G` selected by `b : Fin s.length → Bool`. -/
@[expose, to_additive AddGroup.subsum
  /-- Ordered subsum of `s : List G` selected by `b : Fin s.length → Bool`. -/]
def subproduct (s : List G) (b : Fin s.length → Bool) : G :=
  (List.ofFn fun i : Fin s.length ↦ if b i then s[i] else 1).prod

/-- Definitional unfolding of `Group.subproduct`. -/
@[to_additive AddGroup.subsum_def /-- Definitional unfolding of `AddGroup.subsum`. -/]
theorem subproduct_def (s : List G) (b : Fin s.length → Bool) :
    subproduct s b = (List.ofFn fun i : Fin s.length ↦ if b i then s[i] else 1).prod := rfl

/-- The subproduct of the empty list is `1`. -/
@[to_additive (attr := simp, grind =) AddGroup.subsum_nil /-- The subsum of `[]` is `0`. -/]
theorem subproduct_nil (b : Fin ([] : List G).length → Bool) : subproduct ([] : List G) b = 1 := rfl

/-- Recursive unfolding of `Group.subproduct` on `g :: gs`. -/
@[to_additive (attr := simp, grind =) AddGroup.subsum_cons
  /-- Recursive unfolding of `AddGroup.subsum` on `g :: gs`. -/]
theorem subproduct_cons (g : G) (gs : List G) (b : Fin (g :: gs).length → Bool) :
    subproduct (g :: gs) b =
      (if b ⟨0, Nat.zero_lt_succ _⟩ then g else 1) * subproduct gs (fun i ↦ b i.succ) := by
  have h0 : b ⟨0, Nat.zero_lt_succ _⟩ = b 0 := rfl
  rw [h0]; cases hb : b 0 <;> simp [subproduct_def, List.ofFn_succ, hb]

/-- Ordered subproduct of `s : List G` against an arbitrary Boolean list `bs : List Bool`. -/
@[expose, to_additive AddGroup.subsumList
  /-- Ordered subsum of `s : List G` against an arbitrary Boolean list `bs : List Bool`. -/]
def subproductList (s : List G) (bs : List Bool) : G :=
  (s.zip bs).foldr (fun p acc ↦ (if p.2 then p.1 else 1) * acc) 1

/-- Definitional unfolding of `Group.subproductList`. -/
@[to_additive AddGroup.subsumList_def /-- Definitional unfolding of `AddGroup.subsumList`. -/]
theorem subproductList_def (s : List G) (bs : List Bool) :
    subproductList s bs = (s.zip bs).foldr (fun p acc ↦ (if p.2 then p.1 else 1) * acc) 1 := rfl

/-- `Group.subproductList` on an empty generator list equals `1`. -/
@[to_additive (attr := simp, grind =) AddGroup.subsumList_nil_left
  /-- `AddGroup.subsumList` on an empty generator list equals `0`. -/]
theorem subproductList_nil_left (bs : List Bool) : subproductList ([] : List G) bs = 1 := rfl

/-- `Group.subproductList` on an empty bit list equals `1`. -/
@[to_additive (attr := simp, grind =) AddGroup.subsumList_nil_right
  /-- `AddGroup.subsumList` on an empty bit list equals `0`. -/]
theorem subproductList_nil_right (s : List G) : subproductList s [] = 1 := by
  simp [subproductList_def]

/-- `Group.subproductList` on `g :: gs` and `b :: bs`. -/
@[to_additive (attr := simp, grind =) AddGroup.subsumList_cons_cons
  /-- `AddGroup.subsumList` on `g :: gs` and `b :: bs`. -/]
theorem subproductList_cons_cons (g : G) (gs : List G) (b : Bool) (bs : List Bool) :
    subproductList (g :: gs) (b :: bs) = (if b then g else 1) * subproductList gs bs := rfl

/-- Concatenation law for `Group.subproductList` when `bs₁.length = s₁.length`. -/
@[to_additive AddGroup.subsumList_append
  /-- Concatenation law for `AddGroup.subsumList` when `bs₁.length = s₁.length`. -/]
theorem subproductList_append : ∀ (s₁ s₂ : List G) (bs₁ bs₂ : List Bool),
    bs₁.length = s₁.length →
      subproductList (s₁ ++ s₂) (bs₁ ++ bs₂) = subproductList s₁ bs₁ * subproductList s₂ bs₂
  | [], _, bs₁, _, hbs => by obtain rfl : bs₁ = [] := List.eq_nil_of_length_eq_zero hbs; simp
  | _ :: _, _, [], _, hbs => by simp at hbs
  | _ :: gs, s₂, _ :: bs₁, bs₂, hbs => by
      simp [subproductList_append gs s₂ bs₁ bs₂ (Nat.succ.inj hbs), mul_assoc]

/-- Evaluating `Group.subproductList s` on `List.ofFn b` agrees with `Group.subproduct s b`. -/
@[to_additive (attr := simp) AddGroup.subsumList_ofFn
  /-- Evaluating `AddGroup.subsumList s` on `List.ofFn b` agrees with `AddGroup.subsum s b`. -/]
theorem subproductList_ofFn : ∀ (s : List G) (b : Fin s.length → Bool),
    subproductList s (List.ofFn b) = subproduct s b
  | [], _ => rfl
  | _ :: gs, b => by
      rw [List.ofFn_succ, subproductList_cons_cons, subproduct_cons,
        subproductList_ofFn gs (fun i ↦ b i.succ)]; rfl

/-- Whenever `bs.length = s.length`, `Group.subproductList s bs` agrees with `Group.subproduct s`
on `fun i ↦ bs[i.1]`. -/
@[to_additive AddGroup.subsumList_eq_subsum
  /-- Whenever `bs.length = s.length`, `AddGroup.subsumList s bs` agrees with `AddGroup.subsum s`
  on `fun i ↦ bs[i.1]`. -/]
theorem subproductList_eq_subproduct : ∀ (s : List G) (bs : List Bool) (hbs : bs.length = s.length),
    subproductList s bs = subproduct s (fun i ↦ bs[i.1]'(lt_of_lt_of_eq i.2 hbs.symm))
  | [], [], _ => rfl
  | [], _ :: _, hbs => by simp at hbs
  | _ :: _, [], hbs => by simp at hbs
  | _ :: gs, _ :: bs, hbs => by
      rw [subproductList_cons_cons, subproduct_cons,
        subproductList_eq_subproduct gs bs (Nat.succ.inj hbs)]; rfl

/-- Distribution of a uniform random subproduct of `s : List G`. -/
@[expose, to_additive AddGroup.randomSubsumPMF
  /-- Distribution of a uniform random subsum of `s : List G`. -/]
noncomputable def randomSubproductPMF (s : List G) : PMF G :=
  (PMF.uniformFinBool s.length).map (subproduct s)

/-- Definitional unfolding of `Group.randomSubproductPMF`. -/
@[to_additive AddGroup.randomSubsumPMF_def
  /-- Definitional unfolding of `AddGroup.randomSubsumPMF`. -/]
theorem randomSubproductPMF_def (s : List G) :
    randomSubproductPMF s = (PMF.uniformFinBool s.length).map (subproduct s) := rfl

/-- The support of `Group.randomSubproductPMF s` is `Set.range (Group.subproduct s)`. -/
@[to_additive (attr := simp) AddGroup.support_randomSubsumPMF
  /-- The support of `AddGroup.randomSubsumPMF s` is `Set.range (AddGroup.subsum s)`. -/]
theorem support_randomSubproductPMF (s : List G) :
    (randomSubproductPMF s).support = Set.range (subproduct s) := by simp [randomSubproductPMF_def]

/-- The random subproduct of `[]` is `PMF.pure 1`. -/
@[to_additive (attr := simp) AddGroup.randomSubsumPMF_nil
  /-- The random subsum of `[]` is `PMF.pure 0`. -/]
theorem randomSubproductPMF_nil : randomSubproductPMF ([] : List G) = PMF.pure 1 := by
  change (PMF.uniformFinBool 0).map (subproduct []) = PMF.pure 1
  rw [PMF.uniformFinBool_zero, PMF.pure_map, subproduct_nil]

/-- Recursive decomposition of `Group.randomSubproductPMF (g :: gs)` into one fair coin flip for
`g` followed by an independent random subproduct of `gs`. -/
@[to_additive AddGroup.randomSubsumPMF_cons
  /-- Recursive decomposition of `AddGroup.randomSubsumPMF (g :: gs)` into one fair coin flip for
  `g` followed by an independent random subsum of `gs`. -/]
theorem randomSubproductPMF_cons (g : G) (gs : List G) :
    randomSubproductPMF (g :: gs) =
      PMF.fairCoin.bind fun b ↦ (randomSubproductPMF gs).map fun r ↦ (if b then g else 1) * r := by
  change (PMF.uniformFinBool (gs.length + 1)).map (subproduct (g :: gs)) = _
  rw [PMF.uniformFinBool_succ, PMF.map_bind]
  refine congr_arg (PMF.fairCoin.bind ·) (funext fun b ↦ ?_)
  rw [randomSubproductPMF_def, PMF.map_comp, PMF.map_comp]
  congr 1; ext w; simp [Function.comp_apply, subproduct_cons]

/-- Sequential coin-flip characterization from an accumulator `acc : G` for any fair coin `coin`. -/
@[to_additive AddGroup.foldlM_coin_eq_map_add_randomSubsumPMF
  /-- Sequential coin-flip characterization from an accumulator `acc : G` for any fair coin
  `coin`. -/]
theorem foldlM_coin_eq_map_mul_randomSubproductPMF {coin : PMF Bool}
    (hcoin : coin true = (2 : ℝ≥0∞)⁻¹) :
    ∀ (s : List G) (acc : G),
      List.foldlM (m := PMF) (fun a g ↦ coin.map fun b ↦ if b then a * g else a) acc s =
        (randomSubproductPMF s).map (acc * ·)
  | [], acc => by
      change PMF.pure acc = (randomSubproductPMF []).map (acc * ·)
      rw [randomSubproductPMF_nil, PMF.pure_map, mul_one]
  | g :: gs, acc => by
      obtain rfl : coin = PMF.fairCoin := PMF.eq_fairCoin_iff.mpr hcoin
      change (PMF.fairCoin.map fun b ↦ if b then acc * g else acc).bind
          (fun acc' ↦ List.foldlM (m := PMF)
            (fun a x ↦ PMF.fairCoin.map fun b ↦ if b then a * x else a) acc' gs) =
        (randomSubproductPMF (g :: gs)).map (acc * ·)
      rw [PMF.bind_map, randomSubproductPMF_cons, PMF.map_bind]
      refine congr_arg (PMF.fairCoin.bind ·) (funext fun b ↦ ?_)
      rw [Function.comp_apply, foldlM_coin_eq_map_mul_randomSubproductPMF rfl gs, PMF.map_comp]
      congr 1; ext r; cases b <;> simp [Function.comp_apply, mul_assoc]

/-- Sequential coin-flip characterization starting from `1 : G` for any fair coin `coin`: folding
`(a, g) ↦ coin.map (fun b ↦ if b then a * g else a)` across `s` equals `randomSubproductPMF s`. -/
@[to_additive AddGroup.foldlM_coin_zero_eq_randomSubsumPMF
  /-- Sequential coin-flip characterization starting from `0 : G` for any fair coin `coin`: folding
  `(a, g) ↦ coin.map (fun b ↦ if b then a + g else a)` across `s` equals `randomSubsumPMF s`. -/]
theorem foldlM_coin_one_eq_randomSubproductPMF {coin : PMF Bool}
    (hcoin : coin true = (2 : ℝ≥0∞)⁻¹) (s : List G) :
    List.foldlM (m := PMF) (fun a g ↦ coin.map fun b ↦ if b then a * g else a) 1 s =
      randomSubproductPMF s := by
  have hid : ((1 : G) * ·) = id := funext one_mul
  rw [foldlM_coin_eq_map_mul_randomSubproductPMF hcoin s 1, hid, PMF.map_id]

/-- Specialization of `Group.foldlM_coin_eq_map_mul_randomSubproductPMF` to `PMF.fairCoin`. -/
@[to_additive (attr := simp) AddGroup.foldlM_fairCoin_eq_map_add_randomSubsumPMF
  /-- Specialization of `AddGroup.foldlM_coin_eq_map_add_randomSubsumPMF` to `PMF.fairCoin`. -/]
theorem foldlM_fairCoin_eq_map_mul_randomSubproductPMF (s : List G) (acc : G) :
    List.foldlM (m := PMF) (fun a g ↦ PMF.fairCoin.map fun b ↦ if b then a * g else a) acc s =
      (randomSubproductPMF s).map (acc * ·) :=
  foldlM_coin_eq_map_mul_randomSubproductPMF rfl s acc

/-- Specialization of `Group.foldlM_coin_one_eq_randomSubproductPMF` to `PMF.fairCoin`. -/
@[to_additive AddGroup.foldlM_fairCoin_zero_eq_randomSubsumPMF
  /-- Specialization of `AddGroup.foldlM_coin_zero_eq_randomSubsumPMF` to `PMF.fairCoin`. -/]
theorem foldlM_fairCoin_one_eq_randomSubproductPMF (s : List G) :
    List.foldlM (m := PMF) (fun a g ↦ PMF.fairCoin.map fun b ↦ if b then a * g else a) 1 s =
      randomSubproductPMF s :=
  foldlM_coin_one_eq_randomSubproductPMF rfl s

/-- Distribution of `N` independent uniform random subproducts of `s : List G`. -/
@[expose, to_additive AddGroup.randomSubsumTuplePMF
  /-- Distribution of `N` independent uniform random subsums of `s : List G`. -/]
noncomputable def randomSubproductTuplePMF (s : List G) (N : ℕ) : PMF (List G) :=
  Nat.rec (PMF.pure []) (fun _ ih ↦ ih.bind fun rs ↦ (randomSubproductPMF s).map fun r ↦ rs ++ [r])
    N

/-- At `N = 0`, `Group.randomSubproductTuplePMF s 0` is `PMF.pure []`. -/
@[to_additive (attr := simp, grind =) AddGroup.randomSubsumTuplePMF_zero
  /-- At `N = 0`, `AddGroup.randomSubsumTuplePMF s 0` is `PMF.pure []`. -/]
theorem randomSubproductTuplePMF_zero (s : List G) :
    randomSubproductTuplePMF s 0 = PMF.pure [] := rfl

/-- At `N + 1`, `Group.randomSubproductTuplePMF s (N + 1)` appends an independent draw from
`Group.randomSubproductPMF s`. -/
@[to_additive (attr := simp, grind =) AddGroup.randomSubsumTuplePMF_succ
  /-- At `N + 1`, `AddGroup.randomSubsumTuplePMF s (N + 1)` appends an independent draw from
  `AddGroup.randomSubsumPMF s`. -/]
theorem randomSubproductTuplePMF_succ (s : List G) (N : ℕ) :
    randomSubproductTuplePMF s (N + 1) =
      (randomSubproductTuplePMF s N).bind fun rs ↦ (randomSubproductPMF s).map fun r ↦ rs ++ [r] :=
  rfl

/-- Every list in the support of `Group.randomSubproductTuplePMF s N` has length `N`. -/
@[to_additive AddGroup.length_eq_of_mem_support_randomSubsumTuplePMF
  /-- Every list in the support of `AddGroup.randomSubsumTuplePMF s N` has length `N`. -/]
theorem length_eq_of_mem_support_randomSubproductTuplePMF (s : List G) :
    ∀ {N : ℕ} {rs : List G}, rs ∈ (randomSubproductTuplePMF s N).support → rs.length = N
  | 0, rs, hrs => by
      rw [randomSubproductTuplePMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hrs; simp [hrs]
  | _ + 1, rs, hrs => by
      rw [randomSubproductTuplePMF_succ, PMF.mem_support_bind_iff] at hrs
      rcases hrs with ⟨init, hinit, hrs'⟩
      rw [PMF.mem_support_map_iff] at hrs'
      rcases hrs' with ⟨_, _, rfl⟩
      simp [length_eq_of_mem_support_randomSubproductTuplePMF s hinit]

end SubproductMonoid

section SubproductGroup

variable {G : Type*} [Group G]

/-- Every subproduct of `s : List G` belongs to `Subgroup.closure {x | x ∈ s}`. -/
@[to_additive AddGroup.subsum_mem_closure
  /-- Every subsum of `s : List G` belongs to `AddSubgroup.closure {x | x ∈ s}`. -/]
theorem subproduct_mem_closure : ∀ (s : List G) (b : Fin s.length → Bool),
    subproduct s b ∈ Subgroup.closure {x | x ∈ s}
  | [], _ => by rw [subproduct_nil]; exact Subgroup.one_mem _
  | g :: gs, b => by
      rw [subproduct_cons]
      refine Subgroup.mul_mem _ ?_ (Subgroup.closure_mono (fun _ hx ↦ List.mem_cons_of_mem g hx)
        (subproduct_mem_closure gs _))
      cases b ⟨0, Nat.zero_lt_succ _⟩
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure List.mem_cons_self

/-- Every element in `(Group.randomSubproductPMF s).support` lies in
`Subgroup.closure {x | x ∈ s}`. -/
@[to_additive AddGroup.mem_closure_of_mem_support_randomSubsumPMF
  /-- Every element in `(AddGroup.randomSubsumPMF s).support` lies in
  `AddSubgroup.closure {x | x ∈ s}`. -/]
theorem mem_closure_of_mem_support_randomSubproductPMF {s : List G} {r : G}
    (hr : r ∈ (randomSubproductPMF s).support) : r ∈ Subgroup.closure {x | x ∈ s} := by
  rw [support_randomSubproductPMF] at hr; rcases hr with ⟨b, rfl⟩; exact subproduct_mem_closure s b

/-- Every tuple `rs ∈ (Group.randomSubproductTuplePMF s N).support` has length `N` and entries in
`Subgroup.closure {x | x ∈ s}`. -/
@[to_additive AddGroup.mem_support_randomSubsumTuplePMF_length_and_closure
  /-- Every tuple `rs ∈ (AddGroup.randomSubsumTuplePMF s N).support` has length `N` and entries in
  `AddSubgroup.closure {x | x ∈ s}`. -/]
theorem mem_support_randomSubproductTuplePMF_length_and_closure {s : List G} {N : ℕ} {rs : List G}
    (hrs : rs ∈ (randomSubproductTuplePMF s N).support) :
    rs.length = N ∧ ∀ r ∈ rs, r ∈ Subgroup.closure {x | x ∈ s} := by
  refine ⟨length_eq_of_mem_support_randomSubproductTuplePMF s hrs, ?_⟩
  induction N generalizing rs with
  | zero =>
      rw [randomSubproductTuplePMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hrs; simp [hrs]
  | succ _ ih =>
      rw [randomSubproductTuplePMF_succ, PMF.mem_support_bind_iff] at hrs
      rcases hrs with ⟨init, hinit, hrs'⟩
      rw [PMF.mem_support_map_iff] at hrs'
      rcases hrs' with ⟨rLast, hrLast, rfl⟩
      intro r hr
      rcases List.mem_append.mp hr with hrInit | hrSing
      · exact ih hinit r hrInit
      · exact List.mem_singleton.mp hrSing ▸ mem_closure_of_mem_support_randomSubproductPMF hrLast

/-! ### 3. Proper-Subgroup Escape and Babai--Cooperman--Finkelstein--Luks--Seress Tail Bound -/

@[to_additive]
private lemma one_half_le_map_mul_randomSubproductPMF_not_mem {K : Subgroup G} :
    ∀ {s : List G}, (∃ x ∈ s, x ∉ K) → ∀ u : G,
      (1 / 2 : ℝ≥0∞) ≤ ((randomSubproductPMF s).map (u * ·)).toOuterMeasure {r : G | r ∉ K}
  | [], ⟨_, hx, _⟩, _ => False.elim (List.not_mem_nil hx)
  | g :: gs, hex, u => by
      have hmap : (randomSubproductPMF (g :: gs)).map (u * ·) =
          PMF.fairCoin.bind fun b ↦
            (randomSubproductPMF gs).map fun r ↦ (u * if b then g else 1) * r := by
        rw [randomSubproductPMF_cons, PMF.map_bind]
        refine congr_arg (PMF.fairCoin.bind ·) (funext fun b ↦ ?_)
        rw [PMF.map_comp]; congr 1; ext r; simp [Function.comp_apply, mul_assoc]
      by_cases hgs : ∃ x ∈ gs, x ∉ K
      · rw [hmap]
        refine pmf_one_half_le_fairCoin_bind _ _ ?_ ?_
        · simpa using one_half_le_map_mul_randomSubproductPMF_not_mem hgs (u * g)
        · simpa using one_half_le_map_mul_randomSubproductPMF_not_mem hgs u
      · push Not at hgs
        have hgK : g ∉ K := by
          rcases hex with ⟨x, hx, hxK⟩
          rcases List.mem_cons.mp hx with rfl | hxgs
          · exact hxK
          · exact False.elim (hxK (hgs x hxgs))
        rw [hmap, pmf_bind_map_comm]
        refine pmf_one_half_le_bind_of_pointwise _ _ _ fun r hr_supp ↦ ?_
        have hrK : r ∈ K := (Subgroup.closure_le K).mpr (fun x hx ↦ hgs x hx)
          (mem_closure_of_mem_support_randomSubproductPMF hr_supp)
        refine pmf_one_half_le_fairCoin_map _ _ (not_and_or.mp fun ⟨hugr, hur⟩ ↦ hgK ?_)
        have hug : u * g ∈ K := (Subgroup.mul_mem_cancel_right K hrK).mp hugr
        have hu : u ∈ K := by simpa using (Subgroup.mul_mem_cancel_right K hrK).mp hur
        simpa [inv_mul_cancel_left] using K.mul_mem (K.inv_mem hu) hug

/-- If `s : List G` contains an element outside `K : Subgroup G`, then a random subproduct of `s`
falls outside `K` with probability at least `1 / 2`. -/
@[to_additive AddGroup.one_half_le_randomSubsumPMF_not_mem_of_exists_not_mem
  /-- If `s : List G` contains an element outside `K : AddSubgroup G`, then a random subsum of `s`
  falls outside `K` with probability at least `1 / 2`. -/]
theorem one_half_le_randomSubproductPMF_not_mem_of_exists_not_mem {s : List G} {K : Subgroup G}
    (hex : ∃ x ∈ s, x ∉ K) :
    (1 / 2 : ℝ≥0∞) ≤ (randomSubproductPMF s).toOuterMeasure {r : G | r ∉ K} := by
  have hid : ((1 : G) * ·) = id := funext one_mul
  have h1 := one_half_le_map_mul_randomSubproductPMF_not_mem hex 1
  rwa [hid, PMF.map_id] at h1

/-- Single-step proper-subgroup escape: if `s : List G` generates `G` and `K ≠ ⊤`, then a uniform
random subproduct of `s` lands outside `K` with probability at least `1 / 2`. -/
@[to_additive AddGroup.one_half_le_randomSubsumPMF_not_mem
  /-- Single-step proper-subgroup escape: if `s : List G` generates `G` as an additive group and
  `K ≠ ⊤`, then a uniform random subsum of `s` lands outside `K` with probability at least
  `1 / 2`. -/]
theorem one_half_le_randomSubproductPMF_not_mem {s : List G}
    (hs : Subgroup.closure {x | x ∈ s} = ⊤) {K : Subgroup G} (hK : K ≠ ⊤) :
    (1 / 2 : ℝ≥0∞) ≤ (randomSubproductPMF s).toOuterMeasure {r : G | r ∉ K} := by
  apply one_half_le_randomSubproductPMF_not_mem_of_exists_not_mem
  by_contra h_all; push Not at h_all
  exact hK (top_unique (hs ▸ (Subgroup.closure_le K).mpr fun x hx ↦ h_all x hx))

@[to_additive AddGroup.goodStepIndicator]
private noncomputable def goodStepIndicator (K : Subgroup G) (r : G) : ℕ :=
  @ite _ (r ∈ {z : G | K = ⊤ ∨ z ∉ K}) (Classical.propDecidable _) 1 0

@[to_additive AddGroup.goodStepsAux]
private noncomputable def goodStepsAux (K : Subgroup G) (rs : List G) : ℕ :=
  List.rec (motive := fun _ ↦ Subgroup G → ℕ) (fun _ ↦ 0)
    (fun r _ ih H ↦ goodStepIndicator H r + ih (H ⊔ Subgroup.closure {r})) rs K

@[to_additive AddGroup.goodStepsAux_nil]
private lemma goodStepsAux_nil (K : Subgroup G) : goodStepsAux K [] = 0 := rfl

@[to_additive AddGroup.goodStepsAux_cons]
private lemma goodStepsAux_cons (K : Subgroup G) (r : G) (rs : List G) :
    goodStepsAux K (r :: rs) = goodStepIndicator K r + goodStepsAux (K ⊔ Subgroup.closure {r}) rs :=
  rfl

@[to_additive AddGroup.closure_cons_eq_sup]
private lemma closure_cons_eq_sup (r : G) (rs : List G) :
    Subgroup.closure {x | x ∈ r :: rs} = Subgroup.closure {r} ⊔ Subgroup.closure {x | x ∈ rs} := by
  have hset : ({x | x ∈ r :: rs} : Set G) = {r} ∪ {x | x ∈ rs} := by ext x; simp
  rw [hset, Subgroup.closure_union]

@[to_additive AddGroup.goodStepsAux_append]
private lemma goodStepsAux_append : ∀ (rs₁ rs₂ : List G) (K : Subgroup G),
    goodStepsAux K (rs₁ ++ rs₂) =
      goodStepsAux K rs₁ + goodStepsAux (K ⊔ Subgroup.closure {x | x ∈ rs₁}) rs₂
  | [], _, _ => by simp [goodStepsAux_nil]
  | r :: rs₁, rs₂, K => by
      have hsup : (K ⊔ Subgroup.closure {r}) ⊔ Subgroup.closure {x | x ∈ rs₁} =
          K ⊔ Subgroup.closure {x | x ∈ r :: rs₁} := by rw [closure_cons_eq_sup, sup_assoc]
      rw [List.cons_append, goodStepsAux_cons, goodStepsAux_cons,
        goodStepsAux_append rs₁ rs₂, hsup, add_assoc]

@[to_additive AddGroup.goodStepsAux_snoc]
private lemma goodStepsAux_snoc (rs : List G) (r : G) :
    goodStepsAux (⊥ : Subgroup G) (rs ++ [r]) =
      goodStepsAux (⊥ : Subgroup G) rs + goodStepIndicator (Subgroup.closure {x | x ∈ rs}) r := by
  rw [goodStepsAux_append, bot_sup_eq, goodStepsAux_cons, goodStepsAux_nil, add_zero]

@[to_additive AddGroup.exists_chain_of_sup_closure_ne_top]
private lemma exists_chain_of_sup_closure_ne_top :
    ∀ (rs : List G) (K : Subgroup G), K ⊔ Subgroup.closure {x | x ∈ rs} ≠ ⊤ →
      ∃ C : Finset (Subgroup G),
        (C : Set (Subgroup G)).Nonempty ∧ IsChain (· ≤ ·) (C : Set (Subgroup G)) ∧
        (∀ H ∈ C, K ≤ H) ∧ C.card = goodStepsAux K rs + 2
  | [], K, hne => by
      classical
      have hKtop : K ≠ ⊤ := by simpa using hne
      refine ⟨{K, ⊤}, ⟨K, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩, ?_, ?_,
        by simp [goodStepsAux_nil, Finset.card_pair hKtop]⟩
      · intro A hA B hB _
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hH'
        · exact le_rfl
        · exact Finset.mem_singleton.mp hH' ▸ le_top
  | r :: rs, K, hne => by
      classical
      have hK'ne : (K ⊔ Subgroup.closure {r}) ⊔ Subgroup.closure {x | x ∈ rs} ≠ ⊤ := by
        rwa [sup_assoc, ← closure_cons_eq_sup]
      have hKtop : K ≠ ⊤ := fun htop ↦ hne (top_unique (htop ▸ le_sup_left))
      obtain ⟨C', hC'ne, hC'chain, hC'le, hC'card⟩ :=
        exists_chain_of_sup_closure_ne_top rs (K ⊔ Subgroup.closure {r}) hK'ne
      by_cases hrK : r ∈ K
      · have hind0 : goodStepIndicator K r = 0 := by simp [goodStepIndicator, hKtop, hrK]
        refine ⟨C', hC'ne, hC'chain, fun H hH ↦ le_sup_left.trans (hC'le H hH), ?_⟩
        rw [goodStepsAux_cons, hind0, zero_add, hC'card]
      · have hind1 : goodStepIndicator K r = 1 := by simp [goodStepIndicator, hrK]
        have hK_notMem : K ∉ C' := fun hKC' ↦
          hrK (hC'le K hKC' ((le_sup_right : Subgroup.closure {r} ≤ K ⊔ Subgroup.closure {r})
            (Subgroup.subset_closure rfl)))
        refine ⟨insert K C', ⟨K, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩, ?_, ?_, ?_⟩
        · rw [Finset.coe_insert]
          exact hC'chain.insert fun H hH _ ↦ Or.inl (le_sup_left.trans (hC'le H hH))
        · intro H hH
          rcases Finset.mem_insert.mp hH with rfl | hHC'
          · exact le_rfl
          · exact le_sup_left.trans (hC'le H hHC')
        · rw [Finset.card_insert_of_notMem hK_notMem, hC'card, goodStepsAux_cons, hind1]
          omega

@[to_additive AddGroup.goodStepsAux_bot_add_one_le]
private lemma goodStepsAux_bot_add_one_le {l : ℕ} (hl : HasSubgroupChainLengthLe G l)
    {rs : List G} (hrs : Subgroup.closure {x | x ∈ rs} ≠ ⊤) :
    goodStepsAux (⊥ : Subgroup G) rs + 1 ≤ l := by
  have hsup : (⊥ : Subgroup G) ⊔ Subgroup.closure {x | x ∈ rs} ≠ ⊤ := by simpa using hrs
  obtain ⟨C, hCne, hCchain, _, hCcard⟩ := exists_chain_of_sup_closure_ne_top rs ⊥ hsup
  have hbound := hl C hCne hCchain
  omega

@[to_additive AddGroup.one_half_le_randomSubsumPMF_goodEvent]
private lemma one_half_le_randomSubproductPMF_goodEvent {s : List G}
    (hs : Subgroup.closure {x | x ∈ s} = ⊤) (K : Subgroup G) :
    (1 / 2 : ℝ≥0∞) ≤ (randomSubproductPMF s).toOuterMeasure {z : G | K = ⊤ ∨ z ∉ K} := by
  rcases eq_or_ne K ⊤ with rfl | hK
  · have huniv : ({z : G | (⊤ : Subgroup G) = ⊤ ∨ z ∉ (⊤ : Subgroup G)} : Set G) = Set.univ := by
      ext z; simp
    rw [huniv, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_univ, (randomSubproductPMF s).tsum_coe]; norm_num
  · have hset : ({z : G | K = ⊤ ∨ z ∉ K} : Set G) = {z : G | z ∉ K} := by ext z; simp [hK]
    rw [hset]; exact one_half_le_randomSubproductPMF_not_mem hs hK

/-- Sharpened Hoeffding tail bound (exponent denominator `2`) for `k * l` independent random
subproducts failing to generate `G`. -/
@[to_additive AddGroup.prob_not_closure_randomSubsumTuple_eq_top_le_half
  /-- Sharpened Hoeffding tail bound (exponent denominator `2`) for `k * l` independent random
  subsums failing to generate `G`. -/]
theorem prob_not_closure_randomSubproductTuple_eq_top_le_half {s : List G} {l k : ℕ}
    (hl : HasSubgroupChainLengthLe G l) (hs : Subgroup.closure {x | x ∈ s} = ⊤) (hk : 3 ≤ k) :
    ((randomSubproductTuplePMF s (k * l)).toOuterMeasure
      {rs : List G | Subgroup.closure {x | x ∈ rs} ≠ ⊤}).toReal ≤
      Real.exp (- (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (l : ℝ) / 2) := by
  let u : ℝ := 2 * (1 - 2 / (k : ℝ))
  have hu : 0 ≤ u := subproduct_hoeffding_u_nonneg hk
  have hmom := pmf_tuple_exp_steps_le (randomSubproductPMF s) (randomSubproductTuplePMF s)
    (randomSubproductTuplePMF_zero s) (randomSubproductTuplePMF_succ s)
    (goodStepsAux (⊥ : Subgroup G))
    (fun rs ↦ {z : G | Subgroup.closure {x | x ∈ rs} = ⊤ ∨ z ∉ Subgroup.closure {x | x ∈ rs}})
    (goodStepsAux_nil ⊥) goodStepsAux_snoc
    (fun rs ↦ one_half_le_randomSubproductPMF_goodEvent hs (Subgroup.closure {x | x ∈ rs})) hu
    (k * l)
  have hsteps : ∀ rs ∈ ({rs : List G | Subgroup.closure {x | x ∈ rs} ≠ ⊤} : Set (List G)),
      goodStepsAux (⊥ : Subgroup G) rs ≤ l :=
    fun _ hrs ↦ Nat.le_of_succ_le (goodStepsAux_bot_add_one_le hl hrs)
  have hmarkov := pmf_markov_exp_bound (randomSubproductTuplePMF s (k * l))
    {rs : List G | Subgroup.closure {x | x ∈ rs} ≠ ⊤} (goodStepsAux (⊥ : Subgroup G)) hu hsteps hmom
  rwa [subproduct_hoeffding_exponent_eq hk] at hmarkov

/-- Babai--Cooperman--Finkelstein--Luks--Seress / Seress exponential tail bound: if `G` has
subgroup chain length at most `l`, `s : List G` generates `G`, and `3 ≤ k`, then `k * l`
independent random subproducts of `s` fail to generate `G` with probability at most
`Real.exp (- (1 - 2 / k) ^ 2 * k * l / 4)`. -/
@[to_additive AddGroup.prob_not_closure_randomSubsumTuple_eq_top_le
  /-- Babai--Cooperman--Finkelstein--Luks--Seress / Seress exponential tail bound for additive
  groups: if `G` has additive subgroup chain length at most `l`, `s : List G` generates `G`, and
  `3 ≤ k`, then `k * l` independent random subsums of `s` fail to generate `G` with probability at
  most `Real.exp (- (1 - 2 / k) ^ 2 * k * l / 4)`. -/]
theorem prob_not_closure_randomSubproductTuple_eq_top_le {s : List G} {l k : ℕ}
    (hl : HasSubgroupChainLengthLe G l) (hs : Subgroup.closure {x | x ∈ s} = ⊤) (hk : 3 ≤ k) :
    ((randomSubproductTuplePMF s (k * l)).toOuterMeasure
      {rs : List G | Subgroup.closure {x | x ∈ rs} ≠ ⊤}).toReal ≤
      Real.exp (- (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (l : ℝ) / 4) :=
  (prob_not_closure_randomSubproductTuple_eq_top_le_half hl hs hk).trans
    (subproduct_hoeffding_half_le_quarter k l)

/-- Complementary generation lower bound: `k * l` independent random subproducts of a generating
list `s` generate `G` with probability at least `1 - Real.exp (- (1 - 2 / k) ^ 2 * k * l / 4)`. -/
@[to_additive AddGroup.one_sub_exp_le_prob_closure_randomSubsumTuple_eq_top
  /-- Complementary generation lower bound for additive groups: `k * l` independent random subsums
  of a generating list `s` generate `G` with probability at least
  `1 - Real.exp (- (1 - 2 / k) ^ 2 * k * l / 4)`. -/]
theorem one_sub_exp_le_prob_closure_randomSubproductTuple_eq_top {s : List G} {l k : ℕ}
    (hl : HasSubgroupChainLengthLe G l) (hs : Subgroup.closure {x | x ∈ s} = ⊤) (hk : 3 ≤ k) :
    1 - Real.exp (- (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (l : ℝ) / 4) ≤
      ((randomSubproductTuplePMF s (k * l)).toOuterMeasure
        {rs : List G | Subgroup.closure {x | x ∈ rs} = ⊤}).toReal := by
  rw [pmf_one_sub_toReal_compl (randomSubproductTuplePMF s (k * l))
    {rs : List G | Subgroup.closure {x | x ∈ rs} = ⊤}]
  exact sub_le_sub_left (prob_not_closure_randomSubproductTuple_eq_top_le hl hs hk) 1

/-- Finite-group specialization of `Group.prob_not_closure_randomSubproductTuple_eq_top_le` under
`Nat.card G ≤ 2 ^ l`. -/
@[to_additive AddGroup.prob_not_closure_randomSubsumTuple_eq_top_le_of_natCard_le_two_pow
  /-- Finite-group specialization of `AddGroup.prob_not_closure_randomSubsumTuple_eq_top_le` under
  `Nat.card G ≤ 2 ^ l`. -/]
theorem prob_not_closure_randomSubproductTuple_eq_top_le_of_natCard_le_two_pow [Finite G]
    {s : List G} {l k : ℕ} (hcard : Nat.card G ≤ 2 ^ l) (hs : Subgroup.closure {x | x ∈ s} = ⊤)
    (hk : 3 ≤ k) :
    ((randomSubproductTuplePMF s (k * l)).toOuterMeasure
      {rs : List G | Subgroup.closure {x | x ∈ rs} ≠ ⊤}).toReal ≤
      Real.exp (- (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (l : ℝ) / 4) :=
  prob_not_closure_randomSubproductTuple_eq_top_le
    (hasSubgroupChainLengthLe_of_natCard_le_two_pow hcard) hs hk

end SubproductGroup

end Group

/-! ### Asymptotic Multiplier Selection for Prescribed Exponential Base `c > 1` -/

namespace Real

private lemma div_sixteen_add_one_le_exp_subproductRate {k : ℕ} (hk : 4 ≤ k) :
    (k : ℝ) / 16 + 1 ≤ Real.exp ((1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) / 4) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hdiv : 2 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsq : (1 / 4 : ℝ) ≤ (1 - 2 / (k : ℝ)) ^ 2 := by nlinarith
  have hrate : (k : ℝ) / 16 ≤ (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ (k : ℝ) / 4); linarith
  exact (Real.add_one_le_exp ((k : ℝ) / 16)).trans (Real.exp_le_exp.mpr hrate)

/-- The single-unit random-subproduct exponential factor `Real.exp ((1 - 2 / k) ^ 2 * k / 4)`
diverges to `+∞` as `k → ∞`. -/
theorem tendsto_exp_subproductRate_atTop :
    Filter.Tendsto (fun k : ℕ ↦ Real.exp ((1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) / 4))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨4, fun _ hk ↦ div_sixteen_add_one_le_exp_subproductRate hk⟩) ?_
  exact Filter.Tendsto.atTop_add
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 16)) tendsto_const_nhds

/-- For every real constant `c > 1`, there exists an integer `k ≥ 3` such that
`c ≤ Real.exp ((1 - 2 / k) ^ 2 * k / 4)`. -/
theorem exists_nat_three_le_le_exp_subproductRate {c : ℝ} (hc : 1 < c) :
    ∃ k : ℕ, 3 ≤ k ∧ c ≤ Real.exp ((1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) / 4) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (16 * c)
  have hm4 : 4 ≤ m := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (m : ℝ))
  refine ⟨m, by omega, (by linarith : c ≤ (m : ℝ) / 16 + 1).trans
    (div_sixteen_add_one_le_exp_subproductRate hm4)⟩

/-- Whenever `0 < c` and `c ≤ Real.exp ((1 - 2 / k) ^ 2 * k / 4)`, we have
`Real.exp (- (1 - 2 / k) ^ 2 * k * n / 4) ≤ 1 / c ^ n` for every `n : ℕ`. -/
theorem exp_neg_subproductRate_mul_le_one_div_pow {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : c ≤ Real.exp ((1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) / 4)) (n : ℕ) :
    Real.exp (- (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (n : ℝ) / 4) ≤ 1 / c ^ n := by
  set R : ℝ := (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) / 4
  have hpow : c ^ n ≤ Real.exp ((n : ℝ) * R) :=
    (Real.exp_nat_mul R n).symm ▸ pow_le_pow_left₀ hc.le hk n
  have hexp : Real.exp (- (1 - 2 / (k : ℝ)) ^ 2 * (k : ℝ) * (n : ℝ) / 4) =
      (Real.exp ((n : ℝ) * R))⁻¹ := by rw [← Real.exp_neg]; congr 1; dsimp only [R]; ring
  rw [hexp, one_div]; exact inv_anti₀ (pow_pos hc n) hpow

end Real

namespace Group

/-- Uniform multiplier corollary: for every `c > 1`, there exists `k ≥ 3` such that `1 / c ^ n < 1`
for all `n > 0` and for every group `G` with `HasSubgroupChainLengthLe G l` and generating list
`s`, `k * l` random subproducts fail to generate `G` with probability at most `1 / c ^ l`. -/
@[to_additive AddGroup.exists_nat_three_le_prob_not_closure_randomSubsumTuple_le_one_div_pow
  /-- Uniform multiplier corollary for additive groups: for every `c > 1`, there exists `k ≥ 3`
  such that `1 / c ^ n < 1` for all `n > 0` and for every additive group `G` with
  `HasSubgroupChainLengthLe G l` and generating list `s`, `k * l` random subsums fail to generate
  `G` with probability at most `1 / c ^ l`. -/]
theorem exists_nat_three_le_prob_not_closure_randomSubproductTuple_le_one_div_pow {c : ℝ}
    (hc : 1 < c) :
    ∃ k : ℕ, 3 ≤ k ∧ (∀ n : ℕ, 0 < n → 1 / c ^ n < 1) ∧
      ∀ {G : Type*} [Group G] {s : List G} {l : ℕ},
        HasSubgroupChainLengthLe G l → Subgroup.closure {x | x ∈ s} = ⊤ →
          ((randomSubproductTuplePMF s (k * l)).toOuterMeasure
            {rs : List G | Subgroup.closure {x | x ∈ rs} ≠ ⊤}).toReal ≤ 1 / c ^ l := by
  obtain ⟨k, hk3, hkc⟩ := Real.exists_nat_three_le_le_exp_subproductRate hc
  refine ⟨k, hk3, fun n hn ↦ ?_, fun {G} _ {s l} hl hs ↦
    (prob_not_closure_randomSubproductTuple_eq_top_le hl hs hk3).trans
      (Real.exp_neg_subproductRate_mul_le_one_div_pow (by linarith : 0 < c) hkc l)⟩
  have hgt : 1 < c ^ n := one_lt_pow₀ hc hn.ne'
  exact (div_lt_one (by positivity)).mpr hgt

end Group

/-! ### 4. Non-Abelian Chain-Length Extremality and Sharpness on `DihedralGroup 4` -/

namespace DihedralGroup

open _root_.DihedralGroup (r sr)

/-- `DihedralGroup 4` (order `8`) is non-abelian: `r 1` and `sr 0` do not commute. -/
theorem exists_mul_ne_comm_four : ∃ x y : DihedralGroup 4, x * y ≠ y * x := ⟨r 1, sr 0, by decide⟩

/-- `DihedralGroup 4` has subgroup chain length at most `3 = log₂ 8`. -/
theorem hasSubgroupChainLengthLe_four_three :
    Group.HasSubgroupChainLengthLe (DihedralGroup 4) 3 := by
  apply Group.hasSubgroupChainLengthLe_of_natCard_le_two_pow
  rw [Nat.card_eq_fintype_card, DihedralGroup.card]; norm_num

private def reflZeroSubgroupFour : Subgroup (DihedralGroup 4) where
  carrier := {g | g = r 0 ∨ g = sr 0}
  mul_mem' ha hb := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  one_mem' := Or.inl rfl
  inv_mem' ha := by rcases ha with rfl | rfl <;> decide

private def evenKleinSubgroupFour : Subgroup (DihedralGroup 4) where
  carrier := {g | g = r 0 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2}
  mul_mem' ha hb := by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  one_mem' := Or.inl rfl
  inv_mem' ha := by rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- Explicit strictly increasing chain `⊥ < ⟨sr 0⟩ < ⟨r 2, sr 0⟩ < ⊤` of length `3` in
`DihedralGroup 4`. -/
theorem strict_chain_length_three_four :
    (⊥ : Subgroup (DihedralGroup 4)) < Subgroup.closure {sr 0} ∧
      Subgroup.closure ({sr 0} : Set (DihedralGroup 4)) < Subgroup.closure {r 2, sr 0} ∧
      Subgroup.closure ({r 2, sr 0} : Set (DihedralGroup 4)) < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_,
    lt_of_le_of_ne (Subgroup.closure_mono (by intro x hx; simp_all)) fun h ↦ ?_,
    lt_of_le_of_ne le_top fun h ↦ ?_⟩
  · have heq : (sr 0 : DihedralGroup 4) = 1 :=
      Subgroup.mem_bot.mp (h ▸ Subgroup.subset_closure rfl)
    revert heq; decide
  · have hle : Subgroup.closure ({sr 0} : Set (DihedralGroup 4)) ≤ reflZeroSubgroupFour :=
      (Subgroup.closure_le reflZeroSubgroupFour).mpr fun _ hx ↦
        Set.mem_singleton_iff.mp hx ▸ Or.inr rfl
    have hr2 : (r 2 : DihedralGroup 4) ∈ reflZeroSubgroupFour :=
      hle (h.symm ▸ Subgroup.subset_closure (by simp))
    rcases hr2 with h0 | hsr
    · revert h0; decide
    · revert hsr; decide
  · have hle : Subgroup.closure ({r 2, sr 0} : Set (DihedralGroup 4)) ≤ evenKleinSubgroupFour :=
      (Subgroup.closure_le evenKleinSubgroupFour).mpr fun _ hx ↦ by
        rcases hx with rfl | hsr
        · exact Or.inr (Or.inl rfl)
        · exact Set.mem_singleton_iff.mp hsr ▸ Or.inr (Or.inr (Or.inl rfl))
    rcases hle (h.symm ▸ Subgroup.mem_top (x := r 1)) with h0 | h2 | hsr0 | hsr2
    · revert h0; decide
    · revert h2; decide
    · revert hsr0; decide
    · revert hsr2; decide

/-- `DihedralGroup 4` does not have subgroup chain length at most `2`. -/
theorem not_hasSubgroupChainLengthLe_four_two :
    ¬ Group.HasSubgroupChainLengthLe (DihedralGroup 4) 2 := by
  intro h2; classical
  obtain ⟨h01, h12, h23⟩ := strict_chain_length_three_four
  have h02 := h01.trans h12
  have h03 := h02.trans h23
  have h13 := h12.trans h23
  let C : Finset (Subgroup (DihedralGroup 4)) :=
    {⊥, Subgroup.closure {sr 0}, Subgroup.closure {r 2, sr 0}, ⊤}
  have hCcard : C.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23.ne]
    · simp [h12.ne, h13.ne]
    · simp [h01.ne, h02.ne, h03.ne]
  have hCchain : IsChain (· ≤ ·) (C : Set (Subgroup (DihedralGroup 4))) := by
    intro A hA B hB _
    simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl le_rfl | exact Or.inl h01.le | exact Or.inr h01.le |
      exact Or.inl h02.le | exact Or.inr h02.le | exact Or.inl h03.le | exact Or.inr h03.le |
      exact Or.inl h12.le | exact Or.inr h12.le | exact Or.inl h13.le | exact Or.inr h13.le |
      exact Or.inl h23.le | exact Or.inr h23.le
  have hle := h2.card_sub_one_le hCchain
  rw [hCcard] at hle; omega

/-- The two-element list `[r 1, sr 0]` generates the non-abelian group `DihedralGroup 4`. -/
theorem closure_r_one_sr_zero_four :
    Subgroup.closure {x : DihedralGroup 4 | x ∈ ([r 1, sr 0] : List (DihedralGroup 4))} = ⊤ := by
  refine top_unique fun g _ ↦ ?_
  let S := Subgroup.closure {x : DihedralGroup 4 | x ∈ ([r 1, sr 0] : List (DihedralGroup 4))}
  have hr1 : (r 1 : DihedralGroup 4) ∈ S := Subgroup.subset_closure (by simp)
  have hsr0 : (sr 0 : DihedralGroup 4) ∈ S := Subgroup.subset_closure (by simp)
  have hr2 : (r 2 : DihedralGroup 4) ∈ S :=
    (by decide : (r 1 : DihedralGroup 4) * r 1 = r 2) ▸ S.mul_mem hr1 hr1
  have hr3 : (r 3 : DihedralGroup 4) ∈ S :=
    (by decide : (r 2 : DihedralGroup 4) * r 1 = r 3) ▸ S.mul_mem hr2 hr1
  have hrot : ∀ i : ZMod 4, (r i : DihedralGroup 4) ∈ S := fun i ↦ by
    fin_cases i; exacts [S.one_mem, hr1, hr2, hr3]
  cases g with
  | r i => exact hrot i
  | sr i => exact (by simp : (sr 0 : DihedralGroup 4) * r i = sr i) ▸ S.mul_mem hsr0 (hrot i)

/-- The nontrivial list `[r 2, sr 0]` fails to generate `DihedralGroup 4`. -/
theorem closure_r_two_sr_zero_ne_top_four :
    Subgroup.closure {x : DihedralGroup 4 | x ∈ ([r 2, sr 0] : List (DihedralGroup 4))} ≠ ⊤ := by
  have hset : ({x : DihedralGroup 4 | x ∈ ([r 2, sr 0] : List (DihedralGroup 4))} :
      Set (DihedralGroup 4)) = {r 2, sr 0} := by ext x; simp
  rw [hset]; exact strict_chain_length_three_four.2.2.ne

/-- Single-step sharpness: for `s = [r 2, sr 0]`, a random subproduct escapes `⟨r 2, sr 0⟩` with
probability `0`. -/
theorem randomSubproductPMF_r_two_sr_zero_not_mem_eq_zero :
    (Group.randomSubproductPMF ([r 2, sr 0] : List (DihedralGroup 4))).toOuterMeasure
      {g : DihedralGroup 4 |
        g ∉ Subgroup.closure ({r 2, sr 0} : Set (DihedralGroup 4))} = 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine (tsum_congr fun g ↦ ?_).trans tsum_zero
  by_cases hg : g ∈ Subgroup.closure ({r 2, sr 0} : Set (DihedralGroup 4))
  · simp [hg]
  · have hp0 : Group.randomSubproductPMF ([r 2, sr 0] : List (DihedralGroup 4)) g = 0 := by
      rw [PMF.apply_eq_zero_iff]; intro hsupp
      have hmem := Group.mem_closure_of_mem_support_randomSubproductPMF hsupp
      have hset : ({x : DihedralGroup 4 | x ∈ ([r 2, sr 0] : List (DihedralGroup 4))} :
          Set (DihedralGroup 4)) = {r 2, sr 0} := by ext x; simp
      exact hg (hset ▸ hmem)
    simp [hp0]

/-- Tuple sharpness: for `s = [r 2, sr 0]` in `DihedralGroup 4` and every `N : ℕ`, `N` independent
random subproducts fail to generate `DihedralGroup 4` with probability `1`. -/
theorem prob_not_closure_randomSubproductTuple_r_two_sr_zero_eq_one (N : ℕ) :
    ((Group.randomSubproductTuplePMF ([r 2, sr 0] : List (DihedralGroup 4)) N).toOuterMeasure
      {rs : List (DihedralGroup 4) | Subgroup.closure {x | x ∈ rs} ≠ ⊤}).toReal = 1 := by
  set P := Group.randomSubproductTuplePMF ([r 2, sr 0] : List (DihedralGroup 4)) N
  have houter : P.toOuterMeasure
      {rs : List (DihedralGroup 4) | Subgroup.closure {x | x ∈ rs} ≠ ⊤} = 1 := by
    rw [PMF.toOuterMeasure_apply]
    refine (tsum_congr fun rs ↦ ?_).trans P.tsum_coe
    by_cases hp : P rs = 0
    · simp [hp]
    · have hall := (Group.mem_support_randomSubproductTuplePMF_length_and_closure
        ((PMF.mem_support_iff _ _).mpr hp)).2
      have hle : Subgroup.closure {x | x ∈ rs} ≤
          Subgroup.closure {x : DihedralGroup 4 | x ∈ ([r 2, sr 0] : List (DihedralGroup 4))} :=
        (Subgroup.closure_le _).mpr fun x hx ↦ hall x hx
      exact Set.indicator_of_mem (fun (htop : Subgroup.closure {x | x ∈ rs} = ⊤) ↦
        closure_r_two_sr_zero_ne_top_four (top_unique (htop ▸ hle))) P
  rw [houter, ENNReal.toReal_one]

end DihedralGroup

end PaperLib
