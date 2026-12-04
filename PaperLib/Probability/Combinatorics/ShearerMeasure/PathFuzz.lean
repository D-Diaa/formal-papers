module

public import PaperLib.Probability.Combinatorics.ShearerMeasure.Basic
public import PaperLib.Probability.Independence.BlockFactor

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Shearer's Measure on the $k$-Fuzz of $\mathbb{Z}$, $\mathbb{N}$, and Finite Paths

Critical Shearer thresholds, explicit $(k + 1)$-block factor zero–one switch realization,
finite-path recurrence and ratio analysis, finite inhomogeneous factor representation, and the
sharp $(k + 1)$-factor representability boundary on `SimpleGraph.graphPower` of `intLineGraph`,
`natLineGraph`, and `pathGraph n`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

section Helpers

private lemma measurableSet_eval_bool {V : Type*} (v : V) (b : Bool) :
    MeasurableSet {σ : V → Bool | σ v = b} :=
  (measurableSet_singleton b).preimage (measurable_pi_apply v)

private lemma measurableSet_pair_false_bool {V : Type*} (u v : V) :
    MeasurableSet {σ : V → Bool | σ u = false ∧ σ v = false} :=
  (measurableSet_eval_bool u false).inter (measurableSet_eval_bool v false)

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma bernoulliProdMeasure_real_inter {ι : Type*} (p : ι → unitInterval) (S : Finset ι)
    (b : ι → Bool) :
    (bernoulliProdMeasure p).real {x : ι → Bool | ∀ u ∈ S, x u = b u} =
      ∏ u ∈ S, if b u then (p u : ℝ) else 1 - (p u : ℝ) := by
  rw [measureReal_def, show {x : ι → Bool | ∀ u ∈ S, x u = b u} =
      ⋂ u ∈ S, (fun x : ι → Bool ↦ x u) ⁻¹' ({b u} : Set Bool) by ext x; simp,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_eval_bernoulliProdMeasure p)) S
      (fun _ _ ↦ .of_discrete), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  cases b u <;> simp only [Bool.false_eq_true, ↓reduceIte, ← measureReal_def]
  exacts [bernoulliProdMeasure_real_eval_false p u, bernoulliProdMeasure_real_eval_true p u]

private lemma bernoulliProdMeasure_real_false_and_true {ι : Type*} (p : ι → unitInterval)
    {v : ι} {T : Finset ι} (hv : v ∉ T) :
    (bernoulliProdMeasure p).real {x : ι → Bool | x v = false ∧ ∀ u ∈ T, x u = true} =
      (1 - (p v : ℝ)) * ∏ u ∈ T, (p u : ℝ) := by
  classical
  have hne : ∀ u ∈ T, u ≠ v := fun u hu e ↦ hv (e ▸ hu)
  rw [show {x : ι → Bool | x v = false ∧ ∀ u ∈ T, x u = true} =
      {x : ι → Bool | ∀ u ∈ insert v T, x u = decide (u ≠ v)} by
        ext x; simp only [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, ne_eq,
          not_true_eq_false, decide_false]
        exact and_congr_right fun _ ↦ forall₂_congr fun u hu ↦ by simp [hne u hu],
    bernoulliProdMeasure_real_inter, Finset.prod_insert hv]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact congrArg _ (Finset.prod_congr rfl fun u hu ↦ by simp [hne u hu])

private lemma prod_Ico_div_succ {b : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hb : ∀ t, m ≤ t → t ≤ n → b t ≠ 0) :
    (∏ t ∈ Finset.Ico m n, b (t + 1) / b t) = b n / b m := by
  induction n with
  | zero => rw [show m = 0 by omega]; simp [hb 0 hmn le_rfl]
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp [hb _ le_rfl le_rfl]
    · rw [Finset.prod_Ico_succ_top (by omega), ih (by omega) fun t h1 _ ↦ hb t h1 (by omega)]
      field_simp [hb m (by omega) (by omega), hb n (by omega) (by omega)]

private lemma measureReal_eval_true_of_false {V : Type*} {μ : Measure (V → Bool)}
    [IsProbabilityMeasure μ] {v : V} {p : ℝ} (h : μ.real {σ : V → Bool | σ v = false} = 1 - p) :
    μ.real {σ : V → Bool | σ v = true} = p := by
  rw [show {σ : V → Bool | σ v = true} = {σ : V → Bool | σ v = false}ᶜ by ext σ; simp,
    probReal_compl_eq_one_sub (measurableSet_eval_bool v false), h]; ring

end Helpers

/-! ### $k$-fuzz graphs on `Fin n`, `ℕ`, and `ℤ` -/

section KFuzzGraphs

theorem adj_graphPower_intLineGraph_iff {k : ℕ} {u v : ℤ} :
    (SimpleGraph.intLineGraph.graphPower k).Adj u v ↔ u ≠ v ∧ (u - v).natAbs ≤ k := by
  simp [SimpleGraph.graphPower_adj, SimpleGraph.edist_intLineGraph]

theorem adj_graphPower_natLineGraph_iff {k : ℕ} {u v : ℕ} :
    (SimpleGraph.natLineGraph.graphPower k).Adj u v ↔ u ≠ v ∧ ((u : ℤ) - v).natAbs ≤ k := by
  simp [SimpleGraph.graphPower_adj, SimpleGraph.edist_natLineGraph]

theorem adj_graphPower_pathGraph_iff {n k : ℕ} {u v : Fin n} :
    ((SimpleGraph.pathGraph n).graphPower k).Adj u v ↔ u ≠ v ∧ ((u.1 : ℤ) - v.1).natAbs ≤ k := by
  simp [SimpleGraph.graphPower_adj, SimpleGraph.edist_pathGraph]

/-- Whenever $n \le k + 1$, the $k$-fuzz of `pathGraph n` is the complete graph $\top$. -/
theorem graphPower_pathGraph_eq_top_of_le {n k : ℕ} (hnk : n ≤ k + 1) :
    (SimpleGraph.pathGraph n).graphPower k = ⊤ := by
  ext u v; rw [adj_graphPower_pathGraph_iff, SimpleGraph.top_adj]
  exact ⟨And.left, fun hne ↦ ⟨hne, by omega⟩⟩

/-- Whenever $1 \le n \le k + 1$, the $k$-fuzz and $(n - 1)$-fuzz of `pathGraph n` coincide. -/
theorem graphPower_pathGraph_eq_of_le {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k + 1) :
    (SimpleGraph.pathGraph n).graphPower k = (SimpleGraph.pathGraph n).graphPower (n - 1) := by
  rw [graphPower_pathGraph_eq_top_of_le hnk, graphPower_pathGraph_eq_top_of_le (by omega)]

/-- Induced embedding of `SimpleGraph.pathGraph n` into `SimpleGraph.natLineGraph`. -/
def pathGraphToNatLineEmbedding (n : ℕ) : SimpleGraph.pathGraph n ↪g SimpleGraph.natLineGraph :=
  ⟨⟨Fin.val, Fin.val_injective⟩, fun {_ _} ↦ by
    simp only [Function.Embedding.coeFn_mk, SimpleGraph.natLineGraph_adj, SimpleGraph.pathGraph_adj,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega⟩

/-- Induced embedding of `SimpleGraph.natLineGraph` into `SimpleGraph.intLineGraph`. -/
def natLineToIntLineEmbedding : SimpleGraph.natLineGraph ↪g SimpleGraph.intLineGraph :=
  ⟨⟨Nat.cast, Nat.cast_injective⟩, by
    simp [SimpleGraph.intLineGraph_adj, SimpleGraph.natLineGraph_adj]⟩

/-- Induced embedding of `SimpleGraph.pathGraph n` into `SimpleGraph.intLineGraph`. -/
def pathGraphToIntLineEmbedding (n : ℕ) : SimpleGraph.pathGraph n ↪g SimpleGraph.intLineGraph :=
  natLineToIntLineEmbedding.comp (pathGraphToNatLineEmbedding n)

/-- Induced embedding of `(pathGraph n).graphPower k` into `natLineGraph.graphPower k`. -/
def pathGraphFuzzToNatFuzzEmbedding (n k : ℕ) :
    (SimpleGraph.pathGraph n).graphPower k ↪g SimpleGraph.natLineGraph.graphPower k :=
  ⟨⟨Fin.val, Fin.val_injective⟩, by simp [Fin.ext_iff]⟩

/-- Induced embedding of `natLineGraph.graphPower k` into `intLineGraph.graphPower k`. -/
def natFuzzToIntFuzzEmbedding (k : ℕ) :
    SimpleGraph.natLineGraph.graphPower k ↪g SimpleGraph.intLineGraph.graphPower k :=
  ⟨⟨Nat.cast, Nat.cast_injective⟩, by simp⟩

/-- Induced embedding of `(pathGraph n).graphPower k` into `intLineGraph.graphPower k`. -/
def pathGraphFuzzToIntFuzzEmbedding (n k : ℕ) :
    (SimpleGraph.pathGraph n).graphPower k ↪g SimpleGraph.intLineGraph.graphPower k :=
  (natFuzzToIntFuzzEmbedding k).comp (pathGraphFuzzToNatFuzzEmbedding n k)

/-- Induced prefix embedding `(pathGraph m).graphPower k ↪g (pathGraph n).graphPower k`. -/
def pathGraphFuzzCastLEEmbedding {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    (SimpleGraph.pathGraph m).graphPower k ↪g (SimpleGraph.pathGraph n).graphPower k :=
  ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩, by simp [Fin.ext_iff]⟩

end KFuzzGraphs

/-! ### Polynomial `shearerPoly`, threshold `pShearerKFuzz`, and root `shearerRoot` -/

section ThresholdAndRoot

/-- Characteristic polynomial $h_k(z) = z^k (1 - z)$ for the $k$-fuzz of $\mathbb{Z}$. -/
def shearerPoly (k : ℕ) (z : ℝ) : ℝ := z ^ k * (1 - z)

theorem shearerPoly_def (k : ℕ) (z : ℝ) : shearerPoly k z = z ^ k * (1 - z) := rfl

@[simp] theorem shearerPoly_zero_left (z : ℝ) : shearerPoly 0 z = 1 - z := by simp [shearerPoly_def]

theorem shearerPoly_zero (k : ℕ) : shearerPoly k 0 = if k = 0 then 1 else 0 := by
  cases k <;> simp [shearerPoly_def]

@[simp] theorem shearerPoly_one (k : ℕ) : shearerPoly k 1 = 0 := by simp [shearerPoly_def]

/-- Evaluation at $k / (k + 1)$: $h_k(k / (k + 1)) = k^k / (k + 1)^{k + 1}$. -/
theorem shearerPoly_at_ratio (k : ℕ) :
    shearerPoly k ((k : ℝ) / (k + 1)) = (k : ℝ) ^ k / (k + 1 : ℝ) ^ (k + 1) := by
  rw [shearerPoly_def, div_pow, pow_succ]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring

/-- `shearerPoly k` is continuous on $\mathbb{R}$. -/
theorem continuous_shearerPoly (k : ℕ) : Continuous (shearerPoly k) := by
  unfold shearerPoly; fun_prop

private lemma hasDerivAt_shearerPoly_pos {k : ℕ} (hk : 0 < k) (z : ℝ) :
    HasDerivAt (shearerPoly k) (z ^ (k - 1) * ((k : ℝ) - ((k : ℝ) + 1) * z)) z := by
  convert (hasDerivAt_pow k z).mul ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)) using 1
  · ext x; simp [shearerPoly]
  · simp only [Pi.sub_apply, id_eq]
    rw [show z ^ k = z ^ (k - 1) * z by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]]; ring

/-- `shearerPoly k` is strictly antitone on $[k / (k + 1), 1]$. -/
theorem shearerPoly_strictAntiOn (k : ℕ) :
    StrictAntiOn (shearerPoly k) (Set.Icc ((k : ℝ) / (k + 1)) 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro x _ y _ _; simp only [shearerPoly_zero_left]; linarith
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_shearerPoly k).continuousOn
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_shearerPoly_pos hk x).deriv]
    exact mul_neg_of_pos_of_neg (pow_pos (lt_trans (by positivity) hx.1) _)
      (by linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hx.1])

/-- Global maximum on $[0, 1]$: $h_k(z) \le k^k / (k + 1)^{k + 1}$ for $z \in [0, 1]$. -/
theorem shearerPoly_le_max (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    shearerPoly k z ≤ (k : ℝ) ^ k / (k + 1 : ℝ) ^ (k + 1) := by
  rw [← shearerPoly_at_ratio k]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [shearerPoly_zero_left, CharP.cast_eq_zero, zero_div, sub_zero]; linarith [hz.1]
  · rcases le_total z ((k : ℝ) / (k + 1)) with hle | hge
    · refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_shearerPoly k).continuousOn
        (fun x _ ↦ (hasDerivAt_shearerPoly_pos hk x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_) ⟨hz.1, hle⟩ ⟨by positivity, le_rfl⟩ hle
      rw [interior_Icc] at hx; rw [(hasDerivAt_shearerPoly_pos hk x).deriv]
      exact mul_nonneg (pow_nonneg hx.1.le _)
        (by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hx.2])
    · exact (shearerPoly_strictAntiOn k).antitoneOn
        ⟨le_rfl, (div_le_one (by positivity)).mpr (by linarith)⟩ ⟨hge, hz.2⟩ hge

/-- Critical Shearer threshold $p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}) = 1 - k^k / (k + 1)^{k + 1}$. -/
noncomputable def pShearerKFuzz (k : ℕ) : ℝ := 1 - (k : ℝ) ^ k / ((k + 1 : ℝ) ^ (k + 1))

theorem pShearerKFuzz_def (k : ℕ) :
    pShearerKFuzz k = 1 - (k : ℝ) ^ k / ((k + 1 : ℝ) ^ (k + 1)) := rfl

@[simp] theorem one_sub_pShearerKFuzz (k : ℕ) :
    1 - pShearerKFuzz k = (k : ℝ) ^ k / ((k + 1 : ℝ) ^ (k + 1)) := by rw [pShearerKFuzz_def]; ring

@[simp] theorem pShearerKFuzz_zero : pShearerKFuzz 0 = 0 := by simp [pShearerKFuzz_def]

@[simp] theorem pShearerKFuzz_one : pShearerKFuzz 1 = 3 / 4 := by norm_num [pShearerKFuzz_def]

/-- For every $k \in \mathbb{N}$, $p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}) \in [0, 1)$. -/
theorem pShearerKFuzz_mem_Ico (k : ℕ) : 0 ≤ pShearerKFuzz k ∧ pShearerKFuzz k < 1 := by
  have hden : (0 : ℝ) < (k + 1 : ℝ) ^ (k + 1) := by positivity
  have hnum : (0 : ℝ) < (k : ℝ) ^ k := by rcases Nat.eq_zero_or_pos k with rfl | hk <;> positivity
  exact ⟨sub_nonneg.mpr ((div_le_one hden).mpr
      ((pow_le_pow_left₀ (by positivity) (by linarith : (k : ℝ) ≤ k + 1) k).trans
        (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith)))),
    sub_lt_self 1 (div_pos hnum hden)⟩

/-- `pShearerKFuzz` is strictly increasing in $k$. -/
theorem strictMono_pShearerKFuzz : StrictMono pShearerKFuzz := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_; rw [pShearerKFuzz_def, pShearerKFuzz_def]
  let z : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2)
  have hz_pos : 0 < z := by positivity
  have hz_lt1 : z < 1 := (div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr (by linarith)
  have hstep : shearerPoly (k + 1) z < shearerPoly k z := by
    have := mul_lt_mul_of_pos_right hz_lt1 (mul_pos (pow_pos hz_pos k) (sub_pos.mpr hz_lt1))
    rw [shearerPoly_def, shearerPoly_def, pow_succ']; linarith
  have hratio : ((k + 1 : ℕ) : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 2) =
      shearerPoly (k + 1) z := by
    have h := shearerPoly_at_ratio (k + 1); push_cast at h ⊢; rw [← h]; congr 1; dsimp [z]; ring
  linarith [shearerPoly_le_max k ⟨hz_pos.le, hz_lt1.le⟩]

/-- Existence of a root $z \in [k / (k + 1), 1]$ of $h_k(z) = 1 - p$ on $[p_{\mathrm{Sh}}, 1]$. -/
theorem exists_shearerPoly_eq {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    ∃ z ∈ Set.Icc ((k : ℝ) / (k + 1)) 1, shearerPoly k z = 1 - p := by
  refine intermediate_value_Icc' ((div_le_one (by positivity)).mpr (by linarith))
    (continuous_shearerPoly k).continuousOn ?_
  rw [shearerPoly_one, shearerPoly_at_ratio, ← one_sub_pShearerKFuzz]
  exact ⟨sub_nonneg.mpr hp.2, sub_le_sub_left hp.1 1⟩

/-- The unique root $\xi \in [k / (k + 1), 1]$ of $h_k(\xi) = 1 - p$ (defaulted to $1$ outside). -/
noncomputable def shearerRoot (k : ℕ) (p : ℝ) : ℝ :=
  if hp : p ∈ Set.Icc (pShearerKFuzz k) 1 then (exists_shearerPoly_eq hp).choose else 1

/-- For $p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$, `shearerRoot k p ∈ [k / (k + 1), 1]`. -/
theorem shearerRoot_mem_Icc {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    shearerRoot k p ∈ Set.Icc ((k : ℝ) / (k + 1)) 1 := by
  simp only [shearerRoot, hp, ↓reduceDIte]; exact (exists_shearerPoly_eq hp).choose_spec.1

/-- For $p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$, `shearerRoot k p ∈ [0, 1]`. -/
theorem shearerRoot_mem_unitInterval {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    shearerRoot k p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_trans (by positivity) (shearerRoot_mem_Icc hp).1, (shearerRoot_mem_Icc hp).2⟩

/-- Defining equation $h_k(\xi) = 1 - p$ of `ProbabilityTheory.shearerRoot`. -/
theorem shearerPoly_shearerRoot {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    shearerPoly k (shearerRoot k p) = 1 - p := by
  simp only [shearerRoot, hp, ↓reduceDIte]; exact (exists_shearerPoly_eq hp).choose_spec.2

/-- Uniqueness of `ProbabilityTheory.shearerRoot` on $[k / (k + 1), 1]$. -/
theorem shearerRoot_unique {k : ℕ} {p z : ℝ} (hz : z ∈ Set.Icc ((k : ℝ) / (k + 1)) 1)
    (h : shearerPoly k z = 1 - p) : z = shearerRoot k p := by
  have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hz.1, hz.2⟩
  have hle := (one_sub_pShearerKFuzz k).symm ▸ shearerPoly_le_max k hz01
  have hnn : 0 ≤ shearerPoly k z := mul_nonneg (pow_nonneg hz01.1 k) (sub_nonneg.mpr hz01.2)
  exact (shearerPoly_strictAntiOn k).injOn hz (shearerRoot_mem_Icc ⟨by linarith, by linarith⟩)
    (h.trans (shearerPoly_shearerRoot ⟨by linarith, by linarith⟩).symm)

/-- At $k = 0$ and $p \in [0, 1]$, `shearerRoot 0 p = p`. -/
theorem shearerRoot_zero {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : shearerRoot 0 p = p :=
  (shearerRoot_unique (k := 0) (p := p) (z := p) (by simpa using hp) (by simp)).symm

/-- At $p = p_{\mathrm{Sh}}(\mathbb{Z}^{(k)})$, `shearerRoot k (pShearerKFuzz k) = k / (k + 1)`. -/
theorem shearerRoot_pShearerKFuzz (k : ℕ) : shearerRoot k (pShearerKFuzz k) = (k : ℝ) / (k + 1) :=
  (shearerRoot_unique (k := k) (p := pShearerKFuzz k) (z := (k : ℝ) / (k + 1))
    ⟨le_rfl, (div_le_one (by positivity)).mpr (by linarith)⟩
    (by rw [shearerPoly_at_ratio, one_sub_pShearerKFuzz])).symm

@[simp] theorem shearerRoot_one (k : ℕ) : shearerRoot k 1 = 1 :=
  (shearerRoot_unique (k := k) (p := 1) (z := 1)
    ⟨(div_le_one (by positivity)).mpr (by linarith), le_rfl⟩ (by simp)).symm

/-- `shearerRoot k` is strictly increasing on $[p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$. -/
theorem shearerRoot_strictMono (k : ℕ) :
    StrictMonoOn (shearerRoot k) (Set.Icc (pShearerKFuzz k) 1) := fun _ hp₁ _ hp₂ _ ↦ by
  by_contra hge; push Not at hge
  have hanti := (shearerPoly_strictAntiOn k).antitoneOn
    (shearerRoot_mem_Icc hp₂) (shearerRoot_mem_Icc hp₁) hge
  rw [shearerPoly_shearerRoot hp₁, shearerPoly_shearerRoot hp₂] at hanti; linarith

/-- For every $p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$, `shearerRoot k p ≤ p`. -/
theorem shearerRoot_le_self {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    shearerRoot k p ≤ p := by
  have hξ := shearerRoot_mem_unitInterval hp
  linarith [shearerPoly_shearerRoot hp, shearerPoly_def k (shearerRoot k p),
    mul_le_mul_of_nonneg_right (pow_le_one₀ hξ.1 hξ.2 (n := k)) (sub_nonneg.mpr hξ.2)]

/-- `shearerRoot k p` is strictly positive whenever $k \ge 1$ or $p > 0$. -/
theorem shearerRoot_pos {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1)
    (hkp : 0 < k ∨ 0 < p) : 0 < shearerRoot k p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [shearerRoot_zero (by simpa using hp)]; exact hkp.resolve_left (by omega)
  · exact lt_of_lt_of_le (by positivity) (shearerRoot_mem_Icc hp).1

end ThresholdAndRoot

/-! ### Zero–one switch construction and $(k + 1)$-block factor law on $\mathbb{Z}$ -/

section ZeroOneSwitch

/-- Zero–one switch $Z_n = 1 - (1 - X_n)\prod_{i=1}^k X_{n-i}$ on $\mathbb{Z}$. -/
def zeroOneSwitch (k : ℕ) (x : ℤ → Bool) (n : ℤ) : Bool :=
  !((!x n) && decide (∀ i ∈ Finset.Icc (1 : ℕ) k, x (n - i) = true))

theorem zeroOneSwitch_def (k : ℕ) (x : ℤ → Bool) (n : ℤ) :
    zeroOneSwitch k x n = !((!x n) && decide (∀ i ∈ Finset.Icc (1 : ℕ) k, x (n - i) = true)) := rfl

@[simp] theorem zeroOneSwitch_zero (x : ℤ → Bool) : zeroOneSwitch 0 x = x := by
  ext n; simp [zeroOneSwitch_def]

theorem zeroOneSwitch_eq_false_iff (k : ℕ) (x : ℤ → Bool) (n : ℤ) :
    zeroOneSwitch k x n = false ↔ x n = false ∧ ∀ i ∈ Finset.Icc (1 : ℕ) k, x (n - i) = true := by
  simp [zeroOneSwitch_def]

private def zeroOneSwitchWindow (k : ℕ) (w : Fin (k + 1) → Bool) : Bool :=
  !((!w 0) && decide (∀ i : Fin (k + 1), i ≠ 0 → w i = true))

private lemma zeroOneSwitch_eq_backwardBlockFactorMap (k : ℕ) :
    zeroOneSwitch k = backwardBlockFactorMap k (zeroOneSwitchWindow k) := by
  ext x n
  simp only [zeroOneSwitch_def, backwardBlockFactorMap_apply, zeroOneSwitchWindow,
    Fin.val_zero, Nat.cast_zero, sub_zero]
  congr 2; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Finset.mem_Icc]
  exact ⟨fun h i hi ↦ h i.1 ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi), Nat.lt_succ_iff.mp i.2⟩,
    fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi.2⟩ (by simp [Fin.ext_iff]; omega)⟩

/-- `ProbabilityTheory.zeroOneSwitch k` is measurable on $\mathbb{Z} \to \mathrm{Bool}$. -/
theorem measurable_zeroOneSwitch (k : ℕ) : Measurable (zeroOneSwitch k) :=
  zeroOneSwitch_eq_backwardBlockFactorMap k ▸
    measurable_backwardBlockFactorMap (measurable_of_countable _)

/-- Pushing `bernoulliHomMeasure ℤ` at `shearerRoot k p` via `zeroOneSwitch k` is Shearer. -/
theorem isShearerMeasure_map_zeroOneSwitch (k : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    IsShearerMeasure (SimpleGraph.intLineGraph.graphPower k) p
      ((bernoulliHomMeasure ℤ ⟨shearerRoot k p, shearerRoot_mem_unitInterval hp⟩).map
        (zeroOneSwitch k)) := by
  let ξI : unitInterval := ⟨shearerRoot k p, shearerRoot_mem_unitInterval hp⟩
  have hbf : IsIntBlockFactorLaw (k + 1) ((bernoulliHomMeasure ℤ ξI).map (zeroOneSwitch k)) :=
    zeroOneSwitch_eq_backwardBlockFactorMap k ▸
      isIntBlockFactorLaw_of_backwardBlockFactorMap_bernoulliHomMeasure ξI
        (measurable_of_countable _)
  have _ : IsProbabilityMeasure ((bernoulliHomMeasure ℤ ξI).map (zeroOneSwitch k)) :=
    hbf.isProbabilityMeasure
  refine ⟨⟨(pShearerKFuzz_mem_Ico k).1.trans hp.1, hp.2⟩, hbf.isProbabilityMeasure,
    isKIndependent_iff_isStrongDependencyGraph.mp hbf.isKIndependent_succ, fun n ↦
      measureReal_eval_true_of_false ?_, fun u v hadj ↦ ?_⟩
  · let T : Finset ℤ := (Finset.Icc (1 : ℕ) k).image fun i : ℕ ↦ n - (i : ℤ)
    rw [measureReal_def, Measure.map_apply (measurable_zeroOneSwitch k)
      (measurableSet_eval_bool n false),
      show zeroOneSwitch k ⁻¹' {σ : ℤ → Bool | σ n = false} =
        {x : ℤ → Bool | x n = false ∧ ∀ m ∈ T, x m = true} by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, zeroOneSwitch_eq_false_iff, T,
          Finset.mem_image]
        exact and_congr_right fun _ ↦
          ⟨fun h _ ⟨i, hi, e⟩ ↦ e ▸ h i hi, fun h i hi ↦ h (n - i) ⟨i, hi, rfl⟩⟩,
      ← measureReal_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_false_and_true _ (by
        simp only [T, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]; intro i hi; omega),
      Finset.prod_const, show T.card = k by
        rw [Finset.card_image_of_injective _ (fun (a b : ℕ) h ↦ by omega), Nat.card_Icc]; omega]
    dsimp only [ξI]; rw [mul_comm, ← shearerPoly_def, shearerPoly_shearerRoot hp]
  · rw [Measure.map_apply (measurable_zeroOneSwitch k) (measurableSet_pair_false_bool u v),
      show zeroOneSwitch k ⁻¹' {σ : ℤ → Bool | σ u = false ∧ σ v = false} = ∅ from by
        have hc : ∀ (x : ℤ → Bool) (a b : ℤ), a < b → (b - a).natAbs ≤ k → x a = false →
            (∀ i ∈ Finset.Icc (1 : ℕ) k, x (b - i) = true) → False := fun x a b _ _ ha0 hbi ↦
          Bool.false_ne_true (ha0.symm.trans (by
            have htr := hbi (b - a).natAbs (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            rwa [show b - ((b - a).natAbs : ℤ) = a by omega] at htr))
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, zeroOneSwitch_eq_false_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rw [adj_graphPower_intLineGraph_iff] at hadj; rintro ⟨hu0, hui⟩ hv0 hvi
        exact (lt_or_gt_of_ne hadj.1).elim (fun h ↦ hc x u v h (by omega) hu0 hvi)
          fun h ↦ hc x v u h (by omega) hv0 hui,
      measure_empty]

/-- `shearerMeasure` on $\mathbb{Z}^{(k)}$ is the `zeroOneSwitch k` pushforward of Bernoulli. -/
theorem map_zeroOneSwitch_bernoulliHomMeasure_eq_shearerMeasure (k : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    (bernoulliHomMeasure ℤ ⟨shearerRoot k p, shearerRoot_mem_unitInterval hp⟩).map
        (zeroOneSwitch k) =
      shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p :=
  (isShearerMeasure_map_zeroOneSwitch k hp).eq_shearerMeasure

/-- `shearerMeasure` on the $k$-fuzz of $\mathbb{Z}$ is a $(k + 1)$-block factor law. -/
theorem isIntBlockFactorLaw_shearerMeasure_intLineGraph (k : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    IsIntBlockFactorLaw (k + 1) (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p) := by
  rw [← map_zeroOneSwitch_bernoulliHomMeasure_eq_shearerMeasure k hp,
    zeroOneSwitch_eq_backwardBlockFactorMap]
  exact isIntBlockFactorLaw_of_backwardBlockFactorMap_bernoulliHomMeasure _
    (measurable_of_countable _)

/-- `shearerMeasure` on the $k$-fuzz of $\mathbb{Z}$ is stationary under integer shifts. -/
theorem isStationaryIntLaw_shearerMeasure_intLineGraph (k : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    IsStationaryIntLaw (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p) :=
  (isIntBlockFactorLaw_shearerMeasure_intLineGraph k hp).isStationaryIntLaw

/-- Projecting `shearerMeasure` on $\mathbb{Z}^{(k)}$ to $\mathbb{N}$ gives $\mathbb{N}^{(k)}$. -/
theorem map_natCast_shearerMeasure_intLineGraph (k : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p).map (fun x (n : ℕ) ↦ x n) =
      shearerMeasure (SimpleGraph.natLineGraph.graphPower k) p :=
  map_embedding_shearerMeasure (natFuzzToIntFuzzEmbedding k)
    ⟨(isShearerMeasure_map_zeroOneSwitch k hp).shearerThreshold_le, hp.2⟩

end ZeroOneSwitch

/-! ### Path recurrence, ratio monotonicity, and critical thresholds -/

section PathRecurrenceAndThresholds

theorem shearerFunction_pathGraph_fuzz_zero (k : ℕ) (p : ℝ) :
    shearerFunction ((SimpleGraph.pathGraph 0).graphPower k) Finset.univ p = 1 := by
  rw [Finset.eq_empty_of_isEmpty Finset.univ, shearerFunction_empty]

/-- Linear recurrence $\Xi_{[n+1]_{(k)}}(p) = \Xi_{[n]_{(k)}}(p) - (1-p)\,\Xi_{[n-k]_{(k)}}(p)$. -/
theorem shearerFunction_pathGraph_fuzz_succ (k n : ℕ) (p : ℝ) :
    shearerFunction ((SimpleGraph.pathGraph (n + 1)).graphPower k) Finset.univ p =
      shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p -
        (1 - p) * shearerFunction ((SimpleGraph.pathGraph (n - k)).graphPower k) Finset.univ p := by
  classical
  let e1 := pathGraphFuzzCastLEEmbedding (Nat.le_succ n) k
  let e2 := pathGraphFuzzCastLEEmbedding (show n - k ≤ n + 1 by omega) k
  let W := Finset.univ.map e1.toEmbedding
  have hmem : ∀ {m : ℕ} (hm : m ≤ n + 1) (x : Fin (n + 1)),
      x ∈ Finset.univ.map (pathGraphFuzzCastLEEmbedding hm k).toEmbedding ↔ x.1 < m := fun hm x ↦
    ⟨fun h ↦ by rcases Finset.mem_map.mp h with ⟨i, _, rfl⟩; exact i.2,
      fun hx ↦ Finset.mem_map.mpr ⟨⟨x.1, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩⟩
  rw [show (Finset.univ : Finset (Fin (n + 1))) = insert (Fin.last n) W by
      ext x; simp only [W, e1, Finset.mem_univ, Finset.mem_insert, hmem, Fin.ext_iff,
        Fin.val_last, true_iff]; omega,
    shearerFunction_insert_of_notMem _ (by simp only [W, e1, hmem, Fin.val_last, lt_self_iff_false,
      not_false_eq_true]) p,
    show W.filter (fun w ↦ ¬ ((SimpleGraph.pathGraph (n + 1)).graphPower k).Adj (Fin.last n) w) =
        Finset.univ.map e2.toEmbedding by
      ext x; simp only [W, e1, e2, Finset.mem_filter, hmem, adj_graphPower_pathGraph_iff, ne_eq,
        Fin.ext_iff, Fin.val_last, not_and, not_le]; omega,
    shearerFunction_map_embedding e1 Finset.univ p, shearerFunction_map_embedding e2 Finset.univ p]

/-- Closed-form formula $\Xi_{[n]_{(k)}}(p) = 1 - n (1 - p)$ for $n \le k + 1$. -/
theorem shearerFunction_pathGraph_fuzz_of_le {k n : ℕ} (hnk : n ≤ k + 1) (p : ℝ) :
    shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p =
      1 - (n : ℝ) * (1 - p) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [shearerFunction_pathGraph_fuzz_succ k m p, ih (by omega), show m - k = 0 by omega,
      shearerFunction_pathGraph_fuzz_zero]; push_cast; ring

/-- Strict decrease of consecutive ratios $\beta_n = b_{n+1}/b_n$ for $k \ge 1$ and $p < 1$. -/
theorem shearerFunction_pathGraph_fuzz_ratio_strictAnti {k N : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp1 : p < 1)
    (hpos : ∀ m ≤ N, 0 < shearerFunction ((SimpleGraph.pathGraph m).graphPower k) Finset.univ p) :
    ∀ n : ℕ, n + 2 ≤ N →
      shearerFunction ((SimpleGraph.pathGraph (n + 2)).graphPower k) Finset.univ p /
          shearerFunction ((SimpleGraph.pathGraph (n + 1)).graphPower k) Finset.univ p <
        shearerFunction ((SimpleGraph.pathGraph (n + 1)).graphPower k) Finset.univ p /
          shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p := by
  let b (m : ℕ) : ℝ := shearerFunction ((SimpleGraph.pathGraph m).graphPower k) Finset.univ p
  let β (m : ℕ) : ℝ := b (m + 1) / b m
  have hβ_eq : ∀ m, m + 1 ≤ N → β m = 1 - (1 - p) * (b (m - k) / b m) := fun m hm ↦ by
    dsimp only [β]
    rw [show b (m + 1) = b m - (1 - p) * b (m - k) from shearerFunction_pathGraph_fuzz_succ k m p,
      sub_div, div_self (hpos m (by omega)).ne', mul_div_assoc]
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hb0 : 0 < b n := hpos n (by omega); have hb1 : 0 < b (n + 1) := hpos (n + 1) (by omega)
    by_cases hnk : n < k
    · change b (n + 2) / b (n + 1) < b (n + 1) / b n
      rw [div_lt_div_iff₀ hb1 hb0]; dsimp only [b]
      rw [shearerFunction_pathGraph_fuzz_of_le (by omega),
        shearerFunction_pathGraph_fuzz_of_le (by omega),
        shearerFunction_pathGraph_fuzz_of_le (by omega)]
      push_cast; nlinarith [sq_pos_of_pos (sub_pos.mpr hp1)]
    · have hdec : ∀ a c : ℕ, a < c → c ≤ n → β c < β a := fun a c hac hcn ↦ by
        induction c with
        | zero => omega
        | succ c ihc =>
          have hs : β (c + 1) < β c := ih c (by omega) (by omega)
          exact (Nat.lt_succ_iff_lt_or_eq.mp hac).elim (hs.trans <| ihc · (by omega)) (· ▸ hs)
      have hlt_β := (div_lt_div_iff₀ hb0 (hpos (n - k) (by omega))).mp
        (hdec (n - k) n (by omega) le_rfl)
      have hratio_lt : b (n - k) / b n < b (n + 1 - k) / b (n + 1) := by
        rw [show n + 1 - k = n - k + 1 by omega, div_lt_div_iff₀ hb0 hb1]; linarith
      change β (n + 1) < β n
      rw [hβ_eq n (by omega), hβ_eq (n + 1) (by omega)]; nlinarith [sub_pos.mpr hp1]

/-- Positivity of $\Xi_{[n]_{(k)}}(p)$ for all $n \in \mathbb{N}$ forces $p_{\mathrm{Sh}} \le p$. -/
theorem pShearerKFuzz_le_of_forall_shearerFunction_pathGraph_fuzz_pos {k : ℕ} {p : ℝ}
    (hpos : ∀ n : ℕ, 0 < shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p) :
    pShearerKFuzz k ≤ p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 := hpos 1; rw [shearerFunction_pathGraph_fuzz_of_le (by omega)] at h1
    rw [pShearerKFuzz_zero]; push_cast at h1; linarith
  rcases le_or_gt 1 p with hp1 | hp1; · exact (pShearerKFuzz_mem_Ico k).2.le.trans hp1
  let b (m : ℕ) : ℝ := shearerFunction ((SimpleGraph.pathGraph m).graphPower k) Finset.univ p
  let β (m : ℕ) : ℝ := b (m + 1) / b m
  have hβ : ∀ n, 0 < β n := fun n ↦ div_pos (hpos (n + 1)) (hpos n)
  have hbdd : BddBelow (Set.range β) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hβ n).le⟩
  let L : ℝ := ⨅ n, β n
  have hlim : Filter.Tendsto β Filter.atTop (nhds L) := tendsto_atTop_ciInf
    (strictAnti_nat_of_succ_lt fun n ↦ shearerFunction_pathGraph_fuzz_ratio_strictAnti hk hp1
      (fun m _ ↦ hpos m) n le_rfl).antitone hbdd
  have hL1 : L ≤ 1 := (ciInf_le hbdd 0).trans (by
    dsimp only [β, b]; rw [shearerFunction_pathGraph_fuzz_zero,
      shearerFunction_pathGraph_fuzz_of_le (by omega)]; push_cast; linarith)
  have hprod_div : ∀ m j : ℕ, b (m + j) / b m = ∏ i ∈ Finset.range j, β (m + i) := fun m j ↦ by
    rw [← prod_Ico_div_succ (Nat.le_add_right m j) fun t _ _ ↦ (hpos t).ne',
      Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  have hid : ∀ m : ℕ, 1 - p = (∏ i ∈ Finset.range k, β (m + i)) * (1 - β (m + k)) := fun m ↦ by
    have hdiv : b (m + k + 1) / b m = b (m + k) / b m - (1 - p) := by
      rw [show b (m + k + 1) = b (m + k) - (1 - p) * b m by
        dsimp only [b]; rw [shearerFunction_pathGraph_fuzz_succ, Nat.add_sub_cancel],
        sub_div, mul_div_cancel_right₀ _ (hpos m).ne']
    rw [show m + k + 1 = m + (k + 1) by omega, hprod_div m (k + 1), Finset.prod_range_succ,
      hprod_div m k] at hdiv; linarith
  have hprod_lim : ∀ j : ℕ, Filter.Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.range j, β (m + i))
      Filter.atTop (nhds (L ^ j)) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      simp_rw [Finset.prod_range_succ, pow_succ]
      exact ih.mul (hlim.comp (Filter.tendsto_add_atTop_nat j))
  have heq : 1 - p = shearerPoly k L := tendsto_nhds_unique (show Filter.Tendsto
      (fun m : ℕ ↦ (∏ i ∈ Finset.range k, β (m + i)) * (1 - β (m + k)))
      Filter.atTop (nhds (1 - p)) by simp_rw [← hid]; exact tendsto_const_nhds)
    ((hprod_lim k).mul (tendsto_const_nhds.sub (hlim.comp (Filter.tendsto_add_atTop_nat k))))
  linarith [one_sub_pShearerKFuzz k ▸ shearerPoly_le_max k ⟨le_ciInf fun n ↦ (hβ n).le, hL1⟩]

/-- For $p < p_{\mathrm{Sh}}(\mathbb{Z}^{(k)})$, $\Xi_{[n]_{(k)}}(p) \le 0$ for some $n$. -/
theorem exists_shearerFunction_pathGraph_fuzz_nonpos_of_lt_pShearerKFuzz {k : ℕ} {p : ℝ}
    (hp : p < pShearerKFuzz k) :
    ∃ n : ℕ, shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p ≤ 0 := by
  by_contra h; push Not at h
  exact not_le_of_gt hp (pShearerKFuzz_le_of_forall_shearerFunction_pathGraph_fuzz_pos h)

/-- Critical Shearer threshold of $\mathbb{N}^{(k)}$: $p_{\mathrm{Sh}}(\mathbb{N}^{(k)}) = p_k$. -/
theorem shearerThreshold_graphPower_natLineGraph (k : ℕ) :
    shearerThreshold (SimpleGraph.natLineGraph.graphPower k) = pShearerKFuzz k := by
  refine le_antisymm ((shearerThreshold_mono_embedding (natFuzzToIntFuzzEmbedding k)).trans
    (isShearerMeasure_map_zeroOneSwitch k
      ⟨le_rfl, (pShearerKFuzz_mem_Ico k).2.le⟩).shearerThreshold_le) ?_
  by_contra hlt; push Not at hlt
  let p : ℝ := (shearerThreshold (SimpleGraph.natLineGraph.graphPower k) + pShearerKFuzz k) / 2
  exact not_le_of_gt (show p < pShearerKFuzz k by dsimp [p]; linarith)
    (pShearerKFuzz_le_of_forall_shearerFunction_pathGraph_fuzz_pos fun n ↦ by
      rw [← shearerFunction_map_embedding (pathGraphFuzzToNatFuzzEmbedding n k) Finset.univ p]
      exact shearerFunction_pos_of_shearerThreshold_lt _ (by dsimp [p]; linarith)
        (le_trans (by dsimp [p]; linarith) (pShearerKFuzz_mem_Ico k).2.le) _)

/-- Critical Shearer threshold of $\mathbb{Z}^{(k)}$: $p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}) = p_k$. -/
theorem shearerThreshold_graphPower_intLineGraph (k : ℕ) :
    shearerThreshold (SimpleGraph.intLineGraph.graphPower k) = pShearerKFuzz k :=
  le_antisymm (isShearerMeasure_map_zeroOneSwitch k
      ⟨le_rfl, (pShearerKFuzz_mem_Ico k).2.le⟩).shearerThreshold_le
    ((shearerThreshold_graphPower_natLineGraph k).symm.trans_le
      (shearerThreshold_mono_embedding (natFuzzToIntFuzzEmbedding k)))

/-- The finite path-$k$-fuzz thresholds converge to $p_{\mathrm{Sh}}(\mathbb{Z}^{(k)})$. -/
theorem tendsto_shearerFinThreshold_graphPower_pathGraph (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ shearerFinThreshold ((SimpleGraph.pathGraph N).graphPower k))
      Filter.atTop (nhds (pShearerKFuzz k)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨W, hW⟩ := exists_finset_shearerThreshold_lt (show pShearerKFuzz k - ε <
    shearerThreshold (SimpleGraph.natLineGraph.graphPower k) by
      rw [shearerThreshold_graphPower_natLineGraph k]; linarith)
  let e : (SimpleGraph.natLineGraph.graphPower k).induce (W : Set ℕ) ↪g
      (SimpleGraph.pathGraph (W.sup id + 1)).graphPower k :=
    ⟨⟨fun x ↦ ⟨x.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) x.2)⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩, fun {_ _} ↦ by
        simp only [SimpleGraph.induce_adj, adj_graphPower_pathGraph_iff,
          adj_graphPower_natLineGraph_iff, ne_eq, Fin.ext_iff]; rfl⟩
  refine ⟨W.sup id + 1, fun N hN ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  have hge := (shearerFinThreshold_mono_embedding e).trans
    (shearerFinThreshold_mono_embedding (pathGraphFuzzCastLEEmbedding hN k))
  have hle := shearerThreshold_graphPower_natLineGraph k ▸
    shearerThreshold_eq_shearerFinThreshold (SimpleGraph.natLineGraph.graphPower k) ▸
    shearerFinThreshold_mono_embedding (pathGraphFuzzToNatFuzzEmbedding N k)
  exact ⟨by linarith, by linarith⟩

/-- For $k \ge 1$ and $N \in \mathbb{N}$, $p_{\mathrm{Sh}}([N]_{(k)}) < p_k$. -/
theorem shearerFinThreshold_graphPower_pathGraph_lt_pShearerKFuzz {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    shearerFinThreshold ((SimpleGraph.pathGraph N).graphPower k) < pShearerKFuzz k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [shearerFinThreshold_eq_sSup_univ, show {p ∈ Set.Icc (0 : ℝ) 1 |
        shearerFunction ((SimpleGraph.pathGraph 0).graphPower k) Finset.univ p ≤ 0} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun p ⟨_, hp⟩ ↦ by simp at hp; linarith,
      Real.sSup_empty, ← pShearerKFuzz_zero]; exact strictMono_pShearerKFuzz hk
  refine lt_of_le_of_ne (shearerThreshold_graphPower_intLineGraph k ▸
    shearerThreshold_eq_shearerFinThreshold (SimpleGraph.intLineGraph.graphPower k) ▸
    shearerFinThreshold_mono_embedding (pathGraphFuzzToIntFuzzEmbedding N k)) fun heq ↦ ?_
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hzero : shearerFunction ((SimpleGraph.pathGraph N).graphPower k) Finset.univ
      (pShearerKFuzz k) = 0 := heq ▸ shearerFunction_univ_shearerFinThreshold_eq_zero _
  have hp : _ ∈ Set.Icc (pShearerKFuzz k) 1 := ⟨le_rfl, (pShearerKFuzz_mem_Ico k).2.le⟩
  let W : Finset ℤ := Finset.univ.map (pathGraphFuzzToIntFuzzEmbedding N k).toEmbedding
  have hge : (shearerRoot k (pShearerKFuzz k)) ^ N ≤
      shearerFunction ((SimpleGraph.pathGraph N).graphPower k) Finset.univ (pShearerKFuzz k) := by
    rw [← shearerFunction_map_embedding (pathGraphFuzzToIntFuzzEmbedding N k) Finset.univ _,
      ← (isShearerMeasure_map_zeroOneSwitch k hp).measureReal_allTrue_eq_shearerFunction W,
      measureReal_def, Measure.map_apply (measurable_zeroOneSwitch k) (by
        rw [show {σ : ℤ → Bool | ∀ v ∈ W, σ v = true} =
          ⋂ v ∈ W, (fun σ : ℤ → Bool ↦ σ v) ⁻¹' ({true} : Set Bool) by ext σ; simp]
        exact Finset.measurableSet_biInter W fun v _ ↦ measurableSet_eval_bool v true),
      ← measureReal_def]
    refine le_trans (le_of_eq ?_) (measureReal_mono (s₁ := {x : ℤ → Bool | ∀ v ∈ W, x v = true})
      fun x hx v hv ↦ by simp [zeroOneSwitch_def, hx v hv])
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_inter]; simp [W]
  linarith [pow_pos (shearerRoot_pos hp (Or.inl hk)) N]

private lemma shearerFunction_pathGraph_fuzz_nonneg_and_anti {k N : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (shearerFinThreshold ((SimpleGraph.pathGraph N).graphPower k)) 1) :
    (∀ j ≤ N, 0 ≤ shearerFunction ((SimpleGraph.pathGraph j).graphPower k) Finset.univ p) ∧
    ∀ j, j + 1 ≤ N →
      shearerFunction ((SimpleGraph.pathGraph (j + 1)).graphPower k) Finset.univ p ≤
        shearerFunction ((SimpleGraph.pathGraph j).graphPower k) Finset.univ p :=
  ⟨fun j hj ↦ shearerFunction_map_embedding (pathGraphFuzzCastLEEmbedding hj k) Finset.univ p ▸
      shearerFunction_nonneg_of_shearerFinThreshold_le _ hp.1 hp.2 _,
    fun j hj ↦ by
      rw [← shearerFunction_map_embedding (pathGraphFuzzCastLEEmbedding (Nat.le_of_succ_le hj) k)
          Finset.univ p,
        ← shearerFunction_map_embedding (pathGraphFuzzCastLEEmbedding hj k) Finset.univ p]
      exact shearerFunction_anti_subset _ hp.2
        (fun U _ ↦ shearerFunction_nonneg_of_shearerFinThreshold_le _ hp.1 hp.2 U)
        (fun x hx ↦ by rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
                       exact Finset.mem_map.mpr ⟨⟨a.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (Finset.subset_univ _)⟩

/-- For $k \ge 1$ and $p \ge p_{\mathrm{Sh}}([N]_{(k)})$, $\Xi_{[m]_{(k)}}(p) > 0$ for $m < N$. -/
theorem shearerFunction_pathGraph_fuzz_pos_of_lt {k N : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerFinThreshold ((SimpleGraph.pathGraph N).graphPower k)) 1)
    {m : ℕ} (hm : m < N) :
    0 < shearerFunction ((SimpleGraph.pathGraph m).graphPower k) Finset.univ p := by
  rcases eq_or_lt_of_le hp.2 with rfl | hp1; · simp
  obtain ⟨hnn, hanti⟩ := shearerFunction_pathGraph_fuzz_nonneg_and_anti hp
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0; · simp
    refine lt_of_le_of_ne (hnn m hm.le) (Ne.symm fun hz ↦ ?_)
    have hz1 := le_antisymm ((hanti m hm).trans hz.le) (hnn (m + 1) hm)
    have hstep := shearerFunction_pathGraph_fuzz_succ k m p; rw [hz, hz1] at hstep
    have : shearerFunction ((SimpleGraph.pathGraph (m - k)).graphPower k) Finset.univ p = 0 :=
      by nlinarith [sub_pos.mpr hp1]
    linarith [ih (m - k) (by omega) (by omega)]

end PathRecurrenceAndThresholds

/-! ### Finite inhomogeneous factor and $(k + 1)$-factor representability boundary -/

section FiniteInhomogeneousFactorAndRepresentability

/-- Truncated zero–one switch on `Fin N → Bool`. -/
def finZeroOneSwitch (k N : ℕ) (x : Fin N → Bool) (j : Fin N) : Bool :=
  !((!x j) && decide (∀ i ∈ Finset.Icc (1 : ℕ) k, ∀ h : i ≤ j.1, x ⟨j.1 - i, by omega⟩ = true))

theorem finZeroOneSwitch_def (k N : ℕ) (x : Fin N → Bool) (j : Fin N) :
    finZeroOneSwitch k N x j = !((!x j) &&
      decide (∀ i ∈ Finset.Icc (1 : ℕ) k, ∀ h : i ≤ j.1, x ⟨j.1 - i, by omega⟩ = true)) := rfl

theorem finZeroOneSwitch_eq_false_iff (k N : ℕ) (x : Fin N → Bool) (j : Fin N) :
    finZeroOneSwitch k N x j = false ↔
      x j = false ∧ ∀ i ∈ Finset.Icc (1 : ℕ) k, (h : i ≤ j.1) → x ⟨j.1 - i, by omega⟩ = true := by
  simp [finZeroOneSwitch_def]

/-- `ProbabilityTheory.finZeroOneSwitch k N` is measurable on `Fin N → Bool`. -/
theorem measurable_finZeroOneSwitch (k N : ℕ) : Measurable (finZeroOneSwitch k N) :=
  measurable_of_countable _

/-- Inhomogeneous Bernoulli parameter profile $\beta_j = b_{j + 1} / b_j \in [0, 1]$ on `Fin N`. -/
noncomputable def pathFuzzRatioParam (k N : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerFinThreshold ((SimpleGraph.pathGraph N).graphPower k)) 1)
    (j : Fin N) : unitInterval :=
  let b (m : ℕ) : ℝ := shearerFunction ((SimpleGraph.pathGraph m).graphPower k) Finset.univ p
  ⟨if b j.1 = 0 then 0 else b (j.1 + 1) / b j.1, by
    obtain ⟨hnn, hanti⟩ := shearerFunction_pathGraph_fuzz_nonneg_and_anti hp
    split_ifs with h0; · exact ⟨le_rfl, zero_le_one⟩
    have hpos : 0 < b j.1 := lt_of_le_of_ne (hnn j.1 j.2.le) (Ne.symm h0)
    exact ⟨div_nonneg (hnn (j.1 + 1) j.2) hpos.le, (div_le_one hpos).mpr (hanti j.1 j.2)⟩⟩

private lemma isStrongDependencyGraph_map_bool {V Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {G : SimpleGraph V} {ν : Measure Ω} {φ : Ω → Ω'} (hφ : Measurable φ)
    {X : V → Ω' → Bool} (hX : ∀ v, Measurable (X v))
    (h : IsStrongDependencyGraph G (fun v ↦ X v ∘ φ) ν) :
    IsStrongDependencyGraph G X (ν.map φ) :=
  isStrongDependencyGraph_iff.mpr ⟨hX, fun A B hAB hadj ↦
    indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ by
      have hf : ∀ U : Finset V, Measurable (fun ω' (a : U) ↦ X a.1 ω') := fun _ ↦
        Measurable.of_eval fun a ↦ hX a.1
      rw [Measure.map_apply hφ ((hf A hs).inter (hf B ht)), Measure.map_apply hφ (hf A hs),
        Measure.map_apply hφ (hf B ht), Set.preimage_inter]
      exact (h.indepFun_finset hAB hadj).measure_inter_preimage_eq_mul s t hs ht⟩

/-- **Finite inhomogeneous factor**: pushing `bernoulliProdMeasure (pathFuzzRatioParam k N hp)`
along `finZeroOneSwitch k N` yields `shearerFinMeasure ((pathGraph N).graphPower k) p`. -/
theorem map_finZeroOneSwitch_bernoulliProdMeasure_eq_shearerFinMeasure (k N : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerFinThreshold ((SimpleGraph.pathGraph N).graphPower k)) 1) :
    (bernoulliProdMeasure (pathFuzzRatioParam k N hp)).map (finZeroOneSwitch k N) =
      shearerFinMeasure ((SimpleGraph.pathGraph N).graphPower k) p := by
  let βI := pathFuzzRatioParam k N hp
  have hprob : IsProbabilityMeasure ((bernoulliProdMeasure βI).map (finZeroOneSwitch k N)) :=
    isProbabilityMeasure_map_of_measurable (measurable_finZeroOneSwitch k N)
  have hdep : IsStrongDependencyGraph ((SimpleGraph.pathGraph N).graphPower k) (fun v σ ↦ σ v)
      ((bernoulliProdMeasure βI).map (finZeroOneSwitch k N)) := by
    refine isStrongDependencyGraph_map_bool (measurable_finZeroOneSwitch k N) measurable_pi_apply ?_
    let S (j : Fin N) : Finset (Fin N) := Finset.univ.filter fun r ↦ r.1 ≤ j.1 ∧ j.1 - r.1 ≤ k
    let φ (j : Fin N) (g : S j → Bool) : Bool :=
      !((!g ⟨j, by simp [S]⟩) && decide (∀ i, ∀ hi : i ∈ Finset.Icc (1 : ℕ) k, ∀ h : i ≤ j.1,
        g ⟨⟨j.1 - i, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := Finset.mem_Icc.mp hi; dsimp; omega⟩⟩ = true))
    refine isStrongDependencyGraph_blockFactor measurable_pi_apply
      (iIndepFun_eval_bernoulliProdMeasure βI) S φ (fun _ ↦ measurable_of_countable _)
      (fun j x ↦ by simp [finZeroOneSwitch_def, φ]) ((SimpleGraph.pathGraph N).graphPower k)
      fun u v huv hov ↦ ?_
    rcases Finset.not_disjoint_iff.mp hov with ⟨r, hru, hrv⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hru hrv
    exact adj_graphPower_pathGraph_iff.mpr ⟨huv, by omega⟩
  refine IsShearerMeasure.eq_shearerFinMeasure (G := (SimpleGraph.pathGraph N).graphPower k)
    (p := p) ⟨⟨(shearerFinThreshold_nonneg _).trans hp.1, hp.2⟩, hprob, hdep,
      fun j ↦ measureReal_eval_true_of_false ?_, fun u v hadj ↦ ?_⟩
  · rw [measureReal_def, Measure.map_apply (measurable_finZeroOneSwitch k N)
      (measurableSet_eval_bool j false), ← measureReal_def]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show finZeroOneSwitch 0 N ⁻¹' {σ : Fin N → Bool | σ j = false} =
          {x : Fin N → Bool | x j = false} by ext x; simp [finZeroOneSwitch_eq_false_iff],
        bernoulliProdMeasure_real_eval_false]
      simp only [pathFuzzRatioParam, SimpleGraph.graphPower_zero, shearerFunction_bot,
        Finset.card_univ, Fintype.card_fin]
      by_cases hp0 : p = 0
      · subst hp0; rcases Nat.eq_zero_or_pos j.1 with hj0 | hj0 <;> simp [hj0, zero_pow]
      have hne : p ^ j.1 ≠ 0 := pow_ne_zero j.1 hp0
      simp only [hne, ↓reduceIte, pow_succ]; field_simp [hne]
    · let m : ℕ := j.1 - k
      let T : Finset (Fin N) := Finset.univ.filter fun r : Fin N ↦ m ≤ r.1 ∧ r.1 < j.1
      let b (t : ℕ) : ℝ := shearerFunction ((SimpleGraph.pathGraph t).graphPower k) Finset.univ p
      have hbne : ∀ t < N, b t ≠ 0 := fun t ht ↦
        (shearerFunction_pathGraph_fuzz_pos_of_lt hk hp ht).ne'
      have hβ_val : ∀ r : Fin N, (βI r : ℝ) = b (r.1 + 1) / b r.1 := fun r ↦ by
        change (if b r.1 = 0 then 0 else b (r.1 + 1) / b r.1) = _; simp [hbne r.1 r.2]
      rw [show finZeroOneSwitch k N ⁻¹' {σ : Fin N → Bool | σ j = false} =
          {x : Fin N → Bool | x j = false ∧ ∀ r ∈ T, x r = true} by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, finZeroOneSwitch_eq_false_iff, T,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ ↦ ⟨fun h r ⟨_, _⟩ ↦ ?_, fun h i hi hij ↦ by
          rw [Finset.mem_Icc] at hi
          exact h ⟨j.1 - i, by omega⟩ ⟨by dsimp [m]; omega, by simp; omega⟩⟩
        convert h (j.1 - r.1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) using 2
        exact Fin.ext (show r.1 = j.1 - (j.1 - r.1) by omega),
        bernoulliProdMeasure_real_false_and_true βI (by simp [T]), hβ_val j,
        show (∏ r ∈ T, (βI r : ℝ)) = b j.1 / b m by
          rw [Finset.prod_nbij (g := fun t ↦ b (t + 1) / b t) Fin.val
            (fun r hr ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2)
            (fun _ _ _ _ h ↦ Fin.ext h) (fun t ht ↦ by
              rw [Finset.mem_coe, Finset.mem_Ico] at ht
              exact ⟨⟨t, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ht⟩), rfl⟩) (fun r _ ↦ hβ_val r)]
          exact prod_Ico_div_succ (by omega) fun t _ ht ↦ hbne t (by omega),
        show b (j.1 + 1) = b j.1 - (1 - p) * b m from shearerFunction_pathGraph_fuzz_succ k j.1 p]
      field_simp [hbne m (by omega), hbne j.1 j.2]; ring
  · rw [Measure.map_apply (measurable_finZeroOneSwitch k N) (measurableSet_pair_false_bool u v),
      show finZeroOneSwitch k N ⁻¹' {σ : Fin N → Bool | σ u = false ∧ σ v = false} = ∅ from by
        have hc : ∀ (x : Fin N → Bool) (a b : Fin N), a.1 < b.1 → b.1 - a.1 ≤ k → x a = false →
            (∀ i ∈ Finset.Icc (1 : ℕ) k, (h : i ≤ b.1) → x ⟨b.1 - i, by omega⟩ = true) → False :=
          fun x a b _ _ ha0 hbi ↦ Bool.false_ne_true (ha0.symm.trans (by
            convert hbi (b.1 - a.1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) using 2
            exact Fin.ext (show a.1 = b.1 - (b.1 - a.1) by omega)))
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, finZeroOneSwitch_eq_false_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rw [adj_graphPower_pathGraph_iff] at hadj; rintro ⟨hu0, hui⟩ hv0 hvi
        exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.1)).elim
          (fun h ↦ hc x u v h (by omega) hu0 hvi) fun h ↦ hc x v u h (by omega) hv0 hui,
      measure_empty]

/-- **Errata counterexample ($1 \le n \le k$)**: on `[pShearerKFuzz (n - 1), pShearerKFuzz k)`,
`shearerFinMeasure ((pathGraph n).graphPower k) p` is a marginal of a $(k+1)$-block factor law. -/
theorem exists_isIntBlockFactorLaw_map_eq_shearerFinMeasure_of_le {k n : ℕ} (hn : 1 ≤ n)
    (hnk : n ≤ k) {p : ℝ} (hp : p ∈ Set.Ico (pShearerKFuzz (n - 1)) (pShearerKFuzz k)) :
    ∃ μ : Measure (ℤ → Bool), IsIntBlockFactorLaw (k + 1) μ ∧
      μ.map (fun σ (i : Fin n) ↦ σ (i.1 : ℤ)) =
        shearerFinMeasure ((SimpleGraph.pathGraph n).graphPower k) p := by
  have hp_Icc : p ∈ Set.Icc (pShearerKFuzz (n - 1)) 1 :=
    ⟨hp.1, hp.2.le.trans (pShearerKFuzz_mem_Ico k).2.le⟩
  have hsh := (shearerThreshold_graphPower_intLineGraph (n - 1)).symm ▸ hp_Icc
  refine ⟨shearerMeasure (SimpleGraph.intLineGraph.graphPower (n - 1)) p,
    (show IsIntBlockFactorLaw n _ by simpa only [Nat.sub_add_cancel hn] using
      isIntBlockFactorLaw_shearerMeasure_intLineGraph (n - 1) hp_Icc).mono (by omega), ?_⟩
  let e := pathGraphFuzzToIntFuzzEmbedding n (n - 1)
  rw [graphPower_pathGraph_eq_of_le hn (by omega)]
  exact (map_embedding_shearerMeasure e hsh).trans
    (shearerMeasure_eq_shearerFinMeasure _ ⟨(shearerThreshold_mono_embedding e).trans hsh.1, hsh.2⟩)

/-- For $1 \le n \le k$, some $p < p_{\mathrm{Sh}}(\mathbb{Z}^{(k)})$ admits a $(k + 1)$-block
factor law whose `Fin n` marginal is `shearerFinMeasure ((pathGraph n).graphPower k) p`. -/
theorem exists_lt_pShearerKFuzz_isIntBlockFactorLaw_map_eq_shearerFinMeasure_of_le {k n : ℕ}
    (hn : 1 ≤ n) (hnk : n ≤ k) :
    ∃ p < pShearerKFuzz k, ∃ μ : Measure (ℤ → Bool), IsIntBlockFactorLaw (k + 1) μ ∧
      μ.map (fun σ (i : Fin n) ↦ σ (i.1 : ℤ)) =
        shearerFinMeasure ((SimpleGraph.pathGraph n).graphPower k) p :=
  ⟨pShearerKFuzz (n - 1), strictMono_pShearerKFuzz (by omega),
    exists_isIntBlockFactorLaw_map_eq_shearerFinMeasure_of_le hn hnk
      ⟨le_rfl, strictMono_pShearerKFuzz (by omega)⟩⟩

private lemma shearerWeight_nonneg_of_isProbabilityMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : ℝ) (hprob : IsProbabilityMeasure (shearerFinMeasure G p)) :
    ∀ σ : V → Bool, 0 ≤ shearerWeight G p σ := by
  classical
  have h1 := congrArg ENNReal.toReal (measure_univ (μ := shearerFinMeasure G p))
  rw [shearerFinMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] at h1
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, (ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal', ENNReal.toReal_one] at h1
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦
    sub_nonneg.mpr (le_max_left (shearerWeight G p σ) 0)).mp
    (by rw [Finset.sum_sub_distrib, h1, sum_shearerWeight_eq_one, sub_self])
  intro σ
  linarith [sub_eq_zero.mp (hall σ (Finset.mem_univ σ)), le_max_right (shearerWeight G p σ) 0]

/-- **Sharp non-representability ($n \ge k + 1$)**: for $p < p_{\mathrm{Sh}}(\mathbb{Z}^{(k)})$,
no stationary $k$-independent law has `Fin n` marginal `shearerFinMeasure ([n]_{(k)}) p`. -/
theorem not_exists_stationary_kIndependent_map_eq_shearerFinMeasure_of_lt_pShearerKFuzz
    {k n : ℕ} (hkn : k + 1 ≤ n) {p : ℝ} (hp : p < pShearerKFuzz k) :
    ¬ ∃ μ : Measure (ℤ → Bool), IsStationaryIntLaw μ ∧
      IsKIndependent SimpleGraph.intLineGraph k (fun m σ ↦ σ m) μ ∧
      μ.map (fun σ (i : Fin n) ↦ σ (i.1 : ℤ)) =
        shearerFinMeasure ((SimpleGraph.pathGraph n).graphPower k) p := by
  classical
  rintro ⟨μ, hstat, hkind, hmap⟩
  let G := (SimpleGraph.pathGraph n).graphPower k
  let φ : (ℤ → Bool) → (Fin n → Bool) := fun σ i ↦ σ (i.1 : ℤ)
  have hφ : Measurable φ := Measurable.of_eval fun i ↦ measurable_pi_apply (i.1 : ℤ)
  have _ : IsProbabilityMeasure μ := hstat.isProbabilityMeasure
  have hprob_fin : IsProbabilityMeasure (shearerFinMeasure G p) :=
    hmap ▸ isProbabilityMeasure_map_of_measurable hφ
  have hw := shearerWeight_nonneg_of_isProbabilityMeasure G p hprob_fin
  let i0 : Fin n := ⟨0, by omega⟩
  have hsh : IsShearerMeasure (SimpleGraph.intLineGraph.graphPower k) p μ := by
    refine ⟨⟨by rw [← shearerFunction_singleton G i0 p, ← sum_shearerWeight_allTrue_on_eq G p {i0}]
                exact Finset.sum_nonneg fun τ _ ↦ hw τ,
      hp.le.trans (pShearerKFuzz_mem_Ico k).2.le⟩, hstat.isProbabilityMeasure,
      isKIndependent_iff_isStrongDependencyGraph.mp hkind, fun m ↦ ?_, fun u v hadj ↦ ?_⟩
    · have hm0 : μ.real {σ : ℤ → Bool | σ m = true} = μ.real {σ : ℤ → Bool | σ 0 = true} := by
        have h1 := congrArg (fun ν : Measure Bool ↦ ν.real {true}) (hstat.map_eval_eq m 0)
        rw [measureReal_def, measureReal_def,
          Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton true),
          Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true)] at h1; exact h1
      rw [hm0, show μ.real {σ : ℤ → Bool | σ 0 = true} =
          (shearerFinMeasure G p).real {τ : Fin n → Bool | τ i0 = true} by
        rw [← hmap, measureReal_def, measureReal_def,
          Measure.map_apply hφ (measurableSet_eval_bool i0 true)]; rfl,
        show {τ : Fin n → Bool | τ i0 = true} = {τ | ∀ w ∈ ({i0} : Finset (Fin n)), τ w = true} by
          ext τ; simp, shearerFinMeasure_real_apply G p hw]
      convert (sum_shearerWeight_allTrue_on_eq G p {i0}).trans (shearerFunction_singleton G i0 p)
    · have hpair_zero : ∀ u' v' : ℤ, u' < v' → (v' - u').natAbs ≤ k →
          μ {σ : ℤ → Bool | σ u' = false ∧ σ v' = false} = 0 := fun u' v' hlt hdist ↦ by
        let d : Fin n := ⟨(v' - u').natAbs, by omega⟩
        have hnot : ¬ G.IsIndepSet (({i0, d} : Finset (Fin n)) : Set (Fin n)) := fun hind ↦
          have hne : i0 ≠ d := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, d] at this; omega
          hind (by simp) (by simp) hne (adj_graphPower_pathGraph_iff.mpr
            ⟨hne, by dsimp [i0, d]; omega⟩)
        have heq0 : (shearerFinMeasure G p) {τ : Fin n → Bool | τ i0 = false ∧ τ d = false} = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp (by
            rw [← measureReal_def, show {τ : Fin n → Bool | τ i0 = false ∧ τ d = false} =
                {τ | ∀ w ∈ ({i0, d} : Finset (Fin n)), τ w = false} by ext τ; simp,
              shearerFinMeasure_real_apply G p hw]
            have hsum := sum_shearerWeight_allFalse_eq G p {i0, d}
            simp only [hnot, ↓reduceIte] at hsum; convert hsum)).resolve_right (measure_ne_top _ _)
        rw [← hmap, Measure.map_apply hφ (measurableSet_pair_false_bool i0 d)] at heq0
        exact (show μ {σ : ℤ → Bool | σ u' = false ∧ σ v' = false} =
            μ {σ : ℤ → Bool | σ 0 = false ∧ σ (d.1 : ℤ) = false} by
          conv_rhs => rw [← hstat.map_intShift u', Measure.map_apply
            (measurable_intCoordShift u') (measurableSet_pair_false_bool 0 (d.1 : ℤ))]
          congr 1; ext σ
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, intCoordShift_apply, zero_add,
            d, show ((v' - u').natAbs : ℤ) + u' = v' by omega]).trans heq0
      have hadj' := adj_graphPower_intLineGraph_iff.mp hadj
      exact (lt_or_gt_of_ne hadj'.1).elim (fun h ↦ hpair_zero u v h (by omega)) fun h ↦ by
        rw [show {σ : ℤ → Bool | σ u = false ∧ σ v = false} =
            {σ : ℤ → Bool | σ v = false ∧ σ u = false} by ext σ; exact and_comm]
        exact hpair_zero v u h (by omega)
  linarith [shearerThreshold_graphPower_intLineGraph k ▸ hsh.shearerThreshold_le]

/-- **Sharp $(k + 1)$-factor non-representability ($n \ge k + 1$)**: for
$p < p_{\mathrm{Sh}}(\mathbb{Z}^{(k)})$, no $(k+1)$-block factor has marginal on `Fin n`. -/
theorem not_exists_isIntBlockFactorLaw_map_eq_shearerFinMeasure_of_lt_pShearerKFuzz
    {k n : ℕ} (hkn : k + 1 ≤ n) {p : ℝ} (hp : p < pShearerKFuzz k) :
    ¬ ∃ μ : Measure (ℤ → Bool), IsIntBlockFactorLaw (k + 1) μ ∧
      μ.map (fun σ (i : Fin n) ↦ σ (i.1 : ℤ)) =
        shearerFinMeasure ((SimpleGraph.pathGraph n).graphPower k) p :=
  fun ⟨μ, hbf, hmap⟩ ↦
    not_exists_stationary_kIndependent_map_eq_shearerFinMeasure_of_lt_pShearerKFuzz hkn hp
      ⟨μ, hbf.isStationaryIntLaw, hbf.isKIndependent_succ, hmap⟩

end FiniteInhomogeneousFactorAndRepresentability

end ProbabilityTheory
