module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Countable-State Vanishing-Discount Optimality and Continuous-Time Laplace–Cesàro Bounds

Analytical tools for long-run average-cost stochastic control with unbounded costs:
1. **Countable-state vanishing-discount optimality** (Sennott 1989): sequential compactness extracts
   an average-cost Bellman solution $(g, h)$ with $g \ge 0$, $h(s_0) = 0$, and a stationary
   minimizer $\pi$ from discounted Bellman fixed points with $P$-integrable relative values.
2. **Continuous-time Laplace–Cesàro Abelian inequality** (Widder 1941): for locally integrable
   $f \ge 0$ with quadratically bounded $\Gamma(t) = \int_0^t f$, Tonelli's theorem gives Laplace
   integrability, $\alpha \int_0^\infty e^{-\alpha t} f = \alpha^2 \int_0^\infty e^{-\alpha t}
   \Gamma$, and $\limsup_{\alpha \to 0^+} \alpha \int_0^\infty e^{-\alpha t} f \le
   \limsup_{T \to \infty} T^{-1} \int_0^T f$ in $\mathbb{R}_{\ge 0}^\infty$.

## Main declarations

* `ProbabilityTheory.IsStateDepTransition`, `ProbabilityTheory.stateDepActionVal`,
  `ProbabilityTheory.stateDepBellmanOp`, `ProbabilityTheory.stateDepAvgBellmanOp`,
  `ProbabilityTheory.IsStateDepBellmanFixedPt`, `ProbabilityTheory.IsStateDepAvgBellmanSol`.
* `ProbabilityTheory.nonneg_of_isStateDepBellmanFixedPt`,
  `ProbabilityTheory.exists_subseq_vanishingDiscount_stateDepAvgBellman`,
  `ProbabilityTheory.exists_stationaryMinimizer_of_isStateDepAvgBellmanSol`.
* `ProbabilityTheory.integrableOn_exp_neg_mul_of_cumulative_quad_bound`,
  `ProbabilityTheory.mul_laplace_eq_sq_mul_laplace_cumulative`,
  `ProbabilityTheory.limsup_ofReal_mul_laplace_le_limsup_cesaro`.
* `ProbabilityTheory.exists_unboundedNatMDP_avgBellmanSol`,
  `ProbabilityTheory.mul_laplace_const_eq`, `ProbabilityTheory.limsup_ofReal_mul_laplace_const`.

## Source correspondence

* `\label{thm:uac-laplace-cesaro}`:
  `ProbabilityTheory.integrableOn_exp_neg_mul_of_cumulative_quad_bound`,
  `ProbabilityTheory.mul_laplace_eq_sq_mul_laplace_cumulative`,
  `ProbabilityTheory.limsup_ofReal_mul_laplace_le_limsup_cesaro`
  (D. V. Widder, *The Laplace Transform*, Princeton Univ. Press, 1941, Ch. V).
* `\label{prop:uac-benchmarks}`: `ProbabilityTheory.exists_unboundedNatMDP_avgBellmanSol`,
  `ProbabilityTheory.mul_laplace_const_eq`, `ProbabilityTheory.limsup_ofReal_mul_laplace_const`.
-/

public section

universe u v

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Countable-State Vanishing-Discount Average-Cost Optimality -/

section StateDepBellman

variable {S : Type u} {A : S → Type v}

/-- State-dependent Markov transition probability family: nonnegative, summable, and unit-sum. -/
def IsStateDepTransition (P : (s : S) → A s → S → ℝ) : Prop :=
  (∀ s a s', 0 ≤ P s a s') ∧ (∀ s a, Summable (P s a)) ∧ (∀ s a, ∑' s', P s a s' = 1)

lemma isStateDepTransition_def (P : (s : S) → A s → S → ℝ) :
    IsStateDepTransition P = ((∀ s a s', 0 ≤ P s a s') ∧ (∀ s a, Summable (P s a)) ∧
      (∀ s a, ∑' s', P s a s' = 1)) := by rw [IsStateDepTransition]

@[simp, grind =] lemma isStateDepTransition_iff {P : (s : S) → A s → S → ℝ} :
    IsStateDepTransition P ↔ (∀ s a s', 0 ≤ P s a s') ∧ (∀ s a, Summable (P s a)) ∧
      (∀ s a, ∑' s', P s a s' = 1) := by rw [IsStateDepTransition]

/-- Discounted one-step state-action value $c(s, a) + \beta \sum_{s'} P(s, a, s')\,v(s')$. -/
noncomputable def stateDepActionVal (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ)
    (β : ℝ) (v : S → ℝ) (s : S) (a : A s) : ℝ :=
  c s a + β * ∑' s', P s a s' * v s'

lemma stateDepActionVal_def (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ) (β : ℝ)
    (v : S → ℝ) : stateDepActionVal P c β v = fun s a ↦ c s a + β * ∑' s', P s a s' * v s' := by
  ext s a; rw [stateDepActionVal]

@[simp, grind =] lemma stateDepActionVal_apply (P : (s : S) → A s → S → ℝ)
    (c : (s : S) → A s → ℝ) (β : ℝ) (v : S → ℝ) (s : S) (a : A s) :
    stateDepActionVal P c β v s a = c s a + β * ∑' s', P s a s' * v s' := by rw [stateDepActionVal]

section FiniteActions

variable [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]

/-- Discounted Bellman operator $(\mathcal{T}_\beta v)(s) = \min_{a \in A(s)} Q_\beta^v(s, a)$. -/
noncomputable def stateDepBellmanOp (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ)
    (β : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a ↦ stateDepActionVal P c β v s a)

lemma stateDepBellmanOp_def (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ) (β : ℝ)
    (v : S → ℝ) : stateDepBellmanOp P c β v =
      fun s ↦ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ stateDepActionVal P c β v s a) := by
  ext s; rw [stateDepBellmanOp]

@[simp, grind =] lemma stateDepBellmanOp_apply (P : (s : S) → A s → S → ℝ)
    (c : (s : S) → A s → ℝ) (β : ℝ) (v : S → ℝ) (s : S) : stateDepBellmanOp P c β v s =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ stateDepActionVal P c β v s a) := by
  rw [stateDepBellmanOp]

/-- The discounted Bellman operator at state $s$ is bounded above by every state-action value. -/
theorem stateDepBellmanOp_le (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ) (β : ℝ)
    (v : S → ℝ) (s : S) (a : A s) :
    stateDepBellmanOp P c β v s ≤ stateDepActionVal P c β v s a := by
  rw [stateDepBellmanOp_apply]; exact Finset.inf'_le _ (Finset.mem_univ a)

/-- Undiscounted ($\beta = 1$) Bellman optimality operator $(\mathcal{T}_1 h)(s)$. -/
noncomputable def stateDepAvgBellmanOp (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ)
    (h : S → ℝ) (s : S) : ℝ := stateDepBellmanOp P c 1 h s

lemma stateDepAvgBellmanOp_def (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ) (h : S → ℝ) :
    stateDepAvgBellmanOp P c h = fun s ↦ stateDepBellmanOp P c 1 h s := by
  ext s; rw [stateDepAvgBellmanOp]

@[simp, grind =] lemma stateDepAvgBellmanOp_apply (P : (s : S) → A s → S → ℝ)
    (c : (s : S) → A s → ℝ) (h : S → ℝ) (s : S) :
    stateDepAvgBellmanOp P c h s = stateDepBellmanOp P c 1 h s := by rw [stateDepAvgBellmanOp]

/-- Predicate asserting that $v : S \to \mathbb{R}$ is a fixed point of $\mathcal{T}_\beta$. -/
def IsStateDepBellmanFixedPt (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ)
    (β : ℝ) (v : S → ℝ) : Prop := ∀ s, v s = stateDepBellmanOp P c β v s

lemma isStateDepBellmanFixedPt_def (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ)
    (β : ℝ) (v : S → ℝ) :
    IsStateDepBellmanFixedPt P c β v = (∀ s, v s = stateDepBellmanOp P c β v s) := by
  rw [IsStateDepBellmanFixedPt]

@[simp, grind =] lemma isStateDepBellmanFixedPt_iff {P : (s : S) → A s → S → ℝ}
    {c : (s : S) → A s → ℝ} {β : ℝ} {v : S → ℝ} :
    IsStateDepBellmanFixedPt P c β v ↔ ∀ s, v s = stateDepBellmanOp P c β v s := by
  rw [IsStateDepBellmanFixedPt]

/-- Predicate asserting that $(g, h)$ solves $g + h(s) = (\mathcal{T}_1 h)(s)$ for all $s \in S$. -/
def IsStateDepAvgBellmanSol (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ)
    (g : ℝ) (h : S → ℝ) : Prop := ∀ s, g + h s = stateDepAvgBellmanOp P c h s

lemma isStateDepAvgBellmanSol_def (P : (s : S) → A s → S → ℝ) (c : (s : S) → A s → ℝ)
    (g : ℝ) (h : S → ℝ) :
    IsStateDepAvgBellmanSol P c g h = (∀ s, g + h s = stateDepAvgBellmanOp P c h s) := by
  rw [IsStateDepAvgBellmanSol]

@[simp, grind =] lemma isStateDepAvgBellmanSol_iff {P : (s : S) → A s → S → ℝ}
    {c : (s : S) → A s → ℝ} {g : ℝ} {h : S → ℝ} :
    IsStateDepAvgBellmanSol P c g h ↔ ∀ s, g + h s = stateDepAvgBellmanOp P c h s := by
  rw [IsStateDepAvgBellmanSol]

/-- Every bounded-below fixed point $v$ of $\mathcal{T}_\beta$ with $0 \le \beta < 1$,
nonnegative costs $c \ge 0$, and summable one-step expectations is pointwise nonnegative. -/
theorem nonneg_of_isStateDepBellmanFixedPt {P : (s : S) → A s → S → ℝ} {c : (s : S) → A s → ℝ}
    {β : ℝ} {v : S → ℝ} (hP : IsStateDepTransition P) (hc : ∀ s a, 0 ≤ c s a)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hvsumm : ∀ s a, Summable (fun s' ↦ P s a s' * v s'))
    (hvfix : IsStateDepBellmanFixedPt P c β v) (hbdd : BddBelow (Set.range v)) (s : S) :
    0 ≤ v s := by
  obtain ⟨hP_nn, hP_sum, hP_one⟩ := hP
  have hne : (Set.range v).Nonempty := ⟨v s, s, rfl⟩
  suffices hL : 0 ≤ sInf (Set.range v) from hL.trans (csInf_le hbdd ⟨s, rfl⟩)
  by_contra! hL_neg; set L := sInf (Set.range v)
  obtain ⟨_, ⟨s₁, rfl⟩, hs₁⟩ := exists_lt_of_csInf_lt hne (by nlinarith : L < β * L)
  have hfix₁ := hvfix s₁
  obtain ⟨a₁, _, ha₁⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a ↦ stateDepActionVal P c β v s₁ a)
  rw [stateDepBellmanOp_apply, ha₁, stateDepActionVal_apply] at hfix₁
  have hconst : ∑' s', P s₁ a₁ s' * L = L := by rw [tsum_mul_right, hP_one s₁ a₁, one_mul]
  have hle_tsum : L ≤ ∑' s', P s₁ a₁ s' * v s' := hconst ▸ Summable.tsum_le_tsum
    (fun s' ↦ mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨s', rfl⟩) (hP_nn s₁ a₁ s'))
    ((hP_sum s₁ a₁).mul_right L) (hvsumm s₁ a₁)
  linarith [hc s₁ a₁, mul_le_mul_of_nonneg_left hle_tsum hβ0]

private lemma tendsto_finset_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {F : α → ℕ → ℝ} {l : α → ℝ} (hF : ∀ a ∈ s, Tendsto (F a) atTop (nhds (l a))) :
    Tendsto (fun k ↦ s.inf' hs (fun a ↦ F a k)) atTop (nhds (s.inf' hs l)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp only [Finset.inf'_singleton]; exact hF a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp only [Finset.inf'_cons ht]
    exact (hF a (Finset.mem_cons_self a t)).min (ih fun b hb ↦ hF b (Finset.mem_cons_of_mem hb))

private lemma add_finset_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty) (d : ℝ) (f : α → ℝ) :
    d + s.inf' hs f = s.inf' hs (fun a ↦ d + f a) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro a ha; linarith [Finset.inf'_le f ha]
  · obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' hs f
    exact heq ▸ Finset.inf'_le (fun b ↦ d + f b) ha

/-- **Sennott's Vanishing-Discount Theorem**: on a countable state space $S$ with finite nonempty
action sets $A(s)$, nonnegative costs $c \ge 0$, and discounted Bellman fixed points $V_n$ along
$\beta_n \uparrow 1$ with $-N \le V_n(s) - V_n(s_0) \le M(s)$ for a $P$-integrable envelope
$M \ge 0$, there exist a subsequence $\varphi$, an optimal average cost $g \ge 0$, and a relative
bias $h$ with $h(s_0) = 0$ solving `IsStateDepAvgBellmanSol P c g h`. -/
theorem exists_subseq_vanishingDiscount_stateDepAvgBellman [Countable S]
    {P : (s : S) → A s → S → ℝ} {c : (s : S) → A s → ℝ}
    (hP : IsStateDepTransition P) (hc : ∀ s a, 0 ≤ c s a)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 < β n) (hβ1 : ∀ n, β n < 1) (hβ_lim : Tendsto β atTop (nhds 1))
    {V : ℕ → S → ℝ} (hVsumm : ∀ n s a, Summable (fun s' ↦ P s a s' * V n s'))
    (hVfix : ∀ n, IsStateDepBellmanFixedPt P c (β n) (V n))
    {s₀ : S} {N : ℝ} {M : S → ℝ} (hN : 0 ≤ N) (hM0 : ∀ s, 0 ≤ M s)
    (hMsumm : ∀ s a, Summable (fun s' ↦ P s a s' * M s'))
    (hlow : ∀ n s, -N ≤ V n s - V n s₀) (hupp : ∀ n s, V n s - V n s₀ ≤ M s) :
    ∃ (φ : ℕ → ℕ) (g : ℝ) (h : S → ℝ),
      StrictMono φ ∧ 0 ≤ g ∧ h s₀ = 0 ∧ (∀ s, -N ≤ h s ∧ h s ≤ M s) ∧
      (∀ s, Tendsto (fun k ↦ (1 - β (φ k)) * V (φ k) s) atTop (nhds g)) ∧
      (∀ s, Tendsto (fun k ↦ V (φ k) s - V (φ k) s₀) atTop (nhds (h s))) ∧
      IsStateDepAvgBellmanSol P c g h := by
  cases nonempty_encodable S; obtain ⟨hP_nn, hP_sum, hP_one⟩ := hP
  have hV_nn : ∀ n s, 0 ≤ V n s := fun n s ↦
    nonneg_of_isStateDepBellmanFixedPt ⟨hP_nn, hP_sum, hP_one⟩ hc (hβ0 n).le (hβ1 n) (hVsumm n)
      (hVfix n) ⟨V n s₀ - N, by rintro _ ⟨s', rfl⟩; linarith [hlow n s']⟩ s
  have hrel_summ : ∀ n s a, Summable (fun s' ↦ P s a s' * (V n s' - V n s₀)) := fun n s a ↦ by
    simpa only [mul_sub] using (hVsumm n s a).sub ((hP_sum s a).mul_right (V n s₀))
  have hrel_tsum : ∀ n s a,
      ∑' s', P s a s' * V n s' = V n s₀ + ∑' s', P s a s' * (V n s' - V n s₀) := fun n s a ↦ by
    have hsub := Summable.tsum_sub (hVsumm n s a) ((hP_sum s a).mul_right (V n s₀))
    simp only [← mul_sub, tsum_mul_right, hP_one s a, one_mul] at hsub; linarith
  let a₀ : A s₀ := Classical.arbitrary (A s₀)
  let B₀ : ℝ := c s₀ a₀ + ∑' s', P s₀ a₀ s' * M s'
  have hPM_nn : 0 ≤ ∑' s', P s₀ a₀ s' * M s' :=
    tsum_nonneg fun s' ↦ mul_nonneg (hP_nn s₀ a₀ s') (hM0 s')
  have hscal_mem : ∀ n, (1 - β n) * V n s₀ ∈ Set.Icc (0 : ℝ) B₀ := fun n ↦ by
    refine ⟨mul_nonneg (by linarith [hβ1 n]) (hV_nn n s₀), ?_⟩
    have hle := hVfix n s₀ ▸ stateDepBellmanOp_le P c (β n) (V n) s₀ a₀
    rw [stateDepActionVal_apply, hrel_tsum n s₀ a₀] at hle
    have htsum_le := Summable.tsum_le_tsum
      (fun s' ↦ mul_le_mul_of_nonneg_left (hupp n s') (hP_nn s₀ a₀ s'))
      (hrel_summ n s₀ a₀) (hMsumm s₀ a₀)
    have hβ_le : β n * ∑' s', P s₀ a₀ s' * (V n s' - V n s₀) ≤ ∑' s', P s₀ a₀ s' * M s' :=
      (mul_le_mul_of_nonneg_left htsum_le (hβ0 n).le).trans
        ((mul_le_mul_of_nonneg_right (hβ1 n).le hPM_nn).trans_eq (one_mul _))
    dsimp only [B₀]; linarith
  let K : Set (ℝ × (S → ℝ)) := Set.Icc (0 : ℝ) B₀ ×ˢ Set.pi Set.univ (fun s ↦ Set.Icc (-N) (M s))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let z : ℕ → ℝ × (S → ℝ) := fun n ↦ ((1 - β n) * V n s₀, fun s ↦ V n s - V n s₀)
  have hz_mem : ∀ n, z n ∈ K := fun n ↦ ⟨hscal_mem n, fun s _ ↦ ⟨hlow n s, hupp n s⟩⟩
  obtain ⟨⟨g, h⟩, ⟨hg_mem, hh_mem⟩, φ, hφ, hz_lim⟩ := hK.tendsto_subseq hz_mem
  have hg_lim₀ : Tendsto (fun k ↦ (1 - β (φ k)) * V (φ k) s₀) atTop (nhds g) :=
    (continuous_fst.tendsto (g, h)).comp hz_lim
  have hh_lim : ∀ s, Tendsto (fun k ↦ V (φ k) s - V (φ k) s₀) atTop (nhds (h s)) :=
    tendsto_pi_nhds.mp ((continuous_snd.tendsto (g, h)).comp hz_lim)
  have hhs₀ : h s₀ = 0 := by
    have hzero : (fun k ↦ V (φ k) s₀ - V (φ k) s₀) = fun _ ↦ (0 : ℝ) := by ext; ring
    exact tendsto_nhds_unique (hzero ▸ hh_lim s₀) tendsto_const_nhds
  have hβφ_lim : Tendsto (fun k ↦ β (φ k)) atTop (nhds 1) := hβ_lim.comp hφ.tendsto_atTop
  have hg_lim : ∀ s, Tendsto (fun k ↦ (1 - β (φ k)) * V (φ k) s) atTop (nhds g) := fun s ↦ by
    have hdecomp : (fun k ↦ (1 - β (φ k)) * V (φ k) s) =
        fun k ↦ (1 - β (φ k)) * V (φ k) s₀ + (1 - β (φ k)) * (V (φ k) s - V (φ k) s₀) := by
      ext k; ring
    rw [hdecomp, ← add_zero g]
    exact hg_lim₀.add (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hβφ_lim).mul
      (hh_lim s)))
  refine ⟨φ, g, h, hφ, hg_mem.1, hhs₀, fun s ↦ hh_mem s (Set.mem_univ s), hg_lim, hh_lim, ?_⟩
  rw [isStateDepAvgBellmanSol_iff]; intro s
  have hrel_bellman : ∀ k, (1 - β (φ k)) * V (φ k) s₀ + (V (φ k) s - V (φ k) s₀) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ c s a + β (φ k) * ∑' s', P s a s' * (V (φ k) s' - V (φ k) s₀)) := fun k ↦ by
    have hfix := hVfix (φ k) s
    have hshift : (fun a ↦ stateDepActionVal P c (β (φ k)) (V (φ k)) s a) = fun a ↦
        β (φ k) * V (φ k) s₀ + (c s a + β (φ k) * ∑' s', P s a s' * (V (φ k) s' - V (φ k) s₀)) := by
      ext a; rw [stateDepActionVal_apply, hrel_tsum (φ k) s a]; ring
    rw [stateDepBellmanOp_apply, hshift, ← add_finset_inf'] at hfix; linarith
  have hrhs : Tendsto (fun k ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ c s a + β (φ k) * ∑' s', P s a s' * (V (φ k) s' - V (φ k) s₀)))
      atTop (nhds (stateDepAvgBellmanOp P c h s)) := by
    rw [stateDepAvgBellmanOp_apply, stateDepBellmanOp_apply]
    refine tendsto_finset_inf' Finset.univ Finset.univ_nonempty fun a _ ↦ ?_
    rw [stateDepActionVal_apply]; refine tendsto_const_nhds.add (hβφ_lim.mul ?_)
    refine tendsto_tsum_of_dominated_convergence (((hP_sum s a).mul_right N).add (hMsumm s a))
      (fun s' ↦ tendsto_const_nhds.mul (hh_lim s')) (Eventually.of_forall fun k s' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nn s a s'), ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hlow (φ k) s', hM0 s'], by linarith [hupp (φ k) s', hN]⟩)
      (hP_nn s a s')
  exact tendsto_nhds_unique (hg_lim₀.add (hh_lim s)) (funext hrel_bellman ▸ hrhs)

/-- Any solution $(g, h)$ of the undiscounted average-cost Bellman equation admits a deterministic
stationary minimizing policy $\pi : (s : S) \to A(s)$ attaining $(\mathcal{T}_1 h)(s)$. -/
theorem exists_stationaryMinimizer_of_isStateDepAvgBellmanSol
    {P : (s : S) → A s → S → ℝ} {c : (s : S) → A s → ℝ} {g : ℝ} {h : S → ℝ}
    (hsol : IsStateDepAvgBellmanSol P c g h) :
    ∃ π : (s : S) → A s,
      (∀ s, stateDepActionVal P c 1 h s (π s) = stateDepAvgBellmanOp P c h s) ∧
      (∀ s, g + h s = c s (π s) + ∑' s', P s (π s) s' * h s') := by
  have hex : ∀ s, ∃ a : A s, stateDepActionVal P c 1 h s a = stateDepAvgBellmanOp P c h s := by
    intro s; obtain ⟨a, _, ha⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a ↦ stateDepActionVal P c 1 h s a)
    exact ⟨a, by rw [stateDepAvgBellmanOp_apply, stateDepBellmanOp_apply, ha]⟩
  refine ⟨fun s ↦ (hex s).choose, fun s ↦ (hex s).choose_spec, fun s ↦ ?_⟩
  rw [hsol s, ← (hex s).choose_spec, stateDepActionVal_apply, one_mul]

end FiniteActions
end StateDepBellman

/-! ### 2. Continuous-Time Laplace–Cesàro Abelian Inequality -/

section LaplaceCesaro

private lemma integrableOn_exp_neg_mul_pow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * t ^ k) (Set.Ioi 0) := by
  set β : ℝ := α / 2; have hβ : 0 < β := half_pos hα
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).const_mul
      ((k.factorial : ℝ) / β ^ k)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_pow k)).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht.le k))]
  have hterm : (β * t) ^ k / (k.factorial : ℝ) ≤ Real.exp (β * t) :=
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg hβ.le ht.le) i)
        (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg hβ.le ht.le) (k + 1))
  have htk : t ^ k ≤ ((k.factorial : ℝ) / β ^ k) * Real.exp (β * t) := by
    rw [mul_pow] at hterm; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hβ k), mul_comm (t ^ k),
      mul_comm (k.factorial : ℝ)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp hterm
  have hmul := mul_le_mul_of_nonneg_left htk (Real.exp_nonneg (-α * t))
  refine hmul.trans_eq ?_
  rw [← mul_assoc, mul_comm (Real.exp (-α * t)), mul_assoc, ← Real.exp_add]
  congr 2; dsimp only [β]; ring

private noncomputable def cumInt (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then ∫ u in (0 : ℝ)..t, f u else 0

private lemma cumInt_of_nonneg {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    cumInt f t = ∫ u in (0 : ℝ)..t, f u := by simp [cumInt, ht]

private lemma cumInt_nonneg {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t) (t : ℝ) :
    0 ≤ cumInt f t := by
  by_cases ht : 0 ≤ t
  · rw [cumInt_of_nonneg ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hf_nonneg u hu.1.le
  · simp [cumInt, ht]

private lemma exp_mul_intervalIntegral_nonneg {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.exp (-α * t) * ∫ u in (0 : ℝ)..t, f u :=
  mul_nonneg (Real.exp_nonneg _) (cumInt_of_nonneg ht ▸ cumInt_nonneg hf_nonneg t)

private lemma cumInt_mono {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : ∀ T, 0 ≤ T → IntegrableOn f (Set.Ioc 0 T)) : Monotone (cumInt f) := fun s t hst ↦ by
  by_cases hs : 0 ≤ s
  · have ht : 0 ≤ t := hs.trans hst
    rw [cumInt_of_nonneg hs, cumInt_of_nonneg ht, intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_of_le ht]
    refine setIntegral_mono_set (hf_int t ht) ?_
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right hst))
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu using hf_nonneg u hu.1.le
  · simp only [cumInt, hs, ↓reduceIte]; exact cumInt_nonneg hf_nonneg t

private lemma aestronglyMeasurable_Ioi_of_integrableOn_Ioc {f : ℝ → ℝ}
    (hf_int : ∀ T, 0 ≤ T → IntegrableOn f (Set.Ioc 0 T)) :
    AEStronglyMeasurable ((Set.Ioi (0 : ℝ)).indicator f) volume := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n : ℕ ↦ (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (hf_int n (Nat.cast_nonneg n)).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem hx]; obtain ⟨N, hN⟩ := exists_nat_gt x
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hmem : x ∈ Set.Ioc (0 : ℝ) n := ⟨hx, hN.le.trans (Nat.cast_le.mpr hn)⟩
    exact Set.indicator_of_mem hmem f
  · rw [Set.indicator_of_notMem hx]
    have hnot : ∀ n : ℕ, (Set.Ioc (0 : ℝ) n).indicator f x = 0 := fun n ↦
      Set.indicator_of_notMem (fun (hmem : x ∈ Set.Ioc (0 : ℝ) n) ↦ hx hmem.1) f
    simp only [hnot]; exact tendsto_const_nhds

private lemma integrableOn_exp_neg_mul_cumInt {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : ∀ T, 0 ≤ T → IntegrableOn f (Set.Ioc 0 T)) {C₀ C₁ C₂ : ℝ}
    (hgrowth : ∀ t, 0 ≤ t → (∫ u in (0 : ℝ)..t, f u) ≤ C₀ + C₁ * t + C₂ * t ^ 2)
    {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t ↦ Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)) (Set.Ioi 0) := by
  let D₀ := max C₀ 0; let D₁ := max C₁ 0; let D₂ := max C₂ 0
  have hdom : IntegrableOn (fun t : ℝ ↦ D₀ * (Real.exp (-α * t) * t ^ 0) +
      D₁ * (Real.exp (-α * t) * t ^ 1) + D₂ * (Real.exp (-α * t) * t ^ 2)) (Set.Ioi 0) :=
    (((integrableOn_exp_neg_mul_pow hα 0).const_mul D₀).add
      ((integrableOn_exp_neg_mul_pow hα 1).const_mul D₁)).add
      ((integrableOn_exp_neg_mul_pow hα 2).const_mul D₂)
  have hcum_int : IntegrableOn (fun t ↦ Real.exp (-α * t) * cumInt f t) (Set.Ioi 0) := by
    refine hdom.mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        (cumInt_mono hf_nonneg hf_int).measurable).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
      (cumInt_nonneg hf_nonneg t)), cumInt_of_nonneg ht.le]
    have hle : ∫ u in (0 : ℝ)..t, f u ≤ D₀ + D₁ * t + D₂ * t ^ 2 := by
      linarith [hgrowth t ht.le, le_max_left C₀ 0,
        mul_le_mul_of_nonneg_right (le_max_left C₁ 0) ht.le,
        mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (sq_nonneg t)]
    exact (mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)).trans_eq (by ring)
  exact hcum_int.congr_fun (fun t ht ↦ by dsimp only; rw [cumInt_of_nonneg (le_of_lt ht)])
    measurableSet_Ioi

private lemma lintegral_exp_neg_mul_cumulative_eq {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : ∀ T, 0 ≤ T → IntegrableOn f (Set.Ioc 0 T)) {α : ℝ} (hα : 0 < α) :
    (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u))) =
      ENNReal.ofReal α⁻¹ * ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * u) * f u) := by
  have hf_aem := (aestronglyMeasurable_Ioi_of_integrableOn_Ioc hf_int).aemeasurable
  let g : ℝ → ℝ := fun u ↦ max (hf_aem.mk ((Set.Ioi 0).indicator f) u) 0
  have hg_meas : Measurable g := hf_aem.measurable_mk.max measurable_const
  have hg_nn : ∀ u, 0 ≤ g u := fun _ ↦ le_max_right _ _
  have hg_ae : (Set.Ioi (0 : ℝ)).indicator f =ᵐ[volume] g := by
    filter_upwards [hf_aem.ae_eq_mk] with u hu
    have hind_nn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator f u := by
      by_cases hu0 : 0 < u
      · rw [Set.indicator_of_mem hu0]; exact hf_nonneg u hu0.le
      · rw [Set.indicator_of_notMem hu0]
    dsimp only [g]; rw [← hu, max_eq_left hind_nn]
  have hg_Ioi : f =ᵐ[volume.restrict (Set.Ioi 0)] g := by
    filter_upwards [ae_restrict_of_ae hg_ae, self_mem_ae_restrict measurableSet_Ioi] with u hu hu0
    rwa [Set.indicator_of_mem hu0] at hu
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hE_meas : MeasurableSet E := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
  let K : ℝ → ℝ → ℝ≥0∞ := fun t u ↦
    E.indicator (fun p ↦ ENNReal.ofReal (Real.exp (-α * p.1)) * ENNReal.ofReal (g p.2)) (t, u)
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.indicator ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul measurable_fst))).mul
      (ENNReal.measurable_ofReal.comp (hg_meas.comp measurable_snd))) hE_meas
  have hg_ofReal : Measurable fun u ↦ ENNReal.ofReal (g u) := ENNReal.measurable_ofReal.comp hg_meas
  have hexp_ofReal : Measurable fun t ↦ ENNReal.ofReal (Real.exp (-α * t)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hexpg_ofReal : Measurable fun u ↦ ENNReal.ofReal (Real.exp (-α * u) * g u) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hg_meas)
  have hlhs : (∫⁻ t, ∫⁻ u, K t u) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)) := by
    rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]
      have hslice : (fun u ↦ K t u) = (Set.Ioo 0 t).indicator
          (fun u ↦ ENNReal.ofReal (Real.exp (-α * t)) * ENNReal.ofReal (g u)) := by
        ext u; by_cases hu : u ∈ Set.Ioo 0 t
        · simp [K, E, Set.mem_Ioo.mp hu]
        · simp [K, hu, show (t, u) ∉ E from fun h ↦ hu ⟨h.1, h.2⟩]
      rw [hslice, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hg_ofReal,
        restrict_Ioo_eq_restrict_Ioc]
      have hg_Ioc : f =ᵐ[volume.restrict (Set.Ioc 0 t)] g :=
        ae_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) hg_Ioi
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), intervalIntegral.integral_of_le ht.le,
        integral_congr_ae hg_Ioc,
        ofReal_integral_eq_lintegral_ofReal ((hf_int t ht.le).congr_fun_ae hg_Ioc)
          (Eventually.of_forall hg_nn)]
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ u, K t u = 0 := fun u ↦
        Set.indicator_of_notMem (fun (h : (t, u) ∈ E) ↦ ht (h.1.trans h.2)) _
      simp [hzero]
  have hrhs : (∫⁻ u, ∫⁻ t, K t u) =
      ENNReal.ofReal α⁻¹ * ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * u) * f u) := by
    have hg_eq : (∫⁻ u in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * u) * g u)) =
        ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * u) * f u) :=
      lintegral_congr_ae (by filter_upwards [hg_Ioi] with u hu; rw [hu])
    rw [← hg_eq, ← lintegral_const_mul _ hexpg_ofReal, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext u; by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu]
      have hslice : (fun t ↦ K t u) = (Set.Ioi u).indicator
          (fun t ↦ ENNReal.ofReal (g u) * ENNReal.ofReal (Real.exp (-α * t))) := by
        ext t; by_cases htu : u < t
        · simp [K, Set.mem_Ioi.mpr htu, show (t, u) ∈ E from ⟨hu, htu⟩, mul_comm]
        · simp [K, show (t, u) ∉ E from fun h ↦ htu h.2, show t ∉ Set.Ioi u from htu]
      rw [hslice, lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hexp_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) u)
          (Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
        integral_exp_mul_Ioi (neg_lt_zero.mpr hα) u]
      have hdiv : -Real.exp (-α * u) / -α = α⁻¹ * Real.exp (-α * u) := by field_simp [hα.ne']
      rw [hdiv, ← ENNReal.ofReal_mul (hg_nn u), ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le)]
      congr 1; ring
    · rw [Set.indicator_of_notMem hu]
      have hzero : ∀ t, K t u = 0 := fun t ↦
        Set.indicator_of_notMem (fun (h : (t, u) ∈ E) ↦ hu h.1) _
      simp [hzero]
  rw [← hlhs, ← hrhs]; exact lintegral_lintegral_swap hK_meas.aemeasurable

/-- If $f \ge 0$ on $[0, \infty)$ is integrable on $(0, T]$ for all $T \ge 0$ and $\int_0^t f$ has
at most quadratic growth, then $e^{-\alpha t} f(t)$ and $e^{-\alpha t} \int_0^t f$ are integrable
on $(0, \infty)$ for all $\alpha > 0$. -/
theorem integrableOn_exp_neg_mul_of_cumulative_quad_bound
    {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : ∀ T, 0 ≤ T → IntegrableOn f (Set.Ioc 0 T)) {C₀ C₁ C₂ : ℝ}
    (hgrowth : ∀ t, 0 ≤ t → (∫ u in (0 : ℝ)..t, f u) ≤ C₀ + C₁ * t + C₂ * t ^ 2)
    {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t ↦ Real.exp (-α * t) * f t) (Set.Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)) (Set.Ioi 0) := by
  have hcum := integrableOn_exp_neg_mul_cumInt hf_nonneg hf_int hgrowth hα
  refine ⟨⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioi).mp
      (aestronglyMeasurable_Ioi_of_integrableOn_Ioc hf_int)), ?_⟩, hcum⟩
  rw [HasFiniteIntegral]
  have hnn_eq : (∫⁻ t in Set.Ioi 0, ‖Real.exp (-α * t) * f t‖ₑ) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * t) * f t) := by
    refine lintegral_congr_ae ?_; filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_nonneg _) (hf_nonneg t (le_of_lt ht)))
  have hcum_lt :
      (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u))) < ⊤ := by
    have hcum_eq :
        (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u))) =
          ∫⁻ t in Set.Ioi 0, ‖Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact (Real.eNorm_eq_ofReal (exp_mul_intervalIntegral_nonneg hf_nonneg α (le_of_lt ht))).symm
    rw [hcum_eq]; exact hcum.2
  rw [lintegral_exp_neg_mul_cumulative_eq hf_nonneg hf_int hα] at hcum_lt; rw [hnn_eq]
  rcases ENNReal.mul_lt_top_iff.mp hcum_lt with ⟨_, hlt⟩ | h0 | h0
  · exact hlt
  · exact absurd h0 (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hα))
  · rw [h0]; exact ENNReal.zero_lt_top

/-- **Laplace–Cumulative Identity**: for locally integrable $f \ge 0$ on $[0, \infty)$ with
quadratically bounded cumulative integral and $\alpha > 0$,
$\alpha \int_0^\infty e^{-\alpha t} f(t)\,\mathrm{d}t
= \alpha^2 \int_0^\infty e^{-\alpha t} \bigl(\int_0^t f(u)\,\mathrm{d}u\bigr)\,\mathrm{d}t$. -/
theorem mul_laplace_eq_sq_mul_laplace_cumulative
    {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : ∀ T, 0 ≤ T → IntegrableOn f (Set.Ioc 0 T)) {C₀ C₁ C₂ : ℝ}
    (hgrowth : ∀ t, 0 ≤ t → (∫ u in (0 : ℝ)..t, f u) ≤ C₀ + C₁ * t + C₂ * t ^ 2)
    {α : ℝ} (hα : 0 < α) :
    α * (∫ t in Set.Ioi 0, Real.exp (-α * t) * f t) =
      α ^ 2 * (∫ t in Set.Ioi 0, Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)) := by
  obtain ⟨hf_lap, hcum_lap⟩ :=
    integrableOn_exp_neg_mul_of_cumulative_quad_bound hf_nonneg hf_int hgrowth hα
  have h1 : ENNReal.ofReal (∫ t in Set.Ioi 0, Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)) := by
    refine ofReal_integral_eq_lintegral_ofReal hcum_lap ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact exp_mul_intervalIntegral_nonneg hf_nonneg α (le_of_lt ht)
  have h2 : ENNReal.ofReal (∫ u in Set.Ioi 0, Real.exp (-α * u) * f u) =
      ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * u) * f u) := by
    refine ofReal_integral_eq_lintegral_ofReal hf_lap ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_nonneg _) (hf_nonneg u (le_of_lt hu))
  have hlint := lintegral_exp_neg_mul_cumulative_eq hf_nonneg hf_int hα
  rw [← h1, ← h2, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le)] at hlint
  have hcum_nn : 0 ≤ ∫ t in Set.Ioi 0, Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      exp_mul_intervalIntegral_nonneg hf_nonneg α (le_of_lt ht)
  have hf_nn : 0 ≤ α⁻¹ * ∫ u in Set.Ioi 0, Real.exp (-α * u) * f u :=
    mul_nonneg (inv_nonneg.mpr hα.le) (setIntegral_nonneg measurableSet_Ioi
      fun u hu ↦ mul_nonneg (Real.exp_nonneg _) (hf_nonneg u (le_of_lt hu)))
  have hto := congrArg ENNReal.toReal hlint
  rw [ENNReal.toReal_ofReal hcum_nn, ENNReal.toReal_ofReal hf_nn] at hto
  rw [hto]; field_simp [hα.ne']

private lemma sq_mul_integral_exp_neg_mul_id {α : ℝ} (hα : 0 < α) :
    α ^ 2 * (∫ t in Set.Ioi 0, Real.exp (-α * t) * t) = 1 := by
  have hid := mul_laplace_eq_sq_mul_laplace_cumulative (f := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (C₀ := 0) (C₁ := 1) (C₂ := 0) (fun t _ ↦ by simp) hα
  have hcum_eq : (∫ t in Set.Ioi 0, Real.exp (-α * t) * (∫ _ in (0 : ℝ)..t, (1 : ℝ))) =
      ∫ t in Set.Ioi 0, Real.exp (-α * t) * t :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcum_eq] at hid; rw [← hid]
  have hexp := integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  simp only [mul_zero, Real.exp_zero] at hexp
  have h1 : (∫ t in Set.Ioi 0, Real.exp (-α * t) * (1 : ℝ)) = -1 / -α := by
    simpa [mul_one] using hexp
  rw [h1]; field_simp [hα.ne']

/-- **Widder's Laplace–Cesàro Abelian Inequality**: for locally integrable $f \ge 0$ on
$[0, \infty)$ with quadratically bounded cumulative integral, the Laplace limsup as
$\alpha \to 0^+$ is at most the Cesàro limsup as $T \to \infty$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem limsup_ofReal_mul_laplace_le_limsup_cesaro
    {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : ∀ T, 0 ≤ T → IntegrableOn f (Set.Ioc 0 T)) {C₀ C₁ C₂ : ℝ}
    (hgrowth : ∀ t, 0 ≤ t → (∫ u in (0 : ℝ)..t, f u) ≤ C₀ + C₁ * t + C₂ * t ^ 2) :
    limsup (fun α : ℝ ↦ ENNReal.ofReal (α * ∫ t in Set.Ioi 0, Real.exp (-α * t) * f t))
        (nhdsWithin 0 (Set.Ioi 0)) ≤
      limsup (fun T : ℝ ↦ ENNReal.ofReal (T⁻¹ * ∫ u in (0 : ℝ)..T, f u)) atTop := by
  let R := limsup (fun T : ℝ ↦ ENNReal.ofReal (T⁻¹ * ∫ u in (0 : ℝ)..T, f u)) atTop
  by_cases hR_top : R = ⊤
  · change _ ≤ R; rw [hR_top]; exact le_top
  let L : ℝ := R.toReal; have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hR_eq : ENNReal.ofReal L = R := ENNReal.ofReal_toReal hR_top
  let S_lhs := limsup (fun α : ℝ ↦ ENNReal.ofReal (α * ∫ t in Set.Ioi 0, Real.exp (-α * t) * f t))
    (nhdsWithin 0 (Set.Ioi 0))
  have h_eps : ∀ ε : ℝ, 0 < ε → S_lhs ≤ ENNReal.ofReal (L + ε) := fun ε hε ↦ by
    let ε₁ := ε / 2; have hε₁ : 0 < ε₁ := half_pos hε
    have hR_lt : limsup (fun T : ℝ ↦ ENNReal.ofReal (T⁻¹ * ∫ u in (0 : ℝ)..T, f u)) atTop <
        ENNReal.ofReal (L + ε₁) := by
      change R < ENNReal.ofReal (L + ε₁); rw [← hR_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [limsup_eq] at hR_lt
    obtain ⟨b, hb_ev, hb_lt⟩ := sInf_lt_iff.mp hR_lt
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hb_ev
    let T₀ : ℝ := max T₁ 1; have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hT₀_tail : ∀ t : ℝ, T₀ ≤ t → ∫ u in (0 : ℝ)..t, f u ≤ (L + ε₁) * t := fun t ht ↦ by
      have ht_pos : 0 < t := hT₀_pos.trans_le ht
      have hreal : t⁻¹ * ∫ u in (0 : ℝ)..t, f u ≤ L + ε₁ :=
        (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp
          ((hT₁ t ((le_max_left _ _).trans ht)).trans hb_lt.le)
      have hmul := mul_le_mul_of_nonneg_left hreal ht_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_comm] at hmul
    let M₀ : ℝ := T₀ * cumInt f T₀
    have h_bound : ∀ α : ℝ, 0 < α →
        α * (∫ t in Set.Ioi 0, Real.exp (-α * t) * f t) ≤ α ^ 2 * M₀ + (L + ε₁) := fun α hα ↦ by
      rw [mul_laplace_eq_sq_mul_laplace_cumulative hf_nonneg hf_int hgrowth hα]
      have hcum_int := integrableOn_exp_neg_mul_cumInt hf_nonneg hf_int hgrowth hα
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T₀ ∪ Set.Ioi T₀ :=
        (Set.Ioc_union_Ioi_eq_Ioi hT₀_pos.le).symm
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hcum_int.mono_set Set.Ioc_subset_Ioi_self)
        (hcum_int.mono_set (Set.Ioi_subset_Ioi hT₀_pos.le)), mul_add]
      have hhead : (∫ t in Set.Ioc 0 T₀, Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)) ≤ M₀ := by
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ cumInt f T₀) (Set.Ioc 0 T₀) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        refine (setIntegral_mono_on (hcum_int.mono_set Set.Ioc_subset_Ioi_self) hconst_int
            measurableSet_Ioc fun t ht ↦ ?_).trans
          (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hT₀_pos.le, sub_zero, smul_eq_mul])
        have hexp_le : Real.exp (-α * t) ≤ 1 :=
          Real.exp_zero ▸ Real.exp_le_exp.mpr (by nlinarith [ht.1])
        simpa only [one_mul] using mul_le_mul hexp_le
          (cumInt_of_nonneg ht.1.le ▸ cumInt_mono hf_nonneg hf_int ht.2)
          (cumInt_of_nonneg ht.1.le ▸ cumInt_nonneg hf_nonneg t) zero_le_one
      have htail : α ^ 2 * (∫ t in Set.Ioi T₀, Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)) ≤
          L + ε₁ := by
        have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * t) (Set.Ioi 0) := by
          simpa only [pow_one] using integrableOn_exp_neg_mul_pow hα 1
        have hlin_int : IntegrableOn (fun t : ℝ ↦ (L + ε₁) * (Real.exp (-α * t) * t))
            (Set.Ioi 0) := h1.const_mul (L + ε₁)
        have hle_lin : (∫ t in Set.Ioi T₀, Real.exp (-α * t) * (∫ u in (0 : ℝ)..t, f u)) ≤
            ∫ t in Set.Ioi T₀, (L + ε₁) * (Real.exp (-α * t) * t) := by
          refine setIntegral_mono_on (hcum_int.mono_set (Set.Ioi_subset_Ioi hT₀_pos.le))
            (hlin_int.mono_set (Set.Ioi_subset_Ioi hT₀_pos.le)) measurableSet_Ioi fun t ht ↦ ?_
          simpa only [mul_left_comm] using
            mul_le_mul_of_nonneg_left (hT₀_tail t (Set.mem_Ioi.mp ht).le) (Real.exp_nonneg _)
        have hle_full : (∫ t in Set.Ioi T₀, (L + ε₁) * (Real.exp (-α * t) * t)) ≤
            ∫ t in Set.Ioi 0, (L + ε₁) * (Real.exp (-α * t) * t) := by
          refine setIntegral_mono_set hlin_int ?_
            (Eventually.of_forall (Set.Ioi_subset_Ioi hT₀_pos.le))
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
          exact mul_nonneg (by linarith) (mul_nonneg (Real.exp_nonneg _) (Set.mem_Ioi.mp ht).le)
        have hmul := mul_le_mul_of_nonneg_left (hle_lin.trans hle_full) (sq_nonneg α)
        refine hmul.trans_eq ?_
        rw [integral_const_mul, ← mul_assoc, mul_comm (α ^ 2), mul_assoc,
          sq_mul_integral_exp_neg_mul_id hα, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left hhead (sq_nonneg α)) htail
    have hcont : Continuous fun α : ℝ ↦ α ^ 2 * M₀ := (continuous_pow 2).mul continuous_const
    have htend : Tendsto (fun α : ℝ ↦ α ^ 2 * M₀) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev_all : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ENNReal.ofReal (α * ∫ t in Set.Ioi 0, Real.exp (-α * t) * f t) ≤
          ENNReal.ofReal (L + ε) := by
      filter_upwards [self_mem_nhdsWithin, htend.eventually (gt_mem_nhds hε₁)] with
        α (hα : 0 < α) hsmall
      have hb := h_bound α hα; dsimp only [ε₁] at hb hsmall
      exact ENNReal.ofReal_le_ofReal (by linarith)
    change limsup _ _ ≤ _; rw [limsup_eq]; exact sInf_le hev_all
  have hS_ne_top : S_lhs ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (h_eps 1 zero_lt_one) ENNReal.ofReal_lt_top)
  change S_lhs ≤ R; rw [← hR_eq, ← ENNReal.ofReal_toReal hS_ne_top]
  exact ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦
    ENNReal.toReal_le_of_le_ofReal (by linarith) (h_eps ε hε))

end LaplaceCesaro

/-! ### 3. Intended-Domain Non-Vacuity and Exact Benchmarks -/

section Benchmarks

/-- Countable-state unbounded-cost reset MDP on $S = \mathbb{N}$ with $A(s) = \mathrm{Bool}$:
resetting (`false`) incurs cost $s + 1$ and jumps to $0$, whereas continuing (`true`) incurs cost
$s + 2$ and jumps to $s + 1$, yielding $V_\beta(s) = s + (1 - \beta)^{-1}$ and $(g, h) = (1, s)$. -/
theorem exists_unboundedNatMDP_avgBellmanSol :
    let P : ℕ → Bool → ℕ → ℝ :=
      fun s a s' ↦ if a then (if s' = s + 1 then 1 else 0) else (if s' = 0 then 1 else 0)
    let c : ℕ → Bool → ℝ := fun s a ↦ if a then (s : ℝ) + 2 else (s : ℝ) + 1
    IsStateDepTransition (A := fun _ : ℕ ↦ Bool) P ∧
      (∀ β : ℝ, 0 < β → β < 1 →
        IsStateDepBellmanFixedPt (A := fun _ : ℕ ↦ Bool) P c β (fun s : ℕ ↦ (s : ℝ) + (1 - β)⁻¹)) ∧
      IsStateDepAvgBellmanSol (A := fun _ : ℕ ↦ Bool) P c 1 (fun s : ℕ ↦ (s : ℝ)) := by
  intro P c
  have hval : ∀ (β : ℝ) (v : ℕ → ℝ) (s : ℕ) (a : Bool),
      stateDepActionVal (A := fun _ : ℕ ↦ Bool) P c β v s a =
        if a then (s : ℝ) + 2 + β * v (s + 1) else (s : ℝ) + 1 + β * v 0 := fun β v s a ↦ by
    cases a <;> simp [stateDepActionVal_apply, P, c, ite_mul, tsum_ite_eq]
  refine ⟨⟨fun s a s' ↦ by dsimp only [P]; cases a <;> split_ifs <;> norm_num, fun s a ↦ ?_,
    fun s a ↦ by cases a <;> simp [P, tsum_ite_eq]⟩, ?_, ?_⟩
  · cases a
    · exact summable_of_ne_finset_zero (s := {0}) fun _ hs' ↦ by simp_all [P]
    · exact summable_of_ne_finset_zero (s := {s + 1}) fun _ hs' ↦ by simp_all [P]
  · intro β hβ0 hβ1 s; rw [stateDepBellmanOp_apply]
    have hpos : 0 < 1 - β := sub_pos.mpr hβ1
    have hinv : 1 + β * (1 - β)⁻¹ = (1 - β)⁻¹ := by field_simp [hpos.ne']; ring
    have hf : stateDepActionVal (A := fun _ : ℕ ↦ Bool) P c β
        (fun s' : ℕ ↦ (s' : ℝ) + (1 - β)⁻¹) s false = (s : ℝ) + (1 - β)⁻¹ := by
      rw [hval]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_add]; linarith
    refine le_antisymm ?_ (by dsimp only; rw [← hf]; exact Finset.inf'_le _ (Finset.mem_univ false))
    rw [Finset.le_inf'_iff]; intro a _; cases a
    · dsimp only; rw [hf]
    · dsimp only; rw [hval]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
  · rw [isStateDepAvgBellmanSol_iff]; intro s
    rw [stateDepAvgBellmanOp_apply, stateDepBellmanOp_apply]
    have hf : stateDepActionVal (A := fun _ : ℕ ↦ Bool) P c 1 (fun s' : ℕ ↦ (s' : ℝ)) s false =
        1 + (s : ℝ) := by rw [hval]; simp; ring
    refine le_antisymm ?_ (hf ▸ Finset.inf'_le _ (Finset.mem_univ false))
    rw [Finset.le_inf'_iff]; intro a _; cases a
    · rw [hf]
    · rw [hval]; simp only [↓reduceIte, one_mul, Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) s]

/-- Exact normalized Laplace transform evaluation on a constant rate $f(t) = c$ for $\alpha > 0$. -/
theorem mul_laplace_const_eq (c : ℝ) {α : ℝ} (hα : 0 < α) :
    α * (∫ t in Set.Ioi 0, Real.exp (-α * t) * c) = c := by
  rw [integral_mul_const]
  have hexp := integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  simp only [mul_zero, Real.exp_zero] at hexp; rw [hexp]; field_simp [hα.ne']

/-- Exact Laplace–Cesàro equality on a constant rate $f(t) = c$: both limsups equal `ofReal c`. -/
theorem limsup_ofReal_mul_laplace_const (c : ℝ) :
    limsup (fun α : ℝ ↦ ENNReal.ofReal (α * ∫ t in Set.Ioi 0, Real.exp (-α * t) * c))
        (nhdsWithin 0 (Set.Ioi 0)) = ENNReal.ofReal c ∧
      limsup (fun T : ℝ ↦ ENNReal.ofReal (T⁻¹ * ∫ _ in (0 : ℝ)..T, c)) atTop =
        ENNReal.ofReal c := by
  let _ : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  constructor
  · have hev : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ENNReal.ofReal (α * ∫ t in Set.Ioi 0, Real.exp (-α * t) * c) = ENNReal.ofReal c := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α); rw [mul_laplace_const_eq c hα]
    rw [limsup_congr hev, limsup_const]
  · have hev : ∀ᶠ T : ℝ in atTop,
        ENNReal.ofReal (T⁻¹ * ∫ _ in (0 : ℝ)..T, c) = ENNReal.ofReal c := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hT.ne', one_mul]
    rw [limsup_congr hev, limsup_const]

end Benchmarks
end ProbabilityTheory
