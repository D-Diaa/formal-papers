module

public import TauCeti.Probability.Renewal.Basic

/-!
# Random Walk Step Space, Descending Ladder Renewal, and Feller's Duality

This module formalizes the canonical real-valued random-walk step space, partial sums, trajectory
laws, first-passage stopping times into $[0, \infty)$ and $(-\infty, 0)$, descending ladder
pre-passage renewal functions, prefix-reversal involutions, and Feller's combinatorial
time-reversal duality on $\mathbb{R}^{\mathbb{N}}$:

- **Step space, partial sums, and trajectory laws**: the increment sequence space
  `ProbabilityTheory.WalkStepSpace` ($\mathbb{R}^{\mathbb{N}}$), countable product step law
  `ProbabilityTheory.walkStepLaw` ($\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$), partial sums
  `ProbabilityTheory.walkPartialSum` ($S_n$) and shifted partial sums
  `ProbabilityTheory.walkPartialSumFrom` ($S_n^{(x)} = x + S_n$), trajectory pushforward law
  `ProbabilityTheory.walkTrajectoryLaw` ($\mathbf{P}_x$), and compatibility of non-negative step
  partial sums with `TauCeti.Probability.arrival`.
- **First-passage stopping times and descending ladder renewal**: extended-natural-valued stopping
  times `ProbabilityTheory.walkFirstPassageNonneg` ($\tau^+$) and
  `ProbabilityTheory.walkFirstPassageNeg` ($\tau^-$), persistence events
  `ProbabilityTheory.walkPersistNegEvent` ($A_n^- = \{\tau^+ > n\}$) and
  `ProbabilityTheory.walkPersistNonnegEvent` ($A_n^+ = \{\tau^- > n\}$), pre-passage level events
  `ProbabilityTheory.descPrePassageEvent` ($E_n(u) = \{\tau^+ > n \wedge S_n \ge -u\}$), and the
  extended and real-valued descending ladder renewal functions
  `ProbabilityTheory.descLadderRenewalENNReal` ($R_{\mathrm{ext}}$) and
  `ProbabilityTheory.descLadderRenewal` ($R_{\mathrm{rw}}$), together with probability-measure
  instances, coordinate and first-step laws, vanishing on $(-\infty, 0)$, normalization at $0$,
  monotonicity, and lower bound $1$ on $[0, \infty)$.
- **Prefix reversal and Feller's time-reversal duality**: the coordinate involution
  `ProbabilityTheory.prefixRevIdx` ($\pi_n$) and trajectory involution
  `ProbabilityTheory.walkPrefixRev` ($T_n$), measure preservation of $\mathbf{P}_0$ under $T_n$,
  the reversed partial-sum identity $S_m(T_n \omega) = S_n(\omega) - S_{n - m}(\omega)$, strictly
  descending ladder events `ProbabilityTheory.strictDescLadderEvent` ($L_n^-(u)$), weak ascending
  ladder events `ProbabilityTheory.weakAscLadderEvent` ($L_n^+$), exact preimage identifications
  $T_n^{-1}(E_n(u)) = L_n^-(u)$ and $T_n^{-1}(A_n^+) = L_n^+$, and Feller's measure and series
  duality identities in both extended and real-valued measure.

## Main declarations

- `ProbabilityTheory.WalkStepSpace`, `ProbabilityTheory.walkStepLaw`,
  `ProbabilityTheory.walkPartialSum`, `ProbabilityTheory.walkPartialSumFrom`,
  `ProbabilityTheory.walkTrajectoryLaw`: canonical random-walk step space, product step law,
  partial sums, and trajectory law from $x \in \mathbb{R}$.
- `ProbabilityTheory.walkFirstPassageNonneg`, `ProbabilityTheory.walkFirstPassageNeg`,
  `ProbabilityTheory.walkPersistNegEvent`, `ProbabilityTheory.walkPersistNonnegEvent`,
  `ProbabilityTheory.descPrePassageEvent`, `ProbabilityTheory.descLadderRenewalENNReal`,
  `ProbabilityTheory.descLadderRenewal`: first-passage stopping times, persistence events,
  pre-passage occupation events, and descending ladder renewal functions.
- `ProbabilityTheory.prefixRevIdx`, `ProbabilityTheory.walkPrefixRev`,
  `ProbabilityTheory.strictDescLadderEvent`, `ProbabilityTheory.weakAscLadderEvent`: prefix-reversal
  maps and strict descending / weak ascending ladder events.
- `ProbabilityTheory.measurePreserving_walkPrefixRev`,
  `ProbabilityTheory.walkPartialSum_walkPrefixRev`,
  `ProbabilityTheory.preimage_walkPrefixRev_descPrePassageEvent`,
  `ProbabilityTheory.preimage_walkPrefixRev_walkPersistNonnegEvent`,
  `ProbabilityTheory.walkStepLaw_descPrePassageEvent_eq_strictDescLadderEvent`,
  `ProbabilityTheory.descLadderRenewalENNReal_eq_tsum_strictDescLadderEvent`,
  `ProbabilityTheory.walkStepLaw_walkPersistNonnegEvent_eq_weakAscLadderEvent`: measure-preserving
  prefix reversal and Feller's combinatorial time-reversal duality.
- `ProbabilityTheory.descLadderRenewalENNReal_dirac_neg_one_one`,
  `ProbabilityTheory.descLadderRenewal_dirac_neg_one_one`,
  `ProbabilityTheory.exists_mem_and_notMem_strictDescLadderEvent`,
  `ProbabilityTheory.exists_mem_and_notMem_weakAscLadderEvent`: Lean-only non-vacuity and explicit
  Dirac witnesses.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Step Space, Partial Sums, First-Passage Stopping Times, and Descending Ladder Renewal -/

section StepAndLadderDefs

/-- The canonical real-valued random-walk increment sequence space $\Omega_{\mathrm{step}} =
\mathbb{R}^{\mathbb{N}}$. -/
abbrev WalkStepSpace : Type := ℕ → ℝ

/-- The countable product measure $\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$ on
$\mathbb{R}^{\mathbb{N}}$ associated with a step measure $\nu$ on $\mathbb{R}$. -/
noncomputable def walkStepLaw (ν : Measure ℝ) : Measure WalkStepSpace :=
  Measure.infinitePi fun _ : ℕ ↦ ν

/-- Definitional unfolding of `ProbabilityTheory.walkStepLaw`. -/
lemma walkStepLaw_def (ν : Measure ℝ) :
    walkStepLaw ν = Measure.infinitePi fun _ : ℕ ↦ ν := by
  rfl

/-- Product step law for a Dirac point mass $\delta_a$ on $\mathbb{R}$. -/
@[simp]
lemma walkStepLaw_dirac (a : ℝ) :
    walkStepLaw (Measure.dirac a) = Measure.dirac (fun _ : ℕ ↦ a) := by
  simp [walkStepLaw_def]

/-- The $n$-th random-walk partial sum $S_n(\omega) = \sum_{k=0}^{n-1} \omega_k$ starting at $0$. -/
def walkPartialSum (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ω k

/-- Definitional unfolding of `ProbabilityTheory.walkPartialSum`. -/
lemma walkPartialSum_def (n : ℕ) (ω : ℕ → ℝ) :
    walkPartialSum n ω = ∑ k ∈ Finset.range n, ω k := by
  rfl

/-- At time $0$, the partial sum $S_0(\omega)$ vanishes identically. -/
@[simp, grind =]
lemma walkPartialSum_zero (ω : ℕ → ℝ) : walkPartialSum 0 ω = 0 := by
  simp [walkPartialSum_def]

/-- One-step recursion $S_{n+1}(\omega) = S_n(\omega) + \omega_n$ for random-walk partial sums. -/
@[simp, grind =]
lemma walkPartialSum_succ (n : ℕ) (ω : ℕ → ℝ) :
    walkPartialSum (n + 1) ω = walkPartialSum n ω + ω n := by
  simp [walkPartialSum_def, Finset.sum_range_succ]

/-- The first partial sum $S_1(\omega)$ equals the initial increment $\omega_0$. -/
@[grind =]
lemma walkPartialSum_one (ω : ℕ → ℝ) : walkPartialSum 1 ω = ω 0 := by
  simp [walkPartialSum_def]

/-- Partial sum of a constant increment sequence $\omega_k \equiv a$. -/
@[simp]
lemma walkPartialSum_const (n : ℕ) (a : ℝ) :
    walkPartialSum n (fun _ : ℕ ↦ a) = (n : ℝ) * a := by
  simp [walkPartialSum_def]

/-- Measurability of the $n$-th partial sum $S_n : \mathbb{R}^{\mathbb{N}} \to \mathbb{R}$. -/
@[fun_prop]
lemma measurable_walkPartialSum (n : ℕ) : Measurable (walkPartialSum n) := by
  rw [funext (walkPartialSum_def n)]
  fun_prop

/-- The $n$-th random-walk partial sum $S_n^{(x)}(\omega) = x + S_n(\omega)$ starting from initial
position $x \in \mathbb{R}$. -/
def walkPartialSumFrom (x : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  x + walkPartialSum n ω

/-- Pointwise evaluation of `ProbabilityTheory.walkPartialSumFrom`. -/
@[simp, grind =]
lemma walkPartialSumFrom_apply (x : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    walkPartialSumFrom x n ω = x + walkPartialSum n ω := by
  rfl

/-- Starting from $x = 0$ recovers `ProbabilityTheory.walkPartialSum`. -/
@[grind =]
lemma walkPartialSumFrom_zero (n : ℕ) (ω : ℕ → ℝ) :
    walkPartialSumFrom 0 n ω = walkPartialSum n ω := by
  simp

/-- Measurability of the trajectory map $\omega \mapsto (S_n^{(x)}(\omega))_{n \in \mathbb{N}}$ on
$\mathbb{R}^{\mathbb{N}}$. -/
lemma measurable_walkPartialSumFrom_pi (x : ℝ) :
    Measurable (fun (ω : ℕ → ℝ) (n : ℕ) ↦ walkPartialSumFrom x n ω) := by
  rw [measurable_pi_iff]
  intro n
  simp only [walkPartialSumFrom_apply]
  fun_prop

/-- The trajectory pushforward law $\mathbf{P}_x = (S^{(x)})_\# \mathbf{P}_0$ on
$\mathbb{R}^{\mathbb{N}}$ of the random walk starting at $x \in \mathbb{R}$ with step law $\nu$. -/
noncomputable def walkTrajectoryLaw (ν : Measure ℝ) (x : ℝ) : Measure (ℕ → ℝ) :=
  (walkStepLaw ν).map (fun ω n ↦ walkPartialSumFrom x n ω)

/-- Definitional unfolding of `ProbabilityTheory.walkTrajectoryLaw`. -/
lemma walkTrajectoryLaw_def (ν : Measure ℝ) (x : ℝ) :
    walkTrajectoryLaw ν x = (walkStepLaw ν).map (fun ω n ↦ walkPartialSumFrom x n ω) := by
  rfl

private lemma forall_not_iff_lt_sInf_walkPartialSum (P : ℝ → Prop) (n : ℕ) (ω : ℕ → ℝ) :
    (∀ m ∈ Finset.Icc 1 n, ¬ P (walkPartialSum m ω)) ↔
      (n : ℕ∞) < sInf {m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = m ∧ P (walkPartialSum k ω)} := by
  rw [lt_sInf_iff]
  constructor
  · intro h
    refine ⟨((n + 1 : ℕ) : ℕ∞), by exact_mod_cast Nat.lt_succ_self n, ?_⟩
    rintro m ⟨k, hk1, rfl, hkP⟩
    rw [Nat.cast_le]
    by_contra! hkn
    exact h k (Finset.mem_Icc.2 ⟨hk1, by omega⟩) hkP
  · rintro ⟨b, hnb, hb⟩ k hk hkP
    rw [Finset.mem_Icc] at hk
    have hbk : b ≤ (k : ℕ∞) := hb ⟨k, hk.1, rfl, hkP⟩
    have hnk : (n : ℕ∞) < (k : ℕ∞) := hnb.trans_le hbk
    rw [Nat.cast_lt] at hnk
    omega

/-- The first passage time $\tau^+(\omega) = \inf\{m \ge 1 : S_m(\omega) \ge 0\} \in \mathbb{N} \cup
\{\infty\}$ of the random walk into $[0, \infty)$. -/
noncomputable def walkFirstPassageNonneg (ω : ℕ → ℝ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = m ∧ 0 ≤ walkPartialSum k ω}

/-- Definitional unfolding of `ProbabilityTheory.walkFirstPassageNonneg`. -/
lemma walkFirstPassageNonneg_def (ω : ℕ → ℝ) :
    walkFirstPassageNonneg ω =
      sInf {m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = m ∧ 0 ≤ walkPartialSum k ω} := by
  rfl

/-- Every strict-step index makes $\tau^+(\omega) \ge 1$, so $0 < \tau^+(\omega)$ identically. -/
lemma zero_lt_walkFirstPassageNonneg (ω : ℕ → ℝ) : (0 : ℕ∞) < walkFirstPassageNonneg ω := by
  rw [walkFirstPassageNonneg_def, ← Nat.cast_zero,
    ← forall_not_iff_lt_sInf_walkPartialSum (fun x ↦ 0 ≤ x)]
  simp

/-- The first strict descending passage time $\tau^-(\omega) = \inf\{m \ge 1 : S_m(\omega) < 0\} \in
\mathbb{N} \cup \{\infty\}$ of the random walk into $(-\infty, 0)$. -/
noncomputable def walkFirstPassageNeg (ω : ℕ → ℝ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = m ∧ walkPartialSum k ω < 0}

/-- Definitional unfolding of `ProbabilityTheory.walkFirstPassageNeg`. -/
lemma walkFirstPassageNeg_def (ω : ℕ → ℝ) :
    walkFirstPassageNeg ω =
      sInf {m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = m ∧ walkPartialSum k ω < 0} := by
  rfl

/-- Every strict-step index makes $\tau^-(\omega) \ge 1$, so $0 < \tau^-(\omega)$ identically. -/
lemma zero_lt_walkFirstPassageNeg (ω : ℕ → ℝ) : (0 : ℕ∞) < walkFirstPassageNeg ω := by
  rw [walkFirstPassageNeg_def, ← Nat.cast_zero,
    ← forall_not_iff_lt_sInf_walkPartialSum (fun x ↦ x < 0)]
  simp

/-- The strict negative persistence event $A_n^- = \{\omega : \forall m \in \{1, \dots, n\},\,
S_m(\omega) < 0\}$. -/
def walkPersistNegEvent (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∀ m ∈ Finset.Icc 1 n, walkPartialSum m ω < 0}

/-- Definitional unfolding of `ProbabilityTheory.walkPersistNegEvent`. -/
lemma walkPersistNegEvent_def (n : ℕ) :
    walkPersistNegEvent n = {ω | ∀ m ∈ Finset.Icc 1 n, walkPartialSum m ω < 0} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.walkPersistNegEvent`. -/
@[simp, grind =]
lemma mem_walkPersistNegEvent_iff {n : ℕ} {ω : ℕ → ℝ} :
    ω ∈ walkPersistNegEvent n ↔ ∀ m ∈ Finset.Icc 1 n, walkPartialSum m ω < 0 := by
  rfl

/-- At $n = 0$, the negative persistence event $A_0^-$ is the entire space
$\mathbb{R}^{\mathbb{N}}$. -/
@[simp]
lemma walkPersistNegEvent_zero : walkPersistNegEvent 0 = Set.univ := by
  ext ω
  simp

/-- Exact stopping-time characterization $(n : \mathbb{N}\cup\{\infty\}) < \tau^+(\omega)$ of
membership in $A_n^-$. -/
lemma mem_walkPersistNegEvent_iff_lt_walkFirstPassageNonneg {n : ℕ} {ω : ℕ → ℝ} :
    ω ∈ walkPersistNegEvent n ↔ (n : ℕ∞) < walkFirstPassageNonneg ω := by
  rw [mem_walkPersistNegEvent_iff, walkFirstPassageNonneg_def,
    ← forall_not_iff_lt_sInf_walkPartialSum (fun x ↦ 0 ≤ x)]
  simp only [not_le]

/-- Exact stopping-time equality $A_n^- = \{\omega : \tau^+(\omega) > n\}$. -/
theorem walkPersistNegEvent_eq_lt_walkFirstPassageNonneg (n : ℕ) :
    walkPersistNegEvent n = {ω | (n : ℕ∞) < walkFirstPassageNonneg ω} := by
  ext ω
  exact mem_walkPersistNegEvent_iff_lt_walkFirstPassageNonneg

/-- Measurability of the negative persistence event $A_n^-$. -/
lemma measurableSet_walkPersistNegEvent (n : ℕ) : MeasurableSet (walkPersistNegEvent n) := by
  have h : walkPersistNegEvent n = ⋂ m ∈ Finset.Icc 1 n, {ω | walkPartialSum m ω < 0} := by
    ext ω
    simp
  rw [h]
  exact Finset.measurableSet_biInter _ fun m _ ↦
    measurableSet_lt (measurable_walkPartialSum m) measurable_const

/-- The weak non-negative persistence event $A_n^+ = \{\omega : \forall m \in \{1, \dots, n\},\,
S_m(\omega) \ge 0\}$. -/
def walkPersistNonnegEvent (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∀ m ∈ Finset.Icc 1 n, 0 ≤ walkPartialSum m ω}

/-- Definitional unfolding of `ProbabilityTheory.walkPersistNonnegEvent`. -/
lemma walkPersistNonnegEvent_def (n : ℕ) :
    walkPersistNonnegEvent n = {ω | ∀ m ∈ Finset.Icc 1 n, 0 ≤ walkPartialSum m ω} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.walkPersistNonnegEvent`. -/
@[simp, grind =]
lemma mem_walkPersistNonnegEvent_iff {n : ℕ} {ω : ℕ → ℝ} :
    ω ∈ walkPersistNonnegEvent n ↔ ∀ m ∈ Finset.Icc 1 n, 0 ≤ walkPartialSum m ω := by
  rfl

/-- At $n = 0$, the non-negative persistence event $A_0^+$ is the entire space
$\mathbb{R}^{\mathbb{N}}$. -/
@[simp]
lemma walkPersistNonnegEvent_zero : walkPersistNonnegEvent 0 = Set.univ := by
  ext ω
  simp

/-- Exact stopping-time characterization $(n : \mathbb{N}\cup\{\infty\}) < \tau^-(\omega)$ of
membership in $A_n^+$. -/
lemma mem_walkPersistNonnegEvent_iff_lt_walkFirstPassageNeg {n : ℕ} {ω : ℕ → ℝ} :
    ω ∈ walkPersistNonnegEvent n ↔ (n : ℕ∞) < walkFirstPassageNeg ω := by
  rw [mem_walkPersistNonnegEvent_iff, walkFirstPassageNeg_def,
    ← forall_not_iff_lt_sInf_walkPartialSum (fun x ↦ x < 0)]
  simp only [not_lt]

/-- Exact stopping-time equality $A_n^+ = \{\omega : \tau^-(\omega) > n\}$. -/
theorem walkPersistNonnegEvent_eq_lt_walkFirstPassageNeg (n : ℕ) :
    walkPersistNonnegEvent n = {ω | (n : ℕ∞) < walkFirstPassageNeg ω} := by
  ext ω
  exact mem_walkPersistNonnegEvent_iff_lt_walkFirstPassageNeg

/-- Measurability of the non-negative persistence event $A_n^+$. -/
lemma measurableSet_walkPersistNonnegEvent (n : ℕ) : MeasurableSet (walkPersistNonnegEvent n) := by
  have h : walkPersistNonnegEvent n = ⋂ m ∈ Finset.Icc 1 n, {ω | 0 ≤ walkPartialSum m ω} := by
    ext ω
    simp
  rw [h]
  exact Finset.measurableSet_biInter _ fun m _ ↦
    measurableSet_le measurable_const (measurable_walkPartialSum m)

/-- The descending pre-passage occupation event
$E_n(u) = \{\omega : \tau^+(\omega) > n \;\wedge\; S_n(\omega) \ge -u\}$. -/
def descPrePassageEvent (n : ℕ) (u : ℝ) : Set (ℕ → ℝ) :=
  {ω | (n : ℕ∞) < walkFirstPassageNonneg ω ∧ -u ≤ walkPartialSum n ω}

/-- Definitional unfolding of `ProbabilityTheory.descPrePassageEvent`. -/
lemma descPrePassageEvent_def (n : ℕ) (u : ℝ) :
    descPrePassageEvent n u =
      {ω | (n : ℕ∞) < walkFirstPassageNonneg ω ∧ -u ≤ walkPartialSum n ω} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.descPrePassageEvent`. -/
@[simp, grind =]
lemma mem_descPrePassageEvent_iff {n : ℕ} {u : ℝ} {ω : ℕ → ℝ} :
    ω ∈ descPrePassageEvent n u ↔
      (n : ℕ∞) < walkFirstPassageNonneg ω ∧ -u ≤ walkPartialSum n ω := by
  rfl

/-- Decomposition of $E_n(u)$ as $A_n^- \cap \{S_n \ge -u\}$. -/
lemma descPrePassageEvent_eq_walkPersistNegEvent_inter (n : ℕ) (u : ℝ) :
    descPrePassageEvent n u = walkPersistNegEvent n ∩ {ω | -u ≤ walkPartialSum n ω} := by
  rw [walkPersistNegEvent_eq_lt_walkFirstPassageNonneg, descPrePassageEvent_def]
  rfl

/-- Measurability of the pre-passage occupation event $E_n(u)$. -/
lemma measurableSet_descPrePassageEvent (n : ℕ) (u : ℝ) :
    MeasurableSet (descPrePassageEvent n u) := by
  rw [descPrePassageEvent_eq_walkPersistNegEvent_inter]
  exact (measurableSet_walkPersistNegEvent n).inter
    (measurableSet_le measurable_const (measurable_walkPartialSum n))

/-- The extended-valued descending ladder renewal function
$R_{\mathrm{ext}}(u) = \sum_{n=0}^\infty \mathbf{P}_0(E_n(u)) \in [0, \infty]$. -/
noncomputable def descLadderRenewalENNReal (ν : Measure ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, walkStepLaw ν (descPrePassageEvent n u)

/-- Evaluation of `ProbabilityTheory.descLadderRenewalENNReal` as a series of pre-passage
probabilities. -/
@[grind =]
lemma descLadderRenewalENNReal_apply (ν : Measure ℝ) (u : ℝ) :
    descLadderRenewalENNReal ν u = ∑' n : ℕ, walkStepLaw ν (descPrePassageEvent n u) := by
  rfl

/-- The real-valued descending ladder renewal function
$R_{\mathrm{rw}}(u) = (R_{\mathrm{ext}}(u))_{\mathbb{R}}$. -/
noncomputable def descLadderRenewal (ν : Measure ℝ) (u : ℝ) : ℝ :=
  (descLadderRenewalENNReal ν u).toReal

/-- Evaluation of `ProbabilityTheory.descLadderRenewal` via `ENNReal.toReal`. -/
@[grind =]
lemma descLadderRenewal_apply (ν : Measure ℝ) (u : ℝ) :
    descLadderRenewal ν u = (descLadderRenewalENNReal ν u).toReal := by
  rfl

end StepAndLadderDefs

/-! ### Structural Properties of Step Laws, Ladder Renewal, and Arrival Epoch Bridge -/

section StructuralProperties

/-- When $\nu$ is a probability measure on $\mathbb{R}$, the countable product step law
$\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$ is a probability measure on $\mathbb{R}^{\mathbb{N}}$. -/
instance instIsProbabilityMeasureWalkStepLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (walkStepLaw ν) := by
  rw [walkStepLaw_def]
  infer_instance

/-- When $\nu$ is a probability measure on $\mathbb{R}$, the trajectory pushforward law
$\mathbf{P}_x$ starting from any $x \in \mathbb{R}$ is a probability measure on
$\mathbb{R}^{\mathbb{N}}$. -/
instance instIsProbabilityMeasureWalkTrajectoryLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) : IsProbabilityMeasure (walkTrajectoryLaw ν x) := by
  rw [walkTrajectoryLaw_def]
  infer_instance

/-- Under $\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$ for a probability measure $\nu$, each coordinate
step $\omega \mapsto \omega_k$ has law $\nu$. -/
theorem hasLaw_eval_walkStepLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) ν (walkStepLaw ν) := by
  rw [walkStepLaw_def]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k).hasLaw

/-- Under $\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$ for a probability measure $\nu$, the first
partial sum $S_1$ has law $\nu$. -/
theorem hasLaw_walkPartialSum_one (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    HasLaw (walkPartialSum 1) ν (walkStepLaw ν) := by
  have heq : walkPartialSum 1 = fun ω : ℕ → ℝ ↦ ω 0 := by
    ext ω
    simp
  rw [heq]
  exact hasLaw_eval_walkStepLaw ν 0

/-- For $u < 0$, every descending pre-passage event $E_n(u)$ is empty. -/
lemma descPrePassageEvent_eq_empty_of_neg (n : ℕ) {u : ℝ} (hu : u < 0) :
    descPrePassageEvent n u = ∅ := by
  ext ω
  simp only [mem_descPrePassageEvent_iff, mem_empty_iff_false, iff_false, not_and]
  intro htau hlev
  rcases n with _ | n
  · rw [walkPartialSum_zero] at hlev
    linarith
  · have hpersist : ω ∈ walkPersistNegEvent (n + 1) :=
      mem_walkPersistNegEvent_iff_lt_walkFirstPassageNonneg.2 htau
    have hneg : walkPartialSum (n + 1) ω < 0 :=
      mem_walkPersistNegEvent_iff.1 hpersist (n + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    linarith

/-- For $u \ge 0$, the initial descending pre-passage event $E_0(u)$ is the entire step space
$\mathbb{R}^{\mathbb{N}}$. -/
lemma descPrePassageEvent_zero_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    descPrePassageEvent 0 u = Set.univ := by
  ext ω
  simp only [mem_descPrePassageEvent_iff, Nat.cast_zero, walkPartialSum_zero, mem_univ, iff_true]
  exact ⟨zero_lt_walkFirstPassageNonneg ω, by linarith⟩

/-- At level $u = 0$, every positive-step pre-passage event $E_{n+1}(0)$ is empty because
$S_{n+1}(\omega) < 0$ contradicts $S_{n+1}(\omega) \ge 0$. -/
@[simp]
lemma descPrePassageEvent_succ_zero (n : ℕ) : descPrePassageEvent (n + 1) 0 = ∅ := by
  ext ω
  simp only [mem_descPrePassageEvent_iff, neg_zero, mem_empty_iff_false, iff_false, not_and]
  intro htau hnonneg
  have hpersist : ω ∈ walkPersistNegEvent (n + 1) :=
    mem_walkPersistNegEvent_iff_lt_walkFirstPassageNonneg.2 htau
  have hneg : walkPartialSum (n + 1) ω < 0 :=
    mem_walkPersistNegEvent_iff.1 hpersist (n + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  exact hneg.not_ge hnonneg

/-- Monotonicity of $E_n(u)$ in the level parameter $u \in \mathbb{R}$. -/
lemma monotone_descPrePassageEvent (n : ℕ) : Monotone (descPrePassageEvent n) := by
  intro u v huv ω hω
  rw [mem_descPrePassageEvent_iff] at hω ⊢
  exact ⟨hω.1, by linarith [hω.2]⟩

/-- The extended descending ladder renewal function vanishes on $(-\infty, 0)$. -/
theorem descLadderRenewalENNReal_of_neg (ν : Measure ℝ) {u : ℝ} (hu : u < 0) :
    descLadderRenewalENNReal ν u = 0 := by
  rw [descLadderRenewalENNReal_apply]
  simp [descPrePassageEvent_eq_empty_of_neg _ hu]

/-- The real-valued descending ladder renewal function vanishes on $(-\infty, 0)$. -/
theorem descLadderRenewal_of_neg (ν : Measure ℝ) {u : ℝ} (hu : u < 0) :
    descLadderRenewal ν u = 0 := by
  rw [descLadderRenewal_apply, descLadderRenewalENNReal_of_neg ν hu, ENNReal.toReal_zero]

/-- For a probability measure $\nu$, $R_{\mathrm{ext}}(0) = 1$. -/
@[simp]
theorem descLadderRenewalENNReal_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    descLadderRenewalENNReal ν 0 = 1 := by
  rw [descLadderRenewalENNReal_apply, tsum_eq_single 0]
  · rw [descPrePassageEvent_zero_of_nonneg le_rfl, measure_univ]
  · intro n hn
    rcases n with _ | n
    · exact absurd rfl hn
    · simp

/-- For a probability measure $\nu$, $R_{\mathrm{rw}}(0) = 1$. -/
@[simp]
theorem descLadderRenewal_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    descLadderRenewal ν 0 = 1 := by
  rw [descLadderRenewal_apply, descLadderRenewalENNReal_zero ν, ENNReal.toReal_one]

/-- The extended descending ladder renewal function $R_{\mathrm{ext}}$ is monotone non-decreasing on
$\mathbb{R}$. -/
theorem monotone_descLadderRenewalENNReal (ν : Measure ℝ) :
    Monotone (descLadderRenewalENNReal ν) := by
  intro u v huv
  rw [descLadderRenewalENNReal_apply, descLadderRenewalENNReal_apply]
  exact tsum_le_tsum fun n ↦ measure_mono (monotone_descPrePassageEvent n huv)

/-- For a probability measure $\nu$ and every $u \ge 0$, $R_{\mathrm{ext}}(u) \ge 1$. -/
theorem one_le_descLadderRenewalENNReal (ν : Measure ℝ) [IsProbabilityMeasure ν] {u : ℝ}
    (hu : 0 ≤ u) : 1 ≤ descLadderRenewalENNReal ν u := by
  calc
    (1 : ℝ≥0∞) = descLadderRenewalENNReal ν 0 := (descLadderRenewalENNReal_zero ν).symm
    _ ≤ descLadderRenewalENNReal ν u := monotone_descLadderRenewalENNReal ν hu

/-- Compatibility between `ProbabilityTheory.walkPartialSum` on coerced non-negative random
increments $\xi : \mathbb{N} \to \Omega \to \mathbb{R}_{\ge 0}$ and
`TauCeti.Probability.arrival`. -/
theorem walkPartialSum_coe_nnreal_eq_arrival {Ω : Type*} (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    walkPartialSum n (fun k ↦ (ξ k ω : ℝ)) = (TauCeti.Probability.arrival ξ n ω : ℝ) := by
  rw [walkPartialSum_def, TauCeti.Probability.arrival_def]
  push_cast
  rfl

/-- Compatibility between `ProbabilityTheory.walkPartialSum` on a deterministic non-negative
increment sequence $\xi : \mathbb{N} \to \mathbb{R}_{\ge 0}$ and `TauCeti.Probability.arrival`. -/
theorem walkPartialSum_coe_nnreal_seq_eq_arrival (ξ : ℕ → ℝ≥0) (n : ℕ) :
    walkPartialSum n (fun k ↦ (ξ k : ℝ)) =
      (TauCeti.Probability.arrival (fun k (_ : Unit) ↦ ξ k) n () : ℝ) :=
  walkPartialSum_coe_nnreal_eq_arrival (fun k _ ↦ ξ k) n ()

/-- For any non-negative increment sequence $\xi : \mathbb{N} \to \mathbb{R}_{\ge 0}$, $S_n(\xi)$
coincides with the coerced $n$-th arrival sum $\sum_{k=0}^{n-1} \xi_k$. -/
theorem walkPartialSum_coe_nnreal_eq_sum (ξ : ℕ → ℝ≥0) (n : ℕ) :
    walkPartialSum n (fun k ↦ (ξ k : ℝ)) = ((∑ k ∈ Finset.range n, ξ k : ℝ≥0) : ℝ) := by
  rw [walkPartialSum_def]
  push_cast
  rfl

end StructuralProperties

/-! ### Prefix Reversal Involution and Feller's Time-Reversal Duality -/

section TimeReversalDuality

/-- The $n$-step prefix-reversal coordinate map $\pi_n : \mathbb{N} \to \mathbb{N}$ sending $i < n$
to $n - 1 - i$ and fixing $i \ge n$. -/
def prefixRevIdx (n i : ℕ) : ℕ :=
  if i < n then n - 1 - i else i

/-- Pointwise evaluation of `ProbabilityTheory.prefixRevIdx`. -/
@[simp, grind =]
lemma prefixRevIdx_apply (n i : ℕ) :
    prefixRevIdx n i = if i < n then n - 1 - i else i := by
  rfl

/-- The $n$-step prefix reversal $T_n : \mathbb{R}^{\mathbb{N}} \to \mathbb{R}^{\mathbb{N}}$
defined by $(T_n \omega)_i = \omega_{\pi_n(i)}$. -/
def walkPrefixRev (n : ℕ) (ω : ℕ → ℝ) (i : ℕ) : ℝ :=
  ω (prefixRevIdx n i)

/-- Coordinate evaluation of `ProbabilityTheory.walkPrefixRev`. -/
@[simp, grind =]
lemma walkPrefixRev_apply (n : ℕ) (ω : ℕ → ℝ) (i : ℕ) :
    walkPrefixRev n ω i = ω (prefixRevIdx n i) := by
  rfl

/-- For every $n \in \mathbb{N}$, the prefix-reversal index map $\pi_n$ is an involution on
$\mathbb{N}$. -/
theorem involutive_prefixRevIdx (n : ℕ) : Function.Involutive (prefixRevIdx n) := by
  intro i
  simp only [prefixRevIdx_apply]
  by_cases hi : i < n
  · have hlt : n - 1 - i < n := by omega
    simp only [hi, ↓reduceIte, hlt]
    omega
  · simp only [hi, ↓reduceIte]

/-- Applying `ProbabilityTheory.prefixRevIdx` twice returns the original index. -/
@[grind =]
lemma prefixRevIdx_prefixRevIdx (n i : ℕ) :
    prefixRevIdx n (prefixRevIdx n i) = i :=
  involutive_prefixRevIdx n i

/-- For every $n \in \mathbb{N}$, the step-space prefix reversal $T_n$ is an involution on
$\mathbb{R}^{\mathbb{N}}$. -/
theorem involutive_walkPrefixRev (n : ℕ) : Function.Involutive (walkPrefixRev n) := by
  intro ω
  ext i
  rw [walkPrefixRev_apply, walkPrefixRev_apply, involutive_prefixRevIdx n i]

/-- Applying `ProbabilityTheory.walkPrefixRev` twice returns the original step sequence. -/
@[simp]
lemma walkPrefixRev_walkPrefixRev (n : ℕ) (ω : ℕ → ℝ) :
    walkPrefixRev n (walkPrefixRev n ω) = ω :=
  involutive_walkPrefixRev n ω

/-- Measurability of the step-space prefix reversal $T_n : \mathbb{R}^{\mathbb{N}} \to
\mathbb{R}^{\mathbb{N}}$. -/
@[fun_prop]
theorem measurable_walkPrefixRev (n : ℕ) : Measurable (walkPrefixRev n) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (prefixRevIdx n i)

/-- Under $\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$ for a probability measure $\nu$ on $\mathbb{R}$,
the $n$-step prefix reversal $T_n$ is measure-preserving. -/
theorem measurePreserving_walkPrefixRev (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (walkPrefixRev n) (walkStepLaw ν) (walkStepLaw ν) := by
  refine ⟨measurable_walkPrefixRev n, ?_⟩
  rw [walkStepLaw_def]
  have heq : walkPrefixRev n = fun (ω : ℕ → ℝ) (i : ℕ) ↦ ω (prefixRevIdx n i) := by
    ext ω i
    rfl
  rw [heq]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ ν)
    (involutive_prefixRevIdx n).injective

/-- Partial sums of the reversed trajectory satisfy $S_m(T_n \omega) = S_n(\omega) -
S_{n - m}(\omega)$ for all $0 \le m \le n$. -/
theorem walkPartialSum_walkPrefixRev {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → ℝ) :
    walkPartialSum m (walkPrefixRev n ω) = walkPartialSum n ω - walkPartialSum (n - m) ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : m < n := Nat.lt_of_succ_le hmn
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    have hidx : n - 1 - m = n - (m + 1) := by omega
    rw [walkPartialSum_succ, ih hlt.le, walkPrefixRev_apply, prefixRevIdx_apply,
      ite_eq_left hlt, hsub, walkPartialSum_succ, hidx]
    ring

/-- The $n$-th partial sum is invariant under $T_n$: $S_n(T_n \omega) = S_n(\omega)$. -/
@[simp]
lemma walkPartialSum_self_walkPrefixRev (n : ℕ) (ω : ℕ → ℝ) :
    walkPartialSum n (walkPrefixRev n ω) = walkPartialSum n ω := by
  simp [walkPartialSum_walkPrefixRev (le_refl n)]

/-- The $n$-th strictly descending ladder event at level $u \in \mathbb{R}$:
$L_n^-(u) = \{\omega : (\forall k < n,\, S_n(\omega) < S_k(\omega)) \;\wedge\;
S_n(\omega) \ge -u\}$. -/
def strictDescLadderEvent (n : ℕ) (u : ℝ) : Set (ℕ → ℝ) :=
  {ω | (∀ k < n, walkPartialSum n ω < walkPartialSum k ω) ∧ -u ≤ walkPartialSum n ω}

/-- Definitional unfolding of `ProbabilityTheory.strictDescLadderEvent`. -/
lemma strictDescLadderEvent_def (n : ℕ) (u : ℝ) :
    strictDescLadderEvent n u =
      {ω | (∀ k < n, walkPartialSum n ω < walkPartialSum k ω) ∧ -u ≤ walkPartialSum n ω} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.strictDescLadderEvent`. -/
@[simp, grind =]
lemma mem_strictDescLadderEvent_iff {n : ℕ} {u : ℝ} {ω : ℕ → ℝ} :
    ω ∈ strictDescLadderEvent n u ↔
      (∀ k < n, walkPartialSum n ω < walkPartialSum k ω) ∧ -u ≤ walkPartialSum n ω := by
  rfl

/-- Measurability of the strictly descending ladder event $L_n^-(u)$. -/
lemma measurableSet_strictDescLadderEvent (n : ℕ) (u : ℝ) :
    MeasurableSet (strictDescLadderEvent n u) := by
  have h : strictDescLadderEvent n u =
      (⋂ k ∈ Finset.range n, {ω | walkPartialSum n ω < walkPartialSum k ω}) ∩
        {ω | -u ≤ walkPartialSum n ω} := by
    ext ω
    simp
  rw [h]
  exact (Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_lt (measurable_walkPartialSum n) (measurable_walkPartialSum k)).inter
    (measurableSet_le measurable_const (measurable_walkPartialSum n))

/-- The $n$-th weak ascending ladder event
$L_n^+ = \{\omega : \forall k \le n,\, S_k(\omega) \le S_n(\omega)\}$. -/
def weakAscLadderEvent (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∀ k ≤ n, walkPartialSum k ω ≤ walkPartialSum n ω}

/-- Definitional unfolding of `ProbabilityTheory.weakAscLadderEvent`. -/
lemma weakAscLadderEvent_def (n : ℕ) :
    weakAscLadderEvent n = {ω | ∀ k ≤ n, walkPartialSum k ω ≤ walkPartialSum n ω} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.weakAscLadderEvent`. -/
@[simp, grind =]
lemma mem_weakAscLadderEvent_iff {n : ℕ} {ω : ℕ → ℝ} :
    ω ∈ weakAscLadderEvent n ↔ ∀ k ≤ n, walkPartialSum k ω ≤ walkPartialSum n ω := by
  rfl

/-- Measurability of the weak ascending ladder event $L_n^+$. -/
lemma measurableSet_weakAscLadderEvent (n : ℕ) : MeasurableSet (weakAscLadderEvent n) := by
  have h : weakAscLadderEvent n =
      ⋂ k ∈ Finset.range (n + 1), {ω | walkPartialSum k ω ≤ walkPartialSum n ω} := by
    ext ω
    simp
  rw [h]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_le (measurable_walkPartialSum k) (measurable_walkPartialSum n)

/-- Preimage duality $T_n^{-1}(A_n^-) = \{\omega : \forall k < n,\, S_n(\omega) < S_k(\omega)\}$. -/
lemma preimage_walkPrefixRev_walkPersistNegEvent (n : ℕ) :
    walkPrefixRev n ⁻¹' walkPersistNegEvent n =
      {ω | ∀ k < n, walkPartialSum n ω < walkPartialSum k ω} := by
  ext ω
  simp only [Set.mem_preimage, mem_walkPersistNegEvent_iff, Finset.mem_Icc, mem_ofPred_eq]
  constructor
  · intro h k hkn
    have hm : 1 ≤ n - k ∧ n - k ≤ n := ⟨by omega, by omega⟩
    have hlt := h (n - k) hm
    rw [walkPartialSum_walkPrefixRev hm.2, show n - (n - k) = k by omega] at hlt
    linarith
  · intro h m hm
    rw [walkPartialSum_walkPrefixRev hm.2]
    have hlt := h (n - m) (by omega)
    linarith

/-- Exact preimage identification $T_n^{-1}(E_n(u)) = L_n^-(u)$ for Feller's descending ladder
duality. -/
theorem preimage_walkPrefixRev_descPrePassageEvent (n : ℕ) (u : ℝ) :
    walkPrefixRev n ⁻¹' descPrePassageEvent n u = strictDescLadderEvent n u := by
  ext ω
  rw [descPrePassageEvent_eq_walkPersistNegEvent_inter, preimage_inter, mem_inter_iff,
    preimage_walkPrefixRev_walkPersistNegEvent, mem_strictDescLadderEvent_iff]
  simp

/-- Exact preimage identification $T_n^{-1}(A_n^+) = L_n^+$ for Feller's weak ascending ladder
duality. -/
theorem preimage_walkPrefixRev_walkPersistNonnegEvent (n : ℕ) :
    walkPrefixRev n ⁻¹' walkPersistNonnegEvent n = weakAscLadderEvent n := by
  ext ω
  simp only [Set.mem_preimage, mem_walkPersistNonnegEvent_iff, Finset.mem_Icc,
    mem_weakAscLadderEvent_iff]
  constructor
  · intro h k hkn
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact le_rfl
    · have hm : 1 ≤ n - k ∧ n - k ≤ n := ⟨by omega, by omega⟩
      have hnonneg := h (n - k) hm
      rw [walkPartialSum_walkPrefixRev hm.2, show n - (n - k) = k by omega] at hnonneg
      linarith
  · intro h m hm
    rw [walkPartialSum_walkPrefixRev hm.2]
    have hle := h (n - m) (by omega)
    linarith

/-- **Feller's time-reversal duality (descending pre-passage vs. strict descending ladder)**:
under $\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$ for any Borel probability measure $\nu$ on
$\mathbb{R}$, $\mathbf{P}_0(E_n(u)) = \mathbf{P}_0(L_n^-(u))$. -/
theorem walkStepLaw_descPrePassageEvent_eq_strictDescLadderEvent (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (n : ℕ) (u : ℝ) :
    walkStepLaw ν (descPrePassageEvent n u) = walkStepLaw ν (strictDescLadderEvent n u) := by
  rw [← (measurePreserving_walkPrefixRev ν n).measure_preimage
    (measurableSet_descPrePassageEvent n u).nullMeasurableSet,
    preimage_walkPrefixRev_descPrePassageEvent]

/-- Real-valued probability form of Feller's descending ladder duality:
$\mathbf{P}_{0, \mathbb{R}}(E_n(u)) = \mathbf{P}_{0, \mathbb{R}}(L_n^-(u))$. -/
theorem walkStepLaw_real_descPrePassageEvent_eq_strictDescLadderEvent (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (n : ℕ) (u : ℝ) :
    (walkStepLaw ν).real (descPrePassageEvent n u) =
      (walkStepLaw ν).real (strictDescLadderEvent n u) := by
  simp only [measureReal_def, walkStepLaw_descPrePassageEvent_eq_strictDescLadderEvent]

/-- **Feller's series duality for the descending ladder renewal function**:
for any Borel probability measure $\nu$ on $\mathbb{R}$ and $u \in \mathbb{R}$,
$R_{\mathrm{ext}}(u) = \sum_{n=0}^\infty \mathbf{P}_0(L_n^-(u))$. -/
theorem descLadderRenewalENNReal_eq_tsum_strictDescLadderEvent (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (u : ℝ) :
    descLadderRenewalENNReal ν u = ∑' n : ℕ, walkStepLaw ν (strictDescLadderEvent n u) := by
  rw [descLadderRenewalENNReal_apply]
  exact tsum_congr fun n ↦ walkStepLaw_descPrePassageEvent_eq_strictDescLadderEvent ν n u

/-- Real-valued form of Feller's series duality for the descending ladder renewal function:
$R_{\mathrm{rw}}(u) = \bigl(\sum_{n=0}^\infty \mathbf{P}_0(L_n^-(u))\bigr)_{\mathbb{R}}$. -/
theorem descLadderRenewal_eq_toReal_tsum_strictDescLadderEvent (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (u : ℝ) :
    descLadderRenewal ν u = (∑' n : ℕ, walkStepLaw ν (strictDescLadderEvent n u)).toReal := by
  rw [descLadderRenewal_apply, descLadderRenewalENNReal_eq_tsum_strictDescLadderEvent]

/-- **Feller's time-reversal duality (non-negative persistence vs. weak ascending ladder)**:
under $\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$ for any Borel probability measure $\nu$ on
$\mathbb{R}$, $\mathbf{P}_0(A_n^+) = \mathbf{P}_0(L_n^+)$. -/
theorem walkStepLaw_walkPersistNonnegEvent_eq_weakAscLadderEvent (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (n : ℕ) :
    walkStepLaw ν (walkPersistNonnegEvent n) = walkStepLaw ν (weakAscLadderEvent n) := by
  rw [← (measurePreserving_walkPrefixRev ν n).measure_preimage
    (measurableSet_walkPersistNonnegEvent n).nullMeasurableSet,
    preimage_walkPrefixRev_walkPersistNonnegEvent]

/-- Real-valued probability form of Feller's weak ascending ladder duality:
$\mathbf{P}_{0, \mathbb{R}}(A_n^+) = \mathbf{P}_{0, \mathbb{R}}(L_n^+)$. -/
theorem walkStepLaw_real_walkPersistNonnegEvent_eq_weakAscLadderEvent (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (n : ℕ) :
    (walkStepLaw ν).real (walkPersistNonnegEvent n) =
      (walkStepLaw ν).real (weakAscLadderEvent n) := by
  simp only [measureReal_def, walkStepLaw_walkPersistNonnegEvent_eq_weakAscLadderEvent]

end TimeReversalDuality

/-! ### Explicit Dirac Computations and Non-Vacuity Witnesses -/

section Witnesses

/-- Under the Dirac step law $\delta_{-1}$, the extended descending ladder renewal function at
level $1$ equals $2$ (from epochs $n = 0$ and $n = 1$). -/
theorem descLadderRenewalENNReal_dirac_neg_one_one :
    descLadderRenewalENNReal (Measure.dirac (-1 : ℝ)) 1 = 2 := by
  rw [descLadderRenewalENNReal_apply, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair zero_ne_one, descPrePassageEvent_zero_of_nonneg (by norm_num),
      measure_univ, walkStepLaw_dirac,
      Measure.dirac_apply' _ (measurableSet_descPrePassageEvent 1 1)]
    have hmem : (fun _ : ℕ ↦ (-1 : ℝ)) ∈ descPrePassageEvent 1 1 := by
      rw [mem_descPrePassageEvent_iff, ← mem_walkPersistNegEvent_iff_lt_walkFirstPassageNonneg,
        mem_walkPersistNegEvent_iff]
      refine ⟨fun m hm ↦ ?_, by simp⟩
      have hm1 : m = 1 := by
        rw [Finset.mem_Icc] at hm
        omega
      subst hm1
      simp
    rw [Set.indicator_of_mem hmem]
    norm_num
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h2 : 2 ≤ n := by omega
    rw [walkStepLaw_dirac, Measure.dirac_apply' _ (measurableSet_descPrePassageEvent n 1)]
    have hnot : (fun _ : ℕ ↦ (-1 : ℝ)) ∉ descPrePassageEvent n 1 := by
      rw [mem_descPrePassageEvent_iff, walkPartialSum_const]
      rintro ⟨-, hlev⟩
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    simp [Set.indicator_of_notMem hnot]

/-- Under the Dirac step law $\delta_{-1}$, the real-valued descending ladder renewal function at
level $1$ equals $2$, witnessing finiteness of `ProbabilityTheory.descLadderRenewal` at positive
levels for downward-drifting steps. -/
theorem descLadderRenewal_dirac_neg_one_one :
    descLadderRenewal (Measure.dirac (-1 : ℝ)) 1 = 2 := by
  rw [descLadderRenewal_apply, descLadderRenewalENNReal_dirac_neg_one_one]
  norm_num

/-- Non-vacuity and non-tautology witness for `ProbabilityTheory.strictDescLadderEvent`: on
$\mathbb{R}^{\mathbb{N}}$, the constant $-1$ step sequence belongs to $L_1^-(1)$, whereas the
constant $1$ step sequence does not. -/
theorem exists_mem_and_notMem_strictDescLadderEvent :
    (∃ ω : ℕ → ℝ, ω ∈ strictDescLadderEvent 1 1) ∧
      ∃ ω : ℕ → ℝ, ω ∉ strictDescLadderEvent 1 1 := by
  refine ⟨⟨fun _ ↦ -1, ?_⟩, ⟨fun _ ↦ 1, ?_⟩⟩
  · rw [mem_strictDescLadderEvent_iff]
    refine ⟨fun k hk ↦ ?_, by simp⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  · rw [mem_strictDescLadderEvent_iff]
    rintro ⟨h, -⟩
    have h0 := h 0 zero_lt_one
    simp only [walkPartialSum_const, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] at h0
    linarith

/-- Non-vacuity and non-tautology witness for `ProbabilityTheory.weakAscLadderEvent`: on
$\mathbb{R}^{\mathbb{N}}$, the constant $1$ step sequence belongs to $L_1^+$, whereas the
constant $-1$ step sequence does not. -/
theorem exists_mem_and_notMem_weakAscLadderEvent :
    (∃ ω : ℕ → ℝ, ω ∈ weakAscLadderEvent 1) ∧
      ∃ ω : ℕ → ℝ, ω ∉ weakAscLadderEvent 1 := by
  refine ⟨⟨fun _ ↦ 1, ?_⟩, ⟨fun _ ↦ -1, ?_⟩⟩
  · rw [mem_weakAscLadderEvent_iff]
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hk1 : k = 1 := by omega
      subst hk1
      exact le_rfl
  · rw [mem_weakAscLadderEvent_iff]
    intro h
    have h0 := h 0 (Nat.zero_le 1)
    simp only [walkPartialSum_const, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] at h0
    linarith

end Witnesses

end ProbabilityTheory
