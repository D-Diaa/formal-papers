module

public import PaperLib.Computability.TMComputable.BusyBeaver
public import PaperLib.Computability.TMComputable.UnaryComputable

/-!
# Busy Beaver Domination and Uncomputability of Busy Beaver Growth Functions

This module connects unary Turing-machine computability (`FinitaryTM.ComputesUnary`,
`IsUnaryTMComputable`) with Radó's blank-input Busy Beaver functions
(`unaryFinitaryBusyBeaverSigma`, `finitaryBusyBeaverSigma`, `finitaryBusyBeaverShift`) via the
$(2x + m)$-work-state input-prepending simulation `prependUnaryInputTM`:

- Blank-input halting, time, and score evaluations for `prependUnaryInputTM`
  (`prependUnaryInputTM_haltsOnBlank_iff`, `prependUnaryInputTM_time_of_halts`,
  `FinitaryTM.ComputesUnary.prependUnaryInputTM_haltsOnBlankWithUnary`,
  `FinitaryTM.ComputesUnary.prependUnaryInputTM_time`,
  `FinitaryTM.ComputesUnary.prependUnaryInputTM_score`,
  `FinitaryTM.ComputesUnary.prependUnaryInputTM_unaryScore`).
- Quantitative Busy Beaver domination bounds for unary computation
  (`FinitaryTM.ComputesUnary.le_unaryFinitaryBusyBeaverSigma`,
  `FinitaryTM.ComputesUnary.le_finitaryBusyBeaverSigma`,
  `FinitaryTM.ComputesUnary.two_mul_add_evalTime_le_finitaryBusyBeaverShift`,
  `FinitaryTM.ComputesUnary.le_finitaryBusyBeaverShift`) and existential domination corollaries
  for `IsUnaryTMComputable` (`IsUnaryTMComputable.exists_forall_le_unaryFinitaryBusyBeaverSigma`,
  `IsUnaryTMComputable.exists_forall_le_finitaryBusyBeaverSigma`,
  `IsUnaryTMComputable.exists_forall_le_finitaryBusyBeaverShift`).
- General growth-rate uncomputability criteria
  (`not_isUnaryTMComputable_of_forall_exists_gt_unaryFinitaryBusyBeaverSigma`,
  `not_isUnaryTMComputable_of_forall_exists_gt_finitaryBusyBeaverSigma`,
  `not_isUnaryTMComputable_of_forall_exists_gt_finitaryBusyBeaverShift`), explicit uncomputable
  functions $n \mapsto \Sigma_{\mathrm{unary}}(3n) + 1$, $n \mapsto \Sigma(3n) + 1$, and
  $n \mapsto S(3n) + 1$ (`not_isUnaryTMComputable_unaryFinitaryBusyBeaverSigma_three_mul_add_one`,
  `not_isUnaryTMComputable_finitaryBusyBeaverSigma_three_mul_add_one`,
  `not_isUnaryTMComputable_finitaryBusyBeaverShift_three_mul_add_one`), and nontrivial positive
  and negative witnesses separating `IsUnaryTMComputable` on $\mathbb{N} \to \mathbb{N}$
  (`exists_isUnaryTMComputable`, `exists_not_isUnaryTMComputable`).

## Main declarations

- `prependUnaryInputTM_haltsOnBlank_iff`, `prependUnaryInputTM_time_of_halts`,
  `FinitaryTM.ComputesUnary.prependUnaryInputTM_haltsOnBlankWithUnary`,
  `FinitaryTM.ComputesUnary.prependUnaryInputTM_time`,
  `FinitaryTM.ComputesUnary.prependUnaryInputTM_score`,
  `FinitaryTM.ComputesUnary.prependUnaryInputTM_unaryScore`: blank-input halting, time, and score
  evaluations of `prependUnaryInputTM M x`.
- `FinitaryTM.ComputesUnary.le_unaryFinitaryBusyBeaverSigma`,
  `FinitaryTM.ComputesUnary.le_finitaryBusyBeaverSigma`,
  `FinitaryTM.ComputesUnary.two_mul_add_evalTime_le_finitaryBusyBeaverShift`,
  `FinitaryTM.ComputesUnary.le_finitaryBusyBeaverShift`: Busy Beaver upper bounds at state count
  $2x + m$ for any $m$-state machine computing $f$ in unary.
- `IsUnaryTMComputable.exists_forall_le_unaryFinitaryBusyBeaverSigma`,
  `IsUnaryTMComputable.exists_forall_le_finitaryBusyBeaverSigma`,
  `IsUnaryTMComputable.exists_forall_le_finitaryBusyBeaverShift`: existential Busy Beaver
  domination of every unary Turing-machine computable function.
- `not_isUnaryTMComputable_of_forall_exists_gt_unaryFinitaryBusyBeaverSigma`,
  `not_isUnaryTMComputable_of_forall_exists_gt_finitaryBusyBeaverSigma`,
  `not_isUnaryTMComputable_of_forall_exists_gt_finitaryBusyBeaverShift`: growth-rate criteria
  ruling out unary Turing-machine computability.
- `not_isUnaryTMComputable_unaryFinitaryBusyBeaverSigma_three_mul_add_one`,
  `not_isUnaryTMComputable_finitaryBusyBeaverSigma_three_mul_add_one`,
  `not_isUnaryTMComputable_finitaryBusyBeaverShift_three_mul_add_one`,
  `exists_isUnaryTMComputable`, `exists_not_isUnaryTMComputable`: explicit Busy Beaver
  uncomputable functions and separation of `IsUnaryTMComputable` on $\mathbb{N} \to \mathbb{N}$.
-/

public section

section PrependUnaryInputBlankScores

/-- The input-prepending machine `prependUnaryInputTM M x` halts on blank input if and only if
$M$ halts on $\widehat{x}$. -/
@[grind =]
theorem prependUnaryInputTM_haltsOnBlank_iff {m : ℕ} (M : FinitaryTM m) (x : ℕ) :
    (prependUnaryInputTM M x).HaltsOnBlank ↔ M.Halts (unaryTape x) := by
  rw [FinitaryTM.haltsOnBlank_iff_halts, prependUnaryInputTM_halts_iff]

/-- Whenever $M$ halts on $\widehat{x}$, the blank halting time of `prependUnaryInputTM M x`
equals $2x + M.\mathrm{evalTime}(\widehat{x})$. -/
theorem prependUnaryInputTM_time_of_halts {m : ℕ} {M : FinitaryTM m} {x : ℕ}
    (h : M.Halts (unaryTape x)) :
    (prependUnaryInputTM M x).time = 2 * x + M.evalTime (unaryTape x) := by
  rw [FinitaryTM.time_def, prependUnaryInputTM_evalTime_of_halts h]

/-- If an $m$-work-state machine $M$ computes $f : \mathbb{N} \to \mathbb{N}$ in unary, then for
every input $x \in \mathbb{N}$ the $(2x + m)$-work-state machine `prependUnaryInputTM M x` halts
on blank input with unary output. -/
theorem FinitaryTM.ComputesUnary.prependUnaryInputTM_haltsOnBlankWithUnary {m : ℕ}
    {M : FinitaryTM m} {f : ℕ → ℕ} (h : M.ComputesUnary f) (x : ℕ) :
    (prependUnaryInputTM M x).HaltsOnBlankWithUnary := by
  rcases (FinitaryTM.computesUnary_iff.mp h) x with ⟨k, hk, htape⟩
  refine ⟨2 * x + k, f x, ?_, ?_⟩
  · rw [FinitaryTM.haltsInStepsOnBlank_iff_haltsInSteps,
      prependUnaryInputTM_haltsInSteps_two_mul_add_iff]
    exact hk
  · rw [prependUnaryInputTM_evalSteps_two_mul_add, htape]

/-- If an $m$-work-state machine $M$ computes $f : \mathbb{N} \to \mathbb{N}$ in unary, then for
every input $x \in \mathbb{N}$ the blank halting time of `prependUnaryInputTM M x` equals
$2x + M.\mathrm{evalTime}(\widehat{x})$. -/
theorem FinitaryTM.ComputesUnary.prependUnaryInputTM_time {m : ℕ} {M : FinitaryTM m} {f : ℕ → ℕ}
    (h : M.ComputesUnary f) (x : ℕ) :
    (prependUnaryInputTM M x).time = 2 * x + M.evalTime (unaryTape x) :=
  prependUnaryInputTM_time_of_halts (h.halts x)

/-- If an $m$-work-state machine $M$ computes $f : \mathbb{N} \to \mathbb{N}$ in unary, then for
every input $x \in \mathbb{N}$ the blank-input ones-count score of `prependUnaryInputTM M x`
equals $f(x)$. -/
theorem FinitaryTM.ComputesUnary.prependUnaryInputTM_score {m : ℕ} {M : FinitaryTM m} {f : ℕ → ℕ}
    (h : M.ComputesUnary f) (x : ℕ) :
    (prependUnaryInputTM M x).score = f x := by
  rcases (FinitaryTM.computesUnary_iff.mp h) x with ⟨k, hk, htape⟩
  have hk' : (prependUnaryInputTM M x).HaltsInStepsOnBlank (2 * x + k) := by
    rw [FinitaryTM.haltsInStepsOnBlank_iff_haltsInSteps,
      prependUnaryInputTM_haltsInSteps_two_mul_add_iff]
    exact hk
  have htape' :
      ((prependUnaryInputTM M x).evalSteps (2 * x + k) (unaryTape 0)).tape = unaryTape (f x) := by
    rw [prependUnaryInputTM_evalSteps_two_mul_add, htape]
  exact (prependUnaryInputTM M x).score_eq_of_haltsInStepsOnBlank_unaryTape hk' htape'

/-- If an $m$-work-state machine $M$ computes $f : \mathbb{N} \to \mathbb{N}$ in unary, then for
every input $x \in \mathbb{N}$ the blank-input unary score of `prependUnaryInputTM M x` equals
$f(x)$. -/
theorem FinitaryTM.ComputesUnary.prependUnaryInputTM_unaryScore {m : ℕ} {M : FinitaryTM m}
    {f : ℕ → ℕ} (h : M.ComputesUnary f) (x : ℕ) :
    (prependUnaryInputTM M x).unaryScore = f x := by
  rcases (FinitaryTM.computesUnary_iff.mp h) x with ⟨k, hk, htape⟩
  have hk' : (prependUnaryInputTM M x).HaltsInStepsOnBlank (2 * x + k) := by
    rw [FinitaryTM.haltsInStepsOnBlank_iff_haltsInSteps,
      prependUnaryInputTM_haltsInSteps_two_mul_add_iff]
    exact hk
  have htape' :
      ((prependUnaryInputTM M x).evalSteps (2 * x + k) (unaryTape 0)).tape = unaryTape (f x) := by
    rw [prependUnaryInputTM_evalSteps_two_mul_add, htape]
  exact (prependUnaryInputTM M x).unaryScore_eq_of_haltsInStepsOnBlank_unaryTape hk' htape'

end PrependUnaryInputBlankScores

section BusyBeaverDomination

/-- If an $m$-work-state machine $M$ computes $f : \mathbb{N} \to \mathbb{N}$ in unary, then
$f(x) \le \Sigma_{\mathrm{unary}}(2x + m)$ for every $x \in \mathbb{N}$. -/
theorem FinitaryTM.ComputesUnary.le_unaryFinitaryBusyBeaverSigma {m : ℕ} {M : FinitaryTM m}
    {f : ℕ → ℕ} (h : M.ComputesUnary f) (x : ℕ) :
    f x ≤ unaryFinitaryBusyBeaverSigma (2 * x + m) := by
  rw [← h.prependUnaryInputTM_unaryScore x]
  exact unaryScore_le_unaryFinitaryBusyBeaverSigma (prependUnaryInputTM M x)

/-- If an $m$-work-state machine $M$ computes $f : \mathbb{N} \to \mathbb{N}$ in unary, then
$f(x) \le \Sigma(2x + m)$ for every $x \in \mathbb{N}$. -/
theorem FinitaryTM.ComputesUnary.le_finitaryBusyBeaverSigma {m : ℕ} {M : FinitaryTM m} {f : ℕ → ℕ}
    (h : M.ComputesUnary f) (x : ℕ) :
    f x ≤ finitaryBusyBeaverSigma (2 * x + m) :=
  (h.le_unaryFinitaryBusyBeaverSigma x).trans
    (unaryFinitaryBusyBeaverSigma_le_finitaryBusyBeaverSigma (2 * x + m))

/-- If an $m$-work-state machine $M$ computes $f : \mathbb{N} \to \mathbb{N}$ in unary, then
$2x + M.\mathrm{evalTime}(\widehat{x}) \le S(2x + m)$ for every $x \in \mathbb{N}$. -/
theorem FinitaryTM.ComputesUnary.two_mul_add_evalTime_le_finitaryBusyBeaverShift {m : ℕ}
    {M : FinitaryTM m} {f : ℕ → ℕ} (h : M.ComputesUnary f) (x : ℕ) :
    2 * x + M.evalTime (unaryTape x) ≤ finitaryBusyBeaverShift (2 * x + m) := by
  rw [← h.prependUnaryInputTM_time x]
  exact time_le_finitaryBusyBeaverShift (prependUnaryInputTM M x)

/-- If an $m$-work-state machine $M$ computes $f : \mathbb{N} \to \mathbb{N}$ in unary, then
$f(x) \le S(2x + m)$ for every $x \in \mathbb{N}$. -/
theorem FinitaryTM.ComputesUnary.le_finitaryBusyBeaverShift {m : ℕ} {M : FinitaryTM m} {f : ℕ → ℕ}
    (h : M.ComputesUnary f) (x : ℕ) :
    f x ≤ finitaryBusyBeaverShift (2 * x + m) :=
  (h.le_finitaryBusyBeaverSigma x).trans
    (finitaryBusyBeaverSigma_le_finitaryBusyBeaverShift (2 * x + m))

/-- Every unary Turing-machine computable function $f : \mathbb{N} \to \mathbb{N}$ is bounded
above by $\Sigma_{\mathrm{unary}}(2x + m)$ for some fixed state count $m \in \mathbb{N}$ and all
inputs $x \in \mathbb{N}$. -/
theorem IsUnaryTMComputable.exists_forall_le_unaryFinitaryBusyBeaverSigma {f : ℕ → ℕ}
    (hf : IsUnaryTMComputable f) :
    ∃ m : ℕ, ∀ x : ℕ, f x ≤ unaryFinitaryBusyBeaverSigma (2 * x + m) := by
  rcases isUnaryTMComputable_iff.mp hf with ⟨m, M, hM⟩
  exact ⟨m, hM.le_unaryFinitaryBusyBeaverSigma⟩

/-- Every unary Turing-machine computable function $f : \mathbb{N} \to \mathbb{N}$ is bounded
above by $\Sigma(2x + m)$ for some fixed state count $m \in \mathbb{N}$ and all inputs
$x \in \mathbb{N}$. -/
theorem IsUnaryTMComputable.exists_forall_le_finitaryBusyBeaverSigma {f : ℕ → ℕ}
    (hf : IsUnaryTMComputable f) :
    ∃ m : ℕ, ∀ x : ℕ, f x ≤ finitaryBusyBeaverSigma (2 * x + m) := by
  rcases isUnaryTMComputable_iff.mp hf with ⟨m, M, hM⟩
  exact ⟨m, hM.le_finitaryBusyBeaverSigma⟩

/-- Every unary Turing-machine computable function $f : \mathbb{N} \to \mathbb{N}$ is bounded
above by $S(2x + m)$ for some fixed state count $m \in \mathbb{N}$ and all inputs
$x \in \mathbb{N}$. -/
theorem IsUnaryTMComputable.exists_forall_le_finitaryBusyBeaverShift {f : ℕ → ℕ}
    (hf : IsUnaryTMComputable f) :
    ∃ m : ℕ, ∀ x : ℕ, f x ≤ finitaryBusyBeaverShift (2 * x + m) := by
  rcases isUnaryTMComputable_iff.mp hf with ⟨m, M, hM⟩
  exact ⟨m, hM.le_finitaryBusyBeaverShift⟩

end BusyBeaverDomination

section BusyBeaverUncomputability

/-- Any total function $g : \mathbb{N} \to \mathbb{N}$ exceeding $\Sigma_{\mathrm{unary}}(2x + m)$
for every $m \in \mathbb{N}$ at some input $x \in \mathbb{N}$ is not unary Turing-machine
computable. -/
theorem not_isUnaryTMComputable_of_forall_exists_gt_unaryFinitaryBusyBeaverSigma {g : ℕ → ℕ}
    (hg : ∀ m : ℕ, ∃ x : ℕ, unaryFinitaryBusyBeaverSigma (2 * x + m) < g x) :
    ¬ IsUnaryTMComputable g := by
  intro hg_comp
  rcases hg_comp.exists_forall_le_unaryFinitaryBusyBeaverSigma with ⟨m, hm⟩
  rcases hg m with ⟨x, hx⟩
  exact Nat.not_lt.mpr (hm x) hx

/-- Any total function $g : \mathbb{N} \to \mathbb{N}$ that exceeds $\Sigma(2x + m)$ for every
$m \in \mathbb{N}$ at some input $x \in \mathbb{N}$ is not unary Turing-machine computable. -/
theorem not_isUnaryTMComputable_of_forall_exists_gt_finitaryBusyBeaverSigma {g : ℕ → ℕ}
    (hg : ∀ m : ℕ, ∃ x : ℕ, finitaryBusyBeaverSigma (2 * x + m) < g x) :
    ¬ IsUnaryTMComputable g := by
  intro hg_comp
  rcases hg_comp.exists_forall_le_finitaryBusyBeaverSigma with ⟨m, hm⟩
  rcases hg m with ⟨x, hx⟩
  exact Nat.not_lt.mpr (hm x) hx

/-- Any total function $g : \mathbb{N} \to \mathbb{N}$ that exceeds $S(2x + m)$ for every
$m \in \mathbb{N}$ at some input $x \in \mathbb{N}$ is not unary Turing-machine computable. -/
theorem not_isUnaryTMComputable_of_forall_exists_gt_finitaryBusyBeaverShift {g : ℕ → ℕ}
    (hg : ∀ m : ℕ, ∃ x : ℕ, finitaryBusyBeaverShift (2 * x + m) < g x) :
    ¬ IsUnaryTMComputable g := by
  intro hg_comp
  rcases hg_comp.exists_forall_le_finitaryBusyBeaverShift with ⟨m, hm⟩
  rcases hg m with ⟨x, hx⟩
  exact Nat.not_lt.mpr (hm x) hx

/-- The total function $n \mapsto \Sigma_{\mathrm{unary}}(3n) + 1$ is not unary Turing-machine
computable. -/
theorem not_isUnaryTMComputable_unaryFinitaryBusyBeaverSigma_three_mul_add_one :
    ¬ IsUnaryTMComputable (fun n ↦ unaryFinitaryBusyBeaverSigma (3 * n) + 1) := by
  apply not_isUnaryTMComputable_of_forall_exists_gt_unaryFinitaryBusyBeaverSigma
  intro m
  refine ⟨m, ?_⟩
  have hmul : 2 * m + m = 3 * m := by omega
  rw [hmul]
  exact Nat.lt_succ_self (unaryFinitaryBusyBeaverSigma (3 * m))

/-- The total function $n \mapsto \Sigma(3n) + 1$ is not unary Turing-machine computable. -/
theorem not_isUnaryTMComputable_finitaryBusyBeaverSigma_three_mul_add_one :
    ¬ IsUnaryTMComputable (fun n ↦ finitaryBusyBeaverSigma (3 * n) + 1) := by
  apply not_isUnaryTMComputable_of_forall_exists_gt_finitaryBusyBeaverSigma
  intro m
  refine ⟨m, ?_⟩
  have hmul : 2 * m + m = 3 * m := by omega
  rw [hmul]
  exact Nat.lt_succ_self (finitaryBusyBeaverSigma (3 * m))

/-- The total function $n \mapsto S(3n) + 1$ is not unary Turing-machine computable. -/
theorem not_isUnaryTMComputable_finitaryBusyBeaverShift_three_mul_add_one :
    ¬ IsUnaryTMComputable (fun n ↦ finitaryBusyBeaverShift (3 * n) + 1) := by
  apply not_isUnaryTMComputable_of_forall_exists_gt_finitaryBusyBeaverShift
  intro m
  refine ⟨m, ?_⟩
  have hmul : 2 * m + m = 3 * m := by omega
  rw [hmul]
  exact Nat.lt_succ_self (finitaryBusyBeaverShift (3 * m))

/-- Non-vacuity witness on the nontrivial function space $\mathbb{N} \to \mathbb{N}$: there exists
a total numerical function that is unary Turing-machine computable. -/
theorem exists_isUnaryTMComputable : ∃ f : ℕ → ℕ, IsUnaryTMComputable f :=
  ⟨id, isUnaryTMComputable_id⟩

/-- Non-tautology witness on the nontrivial function space $\mathbb{N} \to \mathbb{N}$: there
exists a total numerical function that is not unary Turing-machine computable. -/
theorem exists_not_isUnaryTMComputable : ∃ f : ℕ → ℕ, ¬ IsUnaryTMComputable f :=
  ⟨fun n ↦ finitaryBusyBeaverSigma (3 * n) + 1,
    not_isUnaryTMComputable_finitaryBusyBeaverSigma_three_mul_add_one⟩

end BusyBeaverUncomputability
