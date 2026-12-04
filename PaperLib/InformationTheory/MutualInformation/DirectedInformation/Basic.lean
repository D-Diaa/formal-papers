module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import PaperLib.InformationTheory.KullbackLeibler.ConditionalChainRules

/-!
# Directed Information with Forward Channel Delays: Definitions and Basic Properties

This module defines measure-theoretic directed information with arbitrary non-negative forward
channel delays on discrete-time stochastic processes valued in standard Borel spaces, built directly
on conditional mutual information (`InformationTheory.condMutualInfoRV`).

For discrete-time processes $X = (X(t))_{t \ge 1}$ and $Y = (Y(t))_{t \ge 1}$ and a forward delay
function $d : \mathbb{N} \to \mathbb{N}$, the $k$-horizon delayed directed information is
$$I_d(X^k \to Y^k) = \sum_{i = 1}^k I_P\bigl(Y(i);\, X^{i \dot{-} d(i)} \mid Y^{i - 1}\bigr)
\in [0, \infty],$$
specializing at $d \equiv 0$ to Massey's directed information $I(X^k \to Y^k)$. Alongside
$I_d(X^k \to Y^k)$, we formalize conditioned directed information $I_d(X^k \to Y^k \mid Z)$ and
Kramer's causally-conditioned directed information $I_{d_X, d_Z}(X^k \to Y^k \parallel Z^k)$,
together with delay antitonicity, trajectory mutual-information upper bounds, and vanishing
criteria.

## Main definitions

* `PaperLib.InformationTheory.signalPrefix`, `PaperLib.InformationTheory.signalPrefixRestrict`,
  `PaperLib.InformationTheory.prefixSnocEquiv`, `PaperLib.InformationTheory.prefixProdEquiv`:
  $1$-indexed $m$-step process prefixes $X^m = (X(1), \ldots, X(m))$ with time-varying signal
  spaces, coordinate truncation, and measurable splitting/pairing equivalences.
* `PaperLib.InformationTheory.zeroConsPrefixSeq`, `PaperLib.InformationTheory.zeroConsProcess`:
  one-step causal shift $y_0 * Y$ and its $m$-step prefix $(y_0, Y(1), \ldots, Y(m - 1))$.
* `PaperLib.InformationTheory.directedInfo`, `PaperLib.InformationTheory.masseyDirectedInfo`,
  `PaperLib.InformationTheory.condDirectedInfo`,
  `PaperLib.InformationTheory.causallyCondDirectedInfo`: delayed directed information, Massey's
  zero-delay directed information, conditioned directed information, and Kramer's
  causally-conditioned directed information.

## Main results

* `PaperLib.InformationTheory.signalPrefix_def`, `PaperLib.InformationTheory.signalPrefix_apply`,
  `PaperLib.InformationTheory.measurable_signalPrefix`,
  `PaperLib.InformationTheory.prefixSnocEquiv_apply`,
  `PaperLib.InformationTheory.prefixSnocEquiv_symm_apply`,
  `PaperLib.InformationTheory.prefixProdEquiv_apply`,
  `PaperLib.InformationTheory.prefixProdEquiv_symm_apply`,
  `PaperLib.InformationTheory.zeroConsProcess_one`,
  `PaperLib.InformationTheory.zeroConsProcess_of_ne_one`,
  `PaperLib.InformationTheory.signalPrefix_zeroConsProcess_eq`: unfolding, measurability, and
  causal-shift identities for process prefixes.
* `PaperLib.InformationTheory.directedInfo_anti_delay`,
  `PaperLib.InformationTheory.condDirectedInfo_anti_delay`,
  `PaperLib.InformationTheory.causallyCondDirectedInfo_anti_delay_left`: antitonicity in forward
  channel delay.
* `PaperLib.InformationTheory.condMutualInfoRV_signalPrefix_eq_sum`,
  `PaperLib.InformationTheory.mutualInfoRV_signalPrefix_eq_sum`,
  `PaperLib.InformationTheory.condDirectedInfo_le_condMutualInfoRV`,
  `PaperLib.InformationTheory.directedInfo_le_mutualInfoRV`,
  `PaperLib.InformationTheory.masseyDirectedInfo_le_mutualInfoRV`: chain-rule telescoping of
  trajectory mutual information and causal upper bounds.
* `PaperLib.InformationTheory.directedInfo_eq_zero_of_le_delay`,
  `PaperLib.InformationTheory.directedInfo_eq_zero_of_indepFun`,
  `PaperLib.InformationTheory.directedInfo_eq_zero_of_condIndepFun`,
  `PaperLib.InformationTheory.causallyCondDirectedInfo_eq_zero_of_condIndepFun`,
  `PaperLib.InformationTheory.directedInfo_eq_zero_of_comp`: vanishing criteria under large
  delays, independence, conditional independence, and deterministic transitions.

## References

* J. L. Massey and P. C. Massey, *Conservation of mutual and directed information*, Proc. ISIT
  2005, `doi:10.1109/isit.2005.1523313`.
* S. Tatikonda and S. K. Mitter, *The Capacity of Channels With Feedback*, IEEE Trans. Inf.
  Theory 55 (2009), `doi:10.1109/tit.2008.2008147`.
* C. J. Quinn, N. Kiyavash, and T. P. Coleman, *Directed Information Graphs*, IEEE Trans. Inf.
  Theory 61 (2015), `doi:10.1109/tit.2015.2478440`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience
  (2006), `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9.
-/

public section

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

section ProcessPrefixes

/-- The $1$-indexed $m$-step prefix $(X(1), \ldots, X(m))$ of a discrete-time stochastic process
$X = (X(t))_{t \ge 1}$ with possibly time-varying state spaces $\alpha(t)$. For $m = 0$, this is
the empty tuple on `Fin 0`. -/
def signalPrefix {Ω : Type*} {α : ℕ → Type*} (X : (t : ℕ) → Ω → α t) (m : ℕ) (ω : Ω) :
    (j : Fin m) → α (j.1 + 1) :=
  fun j ↦ X (j.1 + 1) ω

/-- Definitional unfolding of `signalPrefix`. -/
theorem signalPrefix_def {Ω : Type*} {α : ℕ → Type*} (X : (t : ℕ) → Ω → α t) (m : ℕ) (ω : Ω) :
    signalPrefix X m ω = fun j : Fin m ↦ X (j.1 + 1) ω :=
  (rfl)

/-- Coordinate evaluation of `signalPrefix`. -/
@[simp, grind =]
theorem signalPrefix_apply {Ω : Type*} {α : ℕ → Type*} (X : (t : ℕ) → Ω → α t) (m : ℕ) (ω : Ω)
    (j : Fin m) : signalPrefix X m ω j = X (j.1 + 1) ω :=
  (rfl)

/-- The $m$-step process prefix `signalPrefix X m` is measurable whenever each coordinate $X(t)$
is measurable. -/
@[fun_prop]
theorem measurable_signalPrefix {Ω : Type*} {α : ℕ → Type*} [MeasurableSpace Ω]
    [∀ t, MeasurableSpace (α t)] {X : (t : ℕ) → Ω → α t} (hX : ∀ t, Measurable (X t)) (m : ℕ) :
    Measurable (signalPrefix X m) :=
  (measurable_pi_iff (g := signalPrefix X m)).2 fun j ↦ hX (j.1 + 1)

/-- Truncation of an $n$-step process trajectory to its first $m$ coordinates ($m \le n$). -/
def signalPrefixRestrict {α : ℕ → Type*} {m n : ℕ} (hmn : m ≤ n)
    (x : (j : Fin n) → α (j.1 + 1)) : (j : Fin m) → α (j.1 + 1) :=
  fun j ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩

/-- Coordinate evaluation of `signalPrefixRestrict`. -/
@[simp, grind =]
theorem signalPrefixRestrict_apply {α : ℕ → Type*} {m n : ℕ} (hmn : m ≤ n)
    (x : (j : Fin n) → α (j.1 + 1)) (j : Fin m) :
    signalPrefixRestrict hmn x j = x ⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩ :=
  (rfl)

/-- `signalPrefixRestrict` is measurable. -/
@[fun_prop]
theorem measurable_signalPrefixRestrict {α : ℕ → Type*} [∀ t, MeasurableSpace (α t)] {m n : ℕ}
    (hmn : m ≤ n) : Measurable (signalPrefixRestrict (α := α) hmn) :=
  (measurable_pi_iff (g := signalPrefixRestrict (α := α) hmn)).2 fun j ↦
    measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩ : Fin n)

/-- Restricting an $n$-step prefix to $m \le n$ coordinates recovers the $m$-step prefix. -/
@[simp]
theorem signalPrefixRestrict_comp_signalPrefix {Ω : Type*} {α : ℕ → Type*}
    (X : (t : ℕ) → Ω → α t) {m n : ℕ} (hmn : m ≤ n) :
    signalPrefixRestrict hmn ∘ signalPrefix X n = signalPrefix X m :=
  (rfl)

/-- Canonical measurable bijection identifying an $(m + 1)$-step trajectory
$(x_1, \ldots, x_{m + 1})$ with $(x_{m + 1}, (x_1, \ldots, x_m))$. -/
def prefixSnocEquiv (α : ℕ → Type*) [∀ t, MeasurableSpace (α t)] (m : ℕ) :
    ((j : Fin (m + 1)) → α (j.1 + 1)) ≃ᵐ
      α (m + 1) × ((j : Fin m) → α (j.1 + 1)) where
  toFun x := (x (Fin.last m), fun j ↦ x j.castSucc)
  invFun p := Fin.lastCases p.1 p.2
  left_inv x := by
    ext j
    refine Fin.lastCases ?_ ?_ j <;> simp
  right_inv p := by
    rcases p with ⟨xlast, xpref⟩
    ext
    · simp
    · simp
  measurable_toFun :=
    (measurable_pi_apply (Fin.last m)).prodMk
      ((measurable_pi_iff (g := fun (x : (j : Fin (m + 1)) → α (j.1 + 1)) (j : Fin m) ↦
        x j.castSucc)).2 fun j ↦ measurable_pi_apply j.castSucc)
  measurable_invFun := by
    refine (measurable_pi_iff (g := fun p : α (m + 1) × ((j : Fin m) → α (j.1 + 1)) ↦
      Fin.lastCases (motive := fun j : Fin (m + 1) ↦ α (j.1 + 1)) p.1 p.2)).2 fun j ↦ ?_
    refine Fin.lastCases ?_ ?_ j
    · simpa using measurable_fst
    · intro i
      simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
      exact (@measurable_pi_apply (Fin m) (fun k : Fin m ↦ α (k.1 + 1)) _ i).comp measurable_snd

/-- Unfolding of `prefixSnocEquiv` on an $(m + 1)$-step trajectory. -/
theorem prefixSnocEquiv_apply (α : ℕ → Type*) [∀ t, MeasurableSpace (α t)] (m : ℕ)
    (x : (j : Fin (m + 1)) → α (j.1 + 1)) :
    prefixSnocEquiv α m x = (x (Fin.last m), fun j : Fin m ↦ x j.castSucc) :=
  (rfl)

/-- Unfolding of `(prefixSnocEquiv α m).symm`. -/
theorem prefixSnocEquiv_symm_apply (α : ℕ → Type*) [∀ t, MeasurableSpace (α t)] (m : ℕ)
    (p : α (m + 1) × ((j : Fin m) → α (j.1 + 1))) :
    (prefixSnocEquiv α m).symm p = Fin.lastCases p.1 p.2 :=
  (rfl)

/-- Applying `prefixSnocEquiv` to `signalPrefix X (m + 1)` splits off $(X(m + 1), X^m)$. -/
@[simp]
theorem prefixSnocEquiv_signalPrefix {Ω : Type*} {α : ℕ → Type*} [∀ t, MeasurableSpace (α t)]
    (X : (t : ℕ) → Ω → α t) (m : ℕ) (ω : Ω) :
    prefixSnocEquiv α m (signalPrefix X (m + 1) ω) = (X (m + 1) ω, signalPrefix X m ω) :=
  (rfl)

/-- Canonical measurable bijection identifying an $m$-step paired trajectory
$((x_1, w_1), \ldots, (x_m, w_m))$ with the pair of $m$-step trajectories $(X^m, W^m)$. -/
def prefixProdEquiv (α δ : ℕ → Type*) [∀ t, MeasurableSpace (α t)]
    [∀ t, MeasurableSpace (δ t)] (m : ℕ) :
    ((j : Fin m) → α (j.1 + 1) × δ (j.1 + 1)) ≃ᵐ
      ((j : Fin m) → α (j.1 + 1)) × ((j : Fin m) → δ (j.1 + 1)) where
  toFun p := (fun j ↦ (p j).1, fun j ↦ (p j).2)
  invFun q j := (q.1 j, q.2 j)
  left_inv p := by
    ext j <;> rfl
  right_inv q := by
    rcases q with ⟨x, w⟩
    rfl
  measurable_toFun :=
    (measurable_pi_iff.2 fun j : Fin m ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
      (measurable_pi_iff.2 fun j : Fin m ↦ measurable_snd.comp (measurable_pi_apply j))
  measurable_invFun :=
    measurable_pi_iff.2 fun j : Fin m ↦
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)

/-- Unfolding of `prefixProdEquiv` on an $m$-step paired trajectory. -/
theorem prefixProdEquiv_apply (α δ : ℕ → Type*) [∀ t, MeasurableSpace (α t)]
    [∀ t, MeasurableSpace (δ t)] (m : ℕ)
    (p : (j : Fin m) → α (j.1 + 1) × δ (j.1 + 1)) :
    prefixProdEquiv α δ m p = (fun j ↦ (p j).1, fun j ↦ (p j).2) :=
  (rfl)

/-- Unfolding of `(prefixProdEquiv α δ m).symm` on a pair of $m$-step trajectories. -/
theorem prefixProdEquiv_symm_apply (α δ : ℕ → Type*) [∀ t, MeasurableSpace (α t)]
    [∀ t, MeasurableSpace (δ t)] (m : ℕ)
    (q : ((j : Fin m) → α (j.1 + 1)) × ((j : Fin m) → δ (j.1 + 1))) :
    (prefixProdEquiv α δ m).symm q = fun j ↦ (q.1 j, q.2 j) :=
  (rfl)

/-- Applying `prefixProdEquiv` to the prefix of a paired process separates the two prefixes. -/
@[simp]
theorem prefixProdEquiv_signalPrefix {Ω : Type*} {α δ : ℕ → Type*} [∀ t, MeasurableSpace (α t)]
    [∀ t, MeasurableSpace (δ t)] (X : (t : ℕ) → Ω → α t) (W : (t : ℕ) → Ω → δ t)
    (m : ℕ) (ω : Ω) :
    prefixProdEquiv α δ m (signalPrefix (fun t ω ↦ (X t ω, W t ω)) m ω) =
      (signalPrefix X m ω, signalPrefix W m ω) :=
  (rfl)

/-- The $m$-step causal-shift prefix $(y_0, Y(1), \ldots, Y(m - 1))$ (empty for $m = 0$). -/
def zeroConsPrefixSeq {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) (m : ℕ) (ω : Ω) : Fin m → β :=
  fun j ↦ if j.1 = 0 then y₀ else Y j.1 ω

/-- Definitional unfolding of `zeroConsPrefixSeq`. -/
theorem zeroConsPrefixSeq_def {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) (m : ℕ) (ω : Ω) :
    zeroConsPrefixSeq y₀ Y m ω = fun j ↦ if j.1 = 0 then y₀ else Y j.1 ω :=
  (rfl)

/-- Coordinate evaluation of `zeroConsPrefixSeq`. -/
@[simp, grind =]
theorem zeroConsPrefixSeq_apply {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) (m : ℕ) (ω : Ω)
    (j : Fin m) :
    zeroConsPrefixSeq y₀ Y m ω j = if j.1 = 0 then y₀ else Y j.1 ω :=
  (rfl)

/-- `zeroConsPrefixSeq y₀ Y m` is measurable whenever each coordinate $Y(t)$ is measurable. -/
@[fun_prop]
theorem measurable_zeroConsPrefixSeq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (y₀ : β) {Y : ℕ → Ω → β} (hY : ∀ t, Measurable (Y t)) (m : ℕ) :
    Measurable (zeroConsPrefixSeq y₀ Y m) := by
  refine measurable_pi_iff.2 fun j : Fin m ↦ ?_
  by_cases hj : j.1 = 0
  · simp [zeroConsPrefixSeq, hj, measurable_const]
  · simp [zeroConsPrefixSeq, hj, hY j.1]

/-- The one-step causal shift process $y_0 * Y$ with $(y_0 * Y)(1) = y_0$ and
$(y_0 * Y)(t) = Y(t - 1)$ for $t \ge 2$. -/
def zeroConsProcess {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) (t : ℕ) (ω : Ω) : β :=
  if t = 1 then y₀ else Y (t - 1) ω

/-- Definitional unfolding of `zeroConsProcess`. -/
theorem zeroConsProcess_def {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) (t : ℕ) (ω : Ω) :
    zeroConsProcess y₀ Y t ω = if t = 1 then y₀ else Y (t - 1) ω :=
  (rfl)

/-- At the initial time step $t = 1$, `zeroConsProcess y₀ Y` evaluates to `y₀`. -/
@[simp]
theorem zeroConsProcess_one {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) (ω : Ω) :
    zeroConsProcess y₀ Y 1 ω = y₀ :=
  (rfl)

/-- For $t \ne 1$, `zeroConsProcess y₀ Y t` evaluates to `Y (t - 1)`. -/
@[simp]
theorem zeroConsProcess_of_ne_one {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) {t : ℕ}
    (ht : t ≠ 1) (ω : Ω) :
    zeroConsProcess y₀ Y t ω = Y (t - 1) ω := by
  simp [zeroConsProcess, ht]

/-- `zeroConsProcess y₀ Y t` is measurable whenever each coordinate $Y(s)$ is measurable. -/
@[fun_prop]
theorem measurable_zeroConsProcess {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (y₀ : β) {Y : ℕ → Ω → β} (hY : ∀ t, Measurable (Y t)) (t : ℕ) :
    Measurable (zeroConsProcess y₀ Y t) := by
  by_cases ht : t = 1
  · subst ht
    exact measurable_const
  · rw [show zeroConsProcess y₀ Y t = Y (t - 1) from funext fun ω ↦ ite_eq_right ht]
    exact hY (t - 1)

/-- The $m$-step prefix of the one-step causal shift `zeroConsProcess y₀ Y` coincides with
`zeroConsPrefixSeq y₀ Y m`. -/
theorem signalPrefix_zeroConsProcess_eq {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) (m : ℕ) (ω : Ω) :
    signalPrefix (zeroConsProcess y₀ Y) m ω = zeroConsPrefixSeq y₀ Y m ω := by
  funext j
  simp [signalPrefix, zeroConsProcess, zeroConsPrefixSeq]

/-- Prepending $y_0$ to an $m$-step trajectory yields the $(m + 1)$-step causal-shift prefix. -/
theorem zeroConsPrefixSeq_succ_eq_cons {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) (m : ℕ) (ω : Ω) :
    zeroConsPrefixSeq y₀ Y (m + 1) ω = Fin.cons y₀ (signalPrefix Y m ω) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [zeroConsPrefixSeq]
  · intro i
    simp [zeroConsPrefixSeq]

/-- Dropping the initial symbol of `zeroConsPrefixSeq y₀ Y (m + 1)` recovers `signalPrefix Y m`. -/
theorem tail_zeroConsPrefixSeq_succ {Ω β : Type*} (y₀ : β) (Y : ℕ → Ω → β) (m : ℕ) (ω : Ω) :
    Fin.tail (zeroConsPrefixSeq y₀ Y (m + 1) ω) = signalPrefix Y m ω := by
  rw [zeroConsPrefixSeq_succ_eq_cons, Fin.tail_cons]

end ProcessPrefixes

section Definitions

variable {Ω γ : Type*} {α β : ℕ → Type*}
  [MeasurableSpace Ω] [MeasurableSpace γ]
  [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSpace (β t)]
  [∀ t, StandardBorelSpace (α t)] [∀ t, Nonempty (α t)]
  [∀ t, StandardBorelSpace (β t)] [∀ t, Nonempty (β t)]

/-- **Directed information with forward delay**: for discrete-time processes
$X = (X(t))_{t \ge 1}$ and $Y = (Y(t))_{t \ge 1}$, forward delay function
$d : \mathbb{N} \to \mathbb{N}$, and horizon $k \in \mathbb{N}$,
$I_d(X^k \to Y^k) = \sum_{i = 1}^k I_P\bigl(Y(i);\, X^{i \dot{-} d(i)} \mid Y^{i - 1}\bigr)
\in [0, \infty]$. -/
noncomputable def directedInfo (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∑ i ∈ Finset.Icc 1 k,
    condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - d i)) (signalPrefix Y (i - 1)) P

/-- Definitional unfolding of `directedInfo`. -/
theorem directedInfo_def (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] :
    directedInfo d X Y k P =
      ∑ i ∈ Finset.Icc 1 k,
        condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - d i)) (signalPrefix Y (i - 1)) P :=
  (rfl)

/-- **Massey's directed information** (zero forward delay $d \equiv 0$):
$I(X^k \to Y^k) = I_0(X^k \to Y^k) = \sum_{i = 1}^k I_P\bigl(Y(i);\, X^i \mid Y^{i - 1}\bigr)$. -/
noncomputable def masseyDirectedInfo (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  directedInfo (fun _ ↦ 0) X Y k P

/-- Definitional unfolding of `masseyDirectedInfo` as zero-delay `directedInfo`. -/
theorem masseyDirectedInfo_def (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] :
    masseyDirectedInfo X Y k P = directedInfo (fun _ ↦ 0) X Y k P :=
  (rfl)

/-- Sum expansion of `masseyDirectedInfo`. -/
theorem masseyDirectedInfo_eq_sum (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] :
    masseyDirectedInfo X Y k P =
      ∑ i ∈ Finset.Icc 1 k,
        condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X i) (signalPrefix Y (i - 1)) P := by
  simp [masseyDirectedInfo, directedInfo]

/-- **Conditioned directed information with forward delay**: given an auxiliary random variable
$Z : \Omega \to \gamma$,
$I_d(X^k \to Y^k \mid Z) =
\sum_{i = 1}^k I_P\bigl(Y(i);\, X^{i \dot{-} d(i)} \mid (Y^{i - 1}, Z)\bigr) \in [0, \infty]$. -/
noncomputable def condDirectedInfo (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : Ω → γ) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∑ i ∈ Finset.Icc 1 k,
    condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - d i))
      (fun ω ↦ (signalPrefix Y (i - 1) ω, Z ω)) P

/-- Definitional unfolding of `condDirectedInfo`. -/
theorem condDirectedInfo_def (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : Ω → γ) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] :
    condDirectedInfo d X Y Z k P =
      ∑ i ∈ Finset.Icc 1 k,
        condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - d i))
          (fun ω ↦ (signalPrefix Y (i - 1) ω, Z ω)) P :=
  (rfl)

/-- **Kramer's causally-conditioned directed information with forward delays**: given forward delay
functions $d_X, d_Z : \mathbb{N} \to \mathbb{N}$,
$I_{d_X, d_Z}(X^k \to Y^k \parallel Z^k) =
\sum_{i = 1}^k I_P\bigl(Y(i);\, X^{i \dot{-} d_X(i)} \mid (Y^{i - 1}, Z^{i \dot{-} d_Z(i)})\bigr)
\in [0, \infty]$. -/
noncomputable def causallyCondDirectedInfo {γ : ℕ → Type*} [∀ t, MeasurableSpace (γ t)]
    (dX dZ : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : (t : ℕ) → Ω → γ t) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∑ i ∈ Finset.Icc 1 k,
    condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - dX i))
      (fun ω ↦ (signalPrefix Y (i - 1) ω, signalPrefix Z (i - dZ i) ω)) P

/-- Definitional unfolding of `causallyCondDirectedInfo`. -/
theorem causallyCondDirectedInfo_def {γ : ℕ → Type*} [∀ t, MeasurableSpace (γ t)]
    (dX dZ : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : (t : ℕ) → Ω → γ t) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] :
    causallyCondDirectedInfo dX dZ X Y Z k P =
      ∑ i ∈ Finset.Icc 1 k,
        condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - dX i))
          (fun ω ↦ (signalPrefix Y (i - 1) ω, signalPrefix Z (i - dZ i) ω)) P :=
  (rfl)

end Definitions

section BasicProperties

variable {Ω γ : Type*} {α β : ℕ → Type*}
  [MeasurableSpace Ω] [MeasurableSpace γ]
  [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSpace (β t)]
  [∀ t, StandardBorelSpace (α t)] [∀ t, Nonempty (α t)]
  [∀ t, StandardBorelSpace (β t)] [∀ t, Nonempty (β t)]

/-- At horizon $k = 0$, directed information vanishes. -/
@[simp, grind =]
theorem directedInfo_zero_horizon (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (P : Measure Ω) [IsFiniteMeasure P] : directedInfo d X Y 0 P = 0 := by
  simp [directedInfo]

/-- At horizon $k = 0$, Massey's directed information vanishes. -/
@[simp, grind =]
theorem masseyDirectedInfo_zero_horizon (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (P : Measure Ω) [IsFiniteMeasure P] : masseyDirectedInfo X Y 0 P = 0 := by
  simp [masseyDirectedInfo]

/-- At horizon $k = 0$, conditioned directed information vanishes. -/
@[simp, grind =]
theorem condDirectedInfo_zero_horizon (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    condDirectedInfo d X Y Z 0 P = 0 := by
  simp [condDirectedInfo]

/-- At horizon $k = 0$, causally-conditioned directed information vanishes. -/
@[simp, grind =]
theorem causallyCondDirectedInfo_zero_horizon {γ : ℕ → Type*} [∀ t, MeasurableSpace (γ t)]
    (dX dZ : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : (t : ℕ) → Ω → γ t) (P : Measure Ω) [IsFiniteMeasure P] :
    causallyCondDirectedInfo dX dZ X Y Z 0 P = 0 := by
  simp [causallyCondDirectedInfo]

/-- Directed information under the zero ambient measure vanishes. -/
@[simp, grind =]
theorem directedInfo_zero_measure (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) : directedInfo d X Y k (0 : Measure Ω) = 0 := by
  simp [directedInfo]

/-- Massey's directed information under the zero ambient measure vanishes. -/
@[simp, grind =]
theorem masseyDirectedInfo_zero_measure (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) : masseyDirectedInfo X Y k (0 : Measure Ω) = 0 := by
  simp [masseyDirectedInfo]

/-- Conditioned directed information under the zero ambient measure vanishes. -/
@[simp, grind =]
theorem condDirectedInfo_zero_measure (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (Z : Ω → γ) (k : ℕ) :
    condDirectedInfo d X Y Z k (0 : Measure Ω) = 0 := by
  simp [condDirectedInfo]

/-- Causally-conditioned directed information under the zero ambient measure vanishes. -/
@[simp, grind =]
theorem causallyCondDirectedInfo_zero_measure {γ : ℕ → Type*} [∀ t, MeasurableSpace (γ t)]
    (dX dZ : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : (t : ℕ) → Ω → γ t) (k : ℕ) :
    causallyCondDirectedInfo dX dZ X Y Z k (0 : Measure Ω) = 0 := by
  simp [causallyCondDirectedInfo]

/-- Zero-delay directed information coincides with Massey's directed information. -/
@[simp, grind =]
theorem directedInfo_zero_delay (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] :
    directedInfo (fun _ ↦ 0) X Y k P = masseyDirectedInfo X Y k P :=
  (rfl)

/-- One-step horizon recurrence for `directedInfo`. -/
theorem directedInfo_succ (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] :
    directedInfo d X Y (k + 1) P =
      directedInfo d X Y k P +
        condMutualInfoRV (fun ω ↦ Y (k + 1) ω)
          (signalPrefix X (k + 1 - d (k + 1))) (signalPrefix Y k) P := by
  rw [directedInfo_def, directedInfo_def]
  rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega]
  rw [Finset.sum_insert (by simp), add_comm, Nat.add_sub_cancel]

/-- One-step horizon recurrence for `condDirectedInfo`. -/
theorem condDirectedInfo_succ (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : Ω → γ) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P] :
    condDirectedInfo d X Y Z (k + 1) P =
      condDirectedInfo d X Y Z k P +
        condMutualInfoRV (fun ω ↦ Y (k + 1) ω)
          (signalPrefix X (k + 1 - d (k + 1))) (fun ω ↦ (signalPrefix Y k ω, Z ω)) P := by
  rw [condDirectedInfo_def, condDirectedInfo_def]
  rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega]
  rw [Finset.sum_insert (by simp), add_comm, Nat.add_sub_cancel]

/-- Conditioning directed information on a constant random variable reduces to unconditioned
directed information. -/
@[simp]
theorem condDirectedInfo_const
    (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (c : γ) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) :
    condDirectedInfo d X Y (fun _ ↦ c) k P = directedInfo d X Y k P := by
  rw [condDirectedInfo_def, directedInfo_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact condMutualInfoRV_cond_pair_const c (hY i).aemeasurable
    (measurable_signalPrefix hX (i - d i)).aemeasurable
    (measurable_signalPrefix hY (i - 1)).aemeasurable

/-- Causally-conditioned directed information with a deterministic process $Z$ reduces to
unconditioned directed information. -/
@[simp]
theorem causallyCondDirectedInfo_const {γ : ℕ → Type*} [∀ t, MeasurableSpace (γ t)]
    (dX dZ : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (c : (t : ℕ) → γ t) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) :
    causallyCondDirectedInfo dX dZ X Y (fun t _ ↦ c t) k P = directedInfo dX X Y k P := by
  rw [causallyCondDirectedInfo_def, directedInfo_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f : ((j : Fin (i - 1)) → β (j.1 + 1)) → (j : Fin (i - dZ i)) → γ (j.1 + 1) :=
    fun _ j ↦ c (j.1 + 1)
  have hf : Measurable f := measurable_const
  exact condMutualInfoRV_cond_comp (f := f) (P := P) (hY i).aemeasurable
    (measurable_signalPrefix hX (i - dX i)).aemeasurable
    (measurable_signalPrefix hY (i - 1)).aemeasurable hf

/-- If the conditioning delay satisfies $d_Z(i) \ge i$ for every $1 \le i \le k$, then
$Z^{i \dot{-} d_Z(i)}$ is empty and causally-conditioned directed information reduces to
unconditioned directed information. -/
theorem causallyCondDirectedInfo_of_le_delay {γ : ℕ → Type*} [∀ t, MeasurableSpace (γ t)]
    (dX dZ : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : (t : ℕ) → Ω → γ t) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hdZ : ∀ i ∈ Finset.Icc 1 k, i ≤ dZ i) :
    causallyCondDirectedInfo dX dZ X Y Z k P = directedInfo dX X Y k P := by
  rw [causallyCondDirectedInfo_def, directedInfo_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hzero : i - dZ i = 0 := Nat.sub_eq_zero_of_le (hdZ i hi)
  have hempty : IsEmpty (Fin (i - dZ i)) := ⟨fun j ↦ by have := j.2; omega⟩
  let z₀ : (j : Fin (i - dZ i)) → γ (j.1 + 1) := fun j ↦ False.elim (hempty.false j)
  have hpair :
      (fun ω : Ω ↦ (signalPrefix Y (i - 1) ω, signalPrefix Z (i - dZ i) ω)) =
        (fun y : (j : Fin (i - 1)) → β (j.1 + 1) ↦ (y, z₀)) ∘ signalPrefix Y (i - 1) := by
    funext ω
    refine Prod.ext rfl ?_
    funext j
    exact False.elim (hempty.false j)
  rw [hpair]
  exact condMutualInfoRV_cond_comp (f := fun _ : (j : Fin (i - 1)) → β (j.1 + 1) ↦ z₀) (P := P)
    (hY i).aemeasurable (measurable_signalPrefix hX (i - dX i)).aemeasurable
    (measurable_signalPrefix hY (i - 1)).aemeasurable measurable_const

private lemma sum_condMutualInfoRV_anti_delay {γ₀ : ℕ → Type*} [∀ i, MeasurableSpace (γ₀ i)]
    {d₁ d₂ : ℕ → ℕ} (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (C : (i : ℕ) → Ω → γ₀ i) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) (hC : ∀ i, Measurable (C i))
    (hd : ∀ i ∈ Finset.Icc 1 k, d₁ i ≤ d₂ i) :
    ∑ i ∈ Finset.Icc 1 k,
        condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - d₂ i)) (C i) P ≤
      ∑ i ∈ Finset.Icc 1 k,
        condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - d₁ i)) (C i) P := by
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hsub : i - d₂ i ≤ i - d₁ i := Nat.sub_le_sub_left (hd i hi) i
  rw [← signalPrefixRestrict_comp_signalPrefix X hsub]
  exact condMutualInfoRV_comp_le (P := P) (hY i).aemeasurable
    (measurable_signalPrefix hX (i - d₁ i)).aemeasurable (hC i).aemeasurable
    measurable_id (measurable_signalPrefixRestrict hsub)

/-- **Antitonicity in forward delay**: increasing the forward channel delay $d_1 \le d_2$ cannot
increase directed information: $I_{d_2}(X^k \to Y^k) \le I_{d_1}(X^k \to Y^k)$. -/
theorem directedInfo_anti_delay {d₁ d₂ : ℕ → ℕ} (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hd : ∀ i ∈ Finset.Icc 1 k, d₁ i ≤ d₂ i) :
    directedInfo d₂ X Y k P ≤ directedInfo d₁ X Y k P :=
  sum_condMutualInfoRV_anti_delay X Y (fun i ↦ signalPrefix Y (i - 1)) k P hX hY
    (fun i ↦ measurable_signalPrefix hY (i - 1)) hd

/-- **Antitonicity in forward delay (conditioned)**: increasing $d_1 \le d_2$ cannot increase
conditioned directed information. -/
theorem condDirectedInfo_anti_delay {d₁ d₂ : ℕ → ℕ} (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (Z : Ω → γ) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) (hZ : Measurable Z)
    (hd : ∀ i ∈ Finset.Icc 1 k, d₁ i ≤ d₂ i) :
    condDirectedInfo d₂ X Y Z k P ≤ condDirectedInfo d₁ X Y Z k P :=
  sum_condMutualInfoRV_anti_delay X Y (fun i ω ↦ (signalPrefix Y (i - 1) ω, Z ω)) k P hX hY
    (fun i ↦ (measurable_signalPrefix hY (i - 1)).prodMk hZ) hd

/-- **Antitonicity in forward input delay (causally conditioned)**: increasing $d_1 \le d_2$
cannot increase causally-conditioned directed information. -/
theorem causallyCondDirectedInfo_anti_delay_left {γ : ℕ → Type*} [∀ t, MeasurableSpace (γ t)]
    {d₁ d₂ : ℕ → ℕ} (dZ : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : (t : ℕ) → Ω → γ t) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) (hZ : ∀ t, Measurable (Z t))
    (hd : ∀ i ∈ Finset.Icc 1 k, d₁ i ≤ d₂ i) :
    causallyCondDirectedInfo d₂ dZ X Y Z k P ≤ causallyCondDirectedInfo d₁ dZ X Y Z k P :=
  sum_condMutualInfoRV_anti_delay X Y
    (fun i ω ↦ (signalPrefix Y (i - 1) ω, signalPrefix Z (i - dZ i) ω)) k P hX hY
    (fun i ↦ (measurable_signalPrefix hY (i - 1)).prodMk (measurable_signalPrefix hZ (i - dZ i)))
    hd

/-- Delayed directed information never exceeds Massey's zero-delay directed information:
$I_d(X^k \to Y^k) \le I(X^k \to Y^k)$. -/
theorem directedInfo_le_masseyDirectedInfo (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) :
    directedInfo d X Y k P ≤ masseyDirectedInfo X Y k P :=
  directedInfo_anti_delay X Y k P hX hY fun _ _ ↦ Nat.zero_le _

/-- **Conditioned chain-rule expansion** of trajectory conditional mutual information:
$I_P(X^m; Y^k \mid Z) = \sum_{i = 1}^k I_P\bigl(Y(i);\, X^m \mid (Y^{i - 1}, Z)\bigr)$. -/
theorem condMutualInfoRV_signalPrefix_eq_sum
    {U : Type*} [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    {S : Ω → U} {Y : (t : ℕ) → Ω → β t} {Z : Ω → γ} (k : ℕ) {P : Measure Ω}
    [IsFiniteMeasure P] (hS : Measurable S) (hY : ∀ t, Measurable (Y t)) (hZ : Measurable Z) :
    condMutualInfoRV S (signalPrefix Y k) Z P =
      ∑ i ∈ Finset.Icc 1 k,
        condMutualInfoRV (fun ω ↦ Y i ω) S (fun ω ↦ (signalPrefix Y (i - 1) ω, Z ω)) P := by
  induction k with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]
    have hconst : signalPrefix Y 0 =
        (fun _ : γ ↦ fun j : Fin 0 ↦ False.elim (Nat.not_lt_zero _ j.2)) ∘ Z := by
      funext ω j
      exact False.elim (Nat.not_lt_zero _ j.2)
    rw [hconst]
    exact condMutualInfoRV_eq_zero_of_comp_right hS.aemeasurable hZ.aemeasurable measurable_const
  | succ k ih =>
    have hsplit : signalPrefix Y (k + 1) =
        (prefixSnocEquiv β k).symm ∘ fun ω ↦ (Y (k + 1) ω, signalPrefix Y k ω) := by
      funext ω
      dsimp only [Function.comp_apply]
      exact (MeasurableEquiv.symm_apply_apply (prefixSnocEquiv β k)
        (signalPrefix Y (k + 1) ω)).symm
    rw [hsplit, condMutualInfoRV_comp_equiv_right (prefixSnocEquiv β k).symm hS.aemeasurable
      ((hY (k + 1)).prodMk (measurable_signalPrefix hY k)).aemeasurable hZ.aemeasurable,
      condMutualInfoRV_prod_right hS.aemeasurable (hY (k + 1)).aemeasurable
        (measurable_signalPrefix hY k).aemeasurable hZ.aemeasurable,
      ih, condMutualInfoRV_comm hS.aemeasurable (hY (k + 1)).aemeasurable
        ((measurable_signalPrefix hY k).prodMk hZ).aemeasurable]
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega]
    rw [Finset.sum_insert (by simp), add_comm]
    simp

/-- **Unconditional chain-rule expansion** of trajectory mutual information:
$I_P(S; Y^k) = \sum_{i = 1}^k I_P\bigl(Y(i);\, S \mid Y^{i - 1}\bigr)$. -/
theorem mutualInfoRV_signalPrefix_eq_sum
    {U : Type*} [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    {S : Ω → U} {Y : (t : ℕ) → Ω → β t} (k : ℕ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : Measurable S) (hY : ∀ t, Measurable (Y t)) :
    mutualInfoRV S (signalPrefix Y k) P =
      ∑ i ∈ Finset.Icc 1 k,
        condMutualInfoRV (fun ω ↦ Y i ω) S (signalPrefix Y (i - 1)) P := by
  have h := condMutualInfoRV_signalPrefix_eq_sum (Z := fun _ : Ω ↦ ()) (P := P)
    k hS hY measurable_const
  rw [condMutualInfoRV_const_cond_of_measurable () hS.aemeasurable
    (measurable_signalPrefix hY k).aemeasurable] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact condMutualInfoRV_cond_pair_const () (hY i).aemeasurable hS.aemeasurable
    (measurable_signalPrefix hY (i - 1)).aemeasurable

/-- **Causal upper bound (conditioned)**: conditioned directed information never exceeds
conditioned trajectory mutual information:
$I_d(X^k \to Y^k \mid Z) \le I_P(X^k; Y^k \mid Z)$. -/
theorem condDirectedInfo_le_condMutualInfoRV (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (Z : Ω → γ) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) (hZ : Measurable Z) :
    condDirectedInfo d X Y Z k P ≤
      condMutualInfoRV (signalPrefix X k) (signalPrefix Y k) Z P := by
  rw [condDirectedInfo_def,
    condMutualInfoRV_signalPrefix_eq_sum k (measurable_signalPrefix hX k) hY hZ]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i - d i ≤ k := le_trans (Nat.sub_le i (d i)) (Finset.mem_Icc.1 hi).2
  rw [← signalPrefixRestrict_comp_signalPrefix X hik]
  exact condMutualInfoRV_comp_le (P := P) (hY i).aemeasurable
    (measurable_signalPrefix hX k).aemeasurable
    ((measurable_signalPrefix hY (i - 1)).prodMk hZ).aemeasurable
    measurable_id (measurable_signalPrefixRestrict hik)

/-- **Causal upper bound**: delayed directed information never exceeds trajectory mutual
information: $I_d(X^k \to Y^k) \le I(X^k \to Y^k) \le I_P(X^k; Y^k)$. -/
theorem directedInfo_le_mutualInfoRV (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (k : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) :
    directedInfo d X Y k P ≤ mutualInfoRV (signalPrefix X k) (signalPrefix Y k) P := by
  rw [← condDirectedInfo_const d X Y () k P hX hY,
    ← condMutualInfoRV_const_cond_of_measurable () (measurable_signalPrefix hX k).aemeasurable
      (measurable_signalPrefix hY k).aemeasurable]
  exact condDirectedInfo_le_condMutualInfoRV d X Y (fun _ ↦ ()) k P hX hY measurable_const

/-- Massey's zero-delay directed information never exceeds trajectory mutual information:
$I(X^k \to Y^k) \le I_P(X^k; Y^k)$. -/
theorem masseyDirectedInfo_le_mutualInfoRV (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (k : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) :
    masseyDirectedInfo X Y k P ≤ mutualInfoRV (signalPrefix X k) (signalPrefix Y k) P :=
  directedInfo_le_mutualInfoRV (fun _ ↦ 0) X Y k P hX hY

/-- If the forward delay satisfies $d(i) \ge i$ for every $1 \le i \le k$, then directed
information vanishes. -/
theorem directedInfo_eq_zero_of_le_delay {d : ℕ → ℕ} (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : ∀ t, Measurable (Y t)) (hd : ∀ i ∈ Finset.Icc 1 k, i ≤ d i) :
    directedInfo d X Y k P = 0 := by
  rw [directedInfo_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hzero : i - d i = 0 := Nat.sub_eq_zero_of_le (hd i hi)
  have hempty : IsEmpty (Fin (i - d i)) := ⟨fun j ↦ by have := j.2; omega⟩
  let x₀ : (j : Fin (i - d i)) → α (j.1 + 1) := fun j ↦ False.elim (hempty.false j)
  have hconst : signalPrefix X (i - d i) =
      (fun _ : (j : Fin (i - 1)) → β (j.1 + 1) ↦ x₀) ∘ signalPrefix Y (i - 1) := by
    funext ω j
    exact False.elim (hempty.false j)
  rw [hconst]
  exact condMutualInfoRV_eq_zero_of_comp_right (hY i).aemeasurable
    (measurable_signalPrefix hY (i - 1)).aemeasurable measurable_const

/-- If the $k$-step trajectories $X^k$ and $Y^k$ are independent under $P$, then
$I_d(X^k \to Y^k) = 0$ for every forward delay function $d$. -/
theorem directedInfo_eq_zero_of_indepFun (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (k : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hindep : signalPrefix X k ⟂ᵢ[P] signalPrefix Y k) :
    directedInfo d X Y k P = 0 := by
  have hle := directedInfo_le_mutualInfoRV d X Y k P hX hY
  have hmi : mutualInfoRV (signalPrefix X k) (signalPrefix Y k) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun (measurable_signalPrefix hX k).aemeasurable
      (measurable_signalPrefix hY k).aemeasurable).2 hindep
  rw [hmi, nonpos_iff_eq_zero] at hle
  exact hle

/-- If at every step $1 \le i \le k$, $Y(i)$ and $X^{i \dot{-} d(i)}$ are conditionally
independent given $Y^{i - 1}$, then $I_d(X^k \to Y^k) = 0$. -/
theorem directedInfo_eq_zero_of_condIndepFun [StandardBorelSpace Ω]
    (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t) (k : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hcond : ∀ i ∈ Finset.Icc 1 k,
      (fun ω ↦ Y i ω) ⟂ᵢ[signalPrefix Y (i - 1), measurable_signalPrefix hY (i - 1); P]
        signalPrefix X (i - d i)) :
    directedInfo d X Y k P = 0 := by
  rw [directedInfo_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  exact (condMutualInfoRV_eq_zero_iff_condIndepFun (hY i)
    (measurable_signalPrefix hX (i - d i)) (measurable_signalPrefix hY (i - 1))).2 (hcond i hi)

/-- If at every step $1 \le i \le k$, $Y(i)$ and $X^{i \dot{-} d_X(i)}$ are conditionally
independent given $(Y^{i - 1}, Z^{i \dot{-} d_Z(i)})$, then
$I_{d_X, d_Z}(X^k \to Y^k \parallel Z^k) = 0$. -/
theorem causallyCondDirectedInfo_eq_zero_of_condIndepFun [StandardBorelSpace Ω]
    {γ : ℕ → Type*} [∀ t, MeasurableSpace (γ t)]
    (dX dZ : ℕ → ℕ) (X : (t : ℕ) → Ω → α t) (Y : (t : ℕ) → Ω → β t)
    (Z : (t : ℕ) → Ω → γ t) (k : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) (hZ : ∀ t, Measurable (Z t))
    (hcond : ∀ i ∈ Finset.Icc 1 k,
      (fun ω ↦ Y i ω) ⟂ᵢ[fun ω ↦ (signalPrefix Y (i - 1) ω, signalPrefix Z (i - dZ i) ω),
        (measurable_signalPrefix hY (i - 1)).prodMk
          (measurable_signalPrefix hZ (i - dZ i)); P]
        signalPrefix X (i - dX i)) :
    causallyCondDirectedInfo dX dZ X Y Z k P = 0 := by
  rw [causallyCondDirectedInfo_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  exact (condMutualInfoRV_eq_zero_iff_condIndepFun (hY i)
    (measurable_signalPrefix hX (i - dX i))
    ((measurable_signalPrefix hY (i - 1)).prodMk
      (measurable_signalPrefix hZ (i - dZ i)))).2 (hcond i hi)

/-- Deterministic vanishing: if at every step $1 \le i \le k$, either $Y(i)$ or
$X^{i \dot{-} d(i)}$ is a measurable deterministic function of $Y^{i - 1}$, then
$I_d(X^k \to Y^k) = 0$. -/
theorem directedInfo_eq_zero_of_comp (d : ℕ → ℕ) (X : (t : ℕ) → Ω → α t)
    (Y : (t : ℕ) → Ω → β t) (k : ℕ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hdet : ∀ i ∈ Finset.Icc 1 k,
      (∃ h : ((j : Fin (i - 1)) → β (j.1 + 1)) → β i,
        Measurable h ∧ (fun ω ↦ Y i ω) = h ∘ signalPrefix Y (i - 1)) ∨
      (∃ g : ((j : Fin (i - 1)) → β (j.1 + 1)) → (j : Fin (i - d i)) → α (j.1 + 1),
        Measurable g ∧ signalPrefix X (i - d i) = g ∘ signalPrefix Y (i - 1))) :
    directedInfo d X Y k P = 0 := by
  rw [directedInfo_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rcases hdet i hi with ⟨h, hh, hYi⟩ | ⟨g, hg, hXi⟩
  · rw [hYi]
    exact condMutualInfoRV_eq_zero_of_comp_left
      (measurable_signalPrefix hX (i - d i)).aemeasurable
      (measurable_signalPrefix hY (i - 1)).aemeasurable hh
  · rw [hXi]
    exact condMutualInfoRV_eq_zero_of_comp_right (hY i).aemeasurable
      (measurable_signalPrefix hY (i - 1)).aemeasurable hg

end BasicProperties

end PaperLib.InformationTheory
