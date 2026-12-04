module

public import PaperLib.InformationTheory.MutualInformation.DirectedInformation.Basic
import PaperLib.InformationTheory.KullbackLeibler.ConditionalChainRules
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Directed Information: Conservation Laws, Chain Rules, and Examples

This module establishes the conditioned and unconditioned Massey–Massey conservation laws
relating zero-delay directed information to mutual information, joint-input chain rules for
delayed and causally-conditioned directed information, and explicit binary separation examples.

## Main results

* `PaperLib.InformationTheory.condDirectedInfo_add_zeroCons_eq_condMutualInfoRV`,
  `PaperLib.InformationTheory.masseyDirectedInfo_add_zeroCons_eq_mutualInfoRV`,
  `PaperLib.InformationTheory.masseyDirectedInfo_eq_mutualInfoRV_of_reverse_eq_zero`,
  `PaperLib.InformationTheory.masseyDirectedInfo_eq_mutualInfoRV_of_condIndepFun`: the conditioned
  and unconditioned Massey–Massey conservation laws
  $I(X^k \to Y^k) + I((y_0 * Y^{k - 1}) \to X^k) = I_P(X^k; Y^k)$ and absence-of-feedback
  identities.
* `PaperLib.InformationTheory.directedInfo_prod_left`,
  `PaperLib.InformationTheory.masseyDirectedInfo_prod_left`,
  `PaperLib.InformationTheory.condDirectedInfo_prod_left`,
  `PaperLib.InformationTheory.causallyCondDirectedInfo_prod_left`,
  `PaperLib.InformationTheory.causallyCondDirectedInfo_eq_directedInfo_sub`:
  joint-input chain rules and difference formula for causally-conditioned directed information.
* `PaperLib.InformationTheory.exists_directedInfo_lt_mutualInfoRV_and_delay_gap`: explicit binary
  separation examples exhibiting a strict feedback gap $I(X^2 \to Y^2) < I_P(X^2; Y^2)$ and a
  strict forward-delay gap $I_1(X^2 \to Y^2) < I_0(X^2 \to Y^2)$.

## References

* J. L. Massey and P. C. Massey, *Conservation of mutual and directed information*, Proc. ISIT 2005,
  `doi:10.1109/isit.2005.1523313`.
* S. Tatikonda and S. K. Mitter, *The Capacity of Channels With Feedback*,
  IEEE Trans. Inf. Theory 55 (2009), `doi:10.1109/tit.2008.2008147`.
* C. J. Quinn, N. Kiyavash, and T. P. Coleman, *Directed Information Graphs*,
  IEEE Trans. Inf. Theory 61 (2015), `doi:10.1109/tit.2015.2478440`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Wiley-Interscience (2006), `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9.
-/

public section

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

section ConservationAndChainRules

private lemma condMutualInfoRV_zeroConsPrefixSeq_eq
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β} {Z : Ω → γ} (y₀ : β) (k : ℕ)
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) (hZ : Measurable Z) :
    condMutualInfoRV (fun ω ↦ X (k + 1) ω) (signalPrefix (zeroConsProcess y₀ Y) (k + 1))
        (fun ω ↦ (signalPrefix X k ω, Z ω)) P =
      condMutualInfoRV (fun ω ↦ X (k + 1) ω) (signalPrefix Y k)
        (fun ω ↦ (signalPrefix X k ω, Z ω)) P := by
  let S : Ω → Fin (k + 1) → β := signalPrefix (zeroConsProcess y₀ Y) (k + 1)
  have hS_eq : S = zeroConsPrefixSeq y₀ Y (k + 1) := by
    funext ω
    exact signalPrefix_zeroConsProcess_eq y₀ Y (k + 1) ω
  have hS : Measurable S := by
    rw [hS_eq]
    exact measurable_zeroConsPrefixSeq y₀ hY (k + 1)
  have hcons : S = Fin.cons y₀ ∘ signalPrefix Y k := by
    funext ω
    rw [hS_eq]
    exact zeroConsPrefixSeq_succ_eq_cons y₀ Y k ω
  have htail : signalPrefix Y k = Fin.tail ∘ S := by
    funext ω
    rw [hS_eq]
    exact (tail_zeroConsPrefixSeq_succ y₀ Y k ω).symm
  have hmeas_cons : Measurable (Fin.cons (α := fun _ : Fin (k + 1) ↦ β) y₀) := by
    refine (measurable_pi_iff (g := Fin.cons (α := fun _ : Fin (k + 1) ↦ β) y₀)).2 fun j ↦ ?_
    refine Fin.cases ?_ ?_ j
    · simp [measurable_const]
    · intro i
      simpa using measurable_pi_apply i
  have hmeas_tail : Measurable (Fin.tail : (Fin (k + 1) → β) → Fin k → β) :=
    (measurable_pi_iff (g := (Fin.tail : (Fin (k + 1) → β) → Fin k → β))).2 fun i ↦
      measurable_pi_apply i.succ
  change condMutualInfoRV (fun ω ↦ X (k + 1) ω) S (fun ω ↦ (signalPrefix X k ω, Z ω)) P = _
  refine le_antisymm ?_ ?_
  · rw [hcons]
    exact condMutualInfoRV_comp_le (hX (k + 1)).aemeasurable
      (measurable_signalPrefix hY k).aemeasurable
      ((measurable_signalPrefix hX k).prodMk hZ).aemeasurable measurable_id hmeas_cons
  · rw [htail]
    exact condMutualInfoRV_comp_le (hX (k + 1)).aemeasurable hS.aemeasurable
      ((measurable_signalPrefix hX k).prodMk hZ).aemeasurable measurable_id hmeas_tail

/-- **Conditioned Massey–Massey conservation law**: for constant standard Borel signal spaces
$\alpha, \beta$, initial symbol $y_0 \in \beta$, and auxiliary measurable variable
$Z : \Omega \to \gamma$,
$I_0(X^k \to Y^k \mid Z) + I_0((y_0 * Y^{k - 1}) \to X^k \mid Z) = I_P(X^k; Y^k \mid Z)$ in
$[0, \infty]$. -/
theorem condDirectedInfo_add_zeroCons_eq_condMutualInfoRV
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β} {Z : Ω → γ} (y₀ : β) (k : ℕ) {P : Measure Ω}
    [IsFiniteMeasure P] (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hZ : Measurable Z) :
    condDirectedInfo (fun _ ↦ 0) X Y Z k P +
        condDirectedInfo (fun _ ↦ 0) (zeroConsProcess y₀ Y) X Z k P =
      condMutualInfoRV (signalPrefix X k) (signalPrefix Y k) Z P := by
  induction k with
  | zero =>
    rw [condDirectedInfo_zero_horizon, condDirectedInfo_zero_horizon, add_zero]
    have hconst : signalPrefix Y 0 =
        (fun _ : γ ↦ fun j : Fin 0 ↦ False.elim (Nat.not_lt_zero _ j.2)) ∘ Z := by
      funext ω j
      exact False.elim (Nat.not_lt_zero _ j.2)
    rw [hconst]
    exact (condMutualInfoRV_eq_zero_of_comp_right (measurable_signalPrefix hX 0).aemeasurable
      hZ.aemeasurable measurable_const).symm
  | succ k ih =>
    rw [condDirectedInfo_succ, condDirectedInfo_succ]
    simp only [Nat.sub_zero]
    rw [condMutualInfoRV_zeroConsPrefixSeq_eq y₀ k hX hY hZ]
    have hYsplit : signalPrefix Y (k + 1) =
        (prefixSnocEquiv (fun _ ↦ β) k).symm ∘ fun ω ↦ (Y (k + 1) ω, signalPrefix Y k ω) := by
      funext ω
      dsimp only [Function.comp_apply]
      rw [← prefixSnocEquiv_signalPrefix Y k ω]
      exact (MeasurableEquiv.symm_apply_apply (prefixSnocEquiv (fun _ ↦ β) k)
        (signalPrefix Y (k + 1) ω)).symm
    have hXsplit : signalPrefix X (k + 1) =
        (prefixSnocEquiv (fun _ ↦ α) k).symm ∘ fun ω ↦ (X (k + 1) ω, signalPrefix X k ω) := by
      funext ω
      dsimp only [Function.comp_apply]
      rw [← prefixSnocEquiv_signalPrefix X k ω]
      exact (MeasurableEquiv.symm_apply_apply (prefixSnocEquiv (fun _ ↦ α) k)
        (signalPrefix X (k + 1) ω)).symm
    have hstep1 :
        condMutualInfoRV (signalPrefix X (k + 1)) (signalPrefix Y (k + 1)) Z P =
          condMutualInfoRV (signalPrefix X (k + 1)) (signalPrefix Y k) Z P +
            condMutualInfoRV (fun ω ↦ Y (k + 1) ω) (signalPrefix X (k + 1))
              (fun ω ↦ (signalPrefix Y k ω, Z ω)) P := by
      rw [hYsplit, condMutualInfoRV_comp_equiv_right (prefixSnocEquiv (fun _ ↦ β) k).symm
        (measurable_signalPrefix hX (k + 1)).aemeasurable
        ((hY (k + 1)).prodMk (measurable_signalPrefix hY k)).aemeasurable hZ.aemeasurable,
        condMutualInfoRV_prod_right (measurable_signalPrefix hX (k + 1)).aemeasurable
          (hY (k + 1)).aemeasurable (measurable_signalPrefix hY k).aemeasurable hZ.aemeasurable,
        condMutualInfoRV_comm (measurable_signalPrefix hX (k + 1)).aemeasurable
          (hY (k + 1)).aemeasurable ((measurable_signalPrefix hY k).prodMk hZ).aemeasurable]
    have hstep2 :
        condMutualInfoRV (signalPrefix X (k + 1)) (signalPrefix Y k) Z P =
          condMutualInfoRV (signalPrefix X k) (signalPrefix Y k) Z P +
            condMutualInfoRV (fun ω ↦ X (k + 1) ω) (signalPrefix Y k)
              (fun ω ↦ (signalPrefix X k ω, Z ω)) P := by
      rw [hXsplit, condMutualInfoRV_comp_equiv_left (prefixSnocEquiv (fun _ ↦ α) k).symm
        ((hX (k + 1)).prodMk (measurable_signalPrefix hX k)).aemeasurable
        (measurable_signalPrefix hY k).aemeasurable hZ.aemeasurable,
        condMutualInfoRV_prod_left (hX (k + 1)).aemeasurable
          (measurable_signalPrefix hX k).aemeasurable
          (measurable_signalPrefix hY k).aemeasurable hZ.aemeasurable]
    rw [hstep1, hstep2, ← ih]
    abel

/-- **Massey–Massey conservation law**: for constant standard Borel signal spaces $\alpha, \beta$
and initial symbol $y_0 \in \beta$,
$I(X^k \to Y^k) + I((y_0 * Y^{k - 1}) \to X^k) = I_P(X^k; Y^k)$ in $[0, \infty]$. -/
theorem masseyDirectedInfo_add_zeroCons_eq_mutualInfoRV
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β} (y₀ : β) (k : ℕ) {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) :
    masseyDirectedInfo X Y k P +
        masseyDirectedInfo (zeroConsProcess y₀ Y) X k P =
      mutualInfoRV (signalPrefix X k) (signalPrefix Y k) P := by
  have h := condDirectedInfo_add_zeroCons_eq_condMutualInfoRV (Z := fun _ : Ω ↦ ()) (P := P)
    y₀ k hX hY measurable_const
  rw [condDirectedInfo_const (fun _ ↦ 0) X Y () k P hX hY,
    condDirectedInfo_const (fun _ ↦ 0) (zeroConsProcess y₀ Y) X () k P
      (measurable_zeroConsProcess y₀ hY) hX,
    condMutualInfoRV_const_cond_of_measurable () (measurable_signalPrefix hX k).aemeasurable
      (measurable_signalPrefix hY k).aemeasurable] at h
  rw [masseyDirectedInfo_def, masseyDirectedInfo_def]
  exact h

/-- **Absence-of-feedback criterion**: if the reverse directed information
$I((y_0 * Y^{k - 1}) \to X^k) = 0$, then Massey's directed information equals trajectory mutual
information: $I(X^k \to Y^k) = I_P(X^k; Y^k)$. -/
theorem masseyDirectedInfo_eq_mutualInfoRV_of_reverse_eq_zero
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β} (y₀ : β) (k : ℕ) {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hrev : masseyDirectedInfo (zeroConsProcess y₀ Y) X k P = 0) :
    masseyDirectedInfo X Y k P = mutualInfoRV (signalPrefix X k) (signalPrefix Y k) P := by
  have h := masseyDirectedInfo_add_zeroCons_eq_mutualInfoRV (P := P) y₀ k hX hY
  rwa [hrev, add_zero] at h

/-- When $X(i)$ is conditionally independent of $Y^{i - 1}$ given $X^{i - 1}$ at every step
$1 \le i \le k$, Massey's directed information equals trajectory mutual information:
$I(X^k \to Y^k) = I_P(X^k; Y^k)$. -/
theorem masseyDirectedInfo_eq_mutualInfoRV_of_condIndepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β} (k : ℕ) {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hfb : ∀ i ∈ Finset.Icc 1 k,
      (fun ω ↦ X i ω) ⟂ᵢ[signalPrefix X (i - 1), measurable_signalPrefix hX (i - 1); P]
        signalPrefix Y (i - 1)) :
    masseyDirectedInfo X Y k P = mutualInfoRV (signalPrefix X k) (signalPrefix Y k) P := by
  obtain ⟨y₀⟩ := ‹Nonempty β›
  refine masseyDirectedInfo_eq_mutualInfoRV_of_reverse_eq_zero y₀ k hX hY ?_
  rw [masseyDirectedInfo_def, directedInfo_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rcases Finset.mem_Icc.1 hi with ⟨hi1, _⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi1)
  simp only [Nat.sub_zero, Nat.succ_sub_one]
  rw [← condMutualInfoRV_comp_cond_equiv (P := P)
      MeasurableEquiv.prodPUnit.{_, 0}.symm (hX (m + 1)).aemeasurable
      (measurable_signalPrefix (measurable_zeroConsProcess y₀ hY) (m + 1)).aemeasurable
      (measurable_signalPrefix hX m).aemeasurable,
    show (⇑MeasurableEquiv.prodPUnit.{_, 0}.symm ∘ signalPrefix X m) =
      fun ω ↦ (signalPrefix X m ω, ()) from rfl]
  rw [condMutualInfoRV_zeroConsPrefixSeq_eq y₀ m hX hY measurable_const,
    show (fun ω ↦ (signalPrefix X m ω, ())) =
      ⇑MeasurableEquiv.prodPUnit.{_, 0}.symm ∘ signalPrefix X m from rfl,
    condMutualInfoRV_comp_cond_equiv (P := P) MeasurableEquiv.prodPUnit.{_, 0}.symm
      (hX (m + 1)).aemeasurable (measurable_signalPrefix hY m).aemeasurable
      (measurable_signalPrefix hX m).aemeasurable]
  exact (condMutualInfoRV_eq_zero_iff_condIndepFun (hX (m + 1))
    (measurable_signalPrefix hY m) (measurable_signalPrefix hX m)).2 (hfb (m + 1) hi)

section ChainRules

variable {Ω : Type*} {α δ β : ℕ → Type*}
  [MeasurableSpace Ω]
  [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSpace (δ t)] [∀ t, MeasurableSpace (β t)]
  [∀ t, StandardBorelSpace (α t)] [∀ t, Nonempty (α t)]
  [∀ t, StandardBorelSpace (δ t)] [∀ t, Nonempty (δ t)]
  [∀ t, StandardBorelSpace (β t)] [∀ t, Nonempty (β t)]

private lemma condMutualInfoRV_prod_prefix_step
    {U : Type*} [MeasurableSpace U]
    {X : (t : ℕ) → Ω → α t} {W : (t : ℕ) → Ω → δ t} {Y : (t : ℕ) → Ω → β t}
    (C : Ω → U) (i m : ℕ) {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hW : ∀ t, Measurable (W t))
    (hY : ∀ t, Measurable (Y t)) (hC : Measurable C) :
    condMutualInfoRV (fun ω ↦ Y i ω)
        (signalPrefix (fun t ω ↦ (X t ω, W t ω)) m) C P =
      condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix W m) C P +
        condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X m)
          (fun ω ↦ (signalPrefix W m ω, C ω)) P := by
  have hsplit : signalPrefix (fun t ω ↦ (X t ω, W t ω)) m =
      (prefixProdEquiv α δ m).symm ∘ fun ω ↦ (signalPrefix X m ω, signalPrefix W m ω) := by
    funext ω
    dsimp only [Function.comp_apply]
    rw [← prefixProdEquiv_signalPrefix X W m ω]
    exact (MeasurableEquiv.symm_apply_apply (prefixProdEquiv α δ m)
      (signalPrefix (fun t ω ↦ (X t ω, W t ω)) m ω)).symm
  rw [hsplit, condMutualInfoRV_comp_equiv_right (prefixProdEquiv α δ m).symm (hY i).aemeasurable
    ((measurable_signalPrefix hX m).prodMk (measurable_signalPrefix hW m)).aemeasurable
    hC.aemeasurable,
    condMutualInfoRV_comm (hY i).aemeasurable
      ((measurable_signalPrefix hX m).prodMk (measurable_signalPrefix hW m)).aemeasurable
      hC.aemeasurable,
    condMutualInfoRV_prod_left (measurable_signalPrefix hX m).aemeasurable
      (measurable_signalPrefix hW m).aemeasurable (hY i).aemeasurable hC.aemeasurable,
    condMutualInfoRV_comm (measurable_signalPrefix hW m).aemeasurable
      (hY i).aemeasurable hC.aemeasurable,
    condMutualInfoRV_comm (measurable_signalPrefix hX m).aemeasurable (hY i).aemeasurable
      ((measurable_signalPrefix hW m).prodMk hC).aemeasurable]

/-- **Conditioned joint-input chain rule** for directed information with forward delay:
$I_d((X, W)^k \to Y^k \mid Z) = I_d(W^k \to Y^k \mid Z) +
\sum_{i = 1}^k I_P\bigl(Y(i);\, X^{i \dot{-} d(i)} \mid (Y^{i - 1}, W^{i \dot{-} d(i)}, Z)\bigr)$.
-/
theorem condDirectedInfo_prod_left {γ : Type*} [MeasurableSpace γ]
    (d : ℕ → ℕ) {X : (t : ℕ) → Ω → α t} {W : (t : ℕ) → Ω → δ t} {Y : (t : ℕ) → Ω → β t}
    {Z : Ω → γ} (k : ℕ) {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) (hW : ∀ t, Measurable (W t)) (hY : ∀ t, Measurable (Y t))
    (hZ : Measurable Z) :
    condDirectedInfo d (fun t ω ↦ (X t ω, W t ω)) Y Z k P =
      condDirectedInfo d W Y Z k P +
        ∑ i ∈ Finset.Icc 1 k,
          condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - d i))
            (fun ω ↦ (signalPrefix Y (i - 1) ω, signalPrefix W (i - d i) ω, Z ω)) P := by
  rw [condDirectedInfo_def, condDirectedInfo_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condMutualInfoRV_prod_prefix_step (fun ω ↦ (signalPrefix Y (i - 1) ω, Z ω))
    i (i - d i) hX hW hY ((measurable_signalPrefix hY (i - 1)).prodMk hZ),
    condMutualInfoRV_reassoc_cond (hY i).aemeasurable
      (measurable_signalPrefix hX (i - d i)).aemeasurable
      (measurable_signalPrefix hW (i - d i)).aemeasurable
      (measurable_signalPrefix hY (i - 1)).aemeasurable hZ.aemeasurable]

/-- **Joint-input chain rule with forward delay**:
$I_d((X, W)^k \to Y^k) = I_d(W^k \to Y^k) + I_{d, d}(X^k \to Y^k \parallel W^k)$. -/
theorem directedInfo_prod_left
    (d : ℕ → ℕ) {X : (t : ℕ) → Ω → α t} {W : (t : ℕ) → Ω → δ t} {Y : (t : ℕ) → Ω → β t}
    (k : ℕ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t, Measurable (X t)) (hW : ∀ t, Measurable (W t)) (hY : ∀ t, Measurable (Y t)) :
    directedInfo d (fun t ω ↦ (X t ω, W t ω)) Y k P =
      directedInfo d W Y k P + causallyCondDirectedInfo d d X Y W k P := by
  have h := condDirectedInfo_prod_left (Z := fun _ : Ω ↦ ()) (P := P) d k hX hW hY measurable_const
  rw [condDirectedInfo_const d (fun t ω ↦ (X t ω, W t ω)) Y () k P
      (fun t ↦ (hX t).prodMk (hW t)) hY,
    condDirectedInfo_const d W Y () k P hW hY] at h
  rw [h, causallyCondDirectedInfo_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let eUnit :
      (((j : Fin (i - 1)) → β (j.1 + 1)) × ((j : Fin (i - d i)) → δ (j.1 + 1))) ≃ᵐ
        ((j : Fin (i - 1)) → β (j.1 + 1)) × (((j : Fin (i - d i)) → δ (j.1 + 1)) × Unit) :=
    { toFun := fun p ↦ (p.1, (p.2, ()))
      invFun := fun q ↦ (q.1, q.2.1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, ()⟩ ↦ rfl
      measurable_toFun := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.comp measurable_snd) }
  exact condMutualInfoRV_comp_cond_equiv (P := P) eUnit (hY i).aemeasurable
    (measurable_signalPrefix hX (i - d i)).aemeasurable
    ((measurable_signalPrefix hY (i - 1)).prodMk
      (measurable_signalPrefix hW (i - d i))).aemeasurable

/-- **Joint-input chain rule for Massey's directed information** (zero delay):
$I((X, W)^k \to Y^k) = I(W^k \to Y^k) + I_{0, 0}(X^k \to Y^k \parallel W^k)$. -/
theorem masseyDirectedInfo_prod_left
    {X : (t : ℕ) → Ω → α t} {W : (t : ℕ) → Ω → δ t} {Y : (t : ℕ) → Ω → β t}
    (k : ℕ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t, Measurable (X t)) (hW : ∀ t, Measurable (W t)) (hY : ∀ t, Measurable (Y t)) :
    masseyDirectedInfo (fun t ω ↦ (X t ω, W t ω)) Y k P =
      masseyDirectedInfo W Y k P +
        causallyCondDirectedInfo (fun _ ↦ 0) (fun _ ↦ 0) X Y W k P := by
  rw [masseyDirectedInfo_def, masseyDirectedInfo_def]
  exact directedInfo_prod_left (fun _ ↦ 0) k hX hW hY

/-- **Causally-conditioned joint-input chain rule**:
$I_{d_X, d_Z}((X, W)^k \to Y^k \parallel Z^k) = I_{d_X, d_Z}(W^k \to Y^k \parallel Z^k) +
\sum_{i = 1}^k I_P\bigl(Y(i);\, X^{i \dot{-} d_X(i)} \mid
(Y^{i - 1}, W^{i \dot{-} d_X(i)}, Z^{i \dot{-} d_Z(i)})\bigr)$. -/
theorem causallyCondDirectedInfo_prod_left {γ : ℕ → Type*} [∀ t, MeasurableSpace (γ t)]
    (dX dZ : ℕ → ℕ) {X : (t : ℕ) → Ω → α t} {W : (t : ℕ) → Ω → δ t}
    {Y : (t : ℕ) → Ω → β t} {Z : (t : ℕ) → Ω → γ t} (k : ℕ) {P : Measure Ω}
    [IsFiniteMeasure P] (hX : ∀ t, Measurable (X t)) (hW : ∀ t, Measurable (W t))
    (hY : ∀ t, Measurable (Y t)) (hZ : ∀ t, Measurable (Z t)) :
    causallyCondDirectedInfo dX dZ (fun t ω ↦ (X t ω, W t ω)) Y Z k P =
      causallyCondDirectedInfo dX dZ W Y Z k P +
        ∑ i ∈ Finset.Icc 1 k,
          condMutualInfoRV (fun ω ↦ Y i ω) (signalPrefix X (i - dX i))
            (fun ω ↦ (signalPrefix Y (i - 1) ω, signalPrefix W (i - dX i) ω,
              signalPrefix Z (i - dZ i) ω)) P := by
  rw [causallyCondDirectedInfo_def, causallyCondDirectedInfo_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condMutualInfoRV_prod_prefix_step
      (fun ω ↦ (signalPrefix Y (i - 1) ω, signalPrefix Z (i - dZ i) ω))
      i (i - dX i) hX hW hY
      ((measurable_signalPrefix hY (i - 1)).prodMk (measurable_signalPrefix hZ (i - dZ i))),
    condMutualInfoRV_reassoc_cond (hY i).aemeasurable
      (measurable_signalPrefix hX (i - dX i)).aemeasurable
      (measurable_signalPrefix hW (i - dX i)).aemeasurable
      (measurable_signalPrefix hY (i - 1)).aemeasurable
      (measurable_signalPrefix hZ (i - dZ i)).aemeasurable]

/-- **Difference formula for causally-conditioned directed information**: whenever
$I_d(Z^k \to Y^k) < \infty$,
$I_{d, d}(X^k \to Y^k \parallel Z^k) = I_d((X, Z)^k \to Y^k) - I_d(Z^k \to Y^k)$. -/
theorem causallyCondDirectedInfo_eq_directedInfo_sub
    (d : ℕ → ℕ) {X : (t : ℕ) → Ω → α t} {Y : (t : ℕ) → Ω → β t} {Z : (t : ℕ) → Ω → δ t}
    (k : ℕ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) (hZ : ∀ t, Measurable (Z t))
    (hfin : directedInfo d Z Y k P ≠ ∞) :
    causallyCondDirectedInfo d d X Y Z k P =
      directedInfo d (fun t ω ↦ (X t ω, Z t ω)) Y k P - directedInfo d Z Y k P := by
  rw [directedInfo_prod_left d k hX hZ hY]
  exact (ENNReal.add_sub_cancel_left hfin).symm

end ChainRules

end ConservationAndChainRules

section SeparationExamples

private lemma mutualInfoRV_fst_fst_uniformBoolProd :
    mutualInfoRV (Prod.fst : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool)
      (uniformBoolMeasure.prod uniformBoolMeasure) = ENNReal.ofReal (Real.log 2) := by
  have hmap :
      ((uniformBoolMeasure.prod uniformBoolMeasure).map fun p : Bool × Bool ↦ (p.1, p.1)) =
        diagonalBoolMeasure := by
    rw [diagonalBoolMeasure_def,
      show (fun p : Bool × Bool ↦ (p.1, p.1)) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  rw [mutualInfoRV_def, hmap, mutualInfo_diagonalBoolMeasure]

private lemma mutualInfoRV_ff2_eq_two_mul_log_two :
    let P₀ : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let Xff : ℕ → Bool × Bool → Bool := fun t ω ↦ if t = 1 then ω.1 else ω.2
    masseyDirectedInfo Xff Xff 2 P₀ = ENNReal.ofReal (2 * Real.log 2) := by
  intro P₀ Xff
  have hXff : ∀ t, Measurable (Xff t) := fun _ ↦ Measurable.of_discrete
  rw [masseyDirectedInfo_eq_sum]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  let e₁ : (Fin 1 → Bool) ≃ᵐ Bool :=
    { toFun := fun v ↦ v 0
      invFun := fun b _ ↦ b
      left_inv := fun v ↦ by
        funext j
        fin_cases j
        rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have h1 :
      condMutualInfoRV (fun ω ↦ Xff 1 ω) (signalPrefix Xff 1) (signalPrefix Xff 0) P₀ =
        ENNReal.ofReal (Real.log 2) := by
    have hcond_const :
        signalPrefix Xff 0 = fun _ : Bool × Bool ↦ fun j : Fin 0 ↦ j.elim0 := by
      funext ω j
      exact j.elim0
    rw [hcond_const, condMutualInfoRV_const_cond_of_measurable _ (hXff 1).aemeasurable
      (measurable_signalPrefix hXff 1).aemeasurable]
    have hcomp : (Prod.fst : Bool × Bool → Bool) = e₁ ∘ signalPrefix Xff 1 := by
      funext ω
      simp [e₁, signalPrefix_apply, Xff]
    have hmi1 :
        mutualInfoRV (fun ω ↦ Xff 1 ω) (signalPrefix Xff 1) P₀ =
          mutualInfoRV (Prod.fst : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool) P₀ := by
      have hX1 : (fun ω ↦ Xff 1 ω) = Prod.fst := rfl
      rw [hX1, hcomp]
      refine le_antisymm ?_ ?_
      · have h := mutualInfoRV_comp_le (P := P₀) (e₁.measurable.comp
            (measurable_signalPrefix hXff 1)).aemeasurable
          (e₁.measurable.comp (measurable_signalPrefix hXff 1)).aemeasurable
          measurable_id e₁.symm.measurable
        have hinv : (⇑e₁.symm ∘ ⇑e₁ ∘ signalPrefix Xff 1) = signalPrefix Xff 1 := by
          funext ω
          exact e₁.left_inv _
        dsimp only [Function.id_comp] at h
        rwa [hinv] at h
      · have h := mutualInfoRV_comp_le (P := P₀) (e₁.measurable.comp
            (measurable_signalPrefix hXff 1)).aemeasurable
          (measurable_signalPrefix hXff 1).aemeasurable measurable_id e₁.measurable
        dsimp only [Function.id_comp] at h
        exact h
    rw [hmi1, mutualInfoRV_fst_fst_uniformBoolProd]
  have h2 :
      condMutualInfoRV (fun ω ↦ Xff 2 ω) (signalPrefix Xff 2) (signalPrefix Xff 1) P₀ =
        ENNReal.ofReal (Real.log 2) := by
    let e₂ : (Fin 2 → Bool) ≃ᵐ Bool × Bool :=
      { toFun := fun v ↦ (v 1, v 0)
        invFun := fun p ↦ ![p.2, p.1]
        left_inv := fun v ↦ by
          funext j
          fin_cases j <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hstepA :
        condMutualInfoRV (fun ω ↦ Xff 2 ω) (signalPrefix Xff 2) (signalPrefix Xff 1) P₀ =
          condMutualInfoRV (Prod.snd : Bool × Bool → Bool)
            (fun p : Bool × Bool ↦ (p.2, p.1)) (signalPrefix Xff 1) P₀ := by
      have hcomp :
          (fun p : Bool × Bool ↦ (p.2, p.1)) = e₂ ∘ signalPrefix Xff 2 := by
        funext p
        simp [e₂, signalPrefix_apply, Xff]
      rw [hcomp]
      exact (condMutualInfoRV_comp_equiv_right e₂ (hXff 2).aemeasurable
        (measurable_signalPrefix hXff 2).aemeasurable
        (measurable_signalPrefix hXff 1).aemeasurable).symm
    have hstepB :
        condMutualInfoRV (Prod.snd : Bool × Bool → Bool)
            (fun p : Bool × Bool ↦ (p.2, p.1)) (signalPrefix Xff 1) P₀ =
          condMutualInfoRV (Prod.snd : Bool × Bool → Bool)
            (fun p : Bool × Bool ↦ (p.2, p.1)) (Prod.fst : Bool × Bool → Bool) P₀ := by
      have hcomp : (Prod.fst : Bool × Bool → Bool) = e₁ ∘ signalPrefix Xff 1 := by
        funext ω
        simp [e₁, signalPrefix_apply, Xff]
      conv_rhs => arg 3; rw [hcomp]
      exact (condMutualInfoRV_comp_cond_equiv (P := P₀) e₁ measurable_snd.aemeasurable
        (Measurable.of_discrete :
          Measurable fun p : Bool × Bool ↦ (p.2, p.1)).aemeasurable
        (measurable_signalPrefix hXff 1).aemeasurable).symm
    have hstepC :
        condMutualInfoRV (Prod.snd : Bool × Bool → Bool)
            (fun p : Bool × Bool ↦ (p.2, p.1)) (Prod.fst : Bool × Bool → Bool) P₀ =
          condMutualInfoRV (Prod.snd : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool) P₀ :=
      condMutualInfoRV_prod_comp_right (f := fun q : Bool × Bool ↦ q.2)
        measurable_snd.aemeasurable measurable_snd.aemeasurable measurable_fst.aemeasurable
        Measurable.of_discrete
    have hstepD :
        condMutualInfoRV (Prod.snd : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool) P₀ =
          ENNReal.ofReal (Real.log 2) := by
      have hleft := mutualInfoRV_prod_left_eq_add
        (X := (Prod.snd : Bool × Bool → Bool)) (Y := (Prod.snd : Bool × Bool → Bool))
        (Z := (Prod.fst : Bool × Bool → Bool)) (P := P₀)
        measurable_snd.aemeasurable measurable_snd.aemeasurable measurable_fst.aemeasurable
      have hmi_zero :
          mutualInfoRV (Prod.fst : Bool × Bool → Bool) (Prod.snd : Bool × Bool → Bool) P₀ = 0 := by
        rw [mutualInfoRV_def, show (fun p : Bool × Bool ↦ (p.1, p.2)) = id from rfl,
          Measure.map_id]
        exact mutualInfo_prod uniformBoolMeasure uniformBoolMeasure
      have hmi_swap :
          mutualInfoRV (fun p : Bool × Bool ↦ (p.2, p.1)) Prod.snd P₀ =
            ENNReal.ofReal (Real.log 2) := by
        have hmap :
            (P₀.map fun p : Bool × Bool ↦ ((p.2, p.1), p.2)) =
              P₀.map fun p : Bool × Bool ↦ ((p.1, p.2), p.1) := by
          rw [show (fun p : Bool × Bool ↦ ((p.2, p.1), p.2)) =
              (fun p : Bool × Bool ↦ ((p.1, p.2), p.1)) ∘ Prod.swap from rfl,
            ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap]
        have heq_comm :
            mutualInfoRV (fun p : Bool × Bool ↦ (p.1, p.2)) Prod.fst P₀ =
              mutualInfoRV (fun p : Bool × Bool ↦ (p.2, p.1)) Prod.fst P₀ := by
          refine le_antisymm ?_ ?_
          · have h := mutualInfoRV_comp_le (P := P₀)
              (Measurable.of_discrete :
                Measurable fun p : Bool × Bool ↦ (p.2, p.1)).aemeasurable
              measurable_fst.aemeasurable MeasurableEquiv.prodComm.measurable measurable_id
            dsimp only [Function.id_comp] at h
            exact h
          · have h := mutualInfoRV_comp_le (P := P₀)
              (Measurable.of_discrete :
                Measurable fun p : Bool × Bool ↦ (p.1, p.2)).aemeasurable
              measurable_fst.aemeasurable MeasurableEquiv.prodComm.symm.measurable measurable_id
            dsimp only [Function.id_comp] at h
            exact h
        rw [mutualInfoRV_def, hmap, ← mutualInfoRV_def, heq_comm,
          mutualInfoRV_prod_left_eq_add measurable_snd.aemeasurable measurable_fst.aemeasurable
            measurable_fst.aemeasurable]
        have hself0 :
            condMutualInfoRV (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool)
              (Prod.fst : Bool × Bool → Bool) P₀ = 0 := by
          have h := condMutualInfoRV_eq_zero_of_comp_right (P := P₀) (f := id)
            measurable_snd.aemeasurable measurable_fst.aemeasurable measurable_id
          dsimp only [Function.id_comp] at h
          exact h
        rw [hself0, add_zero, mutualInfoRV_fst_fst_uniformBoolProd]
      rw [hmi_swap, hmi_zero, zero_add] at hleft
      exact hleft.symm
    rw [hstepA, hstepB, hstepC, hstepD]
  rw [h1, h2, ← ENNReal.ofReal_add (Real.log_nonneg one_le_two) (Real.log_nonneg one_le_two),
    two_mul]

/-- Strict feedback and forward-delay separation examples on `Bool`: there exist a probability
space and discrete-time binary processes exhibiting both (1) a strict feedback gap
$I(X^2 \to Y^2) < I_P(X^2; Y^2)$ and (2) a strict forward-delay gap
$I_1(X^2 \to Y^2) < I_0(X^2 \to Y^2)$ with positive finite directed information. -/
theorem exists_directedInfo_lt_mutualInfoRV_and_delay_gap :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      (∃ X Y : ℕ → Ω → Bool,
        masseyDirectedInfo X Y 2 P < mutualInfoRV (signalPrefix X 2) (signalPrefix Y 2) P) ∧
      (∃ (d : ℕ → ℕ) (X Y : ℕ → Ω → Bool),
        0 < masseyDirectedInfo X Y 2 P ∧
        masseyDirectedInfo X Y 2 P ≠ ∞ ∧
        directedInfo d X Y 2 P < masseyDirectedInfo X Y 2 P) := by
  let P₀ : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  refine ⟨Bool × Bool, inferInstance, P₀, inferInstance, ?_, ?_⟩
  · -- Pure unit-delay feedback example: X(1) = false, Y(1) = ω.1, X(2) = ω.1, Y(2) = ω.2
    let Xfb : ℕ → Bool × Bool → Bool := fun t ω ↦ if t = 1 then false else ω.1
    let Yfb : ℕ → Bool × Bool → Bool := fun t ω ↦ if t = 1 then ω.1 else ω.2
    refine ⟨Xfb, Yfb, ?_⟩
    have hXfb : ∀ t, Measurable (Xfb t) := fun _ ↦ Measurable.of_discrete
    have hYfb : ∀ t, Measurable (Yfb t) := fun _ ↦ Measurable.of_discrete
    have hfwd_zero : masseyDirectedInfo Xfb Yfb 2 P₀ = 0 := by
      rw [masseyDirectedInfo_eq_sum]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      have h1 :
          condMutualInfoRV (fun ω ↦ Yfb 1 ω) (signalPrefix Xfb 1) (signalPrefix Yfb 0) P₀ =
            0 := by
        have hconst : signalPrefix Xfb 1 =
            (fun _ : Fin 0 → Bool ↦ fun _ : Fin 1 ↦ false) ∘ signalPrefix Yfb 0 := by
          funext ω j
          fin_cases j
          simp [signalPrefix_apply, Xfb]
        rw [hconst]
        exact condMutualInfoRV_eq_zero_of_comp_right (hYfb 1).aemeasurable
          (measurable_signalPrefix hYfb 0).aemeasurable measurable_const
      have h2 :
          condMutualInfoRV (fun ω ↦ Yfb 2 ω) (signalPrefix Xfb 2) (signalPrefix Yfb 1) P₀ =
            0 := by
        let g : (Fin 1 → Bool) → Fin 2 → Bool := fun y ↦ Fin.cons false y
        have hcomp : signalPrefix Xfb 2 = g ∘ signalPrefix Yfb 1 := by
          funext ω j
          refine Fin.cases ?_ ?_ j
          · simp [g, signalPrefix_apply, Xfb]
          · intro i
            fin_cases i
            simp [g, signalPrefix_apply, Xfb, Yfb]
        rw [hcomp]
        exact condMutualInfoRV_eq_zero_of_comp_right (hYfb 2).aemeasurable
          (measurable_signalPrefix hYfb 1).aemeasurable Measurable.of_discrete
      rw [h1, h2, add_zero]
    have hrev_pos :
        masseyDirectedInfo (zeroConsProcess false Yfb) Xfb 2 P₀ =
          ENNReal.ofReal (Real.log 2) := by
      rw [masseyDirectedInfo_eq_sum]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      have h1 :
          condMutualInfoRV (fun ω ↦ Xfb 1 ω)
            (signalPrefix (zeroConsProcess false Yfb) 1)
            (signalPrefix Xfb 0) P₀ = 0 := by
        have hconst :
            (fun ω ↦ Xfb 1 ω) = (fun _ : Fin 0 → Bool ↦ false) ∘ signalPrefix Xfb 0 := rfl
        rw [hconst]
        exact condMutualInfoRV_eq_zero_of_comp_left
          (measurable_signalPrefix (measurable_zeroConsProcess false hYfb) 1).aemeasurable
          (measurable_signalPrefix hXfb 0).aemeasurable measurable_const
      have h2 :
          condMutualInfoRV (fun ω ↦ Xfb 2 ω)
            (signalPrefix (zeroConsProcess false Yfb) 2)
            (signalPrefix Xfb 1) P₀ = ENNReal.ofReal (Real.log 2) := by
        have hpref2 :
            signalPrefix (zeroConsProcess false Yfb) 2 =
              fun ω : Bool × Bool ↦ Fin.cons false (fun _ : Fin 1 ↦ ω.1) := by
          funext ω j
          refine Fin.cases ?_ ?_ j
          · simp [signalPrefix_apply]
          · intro i
            fin_cases i
            simp [signalPrefix_apply, Yfb]
        have hcond_const :
            signalPrefix Xfb 1 = fun _ : Bool × Bool ↦ fun _ : Fin 1 ↦ false := by
          funext ω j
          fin_cases j
          simp [signalPrefix_apply, Xfb]
        rw [hpref2, hcond_const,
          condMutualInfoRV_const_cond_of_measurable _ (hXfb 2).aemeasurable
            Measurable.of_discrete.aemeasurable]
        have hx2 : Xfb 2 = Prod.fst := rfl
        rw [hx2]
        let f : (Fin 2 → Bool) → Bool := fun v ↦ v 1
        let g : Bool → (Fin 2 → Bool) := fun b ↦ Fin.cons false (fun _ : Fin 1 ↦ b)
        refine le_antisymm ?_ ?_
        · have hgf : (fun ω : Bool × Bool ↦ Fin.cons false (fun _ : Fin 1 ↦ ω.1)) =
              g ∘ (Prod.fst : Bool × Bool → Bool) := rfl
          rw [hgf, ← mutualInfoRV_fst_fst_uniformBoolProd]
          have h := mutualInfoRV_comp_le (P := P₀) measurable_fst.aemeasurable
            measurable_fst.aemeasurable measurable_id (Measurable.of_discrete : Measurable g)
          dsimp only [Function.id_comp] at h
          exact h
        · have hfg : (Prod.fst : Bool × Bool → Bool) =
              f ∘ fun ω : Bool × Bool ↦ Fin.cons false (fun _ : Fin 1 ↦ ω.1) := rfl
          conv_rhs => arg 2; rw [hfg]
          rw [← mutualInfoRV_fst_fst_uniformBoolProd]
          have h := mutualInfoRV_comp_le (P := P₀) measurable_fst.aemeasurable
            (Measurable.of_discrete : Measurable fun ω : Bool × Bool ↦
              Fin.cons false (fun _ : Fin 1 ↦ ω.1)).aemeasurable
            measurable_id (Measurable.of_discrete : Measurable f)
          dsimp only [Function.id_comp] at h
          exact h
      rw [h1, h2, zero_add]
    rw [← masseyDirectedInfo_add_zeroCons_eq_mutualInfoRV false 2 hXfb hYfb,
      hfwd_zero, hrev_pos, zero_add, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · -- Memoryless feedforward example: X(1) = ω.1, X(2) = ω.2, Y = X, delay d ≡ 1
    let Xff : ℕ → Bool × Bool → Bool := fun t ω ↦ if t = 1 then ω.1 else ω.2
    refine ⟨fun _ ↦ 1, Xff, Xff, ?_, ?_, ?_⟩
    · rw [mutualInfoRV_ff2_eq_two_mul_log_two, ENNReal.ofReal_pos]
      exact mul_pos zero_lt_two (Real.log_pos one_lt_two)
    · rw [mutualInfoRV_ff2_eq_two_mul_log_two]
      exact ENNReal.ofReal_ne_top
    · have hXff : ∀ t, Measurable (Xff t) := fun _ ↦ Measurable.of_discrete
      have hd1 : directedInfo (fun _ ↦ 1) Xff Xff 2 P₀ = 0 := by
        rw [directedInfo_def]
        have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
        rw [hIcc, Finset.sum_pair (by decide)]
        have h1 :
            condMutualInfoRV (fun ω ↦ Xff 1 ω) (signalPrefix Xff (1 - 1))
              (signalPrefix Xff 0) P₀ = 0 := by
          have hconst : signalPrefix Xff (1 - 1) =
              (fun _ : Fin 0 → Bool ↦ fun j : Fin 0 ↦ j.elim0) ∘ signalPrefix Xff 0 := by
            funext ω j
            exact j.elim0
          conv_lhs => arg 2; rw [hconst]
          exact condMutualInfoRV_eq_zero_of_comp_right (P := P₀)
            (f := fun _ : Fin 0 → Bool ↦ fun j : Fin 0 ↦ j.elim0)
            (hXff 1).aemeasurable (measurable_signalPrefix hXff 0).aemeasurable measurable_const
        have h2 :
            condMutualInfoRV (fun ω ↦ Xff 2 ω) (signalPrefix Xff (2 - 1))
              (signalPrefix Xff 1) P₀ = 0 := by
          have hid : signalPrefix Xff (2 - 1) = id ∘ signalPrefix Xff 1 := rfl
          rw [hid]
          exact condMutualInfoRV_eq_zero_of_comp_right (hXff 2).aemeasurable
            (measurable_signalPrefix hXff 1).aemeasurable measurable_id
        rw [h1, h2, add_zero]
      rw [hd1, mutualInfoRV_ff2_eq_two_mul_log_two, ENNReal.ofReal_pos]
      exact mul_pos zero_lt_two (Real.log_pos one_lt_two)

end SeparationExamples

end PaperLib.InformationTheory
