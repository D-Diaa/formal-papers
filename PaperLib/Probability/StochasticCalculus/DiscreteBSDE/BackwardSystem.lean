module

public import PaperLib.Probability.StochasticCalculus.DiscreteBSDE.ForwardSystem

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder

/-!
# Linear Mean-Field Backward Stochastic Difference Equations and Adjoint Representation

Defines the one-step backward operator `mfBackwardStep`, conditional martingale-difference
component `mfBackwardQ`, and backward recursive solution `mfLinearBackward`, proves adaptedness,
$L^2$-regularity, conditional contraction, and a.e. uniqueness, establishes forward–backward
one-step and telescoping duality, and proves the $L^2$-adjoint representation via `mfTransitionOp`.

## Main declarations

* `PaperLib.ProbabilityTheory.mfBackwardStep`, `PaperLib.ProbabilityTheory.mfBackwardStep_def`,
  `PaperLib.ProbabilityTheory.mfBackwardStep_apply`: one-step linear mean-field backward
  expression.
* `PaperLib.ProbabilityTheory.mfBackwardQ`, `PaperLib.ProbabilityTheory.mfBackwardQ_def`,
  `PaperLib.ProbabilityTheory.mfBackwardQ_apply`,
  `PaperLib.ProbabilityTheory.stronglyMeasurable_mfBackwardQ`,
  `PaperLib.ProbabilityTheory.memLp_mfBackwardQ`,
  `PaperLib.ProbabilityTheory.integral_norm_mfBackwardQ_sq_le`: backward noise component $q_k^j$
  and conditional Cauchy–Schwarz contraction.
* `PaperLib.ProbabilityTheory.mfLinearBackward`,
  `PaperLib.ProbabilityTheory.mfLinearBackward_def`,
  `PaperLib.ProbabilityTheory.mfLinearBackward_of_ge`,
  `PaperLib.ProbabilityTheory.mfLinearBackward_at_horizon`,
  `PaperLib.ProbabilityTheory.mfLinearBackward_of_le`,
  `PaperLib.ProbabilityTheory.stronglyMeasurable_mfLinearBackward`,
  `PaperLib.ProbabilityTheory.memLp_mfLinearBackward`,
  `PaperLib.ProbabilityTheory.mfLinearBackward_unique`: backward recursive solution, regularity,
  and a.e. uniqueness.
* `PaperLib.ProbabilityTheory.mfForwardBackward_step_duality`,
  `PaperLib.ProbabilityTheory.mfForwardBackward_telescoping_duality`,
  `PaperLib.ProbabilityTheory.mfLinearBackward_inner_mfLinearForward`,
  `PaperLib.ProbabilityTheory.mfLinearBackward_inner_mfLinearForward_zero`: forward–backward
  duality.
* `PaperLib.ProbabilityTheory.mfLinearBackward_toLp_eq_adjoint`,
  `PaperLib.ProbabilityTheory.mfLinearBackward_ae_eq_condExp_adjoint`: $L^2$-adjoint
  representation.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

section Helpers

private lemma nonneg_of_bound_b {Ω F : Type*} [NormedAddCommGroup F] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {T : Ω → F} {M : ℝ} (hT : ∀ ω, ‖T ω‖ ≤ M) :
    0 ≤ M := by
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero P; exact (norm_nonneg (T ω₀)).trans (hT ω₀)

private lemma stronglyMeasurable_clm_adjoint_apply {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {B : Ω → (E →L[ℝ] E)} (hB : StronglyMeasurable[m] B) {X : Ω → E}
    (hX : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ (B ω).adjoint (X ω)) :=
  isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    ((ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable hB).prodMk hX)

private lemma memLp_clm_apply {Ω E : Type*} {_mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Ω → (E →L[ℝ] E)} (hB : AEStronglyMeasurable B P) {M : ℝ} (hBb : ∀ ω, ‖B ω‖ ≤ M)
    {X : Ω → E} (hX : MemLp X 2 P) : MemLp (fun ω ↦ B ω (X ω)) 2 P :=
  hX.of_le_mul (c := |M|) (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hB.prodMk hX.aestronglyMeasurable)) (ae_of_all _ fun ω ↦
      (ContinuousLinearMap.le_opNorm (B ω) (X ω)).trans
        (mul_le_mul_of_nonneg_right ((hBb ω).trans (le_abs_self M)) (norm_nonneg _)))

private lemma memLp_clm_adjoint_apply {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {B : Ω → (E →L[ℝ] E)} (hB : AEStronglyMeasurable B P) {M : ℝ} (hBb : ∀ ω, ‖B ω‖ ≤ M)
    {X : Ω → E} (hX : MemLp X 2 P) : MemLp (fun ω ↦ (B ω).adjoint (X ω)) 2 P :=
  memLp_clm_apply (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hB)
    (fun ω ↦ by rw [LinearIsometryEquiv.norm_map]; exact hBb ω) hX

private lemma memLp_discreteIncrement_smul_b {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} {N : ℕ} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : IsDiscreteNoiseProcess ℱ w h N P) {k : ℕ} (hk : k ≤ N) (j : Fin d)
    {X : Ω → E} (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 P) :
    MemLp (fun ω ↦ discreteIncrement w k ω j • X ω) 2 P :=
  have := hw.isProbabilityMeasure
  memLp_smul_of_stronglyMeasurable_condSq (ℱ.le k) hX_meas hX_L2
    (memLp_two_discreteIncrement_comp hw hk j) hw.h_pos.le (hw.condExp_sq k hk j).le

private lemma integrable_inner_of_memLp_two {Ω E : Type*} {_mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) P :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

private lemma condExpL2_coe_ae_eq_b {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ mΩ) [IsProbabilityMeasure P] (u : Lp E 2 P) :
    P[(u : Ω → E) | m] =ᵐ[P] (condExpL2 E ℝ hm u : Ω → E) := by
  have hce := (Lp.memLp u).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn] at hce; exact hce.symm

private lemma memLp_condExp_of_Lp_b {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ mΩ) [IsProbabilityMeasure P] (u : Lp E 2 P) : MemLp (P[(u : Ω → E) | m]) 2 P :=
  (Lp.memLp (condExpL2 E ℝ hm u : Lp E 2 P)).ae_eq (condExpL2_coe_ae_eq_b hm u).symm

private lemma sum_Icc_sub (f : ℕ → ℝ) {r N : ℕ} (hr : r ≤ N + 1) :
    ∑ s ∈ Finset.Icc r N, (f (s + 1) - f s) = f (N + 1) - f r := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr
  induction m generalizing N with
  | zero =>
      have hN : N + 1 = r := by omega
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hN, sub_self]
  | succ m ih =>
      rcases N with _ | N'
      · have hr0 : r = 0 := by omega
        subst hr0; simp
      · have hI : Finset.Icc r (N' + 1) = insert (N' + 1) (Finset.Icc r N') := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hI, Finset.sum_insert (by simp), ih (by omega) (by omega)]; ring

end Helpers

/-! ### Backward step, noise component $q_k^j$, and recursive solution -/

section BackwardStep
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ}
  (A : E →L[ℝ] E) (B : Fin d → (E →L[ℝ] E)) (l : E)

/-- One-step linear mean-field backward expression
$(cp + A^* cp) + E_{A_1, p} + \sum_{j=1}^d ((B^j)^* q^j + E_{B_1, q}^j) - l$. -/
noncomputable def mfBackwardStep (cp E_A1_p : E) (q E_B1_q : Fin d → E) : E :=
  (cp + A.adjoint cp) + E_A1_p + ∑ j : Fin d, ((B j).adjoint (q j) + E_B1_q j) - l

/-- Definitional equation for `mfBackwardStep`. -/
theorem mfBackwardStep_def : mfBackwardStep A B l = fun cp E_A1_p q E_B1_q ↦
    (cp + A.adjoint cp) + E_A1_p + ∑ j : Fin d, ((B j).adjoint (q j) + E_B1_q j) - l := by rfl

/-- Pointwise evaluation of `mfBackwardStep`. -/
@[simp, grind =]
theorem mfBackwardStep_apply (cp E_A1_p : E) (q E_B1_q : Fin d → E) :
    mfBackwardStep A B l cp E_A1_p q E_B1_q =
      (cp + A.adjoint cp) + E_A1_p + ∑ j : Fin d, ((B j).adjoint (q j) + E_B1_q j) - l := by rfl

end BackwardStep

section BackwardQ
variable {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}

/-- Backward martingale-difference noise component
$q_k^j = \mathbb{E}_P[\Delta w_k^j \, p_{k+1} \mid \mathcal{F}_k]$. -/
noncomputable def mfBackwardQ [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (P : Measure Ω) (k : ℕ) (j : Fin d) : Ω → E :=
  P[fun ω ↦ discreteIncrement w k ω j • p (k + 1) ω | ℱ k]

/-- Definitional equation for `mfBackwardQ`. -/
theorem mfBackwardQ_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (P : Measure Ω) (k : ℕ) (j : Fin d) :
    mfBackwardQ p ℱ w P k j = P[fun ω ↦ discreteIncrement w k ω j • p (k + 1) ω | ℱ k] := by rfl

/-- Pointwise evaluation of `mfBackwardQ`. -/
@[simp, grind =]
theorem mfBackwardQ_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (P : Measure Ω) (k : ℕ) (j : Fin d) (ω : Ω) :
    mfBackwardQ p ℱ w P k j ω =
      P[fun ω' ↦ discreteIncrement w k ω' j • p (k + 1) ω' | ℱ k] ω := by rfl

/-- `mfBackwardQ p ℱ w P k j` is strongly $\mathcal{F}_k$-measurable. -/
theorem stronglyMeasurable_mfBackwardQ [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (P : Measure Ω) (k : ℕ) (j : Fin d) :
    StronglyMeasurable[ℱ k] (mfBackwardQ p ℱ w P k j) := by
  exact stronglyMeasurable_condExp

/-- Square-integrability of `mfBackwardQ p ℱ w P k j` when $p_{k+1} \in L^2(P; E)$ and $k \le N$.
-/
theorem memLp_mfBackwardQ [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} {N : ℕ} {P : Measure Ω}
    (hw : IsDiscreteNoiseProcess ℱ w h N P) {p : ℕ → Ω → E} {k : ℕ} (hk : k ≤ N)
    (hp : MemLp (p (k + 1)) 2 P) (j : Fin d) :
    MemLp (mfBackwardQ p ℱ w P k j) 2 P := by
  have := hw.isProbabilityMeasure
  exact memLp_condExp_smul_of_condSq (ℱ.le k) hp (memLp_two_discreteIncrement_comp hw hk j)
    hw.h_pos.le (hw.condExp_sq k hk j).le

/-- Conditional second-moment contraction for `mfBackwardQ`:
$\mathbb{E}_P[\|q_k^j\|^2] \le h \, \mathbb{E}_P[\|p_{k+1}\|^2]$. -/
theorem integral_norm_mfBackwardQ_sq_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h : ℝ} {N : ℕ} {P : Measure Ω} (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {p : ℕ → Ω → E} {k : ℕ} (hk : k ≤ N) (hp : MemLp (p (k + 1)) 2 P) (j : Fin d) :
    ∫ ω, ‖mfBackwardQ p ℱ w P k j ω‖ ^ 2 ∂P ≤ h * ∫ ω, ‖p (k + 1) ω‖ ^ 2 ∂P := by
  have := hw.isProbabilityMeasure
  exact integral_norm_condExp_smul_sq_le_of_condSq (ℱ.le k) hp
    (memLp_two_discreteIncrement_comp hw hk j) hw.h_pos.le (hw.condExp_sq k hk j).le

end BackwardQ

section LinearBackward
variable {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section BackwardDef
variable (A A₁ : ℕ → Ω → (E →L[ℝ] E)) (B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E))
  (l : ℕ → Ω → E) (h_term : Ω → E) (ℱ : Filtration ℕ mΩ)
  (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) (N : ℕ)

/-- Recursive solution $p = (p_k)_{k=0}^{N+1}$ of the linear mean-field backward stochastic
difference equation with terminal datum $p_{N+1} = -h_{\mathrm{term}}$. -/
noncomputable def mfLinearBackward (k : ℕ) : Ω → E :=
  Nat.rec (-h_term) (fun m p_next ω ↦
    mfBackwardStep (A (N - m) ω) (fun j ↦ B (N - m) j ω) (l (N - m) ω)
      (P[p_next | ℱ (N - m)] ω) (∫ y, (A₁ (N - m) y).adjoint (p_next y) ∂P)
      (fun j ↦ P[fun ω' ↦ discreteIncrement w (N - m) ω' j • p_next ω' | ℱ (N - m)] ω)
      (fun j ↦ ∫ y, (B₁ (N - m) j y).adjoint
        (P[fun ω' ↦ discreteIncrement w (N - m) ω' j • p_next ω' | ℱ (N - m)] y) ∂P))
    (N + 1 - k)

/-- Definitional equation for `mfLinearBackward`. -/
theorem mfLinearBackward_def (k : ℕ) :
    mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k =
      Nat.rec (-h_term) (fun m p_next ω ↦
        mfBackwardStep (A (N - m) ω) (fun j ↦ B (N - m) j ω) (l (N - m) ω)
          (P[p_next | ℱ (N - m)] ω) (∫ y, (A₁ (N - m) y).adjoint (p_next y) ∂P)
          (fun j ↦ P[fun ω' ↦ discreteIncrement w (N - m) ω' j • p_next ω' | ℱ (N - m)] ω)
          (fun j ↦ ∫ y, (B₁ (N - m) j y).adjoint
            (P[fun ω' ↦ discreteIncrement w (N - m) ω' j • p_next ω' | ℱ (N - m)] y) ∂P))
        (N + 1 - k) := by rfl

/-- Beyond or at the horizon $N + 1 \le k$, `mfLinearBackward` equals $-h_{\mathrm{term}}$. -/
theorem mfLinearBackward_of_ge {k : ℕ} (hk : N + 1 ≤ k) :
    mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k = -h_term := by
  rw [mfLinearBackward_def, Nat.sub_eq_zero_of_le hk]; rfl

/-- Terminal condition of `mfLinearBackward` at time $N + 1$. -/
@[simp]
theorem mfLinearBackward_at_horizon :
    mfLinearBackward A A₁ B B₁ l h_term ℱ w P N (N + 1) = -h_term :=
  mfLinearBackward_of_ge A A₁ B B₁ l h_term ℱ w P N le_rfl

/-- Backward one-step recurrence for `mfLinearBackward` at $k \le N$. -/
theorem mfLinearBackward_of_le {k : ℕ} (hk : k ≤ N) :
    mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k = fun ω ↦
      mfBackwardStep (A k ω) (fun j ↦ B k j ω) (l k ω)
        (P[mfLinearBackward A A₁ B B₁ l h_term ℱ w P N (k + 1) | ℱ k] ω)
        (∫ y, (A₁ k y).adjoint (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N (k + 1) y) ∂P)
        (fun j ↦ mfBackwardQ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N) ℱ w P k j ω)
        (fun j ↦ ∫ y, (B₁ k j y).adjoint
          (mfBackwardQ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N) ℱ w P k j y) ∂P) := by
  have h1 : N + 1 - k = (N - k) + 1 := by omega
  have h2 : N - (N - k) = k := by omega
  have h3 : N - k = N + 1 - (k + 1) := by omega
  rw [mfLinearBackward_def, h1]; dsimp only; rw [h2]; simp_rw [h3]; rfl

end BackwardDef

section BackwardRegularity
variable {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {h : ℝ} {N : ℕ} {P : Measure Ω}

/-- Adaptedness of `mfLinearBackward`: for all $k \le N + 1$, `mfLinearBackward ... k` is
strongly $\mathcal{F}_k$-measurable. -/
theorem stronglyMeasurable_mfLinearBackward
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    {l : ℕ → Ω → E} {h_term : Ω → E}
    (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k))
    (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j))
    (hl : ∀ k ≤ N, StronglyMeasurable[ℱ k] (l k))
    (hh : StronglyMeasurable[ℱ (N + 1)] h_term) {k : ℕ} (hk : k ≤ N + 1) :
    StronglyMeasurable[ℱ k] (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  induction m generalizing k with
  | zero =>
      have hkN : k = N + 1 := by omega
      subst hkN; rw [mfLinearBackward_at_horizon]; exact hh.neg
  | succ m _ =>
      have hkN : k ≤ N := by omega
      rw [mfLinearBackward_of_le A A₁ B B₁ l h_term ℱ w P N hkN]
      simp_rw [mfBackwardStep_apply]
      refine ((((stronglyMeasurable_condExp.add
        (stronglyMeasurable_clm_adjoint_apply (hA k hkN) stronglyMeasurable_condExp)).add
        stronglyMeasurable_const).add (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          (stronglyMeasurable_clm_adjoint_apply (hB k hkN j)
            (stronglyMeasurable_mfBackwardQ _ ℱ w P k j)).add
            stronglyMeasurable_const)).sub (hl k hkN))

/-- Square-integrability of `mfLinearBackward ... k` for all $k \le N + 1$. -/
theorem memLp_mfLinearBackward (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    {l : ℕ → Ω → E} {h_term : Ω → E}
    (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) {M_A : ℕ → ℝ}
    (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k)
    (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j)) {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
    (hlL : ∀ k ≤ N, MemLp (l k) 2 P) (hhL : MemLp h_term 2 P) {k : ℕ} (hk : k ≤ N + 1) :
    MemLp (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k) 2 P := by
  have hp : IsProbabilityMeasure P := hw.isProbabilityMeasure
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  induction m generalizing k with
  | zero =>
      have hkN : k = N + 1 := by omega
      subst hkN; rw [mfLinearBackward_at_horizon]; exact hhL.neg
  | succ m ih =>
      have hkN : k ≤ N := by omega
      have hp_next := ih (by omega : k + 1 ≤ N + 1) (by omega)
      have hcp : MemLp (P[mfLinearBackward A A₁ B B₁ l h_term ℱ w P N (k + 1) | ℱ k]) 2 P :=
        hp_next.condExp one_le_two
      rw [mfLinearBackward_of_le A A₁ B B₁ l h_term ℱ w P N hkN]; simp_rw [mfBackwardStep_apply]
      refine (((hcp.add (memLp_clm_adjoint_apply
        ((hA k hkN).mono (ℱ.le k)).aestronglyMeasurable (hAb k hkN) hcp)).add
        (memLp_const _)).add (memLp_finsetSum Finset.univ fun j _ ↦
          (memLp_clm_adjoint_apply ((hB k hkN j).mono (ℱ.le k)).aestronglyMeasurable
            (hBb k hkN j) (memLp_mfBackwardQ hw hkN hp_next j)).add (memLp_const _))).sub
        (hlL k hkN)

/-- Almost-everywhere uniqueness of solutions to the linear mean-field backward stochastic
difference equation on $0 \le k \le N + 1$. -/
theorem mfLinearBackward_unique {A A₁ : ℕ → Ω → (E →L[ℝ] E)}
    {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)} {l : ℕ → Ω → E} {h_term : Ω → E}
    {p' : ℕ → Ω → E} {q' : ℕ → Fin d → Ω → E}
    (hpN : p' (N + 1) =ᵐ[P] -h_term)
    (hq_eq : ∀ k ≤ N, ∀ j,
      q' k j =ᵐ[P] P[fun ω ↦ discreteIncrement w k ω j • p' (k + 1) ω | ℱ k])
    (hp_eq : ∀ k ≤ N, p' k =ᵐ[P] fun ω ↦
      mfBackwardStep (A k ω) (fun j ↦ B k j ω) (l k ω)
        (P[p' (k + 1) | ℱ k] ω) (∫ y, (A₁ k y).adjoint (p' (k + 1) y) ∂P)
        (fun j ↦ q' k j ω) (fun j ↦ ∫ y, (B₁ k j y).adjoint (q' k j y) ∂P)) :
    (∀ k ≤ N + 1, p' k =ᵐ[P] mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k) ∧
      (∀ k ≤ N, ∀ j, q' k j =ᵐ[P]
        mfBackwardQ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N) ℱ w P k j) := by
  let p := mfLinearBackward A A₁ B B₁ l h_term ℱ w P N
  have hp_ind : ∀ m ≤ N + 1, p' (N + 1 - m) =ᵐ[P] p (N + 1 - m) := by
    intro m hm
    induction m with
    | zero => simpa only [Nat.sub_zero, p, mfLinearBackward_at_horizon] using hpN
    | succ m ih =>
        have hkN : N - m ≤ N := Nat.sub_le N m
        have hstep : N + 1 - (m + 1) = N - m := by omega
        have hnext : N - m + 1 = N + 1 - m := by omega
        have ih_next : p' (N - m + 1) =ᵐ[P] p (N - m + 1) := hnext ▸ ih (Nat.le_of_succ_le hm)
        have hq_ae : ∀ j, q' (N - m) j =ᵐ[P] mfBackwardQ p ℱ w P (N - m) j := fun j ↦
          (hq_eq (N - m) hkN j).trans (condExp_congr_ae
            (ih_next.mono fun ω hω ↦ by dsimp only; rw [hω]))
        have hce : P[p' (N - m + 1) | ℱ (N - m)] =ᵐ[P] P[p (N - m + 1) | ℱ (N - m)] :=
          condExp_congr_ae ih_next
        have hEA : ∫ y, (A₁ (N - m) y).adjoint (p' (N - m + 1) y) ∂P =
            ∫ y, (A₁ (N - m) y).adjoint (p (N - m + 1) y) ∂P :=
          integral_congr_ae (ih_next.mono fun y hy ↦ by dsimp only; rw [hy])
        have hEB : ∀ j, ∫ y, (B₁ (N - m) j y).adjoint (q' (N - m) j y) ∂P =
            ∫ y, (B₁ (N - m) j y).adjoint (mfBackwardQ p ℱ w P (N - m) j y) ∂P := fun j ↦
          integral_congr_ae ((hq_ae j).mono fun y hy ↦ by dsimp only; rw [hy])
        rw [hstep]
        filter_upwards [hp_eq (N - m) hkN, hce, ae_all_iff.mpr hq_ae] with ω hpω hceω hqω
        rw [hpω]
        change _ = mfLinearBackward A A₁ B B₁ l h_term ℱ w P N (N - m) ω
        rw [mfLinearBackward_of_le A A₁ B B₁ l h_term ℱ w P N hkN, hceω, hEA]
        congr 1
        · funext j; exact hqω j
        · funext j; exact hEB j
  have hp_all : ∀ k ≤ N + 1, p' k =ᵐ[P] p k := fun k hk ↦ by
    have h := hp_ind (N + 1 - k) (Nat.sub_le (N + 1) k)
    rwa [show N + 1 - (N + 1 - k) = k by omega] at h
  exact ⟨hp_all, fun k hk j ↦ (hq_eq k hk j).trans (condExp_congr_ae
    ((hp_all (k + 1) (Nat.succ_le_succ hk)).mono fun ω hω ↦ by dsimp only; rw [hω]))⟩

end BackwardRegularity
end LinearBackward

/-! ### Forward–backward one-step and telescoping duality -/

section Duality
variable {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} {N : ℕ} {P : Measure Ω}

/-- One-step forward–backward duality identity for an adapted $L^2$ step pair. -/
theorem mfForwardBackward_step_duality (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {k : ℕ} (hk : k ≤ N)
    {A_k A₁_k : Ω → (E →L[ℝ] E)} {B_k B₁_k : Fin d → Ω → (E →L[ℝ] E)}
    (hA : StronglyMeasurable[ℱ k] A_k) {M_A : ℝ} (hAb : ∀ ω, ‖A_k ω‖ ≤ M_A)
    (hA₁ : StronglyMeasurable[ℱ k] A₁_k) {M_A₁ : ℝ} (hA₁b : ∀ ω, ‖A₁_k ω‖ ≤ M_A₁)
    (hB : ∀ j, StronglyMeasurable[ℱ k] (B_k j)) {M_B : Fin d → ℝ} (hBb : ∀ j ω, ‖B_k j ω‖ ≤ M_B j)
    (hB₁ : ∀ j, StronglyMeasurable[ℱ k] (B₁_k j)) {M_B₁ : Fin d → ℝ}
    (hB₁b : ∀ j ω, ‖B₁_k j ω‖ ≤ M_B₁ j)
    {l_k φ_k : Ω → E} {ψ_k : Fin d → Ω → E}
    (hl_L2 : MemLp l_k 2 P) (hφ_L2 : MemLp φ_k 2 P)
    (hψ_meas : ∀ j, StronglyMeasurable[ℱ k] (ψ_k j)) (hψ_L2 : ∀ j, MemLp (ψ_k j) 2 P)
    {p_k p_next : Ω → E} {q_k : Fin d → Ω → E}
    (hp_next_L2 : MemLp p_next 2 P)
    (hq_eq : ∀ j, q_k j =ᵐ[P] P[fun ω ↦ discreteIncrement w k ω j • p_next ω | ℱ k])
    (hp_eq : p_k =ᵐ[P] fun ω ↦ mfBackwardStep (A_k ω) (fun j ↦ B_k j ω) (l_k ω)
      (P[p_next | ℱ k] ω) (∫ y, (A₁_k y).adjoint (p_next y) ∂P)
      (fun j ↦ q_k j ω) (fun j ↦ ∫ y, (B₁_k j y).adjoint (q_k j y) ∂P))
    {z_k z_next : Ω → E} (hz_meas : StronglyMeasurable[ℱ k] z_k) (hz_L2 : MemLp z_k 2 P)
    (hz_eq : z_next =ᵐ[P] fun ω ↦ mfLinearStep (A_k ω) (A₁_k ω) (fun j ↦ B_k j ω)
      (fun j ↦ B₁_k j ω) (φ_k ω) (fun j ↦ ψ_k j ω) (discreteIncrement w k ω)
      (z_k ω) (∫ y, z_k y ∂P)) :
    ∫ ω, inner ℝ (p_next ω) (z_next ω) ∂P - ∫ ω, inner ℝ (p_k ω) (z_k ω) ∂P =
      ∫ ω, inner ℝ (l_k ω) (z_k ω) ∂P + ∫ ω, inner ℝ (p_next ω) (φ_k ω) ∂P +
        ∑ j : Fin d, ∫ ω, inner ℝ (q_k j ω) (ψ_k j ω) ∂P := by
  have hp := hw.isProbabilityMeasure
  have hm := ℱ.le k
  have hAm : AEStronglyMeasurable A_k P := (hA.mono hm).aestronglyMeasurable
  have hA₁m : AEStronglyMeasurable A₁_k P := (hA₁.mono hm).aestronglyMeasurable
  have hBm : ∀ j, AEStronglyMeasurable (B_k j) P := fun j ↦ ((hB j).mono hm).aestronglyMeasurable
  have hB₁m : ∀ j, AEStronglyMeasurable (B₁_k j) P := fun j ↦
    ((hB₁ j).mono hm).aestronglyMeasurable
  have hcp_L2 : MemLp (P[p_next | ℱ k]) 2 P := hp_next_L2.condExp one_le_two
  have hq_L2 : ∀ j, MemLp (q_k j) 2 P := fun j ↦
    (memLp_condExp_smul_of_condSq hm hp_next_L2 (memLp_two_discreteIncrement_comp hw hk j)
      hw.h_pos.le (hw.condExp_sq k hk j).le).ae_eq (hq_eq j).symm
  have hdw_L2 : ∀ {C : Ω → (E →L[ℝ] E)}, StronglyMeasurable[ℱ k] C →
      ∀ {M : ℝ}, (∀ ω, ‖C ω‖ ≤ M) → ∀ {X : Ω → E}, StronglyMeasurable[ℱ k] X →
      MemLp X 2 P → ∀ (j : Fin d), MemLp (fun ω ↦ discreteIncrement w k ω j • C ω (X ω)) 2 P :=
    fun {_} hCm {_} hCb {_} hXm hXL j ↦
      memLp_discreteIncrement_smul_b hw hk j
        (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hCm.prodMk hXm))
        (memLp_clm_apply (hCm.mono hm).aestronglyMeasurable hCb hXL)
  have hid_eq : ∫ ω, inner ℝ (p_next ω) (z_k ω) ∂P =
      ∫ ω, inner ℝ (P[p_next | ℱ k] ω) (z_k ω) ∂P := by
    simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id] using
      integral_inner_condExp_eq hm hz_meas hz_L2
        (stronglyMeasurable_const (b := ContinuousLinearMap.id ℝ E))
        (fun _ ↦ ContinuousLinearMap.norm_id_le) hp_next_L2
  have hA_eq := integral_inner_condExp_eq hm hz_meas hz_L2 hA hAb hp_next_L2
  have hA₁_eq := integral_inner_meanField_adjoint_eq hA₁m hA₁b hp_next_L2
    (hz_L2.integrable one_le_two)
  have hB_eq : ∀ j, ∫ ω, inner ℝ (p_next ω) (discreteIncrement w k ω j • B_k j ω (z_k ω)) ∂P =
      ∫ ω, inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω) ∂P := fun j ↦
    (integral_inner_condExp_smul_eq hm hz_meas hz_L2 (hB j) (hBb j) hp_next_L2
      (memLp_two_discreteIncrement_comp hw hk j) (hw.condExp_sq k hk j).le).trans
      (integral_congr_ae ((hq_eq j).mono fun ω hω ↦ by dsimp only; rw [hω]))
  have hB₁_eq : ∀ j,
      ∫ ω, inner ℝ (p_next ω) (discreteIncrement w k ω j • B₁_k j ω (∫ y, z_k y ∂P)) ∂P =
      ∫ ω, inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω) ∂P := fun j ↦ by
    have h1 := integral_inner_condExp_smul_eq hm stronglyMeasurable_const
      (memLp_const (∫ y, z_k y ∂P)) (hB₁ j) (hB₁b j) hp_next_L2
      (memLp_two_discreteIncrement_comp hw hk j) (hw.condExp_sq k hk j).le
    have h2 : ∫ ω, inner ℝ ((B₁_k j ω).adjoint
          (P[fun ω' ↦ discreteIncrement w k ω' j • p_next ω' | ℱ k] ω)) (∫ y, z_k y ∂P) ∂P =
        ∫ ω, inner ℝ (q_k j ω) (B₁_k j ω (∫ y, z_k y ∂P)) ∂P :=
      integral_congr_ae ((hq_eq j).mono fun ω hω ↦ by
        dsimp only; rw [← hω, ContinuousLinearMap.adjoint_inner_left])
    exact h1.trans (h2.trans (integral_inner_meanField_adjoint_eq (hB₁m j) (hB₁b j) (hq_L2 j)
      (hz_L2.integrable one_le_two)))
  have hψ_eq : ∀ j, ∫ ω, inner ℝ (p_next ω) (discreteIncrement w k ω j • ψ_k j ω) ∂P =
      ∫ ω, inner ℝ (q_k j ω) (ψ_k j ω) ∂P := fun j ↦ by
    have h1 := integral_inner_condExp_smul_eq hm (hψ_meas j) (hψ_L2 j)
      (stronglyMeasurable_const (b := ContinuousLinearMap.id ℝ E))
      (fun _ ↦ ContinuousLinearMap.norm_id_le) hp_next_L2
      (memLp_two_discreteIncrement_comp hw hk j) (hw.condExp_sq k hk j).le
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id] at h1
    exact h1.trans (integral_congr_ae ((hq_eq j).mono fun ω hω ↦ by dsimp only; rw [hω]))
  have hi1 := integrable_inner_of_memLp_two hp_next_L2 hz_L2
  have hi2 := integrable_inner_of_memLp_two hp_next_L2 (memLp_clm_apply hAm hAb hz_L2)
  have hi3 := integrable_inner_of_memLp_two hp_next_L2
    (memLp_clm_apply hA₁m hA₁b (memLp_const (∫ y, z_k y ∂P)))
  have hi4 := integrable_inner_of_memLp_two hp_next_L2 hφ_L2
  have hij : ∀ j, Integrable (fun ω ↦
      inner ℝ (p_next ω) (discreteIncrement w k ω j • B_k j ω (z_k ω)) +
      inner ℝ (p_next ω) (discreteIncrement w k ω j • B₁_k j ω (∫ y, z_k y ∂P)) +
      inner ℝ (p_next ω) (discreteIncrement w k ω j • ψ_k j ω)) P := fun j ↦
    ((integrable_inner_of_memLp_two hp_next_L2 (hdw_L2 (hB j) (hBb j) hz_meas hz_L2 j)).add
      (integrable_inner_of_memLp_two hp_next_L2
        (hdw_L2 (hB₁ j) (hB₁b j) stronglyMeasurable_const (memLp_const _) j))).add
      (integrable_inner_of_memLp_two hp_next_L2
        (memLp_discreteIncrement_smul_b hw hk j (hψ_meas j) (hψ_L2 j)))
  have hsplit : ∫ ω, inner ℝ (p_next ω) (z_next ω) ∂P =
      (∫ ω, inner ℝ (p_next ω) (z_k ω) ∂P + ∫ ω, inner ℝ (p_next ω) (A_k ω (z_k ω)) ∂P +
        ∫ ω, inner ℝ (p_next ω) (A₁_k ω (∫ y, z_k y ∂P)) ∂P +
        ∫ ω, inner ℝ (p_next ω) (φ_k ω) ∂P) +
      ∑ j : Fin d, (∫ ω, inner ℝ (p_next ω) (discreteIncrement w k ω j • B_k j ω (z_k ω)) ∂P +
        ∫ ω, inner ℝ (p_next ω) (discreteIncrement w k ω j • B₁_k j ω (∫ y, z_k y ∂P)) ∂P +
        ∫ ω, inner ℝ (p_next ω) (discreteIncrement w k ω j • ψ_k j ω) ∂P) := by
    have h_ae : (fun ω ↦ inner ℝ (p_next ω) (z_next ω)) =ᵐ[P] fun ω ↦
        (inner ℝ (p_next ω) (z_k ω) + inner ℝ (p_next ω) (A_k ω (z_k ω)) +
          inner ℝ (p_next ω) (A₁_k ω (∫ y, z_k y ∂P)) + inner ℝ (p_next ω) (φ_k ω)) +
        ∑ j : Fin d,
          (inner ℝ (p_next ω) (discreteIncrement w k ω j • B_k j ω (z_k ω)) +
            inner ℝ (p_next ω) (discreteIncrement w k ω j • B₁_k j ω (∫ y, z_k y ∂P)) +
            inner ℝ (p_next ω) (discreteIncrement w k ω j • ψ_k j ω)) := by
      filter_upwards [hz_eq] with ω hω
      rw [hω, mfLinearStep_apply]; simp [inner_add_right, inner_sum, smul_add]
    have h_sum_int : Integrable (fun ω ↦ ∑ j : Fin d,
        (inner ℝ (p_next ω) (discreteIncrement w k ω j • B_k j ω (z_k ω)) +
          inner ℝ (p_next ω) (discreteIncrement w k ω j • B₁_k j ω (∫ y, z_k y ∂P)) +
          inner ℝ (p_next ω) (discreteIncrement w k ω j • ψ_k j ω))) P :=
      integrable_finsetSum _ fun j _ ↦ hij j
    have h_lhs_add : ∫ ω, ((inner ℝ (p_next ω) (z_k ω) + inner ℝ (p_next ω) (A_k ω (z_k ω)) +
          inner ℝ (p_next ω) (A₁_k ω (∫ y, z_k y ∂P)) + inner ℝ (p_next ω) (φ_k ω)) +
        ∑ j : Fin d,
          (inner ℝ (p_next ω) (discreteIncrement w k ω j • B_k j ω (z_k ω)) +
            inner ℝ (p_next ω) (discreteIncrement w k ω j • B₁_k j ω (∫ y, z_k y ∂P)) +
            inner ℝ (p_next ω) (discreteIncrement w k ω j • ψ_k j ω))) ∂P =
        ∫ ω, (inner ℝ (p_next ω) (z_k ω) + inner ℝ (p_next ω) (A_k ω (z_k ω)) +
          inner ℝ (p_next ω) (A₁_k ω (∫ y, z_k y ∂P)) + inner ℝ (p_next ω) (φ_k ω)) ∂P +
        ∫ ω, (∑ j : Fin d,
          (inner ℝ (p_next ω) (discreteIncrement w k ω j • B_k j ω (z_k ω)) +
            inner ℝ (p_next ω) (discreteIncrement w k ω j • B₁_k j ω (∫ y, z_k y ∂P)) +
            inner ℝ (p_next ω) (discreteIncrement w k ω j • ψ_k j ω))) ∂P :=
      integral_add (((hi1.add hi2).add hi3).add hi4) h_sum_int
    have h_12 : ∫ ω, (inner ℝ (p_next ω) (z_k ω) + inner ℝ (p_next ω) (A_k ω (z_k ω))) ∂P =
        ∫ ω, inner ℝ (p_next ω) (z_k ω) ∂P + ∫ ω, inner ℝ (p_next ω) (A_k ω (z_k ω)) ∂P :=
      integral_add hi1 hi2
    have h_123 : ∫ ω, (inner ℝ (p_next ω) (z_k ω) + inner ℝ (p_next ω) (A_k ω (z_k ω)) +
          inner ℝ (p_next ω) (A₁_k ω (∫ y, z_k y ∂P))) ∂P =
        ∫ ω, inner ℝ (p_next ω) (z_k ω) ∂P + ∫ ω, inner ℝ (p_next ω) (A_k ω (z_k ω)) ∂P +
          ∫ ω, inner ℝ (p_next ω) (A₁_k ω (∫ y, z_k y ∂P)) ∂P := by
      rw [← h_12]; exact integral_add (hi1.add hi2) hi3
    have h_14 : ∫ ω, (inner ℝ (p_next ω) (z_k ω) + inner ℝ (p_next ω) (A_k ω (z_k ω)) +
          inner ℝ (p_next ω) (A₁_k ω (∫ y, z_k y ∂P)) + inner ℝ (p_next ω) (φ_k ω)) ∂P =
        ∫ ω, inner ℝ (p_next ω) (z_k ω) ∂P + ∫ ω, inner ℝ (p_next ω) (A_k ω (z_k ω)) ∂P +
          ∫ ω, inner ℝ (p_next ω) (A₁_k ω (∫ y, z_k y ∂P)) ∂P +
          ∫ ω, inner ℝ (p_next ω) (φ_k ω) ∂P := by
      rw [← h_123]; exact integral_add ((hi1.add hi2).add hi3) hi4
    rw [integral_congr_ae h_ae, h_lhs_add, h_14, integral_finsetSum _ fun j _ ↦ hij j]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 := integrable_inner_of_memLp_two hp_next_L2 (hdw_L2 (hB j) (hBb j) hz_meas hz_L2 j)
    have hj2 := integrable_inner_of_memLp_two hp_next_L2
      (hdw_L2 (hB₁ j) (hB₁b j) stronglyMeasurable_const (memLp_const (∫ y, z_k y ∂P)) j)
    have hj3 := integrable_inner_of_memLp_two hp_next_L2
      (memLp_discreteIncrement_smul_b hw hk j (hψ_meas j) (hψ_L2 j))
    have hj12 : ∫ ω, (inner ℝ (p_next ω) (discreteIncrement w k ω j • B_k j ω (z_k ω)) +
          inner ℝ (p_next ω) (discreteIncrement w k ω j • B₁_k j ω (∫ y, z_k y ∂P))) ∂P =
        ∫ ω, inner ℝ (p_next ω) (discreteIncrement w k ω j • B_k j ω (z_k ω)) ∂P +
          ∫ ω, inner ℝ (p_next ω) (discreteIncrement w k ω j • B₁_k j ω (∫ y, z_k y ∂P)) ∂P :=
      integral_add hj1 hj2
    rw [← hj12]; exact integral_add (hj1.add hj2) hj3
  have hp_L2 : MemLp p_k 2 P := by
    refine (((hcp_L2.add (memLp_clm_adjoint_apply hAm hAb hcp_L2)).add
      (memLp_const (∫ y, (A₁_k y).adjoint (p_next y) ∂P))).add
      (memLp_finsetSum Finset.univ fun j _ ↦
        (memLp_clm_adjoint_apply (hBm j) (hBb j) (hq_L2 j)).add
          (memLp_const (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P)))).sub hl_L2
      |>.ae_eq ?_
    filter_upwards [hp_eq] with ω hω; simpa [mfBackwardStep_apply] using hω.symm
  have hpk_l : ∫ ω, inner ℝ (p_k ω) (z_k ω) ∂P + ∫ ω, inner ℝ (l_k ω) (z_k ω) ∂P =
      (∫ ω, inner ℝ (P[p_next | ℱ k] ω) (z_k ω) ∂P +
        ∫ ω, inner ℝ ((A_k ω).adjoint (P[p_next | ℱ k] ω)) (z_k ω) ∂P +
        ∫ ω, inner ℝ (∫ y, (A₁_k y).adjoint (p_next y) ∂P) (z_k ω) ∂P) +
      ∑ j : Fin d, (∫ ω, inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω) ∂P +
        ∫ ω, inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω) ∂P) := by
    have h_ladd : ∫ ω, inner ℝ (p_k ω) (z_k ω) ∂P + ∫ ω, inner ℝ (l_k ω) (z_k ω) ∂P =
        ∫ ω, inner ℝ ((P[p_next | ℱ k] ω + (A_k ω).adjoint (P[p_next | ℱ k] ω) +
          ∫ y, (A₁_k y).adjoint (p_next y) ∂P) + ∑ j : Fin d, ((B_k j ω).adjoint (q_k j ω) +
          ∫ y, (B₁_k j y).adjoint (q_k j y) ∂P)) (z_k ω) ∂P := by
      rw [← integral_add (integrable_inner_of_memLp_two hp_L2 hz_L2)
        (integrable_inner_of_memLp_two hl_L2 hz_L2)]
      refine integral_congr_ae (hp_eq.mono fun ω hω ↦ ?_)
      dsimp only; rw [← inner_add_left, hω]; dsimp only; rw [mfBackwardStep_apply, sub_add_cancel]
    rw [h_ladd]
    have hi_cp := integrable_inner_of_memLp_two hcp_L2 hz_L2
    have hi_Acp := integrable_inner_of_memLp_two (memLp_clm_adjoint_apply hAm hAb hcp_L2) hz_L2
    have hi_EA := integrable_inner_of_memLp_two
      (memLp_const (∫ y, (A₁_k y).adjoint (p_next y) ∂P)) hz_L2
    have hi_Bq1 : ∀ j, Integrable
        (fun ω ↦ inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω)) P :=
      fun j ↦ integrable_inner_of_memLp_two (memLp_clm_adjoint_apply (hBm j) (hBb j) (hq_L2 j))
        hz_L2
    have hi_Bq2 : ∀ j, Integrable
        (fun ω ↦ inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω)) P :=
      fun j ↦ integrable_inner_of_memLp_two
        (memLp_const (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P)) hz_L2
    have h_sum_Bq : Integrable (fun ω ↦ ∑ j : Fin d,
        (inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω) +
          inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω))) P :=
      integrable_finsetSum _ fun j _ ↦ (hi_Bq1 j).add (hi_Bq2 j)
    have h_fn : (fun ω ↦ inner ℝ ((P[p_next | ℱ k] ω + (A_k ω).adjoint (P[p_next | ℱ k] ω) +
          ∫ y, (A₁_k y).adjoint (p_next y) ∂P) + ∑ j : Fin d, ((B_k j ω).adjoint (q_k j ω) +
          ∫ y, (B₁_k j y).adjoint (q_k j y) ∂P)) (z_k ω)) = fun ω ↦
        (inner ℝ (P[p_next | ℱ k] ω) (z_k ω) +
          inner ℝ ((A_k ω).adjoint (P[p_next | ℱ k] ω)) (z_k ω) +
          inner ℝ (∫ y, (A₁_k y).adjoint (p_next y) ∂P) (z_k ω)) +
        ∑ j : Fin d, (inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω) +
          inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω)) := by
      ext ω; simp [inner_add_left, sum_inner]
    have h12 : ∫ ω, (inner ℝ (P[p_next | ℱ k] ω) (z_k ω) +
          inner ℝ ((A_k ω).adjoint (P[p_next | ℱ k] ω)) (z_k ω)) ∂P =
        ∫ ω, inner ℝ (P[p_next | ℱ k] ω) (z_k ω) ∂P +
          ∫ ω, inner ℝ ((A_k ω).adjoint (P[p_next | ℱ k] ω)) (z_k ω) ∂P :=
      integral_add hi_cp hi_Acp
    have h123 : ∫ ω, (inner ℝ (P[p_next | ℱ k] ω) (z_k ω) +
          inner ℝ ((A_k ω).adjoint (P[p_next | ℱ k] ω)) (z_k ω) +
          inner ℝ (∫ y, (A₁_k y).adjoint (p_next y) ∂P) (z_k ω)) ∂P =
        ∫ ω, inner ℝ (P[p_next | ℱ k] ω) (z_k ω) ∂P +
          ∫ ω, inner ℝ ((A_k ω).adjoint (P[p_next | ℱ k] ω)) (z_k ω) ∂P +
          ∫ ω, inner ℝ (∫ y, (A₁_k y).adjoint (p_next y) ∂P) (z_k ω) ∂P := by
      rw [← h12]; exact integral_add (hi_cp.add hi_Acp) hi_EA
    have h14 : ∫ ω, ((inner ℝ (P[p_next | ℱ k] ω) (z_k ω) +
          inner ℝ ((A_k ω).adjoint (P[p_next | ℱ k] ω)) (z_k ω) +
          inner ℝ (∫ y, (A₁_k y).adjoint (p_next y) ∂P) (z_k ω)) +
        ∑ j : Fin d, (inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω) +
          inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω))) ∂P =
        (∫ ω, inner ℝ (P[p_next | ℱ k] ω) (z_k ω) ∂P +
          ∫ ω, inner ℝ ((A_k ω).adjoint (P[p_next | ℱ k] ω)) (z_k ω) ∂P +
          ∫ ω, inner ℝ (∫ y, (A₁_k y).adjoint (p_next y) ∂P) (z_k ω) ∂P) +
        ∫ ω, ∑ j : Fin d, (inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω) +
          inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω)) ∂P := by
      rw [← h123]; exact integral_add ((hi_cp.add hi_Acp).add hi_EA) h_sum_Bq
    have h_sum_int : ∫ ω, ∑ j : Fin d, (inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω) +
          inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω)) ∂P =
        ∑ j : Fin d, ∫ ω, (inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω) +
          inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω)) ∂P :=
      integral_finsetSum (μ := P) (s := Finset.univ) (f := fun j ω ↦
        inner ℝ ((B_k j ω).adjoint (q_k j ω)) (z_k ω) +
          inner ℝ (∫ y, (B₁_k j y).adjoint (q_k j y) ∂P) (z_k ω))
        fun j _ ↦ (hi_Bq1 j).add (hi_Bq2 j)
    rw [h_fn, h14, h_sum_int]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ integral_add (hi_Bq1 j) (hi_Bq2 j)
  rw [hsplit, hid_eq, hA_eq, hA₁_eq]
  simp_rw [hB_eq, hB₁_eq, hψ_eq, Finset.sum_add_distrib] at *
  linarith [hpk_l]

/-- Telescoping forward–backward duality on $[r, N]$ ($r \le N + 1$) between `mfLinearBackward`
and any adapted $L^2$ process $z$ satisfying the forward step equation on $r \le s \le N$. -/
theorem mfForwardBackward_telescoping_duality (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) {M_A : ℕ → ℝ}
    (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k)
    (hA₁ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A₁ k)) {M_A₁ : ℕ → ℝ}
    (hA₁b : ∀ k ≤ N, ∀ ω, ‖A₁ k ω‖ ≤ M_A₁ k)
    (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j)) {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
    (hB₁ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B₁ k j)) {M_B₁ : ℕ → Fin d → ℝ}
    (hB₁b : ∀ k ≤ N, ∀ j ω, ‖B₁ k j ω‖ ≤ M_B₁ k j)
    {l : ℕ → Ω → E} {h_term : Ω → E}
    (hlL : ∀ k ≤ N, MemLp (l k) 2 P) (hhL : MemLp h_term 2 P)
    {φ : ℕ → Ω → E} {ψ : ℕ → Fin d → Ω → E}
    (hφL : ∀ k ≤ N, MemLp (φ k) 2 P)
    (hψ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (ψ k j)) (hψL : ∀ k ≤ N, ∀ j, MemLp (ψ k j) 2 P)
    {r : ℕ} (hr : r ≤ N + 1) {z : ℕ → Ω → E}
    (hz_meas : ∀ s, r ≤ s → s ≤ N + 1 → StronglyMeasurable[ℱ s] (z s))
    (hz_L2 : ∀ s, r ≤ s → s ≤ N + 1 → MemLp (z s) 2 P)
    (hz_step : ∀ s, r ≤ s → s ≤ N → z (s + 1) =ᵐ[P] fun ω ↦
      mfLinearStep (A s ω) (A₁ s ω) (fun j ↦ B s j ω) (fun j ↦ B₁ s j ω)
        (φ s ω) (fun j ↦ ψ s j ω) (discreteIncrement w s ω) (z s ω) (∫ y, z s y ∂P)) :
    ∫ ω, inner ℝ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N r ω) (z r ω) ∂P =
      - ∫ ω, inner ℝ (h_term ω) (z (N + 1) ω) ∂P -
        ∑ s ∈ Finset.Icc r N, ∫ ω, inner ℝ (l s ω) (z s ω) ∂P -
        ∑ s ∈ Finset.Icc r N,
          (∫ ω, inner ℝ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N (s + 1) ω) (φ s ω) ∂P +
            ∑ j : Fin d, ∫ ω, inner ℝ
              (mfBackwardQ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N) ℱ w P s j ω)
              (ψ s j ω) ∂P) := by
  let p := mfLinearBackward A A₁ B B₁ l h_term ℱ w P N
  have h_eq : ∫ ω, inner ℝ (p (N + 1) ω) (z (N + 1) ω) ∂P -
      ∫ ω, inner ℝ (p r ω) (z r ω) ∂P =
      ∑ s ∈ Finset.Icc r N, ∫ ω, inner ℝ (l s ω) (z s ω) ∂P +
      ∑ s ∈ Finset.Icc r N,
        (∫ ω, inner ℝ (p (s + 1) ω) (φ s ω) ∂P +
          ∑ j : Fin d, ∫ ω, inner ℝ (mfBackwardQ p ℱ w P s j ω) (ψ s j ω) ∂P) := by
    have hsum := Finset.sum_congr rfl fun s (hs : s ∈ Finset.Icc r N) ↦ by
      obtain ⟨hrs, hsN⟩ := Finset.mem_Icc.mp hs
      exact mfForwardBackward_step_duality hw hsN (hA s hsN) (hAb s hsN) (hA₁ s hsN)
        (hA₁b s hsN) (hB s hsN) (hBb s hsN) (hB₁ s hsN) (hB₁b s hsN) (hlL s hsN) (hφL s hsN)
        (hψ s hsN) (hψL s hsN)
        (memLp_mfLinearBackward hw hA hAb hB hBb hlL hhL (Nat.succ_le_succ hsN))
        (fun j ↦ EventuallyEq.rfl)
        (EventuallyEq.of_eq (mfLinearBackward_of_le A A₁ B B₁ l h_term ℱ w P N hsN))
        (hz_meas s hrs (hsN.trans (Nat.le_succ N))) (hz_L2 s hrs (hsN.trans (Nat.le_succ N)))
        (hz_step s hrs hsN)
    rw [sum_Icc_sub (fun s ↦ ∫ ω, inner ℝ (p s ω) (z s ω) ∂P) hr,
      Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hq_eq : ∑ x ∈ Finset.Icc r N, ∑ j : Fin d, ∫ ω, inner ℝ
        (P[fun ω ↦ (discreteIncrement w x ω) j • p x.succ ω | ℱ x] ω) (ψ x j ω) ∂P =
        ∑ s ∈ Finset.Icc r N, ∑ j : Fin d, ∫ ω, inner ℝ (mfBackwardQ p ℱ w P s j ω) (ψ s j ω) ∂P :=
      rfl
    have hφ_eq : ∑ x ∈ Finset.Icc r N, ∫ ω, inner ℝ (p x.succ ω) (φ x ω) ∂P =
        ∑ s ∈ Finset.Icc r N, ∫ ω, inner ℝ (p (s + 1) ω) (φ s ω) ∂P := rfl
    rw [hq_eq, hφ_eq, add_assoc, ← Finset.sum_add_distrib] at hsum
    exact hsum
  have hp_term : ∫ ω, inner ℝ (p (N + 1) ω) (z (N + 1) ω) ∂P =
      - ∫ ω, inner ℝ (h_term ω) (z (N + 1) ω) ∂P := by
    rw [show (fun ω ↦ inner ℝ (p (N + 1) ω) (z (N + 1) ω)) =
      fun ω ↦ - inner ℝ (h_term ω) (z (N + 1) ω) by ext ω; simp [p, mfLinearBackward_at_horizon],
      integral_neg]
  linarith [h_eq, hp_term]

/-- Forward–backward duality pairing `mfLinearBackward ... 0` against `mfLinearForward ... 0`
starting at $t = 0$. -/
theorem mfLinearBackward_inner_mfLinearForward (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) {M_A : ℕ → ℝ}
    (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k)
    (hA₁ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A₁ k)) {M_A₁ : ℕ → ℝ}
    (hA₁b : ∀ k ≤ N, ∀ ω, ‖A₁ k ω‖ ≤ M_A₁ k)
    (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j)) {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
    (hB₁ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B₁ k j)) {M_B₁ : ℕ → Fin d → ℝ}
    (hB₁b : ∀ k ≤ N, ∀ j ω, ‖B₁ k j ω‖ ≤ M_B₁ k j)
    {l : ℕ → Ω → E} {h_term : Ω → E}
    (hlL : ∀ k ≤ N, MemLp (l k) 2 P) (hhL : MemLp h_term 2 P)
    {φ : ℕ → Ω → E} {ψ : ℕ → Fin d → Ω → E} {ξ : Ω → E}
    (hφ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (φ k)) (hφL : ∀ k ≤ N, MemLp (φ k) 2 P)
    (hψ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (ψ k j)) (hψL : ∀ k ≤ N, ∀ j, MemLp (ψ k j) 2 P)
    (hξ : StronglyMeasurable[ℱ 0] ξ) (hξL : MemLp ξ 2 P) :
    ∫ ω, inner ℝ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N 0 ω) (ξ ω) ∂P =
      - ∫ ω, inner ℝ (h_term ω) (mfLinearForward A A₁ B B₁ φ ψ w P ξ (N + 1) ω) ∂P -
        ∑ s ∈ Finset.Icc 0 N,
          ∫ ω, inner ℝ (l s ω) (mfLinearForward A A₁ B B₁ φ ψ w P ξ s ω) ∂P -
        ∑ s ∈ Finset.Icc 0 N,
          (∫ ω, inner ℝ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N (s + 1) ω) (φ s ω) ∂P +
            ∑ j : Fin d, ∫ ω, inner ℝ
              (mfBackwardQ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N) ℱ w P s j ω)
              (ψ s j ω) ∂P) := by
  simpa only [mfLinearForward_zero] using mfForwardBackward_telescoping_duality hw hA hAb hA₁ hA₁b
    hB hBb hB₁ hB₁b hlL hhL hφL hψ hψL (Nat.zero_le (N + 1))
    (z := mfLinearForward A A₁ B B₁ φ ψ w P ξ)
    (fun s _ hs ↦ stronglyMeasurable_mfLinearForward hw hA hA₁ hB hB₁ hφ hψ hξ hs)
    (fun s _ hs ↦ memLp_mfLinearForward hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hφ hφL hψ hψL hξ hξL hs)
    (fun s _ _ ↦ EventuallyEq.of_eq (by ext ω; exact mfLinearForward_succ _ _ _ _ _ _ _ _ _ s ω))

/-- Zero-initial-state specialization ($\xi = 0$) of the forward–backward duality pairing. -/
theorem mfLinearBackward_inner_mfLinearForward_zero (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) {M_A : ℕ → ℝ}
    (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k)
    (hA₁ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A₁ k)) {M_A₁ : ℕ → ℝ}
    (hA₁b : ∀ k ≤ N, ∀ ω, ‖A₁ k ω‖ ≤ M_A₁ k)
    (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j)) {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
    (hB₁ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B₁ k j)) {M_B₁ : ℕ → Fin d → ℝ}
    (hB₁b : ∀ k ≤ N, ∀ j ω, ‖B₁ k j ω‖ ≤ M_B₁ k j)
    {l : ℕ → Ω → E} {h_term : Ω → E}
    (hlL : ∀ k ≤ N, MemLp (l k) 2 P) (hhL : MemLp h_term 2 P)
    {φ : ℕ → Ω → E} {ψ : ℕ → Fin d → Ω → E}
    (hφ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (φ k)) (hφL : ∀ k ≤ N, MemLp (φ k) 2 P)
    (hψ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (ψ k j)) (hψL : ∀ k ≤ N, ∀ j, MemLp (ψ k j) 2 P) :
    ∫ ω, inner ℝ (h_term ω) (mfLinearForward A A₁ B B₁ φ ψ w P 0 (N + 1) ω) ∂P +
      ∑ s ∈ Finset.Icc 0 N,
        ∫ ω, inner ℝ (l s ω) (mfLinearForward A A₁ B B₁ φ ψ w P 0 s ω) ∂P +
      ∑ s ∈ Finset.Icc 0 N,
        (∫ ω, inner ℝ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N (s + 1) ω) (φ s ω) ∂P +
          ∑ j : Fin d, ∫ ω, inner ℝ
            (mfBackwardQ (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N) ℱ w P s j ω)
            (ψ s j ω) ∂P) = 0 := by
  have := hw.isProbabilityMeasure
  have h0 := mfLinearBackward_inner_mfLinearForward hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hlL hhL
    hφ hφL hψ hψL stronglyMeasurable_zero MemLp.zero
  simp only [Pi.zero_apply, inner_zero_right, integral_zero] at h0; linarith

end Duality

/-! ### $L^2$-adjoint representation via `mfTransitionOp` -/

section AdjointRepresentation
variable {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} {N : ℕ} {P : Measure Ω}

omit [CompleteSpace E] in
private lemma stronglyMeasurable_homogStep (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    (hA : ∀ s ≤ N, StronglyMeasurable[ℱ s] (A s)) (hA₁ : ∀ s ≤ N, StronglyMeasurable[ℱ s] (A₁ s))
    (hB : ∀ s ≤ N, ∀ j, StronglyMeasurable[ℱ s] (B s j))
    (hB₁ : ∀ s ≤ N, ∀ j, StronglyMeasurable[ℱ s] (B₁ s j))
    {s : ℕ} (hs : s ≤ N) {z : Ω → E} (hz : StronglyMeasurable[ℱ s] z) :
    StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ mfLinearStep (A s ω) (A₁ s ω) (fun j ↦ B s j ω)
      (fun j ↦ B₁ s j ω) 0 0 (discreteIncrement w s ω) (z ω) (∫ y, z y ∂P)) := by
  have hmono := ℱ.mono (Nat.le_succ s)
  have hfn : (fun ω ↦ mfLinearStep (A s ω) (A₁ s ω) (fun j ↦ B s j ω) (fun j ↦ B₁ s j ω)
      0 0 (discreteIncrement w s ω) (z ω) (∫ y, z y ∂P)) = fun ω ↦
      (z ω + A s ω (z ω) + A₁ s ω (∫ y, z y ∂P)) +
        ∑ j : Fin d, discreteIncrement w s ω j • (B s j ω (z ω) + B₁ s j ω (∫ y, z y ∂P)) := by
    ext ω; simp [mfLinearStep_apply]
  rw [hfn]
  exact ((hz.add (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((hA s hs).prodMk hz))).add
    (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((hA₁ s hs).prodMk stronglyMeasurable_const))).mono hmono |>.add
    (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable
        (stronglyMeasurable_discreteIncrement hw hs)).smul
        (((isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
            ((hB s hs j).prodMk hz)).add
          (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
            ((hB₁ s hs j).prodMk stronglyMeasurable_const))).mono hmono))

omit [CompleteSpace E] in
private lemma memLp_homogStep (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    (hA : ∀ s ≤ N, StronglyMeasurable[ℱ s] (A s)) {M_A : ℕ → ℝ}
    (hAb : ∀ s ≤ N, ∀ ω, ‖A s ω‖ ≤ M_A s)
    (hA₁ : ∀ s ≤ N, StronglyMeasurable[ℱ s] (A₁ s)) {M_A₁ : ℕ → ℝ}
    (hA₁b : ∀ s ≤ N, ∀ ω, ‖A₁ s ω‖ ≤ M_A₁ s)
    (hB : ∀ s ≤ N, ∀ j, StronglyMeasurable[ℱ s] (B s j)) {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ s ≤ N, ∀ j ω, ‖B s j ω‖ ≤ M_B s j)
    (hB₁ : ∀ s ≤ N, ∀ j, StronglyMeasurable[ℱ s] (B₁ s j)) {M_B₁ : ℕ → Fin d → ℝ}
    (hB₁b : ∀ s ≤ N, ∀ j ω, ‖B₁ s j ω‖ ≤ M_B₁ s j)
    {s : ℕ} (hs : s ≤ N) {z : Ω → E}
    (hz_meas : StronglyMeasurable[ℱ s] z) (hz_L2 : MemLp z 2 P) :
    MemLp (fun ω ↦ mfLinearStep (A s ω) (A₁ s ω) (fun j ↦ B s j ω) (fun j ↦ B₁ s j ω)
      0 0 (discreteIncrement w s ω) (z ω) (∫ y, z y ∂P)) 2 P := by
  have hp := hw.isProbabilityMeasure
  have hfn : (fun ω ↦ mfLinearStep (A s ω) (A₁ s ω) (fun j ↦ B s j ω) (fun j ↦ B₁ s j ω)
      0 0 (discreteIncrement w s ω) (z ω) (∫ y, z y ∂P)) = fun ω ↦
      (z ω + A s ω (z ω) + A₁ s ω (∫ y, z y ∂P)) +
        ∑ j : Fin d, discreteIncrement w s ω j • (B s j ω (z ω) + B₁ s j ω (∫ y, z y ∂P)) := by
    ext ω; simp [mfLinearStep_apply]
  rw [hfn]
  exact ((hz_L2.add (memLp_clm_apply ((hA s hs).mono (ℱ.le s)).aestronglyMeasurable
      (hAb s hs) hz_L2)).add
    (memLp_clm_apply ((hA₁ s hs).mono (ℱ.le s)).aestronglyMeasurable (hA₁b s hs)
      (memLp_const _))).add
    (memLp_finsetSum Finset.univ fun j _ ↦ memLp_discreteIncrement_smul_b hw hs j
      ((isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        ((hB s hs j).prodMk hz_meas)).add
        (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
          ((hB₁ s hs j).prodMk stronglyMeasurable_const)))
      ((memLp_clm_apply ((hB s hs j).mono (ℱ.le s)).aestronglyMeasurable
        (hBb s hs j) hz_L2).add
        (memLp_clm_apply ((hB₁ s hs j).mono (ℱ.le s)).aestronglyMeasurable
          (hB₁b s hs j) (memLp_const _))))

/-- $L^2$-adjoint representation of `mfLinearBackward ... k` for $k \le N$:
$p_k = -\Phi_{N+1, k}^* h_{\mathrm{term}} - \sum_{s=k}^N \Phi_{s, k}^* l_s$ in $L^2(P; E)$. -/
theorem mfLinearBackward_toLp_eq_adjoint (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) {M_A : ℕ → ℝ}
    (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k)
    (hA₁ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A₁ k)) {M_A₁ : ℕ → ℝ}
    (hA₁b : ∀ k ≤ N, ∀ ω, ‖A₁ k ω‖ ≤ M_A₁ k)
    (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j)) {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
    (hB₁ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B₁ k j)) {M_B₁ : ℕ → Fin d → ℝ}
    (hB₁b : ∀ k ≤ N, ∀ j ω, ‖B₁ k j ω‖ ≤ M_B₁ k j)
    {l : ℕ → Ω → E} {h_term : Ω → E}
    (hl : ∀ k ≤ N, StronglyMeasurable[ℱ k] (l k)) (hlL : ∀ k ≤ N, MemLp (l k) 2 P)
    (hh : StronglyMeasurable[ℱ (N + 1)] h_term) (hhL : MemLp h_term 2 P)
    {k : ℕ} (hk : k ≤ N) :
    (memLp_mfLinearBackward hw hA hAb hB hBb hlL hhL (hk.trans (Nat.le_succ N))).toLp
        (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k) =
      - (mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b (N + 1) k).adjoint
          (hhL.toLp h_term) -
        ∑ s ∈ Finset.Icc k N,
          (mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b s k).adjoint
            (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) := by
  have hp : IsProbabilityMeasure P := hw.isProbabilityMeasure
  let Φ := mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b
  let p := mfLinearBackward A A₁ B B₁ l h_term ℱ w P N
  let pk_L2 :=
    (memLp_mfLinearBackward hw hA hAb hB hBb hlL hhL (hk.trans (Nat.le_succ N))).toLp (p k)
  let L_of : ℕ → Lp E 2 P := fun s ↦ if hs : s ≤ N then (hlL s hs).toLp (l s) else 0
  refine ext_inner_right ℝ fun u ↦ ?_
  let ξ : Lp E 2 P := (condExpL2 E ℝ (ℱ.le k) u : Lp E 2 P)
  let step : ℕ → (Ω → E) → (Ω → E) := fun s prev ω ↦
    mfLinearStep (A s ω) (A₁ s ω) (fun j ↦ B s j ω) (fun j ↦ B₁ s j ω)
      0 0 (discreteIncrement w s ω) (prev ω) (∫ y, prev y ∂P)
  let z : ℕ → Ω → E := Nat.rec P[(u : Ω → E) | ℱ k] fun s prev ↦
    if s < k then P[(u : Ω → E) | ℱ k] else step s prev
  have hzk : z k = P[(u : Ω → E) | ℱ k] := by
    cases k with | zero => rfl | succ k' => simp [z]
  have hz_step : ∀ s, k ≤ s → s ≤ N → z (s + 1) = step s (z s) := fun s hks _ ↦ by
    change (if s < k then P[(u : Ω → E) | ℱ k] else step s (z s)) = step s (z s)
    simp [Nat.not_lt.mpr hks]
  have hzk_gen : ∀ {s : ℕ}, k ≤ s → s = k → z s = P[(u : Ω → E) | ℱ k] := fun {_} _ hsk ↦
    hsk ▸ hzk
  have hz_reg : ∀ s, k ≤ s → s ≤ N + 1 →
      StronglyMeasurable[ℱ s] (z s) ∧ MemLp (z s) 2 P ∧
        ∃ hzL : MemLp (z s) 2 P, hzL.toLp (z s) = Φ s k ξ := by
    intro s hks hsN
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hks
    induction m generalizing s with
    | zero =>
        have hsk : s = k := by omega
        have hL2 := memLp_condExp_of_Lp_b (ℱ.le k) u
        rw [hzk_gen hks hsk]; subst hsk
        refine ⟨stronglyMeasurable_condExp, hL2, hL2, ?_⟩; ext1
        refine hL2.coeFn_toLp.trans ((condExpL2_coe_ae_eq_b (ℱ.le s) u).trans ?_)
        simp [Φ, mfTransitionOp_self, ξ]
    | succ m ih =>
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨k + m, by omega⟩
        have hks' : k ≤ s' := by omega
        have hs'N : s' ≤ N := by omega
        obtain ⟨hsm, hsL, hzs', hΦs'⟩ := ih s' hks' (hs'N.trans (Nat.le_succ N)) (by omega)
        have hsm1 : StronglyMeasurable[ℱ (s' + 1)] (z (s' + 1)) := by
          rw [hz_step s' hks' hs'N]; exact stronglyMeasurable_homogStep hw hA hA₁ hB hB₁ hs'N hsm
        have hsL1 : MemLp (z (s' + 1)) 2 P := by
          rw [hz_step s' hks' hs'N]
          exact memLp_homogStep hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hs'N hsm hsL
        refine ⟨hsm1, hsL1, hsL1, ?_⟩; ext1
        let Θs' := mfTransitionStepOp hs'N hw (hA s' hs'N) (hAb s' hs'N) (hA₁ s' hs'N)
          (hA₁b s' hs'N) (hB s' hs'N) (hBb s' hs'N) (hB₁ s' hs'N) (hB₁b s' hs'N)
        have hce : P[(hzs'.toLp (z s') : Ω → E) | ℱ s'] =ᵐ[P] z s' :=
          (condExp_congr_ae hzs'.coeFn_toLp).trans
            (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s') hsm
              (hsL.integrable one_le_two)))
        have hΘ_ae : (Θs' (Φ s' k ξ) : Ω → E) =ᵐ[P] z (s' + 1) := by
          rw [← hΦs', hz_step s' hks' hs'N]
          filter_upwards [mfTransitionStepOp_ae_eq hs'N hw (hA s' hs'N) (hAb s' hs'N)
            (hA₁ s' hs'N) (hA₁b s' hs'N) (hB s' hs'N) (hBb s' hs'N) (hB₁ s' hs'N)
            (hB₁b s' hs'N) (hzs'.toLp (z s')), hce] with ω hΘ hceω
          rw [hΘ, hceω, integral_congr_ae hzs'.coeFn_toLp]; simp [step, mfLinearStep_apply]
        refine hsL1.coeFn_toLp.trans (hΘ_ae.symm.trans ?_)
        have hΦ_eq : Θs' (Φ s' k ξ) = Φ (s' + 1) k ξ := by
          dsimp only [Φ]
          rw [mfTransitionOp_succ_right hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hks' hs'N]; rfl
        rw [hΦ_eq]
  have hz_ae_u : ∀ s, k < s → s ≤ N + 1 → (z s : Ω → E) =ᵐ[P] (Φ s k u : Ω → E) := by
    intro s hks hsN
    obtain ⟨_, _, hzL, htoLp⟩ := hz_reg s hks.le hsN
    have hΦ_ce := mfTransitionOp_comp_condExp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hks hsN u
    refine hzL.coeFn_toLp.symm.trans ?_
    rw [htoLp]; exact EventuallyEq.of_eq (congrArg (fun x : Lp E 2 P ↦ (x : Ω → E)) hΦ_ce)
  have htel := mfForwardBackward_telescoping_duality hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hlL hhL
    (fun s _ ↦ MemLp.zero) (fun _ _ _ ↦ stronglyMeasurable_zero) (fun _ _ _ ↦ MemLp.zero)
    (hk.trans (Nat.le_succ N))
    (fun s hks hsN ↦ (hz_reg s hks hsN).1) (fun s hks hsN ↦ (hz_reg s hks hsN).2.1)
    (fun s hks hsN ↦ EventuallyEq.of_eq (hz_step s hks hsN))
  simp only [Pi.zero_apply, inner_zero_right, integral_zero, Finset.sum_const_zero, add_zero,
    sub_zero] at htel
  have hpk_u : inner ℝ pk_L2 u = ∫ ω, inner ℝ (p k ω) (z k ω) ∂P := by
    have hpk_meas : AEStronglyMeasurable[ℱ k] (pk_L2 : Ω → E) P :=
      (stronglyMeasurable_mfLinearBackward (A₁ := A₁) (B₁ := B₁) hA hB hl hh
        (hk.trans (Nat.le_succ N))).aestronglyMeasurable.congr (MemLp.coeFn_toLp _).symm
    rw [real_inner_comm, ← inner_condExpL2_eq_inner_fun (ℱ.le k) u pk_L2 hpk_meas,
      real_inner_comm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_mfLinearBackward hw hA hAb hB hBb hlL hhL
        (hk.trans (Nat.le_succ N))), (condExpL2_coe_ae_eq_b (ℱ.le k) u).symm] with ω h1 h2
    rw [h1, h2, hzk]
  have hh_u : ∫ ω, inner ℝ (h_term ω) (z (N + 1) ω) ∂P =
      inner ℝ ((Φ (N + 1) k).adjoint (hhL.toLp h_term)) u := by
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hhL.coeFn_toLp, hz_ae_u (N + 1) (Nat.lt_succ_of_le hk) le_rfl] with ω h1 h2
    rw [h1, h2]
  have hl_u : ∀ s ∈ Finset.Icc k N,
      ∫ ω, inner ℝ (l s ω) (z s ω) ∂P = inner ℝ ((Φ s k).adjoint (L_of s)) u := by
    intro s hs_mem
    obtain ⟨hks, hsN⟩ := Finset.mem_Icc.mp hs_mem
    have hL_eq : L_of s = (hlL s hsN).toLp (l s) := by simp [L_of, hsN]
    rw [hL_eq, ContinuousLinearMap.adjoint_inner_left]
    rcases Nat.eq_or_lt_of_le hks with hsk | hlt
    · have hl_meas : AEStronglyMeasurable[ℱ s] ((hlL s hsN).toLp (l s) : Ω → E) P :=
        (hl s hsN).aestronglyMeasurable.congr (hlL s hsN).coeFn_toLp.symm
      have hk_id : Φ s k = ContinuousLinearMap.id ℝ (Lp E 2 P) := by
        rw [← hsk]; exact mfTransitionOp_self ..
      rw [hk_id, ContinuousLinearMap.id_apply, real_inner_comm,
        ← inner_condExpL2_eq_inner_fun (ℱ.le s) u _ hl_meas, real_inner_comm, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hlL s hsN).coeFn_toLp, (condExpL2_coe_ae_eq_b (ℱ.le s) u).symm] with
          ω h1 h2
      rw [h1, h2, ← hsk, hzk]
    · rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hlL s hsN).coeFn_toLp, hz_ae_u s hlt (hsN.trans (Nat.le_succ N))] with
          ω h1 h2
      rw [h1, h2]
  rw [hpk_u, htel, hh_u, Finset.sum_congr rfl hl_u, inner_sub_left, inner_neg_left, sum_inner]

/-- Conditional expectation a.e. form of the $L^2$-adjoint representation for $k \le N$:
$p_k = -\mathbb{E}_P[\Phi_{N+1, k}^* h_{\mathrm{term}} + \sum_{s=k}^N \Phi_{s, k}^* l_s \mid
\mathcal{F}_k]$ a.e. -/
theorem mfLinearBackward_ae_eq_condExp_adjoint (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) {M_A : ℕ → ℝ}
    (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k)
    (hA₁ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A₁ k)) {M_A₁ : ℕ → ℝ}
    (hA₁b : ∀ k ≤ N, ∀ ω, ‖A₁ k ω‖ ≤ M_A₁ k)
    (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j)) {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
    (hB₁ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B₁ k j)) {M_B₁ : ℕ → Fin d → ℝ}
    (hB₁b : ∀ k ≤ N, ∀ j ω, ‖B₁ k j ω‖ ≤ M_B₁ k j)
    {l : ℕ → Ω → E} {h_term : Ω → E}
    (hl : ∀ k ≤ N, StronglyMeasurable[ℱ k] (l k)) (hlL : ∀ k ≤ N, MemLp (l k) 2 P)
    (hh : StronglyMeasurable[ℱ (N + 1)] h_term) (hhL : MemLp h_term 2 P)
    {k : ℕ} (hk : k ≤ N) :
    mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k =ᵐ[P] fun ω ↦
      - P[fun ω' ↦
          ((mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b (N + 1) k).adjoint
            (hhL.toLp h_term) : Ω → E) ω' +
          ∑ s ∈ Finset.Icc k N,
            ((mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b s k).adjoint
              (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k] ω := by
  have hp := hw.isProbabilityMeasure
  let Φ := mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b
  let S : Lp E 2 P := (Φ (N + 1) k).adjoint (hhL.toLp h_term) +
    ∑ s ∈ Finset.Icc k N, (Φ s k).adjoint (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0)
  have hLp := mfLinearBackward_toLp_eq_adjoint hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hl hlL hh hhL hk
  have hp_meas := stronglyMeasurable_mfLinearBackward (A₁ := A₁) (B₁ := B₁) (w := w) (P := P)
    hA hB hl hh (hk.trans (Nat.le_succ N))
  have hp_L2 := memLp_mfLinearBackward hw (A₁ := A₁) (B₁ := B₁) hA hAb hB hBb hlL hhL
    (hk.trans (Nat.le_succ N))
  have hpk_eq : mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k =ᵐ[P] fun ω ↦ - (S : Ω → E) ω := by
    have h_eq : hp_L2.toLp (mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k) = -S := by
      rw [hLp]; dsimp only [S, Φ]; rw [neg_add]; abel
    exact hp_L2.coeFn_toLp.symm.trans
      ((EventuallyEq.of_eq (congrArg (fun x : Lp E 2 P ↦ (x : Ω → E)) h_eq)).trans
        (Lp.coeFn_neg S))
  have hce_pk : mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k =ᵐ[P]
      P[mfLinearBackward A A₁ B B₁ l h_term ℱ w P N k | ℱ k] :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k) hp_meas
      (hp_L2.integrable one_le_two)).symm
  have hS_ae : (S : Ω → E) =ᵐ[P] fun ω ↦
      ((Φ (N + 1) k).adjoint (hhL.toLp h_term) : Ω → E) ω +
      ∑ s ∈ Finset.Icc k N,
        ((Φ s k).adjoint (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω := by
    filter_upwards [Lp.coeFn_add ((Φ (N + 1) k).adjoint (hhL.toLp h_term))
        (∑ s ∈ Finset.Icc k N, (Φ s k).adjoint (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0)),
      Lp.coeFn_fun_finsetSum (Finset.Icc k N) fun s ↦
        (Φ s k).adjoint (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0)] with ω hadd hsum
    rw [hadd, Pi.add_apply, hsum]
  refine hce_pk.trans ((condExp_congr_ae hpk_eq).trans ((condExp_neg (S : Ω → E) (ℱ k)).trans ?_))
  filter_upwards [condExp_congr_ae hS_ae] with ω hω; exact congrArg Neg.neg hω

end AdjointRepresentation

end PaperLib.ProbabilityTheory
