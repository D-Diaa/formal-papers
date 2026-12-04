module

public import PaperLib.Probability.StochasticCalculus.DiscreteBSDE.NoiseCalculus
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Linear Mean-Field Forward Stochastic Difference Equations and Transition Semigroups

Defines `mfLinearStep` and `mfLinearForward`, and proves adaptedness, $L^2$-integrability, and
a.e. uniqueness under `IsDiscreteNoiseProcess` for an arbitrary real normed space $E$. On a real
Hilbert space $E$, constructs the one-step transition operators `mfTransitionStepOp` ($\Theta_k$)
and two-parameter semigroup `mfTransitionOp` ($\Phi_{l,k}$) on $L^2(P; E)$ under operator-norm
strong $\mathcal{F}_k$-measurability of the coefficients into $E \to_L[\mathbb{R}] E$ and uniform
pointwise operator-norm bounds, and proves the cocycle law and variation-of-constants formula.

## Main declarations

* `PaperLib.ProbabilityTheory.mfLinearStep`, `PaperLib.ProbabilityTheory.mfLinearStep_def`,
  `PaperLib.ProbabilityTheory.mfLinearStep_apply`: one-step linear mean-field forward transition.
* `PaperLib.ProbabilityTheory.mfLinearForward`, `PaperLib.ProbabilityTheory.mfLinearForward_def`,
  `PaperLib.ProbabilityTheory.mfLinearForward_zero`,
  `PaperLib.ProbabilityTheory.mfLinearForward_succ`,
  `PaperLib.ProbabilityTheory.stronglyMeasurable_mfLinearForward`,
  `PaperLib.ProbabilityTheory.memLp_mfLinearForcing`,
  `PaperLib.ProbabilityTheory.memLp_mfLinearForward`: recursive forward solution and $L^2$
  regularity.
* `PaperLib.ProbabilityTheory.mfTransitionStepOp`,
  `PaperLib.ProbabilityTheory.mfTransitionStepOp_ae_eq`,
  `PaperLib.ProbabilityTheory.mfTransitionStepOp_comp_condExp`,
  `PaperLib.ProbabilityTheory.norm_mfTransitionStepOp_le`,
  `PaperLib.ProbabilityTheory.mfTransitionStepOp_mem_lpMeas`: one-step transition $\Theta_k$.
* `PaperLib.ProbabilityTheory.mfTransitionOp`, `PaperLib.ProbabilityTheory.mfTransitionOp_lt`,
  `PaperLib.ProbabilityTheory.mfTransitionOp_self`,
  `PaperLib.ProbabilityTheory.mfTransitionOp_succ_right`,
  `PaperLib.ProbabilityTheory.mfTransitionOp_comp`,
  `PaperLib.ProbabilityTheory.mfTransitionOp_range_measurable`,
  `PaperLib.ProbabilityTheory.mfTransitionOp_comp_condExp`: two-parameter semigroup $\Phi_{l,k}$.
* `PaperLib.ProbabilityTheory.mfLinearForward_eq_variationOfConstants`,
  `PaperLib.ProbabilityTheory.mfLinearForward_unique`: variation-of-constants formula and a.e.
  uniqueness.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

section Helpers
variable {Ω : Type*} {d : ℕ} {m mΩ : MeasurableSpace Ω}

private lemma nonneg_of_bound {F : Type*} [NormedAddCommGroup F] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : Ω → F} {M : ℝ} (hT : ∀ ω, ‖T ω‖ ≤ M) : 0 ≤ M := by
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero P; exact (norm_nonneg (T ω₀)).trans (hT ω₀)

section NormedHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma stronglyMeasurable_clm_add_const {A A₁ : Ω → (E →L[ℝ] E)}
    (hA : StronglyMeasurable[m] A) (hA₁ : StronglyMeasurable[m] A₁)
    {X : Ω → E} (hX : StronglyMeasurable[m] X) (c : E) :
    StronglyMeasurable[m] (fun ω ↦ A ω (X ω) + A₁ ω c) :=
  (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hA.prodMk hX)).add
    (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      (hA₁.prodMk stronglyMeasurable_const))

private lemma memLp_clm_apply_of_bound {P : Measure Ω} {B : Ω → (E →L[ℝ] E)}
    (hB : AEStronglyMeasurable B P) {M : ℝ} (hBb : ∀ ω, ‖B ω‖ ≤ M)
    {X : Ω → E} (hX : MemLp X 2 P) : MemLp (fun ω ↦ B ω (X ω)) 2 P :=
  hX.of_le_mul (c := |M|) (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hB.prodMk hX.aestronglyMeasurable)) (ae_of_all _ fun ω ↦
      (ContinuousLinearMap.le_opNorm (B ω) (X ω)).trans
        (mul_le_mul_of_nonneg_right ((hBb ω).trans (le_abs_self M)) (norm_nonneg _)))

private lemma memLp_clm_add_const {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {A A₁ : Ω → (E →L[ℝ] E)} (hA : StronglyMeasurable[m] A) {M_A : ℝ} (hAb : ∀ ω, ‖A ω‖ ≤ M_A)
    (hA₁ : StronglyMeasurable[m] A₁) {M_A₁ : ℝ} (hA₁b : ∀ ω, ‖A₁ ω‖ ≤ M_A₁)
    {X : Ω → E} (hX : MemLp X 2 P) (c : E) : MemLp (fun ω ↦ A ω (X ω) + A₁ ω c) 2 P :=
  (memLp_clm_apply_of_bound (hA.mono hm).aestronglyMeasurable hAb hX).add
    (memLp_clm_apply_of_bound (hA₁.mono hm).aestronglyMeasurable hA₁b (memLp_const c))

private lemma memLp_discreteIncrement_smul {ℱ : Filtration ℕ mΩ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} {N : ℕ} {P : Measure Ω}
    (hw : IsDiscreteNoiseProcess ℱ w h N P) {k : ℕ} (hk : k ≤ N) (j : Fin d)
    {X : Ω → E} (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 P) :
    MemLp (fun ω ↦ discreteIncrement w k ω j • X ω) 2 P :=
  have := hw.isProbabilityMeasure
  memLp_smul_of_stronglyMeasurable_condSq (ℱ.le k) hX_meas hX_L2
    (memLp_two_discreteIncrement_comp hw hk j) hw.h_pos.le (hw.condExp_sq k hk j).le

private lemma norm_toLp_clm_add_const_le {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {A A₁ : Ω → (E →L[ℝ] E)} (hA : StronglyMeasurable[m] A) {M_A : ℝ} (hAb : ∀ ω, ‖A ω‖ ≤ M_A)
    (hA₁ : StronglyMeasurable[m] A₁) {M_A₁ : ℝ} (hA₁b : ∀ ω, ‖A₁ ω‖ ≤ M_A₁)
    {X : Ω → E} (hX : MemLp X 2 P) (c : E) {r : ℝ} (hXr : ‖hX.toLp X‖ ≤ r) (hcr : ‖c‖ ≤ r) :
    ‖(memLp_clm_add_const hm hA hAb hA₁ hA₁b hX c).toLp (fun ω ↦ A ω (X ω) + A₁ ω c)‖ ≤
      (M_A + M_A₁) * r := by
  have hAm : AEStronglyMeasurable A P := (hA.mono hm).aestronglyMeasurable
  have hA₁m : AEStronglyMeasurable A₁ P := (hA₁.mono hm).aestronglyMeasurable
  have h_app : ∀ {B : Ω → (E →L[ℝ] E)} (hBm : AEStronglyMeasurable B P) {M : ℝ}
      (hBb : ∀ ω, ‖B ω‖ ≤ M) {Y : Ω → E} (hY : MemLp Y 2 P),
      ‖(memLp_clm_apply_of_bound hBm hBb hY).toLp (fun ω ↦ B ω (Y ω))‖ ≤ M * ‖hY.toLp Y‖ := by
    intro B hBm M hBb Y hY; refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_clm_apply_of_bound hBm hBb hY).coeFn_toLp, hY.coeFn_toLp] with ω h1 h2
    rw [h1, h2]; exact (ContinuousLinearMap.le_opNorm (B ω) (Y ω)).trans
      (mul_le_mul_of_nonneg_right (hBb ω) (norm_nonneg _))
  have hc : ‖(memLp_const (p := 2) (μ := P) c).toLp (fun _ ↦ c)‖ ≤ r := by
    rw [Lp.norm_toLp, eLpNorm_const' c two_ne_zero ENNReal.coe_ne_top]; simpa [measure_univ]
  have h1 := (h_app hAm hAb hX).trans (mul_le_mul_of_nonneg_left hXr (nonneg_of_bound P hAb))
  have h2 := (h_app hA₁m hA₁b (memLp_const (p := 2) c)).trans
    (mul_le_mul_of_nonneg_left hc (nonneg_of_bound P hA₁b))
  exact (norm_add_le ((memLp_clm_apply_of_bound hAm hAb hX).toLp _)
    ((memLp_clm_apply_of_bound hA₁m hA₁b (memLp_const (p := 2) c)).toLp _)).trans (by linarith)

private lemma norm_integral_coe_le_norm {P : Measure Ω} [IsProbabilityMeasure P] (u : Lp E 2 P) :
    ‖∫ y, (u : Ω → E) y ∂P‖ ≤ ‖u‖ :=
  (norm_integral_le_integral_norm _).trans <| by
    rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u), Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

end NormedHelpers

section HilbertHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_toLp_discreteIncrement_smul_le {ℱ : Filtration ℕ mΩ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} {N : ℕ} {P : Measure Ω}
    (hw : IsDiscreteNoiseProcess ℱ w h N P) {k : ℕ} (hk : k ≤ N) (j : Fin d)
    {X : Ω → E} (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 P) :
    ‖(memLp_discreteIncrement_smul hw hk j hX_meas hX_L2).toLp
        (fun ω ↦ discreteIncrement w k ω j • X ω)‖ ≤ Real.sqrt h * ‖hX_L2.toLp X‖ := by
  have hp : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hnorm_sq : ∀ f : Lp E 2 P, ‖f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := fun f ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
  have hsmul := memLp_discreteIncrement_smul hw hk j hX_meas hX_L2
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg h) (norm_nonneg _))
  rw [hnorm_sq, mul_pow, Real.sq_sqrt hw.h_pos.le, hnorm_sq (hX_L2.toLp X),
    integral_congr_ae (hsmul.coeFn_toLp.mono fun ω hω ↦ congrArg (‖·‖ ^ 2) hω),
    integral_congr_ae (hX_L2.coeFn_toLp.mono fun ω hω ↦ congrArg (‖·‖ ^ 2) hω),
    integral_norm_smul_sq_eq_mul_of_condSq (ℱ.le k) hX_meas hX_L2
      (memLp_two_discreteIncrement_comp hw hk j) (hw.condExp_sq k hk j)]

variable [CompleteSpace E]

private lemma condExpL2_coe_ae_eq {P : Measure Ω} (hm : m ≤ mΩ) [IsProbabilityMeasure P]
    (u : Lp E 2 P) : P[(u : Ω → E) | m] =ᵐ[P] (condExpL2 E ℝ hm u : Ω → E) := by
  have hce := (Lp.memLp u).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn] at hce; exact hce.symm

private lemma memLp_condExp_of_Lp {P : Measure Ω} (hm : m ≤ mΩ) [IsProbabilityMeasure P]
    (u : Lp E 2 P) : MemLp (P[(u : Ω → E) | m]) 2 P :=
  (Lp.memLp (condExpL2 E ℝ hm u : Lp E 2 P)).ae_eq (condExpL2_coe_ae_eq hm u).symm

private lemma norm_toLp_condExp_le {P : Measure Ω} (hm : m ≤ mΩ) [IsProbabilityMeasure P]
    (u : Lp E 2 P) : ‖(memLp_condExp_of_Lp hm u).toLp (P[(u : Ω → E) | m])‖ ≤ ‖u‖ := by
  rw [show (memLp_condExp_of_Lp hm u).toLp (P[(u : Ω → E) | m]) = (condExpL2 E ℝ hm u : Lp E 2 P)
    from Lp.ext ((memLp_condExp_of_Lp hm u).coeFn_toLp.trans (condExpL2_coe_ae_eq hm u))]
  exact norm_condExpL2_coe_le hm u

end HilbertHelpers
end Helpers

/-! ### One-step linear mean-field transition and forward equation -/

section LinearStep
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
  (A A₁ : E →L[ℝ] E) (B B₁ : Fin d → (E →L[ℝ] E)) (φ : E) (ψ : Fin d → E)
  (dw : EuclideanSpace ℝ (Fin d))

/-- One-step linear mean-field forward transition map
$(z + A z + A_1 \mathbb{E}[z] + \varphi) +
\sum_{j=1}^d \Delta w^j (B^j z + B_1^j \mathbb{E}[z] + \psi^j)$. -/
def mfLinearStep (z Ez : E) : E :=
  (z + A z + A₁ Ez + φ) + ∑ j : Fin d, dw j • (B j z + B₁ j Ez + ψ j)

/-- Definitional equation for `mfLinearStep`. -/
theorem mfLinearStep_def : mfLinearStep A A₁ B B₁ φ ψ dw = fun z Ez ↦
    (z + A z + A₁ Ez + φ) + ∑ j : Fin d, dw j • (B j z + B₁ j Ez + ψ j) := by rfl

/-- Pointwise evaluation of `mfLinearStep`. -/
@[simp, grind =]
theorem mfLinearStep_apply (z Ez : E) : mfLinearStep A A₁ B B₁ φ ψ dw z Ez =
    (z + A z + A₁ Ez + φ) + ∑ j : Fin d, dw j • (B j z + B₁ j Ez + ψ j) := by rfl

end LinearStep

section LinearForward
variable {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

section ForwardDef
variable (A A₁ : ℕ → Ω → (E →L[ℝ] E)) (B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E))
  (φ : ℕ → Ω → E) (ψ : ℕ → Fin d → Ω → E) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (P : Measure Ω) (ξ : Ω → E)

/-- Recursive solution $z = (z_k)$ of the linear mean-field forward stochastic difference
equation starting from $z_0 = \xi$. -/
noncomputable def mfLinearForward : ℕ → Ω → E :=
  Nat.rec ξ fun k z_k ω ↦ mfLinearStep (A k ω) (A₁ k ω) (fun j ↦ B k j ω)
    (fun j ↦ B₁ k j ω) (φ k ω) (fun j ↦ ψ k j ω) (discreteIncrement w k ω) (z_k ω) (∫ y, z_k y ∂P)

/-- Definitional equation for `mfLinearForward`. -/
theorem mfLinearForward_def : mfLinearForward A A₁ B B₁ φ ψ w P ξ =
    Nat.rec ξ (fun k z_k ω ↦ mfLinearStep (A k ω) (A₁ k ω) (fun j ↦ B k j ω)
      (fun j ↦ B₁ k j ω) (φ k ω) (fun j ↦ ψ k j ω) (discreteIncrement w k ω)
      (z_k ω) (∫ y, z_k y ∂P)) := by rfl

/-- Initial condition of `mfLinearForward` at time $0$. -/
@[simp, grind =]
theorem mfLinearForward_zero : mfLinearForward A A₁ B B₁ φ ψ w P ξ 0 = ξ := by rfl

/-- One-step forward recurrence of `mfLinearForward`. -/
@[simp, grind =]
theorem mfLinearForward_succ (k : ℕ) (ω : Ω) :
    mfLinearForward A A₁ B B₁ φ ψ w P ξ (k + 1) ω =
      mfLinearStep (A k ω) (A₁ k ω) (fun j ↦ B k j ω) (fun j ↦ B₁ k j ω)
        (φ k ω) (fun j ↦ ψ k j ω) (discreteIncrement w k ω)
        (mfLinearForward A A₁ B B₁ φ ψ w P ξ k ω)
        (∫ y, mfLinearForward A A₁ B B₁ φ ψ w P ξ k y ∂P) := by rfl

private lemma mfLinearForward_succ_eq_add (k : ℕ) :
    mfLinearForward A A₁ B B₁ φ ψ w P ξ (k + 1) =
      (fun ω ↦ mfLinearForward A A₁ B B₁ φ ψ w P ξ k ω +
        (A k ω (mfLinearForward A A₁ B B₁ φ ψ w P ξ k ω) +
          A₁ k ω (∫ y, mfLinearForward A A₁ B B₁ φ ψ w P ξ k y ∂P)) + φ k ω) +
      (fun ω ↦ ∑ j : Fin d, discreteIncrement w k ω j •
        ((B k j ω (mfLinearForward A A₁ B B₁ φ ψ w P ξ k ω) +
          B₁ k j ω (∫ y, mfLinearForward A A₁ B B₁ φ ψ w P ξ k y ∂P)) + ψ k j ω)) := by
  ext ω; simp only [mfLinearForward_succ, mfLinearStep_apply, Pi.add_apply, add_assoc]

end ForwardDef

variable {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {h : ℝ} {N : ℕ} {P : Measure Ω}

/-- Square-integrability of the step-$k$ forcing term $\phi_k + \sum_{j=1}^d \Delta w_k^j
\psi_k^j$ for $k \le N$. -/
theorem memLp_mfLinearForcing (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {φ : Ω → E} {ψ : Fin d → Ω → E} {k : ℕ} (hk : k ≤ N) (hφ_L2 : MemLp φ 2 P)
    (hψ_meas : ∀ j, StronglyMeasurable[ℱ k] (ψ j)) (hψ_L2 : ∀ j, MemLp (ψ j) 2 P) :
    MemLp (fun ω ↦ φ ω + ∑ j : Fin d, discreteIncrement w k ω j • ψ j ω) 2 P :=
  hφ_L2.add (memLp_finsetSum Finset.univ fun j _ ↦
    memLp_discreteIncrement_smul hw hk j (hψ_meas j) (hψ_L2 j))

/-- Adaptedness of `mfLinearForward` in a real normed space $E$: assuming operator-norm strong
$\mathcal{F}_k$-measurability of the coefficients, `mfLinearForward ... k` is strongly
$\mathcal{F}_k$-measurable for all $k \le N + 1$. -/
theorem stronglyMeasurable_mfLinearForward (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    {φ : ℕ → Ω → E} {ψ : ℕ → Fin d → Ω → E} {ξ : Ω → E}
    (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) (hA₁ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A₁ k))
    (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j))
    (hB₁ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B₁ k j))
    (hφ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (φ k))
    (hψ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (ψ k j))
    (hξ : StronglyMeasurable[ℱ 0] ξ) {k : ℕ} (hk : k ≤ N + 1) :
    StronglyMeasurable[ℱ k] (mfLinearForward A A₁ B B₁ φ ψ w P ξ k) := by
  induction k with
  | zero => simpa only [mfLinearForward_zero] using hξ
  | succ k ih =>
      have hkN := Nat.lt_succ_iff.mp hk; have hmono := ℱ.mono (Nat.le_succ k)
      have hzk := ih (hkN.trans (Nat.le_succ N))
      rw [mfLinearForward_succ_eq_add]
      exact (((hzk.add (stronglyMeasurable_clm_add_const (hA k hkN) (hA₁ k hkN) hzk _)).add
        (hφ k hkN)).mono hmono).add (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable
          (stronglyMeasurable_discreteIncrement hw hkN)).smul
          (((stronglyMeasurable_clm_add_const (hB k hkN j) (hB₁ k hkN j) hzk _).add
            (hψ k hkN j)).mono hmono))

/-- Square-integrability of `mfLinearForward ... k` for all $k \le N + 1$ in a real normed space
$E$, under operator-norm strong $\mathcal{F}_k$-measurability and uniform pointwise operator-norm
bounds on the coefficients. -/
theorem memLp_mfLinearForward (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
    {φ : ℕ → Ω → E} {ψ : ℕ → Fin d → Ω → E} {ξ : Ω → E}
    (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) {M_A : ℕ → ℝ}
    (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k) (hA₁ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A₁ k))
    {M_A₁ : ℕ → ℝ} (hA₁b : ∀ k ≤ N, ∀ ω, ‖A₁ k ω‖ ≤ M_A₁ k)
    (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j)) {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
    (hB₁ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B₁ k j)) {M_B₁ : ℕ → Fin d → ℝ}
    (hB₁b : ∀ k ≤ N, ∀ j ω, ‖B₁ k j ω‖ ≤ M_B₁ k j)
    (hφ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (φ k)) (hφL : ∀ k ≤ N, MemLp (φ k) 2 P)
    (hψ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (ψ k j))
    (hψL : ∀ k ≤ N, ∀ j, MemLp (ψ k j) 2 P)
    (hξ : StronglyMeasurable[ℱ 0] ξ) (hξL : MemLp ξ 2 P) {k : ℕ} (hk : k ≤ N + 1) :
    MemLp (mfLinearForward A A₁ B B₁ φ ψ w P ξ k) 2 P := by
  have hp : IsProbabilityMeasure P := hw.isProbabilityMeasure
  induction k with
  | zero => simpa only [mfLinearForward_zero] using hξL
  | succ k ih =>
      have hkN := Nat.lt_succ_iff.mp hk; have hzk_L2 := ih (hkN.trans (Nat.le_succ N))
      have hzk_m := stronglyMeasurable_mfLinearForward hw hA hA₁ hB hB₁ hφ hψ hξ
        (hkN.trans (Nat.le_succ N))
      rw [mfLinearForward_succ_eq_add]
      exact ((hzk_L2.add (memLp_clm_add_const (ℱ.le k) (hA k hkN) (hAb k hkN) (hA₁ k hkN)
        (hA₁b k hkN) hzk_L2 _)).add (hφL k hkN)).add
        (memLp_finsetSum Finset.univ fun j _ ↦ memLp_discreteIncrement_smul hw hkN j
          ((stronglyMeasurable_clm_add_const (hB k hkN j) (hB₁ k hkN j) hzk_m _).add (hψ k hkN j))
          ((memLp_clm_add_const (ℱ.le k) (hB k hkN j) (hBb k hkN j) (hB₁ k hkN j) (hB₁b k hkN j)
            hzk_L2 _).add (hψL k hkN j)))

end LinearForward

/-! ### One-step homogeneous transition operator $\Theta_k$ -/

section TransitionStepOp
variable {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} {N : ℕ} {P : Measure Ω}

private noncomputable def mfStepFun (k : ℕ) (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (A A₁ : Ω → (E →L[ℝ] E)) (B B₁ : Fin d → Ω → (E →L[ℝ] E)) (u : Lp E 2 P) (ω : Ω) : E :=
  (P[(u : Ω → E) | ℱ k] ω + (A ω (P[(u : Ω → E) | ℱ k] ω) + A₁ ω (∫ y, (u : Ω → E) y ∂P))) +
    ∑ j : Fin d, discreteIncrement w k ω j •
      (B j ω (P[(u : Ω → E) | ℱ k] ω) + B₁ j ω (∫ y, (u : Ω → E) y ∂P))

variable {k : ℕ} (hk : k ≤ N) (hw : IsDiscreteNoiseProcess ℱ w h N P)
  {A A₁ : Ω → (E →L[ℝ] E)} {B B₁ : Fin d → Ω → (E →L[ℝ] E)}
  (hA : StronglyMeasurable[ℱ k] A) {M_A : ℝ} (hAb : ∀ ω, ‖A ω‖ ≤ M_A)
  (hA₁ : StronglyMeasurable[ℱ k] A₁) {M_A₁ : ℝ} (hA₁b : ∀ ω, ‖A₁ ω‖ ≤ M_A₁)
  (hB : ∀ j, StronglyMeasurable[ℱ k] (B j)) {M_B : Fin d → ℝ} (hBb : ∀ j ω, ‖B j ω‖ ≤ M_B j)
  (hB₁ : ∀ j, StronglyMeasurable[ℱ k] (B₁ j)) {M_B₁ : Fin d → ℝ} (hB₁b : ∀ j ω, ‖B₁ j ω‖ ≤ M_B₁ j)

section StepBuild
include hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b

private lemma memLp_mfStepFun (u : Lp E 2 P) : MemLp (mfStepFun k ℱ w P A A₁ B B₁ u) 2 P := by
  have hp : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have huk := memLp_condExp_of_Lp (ℱ.le k) u
  exact (huk.add (memLp_clm_add_const (ℱ.le k) hA hAb hA₁ hA₁b huk _)).add
    (memLp_finsetSum Finset.univ fun j _ ↦ memLp_discreteIncrement_smul hw hk j
      (stronglyMeasurable_clm_add_const (hB j) (hB₁ j) stronglyMeasurable_condExp _)
      (memLp_clm_add_const (ℱ.le k) (hB j) (hBb j) (hB₁ j) (hB₁b j) huk _))

private lemma norm_mfStepFun_toLp_le (u : Lp E 2 P) :
    ‖(memLp_mfStepFun hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u).toLp
        (mfStepFun k ℱ w P A A₁ B B₁ u)‖ ≤
      (1 + M_A + M_A₁ + Real.sqrt h * ∑ j : Fin d, (M_B j + M_B₁ j)) * ‖u‖ := by
  have hp : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have huk := memLp_condExp_of_Lp (ℱ.le k) u
  have huk_n := norm_toLp_condExp_le (ℱ.le k) u; have hEu_n := norm_integral_coe_le_norm u
  have hAA₁ := memLp_clm_add_const (ℱ.le k) hA hAb hA₁ hA₁b huk (∫ y, (u : Ω → E) y ∂P)
  have hAA₁_n := norm_toLp_clm_add_const_le (ℱ.le k) hA hAb hA₁ hA₁b huk _ huk_n hEu_n
  have hXm := fun j ↦ stronglyMeasurable_clm_add_const (hB j) (hB₁ j)
    (X := P[(u : Ω → E) | ℱ k]) stronglyMeasurable_condExp (∫ y, (u : Ω → E) y ∂P)
  have hXL := fun j ↦ memLp_clm_add_const (ℱ.le k) (hB j) (hBb j) (hB₁ j) (hB₁b j) huk
    (∫ y, (u : Ω → E) y ∂P)
  let S : Fin d → Lp E 2 P := fun j ↦ (memLp_discreteIncrement_smul hw hk j (hXm j) (hXL j)).toLp _
  have hm := memLp_mfStepFun hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u
  have hdec : hm.toLp (mfStepFun k ℱ w P A A₁ B B₁ u) = (huk.toLp _ + hAA₁.toLp _) + ∑ j, S j := by
    ext1; refine hm.coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_add (huk.toLp _ + hAA₁.toLp _) (∑ j, S j),
      Lp.coeFn_add (huk.toLp _) (hAA₁.toLp _), huk.coeFn_toLp, hAA₁.coeFn_toLp,
      Lp.coeFn_fun_finsetSum Finset.univ S, ae_all_iff.mpr fun j ↦
        (memLp_discreteIncrement_smul hw hk j (hXm j) (hXL j)).coeFn_toLp] with
        ω ha1 ha2 h0 h12 hsum hSj
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, h0, h12, hsum]
    dsimp only [mfStepFun]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ (hSj j).symm
  rw [hdec]
  have h1 : ‖huk.toLp _ + hAA₁.toLp _‖ ≤ (1 + M_A + M_A₁) * ‖u‖ := by
    linarith [norm_add_le (huk.toLp (P[(u : Ω → E) | ℱ k])) (hAA₁.toLp _)]
  have h2 : ‖∑ j : Fin d, S j‖ ≤ (Real.sqrt h * ∑ j : Fin d, (M_B j + M_B₁ j)) * ‖u‖ := by
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq <| by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine (norm_toLp_discreteIncrement_smul_le hw hk j (hXm j) (hXL j)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_toLp_clm_add_const_le (ℱ.le k) (hB j) (hBb j)
      (hB₁ j) (hB₁b j) huk _ huk_n hEu_n) (Real.sqrt_nonneg h)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

end StepBuild

/-- One-step homogeneous linear mean-field transition operator $\Theta_k \in \mathcal{B}(L^2(P; E))$
mapping $u$ to $(I + A_k)\Pi_k u + A_{1,k}\mathbb{E}[u] +
\sum_{j=1}^d \Delta w_k^j (B_k^j \Pi_k u + B_{1,k}^j \mathbb{E}[u])$, constructed under
operator-norm strong $\mathcal{F}_k$-measurability and uniform pointwise operator-norm bounds. -/
noncomputable def mfTransitionStepOp : Lp E 2 P →L[ℝ] Lp E 2 P :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_mfStepFun hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u).toLp
        (mfStepFun k ℱ w P A A₁ B B₁ u)
      map_add' := fun u v ↦ by
        have hp := hw.isProbabilityMeasure
        let hFu := memLp_mfStepFun hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u
        let hFv := memLp_mfStepFun hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b v
        have hu := (Lp.memLp u).integrable one_le_two; have hv := (Lp.memLp v).integrable one_le_two
        have hce := (condExp_congr_ae (Lp.coeFn_add u v)).trans (condExp_add hu hv (ℱ k))
        have hint := (integral_congr_ae (Lp.coeFn_add u v)).trans (integral_add hu hv)
        ext1; refine (MemLp.coeFn_toLp _).trans ?_
        filter_upwards [hFu.coeFn_toLp, hFv.coeFn_toLp,
          Lp.coeFn_add (hFu.toLp _) (hFv.toLp _), hce] with ω h1 h2 h3 hω
        rw [h3, Pi.add_apply, h1, h2]; dsimp only [mfStepFun]
        simp only [hω, Pi.add_apply, hint, map_add, smul_add, Finset.sum_add_distrib]; abel
      map_smul' := fun c u ↦ by
        let hFu := memLp_mfStepFun hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u
        have hce := (condExp_congr_ae (Lp.coeFn_smul c u)).trans (condExp_smul c (u : Ω → E) (ℱ k))
        have hint := (integral_congr_ae (Lp.coeFn_smul c u)).trans (integral_smul c (u : Ω → E))
        ext1; refine (MemLp.coeFn_toLp _).trans ?_
        filter_upwards [hFu.coeFn_toLp, Lp.coeFn_smul c (hFu.toLp _), hce] with ω h1 h2 hω
        rw [RingHom.id_apply, h2, Pi.smul_apply, h1]; dsimp only [mfStepFun]
        simp only [hω, Pi.smul_apply, hint, map_smul, smul_add, smul_comm _ c, Finset.smul_sum] }
    (1 + M_A + M_A₁ + Real.sqrt h * ∑ j : Fin d, (M_B j + M_B₁ j))
    (norm_mfStepFun_toLp_le hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b)

/-- Almost-everywhere pointwise representation of `mfTransitionStepOp`. -/
theorem mfTransitionStepOp_ae_eq (u : Lp E 2 P) :
    (mfTransitionStepOp hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u : Ω → E) =ᵐ[P]
      fun ω ↦ (P[(u : Ω → E) | ℱ k] ω + A ω (P[(u : Ω → E) | ℱ k] ω) +
          A₁ ω (∫ y, (u : Ω → E) y ∂P)) +
        ∑ j : Fin d, discreteIncrement w k ω j •
          (B j ω (P[(u : Ω → E) | ℱ k] ω) + B₁ j ω (∫ y, (u : Ω → E) y ∂P)) := by
  refine (memLp_mfStepFun hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u).coeFn_toLp.trans
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [mfStepFun]; rw [← add_assoc (P[(u : Ω → E) | ℱ k] ω)]

/-- Invariance of `mfTransitionStepOp` under $\Pi_k$: $\Theta_k(\Pi_k u) = \Theta_k u$. -/
theorem mfTransitionStepOp_comp_condExp (u : Lp E 2 P) :
    mfTransitionStepOp hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b
        (condExpL2 E ℝ (ℱ.le k) u : Lp E 2 P) =
      mfTransitionStepOp hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u := by
  have hp : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hae := (condExpL2_coe_ae_eq (ℱ.le k) u).symm
  have hce := (condExp_congr_ae hae).trans (condExp_condExp_of_le le_rfl (ℱ.le k))
  have hint := (integral_congr_ae hae).trans (integral_condExp (ℱ.le k))
  ext1
  refine (mfTransitionStepOp_ae_eq hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b _).trans
    (EventuallyEq.trans ?_ (mfTransitionStepOp_ae_eq hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u).symm)
  filter_upwards [hce] with ω hω; rw [hω, hint]

/-- Operator norm bound for `mfTransitionStepOp` in terms of the uniform pointwise operator-norm
bounds $M_A, M_{A_1}, M_B^j, M_{B_1}^j$:
$\|\Theta_k\|_{\mathcal{B}(L^2)} \le 1 + M_A + M_{A_1} + \sqrt{h} \sum_{j=1}^d (M_B^j + M_{B_1}^j)$.
-/
theorem norm_mfTransitionStepOp_le :
    ‖mfTransitionStepOp hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b‖ ≤
      1 + M_A + M_A₁ + Real.sqrt h * ∑ j : Fin d, (M_B j + M_B₁ j) := by
  have hp : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hMA := nonneg_of_bound P hAb; have hMA₁ := nonneg_of_bound P hA₁b
  have hsum : 0 ≤ ∑ j : Fin d, (M_B j + M_B₁ j) := Finset.sum_nonneg fun j _ ↦
    add_nonneg (nonneg_of_bound P (hBb j)) (nonneg_of_bound P (hB₁b j))
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Subspace membership $\Theta_k u \in L^2(\Omega, \mathcal{F}_{k+1}, P; E)$ (`lpMeas`). -/
theorem mfTransitionStepOp_mem_lpMeas (u : Lp E 2 P) :
    mfTransitionStepOp hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u ∈ lpMeas E ℝ (ℱ (k + 1)) 2 P := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  have hmono := ℱ.mono (Nat.le_succ k)
  have huk : StronglyMeasurable[ℱ k] P[(u : Ω → E) | ℱ k] := stronglyMeasurable_condExp
  refine (((huk.add (stronglyMeasurable_clm_add_const hA hA₁ huk
    (∫ y, (u : Ω → E) y ∂P))).mono hmono).add
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable
          (stronglyMeasurable_discreteIncrement hw hk)).smul
          ((stronglyMeasurable_clm_add_const (hB j) (hB₁ j) huk
            (∫ y, (u : Ω → E) y ∂P)).mono hmono))).aestronglyMeasurable.congr
    (memLp_mfStepFun hk hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b u).coeFn_toLp.symm

end TransitionStepOp

/-! ### Two-parameter transition semigroup $\Phi_{l,k}$ and variation of constants -/

section TransitionOp
variable {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} {N : ℕ}
  {P : Measure Ω} (hw : IsDiscreteNoiseProcess ℱ w h N P)
  {A A₁ : ℕ → Ω → (E →L[ℝ] E)} {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)}
  (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k)) {M_A : ℕ → ℝ} (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k)
  (hA₁ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A₁ k))
  {M_A₁ : ℕ → ℝ} (hA₁b : ∀ k ≤ N, ∀ ω, ‖A₁ k ω‖ ≤ M_A₁ k)
  (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j))
  {M_B : ℕ → Fin d → ℝ} (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
  (hB₁ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B₁ k j))
  {M_B₁ : ℕ → Fin d → ℝ} (hB₁b : ∀ k ≤ N, ∀ j ω, ‖B₁ k j ω‖ ≤ M_B₁ k j)

/-- Two-parameter linear mean-field transition operator $\Phi_{l, k} \in \mathcal{B}(L^2(P; E))$:
$0$ for $l < k$, $\mathrm{id}$ for $l = k$, and $\Theta_{l-1} \circ \cdots \circ \Theta_k$ for
$k < l \le N + 1$ (defaulting to $0$ beyond the horizon $l > N + 1$). -/
noncomputable def mfTransitionOp : ℕ → ℕ → (Lp E 2 P →L[ℝ] Lp E 2 P)
  | 0, k => if k = 0 then ContinuousLinearMap.id ℝ (Lp E 2 P) else 0
  | l + 1, k =>
      if l + 1 < k then 0
      else if l + 1 = k then ContinuousLinearMap.id ℝ (Lp E 2 P)
      else if hl : l ≤ N then
        mfTransitionStepOp hl hw (hA l hl) (hAb l hl) (hA₁ l hl) (hA₁b l hl)
          (hB l hl) (hBb l hl) (hB₁ l hl) (hB₁b l hl) ∘L mfTransitionOp l k
      else 0

/-- For $l < k$, $\Phi_{l, k} = 0$. -/
theorem mfTransitionOp_lt {l k : ℕ} (hlk : l < k) :
    mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b l k = 0 := by
  cases l <;> simp [mfTransitionOp, hlk, Nat.ne_of_gt hlk]

/-- On the diagonal $l = k$, $\Phi_{k, k} = \mathrm{id}_{L^2}$. -/
@[simp]
theorem mfTransitionOp_self (k : ℕ) :
    mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b k k =
      ContinuousLinearMap.id ℝ (Lp E 2 P) := by
  cases k <;> simp [mfTransitionOp]

/-- One-step right recurrence $\Phi_{l+1, k} = \Theta_l \circ \Phi_{l, k}$ for $k \le l \le N$. -/
theorem mfTransitionOp_succ_right {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N) :
    mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b (l + 1) k =
      mfTransitionStepOp hl hw (hA l hl) (hAb l hl) (hA₁ l hl) (hA₁b l hl)
        (hB l hl) (hBb l hl) (hB₁ l hl) (hB₁b l hl) ∘L
        mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b l k := by
  have h1 : ¬ (l + 1 < k) := by omega
  have h2 : l + 1 ≠ k := by omega
  simp [mfTransitionOp, h1, h2, hl]

/-- Cocycle composition law $\Phi_{l, m} = \Phi_{l, k} \circ \Phi_{k, m}$ for
$m \le k \le l \le N + 1$. -/
theorem mfTransitionOp_comp {m k l : ℕ} (hmk : m ≤ k) (hkl : k ≤ l) (hl : l ≤ N + 1) :
    mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b l m =
      mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b l k ∘L
        mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b k m := by
  induction l with
  | zero => obtain rfl := Nat.le_zero.mp hkl; obtain rfl := Nat.le_zero.mp hmk; simp
  | succ l ih =>
      have hlN := Nat.lt_succ_iff.mp hl
      rcases Nat.eq_or_lt_of_le hkl with rfl | hkl'
      · simp
      · have hkl_le := Nat.lt_succ_iff.mp hkl'
        rw [mfTransitionOp_succ_right hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b (hmk.trans hkl_le) hlN,
          mfTransitionOp_succ_right hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hkl_le hlN,
          ih hkl_le (hlN.trans (Nat.le_succ N)), ContinuousLinearMap.comp_assoc]

/-- Range adaptedness of `mfTransitionOp`: for $k < l \le N + 1$, $\Phi_{l, k} u$ is
$\mathcal{F}_l$-a.e. strongly measurable. -/
theorem mfTransitionOp_range_measurable {k l : ℕ} (hkl : k < l) (hl : l ≤ N + 1) (u : Lp E 2 P) :
    AEStronglyMeasurable[ℱ l]
      (mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b l k u : Ω → E) P := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hkl)
  have hl'N := Nat.lt_succ_iff.mp hl
  rw [mfTransitionOp_succ_right hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b (Nat.lt_succ_iff.mp hkl) hl'N]
  exact mem_lpMeas_iff_aestronglyMeasurable.mp (mfTransitionStepOp_mem_lpMeas hl'N hw
    (hA l' hl'N) (hAb l' hl'N) (hA₁ l' hl'N) (hA₁b l' hl'N) (hB l' hl'N) (hBb l' hl'N)
    (hB₁ l' hl'N) (hB₁b l' hl'N) _)

/-- Invariance of `mfTransitionOp` under precomposition with $\Pi_k$ for $k < l \le N + 1$:
$\Phi_{l, k}(\Pi_k u) = \Phi_{l, k} u$. -/
theorem mfTransitionOp_comp_condExp {k l : ℕ} (hkl : k < l) (hl : l ≤ N + 1) (u : Lp E 2 P) :
    mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b l k (condExpL2 E ℝ (ℱ.le k) u : Lp E 2 P) =
      mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b l k u := by
  rw [mfTransitionOp_comp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b
      (Nat.le_succ k) (Nat.succ_le_of_lt hkl) hl, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, mfTransitionOp_succ_right hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b
      le_rfl (Nat.lt_succ_iff.mp (hkl.trans_le hl)),
    mfTransitionOp_self, ContinuousLinearMap.comp_id, mfTransitionStepOp_comp_condExp]

/-- Variation-of-constants representation of the forward solution in $L^2(P; E)$ for all
$k \le N + 1$:
$z_k = \Phi_{k, 0} \xi + \sum_{s=0}^{k-1} \Phi_{k, s+1}(\phi_s + \sum_{j=1}^d \Delta w_s^j
\psi_s^j)$. -/
theorem mfLinearForward_eq_variationOfConstants
    {φ : ℕ → Ω → E} {ψ : ℕ → Fin d → Ω → E} {ξ : Ω → E}
    (hφ : ∀ k ≤ N, StronglyMeasurable[ℱ k] (φ k)) (hφL : ∀ k ≤ N, MemLp (φ k) 2 P)
    (hψ : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (ψ k j)) (hψL : ∀ k ≤ N, ∀ j, MemLp (ψ k j) 2 P)
    (hξ : StronglyMeasurable[ℱ 0] ξ) (hξL : MemLp ξ 2 P) {k : ℕ} (hk : k ≤ N + 1) :
    (memLp_mfLinearForward hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hφ hφL hψ hψL hξ hξL hk).toLp
        (mfLinearForward A A₁ B B₁ φ ψ w P ξ k) =
      mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b k 0 (hξL.toLp ξ) +
        ∑ s ∈ Finset.range k, mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b k (s + 1)
          (if hs : s ≤ N then (memLp_mfLinearForcing hw hs (hφL s hs) (hψ s hs) (hψL s hs)).toLp
            (fun ω ↦ φ s ω + ∑ j : Fin d, discreteIncrement w s ω j • ψ s j ω) else 0) := by
  have hp : IsProbabilityMeasure P := hw.isProbabilityMeasure
  let Φ := mfTransitionOp hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b
  let η : ℕ → Lp E 2 P := fun s ↦ if hs : s ≤ N then
    (memLp_mfLinearForcing hw hs (hφL s hs) (hψ s hs) (hψL s hs)).toLp
      (fun ω ↦ φ s ω + ∑ j : Fin d, discreteIncrement w s ω j • ψ s j ω) else 0
  induction k with
  | zero =>
      simp only [mfTransitionOp_self, ContinuousLinearMap.id_apply, Finset.range_zero,
        Finset.sum_empty, add_zero]
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω ↦ by simp)
  | succ k ih =>
      have hkN : k ≤ N := Nat.lt_succ_iff.mp hk; have hk_le : k ≤ N + 1 := hkN.trans (Nat.le_succ N)
      have hzk_m := stronglyMeasurable_mfLinearForward hw hA hA₁ hB hB₁ hφ hψ hξ hk_le
      have hzk_L2 := memLp_mfLinearForward hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hφ hφL hψ hψL
        hξ hξL hk_le
      let Zk : Lp E 2 P := hzk_L2.toLp (mfLinearForward A A₁ B B₁ φ ψ w P ξ k)
      let Θk := mfTransitionStepOp hkN hw (hA k hkN) (hAb k hkN) (hA₁ k hkN) (hA₁b k hkN)
        (hB k hkN) (hBb k hkN) (hB₁ k hkN) (hB₁b k hkN)
      have hstep : (memLp_mfLinearForward hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hφ hφL hψ hψL
          hξ hξL hk).toLp (mfLinearForward A A₁ B B₁ φ ψ w P ξ (k + 1)) = Θk Zk + η k := by
        ext1
        have hηk : (η k : Ω → E) =ᵐ[P]
            fun ω ↦ φ k ω + ∑ j : Fin d, discreteIncrement w k ω j • ψ k j ω := by
          dsimp only [η]; split_ifs; exact MemLp.coeFn_toLp _
        have hce := (condExp_congr_ae hzk_L2.coeFn_toLp).trans (EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le k) hzk_m (hzk_L2.integrable one_le_two)))
        refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (Θk Zk) (η k)).symm)
        filter_upwards [(mfTransitionStepOp_ae_eq hkN hw (hA k hkN) (hAb k hkN) (hA₁ k hkN)
          (hA₁b k hkN) (hB k hkN) (hBb k hkN) (hB₁ k hkN) (hB₁b k hkN) Zk), hηk, hce] with
            ω hΘ hη hceω
        rw [Pi.add_apply, hΘ, hη, hceω, integral_congr_ae hzk_L2.coeFn_toLp,
          mfLinearForward_succ, mfLinearStep_apply]
        simp only [smul_add, Finset.sum_add_distrib]; abel
      have hsucc : ∀ s ≤ k, ∀ x, Θk (Φ k s x) = Φ (k + 1) s x := fun s hs x ↦ by
        dsimp only [Φ]
        rw [mfTransitionOp_succ_right hw hA hAb hA₁ hA₁b hB hBb hB₁ hB₁b hs hkN]; rfl
      rw [hstep, show Zk = Φ k 0 (hξL.toLp ξ) + ∑ s ∈ Finset.range k, Φ k (s + 1) (η s)
          from ih hk_le, map_add, map_sum, Finset.sum_range_succ]
      dsimp only [Φ]; rw [mfTransitionOp_self, ContinuousLinearMap.id_apply]
      rw [hsucc 0 (Nat.zero_le k) _, Finset.sum_congr rfl fun s hs ↦
        hsucc (s + 1) (Finset.mem_range.mp hs) (η s), add_assoc]

end TransitionOp

section ForwardUniqueness
variable {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Almost-everywhere uniqueness of solutions to the linear mean-field forward stochastic
difference equation up to horizon $N + 1$. -/
theorem mfLinearForward_unique {A A₁ : ℕ → Ω → (E →L[ℝ] E)}
    {B B₁ : ℕ → Fin d → Ω → (E →L[ℝ] E)} {φ : ℕ → Ω → E} {ψ : ℕ → Fin d → Ω → E}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} {ξ : Ω → E} {N : ℕ}
    {z : ℕ → Ω → E} (hz0 : z 0 =ᵐ[P] ξ)
    (hz_step : ∀ k ≤ N, z (k + 1) =ᵐ[P] fun ω ↦
      mfLinearStep (A k ω) (A₁ k ω) (fun j ↦ B k j ω) (fun j ↦ B₁ k j ω)
        (φ k ω) (fun j ↦ ψ k j ω) (discreteIncrement w k ω)
        (z k ω) (∫ y, z k y ∂P)) {k : ℕ} (hk : k ≤ N + 1) :
    z k =ᵐ[P] mfLinearForward A A₁ B B₁ φ ψ w P ξ k := by
  induction k with
  | zero => simpa only [mfLinearForward_zero] using hz0
  | succ k ih =>
      have hkN := Nat.lt_succ_iff.mp hk; have ihk := ih (hkN.trans (Nat.le_succ N))
      have hint := integral_congr_ae ihk
      filter_upwards [hz_step k hkN, ihk] with ω hstep hω
      rw [hstep, mfLinearForward_succ, hω, hint]

end ForwardUniqueness

end PaperLib.ProbabilityTheory
