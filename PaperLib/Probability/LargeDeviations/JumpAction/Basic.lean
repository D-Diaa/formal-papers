module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Poisson Divergence, Jump Hamiltonians, and Jump-Process Lagrangians

Foundations for the large-deviation Hamiltonian and Lagrangian of finite-channel jump processes
in $\mathbb{R}^{\iota}$:

- The **Poisson divergence** (`poissonDiv`), its exact Fenchel–Young dual representation,
  subadditivity (log-sum inequality), joint convexity, lower semicontinuity, superlinear
  coercivity, rescaling homogeneity, and additive/multiplicative rate-perturbation bounds.
- The **jump Hamiltonian** (`jumpHamiltonian`), **dual jump Lagrangian** (`jumpLagrangian`),
  and **primal flux-entropy Lagrangian** (`jumpFluxLagrangian`).
- **Fenchel–Rockafellar / Shwartz–Weiss minimax duality**
  (`jumpLagrangian_eq_jumpFluxLagrangian`) proved via Hahn–Banach separation on the closed
  convex epigraph of the flux-entropy functional, yielding infimum attainment
  (`exists_eq_jumpLagrangian`) and exact characterization of zero-cost velocities
  (`jumpLagrangian_eq_zero_iff`).
- Convexity, lower semicontinuity, superlinear $\ell^1$ coercivity, rate superadditivity,
  positive homogeneity, additive/multiplicative rate-perturbation estimates, and closed-form
  independent-channel evaluation.

## Main definitions

- `PaperLib.ProbabilityTheory.poissonDiv`: the scalar Poisson (I-)divergence
  $\tau(a, b) = a \log(a / b) - a + b \in [0, \infty]$.
- `PaperLib.ProbabilityTheory.jumpFluxLagrangian`: the primal flux-entropy Lagrangian obtained
  by minimizing total Poisson divergence over nonnegative channel fluxes realizing velocity `v`.
- `PaperLib.ProbabilityTheory.jumpHamiltonian`: the large-deviation jump Hamiltonian
  $H(q, \theta) = \sum_{r \in R} q_r (\exp(\langle \theta, \zeta_r \rangle) - 1)$.
- `PaperLib.ProbabilityTheory.jumpLagrangian`: the dual Legendre–Fenchel jump Lagrangian
  $L(q, v) = \sup_{\theta} (\langle \theta, v \rangle - H(q, \theta))$.

## Main results

- `PaperLib.ProbabilityTheory.poissonDiv_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.ofReal_mul_sub_mul_exp_sub_one_le_poissonDiv`,
  `PaperLib.ProbabilityTheory.poissonDiv_eq_iSup`,
  `PaperLib.ProbabilityTheory.poissonDiv_add_le`,
  `PaperLib.ProbabilityTheory.poissonDiv_combo_le`,
  `PaperLib.ProbabilityTheory.lowerSemicontinuous_poissonDiv`,
  `PaperLib.ProbabilityTheory.mul_ofReal_le_poissonDiv_add`,
  `PaperLib.ProbabilityTheory.poissonDiv_le_of_le`,
  `PaperLib.ProbabilityTheory.poissonDiv_perturbation_le`:
  variational representation, convexity, lower semicontinuity, coercivity, and rate-perturbation
  bounds for the Poisson divergence.
- `PaperLib.ProbabilityTheory.continuous_jumpHamiltonian`,
  `PaperLib.ProbabilityTheory.continuous_jumpHamiltonian_rates`,
  `PaperLib.ProbabilityTheory.convexOn_jumpHamiltonian`:
  continuity and convexity of the jump Hamiltonian.
- `PaperLib.ProbabilityTheory.jumpLagrangian_le_jumpFluxLagrangian`,
  `PaperLib.ProbabilityTheory.jumpLagrangian_eq_jumpFluxLagrangian`,
  `PaperLib.ProbabilityTheory.exists_eq_jumpLagrangian`,
  `PaperLib.ProbabilityTheory.jumpLagrangian_eq_zero_iff`:
  Fenchel–Rockafellar / Shwartz–Weiss minimax duality, infimum attainment, and characterization
  of zero-cost velocities.
- `PaperLib.ProbabilityTheory.lowerSemicontinuous_jumpLagrangian`,
  `PaperLib.ProbabilityTheory.jumpLagrangian_add_le`,
  `PaperLib.ProbabilityTheory.jumpLagrangian_smul`,
  `PaperLib.ProbabilityTheory.jumpLagrangian_combo_le`,
  `PaperLib.ProbabilityTheory.jumpLagrangian_joint_combo_le`,
  `PaperLib.ProbabilityTheory.ofReal_mul_l1Norm_le_jumpLagrangian_add`,
  `PaperLib.ProbabilityTheory.jumpLagrangian_le_of_le`,
  `PaperLib.ProbabilityTheory.jumpLagrangian_perturbation_le`,
  `PaperLib.ProbabilityTheory.jumpLagrangian_stdBasis_eq_sum_poissonDiv`:
  structural, coercivity, perturbation, and independent-channel closed-form properties of the
  jump Lagrangian.

## References

- A. Shwartz and A. Weiss, *Large Deviations for Performance Analysis: Queues, Communication
  and Computing*, CRC Press, 2019 (DOI: 10.1201/9780429454820).
- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  1998 (DOI: 10.1007/978-1-4612-5320-4).
- P. Dupuis and R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  John Wiley & Sons, 1997 (DOI: 10.1002/9781118165904).
-/

public section

noncomputable section

open Filter Real Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

private lemma ofReal_sum_le_sum_ofReal {α : Type*} (s : Finset α) (f : α → ℝ) :
    ENNReal.ofReal (∑ a ∈ s, f a) ≤ ∑ a ∈ s, ENNReal.ofReal (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

private lemma lowerSemicontinuous_finset_sum_ennreal {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ≥0∞) (hf : ∀ a ∈ s, LowerSemicontinuous (f a)) :
    LowerSemicontinuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | @insert a s ha ih =>
      have hsum : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
        funext x; exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma ennreal_le_of_forall_nnreal_lt {x y : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < x → (t : ℝ≥0∞) ≤ y) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hlt
  have ht : ((d.toNNReal : ℝ≥0) : ℝ≥0∞) = d := ENNReal.coe_toNNReal (ne_top_of_lt hd₂)
  exact not_lt_of_ge (h d.toNNReal (ht.symm ▸ hd₂)) (ht.symm ▸ hd₁)

/-! ### Poisson divergence -/

section PoissonDiv

/-- The **Poisson (I-)divergence** $\tau(a, b) = a \log(a / b) - a + b \in [0, \infty]$ between
nonnegative rates `a, b : ℝ≥0`, with the standard boundary conventions $\tau(0, b) = b$,
$\tau(0, 0) = 0$, and $\tau(a, 0) = \infty$ for $a > 0$. -/
def poissonDiv (a b : ℝ≥0) : ℝ≥0∞ :=
  if b = 0 then if a = 0 then 0 else ⊤
  else ENNReal.ofReal ((a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (a : ℝ) + (b : ℝ))

/-- Definitional expansion of `poissonDiv`. -/
theorem poissonDiv_def (a b : ℝ≥0) :
    poissonDiv a b =
      if b = 0 then if a = 0 then 0 else ⊤
      else ENNReal.ofReal ((a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (a : ℝ) + (b : ℝ)) := by
  rw [poissonDiv]

private lemma real_poisson_eq_mul_klFun {a b : ℝ≥0} (hb : b ≠ 0) :
    (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (a : ℝ) + (b : ℝ) =
      (b : ℝ) * InformationTheory.klFun ((a : ℝ) / (b : ℝ)) := by
  have hb' : (b : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hb
  rw [InformationTheory.klFun_apply]; field_simp [hb']; ring

private lemma real_poisson_nonneg {a b : ℝ≥0} (hb : b ≠ 0) :
    0 ≤ (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (a : ℝ) + (b : ℝ) := by
  rw [real_poisson_eq_mul_klFun hb]
  exact mul_nonneg b.coe_nonneg
    (InformationTheory.klFun_nonneg (div_nonneg a.coe_nonneg b.coe_nonneg))

@[simp]
lemma poissonDiv_zero_left (b : ℝ≥0) : poissonDiv 0 b = (b : ℝ≥0∞) := by
  rw [poissonDiv_def]; by_cases hb : b = 0 <;> simp [hb]

@[simp]
lemma poissonDiv_zero_right (a : ℝ≥0) : poissonDiv a 0 = if a = 0 then 0 else ⊤ := by
  simp [poissonDiv_def]

@[simp]
lemma poissonDiv_self (a : ℝ≥0) : poissonDiv a a = 0 := by
  rw [poissonDiv_def]; by_cases ha : a = 0 <;> simp [ha]

lemma poissonDiv_of_ne_zero (a : ℝ≥0) {b : ℝ≥0} (hb : b ≠ 0) :
    poissonDiv a b =
      ENNReal.ofReal ((a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (a : ℝ) + (b : ℝ)) := by
  simp [poissonDiv_def, hb]

lemma poissonDiv_ne_top_of_ne_zero (a : ℝ≥0) {b : ℝ≥0} (hb : b ≠ 0) : poissonDiv a b ≠ ⊤ := by
  rw [poissonDiv_of_ne_zero a hb]; exact ENNReal.ofReal_ne_top

lemma poissonDiv_lt_top_iff (a b : ℝ≥0) : poissonDiv a b < ⊤ ↔ (b = 0 → a = 0) := by
  by_cases hb : b = 0
  · subst hb; by_cases ha : a = 0 <;> simp [ha]
  · simp [hb, lt_top_iff_ne_top, poissonDiv_ne_top_of_ne_zero a hb]

/-- The Poisson divergence vanishes if and only if the two rates are equal. -/
theorem poissonDiv_eq_zero_iff (a b : ℝ≥0) : poissonDiv a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases hb : b = 0
  · subst hb; rw [poissonDiv_zero_right] at h
    by_cases ha : a = 0
    · exact ha
    · simp [ha] at h
  · rw [poissonDiv_of_ne_zero a hb, ENNReal.ofReal_eq_zero] at h
    have heq : (b : ℝ) * InformationTheory.klFun ((a : ℝ) / (b : ℝ)) = 0 := by
      rw [← real_poisson_eq_mul_klFun hb]; exact le_antisymm h (real_poisson_nonneg hb)
    have hbpos : (0 : ℝ) < b := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)
    have hdiv := (InformationTheory.klFun_eq_zero_iff (div_nonneg a.coe_nonneg b.coe_nonneg)).mp
      ((mul_eq_zero.mp heq).resolve_left hbpos.ne')
    exact NNReal.coe_injective ((div_eq_one_iff_eq hbpos.ne').mp hdiv)

/-- Positive homogeneity of the Poisson divergence in both arguments. -/
theorem poissonDiv_smul (c a b : ℝ≥0) :
    poissonDiv (c * a) (c * b) = (c : ℝ≥0∞) * poissonDiv a b := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hb : b = 0
    · subst hb; by_cases ha : a = 0
      · simp [ha]
      · simp [ha, mul_ne_zero hc ha, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc)]
    · rw [poissonDiv_of_ne_zero _ (mul_ne_zero hc hb), poissonDiv_of_ne_zero _ hb,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
      congr 1; push_cast; rw [mul_div_mul_left _ _ (NNReal.coe_ne_zero.mpr hc)]; ring

private lemma mul_sub_mul_exp_sub_one_le_real_poisson (a : ℝ≥0) {b : ℝ≥0} (hb : b ≠ 0) (θ : ℝ) :
    (a : ℝ) * θ - (b : ℝ) * (Real.exp θ - 1) ≤
      (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (a : ℝ) + (b : ℝ) := by
  by_cases ha : a = 0
  · subst ha; have := mul_nonneg b.coe_nonneg (Real.exp_pos θ).le; simp; linarith
  · have hapos : (0 : ℝ) < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
    have hbpos : (0 : ℝ) < b := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)
    have hlog := Real.add_one_le_exp (θ - Real.log ((a : ℝ) / (b : ℝ)))
    rw [Real.exp_sub, Real.exp_log (div_pos hapos hbpos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
    have hsimp : (a : ℝ) * (Real.exp θ / ((a : ℝ) / (b : ℝ))) = (b : ℝ) * Real.exp θ := by
      field_simp [hapos.ne', hbpos.ne']
    rw [hsimp] at hmul; linarith

/-- **Fenchel–Young inequality** for the Poisson divergence: for every `θ : ℝ`,
`a * θ - b * (exp θ - 1) ≤ poissonDiv a b`. -/
theorem ofReal_mul_sub_mul_exp_sub_one_le_poissonDiv (a b : ℝ≥0) (θ : ℝ) :
    ENNReal.ofReal ((a : ℝ) * θ - (b : ℝ) * (Real.exp θ - 1)) ≤ poissonDiv a b := by
  by_cases hb : b = 0
  · subst hb; by_cases ha : a = 0 <;> simp [ha]
  · rw [poissonDiv_of_ne_zero a hb]
    exact ENNReal.ofReal_le_ofReal (mul_sub_mul_exp_sub_one_le_real_poisson a hb θ)

/-- **Variational (Legendre–Fenchel) representation** of the Poisson divergence:
`poissonDiv a b = ⨆ θ : ℝ, ENNReal.ofReal (a * θ - b * (exp θ - 1))`. -/
theorem poissonDiv_eq_iSup (a b : ℝ≥0) :
    poissonDiv a b = ⨆ θ : ℝ, ENNReal.ofReal ((a : ℝ) * θ - (b : ℝ) * (Real.exp θ - 1)) := by
  refine le_antisymm ?_ (iSup_le fun θ ↦ ofReal_mul_sub_mul_exp_sub_one_le_poissonDiv a b θ)
  by_cases hb : b = 0
  · subst hb; by_cases ha : a = 0
    · simp [ha]
    · simp only [poissonDiv_zero_right, ha, ↓reduceIte]
      refine ennreal_le_of_forall_nnreal_lt fun c _ ↦ ?_
      have hapos : (0 : ℝ) < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
      let θ : ℝ := (c : ℝ) / (a : ℝ)
      have hval : (a : ℝ) * θ - ((0 : ℝ≥0) : ℝ) * (Real.exp θ - 1) = (c : ℝ) := by
        dsimp only [θ]; simp [mul_div_cancel₀ _ hapos.ne']
      rw [← ENNReal.ofReal_coe_nnreal, ← hval]
      exact le_iSup (fun t : ℝ ↦
        ENNReal.ofReal ((a : ℝ) * t - ((0 : ℝ≥0) : ℝ) * (Real.exp t - 1))) θ
  · by_cases ha : a = 0
    · subst ha; rw [poissonDiv_zero_left]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hbpos : (0 : ℝ) < b := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)
      let θ : ℝ := Real.log ((ε : ℝ) / (b : ℝ))
      have hexp : (b : ℝ) * Real.exp θ = (ε : ℝ) := by
        rw [Real.exp_log (div_pos (NNReal.coe_pos.mpr hε) hbpos)]; field_simp [hbpos.ne']
      have hstep : (b : ℝ≥0∞) ≤
          ENNReal.ofReal (((0 : ℝ≥0) : ℝ) * θ - (b : ℝ) * (Real.exp θ - 1)) + (ε : ℝ≥0∞) := by
        have hval : ((0 : ℝ≥0) : ℝ) * θ - (b : ℝ) * (Real.exp θ - 1) = (b : ℝ) - (ε : ℝ) := by
          simp only [NNReal.coe_zero, zero_mul]; linarith [hexp]
        rw [hval, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
        calc ENNReal.ofReal (b : ℝ) = ENNReal.ofReal (((b : ℝ) - (ε : ℝ)) + (ε : ℝ)) := by ring_nf
          _ ≤ ENNReal.ofReal ((b : ℝ) - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
      exact hstep.trans (by
        gcongr
        exact le_iSup
          (fun t : ℝ ↦ ENNReal.ofReal (((0 : ℝ≥0) : ℝ) * t - (b : ℝ) * (Real.exp t - 1))) θ)
    · have hapos : (0 : ℝ) < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
      have hbpos : (0 : ℝ) < b := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)
      let θ : ℝ := Real.log ((a : ℝ) / (b : ℝ))
      have hval : (a : ℝ) * θ - (b : ℝ) * (Real.exp θ - 1) =
          (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (a : ℝ) + (b : ℝ) := by
        dsimp only [θ]; rw [Real.exp_log (div_pos hapos hbpos)]; field_simp [hbpos.ne']; ring
      rw [poissonDiv_of_ne_zero a hb, ← hval]
      exact le_iSup (fun t : ℝ ↦ ENNReal.ofReal ((a : ℝ) * t - (b : ℝ) * (Real.exp t - 1))) θ

/-- **Log-sum inequality (subadditivity)** for the Poisson divergence:
`poissonDiv (a₁ + a₂) (b₁ + b₂) ≤ poissonDiv a₁ b₁ + poissonDiv a₂ b₂`. -/
theorem poissonDiv_add_le (a₁ a₂ b₁ b₂ : ℝ≥0) :
    poissonDiv (a₁ + a₂) (b₁ + b₂) ≤ poissonDiv a₁ b₁ + poissonDiv a₂ b₂ := by
  rw [poissonDiv_eq_iSup]
  refine iSup_le fun θ ↦ ?_
  have hsplit : ((a₁ + a₂ : ℝ≥0) : ℝ) * θ - ((b₁ + b₂ : ℝ≥0) : ℝ) * (Real.exp θ - 1) =
      ((a₁ : ℝ) * θ - (b₁ : ℝ) * (Real.exp θ - 1)) +
        ((a₂ : ℝ) * θ - (b₂ : ℝ) * (Real.exp θ - 1)) := by push_cast; ring
  rw [hsplit]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (ofReal_mul_sub_mul_exp_sub_one_le_poissonDiv a₁ b₁ θ)
    (ofReal_mul_sub_mul_exp_sub_one_le_poissonDiv a₂ b₂ θ))

/-- **Joint convexity** of the Poisson divergence on `ℝ≥0 × ℝ≥0`. -/
theorem poissonDiv_combo_le (t₁ t₂ a₁ a₂ b₁ b₂ : ℝ≥0) :
    poissonDiv (t₁ * a₁ + t₂ * a₂) (t₁ * b₁ + t₂ * b₂) ≤
      (t₁ : ℝ≥0∞) * poissonDiv a₁ b₁ + (t₂ : ℝ≥0∞) * poissonDiv a₂ b₂ := by
  calc poissonDiv (t₁ * a₁ + t₂ * a₂) (t₁ * b₁ + t₂ * b₂)
      ≤ poissonDiv (t₁ * a₁) (t₁ * b₁) + poissonDiv (t₂ * a₂) (t₂ * b₂) :=
        poissonDiv_add_le _ _ _ _
    _ = (t₁ : ℝ≥0∞) * poissonDiv a₁ b₁ + (t₂ : ℝ≥0∞) * poissonDiv a₂ b₂ := by
        rw [poissonDiv_smul, poissonDiv_smul]

/-- Joint lower semicontinuity of `poissonDiv` on `ℝ≥0 × ℝ≥0`. -/
theorem lowerSemicontinuous_poissonDiv :
    LowerSemicontinuous (fun p : ℝ≥0 × ℝ≥0 ↦ poissonDiv p.1 p.2) := by
  have heq : (fun p : ℝ≥0 × ℝ≥0 ↦ poissonDiv p.1 p.2) =
      fun p ↦ ⨆ θ : ℝ, ENNReal.ofReal ((p.1 : ℝ) * θ - (p.2 : ℝ) * (Real.exp θ - 1)) := by
    funext p; exact poissonDiv_eq_iSup p.1 p.2
  rw [heq]
  exact lowerSemicontinuous_iSup fun θ ↦
    (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous

/-- **Superlinear coercivity** of the Poisson divergence: for any `M : ℝ`,
`a * ofReal M ≤ poissonDiv a b + b * ofReal (exp M - 1)`. -/
theorem mul_ofReal_le_poissonDiv_add (a b : ℝ≥0) (M : ℝ) :
    (a : ℝ≥0∞) * ENNReal.ofReal M ≤
      poissonDiv a b + (b : ℝ≥0∞) * ENNReal.ofReal (Real.exp M - 1) := by
  have hfy := ofReal_mul_sub_mul_exp_sub_one_le_poissonDiv a b M
  calc (a : ℝ≥0∞) * ENNReal.ofReal M
      = ENNReal.ofReal ((a : ℝ) * M) := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul a.coe_nonneg]
    _ = ENNReal.ofReal (((a : ℝ) * M - (b : ℝ) * (Real.exp M - 1)) +
          (b : ℝ) * (Real.exp M - 1)) := by ring_nf
    _ ≤ ENNReal.ofReal ((a : ℝ) * M - (b : ℝ) * (Real.exp M - 1)) +
          ENNReal.ofReal ((b : ℝ) * (Real.exp M - 1)) := ENNReal.ofReal_add_le
    _ ≤ poissonDiv a b + (b : ℝ≥0∞) * ENNReal.ofReal (Real.exp M - 1) := by
        rw [ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal]; gcongr

/-- Increasing the reference rate `b₂ ≤ b₁` increases the Poisson divergence by at most
`b₁ - b₂`, with no dependence on `a`. -/
theorem poissonDiv_le_of_le (a : ℝ≥0) {b₁ b₂ : ℝ≥0} (h : b₂ ≤ b₁) :
    poissonDiv a b₁ ≤ poissonDiv a b₂ + ENNReal.ofReal ((b₁ : ℝ) - (b₂ : ℝ)) := by
  by_cases hb₂ : b₂ = 0
  · subst hb₂; by_cases ha : a = 0 <;> simp [ha]
  · have hb₁ : b₁ ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hb₂) h)
    have hb₁pos : (0 : ℝ) < b₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb₁)
    have hb₂pos : (0 : ℝ) < b₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb₂)
    rw [poissonDiv_of_ne_zero a hb₁, poissonDiv_of_ne_zero a hb₂,
      ← ENNReal.ofReal_add (real_poisson_nonneg hb₂) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases ha : a = 0
    · simp [ha]
    · have hapos : (0 : ℝ) < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
      have hlog := Real.log_le_log (div_pos hapos hb₁pos)
        (div_le_div_of_nonneg_left hapos.le hb₂pos (NNReal.coe_le_coe.mpr h))
      linarith [mul_le_mul_of_nonneg_left hlog hapos.le]

/-- **Multiplicative rate perturbation bound** for the Poisson divergence: if
`(1 - ε) * b₂ ≤ b₁ ≤ (1 + ε) * b₂` with `0 ≤ ε < 1`, then for every scaling parameter `M > 0`,
`poissonDiv a b₁ ≤ (1 + (-log (1 - ε)) / M) * poissonDiv a b₂ +
((-log (1 - ε)) / M * (exp M - 1) + ε) * b₂`.
This holds uniformly across all `a, b₁, b₂ : ℝ≥0`, including `b₂ = 0`. -/
theorem poissonDiv_perturbation_le (a b₁ b₂ : ℝ≥0) {ε M : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hM : 0 < M)
    (hlo : (1 - ε) * (b₂ : ℝ) ≤ (b₁ : ℝ)) (hhi : (b₁ : ℝ) ≤ (1 + ε) * (b₂ : ℝ)) :
    poissonDiv a b₁ ≤
      (1 + ENNReal.ofReal (-Real.log (1 - ε) / M)) * poissonDiv a b₂ +
        ENNReal.ofReal ((-Real.log (1 - ε) / M * (Real.exp M - 1) + ε) * (b₂ : ℝ)) := by
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have hα : 0 ≤ -Real.log (1 - ε) / M :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos h1mε.le (by linarith))) hM.le
  by_cases hb₂ : b₂ = 0
  · subst hb₂
    have hb₁ : b₁ = 0 := NNReal.coe_injective (le_antisymm (by simpa using hhi) b₁.coe_nonneg)
    subst hb₁; simp only [NNReal.coe_zero, mul_zero, ENNReal.ofReal_zero, add_zero]
    exact le_mul_of_one_le_left zero_le le_self_add
  · have hb₂pos : (0 : ℝ) < b₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb₂)
    have hb₁pos : (0 : ℝ) < b₁ := lt_of_lt_of_le (mul_pos h1mε hb₂pos) hlo
    have hb₁ : b₁ ≠ 0 := NNReal.coe_ne_zero.mp hb₁pos.ne'
    have hdiff : ((a : ℝ) * Real.log ((a : ℝ) / (b₁ : ℝ)) - (a : ℝ) + (b₁ : ℝ)) ≤
        ((a : ℝ) * Real.log ((a : ℝ) / (b₂ : ℝ)) - (a : ℝ) + (b₂ : ℝ)) +
          (a : ℝ) * (-Real.log (1 - ε)) + ε * (b₂ : ℝ) := by
      by_cases ha : a = 0
      · subst ha; simp only [NNReal.coe_zero, zero_mul, zero_div, Real.log_zero, sub_zero,
          zero_add]; linarith
      · have hapos : (0 : ℝ) < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
        have hsplit : (a : ℝ) * Real.log ((a : ℝ) / (b₁ : ℝ)) -
            (a : ℝ) * Real.log ((a : ℝ) / (b₂ : ℝ)) = (a : ℝ) * Real.log ((b₂ : ℝ) / (b₁ : ℝ)) := by
          rw [Real.log_div hapos.ne' hb₁pos.ne', Real.log_div hapos.ne' hb₂pos.ne',
            Real.log_div hb₂pos.ne' hb₁pos.ne']; ring
        have hratio : (b₂ : ℝ) / (b₁ : ℝ) ≤ (1 - ε)⁻¹ := by
          rw [div_le_iff₀ hb₁pos, inv_mul_eq_div, le_div_iff₀ h1mε]; linarith
        have hlog : Real.log ((b₂ : ℝ) / (b₁ : ℝ)) ≤ -Real.log (1 - ε) := by
          rw [← Real.log_inv]; exact Real.log_le_log (div_pos hb₂pos hb₁pos) hratio
        linarith [mul_le_mul_of_nonneg_left hlog hapos.le]
    have hcoer : (a : ℝ) * M ≤ ((a : ℝ) * Real.log ((a : ℝ) / (b₂ : ℝ)) - (a : ℝ) + (b₂ : ℝ)) +
        (b₂ : ℝ) * (Real.exp M - 1) := by linarith [mul_sub_mul_exp_sub_one_le_real_poisson a hb₂ M]
    have hscaled : (a : ℝ) * (-Real.log (1 - ε)) ≤ (-Real.log (1 - ε) / M) *
        (((a : ℝ) * Real.log ((a : ℝ) / (b₂ : ℝ)) - (a : ℝ) + (b₂ : ℝ)) +
          (b₂ : ℝ) * (Real.exp M - 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hcoer hα
      rwa [show (-Real.log (1 - ε) / M) * ((a : ℝ) * M) = (a : ℝ) * (-Real.log (1 - ε)) by
        field_simp [hM.ne']] at hmul
    have hRHS : 0 ≤ (-Real.log (1 - ε) / M * (Real.exp M - 1) + ε) * (b₂ : ℝ) :=
      mul_nonneg (add_nonneg (mul_nonneg hα (sub_nonneg.mpr (Real.one_le_exp hM.le))) hε0)
        b₂.coe_nonneg
    rw [poissonDiv_of_ne_zero a hb₁, poissonDiv_of_ne_zero a hb₂]
    calc ENNReal.ofReal ((a : ℝ) * Real.log ((a : ℝ) / (b₁ : ℝ)) - (a : ℝ) + (b₁ : ℝ))
        ≤ ENNReal.ofReal ((1 + -Real.log (1 - ε) / M) *
            ((a : ℝ) * Real.log ((a : ℝ) / (b₂ : ℝ)) - (a : ℝ) + (b₂ : ℝ)) +
          (-Real.log (1 - ε) / M * (Real.exp M - 1) + ε) * (b₂ : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
      _ = (1 + ENNReal.ofReal (-Real.log (1 - ε) / M)) *
            ENNReal.ofReal ((a : ℝ) * Real.log ((a : ℝ) / (b₂ : ℝ)) - (a : ℝ) + (b₂ : ℝ)) +
          ENNReal.ofReal ((-Real.log (1 - ε) / M * (Real.exp M - 1) + ε) * (b₂ : ℝ)) := by
            rw [ENNReal.ofReal_add (mul_nonneg (by linarith) (real_poisson_nonneg hb₂)) hRHS,
              ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add zero_le_one hα,
              ENNReal.ofReal_one]

end PoissonDiv

/-! ### Primal flux-entropy Lagrangian and its closed convex epigraph -/

section FluxLag

variable {ι R : Type*} [Fintype R]

/-- The **primal flux-entropy Lagrangian** obtained by minimizing the total Poisson divergence
over nonnegative channel fluxes realizing velocity `v`:
$L_{\mathrm{flux}}(q, v) = \inf \{ \sum_{r \in R} \tau(u_r, q_r) : u \in \mathbb{R}_{\ge 0}^R,
\sum_{r \in R} u_r \zeta_r = v \}$. -/
def jumpFluxLagrangian (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v : ι → ℝ) : ℝ≥0∞ :=
  ⨅ (u : R → ℝ≥0) (_ : (∑ r, (u r : ℝ) • ζ r) = v), ∑ r, poissonDiv (u r) (q r)

/-- Definitional expansion of `jumpFluxLagrangian`. -/
theorem jumpFluxLagrangian_def (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v : ι → ℝ) :
    jumpFluxLagrangian ζ q v =
      ⨅ (u : R → ℝ≥0) (_ : (∑ r, (u r : ℝ) • ζ r) = v), ∑ r, poissonDiv (u r) (q r) := by
  rw [jumpFluxLagrangian]

lemma jumpFluxLagrangian_le_of_sum_smul_eq (ζ : R → ι → ℝ) (q u : R → ℝ≥0) {v : ι → ℝ}
    (hu : (∑ r, (u r : ℝ) • ζ r) = v) :
    jumpFluxLagrangian ζ q v ≤ ∑ r, poissonDiv (u r) (q r) :=
  iInf₂_le u hu

private def fluxEpigraph (ζ : R → ι → ℝ) (q : R → ℝ≥0) : Set ((ι → ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ ∃ u : R → ℝ≥0,
    (∑ r, (u r : ℝ) • ζ r) = p.1 ∧ ∑ r, poissonDiv (u r) (q r) ≤ ENNReal.ofReal p.2}

private lemma convex_fluxEpigraph (ζ : R → ι → ℝ) (q : R → ℝ≥0) :
    Convex ℝ (fluxEpigraph ζ q) := by
  rintro ⟨v₁, y₁⟩ ⟨hy₁, u₁, hv₁, hdiv₁⟩ ⟨v₂, y₂⟩ ⟨hy₂, u₂, hv₂, hdiv₂⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  refine ⟨add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂), a' • u₁ + b' • u₂, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hv₁, hv₂]; rfl
  · calc ∑ r, poissonDiv ((a' • u₁ + b' • u₂) r) (q r)
        = ∑ r, poissonDiv (a' * u₁ r + b' * u₂ r) (a' * q r + b' * q r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← add_mul, show a' + b' = 1 from NNReal.coe_injective hab, one_mul]; rfl
      _ ≤ ∑ r, ((a' : ℝ≥0∞) * poissonDiv (u₁ r) (q r) +
            (b' : ℝ≥0∞) * poissonDiv (u₂ r) (q r)) :=
          Finset.sum_le_sum fun r _ ↦ poissonDiv_combo_le a' b' (u₁ r) (u₂ r) (q r) (q r)
      _ = (a' : ℝ≥0∞) * (∑ r, poissonDiv (u₁ r) (q r)) +
            (b' : ℝ≥0∞) * (∑ r, poissonDiv (u₂ r) (q r)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (a' : ℝ≥0∞) * ENNReal.ofReal y₁ + (b' : ℝ≥0∞) * ENNReal.ofReal y₂ := by gcongr
      _ = ENNReal.ofReal (a * y₁ + b * y₂) := by
          have ha' : (a' : ℝ≥0∞) = ENNReal.ofReal a := ENNReal.ofReal_coe_nnreal.symm
          have hb' : (b' : ℝ≥0∞) = ENNReal.ofReal b := ENNReal.ofReal_coe_nnreal.symm
          rw [ha', hb', ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_add (mul_nonneg ha hy₁) (mul_nonneg hb hy₂)]

private lemma isClosed_fluxEpigraph [Finite ι] (ζ : R → ι → ℝ) (q : R → ℝ≥0) :
    IsClosed (fluxEpigraph ζ q) := by
  refine IsSeqClosed.isClosed fun seq p hmem hlim ↦ ?_
  have hy_lim : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hv_lim : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hp2 : 0 ≤ p.2 := ge_of_tendsto' hy_lim fun n ↦ (hmem n).1
  obtain ⟨Y, hY0, hYle⟩ : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ n, (seq n).2 ≤ Y := by
    obtain ⟨B, hB⟩ := hy_lim.isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    obtain ⟨N, hN⟩ := hB
    let M : ℝ := max (max B 0) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n ↦ (seq n).2)
    refine ⟨M, le_trans (le_max_right B 0) (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact le_trans (Finset.le_sup' (fun k ↦ (seq k).2) (Finset.mem_range.mpr hn))
        (le_max_right _ _)
    · exact le_trans (hN n (by omega)) (le_trans (le_max_left B 0) (le_max_left _ _))
  choose u hu_vel hu_div using fun n ↦ (hmem n).2
  let bound : R → ℝ≥0 := fun r ↦
    ⟨Y + (q r : ℝ) * (Real.exp 1 - 1),
      add_nonneg hY0 (mul_nonneg (q r).coe_nonneg (sub_nonneg.mpr (Real.one_le_exp zero_le_one)))⟩
  have hK_compact : IsCompact (Set.univ.pi fun r ↦ Set.Icc (0 : ℝ≥0) (bound r)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hu_mem : ∀ n, u n ∈ Set.univ.pi fun r ↦ Set.Icc (0 : ℝ≥0) (bound r) := fun n r _ ↦ by
    refine ⟨zero_le, ?_⟩
    have hle : poissonDiv (u n r) (q r) ≤ ENNReal.ofReal Y :=
      (Finset.single_le_sum (f := fun s ↦ poissonDiv (u n s) (q s))
        (fun _ _ ↦ zero_le) (Finset.mem_univ r)).trans
        ((hu_div n).trans (ENNReal.ofReal_le_ofReal (hYle n)))
    have hcoer := mul_ofReal_le_poissonDiv_add (u n r) (q r) 1
    rw [ENNReal.ofReal_one, mul_one] at hcoer
    have hbound_enn : ((u n r : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (bound r : ℝ) := by
      calc ((u n r : ℝ≥0) : ℝ≥0∞)
          ≤ ENNReal.ofReal Y + (q r : ℝ≥0∞) * ENNReal.ofReal (Real.exp 1 - 1) :=
            hcoer.trans (by gcongr)
        _ = ENNReal.ofReal (bound r : ℝ) := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (q r).coe_nonneg,
              ← ENNReal.ofReal_add hY0
                (mul_nonneg (q r).coe_nonneg (sub_nonneg.mpr (Real.one_le_exp zero_le_one)))]
            rfl
    rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (bound r).coe_nonneg] at hbound_enn
    exact NNReal.coe_le_coe.mp hbound_enn
  obtain ⟨u₀, _, φ, hφ, hu_lim⟩ := hK_compact.tendsto_subseq hu_mem
  refine ⟨hp2, u₀, ?_, ?_⟩
  · have hcont : Continuous (fun w : R → ℝ≥0 ↦ ∑ r, (w r : ℝ) • ζ r) := by fun_prop
    have h1 := (hcont.tendsto u₀).comp hu_lim
    have hsub : Tendsto (fun n ↦ (seq (φ n)).1) atTop (𝓝 p.1) := hv_lim.comp hφ.tendsto_atTop
    have h2 : Tendsto (fun n ↦ ∑ r, (u (φ n) r : ℝ) • ζ r) atTop (𝓝 p.1) := by
      simpa only [hu_vel] using hsub
    exact tendsto_nhds_unique h1 h2
  · have hlsc : LowerSemicontinuous (fun w : R → ℝ≥0 ↦ ∑ r, poissonDiv (w r) (q r)) :=
      lowerSemicontinuous_finset_sum_ennreal Finset.univ _ fun r _ ↦
        lowerSemicontinuous_poissonDiv.comp
          (Continuous.prodMk (continuous_apply r) continuous_const)
    have hlim_y := (ENNReal.continuous_ofReal.tendsto p.2).comp (hy_lim.comp hφ.tendsto_atTop)
    refine ennreal_le_of_forall_nnreal_lt fun c hc ↦ ?_
    exact ge_of_tendsto hlim_y
      ((hu_lim.eventually (hlsc u₀ c hc)).mono fun n hn ↦ (lt_of_lt_of_le hn (hu_div (φ n))).le)

end FluxLag

/-! ### Jump Hamiltonian, jump Lagrangian, and Fenchel–Rockafellar minimax duality -/

section JumpLag

variable {ι R : Type*} [Fintype ι] [Fintype R]

/-- The **jump-process large-deviation Hamiltonian** associated with finite jump channels
`ζ : R → ι → ℝ` and nonnegative jump rates `q : R → ℝ≥0`:
$H(q, \theta) = \sum_{r \in R} q_r (\exp(\langle \theta, \zeta_r \rangle) - 1)$. -/
def jumpHamiltonian (ζ : R → ι → ℝ) (q : R → ℝ≥0) (θ : ι → ℝ) : ℝ :=
  ∑ r, (q r : ℝ) * (Real.exp (∑ i, θ i * ζ r i) - 1)

/-- The **dual jump-process Lagrangian** (Legendre–Fenchel conjugate of `jumpHamiltonian`):
$L(q, v) = \sup_{\theta \in \mathbb{R}^\iota} (\langle \theta, v \rangle - H(q, \theta))
\in [0, \infty]$. -/
def jumpLagrangian (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v : ι → ℝ) : ℝ≥0∞ :=
  ⨆ θ : ι → ℝ, ENNReal.ofReal (∑ i, θ i * v i - jumpHamiltonian ζ q θ)

/-- Definitional expansion of `jumpHamiltonian`. -/
theorem jumpHamiltonian_def (ζ : R → ι → ℝ) (q : R → ℝ≥0) (θ : ι → ℝ) :
    jumpHamiltonian ζ q θ = ∑ r, (q r : ℝ) * (Real.exp (∑ i, θ i * ζ r i) - 1) := by
  rw [jumpHamiltonian]

/-- Definitional expansion of `jumpLagrangian`. -/
theorem jumpLagrangian_def (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v : ι → ℝ) :
    jumpLagrangian ζ q v =
      ⨆ θ : ι → ℝ, ENNReal.ofReal (∑ i, θ i * v i - jumpHamiltonian ζ q θ) := by
  rw [jumpLagrangian]

@[simp]
lemma jumpHamiltonian_zero (ζ : R → ι → ℝ) (q : R → ℝ≥0) : jumpHamiltonian ζ q 0 = 0 := by
  simp [jumpHamiltonian_def]

@[simp]
lemma jumpHamiltonian_zero_rates (ζ : R → ι → ℝ) (θ : ι → ℝ) : jumpHamiltonian ζ 0 θ = 0 := by
  simp [jumpHamiltonian_def]

lemma jumpHamiltonian_add_rates (ζ : R → ι → ℝ) (q₁ q₂ : R → ℝ≥0) (θ : ι → ℝ) :
    jumpHamiltonian ζ (q₁ + q₂) θ = jumpHamiltonian ζ q₁ θ + jumpHamiltonian ζ q₂ θ := by
  simp only [jumpHamiltonian_def, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

lemma jumpHamiltonian_smul_rates (ζ : R → ι → ℝ) (c : ℝ≥0) (q : R → ℝ≥0) (θ : ι → ℝ) :
    jumpHamiltonian ζ (c • q) θ = (c : ℝ) * jumpHamiltonian ζ q θ := by
  simp only [jumpHamiltonian_def, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_assoc,
    Finset.mul_sum]

/-- Continuity of the jump Hamiltonian in the dual variable `θ`. -/
@[continuity, fun_prop]
theorem continuous_jumpHamiltonian (ζ : R → ι → ℝ) (q : R → ℝ≥0) :
    Continuous (jumpHamiltonian ζ q) := by unfold jumpHamiltonian; fun_prop

/-- Continuity of the jump Hamiltonian in the rate vector `q` for a fixed dual covector `θ`. -/
@[continuity, fun_prop]
theorem continuous_jumpHamiltonian_rates (ζ : R → ι → ℝ) (θ : ι → ℝ) :
    Continuous (fun q : R → ℝ≥0 ↦ jumpHamiltonian ζ q θ) := by unfold jumpHamiltonian; fun_prop

/-- Convexity of the jump Hamiltonian in the dual variable `θ`. -/
theorem convexOn_jumpHamiltonian (ζ : R → ι → ℝ) (q : R → ℝ≥0) :
    ConvexOn ℝ Set.univ (jumpHamiltonian ζ q) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [jumpHamiltonian_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hlin : ∑ i, (a • θ₁ + b • θ₂) i * ζ r i =
      a * (∑ i, θ₁ i * ζ r i) + b * (∑ i, θ₂ i * ζ r i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  have hexp : Real.exp (∑ i, (a • θ₁ + b • θ₂) i * ζ r i) ≤
      a * Real.exp (∑ i, θ₁ i * ζ r i) + b * Real.exp (∑ i, θ₂ i * ζ r i) :=
    hlin ▸ convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  linarith [mul_le_mul_of_nonneg_left (show Real.exp (∑ i, (a • θ₁ + b • θ₂) i * ζ r i) - 1 ≤
    a * (Real.exp (∑ i, θ₁ i * ζ r i) - 1) + b * (Real.exp (∑ i, θ₂ i * ζ r i) - 1) by
      linarith [hab]) (q r).coe_nonneg]

lemma ofReal_sub_jumpHamiltonian_le_jumpLagrangian (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v θ : ι → ℝ) :
    ENNReal.ofReal (∑ i, θ i * v i - jumpHamiltonian ζ q θ) ≤ jumpLagrangian ζ q v :=
  le_iSup (fun t : ι → ℝ ↦ ENNReal.ofReal (∑ i, t i * v i - jumpHamiltonian ζ q t)) θ

/-- **Weak duality**: the Legendre–Fenchel jump Lagrangian is bounded above by the primal
flux-entropy Lagrangian. -/
theorem jumpLagrangian_le_jumpFluxLagrangian (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v : ι → ℝ) :
    jumpLagrangian ζ q v ≤ jumpFluxLagrangian ζ q v := by
  refine iSup_le fun θ ↦ le_iInf₂ fun u hu ↦ ?_
  have hdot : ∑ i, θ i * v i = ∑ r, (u r : ℝ) * (∑ i, θ i * ζ r i) := by
    rw [← hu]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot, jumpHamiltonian_def, ← Finset.sum_sub_distrib]
  exact (ofReal_sum_le_sum_ofReal Finset.univ _).trans
    (Finset.sum_le_sum fun r _ ↦
      ofReal_mul_sub_mul_exp_sub_one_le_poissonDiv (u r) (q r) (∑ i, θ i * ζ r i))

private lemma strongDual_prod_pi_apply [DecidableEq ι] (f : StrongDual ℝ ((ι → ℝ) × ℝ))
    (w : ι → ℝ) (y : ℝ) :
    f (w, y) = (∑ i, f (Pi.single i 1, 0) * w i) + f (0, 1) * y := by
  have hw : w = ∑ i, w i • Pi.single i (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hpair : (w, y) =
      (∑ i, w i • (Pi.single i (1 : ℝ), (0 : ℝ))) + y • ((0 : ι → ℝ), (1 : ℝ)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, ← hw]
  rw [hpair, map_add, map_sum, map_smul, smul_eq_mul, mul_comm y]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma coe_le_jumpLagrangian_of_vertical_sep (ζ : R → ι → ℝ) (q : R → ℝ≥0)
    (v a : ι → ℝ) (t : ℝ≥0) (γ : ℝ)
    (hf_lt : (∑ i, a i * v i) < γ)
    (hf_gt : ∀ p ∈ fluxEpigraph ζ q, γ < ∑ i, a i * p.1 i) :
    (t : ℝ≥0∞) ≤ jumpLagrangian ζ q v := by
  classical
  let η : ι → ℝ := fun i ↦ -a i
  have hη_v : -γ < ∑ i, η i * v i := by simp only [η, neg_mul, Finset.sum_neg_distrib]; linarith
  have hη_zero : 0 < -γ := by
    have h0mem : ((0 : ι → ℝ), (∑ r, (q r : ℝ))) ∈ fluxEpigraph ζ q := by
      refine ⟨Finset.sum_nonneg fun r _ ↦ (q r).coe_nonneg, 0, by simp, ?_⟩
      simp [ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ (q r).coe_nonneg)]
    have hgt := hf_gt _ h0mem
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hgt; linarith
  have hη_pos : 0 < ∑ i, η i * v i := lt_trans hη_zero hη_v
  have hη_chan : ∀ r, q r ≠ 0 → ∑ i, η i * ζ r i ≤ 0 := by
    intro r hqr; by_contra hpos; push Not at hpos
    let s : ℝ := (-γ + 1) / (∑ i, η i * ζ r i)
    have hspos : 0 < s := div_pos (by linarith) hpos
    let sNN : ℝ≥0 := ⟨s, hspos.le⟩
    let u : R → ℝ≥0 := Function.update 0 r sNN
    have hdiv_lt : ∑ k, poissonDiv (u k) (q k) < ⊤ := ENNReal.sum_lt_top.mpr fun k _ ↦ by
      by_cases hkr : k = r
      · subst hkr; exact lt_top_iff_ne_top.mpr (poissonDiv_ne_top_of_ne_zero _ hqr)
      · simp [u, Function.update_of_ne hkr]
    have hmem : (s • ζ r, (∑ k, poissonDiv (u k) (q k)).toReal) ∈ fluxEpigraph ζ q := by
      refine ⟨ENNReal.toReal_nonneg, u, ?_, by rw [ENNReal.ofReal_toReal hdiv_lt.ne]⟩
      rw [Finset.sum_eq_single r]
      · simp only [u, Function.update_self]; rfl
      · intro k _ hkr; simp [u, Function.update_of_ne hkr]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    have hgt := hf_gt _ hmem
    have hsum : ∑ i, a i * (s • ζ r) i = -(s * ∑ i, η i * ζ r i) := by
      simp only [η, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib,
        mul_neg, neg_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, div_mul_cancel₀ _ hpos.ne'] at hgt; linarith
  let lam : ℝ := (t : ℝ) / (∑ i, η i * v i)
  let θ : ι → ℝ := lam • η
  have hH_le : jumpHamiltonian ζ q θ ≤ 0 := by
    rw [jumpHamiltonian_def]
    refine Finset.sum_nonpos fun r _ ↦ ?_
    by_cases hqr : q r = 0
    · simp [hqr]
    · have hdot : ∑ i, θ i * ζ r i ≤ 0 := by
        rw [show ∑ i, θ i * ζ r i = lam * ∑ i, η i * ζ r i by
          simp only [θ, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg t.coe_nonneg hη_pos.le) (hη_chan r hqr)
      exact mul_nonpos_of_nonneg_of_nonpos (q r).coe_nonneg
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hdot))
  have ht_le : (t : ℝ) ≤ ∑ i, θ i * v i - jumpHamiltonian ζ q θ := by
    have hdot : ∑ i, θ i * v i = (t : ℝ) := by
      rw [show ∑ i, θ i * v i = lam * ∑ i, η i * v i by
        simp only [θ, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]]
      exact div_mul_cancel₀ _ hη_pos.ne'
    linarith
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal ht_le).trans
    (ofReal_sub_jumpHamiltonian_le_jumpLagrangian ζ q v θ)

private lemma coe_le_jumpLagrangian_of_nonvertical_sep (ζ : R → ι → ℝ) (q : R → ℝ≥0)
    (v a : ι → ℝ) (t : ℝ≥0) {α γ : ℝ} (hαpos : 0 < α)
    (hf_lt : (∑ i, a i * v i) + α * (t : ℝ) < γ)
    (hf_gt : ∀ p ∈ fluxEpigraph ζ q, γ < (∑ i, a i * p.1 i) + α * p.2) :
    (t : ℝ≥0∞) ≤ jumpLagrangian ζ q v := by
  let θ : ι → ℝ := fun i ↦ -(a i) / α
  let eNN : R → ℝ≥0 := fun r ↦ ⟨Real.exp (∑ i, θ i * ζ r i), (Real.exp_pos _).le⟩
  let u : R → ℝ≥0 := fun r ↦ q r * eNN r
  let y : ℝ := ∑ r, (q r : ℝ) * (Real.exp (∑ i, θ i * ζ r i) * (∑ i, θ i * ζ r i) -
    Real.exp (∑ i, θ i * ζ r i) + 1)
  let w : ι → ℝ := ∑ r, (u r : ℝ) • ζ r
  have hy_term : ∀ r, 0 ≤ (q r : ℝ) * (Real.exp (∑ i, θ i * ζ r i) * (∑ i, θ i * ζ r i) -
      Real.exp (∑ i, θ i * ζ r i) + 1) := fun r ↦ by
    refine mul_nonneg (q r).coe_nonneg ?_
    have := InformationTheory.klFun_nonneg (Real.exp_pos (∑ i, θ i * ζ r i)).le
    rw [InformationTheory.klFun_apply, Real.log_exp] at this; linarith
  have hdiv_le : ∑ r, poissonDiv (u r) (q r) ≤ ENNReal.ofReal y := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ hy_term r)]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hqr : q r = 0
    · have hur : u r = 0 := by simp [u, hqr]
      simp [hur, hqr]
    · rw [poissonDiv_of_ne_zero _ hqr]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hur_coe : (u r : ℝ) = (q r : ℝ) * Real.exp (∑ i, θ i * ζ r i) := NNReal.coe_mul _ _
      rw [hur_coe, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.mpr hqr), Real.log_exp]; ring
  have hgt := hf_gt (w, y) ⟨Finset.sum_nonneg fun r _ ↦ hy_term r, u, rfl, hdiv_le⟩
  have hcancel : ∑ i, θ i * w i - y = jumpHamiltonian ζ q θ := by
    have hdot : ∑ i, θ i * w i =
        ∑ r, (q r : ℝ) * Real.exp (∑ i, θ i * ζ r i) * (∑ i, θ i * ζ r i) := by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hur_coe : (u r : ℝ) = (q r : ℝ) * Real.exp (∑ j, θ j * ζ r j) := NNReal.coe_mul _ _
      rw [hur_coe]; ring
    rw [hdot, jumpHamiltonian_def]; dsimp only [y]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hsum_a : ∀ z : ι → ℝ, ∑ i, a i * z i = -α * ∑ i, θ i * z i := fun z ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [θ]; field_simp [hαpos.ne']
  rw [hsum_a v] at hf_lt; rw [hsum_a w] at hgt
  have ht_lt : (t : ℝ) < ∑ i, θ i * v i - jumpHamiltonian ζ q θ := by
    have hsub : α * ((t : ℝ) - ∑ i, θ i * v i) < α * (y - ∑ i, θ i * w i) := by linarith
    linarith [lt_of_mul_lt_mul_left hsub hαpos.le, hcancel]
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal ht_lt.le).trans
    (ofReal_sub_jumpHamiltonian_le_jumpLagrangian ζ q v θ)

/-- **Fenchel–Rockafellar / Shwartz–Weiss minimax duality**: the Legendre–Fenchel jump Lagrangian
equals the primal flux-entropy infimum for every channel family `ζ`, rate vector `q`, and
velocity `v`. -/
theorem jumpLagrangian_eq_jumpFluxLagrangian (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v : ι → ℝ) :
    jumpLagrangian ζ q v = jumpFluxLagrangian ζ q v := by
  classical
  refine le_antisymm (jumpLagrangian_le_jumpFluxLagrangian ζ q v) ?_
  refine ennreal_le_of_forall_nnreal_lt fun t ht ↦ ?_
  have hnotmem : (v, (t : ℝ)) ∉ fluxEpigraph ζ q := by
    rintro ⟨_, u, hu_vel, hu_div⟩
    have hle : jumpFluxLagrangian ζ q v ≤ (t : ℝ≥0∞) :=
      (jumpFluxLagrangian_le_of_sum_smul_eq ζ q u hu_vel).trans
        (hu_div.trans_eq ENNReal.ofReal_coe_nnreal)
    exact not_lt_of_ge hle ht
  obtain ⟨f, γ, hf_lt, hf_gt⟩ := geometric_hahn_banach_point_closed
    (convex_fluxEpigraph ζ q) (isClosed_fluxEpigraph ζ q) hnotmem
  let a : ι → ℝ := fun i ↦ f (Pi.single i 1, 0)
  let α : ℝ := f (0, 1)
  have hf_form : ∀ w y, f (w, y) = (∑ i, a i * w i) + α * y := strongDual_prod_pi_apply f
  have hα_nonneg : 0 ≤ α := by
    by_contra hneg; push Not at hneg
    let w₀ : ι → ℝ := ∑ r, (q r : ℝ) • ζ r
    let s : ℝ := max 0 ((γ - f (w₀, 0)) / α) + 1
    have hgt := hf_gt (w₀, s) ⟨by positivity, q, rfl, by simp⟩
    have hval : f (w₀, s) = f (w₀, 0) + α * s := by rw [hf_form w₀ s, hf_form w₀ 0]; ring
    have hs' : (γ - f (w₀, 0)) / α < s := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hle : α * s < γ - f (w₀, 0) := by
      have hmul := mul_lt_mul_of_neg_left hs' hneg; rwa [mul_div_cancel₀ _ hneg.ne] at hmul
    linarith
  rcases eq_or_lt_of_le hα_nonneg with hα0 | hαpos
  · exact coe_le_jumpLagrangian_of_vertical_sep ζ q v a t γ
      (by simpa [hf_form, ← hα0] using hf_lt)
      (fun p hp ↦ by simpa [hf_form, ← hα0] using hf_gt p hp)
  · exact coe_le_jumpLagrangian_of_nonvertical_sep ζ q v a t hαpos
      (by simpa [hf_form] using hf_lt) (fun p hp ↦ by simpa [hf_form] using hf_gt p hp)

/-- **Infimum attainment** for the jump Lagrangian: whenever `jumpLagrangian ζ q v ≠ ⊤`, there
exists a nonnegative flux vector `u : R → ℝ≥0` realizing velocity `v` whose total Poisson
divergence equals `jumpLagrangian ζ q v`. -/
theorem exists_eq_jumpLagrangian (ζ : R → ι → ℝ) (q : R → ℝ≥0) {v : ι → ℝ}
    (hfin : jumpLagrangian ζ q v ≠ ⊤) :
    ∃ u : R → ℝ≥0, (∑ r, (u r : ℝ) • ζ r) = v ∧
      ∑ r, poissonDiv (u r) (q r) = jumpLagrangian ζ q v := by
  let y : ℝ := (jumpLagrangian ζ q v).toReal
  have hy_nonneg : 0 ≤ y := ENNReal.toReal_nonneg
  have hmem : (v, y) ∈ fluxEpigraph ζ q := by
    have hseq : ∀ n : ℕ, (v, y + 1 / ((n : ℝ) + 1)) ∈ fluxEpigraph ζ q := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : jumpFluxLagrangian ζ q v < ENNReal.ofReal (y + 1 / ((n : ℝ) + 1)) := by
        rw [← jumpLagrangian_eq_jumpFluxLagrangian, ← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨u, hu⟩ := iInf_lt_iff.mp (jumpFluxLagrangian_def ζ q v ▸ hlt)
      obtain ⟨hu_vel, hu_lt⟩ := iInf_lt_iff.mp hu
      exact ⟨by positivity, u, hu_vel, hu_lt.le⟩
    have hlim : Tendsto (fun n : ℕ ↦ (v, y + 1 / ((n : ℝ) + 1))) atTop (𝓝 (v, y)) :=
      tendsto_const_nhds.prodMk_nhds (by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := y)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    exact (isClosed_fluxEpigraph ζ q).mem_of_tendsto hlim (Filter.Eventually.of_forall hseq)
  obtain ⟨_, u, hu_vel, hu_div⟩ := hmem
  exact ⟨u, hu_vel, le_antisymm (by simpa only [y, ENNReal.ofReal_toReal hfin] using hu_div)
    (jumpLagrangian_eq_jumpFluxLagrangian ζ q v ▸
      jumpFluxLagrangian_le_of_sum_smul_eq ζ q u hu_vel)⟩

/-- **Zero-Lagrangian characterization**: the jump Lagrangian vanishes at velocity `v` if and
only if `v` equals the deterministic drift velocity `∑ r, q r • ζ r`. -/
theorem jumpLagrangian_eq_zero_iff (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v : ι → ℝ) :
    jumpLagrangian ζ q v = 0 ↔ v = ∑ r, (q r : ℝ) • ζ r := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨u, hu_vel, hu_div⟩ := exists_eq_jumpLagrangian ζ q (v := v) (by simp [h0])
    rw [h0, Finset.sum_eq_zero_iff] at hu_div
    rw [← hu_vel, show u = q from funext fun r ↦
      (poissonDiv_eq_zero_iff (u r) (q r)).mp (hu_div r (Finset.mem_univ r))]
  · rw [← le_zero_iff, jumpLagrangian_eq_jumpFluxLagrangian]
    exact (jumpFluxLagrangian_le_of_sum_smul_eq ζ q q hv.symm).trans (by simp)

/-! ### Convexity, lower semicontinuity, coercivity, and rate perturbations -/

/-- Lower semicontinuity of `jumpLagrangian ζ q` in the velocity `v`. -/
theorem lowerSemicontinuous_jumpLagrangian (ζ : R → ι → ℝ) (q : R → ℝ≥0) :
    LowerSemicontinuous (jumpLagrangian ζ q) :=
  lowerSemicontinuous_iSup fun θ ↦
    (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous

/-- **Joint subadditivity** of the jump Lagrangian in `(q, v)`. -/
theorem jumpLagrangian_add_le (ζ : R → ι → ℝ) (q₁ q₂ : R → ℝ≥0) (v₁ v₂ : ι → ℝ) :
    jumpLagrangian ζ (q₁ + q₂) (v₁ + v₂) ≤
      jumpLagrangian ζ q₁ v₁ + jumpLagrangian ζ q₂ v₂ := by
  rw [jumpLagrangian_def]
  refine iSup_le fun θ ↦ ?_
  have hsplit : ∑ i, θ i * (v₁ + v₂) i - jumpHamiltonian ζ (q₁ + q₂) θ =
      (∑ i, θ i * v₁ i - jumpHamiltonian ζ q₁ θ) +
        (∑ i, θ i * v₂ i - jumpHamiltonian ζ q₂ θ) := by
    rw [jumpHamiltonian_add_rates]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  rw [hsplit]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (ofReal_sub_jumpHamiltonian_le_jumpLagrangian ζ q₁ v₁ θ)
    (ofReal_sub_jumpHamiltonian_le_jumpLagrangian ζ q₂ v₂ θ))

/-- **Positive homogeneity** of the jump Lagrangian under simultaneous scaling of rates and
velocity. -/
theorem jumpLagrangian_smul (ζ : R → ι → ℝ) (c : ℝ≥0) (q : R → ℝ≥0) (v : ι → ℝ) :
    jumpLagrangian ζ (c • q) ((c : ℝ) • v) = (c : ℝ≥0∞) * jumpLagrangian ζ q v := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, NNReal.coe_zero, ENNReal.coe_zero, zero_mul]
    exact (jumpLagrangian_eq_zero_iff ζ 0 0).mpr (by simp)
  · rw [jumpLagrangian_def, jumpLagrangian_def, ENNReal.mul_iSup]
    refine iSup_congr fun θ ↦ ?_
    have hval : ∑ i, θ i * ((c : ℝ) • v) i - jumpHamiltonian ζ (c • q) θ =
        (c : ℝ) * (∑ i, θ i * v i - jumpHamiltonian ζ q θ) := by
      rw [jumpHamiltonian_smul_rates]; simp only [Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hval, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Joint convexity** of the jump Lagrangian in `(q, v)`. -/
theorem jumpLagrangian_joint_combo_le (ζ : R → ι → ℝ) (a b : ℝ≥0)
    (q₁ q₂ : R → ℝ≥0) (v₁ v₂ : ι → ℝ) :
    jumpLagrangian ζ (a • q₁ + b • q₂) ((a : ℝ) • v₁ + (b : ℝ) • v₂) ≤
      (a : ℝ≥0∞) * jumpLagrangian ζ q₁ v₁ + (b : ℝ≥0∞) * jumpLagrangian ζ q₂ v₂ :=
  (jumpLagrangian_add_le ζ _ _ _ _).trans_eq (by rw [jumpLagrangian_smul, jumpLagrangian_smul])

/-- **Convexity** of the jump Lagrangian in the velocity `v` for fixed rates `q`. -/
theorem jumpLagrangian_combo_le (ζ : R → ι → ℝ) (q : R → ℝ≥0) {a b : ℝ≥0} (hab : a + b = 1)
    (v₁ v₂ : ι → ℝ) :
    jumpLagrangian ζ q ((a : ℝ) • v₁ + (b : ℝ) • v₂) ≤
      (a : ℝ≥0∞) * jumpLagrangian ζ q v₁ + (b : ℝ≥0∞) * jumpLagrangian ζ q v₂ := by
  have hq : a • q + b • q = q := by rw [← add_smul, hab, one_smul]
  simpa only [hq] using jumpLagrangian_joint_combo_le ζ a b q q v₁ v₂

/-- **Superlinear $\ell^1$-coercivity** of the jump Lagrangian: if every jump vector has
$\ell^1$-norm at most `B`, then for every `M ≥ 0`,
`M * ∑ i, |v i| ≤ jumpLagrangian ζ q v + (∑ r, q r) * (exp (M * B) - 1)`. -/
theorem ofReal_mul_l1Norm_le_jumpLagrangian_add (ζ : R → ι → ℝ) (q : R → ℝ≥0) (v : ι → ℝ)
    {B M : ℝ} (hB : ∀ r, (∑ i, |ζ r i|) ≤ B) (hM : 0 ≤ M) :
    ENNReal.ofReal (M * ∑ i, |v i|) ≤
      jumpLagrangian ζ q v +
        ENNReal.ofReal ((∑ r, (q r : ℝ)) * (Real.exp (M * B) - 1)) := by
  classical
  let θ : ι → ℝ := fun i ↦ if 0 ≤ v i then M else -M
  have hdot : ∑ i, θ i * v i = M * ∑ i, |v i| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [θ]; split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hH_le : jumpHamiltonian ζ q θ ≤ (∑ r, (q r : ℝ)) * (Real.exp (M * B) - 1) := by
    rw [jumpHamiltonian_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (q r).coe_nonneg
    refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
    calc ∑ i, θ i * ζ r i ≤ ∑ i, |θ i * ζ r i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = M * ∑ i, |ζ r i| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, show |θ i| = M by dsimp only [θ]; split_ifs <;> simp [abs_of_nonneg hM]]
      _ ≤ M * B := mul_le_mul_of_nonneg_left (hB r) hM
  calc ENNReal.ofReal (M * ∑ i, |v i|)
      ≤ ENNReal.ofReal ((∑ i, θ i * v i - jumpHamiltonian ζ q θ) +
          (∑ r, (q r : ℝ)) * (Real.exp (M * B) - 1)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (∑ i, θ i * v i - jumpHamiltonian ζ q θ) +
          ENNReal.ofReal ((∑ r, (q r : ℝ)) * (Real.exp (M * B) - 1)) := ENNReal.ofReal_add_le
    _ ≤ jumpLagrangian ζ q v +
          ENNReal.ofReal ((∑ r, (q r : ℝ)) * (Real.exp (M * B) - 1)) := by
        gcongr; exact ofReal_sub_jumpHamiltonian_le_jumpLagrangian ζ q v θ

/-- Increasing all channel rates `q₂ ≤ q₁` increases the jump Lagrangian by at most
`∑ r, (q₁ r - q₂ r)`. -/
theorem jumpLagrangian_le_of_le (ζ : R → ι → ℝ) {q₁ q₂ : R → ℝ≥0} (h : ∀ r, q₂ r ≤ q₁ r)
    (v : ι → ℝ) :
    jumpLagrangian ζ q₁ v ≤
      jumpLagrangian ζ q₂ v + ENNReal.ofReal (∑ r, ((q₁ r : ℝ) - (q₂ r : ℝ))) := by
  rw [jumpLagrangian_eq_jumpFluxLagrangian, jumpLagrangian_eq_jumpFluxLagrangian,
    jumpFluxLagrangian_def, jumpFluxLagrangian_def, ENNReal.iInf_add]
  refine le_iInf fun u ↦ ?_; rw [ENNReal.iInf_add]; refine le_iInf fun hu ↦ ?_
  calc ⨅ (u' : R → ℝ≥0) (_ : (∑ r, (u' r : ℝ) • ζ r) = v), ∑ r, poissonDiv (u' r) (q₁ r)
      ≤ ∑ r, poissonDiv (u r) (q₁ r) := iInf₂_le u hu
    _ ≤ ∑ r, (poissonDiv (u r) (q₂ r) + ENNReal.ofReal ((q₁ r : ℝ) - (q₂ r : ℝ))) :=
        Finset.sum_le_sum fun r _ ↦ poissonDiv_le_of_le (u r) (h r)
    _ = (∑ r, poissonDiv (u r) (q₂ r)) + ENNReal.ofReal (∑ r, ((q₁ r : ℝ) - (q₂ r : ℝ))) := by
        rw [Finset.sum_add_distrib,
          ENNReal.ofReal_sum_of_nonneg fun r _ ↦ sub_nonneg.mpr (NNReal.coe_le_coe.mpr (h r))]

/-- **Multiplicative rate perturbation bound** for the jump Lagrangian: if
`(1 - ε) * q₂ r ≤ q₁ r ≤ (1 + ε) * q₂ r` for every channel `r` with `0 ≤ ε < 1`, then for every
`M > 0`,
`jumpLagrangian ζ q₁ v ≤ (1 + (-log (1 - ε)) / M) * jumpLagrangian ζ q₂ v +
((-log (1 - ε)) / M * (exp M - 1) + ε) * ∑ r, q₂ r`. -/
theorem jumpLagrangian_perturbation_le (ζ : R → ι → ℝ) (q₁ q₂ : R → ℝ≥0) (v : ι → ℝ)
    {ε M : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hM : 0 < M)
    (hlo : ∀ r, (1 - ε) * (q₂ r : ℝ) ≤ (q₁ r : ℝ))
    (hhi : ∀ r, (q₁ r : ℝ) ≤ (1 + ε) * (q₂ r : ℝ)) :
    jumpLagrangian ζ q₁ v ≤
      (1 + ENNReal.ofReal (-Real.log (1 - ε) / M)) * jumpLagrangian ζ q₂ v +
        ENNReal.ofReal ((-Real.log (1 - ε) / M * (Real.exp M - 1) + ε) * ∑ r, (q₂ r : ℝ)) := by
  have hα : 0 ≤ -Real.log (1 - ε) / M :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hε1).le (by linarith))) hM.le
  have hcoeff : 0 ≤ -Real.log (1 - ε) / M * (Real.exp M - 1) + ε :=
    add_nonneg (mul_nonneg hα (sub_nonneg.mpr (Real.one_le_exp hM.le))) hε0
  rw [jumpLagrangian_eq_jumpFluxLagrangian, jumpLagrangian_eq_jumpFluxLagrangian,
    jumpFluxLagrangian_def, jumpFluxLagrangian_def, ENNReal.mul_iInf (by simp), ENNReal.iInf_add]
  refine le_iInf fun u ↦ ?_
  by_cases hu : (∑ r, (u r : ℝ) • ζ r) = v
  · simp only [hu, iInf_pos]
    calc ⨅ (u' : R → ℝ≥0) (_ : (∑ r, (u' r : ℝ) • ζ r) = v), ∑ r, poissonDiv (u' r) (q₁ r)
        ≤ ∑ r, poissonDiv (u r) (q₁ r) := iInf₂_le u hu
      _ ≤ ∑ r, ((1 + ENNReal.ofReal (-Real.log (1 - ε) / M)) * poissonDiv (u r) (q₂ r) +
            ENNReal.ofReal ((-Real.log (1 - ε) / M * (Real.exp M - 1) + ε) * (q₂ r : ℝ))) :=
          Finset.sum_le_sum fun r _ ↦
            poissonDiv_perturbation_le (u r) (q₁ r) (q₂ r) hε0 hε1 hM (hlo r) (hhi r)
      _ = (1 + ENNReal.ofReal (-Real.log (1 - ε) / M)) * (∑ r, poissonDiv (u r) (q₂ r)) +
            ENNReal.ofReal ((-Real.log (1 - ε) / M * (Real.exp M - 1) + ε) * ∑ r, (q₂ r : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ mul_nonneg hcoeff (q₂ r).coe_nonneg),
            ← Finset.mul_sum]
  · simp [hu, ENNReal.mul_top]

/-! ### Closed-form independent-channel evaluation and nontrivial witnesses -/

/-- For independent unit-coordinate channels `ζ r i = δ_{r, i}` on `ι`, the jump Lagrangian
equals the coordinatewise sum of Poisson divergences on the nonnegative orthant and `⊤`
outside it. -/
theorem jumpLagrangian_stdBasis_eq_sum_poissonDiv [DecidableEq ι] (q : ι → ℝ≥0) (v : ι → ℝ) :
    jumpLagrangian (fun r ↦ Pi.single r (1 : ℝ)) q v =
      if ∀ i, 0 ≤ v i then ∑ i, poissonDiv (Real.toNNReal (v i)) (q i) else ⊤ := by
  rw [jumpLagrangian_eq_jumpFluxLagrangian, jumpFluxLagrangian_def]
  have hsum_single : ∀ u : ι → ℝ≥0,
      (∑ r, (u r : ℝ) • Pi.single r (1 : ℝ)) = fun i ↦ (u i : ℝ) := fun u ↦ by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  split_ifs with hv
  · let u₀ : ι → ℝ≥0 := fun i ↦ Real.toNNReal (v i)
    refine le_antisymm
      (iInf₂_le u₀ (by rw [hsum_single]; funext i; exact Real.coe_toNNReal _ (hv i)))
      (le_iInf₂ fun u hu ↦ ?_)
    have heq : u = u₀ := funext fun i ↦ NNReal.coe_injective (by
      simpa only [u₀, Real.coe_toNNReal (v i) (hv i)] using congr_fun (hsum_single u ▸ hu) i)
    rw [heq]
  · rw [eq_top_iff]
    refine le_iInf₂ fun u hu ↦ False.elim (hv fun i ↦ ?_)
    have hi := congr_fun (hsum_single u ▸ hu) i
    rw [← hi]; exact (u i).coe_nonneg

/-- Non-vacuity and separation witness on the nontrivial carrier `Fin 2`: the independent-channel
jump Lagrangian takes zero, strictly positive finite, and infinite values at explicit velocities. -/
private theorem exists_jumpLagrangian_zero_pos_top :
    ∃ (ζ : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ≥0) (v₀ v₁ v₂ : Fin 2 → ℝ),
      jumpLagrangian ζ q v₀ = 0 ∧
      0 < jumpLagrangian ζ q v₁ ∧ jumpLagrangian ζ q v₁ < ⊤ ∧
      jumpLagrangian ζ q v₂ = ⊤ := by
  let ζ : Fin 2 → Fin 2 → ℝ := fun r ↦ Pi.single r (1 : ℝ)
  let q : Fin 2 → ℝ≥0 := fun _ ↦ 1
  have h2 : jumpLagrangian ζ q (fun _ ↦ 2) = ∑ i : Fin 2, poissonDiv (Real.toNNReal 2) (q i) := by
    rw [jumpLagrangian_stdBasis_eq_sum_poissonDiv]
    split_ifs with h
    · rfl
    · exact (h fun _ ↦ by norm_num).elim
  refine ⟨ζ, q, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ -1,
    by rw [jumpLagrangian_stdBasis_eq_sum_poissonDiv]; simp [q], ?_, ?_, ?_⟩
  · rw [h2]
    have hpos : (0 : ℝ≥0∞) < poissonDiv (Real.toNNReal 2) 1 := by
      rw [pos_iff_ne_zero, ne_eq, poissonDiv_eq_zero_iff]
      intro h; have := congr_arg (Subtype.val : ℝ≥0 → ℝ) h; norm_num at this
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun i : Fin 2 ↦ poissonDiv (Real.toNNReal 2) (q i))
      (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin 2)))
  · rw [h2]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦
      lt_top_iff_ne_top.mpr (poissonDiv_ne_top_of_ne_zero _ one_ne_zero)
  · rw [jumpLagrangian_stdBasis_eq_sum_poissonDiv]; split_ifs with h
    · linarith [h 0]
    · rfl

end JumpLag

end PaperLib.ProbabilityTheory
