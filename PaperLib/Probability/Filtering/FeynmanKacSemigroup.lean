module

public import PaperLib.Probability.Filtering.BoltzmannGibbs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Integral

/-!
# Discrete-Time Feynman–Kac Semigroups, Uniform Mixing, and Weak-Sense Error Propagation

Discrete-time Feynman–Kac prediction-updating theory over time-indexed measurable spaces
$(E_t, \mathcal{E}_t)_{t \in \mathbb{N}}$ built on `BoltzmannGibbs`: regular triples, composite
kernels, normalized/unnormalized flows, nonlinear semigroups, composite potentials and Markov
kernels, telescoping decompositions, Del Moral's general and uniform exponential stability bounds,
concrete witnesses on `Bool` and `ℝ`, and backward-propagated test functions.

## Main declarations

- Core operators & flows: `IsRegularFeynmanKac`, `feynmanKacCompKernel`, `feynmanKacStep`,
  `feynmanKacFlow`, `feynmanKacUnnormFlow`, `feynmanKacPredRef`, `feynmanKacSemigroup`,
  `feynmanKacPotentialKernel`, `feynmanKacCompPotentialKernel`, `feynmanKacCompPotential`,
  `feynmanKacMarkovKernel`.
- Semigroup representation & telescoping: `feynmanKacCompKernel_comp`, `feynmanKacSemigroup_comp`,
  `feynmanKacFlow_eq_semigroup`, `measureEval_sub_feynmanKacFlow_eq_sum`,
  `measureEval_sub_feynmanKacFlow_eq_init_add_sum`, `feynmanKacSemigroup_eq_boltzmannGibbs_bind`,
  `measureEval_feynmanKacSemigroup_eq_div`, `measureEval_feynmanKacFlow_eq_unnorm_div`.
- General & uniform stability: `abs_measureEval_feynmanKacSemigroup_sub_le`,
  `probTvDist_feynmanKacSemigroup_le`, `abs_measureEval_feynmanKacStep_sub_le`,
  `probTvDist_feynmanKacStep_le`, `IsUniformMixing`, `HasUniformPotentialRatio`,
  `sum_one_sub_pow_div_le`, `dobrushinCoeff_feynmanKacCompKernel_le`,
  `feynmanKacCompPotential_le_mul`, `sInf_feynmanKacCompPotential_div_supNorm_ge`,
  `supNorm_feynmanKacCompPotential_div_measureEval_le`,
  `oscNorm_feynmanKacCompPotential_div_measureEval_le`, `dobrushinCoeff_feynmanKacMarkovKernel_le`,
  `probTvDist_feynmanKacSemigroup_le_uniform`,
  `abs_measureEval_sub_feynmanKacFlow_le_sum_probTvDist`.
- Witnesses & backward test functions: `exists_regular_uniform_feynmanKac_bool`,
  `exists_not_isRegularFeynmanKac_bool`, `not_isUniformMixing_id_bool`,
  `not_hasUniformPotentialRatio_exp_real`, `feynmanKacBackwardRaw`, `feynmanKacBackwardOsc`,
  `feynmanKacBackwardSup`, `abs_measureEval_feynmanKacSemigroup_sub_le_backwardOsc`,
  `abs_measureEval_feynmanKacSemigroup_sub_le_backwardSup`,
  `abs_measureEval_feynmanKacSemigroup_sub_le_backwardOsc_uniform`,
  `abs_measureEval_sub_feynmanKacFlow_le_sum_backwardOsc_uniform`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace ProbabilityTheory

section Definitions
variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]

/-- Regularity of a discrete-time Feynman–Kac triple $(\eta_0, (M_t), (G_t))$. -/
def IsRegularFeynmanKac (η₀ : Measure (E 0)) (M : ∀ t, Kernel (E t) (E (t + 1)))
    (G : ∀ t, E t → ℝ) : Prop :=
  IsProbabilityMeasure η₀ ∧ (∀ t, IsMarkovKernel (M t)) ∧
    (∀ t, IsBoundedMeasurable (G t)) ∧ (∀ t x, 0 < G t x)
/-- Definitional characterization of `IsRegularFeynmanKac`. -/
lemma isRegularFeynmanKac_iff (η₀ : Measure (E 0)) (M : ∀ t, Kernel (E t) (E (t + 1)))
    (G : ∀ t, E t → ℝ) :
    IsRegularFeynmanKac η₀ M G ↔ IsProbabilityMeasure η₀ ∧ (∀ t, IsMarkovKernel (M t)) ∧
      (∀ t, IsBoundedMeasurable (G t)) ∧ (∀ t x, 0 < G t x) := Iff.rfl
/-- Composite transition kernel $M_{i,t}$ from $E_i$ to $E_t$ ($0$ for $t < i$). -/
noncomputable def feynmanKacCompKernel (M : ∀ t, Kernel (E t) (E (t + 1))) (i : ℕ) :
    ∀ t, Kernel (E i) (E t)
  | 0 => if h : i = 0 then h ▸ Kernel.id else 0
  | t + 1 => if h : i = t + 1 then h ▸ Kernel.id
      else if i ≤ t then M t ∘ₖ feynmanKacCompKernel M i t else 0
/-- Identity evaluation $M_{i,i} = \mathrm{id}$. -/
@[simp] lemma feynmanKacCompKernel_self (M : ∀ t, Kernel (E t) (E (t + 1))) (i : ℕ) :
    feynmanKacCompKernel M i i = Kernel.id := by cases i <;> simp [feynmanKacCompKernel]
/-- Right-step recursion $M_{i,t+1} = M_t \circ_k M_{i,t}$ for $i \le t$. -/
lemma feynmanKacCompKernel_succ_of_le (M : ∀ t, Kernel (E t) (E (t + 1))) {i t : ℕ} (h : i ≤ t) :
    feynmanKacCompKernel M i (t + 1) = M t ∘ₖ feynmanKacCompKernel M i t := by
  simp [feynmanKacCompKernel, Nat.ne_of_lt (Nat.lt_succ_of_le h), h]
/-- Zero convention $M_{i,t} = 0$ for $t < i$. -/
lemma feynmanKacCompKernel_of_lt (M : ∀ t, Kernel (E t) (E (t + 1))) {i t : ℕ} (h : t < i) :
    feynmanKacCompKernel M i t = 0 := by
  cases t <;> simp [feynmanKacCompKernel, Nat.ne_of_gt h]; omega
/-- One-step evaluation $M_{i,i+1} = M_i$. -/
@[simp] lemma feynmanKacCompKernel_succ_self (M : ∀ t, Kernel (E t) (E (t + 1))) (i : ℕ) :
    feynmanKacCompKernel M i (i + 1) = M i := by
  rw [feynmanKacCompKernel_succ_of_le M le_rfl, feynmanKacCompKernel_self, Kernel.comp_id]
/-- One-step Feynman–Kac operator $\Phi_{t+1}(\eta) = M_t \circ_m \Psi_{G_t}(\eta)$. -/
noncomputable def feynmanKacStep {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) (G : X → ℝ) (η : Measure X) : Measure Y := M ∘ₘ boltzmannGibbs G η
/-- Definitional unfolding of `feynmanKacStep`. -/
lemma feynmanKacStep_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) (G : X → ℝ) (η : Measure X) :
    feynmanKacStep M G η = M ∘ₘ boltzmannGibbs G η := rfl

section Flows
variable (η₀ : Measure (E 0)) (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
/-- Normalized discrete-time Feynman–Kac prediction flow $(\eta_t)_{t \ge 0}$. -/
noncomputable def feynmanKacFlow : ∀ t, Measure (E t)
  | 0 => η₀
  | t + 1 => feynmanKacStep (M t) (G t) (feynmanKacFlow t)
/-- Initial value $\eta_0$ of `feynmanKacFlow`. -/
@[simp] lemma feynmanKacFlow_zero : feynmanKacFlow η₀ M G 0 = η₀ := rfl
/-- Step recursion $\eta_{t+1} = \Phi_{t+1}(\eta_t)$ of `feynmanKacFlow`. -/
@[simp] lemma feynmanKacFlow_succ (t : ℕ) :
    feynmanKacFlow η₀ M G (t + 1) = feynmanKacStep (M t) (G t) (feynmanKacFlow η₀ M G t) := rfl
/-- Unnormalized discrete-time Feynman–Kac prediction flow $(\gamma_t)_{t \ge 0}$. -/
noncomputable def feynmanKacUnnormFlow : ∀ t, Measure (E t)
  | 0 => η₀
  | t + 1 => M t ∘ₘ (feynmanKacUnnormFlow t).withDensity (fun x ↦ ENNReal.ofReal (G t x))
/-- Initial value $\gamma_0 = \eta_0$ of `feynmanKacUnnormFlow`. -/
@[simp] lemma feynmanKacUnnormFlow_zero : feynmanKacUnnormFlow η₀ M G 0 = η₀ := rfl
/-- Step recursion for `feynmanKacUnnormFlow`. -/
@[simp] lemma feynmanKacUnnormFlow_succ (t : ℕ) :
    feynmanKacUnnormFlow η₀ M G (t + 1) =
      M t ∘ₘ (feynmanKacUnnormFlow η₀ M G t).withDensity (fun x ↦ ENNReal.ofReal (G t x)) := rfl
/-- One-step predicted reference sequence $\widehat{\eta}^N_0 = \eta_0$,
$\widehat{\eta}^N_{k+1} = \Phi_{k+1}(\eta^N_k)$. -/
noncomputable def feynmanKacPredRef (ηN : ∀ t, Measure (E t)) : ∀ i, Measure (E i)
  | 0 => η₀
  | k + 1 => feynmanKacStep (M k) (G k) (ηN k)
/-- Initial value $\widehat{\eta}^N_0 = \eta_0$ of `feynmanKacPredRef`. -/
@[simp] lemma feynmanKacPredRef_zero (ηN : ∀ t, Measure (E t)) :
    feynmanKacPredRef η₀ M G ηN 0 = η₀ := rfl
/-- Step formula $\widehat{\eta}^N_{k+1} = \Phi_{k+1}(\eta^N_k)$ of `feynmanKacPredRef`. -/
@[simp] lemma feynmanKacPredRef_succ (ηN : ∀ t, Measure (E t)) (k : ℕ) :
    feynmanKacPredRef η₀ M G ηN (k + 1) = feynmanKacStep (M k) (G k) (ηN k) := rfl
end Flows

section SemigroupDefs
variable (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
/-- Nonlinear Feynman–Kac semigroup $\Phi_{i,t}$ ($0$ for $t < i$). -/
noncomputable def feynmanKacSemigroup (i : ℕ) : ∀ t, Measure (E i) → Measure (E t)
  | 0, η => if h : i = 0 then h ▸ η else 0
  | t + 1, η => if h : i = t + 1 then h ▸ η
      else if i ≤ t then feynmanKacStep (M t) (G t) (feynmanKacSemigroup i t η) else 0
/-- Identity evaluation $\Phi_{i,i}(\eta) = \eta$. -/
@[simp] lemma feynmanKacSemigroup_self (i : ℕ) (η : Measure (E i)) :
    feynmanKacSemigroup M G i i η = η := by cases i <;> simp [feynmanKacSemigroup]
/-- Step recursion $\Phi_{i,t+1}(\eta) = \Phi_{t+1}(\Phi_{i,t}(\eta))$ for $i \le t$. -/
lemma feynmanKacSemigroup_succ_of_le {i t : ℕ} (h : i ≤ t) (η : Measure (E i)) :
    feynmanKacSemigroup M G i (t + 1) η =
      feynmanKacStep (M t) (G t) (feynmanKacSemigroup M G i t η) := by
  simp [feynmanKacSemigroup, Nat.ne_of_lt (Nat.lt_succ_of_le h), h]
/-- Zero convention $\Phi_{i,t}(\eta) = 0$ for $t < i$. -/
lemma feynmanKacSemigroup_of_lt {i t : ℕ} (h : t < i) (η : Measure (E i)) :
    feynmanKacSemigroup M G i t η = 0 := by
  cases t <;> simp [feynmanKacSemigroup, Nat.ne_of_gt h]; omega
/-- One-step evaluation $\Phi_{i,i+1}(\eta) = \Phi_{i+1}(\eta)$. -/
@[simp] lemma feynmanKacSemigroup_succ_self (i : ℕ) (η : Measure (E i)) :
    feynmanKacSemigroup M G i (i + 1) η = feynmanKacStep (M i) (G i) η := by
  rw [feynmanKacSemigroup_succ_of_le M G le_rfl, feynmanKacSemigroup_self]
/-- Unnormalized potential-weighted kernel $Q_t(x, \cdot) = G_t^+(x) M_t(x, \cdot)$ ($0$ if not
measurable). -/
noncomputable def feynmanKacPotentialKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) (G : X → ℝ) : Kernel X Y :=
  @dite _ (Measurable G) (Classical.dec _)
    (fun hG ↦ ⟨fun x ↦ ENNReal.ofReal (G x) • M x, Measure.measurable_of_measurable_coe _
      fun s hs ↦ by
        have hm : Measurable (fun x ↦ ENNReal.ofReal (G x) * M x s) :=
          hG.ennreal_ofReal.mul (M.measurable_coe hs)
        simpa only [smul_apply, smul_eq_mul] using hm⟩) (fun _ ↦ 0)
/-- Evaluation of `feynmanKacPotentialKernel` when $G$ is measurable. -/
lemma feynmanKacPotentialKernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) {G : X → ℝ} (hG : Measurable G) (x : X) :
    feynmanKacPotentialKernel M G x = ENNReal.ofReal (G x) • M x := by
  rw [feynmanKacPotentialKernel, dite_eq_left hG]; rfl
/-- Junk-value fallback of `feynmanKacPotentialKernel` when $G$ is not measurable. -/
lemma feynmanKacPotentialKernel_of_not_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (M : Kernel X Y) {G : X → ℝ} (hG : ¬ Measurable G) :
    feynmanKacPotentialKernel M G = 0 := by rw [feynmanKacPotentialKernel, dite_eq_right hG]
/-- Composite unnormalized Feynman–Kac kernel $Q_{i,t}$ generated by $(Q_t)_{t \ge 0}$. -/
noncomputable def feynmanKacCompPotentialKernel (i t : ℕ) : Kernel (E i) (E t) :=
  feynmanKacCompKernel (fun k ↦ feynmanKacPotentialKernel (M k) (G k)) i t
/-- Definitional unfolding of `feynmanKacCompPotentialKernel`. -/
lemma feynmanKacCompPotentialKernel_def (i t : ℕ) :
    feynmanKacCompPotentialKernel M G i t =
      feynmanKacCompKernel (fun k ↦ feynmanKacPotentialKernel (M k) (G k)) i t := rfl
/-- Composite potential $G_{i,t}(x) = Q_{i,t}(x, E_t)$. -/
noncomputable def feynmanKacCompPotential (i t : ℕ) (x : E i) : ℝ :=
  (feynmanKacCompPotentialKernel M G i t x).real Set.univ
/-- Definitional unfolding of `feynmanKacCompPotential`. -/
lemma feynmanKacCompPotential_def (i t : ℕ) (x : E i) :
    feynmanKacCompPotential M G i t x =
      (feynmanKacCompPotentialKernel M G i t x).real Set.univ := rfl
/-- Normalized Markov kernel $P_{i,t}(x, \cdot) = Q_{i,t}(x, E_t)^{-1} Q_{i,t}(x, \cdot)$
when $0 < Q_{i,t}(x, E_t) < \infty$, and $0$ otherwise. -/
noncomputable def feynmanKacMarkovKernel (i t : ℕ) : Kernel (E i) (E t) where
  toFun x :=
    let Z := feynmanKacCompPotentialKernel M G i t x Set.univ
    if 0 < Z ∧ Z < ⊤ then Z⁻¹ • feynmanKacCompPotentialKernel M G i t x else 0
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    let Q := feynmanKacCompPotentialKernel M G i t
    have hZ : Measurable fun x ↦ Q x Set.univ := Q.measurable_coe MeasurableSet.univ
    have hf : (fun x ↦ (if 0 < Q x Set.univ ∧ Q x Set.univ < ⊤ then
        (Q x Set.univ)⁻¹ • Q x else 0) s) =
        fun x ↦ if 0 < Q x Set.univ ∧ Q x Set.univ < ⊤ then (Q x Set.univ)⁻¹ * Q x s else 0 :=
      funext fun x ↦ by split_ifs <;> simp
    rw [hf]
    exact Measurable.ite ((measurableSet_lt measurable_const hZ).inter
      (measurableSet_lt hZ measurable_const)) (hZ.inv.mul (Q.measurable_coe hs)) measurable_const
/-- Evaluation of `feynmanKacMarkovKernel` when $0 < Q_{i,t}(x, E_t) < \infty$. -/
lemma feynmanKacMarkovKernel_apply_of_pos_lt_top {i t : ℕ} {x : E i}
    (hpos : 0 < feynmanKacCompPotentialKernel M G i t x Set.univ)
    (htop : feynmanKacCompPotentialKernel M G i t x Set.univ < ⊤) :
    feynmanKacMarkovKernel M G i t x =
      (feynmanKacCompPotentialKernel M G i t x Set.univ)⁻¹ •
        feynmanKacCompPotentialKernel M G i t x := ite_eq_left ⟨hpos, htop⟩
end SemigroupDefs
end Definitions

section SemigroupRepresentation
variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]
variable {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}

/-- Semigroup composition law $M_{j,t} \circ_k M_{i,j} = M_{i,t}$ for $i \le j \le t$. -/
theorem feynmanKacCompKernel_comp (M : ∀ t, Kernel (E t) (E (t + 1))) {i j t : ℕ}
    (hij : i ≤ j) (hjt : j ≤ t) :
    feynmanKacCompKernel M j t ∘ₖ feynmanKacCompKernel M i j = feynmanKacCompKernel M i t := by
  induction t, hjt using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    rw [feynmanKacCompKernel_succ_of_le M hjk,
      feynmanKacCompKernel_succ_of_le M (hij.trans hjk), Kernel.comp_assoc, ih]
/-- Left-step factoring $M_{i,t} = M_{i+1,t} \circ_k M_i$ for $i < t$. -/
lemma feynmanKacCompKernel_eq_comp_left (M : ∀ t, Kernel (E t) (E (t + 1))) {i t : ℕ} (h : i < t) :
    feynmanKacCompKernel M i t = feynmanKacCompKernel M (i + 1) t ∘ₖ M i := by
  simpa only [feynmanKacCompKernel_succ_self] using
    (feynmanKacCompKernel_comp M (Nat.le_succ i) h).symm
/-- Composite of Markov transition kernels is Markov for $i \le t$. -/
lemma isMarkovKernel_feynmanKacCompKernel (hM : ∀ t, IsMarkovKernel (M t)) {i t : ℕ} (hit : i ≤ t) :
    IsMarkovKernel (feynmanKacCompKernel M i t) := by
  induction t, hit using Nat.le_induction with
  | base => rw [feynmanKacCompKernel_self]; infer_instance
  | succ k hik ih => rw [feynmanKacCompKernel_succ_of_le M hik]; have := hM k; infer_instance
/-- Semigroup law $\Phi_{j,t}(\Phi_{i,j}(\eta)) = \Phi_{i,t}(\eta)$ for $i \le j \le t$. -/
theorem feynmanKacSemigroup_comp (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    {i j t : ℕ} (hij : i ≤ j) (hjt : j ≤ t) (η : Measure (E i)) :
    feynmanKacSemigroup M G j t (feynmanKacSemigroup M G i j η) =
      feynmanKacSemigroup M G i t η := by
  induction t, hjt using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    rw [feynmanKacSemigroup_succ_of_le M G hjk,
      feynmanKacSemigroup_succ_of_le M G (hij.trans hjk), ih]
/-- Flow semigroup representation $\eta_t = \Phi_{i,t}(\eta_i)$ for $i \le t$. -/
theorem feynmanKacFlow_eq_semigroup (η₀ : Measure (E 0)) (M : ∀ t, Kernel (E t) (E (t + 1)))
    (G : ∀ t, E t → ℝ) {i t : ℕ} (hit : i ≤ t) :
    feynmanKacFlow η₀ M G t = feynmanKacSemigroup M G i t (feynmanKacFlow η₀ M G i) := by
  induction t, hit using Nat.le_induction with
  | base => simp
  | succ k hik ih => rw [feynmanKacFlow_succ, feynmanKacSemigroup_succ_of_le M G hik, ih]
/-- Exact telescoping error decomposition of a Feynman–Kac flow against $(\eta^N_s)_{s \ge 0}$. -/
theorem measureEval_sub_feynmanKacFlow_eq_sum (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ) (ηN : ∀ s, Measure (E s)) (t : ℕ)
    (h : E t → ℝ) :
    measureEval (ηN t) h - measureEval (feynmanKacFlow η₀ M G t) h =
      ∑ i ∈ Finset.range (t + 1),
        (measureEval (feynmanKacSemigroup M G i t (ηN i)) h -
          measureEval (feynmanKacSemigroup M G i t (feynmanKacPredRef η₀ M G ηN i)) h) := by
  let a : ℕ → ℝ := fun i ↦ measureEval (feynmanKacSemigroup M G i t (ηN i)) h
  have hsp : ∑ i ∈ Finset.range (t + 1), (a i -
        measureEval (feynmanKacSemigroup M G i t (feynmanKacPredRef η₀ M G ηN i)) h) =
      (a 0 - measureEval (feynmanKacSemigroup M G 0 t η₀) h) +
        ∑ k ∈ Finset.range t, (a (k + 1) - a k) := by
    rw [Finset.sum_range_succ']
    simp only [feynmanKacPredRef_zero, feynmanKacPredRef_succ, add_comm]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hc := feynmanKacSemigroup_comp M G (Nat.le_succ k) (Finset.mem_range.mp hk) (ηN k)
    rw [feynmanKacSemigroup_succ_self] at hc; rw [hc]
  rw [hsp, Finset.sum_range_sub a t, show a t = measureEval (ηN t) h by simp [a],
    feynmanKacFlow_eq_semigroup η₀ M G (Nat.zero_le t), feynmanKacFlow_zero]; ring
/-- Split telescoping error decomposition isolating $i = 0$ from $k = 0, \dots, t - 1$. -/
theorem measureEval_sub_feynmanKacFlow_eq_init_add_sum (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ) (ηN : ∀ s, Measure (E s)) (t : ℕ)
    (h : E t → ℝ) :
    measureEval (ηN t) h - measureEval (feynmanKacFlow η₀ M G t) h =
      (measureEval (feynmanKacSemigroup M G 0 t (ηN 0)) h -
        measureEval (feynmanKacSemigroup M G 0 t η₀) h) +
      ∑ k ∈ Finset.range t, (measureEval (feynmanKacSemigroup M G (k + 1) t (ηN (k + 1))) h -
        measureEval (feynmanKacSemigroup M G (k + 1) t (feynmanKacStep (M k) (G k) (ηN k))) h) := by
  rw [measureEval_sub_feynmanKacFlow_eq_sum η₀ M G ηN t h, Finset.sum_range_succ']
  simp only [feynmanKacPredRef_zero, feynmanKacPredRef_succ, add_comm]

private lemma feynmanKacCompPotentialKernel_succ_of_le {i t : ℕ} (h : i ≤ t) :
    feynmanKacCompPotentialKernel M G i (t + 1) =
      feynmanKacPotentialKernel (M t) (G t) ∘ₖ feynmanKacCompPotentialKernel M G i t :=
  feynmanKacCompKernel_succ_of_le _ h
private lemma feynmanKacCompPotentialKernel_comp {i j t : ℕ} (hij : i ≤ j) (hjt : j ≤ t) :
    feynmanKacCompPotentialKernel M G j t ∘ₖ feynmanKacCompPotentialKernel M G i j =
      feynmanKacCompPotentialKernel M G i t := feynmanKacCompKernel_comp _ hij hjt
private lemma measureEval_pos_of_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : IsBoundedMeasurable g) (hpos : ∀ x, 0 < g x) :
    0 < measureEval μ g := by
  rw [measureEval_apply]
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hg.integrable_finite).mpr ?_
  rw [show Function.support g = Set.univ from Set.eq_univ_of_forall fun x ↦ (hpos x).ne',
    measure_univ]; exact zero_lt_one

private lemma feynmanKacCompPotentialKernel_univ_pos_and_le (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) :
    (∀ x, 0 < feynmanKacCompPotentialKernel M G i t x Set.univ) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, feynmanKacCompPotentialKernel M G i t x Set.univ ≤ ENNReal.ofReal C := by
  induction t, hit using Nat.le_induction with
  | base => exact ⟨fun _ ↦ by simp [feynmanKacCompPotentialKernel_def], 1, zero_le_one,
      fun _ ↦ by simp [feynmanKacCompPotentialKernel_def]⟩
  | succ k hik ih =>
    rcases ih with ⟨hp, C, hC, hl⟩; have := hreg.2.1 k; rcases (hreg.2.2.1 k).2 with ⟨B, hB⟩
    have hQ : ∀ x, feynmanKacCompPotentialKernel M G i (k + 1) x Set.univ =
        ∫⁻ y, ENNReal.ofReal (G k y) ∂(feynmanKacCompPotentialKernel M G i k x) := fun x ↦ by
      rw [feynmanKacCompPotentialKernel_succ_of_le hik, Kernel.comp_apply' _ _ _ MeasurableSet.univ]
      exact lintegral_congr fun y ↦ by
        simp [feynmanKacPotentialKernel_apply (M k) (hreg.2.2.1 k).1 y]
    refine ⟨fun x ↦ ?_, max B 0 * C, mul_nonneg (le_max_right B 0) hC, fun x ↦ ?_⟩
    · rw [hQ x]; exact pos_iff_ne_zero.mpr fun hz ↦ (hp x).ne' <| measure_mono_null
        (fun y _ ↦ (ENNReal.ofReal_pos.mpr (hreg.2.2.2 k y)).ne')
        ((lintegral_eq_zero_iff (hreg.2.2.1 k).1.ennreal_ofReal).mp hz)
    · rw [hQ x, ENNReal.ofReal_mul (le_max_right B 0)]
      exact (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal
          (((le_abs_self _).trans (hB y)).trans (le_max_left B 0))).trans
        ((MeasureTheory.lintegral_const _).trans_le (mul_le_mul_right (hl x) _))

/-- Positivity and finiteness of total mass $Q_{i,t}(x, E_t)$ under `IsRegularFeynmanKac`. -/
lemma feynmanKacCompPotentialKernel_univ_pos_lt_top (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (x : E i) :
    0 < feynmanKacCompPotentialKernel M G i t x Set.univ ∧
      feynmanKacCompPotentialKernel M G i t x Set.univ < ⊤ :=
  have ⟨hp, _, _, hl⟩ := feynmanKacCompPotentialKernel_univ_pos_and_le hreg hit
  ⟨hp x, (hl x).trans_lt ENNReal.ofReal_lt_top⟩
/-- Under `IsRegularFeynmanKac`, $G_{i,t}$ is bounded measurable for $i \le t$. -/
theorem isBoundedMeasurable_feynmanKacCompPotential (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) : IsBoundedMeasurable (feynmanKacCompPotential M G i t) := by
  rcases feynmanKacCompPotentialKernel_univ_pos_and_le hreg hit with ⟨_, C, hC, hl⟩
  refine ⟨((feynmanKacCompPotentialKernel M G i t).measurable_coe
    MeasurableSet.univ).ennreal_toReal, C, fun x ↦ ?_⟩
  rw [feynmanKacCompPotential_def, abs_of_nonneg measureReal_nonneg, Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hl x)).trans_eq (ENNReal.toReal_ofReal hC)
/-- Under `IsRegularFeynmanKac`, $G_{i,t}(x) > 0$ everywhere for $i \le t$. -/
theorem feynmanKacCompPotential_pos (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ} (hit : i ≤ t)
    (x : E i) : 0 < feynmanKacCompPotential M G i t x :=
  have ⟨hp, ht⟩ := feynmanKacCompPotentialKernel_univ_pos_lt_top hreg hit x
  ENNReal.toReal_pos hp.ne' ht.ne
/-- Conversion `ENNReal.ofReal (G_{i,t} x) = Q_{i,t}(x, E_t)` under `IsRegularFeynmanKac`. -/
lemma ofReal_feynmanKacCompPotential (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ} (hit : i ≤ t)
    (x : E i) : ENNReal.ofReal (feynmanKacCompPotential M G i t x) =
      feynmanKacCompPotentialKernel M G i t x Set.univ :=
  ENNReal.ofReal_toReal (feynmanKacCompPotentialKernel_univ_pos_lt_top hreg hit x).2.ne
/-- Under `IsRegularFeynmanKac`, $P_{i,t}$ is a Markov kernel for $i \le t$. -/
theorem isMarkovKernel_feynmanKacMarkovKernel (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ}
    (hit : i ≤ t) : IsMarkovKernel (feynmanKacMarkovKernel M G i t) := ⟨fun x ↦ ⟨by
  rcases feynmanKacCompPotentialKernel_univ_pos_lt_top hreg hit x with ⟨hp, ht⟩
  rw [feynmanKacMarkovKernel_apply_of_pos_lt_top M G hp ht, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hp.ne' ht.ne]⟩⟩
/-- Factorization $Q_{i,t}(x, \cdot) = G_{i,t}(x) \cdot P_{i,t}(x, \cdot)$ for $i \le t$. -/
theorem feynmanKacCompPotentialKernel_eq_smul_markovKernel (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (x : E i) :
    feynmanKacCompPotentialKernel M G i t x =
      ENNReal.ofReal (feynmanKacCompPotential M G i t x) • feynmanKacMarkovKernel M G i t x := by
  rcases feynmanKacCompPotentialKernel_univ_pos_lt_top hreg hit x with ⟨hp, ht⟩
  rw [ofReal_feynmanKacCompPotential hreg hit x, feynmanKacMarkovKernel_apply_of_pos_lt_top M G
    hp ht, smul_smul, ENNReal.mul_inv_cancel hp.ne' ht.ne, one_smul]
/-- One-step specialization $G_{t, t+1} = G_t$. -/
theorem feynmanKacCompPotential_succ (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) :
    feynmanKacCompPotential M G t (t + 1) = G t := by
  have := hreg.2.1 t; ext x
  simp [feynmanKacCompPotential_def, feynmanKacCompPotentialKernel_def,
    feynmanKacPotentialKernel_apply (M t) (hreg.2.2.1 t).1 x, Measure.real,
    ENNReal.toReal_ofReal (hreg.2.2.2 t x).le]
/-- One-step specialization $P_{t, t+1} = M_t$. -/
theorem feynmanKacMarkovKernel_succ (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) :
    feynmanKacMarkovKernel M G t (t + 1) = M t := by
  have := hreg.2.1 t; ext x s hs
  rcases feynmanKacCompPotentialKernel_univ_pos_lt_top hreg (Nat.le_succ t) x with ⟨hp, ht⟩
  simp [feynmanKacMarkovKernel_apply_of_pos_lt_top M G hp ht, feynmanKacCompPotentialKernel_def,
    feynmanKacPotentialKernel_apply (M t) (hreg.2.2.1 t).1 x, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hreg.2.2.2 t x)).ne' ENNReal.ofReal_ne_top]
/-- Under `IsRegularFeynmanKac`, $\eta(G_{i,t}) > 0$ for every probability measure $\eta$. -/
theorem measureEval_feynmanKacCompPotential_pos (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ}
    (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] :
    0 < measureEval η (feynmanKacCompPotential M G i t) :=
  measureEval_pos_of_pos (isBoundedMeasurable_feynmanKacCompPotential hreg hit)
    (feynmanKacCompPotential_pos hreg hit)

private lemma isProbabilityMeasure_boltzmannGibbs_comp (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (boltzmannGibbs (feynmanKacCompPotential M G i t) η) :=
  isProbabilityMeasure_boltzmannGibbs (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le)
    (isBoundedMeasurable_feynmanKacCompPotential hreg hit).integrable_finite
    (measureEval_feynmanKacCompPotential_pos hreg hit η)
private lemma feynmanKacPotentialKernel_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) {G : X → ℝ} (hG : Measurable G) (μ : Measure X) :
    M ∘ₘ μ.withDensity (fun x ↦ ENNReal.ofReal (G x)) = feynmanKacPotentialKernel M G ∘ₘ μ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ hG.ennreal_ofReal (M.measurable_coe hs)]
  exact lintegral_congr fun y ↦ by simp [feynmanKacPotentialKernel_apply M hG y]
private lemma feynmanKacCompPotentialKernel_bind_eq (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] :
    feynmanKacCompPotentialKernel M G i t ∘ₘ η =
      ENNReal.ofReal (measureEval η (feynmanKacCompPotential M G i t)) •
        (feynmanKacMarkovKernel M G i t ∘ₘ boltzmannGibbs (feynmanKacCompPotential M G i t) η) := by
  have hηG := measureEval_feynmanKacCompPotential_pos hreg hit η; ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), smul_apply, smul_eq_mul,
    Measure.bind_apply hs (Kernel.aemeasurable _), boltzmannGibbs_of_pos hηG,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hηG).ne' ENNReal.ofReal_ne_top, one_mul,
    lintegral_withDensity_eq_lintegral_mul _
      (isBoundedMeasurable_feynmanKacCompPotential hreg hit).1.ennreal_ofReal
      ((feynmanKacMarkovKernel M G i t).measurable_coe hs)]
  exact lintegral_congr fun x ↦ by
    simp [feynmanKacCompPotentialKernel_eq_smul_markovKernel hreg hit x]
private lemma feynmanKacSemigroup_eq_inv_smul (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ}
    (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] :
    ∃ Z : ℝ≥0∞, 0 < Z ∧ Z < ⊤ ∧
      feynmanKacSemigroup M G i t η = Z⁻¹ • (feynmanKacCompPotentialKernel M G i t ∘ₘ η) ∧
      IsProbabilityMeasure (feynmanKacSemigroup M G i t η) := by
  induction t, hit using Nat.le_induction with
  | base => exact ⟨1, zero_lt_one, ENNReal.one_lt_top, by simp [feynmanKacCompPotentialKernel_def],
      by simpa only [feynmanKacSemigroup_self] using ‹IsProbabilityMeasure η›⟩
  | succ k hik ih =>
    rcases ih with ⟨Z, hZ₀, hZt, hΦ, hΦp⟩; have := hreg.2.1 k
    have hG := hreg.2.2.1 k; have hGp := hreg.2.2.2 k
    have hΦG := measureEval_pos_of_pos (μ := feynmanKacSemigroup M G i k η) hG hGp
    have : IsProbabilityMeasure (boltzmannGibbs (G k) (feynmanKacSemigroup M G i k η)) :=
      isProbabilityMeasure_boltzmannGibbs (fun y ↦ (hGp y).le) hG.integrable_finite hΦG
    refine ⟨ENNReal.ofReal (measureEval (feynmanKacSemigroup M G i k η) (G k)) * Z,
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hΦG).ne' hZ₀.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZt, ?_,
      by rw [feynmanKacSemigroup_succ_of_le M G hik, feynmanKacStep_def]; infer_instance⟩
    rw [feynmanKacSemigroup_succ_of_le M G hik, feynmanKacStep_def, boltzmannGibbs_of_pos hΦG,
      feynmanKacCompPotentialKernel_succ_of_le hik, ← Measure.comp_assoc,
      ← feynmanKacPotentialKernel_bind (M k) hG.1,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hΦG).ne') (Or.inl ENNReal.ofReal_ne_top)]
    ext s hs
    simp only [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_smul_measure, hΦ,
      withDensity_smul_measure, smul_apply, smul_eq_mul, mul_assoc]

/-- The nonlinear Feynman–Kac semigroup preserves probability measures. -/
lemma isProbabilityMeasure_feynmanKacSemigroup (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (feynmanKacSemigroup M G i t η) :=
  (feynmanKacSemigroup_eq_inv_smul hreg hit η).choose_spec.2.2.2
/-- Composite potential factorization $\Phi_{i,t}(\eta) = P_{i,t} \circ_m \Psi_{G_{i,t}}(\eta)$. -/
theorem feynmanKacSemigroup_eq_boltzmannGibbs_bind (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] :
    feynmanKacSemigroup M G i t η =
      feynmanKacMarkovKernel M G i t ∘ₘ boltzmannGibbs (feynmanKacCompPotential M G i t) η := by
  rcases feynmanKacSemigroup_eq_inv_smul hreg hit η with ⟨Z, hZ₀, hZt, hΦ, _⟩
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  have := isProbabilityMeasure_boltzmannGibbs_comp hreg hit η
  have hb := feynmanKacCompPotentialKernel_bind_eq hreg hit η
  have hZ : Z = ENNReal.ofReal (measureEval η (feynmanKacCompPotential M G i t)) := by
    have hu : (feynmanKacSemigroup M G i t η) Set.univ = 1 := measure_univ
    rw [hΦ, hb, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, mul_one] at hu
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel hZ₀.ne' hZt.ne, one_mul, mul_one] using
      (congrArg (Z * ·) hu).symm
  rw [hΦ, hb, ← hZ, smul_smul, ENNReal.inv_mul_cancel hZ₀.ne' hZt.ne, one_smul]
/-- Observable representation $\Phi_{i,t}(\eta)(f) = \Psi_{G_{i,t}}(\eta)(P_{i,t} f)$. -/
theorem measureEval_feynmanKacSemigroup_eq_boltzmannGibbs (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] {f : E t → ℝ}
    (hf : IsBoundedMeasurable f) :
    measureEval (feynmanKacSemigroup M G i t η) f =
      measureEval (boltzmannGibbs (feynmanKacCompPotential M G i t) η)
        (kernelMarkovOp (feynmanKacMarkovKernel M G i t) f) := by
  have hp := isProbabilityMeasure_feynmanKacSemigroup hreg hit η
  rw [feynmanKacSemigroup_eq_boltzmannGibbs_bind hreg hit η] at hp ⊢
  exact measureEval_bind hf.integrable_finite
/-- Observable ratio $\Phi_{i,t}(\eta)(f) = \eta(G_{i,t} \cdot P_{i,t} f) / \eta(G_{i,t})$. -/
theorem measureEval_feynmanKacSemigroup_eq_div (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] {f : E t → ℝ}
    (hf : IsBoundedMeasurable f) :
    measureEval (feynmanKacSemigroup M G i t η) f =
      measureEval η (fun x ↦ feynmanKacCompPotential M G i t x *
          kernelMarkovOp (feynmanKacMarkovKernel M G i t) f x) /
        measureEval η (feynmanKacCompPotential M G i t) := by
  rw [measureEval_feynmanKacSemigroup_eq_boltzmannGibbs hreg hit η hf,
    measureEval_boltzmannGibbs (isBoundedMeasurable_feynmanKacCompPotential hreg hit).1
      (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le)
      (measureEval_feynmanKacCompPotential_pos hreg hit η)]
/-- Unnormalized flow equals the pushforward of $\eta_0$ by $Q_{0,t}$. -/
lemma feynmanKacUnnormFlow_eq_compPotentialKernel_bind (hreg : IsRegularFeynmanKac η₀ M G)
    (t : ℕ) : feynmanKacUnnormFlow η₀ M G t = feynmanKacCompPotentialKernel M G 0 t ∘ₘ η₀ := by
  induction t with
  | zero => simp [feynmanKacCompPotentialKernel_def]
  | succ k ih =>
    rw [feynmanKacUnnormFlow_succ, ih, feynmanKacCompPotentialKernel_succ_of_le (Nat.zero_le k),
      ← Measure.comp_assoc, feynmanKacPotentialKernel_bind (M k) (hreg.2.2.1 k).1]
/-- Total mass of the unnormalized flow equals $\eta_0(G_{0,t})$. -/
lemma feynmanKacUnnormFlow_univ_eq (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) :
    feynmanKacUnnormFlow η₀ M G t Set.univ =
      ENNReal.ofReal (measureEval η₀ (feynmanKacCompPotential M G 0 t)) := by
  have := hreg.1; have := isMarkovKernel_feynmanKacMarkovKernel hreg (Nat.zero_le t)
  have := isProbabilityMeasure_boltzmannGibbs_comp hreg (Nat.zero_le t) η₀
  rw [feynmanKacUnnormFlow_eq_compPotentialKernel_bind hreg t,
    feynmanKacCompPotentialKernel_bind_eq hreg (Nat.zero_le t) η₀,
    smul_apply, smul_eq_mul, measure_univ, mul_one]
/-- Under `IsRegularFeynmanKac`, $\gamma_t$ is a finite measure on $E_t$. -/
theorem isFiniteMeasure_feynmanKacUnnormFlow (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) :
    IsFiniteMeasure (feynmanKacUnnormFlow η₀ M G t) :=
  ⟨by rw [feynmanKacUnnormFlow_univ_eq hreg t]; exact ENNReal.ofReal_lt_top⟩
/-- Under `IsRegularFeynmanKac`, $\gamma_t(E_t) > 0$. -/
theorem feynmanKacUnnormFlow_univ_pos (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) :
    0 < (feynmanKacUnnormFlow η₀ M G t).real Set.univ := by
  have := hreg.1; have hp := measureEval_feynmanKacCompPotential_pos hreg (Nat.zero_le t) η₀
  rw [Measure.real, feynmanKacUnnormFlow_univ_eq hreg t, ENNReal.toReal_ofReal hp.le]; exact hp
/-- Normalization ratio $\eta_t(h) = \gamma_t(h) / \gamma_t(E_t)$. -/
theorem measureEval_feynmanKacFlow_eq_unnorm_div (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ)
    (h : E t → ℝ) :
    measureEval (feynmanKacFlow η₀ M G t) h =
      measureEval (feynmanKacUnnormFlow η₀ M G t) h /
        (feynmanKacUnnormFlow η₀ M G t).real Set.univ := by
  have := hreg.1; have hp := measureEval_feynmanKacCompPotential_pos hreg (Nat.zero_le t) η₀
  have hfl : feynmanKacUnnormFlow η₀ M G t =
      ENNReal.ofReal (measureEval η₀ (feynmanKacCompPotential M G 0 t)) •
        feynmanKacFlow η₀ M G t := by
    rw [feynmanKacUnnormFlow_eq_compPotentialKernel_bind hreg t,
      feynmanKacCompPotentialKernel_bind_eq hreg (Nat.zero_le t) η₀,
      ← feynmanKacSemigroup_eq_boltzmannGibbs_bind hreg (Nat.zero_le t) η₀,
      feynmanKacFlow_eq_semigroup η₀ M G (Nat.zero_le t), feynmanKacFlow_zero]
  rw [Measure.real, feynmanKacUnnormFlow_univ_eq hreg t, hfl, measureEval_smul,
    ENNReal.toReal_ofReal hp.le, mul_div_cancel_left₀ _ hp.ne']
end SemigroupRepresentation

section GeneralStability
variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]
variable {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}

/-- Del Moral's multi-step observable stability bound for the nonlinear Feynman–Kac semigroup. -/
theorem abs_measureEval_feynmanKacSemigroup_sub_le (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η μ : Measure (E i)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {f : E t → ℝ} (hf : IsBoundedMeasurable f) :
    |measureEval (feynmanKacSemigroup M G i t η) f -
        measureEval (feynmanKacSemigroup M G i t μ) f| ≤
      (oscNorm (feynmanKacCompPotential M G i t) /
          measureEval η (feynmanKacCompPotential M G i t)) *
        dobrushinCoeff (feynmanKacMarkovKernel M G i t) * probTvDist η μ * osc f := by
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  have hηG := measureEval_feynmanKacCompPotential_pos hreg hit η
  rw [measureEval_feynmanKacSemigroup_eq_boltzmannGibbs hreg hit η hf,
    measureEval_feynmanKacSemigroup_eq_boltzmannGibbs hreg hit μ hf]
  exact ((abs_measureEval_boltzmannGibbs_sub_le
    (isBoundedMeasurable_feynmanKacCompPotential hreg hit)
    (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le) hηG
    (measureEval_feynmanKacCompPotential_pos hreg hit μ)
    (isBoundedMeasurable_kernelMarkovOp _ hf)).trans
    (mul_le_mul_of_nonneg_left (osc_kernelMarkovOp_le _ hf)
      (mul_nonneg (div_nonneg (oscNorm_nonneg _) hηG.le) (probTvDist_nonneg η μ)))).trans_eq
    (by ring)
private lemma probTvDist_feynmanKacSemigroup_le_asym (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η μ : Measure (E i)) [IsProbabilityMeasure η]
    [IsProbabilityMeasure μ] :
    probTvDist (feynmanKacSemigroup M G i t η) (feynmanKacSemigroup M G i t μ) ≤
      (oscNorm (feynmanKacCompPotential M G i t) /
          measureEval η (feynmanKacCompPotential M G i t)) *
        dobrushinCoeff (feynmanKacMarkovKernel M G i t) * probTvDist η μ := by
  have := isProbabilityMeasure_feynmanKacSemigroup hreg hit η
  have := isProbabilityMeasure_feynmanKacSemigroup hreg hit μ
  have hc : 0 ≤ (oscNorm (feynmanKacCompPotential M G i t) /
      measureEval η (feynmanKacCompPotential M G i t)) *
        dobrushinCoeff (feynmanKacMarkovKernel M G i t) * probTvDist η μ := by
    have := oscNorm_nonneg (feynmanKacCompPotential M G i t)
    have := (measureEval_feynmanKacCompPotential_pos hreg hit η).le
    have := dobrushinCoeff_nonneg (feynmanKacMarkovKernel M G i t)
    have := probTvDist_nonneg η μ; positivity
  rw [probTvDist_le_iff _ _ hc]; intro A hA; have h1 := memOscOne_indicator hA
  have hev : ∀ ν : Measure (E t), [IsFiniteMeasure ν] →
      measureEval ν (A.indicator fun _ ↦ (1 : ℝ)) = ν.real A := fun ν _ ↦ by
    rw [measureEval_apply, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hev (feynmanKacSemigroup M G i t η), ← hev (feynmanKacSemigroup M G i t μ)]
  exact (abs_measureEval_feynmanKacSemigroup_sub_le hreg hit η μ h1.1).trans
    ((mul_le_mul_of_nonneg_left h1.2 hc).trans_eq (mul_one _))
/-- Symmetrized total-variation stability of the nonlinear Feynman–Kac semigroup. -/
theorem probTvDist_feynmanKacSemigroup_le (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η μ : Measure (E i)) [IsProbabilityMeasure η]
    [IsProbabilityMeasure μ] :
    probTvDist (feynmanKacSemigroup M G i t η) (feynmanKacSemigroup M G i t μ) ≤
      oscNorm (feynmanKacCompPotential M G i t) *
        min ((measureEval η (feynmanKacCompPotential M G i t))⁻¹)
            ((measureEval μ (feynmanKacCompPotential M G i t))⁻¹) *
        dobrushinCoeff (feynmanKacMarkovKernel M G i t) * probTvDist η μ := by
  have h1 := probTvDist_feynmanKacSemigroup_le_asym hreg hit η μ
  have h2 := probTvDist_feynmanKacSemigroup_le_asym hreg hit μ η
  rw [probTvDist_comm μ η, probTvDist_comm (feynmanKacSemigroup M G i t μ)] at h2
  rcases le_total ((measureEval η (feynmanKacCompPotential M G i t))⁻¹)
      ((measureEval μ (feynmanKacCompPotential M G i t))⁻¹) with hle | hle
  · rw [min_eq_left hle]; exact h1.trans_eq (by ring)
  · rw [min_eq_right hle]; exact h2.trans_eq (by ring)
/-- One-step observable stability bound for $\Phi_{i+1}$. -/
theorem abs_measureEval_feynmanKacStep_sub_le (hreg : IsRegularFeynmanKac η₀ M G) (i : ℕ)
    (η μ : Measure (E i)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {f : E (i + 1) → ℝ} (hf : IsBoundedMeasurable f) :
    |measureEval (feynmanKacStep (M i) (G i) η) f -
        measureEval (feynmanKacStep (M i) (G i) μ) f| ≤
      (oscNorm (G i) / measureEval η (G i)) * dobrushinCoeff (M i) * probTvDist η μ * osc f := by
  simpa only [feynmanKacSemigroup_succ_self, feynmanKacCompPotential_succ hreg i,
    feynmanKacMarkovKernel_succ hreg i] using
    abs_measureEval_feynmanKacSemigroup_sub_le hreg (Nat.le_succ i) η μ hf
/-- One-step total-variation stability bound for $\Phi_{i+1}$. -/
theorem probTvDist_feynmanKacStep_le (hreg : IsRegularFeynmanKac η₀ M G) (i : ℕ)
    (η μ : Measure (E i)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ] :
    probTvDist (feynmanKacStep (M i) (G i) η) (feynmanKacStep (M i) (G i) μ) ≤
      (oscNorm (G i) / measureEval η (G i)) * dobrushinCoeff (M i) * probTvDist η μ := by
  simpa only [feynmanKacSemigroup_succ_self, feynmanKacCompPotential_succ hreg i,
    feynmanKacMarkovKernel_succ hreg i] using
    probTvDist_feynmanKacSemigroup_le_asym hreg (Nat.le_succ i) η μ
end GeneralStability

section UniformStability

/-- Uniform potential ratio condition: $0 < \delta \le 1$, $G_t > 0$, and
$\delta G_t(y) \le G_t(x)$ for all $t \in \mathbb{N}$ and $x, y \in E_t$. -/
def HasUniformPotentialRatio {E : ℕ → Type*} (G : ∀ t, E t → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ (∀ t x, 0 < G t x) ∧ ∀ t (x y : E t), δ * G t y ≤ G t x
/-- Definitional characterization of `HasUniformPotentialRatio`. -/
lemma hasUniformPotentialRatio_iff {E : ℕ → Type*} (G : ∀ t, E t → ℝ) (δ : ℝ) :
    HasUniformPotentialRatio G δ ↔
      0 < δ ∧ δ ≤ 1 ∧ (∀ t x, 0 < G t x) ∧ ∀ t (x y : E t), δ * G t y ≤ G t x := Iff.rfl
/-- Block-geometric series bound:
$\sum_{i=0}^t (1 - r)^{\lfloor (t - i)/m \rfloor} \le m / r$ for $m \ge 1$ and $r \in (0, 1]$. -/
theorem sum_one_sub_pow_div_le {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), (1 - r) ^ ((t - i) / m) ≤ (m : ℝ) / r := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr₁; let Q := t / m + 1
  have ht_le : t + 1 ≤ Q * m := by have := Nat.lt_div_mul_add (a := t) hm; dsimp only [Q]; nlinarith
  have hblk : ∀ n : ℕ, ∑ j ∈ Finset.range (n * m), (1 - r) ^ (j / m) =
      (m : ℝ) * ∑ q ∈ Finset.range n, (1 - r) ^ q := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]; congr 1
      have hc : ∀ x ∈ Finset.range m, (1 - r) ^ ((n * m + x) / m) = (1 - r) ^ n := fun x hx ↦ by
        rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (Finset.mem_range.mp hx), add_zero]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgeom : ∑ q ∈ Finset.range Q, (1 - r) ^ q ≤ 1 / r := by
    have h := geom_sum_mul (1 - r) Q; have := pow_nonneg h1r Q
    rw [show (1 - r) - 1 = -r by ring] at h; rw [le_div_iff₀ hr₀, mul_comm]; linarith
  rw [show ∑ i ∈ Finset.range (t + 1), (1 - r) ^ ((t - i) / m) =
      ∑ j ∈ Finset.range (t + 1), (1 - r) ^ (j / m) from
    Finset.sum_range_reflect (fun j ↦ (1 - r) ^ (j / m)) (t + 1)]
  exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht_le)
    fun _ _ _ ↦ pow_nonneg h1r _).trans_eq (hblk Q)).trans
    ((mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg m)).trans_eq (by ring))

variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]
variable {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
/-- Uniform $m$-step mixing condition: $m \ge 1$, $0 < \varepsilon \le 1$, and
$M_{t, t+m}(x, A) \ge \varepsilon M_{t, t+m}(y, A)$ for all $t, x, y, A$. -/
def IsUniformMixing (M : ∀ t, Kernel (E t) (E (t + 1))) (m : ℕ) (ε : ℝ) : Prop :=
  1 ≤ m ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ t (x y : E t) (A : Set (E (t + m))), MeasurableSet A →
      ENNReal.ofReal ε * feynmanKacCompKernel M t (t + m) y A ≤
        feynmanKacCompKernel M t (t + m) x A
/-- Definitional characterization of `IsUniformMixing`. -/
lemma isUniformMixing_iff (M : ∀ t, Kernel (E t) (E (t + 1))) (m : ℕ) (ε : ℝ) :
    IsUniformMixing M m ε ↔
      1 ≤ m ∧ 0 < ε ∧ ε ≤ 1 ∧
        ∀ t (x y : E t) (A : Set (E (t + m))), MeasurableSet A →
          ENNReal.ofReal ε * feynmanKacCompKernel M t (t + m) y A ≤
            feynmanKacCompKernel M t (t + m) x A := Iff.rfl

private lemma mul_pow_le_one {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (k l : ℕ) : a ^ k * b ^ l ≤ 1 :=
  (mul_le_mul (pow_le_one₀ ha₀ ha₁) (pow_le_one₀ hb₀ hb₁) (pow_nonneg hb₀ l) zero_le_one).trans_eq
    (one_mul 1)
private lemma measure_smul_le_smul {X : Type*} [MeasurableSpace X] (c : ℝ≥0∞) {μ ν : Measure X}
    (h : μ ≤ ν) : c • μ ≤ c • ν :=
  Measure.le_iff.mpr fun A hA ↦ by
    simpa only [smul_apply, smul_eq_mul] using mul_le_mul_right (Measure.le_iff.mp h A hA) c
private lemma isProbabilityMeasure_feynmanKacPredRef (hreg : IsRegularFeynmanKac η₀ M G)
    (ηN : ∀ s, Measure (E s)) [∀ s, IsProbabilityMeasure (ηN s)] (i : ℕ) :
    IsProbabilityMeasure (feynmanKacPredRef η₀ M G ηN i) := by
  cases i with
  | zero => exact hreg.1
  | succ k =>
    rw [feynmanKacPredRef_succ, ← feynmanKacSemigroup_succ_self]
    exact isProbabilityMeasure_feynmanKacSemigroup hreg (Nat.le_succ k) (ηN k)
private lemma dobrushin_block_induction {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (K : ∀ i t, Kernel (E i) (E t)) (hK : ∀ i t, i ≤ t → IsMarkovKernel (K i t))
    (hstep : ∀ s t, s + m ≤ t → dobrushinCoeff (K s t) ≤ ρ * dobrushinCoeff (K (s + m) t))
    {i t : ℕ} (hit : i ≤ t) : dobrushinCoeff (K i t) ≤ ρ ^ ((t - i) / m) := by
  have hm : ∀ q r s, dobrushinCoeff (K s (s + (q * m + r))) ≤ ρ ^ q := fun q ↦ by
    induction q with
    | zero =>
      intro r s; have := hK s (s + (0 * m + r)) (Nat.le_add_right _ _)
      simpa only [pow_zero] using dobrushinCoeff_le_one _
    | succ q ih =>
      intro r s; rw [show s + ((q + 1) * m + r) = (s + m) + (q * m + r) by ring]
      exact (hstep s _ (Nat.le_add_right _ _)).trans
        ((mul_le_mul_of_nonneg_left (ih r (s + m)) hρ).trans_eq (pow_succ' _ _).symm)
  have hd : t = i + ((t - i) / m * m + (t - i) % m) := by
    have := Nat.div_add_mod (t - i) m; rw [mul_comm] at this; omega
  have h := hm ((t - i) / m) ((t - i) % m) i; rwa [← hd] at h

/-- Under uniform $m$-step mixing,
$\beta(M_{i,t}) \le (1 - \varepsilon)^{\lfloor (t - i)/m \rfloor}$. -/
theorem dobrushinCoeff_feynmanKacCompKernel_le (hM : ∀ t, IsMarkovKernel (M t))
    {m : ℕ} {ε : ℝ} (hmix : IsUniformMixing M m ε) {i t : ℕ} (hit : i ≤ t) :
    dobrushinCoeff (feynmanKacCompKernel M i t) ≤ (1 - ε) ^ ((t - i) / m) :=
  dobrushin_block_induction (sub_nonneg.mpr hmix.2.2.1) (feynmanKacCompKernel M)
    (fun _ _ h ↦ isMarkovKernel_feynmanKacCompKernel hM h) (fun s t hst ↦ by
      rw [← feynmanKacCompKernel_comp M (Nat.le_add_right s m) hst]
      have := isMarkovKernel_feynmanKacCompKernel hM (Nat.le_add_right s m)
      have := isMarkovKernel_feynmanKacCompKernel hM hst
      exact (dobrushinCoeff_comp_le _ _).trans (mul_le_mul_of_nonneg_right
        (dobrushinCoeff_le_one_sub_of_pairwise_minorization _ hmix.2.1.le hmix.2.2.1 (hmix.2.2.2 s))
        (dobrushinCoeff_nonneg _))) hit

private lemma feynmanKacCompPotentialKernel_sandwich (hreg : IsRegularFeynmanKac η₀ M G)
    {δ : ℝ} (hpot : HasUniformPotentialRatio G δ) {a b : ℕ} (hab : a ≤ b) :
    ∀ u : E a,
      ENNReal.ofReal (δ ^ (b - a) * ∏ k ∈ Finset.Ico a b, supNorm (G k)) •
          feynmanKacCompKernel M a b u ≤ feynmanKacCompPotentialKernel M G a b u ∧
      feynmanKacCompPotentialKernel M G a b u ≤
        ENNReal.ofReal (∏ k ∈ Finset.Ico a b, supNorm (G k)) • feynmanKacCompKernel M a b u := by
  have hδ₀ := hpot.1
  induction b, hab using Nat.le_induction with
  | base => exact fun _ ↦ by simp [feynmanKacCompPotentialKernel_def]
  | succ k hak ih =>
    have hGk := hreg.2.2.1 k
    have hsw : ∀ z : E k, δ * supNorm (G k) ≤ G k z ∧ G k z ≤ supNorm (G k) := fun z ↦ by
      have : Nonempty (E k) := ⟨z⟩
      exact ⟨(mul_le_mul_of_nonneg_left (supNorm_le_of_forall_abs_le fun w ↦ by
          rw [abs_of_pos (hreg.2.2.2 k w), le_mul_inv_iff₀ hδ₀, mul_comm]; exact hpot.2.2.2 k z w)
        hδ₀.le).trans_eq (by field_simp [hδ₀.ne']),
        (le_abs_self _).trans (abs_le_supNorm hGk.bddAbove_abs z)⟩
    have hIco : ∏ j ∈ Finset.Ico a (k + 1), supNorm (G j) =
        supNorm (G k) * ∏ j ∈ Finset.Ico a k, supNorm (G j) := by
      rw [Finset.prod_Ico_succ_top hak, mul_comm]
    have hQev : ∀ u A, MeasurableSet A → feynmanKacCompPotentialKernel M G a (k + 1) u A =
        ∫⁻ z, ENNReal.ofReal (G k z) * M k z A ∂(feynmanKacCompPotentialKernel M G a k u) := by
      intro u A hA; rw [feynmanKacCompPotentialKernel_succ_of_le hak, Kernel.comp_apply' _ _ _ hA]
      exact lintegral_congr fun z ↦ by simp [feynmanKacPotentialKernel_apply (M k) hGk.1 z]
    have hMev : ∀ u (c₁ c₂ : ℝ), 0 ≤ c₁ → ∀ A, MeasurableSet A →
        (ENNReal.ofReal (c₁ * c₂) • feynmanKacCompKernel M a (k + 1) u) A =
          ∫⁻ z, ENNReal.ofReal c₁ * M k z A
            ∂(ENNReal.ofReal c₂ • feynmanKacCompKernel M a k u) := fun u c₁ c₂ hc₁ A hA ↦ by
      rw [smul_apply, smul_eq_mul, feynmanKacCompKernel_succ_of_le M hak,
        Kernel.comp_apply' _ _ _ hA, ENNReal.ofReal_mul hc₁, mul_comm (ENNReal.ofReal c₁),
        mul_assoc, ← lintegral_const_mul _ ((M k).measurable_coe hA), ← smul_eq_mul,
        ← lintegral_smul_measure]
    intro u; refine ⟨Measure.le_iff.mpr fun A hA ↦ ?_, Measure.le_iff.mpr fun A hA ↦ ?_⟩
    · rw [show k + 1 - a = (k - a) + 1 by omega, hIco, pow_succ,
        show δ ^ (k - a) * δ * (supNorm (G k) * ∏ j ∈ Finset.Ico a k, supNorm (G j)) =
          (δ * supNorm (G k)) * (δ ^ (k - a) * ∏ j ∈ Finset.Ico a k, supNorm (G j)) by ring,
        hMev u _ _ (mul_nonneg hδ₀.le (supNorm_nonneg _)) A hA, hQev u A hA]
      exact (lintegral_mono' (ih u).1 le_rfl).trans
        (lintegral_mono fun z ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal (hsw z).1) _)
    · rw [hIco, hMev u _ _ (supNorm_nonneg _) A hA, hQev u A hA]
      exact (lintegral_mono fun z ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal (hsw z).2) _).trans
        (lintegral_mono' (ih u).2 le_rfl)
private lemma nonempty_of_isMarkovKernel_seq (hM : ∀ t, IsMarkovKernel (M t)) {a b : ℕ}
    (hab : a ≤ b) [Nonempty (E a)] : Nonempty (E b) := by
  induction b, hab using Nat.le_induction with
  | base => exact ‹Nonempty (E a)›
  | succ k _ ih => obtain ⟨z⟩ := ih; have := hM k; exact nonempty_of_isProbabilityMeasure (M k z)
private lemma supNorm_feynmanKacCompPotential_pos (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) [Nonempty (E i)] : 0 < supNorm (feynmanKacCompPotential M G i t) := by
  obtain ⟨x₀⟩ := ‹Nonempty (E i)›
  exact (feynmanKacCompPotential_pos hreg hit x₀).trans_le ((le_abs_self _).trans
    (abs_le_supNorm (isBoundedMeasurable_feynmanKacCompPotential hreg hit).bddAbove_abs x₀))

/-- Sharp pairwise ratio bound $G_{i,t}(y) \le \varepsilon^{-1} \delta^{-m} G_{i,t}(x)$. -/
theorem feynmanKacCompPotential_le_mul (hreg : IsRegularFeynmanKac η₀ M G) {m : ℕ} {ε δ : ℝ}
    (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    {i t : ℕ} (hit : i ≤ t) (x y : E i) :
    feynmanKacCompPotential M G i t y ≤ ε⁻¹ * δ⁻¹ ^ m * feynmanKacCompPotential M G i t x := by
  have hε₀ := hmix.2.1; have hδ₀ := hpot.1; have hεδ : 0 < ε * δ ^ m := mul_pos hε₀ (pow_pos hδ₀ m)
  suffices h : ENNReal.ofReal (ε * δ ^ m) * feynmanKacCompPotentialKernel M G i t y Set.univ ≤
      feynmanKacCompPotentialKernel M G i t x Set.univ by
    have hr := ENNReal.toReal_mono (feynmanKacCompPotentialKernel_univ_pos_lt_top hreg hit x).2.ne h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hεδ.le] at hr
    rw [show ε⁻¹ * δ⁻¹ ^ m = (ε * δ ^ m)⁻¹ by rw [mul_inv, inv_pow],
      ← mul_le_mul_iff_right₀ hεδ, ← mul_assoc, mul_inv_cancel₀ hεδ.ne', one_mul]
    simpa only [feynmanKacCompPotential_def, Measure.real] using hr
  by_cases hlong : i + m ≤ t
  · have hsw := feynmanKacCompPotentialKernel_sandwich hreg hpot (Nat.le_add_right i m)
    rw [← feynmanKacCompPotentialKernel_comp (M := M) (G := G) (Nat.le_add_right i m) hlong,
      Kernel.comp_apply' _ _ _ MeasurableSet.univ, Kernel.comp_apply' _ _ _ MeasurableSet.univ,
      ← smul_eq_mul, ← lintegral_smul_measure]
    refine lintegral_mono' (Measure.le_iff.mpr fun B hB ↦ ?_) le_rfl
    have h1 := Measure.le_iff.mp (hsw x).1 B hB; have h2 := Measure.le_iff.mp (hsw y).2 B hB
    simp only [smul_apply, smul_eq_mul, Nat.add_sub_cancel_left] at h1 h2 ⊢
    refine ((mul_le_mul_right h2 _).trans_eq ?_).trans
      ((mul_le_mul_right (hmix.2.2.2 i x y B hB) _).trans h1)
    rw [ENNReal.ofReal_mul hε₀.le, ENNReal.ofReal_mul (pow_nonneg hδ₀.le m)]; ring
  · have hsw := feynmanKacCompPotentialKernel_sandwich hreg hpot hit
    have := isMarkovKernel_feynmanKacCompKernel hreg.2.1 hit
    have h1 := Measure.le_iff.mp (hsw x).1 Set.univ MeasurableSet.univ
    have h2 := Measure.le_iff.mp (hsw y).2 Set.univ MeasurableSet.univ
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at h1 h2
    have hp : ε * δ ^ m ≤ δ ^ (t - i) :=
      ((mul_le_mul_of_nonneg_right hmix.2.2.1 (pow_nonneg hδ₀.le m)).trans_eq (one_mul _)).trans
        (pow_le_pow_of_le_one hδ₀.le hpot.2.1 (by omega))
    exact ((mul_le_mul_right h2 _).trans_eq (ENNReal.ofReal_mul hεδ.le).symm).trans
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hp
        (Finset.prod_nonneg fun _ _ ↦ supNorm_nonneg _))).trans h1)
/-- Infimum-to-supremum lower bound
$\inf_{E_i} G_{i,t} / \|G_{i,t}\|_\infty \ge \varepsilon \delta^m$. -/
theorem sInf_feynmanKacCompPotential_div_supNorm_ge (hreg : IsRegularFeynmanKac η₀ M G)
    {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    {i t : ℕ} (hit : i ≤ t) [Nonempty (E i)] :
    ε * δ ^ m ≤ sInf (Set.range (feynmanKacCompPotential M G i t)) /
      supNorm (feynmanKacCompPotential M G i t) := by
  have hεδ : 0 < ε * δ ^ m := mul_pos hmix.2.1 (pow_pos hpot.1 m)
  rw [le_div_iff₀ (supNorm_feynmanKacCompPotential_pos hreg hit)]
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
  have hs : supNorm (feynmanKacCompPotential M G i t) ≤
      (ε * δ ^ m)⁻¹ * feynmanKacCompPotential M G i t x := supNorm_le_of_forall_abs_le fun y ↦ by
    rw [abs_of_pos (feynmanKacCompPotential_pos hreg hit y),
      show (ε * δ ^ m)⁻¹ = ε⁻¹ * δ⁻¹ ^ m by rw [mul_inv, inv_pow]]
    exact feynmanKacCompPotential_le_mul hreg hmix hpot hit x y
  exact (mul_le_mul_of_nonneg_left hs hεδ.le).trans_eq
    (by rw [← mul_assoc, mul_inv_cancel₀ hεδ.ne', one_mul])
/-- Supremum-to-expectation upper bound
$\|G_{i,t}\|_\infty / \eta(G_{i,t}) \le \varepsilon^{-1} \delta^{-m}$. -/
theorem supNorm_feynmanKacCompPotential_div_measureEval_le (hreg : IsRegularFeynmanKac η₀ M G)
    {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    {i t : ℕ} (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] :
    supNorm (feynmanKacCompPotential M G i t) / measureEval η (feynmanKacCompPotential M G i t) ≤
      ε⁻¹ * δ⁻¹ ^ m := by
  have : Nonempty (E i) := nonempty_of_isProbabilityMeasure η
  have hεδ : 0 < ε * δ ^ m := mul_pos hmix.2.1 (pow_pos hpot.1 m)
  have hi : sInf (Set.range (feynmanKacCompPotential M G i t)) ≤
      measureEval η (feynmanKacCompPotential M G i t) := by
    simpa only [measureEval_const] using measureEval_mono (μ := η) (integrable_const _)
      (isBoundedMeasurable_feynmanKacCompPotential hreg hit).integrable_finite fun x ↦
        csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact (feynmanKacCompPotential_pos hreg hit y).le⟩
          (Set.mem_range_self x)
  rw [div_le_iff₀ (measureEval_feynmanKacCompPotential_pos hreg hit η),
    show ε⁻¹ * δ⁻¹ ^ m = (ε * δ ^ m)⁻¹ by rw [mul_inv, inv_pow],
    ← mul_le_mul_iff_right₀ hεδ, ← mul_assoc, mul_inv_cancel₀ hεδ.ne', one_mul]
  exact ((le_div_iff₀ (supNorm_feynmanKacCompPotential_pos hreg hit)).mp
    (sInf_feynmanKacCompPotential_div_supNorm_ge hreg hmix hpot hit)).trans hi
private lemma oscNorm_compPotential_div_le (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] :
    oscNorm (feynmanKacCompPotential M G i t) / measureEval η (feynmanKacCompPotential M G i t) ≤
      (supNorm (feynmanKacCompPotential M G i t) /
        measureEval η (feynmanKacCompPotential M G i t)) *
        (2 - sInf (Set.range (feynmanKacCompPotential M G i t)) /
          supNorm (feynmanKacCompPotential M G i t)) := by
  have : Nonempty (E i) := nonempty_of_isProbabilityMeasure η
  simpa only [mul_div_right_comm] using div_le_div_of_nonneg_right
    (oscNorm_le_supNorm_mul_two_sub_sInf_div
      (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le)
      (isBoundedMeasurable_feynmanKacCompPotential hreg hit).bddAbove_abs)
    (measureEval_feynmanKacCompPotential_pos hreg hit η).le
/-- Oscillation-norm-to-expectation upper bound
$\|G_{i,t}\|_{\mathrm{osc}} / \eta(G_{i,t}) \le 2 \varepsilon^{-1} \delta^{-m} - 1$. -/
theorem oscNorm_feynmanKacCompPotential_div_measureEval_le (hreg : IsRegularFeynmanKac η₀ M G)
    {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    {i t : ℕ} (hit : i ≤ t) (η : Measure (E i)) [IsProbabilityMeasure η] :
    oscNorm (feynmanKacCompPotential M G i t) / measureEval η (feynmanKacCompPotential M G i t) ≤
      2 * ε⁻¹ * δ⁻¹ ^ m - 1 := by
  have : Nonempty (E i) := nonempty_of_isProbabilityMeasure η; obtain ⟨x₀⟩ := ‹Nonempty (E i)›
  have hi := sInf_feynmanKacCompPotential_div_supNorm_ge hreg hmix hpot hit
  have hle1 : sInf (Set.range (feynmanKacCompPotential M G i t)) /
      supNorm (feynmanKacCompPotential M G i t) ≤ 1 :=
    (div_le_one (supNorm_feynmanKacCompPotential_pos hreg hit)).mpr
      ((csInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact (feynmanKacCompPotential_pos hreg hit x).le⟩
        (Set.mem_range_self x₀)).trans ((le_abs_self _).trans
          (abs_le_supNorm (isBoundedMeasurable_feynmanKacCompPotential hreg hit).bddAbove_abs x₀)))
  refine ((oscNorm_compPotential_div_le hreg hit η).trans (mul_le_mul
    (supNorm_feynmanKacCompPotential_div_measureEval_le hreg hmix hpot hit η)
    (sub_le_sub_left hi 2) (by linarith)
    (by have := hmix.2.1; have := hpot.1; positivity))).trans_eq ?_
  have hε := hmix.2.1.ne'; have hδ := hpot.1.ne'; rw [inv_pow]; field_simp [hε, hδ]

private noncomputable def feynmanKacTwistedKernel
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ) (s r t : ℕ) : Kernel (E s) (E r) where
  toFun x := (feynmanKacCompPotentialKernel M G s t x Set.univ)⁻¹ •
    (feynmanKacCompPotentialKernel M G s r x).withDensity
      (fun z ↦ feynmanKacCompPotentialKernel M G r t z Set.univ)
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    have hf : (fun x ↦ ((feynmanKacCompPotentialKernel M G s t x Set.univ)⁻¹ •
          (feynmanKacCompPotentialKernel M G s r x).withDensity
            (fun z ↦ feynmanKacCompPotentialKernel M G r t z Set.univ)) A) =
        fun x ↦ (feynmanKacCompPotentialKernel M G s t x Set.univ)⁻¹ *
          ∫⁻ z, A.indicator (fun z ↦ feynmanKacCompPotentialKernel M G r t z Set.univ) z
            ∂(feynmanKacCompPotentialKernel M G s r x) :=
      funext fun x ↦ by rw [smul_apply, smul_eq_mul, withDensity_apply _ hA, lintegral_indicator hA]
    rw [hf]
    exact ((feynmanKacCompPotentialKernel M G s t).measurable_coe MeasurableSet.univ).inv.mul
      (((feynmanKacCompPotentialKernel M G r t).measurable_coe MeasurableSet.univ).indicator
        hA).lintegral_kernel
private lemma feynmanKacTwistedKernel_apply (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (s r t : ℕ) (x : E s) :
    feynmanKacTwistedKernel M G s r t x = (feynmanKacCompPotentialKernel M G s t x Set.univ)⁻¹ •
      (feynmanKacCompPotentialKernel M G s r x).withDensity
        (fun z ↦ feynmanKacCompPotentialKernel M G r t z Set.univ) := rfl
private lemma isMarkovKernel_feynmanKacTwistedKernel (hreg : IsRegularFeynmanKac η₀ M G)
    {s r t : ℕ} (hsr : s ≤ r) (hrt : r ≤ t) :
    IsMarkovKernel (feynmanKacTwistedKernel M G s r t) := ⟨fun x ↦ ⟨by
  rcases feynmanKacCompPotentialKernel_univ_pos_lt_top hreg (hsr.trans hrt) x with ⟨hp, ht⟩
  rw [feynmanKacTwistedKernel_apply, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← Kernel.comp_apply' _ _ _ MeasurableSet.univ, feynmanKacCompPotentialKernel_comp hsr hrt,
    ENNReal.inv_mul_cancel hp.ne' ht.ne]⟩⟩
private lemma feynmanKacMarkovKernel_eq_comp_twisted (hreg : IsRegularFeynmanKac η₀ M G)
    {s r t : ℕ} (hsr : s ≤ r) (hrt : r ≤ t) :
    feynmanKacMarkovKernel M G s t =
      feynmanKacMarkovKernel M G r t ∘ₖ feynmanKacTwistedKernel M G s r t := by
  ext x A hA
  rcases feynmanKacCompPotentialKernel_univ_pos_lt_top hreg (hsr.trans hrt) x with ⟨hp, ht⟩
  rw [feynmanKacMarkovKernel_apply_of_pos_lt_top M G hp ht, smul_apply, smul_eq_mul,
    Kernel.comp_apply' _ _ _ hA, feynmanKacTwistedKernel_apply, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _
      ((feynmanKacCompPotentialKernel M G r t).measurable_coe MeasurableSet.univ)
      ((feynmanKacMarkovKernel M G r t).measurable_coe hA),
    ← feynmanKacCompPotentialKernel_comp hsr hrt, Kernel.comp_apply' _ _ _ hA]
  congr 1; refine lintegral_congr fun z ↦ ?_
  rcases feynmanKacCompPotentialKernel_univ_pos_lt_top hreg hrt z with ⟨hpz, htz⟩
  rw [Pi.mul_apply, feynmanKacMarkovKernel_apply_of_pos_lt_top M G hpz htz, smul_apply, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel hpz.ne' htz.ne, one_mul]
private lemma dobrushinCoeff_feynmanKacTwistedKernel_le (hreg : IsRegularFeynmanKac η₀ M G)
    {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    {s t : ℕ} (hsm : s + m ≤ t) :
    dobrushinCoeff (feynmanKacTwistedKernel M G s (s + m) t) ≤ 1 - ε ^ 2 * δ ^ (m - 1) := by
  have := isMarkovKernel_feynmanKacTwistedKernel hreg (Nat.le_add_right s m) hsm
  by_cases hE : Nonempty (E s)
  · have : Nonempty (E s) := hE; obtain ⟨z₀⟩ := hE
    have hm := hmix.1; have hε₀ := hmix.2.1; have hδ₀ := hpot.1
    have := isMarkovKernel_feynmanKacCompKernel hreg.2.1 (Nat.le_add_right s m)
    let μref := feynmanKacCompKernel M s (s + m) z₀
    let Gmt := feynmanKacCompPotential M G (s + m) t
    have hμG : 0 < measureEval μref Gmt := measureEval_feynmanKacCompPotential_pos hreg hsm μref
    have : IsProbabilityMeasure (boltzmannGibbs Gmt μref) :=
      isProbabilityMeasure_boltzmannGibbs_comp hreg hsm μref
    have hsw := feynmanKacCompPotentialKernel_sandwich hreg hpot (show s + 1 ≤ s + m by omega)
    let C := ∏ k ∈ Finset.Ico (s + 1) (s + m), supNorm (G k)
    have hC₀ : 0 < C := Finset.prod_pos fun k hk ↦ by
      obtain ⟨z⟩ := nonempty_of_isMarkovKernel_seq hreg.2.1 (a := s) (by
        have := (Finset.mem_Ico.mp hk).1; omega : s ≤ k)
      have : Nonempty (E k) := ⟨z⟩
      exact (hreg.2.2.2 k z).trans_le ((le_abs_self _).trans
        (abs_le_supNorm (hreg.2.2.1 k).bddAbove_abs z))
    have hQsm : ∀ x : E s,
        ENNReal.ofReal (G s x) • (ENNReal.ofReal (δ ^ (m - 1) * C) •
            feynmanKacCompKernel M s (s + m) x) ≤ feynmanKacCompPotentialKernel M G s (s + m) x ∧
        feynmanKacCompPotentialKernel M G s (s + m) x ≤
          ENNReal.ofReal (G s x) • (ENNReal.ofReal C • feynmanKacCompKernel M s (s + m) x) := by
      have hQ1 : feynmanKacCompPotentialKernel M G s (s + m) =
          feynmanKacCompPotentialKernel M G (s + 1) (s + m) ∘ₖ
            feynmanKacPotentialKernel (M s) (G s) := feynmanKacCompKernel_eq_comp_left _ (by omega)
      have hM1 := feynmanKacCompKernel_eq_comp_left M (show s < s + m by omega)
      intro x; refine ⟨Measure.le_iff.mpr fun A hA ↦ ?_, Measure.le_iff.mpr fun A hA ↦ ?_⟩ <;>
        rw [hQ1, hM1, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Kernel.comp_apply' _ _ _ hA,
          Kernel.comp_apply' _ _ _ hA, feynmanKacPotentialKernel_apply (M s) (hreg.2.2.1 s).1 x,
          lintegral_smul_measure, smul_eq_mul,
          ← lintegral_const_mul _ ((feynmanKacCompKernel M (s + 1) (s + m)).measurable_coe hA)]
      · exact mul_le_mul_right (lintegral_mono fun w ↦ by
          simpa only [smul_apply, smul_eq_mul, show s + m - (s + 1) = m - 1 by omega] using
            Measure.le_iff.mp (hsw w).1 A hA) _
      · exact mul_le_mul_right (lintegral_mono fun w ↦ by
          simpa only [smul_apply, smul_eq_mul] using Measure.le_iff.mp (hsw w).2 A hA) _
    refine (isDoeblinMinorized_iff.mpr ⟨by positivity, inferInstance, fun x A hA ↦ ?_⟩ :
        IsDoeblinMinorized (feynmanKacTwistedKernel M G s (s + m) t) (ε ^ 2 * δ ^ (m - 1))
          (boltzmannGibbs Gmt μref)).dobrushinCoeff_le
    have hGe : (fun z ↦ feynmanKacCompPotentialKernel M G (s + m) t z Set.univ) =
        fun z ↦ ENNReal.ofReal (Gmt z) :=
      funext fun z ↦ (ofReal_feynmanKacCompPotential hreg hsm z).symm
    rw [feynmanKacTwistedKernel_apply, boltzmannGibbs_of_pos hμG, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, withDensity_apply _ hA, withDensity_apply _ hA, hGe]
    have hnum : ENNReal.ofReal (G s x) * ENNReal.ofReal (δ ^ (m - 1) * C) * ENNReal.ofReal ε *
        ∫⁻ z in A, ENNReal.ofReal (Gmt z) ∂μref ≤
        ∫⁻ z in A, ENNReal.ofReal (Gmt z) ∂(feynmanKacCompPotentialKernel M G s (s + m) x) :=
      (lintegral_mono' (Measure.restrict_mono Subset.rfl ((measure_smul_le_smul _
        (measure_smul_le_smul _ (Measure.le_iff.mpr fun B hB ↦ by
          simpa [smul_eq_mul] using hmix.2.2.2 s x z₀ B hB : ENNReal.ofReal ε • μref ≤ _))).trans
        (hQsm x).1)) le_rfl).trans_eq' (by simp [Measure.restrict_smul, lintegral_smul_measure,
          mul_assoc])
    have hden : feynmanKacCompPotentialKernel M G s t x Set.univ ≤
        ENNReal.ofReal (G s x) * ENNReal.ofReal C * (ENNReal.ofReal ε)⁻¹ *
          ENNReal.ofReal (measureEval μref Gmt) := by
      rw [← feynmanKacCompPotentialKernel_comp (M := M) (G := G) (Nat.le_add_right s m) hsm,
        Kernel.comp_apply' _ _ _ MeasurableSet.univ]; simp_rw [hGe]
      refine (lintegral_mono' ((hQsm x).2.trans (measure_smul_le_smul _ (measure_smul_le_smul _
        (Measure.le_iff.mpr fun B hB ↦ by
          rw [smul_apply, smul_eq_mul]
          have := mul_le_mul_right (hmix.2.2.2 s z₀ x B hB) (ENNReal.ofReal ε)⁻¹
          rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hε₀).ne'
            ENNReal.ofReal_ne_top, one_mul] at this : _ ≤ (ENNReal.ofReal ε)⁻¹ • μref))))
        le_rfl).trans_eq ?_
      simp only [lintegral_smul_measure, smul_eq_mul, mul_assoc]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (isBoundedMeasurable_feynmanKacCompPotential hreg hsm).integrable_finite
        (Filter.Eventually.of_forall fun z ↦ (feynmanKacCompPotential_pos hreg hsm z).le),
        ← measureEval_apply]
    have hfac : (ENNReal.ofReal (G s x) * ENNReal.ofReal C * (ENNReal.ofReal ε)⁻¹ *
          ENNReal.ofReal (measureEval μref Gmt))⁻¹ *
        (ENNReal.ofReal (G s x) * ENNReal.ofReal (δ ^ (m - 1) * C) * ENNReal.ofReal ε) =
        ENNReal.ofReal (ε ^ 2 * δ ^ (m - 1)) * (ENNReal.ofReal (measureEval μref Gmt))⁻¹ := by
      have hGs := hreg.2.2.2 s x
      rw [← ENNReal.ofReal_inv_of_pos hε₀, ← ENNReal.ofReal_mul hGs.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul hGs.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_inv_of_pos hμG, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hGs.ne', hC₀.ne', hε₀.ne', hμG.ne']
    rw [← mul_assoc, ← hfac, mul_assoc]; exact mul_le_mul' (ENNReal.inv_le_inv.mpr hden) hnum
  · have : IsEmpty (E s) := not_nonempty_iff.mp hE; rw [dobrushinCoeff_of_isEmpty]
    linarith [mul_pow_le_one hmix.2.1.le hmix.2.2.1 hpot.1.le hpot.2.1 2 (m - 1)]

/-- Sharp Dobrushin contraction bound for $P_{i,t}$:
$\beta(P_{i,t}) \le (1 - \varepsilon^2 \delta^{m - 1})^{\lfloor (t - i)/m \rfloor}$. -/
theorem dobrushinCoeff_feynmanKacMarkovKernel_le (hreg : IsRegularFeynmanKac η₀ M G)
    {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    {i t : ℕ} (hit : i ≤ t) :
    dobrushinCoeff (feynmanKacMarkovKernel M G i t) ≤
      (1 - ε ^ 2 * δ ^ (m - 1)) ^ ((t - i) / m) :=
  dobrushin_block_induction (sub_nonneg.mpr
      (mul_pow_le_one hmix.2.1.le hmix.2.2.1 hpot.1.le hpot.2.1 2 (m - 1)))
    (feynmanKacMarkovKernel M G) (fun _ _ h ↦ isMarkovKernel_feynmanKacMarkovKernel hreg h)
    (fun s t hst ↦ by
      rw [feynmanKacMarkovKernel_eq_comp_twisted hreg (Nat.le_add_right s m) hst]
      have := isMarkovKernel_feynmanKacTwistedKernel hreg (Nat.le_add_right s m) hst
      have := isMarkovKernel_feynmanKacMarkovKernel hreg hst
      exact (dobrushinCoeff_comp_le _ _).trans (mul_le_mul_of_nonneg_right
        (dobrushinCoeff_feynmanKacTwistedKernel_le hreg hmix hpot hst)
        (dobrushinCoeff_nonneg _))) hit
/-- Uniform exponential total-variation forgetting of the nonlinear Feynman–Kac semigroup. -/
theorem probTvDist_feynmanKacSemigroup_le_uniform (hreg : IsRegularFeynmanKac η₀ M G)
    {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    {i t : ℕ} (hit : i ≤ t) (η μ : Measure (E i)) [IsProbabilityMeasure η]
    [IsProbabilityMeasure μ] :
    probTvDist (feynmanKacSemigroup M G i t η) (feynmanKacSemigroup M G i t μ) ≤
      (2 * ε⁻¹ * δ⁻¹ ^ m - 1) * (1 - ε ^ 2 * δ ^ (m - 1)) ^ ((t - i) / m) * probTvDist η μ := by
  have h1 : 1 ≤ ε⁻¹ * δ⁻¹ ^ m := by
    rw [show ε⁻¹ * δ⁻¹ ^ m = (ε * δ ^ m)⁻¹ by rw [mul_inv, inv_pow]]
    exact (one_le_inv₀ (mul_pos hmix.2.1 (pow_pos hpot.1 m))).mpr
      (by simpa only [pow_one] using mul_pow_le_one hmix.2.1.le hmix.2.2.1 hpot.1.le hpot.2.1 1 m)
  exact (probTvDist_feynmanKacSemigroup_le_asym hreg hit η μ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul
      (oscNorm_feynmanKacCompPotential_div_measureEval_le hreg hmix hpot hit η)
      (dobrushinCoeff_feynmanKacMarkovKernel_le hreg hmix hpot hit) (dobrushinCoeff_nonneg _)
      (by linarith)) (probTvDist_nonneg η μ))
/-- Telescoping total-variation error bound under uniform $m$-step mixing and potential ratios. -/
theorem abs_measureEval_sub_feynmanKacFlow_le_sum_probTvDist (hreg : IsRegularFeynmanKac η₀ M G)
    {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε) (hpot : HasUniformPotentialRatio G δ)
    (ηN : ∀ s, Measure (E s)) [∀ s, IsProbabilityMeasure (ηN s)] (t : ℕ)
    {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    |measureEval (ηN t) h - measureEval (feynmanKacFlow η₀ M G t) h| ≤
      osc h * (2 * ε⁻¹ * δ⁻¹ ^ m - 1) *
        ∑ i ∈ Finset.range (t + 1),
          (1 - ε ^ 2 * δ ^ (m - 1)) ^ ((t - i) / m) *
            probTvDist (ηN i) (feynmanKacPredRef η₀ M G ηN i) := by
  rw [measureEval_sub_feynmanKacFlow_eq_sum η₀ M G ηN t h, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := isProbabilityMeasure_feynmanKacPredRef hreg ηN i
  have := isProbabilityMeasure_feynmanKacSemigroup hreg hit (ηN i)
  have := isProbabilityMeasure_feynmanKacSemigroup hreg hit (feynmanKacPredRef η₀ M G ηN i)
  exact (abs_measureEval_sub_le_probTvDist_mul_osc _ _ hh).trans
    ((mul_le_mul_of_nonneg_right
      (probTvDist_feynmanKacSemigroup_le_uniform hreg hmix hpot hit _ _) (osc_nonneg h)).trans_eq
      (by ring))
end UniformStability

section Witnesses
private noncomputable def twoStateStepKernel : Kernel Bool Bool where
  toFun b := if b then ENNReal.ofReal (1 / 4) • Measure.dirac false +
      ENNReal.ofReal (3 / 4) • Measure.dirac true
    else ENNReal.ofReal (3 / 4) • Measure.dirac false +
      ENNReal.ofReal (1 / 4) • Measure.dirac true
  measurable' := measurable_of_countable _
private lemma isMarkovKernel_twoStateStepKernel : IsMarkovKernel twoStateStepKernel := ⟨fun b ↦ ⟨by
  cases b <;> simp only [twoStateStepKernel, Kernel.coe_mk, Bool.false_eq_true, ↓reduceIte,
    add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] <;>
    (rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)⟩⟩
/-- Non-vacuity witness on `Bool` for regularity, uniform mixing $(1, 1/3)$, and potential ratio
$1/2$. -/
theorem exists_regular_uniform_feynmanKac_bool :
    ∃ (η₀ : Measure Bool) (M : ∀ _ : ℕ, Kernel Bool Bool) (G : ∀ _ : ℕ, Bool → ℝ),
      IsRegularFeynmanKac (E := fun _ ↦ Bool) η₀ M G ∧
        (M 0 false ≠ M 0 true) ∧ (G 0 false ≠ G 0 true) ∧
        IsUniformMixing (E := fun _ ↦ Bool) M 1 (1 / 3) ∧
        HasUniformPotentialRatio (E := fun _ ↦ Bool) G (1 / 2) := by
  let M : ∀ _ : ℕ, Kernel Bool Bool := fun _ ↦ twoStateStepKernel
  let G : ∀ _ : ℕ, Bool → ℝ := fun _ b ↦ if b then 2 else 1
  have := isMarkovKernel_twoStateStepKernel
  refine ⟨twoStateStepKernel false, M, G, ⟨inferInstance, fun _ ↦ isMarkovKernel_twoStateStepKernel,
    fun _ ↦ ⟨measurable_of_countable _, 2, fun b ↦ by cases b <;> norm_num [G]⟩,
    fun _ b ↦ by cases b <;> norm_num [G]⟩, ?_, by norm_num [G], ?_,
    ⟨by norm_num, by norm_num, fun _ b ↦ by cases b <;> norm_num [G],
      fun _ x y ↦ by cases x <;> cases y <;> norm_num [G]⟩⟩
  · intro heq; have hv := congrArg (fun μ : Measure Bool ↦ (μ {false}).toReal) heq
    simp [M, twoStateStepKernel] at hv; norm_num at hv
  · refine ⟨le_rfl, by norm_num, by norm_num, fun t x y A _ ↦ ?_⟩
    rw [feynmanKacCompKernel_succ_self]
    have hm : ∀ c : Bool, ∀ a b : ℝ, (1 / 3 : ℝ) * a ≤ b →
        ENNReal.ofReal (1 / 3) * (ENNReal.ofReal a * Measure.dirac c A) ≤
          ENNReal.ofReal b * Measure.dirac c A := fun c a b hle ↦ by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
    cases x <;> cases y <;> simp only [M, twoStateStepKernel, Kernel.coe_mk, Bool.false_eq_true,
      ↓reduceIte, add_apply, smul_apply, smul_eq_mul, mul_add] <;>
      exact add_le_add (hm false _ _ (by norm_num)) (hm true _ _ (by norm_num))
/-- Negative witness for `IsRegularFeynmanKac` on `Bool` using sign-changing potentials. -/
theorem exists_not_isRegularFeynmanKac_bool :
    ∃ (η₀ : Measure Bool) (M : ∀ _ : ℕ, Kernel Bool Bool) (G : ∀ _ : ℕ, Bool → ℝ),
      IsProbabilityMeasure η₀ ∧ (∀ t, IsMarkovKernel (M t)) ∧
        (∀ t, IsBoundedMeasurable (G t)) ∧ ¬ IsRegularFeynmanKac (E := fun _ ↦ Bool) η₀ M G := by
  have := isMarkovKernel_twoStateStepKernel
  exact ⟨twoStateStepKernel false, fun _ ↦ twoStateStepKernel, fun _ b ↦ if b then 1 else -1,
    inferInstance, fun _ ↦ isMarkovKernel_twoStateStepKernel,
    fun _ ↦ ⟨measurable_of_countable _, 1, fun b ↦ by cases b <;> norm_num⟩,
    fun h ↦ by have := h.2.2.2 0 false; norm_num at this⟩
/-- Identity kernels on `Bool` fail `IsUniformMixing` for all $(m, \varepsilon)$. -/
theorem not_isUniformMixing_id_bool (m : ℕ) (ε : ℝ) :
    ¬ IsUniformMixing (E := fun _ ↦ Bool) (fun _ ↦ Kernel.id) m ε := by
  intro hmix
  have hc : ∀ n, feynmanKacCompKernel (E := fun _ ↦ Bool) (fun _ ↦ Kernel.id) 0 n = Kernel.id :=
    fun n ↦ by induction n with
      | zero => exact feynmanKacCompKernel_self _ 0
      | succ k ih => rw [feynmanKacCompKernel_succ_of_le _ (Nat.zero_le k), ih, Kernel.id_comp]
  have h : ε ≤ 0 := by
    have h0 := hmix.2.2.2 0 false true {true} (MeasurableSet.singleton true)
    simpa [hc m, Kernel.id_apply] using h0
  exact hmix.2.1.not_ge h
/-- $G_t(x) = e^x$ on $\mathbb{R}$ fails `HasUniformPotentialRatio` for all $\delta$. -/
theorem not_hasUniformPotentialRatio_exp_real (δ : ℝ) :
    ¬ HasUniformPotentialRatio (E := fun _ ↦ ℝ) (fun _ x ↦ Real.exp x) δ := by
  rintro ⟨hδ₀, _, _, hratio⟩
  have h : δ * Real.exp (-Real.log δ + 1) ≤ Real.exp 0 := hratio 0 0 (-Real.log δ + 1)
  rw [Real.exp_zero, Real.exp_add, Real.exp_neg, Real.exp_log hδ₀,
    show δ * (δ⁻¹ * Real.exp 1) = Real.exp 1 by field_simp [hδ₀.ne']] at h
  linarith [Real.add_one_lt_exp one_ne_zero]
end Witnesses

section BackwardTestFunctions
variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]

section BackwardDefs
variable (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ) (i t : ℕ)
variable (μ : Measure (E i)) (f : E t → ℝ) (x : E i)

/-- Raw centered backward-propagated integrand
$\varphi_{i,t,\mu,f}(x) = G_{i,t}(x)(P_{i,t} f(x) - \Psi_{G_{i,t}}(\mu)(P_{i,t} f))$. -/
noncomputable def feynmanKacBackwardRaw : ℝ :=
  feynmanKacCompPotential M G i t x *
    (kernelMarkovOp (feynmanKacMarkovKernel M G i t) f x -
      measureEval (boltzmannGibbs (feynmanKacCompPotential M G i t) μ)
        (kernelMarkovOp (feynmanKacMarkovKernel M G i t) f))
/-- Definitional unfolding of `feynmanKacBackwardRaw`. -/
lemma feynmanKacBackwardRaw_def :
    feynmanKacBackwardRaw M G i t μ f x = feynmanKacCompPotential M G i t x *
      (kernelMarkovOp (feynmanKacMarkovKernel M G i t) f x -
        measureEval (boltzmannGibbs (feynmanKacCompPotential M G i t) μ)
          (kernelMarkovOp (feynmanKacMarkovKernel M G i t) f)) := rfl
/-- Backward-propagated oscillation test function $h^{\mathrm{osc}}_{i,t,\mu,f}$. -/
noncomputable def feynmanKacBackwardOsc : ℝ :=
  let S := dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
    oscNorm (feynmanKacCompPotential M G i t)
  if 0 < S then S⁻¹ * feynmanKacBackwardRaw M G i t μ f x else 0
/-- Definitional unfolding of `feynmanKacBackwardOsc`. -/
lemma feynmanKacBackwardOsc_def :
    feynmanKacBackwardOsc M G i t μ f x =
      if 0 < dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
          oscNorm (feynmanKacCompPotential M G i t) then
        (dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
          oscNorm (feynmanKacCompPotential M G i t))⁻¹ * feynmanKacBackwardRaw M G i t μ f x
      else 0 := rfl
/-- Backward-propagated supremum test function $h^{\mathrm{sup}}_{i,t,\mu,f}$. -/
noncomputable def feynmanKacBackwardSup : ℝ :=
  let S := dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
    supNorm (feynmanKacCompPotential M G i t)
  if 0 < S then (2 * S)⁻¹ * feynmanKacBackwardRaw M G i t μ f x else 0
/-- Definitional unfolding of `feynmanKacBackwardSup`. -/
lemma feynmanKacBackwardSup_def :
    feynmanKacBackwardSup M G i t μ f x =
      if 0 < dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
          supNorm (feynmanKacCompPotential M G i t) then
        (2 * (dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
          supNorm (feynmanKacCompPotential M G i t)))⁻¹ * feynmanKacBackwardRaw M G i t μ f x
      else 0 := rfl
end BackwardDefs

variable {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}

private lemma isBoundedMeasurable_feynmanKacBackwardRaw (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (μ : Measure (E i)) {f : E t → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (feynmanKacBackwardRaw M G i t μ f) := by
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  exact (isBoundedMeasurable_feynmanKacCompPotential hreg hit).mul
    ((isBoundedMeasurable_kernelMarkovOp _ hf).sub (isBoundedMeasurable_const _))
private lemma measureEval_feynmanKacBackward_ite_eq_zero (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (μ : Measure (E i)) [IsProbabilityMeasure μ] {f : E t → ℝ}
    (hf : IsBoundedMeasurable f) {P : Prop} [Decidable P] (c : ℝ) :
    measureEval μ (fun x ↦ if P then c * feynmanKacBackwardRaw M G i t μ f x else 0) = 0 := by
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  by_cases hP : P
  · simp only [hP, ↓reduceIte, measureEval_const_mul]
    rw [show feynmanKacBackwardRaw M G i t μ f = fun x ↦ feynmanKacCompPotential M G i t x *
        (kernelMarkovOp (feynmanKacMarkovKernel M G i t) f x -
          measureEval (boltzmannGibbs (feynmanKacCompPotential M G i t) μ)
            (kernelMarkovOp (feynmanKacMarkovKernel M G i t) f)) from rfl,
      measureEval_mul_sub_measureEval_boltzmannGibbs_eq_zero
        (isBoundedMeasurable_feynmanKacCompPotential hreg hit)
        (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le)
        (measureEval_feynmanKacCompPotential_pos hreg hit μ)
        (isBoundedMeasurable_kernelMarkovOp (feynmanKacMarkovKernel M G i t) hf), mul_zero]
  · simp only [hP, ↓reduceIte]; exact measureEval_zero_right μ
private lemma abs_sub_eq_scaled_raw (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ} (hit : i ≤ t)
    (η μ : Measure (E i)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ] {f : E t → ℝ}
    (hf : IsBoundedMeasurable f) {c : ℝ} (hc : 0 < c) :
    |measureEval (feynmanKacSemigroup M G i t η) f -
        measureEval (feynmanKacSemigroup M G i t μ) f| =
      (c / measureEval η (feynmanKacCompPotential M G i t)) *
        |measureEval η (fun x ↦ c⁻¹ * feynmanKacBackwardRaw M G i t μ f x) -
          measureEval μ (fun x ↦ c⁻¹ * feynmanKacBackwardRaw M G i t μ f x)| := by
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  have hηG := measureEval_feynmanKacCompPotential_pos hreg hit η
  rw [measureEval_feynmanKacSemigroup_eq_boltzmannGibbs hreg hit η hf,
    measureEval_feynmanKacSemigroup_eq_boltzmannGibbs hreg hit μ hf,
    measureEval_boltzmannGibbs_sub (isBoundedMeasurable_feynmanKacCompPotential hreg hit)
      (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le) hηG
      (measureEval_feynmanKacCompPotential_pos hreg hit μ)
      (isBoundedMeasurable_kernelMarkovOp _ hf)]
  change |(1 / measureEval η (feynmanKacCompPotential M G i t)) *
      (measureEval η (feynmanKacBackwardRaw M G i t μ f) -
        measureEval μ (feynmanKacBackwardRaw M G i t μ f))| = _
  rw [measureEval_const_mul, measureEval_const_mul, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos (one_div_pos.mpr hηG), abs_of_pos (inv_pos.mpr hc), ← mul_assoc]
  congr 1; field_simp [hc.ne']
private lemma feynmanKacBackward_ite_pos {α : Type*} {P : Prop} [Decidable P] (hP : P)
    (g : α → ℝ) : (fun x ↦ if P then g x else 0) = g := funext fun _ ↦ ite_eq_left hP
private lemma feynmanKacBackward_ite_neg {α : Type*} {P : Prop} [Decidable P] (hP : ¬ P)
    (g : α → ℝ) : (fun x ↦ if P then g x else 0) = 0 := funext fun _ ↦ ite_eq_right hP
private lemma abs_sub_le_scaled_backward (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ}
    (hit : i ≤ t) (η μ : Measure (E i)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {f : E t → ℝ} (hf : IsBoundedMeasurable f) {S c : ℝ} (hc : 0 < S → 0 < c) (hS0 : 0 ≤ S)
    (hzero : S = 0 → dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
      oscNorm (feynmanKacCompPotential M G i t) = 0) :
    |measureEval (feynmanKacSemigroup M G i t η) f -
        measureEval (feynmanKacSemigroup M G i t μ) f| ≤
      (c / measureEval η (feynmanKacCompPotential M G i t)) *
        |measureEval η (fun x ↦ if 0 < S then c⁻¹ * feynmanKacBackwardRaw M G i t μ f x else 0) -
          measureEval μ (fun x ↦ if 0 < S then c⁻¹ * feynmanKacBackwardRaw M G i t μ f x
            else 0)| := by
  by_cases hS : 0 < S
  · rw [feynmanKacBackward_ite_pos hS, abs_sub_eq_scaled_raw hreg hit η μ hf (hc hS)]
  · have hEq0 := hzero (le_antisymm (not_lt.mp hS) hS0)
    have hst := abs_measureEval_feynmanKacSemigroup_sub_le hreg hit η μ hf
    rw [show (oscNorm (feynmanKacCompPotential M G i t) /
        measureEval η (feynmanKacCompPotential M G i t)) *
        dobrushinCoeff (feynmanKacMarkovKernel M G i t) =
        (dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
          oscNorm (feynmanKacCompPotential M G i t)) /
          measureEval η (feynmanKacCompPotential M G i t) by ring,
      hEq0, zero_div, zero_mul, zero_mul] at hst
    rw [le_antisymm hst (abs_nonneg _), feynmanKacBackward_ite_neg hS, measureEval_zero_right,
      measureEval_zero_right, sub_self, abs_zero, mul_zero]

/-- Centering property: $\mu(h^{\mathrm{osc}}_{i,t,\mu,f}) = 0$. -/
theorem measureEval_feynmanKacBackwardOsc_eq_zero (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (μ : Measure (E i)) [IsProbabilityMeasure μ] {f : E t → ℝ}
    (hf : IsBoundedMeasurable f) : measureEval μ (feynmanKacBackwardOsc M G i t μ f) = 0 :=
  measureEval_feynmanKacBackward_ite_eq_zero hreg hit μ hf _
/-- Unit-oscillation preservation: $f \in \mathrm{Osc}_1(E_t)$ implies
$h^{\mathrm{osc}}_{i,t,\mu,f} \in \mathrm{Osc}_1(E_i)$. -/
theorem memOscOne_feynmanKacBackwardOsc (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (μ : Measure (E i)) [IsProbabilityMeasure μ] {f : E t → ℝ}
    (hf : MemOscOne f) : MemOscOne (feynmanKacBackwardOsc M G i t μ f) := by
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  let S := dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
    oscNorm (feynmanKacCompPotential M G i t)
  by_cases hS : 0 < S
  · rw [show feynmanKacBackwardOsc M G i t μ f = _ from feynmanKacBackward_ite_pos hS _,
      memOscOne_iff]
    refine ⟨(isBoundedMeasurable_feynmanKacBackwardRaw hreg hit μ hf.1).const_mul _, ?_⟩
    rw [osc_const_mul, abs_of_pos (inv_pos.mpr hS)]
    have h1 := osc_mul_sub_measureEval_boltzmannGibbs_le
      (isBoundedMeasurable_feynmanKacCompPotential hreg hit)
      (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le)
      (measureEval_feynmanKacCompPotential_pos hreg hit μ)
      (isBoundedMeasurable_kernelMarkovOp (feynmanKacMarkovKernel M G i t) hf.1)
    have h2 := (osc_kernelMarkovOp_le (feynmanKacMarkovKernel M G i t) hf.1).trans
      ((mul_le_mul_of_nonneg_left hf.2 (dobrushinCoeff_nonneg _)).trans_eq (mul_one _))
    exact (mul_le_mul_of_nonneg_left
      ((h1.trans (mul_le_mul_of_nonneg_left h2 (oscNorm_nonneg _))).trans_eq (mul_comm _ _))
      (inv_nonneg.mpr hS.le)).trans_eq (inv_mul_cancel₀ hS.ne')
  · rw [show feynmanKacBackwardOsc M G i t μ f = 0 from feynmanKacBackward_ite_neg hS _]
    exact memOscOne_const 0
/-- Weak-sense oscillation error propagation bound. -/
theorem abs_measureEval_feynmanKacSemigroup_sub_le_backwardOsc (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η μ : Measure (E i)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {f : E t → ℝ} (hf : IsBoundedMeasurable f) :
    |measureEval (feynmanKacSemigroup M G i t η) f -
        measureEval (feynmanKacSemigroup M G i t μ) f| ≤
      dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
        (oscNorm (feynmanKacCompPotential M G i t) /
          measureEval η (feynmanKacCompPotential M G i t)) *
        |measureEval η (feynmanKacBackwardOsc M G i t μ f) -
          measureEval μ (feynmanKacBackwardOsc M G i t μ f)| :=
  (abs_sub_le_scaled_backward hreg hit η μ hf id
    (mul_nonneg (dobrushinCoeff_nonneg _) (oscNorm_nonneg _)) id).trans_eq (by
      rw [mul_div_assoc]; rfl)
/-- Infimum-ratio refinement of the weak-sense oscillation propagation bound. -/
theorem abs_measureEval_feynmanKacSemigroup_sub_le_backwardOsc_sInf
    (hreg : IsRegularFeynmanKac η₀ M G) {i t : ℕ} (hit : i ≤ t)
    (η μ : Measure (E i)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {f : E t → ℝ} (hf : IsBoundedMeasurable f) :
    |measureEval (feynmanKacSemigroup M G i t η) f -
        measureEval (feynmanKacSemigroup M G i t μ) f| ≤
      dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
        (supNorm (feynmanKacCompPotential M G i t) /
          measureEval η (feynmanKacCompPotential M G i t)) *
        (2 - sInf (Set.range (feynmanKacCompPotential M G i t)) /
          supNorm (feynmanKacCompPotential M G i t)) *
        |measureEval η (feynmanKacBackwardOsc M G i t μ f) -
          measureEval μ (feynmanKacBackwardOsc M G i t μ f)| :=
  (abs_measureEval_feynmanKacSemigroup_sub_le_backwardOsc hreg hit η μ hf).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (oscNorm_compPotential_div_le hreg hit η) (dobrushinCoeff_nonneg _))
      (abs_nonneg _)).trans_eq (by ring))
/-- Bounded measurability of `feynmanKacBackwardSup`. -/
theorem isBoundedMeasurable_feynmanKacBackwardSup (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (μ : Measure (E i)) {f : E t → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (feynmanKacBackwardSup M G i t μ f) := by
  by_cases hS : 0 < dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
      supNorm (feynmanKacCompPotential M G i t)
  · rw [show feynmanKacBackwardSup M G i t μ f = _ from feynmanKacBackward_ite_pos hS _]
    exact (isBoundedMeasurable_feynmanKacBackwardRaw hreg hit μ hf).const_mul _
  · rw [show feynmanKacBackwardSup M G i t μ f = 0 from feynmanKacBackward_ite_neg hS _]
    exact isBoundedMeasurable_zero
/-- Centering property: $\mu(h^{\mathrm{sup}}_{i,t,\mu,f}) = 0$. -/
theorem measureEval_feynmanKacBackwardSup_eq_zero (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (μ : Measure (E i)) [IsProbabilityMeasure μ] {f : E t → ℝ}
    (hf : IsBoundedMeasurable f) : measureEval μ (feynmanKacBackwardSup M G i t μ f) = 0 :=
  measureEval_feynmanKacBackward_ite_eq_zero hreg hit μ hf _
/-- Supremum-norm preservation: $\|f\|_\infty \le 1$ implies
$\|h^{\mathrm{sup}}_{i,t,\mu,f}\|_\infty \le 1$. -/
theorem supNorm_feynmanKacBackwardSup_le_one (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (μ : Measure (E i)) [IsProbabilityMeasure μ] {f : E t → ℝ}
    (hf : IsBoundedMeasurable f) (hsup : supNorm f ≤ 1) :
    supNorm (feynmanKacBackwardSup M G i t μ f) ≤ 1 := by
  have := isMarkovKernel_feynmanKacMarkovKernel hreg hit
  let S := dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
    supNorm (feynmanKacCompPotential M G i t)
  by_cases hS : 0 < S
  · rw [show feynmanKacBackwardSup M G i t μ f = _ from feynmanKacBackward_ite_pos hS _,
      supNorm_const_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * S))]
    have h1 := supNorm_mul_sub_measureEval_boltzmannGibbs_le
      (isBoundedMeasurable_feynmanKacCompPotential hreg hit)
      (fun x ↦ (feynmanKacCompPotential_pos hreg hit x).le)
      (measureEval_feynmanKacCompPotential_pos hreg hit μ)
      (isBoundedMeasurable_kernelMarkovOp (feynmanKacMarkovKernel M G i t) hf)
    have h2 := (osc_kernelMarkovOp_le (feynmanKacMarkovKernel M G i t) hf).trans
      (mul_le_mul_of_nonneg_left ((osc_le_two_mul_supNorm hf.bddAbove_abs).trans
        ((mul_le_mul_of_nonneg_left hsup zero_le_two).trans_eq (mul_one _)))
        (dobrushinCoeff_nonneg _))
    exact (mul_le_mul_of_nonneg_left
      ((h1.trans (mul_le_mul_of_nonneg_left h2 (supNorm_nonneg _))).trans_eq
        (by dsimp only [S]; ring))
      (inv_nonneg.mpr (by positivity))).trans_eq (inv_mul_cancel₀ (by positivity : 2 * S ≠ 0))
  · rw [show feynmanKacBackwardSup M G i t μ f = 0 from feynmanKacBackward_ite_neg hS _,
      supNorm_zero]; exact zero_le_one
/-- Weak-sense supremum error propagation bound. -/
theorem abs_measureEval_feynmanKacSemigroup_sub_le_backwardSup (hreg : IsRegularFeynmanKac η₀ M G)
    {i t : ℕ} (hit : i ≤ t) (η μ : Measure (E i)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {f : E t → ℝ} (hf : IsBoundedMeasurable f) :
    |measureEval (feynmanKacSemigroup M G i t η) f -
        measureEval (feynmanKacSemigroup M G i t μ) f| ≤
      dobrushinCoeff (feynmanKacMarkovKernel M G i t) *
        (2 * supNorm (feynmanKacCompPotential M G i t) /
          measureEval η (feynmanKacCompPotential M G i t)) *
        |measureEval η (feynmanKacBackwardSup M G i t μ f) -
          measureEval μ (feynmanKacBackwardSup M G i t μ f)| := by
  have : Nonempty (E i) := nonempty_of_isProbabilityMeasure η
  exact (abs_sub_le_scaled_backward hreg hit η μ hf (mul_pos zero_lt_two)
    (mul_nonneg (dobrushinCoeff_nonneg _) (supNorm_nonneg _)) fun h0 ↦ by
      rw [(mul_eq_zero.mp h0).resolve_right (supNorm_feynmanKacCompPotential_pos hreg hit).ne',
        zero_mul]).trans_eq (by
      congr 1; ring)
/-- Uniform weak-sense one-term error propagation bound under uniform mixing and potentials. -/
theorem abs_measureEval_feynmanKacSemigroup_sub_le_backwardOsc_uniform
    (hreg : IsRegularFeynmanKac η₀ M G) {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε)
    (hpot : HasUniformPotentialRatio G δ) {i t : ℕ} (hit : i ≤ t)
    (η μ : Measure (E i)) [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {f : E t → ℝ} (hf : IsBoundedMeasurable f) :
    |measureEval (feynmanKacSemigroup M G i t η) f -
        measureEval (feynmanKacSemigroup M G i t μ) f| ≤
      (1 - ε ^ 2 * δ ^ (m - 1)) ^ ((t - i) / m) * ((2 - ε * δ ^ m) / (ε * δ ^ m)) *
        |measureEval η (feynmanKacBackwardOsc M G i t μ f) -
          measureEval μ (feynmanKacBackwardOsc M G i t μ f)| := by
  have h3 := oscNorm_feynmanKacCompPotential_div_measureEval_le hreg hmix hpot hit η
  rw [show 2 * ε⁻¹ * δ⁻¹ ^ m - 1 = (2 - ε * δ ^ m) / (ε * δ ^ m) by
    have hεne := hmix.2.1.ne'; have hδne := hpot.1.ne'; rw [inv_pow]; field_simp [hεne, hδne]] at h3
  exact (abs_measureEval_feynmanKacSemigroup_sub_le_backwardOsc hreg hit η μ hf).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul
      (dobrushinCoeff_feynmanKacMarkovKernel_le hreg hmix hpot hit) h3
      (div_nonneg (oscNorm_nonneg _) (measureEval_feynmanKacCompPotential_pos hreg hit η).le)
      (pow_nonneg (sub_nonneg.mpr
        (mul_pow_le_one hmix.2.1.le hmix.2.2.1 hpot.1.le hpot.2.1 2 (m - 1))) _)) (abs_nonneg _))
/-- Telescoping weak-sense error propagation bound under uniform $m$-step mixing and potential
ratios. -/
theorem abs_measureEval_sub_feynmanKacFlow_le_sum_backwardOsc_uniform
    (hreg : IsRegularFeynmanKac η₀ M G) {m : ℕ} {ε δ : ℝ} (hmix : IsUniformMixing M m ε)
    (hpot : HasUniformPotentialRatio G δ) (ηN : ∀ s, Measure (E s))
    [∀ s, IsProbabilityMeasure (ηN s)] (t : ℕ) {h : E t → ℝ} (hh : IsBoundedMeasurable h) :
    |measureEval (ηN t) h - measureEval (feynmanKacFlow η₀ M G t) h| ≤
      ((2 - ε * δ ^ m) / (ε * δ ^ m)) *
        ∑ i ∈ Finset.range (t + 1),
          (1 - ε ^ 2 * δ ^ (m - 1)) ^ ((t - i) / m) *
            |measureEval (ηN i)
                (feynmanKacBackwardOsc M G i t (feynmanKacPredRef η₀ M G ηN i) h) -
              measureEval (feynmanKacPredRef η₀ M G ηN i)
                (feynmanKacBackwardOsc M G i t (feynmanKacPredRef η₀ M G ηN i) h)| := by
  rw [measureEval_sub_feynmanKacFlow_eq_sum η₀ M G ηN t h, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have := isProbabilityMeasure_feynmanKacPredRef hreg ηN i
  exact (abs_measureEval_feynmanKacSemigroup_sub_le_backwardOsc_uniform hreg hmix hpot
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _ _ hh).trans_eq (by ring)
end BackwardTestFunctions

end ProbabilityTheory
