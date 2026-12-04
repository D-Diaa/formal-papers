module

public import PaperLib.LinearAlgebra.Matrix.MetzlerIrreducible
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.QuasiStationary.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.OrderClosed

/-!
# Conditional Forward Kolmogorov Equation and Metzler Semigroup Limits

Dynamical and semigroup foundations for continuous-time Markov chains (CTMCs) on a finite state
space `S` with forward Kolmogorov column-master matrix `Q = Gᵀ` (`G.IsMarkovGenerator`) and
absorbing state `s₀ : S`:

1. **Conditional forward Kolmogorov differential equation**: differentiation of
   `u ↦ condDist s₀ (P u) s` along trajectories of `P' = Q *ᵥ P`
   (`hasDerivAt_condDist_of_hasDerivAt`, `condDist_deriv_rhs_eq_of_isAbsorbingState`,
   `hasDerivAt_condDist_of_isAbsorbingState`, `hasDerivAt_condDist_self`,
   `hasDerivAt_exp_smul_mulVec`).
2. **Survival positivity and transient semigroup reduction**: strict sub-unit absorption
   probability `(NormedSpace.exp (t • Q) *ᵥ P₀) s₀ < 1` for all `t ≥ 0` whenever `P₀ s₀ < 1`
   (`exp_smul_transpose_mulVec_absorbing_lt_one`), nonnegativity and mass conservation
   (`exp_smul_transpose_mulVec_nonneg`, `sum_exp_smul_transpose_mulVec_eq`), and restriction of
   `NormedSpace.exp (t • Q)` to `transientSubmatrix s₀ Q` (`transientSubmatrix_exp_smul_mulVec`).
3. **Continuous-time Metzler semigroup limit**: convergence of
   `NormedSpace.exp (t • (A + (-spectralAbscissa A) • 1))` to `hA.perronProjection` as `t → ∞` for
   every Metzler-irreducible matrix `A` (`tendsto_exp_smul_sub_spectralAbscissa`).
4. **Two-state absorbing and non-absorbing witnesses**: `twoStateAbsorbingGenerator` (positive
   transient-irreducible witness and full-space reducibility witness) and
   `not_isAbsorbingState_flipGeneratorFinTwo` (non-absorbing sharpness witness).

## Main declarations

* `ProbabilityTheory.hasDerivAt_condDist_of_hasDerivAt`,
  `ProbabilityTheory.condDist_deriv_rhs_eq_of_isAbsorbingState`,
  `ProbabilityTheory.hasDerivAt_condDist_of_isAbsorbingState`,
  `ProbabilityTheory.hasDerivAt_condDist_self`,
  `ProbabilityTheory.hasDerivAt_exp_smul_mulVec`.
* `ProbabilityTheory.exp_smul_transpose_mulVec_absorbing_lt_one`,
  `ProbabilityTheory.exp_smul_transpose_mulVec_nonneg`,
  `ProbabilityTheory.sum_exp_smul_transpose_mulVec_eq`,
  `ProbabilityTheory.transientSubmatrix_exp_smul_mulVec`.
* `ProbabilityTheory.tendsto_exp_smul_sub_spectralAbscissa`.
* `ProbabilityTheory.twoStateAbsorbingGenerator`,
  `ProbabilityTheory.twoStateAbsorbingGenerator_def`,
  `ProbabilityTheory.twoStateAbsorbingGenerator_apply`,
  `ProbabilityTheory.isMarkovGenerator_twoStateAbsorbingGenerator`,
  `ProbabilityTheory.isAbsorbingState_twoStateAbsorbingGenerator`,
  `ProbabilityTheory.isMetzlerIrreducible_transientSubmatrix_twoStateAbsorbingGenerator`,
  `ProbabilityTheory.spectralAbscissa_transientSubmatrix_twoStateAbsorbingGenerator`,
  `ProbabilityTheory.not_isMetzlerIrreducible_twoStateAbsorbingGenerator`,
  `ProbabilityTheory.not_isAbsorbingState_flipGeneratorFinTwo`.
-/

public section

open Filter Finset Matrix
open PaperLib.Matrix (IsMetzlerIrreducible spectralAbscissa metzlerShiftBound
  isMetzlerIrreducible_add_smul_one_iff spectralAbscissa_add_smul_one
  metzlerShiftBound_def lt_add_metzlerShiftBound)
open scoped Topology

namespace ProbabilityTheory

private lemma continuous_finset_sum_aux {ι X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_aux {ι α M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {l : Filter α}
    (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Conditional forward Kolmogorov differential equation -/

section ConditionalODE

/-- **Conditional forward Kolmogorov ODE**: if `P : ℝ → S → ℝ` satisfies
`HasDerivAt P (Q *ᵥ P t) t` and `P t s₀ ≠ 1`, then at every transient state `s ≠ s₀` the
conditioned coordinate `u ↦ condDist s₀ (P u) s` is differentiable at `t` with derivative
`(Q *ᵥ P t) s / (1 - P t s₀) + P t s * (Q *ᵥ P t) s₀ / (1 - P t s₀) ^ 2`. -/
theorem hasDerivAt_condDist_of_hasDerivAt {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} {P : ℝ → S → ℝ} {t : ℝ}
    (hP : HasDerivAt P (Q *ᵥ P t) t) (ht : P t s₀ ≠ 1) {s : S} (hs : s ≠ s₀) :
    HasDerivAt (fun u ↦ condDist s₀ (P u) s)
      ((Q *ᵥ P t) s / (1 - P t s₀) + P t s * (Q *ᵥ P t) s₀ / (1 - P t s₀) ^ 2) t := by
  have hPs : HasDerivAt (fun u ↦ P u s) ((Q *ᵥ P t) s) t := (hasDerivAt_pi.mp hP) s
  have hPs₀ : HasDerivAt (fun u ↦ P u s₀) ((Q *ᵥ P t) s₀) t := (hasDerivAt_pi.mp hP) s₀
  have hden : HasDerivAt (fun u ↦ 1 - P u s₀) (-(Q *ᵥ P t) s₀) t := hPs₀.const_sub 1
  have hne : 1 - P t s₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  have hdiv := hPs.div hden hne
  convert hdiv using 1
  · ext u; exact condDist_apply_of_ne s₀ (P u) hs
  · field_simp [hne]; ring

/-- Algebraic rewrite of the conditional Kolmogorov derivative under `IsAbsorbingState s₀ Q`. -/
theorem condDist_deriv_rhs_eq_of_isAbsorbingState {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} (hQ : IsAbsorbingState s₀ Q)
    (p : S → ℝ) (hp : p s₀ ≠ 1) {s : S} (hs : s ≠ s₀) :
    (Q *ᵥ p) s / (1 - p s₀) + p s * (Q *ᵥ p) s₀ / (1 - p s₀) ^ 2 =
      (Q *ᵥ condDist s₀ p) s + condDist s₀ p s * (Q *ᵥ condDist s₀ p) s₀ := by
  have hsmul : (1 - p s₀) • (Q *ᵥ condDist s₀ p) = Q *ᵥ p :=
    smul_mulVec_condDist_eq hQ hp
  have hs_eq : (Q *ᵥ p) s = (1 - p s₀) * (Q *ᵥ condDist s₀ p) s := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hsmul s).symm
  have hs₀_eq : (Q *ᵥ p) s₀ = (1 - p s₀) * (Q *ᵥ condDist s₀ p) s₀ := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hsmul s₀).symm
  have hne : 1 - p s₀ ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [hs_eq, hs₀_eq, condDist_apply_of_ne s₀ p hs]
  field_simp [hne]

/-- **Absorbing conditional forward Kolmogorov ODE**: under `IsAbsorbingState s₀ Q`, if
`HasDerivAt P (Q *ᵥ P t) t` and `P t s₀ ≠ 1`, then for every `s ≠ s₀`,
`u ↦ condDist s₀ (P u) s` has derivative
`(Q *ᵥ condDist s₀ (P t)) s + condDist s₀ (P t) s * (Q *ᵥ condDist s₀ (P t)) s₀` at `t`. -/
theorem hasDerivAt_condDist_of_isAbsorbingState {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} (hQ : IsAbsorbingState s₀ Q) {P : ℝ → S → ℝ} {t : ℝ}
    (hP : HasDerivAt P (Q *ᵥ P t) t) (ht : P t s₀ ≠ 1) {s : S} (hs : s ≠ s₀) :
    HasDerivAt (fun u ↦ condDist s₀ (P u) s)
      ((Q *ᵥ condDist s₀ (P t)) s +
        condDist s₀ (P t) s * (Q *ᵥ condDist s₀ (P t)) s₀) t := by
  rw [← condDist_deriv_rhs_eq_of_isAbsorbingState hQ (P t) ht hs]
  exact hasDerivAt_condDist_of_hasDerivAt hP ht hs

/-- At the absorbing state `s₀`, `u ↦ condDist s₀ (P u) s₀` is identically `0` and has derivative
`0`. -/
theorem hasDerivAt_condDist_self {S : Type*} [DecidableEq S]
    (s₀ : S) (P : ℝ → S → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ condDist s₀ (P u) s₀) 0 t := by
  simpa [condDist_self] using hasDerivAt_const t (0 : ℝ)

/-- Column-vector forward Kolmogorov equation for the matrix exponential flow
`u ↦ NormedSpace.exp (u • Q) *ᵥ P₀`. -/
theorem hasDerivAt_exp_smul_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (P₀ : S → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) *ᵥ P₀)
      (Q *ᵥ (NormedSpace.exp (t • Q) *ᵥ P₀)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ ↦
    HasDerivAt.mul_const (Matrix.hasDerivAt_exp_smul_const_apply Q t i j) (P₀ j)
  convert hsum using 1
  · ext u; simp [Matrix.mulVec, dotProduct]
  · rw [Matrix.mulVec_mulVec, ← Matrix.exp_smul_mul_self Q t]; rfl

end ConditionalODE

/-! ### 2. Survival positivity and transient semigroup reduction -/

section SurvivalAndTransientSemigroup

private lemma exp_smul_transpose_eq {S : Type*} [Fintype S] [DecidableEq S]
    (G : Matrix S S ℝ) (t : ℝ) :
    NormedSpace.exp (t • Gᵀ) = (NormedSpace.exp (t • G))ᵀ := by
  rw [← Matrix.transpose_smul]
  exact Matrix.exp_transpose (t • G)

/-- **Survival positivity**: if `G` is a Markov generator, `Q = Gᵀ`, and `P₀` is a probability
distribution on `S` with `P₀ s₀ < 1`, then for every `t ≥ 0`,
`(NormedSpace.exp (t • Q) *ᵥ P₀) s₀ < 1`. -/
theorem exp_smul_transpose_mulVec_absorbing_lt_one {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    {P₀ : S → ℝ} (hP₀_nn : ∀ s, 0 ≤ P₀ s) (hP₀_sum : ∑ s, P₀ s = 1) (hP₀_lt : P₀ s₀ < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • Q) *ᵥ P₀) s₀ < 1 := by
  subst hQ
  have hne : Nonempty S := ⟨s₀⟩
  set M : Matrix S S ℝ := NormedSpace.exp (t • G)
  have hM_sto : IsStochasticMatrix M := Matrix.isStochasticMatrix_exp_smul hG ht
  have hM_diag_pos : ∀ i : S, 0 < M i i := by
    intro i
    let Λ : ℝ := G.maxDepartureRate + 1
    have hΛ_pos : 0 < Λ := by
      linarith [Matrix.maxDepartureRate_nonneg hG.isMetzler (S := S)]
    have hbound : ∀ k : S, Matrix.departureRate G k ≤ Λ := fun k ↦
      (Matrix.departureRate_le_maxDepartureRate G k).trans (le_add_of_nonneg_right zero_le_one)
    let f : ℕ → ℝ := fun n ↦
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
        (Matrix.uniformizedChain G Λ ^ n) i i
    have hf_sum : HasSum f (M i i) :=
      Matrix.hasSum_exp_smul_uniformizedChain_apply G hΛ_pos.ne' t i i
    have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦
      mul_nonneg
        (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (pow_nonneg (mul_nonneg hΛ_pos.le ht) n) (Nat.cast_nonneg _)))
        ((Matrix.isStochasticMatrix_uniformizedChain_pow hG hΛ_pos hbound n).nonneg i i)
    have hf0_le : f 0 ≤ M i i := le_hasSum hf_sum 0 fun n _ ↦ hf_nn n
    have hf0_pos : 0 < f 0 := by simp [f, Real.exp_pos]
    exact hf0_pos.trans_le hf0_le
  have hex_pos : ∃ i₁ : S, i₁ ≠ s₀ ∧ 0 < P₀ i₁ := by
    by_contra h
    push Not at h
    have hsum0 : ∑ i : S, P₀ i = P₀ s₀ :=
      Finset.sum_eq_single s₀ (fun i _ hi ↦ le_antisymm (h i hi) (hP₀_nn i))
        fun hs₀ ↦ False.elim (hs₀ (Finset.mem_univ s₀))
    linarith
  obtain ⟨i₁, hi₁_ne, hi₁_pos⟩ := hex_pos
  have hM_i₁_lt : M i₁ s₀ < 1 := by
    have hsum2 : M i₁ s₀ + M i₁ i₁ ≤ ∑ j : S, M i₁ j := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({s₀, i₁} : Finset S)) fun j _ _ ↦ hM_sto.nonneg i₁ j
      rwa [Finset.sum_pair hi₁_ne.symm] at hle
    rw [hM_sto.row_sum i₁] at hsum2
    linarith [hM_diag_pos i₁]
  have hM_le_one : ∀ i : S, M i s₀ ≤ 1 := fun i ↦ by
    rw [← hM_sto.row_sum i]
    exact Finset.single_le_sum (fun j _ ↦ hM_sto.nonneg i j) (Finset.mem_univ s₀)
  have hdiff_pos : 0 < 1 - (Mᵀ *ᵥ P₀) s₀ := by
    have hsub_eq : 1 - (Mᵀ *ᵥ P₀) s₀ = ∑ i : S, (1 - M i s₀) * P₀ i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sub_mul, one_mul,
        Finset.sum_sub_distrib, hP₀_sum]
    rw [hsub_eq]
    have hsingle := Finset.single_le_sum (f := fun i : S ↦ (1 - M i s₀) * P₀ i)
      (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hM_le_one i)) (hP₀_nn i)) (Finset.mem_univ i₁)
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hM_i₁_lt) hi₁_pos) hsingle
  rw [exp_smul_transpose_eq]
  linarith

/-- Nonnegativity of `NormedSpace.exp (t • Q) *ᵥ P₀` for `t ≥ 0` when `Q = Gᵀ` with
`G.IsMarkovGenerator` and `0 ≤ P₀`. -/
theorem exp_smul_transpose_mulVec_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    {P₀ : S → ℝ} (hP₀_nn : ∀ s, 0 ≤ P₀ s) {t : ℝ} (ht : 0 ≤ t) (s : S) :
    0 ≤ (NormedSpace.exp (t • Q) *ᵥ P₀) s := by
  subst hQ
  rw [exp_smul_transpose_eq, Matrix.mulVec, dotProduct]
  have hM := Matrix.isStochasticMatrix_exp_smul hG ht
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.transpose_apply]
  exact mul_nonneg (hM.nonneg i s) (hP₀_nn i)

/-- Conservation of total mass under `NormedSpace.exp (t • Q) *ᵥ P₀` when `Q = Gᵀ` with
`G.IsMarkovGenerator`. -/
theorem sum_exp_smul_transpose_mulVec_eq {S : Type*} [Fintype S] [DecidableEq S]
    {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ) (P₀ : S → ℝ) (t : ℝ) :
    ∑ s, (NormedSpace.exp (t • Q) *ᵥ P₀) s = ∑ s, P₀ s := by
  subst hQ
  rw [exp_smul_transpose_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, Matrix.sum_exp_smul_row_eq_one hG.row_sum t i, one_mul]

private lemma transientSubmatrix_pow_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} (hQ : IsAbsorbingState s₀ Q) (v : S → ℝ) (k : ℕ)
    (i : {s : S // s ≠ s₀}) :
    ((transientSubmatrix s₀ Q ^ k) *ᵥ (v ∘ Subtype.val)) i = ((Q ^ k) *ᵥ v) i.1 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec,
      ← transientSubmatrix_mulVec_of_isAbsorbingState hQ (Q ^ k *ᵥ v) i]
    exact congrFun (congrArg (transientSubmatrix s₀ Q *ᵥ ·) (funext fun j ↦ ih j)) i

/-- When `s₀` is absorbing for `Q`, the transient coordinates of `NormedSpace.exp (t • Q) *ᵥ v`
coincide with `NormedSpace.exp (t • transientSubmatrix s₀ Q) *ᵥ (v ∘ Subtype.val)` for all
`t : ℝ` and `v : S → ℝ`. -/
theorem transientSubmatrix_exp_smul_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} (hQ : IsAbsorbingState s₀ Q) (v : S → ℝ) (t : ℝ)
    (i : {s : S // s ≠ s₀}) :
    (NormedSpace.exp (t • transientSubmatrix s₀ Q) *ᵥ (v ∘ Subtype.val)) i =
      (NormedSpace.exp (t • Q) *ᵥ v) i.1 := by
  open scoped Matrix.Norms.Operator in
  let evalQ : Matrix S S ℝ →+ ℝ :=
    { toFun := fun A ↦ (A *ᵥ v) i.1
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec] }
  let evalT : Matrix {s : S // s ≠ s₀} {s : S // s ≠ s₀} ℝ →+ ℝ :=
    { toFun := fun A ↦ (A *ᵥ (v ∘ Subtype.val)) i
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec] }
  have hcontQ : Continuous evalQ :=
    continuous_finset_sum_aux Finset.univ fun j _ ↦
      (continuous_apply_apply i.1 j).mul continuous_const
  have hcontT : Continuous evalT :=
    continuous_finset_sum_aux Finset.univ fun j _ ↦
      (continuous_apply_apply i j).mul continuous_const
  have hsumT : HasSum
      (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) *
        ((transientSubmatrix s₀ Q ^ k) *ᵥ (v ∘ Subtype.val)) i)
      ((NormedSpace.exp (t • transientSubmatrix s₀ Q) *ᵥ (v ∘ Subtype.val)) i) := by
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
      (t • transientSubmatrix s₀ Q)).map evalT hcontT).congr_fun fun k ↦ ?_
    simp only [evalT, Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_pow,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hsumQ : HasSum
      (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) * ((Q ^ k) *ᵥ v) i.1)
      ((NormedSpace.exp (t • Q) *ᵥ v) i.1) := by
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
      (t • Q)).map evalQ hcontQ).congr_fun fun k ↦ ?_
    simp only [evalQ, Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_pow,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine hsumT.unique (hsumQ.congr_fun fun k ↦ ?_)
  rw [transientSubmatrix_pow_mulVec hQ v k i]

end SurvivalAndTransientSemigroup

/-! ### 3. Continuous-time irreducible Metzler semigroup limit -/

section MetzlerSemigroupLimit

/-- For any Metzler-irreducible matrix `A`,
`NormedSpace.exp (t • (A + (-spectralAbscissa A) • 1))` converges entrywise and in the product
topology to `hA.perronProjection` as `t → ∞`. -/
theorem tendsto_exp_smul_sub_spectralAbscissa {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsMetzlerIrreducible A) :
    Tendsto
      (fun t : ℝ ↦ NormedSpace.exp (t • (A + (-spectralAbscissa A) • (1 : Matrix n n ℝ))))
      atTop (𝓝 hA.perronProjection) := by
  have hne : Nonempty n := hA.nonempty
  let M : Matrix n n ℝ := A + (-spectralAbscissa A) • (1 : Matrix n n ℝ)
  have hM_irr : IsMetzlerIrreducible M :=
    (isMetzlerIrreducible_add_smul_one_iff A (-spectralAbscissa A)).mpr hA
  have hM_spec : spectralAbscissa M = 0 := by
    rw [spectralAbscissa_add_smul_one, add_neg_cancel]
  set Λ : ℝ := metzlerShiftBound M with hΛ_def
  have hΛ_pos : 0 < Λ := by
    rw [hΛ_def, metzlerShiftBound_def]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : n ↦ max (-M i i) 0)
      fun i _ ↦ le_max_right (-M i i) 0]
  let B : Matrix n n ℝ := M + Λ • (1 : Matrix n n ℝ)
  have hB_irr : B.IsIrreducible :=
    hM_irr.isIrreducible_add_smul_one (lt_add_metzlerShiftBound M)
  have hB_prim : B.IsPrimitive :=
    hM_irr.isPrimitive_add_smul_one (lt_add_metzlerShiftBound M)
  have hB_root : B.perronRoot = Λ := by
    have hs := hM_irr.spectralAbscissa_eq_perronRoot_sub hB_irr
    linarith
  have hU_eq : (B.perronRoot)⁻¹ • B = Matrix.uniformizedChain M Λ := by
    rw [hB_root, Matrix.uniformizedChain_def]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [B, mul_add, inv_mul_cancel₀ hΛ_pos.ne', add_comm]
    · simp [B, hij]
  have hP_eq : hB_irr.perronProjection = hA.perronProjection := by
    obtain ⟨v, w, hv, hw, hAv, hAw, hwv, hP⟩ := hA.exists_normalized_eigenvectors
    have hBv : B *ᵥ v = Λ • v := by
      have hB_eq : B = A + (Λ - spectralAbscissa A) • (1 : Matrix n n ℝ) := by
        simp only [B, M, sub_eq_add_neg, add_assoc, ← add_smul, add_comm (-spectralAbscissa A) Λ]
      rw [hB_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, ← add_smul,
        add_sub_cancel]
    have hBw : Bᵀ *ᵥ w = Λ • w := by
      have hBT_eq : Bᵀ = Aᵀ + (Λ - spectralAbscissa A) • (1 : Matrix n n ℝ) := by
        simp only [B, M, sub_eq_add_neg, add_assoc, ← add_smul, add_comm (-spectralAbscissa A) Λ,
          Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
      rw [hBT_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAw, ← add_smul,
        add_sub_cancel]
    rw [hP]
    exact (hB_irr.vecMulVec_eq_perronProjection hv hw hBv hBw hwv).symm
  let P : Matrix n n ℝ := hA.perronProjection
  let U : Matrix n n ℝ := Matrix.uniformizedChain M Λ
  have hU_lim : Tendsto (fun k : ℕ ↦ U ^ k) atTop (𝓝 P) := by
    have hlim := hB_prim.tendsto_pow_perronRoot_inv_smul
    simpa only [U, P, hU_eq, hP_eq] using hlim
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hU_ij : Tendsto (fun k : ℕ ↦ (U ^ k) i j) atTop (𝓝 (P i j)) :=
    ((continuous_apply_apply i j).tendsto P).comp hU_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hU_ij (ε / 2) (half_pos hε)
  let p : ℝ → ℕ → ℝ := fun t k ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ k / (k.factorial : ℝ))
  have hp_lim (k : ℕ) : Tendsto (fun t : ℝ ↦ p t k) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ Λ * t) atTop atTop :=
      tendsto_id.const_mul_atTop hΛ_pos
    have hpow_exp : Tendsto (fun t : ℝ ↦ (Λ * t) ^ k * Real.exp (-(Λ * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hmul
    have hdiv : Tendsto (fun t : ℝ ↦ ((Λ * t) ^ k * Real.exp (-(Λ * t))) / (k.factorial : ℝ))
        atTop (𝓝 (0 / (k.factorial : ℝ))) := hpow_exp.div_const (k.factorial : ℝ)
    rw [zero_div] at hdiv
    refine hdiv.congr fun t ↦ ?_
    simp only [p]
    ring
  let g : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range N, p t k * |(U ^ k) i j - P i j|
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hsum : Tendsto g atTop (𝓝 (∑ _ ∈ Finset.range N, (0 : ℝ))) :=
      tendsto_finset_sum_aux (Finset.range N) fun k _ ↦ by
        simpa [zero_mul] using (hp_lim k).mul tendsto_const_nhds
    simpa using hsum
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg_lim (ε / 2) (half_pos hε)
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have ht_nn : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hp_nn (k : ℕ) : 0 ≤ p t k :=
    mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (mul_nonneg hΛ_pos.le ht_nn) k) (Nat.cast_nonneg _))
  have hp_sum1 : HasSum (fun k : ℕ ↦ p t k) 1 := by
    have h :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Λ * t)).mul_left (Real.exp (-(Λ * t)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact h.congr_fun fun k ↦ by simp only [p, smul_eq_mul]; ring
  have hexp_sum : HasSum (fun k : ℕ ↦ p t k * (U ^ k) i j) (NormedSpace.exp (t • M) i j) :=
    Matrix.hasSum_exp_smul_uniformizedChain_apply M hΛ_pos.ne' t i j
  have hP_sum : HasSum (fun k : ℕ ↦ p t k * P i j) (P i j) := by
    simpa [one_mul] using hp_sum1.mul_right (P i j)
  have hdiff_sum :
      HasSum (fun k : ℕ ↦ p t k * ((U ^ k) i j - P i j))
        (NormedSpace.exp (t • M) i j - P i j) := by
    simpa [mul_sub] using hexp_sum.sub hP_sum
  have habs_le : |NormedSpace.exp (t • M) i j - P i j| ≤ g t + ε / 2 := by
    refine le_of_tendsto_of_frequently hdiff_sum.tendsto_sum_nat.abs ?_
    rw [Filter.frequently_atTop]
    intro K₀
    refine ⟨max K₀ N, le_max_left K₀ N, ?_⟩
    set K : ℕ := max K₀ N
    have hKN : N ≤ K := le_max_right K₀ N
    have hsplit : ∑ k ∈ Finset.range K, p t k * |(U ^ k) i j - P i j| =
        g t + ∑ m ∈ Finset.range (K - N), p t (N + m) * |(U ^ (N + m)) i j - P i j| := by
      have hK_eq : K = N + (K - N) := (Nat.add_sub_cancel' hKN).symm
      conv_lhs => rw [hK_eq, Finset.sum_range_add]
    have htail_le :
        ∑ m ∈ Finset.range (K - N), p t (N + m) * |(U ^ (N + m)) i j - P i j| ≤ ε / 2 := by
      have hterm : ∀ m ∈ Finset.range (K - N),
          p t (N + m) * |(U ^ (N + m)) i j - P i j| ≤ (ε / 2) * p t (N + m) := fun m _ ↦ by
        have hm_lt : |(U ^ (N + m)) i j - P i j| < ε / 2 := by
          simpa [Real.dist_eq] using hN (N + m) (Nat.le_add_right N m)
        rw [mul_comm (ε / 2)]
        exact mul_le_mul_of_nonneg_left hm_lt.le (hp_nn (N + m))
      have hsum_tail : ∑ m ∈ Finset.range (K - N), p t (N + m) ≤ 1 := by
        have hK_eq : K = N + (K - N) := (Nat.add_sub_cancel' hKN).symm
        have hle_K :
            ∑ m ∈ Finset.range (K - N), p t (N + m) ≤ ∑ k ∈ Finset.range K, p t k := by
          conv_rhs => rw [hK_eq, Finset.sum_range_add]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ hp_nn k)
        exact hle_K.trans (sum_le_hasSum (Finset.range K) (fun k _ ↦ hp_nn k) hp_sum1)
      calc
        ∑ m ∈ Finset.range (K - N), p t (N + m) * |(U ^ (N + m)) i j - P i j|
            ≤ ∑ m ∈ Finset.range (K - N), (ε / 2) * p t (N + m) := Finset.sum_le_sum hterm
        _ = (ε / 2) * ∑ m ∈ Finset.range (K - N), p t (N + m) := (Finset.mul_sum _ _ _).symm
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hsum_tail (half_pos hε).le
        _ = ε / 2 := mul_one _
    calc
      |∑ k ∈ Finset.range K, p t k * ((U ^ k) i j - P i j)|
          ≤ ∑ k ∈ Finset.range K, |p t k * ((U ^ k) i j - P i j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range K, p t k * |(U ^ k) i j - P i j| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hp_nn k)]
      _ = g t + ∑ m ∈ Finset.range (K - N), p t (N + m) * |(U ^ (N + m)) i j - P i j| := hsplit
      _ ≤ g t + ε / 2 := add_le_add_right htail_le (g t)
  have hg_lt : g t < ε / 2 := by
    have hdist := hT₀ t ht₀
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self (g t)).trans_lt hdist
  rw [Real.dist_eq]
  linarith

end MetzlerSemigroupLimit

/-! ### 4. Two-state absorbing and non-absorbing generator witnesses -/

section Witnesses

/-- Canonical two-state absorbing CTMC generator on `Fin 2` with absorbing state `0` and
absorption rate `α` from state `1`. -/
def twoStateAbsorbingGenerator (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![α, -α]]

/-- Definitional expansion of `ProbabilityTheory.twoStateAbsorbingGenerator`. -/
theorem twoStateAbsorbingGenerator_def (α : ℝ) :
    twoStateAbsorbingGenerator α = Matrix.of ![![0, 0], ![α, -α]] := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.twoStateAbsorbingGenerator`. -/
@[simp, grind =]
theorem twoStateAbsorbingGenerator_apply (α : ℝ) (i j : Fin 2) :
    twoStateAbsorbingGenerator α i j = (Matrix.of ![![0, 0], ![α, -α]]) i j := by rfl

@[instance_reducible]
private def finTwoNeZeroUnique : Unique {s : Fin 2 // s ≠ 0} where
  default := ⟨1, by decide⟩
  uniq x := Subtype.ext (by
    rcases x with ⟨x, hx⟩
    fin_cases x
    · exact absurd rfl hx
    · rfl)

/-- For `0 ≤ α`, `twoStateAbsorbingGenerator α` is a Markov generator on `Fin 2`. -/
theorem isMarkovGenerator_twoStateAbsorbingGenerator {α : ℝ} (hα : 0 ≤ α) :
    (twoStateAbsorbingGenerator α).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hα] at hij ⊢
  · fin_cases i <;> simp [Fin.sum_univ_two]

/-- State `0` is absorbing for `(twoStateAbsorbingGenerator α)ᵀ`. -/
theorem isAbsorbingState_twoStateAbsorbingGenerator (α : ℝ) :
    IsAbsorbingState (0 : Fin 2) (twoStateAbsorbingGenerator α)ᵀ := by
  rw [isAbsorbingState_iff]
  intro τ
  fin_cases τ <;> simp

/-- The transient submatrix of `(twoStateAbsorbingGenerator α)ᵀ` at `0` is Metzler-irreducible. -/
theorem isMetzlerIrreducible_transientSubmatrix_twoStateAbsorbingGenerator (α : ℝ) :
    IsMetzlerIrreducible (transientSubmatrix (0 : Fin 2) (twoStateAbsorbingGenerator α)ᵀ) := by
  let _ : Unique {s : Fin 2 // s ≠ 0} := finTwoNeZeroUnique
  refine ⟨fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)), inferInstance,
    fun s hs hsu ↦ ?_⟩
  exfalso
  obtain ⟨x, hx⟩ := hs
  apply hsu
  ext y
  exact iff_of_true (Subsingleton.elim y x ▸ hx) (Finset.mem_univ y)

/-- The transient submatrix of `(twoStateAbsorbingGenerator α)ᵀ` at `0` has spectral abscissa
`-α`. -/
theorem spectralAbscissa_transientSubmatrix_twoStateAbsorbingGenerator (α : ℝ) :
    spectralAbscissa (transientSubmatrix (0 : Fin 2) (twoStateAbsorbingGenerator α)ᵀ) = -α := by
  let _ : Unique {s : Fin 2 // s ≠ 0} := finTwoNeZeroUnique
  let Q_T := transientSubmatrix (0 : Fin 2) (twoStateAbsorbingGenerator α)ᵀ
  have hIrr := isMetzlerIrreducible_transientSubmatrix_twoStateAbsorbingGenerator α
  let δ : ℝ := α + 1
  have hdef : (default : {s : Fin 2 // s ≠ 0}) = ⟨1, by decide⟩ := rfl
  have hB :
      (Q_T + δ • (1 : Matrix {s : Fin 2 // s ≠ 0} {s : Fin 2 // s ≠ 0} ℝ)).IsIrreducible :=
    hIrr.isIrreducible_add_smul_one fun ⟨i, hi⟩ ↦ by
      fin_cases i
      · exact absurd rfl hi
      · simp [δ]
  let v : {s : Fin 2 // s ≠ 0} → ℝ := fun _ ↦ 1
  have hBv :
      (Q_T + δ • (1 : Matrix {s : Fin 2 // s ≠ 0} {s : Fin 2 // s ≠ 0} ℝ)) *ᵥ v =
        (1 : ℝ) • v := by
    ext ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · simp [Q_T, δ, v, Matrix.mulVec, dotProduct, hdef]
  have hroot := Matrix.perronRoot_eq_of_isIrreducible_mulVec hB zero_le_one
    (fun _ ↦ zero_lt_one) hBv
  have hspec := hIrr.spectralAbscissa_eq_perronRoot_sub hB
  change spectralAbscissa Q_T = -α
  rw [hspec, hroot]
  ring

/-- Full-space reducibility witness on `Fin 2`: because state `0` has zero outgoing rates, the
full `2 × 2` generator `twoStateAbsorbingGenerator α` is never Metzler-irreducible. -/
theorem not_isMetzlerIrreducible_twoStateAbsorbingGenerator (α : ℝ) :
    ¬ IsMetzlerIrreducible (twoStateAbsorbingGenerator α) := by
  intro hIrr
  have hne : ({1} : Finset (Fin 2)) ≠ Finset.univ := fun hu ↦ by
    have h0 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := hu ▸ Finset.mem_univ 0
    simp at h0
  obtain ⟨i, hi, j, hj, hij⟩ := hIrr.2.2 {1} ⟨1, Finset.mem_singleton_self 1⟩ hne
  have hj1 : j = 1 := Finset.mem_singleton.mp hj
  subst hj1
  fin_cases i
  · simp at hij
  · exact hi (Finset.mem_singleton_self 1)

/-- Non-absorbing sharpness witness on `Fin 2`: `Matrix.flipGeneratorFinTwo` is a Markov generator
for which state `0` is not absorbing. -/
theorem not_isAbsorbingState_flipGeneratorFinTwo :
    Matrix.flipGeneratorFinTwo.IsMarkovGenerator ∧
      ¬ IsAbsorbingState (0 : Fin 2) Matrix.flipGeneratorFinTwoᵀ := by
  refine ⟨Matrix.isMarkovGenerator_flipGeneratorFinTwo, fun h ↦ ?_⟩
  have h1 := isAbsorbingState_iff.mp h 1
  norm_num [Matrix.flipGeneratorFinTwo_apply] at h1

end Witnesses

end ProbabilityTheory
