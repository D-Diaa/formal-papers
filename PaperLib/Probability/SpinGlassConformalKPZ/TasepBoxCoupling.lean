module

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Box TASEP Coupling, Lyapunov Locality, and Max-Plus Height Comparison

Under standard Lean axioms, finite-state semigroup infrastructure linking an arbitrary full-line
TASEP process
`IsTASEPProcess μ η` to the finite-box TASEP Markov semigroup on `[-N, N]`:

1. **Multi-component basic coupling**: synchronous bond-update rate kernel `multiBoxRate N m` on
   `Fin m → BoxConfig N` with exact single-component marginal projection and invariant-set
   comparison via Poisson uniformization.
2. **Exponential Lyapunov locality**: weighted discrepancy functional `boxLyap N R` satisfying
   `L V ≤ 2 V`, yielding exponential spatial-sensitivity bounds for observables supported on
   `[-R, R]`.
3. **Martingale-problem interpolation**: using only the `k = 0` marginal martingale equation of
   `IsTASEPProcess μ η` together with finite-box generator comparison and the mean value theorem,
   controls `|E[F(η_T|_{[-N,N]})] - E[(P_T^{(N)} F)(η_0|_{[-N,N]})]|` exponentially in `N - R`.
4. **Max-plus height comparison**: the discrete height `boxHeight N σ x = -∑_{y > x} σ(y)` obeys
   the exact tropical update `h'(x) = max (h(x - 1)) (h(x + 1) - 1)`, yielding lower (`m = 2`) and
   upper (`m = K + 1`) finite-box height tail comparisons against step initial data `stepBox N k`.
-/

@[expose] public section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Finite-Box TASEP Semigroup & Multi-Component Basic Coupling -/

section BoxKinematics

/-- Finite-box exclusion configuration on `[-N, N]`, indexed by `j : Fin (2 * N + 1)` representing
lattice site `(j.val : ℤ) - (N : ℤ)`. -/
abbrev BoxConfig (N : ℕ) := Fin (2 * N + 1) → Bool

/-- Left endpoint of bond `i : Fin (2 * N)` inside `Fin (2 * N + 1)`. -/
def boxLeft (N : ℕ) (i : Fin (2 * N)) : Fin (2 * N + 1) := ⟨i.val, by omega⟩

/-- Right endpoint of bond `i : Fin (2 * N)` inside `Fin (2 * N + 1)`. -/
def boxRight (N : ℕ) (i : Fin (2 * N)) : Fin (2 * N + 1) := ⟨i.val + 1, by omega⟩

@[simp] lemma boxLeft_val (N : ℕ) (i : Fin (2 * N)) : (boxLeft N i).val = i.val := rfl

@[simp] lemma boxRight_val (N : ℕ) (i : Fin (2 * N)) : (boxRight N i).val = i.val + 1 := rfl

lemma boxLeft_ne_boxRight (N : ℕ) (i : Fin (2 * N)) : boxLeft N i ≠ boxRight N i := by
  intro h; have := congrArg Fin.val h; simp at this

/-- Directed TASEP bond update across `(i, i + 1)`: if `σ i = true` and `σ (i + 1) = false`, move
the particle right; otherwise leave `σ` unchanged. -/
def boxBondUpdate (N : ℕ) (i : Fin (2 * N)) (σ : BoxConfig N) : BoxConfig N :=
  if σ (boxLeft N i) = true ∧ σ (boxRight N i) = false then
    fun j ↦ if j = boxLeft N i then false else if j = boxRight N i then true else σ j
  else σ

lemma boxBondUpdate_def (N : ℕ) (i : Fin (2 * N)) (σ : BoxConfig N) :
    boxBondUpdate N i σ =
      if σ (boxLeft N i) = true ∧ σ (boxRight N i) = false then
        fun j ↦ if j = boxLeft N i then false else if j = boxRight N i then true else σ j
      else σ := rfl

@[simp] lemma boxBondUpdate_apply_other {N : ℕ} {i : Fin (2 * N)} {σ : BoxConfig N}
    {j : Fin (2 * N + 1)} (hL : j ≠ boxLeft N i) (hR : j ≠ boxRight N i) :
    boxBondUpdate N i σ j = σ j := by
  rw [boxBondUpdate_def]; split_ifs <;> simp [hL, hR]

lemma boxBondUpdate_apply_left (N : ℕ) (i : Fin (2 * N)) (σ : BoxConfig N) :
    boxBondUpdate N i σ (boxLeft N i) = (σ (boxLeft N i) && σ (boxRight N i)) := by
  rw [boxBondUpdate_def]
  cases h1 : σ (boxLeft N i) <;> cases h2 : σ (boxRight N i) <;> simp [h1]

lemma boxBondUpdate_apply_right (N : ℕ) (i : Fin (2 * N)) (σ : BoxConfig N) :
    boxBondUpdate N i σ (boxRight N i) = (σ (boxLeft N i) || σ (boxRight N i)) := by
  rw [boxBondUpdate_def]
  have hne : boxRight N i ≠ boxLeft N i := (boxLeft_ne_boxRight N i).symm
  cases h1 : σ (boxLeft N i) <;> cases h2 : σ (boxRight N i) <;> simp [h2, hne]

/-- Finite-box TASEP Markov jump rate kernel on `BoxConfig N`. -/
def boxRate (N : ℕ) (σ τ : BoxConfig N) : ℝ :=
  ∑ i : Fin (2 * N), if boxBondUpdate N i σ = τ ∧ τ ≠ σ then (1 : ℝ) else 0

lemma boxRate_def (N : ℕ) (σ τ : BoxConfig N) :
    boxRate N σ τ =
      ∑ i : Fin (2 * N), if boxBondUpdate N i σ = τ ∧ τ ≠ σ then (1 : ℝ) else 0 := rfl

lemma hasNonnegOffDiag_boxRate (N : ℕ) : HasNonnegOffDiag (boxRate N) :=
  fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

lemma jumpGenerator_boxRate (N : ℕ) (f : BoxConfig N → ℝ) (σ : BoxConfig N) :
    jumpGenerator (boxRate N) f σ = ∑ i : Fin (2 * N), (f (boxBondUpdate N i σ) - f σ) := by
  classical
  rw [jumpGenerator_apply]
  simp_rw [boxRate_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : boxBondUpdate N i σ = σ
  · rw [h, sub_self]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    split_ifs with hτ
    · exact False.elim (hτ.2 hτ.1.symm)
    · ring
  · rw [Finset.sum_eq_single (boxBondUpdate N i σ)]
    · simp [h]
    · intro τ _ hne
      have : ¬ (boxBondUpdate N i σ = τ ∧ τ ≠ σ) := fun hc ↦ hne hc.1.symm
      simp [this]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Synchronous `m`-component basic coupling update across bond `i`. -/
def multiBoxUpdate (N m : ℕ) (i : Fin (2 * N)) (τ : Fin m → BoxConfig N) :
    Fin m → BoxConfig N :=
  fun a ↦ boxBondUpdate N i (τ a)

@[simp] lemma multiBoxUpdate_apply (N m : ℕ) (i : Fin (2 * N)) (τ : Fin m → BoxConfig N)
    (a : Fin m) : multiBoxUpdate N m i τ a = boxBondUpdate N i (τ a) := rfl

/-- Synchronous `m`-component basic coupling jump rate kernel on `Fin m → BoxConfig N`. -/
def multiBoxRate (N m : ℕ) (τ τ' : Fin m → BoxConfig N) : ℝ :=
  ∑ i : Fin (2 * N), if multiBoxUpdate N m i τ = τ' ∧ τ' ≠ τ then (1 : ℝ) else 0

lemma multiBoxRate_def (N m : ℕ) (τ τ' : Fin m → BoxConfig N) :
    multiBoxRate N m τ τ' =
      ∑ i : Fin (2 * N),
        if multiBoxUpdate N m i τ = τ' ∧ τ' ≠ τ then (1 : ℝ) else 0 := rfl

lemma hasNonnegOffDiag_multiBoxRate (N m : ℕ) : HasNonnegOffDiag (multiBoxRate N m) :=
  fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

lemma jumpGenerator_multiBoxRate (N m : ℕ) (F : (Fin m → BoxConfig N) → ℝ)
    (τ : Fin m → BoxConfig N) :
    jumpGenerator (multiBoxRate N m) F τ =
      ∑ i : Fin (2 * N), (F (multiBoxUpdate N m i τ) - F τ) := by
  classical
  rw [jumpGenerator_apply]
  simp_rw [multiBoxRate_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : multiBoxUpdate N m i τ = τ
  · rw [h, sub_self]
    refine Finset.sum_eq_zero fun τ' _ ↦ ?_
    split_ifs with hτ'
    · exact False.elim (hτ'.2 hτ'.1.symm)
    · ring
  · rw [Finset.sum_eq_single (multiBoxUpdate N m i τ)]
    · simp [h]
    · intro τ' _ hne
      have : ¬ (multiBoxUpdate N m i τ = τ' ∧ τ' ≠ τ) := fun hc ↦ hne hc.1.symm
      simp [this]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma jumpGenerator_multiBoxRate_comp_eval (N m : ℕ) (f : BoxConfig N → ℝ) (a : Fin m)
    (τ : Fin m → BoxConfig N) :
    jumpGenerator (multiBoxRate N m) (fun x ↦ f (x a)) τ =
      jumpGenerator (boxRate N) f (τ a) := by
  rw [jumpGenerator_multiBoxRate, jumpGenerator_boxRate]
  rfl

/-- Exact marginal projection of the synchronous `m`-component basic coupling semigroup onto any
coordinate `a : Fin m`. -/
theorem jumpSemigroup_multiBoxRate_comp_eval (N m : ℕ) (f : BoxConfig N → ℝ) (a : Fin m)
    (t : ℝ) (τ₀ : Fin m → BoxConfig N) :
    jumpSemigroup (multiBoxRate N m) t (fun τ ↦ f (τ a)) τ₀ =
      jumpSemigroup (boxRate N) t f (τ₀ a) := by
  let qM := multiBoxRate N m
  let qB := boxRate N
  let H : ℝ → (Fin m → BoxConfig N) → ℝ := fun s ↦
    jumpSemigroup qM (t - s) (fun τ ↦ jumpSemigroup qB s f (τ a))
  have hderiv : ∀ s : ℝ, HasDerivAt H 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ jumpSemigroup qM (t - u))
        (-((jumpGeneratorCLM qM).comp (jumpSemigroup qM (t - s)))) s := by
      have hsub : HasDerivAt (fun u ↦ t - u) (-1) s := by
        have h := (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
        rwa [zero_sub] at h
      have hc := (hasDerivAt_jumpSemigroup_clm qM (t - s)).scomp s hsub
      rwa [neg_one_smul] at hc
    have h2 : HasDerivAt (fun u ↦ fun τ : Fin m → BoxConfig N ↦ jumpSemigroup qB u f (τ a))
        (fun τ : Fin m → BoxConfig N ↦ jumpGenerator qB (jumpSemigroup qB s f) (τ a)) s := by
      let L : (BoxConfig N → ℝ) →L[ℝ] ((Fin m → BoxConfig N) → ℝ) :=
        ContinuousLinearMap.pi fun τ ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (τ a)
      exact L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_jumpSemigroup_apply qB f s)
    have hclm := h1.clm_apply h2
    have hzero : (-((jumpGeneratorCLM qM).comp (jumpSemigroup qM (t - s))))
          (fun τ ↦ jumpSemigroup qB s f (τ a)) +
        jumpSemigroup qM (t - s)
          (fun τ ↦ jumpGenerator qB (jumpSemigroup qB s f) (τ a)) = 0 := by
      have hcomm : (jumpGeneratorCLM qM)
            (jumpSemigroup qM (t - s) (fun τ ↦ jumpSemigroup qB s f (τ a))) =
          jumpSemigroup qM (t - s)
            (jumpGenerator qM (fun τ ↦ jumpSemigroup qB s f (τ a))) := by
        rw [jumpGeneratorCLM_apply]
        exact jumpGenerator_jumpSemigroup_comm qM (t - s) _
      have hint : jumpGenerator qM (fun τ ↦ jumpSemigroup qB s f (τ a)) =
          fun τ ↦ jumpGenerator qB (jumpSemigroup qB s f) (τ a) :=
        funext fun τ ↦ jumpGenerator_multiBoxRate_comp_eval N m (jumpSemigroup qB s f) a τ
      simp only [neg_apply, ContinuousLinearMap.comp_apply]
      rw [hcomm, hint, neg_add_cancel]
    have hclm' : HasDerivAt H
        ((-((jumpGeneratorCLM qM).comp (jumpSemigroup qM (t - s))))
          (fun τ ↦ jumpSemigroup qB s f (τ a)) +
        jumpSemigroup qM (t - s)
          (fun τ ↦ jumpGenerator qB (jumpSemigroup qB s f) (τ a))) s := by
      simpa only [add_comm] using hclm
    rwa [hzero] at hclm'
  have hconst : H t = H 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  have hev := congrFun hconst τ₀
  simpa [H, qM, qB] using hev.symm

/-- Invariant-set nonnegativity preservation for the synchronous `m`-component basic coupling. -/
lemma jumpSemigroup_multiBoxRate_nonneg_of_invariant {N m : ℕ}
    {Inv : Set (Fin m → BoxConfig N)}
    (hInv : ∀ i : Fin (2 * N), ∀ τ ∈ Inv, multiBoxUpdate N m i τ ∈ Inv)
    {H : (Fin m → BoxConfig N) → ℝ} (hH : ∀ τ ∈ Inv, 0 ≤ H τ)
    {t : ℝ} (ht : 0 ≤ t) {τ₀ : Fin m → BoxConfig N} (hτ₀ : τ₀ ∈ Inv) :
    0 ≤ jumpSemigroup (multiBoxRate N m) t H τ₀ := by
  classical
  let q := multiBoxRate N m
  have hq : HasNonnegOffDiag q := hasNonnegOffDiag_multiBoxRate N m
  have hstep : ∀ (G : (Fin m → BoxConfig N) → ℝ), (∀ τ ∈ Inv, 0 ≤ G τ) →
      ∀ τ ∈ Inv, 0 ≤ unifStepCLM q G τ := fun G hG τ hτ ↦ by
    rw [unifStepCLM_apply, jumpGenerator_eq_sum_erase]
    set s := ∑ y ∈ Finset.univ.erase τ, q τ y
    have hsplit : G τ +
          (unifClockRate q)⁻¹ * ∑ y ∈ Finset.univ.erase τ, q τ y * (G y - G τ) =
        (1 - (unifClockRate q)⁻¹ * s) * G τ +
          (unifClockRate q)⁻¹ * ∑ y ∈ Finset.univ.erase τ, q τ y * G y := by
      simp only [s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    have hle : s ≤ unifClockRate q := by
      have h1 := (Finset.sum_le_sum fun y (_ : y ∈ Finset.univ.erase τ) ↦
        le_abs_self (q τ y)).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
      have h2 := Finset.single_le_sum (f := fun u ↦ ∑ y, |q u y|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ τ)
      rw [unifClockRate_def]; linarith
    have hdiag : 0 ≤ 1 - (unifClockRate q)⁻¹ * s := by
      rw [sub_nonneg, inv_mul_eq_div, div_le_one (unifClockRate_pos q)]; exact hle
    rw [hsplit]
    refine add_nonneg (mul_nonneg hdiag (hG τ hτ))
      (mul_nonneg (inv_nonneg.mpr (unifClockRate_pos q).le) (Finset.sum_nonneg fun y hy ↦ ?_))
    by_cases hqy : q τ y = 0
    · rw [hqy, zero_mul]
    · have hex : ∃ i : Fin (2 * N), multiBoxUpdate N m i τ = y := by
        by_contra hnot
        push Not at hnot
        apply hqy
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have : ¬ (multiBoxUpdate N m i τ = y ∧ y ≠ τ) := fun hc ↦ hnot i hc.1
        simp [this]
      rcases hex with ⟨i, rfl⟩
      exact mul_nonneg (hq (Finset.ne_of_mem_erase hy).symm) (hG _ (hInv i τ hτ))
  have hpow : ∀ n : ℕ, ∀ τ ∈ Inv, 0 ≤ (unifStepCLM q ^ n) H τ := fun n ↦ by
    induction n with
    | zero => exact hH
    | succ n ih =>
        intro τ hτ
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact hstep _ ih τ hτ
  exact (hasSum_jumpSemigroup_unif q t H τ₀).nonneg fun n ↦ mul_nonneg
    (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg (unifClockRate_pos q).le ht) n) (Nat.cast_nonneg _)))
    (hpow n τ₀ hτ₀)

/-- Invariant-set comparison for the synchronous `m`-component basic coupling. -/
theorem jumpSemigroup_multiBoxRate_le_of_invariant {N m : ℕ}
    {Inv : Set (Fin m → BoxConfig N)}
    (hInv : ∀ i : Fin (2 * N), ∀ τ ∈ Inv, multiBoxUpdate N m i τ ∈ Inv)
    {F G : (Fin m → BoxConfig N) → ℝ} (hFG : ∀ τ ∈ Inv, F τ ≤ G τ)
    {t : ℝ} (ht : 0 ≤ t) {τ₀ : Fin m → BoxConfig N} (hτ₀ : τ₀ ∈ Inv) :
    jumpSemigroup (multiBoxRate N m) t F τ₀ ≤ jumpSemigroup (multiBoxRate N m) t G τ₀ := by
  have h := jumpSemigroup_multiBoxRate_nonneg_of_invariant hInv
    (H := G - F) (fun τ hτ ↦ sub_nonneg.mpr (hFG τ hτ)) ht hτ₀
  rwa [map_sub, Pi.sub_apply, sub_nonneg] at h

end BoxKinematics

/-! ### 2. Exponential Lyapunov Locality Bound -/

section BoxLyapunov

/-- Exponential spatial weight `w_R(j) = 2^{-( |j - N| - R )_+}` equal to `1` on `[-R, R]` and
decaying by factor `1/2` per lattice step outside `[-R, R]`. -/
noncomputable def boxWeight (N R : ℕ) (j : Fin (2 * N + 1)) : ℝ :=
  (1 / 2 : ℝ) ^ (Int.natAbs ((j.val : ℤ) - (N : ℤ)) - R)

lemma boxWeight_def (N R : ℕ) (j : Fin (2 * N + 1)) :
    boxWeight N R j = (1 / 2 : ℝ) ^ (Int.natAbs ((j.val : ℤ) - (N : ℤ)) - R) := rfl

lemma boxWeight_pos (N R : ℕ) (j : Fin (2 * N + 1)) : 0 < boxWeight N R j := by
  rw [boxWeight_def]; positivity

lemma boxWeight_eq_one_of_le {N R : ℕ} {j : Fin (2 * N + 1)}
    (hj : Int.natAbs ((j.val : ℤ) - (N : ℤ)) ≤ R) : boxWeight N R j = 1 := by
  rw [boxWeight_def, Nat.sub_eq_zero_of_le hj, pow_zero]

lemma boxWeight_zero (N R : ℕ) : boxWeight N R ⟨0, by omega⟩ = (1 / 2 : ℝ) ^ (N - R) := by
  rw [boxWeight_def]; simp

lemma boxWeight_last (N R : ℕ) :
    boxWeight N R ⟨2 * N, by omega⟩ = (1 / 2 : ℝ) ^ (N - R) := by
  rw [boxWeight_def]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [show Int.natAbs (2 * (N : ℤ) - (N : ℤ)) = N by omega]

lemma boxWeight_adj_le (N R : ℕ) (i : Fin (2 * N)) :
    boxWeight N R (boxRight N i) ≤ 2 * boxWeight N R (boxLeft N i) ∧
      boxWeight N R (boxLeft N i) ≤ 2 * boxWeight N R (boxRight N i) := by
  set dL := Int.natAbs (((boxLeft N i).val : ℤ) - (N : ℤ)) - R
  set dR := Int.natAbs (((boxRight N i).val : ℤ) - (N : ℤ)) - R
  have hd1 : dL ≤ dR + 1 := by dsimp only [dL, dR, boxLeft, boxRight]; omega
  have hd2 : dR ≤ dL + 1 := by dsimp only [dL, dR, boxLeft, boxRight]; omega
  have hpow : ∀ a b : ℕ, b ≤ a + 1 → (1 / 2 : ℝ) ^ a ≤ 2 * (1 / 2 : ℝ) ^ b := by
    intro a b hab
    have h1 : (1 / 2 : ℝ) ^ (a + 1) ≤ (1 / 2 : ℝ) ^ b :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
    rw [pow_succ] at h1
    linarith
  exact ⟨hpow dR dL hd1, hpow dL dR hd2⟩

/-- Weighted discrepancy Lyapunov functional for 2-component basic coupling. -/
noncomputable def boxLyap (N R : ℕ) (τ : Fin 2 → BoxConfig N) : ℝ :=
  ∑ j : Fin (2 * N + 1), if τ 0 j = τ 1 j then 0 else boxWeight N R j

lemma boxLyap_def (N R : ℕ) (τ : Fin 2 → BoxConfig N) :
    boxLyap N R τ = ∑ j : Fin (2 * N + 1), if τ 0 j = τ 1 j then 0 else boxWeight N R j := rfl

lemma boxLyap_nonneg (N R : ℕ) (τ : Fin 2 → BoxConfig N) : 0 ≤ boxLyap N R τ :=
  Finset.sum_nonneg fun j _ ↦ by
    by_cases h : τ 0 j = τ 1 j
    · simp [h]
    · simp [h, (boxWeight_pos N R j).le]

private lemma boxLyap_bond_change_le (N R : ℕ) (i : Fin (2 * N)) (τ : Fin 2 → BoxConfig N) :
    boxLyap N R (multiBoxUpdate N 2 i τ) - boxLyap N R τ ≤
      (if τ 0 (boxLeft N i) = τ 1 (boxLeft N i) then 0 else boxWeight N R (boxLeft N i)) +
      (if τ 0 (boxRight N i) = τ 1 (boxRight N i) then 0 else boxWeight N R (boxRight N i)) := by
  set iL := boxLeft N i
  set iR := boxRight N i
  have hne : iL ≠ iR := boxLeft_ne_boxRight N i
  have hsub : boxLyap N R (multiBoxUpdate N 2 i τ) - boxLyap N R τ =
      ((if boxBondUpdate N i (τ 0) iL = boxBondUpdate N i (τ 1) iL then 0 else boxWeight N R iL) -
        (if τ 0 iL = τ 1 iL then 0 else boxWeight N R iL)) +
      ((if boxBondUpdate N i (τ 0) iR = boxBondUpdate N i (τ 1) iR then 0 else boxWeight N R iR) -
        (if τ 0 iR = τ 1 iR then 0 else boxWeight N R iR)) := by
    rw [boxLyap_def, boxLyap_def, ← Finset.sum_sub_distrib]
    have hpair : ({iL, iR} : Finset (Fin (2 * N + 1))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair hne]; rfl
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp only [multiBoxUpdate_apply, boxBondUpdate_apply_other hj.1 hj.2, sub_self]
  rw [hsub, boxBondUpdate_apply_left, boxBondUpdate_apply_left,
    boxBondUpdate_apply_right, boxBondUpdate_apply_right]
  have hadj := boxWeight_adj_le N R i
  have hwL : 0 < boxWeight N R iL := boxWeight_pos N R iL
  have hwR : 0 < boxWeight N R iR := boxWeight_pos N R iR
  cases h1 : τ 0 iL <;> cases h2 : τ 0 iR <;> cases h3 : τ 1 iL <;> cases h4 : τ 1 iR <;>
    simp only [Bool.and_self, Bool.and_true, Bool.and_false,
      Bool.or_self, Bool.or_true, Bool.or_false,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, sub_self, sub_zero, zero_sub,
      add_zero, zero_add] <;> linarith

lemma jumpGenerator_multiBoxRate_boxLyap_le (N R : ℕ) (τ : Fin 2 → BoxConfig N) :
    jumpGenerator (multiBoxRate N 2) (boxLyap N R) τ ≤ 2 * boxLyap N R τ := by
  rw [jumpGenerator_multiBoxRate]
  let g : Fin (2 * N + 1) → ℝ := fun j ↦ if τ 0 j = τ 1 j then 0 else boxWeight N R j
  have hg_nn : ∀ j, 0 ≤ g j := fun j ↦ by
    dsimp only [g]
    by_cases h : τ 0 j = τ 1 j
    · simp [h]
    · simp [h, (boxWeight_pos N R j).le]
  have h1 : (∑ i : Fin (2 * N), (boxLyap N R (multiBoxUpdate N 2 i τ) - boxLyap N R τ)) ≤
      (∑ i : Fin (2 * N), g (boxLeft N i)) + ∑ i : Fin (2 * N), g (boxRight N i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ boxLyap_bond_change_le N R i τ
  have hL_inj : Function.Injective (boxLeft N) := fun a b hab ↦
    Fin.ext (by simpa using congrArg Fin.val hab)
  have hR_inj : Function.Injective (boxRight N) := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
  have hL_le : (∑ i : Fin (2 * N), g (boxLeft N i)) ≤ ∑ j : Fin (2 * N + 1), g j := by
    rw [← Finset.sum_image (fun a _ b _ h ↦ hL_inj h)]
    exact Finset.sum_le_univ_sum_of_nonneg hg_nn
  have hR_le : (∑ i : Fin (2 * N), g (boxRight N i)) ≤ ∑ j : Fin (2 * N + 1), g j := by
    rw [← Finset.sum_image (fun a _ b _ h ↦ hR_inj h)]
    exact Finset.sum_le_univ_sum_of_nonneg hg_nn
  change _ ≤ 2 * ∑ j : Fin (2 * N + 1), g j
  linarith

/-- Gronwall bound `P_t^{(2)} V ≤ e^{2 t} V` for the 2-component basic coupling. -/
theorem jumpSemigroup_multiBoxRate_boxLyap_le (N R : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (τ₀ : Fin 2 → BoxConfig N) :
    jumpSemigroup (multiBoxRate N 2) t (boxLyap N R) τ₀ ≤
      Real.exp (2 * t) * boxLyap N R τ₀ := by
  let q := multiBoxRate N 2
  have hq : HasNonnegOffDiag q := hasNonnegOffDiag_multiBoxRate N 2
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-2 * s) * jumpSemigroup q s (boxLyap N R) τ₀
  have hderiv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt φ (Real.exp (-2 * s) *
        jumpSemigroup q s (jumpGenerator q (boxLyap N R) - (2 : ℝ) • boxLyap N R) τ₀) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * s)) s := by
      have hm : HasDerivAt (fun u ↦ -2 * u) (-2) s := by
        have h := (hasDerivAt_id s).const_mul (-2 : ℝ)
        rwa [mul_one] at h
      have he := hm.exp
      rwa [mul_comm] at he
    have h2 : HasDerivAt (fun u ↦ jumpSemigroup q u (boxLyap N R) τ₀)
        (jumpSemigroup q s (jumpGenerator q (boxLyap N R)) τ₀) s :=
      hasDerivAt_jumpSemigroup_backward q (boxLyap N R) τ₀ s
    have hmul := h1.mul h2
    have hlin : (-2 * Real.exp (-2 * s)) * jumpSemigroup q s (boxLyap N R) τ₀ +
        Real.exp (-2 * s) * jumpSemigroup q s (jumpGenerator q (boxLyap N R)) τ₀ =
        Real.exp (-2 * s) *
          jumpSemigroup q s (jumpGenerator q (boxLyap N R) - (2 : ℝ) • boxLyap N R) τ₀ := by
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rwa [hlin] at hmul
  have hnonpos : ∀ s : ℝ, 0 ≤ s → deriv φ s ≤ 0 := fun s hs ↦ by
    rw [(hderiv s hs).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
    have hle := jumpSemigroup_mono hq hs
      (f := jumpGenerator q (boxLyap N R) - (2 : ℝ) • boxLyap N R) (g := 0)
      (fun τ ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonpos]
        exact jumpGenerator_multiBoxRate_boxLyap_le N R τ) τ₀
    simpa using hle
  have hanti : φ t ≤ φ 0 := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact le_rfl
    · have hcont : ContinuousOn φ (Icc 0 t) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_jumpSemigroup_eval q (boxLyap N R) τ₀)).continuousOn
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ deriv φ s) hpos hcont
        (fun s hs ↦ by
          have hd := hderiv s hs.1.le
          rwa [hd.deriv])
      have hdc : deriv φ c ≤ 0 := hnonpos c hc.1.le
      rw [hslope, sub_zero, div_nonpos_iff] at hdc
      rcases hdc with ⟨_, hlt⟩ | ⟨hle, _⟩
      · linarith
      · linarith
  have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
  have hmul : Real.exp (2 * t) * φ t ≤ Real.exp (2 * t) * φ 0 :=
    mul_le_mul_of_nonneg_left hanti hexp_pos.le
  have hlhs : Real.exp (2 * t) * φ t = jumpSemigroup q t (boxLyap N R) τ₀ := by
    dsimp only [φ]
    rw [← mul_assoc, ← Real.exp_add]
    have : 2 * t + -2 * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have hrhs : Real.exp (2 * t) * φ 0 = Real.exp (2 * t) * boxLyap N R τ₀ := by
    simp [φ]
  linarith

/-- Spatial sensitivity of the finite-box TASEP semigroup for observables supported on `[-R, R]`
with oscillation bounded by `B`. -/
theorem abs_jumpSemigroup_boxRate_sub_le {N R : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {F : BoxConfig N → ℝ}
    (hsupp : ∀ σ τ : BoxConfig N,
      (∀ j : Fin (2 * N + 1), Int.natAbs ((j.val : ℤ) - (N : ℤ)) ≤ R → σ j = τ j) →
        F σ = F τ)
    (hosc : ∀ σ τ : BoxConfig N, |F σ - F τ| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (σ τ : BoxConfig N) :
    |jumpSemigroup (boxRate N) t F σ - jumpSemigroup (boxRate N) t F τ| ≤
      B * Real.exp (2 * t) * boxLyap N R ![σ, τ] := by
  let q2 := multiBoxRate N 2
  have hq2 : HasNonnegOffDiag q2 := hasNonnegOffDiag_multiBoxRate N 2
  have hpt : ∀ x : Fin 2 → BoxConfig N,
      |F (x 0) - F (x 1)| ≤ B * boxLyap N R x := fun x ↦ by
    by_cases heq : ∀ j : Fin (2 * N + 1),
        Int.natAbs ((j.val : ℤ) - (N : ℤ)) ≤ R → x 0 j = x 1 j
    · rw [hsupp (x 0) (x 1) heq, sub_self, abs_zero]
      exact mul_nonneg hB (boxLyap_nonneg N R x)
    · push Not at heq
      rcases heq with ⟨j₀, hj₀, hne⟩
      have h1 : 1 ≤ boxLyap N R x := by
        rw [boxLyap_def]
        have hterm : (if x 0 j₀ = x 1 j₀ then 0 else boxWeight N R j₀) = 1 := by
          rw [ite_eq_right hne, boxWeight_eq_one_of_le hj₀]
        rw [← hterm]
        exact Finset.single_le_sum (f := fun j ↦ if x 0 j = x 1 j then 0 else boxWeight N R j)
          (fun j _ ↦ by
            by_cases h : x 0 j = x 1 j
            · simp [h]
            · simp [h, (boxWeight_pos N R j).le])
          (Finset.mem_univ j₀)
      exact (hosc (x 0) (x 1)).trans (by nlinarith)
  have hdiff : jumpSemigroup (boxRate N) t F σ - jumpSemigroup (boxRate N) t F τ =
      jumpSemigroup q2 t (fun x ↦ F (x 0) - F (x 1)) ![σ, τ] := by
    have h0 := jumpSemigroup_multiBoxRate_comp_eval N 2 F 0 t ![σ, τ]
    have h1 := jumpSemigroup_multiBoxRate_comp_eval N 2 F 1 t ![σ, τ]
    have hsub : (fun x : Fin 2 → BoxConfig N ↦ F (x 0) - F (x 1)) =
        (fun x ↦ F (x 0)) - (fun x ↦ F (x 1)) := rfl
    rw [hsub, map_sub, Pi.sub_apply, h0, h1]
    rfl
  rw [hdiff, abs_le]
  have hlo := jumpSemigroup_mono hq2 ht
    (f := -(B • boxLyap N R)) (g := fun x ↦ F (x 0) - F (x 1))
    (fun x ↦ by
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      exact (abs_le.mp (hpt x)).1) ![σ, τ]
  have hhi := jumpSemigroup_mono hq2 ht
    (f := fun x ↦ F (x 0) - F (x 1)) (g := B • boxLyap N R)
    (fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (abs_le.mp (hpt x)).2) ![σ, τ]
  simp only [map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hlo hhi
  have hgron := jumpSemigroup_multiBoxRate_boxLyap_le N R ht ![σ, τ]
  constructor <;> nlinarith

/-- Flipping a single site `k` of a finite-box configuration. -/
def boxFlipSite (N : ℕ) (k : Fin (2 * N + 1)) (σ : BoxConfig N) : BoxConfig N :=
  fun j ↦ if j = k then !σ k else σ j

lemma boxLyap_boxFlipSite (N R : ℕ) (k : Fin (2 * N + 1)) (σ : BoxConfig N) :
    boxLyap N R ![boxFlipSite N k σ, σ] = boxWeight N R k := by
  rw [boxLyap_def, Finset.sum_eq_single k]
  · simp [boxFlipSite]
  · intro j _ hj; simp [boxFlipSite, hj]
  · intro hm; exact False.elim (hm (Finset.mem_univ k))

/-- Exponential boundary-flip sensitivity at the left (`0`) and right (`2 * N`) box endpoints. -/
theorem abs_jumpSemigroup_boxRate_boundary_le {N R : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {F : BoxConfig N → ℝ}
    (hsupp : ∀ σ τ : BoxConfig N,
      (∀ j : Fin (2 * N + 1), Int.natAbs ((j.val : ℤ) - (N : ℤ)) ≤ R → σ j = τ j) →
        F σ = F τ)
    (hosc : ∀ σ τ : BoxConfig N, |F σ - F τ| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (σ : BoxConfig N) :
    |jumpSemigroup (boxRate N) t F (boxFlipSite N ⟨0, by omega⟩ σ) -
        jumpSemigroup (boxRate N) t F σ| ≤
      B * Real.exp (2 * t) * (1 / 2 : ℝ) ^ (N - R) ∧
    |jumpSemigroup (boxRate N) t F (boxFlipSite N ⟨2 * N, by omega⟩ σ) -
        jumpSemigroup (boxRate N) t F σ| ≤
      B * Real.exp (2 * t) * (1 / 2 : ℝ) ^ (N - R) := by
  refine ⟨?_, ?_⟩
  · have h := abs_jumpSemigroup_boxRate_sub_le hB hsupp hosc ht
      (boxFlipSite N ⟨0, by omega⟩ σ) σ
    rwa [boxLyap_boxFlipSite, boxWeight_zero] at h
  · have h := abs_jumpSemigroup_boxRate_sub_le hB hsupp hosc ht
      (boxFlipSite N ⟨2 * N, by omega⟩ σ) σ
    rwa [boxLyap_boxFlipSite, boxWeight_last] at h

end BoxLyapunov

/-! ### 3. Full-Line Martingale-Problem Interpolation to the Finite Box -/

section MartingaleInterpolation

/-- Restriction of a full-line configuration `ξ : ℤ → ℕ` to the finite box `[-N, N]`. -/
def restrictBox (N : ℕ) (ξ : ℤ → ℕ) : BoxConfig N :=
  fun j ↦ decide (ξ ((j.val : ℤ) - (N : ℤ)) = 1)

lemma restrictBox_def (N : ℕ) (ξ : ℤ → ℕ) (j : Fin (2 * N + 1)) :
    restrictBox N ξ j = decide (ξ ((j.val : ℤ) - (N : ℤ)) = 1) := rfl

lemma isCylinderConfigFun_comp_restrictBox (N : ℕ) (G : BoxConfig N → ℝ) :
    IsCylinderConfigFun (fun ξ ↦ G (restrictBox N ξ)) := by
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), fun η₁ η₂ h ↦ ?_⟩
  exact congrArg G (funext fun j ↦ by
    rw [restrictBox_def, restrictBox_def, h ((j.val : ℤ) - (N : ℤ)) (by
      simp only [Finset.mem_Icc]; omega)])

private lemma restrictBox_tasepSiteSwap_of_lt {N : ℕ} {ξ : ℤ → ℕ} {x : ℤ}
    (hx : x < -(N : ℤ) - 1) : restrictBox N (tasepSiteSwap ξ x) = restrictBox N ξ := by
  ext j
  rw [restrictBox_def, restrictBox_def, tasepSiteSwap_of_ne ξ (by omega) (by omega)]

private lemma restrictBox_tasepSiteSwap_of_gt {N : ℕ} {ξ : ℤ → ℕ} {x : ℤ}
    (hx : (N : ℤ) < x) : restrictBox N (tasepSiteSwap ξ x) = restrictBox N ξ := by
  ext j
  rw [restrictBox_def, restrictBox_def, tasepSiteSwap_of_ne ξ (by omega) (by omega)]

private lemma tasepLineGenerator_comp_restrictBox_sub_box (N : ℕ) (G : BoxConfig N → ℝ)
    {ξ : ℤ → ℕ} (hξ : IsExclusionConfig ξ) :
    tasepLineGenerator (fun ζ ↦ G (restrictBox N ζ)) ξ -
        jumpGenerator (boxRate N) G (restrictBox N ξ) =
      (ξ (-(N : ℤ) - 1) : ℝ) * (1 - (ξ (-(N : ℤ)) : ℝ)) *
          (G (restrictBox N (tasepSiteSwap ξ (-(N : ℤ) - 1))) - G (restrictBox N ξ)) +
      (ξ (N : ℤ) : ℝ) * (1 - (ξ ((N : ℤ) + 1) : ℝ)) *
          (G (restrictBox N (tasepSiteSwap ξ (N : ℤ))) - G (restrictBox N ξ)) := by
  let term : ℤ → ℝ := fun x ↦
    (ξ x : ℝ) * (1 - (ξ (x + 1) : ℝ)) *
      (G (restrictBox N (tasepSiteSwap ξ x)) - G (restrictBox N ξ))
  have htsum : tasepLineGenerator (fun ζ ↦ G (restrictBox N ζ)) ξ =
      ∑ x ∈ Finset.Icc (-(N : ℤ) - 1) (N : ℤ), term x := by
    rw [tasepLineGenerator_def]
    refine tsum_eq_sum fun x hx ↦ ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · rw [restrictBox_tasepSiteSwap_of_lt hlt, sub_self, mul_zero]
    · rw [restrictBox_tasepSiteSwap_of_gt hgt, sub_self, mul_zero]
  rw [htsum, jumpGenerator_boxRate]
  have hsplit : ∑ x ∈ Finset.Icc (-(N : ℤ) - 1) (N : ℤ), term x =
      term (-(N : ℤ) - 1) + term (N : ℤ) +
        ∑ i : Fin (2 * N), term ((i.val : ℤ) - (N : ℤ)) := by
    have hmemL : -(N : ℤ) - 1 ∈ Finset.Icc (-(N : ℤ) - 1) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ hmemL]
    have hmemR : (N : ℤ) ∈ (Finset.Icc (-(N : ℤ) - 1) (N : ℤ)).erase (-(N : ℤ) - 1) := by
      simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ hmemR, ← add_assoc]
    congr 1
    symm
    refine Finset.sum_nbij (fun i : Fin (2 * N) ↦ (i.val : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
    · intro i _
      have hi := i.isLt
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    · intro a _ b _ hab
      have ha := a.isLt
      have hb := b.isLt
      dsimp only at hab
      ext; omega
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hx
      rcases hx with ⟨hx1, hx2, hx3, hx4⟩
      refine ⟨⟨(x + (N : ℤ)).toNat, by omega⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hsplit]
  have hint : ∀ i : Fin (2 * N),
      term ((i.val : ℤ) - (N : ℤ)) =
        G (boxBondUpdate N i (restrictBox N ξ)) - G (restrictBox N ξ) := by
    intro i
    set x : ℤ := (i.val : ℤ) - (N : ℤ)
    have hxL : ((boxLeft N i).val : ℤ) - (N : ℤ) = x := rfl
    have hxR : ((boxRight N i).val : ℤ) - (N : ℤ) = x + 1 := by
      simp only [boxRight_val, Nat.cast_add, Nat.cast_one, x]; ring
    rcases hξ x with h0 | h1 <;> rcases hξ (x + 1) with h0' | h1'
    · simp only [term, h0, Nat.cast_zero, zero_mul]
      have hno : boxBondUpdate N i (restrictBox N ξ) = restrictBox N ξ := by
        rw [boxBondUpdate_def, restrictBox_def, restrictBox_def, hxL, hxR, h0, h0']; simp
      rw [hno, sub_self]
    · simp only [term, h0, Nat.cast_zero, zero_mul]
      have hno : boxBondUpdate N i (restrictBox N ξ) = restrictBox N ξ := by
        rw [boxBondUpdate_def, restrictBox_def, restrictBox_def, hxL, hxR, h0, h1']; simp
      rw [hno, sub_self]
    · simp only [term, h1, h0', Nat.cast_one, Nat.cast_zero, sub_zero, mul_one, one_mul]
      congr 2
      ext j
      rw [restrictBox_def, boxBondUpdate_def, restrictBox_def, restrictBox_def, hxL, hxR, h1, h0']
      simp only [decide_true, zero_ne_one, decide_false, and_self, ↓reduceIte]
      by_cases hjL : j = boxLeft N i
      · subst hjL; rw [ite_eq_left rfl, hxL, tasepSiteSwap_self, h0']; rfl
      · rw [ite_eq_right hjL]
        by_cases hjR : j = boxRight N i
        · subst hjR; rw [ite_eq_left rfl, hxR, tasepSiteSwap_add_one, h1]; rfl
        · rw [ite_eq_right hjR, restrictBox_def, tasepSiteSwap_of_ne]
          · intro heq; apply hjL; ext; simp only [boxLeft_val]; omega
          · intro heq; apply hjR; ext; simp only [boxRight_val]; omega
    · simp only [term, h1, h1', Nat.cast_one, sub_self, mul_zero, zero_mul]
      have hno : boxBondUpdate N i (restrictBox N ξ) = restrictBox N ξ := by
        rw [boxBondUpdate_def, restrictBox_def, restrictBox_def, hxL, hxR, h1, h1']; simp
      rw [hno, sub_self]
  simp_rw [hint]
  dsimp only [term]
  rw [show -(N : ℤ) - 1 + 1 = -(N : ℤ) by ring]
  ring

private lemma abs_tasepLineGenerator_sub_box_le (N R : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {F : BoxConfig N → ℝ}
    (hsupp : ∀ σ τ : BoxConfig N,
      (∀ j : Fin (2 * N + 1), Int.natAbs ((j.val : ℤ) - (N : ℤ)) ≤ R → σ j = τ j) →
        F σ = F τ)
    (hosc : ∀ σ τ : BoxConfig N, |F σ - F τ| ≤ B)
    {s : ℝ} (hs : 0 ≤ s) {ξ : ℤ → ℕ} (hξ : IsExclusionConfig ξ) :
    |tasepLineGenerator (fun ζ ↦ jumpSemigroup (boxRate N) s F (restrictBox N ζ)) ξ -
        jumpGenerator (boxRate N) (jumpSemigroup (boxRate N) s F) (restrictBox N ξ)| ≤
      2 * B * Real.exp (2 * s) * (1 / 2 : ℝ) ^ (N - R) := by
  set G := jumpSemigroup (boxRate N) s F
  rw [tasepLineGenerator_comp_restrictBox_sub_box N G hξ]
  have hbd := abs_jumpSemigroup_boxRate_boundary_le hB hsupp hosc hs (restrictBox N ξ)
  have hL : |(ξ (-(N : ℤ) - 1) : ℝ) * (1 - (ξ (-(N : ℤ)) : ℝ)) *
      (G (restrictBox N (tasepSiteSwap ξ (-(N : ℤ) - 1))) - G (restrictBox N ξ))| ≤
      B * Real.exp (2 * s) * (1 / 2 : ℝ) ^ (N - R) := by
    rcases hξ (-(N : ℤ) - 1) with h0 | h1 <;> rcases hξ (-(N : ℤ)) with h0' | h1'
    · simp only [h0, Nat.cast_zero, zero_mul, abs_zero]; positivity
    · simp only [h0, Nat.cast_zero, zero_mul, abs_zero]; positivity
    · simp only [h1, h0', Nat.cast_one, Nat.cast_zero, sub_zero, mul_one, one_mul]
      have hflip : restrictBox N (tasepSiteSwap ξ (-(N : ℤ) - 1)) =
          boxFlipSite N ⟨0, by omega⟩ (restrictBox N ξ) := by
        ext j
        rw [restrictBox_def, boxFlipSite]
        by_cases hj : j = ⟨0, by omega⟩
        · subst hj
          have hidx : ((0 : ℕ) : ℤ) - (N : ℤ) = (-(N : ℤ) - 1) + 1 := by ring
          simp only [↓reduceIte, restrictBox_def, hidx, tasepSiteSwap_add_one, h1]
          have hidx0 : (-(N : ℤ) - 1) + 1 = -(N : ℤ) := by ring
          rw [hidx0, h0']; rfl
        · rw [ite_eq_right hj, restrictBox_def, tasepSiteSwap_of_ne]
          · omega
          · intro heq; apply hj; ext; dsimp only; omega
      rw [hflip]; exact hbd.1
    · simp only [h1, h1', Nat.cast_one, sub_self, mul_zero, zero_mul, abs_zero]; positivity
  have hR : |(ξ (N : ℤ) : ℝ) * (1 - (ξ ((N : ℤ) + 1) : ℝ)) *
      (G (restrictBox N (tasepSiteSwap ξ (N : ℤ))) - G (restrictBox N ξ))| ≤
      B * Real.exp (2 * s) * (1 / 2 : ℝ) ^ (N - R) := by
    rcases hξ (N : ℤ) with h0 | h1 <;> rcases hξ ((N : ℤ) + 1) with h0' | h1'
    · simp only [h0, Nat.cast_zero, zero_mul, abs_zero]; positivity
    · simp only [h0, Nat.cast_zero, zero_mul, abs_zero]; positivity
    · simp only [h1, h0', Nat.cast_one, Nat.cast_zero, sub_zero, mul_one, one_mul]
      have hflip : restrictBox N (tasepSiteSwap ξ (N : ℤ)) =
          boxFlipSite N ⟨2 * N, by omega⟩ (restrictBox N ξ) := by
        ext j
        rw [restrictBox_def, boxFlipSite]
        by_cases hj : j = ⟨2 * N, by omega⟩
        · subst hj
          have hidx : ((2 * N : ℕ) : ℤ) - (N : ℤ) = (N : ℤ) := by omega
          simp only [↓reduceIte, restrictBox_def, hidx, tasepSiteSwap_self, h0', h1]; rfl
        · rw [ite_eq_right hj, restrictBox_def, tasepSiteSwap_of_ne]
          · intro heq; apply hj; ext; dsimp only; omega
          · omega
      rw [hflip]; exact hbd.2
    · simp only [h1, h1', Nat.cast_one, sub_self, mul_zero, zero_mul, abs_zero]; positivity
  exact (abs_add_le _ _).trans (by linarith)

private lemma aemeasurable_restrictBox.{u} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : ℝ → Ω → ℤ → ℕ} (hη : IsTASEPProcess μ η)
    (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    AEMeasurable (fun ω ↦ restrictBox N (η u ω)) μ := by
  refine AEMeasurable.of_eval fun j ↦ ?_
  have hm := hη.2.2.1 u hu ((j.val : ℤ) - (N : ℤ))
  exact (measurable_of_countable (fun n : ℕ ↦ decide (n = 1))).comp_aemeasurable hm

private lemma integrable_comp_restrictBox.{u} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : ℝ → Ω → ℤ → ℕ} (hη : IsTASEPProcess μ η)
    (N : ℕ) {u : ℝ} (hu : 0 ≤ u) (G : BoxConfig N → ℝ) :
    Integrable (fun ω ↦ G (restrictBox N (η u ω))) μ := by
  have _ : IsProbabilityMeasure μ := hη.1
  have hae : AEStronglyMeasurable (fun ω ↦ G (restrictBox N (η u ω))) μ :=
    ((measurable_of_finite G).comp_aemeasurable
      (aemeasurable_restrictBox hη N hu)).aestronglyMeasurable
  let C : ℝ := ∑ σ : BoxConfig N, |G σ|
  refine Integrable.of_bound hae C (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun σ ↦ |G σ|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

private lemma integrable_tasepLineGenerator_comp_restrictBox.{u} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {η : ℝ → Ω → ℤ → ℕ} (hη : IsTASEPProcess μ η)
    (N : ℕ) {u : ℝ} (hu : 0 ≤ u) (G : BoxConfig N → ℝ) :
    Integrable (fun ω ↦ tasepLineGenerator (fun ξ ↦ G (restrictBox N ξ)) (η u ω)) μ := by
  have _ : IsProbabilityMeasure μ := hη.1
  have heq : ∀ ω : Ω, tasepLineGenerator (fun ξ ↦ G (restrictBox N ξ)) (η u ω) =
      ∑ x ∈ Finset.Icc (-(N : ℤ) - 1) (N : ℤ),
        (η u ω x : ℝ) * (1 - (η u ω (x + 1) : ℝ)) *
          (G (restrictBox N (tasepSiteSwap (η u ω) x)) -
            G (restrictBox N (η u ω))) := fun ω ↦ by
    rw [tasepLineGenerator_def]
    refine tsum_eq_sum fun x hx ↦ ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · simp [restrictBox_tasepSiteSwap_of_lt hlt]
    · simp [restrictBox_tasepSiteSwap_of_gt hgt]
  simp_rw [heq]
  refine integrable_finsetSum _ fun x _ ↦ ?_
  have h1 : AEMeasurable (fun ω ↦ (η u ω x : ℝ)) μ :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp_aemeasurable (hη.2.2.1 u hu x)
  have h2 : AEMeasurable (fun ω ↦ 1 - (η u ω (x + 1) : ℝ)) μ :=
    measurable_const.aemeasurable.sub
      ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp_aemeasurable
        (hη.2.2.1 u hu (x + 1)))
  have h3 : AEMeasurable (fun ω ↦ restrictBox N (tasepSiteSwap (η u ω) x)) μ := by
    refine AEMeasurable.of_eval fun j ↦ ?_
    let y : ℤ := (j.val : ℤ) - (N : ℤ)
    have hy : (fun ω ↦ restrictBox N (tasepSiteSwap (η u ω) x) j) =
        fun ω ↦ decide ((if y = x then η u ω (x + 1)
          else if y = x + 1 then η u ω x else η u ω y) = 1) := by
      ext ω; rw [restrictBox_def, tasepSiteSwap_def]
    rw [hy]
    by_cases h1y : y = x
    · simp only [h1y, ↓reduceIte]
      exact (measurable_of_countable (fun n : ℕ ↦ decide (n = 1))).comp_aemeasurable
        (hη.2.2.1 u hu (x + 1))
    · by_cases h2y : y = x + 1
      · simp_rw [ite_eq_right h1y, ite_eq_left h2y]
        exact (measurable_of_countable (fun n : ℕ ↦ decide (n = 1))).comp_aemeasurable
          (hη.2.2.1 u hu x)
      · simp_rw [ite_eq_right h1y, ite_eq_right h2y]
        exact (measurable_of_countable (fun n : ℕ ↦ decide (n = 1))).comp_aemeasurable
          (hη.2.2.1 u hu y)
  have hae : AEStronglyMeasurable
      (fun ω ↦ (η u ω x : ℝ) * (1 - (η u ω (x + 1) : ℝ)) *
        (G (restrictBox N (tasepSiteSwap (η u ω) x)) - G (restrictBox N (η u ω)))) μ :=
    ((h1.mul h2).mul (((measurable_of_finite G).comp_aemeasurable h3).sub
      ((measurable_of_finite G).comp_aemeasurable
        (aemeasurable_restrictBox hη N hu)))).aestronglyMeasurable
  let C : ℝ := 2 * ∑ σ : BoxConfig N, |G σ|
  refine Integrable.of_bound hae C (ae_of_all _ fun ω ↦ ?_)
  have hex := hη.2.1 u hu ω
  have hfac : |(η u ω x : ℝ) * (1 - (η u ω (x + 1) : ℝ))| ≤ 1 := by
    rcases hex x with h | h <;> rcases hex (x + 1) with h' | h' <;> simp [h, h']
  have hG1 : |G (restrictBox N (tasepSiteSwap (η u ω) x))| ≤ ∑ σ : BoxConfig N, |G σ| :=
    Finset.single_le_sum (f := fun σ ↦ |G σ|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  have hG2 : |G (restrictBox N (η u ω))| ≤ ∑ σ : BoxConfig N, |G σ| :=
    Finset.single_le_sum (f := fun σ ↦ |G σ|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  rw [Real.norm_eq_abs, abs_mul]
  have hsub : |G (restrictBox N (tasepSiteSwap (η u ω) x)) -
      G (restrictBox N (η u ω))| ≤ C := by
    calc |G (restrictBox N (tasepSiteSwap (η u ω) x)) - G (restrictBox N (η u ω))|
        ≤ |G (restrictBox N (tasepSiteSwap (η u ω) x))| + |G (restrictBox N (η u ω))| :=
          abs_sub _ _
      _ ≤ C := by dsimp only [C]; linarith
  have hCnn : 0 ≤ C := by dsimp only [C]; positivity
  nlinarith [abs_nonneg ((η u ω x : ℝ) * (1 - (η u ω (x + 1) : ℝ))),
    abs_nonneg (G (restrictBox N (tasepSiteSwap (η u ω) x)) - G (restrictBox N (η u ω)))]

/-- **Finite-box martingale-problem interpolation**: for any full-line TASEP process
`IsTASEPProcess μ η` and any observable `F : BoxConfig N → ℝ` supported on `[-R, R]` with
oscillation `≤ B`,
$$\Bigl|\mathbb{E}\bigl[F(\eta_T|_{[-N, N]})\bigr] -
  \mathbb{E}\bigl[(P_T^{(N)} F)(\eta_0|_{[-N, N]})\bigr]\Bigr|
  \le 2 B T e^{2 T} 2^{-(N - R)}.$$ -/
theorem abs_integral_restrictBox_sub_jumpSemigroup_le.{u} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {η : ℝ → Ω → ℤ → ℕ} (hη : IsTASEPProcess μ η)
    (N R : ℕ) {B : ℝ} (hB : 0 ≤ B) {F : BoxConfig N → ℝ}
    (hsupp : ∀ σ τ : BoxConfig N,
      (∀ j : Fin (2 * N + 1), Int.natAbs ((j.val : ℤ) - (N : ℤ)) ≤ R → σ j = τ j) →
        F σ = F τ)
    (hosc : ∀ σ τ : BoxConfig N, |F σ - F τ| ≤ B)
    {T : ℝ} (hT : 0 ≤ T) :
    |(∫ ω, F (restrictBox N (η T ω)) ∂μ) -
        (∫ ω, jumpSemigroup (boxRate N) T F (restrictBox N (η 0 ω)) ∂μ)| ≤
      2 * B * T * Real.exp (2 * T) * (1 / 2 : ℝ) ^ (N - R) := by
  have _ : IsProbabilityMeasure μ := hη.1
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  let ind : BoxConfig N → BoxConfig N → ℝ := fun σ τ ↦ if τ = σ then 1 else 0
  let p : BoxConfig N → ℝ → ℝ := fun σ u ↦ ∫ ω, ind σ (restrictBox N (η u ω)) ∂μ
  let dp : BoxConfig N → ℝ → ℝ := fun σ u ↦
    ∫ ω, tasepLineGenerator (fun ξ ↦ ind σ (restrictBox N ξ)) (η u ω) ∂μ
  have hp_k0 : ∀ σ : BoxConfig N, ContinuousOn (dp σ) (Ici 0) ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        p σ t₂ - p σ t₁ = ∫ u in t₁..t₂, dp σ u := by
    intro σ
    have h0 := hη.2.2.2 (fun ξ ↦ ind σ (restrictBox N ξ))
      (isCylinderConfigFun_comp_restrictBox N (ind σ)) 0 Fin.elim0 Fin.elim0
      (fun i ↦ Fin.elim0 i) 0 le_rfl (fun i ↦ Fin.elim0 i)
    refine ⟨by simpa [dp] using h0.1, fun t₁ t₂ ht₁ ht₁₂ ↦ ?_⟩
    have h1 := (hη.2.2.2 (fun ξ ↦ ind σ (restrictBox N ξ))
      (isCylinderConfigFun_comp_restrictBox N (ind σ)) 0 Fin.elim0 Fin.elim0
      (fun i ↦ Fin.elim0 i) t₁ ht₁ (fun i ↦ Fin.elim0 i)).2 t₂ ht₁₂
    have hsub :
        ∫ ω, (ind σ (restrictBox N (η t₂ ω)) - ind σ (restrictBox N (η t₁ ω))) ∂μ =
        p σ t₂ - p σ t₁ :=
      integral_sub (integrable_comp_restrictBox hη N (ht₁.trans ht₁₂) (ind σ))
        (integrable_comp_restrictBox hη N ht₁ (ind σ))
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
    rw [hsub] at h1
    rw [h1, intervalIntegral.integral_of_le ht₁₂, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  let dpExt : BoxConfig N → ℝ → ℝ := fun σ s ↦ dp σ (max s 0)
  have hdpExt_cont : ∀ σ : BoxConfig N, Continuous (dpExt σ) := fun σ ↦
    (hp_k0 σ).1.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
  have hp_prim : ∀ (σ : BoxConfig N) {u : ℝ}, 0 ≤ u →
      p σ u = p σ 0 + ∫ s in (0 : ℝ)..u, dpExt σ s := fun σ {u} hu ↦ by
    have heq : ∫ s in (0 : ℝ)..u, dp σ s = ∫ s in (0 : ℝ)..u, dpExt σ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hu] at hs
        simp [dpExt, max_eq_left hs.1]
    linarith [(hp_k0 σ).2 0 u le_rfl hu, heq]
  have hp_cont : ∀ σ : BoxConfig N, ContinuousOn (p σ) (Icc 0 T) := fun σ ↦ by
    have hcont_int : Continuous (fun u ↦ p σ 0 + ∫ s in (0 : ℝ)..u, dpExt σ s) :=
      continuous_const.add
        (intervalIntegral.continuous_primitive
          (fun a b ↦ (hdpExt_cont σ).intervalIntegrable a b) 0)
    exact hcont_int.continuousOn.congr fun u hu ↦ hp_prim σ hu.1
  have hp_deriv : ∀ σ : BoxConfig N,
      ∀ u ∈ Ioo 0 T, HasDerivAt (p σ) (dp σ u) u := fun σ u hu ↦ by
    have heq : p σ =ᶠ[𝓝 u] fun s ↦ p σ 0 + ∫ r in (0 : ℝ)..s, dpExt σ r := by
      filter_upwards [Ioi_mem_nhds hu.1] with s hs
      exact hp_prim σ hs.le
    have hprim := (hasDerivAt_const u (p σ 0)).add
      (intervalIntegral.integral_hasDerivAt_right ((hdpExt_cont σ).intervalIntegrable 0 u)
        ((hdpExt_cont σ).stronglyMeasurableAtFilter volume (𝓝 u)) (hdpExt_cont σ).continuousAt)
    have hval : 0 + dpExt σ u = dp σ u := by simp [dpExt, max_eq_left hu.1.le]
    rw [hval] at hprim
    exact hprim.congr_of_eventuallyEq heq
  let Φ : ℝ → ℝ := fun u ↦
    ∑ σ : BoxConfig N, jumpSemigroup (boxRate N) (T - u) F σ * p σ u
  let Φ' : ℝ → ℝ := fun u ↦
    ∑ σ : BoxConfig N,
      (-(jumpGenerator (boxRate N) (jumpSemigroup (boxRate N) (T - u) F) σ) * p σ u +
        jumpSemigroup (boxRate N) (T - u) F σ * dp σ u)
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := by
    change ContinuousOn (fun u ↦ ∑ σ ∈ (Finset.univ : Finset (BoxConfig N)),
      jumpSemigroup (boxRate N) (T - u) F σ * p σ u) (Icc 0 T)
    refine Finset.induction_on (Finset.univ : Finset (BoxConfig N))
      (by simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T)))
      fun σ s hσ ih ↦ ?_
    have hterm : ContinuousOn (fun u ↦ jumpSemigroup (boxRate N) (T - u) F σ * p σ u) (Icc 0 T) :=
      ((continuous_jumpSemigroup_eval (boxRate N) F σ).comp
        (continuous_const.sub continuous_id)).continuousOn.mul (hp_cont σ)
    have hadd : ContinuousOn
        (fun u ↦ jumpSemigroup (boxRate N) (T - u) F σ * p σ u +
          ∑ σ' ∈ s, jumpSemigroup (boxRate N) (T - u) F σ' * p σ' u) (Icc 0 T) :=
      hterm.add ih
    simpa only [Finset.sum_insert hσ] using hadd
  have hΦ_deriv : ∀ u ∈ Ioo 0 T, HasDerivAt Φ (Φ' u) u := fun u hu ↦ by
    refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    have h1 : HasDerivAt (fun s ↦ jumpSemigroup (boxRate N) (T - s) F σ)
        (-(jumpGenerator (boxRate N) (jumpSemigroup (boxRate N) (T - u) F) σ)) u := by
      have hsub : HasDerivAt (fun s ↦ T - s) (-1) u := by
        have h := (hasDerivAt_const u T).fun_sub (hasDerivAt_id u)
        rwa [zero_sub] at h
      have hc := (hasDerivAt_jumpSemigroup (boxRate N) F σ (T - u)).comp u hsub
      rwa [mul_neg_one] at hc
    exact h1.mul (hp_deriv σ u hu)
  have hΦ_eval : ∀ u : ℝ, 0 ≤ u →
      Φ u = ∫ ω, jumpSemigroup (boxRate N) (T - u) F (restrictBox N (η u ω)) ∂μ := by
    intro u hu
    dsimp only [Φ, p]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun σ _ ↦
      (integrable_comp_restrictBox hη N hu (ind σ)).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.sum_eq_single (restrictBox N (η u ω))]
    · simp [ind]
    · intro σ _ hne; simp [ind, hne.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hΦ'_bound : ∀ u ∈ Ioo 0 T,
      |Φ' u| ≤ 2 * B * Real.exp (2 * T) * (1 / 2 : ℝ) ^ (N - R) := by
    intro u hu
    set G := jumpSemigroup (boxRate N) (T - u) F
    have hΦ'_eq : Φ' u =
        ∫ ω, (tasepLineGenerator (fun ξ ↦ G (restrictBox N ξ)) (η u ω) -
          jumpGenerator (boxRate N) G (restrictBox N (η u ω))) ∂μ := by
      dsimp only [Φ', p, dp]
      have h1 : (∑ σ : BoxConfig N,
          (-(jumpGenerator (boxRate N) G σ) * ∫ ω, ind σ (restrictBox N (η u ω)) ∂μ +
            G σ * ∫ ω,
              tasepLineGenerator (fun ξ ↦ ind σ (restrictBox N ξ)) (η u ω) ∂μ)) =
          ∫ ω, ∑ σ : BoxConfig N,
            (-(jumpGenerator (boxRate N) G σ) * ind σ (restrictBox N (η u ω)) +
              G σ *
                tasepLineGenerator (fun ξ ↦ ind σ (restrictBox N ξ)) (η u ω)) ∂μ := by
        have hterm : ∀ σ : BoxConfig N,
            (-(jumpGenerator (boxRate N) G σ) * ∫ ω, ind σ (restrictBox N (η u ω)) ∂μ +
              G σ * ∫ ω,
                tasepLineGenerator (fun ξ ↦ ind σ (restrictBox N ξ)) (η u ω) ∂μ) =
            ∫ ω, (-(jumpGenerator (boxRate N) G σ) * ind σ (restrictBox N (η u ω)) +
              G σ *
                tasepLineGenerator (fun ξ ↦ ind σ (restrictBox N ξ)) (η u ω)) ∂μ :=
          fun σ ↦ by
            rw [← integral_const_mul, ← integral_const_mul, ← integral_add
              ((integrable_comp_restrictBox hη N hu.1.le (ind σ)).const_mul _)
              ((integrable_tasepLineGenerator_comp_restrictBox hη N hu.1.le (ind σ)).const_mul _)]
        simp_rw [hterm]
        exact (integral_finsetSum Finset.univ (f := fun σ ω ↦
          -(jumpGenerator (boxRate N) G σ) * ind σ (restrictBox N (η u ω)) +
            G σ * tasepLineGenerator (fun ξ ↦ ind σ (restrictBox N ξ)) (η u ω)) fun σ _ ↦
          ((integrable_comp_restrictBox hη N hu.1.le (ind σ)).const_mul _).add
            ((integrable_tasepLineGenerator_comp_restrictBox
              hη N hu.1.le (ind σ)).const_mul _)).symm
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [Finset.sum_add_distrib]
      have hA : (∑ σ : BoxConfig N,
          -(jumpGenerator (boxRate N) G σ) * ind σ (restrictBox N (η u ω))) =
          -jumpGenerator (boxRate N) G (restrictBox N (η u ω)) := by
        rw [Finset.sum_eq_single (restrictBox N (η u ω))]
        · simp [ind]
        · intro σ _ hne; simp [ind, hne.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hB' : (∑ σ : BoxConfig N,
          G σ * tasepLineGenerator (fun ξ ↦ ind σ (restrictBox N ξ)) (η u ω)) =
          tasepLineGenerator (fun ξ ↦ G (restrictBox N ξ)) (η u ω) := by
        have hfin : ∀ H : BoxConfig N → ℝ,
            tasepLineGenerator (fun ξ ↦ H (restrictBox N ξ)) (η u ω) =
              ∑ x ∈ Finset.Icc (-(N : ℤ) - 1) (N : ℤ),
                (η u ω x : ℝ) * (1 - (η u ω (x + 1) : ℝ)) *
                  (H (restrictBox N (tasepSiteSwap (η u ω) x)) - H (restrictBox N (η u ω))) :=
          fun H ↦ by
            rw [tasepLineGenerator_def]
            refine tsum_eq_sum fun x hx ↦ ?_
            simp only [Finset.mem_Icc, not_and_or, not_le] at hx
            rcases hx with hlt | hgt
            · simp [restrictBox_tasepSiteSwap_of_lt hlt]
            · simp [restrictBox_tasepSiteSwap_of_gt hgt]
        simp_rw [hfin, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hsum_ind : ∀ τ : BoxConfig N,
            (∑ σ : BoxConfig N, G σ * ind σ τ) = G τ := fun τ ↦ by
          rw [Finset.sum_eq_single τ]
          · simp [ind]
          · intro σ _ hne; simp [ind, hne.symm]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        calc ∑ σ : BoxConfig N,
              G σ * ((η u ω x : ℝ) * (1 - (η u ω (x + 1) : ℝ)) *
                (ind σ (restrictBox N (tasepSiteSwap (η u ω) x)) -
                  ind σ (restrictBox N (η u ω))))
            = (η u ω x : ℝ) * (1 - (η u ω (x + 1) : ℝ)) *
                ((∑ σ : BoxConfig N, G σ * ind σ (restrictBox N (tasepSiteSwap (η u ω) x))) -
                  ∑ σ : BoxConfig N, G σ * ind σ (restrictBox N (η u ω))) := by
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun σ _ ↦ by ring
          _ = (η u ω x : ℝ) * (1 - (η u ω (x + 1) : ℝ)) *
                (G (restrictBox N (tasepSiteSwap (η u ω) x)) - G (restrictBox N (η u ω))) := by
                rw [hsum_ind, hsum_ind]
      rw [hA, hB']; ring
    rw [hΦ'_eq]
    have hpt : ∀ ω : Ω,
        ‖tasepLineGenerator (fun ξ ↦ G (restrictBox N ξ)) (η u ω) -
          jumpGenerator (boxRate N) G (restrictBox N (η u ω))‖ ≤
          2 * B * Real.exp (2 * T) * (1 / 2 : ℝ) ^ (N - R) := fun ω ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_tasepLineGenerator_sub_box_le N R hB hsupp hosc (by linarith [hu.2])
        (hη.2.1 u hu.1.le ω)).trans ?_
      have hexp : Real.exp (2 * (T - u)) ≤ Real.exp (2 * T) :=
        Real.exp_le_exp.mpr (by linarith [hu.1])
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by linarith)) (by positivity)
    have hint := (integrable_tasepLineGenerator_comp_restrictBox hη N hu.1.le G).sub
      (integrable_comp_restrictBox hη N hu.1.le (jumpGenerator (boxRate N) G))
    calc |∫ ω, (tasepLineGenerator (fun ξ ↦ G (restrictBox N ξ)) (η u ω) -
            jumpGenerator (boxRate N) G (restrictBox N (η u ω))) ∂μ|
        ≤ ∫ ω, ‖tasepLineGenerator (fun ξ ↦ G (restrictBox N ξ)) (η u ω) -
            jumpGenerator (boxRate N) G (restrictBox N (η u ω))‖ ∂μ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, (2 * B * Real.exp (2 * T) * (1 / 2 : ℝ) ^ (N - R)) ∂μ :=
          integral_mono hint.norm (integrable_const _) hpt
      _ = 2 * B * Real.exp (2 * T) * (1 / 2 : ℝ) ^ (N - R) := by simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ Φ' hTpos hΦ_cont hΦ_deriv
  have hΦT : Φ T = ∫ ω, F (restrictBox N (η T ω)) ∂μ := by
    simpa using hΦ_eval T hT
  have hΦ0 : Φ 0 = ∫ ω, jumpSemigroup (boxRate N) T F (restrictBox N (η 0 ω)) ∂μ := by
    simpa using hΦ_eval 0 le_rfl
  rw [← hΦT, ← hΦ0]
  have hdiff : Φ T - Φ 0 = Φ' c * T := by
    rw [hslope, sub_zero, div_mul_cancel₀ _ hTpos.ne']
  rw [hdiff, abs_mul, abs_of_pos hTpos]
  calc |Φ' c| * T ≤ (2 * B * Real.exp (2 * T) * (1 / 2 : ℝ) ^ (N - R)) * T :=
        mul_le_mul_of_nonneg_right (hΦ'_bound c hc) hT
    _ = 2 * B * T * Real.exp (2 * T) * (1 / 2 : ℝ) ^ (N - R) := by ring

end MartingaleInterpolation

/-! ### 4. Discrete Height Function & Max-Plus Comparison Against Step Initial Data -/

section BoxHeightComparison

/-- Discrete TASEP height function on `[-N, N]`:
`boxHeight N σ x = -∑_{y ∈ (x, N]} σ(y)`. -/
def boxHeight (N : ℕ) (σ : BoxConfig N) (x : ℤ) : ℤ :=
  -(((Finset.univ.filter fun j : Fin (2 * N + 1) ↦
    x < (j.val : ℤ) - (N : ℤ) ∧ σ j = true).card : ℕ) : ℤ)

lemma boxHeight_def (N : ℕ) (σ : BoxConfig N) (x : ℤ) :
    boxHeight N σ x =
      -(((Finset.univ.filter fun j : Fin (2 * N + 1) ↦
        x < (j.val : ℤ) - (N : ℤ) ∧ σ j = true).card : ℕ) : ℤ) := rfl

lemma boxHeight_nonpos (N : ℕ) (σ : BoxConfig N) (x : ℤ) : boxHeight N σ x ≤ 0 := by
  rw [boxHeight_def]; omega

lemma boxHeight_of_ge (N : ℕ) (σ : BoxConfig N) {x : ℤ} (hx : (N : ℤ) ≤ x) :
    boxHeight N σ x = 0 := by
  rw [boxHeight_def]
  have hemp : (Finset.univ.filter fun j : Fin (2 * N + 1) ↦
      x < (j.val : ℤ) - (N : ℤ) ∧ σ j = true) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]; intro hlt; omega
  simp [hemp]

lemma boxHeight_step_eq (N : ℕ) (σ : BoxConfig N) {x : ℤ}
    (hxL : -(N : ℤ) ≤ x) (hxR : x ≤ (N : ℤ)) :
    boxHeight N σ x - boxHeight N σ (x - 1) =
      if σ ⟨(x + (N : ℤ)).toNat, by omega⟩ = true then 1 else 0 := by
  let j₀ : Fin (2 * N + 1) := ⟨(x + (N : ℤ)).toNat, by omega⟩
  have hj₀ : (j₀.val : ℤ) - (N : ℤ) = x := by dsimp only [j₀]; omega
  set S₁ := Finset.univ.filter fun j : Fin (2 * N + 1) ↦
    x < (j.val : ℤ) - (N : ℤ) ∧ σ j = true
  set S₀ := Finset.univ.filter fun j : Fin (2 * N + 1) ↦
    x - 1 < (j.val : ℤ) - (N : ℤ) ∧ σ j = true
  have hnot : j₀ ∉ S₁ := by simp [S₁, hj₀]
  by_cases hσ : σ j₀ = true
  · have hEq : S₀ = insert j₀ S₁ := by
      ext j
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hlt, hj⟩
        by_cases hjeq : (j.val : ℤ) - (N : ℤ) = x
        · left; ext; dsimp only [j₀]; omega
        · right; exact ⟨by omega, hj⟩
      · rintro (rfl | ⟨hlt, hj⟩)
        · exact ⟨by omega, hσ⟩
        · exact ⟨by omega, hj⟩
    rw [boxHeight_def, boxHeight_def, ite_eq_left hσ]
    change -(S₁.card : ℤ) - -(S₀.card : ℤ) = 1
    rw [hEq, Finset.card_insert_of_notMem hnot]; push_cast; ring
  · have hEq : S₀ = S₁ := by
      ext j
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hlt, hj⟩
        refine ⟨?_, hj⟩
        by_contra hle
        have heq : j = j₀ := by ext; dsimp only [j₀]; omega
        exact hσ (heq ▸ hj)
      · intro ⟨hlt, hj⟩; exact ⟨by omega, hj⟩
    rw [boxHeight_def, boxHeight_def, ite_eq_right hσ]
    change -(S₁.card : ℤ) - -(S₀.card : ℤ) = 0
    rw [hEq]; ring

lemma boxHeight_mono_lip (N : ℕ) (σ : BoxConfig N) {x y : ℤ}
    (hxL : -(N : ℤ) - 1 ≤ x) (hxy : x ≤ y) (hyR : y ≤ (N : ℤ)) :
    0 ≤ boxHeight N σ y - boxHeight N σ x ∧
      boxHeight N σ y - boxHeight N σ x ≤ y - x := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
  have hy : y = x + (d : ℤ) := by omega
  subst hy
  clear hxy hd
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep := boxHeight_step_eq N σ (x := x + (d : ℤ) + 1) (by omega) (by omega)
      have hprev := ih (by omega)
      have h1 : x + ((d + 1 : ℕ) : ℤ) = x + (d : ℤ) + 1 := by push_cast; ring
      have h2 : (x + (d : ℤ) + 1) - 1 = x + (d : ℤ) := by ring
      rw [h1]
      rw [h2] at hstep
      split_ifs at hstep <;> constructor <;> omega

/-- Exact tropical / max-plus evolution of `boxHeight` under a single TASEP bond update. -/
lemma boxHeight_boxBondUpdate (N : ℕ) (i : Fin (2 * N)) (σ : BoxConfig N) (z : ℤ) :
    boxHeight N (boxBondUpdate N i σ) z =
      if z = (i.val : ℤ) - (N : ℤ) then
        max (boxHeight N σ (z - 1)) (boxHeight N σ (z + 1) - 1)
      else boxHeight N σ z := by
  set x₀ : ℤ := (i.val : ℤ) - (N : ℤ)
  set iL := boxLeft N i
  set iR := boxRight N i
  have hne : iL ≠ iR := boxLeft_ne_boxRight N i
  have hiL : (iL.val : ℤ) - (N : ℤ) = x₀ := rfl
  have hiR : (iR.val : ℤ) - (N : ℤ) = x₀ + 1 := by
    simp only [iR, boxRight_val, Nat.cast_add, Nat.cast_one, x₀]; ring
  have h1 := boxHeight_step_eq N σ (x := x₀) (by omega) (by omega)
  have h2 := boxHeight_step_eq N σ (x := x₀ + 1) (by omega) (by omega)
  have hidxL : (⟨(x₀ + (N : ℤ)).toNat, by omega⟩ : Fin (2 * N + 1)) = iL := by
    ext; dsimp only [iL, boxLeft, x₀]; omega
  have hidxR : (⟨(x₀ + 1 + (N : ℤ)).toNat, by omega⟩ : Fin (2 * N + 1)) = iR := by
    ext; dsimp only [iR, boxRight, x₀]; omega
  rw [hidxL] at h1
  rw [hidxR, show (x₀ + 1) - 1 = x₀ by ring] at h2
  by_cases hjump : σ iL = true ∧ σ iR = false
  · have hσL := hjump.1
    have hσR := hjump.2
    have hupd : boxBondUpdate N i σ =
        fun j ↦ if j = iL then false else if j = iR then true else σ j := by
      rw [boxBondUpdate_def, ite_eq_left hjump]
    by_cases hz : z = x₀
    · subst hz
      rw [ite_eq_left rfl]
      have hmax : max (boxHeight N σ (x₀ - 1)) (boxHeight N σ (x₀ + 1) - 1) =
          boxHeight N σ x₀ - 1 := by
        rw [ite_eq_left hσL] at h1
        rw [ite_eq_right (by simp [hσR])] at h2
        omega
      rw [hmax]
      set S := Finset.univ.filter fun j : Fin (2 * N + 1) ↦
        x₀ < (j.val : ℤ) - (N : ℤ) ∧ σ j = true
      set S' := Finset.univ.filter fun j : Fin (2 * N + 1) ↦
        x₀ < (j.val : ℤ) - (N : ℤ) ∧ boxBondUpdate N i σ j = true
      have hnot : iR ∉ S := by simp [S, hσR]
      have hEq : S' = insert iR S := by
        ext j
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hjL : j = iL
        · subst hjL; simp [hiL, hne]
        · by_cases hjR : j = iR
          · subst hjR; simp [hiR, hupd, hne.symm]
          · simp [boxBondUpdate_apply_other hjL hjR, hjR]
      rw [boxHeight_def, boxHeight_def]
      change -(S'.card : ℤ) = -(S.card : ℤ) - 1
      rw [hEq, Finset.card_insert_of_notMem hnot]; push_cast; ring
    · rw [ite_eq_right hz]
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · set S := Finset.univ.filter fun j : Fin (2 * N + 1) ↦
          z < (j.val : ℤ) - (N : ℤ) ∧ σ j = true
        set S' := Finset.univ.filter fun j : Fin (2 * N + 1) ↦
          z < (j.val : ℤ) - (N : ℤ) ∧ boxBondUpdate N i σ j = true
        have hiL_in : iL ∈ S := by simp [S, hiL, hlt, hσL]
        have hiR_not : iR ∉ S := by simp [S, hσR]
        have hEq : S' = insert iR (S.erase iL) := by
          ext j
          simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase]
          by_cases hjL : j = iL
          · subst hjL; simp [hupd, hne]
          · by_cases hjR : j = iR
            · subst hjR; simp [hupd, hne.symm, hiR]; omega
            · simp [boxBondUpdate_apply_other hjL hjR, hjL, hjR]
        rw [boxHeight_def, boxHeight_def]
        change -(S'.card : ℤ) = -(S.card : ℤ)
        have hiR_not' : iR ∉ S.erase iL := fun hm ↦ hiR_not (Finset.mem_of_mem_erase hm)
        rw [hEq, Finset.card_insert_of_notMem hiR_not', Finset.card_erase_of_mem hiL_in,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨iL, hiL_in⟩)]
      · rw [boxHeight_def, boxHeight_def]
        congr 3
        refine Finset.filter_congr fun j _ ↦ ?_
        constructor <;> intro ⟨hjl, hjσ⟩
        · have hjL : j ≠ iL := fun h ↦ by subst h; omega
          have hjR : j ≠ iR := fun h ↦ by subst h; omega
          exact ⟨hjl, by rwa [boxBondUpdate_apply_other hjL hjR] at hjσ⟩
        · have hjL : j ≠ iL := fun h ↦ by subst h; omega
          have hjR : j ≠ iR := fun h ↦ by subst h; omega
          exact ⟨hjl, by rwa [boxBondUpdate_apply_other hjL hjR]⟩
  · have hno : boxBondUpdate N i σ = σ := by rw [boxBondUpdate_def, ite_eq_right hjump]
    rw [hno]
    split_ifs with hz
    · subst hz
      cases hσL : σ iL <;> cases hσR : σ iR
      · rw [hσL] at h1; rw [hσR] at h2; simp at h1 h2; omega
      · rw [hσL] at h1; rw [hσR] at h2; simp at h1 h2; omega
      · exact False.elim (hjump ⟨hσL, hσR⟩)
      · rw [hσL] at h1; rw [hσR] at h2; simp at h1 h2; omega
    · rfl

/-- Step initial configuration on `[-N, N]` with particles at sites `≤ k` and holes at `> k`. -/
def stepBox (N : ℕ) (k : ℤ) : BoxConfig N :=
  fun j ↦ decide ((j.val : ℤ) - (N : ℤ) ≤ k)

lemma stepBox_def (N : ℕ) (k : ℤ) (j : Fin (2 * N + 1)) :
    stepBox N k j = decide ((j.val : ℤ) - (N : ℤ) ≤ k) := rfl

lemma boxHeight_stepBox (N : ℕ) {k x : ℤ}
    (_hkL : -(N : ℤ) - 1 ≤ k) (hkR : k ≤ (N : ℤ))
    (hxL : -(N : ℤ) - 1 ≤ x) (_hxR : x ≤ (N : ℤ)) :
    boxHeight N (stepBox N k) x = min (x - k) 0 := by
  rw [boxHeight_def]
  set S := Finset.univ.filter fun j : Fin (2 * N + 1) ↦
    x < (j.val : ℤ) - (N : ℤ) ∧ stepBox N k j = true
  by_cases hkx : k ≤ x
  · have hemp : S = ∅ := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, stepBox_def, decide_eq_true_eq]
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, neg_zero, min_eq_right (by omega)]
  · have hcard : S.card = (k - x).toNat := by
      have hbij : S.card = (Finset.range (k - x).toNat).card := by
        refine Finset.card_bij (fun j _ ↦ ((j.val : ℤ) - (N : ℤ) - x - 1).toNat) ?_ ?_ ?_
        · intro j hj
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, stepBox_def,
            decide_eq_true_eq] at hj
          simp only [Finset.mem_range]; omega
        · intro a ha b hb hab
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, stepBox_def,
            decide_eq_true_eq] at ha hb
          ext; omega
        · intro m hm
          simp only [Finset.mem_range] at hm
          have hmk : (m : ℤ) < k - x := by omega
          refine ⟨⟨(x + (N : ℤ) + 1 + (m : ℤ)).toNat, by omega⟩, ?_,
            by dsimp only; omega⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, stepBox_def,
            decide_eq_true_eq]
          omega
      rw [hbij, Finset.card_range]
    rw [hcard, min_eq_left (by omega)]
    omega

lemma boxBondUpdate_stepBox_empty (N : ℕ) (i : Fin (2 * N)) :
    boxBondUpdate N i (stepBox N (-(N : ℤ) - 1)) = stepBox N (-(N : ℤ) - 1) := by
  rw [boxBondUpdate_def]
  have hL : stepBox N (-(N : ℤ) - 1) (boxLeft N i) = false := by
    rw [stepBox_def, decide_eq_false_iff_not]; omega
  simp [hL]

lemma boxBondUpdate_stepBox_full (N : ℕ) (i : Fin (2 * N)) :
    boxBondUpdate N i (stepBox N (N : ℤ)) = stepBox N (N : ℤ) := by
  rw [boxBondUpdate_def]
  have hR : stepBox N (N : ℤ) (boxRight N i) = true := by
    rw [stepBox_def, decide_eq_true_eq]; simp; omega
  simp [hR]

lemma jumpSemigroup_boxRate_stepBox_empty (N : ℕ) (t : ℝ) (f : BoxConfig N → ℝ) :
    jumpSemigroup (boxRate N) t f (stepBox N (-(N : ℤ) - 1)) =
      f (stepBox N (-(N : ℤ) - 1)) := by
  let q := boxRate N
  have hinv : ∀ g : BoxConfig N → ℝ, unifStepCLM q g (stepBox N (-(N : ℤ) - 1)) =
      g (stepBox N (-(N : ℤ) - 1)) := fun g ↦ by
    rw [unifStepCLM_apply, jumpGenerator_boxRate]
    have h0 : (∑ i : Fin (2 * N), (g (boxBondUpdate N i (stepBox N (-(N : ℤ) - 1))) -
        g (stepBox N (-(N : ℤ) - 1)))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [boxBondUpdate_stepBox_empty, sub_self]
    rw [h0, mul_zero, add_zero]
  have hpow : ∀ n : ℕ, (unifStepCLM q ^ n) f (stepBox N (-(N : ℤ) - 1)) =
      f (stepBox N (-(N : ℤ) - 1)) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hinv, ih]
  change jumpSemigroup q t f (stepBox N (-(N : ℤ) - 1)) = _
  rw [jumpSemigroup_eq_tsum_unif]
  simp_rw [hpow]
  have h1 := jumpSemigroup_eq_tsum_unif q t (fun _ ↦ f (stepBox N (-(N : ℤ) - 1)))
    (stepBox N (-(N : ℤ) - 1))
  simp_rw [unifStepCLM_pow_const, jumpSemigroup_const] at h1
  exact h1.symm

lemma jumpSemigroup_boxRate_stepBox_full (N : ℕ) (t : ℝ) (f : BoxConfig N → ℝ) :
    jumpSemigroup (boxRate N) t f (stepBox N (N : ℤ)) = f (stepBox N (N : ℤ)) := by
  let q := boxRate N
  have hinv : ∀ g : BoxConfig N → ℝ, unifStepCLM q g (stepBox N (N : ℤ)) =
      g (stepBox N (N : ℤ)) := fun g ↦ by
    rw [unifStepCLM_apply, jumpGenerator_boxRate]
    have h0 : (∑ i : Fin (2 * N), (g (boxBondUpdate N i (stepBox N (N : ℤ))) -
        g (stepBox N (N : ℤ)))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [boxBondUpdate_stepBox_full, sub_self]
    rw [h0, mul_zero, add_zero]
  have hpow : ∀ n : ℕ, (unifStepCLM q ^ n) f (stepBox N (N : ℤ)) =
      f (stepBox N (N : ℤ)) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hinv, ih]
  change jumpSemigroup q t f (stepBox N (N : ℤ)) = _
  rw [jumpSemigroup_eq_tsum_unif]
  simp_rw [hpow]
  have h1 := jumpSemigroup_eq_tsum_unif q t (fun _ ↦ f (stepBox N (N : ℤ)))
    (stepBox N (N : ℤ))
  simp_rw [unifStepCLM_pow_const, jumpSemigroup_const] at h1
  exact h1.symm

/-- **Lower height tail comparison**: for any initial box configuration `σ₀` and step location
`k ∈ [-N - 1, N]`, the probability that `h_t(x) < c` is bounded above by the corresponding
step-initial probability shifted by `h_0(k)`. -/
theorem jumpSemigroup_boxRate_height_lt_le {N : ℕ} (σ₀ : BoxConfig N) {k x : ℤ}
    (hkL : -(N : ℤ) - 1 ≤ k) (hkR : k ≤ (N : ℤ))
    (hxL : -(N : ℤ) - 1 ≤ x) (hxR : x ≤ (N : ℤ))
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    jumpSemigroup (boxRate N) t
        (fun σ ↦ if ((boxHeight N σ x : ℤ) : ℝ) < c then (1 : ℝ) else 0) σ₀ ≤
      jumpSemigroup (boxRate N) t
        (fun τ ↦ if ((boxHeight N σ₀ k : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ) < c
          then (1 : ℝ) else 0) (stepBox N k) := by
  let Inv : Set (Fin 2 → BoxConfig N) :=
    {τ | ∀ z : ℤ, -(N : ℤ) - 1 ≤ z → z ≤ (N : ℤ) →
      boxHeight N σ₀ k + boxHeight N (τ 1) z ≤ boxHeight N (τ 0) z}
  have hInv : ∀ i : Fin (2 * N), ∀ τ ∈ Inv, multiBoxUpdate N 2 i τ ∈ Inv := by
    intro i τ hτ z hzL hzR
    simp only [Inv, Set.mem_ofPred_eq, multiBoxUpdate_apply] at hτ ⊢
    rw [boxHeight_boxBondUpdate, boxHeight_boxBondUpdate]
    split_ifs with hz
    · have h1 := hτ (z - 1) (by omega) (by omega)
      have h2 := hτ (z + 1) (by omega) (by omega)
      omega
    · exact hτ z hzL hzR
  have hinit : ![σ₀, stepBox N k] ∈ Inv := by
    intro z hzL hzR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [boxHeight_stepBox N hkL hkR hzL hzR]
    rcases le_total z k with hzk | hkz
    · have hb := boxHeight_mono_lip N σ₀ hzL hzk hkR
      rw [min_eq_left (by omega)]; omega
    · have hb := boxHeight_mono_lip N σ₀ hkL hkz hzR
      rw [min_eq_right (by omega)]; omega
  have hle := jumpSemigroup_multiBoxRate_le_of_invariant hInv
    (F := fun τ ↦ if ((boxHeight N (τ 0) x : ℤ) : ℝ) < c then (1 : ℝ) else 0)
    (G := fun τ ↦
      if ((boxHeight N σ₀ k : ℤ) : ℝ) + ((boxHeight N (τ 1) x : ℤ) : ℝ) < c
      then (1 : ℝ) else 0)
    (fun τ hτ ↦ by
      have hx := hτ x hxL hxR
      have hxr : ((boxHeight N σ₀ k : ℤ) : ℝ) + ((boxHeight N (τ 1) x : ℤ) : ℝ) ≤
          ((boxHeight N (τ 0) x : ℤ) : ℝ) := by exact_mod_cast hx
      split_ifs with h1 h2
      · exact le_rfl
      · linarith
      · exact zero_le_one
      · exact le_rfl) ht hinit
  have h0 := jumpSemigroup_multiBoxRate_comp_eval N 2
    (fun σ ↦ if ((boxHeight N σ x : ℤ) : ℝ) < c then (1 : ℝ) else 0)
    0 t ![σ₀, stepBox N k]
  have h1 := jumpSemigroup_multiBoxRate_comp_eval N 2
    (fun τ ↦
      if ((boxHeight N σ₀ k : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ) < c
      then (1 : ℝ) else 0)
    1 t ![σ₀, stepBox N k]
  simpa [h0, h1] using hle

/-- **Upper height tail comparison**: if `h_0` is pointwise dominated by the finite maximum of
shifted step-initial heights `a_j + h(stepBox N (k_j))`, then the probability that `h_t(x) > c`
is bounded above by the union-bound sum of the shifted step-initial upper-tail probabilities. -/
theorem jumpSemigroup_boxRate_height_gt_le {N m : ℕ} (σ₀ : BoxConfig N)
    (k : Fin m → ℤ) (a : Fin m → ℤ)
    (hdom : ∀ z : ℤ, -(N : ℤ) - 1 ≤ z → z ≤ (N : ℤ) →
      ∃ j : Fin m, boxHeight N σ₀ z ≤ a j + boxHeight N (stepBox N (k j)) z)
    {x : ℤ} (hxL : -(N : ℤ) - 1 ≤ x) (hxR : x ≤ (N : ℤ))
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    jumpSemigroup (boxRate N) t
        (fun σ ↦ if c < ((boxHeight N σ x : ℤ) : ℝ) then (1 : ℝ) else 0) σ₀ ≤
      ∑ j : Fin m, jumpSemigroup (boxRate N) t
        (fun τ ↦ if c < ((a j : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ)
          then (1 : ℝ) else 0)
        (stepBox N (k j)) := by
  let τ₀ : Fin (m + 1) → BoxConfig N := Fin.cons σ₀ (fun j ↦ stepBox N (k j))
  let Inv : Set (Fin (m + 1) → BoxConfig N) :=
    {τ | ∀ z : ℤ, -(N : ℤ) - 1 ≤ z → z ≤ (N : ℤ) →
      ∃ j : Fin m, boxHeight N (τ 0) z ≤ a j + boxHeight N (τ j.succ) z}
  have hInv : ∀ i : Fin (2 * N), ∀ τ ∈ Inv, multiBoxUpdate N (m + 1) i τ ∈ Inv := by
    intro i τ hτ z hzL hzR
    simp only [Inv, Set.mem_ofPred_eq, multiBoxUpdate_apply] at hτ ⊢
    rw [boxHeight_boxBondUpdate]
    split_ifs with hz
    · obtain ⟨j₁, hj₁⟩ := hτ (z - 1) (by omega) (by omega)
      obtain ⟨j₂, hj₂⟩ := hτ (z + 1) (by omega) (by omega)
      rcases le_total (boxHeight N (τ 0) (z - 1)) (boxHeight N (τ 0) (z + 1) - 1) with hle | hle
      · refine ⟨j₂, ?_⟩
        rw [boxHeight_boxBondUpdate, ite_eq_left hz]
        omega
      · refine ⟨j₁, ?_⟩
        rw [boxHeight_boxBondUpdate, ite_eq_left hz]
        omega
    · obtain ⟨j, hj⟩ := hτ z hzL hzR
      refine ⟨j, ?_⟩
      rw [boxHeight_boxBondUpdate, ite_eq_right hz]
      exact hj
  have hinit : τ₀ ∈ Inv := fun z hzL hzR ↦ by
    simpa [τ₀] using hdom z hzL hzR
  let F : (Fin (m + 1) → BoxConfig N) → ℝ :=
    fun τ ↦ if c < ((boxHeight N (τ 0) x : ℤ) : ℝ) then (1 : ℝ) else 0
  let G : (Fin (m + 1) → BoxConfig N) → ℝ :=
    fun τ ↦ ∑ j : Fin m,
      if c < ((a j : ℤ) : ℝ) + ((boxHeight N (τ j.succ) x : ℤ) : ℝ) then (1 : ℝ) else 0
  have hFG : ∀ τ ∈ Inv, F τ ≤ G τ := fun τ hτ ↦ by
    dsimp only [F, G]
    by_cases hc : c < ((boxHeight N (τ 0) x : ℤ) : ℝ)
    · rw [ite_eq_left hc]
      obtain ⟨j, hj⟩ := hτ x hxL hxR
      have hjr : ((boxHeight N (τ 0) x : ℤ) : ℝ) ≤
          ((a j : ℤ) : ℝ) + ((boxHeight N (τ j.succ) x : ℤ) : ℝ) := by exact_mod_cast hj
      have hterm : (if c < ((a j : ℤ) : ℝ) + ((boxHeight N (τ j.succ) x : ℤ) : ℝ)
          then (1 : ℝ) else 0) = 1 := ite_eq_left (hc.trans_le hjr)
      calc (1 : ℝ)
          = if c < ((a j : ℤ) : ℝ) + ((boxHeight N (τ j.succ) x : ℤ) : ℝ)
              then (1 : ℝ) else 0 := hterm.symm
        _ ≤ ∑ l : Fin m,
              if c < ((a l : ℤ) : ℝ) + ((boxHeight N (τ l.succ) x : ℤ) : ℝ)
              then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun l : Fin m ↦
              if c < ((a l : ℤ) : ℝ) + ((boxHeight N (τ l.succ) x : ℤ) : ℝ)
              then (1 : ℝ) else 0)
            (fun l _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ j)
    · rw [ite_eq_right hc]
      exact Finset.sum_nonneg fun l _ ↦ by split_ifs <;> norm_num
  have hle := jumpSemigroup_multiBoxRate_le_of_invariant hInv hFG ht hinit
  have h0 := jumpSemigroup_multiBoxRate_comp_eval N (m + 1)
    (fun σ ↦ if c < ((boxHeight N σ x : ℤ) : ℝ) then (1 : ℝ) else 0) 0 t τ₀
  have hGsum : jumpSemigroup (multiBoxRate N (m + 1)) t G τ₀ =
      ∑ j : Fin m, jumpSemigroup (boxRate N) t
        (fun τ ↦ if c < ((a j : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ)
          then (1 : ℝ) else 0)
        (stepBox N (k j)) := by
    have hG_eq : G = ∑ j : Fin m, fun τ : Fin (m + 1) → BoxConfig N ↦
        if c < ((a j : ℤ) : ℝ) + ((boxHeight N (τ j.succ) x : ℤ) : ℝ)
        then (1 : ℝ) else 0 := by
      ext τ; simp [G]
    rw [hG_eq, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [τ₀] using jumpSemigroup_multiBoxRate_comp_eval N (m + 1)
      (fun τ ↦ if c < ((a j : ℤ) : ℝ) + ((boxHeight N τ x : ℤ) : ℝ)
        then (1 : ℝ) else 0)
      j.succ t τ₀
  rw [← hGsum]
  simpa [F, τ₀, h0] using hle

end BoxHeightComparison

end ProbabilityTheory
