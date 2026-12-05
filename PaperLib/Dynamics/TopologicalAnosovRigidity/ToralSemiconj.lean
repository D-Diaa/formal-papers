module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralIndex
public import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.LinearLift

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Toral Anosov Semiconjugacy and Singleton Periodic Fibers

This module constructs the canonical Franks semiconjugacy `h : 𝕋^n → 𝕋^n` from a toral
topological Anosov homeomorphism `f : 𝕋^n ≃ₜ 𝕋^n` to its induced hyperbolic toral automorphism
`F_A`, establishes uniqueness of bounded-displacement semiconjugacy lifts and compatibility with
the local bracket, and proves exact fixed-point counting for `F_C^m`, periodic lift
surjectivity, and singleton fibers over periodic points.

## Main declarations

- `Dynamics.exists_toralSemiconj`: Neumann-series construction of the continuous semiconjugacy
  `h : 𝕋^n → 𝕋^n` with bounded-displacement `ℤ^n`-equivariant lift `hLift : ℝ^n → ℝ^n`.
- `Dynamics.eq_of_bounded_displacement_semiconj`: uniqueness of bounded-displacement lifts
  semiconjugating `fLift` to `L_A`.
- `Dynamics.semiconj_br_eq`: compatibility of a bounded-displacement semiconjugacy lift with
  the canonical local bracket.
- `Dynamics.exists_fixedPoint_shadowing_periodic`: periodic shadowing helper yielding a periodic
  point of period `r` shadowing any `r`-periodic pseudo-orbit.
- `Dynamics.card_fixedPoints_toralAuto_eq_abs_det`: exact fixed-point cardinality
  `#Fix(F_C^m) = |det(I - C^m)|` for hyperbolic `C`.
- `Dynamics.exists_fixedPoint_lift_over_periodic`: surjectivity on periodic points with exact
  lift matching under `hLift`.
- `Dynamics.eq_of_semiconj_eq_periodic`: singleton fibers over periodic points for a continuous
  semiconjugacy injective on all periodic point sets.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set TauCeti Topology

/-! ### 1. Hyperbolic projections, Neumann-series semiconjugacy, and uniqueness -/

section NeumannSemiconjugacy

variable {n : ℕ}

/-- Every continuous `ℤ^n`-periodic map `φ : ℝ^n → ℝ^n` is globally bounded. -/
theorem exists_bound_of_continuous_periodic
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hφ : Continuous φ)
    (hper : ∀ x k, φ (x + euclideanIntCastHom n k) = φ x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ x‖ ≤ M := by
  let R : ℝ := Real.sqrt (n : ℝ) + 1
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨M₀, hM₀⟩ :=
    (hK.image hφ.norm).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  let k : Fin n → ℤ := fun i ↦ -⌊x.ofLp i⌋
  let y : EuclideanSpace ℝ (Fin n) := x + euclideanIntCastHom n k
  have hy_ball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ (n : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖y.ofLp i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hyi : y.ofLp i = x.ofLp i - (⌊x.ofLp i⌋ : ℝ) := by
              change x.ofLp i + ((-⌊x.ofLp i⌋ : ℤ) : ℝ) = _
              push_cast
              ring
            have h0 : 0 ≤ y.ofLp i := by
              rw [hyi]; linarith [Int.floor_le (x.ofLp i)]
            have h1 : y.ofLp i ≤ 1 := by
              rw [hyi]; linarith [Int.lt_floor_add_one (x.ofLp i)]
            rw [Real.norm_eq_abs, abs_of_nonneg h0]
            nlinarith
        _ = (n : ℝ) := by simp
    have hnorm : ‖y‖ ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg y)]
      exact Real.sqrt_le_sqrt hsq
    dsimp only [R]
    linarith
  have hy_le : ‖φ y‖ ≤ M₀ := by
    have hmem := Metric.mem_closedBall.mp (hM₀ ⟨y, hy_ball, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
    exact hmem
  rw [← hper x k]
  exact hy_le.trans (le_max_left _ _)

lemma mul_pow_eq_one_of_mul_eq_one' {α : Type*} [Monoid α] {a b : α}
    (hab : a * b = 1) (k : ℕ) : a ^ k * b ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a ^ (k + 1) * b ^ (k + 1) = a ^ k * (a * b) * b ^ k := by
          rw [pow_succ, pow_succ']; simp only [mul_assoc]
      _ = 1 := by rw [hab, mul_one, ih]

lemma map_pow_Fs_mem {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) (k : ℕ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Fs) :
    euclideanMatrixCLM (A ^ k) v ∈ Fs := by
  have hmapFs := (isEuclideanHyperbolicMatrixWith_iff.mp hA).2.2.2.2.2.2.2.1
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply]
    rw [← hmapFs]
    exact Submodule.mem_map_of_mem ih

lemma map_pow_Fu_mem {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) (k : ℕ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ Fu) :
    euclideanMatrixCLM (unimodularInvMatrix A ^ k) w ∈ Fu :=
  map_pow_Fs_mem hA.unimodularInvMatrix k hw

lemma map_A_pow_Fu_mem {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) (k : ℕ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ Fu) :
    euclideanMatrixCLM (A ^ k) w ∈ Fu := by
  have hdet := hA.abs_det_eq_one
  have hmapFu := (isEuclideanHyperbolicMatrixWith_iff.mp hA).2.2.2.2.2.2.2.2.1
  have hstep : ∀ u ∈ Fu, euclideanMatrixCLM A u ∈ Fu := fun u hu ↦ by
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp (hmapFu.symm ▸ hu)
    change euclideanMatrixCLM A (euclideanMatrixCLM (unimodularInvMatrix A) v) ∈ Fu
    rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
      mul_unimodularInvMatrix_of_abs_det_eq_one hdet, euclideanMatrixCLM_one]
    exact hv
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply]
    exact hstep _ ih

private lemma mem_Fs_of_bounded_forward_clm {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam B : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam)
    {v₀ : EuclideanSpace ℝ (Fin n)}
    (hfwd : ∀ k : ℕ, ‖euclideanMatrixCLM (A ^ k) v₀‖ ≤ B) : v₀ ∈ Fs := by
  have hdet := hA.abs_det_eq_one
  have hle : ∀ k : ℕ,
      dist ((euclideanLinearHomeomorph hdet ^ (k : ℤ)) 0)
        ((euclideanLinearHomeomorph hdet ^ (k : ℤ)) v₀) ≤ max B 0 := fun k ↦ by
    have h0 : (euclideanLinearHomeomorph hdet ^ (k : ℤ)) 0 = 0 := by
      rw [zpow_natCast]
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Homeomorph.mul_apply, ih, euclideanLinearHomeomorph_apply, map_zero]
    have hv : (euclideanLinearHomeomorph hdet ^ (k : ℤ)) v₀ =
        euclideanMatrixCLM (A ^ k) v₀ := by
      clear h0
      rw [zpow_natCast]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Homeomorph.mul_apply, ih, euclideanLinearHomeomorph_apply,
          pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply]
    rw [h0, hv, dist_zero_left]
    exact (hfwd k).trans (le_max_left B 0)
  have hmem := hA.localStableSet_euclideanLinearHomeomorph_subset (max B 0) 0 hle
  simpa using hmem

private lemma mem_Fu_of_bounded_backward_clm {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam B : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam)
    {v₀ : EuclideanSpace ℝ (Fin n)}
    (hbwd : ∀ k : ℕ, ‖euclideanMatrixCLM (unimodularInvMatrix A ^ k) v₀‖ ≤ B) : v₀ ∈ Fu :=
  mem_Fs_of_bounded_forward_clm hA.unimodularInvMatrix hbwd

/-- **Uniqueness of bounded-displacement semiconjugacies**: any two maps `h₁, h₂ : ℝ^n → ℝ^n`
at bounded distance from each other that both semiconjugate `fLift` to `L_A` coincide. -/
theorem eq_of_bounded_displacement_semiconj
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbd : ∃ B : ℝ, ∀ x, ‖h₁ x - h₂ x‖ ≤ B)
    (hsem₁ : ∀ x, h₁ (fLift x) = euclideanMatrixCLM A (h₁ x))
    (hsem₂ : ∀ x, h₂ (fLift x) = euclideanMatrixCLM A (h₂ x)) :
    h₁ = h₂ := by
  obtain ⟨B, hB⟩ := hbd
  have hdet := hA.abs_det_eq_one
  have hcompl := (isEuclideanHyperbolicMatrixWith_iff.mp hA).2.2.2.2.1
  have hsem_symm (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (hsem : ∀ x, h (fLift x) = euclideanMatrixCLM A (h x)) (x : EuclideanSpace ℝ (Fin n)) :
      h (fLift.symm x) = euclideanMatrixCLM (unimodularInvMatrix A) (h x) := by
    have h1 := congrArg (euclideanMatrixCLM (unimodularInvMatrix A)) (hsem (fLift.symm x))
    rw [fLift.apply_symm_apply, ← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
      unimodularInvMatrix_mul_of_abs_det_eq_one hdet, euclideanMatrixCLM_one,
      ContinuousLinearMap.id_apply] at h1
    exact h1.symm
  have hpow (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (hsem : ∀ x, h (fLift x) = euclideanMatrixCLM A (h x)) (k : ℕ)
      (x : EuclideanSpace ℝ (Fin n)) :
      h ((fLift ^ k) x) = euclideanMatrixCLM (A ^ k) (h x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Homeomorph.mul_apply, hsem, ih, pow_succ', euclideanMatrixCLM_mul,
        ContinuousLinearMap.comp_apply]
  have hpow_symm (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (hsem : ∀ x, h (fLift x) = euclideanMatrixCLM A (h x)) (k : ℕ)
      (x : EuclideanSpace ℝ (Fin n)) :
      h ((fLift.symm ^ k) x) = euclideanMatrixCLM (unimodularInvMatrix A ^ k) (h x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Homeomorph.mul_apply, hsem_symm h hsem, ih, pow_succ',
        euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply]
  funext x
  have hfwd : ∀ k : ℕ, ‖euclideanMatrixCLM (A ^ k) (h₁ x - h₂ x)‖ ≤ B := fun k ↦ by
    rw [map_sub, ← hpow h₁ hsem₁ k x, ← hpow h₂ hsem₂ k x]
    exact hB ((fLift ^ k) x)
  have hbwd : ∀ k : ℕ,
      ‖euclideanMatrixCLM (unimodularInvMatrix A ^ k) (h₁ x - h₂ x)‖ ≤ B := fun k ↦ by
    rw [map_sub, ← hpow_symm h₁ hsem₁ k x, ← hpow_symm h₂ hsem₂ k x]
    exact hB ((fLift.symm ^ k) x)
  have hmem : h₁ x - h₂ x ∈ Fs ⊓ Fu :=
    ⟨mem_Fs_of_bounded_forward_clm hA hfwd, mem_Fu_of_bounded_backward_clm hA hbwd⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- **Franks Neumann-series semiconjugacy**: given a lift `fLift` of `f : 𝕋^n ≃ₜ 𝕋^n` with
Euclidean hyperbolic induced matrix `A`, there exists a continuous map `h : 𝕋^n → 𝕋^n` with
continuous `ℤ^n`-equivariant bounded-displacement lift `hLift : ℝ^n → ℝ^n` semiconjugating
`fLift` to `L_A` and `f` to `toralAuto hA.abs_det_eq_one`. -/
theorem exists_toralSemiconj
    {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam)
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    (heq : ∀ x k,
      fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A.mulVec k)) :
    ∃ (h : C(EuclideanTorus n, EuclideanTorus n))
      (hLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))) (B : ℝ),
      0 ≤ B ∧
      (∀ x, euclideanTorusMk n (hLift x) = h (euclideanTorusMk n x)) ∧
      (∀ x k, hLift (x + euclideanIntCastHom n k) = hLift x + euclideanIntCastHom n k) ∧
      (∀ x, ‖hLift x - x‖ ≤ B) ∧
      (∀ x, hLift (fLift x) = euclideanMatrixCLM A (hLift x)) ∧
      Function.Semiconj h f (toralAuto hA.abs_det_eq_one) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨hdet, hC, hlam0, hlam1, hcompl, _, _, _, _, hconFs, hconFu⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp hA
  let Ps : E →L[ℝ] E := (Fs.projection Fu hcompl).toContinuousLinearMap
  let Pu : E →L[ℝ] E := (Fu.projection Fs hcompl.symm).toContinuousLinearMap
  have hPs_mem : ∀ x : E, Ps x ∈ Fs := fun x ↦ Submodule.projection_apply_mem hcompl x
  have hPu_mem : ∀ x : E, Pu x ∈ Fu := fun x ↦ Submodule.projection_apply_mem hcompl.symm x
  have hPs_add_Pu : ∀ x : E, Ps x + Pu x = x :=
    fun x ↦ Submodule.projection_add_projection_eq_self hcompl x
  let φ : E → E := fun x ↦ fLift x - euclideanMatrixCLM A x
  have hφ_cont : Continuous φ := fLift.continuous.sub (euclideanMatrixCLM A).continuous
  have hφ_per : ∀ x k, φ (x + euclideanIntCastHom n k) = φ x := fun x k ↦ by
    dsimp only [φ]
    rw [heq x k, map_add, euclideanMatrixCLM_euclideanIntCastHom]
    abel
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := exists_bound_of_continuous_periodic hφ_cont hφ_per
  -- Unstable series: `u_u x = ∑' k, L_{(A^\sharp)^(k+1)} (Pu (φ ((fLift ^ k) x)))`.
  let termU : ℕ → E → E := fun k x ↦
    euclideanMatrixCLM (unimodularInvMatrix A ^ (k + 1)) (Pu (φ ((fLift ^ k) x)))
  let boundU : ℕ → ℝ := fun k ↦ C * (‖Pu‖ * Mφ) * lam ^ (k + 1)
  have htermU_le : ∀ k x, ‖termU k x‖ ≤ boundU k := fun k x ↦ by
    have h1 := hconFu (k + 1) (Pu (φ ((fLift ^ k) x))) (hPu_mem _)
    have h2 : ‖Pu (φ ((fLift ^ k) x))‖ ≤ ‖Pu‖ * Mφ :=
      (Pu.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMφ _) (norm_nonneg Pu))
    calc ‖termU k x‖ ≤ C * lam ^ (k + 1) * ‖Pu (φ ((fLift ^ k) x))‖ := h1
      _ ≤ C * lam ^ (k + 1) * (‖Pu‖ * Mφ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = boundU k := by dsimp only [boundU]; ring
  have hboundU_sum : Summable boundU := by
    have hgeo : Summable (fun k : ℕ ↦ lam ^ k) := summable_geometric_of_lt_one hlam0.le hlam1
    have hshift : Summable (fun k : ℕ ↦ lam ^ (k + 1)) := by
      simpa only [pow_succ] using hgeo.mul_right lam
    exact hshift.mul_left (C * (‖Pu‖ * Mφ))
  have htermU_cont : ∀ k, Continuous (termU k) := fun k ↦
    (euclideanMatrixCLM _).continuous.comp
      (Pu.continuous.comp (hφ_cont.comp (fLift ^ k).continuous))
  have huU_cont : Continuous (fun x ↦ ∑' k, termU k x) :=
    continuous_tsum htermU_cont hboundU_sum htermU_le
  -- Stable series: `u_s x = - ∑' k, L_{A^k} (Ps (φ ((fLift.symm ^ (k+1)) x)))`.
  let termS : ℕ → E → E := fun k x ↦
    euclideanMatrixCLM (A ^ k) (Ps (φ ((fLift.symm ^ (k + 1)) x)))
  let boundS : ℕ → ℝ := fun k ↦ C * (‖Ps‖ * Mφ) * lam ^ k
  have htermS_le : ∀ k x, ‖termS k x‖ ≤ boundS k := fun k x ↦ by
    have h1 := hconFs k (Ps (φ ((fLift.symm ^ (k + 1)) x))) (hPs_mem _)
    have h2 : ‖Ps (φ ((fLift.symm ^ (k + 1)) x))‖ ≤ ‖Ps‖ * Mφ :=
      (Ps.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMφ _) (norm_nonneg Ps))
    calc ‖termS k x‖ ≤ C * lam ^ k * ‖Ps (φ ((fLift.symm ^ (k + 1)) x))‖ := h1
      _ ≤ C * lam ^ k * (‖Ps‖ * Mφ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = boundS k := by dsimp only [boundS]; ring
  have hboundS_sum : Summable boundS :=
    (summable_geometric_of_lt_one hlam0.le hlam1).mul_left (C * (‖Ps‖ * Mφ))
  have htermS_cont : ∀ k, Continuous (termS k) := fun k ↦
    (euclideanMatrixCLM _).continuous.comp
      (Ps.continuous.comp (hφ_cont.comp (fLift.symm ^ (k + 1)).continuous))
  have huS_cont : Continuous (fun x ↦ - ∑' k, termS k x) :=
    (continuous_tsum htermS_cont hboundS_sum htermS_le).neg
  let uU : E → E := fun x ↦ ∑' k, termU k x
  let uS : E → E := fun x ↦ - ∑' k, termS k x
  let hLift : C(E, E) := ⟨fun x ↦ x + uS x + uU x, (continuous_id.add huS_cont).add huU_cont⟩
  -- Norm bound `‖hLift x - x‖ ≤ B`.
  let B : ℝ := (∑' k, boundS k) + (∑' k, boundU k)
  have hB_nn : 0 ≤ B := add_nonneg
    (tsum_nonneg fun k ↦ by dsimp only [boundS]; positivity)
    (tsum_nonneg fun k ↦ by dsimp only [boundU]; positivity)
  have hbd : ∀ x, ‖hLift x - x‖ ≤ B := fun x ↦ by
    have hsub : hLift x - x = uS x + uU x := by
      change (x + uS x + uU x) - x = uS x + uU x
      abel
    rw [hsub]
    have hs_sum : Summable (fun k ↦ ‖termS k x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ htermS_le k x) hboundS_sum
    have hu_sum : Summable (fun k ↦ ‖termU k x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ htermU_le k x) hboundU_sum
    have h1 : ‖uS x‖ ≤ ∑' k, boundS k := by
      dsimp only [uS]
      rw [norm_neg]
      exact (norm_tsum_le_tsum_norm hs_sum).trans
        (hs_sum.tsum_le_tsum (fun k ↦ htermS_le k x) hboundS_sum)
    have h2 : ‖uU x‖ ≤ ∑' k, boundU k :=
      (norm_tsum_le_tsum_norm hu_sum).trans
        (hu_sum.tsum_le_tsum (fun k ↦ htermU_le k x) hboundU_sum)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  -- `ℤ^n`-equivariance of `hLift`.
  have hLift_eq : ∀ x k,
      hLift (x + euclideanIntCastHom n k) = hLift x + euclideanIntCastHom n k := fun x k ↦ by
    have huU_per : uU (x + euclideanIntCastHom n k) = uU x := by
      dsimp only [uU, termU]
      congr 1
      funext j
      rw [toralLift_pow_equivariant heq j x k, hφ_per]
    have huS_per : uS (x + euclideanIntCastHom n k) = uS x := by
      dsimp only [uS, termS]
      congr 2
      funext j
      rw [toralLift_pow_equivariant (toralLift_symm_equivariant hdet heq) (j + 1) x k, hφ_per]
    change (x + euclideanIntCastHom n k) + uS (x + euclideanIntCastHom n k) +
      uU (x + euclideanIntCastHom n k) = (x + uS x + uU x) + euclideanIntCastHom n k
    rw [huU_per, huS_per]
    abel
  -- Semiconjugacy `hLift (fLift x) = L_A (hLift x)`.
  have hLift_sem : ∀ x, hLift (fLift x) = euclideanMatrixCLM A (hLift x) := fun x ↦ by
    have huU_sum : Summable (fun k ↦ termU k x) :=
      Summable.of_norm_bounded hboundU_sum (fun k ↦ htermU_le k x)
    have huU_eq : euclideanMatrixCLM A (uU x) = Pu (φ x) + uU (fLift x) := by
      dsimp only [uU]
      rw [(euclideanMatrixCLM A).map_tsum huU_sum]
      have hterm : ∀ k : ℕ, euclideanMatrixCLM A (termU k x) =
          euclideanMatrixCLM (unimodularInvMatrix A ^ k) (Pu (φ ((fLift ^ k) x))) := fun k ↦ by
        dsimp only [termU]
        rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul, pow_succ', ← mul_assoc,
          mul_unimodularInvMatrix_of_abs_det_eq_one hdet, one_mul]
      simp_rw [hterm]
      have hsum' : Summable (fun k ↦
          euclideanMatrixCLM (unimodularInvMatrix A ^ k) (Pu (φ ((fLift ^ k) x)))) := by
        simpa only [hterm] using (euclideanMatrixCLM A).summable huU_sum
      rw [hsum'.tsum_eq_zero_add]
      refine congrArg₂ (· + ·) (by simp) (tsum_congr fun k ↦ ?_)
      dsimp only [termU]
      rw [pow_succ fLift k, Homeomorph.mul_apply]
    have huS_sum_fx : Summable (fun k ↦ termS k (fLift x)) :=
      Summable.of_norm_bounded hboundS_sum (fun k ↦ htermS_le k (fLift x))
    have huS_sum_x : Summable (fun k ↦ termS k x) :=
      Summable.of_norm_bounded hboundS_sum (fun k ↦ htermS_le k x)
    have huS_eq : euclideanMatrixCLM A (uS x) = Ps (φ x) + uS (fLift x) := by
      have hfx : ∑' k, termS k (fLift x) = Ps (φ x) + euclideanMatrixCLM A (∑' k, termS k x) := by
        rw [huS_sum_fx.tsum_eq_zero_add, (euclideanMatrixCLM A).map_tsum huS_sum_x]
        refine congrArg₂ (· + ·) (by dsimp only [termS]; simp [pow_one, fLift.symm_apply_apply])
          (tsum_congr fun k ↦ ?_)
        dsimp only [termS]
        rw [pow_succ fLift.symm (k + 1), Homeomorph.mul_apply, fLift.symm_apply_apply,
          pow_succ' A k, euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply]
      dsimp only [uS]
      rw [map_neg, hfx]
      abel
    change fLift x + uS (fLift x) + uU (fLift x) = euclideanMatrixCLM A (x + uS x + uU x)
    rw [map_add, map_add, huS_eq, huU_eq]
    have hsumφ : Ps (φ x) + Pu (φ x) = fLift x - euclideanMatrixCLM A x := hPs_add_Pu (φ x)
    calc fLift x + uS (fLift x) + uU (fLift x)
        = euclideanMatrixCLM A x + (fLift x - euclideanMatrixCLM A x) +
            uS (fLift x) + uU (fLift x) := by abel
      _ = euclideanMatrixCLM A x + (Ps (φ x) + Pu (φ x)) +
            uS (fLift x) + uU (fLift x) := by rw [← hsumφ]
      _ = euclideanMatrixCLM A x + (Ps (φ x) + uS (fLift x)) +
            (Pu (φ x) + uU (fLift x)) := by abel
  -- Descend `hLift` to `h : C(𝕋^n, 𝕋^n)`.
  let hFun : EuclideanTorus n → EuclideanTorus n :=
    Quotient.lift (fun x ↦ euclideanTorusMk n (hLift x)) fun x y hxy ↦ by
      have hsub : x - y ∈ euclideanIntLattice n := by
        have h1 : euclideanTorusMk n x = euclideanTorusMk n y := Quotient.sound hxy
        exact euclideanTorusMk_eq_iff.mp h1
      obtain ⟨k, hk⟩ := hsub
      have hx : x = y + euclideanIntCastHom n k := by rw [hk]; abel
      rw [hx, hLift_eq, map_add]
      have hk0 : euclideanTorusMk n (euclideanIntCastHom n k) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨k, rfl⟩
      rw [hk0, add_zero]
  have hh_lift : ∀ x, euclideanTorusMk n (hLift x) = hFun (euclideanTorusMk n x) := fun _ ↦ rfl
  have hh_cont : Continuous hFun :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr <|
      (continuous_euclideanTorusMk n).comp hLift.continuous
  let h : C(EuclideanTorus n, EuclideanTorus n) := ⟨hFun, hh_cont⟩
  have hh_sem : Function.Semiconj h f (toralAuto hA.abs_det_eq_one) := fun q ↦ by
    obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk n q
    change hFun (f (euclideanTorusMk n x)) =
      toralAuto hA.abs_det_eq_one (hFun (euclideanTorusMk n x))
    rw [← hlift x, ← hh_lift (fLift x), hLift_sem x, ← hh_lift x, toralAuto_mk]
  exact ⟨h, hLift, B, hB_nn, hh_lift, hLift_eq, hbd, hLift_sem, hh_sem⟩

/-- If two points have bounded forward orbit distance under `fLift`, their images under a
bounded-displacement semiconjugacy `hLift` differ by an element of `Fs`. -/
theorem sub_mem_Fs_of_bounded_forward
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam B₁ B₂ : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam)
    {hLift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbd : ∀ x, ‖hLift x - x‖ ≤ B₁)
    (hsem : ∀ x, hLift (fLift x) = euclideanMatrixCLM A (hLift x))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hfwd : ∀ k : ℕ, dist ((fLift ^ (k : ℤ)) x) ((fLift ^ (k : ℤ)) y) ≤ B₂) :
    hLift y - hLift x ∈ Fs := by
  have hpow : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)),
      hLift ((fLift ^ (k : ℤ)) z) = euclideanMatrixCLM (A ^ k) (hLift z) := fun k ↦ by
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Nat.cast_add, Nat.cast_one, add_comm (k : ℤ) 1, zpow_add, zpow_one,
        Homeomorph.mul_apply, hsem, ih, pow_succ', euclideanMatrixCLM_mul,
        ContinuousLinearMap.comp_apply]
  refine mem_Fs_of_bounded_forward_clm hA (B := 2 * B₁ + B₂) fun k ↦ ?_
  rw [map_sub, ← hpow k y, ← hpow k x]
  have h1 := hbd ((fLift ^ (k : ℤ)) y)
  have h2 := hbd ((fLift ^ (k : ℤ)) x)
  have h3 : ‖(fLift ^ (k : ℤ)) y - (fLift ^ (k : ℤ)) x‖ ≤ B₂ := by
    rw [← dist_eq_norm, dist_comm]; exact hfwd k
  have hsplit : hLift ((fLift ^ (k : ℤ)) y) - hLift ((fLift ^ (k : ℤ)) x) =
      (hLift ((fLift ^ (k : ℤ)) y) - (fLift ^ (k : ℤ)) y) -
      (hLift ((fLift ^ (k : ℤ)) x) - (fLift ^ (k : ℤ)) x) +
      ((fLift ^ (k : ℤ)) y - (fLift ^ (k : ℤ)) x) := by abel
  rw [hsplit]
  calc ‖(hLift ((fLift ^ (k : ℤ)) y) - (fLift ^ (k : ℤ)) y) -
          (hLift ((fLift ^ (k : ℤ)) x) - (fLift ^ (k : ℤ)) x) +
          ((fLift ^ (k : ℤ)) y - (fLift ^ (k : ℤ)) x)‖
      ≤ ‖(hLift ((fLift ^ (k : ℤ)) y) - (fLift ^ (k : ℤ)) y) -
          (hLift ((fLift ^ (k : ℤ)) x) - (fLift ^ (k : ℤ)) x)‖ +
        ‖(fLift ^ (k : ℤ)) y - (fLift ^ (k : ℤ)) x‖ := norm_add_le _ _
    _ ≤ (‖hLift ((fLift ^ (k : ℤ)) y) - (fLift ^ (k : ℤ)) y‖ +
          ‖hLift ((fLift ^ (k : ℤ)) x) - (fLift ^ (k : ℤ)) x‖) +
        ‖(fLift ^ (k : ℤ)) y - (fLift ^ (k : ℤ)) x‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ 2 * B₁ + B₂ := by linarith

/-- If two points have bounded backward orbit distance under `fLift`, their images under a
bounded-displacement semiconjugacy `hLift` differ by an element of `Fu`. -/
theorem sub_mem_Fu_of_bounded_backward
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam B₁ B₂ : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam)
    {hLift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbd : ∀ x, ‖hLift x - x‖ ≤ B₁)
    (hsem : ∀ x, hLift (fLift x) = euclideanMatrixCLM A (hLift x))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hbwd : ∀ k : ℕ, dist ((fLift ^ (-(k : ℤ))) x) ((fLift ^ (-(k : ℤ))) y) ≤ B₂) :
    hLift y - hLift x ∈ Fu := by
  have hdet := hA.abs_det_eq_one
  have hsem_symm : ∀ z, hLift (fLift.symm z) =
      euclideanMatrixCLM (unimodularInvMatrix A) (hLift z) := fun z ↦ by
    have h1 := congrArg (euclideanMatrixCLM (unimodularInvMatrix A)) (hsem (fLift.symm z))
    rw [fLift.apply_symm_apply, ← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
      unimodularInvMatrix_mul_of_abs_det_eq_one hdet, euclideanMatrixCLM_one,
      ContinuousLinearMap.id_apply] at h1
    exact h1.symm
  refine sub_mem_Fs_of_bounded_forward (B₂ := B₂) hA.unimodularInvMatrix hbd hsem_symm fun k ↦ ?_
  have hzpow : ∀ z, (fLift.symm ^ (k : ℤ)) z = (fLift ^ (-(k : ℤ))) z := fun z ↦ by
    rw [zpow_neg, ← inv_zpow]; rfl
  rw [hzpow x, hzpow y]
  exact hbwd k

/-- A bounded-displacement semiconjugacy `hLift` sends the canonical local bracket `D.br a b`
to `π_{Fs}(hLift b) + π_{Fu}(hLift a)`. -/
theorem semiconj_br_eq
    {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C lam B : ℝ}
    (hA : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam)
    (D : ToralLocalBracket f fLift A)
    {hLift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbd : ∀ x, ‖hLift x - x‖ ≤ B)
    (hsem : ∀ x, hLift (fLift x) = euclideanMatrixCLM A (hLift x))
    {a b : EuclideanSpace ℝ (Fin n)} (hab : dist a b < D.δ₀) :
    let hcompl := (isEuclideanHyperbolicMatrixWith_iff.mp hA).2.2.2.2.1
    hLift (D.br a b) =
      Fs.projection Fu hcompl (hLift b) + Fu.projection Fs hcompl.symm (hLift a) := by
  intro hcompl
  obtain ⟨hs_mem, hu_mem⟩ := D.hbr_mem a b hab
  have h1 : hLift (D.br a b) - hLift a ∈ Fs :=
    sub_mem_Fs_of_bounded_forward (B₂ := D.ε₀) hA hbd hsem (fun k ↦ hs_mem k)
  have h2 : hLift (D.br a b) - hLift b ∈ Fu :=
    sub_mem_Fu_of_bounded_backward (B₂ := D.ε₀) hA hbd hsem (fun k ↦ hu_mem k)
  have hPu_eq : Fu.projection Fs hcompl.symm (hLift (D.br a b)) =
      Fu.projection Fs hcompl.symm (hLift a) := by
    have hzero : Fu.projection Fs hcompl.symm (hLift (D.br a b) - hLift a) = 0 := by
      have hmem1 : Fu.projection Fs hcompl.symm (hLift (D.br a b) - hLift a) ∈ Fu :=
        Submodule.projection_apply_mem hcompl.symm _
      have hmem2 : Fu.projection Fs hcompl.symm (hLift (D.br a b) - hLift a) ∈ Fs := by
        have hsum := Submodule.projection_add_projection_eq_self hcompl
          (hLift (D.br a b) - hLift a)
        have heq : Fu.projection Fs hcompl.symm (hLift (D.br a b) - hLift a) =
            (hLift (D.br a b) - hLift a) -
              Fs.projection Fu hcompl (hLift (D.br a b) - hLift a) :=
          eq_sub_of_add_eq' hsum
        rw [heq]
        exact Fs.sub_mem h1 (Submodule.projection_apply_mem hcompl _)
      have hbot : Fu.projection Fs hcompl.symm (hLift (D.br a b) - hLift a) ∈ Fs ⊓ Fu :=
        ⟨hmem2, hmem1⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  have hPs_eq : Fs.projection Fu hcompl (hLift (D.br a b)) =
      Fs.projection Fu hcompl (hLift b) := by
    have hzero : Fs.projection Fu hcompl (hLift (D.br a b) - hLift b) = 0 := by
      have hmem1 : Fs.projection Fu hcompl (hLift (D.br a b) - hLift b) ∈ Fs :=
        Submodule.projection_apply_mem hcompl _
      have hmem2 : Fs.projection Fu hcompl (hLift (D.br a b) - hLift b) ∈ Fu := by
        have hsum := Submodule.projection_add_projection_eq_self hcompl
          (hLift (D.br a b) - hLift b)
        have heq : Fs.projection Fu hcompl (hLift (D.br a b) - hLift b) =
            (hLift (D.br a b) - hLift b) -
              Fu.projection Fs hcompl.symm (hLift (D.br a b) - hLift b) :=
          eq_sub_of_add_eq hsum
        rw [heq]
        exact Fu.sub_mem h2 (Submodule.projection_apply_mem hcompl.symm _)
      have hbot : Fs.projection Fu hcompl (hLift (D.br a b) - hLift b) ∈ Fs ⊓ Fu :=
        ⟨hmem1, hmem2⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  rw [← hPs_eq, ← hPu_eq, Submodule.projection_add_projection_eq_self hcompl]

end NeumannSemiconjugacy

/-! ### 2. Periodic shadowing, linear fixed-point count, and singleton periodic fibers -/

section PeriodicBijectivity

variable {n : ℕ}

/-- Any `r`-periodic (`1 ≤ r`) `δ`-pseudo-orbit of a topological Anosov homeomorphism `f` is
`ε`-shadowed by a fixed point of `f ^ r`, provided `2 * ε ≤ c` where `c` is an expansivity
constant of `f`. -/
theorem exists_fixedPoint_shadowing_periodic {X : Type*} [MetricSpace X] {f : X ≃ₜ X}
    {c ε : ℝ} (hexp : IsTwoSidedExpansiveWith c f) (hshad : HasTwoSidedShadowing f)
    (hε_pos : 0 < ε) (h2ε : 2 * ε ≤ c) :
    ∃ δ > 0, ∀ {r : ℕ}, 1 ≤ r → ∀ (ξ : ℤ → X),
      IsTwoSidedPseudoOrbit f δ ξ → (∀ t : ℤ, ξ (t + (r : ℤ)) = ξ t) →
      ∃ p : X, p ∈ Function.fixedPoints ⇑(f ^ r) ∧ TwoSidedShadows f ε p ξ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hshad ε hε_pos
  refine ⟨δ, hδ_pos, fun {r} _ ξ hξ_po hξ_per ↦ ?_⟩
  obtain ⟨p, hp⟩ := hδ ξ hξ_po
  refine ⟨p, ?_, hp⟩
  change (f ^ r) p = p
  refine (hexp.2 fun t ↦ ?_).symm
  have htr : (f ^ t) ((f ^ r) p) = (f ^ (t + (r : ℤ))) p := by
    rw [← zpow_natCast f r, ← Homeomorph.mul_apply, ← zpow_add]
  rw [htr]
  have h1 : dist ((f ^ t) p) (ξ t) < ε := hp.2 t
  have h2 : dist ((f ^ (t + (r : ℤ))) p) (ξ t) < ε := by
    rw [← hξ_per t]
    exact hp.2 (t + (r : ℤ))
  have htri := dist_triangle_right ((f ^ t) p) ((f ^ (t + (r : ℤ))) p) (ξ t)
  linarith

private lemma injective_one_sub_pow_clm {C : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C_hyp lam : ℝ}
    (hC : IsEuclideanHyperbolicMatrixWith C Fs Fu C_hyp lam) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - euclideanMatrixCLM (C ^ m)) := by
  obtain ⟨hdet, _, hlam0, hlam1, hcompl, _, _, _, _, hconFs, hconFu⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp hC
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  have hfix : euclideanMatrixCLM (C ^ m) v = v := by
    have h0 : v - euclideanMatrixCLM (C ^ m) v = 0 := hv
    exact (sub_eq_zero.mp h0).symm
  have hfix_inv : euclideanMatrixCLM (unimodularInvMatrix C ^ m) v = v := by
    have h1 := congrArg (euclideanMatrixCLM (unimodularInvMatrix C ^ m)) hfix
    rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
      mul_pow_eq_one_of_mul_eq_one' (unimodularInvMatrix_mul_of_abs_det_eq_one hdet) m,
      euclideanMatrixCLM_one, ContinuousLinearMap.id_apply] at h1
    exact h1.symm
  have hpow : ∀ k : ℕ, euclideanMatrixCLM (C ^ (k * m)) v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_mul, one_mul, pow_add, euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply,
        hfix, ih]
  have hpow_inv : ∀ k : ℕ, euclideanMatrixCLM (unimodularInvMatrix C ^ (k * m)) v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_mul, one_mul, pow_add, euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply,
        hfix_inv, ih]
  have hv_top : v ∈ Fs ⊔ Fu := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨vs, hvs, vu, hvu, hv_eq⟩ := Submodule.mem_sup.mp hv_top
  have hvs_fix : euclideanMatrixCLM (C ^ m) vs = vs := by
    have hdiff : (euclideanMatrixCLM (C ^ m) vs - vs) +
        (euclideanMatrixCLM (C ^ m) vu - vu) = 0 := by
      have hsum : euclideanMatrixCLM (C ^ m) vs + euclideanMatrixCLM (C ^ m) vu = vs + vu := by
        rw [← map_add, hv_eq, hfix]
      calc (euclideanMatrixCLM (C ^ m) vs - vs) + (euclideanMatrixCLM (C ^ m) vu - vu)
          = (euclideanMatrixCLM (C ^ m) vs + euclideanMatrixCLM (C ^ m) vu) - (vs + vu) := by abel
        _ = 0 := sub_eq_zero.mpr hsum
    have hmem : euclideanMatrixCLM (C ^ m) vs - vs ∈ Fs ⊓ Fu := by
      refine ⟨Fs.sub_mem (map_pow_Fs_mem hC m hvs) hvs, ?_⟩
      have heq : euclideanMatrixCLM (C ^ m) vs - vs = -(euclideanMatrixCLM (C ^ m) vu - vu) :=
        eq_neg_of_add_eq_zero_left hdiff
      rw [heq]
      exact Fu.neg_mem (Fu.sub_mem (map_A_pow_Fu_mem hC m hvu) hvu)
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hvu_fix : euclideanMatrixCLM (unimodularInvMatrix C ^ m) vu = vu := by
    have h1 : euclideanMatrixCLM (C ^ m) vu = vu := by
      have hsum : euclideanMatrixCLM (C ^ m) vs + euclideanMatrixCLM (C ^ m) vu = vs + vu := by
        rw [← map_add, hv_eq, hfix]
      rw [hvs_fix] at hsum
      exact add_left_cancel hsum
    have h2 := congrArg (euclideanMatrixCLM (unimodularInvMatrix C ^ m)) h1
    rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
      mul_pow_eq_one_of_mul_eq_one' (unimodularInvMatrix_mul_of_abs_det_eq_one hdet) m,
      euclideanMatrixCLM_one, ContinuousLinearMap.id_apply] at h2
    exact h2.symm
  have hvs_pow : ∀ k : ℕ, euclideanMatrixCLM (C ^ (k * m)) vs = vs := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_mul, one_mul, pow_add, euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply,
        hvs_fix, ih]
  have hvu_pow : ∀ k : ℕ, euclideanMatrixCLM (unimodularInvMatrix C ^ (k * m)) vu = vu := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_mul, one_mul, pow_add, euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply,
        hvu_fix, ih]
  have hvs0 : vs = 0 := by
    have hbd : ∀ k : ℕ, ‖vs‖ ≤ C_hyp * ‖vs‖ * (lam ^ m) ^ k := fun k ↦ by
      have h1 := hconFs (k * m) vs hvs
      rw [hvs_pow k, mul_comm k m, pow_mul] at h1
      linarith
    have hlam_m : lam ^ m < 1 := pow_lt_one₀ hlam0.le hlam1 (by omega)
    have htend : Tendsto (fun k : ℕ ↦ C_hyp * ‖vs‖ * (lam ^ m) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlam_m).const_mul (C_hyp * ‖vs‖)
    exact norm_le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbd))
  have hvu0 : vu = 0 := by
    have hbd : ∀ k : ℕ, ‖vu‖ ≤ C_hyp * ‖vu‖ * (lam ^ m) ^ k := fun k ↦ by
      have h1 := hconFu (k * m) vu hvu
      rw [hvu_pow k, mul_comm k m, pow_mul] at h1
      linarith
    have hlam_m : lam ^ m < 1 := pow_lt_one₀ hlam0.le hlam1 (by omega)
    have htend : Tendsto (fun k : ℕ ↦ C_hyp * ‖vu‖ * (lam ^ m) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlam_m).const_mul (C_hyp * ‖vu‖)
    exact norm_le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbd))
  rw [← hv_eq, hvs0, hvu0, add_zero]

/-- For a Euclidean hyperbolic matrix `C` and `m ≥ 1`, the linear operator `I - L_{C^m}` has
nonzero determinant. -/
theorem det_one_sub_pow_clm_ne_zero {C : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C_hyp lam : ℝ}
    (hC : IsEuclideanHyperbolicMatrixWith C Fs Fu C_hyp lam) {m : ℕ} (hm : 1 ≤ m) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - euclideanMatrixCLM (C ^ m)).det ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - euclideanMatrixCLM (C ^ m)
  have hinj : Function.Injective L.toLinearMap := injective_one_sub_pow_clm hC hm
  let e := LinearEquiv.ofInjectiveEndo L.toLinearMap hinj
  have hmul : LinearMap.det L.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : L.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ e.apply_symm_apply v
    rw [hcomp, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one hmul

/-- **Exact fixed-point count for hyperbolic toral automorphisms**: for a Euclidean hyperbolic
matrix `C` and `m ≥ 1`, `#Fix(F_C^m) = |det(I - C^m)|`. -/
theorem card_fixedPoints_toralAuto_eq_abs_det (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C_hyp lam : ℝ}
    (hC : IsEuclideanHyperbolicMatrixWith C Fs Fu C_hyp lam) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (Function.fixedPoints ⇑((toralAuto hC.abs_det_eq_one) ^ m)) =
      (((1 : Matrix (Fin n) (Fin n) ℤ) - C ^ m).det).natAbs := by
  let E := EuclideanSpace ℝ (Fin n)
  let oE := euclideanOrientation n hn
  let oT := torusOrientation n hn
  let F : EuclideanTorus n ≃ₜ EuclideanTorus n := (toralAuto hC.abs_det_eq_one) ^ m
  let FC : C(EuclideanTorus n, EuclideanTorus n) := ⟨⇑F, F.continuous⟩
  let FLift : C(E, E) := ⟨⇑(euclideanMatrixCLM (C ^ m)), (euclideanMatrixCLM (C ^ m)).continuous⟩
  have hliftF : ∀ x, euclideanTorusMk n (FLift x) = FC (euclideanTorusMk n x) := fun x ↦ by
    change euclideanTorusMk n (euclideanMatrixCLM (C ^ m) x) =
      ((toralAuto hC.abs_det_eq_one) ^ m) (euclideanTorusMk n x)
    rw [← toralEndo_mk, toralEndo_pow]
    clear hm
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', Homeomorph.mul_apply, ih, coe_toralAuto]
  have heqF : ∀ x k,
      FLift (x + euclideanIntCastHom n k) =
        FLift x + euclideanIntCastHom n ((C ^ m).mulVec k) :=
    fun x k ↦ by
      change euclideanMatrixCLM (C ^ m) (x + euclideanIntCastHom n k) =
        euclideanMatrixCLM (C ^ m) x + euclideanIntCastHom n ((C ^ m).mulVec k)
      rw [map_add, euclideanMatrixCLM_euclideanIntCastHom]
  have hF_exp : IsTwoSidedExpansive F :=
    (isTwoSidedExpansive_pow_iff_of_compactSpace (by omega : 0 < m)).mpr
      (IsEuclideanHyperbolicMatrix.isTwoSidedExpansive_toralAuto ⟨Fs, Fu, C_hyp, lam, hC⟩)
  have hfin : {q : EuclideanTorus n | FC q = q}.Finite := by
    obtain ⟨c, hc_pos, hc⟩ := hF_exp
    have hdiscr : ∀ q₁ ∈ {q : EuclideanTorus n | FC q = q},
        ∀ q₂ ∈ {q : EuclideanTorus n | FC q = q}, dist q₁ q₂ ≤ c → q₁ = q₂ := by
      intro q₁ hq₁ q₂ hq₂ hdist
      refine hc fun k ↦ ?_
      have hfix : ∀ (q : EuclideanTorus n), FC q = q → ∀ t : ℤ, (F ^ t) q = q := by
        intro q hq t
        have hnat : ∀ j : ℕ, (F ^ j) q = q := fun j ↦ by
          induction j with
          | zero => rfl
          | succ j ih => rw [pow_succ', Homeomorph.mul_apply, ih]; exact hq
        cases t with
        | ofNat j => simpa [Int.ofNat_eq_natCast] using hnat j
        | negSucc j =>
          rw [zpow_negSucc, ← inv_pow]
          have hsym : F.symm q = q := F.injective (by rw [F.apply_symm_apply]; exact hq.symm)
          have hnat' : ∀ r : ℕ, (F.symm ^ r) q = q := fun r ↦ by
            induction r with
            | zero => rfl
            | succ r ih => rw [pow_succ', Homeomorph.mul_apply, ih]; exact hsym
          exact hnat' (j + 1)
      rw [hfix q₁ hq₁ k, hfix q₂ hq₂ k]
      exact hdist
    by_contra hinf
    have hcl : IsClosed {q : EuclideanTorus n | FC q = q} :=
      isClosed_eq FC.continuous continuous_id
    let emb := (Set.not_finite.mp hinf).natEmbedding
    let u : ℕ → EuclideanTorus n := fun i ↦ (emb i).1
    have hu_mem : ∀ i, u i ∈ {q : EuclideanTorus n | FC q = q} := fun i ↦ (emb i).2
    have hu_inj : Function.Injective u := fun i j hij ↦ emb.injective (Subtype.ext hij)
    obtain ⟨x, -, φ, hφ_mono, hφ_lim⟩ :=
      hcl.isCompact.tendsto_subseq hu_mem
    have hcauchy := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq c hc_pos
    obtain ⟨N, hN⟩ := hcauchy
    have hdist : dist (u (φ N)) (u (φ (N + 1))) ≤ c :=
      (hN N le_rfl (N + 1) (Nat.le_succ N)).le
    have heq := hdiscr _ (hu_mem (φ N)) _ (hu_mem (φ (N + 1))) hdist
    have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
    exact hne (hu_inj heq)
  have hsum := sum_localIndex_sub_eq_det hn FC FLift (C ^ m) hliftF heqF hfin
  let L : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E - euclideanMatrixCLM (C ^ m)
  have hL_det : L.det ≠ 0 := det_one_sub_pow_clm_ne_zero hC hm
  let eL : E ≃L[ℝ] E := L.toContinuousLinearEquivOfDetNeZero hL_det
  have heL_apply : ∀ x : E, eL x = L x := L.toContinuousLinearEquivOfDetNeZero_apply hL_det
  let fL : C(E, E) := ⟨⇑eL, eL.continuous⟩
  have hconst : ∀ q ∈ hfin.toFinset,
      oT.localIndex oT ⟨fun z ↦ z - FC z, continuous_id.sub FC.continuous⟩ q =
      oE.localIndex oE fL 0 := by
    intro q hq
    have hq_fix : FC q = q := hfin.mem_toFinset.mp hq
    obtain ⟨p, rfl⟩ := surjective_euclideanTorusMk n q
    have hdiff : euclideanTorusMk n (FLift p) = euclideanTorusMk n p :=
      (hliftF p).trans hq_fix
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp hdiff
    have hloc := localIndex_toralSub_eq_liftSub hn FC FLift hliftF p k
    have hfun1 :
        (⟨fun z ↦ z - (FLift z - euclideanIntCastHom n k),
            continuous_id.sub (FLift.continuous.sub continuous_const)⟩ : C(E, E)) =
        (ContinuousMap.addRight (euclideanIntCastHom n k)).comp fL := by
      refine ContinuousMap.ext fun z ↦ ?_
      change z - (euclideanMatrixCLM (C ^ m) z - euclideanIntCastHom n k) =
        eL z + euclideanIntCastHom n k
      rw [heL_apply]
      change z - (euclideanMatrixCLM (C ^ m) z - euclideanIntCastHom n k) =
        (z - euclideanMatrixCLM (C ^ m) z) + euclideanIntCastHom n k
      abel
    have hshift : fL.comp (ContinuousMap.addRight p) =
        (ContinuousMap.addRight (fL p)).comp fL := by
      refine ContinuousMap.ext fun z ↦ ?_
      change eL (z + p) = eL z + eL p
      exact map_add eL z p
    have hidx_p : oE.localIndex oE fL p = oE.localIndex oE fL 0 := by
      have h1 := localIndex_comp_addRight hn fL p 0
      rw [zero_add, hshift, localIndex_addRight_comp hn fL (fL p) 0] at h1
      exact h1.symm
    change oT.localIndex oT ⟨fun z ↦ z - FC z, continuous_id.sub FC.continuous⟩
      (euclideanTorusMk n p) = _
    rw [hloc, hfun1, localIndex_addRight_comp hn fL (euclideanIntCastHom n k) p, hidx_p]
  have hsum' : (hfin.toFinset.card : ℤ) * oE.localIndex oE fL 0 =
      ((1 : Matrix (Fin n) (Fin n) ℤ) - C ^ m).det := by
    rw [← hsum, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hidx_abs : (oE.localIndex oE fL 0).natAbs = 1 := by
    have hcomp := localIndex_comp_homeomorph_left oE oE oE (finrank_euclidean n)
      eL.symm.toHomeomorph fL 0
    have hcomp_id : ((eL.symm.toHomeomorph : C(E, E)).comp fL) = ContinuousMap.addRight 0 := by
      refine ContinuousMap.ext fun z ↦ ?_
      change eL.symm (eL z) = z + 0
      rw [eL.symm_apply_apply, add_zero]
    rw [hcomp_id, HomologicalOrientation.localIndex_addRight oE (finrank_euclidean n) 0 0] at hcomp
    have hnat := congrArg Int.natAbs hcomp.symm
    rw [Int.natAbs_mul] at hnat
    exact Nat.eq_one_of_mul_eq_one_right hnat
  have hcard_eq : hfin.toFinset.card =
      (((1 : Matrix (Fin n) (Fin n) ℤ) - C ^ m).det).natAbs := by
    have := congrArg Int.natAbs hsum'
    rw [Int.natAbs_mul, Int.natAbs_natCast, hidx_abs, mul_one] at this
    exact this
  have hfp_eq : Function.fixedPoints ⇑F = {q : EuclideanTorus n | FC q = q} := rfl
  rw [hfp_eq, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin, hcard_eq]

/-- Surjectivity on periodic points with exact lift matching: for any `m ≥ 1` and any `yL ∈ ℝ^n`
whose projection `π yL` is fixed by `(toralAuto hC)^m`, there exists `xL ∈ ℝ^n` whose projection
`π xL` is fixed by `g ^ m` and satisfying `hLift xL = yL`. -/
theorem exists_fixedPoint_lift_over_periodic (hn : 1 ≤ n)
    {g : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {gLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C_hyp lam : ℝ}
    (hC : IsEuclideanHyperbolicMatrixWith C Fs Fu C_hyp lam)
    (hlift : ∀ x, euclideanTorusMk n (gLift x) = g (euclideanTorusMk n x))
    (heq : ∀ x k,
      gLift (x + euclideanIntCastHom n k) = gLift x + euclideanIntCastHom n (C.mulVec k))
    {hLift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hLift_eq : ∀ x k, hLift (x + euclideanIntCastHom n k) = hLift x + euclideanIntCastHom n k)
    (hLift_sem : ∀ x, hLift (gLift x) = euclideanMatrixCLM C (hLift x))
    {m : ℕ} (hm : 1 ≤ m) {yL : EuclideanSpace ℝ (Fin n)}
    {k : Fin n → ℤ} (hyL : euclideanMatrixCLM (C ^ m) yL = yL + euclideanIntCastHom n k) :
    ∃ xL : EuclideanSpace ℝ (Fin n),
      (gLift ^ m) xL = xL + euclideanIntCastHom n k ∧
      euclideanTorusMk n xL ∈ Function.fixedPoints ⇑(g ^ m) ∧
      hLift xL = yL := by
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : C(E, E) := ⟨fun x ↦ x - (gLift ^ m) x, continuous_id.sub (gLift ^ m).continuous⟩
  let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - euclideanMatrixCLM (C ^ m)
  have hdiff_per : ∀ x v, (Φ (x + euclideanIntCastHom n v) - L (x + euclideanIntCastHom n v)) =
      Φ x - L x := fun x v ↦ by
    change ((x + euclideanIntCastHom n v) - (gLift ^ m) (x + euclideanIntCastHom n v)) -
        ((x + euclideanIntCastHom n v) -
          euclideanMatrixCLM (C ^ m) (x + euclideanIntCastHom n v)) =
      (x - (gLift ^ m) x) - (x - euclideanMatrixCLM (C ^ m) x)
    rw [toralLift_pow_equivariant heq m x v, map_add, euclideanMatrixCLM_euclideanIntCastHom]
    abel
  obtain ⟨M, -, hM⟩ := exists_bound_of_continuous_periodic
    (Φ.continuous.sub L.continuous) hdiff_per
  have hsurj := exists_preimage_of_bounded_sub_linear hn Φ L
    (det_one_sub_pow_clm_ne_zero hC hm) ⟨M, hM⟩
  obtain ⟨xL, hxL⟩ := hsurj (-euclideanIntCastHom n k)
  have hxg : (gLift ^ m) xL = xL + euclideanIntCastHom n k := by
    have h1 : xL - (gLift ^ m) xL = -euclideanIntCastHom n k := hxL
    calc (gLift ^ m) xL = xL - (xL - (gLift ^ m) xL) := by abel
      _ = xL - (-euclideanIntCastHom n k) := by rw [h1]
      _ = xL + euclideanIntCastHom n k := by abel
  have hfix : euclideanTorusMk n xL ∈ Function.fixedPoints ⇑(g ^ m) := by
    change (g ^ m) (euclideanTorusMk n xL) = euclideanTorusMk n xL
    have hsem := toralLift_zpow_semiconj hlift (m : ℤ) xL
    simp only [zpow_natCast] at hsem
    rw [← hsem, hxg, map_add]
    have hk0 : euclideanTorusMk n (euclideanIntCastHom n k) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨k, rfl⟩
    rw [hk0, add_zero]
  have hpow_sem : ∀ (r : ℕ) (z : E),
      hLift ((gLift ^ r) z) = euclideanMatrixCLM (C ^ r) (hLift z) := fun r ↦ by
    induction r with
    | zero => intro z; simp
    | succ r ih =>
      intro z
      rw [pow_succ', Homeomorph.mul_apply, hLift_sem, ih, pow_succ', euclideanMatrixCLM_mul,
        ContinuousLinearMap.comp_apply]
  have hh_eq : hLift xL = yL := by
    refine injective_one_sub_pow_clm hC hm ?_
    change hLift xL - euclideanMatrixCLM (C ^ m) (hLift xL) = yL - euclideanMatrixCLM (C ^ m) yL
    rw [← hpow_sem m xL, hxg, hLift_eq xL k, hyL]
    abel
  exact ⟨xL, hxg, hfix, hh_eq⟩

/-- Elementary finite pigeonhole: if `S` is finite, `f '' S = T`, and `Nat.card S = Nat.card T`,
then `f` is injective on `S`. -/
theorem injOn_of_image_eq_of_natCard_eq {α β : Type*} {f : α → β} {S : Set α} {T : Set β}
    (hS : S.Finite) (himg : f '' S = T) (hcard : Nat.card S = Nat.card T) :
    Set.InjOn f S := by
  intro x hx y hy hxy
  by_contra hne
  have himg' : f '' (S \ {x}) = T := by
    rw [← himg]
    refine Set.Subset.antisymm (Set.image_mono Set.sdiff_subset) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzx : z = x
    · subst hzx
      exact ⟨y, ⟨hy, fun h ↦ hne h.symm⟩, hxy.symm⟩
    · exact ⟨z, ⟨hz, hzx⟩, rfl⟩
  have hle : T.ncard ≤ (S \ {x}).ncard := by
    rw [← himg']
    exact Set.ncard_image_le (hS.subset Set.sdiff_subset)
  have hsub : (S \ {x}).ncard + 1 = S.ncard := by
    rw [Set.ncard_sdiff_singleton_add_one hx hS]
  have hncard : S.ncard = T.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact hcard
  omega

/-- **Singleton fibers over periodic points**: if `h : 𝕋^n → 𝕋^n` continuously semiconjugates a
topological Anosov homeomorphism `g` to an expansive homeomorphism `F` and is injective on
`Fix(g ^ r)` for every `r ≥ 1`, then for every `m ≥ 1` and `p ∈ Fix(g ^ m)`, the fiber of `h`
over `h p` is `{p}`. -/
theorem eq_of_semiconj_eq_periodic {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {g : X ≃ₜ X} {F : Y ≃ₜ Y} {h : X → Y}
    (hg_TA : IsTopologicalAnosov g) (hF_exp : IsTwoSidedExpansive F)
    (hh_cont : Continuous h) (hsem : Function.Semiconj h g F)
    (hinj : ∀ r : ℕ, 1 ≤ r → Set.InjOn h (Function.fixedPoints ⇑(g ^ r)))
    {m : ℕ} (hm : 1 ≤ m) {p x : X}
    (hp : p ∈ Function.fixedPoints ⇑(g ^ m)) (hx : h x = h p) :
    x = p := by
  obtain ⟨c_g, hc_g_pos, hc_g⟩ := hg_TA.1
  obtain ⟨c_F, hc_F_pos, hc_F⟩ := hF_exp
  have hh_unif : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous hh_cont
  have hsem_zpow : ∀ (t : ℤ) (z : X), h ((g ^ t) z) = (F ^ t) (h z) := fun t ↦ by
    have hnat : ∀ (r : ℕ) (z : X), h ((g ^ r) z) = (F ^ r) (h z) := fun r ↦ by
      induction r with
      | zero => intro z; rfl
      | succ r ih =>
        intro z
        rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hsem, ih]
    cases t with
    | ofNat r => simpa [Int.ofNat_eq_natCast] using hnat r
    | negSucc r =>
      have hsem_inv : ∀ z : X, h (g.symm z) = F.symm (h z) := fun z ↦ by
        apply F.injective
        rw [← hsem, g.apply_symm_apply, F.apply_symm_apply]
      have hnat' : ∀ (r : ℕ) (z : X), h ((g.symm ^ r) z) = (F.symm ^ r) (h z) := fun r ↦ by
        induction r with
        | zero => intro z; rfl
        | succ r ih =>
          intro z
          rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hsem_inv, ih]
      intro z
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      exact hnat' (r + 1) z
  have hFp_fix : (F ^ (m : ℤ)) (h p) = h p := by
    rw [← hsem_zpow (m : ℤ) p, zpow_natCast]
    exact congrArg h hp
  have hFp_mod : ∀ a b : ℤ, (m : ℤ) ∣ (a - b) → (F ^ a) (h p) = (F ^ b) (h p) := by
    intro a b ⟨k, hk⟩
    have ha : a = b + (m : ℤ) * k := by linarith
    have hmul : ∀ j : ℤ, (F ^ ((m : ℤ) * j)) (h p) = h p := fun j ↦ by
      rw [zpow_mul]
      have hnat : ∀ r : ℕ, ((F ^ (m : ℤ)) ^ r) (h p) = h p := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Homeomorph.mul_apply, ih, hFp_fix]
      cases j with
      | ofNat r => simpa [Int.ofNat_eq_natCast] using hnat r
      | negSucc r =>
        rw [zpow_negSucc, ← inv_pow]
        have hsym : (F ^ (m : ℤ)).symm (h p) = h p :=
          (F ^ (m : ℤ)).injective (by rw [(F ^ (m : ℤ)).apply_symm_apply, hFp_fix])
        have hnat' : ∀ r : ℕ, ((F ^ (m : ℤ)).symm ^ r) (h p) = h p := fun r ↦ by
          induction r with
          | zero => rfl
          | succ r ih => rw [pow_succ', Homeomorph.mul_apply, ih, hsym]
        exact hnat' (r + 1)
    rw [ha, add_comm, zpow_add, Homeomorph.mul_apply]
    have hcomm : (F ^ ((m : ℤ) * k)) ((F ^ b) (h p)) = (F ^ b) ((F ^ ((m : ℤ) * k)) (h p)) := by
      rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add, add_comm]
    rw [hcomm, hmul k]
  have hp_mul : ∀ k : ℕ, p ∈ Function.fixedPoints ⇑(g ^ (k * m)) := fun k ↦ by
    change (g ^ (k * m)) p = p
    rw [mul_comm k m, pow_mul]
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Homeomorph.mul_apply, ih]; exact hp
  -- Forward closeness of `g^(N*m) x` to `p` (generalized to any homeomorphism step `g'` with
  -- same properties, applied both to `g` and `g.symm`).
  have hclose : ∀ (g' : X ≃ₜ X) (F' : Y ≃ₜ Y),
      IsTopologicalAnosov g' → IsTwoSidedExpansive F' →
      Function.Semiconj h g' F' →
      (∀ r : ℕ, 1 ≤ r → Set.InjOn h (Function.fixedPoints ⇑(g' ^ r))) →
      p ∈ Function.fixedPoints ⇑(g' ^ m) →
      ∀ η > 0, ∃ N : ℕ, 1 ≤ N ∧ dist ((g' ^ ((N * m : ℕ) : ℤ)) x) p < η := by
    intro g' F' hg'_TA hF'_exp hsem' hinj' hp' η hη
    obtain ⟨c1, hc1_pos, hc1⟩ := hg'_TA.1
    obtain ⟨c2, hc2_pos, hc2⟩ := hF'_exp
    obtain ⟨ε_u, hε_u_pos, hε_u⟩ :=
      Metric.uniformContinuous_iff.mp hh_unif (c2 / 2) (half_pos hc2_pos)
    let ε : ℝ := min η (min (c1 / 2) ε_u)
    have hε_pos : 0 < ε := lt_min hη (lt_min (half_pos hc1_pos) hε_u_pos)
    have h2ε : 2 * ε ≤ c1 := by
      have : ε ≤ c1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    obtain ⟨δ, hδ_pos, hδ_shad⟩ :=
      exists_fixedPoint_shadowing_periodic ⟨hc1_pos, hc1⟩ hg'_TA.2 hε_pos h2ε
    -- By compactness, `(g' ^ ((k + 1) * m)) x` has a Cauchy subsequence.
    obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (x := fun k : ℕ ↦ (g' ^ (((k + 1) * m : ℕ) : ℤ)) x)
        (fun _ ↦ trivial)
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq δ hδ_pos
    let i : ℕ := φ N₀ + 1
    let j : ℕ := φ (N₀ + 1) + 1
    have hij : i < j := Nat.add_lt_add_right (hφ_mono (Nat.lt_succ_self N₀)) 1
    have hi_pos : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le _)
    have hdist_ij : dist ((g' ^ ((i * m : ℕ) : ℤ)) x) ((g' ^ ((j * m : ℕ) : ℤ)) x) < δ :=
      hN₀ N₀ le_rfl (N₀ + 1) (Nat.le_succ N₀)
    let k : ℕ := j - i
    have hk_pos : 1 ≤ k := by omega
    let R : ℕ := k * m
    have hR_pos : 1 ≤ R := Nat.mul_pos hk_pos hm
    have hR_int_pos : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR_pos
    let ξ : ℤ → X := fun t ↦
      (g' ^ (((i * m : ℕ) : ℤ) + (t % (R : ℤ)))) x
    have hξ_per : ∀ t : ℤ, ξ (t + (R : ℤ)) = ξ t := fun t ↦ by
      dsimp only [ξ]
      rw [Int.add_emod_right]
    have hξ_po : IsTwoSidedPseudoOrbit g' δ ξ := by
      refine ⟨hδ_pos, fun t ↦ ?_⟩
      dsimp only [ξ]
      have hmod_nn : 0 ≤ t % (R : ℤ) := Int.emod_nonneg t hR_int_pos.ne'
      have hmod_lt : t % (R : ℤ) < (R : ℤ) := Int.emod_lt_of_pos t hR_int_pos
      have hstep : g' ((g' ^ (((i * m : ℕ) : ℤ) + (t % (R : ℤ)))) x) =
          (g' ^ (((i * m : ℕ) : ℤ) + (t % (R : ℤ) + 1))) x := by
        rw [← add_assoc, add_comm _ (1 : ℤ), zpow_one_add, Homeomorph.mul_apply]
      rw [hstep]
      by_cases htop : t % (R : ℤ) + 1 = (R : ℤ)
      · have hmod1 : (t + 1) % (R : ℤ) = 0 := by
          have : (t + 1) % (R : ℤ) = (t % (R : ℤ) + 1) % (R : ℤ) := by
            rw [Int.add_emod, Int.add_emod (t % (R : ℤ)) 1, Int.emod_emod]
          rw [this, htop, Int.emod_self]
        rw [hmod1, add_zero, htop]
        have hsum : ((i * m : ℕ) : ℤ) + (R : ℤ) = ((j * m : ℕ) : ℤ) := by
          have hnat : i * m + k * m = j * m := by
            rw [← Nat.add_mul]
            exact congrArg (· * m) (by omega)
          exact_mod_cast hnat
        rw [hsum, dist_comm]
        exact hdist_ij
      · have hlt : t % (R : ℤ) + 1 < (R : ℤ) := by omega
        have hmod1 : (t + 1) % (R : ℤ) = t % (R : ℤ) + 1 := by
          have : (t + 1) % (R : ℤ) = (t % (R : ℤ) + 1) % (R : ℤ) := by
            rw [Int.add_emod, Int.add_emod (t % (R : ℤ)) 1, Int.emod_emod]
          rw [this, Int.emod_eq_of_lt (by omega) hlt]
        rw [hmod1, dist_self]
        exact hδ_pos
    obtain ⟨q, hq_fix, hq_shad⟩ := hδ_shad hR_pos ξ hξ_po hξ_per
    -- Show `h q = h p` using expansivity of `F'`.
    have hsem'_zpow : ∀ (t : ℤ) (z : X), h ((g' ^ t) z) = (F' ^ t) (h z) := fun t ↦ by
      have hnat : ∀ (r : ℕ) (z : X), h ((g' ^ r) z) = (F' ^ r) (h z) := fun r ↦ by
        induction r with
        | zero => intro z; rfl
        | succ r ih =>
          intro z
          rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hsem', ih]
      cases t with
      | ofNat r => simpa [Int.ofNat_eq_natCast] using hnat r
      | negSucc r =>
        have hsem_inv : ∀ z : X, h (g'.symm z) = F'.symm (h z) := fun z ↦ by
          apply F'.injective
          rw [← hsem', g'.apply_symm_apply, F'.apply_symm_apply]
        have hnat' : ∀ (r : ℕ) (z : X), h ((g'.symm ^ r) z) = (F'.symm ^ r) (h z) := fun r ↦ by
          induction r with
          | zero => intro z; rfl
          | succ r ih =>
            intro z
            rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hsem_inv, ih]
        intro z
        rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
        exact hnat' (r + 1) z
    have hFp'_fix : (F' ^ (m : ℤ)) (h p) = h p := by
      rw [← hsem'_zpow (m : ℤ) p, zpow_natCast]
      exact congrArg h hp'
    have hFp'_mod : ∀ a b : ℤ, (m : ℤ) ∣ (a - b) → (F' ^ a) (h p) = (F' ^ b) (h p) := by
      intro a b ⟨d, hd⟩
      have ha : a = b + (m : ℤ) * d := by linarith
      have hmul : ∀ j : ℤ, (F' ^ ((m : ℤ) * j)) (h p) = h p := fun j ↦ by
        rw [zpow_mul]
        have hnat : ∀ r : ℕ, ((F' ^ (m : ℤ)) ^ r) (h p) = h p := fun r ↦ by
          induction r with
          | zero => rfl
          | succ r ih => rw [pow_succ', Homeomorph.mul_apply, ih, hFp'_fix]
        cases j with
        | ofNat r => simpa [Int.ofNat_eq_natCast] using hnat r
        | negSucc r =>
          rw [zpow_negSucc, ← inv_pow]
          have hsym : (F' ^ (m : ℤ)).symm (h p) = h p :=
            (F' ^ (m : ℤ)).injective (by rw [(F' ^ (m : ℤ)).apply_symm_apply, hFp'_fix])
          have hnat' : ∀ r : ℕ, ((F' ^ (m : ℤ)).symm ^ r) (h p) = h p := fun r ↦ by
            induction r with
            | zero => rfl
            | succ r ih => rw [pow_succ', Homeomorph.mul_apply, ih, hsym]
          exact hnat' (r + 1)
      rw [ha, add_comm, zpow_add, Homeomorph.mul_apply]
      have hcomm : (F' ^ ((m : ℤ) * d)) ((F' ^ b) (h p)) =
          (F' ^ b) ((F' ^ ((m : ℤ) * d)) (h p)) := by
        rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add, add_comm]
      rw [hcomm, hmul d]
    have hhq_eq : h q = h p := by
      refine hc2 fun t ↦ ?_
      have hht : h (ξ t) = (F' ^ t) (h p) := by
        dsimp only [ξ]
        rw [hsem'_zpow, hx]
        refine hFp'_mod _ t ?_
        have hd1 : (R : ℤ) ∣ (t % (R : ℤ) - t) := by
          refine ⟨-(t / (R : ℤ)), ?_⟩
          have hdiv := Int.mul_ediv_add_emod t (R : ℤ)
          linarith
        have hmR : (m : ℤ) ∣ (R : ℤ) := ⟨(k : ℤ), by push_cast [R]; ring⟩
        have hd2 : (m : ℤ) ∣ (t % (R : ℤ) - t) := dvd_trans hmR hd1
        have hd3 : (m : ℤ) ∣ ((i * m : ℕ) : ℤ) := ⟨(i : ℤ), by push_cast; ring⟩
        have hsum : ((i * m : ℕ) : ℤ) + t % (R : ℤ) - t =
            ((i * m : ℕ) : ℤ) + (t % (R : ℤ) - t) := by ring
        rw [hsum]
        exact dvd_add hd3 hd2
      rw [← hsem'_zpow t q, ← hht]
      have hlt := hε_u ((hq_shad.2 t).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    have hp'_R : p ∈ Function.fixedPoints ⇑(g' ^ R) := by
      change (g' ^ (k * m)) p = p
      rw [mul_comm k m, pow_mul]
      have hiter : ∀ r : ℕ, ((g' ^ m) ^ r) p = p := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Homeomorph.mul_apply, ih]; exact hp'
      exact hiter k
    have hqp : q = p := hinj' R hR_pos hq_fix hp'_R hhq_eq
    refine ⟨i, hi_pos, ?_⟩
    have h0 := hq_shad.2 0
    simp only [zpow_zero, Homeomorph.one_apply, ξ, Int.zero_emod, add_zero] at h0
    rw [hqp, dist_comm] at h0
    exact h0.trans_le (min_le_left _ _)
  -- Now prove `dist x p < ε` for arbitrary `ε > 0` by closing a loop from `-N₂*m` to `N₁*m`.
  refine eq_of_forall_dist_le fun ε₀ hε₀ ↦ ?_
  obtain ⟨ε_u, hε_u_pos, hε_u⟩ :=
    Metric.uniformContinuous_iff.mp hh_unif (c_F / 2) (half_pos hc_F_pos)
  let ε : ℝ := min ε₀ (min (c_g / 2) ε_u)
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min (half_pos hc_g_pos) hε_u_pos)
  have h2ε : 2 * ε ≤ c_g := by
    have : ε ≤ c_g / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  obtain ⟨δ, hδ_pos, hδ_shad⟩ :=
    exists_fixedPoint_shadowing_periodic ⟨hc_g_pos, hc_g⟩ hg_TA.2 hε_pos h2ε
  obtain ⟨N₁, hN₁_pos, hN₁⟩ :=
    hclose g F hg_TA ⟨c_F, hc_F_pos, hc_F⟩ hsem hinj hp (δ / 2) (half_pos hδ_pos)
  have hsem_symm : Function.Semiconj h g.symm F.symm := fun z ↦ by
    apply F.injective
    rw [← hsem, g.apply_symm_apply, F.apply_symm_apply]
  have hinj_symm : ∀ r : ℕ, 1 ≤ r → Set.InjOn h (Function.fixedPoints ⇑(g.symm ^ r)) := by
    intro r hr a ha b hb hab
    have ha' : a ∈ Function.fixedPoints ⇑(g ^ r) := by
      change (g ^ r) a = a
      have h1 : (g.symm ^ r) a = a := ha
      have h2 := congrArg (⇑(g ^ r)) h1
      have hgs : g * g.symm = 1 := mul_inv_cancel g
      rw [← Homeomorph.mul_apply, mul_pow_eq_one_of_mul_eq_one' hgs r] at h2
      exact h2.symm
    have hb' : b ∈ Function.fixedPoints ⇑(g ^ r) := by
      change (g ^ r) b = b
      have h1 : (g.symm ^ r) b = b := hb
      have h2 := congrArg (⇑(g ^ r)) h1
      have hgs : g * g.symm = 1 := mul_inv_cancel g
      rw [← Homeomorph.mul_apply, mul_pow_eq_one_of_mul_eq_one' hgs r] at h2
      exact h2.symm
    exact hinj r hr ha' hb' hab
  have hp_symm : p ∈ Function.fixedPoints ⇑(g.symm ^ m) := by
    change (g.symm ^ m) p = p
    have h1 := congrArg (⇑(g.symm ^ m)) (hp : (g ^ m) p = p)
    have hsg : g.symm * g = 1 := inv_mul_cancel g
    rw [← Homeomorph.mul_apply, mul_pow_eq_one_of_mul_eq_one' hsg m] at h1
    exact h1.symm
  obtain ⟨N₂, hN₂_pos, hN₂⟩ :=
    hclose g.symm F.symm hg_TA.symm (isTwoSidedExpansive_symm_iff.mpr ⟨c_F, hc_F_pos, hc_F⟩)
      hsem_symm hinj_symm hp_symm (δ / 2) (half_pos hδ_pos)
  have hN₂_neg : dist ((g ^ (-((N₂ * m : ℕ) : ℤ))) x) p < δ / 2 := by
    have heq : (g.symm ^ ((N₂ * m : ℕ) : ℤ)) x = (g ^ (-((N₂ * m : ℕ) : ℤ))) x := by
      rw [zpow_neg, ← inv_zpow]; rfl
    rwa [← heq]
  let R : ℕ := (N₁ + N₂) * m
  have hR_pos : 1 ≤ R := Nat.mul_pos (by omega) hm
  have hR_int_pos : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR_pos
  let shift : ℤ := ((N₂ * m : ℕ) : ℤ)
  let ξ : ℤ → X := fun t ↦ (g ^ (((t + shift) % (R : ℤ)) - shift)) x
  have hξ_per : ∀ t : ℤ, ξ (t + (R : ℤ)) = ξ t := fun t ↦ by
    dsimp only [ξ]
    rw [show t + (R : ℤ) + shift = (t + shift) + (R : ℤ) by ring, Int.add_emod_right]
  have hξ_po : IsTwoSidedPseudoOrbit g δ ξ := by
    refine ⟨hδ_pos, fun t ↦ ?_⟩
    dsimp only [ξ]
    have hmod_nn : 0 ≤ (t + shift) % (R : ℤ) := Int.emod_nonneg _ hR_int_pos.ne'
    have hmod_lt : (t + shift) % (R : ℤ) < (R : ℤ) := Int.emod_lt_of_pos _ hR_int_pos
    have hstep : g ((g ^ (((t + shift) % (R : ℤ)) - shift)) x) =
        (g ^ (((t + shift) % (R : ℤ) + 1) - shift)) x := by
      rw [show ((t + shift) % (R : ℤ) + 1) - shift = 1 + (((t + shift) % (R : ℤ)) - shift) by ring,
        zpow_one_add, Homeomorph.mul_apply]
    rw [hstep]
    by_cases htop : (t + shift) % (R : ℤ) + 1 = (R : ℤ)
    · have hmod1 : (t + 1 + shift) % (R : ℤ) = 0 := by
        rw [show t + 1 + shift = (t + shift) + 1 by ring]
        have : ((t + shift) + 1) % (R : ℤ) = ((t + shift) % (R : ℤ) + 1) % (R : ℤ) := by
          rw [Int.add_emod, Int.add_emod ((t + shift) % (R : ℤ)) 1, Int.emod_emod]
        rw [this, htop, Int.emod_self]
      rw [hmod1, zero_sub, htop]
      have hsub : (R : ℤ) - shift = ((N₁ * m : ℕ) : ℤ) := by
        have hnat : R = N₁ * m + N₂ * m := Nat.add_mul N₁ N₂ m
        dsimp only [shift]
        omega
      rw [hsub]
      calc dist ((g ^ ((N₁ * m : ℕ) : ℤ)) x) ((g ^ (-shift)) x)
          ≤ dist ((g ^ ((N₁ * m : ℕ) : ℤ)) x) p + dist p ((g ^ (-shift)) x) :=
            dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add hN₁ (by rw [dist_comm]; exact hN₂_neg)
        _ = δ := add_halves δ
    · have hlt : (t + shift) % (R : ℤ) + 1 < (R : ℤ) := by omega
      have hmod1 : (t + 1 + shift) % (R : ℤ) = (t + shift) % (R : ℤ) + 1 := by
        rw [show t + 1 + shift = (t + shift) + 1 by ring]
        have : ((t + shift) + 1) % (R : ℤ) = ((t + shift) % (R : ℤ) + 1) % (R : ℤ) := by
          rw [Int.add_emod, Int.add_emod ((t + shift) % (R : ℤ)) 1, Int.emod_emod]
        rw [this, Int.emod_eq_of_lt (by omega) hlt]
      rw [hmod1, dist_self]
      exact hδ_pos
  obtain ⟨q, hq_fix, hq_shad⟩ := hδ_shad hR_pos ξ hξ_po hξ_per
  have hhq : h q = h p := by
    refine hc_F fun t ↦ ?_
    have hht : h (ξ t) = (F ^ t) (h p) := by
      dsimp only [ξ]
      rw [hsem_zpow, hx]
      refine hFp_mod _ t ?_
      have hd1 : (R : ℤ) ∣ ((t + shift) % (R : ℤ) - (t + shift)) := by
        refine ⟨-((t + shift) / (R : ℤ)), ?_⟩
        have hdiv := Int.mul_ediv_add_emod (t + shift) (R : ℤ)
        linarith
      have hmR : (m : ℤ) ∣ (R : ℤ) := ⟨((N₁ + N₂ : ℕ) : ℤ), by push_cast [R]; ring⟩
      have heq : (t + shift) % (R : ℤ) - shift - t = (t + shift) % (R : ℤ) - (t + shift) := by ring
      rw [heq]
      exact dvd_trans hmR hd1
    rw [← hsem_zpow t q, ← hht]
    have hlt := hε_u ((hq_shad.2 t).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hqp : q = p := hinj R hR_pos hq_fix (hp_mul (N₁ + N₂)) hhq
  have h0 := hq_shad.2 0
  have hξ0 : ξ 0 = x := by
    dsimp only [ξ]
    rw [zero_add]
    have hlt : shift < (R : ℤ) := by
      have : N₂ * m < (N₁ + N₂) * m :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      dsimp only [shift, R]
      exact_mod_cast this
    have hnn : 0 ≤ shift := by positivity
    rw [Int.emod_eq_of_lt hnn hlt, sub_self, zpow_zero, Homeomorph.one_apply]
  rw [zpow_zero, Homeomorph.one_apply, hqp, hξ0, dist_comm] at h0
  exact h0.le.trans (min_le_left _ _)

end PeriodicBijectivity


end Dynamics
