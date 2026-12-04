module

public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces
public import PaperLib.Probability.SpinGlassConformalKPZ.LaguerreAsymptotics
public import PaperLib.Probability.SpinGlassConformalKPZ.LaguerreKernel
public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Meixner-to-Laguerre Ensemble Scaling, Exponential LPP Coupling, and Johansson Limit

Under standard Lean axioms, probability and coupling bridge connecting the deterministic Meixner
combinatorial
identity (`HasMeixnerIdentity`) to:
1. the finite-`(M, N)` Laguerre Unitary Ensemble (LUE) Fredholm determinant law for i.i.d.
   `Exp(1)` directed last-passage percolation via geometric discretization (`q = e^{-ε}`) and
   multidimensional Riemann-sum convergence (`ε → 0⁺`);
2. Johansson's Tracy–Widom GUE scaling limit for `johanssonNormalizedLPP` for ALL aspect ratios
   `γ > 0`, using transpose symmetry (`γ ↦ γ⁻¹`) to cover `0 < γ < 1` from `γ ≥ 1`.

## Main declarations
- `matWeights`, `meixnerSum`, `HasMeixnerIdentity`: deterministic finite-array weights, the
  Meixner ensemble combinatorial CDF sum, and the pure combinatorial Meixner identity predicate.
- `tendsto_meixnerSum_lue`: Riemann-sum convergence of `meixnerSum M N (exp (-ε)) ⌊r / ε⌋₊` to
  `fredholmDet (volume.restrict (Ioi r)) (laguerreConjKernel N (M - N))` as `ε → 0⁺`.
- `measureReal_directedLastPassageTime_le_eq_fredholmDet`: exact finite-`(M, N)` LUE Fredholm
  determinant CDF for `IsIIDExpOneWeights` conditional on `HasMeixnerIdentity M N`.
- `directedLastPassageTime_transpose`, `IsIIDExpOneWeights.transpose`,
  `tendsto_johanssonNormalizedLPP_of_meixner`: transpose symmetry and full Johansson exponential
  LPP convergence to `tracyWidomGUECdf s` for all `γ > 0`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### 1. Finite Matrix Weights and the Meixner Combinatorial Sum -/

section MeixnerDefs

/-- Embed a finite `M × N` natural-number matrix into `ℕ → ℕ → ℝ` (1-indexed). -/
def matWeights {M N : ℕ} (A : Fin M → Fin N → ℕ) (m n : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ m ≤ M ∧ 1 ≤ n ∧ n ≤ N then
    (A ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ : ℝ)
  else 0

lemma matWeights_def {M N : ℕ} (A : Fin M → Fin N → ℕ) (m n : ℕ) :
    matWeights A m n =
      if h : 1 ≤ m ∧ m ≤ M ∧ 1 ≤ n ∧ n ≤ N then
        (A ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ : ℝ)
      else 0 := rfl

@[simp] lemma matWeights_apply {M N : ℕ} (A : Fin M → Fin N → ℕ) (r : Fin M) (c : Fin N) :
    matWeights A (r.1 + 1) (c.1 + 1) = (A r c : ℝ) := by
  rw [matWeights_def, dite_eq_left ⟨by omega, by omega, by omega, by omega⟩]; simp

lemma matWeights_nonneg {M N : ℕ} (A : Fin M → Fin N → ℕ) (m n : ℕ) :
    0 ≤ matWeights A m n := by
  rw [matWeights_def]; split_ifs <;> positivity

/-- The Meixner ensemble combinatorial CDF sum for `1 ≤ N ≤ M`, parameter `q ∈ (0, 1)`,
and threshold `L : ℕ` (written as an unordered sum over `Fin N → Fin (L + N)` divided by `N!`,
since `∏_{i < j} (h i - h j)^2 = 0` whenever `h` is not injective!). -/
noncomputable def meixnerSum (M N : ℕ) (q : ℝ) (L : ℕ) : ℝ :=
  (1 - q) ^ (M * N) / (N.factorial : ℝ) *
    (∏ j ∈ Finset.range N, (((M - N).factorial : ℝ) /
      ((j.factorial : ℝ) * ((M - N + j).factorial : ℝ)))) *
    ∑ h : Fin N → Fin (L + N),
      if Function.Injective h then
        q ^ ((∑ i : Fin N, (h i).1) - N * (N - 1) / 2) *
          (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 *
          ∏ i : Fin N, ((Nat.choose ((h i).1 + (M - N)) (M - N) : ℕ) : ℝ)
      else 0

lemma meixnerSum_def (M N : ℕ) (q : ℝ) (L : ℕ) :
    meixnerSum M N q L =
      (1 - q) ^ (M * N) / (N.factorial : ℝ) *
        (∏ j ∈ Finset.range N, (((M - N).factorial : ℝ) /
          ((j.factorial : ℝ) * ((M - N + j).factorial : ℝ)))) *
        ∑ h : Fin N → Fin (L + N),
          if Function.Injective h then
            q ^ ((∑ i : Fin N, (h i).1) - N * (N - 1) / 2) *
              (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 *
              ∏ i : Fin N, ((Nat.choose ((h i).1 + (M - N)) (M - N) : ℕ) : ℝ)
          else 0 := rfl

@[simp] lemma meixnerSum_zero_right (M : ℕ) (q : ℝ) (L : ℕ) : meixnerSum M 0 q L = 1 := by
  simp [meixnerSum_def, Function.injective_of_subsingleton]

/-- Pure deterministic Meixner combinatorial identity for `1 ≤ N ≤ M` and `0 < q < 1`
(to be proved purely combinatorially in `MeixnerEnsemble.lean` via RSK + LGV + Vandermonde!). -/
def HasMeixnerIdentity (M N : ℕ) : Prop :=
  ∀ {q : ℝ}, 0 < q → q < 1 → ∀ L : ℕ,
    (∑' A : Fin M → Fin N → ℕ,
      if directedLastPassageTime (matWeights A) M N ≤ (L : ℝ) then
        (1 - q) ^ (M * N) * q ^ (∑ r : Fin M, ∑ c : Fin N, A r c)
      else 0) = meixnerSum M N q L

@[simp] lemma hasMeixnerIdentity_iff (M N : ℕ) :
    HasMeixnerIdentity M N ↔
      ∀ {q : ℝ}, 0 < q → q < 1 → ∀ L : ℕ,
        (∑' A : Fin M → Fin N → ℕ,
          if directedLastPassageTime (matWeights A) M N ≤ (L : ℝ) then
            (1 - q) ^ (M * N) * q ^ (∑ r : Fin M, ∑ c : Fin N, A r c)
          else 0) = meixnerSum M N q L := Iff.rfl

end MeixnerDefs

/-! ### 2. Riemann-Sum Convergence of the Meixner Sum to the LUE Fredholm Determinant -/

section MeixnerToLUE

private lemma tri_le_sum_of_injective {N : ℕ} {f : Fin N → ℕ} (hf : Function.Injective f) :
    N * (N - 1) / 2 ≤ ∑ i : Fin N, f i := by
  let s : Finset ℕ := Finset.univ.image f
  have hs_card : s.card = N := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let e : Fin N ≃o s := s.orderIsoOfFin hs_card
  have he_ge : ∀ k : Fin N, k.1 ≤ (e k).1 := by
    intro k; obtain ⟨m, hm⟩ := k
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : (e ⟨m, by omega⟩).1 < (e ⟨m + 1, hm⟩).1 := e.strictMono (by simp)
      have hle := ih (by omega); dsimp only at hle ⊢; omega
  have hsum_s : ∑ x ∈ s, x = ∑ i : Fin N, f i := Finset.sum_image fun _ _ _ _ h ↦ hf h
  have hsum_e : ∑ k : Fin N, (e k).1 = ∑ x ∈ s, x := by
    rw [← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv e.toEquiv (fun k ↦ (e k).1) (fun x : s ↦ (x : ℕ)) fun _ ↦ rfl
  have htri : ∑ k : Fin N, k.1 = N * (N - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) N, Finset.sum_range_id]
  rw [← htri, ← hsum_s, ← hsum_e]
  exact Finset.sum_le_sum fun k _ ↦ he_ge k

private lemma det_vandermonde_eq_zero_of_not_injective {N : ℕ} {v : Fin N → ℝ}
    (hv : ¬ Function.Injective v) : (Matrix.vandermonde v).det = 0 := by
  simp only [Function.Injective, not_forall] at hv
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hv
  exact Matrix.det_zero_of_row_eq hij_ne (funext fun k ↦ by
    simp only [Matrix.vandermonde_apply, hij_eq])

private lemma det_vandermonde_const_mul {N : ℕ} (ε : ℝ) (v : Fin N → ℝ) :
    (Matrix.vandermonde (fun i : Fin N ↦ ε * v i)).det =
      ε ^ (N * (N - 1) / 2) * (Matrix.vandermonde v).det := by
  have hmat : Matrix.vandermonde (fun i : Fin N ↦ ε * v i) =
      Matrix.vandermonde v * Matrix.diagonal (fun j : Fin N ↦ ε ^ j.1) := by
    ext i j
    simp only [Matrix.vandermonde_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_pow, mul_comm (ε ^ j.1)]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j) N, Finset.sum_range_id, mul_comm]

private lemma factorial_mul_choose_eq_prod_Icc (k α : ℕ) :
    α.factorial * Nat.choose (k + α) α = ∏ m ∈ Finset.Icc 1 α, (k + m) := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ α + 1), ← ih, Nat.factorial_succ]
    have hch := Nat.add_one_mul_choose_eq (k + α) α
    rw [show k + (α + 1) = (k + α) + 1 by omega]
    calc
      (α + 1) * α.factorial * ((k + α) + 1).choose (α + 1)
          = α.factorial * (((k + α) + 1).choose (α + 1) * (α + 1)) := by ring
      _ = α.factorial * (((k + α) + 1) * (k + α).choose α) := by rw [← hch]
      _ = α.factorial * (k + α).choose α * ((k + α) + 1) := by ring

private lemma eps_pow_factorial_choose_eq_prod (ε : ℝ) (k α : ℕ) :
    ε ^ α * (α.factorial : ℝ) * ((Nat.choose (k + α) α : ℕ) : ℝ) =
      ∏ m ∈ Finset.Icc 1 α, (ε * (k : ℝ) + ε * (m : ℝ)) := by
  have hnat : ((α.factorial : ℝ) * ((Nat.choose (k + α) α : ℕ) : ℝ)) =
      ∏ m ∈ Finset.Icc 1 α, ((k : ℝ) + (m : ℝ)) := by
    exact_mod_cast factorial_mul_choose_eq_prod_Icc k α
  have hpow : ε ^ α = ∏ _m ∈ Finset.Icc 1 α, ε := by
    rw [Finset.prod_const, Nat.card_Icc]; simp
  rw [mul_assoc, hnat, hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ ↦ by ring

private noncomputable def lueIntegrandEps (N α : ℕ) (ε : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, (∏ m ∈ Finset.Icc 1 α, (x i + ε * (m : ℝ))) * Real.exp (-x i)) *
    (Matrix.vandermonde x).det ^ 2

private lemma lueIntegrandEps_zero (N α : ℕ) (x : Fin N → ℝ) :
    lueIntegrandEps N α 0 x =
      (∏ i : Fin N, x i ^ α * Real.exp (-x i)) * (Matrix.vandermonde x).det ^ 2 := by
  dsimp only [lueIntegrandEps]
  congr 2; ext i; congr 1
  simp only [zero_mul, add_zero, Finset.prod_const, Nat.card_Icc]; simp

private lemma continuous_lueIntegrandEps (N α : ℕ) :
    Continuous (fun p : ℝ × (Fin N → ℝ) ↦ lueIntegrandEps N α p.1 p.2) := by
  dsimp only [lueIntegrandEps]
  have hprod : Continuous (fun p : ℝ × (Fin N → ℝ) ↦
      ∏ i : Fin N, (∏ m ∈ Finset.Icc 1 α, (p.2 i + p.1 * (m : ℝ))) * Real.exp (-p.2 i)) := by
    fun_prop
  have hdet : Continuous (fun p : ℝ × (Fin N → ℝ) ↦
      (Matrix.vandermonde p.2).det ^ 2) :=
    ((continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply i).comp continuous_snd).pow j.1 :
        Continuous fun p : ℝ × (Fin N → ℝ) ↦ Matrix.vandermonde p.2).matrix_det).pow 2
  exact hprod.mul hdet

private lemma meixnerSum_exp_eq_riemann {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    meixnerSum M N (Real.exp (-ε)) L =
      ((1 - Real.exp (-ε)) / ε) ^ (M * N) *
        Real.exp (ε * ((N * (N - 1) / 2 : ℕ) : ℝ)) *
        (luePartition N (M - N))⁻¹ *
        (ε ^ N * ∑ h : Fin N → Fin (L + N),
          lueIntegrandEps N (M - N) ε (fun i ↦ ε * ((h i).1 : ℝ))) := by
  set α := M - N
  have hexp_MN : M * N = N + N * (N - 1) + N * α := by
    have h1 : 1 + (N - 1) + α = M := by omega
    calc M * N = N * M := Nat.mul_comm M N
      _ = N * (1 + (N - 1) + α) := by rw [h1]
      _ = N + N * (N - 1) + N * α := by ring
  have htwo_tri : 2 * (N * (N - 1) / 2) = N * (N - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
  have hpref : (1 : ℝ) / (N.factorial : ℝ) *
      (∏ j ∈ Finset.range N, ((α.factorial : ℝ) /
        ((j.factorial : ℝ) * ((α + j).factorial : ℝ)))) =
      (luePartition N α)⁻¹ * ((α.factorial : ℝ) ^ N) := by
    rw [luePartition_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      mul_inv, one_div]
    have hcomm : ∏ j ∈ Finset.range N, ((j.factorial : ℝ) * ((α + j).factorial : ℝ)) =
        ∏ j ∈ Finset.range N, ((j.factorial : ℝ) * ((j + α).factorial : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [Nat.add_comm α j]
    rw [hcomm]; ring
  have hterm : ∀ h : Fin N → Fin (L + N),
      (ε ^ (N * (N - 1) + N * α) * (α.factorial : ℝ) ^ N) *
        (if Function.Injective h then
          (Real.exp (-ε)) ^ ((∑ i : Fin N, (h i).1) - N * (N - 1) / 2) *
            (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 *
            ∏ i : Fin N, ((Nat.choose ((h i).1 + α) α : ℕ) : ℝ)
        else 0) =
      Real.exp (ε * ((N * (N - 1) / 2 : ℕ) : ℝ)) *
        lueIntegrandEps N α ε (fun i ↦ ε * ((h i).1 : ℝ)) := by
    intro h
    by_cases hinj : Function.Injective h
    · rw [ite_eq_left hinj]
      have hge : N * (N - 1) / 2 ≤ ∑ i : Fin N, (h i).1 :=
        tri_le_sum_of_injective (Fin.val_injective.comp hinj)
      have hexp_h : (Real.exp (-ε)) ^ ((∑ i : Fin N, (h i).1) - N * (N - 1) / 2) =
          Real.exp (ε * ((N * (N - 1) / 2 : ℕ) : ℝ)) *
            ∏ i : Fin N, Real.exp (-(ε * ((h i).1 : ℝ))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add]
        congr 1; rw [Nat.cast_sub hge, Nat.cast_sum]
        simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      have hvand : ε ^ (N * (N - 1)) *
          (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 =
          (Matrix.vandermonde (fun i : Fin N ↦ ε * ((h i).1 : ℝ))).det ^ 2 := by
        rw [det_vandermonde_const_mul, mul_pow, ← pow_mul, mul_comm (N * (N - 1) / 2) 2, htwo_tri]
      have hcho : ε ^ (N * α) * (α.factorial : ℝ) ^ N *
          (∏ i : Fin N, ((Nat.choose ((h i).1 + α) α : ℕ) : ℝ)) =
          ∏ i : Fin N, ∏ m ∈ Finset.Icc 1 α, (ε * ((h i).1 : ℝ) + ε * (m : ℝ)) := by
        have h1 : ε ^ (N * α) = ∏ _i : Fin N, ε ^ α := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm, pow_mul]
        have h2 : (α.factorial : ℝ) ^ N = ∏ _i : Fin N, (α.factorial : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ eps_pow_factorial_choose_eq_prod ε (h i).1 α
      dsimp only [lueIntegrandEps]
      rw [Finset.prod_mul_distrib, ← hcho, ← hvand, hexp_h, pow_add]; ring
    · rw [ite_eq_right hinj, mul_zero]
      have hnot : ¬ Function.Injective (fun i : Fin N ↦ ε * ((h i).1 : ℝ)) := fun hi ↦ hinj <|
        fun i j hij ↦ hi (by simp only [hij])
      dsimp only [lueIntegrandEps]
      rw [det_vandermonde_eq_zero_of_not_injective hnot]; ring
  rw [meixnerSum_def]
  have hdiv : (1 - Real.exp (-ε)) ^ (M * N) =
      ((1 - Real.exp (-ε)) / ε) ^ (M * N) * (ε ^ N * ε ^ (N * (N - 1) + N * α)) := by
    rw [div_pow, ← pow_add, ← add_assoc, ← hexp_MN]
    field_simp [pow_ne_zero (M * N) hε.ne']
  rw [div_eq_mul_one_div ((1 - Real.exp (-ε)) ^ (M * N)), hdiv]
  calc
    ((1 - Real.exp (-ε)) / ε) ^ (M * N) * (ε ^ N * ε ^ (N * (N - 1) + N * α)) *
        (1 / (N.factorial : ℝ)) *
        (∏ j ∈ Finset.range N, ((α.factorial : ℝ) /
          ((j.factorial : ℝ) * ((α + j).factorial : ℝ)))) *
        ∑ h : Fin N → Fin (L + N),
          (if Function.Injective h then
            Real.exp (-ε) ^ ((∑ i : Fin N, (h i).1) - N * (N - 1) / 2) *
              (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 *
              ∏ i : Fin N, ((Nat.choose ((h i).1 + α) α : ℕ) : ℝ)
          else 0)
      = ((1 - Real.exp (-ε)) / ε) ^ (M * N) *
          (1 / (N.factorial : ℝ) *
            ∏ j ∈ Finset.range N, ((α.factorial : ℝ) /
              ((j.factorial : ℝ) * ((α + j).factorial : ℝ)))) *
          (ε ^ N * (ε ^ (N * (N - 1) + N * α) *
            ∑ h : Fin N → Fin (L + N),
              (if Function.Injective h then
                Real.exp (-ε) ^ ((∑ i : Fin N, (h i).1) - N * (N - 1) / 2) *
                  (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 *
                  ∏ i : Fin N, ((Nat.choose ((h i).1 + α) α : ℕ) : ℝ)
              else 0))) := by ring
    _ = ((1 - Real.exp (-ε)) / ε) ^ (M * N) *
          ((luePartition N α)⁻¹ * (α.factorial : ℝ) ^ N) *
          (ε ^ N * (ε ^ (N * (N - 1) + N * α) *
            ∑ h : Fin N → Fin (L + N),
              (if Function.Injective h then
                Real.exp (-ε) ^ ((∑ i : Fin N, (h i).1) - N * (N - 1) / 2) *
                  (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 *
                  ∏ i : Fin N, ((Nat.choose ((h i).1 + α) α : ℕ) : ℝ)
              else 0))) := by rw [hpref]
    _ = ((1 - Real.exp (-ε)) / ε) ^ (M * N) * (luePartition N α)⁻¹ *
          (ε ^ N * ∑ h : Fin N → Fin (L + N),
            (ε ^ (N * (N - 1) + N * α) * (α.factorial : ℝ) ^ N) *
              (if Function.Injective h then
                Real.exp (-ε) ^ ((∑ i : Fin N, (h i).1) - N * (N - 1) / 2) *
                  (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 *
                  ∏ i : Fin N, ((Nat.choose ((h i).1 + α) α : ℕ) : ℝ)
              else 0)) := by rw [← Finset.mul_sum]; ring
    _ = ((1 - Real.exp (-ε)) / ε) ^ (M * N) * (luePartition N α)⁻¹ *
          (ε ^ N * ∑ h : Fin N → Fin (L + N),
            Real.exp (ε * ((N * (N - 1) / 2 : ℕ) : ℝ)) *
              lueIntegrandEps N α ε (fun i ↦ ε * ((h i).1 : ℝ))) := by simp_rw [hterm]
    _ = _ := by rw [← Finset.mul_sum]; ring

private lemma subcube_partition_pi_Ico {N K : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (Set.pi Set.univ fun _ : Fin N ↦ Ico (0 : ℝ) (ε * (K : ℝ))) =
      ⋃ h : Fin N → Fin K,
        Set.pi Set.univ fun i : Fin N ↦ Ico (ε * ((h i).1 : ℝ)) (ε * (((h i).1 : ℝ) + 1)) := by
  ext x; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico, Set.mem_iUnion]
  constructor
  · intro hx
    have hlt : ∀ i : Fin N, ⌊x i / ε⌋₊ < K := fun i ↦
      (Nat.floor_lt (div_nonneg (hx i).1 hε.le)).mpr ((div_lt_iff₀ hε).mpr (by linarith [(hx i).2]))
    refine ⟨fun i ↦ ⟨⌊x i / ε⌋₊, hlt i⟩, fun i ↦ ?_⟩
    exact ⟨(le_div_iff₀' hε).mp (Nat.floor_le (div_nonneg (hx i).1 hε.le)),
      (div_lt_iff₀' hε).mp (Nat.lt_floor_add_one (x i / ε))⟩
  · rintro ⟨h, hh⟩ i
    refine ⟨le_trans (by positivity) (hh i).1, lt_of_lt_of_le (hh i).2 ?_⟩
    have hle : ((h i).1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (h i).2
    exact mul_le_mul_of_nonneg_left hle hε.le

private lemma subcube_pairwise_disjoint {N K : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Pairwise (Function.onFun Disjoint fun h : Fin N → Fin K ↦
      Set.pi Set.univ fun i : Fin N ↦ Ico (ε * ((h i).1 : ℝ)) (ε * (((h i).1 : ℝ) + 1))) := by
  intro h₁ h₂ hne
  dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have ⟨i, hi⟩ : ∃ i, h₁ i ≠ h₂ i := Function.ne_iff.mp hne
  have h1 := hx₁ i (Set.mem_univ i); have h2 := hx₂ i (Set.mem_univ i)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
  · have : ((h₁ i).1 : ℝ) + 1 ≤ ((h₂ i).1 : ℝ) := by exact_mod_cast hlt
    have : ε * (((h₁ i).1 : ℝ) + 1) ≤ ε * ((h₂ i).1 : ℝ) := mul_le_mul_of_nonneg_left this hε.le
    linarith [h1.2, h2.1]
  · have : ((h₂ i).1 : ℝ) + 1 ≤ ((h₁ i).1 : ℝ) := by exact_mod_cast hlt
    have : ε * (((h₂ i).1 : ℝ) + 1) ≤ ε * ((h₁ i).1 : ℝ) := mul_le_mul_of_nonneg_left this hε.le
    linarith [h2.2, h1.1]

private lemma volume_subcube_eq {N : ℕ} {ε : ℝ} (hε : 0 < ε) (a : Fin N → ℝ) :
    volume (Set.pi Set.univ fun i : Fin N ↦ Ico (a i) (a i + ε)) = ENNReal.ofReal (ε ^ N) := by
  rw [volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow hε.le]

private lemma tendsto_riemann_lueIntegrand {N α : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ε ^ N * ∑ h : Fin N → Fin (⌊r / ε⌋₊ + N),
        lueIntegrandEps N α ε (fun i ↦ ε * ((h i).1 : ℝ)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ x : Fin N → ℝ, (∏ i : Fin N, x i ^ α * Real.exp (-x i)) *
        (Matrix.vandermonde x).det ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ volume.restrict (Ioo (0 : ℝ) r)))) := by
  let Φ : ℝ × (Fin N → ℝ) → ℝ := fun p ↦ lueIntegrandEps N α p.1 p.2
  have hΦ_cont : Continuous Φ := continuous_lueIntegrandEps N α
  let Bbox : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Icc (0 : ℝ) (r + 1)
  let Kset : Set (ℝ × (Fin N → ℝ)) := Icc (0 : ℝ) 1 ×ˢ Bbox
  have hBbox_comp : IsCompact Bbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKset_comp : IsCompact Kset := isCompact_Icc.prod hBbox_comp
  have hΦ_uc : UniformContinuousOn Φ Kset :=
    hKset_comp.uniformContinuousOn_of_continuous hΦ_cont.continuousOn
  obtain ⟨MΦ, hMΦ⟩ := hBbox_comp.exists_bound_of_continuousOn
    (hΦ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hMΦ_nn : 0 ≤ max MΦ 1 := le_trans zero_le_one (le_max_right _ _)
  let M0 : ℝ := max MΦ 1
  have hM0_bd : ∀ x ∈ Bbox, |Φ (0, x)| ≤ M0 := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hMΦ x hx).trans (le_max_left _ _)
  have hIoo_eq : (∫ x : Fin N → ℝ, (∏ i : Fin N, x i ^ α * Real.exp (-x i)) *
        (Matrix.vandermonde x).det ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ volume.restrict (Ioo (0 : ℝ) r))) =
      ∫ x in (Set.pi Set.univ fun _ : Fin N ↦ Ioo (0 : ℝ) r), Φ (0, x) := by
    rw [← Measure.restrict_pi_pi]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (lueIntegrandEps_zero N α x).symm)
  rw [hIoo_eq, Metric.tendsto_nhds]
  intro η hη
  have hη1 : 0 < η / (2 * (r + 1) ^ N) := by positivity
  rw [Metric.uniformContinuousOn_iff] at hΦ_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hΦ_uc (η / (2 * (r + 1) ^ N)) hη1
  have hb_lim : Tendsto (fun ε : ℝ ↦ (ε * ((⌊r / ε⌋₊ + N : ℕ) : ℝ)) ^ N - r ^ N)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hb_r : Tendsto (fun ε : ℝ ↦ ε * ((⌊r / ε⌋₊ + N : ℕ) : ℝ))
        (nhdsWithin 0 (Ioi 0)) (nhds r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero, add_zero] using
          tendsto_const_nhds.add ((continuous_const_mul (N : ℝ)).tendsto' 0 0 (mul_zero _)
            |>.mono_left nhdsWithin_le_nhds)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have h1 : r / ε < (⌊r / ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (r / ε)
        have h2 : ((⌊r / ε⌋₊ : ℝ) + 1) ≤ ((⌊r / ε⌋₊ + N : ℕ) : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
        have := mul_le_mul_of_nonneg_left (h1.le.trans h2) hε.le
        rwa [mul_div_cancel₀ _ hε.ne'] at this
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have h1 : (⌊r / ε⌋₊ : ℝ) ≤ r / ε := Nat.floor_le (div_nonneg hr.le hε.le)
        push_cast; rw [mul_add]
        have := mul_le_mul_of_nonneg_left h1 hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at this; linarith
    simpa only [sub_self] using (hb_r.pow N).sub_const (r ^ N)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds
      (by positivity : (0 : ℝ) < min 1 (min (δ / 2) (1 / (N : ℝ))))),
    hb_lim.eventually (Iio_mem_nhds (by positivity : 0 < η / (2 * M0)))] with ε
    (hε : 0 < ε) (hε_small : ε < min 1 (min (δ / 2) (1 / (N : ℝ)))) hvol_small
  have hε_le1 : ε ≤ 1 := (le_of_lt (lt_of_lt_of_le hε_small (min_le_left _ _)))
  have hε_ltδ : ε < δ := by
    have := lt_of_lt_of_le hε_small ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hNε_lt1 : (N : ℝ) * ε < 1 := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have := lt_of_lt_of_le hε_small ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ hNpos, mul_comm] at this
  set K := ⌊r / ε⌋₊ + N
  set b := ε * (K : ℝ)
  have hr_lt_b : r < b := by
    have h1 : r / ε < (⌊r / ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (r / ε)
    have h2 : (⌊r / ε⌋₊ : ℝ) + 1 ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
    have := mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) hε
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hb_le : b ≤ r + 1 := by
    have h1 : (⌊r / ε⌋₊ : ℝ) ≤ r / ε := Nat.floor_le (div_nonneg hr.le hε.le)
    have := mul_le_mul_of_nonneg_left h1 hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at this
    dsimp only [b, K]; push_cast; linarith
  let Sb : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Ico (0 : ℝ) b
  let Sr : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Ioo (0 : ℝ) r
  let Q : (Fin N → Fin K) → Set (Fin N → ℝ) := fun h ↦
    Set.pi Set.univ fun i : Fin N ↦ Ico (ε * ((h i).1 : ℝ)) (ε * (((h i).1 : ℝ) + 1))
  have hSb_sub : Sb ⊆ Bbox := fun x hx i _ ↦ ⟨(hx i (Set.mem_univ i)).1,
    (hx i (Set.mem_univ i)).2.le.trans hb_le⟩
  have hSr_sub_Sb : Sr ⊆ Sb := fun x hx i _ ↦ ⟨(hx i (Set.mem_univ i)).1.le,
    (hx i (Set.mem_univ i)).2.trans hr_lt_b⟩
  have hQ_meas : ∀ h, MeasurableSet (Q h) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hSb_meas : MeasurableSet Sb := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hSr_meas : MeasurableSet Sr := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hΦ_int_Bbox : IntegrableOn (fun x ↦ Φ (0, x)) Bbox :=
    (hΦ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      hBbox_comp
  have hQ_vol : ∀ h, volume (Q h) = ENNReal.ofReal (ε ^ N) := fun h ↦ by
    have : Q h = Set.pi Set.univ fun i : Fin N ↦
        Ico (ε * ((h i).1 : ℝ)) (ε * ((h i).1 : ℝ) + ε) := by
      ext x; simp [Q, mul_add]
    rw [this]; exact volume_subcube_eq hε _
  have hsum_eq : ε ^ N * ∑ h : Fin N → Fin K, Φ (ε, fun i ↦ ε * ((h i).1 : ℝ)) =
      ∑ h : Fin N → Fin K, ∫ _x in Q h, Φ (ε, fun i ↦ ε * ((h i).1 : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol h,
      ENNReal.toReal_ofReal (by positivity)]
  have hint_Sb : ∫ x in Sb, Φ (0, x) = ∑ h : Fin N → Fin K, ∫ x in Q h, Φ (0, x) := by
    rw [show Sb = ⋃ h ∈ (Finset.univ : Finset (Fin N → Fin K)), Q h by
      simpa [Sb, Q, b] using subcube_partition_pi_Ico (N := N) (K := K) hε]
    exact integral_biUnion_finset Finset.univ (fun h _ ↦ hQ_meas h)
      (fun h₁ _ h₂ _ hne ↦ subcube_pairwise_disjoint hε hne)
      (fun h _ ↦ hΦ_int_Bbox.mono_set (fun x hx ↦ hSb_sub (by
        rw [show Sb = ⋃ h : Fin N → Fin K, Q h from subcube_partition_pi_Ico hε]
        exact Set.mem_iUnion.mpr ⟨h, hx⟩)))
  have hdiff1 : |ε ^ N * ∑ h : Fin N → Fin K, Φ (ε, fun i ↦ ε * ((h i).1 : ℝ)) -
      ∫ x in Sb, Φ (0, x)| ≤ η / 2 := by
    rw [hsum_eq, hint_Sb, ← Finset.sum_sub_distrib]
    have hcell : ∀ h : Fin N → Fin K,
        |(∫ _x in Q h, Φ (ε, fun i ↦ ε * ((h i).1 : ℝ))) - ∫ x in Q h, Φ (0, x)| ≤
          (η / (2 * (r + 1) ^ N)) * ε ^ N := fun h ↦ by
      have hQ_sub : Q h ⊆ Bbox := fun x hx ↦ hSb_sub (by
        rw [show Sb = ⋃ h' : Fin N → Fin K, Q h' from subcube_partition_pi_Ico hε]
        exact Set.mem_iUnion.mpr ⟨h, hx⟩)
      have hpt_h : ∀ x ∈ Q h, ‖Φ (ε, fun i ↦ ε * ((h i).1 : ℝ)) - Φ (0, x)‖ ≤
          η / (2 * (r + 1) ^ N) := fun x hx ↦ by
        have hp1 : (ε, fun i ↦ ε * ((h i).1 : ℝ)) ∈ Kset :=
          ⟨⟨hε.le, hε_le1⟩, fun i _ ↦ ⟨by positivity,
            le_trans (hx i (Set.mem_univ i)).1 (hQ_sub hx i (Set.mem_univ i)).2⟩⟩
        have hp2 : (0, x) ∈ Kset := ⟨⟨le_rfl, zero_le_one⟩, hQ_sub hx⟩
        have hdist : dist (ε, fun i ↦ ε * ((h i).1 : ℝ)) (0, x) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨by simpa [Real.dist_eq, abs_of_pos hε] using hε_ltδ, ?_⟩
          rw [dist_pi_lt_iff hδ_pos]
          intro i; have hi := hx i (Set.mem_univ i)
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hi.1])]
          linarith [hi.2]
        exact (Real.dist_eq _ _ ▸ hδ _ hp1 _ hp2 hdist).le
      rw [← integral_sub (integrableOn_const (by rw [hQ_vol h]; exact ENNReal.ofReal_lt_top.ne))
        (hΦ_int_Bbox.mono_set hQ_sub), ← Real.norm_eq_abs]
      exact (norm_setIntegral_le_of_norm_le_const (by rw [hQ_vol h]; exact ENNReal.ofReal_lt_top)
        hpt_h).trans_eq (by
          rw [Measure.real, hQ_vol h, ENNReal.toReal_ofReal (by positivity)])
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun h _ ↦ hcell h).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_left_comm, ← mul_pow, mul_comm (K : ℝ) ε]
    have hbN : b ^ N ≤ (r + 1) ^ N := pow_le_pow_left₀ (by positivity) hb_le N
    have hmul := mul_le_mul_of_nonneg_left hbN hη1.le
    exact hmul.trans_eq (by field_simp [pow_ne_zero N (by linarith : r + 1 ≠ 0)])
  have hdiff2 : |(∫ x in Sb, Φ (0, x)) - ∫ x in Sr, Φ (0, x)| < η / 2 := by
    rw [← setIntegral_sdiff hSr_meas (hΦ_int_Bbox.mono_set hSb_sub) hSr_sub_Sb, ← Real.norm_eq_abs]
    have hvol_Sb : volume Sb = ENNReal.ofReal (b ^ N) := by
      have : Sb = Set.pi Set.univ fun _ : Fin N ↦ Ico (0 : ℝ) (0 + b) := by simp [Sb]
      rw [this]; exact volume_subcube_eq (lt_trans hr hr_lt_b) _
    have hvol_Sr : volume Sr = ENNReal.ofReal (r ^ N) := by
      rw [volume_pi_pi]
      simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow hr.le]
    have hvol_diff : volume (Sb \ Sr) = ENNReal.ofReal (b ^ N - r ^ N) := by
      rw [measure_sdiff hSr_sub_Sb hSr_meas.nullMeasurableSet (by rw [hvol_Sr]; simp),
        hvol_Sb, hvol_Sr, ← ENNReal.ofReal_sub _ (by positivity)]
    refine (norm_setIntegral_le_of_norm_le_const (C := M0)
      (by rw [hvol_diff]; exact ENNReal.ofReal_lt_top) (fun x (hx : x ∈ Sb \ Sr) ↦ by
        rw [Real.norm_eq_abs]; exact hM0_bd x (hSb_sub hx.1))).trans_lt ?_
    rw [Measure.real, hvol_diff,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hr_lt_b.le N))]
    have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * M0)).mp hvol_small
    linarith [mul_comm (b ^ N - r ^ N) M0]
  rw [Real.dist_eq]
  have htri : |ε ^ N * ∑ h : Fin N → Fin K, Φ (ε, fun i ↦ ε * ((h i).1 : ℝ)) -
      ∫ x in Sr, Φ (0, x)| ≤
      |ε ^ N * ∑ h : Fin N → Fin K, Φ (ε, fun i ↦ ε * ((h i).1 : ℝ)) - ∫ x in Sb, Φ (0, x)| +
      |(∫ x in Sb, Φ (0, x)) - ∫ x in Sr, Φ (0, x)| := abs_sub_le _ _ _
  linarith

/-- **Riemann-sum convergence from the Meixner sum to the LUE Fredholm determinant**:
for `1 ≤ N ≤ M` and `r > 0`, as `ε → 0⁺` the discretized Meixner sum
`meixnerSum M N (exp (-ε)) ⌊r / ε⌋₊` converges to the Fredholm determinant of
`laguerreConjKernel N (M - N)` on `(r, ∞)`. -/
theorem tendsto_meixnerSum_lue {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ meixnerSum M N (Real.exp (-ε)) ⌊r / ε⌋₊)
      (nhdsWithin 0 (Ioi 0))
      (nhds (fredholmDet (volume.restrict (Ioi r)) (laguerreConjKernel N (M - N)))) := by
  rw [← fredholmDet_laguerreKernel_eq_conj N (M - N) hr.le,
    ← lue_cdf_eq_fredholmDet N (M - N) hr.le]
  have h1 : Tendsto (fun ε : ℝ ↦ ((1 - Real.exp (-ε)) / ε) ^ (M * N))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (0 : ℝ)).neg.exp)
    have hsl : Tendsto (fun ε : ℝ ↦ (1 - Real.exp (-ε)) / ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht))
      refine h.congr' (eventually_mem_nhdsWithin.mono fun ε _ ↦ ?_)
      simp [slope_def_field, div_eq_inv_mul]
    simpa only [one_pow] using hsl.pow (M * N)
  have h2 : Tendsto (fun ε : ℝ ↦ Real.exp (ε * ((N * (N - 1) / 2 : ℕ) : ℝ)))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hc : Continuous fun ε : ℝ ↦ Real.exp (ε * ((N * (N - 1) / 2 : ℕ) : ℝ)) := by fun_prop
    simpa only [zero_mul, Real.exp_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod := (((h1.mul h2).mul_const (luePartition N (M - N))⁻¹).mul
    (tendsto_riemann_lueIntegrand (α := M - N) hN hr))
  simp only [one_mul] at hprod
  exact hprod.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
    (meixnerSum_exp_eq_riemann hN hNM hε ⌊r / ε⌋₊).symm)

end MeixnerToLUE

/-! ### 3. Geometric Coupling and Exact Finite-`(M, N)` LUE Law for Exponential LPP -/

section GeometricCoupling

private lemma directedLastPassageTime_mono_weights {W₁ W₂ : ℕ → ℕ → ℝ} :
    ∀ M N : ℕ, (∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ N → W₁ m n ≤ W₂ m n) →
      directedLastPassageTime W₁ M N ≤ directedLastPassageTime W₂ M N
  | 0, _, _ | _ + 1, 0, _ => by simp
  | 1, 1, h => by simpa using h 1 1 le_rfl le_rfl le_rfl le_rfl
  | 1, n + 2, h => by
    simp only [directedLastPassageTime_one_succ]
    exact add_le_add (directedLastPassageTime_mono_weights 1 (n + 1)
      fun m k hm1 hm2 hk1 hk2 ↦ h m k hm1 hm2 hk1 (by omega))
      (h 1 (n + 2) le_rfl le_rfl (by omega) le_rfl)
  | m + 2, 1, h => by
    simp only [directedLastPassageTime_succ_one]
    exact add_le_add (directedLastPassageTime_mono_weights (m + 1) 1
      fun k n hk1 hk2 hn1 hn2 ↦ h k n hk1 (by omega) hn1 hn2)
      (h (m + 2) 1 (by omega) le_rfl le_rfl le_rfl)
  | m + 2, n + 2, h => by
    simp only [directedLastPassageTime_succ_succ]
    exact add_le_add (max_le_max
      (directedLastPassageTime_mono_weights (m + 1) (n + 2)
        fun a b ha1 ha2 hb1 hb2 ↦ h a b ha1 (by omega) hb1 hb2)
      (directedLastPassageTime_mono_weights (m + 2) (n + 1)
        fun a b ha1 ha2 hb1 hb2 ↦ h a b ha1 ha2 hb1 (by omega)))
      (h (m + 2) (n + 2) (by omega) le_rfl (by omega) le_rfl)

private lemma directedLastPassageTime_const_mul {c : ℝ} (hc : 0 ≤ c) (W : ℕ → ℕ → ℝ) :
    ∀ M N : ℕ, directedLastPassageTime (fun m n ↦ c * W m n) M N =
      c * directedLastPassageTime W M N
  | 0, _ | _ + 1, 0 => by simp
  | 1, 1 => by simp
  | 1, n + 2 => by
    simp only [directedLastPassageTime_one_succ, directedLastPassageTime_const_mul hc W 1 (n + 1)]
    ring
  | m + 2, 1 => by
    simp only [directedLastPassageTime_succ_one, directedLastPassageTime_const_mul hc W (m + 1) 1]
    ring
  | m + 2, n + 2 => by
    simp only [directedLastPassageTime_succ_succ,
      directedLastPassageTime_const_mul hc W (m + 1) (n + 2),
      directedLastPassageTime_const_mul hc W (m + 2) (n + 1), ← mul_max_of_nonneg _ _ hc]
    ring

private lemma directedLastPassageTime_add_const (W : ℕ → ℕ → ℝ) (a : ℝ) :
    ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      directedLastPassageTime (fun m n ↦ W m n + a) M N =
        directedLastPassageTime W M N + a * ((M + N - 1 : ℕ) : ℝ)
  | 0, _, hM, _ => by omega
  | _ + 1, 0, _, hN => by omega
  | 1, 1, _, _ => by simp
  | 1, n + 2, _, _ => by
    rw [directedLastPassageTime_one_succ, directedLastPassageTime_one_succ,
      directedLastPassageTime_add_const W a 1 (n + 1) le_rfl (by omega)]
    rw [show 1 + (n + 2) - 1 = (1 + (n + 1) - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
  | m + 2, 1, _, _ => by
    rw [directedLastPassageTime_succ_one, directedLastPassageTime_succ_one,
      directedLastPassageTime_add_const W a (m + 1) 1 (by omega) le_rfl]
    rw [show (m + 2) + 1 - 1 = ((m + 1) + 1 - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
  | m + 2, n + 2, _, _ => by
    rw [directedLastPassageTime_succ_succ, directedLastPassageTime_succ_succ,
      directedLastPassageTime_add_const W a (m + 1) (n + 2) (by omega) (by omega),
      directedLastPassageTime_add_const W a (m + 2) (n + 1) (by omega) (by omega),
      show (m + 2) + (n + 1) - 1 = (m + 1) + (n + 2) - 1 by omega, max_add_add_right,
      show (m + 2) + (n + 2) - 1 = ((m + 1) + (n + 2) - 1) + 1 by omega,
      Nat.cast_add, Nat.cast_one]; ring

private lemma exists_nat_directedLastPassageTime_matWeights {M N : ℕ}
    (A : Fin M → Fin N → ℕ) :
    ∀ m n : ℕ, ∃ k : ℕ, directedLastPassageTime (matWeights A) m n = (k : ℝ)
  | 0, _ | _ + 1, 0 => ⟨0, by simp⟩
  | 1, 1 => by
    rw [directedLastPassageTime_one_one, matWeights_def]; split_ifs with h
    · exact ⟨A ⟨0, by omega⟩ ⟨0, by omega⟩, rfl⟩
    · exact ⟨0, by simp⟩
  | 1, n + 2 => by
    obtain ⟨k1, hk1⟩ := exists_nat_directedLastPassageTime_matWeights A 1 (n + 1)
    rw [directedLastPassageTime_one_succ, hk1, matWeights_def]; split_ifs with h
    · exact ⟨k1 + A ⟨0, by omega⟩ ⟨n + 1, by omega⟩, by simp⟩
    · exact ⟨k1, by simp⟩
  | m + 2, 1 => by
    obtain ⟨k1, hk1⟩ := exists_nat_directedLastPassageTime_matWeights A (m + 1) 1
    rw [directedLastPassageTime_succ_one, hk1, matWeights_def]; split_ifs with h
    · exact ⟨k1 + A ⟨m + 1, by omega⟩ ⟨0, by omega⟩, by simp⟩
    · exact ⟨k1, by simp⟩
  | m + 2, n + 2 => by
    obtain ⟨k1, hk1⟩ := exists_nat_directedLastPassageTime_matWeights A (m + 1) (n + 2)
    obtain ⟨k2, hk2⟩ := exists_nat_directedLastPassageTime_matWeights A (m + 2) (n + 1)
    rw [directedLastPassageTime_succ_succ, hk1, hk2, matWeights_def]; split_ifs with h
    · exact ⟨max k1 k2 + A ⟨m + 1, by omega⟩ ⟨n + 1, by omega⟩, by
        simp [Nat.cast_add, Nat.cast_max]⟩
    · exact ⟨max k1 k2, by rw [Nat.cast_max, add_zero]⟩

private def geomCell (ε : ℝ) (k : ℕ) : Set ℝ :=
  if k = 0 then Iio ε else Ico ((k : ℝ) * ε) (((k + 1 : ℕ) : ℝ) * ε)

private lemma measurableSet_geomCell (ε : ℝ) (k : ℕ) : MeasurableSet (geomCell ε k) := by
  dsimp only [geomCell]; split_ifs <;> [exact measurableSet_Iio; exact measurableSet_Ico]

private lemma floor_div_eq_iff_mem_geomCell {ε : ℝ} (hε : 0 < ε) (x : ℝ) (k : ℕ) :
    ⌊x / ε⌋₊ = k ↔ x ∈ geomCell ε k := by
  dsimp only [geomCell]; split_ifs with hk
  · subst hk; rw [Nat.floor_eq_zero, mem_Iio, div_lt_one hε]
  · rw [mem_Ico]; constructor
    · intro h
      have hnn : 0 ≤ x / ε := by
        by_contra hlt; push Not at hlt
        exact hk (h.symm.trans (Nat.floor_of_nonpos hlt.le))
      obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff hnn).mp h
      exact ⟨(le_div_iff₀ hε).mp h1, (div_lt_iff₀ hε).mp (by push_cast; exact h2)⟩
    · rintro ⟨h1, h2⟩
      have hnn : 0 ≤ x / ε := le_trans (Nat.cast_nonneg k) ((le_div_iff₀ hε).mpr h1)
      refine (Nat.floor_eq_iff hnn).mpr ⟨(le_div_iff₀ hε).mpr h1, ?_⟩
      push_cast at h2; exact (div_lt_iff₀ hε).mpr h2

private lemma expMeasure_one_singleton (t : ℝ) : expMeasure 1 {t} = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton t)]
  exact setLIntegral_measure_zero (s := {t}) (f := gammaPDF 1 1) Real.volume_singleton

private lemma expMeasure_one_Iio {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Iio t) = ENNReal.ofReal (1 - Real.exp (-t)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hdisj : Disjoint (Iio t) {t} := Set.disjoint_singleton_right.mpr (lt_irrefl t)
  have hunion : Iio t ∪ {t} = Iic t := Set.Iio_union_right
  have hadd := measure_union (μ := expMeasure 1) hdisj (measurableSet_singleton t)
  rw [hunion, expMeasure_one_singleton, add_zero] at hadd
  rw [← hadd]
  have hcdf := cdf_expMeasure_eq zero_lt_one t; rw [cdf_eq_real, Measure.real] at hcdf
  rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Iic t)), hcdf, ite_eq_left ht,
    one_mul]

private lemma expMeasure_one_geomCell {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    expMeasure 1 (geomCell ε k) =
      ENNReal.ofReal ((1 - Real.exp (-ε)) * (Real.exp (-ε)) ^ k) := by
  dsimp only [geomCell]; split_ifs with hk
  · subst hk; rw [expMeasure_one_Iio hε.le]; simp
  · have ha : 0 ≤ (k : ℝ) * ε := by positivity
    have hb : 0 ≤ ((k + 1 : ℕ) : ℝ) * ε := by positivity
    have hab : (k : ℝ) * ε ≤ ((k + 1 : ℕ) : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hε.le
    have hdisj : Disjoint (Iio ((k : ℝ) * ε)) (Ico ((k : ℝ) * ε) (((k + 1 : ℕ) : ℝ) * ε)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1
    have hunion : Iio ((k : ℝ) * ε) ∪ Ico ((k : ℝ) * ε) (((k + 1 : ℕ) : ℝ) * ε) =
        Iio (((k + 1 : ℕ) : ℝ) * ε) := Set.Iio_union_Ico_eq_Iio hab
    have hadd := measure_union (μ := expMeasure 1) hdisj measurableSet_Ico
    rw [hunion, expMeasure_one_Iio ha, expMeasure_one_Iio hb] at hadd
    have hsub := congrArg (fun z ↦ z - ENNReal.ofReal (1 - Real.exp (-((k : ℝ) * ε)))) hadd
    rw [ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top] at hsub
    rw [← hsub, ← ENNReal.ofReal_sub _
      (by linarith [Real.exp_le_one_iff.mpr (by linarith : -((k : ℝ) * ε) ≤ 0)])]
    congr 1; rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
    have h1 : Real.exp (-(((k : ℝ) + 1) * ε)) = Real.exp (-((k : ℝ) * ε)) * Real.exp (-ε) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((k : ℝ) * -ε) = Real.exp (-((k : ℝ) * ε)) := by congr 1; ring
    rw [h1, h2]; ring

private lemma measure_geomDiscretize_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDExpOneWeights μ W) {M N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A : Fin M → Fin N → ℕ) :
    μ {ω | (fun (r : Fin M) (c : Fin N) ↦ ⌊W ω (r.1 + 1) (c.1 + 1) / ε⌋₊) = A} =
      ENNReal.ofReal ((1 - Real.exp (-ε)) ^ (M * N) *
        (Real.exp (-ε)) ^ (∑ r : Fin M, ∑ c : Fin N, A r c)) := by
  let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range N
  let cell : ℕ × ℕ → Set ℝ := fun p ↦
    if h : p.1 < M ∧ p.2 < N then geomCell ε (A ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) else Set.univ
  have hcell_meas : ∀ p, MeasurableSet (cell p) := fun p ↦ by
    dsimp only [cell]
    split_ifs <;> [exact measurableSet_geomCell _ _; exact MeasurableSet.univ]
  have hset : {ω | (fun (r : Fin M) (c : Fin N) ↦ ⌊W ω (r.1 + 1) (c.1 + 1) / ε⌋₊) = A} =
      ⋂ p ∈ S, (fun ω ↦ W ω (p.1 + 1) (p.2 + 1)) ⁻¹' cell p := by
    ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Finset.mem_product, Finset.mem_range,
      Set.mem_preimage, S]
    constructor
    · intro h p hp
      dsimp only [cell]; rw [dite_eq_left hp, ← floor_div_eq_iff_mem_geomCell hε]
      exact congrFun (congrFun h ⟨p.1, hp.1⟩) ⟨p.2, hp.2⟩
    · intro h; ext r c
      have hp := h (r.1, c.1) ⟨r.2, c.2⟩
      dsimp only [cell] at hp
      rw [dite_eq_left ⟨r.2, c.2⟩, ← floor_div_eq_iff_mem_geomCell hε] at hp
      exact hp
  rw [hset, hW.2.2.meas_biInter (hs := fun p _ ↦ ⟨cell p, hcell_meas p, rfl⟩)]
  have hfac : ∀ p ∈ S, μ ((fun ω ↦ W ω (p.1 + 1) (p.2 + 1)) ⁻¹' cell p) =
      ENNReal.ofReal ((1 - Real.exp (-ε)) *
        (Real.exp (-ε)) ^ (if h : p.1 < M ∧ p.2 < N then A ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0)) := by
    intro p hp
    have hlt : p.1 < M ∧ p.2 < N := by simpa [S] using hp
    have hcell_eq : cell p = geomCell ε (A ⟨p.1, hlt.1⟩ ⟨p.2, hlt.2⟩) := dite_eq_left hlt
    rw [hcell_eq, dite_eq_left hlt]
    exact ((hW.2.1 (p.1 + 1) (p.2 + 1) (by omega) (by omega)).measure_eq
      (measurableSet_geomCell _ _)).trans (expMeasure_one_geomCell hε _)
  rw [Finset.prod_congr rfl hfac,
    ← ENNReal.ofReal_prod_of_nonneg (fun p _ ↦ by
      have := Real.exp_le_one_iff.mpr (by linarith : -ε ≤ 0); positivity)]
  congr 1
  rw [Finset.prod_product]
  have h1 : ∏ x ∈ Finset.range M, ∏ _y ∈ Finset.range N, (1 - Real.exp (-ε)) =
      (1 - Real.exp (-ε)) ^ (M * N) := by
    simp only [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm N M]
  have h2 : ∏ x ∈ Finset.range M, ∏ y ∈ Finset.range N,
      Real.exp (-ε) ^ (if h : x < M ∧ y < N then A ⟨x, h.1⟩ ⟨y, h.2⟩ else 0) =
      Real.exp (-ε) ^ (∑ r : Fin M, ∑ c : Fin N, A r c) := by
    rw [← Fin.prod_univ_eq_prod_range (fun x ↦ ∏ y ∈ Finset.range N,
      Real.exp (-ε) ^ (if h : x < M ∧ y < N then A ⟨x, h.1⟩ ⟨y, h.2⟩ else 0)) M]
    simp_rw [← Fin.prod_univ_eq_prod_range (fun y ↦
      Real.exp (-ε) ^ (if h : _ < M ∧ y < N then A ⟨_, h.1⟩ ⟨y, h.2⟩ else 0)) N]
    simp only [Fin.is_lt, and_self, ↓reduceDIte, Fin.eta, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_congr rfl (fun _ _ ↦ Finset.prod_mul_distrib), Finset.prod_mul_distrib, h1, h2]

private lemma measureReal_geomLPP_le_eq_meixnerSum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDExpOneWeights μ W)
    {M N : ℕ} (hmeix : HasMeixnerIdentity M N) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    μ.real {ω | directedLastPassageTime
        (matWeights (fun (r : Fin M) (c : Fin N) ↦ ⌊W ω (r.1 + 1) (c.1 + 1) / ε⌋₊)) M N ≤
        (L : ℝ)} =
      meixnerSum M N (Real.exp (-ε)) L := by
  have _ : IsProbabilityMeasure μ := hW.1
  let G : Ω → Fin M → Fin N → ℕ := fun ω r c ↦ ⌊W ω (r.1 + 1) (c.1 + 1) / ε⌋₊
  let E : (Fin M → Fin N → ℕ) → Set Ω := fun A ↦
    if directedLastPassageTime (matWeights A) M N ≤ (L : ℝ) then {ω | G ω = A} else ∅
  have hunion : {ω | directedLastPassageTime (matWeights (G ω)) M N ≤ (L : ℝ)} =
      ⋃ A : Fin M → Fin N → ℕ, E A := by
    ext ω; simp only [Set.mem_ofPred, Set.mem_iUnion, E]
    constructor
    · intro h; exact ⟨G ω, by rw [ite_eq_left h]; rfl⟩
    · rintro ⟨A, hA⟩; split_ifs at hA with hle
      · rw [show G ω = A from hA]; exact hle
      · exact False.elim hA
  have hdisj : Pairwise (Function.onFun Disjoint E) :=
    fun A₁ A₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      dsimp only [E] at h1 h2; split_ifs at h1 h2 <;>
        first | exact False.elim h1 | exact False.elim h2 | exact hne (h1.symm.trans h2)
  have hnull : ∀ A, NullMeasurableSet (E A) μ := fun A ↦ by
    dsimp only [E]; split_ifs
    · have hset : {ω | G ω = A} = ⋂ p ∈ (Finset.range M ×ˢ Finset.range N),
          (fun ω ↦ W ω (p.1 + 1) (p.2 + 1)) ⁻¹'
            (if h : p.1 < M ∧ p.2 < N then geomCell ε (A ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) else Set.univ) := by
        ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Finset.mem_product, Finset.mem_range,
          Set.mem_preimage, G]
        constructor
        · intro h p hp; rw [dite_eq_left hp, ← floor_div_eq_iff_mem_geomCell hε]
          exact congrFun (congrFun h ⟨p.1, hp.1⟩) ⟨p.2, hp.2⟩
        · intro h; ext r c
          have hp := h (r.1, c.1) ⟨r.2, c.2⟩
          rw [dite_eq_left ⟨r.2, c.2⟩, ← floor_div_eq_iff_mem_geomCell hε] at hp; exact hp
      rw [hset]
      refine NullMeasurableSet.biInter (Finset.countable_toSet _) fun p _ ↦
        (hW.2.1 (p.1 + 1) (p.2 + 1) (by omega) (by omega)).aemeasurable.nullMeasurableSet_preimage
          (by split_ifs <;> [exact measurableSet_geomCell _ _; exact MeasurableSet.univ])
    · exact MeasurableSet.empty.nullMeasurableSet
  let f : (Fin M → Fin N → ℕ) → ℝ := fun A ↦
    if directedLastPassageTime (matWeights A) M N ≤ (L : ℝ) then
      (1 - Real.exp (-ε)) ^ (M * N) * (Real.exp (-ε)) ^ (∑ r : Fin M, ∑ c : Fin N, A r c)
    else 0
  have hf_nn : ∀ A, 0 ≤ f A := fun A ↦ by
    dsimp only [f]; split_ifs
    · have := Real.exp_le_one_iff.mpr (by linarith : -ε ≤ 0); positivity
    · exact le_rfl
  have hE_meas : ∀ A, μ (E A) = ENNReal.ofReal (f A) := fun A ↦ by
    dsimp only [E, f]; split_ifs
    · exact measure_geomDiscretize_eq hW hε A
    · simp
  have htsum_eq : μ {ω | directedLastPassageTime (matWeights (G ω)) M N ≤ (L : ℝ)} =
      ∑' A : Fin M → Fin N → ℕ, ENNReal.ofReal (f A) := by
    rw [hunion, measure_iUnion₀ (hdisj.mono fun _ _ h ↦ h.aedisjoint) hnull]
    simp_rw [hE_meas]
  have hne_top : (∑' A : Fin M → Fin N → ℕ, ENNReal.ofReal (f A)) ≠ ∞ := by
    rw [← htsum_eq]; exact measure_ne_top μ _
  have hsumm : Summable f :=
    (ENNReal.summable_toReal hne_top).congr fun A ↦ ENNReal.toReal_ofReal (hf_nn A)
  rw [Measure.real, htsum_eq, ← ENNReal.ofReal_tsum_of_nonneg hf_nn hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg hf_nn)]
  exact hmeix (Real.exp_pos (-ε)) (Real.exp_lt_one_iff.mpr (by linarith)) L

private lemma continuousOn_lue_fredholmDet (N α : ℕ) :
    ContinuousOn (fun r : ℝ ↦ fredholmDet (volume.restrict (Ioi r)) (laguerreConjKernel N α))
      (Ici 0) := by
  have heq : EqOn (fun r : ℝ ↦ fredholmDet (volume.restrict (Ioi r)) (laguerreConjKernel N α))
      (fun r : ℝ ↦ (luePartition N α)⁻¹ *
        ∫ x in (Set.pi Set.univ fun _ : Fin N ↦ Ioo (0 : ℝ) r), lueIntegrandEps N α 0 x)
      (Ici 0) := fun r (hr : 0 ≤ r) ↦ by
    dsimp only
    rw [← fredholmDet_laguerreKernel_eq_conj N α hr, ← lue_cdf_eq_fredholmDet N α hr,
      ← Measure.restrict_pi_pi]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (lueIntegrandEps_zero N α x).symm)
  refine ContinuousOn.congr (fun r (hr : 0 ≤ r) ↦ ?_) heq
  let Bbox : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Icc (0 : ℝ) (r + 1)
  have hBbox_comp : IsCompact Bbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun x : Fin N → ℝ ↦ lueIntegrandEps N α 0 x) :=
    (continuous_lueIntegrandEps N α).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M0, hM0⟩ := hBbox_comp.exists_bound_of_continuousOn hcont.continuousOn
  have hM_nn : 0 ≤ max M0 1 := le_trans zero_le_one (le_max_right _ _)
  let M1 : ℝ := max M0 1
  have hint_B : IntegrableOn (fun x : Fin N → ℝ ↦ lueIntegrandEps N α 0 x) Bbox :=
    hcont.continuousOn.integrableOn_compact hBbox_comp
  refine ContinuousWithinAt.mul continuousWithinAt_const ?_
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  have hpow : ContinuousAt (fun t : ℝ ↦ t ^ N) r := (continuous_pow N).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hpow (η / M1) (by positivity)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun t (ht : 0 ≤ t) htr ↦ ?_⟩
  have ht_le : t ≤ r + 1 := by
    have := lt_of_lt_of_le htr (min_le_right _ _)
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hdist_pow : |t ^ N - r ^ N| < η / M1 := by
    simpa [Real.dist_eq] using hδ (lt_of_lt_of_le htr (min_le_left _ _))
  have hdiff_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ r + 1 →
      |(∫ x in (Set.pi Set.univ fun _ : Fin N ↦ Ioo (0 : ℝ) b), lueIntegrandEps N α 0 x) -
        (∫ x in (Set.pi Set.univ fun _ : Fin N ↦ Ioo (0 : ℝ) a), lueIntegrandEps N α 0 x)| ≤
        M1 * (b ^ N - a ^ N) := fun {a b} ha hab hb ↦ by
    let Sa := Set.pi Set.univ fun _ : Fin N ↦ Ioo (0 : ℝ) a
    let Sb := Set.pi Set.univ fun _ : Fin N ↦ Ioo (0 : ℝ) b
    have hsub : Sa ⊆ Sb := fun x hx i _ ↦
      ⟨(hx i (Set.mem_univ i)).1, (hx i (Set.mem_univ i)).2.trans_le hab⟩
    have hSb_B : Sb ⊆ Bbox := fun x hx i _ ↦
      ⟨(hx i (Set.mem_univ i)).1.le, (hx i (Set.mem_univ i)).2.le.trans hb⟩
    have hSa_m : MeasurableSet Sa := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hvol : ∀ c : ℝ, 0 ≤ c → volume (Set.pi Set.univ fun _ : Fin N ↦ Ioo (0 : ℝ) c) =
        ENNReal.ofReal (c ^ N) := fun c hc ↦ by
      rw [volume_pi_pi]; simp [Real.volume_Ioo, ENNReal.ofReal_pow hc]
    have hvd : volume (Sb \ Sa) = ENNReal.ofReal (b ^ N - a ^ N) := by
      rw [measure_sdiff hsub hSa_m.nullMeasurableSet (by rw [hvol a ha]; simp),
        hvol b (ha.trans hab), hvol a ha, ← ENNReal.ofReal_sub _ (by positivity)]
    rw [← setIntegral_sdiff hSa_m (hint_B.mono_set hSb_B) hsub, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := M1)
      (by rw [hvd]; exact ENNReal.ofReal_lt_top)
      (fun x (hx : x ∈ Sb \ Sa) ↦ (hM0 x (hSb_B hx.1)).trans (le_max_left _ _))).trans_eq ?_
    rw [Measure.real, hvd, ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_pow_left₀ ha hab N))]
  rw [Real.dist_eq]
  rcases le_total t r with hle | hle
  · rw [abs_sub_comm]
    refine (hdiff_le ht hle (by linarith)).trans_lt ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht hle N))] at hdist_pow
    exact (lt_div_iff₀' (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mp hdist_pow
  · refine (hdiff_le hr hle ht_le).trans_lt ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr hle N))] at hdist_pow
    exact (lt_div_iff₀' (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mp hdist_pow

/-- **Exact finite-`(M, N)` LUE Fredholm determinant law for i.i.d. `Exp(1)` LPP**:
assuming `HasMeixnerIdentity M N` with `1 ≤ N ≤ M`, for every `r ≥ 0` the CDF of
`directedLastPassageTime (W ω) M N` equals `fredholmDet (Ioi r) (laguerreConjKernel N (M - N))`. -/
theorem measureReal_directedLastPassageTime_le_eq_fredholmDet
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ}
    (hW : IsIIDExpOneWeights μ W) {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hmeix : HasMeixnerIdentity M N) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | directedLastPassageTime (W ω) M N ≤ r} =
      fredholmDet (volume.restrict (Ioi r)) (laguerreConjKernel N (M - N)) := by
  have _ : IsProbabilityMeasure μ := hW.1
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hpos : ∀ᵐ ω ∂μ, 0 < directedLastPassageTime (W ω) M N := by
      filter_upwards [hW.ae_pos] with ω hω
      have h1 : 0 < W ω 1 1 := hω 1 1 le_rfl le_rfl
      have hmono := directedLastPassageTime_mono (fun m n hm hn ↦ (hω m n hm hn).le)
        (le_trans hN hNM) hN
      rw [directedLastPassageTime_one_one] at hmono; linarith
    have hnull : μ {ω | directedLastPassageTime (W ω) M N ≤ 0} = 0 :=
      measure_mono_null (fun ω (hω : directedLastPassageTime (W ω) M N ≤ 0) ↦
        (not_lt.mpr hω : ¬ 0 < directedLastPassageTime (W ω) M N)) (ae_iff.mp hpos)
    rw [Measure.real, hnull, ENNReal.toReal_zero,
      ← fredholmDet_laguerreKernel_eq_conj N (M - N) le_rfl,
      ← lue_cdf_eq_fredholmDet N (M - N) le_rfl, ← Measure.restrict_pi_pi]
    have hemp : (Set.pi Set.univ fun _ : Fin N ↦ Ioo (0 : ℝ) 0) = ∅ := by
      ext x; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.Ioo_self,
        Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨⟨0, hN⟩, fun h ↦ h⟩
    rw [hemp, Measure.restrict_empty, integral_zero_measure, mul_zero]
  · have hupper : μ.real {ω | directedLastPassageTime (W ω) M N ≤ r} ≤
        fredholmDet (volume.restrict (Ioi r)) (laguerreConjKernel N (M - N)) := by
      refine ge_of_tendsto (tendsto_meixnerSum_lue hN hNM hr_pos) ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [← measureReal_geomLPP_le_eq_meixnerSum hW hmeix hε ⌊r / ε⌋₊]
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
      filter_upwards [hW.ae_pos] with ω hω (hle : directedLastPassageTime (W ω) M N ≤ r)
      have hlow : ε * directedLastPassageTime
          (matWeights (fun (r : Fin M) (c : Fin N) ↦ ⌊W ω (r.1 + 1) (c.1 + 1) / ε⌋₊)) M N ≤
          directedLastPassageTime (W ω) M N := by
        rw [← directedLastPassageTime_const_mul hε.le]
        refine directedLastPassageTime_mono_weights M N fun m n hm1 hm2 hn1 hn2 ↦ ?_
        have hfl : (⌊W ω m n / ε⌋₊ : ℝ) ≤ W ω m n / ε :=
          Nat.floor_le (div_nonneg (hω m n hm1 hn1).le hε.le)
        rw [matWeights_def, dite_eq_left ⟨hm1, hm2, hn1, hn2⟩]
        have heq : (⟨m - 1, by omega⟩ : Fin M).1 + 1 = m ∧
            (⟨n - 1, by omega⟩ : Fin N).1 + 1 = n := ⟨by dsimp; omega, by dsimp; omega⟩
        rw [heq.1, heq.2]
        have := mul_le_mul_of_nonneg_left hfl hε.le; rwa [mul_div_cancel₀ _ hε.ne'] at this
      obtain ⟨k, hk⟩ := exists_nat_directedLastPassageTime_matWeights
        (fun (r : Fin M) (c : Fin N) ↦ ⌊W ω (r.1 + 1) (c.1 + 1) / ε⌋₊) M N
      change directedLastPassageTime _ M N ≤ _
      rw [hk] at hlow ⊢
      exact_mod_cast (Nat.le_floor_iff (div_nonneg hr_pos.le hε.le)).mpr
        ((le_div_iff₀' hε).mpr (hlow.trans hle))
    have hlower : fredholmDet (volume.restrict (Ioi r)) (laguerreConjKernel N (M - N)) ≤
        μ.real {ω | directedLastPassageTime (W ω) M N ≤ r} := by
      have hstep : ∀ δ : ℝ, 0 < δ → δ < r →
          fredholmDet (volume.restrict (Ioi (r - δ))) (laguerreConjKernel N (M - N)) ≤
            μ.real {ω | directedLastPassageTime (W ω) M N ≤ r} := fun δ hδ hδr ↦ by
        refine le_of_tendsto (tendsto_meixnerSum_lue hN hNM (sub_pos.mpr hδr)) ?_
        have hMN_pos : (0 : ℝ) < ((M + N - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < M + N - 1)
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hδ hMN_pos))] with ε
          (hε : 0 < ε) (hε_lt : ε < δ / ((M + N - 1 : ℕ) : ℝ))
        rw [← measureReal_geomLPP_le_eq_meixnerSum hW hmeix hε ⌊(r - δ) / ε⌋₊]
        refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
        filter_upwards [hW.ae_pos] with ω hω
          (hle : directedLastPassageTime _ M N ≤ (⌊(r - δ) / ε⌋₊ : ℝ))
        have hup : directedLastPassageTime (W ω) M N ≤
            ε * directedLastPassageTime
              (matWeights (fun (r : Fin M) (c : Fin N) ↦ ⌊W ω (r.1 + 1) (c.1 + 1) / ε⌋₊)) M N +
              ε * ((M + N - 1 : ℕ) : ℝ) := by
          rw [← directedLastPassageTime_const_mul hε.le,
            ← directedLastPassageTime_add_const _ ε M N (le_trans hN hNM) hN]
          refine directedLastPassageTime_mono_weights M N fun m n hm1 hm2 hn1 hn2 ↦ ?_
          rw [matWeights_def, dite_eq_left ⟨hm1, hm2, hn1, hn2⟩]
          have heq : (⟨m - 1, by omega⟩ : Fin M).1 + 1 = m ∧
              (⟨n - 1, by omega⟩ : Fin N).1 + 1 = n := ⟨by dsimp; omega, by dsimp; omega⟩
          rw [heq.1, heq.2]
          have hfl : W ω m n / ε ≤ (⌊W ω m n / ε⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
          have := mul_le_mul_of_nonneg_left hfl hε.le
          rw [mul_div_cancel₀ _ hε.ne'] at this; linarith
        have h1 : ε * (⌊(r - δ) / ε⌋₊ : ℝ) ≤ r - δ := by
          have := mul_le_mul_of_nonneg_left
            (Nat.floor_le (div_nonneg (sub_pos.mpr hδr).le hε.le)) hε.le
          rwa [mul_div_cancel₀ _ hε.ne'] at this
        have h2 : ε * ((M + N - 1 : ℕ) : ℝ) ≤ δ := ((lt_div_iff₀ hMN_pos).mp hε_lt).le
        have h3 := mul_le_mul_of_nonneg_left hle hε.le
        change directedLastPassageTime (W ω) M N ≤ r; linarith
      have hcont : Tendsto (fun δ : ℝ ↦
            fredholmDet (volume.restrict (Ioi (r - δ))) (laguerreConjKernel N (M - N)))
          (nhdsWithin 0 (Ioi 0))
          (nhds (fredholmDet (volume.restrict (Ioi r)) (laguerreConjKernel N (M - N)))) := by
        have hsub : Tendsto (fun δ : ℝ ↦ r - δ) (nhdsWithin 0 (Ioi 0)) (nhdsWithin r (Ici 0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa only [sub_zero] using
              ((by fun_prop : Continuous fun δ : ℝ ↦ r - δ).tendsto 0).mono_left nhdsWithin_le_nhds)
            (Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hr_pos))
              fun δ (hδ : δ < r) ↦ sub_nonneg.mpr hδ.le)
        exact (continuousOn_lue_fredholmDet N (M - N) r hr_pos.le).tendsto.comp hsub
      exact le_of_tendsto hcont (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr_pos)] with δ
          (hδ : 0 < δ) (hδr : δ < r)
        exact hstep δ hδ hδr)
    exact le_antisymm hupper hlower

end GeometricCoupling

/-! ### 4. Transpose Symmetry and Johansson's Exponential LPP Limit for All `γ > 0` -/

section JohanssonLimit

/-- Transpose invariance of directed last-passage percolation: swapping rows and columns of the
weight matrix swaps the endpoint coordinates `(M, N) ↦ (N, M)`. -/
theorem directedLastPassageTime_transpose (W : ℕ → ℕ → ℝ) :
    ∀ M N : ℕ, directedLastPassageTime (fun m n ↦ W n m) N M = directedLastPassageTime W M N
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | 1, 1 => by simp
  | 1, n + 2 => by
    simp only [directedLastPassageTime_succ_one, directedLastPassageTime_one_succ,
      directedLastPassageTime_transpose W 1 (n + 1)]
  | m + 2, 1 => by
    simp only [directedLastPassageTime_one_succ, directedLastPassageTime_succ_one,
      directedLastPassageTime_transpose W (m + 1) 1]
  | m + 2, n + 2 => by
    simp only [directedLastPassageTime_succ_succ,
      directedLastPassageTime_transpose W (m + 1) (n + 2),
      directedLastPassageTime_transpose W (m + 2) (n + 1), max_comm]

/-- Transpose invariance of `IsIIDExpOneWeights`: swapping the lattice indices preserves the
i.i.d. `Exp(1)` law. -/
theorem IsIIDExpOneWeights.transpose {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDExpOneWeights μ W) :
    IsIIDExpOneWeights μ (fun ω m n ↦ W ω n m) := by
  rw [isIIDExpOneWeights_iff] at hW ⊢
  exact ⟨hW.1, fun m n hm hn ↦ hW.2.1 n m hn hm,
    hW.2.2.precomp (Equiv.prodComm ℕ ℕ).injective⟩

private lemma johanssonMean_pos {γ : ℝ} (hγ : 0 < γ) : 0 < johanssonMean γ := by
  rw [johanssonMean_def]; positivity

private lemma johanssonMean_inv {γ : ℝ} (hγ : 0 < γ) :
    johanssonMean γ⁻¹ = γ⁻¹ * johanssonMean γ := by
  rw [johanssonMean_def, johanssonMean_def, Real.sqrt_inv]
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hq : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  generalize Real.sqrt γ = q at hsq hq ⊢
  rw [← hsq]; field_simp [hq]; ring

private lemma johanssonScale_inv {γ : ℝ} (hγ : 0 < γ) :
    johanssonScale γ⁻¹ = γ ^ (-(1 : ℝ) / 3) * johanssonScale γ := by
  rw [johanssonScale_def, johanssonScale_def, Real.sqrt_inv]
  have hq_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have h1 : 1 + (Real.sqrt γ)⁻¹ = (1 + Real.sqrt γ) / Real.sqrt γ := by
    field_simp [hq_pos.ne']; ring
  have hq_rpow : (Real.sqrt γ) ^ ((4 : ℝ) / 3) = γ ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le]; norm_num
  have hinv_rpow : γ⁻¹ ^ (-(1 / 6 : ℝ)) = γ ^ (1 / 6 : ℝ) := by
    rw [Real.inv_rpow hγ.le, Real.rpow_neg hγ.le, inv_inv]
  rw [h1, Real.div_rpow (by positivity) hq_pos.le, hq_rpow, hinv_rpow,
    div_eq_mul_inv ((1 + Real.sqrt γ) ^ ((4 : ℝ) / 3)), ← Real.rpow_neg hγ.le]
  calc
    γ ^ (1 / 6 : ℝ) * ((1 + Real.sqrt γ) ^ ((4 : ℝ) / 3) * γ ^ (-(2 / 3 : ℝ)))
        = (γ ^ (1 / 6 : ℝ) * γ ^ (-(2 / 3 : ℝ))) * (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3) := by ring
    _ = γ ^ ((1 / 6 : ℝ) + -(2 / 3 : ℝ)) * (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3) := by
          rw [← Real.rpow_add hγ]
    _ = γ ^ (-(1 : ℝ) / 3 + -(1 / 6 : ℝ)) * (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3) := by
          congr 2; norm_num
    _ = γ ^ (-(1 : ℝ) / 3) * (γ ^ (-(1 / 6 : ℝ)) * (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3)) := by
          rw [Real.rpow_add hγ]; ring

private lemma eventually_threshold_nonneg {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      0 ≤ johanssonMean γ * (k : ℝ) + johanssonScale γ * (k : ℝ) ^ ((1 : ℝ) / 3) * s := by
  have hdiv : Tendsto (fun k : ℕ ↦ johanssonScale γ * s * (k : ℝ) ^ (-(2 / 3 : ℝ)))
      atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul (johanssonScale γ * s)
  filter_upwards [eventually_ge_atTop 1,
    hdiv.eventually (Ioi_mem_nhds (neg_lt_zero.mpr (johanssonMean_pos hγ)))] with k hk hlt
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow : (k : ℝ) * (k : ℝ) ^ (-(2 / 3 : ℝ)) = (k : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [mul_comm, ← Real.rpow_add_one hk_pos.ne']; norm_num
  have hfac : johanssonMean γ * (k : ℝ) + johanssonScale γ * (k : ℝ) ^ ((1 : ℝ) / 3) * s =
      (k : ℝ) * (johanssonMean γ + johanssonScale γ * s * (k : ℝ) ^ (-(2 / 3 : ℝ))) := by
    linear_combination -johanssonScale γ * s * hpow
  rw [hfac]; exact mul_nonneg hk_pos.le (by linarith)

/-- **Johansson's Exponential LPP Scaling Limit for all `γ > 0`** (conditional on the pure
combinatorial Meixner identity `HasMeixnerIdentity`): for every `γ > 0`, `s : ℝ`, and i.i.d.
`Exp(1)` weights `W`, the normalized directed last-passage time `johanssonNormalizedLPP (W ω) γ N`
converges in distribution to the Tracy–Widom GUE CDF `tracyWidomGUECdf s`. -/
theorem tendsto_johanssonNormalizedLPP_of_meixner.{u}
    (hmeix : ∀ M N : ℕ, 1 ≤ N → N ≤ M → HasMeixnerIdentity M N)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ}
    (hW : IsIIDExpOneWeights μ W) {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    Tendsto (fun N : ℕ ↦ μ.real {ω | johanssonNormalizedLPP (W ω) γ N ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) := by
  let r_seq : ℕ → ℝ := fun k ↦
    johanssonMean γ * (k : ℝ) + johanssonScale γ * (k : ℝ) ^ ((1 : ℝ) / 3) * s
  have hevent_eq : ∀ᶠ k : ℕ in atTop,
      {ω | johanssonNormalizedLPP (W ω) γ k ≤ s} =
        {ω | directedLastPassageTime (W ω) ⌊γ * (k : ℝ)⌋₊ k ≤ r_seq k} := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hden : 0 < johanssonScale γ * (k : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_pos (johanssonScale_pos hγ) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _)
    ext ω; simp only [Set.mem_ofPred, johanssonNormalizedLPP_def, div_le_iff₀ hden,
      sub_le_iff_le_add', r_seq]
    rw [mul_comm s]
  by_cases hγ1 : 1 ≤ γ
  · let M : ℕ → ℕ := fun k ↦ ⌊γ * (k : ℝ)⌋₊
    have hNM : ∀ k, k ≤ M k := fun k ↦ Nat.le_floor (by nlinarith)
    have hM_bd : ∀ k, |(M k : ℝ) - γ * (k : ℝ)| ≤ 1 := fun k ↦ by
      have h1 : (M k : ℝ) ≤ γ * (k : ℝ) := Nat.floor_le (by positivity)
      have h2 : γ * (k : ℝ) < (M k : ℝ) + 1 := Nat.lt_floor_add_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine (tendsto_fredholmDet_laguerreConjKernel_tracyWidomGUE hγ1 hNM tendsto_id
      hM_bd (tendsto_const_nhds (x := s))).congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_threshold_nonneg hγ s, hevent_eq] with k
      hk hr_nn hev
    rw [hev, measureReal_directedLastPassageTime_le_eq_fredholmDet hW hk (hNM k)
      (hmeix (M k) k hk (hNM k)) hr_nn]
  · push Not at hγ1
    set γ' : ℝ := γ⁻¹
    have hγ' : 1 ≤ γ' := one_le_inv₀ hγ |>.mpr hγ1.le
    let N' : ℕ → ℕ := fun k ↦ ⌊γ * (k : ℝ)⌋₊
    let M' : ℕ → ℕ := fun k ↦ k
    have hNM' : ∀ k, N' k ≤ M' k := fun k ↦ Nat.floor_le_of_le (by nlinarith)
    have hN'_atTop : Tendsto N' atTop atTop := by
      have hmul : Tendsto (fun k : ℕ ↦ γ * (k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hγ
      exact tendsto_nat_floor_atTop.comp hmul
    have hM'_bd : ∀ k, |(M' k : ℝ) - γ' * (N' k : ℝ)| ≤ γ' := fun k ↦ by
      have h1 : (N' k : ℝ) ≤ γ * (k : ℝ) := Nat.floor_le (by positivity)
      have h2 : γ * (k : ℝ) < (N' k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : 0 ≤ (k : ℝ) - γ' * (N' k : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ.le)
        rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at this; linarith
      have h4 : (k : ℝ) - γ' * (N' k : ℝ) ≤ γ' := by
        have := mul_le_mul_of_nonneg_left h2.le (inv_nonneg.mpr hγ.le)
        rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul, mul_add, mul_one] at this; linarith
      exact abs_le.mpr ⟨by linarith [inv_pos.mpr hγ], h4⟩
    let s_seq : ℕ → ℝ := fun k ↦
      (r_seq k - johanssonMean γ' * (N' k : ℝ)) /
        (johanssonScale γ' * (N' k : ℝ) ^ ((1 : ℝ) / 3))
    have hs_lim : Tendsto s_seq atTop (nhds s) := by
      have hN'_real : Tendsto (fun k : ℕ ↦ (N' k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hN'_atTop
      have hN'_rpow : Tendsto (fun k : ℕ ↦ (N' k : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hN'_real
      have hterm1 : Tendsto (fun k : ℕ ↦ (γ * (k : ℝ) - (N' k : ℝ)) / (N' k : ℝ) ^ ((1 : ℝ) / 3))
          atTop (nhds 0) := by
        refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hN'_rpow)
        · filter_upwards [hN'_atTop.eventually_ge_atTop 1] with k hk
          exact div_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity))) (by positivity)
        · filter_upwards [hN'_atTop.eventually_ge_atTop 1] with k hk
          exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (γ * (k : ℝ))])
            (by positivity)
      have hratio : Tendsto (fun k : ℕ ↦ (γ * (k : ℝ)) / (N' k : ℝ)) atTop (nhds 1) := by
        have hup : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (N' k : ℝ)) atTop (nhds 1) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hN'_real)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
        · filter_upwards [hN'_atTop.eventually_ge_atTop 1] with k hk
          exact (one_le_div (Nat.cast_pos.mpr hk)).mpr (Nat.floor_le (by positivity))
        · filter_upwards [hN'_atTop.eventually_ge_atTop 1] with k hk
          have hpos : (0 : ℝ) < N' k := Nat.cast_pos.mpr hk
          rw [div_le_iff₀ hpos, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
          exact (Nat.lt_floor_add_one _).le
      have hterm2 : Tendsto (fun k : ℕ ↦ ((γ * (k : ℝ)) / (N' k : ℝ)) ^ ((1 : ℝ) / 3) * s)
          atTop (nhds s) := by
        simpa only [Function.comp_def, Real.one_rpow, one_mul] using
          ((Real.continuousAt_rpow_const 1 ((1 : ℝ) / 3) (Or.inl one_ne_zero)).tendsto.comp
            hratio).mul_const s
      have hcomb := (hterm1.const_mul (johanssonMean γ' / johanssonScale γ')).add hterm2
      rw [mul_zero, zero_add] at hcomb
      refine hcomb.congr' (hN'_atTop.eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
      have hN'_pos : (0 : ℝ) < N' k := Nat.cast_pos.mpr hk
      have hσ'_ne : johanssonScale γ' ≠ 0 := (johanssonScale_pos (inv_pos.mpr hγ)).ne'
      have hpow_ne : (N' k : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hN'_pos _).ne'
      have hmean_eq : johanssonMean γ * (k : ℝ) = johanssonMean γ' * (γ * (k : ℝ)) := by
        rw [johanssonMean_inv hγ]; field_simp [hγ.ne']
      have hscale_eq : johanssonScale γ * (k : ℝ) ^ ((1 : ℝ) / 3) =
          johanssonScale γ' * (γ * (k : ℝ)) ^ ((1 : ℝ) / 3) := by
        rw [johanssonScale_inv hγ, Real.mul_rpow hγ.le (Nat.cast_nonneg k)]
        calc
          johanssonScale γ * (k : ℝ) ^ ((1 : ℝ) / 3)
              = (γ ^ (-(1 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3)) * johanssonScale γ *
                  (k : ℝ) ^ ((1 : ℝ) / 3) := by
                rw [← Real.rpow_add hγ]; norm_num
          _ = _ := by ring
      dsimp only [s_seq, r_seq]
      rw [hmean_eq, hscale_eq, Real.div_rpow (by positivity) hN'_pos.le]
      field_simp [hσ'_ne, hpow_ne]; ring
    refine (tendsto_fredholmDet_laguerreConjKernel_tracyWidomGUE hγ' hNM' hN'_atTop
      hM'_bd hs_lim).congr' ?_
    filter_upwards [hN'_atTop.eventually_ge_atTop 1, eventually_threshold_nonneg hγ s,
      hevent_eq] with k hk hr_nn hev
    have hthr : johanssonMean γ' * (N' k : ℝ) +
        johanssonScale γ' * (N' k : ℝ) ^ ((1 : ℝ) / 3) * s_seq k = r_seq k := by
      have hden_ne : johanssonScale γ' * (N' k : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 :=
        mul_ne_zero (johanssonScale_pos (inv_pos.mpr hγ)).ne'
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).ne'
      dsimp only [s_seq]; rw [mul_div_cancel₀ _ hden_ne]; ring
    rw [hthr, hev]
    have htrans : {ω | directedLastPassageTime (W ω) (N' k) (M' k) ≤ r_seq k} =
        {ω | directedLastPassageTime (fun m n ↦ W ω n m) (M' k) (N' k) ≤ r_seq k} := by
      ext ω; simp only [Set.mem_ofPred, directedLastPassageTime_transpose]
    rw [htrans]
    exact (measureReal_directedLastPassageTime_le_eq_fredholmDet hW.transpose hk (hNM' k)
      (hmeix (M' k) (N' k) hk (hNM' k)) hr_nn).symm

end JohanssonLimit

end ProbabilityTheory
