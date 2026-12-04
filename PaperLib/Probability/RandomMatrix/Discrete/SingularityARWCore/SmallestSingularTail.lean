module

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import PaperLib.Probability.RandomMatrix.CompressibleVectors

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.CompressibleDecomposition
import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.HalaszAntiConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Init
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Smallest Singular Value Exponential Tail and Singularity Rate via LCD Nets

This module proves the Rudelson–Vershynin smallest singular value exponential tail and exponential
singularity-probability bound for real i.i.d. random matrices with finitely supported non-degenerate
entry laws, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.intLatticeBall`: integer lattice ball `ℤ^n ∩ B_2(0, R)`.

## Main results

* `PaperLib.ProbabilityTheory.card_intLatticeBall_le`: Gaussian-integral cardinality upper bound
  for `intLatticeBall`.
* `PaperLib.ProbabilityTheory.leastCommonDenom_incompressible_ge`: `Ω(√n)` lower bound on
  `leastCommonDenom α γ (Δ • v.ofLp)` for incompressible unit vectors.
* `PaperLib.ProbabilityTheory.exists_deleteCol_structured_kernel_exp_tail`: exponential tail for
  the event that the `n - 1` remaining columns admit a compressible or small-LCD orthogonal unit
  vector.
* `PaperLib.ProbabilityTheory.exists_smallestSingularValue_exp_tail`,
  `PaperLib.ProbabilityTheory.exists_det_eq_zero_exp_tail`:
  `P(σ_min(M) ≤ t / √n) ≤ C t + exp(-c n)` and `P(det(M) = 0) ≤ exp(-c n)` for large `n`.
* `PaperLib.ProbabilityTheory.not_smallestSingularTail_dirac`: sharpness on `Measure.dirac 0`.

## References

* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Adv. Math. 218 (2008), 600–633.
* V. Jain, A. Sah, and M. Sawhney, *Singularity of discrete random matrices*, Geom. Funct. Anal.
  31 (2021), 1160–1218.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Integer lattice ball counting via the Gaussian integral trick -/

/-- The finite set of integer lattice points `p : Fin n → ℤ` lying inside the closed Euclidean
ball of radius `R`. -/
def intLatticeBall (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(⌈R⌉ : ℤ)) (⌈R⌉ : ℤ)).filter
    fun p ↦ ‖WithLp.toLp 2 (fun i ↦ (p i : ℝ))‖ ≤ R

/-- Definitional expansion of `ProbabilityTheory.intLatticeBall`. -/
theorem intLatticeBall_def (n : ℕ) (R : ℝ) :
    intLatticeBall n R =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(⌈R⌉ : ℤ)) (⌈R⌉ : ℤ)).filter
        fun p ↦ ‖WithLp.toLp 2 (fun i ↦ (p i : ℝ))‖ ≤ R := by rfl

@[simp, grind =]
theorem mem_intLatticeBall_iff {n : ℕ} {R : ℝ} {p : Fin n → ℤ} :
    p ∈ intLatticeBall n R ↔ ‖WithLp.toLp 2 (fun i ↦ (p i : ℝ))‖ ≤ R := by
  rw [intLatticeBall_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hp ↦ ⟨fun i ↦ ?_, hp⟩⟩
  rw [Finset.mem_Icc]
  have hcoord : |(p i : ℝ)| ≤ R := by
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (WithLp.toLp 2 (fun j : Fin n ↦ (p j : ℝ))) i).trans hp
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hcoord.trans (Int.le_ceil R))
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- **Gaussian-integral integer lattice ball count**: for every `n ≥ 1` and `R ≥ 0`, the number of
integer lattice points `p ∈ ℤ^n` with `‖p‖₂ ≤ R` is at most
`(√(2 π e) * (R + √n / 2) / √n) ^ n`. -/
theorem card_intLatticeBall_le {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    ((intLatticeBall n R).card : ℝ) ≤
      (Real.sqrt (2 * Real.pi * Real.exp 1) * (R + Real.sqrt n / 2) / Real.sqrt n) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set R_b : ℝ := R + Real.sqrt n / 2; have hRb_pos : 0 < R_b := by positivity
  set lam : ℝ := (n : ℝ) / (2 * R_b ^ 2); have hlam_pos : 0 < lam := by positivity
  let C : (Fin n → ℤ) → Set (Fin n → ℝ) := fun p ↦
    Set.univ.pi fun i ↦ Set.Ico ((p i : ℝ) - 1 / 2) ((p i : ℝ) + 1 / 2)
  have hC_meas : ∀ p, MeasurableSet (C p) := fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hC_disj : Pairwise (Disjoint on C) := fun p q hpq ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxp hxq
    obtain ⟨i, hi⟩ : ∃ i : Fin n, p i ≠ q i := by
      by_contra hall; push Not at hall; exact hpq (funext hall)
    have h1 := hxp i (Set.mem_univ i); have h2 := hxq i (Set.mem_univ i)
    have hlt : |(p i : ℝ) - (q i : ℝ)| < 1 :=
      abs_lt.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    have hge : (1 : ℝ) ≤ |(p i : ℝ) - (q i : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    linarith
  have hC_vol : ∀ p, (volume : Measure (Fin n → ℝ)) (C p) = 1 := fun p ↦ by
    dsimp [C]; rw [Real.volume_pi_Ico]
    simp_rw [show ∀ i : Fin n, ((p i : ℝ) + 1 / 2) - ((p i : ℝ) - 1 / 2) = 1 from fun _ ↦ by ring]
    simp
  let g : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i : Fin n, Real.exp (-lam * (x i) ^ 2)
  have hg_int : Integrable g (volume : Measure (Fin n → ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun _ : Fin n ↦ integrable_exp_neg_mul_sq hlam_pos
  have hg_integral : ∫ x : Fin n → ℝ, g x = (Real.sqrt (Real.pi / lam)) ^ n := by
    have h1 := MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin n)
      (fun t : ℝ ↦ Real.exp (-lam * t ^ 2))
    rw [integral_gaussian lam, Fintype.card_fin] at h1; exact h1
  have hg_lower : ∀ p ∈ intLatticeBall n R, ∀ x ∈ C p, Real.exp (-(n : ℝ) / 2) ≤ g x := by
    intro p hp x hx; rw [mem_intLatticeBall_iff] at hp
    have hdiff_le : ‖WithLp.toLp 2 (fun i : Fin n ↦ x i - (p i : ℝ))‖ ≤ Real.sqrt n / 2 := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [div_pow, Real.sq_sqrt hn_pos.le, EuclideanSpace.norm_sq_eq,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      calc ∑ i : Fin n, ‖x i - (p i : ℝ)‖ ^ 2
          ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hxi := hx i (Set.mem_univ i)
            have habs : |x i - (p i : ℝ)| ≤ 1 / 2 :=
              abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
            simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (n : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hx_norm : ‖WithLp.toLp 2 x‖ ≤ R_b := by
      rw [show (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) =
          WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ)) +
            WithLp.toLp 2 (fun i : Fin n ↦ x i - (p i : ℝ)) by
        apply WithLp.ofLp_injective 2; ext i; simp]
      exact (norm_add_le _ _).trans (add_le_add hp hdiff_le)
    have hsum_sq : ∑ i : Fin n, (x i) ^ 2 ≤ R_b ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
      rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hmul : lam * ∑ i : Fin n, (x i) ^ 2 ≤ (n : ℝ) / 2 :=
      (mul_le_mul_of_nonneg_left hsum_sq hlam_pos.le).trans_eq
        (by dsimp [lam]; field_simp [hRb_pos.ne'])
    rw [show g x = Real.exp (-lam * ∑ i : Fin n, (x i) ^ 2) by
      dsimp [g]; rw [← Real.exp_sum, ← Finset.mul_sum]]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsum_le : ((intLatticeBall n R).card : ℝ) * Real.exp (-(n : ℝ) / 2) ≤
      (Real.sqrt (Real.pi / lam)) ^ n := by
    calc ((intLatticeBall n R).card : ℝ) * Real.exp (-(n : ℝ) / 2)
        = ∑ _p ∈ intLatticeBall n R, Real.exp (-(n : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ intLatticeBall n R, ∫ x in C p, g x := Finset.sum_le_sum fun p hp ↦ by
          have hc : IntegrableOn (fun _ : Fin n → ℝ ↦ Real.exp (-(n : ℝ) / 2)) (C p) volume :=
            integrableOn_const (hs := by rw [hC_vol p]; exact ENNReal.one_ne_top)
          have hle := setIntegral_mono_on hc hg_int.integrableOn (hC_meas p) (hg_lower p hp)
          rwa [setIntegral_const, Measure.real, hC_vol p, ENNReal.toReal_one, one_smul] at hle
      _ = ∫ x in ⋃ p ∈ intLatticeBall n R, C p, g x :=
          (integral_biUnion_finset (intLatticeBall n R) (fun p _ ↦ hC_meas p)
            (fun p _ q _ hpq ↦ hC_disj hpq) (fun _ _ ↦ hg_int.integrableOn)).symm
      _ ≤ (Real.sqrt (Real.pi / lam)) ^ n := (setIntegral_le_integral hg_int
          (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans_eq
          hg_integral
  have hcard_le : ((intLatticeBall n R).card : ℝ) ≤
      Real.exp ((n : ℝ) / 2) * (Real.sqrt (Real.pi / lam)) ^ n := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos ((n : ℝ) / 2)).le
    have hcancel : Real.exp ((n : ℝ) / 2) * (((intLatticeBall n R).card : ℝ) *
        Real.exp (-(n : ℝ) / 2)) = ((intLatticeBall n R).card : ℝ) := by
      rw [mul_left_comm, ← Real.exp_add]; ring_nf; simp
    linarith
  refine hcard_le.trans_eq ?_
  have hexp_pow : Real.exp ((n : ℝ) / 2) = (Real.sqrt (Real.exp 1)) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_pos 1).le,
      Real.exp_one_rpow]; congr 1; ring
  rw [hexp_pow, ← mul_pow]; congr 1
  rw [show Real.sqrt (Real.pi / lam) = Real.sqrt (2 * Real.pi) * R_b / Real.sqrt n by
      rw [show Real.pi / lam = (2 * Real.pi * R_b ^ 2) / (n : ℝ) by
        dsimp [lam]; field_simp [hn_pos.ne', hRb_pos.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hRb_pos.le],
    show 2 * Real.pi * Real.exp 1 = Real.exp 1 * (2 * Real.pi) by ring,
    Real.sqrt_mul (Real.exp_pos 1).le]; ring

/-! ### 2. Incompressible LCD lower bound -/

/-- **Incompressible LCD lower bound**: every `(δ, ρ)`-incompressible unit vector `v ∈ ℝ^n`
satisfies `(√δ / (2 √2 Δ)) * √n ≤ leastCommonDenom α γ (Δ • v.ofLp)` whenever `0 < γ ≤ ρ` and
`α, Δ > 0`. -/
theorem leastCommonDenom_incompressible_ge {n : ℕ} (hn : 1 ≤ n)
    {δ ρ α γ Δ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hα : 0 < α) (hγ : 0 < γ)
    (hγρ : γ ≤ ρ) (hΔ : 0 < Δ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ incompressibleVectors n δ ρ) :
    (Real.sqrt δ / (2 * Real.sqrt 2 * Δ)) * Real.sqrt n ≤
      leastCommonDenom α γ (Δ • v.ofLp) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hv_norm : ‖v‖ = 1 := norm_eq_one_of_mem_incompressibleVectors hv
  set M : ℝ := Real.sqrt (2 / (δ * n)); have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  let D_set : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ |v.ofLp i| ≤ M
  have hS_card : ((D_setᶜ).card : ℝ) ≤ δ * (n : ℝ) := by
    have hsum_ge : ((D_setᶜ).card : ℝ) * (2 / (δ * (n : ℝ))) ≤ 1 := by
      calc ((D_setᶜ).card : ℝ) * (2 / (δ * (n : ℝ)))
          = ∑ _i ∈ D_setᶜ, M ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt (by positivity)]
        _ ≤ ∑ i ∈ D_setᶜ, (v.ofLp i) ^ 2 := Finset.sum_le_sum fun i hi ↦ by
            have hlt : M < |v.ofLp i| := by simpa [D_set] using hi
            simpa [sq_abs] using pow_le_pow_left₀ hM_pos.le hlt.le 2
        _ ≤ ∑ i : Fin n, (v.ofLp i) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = 1 := by
            rw [← one_pow 2, ← hv_norm, EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hmul := mul_le_mul_of_nonneg_right hsum_ge (by positivity : 0 ≤ δ * (n : ℝ))
    have hsimp : ((D_setᶜ).card : ℝ) * (2 / (δ * (n : ℝ))) * (δ * (n : ℝ)) =
        2 * ((D_setᶜ).card : ℝ) := by field_simp [hδ.ne', hn_pos.ne']
    linarith
  have htail_norm : ρ ≤ ‖WithLp.toLp 2 (restrictVec D_set v.ofLp)‖ :=
    (sq_le_sq₀ hρ.le (norm_nonneg _)).mp <| by
      rw [norm_restrictVec_sq]; simpa using sum_sq_compl_ge_of_mem_incompressible hρ.le hv hS_card
  have hΔv_ne : Δ • v.ofLp ≠ 0 := fun h0 ↦ by
    have hv0 : v = 0 := WithLp.ofLp_injective 2 ((smul_eq_zero.mp h0).resolve_left hΔ.ne')
    rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
  have hΔv_norm : ‖WithLp.toLp 2 (Δ • v.ofLp)‖ = Δ := by
    change ‖Δ • v‖ = Δ; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΔ, hv_norm, mul_one]
  have hrestrict_norm : ‖WithLp.toLp 2 (restrictVec D_set (Δ • v.ofLp))‖ =
      Δ * ‖WithLp.toLp 2 (restrictVec D_set v.ofLp)‖ := by
    rw [restrictVec_smul]; change ‖Δ • WithLp.toLp 2 (restrictVec D_set v.ofLp)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΔ]
  have hD_abs : ∀ i ∈ D_set, |(Δ • v.ofLp) i| ≤ Δ * M := fun i hi ↦ by
    simp only [D_set, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hΔ]
    exact mul_le_mul_of_nonneg_left hi hΔ.le
  have hD_norm : γ * ‖WithLp.toLp 2 (Δ • v.ofLp)‖ ≤
      ‖WithLp.toLp 2 (restrictVec D_set (Δ • v.ofLp))‖ := by
    rw [hΔv_norm, hrestrict_norm]
    exact (mul_le_mul_of_nonneg_right hγρ hΔ.le).trans
      ((mul_comm ρ Δ).le.trans (mul_le_mul_of_nonneg_left htail_norm hΔ.le))
  refine le_trans ?_ (inv_two_mul_le_leastCommonDenom_of_restrictVec (n := n) hα hγ hΔv_ne
    (mul_pos hΔ hM_pos) hD_abs hD_norm)
  rw [show M = Real.sqrt 2 / (Real.sqrt δ * Real.sqrt n) by
    dsimp [M]; rw [Real.sqrt_div zero_le_two, Real.sqrt_mul hδ.le]]
  have hsd_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  field_simp [hΔ.ne', hsd_pos.ne', hsn_pos.ne', hs2_pos.ne']; exact le_rfl

/-! ### 3. Dyadic LCD shell nets and small-LCD kernel-vector exponential tail -/

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (I : Finset ι) (E : ι → Set Ω) :
    P.real (⋃ i ∈ I, E i) ≤ ∑ i ∈ I, P.real (E i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma abs_sum_le_sqrt_mul_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    |∑ k : Fin n, v.ofLp k| ≤ Real.sqrt n * ‖v‖ := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
  have hinner : ⟪ones, v⟫_ℝ = ∑ k : Fin n, v.ofLp k := by
    simp [ones, PiLp.inner_apply, RCLike.inner_apply]
  have hones_norm : ‖ones‖ = Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]; simp [ones, Finset.sum_const, nsmul_eq_mul]
  rw [← hinner, ← hones_norm]; exact abs_real_inner_le_norm ones v

/-- Representative-picked `4 √(α n) / (Δ D)`-net contained inside a dyadic LCD shell `S_D`. -/
private lemma exists_shell_net_lcd {n : ℕ} (hn : 1 ≤ n)
    {δ ρ α γ Δ D C_lat : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hγ : 0 < γ) (hΔ : 0 < Δ)
    (hClat : C_lat = Real.sqrt (2 * Real.pi * Real.exp 1) * (3 + Real.sqrt 2 / Real.sqrt δ) * Δ)
    (hD_min : (Real.sqrt δ / (2 * Real.sqrt 2 * Δ)) * Real.sqrt n ≤ D)
    (hαD : Real.sqrt (α * (n : ℝ)) ≤ Δ * D) :
    ∃ 𝒩' : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ w ∈ 𝒩', w ∈ incompressibleVectors n δ ρ ∧
        D ≤ leastCommonDenom α γ (Δ • w.ofLp) ∧
        leastCommonDenom α γ (Δ • w.ofLp) < 2 * D) ∧
      (∀ v ∈ incompressibleVectors n δ ρ,
        D ≤ leastCommonDenom α γ (Δ • v.ofLp) →
        leastCommonDenom α γ (Δ • v.ofLp) < 2 * D →
        ∃ w ∈ 𝒩', ‖v - w‖ ≤ 4 * Real.sqrt (α * (n : ℝ)) / (Δ * D)) ∧
      (𝒩'.card : ℝ) ≤ (3 * Δ * D / Real.sqrt (α * (n : ℝ))) * (C_lat * D / Real.sqrt n) ^ n := by
  classical
  let S_D : Set (EuclideanSpace ℝ (Fin n)) :=
    {v | v ∈ incompressibleVectors n δ ρ ∧
      D ≤ leastCommonDenom α γ (Δ • v.ofLp) ∧ leastCommonDenom α γ (Δ • v.ofLp) < 2 * D}
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsd_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_min
  set ε_t : ℝ := Real.sqrt (α * (n : ℝ)) / Δ; have hεt_pos : 0 < ε_t := by positivity
  set M_t : ℕ := Nat.ceil (D / ε_t) + 1; set β : ℝ := 2 * Real.sqrt (α * (n : ℝ)) / (Δ * D)
  let q : Fin M_t → (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun k p ↦
    ((D + (k.1 : ℝ) * ε_t) * Δ)⁻¹ • WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ))
  let I : Finset (Fin M_t × (Fin n → ℤ)) := Finset.univ ×ˢ intLatticeBall n (3 * Δ * D)
  let I_ne := I.filter fun kp ↦ ∃ v ∈ S_D, ‖v - q kp.1 kp.2‖ ≤ β
  let rep : Fin M_t × (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun kp ↦
    if h : ∃ v ∈ S_D, ‖v - q kp.1 kp.2‖ ≤ β then h.choose else 0
  refine ⟨I_ne.image rep, ?_, ?_, ?_⟩
  · intro w hw; rcases Finset.mem_image.mp hw with ⟨kp, hkp, rfl⟩
    have hex : ∃ v ∈ S_D, ‖v - q kp.1 kp.2‖ ≤ β := (Finset.mem_filter.mp hkp).2
    dsimp only [rep]; split_ifs; exact hex.choose_spec.1
  · intro v hv_inc hv_lo hv_hi
    have hv_norm : ‖v‖ = 1 := norm_eq_one_of_mem_incompressibleVectors hv_inc
    have hΔv_ne : Δ • v.ofLp ≠ 0 := fun h0 ↦ by
      have hv0 : v = 0 := WithLp.ofLp_injective 2 ((smul_eq_zero.mp h0).resolve_left hΔ.ne')
      rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
    let T_v : Set ℝ := {t : ℝ | 0 < t ∧ torusNorm (t • (Δ • v.ofLp)) <
      min (γ * ‖WithLp.toLp 2 (t • (Δ • v.ofLp))‖) (Real.sqrt (α * (n : ℝ)))}
    have hv_hi' : sInf T_v < 2 * D := by rwa [← leastCommonDenom_def]
    obtain ⟨t, ⟨ht_pos, ht_tor⟩, ht_lt⟩ := (csInf_lt_iff (⟨0, fun _ ht ↦ ht.1.le⟩ : BddBelow T_v)
      (leastCommonDenom_set_nonempty (n := n) hα hγ hΔv_ne)).mp hv_hi'
    have ht_ge_D : D ≤ t := hv_lo.trans (leastCommonDenom_le_of_mem ht_pos ht_tor)
    let p : Fin n → ℤ := fun i ↦ round ((t • (Δ • v.ofLp)) i)
    have hp_diff : ‖WithLp.toLp 2 (fun i : Fin n ↦ t * Δ * v.ofLp i - (p i : ℝ))‖ <
        Real.sqrt (α * (n : ℝ)) := by
      rw [show ‖WithLp.toLp 2 (fun i : Fin n ↦ t * Δ * v.ofLp i - (p i : ℝ))‖ =
          torusNorm (t • (Δ • v.ofLp)) by
        rw [EuclideanSpace.norm_eq, torusNorm_def]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [p, torusDist_def, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring_nf]
      exact lt_of_lt_of_le ht_tor (min_le_right _ _)
    have hp_mem : p ∈ intLatticeBall n (3 * Δ * D) := by
      rw [mem_intLatticeBall_iff, show WithLp.toLp 2 (fun i : Fin n ↦ (p i : ℝ)) =
        (t * Δ) • v - WithLp.toLp 2 (fun i : Fin n ↦ t * Δ * v.ofLp i - (p i : ℝ)) by
        apply WithLp.ofLp_injective 2; ext i; simp]
      have htri := norm_sub_le ((t * Δ) • v)
        (WithLp.toLp 2 (fun i : Fin n ↦ t * Δ * v.ofLp i - (p i : ℝ)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos ht_pos hΔ), hv_norm, mul_one] at htri
      linarith [mul_le_mul_of_nonneg_right ht_lt.le hΔ.le]
    let k_nat : ℕ := Nat.floor ((t - D) / ε_t)
    have hk_lt : k_nat < M_t := by
      have hfl : (k_nat : ℝ) ≤ D / ε_t := (Nat.floor_le (div_nonneg (by linarith) hεt_pos.le)).trans
        (div_le_div_of_nonneg_right (by linarith) hεt_pos.le)
      have hceil : k_nat ≤ Nat.ceil (D / ε_t) := by exact_mod_cast hfl.trans (Nat.le_ceil _)
      omega
    let k : Fin M_t := ⟨k_nat, hk_lt⟩; set t_k : ℝ := D + (k.1 : ℝ) * ε_t
    have htk_ge : D ≤ t_k := by dsimp [t_k]; linarith [mul_nonneg (Nat.cast_nonneg k.1) hεt_pos.le]
    have htk_pos : 0 < t_k := lt_of_lt_of_le hD_pos htk_ge
    have htk_diff : |t_k - t| ≤ ε_t := by
      have h1' : (k_nat : ℝ) * ε_t ≤ t - D :=
        (le_div_iff₀ hεt_pos).mp (Nat.floor_le (div_nonneg (by linarith) hεt_pos.le))
      have h2' : t - D < ((k_nat : ℝ) + 1) * ε_t :=
        (div_lt_iff₀ hεt_pos).mp (Nat.lt_floor_add_one ((t - D) / ε_t))
      rw [abs_le]; constructor <;> dsimp [t_k, k] <;> linarith
    have hv_dist_q : ‖v - q k p‖ ≤ β := by
      have hscale : (t_k * Δ) • (v - q k p) =
          WithLp.toLp 2 (fun i : Fin n ↦ t * Δ * v.ofLp i - (p i : ℝ)) + ((t_k - t) * Δ) • v := by
        apply WithLp.ofLp_injective 2; ext i
        simp only [q, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, WithLp.ofLp_smul,
          WithLp.ofLp_sub, WithLp.ofLp_add, smul_eq_mul]
        have htkΔ : t_k * Δ ≠ 0 := (mul_pos htk_pos hΔ).ne'; field_simp [htkΔ]; ring
      have hnorm_scaled : (t_k * Δ) * ‖v - q k p‖ ≤ 2 * Real.sqrt (α * (n : ℝ)) := by
        rw [show (t_k * Δ) * ‖v - q k p‖ = ‖(t_k * Δ) • (v - q k p)‖ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos htk_pos hΔ)], hscale]
        have htri := norm_add_le
          (WithLp.toLp 2 (fun i : Fin n ↦ t * Δ * v.ofLp i - (p i : ℝ))) (((t_k - t) * Δ) • v)
        have h2 : ‖((t_k - t) * Δ) • v‖ ≤ Real.sqrt (α * (n : ℝ)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hΔ, hv_norm, mul_one]
          have h3 := mul_le_mul_of_nonneg_right htk_diff hΔ.le
          have h4 : ε_t * Δ = Real.sqrt (α * (n : ℝ)) := by dsimp [ε_t]; field_simp [hΔ.ne']
          linarith
        linarith
      exact ((le_div_iff₀ (mul_pos htk_pos hΔ)).mpr (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hΔ hD_pos) (by nlinarith))
    have hkp_mem : (k, p) ∈ I_ne := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k, hp_mem⟩, ⟨v, ⟨hv_inc, hv_lo, hv_hi⟩, hv_dist_q⟩⟩
    refine ⟨rep (k, p), Finset.mem_image_of_mem rep hkp_mem, ?_⟩
    have hex : ∃ u ∈ S_D, ‖u - q k p‖ ≤ β := (Finset.mem_filter.mp hkp_mem).2
    have hrep_dist : ‖rep (k, p) - q k p‖ ≤ β := by
      dsimp only [rep]; split_ifs; exact hex.choose_spec.2
    calc ‖v - rep (k, p)‖ = ‖(v - q k p) - (rep (k, p) - q k p)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ β + β := (norm_sub_le _ _).trans (add_le_add hv_dist_q hrep_dist)
      _ = 4 * Real.sqrt (α * (n : ℝ)) / (Δ * D) := by dsimp [β]; ring
  · have hcard1 : ((I_ne.image rep).card : ℝ) ≤
        (M_t : ℝ) * ((intLatticeBall n (3 * Δ * D)).card : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le I _)).trans_eq
        (by simp [I, Finset.card_product])
    have hMt_le : (M_t : ℝ) ≤ 3 * Δ * D / Real.sqrt (α * (n : ℝ)) := by
      have hceil_lt : (Nat.ceil (D / ε_t) : ℝ) < D / ε_t + 1 := Nat.ceil_lt_add_one (by positivity)
      have hratio : D / ε_t = Δ * D / Real.sqrt (α * (n : ℝ)) := by
        dsimp [ε_t]; field_simp [hΔ.ne', (Real.sqrt_pos.mpr (mul_pos hα hn_pos)).ne']
      have hge1 : (1 : ℝ) ≤ Δ * D / Real.sqrt (α * (n : ℝ)) :=
        (one_le_div (Real.sqrt_pos.mpr (mul_pos hα hn_pos))).mpr hαD
      have hMt_cast : (M_t : ℝ) = (Nat.ceil (D / ε_t) : ℝ) + 1 := by dsimp [M_t]; push_cast; ring
      linarith [show 3 * Δ * D / Real.sqrt (α * (n : ℝ)) =
        3 * (Δ * D / Real.sqrt (α * (n : ℝ))) by ring]
    have hlat_le : ((intLatticeBall n (3 * Δ * D)).card : ℝ) ≤ (C_lat * D / Real.sqrt n) ^ n := by
      rw [hClat]
      refine (card_intLatticeBall_le hn (by positivity : 0 ≤ 3 * Δ * D)).trans
        (pow_le_pow_left₀ (by positivity) ?_ n)
      have hsn_le : Real.sqrt n / 2 ≤ (Real.sqrt 2 / Real.sqrt δ) * (Δ * D) := by
        have hmul := mul_le_mul_of_nonneg_left hD_min
          (by positivity : 0 ≤ (Real.sqrt 2 / Real.sqrt δ) * Δ)
        have hsimp : (Real.sqrt 2 / Real.sqrt δ) * Δ *
            ((Real.sqrt δ / (2 * Real.sqrt 2 * Δ)) * Real.sqrt n) = Real.sqrt n / 2 := by
          field_simp [hsd_pos.ne', hs2_pos.ne', hΔ.ne']
        linarith
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith : 3 * Δ * D + Real.sqrt n / 2 ≤
          (3 + Real.sqrt 2 / Real.sqrt δ) * Δ * D)
          (Real.sqrt_nonneg (2 * Real.pi * Real.exp 1))) hsn_pos.le).trans_eq (by ring)
    exact hcard1.trans (mul_le_mul hMt_le hlat_le (Nat.cast_nonneg _) (by positivity))

/-- Simple 1-dimensional `β_s`-net of `[-M, M]`. -/
private lemma exists_shift_net {M β_s : ℝ} (hM : 0 ≤ M) (hβ : 0 < β_s) :
    ∃ 𝒮 : Finset ℝ,
      (∀ x : ℝ, |x| ≤ M → ∃ s' ∈ 𝒮, |x - s'| ≤ β_s) ∧ (𝒮.card : ℝ) ≤ 2 * M / β_s + 5 := by
  classical
  set M_s : ℕ := Nat.ceil (M / β_s) + 1
  let 𝒮 : Finset ℝ := (Finset.Icc (-(M_s : ℤ)) (M_s : ℤ)).image fun k : ℤ ↦ (k : ℝ) * β_s
  refine ⟨𝒮, fun x hx ↦ ?_, ?_⟩
  · let k : ℤ := round (x / β_s); have hk_diff : |x / β_s - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hk_abs : |(k : ℝ)| ≤ (M_s : ℝ) := by
      have htri : |(k : ℝ)| ≤ |x / β_s - (k : ℝ)| + |x / β_s| := by
        simpa [abs_sub_comm] using abs_sub_le (k : ℝ) (x / β_s) 0
      have hdiv : |x / β_s| ≤ M / β_s := by
        rw [abs_div, abs_of_pos hβ]; exact div_le_div_of_nonneg_right hx hβ.le
      have hceil : M / β_s ≤ (Nat.ceil (M / β_s) : ℝ) := Nat.le_ceil _
      have hcast : (M_s : ℝ) = (Nat.ceil (M / β_s) : ℝ) + 1 := by dsimp [M_s]; push_cast; ring
      linarith
    obtain ⟨h1, h2⟩ := abs_le.mp hk_abs
    refine ⟨(k : ℝ) * β_s, Finset.mem_image_of_mem _
      (Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩), ?_⟩
    calc |x - (k : ℝ) * β_s| = |(x / β_s - (k : ℝ)) * β_s| := by congr 1; field_simp [hβ.ne']
      _ = |x / β_s - (k : ℝ)| * β_s := by rw [abs_mul, abs_of_pos hβ]
      _ ≤ β_s := by linarith [mul_le_mul_of_nonneg_right hk_diff hβ.le]
  · have hcard : (𝒮.card : ℝ) ≤ (2 * M_s + 1 : ℕ) := by
      exact_mod_cast Finset.card_image_le.trans_eq (by rw [Int.card_Icc]; omega)
    have hceil_lt : (Nat.ceil (M / β_s) : ℝ) < M / β_s + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcast : ((2 * M_s + 1 : ℕ) : ℝ) = 2 * (Nat.ceil (M / β_s) : ℝ) + 3 := by
      dsimp [M_s]; push_cast; ring
    linarith [show 2 * M / β_s = 2 * (M / β_s) by ring]

/-- Independence of shifted column-inner-product coordinates across distinct columns of an i.i.d.
random matrix. -/
private lemma iIndepFun_shifted_col_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} {μ : Measure ℝ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M μ)
    {r : Fin m → Fin n} (hr : Function.Injective r) (w : Fin n → ℝ) (c : ℝ) :
    iIndepFun (fun i : Fin m ↦ fun ω ↦ (∑ k : Fin n, M ω k (r i) * w k) + c) P := by
  classical
  let S : Fin m → Finset (Fin n × Fin n) := fun i ↦ Finset.univ.image fun k : Fin n ↦ (k, r i)
  have hdisj : Pairwise (Disjoint on S) := fun a b hab ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩; exact hab (hr (Prod.mk.inj h2').2.symm)
  have hblock : iIndepFun (fun i : Fin m ↦ fun ω (p : S i) ↦ M ω p.1.1 p.1.2) P := by
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun F sets hsets ↦ ?_
    induction F using Finset.induction with
    | empty => simp
    | insert j₀ F' hj₀ ih =>
      have hdu : Disjoint (S j₀) (F'.biUnion S) := by
        rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ hdisj fun h ↦ hj₀ (h ▸ hj)
      have hind := hM.indep_entries.indepFun_finset (S j₀) (F'.biUnion S) hdu
        (fun ij ↦ hM.measurable_entry ij.1 ij.2)
      let Φ : ((p : F'.biUnion S) → ℝ) → ((j : F') → (p : S j.1) → ℝ) :=
        fun u j p ↦ u ⟨p.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, p.2⟩⟩
      let E : Set ((j : F') → (p : S j.1) → ℝ) := Set.univ.pi fun j : F' ↦ sets j.1
      have hΦ_meas : Measurable Φ := Measurable.of_eval fun j ↦ Measurable.of_eval fun p ↦
        measurable_pi_apply (⟨p.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, p.2⟩⟩ : F'.biUnion S)
      have hmul := (hind.comp measurable_id hΦ_meas).measure_inter_preimage_eq_mul (sets j₀) E
        (hsets j₀ (Finset.mem_insert_self j₀ F'))
        (MeasurableSet.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2))
      rw [Function.id_comp, show (Φ ∘ fun ω (p : F'.biUnion S) ↦ M ω p.1.1 p.1.2) ⁻¹' E =
          ⋂ j ∈ F', (fun ω (p : S j) ↦ M ω p.1.1 p.1.2) ⁻¹' sets j by ext ω; simp [E, Φ]] at hmul
      rw [Finset.set_biInter_insert, Finset.prod_insert hj₀, hmul,
        ih fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)]
  exact hblock.comp (fun i f ↦ (∑ k : Fin n, f ⟨(k, r i),
      Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ * w k) + c) fun i ↦
    (Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply (⟨(k, r i),
      Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ : S i)).mul measurable_const).add
      measurable_const

/-- Elementary threshold: any `A * n + B` is eventually bounded by `exp(c * n)` (`c > 0`). -/
private lemma exists_linear_le_exp {A B c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * (n : ℝ) + B ≤ Real.exp (c * (n : ℝ)) := by
  refine ⟨max (Nat.ceil (4 * A / c ^ 2) + 1) (Nat.ceil (B / c) + 1), fun n hn ↦ ?_⟩
  have hn1 : 4 * A / c ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) (le_of_max_le_left hn))
  have hn2 : B / c ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) (le_of_max_le_right hn))
  have h1 : A * (n : ℝ) ≤ (c / 2 * (n : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hn1 (sq_pos_of_pos hc).le
    have hsimp : 4 * A / c ^ 2 * c ^ 2 = 4 * A := by field_simp [hc.ne']
    have := mul_le_mul_of_nonneg_right (by linarith : A ≤ c ^ 2 / 4 * (n : ℝ)) (Nat.cast_nonneg n)
    linarith [show (c / 2 * (n : ℝ)) ^ 2 = c ^ 2 / 4 * (n : ℝ) * (n : ℝ) by ring]
  have h2 : B ≤ c * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hn2 hc.le
    have hsimp : B / c * c = B := by field_simp [hc.ne']
    linarith
  have hsq := pow_le_pow_left₀ (by positivity)
    (by linarith [Real.add_one_le_exp (c / 2 * (n : ℝ))] :
      1 + c / 2 * (n : ℝ) ≤ Real.exp (c / 2 * (n : ℝ))) 2
  rw [show Real.exp (c / 2 * (n : ℝ)) ^ 2 = Real.exp (c * (n : ℝ)) by
    rw [sq, ← Real.exp_add]; ring_nf] at hsq
  nlinarith

/-- Deterministic approximation bound for a single net pair `(w, s')` near a kernel vector `v`. -/
private lemma sum_sq_shifted_mulVec_le {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} {m₀ K Δ α D C_R : ℝ} (hK : 0 < K)
    (hCR : C_R = 4 * (Real.sqrt 2 + 1) * K / Δ)
    (hop : Matrix.spectralNorm (M - Matrix.of (fun _ _ ↦ m₀)) ≤ K * Real.sqrt n)
    {v w : EuclideanSpace ℝ (Fin n)} {s' : ℝ}
    (hker : Mᵀ.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1 + 1, by omega⟩) id *ᵥ v.ofLp = 0)
    (hvw : ‖v - w‖ ≤ 4 * Real.sqrt (α * (n : ℝ)) / (Δ * D))
    (hss' : |m₀ * (∑ k : Fin n, v.ofLp k) - s'| ≤ 4 * K * Real.sqrt (α * (n : ℝ)) / (Δ * D)) :
    let r : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
    let A₀ : Matrix (Fin (n - 1)) (Fin n) ℝ := (M - Matrix.of (fun _ _ ↦ m₀))ᵀ.submatrix r id
    ∑ i : Fin (n - 1), ((A₀ *ᵥ w.ofLp) i + s') ^ 2 ≤
      (C_R * Real.sqrt (α * (n : ℝ)) / D) ^ 2 * ((n - 1 : ℕ) : ℝ) := by
  intro r A₀
  have hr_inj : Function.Injective r := fun a b h ↦ Fin.ext (by simp [r, Fin.ext_iff] at h; omega)
  have hA₀_op : Matrix.spectralNorm A₀ ≤ K * Real.sqrt n :=
    (spectralNorm_submatrix_le _ hr_inj Function.injective_id).trans
      ((Matrix.spectralNorm_transpose _).le.trans hop)
  set s_v : ℝ := m₀ * ∑ k : Fin n, v.ofLp k
  have hAv_eq : ∀ i : Fin (n - 1), (A₀ *ᵥ v.ofLp) i + s_v = 0 := fun i ↦ by
    have hki : (Mᵀ.submatrix r id *ᵥ v.ofLp) i = 0 := congrFun hker i; rw [← hki]
    simp only [A₀, s_v, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.of_apply, id_eq]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let z : EuclideanSpace ℝ (Fin (n - 1)) :=
    WithLp.toLp 2 fun i : Fin (n - 1) ↦ (A₀ *ᵥ w.ofLp) i + s'
  have hz_eq : z = WithLp.toLp 2 (A₀ *ᵥ (w - v).ofLp) +
      WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ s' - s_v) := by
    apply WithLp.ofLp_injective 2; ext i
    simp only [z, Pi.add_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
    linarith [hAv_eq i]
  have h1 : ‖WithLp.toLp 2 (A₀ *ᵥ (w - v).ofLp)‖ ≤
      K * Real.sqrt n * (4 * Real.sqrt (α * (n : ℝ)) / (Δ * D)) :=
    (norm_mulVec_le_spectralNorm_mul A₀ (w - v)).trans (by
      rw [norm_sub_rev]; exact mul_le_mul hA₀_op hvw (norm_nonneg _) (by positivity))
  have h2 : ‖WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ s' - s_v)‖ ≤
      Real.sqrt ((n - 1 : ℕ) : ℝ) * (4 * K * Real.sqrt (α * (n : ℝ)) / (Δ * D)) := by
    rw [EuclideanSpace.norm_eq, show ∑ _i : Fin (n - 1), ‖s' - s_v‖ ^ 2 =
        ((n - 1 : ℕ) : ℝ) * |s' - s_v| ^ 2 by
        simp [Finset.sum_const, nsmul_eq_mul, Real.norm_eq_abs],
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (abs_nonneg _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hss' (Real.sqrt_nonneg _)
  have hsn_sub : Real.sqrt n ≤ Real.sqrt 2 * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ 2 * (n - 1)))
  have hnn : 0 ≤ 4 * Real.sqrt (α * (n : ℝ)) / (Δ * D) := le_trans (norm_nonneg _) hvw
  have hnorm_z : ‖z‖ ≤ (C_R * Real.sqrt (α * (n : ℝ)) / D) * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    calc ‖z‖ ≤ ‖WithLp.toLp 2 (A₀ *ᵥ (w - v).ofLp)‖ +
          ‖WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ s' - s_v)‖ := by rw [hz_eq]; exact norm_add_le _ _
      _ ≤ (K * (Real.sqrt 2 * Real.sqrt ((n - 1 : ℕ) : ℝ))) *
            (4 * Real.sqrt (α * (n : ℝ)) / (Δ * D)) +
            Real.sqrt ((n - 1 : ℕ) : ℝ) * (4 * K * Real.sqrt (α * (n : ℝ)) / (Δ * D)) :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsn_sub hK.le) hnn)) h2
      _ = (C_R * Real.sqrt (α * (n : ℝ)) / D) * Real.sqrt ((n - 1 : ℕ) : ℝ) := by rw [hCR]; ring
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hnorm_z 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  simpa [z, Real.norm_eq_abs, sq_abs] using hsq

/-- Single dyadic LCD shell probability bound for the `(n - 1) × n` column-deleted matrix on the
bounded-operator-norm event. -/
private lemma measureReal_single_shell_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s₁ s₂ δ ρ α γ K D c_lcd c_H C_R C_lat C_prob c_min C_poly : ℝ}
    (hne : s₁ ≠ s₂) (hp₁ : 0 < μ.real {s₁}) (hp₂ : 0 < μ.real {s₂})
    (hδ : 0 < δ) (hα : 0 < α) (hγ : 0 < γ) (hK : 0 < K)
    (hcH : c_H = 8 * Real.sqrt (Real.pi / (8 * μ.real {s₁} * μ.real {s₂} * γ ^ 2)) / |s₁ - s₂|)
    (hCR : C_R = 4 * (Real.sqrt 2 + 1) * K / |s₁ - s₂|)
    (hClat : C_lat = Real.sqrt (2 * Real.pi * Real.exp 1) *
      (3 + Real.sqrt 2 / Real.sqrt δ) * |s₁ - s₂|)
    (hCprob : C_prob = 8 * Real.exp 1 * c_H * C_R)
    (hcmin : c_min = Real.sqrt δ / (2 * Real.sqrt 2 * |s₁ - s₂|))
    (hCpoly : C_poly = (3 * |s₁ - s₂| / Real.sqrt α) *
      (|∫ x, x ∂μ| * |s₁ - s₂| / (2 * K * Real.sqrt α) + 5 / c_min) * C_lat)
    {n : ℕ} (hn : 2 ≤ n) {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M μ)
    (hD_min : c_min * Real.sqrt n ≤ D) (hαD : Real.sqrt (α * (n : ℝ)) ≤ |s₁ - s₂| * D)
    (hc_lcd_le : c_lcd ≤ 8 * μ.real {s₁} * μ.real {s₂} * α / 2)
    (hD_hi : D ≤ Real.exp (c_lcd * (n : ℝ)))
    (hn_R : 1 ≤ C_R * Real.sqrt (α * (n : ℝ)))
    (hn_tail : (16 / c_H) * Real.exp (-(8 * μ.real {s₁} * μ.real {s₂} * α / 2) * (n : ℝ)) ≤ 1) :
    P.real {ω | Matrix.spectralNorm (M ω - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ)) ≤ K * Real.sqrt n ∧
        ∃ v ∈ incompressibleVectors n δ ρ,
          D ≤ leastCommonDenom α γ (|s₁ - s₂| • v.ofLp) ∧
          leastCommonDenom α γ (|s₁ - s₂| • v.ofLp) < 2 * D ∧
          (M ω)ᵀ.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1 + 1, by omega⟩) id *ᵥ v.ofLp = 0} ≤
      C_poly * D ^ 3 * (C_lat * C_prob * Real.sqrt α) ^ (n - 1) := by
  classical
  set Δ : ℝ := |s₁ - s₂|; set η : ℝ := 8 * μ.real {s₁} * μ.real {s₂}; set m₀ : ℝ := ∫ x, x ∂μ
  let r : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
  let M₀ : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ M ω - Matrix.of (fun _ _ ↦ m₀)
  let A₀ : Ω → Matrix (Fin (n - 1)) (Fin n) ℝ := fun ω ↦ (M₀ ω)ᵀ.submatrix r id
  have hn1 : 1 ≤ n := (by omega); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsn_ge1 : (1 : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt zero_le_one hn_pos.le).mpr (by exact_mod_cast hn1)
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne); have hη_pos : 0 < η := by positivity
  have hcH_pos : 0 < c_H := by rw [hcH]; positivity
  have hCR_pos : 0 < C_R := by rw [hCR]; positivity
  have hClat_pos : 0 < C_lat := by rw [hClat]; positivity
  have hCprob_pos : 0 < C_prob := by rw [hCprob]; positivity
  have hcmin_pos : 0 < c_min := by rw [hcmin]; positivity
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_min
  have hr_inj : Function.Injective r := fun a b h ↦ Fin.ext (by simp [r, Fin.ext_iff] at h; omega)
  obtain ⟨𝒩', h𝒩'_mem, h𝒩'_cov, h𝒩'_card⟩ :=
    exists_shell_net_lcd hn1 hδ hα hγ hΔ_pos hClat (by rwa [← hcmin]) hαD
  set β_s : ℝ := 4 * K * Real.sqrt (α * (n : ℝ)) / (Δ * D)
  obtain ⟨𝒮, h𝒮_cov, h𝒮_card⟩ :=
    exists_shift_net (M := |m₀| * Real.sqrt n) (by positivity) (by positivity : 0 < β_s)
  set R : ℝ := C_R * Real.sqrt (α * (n : ℝ)) / D; have hR_pos : 0 < R := by positivity
  have hsub : {ω | Matrix.spectralNorm (M₀ ω) ≤ K * Real.sqrt n ∧ ∃ v ∈ incompressibleVectors n δ ρ,
        D ≤ leastCommonDenom α γ (Δ • v.ofLp) ∧ leastCommonDenom α γ (Δ • v.ofLp) < 2 * D ∧
        (M ω)ᵀ.submatrix r id *ᵥ v.ofLp = 0} ⊆
      ⋃ ws ∈ 𝒩' ×ˢ 𝒮, {ω | ∑ i : Fin (n - 1), ((A₀ ω *ᵥ ws.1.ofLp) i + ws.2) ^ 2 ≤
        R ^ 2 * ((n - 1 : ℕ) : ℝ)} := by
    intro ω ⟨hop, v, hv_inc, hv_lo, hv_hi, hker⟩
    have hv_norm : ‖v‖ = 1 := norm_eq_one_of_mem_incompressibleVectors hv_inc
    obtain ⟨w, hw_mem, hvw⟩ := h𝒩'_cov v hv_inc hv_lo hv_hi
    obtain ⟨s', hs'_mem, hss'⟩ := h𝒮_cov (m₀ * ∑ k : Fin n, v.ofLp k) (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by simpa [hv_norm] using abs_sum_le_sqrt_mul_norm v) (abs_nonneg m₀))
    exact Set.mem_iUnion₂.mpr ⟨(w, s'), Finset.mem_product.mpr ⟨hw_mem, hs'_mem⟩,
      sum_sq_shifted_mulVec_le hn hK hCR hop hker hvw hss'⟩
  have hsingle : ∀ ws ∈ 𝒩' ×ˢ 𝒮,
      P.real {ω | ∑ i : Fin (n - 1), ((A₀ ω *ᵥ ws.1.ofLp) i + ws.2) ^ 2 ≤
        R ^ 2 * ((n - 1 : ℕ) : ℝ)} ≤ (C_prob * Real.sqrt α * Real.sqrt n / D) ^ (n - 1) := by
    intro ws hws
    obtain ⟨hw_inc, hw_lo, _⟩ := h𝒩'_mem ws.1 (Finset.mem_product.mp hws).1
    have hw_norm : ‖ws.1‖ = 1 := norm_eq_one_of_mem_incompressibleVectors hw_inc
    set shift : ℝ := ws.2 - m₀ * ∑ k : Fin n, ws.1.ofLp k
    let Z : Fin (n - 1) → Ω → ℝ := fun i ω ↦ (A₀ ω *ᵥ ws.1.ofLp) i + ws.2
    have hZ_eq : ∀ i ω, Z i ω = (∑ k : Fin n, M ω k (r i) * ws.1.ofLp k) + shift := fun i ω ↦ by
      calc Z i ω = (∑ k : Fin n, (M ω k (r i) - m₀) * ws.1.ofLp k) + ws.2 := by
            simp only [Z, A₀, M₀, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
              Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply, id_eq]
        _ = (∑ k : Fin n, (M ω k (r i) * ws.1.ofLp k - m₀ * ws.1.ofLp k)) + ws.2 := by
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ k : Fin n, M ω k (r i) * ws.1.ofLp k) + shift := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp [shift]; ring
    have hZ_indep : iIndepFun Z P := by
      have h := iIndepFun_shifted_col_sum hM hr_inj ws.1.ofLp shift
      rwa [show (fun i : Fin (n - 1) ↦ fun ω ↦ (∑ k : Fin n, M ω k (r i) * ws.1.ofLp k) + shift) =
        Z from funext fun i ↦ funext fun ω ↦ (hZ_eq i ω).symm] at h
    have hZ_meas : ∀ i : Fin (n - 1), Measurable (Z i) := fun i ↦ by
      rw [show Z i = fun ω ↦ (∑ k : Fin n, M ω k (r i) * ws.1.ofLp k) + shift from
        funext fun ω ↦ hZ_eq i ω]
      exact (Finset.measurable_sum Finset.univ fun k _ ↦
        (hM.measurable_entry k (r i)).mul measurable_const).add measurable_const
    set r₀ : ℝ := max D⁻¹ ((16 / c_H) * Real.exp (-η * α * (n : ℝ)))
    have hsmall : ∀ i : Fin (n - 1), ∀ t ≥ r₀, P.real {ω | |Z i ω| ≤ t} ≤ (2 * c_H) * t := by
      intro i t ht; have ht_ge_Dinv : D⁻¹ ≤ t := (le_max_left _ _).trans ht
      rw [show {ω | |Z i ω| ≤ t} =
          {ω | |(∑ k : Fin n, M ω k (r i) * ws.1.ofLp k) - (-shift)| ≤ t} by
        ext ω; simp only [Set.mem_ofPred_eq, hZ_eq i ω, sub_neg_eq_add]]
      have hlevy := measureReal_abs_sub_le_levyConc
        (fun ω ↦ ∑ k : Fin n, M ω k (r i) * ws.1.ofLp k) P t (-shift)
      have hhal := levyConc_sum_iid_le_of_leastCommonDenom_smul (hM.col (r i)) hne hp₁ hp₂
        hα hγ (by simpa using hw_norm) (lt_of_lt_of_le hD_pos hw_lo)
        (lt_of_lt_of_le (inv_pos.mpr hD_pos) ht_ge_Dinv)
      have hmax_eq : max t (leastCommonDenom α γ (Δ • ws.1.ofLp))⁻¹ = t :=
        max_eq_left ((inv_anti₀ hD_pos hw_lo).trans ht_ge_Dinv)
      have hhal' : levyConc (fun ω ↦ ∑ k : Fin n, M ω k (r i) * ws.1.ofLp k) P t ≤
          c_H * t + 16 * Real.exp (-η * α * (n : ℝ)) := by simpa [hcH, η, Δ, hmax_eq] using hhal
      have hexp_le : 16 * Real.exp (-η * α * (n : ℝ)) ≤ c_H * t := by
        have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht) hcH_pos.le
        have hsimp : c_H * ((16 / c_H) * Real.exp (-η * α * (n : ℝ))) =
            16 * Real.exp (-η * α * (n : ℝ)) := by field_simp [hcH_pos.ne']
        linarith
      linarith
    have hr₀_le_R : r₀ ≤ R := max_le
      ((inv_le_iff_one_le_mul₀ hD_pos).mpr
        (by dsimp [R]; rw [div_mul_cancel₀ _ hD_pos.ne']; exact hn_R))
      ((le_div_iff₀ hD_pos).mpr <| by
        have hDexp : D * Real.exp (-η * α * (n : ℝ)) ≤ Real.exp (-(η * α / 2) * (n : ℝ)) :=
          (mul_le_mul_of_nonneg_right hD_hi (Real.exp_pos _).le).trans
            (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith))
        calc (16 / c_H) * Real.exp (-η * α * (n : ℝ)) * D
            = (16 / c_H) * (D * Real.exp (-η * α * (n : ℝ))) := by ring
          _ ≤ (16 / c_H) * Real.exp (-(η * α / 2) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hDexp (by positivity)
          _ ≤ C_R * Real.sqrt (α * (n : ℝ)) := hn_tail.trans hn_R)
    refine (measureReal_sum_sq_le_of_levyConc hZ_indep hZ_meas (by positivity : 0 < 2 * c_H)
      (le_trans (inv_nonneg.mpr hD_pos.le) (le_max_left _ _)) hsmall hR_pos hr₀_le_R).trans_eq ?_
    congr 1; dsimp [R]; rw [Real.sqrt_mul hα.le, hCprob]; ring
  have hunion : P.real {ω | Matrix.spectralNorm (M₀ ω) ≤ K * Real.sqrt n ∧
      ∃ v ∈ incompressibleVectors n δ ρ,
        D ≤ leastCommonDenom α γ (Δ • v.ofLp) ∧ leastCommonDenom α γ (Δ • v.ofLp) < 2 * D ∧
        (M ω)ᵀ.submatrix r id *ᵥ v.ofLp = 0} ≤
      ((𝒩'.card : ℝ) * (𝒮.card : ℝ)) * (C_prob * Real.sqrt α * Real.sqrt n / D) ^ (n - 1) :=
    ((measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)).trans
      ((Finset.sum_le_sum hsingle).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]))
  have h𝒩'_le2 : (𝒩'.card : ℝ) ≤ (3 * Δ / Real.sqrt α) * D * (C_lat * D / Real.sqrt n) ^ n := by
    refine h𝒩'_card.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Real.sqrt_mul hα.le]
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * Δ * D) (Real.sqrt_pos.mpr hα)
      (le_mul_of_one_le_right (Real.sqrt_nonneg α) hsn_ge1)
    linarith [show (3 * Δ / Real.sqrt α) * D = 3 * Δ * D / Real.sqrt α by ring]
  have h𝒮_le2 : (𝒮.card : ℝ) ≤ (|m₀| * Δ / (2 * K * Real.sqrt α) + 5 / c_min) * D := by
    refine h𝒮_card.trans ?_
    have hterm1 : 2 * (|m₀| * Real.sqrt n) / β_s = (|m₀| * Δ / (2 * K * Real.sqrt α)) * D := by
      dsimp [β_s]; rw [Real.sqrt_mul hα.le]
      field_simp [hK.ne', hΔ_pos.ne', hD_pos.ne', (Real.sqrt_pos.mpr hα).ne', hsn_pos.ne']; ring
    have h5 : (5 : ℝ) ≤ (5 / c_min) * D := by
      have := mul_le_mul_of_nonneg_left
        (le_trans (le_mul_of_one_le_right hcmin_pos.le hsn_ge1) hD_min) (by positivity : 0 ≤
          5 / c_min)
      have hsimp : 5 / c_min * c_min = 5 := by field_simp [hcmin_pos.ne']
      linarith
    linarith
  have hpow_cancel : (C_lat * D / Real.sqrt n) ^ n *
      (C_prob * Real.sqrt α * Real.sqrt n / D) ^ (n - 1) =
      (C_lat * D / Real.sqrt n) * (C_lat * C_prob * Real.sqrt α) ^ (n - 1) := by
    have hsplit : ∀ x : ℝ, x ^ n = x * x ^ (n - 1) := fun x ↦ by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [hsplit (C_lat * D / Real.sqrt n), mul_assoc, ← mul_pow]
    congr 2; field_simp [hsn_pos.ne', hD_pos.ne']
  calc P.real _
      ≤ ((𝒩'.card : ℝ) * (𝒮.card : ℝ)) * (C_prob * Real.sqrt α * Real.sqrt n / D) ^ (n - 1) :=
        hunion
    _ ≤ (((3 * Δ / Real.sqrt α) * D * (C_lat * D / Real.sqrt n) ^ n) *
          ((|m₀| * Δ / (2 * K * Real.sqrt α) + 5 / c_min) * D)) *
          (C_prob * Real.sqrt α * Real.sqrt n / D) ^ (n - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h𝒩'_le2 h𝒮_le2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = ((3 * Δ / Real.sqrt α) * (|m₀| * Δ / (2 * K * Real.sqrt α) + 5 / c_min) * D ^ 2) *
          ((C_lat * D / Real.sqrt n) * (C_lat * C_prob * Real.sqrt α) ^ (n - 1)) := by
        rw [← hpow_cancel]; ring
    _ ≤ ((3 * Δ / Real.sqrt α) * (|m₀| * Δ / (2 * K * Real.sqrt α) + 5 / c_min) * D ^ 2) *
          ((C_lat * D) * (C_lat * C_prob * Real.sqrt α) ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_self (by positivity) hsn_ge1) (by positivity)) (by positivity)
    _ = C_poly * D ^ 3 * (C_lat * C_prob * Real.sqrt α) ^ (n - 1) := by rw [hCpoly]; ring

/-- Dyadic shell union bound for incompressible small-LCD kernel vectors on the
bounded-operator-norm event. -/
private lemma measureReal_dyadic_lcd_shells_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s₁ s₂ δ ρ α γ K c_lcd c_H C_R C_lat C_prob c_min C_poly : ℝ}
    (hne : s₁ ≠ s₂) (hp₁ : 0 < μ.real {s₁}) (hp₂ : 0 < μ.real {s₂})
    (hδ : 0 < δ) (hρ : 0 < ρ) (hα : 0 < α) (hγ : 0 < γ) (hγρ : γ ≤ ρ) (hK : 0 < K)
    (hcH : c_H = 8 * Real.sqrt (Real.pi / (8 * μ.real {s₁} * μ.real {s₂} * γ ^ 2)) / |s₁ - s₂|)
    (hCR : C_R = 4 * (Real.sqrt 2 + 1) * K / |s₁ - s₂|)
    (hClat : C_lat = Real.sqrt (2 * Real.pi * Real.exp 1) *
      (3 + Real.sqrt 2 / Real.sqrt δ) * |s₁ - s₂|)
    (hCprob : C_prob = 8 * Real.exp 1 * c_H * C_R)
    (hcmin : c_min = Real.sqrt δ / (2 * Real.sqrt 2 * |s₁ - s₂|))
    (hCpoly : C_poly = (3 * |s₁ - s₂| / Real.sqrt α) *
      (|∫ x, x ∂μ| * |s₁ - s₂| / (2 * K * Real.sqrt α) + 5 / c_min) * C_lat)
    (hα_le_δ : α ≤ δ / 8) (hα_prod : C_lat * C_prob * Real.sqrt α ≤ 1 / 4)
    (hc_lcd_η : c_lcd ≤ 8 * μ.real {s₁} * μ.real {s₂} * α / 2)
    (hc_lcd_log : c_lcd ≤ Real.log 2 / 4)
    {n : ℕ} (hn : 2 ≤ n) {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M μ)
    (hn_R : 1 ≤ C_R * Real.sqrt (α * (n : ℝ)))
    (hn_tail : (16 / c_H) * Real.exp (-(8 * μ.real {s₁} * μ.real {s₂} * α / 2) * (n : ℝ)) ≤ 1)
    (hn_sh : 4 * C_poly * ((c_lcd / Real.log 2) * (n : ℝ) +
      |Real.log c_min| / Real.log 2 + 1) ≤ Real.exp ((3 / 4) * Real.log 2 * (n : ℝ))) :
    P.real {ω | Matrix.spectralNorm (M ω - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ)) ≤ K * Real.sqrt n ∧
        ∃ u ∈ incompressibleVectors n δ ρ,
          leastCommonDenom α γ (|s₁ - s₂| • u.ofLp) ≤ Real.exp (c_lcd * (n : ℝ)) ∧
          (M ω)ᵀ.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1 + 1, by omega⟩) id *ᵥ u.ofLp = 0} ≤
      Real.exp (-(Real.log 2 / 2) * (n : ℝ)) := by
  classical
  set Δ : ℝ := |s₁ - s₂|; let r : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
  let M₀ : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ M ω - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ)
  have hn1 : 1 ≤ n := (by omega); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsn_ge1 : (1 : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt zero_le_one hn_pos.le).mpr (by exact_mod_cast hn1)
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcH_pos : 0 < c_H := by rw [hcH]; positivity
  have hCR_pos : 0 < C_R := by rw [hCR]; positivity
  have hClat_pos : 0 < C_lat := by rw [hClat]; positivity
  have hCprob_pos : 0 < C_prob := by rw [hCprob]; positivity
  have hcmin_pos : 0 < c_min := by rw [hcmin]; positivity
  have hCpoly_pos : 0 < C_poly := by rw [hCpoly]; positivity
  set D_min : ℝ := c_min * Real.sqrt n; have hDmin_pos : 0 < D_min := by positivity
  by_cases hcmp : Real.exp (c_lcd * (n : ℝ)) < D_min
  · rw [show {ω | Matrix.spectralNorm (M₀ ω) ≤ K * Real.sqrt n ∧ ∃ u ∈ incompressibleVectors n δ ρ,
        leastCommonDenom α γ (Δ • u.ofLp) ≤ Real.exp (c_lcd * (n : ℝ)) ∧
        (M ω)ᵀ.submatrix r id *ᵥ u.ofLp = 0} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ ⟨u, hu_inc, hu_le, _⟩
      have hge := leastCommonDenom_incompressible_ge hn1 hδ hρ hα hγ hγρ hΔ_pos hu_inc
      rw [← hcmin] at hge; linarith, measureReal_empty]
    exact (Real.exp_pos _).le
  · push Not at hcmp
    have hratio_ge1 : 1 ≤ Real.exp (c_lcd * (n : ℝ)) / D_min := (one_le_div hDmin_pos).mpr hcmp
    set L : ℕ := Nat.floor (Real.log (Real.exp (c_lcd * (n : ℝ)) / D_min) / Real.log 2) + 1
    let D_k : Fin L → ℝ := fun k ↦ (2 : ℝ) ^ k.1 * D_min
    let E_k : Fin L → Set Ω := fun k ↦ {ω | Matrix.spectralNorm (M₀ ω) ≤ K * Real.sqrt n ∧
      ∃ u ∈ incompressibleVectors n δ ρ, D_k k ≤ leastCommonDenom α γ (Δ • u.ofLp) ∧
        leastCommonDenom α γ (Δ • u.ofLp) < 2 * D_k k ∧ (M ω)ᵀ.submatrix r id *ᵥ u.ofLp = 0}
    have hsub_dyadic : {ω | Matrix.spectralNorm (M₀ ω) ≤ K * Real.sqrt n ∧
        ∃ u ∈ incompressibleVectors n δ ρ,
          leastCommonDenom α γ (Δ • u.ofLp) ≤ Real.exp (c_lcd * (n : ℝ)) ∧
          (M ω)ᵀ.submatrix r id *ᵥ u.ofLp = 0} ⊆ ⋃ k ∈ (Finset.univ : Finset (Fin L)), E_k k := by
      intro ω ⟨hop, u, hu_inc, hu_le, hker⟩; set D_u : ℝ := leastCommonDenom α γ (Δ • u.ofLp)
      have hDu_ge : D_min ≤ D_u := by
        have h := leastCommonDenom_incompressible_ge hn1 hδ hρ hα hγ hγρ hΔ_pos hu_inc
        rwa [← hcmin] at h
      have hDu_div_ge1 : 1 ≤ D_u / D_min := (one_le_div hDmin_pos).mpr hDu_ge
      let k_nat : ℕ := Nat.floor (Real.log (D_u / D_min) / Real.log 2)
      have hk_lt : k_nat < L := by
        have hfl_le := Nat.floor_mono (div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hu_le hDmin_pos.le))
          hlog2_pos.le)
        omega
      refine Set.mem_iUnion₂.mpr ⟨⟨k_nat, hk_lt⟩, Finset.mem_univ _, hop, u, hu_inc, ?_, ?_, hker⟩
      · have h2 := (le_div_iff₀ hlog2_pos).mp
          (Nat.floor_le (div_nonneg (Real.log_nonneg hDu_div_ge1) hlog2_pos.le))
        exact (le_div_iff₀ hDmin_pos).mp <| by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k_nat), Real.log_pow]
          exact (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log (by positivity))
      · have h2 := (div_lt_iff₀ hlog2_pos).mp
          (Nat.lt_floor_add_one (Real.log (D_u / D_min) / Real.log 2))
        have h4 : D_u < (2 : ℝ) ^ (k_nat + 1) * D_min := (div_lt_iff₀ hDmin_pos).mp <| by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < D_u / D_min),
            ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k_nat + 1)),
            Real.log_pow, Nat.cast_add, Nat.cast_one]
          exact Real.exp_lt_exp.mpr h2
        have h5 : (2 : ℝ) ^ (k_nat + 1) * D_min = 2 * D_k ⟨k_nat, hk_lt⟩ := by
          dsimp [D_k]; rw [pow_succ]; ring
        linarith
    have hshell_bd : ∀ k : Fin L,
        P.real (E_k k) ≤ 4 * C_poly * Real.exp (-(5 / 4) * Real.log 2 * (n : ℝ)) := fun k ↦ by
      have hDk_ge : D_min ≤ D_k k := le_mul_of_one_le_left hDmin_pos.le (one_le_pow₀ one_le_two)
      have hDk_le : D_k k ≤ Real.exp (c_lcd * (n : ℝ)) := by
        have hk_le : (k.1 : ℝ) ≤ Real.log (Real.exp (c_lcd * (n : ℝ)) / D_min) / Real.log 2 :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans
            (Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le))
        exact (le_div_iff₀ hDmin_pos).mp <| by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k.1), Real.log_pow]
          exact (Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hk_le)).trans_eq
            (Real.exp_log (by positivity))
      have hαDk : Real.sqrt (α * (n : ℝ)) ≤ Δ * D_k k := by
        have h1 : Real.sqrt α ≤ Real.sqrt δ / (2 * Real.sqrt 2) :=
          (Real.sqrt_le_sqrt hα_le_δ).trans_eq (by
            rw [Real.sqrt_div hδ.le, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
              Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two])
        have h2 : Real.sqrt (α * (n : ℝ)) ≤ Δ * D_min := by
          rw [Real.sqrt_mul hα.le]
          exact (mul_le_mul_of_nonneg_right h1 hsn_pos.le).trans_eq
            (by dsimp [D_min]; rw [hcmin]; field_simp [hΔ_pos.ne'])
        exact h2.trans (mul_le_mul_of_nonneg_left hDk_ge hΔ_pos.le)
      have hstep := measureReal_single_shell_le (ρ := ρ) hne hp₁ hp₂ hδ hα hγ hK hcH hCR hClat
        hCprob hcmin hCpoly hn hM hDk_ge hαDk hc_lcd_η hDk_le hn_R hn_tail
      have hpow_le : (C_lat * C_prob * Real.sqrt α) ^ (n - 1) ≤
          4 * Real.exp (-(2 * Real.log 2) * (n : ℝ)) := by
        have h1 := pow_le_pow_left₀ (by positivity) hα_prod (n - 1)
        have h2 : (1 / 4 : ℝ) ^ (n - 1) = 4 * (1 / 4 : ℝ) ^ n := by
          conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          ring
        have h3 : (1 / 4 : ℝ) ^ n = Real.exp (-(2 * Real.log 2) * (n : ℝ)) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ n), Real.log_pow,
            one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast; ring_nf
        linarith
      have hD3 : (D_k k) ^ 3 ≤ Real.exp (3 * c_lcd * (n : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) hDk_le 3).trans_eq
          (by rw [← Real.exp_nat_mul]; push_cast; ring_nf)
      refine hstep.trans ?_
      calc C_poly * (D_k k) ^ 3 * (C_lat * C_prob * Real.sqrt α) ^ (n - 1)
          ≤ C_poly * Real.exp (3 * c_lcd * (n : ℝ)) *
              (4 * Real.exp (-(2 * Real.log 2) * (n : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD3 hCpoly_pos.le) hpow_le
              (by positivity) (by positivity)
        _ = 4 * C_poly * Real.exp ((3 * c_lcd - 2 * Real.log 2) * (n : ℝ)) := by
            rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add]; ring_nf
        _ ≤ 4 * C_poly * Real.exp (-(5 / 4) * Real.log 2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    have hL_le : (L : ℝ) ≤ (c_lcd / Real.log 2) * (n : ℝ) + |Real.log c_min| / Real.log 2 + 1 := by
      have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le)
      have hlog_bd : Real.log (Real.exp (c_lcd * (n : ℝ)) / D_min) ≤
          c_lcd * (n : ℝ) + |Real.log c_min| := by
        rw [Real.log_div (Real.exp_pos _).ne' hDmin_pos.ne', Real.log_exp]
        have hlog_Dmin := Real.log_le_log hcmin_pos (le_mul_of_one_le_right hcmin_pos.le hsn_ge1)
        linarith [neg_le_abs (Real.log c_min)]
      have hdiv_bd := div_le_div_of_nonneg_right hlog_bd hlog2_pos.le
      have hcast : (L : ℝ) =
          (Nat.floor (Real.log (Real.exp (c_lcd * (n : ℝ)) / D_min) / Real.log 2) : ℝ) + 1 := by
        dsimp [L]; push_cast; ring
      linarith [show (c_lcd * (n : ℝ) + |Real.log c_min|) / Real.log 2 =
        (c_lcd / Real.log 2) * (n : ℝ) + |Real.log c_min| / Real.log 2 by ring]
    have hL_exp : (L : ℝ) * (4 * C_poly) ≤ Real.exp ((3 / 4) * Real.log 2 * (n : ℝ)) :=
      (mul_le_mul_of_nonneg_right hL_le (by positivity)).trans
        ((show _ = 4 * C_poly * ((c_lcd / Real.log 2) * (n : ℝ) +
          |Real.log c_min| / Real.log 2 + 1) by ring).le.trans hn_sh)
    calc P.real _
        ≤ ∑ k : Fin L, P.real (E_k k) :=
          (measureReal_mono hsub_dyadic (measure_ne_top P _)).trans
            (measureReal_biUnion_finset_le Finset.univ E_k)
      _ ≤ (L : ℝ) * (4 * C_poly) * Real.exp (-(5 / 4) * Real.log 2 * (n : ℝ)) :=
          (Finset.sum_le_sum fun k _ ↦ hshell_bd k).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      _ ≤ Real.exp (-(Real.log 2 / 2) * (n : ℝ)) :=
          (mul_le_mul_of_nonneg_right hL_exp (Real.exp_pos _).le).trans_eq
            (by rw [← Real.exp_add]; ring_nf)

/-- **Structured normal-vector exponential tail**: for every finitely supported probability measure
`μ` on `ℝ` with `maxPointMass μ < 1`, there exist two distinct atoms `s₁, s₂ ∈ S` of positive
mass, structural parameters `δ, ρ ∈ (0, 1/2]`, `α > 0`, `γ ∈ (0, ρ]`, `c_lcd > 0`, `c_small > 0`,
and a threshold `N₁ ≥ 3` such that for all `n ≥ N₁` and every i.i.d. `n × n` matrix `M` with entry
law `μ`, the probability that the `n - 1` columns `j ≠ 0` admit a unit orthogonal vector `u` that
is either `(δ, ρ)`-compressible or satisfies `leastCommonDenom α γ (|s₁ - s₂| • u.ofLp) ≤
exp(c_lcd * n)` is at most `exp(-c_small * n)`. -/
theorem exists_deleteCol_structured_kernel_exp_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ (s₁ s₂ : ℝ) (δ ρ α γ c_lcd c_small : ℝ) (N₁ : ℕ),
      s₁ ∈ S ∧ s₂ ∈ S ∧ s₁ ≠ s₂ ∧ 0 < μ.real {s₁} ∧ 0 < μ.real {s₂} ∧
      0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      0 < α ∧ 0 < γ ∧ γ ≤ ρ ∧ 0 < c_lcd ∧ 0 < c_small ∧ 3 ≤ N₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, N₁ ≤ n → ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
        P.real {ω | ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
            (∀ j : Fin n, j.1 ≠ 0 → ⟪u, WithLp.toLp 2 fun k ↦ M ω k j⟫_ℝ = 0) ∧
            (u ∈ compressibleVectors n δ ρ ∨
              leastCommonDenom α γ (|s₁ - s₂| • u.ofLp) ≤ Real.exp (c_lcd * (n : ℝ)))} ≤
          Real.exp (-c_small * (n : ℝ)) := by
  classical
  obtain ⟨s₁, s₂, hs₁S, hs₂S, hne, hp₁, hp₂⟩ :=
    exists_two_distinct_atoms_of_maxPointMass_lt_one μ hμ_lt hsupp
  obtain ⟨K, hK_pos, c_op, hc_op, hop_tail⟩ := exists_centered_opNorm_exp_tail μ hsupp
  obtain ⟨δ, ρ, c₀_comp, c₁_comp, hδ0, hδ1, hρ0, hρ1, _, hc₁_comp, hcomp_tail⟩ :=
    exists_submatrix_compressible_invertibility_exp_tail μ hμ_lt hsupp
  set Δ : ℝ := |s₁ - s₂|; have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  set η : ℝ := 8 * μ.real {s₁} * μ.real {s₂}; have hη_pos : 0 < η := by positivity
  set γ : ℝ := min (ρ / 2) (1 / 2)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by norm_num)
  have hγ_le_ρ : γ ≤ ρ := (min_le_left _ _).trans (by linarith)
  set m₀ : ℝ := ∫ x, x ∂μ; set c_H : ℝ := 8 * Real.sqrt (Real.pi / (η * γ ^ 2)) / Δ
  set C_R : ℝ := 4 * (Real.sqrt 2 + 1) * K / Δ
  set C_lat : ℝ := Real.sqrt (2 * Real.pi * Real.exp 1) * (3 + Real.sqrt 2 / Real.sqrt δ) * Δ
  set C_prob : ℝ := 8 * Real.exp 1 * c_H * C_R; set c_min : ℝ := Real.sqrt δ / (2 * Real.sqrt 2 * Δ)
  have hcH_pos : 0 < c_H := (by positivity); have hCR_pos : 0 < C_R := by positivity
  have hClat_pos : 0 < C_lat := (by positivity); have hCprob_pos : 0 < C_prob := by positivity
  set α : ℝ := min (δ / 8) (1 / (4 * C_lat * C_prob) ^ 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_prod : C_lat * C_prob * Real.sqrt α ≤ 1 / 4 := by
    have h1 : α ≤ (1 / (4 * C_lat * C_prob)) ^ 2 := by
      have := min_le_right (δ / 8) (1 / (4 * C_lat * C_prob) ^ 2); rwa [one_div_pow]
    have h2 := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C_lat * C_prob)).trans_eq
      (by field_simp [hClat_pos.ne', hCprob_pos.ne'])
  set c_lcd : ℝ := min (η * α / 2) (Real.log 2 / 4)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_lcd_pos : 0 < c_lcd := lt_min (by positivity) (by positivity)
  set C_poly : ℝ := (3 * Δ / Real.sqrt α) * (|m₀| * Δ / (2 * K * Real.sqrt α) + 5 / c_min) * C_lat
  obtain ⟨N_sh, hN_sh⟩ := exists_linear_le_exp (A := 4 * C_poly * (c_lcd / Real.log 2))
    (B := 4 * C_poly * (|Real.log c_min| / Real.log 2 + 1)) (c := (3 / 4) * Real.log 2)
    (by positivity)
  set N_R : ℕ := Nat.ceil (1 / (C_R ^ 2 * α)) + 1
  obtain ⟨N_tail, hN_tail⟩ := exists_linear_le_exp (A := 0) (B := 16 / c_H) (c := η * α / 2)
    (by positivity)
  set c_raw : ℝ := min c₁_comp (min c_op (Real.log 2 / 2))
  have hc_raw_pos : 0 < c_raw := lt_min hc₁_comp (lt_min hc_op (by positivity))
  set c_small : ℝ := c_raw / 2; have hc_small_pos : 0 < c_small := by positivity
  obtain ⟨N_fin, hN_fin⟩ := exists_linear_le_exp (A := 0) (B := 7) (c := c_small) hc_small_pos
  set N₁ : ℕ := max 3 (max N_sh (max N_R (max N_tail N_fin)))
  refine ⟨s₁, s₂, δ, ρ, α, γ, c_lcd, c_small, N₁, hs₁S, hs₂S, hne, hp₁, hp₂, hδ0, hδ1, hρ0, hρ1,
    hα_pos, hγ_pos, hγ_le_ρ, hc_lcd_pos, hc_small_pos, le_max_left _ _, ?_⟩
  intro Ω _ P _ n hn M hM
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := (by omega); have hn1 : 1 ≤ n := by omega
  let r : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
  have hr_inj : Function.Injective r := fun a b h ↦ Fin.ext (by simp [r, Fin.ext_iff] at h; omega)
  let M₀ : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ M ω - Matrix.of (fun _ _ ↦ m₀)
  let E_comp : Set Ω := {ω | ∃ v ∈ compressibleVectors n δ ρ,
    ‖WithLp.toLp 2 ((M ω)ᵀ.submatrix r id *ᵥ v.ofLp)‖ ≤ c₀_comp * Real.sqrt n}
  let E_op : Set Ω := {ω | K * Real.sqrt n < Matrix.spectralNorm (M₀ ω)}
  let E_lcd : Set Ω := {ω | Matrix.spectralNorm (M₀ ω) ≤ K * Real.sqrt n ∧
    ∃ u ∈ incompressibleVectors n δ ρ, leastCommonDenom α γ (Δ • u.ofLp) ≤
      Real.exp (c_lcd * (n : ℝ)) ∧
      (M ω)ᵀ.submatrix r id *ᵥ u.ofLp = 0}
  have hsub_top : {ω | ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
      (∀ j : Fin n, j.1 ≠ 0 → ⟪u, WithLp.toLp 2 fun k ↦ M ω k j⟫_ℝ = 0) ∧
      (u ∈ compressibleVectors n δ ρ ∨
        leastCommonDenom α γ (Δ • u.ofLp) ≤ Real.exp (c_lcd * (n : ℝ)))} ⊆
      E_comp ∪ (E_op ∪ E_lcd) := by
    intro ω ⟨u, hu_norm, horth, hstruct⟩
    have hker : (M ω)ᵀ.submatrix r id *ᵥ u.ofLp = 0 := by
      ext i; have h0 := horth (r i) (by simp [r])
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply,
        id_eq, Pi.zero_apply]
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h0
    by_cases hcomp : u ∈ compressibleVectors n δ ρ
    · exact Or.inl ⟨u, hcomp, by rw [hker]; simp only [WithLp.toLp_zero, norm_zero]; positivity⟩
    · right; by_cases hop : K * Real.sqrt n < Matrix.spectralNorm (M₀ ω)
      · exact Or.inl hop
      · exact Or.inr ⟨not_lt.mp hop, u, mem_incompressibleVectors_iff.mpr ⟨hu_norm, hcomp⟩,
          hstruct.resolve_left hcomp, hker⟩
  have hP_comp : P.real E_comp ≤ 4 * Real.exp (-c₁_comp * (n : ℝ)) :=
    hcomp_tail hn2 (by omega : n ≤ 4 * ((n - 1) / 2)) hr_inj (IsIIDMatrix.transpose hM)
  have hP_op : P.real E_op ≤ 2 * Real.exp (-c_op * (n : ℝ)) := hop_tail hn1 hM
  have hn_R : 1 ≤ C_R * Real.sqrt (α * (n : ℝ)) := by
    have hNR : N_R ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hn)
    have h1 : 1 / (C_R ^ 2 * α) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hNR)
    have h2 : 1 ≤ C_R ^ 2 * (α * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C_R ^ 2 * α)
      have hsimp : C_R ^ 2 * α * (1 / (C_R ^ 2 * α)) = 1 := by field_simp [hCR_pos.ne', hα_pos.ne']
      linarith
    have hsq := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_one, Real.sqrt_mul (sq_nonneg C_R), Real.sqrt_sq hCR_pos.le] at hsq
  have hn_tail : (16 / c_H) * Real.exp (-(η * α / 2) * (n : ℝ)) ≤ 1 := by
    have h1 : 16 / c_H ≤ Real.exp (η * α / 2 * (n : ℝ)) := by
      simpa using hN_tail n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf; simp)
  have hn_sh : 4 * C_poly * ((c_lcd / Real.log 2) * (n : ℝ) +
      |Real.log c_min| / Real.log 2 + 1) ≤ Real.exp ((3 / 4) * Real.log 2 * (n : ℝ)) := by
    have h := hN_sh n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    linarith [show 4 * C_poly * ((c_lcd / Real.log 2) * (n : ℝ) + |Real.log c_min| / Real.log 2 + 1)
      = 4 * C_poly * (c_lcd / Real.log 2) * (n : ℝ) +
        4 * C_poly * (|Real.log c_min| / Real.log 2 + 1) by ring]
  have hP_lcd : P.real E_lcd ≤ Real.exp (-(Real.log 2 / 2) * (n : ℝ)) :=
    measureReal_dyadic_lcd_shells_le hne hp₁ hp₂ hδ0 hρ0 hα_pos hγ_pos hγ_le_ρ hK_pos
      rfl rfl rfl rfl rfl rfl (min_le_left _ _) hα_prod (min_le_left _ _) (min_le_right _ _)
      hn2 hM hn_R hn_tail hn_sh
  have h1 : P.real {ω | ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
      (∀ j : Fin n, j.1 ≠ 0 → ⟪u, WithLp.toLp 2 fun k ↦ M ω k j⟫_ℝ = 0) ∧
      (u ∈ compressibleVectors n δ ρ ∨
        leastCommonDenom α γ (Δ • u.ofLp) ≤ Real.exp (c_lcd * (n : ℝ)))} ≤
      P.real E_comp + P.real E_op + P.real E_lcd := by
    have hu := (measureReal_mono (μ := P) hsub_top (measure_ne_top P _)).trans
      (measureReal_union_le E_comp (E_op ∪ E_lcd))
    linarith [measureReal_union_le (μ := P) E_op E_lcd]
  have he1 : Real.exp (-c₁_comp * (n : ℝ)) ≤ Real.exp (-c_raw * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁_comp (min c_op (Real.log 2 / 2))])
  have he2 : Real.exp (-c_op * (n : ℝ)) ≤ Real.exp (-c_raw * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by
      nlinarith [(min_le_right c₁_comp _).trans (min_le_left c_op (Real.log 2 / 2))])
  have he3 : Real.exp (-(Real.log 2 / 2) * (n : ℝ)) ≤ Real.exp (-c_raw * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by
      nlinarith [(min_le_right c₁_comp _).trans (min_le_right c_op (Real.log 2 / 2))])
  have h7 : (7 : ℝ) ≤ Real.exp (c_small * (n : ℝ)) := by
    simpa using hN_fin n (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))))
  calc P.real _ ≤ 7 * Real.exp (-c_raw * (n : ℝ)) := by linarith
    _ ≤ Real.exp (-c_small * (n : ℝ)) :=
        (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add]; dsimp [c_small]; ring_nf)

/-! ### 4. Column-distance anti-concentration and smallest singular value tail -/

/-- Measurability of the single-column distance-to-hyperplane event on
`Matrix (Fin n) (Fin n) ℝ`. -/
private lemma measurableSet_col_infDist_zero_le {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ |
      Metric.infDist (WithLp.toLp 2 fun k ↦ A k ⟨0, hn⟩)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ ⟨0, hn⟩} ↦
          WithLp.toLp 2 fun k ↦ A k j.1)) ≤ r} := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := ⋂ m : ℕ, ⋃ q : {j : Fin n // j ≠ i₀} → ℚ,
    {A | ‖(WithLp.toLp 2 fun k ↦ A k i₀) -
      ∑ j : {j : Fin n // j ≠ i₀}, (q j : ℝ) • (WithLp.toLp 2 fun k ↦ A k j.1)‖ <
      r + 1 / ((m : ℝ) + 1)}
  have hS_meas : MeasurableSet S := MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun q ↦ by
    have hcol : ∀ j : Fin n,
        Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ (WithLp.toLp 2 fun k ↦ A k j) := fun j ↦
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ (continuous_apply j).comp (continuous_apply k))
    have hterm : ∀ j : {j : Fin n // j ≠ i₀}, Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦
        (q j : ℝ) • (WithLp.toLp 2 fun k ↦ A k j.1) := fun j ↦
      (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin n) ℝ ↦ (q j : ℝ)).smul (hcol j.1)
    have hsum_gen : ∀ s : Finset {j : Fin n // j ≠ i₀},
        Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦
          ∑ j ∈ s, (q j : ℝ) • (WithLp.toLp 2 fun k ↦ A k j.1) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using
          (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin n) ℝ ↦
            (0 : EuclideanSpace ℝ (Fin n)))
      | insert a s ha ih => simpa only [Finset.sum_insert ha, Pi.add_def] using (hterm a).add ih
    exact (isOpen_lt (Continuous.norm ((hcol i₀).sub (hsum_gen Finset.univ)))
      continuous_const).measurableSet
  suffices hEq : {A : Matrix (Fin n) (Fin n) ℝ |
      Metric.infDist (WithLp.toLp 2 fun k ↦ A k i₀)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i₀} ↦
          WithLp.toLp 2 fun k ↦ A k j.1)) ≤ r} = S by rwa [hEq]
  ext A; simp only [Set.mem_ofPred_eq, S, Set.mem_iInter, Set.mem_iUnion]
  let c : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun k ↦ A k j
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i₀} ↦ c j.1)
  constructor
  · intro hle m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨w, hwH, hdist⟩ := (Metric.infDist_lt_iff ⟨0, H.zero_mem⟩).mp (by linarith :
      Metric.infDist (c i₀) (H : Set (EuclideanSpace ℝ (Fin n))) < r + 1 / ((m : ℝ) + 1))
    rw [dist_eq_norm] at hdist
    obtain ⟨t, rfl⟩ : ∃ t : {j : Fin n // j ≠ i₀} → ℝ, w = ∑ j, t j • c j.1 := by
      rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwH with ⟨t, ht⟩; exact ⟨t, ht.symm⟩
    set δ₀ : ℝ := r + 1 / ((m : ℝ) + 1) - ‖c i₀ - ∑ j, t j • c j.1‖
    set C : ℝ := 1 + ∑ j : {j : Fin n // j ≠ i₀}, ‖c j.1‖
    have hδ₀_pos : 0 < δ₀ := by linarith
    have hC_pos : 0 < C := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : {j : Fin n // j ≠ i₀}) _ ↦
        norm_nonneg (c j.1)]
    have happrox : ∀ j : {j : Fin n // j ≠ i₀}, ∃ q : ℚ, |t j - (q : ℝ)| < δ₀ / (2 * C) :=
      fun j ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (sub_lt_self (t j) (div_pos hδ₀_pos (by positivity : (0 : ℝ) < 2 * C)))
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using happrox; refine ⟨q, ?_⟩
    have hdiff_le : ‖(c i₀ - ∑ j, (q j : ℝ) • c j.1) - (c i₀ - ∑ j, t j • c j.1)‖ ≤ δ₀ / 2 := by
      rw [show (c i₀ - ∑ j, (q j : ℝ) • c j.1) - (c i₀ - ∑ j, t j • c j.1) =
          ∑ j : {j : Fin n // j ≠ i₀}, (t j - (q j : ℝ)) • c j.1 by
        rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul]]
      calc ‖∑ j : {j : Fin n // j ≠ i₀}, (t j - (q j : ℝ)) • c j.1‖
          ≤ ∑ j : {j : Fin n // j ≠ i₀}, |t j - (q j : ℝ)| * ‖c j.1‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
              rw [norm_smul, Real.norm_eq_abs])
        _ ≤ (δ₀ / (2 * C)) * ∑ j : {j : Fin n // j ≠ i₀}, ‖c j.1‖ := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hq j).le (norm_nonneg _)
        _ ≤ (δ₀ / (2 * C)) * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (by positivity)
        _ = δ₀ / 2 := by field_simp [hC_pos.ne']
    have htri := norm_add_le (c i₀ - ∑ j, t j • c j.1)
      ((c i₀ - ∑ j, (q j : ℝ) • c j.1) - (c i₀ - ∑ j, t j • c j.1))
    rw [add_sub_cancel] at htri; linarith
  · intro hall; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨q, hq⟩ := hall m
    have hwH : (∑ j : {j : Fin n // j ≠ i₀}, (q j : ℝ) • c j.1) ∈ H :=
      Submodule.sum_mem H fun j _ ↦ Submodule.smul_mem H _ (Submodule.subset_span ⟨j, rfl⟩)
    have hinf := Metric.infDist_le_dist_of_mem hwH (x := c i₀)
    rw [dist_eq_norm] at hinf; linarith

/-- Every collection of `n - 1` vectors in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) admits a unit
orthogonal normal vector whose inner product bounds the distance to their span from below. -/
private lemma exists_unit_mem_orthogonal_colSpan {n : ℕ} (hn : 1 ≤ n)
    (c : {j : Fin n // j ≠ ⟨0, hn⟩} → EuclideanSpace ℝ (Fin n)) :
    ∃ u : EuclideanSpace ℝ (Fin n),
      ‖u‖ = 1 ∧ (∀ j : {j : Fin n // j ≠ ⟨0, hn⟩}, ⟪u, c j⟫_ℝ = 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        |⟪u, x⟫_ℝ| ≤ Metric.infDist x
          (Submodule.span ℝ (Set.range c) : Set (EuclideanSpace ℝ (Fin n))) := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range c)
  have hfinH : Module.finrank ℝ H ≤ n - 1 := by
    have h1 : Module.finrank ℝ H ≤ (Set.range c).toFinset.card := by
      simpa [Fintype.card_coe] using finrank_span_le_card (Set.range c)
    have h2 : (Set.range c).toFinset.card ≤ Fintype.card {j : Fin n // j ≠ ⟨0, hn⟩} := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := c)
    have hcard : Fintype.card {j : Fin n // j ≠ ⟨0, hn⟩} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    omega
  have hfin_tot : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hfin_orth : 0 < Module.finrank ℝ (Hᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
    have := Submodule.finrank_add_finrank_orthogonal H; omega
  obtain ⟨w, hwH, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fun hbot ↦ by
    rw [hbot, finrank_bot] at hfin_orth; omega : (Hᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≠ ⊥)
  let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w; have hu_orth : u ∈ Hᗮ := Hᗮ.smul_mem _ hwH
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hw0).ne']
  refine ⟨u, hu_norm, fun j ↦ by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self j)) hu_orth,
    fun x ↦ (Metric.le_infDist ⟨0, H.zero_mem⟩).mpr fun h hh ↦ ?_⟩
  have h0 : ⟪u, h⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hh hu_orth
  rw [show ⟪u, x⟫_ℝ = ⟪u, x - h⟫_ℝ by rw [inner_sub_right, h0, sub_zero], dist_eq_norm]
  exact (abs_real_inner_le_norm u (x - h)).trans_eq (by rw [hu_norm, one_mul])

/-- Conditioning on the `n - 1` columns `j ≠ 0` yields a linear-plus-exponential small-ball bound
on the distance from column `0` to the span of the remaining columns. -/
private lemma exists_col_dist_exp_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ (C_col C_exp c_col : ℝ) (N₁ : ℕ),
      0 < C_col ∧ 0 < C_exp ∧ 0 < c_col ∧ 3 ≤ N₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ} (hn1 : 1 ≤ n), N₁ ≤ n → ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
        ∀ {r : ℝ}, 0 ≤ r →
          P.real {ω | Metric.infDist (WithLp.toLp 2 fun k ↦ M ω k ⟨0, hn1⟩)
            (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ ⟨0, hn1⟩} ↦
              WithLp.toLp 2 fun k ↦ M ω k j.1)) ≤ r} ≤
            C_col * r + C_exp * Real.exp (-c_col * (n : ℝ)) := by
  classical
  obtain ⟨s₁, s₂, δ, ρ, α, γ, c_lcd, c_small, N₁, _, _, hne, hp₁, hp₂, _, _, _, _,
    hα_pos, hγ_pos, _, hc_lcd_pos, hc_small_pos, hN₁3, hker_tail⟩ :=
    exists_deleteCol_structured_kernel_exp_tail μ hμ_lt hsupp
  set Δ : ℝ := |s₁ - s₂|; have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  set η : ℝ := 8 * μ.real {s₁} * μ.real {s₂}; have hη_pos : 0 < η := by positivity
  set c_H : ℝ := 8 * Real.sqrt (Real.pi / (η * γ ^ 2)) / Δ; have hcH_pos : 0 < c_H := by positivity
  set c_col : ℝ := min c_lcd (min (η * α) c_small)
  have hc_col_pos : 0 < c_col := lt_min hc_lcd_pos (lt_min (by positivity) hc_small_pos)
  refine ⟨c_H, c_H + 17, c_col, N₁, hcH_pos, by positivity, hc_col_pos, hN₁3, ?_⟩
  intro Ω _ P _ n hn1 hn M hM r hr; let j₀ : Fin n := ⟨0, hn1⟩
  let E_mat : Set (Matrix (Fin n) (Fin n) ℝ) := {A | Metric.infDist (WithLp.toLp 2 fun k ↦ A k j₀)
    (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ j₀} ↦ WithLp.toLp 2 fun k ↦ A k j.1)) ≤
      r}
  let Φ : Ω → (Fin n × Fin n → ℝ) := fun ω ij ↦ M ω ij.1 ij.2
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun ij ↦ hM.measurable_entry ij.1 ij.2
  have hvar_meas : Measurable (iidMatrixVar n) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
  let E : Set (Fin n × Fin n → ℝ) := iidMatrixVar n ⁻¹' E_mat
  have hE_meas : MeasurableSet E := (measurableSet_col_infDist_zero_le hn1 r).preimage hvar_meas
  rw [show P.real {ω | Metric.infDist (WithLp.toLp 2 fun k ↦ M ω k j₀)
      (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ j₀} ↦
        WithLp.toLp 2 fun k ↦ M ω k j.1)) ≤ r} = (iidMatrixMeasure n μ).real E by
    change P.real (Φ ⁻¹' E) = (iidMatrixMeasure n μ).real E
    rw [Measure.real, Measure.real, ← Measure.map_apply hΦ_meas hE_meas,
      IsIIDMatrix.map_entries_eq_iidMatrixMeasure hM]]
  let p : Fin n × Fin n → Prop := fun ij ↦ ij.2 = j₀
  let e : (Fin n × Fin n → ℝ) ≃ᵐ
      (({ij : Fin n × Fin n // p ij} → ℝ) × ({ij : Fin n × Fin n // ¬ p ij} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin n ↦ ℝ) p
  let μ₀ : Measure ({ij : Fin n × Fin n // p ij} → ℝ) := Measure.pi fun _ ↦ μ
  let μ_rest : Measure ({ij : Fin n × Fin n // ¬ p ij} → ℝ) := Measure.pi fun _ ↦ μ
  have : IsProbabilityMeasure μ₀ := Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure μ_rest := Measure.pi.instIsProbabilityMeasure _
  have he : MeasurePreserving e (iidMatrixMeasure n μ) (μ₀.prod μ_rest) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin n ↦ μ) p
  let S_prod := e.symm ⁻¹' E; have hS_prod_meas : MeasurableSet S_prod :=
    hE_meas.preimage e.symm.measurable
  let B : Set ({ij : Fin n × Fin n // ¬ p ij} → ℝ) :=
    {y | ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
      (∀ j : {j : Fin n // j ≠ j₀}, ⟪u, WithLp.toLp 2 fun k ↦ y ⟨(k, j.1), j.2⟩⟫_ℝ = 0) ∧
      (u ∈ compressibleVectors n δ ρ ∨
        leastCommonDenom α γ (Δ • u.ofLp) ≤ Real.exp (c_lcd * (n : ℝ)))}
  set b : ℝ := c_H * (r + Real.exp (-c_lcd * (n : ℝ))) + 16 * Real.exp (-η * α * (n : ℝ))
  have hb_nn : 0 ≤ b := by positivity
  let X₀ : ({ij : Fin n × Fin n // p ij} → ℝ) → Fin n → ℝ := fun x k ↦ x ⟨(k, j₀), rfl⟩
  have hX₀_iid : IsIIDVec μ₀ X₀ μ :=
    ⟨fun _ ↦ measurable_pi_apply _,
      (iIndepFun_pi (μ := fun _ : {ij : Fin n × Fin n // p ij} ↦ μ)
        (X := fun _ (t : ℝ) ↦ t) fun _ ↦ measurable_id.aemeasurable).precomp
        (fun a b h ↦ by simpa using h), fun k ↦
      (measurePreserving_eval (fun _ : {ij : Fin n × Fin n // p ij} ↦ μ) ⟨(k, j₀), rfl⟩).map_eq⟩
  have hfiber : ∀ y : {ij : Fin n × Fin n // ¬ p ij} → ℝ,
      μ₀ ((fun x ↦ (x, y)) ⁻¹' S_prod) ≤
        ENNReal.ofReal b + (toMeasurable μ_rest B).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem (subset_toMeasurable μ_rest B hyB)]
      exact (prob_le_one (μ := μ₀)).trans le_add_self
    · refine le_trans ?_ le_self_add
      let c_y : {j : Fin n // j ≠ j₀} → EuclideanSpace ℝ (Fin n) :=
        fun j ↦ WithLp.toLp 2 fun k ↦ y ⟨(k, j.1), j.2⟩
      obtain ⟨u, hu_norm, hu_orth, hu_dist⟩ := exists_unit_mem_orthogonal_colSpan hn1 c_y
      have hu_lcd : Real.exp (c_lcd * (n : ℝ)) < leastCommonDenom α γ (Δ • u.ofLp) := by
        by_contra hle; push Not at hle; exact hyB ⟨u, hu_norm, hu_orth, Or.inr hle⟩
      set r' : ℝ := max r (Real.exp (-c_lcd * (n : ℝ)))
      have hslice_sub : (fun x ↦ (x, y)) ⁻¹' S_prod ⊆
          {x | |∑ k : Fin n, X₀ x k * u.ofLp k| ≤ r'} := fun x hx ↦ by
        have hcol0 : (fun k : Fin n ↦ iidMatrixVar n (e.symm (x, y)) k j₀) = fun k ↦ X₀ x k := by
          ext k; change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p).symm (x, y) (k, j₀) = _
          simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, X₀]
        have hcols : (fun j : {j : Fin n // j ≠ j₀} ↦
            WithLp.toLp 2 fun k ↦ iidMatrixVar n (e.symm (x, y)) k j.1) = c_y := by
          ext j k
          change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p).symm (x, y) (k, j.1) = _
          simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, c_y, j.2]
        have hinf : Metric.infDist (WithLp.toLp 2 fun k ↦ X₀ x k)
            (Submodule.span ℝ (Set.range c_y) : Set (EuclideanSpace ℝ (Fin n))) ≤ r := by
          have hmem : Metric.infDist (WithLp.toLp 2 fun k ↦ iidMatrixVar n (e.symm (x, y)) k j₀)
              (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ j₀} ↦
                WithLp.toLp 2 fun k ↦ iidMatrixVar n (e.symm (x, y)) k j.1)) ≤ r := hx
          rwa [hcol0, hcols] at hmem
        have hinner_eq : ⟪u, WithLp.toLp 2 fun k ↦ X₀ x k⟫_ℝ = ∑ k : Fin n, X₀ x k * u.ofLp k := by
          simp [PiLp.inner_apply, RCLike.inner_apply]
        have h1 : |∑ k : Fin n, X₀ x k * u.ofLp k| ≤ r := by
          rw [← hinner_eq]; exact (hu_dist _).trans hinf
        exact h1.trans (le_max_left _ _)
      have hreal_bd : μ₀.real ((fun x ↦ (x, y)) ⁻¹' S_prod) ≤ b := by
        have h1 : μ₀.real ((fun x ↦ (x, y)) ⁻¹' S_prod) ≤
            μ₀.real {x | |(∑ k : Fin n, X₀ x k * u.ofLp k) - 0| ≤ r'} := by
          simpa using measureReal_mono (μ := μ₀) hslice_sub
        have h2 := measureReal_abs_sub_le_levyConc
          (fun x ↦ ∑ k : Fin n, X₀ x k * u.ofLp k) μ₀ r' 0
        have hr'_pos : 0 < r' := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
        have h3 := levyConc_sum_iid_le_of_leastCommonDenom_smul hX₀_iid hne hp₁ hp₂
          hα_pos hγ_pos (by simpa using hu_norm) (lt_trans (Real.exp_pos _) hu_lcd) hr'_pos
        have hDinv_le : (leastCommonDenom α γ (Δ • u.ofLp))⁻¹ ≤ r' := by
          have hinv := inv_anti₀ (Real.exp_pos _) hu_lcd.le; rw [← Real.exp_neg] at hinv
          exact (by simpa [neg_mul] using hinv :
            (leastCommonDenom α γ (Δ • u.ofLp))⁻¹ ≤ Real.exp (-c_lcd * (n : ℝ))).trans
            (le_max_right _ _)
        have hr'_le : r' ≤ r + Real.exp (-c_lcd * (n : ℝ)) :=
          max_le (by linarith [Real.exp_pos (-c_lcd * (n : ℝ))]) (by linarith)
        have h3' : levyConc (fun x ↦ ∑ k : Fin n, X₀ x k * u.ofLp k) μ₀ r' ≤
            c_H * r' + 16 * Real.exp (-η * α * (n : ℝ)) := by
          simpa [c_H, η, Δ, max_eq_left hDinv_le] using h3
        linarith [mul_le_mul_of_nonneg_left hr'_le hcH_pos.le]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ _)]; exact ENNReal.ofReal_le_ofReal hreal_bd
  have hmeas_E : iidMatrixMeasure n μ E ≤ ENNReal.ofReal b + μ_rest B := by
    calc iidMatrixMeasure n μ E = (μ₀.prod μ_rest) S_prod := by
          rw [← he.measure_preimage_equiv S_prod, show e ⁻¹' S_prod = E by ext x; simp [S_prod]]
      _ = ∫⁻ y, μ₀ ((fun x ↦ (x, y)) ⁻¹' S_prod) ∂μ_rest := Measure.prod_apply_symm hS_prod_meas
      _ ≤ ∫⁻ y, (ENNReal.ofReal b +
            (toMeasurable μ_rest B).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ∂μ_rest :=
          lintegral_mono hfiber
      _ = ENNReal.ofReal b + μ_rest B := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_const (measurableSet_toMeasurable μ_rest B), one_mul,
            measure_toMeasurable]
  have hB_pre_eq : e ⁻¹' (Set.univ ×ˢ B) =
      {x | ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
        (∀ j : Fin n, j.1 ≠ 0 → ⟪u, WithLp.toLp 2 fun k ↦ iidMatrixVar n x k j⟫_ℝ = 0) ∧
        (u ∈ compressibleVectors n δ ρ ∨
          leastCommonDenom α γ (Δ • u.ofLp) ≤ Real.exp (c_lcd * (n : ℝ)))} := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, B, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, h1, ho, hs⟩ ↦ ⟨u, h1, fun j hj ↦ ho ⟨j, fun h ↦ hj (congrArg Fin.val h)⟩, hs⟩,
      fun ⟨u, h1, ho, hs⟩ ↦ ⟨u, h1, fun j ↦ ho j.1 (fun h ↦ j.2 (Fin.ext h)), hs⟩⟩
  have hB_real : μ_rest.real B ≤ Real.exp (-c_small * (n : ℝ)) := by
    rw [Measure.real, show μ_rest B = iidMatrixMeasure n μ (e ⁻¹' (Set.univ ×ˢ B)) by
      rw [he.measure_preimage_equiv, Measure.prod_prod, measure_univ, one_mul], hB_pre_eq]
    exact hker_tail hn (isIIDMatrix_iidMatrixMeasure n μ)
  have hreal_E : (iidMatrixMeasure n μ).real E ≤ b + μ_rest.real B := by
    rw [Measure.real, Measure.real]
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      measure_ne_top _ _⟩) hmeas_E
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal hb_nn] at h1
  have he1 : Real.exp (-c_lcd * (n : ℝ)) ≤ Real.exp (-c_col * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c_lcd (min (η * α) c_small)])
  have he2 : Real.exp (-η * α * (n : ℝ)) ≤ Real.exp (-c_col * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by
      nlinarith [(min_le_right c_lcd _).trans (min_le_left (η * α) c_small)])
  have he3 : Real.exp (-c_small * (n : ℝ)) ≤ Real.exp (-c_col * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by
      nlinarith [(min_le_right c_lcd _).trans (min_le_right (η * α) c_small)])
  dsimp [b] at hreal_E; nlinarith

/-- **Rudelson–Vershynin smallest singular value exponential tail**: for every finitely supported
probability measure `μ` on `ℝ` with `maxPointMass μ < 1`, there exist constants `c > 0`, `C > 0`,
and `N ≥ 1` depending only on `μ` such that for every `n ≥ N`, every i.i.d. `n × n` real random
matrix `M` with entry law `μ`, and every `t ≥ 0`,
`P(σ_min(M) ≤ t / √n) ≤ C * t + exp(-c * n)`. -/
theorem exists_smallestSingularValue_exp_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ N ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ}, N ≤ n →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
          ∀ {t : ℝ}, 0 ≤ t →
            P.real {ω | (M ω).smallestSingularValue ≤ t / Real.sqrt n} ≤
              C * t + Real.exp (-c * (n : ℝ)) := by
  obtain ⟨δ, ρ, c₀, c₁, N₀, hδ0, _, hρ0, _, hc₀, hc₁, hN₀, hcomp⟩ :=
    exists_compressible_invertibility_exp_tail μ hμ_lt hsupp
  obtain ⟨C_col, C_exp, c_col, N₁, hCcol, hCexp, hccol, hN₁, hdist⟩ :=
    exists_col_dist_exp_tail μ hμ_lt hsupp
  set C_lin : ℝ := 2 * Real.sqrt 2 * C_col / (δ * ρ); set C : ℝ := max C_lin (1 / c₀)
  set A_exp : ℝ := 4 + 2 * C_exp / δ; set c_raw : ℝ := min c₁ c_col; set c : ℝ := c_raw / 2
  have hc_pos : 0 < c := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨N_exp, hN_exp⟩ := exists_linear_le_exp (A := 0) (B := A_exp) (c := c) hc_pos
  set N : ℕ := max N₀ (max N₁ N_exp)
  refine ⟨c, C, N, hc_pos, hC_pos, by omega, fun {Ω} _ P _ {n} hn {M} hM {t} ht ↦ ?_⟩
  have hn1 : 1 ≤ n := (by omega); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  by_cases ht_large : c₀ * (n : ℝ) < t
  · have h1 : (1 : ℝ) ≤ C * t := by
      have hnge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      calc (1 : ℝ) = (1 / c₀) * c₀ := by field_simp [hc₀.ne']
        _ ≤ C * t := mul_le_mul (le_max_right _ _) (by nlinarith) hc₀.le hC_pos.le
    have hle1 : P.real {ω | (M ω).smallestSingularValue ≤ t / Real.sqrt n} ≤ 1 := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P))).trans_eq
        ENNReal.toReal_one
    linarith [Real.exp_pos (-c * (n : ℝ))]
  · push Not at ht_large
    have hsplit := IsIIDMatrix.measureReal_smallestSingularValue_le_compressible_add_col_dist
      hn1 hM hδ0 hρ0 (ε := t)
    have hrad : t / Real.sqrt n ≤ c₀ * Real.sqrt n := by
      rw [div_le_iff₀ hsn_pos, mul_assoc, Real.mul_self_sqrt hn_pos.le]; exact ht_large
    have hP_comp : P.real {ω | ∃ v ∈ compressibleVectors n δ ρ,
        ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ t / Real.sqrt n} ≤ 4 * Real.exp (-c₁ * (n : ℝ)) :=
      (measureReal_mono (fun _ ⟨v, hv, hle⟩ ↦ ⟨v, hv, hle.trans hrad⟩ :
          {ω | ∃ v ∈ compressibleVectors n δ ρ,
            ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ t / Real.sqrt n} ⊆
          {ω | ∃ v ∈ compressibleVectors n δ ρ,
            ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n})
        (measure_ne_top P _)).trans (hcomp (le_trans (le_max_left _ _) hn) hM)
    have hP_dist := mul_le_mul_of_nonneg_left
      (hdist hn1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) hM
        (r := t * Real.sqrt 2 / ρ) (by positivity)) (by positivity : 0 ≤ 2 / δ)
    have hC_lin_le : C_lin * t ≤ C * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht
    have he1 : Real.exp (-c₁ * (n : ℝ)) ≤ Real.exp (-c_raw * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c_col])
    have he2 : Real.exp (-c_col * (n : ℝ)) ≤ Real.exp (-c_raw * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c_col])
    have hA_exp : A_exp ≤ Real.exp (c * (n : ℝ)) := by
      simpa using hN_exp n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    have hcomb_exp : 4 * Real.exp (-c₁ * (n : ℝ)) +
        (2 / δ) * (C_exp * Real.exp (-c_col * (n : ℝ))) ≤ Real.exp (-c * (n : ℝ)) :=
      (add_le_add (mul_le_mul_of_nonneg_left he1 zero_le_four)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2 hCexp.le) (by positivity))).trans
        ((show _ = A_exp * Real.exp (-c_raw * (n : ℝ)) by dsimp [A_exp]; ring).le.trans
          ((mul_le_mul_of_nonneg_right hA_exp (Real.exp_pos _).le).trans_eq
            (by rw [← Real.exp_add]; dsimp [c]; ring_nf)))
    have h2 : (2 / δ) * (C_col * (t * Real.sqrt 2 / ρ) + C_exp * Real.exp (-c_col * (n : ℝ))) =
        C_lin * t + (2 / δ) * (C_exp * Real.exp (-c_col * (n : ℝ))) := by dsimp [C_lin]; ring
    linarith

/-- **Exponential singularity probability bound**: for every finitely supported probability measure
`μ` on `ℝ` with `maxPointMass μ < 1`, there exist constants `c > 0` and `N ≥ 1` such that for
every `n ≥ N` and every i.i.d. `n × n` real random matrix `M` with entry law `μ`,
`P(det(M) = 0) ≤ exp(-c * n)`. -/
theorem exists_det_eq_zero_exp_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ N ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ}, N ≤ n →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
          P.real {ω | (M ω).det = 0} ≤ Real.exp (-c * (n : ℝ)) := by
  obtain ⟨c, _, N, hc, _, hN, htail⟩ := exists_smallestSingularValue_exp_tail μ hμ_lt hsupp
  refine ⟨c, N, hc, hN, fun {Ω} _ P _ {n} hn {M} hM ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsub : {ω | (M ω).det = 0} ⊆ {ω | (M ω).smallestSingularValue ≤ 0 / Real.sqrt n} :=
    fun ω hω ↦ by simp only [Set.mem_ofPred_eq, zero_div]; exact
      (Matrix.smallestSingularValue_eq_zero_of_det_eq_zero hω).le
  simpa using (measureReal_mono hsub).trans (htail P hn hM (t := 0) le_rfl)

/-! ### 5. Non-degenerate positive and negative witnesses -/

/-- **Positive witness**: the fair Bernoulli measure `realBernoulliMeasure (1 / 2)` satisfies both
the Rudelson–Vershynin smallest singular value exponential tail and the exponential singularity
probability bound on `iidMatrixVar n`. -/
private theorem exists_smallestSingularTail_witness :
    ∃ (μ : Measure ℝ) (S : Finset ℝ),
      IsProbabilityMeasure μ ∧ μ (S : Set ℝ)ᶜ = 0 ∧ maxPointMass μ < 1 ∧
      (∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ N ∧
        ∀ n ≥ N, ∀ t : ℝ, 0 ≤ t →
          (iidMatrixMeasure n μ).real
              {ω | (iidMatrixVar n ω).smallestSingularValue ≤ t / Real.sqrt n} ≤
            C * t + Real.exp (-c * (n : ℝ))) ∧
      (∃ (c : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ N ∧
        ∀ n ≥ N,
          (iidMatrixMeasure n μ).real {ω | (iidMatrixVar n ω).det = 0} ≤
            Real.exp (-c * (n : ℝ))) := by
  let μ : Measure ℝ := realBernoulliMeasure (1 / 2)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_realBernoulliMeasure (by norm_num) (by norm_num)
  have hsupp : μ (({0, 1} : Finset ℝ) : Set ℝ)ᶜ = 0 := by
    rw [show (({0, 1} : Finset ℝ) : Set ℝ) = {0, 1} by ext; simp]
    exact realBernoulliMeasure_compl_zero_one (1 / 2)
  have hlt : maxPointMass μ < 1 := by rw [maxPointMass_realBernoulliMeasure_half]; norm_num
  obtain ⟨c, C, N, hc, hC, hN, hssv⟩ := exists_smallestSingularValue_exp_tail μ hlt hsupp
  obtain ⟨c', N', hc', hN', hdet⟩ := exists_det_eq_zero_exp_tail μ hlt hsupp
  exact ⟨μ, {0, 1}, inferInstance, hsupp, hlt,
    ⟨c, C, N, hc, hC, hN, fun n hn t ht ↦ hssv (iidMatrixMeasure n μ) hn
      (isIIDMatrix_iidMatrixMeasure n μ) ht⟩,
    ⟨c', N', hc', hN', fun n hn ↦ hdet (iidMatrixMeasure n μ) hn
      (isIIDMatrix_iidMatrixMeasure n μ)⟩⟩

/-- **Negative witness**: for `Measure.dirac (0 : ℝ)`, `maxPointMass = 1` and `iidMatrixVar n` is
almost surely singular (`P(det = 0) = 1`) for every `n ≥ 1`, refuting any exponential tail. -/
theorem not_smallestSingularTail_dirac :
    maxPointMass (Measure.dirac (0 : ℝ)) = 1 ∧
      (∀ n : ℕ, 1 ≤ n →
        (iidMatrixMeasure n (Measure.dirac (0 : ℝ))).real
          {ω | (iidMatrixVar n ω).det = 0} = 1) ∧
      ¬ ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ N ∧
        ∀ n ≥ N,
          (iidMatrixMeasure n (Measure.dirac (0 : ℝ))).real
            {ω | (iidMatrixVar n ω).det = 0} ≤ Real.exp (-c * (n : ℝ)) := by
  have hmax : maxPointMass (Measure.dirac (0 : ℝ)) = 1 :=
    le_antisymm (maxPointMass_le_one _) (by
      have h0 : (Measure.dirac (0 : ℝ)).real {0} = 1 := by simp [Measure.real]
      linarith [measureReal_singleton_le_maxPointMass (Measure.dirac (0 : ℝ)) 0])
  have hdet1 : ∀ n : ℕ, 1 ≤ n →
      (iidMatrixMeasure n (Measure.dirac (0 : ℝ))).real
        {ω | (iidMatrixVar n ω).det = 0} = 1 := fun n hn ↦ by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let Z : Set (Fin n × Fin n → ℝ) := Set.univ.pi fun _ : Fin n × Fin n ↦ ({0} : Set ℝ)
    have hZ_sub : Z ⊆ {ω | (iidMatrixVar n ω).det = 0} := fun ω hω ↦ by
      have h0 : iidMatrixVar n ω = 0 := by
        ext i j; exact Set.mem_singleton_iff.mp (hω (i, j) (Set.mem_univ _))
      simp [h0]
    have h1 : (1 : ℝ) ≤ (iidMatrixMeasure n (Measure.dirac (0 : ℝ))).real
        {ω | (iidMatrixVar n ω).det = 0} := by
      have hle := measureReal_mono (μ := iidMatrixMeasure n (Measure.dirac (0 : ℝ))) hZ_sub
      rwa [Measure.real, show iidMatrixMeasure n (Measure.dirac (0 : ℝ)) Z = 1 by
        rw [iidMatrixMeasure_def]; dsimp [Z]; rw [Measure.pi_pi]; simp, ENNReal.toReal_one] at hle
    exact le_antisymm (by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one) h1
  refine ⟨hmax, hdet1, ?_⟩
  rintro ⟨c, N, hc, hN, hbd⟩; have h1 := hbd N le_rfl; rw [hdet1 N hN] at h1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -c * (N : ℝ) < 0)]

end PaperLib.ProbabilityTheory
