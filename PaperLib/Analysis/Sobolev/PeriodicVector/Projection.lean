module

public import PaperLib.Analysis.Sobolev.PeriodicVector.Basic

import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Symmetric Box Fourier Projections and Diagonal Scalar Multipliers on $H^s(\mathbb{T}^d; E)$

This module develops the $\ell^\infty$ finite-mode box Fourier projection calculus and diagonal
scalar Fourier multiplier theory on the vector-valued fractional periodic Sobolev spaces
`UnitAddTorus.PeriodicVectorSobolev d s E` ($H^s(\mathbb{T}^d; E)$) and torus Bochner $L^2$ spaces
`UnitAddTorus.TorusVectorL2 d E` ($L^2(\mathbb{T}^d; E)$).

Specifically, we define:
1. Symmetric $\ell^\infty$ low-frequency mode boxes
   `UnitAddTorus.torusModeBox d K = {k ∈ ℤ^d | ∀ i, |k_i| < K}` ($M_K$), their negation symmetry,
   monotonicity, exhaustion of $\mathbb{Z}^d$, and wavevector norm bounds $|k|^2 \le d K^2$ on $M_K$
   and $1 + K^2 \le 1 + |k|^2$ outside $M_K$ ($K \ge 1$).
2. Genuine continuous vector-valued trigonometric polynomial synthesis
   `UnitAddTorus.torusVectorTrigPoly S c σ : C(UnitAddTorus (Fin d), E)` and exact Bochner Fourier
   coefficient evaluation over arbitrary negation-symmetric finite mode sets
   $S \subset \mathbb{Z}^d$.
3. Orthogonal box Fourier projections `UnitAddTorus.torusBoxFourierProjL2` on $L^2(\mathbb{T}^d; E)$
   and `UnitAddTorus.PeriodicVectorSobolev.boxFourierProj` on $H^s(\mathbb{T}^d; E)$ (idempotence,
   self-adjointness, contractivity, Pythagorean decomposition, compatibility across $K_1 \le K_2$),
   together with finite-mode Sobolev lifting `UnitAddTorus.PeriodicVectorSobolev.boxFourierLift`
   and Bernstein / inverse Sobolev and high-frequency tail inequalities.
4. Strong pointwise convergence $\mathcal{P}_K u \to u$ as $K \to \infty$ in both
   $L^2(\mathbb{T}^d; E)$ and $H^s(\mathbb{T}^d; E)$, and uniform convergence of the projection
   error over arbitrary compact subsets $\mathcal{K} \subset H^s(\mathbb{T}^d; E)$ and
   $\mathcal{K} \subset L^2(\mathbb{T}^d; E)$.
5. Bounded diagonal scalar Fourier multipliers
   `UnitAddTorus.PeriodicVectorSobolev.scalarMultiplierCLM` mapping $H^{s_1}(\mathbb{T}^d; E) \to
   H^{s_2}(\mathbb{T}^d; E)$ for even real symbols satisfying
   $|m(k)| \le C(1 + |k|^2)^{(s_1 - s_2)/2}$, their operator-norm bound $\|m(D)\| \le C$, and
   commutation with $\mathcal{P}_K$.

## Main declarations

* `UnitAddTorus.torusModeBox`, `UnitAddTorus.mem_torusModeBox_iff`,
  `UnitAddTorus.torusModeBox_zero_of_pos`, `UnitAddTorus.neg_mem_torusModeBox_iff`,
  `UnitAddTorus.torusModeBox_mono`, `UnitAddTorus.torusFreqSq_le_of_mem_torusModeBox`,
  `UnitAddTorus.one_add_sq_le_one_add_torusFreqSq_of_notMem_torusModeBox`: symmetric $\ell^\infty$
  wavevector boxes $M_K$ and frequency bounds.
* `UnitAddTorus.torusVectorTrigPoly`, `UnitAddTorus.torusCosCoeff_torusVectorTrigPoly`,
  `UnitAddTorus.torusSinCoeff_torusVectorTrigPoly`: continuous vector trigonometric polynomials and
  exact cosine/sine Fourier coefficient identities.
* `UnitAddTorus.torusBoxFourierProjCont`, `UnitAddTorus.torusBoxFourierProjL2`,
  `UnitAddTorus.torusBoxFourierProjL2_idem`,
  `UnitAddTorus.inner_torusBoxFourierProjL2_self_adjoint`,
  `UnitAddTorus.norm_sq_eq_torusBoxFourierProjL2_add_sub`,
  `UnitAddTorus.tendsto_torusBoxFourierProjL2`,
  `UnitAddTorus.uniform_approx_torusBoxFourierProjL2_of_isCompact`: orthogonal $L^2$ box Fourier
  projections and strong / compact-set uniform convergence.
* `UnitAddTorus.PeriodicVectorSobolev.boxFourierProj`,
  `UnitAddTorus.PeriodicVectorSobolev.boxFourierLift`,
  `UnitAddTorus.PeriodicVectorSobolev.boxFourierLiftSobolev`,
  `UnitAddTorus.PeriodicVectorSobolev.norm_boxFourierLift_le`,
  `UnitAddTorus.PeriodicVectorSobolev.norm_boxFourierLiftSobolev_le`,
  `UnitAddTorus.PeriodicVectorSobolev.norm_sub_boxFourierProj_le_of_le`,
  `UnitAddTorus.PeriodicVectorSobolev.tendsto_boxFourierProj`,
  `UnitAddTorus.PeriodicVectorSobolev.uniform_approx_boxFourierProj_of_isCompact`: Sobolev box
  projections, Bernstein lifting, tail decay, and strong / compact-set uniform approximation.
* `UnitAddTorus.PeriodicVectorSobolev.scalarMultiplierCLM`,
  `UnitAddTorus.PeriodicVectorSobolev.opNorm_scalarMultiplierCLM_le`,
  `UnitAddTorus.PeriodicVectorSobolev.scalarMultiplierCLM_comp_boxFourierProj`: diagonal scalar
  Fourier multipliers between fractional vector Sobolev spaces under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Symmetric `ℓ^∞` Low-Frequency Mode Boxes `M_K` -/

section ModeBox

/-- Symmetric $\ell^\infty$ low-frequency mode box
$M_K = \{k \in \mathbb{Z}^d : \forall i,\, |k_i| < K\}$ of cutoff $K \in \mathbb{N}$. -/
def torusModeBox (d K : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ioo (-(K : ℤ)) (K : ℤ)

/-- Definitional unfolding of `torusModeBox`. -/
theorem torusModeBox_def (d K : ℕ) :
    torusModeBox d K = Fintype.piFinset fun _ : Fin d ↦ Finset.Ioo (-(K : ℤ)) (K : ℤ) := by
  rfl

/-- Membership characterization for `torusModeBox d K`: `k ∈ M_K` iff `|k i| < K` for all
`i : Fin d`. -/
@[simp, grind =]
theorem mem_torusModeBox_iff {d K : ℕ} {k : Fin d → ℤ} :
    k ∈ torusModeBox d K ↔ ∀ i : Fin d, |k i| < (K : ℤ) := by
  simp only [torusModeBox_def, Fintype.mem_piFinset, Finset.mem_Ioo, abs_lt]

/-- At cutoff `K = 0` (when `0 < d`), the mode box `torusModeBox d 0` is empty. -/
theorem torusModeBox_zero_of_pos {d : ℕ} (hd : 0 < d) :
    torusModeBox d 0 = ∅ := by
  ext k
  simp only [mem_torusModeBox_iff, Finset.notMem_empty, iff_false, Nat.cast_zero]
  intro h
  exact not_lt_of_ge (abs_nonneg (k ⟨0, hd⟩)) (h ⟨0, hd⟩)

/-- For `K ≥ 1`, the zero wavevector belongs to `torusModeBox d K`. -/
theorem zero_mem_torusModeBox {d K : ℕ} (hK : 0 < K) :
    (0 : Fin d → ℤ) ∈ torusModeBox d K := by
  rw [mem_torusModeBox_iff]
  intro i
  simp only [Pi.zero_apply, abs_zero]
  exact_mod_cast hK

/-- `torusModeBox d K` is symmetric under wavevector negation: `-k ∈ M_K ↔ k ∈ M_K`. -/
@[grind =]
theorem neg_mem_torusModeBox_iff {d K : ℕ} {k : Fin d → ℤ} :
    -k ∈ torusModeBox d K ↔ k ∈ torusModeBox d K := by
  simp only [mem_torusModeBox_iff, Pi.neg_apply, abs_neg]

/-- Monotonicity of `torusModeBox d K` in the cutoff `K`. -/
theorem torusModeBox_mono {d : ℕ} {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    torusModeBox d K₁ ⊆ torusModeBox d K₂ := by
  intro k hk
  rw [mem_torusModeBox_iff] at hk ⊢
  intro i
  exact (hk i).trans_le (by exact_mod_cast h)

/-- Every wavevector `k : Fin d → ℤ` belongs to `torusModeBox d K` for all sufficiently large
`K`. -/
theorem exists_mem_torusModeBox {d : ℕ} (k : Fin d → ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, k ∈ torusModeBox d K := by
  refine ⟨1 + Finset.univ.sup fun i : Fin d ↦ (k i).natAbs, fun K hK ↦ ?_⟩
  rw [mem_torusModeBox_iff]
  intro i
  have hi : (k i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (k j).natAbs :=
    Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ i)
  have hlt : (k i).natAbs < K := by omega
  have habs : |k i| = ((k i).natAbs : ℤ) := Int.abs_eq_natAbs (k i)
  rw [habs]
  exact_mod_cast hlt

/-- Every finite subset `F : Finset (Fin d → ℤ)` is contained in `torusModeBox d K` for all
sufficiently large `K`. -/
theorem exists_subset_torusModeBox {d : ℕ} (F : Finset (Fin d → ℤ)) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, F ⊆ torusModeBox d K := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
  | insert k F _ ih =>
      obtain ⟨K₁, hK₁⟩ := exists_mem_torusModeBox k
      obtain ⟨K₂, hK₂⟩ := ih
      refine ⟨max K₁ K₂, fun K hK ↦ Finset.insert_subset_iff.2 ⟨?_, ?_⟩⟩
      · exact hK₁ K ((le_max_left K₁ K₂).trans hK)
      · exact hK₂ K ((le_max_right K₁ K₂).trans hK)

/-- Every wavevector `k ∈ torusModeBox d K` satisfies `torusFreqSq k ≤ d * K^2`. -/
theorem torusFreqSq_le_of_mem_torusModeBox {d K : ℕ} {k : Fin d → ℤ}
    (hk : k ∈ torusModeBox d K) :
    torusFreqSq k ≤ (d : ℝ) * (K : ℝ) ^ 2 := by
  rw [mem_torusModeBox_iff] at hk
  rw [torusFreqSq_def]
  calc
    ∑ i : Fin d, (k i : ℝ) ^ 2
        ≤ ∑ _ : Fin d, (K : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : |(k i : ℝ)| ≤ (K : ℝ) := by exact_mod_cast (hk i).le
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = (d : ℝ) * (K : ℝ) ^ 2 := by simp

/-- On `torusModeBox d K`, `1 + torusFreqSq k ≤ 1 + d * K^2`. -/
theorem one_add_torusFreqSq_le_of_mem_torusModeBox {d K : ℕ} {k : Fin d → ℤ}
    (hk : k ∈ torusModeBox d K) :
    1 + torusFreqSq k ≤ 1 + (d : ℝ) * (K : ℝ) ^ 2 :=
  add_le_add_right (torusFreqSq_le_of_mem_torusModeBox hk) 1

/-- Outside `torusModeBox d K`, some coordinate satisfies `(K : ℝ)^2 ≤ (k i)^2`, so
`1 + K^2 ≤ 1 + torusFreqSq k`. -/
theorem one_add_sq_le_one_add_torusFreqSq_of_notMem_torusModeBox {d K : ℕ} {k : Fin d → ℤ}
    (hk : k ∉ torusModeBox d K) :
    1 + (K : ℝ) ^ 2 ≤ 1 + torusFreqSq k := by
  rw [mem_torusModeBox_iff] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  have hi' : (K : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast hi
  have hsq : (K : ℝ) ^ 2 ≤ (k i : ℝ) ^ 2 := by
    calc
      (K : ℝ) ^ 2 ≤ |(k i : ℝ)| ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hi' 2
      _ = (k i : ℝ) ^ 2 := sq_abs _
  have hle : (k i : ℝ) ^ 2 ≤ torusFreqSq k := by
    rw [torusFreqSq_def]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith

end ModeBox

/-! ### 2. Continuous Vector-Valued Trigonometric Polynomials -/

section TrigPoly

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous vector-valued trigonometric polynomial
`x ↦ ∑ k ∈ S, ((mFourier k x).re • c k - (mFourier k x).im • σ k)` on `UnitAddTorus (Fin d)`. -/
def torusVectorTrigPoly (S : Finset (Fin d → ℤ)) (c σ : (Fin d → ℤ) → E) :
    C(UnitAddTorus (Fin d), E) where
  toFun x := ∑ k ∈ S, ((mFourier k x).re • c k - (mFourier k x).im • σ k)
  continuous_toFun := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert k S hk ih =>
        have hfn : (fun x : UnitAddTorus (Fin d) ↦
            ∑ m ∈ insert k S, ((mFourier m x).re • c m - (mFourier m x).im • σ m)) =
            fun x ↦ ((mFourier k x).re • c k - (mFourier k x).im • σ k) +
              ∑ m ∈ S, ((mFourier m x).re • c m - (mFourier m x).im • σ m) :=
          funext fun _ ↦ Finset.sum_insert hk
        rw [hfn]
        exact (((Complex.continuous_re.comp (mFourier k).continuous).smul continuous_const).sub
          ((Complex.continuous_im.comp (mFourier k).continuous).smul continuous_const)).add ih

/-- Pointwise evaluation of `torusVectorTrigPoly`. -/
@[simp, grind =]
theorem torusVectorTrigPoly_apply (S : Finset (Fin d → ℤ)) (c σ : (Fin d → ℤ) → E)
    (x : UnitAddTorus (Fin d)) :
    torusVectorTrigPoly S c σ x =
      ∑ k ∈ S, ((mFourier k x).re • c k - (mFourier k x).im • σ k) := by
  rfl

private theorem integrable_mFourier_vol (m : Fin d → ℤ) :
    Integrable (mFourier m) (volume : Measure (UnitAddTorus (Fin d))) :=
  (mFourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem integral_re_mFourier_vol (m : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), (mFourier m x).re) = if m = 0 then 1 else 0 := by
  have hcomm := Complex.reCLM.integral_comp_comm (integrable_mFourier_vol m)
  change (∫ x, (mFourier m x).re) = (∫ x, mFourier m x).re at hcomm
  rw [hcomm, TauCeti.UnitAddTorus.integral_mFourier]
  split_ifs <;> norm_num

private theorem integral_im_mFourier_vol (m : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), (mFourier m x).im) = 0 := by
  have hcomm := Complex.imCLM.integral_comp_comm (integrable_mFourier_vol m)
  change (∫ x, (mFourier m x).im) = (∫ x, mFourier m x).im at hcomm
  rw [hcomm, TauCeti.UnitAddTorus.integral_mFourier]
  split_ifs <;> norm_num

private theorem integrable_re_mFourier_vol (m : Fin d → ℤ) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ (mFourier m x).re) :=
  Complex.reCLM.integrable_comp (integrable_mFourier_vol m)

private theorem integrable_im_mFourier_vol (m : Fin d → ℤ) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ (mFourier m x).im) :=
  Complex.imCLM.integrable_comp (integrable_mFourier_vol m)

private theorem integral_re_neg_mul_re (n k : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), (mFourier (-n) x).re * (mFourier k x).re) =
      ((if k = n then (1 / 2 : ℝ) else 0) + (if k = -n then (1 / 2 : ℝ) else 0)) := by
  have hpt (x : UnitAddTorus (Fin d)) :
      (mFourier (-n) x).re * (mFourier k x).re =
        (1 / 2 : ℝ) * ((mFourier (k - n) x).re + (mFourier (k + n) x).re) := by
    have hsub : mFourier (k - n) x = mFourier k x * conj (mFourier n x) := by
      rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
    have hadd : mFourier (k + n) x = mFourier k x * mFourier n x := mFourier_add
    rw [mFourier_neg, conj_re, hsub, hadd]
    simp only [Complex.mul_re, conj_re, conj_im]
    ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_add (integrable_re_mFourier_vol _) (integrable_re_mFourier_vol _),
    integral_re_mFourier_vol, integral_re_mFourier_vol]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs <;> norm_num

private theorem integral_re_neg_mul_im (n k : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), (mFourier (-n) x).re * (mFourier k x).im) = 0 := by
  have hpt (x : UnitAddTorus (Fin d)) :
      (mFourier (-n) x).re * (mFourier k x).im =
        (1 / 2 : ℝ) * ((mFourier (k - n) x).im + (mFourier (k + n) x).im) := by
    have hsub : mFourier (k - n) x = mFourier k x * conj (mFourier n x) := by
      rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
    have hadd : mFourier (k + n) x = mFourier k x * mFourier n x := mFourier_add
    rw [mFourier_neg, conj_re, hsub, hadd]
    simp only [Complex.mul_im, conj_re, conj_im]
    ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_add (integrable_im_mFourier_vol _) (integrable_im_mFourier_vol _),
    integral_im_mFourier_vol, integral_im_mFourier_vol]
  norm_num

private theorem integral_im_neg_mul_re (n k : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), (mFourier (-n) x).im * (mFourier k x).re) = 0 := by
  have hpt (x : UnitAddTorus (Fin d)) :
      (mFourier (-n) x).im * (mFourier k x).re =
        -(1 / 2 : ℝ) * ((mFourier (n - k) x).im + (mFourier (n + k) x).im) := by
    have hsub : mFourier (n - k) x = mFourier n x * conj (mFourier k x) := by
      rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
    have hadd : mFourier (n + k) x = mFourier n x * mFourier k x := mFourier_add
    rw [mFourier_neg, conj_im, hsub, hadd]
    simp only [Complex.mul_im, conj_re, conj_im]
    ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_add (integrable_im_mFourier_vol _) (integrable_im_mFourier_vol _),
    integral_im_mFourier_vol, integral_im_mFourier_vol]
  norm_num

private theorem integral_im_neg_mul_im (n k : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), -((mFourier (-n) x).im * (mFourier k x).im)) =
      ((if k = n then (1 / 2 : ℝ) else 0) - (if k = -n then (1 / 2 : ℝ) else 0)) := by
  have hpt (x : UnitAddTorus (Fin d)) :
      -((mFourier (-n) x).im * (mFourier k x).im) =
        (1 / 2 : ℝ) * ((mFourier (k - n) x).re - (mFourier (k + n) x).re) := by
    have hsub : mFourier (k - n) x = mFourier k x * conj (mFourier n x) := by
      rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
    have hadd : mFourier (k + n) x = mFourier k x * mFourier n x := mFourier_add
    rw [mFourier_neg, conj_im, hsub, hadd]
    simp only [Complex.mul_re, conj_re, conj_im]
    ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_sub (integrable_re_mFourier_vol _) (integrable_re_mFourier_vol _),
    integral_re_mFourier_vol, integral_re_mFourier_vol]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs <;> norm_num

private theorem integrable_and_integral_finset_sum_torus {ι : Type*} (S : Finset ι)
    {f : ι → UnitAddTorus (Fin d) → E}
    (hf : ∀ k ∈ S, Integrable (f k) (volume : Measure (UnitAddTorus (Fin d)))) :
    Integrable (fun x ↦ ∑ k ∈ S, f k x) (volume : Measure (UnitAddTorus (Fin d))) ∧
      (∫ x : UnitAddTorus (Fin d), ∑ k ∈ S, f k x) =
        ∑ k ∈ S, ∫ x : UnitAddTorus (Fin d), f k x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      have ha_int : Integrable (f a) := hf a (Finset.mem_insert_self a S)
      obtain ⟨hS_int, hS_eq⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      have hfn : (fun x ↦ ∑ k ∈ insert a S, f k x) =
          fun x ↦ f a x + ∑ k ∈ S, f k x := funext fun x ↦ Finset.sum_insert ha
      rw [hfn]
      exact ⟨ha_int.add hS_int,
        by rw [integral_add ha_int hS_int, hS_eq, Finset.sum_insert ha]⟩

private theorem integral_finset_sum_torus {ι : Type*} (S : Finset ι)
    {f : ι → UnitAddTorus (Fin d) → E}
    (hf : ∀ k ∈ S, Integrable (f k) (volume : Measure (UnitAddTorus (Fin d)))) :
    (∫ x : UnitAddTorus (Fin d), ∑ k ∈ S, f k x) =
      ∑ k ∈ S, ∫ x : UnitAddTorus (Fin d), f k x :=
  (integrable_and_integral_finset_sum_torus S hf).2

variable [CompleteSpace E]

/-- **Cosine Fourier coefficients of a symmetric vector trigonometric polynomial**: if `-S = S` and
`c (-k) = c k` on `S`, then `torusCosCoeff (torusVectorTrigPoly S c σ) n` equals `c n` for `n ∈ S`
and `0` otherwise. -/
theorem torusCosCoeff_torusVectorTrigPoly {S : Finset (Fin d → ℤ)}
    (hS : ∀ k, -k ∈ S ↔ k ∈ S) (c σ : (Fin d → ℤ) → E)
    (hc : ∀ k ∈ S, c (-k) = c k) (n : Fin d → ℤ) :
    torusCosCoeff (torusVectorTrigPoly S c σ) n = if n ∈ S then c n else 0 := by
  rw [torusCosCoeff_def]
  have hint_term (k : Fin d → ℤ) :
      Integrable (fun x : UnitAddTorus (Fin d) ↦
        (mFourier (-n) x).re • ((mFourier k x).re • c k - (mFourier k x).im • σ k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact (Complex.continuous_re.comp (mFourier (-n)).continuous).smul
      (((Complex.continuous_re.comp (mFourier k).continuous).smul continuous_const).sub
        ((Complex.continuous_im.comp (mFourier k).continuous).smul continuous_const))
  have hsum_fn : (fun x : UnitAddTorus (Fin d) ↦
      (mFourier (-n) x).re • torusVectorTrigPoly S c σ x) =
      fun x ↦ ∑ k ∈ S,
        (mFourier (-n) x).re • ((mFourier k x).re • c k - (mFourier k x).im • σ k) := by
    ext x
    rw [torusVectorTrigPoly_apply, Finset.smul_sum]
  rw [hsum_fn, integral_finset_sum_torus S fun k _ ↦ hint_term k]
  have heval (k : Fin d → ℤ) :
      (∫ x : UnitAddTorus (Fin d),
        (mFourier (-n) x).re • ((mFourier k x).re • c k - (mFourier k x).im • σ k)) =
      ((if k = n then (1 / 2 : ℝ) else 0) + (if k = -n then (1 / 2 : ℝ) else 0)) • c k := by
    have h1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((mFourier (-n) x).re * (mFourier k x).re) • c k) :=
      ((Complex.continuous_re.comp (mFourier (-n)).continuous).mul
        (Complex.continuous_re.comp (mFourier k).continuous)).integrable_of_hasCompactSupport
          (.of_compactSpace _) |>.smul_const (c k)
    have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((mFourier (-n) x).re * (mFourier k x).im) • σ k) :=
      ((Complex.continuous_re.comp (mFourier (-n)).continuous).mul
        (Complex.continuous_im.comp (mFourier k).continuous)).integrable_of_hasCompactSupport
          (.of_compactSpace _) |>.smul_const (σ k)
    have hpt (x : UnitAddTorus (Fin d)) :
        (mFourier (-n) x).re • ((mFourier k x).re • c k - (mFourier k x).im • σ k) =
        ((mFourier (-n) x).re * (mFourier k x).re) • c k -
          ((mFourier (-n) x).re * (mFourier k x).im) • σ k := by
      rw [smul_sub, smul_smul, smul_smul]
    simp_rw [hpt]
    rw [integral_sub h1 h2, integral_smul_const, integral_smul_const,
      integral_re_neg_mul_re n k, integral_re_neg_mul_im n k, zero_smul, sub_zero]
  simp_rw [heval, add_smul, Finset.sum_add_distrib]
  have hs1 : (∑ k ∈ S, (if k = n then (1 / 2 : ℝ) else 0) • c k) =
      if n ∈ S then (1 / 2 : ℝ) • c n else 0 := by
    split_ifs with hn
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro hn'; exact absurd hn hn'
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
      simp [hkn]
  have hs2 : (∑ k ∈ S, (if k = -n then (1 / 2 : ℝ) else 0) • c k) =
      if n ∈ S then (1 / 2 : ℝ) • c n else 0 := by
    split_ifs with hn
    · have hnn : -n ∈ S := (hS n).2 hn
      rw [Finset.sum_eq_single (-n)]
      · simp [hc n hn]
      · intro k _ hkn; simp [hkn]
      · intro hn'; exact absurd hnn hn'
    · have hnn : -n ∉ S := mt (hS n).1 hn
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≠ -n := fun h ↦ hnn (h ▸ hk)
      simp [hkn]
  rw [hs1, hs2]
  by_cases hn : n ∈ S
  · simp only [hn, ↓reduceIte, ← add_smul]
    norm_num
  · simp [hn]

/-- **Sine Fourier coefficients of a symmetric vector trigonometric polynomial**: if `-S = S` and
`σ (-k) = -σ k` on `S`, then `torusSinCoeff (torusVectorTrigPoly S c σ) n` equals `σ n` for `n ∈ S`
and `0` otherwise. -/
theorem torusSinCoeff_torusVectorTrigPoly {S : Finset (Fin d → ℤ)}
    (hS : ∀ k, -k ∈ S ↔ k ∈ S) (c σ : (Fin d → ℤ) → E)
    (hσ : ∀ k ∈ S, σ (-k) = -σ k) (n : Fin d → ℤ) :
    torusSinCoeff (torusVectorTrigPoly S c σ) n = if n ∈ S then σ n else 0 := by
  rw [torusSinCoeff_def]
  have hint_term (k : Fin d → ℤ) :
      Integrable (fun x : UnitAddTorus (Fin d) ↦
        (mFourier (-n) x).im • ((mFourier k x).re • c k - (mFourier k x).im • σ k)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact (Complex.continuous_im.comp (mFourier (-n)).continuous).smul
      (((Complex.continuous_re.comp (mFourier k).continuous).smul continuous_const).sub
        ((Complex.continuous_im.comp (mFourier k).continuous).smul continuous_const))
  have hsum_fn : (fun x : UnitAddTorus (Fin d) ↦
      (mFourier (-n) x).im • torusVectorTrigPoly S c σ x) =
      fun x ↦ ∑ k ∈ S,
        (mFourier (-n) x).im • ((mFourier k x).re • c k - (mFourier k x).im • σ k) := by
    ext x
    rw [torusVectorTrigPoly_apply, Finset.smul_sum]
  rw [hsum_fn, integral_finset_sum_torus S fun k _ ↦ hint_term k]
  have heval (k : Fin d → ℤ) :
      (∫ x : UnitAddTorus (Fin d),
        (mFourier (-n) x).im • ((mFourier k x).re • c k - (mFourier k x).im • σ k)) =
      ((if k = n then (1 / 2 : ℝ) else 0) - (if k = -n then (1 / 2 : ℝ) else 0)) • σ k := by
    have h1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((mFourier (-n) x).im * (mFourier k x).re) • c k) :=
      ((Complex.continuous_im.comp (mFourier (-n)).continuous).mul
        (Complex.continuous_re.comp (mFourier k).continuous)).integrable_of_hasCompactSupport
          (.of_compactSpace _) |>.smul_const (c k)
    have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        (-((mFourier (-n) x).im * (mFourier k x).im)) • σ k) :=
      ((Complex.continuous_im.comp (mFourier (-n)).continuous).mul
        (Complex.continuous_im.comp (mFourier k).continuous)).neg.integrable_of_hasCompactSupport
          (.of_compactSpace _) |>.smul_const (σ k)
    have hpt (x : UnitAddTorus (Fin d)) :
        (mFourier (-n) x).im • ((mFourier k x).re • c k - (mFourier k x).im • σ k) =
        ((mFourier (-n) x).im * (mFourier k x).re) • c k +
          (-((mFourier (-n) x).im * (mFourier k x).im)) • σ k := by
      rw [smul_sub, smul_smul, smul_smul, neg_smul, sub_eq_add_neg]
    simp_rw [hpt]
    rw [integral_add h1 h2, integral_smul_const, integral_smul_const,
      integral_im_neg_mul_re n k, integral_im_neg_mul_im n k, zero_smul, zero_add]
  simp_rw [heval, sub_smul, Finset.sum_sub_distrib]
  have hs1 : (∑ k ∈ S, (if k = n then (1 / 2 : ℝ) else 0) • σ k) =
      if n ∈ S then (1 / 2 : ℝ) • σ n else 0 := by
    split_ifs with hn
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro hn'; exact absurd hn hn'
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
      simp [hkn]
  have hs2 : (∑ k ∈ S, (if k = -n then (1 / 2 : ℝ) else 0) • σ k) =
      if n ∈ S then -((1 / 2 : ℝ) • σ n) else 0 := by
    split_ifs with hn
    · have hnn : -n ∈ S := (hS n).2 hn
      rw [Finset.sum_eq_single (-n)]
      · simp [hσ n hn]
      · intro k _ hkn; simp [hkn]
      · intro hn'; exact absurd hnn hn'
    · have hnn : -n ∉ S := mt (hS n).1 hn
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≠ -n := fun h ↦ hnn (h ▸ hk)
      simp [hkn]
  rw [hs1, hs2]
  by_cases hn : n ∈ S
  · simp only [hn, ↓reduceIte, sub_neg_eq_add, ← add_smul]
    norm_num
  · simp [hn]

end TrigPoly

/-! ### 3. Orthogonal Box Fourier Projections on `TorusVectorL2 d E` -/

section L2BoxProj

/-- Continuous trigonometric polynomial representative of the symmetric box Fourier projection
$\mathcal{P}_K u$ of `u : TorusVectorL2 d E`. -/
def torusBoxFourierProjCont {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ) (u : TorusVectorL2 d E) : C(UnitAddTorus (Fin d), E) :=
  torusVectorTrigPoly (torusModeBox d K) (torusCosCoeff u) (torusSinCoeff u)

/-- Pointwise formula for `torusBoxFourierProjCont K u`. -/
@[simp, grind =]
theorem torusBoxFourierProjCont_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : ℕ) (u : TorusVectorL2 d E) (x : UnitAddTorus (Fin d)) :
    torusBoxFourierProjCont K u x =
      ∑ k ∈ torusModeBox d K,
        ((mFourier k x).re • torusCosCoeff u k - (mFourier k x).im • torusSinCoeff u k) := by
  rfl

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def torusBoxFourierProjRaw (K : ℕ) (u : TorusVectorL2 d E) : TorusVectorL2 d E :=
  ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ (torusBoxFourierProjCont K u)

private theorem torusCosCoeff_torusBoxFourierProjRaw (K : ℕ) (u : TorusVectorL2 d E)
    (k : Fin d → ℤ) :
    torusCosCoeff (torusBoxFourierProjRaw K u) k =
      if k ∈ torusModeBox d K then torusCosCoeff u k else 0 := by
  rw [torusBoxFourierProjRaw, torusCosCoeff_congr_ae
    (ContinuousMap.coeFn_toLp volume (torusBoxFourierProjCont K u))]
  exact torusCosCoeff_torusVectorTrigPoly (fun _ ↦ neg_mem_torusModeBox_iff) _ _
    (fun m _ ↦ torusCosCoeff_neg u m) k

private theorem torusSinCoeff_torusBoxFourierProjRaw (K : ℕ) (u : TorusVectorL2 d E)
    (k : Fin d → ℤ) :
    torusSinCoeff (torusBoxFourierProjRaw K u) k =
      if k ∈ torusModeBox d K then torusSinCoeff u k else 0 := by
  rw [torusBoxFourierProjRaw, torusSinCoeff_congr_ae
    (ContinuousMap.coeFn_toLp volume (torusBoxFourierProjCont K u))]
  exact torusSinCoeff_torusVectorTrigPoly (fun _ ↦ neg_mem_torusModeBox_iff) _ _
    (fun m _ ↦ torusSinCoeff_neg u m) k

private theorem norm_torusBoxFourierProjRaw_le (K : ℕ) (u : TorusVectorL2 d E) :
    ‖torusBoxFourierProjRaw K u‖ ≤ ‖u‖ := by
  have hsq : ‖torusBoxFourierProjRaw K u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq_torusCoeff (torusBoxFourierProjRaw K u))
      (hasSum_norm_sq_torusCoeff u)
    rw [torusCosCoeff_torusBoxFourierProjRaw, torusSinCoeff_torusBoxFourierProjRaw]
    by_cases hk : k ∈ torusModeBox d K
    · simp [hk]
    · simp only [hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, add_zero]
      positivity
  nlinarith [norm_nonneg (torusBoxFourierProjRaw K u), norm_nonneg u]

/-- **Orthogonal box Fourier projection** $\mathcal{P}_K \colon L^2(\mathbb{T}^d; E) \to
L^2(\mathbb{T}^d; E)$ truncating real Fourier modes to `torusModeBox d K`. -/
def torusBoxFourierProjL2 (K : ℕ) : TorusVectorL2 d E →L[ℝ] TorusVectorL2 d E :=
  LinearMap.mkContinuous
    { toFun := torusBoxFourierProjRaw K
      map_add' := fun u v ↦ eq_of_torusCoeff_eq
        (fun k ↦ by
          rw [torusCosCoeff_lp_add, torusCosCoeff_torusBoxFourierProjRaw,
            torusCosCoeff_torusBoxFourierProjRaw, torusCosCoeff_torusBoxFourierProjRaw,
            torusCosCoeff_lp_add]
          by_cases hk : k ∈ torusModeBox d K <;> simp [hk])
        (fun k ↦ by
          rw [torusSinCoeff_lp_add, torusSinCoeff_torusBoxFourierProjRaw,
            torusSinCoeff_torusBoxFourierProjRaw, torusSinCoeff_torusBoxFourierProjRaw,
            torusSinCoeff_lp_add]
          by_cases hk : k ∈ torusModeBox d K <;> simp [hk])
      map_smul' := fun c u ↦ eq_of_torusCoeff_eq
        (fun k ↦ by
          rw [RingHom.id_apply, torusCosCoeff_lp_smul, torusCosCoeff_torusBoxFourierProjRaw,
            torusCosCoeff_torusBoxFourierProjRaw, torusCosCoeff_lp_smul]
          by_cases hk : k ∈ torusModeBox d K <;> simp [hk])
        (fun k ↦ by
          rw [RingHom.id_apply, torusSinCoeff_lp_smul, torusSinCoeff_torusBoxFourierProjRaw,
            torusSinCoeff_torusBoxFourierProjRaw, torusSinCoeff_lp_smul]
          by_cases hk : k ∈ torusModeBox d K <;> simp [hk]) }
    1 fun u ↦ by rw [one_mul]; exact norm_torusBoxFourierProjRaw_le K u

/-- `torusBoxFourierProjL2 K u` agrees almost everywhere with the continuous trigonometric
polynomial `torusBoxFourierProjCont K u`. -/
theorem coeFn_torusBoxFourierProjL2 (K : ℕ) (u : TorusVectorL2 d E) :
    (torusBoxFourierProjL2 K u : UnitAddTorus (Fin d) → E) =ᵐ[volume]
      torusBoxFourierProjCont K u :=
  ContinuousMap.coeFn_toLp volume (torusBoxFourierProjCont K u)

/-- Cosine Fourier coefficients of `torusBoxFourierProjL2 K u`. -/
@[simp, grind =]
theorem torusCosCoeff_torusBoxFourierProjL2 (K : ℕ) (u : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusCosCoeff (torusBoxFourierProjL2 K u) k =
      if k ∈ torusModeBox d K then torusCosCoeff u k else 0 :=
  torusCosCoeff_torusBoxFourierProjRaw K u k

/-- Sine Fourier coefficients of `torusBoxFourierProjL2 K u`. -/
@[simp, grind =]
theorem torusSinCoeff_torusBoxFourierProjL2 (K : ℕ) (u : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusSinCoeff (torusBoxFourierProjL2 K u) k =
      if k ∈ torusModeBox d K then torusSinCoeff u k else 0 :=
  torusSinCoeff_torusBoxFourierProjRaw K u k

/-- Norm contractivity `‖torusBoxFourierProjL2 K u‖ ≤ ‖u‖`. -/
theorem norm_torusBoxFourierProjL2_le (K : ℕ) (u : TorusVectorL2 d E) :
    ‖torusBoxFourierProjL2 K u‖ ≤ ‖u‖ :=
  norm_torusBoxFourierProjRaw_le K u

/-- Operator norm bound `‖torusBoxFourierProjL2 K‖ ≤ 1`. -/
theorem opNorm_torusBoxFourierProjL2_le (K : ℕ) :
    ‖torusBoxFourierProjL2 (d := d) (E := E) K‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_torusBoxFourierProjL2_le K u

/-- Pointwise absorption `torusBoxFourierProjL2 K₁ (torusBoxFourierProjL2 K₂ u) =
torusBoxFourierProjL2 K₁ u` for `K₁ ≤ K₂`. -/
theorem torusBoxFourierProjL2_apply_of_le {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) (u : TorusVectorL2 d E) :
    torusBoxFourierProjL2 K₁ (torusBoxFourierProjL2 K₂ u) = torusBoxFourierProjL2 K₁ u := by
  refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_torusBoxFourierProjL2, torusCosCoeff_torusBoxFourierProjL2]
    by_cases hk : k ∈ torusModeBox d K₁
    · simp [hk, torusModeBox_mono h hk]
    · simp [hk]
  · rw [torusSinCoeff_torusBoxFourierProjL2, torusSinCoeff_torusBoxFourierProjL2]
    by_cases hk : k ∈ torusModeBox d K₁
    · simp [hk, torusModeBox_mono h hk]
    · simp [hk]

/-- Absorption law `torusBoxFourierProjL2 K₁ ∘ torusBoxFourierProjL2 K₂ = torusBoxFourierProjL2 K₁`
for `K₁ ≤ K₂`. -/
theorem torusBoxFourierProjL2_comp_of_le {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    (torusBoxFourierProjL2 (d := d) (E := E) K₁).comp
        (torusBoxFourierProjL2 (d := d) (E := E) K₂) =
      torusBoxFourierProjL2 (d := d) (E := E) K₁ := by
  ext u : 1
  exact torusBoxFourierProjL2_apply_of_le h u

/-- Pointwise reverse absorption `torusBoxFourierProjL2 K₂ (torusBoxFourierProjL2 K₁ u) =
torusBoxFourierProjL2 K₁ u` for `K₁ ≤ K₂`. -/
theorem torusBoxFourierProjL2_apply_of_ge {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) (u : TorusVectorL2 d E) :
    torusBoxFourierProjL2 K₂ (torusBoxFourierProjL2 K₁ u) = torusBoxFourierProjL2 K₁ u := by
  refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_torusBoxFourierProjL2, torusCosCoeff_torusBoxFourierProjL2]
    by_cases hk : k ∈ torusModeBox d K₁
    · simp [hk, torusModeBox_mono h hk]
    · by_cases hk2 : k ∈ torusModeBox d K₂ <;> simp [hk, hk2]
  · rw [torusSinCoeff_torusBoxFourierProjL2, torusSinCoeff_torusBoxFourierProjL2]
    by_cases hk : k ∈ torusModeBox d K₁
    · simp [hk, torusModeBox_mono h hk]
    · by_cases hk2 : k ∈ torusModeBox d K₂ <;> simp [hk, hk2]

/-- Reverse absorption law
`torusBoxFourierProjL2 K₂ ∘ torusBoxFourierProjL2 K₁ = torusBoxFourierProjL2 K₁` for `K₁ ≤ K₂`. -/
theorem torusBoxFourierProjL2_comp_of_ge {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    (torusBoxFourierProjL2 (d := d) (E := E) K₂).comp
        (torusBoxFourierProjL2 (d := d) (E := E) K₁) =
      torusBoxFourierProjL2 (d := d) (E := E) K₁ := by
  ext u : 1
  exact torusBoxFourierProjL2_apply_of_ge h u

/-- Idempotence of `torusBoxFourierProjL2 K`. -/
@[simp, grind =]
theorem torusBoxFourierProjL2_idem (K : ℕ) (u : TorusVectorL2 d E) :
    torusBoxFourierProjL2 K (torusBoxFourierProjL2 K u) = torusBoxFourierProjL2 K u :=
  torusBoxFourierProjL2_apply_of_le le_rfl u

/-- Self-adjointness of `torusBoxFourierProjL2 K` on `TorusVectorL2 d E`. -/
theorem inner_torusBoxFourierProjL2_self_adjoint (K : ℕ) (u v : TorusVectorL2 d E) :
    ⟪torusBoxFourierProjL2 K u, v⟫_ℝ = ⟪u, torusBoxFourierProjL2 K v⟫_ℝ := by
  refine (hasSum_inner_torusCoeff (torusBoxFourierProjL2 K u) v).unique ?_
  refine (hasSum_inner_torusCoeff u (torusBoxFourierProjL2 K v)).congr_fun fun k ↦ ?_
  rw [torusCosCoeff_torusBoxFourierProjL2, torusSinCoeff_torusBoxFourierProjL2,
    torusCosCoeff_torusBoxFourierProjL2, torusSinCoeff_torusBoxFourierProjL2]
  by_cases hk : k ∈ torusModeBox d K <;> simp [hk]

/-- Finite Plancherel formula for `‖torusBoxFourierProjL2 K u‖ ^ 2`. -/
theorem norm_sq_torusBoxFourierProjL2_eq_sum (K : ℕ) (u : TorusVectorL2 d E) :
    ‖torusBoxFourierProjL2 K u‖ ^ 2 =
      ∑ k ∈ torusModeBox d K, (‖torusCosCoeff u k‖ ^ 2 + ‖torusSinCoeff u k‖ ^ 2) := by
  refine (hasSum_norm_sq_torusCoeff (torusBoxFourierProjL2 K u)).unique ?_
  have h : HasSum
      (fun k : Fin d → ℤ ↦
        if k ∈ torusModeBox d K then ‖torusCosCoeff u k‖ ^ 2 + ‖torusSinCoeff u k‖ ^ 2 else 0)
      (∑ k ∈ torusModeBox d K,
        if k ∈ torusModeBox d K then ‖torusCosCoeff u k‖ ^ 2 + ‖torusSinCoeff u k‖ ^ 2 else 0) :=
    hasSum_sum_of_ne_finset_zero (s := torusModeBox d K) (fun k hk ↦ by simp [hk])
  rw [Finset.sum_ite_mem, Finset.inter_self] at h
  refine h.congr_fun fun k ↦ ?_
  rw [torusCosCoeff_torusBoxFourierProjL2, torusSinCoeff_torusBoxFourierProjL2]
  by_cases hk : k ∈ torusModeBox d K <;> simp [hk]

/-- Pythagorean norm-squared decomposition for `torusBoxFourierProjL2 K`. -/
theorem norm_sq_eq_torusBoxFourierProjL2_add_sub (K : ℕ) (u : TorusVectorL2 d E) :
    ‖u‖ ^ 2 = ‖torusBoxFourierProjL2 K u‖ ^ 2 + ‖u - torusBoxFourierProjL2 K u‖ ^ 2 := by
  have h1 := hasSum_norm_sq_torusCoeff (torusBoxFourierProjL2 K u)
  have h2 := hasSum_norm_sq_torusCoeff (u - torusBoxFourierProjL2 K u)
  refine (hasSum_norm_sq_torusCoeff u).unique ((h1.add h2).congr_fun fun k ↦ ?_)
  rw [torusCosCoeff_lp_sub, torusSinCoeff_lp_sub, torusCosCoeff_torusBoxFourierProjL2,
    torusSinCoeff_torusBoxFourierProjL2]
  by_cases hk : k ∈ torusModeBox d K <;> simp [hk]

end L2BoxProj

/-! ### 4. Sobolev Box Projections, Bernstein Lifting, Tail Decay, and Strong Approximation -/

namespace PeriodicVectorSobolev

section SobolevBoxProj

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every box-projected field `torusBoxFourierProjL2 K u` belongs to $H^s(\mathbb{T}^d; E)$ for
all `s : ℝ` because its Fourier support is finite. -/
theorem memPeriodicVectorSobolev_torusBoxFourierProjL2 (s : ℝ) (K : ℕ) (u : TorusVectorL2 d E) :
    MemPeriodicVectorSobolev s (torusBoxFourierProjL2 K u) := by
  rw [memPeriodicVectorSobolev_iff]
  refine summable_of_ne_finset_zero (s := torusModeBox d K) fun k hk ↦ ?_
  simp [hk]

/-- **Orthogonal box Fourier projection** $\mathcal{P}_K^{(s)} \colon H^s(\mathbb{T}^d; E) \to
H^s(\mathbb{T}^d; E)$ for any `s : ℝ`. -/
def boxFourierProj {s : ℝ} (K : ℕ) :
    PeriodicVectorSobolev d s E →L[ℝ] PeriodicVectorSobolev d s E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨torusBoxFourierProjL2 K u.val,
        memPeriodicVectorSobolev_torusBoxFourierProjL2 s K u.val⟩
      map_add' := fun u v ↦
        PeriodicVectorSobolev.ext (map_add (torusBoxFourierProjL2 K) u.val v.val)
      map_smul' := fun c u ↦
        PeriodicVectorSobolev.ext (map_smul (torusBoxFourierProjL2 K) c u.val) }
    1 fun u ↦ by
      rw [one_mul]
      let w : PeriodicVectorSobolev d s E :=
        ⟨torusBoxFourierProjL2 K u.val, memPeriodicVectorSobolev_torusBoxFourierProjL2 s K u.val⟩
      have hsq : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq w) (hasSum_norm_sq u)
        dsimp only [w]
        rw [torusCosCoeff_torusBoxFourierProjL2, torusSinCoeff_torusBoxFourierProjL2]
        by_cases hk : k ∈ torusModeBox d K
        · simp [hk]
        · simp only [hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero]
          exact mul_nonneg (one_add_torusFreqSq_rpow_pos s k).le (by positivity)
      change ‖w‖ ≤ ‖u‖
      nlinarith [norm_nonneg w, norm_nonneg u]

/-- Underlying `L²` value of `boxFourierProj K u`. -/
@[simp, grind =]
theorem val_boxFourierProj {s : ℝ} (K : ℕ) (u : PeriodicVectorSobolev d s E) :
    (boxFourierProj K u).val = torusBoxFourierProjL2 K u.val := by
  rfl

/-- Cosine Fourier coefficients of `boxFourierProj K u`. -/
@[grind =]
theorem torusCosCoeff_boxFourierProj {s : ℝ} (K : ℕ) (u : PeriodicVectorSobolev d s E)
    (k : Fin d → ℤ) :
    torusCosCoeff (boxFourierProj K u).val k =
      if k ∈ torusModeBox d K then torusCosCoeff u.val k else 0 :=
  torusCosCoeff_torusBoxFourierProjL2 K u.val k

/-- Sine Fourier coefficients of `boxFourierProj K u`. -/
@[grind =]
theorem torusSinCoeff_boxFourierProj {s : ℝ} (K : ℕ) (u : PeriodicVectorSobolev d s E)
    (k : Fin d → ℤ) :
    torusSinCoeff (boxFourierProj K u).val k =
      if k ∈ torusModeBox d K then torusSinCoeff u.val k else 0 :=
  torusSinCoeff_torusBoxFourierProjL2 K u.val k

/-- Contractivity `‖boxFourierProj K u‖ ≤ ‖u‖` on `PeriodicVectorSobolev d s E`. -/
theorem norm_boxFourierProj_le {s : ℝ} (K : ℕ) (u : PeriodicVectorSobolev d s E) :
    ‖boxFourierProj K u‖ ≤ ‖u‖ := by
  have hsq : ‖boxFourierProj K u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (boxFourierProj K u)) (hasSum_norm_sq u)
    rw [torusCosCoeff_boxFourierProj, torusSinCoeff_boxFourierProj]
    by_cases hk : k ∈ torusModeBox d K
    · simp [hk]
    · simp only [hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero]
      exact mul_nonneg (one_add_torusFreqSq_rpow_pos s k).le (by positivity)
  nlinarith [norm_nonneg (boxFourierProj K u), norm_nonneg u]

/-- Operator norm bound `‖boxFourierProj K‖ ≤ 1`. -/
theorem opNorm_boxFourierProj_le {s : ℝ} (K : ℕ) :
    ‖boxFourierProj (d := d) (s := s) (E := E) K‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_boxFourierProj_le K u

/-- Pointwise absorption `boxFourierProj K₁ (boxFourierProj K₂ u) = boxFourierProj K₁ u` for
`K₁ ≤ K₂`. -/
theorem boxFourierProj_apply_of_le {s : ℝ} {K₁ K₂ : ℕ} (h : K₁ ≤ K₂)
    (u : PeriodicVectorSobolev d s E) :
    boxFourierProj K₁ (boxFourierProj K₂ u) = boxFourierProj K₁ u :=
  PeriodicVectorSobolev.ext (torusBoxFourierProjL2_apply_of_le h u.val)

/-- Absorption law `boxFourierProj K₁ ∘ boxFourierProj K₂ = boxFourierProj K₁` for `K₁ ≤ K₂`. -/
theorem boxFourierProj_comp_of_le {s : ℝ} {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    (boxFourierProj (d := d) (s := s) (E := E) K₁).comp
        (boxFourierProj (d := d) (s := s) (E := E) K₂) =
      boxFourierProj (d := d) (s := s) (E := E) K₁ := by
  ext u : 1
  exact boxFourierProj_apply_of_le h u

/-- Pointwise reverse absorption `boxFourierProj K₂ (boxFourierProj K₁ u) = boxFourierProj K₁ u`
for `K₁ ≤ K₂`. -/
theorem boxFourierProj_apply_of_ge {s : ℝ} {K₁ K₂ : ℕ} (h : K₁ ≤ K₂)
    (u : PeriodicVectorSobolev d s E) :
    boxFourierProj K₂ (boxFourierProj K₁ u) = boxFourierProj K₁ u :=
  PeriodicVectorSobolev.ext (torusBoxFourierProjL2_apply_of_ge h u.val)

/-- Reverse absorption law `boxFourierProj K₂ ∘ boxFourierProj K₁ = boxFourierProj K₁` for
`K₁ ≤ K₂`. -/
theorem boxFourierProj_comp_of_ge {s : ℝ} {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    (boxFourierProj (d := d) (s := s) (E := E) K₂).comp
        (boxFourierProj (d := d) (s := s) (E := E) K₁) =
      boxFourierProj (d := d) (s := s) (E := E) K₁ := by
  ext u : 1
  exact boxFourierProj_apply_of_ge h u

/-- Idempotence of `boxFourierProj K`. -/
@[simp, grind =]
theorem boxFourierProj_idem {s : ℝ} (K : ℕ) (u : PeriodicVectorSobolev d s E) :
    boxFourierProj K (boxFourierProj K u) = boxFourierProj K u :=
  boxFourierProj_apply_of_le le_rfl u

/-- Self-adjointness of `boxFourierProj K` with respect to the $H^s$ inner product. -/
theorem inner_boxFourierProj_self_adjoint {s : ℝ} (K : ℕ)
    (u v : PeriodicVectorSobolev d s E) :
    ⟪boxFourierProj K u, v⟫_ℝ = ⟪u, boxFourierProj K v⟫_ℝ := by
  refine (hasSum_inner (boxFourierProj K u) v).unique ?_
  refine (hasSum_inner u (boxFourierProj K v)).congr_fun fun k ↦ ?_
  rw [torusCosCoeff_boxFourierProj, torusSinCoeff_boxFourierProj,
    torusCosCoeff_boxFourierProj, torusSinCoeff_boxFourierProj]
  by_cases hk : k ∈ torusModeBox d K <;> simp [hk]

/-- Finite weighted sum formula for `‖boxFourierProj K u‖ ^ 2`. -/
theorem norm_sq_boxFourierProj_eq_sum {s : ℝ} (K : ℕ) (u : PeriodicVectorSobolev d s E) :
    ‖boxFourierProj K u‖ ^ 2 =
      ∑ k ∈ torusModeBox d K,
        (1 + torusFreqSq k) ^ s * (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) := by
  refine (hasSum_norm_sq (boxFourierProj K u)).unique ?_
  have h : HasSum
      (fun k : Fin d → ℤ ↦
        if k ∈ torusModeBox d K then
          (1 + torusFreqSq k) ^ s * (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2)
        else 0)
      (∑ k ∈ torusModeBox d K,
        if k ∈ torusModeBox d K then
          (1 + torusFreqSq k) ^ s * (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2)
        else 0) :=
    hasSum_sum_of_ne_finset_zero (s := torusModeBox d K) (fun k hk ↦ by simp [hk])
  rw [Finset.sum_ite_mem, Finset.inter_self] at h
  refine h.congr_fun fun k ↦ ?_
  rw [torusCosCoeff_boxFourierProj, torusSinCoeff_boxFourierProj]
  by_cases hk : k ∈ torusModeBox d K <;> simp [hk]

/-- Pythagorean norm-squared decomposition for `boxFourierProj K` on $H^s(\mathbb{T}^d; E)$. -/
theorem norm_sq_eq_boxFourierProj_add_sub {s : ℝ} (K : ℕ) (u : PeriodicVectorSobolev d s E) :
    ‖u‖ ^ 2 = ‖boxFourierProj K u‖ ^ 2 + ‖u - boxFourierProj K u‖ ^ 2 := by
  have h1 := hasSum_norm_sq (boxFourierProj K u)
  have h2 := hasSum_norm_sq (u - boxFourierProj K u)
  refine (hasSum_norm_sq u).unique ((h1.add h2).congr_fun fun k ↦ ?_)
  rw [val_sub, torusCosCoeff_lp_sub, torusSinCoeff_lp_sub, torusCosCoeff_boxFourierProj,
    torusSinCoeff_boxFourierProj]
  by_cases hk : k ∈ torusModeBox d K <;> simp [hk]

/-- `boxFourierProj K` commutes with `toLower h`. -/
theorem toLower_boxFourierProj {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (K : ℕ)
    (u : PeriodicVectorSobolev d s₂ E) :
    toLower h (boxFourierProj K u) = boxFourierProj K (toLower h u) := by
  apply PeriodicVectorSobolev.ext
  rw [val_toLower, val_boxFourierProj, val_boxFourierProj, val_toLower]

/-- **Finite-mode Bernstein Sobolev lifting** from $H^{s_1}(\mathbb{T}^d; E)$ into
$H^{s_2}(\mathbb{T}^d; E)$ (`s₁ ≤ s₂`) via `boxFourierProj K`. -/
def boxFourierLiftSobolev {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (K : ℕ) :
    PeriodicVectorSobolev d s₁ E →L[ℝ] PeriodicVectorSobolev d s₂ E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨torusBoxFourierProjL2 K u.val,
        memPeriodicVectorSobolev_torusBoxFourierProjL2 s₂ K u.val⟩
      map_add' := fun u v ↦
        PeriodicVectorSobolev.ext (map_add (torusBoxFourierProjL2 K) u.val v.val)
      map_smul' := fun c u ↦
        PeriodicVectorSobolev.ext (map_smul (torusBoxFourierProjL2 K) c u.val) }
    ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ ((s₂ - s₁) / 2)) fun u ↦ by
      let w : PeriodicVectorSobolev d s₂ E :=
        ⟨torusBoxFourierProjL2 K u.val, memPeriodicVectorSobolev_torusBoxFourierProjL2 s₂ K u.val⟩
      let C : ℝ := (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ ((s₂ - s₁) / 2)
      have hC0 : 0 ≤ C := (Real.rpow_pos_of_pos (by positivity) _).le
      have hsq : ‖w‖ ^ 2 ≤ C ^ 2 * ‖boxFourierProj K u‖ ^ 2 := by
        have hC2 : C ^ 2 = (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ (s₂ - s₁) := by
          dsimp only [C]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        have hw : ‖w‖ ^ 2 = ∑ k ∈ torusModeBox d K,
            (1 + torusFreqSq k) ^ s₂ *
              (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) := by
          have heq := norm_sq_boxFourierProj_eq_sum (s := s₂) K w
          have hidem : boxFourierProj K w = w := PeriodicVectorSobolev.ext
            (torusBoxFourierProjL2_idem K u.val)
          rw [hidem] at heq
          rw [heq]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          dsimp only [w]
          simp only [torusCosCoeff_torusBoxFourierProjL2, torusSinCoeff_torusBoxFourierProjL2, hk,
            ↓reduceIte]
        rw [hw, norm_sq_boxFourierProj_eq_sum, hC2, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hsplit : (1 + torusFreqSq k) ^ s₂ =
            (1 + torusFreqSq k) ^ (s₂ - s₁) * (1 + torusFreqSq k) ^ s₁ := by
          rw [← Real.rpow_add (one_add_torusFreqSq_pos k)]
          congr 1; ring
        have hbd : (1 + torusFreqSq k) ^ (s₂ - s₁) ≤
            (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ (s₂ - s₁) :=
          Real.rpow_le_rpow (one_add_torusFreqSq_pos k).le
            (one_add_torusFreqSq_le_of_mem_torusModeBox hk) (sub_nonneg.2 h)
        rw [hsplit, mul_assoc]
        exact mul_le_mul_of_nonneg_right hbd
          (mul_nonneg (one_add_torusFreqSq_rpow_pos s₁ k).le (by positivity))
      have hle1 : ‖w‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow]
        exact hsq.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_boxFourierProj_le K u) 2) (sq_nonneg C))
      change ‖w‖ ≤ C * ‖u‖
      nlinarith [norm_nonneg w, mul_nonneg hC0 (norm_nonneg u)]

/-- Underlying `L²` value of `boxFourierLiftSobolev h K u`. -/
@[simp, grind =]
theorem val_boxFourierLiftSobolev {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (K : ℕ)
    (u : PeriodicVectorSobolev d s₁ E) :
    (boxFourierLiftSobolev h K u).val = torusBoxFourierProjL2 K u.val := by
  rfl

/-- **Sharp Bernstein inequality** on `boxFourierLiftSobolev`:
`‖boxFourierLiftSobolev h K u‖ ≤ (1 + d K^2)^{(s₂ - s₁)/2} ‖boxFourierProj K u‖`. -/
theorem norm_boxFourierLiftSobolev_le_proj {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (K : ℕ)
    (u : PeriodicVectorSobolev d s₁ E) :
    ‖boxFourierLiftSobolev h K u‖ ≤
      (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ ((s₂ - s₁) / 2) * ‖boxFourierProj K u‖ := by
  let C : ℝ := (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ ((s₂ - s₁) / 2)
  have hC0 : 0 ≤ C := (Real.rpow_pos_of_pos (by positivity) _).le
  have hsq : ‖boxFourierLiftSobolev h K u‖ ^ 2 ≤ (C * ‖boxFourierProj K u‖) ^ 2 := by
    rw [mul_pow]
    have hC2 : C ^ 2 = (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ (s₂ - s₁) := by
      dsimp only [C]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hw : ‖boxFourierLiftSobolev h K u‖ ^ 2 = ∑ k ∈ torusModeBox d K,
        (1 + torusFreqSq k) ^ s₂ *
          (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) := by
      have heq := norm_sq_boxFourierProj_eq_sum (s := s₂) K (boxFourierLiftSobolev h K u)
      have hidem : boxFourierProj K (boxFourierLiftSobolev h K u) =
          boxFourierLiftSobolev h K u :=
        PeriodicVectorSobolev.ext (torusBoxFourierProjL2_idem K u.val)
      rw [hidem] at heq
      rw [heq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [val_boxFourierLiftSobolev, torusCosCoeff_torusBoxFourierProjL2,
        torusSinCoeff_torusBoxFourierProjL2, hk, ↓reduceIte]
    rw [hw, norm_sq_boxFourierProj_eq_sum, hC2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hsplit : (1 + torusFreqSq k) ^ s₂ =
        (1 + torusFreqSq k) ^ (s₂ - s₁) * (1 + torusFreqSq k) ^ s₁ := by
      rw [← Real.rpow_add (one_add_torusFreqSq_pos k)]
      congr 1; ring
    have hbd : (1 + torusFreqSq k) ^ (s₂ - s₁) ≤
        (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ (s₂ - s₁) :=
      Real.rpow_le_rpow (one_add_torusFreqSq_pos k).le
        (one_add_torusFreqSq_le_of_mem_torusModeBox hk) (sub_nonneg.2 h)
    rw [hsplit, mul_assoc]
    exact mul_le_mul_of_nonneg_right hbd
      (mul_nonneg (one_add_torusFreqSq_rpow_pos s₁ k).le (by positivity))
  nlinarith [norm_nonneg (boxFourierLiftSobolev h K u),
    mul_nonneg hC0 (norm_nonneg (boxFourierProj K u))]

/-- Bernstein inequality `‖boxFourierLiftSobolev h K u‖ ≤ (1 + d K^2)^{(s₂ - s₁)/2} ‖u‖`. -/
theorem norm_boxFourierLiftSobolev_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (K : ℕ)
    (u : PeriodicVectorSobolev d s₁ E) :
    ‖boxFourierLiftSobolev h K u‖ ≤
      (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ ((s₂ - s₁) / 2) * ‖u‖ :=
  (norm_boxFourierLiftSobolev_le_proj h K u).trans
    (mul_le_mul_of_nonneg_left (norm_boxFourierProj_le K u)
      (Real.rpow_pos_of_pos (by positivity) _).le)

/-- **Finite-mode Bernstein lifting** $\mathcal{L}_{K, s} \colon L^2(\mathbb{T}^d; E) \to
H^s(\mathbb{T}^d; E)$ for `0 ≤ s`. -/
def boxFourierLift {s : ℝ} (hs : 0 ≤ s) (K : ℕ) :
    TorusVectorL2 d E →L[ℝ] PeriodicVectorSobolev d s E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ boxFourierLiftSobolev hs K (equivL2Zero.symm u)
      map_add' := fun u v ↦ by rw [map_add, map_add]
      map_smul' := fun c u ↦ by rw [map_smul, map_smul]; rfl }
    ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ (s / 2)) fun u ↦ by
      have h1 := norm_boxFourierLiftSobolev_le hs K (equivL2Zero.symm u)
      rw [sub_zero, LinearIsometryEquiv.norm_map] at h1
      exact h1

/-- Underlying `L²` value of `boxFourierLift hs K u`. -/
@[simp, grind =]
theorem val_boxFourierLift {s : ℝ} (hs : 0 ≤ s) (K : ℕ) (u : TorusVectorL2 d E) :
    (boxFourierLift hs K u).val = torusBoxFourierProjL2 K u := by
  change (boxFourierLiftSobolev hs K (equivL2Zero.symm u)).val = torusBoxFourierProjL2 K u
  rw [val_boxFourierLiftSobolev, val_equivL2Zero_symm]

/-- **Bernstein $L^2 \to H^s$ inequality** (`0 ≤ s`):
`‖boxFourierLift hs K u‖ ≤ (1 + d K^2)^{s/2} ‖torusBoxFourierProjL2 K u‖`. -/
theorem norm_boxFourierLift_le_proj {s : ℝ} (hs : 0 ≤ s) (K : ℕ) (u : TorusVectorL2 d E) :
    ‖boxFourierLift hs K u‖ ≤
      (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ (s / 2) * ‖torusBoxFourierProjL2 K u‖ := by
  have h1 := norm_boxFourierLiftSobolev_le_proj hs K (equivL2Zero.symm u)
  have hnorm : ‖boxFourierProj K (equivL2Zero.symm u)‖ = ‖torusBoxFourierProjL2 K u‖ := by
    simpa only [equivL2Zero_apply, val_boxFourierProj, val_equivL2Zero_symm] using
      (equivL2Zero.norm_map (boxFourierProj K (equivL2Zero.symm u))).symm
  rw [sub_zero, hnorm] at h1
  exact h1

/-- **Bernstein $L^2 \to H^s$ inequality** (`0 ≤ s`):
`‖boxFourierLift hs K u‖ ≤ (1 + d K^2)^{s/2} ‖u‖`. -/
theorem norm_boxFourierLift_le {s : ℝ} (hs : 0 ≤ s) (K : ℕ) (u : TorusVectorL2 d E) :
    ‖boxFourierLift hs K u‖ ≤ (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ (s / 2) * ‖u‖ :=
  (norm_boxFourierLift_le_proj hs K u).trans
    (mul_le_mul_of_nonneg_left (norm_torusBoxFourierProjL2_le K u)
      (Real.rpow_pos_of_pos (by positivity) _).le)

/-- **High-frequency tail decay** (`s₁ ≤ s₂`):
`‖toLower h u - boxFourierProj K (toLower h u)‖ ≤
  (1 + K^2)^{-(s₂ - s₁)/2} ‖u - boxFourierProj K u‖`. -/
theorem norm_sub_boxFourierProj_le_of_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (K : ℕ)
    (u : PeriodicVectorSobolev d s₂ E) :
    ‖toLower h u - boxFourierProj K (toLower h u)‖ ≤
      (1 + (K : ℝ) ^ 2) ^ (-(s₂ - s₁) / 2) * ‖u - boxFourierProj K u‖ := by
  let C : ℝ := (1 + (K : ℝ) ^ 2) ^ (-(s₂ - s₁) / 2)
  have hC0 : 0 ≤ C := (Real.rpow_pos_of_pos (by positivity) _).le
  have hC2 : C ^ 2 = (1 + (K : ℝ) ^ 2) ^ (-(s₂ - s₁)) := by
    dsimp only [C]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hsq : ‖toLower h u - boxFourierProj K (toLower h u)‖ ^ 2 ≤
      (C * ‖u - boxFourierProj K u‖) ^ 2 := by
    rw [mul_pow, hC2]
    refine hasSum_le (fun k ↦ ?_)
      (hasSum_norm_sq (toLower h u - boxFourierProj K (toLower h u)))
      ((hasSum_norm_sq (u - boxFourierProj K u)).mul_left ((1 + (K : ℝ) ^ 2) ^ (-(s₂ - s₁))))
    rw [val_sub, val_sub, val_toLower, torusCosCoeff_lp_sub, torusSinCoeff_lp_sub,
      torusCosCoeff_lp_sub, torusSinCoeff_lp_sub, torusCosCoeff_boxFourierProj,
      torusSinCoeff_boxFourierProj, torusCosCoeff_boxFourierProj, torusSinCoeff_boxFourierProj,
      val_toLower]
    by_cases hk : k ∈ torusModeBox d K
    · simp [hk]
    · simp only [hk, ↓reduceIte, sub_zero]
      have hsplit : (1 + torusFreqSq k) ^ s₁ =
          (1 + torusFreqSq k) ^ (-(s₂ - s₁)) * (1 + torusFreqSq k) ^ s₂ := by
        rw [← Real.rpow_add (one_add_torusFreqSq_pos k)]
        congr 1; ring
      have htail : (1 + torusFreqSq k) ^ (-(s₂ - s₁)) ≤
          (1 + (K : ℝ) ^ 2) ^ (-(s₂ - s₁)) := by
        rw [Real.rpow_neg (one_add_torusFreqSq_pos k).le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity)
            (one_add_sq_le_one_add_torusFreqSq_of_notMem_torusModeBox hk) (sub_nonneg.2 h))
      have hnonneg :
          0 ≤ (1 + torusFreqSq k) ^ s₂ *
            (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) :=
        mul_nonneg (one_add_torusFreqSq_rpow_pos s₂ k).le
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_right htail hnonneg
  nlinarith [norm_nonneg (toLower h u - boxFourierProj K (toLower h u)),
    mul_nonneg hC0 (norm_nonneg (u - boxFourierProj K u))]

/-- **Strong convergence of Sobolev box Fourier projections**: for every `s : ℝ` and every
`u : PeriodicVectorSobolev d s E`, `boxFourierProj K u → u` as `K → ∞`. -/
theorem tendsto_boxFourierProj {s : ℝ} (u : PeriodicVectorSobolev d s E) :
    Tendsto (fun K : ℕ ↦ boxFourierProj K u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hts := hasSum_norm_sq u
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.1 hts (ε ^ 2) (sq_pos_of_pos hε)
  obtain ⟨K₀, hK₀⟩ := exists_subset_torusModeBox F
  refine ⟨K₀, fun K hK ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hpyth := norm_sq_eq_boxFourierProj_add_sub K u
  have hsumK := norm_sq_boxFourierProj_eq_sum K u
  have hclose := hF (torusModeBox d K) (hK₀ K hK)
  rw [Real.dist_eq, abs_lt] at hclose
  have hdiff_sq : ‖u - boxFourierProj K u‖ ^ 2 < ε ^ 2 := by linarith
  nlinarith [norm_nonneg (u - boxFourierProj K u)]

/-- **Uniform convergence of Sobolev box Fourier projections on compact subsets**: for any
`s : ℝ`, any compact set `𝓚 ⊆ PeriodicVectorSobolev d s E`, and any `ε > 0`, there exists `K₀ : ℕ`
such that `‖boxFourierProj K u - u‖ < ε` for all `K ≥ K₀` and all `u ∈ 𝓚`. -/
theorem uniform_approx_boxFourierProj_of_isCompact {s : ℝ}
    {𝓚 : Set (PeriodicVectorSobolev d s E)} (h𝓚 : IsCompact 𝓚) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ u ∈ 𝓚, ‖boxFourierProj K u - u‖ < ε := by
  classical
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨t, ht_sub, ht_cov⟩ :=
    h𝓚.elim_nhds_subcover (fun v ↦ Metric.ball v (ε / 3)) fun v _ ↦ Metric.ball_mem_nhds v hε3
  have hpoint : ∀ v : PeriodicVectorSobolev d s E,
      ∃ Kv : ℕ, ∀ K ≥ Kv, ‖boxFourierProj K v - v‖ < ε / 3 := by
    intro v
    obtain ⟨Kv, hKv⟩ := Metric.tendsto_atTop.1 (tendsto_boxFourierProj v) (ε / 3) hε3
    exact ⟨Kv, fun K hK ↦ by simpa only [dist_eq_norm] using hKv K hK⟩
  choose Kfn hKfn using hpoint
  refine ⟨t.sup Kfn, fun K hK u hu ↦ ?_⟩
  have hu_cov := ht_cov hu
  simp only [mem_iUnion, Metric.mem_ball, dist_eq_norm] at hu_cov
  obtain ⟨v, hv_mem, huv⟩ := hu_cov
  have hKv : Kfn v ≤ K := (Finset.le_sup (f := Kfn) hv_mem).trans hK
  have hvK : ‖boxFourierProj K v - v‖ < ε / 3 := hKfn v K hKv
  have hsplit : boxFourierProj K u - u =
      boxFourierProj K (u - v) + (boxFourierProj K v - v) - (u - v) := by
    rw [map_sub]
    abel
  calc
    ‖boxFourierProj K u - u‖
        = ‖boxFourierProj K (u - v) + (boxFourierProj K v - v) - (u - v)‖ := by rw [hsplit]
    _ ≤ ‖boxFourierProj K (u - v) + (boxFourierProj K v - v)‖ + ‖u - v‖ := norm_sub_le _ _
    _ ≤ ‖boxFourierProj K (u - v)‖ + ‖boxFourierProj K v - v‖ + ‖u - v‖ :=
          add_le_add_left (norm_add_le _ _) _
    _ ≤ ‖u - v‖ + ‖boxFourierProj K v - v‖ + ‖u - v‖ := by
          gcongr
          exact norm_boxFourierProj_le K (u - v)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end SobolevBoxProj

/-! ### 5. Diagonal Scalar Fourier Multipliers Between Fractional Sobolev Spaces -/

section ScalarMultiplier

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Diagonal scalar Fourier multiplier** $m(D) \colon H^{s_1}(\mathbb{T}^d; E) \to
H^{s_2}(\mathbb{T}^d; E)$ (`0 ≤ s₂`) for an even real symbol `m : (Fin d → ℤ) → ℝ` satisfying
`|m k| ≤ C * (1 + torusFreqSq k) ^ ((s₁ - s₂) / 2)` with `0 ≤ C`. -/
def scalarMultiplierCLM {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (m : (Fin d → ℤ) → ℝ)
    (hm_even : ∀ k, m (-k) = m k) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ k, |m k| ≤ C * (1 + torusFreqSq k) ^ ((s₁ - s₂) / 2)) :
    PeriodicVectorSobolev d s₁ E →L[ℝ] PeriodicVectorSobolev d s₂ E :=
  have hterm_le (u : PeriodicVectorSobolev d s₁ E) (k : Fin d → ℤ) :
      (1 + torusFreqSq k) ^ s₂ *
          (‖m k • torusCosCoeff u.val k‖ ^ 2 + ‖m k • torusSinCoeff u.val k‖ ^ 2) ≤
        C ^ 2 * ((1 + torusFreqSq k) ^ s₁ *
          (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2)) := by
    have hmsq : m k ^ 2 ≤ C ^ 2 * (1 + torusFreqSq k) ^ (s₁ - s₂) := by
      have h1 : |m k| ^ 2 ≤ (C * (1 + torusFreqSq k) ^ ((s₁ - s₂) / 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hm_bound k) 2
      rwa [sq_abs, mul_pow, one_add_torusFreqSq_rpow_half_sq (s₁ - s₂) k] at h1
    have hw_prod : (1 + torusFreqSq k) ^ s₂ * (1 + torusFreqSq k) ^ (s₁ - s₂) =
        (1 + torusFreqSq k) ^ s₁ := by
      rw [← Real.rpow_add (one_add_torusFreqSq_pos k)]
      congr 1; ring
    rw [norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_add]
    calc
      (1 + torusFreqSq k) ^ s₂ * (m k ^ 2 *
          (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2))
          = ((1 + torusFreqSq k) ^ s₂ * m k ^ 2) *
              (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) := by ring
      _ ≤ ((1 + torusFreqSq k) ^ s₂ * (C ^ 2 * (1 + torusFreqSq k) ^ (s₁ - s₂))) *
            (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmsq (one_add_torusFreqSq_rpow_pos s₂ k).le)
            (by positivity)
      _ = C ^ 2 * ((1 + torusFreqSq k) ^ s₂ * (1 + torusFreqSq k) ^ (s₁ - s₂)) *
            (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) := by ring
      _ = C ^ 2 * ((1 + torusFreqSq k) ^ s₁ *
            (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2)) := by
          rw [hw_prod, mul_assoc]
  have hsum (u : PeriodicVectorSobolev d s₁ E) :
      Summable fun k : Fin d → ℤ ↦
        (1 + torusFreqSq k) ^ s₂ *
          (‖m k • torusCosCoeff u.val k‖ ^ 2 + ‖m k • torusSinCoeff u.val k‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_torusFreqSq_rpow_pos s₂ k).le (by positivity))
      (hterm_le u) (((memPeriodicVectorSobolev_iff s₁ u.val).1 u.mem).mul_left (C ^ 2))
  have hc_even (u : PeriodicVectorSobolev d s₁ E) (k : Fin d → ℤ) :
      m (-k) • torusCosCoeff u.val (-k) = m k • torusCosCoeff u.val k := by
    rw [hm_even k, torusCosCoeff_neg]
  have hs_odd (u : PeriodicVectorSobolev d s₁ E) (k : Fin d → ℤ) :
      m (-k) • torusSinCoeff u.val (-k) = -(m k • torusSinCoeff u.val k) := by
    rw [hm_even k, torusSinCoeff_neg, smul_neg]
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofVectorFourierCoeffs hs₂
        (fun k ↦ m k • torusCosCoeff u.val k) (fun k ↦ m k • torusSinCoeff u.val k)
        (hc_even u) (hs_odd u) (hsum u)
      map_add' := fun u v ↦ eq_of_torusCoeff_eq
        (fun k ↦ by
          rw [torusCosCoeff_ofVectorFourierCoeffs, val_add, torusCosCoeff_lp_add,
            val_add, torusCosCoeff_lp_add, torusCosCoeff_ofVectorFourierCoeffs,
            torusCosCoeff_ofVectorFourierCoeffs, smul_add])
        (fun k ↦ by
          rw [torusSinCoeff_ofVectorFourierCoeffs, val_add, torusSinCoeff_lp_add,
            val_add, torusSinCoeff_lp_add, torusSinCoeff_ofVectorFourierCoeffs,
            torusSinCoeff_ofVectorFourierCoeffs, smul_add])
      map_smul' := fun α u ↦ eq_of_torusCoeff_eq
        (fun k ↦ by
          rw [RingHom.id_apply, torusCosCoeff_ofVectorFourierCoeffs, val_smul,
            torusCosCoeff_lp_smul, val_smul, torusCosCoeff_lp_smul,
            torusCosCoeff_ofVectorFourierCoeffs, smul_comm])
        (fun k ↦ by
          rw [RingHom.id_apply, torusSinCoeff_ofVectorFourierCoeffs, val_smul,
            torusSinCoeff_lp_smul, val_smul, torusSinCoeff_lp_smul,
            torusSinCoeff_ofVectorFourierCoeffs, smul_comm]) }
    C fun u ↦ by
      let w := ofVectorFourierCoeffs hs₂
        (fun k ↦ m k • torusCosCoeff u.val k) (fun k ↦ m k • torusSinCoeff u.val k)
        (hc_even u) (hs_odd u) (hsum u)
      have hsq : ‖w‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq w) ((hasSum_norm_sq u).mul_left (C ^ 2))
        dsimp only [w]
        rw [torusCosCoeff_ofVectorFourierCoeffs, torusSinCoeff_ofVectorFourierCoeffs]
        exact hterm_le u k
      change ‖w‖ ≤ C * ‖u‖
      nlinarith [norm_nonneg w, mul_nonneg hC (norm_nonneg u)]

/-- Cosine Fourier coefficients of `scalarMultiplierCLM`. -/
@[simp, grind =]
theorem torusCosCoeff_scalarMultiplierCLM {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (m : (Fin d → ℤ) → ℝ)
    (hm_even : ∀ k, m (-k) = m k) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ k, |m k| ≤ C * (1 + torusFreqSq k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicVectorSobolev d s₁ E) (k : Fin d → ℤ) :
    torusCosCoeff (scalarMultiplierCLM hs₂ m hm_even hC hm_bound u).val k =
      m k • torusCosCoeff u.val k :=
  torusCosCoeff_ofVectorFourierCoeffs hs₂ _ _ _ _ _ k

/-- Sine Fourier coefficients of `scalarMultiplierCLM`. -/
@[simp, grind =]
theorem torusSinCoeff_scalarMultiplierCLM {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (m : (Fin d → ℤ) → ℝ)
    (hm_even : ∀ k, m (-k) = m k) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ k, |m k| ≤ C * (1 + torusFreqSq k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicVectorSobolev d s₁ E) (k : Fin d → ℤ) :
    torusSinCoeff (scalarMultiplierCLM hs₂ m hm_even hC hm_bound u).val k =
      m k • torusSinCoeff u.val k :=
  torusSinCoeff_ofVectorFourierCoeffs hs₂ _ _ _ _ _ k

/-- Pointwise norm bound `‖scalarMultiplierCLM ... u‖ ≤ C * ‖u‖`. -/
theorem norm_scalarMultiplierCLM_le {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (m : (Fin d → ℤ) → ℝ)
    (hm_even : ∀ k, m (-k) = m k) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ k, |m k| ≤ C * (1 + torusFreqSq k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicVectorSobolev d s₁ E) :
    ‖scalarMultiplierCLM hs₂ m hm_even hC hm_bound u‖ ≤ C * ‖u‖ := by
  let w := scalarMultiplierCLM hs₂ m hm_even hC hm_bound u
  have hsq : ‖w‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq w) ((hasSum_norm_sq u).mul_left (C ^ 2))
    dsimp only [w]
    rw [torusCosCoeff_scalarMultiplierCLM, torusSinCoeff_scalarMultiplierCLM,
      norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_add]
    have hmsq : m k ^ 2 ≤ C ^ 2 * (1 + torusFreqSq k) ^ (s₁ - s₂) := by
      have h1 : |m k| ^ 2 ≤ (C * (1 + torusFreqSq k) ^ ((s₁ - s₂) / 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hm_bound k) 2
      rwa [sq_abs, mul_pow, one_add_torusFreqSq_rpow_half_sq (s₁ - s₂) k] at h1
    have hw_prod : (1 + torusFreqSq k) ^ s₂ * (1 + torusFreqSq k) ^ (s₁ - s₂) =
        (1 + torusFreqSq k) ^ s₁ := by
      rw [← Real.rpow_add (one_add_torusFreqSq_pos k)]
      congr 1; ring
    calc
      (1 + torusFreqSq k) ^ s₂ * (m k ^ 2 *
          (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2))
          = ((1 + torusFreqSq k) ^ s₂ * m k ^ 2) *
              (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) := by ring
      _ ≤ ((1 + torusFreqSq k) ^ s₂ * (C ^ 2 * (1 + torusFreqSq k) ^ (s₁ - s₂))) *
            (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmsq (one_add_torusFreqSq_rpow_pos s₂ k).le)
            (by positivity)
      _ = C ^ 2 * ((1 + torusFreqSq k) ^ s₂ * (1 + torusFreqSq k) ^ (s₁ - s₂)) *
            (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) := by ring
      _ = C ^ 2 * ((1 + torusFreqSq k) ^ s₁ *
            (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2)) := by
          rw [hw_prod, mul_assoc]
  nlinarith [norm_nonneg w, mul_nonneg hC (norm_nonneg u)]

/-- Operator norm bound `‖scalarMultiplierCLM ...‖ ≤ C`. -/
theorem opNorm_scalarMultiplierCLM_le {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (m : (Fin d → ℤ) → ℝ)
    (hm_even : ∀ k, m (-k) = m k) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ k, |m k| ≤ C * (1 + torusFreqSq k) ^ ((s₁ - s₂) / 2)) :
    ‖scalarMultiplierCLM (d := d) (E := E) hs₂ m hm_even hC hm_bound‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC
    (norm_scalarMultiplierCLM_le hs₂ m hm_even hC hm_bound)

/-- `scalarMultiplierCLM` commutes with box Fourier projections `boxFourierProj K`. -/
theorem scalarMultiplierCLM_comp_boxFourierProj {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    (m : (Fin d → ℤ) → ℝ) (hm_even : ∀ k, m (-k) = m k) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ k, |m k| ≤ C * (1 + torusFreqSq k) ^ ((s₁ - s₂) / 2)) (K : ℕ) :
    (scalarMultiplierCLM (d := d) (E := E) hs₂ m hm_even hC hm_bound).comp (boxFourierProj K) =
      (boxFourierProj K).comp (scalarMultiplierCLM hs₂ m hm_even hC hm_bound) := by
  refine ContinuousLinearMap.ext_iff.2 fun u ↦ eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [ContinuousLinearMap.comp_apply, torusCosCoeff_scalarMultiplierCLM,
      torusCosCoeff_boxFourierProj]
    by_cases hk : k ∈ torusModeBox d K <;> simp [hk]
  · simp only [ContinuousLinearMap.comp_apply, torusSinCoeff_scalarMultiplierCLM,
      torusSinCoeff_boxFourierProj]
    by_cases hk : k ∈ torusModeBox d K <;> simp [hk]

end ScalarMultiplier

end PeriodicVectorSobolev

/-! ### 6. Strong and Compact-Set Uniform Convergence of `torusBoxFourierProjL2` -/

section L2Convergence

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Strong convergence of `L²` box Fourier projections**: for every `u : TorusVectorL2 d E`,
`torusBoxFourierProjL2 K u → u` in $L^2(\mathbb{T}^d; E)$ as `K → ∞`. -/
theorem tendsto_torusBoxFourierProjL2 (u : TorusVectorL2 d E) :
    Tendsto (fun K : ℕ ↦ torusBoxFourierProjL2 K u) atTop (𝓝 u) := by
  have h := (PeriodicVectorSobolev.equivL2Zero.continuous.tendsto
    (PeriodicVectorSobolev.equivL2Zero.symm u)).comp
      (PeriodicVectorSobolev.tendsto_boxFourierProj (PeriodicVectorSobolev.equivL2Zero.symm u))
  simpa only [Function.comp_def, PeriodicVectorSobolev.equivL2Zero_apply,
    PeriodicVectorSobolev.val_boxFourierProj, PeriodicVectorSobolev.val_equivL2Zero_symm,
    LinearIsometryEquiv.apply_symm_apply] using h

/-- **Uniform convergence of `L²` box Fourier projections on compact subsets**: for any compact set
`𝓚 ⊆ TorusVectorL2 d E` and any `ε > 0`, there exists `K₀ : ℕ` such that
`‖torusBoxFourierProjL2 K u - u‖ < ε` for all `K ≥ K₀` and all `u ∈ 𝓚`. -/
theorem uniform_approx_torusBoxFourierProjL2_of_isCompact
    {𝓚 : Set (TorusVectorL2 d E)} (h𝓚 : IsCompact 𝓚) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ u ∈ 𝓚, ‖torusBoxFourierProjL2 K u - u‖ < ε := by
  obtain ⟨K₀, hK₀⟩ := PeriodicVectorSobolev.uniform_approx_boxFourierProj_of_isCompact
    (h𝓚.image PeriodicVectorSobolev.equivL2Zero.symm.continuous) hε
  refine ⟨K₀, fun K hK u hu ↦ ?_⟩
  have h1 := hK₀ K hK (PeriodicVectorSobolev.equivL2Zero.symm u) (mem_image_of_mem _ hu)
  have hnorm :
      ‖PeriodicVectorSobolev.boxFourierProj K (PeriodicVectorSobolev.equivL2Zero.symm u) -
          PeriodicVectorSobolev.equivL2Zero.symm u‖ =
        ‖torusBoxFourierProjL2 K u - u‖ := by
    rw [← PeriodicVectorSobolev.equivL2Zero.norm_map, map_sub]
    simp only [PeriodicVectorSobolev.equivL2Zero_apply, PeriodicVectorSobolev.val_boxFourierProj,
      PeriodicVectorSobolev.val_equivL2Zero_symm]
  rwa [hnorm] at h1

end L2Convergence

end UnitAddTorus
