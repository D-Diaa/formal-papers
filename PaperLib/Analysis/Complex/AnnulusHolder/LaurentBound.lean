module

public import PaperLib.Analysis.Complex.AnnulusHolder.Equiv
public import PaperLib.Analysis.Fourier.HolderApprox.Basic
public import PaperLib.Analysis.Fourier.HolderApprox.Estimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Maximum Modulus Principle and Annular Hölder Bounds for Laurent Polynomials

This module develops calculus and annular Hölder estimates for Laurent polynomials on symmetric
annuli `Complex.symmAnnulus δ = openAnnulus (Real.exp (-δ)) (Real.exp δ)`:

1. **Laurent polynomial calculus and holomorphic Wirtinger reduction**:
   closure under degree monotonicity, subtraction, scaling, angular differentiation, and complex
   differentiation; identification of `iteratedWirtinger m n f` with `iteratedDeriv m f` (for
   `n = 0`) and `0` (for `n > 0`) for holomorphic functions on open sets.
2. **Maximum-modulus principle (`eq:prf-lem-FM1`)**:
   `‖f z‖ ≤ (max ‖z‖ ‖z‖⁻¹) ^ M * circleSupNorm f` for `z ≠ 0` and
   `domainSupNorm (symmAnnulus δ) f ≤ Real.exp (δ * M) * circleSupNorm f`.
3. **Interpolation Hölder seminorm bound**:
   `circleHolderSeminorm β g ≤ 2 ^ (1 - 2 * β) * π ^ β * M ^ β * circleSupNorm g` for `β ∈ (0, 1)`.
4. **Annular Fourier Master Lemma (`lem:Fourier-Master`)**:
   for `κ : ℕ` and `β ∈ (0, 1)`, there exists `c > 0` such that for any Laurent polynomial `f` of
   degree `≤ M` and `δ ∈ (0, 1)`, both `domainCkHolderNorm κ β (symmAnnulus δ) f` and
   `annulusCkHolderNorm κ β (symmAnnulus δ) f` are bounded by
   `c * Real.exp (2 * δ * M) * circleCkHolderNorm κ β f`.

## Main declarations

* `Complex.iteratedWirtinger_eq_zero_of_differentiableOn`,
  `Complex.iteratedWirtinger_zero_right_eq_iteratedDeriv_of_differentiableOn`.
* `Complex.norm_le_max_norm_inv_pow_mul_circleSupNorm`,
  `Complex.domainSupNorm_symmAnnulus_le_exp_mul_circleSupNorm`,
  `Complex.circleHolderSeminorm_le_of_isLaurentPolyOfDegLe`.
* `Complex.exists_domainHolderSeminorm_symmAnnulus_le_exp_mul`,
  `Complex.exists_domainCkHolderNorm_symmAnnulus_le_exp_mul`,
  `Complex.exists_annulusCkHolderNorm_symmAnnulus_le_exp_mul`.
-/

@[expose] public section

noncomputable section

open Filter Fourier Metric Set Topology
open scoped ComplexConjugate Finset Real

namespace Complex

/-! ### 1. Laurent Polynomial Calculus and Holomorphic Wirtinger Reduction -/

theorem isLaurentPolyOfDegLe_mono {M N : ℕ} (hMN : M ≤ N) {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) : IsLaurentPolyOfDegLe N f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun k ↦ if -(M : ℤ) ≤ k ∧ k ≤ M then a k else 0, fun z hz ↦ ?_⟩
  rw [ha z hz]
  symm
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(N : ℤ)) N :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; simp [hk.1, hk.2]
  · intro k _ hk
    rw [Finset.mem_Icc] at hk; simp [hk]

theorem isLaurentPolyOfDegLe_sub {M N : ℕ} {f g : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) (hg : IsLaurentPolyOfDegLe N g) :
    IsLaurentPolyOfDegLe (max M N) (fun z ↦ f z - g z) := by
  obtain ⟨a, ha⟩ := isLaurentPolyOfDegLe_mono (le_max_left M N) hf
  obtain ⟨b, hb⟩ := isLaurentPolyOfDegLe_mono (le_max_right M N) hg
  refine ⟨fun k ↦ a k - b k, fun z hz ↦ ?_⟩
  dsimp only
  rw [ha z hz, hb z hz, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem isLaurentPolyOfDegLe_laurentFourierTrunc (N : ℕ) (f : ℂ → ℂ) :
    IsLaurentPolyOfDegLe N (laurentFourierTrunc N f) :=
  ⟨circleFourierCoeff f, fun _ _ ↦ rfl⟩

theorem isLaurentPolyOfDegLe_comp_mul {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) {c : ℂ} (hc : c ≠ 0) :
    IsLaurentPolyOfDegLe M (fun z ↦ f (z * c)) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun k ↦ a k * c ^ k, fun z hz ↦ ?_⟩
  dsimp only
  rw [ha (z * c) (mul_ne_zero hz hc)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_zpow, mul_assoc, mul_comm (z ^ k) (c ^ k), ← mul_assoc]

theorem differentiableOn_of_isLaurentPolyOfDegLe {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) : DifferentiableOn ℂ f {z : ℂ | z ≠ 0} := by
  obtain ⟨a, ha⟩ := hf
  have hsum : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * z ^ k) {z : ℂ | z ≠ 0} :=
    fun z hz ↦ (DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_zpow.mpr (Or.inl hz)).const_mul (a k)).differentiableWithinAt
  exact hsum.congr fun z hz ↦ ha z hz

theorem isLaurentPolyOfDegLe_circleAngularDeriv {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) : IsLaurentPolyOfDegLe M (circleAngularDeriv f) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun k ↦ Complex.I * (k : ℂ) * a k, fun z hz ↦ ?_⟩
  have hsum_hd : HasDerivAt (fun w : ℂ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * w ^ k)
      (∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ((k : ℂ) * z ^ (k - 1))) z :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_zpow k z (Or.inl hz)).const_mul (a k)
  have hev : (fun w : ℂ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * w ^ k) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw ↦ (ha w hw).symm
  rw [circleAngularDeriv_of_hasDerivAt (hsum_hd.congr_of_eventuallyEq hev.symm), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Complex.I * z * (a k * ((k : ℂ) * z ^ (k - 1))) =
      Complex.I * (k : ℂ) * a k * (z * z ^ (k - 1)) by ring,
    ← zpow_one_add₀ hz, show (1 : ℤ) + (k - 1) = k by ring]

theorem isLaurentPolyOfDegLe_circleAngularDeriv_iterate {M : ℕ} (s : ℕ) {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) : IsLaurentPolyOfDegLe M (circleAngularDeriv^[s] f) := by
  induction s generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (isLaurentPolyOfDegLe_circleAngularDeriv hf)

theorem isLaurentPolyOfDegLe_deriv {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) : IsLaurentPolyOfDegLe (M + 1) (deriv f) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun k ↦ a (k + 1) * ((k + 1 : ℤ) : ℂ) *
      (if -(M : ℤ) ≤ k + 1 ∧ k + 1 ≤ M then 1 else 0), fun z hz ↦ ?_⟩
  have hsum_hd : HasDerivAt (fun w : ℂ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * w ^ k)
      (∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ((k : ℂ) * z ^ (k - 1))) z :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_zpow k z (Or.inl hz)).const_mul (a k)
  have hev : (fun w : ℂ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * w ^ k) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw ↦ (ha w hw).symm
  rw [(hsum_hd.congr_of_eventuallyEq hev.symm).deriv]
  symm
  have hsub : Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) - 1) ⊆
      Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have h1 : -(M : ℤ) ≤ k + 1 ∧ k + 1 ≤ M := by omega
    simp only [h1, and_self, ↓reduceIte, mul_one, add_sub_cancel_right]
    ring
  · intro k _ hk
    rw [Finset.mem_Icc] at hk
    have hnot : ¬ (-(M : ℤ) ≤ k + 1 ∧ k + 1 ≤ M) := by omega
    dsimp only; simp only [hnot, ↓reduceIte, mul_zero, zero_mul]

theorem isLaurentPolyOfDegLe_iteratedDeriv {M : ℕ} (j : ℕ) {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) : IsLaurentPolyOfDegLe (M + j) (iteratedDeriv j f) := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ, show M + (k + 1) = (M + k) + 1 by omega]
    exact isLaurentPolyOfDegLe_deriv ih

theorem isCircleCkHolder_of_isLaurentPolyOfDegLe {M : ℕ} (κ : ℕ) {α : ℝ} (hα1 : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsLaurentPolyOfDegLe M f) : IsCircleCkHolder κ α f := by
  obtain ⟨a, ha⟩ := hf
  have hsum : IsCircleCkHolder κ α (fun z ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * z ^ k) := by
    have hfin : ∀ S : Finset ℤ,
        IsCircleCkHolder κ α (fun z ↦ ∑ k ∈ S, a k * z ^ k) := by
      classical
      intro S
      induction S using Finset.induction with
      | empty =>
        refine ⟨by simp [contDiff_const], 0, le_rfl, fun _ _ _ _ ↦ by
          have : (circleAngularDeriv^[κ] (fun _ : ℂ ↦ (0 : ℂ))) = fun _ ↦ 0 := by
            induction κ with
            | zero => rfl
            | succ k ihk =>
              ext w; rw [Function.iterate_succ_apply', ihk, circleAngularDeriv_apply, deriv_const]
          simp [this]⟩
      | @insert k S hk ih =>
        have hfn : (fun z : ℂ ↦ ∑ j ∈ insert k S, a j * z ^ j) =
            fun z ↦ a k * z ^ k + ∑ j ∈ S, a j * z ^ j := by
          ext z; exact Finset.sum_insert hk
        rw [hfn]
        exact ((isCircleCkHolder_zpow κ hα1 k).smul (a k)).add ih
    exact hfin _
  have hfun : (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) =
      fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * (Complex.exp (Complex.I * θ)) ^ k := by
    ext θ; exact ha _ (Complex.exp_ne_zero _)
  refine ⟨hfun ▸ hsum.1, ?_⟩
  obtain ⟨C, hC0, hC⟩ := hsum.2
  refine ⟨C, hC0, fun ζ hζ η hη ↦ ?_⟩
  have hiter_eq : ∀ (r : ℕ) (w : ℂ), w ≠ 0 →
      (circleAngularDeriv^[r] f) w =
        (circleAngularDeriv^[r] (fun z ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * z ^ k)) w := by
    intro r; induction r with
    | zero => intro w hw; exact ha w hw
    | succ t iht =>
      intro w hw
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        circleAngularDeriv_apply, circleAngularDeriv_apply]
      congr 1; ext θ; exact iht _ (mul_ne_zero hw (Complex.exp_ne_zero _))
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  rw [hiter_eq κ ζ hζ0, hiter_eq κ η hη0]
  exact hC ζ hζ η hη

/-- For a holomorphic function `f` on an open set `U`, `iteratedWirtinger m n f = 0` on `U`
whenever `0 < n`. -/
theorem iteratedWirtinger_eq_zero_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {m n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ U) :
    iteratedWirtinger m n f z = 0 := by
  induction m generalizing z with
  | zero =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    clear hn
    induction n' generalizing z with
    | zero =>
      rw [iteratedWirtinger_zero_succ, iteratedWirtinger_zero_zero]
      exact wirtingerConjPartial_eq_zero (hf.differentiableAt (hU.mem_nhds hz))
    | succ k ih =>
      have hev : iteratedWirtinger 0 (k + 1) f =ᶠ[𝓝 z] fun _ ↦ 0 :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw
      rw [iteratedWirtinger_zero_succ, wirtingerConjPartial_apply, hev.conjWirtingerDeriv_eq,
        TauCeti.conjWirtingerDeriv_apply, (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp
  | succ m ih =>
    have hev : iteratedWirtinger m n f =ᶠ[𝓝 z] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw
    rw [iteratedWirtinger_succ_left, wirtingerPartial_apply, hev.wirtingerDeriv_eq,
      TauCeti.wirtingerDeriv_apply, (hasFDerivAt_const (0 : ℂ) z).fderiv]; simp

/-- For a holomorphic function `f` on an open set `U`, `iteratedWirtinger m 0 f = iteratedDeriv m f`
on `U`. -/
theorem iteratedWirtinger_zero_right_eq_iteratedDeriv_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (m : ℕ) {z : ℂ} (hz : z ∈ U) :
    iteratedWirtinger m 0 f z = iteratedDeriv m f z := by
  have hdiff_iter : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) U := by
    intro k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hf
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hU
  induction m generalizing z with
  | zero => simp [iteratedWirtinger_zero_zero, iteratedDeriv_zero]
  | succ k ih =>
    have hev : iteratedWirtinger k 0 f =ᶠ[𝓝 z] iteratedDeriv k f :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw
    have hdk : DifferentiableAt ℂ (iteratedDeriv k f) z :=
      (hdiff_iter k).differentiableAt (hU.mem_nhds hz)
    rw [iteratedWirtinger_succ_left, wirtingerPartial_apply, hev.wirtingerDeriv_eq,
      ← wirtingerPartial_apply, wirtingerPartial_eq_deriv hdk, iteratedDeriv_succ]

private lemma differentiableOn_circleAngularDeriv_iterate {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | z ≠ 0}) (s : ℕ) :
    DifferentiableOn ℂ (circleAngularDeriv^[s] f) {z : ℂ | z ≠ 0} := by
  induction s with
  | zero => simpa using hf
  | succ k ih =>
    have heq : EqOn (circleAngularDeriv (circleAngularDeriv^[k] f))
        (fun z ↦ Complex.I * z * deriv (circleAngularDeriv^[k] f) z) {z : ℂ | z ≠ 0} :=
      fun z hz ↦ circleAngularDeriv_of_hasDerivAt
        (ih.differentiableAt (isOpen_ne.mem_nhds hz)).hasDerivAt
    have hd : DifferentiableOn ℂ (deriv (circleAngularDeriv^[k] f)) {z : ℂ | z ≠ 0} :=
      ih.deriv isOpen_ne
    rw [Function.iterate_succ_apply']
    exact ((differentiableOn_const Complex.I |>.mul differentiableOn_id).mul hd).congr heq

/-- Universal expansion of `iteratedDeriv j f` in terms of `circleAngularDeriv^[s] f` (`s ≤ j`)
on `ℂ \ {0}` for any holomorphic function `f` on `ℂ \ {0}`. -/
private lemma exists_iteratedDeriv_eq_zpow_mul_sum_circleAngularDeriv (j : ℕ) :
    ∃ a : ℕ → ℂ, ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f {z : ℂ | z ≠ 0} → ∀ {z : ℂ}, z ≠ 0 →
      iteratedDeriv j f z =
        z ^ (-(j : ℤ)) * ∑ s ∈ Finset.range (j + 1), a s * (circleAngularDeriv^[s] f) z := by
  induction j with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ _ _ ↦ by simp [iteratedDeriv_zero]⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih
    let a0 : ℕ → ℂ := fun s ↦ if s ≤ j then a s else 0
    let a' : ℕ → ℂ := fun s ↦ -(j : ℂ) * a0 s + if 0 < s then (-Complex.I) * a0 (s - 1) else 0
    refine ⟨a', fun {f} hf {z} hz ↦ ?_⟩
    have hev : iteratedDeriv j f =ᶠ[𝓝 z]
        fun w ↦ w ^ (-(j : ℤ)) * ∑ s ∈ Finset.range (j + 1), a0 s * (circleAngularDeriv^[s] f) w :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw ↦ by
        rw [ha hf hw]; congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp [a0, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)]
    have hds : ∀ s : ℕ, HasDerivAt (circleAngularDeriv^[s] f)
        ((-Complex.I) * z⁻¹ * (circleAngularDeriv^[s + 1] f) z) z := fun s ↦ by
      have hd := (differentiableOn_circleAngularDeriv_iterate hf s).differentiableAt
        (isOpen_ne.mem_nhds hz)
      have htau := circleAngularDeriv_of_hasDerivAt hd.hasDerivAt
      rw [← Function.iterate_succ_apply' circleAngularDeriv s f] at htau
      have heqd : deriv (circleAngularDeriv^[s] f) z =
          (-Complex.I) * z⁻¹ * (circleAngularDeriv^[s + 1] f) z := by
        rw [htau]
        have hI : Complex.I * (-Complex.I) = 1 := by simp
        calc deriv (circleAngularDeriv^[s] f) z
            = (Complex.I * (-Complex.I)) * (z * z⁻¹) * deriv (circleAngularDeriv^[s] f) z := by
              rw [hI, mul_inv_cancel₀ hz, one_mul, one_mul]
          _ = (-Complex.I) * z⁻¹ * (Complex.I * z * deriv (circleAngularDeriv^[s] f) z) := by ring
      exact heqd ▸ hd.hasDerivAt
    have hsum_hd : HasDerivAt
        (fun w ↦ ∑ s ∈ Finset.range (j + 1), a0 s * (circleAngularDeriv^[s] f) w)
        (∑ s ∈ Finset.range (j + 1),
          a0 s * ((-Complex.I) * z⁻¹ * (circleAngularDeriv^[s + 1] f) z)) z :=
      HasDerivAt.fun_sum fun s _ ↦ (hds s).const_mul (a0 s)
    have hprod_hd : HasDerivAt
        (fun w ↦ w ^ (-(j : ℤ)) * ∑ s ∈ Finset.range (j + 1), a0 s * (circleAngularDeriv^[s] f) w)
        (((-(j : ℤ) : ℂ) * z ^ (-(j : ℤ) - 1)) *
            (∑ s ∈ Finset.range (j + 1), a0 s * (circleAngularDeriv^[s] f) z) +
          z ^ (-(j : ℤ)) * ∑ s ∈ Finset.range (j + 1),
            a0 s * ((-Complex.I) * z⁻¹ * (circleAngularDeriv^[s + 1] f) z)) z := by
      simpa using (hasDerivAt_zpow (-(j : ℤ)) z (Or.inl hz)).fun_mul hsum_hd
    rw [iteratedDeriv_succ, hev.deriv_eq, hprod_hd.deriv]
    have hzpow1 : z ^ (-(j : ℤ) - 1) = z ^ (-((j + 1 : ℕ) : ℤ)) := by congr 1; omega
    have hzpow2 : z ^ (-(j : ℤ)) * z⁻¹ = z ^ (-((j + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; omega
    have hpart1 : ((-(j : ℤ) : ℂ) * z ^ (-(j : ℤ) - 1)) *
          (∑ s ∈ Finset.range (j + 1), a0 s * (circleAngularDeriv^[s] f) z) =
        z ^ (-((j + 1 : ℕ) : ℤ)) *
          ∑ s ∈ Finset.range (j + 1 + 1), (-(j : ℂ) * a0 s) * (circleAngularDeriv^[s] f) z := by
      rw [hzpow1]
      conv_rhs =>
        rw [Finset.sum_range_succ, show a0 (j + 1) = 0 by simp [a0], mul_zero, zero_mul, add_zero]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      push_cast; ring
    have hpart2 : z ^ (-(j : ℤ)) * (∑ s ∈ Finset.range (j + 1),
          a0 s * ((-Complex.I) * z⁻¹ * (circleAngularDeriv^[s + 1] f) z)) =
        z ^ (-((j + 1 : ℕ) : ℤ)) * ∑ s ∈ Finset.range (j + 1 + 1),
          (if 0 < s then (-Complex.I) * a0 (s - 1) else 0) * (circleAngularDeriv^[s] f) z := by
      rw [Finset.sum_range_succ' _ (j + 1)]
      simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero, Nat.succ_pos',
        add_tsub_cancel_right]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show z ^ (-(j : ℤ)) * (a0 s * (-Complex.I * z⁻¹ * (circleAngularDeriv^[s + 1] f) z)) =
          (z ^ (-(j : ℤ)) * z⁻¹) * (-Complex.I * a0 s * (circleAngularDeriv^[s + 1] f) z) by ring,
        hzpow2]
    rw [hpart1, hpart2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ by simp only [a']; ring

/-! ### 2. Maximum Modulus Principle and Annular Hölder Estimates -/

/-- **Maximum modulus bound for Laurent polynomials**: for any Laurent polynomial `f` of degree
`≤ M` and any `z ≠ 0`, `‖f z‖ ≤ (max ‖z‖ ‖z‖⁻¹) ^ M * circleSupNorm f`. -/
theorem norm_le_max_norm_inv_pow_mul_circleSupNorm {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) {z : ℂ} (hz : z ≠ 0) :
    ‖f z‖ ≤ (max ‖z‖ ‖z‖⁻¹) ^ M * circleSupNorm f := by
  obtain ⟨a, ha⟩ := hf
  have hcont : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) :=
    IsLaurentPolyOfDegLe.continuous_exp_I ⟨a, ha⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · let P : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * w ^ (k + M).toNat
    have hP_diff : Differentiable ℂ P :=
      Differentiable.fun_sum fun k _ ↦ (differentiable_id.pow _).const_mul _
    have hP_eq : ∀ w : ℂ, w ≠ 0 → P w = w ^ M * f w := fun w hw ↦ by
      rw [ha w hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hkn : ((k + M).toNat : ℤ) = k + M := Int.toNat_of_nonneg (by omega)
      rw [← zpow_natCast w (k + M).toNat, hkn, zpow_add₀ hw, zpow_natCast]; ring
    have hbd_front : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖P w‖ ≤ circleSupNorm f := by
      intro w hw
      have hws : w ∈ Metric.sphere (0 : ℂ) 1 := frontier_ball_subset_sphere hw
      have hwn : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hws
      have hw0 : w ≠ 0 := by rintro rfl; simp at hwn
      rw [hP_eq w hw0, norm_mul, norm_pow, hwn, one_pow, one_mul]
      exact norm_le_circleSupNorm_of_continuous hcont hws
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]; exact hz1
    have hPz : ‖P z‖ ≤ circleSupNorm f :=
      norm_le_of_forall_mem_frontier_norm_le isBounded_ball hP_diff.diffContOnCl hbd_front hz_cl
    rw [hP_eq z hz, norm_mul, norm_pow] at hPz
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hinv_le : ‖z‖⁻¹ ≤ max ‖z‖ ‖z‖⁻¹ := le_max_right _ _
    calc ‖f z‖ = (‖z‖⁻¹) ^ M * (‖z‖ ^ M * ‖f z‖) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hnz.ne', one_pow, one_mul]
      _ ≤ (‖z‖⁻¹) ^ M * circleSupNorm f :=
            mul_le_mul_of_nonneg_left hPz (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) M)
      _ ≤ (max ‖z‖ ‖z‖⁻¹) ^ M * circleSupNorm f :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z)) hinv_le M) (circleSupNorm_nonneg f)
  · push Not at hz1
    let Q : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * w ^ (M - k).toNat
    have hQ_diff : Differentiable ℂ Q :=
      Differentiable.fun_sum fun k _ ↦ (differentiable_id.pow _).const_mul _
    have hQ_eq : ∀ w : ℂ, w ≠ 0 → Q w = w ^ M * f w⁻¹ := fun w hw ↦ by
      rw [ha w⁻¹ (inv_ne_zero hw), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hkn : ((M - k).toNat : ℤ) = M - k := Int.toNat_of_nonneg (by omega)
      rw [← zpow_natCast w (M - k).toNat, hkn, inv_zpow', ← zpow_natCast w M,
        ← mul_assoc, mul_comm (w ^ (M : ℤ)) (a k), mul_assoc, ← zpow_add₀ hw,
        show (M : ℤ) + (-k) = M - k by ring]
    have hbd_front : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖Q w‖ ≤ circleSupNorm f := by
      intro w hw
      have hws : w ∈ Metric.sphere (0 : ℂ) 1 := frontier_ball_subset_sphere hw
      have hwn : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hws
      have hw0 : w ≠ 0 := by rintro rfl; simp at hwn
      have hwinv : w⁻¹ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_inv, hwn, inv_one]
      rw [hQ_eq w hw0, norm_mul, norm_pow, hwn, one_pow, one_mul]
      exact norm_le_circleSupNorm_of_continuous hcont hwinv
    have hzinv_cl : z⁻¹ ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ hz1.le
    have hQz : ‖Q z⁻¹‖ ≤ circleSupNorm f :=
      norm_le_of_forall_mem_frontier_norm_le isBounded_ball hQ_diff.diffContOnCl hbd_front hzinv_cl
    rw [hQ_eq z⁻¹ (inv_ne_zero hz), inv_inv, norm_mul, norm_pow, norm_inv] at hQz
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hle : ‖z‖ ≤ max ‖z‖ ‖z‖⁻¹ := le_max_left _ _
    calc ‖f z‖ = ‖z‖ ^ M * ((‖z‖⁻¹) ^ M * ‖f z‖) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hnz.ne', one_pow, one_mul]
      _ ≤ ‖z‖ ^ M * circleSupNorm f :=
            mul_le_mul_of_nonneg_left hQz (pow_nonneg (norm_nonneg z) M)
      _ ≤ (max ‖z‖ ‖z‖⁻¹) ^ M * circleSupNorm f :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hle M)
              (circleSupNorm_nonneg f)

/-- Pointwise maximum-modulus bound for a Laurent polynomial `f` of degree `≤ M` on
`symmAnnulus δ`. -/
theorem norm_le_exp_mul_circleSupNorm_of_mem_symmAnnulus {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) {δ : ℝ} {z : ℂ} (hz : z ∈ symmAnnulus δ) :
    ‖f z‖ ≤ Real.exp (δ * M) * circleSupNorm f := by
  have hz_ne : z ≠ 0 := ne_zero_of_mem_symmAnnulus hz
  obtain ⟨hlo, hhi⟩ := mem_symmAnnulus.mp hz
  have hmax : max ‖z‖ ‖z‖⁻¹ ≤ Real.exp δ := by
    refine max_le hhi.le ?_
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hz_ne)]
    calc (1 : ℝ) = Real.exp δ * Real.exp (-δ) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp δ * ‖z‖ := mul_le_mul_of_nonneg_left hlo.le (Real.exp_pos _).le
  have hpow : (max ‖z‖ ‖z‖⁻¹) ^ M ≤ Real.exp (δ * M) := by
    calc (max ‖z‖ ‖z‖⁻¹) ^ M ≤ (Real.exp δ) ^ M :=
          pow_le_pow_left₀ (le_trans (norm_nonneg z) (le_max_left _ _)) hmax M
      _ = Real.exp (M * δ) := (Real.exp_nat_mul δ M).symm
      _ = Real.exp (δ * M) := by ring_nf
  exact (norm_le_max_norm_inv_pow_mul_circleSupNorm hf hz_ne).trans
    (mul_le_mul_of_nonneg_right hpow (circleSupNorm_nonneg f))

theorem bddAbove_symmAnnulus_of_isLaurentPolyOfDegLe {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) (δ : ℝ) :
    BddAbove ((fun z ↦ ‖f z‖) '' symmAnnulus δ) :=
  ⟨Real.exp (δ * M) * circleSupNorm f, fun _ ⟨z, hz, hr⟩ ↦ by
    rw [← hr]; exact norm_le_exp_mul_circleSupNorm_of_mem_symmAnnulus hf hz⟩

/-- **Sup-norm maximum principle on symmetric annuli** (`eq:prf-lem-FM1`): for any Laurent
polynomial `f` of degree `≤ M` and any `δ : ℝ`,
`domainSupNorm (symmAnnulus δ) f ≤ Real.exp (δ * M) * circleSupNorm f`. -/
theorem domainSupNorm_symmAnnulus_le_exp_mul_circleSupNorm {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) (δ : ℝ) :
    domainSupNorm (symmAnnulus δ) f ≤ Real.exp (δ * M) * circleSupNorm f :=
  domainSupNorm_le (mul_nonneg (Real.exp_pos _).le (circleSupNorm_nonneg f)) fun _ hz ↦
    norm_le_exp_mul_circleSupNorm_of_mem_symmAnnulus hf hz

/-- **Interpolation Hölder seminorm bound** for Laurent polynomials of degree `≤ M`:
for `β ∈ (0, 1)`, `circleHolderSeminorm β g ≤ 2 ^ (1 - 2 * β) * π ^ β * M ^ β * circleSupNorm g`. -/
theorem circleHolderSeminorm_le_of_isLaurentPolyOfDegLe {M : ℕ} {g : ℂ → ℂ}
    (hg : IsLaurentPolyOfDegLe M g) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    circleHolderSeminorm β g ≤
      (2 : ℝ) ^ (1 - 2 * β) * Real.pi ^ β * (M : ℝ) ^ β * circleSupNorm g := by
  have hcont : Continuous (fun θ : ℝ ↦ g (Complex.exp (Complex.I * θ))) :=
    IsLaurentPolyOfDegLe.continuous_exp_I hg
  have hcd1 : ContDiff ℝ 1 (fun θ : ℝ ↦ g (Complex.exp (Complex.I * θ))) :=
    (isCircleCkHolder_of_isLaurentPolyOfDegLe 1 le_rfl hg).1
  have hbern : circleSupNorm (circleAngularDeriv g) ≤ (M : ℝ) * circleSupNorm g :=
    circleSupNorm_angularDeriv_le_of_isLaurentPolyOfDegLe hg
  refine circleHolderSeminorm_le fun ζ hζ η hη ↦ ?_
  have h1 : ‖g ζ - g η‖ ≤ 2 * circleSupNorm g := by
    calc ‖g ζ - g η‖ ≤ ‖g ζ‖ + ‖g η‖ := norm_sub_le _ _
      _ ≤ circleSupNorm g + circleSupNorm g :=
          add_le_add (norm_le_circleSupNorm_of_continuous hcont hζ)
            (norm_le_circleSupNorm_of_continuous hcont hη)
      _ = 2 * circleSupNorm g := by ring
  have h2 : ‖g ζ - g η‖ ≤ (Real.pi / 2) * (M : ℝ) * circleSupNorm g * ‖ζ - η‖ := by
    have hmv := norm_sub_le_rpow_of_contDiff_one (α := 1) le_rfl hcd1 hζ hη
    simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one] at hmv
    exact hmv.trans (by
      calc Real.pi / 2 * circleSupNorm (circleAngularDeriv g) * ‖ζ - η‖
          ≤ Real.pi / 2 * ((M : ℝ) * circleSupNorm g) * ‖ζ - η‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbern (by positivity)) (norm_nonneg _)
        _ = Real.pi / 2 * (M : ℝ) * circleSupNorm g * ‖ζ - η‖ := by ring)
  set a : ℝ := 2 * circleSupNorm g
  set b : ℝ := (Real.pi / 2) * (M : ℝ) * circleSupNorm g * ‖ζ - η‖
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) (circleSupNorm_nonneg g)
  have hb0 : 0 ≤ b := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg M))
    (circleSupNorm_nonneg g)) (norm_nonneg _)
  have hmin : ‖g ζ - g η‖ ≤ a ^ (1 - β) * b ^ β := by
    have hle : ‖g ζ - g η‖ ≤ min a b := le_min h1 h2
    refine hle.trans ?_
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
      · rw [← ha_eq]; exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hb0 _)
      · calc a = a ^ ((1 - β) + β) := by rw [sub_add_cancel, Real.rpow_one]
          _ = a ^ (1 - β) * a ^ β := Real.rpow_add ha_pos (1 - β) β
          _ ≤ a ^ (1 - β) * b ^ β :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha0 hab hβ0.le)
                (Real.rpow_nonneg ha0 _)
    · rw [min_eq_right hba]
      rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
      · rw [← hb_eq]; exact mul_nonneg (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg le_rfl _)
      · calc b = b ^ ((1 - β) + β) := by rw [sub_add_cancel, Real.rpow_one]
          _ = b ^ (1 - β) * b ^ β := Real.rpow_add hb_pos (1 - β) β
          _ ≤ a ^ (1 - β) * b ^ β :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb0 hba (by linarith))
                (Real.rpow_nonneg hb0 _)
  refine hmin.trans_eq ?_
  have hS : 0 ≤ circleSupNorm g := circleSupNorm_nonneg g
  have h1a : a ^ (1 - β) = (2 : ℝ) ^ (1 - β) * (circleSupNorm g) ^ (1 - β) :=
    Real.mul_rpow (by positivity) hS
  have h1b : b ^ β = (Real.pi / 2) ^ β * (M : ℝ) ^ β * (circleSupNorm g) ^ β * ‖ζ - η‖ ^ β := by
    dsimp only [b]
    rw [Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by positivity) hS, Real.mul_rpow (by positivity) (Nat.cast_nonneg M)]
  rw [h1a, h1b, Real.div_rpow Real.pi_pos.le (by positivity)]
  have hS_pow : (circleSupNorm g) ^ (1 - β) * (circleSupNorm g) ^ β = circleSupNorm g := by
    rcases eq_or_lt_of_le hS with hS0 | hSp
    · rw [← hS0, Real.zero_rpow (by linarith), zero_mul]
    · rw [← Real.rpow_add hSp, sub_add_cancel, Real.rpow_one]
  have h2_pow : (2 : ℝ) ^ (1 - β) / (2 : ℝ) ^ β = (2 : ℝ) ^ (1 - 2 * β) := by
    rw [← Real.rpow_sub (by positivity)]; congr 1; ring
  calc (2 : ℝ) ^ (1 - β) * (circleSupNorm g) ^ (1 - β) *
        (Real.pi ^ β / (2 : ℝ) ^ β * (M : ℝ) ^ β * (circleSupNorm g) ^ β * ‖ζ - η‖ ^ β)
      = ((2 : ℝ) ^ (1 - β) / (2 : ℝ) ^ β) * Real.pi ^ β * (M : ℝ) ^ β *
          ((circleSupNorm g) ^ (1 - β) * (circleSupNorm g) ^ β) * ‖ζ - η‖ ^ β := by ring
    _ = (2 : ℝ) ^ (1 - 2 * β) * Real.pi ^ β * (M : ℝ) ^ β * circleSupNorm g * ‖ζ - η‖ ^ β := by
        rw [h2_pow, hS_pow]

/-- Exact polar decomposition of squared distance: for `t, s : ℝ` and `ζ, η ∈ 𝕋`,
`‖t * ζ - s * η‖ ^ 2 = (t - s) ^ 2 + t * s * ‖ζ - η‖ ^ 2`. -/
private lemma norm_sq_polar_sub (t s : ℝ) {ζ η : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (hη : η ∈ Metric.sphere (0 : ℂ) 1) :
    ‖(t : ℂ) * ζ - (s : ℂ) * η‖ ^ 2 = (t - s) ^ 2 + t * s * ‖ζ - η‖ ^ 2 := by
  have hζn : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
  have hηn : ‖η‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hη
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hζsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [← hsq, hζn, one_pow]
  have hηsq : η.re ^ 2 + η.im ^ 2 = 1 := by rw [← hsq, hηn, one_pow]
  rw [hsq, hsq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (t ^ 2 - t * s) * hζsq + (s ^ 2 - t * s) * hηsq

/-- Base (`κ = 0`) annular Hölder seminorm estimate for Laurent polynomials: for `β ∈ (0, 1)`,
there exists `C > 0` such that for any Laurent polynomial `f` of degree `≤ M` and `δ ∈ (0, 1)`,
`domainHolderSeminorm β (symmAnnulus δ) f ≤ C * Real.exp (2 * δ * M) * circleHolderSeminorm β f`. -/
theorem exists_domainHolderSeminorm_symmAnnulus_le_exp_mul {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (f : ℂ → ℂ), IsLaurentPolyOfDegLe M f →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        domainHolderSeminorm β (symmAnnulus δ) f ≤
          C * Real.exp (2 * δ * M) * circleHolderSeminorm β f := by
  obtain ⟨CB, hCB_pos, hCB⟩ := exists_circleSupNorm_angularDeriv_le_holderSeminorm hβ0 hβ1
  refine ⟨Real.exp 1 + 2 * Real.exp 2 * CB, by positivity, fun M f hf δ hδ0 hδ1 ↦ ?_⟩
  have hfh : IsCircleCkHolder 0 β f := isCircleCkHolder_of_isLaurentPolyOfDegLe 0 hβ1.le hf
  have hdiff : DifferentiableOn ℂ f {z : ℂ | z ≠ 0} := differentiableOn_of_isLaurentPolyOfDegLe hf
  have hDtau_deg : IsLaurentPolyOfDegLe M (circleAngularDeriv f) :=
    isLaurentPolyOfDegLe_circleAngularDeriv hf
  have hderiv_bd : ∀ w ∈ symmAnnulus δ,
      ‖deriv f w‖ ≤ Real.exp 1 * Real.exp (δ * M) * CB * (M : ℝ) ^ (1 - β) *
        circleHolderSeminorm β f := by
    intro w hw
    have hw_ne : w ≠ 0 := ne_zero_of_mem_symmAnnulus hw
    have htau_eq : circleAngularDeriv f w = Complex.I * w * deriv f w :=
      circleAngularDeriv_of_hasDerivAt
        (hdiff.differentiableAt (isOpen_ne.mem_nhds hw_ne)).hasDerivAt
    have hnorm_tau : ‖circleAngularDeriv f w‖ = ‖w‖ * ‖deriv f w‖ := by
      rw [htau_eq, norm_mul, norm_mul, Complex.norm_I, one_mul]
    have htau_sup : ‖circleAngularDeriv f w‖ ≤
        Real.exp (δ * M) * (CB * (M : ℝ) ^ (1 - β) * circleHolderSeminorm β f) :=
      (norm_le_exp_mul_circleSupNorm_of_mem_symmAnnulus hDtau_deg hw).trans
        (mul_le_mul_of_nonneg_left (hCB M f hf) (Real.exp_pos _).le)
    have hlo : Real.exp (-δ) < ‖w‖ := (mem_symmAnnulus.mp hw).1
    have hinv_le : ‖w‖⁻¹ ≤ Real.exp 1 := by
      calc ‖w‖⁻¹ ≤ (Real.exp (-δ))⁻¹ := inv_anti₀ (Real.exp_pos _) hlo.le
        _ = Real.exp δ := by rw [Real.exp_neg, inv_inv]
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ1.le
    calc ‖deriv f w‖ = ‖w‖⁻¹ * (‖w‖ * ‖deriv f w‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr hw_ne).ne', one_mul]
      _ = ‖w‖⁻¹ * ‖circleAngularDeriv f w‖ := by rw [hnorm_tau]
      _ ≤ Real.exp 1 * (Real.exp (δ * M) * (CB * (M : ℝ) ^ (1 - β) *
            circleHolderSeminorm β f)) :=
          mul_le_mul hinv_le htau_sup (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp 1 * Real.exp (δ * M) * CB * (M : ℝ) ^ (1 - β) *
            circleHolderSeminorm β f := by ring
  refine domainHolderSeminorm_le (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (circleHolderSeminorm_nonneg β f)) fun z hz w hw ↦ ?_
  have hz_ne : z ≠ 0 := ne_zero_of_mem_symmAnnulus hz
  have hw_ne : w ≠ 0 := ne_zero_of_mem_symmAnnulus hw
  set t : ℝ := ‖z‖
  set s : ℝ := ‖w‖
  set ζ : ℂ := z / (t : ℂ)
  set η : ℂ := w / (s : ℂ)
  have ht_pos : 0 < t := norm_pos_iff.mpr hz_ne
  have hs_pos : 0 < s := norm_pos_iff.mpr hw_ne
  have hζ : ζ ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht_pos, div_self ht_pos.ne']
  have hη : η ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs_pos, div_self hs_pos.ne']
  have hz_eq : z = (t : ℂ) * ζ := by
    dsimp only [ζ]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]
  have hw_eq : w = (s : ℂ) * η := by
    dsimp only [η]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
  have hsq : ‖z - w‖ ^ 2 = (t - s) ^ 2 + t * s * ‖ζ - η‖ ^ 2 := by
    rw [hz_eq, hw_eq]; exact norm_sq_polar_sub t s hζ hη
  have hts_le : |t - s| ≤ ‖z - w‖ := by
    have h1 : (t - s) ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [hsq]; linarith [mul_nonneg (mul_nonneg ht_pos.le hs_pos.le) (sq_nonneg ‖ζ - η‖)]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (z - w))]
    exact Real.sqrt_le_sqrt h1
  have htang_le : ‖ζ - η‖ ≤ Real.exp 1 * ‖z - w‖ := by
    have ht_lo : Real.exp (-δ) < t := (mem_symmAnnulus.mp hz).1
    have hs_lo : Real.exp (-δ) < s := (mem_symmAnnulus.mp hw).1
    have hts_lo : Real.exp (-2 * δ) ≤ t * s := by
      calc Real.exp (-2 * δ) = Real.exp (-δ) * Real.exp (-δ) := by
              rw [← Real.exp_add]; ring_nf
        _ ≤ t * s := mul_le_mul ht_lo.le hs_lo.le (Real.exp_pos _).le ht_pos.le
    have h1 : (Real.exp (-δ) * ‖ζ - η‖) ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-δ) = -2 * δ by push_cast; ring, hsq]
      nlinarith [sq_nonneg (t - s), sq_nonneg ‖ζ - η‖]
    have h2 : Real.exp (-δ) * ‖ζ - η‖ ≤ ‖z - w‖ := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
        Real.sqrt_sq (norm_nonneg _)] at this
    calc ‖ζ - η‖ = Real.exp δ * (Real.exp (-δ) * ‖ζ - η‖) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp δ * ‖z - w‖ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ Real.exp 1 * ‖z - w‖ :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδ1.le) (norm_nonneg _)
  have hpart_tang : ‖f ((t : ℂ) * ζ) - f ((t : ℂ) * η)‖ ≤
      Real.exp 1 * Real.exp (2 * δ * M) * circleHolderSeminorm β f * ‖z - w‖ ^ β := by
    let g : ℂ → ℂ := fun u ↦ f (u * ζ) - f (u * η)
    have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h] at hζ; simp at hζ
    have hη0 : η ≠ 0 := fun h ↦ by rw [h] at hη; simp at hη
    have hg_deg : IsLaurentPolyOfDegLe M g := by
      have h1 := isLaurentPolyOfDegLe_sub (isLaurentPolyOfDegLe_comp_mul hf hζ0)
        (isLaurentPolyOfDegLe_comp_mul hf hη0)
      simpa only [max_self] using h1
    have hg_sup : circleSupNorm g ≤ circleHolderSeminorm β f * ‖ζ - η‖ ^ β := by
      refine circleSupNorm_le fun u hu ↦ ?_
      have hun : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      have huζ : u * ζ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_mul, hun, one_mul]
        simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have huη : u * η ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_mul, hun, one_mul]
        simpa [Metric.mem_sphere, dist_zero_right] using hη
      have hdist : ‖u * ζ - u * η‖ = ‖ζ - η‖ := by
        rw [← mul_sub, norm_mul, hun, one_mul]
      simpa only [g, hdist, Function.iterate_zero, id_eq] using
        norm_sub_le_circleHolderSeminorm hfh.2 huζ huη
    have ht_mem : (t : ℂ) ∈ symmAnnulus δ := by
      rw [mem_symmAnnulus, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact mem_symmAnnulus.mp hz
    have hgt : ‖g (t : ℂ)‖ ≤ Real.exp (δ * M) * circleSupNorm g :=
      norm_le_exp_mul_circleSupNorm_of_mem_symmAnnulus hg_deg ht_mem
    have hexp_le : Real.exp (δ * M) ≤ Real.exp (2 * δ * M) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
    have hrpow_e : (Real.exp 1) ^ β ≤ Real.exp 1 := by
      calc (Real.exp 1) ^ β ≤ (Real.exp 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hβ1.le
        _ = Real.exp 1 := Real.rpow_one _
    have hdist_rpow : ‖ζ - η‖ ^ β ≤ Real.exp 1 * ‖z - w‖ ^ β := by
      calc ‖ζ - η‖ ^ β ≤ (Real.exp 1 * ‖z - w‖) ^ β :=
            Real.rpow_le_rpow (norm_nonneg _) htang_le hβ0.le
        _ = (Real.exp 1) ^ β * ‖z - w‖ ^ β := Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _)
        _ ≤ Real.exp 1 * ‖z - w‖ ^ β :=
            mul_le_mul_of_nonneg_right hrpow_e (Real.rpow_nonneg (norm_nonneg _) _)
    calc ‖f ((t : ℂ) * ζ) - f ((t : ℂ) * η)‖ = ‖g (t : ℂ)‖ := rfl
      _ ≤ Real.exp (δ * M) * (circleHolderSeminorm β f * ‖ζ - η‖ ^ β) :=
          hgt.trans (mul_le_mul_of_nonneg_left hg_sup (Real.exp_pos _).le)
      _ ≤ Real.exp (2 * δ * M) * (circleHolderSeminorm β f * (Real.exp 1 * ‖z - w‖ ^ β)) :=
          mul_le_mul hexp_le
            (mul_le_mul_of_nonneg_left hdist_rpow (circleHolderSeminorm_nonneg β f))
            (mul_nonneg (circleHolderSeminorm_nonneg β f) (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.exp_pos _).le
      _ = Real.exp 1 * Real.exp (2 * δ * M) * circleHolderSeminorm β f * ‖z - w‖ ^ β := by ring
  have hpart_rad : ‖f ((t : ℂ) * η) - f ((s : ℂ) * η)‖ ≤
      2 * Real.exp 2 * CB * Real.exp (2 * δ * M) * circleHolderSeminorm β f * ‖z - w‖ ^ β := by
    let φ : ℝ → ℂ := fun u ↦ f ((u : ℂ) * η)
    set K : ℝ := Real.exp 1 * Real.exp (δ * M) * CB * (M : ℝ) ^ (1 - β) *
      circleHolderSeminorm β f
    have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.exp_pos _).le) hCB_pos.le) (Real.rpow_nonneg (Nat.cast_nonneg M) _))
      (circleHolderSeminorm_nonneg β f)
    have hseg_mem : ∀ u ∈ Set.Ioo (Real.exp (-δ)) (Real.exp δ),
        ((u : ℂ) * η) ∈ symmAnnulus δ := fun u hu ↦ by
      have hu_pos : 0 < u := lt_trans (Real.exp_pos _) hu.1
      rw [mem_symmAnnulus, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos,
        show ‖η‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hη, mul_one]
      exact hu
    have hφ_hd : ∀ u ∈ Set.Ioo (Real.exp (-δ)) (Real.exp δ),
        HasDerivAt φ (deriv f ((u : ℂ) * η) * η) u := fun u hu ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * η) η u := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const η
      have h2 := (hdiff.differentiableAt
        (isOpen_ne.mem_nhds (ne_zero_of_mem_symmAnnulus (hseg_mem u hu)))).hasDerivAt
      exact h2.comp u h1
    have hφ_diff : ∀ u ∈ Set.Ioo (Real.exp (-δ)) (Real.exp δ), DifferentiableAt ℝ φ u :=
      fun u hu ↦ (hφ_hd u hu).differentiableAt
    have hφ_bd : ∀ u ∈ Set.Ioo (Real.exp (-δ)) (Real.exp δ), ‖deriv φ u‖ ≤ K := fun u hu ↦ by
      rw [(hφ_hd u hu).deriv, norm_mul,
        show ‖η‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hη, mul_one]
      exact hderiv_bd _ (hseg_mem u hu)
    have hmv : ‖φ t - φ s‖ ≤ K * |t - s| := by
      have ht_Ioo : t ∈ Set.Ioo (Real.exp (-δ)) (Real.exp δ) := mem_symmAnnulus.mp hz
      have hs_Ioo : s ∈ Set.Ioo (Real.exp (-δ)) (Real.exp δ) := mem_symmAnnulus.mp hw
      have h := (convex_Ioo (Real.exp (-δ)) (Real.exp δ)).norm_image_sub_le_of_norm_deriv_le
        hφ_diff hφ_bd hs_Ioo ht_Ioo
      rwa [Real.norm_eq_abs] at h
    have hts_diff : |t - s| ≤ 2 * Real.exp 1 * δ := by
      obtain ⟨ht1, ht2⟩ := mem_symmAnnulus.mp hz
      obtain ⟨hs1, hs2⟩ := mem_symmAnnulus.mp hw
      have hsub : Real.exp δ - Real.exp (-δ) ≤ 2 * Real.exp 1 * δ := by
        have h1 : 1 - Real.exp (-2 * δ) ≤ 2 * δ := by
          linarith [Real.add_one_le_exp (-2 * δ)]
        calc Real.exp δ - Real.exp (-δ)
            = Real.exp δ * (1 - Real.exp (-2 * δ)) := by
              rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp δ * (2 * δ) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ ≤ Real.exp 1 * (2 * δ) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδ1.le) (by linarith)
          _ = 2 * Real.exp 1 * δ := by ring
      rw [abs_le]; constructor <;> linarith
    have hts_split : |t - s| = |t - s| ^ (1 - β) * |t - s| ^ β := by
      rcases eq_or_lt_of_le (abs_nonneg (t - s)) with h0 | hp
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
    have hpow_2e : (2 * Real.exp 1) ^ (1 - β) ≤ 2 * Real.exp 1 := by
      have hge1 : (1 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 * Real.exp 1) ^ (1 - β) ≤ (2 * Real.exp 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        _ = 2 * Real.exp 1 := Real.rpow_one _
    have hts_rpow : |t - s| ^ (1 - β) ≤ 2 * Real.exp 1 * δ ^ (1 - β) := by
      calc |t - s| ^ (1 - β) ≤ (2 * Real.exp 1 * δ) ^ (1 - β) :=
            Real.rpow_le_rpow (abs_nonneg _) hts_diff (by linarith)
        _ = (2 * Real.exp 1) ^ (1 - β) * δ ^ (1 - β) :=
            Real.mul_rpow (by positivity) hδ0.le
        _ ≤ (2 * Real.exp 1) * δ ^ (1 - β) :=
            mul_le_mul_of_nonneg_right hpow_2e (Real.rpow_nonneg hδ0.le _)
    have hδM_rpow : (M : ℝ) ^ (1 - β) * δ ^ (1 - β) ≤ Real.exp (δ * M) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg M) hδ0.le, mul_comm (M : ℝ) δ]
      have hx : 0 ≤ δ * M := mul_nonneg hδ0.le (Nat.cast_nonneg M)
      have hle1x : (δ * M) ^ (1 - β) ≤ 1 + δ * M := by
        by_cases h1 : δ * M ≤ 1
        · calc (δ * M) ^ (1 - β) ≤ (1 : ℝ) ^ (1 - β) :=
                Real.rpow_le_rpow hx h1 (by linarith)
            _ = 1 := Real.one_rpow _
            _ ≤ 1 + δ * M := by linarith
        · push Not at h1
          calc (δ * M) ^ (1 - β) ≤ (δ * M) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
            _ = δ * M := Real.rpow_one _
            _ ≤ 1 + δ * M := by linarith
      exact hle1x.trans (by linarith [Real.add_one_le_exp (δ * M)])
    have hts_beta : |t - s| ^ β ≤ ‖z - w‖ ^ β :=
      Real.rpow_le_rpow (abs_nonneg _) hts_le hβ0.le
    calc ‖f ((t : ℂ) * η) - f ((s : ℂ) * η)‖ = ‖φ t - φ s‖ := rfl
      _ ≤ K * (|t - s| ^ (1 - β) * |t - s| ^ β) := hts_split ▸ hmv
      _ ≤ K * (2 * Real.exp 1 * δ ^ (1 - β) * ‖z - w‖ ^ β) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hts_rpow hts_beta (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)) hK0
      _ = 2 * (Real.exp 1 * Real.exp 1) * CB * (Real.exp (δ * M) *
            ((M : ℝ) ^ (1 - β) * δ ^ (1 - β))) * circleHolderSeminorm β f * ‖z - w‖ ^ β := by
          dsimp only [K]; ring
      _ ≤ 2 * Real.exp 2 * CB * (Real.exp (δ * M) * Real.exp (δ * M)) *
            circleHolderSeminorm β f * ‖z - w‖ ^ β := by
          rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδM_rpow (Real.exp_pos _).le)
              (by positivity)) (circleHolderSeminorm_nonneg β f))
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = 2 * Real.exp 2 * CB * Real.exp (2 * δ * M) * circleHolderSeminorm β f * ‖z - w‖ ^ β := by
          rw [← Real.exp_add]; ring_nf
  calc ‖f z - f w‖ = ‖(f ((t : ℂ) * ζ) - f ((t : ℂ) * η)) +
          (f ((t : ℂ) * η) - f ((s : ℂ) * η))‖ := by rw [hz_eq, hw_eq]; ring_nf
    _ ≤ ‖f ((t : ℂ) * ζ) - f ((t : ℂ) * η)‖ + ‖f ((t : ℂ) * η) - f ((s : ℂ) * η)‖ :=
        norm_add_le _ _
    _ ≤ (Real.exp 1 + 2 * Real.exp 2 * CB) * Real.exp (2 * δ * M) *
          circleHolderSeminorm β f * ‖z - w‖ ^ β := by linarith

private lemma norm_pow_sub_pow_le_of_sphere (κ : ℕ) {ζ η : ℂ}
    (hζn : ‖ζ‖ = 1) (hηn : ‖η‖ = 1) :
    ‖ζ ^ κ - η ^ κ‖ ≤ (κ : ℝ) * ‖ζ - η‖ := by
  induction κ with
  | zero => simp
  | succ k ih =>
    have hsplit : ζ ^ (k + 1) - η ^ (k + 1) = ζ * (ζ ^ k - η ^ k) + (ζ - η) * η ^ k := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hζn, hηn, one_mul, one_pow, mul_one]
    push_cast; linarith

/-- Bound on `circleSupNorm (iteratedDeriv j f)` and `circleHolderSeminorm β (iteratedDeriv κ f)`
by `circleCkHolderNorm κ β f` for holomorphic `f` on `ℂ \ {0}`. -/
private lemma exists_circle_iteratedDeriv_le_circleCkHolderNorm (κ : ℕ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f {z : ℂ | z ≠ 0} →
      IsCircleCkHolder κ β f →
        (∀ j ≤ κ, circleSupNorm (iteratedDeriv j f) ≤ C * circleCkHolderNorm κ β f) ∧
        circleHolderSeminorm β (iteratedDeriv κ f) ≤ C * circleCkHolderNorm κ β f := by
  classical
  choose a ha using exists_iteratedDeriv_eq_zpow_mul_sum_circleAngularDeriv
  set K : ℝ := max 1 ((Real.pi / 2) * (2 : ℝ) ^ (1 - β))
  have hK0 : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  let S : ℕ → ℝ := fun j ↦ ∑ s ∈ Finset.range (j + 1), ‖a j s‖
  have hS0 : ∀ j, 0 ≤ S j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set C_sup : ℝ := ∑ j ∈ Finset.range (κ + 1), S j
  set C_hol : ℝ := (K + (κ : ℝ) * (2 : ℝ) ^ (1 - β)) * S κ
  refine ⟨C_sup + C_hol + 1, by
    have h1 : 0 ≤ C_sup := Finset.sum_nonneg fun j _ ↦ hS0 j
    have h2 : 0 ≤ C_hol := mul_nonneg (by positivity) (hS0 κ)
    linarith, fun f hf hfh ↦ ?_⟩
  have hNf : 0 ≤ circleCkHolderNorm κ β f := circleCkHolderNorm_nonneg κ β f
  have hsup_j : ∀ j ≤ κ, circleSupNorm (iteratedDeriv j f) ≤ S j * circleCkHolderNorm κ β f := by
    intro j hj
    refine circleSupNorm_le fun ζ hζ ↦ ?_
    have hζn : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζn
    rw [ha j hf hζ0, norm_mul, norm_zpow, hζn, one_zpow, one_mul]
    refine (norm_sum_le _ _).trans ?_
    rw [show S j * circleCkHolderNorm κ β f =
        ∑ s ∈ Finset.range (j + 1), ‖a j s‖ * circleCkHolderNorm κ β f by
      dsimp only [S]; rw [Finset.sum_mul]]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs_le : s ≤ κ := by rw [Finset.mem_range] at hs; omega
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_le_circleSupNorm_of_continuous
          (IsCircleCkHolder.continuous_iterate hfh hs_le) hζ).trans
        (circleSupNorm_iterate_le_circleCkHolderNorm hs_le β f)) (norm_nonneg _)
  have hsup_all : ∀ j ≤ κ,
      circleSupNorm (iteratedDeriv j f) ≤ (C_sup + C_hol + 1) * circleCkHolderNorm κ β f := by
    intro j hj
    have hSj : S j ≤ C_sup := Finset.single_le_sum (fun i _ ↦ hS0 i)
      (Finset.mem_range.mpr (by omega))
    have hCh : 0 ≤ C_hol := mul_nonneg (by positivity) (hS0 κ)
    exact (hsup_j j hj).trans (mul_le_mul_of_nonneg_right (by linarith) hNf)
  have hhol_top : circleHolderSeminorm β (iteratedDeriv κ f) ≤
      (C_sup + C_hol + 1) * circleCkHolderNorm κ β f := by
    have hC_hol : circleHolderSeminorm β (iteratedDeriv κ f) ≤
        C_hol * circleCkHolderNorm κ β f := by
      refine circleHolderSeminorm_le fun ζ hζ η hη ↦ ?_
      have hζn : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hηn : ‖η‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hη
      have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζn
      have hη0 : η ≠ 0 := by rintro rfl; simp at hηn
      have hzpow_lip : ‖ζ ^ (-(κ : ℤ)) - η ^ (-(κ : ℤ))‖ ≤ (κ : ℝ) * ‖ζ - η‖ := by
        have h1 : ζ ^ (-(κ : ℤ)) * ζ ^ κ = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero κ hζ0)]
        have h2 : η ^ (-(κ : ℤ)) * η ^ κ = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero κ hη0)]
        have hinv : ζ ^ (-(κ : ℤ)) - η ^ (-(κ : ℤ)) =
            -(ζ ^ (-(κ : ℤ)) * η ^ (-(κ : ℤ)) * (ζ ^ κ - η ^ κ)) := by
          linear_combination η ^ (-(κ : ℤ)) * h1 - ζ ^ (-(κ : ℤ)) * h2
        rw [hinv, norm_neg, norm_mul, norm_mul, norm_zpow, norm_zpow, hζn, hηn, one_zpow, one_mul,
          one_mul]
        exact norm_pow_sub_pow_le_of_sphere κ hζn hηn
      have hzpow_hol : ‖ζ ^ (-(κ : ℤ)) - η ^ (-(κ : ℤ))‖ ≤
          (κ : ℝ) * (2 : ℝ) ^ (1 - β) * ‖ζ - η‖ ^ β := by
        have hdist2 : ‖ζ - η‖ ≤ 2 := by
          calc ‖ζ - η‖ ≤ ‖ζ‖ + ‖η‖ := norm_sub_le _ _
            _ = 2 := by rw [hζn, hηn]; norm_num
        have hsplit : ‖ζ - η‖ ≤ (2 : ℝ) ^ (1 - β) * ‖ζ - η‖ ^ β := by
          rcases eq_or_lt_of_le (norm_nonneg (ζ - η)) with h0 | hp
          · rw [← h0]; positivity
          · calc ‖ζ - η‖ = ‖ζ - η‖ ^ ((1 - β) + β) := by rw [sub_add_cancel, Real.rpow_one]
              _ = ‖ζ - η‖ ^ (1 - β) * ‖ζ - η‖ ^ β := Real.rpow_add hp (1 - β) β
              _ ≤ (2 : ℝ) ^ (1 - β) * ‖ζ - η‖ ^ β :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow (norm_nonneg _) hdist2 (by linarith))
                    (Real.rpow_nonneg (norm_nonneg _) _)
        exact hzpow_lip.trans ((mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg κ)).trans_eq
          (by ring))
      rw [ha κ hf hζ0, ha κ hf hη0]
      set Fζ : ℂ := ∑ s ∈ Finset.range (κ + 1), a κ s * (circleAngularDeriv^[s] f) ζ
      set Fη : ℂ := ∑ s ∈ Finset.range (κ + 1), a κ s * (circleAngularDeriv^[s] f) η
      have hF_diff : ‖Fζ - Fη‖ ≤ K * S κ * circleCkHolderNorm κ β f * ‖ζ - η‖ ^ β := by
        dsimp only [Fζ, Fη]
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        rw [show K * S κ * circleCkHolderNorm κ β f * ‖ζ - η‖ ^ β =
            ∑ s ∈ Finset.range (κ + 1),
              ‖a κ s‖ * (K * circleCkHolderNorm κ β f * ‖ζ - η‖ ^ β) by
          dsimp only [S]
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs_le : s ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (IsCircleCkHolder.norm_sub_iterate_le hβ1.le hfh hs_le hζ hη) (norm_nonneg _)
      have hF_sup : ‖Fη‖ ≤ S κ * circleCkHolderNorm κ β f := by
        dsimp only [Fη]
        refine (norm_sum_le _ _).trans ?_
        rw [show S κ * circleCkHolderNorm κ β f =
            ∑ s ∈ Finset.range (κ + 1), ‖a κ s‖ * circleCkHolderNorm κ β f by
          dsimp only [S]; rw [Finset.sum_mul]]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs_le : s ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          ((norm_le_circleSupNorm_of_continuous (IsCircleCkHolder.continuous_iterate hfh hs_le)
            hη).trans (circleSupNorm_iterate_le_circleCkHolderNorm hs_le β f)) (norm_nonneg _)
      rw [show ζ ^ (-(κ : ℤ)) * Fζ - η ^ (-(κ : ℤ)) * Fη =
          ζ ^ (-(κ : ℤ)) * (Fζ - Fη) + (ζ ^ (-(κ : ℤ)) - η ^ (-(κ : ℤ))) * Fη by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_zpow, hζn, one_zpow, one_mul]
      have h2 := mul_le_mul hzpow_hol hF_sup (norm_nonneg _) (by positivity)
      exact (add_le_add hF_diff h2).trans_eq (by dsimp only [C_hol]; ring)
    have hCs : 0 ≤ C_sup := Finset.sum_nonneg fun j _ ↦ hS0 j
    exact hC_hol.trans (mul_le_mul_of_nonneg_right (by linarith) hNf)
  exact ⟨hsup_all, hhol_top⟩

/-- **Annular Fourier Master Lemma (Wirtinger norm)** (`lem:Fourier-Master`): for `κ : ℕ` and
`β ∈ (0, 1)`, there exists `c > 0` such that for any Laurent polynomial `f` of degree `≤ M` and
`δ ∈ (0, 1)`, `f ∈ IsDomainCkHolder κ β (symmAnnulus δ)` and
`domainCkHolderNorm κ β (symmAnnulus δ) f ≤ c * Real.exp (2 * δ * M) * circleCkHolderNorm κ β f`. -/
theorem exists_domainCkHolderNorm_symmAnnulus_le_exp_mul (κ : ℕ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) (f : ℂ → ℂ), IsLaurentPolyOfDegLe M f →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        IsDomainCkHolder κ β (symmAnnulus δ) f ∧
        domainCkHolderNorm κ β (symmAnnulus δ) f ≤
          c * Real.exp (2 * δ * M) * circleCkHolderNorm κ β f := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_domainHolderSeminorm_symmAnnulus_le_exp_mul hβ0 hβ1
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_circle_iteratedDeriv_le_circleCkHolderNorm κ hβ0 hβ1
  refine ⟨((κ : ℝ) + 1) * Real.exp κ * C₁ + C₀ * Real.exp (2 * κ) * C₁, by positivity,
    fun M f hf δ hδ0 hδ1 ↦ ?_⟩
  set U := symmAnnulus δ
  have hU_open : IsOpen U := isOpen_symmAnnulus δ
  have hdiff : DifferentiableOn ℂ f {z : ℂ | z ≠ 0} := differentiableOn_of_isLaurentPolyOfDegLe hf
  have hdiffU : DifferentiableOn ℂ f U := hdiff.mono fun _ hz ↦ ne_zero_of_mem_symmAnnulus hz
  have hfh : IsCircleCkHolder κ β f := isCircleCkHolder_of_isLaurentPolyOfDegLe κ hβ1.le hf
  have ⟨hcirc_sup, hcirc_hol⟩ := hC₁ f hdiff hfh
  have hsup_j : ∀ j ≤ κ, domainSupNorm U (iteratedDeriv j f) ≤
      Real.exp κ * Real.exp (2 * δ * M) * C₁ * circleCkHolderNorm κ β f := by
    intro j hj
    have hdeg_j : IsLaurentPolyOfDegLe (M + j) (iteratedDeriv j f) :=
      isLaurentPolyOfDegLe_iteratedDeriv j hf
    have h1 := domainSupNorm_symmAnnulus_le_exp_mul_circleSupNorm hdeg_j δ
    have hexp : Real.exp (δ * (M + j : ℕ)) ≤ Real.exp κ * Real.exp (2 * δ * M) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have hj_le : (j : ℝ) ≤ κ := Nat.cast_le.mpr hj
      nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) j]
    exact (h1.trans (mul_le_mul hexp (hcirc_sup j hj) (circleSupNorm_nonneg _)
      (by positivity))).trans_eq (by ring)
  have hhol_κ : domainHolderSeminorm β U (iteratedDeriv κ f) ≤
      C₀ * Real.exp (2 * κ) * Real.exp (2 * δ * M) * C₁ * circleCkHolderNorm κ β f := by
    have hdeg_κ : IsLaurentPolyOfDegLe (M + κ) (iteratedDeriv κ f) :=
      isLaurentPolyOfDegLe_iteratedDeriv κ hf
    have h1 := hC₀ (M + κ) (iteratedDeriv κ f) hdeg_κ hδ0 hδ1
    have hexp : Real.exp (2 * δ * (M + κ : ℕ)) ≤ Real.exp (2 * κ) * Real.exp (2 * δ * M) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) κ]
    exact (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp hC₀_pos.le) hcirc_hol
      (circleHolderSeminorm_nonneg β _) (by positivity))).trans_eq (by ring)
  have hIsDom : IsDomainCkHolder κ β U f := by
    refine ⟨(hdiffU.contDiffOn hU_open (n := (κ : ℕ))).restrict_scalars ℝ,
      fun m n _ ↦ ?_, fun m n hmn ↦ ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn
      · refine ⟨Real.exp (δ * (M + m : ℕ)) * circleSupNorm (iteratedDeriv m f),
          fun _ ⟨z, hz, hr⟩ ↦ ?_⟩
        rw [← hr]; dsimp only
        rw [iteratedWirtinger_zero_right_eq_iteratedDeriv_of_differentiableOn hU_open hdiffU m hz]
        exact norm_le_exp_mul_circleSupNorm_of_mem_symmAnnulus
          (isLaurentPolyOfDegLe_iteratedDeriv m hf) hz
      · refine ⟨0, fun _ ⟨z, hz, hr⟩ ↦ ?_⟩
        rw [← hr]; dsimp only
        rw [iteratedWirtinger_eq_zero_of_differentiableOn hU_open hdiffU (Nat.pos_of_ne_zero hn) hz,
          norm_zero]
    · rcases eq_or_ne n 0 with rfl | hn
      · have hm : m = κ := by omega
        subst hm
        have hdeg_m : IsLaurentPolyOfDegLe (M + m) (iteratedDeriv m f) :=
          isLaurentPolyOfDegLe_iteratedDeriv m hf
        have hdiff_m : DifferentiableOn ℂ (iteratedDeriv m f) {z : ℂ | z ≠ 0} :=
          differentiableOn_of_isLaurentPolyOfDegLe hdeg_m
        have hdeg_m1 : IsLaurentPolyOfDegLe (M + (m + 1)) (iteratedDeriv (m + 1) f) :=
          isLaurentPolyOfDegLe_iteratedDeriv (m + 1) hf
        set L : ℝ := Real.exp (δ * (M + (m + 1) : ℕ)) * circleSupNorm (iteratedDeriv (m + 1) f)
        have hL0 : 0 ≤ L := mul_nonneg (Real.exp_pos _).le (circleSupNorm_nonneg _)
        have hfderiv : ∀ z ∈ U, ‖fderiv ℝ (iteratedDeriv m f) z‖ ≤ L := fun z hz ↦ by
          have hz_ne : z ≠ 0 := ne_zero_of_mem_symmAnnulus hz
          have hd : DifferentiableAt ℂ (iteratedDeriv m f) z :=
            hdiff_m.differentiableAt (isOpen_ne.mem_nhds hz_ne)
          calc ‖fderiv ℝ (iteratedDeriv m f) z‖
              ≤ ‖wirtingerPartial (iteratedDeriv m f) z‖ +
                  ‖wirtingerConjPartial (iteratedDeriv m f) z‖ := norm_fderiv_le_wirtinger _ _
            _ = ‖iteratedDeriv (m + 1) f z‖ := by
                rw [wirtingerPartial_eq_deriv hd, wirtingerConjPartial_eq_zero hd, norm_zero,
                  add_zero, ← iteratedDeriv_succ]
            _ ≤ L := norm_le_exp_mul_circleSupNorm_of_mem_symmAnnulus hdeg_m1 hz
        have hlip : ∀ z ∈ U, ∀ w ∈ U,
            ‖iteratedDeriv m f z - iteratedDeriv m f w‖ ≤ (1 + Real.pi / 2) * L * ‖z - w‖ :=
          fun z hz w hw ↦ norm_sub_le_openAnnulus_of_fderiv (Real.exp_pos (-δ)).le hL0
            ((hdiff_m.mono fun _ hu ↦ ne_zero_of_mem_symmAnnulus hu).restrictScalars ℝ)
            hfderiv hz hw
        refine ⟨(1 + Real.pi / 2) * L * max 1 (2 * Real.exp δ),
          mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _)), fun z hz w hw ↦ ?_⟩
        rw [iteratedWirtinger_zero_right_eq_iteratedDeriv_of_differentiableOn hU_open hdiffU m hz,
          iteratedWirtinger_zero_right_eq_iteratedDeriv_of_differentiableOn hU_open hdiffU m hw]
        exact norm_sub_le_rpow_of_lipschitz (by positivity) hβ0.le hβ1.le
          (fun u hu ↦ (mem_symmAnnulus.mp hu).2.le) hlip hz hw
      · refine ⟨0, le_rfl, fun z hz w hw ↦ ?_⟩
        rw [iteratedWirtinger_eq_zero_of_differentiableOn hU_open hdiffU (Nat.pos_of_ne_zero hn) hz,
          iteratedWirtinger_eq_zero_of_differentiableOn hU_open hdiffU (Nat.pos_of_ne_zero hn) hw,
          sub_self, norm_zero, zero_mul]
  refine ⟨hIsDom, ?_⟩
  rw [domainCkHolderNorm_def]
  have hsum_sup : ∑ s ∈ Finset.range (κ + 1), ∑ p ∈ Finset.antidiagonal s,
        domainSupNorm U (iteratedWirtinger p.1 p.2 f) =
      ∑ s ∈ Finset.range (κ + 1), domainSupNorm U (iteratedDeriv s f) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (s, 0)]
    · exact domainSupNorm_congr fun z hz ↦
        iteratedWirtinger_zero_right_eq_iteratedDeriv_of_differentiableOn hU_open hdiffU s hz
    · intro p hp hne
      have hp2 : 0 < p.2 := by
        have := Finset.mem_antidiagonal.mp hp
        by_contra h0; push Not at h0
        have hp20 : p.2 = 0 := Nat.eq_zero_of_le_zero h0
        exact hne (Prod.ext (by omega) hp20)
      rw [domainSupNorm_congr (g := (0 : ℂ → ℂ)) fun z hz ↦
        iteratedWirtinger_eq_zero_of_differentiableOn hU_open hdiffU hp2 hz, domainSupNorm_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr (add_zero s))
  have hsum_hol : ∑ p ∈ Finset.antidiagonal κ,
        domainHolderSeminorm β U (iteratedWirtinger p.1 p.2 f) =
      domainHolderSeminorm β U (iteratedDeriv κ f) := by
    rw [Finset.sum_eq_single (κ, 0)]
    · exact domainHolderSeminorm_congr fun z hz ↦
        iteratedWirtinger_zero_right_eq_iteratedDeriv_of_differentiableOn hU_open hdiffU κ hz
    · intro p hp hne
      have hp2 : 0 < p.2 := by
        have := Finset.mem_antidiagonal.mp hp
        by_contra h0; push Not at h0
        have hp20 : p.2 = 0 := Nat.eq_zero_of_le_zero h0
        exact hne (Prod.ext (by omega) hp20)
      rw [domainHolderSeminorm_congr (g := (0 : ℂ → ℂ)) fun z hz ↦
        iteratedWirtinger_eq_zero_of_differentiableOn hU_open hdiffU hp2 hz,
        domainHolderSeminorm_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr (add_zero κ))
  rw [hsum_sup, hsum_hol]
  have h1 : ∑ s ∈ Finset.range (κ + 1), domainSupNorm U (iteratedDeriv s f) ≤
      ((κ : ℝ) + 1) * Real.exp κ * Real.exp (2 * δ * M) * C₁ * circleCkHolderNorm κ β f := by
    calc ∑ s ∈ Finset.range (κ + 1), domainSupNorm U (iteratedDeriv s f)
        ≤ ∑ _s ∈ Finset.range (κ + 1),
            (Real.exp κ * Real.exp (2 * δ * M) * C₁ * circleCkHolderNorm κ β f) :=
          Finset.sum_le_sum fun s hs ↦ hsup_j s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
      _ = ((κ : ℝ) + 1) * Real.exp κ * Real.exp (2 * δ * M) * C₁ *
            circleCkHolderNorm κ β f := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  exact (add_le_add h1 hhol_κ).trans_eq (by ring)

/-- **Annular Fourier Master Lemma (Polar norm)** (`lem:Fourier-Master`): for `κ : ℕ` and
`β ∈ (0, 1)`, there exists `c > 0` such that for any Laurent polynomial `f` of degree `≤ M` and
`δ ∈ (0, 1)`, `f ∈ IsAnnulusCkHolder κ β (symmAnnulus δ)` and
`annulusCkHolderNorm κ β (symmAnnulus δ) f ≤ c * exp (2 * δ * M) * circleCkHolderNorm κ β f`. -/
theorem exists_annulusCkHolderNorm_symmAnnulus_le_exp_mul (κ : ℕ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) (f : ℂ → ℂ), IsLaurentPolyOfDegLe M f →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        IsAnnulusCkHolder κ β (symmAnnulus δ) f ∧
        annulusCkHolderNorm κ β (symmAnnulus δ) f ≤
          c * Real.exp (2 * δ * M) * circleCkHolderNorm κ β f := by
  obtain ⟨cD, hcD_pos, hD⟩ := exists_domainCkHolderNorm_symmAnnulus_le_exp_mul κ hβ0 hβ1
  obtain ⟨CE, hCE_pos, hE⟩ := exists_annulusCkHolderNorm_le_domainCkHolderNorm
    (r₀ := Real.exp (-1)) (R₀ := Real.exp 1) κ (Real.exp_pos (-1))
  refine ⟨CE * cD, mul_pos hCE_pos hcD_pos, fun M f hf δ hδ0 hδ1 ↦ ?_⟩
  have ⟨hdom, hdom_le⟩ := hD M f hf hδ0 hδ1
  have hr : Real.exp (-1) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
  have hR : Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ1.le
  rw [symmAnnulus_def] at hdom hdom_le ⊢
  have ⟨hann, hann_le⟩ := hE hr hR hβ0.le hβ1.le hdom
  exact ⟨hann, (hann_le.trans (mul_le_mul_of_nonneg_left hdom_le hCE_pos.le)).trans_eq (by ring)⟩

end Complex
