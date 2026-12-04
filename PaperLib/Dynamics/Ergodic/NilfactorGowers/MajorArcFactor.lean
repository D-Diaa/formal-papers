/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.NilfactorGowers.ShellGaussBound

import PaperLib.Dynamics.NilfactorGowers.ContPolySquare
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Major-Arc Shell Parameters, Factorizations, and Interpolation Helpers

This module defines the parameterized Ionescu--Wainger shell parameters (`shellQ`, `shellRadius`,
`shellGaussRadius`, `shellBigRadius`, `shellBigScale`) in `PaperLib.Dynamics.NilfactorGowers`,
establishes support finiteness and unit-cube measurability/boundedness properties, proves the exact
operator decomposition `arithAvg_eq_discMult_minorArcRem_add_sum_shellMajorA` and exact tensor
factorizations `discMult_shellMajorC_eq_comp_iwSet` and `discMult_shellMajorC_eq_comp_periodize`,
and provides unconditional Marcinkiewicz interpolation, Magyar--Stein--Wainger periodic sampling,
and parameterized high-scale geometric domination bounds under standard Lean axioms.

## Main definitions
- `shellQ`: least common denominator of all rationals in `iwSet d (2 ^ s) ρ`.
- `shellRadius`: parameterized shell-$s$ isotropic bump radius
  $r_s = r_0 \exp(-C_r (2^s)^\rho)$.
- `shellGaussRadius`: high-scale shell-$s$ Gauss-bump radius
  $r_G(s) = \min(r_s, \kappa / Q_s)$.
- `shellBigRadius`: high-scale periodic-model bump radius $r_{\mathrm{big}}(s) = r_G(s) / 2$.
- `shellBigScale`: high-scale transition index
  $K_{\mathrm{big}}(s) = \max(K_{\mathrm{init}}, K_{\mathrm{dom}}, C_K (s + 1) 2^s)$.

## Main results
- `arithAvg_eq_discMult_minorArcRem_add_sum_shellMajorA`: exact operator decomposition of `arithAvg`
  into the minor-arc remainder and active shells.
- `discMult_shellMajorC_eq_comp_iwSet`, `discMult_shellMajorC_eq_comp_periodize`: exact operator
  factorizations of `shellMajorC` through `shellGaussMult` and `multiFreqMult` / `periodize`.
- `eLpNorm_discMult_interp_of_Linf_Lq`, `exists_discMult_interp_exponents`: unconditional $\ell^p$
  interpolation between $\ell^2$ and $\ell^q$ for discrete multipliers.
- `exists_eLpNorm_discMult_periodize_contPoly_smoothBump_le`: unconditional $\ell^q(\mathbb{Z}^d)$
  periodic-sampling bound for periodized continuous polynomial multipliers.
- `exists_shellScale_geometry_of_ge`, `exists_shellBigScale_geometry`: parameterized high-scale
  domination and geometric compatibility bounds for every shell $s$.

## References
- R. C. Vaughan, *The Hardy--Littlewood Method*, 2nd ed., Cambridge Tracts in Math. 125,
  Cambridge Univ. Press, 1997 (DOI: `10.1017/CBO9780511470929`).
- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Math. Ser. 43, Princeton Univ. Press, 1993.
- A. D. Ionescu and S. Wainger, *$L^p$ boundedness of discrete singular Radon transforms*,
  J. Amer. Math. Soc. 19 (2006), 357--383 (published online 2005;
  DOI: `10.1090/S0894-0347-05-00508-4`).
- M. Mirek, E. M. Stein, and B. Trojan, *$\ell^p(\mathbb{Z}^d)$-estimates for discrete operators of
  Radon type: Variational estimates*, Invent. Math. 209 (2017), 665--748
  (DOI: `10.1007/s00222-017-0718-4`).
- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989),
  5--45 (DOI: `10.1007/BF02698838`).
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory
open MeasureTheory.ContPolyCurve MeasureTheory.GaussSampling MeasureTheory.AnisoBump
open MeasureTheory.MajorArcApprox MeasureTheory.IonescuWainger MeasureTheory.PolyArcBridge
open MeasureTheory.PrimeGaussSplit MeasureTheory.DiscDensity MeasureTheory.ArcParams
open MeasureTheory.ShortStepBounds MeasureTheory.PeriodicShellModel MeasureTheory.ShellGaussBound
open MeasureTheory.LatticeTransference

namespace PaperLib.Dynamics.NilfactorGowers

public section

/-! ### 1. Public Shell Parameters and Elementary Properties -/

/-- Least common denominator of all rationals in `iwSet d (2 ^ s) ρ`. -/
@[expose] noncomputable def shellQ (d : ℕ) (ρ : ℝ) (s : ℕ) : ℕ :=
  (iwSet d (2 ^ s) ρ).lcm qDen

theorem shellQ_def (d : ℕ) (ρ : ℝ) (s : ℕ) :
    shellQ d ρ s = (iwSet d (2 ^ s) ρ).lcm qDen := rfl

theorem shellQ_pos (d : ℕ) (ρ : ℝ) (s : ℕ) : 0 < shellQ d ρ s := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  obtain ⟨θ, _, hθ0⟩ := Finset.lcm_eq_zero_iff.mp h0
  exact (qDen_pos θ).ne' hθ0

/-- Parameterized shell-$s$ isotropic bump radius $r_s = r_0 e^{-C_r (2^s)^\rho}$. -/
@[expose] noncomputable def shellRadius (r₀ C_r ρ : ℝ) (s : ℕ) : ℝ :=
  r₀ * Real.exp (-C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ)

theorem shellRadius_apply (r₀ C_r ρ : ℝ) (s : ℕ) :
    shellRadius r₀ C_r ρ s = r₀ * Real.exp (-C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ) := rfl

theorem shellRadius_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (C_r ρ : ℝ) (s : ℕ) :
    0 < shellRadius r₀ C_r ρ s := by
  rw [shellRadius_apply]; positivity

@[simp]
theorem shellRadius_zero (C_r ρ : ℝ) (s : ℕ) : shellRadius 0 C_r ρ s = 0 := by
  rw [shellRadius_apply, zero_mul]

theorem shellRadius_nonneg {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (C_r ρ : ℝ) (s : ℕ) :
    0 ≤ shellRadius r₀ C_r ρ s := by
  rw [shellRadius_apply]; positivity

@[gcongr]
theorem shellRadius_mono {r₀ r₀' : ℝ} (h : r₀ ≤ r₀') (C_r ρ : ℝ) (s : ℕ) :
    shellRadius r₀ C_r ρ s ≤ shellRadius r₀' C_r ρ s := by
  rw [shellRadius_apply, shellRadius_apply]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem shellRadius_le {r₀ C_r ρ : ℝ} (hr₀ : 0 ≤ r₀) (hC_r : 0 ≤ C_r) (s : ℕ) :
    shellRadius r₀ C_r ρ s ≤ r₀ := by
  rw [shellRadius_apply]
  have hexp : Real.exp (-C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ := by positivity
      linarith)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hr₀

/-- High-scale shell-$s$ Gauss-bump radius $r_G(s) = \min(r_s, \kappa / Q_s)$. -/
@[expose] noncomputable def shellGaussRadius (d : ℕ) (r₀ κ C_r ρ : ℝ) (s : ℕ) : ℝ :=
  min (shellRadius r₀ C_r ρ s) (κ / (shellQ d ρ s : ℝ))

theorem shellGaussRadius_apply (d : ℕ) (r₀ κ C_r ρ : ℝ) (s : ℕ) :
    shellGaussRadius d r₀ κ C_r ρ s = min (shellRadius r₀ C_r ρ s) (κ / (shellQ d ρ s : ℝ)) :=
  rfl

theorem shellGaussRadius_nonneg (d : ℕ) {r₀ κ : ℝ} (hr₀ : 0 ≤ r₀) (hκ : 0 ≤ κ) (C_r ρ : ℝ)
    (s : ℕ) : 0 ≤ shellGaussRadius d r₀ κ C_r ρ s := by
  rw [shellGaussRadius_apply]
  exact le_min (shellRadius_nonneg hr₀ C_r ρ s) (div_nonneg hκ (Nat.cast_nonneg _))

@[gcongr]
theorem shellGaussRadius_mono (d : ℕ) {r₀ r₀' κ κ' : ℝ} (hr : r₀ ≤ r₀') (hκ : κ ≤ κ')
    (C_r ρ : ℝ) (s : ℕ) :
    shellGaussRadius d r₀ κ C_r ρ s ≤ shellGaussRadius d r₀' κ' C_r ρ s := by
  rw [shellGaussRadius_apply, shellGaussRadius_apply]
  exact min_le_min (shellRadius_mono hr C_r ρ s) (div_le_div_of_nonneg_right hκ (Nat.cast_nonneg _))

theorem shellGaussRadius_pos (d : ℕ) {r₀ κ : ℝ} (hr₀ : 0 < r₀) (hκ : 0 < κ) (C_r ρ : ℝ)
    (s : ℕ) : 0 < shellGaussRadius d r₀ κ C_r ρ s := by
  rw [shellGaussRadius_apply]
  exact lt_min (shellRadius_pos hr₀ C_r ρ s)
    (div_pos hκ (Nat.cast_pos.mpr (shellQ_pos d ρ s)))

/-- High-scale periodic-model bump radius $r_{\mathrm{big}}(s) = r_G(s) / 2$. -/
@[expose] noncomputable def shellBigRadius (d : ℕ) (r₀ κ C_r ρ : ℝ) (s : ℕ) : ℝ :=
  shellGaussRadius d r₀ κ C_r ρ s / 2

theorem shellBigRadius_apply (d : ℕ) (r₀ κ C_r ρ : ℝ) (s : ℕ) :
    shellBigRadius d r₀ κ C_r ρ s = shellGaussRadius d r₀ κ C_r ρ s / 2 := rfl

theorem shellBigRadius_pos (d : ℕ) {r₀ κ : ℝ} (hr₀ : 0 < r₀) (hκ : 0 < κ) (C_r ρ : ℝ)
    (s : ℕ) : 0 < shellBigRadius d r₀ κ C_r ρ s :=
  half_pos (shellGaussRadius_pos d hr₀ hκ C_r ρ s)

theorem shellBigRadius_nonneg (d : ℕ) {r₀ κ : ℝ} (hr₀ : 0 ≤ r₀) (hκ : 0 ≤ κ) (C_r ρ : ℝ)
    (s : ℕ) : 0 ≤ shellBigRadius d r₀ κ C_r ρ s := by
  rw [shellBigRadius_apply]
  exact div_nonneg (shellGaussRadius_nonneg d hr₀ hκ C_r ρ s) (by norm_num)

@[gcongr]
theorem shellBigRadius_mono (d : ℕ) {r₀ r₀' κ κ' : ℝ} (hr : r₀ ≤ r₀') (hκ : κ ≤ κ')
    (C_r ρ : ℝ) (s : ℕ) :
    shellBigRadius d r₀ κ C_r ρ s ≤ shellBigRadius d r₀' κ' C_r ρ s := by
  rw [shellBigRadius_apply, shellBigRadius_apply]
  exact div_le_div_of_nonneg_right (shellGaussRadius_mono d hr hκ C_r ρ s) (by norm_num)

/-- High-scale transition index $K_{\mathrm{big}}(s) = \max(K_{\mathrm{init}}, K_{\mathrm{dom}},
C_K (s + 1) 2^s)$. -/
@[expose] def shellBigScale (K_init K_dom C_K s : ℕ) : ℕ :=
  max K_init (max K_dom (C_K * (s + 1) * 2 ^ s))

theorem shellBigScale_apply (K_init K_dom C_K s : ℕ) :
    shellBigScale K_init K_dom C_K s = max K_init (max K_dom (C_K * (s + 1) * 2 ^ s)) := rfl

@[gcongr]
theorem shellBigScale_mono {K_init K_init' K_dom K_dom' C_K C_K' s s' : ℕ}
    (h₁ : K_init ≤ K_init') (h₂ : K_dom ≤ K_dom') (h₃ : C_K ≤ C_K') (h₄ : s ≤ s') :
    shellBigScale K_init K_dom C_K s ≤ shellBigScale K_init' K_dom' C_K' s' := by
  rw [shellBigScale_apply, shellBigScale_apply]
  exact max_le_max h₁ (max_le_max h₂
    (Nat.mul_le_mul (Nat.mul_le_mul h₃ (Nat.add_le_add_right h₄ 1))
      (Nat.pow_le_pow_right (by decide) h₄)))

private lemma succ_le_two_pow (s : ℕ) : s + 1 ≤ 2 ^ s := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    rw [pow_succ]; omega

theorem shellBigScale_le_pow (K_init K_dom C_K s : ℕ) :
    shellBigScale K_init K_dom C_K s ≤ 2 ^ ((K_init + K_dom + C_K) + 2 * s) := by
  set C₀ : ℕ := K_init + K_dom + C_K
  have hC₀ : C₀ ≤ 2 ^ C₀ := Nat.lt_two_pow_self.le
  have hpow_mono : 2 ^ C₀ ≤ 2 ^ (C₀ + 2 * s) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  rw [shellBigScale_apply]
  refine max_le (le_trans (by omega) hpow_mono) (max_le (le_trans (by omega) hpow_mono) ?_)
  have hCK : C_K ≤ 2 ^ C₀ := le_trans (by omega) hC₀
  have hs1 : s + 1 ≤ 2 ^ s := succ_le_two_pow s
  calc C_K * (s + 1) * 2 ^ s
      ≤ 2 ^ C₀ * 2 ^ s * 2 ^ s := Nat.mul_le_mul (Nat.mul_le_mul hCK hs1) le_rfl
    _ = 2 ^ (C₀ + 2 * s) := by rw [← pow_add, ← pow_add]; congr 1; omega

/-! ### 2. Unit-Cube Properties, Support Finiteness, and Exact Factorizations -/

/-- `arithAvg d isPrime N f` has finite support whenever `f` has finite support. -/
theorem support_arithAvg_finite {d N : ℕ} (isPrime : Bool) {f : (Fin d → ℤ) → ℂ}
    (hf : f.support.Finite) : (arithAvg d isPrime N f).support.Finite := by
  let S : Set (Fin d → ℤ) :=
    ⋃ n ∈ (Finset.Icc 1 N : Set ℕ), (fun x : Fin d → ℤ ↦ x - polyVec d n) '' f.support
  have hS_fin : S.Finite := (Finset.finite_toSet _).biUnion fun _ _ ↦ hf.image _
  refine hS_fin.subset fun m hm ↦ ?_
  have hne : arithAvg d isPrime N f m ≠ 0 := hm
  have hex : ∃ n ∈ Finset.Icc 1 N, f (m + polyVec d n) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    cases isPrime
    · simp only [arithAvg_false, polyLatticeAvg_apply]
      rw [Finset.sum_eq_zero fun n hn ↦ hall n hn, mul_zero]
    · simp only [arithAvg_true, vonMangoldtLatticeAvg_apply]
      rw [Finset.sum_eq_zero fun n hn ↦ by rw [hall n hn, mul_zero], mul_zero]
  obtain ⟨n, hn, hfn⟩ := hex
  refine Set.mem_biUnion (Finset.mem_coe.mpr hn) ⟨m + polyVec d n, hfn, ?_⟩
  ext j; simp

theorem summable_of_finSupport {d : ℕ} {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) :
    Summable fun n : Fin d → ℤ ↦ ‖f n‖ :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
    rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hn), norm_zero]

/-- `shellGaussMult` maps finitely supported functions into $\ell^1(\mathbb{Z}^d)$. -/
theorem summable_norm_discMult_shellGaussMult {d : ℕ} (isPrime : Bool) (ρ : ℝ) (s : ℕ)
    {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) :
    Summable fun n : Fin d → ℤ ↦ ‖discMult (shellGaussMult d isPrime ρ s r) f n‖ := by
  have heq : shellGaussMult d isPrime ρ s r = fun ξ ↦ ∑ θ ∈ iwShell d ρ s,
      arithGaussAt d isPrime θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) :=
    funext fun ξ ↦ shellGaussMult_apply d isPrime ρ s r ξ
  rw [heq]
  exact summable_norm_discMult_sum_periodize_smoothBump (iwShell d ρ s)
    (arithGaussAt d isPrime) hr hr4 hf

theorem norm_contPoly_mul_smoothBump_le_one (d : ℕ) (t r : ℝ) (β : Fin d → ℝ) :
    ‖contPolyMult d t β * smoothBump d r β‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (norm_contPolyMult_le_one d t β) (norm_smoothBump_le_one d r β)
    (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem norm_contPoly_mul_anisoSmoothBump_le_one (d : ℕ) (t : ℝ) (η : Fin d → ℝ) (β : Fin d → ℝ) :
    ‖contPolyMult d t β * anisoSmoothBump d η β‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (norm_contPolyMult_le_one d t β) (norm_anisoSmoothBump_le_one d η β)
    (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem unitCube_props_of_multiFreq {d : ℕ} (Θ : Finset (Fin d → ℚ))
    {R B : ℝ} {m : (Fin d → ℝ) → ℂ} (hm : AEStronglyMeasurable m volume)
    (hmb : ∀ ξ, ‖m ξ‖ ≤ B) (hsupp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0) :
    AEStronglyMeasurable (multiFreqMult Θ m) (volume.restrict (unitCube d)) ∧
      ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖multiFreqMult Θ m ξ‖ ≤ C := by
  obtain ⟨hmeas, C, hC⟩ := multiFreqMult_unitCube_props Θ hm hmb hsupp
  exact ⟨hmeas, C, (ae_restrict_iff' (measurableSet_unitCube d)).mpr (ae_of_all _ hC)⟩

theorem unitCube_props_anisoMultiFreq {d : ℕ} (hd : 1 ≤ d) (Θ : Finset (Fin d → ℚ))
    {η : Fin d → ℝ} (hη : ∀ i, 0 < η i) :
    AEStronglyMeasurable (multiFreqMult Θ (anisoSmoothBump d η))
        (volume.restrict (unitCube d)) ∧
      ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
        ‖multiFreqMult Θ (anisoSmoothBump d η) ξ‖ ≤ C := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let R : ℝ := 2 * (Finset.univ.sup' hne fun i : Fin d ↦ η i) + 1
  refine unitCube_props_of_multiFreq Θ (R := R) (B := 1)
    (continuous_anisoSmoothBump d η).aestronglyMeasurable (norm_anisoSmoothBump_le_one d η)
    fun ξ ⟨i, hi⟩ ↦ anisoSmoothBump_eq_zero hη ⟨i, ?_⟩
  have hle : η i ≤ Finset.univ.sup' hne fun j : Fin d ↦ η j :=
    Finset.le_sup' (fun j : Fin d ↦ η j) (Finset.mem_univ i)
  dsimp only [R] at hi; linarith

theorem unitCube_props_weighted_periodize {d : ℕ} (Θ : Finset (Fin d → ℚ))
    (c : (Fin d → ℚ) → ℂ) {R B : ℝ} {m : (Fin d → ℝ) → ℂ}
    (hm : AEStronglyMeasurable m volume) (hmb : ∀ ξ, ‖m ξ‖ ≤ B)
    (hsupp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0) :
    AEStronglyMeasurable (fun ξ ↦ ∑ θ ∈ Θ, c θ * periodize 1 m (fun i ↦ ξ i - (θ i : ℝ)))
        (volume.restrict (unitCube d)) ∧
      ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
        ‖∑ θ ∈ Θ, c θ * periodize 1 m (fun i ↦ ξ i - (θ i : ℝ))‖ ≤ C := by
  have hterm : ∀ θ ∈ Θ,
      AEStronglyMeasurable (fun ξ ↦ c θ * periodize 1 m (fun i ↦ ξ i - (θ i : ℝ)))
          (volume.restrict (unitCube d)) ∧
        ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖c θ * periodize 1 m (fun i ↦ ξ i - (θ i : ℝ))‖ ≤ C := fun θ _ ↦ by
    have hp := unitCube_props_of_multiFreq ({θ} : Finset (Fin d → ℚ)) hm hmb hsupp
    have heq : multiFreqMult ({θ} : Finset (Fin d → ℚ)) m =
        fun ξ ↦ periodize 1 m (fun i ↦ ξ i - (θ i : ℝ)) := by
      ext ξ; change ∑ θ' ∈ ({θ} : Finset (Fin d → ℚ)), _ = _; simp
    rw [heq] at hp
    obtain ⟨C, hC⟩ := hp.2
    refine ⟨hp.1.const_mul _, ‖c θ‖ * C, ?_⟩
    filter_upwards [hC] with ξ hξ
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
  choose Bv Bae using fun θ : Θ ↦ (hterm θ.1 θ.2).2
  refine ⟨Finset.aestronglyMeasurable_fun_sum Θ fun θ hθ ↦ (hterm θ hθ).1,
    ∑ θ ∈ Θ.attach, Bv θ, ?_⟩
  have hall := (ae_ball_iff (Finset.countable_toSet Θ.attach)).mpr fun θ _ ↦ Bae θ
  filter_upwards [hall] with ξ hξ
  rw [← Finset.sum_attach Θ (fun θ ↦ c θ * periodize 1 m (fun i ↦ ξ i - (θ i : ℝ)))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ hθ ↦ hξ θ hθ)

theorem unitCube_props_minorArcRem {d : ℕ} (hd : 1 ≤ d) (isPrime : Bool) (M : ℕ) (ρ : ℝ)
    {k N : ℕ} (hN : 1 ≤ N) :
    AEStronglyMeasurable (minorArcRem d isPrime M ρ k N) (volume.restrict (unitCube d)) ∧
      ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
        ‖minorArcRem d isPrime M ρ k N ξ‖ ≤ C := by
  obtain ⟨Ca, hCa, hA⟩ := exists_norm_arithMult_le isPrime
  obtain ⟨hmf, Cmf, hCmf⟩ := unitCube_props_anisoMultiFreq hd (iwSet d (2 ^ activeShell M k) ρ)
    (anisoRadius_pos (M := M) (k := k) hN)
  have heq : minorArcRem d isPrime M ρ k N = fun ξ ↦ arithMult d isPrime N ξ *
      (1 - multiFreqMult (iwSet d (2 ^ activeShell M k) ρ)
        (anisoSmoothBump d (anisoRadius d M k N)) ξ) :=
    funext fun ξ ↦ minorArcRem_apply d isPrime M ρ k N ξ
  rw [heq]
  refine ⟨(continuous_arithMult d isPrime N).aestronglyMeasurable.mul
      (aestronglyMeasurable_const.sub hmf), Ca * (1 + max Cmf 0), ?_⟩
  filter_upwards [hCmf] with ξ hξ
  rw [norm_mul]
  refine mul_le_mul (hA d N ξ) ?_ (norm_nonneg _) hCa.le
  calc ‖(1 : ℂ) - multiFreqMult (iwSet d (2 ^ activeShell M k) ρ)
          (anisoSmoothBump d (anisoRadius d M k N)) ξ‖
      ≤ ‖(1 : ℂ)‖ + ‖multiFreqMult (iwSet d (2 ^ activeShell M k) ρ)
          (anisoSmoothBump d (anisoRadius d M k N)) ξ‖ := norm_sub_le _ _
    _ ≤ 1 + max Cmf 0 := by rw [norm_one]; linarith [le_max_left Cmf 0]

theorem unitCube_props_shellMajorA {d : ℕ} (hd : 1 ≤ d) (isPrime : Bool) (M : ℕ) (ρ : ℝ) (s : ℕ)
    {k N : ℕ} (hN : 1 ≤ N) :
    AEStronglyMeasurable (shellMajorA d isPrime M ρ s k N) (volume.restrict (unitCube d)) ∧
      ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
        ‖shellMajorA d isPrime M ρ s k N ξ‖ ≤ C := by
  obtain ⟨Ca, hCa, hA⟩ := exists_norm_arithMult_le isPrime
  obtain ⟨hmf, Cmf, hCmf⟩ :=
    unitCube_props_anisoMultiFreq hd (iwShell d ρ s) (anisoRadius_pos (M := M) (k := k) hN)
  have heq : shellMajorA d isPrime M ρ s k N = fun ξ ↦ arithMult d isPrime N ξ *
      multiFreqMult (iwShell d ρ s) (anisoSmoothBump d (anisoRadius d M k N)) ξ :=
    funext fun ξ ↦ shellMajorA_apply d isPrime M ρ s k N ξ
  rw [heq]
  refine ⟨(continuous_arithMult d isPrime N).aestronglyMeasurable.mul hmf,
    Ca * max Cmf 0, ?_⟩
  filter_upwards [hCmf] with ξ hξ
  rw [norm_mul]
  exact mul_le_mul (hA d N ξ) (hξ.trans (le_max_left _ _)) (norm_nonneg _) hCa.le

theorem unitCube_props_shellMajorB {d : ℕ} (hd : 1 ≤ d) (isPrime : Bool) (M : ℕ) (ρ : ℝ) (s : ℕ)
    {k N : ℕ} (hN : 1 ≤ N) :
    AEStronglyMeasurable (shellMajorB d isPrime M ρ s k N) (volume.restrict (unitCube d)) ∧
      ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
        ‖shellMajorB d isPrime M ρ s k N ξ‖ ≤ C := by
  have hη := anisoRadius_pos (d := d) (M := M) (k := k) hN
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let R : ℝ := 2 * (Finset.univ.sup' hne fun i : Fin d ↦ anisoRadius d M k N i) + 1
  have heq : shellMajorB d isPrime M ρ s k N = fun ξ ↦ ∑ θ ∈ iwShell d ρ s,
      arithGaussAt d isPrime θ * periodize 1
        (fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d (anisoRadius d M k N) β)
        (fun i ↦ ξ i - (θ i : ℝ)) := funext fun ξ ↦ shellMajorB_apply d isPrime M ρ s k N ξ
  rw [heq]
  refine unitCube_props_weighted_periodize (iwShell d ρ s) (arithGaussAt d isPrime) (R := R)
    (B := 1)
    ((continuous_contPolyMult d _).mul (continuous_anisoSmoothBump d _)).aestronglyMeasurable
    (norm_contPoly_mul_anisoSmoothBump_le_one d _ _) (fun β ⟨i, hi⟩ ↦ by
      have hle : anisoRadius d M k N i ≤
          Finset.univ.sup' hne fun j : Fin d ↦ anisoRadius d M k N j :=
        Finset.le_sup' (fun j : Fin d ↦ anisoRadius d M k N j) (Finset.mem_univ i)
      rw [anisoSmoothBump_eq_zero hη ⟨i, by dsimp only [R] at hi; linarith⟩, mul_zero])

theorem unitCube_props_shellMajorC {d : ℕ} (isPrime : Bool) (ρ : ℝ) (s : ℕ) {r : ℝ}
    (hr : 0 < r) (N : ℕ) :
    AEStronglyMeasurable (shellMajorC d isPrime ρ s r N) (volume.restrict (unitCube d)) ∧
      ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
        ‖shellMajorC d isPrime ρ s r N ξ‖ ≤ C := by
  have heq : shellMajorC d isPrime ρ s r N = fun ξ ↦ ∑ θ ∈ iwShell d ρ s,
      arithGaussAt d isPrime θ * periodize 1
        (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β)
        (fun i ↦ ξ i - (θ i : ℝ)) := funext fun ξ ↦ shellMajorC_apply d isPrime ρ s r N ξ
  rw [heq]
  refine unitCube_props_weighted_periodize (iwShell d ρ s) (arithGaussAt d isPrime)
    (R := 2 * r) (B := 1)
    ((continuous_contPolyMult d _).mul (continuous_smoothBump d r)).aestronglyMeasurable
    (norm_contPoly_mul_smoothBump_le_one d _ r)
    (fun β h ↦ by rw [smoothBump_eq_zero hr h, mul_zero])

theorem unitCube_props_shellGaussMult {d : ℕ} (isPrime : Bool) (ρ : ℝ) (s : ℕ)
    {r : ℝ} (hr : 0 < r) :
    AEStronglyMeasurable (shellGaussMult d isPrime ρ s r) (volume.restrict (unitCube d)) ∧
      ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
        ‖shellGaussMult d isPrime ρ s r ξ‖ ≤ C := by
  have heq : shellGaussMult d isPrime ρ s r = fun ξ ↦ ∑ θ ∈ iwShell d ρ s,
      arithGaussAt d isPrime θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) :=
    funext fun ξ ↦ shellGaussMult_apply d isPrime ρ s r ξ
  rw [heq]
  exact unitCube_props_weighted_periodize (iwShell d ρ s) (arithGaussAt d isPrime)
    (R := 2 * r) (B := 1) (continuous_smoothBump d r).aestronglyMeasurable
    (norm_smoothBump_le_one d r) (fun β h ↦ smoothBump_eq_zero hr h)

/-- Exact operator decomposition of `arithAvg` into the minor-arc remainder and active shells. -/
theorem arithAvg_eq_discMult_minorArcRem_add_sum_shellMajorA {d : ℕ} (hd : 1 ≤ d)
    (isPrime : Bool) (M : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {k N : ℕ} (hN : 1 ≤ N)
    {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) (m : Fin d → ℤ) :
    arithAvg d isPrime N f m =
      discMult (minorArcRem d isPrime M ρ k N) f m +
        ∑ s ∈ Finset.range (activeShell M k + 1),
          discMult (shellMajorA d isPrime M ρ s k N) f m := by
  have hfs := summable_of_finSupport hf
  have hmin := unitCube_props_minorArcRem hd isPrime M ρ (k := k) hN
  have hsh : ∀ s ∈ Finset.range (activeShell M k + 1),
      AEStronglyMeasurable (shellMajorA d isPrime M ρ s k N) (volume.restrict (unitCube d)) ∧
        ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖shellMajorA d isPrime M ρ s k N ξ‖ ≤ C := fun s _ ↦
    unitCube_props_shellMajorA hd isPrime M ρ s hN
  have hsum_props :
      AEStronglyMeasurable (fun ξ ↦ ∑ s ∈ Finset.range (activeShell M k + 1),
          shellMajorA d isPrime M ρ s k N ξ) (volume.restrict (unitCube d)) ∧
        ∃ C : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖∑ s ∈ Finset.range (activeShell M k + 1),
            shellMajorA d isPrime M ρ s k N ξ‖ ≤ C := by
    choose Bv Bae using fun s : Finset.range (activeShell M k + 1) ↦ (hsh s.1 s.2).2
    refine ⟨Finset.aestronglyMeasurable_fun_sum _ fun s hs ↦ (hsh s hs).1,
      ∑ s ∈ (Finset.range (activeShell M k + 1)).attach, Bv s, ?_⟩
    have hall := (ae_ball_iff (Finset.countable_toSet
      (Finset.range (activeShell M k + 1)).attach)).mpr fun s _ ↦ Bae s
    filter_upwards [hall] with ξ hξ
    rw [← Finset.sum_attach (Finset.range (activeShell M k + 1))
      (fun s ↦ shellMajorA d isPrime M ρ s k N ξ)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ hξ s hs)
  obtain ⟨B₁, hB₁⟩ := hmin.2
  obtain ⟨B₂, hB₂⟩ := hsum_props.2
  rw [arithAvg_eq_discMult isPrime hf m]
  have hsym : arithMult d isPrime N = fun ξ ↦ minorArcRem d isPrime M ρ k N ξ +
      ∑ s ∈ Finset.range (activeShell M k + 1), shellMajorA d isPrime M ρ s k N ξ :=
    funext fun ξ ↦ arithMult_eq_minorArcRem_add_sum_shellMajorA d isPrime M hρ k N ξ
  rw [hsym, discMult_add_mult hmin.1 hB₁ hsum_props.1 hB₂ hfs m,
    discMult_finset_sum_mult (Finset.range (activeShell M k + 1))
      (fun s ↦ shellMajorA d isPrime M ρ s k N) (fun s hs ↦ (hsh s hs).1)
      (fun s hs ↦ (hsh s hs).2) hfs m]

/-- Exact operator factorization of `shellMajorC` at the intermediate radius `r` through
`shellGaussMult` (at radius `2 * r`) and `multiFreqMult (iwSet d (2 ^ s) ρ)`. -/
theorem discMult_shellMajorC_eq_comp_iwSet {d : ℕ} (isPrime : Bool) {ρ : ℝ} (s N : ℕ)
    {r : ℝ} (hr : 0 < r) (hr8 : 8 * r ≤ 1)
    (hsep : ∀ θ₁ ∈ iwSet d (2 ^ s) ρ, ∀ θ₂ ∈ iwSet d (2 ^ s) ρ, θ₁ ≠ θ₂ →
      ∀ ℓ : Fin d → ℤ, ∃ i : Fin d, 8 * r ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)|)
    {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) (n : Fin d → ℤ) :
    discMult (shellMajorC d isPrime ρ s r N) f n =
      discMult (multiFreqMult (iwSet d (2 ^ s) ρ)
        (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β))
        (discMult (shellGaussMult d isPrime ρ s (2 * r)) f) n := by
  have hG_props := unitCube_props_shellGaussMult (d := d) isPrime ρ s (by positivity : 0 < 2 * r)
  have hG_summ := summable_norm_discMult_shellGaussMult (d := d) isPrime ρ s
    (by positivity : 0 < 2 * r) (by linarith) hf
  rw [discMult_comp hG_props.1 hG_props.2 hf hG_summ n]
  congr 1; ext ξ
  rw [mul_comm]
  have hfac := sum_periodize_smoothBump_mul_eq_inter
    (Θ := iwSet d (2 ^ s) ρ) (Θ₁ := iwShell d ρ s) (Θ₂ := iwSet d (2 ^ s) ρ)
    (iwShell_subset_iwSet d ρ s) Finset.Subset.rfl (r₂ := 2 * r) (by positivity) (by linarith)
    (fun θ₁ h₁ θ₂ h₂ hne ℓ ↦ by
      obtain ⟨i, hi⟩ := hsep θ₁ h₁ θ₂ h₂ hne ℓ
      exact ⟨i, by linarith⟩)
    (arithGaussAt d isPrime)
    (m := fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β)
    (fun β h ↦ by rw [smoothBump_eq_zero hr h, mul_zero]) ξ
  have hinter : iwShell d ρ s ∩ iwSet d (2 ^ s) ρ = iwShell d ρ s :=
    Finset.inter_eq_left.mpr (iwShell_subset_iwSet d ρ s)
  rw [hinter] at hfac
  exact hfac.symm

/-- Exact operator factorization of `shellMajorC` at the high-scale radius `r_big = r_G / 2`
through `shellGaussMult` (at radius `r_G`) and `periodize (shellQ d ρ s)`. -/
theorem discMult_shellMajorC_eq_comp_periodize {d : ℕ} (isPrime : Bool) {ρ : ℝ} (s N : ℕ)
    {r_G : ℝ} (hrG : 0 < r_G) (hrGQ : 4 * r_G ≤ 1 / (shellQ d ρ s : ℝ))
    {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) (n : Fin d → ℤ) :
    discMult (shellMajorC d isPrime ρ s (r_G / 2) N) f n =
      discMult (periodize (shellQ d ρ s)
        (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d (r_G / 2) β))
        (discMult (shellGaussMult d isPrime ρ s r_G) f) n := by
  have hQpos : 0 < shellQ d ρ s := shellQ_pos d ρ s
  have hQ1 : (1 : ℝ) ≤ (shellQ d ρ s : ℝ) := by exact_mod_cast hQpos
  have h4rG1 : 4 * r_G ≤ 1 := hrGQ.trans (div_le_one_of_le₀ hQ1 (by positivity))
  have hG_props := unitCube_props_shellGaussMult (d := d) isPrime ρ s hrG
  have hG_summ := summable_norm_discMult_shellGaussMult (d := d) isPrime ρ s hrG (by linarith) hf
  rw [discMult_comp hG_props.1 hG_props.2 hf hG_summ n]
  congr 1; ext ξ
  have hper_eq : periodize (shellQ d ρ s)
        (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d (r_G / 2) β) ξ =
      multiFreqMult (unitFracSet d (shellQ d ρ s))
        (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d (r_G / 2) β) ξ :=
    periodize_eq_multiFreqMult_unitFracSet hQpos
      (fun β ⟨i, hi⟩ ↦ by
        rw [smoothBump_eq_zero (half_pos hrG) ⟨i, by linarith⟩, mul_zero]) ξ
  rw [hper_eq, mul_comm]
  have hsub : iwShell d ρ s ⊆ unitFracSet d (shellQ d ρ s) := fun θ hθ ↦ by
    have hθ_iw : θ ∈ iwSet d (2 ^ s) ρ := iwShell_subset_iwSet d ρ s hθ
    have hbd := mem_iwSet_bounds hθ_iw
    refine (mem_unitFracSet hQpos).mpr fun i ↦ ⟨(hbd i).1, (hbd i).2, ?_⟩
    exact (den_dvd_qDen θ i).trans (Finset.dvd_lcm hθ_iw)
  have hfac := sum_periodize_smoothBump_mul_eq_inter
    (Θ := unitFracSet d (shellQ d ρ s)) (Θ₁ := iwShell d ρ s)
    (Θ₂ := unitFracSet d (shellQ d ρ s)) hsub Finset.Subset.rfl hrG h4rG1
    (fun θ₁ h₁ θ₂ h₂ hne ℓ ↦ by
      obtain ⟨i, hi⟩ := unitFracSet_separated hQpos h₁ h₂ hne ℓ
      exact ⟨i, hrGQ.trans hi⟩)
    (arithGaussAt d isPrime)
    (m := fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d (r_G / 2) β)
    (fun β ⟨i, hi⟩ ↦ by
      rw [smoothBump_eq_zero (half_pos hrG) ⟨i, by linarith⟩, mul_zero]) ξ
  rw [Finset.inter_eq_left.mpr hsub] at hfac
  exact hfac.symm

/-! ### 3. Interpolation, Periodic Sampling, and High-Scale Domination Helpers -/

/-- Unconditional $\ell^p(\mathbb{Z}^d)$ discrete-multiplier interpolation between the Plancherel
$\ell^2$ bound $M_2$ and an auxiliary $\ell^q$ bound $M_q$. -/
theorem eLpNorm_discMult_interp_of_Linf_Lq {d : ℕ} {p q : ℝ≥0∞}
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    {C_int θ M₂ Mq : ℝ} (hM₂ : 0 < M₂) (hMq : 0 < Mq)
    (hreg : (q < p ∧ p < 2 ∧ C_int = interpConst q.toReal p.toReal 2 ∧
        θ = interpTheta q.toReal p.toReal 2) ∨
      (p = 2 ∧ 1 ≤ C_int ∧ θ = 1) ∨
      (2 < p ∧ p < q ∧ C_int = interpConst 2 p.toReal q.toReal ∧
        θ = 1 - interpTheta 2 p.toReal q.toReal))
    {m : (Fin d → ℝ) → ℂ} (hm : AEStronglyMeasurable m (volume.restrict (unitCube d)))
    (hinf : ∀ ξ : Fin d → ℝ, ‖m ξ‖ ≤ M₂)
    (hLq : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (discMult m g) q Measure.count ≤ ENNReal.ofReal Mq * eLpNorm g q Measure.count)
    {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) :
    eLpNorm (discMult m f) p Measure.count ≤
      ENNReal.ofReal (C_int * M₂ ^ θ * Mq ^ (1 - θ)) * eLpNorm f p Measure.count := by
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hqt
  have hp1 : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hpt).mpr hp
    simpa using this
  have hq1 : 1 < q.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hqt).mpr hq
    simpa using this
  have hq0 : 0 < q.toReal := zero_lt_one.trans hq1
  have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  let T : ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℝ≥0∞) := fun g n ↦ ‖discMult m g n‖ₑ
  have hT_norm : ∀ (q' : ℝ≥0∞) (g : (Fin d → ℤ) → ℂ),
      eLpNorm (T g) q' Measure.count = eLpNorm (discMult m g) q' Measure.count := fun q' g ↦
    le_antisymm
      (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun n ↦ by
        dsimp only [T]; rw [eNorm_eq_self])
      (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun n ↦ by
        dsimp only [T]; rw [eNorm_eq_self])
  have hL2 : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (T g) 2 Measure.count ≤ ENNReal.ofReal M₂ * eLpNorm g 2 Measure.count :=
    fun g hg ↦ by
      rw [hT_norm]
      let B : ℝ≥0 := ⟨M₂, hM₂.le⟩
      have hB : (B : ℝ≥0∞) = ENNReal.ofReal M₂ := (ENNReal.ofReal_eq_coe_nnreal hM₂.le).symm
      rw [← hB]
      exact eLpNorm_discMult_two_le hm (B := B) (ae_of_all _ hinf) hg
  have hsub : ∀ g h : (Fin d → ℤ) → ℂ, g.support.Finite → h.support.Finite →
      ∀ n, T (g + h) n ≤ T g n + T h n := fun g h hg hh n ↦ by
    dsimp only [T]
    rw [discMult_add hm ⟨M₂, ae_of_all _ hinf⟩ hg hh n]
    exact eNorm_add_le _ _
  rcases hreg with ⟨hqp, hp2, rfl, rfl⟩ | ⟨rfl, hC1, rfl⟩ | ⟨h2p, hpq, rfl, rfl⟩
  · have hqp_r : q.toReal < p.toReal := (ENNReal.toReal_lt_toReal hqt hpt).mpr hqp
    have hp2_r : p.toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal hpt (by simp)).mpr hp2
    rw [h2_eq] at hL2
    have hLq' : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (T g) (ENNReal.ofReal q.toReal) Measure.count ≤
          ENNReal.ofReal Mq * eLpNorm g (ENNReal.ofReal q.toReal) Measure.count := fun g hg ↦ by
      rw [hq_eq, hT_norm]; exact hLq g hg
    have h := eLpNorm_interp_count_finSupport hq0 hqp_r hp2_r hMq hM₂ hsub hLq' hL2 hf
    rw [hp_eq, hT_norm] at h
    refine h.trans_eq ?_
    congr 2; ring
  · have h2 := hL2 f hf
    rw [hT_norm] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    exact le_mul_of_one_le_left hM₂.le hC1
  · have h2p_r : (2 : ℝ) < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by simp) hpt).mpr h2p
    have hpq_r : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hpt hqt).mpr hpq
    rw [h2_eq] at hL2
    have hLq' : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (T g) (ENNReal.ofReal q.toReal) Measure.count ≤
          ENNReal.ofReal Mq * eLpNorm g (ENNReal.ofReal q.toReal) Measure.count := fun g hg ↦ by
      rw [hq_eq, hT_norm]; exact hLq g hg
    have h := eLpNorm_interp_count_finSupport (by norm_num) h2p_r hpq_r hM₂ hMq hsub hL2 hLq' hf
    rw [hp_eq, hT_norm] at h
    simpa [sub_sub_cancel] using h

/-- Existence of an admissible auxiliary exponent `q ∈ (1, ∞)` and Marcinkiewicz interpolation
parameters `(C_int, θ)` for any `1 < p < ∞`. -/
theorem exists_discMult_interp_exponents {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ (q : ℝ≥0∞) (C_int θ : ℝ),
      1 < q ∧ q ≠ ⊤ ∧ 0 < C_int ∧ 0 < θ ∧ θ ≤ 1 ∧
      ((q < p ∧ p < 2 ∧ C_int = interpConst q.toReal p.toReal 2 ∧
          θ = interpTheta q.toReal p.toReal 2) ∨
        (p = 2 ∧ 1 ≤ C_int ∧ θ = 1) ∨
        (2 < p ∧ p < q ∧ C_int = interpConst 2 p.toReal q.toReal ∧
          θ = 1 - interpTheta 2 p.toReal q.toReal)) := by
  have hp1 : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hpt).mpr hp
    simpa using this
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rcases lt_trichotomy p.toReal 2 with hlt | heq | hgt
  · set q₀ : ℝ := (1 + p.toReal) / 2
    have hq₀1 : 1 < q₀ := by dsimp only [q₀]; linarith
    have hq₀0 : 0 < q₀ := zero_lt_one.trans hq₀1
    have hq₀p : q₀ < p.toReal := by dsimp only [q₀]; linarith
    have hp0 : 0 < p.toReal := hq₀0.trans hq₀p
    have hq_toReal : (ENNReal.ofReal q₀).toReal = q₀ := ENNReal.toReal_ofReal hq₀0.le
    refine ⟨ENNReal.ofReal q₀, interpConst q₀ p.toReal 2, interpTheta q₀ p.toReal 2,
      by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hq₀0).mpr hq₀1,
      ENNReal.ofReal_ne_top, interpConst_pos hq₀0 hq₀p hlt,
      interpTheta_pos hq₀0 hq₀p hlt, (interpTheta_lt_one hq₀0 hq₀p hlt).le,
      Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [← hp_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hq₀p
    · rw [← hp_eq, h2]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt
    · rw [hq_toReal]
    · rw [hq_toReal]
  · have hp2 : p = 2 := by rw [← hp_eq, heq]; norm_num
    refine ⟨2, 1, 1, by norm_num, by norm_num, zero_lt_one, zero_lt_one, le_rfl,
      Or.inr (Or.inl ⟨hp2, le_rfl, rfl⟩)⟩
  · set q₁ : ℝ := 2 * p.toReal
    have h20 : (0 : ℝ) < 2 := by norm_num
    have hpq₁ : p.toReal < q₁ := by dsimp only [q₁]; linarith
    have hq₁1 : 1 < q₁ := by dsimp only [q₁]; linarith
    have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁1
    have hq_toReal : (ENNReal.ofReal q₁).toReal = q₁ := ENNReal.toReal_ofReal hq₁0.le
    refine ⟨ENNReal.ofReal q₁, interpConst 2 p.toReal q₁, 1 - interpTheta 2 p.toReal q₁,
      by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hq₁0).mpr hq₁1,
      ENNReal.ofReal_ne_top, interpConst_pos h20 hgt hpq₁,
      sub_pos.mpr (interpTheta_lt_one h20 hgt hpq₁),
      by linarith [interpTheta_pos h20 hgt hpq₁], Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)⟩
    · rw [← hp_eq, h2]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt
    · rw [← hp_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hq₁0).mpr hpq₁
    · rw [hq_toReal]
    · rw [hq_toReal]

theorem continuous_contMult_of_bdd {d : ℕ} {m : (Fin d → ℝ) → ℂ} {B : ℝ}
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B)
    {F : (Fin d → ℝ) → ℂ} (hF_hat_int : Integrable (contFourier F) volume) :
    Continuous (contMult m F) := by
  have hE1 : ∀ (x ξ : Fin d → ℝ),
      ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 :=
    fun x ξ ↦ by
      have hre :
          (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)).re = 0 := by
        have hsum :
            (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) = ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsum, show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) =
          (((2 * Real.pi * ∑ i : Fin d, x i * ξ i : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint : Integrable (fun ξ : Fin d → ℝ ↦ m ξ * contFourier F ξ) volume :=
    (hF_hat_int.norm.const_mul (max B 0)).mono' (hm_meas.mul hF_hat_int.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hm_bdd ξ).trans (le_max_left B 0)) (norm_nonneg _))
  refine continuous_of_dominated (bound := fun ξ ↦ ‖m ξ * contFourier F ξ‖) ?_ ?_ hint.norm ?_
  · intro x
    have hEc : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by fun_prop
    exact hint.aestronglyMeasurable.mul hEc.aestronglyMeasurable
  · intro x; exact ae_of_all _ fun ξ ↦ by rw [norm_mul, hE1, mul_one]
  · exact ae_of_all _ fun ξ ↦ continuous_const.mul (by fun_prop)

/-- Unconditional $\ell^q(\mathbb{Z}^d)$ bound for the periodized continuous polynomial multiplier
`periodize Q (contPolyMult d N * smoothBump d r)` via Magyar--Stein--Wainger periodic sampling
and the scale-uniform continuous multiplier bound. -/
theorem exists_eLpNorm_discMult_periodize_contPoly_smoothBump_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {q : ℝ≥0∞}, 1 ≤ q → q ≠ ⊤ → ∀ {Q : ℕ}, 0 < Q →
      ∀ {r : ℝ}, 0 < r → 2 * r ≤ 1 / (4 * (Q : ℝ)) → ∀ (N : ℕ) {h : (Fin d → ℤ) → ℂ},
        (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
        eLpNorm (discMult (periodize Q (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β)) h)
            q Measure.count ≤
          (C : ℝ≥0∞) * eLpNorm h q Measure.count := by
  obtain ⟨C_ps, hC_ps⟩ := exists_periodic_sampling_hilbert_le d
  obtain ⟨C_cp, hC_cp⟩ := exists_eLpNorm_contMult_contPolyMult_anisoSmoothBump_le d
  refine ⟨C_ps * C_cp, fun {q} hq1 hqt {Q} hQ {r} hr hrQ N {h} hh ↦ ?_⟩
  let m : (Fin d → ℝ) → ℂ := fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have h2r_half : 2 * r ≤ 1 / 2 :=
    hrQ.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hmb := periodize_unitCube_meas_and_bound hQ (m := m)
    ((continuous_contPolyMult d _).mul (continuous_smoothBump d r)) zero_le_one
    (norm_contPoly_mul_smoothBump_le_one d _ r)
    (fun β ⟨i, hi⟩ ↦ by dsimp only [m]; rw [smoothBump_eq_zero hr ⟨i, by linarith⟩, mul_zero])
  obtain ⟨B_per, hB_per⟩ := hmb.2
  refine eLpNorm_discMult_le_of_finSupport hq1 hqt hmb.1 hB_per (fun g hg ↦ ?_) hh
  have hps := hC_ps hq1 hqt hQ (M := 1) (m := fun _ ↦ m) (A := C_cp)
    (fun _ ↦ ((continuous_contPolyMult d _).mul (continuous_smoothBump d r)).aestronglyMeasurable)
    (fun _ ↦ ⟨1, norm_contPoly_mul_smoothBump_le_one d _ r⟩)
    (fun _ β hβ ↦ by
      have hex : ∃ i : Fin d, 1 / (4 * (Q : ℝ)) < |β i| := by
        by_contra hall; push Not at hall
        exact hβ fun i _ ↦ abs_le.mp (hall i)
      obtain ⟨i, hi⟩ := hex
      dsimp only [m]; rw [smoothBump_eq_zero hr ⟨i, by linarith⟩, mul_zero])
    (fun F hFc hFi hFh ↦ by
      have hnorm : eLpNorm (fun x ↦ Real.sqrt (∑ _ : Fin 1, ‖contMult m F x‖ ^ 2)) q volume =
          eLpNorm (contMult m F) q volume := by
        simp_rw [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
        exact eLpNorm_norm (contMult m F)
          (continuous_contMult_of_bdd
            ((continuous_contPolyMult d _).mul (continuous_smoothBump d r)).aestronglyMeasurable
            (norm_contPoly_mul_smoothBump_le_one d _ r) hFh).aestronglyMeasurable
      rw [hnorm]
      have hm_eq : m = fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d (fun _ ↦ r) β :=
        funext fun β ↦ by dsimp only [m]; rw [anisoSmoothBump_const]
      rw [hm_eq]; exact hC_cp hq1 hqt (N : ℝ) (fun _ ↦ hr) F hFc hFi hFh)
    hg
  have hnorm_lhs : eLpNorm (fun n ↦ Real.sqrt (∑ _ : Fin 1,
        ‖discMult (periodize Q m) g n‖ ^ 2)) q Measure.count =
      eLpNorm (discMult (periodize Q m) g) q Measure.count := by
    simp_rw [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    exact eLpNorm_norm _ (measurable_of_countable _).aestronglyMeasurable
  rwa [hnorm_lhs] at hps

theorem le_activeShell_two_pow_succ {M : ℕ} (hM : 1 ≤ M) (s : ℕ) :
    s ≤ activeShell M (2 ^ (s + 1)) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbase : ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ (s + 1) : ℕ) + 1 : ℝ) * Real.log 2 := by
    have hpow : ((2 ^ (s + 1) : ℕ) : ℝ) = 2 * ((2 ^ s : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    have hpos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
    nlinarith
  have hge1 : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow s 2 (by decide)
  have hpowM : ((2 ^ s : ℕ) : ℝ) ≤ (((2 ^ (s + 1) : ℕ) + 1 : ℝ) * Real.log 2) ^ M := by
    calc ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) ^ M := le_self_pow₀ hge1 (by omega)
      _ ≤ (((2 ^ (s + 1) : ℕ) + 1 : ℝ) * Real.log 2) ^ M :=
          pow_le_pow_left₀ (by positivity) hbase M
  have hceil : 2 ^ s ≤ Nat.ceil ((((2 ^ (s + 1) : ℕ) + 1 : ℝ) * Real.log 2) ^ M) := by
    exact_mod_cast hpowM.trans (Nat.le_ceil _)
  calc s = Nat.clog 2 (2 ^ s) := (Nat.clog_pow 2 s (by decide)).symm
    _ ≤ activeShell M (2 ^ (s + 1)) := Nat.clog_mono_right 2 hceil

theorem iwShell_succ_eq_sdiff (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℕ) :
    iwShell d ρ (s + 1) = iwSet d (2 ^ (s + 1)) ρ \ iwSet d (2 ^ s) ρ := by
  have h1 := iwSet_pow_two_eq_biUnion_iwShell d hρ (s + 1)
  have h0 := iwSet_pow_two_eq_biUnion_iwShell d hρ s
  rw [Finset.range_add_one, Finset.biUnion_insert, ← h0] at h1
  have hdisj : Disjoint (iwShell d ρ (s + 1)) (iwSet d (2 ^ s) ρ) := by
    rw [h0, Finset.disjoint_biUnion_right]
    intro t ht
    have hne : s + 1 ≠ t := by have := Finset.mem_range.mp ht; omega
    exact iwShell_disjoint d hρ hne
  rw [h1, Finset.union_sdiff_cancel_right hdisj]

/-- Parameterized high-scale shell geometry: existence of `K_dom, C_K` such that any scale
schedule `K_big` dominating `K_init`, `K_dom`, and `C_K * (s + 1) * 2 ^ s` satisfies all
scale/radius inequalities and `anisoRadius ≤ shellBigRadius` for every shell `s`. -/
theorem exists_shellScale_geometry_of_ge (d M K_init : ℕ) (hM : 1 ≤ M) {r₀ κ ρ C_r : ℝ}
    (hr₀ : 0 < r₀) (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC_r : 0 < C_r) :
    ∃ K_dom C_K : ℕ, ∀ (K_big : ℕ → ℕ),
      (∀ s, K_init ≤ K_big s ∧ K_dom ≤ K_big s ∧ C_K * (s + 1) * 2 ^ s ≤ K_big s) →
      (∀ s,
        shellStart M s ≤ K_big s ∧
        2 * shellBigRadius d r₀ κ C_r ρ s ≤ 1 / (4 * (shellQ d ρ s : ℝ)) ∧
        1 ≤ (2 : ℝ) ^ (K_big s) * shellBigRadius d r₀ κ C_r ρ s) ∧
      (∀ s k N, K_big s ≤ k → 2 ^ k ≤ N →
        ∀ j : Fin d, anisoRadius d M k N j ≤ shellBigRadius d r₀ κ C_r ρ s) := by
  obtain ⟨C_lcm, _, hlcm_bd⟩ := exists_iwSet_lcm_qDen_bound d hρ
  obtain ⟨C_poly, hC_poly, hpoly⟩ := exists_poly_mul_two_pow_neg_le (α := 1 / 4) (by norm_num) M
  let c_min : ℝ := min (r₀ / 2) (κ / 2)
  have hc_min_pos : 0 < c_min := lt_min (half_pos hr₀) (half_pos hκ)
  let K_dom : ℕ := max 2 (Nat.ceil (4 * Real.log (max 1 (2 * C_poly / c_min)) / Real.log 2) + 1)
  let C_rb : ℝ := max C_r (C_lcm : ℝ)
  have hC_rb_pos : 0 < C_rb := lt_of_lt_of_le hC_r (le_max_left _ _)
  let L_c : ℝ := max 1 (Real.log (max 1 (1 / c_min)))
  have hL_c_pos : 0 < L_c := zero_lt_one.trans_le (le_max_left _ _)
  let C_K : ℕ := max 4 (Nat.ceil ((2 / Real.log 2) * (C_rb + L_c)) + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hCK_ge : (2 / Real.log 2) * (C_rb + L_c) ≤ (C_K : ℝ) := by
    have h1 : (2 / Real.log 2) * (C_rb + L_c) ≤
        (Nat.ceil ((2 / Real.log 2) * (C_rb + L_c)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil ((2 / Real.log 2) * (C_rb + L_c)) ≤ C_K :=
      (Nat.le_add_right _ 1).trans (le_max_right _ _)
    exact h1.trans (Nat.cast_le.mpr h2)
  have hrbig_lb : ∀ s : ℕ,
      c_min * Real.exp (-C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) ≤
        shellBigRadius d r₀ κ C_r ρ s := by
    intro s
    have h2s_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have h2s_ge1 : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast h2s_pos
    have hs1_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
    have hpow_le : ((2 ^ s : ℕ) : ℝ) ^ ρ ≤ ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by
      have h1 : ((2 ^ s : ℕ) : ℝ) ^ ρ ≤ ((2 ^ s : ℕ) : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2s_ge1 hρ1
      rw [Real.rpow_one] at h1; nlinarith
    have hlog_le : 1 + Real.log ((2 ^ s : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have hrs_lb : 2 * c_min * Real.exp (-C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) ≤
        shellRadius r₀ C_r ρ s := by
      rw [shellRadius_apply]
      have hCr : C_r ≤ C_rb := le_max_left _ _
      have h1 : C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ ≤ C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by
        calc C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ
            ≤ C_rb * ((2 ^ s : ℕ) : ℝ) ^ ρ := mul_le_mul_of_nonneg_right hCr (by positivity)
          _ ≤ C_rb * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_le hC_rb_pos.le
          _ = C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by ring
      have hc2 : 2 * c_min ≤ r₀ := by linarith [min_le_left (r₀ / 2) (κ / 2)]
      exact mul_le_mul hc2 (Real.exp_le_exp.mpr (by linarith)) (by positivity) hr₀.le
    have hQ_lb : 2 * c_min * Real.exp (-C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) ≤
        κ / (shellQ d ρ s : ℝ) := by
      have hQpos : (0 : ℝ) < (shellQ d ρ s : ℝ) := Nat.cast_pos.mpr (shellQ_pos d ρ s)
      have hQ_ub : (shellQ d ρ s : ℝ) ≤
          Real.exp (C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by
        refine (hlcm_bd (2 ^ s) h2s_pos).2.trans (Real.exp_le_exp.mpr ?_)
        have hClcm : (C_lcm : ℝ) ≤ C_rb := le_max_right _ _
        calc (C_lcm : ℝ) * ((2 ^ s : ℕ) : ℝ) * (1 + Real.log ((2 ^ s : ℕ) : ℝ))
            ≤ C_rb * ((2 ^ s : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by gcongr
          _ = C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by ring
      have hc2 : 2 * c_min ≤ κ := by linarith [min_le_right (r₀ / 2) (κ / 2)]
      calc 2 * c_min * Real.exp (-C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))
          ≤ κ * Real.exp (-C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by gcongr
        _ = κ / Real.exp (C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by
            rw [show -C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) =
              -(C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) by ring,
              Real.exp_neg, div_eq_mul_inv]
        _ ≤ κ / (shellQ d ρ s : ℝ) := by gcongr
    rw [shellBigRadius_apply, shellGaussRadius_apply]
    linarith [le_min hrs_lb hQ_lb]
  refine ⟨K_dom, C_K, fun K_big hK ↦ ⟨fun s ↦ ?_, fun s k N hk hNlo j ↦ ?_⟩⟩
  · obtain ⟨_hinit, _hk_dom, hk_CK⟩ := hK s
    refine ⟨?_, ?_, ?_⟩
    · rw [shellStart_le_iff_le_activeShell hM]
      have h2s1 : 2 ^ (s + 1) ≤ K_big s := by
        have hCK4 : 4 ≤ C_K := le_max_left _ _
        have h1 : 2 ^ (s + 1) ≤ C_K * (s + 1) * 2 ^ s := by
          have : 2 ≤ C_K * (s + 1) := by
            calc 2 ≤ 4 * 1 := by decide
              _ ≤ C_K * (s + 1) := Nat.mul_le_mul hCK4 (Nat.succ_pos s)
          calc 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
            _ ≤ (C_K * (s + 1)) * 2 ^ s := Nat.mul_le_mul_right _ this
        exact h1.trans hk_CK
      exact (le_activeShell_two_pow_succ hM s).trans (activeShell_mono M h2s1)
    · have hQpos : (0 : ℝ) < (shellQ d ρ s : ℝ) := Nat.cast_pos.mpr (shellQ_pos d ρ s)
      calc 2 * shellBigRadius d r₀ κ C_r ρ s
          = shellGaussRadius d r₀ κ C_r ρ s := by rw [shellBigRadius_apply]; ring
        _ ≤ κ / (shellQ d ρ s : ℝ) := by rw [shellGaussRadius_apply]; exact min_le_right _ _
        _ ≤ (1 / 4) / (shellQ d ρ s : ℝ) := div_le_div_of_nonneg_right hκ4 hQpos.le
        _ = 1 / (4 * (shellQ d ρ s : ℝ)) := by ring
    · have h1 : (C_rb + L_c) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) ≤
          (K_big s : ℝ) * Real.log 2 := by
        have hk_r : (C_K : ℝ) * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (K_big s : ℝ) := by
          exact_mod_cast hk_CK
        have h2 : (2 / Real.log 2) * (C_rb + L_c) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) ≤
            (K_big s : ℝ) := by
          calc (2 / Real.log 2) * (C_rb + L_c) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))
              ≤ (C_K : ℝ) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by gcongr
            _ ≤ (K_big s : ℝ) := by linarith
        have hm := mul_le_mul_of_nonneg_right h2 hlog2_pos.le
        field_simp [hlog2_pos.ne'] at hm
        have hnn : 0 ≤ (C_rb + L_c) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by positivity
        linarith
      have hinv : c_min⁻¹ ≤ Real.exp (L_c * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))) := by
        have hprod1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos s)
            (by exact_mod_cast Nat.one_le_pow s 2 (by decide))
        calc c_min⁻¹ = 1 / c_min := (one_div c_min).symm
          _ ≤ max 1 (1 / c_min) := le_max_right _ _
          _ = Real.exp (Real.log (max 1 (1 / c_min))) :=
              (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
          _ ≤ Real.exp L_c := Real.exp_le_exp.mpr (le_max_right _ _)
          _ ≤ Real.exp (L_c * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))) :=
              Real.exp_le_exp.mpr (le_mul_of_one_le_right hL_c_pos.le hprod1)
      have h2pow : c_min⁻¹ * Real.exp (C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (K_big s) := by
        calc c_min⁻¹ * Real.exp (C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))
            ≤ Real.exp (L_c * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))) *
                Real.exp (C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by gcongr
          _ = Real.exp ((C_rb + L_c) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((K_big s : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
          _ = (2 : ℝ) ^ (K_big s) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      calc (1 : ℝ)
          = (c_min⁻¹ * Real.exp (C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))) *
              (c_min * Real.exp (-C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))) := by
            rw [show -C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) =
              -(C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) by ring, Real.exp_neg]
            field_simp [hc_min_pos.ne', Real.exp_ne_zero]
        _ ≤ (2 : ℝ) ^ (K_big s) * shellBigRadius d r₀ κ C_r ρ s :=
            mul_le_mul h2pow (hrbig_lb s) (by positivity) (by positivity)
  · obtain ⟨_hinit, hk_dom_big, hk_CK_big⟩ := hK s
    have hk_dom : K_dom ≤ k := hk_dom_big.trans hk
    have hk_CK : C_K * (s + 1) * 2 ^ s ≤ k := hk_CK_big.trans hk
    have hN1 : 1 ≤ N := (Nat.one_le_pow k 2 (by decide)).trans hNlo
    have hNj : (2 : ℝ) ^ k ≤ (N : ℝ) ^ (j.val + 1) := by
      have h1 : (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hNlo
      have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      exact h1.trans (le_self_pow₀ hN1r (Nat.succ_ne_zero j.val))
    have hpoly_k : 2 * ((k : ℝ) + 1) ^ M * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) ≤ c_min := by
      have hsplit : (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) =
          (2 : ℝ) ^ (-(1 / 4 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (-(1 / 4 : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have hdom_exp : 2 * C_poly / c_min ≤ (2 : ℝ) ^ ((1 / 4 : ℝ) * (k : ℝ)) := by
        have hk_ceil : 4 * Real.log (max 1 (2 * C_poly / c_min)) / Real.log 2 ≤ (k : ℝ) := by
          have h1 := Nat.le_ceil (4 * Real.log (max 1 (2 * C_poly / c_min)) / Real.log 2)
          have h2 : Nat.ceil (4 * Real.log (max 1 (2 * C_poly / c_min)) / Real.log 2) ≤ K_dom :=
            (Nat.le_add_right _ 1).trans (le_max_right _ _)
          exact h1.trans (Nat.cast_le.mpr (h2.trans hk_dom))
        have hmul :
            Real.log (max 1 (2 * C_poly / c_min)) ≤ (1 / 4 : ℝ) * (k : ℝ) * Real.log 2 := by
          linarith [(div_le_iff₀ hlog2_pos).mp hk_ceil]
        calc 2 * C_poly / c_min ≤ max 1 (2 * C_poly / c_min) := le_max_right _ _
          _ = Real.exp (Real.log (max 1 (2 * C_poly / c_min))) :=
              (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
          _ ≤ Real.exp ((1 / 4 : ℝ) * (k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
          _ = (2 : ℝ) ^ ((1 / 4 : ℝ) * (k : ℝ)) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have h2neg : (2 : ℝ) ^ (-(1 / 4 : ℝ) * (k : ℝ)) ≤ (2 * C_poly / c_min)⁻¹ := by
        rw [show -(1 / 4 : ℝ) * (k : ℝ) = -((1 / 4 : ℝ) * (k : ℝ)) by ring,
          Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity) hdom_exp
      calc 2 * ((k : ℝ) + 1) ^ M * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ))
          = 2 * (((k : ℝ) + 1) ^ M * (2 : ℝ) ^ (-(1 / 4 : ℝ) * (k : ℝ))) *
              (2 : ℝ) ^ (-(1 / 4 : ℝ) * (k : ℝ)) := by rw [hsplit]; ring
        _ ≤ 2 * C_poly * (2 * C_poly / c_min)⁻¹ := by gcongr; exact hpoly k
        _ = c_min := by rw [inv_div]; field_simp [hC_poly.ne']
    have hexp_k : (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) ≤
        Real.exp (-C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hk_r : (C_K : ℝ) * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hk_CK
      have h1 : (2 / Real.log 2) * (C_rb + L_c) *
          (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) ≤ (k : ℝ) := by
        calc (2 / Real.log 2) * (C_rb + L_c) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ))
            ≤ (C_K : ℝ) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by gcongr
          _ ≤ (k : ℝ) := by linarith
      have h2 : (C_rb + L_c) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) ≤
          (1 / 2 : ℝ) * (k : ℝ) * Real.log 2 := by
        have hm := mul_le_mul_of_nonneg_right h1 hlog2_pos.le
        field_simp [hlog2_pos.ne'] at hm; linarith
      have hnn : 0 ≤ ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by positivity
      have hLnn : 0 ≤ L_c * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) :=
        mul_nonneg hL_c_pos.le hnn
      have hsplit_sum : (C_rb + L_c) * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) =
          C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) +
            L_c * (((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by ring
      linarith
    have h2neg_split : ((2 : ℝ) ^ k)⁻¹ =
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    calc anisoRadius d M k N j
        = 2 * (((k + 1 : ℝ) * Real.log 2) ^ M) / ((N : ℝ) ^ (j.val + 1)) := by
            rw [anisoRadius_apply]
      _ ≤ 2 * ((k : ℝ) + 1) ^ M / ((2 : ℝ) ^ k) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hNj
          have hbase : (k + 1 : ℝ) * Real.log 2 ≤ (k : ℝ) + 1 := by
            have : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
            nlinarith
          gcongr
      _ = (2 * ((k : ℝ) + 1) ^ M * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ))) *
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by rw [div_eq_mul_inv, h2neg_split]; ring
      _ ≤ c_min * Real.exp (-C_rb * ((s + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) := by gcongr
      _ ≤ shellBigRadius d r₀ κ C_r ρ s := hrbig_lb s

/-- High-scale shell geometry: existence of `K_dom, C_K` ensuring `anisoRadius ≤ shellBigRadius`
and all scale/radius inequalities for `shellBigScale K_init K_dom C_K` at every shell `s`. -/
theorem exists_shellBigScale_geometry (d M K_init : ℕ) (hM : 1 ≤ M) {r₀ κ ρ C_r : ℝ}
    (hr₀ : 0 < r₀) (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC_r : 0 < C_r) :
    ∃ (K_dom C_K : ℕ),
      (∀ s : ℕ,
        K_init ≤ shellBigScale K_init K_dom C_K s ∧
        shellStart M s ≤ shellBigScale K_init K_dom C_K s ∧
        shellBigScale K_init K_dom C_K s ≤ 2 ^ ((K_init + K_dom + C_K) + 2 * s) ∧
        2 * shellBigRadius d r₀ κ C_r ρ s ≤ 1 / (4 * (shellQ d ρ s : ℝ)) ∧
        1 ≤ (2 : ℝ) ^ (shellBigScale K_init K_dom C_K s) * shellBigRadius d r₀ κ C_r ρ s) ∧
      (∀ (s k N : ℕ), shellBigScale K_init K_dom C_K s ≤ k → 2 ^ k ≤ N →
        ∀ j : Fin d, anisoRadius d M k N j ≤ shellBigRadius d r₀ κ C_r ρ s) := by
  obtain ⟨K_dom, C_K, hgeom⟩ :=
    exists_shellScale_geometry_of_ge d M K_init hM hr₀ hκ hκ4 hρ hρ1 hC_r
  obtain ⟨h1, h2⟩ := hgeom (shellBigScale K_init K_dom C_K) fun s ↦ by
    rw [shellBigScale_apply]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨K_dom, C_K, fun s ↦ ?_, h2⟩
  obtain ⟨hs1, hs2, hs3⟩ := h1 s
  refine ⟨?_, hs1, shellBigScale_le_pow K_init K_dom C_K s, hs2, hs3⟩
  rw [shellBigScale_apply]
  exact le_max_left _ _

end

end PaperLib.Dynamics.NilfactorGowers
