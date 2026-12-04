module

public import PaperLib.Analysis.Gabor.Basic

import Mathlib.Analysis.Complex.Liouville

/-!
# Roumieu Gelfand–Shilov Spaces and Stretched-Exponential Decay

This module develops the one-dimensional Roumieu Gelfand–Shilov spaces
$\mathcal{S}_s^\sigma(\mathbb{R})$ of smooth complex-valued functions with simultaneous factorial
control on polynomial moments and
iterated derivatives, together with their canonical embeddings into the Schwartz space
$\mathcal{S}(\mathbb{R})$ and the Wiener amalgam space $W(L^\infty, \ell^1)$, spatial and Fourier
stretched-exponential decay bounds, super-log-exponential tail limits below the critical threshold
$1$, and Gaussian versus algebraic-decay benchmarks.

## Main declarations

- Carrier & basic API (`PaperLib.GelfandShilov`): `MemRoumieu`, `memRoumieu_def`,
  `memRoumieu_iff`, `memRoumieu_iff_sSup`, `MemRoumieu.contDiff`, `MemRoumieu.continuous`,
  `MemRoumieu.aestronglyMeasurable`.
- Linear structure & monotonicity (`PaperLib.GelfandShilov`): `memRoumieu_zero`, `MemRoumieu.smul`,
  `MemRoumieu.const_mul`, `MemRoumieu.neg`, `MemRoumieu.add`, `MemRoumieu.sub`,
  `roumieuSubmodule`, `mem_roumieuSubmodule_iff`, `MemRoumieu.mono`, `roumieuSubmodule_mono`.
- Embeddings (`PaperLib.GelfandShilov`): `MemRoumieu.toSchwartzMap`, `MemRoumieu.coe_toSchwartzMap`,
  `MemRoumieu.toSchwartzMap_apply`, `MemRoumieu.memWienerShiftSpace`, `MemRoumieu.integrable`,
  `MemRoumieu.memLp_two`.
- Stretched-exponential & super-log-exponential decay (`PaperLib.GelfandShilov`):
  `MemRoumieu.exists_exp_decay_spatial`, `MemRoumieu.exists_exp_decay_fourier`,
  `MemRoumieu.tendsto_norm_mul_exp_mul_log`,
  `MemRoumieu.tendsto_norm_mul_exp_mul_log_of_lt_one`,
  `MemRoumieu.tendsto_norm_fourier_mul_exp_mul_log`,
  `MemRoumieu.tendsto_norm_fourier_mul_exp_mul_log_of_lt_one`,
  `MemRoumieu.exists_pos_norm_mul_exp_mul_log_le_one`,
  `MemRoumieu.exists_pos_norm_fourier_mul_exp_mul_log_le_one`.
- Benchmarks & non-vacuity (`PaperLib.GelfandShilov`): `memRoumieu_exp_neg_sq_half`,
  `memRoumieu_exp_neg_sq`, `nontrivial_roumieuSubmodule_of_half_le`,
  `nontrivial_roumieuSubmodule`, `not_memRoumieu_const_one`, `not_memRoumieu_inv_one_add_sq`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff FourierTransform Nat

namespace PaperLib.GelfandShilov

/-! ### Roumieu Gelfand–Shilov carrier and basic characterizations -/

/-- Membership in the Roumieu Gelfand–Shilov class $\mathcal{S}_s^\sigma(\mathbb{R})$:
`f : ℝ → ℂ` is smooth on `ℝ` and admits constants `C, h > 0` such that
`|t| ^ m * ‖iteratedDeriv n f t‖ ≤ C * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ`
for all `m, n : ℕ` and `t : ℝ`. -/
def MemRoumieu (s σ : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∃ C > 0, ∃ h > 0, ∀ (m n : ℕ) (t : ℝ),
      |t| ^ m * ‖iteratedDeriv n f t‖ ≤
        C * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ

theorem memRoumieu_def (s σ : ℝ) (f : ℝ → ℂ) :
    MemRoumieu s σ f =
      (ContDiff ℝ ∞ f ∧
        ∃ C > 0, ∃ h > 0, ∀ (m n : ℕ) (t : ℝ),
          |t| ^ m * ‖iteratedDeriv n f t‖ ≤
            C * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ) := by
  rfl

@[grind =]
theorem memRoumieu_iff {s σ : ℝ} {f : ℝ → ℂ} :
    MemRoumieu s σ f ↔
      ContDiff ℝ ∞ f ∧
        ∃ C > 0, ∃ h > 0, ∀ (m n : ℕ) (t : ℝ),
          |t| ^ m * ‖iteratedDeriv n f t‖ ≤
            C * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ := by
  rfl

/-- Every function in $\mathcal{S}_s^\sigma(\mathbb{R})$ is smooth on `ℝ`. -/
theorem MemRoumieu.contDiff {s σ : ℝ} {f : ℝ → ℂ} (hf : MemRoumieu s σ f) :
    ContDiff ℝ ∞ f :=
  hf.1

/-- Every function in $\mathcal{S}_s^\sigma(\mathbb{R})$ is continuous on `ℝ`. -/
theorem MemRoumieu.continuous {s σ : ℝ} {f : ℝ → ℂ} (hf : MemRoumieu s σ f) :
    Continuous f :=
  hf.contDiff.continuous

/-- Every function in $\mathcal{S}_s^\sigma(\mathbb{R})$ is almost everywhere strongly measurable
with respect to Lebesgue measure on `ℝ`. -/
theorem MemRoumieu.aestronglyMeasurable {s σ : ℝ} {f : ℝ → ℂ} (hf : MemRoumieu s σ f) :
    AEStronglyMeasurable f volume :=
  hf.continuous.aestronglyMeasurable

private lemma norm_ofReal_pow_mul_eq (t : ℝ) (m : ℕ) (z : ℂ) :
    ‖(t : ℂ) ^ m * z‖ = |t| ^ m * ‖z‖ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- Supremum-seminorm characterization of membership in $\mathcal{S}_s^\sigma(\mathbb{R})$:
each weighted derivative `t ↦ ‖(t : ℂ) ^ m * iteratedDeriv n f t‖` is bounded above on `ℝ` with
supremum at most `C * h ^ (m + n) * (m!)^s * (n!)^σ`. -/
theorem memRoumieu_iff_sSup {s σ : ℝ} {f : ℝ → ℂ} :
    MemRoumieu s σ f ↔
      ContDiff ℝ ∞ f ∧
        ∃ C > 0, ∃ h > 0, ∀ m n : ℕ,
          BddAbove (Set.range fun t : ℝ ↦ ‖(t : ℂ) ^ m * iteratedDeriv n f t‖) ∧
            sSup (Set.range fun t : ℝ ↦ ‖(t : ℂ) ^ m * iteratedDeriv n f t‖) ≤
              C * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ := by
  refine ⟨fun ⟨hsmooth, C, hC, h, hh, hbound⟩ ↦ ⟨hsmooth, C, hC, h, hh, fun m n ↦ ?_⟩,
    fun ⟨hsmooth, C, hC, h, hh, hsup⟩ ↦ ⟨hsmooth, C, hC, h, hh, fun m n t ↦ ?_⟩⟩
  · refine ⟨⟨C * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ, ?_⟩,
      csSup_le (Set.range_nonempty _) ?_⟩ <;>
    · rintro _ ⟨t, rfl⟩
      dsimp only
      rw [norm_ofReal_pow_mul_eq]
      exact hbound m n t
  · obtain ⟨hbdd, hle⟩ := hsup m n
    rw [← norm_ofReal_pow_mul_eq]
    exact (le_csSup hbdd ⟨t, rfl⟩).trans hle

/-! ### Linear subspace structure and index monotonicity -/

/-- The zero function belongs to $\mathcal{S}_s^\sigma(\mathbb{R})$ for all `s, σ : ℝ`. -/
theorem memRoumieu_zero (s σ : ℝ) : MemRoumieu s σ 0 := by
  refine ⟨contDiff_const, 1, zero_lt_one, 1, zero_lt_one, fun m n t ↦ ?_⟩
  rw [iteratedDeriv_const_zero, norm_zero, mul_zero]
  positivity

/-- $\mathcal{S}_s^\sigma(\mathbb{R})$ is closed under scalar multiplication by `ℂ`. -/
theorem MemRoumieu.smul {s σ : ℝ} {f : ℝ → ℂ} (c : ℂ) (hf : MemRoumieu s σ f) :
    MemRoumieu s σ (c • f) := by
  obtain ⟨hsmooth, C, hC, h, hh, hbound⟩ := hf
  refine ⟨hsmooth.const_smul c, (‖c‖ + 1) * C, by positivity, h, hh, fun m n t ↦ ?_⟩
  rw [iteratedDeriv_const_smul_field, norm_smul]
  calc |t| ^ m * (‖c‖ * ‖iteratedDeriv n f t‖)
      = ‖c‖ * (|t| ^ m * ‖iteratedDeriv n f t‖) := by ring
    _ ≤ (‖c‖ + 1) * (C * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ) := by
        refine mul_le_mul (by linarith) (hbound m n t) (by positivity) (by positivity)
    _ = (‖c‖ + 1) * C * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ := by ring

/-- $\mathcal{S}_s^\sigma(\mathbb{R})$ is closed under pointwise left multiplication by a complex
constant. -/
theorem MemRoumieu.const_mul {s σ : ℝ} {f : ℝ → ℂ} (c : ℂ) (hf : MemRoumieu s σ f) :
    MemRoumieu s σ (fun x ↦ c * f x) :=
  hf.smul c

/-- $\mathcal{S}_s^\sigma(\mathbb{R})$ is closed under negation. -/
theorem MemRoumieu.neg {s σ : ℝ} {f : ℝ → ℂ} (hf : MemRoumieu s σ f) :
    MemRoumieu s σ (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1 : ℂ)

/-- $\mathcal{S}_s^\sigma(\mathbb{R})$ is closed under addition. -/
theorem MemRoumieu.add {s σ : ℝ} {f g : ℝ → ℂ}
    (hf : MemRoumieu s σ f) (hg : MemRoumieu s σ g) :
    MemRoumieu s σ (f + g) := by
  obtain ⟨hsf, C₁, hC₁, h₁, hh₁, hbf⟩ := hf
  obtain ⟨hsg, C₂, hC₂, h₂, hh₂, hbg⟩ := hg
  let h := max h₁ h₂
  have hh : 0 < h := lt_max_of_lt_left hh₁
  refine ⟨hsf.add hsg, C₁ + C₂, by positivity, h, hh, fun m n t ↦ ?_⟩
  have hfn : ContDiffAt ℝ n f t := (hsf.of_le (mod_cast le_top)).contDiffAt
  have hgn : ContDiffAt ℝ n g t := (hsg.of_le (mod_cast le_top)).contDiffAt
  rw [iteratedDeriv_add hfn hgn]
  have hp₁ : h₁ ^ (m + n) ≤ h ^ (m + n) := pow_le_pow_left₀ hh₁.le (le_max_left _ _) _
  have hp₂ : h₂ ^ (m + n) ≤ h ^ (m + n) := pow_le_pow_left₀ hh₂.le (le_max_right _ _) _
  calc |t| ^ m * ‖iteratedDeriv n f t + iteratedDeriv n g t‖
      ≤ |t| ^ m * (‖iteratedDeriv n f t‖ + ‖iteratedDeriv n g t‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = |t| ^ m * ‖iteratedDeriv n f t‖ + |t| ^ m * ‖iteratedDeriv n g t‖ := mul_add _ _ _
    _ ≤ C₁ * h₁ ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ +
          C₂ * h₂ ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ :=
        add_le_add (hbf m n t) (hbg m n t)
    _ ≤ C₁ * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ +
          C₂ * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ := by
        gcongr
    _ = (C₁ + C₂) * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ := by ring

/-- $\mathcal{S}_s^\sigma(\mathbb{R})$ is closed under subtraction. -/
theorem MemRoumieu.sub {s σ : ℝ} {f g : ℝ → ℂ}
    (hf : MemRoumieu s σ f) (hg : MemRoumieu s σ g) :
    MemRoumieu s σ (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- The Roumieu Gelfand–Shilov space $\mathcal{S}_s^\sigma(\mathbb{R})$ bundled as a `ℂ`-submodule
of `ℝ → ℂ`. -/
def roumieuSubmodule (s σ : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | MemRoumieu s σ f}
  zero_mem' := memRoumieu_zero s σ
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp, grind =]
theorem mem_roumieuSubmodule_iff {s σ : ℝ} {f : ℝ → ℂ} :
    f ∈ roumieuSubmodule s σ ↔ MemRoumieu s σ f := by
  rfl

/-- Monotonicity of Roumieu Gelfand–Shilov spaces in both indices:
if `s₁ ≤ s₂` and `σ₁ ≤ σ₂`, then $\mathcal{S}_{s_1}^{\sigma_1}(\mathbb{R}) \subseteq
\mathcal{S}_{s_2}^{\sigma_2}(\mathbb{R})$. -/
theorem MemRoumieu.mono {s₁ s₂ σ₁ σ₂ : ℝ} {f : ℝ → ℂ}
    (hs : s₁ ≤ s₂) (hσ : σ₁ ≤ σ₂) (hf : MemRoumieu s₁ σ₁ f) :
    MemRoumieu s₂ σ₂ f := by
  obtain ⟨hsmooth, C, hC, h, hh, hbound⟩ := hf
  refine ⟨hsmooth, C, hC, h, hh, fun m n t ↦ (hbound m n t).trans ?_⟩
  have hm1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hn1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hms : (m.factorial : ℝ) ^ s₁ ≤ (m.factorial : ℝ) ^ s₂ :=
    Real.rpow_le_rpow_of_exponent_le hm1 hs
  have hnσ : (n.factorial : ℝ) ^ σ₁ ≤ (n.factorial : ℝ) ^ σ₂ :=
    Real.rpow_le_rpow_of_exponent_le hn1 hσ
  gcongr

/-- Submodule inclusion induced by index monotonicity of Roumieu Gelfand–Shilov classes. -/
theorem roumieuSubmodule_mono {s₁ s₂ σ₁ σ₂ : ℝ} (hs : s₁ ≤ s₂) (hσ : σ₁ ≤ σ₂) :
    roumieuSubmodule s₁ σ₁ ≤ roumieuSubmodule s₂ σ₂ :=
  fun _ hf ↦ hf.mono hs hσ

/-! ### Canonical Schwartz lift and Wiener shift space embedding -/

/-- Canonical lift of a Roumieu Gelfand–Shilov function `f` to `SchwartzMap ℝ ℂ`. -/
def MemRoumieu.toSchwartzMap {s σ : ℝ} {f : ℝ → ℂ} (hf : MemRoumieu s σ f) :
    SchwartzMap ℝ ℂ where
  toFun := f
  smooth' := hf.contDiff
  decay' k n := by
    obtain ⟨C, _, h, _, hbound⟩ := hf.2
    refine ⟨C * h ^ (k + n) * (k.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ, fun x ↦ ?_⟩
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbound k n x

@[simp, grind =]
theorem MemRoumieu.coe_toSchwartzMap {s σ : ℝ} {f : ℝ → ℂ} (hf : MemRoumieu s σ f) :
    (hf.toSchwartzMap : ℝ → ℂ) = f := by
  rfl

/-- Pointwise evaluation of `MemRoumieu.toSchwartzMap` agrees definitionally with `f`. -/
theorem MemRoumieu.toSchwartzMap_apply {s σ : ℝ} {f : ℝ → ℂ}
    (hf : MemRoumieu s σ f) (x : ℝ) :
    hf.toSchwartzMap x = f x := by
  rfl

private lemma norm_iteratedDeriv_le_inv_one_add_sq {s σ C h : ℝ} {f : ℝ → ℂ}
    (hbound : ∀ (m n : ℕ) (t : ℝ),
      |t| ^ m * ‖iteratedDeriv n f t‖ ≤
        C * h ^ (m + n) * (m.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ σ)
    (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k f x‖ ≤
      (C * (1 + h ^ 2 * (2 : ℝ) ^ s) * h ^ k * (k.factorial : ℝ) ^ σ) / (1 + x ^ 2) := by
  have h0 := hbound 0 k x
  have h2 := hbound 2 k x
  simp only [pow_zero, one_mul, zero_add, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
    mul_one] at h0
  have h2' : x ^ 2 * ‖iteratedDeriv k f x‖ ≤
      C * h ^ (2 + k) * (2 : ℝ) ^ s * (k.factorial : ℝ) ^ σ := by
    simpa only [sq_abs, Nat.factorial_two, Nat.cast_ofNat] using h2
  rw [le_div_iff₀' (by positivity)]
  calc (1 + x ^ 2) * ‖iteratedDeriv k f x‖
      = ‖iteratedDeriv k f x‖ + x ^ 2 * ‖iteratedDeriv k f x‖ := by ring
    _ ≤ C * h ^ k * (k.factorial : ℝ) ^ σ +
          C * h ^ (2 + k) * (2 : ℝ) ^ s * (k.factorial : ℝ) ^ σ := add_le_add h0 h2'
    _ = C * (1 + h ^ 2 * (2 : ℝ) ^ s) * h ^ k * (k.factorial : ℝ) ^ σ := by
        rw [pow_add]; ring

/-- Every function in $\mathcal{S}_s^\sigma(\mathbb{R})$ belongs to the Wiener shift space
`W(L∞, ℓ¹)`. -/
theorem MemRoumieu.memWienerShiftSpace {s σ : ℝ} {f : ℝ → ℂ} (hf : MemRoumieu s σ f) :
    Gabor.MemWienerShiftSpace f := by
  have hmeas : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  obtain ⟨_, C, hC, h, hh, hbound⟩ := hf
  refine Gabor.memWienerShiftSpace_of_inv_one_add_sq hmeas
    (C := C * (1 + h ^ 2 * (2 : ℝ) ^ s)) (by positivity) fun x ↦ ?_
  simpa only [iteratedDeriv_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    Real.one_rpow] using norm_iteratedDeriv_le_inv_one_add_sq hbound 0 x

/-- Every function in $\mathcal{S}_s^\sigma(\mathbb{R})$ is Lebesgue integrable on `ℝ`. -/
theorem MemRoumieu.integrable {s σ : ℝ} {f : ℝ → ℂ} (hf : MemRoumieu s σ f) :
    Integrable f volume :=
  hf.memWienerShiftSpace.integrable

/-- Every function in $\mathcal{S}_s^\sigma(\mathbb{R})$ belongs to
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem MemRoumieu.memLp_two {s σ : ℝ} {f : ℝ → ℂ} (hf : MemRoumieu s σ f) :
    MemLp f 2 volume :=
  hf.memWienerShiftSpace.memLp_two

/-! ### Stretched-exponential spatial and Fourier decay -/

private lemma nat_factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left k.le_succ k))

private lemma exists_exp_decay_of_pow_mul_le {s C h : ℝ} {g : ℝ → ℝ}
    (hs : 0 < s) (hC : 0 < C) (hh : 0 < h)
    (hbound : ∀ (m : ℕ) (x : ℝ), |x| ^ m * g x ≤ C * h ^ m * (m.factorial : ℝ) ^ s) :
    ∃ C' > 0, ∃ a > 0, ∀ x : ℝ, g x ≤ C' * Real.exp (-a * |x| ^ (1 / s)) := by
  let a : ℝ := (Real.exp 1 * h) ^ (-(1 / s))
  have ha : 0 < a := by positivity
  refine ⟨C * Real.exp 1, by positivity, a, ha, fun x ↦ ?_⟩
  have hg0 : g x ≤ C := by
    simpa only [pow_zero, one_mul, mul_one, Nat.factorial_zero, Nat.cast_one,
      Real.one_rpow] using hbound 0 x
  by_cases hx0 : x = 0
  · subst hx0
    rw [abs_zero, Real.zero_rpow (one_div_ne_zero hs.ne'), mul_zero, Real.exp_zero, mul_one]
    exact hg0.trans (le_mul_of_one_le_right hC.le (Real.one_le_exp zero_le_one))
  · have hxpos : 0 < |x| := abs_pos.mpr hx0
    let τ : ℝ := a * |x| ^ (1 / s)
    have hτ_eq : τ = (|x| / (Real.exp 1 * h)) ^ (1 / s) := by
      dsimp only [τ, a]
      rw [Real.div_rpow hxpos.le (by positivity), Real.rpow_neg (by positivity), inv_mul_eq_div]
    by_cases hτ1 : τ < 1
    · calc g x ≤ C := hg0
        _ = (C * Real.exp 1) * Real.exp (-1) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (C * Real.exp 1) * Real.exp (-a * |x| ^ (1 / s)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            dsimp only [τ] at hτ1
            linarith
    · push Not at hτ1
      let m : ℕ := ⌊τ⌋₊
      have hm_pos : 1 ≤ m := Nat.floor_pos.mpr hτ1
      have hm_le : (m : ℝ) ≤ τ := Nat.floor_le (zero_le_one.trans hτ1)
      have hτ_lt : τ < (m : ℝ) + 1 := Nat.lt_floor_add_one τ
      have hm_pos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hm_rpow : (m : ℝ) ^ s ≤ |x| / (Real.exp 1 * h) := by
        calc (m : ℝ) ^ s ≤ τ ^ s := Real.rpow_le_rpow hm_pos_real.le hm_le hs.le
          _ = ((|x| / (Real.exp 1 * h)) ^ (1 / s)) ^ s := by rw [hτ_eq]
          _ = |x| / (Real.exp 1 * h) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]
      have hhm_le : h * (m : ℝ) ^ s ≤ |x| / Real.exp 1 := by
        calc h * (m : ℝ) ^ s ≤ h * (|x| / (Real.exp 1 * h)) :=
              mul_le_mul_of_nonneg_left hm_rpow hh.le
          _ = |x| / Real.exp 1 := by field_simp [hh.ne']
      have hfac_rpow : (m.factorial : ℝ) ^ s ≤ ((m : ℝ) ^ s) ^ m := by
        have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
          exact_mod_cast nat_factorial_le_pow_self m
        calc (m.factorial : ℝ) ^ s ≤ ((m : ℝ) ^ m) ^ s :=
              Real.rpow_le_rpow (by positivity) hfac hs.le
          _ = (m : ℝ) ^ ((m : ℝ) * s) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos_real.le]
          _ = ((m : ℝ) ^ s) ^ m := by
              rw [mul_comm, Real.rpow_mul hm_pos_real.le, Real.rpow_natCast]
      have hprod : h ^ m * (m.factorial : ℝ) ^ s ≤ |x| ^ m * Real.exp (-(m : ℝ)) := by
        calc h ^ m * (m.factorial : ℝ) ^ s
            ≤ h ^ m * ((m : ℝ) ^ s) ^ m :=
              mul_le_mul_of_nonneg_left hfac_rpow (by positivity)
          _ = (h * (m : ℝ) ^ s) ^ m := (mul_pow _ _ _).symm
          _ ≤ (|x| / Real.exp 1) ^ m := pow_le_pow_left₀ (by positivity) hhm_le m
          _ = |x| ^ m * (Real.exp 1)⁻¹ ^ m := by rw [div_eq_mul_inv, mul_pow]
          _ = |x| ^ m * Real.exp (-(m : ℝ)) := by
              congr 1
              rw [← Real.exp_neg, ← Real.exp_nat_mul, mul_neg_one]
      have hgx : g x ≤ C * Real.exp (-(m : ℝ)) := by
        have hxm_pos : 0 < |x| ^ m := pow_pos hxpos m
        refine le_of_mul_le_mul_left ?_ hxm_pos
        calc |x| ^ m * g x ≤ C * h ^ m * (m.factorial : ℝ) ^ s := hbound m x
          _ = C * (h ^ m * (m.factorial : ℝ) ^ s) := mul_assoc _ _ _
          _ ≤ C * (|x| ^ m * Real.exp (-(m : ℝ))) :=
              mul_le_mul_of_nonneg_left hprod hC.le
          _ = |x| ^ m * (C * Real.exp (-(m : ℝ))) := by ring
      calc g x ≤ C * Real.exp (-(m : ℝ)) := hgx
        _ ≤ C * Real.exp (1 - τ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
        _ = (C * Real.exp 1) * Real.exp (-a * |x| ^ (1 / s)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            dsimp only [τ]
            ring

/-- Stretched-exponential spatial decay for $\mathcal{S}_s^\sigma(\mathbb{R})$ (`s > 0`):
there exist constants `C, a > 0` such that `‖f x‖ ≤ C * exp (-a * |x| ^ (1 / s))` for all
`x : ℝ`. -/
theorem MemRoumieu.exists_exp_decay_spatial {s σ : ℝ} {f : ℝ → ℂ}
    (hs : 0 < s) (hf : MemRoumieu s σ f) :
    ∃ C > 0, ∃ a > 0, ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-a * |x| ^ (1 / s)) := by
  obtain ⟨_, C, hC, h, hh, hbound⟩ := hf
  refine exists_exp_decay_of_pow_mul_le hs hC hh fun m x ↦ ?_
  simpa only [add_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
    Real.one_rpow, mul_one] using hbound m 0 x

private lemma integrable_inv_one_add_sq_real :
    Integrable (fun x : ℝ ↦ (1 : ℝ) / (1 + x ^ 2)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ((1 : ℂ) / (1 + (x : ℂ) ^ 2))) volume :=
    (Continuous.div continuous_const (by fun_prop) fun x ↦ by
      exact_mod_cast (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity)).aestronglyMeasurable
  have hwiener : Gabor.MemWienerShiftSpace (fun x : ℝ ↦ (1 : ℂ) / (1 + (x : ℂ) ^ 2)) := by
    refine Gabor.memWienerShiftSpace_of_inv_one_add_sq hmeas zero_le_one fun x ↦ ?_
    have hcast : (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine hwiener.integrable.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hcast : (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Stretched-exponential Fourier decay for $\mathcal{S}_s^\sigma(\mathbb{R})$ (`σ > 0`):
there exist constants `C, b > 0` such that `‖𝓕 f ξ‖ ≤ C * exp (-b * |ξ| ^ (1 / σ))` for all
`ξ : ℝ`. -/
theorem MemRoumieu.exists_exp_decay_fourier {s σ : ℝ} {f : ℝ → ℂ}
    (hσ : 0 < σ) (hf : MemRoumieu s σ f) :
    ∃ C > 0, ∃ b > 0, ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ C * Real.exp (-b * |ξ| ^ (1 / σ)) := by
  obtain ⟨hsmooth, C, hC, h, hh, hbound⟩ := hf
  have hint_base : Integrable (fun x : ℝ ↦ (1 : ℝ) / (1 + x ^ 2)) volume :=
    integrable_inv_one_add_sq_real
  let I₀ : ℝ := ∫ x : ℝ, (1 : ℝ) / (1 + x ^ 2)
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg fun x ↦ by positivity
  let M₀ : ℝ := C * (1 + h ^ 2 * (2 : ℝ) ^ s) * (I₀ + 1)
  have hM₀ : 0 < M₀ := mul_pos (mul_pos hC (by positivity)) (by linarith [hI₀_nonneg])
  have hint_deriv : ∀ k : ℕ, Integrable (iteratedDeriv k f) volume := fun k ↦ by
    have hmeas : AEStronglyMeasurable (iteratedDeriv k f) volume :=
      (hsmooth.continuous_iteratedDeriv k (mod_cast le_top)).aestronglyMeasurable
    refine (hint_base.const_mul (C * (1 + h ^ 2 * (2 : ℝ) ^ s) * h ^ k *
      (k.factorial : ℝ) ^ σ)).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa only [mul_one_div] using norm_iteratedDeriv_le_inv_one_add_sq hbound k x
  refine exists_exp_decay_of_pow_mul_le hσ hM₀ (div_pos hh Real.two_pi_pos) fun k ξ ↦ ?_
  have hfour : (2 * Real.pi * |ξ|) ^ k * ‖𝓕 f ξ‖ = ‖𝓕 (iteratedDeriv k f) ξ‖ := by
    have htop : ContDiff ℝ (⊤ : ℕ∞) f := hsmooth.of_le (mod_cast le_top)
    rw [Real.fourier_iteratedDeriv htop (fun j _ ↦ hint_deriv j) (le_top : (k : ℕ∞) ≤ ⊤),
      norm_smul, norm_pow]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
      Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hint_le : ‖𝓕 (iteratedDeriv k f) ξ‖ ≤ M₀ * h ^ k * (k.factorial : ℝ) ^ σ := by
    let A : ℝ := C * (1 + h ^ 2 * (2 : ℝ) ^ s) * h ^ k * (k.factorial : ℝ) ^ σ
    have hA : 0 ≤ A := by positivity
    calc ‖𝓕 (iteratedDeriv k f) ξ‖
        ≤ ∫ x : ℝ, ‖iteratedDeriv k f x‖ := VectorFourier.norm_fourierIntegral_le_integral_norm
          _ _ _ _ _
      _ ≤ ∫ x : ℝ, A * ((1 : ℝ) / (1 + x ^ 2)) := by
          refine integral_mono (hint_deriv k).norm (hint_base.const_mul A) fun x ↦ ?_
          simpa only [mul_one_div] using norm_iteratedDeriv_le_inv_one_add_sq hbound k x
      _ = A * I₀ := integral_const_mul A _
      _ ≤ A * (I₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hA
      _ = M₀ * h ^ k * (k.factorial : ℝ) ^ σ := by dsimp only [A, M₀]; ring
  have h2pi_pos : 0 < (2 * Real.pi) ^ k := pow_pos Real.two_pi_pos k
  refine le_of_mul_le_mul_left ?_ h2pi_pos
  calc (2 * Real.pi) ^ k * (|ξ| ^ k * ‖𝓕 f ξ‖)
      = (2 * Real.pi * |ξ|) ^ k * ‖𝓕 f ξ‖ := by rw [← mul_assoc, ← mul_pow]
    _ = ‖𝓕 (iteratedDeriv k f) ξ‖ := hfour
    _ ≤ M₀ * h ^ k * (k.factorial : ℝ) ^ σ := hint_le
    _ = (2 * Real.pi) ^ k * (M₀ * (h / (2 * Real.pi)) ^ k * (k.factorial : ℝ) ^ σ) := by
        rw [div_pow]
        field_simp [Real.two_pi_pos.ne']

/-! ### Super-log-exponential tail limits below the critical index `1` -/

private lemma tendsto_mul_exp_mul_log_of_exp_decay {p C a c : ℝ} {g : ℝ → ℝ}
    (hp : 1 < p) (hC : 0 < C) (ha : 0 < a) (hc : 0 < c) (hg0 : ∀ x, 0 ≤ g x)
    (hg : ∀ x : ℝ, g x ≤ C * Real.exp (-a * |x| ^ p)) :
    Tendsto (fun x : ℝ ↦ g x * Real.exp (c * x * Real.log x)) atTop (nhds 0) := by
  let δ : ℝ := (p - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let X₀ : ℝ := max 1 (((c / δ + 1) / a) ^ (1 / δ))
  have hbound_ev : ∀ᶠ x : ℝ in atTop, g x * Real.exp (c * x * Real.log x) ≤ C * Real.exp (-x) := by
    refine (eventually_ge_atTop X₀).mono fun x hx ↦ ?_
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx1
    have hlog : Real.log x ≤ (1 / δ) * x ^ δ := by
      have h1 : δ * Real.log x ≤ x ^ δ - 1 := by
        rw [← Real.log_rpow hxpos]
        exact Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)
      rw [one_div_mul_eq_div, le_div_iff₀' hδ]
      linarith
    have hxδ_ge : c / δ + 1 ≤ a * x ^ δ := by
      have hxX : ((c / δ + 1) / a) ^ (1 / δ) ≤ x := (le_max_right _ _).trans hx
      have hpow : (((c / δ + 1) / a) ^ (1 / δ)) ^ δ ≤ x ^ δ :=
        Real.rpow_le_rpow (by positivity) hxX hδ.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one,
        div_le_iff₀ ha] at hpow
      linarith
    have hp_split : x ^ p = x ^ δ * x ^ (1 + δ) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      dsimp only [δ]
      ring
    have hx_one_add : x ≤ x ^ (1 + δ) := by
      have h1δ : (1 : ℝ) ≤ 1 + δ := by linarith
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 h1δ
    have hexp_le : -a * x ^ p + c * x * Real.log x ≤ -x := by
      have hc_mul : c * x * Real.log x ≤ (c / δ) * x ^ (1 + δ) := by
        calc c * x * Real.log x
            ≤ c * x * ((1 / δ) * x ^ δ) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = (c / δ) * (x ^ (1 : ℝ) * x ^ δ) := by rw [Real.rpow_one]; ring
          _ = (c / δ) * x ^ (1 + δ) := by rw [← Real.rpow_add hxpos]
      calc -a * x ^ p + c * x * Real.log x
          ≤ -a * (x ^ δ * x ^ (1 + δ)) + (c / δ) * x ^ (1 + δ) := by
            rw [← hp_split]; linarith
        _ = (c / δ - a * x ^ δ) * x ^ (1 + δ) := by ring
        _ ≤ (-1) * x ^ (1 + δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ -x := by linarith
    calc g x * Real.exp (c * x * Real.log x)
        ≤ (C * Real.exp (-a * |x| ^ p)) * Real.exp (c * x * Real.log x) :=
          mul_le_mul_of_nonneg_right (hg x) (Real.exp_nonneg _)
      _ = C * Real.exp (-a * x ^ p + c * x * Real.log x) := by
          rw [abs_of_pos hxpos, mul_assoc, ← Real.exp_add]
      _ ≤ C * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC.le
  have htend_rhs : Tendsto (fun x : ℝ ↦ C * Real.exp (-x)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun x ↦ mul_nonneg (hg0 x) (Real.exp_nonneg _)) hbound_ev

/-- Super-log-exponential spatial tail limit for `0 < s < 1`:
for every `f ∈ 𝓢_s^σ(ℝ)` and `c > 0`, `‖f x‖ * exp (c * x * log x) → 0` as `x → +∞`. -/
theorem MemRoumieu.tendsto_norm_mul_exp_mul_log {s σ : ℝ} {f : ℝ → ℂ}
    (hs0 : 0 < s) (hs1 : s < 1) (hf : MemRoumieu s σ f) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ ‖f x‖ * Real.exp (c * x * Real.log x)) atTop (nhds 0) := by
  obtain ⟨C, hC, a, ha, hdec⟩ := hf.exists_exp_decay_spatial hs0
  exact tendsto_mul_exp_mul_log_of_exp_decay (one_lt_one_div hs0 hs1) hC ha hc
    (fun _ ↦ norm_nonneg _) hdec

/-- Super-log-exponential spatial tail limit for all `s < 1`:
for every `f ∈ 𝓢_s^σ(ℝ)` and `c > 0`, `‖f x‖ * exp (c * x * log x) → 0` as `x → +∞`. -/
theorem MemRoumieu.tendsto_norm_mul_exp_mul_log_of_lt_one {s σ : ℝ} {f : ℝ → ℂ}
    (hs1 : s < 1) (hf : MemRoumieu s σ f) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ ‖f x‖ * Real.exp (c * x * Real.log x)) atTop (nhds 0) :=
  (hf.mono (le_max_left s (1 / 2)) le_rfl).tendsto_norm_mul_exp_mul_log
    (lt_of_lt_of_le (by norm_num) (le_max_right s (1 / 2))) (max_lt hs1 (by norm_num)) hc

/-- Super-log-exponential Fourier tail limit for `0 < σ < 1`:
for every `f ∈ 𝓢_s^σ(ℝ)` and `c > 0`, `‖𝓕 f ξ‖ * exp (c * ξ * log ξ) → 0` as `ξ → +∞`. -/
theorem MemRoumieu.tendsto_norm_fourier_mul_exp_mul_log {s σ : ℝ} {f : ℝ → ℂ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hf : MemRoumieu s σ f) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ * Real.exp (c * ξ * Real.log ξ)) atTop (nhds 0) := by
  obtain ⟨C, hC, b, hb, hdec⟩ := hf.exists_exp_decay_fourier hσ0
  exact tendsto_mul_exp_mul_log_of_exp_decay (one_lt_one_div hσ0 hσ1) hC hb hc
    (fun _ ↦ norm_nonneg _) hdec

/-- Super-log-exponential Fourier tail limit for all `σ < 1`:
for every `f ∈ 𝓢_s^σ(ℝ)` and `c > 0`, `‖𝓕 f ξ‖ * exp (c * ξ * log ξ) → 0` as `ξ → +∞`. -/
theorem MemRoumieu.tendsto_norm_fourier_mul_exp_mul_log_of_lt_one {s σ : ℝ} {f : ℝ → ℂ}
    (hσ1 : σ < 1) (hf : MemRoumieu s σ f) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ * Real.exp (c * ξ * Real.log ξ)) atTop (nhds 0) :=
  (hf.mono le_rfl (le_max_left σ (1 / 2))).tendsto_norm_fourier_mul_exp_mul_log
    (lt_of_lt_of_le (by norm_num) (le_max_right σ (1 / 2))) (max_lt hσ1 (by norm_num)) hc

/-- Quantitative positive-threshold version of super-log-exponential spatial decay (`s < 1`):
for every `c > 0`, there exists `X > 0` such that `‖f x‖ * exp (c * x * log x) ≤ 1` for all
`x ≥ X`. -/
theorem MemRoumieu.exists_pos_norm_mul_exp_mul_log_le_one {s σ : ℝ} {f : ℝ → ℂ}
    (hs1 : s < 1) (hf : MemRoumieu s σ f) {c : ℝ} (hc : 0 < c) :
    ∃ X > 0, ∀ x : ℝ, X ≤ x → ‖f x‖ * Real.exp (c * x * Real.log x) ≤ 1 := by
  have ht := (hf.tendsto_norm_mul_exp_mul_log_of_lt_one hs1 hc).eventually
    (Iio_mem_nhds zero_lt_one)
  rw [eventually_atTop] at ht
  obtain ⟨X, hX⟩ := ht
  exact ⟨max X 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx ↦ (hX x ((le_max_left _ _).trans hx)).le⟩

/-- Quantitative positive-threshold version of super-log-exponential Fourier decay (`σ < 1`):
for every `c > 0`, there exists `X > 0` such that `‖𝓕 f ξ‖ * exp (c * ξ * log ξ) ≤ 1` for all
`ξ ≥ X`. -/
theorem MemRoumieu.exists_pos_norm_fourier_mul_exp_mul_log_le_one {s σ : ℝ} {f : ℝ → ℂ}
    (hσ1 : σ < 1) (hf : MemRoumieu s σ f) {c : ℝ} (hc : 0 < c) :
    ∃ X > 0, ∀ ξ : ℝ, X ≤ ξ → ‖𝓕 f ξ‖ * Real.exp (c * ξ * Real.log ξ) ≤ 1 := by
  have ht := (hf.tendsto_norm_fourier_mul_exp_mul_log_of_lt_one hσ1 hc).eventually
    (Iio_mem_nhds zero_lt_one)
  rw [eventually_atTop] at ht
  obtain ⟨X, hX⟩ := ht
  exact ⟨max X 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun ξ hξ ↦ (hX ξ ((le_max_left _ _).trans hξ)).le⟩

/-! ### Positive and negative benchmarks -/

private lemma iteratedDeriv_comp_ofReal {F : ℂ → ℂ} (hF : ContDiff ℂ ∞ F) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ F (x : ℂ)) t = iteratedDeriv n F (t : ℂ) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have hd : Differentiable ℂ (iteratedDeriv n F) :=
      hF.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
    exact ((hd (t : ℂ)).hasDerivAt.comp_ofReal).deriv

/-- The Gaussian `x ↦ exp (-x ^ 2)` belongs to the minimal nontrivial symmetric Roumieu class
$\mathcal{S}_{1/2}^{1/2}(\mathbb{R})$. -/
theorem memRoumieu_exp_neg_sq_half :
    MemRoumieu (1 / 2) (1 / 2) (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2)
  have hF_diff : Differentiable ℂ F := by dsimp only [F]; fun_prop
  have hF_contDiff : ContDiff ℂ ∞ F := by dsimp only [F]; fun_prop
  have hsmooth : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) := by
    change ContDiff ℝ ∞ fun x : ℝ ↦ Complex.exp (-(Complex.ofRealCLM x) ^ 2)
    fun_prop
  refine ⟨hsmooth, Real.exp 1, Real.exp_pos 1, Real.exp 1, Real.exp_pos 1, fun m n t ↦ ?_⟩
  rw [show (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) = (fun x : ℝ ↦ F (x : ℂ)) from rfl,
    iteratedDeriv_comp_ofReal hF_contDiff n t]
  let R : ℝ := Real.sqrt (n + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hsphere : ∀ z ∈ Metric.sphere (t : ℂ) R,
      ‖F z‖ ≤ Real.exp ((n : ℝ) + 1) * Real.exp (-t ^ 2 / 2) := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    let w : ℂ := z - (t : ℂ)
    have hw_sq : w.re ^ 2 + w.im ^ 2 = (n : ℝ) + 1 := by
      have h1 : Complex.normSq w = R ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, hz]
      simpa only [Complex.normSq_apply, sq] using h1.trans hR_sq
    have hz_eq : z = (t : ℂ) + w := by dsimp only [w]; ring
    have hre : (-z ^ 2).re ≤ ((n : ℝ) + 1) + (-t ^ 2 / 2) := by
      have hre_z : (-z ^ 2).re = -(t + w.re) ^ 2 + w.im ^ 2 := by
        rw [hz_eq]
        simp [sq]
        ring
      have halg : -(t + w.re) ^ 2 + w.im ^ 2 =
          (w.re ^ 2 + w.im ^ 2) - (t + 2 * w.re) ^ 2 / 2 - t ^ 2 / 2 := by ring
      have hnonneg : 0 ≤ (t + 2 * w.re) ^ 2 / 2 := by positivity
      linarith [hre_z, halg, hnonneg, hw_sq]
    dsimp only [F]
    rw [Complex.norm_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hre
  have hcauchy : ‖iteratedDeriv n F (t : ℂ)‖ ≤
      (n.factorial : ℝ) * (Real.exp ((n : ℝ) + 1) * Real.exp (-t ^ 2 / 2)) / R ^ n :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos
      hF_diff.diffContOnCl hsphere
  have hn_ratio : (n.factorial : ℝ) / R ^ n ≤ (n.factorial : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ (pow_pos hR_pos n), ← Real.sqrt_eq_rpow]
    have hsq_le : ((n.factorial : ℝ)) ^ 2 ≤
        (Real.sqrt (n.factorial : ℝ) * R ^ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul, hR_sq]
      have h1 : n.factorial ≤ (n + 1) ^ n :=
        (nat_factorial_le_pow_self n).trans (Nat.pow_le_pow_left n.le_succ n)
      have h1' : (n.factorial : ℝ) ≤ ((n : ℝ) + 1) ^ n := by exact_mod_cast h1
      calc (n.factorial : ℝ) ^ 2 = (n.factorial : ℝ) * (n.factorial : ℝ) := sq _
        _ ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) ^ n :=
            mul_le_mul_of_nonneg_left h1' (by positivity)
    rw [sq, sq] at hsq_le
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq_le
  have hderiv_le : ‖iteratedDeriv n F (t : ℂ)‖ ≤
      Real.exp 1 * (Real.exp 1) ^ n * (n.factorial : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-t ^ 2 / 2) := by
    calc ‖iteratedDeriv n F (t : ℂ)‖
        ≤ ((n.factorial : ℝ) / R ^ n) *
            (Real.exp ((n : ℝ) + 1) * Real.exp (-t ^ 2 / 2)) := by
          linarith [hcauchy, show (n.factorial : ℝ) *
            (Real.exp ((n : ℝ) + 1) * Real.exp (-t ^ 2 / 2)) / R ^ n =
            ((n.factorial : ℝ) / R ^ n) *
              (Real.exp ((n : ℝ) + 1) * Real.exp (-t ^ 2 / 2)) by ring]
      _ ≤ (n.factorial : ℝ) ^ (1 / 2 : ℝ) *
            (Real.exp ((n : ℝ) + 1) * Real.exp (-t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hn_ratio (by positivity)
      _ = Real.exp 1 * (Real.exp 1) ^ n * (n.factorial : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-t ^ 2 / 2) := by
          rw [add_comm (n : ℝ) 1, Real.exp_add, ← Real.exp_nat_mul, mul_one]
          ring
  have hmom_le : |t| ^ m * Real.exp (-t ^ 2 / 2) ≤
      (Real.exp 1) ^ m * (m.factorial : ℝ) ^ (1 / 2 : ℝ) := by
    have hpow_exp : (t ^ 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (t ^ 2) :=
      Real.pow_div_factorial_le_exp (t ^ 2) (sq_nonneg t) m
    have hsq : (|t| ^ m * Real.exp (-t ^ 2 / 2)) ^ 2 ≤ (Real.sqrt (m.factorial : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, mul_comm m 2, pow_mul, sq_abs,
        ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (-t ^ 2 / 2) = -t ^ 2 := by push_cast; ring
      rw [hexp, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hpow' : (t ^ 2) ^ m ≤ Real.exp (t ^ 2) * (m.factorial : ℝ) :=
        (div_le_iff₀ (by positivity)).mp hpow_exp
      linarith
    have h1 : |t| ^ m * Real.exp (-t ^ 2 / 2) ≤ (m.factorial : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [hsq, Real.sqrt_nonneg (m.factorial : ℝ),
        show 0 ≤ |t| ^ m * Real.exp (-t ^ 2 / 2) by positivity]
    have hexp_ge : (1 : ℝ) ≤ (Real.exp 1) ^ m :=
      one_le_pow₀ (Real.one_le_exp zero_le_one)
    calc |t| ^ m * Real.exp (-t ^ 2 / 2)
        ≤ 1 * (m.factorial : ℝ) ^ (1 / 2 : ℝ) := by linarith
      _ ≤ (Real.exp 1) ^ m * (m.factorial : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_ge (by positivity)
  calc |t| ^ m * ‖iteratedDeriv n F (t : ℂ)‖
      ≤ |t| ^ m * (Real.exp 1 * (Real.exp 1) ^ n * (n.factorial : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hderiv_le (by positivity)
    _ = (Real.exp 1 * (Real.exp 1) ^ n * (n.factorial : ℝ) ^ (1 / 2 : ℝ)) *
          (|t| ^ m * Real.exp (-t ^ 2 / 2)) := by ring
    _ ≤ (Real.exp 1 * (Real.exp 1) ^ n * (n.factorial : ℝ) ^ (1 / 2 : ℝ)) *
          ((Real.exp 1) ^ m * (m.factorial : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmom_le (by positivity)
    _ = Real.exp 1 * (Real.exp 1) ^ (m + n) * (m.factorial : ℝ) ^ (1 / 2 : ℝ) *
          (n.factorial : ℝ) ^ (1 / 2 : ℝ) := by
        rw [pow_add]
        ring

/-- The Gaussian `x ↦ exp (-x ^ 2)` belongs to the critical Roumieu Gelfand–Shilov class
$\mathcal{S}_1^1(\mathbb{R})$. -/
theorem memRoumieu_exp_neg_sq :
    MemRoumieu 1 1 (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) :=
  memRoumieu_exp_neg_sq_half.mono (by norm_num) (by norm_num)

/-- For `1 / 2 ≤ s` and `1 / 2 ≤ σ`, the Roumieu space $\mathcal{S}_s^\sigma(\mathbb{R})$ is
nontrivial. -/
theorem nontrivial_roumieuSubmodule_of_half_le {s σ : ℝ}
    (hs : 1 / 2 ≤ s) (hσ : 1 / 2 ≤ σ) :
    Nontrivial (roumieuSubmodule s σ) := by
  refine ⟨⟨fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2), memRoumieu_exp_neg_sq_half.mono hs hσ⟩, 0, ?_⟩
  intro h
  have h0 : Complex.exp (-((0 : ℝ) : ℂ) ^ 2) = 0 := congr_fun (Subtype.ext_iff.mp h) 0
  simp at h0

/-- For `1 ≤ s` and `1 ≤ σ`, the Roumieu space $\mathcal{S}_s^\sigma(\mathbb{R})$ is nontrivial. -/
theorem nontrivial_roumieuSubmodule {s σ : ℝ} (hs : 1 ≤ s) (hσ : 1 ≤ σ) :
    Nontrivial (roumieuSubmodule s σ) :=
  nontrivial_roumieuSubmodule_of_half_le (by linarith) (by linarith)

/-- Nonzero constant functions never belong to $\mathcal{S}_s^\sigma(\mathbb{R})$: in particular,
`x ↦ 1` is not in `MemRoumieu s σ` for any `s, σ : ℝ`. -/
theorem not_memRoumieu_const_one (s σ : ℝ) :
    ¬ MemRoumieu s σ (fun _ : ℝ ↦ (1 : ℂ)) := by
  rintro ⟨_, C, _, h, _, hbound⟩
  let B : ℝ := C * h ^ (1 + 0) * ((1 : ℕ).factorial : ℝ) ^ s * ((0 : ℕ).factorial : ℝ) ^ σ
  have hB : 0 ≤ |B| + 1 := by positivity
  have hle := hbound 1 0 (|B| + 1)
  simp only [pow_one, iteratedDeriv_zero, norm_one, mul_one, abs_of_nonneg hB] at hle
  have hBlt : B ≤ |B| := le_abs_self B
  linarith

/-- Functions with only algebraic spatial decay fail stretched-exponential decay: the
Cauchy–Lorentz kernel `x ↦ 1 / (1 + x ^ 2)` does not belong to $\mathcal{S}_s^\sigma(\mathbb{R})$
for any `s > 0` and `σ : ℝ`. -/
theorem not_memRoumieu_inv_one_add_sq {s : ℝ} (hs : 0 < s) (σ : ℝ) :
    ¬ MemRoumieu s σ (fun x : ℝ ↦ (1 : ℂ) / (1 + (x : ℂ) ^ 2)) := by
  intro hf
  obtain ⟨C, hC, a, ha, hdec⟩ := hf.exists_exp_decay_spatial hs
  let K : ℕ := ⌈2 * s⌉₊
  let y : ℝ := max (a + 1) (((K + 1).factorial : ℝ) * (2 * C + 1) / a ^ K)
  have hy_gt_a : a < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy_pos : 0 < y := ha.trans hy_gt_a
  have hya_gt_one : 1 < y / a := (one_lt_div ha).mpr hy_gt_a
  let x : ℝ := (y / a) ^ s
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (div_pos hy_pos ha) s
  have hax : a * |x| ^ (1 / s) = y := by
    rw [abs_of_pos hx_pos]
    dsimp only [x]
    rw [← Real.rpow_mul (div_pos hy_pos ha).le, mul_one_div_cancel hs.ne', Real.rpow_one,
      mul_div_cancel₀ _ ha.ne']
  have hnorm_x : ‖(1 : ℂ) / (1 + (x : ℂ) ^ 2)‖ = (1 : ℝ) / (1 + x ^ 2) := by
    have hcast : (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle := hdec x
  rw [hnorm_x, neg_mul, hax, div_le_iff₀ (by positivity), Real.exp_neg, ← div_eq_mul_inv,
    div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos y), one_mul] at hle
  have hx2_le : x ^ 2 ≤ (y / a) ^ K := by
    calc x ^ 2 = ((y / a) ^ s) ^ (2 : ℝ) := (Real.rpow_two x).symm
      _ = (y / a) ^ (2 * s) := by rw [← Real.rpow_mul (by positivity), mul_comm]
      _ ≤ (y / a) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hya_gt_one.le (Nat.le_ceil (2 * s))
      _ = (y / a) ^ K := Real.rpow_natCast _ _
  have h1x2 : 1 + x ^ 2 ≤ 2 * (y / a) ^ K := by
    have hge1 : (1 : ℝ) ≤ (y / a) ^ K := one_le_pow₀ hya_gt_one.le
    linarith
  have hy_ge : ((K + 1).factorial : ℝ) * (2 * C + 1) / a ^ K ≤ y := le_max_right _ _
  have hlt_exp : C * (1 + x ^ 2) < Real.exp y := by
    have hpK : 0 < (y / a) ^ K := pow_pos (by positivity) K
    have hstep1 : C * (1 + x ^ 2) < (2 * C + 1) * (y / a) ^ K := by nlinarith
    have hstep2 : (2 * C + 1) * (y / a) ^ K ≤ y ^ (K + 1) / ((K + 1).factorial : ℝ) := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hy_ge' : ((K + 1).factorial : ℝ) * (2 * C + 1) ≤ y * a ^ K :=
        (div_le_iff₀ (pow_pos ha K)).mp hy_ge
      calc (2 * C + 1) * (y ^ K / a ^ K) * ((K + 1).factorial : ℝ)
          = (((K + 1).factorial : ℝ) * (2 * C + 1)) * (y ^ K / a ^ K) := by ring
        _ ≤ (y * a ^ K) * (y ^ K / a ^ K) :=
            mul_le_mul_of_nonneg_right hy_ge' (by positivity)
        _ = y ^ (K + 1) := by
            rw [pow_succ']
            field_simp [(pow_pos ha K).ne']
    exact hstep1.trans_le (hstep2.trans (Real.pow_div_factorial_le_exp y hy_pos.le (K + 1)))
  linarith

end PaperLib.GelfandShilov
