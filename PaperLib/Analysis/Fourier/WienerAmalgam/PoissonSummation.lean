module

public import PaperLib.Analysis.Fourier.WienerAmalgam.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Periodization and Pointwise Poisson Summation on Wiener Amalgam Spaces

This module develops the $p$-periodization operator `WienerAmalgam.periodize` ($p > 0$) on the
unweighted continuous Wiener amalgam space $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$, together with
Gröchenig's pointwise Poisson summation formula, the dual frequency-shifted quadrature identity,
and pointwise conjugate Fourier inversion on $W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$.

## Main declarations

* `WienerAmalgam.periodize`: the $p$-periodization $\mathcal{P}_p f(x) = \sum_{l \in \mathbb{Z}}
  f(x + p l)$, with `periodize_def` and algebraic preservation lemmas (`periodize_zero_fun`,
  `periodize_zero`, `periodize_neg`, `periodize_neg_fun`, `periodize_const_smul`,
  `periodize_const_smul_fun`, `periodize_conj`, `periodize_add`).
* `WienerAmalgam.MemWienerAmalgam₁.comp_mul_left`: nonzero spatial dilation invariance of
  $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$.
* `WienerAmalgam.summable_periodize`, `WienerAmalgam.summable_norm_periodize`,
  `WienerAmalgam.summable_periodize_sub_self`, `WienerAmalgam.periodize_sub_apply`,
  `WienerAmalgam.sub_periodize_apply`, `WienerAmalgam.tsum_norm_periodize_le`,
  `WienerAmalgam.norm_periodize_le`, `WienerAmalgam.summable_compact_sup_periodize`,
  `WienerAmalgam.continuous_periodize`, `WienerAmalgam.periodic_periodize`,
  `WienerAmalgam.periodize_add_zsmul`, `WienerAmalgam.periodize_add_mul_intCast`: convergence,
  uniform global $\ell^1$, compact-supremum, and global supremum bounds, continuity, and
  $p$-periodicity of $\mathcal{P}_p f$.
* `WienerAmalgam.tsum_add_intCast_eq_tsum_fourier`,
  `WienerAmalgam.summable_fourier_div_mul_exp`,
  `WienerAmalgam.periodize_eq_inv_mul_tsum_fourier`,
  `WienerAmalgam.mul_tsum_sample_exp_eq_periodize_fourier`,
  `WienerAmalgam.fourierInv_fourier_eq_self`,
  `WienerAmalgam.fourier_conj_fourier_eq_conj`: pointwise Poisson summation at arbitrary period
  $p > 0$, dual frequency-shifted quadrature identity, pointwise Fourier inversion, and conjugate
  Fourier inversion on $W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$.
* `WienerAmalgam.periodize_gaussian_zero`: concrete Gaussian verification witness for unit-period
  Poisson summation at $0$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped FourierTransform Real Topology

namespace WienerAmalgam

/-! ### 1. The $p$-Periodization Operator and Algebraic Identities (`def:wa-poisson-periodize`) -/

section PeriodizeDef

variable {E : Type*} [NormedAddCommGroup E]

/-- The $p$-periodization operator $(\mathcal{P}_p f)(x) = \sum_{l \in \mathbb{Z}} f(x + p l)$
for `f : ℝ → E` and period `p : ℝ`. -/
def periodize (p : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∑' l : ℤ, f (x + p * (l : ℝ))

/-- Definitional unfolding of `periodize`. -/
theorem periodize_def (p : ℝ) (f : ℝ → E) (x : ℝ) :
    periodize p f x = ∑' l : ℤ, f (x + p * (l : ℝ)) := by rfl

@[simp, grind =] theorem periodize_zero_fun (p : ℝ) (x : ℝ) :
    periodize p (fun _ : ℝ ↦ (0 : E)) x = 0 := by
  simp [periodize_def]

@[simp] theorem periodize_zero (p : ℝ) (x : ℝ) :
    periodize p (0 : ℝ → E) x = 0 :=
  periodize_zero_fun p x

@[simp, grind =] theorem periodize_neg (p : ℝ) (f : ℝ → E) (x : ℝ) :
    periodize p (-f) x = -periodize p f x := by
  simp only [periodize_def, Pi.neg_apply, tsum_neg]

@[simp] theorem periodize_neg_fun (p : ℝ) (f : ℝ → E) (x : ℝ) :
    periodize p (fun y : ℝ ↦ -f y) x = -periodize p f x :=
  periodize_neg p f x

@[simp, grind =] theorem periodize_const_smul {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (p : ℝ) (c : 𝕜) (f : ℝ → E) (x : ℝ) :
    periodize p (c • f) x = c • periodize p f x := by
  simp only [periodize_def, Pi.smul_apply, tsum_const_smul'']

@[simp] theorem periodize_const_smul_fun {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (p : ℝ) (c : 𝕜) (f : ℝ → E) (x : ℝ) :
    periodize p (fun y : ℝ ↦ c • f y) x = c • periodize p f x :=
  periodize_const_smul p c f x

@[simp] theorem periodize_conj (p : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    periodize p (fun y : ℝ ↦ (starRingEnd ℂ) (f y)) x =
      (starRingEnd ℂ) (periodize p f x) := by
  simp only [periodize_def, Complex.conj_tsum]

end PeriodizeDef

/-! ### 2. Dilation Invariance and Convergence of Periodization (`prop:wa-poisson-conv`) -/

section DilationAndConvergence

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma card_mul_left_mem_Ico {c : ℝ} (hc : c ≠ 0) (k : ℤ) (s : Finset ℤ)
    (hs : ∀ l ∈ s, (k : ℝ) ≤ c * (l : ℝ) ∧ c * (l : ℝ) < (k : ℝ) + 1) :
    s.card ≤ ⌈|c|⁻¹⌉₊ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let l₀ : ℤ := s.min' hne
  let l₁ : ℤ := s.max' hne
  have hl₀ : l₀ ∈ s := s.min'_mem hne
  have hl₁ : l₁ ∈ s := s.max'_mem hne
  have hsub : s ⊆ Finset.Icc l₀ l₁ := fun l hl ↦
    Finset.mem_Icc.mpr ⟨s.min'_le l hl, s.le_max' l hl⟩
  have hcard_le : s.card ≤ (l₁ - l₀).toNat + 1 := by
    have htoNat : (l₁ + 1 - l₀).toNat = (l₁ - l₀).toNat + 1 := by
      have : l₀ ≤ l₁ := s.min'_le l₁ hl₁; omega
    exact (Finset.card_le_card hsub).trans_eq ((Int.card_Icc l₀ l₁).trans htoNat)
  have hdiff_lt_one : |c| * (((l₁ - l₀).toNat : ℕ) : ℝ) < 1 := by
    have hz : (((l₁ - l₀).toNat : ℕ) : ℤ) = l₁ - l₀ :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (s.min'_le l₁ hl₁))
    have hcast : (((l₁ - l₀).toNat : ℕ) : ℝ) = (l₁ : ℝ) - (l₀ : ℝ) := by exact_mod_cast hz
    have hnonneg : 0 ≤ (l₁ : ℝ) - (l₀ : ℝ) := by
      exact_mod_cast sub_nonneg.mpr (s.min'_le l₁ hl₁)
    rw [hcast, ← abs_of_nonneg hnonneg, ← abs_mul, mul_sub]
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hle : (l₀ : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast s.min'_le l₁ hl₁
      have hnonpos : c * (l₁ : ℝ) - c * (l₀ : ℝ) ≤ 0 := by nlinarith
      rw [abs_of_nonpos hnonpos]
      linarith [(hs l₁ hl₁).1, (hs l₀ hl₀).2]
    · have hle : (l₀ : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast s.min'_le l₁ hl₁
      have hnonneg' : 0 ≤ c * (l₁ : ℝ) - c * (l₀ : ℝ) := by nlinarith
      rw [abs_of_nonneg hnonneg']
      linarith [(hs l₀ hl₀).1, (hs l₁ hl₁).2]
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hk_lt_inv : (((l₁ - l₀).toNat : ℕ) : ℝ) < |c|⁻¹ := by
    simpa only [one_div] using (lt_div_iff₀' hc_pos).mpr hdiff_lt_one
  exact hcard_le.trans (Nat.succ_le_of_lt
    (Nat.cast_lt.mp (hk_lt_inv.trans_le (Nat.le_ceil |c|⁻¹))))

/-- Nonzero dilation invariance: if $f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and $c \neq 0$,
then $x \mapsto f(c x)$ also belongs to $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.comp_mul_left {c : ℝ} (hc : c ≠ 0) {f : ℝ → E}
    (hf : MemWienerAmalgam₁ f) : MemWienerAmalgam₁ (fun x : ℝ ↦ f (c * x)) := by
  classical
  have hcont : Continuous (fun x : ℝ ↦ f (c * x)) :=
    hf.1.comp (continuous_const.mul continuous_id)
  refine ⟨hcont, ?_⟩
  let N : ℕ := Nat.ceil |c| + 1
  have hN_gt : |c| < (N : ℝ) := by
    have hceil : |c| ≤ (Nat.ceil |c| : ℝ) := Nat.le_ceil |c|
    push_cast [N]; linarith
  have hfloor_bound : ∀ (l : ℤ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ⌊c * (x + (l : ℝ))⌋ ∈ Finset.Icc (⌊c * (l : ℝ)⌋ - (N : ℤ)) (⌊c * (l : ℝ)⌋ + (N : ℤ)) := by
    intro l x hx
    have hdiff : |c * (x + (l : ℝ)) - c * (l : ℝ)| ≤ |c| := by
      have hrew : c * (x + (l : ℝ)) - c * (l : ℝ) = c * x := by ring
      rw [hrew, abs_mul, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right (abs_nonneg c) hx.2
    have hlow : ((⌊c * (l : ℝ)⌋ - (N : ℤ) : ℤ) : ℝ) ≤ c * (x + (l : ℝ)) := by
      have hfl := Int.floor_le (c * (l : ℝ))
      have hdl := (abs_le.mp hdiff).1
      push_cast; linarith
    have hhigh : c * (x + (l : ℝ)) < ((⌊c * (l : ℝ)⌋ + (N : ℤ) + 1 : ℤ) : ℝ) := by
      have hfl := Int.lt_floor_add_one (c * (l : ℝ))
      have hdh := (abs_le.mp hdiff).2
      push_cast; linarith
    exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hlow, Int.lt_add_one_iff.mp (Int.floor_lt.mpr hhigh)⟩
  have hlocal_le : ∀ l : ℤ, localSup (fun x : ℝ ↦ f (c * x)) l ≤
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), localSup f (⌊c * (l : ℝ)⌋ + r) := by
    intro l
    refine (localSup_le_iff hcont).mpr fun x hx ↦ ?_
    have hmem := hfloor_bound l x hx
    have hr_mem : ⌊c * (x + (l : ℝ))⌋ - ⌊c * (l : ℝ)⌋ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc] at hmem ⊢; omega
    have hidx : ⌊c * (l : ℝ)⌋ + (⌊c * (x + (l : ℝ))⌋ - ⌊c * (l : ℝ)⌋) = ⌊c * (x + (l : ℝ))⌋ :=
      add_sub_cancel _ _
    calc
      ‖f (c * (x + (l : ℝ)))‖
          ≤ localSup f ⌊c * (x + (l : ℝ))⌋ := norm_le_localSup_floor hf.1 _
      _ = localSup f (⌊c * (l : ℝ)⌋ + (⌊c * (x + (l : ℝ))⌋ - ⌊c * (l : ℝ)⌋)) := by rw [hidx]
      _ ≤ ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), localSup f (⌊c * (l : ℝ)⌋ + r) :=
          Finset.single_le_sum (fun r _ ↦ localSup_nonneg f _) hr_mem
  have hfin_le : ∀ u : Finset ℤ,
      (∑ l ∈ u, localSup (fun x : ℝ ↦ f (c * x)) l) ≤
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) * (⌈|c|⁻¹⌉₊ : ℝ) *
          wienerAmalgamOneNorm f := by
    intro u
    calc
      (∑ l ∈ u, localSup (fun x : ℝ ↦ f (c * x)) l)
          ≤ ∑ l ∈ u, ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              localSup f (⌊c * (l : ℝ)⌋ + r) := Finset.sum_le_sum fun l _ ↦ hlocal_le l
      _ = ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ l ∈ u,
              localSup f (⌊c * (l : ℝ)⌋ + r) := Finset.sum_comm
      _ ≤ ∑ _ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (⌈|c|⁻¹⌉₊ : ℝ) * wienerAmalgamOneNorm f := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            let φ : ℤ → ℤ := fun l ↦ ⌊c * (l : ℝ)⌋ + r
            rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := u.image φ)
              (fun l hl ↦ Finset.mem_image_of_mem φ hl)]
            calc
              (∑ k ∈ u.image φ, ∑ l ∈ u with φ l = k, localSup f (⌊c * (l : ℝ)⌋ + r))
                  ≤ ∑ k ∈ u.image φ, (⌈|c|⁻¹⌉₊ : ℝ) * localSup f k := by
                    refine Finset.sum_le_sum fun k _ ↦ ?_
                    let fiber := {l ∈ u | φ l = k}
                    have hcard : fiber.card ≤ ⌈|c|⁻¹⌉₊ := by
                      refine card_mul_left_mem_Ico hc (k - r) fiber fun l hl ↦ ?_
                      have hl_eq : ⌊c * (l : ℝ)⌋ = k - r := by
                        have := (Finset.mem_filter.mp hl).2
                        dsimp [φ] at this; omega
                      simpa [Int.cast_sub] using Int.floor_eq_iff.mp hl_eq
                    calc
                      (∑ l ∈ fiber, localSup f (⌊c * (l : ℝ)⌋ + r))
                          = ∑ _ ∈ fiber, localSup f k := Finset.sum_congr rfl fun l hl ↦ by
                              have := (Finset.mem_filter.mp hl).2
                              dsimp [φ] at this; rw [this]
                      _ = (fiber.card : ℝ) * localSup f k := by simp
                      _ ≤ (⌈|c|⁻¹⌉₊ : ℝ) * localSup f k :=
                            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (localSup_nonneg f k)
              _ = (⌈|c|⁻¹⌉₊ : ℝ) * ∑ k ∈ u.image φ, localSup f k := (Finset.mul_sum _ _ _).symm
              _ ≤ (⌈|c|⁻¹⌉₊ : ℝ) * wienerAmalgamOneNorm f := by
                    rw [wienerAmalgamOneNorm_def]
                    exact mul_le_mul_of_nonneg_left
                      (hf.2.sum_le_tsum (u.image φ) (fun k _ ↦ localSup_nonneg f k))
                      (Nat.cast_nonneg _)
      _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) * ((⌈|c|⁻¹⌉₊ : ℝ) *
            wienerAmalgamOneNorm f) := by simp
      _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) * (⌈|c|⁻¹⌉₊ : ℝ) *
            wienerAmalgamOneNorm f := by ring
  exact summable_of_sum_le (localSup_nonneg _) hfin_le

end DilationAndConvergence

section PeriodizeConvergence

variable {E : Type*} [NormedAddCommGroup E]

/-- Norm summability of the $p$-periodization series for
$f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and $p > 0$. -/
theorem summable_norm_periodize {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p)
    (x : ℝ) : Summable (fun l : ℤ ↦ ‖f (x + p * (l : ℝ))‖) :=
  summable_norm_add_mul_intCast hf hp x

/-- Uniform global $\ell^1$ bound $\sum_{l \in \mathbb{Z}} \lVert f(x + p l) \rVert \le
\lceil p^{-1} \rceil \lVert f \rVert_{W(\mathcal{C}, \ell^1)}$ for $p > 0$ and all
$x \in \mathbb{R}$. -/
theorem tsum_norm_periodize_le {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p)
    (x : ℝ) :
    (∑' l : ℤ, ‖f (x + p * (l : ℝ))‖) ≤ (⌈p⁻¹⌉₊ : ℝ) * wienerAmalgamOneNorm f :=
  tsum_norm_add_mul_intCast_le hf hp x

/-- Global supremum bound $\lVert (\mathcal{P}_p f)(x) \rVert \le
\lceil p^{-1} \rceil \lVert f \rVert_{W(\mathcal{C}, \ell^1)}$ for
$f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and $p > 0$. -/
theorem norm_periodize_le {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p)
    (x : ℝ) :
    ‖periodize p f x‖ ≤ (⌈p⁻¹⌉₊ : ℝ) * wienerAmalgamOneNorm f := by
  rw [periodize_def]
  exact (norm_tsum_le_tsum_norm (summable_norm_periodize hf hp x)).trans
    (tsum_norm_periodize_le hf hp x)

private lemma summable_compact_sup_periodize_one {g : C(ℝ, E)} (hg : MemWienerAmalgam₁ g)
    (K : Compacts ℝ) :
    Summable (fun l : ℤ ↦ ‖(g.comp (ContinuousMap.addRight (l : ℝ))).restrict K‖) := by
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc, zero_add, zero_sub] at hr
  let m₀ : ℤ := ⌊-r⌋
  let m₁ : ℤ := ⌈r⌉
  have hbound : ∀ l : ℤ,
      ‖(g.comp (ContinuousMap.addRight (l : ℝ))).restrict K‖ ≤
        ∑ j ∈ Finset.Icc m₀ m₁, localSup g (l + j) := by
    intro l
    rw [ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ ↦ localSup_nonneg g _)]
    rintro ⟨x, hx⟩
    have hxIcc := hr hx
    have hm₀ : m₀ ≤ ⌊x⌋ := Int.floor_mono hxIcc.1
    have hm₁ : ⌊x⌋ ≤ m₁ := Int.floor_le_iff.mpr (lt_of_le_of_lt hxIcc.2
      (by have hceil : r ≤ (⌈r⌉ : ℝ) := Int.le_ceil r; linarith))
    have hj_mem : ⌊x⌋ ∈ Finset.Icc m₀ m₁ := Finset.mem_Icc.mpr ⟨hm₀, hm₁⟩
    have hpt : ‖((g.comp (ContinuousMap.addRight (l : ℝ))).restrict K) ⟨x, hx⟩‖ =
        ‖g (x + (l : ℝ))‖ := rfl
    have hbd : ‖g (x + (l : ℝ))‖ ≤ localSup g (l + ⌊x⌋) := by
      have hfl : ⌊x + (l : ℝ)⌋ = l + ⌊x⌋ := by
        rw [Int.floor_add_intCast, add_comm]
      simpa only [hfl] using norm_le_localSup_floor hg.1 (x + (l : ℝ))
    exact hpt.symm ▸ hbd.trans (Finset.single_le_sum (fun j _ ↦ localSup_nonneg g (l + j)) hj_mem)
  have hsum_rhs : Summable (fun l : ℤ ↦ ∑ j ∈ Finset.Icc m₀ m₁, localSup g (l + j)) :=
    summable_sum fun j _ ↦ (Equiv.addRight j).summable_iff.mpr hg.2
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_rhs

/-- Uniform compact-set Weierstrass majorant bound for $p$-periodization of
$f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ ($p > 0$). -/
theorem summable_compact_sup_periodize {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ}
    (hp : 0 < p) (K : Compacts ℝ) :
    Summable (fun l : ℤ ↦ ‖((ContinuousMap.mk f hf.1).comp
      (ContinuousMap.addRight (p * (l : ℝ)))).restrict K‖) := by
  let g : C(ℝ, E) := ⟨fun u : ℝ ↦ f (p * u), hf.1.comp (continuous_const.mul continuous_id)⟩
  have hg : MemWienerAmalgam₁ g := hf.comp_mul_left hp.ne'
  let M : Compacts ℝ := K.map (fun x : ℝ ↦ x / p) (continuous_id.div_const p)
  have hsum := summable_compact_sup_periodize_one hg M
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hsum
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  rintro ⟨x, hx⟩
  have hxM : x / p ∈ (M : Set ℝ) := ⟨x, hx, rfl⟩
  have hle := ContinuousMap.norm_coe_le_norm
    ((g.comp (ContinuousMap.addRight (l : ℝ))).restrict M) ⟨x / p, hxM⟩
  refine le_trans (le_of_eq ?_) hle
  simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight,
    ContinuousMap.coe_mk, g]
  rw [mul_add, mul_div_cancel₀ _ hp.ne']

section CompleteTarget

variable [CompleteSpace E]

/-- Summability of the $p$-periodization series in complete target $E$ for
$f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and $p > 0$. -/
theorem summable_periodize {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p)
    (x : ℝ) : Summable (fun l : ℤ ↦ f (x + p * (l : ℝ))) :=
  (summable_norm_periodize hf hp x).of_norm

/-- Summability of the punctured $p$-periodization series over
$l \in \mathbb{Z} \setminus \{0\}$. -/
theorem summable_periodize_sub_self {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p)
    (x : ℝ) : Summable (fun l : {l : ℤ // l ≠ 0} ↦ f (x + p * (l.1 : ℝ))) :=
  (summable_periodize hf hp x).subtype _

/-- Punctured periodization decomposition
$(\mathcal{P}_p f)(x) - f(x) = \sum_{l \neq 0} f(x + p l)$. -/
theorem periodize_sub_apply {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p)
    (x : ℝ) :
    periodize p f x - f x = ∑' l : {l : ℤ // l ≠ 0}, f (x + p * (l.1 : ℝ)) := by
  have hsum := summable_periodize hf hp x
  have hsplit : periodize p f x = f x + ∑' l : {l : ℤ // l ≠ 0}, f (x + p * (l.1 : ℝ)) := by
    rw [periodize_def]
    have hcomp := (Summable.sum_add_tsum_compl (s := ({0} : Finset ℤ)) hsum).symm
    have hcompl_eq : (∑' l : ↑(({0} : Finset ℤ) : Set ℤ)ᶜ, f (x + p * (l.1 : ℝ))) =
        ∑' l : {l : ℤ // l ≠ 0}, f (x + p * (l.1 : ℝ)) := by
      let e : ↑(({0} : Finset ℤ) : Set ℤ)ᶜ ≃ {l : ℤ // l ≠ 0} :=
        ⟨fun l ↦ ⟨l.1, by simpa using l.2⟩, fun l ↦ ⟨l.1, by simp [l.2]⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact e.tsum_eq (fun l : {l : ℤ // l ≠ 0} ↦ f (x + p * (l.1 : ℝ)))
    simpa [Finset.sum_singleton, Int.cast_zero, mul_zero, add_zero, hcompl_eq] using hcomp
  rw [hsplit, add_sub_cancel_left]

/-- Signed quadrature-tail identity
$f(x) - (\mathcal{P}_p f)(x) = -\sum_{l \neq 0} f(x + p l)$. -/
theorem sub_periodize_apply {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p)
    (x : ℝ) :
    f x - periodize p f x = -∑' l : {l : ℤ // l ≠ 0}, f (x + p * (l.1 : ℝ)) := by
  rw [← neg_sub, periodize_sub_apply hf hp x]

/-- Additivity of $p$-periodization on $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem periodize_add {f g : ℝ → E} (hf : MemWienerAmalgam₁ f) (hg : MemWienerAmalgam₁ g)
    {p : ℝ} (hp : 0 < p) (x : ℝ) :
    periodize p (f + g) x = periodize p f x + periodize p g x := by
  simp only [periodize_def, Pi.add_apply]
  exact (summable_periodize hf hp x).tsum_add (summable_periodize hg hp x)

/-- Continuity of the $p$-periodization $\mathcal{P}_p f$ for
$f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and $p > 0$. -/
theorem continuous_periodize {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p) :
    Continuous (periodize p f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let K : Compacts ℝ := ⟨Metric.closedBall x₀ 1, isCompact_closedBall x₀ 1⟩
  let fC : C(ℝ, E) := ⟨f, hf.1⟩
  let u : ℤ → ℝ := fun l ↦ ‖(fC.comp (ContinuousMap.addRight (p * (l : ℝ)))).restrict K‖
  have hu : Summable u := summable_compact_sup_periodize hf hp K
  have hcontOn :
      ContinuousOn (fun x : ℝ ↦ ∑' l : ℤ, f (x + p * (l : ℝ))) (Metric.closedBall x₀ 1) :=
    continuousOn_tsum (fun l ↦ (hf.1.comp (continuous_id.add continuous_const)).continuousOn) hu
      fun l x hx ↦ by
        simpa only [u, ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
          ContinuousMap.coe_addRight, ContinuousMap.coe_mk, fC] using
          ContinuousMap.norm_coe_le_norm
            ((fC.comp (ContinuousMap.addRight (p * (l : ℝ)))).restrict K) ⟨x, hx⟩
  exact (hcontOn.continuousAt (Metric.closedBall_mem_nhds x₀ zero_lt_one)).congr
    (Eventually.of_forall fun x ↦ (periodize_def p f x).symm)

/-- Periodicity: $\mathcal{P}_p f$ is $p$-periodic for every
$f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and $p > 0$. -/
theorem periodic_periodize {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p) :
    Function.Periodic (periodize p f) p := by
  intro x
  have hsum : HasSum (fun l : ℤ ↦ f (x + p * (l : ℝ))) (periodize p f x) :=
    (summable_periodize hf hp x).hasSum
  have hshift : HasSum (fun l : ℤ ↦ f (x + p + p * (l : ℝ))) (periodize p f x) := by
    have hrew : (fun l : ℤ ↦ f (x + p + p * (l : ℝ))) =
        fun l : ℤ ↦ f (x + p * ((l + 1 : ℤ) : ℝ)) := by
      ext l; congr 1; push_cast; ring
    rw [hrew]
    exact (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr hsum
  exact hshift.tsum_eq

/-- Integer-multiple period shift invariance $(\mathcal{P}_p f)(x + m \cdot p) =
(\mathcal{P}_p f)(x)$ for $f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and $p > 0$. -/
theorem periodize_add_zsmul {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p)
    (x : ℝ) (m : ℤ) : periodize p f (x + m • p) = periodize p f x :=
  (periodic_periodize hf hp).zsmul m x

/-- Real-cast integer-multiple period shift invariance
$(\mathcal{P}_p f)(x + p m) = (\mathcal{P}_p f)(x)$ for
$f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and $p > 0$. -/
theorem periodize_add_mul_intCast {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {p : ℝ} (hp : 0 < p)
    (x : ℝ) (m : ℤ) : periodize p f (x + p * (m : ℝ)) = periodize p f x := by
  simpa only [zsmul_eq_mul, mul_comm p (m : ℝ)] using periodize_add_zsmul hf hp x m

end CompleteTarget

end PeriodizeConvergence

/-! ### 3. Pointwise Poisson Summation and Conjugate Inversion (`thm:wa-poisson-summation`) -/

section PoissonSummation

/-- Unit-period pointwise Poisson summation on $W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$:
if $f, \widehat{f} \in W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$, then
$\sum_{l \in \mathbb{Z}} f(x + l) = \sum_{k \in \mathbb{Z}} \widehat{f}(k) e^{2\pi i k x}$
for every $x \in \mathbb{R}$. -/
theorem tsum_add_intCast_eq_tsum_fourier {f : ℝ → ℂ} (hf : MemWienerAmalgam₁ f)
    (hFf : MemWienerAmalgam₁ (𝓕 f)) (x : ℝ) :
    (∑' l : ℤ, f (x + (l : ℝ))) =
      ∑' k : ℤ, 𝓕 f (k : ℝ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
  let fC : C(ℝ, ℂ) := ⟨f, hf.1⟩
  have h_norm : ∀ K : Compacts ℝ, Summable fun n : ℤ ↦
      ‖(fC.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ := fun K ↦
    (summable_compact_sup_periodize hf zero_lt_one K).congr fun n ↦ by
      simp only [one_mul, fC]
  have h_sum : Summable (fun n : ℤ ↦ 𝓕 (fC : ℝ → ℂ) (n : ℝ)) := by
    change Summable (fun n : ℤ ↦ 𝓕 f (n : ℝ))
    exact Summable.of_norm (by simpa only [one_mul] using summable_norm_sample hFf zero_lt_one)
  have hP := Real.tsum_eq_tsum_fourier h_norm h_sum x
  refine hP.trans (tsum_congr fun k ↦ ?_)
  rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  rfl

/-- Absolute summability of the spectral Poisson series
$k \mapsto \widehat{f}(k / p) e^{2\pi i k x / p}$ for
$\widehat{f} \in W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$ and $p > 0$. -/
theorem summable_fourier_div_mul_exp {f : ℝ → ℂ} (hFf : MemWienerAmalgam₁ (𝓕 f))
    {p : ℝ} (hp : 0 < p) (x : ℝ) :
    Summable (fun k : ℤ ↦
      𝓕 f ((k : ℝ) / p) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (p : ℂ)) * (x : ℂ))) := by
  refine Summable.of_norm ?_
  have hnorm_eq : (fun k : ℤ ↦ ‖𝓕 f ((k : ℝ) / p) *
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (p : ℂ)) * (x : ℂ))‖) =
      fun k : ℤ ↦ ‖𝓕 f (p⁻¹ * (k : ℝ))‖ := by
    ext k
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (p : ℂ)) * (x : ℂ))‖ =
        1 := by
      have harg : (2 * Real.pi * Complex.I * ((k : ℂ) / (p : ℂ)) * (x : ℂ)) =
          (((2 * Real.pi * ((k : ℝ) / p) * x : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp_norm, mul_one, div_eq_inv_mul]
  rw [hnorm_eq]
  exact summable_norm_sample hFf (inv_pos.mpr hp)

/-- Gröchenig's pointwise Poisson summation formula at arbitrary period $p > 0$:
for $f, \widehat{f} \in W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$,
$(\mathcal{P}_p f)(x) = p^{-1} \sum_{k \in \mathbb{Z}} \widehat{f}(k / p) e^{2\pi i (k / p) x}$
for every $x \in \mathbb{R}$. -/
theorem periodize_eq_inv_mul_tsum_fourier {f : ℝ → ℂ} (hf : MemWienerAmalgam₁ f)
    (hFf : MemWienerAmalgam₁ (𝓕 f)) {p : ℝ} (hp : 0 < p) (x : ℝ) :
    periodize p f x = ((p : ℂ)⁻¹) * ∑' k : ℤ,
      𝓕 f ((k : ℝ) / p) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (p : ℂ)) * (x : ℂ)) := by
  let g : ℝ → ℂ := fun u ↦ f (p * u)
  have hg : MemWienerAmalgam₁ g := hf.comp_mul_left hp.ne'
  have hFg_eq : 𝓕 g = fun ξ : ℝ ↦ ((p : ℂ)⁻¹) * 𝓕 f (p⁻¹ * ξ) := by
    ext ξ
    have hcov := TauCeti.fourier_comp_smul f p ξ
    simpa [g, smul_eq_mul, abs_of_pos hp] using hcov
  have hFf_dil : MemWienerAmalgam₁ (fun ξ : ℝ ↦ 𝓕 f (p⁻¹ * ξ)) :=
    hFf.comp_mul_left (inv_ne_zero hp.ne')
  have hFg : MemWienerAmalgam₁ (𝓕 g) := by
    rw [hFg_eq]
    exact hFf_dil.const_smul ((p : ℂ)⁻¹)
  have hunit := tsum_add_intCast_eq_tsum_fourier hg hFg (x / p)
  have hlhs : periodize p f x = ∑' l : ℤ, g (x / p + (l : ℝ)) := by
    rw [periodize_def]
    refine tsum_congr fun l ↦ ?_
    dsimp [g]; rw [mul_add, mul_div_cancel₀ _ hp.ne']
  have hrhs : (∑' k : ℤ, 𝓕 g (k : ℝ) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((x / p : ℝ) : ℂ))) =
      ((p : ℂ)⁻¹) * ∑' k : ℤ, 𝓕 f ((k : ℝ) / p) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (p : ℂ)) * (x : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hFg_eq]
    simp only [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [mul_assoc ((p : ℂ)⁻¹)]
    refine congrArg ((p : ℂ)⁻¹ * ·) (congrArg (𝓕 f (p⁻¹ * (k : ℝ)) * ·) ?_)
    congr 1
    ring
  rw [hlhs, hunit, hrhs]

/-- Dual frequency-shifted quadrature identity: for $f, \widehat{f} \in
W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$, $h > 0$, and $\xi \in \mathbb{R}$,
$h \sum_{j \in \mathbb{Z}} f(h j) e^{-2\pi i \xi h j} = (\mathcal{P}_{h^{-1}} \widehat{f})(\xi)$. -/
theorem mul_tsum_sample_exp_eq_periodize_fourier {f : ℝ → ℂ} (hf : MemWienerAmalgam₁ f)
    (hFf : MemWienerAmalgam₁ (𝓕 f)) {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    (h : ℂ) * (∑' j : ℤ,
        f (h * (j : ℝ)) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (j : ℂ))) =
      periodize h⁻¹ (𝓕 f) ξ := by
  let g : ℝ → ℂ := fun y ↦ f y * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))
  have hg_cont : Continuous g :=
    hf.1.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg_norm : ∀ y : ℝ, ‖g y‖ ≤ ‖f y‖ := fun y ↦ by
    have harg : (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) =
        (((-2 * Real.pi * ξ * y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    dsimp [g]
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hg : MemWienerAmalgam₁ g := hf.mono_norm hg_cont hg_norm
  have hFg_eq : 𝓕 g = fun η : ℝ ↦ 𝓕 f (ξ + η) := by
    ext η
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, g]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have heq : Complex.exp (((-2 * Real.pi * y * η : ℝ) : ℂ) * Complex.I) *
        (f y * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) =
        Complex.exp (((-2 * Real.pi * y * (ξ + η) : ℝ) : ℂ) * Complex.I) * f y := by
      rw [mul_left_comm, ← Complex.exp_add, mul_comm _ (f y)]
      congr 2
      push_cast; ring
    exact heq
  have hFg : MemWienerAmalgam₁ (𝓕 g) := by
    rw [hFg_eq]
    exact hFf.comp_add_left ξ
  have hpois := periodize_eq_inv_mul_tsum_fourier hg hFg hh 0
  have hlhs : periodize h g 0 = ∑' j : ℤ,
      f (h * (j : ℝ)) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (j : ℂ)) := by
    rw [periodize_def]
    refine tsum_congr fun j ↦ ?_
    simp only [zero_add, g, Complex.ofReal_mul, Complex.ofReal_intCast]
    refine congrArg (f (h * (j : ℝ)) * ·) (congrArg Complex.exp ?_)
    ring
  have hrhs : (∑' k : ℤ, 𝓕 g ((k : ℝ) / h) *
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (h : ℂ)) * ((0 : ℝ) : ℂ))) =
      periodize h⁻¹ (𝓕 f) ξ := by
    rw [periodize_def]
    refine tsum_congr fun k ↦ ?_
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hFg_eq, div_eq_inv_mul]
  rw [← hlhs, hpois, hrhs, ← mul_assoc, mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr hh.ne'), one_mul]

/-- Pointwise Fourier inversion on $W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$:
if $f, \widehat{f} \in W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$, then
$(\mathcal{F}^{-1} \mathcal{F} f)(x) = f(x)$ for every $x \in \mathbb{R}$. -/
theorem fourierInv_fourier_eq_self {f : ℝ → ℂ} (hf : MemWienerAmalgam₁ f)
    (hFf : MemWienerAmalgam₁ (𝓕 f)) (x : ℝ) :
    𝓕⁻ (𝓕 f) x = f x :=
  congrFun (hf.1.fourierInv_fourier_eq (integrable hf) (integrable hFf)) x

/-- Pointwise conjugate Fourier inversion on $W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$:
if $f, \widehat{f} \in W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$, then
$\mathcal{F}(\overline{\mathcal{F} f})(x) = \overline{f(x)}$ for every $x \in \mathbb{R}$. -/
theorem fourier_conj_fourier_eq_conj {f : ℝ → ℂ} (hf : MemWienerAmalgam₁ f)
    (hFf : MemWienerAmalgam₁ (𝓕 f)) (x : ℝ) :
    𝓕 (fun ξ : ℝ ↦ (starRingEnd ℂ) (𝓕 f ξ)) x = (starRingEnd ℂ) (f x) := by
  have hinv := fourierInv_fourier_eq_self hf hFf x
  have hconj := congrArg (starRingEnd ℂ) hinv
  rw [Real.fourierInv_eq', ← integral_conj] at hconj
  rw [Real.fourier_real_eq_integral_exp_smul, ← hconj]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr 1
  congr 1
  simp only [Complex.conj_ofReal, Complex.conj_I, RCLike.inner_apply, conj_trivial]
  push_cast; ring

end PoissonSummation

/-! ### 4. Concrete Gaussian Verification Witness (`cor:wa-poisson-gaussian`) -/

section Witness

/-- Concrete Gaussian verification witness for unit-period Poisson summation at $0$:
for $g(x) = e^{-\pi x^2}$, both $g$ and $\widehat{g}$ belong to
$W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$, and
$(\mathcal{P}_1 g)(0) = \sum_{k \in \mathbb{Z}} \widehat{g}(k)$. -/
theorem periodize_gaussian_zero :
    periodize 1 (fun x : ℝ ↦ Complex.exp (-Real.pi * (x : ℂ) ^ 2)) 0 =
      ∑' k : ℤ, 𝓕 (fun x : ℝ ↦ Complex.exp (-Real.pi * (x : ℂ) ^ 2)) (k : ℝ) := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-Real.pi * (x : ℂ) ^ 2)
  have hg : MemWienerAmalgam₁ g := memWienerAmalgam₁_gaussian
  have hFg_eq : 𝓕 g = g := by
    have h := fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
    simpa [g] using h
  have hFg : MemWienerAmalgam₁ (𝓕 g) := by
    rw [hFg_eq]
    exact hg
  have hpois := periodize_eq_inv_mul_tsum_fourier hg hFg zero_lt_one 0
  simpa [g] using hpois

end Witness

end WienerAmalgam

end
