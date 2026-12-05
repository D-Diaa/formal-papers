/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ModulatedGroup
public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponentially Decaying Schwartz Functions on `ℝ>0`

This module defines the exponentially weighted Schwartz space `ExpDecaySchwartz I`
($\mathcal{S}_I(\mathbb{R}_{>0})$) for `I ⊆ ℝ` and establishes its locally convex Fréchet
structure, endpoint seminorm interpolation, $L^1$ exponential-weight bounds, and compact-interval
exhaustion of nonempty open convex subsets `I ⊆ ℝ`.

## Main declarations

- `HarmonicAnalysis.SchwartzBruhat.exists_exhausting_Icc`: compact-interval exhaustion of any
  nonempty open convex subset of `ℝ`.
- `HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz`: $\mathcal{S}_I(\mathbb{R}_{>0})$ with
  `weightSchwartz`, `weightSchwartzCLM`, `ExpDecaySchwartz.seminorm`,
  `ExpDecaySchwartz.seminorm_le_endpoints`, `ExpDecaySchwartz.withSeminorms`,
  `ExpDecaySchwartz.isFrechetSpace`, `ExpDecaySchwartz.integrable_exp_mul`,
  `ExpDecaySchwartz.integral_norm_exp_mul_le`, and
  `ExpDecaySchwartz.tendsto_integral_norm_exp_mul_zero`.

## Source correspondence

- Standard Fréchet theory for exponentially weighted Schwartz functions
  $\mathcal{S}_I(\mathbb{R}_{>0})$ in logarithmic coordinates $t = e^u$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal Real SchwartzMap Uniformity

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Open-interval exhaustion and auxiliary bounds -/

private lemma exists_Icc_sub_of_isOpen {I : Set ℝ} (hI : IsOpen I) {a : ℝ} (ha : a ∈ I) :
    ∃ R : ℝ, 0 < R ∧ Set.Icc (a - R) (a + R) ⊆ I := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI a ha
  refine ⟨r / 2, half_pos hr, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]

private lemma sInf_lt_of_open_mem {I : Set ℝ} (hI : IsOpen I) (hB : BddBelow I) {x : ℝ}
    (hx : x ∈ I) : sInf I < x := by
  obtain ⟨R, hR, hsub⟩ := exists_Icc_sub_of_isOpen hI hx
  exact (csInf_le hB (hsub ⟨le_rfl, by linarith⟩)).trans_lt (by linarith)

private lemma exists_lower_exhaustion {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ a : ℕ → ℝ, (∀ m, a m ≤ x₀) ∧ (∀ m, a m ∈ I) ∧ Antitone a ∧ ∀ u ∈ I, ∃ m, a m ≤ u := by
  classical
  let a (m : ℕ) : ℝ :=
    if BddBelow I then sInf I + (x₀ - sInf I) / ((m : ℝ) + 2) else x₀ - (m : ℝ)
  have ha_le (m : ℕ) : a m ≤ x₀ := by
    dsimp only [a]; split_ifs with hB
    · linarith [div_le_self (sub_pos.mpr (sInf_lt_of_open_mem hI_open hB hx₀)).le
        (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ m + 2)]
    · linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨a, ha_le, fun m ↦ ?_, fun m n hmn ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp only [a]; split_ifs with hB
    · have hpos := sub_pos.mpr (sInf_lt_of_open_mem hI_open hB hx₀)
      obtain ⟨y, hyI, hy⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩
        (show sInf I < sInf I + (x₀ - sInf I) / ((m : ℝ) + 2) by
          linarith [div_pos hpos (by positivity : (0 : ℝ) < (m : ℝ) + 2)])
      have hle : sInf I + (x₀ - sInf I) / ((m : ℝ) + 2) ≤ x₀ := by
        simpa only [a, hB, ↓reduceIte] using ha_le m
      exact hI_conv.ordConnected.out hyI hx₀ ⟨hy.le, hle⟩
    · obtain ⟨y, hyI, hy⟩ := not_bddBelow_iff.mp hB (x₀ - (m : ℝ))
      exact hI_conv.ordConnected.out hyI hx₀ ⟨hy.le, by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
  · dsimp only [a]; split_ifs with hB
    · have hpos := sub_pos.mpr (sInf_lt_of_open_mem hI_open hB hx₀)
      have hc : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
      linarith [div_le_div_of_nonneg_left hpos.le (by positivity : (0 : ℝ) < (m : ℝ) + 2) hc]
    · have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith
  · dsimp only [a]; split_ifs with hB
    · have hsu := sub_pos.mpr (sInf_lt_of_open_mem hI_open hB hu)
      obtain ⟨m, hm⟩ := exists_nat_gt ((x₀ - sInf I) / (u - sInf I))
      refine ⟨m, ?_⟩
      have h1 : (x₀ - sInf I) / ((m : ℝ) + 2) < u - sInf I := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hsu).mp hm]
      linarith
    · obtain ⟨m, hm⟩ := exists_nat_ge (x₀ - u); exact ⟨m, by linarith⟩

/-- Every nonempty open convex subset `I ⊆ ℝ` admits a nested sequence of compact intervals
`[a m, b m] ⊆ I` that exhausts all compact subsets of `I`. -/
theorem exists_exhausting_Icc {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) :
    ∃ a b : ℕ → ℝ, (∀ m, a m ≤ b m) ∧ (∀ m, Set.Icc (a m) (b m) ⊆ I) ∧
      Antitone a ∧ Monotone b ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ I → ∃ m, K ⊆ Set.Icc (a m) (b m) := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  obtain ⟨a, ha_le, ha_mem, ha_anti, ha_exh⟩ := exists_lower_exhaustion hI_open hI_conv hx₀
  obtain ⟨b', hb'_le, hb'_mem, hb'_anti, hb'_exh⟩ :=
    exists_lower_exhaustion hI_open.neg hI_conv.neg (Set.neg_mem_neg.mpr hx₀)
  let b (m : ℕ) : ℝ := -b' m
  have hb_mono : Monotone b := fun m n hmn ↦ neg_le_neg (hb'_anti hmn)
  refine ⟨a, b, fun m ↦ (ha_le m).trans (by dsimp only [b]; linarith [hb'_le m]),
    fun m ↦ hI_conv.ordConnected.out (ha_mem m) (by simpa [b] using hb'_mem m),
    ha_anti, hb_mono, ?_⟩
  intro K hK hKI
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨u, huK, hu_min⟩ := hK.exists_isMinOn hKne continuousOn_id
  obtain ⟨v, hvK, hv_max⟩ := hK.exists_isMaxOn hKne continuousOn_id
  obtain ⟨m₁, hm₁⟩ := ha_exh u (hKI huK)
  obtain ⟨m₂, hm₂⟩ := hb'_exh (-v) (Set.neg_mem_neg.mpr (hKI hvK))
  have hv_le : v ≤ b m₂ := by dsimp only [b]; linarith
  exact ⟨max m₁ m₂, fun x hxK ↦
    ⟨(ha_anti (le_max_left m₁ m₂)).trans (hm₁.trans (hu_min hxK)),
      ((hv_max hxK).trans hv_le).trans (hb_mono (le_max_right m₁ m₂))⟩⟩

/-- Pointwise $L^1$ bound for derivatives of a complex Schwartz function on `ℝ`. -/
theorem integral_norm_iteratedDeriv_le (g : 𝓢(ℝ, ℂ)) (j : ℕ) :
    ∫ u : ℝ, ‖iteratedDeriv j (g : ℝ → ℂ) u‖ ≤
      Real.pi * (SchwartzMap.seminorm ℂ 0 j g + SchwartzMap.seminorm ℂ 2 j g) := by
  have hpt (u : ℝ) : ‖iteratedDeriv j (g : ℝ → ℂ) u‖ ≤
      (SchwartzMap.seminorm ℂ 0 j g + SchwartzMap.seminorm ℂ 2 j g) * (1 + u ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)]
    have h0 := g.le_seminorm ℂ 0 j u; have h2 := g.le_seminorm ℂ 2 j u
    rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h0
    rw [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h2; linarith
  have hcont : Continuous (fun u : ℝ ↦ ‖iteratedDeriv j (g : ℝ → ℂ) u‖) :=
    ((g.smooth ⊤).continuous_iteratedDeriv j (by exact_mod_cast le_top)).norm
  have hint : Integrable (fun u : ℝ ↦ ‖iteratedDeriv j (g : ℝ → ℂ) u‖) :=
    (integrable_inv_one_add_sq.const_mul _).mono' hcont.aestronglyMeasurable
      (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u)
  exact (integral_mono hint (integrable_inv_one_add_sq.const_mul _) hpt).trans_eq
    (by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm])

theorem log_expPosReal (u : ℝ) : Real.log ((expPosReal u : ℝ≥0) : ℝ) = u := by
  rw [expPosReal_coe, Real.log_exp]

@[simp]
theorem expPosReal_log (t : ℝ≥0ˣ) : expPosReal (Real.log ((t : ℝ≥0) : ℝ)) = t := by
  ext
  simpa only [expPosReal_coe] using Real.exp_log (NNReal.coe_pos.mpr (Units.ne_zero t |>.bot_lt))

/-! ### Exponentially decaying Schwartz space `ExpDecaySchwartz I` -/

/-- The space $\mathcal{S}_I(\mathbb{R}_{>0})$ of smooth functions `f : ℝ≥0ˣ → ℂ` such that
`u ↦ exp(a * u) * f (expPosReal u)` is a Schwartz function on `ℝ` for every `a ∈ I`. -/
structure ExpDecaySchwartz (I : Set ℝ) where
  /-- The underlying function on `ℝ≥0ˣ`. -/
  toFun : ℝ≥0ˣ → ℂ
  /-- Smoothness in the logarithmic coordinate `u ↦ toFun (expPosReal u)`. -/
  smooth' : ContDiff ℝ ∞ (fun u : ℝ ↦ toFun (expPosReal u))
  /-- Exponentially weighted Schwartz decay for every exponent `a ∈ I`. -/
  decay' : ∀ a ∈ I, ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ,
    ‖u‖ ^ k * ‖iteratedDeriv n (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * toFun (expPosReal v)) u‖ ≤ C

namespace ExpDecaySchwartz

variable {I : Set ℝ}

/-- Coercion from `ExpDecaySchwartz I` to functions `ℝ≥0ˣ → ℂ`. -/
instance instFunLike : FunLike (ExpDecaySchwartz I) ℝ≥0ˣ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : ℝ≥0ˣ → ℂ) (hs) (hd) :
    ((⟨f, hs, hd⟩ : ExpDecaySchwartz I) : ℝ≥0ˣ → ℂ) = f := rfl

@[ext] theorem ext {f g : ExpDecaySchwartz I} (h : ∀ t, f t = g t) : f = g := DFunLike.ext f g h

private lemma contDiff_ofReal_exp_mul (a : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ ↦ (Real.exp (a * v) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma contDiff_weighted (f : ExpDecaySchwartz I) (a : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * f (expPosReal v)) :=
  (contDiff_ofReal_exp_mul a).mul f.smooth'

/-- Zero element of `ExpDecaySchwartz I`. -/
instance instZero : Zero (ExpDecaySchwartz I) :=
  ⟨⟨0, contDiff_const, fun _ _ _ _ ↦ ⟨0, fun _ ↦ by simp⟩⟩⟩

/-- Pointwise addition on `ExpDecaySchwartz I`. -/
instance instAdd : Add (ExpDecaySchwartz I) where
  add f g :=
    { toFun := fun t ↦ f t + g t
      smooth' := f.smooth'.add g.smooth'
      decay' := fun a ha k n ↦ by
        obtain ⟨C₁, hC₁⟩ := f.decay' a ha k n; obtain ⟨C₂, hC₂⟩ := g.decay' a ha k n
        refine ⟨C₁ + C₂, fun u ↦ ?_⟩
        have heq : (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * (f (expPosReal v) + g (expPosReal v))) =
            (fun v ↦ (Real.exp (a * v) : ℂ) * f (expPosReal v)) +
            (fun v ↦ (Real.exp (a * v) : ℂ) * g (expPosReal v)) := by ext v; simp [mul_add]
        have hcd (h : ExpDecaySchwartz I) :
            ContDiffAt ℝ n (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * h (expPosReal v)) u :=
          ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
            (contDiff_const.mul contDiff_id))).mul h.smooth').contDiffAt.of_le (by simp)
        rw [heq, iteratedDeriv_add (hcd f) (hcd g)]
        calc ‖u‖ ^ k * ‖iteratedDeriv n (fun v ↦ (Real.exp (a * v) : ℂ) * f (expPosReal v)) u +
                iteratedDeriv n (fun v ↦ (Real.exp (a * v) : ℂ) * g (expPosReal v)) u‖
            ≤ ‖u‖ ^ k * (‖iteratedDeriv n (fun v ↦ (Real.exp (a * v) : ℂ) * f (expPosReal v)) u‖ +
                ‖iteratedDeriv n (fun v ↦ (Real.exp (a * v) : ℂ) * g (expPosReal v)) u‖) := by
              gcongr; exact norm_add_le _ _
          _ ≤ C₁ + C₂ := by rw [mul_add]; exact add_le_add (hC₁ u) (hC₂ u) }

/-- Pointwise negation on `ExpDecaySchwartz I`. -/
instance instNeg : Neg (ExpDecaySchwartz I) where
  neg f :=
    { toFun := fun t ↦ -f t
      smooth' := f.smooth'.neg
      decay' := fun a ha k n ↦ by
        obtain ⟨C, hC⟩ := f.decay' a ha k n; refine ⟨C, fun u ↦ ?_⟩
        rw [show (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * -f (expPosReal v)) =
          -(fun v ↦ (Real.exp (a * v) : ℂ) * f (expPosReal v)) by ext v; simp,
          iteratedDeriv_neg, norm_neg]; exact hC u }

/-- Complex scalar multiplication on `ExpDecaySchwartz I`. -/
instance instSMulComplex : SMul ℂ (ExpDecaySchwartz I) where
  smul c f :=
    { toFun := fun t ↦ c * f t
      smooth' := contDiff_const.mul f.smooth'
      decay' := fun a ha k n ↦ by
        obtain ⟨C, hC⟩ := f.decay' a ha k n; refine ⟨‖c‖ * C, fun u ↦ ?_⟩
        rw [show (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * (c * f (expPosReal v))) =
          fun v ↦ c * ((Real.exp (a * v) : ℂ) * f (expPosReal v)) by ext v; ring,
          iteratedDeriv_const_mul_field, norm_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hC u) (norm_nonneg c) }

/-- Real scalar multiplication on `ExpDecaySchwartz I`, induced from `ℂ`. -/
instance instSMulReal : SMul ℝ (ExpDecaySchwartz I) := ⟨fun r f ↦ (r : ℂ) • f⟩

/-- Additive commutative group structure on `ExpDecaySchwartz I`. -/
instance instAddCommGroup : AddCommGroup (ExpDecaySchwartz I) where
  add_assoc f g h := ext fun t ↦ add_assoc (f t) (g t) (h t)
  zero_add f := ext fun t ↦ zero_add (f t)
  add_zero f := ext fun t ↦ add_zero (f t)
  add_comm f g := ext fun t ↦ add_comm (f t) (g t)
  neg_add_cancel f := ext fun t ↦ neg_add_cancel (f t)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem zero_apply (t : ℝ≥0ˣ) : (0 : ExpDecaySchwartz I) t = 0 := rfl

@[simp] theorem add_apply (f g : ExpDecaySchwartz I) (t : ℝ≥0ˣ) : (f + g) t = f t + g t := rfl

@[simp] theorem neg_apply (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) : (-f) t = -f t := rfl

@[simp] theorem sub_apply (f g : ExpDecaySchwartz I) (t : ℝ≥0ˣ) : (f - g) t = f t - g t := by
  rw [sub_eq_add_neg]; exact (sub_eq_add_neg (f t) (g t)).symm

@[simp] theorem smul_apply (c : ℂ) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) : (c • f) t = c * f t := rfl

@[simp] theorem real_smul_apply (r : ℝ) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    (r • f) t = (r : ℂ) * f t := rfl

/-- `ℂ`-vector space structure on `ExpDecaySchwartz I`. -/
instance instModuleComplex : Module ℂ (ExpDecaySchwartz I) where
  one_smul f := ext fun t ↦ one_mul (f t)
  mul_smul c₁ c₂ f := ext fun t ↦ mul_assoc c₁ c₂ (f t)
  smul_zero c := ext fun _ ↦ mul_zero c
  smul_add c f g := ext fun t ↦ mul_add c (f t) (g t)
  add_smul c₁ c₂ f := ext fun t ↦ add_mul c₁ c₂ (f t)
  zero_smul f := ext fun t ↦ zero_mul (f t)

/-- `ℝ`-vector space structure on `ExpDecaySchwartz I`. -/
instance instModuleReal : Module ℝ (ExpDecaySchwartz I) where
  one_smul f := ext fun t ↦ by simp
  mul_smul r₁ r₂ f := ext fun t ↦ by simp [mul_assoc]
  smul_zero r := ext fun _ ↦ by simp
  smul_add r f g := ext fun t ↦ by simp
  add_smul r₁ r₂ f := ext fun t ↦ by simp [add_mul]
  zero_smul f := ext fun t ↦ by simp

/-- Compatibility of real and complex scalar multiplication on `ExpDecaySchwartz I`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (ExpDecaySchwartz I) where
  smul_assoc r c f := ext fun t ↦ by simp [Complex.real_smul, mul_assoc]

/-- The exponential-weight linear map `ExpDecaySchwartz I →ₗ[ℂ] 𝓢(ℝ, ℂ)` sending `f` to
`u ↦ exp(a * u) * f (expPosReal u)`. -/
noncomputable def weightSchwartz (a : I) : ExpDecaySchwartz I →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun f :=
    { toFun := fun u ↦ (Real.exp (a.1 * u) : ℂ) * f (expPosReal u)
      smooth' := (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
        (contDiff_const.mul contDiff_id))).mul f.smooth'
      decay' := fun k n ↦ by
        obtain ⟨C, hC⟩ := f.decay' a.1 a.2 k n
        exact ⟨C, fun u ↦ by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC u⟩ }
  map_add' f g := by
    ext u
    change (Real.exp (a.1 * u) : ℂ) * (f (expPosReal u) + g (expPosReal u)) =
      (Real.exp (a.1 * u) : ℂ) * f (expPosReal u) +
        (Real.exp (a.1 * u) : ℂ) * g (expPosReal u)
    ring
  map_smul' c f := by
    ext u
    change (Real.exp (a.1 * u) : ℂ) * (c * f (expPosReal u)) =
      c * ((Real.exp (a.1 * u) : ℂ) * f (expPosReal u))
    ring

@[simp] theorem weightSchwartz_apply (a : I) (f : ExpDecaySchwartz I) (u : ℝ) :
    weightSchwartz a f u = (Real.exp (a.1 * u) : ℂ) * f (expPosReal u) := rfl

/-- The `(a, k, n)`-seminorm on `ExpDecaySchwartz I`, pulled back from `𝓢(ℝ, ℂ)`. -/
noncomputable def seminorm (a : I) (k n : ℕ) : Seminorm ℂ (ExpDecaySchwartz I) :=
  (SchwartzMap.seminorm ℂ k n).comp (weightSchwartz a)

/-- The defining family of seminorms on `ExpDecaySchwartz I`, indexed by `I × ℕ × ℕ`. -/
noncomputable def seminormFamily (I : Set ℝ) :
    SeminormFamily ℂ (ExpDecaySchwartz I) (I × ℕ × ℕ) := fun p ↦ seminorm p.1 p.2.1 p.2.2

/-- Pointwise domination by `ExpDecaySchwartz.seminorm`. -/
theorem le_seminorm (a : I) (k n : ℕ) (f : ExpDecaySchwartz I) (u : ℝ) :
    ‖u‖ ^ k *
      ‖iteratedDeriv n (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ) * f (expPosReal v)) u‖ ≤
      seminorm a k n f := by
  have h := (weightSchwartz a f).le_seminorm ℂ k n u
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h; exact h

/-- Upper-bound characterization of `ExpDecaySchwartz.seminorm`. -/
theorem seminorm_le_bound (a : I) (k n : ℕ) (f : ExpDecaySchwartz I) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : ℝ,
      ‖u‖ ^ k *
        ‖iteratedDeriv n (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ) * f (expPosReal v)) u‖ ≤ B) :
    seminorm a k n f ≤ B :=
  SchwartzMap.seminorm_le_bound ℂ k n (weightSchwartz a f) hB fun u ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact h u

private lemma iteratedDeriv_ofReal_exp_mul (r : ℝ) (n : ℕ) :
    iteratedDeriv n (fun v : ℝ ↦ (Real.exp (r * v) : ℂ)) =
      fun v : ℝ ↦ (r : ℂ) ^ n * (Real.exp (r * v) : ℂ) := by
  induction n with
  | zero => ext v; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext v
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (r * x)) (Real.exp (r * v) * r) v := by
      simpa using ((hasDerivAt_id v).const_mul r).exp
    rw [(h1.ofReal_comp.const_mul ((r : ℂ) ^ n)).deriv]; push_cast; ring

/-- Explicit endpoint seminorm inequality on `[a₁, a₂] ⊆ I`. -/
theorem seminorm_le_endpoints_explicit {a₁ a₂ a : I}
    (h₁ : a₁.1 ≤ a.1) (h₂ : a.1 ≤ a₂.1) (k n : ℕ) (f : ExpDecaySchwartz I) :
    seminorm a k n f ≤
      (1 + (a₂.1 - a₁.1)) ^ n *
        ((Finset.range (n + 1)).sup (fun j ↦ seminorm a₁ k j + seminorm a₂ k j)) f := by
  set S := (Finset.range (n + 1)).sup (fun j ↦ seminorm a₁ k j + seminorm a₂ k j)
  have hdiff : 0 ≤ a₂.1 - a₁.1 := by linarith
  refine seminorm_le_bound a k n f (mul_nonneg (by positivity) (apply_nonneg S f)) fun u ↦ ?_
  have hstep (b : I) (hprod : (a.1 - b.1) * u ≤ 0) (hab : |a.1 - b.1| ≤ a₂.1 - a₁.1)
      (hleS : ∀ j ∈ Finset.range (n + 1), seminorm b k j f ≤ S f) :
      ‖u‖ ^ k *
        ‖iteratedDeriv n (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ) * f (expPosReal v)) u‖ ≤
        (1 + (a₂.1 - a₁.1)) ^ n * S f := by
    have heq : (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ) * f (expPosReal v)) =
        (fun v : ℝ ↦ (Real.exp ((a.1 - b.1) * v) : ℂ)) *
        (fun v : ℝ ↦ (Real.exp (b.1 * v) : ℂ) * f (expPosReal v)) := by
      ext v; have hre : a.1 * v = (a.1 - b.1) * v + b.1 * v := by ring
      simp only [Pi.mul_apply, hre, Real.exp_add, Complex.ofReal_mul, mul_assoc]
    rw [heq, iteratedDeriv_mul
      ((contDiff_ofReal_exp_mul (a.1 - b.1)).contDiffAt.of_le (by simp))
      ((f.contDiff_weighted b.1).contDiffAt.of_le (by simp))]
    have hexp_le : Real.exp ((a.1 - b.1) * u) ≤ 1 := Real.exp_le_one_iff.mpr hprod
    calc ‖u‖ ^ k * ‖∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
            iteratedDeriv i (fun v : ℝ ↦ (Real.exp ((a.1 - b.1) * v) : ℂ)) u *
            iteratedDeriv (n - i) (fun v ↦ (Real.exp (b.1 * v) : ℂ) * f (expPosReal v)) u‖
        ≤ ‖u‖ ^ k * ∑ i ∈ Finset.range (n + 1), ‖(n.choose i : ℂ) *
            iteratedDeriv i (fun v : ℝ ↦ (Real.exp ((a.1 - b.1) * v) : ℂ)) u *
            iteratedDeriv (n - i) (fun v ↦ (Real.exp (b.1 * v) : ℂ) * f (expPosReal v)) u‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (|a.1 - b.1| ^ i * Real.exp ((a.1 - b.1) * u)) *
            (‖u‖ ^ k *
              ‖iteratedDeriv (n - i) (fun v ↦ (Real.exp (b.1 * v) : ℂ) * f (expPosReal v)) u‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedDeriv_ofReal_exp_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
            norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs]; ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((a₂.1 - a₁.1) ^ i * 1) * S f := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hni : n - i ∈ Finset.range (n + 1) := by rw [Finset.mem_range] at hi ⊢; omega
          have h1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hab i) hexp_le
            (Real.exp_nonneg _) (pow_nonneg hdiff i)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
            ((le_seminorm b k (n - i) f u).trans (hleS (n - i) hni)) (by positivity) (by positivity)
      _ = (∑ i ∈ Finset.range (n + 1), (a₂.1 - a₁.1) ^ i * (1 : ℝ) ^ (n - i) *
            (n.choose i : ℝ)) * S f := by
          rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 + (a₂.1 - a₁.1)) ^ n * S f := by rw [← add_pow, add_comm]
  rcases le_total u 0 with hu | hu
  · exact hstep a₁ (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu)
      (by rw [abs_of_nonneg (by linarith)]; linarith) fun j hj ↦
      (le_add_of_nonneg_right (apply_nonneg (seminorm a₂ k j) f)).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := fun r ↦ seminorm a₁ k r + seminorm a₂ k r) hj) f)
  · exact hstep a₂ (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu)
      (by rw [abs_of_nonpos (by linarith)]; linarith) fun j hj ↦
      (le_add_of_nonneg_left (apply_nonneg (seminorm a₁ k j) f)).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := fun r ↦ seminorm a₁ k r + seminorm a₂ k r) hj) f)

/-- Endpoint interpolation for `ExpDecaySchwartz.seminorm`: any seminorm at an intermediate
exponent `a ∈ [a₁, a₂]` is uniformly controlled by the endpoint seminorms at `a₁` and `a₂`. -/
theorem seminorm_le_endpoints {a₁ a₂ a : I} (ha : a₁.1 ≤ a.1 ∧ a.1 ≤ a₂.1) (k n : ℕ) :
    ∃ C : ℝ≥0, ∀ f : ExpDecaySchwartz I,
      seminorm a k n f ≤
        C * ((Finset.range (n + 1)).sup (fun j ↦ seminorm a₁ k j + seminorm a₂ k j)) f :=
  ⟨⟨(1 + (a₂.1 - a₁.1)) ^ n, pow_nonneg (by linarith) n⟩,
    fun f ↦ seminorm_le_endpoints_explicit ha.1 ha.2 k n f⟩

/-- Uniform structure on `ExpDecaySchwartz I` induced by `seminormFamily I`. -/
noncomputable instance instUniformSpace : UniformSpace (ExpDecaySchwartz I) :=
  (seminormFamily I).addGroupFilterBasis.uniformSpace

/-- `ExpDecaySchwartz I` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (ExpDecaySchwartz I) :=
  (seminormFamily I).addGroupFilterBasis.isUniformAddGroup

/-- `ExpDecaySchwartz I` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ExpDecaySchwartz I) :=
  (seminormFamily I).addGroupFilterBasis.isTopologicalAddGroup

/-- The topology on `ExpDecaySchwartz I` is generated by `seminormFamily I`. -/
theorem withSeminorms (I : Set ℝ) : WithSeminorms (seminormFamily I) := ⟨rfl⟩

/-- Complex scalar multiplication is continuous on `ExpDecaySchwartz I`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (ExpDecaySchwartz I) :=
  (seminormFamily I).moduleFilterBasis.continuousSMul

/-- Real scalar multiplication is continuous on `ExpDecaySchwartz I`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ExpDecaySchwartz I) :=
  IsScalarTower.continuousSMul ℂ

/-- `ExpDecaySchwartz I` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ExpDecaySchwartz I) :=
  (withSeminorms I).toLocallyConvexSpace

open scoped ComplexOrder in
/-- `ExpDecaySchwartz I` is locally convex over `ℂ`. -/
instance instLocallyConvexSpaceComplex : LocallyConvexSpace ℂ (ExpDecaySchwartz I) :=
  LocallyConvexSpace.of_real

/-- The exponential-weight continuous linear map `ExpDecaySchwartz I →L[ℂ] 𝓢(ℝ, ℂ)`. -/
noncomputable def weightSchwartzCLM (a : I) : ExpDecaySchwartz I →L[ℂ] 𝓢(ℝ, ℂ) where
  toLinearMap := weightSchwartz a
  cont := WithSeminorms.continuous_of_isBounded (withSeminorms I)
    (schwartz_withSeminorms ℂ ℝ ℂ) (weightSchwartz a) fun p ↦
      ⟨{(a, p.1, p.2)}, 1, by simp only [Finset.sup_singleton, one_smul]; rfl⟩

@[simp] theorem weightSchwartzCLM_apply (a : I) (f : ExpDecaySchwartz I) :
    weightSchwartzCLM a f = weightSchwartz a f := rfl

/-- When `I` is nonempty, `ExpDecaySchwartz I` is Hausdorff (`T2Space`). -/
instance instT2Space [hI : Nonempty I] : T2Space (ExpDecaySchwartz I) := by
  have _ : T1Space (ExpDecaySchwartz I) :=
    (withSeminorms I).T1_of_separating fun f hf ↦ by
      have hex : ∃ t : ℝ≥0ˣ, f t ≠ 0 := by by_contra h; push Not at h; exact hf (ext h)
      obtain ⟨t, ht⟩ := hex; obtain ⟨a⟩ := hI
      refine ⟨(a, 0, 0), fun hzero ↦ ht ?_⟩
      have hle := le_seminorm a 0 0 f (Real.log ((t : ℝ≥0) : ℝ))
      change seminorm a 0 0 f = 0 at hzero
      rw [hzero, pow_zero, one_mul, iteratedDeriv_zero, expPosReal_log, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)] at hle
      have hmul := le_antisymm hle (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      exact norm_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Real.exp_ne_zero _))
  infer_instance

/-- When `I` is nonempty, `ExpDecaySchwartz I` is a complete uniform space. -/
instance instCompleteSpace [hI : Nonempty I] : CompleteSpace (ExpDecaySchwartz I) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have : l.NeBot := hl.1
  choose φ hφ using fun a : I ↦
    CompleteSpace.complete (hl.map (weightSchwartzCLM a).uniformContinuous)
  obtain ⟨a₀⟩ := hI
  let g (t : ℝ≥0ˣ) : ℂ :=
    (Real.exp (-a₀.1 * Real.log ((t : ℝ≥0) : ℝ)) : ℂ) * φ a₀ (Real.log ((t : ℝ≥0) : ℝ))
  have hg_smooth : ContDiff ℝ ∞ (fun u : ℝ ↦ g (expPosReal u)) := by
    rw [show (fun u : ℝ ↦ g (expPosReal u)) = fun u ↦ (Real.exp (-a₀.1 * u) : ℂ) * φ a₀ u by
      ext u; simp [g]]
    exact (contDiff_ofReal_exp_mul (-a₀.1)).mul ((φ a₀).smooth ⊤)
  have heval_cont (u : ℝ) : Continuous (fun ψ : 𝓢(ℝ, ℂ) ↦ ψ u) := by
    let ev : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun ψ ↦ ψ u, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
      (norm_withSeminorms ℂ ℂ) ev fun _ ↦
        ⟨{(0, 0)}, 1, fun ψ ↦ by simpa [ev] using ψ.le_seminorm ℂ 0 0 u⟩
  have hg_eq (a : I) (u : ℝ) : (Real.exp (a.1 * u) : ℂ) * g (expPosReal u) = φ a u := by
    have ht (b : I) : Tendsto (fun f : ExpDecaySchwartz I ↦
        (Real.exp (b.1 * u) : ℂ) * f (expPosReal u)) l (𝓝 (φ b u)) :=
      ((heval_cont u).tendsto (φ b)).comp (hφ b)
    have ht_f : Tendsto (fun f : ExpDecaySchwartz I ↦ f (expPosReal u)) l
        (𝓝 (g (expPosReal u))) := by
      refine ((ht a₀).const_mul (Real.exp (-a₀.1 * u) : ℂ)).congr' (.of_forall fun f ↦ ?_) |>.trans
        (by simp [g])
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show -a₀.1 * u + a₀.1 * u = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
    exact tendsto_nhds_unique (ht_f.const_mul (Real.exp (a.1 * u) : ℂ)) (ht a)
  let f₀ : ExpDecaySchwartz I :=
    { toFun := g, smooth' := hg_smooth
      decay' := fun a ha k n ↦ by
        obtain ⟨C, hC⟩ := (φ ⟨a, ha⟩).decay' k n
        refine ⟨C, fun u ↦ ?_⟩
        rw [show (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * g (expPosReal v)) = ⇑(φ ⟨a, ha⟩) from
          funext fun v ↦ hg_eq ⟨a, ha⟩ v, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hC u }
  refine ⟨f₀, ?_⟩
  change Tendsto id l (𝓝 f₀)
  rw [(withSeminorms I).tendsto_nhds id f₀]
  intro ⟨a, k, n⟩ ε hε
  have hf₀_a : weightSchwartz a f₀ = φ a := by ext u; exact hg_eq a u
  filter_upwards [((schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds (weightSchwartzCLM a) (φ a)).mp
    (hφ a) (k, n) ε hε] with f hf
  change SchwartzMap.seminorm ℂ k n (weightSchwartz a (f - f₀)) < ε
  rw [map_sub, hf₀_a]; exact hf

/-- For every nonempty open convex `I ⊆ ℝ`, `ExpDecaySchwartz I` is a complex Fréchet space. -/
theorem isFrechetSpace (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    IsFrechetSpace ℂ (ExpDecaySchwartz I) := by
  have : Nonempty I := hI_ne.to_subtype
  obtain ⟨a, b, hab_le, hab_sub, _, _, hexh⟩ := exists_exhausting_Icc hI_open hI_conv hI_ne
  let aI (m : ℕ) : I := ⟨a m, hab_sub m ⟨le_rfl, hab_le m⟩⟩
  let bI (m : ℕ) : I := ⟨b m, hab_sub m ⟨hab_le m, le_rfl⟩⟩
  let q : SeminormFamily ℂ (ExpDecaySchwartz I) (ℕ × ℕ × ℕ × Bool) :=
    fun p ↦ if p.2.2.2 then seminorm (bI p.1) p.2.1 p.2.2.1 else seminorm (aI p.1) p.2.1 p.2.2.1
  refine IsFrechetSpace.of_withSeminorms ((withSeminorms I).congr (q := q) ?_ ?_)
  · rintro ⟨m, k, n, flag⟩; cases flag
    · exact ⟨{(aI m, k, n)}, 1, by simp [q, seminormFamily]⟩
    · exact ⟨{(bI m, k, n)}, 1, by simp [q, seminormFamily]⟩
  · rintro ⟨x, k, n⟩
    obtain ⟨m, hm⟩ := hexh {x.1} isCompact_singleton (singleton_subset_iff.mpr x.2)
    obtain ⟨C, hC⟩ :=
      seminorm_le_endpoints (a₁ := aI m) (a₂ := bI m) (a := x) (hm (mem_singleton x.1)) k n
    let s : Finset (ℕ × ℕ × ℕ × Bool) :=
      (Finset.range (n + 1)).biUnion fun j ↦ {(m, k, j, false), (m, k, j, true)}
    refine ⟨s, 2 * C, fun f ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_apply, _root_.smul_apply, NNReal.smul_def,
      smul_eq_mul, NNReal.coe_mul, NNReal.coe_ofNat, seminormFamily]
    have hsup_le : (Finset.range (n + 1)).sup
        (fun j ↦ seminorm (aI m) k j + seminorm (bI m) k j) ≤ (2 : ℝ≥0) • s.sup q := by
      refine Finset.sup_le fun j hj g ↦ ?_
      have h1 : seminorm (aI m) k j g ≤ (s.sup q) g := by
        have hm₁ : (m, k, j, false) ∈ s := Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
        simpa [q] using Seminorm.le_def.mp (Finset.le_sup (f := q) hm₁) g
      have h2 : seminorm (bI m) k j g ≤ (s.sup q) g := by
        have hm₂ : (m, k, j, true) ∈ s := Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
        simpa [q] using Seminorm.le_def.mp (Finset.le_sup (f := q) hm₂) g
      change seminorm (aI m) k j g + seminorm (bI m) k j g ≤ 2 * (s.sup q) g; linarith
    calc seminorm x k n f
        ≤ C * ((Finset.range (n + 1)).sup
            (fun j ↦ seminorm (aI m) k j + seminorm (bI m) k j)) f := hC f
      _ ≤ C * (2 * (s.sup q) f) := by gcongr; simpa [NNReal.smul_def] using hsup_le f
      _ = 2 * C * (s.sup q) f := by ring

/-- For every `a ∈ I`, `u ↦ exp(a * u) * f (expPosReal u)` is integrable on `ℝ`. -/
theorem integrable_exp_mul (f : ExpDecaySchwartz I) {a : ℝ} (ha : a ∈ I) :
    Integrable (fun u : ℝ ↦ (Real.exp (a * u) : ℂ) * f (expPosReal u)) :=
  (weightSchwartz ⟨a, ha⟩ f).integrable

/-- Explicit $L^1$ bound for `u ↦ exp(a * u) * ‖f (expPosReal u)‖` in terms of the `(0, 0)` and
`(2, 0)` seminorms at `a`. -/
theorem integral_norm_exp_mul_le (f : ExpDecaySchwartz I) (a : I) :
    ∫ u : ℝ, Real.exp (a.1 * u) * ‖f (expPosReal u)‖ ≤
      Real.pi * (seminorm a 0 0 f + seminorm a 2 0 f) := by
  have heq : (fun u : ℝ ↦ Real.exp (a.1 * u) * ‖f (expPosReal u)‖) =
      fun u ↦ ‖iteratedDeriv 0 (weightSchwartz a f : ℝ → ℂ) u‖ := by
    ext u
    rw [iteratedDeriv_zero, weightSchwartz_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [heq]; exact integral_norm_iteratedDeriv_le (weightSchwartz a f) 0

/-- A sequence tending to `0` in `ExpDecaySchwartz I` satisfies `L¹`-norm convergence to `0`
against every exponential weight `exp(a * u)` with `a ∈ I`. -/
theorem tendsto_integral_norm_exp_mul_zero {fn : ℕ → ExpDecaySchwartz I}
    (hfn : Tendsto fn atTop (𝓝 0)) (a : I) :
    Tendsto (fun n ↦ ∫ u : ℝ, Real.exp (a.1 * u) * ‖fn n (expPosReal u)‖) atTop (𝓝 0) := by
  have ht (k : ℕ) : Tendsto (fun n ↦ seminorm a k 0 (fn n)) atTop (𝓝 0) := by
    simpa only [seminormFamily, map_zero, Function.comp_def] using
      (((withSeminorms I).continuous_seminorm (a, k, 0)).tendsto 0).comp hfn
  exact squeeze_zero
    (fun n ↦ integral_nonneg fun u ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun n ↦ (fn n).integral_norm_exp_mul_le a)
    (by simpa only [add_zero, mul_zero] using ((ht 0).add (ht 2)).const_mul Real.pi)

end ExpDecaySchwartz

end HarmonicAnalysis.SchwartzBruhat
