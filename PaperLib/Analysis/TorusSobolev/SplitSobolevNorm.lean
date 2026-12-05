module

public import PaperLib.Analysis.TorusSobolev.Fractional
public import PaperLib.Analysis.TorusSobolev.FractionalEmbedding
public import PaperLib.Analysis.TorusSobolev.SplitBracketConv

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial

/-!
# Split Sobolev Norms, Frequency Cutoffs, Symmetries, and Interpolation

Defines the equivalent split Sobolev norm `FracSobolev.splitNorm` on product tori
`UnitAddTorus (ι₁ ⊕ ι₂)`, exact constant-1 low/high-frequency truncation projectors
(`splitTrunc`, `splitTruncPerp`), right-coordinate translation and negation isometries
(`translateRightCLM`, `negInvolutionCLM`), Fourier symmetry predicates (`IsRealSym`,
`IsEvenSym`, `IsOddSym`), and the split Sobolev interpolation inequality.

## Main declarations

* `UnitAddTorus.FracSobolev.splitNorm`, `UnitAddTorus.FracSobolev.splitNorm_le_mul_norm`,
  `UnitAddTorus.FracSobolev.norm_le_mul_splitNorm`.
* `UnitAddTorus.FracSobolev.splitTruncCLM`, `UnitAddTorus.FracSobolev.splitTrunc`,
  `UnitAddTorus.FracSobolev.splitTruncPerp`, `UnitAddTorus.FracSobolev.splitTruncPerpCLM`,
  `UnitAddTorus.FracSobolev.splitNorm_splitTrunc_le`,
  `UnitAddTorus.FracSobolev.splitNorm_splitTruncPerp_le`.
* `UnitAddTorus.FracSobolev.translateRightCLM`, `UnitAddTorus.FracSobolev.negInvolutionCLM`,
  `UnitAddTorus.FracSobolev.measurePreserving_neg_torus`.
* `UnitAddTorus.FracSobolev.IsRealSym`, `UnitAddTorus.FracSobolev.IsEvenSym`,
  `UnitAddTorus.FracSobolev.IsOddSym`, `UnitAddTorus.FracSobolev.splitNorm_interp_le`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal Real

namespace UnitAddTorus

private theorem mFourierCoeff_congr_ae_loc {d : Type*} [Fintype d] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g)
    (k : d → ℤ) : mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

namespace FracSobolev

/-! ### 1. Split Sobolev Norm and Frequency Projectors -/

section SplitNormAndCutoffs

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

private theorem rpow_le_max_mul_rpow {a b c₁ c₂ s : ℝ} (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (h1 : a ≤ c₁ * b) (h2 : b ≤ c₂ * a) (hb0 : 0 ≤ b) (ha0 : 0 ≤ a) :
    a ^ s ≤ max (c₁ ^ s) (c₂ ^ (-s)) * b ^ s := by
  rcases le_total 0 s with hs | hs
  · exact (Real.rpow_le_rpow ha0 h1 hs).trans ((Real.mul_rpow hc1.le hb0).symm ▸
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb0 s))
  · rcases eq_or_lt_of_le hb0 with rfl | hbpos
    · have ha' : a = 0 := le_antisymm (by simpa using h1) ha0
      subst ha'
      by_cases hs0 : s = 0
      · subst hs0; simp
      · simp [Real.zero_rpow hs0]
    · have hdiv : c₂⁻¹ * b ≤ a := (inv_mul_le_iff₀ hc2).2 h2
      have hr := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hc2) hbpos) hdiv hs
      rw [Real.mul_rpow (inv_pos.2 hc2).le hb0, ← Real.rpow_neg_one, ← Real.rpow_mul hc2.le,
        neg_one_mul] at hr
      exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hb0 s))

private theorem torusSplitBracket_sq_le (k : ι₁ ⊕ ι₂ → ℤ) : torusSplitBracket k ^ 2 ≤
    (max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))) ^ 2 *
      torusBracketSq k := by
  have hsq := pow_le_pow_left₀ (torusSplitBracket_pos k).le
    (torusSplitBracket_le_mul_sqrt_torusBracketSq k) 2
  rwa [mul_pow, Real.sq_sqrt (torusBracketSq_pos k).le] at hsq

private theorem torusSplitBracket_rpow_le_torusBracketSq (s : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) :
    let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
    torusSplitBracket k ^ (2 * s) ≤ max (C ^ (2 * s)) (3 ^ (-s)) * torusBracketSq k ^ s := by
  let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
  have hC : 1 ≤ C := le_max_left _ _
  have h := rpow_le_max_mul_rpow (pow_pos (by linarith : 0 < C) 2) (by norm_num)
    (torusSplitBracket_sq_le k) (torusBracketSq_le_three_mul_torusSplitBracket_sq k)
    (torusBracketSq_pos k).le (sq_nonneg _) (s := s)
  rw [← Real.rpow_natCast (torusSplitBracket k) 2, ← Real.rpow_mul (torusSplitBracket_pos k).le,
    ← Real.rpow_natCast C 2, ← Real.rpow_mul (by linarith : 0 ≤ C),
    show ((2 : ℕ) : ℝ) * s = 2 * s by ring] at h
  exact h

private theorem torusBracketSq_rpow_le_torusSplitBracket (s : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) :
    let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
    torusBracketSq k ^ s ≤ max (3 ^ s) (C ^ (-2 * s)) * torusSplitBracket k ^ (2 * s) := by
  let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
  have hC : 1 ≤ C := le_max_left _ _
  have h := rpow_le_max_mul_rpow (by norm_num) (pow_pos (by linarith : 0 < C) 2)
    (torusBracketSq_le_three_mul_torusSplitBracket_sq k) (torusSplitBracket_sq_le k)
    (sq_nonneg _) (torusBracketSq_pos k).le (s := s)
  rw [← Real.rpow_natCast (torusSplitBracket k) 2, ← Real.rpow_mul (torusSplitBracket_pos k).le,
    ← Real.rpow_natCast C 2, ← Real.rpow_mul (by linarith : 0 ≤ C),
    show ((2 : ℕ) : ℝ) * s = 2 * s by ring, show ((2 : ℕ) : ℝ) * -s = -2 * s by ring] at h
  exact h

/-- Summability of `torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2`. -/
theorem summable_torusSplitBracket_mul_norm_sq {s : ℝ} (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦
      torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _))
    (fun k ↦ (mul_le_mul_of_nonneg_right (torusSplitBracket_rpow_le_torusBracketSq s k)
      (sq_nonneg _)).trans_eq (by ring)) (((memFracSobolev_iff s u.val).1 u.mem).mul_left _)

/-- **Split Sobolev norm** using the $\ell^1$-max weight `torusSplitBracket`. -/
def splitNorm (s : ℝ) (u : FracSobolev (ι₁ ⊕ ι₂) s) : ℝ :=
  Real.sqrt (∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2)

theorem splitNorm_def (s : ℝ) : (splitNorm (ι₁ := ι₁) (ι₂ := ι₂) s) = fun u ↦ Real.sqrt
    (∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2) := by rfl

@[simp, grind =] theorem splitNorm_apply (s : ℝ) (u : FracSobolev (ι₁ ⊕ ι₂) s) : splitNorm s u =
    Real.sqrt (∑' k : ι₁ ⊕ ι₂ → ℤ,
      torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2) := by rfl

private theorem memℓp_splitCoeffs {s : ℝ} (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    Memℓp (fun k : ι₁ ⊕ ι₂ → ℤ ↦ ((torusSplitBracket k ^ s : ℝ) : ℂ) * mFourierCoeff u.val k)
      2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (summable_torusSplitBracket_mul_norm_sq u).congr fun k ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (torusSplitBracket_rpow_nonneg s k), mul_pow,
    ← Real.rpow_two (torusSplitBracket k ^ s), ← Real.rpow_mul (torusSplitBracket_pos k).le]
  ring_nf

private def toSplitSeqLM (s : ℝ) :
    FracSobolev (ι₁ ⊕ ι₂) s →ₗ[ℂ] lp (fun _ : ι₁ ⊕ ι₂ → ℤ ↦ ℂ) 2 where
  toFun u := ⟨_, memℓp_splitCoeffs u⟩
  map_add' u v := by
    ext k; change ((torusSplitBracket k ^ s : ℝ) : ℂ) * mFourierCoeff (u + v).val k = _
    simp only [← mFourierCoeffCLM_apply, map_add, mul_add]; rfl
  map_smul' c u := by
    ext k; change ((torusSplitBracket k ^ s : ℝ) : ℂ) * mFourierCoeff (c • u).val k = _
    simp only [← mFourierCoeffCLM_apply, map_smul, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply,
      RingHom.id_apply]; ring

private theorem toSplitSeqLM_injective (s : ℝ) :
    Function.Injective (toSplitSeqLM (ι₁ := ι₁) (ι₂ := ι₂) s) := fun _ _ huv ↦
  eq_of_mFourierCoeff_eq fun k ↦ mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (torusSplitBracket_rpow_pos s k).ne')
    (congrArg (fun x : lp (fun _ : ι₁ ⊕ ι₂ → ℤ ↦ ℂ) 2 ↦ x k) huv)

private theorem norm_toSplitSeqLM (s : ℝ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    ‖toSplitSeqLM s u‖ = splitNorm s u := by
  have hsq : ‖toSplitSeqLM s u‖ ^ 2 =
      ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff u.val k‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (toSplitSeqLM s u)
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at h
    refine h.trans (tsum_congr fun k ↦ ?_)
    change ‖((torusSplitBracket k ^ s : ℝ) : ℂ) * mFourierCoeff u.val k‖ ^ (2 : ℝ) = _
    rw [Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (torusSplitBracket_rpow_nonneg s k), mul_pow,
      ← Real.rpow_two (torusSplitBracket k ^ s), ← Real.rpow_mul (torusSplitBracket_pos k).le]
    ring_nf
  rw [splitNorm_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem splitNorm_nonneg (s : ℝ) (u : FracSobolev (ι₁ ⊕ ι₂) s) : 0 ≤ splitNorm s u :=
  Real.sqrt_nonneg _

theorem splitNorm_zero (s : ℝ) : splitNorm s (0 : FracSobolev (ι₁ ⊕ ι₂) s) = 0 := by
  rw [← norm_toSplitSeqLM, map_zero, norm_zero]

theorem splitNorm_smul (s : ℝ) (c : ℂ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s (c • u) = ‖c‖ * splitNorm s u := by
  rw [← norm_toSplitSeqLM, map_smul, norm_smul, norm_toSplitSeqLM]

theorem splitNorm_neg (s : ℝ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s (-u) = splitNorm s u := by
  rw [← norm_toSplitSeqLM, map_neg, norm_neg, norm_toSplitSeqLM]

theorem splitNorm_add_le (s : ℝ) (u v : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s (u + v) ≤ splitNorm s u + splitNorm s v := by
  rw [← norm_toSplitSeqLM, map_add, ← norm_toSplitSeqLM, ← norm_toSplitSeqLM]
  exact norm_add_le _ _

theorem splitNorm_sub_le (s : ℝ) (u v : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s (u - v) ≤ splitNorm s u + splitNorm s v := by
  rw [sub_eq_add_neg]; exact (splitNorm_add_le s u (-v)).trans_eq (by rw [splitNorm_neg])

theorem splitNorm_eq_zero_iff (s : ℝ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s u = 0 ↔ u = 0 := by
  rw [← norm_toSplitSeqLM, norm_eq_zero, map_eq_zero_iff _ (toSplitSeqLM_injective s)]

private theorem splitNorm_le_const_mul {s₁ s₂ C : ℝ} (hC : 0 ≤ C)
    {u₁ : FracSobolev (ι₁ ⊕ ι₂) s₁} {u₂ : FracSobolev (ι₁ ⊕ ι₂) s₂}
    (hpt : ∀ k, torusSplitBracket k ^ (2 * s₁) * ‖mFourierCoeff u₁.val k‖ ^ 2 ≤
      C ^ 2 * (torusSplitBracket k ^ (2 * s₂) * ‖mFourierCoeff u₂.val k‖ ^ 2)) :
    splitNorm s₁ u₁ ≤ C * splitNorm s₂ u₂ := by
  rw [splitNorm_apply, splitNorm_apply, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C),
    ← tsum_mul_left]
  exact Real.sqrt_le_sqrt ((summable_torusSplitBracket_mul_norm_sq u₁).tsum_le_tsum hpt
    ((summable_torusSplitBracket_mul_norm_sq u₂).mul_left (C ^ 2)))

theorem splitNorm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : FracSobolev (ι₁ ⊕ ι₂) s₂) :
    splitNorm s₁ (toLower h u) ≤ splitNorm s₂ u := by
  simpa using splitNorm_le_const_mul zero_le_one (u₁ := toLower h u) (u₂ := u) fun k ↦ by
    rw [one_pow, one_mul, val_toLower]
    exact mul_le_mul_of_nonneg_right (torusSplitBracket_rpow_le_rpow (by linarith) k) (sq_nonneg _)

/-- Upper comparison between `splitNorm` and the canonical `FracSobolev` norm. -/
theorem splitNorm_le_mul_norm (s : ℝ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
    splitNorm s u ≤ Real.sqrt (max (C ^ (2 * s)) (3 ^ (-s))) * ‖u‖ := by
  dsimp only
  have hK : 0 ≤ max (max 1 (max (Real.sqrt (Fintype.card ι₁))
      (Real.sqrt (Fintype.card ι₂))) ^ (2 * s)) (3 ^ (-s)) := le_max_of_le_right (by positivity)
  rw [splitNorm_apply, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hK, norm_sq_eq_tsum,
    ← tsum_mul_left]
  exact Real.sqrt_le_sqrt ((summable_torusSplitBracket_mul_norm_sq u).tsum_le_tsum (fun k ↦
    (mul_le_mul_of_nonneg_right (torusSplitBracket_rpow_le_torusBracketSq s k)
      (sq_nonneg _)).trans_eq (by ring)) (((memFracSobolev_iff s u.val).1 u.mem).mul_left _))

/-- Lower comparison between `splitNorm` and the canonical `FracSobolev` norm. -/
theorem norm_le_mul_splitNorm (s : ℝ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
    ‖u‖ ≤ Real.sqrt (max (3 ^ s) (C ^ (-2 * s))) * splitNorm s u := by
  dsimp only
  have hK : 0 ≤ max ((3 : ℝ) ^ s) (max 1 (max (Real.sqrt (Fintype.card ι₁))
      (Real.sqrt (Fintype.card ι₂))) ^ (-2 * s)) := le_max_of_le_left (by positivity)
  rw [splitNorm_apply, ← Real.sqrt_mul hK, ← Real.sqrt_sq (norm_nonneg u), norm_sq_eq_tsum,
    ← tsum_mul_left]
  exact Real.sqrt_le_sqrt (((memFracSobolev_iff s u.val).1 u.mem).tsum_le_tsum (fun k ↦
    (mul_le_mul_of_nonneg_right (torusBracketSq_rpow_le_torusSplitBracket s k)
      (sq_nonneg _)).trans_eq (by ring)) ((summable_torusSplitBracket_mul_norm_sq u).mul_left _))

private theorem splitTrunc_symbol_bound (s₁ s₂ : ℝ) (N : ℕ) (k : ι₁ ⊕ ι₂ → ℤ) :
    ‖if torusSplitBracket k ≤ N then (1 : ℂ) else 0‖ ≤
      max 1 ((3 * (N : ℝ) ^ 2) ^ ((s₂ - s₁) / 2)) * torusBracketSq k ^ ((s₁ - s₂) / 2) := by
  have hB : (1 : ℝ) ≤ max 1 ((3 * (N : ℝ) ^ 2) ^ ((s₂ - s₁) / 2)) := le_max_left _ _
  by_cases hk : torusSplitBracket k ≤ N
  · simp only [hk, ↓reduceIte, norm_one]
    rcases le_total 0 ((s₂ - s₁) / 2) with hr | hr
    · have hle := (torusBracketSq_le_three_mul_torusSplitBracket_sq k).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (torusSplitBracket_pos k).le hk 2)
          zero_le_three)
      have hmul := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (torusBracketSq_pos k).le hle
        hr).trans (le_max_right (1 : ℝ) _)) (torusBracketSq_rpow_nonneg ((s₁ - s₂) / 2) k)
      rwa [← torusBracketSq_rpow_add, show (s₂ - s₁) / 2 + (s₁ - s₂) / 2 = 0 by ring,
        Real.rpow_zero] at hmul
    · exact one_le_mul_of_one_le_of_one_le hB (one_le_torusBracketSq_rpow (by linarith) k)
  · simp only [hk, ↓reduceIte, norm_zero]
    exact mul_nonneg (zero_le_one.trans hB) (torusBracketSq_rpow_nonneg _ k)

/-- Continuous linear projector keeping modes with `torusSplitBracket k ≤ N`. -/
def splitTruncCLM (s₁ s₂ : ℝ) (N : ℕ) : FracSobolev (ι₁ ⊕ ι₂) s₁ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) s₂ :=
  fracMultiplierCLMOfBounded (fun k ↦ if torusSplitBracket k ≤ N then (1 : ℂ) else 0)
    ⟨1, fun k ↦ by split_ifs <;> norm_num⟩ (splitTrunc_symbol_bound s₁ s₂ N)

/-- Exact frequency cutoff keeping modes with `torusSplitBracket k ≤ N`. -/
def splitTrunc {s₁ s₂ : ℝ} (N : ℕ) (u : FracSobolev (ι₁ ⊕ ι₂) s₁) :
    FracSobolev (ι₁ ⊕ ι₂) s₂ := splitTruncCLM s₁ s₂ N u

theorem splitTrunc_def {s₁ s₂ : ℝ} (N : ℕ) :
    (splitTrunc (ι₁ := ι₁) (ι₂ := ι₂) (s₁ := s₁) (s₂ := s₂) N) = splitTruncCLM s₁ s₂ N := by rfl

theorem splitTrunc_apply {s₁ s₂ : ℝ} (N : ℕ) (u : FracSobolev (ι₁ ⊕ ι₂) s₁) :
    splitTrunc (s₂ := s₂) N u = splitTruncCLM s₁ s₂ N u := by rfl

theorem splitTruncCLM_def (s₁ s₂ : ℝ) (N : ℕ) :
    (splitTruncCLM (ι₁ := ι₁) (ι₂ := ι₂) s₁ s₂ N :
      FracSobolev (ι₁ ⊕ ι₂) s₁ → FracSobolev (ι₁ ⊕ ι₂) s₂) = splitTrunc N := by rfl

@[simp, grind =] theorem splitTruncCLM_apply (s₁ s₂ : ℝ) (N : ℕ)
    (u : FracSobolev (ι₁ ⊕ ι₂) s₁) : splitTruncCLM s₁ s₂ N u = splitTrunc N u := by rfl

@[simp, grind =] theorem mFourierCoeff_splitTrunc {s₁ s₂ : ℝ} (N : ℕ)
    (u : FracSobolev (ι₁ ⊕ ι₂) s₁) (k : ι₁ ⊕ ι₂ → ℤ) :
    mFourierCoeff (splitTrunc (s₂ := s₂) N u).val k =
      if torusSplitBracket k ≤ N then mFourierCoeff u.val k else 0 := by
  dsimp only [splitTrunc, splitTruncCLM]; rw [mFourierCoeff_fracMultiplierCLMOfBounded]
  split_ifs <;> simp

/-- Complementary high-frequency cutoff `splitTruncPerp N u = u - splitTrunc N u`. -/
def splitTruncPerp {s : ℝ} (N : ℕ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    FracSobolev (ι₁ ⊕ ι₂) s := u - splitTrunc N u

theorem splitTruncPerp_def (s : ℝ) (N : ℕ) :
    (splitTruncPerp (ι₁ := ι₁) (ι₂ := ι₂) (s := s) N) = fun u ↦ u - splitTrunc N u := by rfl

theorem splitTruncPerp_apply {s : ℝ} (N : ℕ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitTruncPerp N u = u - splitTrunc N u := by rfl

@[simp, grind =] theorem mFourierCoeff_splitTruncPerp {s : ℝ} (N : ℕ)
    (u : FracSobolev (ι₁ ⊕ ι₂) s) (k : ι₁ ⊕ ι₂ → ℤ) :
    mFourierCoeff (splitTruncPerp N u).val k =
      if torusSplitBracket k ≤ N then 0 else mFourierCoeff u.val k := by
  rw [splitTruncPerp_apply, sub_eq_add_neg, ← mFourierCoeffCLM_apply, map_add, map_neg,
    mFourierCoeffCLM_apply, mFourierCoeffCLM_apply, mFourierCoeff_splitTrunc]
  split_ifs <;> ring

/-- Continuous linear projector `FracSobolev.splitTruncPerp` as a `CLM`. -/
def splitTruncPerpCLM (s : ℝ) (N : ℕ) :
    FracSobolev (ι₁ ⊕ ι₂) s →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) s :=
  ContinuousLinearMap.id ℂ _ - splitTruncCLM s s N

theorem splitTruncPerpCLM_def (s : ℝ) (N : ℕ) :
    (splitTruncPerpCLM (ι₁ := ι₁) (ι₂ := ι₂) s N :
      FracSobolev (ι₁ ⊕ ι₂) s → FracSobolev (ι₁ ⊕ ι₂) s) = splitTruncPerp N := by rfl

@[simp, grind =] theorem splitTruncPerpCLM_apply (s : ℝ) (N : ℕ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitTruncPerpCLM s N u = splitTruncPerp N u := by rfl

theorem splitTrunc_add_splitTruncPerp {s : ℝ} (N : ℕ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitTrunc N u + splitTruncPerp N u = u := by rw [splitTruncPerp_apply, add_sub_cancel]

@[simp] theorem splitTrunc_toLower {s₁ s₂ s₃ : ℝ} (h : s₁ ≤ s₂) (N : ℕ)
    (u : FracSobolev (ι₁ ⊕ ι₂) s₂) :
    splitTrunc (s₂ := s₃) N (toLower h u) = splitTrunc (s₂ := s₃) N u :=
  eq_of_mFourierCoeff_eq fun k ↦ by simp only [mFourierCoeff_splitTrunc, val_toLower]

@[simp] theorem toLower_splitTrunc {s₁ s₂ s₃ : ℝ} (h : s₁ ≤ s₂) (N : ℕ)
    (u : FracSobolev (ι₁ ⊕ ι₂) s₃) :
    toLower h (splitTrunc (s₂ := s₂) N u) = splitTrunc (s₂ := s₁) N u :=
  eq_of_mFourierCoeff_eq fun k ↦ by simp only [val_toLower, mFourierCoeff_splitTrunc]

@[simp] theorem toLower_splitTruncPerp {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (N : ℕ)
    (u : FracSobolev (ι₁ ⊕ ι₂) s₂) :
    toLower h (splitTruncPerp N u) = splitTruncPerp N (toLower h u) :=
  eq_of_mFourierCoeff_eq fun k ↦ by simp only [val_toLower, mFourierCoeff_splitTruncPerp]

private theorem splitNorm_splitTrunc_le_of_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {N : ℕ} (hN : 1 ≤ N)
    (u : FracSobolev (ι₁ ⊕ ι₂) s₁) :
    splitNorm s₂ (splitTrunc N u) ≤ (N : ℝ) ^ (s₂ - s₁) * splitNorm s₁ u := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine splitNorm_le_const_mul (Real.rpow_nonneg hNpos.le (s₂ - s₁)) fun k ↦ ?_
  rw [mFourierCoeff_splitTrunc]; split_ifs with hk
  · have hpow : torusSplitBracket k ^ (2 * (s₂ - s₁)) ≤ ((N : ℝ) ^ (s₂ - s₁)) ^ 2 := by
      rw [← Real.rpow_two ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le, mul_comm (s₂ - s₁) 2]
      exact Real.rpow_le_rpow (torusSplitBracket_pos k).le hk (by linarith)
    rw [show torusSplitBracket k ^ (2 * s₂) = torusSplitBracket k ^ (2 * (s₂ - s₁)) *
      torusSplitBracket k ^ (2 * s₁) by rw [← torusSplitBracket_rpow_add]; ring_nf, mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _))
  · simp only [norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _))

/-- **Exact constant-1 low-pass projector bound**. -/
theorem splitNorm_splitTrunc_le {s t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N)
    (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm (s + t) (splitTrunc N u) ≤ (N : ℝ) ^ t * splitNorm s u := by
  simpa only [add_sub_cancel_left] using splitNorm_splitTrunc_le_of_le (le_add_of_nonneg_right ht)
    hN u

private theorem splitNorm_splitTruncPerp_le_of_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {N : ℕ} (hN : 1 ≤ N)
    (u : FracSobolev (ι₁ ⊕ ι₂) s₂) :
    splitNorm s₁ (splitTruncPerp N (toLower h u)) ≤ (N : ℝ) ^ (-(s₂ - s₁)) * splitNorm s₂ u := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine splitNorm_le_const_mul (Real.rpow_nonneg hNpos.le (-(s₂ - s₁))) fun k ↦ ?_
  rw [mFourierCoeff_splitTruncPerp, val_toLower]; split_ifs with hk
  · simp only [norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _))
  · have hpow : torusSplitBracket k ^ (-2 * (s₂ - s₁)) ≤ ((N : ℝ) ^ (-(s₂ - s₁))) ^ 2 := by
      rw [← Real.rpow_two ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
        show (-(s₂ - s₁)) * 2 = -2 * (s₂ - s₁) by ring]
      exact Real.rpow_le_rpow_of_nonpos hNpos (le_of_not_ge hk) (by linarith)
    rw [show torusSplitBracket k ^ (2 * s₁) = torusSplitBracket k ^ (-2 * (s₂ - s₁)) *
      torusSplitBracket k ^ (2 * s₂) by rw [← torusSplitBracket_rpow_add]; ring_nf, mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _))

/-- **Exact constant-1 high-pass projector bound**. -/
theorem splitNorm_splitTruncPerp_le {s t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N)
    (u : FracSobolev (ι₁ ⊕ ι₂) (s + t)) :
    splitNorm s (splitTruncPerp N (toLower (le_add_of_nonneg_right ht) u)) ≤
      (N : ℝ) ^ (-t) * splitNorm (s + t) u := by
  simpa only [add_sub_cancel_left] using splitNorm_splitTruncPerp_le_of_le
    (le_add_of_nonneg_right ht) hN u

end SplitNormAndCutoffs

/-! ### 2. Translations, Negation Involution, Fourier Symmetries & Interpolation -/

section SymmetriesAndInterp

private theorem mFourier_apply_neg {d : Type*} [Fintype d] (n : d → ℤ) (z : UnitAddTorus d) :
    mFourier n (-z) = mFourier (-n) z := by simp [mFourier, fourier_apply, smul_neg, neg_smul]

/-- Negation on `UnitAddTorus d` preserves the normalized Haar probability measure `volume`. -/
theorem measurePreserving_neg_torus (d : Type*) [Fintype d] :
    MeasurePreserving (fun z : UnitAddTorus d ↦ -z) volume volume :=
  Measure.measurePreserving_neg (volume : Measure (UnitAddTorus d))

private theorem mFourierCoeff_neg_arg {d : Type*} [Fintype d] (f : UnitAddTorus d → ℂ)
    (k : d → ℤ) : mFourierCoeff (fun z ↦ f (-z)) k = mFourierCoeff f (-k) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hcomp := (measurePreserving_neg_torus d).integral_comp'
    (f := MeasurableEquiv.neg (UnitAddTorus d)) (fun z ↦ mFourier (- -k) z • f z)
  simp_rw [MeasurableEquiv.neg_apply] at hcomp; rw [← hcomp]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    simp only [mFourier_apply_neg, neg_neg])

private def mkFracIso {d : Type*} [Fintype d] (s : ℝ)
    (L : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (hmem : ∀ f, MemFracSobolev s f → MemFracSobolev s (L f))
    (hnorm : ∀ u : FracSobolev d s,
      ∑' k, torusBracketSq k ^ s * ‖mFourierCoeff (L u.val) k‖ ^ 2 =
        ∑' k, torusBracketSq k ^ s * ‖mFourierCoeff u.val k‖ ^ 2) :
    FracSobolev d s →ₗᵢ[ℂ] FracSobolev d s where
  toFun u := ⟨L u.val, hmem u.val u.mem⟩
  map_add' u v := FracSobolev.ext (L.map_add u.val v.val)
  map_smul' c u := FracSobolev.ext (L.map_smul c u.val)
  norm_map' u := by
    have hsq : ‖(⟨L u.val, hmem u.val u.mem⟩ : FracSobolev d s)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]; exact hnorm u
    change ‖(⟨L u.val, hmem u.val u.mem⟩ : FracSobolev d s)‖ = ‖u‖
    nlinarith [norm_nonneg (⟨L u.val, hmem u.val u.mem⟩ : FracSobolev d s), norm_nonneg u]

/-- **Right-coordinate translation isometry** on `FracSobolev (ι₁ ⊕ ι₂) s`. -/
def translateRightCLM {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (s : ℝ)
    (η : UnitAddTorus ι₂) : FracSobolev (ι₁ ⊕ ι₂) s →ₗᵢ[ℂ] FracSobolev (ι₁ ⊕ ι₂) s :=
  let v : UnitAddTorus (ι₁ ⊕ ι₂) := Sum.elim (0 : UnitAddTorus ι₁) η
  let L := Lp.compMeasurePreservingₗᵢ ℂ (fun z : UnitAddTorus (ι₁ ⊕ ι₂) ↦ z + v)
    (MeasureTheory.measurePreserving_add_right volume v)
  have hm (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (ι₁ ⊕ ι₂)))) (k : ι₁ ⊕ ι₂ → ℤ) :
      mFourierCoeff (L f) k = mFourier k v * mFourierCoeff f k := by
    change mFourierCoeff (Lp.compMeasurePreserving _ _ f) k = _
    rw [mFourierCoeff_congr_ae_loc (Lp.coeFn_compMeasurePreserving f _) k]
    change mFourierCoeff (fun z ↦ f (z + v)) k = _
    rw [UnitAddTorus.mFourierCoeff_comp_add, smul_eq_mul]
  mkFracIso s L (fun f hf ↦ (memFracSobolev_iff s _).2 (((memFracSobolev_iff s f).1 hf).congr
    fun k ↦ by rw [hm, norm_mul, norm_mFourier_apply, one_mul]))
    (fun u ↦ tsum_congr fun k ↦ by rw [hm, norm_mul, norm_mFourier_apply, one_mul])

theorem translateRightCLM_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (s : ℝ)
    (η : UnitAddTorus ι₂) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    (translateRightCLM (ι₁ := ι₁) (ι₂ := ι₂) s η u).val = Lp.compMeasurePreserving
      (fun z : UnitAddTorus (ι₁ ⊕ ι₂) ↦ z + Sum.elim (0 : UnitAddTorus ι₁) η)
      (MeasureTheory.measurePreserving_add_right volume (Sum.elim (0 : UnitAddTorus ι₁) η))
      u.val := by rfl

@[simp, grind =] theorem mFourierCoeff_translateRightCLM {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] (s : ℝ) (η : UnitAddTorus ι₂) (u : FracSobolev (ι₁ ⊕ ι₂) s)
    (k : ι₁ ⊕ ι₂ → ℤ) :
    mFourierCoeff (translateRightCLM (ι₁ := ι₁) s η u).val k =
      mFourier k (Sum.elim (0 : UnitAddTorus ι₁) η) * mFourierCoeff u.val k := by
  rw [translateRightCLM_def, mFourierCoeff_congr_ae_loc (Lp.coeFn_compMeasurePreserving u.val _) k]
  change mFourierCoeff (fun z ↦ u.val (z + Sum.elim (0 : UnitAddTorus ι₁) η)) k = _
  rw [UnitAddTorus.mFourierCoeff_comp_add, smul_eq_mul]

theorem translateRightCLM_ae_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (s : ℝ)
    (η : UnitAddTorus ι₂) (u : FracSobolev (ι₁ ⊕ ι₂) s) : ∀ᵐ z,
    (translateRightCLM (ι₁ := ι₁) s η u).val z =
      u.val (z + Sum.elim (0 : UnitAddTorus ι₁) η) :=
  Lp.coeFn_compMeasurePreserving u.val _

theorem splitNorm_translateRightCLM {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (s : ℝ)
    (η : UnitAddTorus ι₂) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s (translateRightCLM (ι₁ := ι₁) s η u) = splitNorm s u := by
  simp only [splitNorm_apply, mFourierCoeff_translateRightCLM, norm_mul, norm_mFourier_apply,
    one_mul]

@[simp] theorem toLower_translateRightCLM {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {s₁ s₂ : ℝ}
    (h : s₁ ≤ s₂) (η : UnitAddTorus ι₂) (u : FracSobolev (ι₁ ⊕ ι₂) s₂) :
    toLower h (translateRightCLM (ι₁ := ι₁) s₂ η u) =
      translateRightCLM (ι₁ := ι₁) s₁ η (toLower h u) :=
  eq_of_mFourierCoeff_eq fun k ↦ by simp only [val_toLower, mFourierCoeff_translateRightCLM]

/-- **Negation involution isometry** `z ↦ -z` on `FracSobolev d s`. -/
def negInvolutionCLM {d : Type*} [Fintype d] (s : ℝ) : FracSobolev d s →ₗᵢ[ℂ] FracSobolev d s :=
  let L := Lp.compMeasurePreservingₗᵢ ℂ (fun z : UnitAddTorus d ↦ -z)
    (measurePreserving_neg_torus d)
  have hm (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
      mFourierCoeff (L f) k = mFourierCoeff f (-k) := by
    change mFourierCoeff (Lp.compMeasurePreserving _ _ f) k = _
    rw [mFourierCoeff_congr_ae_loc (Lp.coeFn_compMeasurePreserving f _) k]
    exact mFourierCoeff_neg_arg (fun z ↦ f z) k
  mkFracIso s L (fun f hf ↦ (memFracSobolev_iff s _).2
    (((Equiv.neg _).summable_iff.2 ((memFracSobolev_iff s f).1 hf)).congr fun k ↦ by simp [hm]))
    (fun u ↦ by rw [← (Equiv.neg (d → ℤ)).tsum_eq]; exact tsum_congr fun k ↦ by simp [hm])

theorem negInvolutionCLM_def {d : Type*} [Fintype d] (s : ℝ) (u : FracSobolev d s) :
    (negInvolutionCLM s u).val = Lp.compMeasurePreserving (fun z : UnitAddTorus d ↦ -z)
      (measurePreserving_neg_torus d) u.val := by rfl

@[simp, grind =] theorem mFourierCoeff_negInvolutionCLM {d : Type*} [Fintype d] (s : ℝ)
    (u : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (negInvolutionCLM s u).val k = mFourierCoeff u.val (-k) := by
  rw [negInvolutionCLM_def, mFourierCoeff_congr_ae_loc (Lp.coeFn_compMeasurePreserving u.val _) k]
  exact mFourierCoeff_neg_arg (fun z ↦ u.val z) k

@[simp] theorem negInvolutionCLM_involutive {d : Type*} [Fintype d] (s : ℝ)
    (u : FracSobolev d s) : negInvolutionCLM s (negInvolutionCLM s u) = u :=
  eq_of_mFourierCoeff_eq fun k ↦ by simp only [mFourierCoeff_negInvolutionCLM, neg_neg]

@[simp] theorem toLower_negInvolutionCLM {d : Type*} [Fintype d] {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    (u : FracSobolev d s₂) :
    toLower h (negInvolutionCLM s₂ u) = negInvolutionCLM s₁ (toLower h u) :=
  eq_of_mFourierCoeff_eq fun k ↦ by simp only [val_toLower, mFourierCoeff_negInvolutionCLM]

theorem negInvolutionCLM_ae_eq {d : Type*} [Fintype d] (s : ℝ) (u : FracSobolev d s) :
    ∀ᵐ z, (negInvolutionCLM s u).val z = u.val (-z) := Lp.coeFn_compMeasurePreserving u.val _

theorem splitNorm_negInvolutionCLM {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (s : ℝ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s (negInvolutionCLM s u) = splitNorm s u := by
  rw [splitNorm_apply, splitNorm_apply, ← (Equiv.neg (ι₁ ⊕ ι₂ → ℤ)).tsum_eq]
  exact congrArg Real.sqrt (tsum_congr fun k ↦ by simp)

section Symmetries

variable {d : Type*} [Fintype d] {s : ℝ}

private theorem mFourierCoeff_zero_loc (k : d → ℤ) :
    mFourierCoeff (0 : FracSobolev d s).val k = 0 := by
  rw [← mFourierCoeffCLM_apply, map_zero]

private theorem mFourierCoeff_add_loc (u v : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (u + v).val k = mFourierCoeff u.val k + mFourierCoeff v.val k := by
  rw [← mFourierCoeffCLM_apply, map_add, mFourierCoeffCLM_apply, mFourierCoeffCLM_apply]

private theorem mFourierCoeff_smul_loc (c : ℂ) (u : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (c • u).val k = c * mFourierCoeff u.val k := by
  rw [← mFourierCoeffCLM_apply, map_smul, mFourierCoeffCLM_apply, smul_eq_mul]

/-- Reality symmetry: `mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k)`. -/
def IsRealSym (u : FracSobolev d s) : Prop :=
  ∀ k : d → ℤ, mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k)

theorem isRealSym_def (u : FracSobolev d s) :
    IsRealSym u ↔ ∀ k : d → ℤ, mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k) := by rfl

@[simp, grind =] theorem isRealSym_iff (u : FracSobolev d s) :
    IsRealSym u ↔ ∀ k : d → ℤ, mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k) := by rfl

/-- Even parity: `mFourierCoeff u.val (-k) = mFourierCoeff u.val k`. -/
def IsEvenSym (u : FracSobolev d s) : Prop :=
  ∀ k : d → ℤ, mFourierCoeff u.val (-k) = mFourierCoeff u.val k

theorem isEvenSym_def (u : FracSobolev d s) :
    IsEvenSym u ↔ ∀ k : d → ℤ, mFourierCoeff u.val (-k) = mFourierCoeff u.val k := by rfl

@[simp, grind =] theorem isEvenSym_iff (u : FracSobolev d s) :
    IsEvenSym u ↔ ∀ k : d → ℤ, mFourierCoeff u.val (-k) = mFourierCoeff u.val k := by rfl

/-- Odd parity: `mFourierCoeff u.val (-k) = -mFourierCoeff u.val k`. -/
def IsOddSym (u : FracSobolev d s) : Prop :=
  ∀ k : d → ℤ, mFourierCoeff u.val (-k) = -mFourierCoeff u.val k

theorem isOddSym_def (u : FracSobolev d s) :
    IsOddSym u ↔ ∀ k : d → ℤ, mFourierCoeff u.val (-k) = -mFourierCoeff u.val k := by rfl

@[simp, grind =] theorem isOddSym_iff (u : FracSobolev d s) :
    IsOddSym u ↔ ∀ k : d → ℤ, mFourierCoeff u.val (-k) = -mFourierCoeff u.val k := by rfl

theorem isRealSym_zero : IsRealSym (0 : FracSobolev d s) := fun k ↦ by
  rw [mFourierCoeff_zero_loc, mFourierCoeff_zero_loc, star_zero]

theorem IsRealSym.add {u v : FracSobolev d s} (hu : IsRealSym u) (hv : IsRealSym v) :
    IsRealSym (u + v) := fun k ↦ by
  rw [mFourierCoeff_add_loc, mFourierCoeff_add_loc, star_add, hu k, hv k]

theorem IsRealSym.smul_real {r : ℝ} {u : FracSobolev d s} (hu : IsRealSym u) :
    IsRealSym ((r : ℂ) • u) := fun k ↦ by
  rw [mFourierCoeff_smul_loc, mFourierCoeff_smul_loc, star_mul', Complex.star_def,
    Complex.conj_ofReal, hu k]; rfl

theorem IsRealSym.toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {u : FracSobolev d s₂} (hu : IsRealSym u) :
    IsRealSym (toLower h u) := fun k ↦ by simp only [val_toLower, hu k]

theorem isClosed_isRealSym : IsClosed { u : FracSobolev d s | IsRealSym u } := by
  rw [show { u : FracSobolev d s | IsRealSym u } =
      ⋂ k : d → ℤ, { u | mFourierCoeffCLM (-k) u = star (mFourierCoeffCLM k u) } by ext; simp]
  exact isClosed_iInter fun k ↦ isClosed_eq (mFourierCoeffCLM (-k)).continuous
    (Complex.conjCLE.continuous.comp (mFourierCoeffCLM k).continuous)

theorem isEvenSym_zero : IsEvenSym (0 : FracSobolev d s) := fun k ↦ by
  rw [mFourierCoeff_zero_loc, mFourierCoeff_zero_loc]

theorem IsEvenSym.add {u v : FracSobolev d s} (hu : IsEvenSym u) (hv : IsEvenSym v) :
    IsEvenSym (u + v) := fun k ↦ by
  rw [mFourierCoeff_add_loc, mFourierCoeff_add_loc, hu k, hv k]

theorem IsEvenSym.smul {c : ℂ} {u : FracSobolev d s} (hu : IsEvenSym u) :
    IsEvenSym (c • u) := fun k ↦ by
  rw [mFourierCoeff_smul_loc, mFourierCoeff_smul_loc, hu k]

theorem IsEvenSym.toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {u : FracSobolev d s₂} (hu : IsEvenSym u) :
    IsEvenSym (toLower h u) := fun k ↦ by simp only [val_toLower, hu k]

theorem isClosed_isEvenSym : IsClosed { u : FracSobolev d s | IsEvenSym u } := by
  rw [show { u : FracSobolev d s | IsEvenSym u } =
      ⋂ k : d → ℤ, { u | mFourierCoeffCLM (-k) u = mFourierCoeffCLM k u } by ext; simp]
  exact isClosed_iInter fun k ↦ isClosed_eq (mFourierCoeffCLM (-k)).continuous
    (mFourierCoeffCLM k).continuous

theorem isOddSym_zero : IsOddSym (0 : FracSobolev d s) := fun k ↦ by
  rw [mFourierCoeff_zero_loc, mFourierCoeff_zero_loc, neg_zero]

theorem IsOddSym.add {u v : FracSobolev d s} (hu : IsOddSym u) (hv : IsOddSym v) :
    IsOddSym (u + v) := fun k ↦ by
  rw [mFourierCoeff_add_loc, mFourierCoeff_add_loc, hu k, hv k, neg_add]

theorem IsOddSym.smul {c : ℂ} {u : FracSobolev d s} (hu : IsOddSym u) :
    IsOddSym (c • u) := fun k ↦ by
  rw [mFourierCoeff_smul_loc, mFourierCoeff_smul_loc, hu k, mul_neg]

theorem IsOddSym.toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {u : FracSobolev d s₂} (hu : IsOddSym u) :
    IsOddSym (toLower h u) := fun k ↦ by simp only [val_toLower, hu k]

theorem isClosed_isOddSym : IsClosed { u : FracSobolev d s | IsOddSym u } := by
  rw [show { u : FracSobolev d s | IsOddSym u } =
      ⋂ k : d → ℤ, { u | mFourierCoeffCLM (-k) u = -mFourierCoeffCLM k u } by ext; simp]
  exact isClosed_iInter fun k ↦ isClosed_eq (mFourierCoeffCLM (-k)).continuous
    (mFourierCoeffCLM k).continuous.neg

/-- Supercritical pointwise equivalence for `IsRealSym` on `sobolevRep u.val`. -/
theorem isRealSym_iff_sobolevRep (hs : (Fintype.card d : ℝ) / 2 < s) (u : FracSobolev d s) :
    IsRealSym u ↔ ∀ z, star (sobolevRep u.val z) = sobolevRep u.val z := by
  refine ⟨fun hu z ↦ ?_, fun hpt k ↦ ?_⟩
  · rw [sobolevRep_apply, show star (∑' k, mFourierCoeff u.val k * mFourier k z) =
        Complex.conjCLE (∑' k, mFourierCoeff u.val k * mFourier k z) from rfl,
      Complex.conjCLE.map_tsum, ← (Equiv.neg (d → ℤ)).tsum_eq]
    exact tsum_congr fun k ↦ by
      simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, ← Complex.star_def, hu k,
        mFourier_neg, star_star]
  · have hc := congrArg (fun f ↦ mFourierCoeff f (-k)) (funext hpt)
    rw [mFourierCoeff_sobolevRep hs u.mem (-k)] at hc
    have hL : mFourierCoeff (fun z ↦ star (sobolevRep u.val z)) (-k) =
        star (mFourierCoeff u.val k) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg, show
        (fun z ↦ mFourier k z • star (sobolevRep u.val z)) = fun z ↦ Complex.conjCLE
          (mFourier (-k) z • sobolevRep u.val z) from funext fun z ↦ by
            simp [smul_eq_mul, mFourier_neg], Complex.conjCLE.integral_comp_comm,
        ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, mFourierCoeff_sobolevRep hs u.mem]
      rfl
    exact (hL.symm.trans hc).symm

/-- Supercritical pointwise equivalence for `IsEvenSym` on `sobolevRep u.val`. -/
theorem isEvenSym_iff_sobolevRep (hs : (Fintype.card d : ℝ) / 2 < s) (u : FracSobolev d s) :
    IsEvenSym u ↔ ∀ z, sobolevRep u.val (-z) = sobolevRep u.val z := by
  refine ⟨fun hu z ↦ ?_, fun hpt k ↦ ?_⟩
  · rw [sobolevRep_apply, sobolevRep_apply, ← (Equiv.neg (d → ℤ)).tsum_eq]
    exact tsum_congr fun k ↦ by simp only [Equiv.neg_apply, hu k, mFourier_apply_neg, neg_neg]
  · have hc := congrArg (fun f ↦ mFourierCoeff f k) (funext hpt)
    rwa [mFourierCoeff_neg_arg, mFourierCoeff_sobolevRep hs u.mem (-k),
      mFourierCoeff_sobolevRep hs u.mem k] at hc

/-- Supercritical pointwise equivalence for `IsOddSym` on `sobolevRep u.val`. -/
theorem isOddSym_iff_sobolevRep (hs : (Fintype.card d : ℝ) / 2 < s) (u : FracSobolev d s) :
    IsOddSym u ↔ ∀ z, sobolevRep u.val (-z) = -sobolevRep u.val z := by
  refine ⟨fun hu z ↦ ?_, fun hpt k ↦ ?_⟩
  · rw [sobolevRep_apply, sobolevRep_apply, ← tsum_neg, ← (Equiv.neg (d → ℤ)).tsum_eq]
    exact tsum_congr fun k ↦ by
      simp only [Equiv.neg_apply, hu k, mFourier_apply_neg, neg_neg, neg_mul]
  · have hc := congrArg (fun f ↦ mFourierCoeff f k) (funext hpt)
    rwa [mFourierCoeff_neg_arg, mFourierCoeff_sobolevRep hs u.mem (-k), show (fun z ↦
        -sobolevRep u.val z) = (-1 : ℂ) • sobolevRep u.val from by ext; simp,
      mFourierCoeff_smul, mFourierCoeff_sobolevRep hs u.mem k, neg_one_smul] at hc

end Symmetries

private theorem rpow_interp_self_loc {x θ : ℝ} (hx : 0 ≤ x) :
    x ^ θ * x ^ (1 - θ) = x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · by_cases h0 : θ = 0; · simp [h0]
    by_cases h1 : θ = 1; · simp [h1]
    simp [Real.zero_rpow h0, Real.zero_rpow (sub_ne_zero.2 (Ne.symm h1))]
  · rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]

/-- **Split Sobolev interpolation inequality**. -/
theorem splitNorm_interp_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {s₁ s₂ s₃ θ : ℝ}
    (hs₁₂ : s₁ ≤ s₂) (hs₃₂ : s₃ ≤ s₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hs₃ : s₃ = θ * s₁ + (1 - θ) * s₂) (u : FracSobolev (ι₁ ⊕ ι₂) s₂) :
    splitNorm s₃ (toLower hs₃₂ u) ≤
      splitNorm s₁ (toLower hs₁₂ u) ^ θ * splitNorm s₂ u ^ (1 - θ) := by
  have ha := summable_torusSplitBracket_mul_norm_sq (toLower hs₁₂ u)
  simp only [val_toLower] at ha; simp only [splitNorm_apply, val_toLower]
  have hcore := tsum_rpow_interp_le
    (fun k ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _))
    (fun k ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _))
    (fun k ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _))
    ha (summable_torusSplitBracket_mul_norm_sq u) hθ0 hθ1 fun k ↦ by
      calc torusSplitBracket k ^ (2 * s₃) * ‖mFourierCoeff u.val k‖ ^ 2
          = (torusSplitBracket k ^ (2 * s₁ * θ) * torusSplitBracket k ^ (2 * s₂ * (1 - θ))) *
              ((‖mFourierCoeff u.val k‖ ^ 2) ^ θ * (‖mFourierCoeff u.val k‖ ^ 2) ^ (1 - θ)) := by
            rw [← torusSplitBracket_rpow_add, rpow_interp_self_loc (sq_nonneg _),
              show 2 * s₁ * θ + 2 * s₂ * (1 - θ) = 2 * s₃ by linarith]
        _ = (torusSplitBracket k ^ (2 * s₁ * θ) * (‖mFourierCoeff u.val k‖ ^ 2) ^ θ) *
              (torusSplitBracket k ^ (2 * s₂ * (1 - θ)) *
                (‖mFourierCoeff u.val k‖ ^ 2) ^ (1 - θ)) := by
            ring
        _ ≤ (torusSplitBracket k ^ (2 * s₁) * ‖mFourierCoeff u.val k‖ ^ 2) ^ θ *
              (torusSplitBracket k ^ (2 * s₂) * ‖mFourierCoeff u.val k‖ ^ 2) ^ (1 - θ) := by
            rw [Real.mul_rpow (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _),
              Real.mul_rpow (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _),
              ← Real.rpow_mul (torusSplitBracket_pos k).le,
              ← Real.rpow_mul (torusSplitBracket_pos k).le]
  have hsqrt := Real.sqrt_le_sqrt hcore
  have hA0 : 0 ≤ ∑' k, torusSplitBracket k ^ (2 * s₁) * ‖mFourierCoeff u.val k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _)
  have hB0 : 0 ≤ ∑' k, torusSplitBracket k ^ (2 * s₂) * ‖mFourierCoeff u.val k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ k) (sq_nonneg _)
  rwa [Real.sqrt_eq_rpow (_ ^ θ * _ ^ (1 - θ)), Real.mul_rpow (Real.rpow_nonneg hA0 _)
    (Real.rpow_nonneg hB0 _), ← Real.rpow_mul hA0, ← Real.rpow_mul hB0, mul_comm θ _,
    mul_comm (1 - θ) _, Real.rpow_mul hA0, Real.rpow_mul hB0, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at hsqrt

end SymmetriesAndInterp

end FracSobolev

end UnitAddTorus
