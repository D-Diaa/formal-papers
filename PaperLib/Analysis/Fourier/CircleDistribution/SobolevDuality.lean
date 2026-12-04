module

public import PaperLib.Analysis.Fourier.CircleDistribution.ZeroMeanSobolev
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hilbert Structure, Riesz Duality, and Functional Embeddings for $\dot{H}^s_0(\mathbb{T}_T)$

This module equips `AddCircle.ZeroMeanHomogeneousSobolev T 𝕜 s` (`T > 0`, `[RCLike 𝕜]`,
$s \in \mathbb{R}$) with its canonical `InnerProductSpace 𝕜` Hilbert structure, constructs the
continuous smooth Fourier multiplier `AddCircle.SmoothMap.homMultiplierCLM` on `SmoothMap T 𝕜`,
establishes the Riesz linear isometry equivalence `AddCircle.ZeroMeanHomogeneousSobolev.rieszEquiv`
($\dot{H}^s_0 \simeq \dot{H}^{-s}_0$), defines the $\dot{H}^s_0$–$\dot{H}^{-s}_0$ bilinear duality
pairing, and constructs the mean-free $L^2$ and $L^1 \to \dot{H}^{-s}_0$ ($s > 1/2$) embeddings
under standard Lean axioms.

## Main declarations

* `AddCircle.ZeroMeanHomogeneousSobolev.instInnerProductSpace`,
  `AddCircle.ZeroMeanHomogeneousSobolev.inner_eq_tsum`: Hilbert space structure and Fourier
  inner product series on $\dot{H}^s_0(\mathbb{T}_T, \mathbb{K})$.
* `AddCircle.SmoothMap.homMultiplierCLM`: continuous smooth multiplier $M_r$ with symbol
  $|\xi|^r$ ($\xi \neq 0$) and $0$ at $\xi = 0$.
* `AddCircle.ZeroMeanHomogeneousSobolev.rieszEquiv`: Riesz isometric isomorphism
  $\dot{H}^s_0(\mathbb{T}_T, \mathbb{K}) \simeq \dot{H}^{-s}_0(\mathbb{T}_T, \mathbb{K})$.
* `AddCircle.ZeroMeanHomogeneousSobolev.dualPairing`,
  `AddCircle.ZeroMeanHomogeneousSobolev.norm_dualPairing_le`,
  `AddCircle.ZeroMeanHomogeneousSobolev.toDist_apply_eq_dualPairing`: bilinear duality pairing,
  Cauchy--Schwarz bound, and distributional pairing compatibility.
* `AddCircle.ZeroMeanHomogeneousSobolev.ofLpTwo`,
  `AddCircle.ZeroMeanHomogeneousSobolev.ofIntegrable`,
  `AddCircle.ZeroMeanHomogeneousSobolev.l1ToNegSobolevCLM`: mean-free $L^2(\mathbb{T}_T)$,
  integrable, and $L^1(\mathbb{T}_T) \to \dot{H}^{-s}_0(\mathbb{T}_T)$ ($s > 1/2$) embeddings.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace AddCircle

/-! ### Private `RCLike` and Fourier-integral helpers -/

private def complexToRCLike (𝕜 : Type*) [RCLike 𝕜] (z : ℂ) : 𝕜 :=
  z.re • (1 : 𝕜) + z.im • (RCLike.I : 𝕜)

private theorem re_complexToRCLike (𝕜 : Type*) [RCLike 𝕜] (z : ℂ) :
    RCLike.re (complexToRCLike 𝕜 z) = z.re := by
  simp [complexToRCLike, RCLike.real_smul_eq_coe_mul, RCLike.I_re]

private theorem complexToRCLike_add {𝕜 : Type*} [RCLike 𝕜] (z w : ℂ) :
    complexToRCLike 𝕜 (z + w) = complexToRCLike 𝕜 z + complexToRCLike 𝕜 w := by
  simp only [complexToRCLike, Complex.add_re, Complex.add_im, add_smul]; abel

private theorem rclikeMap_star {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) :
    RCLike.map 𝕜 ℂ (starRingEnd 𝕜 c) = starRingEnd ℂ (RCLike.map 𝕜 ℂ c) := by
  apply Complex.ext <;> simp [RCLike.map_apply, RCLike.conj_re, RCLike.conj_im]

private theorem rclikeMap_mul_local {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) :
    RCLike.map 𝕜 ℂ (x * y) = RCLike.map 𝕜 ℂ x * RCLike.map 𝕜 ℂ y := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · have him : ∀ z : 𝕜, RCLike.im z = 0 := RCLike.im_eq_zero h0
    have hre : RCLike.re (x * y) = RCLike.re x * RCLike.re y :=
      (RCLike.realRingEquiv h0).map_mul x y
    simp [RCLike.map_apply, him, hre]
  · exact (RCLike.complexRingEquiv h1).map_mul x y

private theorem rclikeMap_injective_local {𝕜 : Type*} [RCLike 𝕜] :
    Function.Injective (RCLike.map 𝕜 ℂ) := fun x y hxy ↦
  RCLike.ext (by simpa [RCLike.map_apply] using congr_arg Complex.re hxy)
    (by simpa [RCLike.map_apply] using congr_arg Complex.im hxy)

private theorem norm_rclikeMap_local {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖RCLike.map 𝕜 ℂ z‖ = ‖z‖ := by
  rw [RCLike.map_apply]; exact RCLike.norm_to_complex z

private theorem rclikeMap_algebraMap_local {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    RCLike.map 𝕜 ℂ (algebraMap ℝ 𝕜 r) = (r : ℂ) := by
  rw [RCLike.map_apply, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re, RCLike.ofReal_im]; simp

private theorem rclikeMap_I_of_im_eq_one {𝕜 : Type*} [RCLike 𝕜]
    (h1 : RCLike.im (RCLike.I : 𝕜) = 1) : RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) = Complex.I := by
  rw [RCLike.map_apply, RCLike.I_re, h1]; simp

private theorem rclike_I_mul_I {𝕜 : Type*} [RCLike 𝕜] (h1 : RCLike.im (RCLike.I : 𝕜) = 1) :
    (RCLike.I : 𝕜) * RCLike.I = -1 := rclikeMap_injective_local <| by
  have hneg1 : RCLike.map 𝕜 ℂ (-1 : 𝕜) = -1 := by
    apply Complex.ext <;> simp [RCLike.map_apply]
  rw [rclikeMap_mul_local, rclikeMap_I_of_im_eq_one h1, Complex.I_mul_I, hneg1]

private theorem rclikeMap_complexToRCLike {𝕜 : Type*} [RCLike 𝕜] {z : ℂ}
    (hz : (RCLike.I : 𝕜) = 0 → z.im = 0) :
    RCLike.map 𝕜 ℂ (complexToRCLike 𝕜 z) = z := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · have him : z.im = 0 := hz h0
    apply Complex.ext
    · simp [complexToRCLike, h0, RCLike.map_apply, RCLike.real_smul_eq_coe_mul]
    · simp [complexToRCLike, h0, RCLike.map_apply, him]
  · rw [complexToRCLike, map_add, (RCLike.map 𝕜 ℂ).map_smul, (RCLike.map 𝕜 ℂ).map_smul,
      rclikeMap_I_of_im_eq_one h1]
    apply Complex.ext <;> simp [RCLike.map_apply]

private theorem norm_complexToRCLike {𝕜 : Type*} [RCLike 𝕜] {z : ℂ}
    (hz : (RCLike.I : 𝕜) = 0 → z.im = 0) :
    ‖complexToRCLike 𝕜 z‖ = ‖z‖ := by
  rw [← norm_rclikeMap_local, rclikeMap_complexToRCLike hz]

private theorem norm_I_le_one_local (𝕜 : Type*) [RCLike 𝕜] : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · simp [h0]
  · rw [← RCLike.norm_to_complex, RCLike.I_re, h1]; simp

private theorem smoothMap_finset_sum_apply_sd {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    (s : Finset ι) (f : ι → SmoothMap T 𝕜) (x : AddCircle T) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum
    ({ toFun := fun φ : SmoothMap T 𝕜 ↦ φ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      SmoothMap T 𝕜 →+ 𝕜) f s

private theorem tsum_mul_sq_le_sq_mul_sq_local {a b : ℤ → ℝ}
    (ha : Summable fun ξ ↦ a ξ ^ 2) (hb : Summable fun ξ ↦ b ξ ^ 2)
    (hab : Summable fun ξ ↦ a ξ * b ξ) :
    (∑' ξ : ℤ, a ξ * b ξ) ^ 2 ≤ (∑' ξ : ℤ, a ξ ^ 2) * ∑' ξ : ℤ, b ξ ^ 2 :=
  le_of_tendsto_of_tendsto (hab.hasSum.pow 2) (Tendsto.mul ha.hasSum hb.hasSum)
    (Eventually.of_forall fun s ↦ Finset.sum_mul_sq_le_sq_mul_sq s a b)

private theorem fourierCoeff_const_mul_continuous {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}
    (c : ℂ) (ξ : ℤ) : fourierCoeff (fun x ↦ c * f x) ξ = c * fourierCoeff f ξ := by
  simp only [fourierCoeff, smul_eq_mul, ← integral_const_mul]
  congr 1 with x; ring

private theorem fourierCoeff_add_continuous {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}
    (hf : Continuous f) (hg : Continuous g) (ξ : ℤ) :
    fourierCoeff (fun x ↦ f x + g x) ξ = fourierCoeff f ξ + fourierCoeff g ξ := by
  have hi1 : Integrable (fun x : AddCircle T ↦ fourier (-ξ) x • f x) haarAddCircle :=
    ((fourier (-ξ)).continuous.smul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun x : AddCircle T ↦ fourier (-ξ) x • g x) haarAddCircle :=
    ((fourier (-ξ)).continuous.smul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [fourierCoeff]
  simp_rw [smul_add]
  exact integral_add hi1 hi2

private theorem fourierCoeff_sub_continuous {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}
    (hf : Continuous f) (hg : Continuous g) (ξ : ℤ) :
    fourierCoeff (fun x ↦ f x - g x) ξ = fourierCoeff f ξ - fourierCoeff g ξ := by
  have hi1 : Integrable (fun x : AddCircle T ↦ fourier (-ξ) x • f x) haarAddCircle :=
    ((fourier (-ξ)).continuous.smul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun x : AddCircle T ↦ fourier (-ξ) x • g x) haarAddCircle :=
    ((fourier (-ξ)).continuous.smul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [fourierCoeff]
  simp_rw [smul_sub]
  exact integral_sub hi1 hi2

/-! ### Hilbert inner product on `ZeroMeanHomogeneousSobolev` -/

namespace ZeroMeanHomogeneousSobolev
section HilbertStructure
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)] {s : ℝ}

private theorem inner_toLpSeq_im_eq_zero (hI : (RCLike.I : 𝕜) = 0)
    (u v : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    (⟪toLpSeq u, toLpSeq v⟫_ℂ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [lp.inner_eq_tsum, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
  have hterm : ∀ ξ : ℤ,
      Complex.conjCLE ⟪toLpSeq u ξ, toLpSeq v ξ⟫_ℂ = ⟪toLpSeq u (-ξ), toLpSeq v (-ξ)⟫_ℂ := by
    intro ξ; by_cases hξ : ξ = 0
    · subst hξ; simp
    · have hne : -ξ ≠ 0 := neg_ne_zero.mpr hξ
      simp only [Complex.conjCLE_apply, RCLike.inner_apply, toLpSeq_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hξ, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        Int.cast_neg, abs_neg]
      rw [distribFourierCoeffRCLike_neg_of_I_eq_zero hI u.toDist ξ,
        distribFourierCoeffRCLike_neg_of_I_eq_zero hI v.toDist ξ]
      simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  simp_rw [hterm]
  exact (Equiv.neg ℤ).tsum_eq fun ξ ↦ ⟪toLpSeq u ξ, toLpSeq v ξ⟫_ℂ

/-- Canonical inner product on `ZeroMeanHomogeneousSobolev T 𝕜 s`. -/
instance instInner : Inner 𝕜 (ZeroMeanHomogeneousSobolev T 𝕜 s) where
  inner u v :=
    (⟪toLpSeq u, toLpSeq v⟫_ℂ).re • (1 : 𝕜) +
      (⟪toLpSeq u, toLpSeq v⟫_ℂ).im • (RCLike.I : 𝕜)

private theorem inner_def_local (u v : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    ⟪u, v⟫_𝕜 = complexToRCLike 𝕜 ⟪toLpSeq u, toLpSeq v⟫_ℂ := by rfl

private theorem rclikeMap_inner (u v : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    RCLike.map 𝕜 ℂ ⟪u, v⟫_𝕜 = ⟪toLpSeq u, toLpSeq v⟫_ℂ := by
  rw [inner_def_local]
  exact rclikeMap_complexToRCLike fun h0 ↦ inner_toLpSeq_im_eq_zero h0 u v

/-- Hilbert space structure on `ZeroMeanHomogeneousSobolev T 𝕜 s` over `𝕜`. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (ZeroMeanHomogeneousSobolev T 𝕜 s) where
  norm_sq_eq_re_inner u := by
    have h1 : ‖u‖ ^ 2 = RCLike.re ⟪toLpSeq u, toLpSeq u⟫_ℂ := by
      change ‖toLpSeq u‖ ^ 2 = _
      exact norm_sq_eq_re_inner (toLpSeq u)
    rw [inner_def_local]
    exact h1.trans (re_complexToRCLike 𝕜 _).symm
  conj_inner_symm u v := by
    apply rclikeMap_injective_local
    rw [rclikeMap_star, rclikeMap_inner, rclikeMap_inner, inner_conj_symm]
  add_left u v w := by
    apply rclikeMap_injective_local
    rw [map_add, rclikeMap_inner, rclikeMap_inner, rclikeMap_inner, map_add, inner_add_left]
  smul_left u v c := by
    apply rclikeMap_injective_local
    rw [rclikeMap_inner, toLpSeq_smul, inner_smul_left, rclikeMap_mul_local, rclikeMap_star,
      rclikeMap_inner]

/-- Fourier inner product formula
$\langle u, v \rangle_{\dot{H}^s} = \sum_{\xi \neq 0} |\xi|^{2s} \overline{\widehat{u}(\xi)}
\widehat{v}(\xi)$ via `RCLike.map 𝕜 ℂ`. -/
theorem inner_eq_tsum (u v : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    RCLike.map 𝕜 ℂ ⟪u, v⟫_𝕜 =
      ∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else
        ((|(ξ : ℝ)| ^ (2 * s) : ℝ) : ℂ) *
          starRingEnd ℂ (distribFourierCoeffRCLike u.toDist ξ) *
          distribFourierCoeffRCLike v.toDist ξ := by
  rw [rclikeMap_inner, lp.inner_eq_tsum]
  refine tsum_congr fun ξ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hpos : 0 < |(ξ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ)
    have hrp : |(ξ : ℝ)| ^ s * |(ξ : ℝ)| ^ s = |(ξ : ℝ)| ^ (2 * s) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    simp only [toLpSeq_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hξ, RCLike.inner_apply,
      map_mul, Complex.conj_ofReal]
    rw [show (|(ξ : ℝ)| ^ (2 * s) : ℝ) = |(ξ : ℝ)| ^ s * |(ξ : ℝ)| ^ s from hrp.symm]
    push_cast; ring

end HilbertStructure
end ZeroMeanHomogeneousSobolev

/-! ### Continuous smooth Fourier multiplier operator on `SmoothMap T 𝕜` -/

namespace SmoothMap
section HomMultiplier
variable {T : ℝ} [hT : Fact (0 < T)]

private def homMultiplierPartialSum (r : ℝ) (N : ℕ) (φ : SmoothMap T ℂ) : SmoothMap T ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
    (if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) n) •
      fourierChar T n

private theorem smoothSeminorm_homMultiplierPartialSum_term_le (r : ℝ) (k : ℕ)
    (φ : SmoothMap T ℂ) (n : ℤ) :
    smoothSeminorm T ℂ k
        ((if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) n) •
          fourierChar T n) ≤
      ((T / (2 * Real.pi)) ^ (Nat.ceil (max 0 r) + 2) *
          smoothSeminorm T ℂ (k + (Nat.ceil (max 0 r) + 2)) φ) *
        (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) := by
  let k0 : ℕ := Nat.ceil (max 0 r)
  let m : ℕ := k0 + 2
  by_cases hn : n = 0
  · subst hn; simp
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hrm : r ≤ (k0 : ℝ) := (le_max_right 0 r).trans (Nat.le_ceil _)
    have hrpow : |(n : ℝ)| ^ r ≤ |(n : ℝ)| ^ k0 := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le h1n hrm
    have hdec := pow_mul_norm_fourierCoeff_le (k + m) φ n
    have hTpos : 0 < T := hT.out
    have hfac : 0 < (2 * Real.pi / T) ^ (k + m) := by positivity
    have hf_le : ‖fourierCoeff (⇑φ) n‖ ≤
        (T / (2 * Real.pi)) ^ (k + m) * smoothSeminorm T ℂ (k + m) φ / |(n : ℝ)| ^ (k + m) := by
      rw [le_div_iff₀ (pow_pos hnpos _)]
      have h1 : (2 * Real.pi / T) ^ (k + m) *
          (|(n : ℝ)| ^ (k + m) * ‖fourierCoeff (⇑φ) n‖) ≤ smoothSeminorm T ℂ (k + m) φ := by
        rw [← mul_assoc, ← mul_pow]; convert hdec using 2; ring
      have h2 := (le_div_iff₀' hfac).mpr h1
      rw [mul_comm (|(n : ℝ)| ^ (k + m))] at h2
      refine h2.trans_eq ?_
      rw [div_pow, div_div_eq_mul_div, div_pow]; ring
    have hterm_eq :
        smoothSeminorm T ℂ k
          ((if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) n) •
            fourierChar T n) =
          |(n : ℝ)| ^ r * ‖fourierCoeff (⇑φ) n‖ * (2 * Real.pi * |(n : ℝ)| / T) ^ k := by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, map_smul_eq_mul,
        smoothSeminorm_fourierChar, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    rw [hterm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hkm : |(n : ℝ)| ^ (k + m) = |(n : ℝ)| ^ k * |(n : ℝ)| ^ k0 * (n : ℝ) ^ 2 := by
      rw [show k + m = k + k0 + 2 by dsimp [m]; omega, pow_add, pow_add, sq_abs (n : ℝ)]
    have hTkm : (T / (2 * Real.pi)) ^ (k + m) * (2 * Real.pi * |(n : ℝ)| / T) ^ k =
        (T / (2 * Real.pi)) ^ m * |(n : ℝ)| ^ k := by
      rw [pow_add, mul_comm ((T / (2 * Real.pi)) ^ k) ((T / (2 * Real.pi)) ^ m),
        show 2 * Real.pi * |(n : ℝ)| / T = (2 * Real.pi / T) * |(n : ℝ)| by ring,
        mul_pow, mul_assoc _ ((T / (2 * Real.pi)) ^ k),
        ← mul_assoc ((T / (2 * Real.pi)) ^ k) ((2 * Real.pi / T) ^ k), ← mul_pow]
      have h1 : (T / (2 * Real.pi)) * (2 * Real.pi / T) = 1 := by
        field_simp [hTpos.ne', Real.pi_pos.ne']
      rw [h1, one_pow, one_mul]
    calc |(n : ℝ)| ^ r * ‖fourierCoeff (⇑φ) n‖ * (2 * Real.pi * |(n : ℝ)| / T) ^ k
        ≤ |(n : ℝ)| ^ k0 *
            ((T / (2 * Real.pi)) ^ (k + m) * smoothSeminorm T ℂ (k + m) φ /
              |(n : ℝ)| ^ (k + m)) *
            (2 * Real.pi * |(n : ℝ)| / T) ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hrpow hf_le (norm_nonneg _) (by positivity)) (by positivity)
      _ = (|(n : ℝ)| ^ k0 * smoothSeminorm T ℂ (k + m) φ / |(n : ℝ)| ^ (k + m)) *
            ((T / (2 * Real.pi)) ^ (k + m) * (2 * Real.pi * |(n : ℝ)| / T) ^ k) := by ring
      _ = (|(n : ℝ)| ^ k0 * smoothSeminorm T ℂ (k + m) φ /
            (|(n : ℝ)| ^ k * |(n : ℝ)| ^ k0 * (n : ℝ) ^ 2)) *
            ((T / (2 * Real.pi)) ^ m * |(n : ℝ)| ^ k) := by rw [hTkm, hkm]
      _ = (T / (2 * Real.pi)) ^ m * smoothSeminorm T ℂ (k + m) φ * (1 / (n : ℝ) ^ 2) := by
          field_simp [hnpos.ne']

private theorem summable_inv_sq_nonzero :
    Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) :=
  Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
    (fun n ↦ by split_ifs with h <;> simp [h]) (Real.summable_one_div_int_pow.mpr one_lt_two)

private theorem tsum_inv_sq_nonzero_nonneg :
    0 ≤ ∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2 :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

private theorem tendsto_finset_Icc_neg_atTop_sd :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro s
  by_cases hs : s.Nonempty
  · refine ⟨s.sup' hs Int.natAbs, fun N hN k hk ↦ Finset.mem_Icc.mpr ?_⟩
    have hle : (k.natAbs : ℤ) ≤ (N : ℤ) :=
      Int.ofNat_le.mpr ((Finset.le_sup' Int.natAbs hk).trans hN)
    omega
  · exact ⟨0, fun N _ k hk ↦ (hs ⟨k, hk⟩).elim⟩

private theorem smoothSeminorm_sum_le {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    (k : ℕ) (s : Finset ι) (f : ι → SmoothMap T 𝕜) :
    smoothSeminorm T 𝕜 k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, smoothSeminorm T 𝕜 k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add (smoothSeminorm T 𝕜 k) _ _).trans (by gcongr)

private theorem cauchySeq_homMultiplierPartialSum (r : ℝ) (φ : SmoothMap T ℂ) :
    CauchySeq (fun N ↦ homMultiplierPartialSum (T := T) r N φ) := by
  rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, Filter.tendsto_comap_iff]
  change Tendsto (fun p : ℕ × ℕ ↦ homMultiplierPartialSum r p.2 φ -
    homMultiplierPartialSum r p.1 φ) atTop (𝓝 0)
  rw [tendsto_iff_tendsto_smoothSeminorm]
  intro k; simp only [sub_zero]
  set m : ℕ := Nat.ceil (max 0 r) + 2
  set C : ℝ := (T / (2 * Real.pi)) ^ m * smoothSeminorm T ℂ (k + m) φ
  have hTpos : 0 < T := hT.out
  have hC : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg _ _)
  let a : ℤ → ℝ := fun n ↦ if n = 0 then 0 else 1 / (n : ℝ) ^ 2
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n
  have hS_cauchy : CauchySeq S :=
    (summable_inv_sq_nonzero.hasSum.comp tendsto_finset_Icc_neg_atTop_sd).cauchySeq
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hS_cauchy (ε / (C + 1)) (div_pos hε (by positivity))
  rw [Filter.eventually_atTop]
  refine ⟨(N, N), fun p hp ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
  have hdiff_le : ∀ {lo hi : ℕ}, lo ≤ hi → N ≤ lo →
      smoothSeminorm T ℂ k (homMultiplierPartialSum r hi φ - homMultiplierPartialSum r lo φ) <
        ε := fun {lo hi} hlo_hi hN_lo ↦ by
    have hsub : Finset.Icc (-(lo : ℤ)) lo ⊆ Finset.Icc (-(hi : ℤ)) hi := fun x hx ↦ by
      simp only [Finset.mem_Icc] at hx ⊢; omega
    have hsum_diff : homMultiplierPartialSum r hi φ - homMultiplierPartialSum r lo φ =
        ∑ n ∈ Finset.Icc (-(hi : ℤ)) hi \ Finset.Icc (-(lo : ℤ)) lo,
          (if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) n) •
            fourierChar T n := by
      simp only [homMultiplierPartialSum]; rw [← Finset.sum_sdiff_eq_sub hsub]
    have hS_diff : S hi - S lo =
        ∑ n ∈ Finset.Icc (-(hi : ℤ)) hi \ Finset.Icc (-(lo : ℤ)) lo, a n := by
      simp only [S]; rw [← Finset.sum_sdiff_eq_sub hsub]
    have hS_nonneg : 0 ≤ S hi - S lo := by
      rw [hS_diff]; exact Finset.sum_nonneg fun x _ ↦ by dsimp only [a]; split_ifs <;> positivity
    have hbd_cau := hN hi (hN_lo.trans hlo_hi) lo hN_lo
    rw [Real.dist_eq, abs_of_nonneg hS_nonneg] at hbd_cau
    rw [hsum_diff]
    calc smoothSeminorm T ℂ k
          (∑ n ∈ Finset.Icc (-(hi : ℤ)) hi \ Finset.Icc (-(lo : ℤ)) lo,
            (if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) n) •
              fourierChar T n)
        ≤ ∑ n ∈ Finset.Icc (-(hi : ℤ)) hi \ Finset.Icc (-(lo : ℤ)) lo,
            smoothSeminorm T ℂ k
              ((if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) n) •
                fourierChar T n) := smoothSeminorm_sum_le k _ _
      _ ≤ ∑ n ∈ Finset.Icc (-(hi : ℤ)) hi \ Finset.Icc (-(lo : ℤ)) lo, C * a n :=
          Finset.sum_le_sum fun n _ ↦ smoothSeminorm_homMultiplierPartialSum_term_le r k φ n
      _ = C * (S hi - S lo) := by rw [← Finset.mul_sum, ← hS_diff]
      _ ≤ (C + 1) * (S hi - S lo) := by nlinarith
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hbd_cau (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  rcases le_total p.1 p.2 with h12 | h21
  · exact hdiff_le h12 hp.1
  · rw [show homMultiplierPartialSum r p.2 φ - homMultiplierPartialSum r p.1 φ =
        -(homMultiplierPartialSum r p.1 φ - homMultiplierPartialSum r p.2 φ) by ring,
      map_neg_eq_map]
    exact hdiff_le h21 hp.2

private noncomputable def homMultiplierComplex (r : ℝ) (φ : SmoothMap T ℂ) : SmoothMap T ℂ :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_homMultiplierPartialSum r φ))

private theorem tendsto_homMultiplierPartialSum (r : ℝ) (φ : SmoothMap T ℂ) :
    Tendsto (fun N ↦ homMultiplierPartialSum (T := T) r N φ) atTop
      (𝓝 (homMultiplierComplex r φ)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_homMultiplierPartialSum r φ))

private theorem smoothSeminorm_homMultiplierComplex_le (k : ℕ) (r : ℝ) (φ : SmoothMap T ℂ) :
    smoothSeminorm T ℂ k (homMultiplierComplex r φ) ≤
      ((T / (2 * Real.pi)) ^ (Nat.ceil (max 0 r) + 2) *
          ∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) *
        smoothSeminorm T ℂ (k + (Nat.ceil (max 0 r) + 2)) φ := by
  set m : ℕ := Nat.ceil (max 0 r) + 2
  set C : ℝ := (T / (2 * Real.pi)) ^ m * smoothSeminorm T ℂ (k + m) φ
  have hTpos : 0 < T := hT.out
  have hC : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg _ _)
  let a : ℤ → ℝ := fun n ↦ if n = 0 then 0 else 1 / (n : ℝ) ^ 2
  have hpt : ∀ N : ℕ, smoothSeminorm T ℂ k (homMultiplierPartialSum r N φ) ≤
      (T / (2 * Real.pi)) ^ m * (∑' n : ℤ, a n) * smoothSeminorm T ℂ (k + m) φ := fun N ↦ by
    refine (smoothSeminorm_sum_le k _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ ↦
      smoothSeminorm_homMultiplierPartialSum_term_le r k φ n).trans ?_
    rw [← Finset.mul_sum]
    have hsum_le : (∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n) ≤ ∑' n : ℤ, a n :=
      summable_inv_sq_nonzero.sum_le_tsum _ fun x _ ↦ by dsimp only [a]; split_ifs <;> positivity
    calc C * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n
        ≤ C * ∑' n : ℤ, a n := mul_le_mul_of_nonneg_left hsum_le hC
      _ = _ := by dsimp only [C]; ring
  have htend : Tendsto (fun N ↦ smoothSeminorm T ℂ k (homMultiplierPartialSum r N φ)) atTop
      (𝓝 (smoothSeminorm T ℂ k (homMultiplierComplex r φ))) :=
    ((WithSeminorms.continuous_seminorm (withSeminorms_smoothSeminorm T ℂ) k).tendsto _).comp
      (tendsto_homMultiplierPartialSum r φ)
  exact le_of_tendsto htend (Eventually.of_forall hpt)

private theorem homMultiplierComplex_add (r : ℝ) (φ ψ : SmoothMap T ℂ) :
    homMultiplierComplex r (φ + ψ) = homMultiplierComplex r φ + homMultiplierComplex r ψ := by
  have hpart : ∀ N : ℕ, homMultiplierPartialSum (T := T) r N (φ + ψ) =
      homMultiplierPartialSum r N φ + homMultiplierPartialSum r N ψ := fun N ↦ by
    simp only [homMultiplierPartialSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfc : fourierCoeff (⇑(φ + ψ)) n = fourierCoeff (⇑φ) n + fourierCoeff (⇑ψ) n :=
      fourierCoeff_add_continuous φ.continuous ψ.continuous n
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hn, hfc, mul_add, add_smul]
  exact tendsto_nhds_unique (tendsto_homMultiplierPartialSum r (φ + ψ))
    (((tendsto_homMultiplierPartialSum r φ).add
      (tendsto_homMultiplierPartialSum r ψ)).congr fun N ↦ (hpart N).symm)

private theorem homMultiplierComplex_smul (r : ℝ) (c : ℂ) (φ : SmoothMap T ℂ) :
    homMultiplierComplex r (c • φ) = c • homMultiplierComplex r φ := by
  have hpart : ∀ N : ℕ, homMultiplierPartialSum (T := T) r N (c • φ) =
      c • homMultiplierPartialSum r N φ := fun N ↦ by
    simp only [homMultiplierPartialSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfc : fourierCoeff (⇑(c • φ)) n = c * fourierCoeff (⇑φ) n :=
      fourierCoeff_const_mul_continuous c n
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hn, hfc, smul_smul]; rw [mul_left_comm]
  exact tendsto_nhds_unique (tendsto_homMultiplierPartialSum r (c • φ))
    (((tendsto_homMultiplierPartialSum r φ).const_smul c).congr fun N ↦ (hpart N).symm)

private theorem fourierCoeff_homMultiplierComplex (r : ℝ) (φ : SmoothMap T ℂ) (ξ : ℤ) :
    fourierCoeff (⇑(homMultiplierComplex r φ)) ξ =
      if ξ = 0 then 0 else ((|(ξ : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) ξ := by
  have hfc_eq : ∀ ψ : SmoothMap T ℂ,
      fourierCoeff (⇑ψ) ξ = ofSmoothMap (fourierChar T (-ξ)) ψ := fun ψ ↦ by
    rw [ofSmoothMap_apply]; simp only [fourierCoeff, fourierChar_apply, smul_eq_mul]
  have htend : Tendsto (fun N ↦ fourierCoeff (⇑(homMultiplierPartialSum r N φ)) ξ) atTop
      (𝓝 (fourierCoeff (⇑(homMultiplierComplex r φ)) ξ)) := by
    simp_rw [hfc_eq]
    exact ((map_continuous (ofSmoothMap (fourierChar T (-ξ)))).tendsto _).comp
      (tendsto_homMultiplierPartialSum r φ)
  have hev : ∀ᶠ N in atTop,
      fourierCoeff (⇑(homMultiplierPartialSum r N φ)) ξ =
        if ξ = 0 then 0 else ((|(ξ : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) ξ := by
    rw [Filter.eventually_atTop]; refine ⟨ξ.natAbs, fun N hN ↦ ?_⟩
    have hmem : ξ ∈ Finset.Icc (-(N : ℤ)) N := by simp only [Finset.mem_Icc]; omega
    have hterm : ∀ n : ℤ, fourierCoeff
        (⇑(((if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) n) •
          fourierChar T n))) ξ =
        if n = ξ then
          (if ξ = 0 then (0 : ℂ) else ((|(ξ : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑φ) ξ)
        else 0 := fun n ↦ by
      have hfn : (⇑(((if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) *
            fourierCoeff (⇑φ) n) • fourierChar T n)) : AddCircle T → ℂ) =
          fun x ↦ (if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) *
            fourierCoeff (⇑φ) n) * fourier n x :=
        funext fun _ ↦ by simp only [IsSMulApply.smul_apply, fourierChar_apply, smul_eq_mul]
      rw [hfn, fourierCoeff_const_mul_continuous, congr_fun (fourierCoeff_fourier (T := T) n) ξ]
      by_cases hnx : n = ξ
      · subst hnx; simp
      · simp [hnx]
    rw [hfc_eq, homMultiplierPartialSum, map_sum]
    simp_rw [← hfc_eq, hterm]
    exact (Finset.sum_ite_eq' _ _ _).trans (ite_eq_left_iff.mpr fun h ↦ absurd hmem h)
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

private theorem homMultiplierComplex_im_ofReal (r : ℝ) (ψ : SmoothMap T ℝ) :
    (homMultiplierComplex r ψ.ofReal).im = 0 := by
  ext x; simp only [im_apply, zero_apply]
  have him_part : ∀ N : ℕ, ((homMultiplierPartialSum r N ψ.ofReal) x).im = 0 := fun N ↦ by
    refine Complex.conj_eq_iff_im.mp ?_
    simp only [homMultiplierPartialSum]
    have heval : (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑ψ.ofReal) n) •
          fourierChar T n) x =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          (if n = 0 then (0 : ℂ) else ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑ψ.ofReal) n) *
            fourier n x := by
      rw [smoothMap_finset_sum_apply_sd]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hn : n = 0 <;> simp [hn, fourierChar_apply, smul_eq_mul]
    rw [heval]; simp only [map_sum, map_mul]
    have hterm : ∀ n : ℤ,
        (starRingEnd ℂ) (if n = 0 then (0 : ℂ) else
            ((|(n : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑ψ.ofReal) n) *
          (starRingEnd ℂ) (fourier n x) =
          (if -n = 0 then (0 : ℂ) else
            ((|((-n : ℤ) : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (⇑ψ.ofReal) (-n)) *
          fourier (-n) x := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp
      · have hne : -n ≠ 0 := neg_ne_zero.mpr hn
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne, map_mul, Complex.conj_ofReal,
          Int.cast_neg, abs_neg, ← RCLike.star_def, star_fourierCoeff_ofReal, fourier_neg,
          RCLike.star_def]
    simp_rw [hterm]
    exact Finset.sum_equiv (Equiv.neg ℤ)
      (fun n ↦ by simp only [Finset.mem_Icc, Equiv.neg_apply]; omega) (fun _ _ ↦ rfl)
  have h0 : Tendsto (fun N ↦ ‖(homMultiplierPartialSum r N ψ.ofReal -
      homMultiplierComplex r ψ.ofReal) x‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ norm_apply_le_smoothSeminorm_zero
        (homMultiplierPartialSum r N ψ.ofReal - homMultiplierComplex r ψ.ofReal) x)
      ((tendsto_iff_tendsto_smoothSeminorm.mp (tendsto_homMultiplierPartialSum r ψ.ofReal)) 0)
  have hlim : Tendsto (fun N ↦ (homMultiplierPartialSum r N ψ.ofReal x).im) atTop
      (𝓝 ((homMultiplierComplex r ψ.ofReal x).im)) :=
    Complex.continuous_im.tendsto _ |>.comp (tendsto_iff_norm_sub_tendsto_zero.mpr h0)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N ↦ (him_part N).symm)

private noncomputable def homMultiplierReal (r : ℝ) (ψ : SmoothMap T ℝ) : SmoothMap T ℝ :=
  (homMultiplierComplex r ψ.ofReal).re

private theorem ofReal_homMultiplierReal (r : ℝ) (ψ : SmoothMap T ℝ) :
    (homMultiplierReal r ψ).ofReal = homMultiplierComplex r ψ.ofReal := by
  simpa [homMultiplierReal, homMultiplierComplex_im_ofReal,
    show (0 : SmoothMap T ℝ).ofReal = 0 by ext x; simp] using
    ofReal_re_add_I_im (homMultiplierComplex r ψ.ofReal)

private theorem homMultiplierReal_add (r : ℝ) (ψ₁ ψ₂ : SmoothMap T ℝ) :
    homMultiplierReal r (ψ₁ + ψ₂) = homMultiplierReal r ψ₁ + homMultiplierReal r ψ₂ := by
  have h : homMultiplierComplex r (ψ₁ + ψ₂).ofReal =
      homMultiplierComplex r ψ₁.ofReal + homMultiplierComplex r ψ₂.ofReal := by
    rw [show (ψ₁ + ψ₂).ofReal = ψ₁.ofReal + ψ₂.ofReal by ext x; simp, homMultiplierComplex_add]
  ext x
  have hx := congr_arg (fun f : SmoothMap T ℂ ↦ (f x).re) h
  simpa [homMultiplierReal, SmoothMap.re_apply] using hx

private theorem homMultiplierReal_smul (r c : ℝ) (ψ : SmoothMap T ℝ) :
    homMultiplierReal r (c • ψ) = c • homMultiplierReal r ψ := by
  have h : homMultiplierComplex r (c • ψ).ofReal =
      (c : ℂ) • homMultiplierComplex r ψ.ofReal := by
    rw [show (c • ψ).ofReal = (c : ℂ) • ψ.ofReal by ext x; simp, homMultiplierComplex_smul]
  ext x
  have hx := congr_arg (fun f : SmoothMap T ℂ ↦ (f x).re) h
  simpa [homMultiplierReal, SmoothMap.re_apply, RCLike.real_smul_eq_coe_mul] using hx

private theorem smoothSeminorm_homMultiplierReal_le (k : ℕ) (r : ℝ) (ψ : SmoothMap T ℝ) :
    smoothSeminorm T ℝ k (homMultiplierReal r ψ) ≤
      ((T / (2 * Real.pi)) ^ (Nat.ceil (max 0 r) + 2) *
          ∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) *
        smoothSeminorm T ℝ (k + (Nat.ceil (max 0 r) + 2)) ψ := by
  rw [← smoothSeminorm_ofReal (T := T) k (homMultiplierReal r ψ), ofReal_homMultiplierReal,
    ← smoothSeminorm_ofReal (T := T) (k + (Nat.ceil (max 0 r) + 2)) ψ]
  exact smoothSeminorm_homMultiplierComplex_le k r ψ.ofReal

/-- Continuous smooth homogeneous Fourier multiplier operator $M_r$ on `SmoothMap T 𝕜` with
symbol $\lvert \xi \rvert^r$ ($\xi \neq 0$) and $0$ at $\xi = 0$. -/
def homMultiplierCLM {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) : SmoothMap T 𝕜 →L[𝕜] SmoothMap T 𝕜 :=
  let f : SmoothMap T 𝕜 → SmoothMap T 𝕜 := fun φ ↦
    ofRealRCLike 𝕜 (homMultiplierReal r φ.reRCLike) +
      (RCLike.I : 𝕜) • ofRealRCLike 𝕜 (homMultiplierReal r φ.imRCLike)
  have hf_add : ∀ φ ψ, f (φ + ψ) = f φ + f ψ := fun φ ψ ↦ by
    have hre : (φ + ψ).reRCLike = φ.reRCLike + ψ.reRCLike := by ext x; simp
    have him : (φ + ψ).imRCLike = φ.imRCLike + ψ.imRCLike := by ext x; simp
    simp only [f, hre, him, homMultiplierReal_add]; ext x; simp [RCLike.algebraMap_eq_ofReal]; ring
  have hf_smul_real : ∀ (a : ℝ) φ, f (a • φ) = a • f φ := fun a φ ↦ by
    have hre : (a • φ).reRCLike = a • φ.reRCLike := by ext x; simp [RCLike.real_smul_eq_coe_mul]
    have him : (a • φ).imRCLike = a • φ.imRCLike := by ext x; simp [RCLike.real_smul_eq_coe_mul]
    simp only [f, hre, him, homMultiplierReal_smul]
    ext x; simp [RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul]; ring
  have hM0 : homMultiplierReal r 0 = 0 := by
    have h := homMultiplierReal_smul r 0 (0 : SmoothMap T ℝ); simpa using h
  have hf_smul_I : ∀ φ, f ((RCLike.I : 𝕜) • φ) = (RCLike.I : 𝕜) • f φ := fun φ ↦ by
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
    · simp only [f, h0, zero_smul]
      rw [show (0 : SmoothMap T 𝕜).reRCLike = 0 by ext x; simp, hM0]; ext x; simp
    · have him_I : ∀ x : 𝕜, (RCLike.I : 𝕜) * x =
          (-(RCLike.im x) : 𝕜) + (RCLike.re x : 𝕜) * RCLike.I := fun x ↦ by
        conv_lhs => rw [← RCLike.re_add_im x, mul_add]
        rw [show (RCLike.I : 𝕜) * (RCLike.re x : 𝕜) = (RCLike.re x : 𝕜) * RCLike.I by ring,
          show (RCLike.I : 𝕜) * ((RCLike.im x : 𝕜) * RCLike.I) = -(RCLike.im x : 𝕜) by
            rw [mul_left_comm, rclike_I_mul_I h1]; ring]; ring
      have hre : ((RCLike.I : 𝕜) • φ).reRCLike = -φ.imRCLike := by
        ext x; simp only [reRCLike_apply, IsSMulApply.smul_apply, smul_eq_mul,
          IsNegApply.neg_apply, imRCLike_apply, him_I, map_add, map_neg, RCLike.ofReal_re]
        rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, RCLike.I_re, mul_zero, add_zero]
      have him : ((RCLike.I : 𝕜) • φ).imRCLike = φ.reRCLike := by
        ext x; simp only [imRCLike_apply, IsSMulApply.smul_apply, smul_eq_mul, reRCLike_apply,
          him_I, map_add, map_neg, RCLike.ofReal_im, neg_zero, zero_add]
        rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_im, h1, mul_one]
      have hneg : homMultiplierReal r (-φ.imRCLike) = -homMultiplierReal r φ.imRCLike := by
        simpa using homMultiplierReal_smul r (-1 : ℝ) φ.imRCLike
      simp only [f, hre, him, hneg]; ext x
      simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, ofRealRCLike_apply,
        IsNegApply.neg_apply, smul_eq_mul, RCLike.algebraMap_eq_ofReal, map_neg]
      rw [mul_add, ← mul_assoc, rclike_I_mul_I h1]; ring
  let L : SmoothMap T 𝕜 →ₗ[𝕜] SmoothMap T 𝕜 :=
    { toFun := f
      map_add' := hf_add
      map_smul' := fun c φ ↦ by
        dsimp only [RingHom.id_apply]
        conv_lhs => rw [← RCLike.re_add_im c, add_smul, hf_add,
          ← RCLike.real_smul_eq_coe_smul, hf_smul_real, mul_smul,
          ← RCLike.real_smul_eq_coe_smul, hf_smul_real, hf_smul_I]
        conv_rhs => rw [← RCLike.re_add_im c, add_smul, ← RCLike.real_smul_eq_coe_smul, mul_smul,
          ← RCLike.real_smul_eq_coe_smul] }
  let m : ℕ := Nat.ceil (max 0 r) + 2
  let S2 : ℝ := ∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2
  have hS2 : 0 ≤ S2 := tsum_inv_sq_nonzero_nonneg
  have hTpos : 0 < T := hT.out
  let C : ℝ := 2 * ((T / (2 * Real.pi)) ^ m * S2)
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (withSeminorms_smoothSeminorm T 𝕜)
      (withSeminorms_smoothSeminorm T 𝕜) L
      (Seminorm.IsBounded.of_real fun k ↦ ⟨{k + m}, C, fun φ ↦ by
        simp only [Finset.sup_singleton, L, LinearMap.coe_mk, AddHom.coe_mk]
        refine (map_add_le_add (smoothSeminorm T 𝕜 k) _ _).trans ?_
        rw [map_smul_eq_mul]
        have h1 := (smoothSeminorm_ofRealRCLike_le 𝕜 k _).trans
          ((smoothSeminorm_homMultiplierReal_le k r φ.reRCLike).trans
            (mul_le_mul_of_nonneg_left (smoothSeminorm_reRCLike_le (k + m) φ) (by positivity)))
        have h2 := (smoothSeminorm_ofRealRCLike_le 𝕜 k _).trans
          ((smoothSeminorm_homMultiplierReal_le k r φ.imRCLike).trans
            (mul_le_mul_of_nonneg_left (smoothSeminorm_imRCLike_le (k + m) φ) (by positivity)))
        have h2' : ‖(RCLike.I : 𝕜)‖ *
            smoothSeminorm T 𝕜 k (ofRealRCLike 𝕜 (homMultiplierReal r φ.imRCLike)) ≤
            (C / 2) * smoothSeminorm T 𝕜 (k + m) φ :=
          (mul_le_mul (norm_I_le_one_local 𝕜) h2 (apply_nonneg _ _) zero_le_one).trans_eq (by
            dsimp only [C, S2]; ring)
        dsimp only [C, S2] at h1 h2' ⊢; linarith⟩) }

private theorem homMultiplierCLM_def_local {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (φ : SmoothMap T 𝕜) :
    homMultiplierCLM r φ =
      ofRealRCLike 𝕜 (homMultiplierReal r φ.reRCLike) +
        (RCLike.I : 𝕜) • ofRealRCLike 𝕜 (homMultiplierReal r φ.imRCLike) := by rfl

private theorem ext_fourier_smoothMap {𝕜 : Type*} [RCLike 𝕜] {φ ψ : SmoothMap T 𝕜}
    (h : ∀ ξ : ℤ,
      fourierCoeff (fun x ↦ RCLike.map 𝕜 ℂ (φ x)) ξ =
        fourierCoeff (fun x ↦ RCLike.map 𝕜 ℂ (ψ x)) ξ) :
    φ = ψ := by
  refine ofSmoothMap_injective (distribFourierCoeffRCLike_injective (funext fun ξ ↦ ?_))
  rw [distribFourierCoeffRCLike_ofSmoothMap, distribFourierCoeffRCLike_ofSmoothMap, h ξ]

theorem fourierCoeff_homMultiplierCLM {𝕜 : Type*} [RCLike 𝕜] (r : ℝ)
    (φ : SmoothMap T 𝕜) (ξ : ℤ) :
    fourierCoeff (fun x ↦ RCLike.map 𝕜 ℂ (homMultiplierCLM r φ x)) ξ =
      if ξ = 0 then 0 else
        ((|(ξ : ℝ)| ^ r : ℝ) : ℂ) * fourierCoeff (fun x ↦ RCLike.map 𝕜 ℂ (φ x)) ξ := by
  have hfc_re_im : ∀ a b : SmoothMap T ℝ,
      fourierCoeff (fun x ↦ a.ofReal x + RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) * b.ofReal x) ξ =
        fourierCoeff (⇑a.ofReal) ξ +
          RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) * fourierCoeff (⇑b.ofReal) ξ := fun a b ↦ by
    rw [fourierCoeff_add_continuous (f := ⇑a.ofReal)
        (g := fun x ↦ RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) * b.ofReal x)
        a.ofReal.continuous (continuous_const.mul b.ofReal.continuous) ξ,
      fourierCoeff_const_mul_continuous (f := ⇑b.ofReal)]
  have hf_eq : (fun x ↦ RCLike.map 𝕜 ℂ (homMultiplierCLM r φ x)) = fun x ↦
      (homMultiplierReal r φ.reRCLike).ofReal x +
        RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) * (homMultiplierReal r φ.imRCLike).ofReal x :=
    funext fun x ↦ by
      rw [homMultiplierCLM_def_local]
      simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, ofRealRCLike_apply, smul_eq_mul,
        map_add, rclikeMap_mul_local, rclikeMap_algebraMap_local, ofReal_apply]
  have hφ_eq : (fun x ↦ RCLike.map 𝕜 ℂ (φ x)) = fun x ↦
      φ.reRCLike.ofReal x + RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) * φ.imRCLike.ofReal x :=
    funext fun x ↦ by
      conv_lhs => rw [← ofRealRCLike_re_add_I_im φ]
      simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, ofRealRCLike_apply, smul_eq_mul,
        map_add, rclikeMap_mul_local, rclikeMap_algebraMap_local, ofReal_apply]
  rw [hf_eq, hfc_re_im, hφ_eq, hfc_re_im, ofReal_homMultiplierReal, ofReal_homMultiplierReal,
    fourierCoeff_homMultiplierComplex, fourierCoeff_homMultiplierComplex]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]; ring

@[simp] theorem homMultiplierCLM_const {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (c : 𝕜) :
    homMultiplierCLM r (const T c) = 0 := by
  refine ext_fourier_smoothMap fun ξ ↦ ?_
  rw [fourierCoeff_homMultiplierCLM]
  have hzero :
      fourierCoeff (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ ((0 : SmoothMap T 𝕜) x)) ξ = 0 := by
    simp [fourierCoeff]
  rw [hzero]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
    have hconst : (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ (const T c x)) =
        fun _ ↦ RCLike.map 𝕜 ℂ c := funext fun _ ↦ by simp
    have h0 : fourierCoeff (fun _ : AddCircle T ↦ RCLike.map 𝕜 ℂ c) ξ = 0 := by
      simpa [hξ] using congr_fun (fourierCoeff_const (T := T) (RCLike.map 𝕜 ℂ c)) ξ
    rw [hconst, h0, mul_zero]

@[simp] theorem homMultiplierCLM_one {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    homMultiplierCLM r (1 : SmoothMap T 𝕜) = 0 := by
  rw [show (1 : SmoothMap T 𝕜) = const T 1 by ext x; simp, homMultiplierCLM_const]

theorem homMultiplierCLM_comp {𝕜 : Type*} [RCLike 𝕜] (r₁ r₂ : ℝ) (φ : SmoothMap T 𝕜) :
    homMultiplierCLM r₁ (homMultiplierCLM r₂ φ) = homMultiplierCLM (r₁ + r₂) φ := by
  refine ext_fourier_smoothMap fun ξ ↦ ?_
  rw [fourierCoeff_homMultiplierCLM, fourierCoeff_homMultiplierCLM, fourierCoeff_homMultiplierCLM]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hpos : 0 < |(ξ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ)
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpos]

theorem homMultiplierCLM_zero {𝕜 : Type*} [RCLike 𝕜] (φ : SmoothMap T 𝕜) :
    homMultiplierCLM 0 φ = φ - const T (∫ x, φ x ∂haarAddCircle) := by
  refine ext_fourier_smoothMap fun ξ ↦ ?_
  rw [fourierCoeff_homMultiplierCLM]
  have hsub : (fun x : AddCircle T ↦
      RCLike.map 𝕜 ℂ ((φ - const T (∫ y, φ y ∂haarAddCircle)) x)) =
      fun x ↦ RCLike.map 𝕜 ℂ (φ x) - RCLike.map 𝕜 ℂ (∫ y, φ y ∂haarAddCircle) :=
    funext fun x ↦ by simp only [IsSubApply.sub_apply, const_apply, map_sub]
  rw [hsub, fourierCoeff_sub_continuous (f := fun x ↦ RCLike.map 𝕜 ℂ (φ x))
    (g := fun _ ↦ RCLike.map 𝕜 ℂ (∫ y, φ y ∂haarAddCircle))
    ((RCLike.map 𝕜 ℂ).continuous.comp φ.continuous) continuous_const ξ]
  by_cases hξ : ξ = 0
  · subst hξ; simp only [↓reduceIte]
    have h0 : fourierCoeff (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ (φ x)) 0 =
        RCLike.map 𝕜 ℂ (∫ y, φ y ∂haarAddCircle) := by
      simp only [fourierCoeff, neg_zero, fourier_zero, one_smul]
      exact (RCLike.map 𝕜 ℂ).integral_comp_comm φ.integrable
    have hc0 : fourierCoeff (fun _ : AddCircle T ↦ RCLike.map 𝕜 ℂ (∫ y, φ y ∂haarAddCircle)) 0 =
        RCLike.map 𝕜 ℂ (∫ y, φ y ∂haarAddCircle) := by simp [fourierCoeff_const]
    rw [h0, hc0, sub_self]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, Real.rpow_zero, Complex.ofReal_one,
      one_mul]
    have hc : fourierCoeff (fun _ : AddCircle T ↦ RCLike.map 𝕜 ℂ (∫ y, φ y ∂haarAddCircle)) ξ =
        0 := by simpa [hξ] using congr_fun (fourierCoeff_const (T := T) _) ξ
    rw [hc, sub_zero]

private theorem homMultiplierCLM_ofRealRCLike_trig {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (n : ℤ)
    {ψ : SmoothMap T ℝ} {a b : ℂ}
    (hfc : ∀ ξ : ℤ,
      fourierCoeff (fun x ↦ RCLike.map 𝕜 ℂ (ofRealRCLike 𝕜 ψ x)) ξ =
        (if ξ = n then a else 0) + (if ξ = -n then b else 0)) :
    homMultiplierCLM r (ofRealRCLike 𝕜 ψ) =
      (if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ r) • ofRealRCLike 𝕜 ψ := by
  refine ext_fourier_smoothMap fun ξ ↦ ?_
  rw [fourierCoeff_homMultiplierCLM]
  have hrhs_eq : (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ
      (((if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ r) • ofRealRCLike 𝕜 ψ) x)) =
      fun x ↦ ((if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ r : ℝ) : ℂ) *
        RCLike.map 𝕜 ℂ (ofRealRCLike 𝕜 ψ x) := funext fun x ↦ by
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ite_false, RCLike.real_smul_eq_coe_smul (K := 𝕜), IsSMulApply.smul_apply,
        smul_eq_mul, rclikeMap_mul_local, rclikeMap_algebraMap_local]
  rw [hrhs_eq, fourierCoeff_const_mul_continuous, hfc ξ]
  by_cases hξ : ξ = 0
  · subst hξ; by_cases hn : n = 0
    · subst hn; simp
    · have h0neg : (0 : ℤ) ≠ -n := by omega
      simp [hn, Ne.symm hn, h0neg]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
    by_cases hn1 : ξ = n <;> by_cases hn2 : ξ = -n
    · exact absurd (by omega : ξ = 0) hξ
    · subst hn1; simp [hn2, hξ]
    · subst hn2; simp [hn1, neg_ne_zero.mp hξ]
    · simp [hn1, hn2]

private theorem homMultiplierCLM_ofRealRCLike_cosChar {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (n : ℤ) :
    homMultiplierCLM r (ofRealRCLike 𝕜 (cosChar T n)) =
      (if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ r) • ofRealRCLike 𝕜 (cosChar T n) :=
  homMultiplierCLM_ofRealRCLike_trig r n (a := 1 / 2) (b := 1 / 2) fun ξ ↦ by
    have hc_eq : (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ (ofRealRCLike 𝕜 (cosChar T n) x)) =
        fun x ↦ (1 / 2 : ℂ) * fourier n x + (1 / 2 : ℂ) * fourier (-n) x := funext fun x ↦ by
      simp only [ofRealRCLike_apply, rclikeMap_algebraMap_local]
      have hp := congr_arg (· x) (ofReal_cosChar_add_I_sinChar T n)
      have hm := congr_arg (· x) (ofReal_cosChar_sub_I_sinChar T n)
      simp only [IsAddApply.add_apply, IsSubApply.sub_apply, IsSMulApply.smul_apply,
        ofReal_apply, smul_eq_mul, fourierChar_apply] at hp hm
      linear_combination (1 / 2 : ℂ) * (hp + hm)
    rw [hc_eq, fourierCoeff_add_continuous (f := fun x ↦ (1 / 2 : ℂ) * fourier n x)
        (g := fun x ↦ (1 / 2 : ℂ) * fourier (-n) x)
        (continuous_const.mul (fourier n).continuous)
        (continuous_const.mul (fourier (-n)).continuous) ξ,
      fourierCoeff_const_mul_continuous, fourierCoeff_const_mul_continuous,
      congr_fun (fourierCoeff_fourier (T := T) n) ξ,
      congr_fun (fourierCoeff_fourier (T := T) (-n)) ξ]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]

private theorem homMultiplierCLM_ofRealRCLike_sinChar {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (n : ℤ) :
    homMultiplierCLM r (ofRealRCLike 𝕜 (sinChar T n)) =
      (if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ r) • ofRealRCLike 𝕜 (sinChar T n) :=
  homMultiplierCLM_ofRealRCLike_trig r n
    (a := 1 / (2 * Complex.I)) (b := -(1 / (2 * Complex.I))) fun ξ ↦ by
    have hs_eq : (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ (ofRealRCLike 𝕜 (sinChar T n) x)) =
        fun x ↦ (1 / (2 * Complex.I)) * fourier n x +
          (-(1 / (2 * Complex.I))) * fourier (-n) x := funext fun x ↦ by
      simp only [ofRealRCLike_apply, rclikeMap_algebraMap_local]
      have hp := congr_arg (· x) (ofReal_cosChar_add_I_sinChar T n)
      have hm := congr_arg (· x) (ofReal_cosChar_sub_I_sinChar T n)
      simp only [IsAddApply.add_apply, IsSubApply.sub_apply, IsSMulApply.smul_apply,
        ofReal_apply, smul_eq_mul, fourierChar_apply] at hp hm
      have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hI]; linear_combination hp - hm
    rw [hs_eq, fourierCoeff_add_continuous (f := fun x ↦ (1 / (2 * Complex.I)) * fourier n x)
        (g := fun x ↦ (-(1 / (2 * Complex.I))) * fourier (-n) x)
        (continuous_const.mul (fourier n).continuous)
        (continuous_const.mul (fourier (-n)).continuous) ξ,
      fourierCoeff_const_mul_continuous, fourierCoeff_const_mul_continuous,
      congr_fun (fourierCoeff_fourier (T := T) n) ξ,
      congr_fun (fourierCoeff_fourier (T := T) (-n)) ξ]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]

end HomMultiplier
end SmoothMap

/-! ### Riesz isomorphism and $\dot{H}^s_0$–$\dot{H}^{-s}_0$ duality pairing -/

namespace ZeroMeanHomogeneousSobolev
section RieszAndDuality
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]

private def rieszDist {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s) : Distribution T 𝕜 :=
  StrongDual.toWeakDual (u.toDist.toStrongDual.comp (SmoothMap.homMultiplierCLM (2 * s)))

private theorem rieszDist_apply {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (φ : SmoothMap T 𝕜) :
    rieszDist u φ = u.toDist (SmoothMap.homMultiplierCLM (2 * s) φ) := by rfl

private theorem rieszDist_one {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    rieszDist u 1 = 0 := by
  rw [rieszDist_apply, SmoothMap.homMultiplierCLM_one, map_zero]

private theorem distribFourierCoeffRCLike_rieszDist {s : ℝ}
    (u : ZeroMeanHomogeneousSobolev T 𝕜 s) (ξ : ℤ) :
    distribFourierCoeffRCLike (rieszDist u) ξ =
      if ξ = 0 then 0 else ((|(ξ : ℝ)| ^ (2 * s) : ℝ) : ℂ) *
        distribFourierCoeffRCLike u.toDist ξ := by
  have hreal : ∀ (r : ℝ) (φ : SmoothMap T 𝕜),
      RCLike.map 𝕜 ℂ (u.toDist (r • φ)) = (r : ℂ) * RCLike.map 𝕜 ℂ (u.toDist φ) := fun r φ ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, smul_eq_mul, rclikeMap_mul_local,
      rclikeMap_algebraMap_local]
  rw [distribFourierCoeffRCLike_def, rieszDist_apply, rieszDist_apply,
    SmoothMap.homMultiplierCLM_ofRealRCLike_cosChar,
    SmoothMap.homMultiplierCLM_ofRealRCLike_sinChar, hreal, hreal]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, distribFourierCoeffRCLike_def]; ring

private theorem homogeneousSobolevNorm_rieszDist {s : ℝ}
    (u : ZeroMeanHomogeneousSobolev T 𝕜 s) :
    homogeneousSobolevNorm (-s) (rieszDist u) = homogeneousSobolevNorm s u.toDist := by
  rw [homogeneousSobolevNorm_def, homogeneousSobolevNorm_def]
  congr 1
  rw [homogeneousSobolevSqNorm_def, homogeneousSobolevSqNorm_def]
  refine tsum_congr fun ξ ↦ ?_
  rw [distribFourierCoeffRCLike_rieszDist]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hpos : 0 < |(ξ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ)
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_pow,
      ← Real.rpow_natCast (|(ξ : ℝ)| ^ (2 * s)) 2, ← Real.rpow_mul hpos.le, ← mul_assoc,
      ← Real.rpow_add hpos]
    congr 2; ring_nf

private def rieszMap (s₁ s₂ : ℝ) (h : s₁ + s₂ = 0)
    (u : ZeroMeanHomogeneousSobolev T 𝕜 s₁) : ZeroMeanHomogeneousSobolev T 𝕜 s₂ where
  toDist := rieszDist u
  zero_mean := rieszDist_one u
  mem := by
    have hmem := u.mem
    rw [memHomogeneousSobolev_iff] at hmem ⊢
    refine hmem.congr fun ξ ↦ ?_
    rw [distribFourierCoeffRCLike_rieszDist]
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · have hpos : 0 < |(ξ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ)
      have hs2 : s₂ = -s₁ := by linarith
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_pow,
        ← Real.rpow_natCast (|(ξ : ℝ)| ^ (2 * s₁)) 2, ← Real.rpow_mul hpos.le, ← mul_assoc,
        ← Real.rpow_add hpos, hs2]
      congr 2; ring_nf

/-- Isometric $\mathbb{K}$-linear Riesz isomorphism
$\dot{H}^s_0(\mathbb{T}_T, \mathbb{K}) \simeq \dot{H}^{-s}_0(\mathbb{T}_T, \mathbb{K})$
given by $(R_s u)(\varphi) = u(M_{2s}\varphi)$. -/
def rieszEquiv (s : ℝ) :
    ZeroMeanHomogeneousSobolev T 𝕜 s ≃ₗᵢ[𝕜] ZeroMeanHomogeneousSobolev T 𝕜 (-s) :=
  LinearIsometryEquiv.mk
    { toFun := rieszMap s (-s) (add_neg_cancel s)
      invFun := rieszMap (-s) s (neg_add_cancel s)
      left_inv := fun u ↦ ext <| Distribution.ext fun φ ↦ by
        change rieszDist (rieszMap s (-s) (add_neg_cancel s) u) φ = u.toDist φ
        rw [rieszDist_apply]
        have hcomp : SmoothMap.homMultiplierCLM (2 * s) (SmoothMap.homMultiplierCLM (2 * (-s)) φ) =
            SmoothMap.homMultiplierCLM 0 φ := by
          rw [SmoothMap.homMultiplierCLM_comp, show 2 * s + 2 * (-s) = 0 by ring]
        change u.toDist (SmoothMap.homMultiplierCLM (2 * s)
          (SmoothMap.homMultiplierCLM (2 * (-s)) φ)) = u.toDist φ
        rw [hcomp, SmoothMap.homMultiplierCLM_zero, map_sub,
          show SmoothMap.const T (∫ x, φ x ∂haarAddCircle) =
            (∫ x, φ x ∂haarAddCircle) • (1 : SmoothMap T 𝕜) by ext x; simp,
          map_smul, u.zero_mean, smul_zero, sub_zero]
      right_inv := fun v ↦ ext <| Distribution.ext fun φ ↦ by
        change rieszDist (rieszMap (-s) s (neg_add_cancel s) v) φ = v.toDist φ
        rw [rieszDist_apply]
        have hcomp : SmoothMap.homMultiplierCLM (2 * (-s)) (SmoothMap.homMultiplierCLM (2 * s) φ) =
            SmoothMap.homMultiplierCLM 0 φ := by
          rw [SmoothMap.homMultiplierCLM_comp, show 2 * (-s) + 2 * s = 0 by ring]
        change v.toDist (SmoothMap.homMultiplierCLM (2 * (-s))
          (SmoothMap.homMultiplierCLM (2 * s) φ)) = v.toDist φ
        rw [hcomp, SmoothMap.homMultiplierCLM_zero, map_sub,
          show SmoothMap.const T (∫ x, φ x ∂haarAddCircle) =
            (∫ x, φ x ∂haarAddCircle) • (1 : SmoothMap T 𝕜) by ext x; simp,
          map_smul, v.zero_mean, smul_zero, sub_zero]
      map_add' := fun u₁ u₂ ↦ ext <| Distribution.ext fun φ ↦ by
        change rieszDist (u₁ + u₂) φ = rieszDist u₁ φ + rieszDist u₂ φ
        simp [rieszDist_apply, Distribution.add_apply]
      map_smul' := fun c u ↦ ext <| Distribution.ext fun φ ↦ by
        change rieszDist (c • u) φ = c • rieszDist u φ
        simp [rieszDist_apply, Distribution.smul_apply] }
    fun u ↦ by
      rw [norm_eq, norm_eq]
      exact homogeneousSobolevNorm_rieszDist u

@[simp] theorem rieszEquiv_toDist_apply (s : ℝ) (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (φ : SmoothMap T 𝕜) :
    (rieszEquiv s u).toDist φ = u.toDist (SmoothMap.homMultiplierCLM (2 * s) φ) := by rfl

@[simp] theorem distribFourierCoeffRCLike_rieszEquiv (s : ℝ)
    (u : ZeroMeanHomogeneousSobolev T 𝕜 s) (ξ : ℤ) :
    distribFourierCoeffRCLike (rieszEquiv s u).toDist ξ =
      if ξ = 0 then 0 else ((|(ξ : ℝ)| ^ (2 * s) : ℝ) : ℂ) *
        distribFourierCoeffRCLike u.toDist ξ :=
  distribFourierCoeffRCLike_rieszDist u ξ

/-! ### Bilinear duality pairing and $L^2$ / $L^1$ embeddings -/

private def dualPairingComplex {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (v : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) : ℂ :=
  ∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else
    distribFourierCoeffRCLike u.toDist ξ * distribFourierCoeffRCLike v.toDist (-ξ)

private theorem summable_norm_sq_toLpSeq {r : ℝ} (w : ZeroMeanHomogeneousSobolev T 𝕜 r) :
    Summable fun ξ : ℤ ↦ ‖toLpSeq w ξ‖ ^ 2 := by
  have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (toLpSeq w).2
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private theorem tsum_norm_sq_toLpSeq {r : ℝ} (w : ZeroMeanHomogeneousSobolev T 𝕜 r) :
    ∑' ξ : ℤ, ‖toLpSeq w ξ‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [norm_eq, homogeneousSobolevNorm_sq, homogeneousSobolevSqNorm_def]
  refine tsum_congr fun ξ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [toLpSeq_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hξ, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r), mul_pow,
      ← Real.rpow_natCast (|(ξ : ℝ)| ^ r) 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 2; ring

private theorem dualPairing_term_norm_eq {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (v : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) (ξ : ℤ) :
    ‖if ξ = 0 then (0 : ℂ) else
      distribFourierCoeffRCLike u.toDist ξ * distribFourierCoeffRCLike v.toDist (-ξ)‖ =
      ‖toLpSeq u ξ‖ * ‖toLpSeq v (-ξ)‖ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hne : -ξ ≠ 0 := neg_ne_zero.mpr hξ
    have hpos : 0 < |(ξ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, toLpSeq_apply, toLpSeq_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hξ, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Int.cast_neg, abs_neg]
    calc ‖distribFourierCoeffRCLike u.toDist ξ‖ * ‖distribFourierCoeffRCLike v.toDist (-ξ)‖
        = (|(ξ : ℝ)| ^ s * |(ξ : ℝ)| ^ (-s)) *
            (‖distribFourierCoeffRCLike u.toDist ξ‖ *
              ‖distribFourierCoeffRCLike v.toDist (-ξ)‖) := by
          rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = _ := by ring

private theorem summable_dualPairingComplex {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (v : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℂ) else
      distribFourierCoeffRCLike u.toDist ξ * distribFourierCoeffRCLike v.toDist (-ξ) := by
  refine Summable.of_norm ?_
  have ha := summable_norm_sq_toLpSeq u
  have hb : Summable fun ξ : ℤ ↦ ‖toLpSeq v (-ξ)‖ ^ 2 :=
    (Equiv.neg ℤ).summable_iff.mpr (summable_norm_sq_toLpSeq v)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_)
    ((ha.add hb).mul_left (1 / 2))
  rw [dualPairing_term_norm_eq]
  nlinarith [sq_nonneg (‖toLpSeq u ξ‖ - ‖toLpSeq v (-ξ)‖)]

private theorem norm_dualPairingComplex_le {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (v : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    ‖dualPairingComplex u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsumm := summable_dualPairingComplex u v
  have ha := summable_norm_sq_toLpSeq u
  have hb : Summable fun ξ : ℤ ↦ ‖toLpSeq v (-ξ)‖ ^ 2 :=
    (Equiv.neg ℤ).summable_iff.mpr (summable_norm_sq_toLpSeq v)
  have hab : Summable fun ξ : ℤ ↦ ‖toLpSeq u ξ‖ * ‖toLpSeq v (-ξ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun ξ ↦ by nlinarith [sq_nonneg (‖toLpSeq u ξ‖ - ‖toLpSeq v (-ξ)‖)])
      ((ha.add hb).mul_left (1 / 2))
  have hcs := tsum_mul_sq_le_sq_mul_sq_local ha hb hab
  have ha_sq : ∑' ξ : ℤ, ‖toLpSeq u ξ‖ ^ 2 = ‖u‖ ^ 2 := tsum_norm_sq_toLpSeq u
  have hb_sq : ∑' ξ : ℤ, ‖toLpSeq v (-ξ)‖ ^ 2 = ‖v‖ ^ 2 :=
    ((Equiv.neg ℤ).tsum_eq fun ξ : ℤ ↦ ‖toLpSeq v ξ‖ ^ 2).trans (tsum_norm_sq_toLpSeq v)
  rw [ha_sq, hb_sq] at hcs
  have hsqrt := (Real.sqrt_le_sqrt hcs).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)])
  rw [Real.sqrt_sq (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsqrt
  exact (norm_tsum_le_tsum_norm hsumm.norm).trans
    ((tsum_congr (dualPairing_term_norm_eq u v)).le.trans hsqrt)

private theorem dualPairingComplex_im_eq_zero (hI : (RCLike.I : 𝕜) = 0) {s : ℝ}
    (u : ZeroMeanHomogeneousSobolev T 𝕜 s) (v : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    (dualPairingComplex u v).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [dualPairingComplex, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
  have hterm : ∀ ξ : ℤ,
      Complex.conjCLE (if ξ = 0 then (0 : ℂ) else
        distribFourierCoeffRCLike u.toDist ξ * distribFourierCoeffRCLike v.toDist (-ξ)) =
        if -ξ = 0 then (0 : ℂ) else
          distribFourierCoeffRCLike u.toDist (-ξ) * distribFourierCoeffRCLike v.toDist (-(-ξ)) := by
    intro ξ; by_cases hξ : ξ = 0
    · subst hξ; simp
    · have hne : -ξ ≠ 0 := neg_ne_zero.mpr hξ
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        Complex.conjCLE_apply, map_mul, ← distribFourierCoeffRCLike_neg_of_I_eq_zero hI,
        ← distribFourierCoeffRCLike_neg_of_I_eq_zero hI, neg_neg]
  simp_rw [hterm]
  exact (Equiv.neg ℤ).tsum_eq fun ξ : ℤ ↦ if ξ = 0 then (0 : ℂ) else
    distribFourierCoeffRCLike u.toDist ξ * distribFourierCoeffRCLike v.toDist (-ξ)

/-- Continuous $\mathbb{K}$-bilinear duality pairing
$\langle u, v \rangle_{\dot{H}^s, \dot{H}^{-s}} =
\sum_{\xi \neq 0} \widehat{u}(\xi)\widehat{v}(-\xi)$
between $\dot{H}^s_0(\mathbb{T}_T, \mathbb{K})$ and $\dot{H}^{-s}_0(\mathbb{T}_T, \mathbb{K})$. -/
def dualPairing {s : ℝ} :
    ZeroMeanHomogeneousSobolev T 𝕜 s →L[𝕜] ZeroMeanHomogeneousSobolev T 𝕜 (-s) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun u v ↦ complexToRCLike 𝕜 (dualPairingComplex u v))
      (fun u₁ u₂ v ↦ by
        have h : dualPairingComplex (u₁ + u₂) v =
            dualPairingComplex u₁ v + dualPairingComplex u₂ v := by
          simp only [dualPairingComplex]
          rw [← (summable_dualPairingComplex u₁ v).tsum_add (summable_dualPairingComplex u₂ v)]
          refine tsum_congr fun ξ ↦ ?_
          by_cases hξ : ξ = 0
          · subst hξ; simp
          · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, add_toDist,
              distribFourierCoeffRCLike_add]; ring
        rw [h, complexToRCLike_add])
      (fun c u v ↦ by
        apply rclikeMap_injective_local
        rw [rclikeMap_complexToRCLike (fun h0 ↦ dualPairingComplex_im_eq_zero h0 (c • u) v),
          smul_eq_mul, rclikeMap_mul_local,
          rclikeMap_complexToRCLike (fun h0 ↦ dualPairingComplex_im_eq_zero h0 u v)]
        simp only [dualPairingComplex, ← tsum_mul_left]
        refine tsum_congr fun ξ ↦ ?_
        by_cases hξ : ξ = 0
        · subst hξ; simp
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, smul_toDist,
            distribFourierCoeffRCLike_smul]; ring)
      (fun u v₁ v₂ ↦ by
        have h : dualPairingComplex u (v₁ + v₂) =
            dualPairingComplex u v₁ + dualPairingComplex u v₂ := by
          simp only [dualPairingComplex]
          rw [← (summable_dualPairingComplex u v₁).tsum_add (summable_dualPairingComplex u v₂)]
          refine tsum_congr fun ξ ↦ ?_
          by_cases hξ : ξ = 0
          · subst hξ; simp
          · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, add_toDist,
              distribFourierCoeffRCLike_add]; ring
        rw [h, complexToRCLike_add])
      (fun c u v ↦ by
        apply rclikeMap_injective_local
        rw [rclikeMap_complexToRCLike (fun h0 ↦ dualPairingComplex_im_eq_zero h0 u (c • v)),
          smul_eq_mul, rclikeMap_mul_local,
          rclikeMap_complexToRCLike (fun h0 ↦ dualPairingComplex_im_eq_zero h0 u v)]
        simp only [dualPairingComplex, ← tsum_mul_left]
        refine tsum_congr fun ξ ↦ ?_
        by_cases hξ : ξ = 0
        · subst hξ; simp
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, smul_toDist,
            distribFourierCoeffRCLike_smul]; ring))
    1 fun u v ↦ by
      change ‖complexToRCLike 𝕜 (dualPairingComplex u v)‖ ≤ 1 * ‖u‖ * ‖v‖
      rw [one_mul, norm_complexToRCLike (fun h0 ↦ dualPairingComplex_im_eq_zero h0 u v)]
      exact norm_dualPairingComplex_le u v

theorem dualPairing_eq_tsum {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (v : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    RCLike.map 𝕜 ℂ (dualPairing u v) =
      ∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else
        distribFourierCoeffRCLike u.toDist ξ * distribFourierCoeffRCLike v.toDist (-ξ) := by
  change RCLike.map 𝕜 ℂ (complexToRCLike 𝕜 (dualPairingComplex u v)) = _
  exact rclikeMap_complexToRCLike fun h0 ↦ dualPairingComplex_im_eq_zero h0 u v

/-- Cauchy--Schwarz bound $|\langle u, v \rangle_{\dot{H}^s, \dot{H}^{-s}}| \le
\|u\|_{\dot{H}^s} \|v\|_{\dot{H}^{-s}}$. -/
theorem norm_dualPairing_le {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (v : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    ‖dualPairing u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← norm_rclikeMap_local, dualPairing_eq_tsum]
  exact norm_dualPairingComplex_le u v

/-- Canonical embedding of `meanFreeProj T (ofSmoothMap φ)` into
`ZeroMeanHomogeneousSobolev T 𝕜 s`. -/
def ofSmoothMapMeanFree (s : ℝ) (φ : SmoothMap T 𝕜) : ZeroMeanHomogeneousSobolev T 𝕜 s where
  toDist := meanFreeProj T (ofSmoothMap φ)
  zero_mean := meanFreeProj_apply_one _
  mem := (memHomogeneousSobolev_meanFreeProj s _).mpr (φ.memHomogeneousSobolev s)

@[simp] theorem ofSmoothMapMeanFree_toDist (s : ℝ) (φ : SmoothMap T 𝕜) :
    (ofSmoothMapMeanFree s φ).toDist = meanFreeProj T (ofSmoothMap φ) := by rfl

private theorem summable_distrib_mul_ofReal {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (ψ : SmoothMap T ℝ) :
    Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℂ) else
      distribFourierCoeffRCLike u.toDist ξ * fourierCoeff (⇑ψ.ofReal) (-ξ) := by
  let ψ_mem := ofSmoothMapMeanFree (-s) (SmoothMap.ofRealRCLike 𝕜 ψ)
  have hofR : (fun x : AddCircle T ↦ RCLike.map 𝕜 ℂ (SmoothMap.ofRealRCLike 𝕜 ψ x)) =
      ⇑ψ.ofReal := funext fun x ↦ by
    simp [SmoothMap.ofRealRCLike_apply]
  refine (summable_dualPairingComplex u ψ_mem).congr fun ξ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hne : -ξ ≠ 0 := neg_ne_zero.mpr hξ
    simp only [ψ_mem, ofSmoothMapMeanFree_toDist, distribFourierCoeffRCLike_meanFreeProj,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, distribFourierCoeffRCLike_ofSmoothMap, hofR]

private theorem rclikeMap_eval_ofRealRCLike {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (ψ : SmoothMap T ℝ) :
    RCLike.map 𝕜 ℂ (u.toDist (SmoothMap.ofRealRCLike 𝕜 ψ)) =
      ∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else
        distribFourierCoeffRCLike u.toDist ξ * fourierCoeff (⇑ψ.ofReal) (-ξ) := by
  have hpart : ∀ K : ℕ,
      RCLike.map 𝕜 ℂ (u.toDist (SmoothMap.ofRealRCLike 𝕜 (ψ.realPartialSum K))) =
        ∑ ξ ∈ Finset.Icc (-(K : ℤ)) K, if ξ = 0 then (0 : ℂ) else
          distribFourierCoeffRCLike u.toDist ξ * fourierCoeff (⇑ψ.ofReal) (-ξ) := fun K ↦ by
    rw [SmoothMap.realPartialSum_eq_cosChar_sinChar]
    have hlin : SmoothMap.ofRealRCLike 𝕜 (SmoothMap.const T (fourierCoeff (⇑ψ.ofReal) 0).re +
        ∑ m ∈ Finset.Icc 1 K,
          ((2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re) • SmoothMap.cosChar T m -
            (2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im) • SmoothMap.sinChar T m)) =
        (fourierCoeff (⇑ψ.ofReal) 0).re • (1 : SmoothMap T 𝕜) +
          ∑ m ∈ Finset.Icc 1 K,
            ((2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re) •
                SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T m) -
              (2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im) •
                SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T m)) := by
      ext x
      simp only [IsAddApply.add_apply, SmoothMap.ofRealRCLike_apply, SmoothMap.const_apply,
        IsSMulApply.smul_apply, RCLike.real_smul_eq_coe_mul, SmoothMap.one_apply]
      rw [smoothMap_finset_sum_apply_sd, smoothMap_finset_sum_apply_sd]
      simp only [IsSubApply.sub_apply, IsSMulApply.smul_apply, SmoothMap.ofRealRCLike_apply,
        smul_eq_mul, RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal, map_add, map_sum,
        map_sub, map_mul, map_ofNat, mul_one]
    rw [hlin, map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, u.zero_mean,
      smul_zero, zero_add, map_sum, map_sum]
    have hterm : ∀ m ∈ Finset.Icc 1 K,
        RCLike.map 𝕜 ℂ (u.toDist ((2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re) •
            SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T m) -
          (2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im) •
            SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T m))) =
        distribFourierCoeffRCLike u.toDist (m : ℤ) * fourierCoeff (⇑ψ.ofReal) (-(m : ℤ)) +
          distribFourierCoeffRCLike u.toDist (-(m : ℤ)) *
            fourierCoeff (⇑ψ.ofReal) (-(-(m : ℤ))) := fun m hm ↦ by
      rw [map_sub, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_sub, rclikeMap_mul_local,
        rclikeMap_mul_local, rclikeMap_algebraMap_local, rclikeMap_algebraMap_local,
        (cos_sin_eval_of_distribFourierCoeffRCLike u.toDist (m : ℤ)).1,
        (cos_sin_eval_of_distribFourierCoeffRCLike u.toDist (m : ℤ)).2]
      let w := fourierCoeff (⇑ψ.ofReal) (m : ℤ)
      have hc1 : fourierCoeff (⇑ψ.ofReal) (-(m : ℤ)) = (w.re : ℂ) - Complex.I * (w.im : ℂ) := by
        rw [← SmoothMap.star_fourierCoeff_ofReal, RCLike.star_def]
        apply Complex.ext <;> simp [w]
      have hc2 : fourierCoeff (⇑ψ.ofReal) (-(-(m : ℤ))) = (w.re : ℂ) + Complex.I * (w.im : ℂ) := by
        rw [neg_neg]; apply Complex.ext <;> simp [w]
      have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hinv : (2 * Complex.I : ℂ)⁻¹ = -Complex.I / 2 := by
        field_simp [hI]; rw [Complex.I_sq]; ring
      change ((2 * w.re : ℝ) : ℂ) * _ - ((2 * w.im : ℝ) : ℂ) * _ = _
      rw [hc1, hc2, div_eq_mul_inv, div_eq_mul_inv, hinv]; push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    clear hterm hlin
    induction K with
    | zero => simp
    | succ K ih =>
      have hIcc1 : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem1 : K + 1 ∉ Finset.Icc 1 K := by simp only [Finset.mem_Icc]; omega
      have hIccZ : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
          insert ((K + 1 : ℕ) : ℤ) (insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) K)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn1 : ((K + 1 : ℕ) : ℤ) ∉ insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) K) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hn2 : -((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) K := by
        simp only [Finset.mem_Icc]; omega
      have hpos_ne : ((K + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hneg_ne : -((K + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [hIcc1, Finset.sum_insert hmem1, ih, hIccZ, Finset.sum_insert hn1, Finset.sum_insert hn2,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpos_ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h hneg_ne]; ring
  have htend_lhs : Tendsto (fun K ↦ RCLike.map 𝕜 ℂ
      (u.toDist (SmoothMap.ofRealRCLike 𝕜 (ψ.realPartialSum K)))) atTop
      (𝓝 (RCLike.map 𝕜 ℂ (u.toDist (SmoothMap.ofRealRCLike 𝕜 ψ)))) :=
    ((RCLike.map 𝕜 ℂ).continuous.tendsto _).comp
      (((map_continuous u.toDist).tendsto _).comp
        (((SmoothMap.continuous_ofRealRCLike (T := T) 𝕜).tendsto ψ).comp
          ψ.tendsto_realPartialSum))
  have htend_rhs : Tendsto (fun K : ℕ ↦ ∑ ξ ∈ Finset.Icc (-(K : ℤ)) K,
      if ξ = 0 then (0 : ℂ) else
        distribFourierCoeffRCLike u.toDist ξ * fourierCoeff (⇑ψ.ofReal) (-ξ)) atTop
      (𝓝 (∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else
        distribFourierCoeffRCLike u.toDist ξ * fourierCoeff (⇑ψ.ofReal) (-ξ))) :=
    (summable_distrib_mul_ofReal u ψ).hasSum.comp SmoothMap.tendsto_finset_Icc_neg_atTop_sd
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun K ↦ (hpart K).symm)

/-- Distributional evaluation compatibility $u(\varphi) =
\langle u, \mathbb{P}_{\neq 0} T_\varphi \rangle_{\dot{H}^s, \dot{H}^{-s}}$. -/
theorem toDist_apply_eq_dualPairing {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (φ : SmoothMap T 𝕜) :
    u.toDist φ = dualPairing u (ofSmoothMapMeanFree (-s) φ) := by
  apply rclikeMap_injective_local
  rw [dualPairing_eq_tsum]
  have heq : (∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else distribFourierCoeffRCLike u.toDist ξ *
      distribFourierCoeffRCLike (ofSmoothMapMeanFree (-s) φ).toDist (-ξ)) =
      ∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else distribFourierCoeffRCLike u.toDist ξ *
        fourierCoeff (fun x ↦ RCLike.map 𝕜 ℂ (φ x)) (-ξ) := by
    refine tsum_congr fun ξ ↦ ?_
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · have hne : -ξ ≠ 0 := neg_ne_zero.mpr hξ
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, ofSmoothMapMeanFree_toDist,
        distribFourierCoeffRCLike_meanFreeProj, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        distribFourierCoeffRCLike_ofSmoothMap]
  rw [heq]
  have hfc_split : ∀ ξ : ℤ, fourierCoeff (fun x ↦ RCLike.map 𝕜 ℂ (φ x)) (-ξ) =
      fourierCoeff (⇑φ.reRCLike.ofReal) (-ξ) +
        RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) * fourierCoeff (⇑φ.imRCLike.ofReal) (-ξ) := fun ξ ↦ by
    have hfn : (fun x ↦ RCLike.map 𝕜 ℂ (φ x)) = fun x ↦
        φ.reRCLike.ofReal x + RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) * φ.imRCLike.ofReal x :=
      funext fun x ↦ by
        conv_lhs => rw [← SmoothMap.ofRealRCLike_re_add_I_im φ]
        simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, SmoothMap.ofRealRCLike_apply,
          smul_eq_mul, map_add, rclikeMap_mul_local, rclikeMap_algebraMap_local,
          SmoothMap.ofReal_apply]
    rw [hfn, fourierCoeff_add_continuous (f := ⇑φ.reRCLike.ofReal)
        (g := fun x ↦ RCLike.map 𝕜 ℂ (RCLike.I : 𝕜) * φ.imRCLike.ofReal x)
        φ.reRCLike.ofReal.continuous (continuous_const.mul φ.imRCLike.ofReal.continuous) (-ξ),
      fourierCoeff_const_mul_continuous]
  conv_lhs => rw [← SmoothMap.ofRealRCLike_re_add_I_im φ, map_add, map_smul, smul_eq_mul,
    map_add, rclikeMap_mul_local, rclikeMap_eval_ofRealRCLike u φ.reRCLike,
    rclikeMap_eval_ofRealRCLike u φ.imRCLike]
  rw [← tsum_mul_left, ← (summable_distrib_mul_ofReal u φ.reRCLike).tsum_add
    ((summable_distrib_mul_ofReal u φ.imRCLike).mul_left _)]
  refine tsum_congr fun ξ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, hfc_split]; ring

theorem norm_toDist_apply_le {s : ℝ} (u : ZeroMeanHomogeneousSobolev T 𝕜 s)
    (φ : SmoothMap T 𝕜) :
    ‖u.toDist φ‖ ≤ ‖u‖ * homogeneousSobolevNorm (-s) (ofSmoothMap φ) := by
  rw [toDist_apply_eq_dualPairing]
  refine (norm_dualPairing_le u (ofSmoothMapMeanFree (-s) φ)).trans_eq ?_
  rw [norm_eq, norm_eq, ofSmoothMapMeanFree_toDist, homogeneousSobolevNorm_meanFreeProj]

/-- Mean-free homogeneous Sobolev embedding $\mathbb{P}_{\neq 0} T_f \in \dot{H}^s_0$ for any
integrable function `f` satisfying `MemHomogeneousSobolev s (AddCircle.ofIntegrable f hf)`. -/
def ofIntegrable {s : ℝ} {f : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle)
    (hmem : MemHomogeneousSobolev s (AddCircle.ofIntegrable f hf)) :
    ZeroMeanHomogeneousSobolev T 𝕜 s where
  toDist := meanFreeProj T (AddCircle.ofIntegrable f hf)
  zero_mean := meanFreeProj_apply_one _
  mem := (memHomogeneousSobolev_meanFreeProj s _).mpr hmem

@[simp] theorem ofIntegrable_toDist {s : ℝ} {f : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle)
    (hmem : MemHomogeneousSobolev s (AddCircle.ofIntegrable f hf)) :
    (ofIntegrable hf hmem).toDist = meanFreeProj T (AddCircle.ofIntegrable f hf) := by rfl

theorem integral_mul_eq_dualPairing {s : ℝ} {f : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle)
    (hmem : MemHomogeneousSobolev s (AddCircle.ofIntegrable f hf)) {φ : SmoothMap T 𝕜}
    (hφ0 : ∫ x, φ x ∂haarAddCircle = 0) :
    ∫ x, f x * φ x ∂haarAddCircle =
      dualPairing (ofIntegrable hf hmem) (ofSmoothMapMeanFree (-s) φ) := by
  have heq : ∫ x, f x * φ x ∂haarAddCircle = (ofIntegrable hf hmem).toDist φ := by
    rw [ofIntegrable_toDist, meanFreeProj_apply, hφ0, mul_zero, sub_zero,
      AddCircle.ofIntegrable_apply]
  exact heq.trans (toDist_apply_eq_dualPairing (ofIntegrable hf hmem) φ)

private def ofLpTwoLinear :
    Lp 𝕜 2 (haarAddCircle (T := T)) →ₗ[𝕜] ZeroMeanHomogeneousSobolev T 𝕜 0 where
  toFun f := ofIntegrable ((Lp.memLp f).integrable one_le_two)
    (homogeneousSobolevSqNorm_zero_ofIntegrable (Lp.memLp f)).1
  map_add' f g := ext <| by
    have hf : Integrable (f : AddCircle T → 𝕜) haarAddCircle :=
      (Lp.memLp f).integrable one_le_two
    have hg : Integrable (g : AddCircle T → 𝕜) haarAddCircle :=
      (Lp.memLp g).integrable one_le_two
    have hfg : Integrable ((f + g : Lp 𝕜 2 (haarAddCircle (T := T))) : AddCircle T → 𝕜)
        haarAddCircle := (Lp.memLp (f + g)).integrable one_le_two
    rw [add_toDist, ofIntegrable_toDist, ofIntegrable_toDist, ofIntegrable_toDist,
      AddCircle.ofIntegrable_congr_ae hfg (hf.add hg) (Lp.coeFn_add f g),
      AddCircle.ofIntegrable_add hf hg, meanFreeProj_add]
  map_smul' c f := ext <| by
    dsimp only [RingHom.id_apply]
    have hf : Integrable (f : AddCircle T → 𝕜) haarAddCircle :=
      (Lp.memLp f).integrable one_le_two
    have hcf : Integrable ((c • f : Lp 𝕜 2 (haarAddCircle (T := T))) : AddCircle T → 𝕜)
        haarAddCircle := (Lp.memLp (c • f)).integrable one_le_two
    rw [smul_toDist, ofIntegrable_toDist, ofIntegrable_toDist,
      AddCircle.ofIntegrable_congr_ae hcf (hf.smul c) (Lp.coeFn_smul c f),
      AddCircle.ofIntegrable_smul c hf, meanFreeProj_smul]

private theorem ofLpTwoLinear_apply (f : Lp 𝕜 2 (haarAddCircle (T := T))) :
    ofLpTwoLinear f = ofIntegrable ((Lp.memLp f).integrable one_le_two)
      (homogeneousSobolevSqNorm_zero_ofIntegrable (Lp.memLp f)).1 := by rfl

private theorem norm_ofLpTwoLinear_le (f : Lp 𝕜 2 (haarAddCircle (T := T))) :
    ‖ofLpTwoLinear f‖ ≤ ‖f‖ := by
  rw [norm_eq, ofLpTwoLinear_apply, ofIntegrable_toDist, homogeneousSobolevNorm_meanFreeProj]
  have hsq_le := (homogeneousSobolevNorm_le_L2_of_nonpos (s := 0) le_rfl (Lp.memLp f)).2
  have hL2 : ∫ x, ‖f x‖ ^ 2 ∂haarAddCircle = ‖f‖ ^ 2 := by
    have hin : ⟪f, f⟫_𝕜 = ∫ x, ⟪f x, f x⟫_𝕜 ∂haarAddCircle := L2.inner_def f f
    have hre := congr_arg (RCLike.re (K := 𝕜)) hin
    rw [← norm_sq_eq_re_inner] at hre
    have h_int : Integrable (fun x : AddCircle T ↦ ‖f x‖ ^ 2) haarAddCircle :=
      (Lp.memLp f).norm.integrable_sq
    have h_eq : (fun x : AddCircle T ↦ ⟪f x, f x⟫_𝕜) =
        fun x ↦ RCLike.ofRealCLM (K := 𝕜) (‖f x‖ ^ 2) := funext fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofRealCLM_apply]
    have hcomm : RCLike.re (∫ x, ⟪f x, f x⟫_𝕜 ∂haarAddCircle) =
        ∫ x, RCLike.re (⟪f x, f x⟫_𝕜) ∂haarAddCircle := by
      have hint_K : Integrable (fun x : AddCircle T ↦ ⟪f x, f x⟫_𝕜) haarAddCircle := by
        rw [h_eq]; exact (RCLike.ofRealCLM (K := 𝕜)).integrable_comp h_int
      simpa only [RCLike.reCLM_apply] using
        ((RCLike.reCLM (K := 𝕜)).integral_comp_comm hint_K).symm
    rw [hcomm] at hre
    have h_re_eq : (fun x : AddCircle T ↦ RCLike.re (⟪f x, f x⟫_𝕜)) =
        fun x ↦ ‖f x‖ ^ 2 := funext fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [h_re_eq] at hre
    exact hre.symm
  rw [hL2, Real.sqrt_sq (norm_nonneg f)] at hsq_le
  exact hsq_le

/-- Mean-free continuous linear embedding $L^2(\mathbb{T}_T, \mathbb{K}) \to
\dot{H}^0_0(\mathbb{T}_T, \mathbb{K})$ sending $f$ to $\mathbb{P}_{\neq 0} T_f$. -/
def ofLpTwo : Lp 𝕜 2 (haarAddCircle (T := T)) →L[𝕜] ZeroMeanHomogeneousSobolev T 𝕜 0 :=
  ofLpTwoLinear.mkContinuous 1 fun f ↦ (one_mul ‖f‖).symm ▸ norm_ofLpTwoLinear_le f

theorem norm_ofLpTwo_le (f : Lp 𝕜 2 (haarAddCircle (T := T))) : ‖ofLpTwo f‖ ≤ ‖f‖ :=
  norm_ofLpTwoLinear_le f

/-- Mean-free continuous linear embedding $L^1(\mathbb{T}_T, \mathbb{K}) \to
\dot{H}^{-s}_0(\mathbb{T}_T, \mathbb{K})$ for every `s > 1 / 2`. -/
def l1ToNegSobolevCLM (s : ℝ) (hs : 1 / 2 < s) :
    Lp 𝕜 1 (haarAddCircle (T := T)) →L[𝕜] ZeroMeanHomogeneousSobolev T 𝕜 (-s) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofIntegrable ((Lp.memLp f).integrable le_rfl)
        (memHomogeneousSobolev_neg_of_integrable hs ((Lp.memLp f).integrable le_rfl))
      map_add' := fun f g ↦ ext <| by
        have hf : Integrable (f : AddCircle T → 𝕜) haarAddCircle :=
          (Lp.memLp f).integrable le_rfl
        have hg : Integrable (g : AddCircle T → 𝕜) haarAddCircle :=
          (Lp.memLp g).integrable le_rfl
        have hfg : Integrable ((f + g : Lp 𝕜 1 (haarAddCircle (T := T))) : AddCircle T → 𝕜)
            haarAddCircle := (Lp.memLp (f + g)).integrable le_rfl
        rw [add_toDist, ofIntegrable_toDist, ofIntegrable_toDist, ofIntegrable_toDist,
          AddCircle.ofIntegrable_congr_ae hfg (hf.add hg) (Lp.coeFn_add f g),
          AddCircle.ofIntegrable_add hf hg, meanFreeProj_add]
      map_smul' := fun c f ↦ ext <| by
        dsimp only [RingHom.id_apply]
        have hf : Integrable (f : AddCircle T → 𝕜) haarAddCircle :=
          (Lp.memLp f).integrable le_rfl
        have hcf : Integrable ((c • f : Lp 𝕜 1 (haarAddCircle (T := T))) : AddCircle T → 𝕜)
            haarAddCircle := (Lp.memLp (c • f)).integrable le_rfl
        rw [smul_toDist, ofIntegrable_toDist, ofIntegrable_toDist,
          AddCircle.ofIntegrable_congr_ae hcf (hf.smul c) (Lp.coeFn_smul c f),
          AddCircle.ofIntegrable_smul c hf, meanFreeProj_smul] }
    (Real.sqrt (∑' ξ : ℤ, homWeight (-s) ξ)) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_eq, ofIntegrable_toDist, homogeneousSobolevNorm_meanFreeProj,
        L1.norm_eq_integral_norm f]
      exact homogeneousSobolevNorm_neg_of_integrable_le hs ((Lp.memLp f).integrable le_rfl)

end RieszAndDuality
end ZeroMeanHomogeneousSobolev

end AddCircle
end
