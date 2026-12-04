module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Third- and Fourth-Order Right-Neighborhood Taylor Asymptotic Algebra

Reusable third-order (`HasAsymp3`) and fourth-order (`HasAsymp4`) right-neighborhood asymptotic
expansion calculus at `0⁺` (`𝓝[>] (0 : ℝ)`) for vector-valued functions `ℝ → E`, together with
smooth extraction via Mathlib's `taylor_mean_remainder_bound` / `taylorWithinEval`, algebraic and
analytic combinators (`inv`, `div`, `sqrt`, `sin`, `cos`, `arctan`, `atan2`), and specializations
to `ℝ`, `EuclideanSpace ℝ (Fin 3)`, and `ℍ[ℝ]`.

## Main declarations

* `PaperLib.NumericalAnalysis.HasAsymp3`, `PaperLib.NumericalAnalysis.HasAsymp4`,
  `PaperLib.NumericalAnalysis.hasAsymp3_def`, `PaperLib.NumericalAnalysis.hasAsymp4_def`,
  `PaperLib.NumericalAnalysis.hasAsymp3_iff`, `PaperLib.NumericalAnalysis.hasAsymp4_iff`:
  third- and fourth-order right-sided asymptotic predicates and basic `IsBigO` / limit /
  eventual-sign API.
* `PaperLib.NumericalAnalysis.HasAsymp3.add`, `PaperLib.NumericalAnalysis.HasAsymp3.sub`,
  `PaperLib.NumericalAnalysis.HasAsymp3.neg`, `PaperLib.NumericalAnalysis.HasAsymp3.smul_const`,
  `PaperLib.NumericalAnalysis.HasAsymp3.smul`, `PaperLib.NumericalAnalysis.HasAsymp3.mul`,
  `PaperLib.NumericalAnalysis.HasAsymp3.mul_s`, `PaperLib.NumericalAnalysis.HasAsymp3.smul_s`,
  `PaperLib.NumericalAnalysis.HasAsymp4.div_s`,
  `PaperLib.NumericalAnalysis.HasAsymp4.of_contDiffOn`,
  `PaperLib.NumericalAnalysis.HasAsymp4.of_contDiff`,
  `PaperLib.NumericalAnalysis.HasAsymp4.div_s_of_contDiffOn`: algebraic combinators,
  step-multiplication/division, and extraction from `ContDiffOn` / `ContDiff`.
* `PaperLib.NumericalAnalysis.HasAsymp3.inv`, `PaperLib.NumericalAnalysis.HasAsymp3.div`,
  `PaperLib.NumericalAnalysis.HasAsymp3.inv_smul`, `PaperLib.NumericalAnalysis.HasAsymp3.sqrt`,
  `PaperLib.NumericalAnalysis.HasAsymp3.sin`, `PaperLib.NumericalAnalysis.HasAsymp3.cos`,
  `PaperLib.NumericalAnalysis.HasAsymp3.arctan`, `PaperLib.NumericalAnalysis.atan2`,
  `PaperLib.NumericalAnalysis.atan2_def`, `PaperLib.NumericalAnalysis.cos_atan2`,
  `PaperLib.NumericalAnalysis.sin_atan2`,
  `PaperLib.NumericalAnalysis.atan2_eq_arctan_div_of_pos`,
  `PaperLib.NumericalAnalysis.HasAsymp3.atan2_of_pos`,
  `PaperLib.NumericalAnalysis.HasAsymp3.cos_pi_add_atan2_of_neg`,
  `PaperLib.NumericalAnalysis.HasAsymp3.sin_pi_add_atan2_of_neg`: analytic combinators and
  four-quadrant arctangent asymptotics.
* `PaperLib.NumericalAnalysis.HasAsymp3.of_euclidean_fin3`,
  `PaperLib.NumericalAnalysis.HasAsymp3.euclidean_proj`,
  `PaperLib.NumericalAnalysis.HasAsymp3.inner_fin3`,
  `PaperLib.NumericalAnalysis.HasAsymp3.cross_fin3`,
  `PaperLib.NumericalAnalysis.HasAsymp3.of_quaternion`,
  `PaperLib.NumericalAnalysis.HasAsymp3.quaternion_re`,
  `PaperLib.NumericalAnalysis.HasAsymp3.quaternion_imI`,
  `PaperLib.NumericalAnalysis.HasAsymp3.quaternion_imJ`,
  `PaperLib.NumericalAnalysis.HasAsymp3.quaternion_imK`,
  `PaperLib.NumericalAnalysis.HasAsymp3.quaternion_mul`,
  `PaperLib.NumericalAnalysis.HasAsymp3.quaternion_star`: coordinate, inner-product, cross-product,
  and quaternionic combinators on `EuclideanSpace ℝ (Fin 3)` and `ℍ[ℝ]`.
* `PaperLib.NumericalAnalysis.hasAsymp3_sqrt_one_add`,
  `PaperLib.NumericalAnalysis.hasAsymp3_arctan_two_mul`: concrete nontrivial asymptotic examples.

## References

* R. T. Farouki, *Pythagorean-Hodograph Curves: Algebra and Geometry Inseparable*,
  Springer-Verlag, Berlin, 2008. DOI: `10.1007/978-3-540-73398-0`.
* R. T. Farouki and C. A. Neff, *Hermite interpolation by Pythagorean hodograph quintics*,
  Math. Comp. 64 (1995), 1589–1609. DOI: `10.1090/s0025-5718-1995-1308452-6`.
* R. T. Farouki, C. Giannelli, C. Manni, and A. Sestini, *Identification of spatial PH quintic
  Hermite interpolants with near-optimal shape measures*, Comput. Aided Geom. Design 25 (2008),
  no. 4–5, 274–297. DOI: `10.1016/j.cagd.2007.09.007`.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991. ISBN: `0-07-054236-8`.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Topology Nat Quaternion RealInnerProductSpace Matrix

namespace PaperLib.NumericalAnalysis

/-! ### 1. Core `HasAsymp3` and `HasAsymp4` definitions and basic API -/

section CoreAPI

private lemma isBigO_pow_nhdsGT {m n : ℕ} (hmn : m ≤ n) :
    (fun s : ℝ ↦ s ^ n) =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ m) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg hs.1.le n),
    Real.norm_of_nonneg (pow_nonneg hs.1.le m)]
  exact pow_le_pow_of_le_one hs.1.le hs.2.le hmn

private lemma isBigO_pow_smul_nhdsGT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (hmn : m ≤ n) (c : E) :
    (fun s : ℝ ↦ (s ^ n) • c) =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ m) :=
  have h1 : (fun s : ℝ ↦ (s ^ n) • c) =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ n) :=
    IsBigO.of_bound ‖c‖ (.of_forall fun s ↦ by rw [norm_smul, mul_comm])
  h1.trans (isBigO_pow_nhdsGT hmn)

private lemma tendsto_pow_nhdsGT {n : ℕ} (hn : 0 < n) :
    Tendsto (fun s : ℝ ↦ s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous (fun s : ℝ ↦ s ^ n) := continuous_pow n
  simpa [zero_pow hn.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Third-order right-sided asymptotic expansion at `0⁺`:
`f s = c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃ + O(s ^ 4)` as `s → 0⁺`. -/
def HasAsymp3 (f : ℝ → E) (c₀ c₁ c₂ c₃ : E) : Prop :=
  (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)) =O[𝓝[>] (0 : ℝ)]
    (fun s : ℝ ↦ s ^ 4)

/-- Fourth-order right-sided asymptotic expansion at `0⁺`:
`f s = c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃ + (s ^ 4) • c₄ + O(s ^ 5)` as `s → 0⁺`. -/
def HasAsymp4 (f : ℝ → E) (c₀ c₁ c₂ c₃ c₄ : E) : Prop :=
  (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃ + (s ^ 4) • c₄))
    =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 5)

/-- Definitional unfolding lemma for `HasAsymp3`. -/
theorem hasAsymp3_def (f : ℝ → E) (c₀ c₁ c₂ c₃ : E) :
    HasAsymp3 f c₀ c₁ c₂ c₃ ↔
      (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)) =O[𝓝[>] (0 : ℝ)]
        (fun s : ℝ ↦ s ^ 4) := by
  rw [HasAsymp3]

/-- Definitional unfolding lemma for `HasAsymp4`. -/
theorem hasAsymp4_def (f : ℝ → E) (c₀ c₁ c₂ c₃ c₄ : E) :
    HasAsymp4 f c₀ c₁ c₂ c₃ c₄ ↔
      (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃ + (s ^ 4) • c₄))
        =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 5) := by
  rw [HasAsymp4]

/-- Equivalence characterization of `HasAsymp3`. -/
@[grind =]
theorem hasAsymp3_iff (f : ℝ → E) (c₀ c₁ c₂ c₃ : E) :
    HasAsymp3 f c₀ c₁ c₂ c₃ ↔
      (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)) =O[𝓝[>] (0 : ℝ)]
        (fun s : ℝ ↦ s ^ 4) := by
  rw [HasAsymp3]

/-- Equivalence characterization of `HasAsymp4`. -/
@[grind =]
theorem hasAsymp4_iff (f : ℝ → E) (c₀ c₁ c₂ c₃ c₄ : E) :
    HasAsymp4 f c₀ c₁ c₂ c₃ c₄ ↔
      (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃ + (s ^ 4) • c₄))
        =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 5) := by
  rw [HasAsymp4]

/-- Congruence of `HasAsymp3` under eventual equality along `𝓝[>] (0 : ℝ)`. -/
theorem HasAsymp3.congr_eventuallyEq {f g : ℝ → E} {c₀ c₁ c₂ c₃ : E}
    (hf : HasAsymp3 f c₀ c₁ c₂ c₃) (hfg : f =ᶠ[𝓝[>] (0 : ℝ)] g) :
    HasAsymp3 g c₀ c₁ c₂ c₃ := by
  rw [hasAsymp3_iff] at hf ⊢
  exact hf.congr' (hfg.mono fun s hs ↦ by simp [hs]) .rfl

/-- Congruence of `HasAsymp4` under eventual equality along `𝓝[>] (0 : ℝ)`. -/
theorem HasAsymp4.congr_eventuallyEq {f g : ℝ → E} {c₀ c₁ c₂ c₃ c₄ : E}
    (hf : HasAsymp4 f c₀ c₁ c₂ c₃ c₄) (hfg : f =ᶠ[𝓝[>] (0 : ℝ)] g) :
    HasAsymp4 g c₀ c₁ c₂ c₃ c₄ := by
  rw [hasAsymp4_iff] at hf ⊢
  exact hf.congr' (hfg.mono fun s hs ↦ by simp [hs]) .rfl

private lemma HasAsymp3.repack {f g : ℝ → E} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : E}
    (hf : HasAsymp3 f a₀ a₁ a₂ a₃) (hfg : ∀ s, f s = g s)
    (h0 : a₀ = b₀) (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) :
    HasAsymp3 g b₀ b₁ b₂ b₃ := by
  rw [← h0, ← h1, ← h2, ← h3]
  exact hf.congr_eventuallyEq (.of_forall hfg)

/-- Extract the underlying fourth-order `IsBigO` remainder bound from `HasAsymp3`. -/
theorem HasAsymp3.isBigO_sub {f : ℝ → E} {c₀ c₁ c₂ c₃ : E} (hf : HasAsymp3 f c₀ c₁ c₂ c₃) :
    (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)) =O[𝓝[>] (0 : ℝ)]
      (fun s : ℝ ↦ s ^ 4) :=
  (hasAsymp3_iff f c₀ c₁ c₂ c₃).mp hf

/-- Extract the underlying fifth-order `IsBigO` remainder bound from `HasAsymp4`. -/
theorem HasAsymp4.isBigO_sub {f : ℝ → E} {c₀ c₁ c₂ c₃ c₄ : E}
    (hf : HasAsymp4 f c₀ c₁ c₂ c₃ c₄) :
    (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃ + (s ^ 4) • c₄))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 5) :=
  (hasAsymp4_iff f c₀ c₁ c₂ c₃ c₄).mp hf

/-- If all four expansion coefficients in `HasAsymp3` vanish, then `f = O(s ^ 4)` as `s → 0⁺`. -/
theorem HasAsymp3.isBigO_of_zero {f : ℝ → E} (hf : HasAsymp3 f 0 0 0 0) :
    f =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) := by
  simpa using hf.isBigO_sub

/-- If all five expansion coefficients in `HasAsymp4` vanish, then `f = O(s ^ 5)` as `s → 0⁺`. -/
theorem HasAsymp4.isBigO_of_zero {f : ℝ → E} (hf : HasAsymp4 f 0 0 0 0 0) :
    f =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 5) := by
  simpa using hf.isBigO_sub

/-- A function with `HasAsymp3 f c₀ c₁ c₂ c₃` converges to `c₀` along `𝓝[>] (0 : ℝ)`. -/
theorem HasAsymp3.tendsto_nhdsWithin {f : ℝ → E} {c₀ c₁ c₂ c₃ : E}
    (hf : HasAsymp3 f c₀ c₁ c₂ c₃) : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
  have hrem : Tendsto (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hf.isBigO_sub.trans_tendsto (tendsto_pow_nhdsGT (by norm_num))
  have hcont : Continuous (fun s : ℝ ↦ c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃) := by
    fun_prop
  have hpoly : Tendsto (fun s : ℝ ↦ c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)
      (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using hrem.add hpoly

/-- A function with `HasAsymp4 f c₀ c₁ c₂ c₃ c₄` converges to `c₀` along `𝓝[>] (0 : ℝ)`. -/
theorem HasAsymp4.tendsto_nhdsWithin {f : ℝ → E} {c₀ c₁ c₂ c₃ c₄ : E}
    (hf : HasAsymp4 f c₀ c₁ c₂ c₃ c₄) : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
  have hrem : Tendsto
      (fun s : ℝ ↦ f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃ + (s ^ 4) • c₄))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hf.isBigO_sub.trans_tendsto (tendsto_pow_nhdsGT (by norm_num))
  have hcont : Continuous
      (fun s : ℝ ↦ c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃ + (s ^ 4) • c₄) := by
    fun_prop
  have hpoly : Tendsto
      (fun s : ℝ ↦ c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃ + (s ^ 4) • c₄)
      (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using hrem.add hpoly

/-- If `HasAsymp3 f c₀ c₁ c₂ c₃` with `0 < c₀`, then `f s > 0` eventually as `s → 0⁺`. -/
theorem HasAsymp3.eventually_pos {f : ℝ → ℝ} {c₀ c₁ c₂ c₃ : ℝ}
    (hf : HasAsymp3 f c₀ c₁ c₂ c₃) (hc₀ : 0 < c₀) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f s :=
  hf.tendsto_nhdsWithin.eventually (lt_mem_nhds hc₀)

/-- If `HasAsymp3 f c₀ c₁ c₂ c₃` with `c₀ < 0`, then `f s < 0` eventually as `s → 0⁺`. -/
theorem HasAsymp3.eventually_neg {f : ℝ → ℝ} {c₀ c₁ c₂ c₃ : ℝ}
    (hf : HasAsymp3 f c₀ c₁ c₂ c₃) (hc₀ : c₀ < 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < 0 :=
  hf.tendsto_nhdsWithin.eventually (gt_mem_nhds hc₀)

/-- If `HasAsymp3 f c₀ c₁ c₂ c₃` with `c₀ ≠ 0`, then `f s ≠ 0` eventually as `s → 0⁺`. -/
theorem HasAsymp3.eventually_ne_zero {f : ℝ → E} {c₀ c₁ c₂ c₃ : E}
    (hf : HasAsymp3 f c₀ c₁ c₂ c₃) (hc₀ : c₀ ≠ 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≠ 0 :=
  hf.tendsto_nhdsWithin.eventually_ne hc₀

/-- Truncate a fourth-order asymptotic expansion `HasAsymp4` to `HasAsymp3`. -/
theorem HasAsymp4.to_asymp3 {f : ℝ → E} {c₀ c₁ c₂ c₃ c₄ : E}
    (hf : HasAsymp4 f c₀ c₁ c₂ c₃ c₄) : HasAsymp3 f c₀ c₁ c₂ c₃ := by
  rw [hasAsymp3_iff]
  have h1 := hf.isBigO_sub.trans (isBigO_pow_nhdsGT (m := 4) (n := 5) (by norm_num))
  have h2 := isBigO_pow_smul_nhdsGT (m := 4) (n := 4) le_rfl c₄
  exact (h1.add h2).congr_left fun s ↦ by abel

/-- A function with `HasAsymp3 f c₀ c₁ c₂ c₃` is `O(1)` as `s → 0⁺`. -/
theorem HasAsymp3.isBigO_one {f : ℝ → E} {c₀ c₁ c₂ c₃ : E} (hf : HasAsymp3 f c₀ c₁ c₂ c₃) :
    f =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  hf.tendsto_nhdsWithin.isBigO_one ℝ

/-- If `HasAsymp3 f 0 c₁ c₂ c₃`, then `f s = O(s)` as `s → 0⁺`. -/
theorem HasAsymp3.isBigO_s {f : ℝ → E} {c₁ c₂ c₃ : E} (hf : HasAsymp3 f 0 c₁ c₂ c₃) :
    f =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s) := by
  have h1 := hf.isBigO_sub.trans (isBigO_pow_nhdsGT (m := 1) (n := 4) (by norm_num))
  have hc1 := isBigO_pow_smul_nhdsGT (m := 1) (n := 1) le_rfl c₁
  have hc2 := isBigO_pow_smul_nhdsGT (m := 1) (n := 2) (by norm_num) c₂
  have hc3 := isBigO_pow_smul_nhdsGT (m := 1) (n := 3) (by norm_num) c₃
  exact (((h1.add hc1).add hc2).add hc3).congr (fun s ↦ by simp only [pow_one]; abel)
    (fun s ↦ by simp)

/-- If `HasAsymp3 f 0 0 c₂ c₃`, then `f s = O(s ^ 2)` as `s → 0⁺`. -/
theorem HasAsymp3.isBigO_s_sq {f : ℝ → E} {c₂ c₃ : E} (hf : HasAsymp3 f 0 0 c₂ c₃) :
    f =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 2) := by
  have h1 := hf.isBigO_sub.trans (isBigO_pow_nhdsGT (m := 2) (n := 4) (by norm_num))
  have hc2 := isBigO_pow_smul_nhdsGT (m := 2) (n := 2) le_rfl c₂
  have hc3 := isBigO_pow_smul_nhdsGT (m := 2) (n := 3) (by norm_num) c₃
  exact ((h1.add hc2).add hc3).congr_left fun s ↦ by simp only [smul_zero, add_zero, zero_add]; abel

/-- If `HasAsymp3 f 0 0 0 c₃`, then `f s = O(s ^ 3)` as `s → 0⁺`. -/
theorem HasAsymp3.isBigO_s_cube {f : ℝ → E} {c₃ : E} (hf : HasAsymp3 f 0 0 0 c₃) :
    f =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 3) := by
  have h1 := hf.isBigO_sub.trans (isBigO_pow_nhdsGT (m := 3) (n := 4) (by norm_num))
  have hc3 := isBigO_pow_smul_nhdsGT (m := 3) (n := 3) le_rfl c₃
  exact (h1.add hc3).congr_left fun s ↦ by simp only [smul_zero, add_zero, zero_add]; abel

end CoreAPI

/-! ### 2. Algebraic combinators and `ContDiffOn` / `ContDiff` extraction -/

section AlgebraicCombinators

private lemma hasAsymp3_bilinear {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ → E₂ → E₃)
    (hadd_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hadd_right : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul_left : ∀ r : ℝ, ∀ x y, B (r • x) y = r • B x y)
    (hsmul_right : ∀ r : ℝ, ∀ x y, B x (r • y) = r • B x y)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ x y, ‖B x y‖ ≤ M * ‖x‖ * ‖y‖)
    {f : ℝ → E₁} {a₀ a₁ a₂ a₃ : E₁}
    {g : ℝ → E₂} {b₀ b₁ b₂ b₃ : E₂}
    (hf : HasAsymp3 f a₀ a₁ a₂ a₃) (hg : HasAsymp3 g b₀ b₁ b₂ b₃) :
    HasAsymp3 (fun s ↦ B (f s) (g s)) (B a₀ b₀) (B a₀ b₁ + B a₁ b₀)
      (B a₀ b₂ + B a₁ b₁ + B a₂ b₀) (B a₀ b₃ + B a₁ b₂ + B a₂ b₁ + B a₃ b₀) := by
  have hsub_left : ∀ x₁ x₂ y, B (x₁ - x₂) y = B x₁ y - B x₂ y := fun x₁ x₂ y ↦ by
    have := hadd_left (x₁ - x₂) x₂ y; rw [sub_add_cancel] at this
    exact eq_sub_of_add_eq this.symm
  have hsub_right : ∀ x y₁ y₂, B x (y₁ - y₂) = B x y₁ - B x y₂ := fun x y₁ y₂ ↦ by
    have := hadd_right x (y₁ - y₂) y₂; rw [sub_add_cancel] at this
    exact eq_sub_of_add_eq this.symm
  let P : ℝ → E₁ := fun s ↦ a₀ + s • a₁ + (s ^ 2) • a₂ + (s ^ 3) • a₃
  let Q : ℝ → E₂ := fun s ↦ b₀ + s • b₁ + (s ^ 2) • b₂ + (s ^ 3) • b₃
  have h_eq : ∀ s : ℝ, B (f s) (g s) - (B a₀ b₀ + s • (B a₀ b₁ + B a₁ b₀) +
      (s ^ 2) • (B a₀ b₂ + B a₁ b₁ + B a₂ b₀) +
      (s ^ 3) • (B a₀ b₃ + B a₁ b₂ + B a₂ b₁ + B a₃ b₀)) =
      B (f s - P s) (g s) + B (P s) (g s - Q s) +
        (s ^ 4) • ((B a₁ b₃ + B a₂ b₂ + B a₃ b₁) + s • (B a₂ b₃ + B a₃ b₂) +
          (s ^ 2) • B a₃ b₃) := by
    intro s
    have hPQ : B (P s) (Q s) = B a₀ b₀ + s • (B a₀ b₁ + B a₁ b₀) +
        (s ^ 2) • (B a₀ b₂ + B a₁ b₁ + B a₂ b₀) +
        (s ^ 3) • (B a₀ b₃ + B a₁ b₂ + B a₂ b₁ + B a₃ b₀) +
        (s ^ 4) • ((B a₁ b₃ + B a₂ b₂ + B a₃ b₁) + s • (B a₂ b₃ + B a₃ b₂) +
          (s ^ 2) • B a₃ b₃) := by
      simp only [P, Q, hadd_left, hadd_right, hsmul_left, hsmul_right, smul_add, smul_smul]
      have hs11 : s * s = s ^ 2 := by ring
      have hs12 : s * s ^ 2 = s ^ 3 := by ring
      have hs21 : s ^ 2 * s = s ^ 3 := by ring
      have hs13 : s * s ^ 3 = s ^ 4 := by ring
      have hs22 : s ^ 2 * s ^ 2 = s ^ 4 := by ring
      have hs31 : s ^ 3 * s = s ^ 4 := by ring
      have hs41 : s ^ 4 * s = s ^ 5 := by ring
      have hs23 : s ^ 2 * s ^ 3 = s ^ 5 := by ring
      have hs32 : s ^ 3 * s ^ 2 = s ^ 5 := by ring
      have hs42 : s ^ 4 * s ^ 2 = s ^ 6 := by ring
      have hs33 : s ^ 3 * s ^ 3 = s ^ 6 := by ring
      rw [hs11, hs12, hs21, hs13, hs22, hs31, hs41, hs23, hs32, hs42, hs33]
      abel
    have hPQ' := eq_sub_of_add_eq hPQ.symm
    have hsplit : B (f s) (g s) - B (P s) (Q s) = B (f s - P s) (g s) + B (P s) (g s - Q s) := by
      rw [hsub_left, hsub_right]; abel
    have hrem : B (f s) (g s) - (B (P s) (Q s) - (s ^ 4) • ((B a₁ b₃ + B a₂ b₂ + B a₃ b₁) +
        s • (B a₂ b₃ + B a₃ b₂) + (s ^ 2) • B a₃ b₃)) =
        (B (f s) (g s) - B (P s) (Q s)) + (s ^ 4) • ((B a₁ b₃ + B a₂ b₂ + B a₃ b₁) +
          s • (B a₂ b₃ + B a₃ b₂) + (s ^ 2) • B a₃ b₃) := by abel
    rw [hPQ', hrem, hsplit]
  have hB_isBigO : ∀ {u : ℝ → E₁} {v : ℝ → E₂} {r₁ r₂ : ℝ → ℝ},
      u =O[𝓝[>] (0 : ℝ)] r₁ → v =O[𝓝[>] (0 : ℝ)] r₂ →
      (fun s ↦ B (u s) (v s)) =O[𝓝[>] (0 : ℝ)] (fun s ↦ r₁ s * r₂ s) := by
    intro u v r₁ r₂ hu hv
    obtain ⟨c₁, hc₁_nn, hc₁⟩ := hu.exists_nonneg
    obtain ⟨c₂, _, hc₂⟩ := hv.exists_nonneg
    refine IsBigO.of_bound (M * c₁ * c₂) ?_
    filter_upwards [hc₁.bound, hc₂.bound] with s hs₁ hs₂
    calc ‖B (u s) (v s)‖ ≤ M * ‖u s‖ * ‖v s‖ := hnorm (u s) (v s)
      _ ≤ M * (c₁ * ‖r₁ s‖) * (c₂ * ‖r₂ s‖) := by gcongr
      _ = M * c₁ * c₂ * ‖r₁ s * r₂ s‖ := by rw [norm_mul]; ring
  have hT1 : (fun s ↦ B (f s - P s) (g s)) =O[𝓝[>] (0 : ℝ)] (fun s ↦ s ^ 4) := by
    simpa using hB_isBigO hf.isBigO_sub hg.isBigO_one
  have hP_one : P =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hcont : Continuous P := by dsimp [P]; fun_prop
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.isBigO_one ℝ
  have hT2 : (fun s ↦ B (P s) (g s - Q s)) =O[𝓝[>] (0 : ℝ)] (fun s ↦ s ^ 4) := by
    simpa using hB_isBigO hP_one hg.isBigO_sub
  have htail : (fun s : ℝ ↦ (s ^ 4) • ((B a₁ b₃ + B a₂ b₂ + B a₃ b₁) +
      s • (B a₂ b₃ + B a₃ b₂) + (s ^ 2) • B a₃ b₃)) =O[𝓝[>] (0 : ℝ)] (fun s ↦ s ^ 4) := by
    let T : ℝ → E₃ := fun s ↦ (B a₁ b₃ + B a₂ b₂ + B a₃ b₁) +
      s • (B a₂ b₃ + B a₃ b₂) + (s ^ 2) • B a₃ b₃
    have hT_one : T =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hcont : Continuous T := by dsimp [T]; fun_prop
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.isBigO_one ℝ
    exact ((isBigO_refl (fun s : ℝ ↦ s ^ 4) (𝓝[>] (0 : ℝ))).smul hT_one).congr_right
      fun s ↦ by simp
  rw [hasAsymp3_iff]
  exact ((hT1.add hT2).add htail).congr_left fun s ↦ (h_eq s).symm

private lemma hasAsymp3_linear {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ → E₂)
    (hsub : ∀ x y, L (x - y) = L x - L y)
    (hadd : ∀ x y, L (x + y) = L x + L y)
    (hsmul : ∀ r : ℝ, ∀ x, L (r • x) = r • L x)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ x, ‖L x‖ ≤ M * ‖x‖)
    {f : ℝ → E₁} {c₀ c₁ c₂ c₃ : E₁} (hf : HasAsymp3 f c₀ c₁ c₂ c₃) :
    HasAsymp3 (fun s ↦ L (f s)) (L c₀) (L c₁) (L c₂) (L c₃) := by
  rw [hasAsymp3_iff]
  have h1 : (fun s : ℝ ↦ L (f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) := by
    obtain ⟨C, hC⟩ := hf.isBigO_sub.bound
    refine IsBigO.of_bound (M * C) ?_
    filter_upwards [hC] with s hs
    calc ‖L (f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃))‖
        ≤ M * ‖f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)‖ := hnorm _
      _ ≤ M * (C * ‖s ^ 4‖) := by gcongr
      _ = M * C * ‖s ^ 4‖ := (mul_assoc _ _ _).symm
  exact h1.congr_left fun s ↦ by simp only [hsub, hadd, hsmul]

section HasAsymp3Alg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant function `HasAsymp3` expansion. -/
theorem hasAsymp3_const (c : E) : HasAsymp3 (fun _ : ℝ ↦ c) c 0 0 0 := by
  rw [hasAsymp3_iff]
  exact IsBigO.of_bound 0 (.of_forall fun s ↦ by simp)

/-- Identity function `s ↦ s` `HasAsymp3` expansion. -/
theorem hasAsymp3_id : HasAsymp3 (fun s : ℝ ↦ s) 0 1 0 0 := by
  rw [hasAsymp3_iff]
  exact IsBigO.of_bound 0 (.of_forall fun s ↦ by simp)

/-- Quadratic monomial `s ↦ s ^ 2` `HasAsymp3` expansion. -/
theorem hasAsymp3_pow_two : HasAsymp3 (fun s : ℝ ↦ s ^ 2) 0 0 1 0 := by
  rw [hasAsymp3_iff]
  exact IsBigO.of_bound 0 (.of_forall fun s ↦ by simp)

/-- Cubic monomial `s ↦ s ^ 3` `HasAsymp3` expansion. -/
theorem hasAsymp3_pow_three : HasAsymp3 (fun s : ℝ ↦ s ^ 3) 0 0 0 1 := by
  rw [hasAsymp3_iff]
  exact IsBigO.of_bound 0 (.of_forall fun s ↦ by simp)

/-- Addition of `HasAsymp3` expansions. -/
theorem HasAsymp3.add {f g : ℝ → E} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : E}
    (hf : HasAsymp3 f a₀ a₁ a₂ a₃) (hg : HasAsymp3 g b₀ b₁ b₂ b₃) :
    HasAsymp3 (fun s ↦ f s + g s) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  rw [hasAsymp3_iff]
  exact (hf.isBigO_sub.add hg.isBigO_sub).congr_left fun s ↦ by simp only [smul_add]; abel

/-- Negation of a `HasAsymp3` expansion. -/
theorem HasAsymp3.neg {f : ℝ → E} {c₀ c₁ c₂ c₃ : E} (hf : HasAsymp3 f c₀ c₁ c₂ c₃) :
    HasAsymp3 (fun s ↦ -f s) (-c₀) (-c₁) (-c₂) (-c₃) := by
  rw [hasAsymp3_iff]
  exact hf.isBigO_sub.neg_left.congr_left fun s ↦ by simp only [smul_neg]; abel

/-- Subtraction of `HasAsymp3` expansions. -/
theorem HasAsymp3.sub {f g : ℝ → E} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : E}
    (hf : HasAsymp3 f a₀ a₁ a₂ a₃) (hg : HasAsymp3 g b₀ b₁ b₂ b₃) :
    HasAsymp3 (fun s ↦ f s - g s) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant scalar multiplication of a `HasAsymp3` expansion. -/
theorem HasAsymp3.smul_const {f : ℝ → E} {c₀ c₁ c₂ c₃ : E}
    (hf : HasAsymp3 f c₀ c₁ c₂ c₃) (r : ℝ) :
    HasAsymp3 (fun s ↦ r • f s) (r • c₀) (r • c₁) (r • c₂) (r • c₃) :=
  hasAsymp3_linear (fun x : E ↦ r • x) (fun x y ↦ smul_sub r x y)
    (fun x y ↦ smul_add r x y) (fun a x ↦ smul_comm r a x)
    (abs_nonneg r) (fun x ↦ by rw [norm_smul, Real.norm_eq_abs]) hf

/-- Scalar-times-vector product of `HasAsymp3` expansions. -/
theorem HasAsymp3.smul {a : ℝ → ℝ} {a₀ a₁ a₂ a₃ : ℝ}
    {f : ℝ → E} {c₀ c₁ c₂ c₃ : E}
    (ha : HasAsymp3 a a₀ a₁ a₂ a₃) (hf : HasAsymp3 f c₀ c₁ c₂ c₃) :
    HasAsymp3 (fun s ↦ a s • f s) (a₀ • c₀) (a₀ • c₁ + a₁ • c₀)
      (a₀ • c₂ + a₁ • c₁ + a₂ • c₀) (a₀ • c₃ + a₁ • c₂ + a₂ • c₁ + a₃ • c₀) :=
  hasAsymp3_bilinear (fun r x ↦ r • x) (fun _ _ _ ↦ add_smul _ _ _) (fun _ _ _ ↦ smul_add _ _ _)
    (fun r₁ r₂ x ↦ mul_smul r₁ r₂ x) (fun _ _ _ ↦ smul_comm _ _ _)
    zero_le_one (fun r x ↦ by rw [one_mul, norm_smul]) ha hf

/-- Scalar multiplication of two `HasAsymp3` expansions. -/
theorem HasAsymp3.mul {a b : ℝ → ℝ} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (ha : HasAsymp3 a a₀ a₁ a₂ a₃) (hb : HasAsymp3 b b₀ b₁ b₂ b₃) :
    HasAsymp3 (fun s ↦ a s * b s) (a₀ * b₀) (a₀ * b₁ + a₁ * b₀)
      (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀) := by
  simpa only [smul_eq_mul] using ha.smul hb

/-- Square of a scalar `HasAsymp3` expansion. -/
theorem HasAsymp3.sq {a : ℝ → ℝ} {a₀ a₁ a₂ a₃ : ℝ} (ha : HasAsymp3 a a₀ a₁ a₂ a₃) :
    HasAsymp3 (fun s ↦ a s ^ 2) (a₀ ^ 2) (2 * a₀ * a₁)
      (2 * a₀ * a₂ + a₁ ^ 2) (2 * a₀ * a₃ + 2 * a₁ * a₂) :=
  (ha.mul ha).repack (fun s ↦ by ring) (by ring) (by ring) (by ring) (by ring)

/-- Shifting a `HasAsymp3` expansion up to `HasAsymp4` by scalar multiplication with `s`. -/
theorem HasAsymp3.smul_s {f : ℝ → E} {c₀ c₁ c₂ c₃ : E} (hf : HasAsymp3 f c₀ c₁ c₂ c₃) :
    HasAsymp4 (fun s ↦ s • f s) 0 c₀ c₁ c₂ c₃ := by
  rw [hasAsymp4_iff]
  have hmul : (fun s : ℝ ↦ s • (f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 5) :=
    ((isBigO_refl (fun s : ℝ ↦ s) (𝓝[>] (0 : ℝ))).smul hf.isBigO_sub).congr_right fun s ↦ by
      rw [smul_eq_mul]; ring
  exact hmul.congr_left fun s ↦ by
    simp only [smul_sub, smul_add, smul_smul, zero_add]
    have h1 : s * s = s ^ 2 := by ring
    have h2 : s * s ^ 2 = s ^ 3 := by ring
    have h3 : s * s ^ 3 = s ^ 4 := by ring
    rw [h1, h2, h3]

/-- Shifting a vector `HasAsymp3` expansion by `s` (retaining order 3). -/
theorem HasAsymp3.smul_s_asymp3 {f : ℝ → E} {c₀ c₁ c₂ c₃ : E}
    (hf : HasAsymp3 f c₀ c₁ c₂ c₃) : HasAsymp3 (fun s ↦ s • f s) 0 c₀ c₁ c₂ :=
  hf.smul_s.to_asymp3

/-- Shifting a scalar `HasAsymp3` expansion by `s`. -/
theorem HasAsymp3.mul_s {f : ℝ → ℝ} {c₀ c₁ c₂ c₃ : ℝ} (hf : HasAsymp3 f c₀ c₁ c₂ c₃) :
    HasAsymp3 (fun s ↦ s * f s) 0 c₀ c₁ c₂ :=
  hf.smul_s_asymp3

/-- Shifting a scalar `HasAsymp3` expansion up to `HasAsymp4` by multiplying by `s`. -/
theorem HasAsymp3.mul_s_asymp4 {f : ℝ → ℝ} {c₀ c₁ c₂ c₃ : ℝ} (hf : HasAsymp3 f c₀ c₁ c₂ c₃) :
    HasAsymp4 (fun s ↦ s * f s) 0 c₀ c₁ c₂ c₃ :=
  hf.smul_s

end HasAsymp3Alg

section HasAsymp4Alg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant function `HasAsymp4` expansion. -/
theorem hasAsymp4_const (c : E) : HasAsymp4 (fun _ : ℝ ↦ c) c 0 0 0 0 := by
  rw [hasAsymp4_iff]
  exact IsBigO.of_bound 0 (.of_forall fun s ↦ by simp)

/-- Identity function `s ↦ s` `HasAsymp4` expansion. -/
theorem hasAsymp4_id : HasAsymp4 (fun s : ℝ ↦ s) 0 1 0 0 0 := by
  rw [hasAsymp4_iff]
  exact IsBigO.of_bound 0 (.of_forall fun s ↦ by simp)

/-- Addition of `HasAsymp4` expansions. -/
theorem HasAsymp4.add {f g : ℝ → E} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : E}
    (hf : HasAsymp4 f a₀ a₁ a₂ a₃ a₄) (hg : HasAsymp4 g b₀ b₁ b₂ b₃ b₄) :
    HasAsymp4 (fun s ↦ f s + g s) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) := by
  rw [hasAsymp4_iff]
  exact (hf.isBigO_sub.add hg.isBigO_sub).congr_left fun s ↦ by simp only [smul_add]; abel

/-- Negation of a `HasAsymp4` expansion. -/
theorem HasAsymp4.neg {f : ℝ → E} {c₀ c₁ c₂ c₃ c₄ : E} (hf : HasAsymp4 f c₀ c₁ c₂ c₃ c₄) :
    HasAsymp4 (fun s ↦ -f s) (-c₀) (-c₁) (-c₂) (-c₃) (-c₄) := by
  rw [hasAsymp4_iff]
  exact hf.isBigO_sub.neg_left.congr_left fun s ↦ by simp only [smul_neg]; abel

/-- Subtraction of `HasAsymp4` expansions. -/
theorem HasAsymp4.sub {f g : ℝ → E} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : E}
    (hf : HasAsymp4 f a₀ a₁ a₂ a₃ a₄) (hg : HasAsymp4 g b₀ b₁ b₂ b₃ b₄) :
    HasAsymp4 (fun s ↦ f s - g s) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant scalar multiplication of a `HasAsymp4` expansion. -/
theorem HasAsymp4.smul_const {f : ℝ → E} {c₀ c₁ c₂ c₃ c₄ : E}
    (hf : HasAsymp4 f c₀ c₁ c₂ c₃ c₄) (r : ℝ) :
    HasAsymp4 (fun s ↦ r • f s) (r • c₀) (r • c₁) (r • c₂) (r • c₃) (r • c₄) := by
  rw [hasAsymp4_iff]
  have h := hf.isBigO_sub.const_smul_left r
  exact h.congr_left fun s ↦ by simp only [Pi.smul_apply, smul_sub, smul_add, smul_comm r]

/-- Difference quotient `s⁻¹ • (f s - c₀)` from a `HasAsymp4` expansion. -/
theorem HasAsymp4.sub_const_div_s {f : ℝ → E} {c₀ c₁ c₂ c₃ c₄ : E}
    (hf : HasAsymp4 f c₀ c₁ c₂ c₃ c₄) :
    HasAsymp3 (fun s ↦ s⁻¹ • (f s - c₀)) c₁ c₂ c₃ c₄ := by
  rw [hasAsymp3_iff]
  have hinv := (isBigO_refl (fun s : ℝ ↦ s⁻¹) (𝓝[>] (0 : ℝ))).smul hf.isBigO_sub
  refine hinv.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hne : s ≠ 0 := hs.ne'
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have h2 : s⁻¹ * s ^ 2 = s := by field_simp
    have h3 : s⁻¹ * s ^ 3 = s ^ 2 := by field_simp
    have h4 : s⁻¹ * s ^ 4 = s ^ 3 := by field_simp
    rw [h2, h3, h4]
    abel
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hne : s ≠ 0 := hs.ne'
    rw [smul_eq_mul]; field_simp

/-- Scalar difference quotient `(f s - c₀) / s` from a `HasAsymp4` expansion. -/
theorem HasAsymp4.sub_const_div_s_real {f : ℝ → ℝ} {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (hf : HasAsymp4 f c₀ c₁ c₂ c₃ c₄) :
    HasAsymp3 (fun s ↦ (f s - c₀) / s) c₁ c₂ c₃ c₄ := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using hf.sub_const_div_s

/-- Division by `s` for a vector `HasAsymp4` expansion with vanishing constant term. -/
theorem HasAsymp4.div_s {f : ℝ → E} {c₁ c₂ c₃ c₄ : E} (hf : HasAsymp4 f 0 c₁ c₂ c₃ c₄) :
    HasAsymp3 (fun s ↦ s⁻¹ • f s) c₁ c₂ c₃ c₄ := by
  simpa only [sub_zero] using hf.sub_const_div_s

/-- Division by `s` for a scalar `HasAsymp4` expansion with vanishing constant term. -/
theorem HasAsymp4.div_s_real {f : ℝ → ℝ} {c₁ c₂ c₃ c₄ : ℝ} (hf : HasAsymp4 f 0 c₁ c₂ c₃ c₄) :
    HasAsymp3 (fun s ↦ f s / s) c₁ c₂ c₃ c₄ := by
  simpa only [sub_zero] using hf.sub_const_div_s_real

end HasAsymp4Alg

section ContDiffExtraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma taylorWithinEval_four_eq (f : ℝ → E) (S : Set ℝ) (s : ℝ) :
    taylorWithinEval f 4 S 0 s =
      f 0 + s • derivWithin f S 0 +
        (s ^ 2) • ((2 : ℝ)⁻¹ • iteratedDerivWithin 2 f S 0) +
        (s ^ 3) • ((6 : ℝ)⁻¹ • iteratedDerivWithin 3 f S 0) +
        (s ^ 4) • ((24 : ℝ)⁻¹ • iteratedDerivWithin 4 f S 0) := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one, one_mul, sub_zero,
    iteratedDerivWithin_zero, iteratedDerivWithin_one, one_smul]
  have hf3 : (3 ! : ℝ) = 6 := by norm_num
  have hf4 : (4 ! : ℝ) = 24 := by norm_num
  rw [hf3, hf4]
  simp only [mul_smul, smul_comm (2 : ℝ)⁻¹, smul_comm (6 : ℝ)⁻¹, smul_comm (24 : ℝ)⁻¹]

/-- Extract a fourth-order right-neighborhood asymptotic expansion `HasAsymp4` from
`ContDiffOn ℝ 5 f (Set.Icc 0 S₀)` via `taylor_mean_remainder_bound`. -/
theorem HasAsymp4.of_contDiffOn {f : ℝ → E} {S₀ : ℝ} (hS₀ : 0 < S₀)
    (hf : ContDiffOn ℝ 5 f (Set.Icc 0 S₀)) :
    HasAsymp4 f (f 0) (derivWithin f (Set.Icc 0 S₀) 0)
      ((2 : ℝ)⁻¹ • iteratedDerivWithin 2 f (Set.Icc 0 S₀) 0)
      ((6 : ℝ)⁻¹ • iteratedDerivWithin 3 f (Set.Icc 0 S₀) 0)
      ((24 : ℝ)⁻¹ • iteratedDerivWithin 4 f (Set.Icc 0 S₀) 0) := by
  let g : ℝ → ℝ := fun y ↦ ‖iteratedDerivWithin 5 f (Set.Icc 0 S₀) y‖
  let C : ℝ := sSup (g '' Set.Icc 0 S₀) / (4 ! : ℝ)
  have hcont : ContinuousOn g (Set.Icc 0 S₀) :=
    (hf.continuousOn_iteratedDerivWithin rfl.le (uniqueDiffOn_Icc hS₀)).norm
  rw [hasAsymp4_iff]
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hS₀] with s hs
  have hs_icc : s ∈ Set.Icc 0 S₀ := ⟨hs.1.le, hs.2.le⟩
  have hs5 : ‖s ^ 5‖ = s ^ 5 := Real.norm_of_nonneg (pow_nonneg hs.1.le 5)
  rw [hs5, ← taylorWithinEval_four_eq f (Set.Icc 0 S₀) s]
  have hrem := taylor_mean_remainder_bound (n := 4) hf hs_icc
    (fun y hy ↦ hcont.le_sSup_image_Icc hy)
  simpa only [C, sub_zero, div_mul_eq_mul_div₀] using hrem

/-- Scalar version of `HasAsymp4.of_contDiffOn` with standard division notation. -/
theorem HasAsymp4.of_contDiffOn_real {f : ℝ → ℝ} {S₀ : ℝ} (hS₀ : 0 < S₀)
    (hf : ContDiffOn ℝ 5 f (Set.Icc 0 S₀)) :
    HasAsymp4 f (f 0) (derivWithin f (Set.Icc 0 S₀) 0)
      (iteratedDerivWithin 2 f (Set.Icc 0 S₀) 0 / 2)
      (iteratedDerivWithin 3 f (Set.Icc 0 S₀) 0 / 6)
      (iteratedDerivWithin 4 f (Set.Icc 0 S₀) 0 / 24) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using HasAsymp4.of_contDiffOn hS₀ hf

/-- Extract `HasAsymp4` from local `ContDiffAt ℝ 5 f 0` regularity. -/
theorem HasAsymp4.of_contDiffAt {f : ℝ → E} (hf : ContDiffAt ℝ 5 f 0) :
    HasAsymp4 f (f 0) (deriv f 0) ((2 : ℝ)⁻¹ • iteratedDeriv 2 f 0)
      ((6 : ℝ)⁻¹ • iteratedDeriv 3 f 0) ((24 : ℝ)⁻¹ • iteratedDeriv 4 f 0) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
  let S₀ : ℝ := r / 2
  have hS₀ : 0 < S₀ := half_pos hr
  have hsub : Set.Icc 0 S₀ ⊆ u := fun s hs ↦ hru <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2, show S₀ = r / 2 from rfl]
  have h5 := HasAsymp4.of_contDiffOn hS₀ (hfu.mono hsub)
  have huq : UniqueDiffOn ℝ (Set.Icc 0 S₀) := uniqueDiffOn_Icc hS₀
  have h0 : (0 : ℝ) ∈ Set.Icc 0 S₀ := left_mem_Icc.mpr hS₀.le
  have hd1 : derivWithin f (Set.Icc 0 S₀) 0 = deriv f 0 := by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_iteratedDeriv huq (hf.of_le (by norm_num)) h0
  have hd2 : iteratedDerivWithin 2 f (Set.Icc 0 S₀) 0 = iteratedDeriv 2 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv huq (hf.of_le (by norm_num)) h0
  have hd3 : iteratedDerivWithin 3 f (Set.Icc 0 S₀) 0 = iteratedDeriv 3 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv huq (hf.of_le (by norm_num)) h0
  have hd4 : iteratedDerivWithin 4 f (Set.Icc 0 S₀) 0 = iteratedDeriv 4 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv huq (hf.of_le (by norm_num)) h0
  rwa [hd1, hd2, hd3, hd4] at h5

/-- Extract `HasAsymp4` from global `ContDiff ℝ 5 f` regularity. -/
theorem HasAsymp4.of_contDiff {f : ℝ → E} (hf : ContDiff ℝ 5 f) :
    HasAsymp4 f (f 0) (deriv f 0) ((2 : ℝ)⁻¹ • iteratedDeriv 2 f 0)
      ((6 : ℝ)⁻¹ • iteratedDeriv 3 f 0) ((24 : ℝ)⁻¹ • iteratedDeriv 4 f 0) :=
  HasAsymp4.of_contDiffAt hf.contDiffAt

/-- Scalar version of `HasAsymp4.of_contDiff` with standard division notation. -/
theorem HasAsymp4.of_contDiff_real {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) :
    HasAsymp4 f (f 0) (deriv f 0) (iteratedDeriv 2 f 0 / 2)
      (iteratedDeriv 3 f 0 / 6) (iteratedDeriv 4 f 0 / 24) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using HasAsymp4.of_contDiff hf

/-- Vector difference quotient `s⁻¹ • (f s - f 0)` expansion from `ContDiffOn ℝ 5`. -/
theorem HasAsymp4.sub_const_div_s_of_contDiffOn {f : ℝ → E} {S₀ : ℝ} (hS₀ : 0 < S₀)
    (hf : ContDiffOn ℝ 5 f (Set.Icc 0 S₀)) :
    HasAsymp3 (fun s ↦ s⁻¹ • (f s - f 0)) (derivWithin f (Set.Icc 0 S₀) 0)
      ((2 : ℝ)⁻¹ • iteratedDerivWithin 2 f (Set.Icc 0 S₀) 0)
      ((6 : ℝ)⁻¹ • iteratedDerivWithin 3 f (Set.Icc 0 S₀) 0)
      ((24 : ℝ)⁻¹ • iteratedDerivWithin 4 f (Set.Icc 0 S₀) 0) :=
  (HasAsymp4.of_contDiffOn hS₀ hf).sub_const_div_s

/-- Scalar difference quotient `(f s - f 0) / s` expansion from `ContDiffOn ℝ 5`. -/
theorem HasAsymp4.div_s_of_contDiffOn {f : ℝ → ℝ} {S₀ : ℝ} (hS₀ : 0 < S₀)
    (hf : ContDiffOn ℝ 5 f (Set.Icc 0 S₀)) :
    HasAsymp3 (fun s ↦ (f s - f 0) / s) (derivWithin f (Set.Icc 0 S₀) 0)
      (iteratedDerivWithin 2 f (Set.Icc 0 S₀) 0 / 2)
      (iteratedDerivWithin 3 f (Set.Icc 0 S₀) 0 / 6)
      (iteratedDerivWithin 4 f (Set.Icc 0 S₀) 0 / 24) :=
  (HasAsymp4.of_contDiffOn_real hS₀ hf).sub_const_div_s_real

/-- Scalar difference quotient `(f s - f 0) / s` expansion from `ContDiff ℝ 5`. -/
theorem HasAsymp4.div_s_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) :
    HasAsymp3 (fun s ↦ (f s - f 0) / s) (deriv f 0) (iteratedDeriv 2 f 0 / 2)
      (iteratedDeriv 3 f 0 / 6) (iteratedDeriv 4 f 0 / 24) :=
  (HasAsymp4.of_contDiff_real hf).sub_const_div_s_real

/-- Vector difference quotient `s⁻¹ • (f s - f 0)` expansion from `ContDiff ℝ 5`. -/
theorem HasAsymp4.sub_const_div_s_of_contDiff {f : ℝ → E} (hf : ContDiff ℝ 5 f) :
    HasAsymp3 (fun s ↦ s⁻¹ • (f s - f 0)) (deriv f 0) ((2 : ℝ)⁻¹ • iteratedDeriv 2 f 0)
      ((6 : ℝ)⁻¹ • iteratedDeriv 3 f 0) ((24 : ℝ)⁻¹ • iteratedDeriv 4 f 0) :=
  (HasAsymp4.of_contDiff hf).sub_const_div_s

end ContDiffExtraction

end AlgebraicCombinators

/-! ### 3. Analytic combinators (`inv`, `div`, `sqrt`, `sin`, `cos`, `arctan`, `atan2`) -/

section AnalyticCombinators

private lemma isBigO_pow_four_of_isBigO_s {u : ℝ → ℝ} (hu : u =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s)) :
    (fun s : ℝ ↦ u s ^ 4) =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) :=
  hu.pow 4

private lemma eventually_abs_le_of_hasAsymp3_zero {u : ℝ → ℝ} {u₁ u₂ u₃ : ℝ}
    (hu : HasAsymp3 u 0 u₁ u₂ u₃) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), |u s| ≤ r :=
  (hu.tendsto_nhdsWithin.eventually (Metric.closedBall_mem_nhds 0 hr)).mono fun s hs ↦ by
    simpa [Real.dist_eq] using hs

private lemma abs_mem_segment_zero_le {x t : ℝ} (hx : x ∈ segment ℝ (0 : ℝ) t) : |x| ≤ |t| := by
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  rw [smul_zero, zero_add, smul_eq_mul, abs_mul, abs_of_nonneg hb]
  exact mul_le_of_le_one_left (abs_nonneg t) (by linarith)

private lemma hasAsymp3_inv_one_add {u : ℝ → ℝ} {u₁ u₂ u₃ : ℝ} (hu : HasAsymp3 u 0 u₁ u₂ u₃) :
    HasAsymp3 (fun s ↦ (1 + u s)⁻¹) 1 (-u₁) (u₁ ^ 2 - u₂)
      (-u₃ + 2 * u₁ * u₂ - u₁ ^ 3) := by
  have hu2 := hu.mul hu
  have hu3 := hu2.mul hu
  have hpoly : HasAsymp3 (fun s ↦ 1 - u s + u s ^ 2 - u s ^ 3) 1 (-u₁)
      (u₁ ^ 2 - u₂) (-u₃ + 2 * u₁ * u₂ - u₁ ^ 3) :=
    ((((hasAsymp3_const (1 : ℝ)).sub hu).add hu2).sub hu3).repack
      (fun s ↦ by ring) (by ring) (by ring) (by ring) (by ring)
  have hdiff : (fun s ↦ (1 + u s)⁻¹ - (1 - u s + u s ^ 2 - u s ^ 3))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) := by
    have hu_small := eventually_abs_le_of_hasAsymp3_zero hu (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨C, hC⟩ := (isBigO_pow_four_of_isBigO_s hu.isBigO_s).bound
    refine IsBigO.of_bound (2 * C) ?_
    filter_upwards [hu_small, hC] with s hus hCs
    have h1u : 1 / 2 ≤ 1 + u s := by linarith [(abs_le.mp hus).1]
    have hne : 1 + u s ≠ 0 := by linarith
    have hid : (1 + u s)⁻¹ - (1 - u s + u s ^ 2 - u s ^ 3) = u s ^ 4 / (1 + u s) := by
      field_simp; ring
    rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 + u s)]
    calc |u s ^ 4| / (1 + u s) ≤ |u s ^ 4| / (1 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h1u
      _ = 2 * ‖u s ^ 4‖ := by rw [Real.norm_eq_abs]; ring
      _ ≤ 2 * (C * ‖s ^ 4‖) := by gcongr
      _ = 2 * C * ‖s ^ 4‖ := (mul_assoc _ _ _).symm
  rw [hasAsymp3_iff] at hpoly ⊢
  exact (hdiff.add hpoly).congr_left fun s ↦ by ring

/-- Reciprocal `fun s ↦ (b s)⁻¹` of a `HasAsymp3` expansion with `b₀ ≠ 0`. -/
theorem HasAsymp3.inv {b : ℝ → ℝ} {b₀ b₁ b₂ b₃ : ℝ}
    (hb : HasAsymp3 b b₀ b₁ b₂ b₃) (hb₀ : b₀ ≠ 0) :
    HasAsymp3 (fun s ↦ (b s)⁻¹) b₀⁻¹ (-b₁ / b₀ ^ 2)
      ((b₁ ^ 2 - b₀ * b₂) / b₀ ^ 3)
      ((2 * b₀ * b₁ * b₂ - b₀ ^ 2 * b₃ - b₁ ^ 3) / b₀ ^ 4) := by
  have hu : HasAsymp3 (fun s ↦ (b s - b₀) / b₀) 0 (b₁ / b₀) (b₂ / b₀) (b₃ / b₀) := by
    have h := (hb.sub (hasAsymp3_const b₀)).smul_const b₀⁻¹
    exact h.repack (fun s ↦ by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
      (by simp) (by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
      (by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
      (by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
  have h1u := (hasAsymp3_inv_one_add hu).smul_const b₀⁻¹
  refine h1u.repack (fun s ↦ ?_) (by simp) (by simp [smul_eq_mul]; ring)
    (by simp only [smul_eq_mul]; field_simp) (by simp only [smul_eq_mul]; field_simp; ring)
  simp only [smul_eq_mul]
  have h1 : 1 + (b s - b₀) / b₀ = b s / b₀ := by field_simp; ring
  rw [h1, inv_div]; field_simp

/-- Quotient `fun s ↦ a s / b s` of two `HasAsymp3` expansions with `b₀ ≠ 0`. -/
theorem HasAsymp3.div {a b : ℝ → ℝ} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (ha : HasAsymp3 a a₀ a₁ a₂ a₃) (hb : HasAsymp3 b b₀ b₁ b₂ b₃) (hb₀ : b₀ ≠ 0) :
    HasAsymp3 (fun s ↦ a s / b s) (a₀ / b₀)
      ((a₁ * b₀ - a₀ * b₁) / b₀ ^ 2)
      ((a₂ * b₀ ^ 2 - a₁ * b₀ * b₁ + a₀ * (b₁ ^ 2 - b₀ * b₂)) / b₀ ^ 3)
      ((a₃ * b₀ ^ 3 - a₂ * b₀ ^ 2 * b₁ + a₁ * b₀ * (b₁ ^ 2 - b₀ * b₂) +
        a₀ * (2 * b₀ * b₁ * b₂ - b₀ ^ 2 * b₃ - b₁ ^ 3)) / b₀ ^ 4) := by
  refine (ha.mul (hb.inv hb₀)).repack (fun s ↦ (div_eq_mul_inv _ _).symm)
    (div_eq_mul_inv a₀ b₀).symm (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)

private lemma hasAsymp3_div_of_zero {y x : ℝ → ℝ} {y₁ y₂ y₃ x₀ x₁ x₂ x₃ : ℝ}
    (hy : HasAsymp3 y 0 y₁ y₂ y₃) (hx : HasAsymp3 x x₀ x₁ x₂ x₃) (hx₀ : x₀ ≠ 0) :
    HasAsymp3 (fun s ↦ y s / x s) 0 (y₁ / x₀) ((x₀ * y₂ - x₁ * y₁) / x₀ ^ 2)
      ((x₀ ^ 2 * y₃ - x₀ * x₁ * y₂ + (x₁ ^ 2 - x₀ * x₂) * y₁) / x₀ ^ 3) :=
  (hy.div hx hx₀).repack (fun _ ↦ rfl) (zero_div x₀) (by field_simp; ring)
    (by field_simp; ring) (by field_simp; ring)

/-- Quotient `(b s)⁻¹ • v s` of a vector `HasAsymp3` expansion by a nonvanishing scalar
`HasAsymp3` expansion. -/
theorem HasAsymp3.inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} {v₀ v₁ v₂ v₃ : E} {b : ℝ → ℝ} {b₀ b₁ b₂ b₃ : ℝ}
    (hv : HasAsymp3 v v₀ v₁ v₂ v₃) (hb : HasAsymp3 b b₀ b₁ b₂ b₃) (hb₀ : b₀ ≠ 0) :
    HasAsymp3 (fun s ↦ (b s)⁻¹ • v s) (b₀⁻¹ • v₀)
      (b₀⁻¹ • v₁ + (-b₁ / b₀ ^ 2) • v₀)
      (b₀⁻¹ • v₂ + (-b₁ / b₀ ^ 2) • v₁ + ((b₁ ^ 2 - b₀ * b₂) / b₀ ^ 3) • v₀)
      (b₀⁻¹ • v₃ + (-b₁ / b₀ ^ 2) • v₂ + ((b₁ ^ 2 - b₀ * b₂) / b₀ ^ 3) • v₁ +
        ((2 * b₀ * b₁ * b₂ - b₀ ^ 2 * b₃ - b₁ ^ 3) / b₀ ^ 4) • v₀) :=
  (hb.inv hb₀).smul hv

private lemma hasAsymp3_sqrt_one_add_aux {u : ℝ → ℝ} {u₁ u₂ u₃ : ℝ}
    (hu : HasAsymp3 u 0 u₁ u₂ u₃) :
    HasAsymp3 (fun s ↦ Real.sqrt (1 + u s)) 1 (u₁ / 2)
      (u₂ / 2 - u₁ ^ 2 / 8) (u₃ / 2 - u₁ * u₂ / 4 + u₁ ^ 3 / 16) := by
  have hu2 := hu.mul hu
  have hu3 := hu2.mul hu
  have hpoly : HasAsymp3 (fun s ↦ 1 + u s / 2 - u s ^ 2 / 8 + u s ^ 3 / 16) 1 (u₁ / 2)
      (u₂ / 2 - u₁ ^ 2 / 8) (u₃ / 2 - u₁ * u₂ / 4 + u₁ ^ 3 / 16) :=
    ((((hasAsymp3_const (1 : ℝ)).add (hu.smul_const (1 / 2 : ℝ))).sub
      (hu2.smul_const (1 / 8 : ℝ))).add (hu3.smul_const (1 / 16 : ℝ))).repack
      (fun s ↦ by simp only [smul_eq_mul]; ring) (by ring)
      (by simp only [smul_eq_mul]; ring) (by simp only [smul_eq_mul]; ring)
      (by simp only [smul_eq_mul]; ring)
  have hdiff : (fun s ↦ Real.sqrt (1 + u s) - (1 + u s / 2 - u s ^ 2 / 8 + u s ^ 3 / 16))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) := by
    have hu_small := eventually_abs_le_of_hasAsymp3_zero hu (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨C, hC⟩ := (isBigO_pow_four_of_isBigO_s hu.isBigO_s).bound
    refine IsBigO.of_bound (2 * C) ?_
    filter_upwards [hu_small, hC] with s hus hCs
    have hu_lb : -(1 / 2 : ℝ) ≤ u s := (abs_le.mp hus).1
    have hu_ub : u s ≤ 1 / 2 := (abs_le.mp hus).2
    let p : ℝ := 1 + u s / 2 - u s ^ 2 / 8 + u s ^ 3 / 16
    have hp_pos : 1 / 2 ≤ p := by
      have hsq : u s ^ 2 ≤ 1 / 4 := by nlinarith
      have hcb : -(1 / 8 : ℝ) ≤ u s ^ 3 := by nlinarith
      dsimp [p]; linarith
    have h1u_nn : 0 ≤ 1 + u s := by linarith
    have hsq_id : (Real.sqrt (1 + u s) - p) * (Real.sqrt (1 + u s) + p) =
        1 + u s - p ^ 2 := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt h1u_nn]
    have hpoly_id : 1 + u s - p ^ 2 =
        u s ^ 4 * (-(5 / 64) + u s / 64 - u s ^ 2 / 256) := by dsimp [p]; ring
    have hfactor : |-(5 / 64 : ℝ) + u s / 64 - u s ^ 2 / 256| ≤ 1 := by
      have hsq : 0 ≤ u s ^ 2 := sq_nonneg (u s)
      have hsq_ub : u s ^ 2 ≤ 1 / 4 := by nlinarith
      rw [abs_le]; constructor <;> linarith
    have hden_pos : 1 / 2 ≤ Real.sqrt (1 + u s) + p := by
      linarith [Real.sqrt_nonneg (1 + u s)]
    have hquot : Real.sqrt (1 + u s) - p = (1 + u s - p ^ 2) / (Real.sqrt (1 + u s) + p) :=
      eq_div_of_mul_eq (by linarith) hsq_id
    rw [show Real.sqrt (1 + u s) - (1 + u s / 2 - u s ^ 2 / 8 + u s ^ 3 / 16) =
        Real.sqrt (1 + u s) - p from rfl,
      hquot, hpoly_id, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by linarith : 0 < Real.sqrt (1 + u s) + p)]
    calc |u s ^ 4| * |-(5 / 64) + u s / 64 - u s ^ 2 / 256| / (Real.sqrt (1 + u s) + p)
        ≤ |u s ^ 4| * 1 / (1 / 2) := by gcongr
      _ = 2 * ‖u s ^ 4‖ := by rw [Real.norm_eq_abs]; ring
      _ ≤ 2 * (C * ‖s ^ 4‖) := by gcongr
      _ = 2 * C * ‖s ^ 4‖ := (mul_assoc _ _ _).symm
  rw [hasAsymp3_iff] at hpoly ⊢
  exact (hdiff.add hpoly).congr_left fun s ↦ by ring

/-- Square root `fun s ↦ Real.sqrt (b s)` of a `HasAsymp3` expansion with `0 < b₀`. -/
theorem HasAsymp3.sqrt {b : ℝ → ℝ} {b₀ b₁ b₂ b₃ : ℝ}
    (hb : HasAsymp3 b b₀ b₁ b₂ b₃) (hb₀ : 0 < b₀) :
    HasAsymp3 (fun s ↦ Real.sqrt (b s)) (Real.sqrt b₀)
      (b₁ / (2 * Real.sqrt b₀))
      ((4 * b₀ * b₂ - b₁ ^ 2) / (8 * b₀ * Real.sqrt b₀))
      ((8 * b₀ ^ 2 * b₃ - 4 * b₀ * b₁ * b₂ + b₁ ^ 3) / (16 * b₀ ^ 2 * Real.sqrt b₀)) := by
  have hu : HasAsymp3 (fun s ↦ (b s - b₀) / b₀) 0 (b₁ / b₀) (b₂ / b₀) (b₃ / b₀) :=
    ((hb.sub (hasAsymp3_const b₀)).smul_const b₀⁻¹).repack
      (fun s ↦ by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
      (by simp) (by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
      (by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
      (by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
  have hsqrt := (hasAsymp3_sqrt_one_add_aux hu).smul_const (Real.sqrt b₀)
  have hsq : Real.sqrt b₀ ^ 2 = b₀ := Real.sq_sqrt hb₀.le
  have hrt : Real.sqrt b₀ ≠ 0 := (Real.sqrt_pos.mpr hb₀).ne'
  refine hsqrt.repack (fun s ↦ ?_) (by simp)
    (by simp only [smul_eq_mul]; field_simp; rw [hsq]; ring)
    (by simp only [smul_eq_mul]; field_simp; rw [hsq]; ring)
    (by simp only [smul_eq_mul]; field_simp; rw [hsq]; ring)
  rw [smul_eq_mul, ← Real.sqrt_mul hb₀.le]
  congr 1; field_simp; ring

private lemma abs_le_mul_abs_of_hasDerivAt_zero {g g' : ℝ → ℝ} {C t : ℝ}
    (hg0 : g 0 = 0) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ segment ℝ (0 : ℝ) t, |g' x| ≤ C) : |g t| ≤ C * |t| := by
  have hmv := (convex_segment (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hg x).differentiableAt)
    (fun x hx ↦ by rw [(hg x).deriv, Real.norm_eq_abs]; exact hbound x hx)
    (left_mem_segment ℝ 0 t) (right_mem_segment ℝ 0 t)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hg0, sub_zero, sub_zero] at hmv
  exact hmv

private lemma abs_cos_sub_quadratic_le (t : ℝ) : |Real.cos t - (1 - t ^ 2 / 2)| ≤ |t| ^ 4 / 6 := by
  have h2 : ∀ x, HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2) (-x) x := fun x ↦
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by simp)
  have h := abs_le_mul_abs_of_hasDerivAt_zero (g := fun x ↦ Real.cos x - (1 - x ^ 2 / 2))
    (g' := fun x ↦ x - Real.sin x) (C := |t| ^ 3 / 6) (t := t) (by simp)
    (fun x ↦ ((Real.hasDerivAt_cos x).sub (h2 x)).congr_deriv (by ring))
    (fun x hx ↦ by
      have hxt := abs_mem_segment_zero_le hx
      exact (Real.abs_sub_sin_le x).trans (by gcongr))
  exact h.trans_eq (by ring)

private lemma abs_sin_sub_cubic_le (t : ℝ) :
    |Real.sin t - (t - t ^ 3 / 6)| ≤ |t| ^ 5 / 6 := by
  have hp : ∀ x, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (x ^ 2 / 2) x := fun x ↦
    ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
  have h := abs_le_mul_abs_of_hasDerivAt_zero (g := fun x ↦ Real.sin x - (x - x ^ 3 / 6))
    (g' := fun x ↦ Real.cos x - (1 - x ^ 2 / 2)) (C := |t| ^ 4 / 6) (t := t) (by simp)
    (fun x ↦ (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub (hp x)))
    (fun x hx ↦ by
      have hxt := abs_mem_segment_zero_le hx
      exact (abs_cos_sub_quadratic_le x).trans (by gcongr))
  exact h.trans_eq (by ring)

private lemma abs_arctan_sub_cubic_le (t : ℝ) :
    |Real.arctan t - (t - t ^ 3 / 3)| ≤ |t| ^ 5 := by
  have hp : ∀ x, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (x ^ 2) x := fun x ↦
    ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
  have hg : ∀ x, HasDerivAt (fun x : ℝ ↦ Real.arctan x - (x - x ^ 3 / 3))
      (x ^ 4 / (1 + x ^ 2)) x := fun x ↦ by
    refine ((Real.hasDerivAt_arctan x).sub ((hasDerivAt_id x).sub (hp x))).congr_deriv ?_
    have hne : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have h := abs_le_mul_abs_of_hasDerivAt_zero (g := fun x ↦ Real.arctan x - (x - x ^ 3 / 3))
    (g' := fun x ↦ x ^ 4 / (1 + x ^ 2)) (C := |t| ^ 4) (t := t) (by simp) hg fun x hx ↦ by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
    have hxt := abs_mem_segment_zero_le hx
    calc |x ^ 4| / (1 + x ^ 2) ≤ |x ^ 4| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by linarith [sq_nonneg x])
      _ = |x| ^ 4 := by rw [div_one, abs_pow]
      _ ≤ |t| ^ 4 := by gcongr
  exact h.trans_eq (by ring)

/-- Sine of a `HasAsymp3` expansion vanishing at `0⁺`. -/
theorem HasAsymp3.sin {u : ℝ → ℝ} {u₁ u₂ u₃ : ℝ} (hu : HasAsymp3 u 0 u₁ u₂ u₃) :
    HasAsymp3 (fun s ↦ Real.sin (u s)) 0 u₁ u₂ (u₃ - u₁ ^ 3 / 6) := by
  have hu3 := (hu.mul hu).mul hu
  have hpoly : HasAsymp3 (fun s ↦ u s - u s ^ 3 / 6) 0 u₁ u₂ (u₃ - u₁ ^ 3 / 6) :=
    (hu.sub (hu3.smul_const (1 / 6 : ℝ))).repack
      (fun s ↦ by simp only [smul_eq_mul]; ring) (by ring)
      (by simp only [smul_eq_mul]; ring) (by simp only [smul_eq_mul]; ring)
      (by simp only [smul_eq_mul]; ring)
  have hdiff : (fun s ↦ Real.sin (u s) - (u s - u s ^ 3 / 6)) =O[𝓝[>] (0 : ℝ)]
      (fun s : ℝ ↦ s ^ 4) := by
    have hu_small := eventually_abs_le_of_hasAsymp3_zero hu one_pos
    obtain ⟨C, hC⟩ := (isBigO_pow_four_of_isBigO_s hu.isBigO_s).bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hu_small, hC] with s hus hCs
    have hpow : |u s| ^ 5 ≤ |u s| ^ 4 :=
      pow_le_pow_of_le_one (abs_nonneg _) hus (by norm_num)
    have hnn : 0 ≤ |u s| ^ 4 := by positivity
    rw [Real.norm_eq_abs]
    calc |Real.sin (u s) - (u s - u s ^ 3 / 6)| ≤ |u s| ^ 5 / 6 := abs_sin_sub_cubic_le (u s)
      _ ≤ |u s| ^ 4 := by linarith
      _ = ‖u s ^ 4‖ := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ C * ‖s ^ 4‖ := hCs
  rw [hasAsymp3_iff] at hpoly ⊢
  exact (hdiff.add hpoly).congr_left fun s ↦ by ring

/-- Cosine of a `HasAsymp3` expansion vanishing at `0⁺`. -/
theorem HasAsymp3.cos {u : ℝ → ℝ} {u₁ u₂ u₃ : ℝ} (hu : HasAsymp3 u 0 u₁ u₂ u₃) :
    HasAsymp3 (fun s ↦ Real.cos (u s)) 1 0 (-(u₁ ^ 2 / 2)) (-(u₁ * u₂)) := by
  have hu2 := hu.mul hu
  have hpoly : HasAsymp3 (fun s ↦ 1 - u s ^ 2 / 2) 1 0 (-(u₁ ^ 2 / 2)) (-(u₁ * u₂)) :=
    ((hasAsymp3_const (1 : ℝ)).sub (hu2.smul_const (1 / 2 : ℝ))).repack
      (fun s ↦ by simp only [smul_eq_mul]; ring) (by ring) (by simp)
      (by simp only [smul_eq_mul]; ring) (by simp only [smul_eq_mul]; ring)
  have hdiff : (fun s ↦ Real.cos (u s) - (1 - u s ^ 2 / 2)) =O[𝓝[>] (0 : ℝ)]
      (fun s : ℝ ↦ s ^ 4) := by
    obtain ⟨C, hC⟩ := (isBigO_pow_four_of_isBigO_s hu.isBigO_s).bound
    refine IsBigO.of_bound (C / 6) ?_
    filter_upwards [hC] with s hCs
    rw [Real.norm_eq_abs]
    calc |Real.cos (u s) - (1 - u s ^ 2 / 2)| ≤ |u s| ^ 4 / 6 := abs_cos_sub_quadratic_le (u s)
      _ = ‖u s ^ 4‖ / 6 := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ (C * ‖s ^ 4‖) / 6 := by gcongr
      _ = C / 6 * ‖s ^ 4‖ := by ring
  rw [hasAsymp3_iff] at hpoly ⊢
  exact (hdiff.add hpoly).congr_left fun s ↦ by ring

/-- Arctangent of a `HasAsymp3` expansion vanishing at `0⁺`. -/
theorem HasAsymp3.arctan {u : ℝ → ℝ} {u₁ u₂ u₃ : ℝ} (hu : HasAsymp3 u 0 u₁ u₂ u₃) :
    HasAsymp3 (fun s ↦ Real.arctan (u s)) 0 u₁ u₂ (u₃ - u₁ ^ 3 / 3) := by
  have hu3 := (hu.mul hu).mul hu
  have hpoly : HasAsymp3 (fun s ↦ u s - u s ^ 3 / 3) 0 u₁ u₂ (u₃ - u₁ ^ 3 / 3) :=
    (hu.sub (hu3.smul_const (1 / 3 : ℝ))).repack
      (fun s ↦ by simp only [smul_eq_mul]; ring) (by ring)
      (by simp only [smul_eq_mul]; ring) (by simp only [smul_eq_mul]; ring)
      (by simp only [smul_eq_mul]; ring)
  have hdiff : (fun s ↦ Real.arctan (u s) - (u s - u s ^ 3 / 3)) =O[𝓝[>] (0 : ℝ)]
      (fun s : ℝ ↦ s ^ 4) := by
    have hu_small := eventually_abs_le_of_hasAsymp3_zero hu one_pos
    obtain ⟨C, hC⟩ := (isBigO_pow_four_of_isBigO_s hu.isBigO_s).bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hu_small, hC] with s hus hCs
    have h54 : |u s| ^ 5 ≤ |u s| ^ 4 :=
      pow_le_pow_of_le_one (abs_nonneg _) hus (by norm_num)
    rw [Real.norm_eq_abs]
    calc |Real.arctan (u s) - (u s - u s ^ 3 / 3)| ≤ |u s| ^ 5 := abs_arctan_sub_cubic_le (u s)
      _ ≤ |u s| ^ 4 := h54
      _ = ‖u s ^ 4‖ := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ C * ‖s ^ 4‖ := hCs
  rw [hasAsymp3_iff] at hpoly ⊢
  exact (hdiff.add hpoly).congr_left fun s ↦ by ring

/-- Four-quadrant arctangent `atan2 y x = Complex.arg (x + y * I)` in `(-π, π]`. -/
def atan2 (y x : ℝ) : ℝ :=
  Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)

/-- Definitional unfolding lemma for `PaperLib.NumericalAnalysis.atan2`. -/
theorem atan2_def (y x : ℝ) : atan2 y x = Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) := by
  rw [atan2]

private lemma norm_add_mul_I_eq_sqrt (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  simpa [sq] using Complex.norm_add_mul_I x y

/-- Cosine of `atan2 y x` for `(x, y) ≠ (0, 0)`. -/
theorem cos_atan2 {y x : ℝ} (h : (x, y) ≠ (0, 0)) :
    Real.cos (atan2 y x) = x / Real.sqrt (x ^ 2 + y ^ 2) := by
  have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro hz
    apply h
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    exact Prod.ext hre him
  rw [atan2_def, Complex.cos_arg hne, norm_add_mul_I_eq_sqrt]
  simp

/-- Sine of `atan2 y x`. -/
theorem sin_atan2 (y x : ℝ) : Real.sin (atan2 y x) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [atan2_def, Complex.sin_arg, norm_add_mul_I_eq_sqrt]
  simp

/-- In the right half-plane `0 < x`, `atan2 y x` agrees with `Real.arctan (y / x)`. -/
theorem atan2_eq_arctan_div_of_pos {y x : ℝ} (hx : 0 < x) :
    atan2 y x = Real.arctan (y / x) := by
  rw [atan2_def, Complex.arg_of_re_nonneg (by simp [hx.le]), Real.arctan_eq_arcsin,
    norm_add_mul_I_eq_sqrt]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  congr 1
  have hden : Real.sqrt (1 + (y / x) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / x := by
    have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  rw [hden, div_div_div_cancel_right₀ hx.ne']

/-- Third-order asymptotic expansion of `fun s ↦ atan2 (y s) (x s)` when `y 0⁺ = 0` and
`x 0⁺ = x₀ > 0`. -/
theorem HasAsymp3.atan2_of_pos {y x : ℝ → ℝ} {y₁ y₂ y₃ x₀ x₁ x₂ x₃ : ℝ}
    (hy : HasAsymp3 y 0 y₁ y₂ y₃) (hx : HasAsymp3 x x₀ x₁ x₂ x₃) (hx₀ : 0 < x₀) :
    HasAsymp3 (fun s ↦ atan2 (y s) (x s)) 0 (y₁ / x₀) ((x₀ * y₂ - x₁ * y₁) / x₀ ^ 2)
      ((3 * x₀ ^ 2 * y₃ - 3 * x₀ * x₁ * y₂ + 3 * (x₁ ^ 2 - x₀ * x₂) * y₁ - y₁ ^ 3) /
        (3 * x₀ ^ 3)) := by
  have hq := (hasAsymp3_div_of_zero hy hx hx₀.ne').arctan
  have heq : (fun s ↦ Real.arctan (y s / x s)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun s ↦ atan2 (y s) (x s)) := by
    filter_upwards [hx.eventually_pos hx₀] with s hs
    exact (atan2_eq_arctan_div_of_pos hs).symm
  have h := hq.congr_eventuallyEq heq
  have hc3 : (x₀ ^ 2 * y₃ - x₀ * x₁ * y₂ + (x₁ ^ 2 - x₀ * x₂) * y₁) / x₀ ^ 3 - (y₁ / x₀) ^ 3 / 3 =
      (3 * x₀ ^ 2 * y₃ - 3 * x₀ * x₁ * y₂ + 3 * (x₁ ^ 2 - x₀ * x₂) * y₁ - y₁ ^ 3) /
        (3 * x₀ ^ 3) := by
    field_simp
  rwa [hc3] at h

private lemma one_add_div_sq_eq {x y : ℝ} (hx : x < 0) :
    Real.sqrt (1 + (y / x) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / (-x) := by
  have hxne : x ≠ 0 := hx.ne
  have hsq : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / (-x) ^ 2 := by field_simp
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]

/-- Third-order asymptotic expansion of `fun s ↦ Real.cos (Real.pi + atan2 (y s) (x s))`
when `y 0⁺ = 0` and `x 0⁺ = x₀ < 0`. -/
theorem HasAsymp3.cos_pi_add_atan2_of_neg {y x : ℝ → ℝ} {y₁ y₂ y₃ x₀ x₁ x₂ x₃ : ℝ}
    (hy : HasAsymp3 y 0 y₁ y₂ y₃) (hx : HasAsymp3 x x₀ x₁ x₂ x₃) (hx₀ : x₀ < 0) :
    HasAsymp3 (fun s ↦ Real.cos (Real.pi + atan2 (y s) (x s))) 1 0
      (-(y₁ ^ 2 / (2 * x₀ ^ 2))) (y₁ * (x₁ * y₁ - x₀ * y₂) / x₀ ^ 3) := by
  have hq := hasAsymp3_div_of_zero hy hx hx₀.ne
  have hrad := ((hasAsymp3_const (1 : ℝ)).add hq.sq).sqrt (by norm_num : (0 : ℝ) < 1 + 0 ^ 2)
  have hinv := (hasAsymp3_const (1 : ℝ)).div hrad (by norm_num)
  have hev : (fun s ↦ 1 / Real.sqrt (1 + (y s / x s) ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun s ↦ Real.cos (Real.pi + atan2 (y s) (x s))) := by
    filter_upwards [hx.eventually_neg hx₀] with s hs
    have hne : (x s, y s) ≠ (0, 0) := fun hxy ↦ hs.ne (congrArg Prod.fst hxy)
    rw [add_comm Real.pi, Real.cos_add_pi, cos_atan2 hne, one_add_div_sq_eq hs, one_div_div]
    ring
  have h := hinv.congr_eventuallyEq hev
  have hrt : Real.sqrt (1 + 0 ^ 2) = 1 := by norm_num
  exact h.repack (fun _ ↦ rfl) (by norm_num) (by simp)
    (by rw [hrt]; field_simp; ring) (by rw [hrt]; field_simp; ring)

/-- Third-order asymptotic expansion of `fun s ↦ Real.sin (Real.pi + atan2 (y s) (x s))`
when `y 0⁺ = 0` and `x 0⁺ = x₀ < 0`. -/
theorem HasAsymp3.sin_pi_add_atan2_of_neg {y x : ℝ → ℝ} {y₁ y₂ y₃ x₀ x₁ x₂ x₃ : ℝ}
    (hy : HasAsymp3 y 0 y₁ y₂ y₃) (hx : HasAsymp3 x x₀ x₁ x₂ x₃) (hx₀ : x₀ < 0) :
    HasAsymp3 (fun s ↦ Real.sin (Real.pi + atan2 (y s) (x s))) 0 (y₁ / x₀)
      ((x₀ * y₂ - x₁ * y₁) / x₀ ^ 2)
      ((2 * x₀ ^ 2 * y₃ - 2 * x₀ * x₁ * y₂ + 2 * (x₁ ^ 2 - x₀ * x₂) * y₁ - y₁ ^ 3) /
        (2 * x₀ ^ 3)) := by
  have hq := hasAsymp3_div_of_zero hy hx hx₀.ne
  have hrad := ((hasAsymp3_const (1 : ℝ)).add hq.sq).sqrt (by norm_num : (0 : ℝ) < 1 + 0 ^ 2)
  have hdiv := hq.div hrad (by norm_num)
  have hev : (fun s ↦ (y s / x s) / Real.sqrt (1 + (y s / x s) ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun s ↦ Real.sin (Real.pi + atan2 (y s) (x s))) := by
    filter_upwards [hx.eventually_neg hx₀] with s hs
    have hxne : x s ≠ 0 := hs.ne
    rw [add_comm Real.pi, Real.sin_add_pi, sin_atan2, one_add_div_sq_eq hs]
    field_simp
  have h := hdiv.congr_eventuallyEq hev
  have hrt : Real.sqrt (1 + 0 ^ 2) = 1 := by norm_num
  have hxne : x₀ ≠ 0 := hx₀.ne
  exact h.repack (fun _ ↦ rfl) (by simp) (by rw [hrt]; field_simp; ring)
    (by rw [hrt]; field_simp; ring) (by rw [hrt]; field_simp; ring)

end AnalyticCombinators

/-! ### 4. Specializations to `EuclideanSpace ℝ (Fin 3)` and `ℍ[ℝ]` -/

section VectorAndQuaternion

private lemma norm_euclidean_fin3_le_sum (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1| + |v 2|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
  exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp hsq

/-- Assemble a `HasAsymp3` expansion in `EuclideanSpace ℝ (Fin 3)` from its three coordinate
expansions. -/
theorem HasAsymp3.of_euclidean_fin3 {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {c₀ c₁ c₂ c₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoord : ∀ i : Fin 3,
      HasAsymp3 (fun s ↦ f s i) (c₀ i) (c₁ i) (c₂ i) (c₃ i)) :
    HasAsymp3 f c₀ c₁ c₂ c₃ := by
  obtain ⟨C₀, hC₀⟩ := (hcoord 0).isBigO_sub.bound
  obtain ⟨C₁, hC₁⟩ := (hcoord 1).isBigO_sub.bound
  obtain ⟨C₂, hC₂⟩ := (hcoord 2).isBigO_sub.bound
  rw [hasAsymp3_iff]
  refine IsBigO.of_bound (C₀ + C₁ + C₂) ?_
  filter_upwards [hC₀, hC₁, hC₂] with s hs₀ hs₁ hs₂
  have h0 : |f s 0 - (c₀ 0 + s * c₁ 0 + s ^ 2 * c₂ 0 + s ^ 3 * c₃ 0)| ≤ C₀ * ‖s ^ 4‖ := by
    simpa [Real.norm_eq_abs] using hs₀
  have h1 : |f s 1 - (c₀ 1 + s * c₁ 1 + s ^ 2 * c₂ 1 + s ^ 3 * c₃ 1)| ≤ C₁ * ‖s ^ 4‖ := by
    simpa [Real.norm_eq_abs] using hs₁
  have h2 : |f s 2 - (c₀ 2 + s * c₁ 2 + s ^ 2 * c₂ 2 + s ^ 3 * c₃ 2)| ≤ C₂ * ‖s ^ 4‖ := by
    simpa [Real.norm_eq_abs] using hs₂
  have hsum := norm_euclidean_fin3_le_sum (f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃))
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hsum
  calc ‖f s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)‖
      ≤ C₀ * ‖s ^ 4‖ + C₁ * ‖s ^ 4‖ + C₂ * ‖s ^ 4‖ := by linarith
    _ = (C₀ + C₁ + C₂) * ‖s ^ 4‖ := by ring

/-- Project a `HasAsymp3` expansion in `EuclideanSpace ℝ (Fin 3)` onto its `i`-th coordinate. -/
theorem HasAsymp3.euclidean_proj {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {c₀ c₁ c₂ c₃ : EuclideanSpace ℝ (Fin 3)} (hf : HasAsymp3 f c₀ c₁ c₂ c₃) (i : Fin 3) :
    HasAsymp3 (fun s ↦ f s i) (c₀ i) (c₁ i) (c₂ i) (c₃ i) :=
  hasAsymp3_linear (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) zero_le_one (fun v ↦ by rw [one_mul]; exact PiLp.norm_apply_le v i) hf

/-- Assemble a `HasAsymp3` expansion for `s ↦ WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s]` in
`EuclideanSpace ℝ (Fin 3)` from three scalar component expansions. -/
theorem hasAsymp3_euclidean_fin3_mk {f₀ f₁ f₂ : ℝ → ℝ}
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ d₀ d₁ d₂ d₃ : ℝ}
    (h0 : HasAsymp3 f₀ a₀ a₁ a₂ a₃) (h1 : HasAsymp3 f₁ b₀ b₁ b₂ b₃)
    (h2 : HasAsymp3 f₂ d₀ d₁ d₂ d₃) :
    HasAsymp3 (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![a₀, b₀, d₀]) (WithLp.toLp 2 ![a₁, b₁, d₁])
      (WithLp.toLp 2 ![a₂, b₂, d₂]) (WithLp.toLp 2 ![a₃, b₃, d₃]) := by
  refine HasAsymp3.of_euclidean_fin3 fun i ↦ ?_
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- Inner product of two `HasAsymp3` expansions in any real inner product space. -/
theorem HasAsymp3.inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℝ → E} {u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : E}
    (hu : HasAsymp3 u u₀ u₁ u₂ u₃) (hv : HasAsymp3 v v₀ v₁ v₂ v₃) :
    HasAsymp3 (fun s ↦ ⟪u s, v s⟫) ⟪u₀, v₀⟫ (⟪u₀, v₁⟫ + ⟪u₁, v₀⟫)
      (⟪u₀, v₂⟫ + ⟪u₁, v₁⟫ + ⟪u₂, v₀⟫)
      (⟪u₀, v₃⟫ + ⟪u₁, v₂⟫ + ⟪u₂, v₁⟫ + ⟪u₃, v₀⟫) :=
  hasAsymp3_bilinear (fun x y : E ↦ ⟪x, y⟫) inner_add_left inner_add_right
    (fun r x y ↦ real_inner_smul_left x y r) (fun r x y ↦ real_inner_smul_right x y r)
    zero_le_one (fun x y ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_real_inner_le_norm x y)
    hu hv

/-- Inner product of two `HasAsymp3` expansions in `EuclideanSpace ℝ (Fin 3)`. -/
theorem HasAsymp3.inner_fin3 {u v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)}
    (hu : HasAsymp3 u u₀ u₁ u₂ u₃) (hv : HasAsymp3 v v₀ v₁ v₂ v₃) :
    HasAsymp3 (fun s ↦ ⟪u s, v s⟫) ⟪u₀, v₀⟫ (⟪u₀, v₁⟫ + ⟪u₁, v₀⟫)
      (⟪u₀, v₂⟫ + ⟪u₁, v₁⟫ + ⟪u₂, v₀⟫)
      (⟪u₀, v₃⟫ + ⟪u₁, v₂⟫ + ⟪u₂, v₁⟫ + ⟪u₃, v₀⟫) :=
  hu.inner hv

/-- Cross product of two `HasAsymp3` expansions in `EuclideanSpace ℝ (Fin 3)`. -/
theorem HasAsymp3.cross_fin3 {u v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)}
    (hu : HasAsymp3 u u₀ u₁ u₂ u₃) (hv : HasAsymp3 v v₀ v₁ v₂ v₃) :
    HasAsymp3 (fun s ↦ WithLp.toLp 2 (WithLp.ofLp (u s) ⨯₃ WithLp.ofLp (v s)))
      (WithLp.toLp 2 (WithLp.ofLp u₀ ⨯₃ WithLp.ofLp v₀))
      (WithLp.toLp 2 (WithLp.ofLp u₀ ⨯₃ WithLp.ofLp v₁) +
        WithLp.toLp 2 (WithLp.ofLp u₁ ⨯₃ WithLp.ofLp v₀))
      (WithLp.toLp 2 (WithLp.ofLp u₀ ⨯₃ WithLp.ofLp v₂) +
        WithLp.toLp 2 (WithLp.ofLp u₁ ⨯₃ WithLp.ofLp v₁) +
        WithLp.toLp 2 (WithLp.ofLp u₂ ⨯₃ WithLp.ofLp v₀))
      (WithLp.toLp 2 (WithLp.ofLp u₀ ⨯₃ WithLp.ofLp v₃) +
        WithLp.toLp 2 (WithLp.ofLp u₁ ⨯₃ WithLp.ofLp v₂) +
        WithLp.toLp 2 (WithLp.ofLp u₂ ⨯₃ WithLp.ofLp v₁) +
        WithLp.toLp 2 (WithLp.ofLp u₃ ⨯₃ WithLp.ofLp v₀)) := by
  refine hasAsymp3_bilinear
    (fun x y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp y))
    (fun x₁ x₂ y ↦ by ext i; simp [map_add])
    (fun x y₁ y₂ ↦ by ext i; simp [map_add])
    (fun r x y ↦ by rw [show WithLp.ofLp (r • x) = r • WithLp.ofLp x from rfl, map_smul]; rfl)
    (fun r x y ↦ by rw [show WithLp.ofLp (r • y) = r • WithLp.ofLp y from rfl, map_smul]; rfl)
    zero_le_one (fun x y ↦ ?_) hu hv
  rw [one_mul, InnerProductGeometry.norm_ofLp_crossProduct]
  calc ‖x‖ * ‖y‖ * Real.sin (InnerProductGeometry.angle x y)
      ≤ ‖x‖ * ‖y‖ * 1 := by
        gcongr
        exact Real.sin_le_one _
    _ = ‖x‖ * ‖y‖ := mul_one _

private lemma norm_quaternion_le_sum (q : ℍ[ℝ]) :
    ‖q‖ ≤ |q.re| + |q.imI| + |q.imJ| + |q.imK| := by
  have hsq : ‖q‖ ^ 2 ≤ (|q.re| + |q.imI| + |q.imJ| + |q.imK|) ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      ← sq_abs q.re, ← sq_abs q.imI, ← sq_abs q.imJ, ← sq_abs q.imK]
    nlinarith [abs_nonneg q.re, abs_nonneg q.imI, abs_nonneg q.imJ, abs_nonneg q.imK]
  exact (sq_le_sq₀ (norm_nonneg q) (by positivity)).mp hsq

/-- Assemble a `HasAsymp3` expansion in `ℍ[ℝ]` from its four component expansions. -/
theorem HasAsymp3.of_quaternion {q : ℝ → ℍ[ℝ]} {c₀ c₁ c₂ c₃ : ℍ[ℝ]}
    (hre : HasAsymp3 (fun s ↦ (q s).re) c₀.re c₁.re c₂.re c₃.re)
    (hi : HasAsymp3 (fun s ↦ (q s).imI) c₀.imI c₁.imI c₂.imI c₃.imI)
    (hj : HasAsymp3 (fun s ↦ (q s).imJ) c₀.imJ c₁.imJ c₂.imJ c₃.imJ)
    (hk : HasAsymp3 (fun s ↦ (q s).imK) c₀.imK c₁.imK c₂.imK c₃.imK) :
    HasAsymp3 q c₀ c₁ c₂ c₃ := by
  obtain ⟨Cr, hCr⟩ := hre.isBigO_sub.bound
  obtain ⟨Ci, hCi⟩ := hi.isBigO_sub.bound
  obtain ⟨Cj, hCj⟩ := hj.isBigO_sub.bound
  obtain ⟨Ck, hCk⟩ := hk.isBigO_sub.bound
  rw [hasAsymp3_iff]
  refine IsBigO.of_bound (Cr + Ci + Cj + Ck) ?_
  filter_upwards [hCr, hCi, hCj, hCk] with s hsr hsi hsj hsk
  let d : ℍ[ℝ] := q s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)
  have hdr : |d.re| ≤ Cr * ‖s ^ 4‖ := by simpa [d, Real.norm_eq_abs] using hsr
  have hdi : |d.imI| ≤ Ci * ‖s ^ 4‖ := by simpa [d, Real.norm_eq_abs] using hsi
  have hdj : |d.imJ| ≤ Cj * ‖s ^ 4‖ := by simpa [d, Real.norm_eq_abs] using hsj
  have hdk : |d.imK| ≤ Ck * ‖s ^ 4‖ := by simpa [d, Real.norm_eq_abs] using hsk
  have hsum := norm_quaternion_le_sum d
  calc ‖q s - (c₀ + s • c₁ + (s ^ 2) • c₂ + (s ^ 3) • c₃)‖ = ‖d‖ := rfl
    _ ≤ |d.re| + |d.imI| + |d.imJ| + |d.imK| := hsum
    _ ≤ Cr * ‖s ^ 4‖ + Ci * ‖s ^ 4‖ + Cj * ‖s ^ 4‖ + Ck * ‖s ^ 4‖ := by linarith
    _ = (Cr + Ci + Cj + Ck) * ‖s ^ 4‖ := by ring

private lemma abs_quat_coord_le_norm (q : ℍ[ℝ]) :
    |q.re| ≤ ‖q‖ ∧ |q.imI| ≤ ‖q‖ ∧ |q.imJ| ≤ ‖q‖ ∧ |q.imK| ≤ ‖q‖ := by
  have hsq : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q‖ ^ 2 := by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have hle (x : ℝ) (hx : x ^ 2 ≤ ‖q‖ ^ 2) : |x| ≤ ‖q‖ := by
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg q)] using Real.sqrt_le_sqrt hx
  refine ⟨hle _ ?_, hle _ ?_, hle _ ?_, hle _ ?_⟩ <;>
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

/-- Scalar part `re` of a quaternion `HasAsymp3` expansion. -/
theorem HasAsymp3.quaternion_re {q : ℝ → ℍ[ℝ]} {c₀ c₁ c₂ c₃ : ℍ[ℝ]}
    (hq : HasAsymp3 q c₀ c₁ c₂ c₃) :
    HasAsymp3 (fun s ↦ (q s).re) c₀.re c₁.re c₂.re c₃.re :=
  hasAsymp3_linear (fun x : ℍ[ℝ] ↦ x.re) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    zero_le_one (fun x ↦ by rw [one_mul, Real.norm_eq_abs]; exact (abs_quat_coord_le_norm x).1) hq

/-- First imaginary part `imI` of a quaternion `HasAsymp3` expansion. -/
theorem HasAsymp3.quaternion_imI {q : ℝ → ℍ[ℝ]} {c₀ c₁ c₂ c₃ : ℍ[ℝ]}
    (hq : HasAsymp3 q c₀ c₁ c₂ c₃) :
    HasAsymp3 (fun s ↦ (q s).imI) c₀.imI c₁.imI c₂.imI c₃.imI :=
  hasAsymp3_linear (fun x : ℍ[ℝ] ↦ x.imI) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    zero_le_one (fun x ↦ by rw [one_mul, Real.norm_eq_abs]; exact (abs_quat_coord_le_norm x).2.1)
    hq

/-- Second imaginary part `imJ` of a quaternion `HasAsymp3` expansion. -/
theorem HasAsymp3.quaternion_imJ {q : ℝ → ℍ[ℝ]} {c₀ c₁ c₂ c₃ : ℍ[ℝ]}
    (hq : HasAsymp3 q c₀ c₁ c₂ c₃) :
    HasAsymp3 (fun s ↦ (q s).imJ) c₀.imJ c₁.imJ c₂.imJ c₃.imJ :=
  hasAsymp3_linear (fun x : ℍ[ℝ] ↦ x.imJ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    zero_le_one
    (fun x ↦ by rw [one_mul, Real.norm_eq_abs]; exact (abs_quat_coord_le_norm x).2.2.1) hq

/-- Third imaginary part `imK` of a quaternion `HasAsymp3` expansion. -/
theorem HasAsymp3.quaternion_imK {q : ℝ → ℍ[ℝ]} {c₀ c₁ c₂ c₃ : ℍ[ℝ]}
    (hq : HasAsymp3 q c₀ c₁ c₂ c₃) :
    HasAsymp3 (fun s ↦ (q s).imK) c₀.imK c₁.imK c₂.imK c₃.imK :=
  hasAsymp3_linear (fun x : ℍ[ℝ] ↦ x.imK) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    zero_le_one
    (fun x ↦ by rw [one_mul, Real.norm_eq_abs]; exact (abs_quat_coord_le_norm x).2.2.2) hq

/-- Quaternion multiplication of two `HasAsymp3` expansions in `ℍ[ℝ]`. -/
theorem HasAsymp3.quaternion_mul {p q : ℝ → ℍ[ℝ]} {p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℍ[ℝ]}
    (hp : HasAsymp3 p p₀ p₁ p₂ p₃) (hq : HasAsymp3 q q₀ q₁ q₂ q₃) :
    HasAsymp3 (fun s ↦ p s * q s) (p₀ * q₀) (p₀ * q₁ + p₁ * q₀)
      (p₀ * q₂ + p₁ * q₁ + p₂ * q₀) (p₀ * q₃ + p₁ * q₂ + p₂ * q₁ + p₃ * q₀) :=
  hasAsymp3_bilinear (fun x y : ℍ[ℝ] ↦ x * y) add_mul mul_add
    (fun r x y ↦ smul_mul_assoc r x y) (fun r x y ↦ mul_smul_comm r x y)
    zero_le_one (fun x y ↦ by rw [one_mul, norm_mul]) hp hq

/-- Quaternion conjugation `star` of a `HasAsymp3` expansion in `ℍ[ℝ]`. -/
theorem HasAsymp3.quaternion_star {q : ℝ → ℍ[ℝ]} {c₀ c₁ c₂ c₃ : ℍ[ℝ]}
    (hq : HasAsymp3 q c₀ c₁ c₂ c₃) :
    HasAsymp3 (fun s ↦ star (q s)) (star c₀) (star c₁) (star c₂) (star c₃) :=
  hasAsymp3_linear (fun x : ℍ[ℝ] ↦ star x) star_sub star_add
    (fun r x ↦ QuaternionAlgebra.star_smul r x) zero_le_one
    (fun x ↦ by rw [one_mul, Quaternion.norm_star]) hq

/-- Assemble a `HasAsymp3` expansion for `s ↦ (⟨r s, i s, j s, k s⟩ : ℍ[ℝ])` from four
scalar component expansions. -/
theorem hasAsymp3_quaternion_mk {r i j k : ℝ → ℝ}
    {r₀ r₁ r₂ r₃ i₀ i₁ i₂ i₃ j₀ j₁ j₂ j₃ k₀ k₁ k₂ k₃ : ℝ}
    (hr : HasAsymp3 r r₀ r₁ r₂ r₃) (hi : HasAsymp3 i i₀ i₁ i₂ i₃)
    (hj : HasAsymp3 j j₀ j₁ j₂ j₃) (hk : HasAsymp3 k k₀ k₁ k₂ k₃) :
    HasAsymp3 (fun s ↦ (⟨r s, i s, j s, k s⟩ : ℍ[ℝ]))
      ⟨r₀, i₀, j₀, k₀⟩ ⟨r₁, i₁, j₁, k₁⟩ ⟨r₂, i₂, j₂, k₂⟩ ⟨r₃, i₃, j₃, k₃⟩ :=
  HasAsymp3.of_quaternion hr hi hj hk

end VectorAndQuaternion

/-! ### 5. Concrete nontrivial asymptotic expansion witnesses -/

section Witnesses

/-- Concrete witness: third-order asymptotic expansion of `s ↦ Real.sqrt (1 + s)` at `0⁺`. -/
theorem hasAsymp3_sqrt_one_add :
    HasAsymp3 (fun s : ℝ ↦ Real.sqrt (1 + s)) 1 (1 / 2) (-(1 / 8)) (1 / 16) := by
  have h1s := (hasAsymp3_const (1 : ℝ)).add hasAsymp3_id
  have hsq := h1s.sqrt (by norm_num : (0 : ℝ) < 1 + 0)
  convert hsq using 1 <;> norm_num

/-- Concrete witness: third-order asymptotic expansion of `s ↦ Real.arctan (2 * s)` at `0⁺`. -/
theorem hasAsymp3_arctan_two_mul :
    HasAsymp3 (fun s : ℝ ↦ Real.arctan (2 * s)) 0 2 0 (-(8 / 3)) := by
  have h2s : HasAsymp3 (fun s : ℝ ↦ 2 * s) 0 2 0 0 := by
    simpa only [smul_eq_mul, mul_zero, mul_one] using hasAsymp3_id.smul_const (2 : ℝ)
  have harc := h2s.arctan
  convert harc using 1
  norm_num

/-- Concrete witness: third-order expansion of `s ↦ Real.cos (Real.pi + atan2 s (-1))` at `0⁺`. -/
private theorem hasAsymp3_cos_pi_add_atan2_witness :
    HasAsymp3 (fun s : ℝ ↦ Real.cos (Real.pi + atan2 s (-1))) 1 0 (-(1 / 2)) 0 := by
  have h := hasAsymp3_id.cos_pi_add_atan2_of_neg (hasAsymp3_const (-1 : ℝ)) (by norm_num)
  convert h using 1 <;> norm_num

/-- Concrete witness: third-order expansion of `s ↦ Real.sin (Real.pi + atan2 s (-1))` at `0⁺`. -/
private theorem hasAsymp3_sin_pi_add_atan2_witness :
    HasAsymp3 (fun s : ℝ ↦ Real.sin (Real.pi + atan2 s (-1))) 0 (-1) 0 (1 / 2) := by
  have h := hasAsymp3_id.sin_pi_add_atan2_of_neg (hasAsymp3_const (-1 : ℝ)) (by norm_num)
  convert h using 1 <;> norm_num

end Witnesses

end PaperLib.NumericalAnalysis
