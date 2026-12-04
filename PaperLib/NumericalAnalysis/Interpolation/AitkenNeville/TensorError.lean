module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import PaperLib.NumericalAnalysis.Approximation.LowerGrid.Basic
public import PaperLib.NumericalAnalysis.FiniteVolume.TENO

import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Univariate and Tensor-Product Lagrange Derivative Error Bounds Without Quasi-Uniformity

High-order derivative remainder and stability bounds for univariate and multivariate tensor-product
Lagrange polynomial interpolation on arbitrary pairwise distinct nodes without any quasi-uniformity
restriction on node spacing.

1. **Univariate Rolle derivative remainder and stability (`namespace PaperLib.Lagrange`)**: for
   `a < b`, pairwise distinct nodes `ξ : Fin (M + 1) → ℝ` in `[a, b]`, `m ≤ M`, and
   `f ∈ C^{M+1}([a, b])`, inductive application of Rolle's theorem produces `M + 1 - m` strictly
   increasing zeros of the `m`-th error derivative in `[a, b]`, yielding both the
   `O((b - a)^{M+1-m})` derivative remainder estimate
   `PaperLib.Lagrange.abs_iteratedDerivWithin_sub_interpolate_le` and the node-spacing-free
   derivative stability bound `PaperLib.Lagrange.abs_eval_iterate_derivative_interpolate_le`.
2. **Iterated coordinate partial derivatives (`namespace PaperLib.LowerGrid`)**: multi-index
   coordinate partial differentiation `PaperLib.LowerGrid.iteratedPartialDeriv`, establishing
   smoothness preservation, symmetry and additivity of mixed partial derivatives, linearity, the
   separable product rule `PaperLib.LowerGrid.iteratedPartialDeriv_prod`, and the exact evaluation
   bridge `PaperLib.LowerGrid.iteratedPartialDeriv_eval_mvPolynomial` to
   `NumericalAnalysis.FiniteVolume.mvPolyMultiPartial`.
3. **Multivariate tensor-product mixed-partial remainder (`namespace PaperLib.LowerGrid`)**: partial
   tensor-product interpolation operators `PaperLib.LowerGrid.partialBoxInterp`, coordinatewise
   stability without quasi-uniformity, and uniform `O(H^{M + 1 - sup α})` mixed-partial error
   bounds `PaperLib.LowerGrid.abs_iteratedPartialDeriv_sub_boxInterpPoly_le_of_bound` and
   `PaperLib.LowerGrid.abs_iteratedPartialDeriv_sub_boxInterpPoly_le` for `C^{(M+1)d}` functions on
   Cartesian boxes of side length at most `H ≤ 1`, together with the `α = 0` value
   specializations.

## Main declarations

* `PaperLib.Lagrange.abs_iteratedDerivWithin_sub_interpolate_le`,
  `PaperLib.Lagrange.abs_eval_iterate_derivative_interpolate_le`,
  `PaperLib.Lagrange.abs_iteratedDeriv_sub_interpolate_le`,
  `PaperLib.Lagrange.abs_eval_iterate_derivative_interpolate_le_of_contDiff`: univariate Rolle
  `m`-th derivative remainder and node-spacing-free derivative stability bounds.
* `PaperLib.LowerGrid.iteratedPartialDeriv`,
  `PaperLib.LowerGrid.contDiff_iteratedPartialDeriv_of_le`,
  `PaperLib.LowerGrid.contDiff_iteratedPartialDeriv`,
  `PaperLib.LowerGrid.contDiff_top_iteratedPartialDeriv`,
  `PaperLib.LowerGrid.continuous_iteratedPartialDeriv`,
  `PaperLib.LowerGrid.iteratedPartialDeriv_iteratedPartialDeriv`,
  `PaperLib.LowerGrid.iteratedPartialDeriv_add`, `PaperLib.LowerGrid.iteratedPartialDeriv_sub`,
  `PaperLib.LowerGrid.iteratedPartialDeriv_smul`,
  `PaperLib.LowerGrid.iteratedPartialDeriv_finset_sum`,
  `PaperLib.LowerGrid.iteratedPartialDeriv_prod`,
  `PaperLib.LowerGrid.iteratedPartialDeriv_eval_mvPolynomial`: iterated coordinate partial
  derivatives and their algebraic/analytic calculus API.
* `PaperLib.LowerGrid.partialBoxInterp`,
  `PaperLib.LowerGrid.partialBoxInterp_last_eq_eval_boxInterpPoly`,
  `PaperLib.LowerGrid.abs_eval_mvPolyMultiPartial_boxInterpPoly_le_of_bound`,
  `PaperLib.LowerGrid.abs_iteratedPartialDeriv_sub_boxInterpPoly_le_of_bound`,
  `PaperLib.LowerGrid.abs_sub_boxInterpPoly_le_of_bound`,
  `PaperLib.LowerGrid.abs_iteratedPartialDeriv_sub_boxInterpPoly_le`,
  `PaperLib.LowerGrid.abs_sub_boxInterpPoly_le`: partial tensor-product operators, mixed-partial
  stability, and uniform tensor-product Lagrange value and derivative error bounds.

## References

* Endre Süli and David F. Mayers, *An Introduction to Numerical Analysis*, Cambridge Univ. Press,
  2003 (DOI: `10.1017/cbo9780511801181`).
* M. J. D. Powell, *Approximation Theory and Methods*, Cambridge Univ. Press, 1981
  (DOI: `10.1017/cbo9781139171502`).
* Lloyd N. Trefethen, *Approximation Theory and Approximation Practice, Extended Edition*, SIAM,
  2019 (DOI: `10.1137/1.9781611975949`).
* Alfio Quarteroni, Riccardo Sacco, and Fausto Saleri, *Numerical Mathematics*, Texts in Applied
  Mathematics, Springer, 2006 (DOI: `10.1007/b98885`).
* Mariano Gasca and Thomas Sauer, "Polynomial interpolation in several variables", *Adv. Comput.
  Math.* **12** (2000), 377–410 (DOI: `10.1023/a:1018981505752`).
* Bernhard Mößner and Ulrich Reif, "Error bounds for polynomial tensor product interpolation",
  *Computing* **86** (2009), 185–197 (DOI: `10.1007/s00607-009-0062-7`).
-/

public section

open scoped Polynomial

private theorem poly_eval_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

private theorem iteratedDerivWithin_poly_eval {a b : ℝ} (hab : a < b) (k : ℕ) (p : ℝ[X])
    {c : ℝ} (hc : c ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun s ↦ p.eval s) (Set.Icc a b) c =
      (Polynomial.derivative^[k] p).eval c := by
  induction k generalizing p c with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ']
    have hcongr : Set.EqOn (derivWithin (fun s ↦ p.eval s) (Set.Icc a b))
        (fun s ↦ p.derivative.eval s) (Set.Icc a b) := fun s hs ↦
      ((Polynomial.hasDerivAt p s).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab s hs)
    rw [iteratedDerivWithin_congr hcongr hc, ih p.derivative hc, Function.iterate_succ_apply]

private theorem iteratedDeriv_poly_eval (k : ℕ) (p : ℝ[X]) (c : ℝ) :
    iteratedDeriv k (fun s ↦ p.eval s) c = (Polynomial.derivative^[k] p).eval c := by
  have hc : c ∈ Set.Icc (c - 1) (c + 1) := ⟨by linarith, by linarith⟩
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    (poly_eval_contDiff p k).contDiffAt hc, iteratedDerivWithin_poly_eval (by linarith) k p hc]

namespace PaperLib.Lagrange

/-! ### 1. Univariate Rolle derivative remainder and stability without quasi-uniformity -/

private theorem iteratedDerivWithin_iteratedDerivWithin {k m : ℕ} (f : ℝ → ℝ) (s : Set ℝ) :
    iteratedDerivWithin k (iteratedDerivWithin m f s) s = iteratedDerivWithin (k + m) f s := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDerivWithin_succ, ih, Nat.succ_add, ← iteratedDerivWithin_succ]

private theorem contDiffOn_iteratedDerivWithin {k m : ℕ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (k + m) f s) :
    ContDiffOn ℝ k (iteratedDerivWithin m f s) s := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;> rw [iteratedDerivWithin_iteratedDerivWithin]
  · exact hf.continuousOn_iteratedDerivWithin (by norm_cast; omega) hs
  · exact hf.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hs

private theorem exists_strictMono_zeros_iteratedDerivWithin {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∀ {k : ℕ} {h : ℝ → ℝ}, ContDiffOn ℝ k h (Set.Icc a b) →
      ∀ (x : Fin (n + k + 1) → ℝ), StrictMono x → (∀ i, x i ∈ Set.Icc a b) →
        (∀ i, h (x i) = 0) →
        ∃ y : Fin (n + 1) → ℝ, StrictMono y ∧ (∀ i, y i ∈ Set.Icc a b) ∧
          ∀ i, iteratedDerivWithin k h (Set.Icc a b) (y i) = 0
  | 0, _, _, x, hx_mono, hx_mem, hx_zero =>
      ⟨x, hx_mono, hx_mem, fun i ↦ by simp [hx_zero i]⟩
  | k + 1, h, hh, x, hx_mono, hx_mem, hx_zero => by
      have hrolle : ∀ i : Fin (n + k + 1),
          ∃ z ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv h z = 0 := fun i ↦
        exists_deriv_eq_zero (hx_mono Fin.castSucc_lt_succ)
          (hh.continuousOn.mono (Set.Icc_subset_Icc (hx_mem i.castSucc).1 (hx_mem i.succ).2))
          ((hx_zero i.castSucc).trans (hx_zero i.succ).symm)
      choose z hz_mem hz_deriv using hrolle
      have hz_mono : StrictMono z := fun i j hij ↦
        (hz_mem i).2.trans
          ((hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hz_mem j).1)
      have hz_Ioo : ∀ i, z i ∈ Set.Ioo a b := fun i ↦
        ⟨lt_of_le_of_lt (hx_mem i.castSucc).1 (hz_mem i).1,
         lt_of_lt_of_le (hz_mem i).2 (hx_mem i.succ).2⟩
      have hz_zero : ∀ i, derivWithin h (Set.Icc a b) (z i) = 0 := fun i ↦ by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hz_Ioo i).1 (hz_Ioo i).2), hz_deriv i]
      obtain ⟨y, hy_mono, hy_mem, hy_zero⟩ :=
        exists_strictMono_zeros_iteratedDerivWithin hab n
          (hh.derivWithin (uniqueDiffOn_Icc hab) (by norm_cast))
          z hz_mono (fun i ↦ Set.Ioo_subset_Icc_self (hz_Ioo i)) hz_zero
      exact ⟨y, hy_mono, hy_mem, fun i ↦ by rw [iteratedDerivWithin_succ']; exact hy_zero i⟩

/-- **Univariate Rolle derivative remainder without quasi-uniformity**: for `a < b`, pairwise
distinct nodes `ξ : Fin (M + 1) → ℝ` in `[a, b]`, derivative order `m ≤ M`, and `f : ℝ → ℝ`
satisfying `ContDiffOn ℝ (M + 1) f (Set.Icc a b)` with `|f^{(M+1)}| ≤ B` on `[a, b]`, the `m`-th
derivative interpolation error at any `t ∈ [a, b]` is bounded by
`B / (M + 1 - m)! * (b - a) ^ (M + 1 - m)`. -/
theorem abs_iteratedDerivWithin_sub_interpolate_le {M m : ℕ} {a b B : ℝ} (hab : a < b)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    (hm : m ≤ M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, |iteratedDerivWithin (M + 1) f (Set.Icc a b) s| ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |iteratedDerivWithin m f (Set.Icc a b) t -
        (Polynomial.derivative^[m]
          (_root_.Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j)))).eval t| ≤
      B / ((M + 1 - m).factorial : ℝ) * (b - a) ^ (M + 1 - m) := by
  have hf' : ContDiffOn ℝ (M + 1 : ℕ) f (Set.Icc a b) := by simpa using hf
  set p : ℝ[X] := _root_.Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j))
  let e : ℝ → ℝ := f - fun s ↦ p.eval s
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have he_cd : ContDiffOn ℝ (M + 1 : ℕ) e (Set.Icc a b) :=
    hf'.sub (poly_eval_contDiff p (M + 1 : ℕ)).contDiffOn
  let pts : Finset ℝ := Finset.univ.image ξ
  have hcard : pts.card = (M - m) + m + 1 := by
    rw [Finset.card_image_of_injective _ hξ, Finset.card_univ, Fintype.card_fin]; omega
  let x₀ : Fin ((M - m) + m + 1) → ℝ := pts.orderEmbOfFin hcard
  have hx₀_mem : ∀ i, x₀ i ∈ Set.Icc a b := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (pts.orderEmbOfFin_mem hcard i)
    change ξ j = x₀ i at hj
    rw [← hj]; exact hξ_mem j
  have hx₀_zero : ∀ i, e (x₀ i) = 0 := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (pts.orderEmbOfFin_mem hcard i)
    change ξ j = x₀ i at hj
    change f (x₀ i) - p.eval (x₀ i) = 0
    rw [← hj, _root_.Lagrange.eval_interpolate_at_node _ hξ.injOn (Finset.mem_univ j), sub_self]
  obtain ⟨y, hy_mono, hy_mem, hy_zero⟩ :=
    exists_strictMono_zeros_iteratedDerivWithin hab (M - m)
      (he_cd.of_le (by norm_cast; omega)) x₀ (pts.orderEmbOfFin hcard).strictMono hx₀_mem hx₀_zero
  set g : ℝ → ℝ := iteratedDerivWithin m e (Set.Icc a b)
  have hMm : (M - m + 1) + m = M + 1 := by omega
  have hg_cd : ContDiffOn ℝ (M - m + 1 : ℕ) g (Set.Icc a b) :=
    contDiffOn_iteratedDerivWithin hu (by rw [← Nat.cast_add, hMm]; exact he_cd)
  have hp_deg : p.natDegree < M + 1 := by
    have hlt : p.degree < (Finset.univ : Finset (Fin (M + 1))).card :=
      _root_.Lagrange.degree_interpolate_lt _ hξ.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    rcases eq_or_ne p 0 with hp0 | hp0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0] at hlt; exact WithBot.coe_lt_coe.mp hlt
  have hg_B : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (M - m + 1) g (Set.Icc a b) s‖ ≤ B := by
    intro s hs
    rw [Real.norm_eq_abs, iteratedDerivWithin_iteratedDerivWithin, hMm,
      iteratedDerivWithin_sub hs hu (hf' s hs) (poly_eval_contDiff p (M + 1 : ℕ)).contDiffWithinAt,
      iteratedDerivWithin_poly_eval hab (M + 1) p hs,
      Polynomial.iterate_derivative_eq_zero hp_deg, Polynomial.eval_zero, sub_zero]
    exact hB s hs
  have hgt : g t = iteratedDerivWithin m f (Set.Icc a b) t -
      (Polynomial.derivative^[m] p).eval t := by
    dsimp only [g, e]
    rw [iteratedDerivWithin_sub ht hu ((hf' t ht).of_le (by norm_cast; omega))
      (poly_eval_contDiff p m).contDiffWithinAt, iteratedDerivWithin_poly_eval hab m p ht]
  have hbound :=
    _root_.Lagrange.norm_sub_nodalReconstruct_le_pow hab hy_mono.injective hy_mem hg_cd hg_B ht
  have hrecon_zero : _root_.Lagrange.nodalReconstruct y (fun i ↦ g (y i)) t = 0 := by
    simp [_root_.Lagrange.nodalReconstruct_apply, hy_zero]
  rwa [hrecon_zero, sub_zero, Real.norm_eq_abs, hgt, show M - m + 1 = M + 1 - m by omega] at hbound

/-- **Univariate Lagrange derivative stability without quasi-uniformity**: if `f ∈ C^{M+1}([a, b])`
satisfies `|f^{(m)}| ≤ Bm` and `|f^{(M+1)}| ≤ B` on `[a, b]` (`m ≤ M`), then for any pairwise
distinct nodes `ξ : Fin (M + 1) → ℝ` in `[a, b]` and any `t ∈ [a, b]`, the `m`-th derivative of
the Lagrange interpolant is bounded purely in terms of `Bm`, `B`, and `b - a` independently of node
spacing. -/
theorem abs_eval_iterate_derivative_interpolate_le {M m : ℕ} {a b Bm B : ℝ} (hab : a < b)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    (hm : m ≤ M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b))
    (hBm : ∀ s ∈ Set.Icc a b, |iteratedDerivWithin m f (Set.Icc a b) s| ≤ Bm)
    (hB : ∀ s ∈ Set.Icc a b, |iteratedDerivWithin (M + 1) f (Set.Icc a b) s| ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |(Polynomial.derivative^[m]
        (_root_.Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j)))).eval t| ≤
      Bm + B / ((M + 1 - m).factorial : ℝ) * (b - a) ^ (M + 1 - m) := by
  set P := (Polynomial.derivative^[m]
    (_root_.Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j)))).eval t
  set D := iteratedDerivWithin m f (Set.Icc a b) t
  calc |P| = |D - (D - P)| := by ring_nf
    _ ≤ |D| + |D - P| := abs_sub _ _
    _ ≤ Bm + B / ((M + 1 - m).factorial : ℝ) * (b - a) ^ (M + 1 - m) :=
      add_le_add (hBm t ht) (abs_iteratedDerivWithin_sub_interpolate_le hab hξ hξ_mem hm hf hB ht)

/-- Whole-line `ContDiff` version of `PaperLib.Lagrange.abs_iteratedDerivWithin_sub_interpolate_le`
stated directly in terms of `iteratedDeriv`. -/
theorem abs_iteratedDeriv_sub_interpolate_le {M m : ℕ} {a b B : ℝ} (hab : a < b)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    (hm : m ≤ M) {f : ℝ → ℝ} (hf : ContDiff ℝ (M + 1) f)
    (hB : ∀ s ∈ Set.Icc a b, |iteratedDeriv (M + 1) f s| ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |iteratedDeriv m f t -
        (Polynomial.derivative^[m]
          (_root_.Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j)))).eval t| ≤
      B / ((M + 1 - m).factorial : ℝ) * (b - a) ^ (M + 1 - m) := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  rw [← iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le (by norm_cast; omega)).contDiffAt ht]
  refine abs_iteratedDerivWithin_sub_interpolate_le hab hξ hξ_mem hm hf.contDiffOn
    (fun s hs ↦ ?_) ht
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hs]; exact hB s hs

/-- Whole-line `ContDiff` version of
`PaperLib.Lagrange.abs_eval_iterate_derivative_interpolate_le` stated directly in terms of
`iteratedDeriv`. -/
theorem abs_eval_iterate_derivative_interpolate_le_of_contDiff {M m : ℕ} {a b Bm B : ℝ}
    (hab : a < b) {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b) (hm : m ≤ M) {f : ℝ → ℝ} (hf : ContDiff ℝ (M + 1) f)
    (hBm : ∀ s ∈ Set.Icc a b, |iteratedDeriv m f s| ≤ Bm)
    (hB : ∀ s ∈ Set.Icc a b, |iteratedDeriv (M + 1) f s| ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |(Polynomial.derivative^[m]
        (_root_.Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j)))).eval t| ≤
      Bm + B / ((M + 1 - m).factorial : ℝ) * (b - a) ^ (M + 1 - m) := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  refine abs_eval_iterate_derivative_interpolate_le hab hξ hξ_mem hm hf.contDiffOn
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) ht
  · rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le (by norm_cast; omega)).contDiffAt hs]
    exact hBm s hs
  · rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hs]; exact hB s hs

end PaperLib.Lagrange

namespace PaperLib.LowerGrid

open _root_.LowerGrid

/-! ### 2. Iterated coordinate partial derivatives and bridge to `mvPolyMultiPartial` -/

/-- Iterated coordinate partial derivative `∂^α f(x)` along multi-index `α : Fin d → ℕ`, defined
by folding univariate `iteratedDeriv (α i)` along coordinate lines `t ↦ Function.update y i t`. -/
noncomputable def iteratedPartialDeriv {d : ℕ} (α : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  Fin.foldr d (fun i g y ↦ iteratedDeriv (α i) (fun t ↦ g (Function.update y i t)) (y i)) f x

theorem iteratedPartialDeriv_def {d : ℕ} (α : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    iteratedPartialDeriv α f x =
      Fin.foldr d (fun i g y ↦ iteratedDeriv (α i) (fun t ↦ g (Function.update y i t)) (y i))
        f x := by rfl

private noncomputable def coordPartial {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) : ℝ :=
  deriv (fun t ↦ g (Function.update y i t)) (y i)

private theorem coordPartial_iterate_apply_update {d : ℕ} (i : Fin d) (k : ℕ)
    (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (t : ℝ) :
    ((coordPartial i)^[k] g) (Function.update y i t) =
      iteratedDeriv k (fun s ↦ g (Function.update y i s)) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    dsimp only [coordPartial]
    simp only [Function.update_idem, Function.update_self]
    rw [show (fun r ↦ ((coordPartial i)^[k] g) (Function.update y i r)) =
      iteratedDeriv k (fun s ↦ g (Function.update y i s)) from funext ih]

private theorem coordPartial_iterate_eq_iteratedDeriv {d : ℕ} (i : Fin d) (k : ℕ)
    (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    ((coordPartial i)^[k] g) y = iteratedDeriv k (fun s ↦ g (Function.update y i s)) (y i) := by
  simpa [Function.update_eq_self] using coordPartial_iterate_apply_update i k g y (y i)

private noncomputable def foldCoord {m d : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ)
    (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  Fin.foldr m (fun k g ↦ (coordPartial (ι k))^[β k] g) f

private theorem foldCoord_succ {m d : ℕ} (ι : Fin (m + 1) → Fin d) (β : Fin (m + 1) → ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    foldCoord ι β f =
      (coordPartial (ι 0))^[β 0] (foldCoord (fun k ↦ ι k.succ) (fun k ↦ β k.succ) f) :=
  Fin.foldr_succ _ _

private theorem iteratedPartialDeriv_eq_foldCoord {d : ℕ} (α : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    iteratedPartialDeriv α f = foldCoord id α f := by
  have hstep : (fun (i : Fin d) (g : (Fin d → ℝ) → ℝ) y ↦
      iteratedDeriv (α i) (fun t ↦ g (Function.update y i t)) (y i)) =
      fun i g ↦ (coordPartial i)^[α i] g := by
    ext i g y; exact (coordPartial_iterate_eq_iteratedDeriv i _ g y).symm
  ext x; rw [iteratedPartialDeriv_def, hstep]; rfl

private theorem foldCoord_of_forall_zero {m d : ℕ} (ι : Fin m → Fin d) {β : Fin m → ℕ}
    (hβ : ∀ k, β k = 0) (f : (Fin d → ℝ) → ℝ) : foldCoord ι β f = f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldCoord_succ, ih (fun k ↦ ι k.succ) (fun k ↦ hβ k.succ), hβ 0,
      Function.iterate_zero, id_eq]

@[simp, grind =]
theorem iteratedPartialDeriv_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    iteratedPartialDeriv 0 f x = f x := by
  rw [iteratedPartialDeriv_eq_foldCoord, foldCoord_of_forall_zero id (β := 0) (fun _ ↦ rfl)]

private theorem coordPartial_iterate_zero_fun {d : ℕ} (i : Fin d) (k : ℕ) :
    (coordPartial i)^[k] (0 : (Fin d → ℝ) → ℝ) = 0 := by
  ext y; rw [coordPartial_iterate_eq_iteratedDeriv]
  change iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) (y i) = 0; simp

@[simp, grind =]
theorem iteratedPartialDeriv_zero_fun {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) :
    iteratedPartialDeriv α 0 x = 0 := by
  have hfold : ∀ {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ), foldCoord ι β 0 = 0 := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih => intro ι β; rw [foldCoord_succ, ih, coordPartial_iterate_zero_fun]
  rw [iteratedPartialDeriv_eq_foldCoord, hfold]; rfl

/-- Evaluating `iteratedPartialDeriv` at a single coordinate multi-index `Pi.single i m` reduces to
the univariate `iteratedDeriv m` along coordinate `i`. -/
theorem iteratedPartialDeriv_single {d : ℕ} (i : Fin d) (m : ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    iteratedPartialDeriv (Pi.single i m) f x =
      iteratedDeriv m (fun t ↦ f (Function.update x i t)) (x i) := by
  have hfold : ∀ {r : ℕ} (ι : Fin r → Fin d) (β : Fin r → ℕ) (k₀ : Fin r),
      ι k₀ = i → β k₀ = m → (∀ k, k ≠ k₀ → β k = 0) →
      foldCoord ι β f = (coordPartial i)^[m] f := by
    intro r; induction r with
    | zero => intro _ _ k₀; exact Fin.elim0 k₀
    | succ r ih =>
      intro ι β k₀ hι hβ hother; rw [foldCoord_succ]
      revert hι hβ hother; refine Fin.cases ?_ (fun k₁ ↦ ?_) k₀
      · intro hι0 hβ0 hother
        rw [foldCoord_of_forall_zero (fun k ↦ ι k.succ)
            (fun k ↦ hother k.succ (Fin.succ_ne_zero k)),
          hι0, hβ0]
      · intro hι1 hβ1 hother
        rw [ih (fun k ↦ ι k.succ) (fun k ↦ β k.succ) k₁ hι1 hβ1
          (fun k hk ↦ hother k.succ (fun h ↦ hk (Fin.succ_injective r h))),
          hother 0 (Fin.succ_ne_zero k₁).symm, Function.iterate_zero, id_eq]
  rw [iteratedPartialDeriv_eq_foldCoord,
    hfold id (Pi.single i m) i rfl (by simp) (fun k hk ↦ by simp [Pi.single_eq_of_ne hk]),
    coordPartial_iterate_eq_iteratedDeriv]

/-- Every non-trivial iterated coordinate partial derivative (`1 ≤ ∑ i, α i`) of a constant
function vanishes. -/
theorem iteratedPartialDeriv_const {d : ℕ} {α : Fin d → ℕ} (hα : 1 ≤ ∑ i : Fin d, α i)
    (c : ℝ) (x : Fin d → ℝ) :
    iteratedPartialDeriv α (fun _ ↦ c) x = 0 := by
  have hstep_const : ∀ (j : Fin d) {k : ℕ}, 1 ≤ k →
      (coordPartial j)^[k] (fun _ : Fin d → ℝ ↦ c) = 0 := fun j _ hk ↦ by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hc0 : coordPartial j (fun _ : Fin d → ℝ ↦ c) = 0 := by ext; simp [coordPartial]
    rw [Function.iterate_succ_apply, hc0, coordPartial_iterate_zero_fun]
  have hfold : ∀ {m : ℕ} (ι : Fin m → Fin d) {β : Fin m → ℕ},
      1 ≤ ∑ k : Fin m, β k → foldCoord ι β (fun _ ↦ c) = 0 := by
    intro m; induction m with
    | zero => intro _ _ h; simp at h
    | succ m ih =>
      intro ι β h; rw [foldCoord_succ]; rw [Fin.sum_univ_succ] at h
      by_cases htail : 1 ≤ ∑ k : Fin m, β k.succ
      · rw [ih (fun k ↦ ι k.succ) htail, coordPartial_iterate_zero_fun]
      · have hsum0 : ∑ k : Fin m, β k.succ = 0 := by omega
        rw [foldCoord_of_forall_zero (fun k ↦ ι k.succ)
          (fun k ↦ (Finset.sum_eq_zero_iff.mp hsum0) k (Finset.mem_univ k))]
        exact hstep_const (ι 0) (by omega)
  rw [iteratedPartialDeriv_eq_foldCoord, hfold id hα]; rfl

/-! #### Smoothness and mixed-partial commutation -/

private theorem hasDerivAt_update_line {d : ℕ} (y : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update y i t) (Pi.single i 1) s := by
  rw [hasDerivAt_pi]; intro j
  by_cases hj : j = i
  · subst hj; simpa using hasDerivAt_id' s
  · simpa [hj] using hasDerivAt_const s (y j)

private theorem contDiff_update_const {d : ℕ} (i : Fin d) (c : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y : Fin d → ℝ ↦ Function.update y i c) := by
  refine contDiff_pi' fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa using contDiff_const
  · simpa [hj] using contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j

private theorem contDiff_update_line {d : ℕ} (y : Fin d → ℝ) (i : Fin d) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ Function.update y i t) := by
  refine contDiff_pi' fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact contDiff_fun_id
  · simpa [hj] using contDiff_const

private theorem coordPartial_eq_fderiv {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℝ}
    {y : Fin d → ℝ} (hg : DifferentiableAt ℝ g y) :
    coordPartial i g y = fderiv ℝ g y (Pi.single i 1) := by
  have hf : HasFDerivAt g (fderiv ℝ g y) (Function.update y i (y i)) := by
    simpa [Function.update_eq_self] using hg.hasFDerivAt
  exact (hf.comp_hasDerivAt (y i) (hasDerivAt_update_line y i (y i))).deriv

private theorem contDiff_coordPartial_step {d : ℕ} (i : Fin d) {m n : WithTop ℕ∞}
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ n g) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (coordPartial i g) := by
  have hn0 : n ≠ 0 := fun h0 ↦ by
    rw [h0] at hmn
    exact absurd (le_trans (le_add_of_nonneg_left bot_le) hmn) (by simp)
  let e : Fin d → ℝ := Pi.single i 1
  have heq : coordPartial i g = fun y ↦ (ContinuousLinearMap.apply ℝ ℝ e) (fderiv ℝ g y) :=
    funext fun y ↦ coordPartial_eq_fderiv i (hg.differentiable hn0 y)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hg.fderiv_right hmn)

private theorem contDiff_coordPartial_iterate {d : ℕ} (i : Fin d) :
    ∀ (k : ℕ) {m n : WithTop ℕ∞} {g : (Fin d → ℝ) → ℝ},
      ContDiff ℝ n g → m + (k : WithTop ℕ∞) ≤ n → ContDiff ℝ m ((coordPartial i)^[k] g)
  | 0, _, _, g, hg, hmn => by simpa using hg.of_le (by simpa using hmn)
  | k + 1, m, n, g, hg, hmn => by
      rw [Function.iterate_succ_apply']
      have hmn' : (m + 1) + (k : WithTop ℕ∞) ≤ n := by
        calc (m + 1) + (k : WithTop ℕ∞) = m + ((k + 1 : ℕ) : WithTop ℕ∞) := by
              push_cast; rw [← add_assoc, add_right_comm]
          _ ≤ n := hmn
      exact contDiff_coordPartial_step i (contDiff_coordPartial_iterate i k hg hmn') le_rfl

private theorem contDiff_foldCoord :
    ∀ {r d : ℕ} (ι : Fin r → Fin d) (β : Fin r → ℕ) {m n : WithTop ℕ∞}
      {f : (Fin d → ℝ) → ℝ},
      ContDiff ℝ n f → m + ((∑ k : Fin r, β k : ℕ) : WithTop ℕ∞) ≤ n →
      ContDiff ℝ m (foldCoord ι β f)
  | 0, _, _, _, _, _, f, hf, hmn => hf.of_le (by simpa using hmn)
  | r + 1, _, ι, β, m, n, f, hf, hmn => by
      rw [foldCoord_succ]
      have htail_le : (m + (β 0 : WithTop ℕ∞)) +
          ((∑ k : Fin r, β k.succ : ℕ) : WithTop ℕ∞) ≤ n := by
        rw [Fin.sum_univ_succ, Nat.cast_add, ← add_assoc] at hmn; exact hmn
      exact contDiff_coordPartial_iterate (ι 0) (β 0)
        (contDiff_foldCoord (fun k ↦ ι k.succ) (fun k ↦ β k.succ) hf htail_le) le_rfl

/-- General smoothness transfer for `PaperLib.LowerGrid.iteratedPartialDeriv`: if `f` is
`ContDiff ℝ N` and `K + ∑ i, α i ≤ N` in `WithTop ℕ∞`, then
`ContDiff ℝ K (iteratedPartialDeriv α f)`. -/
theorem contDiff_iteratedPartialDeriv_of_le {d : ℕ} (α : Fin d → ℕ) {K N : WithTop ℕ∞}
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ N f)
    (hKN : K + ((∑ i : Fin d, α i : ℕ) : WithTop ℕ∞) ≤ N) :
    ContDiff ℝ K (iteratedPartialDeriv α f) := by
  rw [iteratedPartialDeriv_eq_foldCoord]; exact contDiff_foldCoord id α hf hKN

/-- Finite-order smoothness of `PaperLib.LowerGrid.iteratedPartialDeriv`: if `ContDiff ℝ N f`
and `∑ i, α i + K ≤ N`, then `ContDiff ℝ K (iteratedPartialDeriv α f)`. -/
theorem contDiff_iteratedPartialDeriv {d K N : ℕ} (α : Fin d → ℕ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ N f) (hKN : ∑ i : Fin d, α i + K ≤ N) :
    ContDiff ℝ K (iteratedPartialDeriv α f) :=
  contDiff_iteratedPartialDeriv_of_le α hf (by exact_mod_cast (by omega : K + ∑ i, α i ≤ N))

/-- Smoothness (`C^∞`) of `PaperLib.LowerGrid.iteratedPartialDeriv` for `ContDiff ℝ ⊤`
functions. -/
theorem contDiff_top_iteratedPartialDeriv {d : ℕ} (α : Fin d → ℕ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (iteratedPartialDeriv α f) :=
  contDiff_iteratedPartialDeriv_of_le α hf le_top

/-- Continuity of `PaperLib.LowerGrid.iteratedPartialDeriv α f` whenever
`ContDiff ℝ (∑ i, α i) f`. -/
theorem continuous_iteratedPartialDeriv {d : ℕ} (α : Fin d → ℕ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (∑ i : Fin d, α i) f) :
    Continuous (iteratedPartialDeriv α f) :=
  (contDiff_iteratedPartialDeriv (K := 0) (N := ∑ i : Fin d, α i) α
    (by simpa using hf) (by omega)).continuous

private theorem coordPartial_comm {d : ℕ} (i j : Fin d) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) :
    coordPartial i (coordPartial j g) = coordPartial j (coordPartial i g) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  have h2 : ∀ (a b : Fin d) (y : Fin d → ℝ),
      coordPartial a (coordPartial b g) y =
        fderiv ℝ (fderiv ℝ g) y (Pi.single a 1) (Pi.single b 1) := fun a b y ↦ by
    let eb : Fin d → ℝ := Pi.single b 1
    let L := ContinuousLinearMap.apply ℝ ℝ eb
    have hhas : HasFDerivAt (coordPartial b g) (L.comp (fderiv ℝ (fderiv ℝ g) y)) y := by
      rw [show coordPartial b g = fun z ↦ L (fderiv ℝ g z) from
        funext fun z ↦ coordPartial_eq_fderiv b (hg_diff z)]
      exact L.hasFDerivAt.comp y (hfderiv_diff y).hasFDerivAt
    rw [coordPartial_eq_fderiv a hhas.differentiableAt, hhas.fderiv]; rfl
  ext y; rw [h2 i j y, h2 j i y]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) (Pi.single i 1) (Pi.single j 1)

private theorem coordPartial_iterate_comm_step {d : ℕ} (i j : Fin d) :
    ∀ (p : ℕ) {g : (Fin d → ℝ) → ℝ}, ContDiff ℝ (p + 1 : ℕ) g →
      (coordPartial i)^[p] (coordPartial j g) = coordPartial j ((coordPartial i)^[p] g)
  | 0, _, _ => rfl
  | p + 1, g, hg => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        coordPartial_iterate_comm_step i j p (hg.of_le (by norm_cast; omega)),
        coordPartial_comm i j (contDiff_coordPartial_iterate i p hg (by norm_cast; omega))]

private theorem coordPartial_iterate_comm {d : ℕ} (i j : Fin d) (p : ℕ) :
    ∀ (q : ℕ) {g : (Fin d → ℝ) → ℝ}, ContDiff ℝ (p + q : ℕ) g →
      (coordPartial i)^[p] ((coordPartial j)^[q] g) =
        (coordPartial j)^[q] ((coordPartial i)^[p] g)
  | 0, _, _ => rfl
  | q + 1, g, hg => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        coordPartial_iterate_comm_step i j p
          (contDiff_coordPartial_iterate j q hg (by norm_cast; omega)),
        coordPartial_iterate_comm i j p q (hg.of_le (by norm_cast; omega))]

private theorem coordPartial_iterate_foldCoord {d : ℕ} (r : Fin d) (q : ℕ) :
    ∀ {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ) {f : (Fin d → ℝ) → ℝ},
      ContDiff ℝ (q + ∑ k : Fin m, β k : ℕ) f →
      (coordPartial r)^[q] (foldCoord ι β f) = foldCoord ι β ((coordPartial r)^[q] f)
  | 0, _, _, _, _ => rfl
  | m + 1, ι, β, f, hf => by
      rw [foldCoord_succ, foldCoord_succ]
      have hsum : (q + β 0) + ∑ k : Fin m, β k.succ ≤ q + ∑ k : Fin (m + 1), β k := by
        rw [Fin.sum_univ_succ]; omega
      rw [coordPartial_iterate_comm r (ι 0) q (β 0)
          (contDiff_foldCoord (fun k ↦ ι k.succ) (fun k ↦ β k.succ) hf (by exact_mod_cast hsum)),
        coordPartial_iterate_foldCoord r q (fun k ↦ ι k.succ) (fun k ↦ β k.succ)
          (hf.of_le (by rw [Fin.sum_univ_succ]; norm_cast; omega))]

/-- **Symmetry and index additivity of mixed partial derivatives**: if
`ContDiff ℝ (∑ i, α i + ∑ i, β i) f`, then applying `iteratedPartialDeriv α` after
`iteratedPartialDeriv β` equals `iteratedPartialDeriv (α + β) f`. -/
theorem iteratedPartialDeriv_iteratedPartialDeriv {d : ℕ} (α β : Fin d → ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (∑ i : Fin d, α i + ∑ i : Fin d, β i) f) :
    iteratedPartialDeriv α (iteratedPartialDeriv β f) = iteratedPartialDeriv (α + β) f := by
  have hf' : ContDiff ℝ (∑ i : Fin d, α i + ∑ i : Fin d, β i : ℕ) f := by simpa using hf
  have hfold : ∀ {m : ℕ} (ι : Fin m → Fin d) (a b : Fin m → ℕ) {g : (Fin d → ℝ) → ℝ},
      ContDiff ℝ (∑ k : Fin m, a k + ∑ k : Fin m, b k : ℕ) g →
      foldCoord ι a (foldCoord ι b g) = foldCoord ι (a + b) g := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro ι a b g hg; rw [foldCoord_succ, foldCoord_succ, foldCoord_succ]
      have hcomm_cd : ContDiff ℝ (b 0 + ∑ k : Fin m, a k.succ : ℕ)
          (foldCoord (fun k ↦ ι k.succ) (fun k ↦ b k.succ) g) :=
        contDiff_foldCoord (fun k ↦ ι k.succ) (fun k ↦ b k.succ) hg (by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; norm_cast; omega)
      rw [← coordPartial_iterate_foldCoord (ι 0) (b 0) (fun k ↦ ι k.succ) (fun k ↦ a k.succ)
          hcomm_cd, ← Function.iterate_add_apply,
        ih (fun k ↦ ι k.succ) (fun k ↦ a k.succ) (fun k ↦ b k.succ)
          (hg.of_le (by rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; norm_cast; omega))]; rfl
  rw [iteratedPartialDeriv_eq_foldCoord, iteratedPartialDeriv_eq_foldCoord,
    iteratedPartialDeriv_eq_foldCoord]
  exact hfold id α β hf'

/-! #### Linearity, separable products, and polynomial bridge -/

/-- Scalar homogeneity of `PaperLib.LowerGrid.iteratedPartialDeriv` with respect to `•`. -/
theorem iteratedPartialDeriv_smul {d : ℕ} (α : Fin d → ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    iteratedPartialDeriv α (c • f) x = c • iteratedPartialDeriv α f x := by
  have hstep : ∀ (i : Fin d) (k : ℕ) (g : (Fin d → ℝ) → ℝ),
      (coordPartial i)^[k] (c • g) = c • (coordPartial i)^[k] g := fun i k g ↦ by
    ext y; rw [coordPartial_iterate_eq_iteratedDeriv, Pi.smul_apply,
      coordPartial_iterate_eq_iteratedDeriv]
    exact iteratedDeriv_fun_const_smul_field c (fun s ↦ g (Function.update y i s))
  have hfold : ∀ {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ),
      foldCoord ι β (c • f) = c • foldCoord ι β f := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih => intro ι β; rw [foldCoord_succ, foldCoord_succ, ih, hstep]
  rw [iteratedPartialDeriv_eq_foldCoord, iteratedPartialDeriv_eq_foldCoord, hfold]; rfl

/-- Scalar-multiplication homogeneity `iteratedPartialDeriv α (fun y ↦ c * f y) x =
c * iteratedPartialDeriv α f x`. -/
theorem iteratedPartialDeriv_const_mul {d : ℕ} (α : Fin d → ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    iteratedPartialDeriv α (fun y ↦ c * f y) x = c * iteratedPartialDeriv α f x :=
  iteratedPartialDeriv_smul α c f x

/-- Negation linearity of `PaperLib.LowerGrid.iteratedPartialDeriv`. -/
theorem iteratedPartialDeriv_neg {d : ℕ} (α : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    iteratedPartialDeriv α (fun y ↦ -f y) x = -iteratedPartialDeriv α f x := by
  change iteratedPartialDeriv α (-f) x = -iteratedPartialDeriv α f x
  simpa [neg_one_smul] using iteratedPartialDeriv_smul α (-1 : ℝ) f x

/-- Additivity of `PaperLib.LowerGrid.iteratedPartialDeriv α` on `ContDiff ℝ (∑ i, α i)`
functions. -/
theorem iteratedPartialDeriv_add {d : ℕ} (α : Fin d → ℕ) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (∑ i : Fin d, α i) f) (hg : ContDiff ℝ (∑ i : Fin d, α i) g)
    (x : Fin d → ℝ) :
    iteratedPartialDeriv α (fun y ↦ f y + g y) x =
      iteratedPartialDeriv α f x + iteratedPartialDeriv α g x := by
  have hf' : ContDiff ℝ (∑ i : Fin d, α i : ℕ) f := by simpa using hf
  have hg' : ContDiff ℝ (∑ i : Fin d, α i : ℕ) g := by simpa using hg
  have hstep : ∀ (i : Fin d) (k : ℕ) {u v : (Fin d → ℝ) → ℝ},
      ContDiff ℝ k u → ContDiff ℝ k v →
      (coordPartial i)^[k] (fun y ↦ u y + v y) =
        fun y ↦ (coordPartial i)^[k] u y + (coordPartial i)^[k] v y := fun i k u v hu hv ↦ by
    ext y; simp only [coordPartial_iterate_eq_iteratedDeriv]
    exact iteratedDeriv_fun_add
      (hu.comp (contDiff_update_line y i k)).contDiffAt
      (hv.comp (contDiff_update_line y i k)).contDiffAt
  have hfold : ∀ {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ) {u v : (Fin d → ℝ) → ℝ},
      ContDiff ℝ (∑ k : Fin m, β k : ℕ) u → ContDiff ℝ (∑ k : Fin m, β k : ℕ) v →
      foldCoord ι β (fun y ↦ u y + v y) =
        fun y ↦ foldCoord ι β u y + foldCoord ι β v y := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro ι β u v hu hv
      have hcast : ((β 0 : WithTop ℕ∞) + ((∑ k : Fin m, β k.succ : ℕ) : WithTop ℕ∞)) ≤
          ((∑ k : Fin (m + 1), β k : ℕ) : WithTop ℕ∞) := by
        rw [Fin.sum_univ_succ]; norm_cast
      rw [foldCoord_succ, foldCoord_succ, foldCoord_succ,
        ih (fun k ↦ ι k.succ) (fun k ↦ β k.succ)
          (hu.of_le (by rw [Fin.sum_univ_succ]; norm_cast; omega))
          (hv.of_le (by rw [Fin.sum_univ_succ]; norm_cast; omega))]
      exact hstep (ι 0) (β 0)
        (contDiff_foldCoord (fun k ↦ ι k.succ) (fun k ↦ β k.succ) hu hcast)
        (contDiff_foldCoord (fun k ↦ ι k.succ) (fun k ↦ β k.succ) hv hcast)
  rw [iteratedPartialDeriv_eq_foldCoord, iteratedPartialDeriv_eq_foldCoord,
    iteratedPartialDeriv_eq_foldCoord, hfold id α hf' hg']

/-- Subtraction linearity of `PaperLib.LowerGrid.iteratedPartialDeriv α` on
`ContDiff ℝ (∑ i, α i)` functions. -/
theorem iteratedPartialDeriv_sub {d : ℕ} (α : Fin d → ℕ) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (∑ i : Fin d, α i) f) (hg : ContDiff ℝ (∑ i : Fin d, α i) g)
    (x : Fin d → ℝ) :
    iteratedPartialDeriv α (fun y ↦ f y - g y) x =
      iteratedPartialDeriv α f x - iteratedPartialDeriv α g x := by
  simp only [sub_eq_add_neg]
  rw [iteratedPartialDeriv_add α hf hg.neg x, iteratedPartialDeriv_neg]

/-- Finite-sum linearity of `PaperLib.LowerGrid.iteratedPartialDeriv α` when every summand is
`ContDiff ℝ (∑ i, α i)`. -/
theorem iteratedPartialDeriv_finset_sum {d : ℕ} {ι : Type*} (α : Fin d → ℕ) (s : Finset ι)
    {g : ι → (Fin d → ℝ) → ℝ} (hg : ∀ j ∈ s, ContDiff ℝ (∑ i : Fin d, α i) (g j))
    (x : Fin d → ℝ) :
    iteratedPartialDeriv α (fun y ↦ ∑ j ∈ s, g j y) x =
      ∑ j ∈ s, iteratedPartialDeriv α (g j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact iteratedPartialDeriv_zero_fun α x
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [iteratedPartialDeriv_add α (hg a (Finset.mem_insert_self a s))
        (ContDiff.sum fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)) x,
      ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))]

/-- **Separable product rule for `PaperLib.LowerGrid.iteratedPartialDeriv`**: the `α`-th mixed
partial derivative of `y ↦ ∏ i, g i (y i)` factors as `∏ i, iteratedDeriv (α i) (g i) (x i)`. -/
theorem iteratedPartialDeriv_prod {d : ℕ} (α : Fin d → ℕ) (g : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    iteratedPartialDeriv α (fun y ↦ ∏ i : Fin d, g i (y i)) x =
      ∏ i : Fin d, iteratedDeriv (α i) (g i) (x i) := by
  have hstep : ∀ (i : Fin d) (k : ℕ) (u : Fin d → ℝ → ℝ),
      (coordPartial i)^[k] (fun y ↦ ∏ j : Fin d, u j (y j)) =
        fun y ↦ ∏ j : Fin d, (Function.update u i (iteratedDeriv k (u i))) j (y j) := by
    intro i k u; ext y; rw [coordPartial_iterate_eq_iteratedDeriv]
    have hline : (fun s : ℝ ↦ ∏ j : Fin d, u j (Function.update y i s j)) =
        fun s ↦ u i s * ∏ j ∈ Finset.univ.erase i, u j (y j) := by
      ext s; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg (u i s * ·) (Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
    rw [hline, iteratedDeriv_mul_const_field,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg (iteratedDeriv k (u i) (y i) * ·) (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]).symm
  have hfold : ∀ {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ) (u : Fin d → ℝ → ℝ),
      foldCoord ι β (fun y ↦ ∏ j : Fin d, u j (y j)) =
        fun y ↦ ∏ j : Fin d,
          (Fin.foldr m (fun r (v : Fin d → ℝ → ℝ) ↦
            Function.update v (ι r) (iteratedDeriv (β r) (v (ι r)))) u) j (y j) := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro ι β u
      rw [foldCoord_succ, Fin.foldr_succ, ih (fun k ↦ ι k.succ) (fun k ↦ β k.succ) u, hstep]
  have hvec : ∀ {m : ℕ} {ι : Fin m → Fin d}, Function.Injective ι → ∀ (β : Fin m → ℕ)
      (j : Fin d),
      ((∀ k, ι k ≠ j) →
        (Fin.foldr m (fun r (v : Fin d → ℝ → ℝ) ↦
          Function.update v (ι r) (iteratedDeriv (β r) (v (ι r)))) g) j = g j) ∧
      (∀ k, ι k = j →
        (Fin.foldr m (fun r (v : Fin d → ℝ → ℝ) ↦
          Function.update v (ι r) (iteratedDeriv (β r) (v (ι r)))) g) j =
          iteratedDeriv (β k) (g j)) := by
    intro m; induction m with
    | zero => exact fun _ _ _ ↦ ⟨fun _ ↦ rfl, fun k ↦ Fin.elim0 k⟩
    | succ m ih =>
      intro ι hι β j
      have hiht := ih (ι := fun k ↦ ι k.succ) (fun _ _ h ↦ Fin.succ_injective m (hι h))
        (fun k ↦ β k.succ)
      refine ⟨fun hne ↦ ?_, fun k hk ↦ ?_⟩
      · rw [Fin.foldr_succ, Function.update_of_ne (hne 0).symm]
        exact (hiht j).1 (fun k ↦ hne k.succ)
      · rw [Fin.foldr_succ]; revert hk; refine Fin.cases ?_ (fun k₁ ↦ ?_) k
        · intro hk0; subst hk0
          rw [Function.update_self, (hiht (ι 0)).1 (fun r hr ↦ Fin.succ_ne_zero r (hι hr))]
        · intro hk1
          have hj0 : j ≠ ι 0 := fun h0 ↦ Fin.succ_ne_zero k₁ (hι (hk1.trans h0))
          rw [Function.update_of_ne hj0]
          exact (hiht j).2 k₁ hk1
  rw [iteratedPartialDeriv_eq_foldCoord, hfold id α g]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [(hvec Function.injective_id α j).2 j rfl]

private theorem contDiff_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y : Fin d → ℝ ↦ MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p j hp => simpa [map_mul] using hp.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)

private theorem coordPartial_eval_mvPolynomial {d : ℕ} (i : Fin d)
    (p : MvPolynomial (Fin d) ℝ) :
    coordPartial i (fun y ↦ MvPolynomial.eval y p) =
      fun y ↦ MvPolynomial.eval y (MvPolynomial.pderiv i p) := by
  ext y; dsimp only [coordPartial]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hdp : DifferentiableAt ℝ (fun t ↦ MvPolynomial.eval (Function.update y i t) p) (y i) :=
      ((contDiff_mvPolynomial_eval p 1).comp (contDiff_update_line y i 1)).differentiable
        one_ne_zero (y i)
    have hdq : DifferentiableAt ℝ (fun t ↦ MvPolynomial.eval (Function.update y i t) q) (y i) :=
      ((contDiff_mvPolynomial_eval q 1).comp (contDiff_update_line y i 1)).differentiable
        one_ne_zero (y i)
    simp only [map_add]; rw [deriv_fun_add hdp hdq, hp, hq]
  | mul_X p j hp =>
    have hdp : HasDerivAt (fun t ↦ MvPolynomial.eval (Function.update y i t) p)
        (MvPolynomial.eval y (MvPolynomial.pderiv i p)) (y i) := by
      rw [← hp]
      exact (((contDiff_mvPolynomial_eval p 1).comp (contDiff_update_line y i 1)).differentiable
        one_ne_zero (y i)).hasDerivAt
    by_cases hji : j = i
    · subst hji
      have hfun : (fun t ↦ MvPolynomial.eval (Function.update y j t) (p * MvPolynomial.X j)) =
          fun t ↦ MvPolynomial.eval (Function.update y j t) p * t := by ext t; simp
      rw [hfun, (hdp.fun_mul (hasDerivAt_id' (y j))).deriv,
        (MvPolynomial.pderiv j).leibniz p (MvPolynomial.X j)]
      simp [Function.update_eq_self, smul_eq_mul]; ring
    · have hfun : (fun t ↦ MvPolynomial.eval (Function.update y i t) (p * MvPolynomial.X j)) =
          fun t ↦ MvPolynomial.eval (Function.update y i t) p * y j := by
        ext t; simp [Function.update_of_ne hji]
      rw [hfun, (hdp.mul_const (y j)).deriv,
        (MvPolynomial.pderiv i).leibniz p (MvPolynomial.X j), MvPolynomial.pderiv_X_of_ne hji]
      simp [smul_eq_mul]; ring

/-- **Exact polynomial bridge between `iteratedPartialDeriv` and `mvPolyMultiPartial`**:
analytic iterated coordinate partial differentiation of `MvPolynomial.eval` coincides identically
with evaluating the formal partial derivative `NumericalAnalysis.FiniteVolume.mvPolyMultiPartial`.
-/
theorem iteratedPartialDeriv_eval_mvPolynomial {d : ℕ} (α : Fin d → ℕ)
    (p : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    iteratedPartialDeriv α (fun y ↦ MvPolynomial.eval y p) x =
      MvPolynomial.eval x (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial α p) := by
  have hiter : ∀ (i : Fin d) (k : ℕ) (q : MvPolynomial (Fin d) ℝ),
      (coordPartial i)^[k] (fun y ↦ MvPolynomial.eval y q) =
        fun y ↦ MvPolynomial.eval y (((MvPolynomial.pderiv i)^[k]) q) := fun i k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih q,
        coordPartial_eval_mvPolynomial]
  have hfold : ∀ {m : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ) (q : MvPolynomial (Fin d) ℝ),
      foldCoord ι β (fun y ↦ MvPolynomial.eval y q) =
        fun y ↦ MvPolynomial.eval y
          (Fin.foldr m (fun r s ↦ ((MvPolynomial.pderiv (ι r))^[β r]) s) q) := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro ι β q
      rw [foldCoord_succ, Fin.foldr_succ, ih (fun k ↦ ι k.succ) (fun k ↦ β k.succ) q, hiter]
  rw [iteratedPartialDeriv_eq_foldCoord, hfold id α p,
    NumericalAnalysis.FiniteVolume.mvPolyMultiPartial_def]; rfl

/-! ### 3. Partial tensor-product interpolation and multivariate derivative remainder -/

/-- Partial tensor-product Lagrange interpolation operator `T_k f` on `Fin d → ℝ`: interpolates `f`
along the first `k` coordinates `0, ..., k - 1` at nodes `p i 0, ..., p i M` while leaving
coordinates `k, ..., d - 1` untouched. -/
noncomputable def partialBoxInterp {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ) (k : Fin (d + 1))
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  (Fin.foldl k.val
    (fun (g : (Fin d → ℝ) → ℝ) (i : Fin k.val) (z : Fin d → ℝ) ↦
      let idx : Fin d := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩
      ∑ m : Fin (M + 1),
        g (Function.update z idx (p idx m)) *
          (univariateLagrangeBasis (p idx) (M + 1) m).eval (z idx))
    f) y

theorem partialBoxInterp_def {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ) (k : Fin (d + 1))
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    partialBoxInterp p M k f y =
      (Fin.foldl k.val
        (fun (g : (Fin d → ℝ) → ℝ) (i : Fin k.val) (z : Fin d → ℝ) ↦
          let idx : Fin d := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩
          ∑ m : Fin (M + 1),
            g (Function.update z idx (p idx m)) *
              (univariateLagrangeBasis (p idx) (M + 1) m).eval (z idx))
        f) y := by rfl

private noncomputable def coordInterp {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ) (i : Fin d)
    (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  ∑ m : Fin (M + 1),
    g (Function.update y i (p i m)) * (univariateLagrangeBasis (p i) (M + 1) m).eval (y i)

@[simp, grind =]
theorem partialBoxInterp_zero {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    partialBoxInterp p M 0 f y = f y := by simp [partialBoxInterp_def]

@[simp, grind =]
theorem partialBoxInterp_succ {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ) (k : Fin d)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    partialBoxInterp p M k.succ f y =
      ∑ m : Fin (M + 1),
        partialBoxInterp p M k.castSucc f (Function.update y k (p k m)) *
          (univariateLagrangeBasis (p k) (M + 1) m).eval (y k) := by
  simp only [partialBoxInterp_def, Fin.val_succ, Fin.foldl_succ_last, Fin.val_castSucc]; rfl

/-- Full tensor-product consistency: after interpolating all `d` coordinates (`k = Fin.last d`),
`PaperLib.LowerGrid.partialBoxInterp` agrees pointwise with evaluating
`LowerGrid.boxInterpPoly`. -/
theorem partialBoxInterp_last_eq_eval_boxInterpPoly {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partialBoxInterp p M (Fin.last d) f x =
      MvPolynomial.eval x (boxInterpPoly p (fun _ ↦ M + 1) f) := by
  have hprefix : ∀ (r : ℕ) (hr : r ≤ d) (y : Fin d → ℝ),
      partialBoxInterp p M ⟨r, Nat.lt_succ_of_le hr⟩ f y =
        ∑ m : Fin r → Fin (M + 1),
          f (fun j : Fin d ↦ if h : j.val < r then p j (m ⟨j.val, h⟩) else y j) *
            ∏ i : Fin r,
              (univariateLagrangeBasis (p ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) (M + 1) (m i)).eval
                (y ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) := by
    intro r; induction r with
    | zero =>
      intro _ y
      rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le d)⟩ : Fin (d + 1)) = 0 from rfl,
        partialBoxInterp_zero, Fintype.sum_unique]; simp
    | succ r ih =>
      intro hr y
      let kr : Fin d := ⟨r, hr⟩
      rw [show (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (d + 1)) = kr.succ from rfl,
        partialBoxInterp_succ,
        show kr.castSucc = ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ from rfl]
      simp_rw [ih (Nat.le_of_succ_le hr) _, Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (r + 1) ↦ Fin (M + 1))) _ _ fun q ↦ ?_
      have hpt : (fun j : Fin d ↦
          if h : j.val < r then p j (q.2 ⟨j.val, h⟩)
          else Function.update y kr (p kr q.1) j) =
          fun j : Fin d ↦
            if h : j.val < r + 1 then
              p j (Fin.snoc (α := fun _ ↦ Fin (M + 1)) q.2 q.1 ⟨j.val, h⟩)
            else y j := by
        ext j; by_cases hjr : j.val < r
        · have hjr1 : j.val < r + 1 := Nat.lt_succ_of_lt hjr
          have hsnoc : Fin.snoc (α := fun _ ↦ Fin (M + 1)) q.2 q.1 ⟨j.val, hjr1⟩ =
              q.2 ⟨j.val, hjr⟩ := by
            simpa using Fin.snoc_castSucc (α := fun _ ↦ Fin (M + 1)) q.1 q.2 ⟨j.val, hjr⟩
          simp [hjr, hjr1, hsnoc]
        · by_cases hjeq : j.val = r
          · have hjkr : j = kr := Fin.ext hjeq; subst hjkr
            have hjr1 : kr.val < r + 1 := Nat.lt_succ_self r
            have hsnoc : Fin.snoc (α := fun _ ↦ Fin (M + 1)) q.2 q.1 ⟨kr.val, hjr1⟩ = q.1 := by
              simpa [Fin.last] using Fin.snoc_last (α := fun _ ↦ Fin (M + 1)) q.1 q.2
            simp [kr, hsnoc]
          · have hjr1 : ¬ j.val < r + 1 := by omega
            have hjne : j ≠ kr := fun h ↦ hjeq (congrArg Fin.val h)
            simp [hjr, hjr1, Function.update_of_ne hjne]
      rw [hpt, mul_assoc]; congr 1
      rw [Fin.prod_univ_castSucc]; congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi_ne : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hr)⟩ : Fin d) ≠ kr :=
          fun h ↦ Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        simp [Fin.snoc_castSucc, Function.update_of_ne hi_ne]
      · simp [kr, Fin.snoc_last]
  rw [show (Fin.last d : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from rfl,
    hprefix d le_rfl x, eval_boxInterpPoly]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [Fin.eta]

private theorem contDiff_coordInterp {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ) (i : Fin d)
    {n : WithTop ℕ∞} {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (coordInterp p M i g) :=
  ContDiff.sum fun m _ ↦
    (hg.comp (contDiff_update_const i (p i m) n)).mul
      ((poly_eval_contDiff _ n).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i))

private theorem contDiff_partialBoxInterp {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ)
    (k : Fin (d + 1)) {n : WithTop ℕ∞} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (partialBoxInterp p M k f) := by
  have hrec : ∀ (r : ℕ) (hr : r ≤ d),
      ContDiff ℝ n (partialBoxInterp p M ⟨r, Nat.lt_succ_of_le hr⟩ f) := by
    intro r; induction r with
    | zero => intro _; exact hf
    | succ r ih =>
      intro hr
      let kr : Fin d := ⟨r, hr⟩
      have heq : partialBoxInterp p M ⟨r + 1, Nat.lt_succ_of_le hr⟩ f =
          coordInterp p M kr
            (partialBoxInterp p M ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ f) :=
        funext fun y ↦ partialBoxInterp_succ p M kr f y
      rw [heq]; exact contDiff_coordInterp p M kr (ih (Nat.le_of_succ_le hr))
  simpa [Fin.eta] using hrec k.val (Nat.le_of_lt_succ k.isLt)

private theorem coordPartial_iterate_coordInterp_of_ne {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ)
    {i j : Fin d} (hji : j ≠ i) (q : ℕ) {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ q g) :
    (coordPartial j)^[q] (coordInterp p M i g) =
      coordInterp p M i ((coordPartial j)^[q] g) := by
  ext y; rw [coordPartial_iterate_eq_iteratedDeriv]
  have hline : (fun s : ℝ ↦ coordInterp p M i g (Function.update y j s)) =
      fun s ↦ ∑ m : Fin (M + 1),
        g (Function.update (Function.update y i (p i m)) j s) *
          (univariateLagrangeBasis (p i) (M + 1) m).eval (y i) := by
    ext s; dsimp only [coordInterp]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Function.update_comm hji s (p i m) y, Function.update_of_ne hji.symm]
  have hsum_deriv : ∀ (S : Finset (Fin (M + 1))),
      iteratedDeriv q (fun s ↦ ∑ m ∈ S,
        g (Function.update (Function.update y i (p i m)) j s) *
          (univariateLagrangeBasis (p i) (M + 1) m).eval (y i)) (y j) =
      ∑ m ∈ S,
        iteratedDeriv q (fun s ↦ g (Function.update (Function.update y i (p i m)) j s)) (y j) *
          (univariateLagrangeBasis (p i) (M + 1) m).eval (y i) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert m₀ S hm₀ ih =>
      simp_rw [Finset.sum_insert hm₀]
      have h1 : ContDiff ℝ q
          (fun s : ℝ ↦ g (Function.update (Function.update y i (p i m₀)) j s) *
            (univariateLagrangeBasis (p i) (M + 1) m₀).eval (y i)) :=
        (hg.comp (contDiff_update_line _ j q)).mul contDiff_const
      have h2 : ContDiff ℝ q
          (fun s : ℝ ↦ ∑ m ∈ S, g (Function.update (Function.update y i (p i m)) j s) *
            (univariateLagrangeBasis (p i) (M + 1) m).eval (y i)) :=
        ContDiff.sum fun m _ ↦ (hg.comp (contDiff_update_line _ j q)).mul contDiff_const
      rw [iteratedDeriv_fun_add h1.contDiffAt h2.contDiffAt, iteratedDeriv_mul_const_field, ih]
  rw [hline, hsum_deriv Finset.univ]; dsimp only [coordInterp]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [coordPartial_iterate_eq_iteratedDeriv, Function.update_of_ne hji]

private theorem iteratedPartialDeriv_coordInterp {d : ℕ} (p : Fin d → ℕ → ℝ) (M : ℕ)
    (i : Fin d) (β : Fin d → ℕ) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ (∑ j : Fin d, β j : ℕ) g) :
    iteratedPartialDeriv β (coordInterp p M i g) =
      (coordPartial i)^[β i]
        (coordInterp p M i (iteratedPartialDeriv (Function.update β i 0) g)) := by
  let β' : Fin d → ℕ := Function.update β i 0
  have hβ_split : Pi.single i (β i) + β' = β := by
    ext j; by_cases hji : j = i <;> simp [β', hji]
  have hsum_eq : ∑ j : Fin d, (Pi.single i (β i)) j + ∑ j : Fin d, β' j = ∑ j : Fin d, β j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ congr_fun hβ_split j
  have hcomp := iteratedPartialDeriv_iteratedPartialDeriv (Pi.single i (β i)) β'
    (f := coordInterp p M i g) (by
      have hcd := contDiff_coordInterp p M i hg
      rwa [← hsum_eq, Nat.cast_add] at hcd)
  rw [hβ_split] at hcomp; rw [← hcomp]
  have hcomm : ∀ {m : ℕ} (ι : Fin m → Fin d) (γ : Fin m → ℕ),
      (∀ k, γ k = 0 ∨ ι k ≠ i) →
      ∀ {u : (Fin d → ℝ) → ℝ}, ContDiff ℝ (∑ k : Fin m, γ k : ℕ) u →
      foldCoord ι γ (coordInterp p M i u) = coordInterp p M i (foldCoord ι γ u) := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro ι γ hγ u hu
      have hcast : ((γ 0 : WithTop ℕ∞) + ((∑ k : Fin m, γ k.succ : ℕ) : WithTop ℕ∞)) ≤
          ((∑ k : Fin (m + 1), γ k : ℕ) : WithTop ℕ∞) := by
        rw [Fin.sum_univ_succ]; norm_cast
      rw [foldCoord_succ, foldCoord_succ,
        ih (fun k ↦ ι k.succ) (fun k ↦ γ k.succ) (fun k ↦ hγ k.succ)
          (hu.of_le (by rw [Fin.sum_univ_succ]; norm_cast; omega))]
      rcases hγ 0 with h0 | hne
      · simp [h0]
      · exact coordPartial_iterate_coordInterp_of_ne p M hne (γ 0)
          (contDiff_foldCoord (fun k ↦ ι k.succ) (fun k ↦ γ k.succ) hu hcast)
  have hβ'_comm : iteratedPartialDeriv β' (coordInterp p M i g) =
      coordInterp p M i (iteratedPartialDeriv β' g) := by
    rw [iteratedPartialDeriv_eq_foldCoord, iteratedPartialDeriv_eq_foldCoord]
    refine hcomm id β' (fun k ↦ ?_)
      (hg.of_le (by exact_mod_cast (by omega : ∑ j, β' j ≤ ∑ j, β j)))
    by_cases hki : k = i
    · subst hki; left; simp [β']
    · right; exact hki
  rw [hβ'_comm]; ext y
  rw [iteratedPartialDeriv_single, coordPartial_iterate_eq_iteratedDeriv]

private theorem coordPartial_iterate_coordInterp_eq_eval_deriv {d : ℕ} (p : Fin d → ℕ → ℝ)
    (M : ℕ) (i : Fin d) (q : ℕ) (h : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    ((coordPartial i)^[q] (coordInterp p M i h)) y =
      (Polynomial.derivative^[q]
        (_root_.Lagrange.interpolate Finset.univ (fun m : Fin (M + 1) ↦ p i m)
          (fun m ↦ h (Function.update y i (p i m))))).eval (y i) := by
  rw [coordPartial_iterate_eq_iteratedDeriv]
  set P : ℝ[X] := _root_.Lagrange.interpolate Finset.univ (fun m : Fin (M + 1) ↦ p i m)
    (fun m ↦ h (Function.update y i (p i m)))
  have hline : (fun s : ℝ ↦ coordInterp p M i h (Function.update y i s)) = fun s ↦ P.eval s := by
    ext s
    simp [coordInterp, P, _root_.Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      univariateLagrangeBasis_def, Function.update_idem, Function.update_self]
  rw [hline, iteratedDeriv_poly_eval]

private theorem coordPartial_iterate_eq_update_partialDeriv {d : ℕ} (i : Fin d) (q : ℕ)
    (β : Fin d → ℕ) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ (q + ∑ j : Fin d, (Function.update β i 0) j : ℕ) g) :
    (coordPartial i)^[q] (iteratedPartialDeriv (Function.update β i 0) g) =
      iteratedPartialDeriv (Function.update β i q) g := by
  let β' := Function.update β i 0
  have hsplit : Pi.single i q + β' = Function.update β i q := by
    ext j; by_cases hji : j = i <;> simp [β', hji]
  have hcomp := iteratedPartialDeriv_iteratedPartialDeriv (Pi.single i q) β'
    (f := g) (by
      have hq : ((q + ∑ j : Fin d, β' j : ℕ) : WithTop ℕ∞) =
          ((∑ j : Fin d, (Pi.single (M := fun _ ↦ ℕ) i q) j : ℕ) : WithTop ℕ∞) +
            ((∑ j : Fin d, β' j : ℕ) : WithTop ℕ∞) := by simp [Nat.cast_add]
      rwa [hq] at hg)
  rw [hsplit] at hcomp; rw [← hcomp]; ext z
  rw [iteratedPartialDeriv_single, coordPartial_iterate_eq_iteratedDeriv]

private theorem sum_update_le_mul_dim {d M : ℕ} {β : Fin d → ℕ}
    (hβ : ∀ j : Fin d, β j ≤ M + 1) :
    ∑ j : Fin d, β j ≤ (M + 1) * d := by
  calc ∑ j : Fin d, β j ≤ ∑ _j : Fin d, (M + 1) := Finset.sum_le_sum fun j _ ↦ hβ j
    _ = (M + 1) * d := by simp [Nat.mul_comm]

private theorem add_sum_update_zero_le_mul_dim {d M : ℕ} {β : Fin d → ℕ} (i : Fin d)
    (hβ : ∀ j : Fin d, β j ≤ M + 1) {q : ℕ} (hq : q ≤ M + 1) :
    q + ∑ j : Fin d, (Function.update β i 0) j ≤ (M + 1) * d := by
  have hupd : q + ∑ j : Fin d, (Function.update β i 0) j =
      ∑ j : Fin d, (Function.update β i q) j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, zero_add]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hupd]
  exact sum_update_le_mul_dim fun j ↦ by by_cases hj : j = i <;> simp [hj, hq, hβ j]

private theorem update_mem_pi_Icc {d : ℕ} {a b y : Fin d → ℝ}
    (hy : y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))) (k : Fin d) {s : ℝ}
    (hs : s ∈ Set.Icc (a k) (b k)) :
    Function.update y k s ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)) := fun i _ ↦ by
  by_cases hik : i = k
  · subst hik; simpa using hs
  · simpa [hik] using hy i trivial

private theorem coordSlice_props {d M : ℕ} (p : Fin d → ℕ → ℝ) (k : Fin d)
    {γ : Fin d → ℕ} (hγ : ∀ j : Fin d, γ j ≤ M + 1) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ ((M + 1) * d : ℕ) u) (z : Fin d → ℝ) :
    let h := iteratedPartialDeriv (Function.update γ k 0) u
    ContDiff ℝ (M + 1 : ℕ) (fun t ↦ h (Function.update z k t)) ∧
    (∀ s : ℝ, iteratedDeriv (γ k) (fun t ↦ h (Function.update z k t)) s =
      iteratedPartialDeriv γ u (Function.update z k s)) ∧
    (∀ s : ℝ, iteratedDeriv (M + 1) (fun t ↦ h (Function.update z k t)) s =
      iteratedPartialDeriv (Function.update γ k (M + 1)) u (Function.update z k s)) ∧
    iteratedPartialDeriv γ (coordInterp p M k u) z =
      (Polynomial.derivative^[γ k]
        (_root_.Lagrange.interpolate Finset.univ (fun m : Fin (M + 1) ↦ p k m)
          (fun m ↦ h (Function.update z k (p k m))))).eval (z k) := by
  dsimp only
  set h := iteratedPartialDeriv (Function.update γ k 0) u
  have hsum_M1 := add_sum_update_zero_le_mul_dim k hγ (le_refl (M + 1))
  have hsum_γ := add_sum_update_zero_le_mul_dim k hγ (hγ k)
  have hh_cd : ContDiff ℝ (M + 1 : ℕ) h :=
    contDiff_iteratedPartialDeriv (Function.update γ k 0) hu (by rw [add_comm]; exact hsum_M1)
  refine ⟨hh_cd.comp (contDiff_update_line z k (M + 1 : ℕ)), fun s ↦ ?_, fun s ↦ ?_, ?_⟩
  · rw [← coordPartial_iterate_apply_update,
      coordPartial_iterate_eq_update_partialDeriv k (γ k) γ (hu.of_le (by exact_mod_cast hsum_γ)),
      Function.update_eq_self]
  · rw [← coordPartial_iterate_apply_update,
      coordPartial_iterate_eq_update_partialDeriv k (M + 1) γ
        (hu.of_le (by exact_mod_cast hsum_M1))]
  · rw [iteratedPartialDeriv_coordInterp p M k γ
        (hu.of_le (by exact_mod_cast sum_update_le_mul_dim hγ)),
      coordPartial_iterate_coordInterp_eq_eval_deriv]

private theorem abs_iteratedPartialDeriv_partialBoxInterp_le {d M : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (hba1 : ∀ i, b i - a i ≤ 1)
    {p : Fin d → ℕ → ℝ} (hp : ∀ i, Function.Injective (p i))
    (hp_mem : ∀ i (m : Fin (M + 1)), p i m ∈ Set.Icc (a i) (b i))
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ((M + 1) * d : ℕ) f)
    {B : ℝ} (hB : ∀ β : Fin d → ℕ, (∀ i, β i ≤ M + 1) →
      ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)), |iteratedPartialDeriv β f y| ≤ B) :
    ∀ (r : ℕ) (hr : r ≤ d) (β : Fin d → ℕ),
      (∀ i : Fin d, i.val < r → β i ≤ M) →
      (∀ i : Fin d, r ≤ i.val → β i ≤ M + 1) →
      ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
        |iteratedPartialDeriv β
            (partialBoxInterp p M ⟨r, Nat.lt_succ_of_le hr⟩ f) y| ≤ (2 : ℝ) ^ r * B := by
  intro r; induction r with
  | zero =>
    intro _ β _ hge y hy
    rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le d)⟩ : Fin (d + 1)) = 0 from rfl,
      show partialBoxInterp p M 0 f = f from funext (partialBoxInterp_zero p M f),
      pow_zero, one_mul]
    exact hB β (fun i ↦ hge i (Nat.zero_le _)) y hy
  | succ r ih =>
    intro hr β hlt hge y hy
    let kr : Fin d := ⟨r, hr⟩
    set Tr := partialBoxInterp p M kr.castSucc f
    have hβ_all : ∀ j : Fin d, β j ≤ M + 1 := fun j ↦
      if hj : j.val < r + 1 then (hlt j hj).trans (Nat.le_succ M) else hge j (by omega)
    obtain ⟨hline_cd, hslice_q, hslice_M1, hinterp_eq⟩ :=
      coordSlice_props p kr hβ_all (contDiff_partialBoxInterp p M kr.castSucc hf) y
    rw [show (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (d + 1)) = kr.succ from rfl,
      show partialBoxInterp p M kr.succ f = coordInterp p M kr Tr from
        funext (partialBoxInterp_succ p M kr f), hinterp_eq]
    have hBm : ∀ s ∈ Set.Icc (a kr) (b kr),
        |iteratedDeriv (β kr)
          (fun t ↦ iteratedPartialDeriv (Function.update β kr 0) Tr (Function.update y kr t)) s| ≤
          (2 : ℝ) ^ r * B := fun s hs ↦ by
      rw [hslice_q s]
      exact ih (Nat.le_of_succ_le hr) β (fun i hi ↦ hlt i (Nat.lt_succ_of_lt hi))
        (fun i _ ↦ hβ_all i) _ (update_mem_pi_Icc hy kr hs)
    have hBM1 : ∀ s ∈ Set.Icc (a kr) (b kr),
        |iteratedDeriv (M + 1)
          (fun t ↦ iteratedPartialDeriv (Function.update β kr 0) Tr (Function.update y kr t)) s| ≤
          (2 : ℝ) ^ r * B := fun s hs ↦ by
      rw [hslice_M1 s]
      refine ih (Nat.le_of_succ_le hr) (Function.update β kr (M + 1))
        (fun i hi ↦ ?_) (fun i _ ↦ ?_) _ (update_mem_pi_Icc hy kr hs)
      · simpa [show i ≠ kr from fun heq ↦ Nat.ne_of_lt hi (congrArg Fin.val heq)] using
          hlt i (Nat.lt_succ_of_lt hi)
      · by_cases hik : i = kr <;> simp [hik, hβ_all i]
    have hB0 : 0 ≤ (2 : ℝ) ^ r * B :=
      (abs_nonneg _).trans (hBM1 (a kr) (Set.left_mem_Icc.mpr (hab kr).le))
    have hstab := PaperLib.Lagrange.abs_eval_iterate_derivative_interpolate_le_of_contDiff
      (hab kr) (fun _ _ hm ↦ Fin.ext (hp kr hm)) (hp_mem kr) (hlt kr (Nat.lt_succ_self r))
      hline_cd hBm hBM1 (hy kr trivial)
    have hfac_ge : (1 : ℝ) ≤ ((M + 1 - β kr).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (M + 1 - β kr)
    have hsecond : ((2 : ℝ) ^ r * B) / ((M + 1 - β kr).factorial : ℝ) *
        (b kr - a kr) ^ (M + 1 - β kr) ≤ (2 : ℝ) ^ r * B := by
      simpa using mul_le_mul (div_le_self hB0 hfac_ge)
        (pow_le_one₀ (sub_nonneg.mpr (hab kr).le) (hba1 kr))
        (pow_nonneg (sub_nonneg.mpr (hab kr).le) _) hB0
    linarith [hstab, hsecond, show (2 : ℝ) ^ (r + 1) * B = (2 : ℝ) ^ r * B + (2 : ℝ) ^ r * B by
      ring]

/-- **Multivariate tensor-product mixed-partial stability without quasi-uniformity**: if
`ContDiff ℝ ((M + 1) * d) f` and all mixed partials of coordinatewise order at most `M + 1` are
bounded by `B` on `∏ i, [a i, b i]` (`b i - a i ≤ 1`), then for every `α` with `∀ i, α i ≤ M`,
`|(∂^α J f)(x)| ≤ 2^d * B` uniformly on `∏ i, [a i, b i]` independently of node spacing. -/
theorem abs_eval_mvPolyMultiPartial_boxInterpPoly_le_of_bound {d M : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (hba1 : ∀ i, b i - a i ≤ 1)
    {p : Fin d → ℕ → ℝ} (hp : ∀ i, Function.Injective (p i))
    (hp_mem : ∀ i (m : Fin (M + 1)), p i m ∈ Set.Icc (a i) (b i))
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ((M + 1) * d) f)
    {B : ℝ} (hB : ∀ β : Fin d → ℕ, (∀ i, β i ≤ M + 1) →
      ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)), |iteratedPartialDeriv β f y| ≤ B)
    {α : Fin d → ℕ} (hα : ∀ i, α i ≤ M)
    {x : Fin d → ℝ} (hx : x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))) :
    |MvPolynomial.eval x
        (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial α
          (boxInterpPoly p (fun _ ↦ M + 1) f))| ≤ (2 : ℝ) ^ d * B := by
  have hf' : ContDiff ℝ ((M + 1) * d : ℕ) f := by simpa [Nat.cast_mul, Nat.cast_add] using hf
  rw [← iteratedPartialDeriv_eval_mvPolynomial,
    show (fun y ↦ MvPolynomial.eval y (boxInterpPoly p (fun _ ↦ M + 1) f)) =
      partialBoxInterp p M (Fin.last d) f from
      funext fun y ↦ (partialBoxInterp_last_eq_eval_boxInterpPoly p M f y).symm]
  exact abs_iteratedPartialDeriv_partialBoxInterp_le hab hba1 hp hp_mem hf' hB d le_rfl α
    (fun i _ ↦ hα i) (fun i hi ↦ absurd i.isLt (not_lt.mpr hi)) x hx

private theorem sum_sub_succ_fin {d : ℕ} (g : Fin (d + 1) → ℝ) :
    ∑ k : Fin d, (g k.castSucc - g k.succ) = g 0 - g (Fin.last d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_castSucc]
    have hprev := ih (fun j : Fin (d + 1) ↦ g j.castSucc)
    simp only [Fin.castSucc_zero] at hprev; rw [hprev, Fin.succ_last]; ring

private theorem sum_two_pow_fin (d : ℕ) :
    ∑ k : Fin d, (2 : ℝ) ^ (k : ℕ) = (2 : ℝ) ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring

/-- **Explicit bounded-derivative multivariate tensor-product mixed-partial remainder**: for
`a i < b i` with `b i - a i ≤ H` (`0 ≤ H ≤ 1`), pairwise distinct coordinate nodes
`p i 0, ..., p i M ∈ [a i, b i]` without any quasi-uniformity restriction,
`ContDiff ℝ ((M + 1) * d) f` with all mixed partials of coordinatewise order `≤ M + 1` bounded by
`B` on `∏ i, [a i, b i]`, and `∀ i, α i ≤ M`, the mixed-partial interpolation error on
`∏ i, [a i, b i]` is bounded by `((2 ^ d - 1) * B) * H ^ (M + 1 - Finset.univ.sup α)`. -/
theorem abs_iteratedPartialDeriv_sub_boxInterpPoly_le_of_bound {d M : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {H : ℝ} (hH₀ : 0 ≤ H) (hH₁ : H ≤ 1)
    (hba : ∀ i, b i - a i ≤ H) {p : Fin d → ℕ → ℝ} (hp : ∀ i, Function.Injective (p i))
    (hp_mem : ∀ i (k : Fin (M + 1)), p i k ∈ Set.Icc (a i) (b i))
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ((M + 1) * d) f)
    {B : ℝ} (hB : ∀ β : Fin d → ℕ, (∀ i, β i ≤ M + 1) →
      ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)), |iteratedPartialDeriv β f y| ≤ B)
    {α : Fin d → ℕ} (hα : ∀ i, α i ≤ M)
    {x : Fin d → ℝ} (hx : x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))) :
    |iteratedPartialDeriv α f x -
        MvPolynomial.eval x
          (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial α
            (boxInterpPoly p (fun _ ↦ M + 1) f))| ≤
      ((2 : ℝ) ^ d - 1) * B * H ^ (M + 1 - Finset.univ.sup α) := by
  have hf' : ContDiff ℝ ((M + 1) * d : ℕ) f := by simpa [Nat.cast_mul, Nat.cast_add] using hf
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (fun _ ↦ Nat.zero_le _) x hx)
  have hba1 : ∀ i, b i - a i ≤ 1 := fun i ↦ (hba i).trans hH₁
  have htel : iteratedPartialDeriv α f x -
      MvPolynomial.eval x
        (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial α
          (boxInterpPoly p (fun _ ↦ M + 1) f)) =
      ∑ k : Fin d,
        (iteratedPartialDeriv α (partialBoxInterp p M k.castSucc f) x -
          iteratedPartialDeriv α (partialBoxInterp p M k.succ f) x) := by
    rw [sum_sub_succ_fin (fun k ↦ iteratedPartialDeriv α (partialBoxInterp p M k f) x),
      show partialBoxInterp p M 0 f = f from funext (partialBoxInterp_zero p M f),
      show partialBoxInterp p M (Fin.last d) f =
        fun y ↦ MvPolynomial.eval y (boxInterpPoly p (fun _ ↦ M + 1) f) from
        funext (partialBoxInterp_last_eq_eval_boxInterpPoly p M f),
      iteratedPartialDeriv_eval_mvPolynomial]
  have hterm : ∀ k : Fin d,
      |iteratedPartialDeriv α (partialBoxInterp p M k.castSucc f) x -
          iteratedPartialDeriv α (partialBoxInterp p M k.succ f) x| ≤
        (2 : ℝ) ^ (k : ℕ) * B * H ^ (M + 1 - Finset.univ.sup α) := fun k ↦ by
    set Tk := partialBoxInterp p M k.castSucc f
    have hα_all : ∀ j : Fin d, α j ≤ M + 1 := fun j ↦ (hα j).trans (Nat.le_succ M)
    obtain ⟨hline_cd, hslice_q, hslice_M1, hinterp_eq⟩ :=
      coordSlice_props p k hα_all (contDiff_partialBoxInterp p M k.castSucc hf') x
    have hBM1 : ∀ s ∈ Set.Icc (a k) (b k),
        |iteratedDeriv (M + 1)
          (fun t ↦ iteratedPartialDeriv (Function.update α k 0) Tk (Function.update x k t)) s| ≤
          (2 : ℝ) ^ (k : ℕ) * B := fun s hs ↦ by
      rw [hslice_M1 s]
      refine abs_iteratedPartialDeriv_partialBoxInterp_le hab hba1 hp hp_mem hf' hB k.val k.isLt.le
        (Function.update α k (M + 1)) (fun i hi ↦ ?_) (fun i _ ↦ ?_) _ (update_mem_pi_Icc hx k hs)
      · simpa [show i ≠ k from fun heq ↦ Nat.ne_of_lt hi (congrArg Fin.val heq)] using hα i
      · by_cases hik : i = k <;> simp [hik, hα_all i]
    have herr := PaperLib.Lagrange.abs_iteratedDeriv_sub_interpolate_le (hab k)
      (fun _ _ hm ↦ Fin.ext (hp k hm)) (hp_mem k) (hα k) hline_cd hBM1 (hx k trivial)
    rw [hslice_q (x k), Function.update_eq_self, ← hinterp_eq,
      ← show partialBoxInterp p M k.succ f = coordInterp p M k Tk from
        funext (partialBoxInterp_succ p M k f)] at herr
    have hfac_ge : (1 : ℝ) ≤ ((M + 1 - α k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (M + 1 - α k)
    have hpow_H : (b k - a k) ^ (M + 1 - α k) ≤ H ^ (M + 1 - Finset.univ.sup α) :=
      (pow_le_pow_left₀ (sub_nonneg.mpr (hab k).le) (hba k) _).trans
        (pow_le_pow_of_le_one hH₀ hH₁
          (Nat.sub_le_sub_left (Finset.le_sup (f := α) (Finset.mem_univ k)) _))
    exact herr.trans (mul_le_mul (div_le_self (by positivity) hfac_ge) hpow_H
      (pow_nonneg (sub_nonneg.mpr (hab k).le) _) (by positivity))
  rw [htel]
  calc |∑ k : Fin d,
          (iteratedPartialDeriv α (partialBoxInterp p M k.castSucc f) x -
            iteratedPartialDeriv α (partialBoxInterp p M k.succ f) x)|
      ≤ ∑ k : Fin d,
          |iteratedPartialDeriv α (partialBoxInterp p M k.castSucc f) x -
            iteratedPartialDeriv α (partialBoxInterp p M k.succ f) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin d, (2 : ℝ) ^ (k : ℕ) * B * H ^ (M + 1 - Finset.univ.sup α) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : Fin d, (2 : ℝ) ^ (k : ℕ)) * (B * H ^ (M + 1 - Finset.univ.sup α)) := by
        simp_rw [mul_assoc, ← Finset.sum_mul]
    _ = ((2 : ℝ) ^ d - 1) * B * H ^ (M + 1 - Finset.univ.sup α) := by
        rw [sum_two_pow_fin]; ring

/-- Value-error specialization (`α = 0`) of
`PaperLib.LowerGrid.abs_iteratedPartialDeriv_sub_boxInterpPoly_le_of_bound`. -/
theorem abs_sub_boxInterpPoly_le_of_bound {d M : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {H : ℝ} (hH₀ : 0 ≤ H) (hH₁ : H ≤ 1)
    (hba : ∀ i, b i - a i ≤ H) {p : Fin d → ℕ → ℝ} (hp : ∀ i, Function.Injective (p i))
    (hp_mem : ∀ i (k : Fin (M + 1)), p i k ∈ Set.Icc (a i) (b i))
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ((M + 1) * d) f)
    {B : ℝ} (hB : ∀ β : Fin d → ℕ, (∀ i, β i ≤ M + 1) →
      ∀ y ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)), |iteratedPartialDeriv β f y| ≤ B)
    {x : Fin d → ℝ} (hx : x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))) :
    |f x - MvPolynomial.eval x (boxInterpPoly p (fun _ ↦ M + 1) f)| ≤
      ((2 : ℝ) ^ d - 1) * B * H ^ (M + 1) := by
  have hsup0 : Finset.univ.sup (0 : Fin d → ℕ) = 0 := by simp [Pi.zero_def]
  simpa [hsup0] using abs_iteratedPartialDeriv_sub_boxInterpPoly_le_of_bound
    hab hH₀ hH₁ hba hp hp_mem hf hB (α := 0) (fun _ ↦ Nat.zero_le _) hx

/-- **Uniform ambient-box multivariate tensor-product mixed-partial remainder without
quasi-uniformity**: for any `f : (Fin d → ℝ) → ℝ` with `ContDiff ℝ ((M + 1) * d) f`, any ambient
box `∏ i, [a₀ i, b₀ i]`, and any multi-index `α` with `∀ i, α i ≤ M`, there exists `C ≥ 0`
depending **only** on `(d, M, α, f, a₀, b₀)` (independent of `a`, `b`, `H`, and the node arrays
`p`) such that on every sub-box `∏ i, [a i, b i] ⊆ ∏ i, [a₀ i, b₀ i]` of side length at most
`H ≤ 1` and any pairwise distinct nodes `p i 0, ..., p i M ∈ [a i, b i]`,
`|∂^α f(x) - (∂^α J f)(x)| ≤ C * H ^ (M + 1 - Finset.univ.sup α)`. -/
theorem abs_iteratedPartialDeriv_sub_boxInterpPoly_le {d M : ℕ} (a₀ b₀ : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ((M + 1) * d) f)
    {α : Fin d → ℕ} (hα : ∀ i, α i ≤ M) :
    ∃ C ≥ 0, ∀ {a b : Fin d → ℝ} {H : ℝ} {p : Fin d → ℕ → ℝ},
      (∀ i, a₀ i ≤ a i) → (∀ i, a i < b i) → (∀ i, b i ≤ b₀ i) →
      0 ≤ H → H ≤ 1 → (∀ i, b i - a i ≤ H) →
      (∀ i, Function.Injective (p i)) →
      (∀ i (k : Fin (M + 1)), p i k ∈ Set.Icc (a i) (b i)) →
      ∀ x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
        |iteratedPartialDeriv α f x -
            MvPolynomial.eval x
              (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial α
                (boxInterpPoly p (fun _ ↦ M + 1) f))| ≤
          C * H ^ (M + 1 - Finset.univ.sup α) := by
  have hf' : ContDiff ℝ ((M + 1) * d : ℕ) f := by simpa [Nat.cast_mul, Nat.cast_add] using hf
  let Box₀ : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Icc (a₀ i) (b₀ i)
  by_cases hne : Box₀.Nonempty
  · have hcompact : IsCompact Box₀ := isCompact_univ_pi fun _ ↦ isCompact_Icc
    let S : Finset (Fin d → ℕ) := boxFinset fun _ ↦ M + 2
    have h0S : (0 : Fin d → ℕ) ∈ S := mem_boxFinset.mpr fun _ ↦ by simp
    let supOnBox (β : Fin d → ℕ) : ℝ :=
      sSup ((fun y ↦ |iteratedPartialDeriv β f y|) '' Box₀)
    have hsup_le : ∀ β ∈ S, ∀ y ∈ Box₀, |iteratedPartialDeriv β f y| ≤ supOnBox β := by
      intro β hβ y hy
      have hβ_le : ∀ i, β i ≤ M + 1 := fun i ↦ Nat.lt_succ_iff.mp (mem_boxFinset.mp hβ i)
      have hcont : Continuous (fun z ↦ |iteratedPartialDeriv β f z|) :=
        (continuous_iteratedPartialDeriv β
          (hf'.of_le (by exact_mod_cast sum_update_le_mul_dim hβ_le))).abs
      exact le_csSup (hcompact.image hcont).bddAbove ⟨y, hy, rfl⟩
    let B : ℝ := S.sup' ⟨0, h0S⟩ supOnBox
    obtain ⟨y₀, hy₀⟩ := hne
    have hB_nonneg : 0 ≤ B :=
      (abs_nonneg _).trans ((hsup_le 0 h0S y₀ hy₀).trans (Finset.le_sup' supOnBox h0S))
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_two_pow
    refine ⟨((2 : ℝ) ^ d - 1) * B, mul_nonneg (by linarith) hB_nonneg, ?_⟩
    intro a b H p ha hab hb hH₀ hH₁ hba hp hp_mem x hx
    refine abs_iteratedPartialDeriv_sub_boxInterpPoly_le_of_bound
      hab hH₀ hH₁ hba hp hp_mem hf (fun β hβ y hy ↦ ?_) hα hx
    have hβS : β ∈ S := mem_boxFinset.mpr fun i ↦ Nat.lt_succ_of_le (hβ i)
    have hy0 : y ∈ Box₀ := fun i _ ↦ ⟨(ha i).trans (hy i trivial).1, (hy i trivial).2.trans (hb i)⟩
    exact (hsup_le β hβS y hy0).trans (Finset.le_sup' supOnBox hβS)
  · refine ⟨0, le_rfl, fun ha hab hb _ _ _ _ _ _ _ ↦ ?_⟩
    exact absurd ⟨_, fun i _ ↦ ⟨ha i, (hab i).le.trans (hb i)⟩⟩ hne

/-- **Uniform ambient-box multivariate tensor-product value remainder (`O(H^{M+1})`)**: `α = 0`
specialization of `PaperLib.LowerGrid.abs_iteratedPartialDeriv_sub_boxInterpPoly_le`. -/
theorem abs_sub_boxInterpPoly_le {d M : ℕ} (a₀ b₀ : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ((M + 1) * d) f) :
    ∃ C ≥ 0, ∀ {a b : Fin d → ℝ} {H : ℝ} {p : Fin d → ℕ → ℝ},
      (∀ i, a₀ i ≤ a i) → (∀ i, a i < b i) → (∀ i, b i ≤ b₀ i) →
      0 ≤ H → H ≤ 1 → (∀ i, b i - a i ≤ H) →
      (∀ i, Function.Injective (p i)) →
      (∀ i (k : Fin (M + 1)), p i k ∈ Set.Icc (a i) (b i)) →
      ∀ x ∈ Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)),
        |f x - MvPolynomial.eval x (boxInterpPoly p (fun _ ↦ M + 1) f)| ≤
          C * H ^ (M + 1) := by
  have hsup0 : Finset.univ.sup (0 : Fin d → ℕ) = 0 := by simp [Pi.zero_def]
  obtain ⟨C, hC, hbound⟩ :=
    abs_iteratedPartialDeriv_sub_boxInterpPoly_le (M := M) a₀ b₀ hf (α := 0) (fun _ ↦ Nat.zero_le _)
  exact ⟨C, hC, fun ha hab hb hH₀ hH₁ hba hp hp_mem x hx ↦ by
    simpa [hsup0] using hbound ha hab hb hH₀ hH₁ hba hp hp_mem x hx⟩

/-! #### Concrete non-vacuity witness (`d = 2, M = 1`, bilinear interpolation of `x₀² x₁²`) -/

/-- Intended-domain bivariate benchmark witness (`d = 2`, `M = 1`, `f(x) = x₀² x₁²`, `α = ![1, 1]`):
1. `iteratedPartialDeriv ![1, 1] f x = 4 * x 0 * x 1`;
2. on `[0, 1 / 2]²` with bilinear nodes `p i k = k / 2`, the mixed-partial error at
   `x = ![1 / 8, 1 / 8]` is strictly nonzero (`3 / 16`) and satisfies the explicit bound of
   `abs_iteratedPartialDeriv_sub_boxInterpPoly_le_of_bound` with `B = 4` and `H = 1 / 2`. -/
private theorem bilinear_quartic_mixed_partial_error_witness :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 * (x 1) ^ 2
    let p : Fin 2 → ℕ → ℝ := fun _ k ↦ (k : ℝ) / 2
    let x₀ : Fin 2 → ℝ := ![1 / 8, 1 / 8]
    (∀ x : Fin 2 → ℝ, iteratedPartialDeriv ![1, 1] f x = 4 * x 0 * x 1) ∧
    |iteratedPartialDeriv ![1, 1] f x₀ -
        MvPolynomial.eval x₀
          (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial ![1, 1]
            (boxInterpPoly p (fun _ ↦ 2) f))| ≠ 0 ∧
    |iteratedPartialDeriv ![1, 1] f x₀ -
        MvPolynomial.eval x₀
          (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial ![1, 1]
            (boxInterpPoly p (fun _ ↦ 2) f))| ≤
      ((2 : ℝ) ^ 2 - 1) * 4 * (1 / 2 : ℝ) ^ (1 + 1 - Finset.univ.sup (![1, 1] : Fin 2 → ℕ)) := by
  dsimp only
  set f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 * (x 1) ^ 2
  set p : Fin 2 → ℕ → ℝ := fun _ k ↦ (k : ℝ) / 2
  set x₀ : Fin 2 → ℝ := ![1 / 8, 1 / 8]
  have hf_prod : f = fun y : Fin 2 → ℝ ↦ ∏ i : Fin 2, (y i) ^ 2 := by
    ext y; simp [f, Fin.prod_univ_two]
  have hpart11 : ∀ x : Fin 2 → ℝ, iteratedPartialDeriv ![1, 1] f x = 4 * x 0 * x 1 := fun x ↦ by
    rw [hf_prod]
    refine (iteratedPartialDeriv_prod ![1, 1] (fun _ t ↦ t ^ 2) x).trans ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      iteratedDeriv_pow]; norm_num; ring
  have hp_inj : ∀ i : Fin 2, Function.Injective (p i) := fun _ a b hab ↦
    Nat.cast_injective (by dsimp only [p] at hab; linarith : (a : ℝ) = (b : ℝ))
  have hbox_eval : ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval y (boxInterpPoly p (fun _ ↦ 2) f) = (1 / 4 : ℝ) * (y 0 * y 1) := by
    intro y; rw [eval_boxInterpPoly, Finset.sum_eq_single (fun _ : Fin 2 ↦ (1 : Fin 2))]
    · have hbasis : ∀ (i : Fin 2) (t : ℝ),
          (univariateLagrangeBasis (p i) 2 1).eval t = 2 * t := fun i t ↦ by
        have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
        rw [univariateLagrangeBasis_def, _root_.Lagrange.basis, herase, Finset.prod_singleton,
          _root_.Lagrange.basisDivisor]; simp [p]
      rw [Fin.prod_univ_two, hbasis 0 (y 0), hbasis 1 (y 1)]; simp [f, p]; ring
    · intro k _ hkne
      have hex_all : ∀ q : Fin 2 → Fin 2, q ≠ (fun _ ↦ 1) → q 0 = 0 ∨ q 1 = 0 := by decide
      have hzero : f (fun i ↦ p i (k i)) = 0 := by
        rcases hex_all k hkne with hk0 | hk1 <;> [simp [f, p, hk0]; simp [f, p, hk1]]
      rw [hzero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hinterp11 : MvPolynomial.eval x₀
      (NumericalAnalysis.FiniteVolume.mvPolyMultiPartial ![1, 1]
        (boxInterpPoly p (fun _ ↦ 2) f)) = 1 / 4 := by
    rw [← iteratedPartialDeriv_eval_mvPolynomial,
      show (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y (boxInterpPoly p (fun _ ↦ 2) f)) =
        fun y ↦ (1 / 4 : ℝ) * ∏ i : Fin 2, y i by ext y; rw [hbox_eval, Fin.prod_univ_two],
      iteratedPartialDeriv_const_mul,
      (iteratedPartialDeriv_prod ![1, 1] (fun _ t ↦ t) x₀), Fin.prod_univ_two]
    simp [iteratedDeriv_fun_id]
  refine ⟨hpart11, by rw [hpart11 x₀, hinterp11]; simp [x₀]; norm_num, ?_⟩
  have hab : ∀ _ : Fin 2, (0 : ℝ) < (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hba : ∀ _ : Fin 2, (1 / 2 : ℝ) - 0 ≤ (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hp_mem : ∀ (i : Fin 2) (k : Fin 2), p i k ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    intro i k; fin_cases k <;> simp [p]
  have hf_cd : ContDiff ℝ ((1 + 1) * 2) f :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).mul
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)
  have h1d : ∀ {m : ℕ}, m ≤ 2 → ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) (1 / 2) →
      |iteratedDeriv m (fun t : ℝ ↦ t ^ 2) s| ≤ 2 := by
    intro m hm s hs; rw [iteratedDeriv_pow]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · simp only [Nat.descFactorial_zero, Nat.cast_one, tsub_zero, one_mul]
      rw [abs_of_nonneg (sq_nonneg s)]; nlinarith [hs.1, hs.2]
    · simp only [Nat.descFactorial_one, Nat.cast_ofNat]
      change |2 * s ^ 1| ≤ 2; rw [pow_one, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
    · simp
  have hB : ∀ β : Fin 2 → ℕ, (∀ i, β i ≤ 1 + 1) →
      ∀ y ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (1 / 2)),
        |iteratedPartialDeriv β f y| ≤ 4 := fun β hβ y hy ↦ by
    rw [hf_prod, (iteratedPartialDeriv_prod β (fun _ t ↦ t ^ 2) y), Fin.prod_univ_two, abs_mul]
    calc |iteratedDeriv (β 0) (fun x ↦ x ^ 2) (y 0)| *
            |iteratedDeriv (β 1) (fun x ↦ x ^ 2) (y 1)|
        ≤ 2 * 2 := mul_le_mul (h1d (hβ 0) (hy 0 trivial)) (h1d (hβ 1) (hy 1 trivial))
          (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  exact abs_iteratedPartialDeriv_sub_boxInterpPoly_le_of_bound hab (by norm_num) (by norm_num)
    hba hp_inj hp_mem hf_cd hB (by intro i; fin_cases i <;> decide)
    (by intro i _; fin_cases i <;> simp [x₀] <;> norm_num)

end PaperLib.LowerGrid
