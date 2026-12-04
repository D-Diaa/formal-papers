module

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.CurrySchoenberg
public import PaperLib.NumericalAnalysis.Interpolation.CubicSpline.C2Spline
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Greville Abscissae and Clamped Cubic B-Spline Space Isomorphism

Greville abscissae, quadruple-clamped cubic open knot sequences $k^{(x)}$, Marsden's linear
reproduction identity, uniform vs. non-uniform interior-breakpoint coincidence, and the linear
isomorphism between $\mathbb{R}^{N+4}$ and the $C^2$ cubic spline space $\mathcal{S}_3^2(x)$,
continuing `PaperLib.NumericalAnalysis.Interpolation.CubicSpline.C2Spline`.

## Main declarations

* `PaperLib.CubicSpline.grevilleAbscissa`, `PaperLib.CubicSpline.cubicOpenKnots`,
  `PaperLib.CubicSpline.strictMono_grevilleAbscissa_cubicOpenKnots`,
  `PaperLib.CubicSpline.grevilleAbscissa_cubicOpenKnots_interior`,
  `PaperLib.CubicSpline.sum_grevilleAbscissa_mul_clampedBasis_cubicOpenKnots`,
  `PaperLib.CubicSpline.grevilleAbscissa_cubicOpenKnots_uniform_interior`,
  `PaperLib.CubicSpline.grevilleAbscissa_cubicOpenKnots_eq_node_iff`.
* `PaperLib.CubicSpline.c2CubicSplineSpace`, `PaperLib.CubicSpline.c2CubicSplineClampedEquiv`,
  `PaperLib.CubicSpline.finrank_c2CubicSplineSpace`,
  `PaperLib.CubicSpline.clampedBasis_cubicOpenKnots_mem_c2CubicSplineSpace`,
  `PaperLib.CubicSpline.linearIndependent_clampedBasis_cubicOpenKnots`,
  `PaperLib.CubicSpline.clampedBSplineEquiv`.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped Matrix Topology

namespace PaperLib.CubicSpline

/-! ### 3. Greville Abscissae and Clamped Cubic B-Spline Space Isomorphism -/

/-- Degree-`p` Greville abscissa (knot average) `g_i`, equal to `k i` at `p = 0` and
`(∑ j ∈ Finset.Icc 1 p, k (i + j)) / p` for `0 < p` (`BSpline.greville`). -/
abbrev grevilleAbscissa (k : ℕ → ℝ) (p i : ℕ) : ℝ := BSpline.greville k p i

theorem grevilleAbscissa_def (k : ℕ → ℝ) (p i : ℕ) :
    grevilleAbscissa k p i =
      if p = 0 then k i else (∑ j ∈ Finset.Icc 1 p, k (i + j)) / (p : ℝ) :=
  BSpline.greville_def k p i

/-- Explicit cubic (`p = 3`) Greville abscissa `(k (i + 1) + k (i + 2) + k (i + 3)) / 3`. -/
theorem grevilleAbscissa_three (k : ℕ → ℝ) (i : ℕ) :
    grevilleAbscissa k 3 i = (k (i + 1) + k (i + 2) + k (i + 3)) / 3 := by
  change BSpline.greville k 3 i = _
  rw [BSpline.greville_of_pos k (by omega)]
  norm_num [show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide, add_assoc]

/-- Clamped cubic open knot sequence `k^(x) : ℕ → ℝ` for breakpoints `x : Fin (N + 2) → ℝ`,
repeating `x 0` four times on `0..3`, placing `x 1 .. x N` on `4..N+3`, and clamping at
`x (Fin.last (N + 1))` from `N + 4` onwards. -/
@[expose]
def cubicOpenKnots {N : ℕ} (x : Fin (N + 2) → ℝ) (r : ℕ) : ℝ :=
  if r ≤ 3 then x 0
  else if h : r ≤ N + 3 then x ⟨r - 3, by omega⟩
  else x (Fin.last (N + 1))

theorem cubicOpenKnots_def {N : ℕ} (x : Fin (N + 2) → ℝ) (r : ℕ) :
    cubicOpenKnots x r =
      if r ≤ 3 then x 0
      else if h : r ≤ N + 3 then x ⟨r - 3, by omega⟩
      else x (Fin.last (N + 1)) := rfl

@[simp] theorem cubicOpenKnots_of_le_three {N : ℕ} (x : Fin (N + 2) → ℝ) {r : ℕ} (hr : r ≤ 3) :
    cubicOpenKnots x r = x 0 := by simp [cubicOpenKnots_def, hr]

@[simp] theorem cubicOpenKnots_of_ge {N : ℕ} (x : Fin (N + 2) → ℝ) {r : ℕ} (hr : N + 4 ≤ r) :
    cubicOpenKnots x r = x (Fin.last (N + 1)) := by
  have h1 : ¬ r ≤ 3 := by omega
  have h2 : ¬ r ≤ N + 3 := by omega
  simp [cubicOpenKnots_def, h1, h2]

theorem cubicOpenKnots_three_add {N : ℕ} (x : Fin (N + 2) → ℝ) (m : Fin (N + 2)) :
    cubicOpenKnots x (3 + m.val) = x m := by
  rcases Nat.eq_zero_or_pos m.val with hm0 | hmpos
  · have hm : m = 0 := Fin.ext hm0
    rw [hm, Fin.val_zero, add_zero, cubicOpenKnots_of_le_three _ le_rfl]
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ m.isLt) with hlt | heq
    · have h1 : ¬ 3 + m.val ≤ 3 := by omega
      have h2 : 3 + m.val ≤ N + 3 := by omega
      rw [cubicOpenKnots_def, ite_eq_right h1, dite_eq_left h2]
      congr 1; ext; simp
    · have hm : m = Fin.last (N + 1) := Fin.ext heq
      rw [hm, Fin.val_last, cubicOpenKnots_of_ge _ (by omega)]

private lemma isSimpleOpenKnot_cubicOpenKnots {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    BSpline.IsSimpleOpenKnot (cubicOpenKnots x) 3 (N + 8) (x 0) (x (Fin.last (N + 1))) := by
  have hmono : Monotone (cubicOpenKnots x) := by
    intro a b hab
    simp only [cubicOpenKnots_def]
    split_ifs with ha1 hb1 hb2 ha2 hb1' hb2'
    · exact le_rfl
    · exact hx.monotone (Fin.zero_le _)
    · exact hx.monotone (Fin.zero_le _)
    · omega
    · exact hx.monotone (Fin.le_def.mpr (by simp; omega))
    · exact hx.monotone (Fin.le_last _)
    · omega
    · omega
    · exact le_rfl
  refine ⟨by omega, hx (Fin.lt_def.mpr (by simp)), hmono,
    fun j hj ↦ cubicOpenKnots_of_le_three x hj, fun a ha b hb hab ↦ ?_,
    fun j hj ↦ cubicOpenKnots_of_ge x (by omega)⟩
  simp only [Set.mem_Icc] at ha hb
  have ha_le : a ≤ N + 4 := by omega
  have hb_le : b ≤ N + 4 := by omega
  let ma : Fin (N + 2) := ⟨a - 3, by omega⟩
  let mb : Fin (N + 2) := ⟨b - 3, by omega⟩
  have hma : 3 + ma.val = a := by simp [ma]; omega
  have hmb : 3 + mb.val = b := by simp [mb]; omega
  rw [← hma, cubicOpenKnots_three_add, ← hmb, cubicOpenKnots_three_add]
  exact hx (Fin.lt_def.mpr (by simp [ma, mb]; omega))

/-- Monotonicity of `cubicOpenKnots x` for `StrictMono x`. -/
theorem monotone_cubicOpenKnots {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    Monotone (cubicOpenKnots x) := (isSimpleOpenKnot_cubicOpenKnots hx).monotone

/-- Every active cubic B-spline span of `cubicOpenKnots x` is nondegenerate (`k i < k (i + 4)`). -/
theorem cubicOpenKnots_lt_add_four {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (i : Fin (N + 4)) : cubicOpenKnots x i.val < cubicOpenKnots x (i.val + 4) :=
  (isSimpleOpenKnot_cubicOpenKnots hx).knot_lt_add_succ (j := i.val) (by omega)

/-- Strict monotonicity of the `N + 4` cubic Greville abscissae
`i ↦ grevilleAbscissa (cubicOpenKnots x) 3 i.val`. -/
theorem strictMono_grevilleAbscissa_cubicOpenKnots {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) :
    StrictMono (fun i : Fin (N + 4) ↦ grevilleAbscissa (cubicOpenKnots x) 3 i.val) := by
  have hmono := (isSimpleOpenKnot_cubicOpenKnots hx).strictMonoOn_greville (by decide : 0 < 3)
  rw [BSpline.numBasis_def] at hmono
  intro i j hij
  exact hmono (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) hij

/-- Left endpoint cubic Greville abscissa `grevilleAbscissa (cubicOpenKnots x) 3 0 = x 0`. -/
theorem grevilleAbscissa_cubicOpenKnots_zero {N : ℕ} (x : Fin (N + 2) → ℝ) :
    grevilleAbscissa (cubicOpenKnots x) 3 0 = x 0 := by
  rw [grevilleAbscissa_three, cubicOpenKnots_of_le_three _ (by omega),
    cubicOpenKnots_of_le_three _ (by omega), cubicOpenKnots_of_le_three _ (by omega)]
  ring

/-- Right endpoint cubic Greville abscissa
`grevilleAbscissa (cubicOpenKnots x) 3 (N + 3) = x (Fin.last (N + 1))`. -/
theorem grevilleAbscissa_cubicOpenKnots_last {N : ℕ} (x : Fin (N + 2) → ℝ) :
    grevilleAbscissa (cubicOpenKnots x) 3 (N + 3) = x (Fin.last (N + 1)) := by
  rw [grevilleAbscissa_three, cubicOpenKnots_of_ge _ (by omega),
    cubicOpenKnots_of_ge _ (by omega), cubicOpenKnots_of_ge _ (by omega)]
  ring

/-- Second cubic Greville abscissa `g_1 = (2 x_0 + x_1) / 3`. -/
theorem grevilleAbscissa_cubicOpenKnots_one {N : ℕ} (x : Fin (N + 2) → ℝ) :
    grevilleAbscissa (cubicOpenKnots x) 3 1 = (2 * x 0 + x 1) / 3 := by
  rw [grevilleAbscissa_three, cubicOpenKnots_of_le_three _ (by omega),
    cubicOpenKnots_of_le_three _ (by omega), show (1 + 3 : ℕ) = 3 + (1 : Fin (N + 2)).val by rfl,
    cubicOpenKnots_three_add]
  ring

/-- Penultimate cubic Greville abscissa `g_{N + 2} = (x_N + 2 x_{N + 1}) / 3`. -/
theorem grevilleAbscissa_cubicOpenKnots_penultimate {N : ℕ} (x : Fin (N + 2) → ℝ) :
    grevilleAbscissa (cubicOpenKnots x) 3 (N + 2) =
      (x (Fin.last N).castSucc + 2 * x (Fin.last (N + 1))) / 3 := by
  rw [grevilleAbscissa_three,
    show N + 2 + 1 = 3 + (Fin.last N).castSucc.val by simp; omega, cubicOpenKnots_three_add,
    cubicOpenKnots_of_ge _ (by omega), cubicOpenKnots_of_ge _ (by omega)]
  ring

/-- Explicit interior cubic Greville abscissa formula
`g_{i + 2} = (x_i + x_{i + 1} + x_{i + 2}) / 3` for every interior triple `i : Fin N`. -/
theorem grevilleAbscissa_cubicOpenKnots_interior {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) :
    grevilleAbscissa (cubicOpenKnots x) 3 (i.val + 2) =
      (x i.castSucc.castSucc + x i.succ.castSucc + x i.succ.succ) / 3 := by
  rw [grevilleAbscissa_three,
    show i.val + 2 + 1 = 3 + i.castSucc.castSucc.val by simp; omega, cubicOpenKnots_three_add,
    show i.val + 2 + 2 = 3 + i.succ.castSucc.val by simp; omega, cubicOpenKnots_three_add,
    show i.val + 2 + 3 = 3 + i.succ.succ.val by simp; omega, cubicOpenKnots_three_add]

/-- **Marsden's Linear Reproduction Identity for Clamped Cubic B-Splines**:
`∑ i : Fin (N + 4), g_i * B_{i,3}(t) = t` for every `t ∈ Set.Icc (x 0) (x (Fin.last (N + 1)))`. -/
theorem sum_grevilleAbscissa_mul_clampedBasis_cubicOpenKnots {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last (N + 1)))) :
    ∑ i : Fin (N + 4),
        grevilleAbscissa (cubicOpenKnots x) 3 i.val *
          BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val t = t := by
  let k := cubicOpenKnots x
  have hk3 : k 3 = x 0 := cubicOpenKnots_of_le_three x (by omega)
  have hkN4 : k (N + 4) = x (Fin.last (N + 1)) := cubicOpenKnots_of_ge x le_rfl
  have hk3_lt : k 3 < k (N + 3 + 1) := by
    rw [hk3, hkN4]; exact hx (Fin.lt_def.mpr (by simp))
  have hclamp : ∀ r ∈ Finset.Icc 1 3, k (N + 3 + r) = k (N + 3 + 1) := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    change cubicOpenKnots x (N + 3 + r) = cubicOpenKnots x (N + 3 + 1)
    rw [cubicOpenKnots_of_ge x (by omega), cubicOpenKnots_of_ge x (by omega)]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ grevilleAbscissa k 3 i *
      BSpline.clampedBasis k 3 (N + 3) i t) (N + 4)]
  exact BSpline.sum_greville_mul_clampedBasis (monotone_cubicOpenKnots hx) (by decide)
    (by omega) hk3_lt hclamp (by simpa [hk3, hkN4] using ht)

/-- On a uniform grid `x m = a + m * h` (`h = (b - a) / (N + 1)`), every interior cubic Greville
abscissa coincides with the interior breakpoint `x i.succ.castSucc`. -/
theorem grevilleAbscissa_cubicOpenKnots_uniform_interior {N : ℕ} (a b : ℝ) (i : Fin N) :
    let h := (b - a) / ((N + 1 : ℕ) : ℝ)
    let x : Fin (N + 2) → ℝ := fun m ↦ a + (m.val : ℝ) * h
    grevilleAbscissa (cubicOpenKnots x) 3 (i.val + 2) = x i.succ.castSucc := by
  intro h x
  rw [grevilleAbscissa_cubicOpenKnots_interior]
  dsimp [x]
  push_cast
  ring

/-- Non-uniform interior Greville coincidence criterion: `g_{i + 2} = x_{i + 1}` if and only if
the two adjacent cells `[x_i, x_{i+1}]` and `[x_{i+1}, x_{i+2}]` have equal length. -/
theorem grevilleAbscissa_cubicOpenKnots_eq_node_iff {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) :
    grevilleAbscissa (cubicOpenKnots x) 3 (i.val + 2) = x i.succ.castSucc ↔
      x i.succ.succ - x i.succ.castSucc = x i.succ.castSucc - x i.castSucc.castSucc := by
  rw [grevilleAbscissa_cubicOpenKnots_interior]
  constructor <;> intro h <;> linarith

/-- Concrete non-uniform mismatch witness on `x = ![0, 1, 4, 5]`: `StrictMono x` holds and
the first interior cubic Greville abscissa is `5 / 3 ≠ 1 = x 1`. -/
private lemma grevilleAbscissa_cubicOpenKnots_nonuniform_witness :
    let x : Fin 4 → ℝ := ![0, 1, 4, 5]
    StrictMono x ∧
      grevilleAbscissa (cubicOpenKnots x) 3 2 = 5 / 3 ∧
      grevilleAbscissa (cubicOpenKnots x) 3 2 ≠ x 1 := by
  intro x
  have hx : StrictMono x := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢; norm_num
  have hg2 : grevilleAbscissa (cubicOpenKnots x) 3 2 = 5 / 3 := by
    have h := grevilleAbscissa_cubicOpenKnots_interior x (0 : Fin 2)
    simpa [x] using h.trans (by norm_num [x])
  refine ⟨hx, hg2, ?_⟩
  rw [hg2]; norm_num [x]

/-! #### The $C^2$ Cubic Spline Space and Clamped B-Spline Basis Isomorphism -/

/-- Closed domain `[x 0, x (Fin.last (N + 1))]` of a subdivision `x : Fin (N + 2) → ℝ`. -/
abbrev domainIcc {N : ℕ} (x : Fin (N + 2) → ℝ) : Set ℝ := Icc (x 0) (x (Fin.last (N + 1)))

/-- Real vector space `S_3^2(x)` of functions on `Icc (x 0) (x (Fin.last (N + 1)))` extending to a
`ContDiffOn ℝ 2` cellwise-cubic (`natDegree ≤ 3`) function on `x`. -/
@[expose]
def c2CubicSplineSpace {N : ℕ} (x : Fin (N + 2) → ℝ) :
    Submodule ℝ (Icc (x 0) (x (Fin.last (N + 1))) → ℝ) where
  carrier := {s | ∃ g : ℝ → ℝ, (∀ t : Icc (x 0) (x (Fin.last (N + 1))), s t = g t.1) ∧
    ContDiffOn ℝ 2 g (Icc (x 0) (x (Fin.last (N + 1)))) ∧
    ∀ j : Fin (N + 1), ∃ p : Polynomial ℝ, p.natDegree ≤ 3 ∧
      EqOn g (fun t ↦ p.eval t) (Icc (x j.castSucc) (x j.succ))}
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ rfl, contDiffOn_const,
    fun _ ↦ ⟨0, by simp, fun _ _ ↦ by simp⟩⟩
  add_mem' := by
    rintro a b ⟨ga, ha_eq, ha_cd, ha_poly⟩ ⟨gb, hb_eq, hb_cd, hb_poly⟩
    refine ⟨ga + gb, fun t ↦ by simp [ha_eq t, hb_eq t], ha_cd.add hb_cd, fun j ↦ ?_⟩
    obtain ⟨pa, hda, hpa⟩ := ha_poly j
    obtain ⟨pb, hdb, hpb⟩ := hb_poly j
    exact ⟨pa + pb, (Polynomial.natDegree_add_le _ _).trans (max_le hda hdb),
      fun t ht ↦ by simp [hpa ht, hpb ht]⟩
  smul_mem' := by
    rintro c a ⟨ga, ha_eq, ha_cd, ha_poly⟩
    refine ⟨c • ga, fun t ↦ by simp [ha_eq t], contDiffOn_const.mul ha_cd, fun j ↦ ?_⟩
    obtain ⟨pa, hda, hpa⟩ := ha_poly j
    exact ⟨Polynomial.C c * pa, (Polynomial.natDegree_C_mul_le _ _).trans hda,
      fun t ht ↦ by simp [hpa ht]⟩

theorem mem_c2CubicSplineSpace_iff {N : ℕ} (x : Fin (N + 2) → ℝ)
    (s : Icc (x 0) (x (Fin.last (N + 1))) → ℝ) :
    s ∈ c2CubicSplineSpace x ↔
      ∃ g : ℝ → ℝ, (∀ t : Icc (x 0) (x (Fin.last (N + 1))), s t = g t.1) ∧
        ContDiffOn ℝ 2 g (Icc (x 0) (x (Fin.last (N + 1)))) ∧
        ∀ j : Fin (N + 1), ∃ p : Polynomial ℝ, p.natDegree ≤ 3 ∧
          EqOn g (fun t ↦ p.eval t) (Icc (x j.castSucc) (x j.succ)) := by
  rfl

/-- Every global `clampedCubicSpline x f s₀ sLast` restricts into `c2CubicSplineSpace x`. -/
theorem clampedCubicSpline_restrict_mem_c2CubicSplineSpace {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    (fun t : Icc (x 0) (x (Fin.last (N + 1))) ↦ clampedCubicSpline x f s₀ sLast t.1) ∈
      c2CubicSplineSpace x := by
  rw [mem_c2CubicSplineSpace_iff]
  refine ⟨clampedCubicSpline x f s₀ sLast, fun _ ↦ rfl,
    (contDiff_two_clampedCubicSpline hx f s₀ sLast).contDiffOn, fun j ↦ ?_⟩
  refine ⟨hermiteCellPoly (x j.castSucc) (x j.succ) (f j.castSucc) (f j.succ)
      (clampedSlopes x f s₀ sLast j.castSucc) (clampedSlopes x f s₀ sLast j.succ),
    natDegree_hermiteCellPoly_le _ _ _ _ _ _, fun t ht ↦ ?_⟩
  dsimp only
  rw [eval_hermiteCellPoly, clampedCubicSpline_def,
    piecewiseHermite_eq_hermiteCell_of_mem_Icc hx f _ j ht]

/-- **Clamped Hermite Linear Isomorphism** between `c2CubicSplineSpace x` and
`(Fin (N + 2) → ℝ) × (ℝ × ℝ)`, recording nodal values and boundary slopes. -/
@[expose]
def c2CubicSplineClampedEquiv {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    c2CubicSplineSpace x ≃ₗ[ℝ] ((Fin (N + 2) → ℝ) × (ℝ × ℝ)) where
  toFun s :=
    (fun i ↦ s.1 ⟨x i, ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩⟩,
      (derivWithin (Function.extend Subtype.val s.1 0) (Icc (x 0) (x (Fin.last (N + 1)))) (x 0),
       derivWithin (Function.extend Subtype.val s.1 0)
         (Icc (x 0) (x (Fin.last (N + 1)))) (x (Fin.last (N + 1)))))
  invFun p :=
    ⟨fun t ↦ clampedCubicSpline x p.1 p.2.1 p.2.2 t.1,
      clampedCubicSpline_restrict_mem_c2CubicSplineSpace hx p.1 p.2.1 p.2.2⟩
  map_add' a b := by
    obtain ⟨ga, ha_eq, ha_cd, _⟩ := (mem_c2CubicSplineSpace_iff x a.1).mp a.2
    obtain ⟨gb, hb_eq, hb_cd, _⟩ := (mem_c2CubicSplineSpace_iff x b.1).mp b.2
    let I := Icc (x 0) (x (Fin.last (N + 1)))
    have ha_ext : EqOn (Function.extend Subtype.val a.1 0) ga I := fun t ht ↦ by
      rw [Subtype.val_injective.extend_apply a.1 0 ⟨t, ht⟩, ha_eq ⟨t, ht⟩]
    have hb_ext : EqOn (Function.extend Subtype.val b.1 0) gb I := fun t ht ↦ by
      rw [Subtype.val_injective.extend_apply b.1 0 ⟨t, ht⟩, hb_eq ⟨t, ht⟩]
    have hab_ext : EqOn (Function.extend Subtype.val (a + b).1 0) (ga + gb) I := fun t ht ↦ by
      rw [Subtype.val_injective.extend_apply (a + b).1 0 ⟨t, ht⟩]
      exact congrArg₂ (· + ·) (ha_eq ⟨t, ht⟩) (hb_eq ⟨t, ht⟩)
    have hlt : x 0 < x (Fin.last (N + 1)) := hx (Fin.lt_def.mpr (by simp))
    have h0 : x 0 ∈ I := ⟨le_rfl, hlt.le⟩
    have hL : x (Fin.last (N + 1)) ∈ I := ⟨hlt.le, le_rfl⟩
    have ha_d0 : DifferentiableWithinAt ℝ ga I (x 0) :=
      (ha_cd.differentiableOn (by norm_num)) _ h0
    have hb_d0 : DifferentiableWithinAt ℝ gb I (x 0) :=
      (hb_cd.differentiableOn (by norm_num)) _ h0
    have ha_dL : DifferentiableWithinAt ℝ ga I (x (Fin.last (N + 1))) :=
      (ha_cd.differentiableOn (by norm_num)) _ hL
    have hb_dL : DifferentiableWithinAt ℝ gb I (x (Fin.last (N + 1))) :=
      (hb_cd.differentiableOn (by norm_num)) _ hL
    refine Prod.ext (funext fun _ ↦ rfl) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.snd_add]
      rw [derivWithin_congr hab_ext (hab_ext h0), derivWithin_congr ha_ext (ha_ext h0),
        derivWithin_congr hb_ext (hb_ext h0)]
      exact derivWithin_add ha_d0 hb_d0
    · simp only [Prod.snd_add]
      rw [derivWithin_congr hab_ext (hab_ext hL), derivWithin_congr ha_ext (ha_ext hL),
        derivWithin_congr hb_ext (hb_ext hL)]
      exact derivWithin_add ha_dL hb_dL
  map_smul' c a := by
    obtain ⟨ga, ha_eq, ha_cd, _⟩ := (mem_c2CubicSplineSpace_iff x a.1).mp a.2
    let I := Icc (x 0) (x (Fin.last (N + 1)))
    have ha_ext : EqOn (Function.extend Subtype.val a.1 0) ga I := fun t ht ↦ by
      rw [Subtype.val_injective.extend_apply a.1 0 ⟨t, ht⟩, ha_eq ⟨t, ht⟩]
    have hca_ext : EqOn (Function.extend Subtype.val (c • a).1 0) (fun t ↦ c * ga t) I :=
      fun t ht ↦ by
        rw [Subtype.val_injective.extend_apply (c • a).1 0 ⟨t, ht⟩]
        exact congrArg (c * ·) (ha_eq ⟨t, ht⟩)
    have h0 : x 0 ∈ I := ⟨le_rfl, (hx (Fin.lt_def.mpr (by simp))).le⟩
    have hL : x (Fin.last (N + 1)) ∈ I := ⟨(hx (Fin.lt_def.mpr (by simp))).le, le_rfl⟩
    refine Prod.ext (funext fun _ ↦ rfl) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      rw [derivWithin_congr hca_ext (hca_ext h0), derivWithin_congr ha_ext (ha_ext h0),
        derivWithin_const_mul _ (ha_cd.differentiableOn (by norm_num) _ h0)]
    · simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      rw [derivWithin_congr hca_ext (hca_ext hL), derivWithin_congr ha_ext (ha_ext hL),
        derivWithin_const_mul _ (ha_cd.differentiableOn (by norm_num) _ hL)]
  left_inv s := by
    obtain ⟨g, hs_eq, hg_cd, hg_poly⟩ := (mem_c2CubicSplineSpace_iff x s.1).mp s.2
    let I := Icc (x 0) (x (Fin.last (N + 1)))
    have hext : EqOn (Function.extend Subtype.val s.1 0) g I := fun t ht ↦ by
      rw [Subtype.val_injective.extend_apply s.1 0 ⟨t, ht⟩, hs_eq ⟨t, ht⟩]
    have h0 : x 0 ∈ I := ⟨le_rfl, (hx (Fin.lt_def.mpr (by simp))).le⟩
    have hL : x (Fin.last (N + 1)) ∈ I := ⟨(hx (Fin.lt_def.mpr (by simp))).le, le_rfl⟩
    have hd0 : derivWithin (Function.extend Subtype.val s.1 0) I (x 0) = derivWithin g I (x 0) :=
      derivWithin_congr hext (hext h0)
    have hdL : derivWithin (Function.extend Subtype.val s.1 0) I (x (Fin.last (N + 1))) =
        derivWithin g I (x (Fin.last (N + 1))) := derivWithin_congr hext (hext hL)
    have hval : (fun i ↦ s.1 ⟨x i, ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩⟩) =
        fun i ↦ g (x i) := funext fun i ↦ hs_eq _
    have huniq := eqOn_clampedCubicSpline_of_contDiffOn_two hx hg_cd hg_poly
    ext t
    change clampedCubicSpline x
        (fun i ↦ s.1 ⟨x i, ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩⟩)
        (derivWithin (Function.extend Subtype.val s.1 0) I (x 0))
        (derivWithin (Function.extend Subtype.val s.1 0) I (x (Fin.last (N + 1)))) t.1 = s.1 t
    rw [hval, hd0, hdL, ← huniq t.2, hs_eq t]
  right_inv p := by
    rcases p with ⟨f, s₀, sLast⟩
    let S := clampedCubicSpline x f s₀ sLast
    let I := Icc (x 0) (x (Fin.last (N + 1)))
    have hS_ext : EqOn (Function.extend Subtype.val (fun t : I ↦ S t.1) 0) S I := fun t ht ↦
      Subtype.val_injective.extend_apply (fun y : I ↦ S y.1) 0 ⟨t, ht⟩
    have hlt : x 0 < x (Fin.last (N + 1)) := hx (Fin.lt_def.mpr (by simp))
    have h0 : x 0 ∈ I := ⟨le_rfl, hlt.le⟩
    have hL : x (Fin.last (N + 1)) ∈ I := ⟨hlt.le, le_rfl⟩
    have hS_diff : Differentiable ℝ S :=
      (contDiff_two_clampedCubicSpline hx f s₀ sLast).differentiable (by norm_num)
    have hd0 : derivWithin (Function.extend Subtype.val (fun t : I ↦ S t.1) 0) I (x 0) = s₀ := by
      rw [derivWithin_congr hS_ext (hS_ext h0),
        ((hS_diff (x 0)).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt _ h0)),
        deriv_clampedCubicSpline_zero hx f s₀ sLast]
    have hdL : derivWithin (Function.extend Subtype.val (fun t : I ↦ S t.1) 0) I
        (x (Fin.last (N + 1))) = sLast := by
      rw [derivWithin_congr hS_ext (hS_ext hL),
        ((hS_diff (x (Fin.last (N + 1)))).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hlt _ hL)),
        deriv_clampedCubicSpline_last hx f s₀ sLast]
    refine Prod.ext (funext fun i ↦ clampedCubicSpline_node hx f s₀ sLast i) (Prod.ext hd0 hdL)

@[simp] theorem c2CubicSplineClampedEquiv_apply {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (s : c2CubicSplineSpace x) :
    c2CubicSplineClampedEquiv hx s =
      (fun i ↦ s.1 ⟨x i, ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩⟩,
        (derivWithin (Function.extend Subtype.val s.1 0)
            (Icc (x 0) (x (Fin.last (N + 1)))) (x 0),
          derivWithin (Function.extend Subtype.val s.1 0)
            (Icc (x 0) (x (Fin.last (N + 1)))) (x (Fin.last (N + 1))))) := rfl

@[simp] theorem c2CubicSplineClampedEquiv_symm_apply {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (p : (Fin (N + 2) → ℝ) × (ℝ × ℝ))
    (t : Icc (x 0) (x (Fin.last (N + 1)))) :
    ((c2CubicSplineClampedEquiv hx).symm p).1 t = clampedCubicSpline x p.1 p.2.1 p.2.2 t.1 := rfl

/-- Finite-dimensionality of `c2CubicSplineSpace x`. -/
theorem finite_c2CubicSplineSpace {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    Module.Finite ℝ (c2CubicSplineSpace x) :=
  Module.Finite.equiv (c2CubicSplineClampedEquiv hx).symm

/-- Exact vector-space dimension `Module.finrank ℝ (c2CubicSplineSpace x) = N + 4`. -/
theorem finrank_c2CubicSplineSpace {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    Module.finrank ℝ (c2CubicSplineSpace x) = N + 4 := by
  have heq := (c2CubicSplineClampedEquiv hx).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at heq
  omega

private lemma clampedBasis_eq_basis_of_lt_last {N : ℕ} {x : Fin (N + 2) → ℝ}
    {t : ℝ} (ht : t < x (Fin.last (N + 1))) (p r : ℕ) :
    BSpline.clampedBasis (cubicOpenKnots x) p (N + 3) r t =
      BSpline.basis (cubicOpenKnots x) p r t :=
  BSpline.clampedBasis_eq_basis_of_lt (cubicOpenKnots x) p (N + 3) r
    (by rw [cubicOpenKnots_of_ge x le_rfl]; exact ht)

private noncomputable def cubicZKnots {N : ℕ} (x : Fin (N + 2) → ℝ) (m : ℤ) : ℝ :=
  if m ≤ 0 then x 0
  else if h : m ≤ (N + 1 : ℕ) then x ⟨m.toNat, by omega⟩
  else x (Fin.last (N + 1))

private lemma cubicZKnots_eq_cubicOpenKnots {N : ℕ} (x : Fin (N + 2) → ℝ) (m : ℕ) :
    cubicZKnots x ((m : ℤ) - 3) = cubicOpenKnots x m := by
  simp only [cubicZKnots, cubicOpenKnots_def]
  split_ifs with h1 h2 h3 h4 h5
  · rfl
  · omega
  · omega
  · omega
  · congr 1
    apply Fin.ext
    dsimp only
    have hm3 : 3 ≤ m := by omega
    have hnat : ((m : ℤ) - 3).toNat = m - 3 := by
      have : ((m : ℤ) - 3) = ((m - 3 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hm3]; rfl
      rw [this, Int.toNat_natCast]
    exact hnat
  · have hm_eq : m = N + 4 := by omega
    subst hm_eq
    congr 1; apply Fin.ext; dsimp only
    have hm' : ((N + 4 : ℕ) : ℤ) - 3 = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hm', Int.toNat_natCast]; simp
  · omega
  · omega
  · rfl

private lemma isClampedKnotVector_cubicZKnots {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    BSpline.IsClampedKnotVector (cubicZKnots x) 3 (N + 4) (x 0) (x (Fin.last (N + 1))) := by
  have hmono : Monotone (cubicZKnots x) := by
    intro a b hab
    simp only [cubicZKnots]
    split_ifs with ha1 hb1 hb2 ha2 hb1' hb2'
    · exact le_rfl
    · exact hx.monotone (Fin.zero_le _)
    · exact hx.monotone (Fin.zero_le _)
    · omega
    · exact hx.monotone (Fin.le_def.mpr (by simp; omega))
    · exact hx.monotone (Fin.le_last _)
    · omega
    · omega
    · exact le_rfl
  refine ⟨by omega, hx (Fin.lt_def.mpr (by simp)), hmono, fun k hk ↦ ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [Finset.mem_Icc] at hk
    have hk0 : k ≤ 0 := hk.2
    simp [cubicZKnots, hk0]
  · have h01 : (0 : Fin (N + 2)) < ⟨1, by omega⟩ := Fin.lt_def.mpr (by simp)
    have hlt := hx h01
    have h1eq : cubicZKnots x 1 = x ⟨1, by omega⟩ := by
      rw [cubicZKnots, ite_eq_right (by omega), dite_eq_left (by omega : (1 : ℤ) ≤ (N + 1 : ℕ))]
      rfl
    rwa [h1eq]
  · have hN0 : cubicZKnots x (((N + 4 : ℕ) : ℤ) - (3 : ℕ) - 1) = x (Fin.last N).castSucc := by
      have hm : (((N + 4 : ℕ) : ℤ) - (3 : ℕ) - 1) = (N : ℤ) := by omega
      rw [hm]; simp only [cubicZKnots]
      split_ifs with h1 h2
      · have hN0 : N = 0 := by omega
        subst hN0; rfl
      · congr 1
      · omega
    rw [hN0]
    exact hx (Fin.lt_def.mpr (by simp))
  · rw [Finset.mem_Icc] at hk
    have h1 : ¬ k ≤ 0 := by omega
    dsimp [cubicZKnots]
    rw [ite_eq_right h1]
    split_ifs with h2
    · have hk_eq : k = ((N + 1 : ℕ) : ℤ) := by omega
      congr 1; exact Fin.ext (by simp [hk_eq])
    · rfl

private lemma zBasis_cubicZKnots_eq_basis {N : ℕ} (x : Fin (N + 2) → ℝ) (p r : ℕ) (t : ℝ) :
    BSpline.zBasis (cubicZKnots x) p ((r : ℤ) - 2) t = BSpline.basis (cubicOpenKnots x) p r t := by
  have hb := BSpline.zBasis_eq_basis_shift (cubicZKnots x) (-2) p r t
  rw [show (-2 : ℤ) + (r : ℤ) = (r : ℤ) - 2 by omega] at hb
  rw [hb]; congr 1; ext j
  rw [show (-2 : ℤ) + (j : ℤ) - 1 = (j : ℤ) - 3 by omega, cubicZKnots_eq_cubicOpenKnots]

private lemma clampedBasis_cubicOpenKnots_eq_extend {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (i : Fin (N + 4)) (t : ℝ) :
    BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val t =
      if t = x (Fin.last (N + 1)) then (if i.val = N + 3 then 1 else 0)
      else BSpline.zBasis (cubicZKnots x) 3 ((i.val : ℤ) - 2) t := by
  have hk3 : cubicOpenKnots x 3 < cubicOpenKnots x (N + 3 + 1) := by
    rw [cubicOpenKnots_of_le_three x (by omega), cubicOpenKnots_of_ge x le_rfl]
    exact hx (Fin.lt_def.mpr (by simp))
  have hkN : cubicOpenKnots x (N + 3 + 1) = x (Fin.last (N + 1)) := cubicOpenKnots_of_ge x le_rfl
  by_cases ht : t = x (Fin.last (N + 1))
  · rw [ht, ← hkN, BSpline.clampedBasis_right hk3, ite_eq_left rfl]
  · rw [ite_eq_right ht, BSpline.clampedBasis_def, hkN, ite_eq_right (fun h ↦ ht h.1),
      zBasis_cubicZKnots_eq_basis]

private lemma cubicZKnots_span_eq {N : ℕ} (x : Fin (N + 2) → ℝ) (j : Fin (N + 1)) :
    cubicZKnots x (j.val : ℤ) = x j.castSucc ∧
      cubicZKnots x ((j.val : ℤ) + 1) = x j.succ := by
  constructor
  · simp only [cubicZKnots]
    split_ifs with h1 h2
    · have hj0 : j.val = 0 := by omega
      exact congrArg x (Fin.ext hj0.symm)
    · exact congrArg x (Fin.ext (Int.toNat_natCast j.val))
    · exfalso; apply h2; exact Int.ofNat_le.mpr (by omega)
  · simp only [cubicZKnots]
    split_ifs with h1 h2
    · exfalso; omega
    · have h : ((j.val : ℤ) + 1) = ((j.val + 1 : ℕ) : ℤ) := by push_cast; ring
      exact congrArg x (Fin.ext (by change ((j.val : ℤ) + 1).toNat = j.val + 1; rw [h]; rfl))
    · exfalso; apply h2
      exact_mod_cast (by omega : j.val + 1 ≤ N + 1)

private lemma cubicOpenKnots_knot_free {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (j : Fin (N + 1)) (r : ℕ) :
    cubicOpenKnots x r ≤ x j.castSucc ∨ x j.succ ≤ cubicOpenKnots x r := by
  rcases le_or_gt r 3 with hr3 | hr3
  · left; rw [cubicOpenKnots_of_le_three x hr3]; exact hx.monotone (Fin.zero_le _)
  · rcases le_or_gt r (N + 3) with hrN | hrN
    · have hrm : cubicOpenKnots x r = x ⟨r - 3, by omega⟩ := by
        rw [cubicOpenKnots_def, ite_eq_right (by omega), dite_eq_left hrN]
      rw [hrm]
      rcases le_or_gt (r - 3) j.val with hle | hgt
      · left; exact hx.monotone (Fin.le_def.mpr (by simpa using hle))
      · right; exact hx.monotone (Fin.le_def.mpr (by simp; omega))
    · right; rw [cubicOpenKnots_of_ge x hrN]; exact hx.monotone (Fin.le_last _)

private lemma basisPoly_derivative_eq_diff {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (j : Fin (N + 1)) (p r : ℕ) :
    (BSpline.basisPoly (cubicOpenKnots x) (x j.castSucc) (x j.succ) (p + 1) r).derivative =
      (if cubicOpenKnots x (r + p + 1) = cubicOpenKnots x r then 0 else
        C ((p + 1 : ℝ) / (cubicOpenKnots x (r + p + 1) - cubicOpenKnots x r)) *
          BSpline.basisPoly (cubicOpenKnots x) (x j.castSucc) (x j.succ) p r) -
      (if cubicOpenKnots x (r + p + 2) = cubicOpenKnots x (r + 1) then 0 else
        C ((p + 1 : ℝ) / (cubicOpenKnots x (r + p + 2) - cubicOpenKnots x (r + 1))) *
          BSpline.basisPoly (cubicOpenKnots x) (x j.castSucc) (x j.succ) p (r + 1)) := by
  let k := cubicOpenKnots x
  let tk := cubicZKnots x
  have htk := (isClampedKnotVector_cubicZKnots hx).monotone
  have hspan := cubicZKnots_span_eq x j
  have hinf : (Ioo (x j.castSucc) (x j.succ)).Infinite := Set.Ioo_infinite (hx Fin.castSucc_lt_succ)
  refine eq_of_infinite_eval_eq _ _ (hinf.mono fun t ht ↦ ?_)
  have hfree := cubicOpenKnots_knot_free hx j
  have hz_eq : ∀ q (m : ℕ) s, s ∈ Ioo (x j.castSucc) (x j.succ) →
      BSpline.zBasis tk q ((m : ℤ) - 2) s =
        (BSpline.basisPoly k (x j.castSucc) (x j.succ) q m).eval s :=
    fun q m s hs ↦ by
      rw [zBasis_cubicZKnots_eq_basis, BSpline.basis_eq_eval_basisPoly hfree q m hs]
  have hd1 : HasDerivAt (BSpline.zBasis tk (p + 1) ((r : ℤ) - 2))
      ((BSpline.basisPoly k (x j.castSucc) (x j.succ) (p + 1) r).derivative.eval t) t :=
    ((BSpline.basisPoly k (x j.castSucc) (x j.succ) (p + 1) r).hasDerivAt t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hz_eq (p + 1) r s hs)
  have ht_span : t ∈ Ioo (tk ((j.val : ℤ) + 1 - 1)) (tk ((j.val : ℤ) + 1)) := by
    simpa [tk, hspan.1, hspan.2] using ht
  have hd2 := BSpline.hasDerivAt_zBasis_succ htk p ((r : ℤ) - 2) ht_span
  have hval := hd1.unique hd2
  change (BSpline.basisPoly k (x j.castSucc) (x j.succ) (p + 1) r).derivative.eval t = _
  rw [hval, BSpline.zBasisDeriv_apply, eval_sub]
  have hk1 : tk ((r : ℤ) - 2 + (p : ℤ)) = k (r + p + 1) := by
    rw [show (r : ℤ) - 2 + (p : ℤ) = ((r + p + 1 : ℕ) : ℤ) - 3 by omega]
    exact cubicZKnots_eq_cubicOpenKnots x (r + p + 1)
  have hk0 : tk ((r : ℤ) - 2 - 1) = k r := by
    rw [show (r : ℤ) - 2 - 1 = (r : ℤ) - 3 by omega]
    exact cubicZKnots_eq_cubicOpenKnots x r
  have hk2 : tk ((r : ℤ) - 2 + (p : ℤ) + 1) = k (r + p + 2) := by
    rw [show (r : ℤ) - 2 + (p : ℤ) + 1 = ((r + p + 2 : ℕ) : ℤ) - 3 by omega]
    exact cubicZKnots_eq_cubicOpenKnots x (r + p + 2)
  have hk1' : tk ((r : ℤ) - 2) = k (r + 1) := by
    rw [show (r : ℤ) - 2 = ((r + 1 : ℕ) : ℤ) - 3 by omega]
    exact cubicZKnots_eq_cubicOpenKnots x (r + 1)
  have hidx : (r : ℤ) - 2 + 1 = ((r + 1 : ℕ) : ℤ) - 2 := by omega
  change (p + 1 : ℝ) / (tk ((r : ℤ) - 2 + (p : ℤ)) - tk ((r : ℤ) - 2 - 1)) *
      BSpline.zBasis tk p ((r : ℤ) - 2) t -
    (p + 1 : ℝ) / (tk ((r : ℤ) - 2 + (p : ℤ) + 1) - tk ((r : ℤ) - 2)) *
      BSpline.zBasis tk p ((r : ℤ) - 2 + 1) t = _
  rw [hk1, hk0, hk2, hk1', hidx, hz_eq p r t ht, hz_eq p (r + 1) t ht]
  congr 1
  · by_cases heq : k (r + p + 1) = k r
    · rw [ite_eq_left heq, eval_zero, heq, sub_self, div_zero, zero_mul]
    · rw [ite_eq_right heq, eval_mul, eval_C]
  · by_cases heq : k (r + p + 2) = k (r + 1)
    · rw [ite_eq_left heq, eval_zero, heq, sub_self, div_zero, zero_mul]
    · rw [ite_eq_right heq, eval_mul, eval_C]

private lemma basisPoly_eval_knot_eq_of_ge {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (j : Fin N) (q r : ℕ) (hq : 1 ≤ q) :
    (BSpline.basisPoly (cubicOpenKnots x) (x j.castSucc.castSucc) (x j.succ.castSucc) q r).eval
        (x j.succ.castSucc) =
      (BSpline.basisPoly (cubicOpenKnots x) (x j.succ.castSucc) (x j.succ.succ) q r).eval
        (x j.succ.castSucc) := by
  let k := cubicOpenKnots x
  let b := x j.succ.castSucc
  have hltL : x j.castSucc.castSucc < b :=
    hx (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)
  have hltR : b < x j.succ.succ := hx Fin.castSucc_lt_succ
  have hk3 : k (j.val + 3) = x j.castSucc.castSucc := by
    rw [show j.val + 3 = 3 + j.castSucc.castSucc.val by simp; omega]
    exact cubicOpenKnots_three_add x j.castSucc.castSucc
  have hk4 : k (j.val + 4) = b := by
    rw [show j.val + 4 = 3 + j.succ.castSucc.val by simp; omega]
    exact cubicOpenKnots_three_add x j.succ.castSucc
  have hk5 : k (j.val + 5) = x j.succ.succ := by
    rw [show j.val + 5 = 3 + j.succ.succ.val by simp; omega]
    exact cubicOpenKnots_three_add x j.succ.succ
  have hmono := monotone_cubicOpenKnots hx
  induction q generalizing r with
  | zero => omega
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · have hL_zero : ∀ m, (BSpline.basisPoly k (x j.castSucc.castSucc) b 0 m).eval b =
          if m = j.val + 3 then 1 else 0 := fun m ↦ by
        rw [BSpline.basisPoly_zero]
        by_cases hm : m = j.val + 3
        · rw [hm, ite_eq_left rfl, ite_eq_left ⟨hk3.le, hk4.ge⟩, eval_one]
        · rw [ite_eq_right hm, ite_eq_right, eval_zero]
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hm with hlt | hgt
          · have : k (m + 1) ≤ k (j.val + 3) := hmono (by omega)
            linarith
          · have : k (j.val + 4) ≤ k m := hmono (by omega)
            linarith
      have hR_zero : ∀ m, (BSpline.basisPoly k b (x j.succ.succ) 0 m).eval b =
          if m = j.val + 4 then 1 else 0 := fun m ↦ by
        rw [BSpline.basisPoly_zero]
        by_cases hm : m = j.val + 4
        · rw [hm, ite_eq_left rfl, ite_eq_left ⟨hk4.le, hk5.ge⟩, eval_one]
        · rw [ite_eq_right hm, ite_eq_right, eval_zero]
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hm with hlt | hgt
          · have : k (m + 1) ≤ k (j.val + 4) := hmono (by omega)
            linarith
          · have : k (j.val + 5) ≤ k m := hmono (by omega)
            linarith
      have hL1' : eval b (if k (r + 1) = k r then (0 : ℝ[X]) else
          C (1 / (k (r + 1) - k r)) * (X - C (k r)) *
            BSpline.basisPoly k (x j.castSucc.castSucc) b 0 r) =
          if r = j.val + 3 then 1 else 0 := by
        by_cases heq : k (r + 1) = k r
        · rw [ite_eq_left heq, eval_zero]
          by_cases hr : r = j.val + 3
          · exfalso; rw [hr, hk3, hk4] at heq; exact hltL.ne' heq
          · rw [ite_eq_right hr]
        · rw [ite_eq_right heq]
          by_cases hr : r = j.val + 3
          · rw [ite_eq_left hr, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C,
              hL_zero r, ite_eq_left hr, hr, hk3, hk4]
            field_simp [sub_ne_zero.mpr hltL.ne']
          · rw [ite_eq_right hr, eval_mul, hL_zero r, ite_eq_right hr, mul_zero]
      have hL2' : eval b (if k (r + 2) = k (r + 1) then (0 : ℝ[X]) else
          C (1 / (k (r + 2) - k (r + 1))) * (C (k (r + 2)) - X) *
            BSpline.basisPoly k (x j.castSucc.castSucc) b 0 (r + 1)) = 0 := by
        split_ifs with heq
        · simp
        · by_cases hr : r + 1 = j.val + 3
          · have hkr2 : k (r + 2) = b := by rw [show r + 2 = j.val + 4 by omega]; exact hk4
            rw [eval_mul, eval_mul, eval_sub, eval_C, eval_X, hkr2, eval_C, sub_self, mul_zero,
              zero_mul]
          · rw [eval_mul, hL_zero (r + 1), ite_eq_right hr, mul_zero]
      have hR1' : eval b (if k (r + 1) = k r then (0 : ℝ[X]) else
          C (1 / (k (r + 1) - k r)) * (X - C (k r)) *
            BSpline.basisPoly k b (x j.succ.succ) 0 r) = 0 := by
        split_ifs with heq
        · simp
        · by_cases hr : r = j.val + 4
          · rw [eval_mul, eval_mul, eval_sub, eval_X, eval_C, hr, hk4, eval_C, sub_self,
              mul_zero, zero_mul]
          · rw [eval_mul, hR_zero r, ite_eq_right hr, mul_zero]
      have hR2' : eval b (if k (r + 2) = k (r + 1) then (0 : ℝ[X]) else
          C (1 / (k (r + 2) - k (r + 1))) * (C (k (r + 2)) - X) *
            BSpline.basisPoly k b (x j.succ.succ) 0 (r + 1)) =
          if r = j.val + 3 then 1 else 0 := by
        by_cases heq : k (r + 2) = k (r + 1)
        · rw [ite_eq_left heq, eval_zero]
          by_cases hr : r = j.val + 3
          · exfalso; rw [hr, show j.val + 3 + 2 = j.val + 5 by omega,
              show j.val + 3 + 1 = j.val + 4 by omega, hk4, hk5] at heq
            exact hltR.ne' heq
          · rw [ite_eq_right hr]
        · rw [ite_eq_right heq]
          by_cases hr : r = j.val + 3
          · have hr1 : r + 1 = j.val + 4 := by omega
            have hr2 : r + 2 = j.val + 5 := by omega
            rw [ite_eq_left hr, eval_mul, eval_mul, eval_C, eval_sub, eval_C, eval_X,
              hR_zero (r + 1), hr1, hr2, ite_eq_left rfl, hk4, hk5]
            field_simp [sub_ne_zero.mpr hltR.ne']
          · rw [ite_eq_right hr, eval_mul, hR_zero (r + 1),
              ite_eq_right (by omega : r + 1 ≠ j.val + 4), mul_zero]
      rw [BSpline.basisPoly_succ, BSpline.basisPoly_succ, eval_add, eval_add]
      change eval b (if k (r + 1) = k r then 0 else C (1 / (k (r + 1) - k r)) * (X - C (k r)) *
            BSpline.basisPoly k (x j.castSucc.castSucc) b 0 r) +
          eval b (if k (r + 2) = k (r + 1) then 0 else
            C (1 / (k (r + 2) - k (r + 1))) * (C (k (r + 2)) - X) *
              BSpline.basisPoly k (x j.castSucc.castSucc) b 0 (r + 1)) =
          eval b (if k (r + 1) = k r then 0 else C (1 / (k (r + 1) - k r)) * (X - C (k r)) *
            BSpline.basisPoly k b (x j.succ.succ) 0 r) +
          eval b (if k (r + 2) = k (r + 1) then 0 else
            C (1 / (k (r + 2) - k (r + 1))) * (C (k (r + 2)) - X) *
              BSpline.basisPoly k b (x j.succ.succ) 0 (r + 1))
      rw [hL1', hL2', hR1', hR2', add_zero, zero_add]
    · rw [BSpline.basisPoly_succ, BSpline.basisPoly_succ, eval_add, eval_add]
      congr 1
      · split_ifs
        · rfl
        · simp only [eval_mul, ih r hq_pos]
      · split_ifs
        · rfl
        · simp only [eval_mul, ih (r + 1) hq_pos]

private lemma basisPoly_derivative_eval_knot_eq {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (j : Fin N) (r : ℕ) :
    ((BSpline.basisPoly (cubicOpenKnots x) (x j.castSucc.castSucc) (x j.succ.castSucc) 3
        r).derivative).eval (x j.succ.castSucc) =
      ((BSpline.basisPoly (cubicOpenKnots x) (x j.succ.castSucc) (x j.succ.succ) 3
        r).derivative).eval (x j.succ.castSucc) ∧
    ((BSpline.basisPoly (cubicOpenKnots x) (x j.castSucc.castSucc) (x j.succ.castSucc) 3
        r).derivative.derivative).eval (x j.succ.castSucc) =
      ((BSpline.basisPoly (cubicOpenKnots x) (x j.succ.castSucc) (x j.succ.succ) 3
        r).derivative.derivative).eval (x j.succ.castSucc) := by
  have h1 := basisPoly_derivative_eq_diff hx j.castSucc 2 r
  have h2 := basisPoly_derivative_eq_diff hx j.succ 2 r
  have h1' := basisPoly_derivative_eq_diff hx j.castSucc 1 r
  have h1'' := basisPoly_derivative_eq_diff hx j.castSucc 1 (r + 1)
  have h2' := basisPoly_derivative_eq_diff hx j.succ 1 r
  have h2'' := basisPoly_derivative_eq_diff hx j.succ 1 (r + 1)
  simp only [Fin.succ_castSucc] at h1 h1' h1''
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; simp only [eval_sub]
    congr 1
    · split_ifs
      · rfl
      · simp only [eval_mul, basisPoly_eval_knot_eq_of_ge hx j 2 r (by omega)]
    · split_ifs
      · rfl
      · simp only [eval_mul, basisPoly_eval_knot_eq_of_ge hx j 2 (r + 1) (by omega)]
  · rw [h1, h2, derivative_sub, derivative_sub]
    have hd_ite : ∀ (c : Prop) [Decidable c] (s : ℝ) (p : Polynomial ℝ),
        (if c then (0 : Polynomial ℝ) else C s * p).derivative =
          if c then 0 else C s * p.derivative := fun c _ s p ↦ by
      split_ifs <;> simp
    rw [hd_ite, hd_ite, hd_ite, hd_ite, h1', h1'', h2', h2'']
    simp only [eval_sub]
    congr 1
    · by_cases h0 : cubicOpenKnots x (r + 2 + 1) = cubicOpenKnots x r
      · rw [ite_eq_left h0, eval_zero, ite_eq_left h0, eval_zero]
      · rw [ite_eq_right h0, ite_eq_right h0, eval_mul, eval_mul, eval_C]
        congr 1
        rw [eval_sub, eval_sub]
        have he1 := basisPoly_eval_knot_eq_of_ge hx j 1 r le_rfl
        have he2 := basisPoly_eval_knot_eq_of_ge hx j 1 (r + 1) le_rfl
        congr 1
        · split_ifs
          · rfl
          · simp only [eval_mul, eval_C, he1]
        · split_ifs
          · rfl
          · simp only [eval_mul, eval_C, he2]
    · by_cases h0 : cubicOpenKnots x (r + 2 + 2) = cubicOpenKnots x (r + 1)
      · rw [ite_eq_left h0, eval_zero, ite_eq_left h0, eval_zero]
      · rw [ite_eq_right h0, ite_eq_right h0, eval_mul, eval_mul, eval_C]
        congr 1
        rw [eval_sub, eval_sub]
        have he1 := basisPoly_eval_knot_eq_of_ge hx j 1 (r + 1) le_rfl
        have he2 := basisPoly_eval_knot_eq_of_ge hx j 1 (r + 2) le_rfl
        congr 1
        · split_ifs
          · rfl
          · simp only [eval_mul, eval_C, he1]
        · split_ifs
          · rfl
          · simp only [eval_mul, eval_C, he2]

private lemma clampedBasis_cubicOpenKnots_eq_basisPoly_left {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (i : Fin (N + 4)) (j : Fin (N + 1)) :
    BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val (x j.castSucc) =
      (BSpline.basisPoly (cubicOpenKnots x) (x j.castSucc) (x j.succ) 3 i.val).eval
        (x j.castSucc) := by
  let k := cubicOpenKnots x
  let P := BSpline.basisPoly k (x j.castSucc) (x j.succ) 3 i.val
  have hlt_j : x j.castSucc < x j.succ := hx Fin.castSucc_lt_succ
  have hlim : Filter.Tendsto (BSpline.clampedBasis k 3 (N + 3) i.val)
      (nhdsWithin (x j.castSucc) (Ioi (x j.castSucc))) (nhds (P.eval (x j.castSucc))) := by
    have hc : Continuous (fun s ↦ P.eval s) := by
      simpa [Polynomial.aeval_def] using
        (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (n := 0) P).continuous
    refine hc.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt_j)] with s hs1 hs2
    have hs_lt : s < k (N + 4) := by
      dsimp [k]; rw [cubicOpenKnots_of_ge x le_rfl]
      exact hs2.trans_le (hx.monotone (Fin.le_last _))
    rw [BSpline.clampedBasis_eq_basis_of_lt k 3 (N + 3) i.val hs_lt,
      BSpline.basis_eq_eval_basisPoly (cubicOpenKnots_knot_free hx j) 3 i.val ⟨hs1, hs2⟩]
  have hrc : Filter.Tendsto (BSpline.clampedBasis k 3 (N + 3) i.val)
      (nhdsWithin (x j.castSucc) (Ioi (x j.castSucc)))
      (nhds (BSpline.clampedBasis k 3 (N + 3) i.val (x j.castSucc))) := by
    have h_eq : BSpline.clampedBasis k 3 (N + 3) i.val =ᶠ[nhdsWithin (x j.castSucc)
        (Ioi (x j.castSucc))] fun s ↦ BSpline.zBasis (cubicZKnots x) 3 ((i.val : ℤ) - 2) s := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hlt_j.trans_le
        (hx.monotone (Fin.le_last _))))] with s hs
      rw [clampedBasis_cubicOpenKnots_eq_extend hx i s, ite_eq_right hs.ne]
    have h_at : BSpline.clampedBasis k 3 (N + 3) i.val (x j.castSucc) =
        BSpline.zBasis (cubicZKnots x) 3 ((i.val : ℤ) - 2) (x j.castSucc) := by
      rw [clampedBasis_cubicOpenKnots_eq_extend hx i (x j.castSucc),
        ite_eq_right (hlt_j.trans_le (hx.monotone (Fin.le_last _))).ne]
    rw [h_at]
    exact ((BSpline.continuousWithinAt_Ici_zBasis (cubicZKnots x) 3 ((i.val : ℤ) - 2)
      (x j.castSucc)).mono Set.Ioi_subset_Ici_self).tendsto.congr' (Filter.EventuallyEq.symm h_eq)
  exact tendsto_nhds_unique hrc hlim

private lemma clampedBasis_cubicOpenKnots_eq_basisPoly {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (i : Fin (N + 4)) (j : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Icc (x j.castSucc) (x j.succ)) :
    BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val t =
      (BSpline.basisPoly (cubicOpenKnots x) (x j.castSucc) (x j.succ) 3 i.val).eval t := by
  let k := cubicOpenKnots x
  let P := BSpline.basisPoly k (x j.castSucc) (x j.succ) 3 i.val
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · exact clampedBasis_cubicOpenKnots_eq_basisPoly_left hx i j
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rcases eq_or_lt_of_le (Fin.le_last j.succ) with hj_last | hj_lt
      · have hxs : x j.succ = x (Fin.last (N + 1)) := congrArg x hj_last
        have hk3_lt : k 3 < k (N + 3 + 1) := by
          dsimp [k]; rw [cubicOpenKnots_of_le_three x (by omega), cubicOpenKnots_of_ge x le_rfl]
          exact hx (Fin.lt_def.mpr (by simp))
        have h_lim : Filter.Tendsto (BSpline.clampedBasis k 3 (N + 3) i.val)
            (nhdsWithin (x j.succ) (Iio (x j.succ))) (nhds (P.eval (x j.succ))) := by
          have hc : Continuous (fun s ↦ P.eval s) := by
            simpa [Polynomial.aeval_def] using
              (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (n := 0) P).continuous
          refine hc.continuousWithinAt.tendsto.congr' ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            (Ioi_mem_nhds (hx Fin.castSucc_lt_succ))] with s hs1 hs2
          have hs_lt : s < k (N + 4) := by
            dsimp [k]; rw [cubicOpenKnots_of_ge x le_rfl, ← hxs]; exact hs1
          rw [BSpline.clampedBasis_eq_basis_of_lt k 3 (N + 3) i.val hs_lt,
            BSpline.basis_eq_eval_basisPoly (cubicOpenKnots_knot_free hx j) 3 i.val ⟨hs2, hs1⟩]
        have htk := isClampedKnotVector_cubicZKnots hx
        have h_lim2 : Filter.Tendsto (BSpline.clampedBasis k 3 (N + 3) i.val)
            (nhdsWithin (x j.succ) (Iio (x j.succ)))
            (nhds (BSpline.clampedBasis k 3 (N + 3) i.val (x j.succ))) := by
          have hkN : k (N + 3 + 1) = x (Fin.last (N + 1)) := cubicOpenKnots_of_ge x le_rfl
          rw [hxs, ← hkN, BSpline.clampedBasis_right hk3_lt, hkN]
          refine Filter.Tendsto.congr' (f₁ := fun s ↦ BSpline.zBasis (cubicZKnots x) 3
              ((i.val : ℤ) - 2) s) ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with s hs
            rw [clampedBasis_cubicOpenKnots_eq_extend hx i s, ite_eq_right (LT.lt.ne hs)]
          · split_ifs with hi
            · have hidx : (i.val : ℤ) - 2 = ((N + 4 : ℕ) : ℤ) - (3 : ℕ) := by omega
              rw [hidx]; exact BSpline.tendsto_zBasis_clamped_right_endpoint htk
            · simpa using BSpline.tendsto_zBasis_clamped_right_endpoint_eq_zero_of_ne htk
                (j := (i.val : ℤ) - 2) (by omega)
        exact tendsto_nhds_unique h_lim2 h_lim
      · have hjN : j.val < N := by
          have hlt := Fin.lt_def.mp hj_lt
          rw [Fin.val_succ, Fin.val_last] at hlt
          omega
        let m : Fin N := ⟨j.val, hjN⟩
        have hm1 : m.castSucc = j := Fin.ext rfl
        have hm2 : m.succ.castSucc = j.succ := Fin.ext (by simp [m])
        have hmatch := basisPoly_eval_knot_eq_of_ge hx m 3 i.val (by omega)
        rw [hm1, hm2] at hmatch
        change BSpline.clampedBasis k 3 (N + 3) i.val (x j.succ) = P.eval (x j.succ)
        dsimp only [P]
        rw [hmatch]
        exact clampedBasis_cubicOpenKnots_eq_basisPoly_left hx i m.succ
    · have hs_lt : t < k (N + 4) := by
        dsimp [k]; rw [cubicOpenKnots_of_ge x le_rfl]
        exact ht_lt.trans_le (hx.monotone (Fin.le_last _))
      rw [BSpline.clampedBasis_eq_basis_of_lt k 3 (N + 3) i.val hs_lt,
        BSpline.basis_eq_eval_basisPoly (cubicOpenKnots_knot_free hx j) 3 i.val ⟨ht_gt, ht_lt⟩]

private lemma exists_mem_cell_of_mem_Icc {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : Monotone x)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last (N + 1)))) :
    ∃ j : Fin (N + 1), t ∈ Icc (x j.castSucc) (x j.succ) := by
  induction N with
  | zero => exact ⟨0, ht⟩
  | succ N ih =>
    let jL : Fin (N + 2) := Fin.last (N + 1)
    rcases le_or_gt t (x jL.castSucc) with hle | hgt
    · obtain ⟨k, hk⟩ := ih (hx.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h)
        ⟨show (x ∘ Fin.castSucc) 0 ≤ t from ht.1, hle⟩
      exact ⟨k.castSucc, hk⟩
    · exact ⟨jL, hgt.le, ht.2⟩

/-- Each restricted clamped cubic B-spline `BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val`
belongs to `c2CubicSplineSpace x`. -/
theorem clampedBasis_cubicOpenKnots_mem_c2CubicSplineSpace {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (i : Fin (N + 4)) :
    (fun t : Icc (x 0) (x (Fin.last (N + 1))) ↦
      BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val t.1) ∈ c2CubicSplineSpace x := by
  let k := cubicOpenKnots x
  let P : Fin (N + 1) → Polynomial ℝ := fun j ↦
    BSpline.basisPoly k (x j.castSucc) (x j.succ) 3 i.val
  let f : Fin (N + 2) → ℝ := fun m ↦ BSpline.clampedBasis k 3 (N + 3) i.val (x m)
  let d : Fin (N + 2) → ℝ := Fin.lastCases
    ((P (Fin.last N)).derivative.eval (x (Fin.last (N + 1))))
    (fun j ↦ (P j).derivative.eval (x j.castSucc))
  have hP_right_val : ∀ j : Fin (N + 1), (P j).eval (x j.succ) = f j.succ := fun j ↦
    (clampedBasis_cubicOpenKnots_eq_basisPoly hx i j ⟨(hx Fin.castSucc_lt_succ).le, le_rfl⟩).symm
  have hP_left_val : ∀ j : Fin (N + 1), (P j).eval (x j.castSucc) = f j.castSucc := fun j ↦
    (clampedBasis_cubicOpenKnots_eq_basisPoly hx i j ⟨le_rfl, (hx Fin.castSucc_lt_succ).le⟩).symm
  have hP_left_deriv : ∀ j : Fin (N + 1), (P j).derivative.eval (x j.castSucc) = d j.castSucc :=
    fun j ↦ by simp only [d, Fin.lastCases_castSucc]
  have hP_right_deriv : ∀ j : Fin (N + 1), (P j).derivative.eval (x j.succ) = d j.succ :=
    Fin.lastCases (by simp only [d, Fin.succ_last, Fin.lastCases_last]) fun j ↦ by
      rw [Fin.succ_castSucc]
      simp only [d, Fin.lastCases_castSucc]
      exact (basisPoly_derivative_eval_knot_eq hx j i.val).1
  have hcell_eq : ∀ j : Fin (N + 1), EqOn (piecewiseHermite x f d) (fun t ↦ (P j).eval t)
      (Icc (x j.castSucc) (x j.succ)) := fun j t ht ↦ by
    rw [piecewiseHermite_eq_hermiteCell_of_mem_Icc hx f d j ht, ← hP_left_val j, ← hP_right_val j,
      ← hP_left_deriv j, ← hP_right_deriv j]
    exact (eval_eq_hermiteCell_of_natDegree_le_three (hx Fin.castSucc_lt_succ).ne
      (BSpline.natDegree_basisPoly_le k (x j.castSucc) (x j.succ) 3 i.val) t).symm
  have hc2 : ContDiff ℝ 2 (piecewiseHermite x f d) := by
    refine contDiff_two_piecewiseHermite_of_deriv2_eq hx f d fun m ↦ ?_
    have hL : deriv (deriv (hermiteCell (x m.castSucc.castSucc) (x m.succ.castSucc)
        (f m.castSucc.castSucc) (f m.succ.castSucc)
        (d m.castSucc.castSucc) (d m.succ.castSucc))) (x m.succ.castSucc) =
        (P m.castSucc).derivative.derivative.eval (x m.succ.castSucc) := by
      have hpeq : (fun t ↦ (P m.castSucc).eval t) = hermiteCell (x m.castSucc.castSucc)
          (x m.succ.castSucc) (f m.castSucc.castSucc) (f m.succ.castSucc)
          (d m.castSucc.castSucc) (d m.succ.castSucc) := funext fun t ↦ by
        rw [← Fin.succ_castSucc, ← hP_left_val, ← hP_right_val, ← hP_left_deriv, ← hP_right_deriv]
        exact eval_eq_hermiteCell_of_natDegree_le_three
          (hx (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)).ne
          (BSpline.natDegree_basisPoly_le k _ _ 3 i.val) t
      rw [← hpeq]
      have h1 : deriv (fun t ↦ (P m.castSucc).eval t) = fun t ↦ (P m.castSucc).derivative.eval t :=
        funext fun t ↦ ((P m.castSucc).hasDerivAt t).deriv
      rw [h1]
      exact ((P m.castSucc).derivative.hasDerivAt (x m.succ.castSucc)).deriv
    have hR : deriv (deriv (hermiteCell (x m.succ.castSucc) (x m.succ.succ)
        (f m.succ.castSucc) (f m.succ.succ)
        (d m.succ.castSucc) (d m.succ.succ))) (x m.succ.castSucc) =
        (P m.succ).derivative.derivative.eval (x m.succ.castSucc) := by
      have hpeq : (fun t ↦ (P m.succ).eval t) = hermiteCell (x m.succ.castSucc)
          (x m.succ.succ) (f m.succ.castSucc) (f m.succ.succ)
          (d m.succ.castSucc) (d m.succ.succ) := funext fun t ↦ by
        rw [← hP_left_val, ← hP_right_val, ← hP_left_deriv, ← hP_right_deriv]
        exact eval_eq_hermiteCell_of_natDegree_le_three (hx Fin.castSucc_lt_succ).ne
          (BSpline.natDegree_basisPoly_le k _ _ 3 i.val) t
      rw [← hpeq]
      have h1 : deriv (fun t ↦ (P m.succ).eval t) = fun t ↦ (P m.succ).derivative.eval t :=
        funext fun t ↦ ((P m.succ).hasDerivAt t).deriv
      rw [h1]
      exact ((P m.succ).derivative.hasDerivAt (x m.succ.castSucc)).deriv
    rw [hL, hR]
    exact (basisPoly_derivative_eval_knot_eq hx m i.val).2
  rw [mem_c2CubicSplineSpace_iff]
  refine ⟨piecewiseHermite x f d, fun t ↦ ?_, hc2.contDiffOn, fun j ↦
    ⟨P j, BSpline.natDegree_basisPoly_le k _ _ 3 i.val, hcell_eq j⟩⟩
  obtain ⟨j, htj⟩ := exists_mem_cell_of_mem_Icc hx.monotone t.2
  rw [clampedBasis_cubicOpenKnots_eq_basisPoly hx i j htj]
  exact (hcell_eq j htj).symm

/-- Linear independence of the `N + 4` restricted clamped cubic B-splines on
`Icc (x 0) (x (Fin.last (N + 1)))`. -/
theorem linearIndependent_clampedBasis_cubicOpenKnots {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) :
    LinearIndependent ℝ (fun (i : Fin (N + 4)) (t : Icc (x 0) (x (Fin.last (N + 1)))) ↦
      BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val t.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let k := cubicOpenKnots x
  have hsimple := isSimpleOpenKnot_cubicOpenKnots hx
  let cNat : ℕ → ℝ := fun j ↦ if h : j < N + 4 then c ⟨j, h⟩ else 0
  have hsum : ∀ t ∈ Ioo (x 0) (x (Fin.last (N + 1))),
      ∑ j ∈ Finset.range (N + 8 - 3 - 1), cNat j * BSpline.basis k 3 j t = 0 := by
    intro t ht
    rw [show N + 8 - 3 - 1 = N + 4 by omega]
    have hct := congr_fun hc ⟨t, Ioo_subset_Icc_self ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hct
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ cNat j * BSpline.basis k 3 j t) (N + 4)]
    simpa [cNat, clampedBasis_eq_basis_of_lt_last ht.2 3] using hct
  have hzero := BSpline.eq_zero_of_sum_basis_eq_zero_on_Ioo hsimple hsum
  intro i
  have hi := hzero i.val (by omega)
  simpa [cNat, i.isLt] using hi

/-- **Clamped Cubic B-Spline Coordinate Isomorphism**: the synthesis map
`(c_0, ..., c_{N+3}) ↦ ∑ i, c i • B_{i,3}|_{[x_0, x_{N+1}]}` is a linear isomorphism from
`Fin (N + 4) → ℝ` onto `c2CubicSplineSpace x`. -/
@[expose]
def clampedBSplineEquiv {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    (Fin (N + 4) → ℝ) ≃ₗ[ℝ] c2CubicSplineSpace x := by
  let b : Fin (N + 4) → c2CubicSplineSpace x := fun i ↦
    ⟨fun t ↦ BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val t.1,
      clampedBasis_cubicOpenKnots_mem_c2CubicSplineSpace hx i⟩
  let φ : (Fin (N + 4) → ℝ) →ₗ[ℝ] c2CubicSplineSpace x :=
    { toFun := fun c ↦ ∑ i : Fin (N + 4), c i • b i
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hli : LinearIndependent ℝ b := by
    have hli0 := linearIndependent_clampedBasis_cubicOpenKnots hx
    rw [Fintype.linearIndependent_iff] at hli0 ⊢
    intro c hc
    refine hli0 c ?_
    ext t
    have ht := congrArg (fun z ↦ z.1 t) hc
    have hsum : (∑ i : Fin (N + 4), c i • b i).1 t =
        ∑ i : Fin (N + 4), c i * (b i).1 t := by
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum] at ht
    simpa only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero] using ht
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    exact funext ((Fintype.linearIndependent_iff.mp hli) c hc)
  let _ : Module.Finite ℝ (c2CubicSplineSpace x) := finite_c2CubicSplineSpace hx
  have hfin : Module.finrank ℝ (Fin (N + 4) → ℝ) = Module.finrank ℝ (c2CubicSplineSpace x) := by
    rw [Module.finrank_fin_fun, finrank_c2CubicSplineSpace hx]
  exact LinearEquiv.ofBijective φ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

@[simp] theorem clampedBSplineEquiv_apply {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (c : Fin (N + 4) → ℝ) (t : Icc (x 0) (x (Fin.last (N + 1)))) :
    (clampedBSplineEquiv hx c).1 t =
      ∑ i : Fin (N + 4),
        c i * BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val t.1 := by
  change (∑ i : Fin (N + 4),
    c i • (⟨fun u ↦ BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val u.1,
      clampedBasis_cubicOpenKnots_mem_c2CubicSplineSpace hx i⟩ :
      c2CubicSplineSpace x)).1 t = _
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]

@[simp] theorem clampedBSplineEquiv_symm_apply {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (s : c2CubicSplineSpace x) (t : Icc (x 0) (x (Fin.last (N + 1)))) :
    ∑ i : Fin (N + 4), (clampedBSplineEquiv hx).symm s i *
        BSpline.clampedBasis (cubicOpenKnots x) 3 (N + 3) i.val t.1 = s.1 t := by
  rw [← clampedBSplineEquiv_apply hx, LinearEquiv.apply_symm_apply]

end PaperLib.CubicSpline
