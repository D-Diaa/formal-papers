module

public import PaperLib.Dynamics.Surface.NovikovSection.PlanarLeafType
import Mathlib.Tactic.Push

/-!
# Coxeter's `{4,6 | 4}` Skew Polyhedron (`μ`-Cube) and the Levitt–Yoccoz Gasket

Piecewise-linear defining potential, torus level surface, horizontal cylinder leaves,
Levitt–Yoccoz ternary gasket recursion, arithmetic odd-parity invariants, and the
De Leo–Dynnikov classification of stability-zone souls for Coxeter's `{4,6 | 4}` regular skew
apeirohedron (`μ`-cube):

1. **Median of three and the `1`-periodic tent function**: `midThree` with symmetry, order
   equivariance, and continuity; `tentFunc` (`g(t) = |2{t} - 1|`) with `ℤ`-periodicity,
   half-period reflection `g(t + 1/2) = 1 - g(t)`, local affine formulas, and continuity on `ℝ`.
2. **Coxeter's `μ`-cube potential and torus surface**: `halfPeriodVec`, `allOnesInt`,
   `muCubePotential`, `muCubePotentialTorus`, and `muCubeSurface ⊆ 𝕋³`; path-connectedness of
   `periodicLift muCubeSurface` and `muCubeSurface`, `topologicalRank muCubeSurface = 3`,
   generic absence of height local extrema (`H 0 * H 1 * H 2 ≠ 0`), and sharpness at `H = e₂`
   via the horizontal face center `(0, 1/2, 1/4)`.
3. **Horizontal square cylinder leaves (standard Lean axioms only)**: `muCubeHorizontalSquare` as a
   `liftedLeaf` and `IsEssentialCylinderLeaf` of electron-like `topologicalLeafType = 1`, its
   half-period translate of hole-like `topologicalLeafType = -1`, and
   `¬ IsStabilityZoneSoul muCubeSurface 0`.
4. **Levitt–Yoccoz gasket recursion and odd coordinate sum (standard Lean axioms only)**:
   `coordSum`, `lyChild0`, `lyChild1`, `lyChild2`, `lySeed`, `IsLYReachable`, `lySoul`, and
   `IsMuCubeSoul`, with negation invariance, mod-`2` and mod-`4` invariants, unimodularity, and
   odd coordinate sum for stability-zone souls of `muCubeSurface`.

## Main definitions

- `PaperLib.Dynamics.midThree`, `PaperLib.Dynamics.tentFunc`, `PaperLib.Dynamics.halfPeriodVec`,
  `PaperLib.Dynamics.allOnesInt`, `PaperLib.Dynamics.muCubePotential`,
  `PaperLib.Dynamics.muCubePotentialTorus`, `PaperLib.Dynamics.muCubeSurface`,
  `PaperLib.Dynamics.muCubeHorizontalSquare`
- `PaperLib.Dynamics.coordSum`, `PaperLib.Dynamics.lyChild0`, `PaperLib.Dynamics.lyChild1`,
  `PaperLib.Dynamics.lyChild2`, `PaperLib.Dynamics.lySeed`, `PaperLib.Dynamics.IsLYReachable`,
  `PaperLib.Dynamics.lySoul`, `PaperLib.Dynamics.IsMuCubeSoul`

## Main results

- `PaperLib.Dynamics.midThree_order_reversing`, `PaperLib.Dynamics.midThree_one_sub`,
  `PaperLib.Dynamics.midThree_neg`, `PaperLib.Dynamics.continuous_midThree`,
  `PaperLib.Dynamics.Continuous.midThree`
- `PaperLib.Dynamics.tentFunc_periodic_one`, `PaperLib.Dynamics.tentFunc_add_int`,
  `PaperLib.Dynamics.tentFunc_add_half`, `PaperLib.Dynamics.tentFunc_nonneg`,
  `PaperLib.Dynamics.tentFunc_le_one`, `PaperLib.Dynamics.continuous_tentFunc`
- `PaperLib.Dynamics.two_smul_halfPeriodVec`,
  `PaperLib.Dynamics.isPathConnected_periodicLift_muCubeSurface`,
  `PaperLib.Dynamics.isPathConnected_muCubeSurface`,
  `PaperLib.Dynamics.topologicalRank_muCubeSurface`,
  `PaperLib.Dynamics.not_isLocalExtrema_muCubeSurface_of_mul_ne_zero`,
  `PaperLib.Dynamics.isLocalMaxOn_muCubeSurface_faceCenter`,
  `PaperLib.Dynamics.not_hasNoHeightLocalExtrema_periodicLift_muCubeSurface`
- `PaperLib.Dynamics.isJordanCurve_muCubeHorizontalSquare`,
  `PaperLib.Dynamics.liftedLeaf_muCubeHorizontalSquare`,
  `PaperLib.Dynamics.isEssentialCylinderLeaf_muCubeHorizontalSquare`,
  `PaperLib.Dynamics.planarLeafDisc_muCubeHorizontalSquare`,
  `PaperLib.Dynamics.topologicalLeafType_muCubeHorizontalSquare`,
  `PaperLib.Dynamics.muCubeHorizontalSquare_translate_halfPeriodVec`,
  `PaperLib.Dynamics.not_isStabilityZoneSoul_muCubeSurface_zero`
- `PaperLib.Dynamics.IsLYReachable.neg`, `PaperLib.Dynamics.IsMuCubeSoul.neg`
-/

public section

namespace PaperLib.Dynamics

open Filter Set
open scoped Topology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "𝕋³" => UnitAddTorus (Fin 3)

/-! ### Section 1: Median of Three and Continuous `1`-Periodic Tent Function -/

section MidThreeAndTent

/-- Median (middle value) `max (min a b) (min (max a b) c)` of three real numbers `a, b, c`. -/
def midThree (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)

lemma midThree_def (a b c : ℝ) : midThree a b c = max (min a b) (min (max a b) c) := by rfl

/-- When `a ≤ b` and `b ≤ c`, `midThree a b c = b`. -/
theorem midThree_eq_of_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : midThree a b c = b := by
  rw [midThree_def, min_eq_left hab, max_eq_right hab, min_eq_left hbc, max_eq_right hab]

/-- Swapping the first two arguments preserves `midThree`. -/
theorem midThree_comm_left (a b c : ℝ) : midThree a b c = midThree b a c := by
  rw [midThree_def, midThree_def, min_comm a b, max_comm a b]

/-- Swapping the last two arguments preserves `midThree`. -/
theorem midThree_comm_right (a b c : ℝ) : midThree a b c = midThree a c b := by
  rw [midThree_def, midThree_def, min_max_distrib_right, min_max_distrib_right,
    min_comm b c, max_left_comm]

/-- Cyclic permutation of arguments preserves `midThree`. -/
theorem midThree_rotate (a b c : ℝ) : midThree a b c = midThree b c a := by
  rw [midThree_comm_left, midThree_comm_right]

@[simp] lemma midThree_self_right (a b : ℝ) : midThree a b b = b := by
  rcases le_total a b with hab | hba
  · exact midThree_eq_of_le hab le_rfl
  · rw [midThree_rotate]; exact midThree_eq_of_le le_rfl hba

@[simp] lemma midThree_self_left (a b : ℝ) : midThree a a b = a := by
  rw [midThree_rotate, midThree_rotate, midThree_self_right]

@[simp] lemma midThree_self_outer (a b : ℝ) : midThree a b a = a := by
  rw [midThree_comm_right, midThree_self_left]

/-- Every monotone map on `ℝ` commutes with `midThree`. -/
theorem midThree_monotone {f : ℝ → ℝ} (hf : Monotone f) (a b c : ℝ) :
    midThree (f a) (f b) (f c) = f (midThree a b c) := by
  rw [midThree_def, midThree_def, hf.map_max, hf.map_min, hf.map_min, hf.map_max]

/-- Every antitone (order-reversing) map on `ℝ` commutes with `midThree`. -/
theorem midThree_order_reversing {f : ℝ → ℝ} (hf : Antitone f) (a b c : ℝ) :
    midThree (f a) (f b) (f c) = f (midThree a b c) := by
  rw [midThree_def, midThree_def, hf.map_max, hf.map_min, hf.map_min, hf.map_max,
    max_min_distrib_left, max_eq_right (min_le_max : min (f a) (f b) ≤ max (f a) (f b))]

/-- The reflection `u ↦ 1 - u` reverses order and hence commutes with `midThree`. -/
@[simp] theorem midThree_one_sub (a b c : ℝ) :
    midThree (1 - a) (1 - b) (1 - c) = 1 - midThree a b c :=
  midThree_order_reversing (fun _ _ h ↦ sub_le_sub_left h 1) a b c

/-- Negation reverses order and hence commutes with `midThree`. -/
@[simp] theorem midThree_neg (a b c : ℝ) :
    midThree (-a) (-b) (-c) = -midThree a b c :=
  midThree_order_reversing (fun _ _ h ↦ neg_le_neg h) a b c

/-- `midThree` is continuous as a function on `ℝ × ℝ × ℝ`. -/
theorem continuous_midThree : Continuous fun p : ℝ × ℝ × ℝ ↦ midThree p.1 p.2.1 p.2.2 :=
  (continuous_fst.min continuous_snd.fst).max
    ((continuous_fst.max continuous_snd.fst).min continuous_snd.snd)

/-- Composition of `midThree` with three continuous real-valued functions is continuous. -/
@[fun_prop] theorem Continuous.midThree {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x ↦ midThree (f x) (g x) (h x) :=
  (hf.min hg).max ((hf.max hg).min hh)

/-- The `1`-periodic continuous tent function `g(t) = |2 * Int.fract t - 1|` on `ℝ`. -/
noncomputable def tentFunc (t : ℝ) : ℝ := |2 * Int.fract t - 1|

lemma tentFunc_def (t : ℝ) : tentFunc t = |2 * Int.fract t - 1| := by rfl

lemma tentFunc_eq_of_mem_Ico {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    tentFunc t = |2 * t - 1| := by
  rw [tentFunc_def, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]

/-- `tentFunc` is periodic with period `1`. -/
theorem tentFunc_periodic_one : Function.Periodic tentFunc 1 := fun t ↦ by
  rw [tentFunc_def, tentFunc_def, Int.fract_add_one]

/-- Adding any integer leaves `tentFunc` invariant. -/
@[simp] theorem tentFunc_add_int (t : ℝ) (n : ℤ) : tentFunc (t + n) = tentFunc t := by
  rw [tentFunc_def, tentFunc_def, Int.fract_add_intCast]

@[simp] theorem tentFunc_sub_int (t : ℝ) (n : ℤ) : tentFunc (t - n) = tentFunc t := by
  simpa [sub_eq_add_neg] using tentFunc_add_int t (-n)

/-- Shifting by `1 / 2` reflects `tentFunc`: `tentFunc (t + 1 / 2) = 1 - tentFunc t`. -/
theorem tentFunc_add_half (t : ℝ) : tentFunc (t + 1 / 2) = 1 - tentFunc t := by
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  have ht_decomp : t = (⌊t⌋ : ℝ) + Int.fract t := by rw [Int.fract]; ring
  rw [tentFunc_def, tentFunc_def]
  by_cases hhalf : Int.fract t < 1 / 2
  · have hfr : Int.fract (t + 1 / 2) = Int.fract t + 1 / 2 := by
      rw [show t + 1 / 2 = (Int.fract t + 1 / 2) + (⌊t⌋ : ℝ) by linarith [ht_decomp],
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hfr, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · push Not at hhalf
    have hfr : Int.fract (t + 1 / 2) = Int.fract t - 1 / 2 := by
      rw [show t + 1 / 2 = (Int.fract t - 1 / 2) + ((⌊t⌋ + 1 : ℤ) : ℝ) by
          push_cast; linarith [ht_decomp],
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hfr, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring

/-- `tentFunc` is everywhere nonnegative. -/
theorem tentFunc_nonneg (t : ℝ) : 0 ≤ tentFunc t := abs_nonneg _

/-- `tentFunc` is everywhere bounded above by `1`. -/
theorem tentFunc_le_one (t : ℝ) : tentFunc t ≤ 1 := by
  rw [tentFunc_def, abs_le]
  exact ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩

@[simp] lemma tentFunc_zero : tentFunc 0 = 1 := by
  rw [tentFunc_eq_of_mem_Ico le_rfl zero_lt_one]; norm_num

lemma tentFunc_half : tentFunc (1 / 2) = 0 := by
  rw [tentFunc_eq_of_mem_Ico (by norm_num) (by norm_num)]; norm_num

lemma tentFunc_quarter : tentFunc (1 / 4) = 1 / 2 := by
  rw [tentFunc_eq_of_mem_Ico (by norm_num) (by norm_num)]; norm_num

lemma tentFunc_three_quarters : tentFunc (3 / 4) = 1 / 2 := by
  rw [tentFunc_eq_of_mem_Ico (by norm_num) (by norm_num)]; norm_num

/-- On `[-1 / 2, 1 / 2]`, `tentFunc u = 1 - 2 * |u|`. -/
theorem tentFunc_eq_one_sub_two_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    tentFunc u = 1 - 2 * |u| := by
  rcases abs_le.mp hu with ⟨hl, hr⟩
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [tentFunc_eq_of_mem_Ico hu0 (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg hu0]
    ring
  · have hshift : tentFunc u = tentFunc (u + 1) := by simpa using (tentFunc_add_int u 1).symm
    rw [hshift, tentFunc_eq_of_mem_Ico (by linarith) (by linarith),
      abs_of_nonneg (by linarith), abs_of_neg hu0]
    ring

/-- For `|u| ≤ 1 / 2`, `tentFunc (1 / 2 + u) = 2 * |u|`. -/
theorem tentFunc_half_add_eq_two_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    tentFunc (1 / 2 + u) = 2 * |u| := by
  rw [add_comm, tentFunc_add_half, tentFunc_eq_one_sub_two_abs hu]; ring

/-- `tentFunc` is even: `tentFunc (-t) = tentFunc t`. -/
@[simp] theorem tentFunc_neg (t : ℝ) : tentFunc (-t) = tentFunc t := by
  rcases eq_or_lt_of_le (Int.fract_nonneg t) with hfr | hfr
  · have ht : t = (⌊t⌋ : ℝ) := by linarith [Int.fract_add_floor t]
    rw [ht, ← Int.cast_neg, show ((-⌊t⌋ : ℤ) : ℝ) = 0 + (-⌊t⌋ : ℤ) by ring,
      show (⌊t⌋ : ℝ) = 0 + (⌊t⌋ : ℤ) by ring, tentFunc_add_int, tentFunc_add_int]
  · rw [tentFunc_def, tentFunc_def, Int.fract_neg hfr.ne',
      show 2 * (1 - Int.fract t) - 1 = -(2 * Int.fract t - 1) by ring, abs_neg]

/-- `tentFunc` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_tentFunc : Continuous tentFunc := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases eq_or_lt_of_le (Int.fract_nonneg t₀) with hfr | hfr
  · have ht₀ : t₀ = (⌊t₀⌋ : ℝ) := by linarith [Int.fract_add_floor t₀]
    have hc : Continuous fun t : ℝ ↦ 1 - 2 * |t - (⌊t₀⌋ : ℝ)| := by fun_prop
    have hev : tentFunc =ᶠ[𝓝 t₀] fun t : ℝ ↦ 1 - 2 * |t - (⌊t₀⌋ : ℝ)| := by
      filter_upwards [Ioo_mem_nhds (show (⌊t₀⌋ : ℝ) - 1 / 2 < t₀ by linarith)
        (show t₀ < (⌊t₀⌋ : ℝ) + 1 / 2 by linarith)] with t ht
      rw [← tentFunc_sub_int t ⌊t₀⌋,
        tentFunc_eq_one_sub_two_abs (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    exact hc.continuousAt.congr_of_eventuallyEq hev
  · have hlt1 : t₀ < (⌊t₀⌋ : ℝ) + 1 := by
      linarith [Int.fract_lt_one t₀, Int.fract_add_floor t₀]
    have hgt0 : (⌊t₀⌋ : ℝ) < t₀ := by linarith [Int.fract_add_floor t₀]
    have hc : Continuous fun t : ℝ ↦ |2 * (t - (⌊t₀⌋ : ℝ)) - 1| := by fun_prop
    have hev : tentFunc =ᶠ[𝓝 t₀] fun t : ℝ ↦ |2 * (t - (⌊t₀⌋ : ℝ)) - 1| := by
      filter_upwards [Ioo_mem_nhds hgt0 hlt1] with t ht
      rw [← tentFunc_sub_int t ⌊t₀⌋,
        tentFunc_eq_of_mem_Ico (by linarith [ht.1]) (by linarith [ht.2])]
    exact hc.continuousAt.congr_of_eventuallyEq hev

end MidThreeAndTent

/-! ### Section 2: Coxeter's `{4,6 | 4}` Potential, Torus Surface, Rank `3`, and Extrema -/

section MuCubeSurface

/-- Half-period translation vector `v_{1/2} = (1/2, 1/2, 1/2)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def halfPeriodVec : E₃ := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

lemma halfPeriodVec_def : halfPeriodVec = WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp, grind =] lemma halfPeriodVec_apply (i : Fin 3) : halfPeriodVec i = 1 / 2 := by rfl

/-- All-ones integer lattice vector `(1, 1, 1) : Fin 3 → ℤ`. -/
def allOnesInt : Fin 3 → ℤ := fun _ ↦ 1

lemma allOnesInt_def : allOnesInt = fun _ ↦ 1 := by rfl

@[simp, grind =] lemma allOnesInt_apply (i : Fin 3) : allOnesInt i = 1 := by rfl

/-- Doubling `halfPeriodVec` gives `intVec allOnesInt`. -/
theorem two_smul_halfPeriodVec : (2 : ℝ) • halfPeriodVec = intVec allOnesInt := by
  ext i; simp [halfPeriodVec_apply, intVec_apply, allOnesInt_apply]

/-- Coxeter's `μ`-cube defining potential
`θ(x) = midThree (tentFunc (x 0)) (tentFunc (x 1)) (tentFunc (x 2)) - 1 / 2` on `ℝ³`. -/
noncomputable def muCubePotential (x : E₃) : ℝ :=
  midThree (tentFunc (x 0)) (tentFunc (x 1)) (tentFunc (x 2)) - 1 / 2

lemma muCubePotential_def (x : E₃) :
    muCubePotential x = midThree (tentFunc (x 0)) (tentFunc (x 1)) (tentFunc (x 2)) - 1 / 2 := by
  rfl

/-- `muCubePotential` is continuous on `EuclideanSpace ℝ (Fin 3)`. -/
@[fun_prop] theorem continuous_muCubePotential : Continuous muCubePotential :=
  (Continuous.midThree
    (continuous_tentFunc.comp (PiLp.continuous_apply 2 _ 0))
    (continuous_tentFunc.comp (PiLp.continuous_apply 2 _ 1))
    (continuous_tentFunc.comp (PiLp.continuous_apply 2 _ 2))).sub continuous_const

/-- `muCubePotential` is `ℤ³`-periodic along `intVec z` for every `z : Fin 3 → ℤ`. -/
theorem muCubePotential_periodic_int (z : Fin 3 → ℤ) :
    Function.Periodic muCubePotential (intVec z) := fun x ↦ by
  simp only [muCubePotential_def, PiLp.add_apply, intVec_apply, tentFunc_add_int]

/-- `muCubePotential` is antiperiodic under `halfPeriodVec = (1/2, 1/2, 1/2)`. -/
theorem muCubePotential_antiperiodic :
    Function.Antiperiodic muCubePotential halfPeriodVec := fun x ↦ by
  simp only [muCubePotential_def, PiLp.add_apply, halfPeriodVec_apply, tentFunc_add_half,
    midThree_one_sub]
  ring

/-- Self-complementarity of the `μ`-cube: `{θ > 0}` is the translate of `{θ < 0}` by
`halfPeriodVec`. -/
theorem muCubePotential_sublevel_translate :
    {x : E₃ | 0 < muCubePotential x} =
      (· + halfPeriodVec) '' {x : E₃ | muCubePotential x < 0} :=
  muCubePotential_antiperiodic.sublevel_gt_eq_translate

/-- At `0`, `muCubePotential 0 = 1 / 2`. -/
theorem muCubePotential_zero_eq : muCubePotential 0 = 1 / 2 := by
  rw [muCubePotential_def]
  simp only [PiLp.zero_apply, tentFunc_zero, midThree_self_right]
  norm_num

/-- At `halfPeriodVec`, `muCubePotential halfPeriodVec = -(1 / 2)`. -/
theorem muCubePotential_halfPeriodVec_eq : muCubePotential halfPeriodVec = -(1 / 2) := by
  rw [muCubePotential_def]
  simp only [halfPeriodVec_apply, tentFunc_half, midThree_self_right]
  ring

/-- Torus descent `θ̄ : 𝕋³ → ℝ` of `muCubePotential`. -/
noncomputable def muCubePotentialTorus : 𝕋³ → ℝ :=
  descendToTorus muCubePotential muCubePotential_periodic_int

lemma muCubePotentialTorus_def :
    muCubePotentialTorus = descendToTorus muCubePotential muCubePotential_periodic_int := by rfl

@[simp] theorem muCubePotentialTorus_torusProj (x : E₃) :
    muCubePotentialTorus (torusProj x) = muCubePotential x := by
  rw [muCubePotentialTorus_def, descendToTorus_torusProj]

/-- `muCubePotentialTorus` is continuous on `UnitAddTorus (Fin 3)`. -/
@[fun_prop] theorem continuous_muCubePotentialTorus : Continuous muCubePotentialTorus := by
  rw [isOpenQuotientMap_torusProj.isQuotientMap.continuous_iff]
  have hcomp : muCubePotentialTorus ∘ torusProj = muCubePotential :=
    funext muCubePotentialTorus_torusProj
  rw [hcomp]
  exact continuous_muCubePotential

/-- `muCubePotentialTorus` is antiperiodic under `torusProj halfPeriodVec`. -/
theorem muCubePotentialTorus_antiperiodic :
    Function.Antiperiodic muCubePotentialTorus (torusProj halfPeriodVec) := by
  rw [muCubePotentialTorus_def]
  exact descendToTorus_antiperiodic muCubePotential_periodic_int muCubePotential_antiperiodic

/-- Coxeter's `{4,6 | 4}` skew polyhedron (`μ`-cube) torus surface
`𝒞 = {q ∈ 𝕋³ | muCubePotentialTorus q = 0}`. -/
noncomputable def muCubeSurface : Set 𝕋³ := zeroSurface muCubePotentialTorus

lemma muCubeSurface_def : muCubeSurface = zeroSurface muCubePotentialTorus := by rfl

@[simp, grind =] lemma mem_muCubeSurface {q : 𝕋³} :
    q ∈ muCubeSurface ↔ muCubePotentialTorus q = 0 := by
  rw [muCubeSurface_def, mem_zeroSurface]

/-- `muCubeSurface` is a closed subset of `UnitAddTorus (Fin 3)`. -/
theorem isClosed_muCubeSurface : IsClosed muCubeSurface := by
  rw [muCubeSurface_def, zeroSurface_def]
  exact isClosed_eq continuous_muCubePotentialTorus continuous_const

/-- The periodic lift `periodicLift muCubeSurface` equals `{x : E₃ | muCubePotential x = 0}`. -/
@[simp] theorem periodicLift_muCubeSurface :
    periodicLift muCubeSurface = {x : E₃ | muCubePotential x = 0} := by
  rw [muCubeSurface_def, muCubePotentialTorus_def, periodicLift_zeroSurface_descendToTorus]

lemma mem_periodicLift_muCubeSurface_iff {x : E₃} :
    x ∈ periodicLift muCubeSurface ↔ muCubePotential x = 0 := by
  rw [periodicLift_muCubeSurface, mem_ofPred_eq]

/-- `periodicLift muCubeSurface` is invariant under translation by `halfPeriodVec`. -/
theorem translate_halfPeriodVec_periodicLift_muCubeSurface :
    (· + halfPeriodVec) '' periodicLift muCubeSurface = periodicLift muCubeSurface := by
  ext y
  simp only [mem_image, mem_periodicLift_muCubeSurface_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y - halfPeriodVec, ?_, sub_add_cancel y _⟩⟩
  · rw [← hxy, muCubePotential_antiperiodic x, hx, neg_zero]
  · have hsub := muCubePotential_antiperiodic (y - halfPeriodVec)
    rw [sub_add_cancel, hy] at hsub; linarith

/-- `periodicLift muCubeSurface` is nonempty, witnessed by `(1/4, 1/4, 1/4)`. -/
theorem nonempty_periodicLift_muCubeSurface : (periodicLift muCubeSurface).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4], ?_⟩
  rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def]
  change midThree (tentFunc (1 / 4)) (tentFunc (1 / 4)) (tentFunc (1 / 4)) - 1 / 2 = 0
  rw [tentFunc_quarter, midThree_self_right, sub_self]

/-- `muCubeSurface` is nonempty in `UnitAddTorus (Fin 3)`. -/
theorem nonempty_muCubeSurface : muCubeSurface.Nonempty := by
  rw [← torusProj_image_periodicLift muCubeSurface]
  exact nonempty_periodicLift_muCubeSurface.image torusProj

private noncomputable def muCubeRetractCoord (t : ℝ) : ℝ :=
  if Int.fract t ≤ 1 / 2 then (⌊t⌋ : ℝ) + 1 / 4 else (⌊t⌋ : ℝ) + 3 / 4

private noncomputable def muCubeRetractVertex (x : E₃) : E₃ :=
  WithLp.toLp 2 fun i ↦ muCubeRetractCoord (x i)

private lemma muCubeRetractCoord_pos_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 < muCubeRetractCoord t := by
  unfold muCubeRetractCoord
  have hfl : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr ht
  split_ifs <;> linarith

private lemma muCubeRetractCoord_neg_of_neg {t : ℝ} (ht : t < 0) :
    muCubeRetractCoord t < 0 := by
  unfold muCubeRetractCoord
  have hfl_lt : ⌊t⌋ < (0 : ℤ) := Int.floor_lt.mpr (by simpa using ht)
  have hfl : (⌊t⌋ : ℝ) ≤ -1 := by exact_mod_cast (by omega : ⌊t⌋ ≤ -1)
  split_ifs <;> linarith

private lemma tentFunc_convexCombo_muCubeRetractCoord (t s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    tentFunc ((1 - s) * t + s * muCubeRetractCoord t) = (1 - s) * tentFunc t + s * (1 / 2) := by
  rcases hs with ⟨hs0, hs1⟩
  have hfr0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have hfr1 : Int.fract t < 1 := Int.fract_lt_one t
  have htent_t : tentFunc t = |2 * Int.fract t - 1| := rfl
  unfold muCubeRetractCoord
  split_ifs with hle
  · let u : ℝ := (1 - s) * Int.fract t + s * (1 / 4)
    have hu0 : 0 ≤ u := add_nonneg (mul_nonneg (by linarith) hfr0) (by linarith)
    have hu_half : u ≤ 1 / 2 := by
      have : (1 - s) * Int.fract t ≤ (1 - s) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      dsimp only [u]; linarith
    have hlin : (1 - s) * (Int.fract t + (⌊t⌋ : ℝ)) + s * ((⌊t⌋ : ℝ) + 1 / 4) = u + (⌊t⌋ : ℝ) := by
      dsimp only [u]; ring
    rw [Int.fract_add_floor] at hlin
    rw [hlin, tentFunc_add_int, tentFunc_eq_of_mem_Ico hu0 (by linarith),
      abs_of_nonpos (by linarith), htent_t, abs_of_nonpos (by linarith)]
    dsimp only [u]; ring
  · push Not at hle
    let u : ℝ := (1 - s) * Int.fract t + s * (3 / 4)
    have hu_half : 1 / 2 ≤ u := by
      have : (1 - s) * (1 / 2) ≤ (1 - s) * Int.fract t :=
        mul_le_mul_of_nonneg_left hle.le (by linarith)
      dsimp only [u]; linarith
    have hu1 : u < 1 := by
      rcases eq_or_lt_of_le hs1 with rfl | hslt
      · dsimp only [u]; norm_num
      · have : (1 - s) * Int.fract t < (1 - s) * 1 :=
          mul_lt_mul_of_pos_left hfr1 (by linarith)
        dsimp only [u]; linarith
    have hlin : (1 - s) * (Int.fract t + (⌊t⌋ : ℝ)) + s * ((⌊t⌋ : ℝ) + 3 / 4) = u + (⌊t⌋ : ℝ) := by
      dsimp only [u]; ring
    rw [Int.fract_add_floor] at hlin
    rw [hlin, tentFunc_add_int, tentFunc_eq_of_mem_Ico (by linarith) hu1,
      abs_of_nonneg (by linarith), htent_t, abs_of_nonneg (by linarith)]
    dsimp only [u]; ring

private lemma tentFunc_muCubeRetractVertex (x : E₃) (i : Fin 3) :
    tentFunc (muCubeRetractVertex x i) = 1 / 2 := by
  simpa [muCubeRetractVertex] using
    tentFunc_convexCombo_muCubeRetractCoord (x i) 1 ⟨zero_le_one, le_rfl⟩

private lemma mem_periodicLift_muCubeSurface_segment_retract {x : E₃}
    (hx : x ∈ periodicLift muCubeSurface) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • x + s • muCubeRetractVertex x ∈ periodicLift muCubeSurface := by
  rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def] at hx ⊢
  let φ : ℝ → ℝ := fun u ↦ (1 - s) * u + s * (1 / 2)
  have hmono : Monotone φ := fun a b hab ↦ by
    dsimp only [φ]; nlinarith [hs.2]
  have hcoord : ∀ i : Fin 3,
      tentFunc (((1 - s) • x + s • muCubeRetractVertex x) i) = φ (tentFunc (x i)) := fun i ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, muCubeRetractVertex, φ] using
      tentFunc_convexCombo_muCubeRetractCoord (x i) s hs
  rw [hcoord 0, hcoord 1, hcoord 2, midThree_monotone hmono]
  have hmid : midThree (tentFunc (x 0)) (tentFunc (x 1)) (tentFunc (x 2)) = 1 / 2 := by linarith
  rw [hmid]; dsimp only [φ]; ring

private lemma joinedIn_muCubeRetractVertex {x : E₃} (hx : x ∈ periodicLift muCubeSurface) :
    JoinedIn (periodicLift muCubeSurface) x (muCubeRetractVertex x) :=
  ⟨{ toFun t := (1 - (t : ℝ)) • x + (t : ℝ) • muCubeRetractVertex x
     continuous_toFun := by fun_prop
     source' := by simp
     target' := by simp },
   fun t ↦ mem_periodicLift_muCubeSurface_segment_retract hx ⟨t.2.1, t.2.2⟩⟩

private lemma joinedIn_axis_step {v w : E₃} (hv : ∀ i : Fin 3, tentFunc (v i) = 1 / 2)
    (k : Fin 3) (hvw : ∀ i : Fin 3, i ≠ k → w i = v i) :
    JoinedIn (periodicLift muCubeSurface) v w := by
  refine ⟨{ toFun t := (1 - (t : ℝ)) • v + (t : ℝ) • w
            continuous_toFun := by fun_prop
            source' := by simp
            target' := by simp }, fun t ↦ ?_⟩
  rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def]
  let z : E₃ := (1 - (t : ℝ)) • v + (t : ℝ) • w
  change midThree (tentFunc (z 0)) (tentFunc (z 1)) (tentFunc (z 2)) - 1 / 2 = 0
  have hfix : ∀ i : Fin 3, i ≠ k → tentFunc (z i) = 1 / 2 := fun i hik ↦ by
    have hi : z i = v i := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hvw i hik]; ring
    rw [hi, hv i]
  fin_cases k
  · rw [hfix 1 (by decide), hfix 2 (by decide), midThree_self_right, sub_self]
  · rw [hfix 0 (by decide), hfix 2 (by decide), midThree_self_outer, sub_self]
  · rw [hfix 0 (by decide), hfix 1 (by decide), midThree_self_left, sub_self]

private lemma joinedIn_vertices_periodicLift_muCubeSurface {v w : E₃}
    (hv : ∀ i : Fin 3, tentFunc (v i) = 1 / 2) (hw : ∀ i : Fin 3, tentFunc (w i) = 1 / 2) :
    JoinedIn (periodicLift muCubeSurface) v w := by
  let p₁ : E₃ := WithLp.toLp 2 ![w 0, v 1, v 2]
  let p₂ : E₃ := WithLp.toLp 2 ![w 0, w 1, v 2]
  have hp₁ : ∀ i : Fin 3, tentFunc (p₁ i) = 1 / 2 := fun i ↦ by fin_cases i <;> simp [p₁, hv, hw]
  have hp₂ : ∀ i : Fin 3, tentFunc (p₂ i) = 1 / 2 := fun i ↦ by fin_cases i <;> simp [p₂, hv, hw]
  exact ((joinedIn_axis_step hv 0 fun i hi ↦ by fin_cases i <;> simp_all [p₁]).trans
    (joinedIn_axis_step hp₁ 1 fun i hi ↦ by fin_cases i <;> simp_all [p₁, p₂])).trans
    (joinedIn_axis_step hp₂ 2 fun i hi ↦ by fin_cases i <;> simp_all [p₂])

/-- The periodic lift `periodicLift muCubeSurface` of Coxeter's `μ`-cube surface is
path-connected in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isPathConnected_periodicLift_muCubeSurface :
    IsPathConnected (periodicLift muCubeSurface) := by
  let v₀ : E₃ := WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4]
  have hv₀_tent : ∀ i : Fin 3, tentFunc (v₀ i) = 1 / 2 := fun i ↦ by
    fin_cases i <;> exact tentFunc_quarter
  have hv₀_mem : v₀ ∈ periodicLift muCubeSurface := by
    rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def,
      hv₀_tent 0, hv₀_tent 1, hv₀_tent 2, midThree_self_right, sub_self]
  exact ⟨v₀, hv₀_mem, fun x hx ↦
    (joinedIn_vertices_periodicLift_muCubeSurface hv₀_tent
      (tentFunc_muCubeRetractVertex x)).trans (joinedIn_muCubeRetractVertex hx).symm⟩

/-- Coxeter's `μ`-cube torus surface `muCubeSurface ⊆ 𝕋³` is path-connected. -/
theorem isPathConnected_muCubeSurface : IsPathConnected muCubeSurface := by
  rw [← torusProj_image_periodicLift muCubeSurface]
  exact isPathConnected_periodicLift_muCubeSurface.image continuous_torusProj

/-- The inclusion of `muCubeSurface` into `𝕋³` surjects onto `H₁(𝕋³; ℤ) ≅ ℤ³`. -/
theorem inclusionHomologySubmodule_muCubeSurface :
    inclusionHomologySubmodule muCubeSurface = ⊤ :=
  inclusionHomologySubmodule_eq_top_of_isPathConnected_periodicLift
    nonempty_periodicLift_muCubeSurface isPathConnected_periodicLift_muCubeSurface

/-- Coxeter's `μ`-cube surface `muCubeSurface ⊆ 𝕋³` has maximal topological rank `3`. -/
theorem topologicalRank_muCubeSurface : topologicalRank muCubeSurface = 3 :=
  topologicalRank_eq_three_of_isPathConnected_periodicLift
    nonempty_periodicLift_muCubeSurface isPathConnected_periodicLift_muCubeSurface

private lemma midThree_lt_of_lt_left {a b c d : ℝ} (ha : a < d) (hb : b < d) :
    midThree a b c < d := by
  rw [midThree_def]
  exact max_lt (min_lt_of_left_lt ha) (min_lt_of_left_lt (max_lt ha hb))

private lemma lt_midThree_of_lt_left {a b c d : ℝ} (ha : d < a) (hb : d < b) :
    d < midThree a b c := by
  rw [midThree_def]
  exact lt_max_of_lt_left (lt_min ha hb)

private lemma midThree_eq_cases {a b c d : ℝ} (h : midThree a b c = d) :
    (b = d ∧ c = d) ∨ (a = d ∧ c = d) ∨ (a = d ∧ b = d) ∨
      (a < d ∧ ((b = d ∧ d < c) ∨ (c = d ∧ d < b))) ∨
      (b < d ∧ ((a = d ∧ d < c) ∨ (c = d ∧ d < a))) ∨
      (c < d ∧ ((a = d ∧ d < b) ∨ (b = d ∧ d < a))) := by
  rcases lt_trichotomy a d with ha | ha | ha <;>
    rcases lt_trichotomy b d with hb | hb | hb <;>
    rcases lt_trichotomy c d with hc | hc | hc
  all_goals try exact absurd h (midThree_lt_of_lt_left ha hb).ne
  all_goals try exact absurd h (midThree_rotate a b c ▸ midThree_lt_of_lt_left hb hc).ne
  all_goals try exact absurd h (midThree_comm_right a b c ▸ midThree_lt_of_lt_left ha hc).ne
  all_goals try exact absurd h (lt_midThree_of_lt_left ha hb).ne'
  all_goals try exact absurd h (midThree_rotate a b c ▸ lt_midThree_of_lt_left hb hc).ne'
  all_goals try exact absurd h (midThree_comm_right a b c ▸ lt_midThree_of_lt_left ha hc).ne'
  all_goals try exact Or.inl ⟨hb, hc⟩
  all_goals try exact Or.inr (Or.inl ⟨ha, hc⟩)
  all_goals try exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, Or.inl ⟨hb, hc⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, Or.inr ⟨hc, hb⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, Or.inl ⟨ha, hc⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, Or.inl ⟨ha, hb⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, Or.inr ⟨hc, ha⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, Or.inr ⟨hb, ha⟩⟩))))

private lemma single_coord_apply {p i : Fin 3} (hip : i ≠ p) :
    (EuclideanSpace.single p (1 : ℝ) : E₃) i = 0 := by
  simp [hip]

private lemma exists_coord_line_eventually_mem_muCubeSurface {x : E₃}
    (hx : x ∈ periodicLift muCubeSurface) :
    ∃ p : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ),
      x + t • EuclideanSpace.single p (1 : ℝ) ∈ periodicLift muCubeSurface := by
  rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def] at hx
  have hmid : midThree (tentFunc (x 0)) (tentFunc (x 1)) (tentFunc (x 2)) = 1 / 2 := by linarith
  have hev_lt : ∀ p : Fin 3, tentFunc (x p) < 1 / 2 →
      ∀ᶠ t in 𝓝 (0 : ℝ), tentFunc ((x + t • EuclideanSpace.single p (1 : ℝ)) p) < 1 / 2 :=
    fun p hp ↦ by
      have hc : Continuous fun t : ℝ ↦ tentFunc ((x + t • EuclideanSpace.single p (1 : ℝ)) p) :=
        continuous_tentFunc.comp (by fun_prop)
      have h0 : tentFunc ((x + (0 : ℝ) • EuclideanSpace.single p (1 : ℝ)) p) < 1 / 2 := by
        simpa using hp
      exact hc.continuousAt.eventually (Iio_mem_nhds h0)
  have hkeep : ∀ (p i : Fin 3) (t : ℝ), i ≠ p →
      tentFunc ((x + t • EuclideanSpace.single p (1 : ℝ)) i) = tentFunc (x i) := fun p i t hip ↦ by
    simp [hip]
  have hlt_eq_gt : ∀ {u v w : ℝ}, u < 1 / 2 → ((v = 1 / 2 ∧ 1 / 2 < w) ∨ (w = 1 / 2 ∧ 1 / 2 < v)) →
      midThree u v w - 1 / 2 = 0 := by
    rintro u v w hu (⟨rfl, hw⟩ | ⟨rfl, hv⟩)
    · rw [midThree_eq_of_le hu.le hw.le, sub_self]
    · rw [midThree_comm_right, midThree_eq_of_le hu.le hv.le, sub_self]
  rcases midThree_eq_cases hmid with
    ⟨hb, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hb⟩ | ⟨ha, hbc⟩ | ⟨hb, hac⟩ | ⟨hc, hab⟩
  · exact ⟨0, .of_forall fun t ↦ by rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def,
      hkeep 0 1 t (by decide), hkeep 0 2 t (by decide), hb, hc, midThree_self_right, sub_self]⟩
  · exact ⟨1, .of_forall fun t ↦ by rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def,
      hkeep 1 0 t (by decide), hkeep 1 2 t (by decide), ha, hc, midThree_self_outer, sub_self]⟩
  · exact ⟨2, .of_forall fun t ↦ by rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def,
      hkeep 2 0 t (by decide), hkeep 2 1 t (by decide), ha, hb, midThree_self_left, sub_self]⟩
  · refine ⟨0, (hev_lt 0 ha).mono fun t ht ↦ ?_⟩
    rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def,
      hkeep 0 1 t (by decide), hkeep 0 2 t (by decide)]
    exact hlt_eq_gt ht hbc
  · refine ⟨1, (hev_lt 1 hb).mono fun t ht ↦ ?_⟩
    rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def,
      hkeep 1 0 t (by decide), hkeep 1 2 t (by decide), midThree_comm_left]
    exact hlt_eq_gt ht hac
  · refine ⟨2, (hev_lt 2 hc).mono fun t ht ↦ ?_⟩
    rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def,
      hkeep 2 0 t (by decide), hkeep 2 1 t (by decide), midThree_rotate, midThree_rotate]
    exact hlt_eq_gt ht hab

private lemma eq_zero_of_eventually_mul_nonpos {c : ℝ} (h : ∀ᶠ t in 𝓝 (0 : ℝ), t * c ≤ 0) :
    c = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  have hd_pos : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  have hd_neg : dist (-(δ / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith
  nlinarith [hball hd_pos, hball hd_neg]

/-- **Absence of local extrema for generic height directions on `periodicLift muCubeSurface`**:
whenever `H 0 * H 1 * H 2 ≠ 0`, the linear height function `⟨H, ·⟩` has neither a local maximum
nor a local minimum at any point of `periodicLift muCubeSurface`. -/
theorem not_isLocalExtrema_muCubeSurface_of_mul_ne_zero {H : E₃} (hH : H 0 * H 1 * H 2 ≠ 0)
    {x : E₃} (hx : x ∈ periodicLift muCubeSurface) :
    ¬ IsLocalMaxOn (inner ℝ H) (periodicLift muCubeSurface) x ∧
      ¬ IsLocalMinOn (inner ℝ H) (periodicLift muCubeSurface) x := by
  obtain ⟨p, hp⟩ := exists_coord_line_eventually_mem_muCubeSurface hx
  have hHp : H p ≠ 0 := by
    rcases p with ⟨_ | _ | _ | p, hp'⟩
    · exact fun h0 ↦ hH (by rw [show H 0 = 0 from h0]; ring)
    · exact fun h1 ↦ hH (by rw [show H 1 = 0 from h1]; ring)
    · exact fun h2 ↦ hH (by rw [show H 2 = 0 from h2]; ring)
    · omega
  let γ : ℝ → E₃ := fun t ↦ x + t • EuclideanSpace.single p (1 : ℝ)
  have hγ_tendsto : Tendsto γ (𝓝 0) (𝓝 x) := by
    have hc : Continuous γ := by fun_prop
    simpa [γ] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hinner : ∀ t : ℝ, inner ℝ H (γ t) = inner ℝ H x + t * H p := fun t ↦ by
    rw [inner_add_right, inner_smul_right]; simp [EuclideanSpace.inner_single_right]
  refine ⟨fun hmax ↦ hHp ?_, fun hmin ↦ hHp ?_⟩
  · rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
    exact eq_zero_of_eventually_mul_nonpos <| ((hγ_tendsto.eventually hmax).and hp).mono
      fun t ⟨ht_le, ht_mem⟩ ↦ by linarith [ht_le ht_mem, hinner t]
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    have hneg : (-H p) = 0 := eq_zero_of_eventually_mul_nonpos <|
      ((hγ_tendsto.eventually hmin).and hp).mono
        fun t ⟨ht_ge, ht_mem⟩ ↦ by linarith [ht_ge ht_mem, hinner t]
    linarith

/-- **Non-generic sharpness witness at `H = e₂`**: at the horizontal square face center
`x* = (0, 1 / 2, 1 / 4)`, `x* ∈ periodicLift muCubeSurface` and `⟨e₂, ·⟩` attains a flat local
maximum on `periodicLift muCubeSurface`. -/
theorem isLocalMaxOn_muCubeSurface_faceCenter :
    WithLp.toLp 2 (![0, 1 / 2, 1 / 4] : Fin 3 → ℝ) ∈ periodicLift muCubeSurface ∧
      IsLocalMaxOn (inner ℝ (EuclideanSpace.single 2 (1 : ℝ)))
        (periodicLift muCubeSurface) (WithLp.toLp 2 (![0, 1 / 2, 1 / 4] : Fin 3 → ℝ)) := by
  set x₀ : E₃ := WithLp.toLp 2 ![0, 1 / 2, 1 / 4]
  have hx₀ : x₀ ∈ periodicLift muCubeSurface := by
    rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def]
    change midThree (tentFunc 0) (tentFunc (1 / 2)) (tentFunc (1 / 4)) - 1 / 2 = 0
    rw [tentFunc_zero, tentFunc_half, tentFunc_quarter, midThree_comm_left, midThree_comm_right,
      midThree_eq_of_le (by norm_num) (by norm_num), sub_self]
  refine ⟨hx₀, ?_⟩
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1 / 8, by norm_num, fun y hy_dist hy_mem ↦ ?_⟩
  have hc : ∀ i : Fin 3, |y i - x₀ i| < 1 / 8 := fun i ↦ by
    have hle := PiLp.norm_apply_le (y - x₀) i
    rw [Real.norm_eq_abs, PiLp.sub_apply] at hle
    exact hle.trans_lt (by simpa [dist_eq_norm] using hy_dist)
  have hy0_abs : |y 0| < 1 / 8 := by simpa [x₀] using hc 0
  have hy1_abs : |y 1 - 1 / 2| < 1 / 8 := by simpa [x₀] using hc 1
  have hy2_abs : |y 2 - 1 / 4| < 1 / 8 := by simpa [x₀] using hc 2
  have hg0 : 1 / 2 < tentFunc (y 0) := by
    rw [tentFunc_eq_one_sub_two_abs (by linarith [hy0_abs])]; linarith [hy0_abs]
  have hg1 : tentFunc (y 1) < 1 / 2 := by
    rw [show y 1 = 1 / 2 + (y 1 - 1 / 2) by ring,
      tentFunc_half_add_eq_two_abs (by linarith [hy1_abs])]
    linarith [hy1_abs]
  have hg2 : tentFunc (y 2) = 1 - 2 * y 2 := by
    rcases abs_lt.mp hy2_abs with ⟨h2l, h2r⟩
    rw [tentFunc_eq_one_sub_two_abs (abs_le.mpr ⟨by linarith, by linarith⟩),
      abs_of_nonneg (by linarith)]
  rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def] at hy_mem
  have hmid : midThree (tentFunc (y 0)) (tentFunc (y 1)) (tentFunc (y 2)) = 1 / 2 := by linarith
  have hg2_eq : tentFunc (y 2) = 1 / 2 := by
    rcases lt_trichotomy (tentFunc (y 2)) (1 / 2) with hlt | heq | hgt
    · exact absurd hmid (midThree_rotate (tentFunc (y 0)) _ _ ▸ midThree_lt_of_lt_left hg1 hlt).ne
    · exact heq
    · exact absurd hmid (midThree_comm_right (tentFunc (y 0)) _ _ ▸
        lt_midThree_of_lt_left hg0 hgt).ne'
  have hy2_val : y 2 = 1 / 4 := by linarith [hg2, hg2_eq]
  simp [EuclideanSpace.inner_single_left, x₀, hy2_val]

/-- Because `muCubeSurface` has flat coordinate faces, `periodicLift muCubeSurface` does not
satisfy `HasNoHeightLocalExtrema` across all nonzero directions. -/
theorem not_hasNoHeightLocalExtrema_periodicLift_muCubeSurface :
    ¬ HasNoHeightLocalExtrema (periodicLift muCubeSurface) := by
  rw [hasNoHeightLocalExtrema_iff]
  intro h
  have he2_ne : (EuclideanSpace.single 2 (1 : ℝ) : E₃) ≠ 0 := fun h0 ↦ by
    have : (EuclideanSpace.single 2 (1 : ℝ) : E₃) 2 = 0 := congr_arg (fun v : E₃ ↦ v 2) h0
    simp at this
  exact (h _ he2_ne _ isLocalMaxOn_muCubeSurface_faceCenter.1).1
    isLocalMaxOn_muCubeSurface_faceCenter.2

end MuCubeSurface

/-! ### Section 3: Horizontal Square Cylinder Leaves of the `μ`-Cube -/

section HorizontalSquareLeaves

/-- Horizontal square leaf `γ₀ = {x ∈ ℝ³ | x 2 = 0 ∧ max |x 0 - 1/2| |x 1 - 1/2| = 1/4}` of
`periodicLift muCubeSurface` at height `x 2 = 0`. -/
def muCubeHorizontalSquare : Set E₃ :=
  {x : E₃ | x 2 = 0 ∧ max |x 0 - 1 / 2| |x 1 - 1 / 2| = 1 / 4}

lemma muCubeHorizontalSquare_def :
    muCubeHorizontalSquare = {x : E₃ | x 2 = 0 ∧ max |x 0 - 1 / 2| |x 1 - 1 / 2| = 1 / 4} := by rfl

@[simp, grind =] lemma mem_muCubeHorizontalSquare {x : E₃} :
    x ∈ muCubeHorizontalSquare ↔ x 2 = 0 ∧ max |x 0 - 1 / 2| |x 1 - 1 / 2| = 1 / 4 := by rfl

private lemma subset_lt_of_isPreconnected_ne {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → ℝ} {c : ℝ} {x₀ : X} (hs : IsPreconnected s) (hf : Continuous f) (hx₀ : x₀ ∈ s)
    (hfx₀ : f x₀ < c) (hne : ∀ w ∈ s, f w ≠ c) : ∀ w ∈ s, f w < c :=
  hs.subset_left_of_subset_union (isOpen_lt hf continuous_const) (isOpen_lt continuous_const hf)
    (disjoint_left.mpr fun z (h1 : f z < c) (h2 : c < f z) ↦ not_lt.mpr h1.le h2)
    (fun z hz ↦ lt_or_gt_of_ne (hne z hz)) ⟨x₀, hx₀, hfx₀⟩

private lemma exists_pos_lt_one_mem_nhds {X : Type*} [TopologicalSpace X] {g : ℝ → X}
    (hg : Continuous g) {U : Set X} (hU : U ∈ 𝓝 (g 0)) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ g t₀ ∈ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hg.continuousAt.tendsto.eventually hU)
  refine ⟨min (1 / 2) (δ / 2), lt_min (by norm_num) (half_pos hδ),
    (min_le_left _ _).trans_lt (by norm_num), hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (half_pos hδ))]
  exact (min_le_right _ _).trans_lt (half_lt_self hδ)

private noncomputable def muCubeSquareDist (w : E₃) : ℝ := max |w 0 - 1 / 2| |w 1 - 1 / 2|

private lemma continuous_muCubeSquareDist : Continuous muCubeSquareDist :=
  (continuous_abs.comp ((PiLp.continuous_apply 2 _ 0).sub continuous_const)).max
    (continuous_abs.comp ((PiLp.continuous_apply 2 _ 1).sub continuous_const))

private lemma muCubeSquareDist_scale (u : E₃) {r : ℝ} (hr : 0 ≤ r) :
    muCubeSquareDist (WithLp.toLp 2 ![1 / 2, 1 / 2, 0] +
      r • (u - WithLp.toLp 2 ![1 / 2, 1 / 2, 0])) = r * muCubeSquareDist u := by
  set c₀ : E₃ := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
  have hc0 : c₀ 0 = 1 / 2 := rfl
  have hc1 : c₀ 1 = 1 / 2 := rfl
  have h0 : (c₀ + r • (u - c₀)) 0 - 1 / 2 = r * (u 0 - 1 / 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc0]; ring
  have h1 : (c₀ + r • (u - c₀)) 1 - 1 / 2 = r * (u 1 - 1 / 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc1]; ring
  change max |(c₀ + r • (u - c₀)) 0 - 1 / 2| |(c₀ + r • (u - c₀)) 1 - 1 / 2| = _
  rw [h0, h1, abs_mul, abs_mul, abs_of_nonneg hr, ← mul_max_of_nonneg _ _ hr]
  rfl

/-- `muCubeHorizontalSquare` is a Jordan curve (`TauCeti.IsJordanCurve`) in `ℝ³`. -/
theorem isJordanCurve_muCubeHorizontalSquare :
    TauCeti.IsJordanCurve muCubeHorizontalSquare := by
  let Q : Set ℂ := {z : ℂ | |z.re| < 1 / 4 ∧ |z.im| < 1 / 4}
  have hQ_open : IsOpen Q :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hconv_coord : ∀ {u v a b : ℝ}, |u| < 1 / 4 → |v| < 1 / 4 → 0 ≤ a → 0 ≤ b → a + b = 1 →
      |a * u + b * v| < 1 / 4 := fun {u v a b} hu hv ha hb hab ↦ by
    calc |a * u + b * v| ≤ a * |u| + b * |v| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ < a * (1 / 4) + b * (1 / 4) := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha')
            (mul_le_mul_of_nonneg_left hv.le hb)
      _ = 1 / 4 := by linarith
  have hQ_conv : Convex ℝ Q := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
    ⟨by simpa using hconv_coord hz₁.1 hz₂.1 ha hb hab,
     by simpa using hconv_coord hz₁.2 hz₂.2 ha hb hab⟩
  have hQ_int : (interior Q).Nonempty := by rw [hQ_open.interior_eq]; exact ⟨0, by simp [Q]⟩
  have hQ_bdd : Bornology.IsBounded Q := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp
      _ < 1 := by linarith [hz.1, hz.2]
  have hQ_cl : closure Q = {z : ℂ | |z.re| ≤ 1 / 4 ∧ |z.im| ≤ 1 / 4} := by
    apply Subset.antisymm
    · exact closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
          (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
    · intro z ⟨hre, him⟩
      rw [mem_closure_iff_nhds]; intro U hU
      obtain ⟨t₀, ht₀_pos, ht₀_lt1, ht₀U⟩ := exists_pos_lt_one_mem_nhds
        (g := fun t : ℝ ↦ (1 - t) • z) (by fun_prop) (by simpa using hU)
      refine ⟨(1 - t₀) • z, ht₀U, ?_, ?_⟩ <;>
        · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, sub_zero, add_zero, zero_mul, abs_mul,
            abs_of_pos (sub_pos.mpr ht₀_lt1)]
          nlinarith
  have hQ_fr : frontier Q = {z : ℂ | max |z.re| |z.im| = 1 / 4} := by
    rw [frontier, hQ_cl, hQ_open.interior_eq]
    ext z; simp only [Set.mem_sdiff, mem_ofPred_eq, Q]
    refine ⟨fun ⟨⟨hre, him⟩, hnot⟩ ↦ le_antisymm (max_le hre him) ?_, fun hmax ↦ ?_⟩
    · by_contra! hlt
      exact hnot ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt⟩
    · exact ⟨⟨(le_max_left _ _).trans_eq hmax, (le_max_right _ _).trans_eq hmax⟩,
        fun ⟨h1, h2⟩ ↦ (ne_of_lt (max_lt h1 h2)) hmax⟩
  let Φ : ℂ → E₃ := fun z ↦ WithLp.toLp 2 ![1 / 2 + z.re, 1 / 2 + z.im, 0]
  have hΦ_cont : Continuous Φ :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <|
      continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  have hΦ_inj : Function.Injective Φ := fun z₁ z₂ h ↦ by
    have h0 : 1 / 2 + z₁.re = 1 / 2 + z₂.re := by simpa [Φ] using congr_arg (fun v : E₃ ↦ v 0) h
    have h1 : 1 / 2 + z₁.im = 1 / 2 + z₂.im := by simpa [Φ] using congr_arg (fun v : E₃ ↦ v 1) h
    exact Complex.ext (by linarith) (by linarith)
  have himg : Φ '' frontier Q = muCubeHorizontalSquare := by
    rw [hQ_fr]; ext x; simp only [mem_image, mem_ofPred_eq, mem_muCubeHorizontalSquare]
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun ⟨hx2, hmax⟩ ↦ ⟨⟨x 0 - 1 / 2, x 1 - 1 / 2⟩, hmax, ?_⟩⟩
    · subst hzx; exact ⟨rfl, by simpa [Φ] using hz⟩
    · ext i; fin_cases i <;> simp [Φ, hx2]
  rw [← himg]
  exact (TauCeti.isJordanCurve_frontier_of_convex hQ_conv hQ_int hQ_bdd).image
    hΦ_cont.continuousOn hΦ_inj.injOn

private lemma muCubePotential_eq_on_plane_zero {y : E₃} (hy2 : y 2 = 0)
    (hmax : muCubeSquareDist y ≤ 1 / 2) :
    muCubePotential y = 2 * muCubeSquareDist y - 1 / 2 := by
  have hy0_le : |y 0 - 1 / 2| ≤ 1 / 2 := (le_max_left _ _).trans hmax
  have hy1_le : |y 1 - 1 / 2| ≤ 1 / 2 := (le_max_right _ _).trans hmax
  have hg0 : tentFunc (y 0) = 2 * |y 0 - 1 / 2| := by
    simpa [add_sub_cancel] using tentFunc_half_add_eq_two_abs hy0_le
  have hg1 : tentFunc (y 1) = 2 * |y 1 - 1 / 2| := by
    simpa [add_sub_cancel] using tentFunc_half_add_eq_two_abs hy1_le
  have hg2 : tentFunc (y 2) = 1 := by rw [hy2, tentFunc_zero]
  have hmax_le1 : max (tentFunc (y 0)) (tentFunc (y 1)) ≤ 1 :=
    max_le (tentFunc_le_one _) (tentFunc_le_one _)
  rw [muCubePotential_def, hg2, midThree_def, min_eq_left hmax_le1, max_eq_right min_le_max,
    hg0, hg1, ← mul_max_of_nonneg _ _ (by norm_num)]
  rfl

/-- The horizontal section `liftedLeaf (EuclideanSpace.single 2 1) (periodicLift muCubeSurface)`
through `(3/4, 1/2, 0)` equals `muCubeHorizontalSquare`. -/
theorem liftedLeaf_muCubeHorizontalSquare :
    liftedLeaf (EuclideanSpace.single 2 (1 : ℝ)) (periodicLift muCubeSurface)
      (WithLp.toLp 2 (![3 / 4, 1 / 2, 0] : Fin 3 → ℝ)) = muCubeHorizontalSquare := by
  set H : E₃ := EuclideanSpace.single 2 (1 : ℝ)
  set S := periodicLift muCubeSurface
  set x₀ : E₃ := WithLp.toLp 2 ![3 / 4, 1 / 2, 0]
  have hplane : orthoPlane H x₀ = {y : E₃ | y 2 = 0} := by
    ext y; simp [H, x₀, mem_orthoPlane, EuclideanSpace.inner_single_left]
  have hx₀_sq : x₀ ∈ muCubeHorizontalSquare := by
    rw [mem_muCubeHorizontalSquare]; simp [x₀]; norm_num
  have hsq_sub : muCubeHorizontalSquare ⊆ S ∩ orthoPlane H x₀ := fun y ⟨hy2, hmax⟩ ↦
    ⟨by rw [mem_periodicLift_muCubeSurface_iff,
          muCubePotential_eq_on_plane_zero hy2 (by change max _ _ ≤ _; linarith),
          show muCubeSquareDist y = 1 / 4 from hmax]; norm_num,
     by rw [hplane]; exact hy2⟩
  apply Subset.antisymm
  · rw [liftedLeaf_def]; intro y hy
    have hyU₁ : muCubeSquareDist y < 5 / 16 := subset_lt_of_isPreconnected_ne
      isPreconnected_connectedComponentIn continuous_muCubeSquareDist
      (mem_connectedComponentIn (hsq_sub hx₀_sq))
      (by change max _ _ < 5 / 16; rw [hx₀_sq.2]; norm_num)
      (fun w hw heq ↦ by
        rcases connectedComponentIn_subset _ _ hw with ⟨hwS, hwP⟩
        rw [hplane] at hwP
        have hp := muCubePotential_eq_on_plane_zero hwP (by linarith)
        rw [mem_periodicLift_muCubeSurface_iff, hp] at hwS; linarith) y hy
    rcases connectedComponentIn_subset _ _ hy with ⟨hyS, hyP⟩
    rw [hplane] at hyP
    have hp := muCubePotential_eq_on_plane_zero hyP (by linarith)
    rw [mem_periodicLift_muCubeSurface_iff, hp] at hyS
    exact ⟨hyP, by change muCubeSquareDist y = 1 / 4; linarith⟩
  · rw [liftedLeaf_def]
    exact isJordanCurve_muCubeHorizontalSquare.isConnected.isPreconnected
      |>.subset_connectedComponentIn hx₀_sq hsq_sub

/-- `muCubeHorizontalSquare` is an essential cylinder leaf of
`(EuclideanSpace.single 2 1, periodicLift muCubeSurface)`. -/
theorem isEssentialCylinderLeaf_muCubeHorizontalSquare :
    IsEssentialCylinderLeaf (EuclideanSpace.single 2 (1 : ℝ))
      (periodicLift muCubeSurface) muCubeHorizontalSquare := by
  set H : E₃ := EuclideanSpace.single 2 (1 : ℝ)
  set S := periodicLift muCubeSurface
  let x₀ : E₃ := WithLp.toLp 2 ![3 / 4, 1 / 2, 0]
  have hx₀_S : x₀ ∈ S := by
    have hmem : x₀ ∈ muCubeHorizontalSquare := by
      rw [mem_muCubeHorizontalSquare]; simp [x₀]; norm_num
    rw [← liftedLeaf_muCubeHorizontalSquare] at hmem
    exact liftedLeaf_subset H S x₀ hmem
  rw [isEssentialCylinderLeaf_def]
  refine ⟨⟨x₀, hx₀_S, liftedLeaf_muCubeHorizontalSquare.symm⟩,
    isJordanCurve_muCubeHorizontalSquare, ?_⟩
  rintro U ⟨y, ⟨hyS, hy_not_sq⟩, rfl⟩ hbdd
  have hv_ne0 : muCubeRetractVertex y 2 ≠ 0 := by
    rcases le_or_gt 0 (y 2) with hy2 | hy2
    · exact (muCubeRetractCoord_pos_of_nonneg hy2).ne'
    · exact (muCubeRetractCoord_neg_of_neg hy2).ne
  have hseg_sub : (fun s : ℝ ↦ (1 - s) • y + s • muCubeRetractVertex y) '' Icc 0 1 ⊆
      S \ muCubeHorizontalSquare := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨mem_periodicLift_muCubeSurface_segment_retract hyS hs, fun hsq ↦ ?_⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hy_not_sq (by simpa using hsq)
    · have hz0 : (1 - s) * y 2 + s * muCubeRetractVertex y 2 = 0 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hsq.1
      rcases le_or_gt 0 (y 2) with hy2 | hy2
      · have h2 : 0 < s * muCubeRetractVertex y 2 :=
          mul_pos hs_pos (muCubeRetractCoord_pos_of_nonneg hy2)
        linarith [mul_nonneg (sub_nonneg.mpr hs.2) hy2]
      · have h2 : s * muCubeRetractVertex y 2 < 0 :=
          mul_neg_of_pos_of_neg hs_pos (muCubeRetractCoord_neg_of_neg hy2)
        linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hy2.le]
  have hv_in_comp : muCubeRetractVertex y ∈ connectedComponentIn (S \ muCubeHorizontalSquare) y :=
    (isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  let L : ℝ → E₃ := fun t ↦ muCubeRetractVertex y + t • EuclideanSpace.single 0 (1 : ℝ)
  have hL_sub : range L ⊆ S \ muCubeHorizontalSquare := by
    rintro _ ⟨t, rfl⟩
    refine ⟨?_, fun hsq ↦ hv_ne0 (by simpa [L, single_coord_apply (by decide : (2 : Fin 3) ≠ 0)]
      using hsq.1)⟩
    rw [mem_periodicLift_muCubeSurface_iff, muCubePotential_def]
    have h1 : tentFunc (L t 1) = 1 / 2 := by
      simpa [L, single_coord_apply (by decide : (1 : Fin 3) ≠ 0)] using
        tentFunc_muCubeRetractVertex y 1
    have h2 : tentFunc (L t 2) = 1 / 2 := by
      simpa [L, single_coord_apply (by decide : (2 : Fin 3) ≠ 0)] using
        tentFunc_muCubeRetractVertex y 2
    rw [h1, h2, midThree_self_right, sub_self]
  have hL_comp : range L ⊆ connectedComponentIn (S \ muCubeHorizontalSquare) y := by
    rw [connectedComponentIn_eq hv_in_comp]
    exact (isPreconnected_range (by fun_prop : Continuous L)).subset_connectedComponentIn
      ⟨0, by simp [L]⟩ hL_sub
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (muCubeRetractVertex y)
  set t₀ : ℝ := max 0 R + 1
  have ht₀_pos : 0 < t₀ := by positivity
  have hmem_ball := Metric.mem_closedBall.mp (hR (hL_comp ⟨t₀, rfl⟩))
  have hnorm : dist (L t₀) (muCubeRetractVertex y) = t₀ := by
    rw [dist_eq_norm]; simp [L, norm_smul, abs_of_pos ht₀_pos]
  linarith [le_max_right 0 R]

/-- Explicit computation of `planarLeafDisc` and `planarLeafInterior` for `muCubeHorizontalSquare`
with vertical normal `e₂ = EuclideanSpace.single 2 1`. -/
theorem planarLeafDisc_muCubeHorizontalSquare :
    planarLeafDisc (EuclideanSpace.single 2 (1 : ℝ)) muCubeHorizontalSquare =
      {y : E₃ | y 2 = 0 ∧ max |y 0 - 1 / 2| |y 1 - 1 / 2| ≤ 1 / 4} ∧
    planarLeafInterior (EuclideanSpace.single 2 (1 : ℝ)) muCubeHorizontalSquare =
      {y : E₃ | y 2 = 0 ∧ max |y 0 - 1 / 2| |y 1 - 1 / 2| < 1 / 4} := by
  set H : E₃ := EuclideanSpace.single 2 (1 : ℝ)
  set γ := muCubeHorizontalSquare
  let c₀ : E₃ := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
  let x₀ : E₃ := WithLp.toLp 2 ![3 / 4, 1 / 2, 0]
  have hx₀ : x₀ ∈ γ := by rw [mem_muCubeHorizontalSquare]; simp [x₀]; norm_num
  have hplane : ∀ x y : E₃, y ∈ orthoPlane H x ↔ y 2 = x 2 := fun x y ↦ by
    simp [H, mem_orthoPlane, EuclideanSpace.inner_single_left]
  have hplane0 : ∀ y : E₃, y 2 = 0 → orthoPlane H y = {w : E₃ | w 2 = 0} := fun y hy ↦ by
    ext w; rw [hplane, hy]; rfl
  have hdisc : planarLeafDisc H γ = {y : E₃ | y 2 = 0 ∧ muCubeSquareDist y ≤ 1 / 4} := by
    apply Subset.antisymm
    · rw [planarLeafDisc_def]
      rintro y (⟨hy2, hyeq⟩ | ⟨⟨x, hx, hyx⟩, hbdd⟩)
      · exact ⟨hy2, hyeq.le⟩
      · have hy2 : y 2 = 0 := (hplane x y).mp hyx |>.trans hx.1
        refine ⟨hy2, ?_⟩
        by_contra! hgt
        have hray : ∀ s : ℝ, 0 ≤ s →
            c₀ + (1 + s) • (y - c₀) ∈ connectedComponentIn (orthoPlane H y \ γ) y := fun s hs ↦ by
          let g : ℝ → E₃ := fun t ↦ c₀ + (1 + t * s) • (y - c₀)
          have hg_sub : g '' Icc (0 : ℝ) 1 ⊆ orthoPlane H y \ γ := by
            rintro _ ⟨t, ht, rfl⟩
            have h1ts : 1 ≤ 1 + t * s := le_add_of_nonneg_right (mul_nonneg ht.1 hs)
            refine ⟨by rw [hplane0 y hy2, mem_ofPred_eq]; simp [g, c₀, hy2], fun hmem ↦ ?_⟩
            have hfg := muCubeSquareDist_scale y (r := 1 + t * s) (by linarith)
            have hm : muCubeSquareDist (g t) = 1 / 4 := hmem.2
            dsimp only [g, c₀] at hm hfg; nlinarith
          exact (isPreconnected_Icc.image g (Continuous.continuousOn (by fun_prop))
            ).subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩ hg_sub
            ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [g]⟩
        have hyc_pos : 0 < ‖y - c₀‖ := by
          have h0 : |y 0 - 1 / 2| ≤ ‖y - c₀‖ := by
            simpa [Real.norm_eq_abs, c₀] using PiLp.norm_apply_le (y - c₀) 0
          have h1 : |y 1 - 1 / 2| ≤ ‖y - c₀‖ := by
            simpa [Real.norm_eq_abs, c₀] using PiLp.norm_apply_le (y - c₀) 1
          linarith [max_le h0 h1, show 1 / 4 < max |y 0 - 1 / 2| |y 1 - 1 / 2| from hgt]
        obtain ⟨R, hR⟩ := hbdd.subset_closedBall c₀
        set s₀ : ℝ := max 0 R / ‖y - c₀‖
        have hs₀ : 0 ≤ s₀ := div_nonneg (le_max_left 0 R) hyc_pos.le
        have hmem_ball := Metric.mem_closedBall.mp (hR (hray s₀ hs₀))
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
          at hmem_ball
        have hmul : (1 + s₀) * ‖y - c₀‖ = ‖y - c₀‖ + max 0 R := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ hyc_pos.ne']
        linarith [le_max_right 0 R]
    · rw [planarLeafDisc_def]
      rintro y ⟨hy2, hyle⟩
      rcases eq_or_lt_of_le hyle with hyeq | hylt
      · exact Or.inl ⟨hy2, hyeq⟩
      · refine Or.inr ⟨⟨x₀, hx₀, (hplane _ _).mpr hy2⟩, ?_⟩
        have hy_in : y ∈ connectedComponentIn (orthoPlane H y \ γ) y :=
          mem_connectedComponentIn ⟨self_mem_orthoPlane H y, fun hyγ ↦ (ne_of_lt hylt) hyγ.2⟩
        refine (Metric.isBounded_closedBall (x := c₀) (r := 1)).subset fun w hw ↦ ?_
        have hw_lt : muCubeSquareDist w < 1 / 4 := subset_lt_of_isPreconnected_ne
          isPreconnected_connectedComponentIn continuous_muCubeSquareDist hy_in hylt
          (fun z hz heq ↦ by
            have hz_sub := connectedComponentIn_subset _ _ hz
            have hz2 : z 2 = 0 := (by rwa [hplane0 y hy2] at hz_sub : z ∈ {w | w 2 = 0} \ γ).1
            exact hz_sub.2 ⟨hz2, heq⟩) w hw
        have hw2 : w 2 = 0 := by
          have hw_sub := connectedComponentIn_subset _ _ hw
          exact (by rwa [hplane0 y hy2] at hw_sub : w ∈ {w : E₃ | w 2 = 0} \ γ).1
        rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq]
        have hs0 : (w 0 - 1 / 2) ^ 2 < (1 / 4) ^ 2 :=
          sq_lt_sq.mpr (by simpa using (le_max_left _ _).trans_lt hw_lt)
        have hs1 : (w 1 - 1 / 2) ^ 2 < (1 / 4) ^ 2 :=
          sq_lt_sq.mpr (by simpa using (le_max_right _ _).trans_lt hw_lt)
        have hc0 : c₀ 0 = 1 / 2 := rfl
        have hc1 : c₀ 1 = 1 / 2 := rfl
        have hc2 : c₀ 2 = 0 := rfl
        simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hc0, hc1, hc2, hw2]
        linarith
  refine ⟨hdisc, ?_⟩
  rw [planarLeafInterior_def, hdisc]
  ext y; simp only [Set.mem_sdiff, mem_ofPred_eq, γ, mem_muCubeHorizontalSquare, muCubeSquareDist]
  exact ⟨fun ⟨⟨hy2, hle⟩, hnot⟩ ↦ ⟨hy2, lt_of_le_of_ne hle fun heq ↦ hnot ⟨hy2, heq⟩⟩,
    fun ⟨hy2, hlt⟩ ↦ ⟨⟨hy2, hlt.le⟩, fun ⟨_, heq⟩ ↦ (ne_of_lt hlt) heq⟩⟩

/-- `muCubeHorizontalSquare` is a topologically electron-like leaf (`θ < 0` on its planar disc
interior) for `(e₂, muCubePotential)`. -/
theorem isTopologicalElectronLeaf_muCubeHorizontalSquare :
    IsTopologicalElectronLeaf (EuclideanSpace.single 2 (1 : ℝ))
      muCubePotential muCubeHorizontalSquare := by
  let c₀ : E₃ := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
  rw [isTopologicalElectronLeaf_def]
  refine ⟨isJordanCurve_muCubeHorizontalSquare.nonempty, ?_,
    Set.univ, isOpen_univ, subset_univ _, fun y ⟨hyI, _⟩ ↦ ?_⟩
  · intro x ⟨hx2, hmax⟩
    rw [planarLeafDisc_muCubeHorizontalSquare.2, mem_closure_iff_nhds]; intro U hU
    obtain ⟨t₀, ht₀_pos, ht₀_lt1, ht₀U⟩ := exists_pos_lt_one_mem_nhds
      (g := fun t : ℝ ↦ c₀ + (1 - t) • (x - c₀)) (by fun_prop) (by simpa using hU)
    refine ⟨c₀ + (1 - t₀) • (x - c₀), ht₀U, by simp [c₀, hx2], ?_⟩
    have hsc := muCubeSquareDist_scale x (r := 1 - t₀) (sub_pos.mpr ht₀_lt1).le
    change muCubeSquareDist (c₀ + (1 - t₀) • (x - c₀)) < 1 / 4
    dsimp only [c₀] at hsc ⊢
    rw [hsc, show muCubeSquareDist x = 1 / 4 from hmax]
    linarith
  · rw [planarLeafDisc_muCubeHorizontalSquare.2] at hyI
    have hle : muCubeSquareDist y ≤ 1 / 2 :=
      (hyI.2 : muCubeSquareDist y < 1 / 4).le.trans (by norm_num)
    rw [muCubePotential_eq_on_plane_zero hyI.1 hle]
    linarith [show muCubeSquareDist y < 1 / 4 from hyI.2]

/-- `muCubeHorizontalSquare` has electron-like topological leaf type `+1` with respect to
`(EuclideanSpace.single 2 1, muCubePotential)`. -/
theorem topologicalLeafType_muCubeHorizontalSquare :
    topologicalLeafType (EuclideanSpace.single 2 (1 : ℝ))
      muCubePotential muCubeHorizontalSquare = 1 :=
  topologicalLeafType_eq_one_iff.mpr isTopologicalElectronLeaf_muCubeHorizontalSquare

/-- Explicit coordinate formula for the half-period translate of `muCubeHorizontalSquare` at
height `x 2 = 1 / 2`. -/
theorem muCubeHorizontalSquare_translate_halfPeriodVec :
    (· + halfPeriodVec) '' muCubeHorizontalSquare =
      {x : E₃ | x 2 = 1 / 2 ∧ max |x 0 - 1| |x 1 - 1| = 1 / 4} := by
  ext x; simp only [mem_image, mem_muCubeHorizontalSquare, mem_ofPred_eq]
  refine ⟨fun ⟨y, ⟨hy2, hmax⟩, hxy⟩ ↦ ?_,
    fun ⟨hx2, hmax⟩ ↦ ⟨x - halfPeriodVec, ?_, sub_add_cancel x _⟩⟩
  · subst hxy
    have h0 : (y + halfPeriodVec) 0 - 1 = y 0 - 1 / 2 := by
      simp only [PiLp.add_apply, halfPeriodVec_apply]; ring
    have h1 : (y + halfPeriodVec) 1 - 1 = y 1 - 1 / 2 := by
      simp only [PiLp.add_apply, halfPeriodVec_apply]; ring
    exact ⟨by simp [hy2], by rwa [h0, h1]⟩
  · have h0 : (x - halfPeriodVec) 0 - 1 / 2 = x 0 - 1 := by
      simp only [PiLp.sub_apply, halfPeriodVec_apply]; ring
    have h1 : (x - halfPeriodVec) 1 - 1 / 2 = x 1 - 1 := by
      simp only [PiLp.sub_apply, halfPeriodVec_apply]; ring
    exact ⟨by simp [hx2], by rwa [h0, h1]⟩

/-- The half-period translate `(· + halfPeriodVec) '' muCubeHorizontalSquare` is also an essential
cylinder leaf of `(EuclideanSpace.single 2 1, periodicLift muCubeSurface)`. -/
theorem isEssentialCylinderLeaf_muCubeHorizontalSquare_translate_halfPeriodVec :
    IsEssentialCylinderLeaf (EuclideanSpace.single 2 (1 : ℝ)) (periodicLift muCubeSurface)
      ((· + halfPeriodVec) '' muCubeHorizontalSquare) :=
  (isEssentialCylinderLeaf_translate_iff
    translate_halfPeriodVec_periodicLift_muCubeSurface).mpr
    isEssentialCylinderLeaf_muCubeHorizontalSquare

/-- Standard Lean axioms negative witness: `0 : Fin 3 → ℤ` is not a stability-zone soul of
  `muCubeSurface`. -/
theorem not_isStabilityZoneSoul_muCubeSurface_zero :
    ¬ IsStabilityZoneSoul muCubeSurface 0 :=
  not_isStabilityZoneSoul_zero muCubeSurface

end HorizontalSquareLeaves

/-! ### Section 4: Levitt–Yoccoz Gasket Recursion -/

section LevittYoccoz

/-- Coordinate sum `σ(u) = u 0 + u 1 + u 2` of an integer covector `u : Fin 3 → ℤ`. -/
def coordSum (u : Fin 3 → ℤ) : ℤ := u 0 + u 1 + u 2

lemma coordSum_def (u : Fin 3 → ℤ) : coordSum u = u 0 + u 1 + u 2 := by rfl
@[simp] lemma coordSum_zero : coordSum 0 = 0 := by rfl
@[simp] lemma coordSum_add (u v : Fin 3 → ℤ) : coordSum (u + v) = coordSum u + coordSum v := by
  simp only [coordSum_def, Pi.add_apply]; ring
@[simp] lemma coordSum_neg (u : Fin 3 → ℤ) : coordSum (-u) = -coordSum u := by
  simp only [coordSum_def, Pi.neg_apply]; ring
lemma coordSum_smul (c : ℤ) (u : Fin 3 → ℤ) : coordSum (c • u) = c * coordSum u := by
  simp only [coordSum_def, Pi.smul_apply, smul_eq_mul]; ring
lemma coordSum_eq_sum (u : Fin 3 → ℤ) : coordSum u = ∑ i : Fin 3, u i := by
  rw [coordSum_def, Fin.sum_univ_three]

/-- `coordSum u` equals the lattice dot product `u ⬝ᵥ allOnesInt`. -/
theorem coordSum_eq_dotProduct_allOnes (u : Fin 3 → ℤ) : coordSum u = u ⬝ᵥ allOnesInt := by
  simp only [coordSum_def, dotProduct, Fin.sum_univ_three, allOnesInt_apply, mul_one]

/-- First child `(a, a + b, a + c)` in the Levitt–Yoccoz ternary gasket recursion. -/
def lyChild0 (a b c : Fin 3 → ℤ) : (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ) := (a, a + b, a + c)
/-- Second child `(b, a + b, b + c)` in the Levitt–Yoccoz ternary gasket recursion. -/
def lyChild1 (a b c : Fin 3 → ℤ) : (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ) := (b, a + b, b + c)
/-- Third child `(c, a + c, b + c)` in the Levitt–Yoccoz ternary gasket recursion. -/
def lyChild2 (a b c : Fin 3 → ℤ) : (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ) := (c, a + c, b + c)

lemma lyChild0_def (a b c : Fin 3 → ℤ) : lyChild0 a b c = (a, a + b, a + c) := by rfl
lemma lyChild1_def (a b c : Fin 3 → ℤ) : lyChild1 a b c = (b, a + b, b + c) := by rfl
lemma lyChild2_def (a b c : Fin 3 → ℤ) : lyChild2 a b c = (c, a + c, b + c) := by rfl

/-- Octant sign-variant seed triple `((ε₀, ε₁, 0), (ε₀, 0, ε₂), (0, ε₁, ε₂))` for the
Levitt–Yoccoz gasket recursion. -/
def lySeed (ε : Fin 3 → ℤ) : (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
  (![ε 0, ε 1, 0], ![ε 0, 0, ε 2], ![0, ε 1, ε 2])

lemma lySeed_def (ε : Fin 3 → ℤ) :
    lySeed ε = (![ε 0, ε 1, 0], ![ε 0, 0, ε 2], ![0, ε 1, ε 2]) := by rfl

lemma lySeed_allOnes : lySeed allOnesInt = (![1, 1, 0], ![1, 0, 1], ![0, 1, 1]) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> rfl)

lemma lySeed_neg (ε : Fin 3 → ℤ) :
    lySeed (-ε) = (-(lySeed ε).1, -(lySeed ε).2.1, -(lySeed ε).2.2) := by
  rw [lySeed_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> simp [lySeed_def])

/-- Inductive closure of the `8` octant sign seeds `lySeed ε` (`ε ∈ {-1, 1}³`) under the three
Levitt–Yoccoz ternary children maps `lyChild0`, `lyChild1`, `lyChild2`. -/
inductive IsLYReachable : (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ) → Prop
  /-- Every octant sign seed `lySeed ε` with `ε i ∈ {1, -1}` is reachable. -/
  | seed {ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) : IsLYReachable (lySeed ε)
  /-- Closure under `lyChild0`. -/
  | child0 {a b c : Fin 3 → ℤ} : IsLYReachable (a, b, c) → IsLYReachable (lyChild0 a b c)
  /-- Closure under `lyChild1`. -/
  | child1 {a b c : Fin 3 → ℤ} : IsLYReachable (a, b, c) → IsLYReachable (lyChild1 a b c)
  /-- Closure under `lyChild2`. -/
  | child2 {a b c : Fin 3 → ℤ} : IsLYReachable (a, b, c) → IsLYReachable (lyChild2 a b c)

/-- Primitive middle-triangle soul `Int.primVec (a + b + c)` attached to `(a, b, c)`. -/
def lySoul (a b c : Fin 3 → ℤ) : Fin 3 → ℤ := Int.primVec (a + b + c)

lemma lySoul_def (a b c : Fin 3 → ℤ) : lySoul a b c = Int.primVec (a + b + c) := by rfl

private lemma primVec_neg (v : Fin 3 → ℤ) : Int.primVec (-v) = -Int.primVec v := by
  ext i
  rw [Pi.neg_apply, Int.primVec_apply, Pi.neg_apply, Int.primVec_apply, Int.vecGcd_neg]
  obtain ⟨k, hk⟩ := Int.vecGcd_dvd_apply v i
  rcases eq_or_ne (Int.vecGcd v) 0 with h0 | hne
  · simp [h0]
  · have hne' : ((Int.vecGcd v : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    rw [hk, show -(((Int.vecGcd v : ℕ) : ℤ) * k) = ((Int.vecGcd v : ℕ) : ℤ) * (-k) by ring,
      Int.mul_ediv_cancel_left _ hne', Int.mul_ediv_cancel_left _ hne']

/-- Negating `(a, b, c)` negates `lySoul a b c`. -/
@[simp] theorem lySoul_neg (a b c : Fin 3 → ℤ) :
    lySoul (-a) (-b) (-c) = -lySoul a b c := by
  rw [lySoul_def, lySoul_def, show -a + -b + -c = -(a + b + c) by abel, primVec_neg]

/-- Combinatorial `μ`-cube soul predicate: `L` is either a coordinate basis covector `±eᵢ` or the
primitive middle-triangle soul `lySoul a b c` of a Levitt–Yoccoz reachable triple `(a, b, c)`. -/
def IsMuCubeSoul (L : Fin 3 → ℤ) : Prop :=
  (∃ i : Fin 3, L = Pi.single i 1 ∨ L = Pi.single i (-1)) ∨
    (∃ a b c, IsLYReachable (a, b, c) ∧ L = lySoul a b c)

lemma isMuCubeSoul_def (L : Fin 3 → ℤ) :
    IsMuCubeSoul L = ((∃ i : Fin 3, L = Pi.single i 1 ∨ L = Pi.single i (-1)) ∨
      (∃ a b c, IsLYReachable (a, b, c) ∧ L = lySoul a b c)) := by rfl

lemma isMuCubeSoul_iff {L : Fin 3 → ℤ} :
    IsMuCubeSoul L ↔ (∃ i : Fin 3, L = Pi.single i 1 ∨ L = Pi.single i (-1)) ∨
      (∃ a b c, IsLYReachable (a, b, c) ∧ L = lySoul a b c) := by rfl

/-- Negation invariance of `IsLYReachable`: if `(a, b, c)` is reachable, so is `(-a, -b, -c)`. -/
theorem IsLYReachable.neg {a b c : Fin 3 → ℤ} (h : IsLYReachable (a, b, c)) :
    IsLYReachable (-a, -b, -c) := by
  have hgen : ∀ t : (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ), IsLYReachable t →
      IsLYReachable (-t.1, -t.2.1, -t.2.2) := by
    intro t ht
    induction ht with
    | @seed ε hε =>
      have hε' : ∀ i, (-ε) i = 1 ∨ (-ε) i = -1 := fun i ↦ by
        rcases hε i with h1 | h1 <;> simp [h1]
      rw [← lySeed_neg]
      exact IsLYReachable.seed hε'
    | @child0 a' b' c' _ ih =>
      have heq : (-a', -(a' + b'), -(a' + c')) = lyChild0 (-a') (-b') (-c') := by
        rw [lyChild0_def]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext i; simp; ring)
      simp only [lyChild0_def] at ih ⊢; rw [heq]; exact ih.child0
    | @child1 a' b' c' _ ih =>
      have heq : (-b', -(a' + b'), -(b' + c')) = lyChild1 (-a') (-b') (-c') := by
        rw [lyChild1_def]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext i; simp; ring)
      simp only [lyChild1_def] at ih ⊢; rw [heq]; exact ih.child1
    | @child2 a' b' c' _ ih =>
      have heq : (-c', -(a' + c'), -(b' + c')) = lyChild2 (-a') (-b') (-c') := by
        rw [lyChild2_def]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext i; simp; ring)
      simp only [lyChild2_def] at ih ⊢; rw [heq]; exact ih.child2
  exact hgen (a, b, c) h

/-- Negation invariance of `IsMuCubeSoul`. -/
theorem IsMuCubeSoul.neg {L : Fin 3 → ℤ} (h : IsMuCubeSoul L) : IsMuCubeSoul (-L) := by
  rcases h with ⟨i, rfl | rfl⟩ | ⟨a, b, c, hreach, rfl⟩
  · exact Or.inl ⟨i, Or.inr (by ext j; simp [Pi.single_apply]; split_ifs <;> rfl)⟩
  · exact Or.inl ⟨i, Or.inl (by ext j; simp [Pi.single_apply]; split_ifs <;> rfl)⟩
  · exact Or.inr ⟨-a, -b, -c, hreach.neg, (lySoul_neg a b c).symm⟩

@[simp] theorem isMuCubeSoul_neg_iff {L : Fin 3 → ℤ} :
    IsMuCubeSoul (-L) ↔ IsMuCubeSoul L :=
  ⟨fun h ↦ neg_neg L ▸ h.neg, IsMuCubeSoul.neg⟩

private lemma lySoul_eq_of_two_smul {a b c u z : Fin 3 → ℤ}
    (hsum : a + b + c = (2 : ℤ) • u) (hz : u ⬝ᵥ z = 1) : lySoul a b c = u :=
  (Int.eq_smul_primVec_unique (k := 2) (by decide)
    ((Module.isUnimodular_int_pi_iff_exists_dotProduct_eq_one u).mpr ⟨z, hz⟩) hsum).2.symm

/-- Positive witness: `![1, 0, 0]` satisfies `IsMuCubeSoul` with `coordSum = 1`. -/
theorem isMuCubeSoul_e0 : IsMuCubeSoul (![1, 0, 0] : Fin 3 → ℤ) ∧ coordSum ![1, 0, 0] = 1 :=
  ⟨Or.inl ⟨0, Or.inl (by ext i; fin_cases i <;> rfl)⟩, by decide⟩

/-- Positive witness: `lySeed allOnesInt` produces `![1, 1, 1]` with `coordSum = 3`. -/
theorem lySoul_seed_allOnes :
    lySoul ![1, 1, 0] ![1, 0, 1] ![0, 1, 1] = ![1, 1, 1] ∧
      IsMuCubeSoul ![1, 1, 1] ∧ coordSum ![1, 1, 1] = 3 := by
  have hsoul : lySoul ![1, 1, 0] ![1, 0, 1] ![0, 1, 1] = ![1, 1, 1] :=
    lySoul_eq_of_two_smul (z := ![1, 0, 0]) (by ext i; fin_cases i <;> decide) (by decide)
  have hreach : IsLYReachable (![1, 1, 0], ![1, 0, 1], ![0, 1, 1]) := by
    rw [← lySeed_allOnes]; exact IsLYReachable.seed fun _ ↦ Or.inl rfl
  exact ⟨hsoul, Or.inr ⟨_, _, _, hreach, hsoul.symm⟩, by decide⟩

/-- Positive witness: depth-`1` child `((1,1,0), (2,1,1), (1,2,1))` produces `![2, 2, 1]` with
`coordSum = 5`. -/
theorem lySoul_depth1 :
    lySoul ![1, 1, 0] ![2, 1, 1] ![1, 2, 1] = ![2, 2, 1] ∧
      IsMuCubeSoul ![2, 2, 1] ∧ coordSum ![2, 2, 1] = 5 := by
  have hsoul : lySoul ![1, 1, 0] ![2, 1, 1] ![1, 2, 1] = ![2, 2, 1] :=
    lySoul_eq_of_two_smul (z := ![0, 0, 1]) (by ext i; fin_cases i <;> decide) (by decide)
  have hseed : IsLYReachable (![1, 1, 0], ![1, 0, 1], ![0, 1, 1]) := by
    rw [← lySeed_allOnes]; exact IsLYReachable.seed fun _ ↦ Or.inl rfl
  have hchild : IsLYReachable (![1, 1, 0], ![2, 1, 1], ![1, 2, 1]) := by
    have heq : lyChild0 ![1, 1, 0] ![1, 0, 1] ![0, 1, 1] =
        (![1, 1, 0], ![2, 1, 1], ![1, 2, 1]) := by
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> decide)
    rw [← heq]; exact hseed.child0
  exact ⟨hsoul, Or.inr ⟨_, _, _, hchild, hsoul.symm⟩, by decide⟩

/-- Positive witness: sign-variant seed `lySeed ![1, -1, 1]` produces `![1, -1, 1]` with
`coordSum = 1`. -/
theorem lySoul_sign_variant :
    lySoul ![1, -1, 0] ![1, 0, 1] ![0, -1, 1] = ![1, -1, 1] ∧
      IsMuCubeSoul ![1, -1, 1] ∧ coordSum ![1, -1, 1] = 1 := by
  have hsoul : lySoul ![1, -1, 0] ![1, 0, 1] ![0, -1, 1] = ![1, -1, 1] :=
    lySoul_eq_of_two_smul (z := ![1, 0, 0]) (by ext i; fin_cases i <;> decide) (by decide)
  have hseed : IsLYReachable (![1, -1, 0], ![1, 0, 1], ![0, -1, 1]) := by
    have heq : lySeed ![1, -1, 1] = (![1, -1, 0], ![1, 0, 1], ![0, -1, 1]) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> rfl)
    rw [← heq]; exact IsLYReachable.seed fun i ↦ by fin_cases i <;> decide
  exact ⟨hsoul, Or.inr ⟨_, _, _, hseed, hsoul.symm⟩, by decide⟩

end LevittYoccoz

end PaperLib.Dynamics
