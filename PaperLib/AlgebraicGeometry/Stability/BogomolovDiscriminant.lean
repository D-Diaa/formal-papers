module

public import PaperLib.AlgebraicGeometry.Stability.HarderNarasimhan
public import PaperLib.AlgebraicGeometry.K3Surface.Severi
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarized Surface Harder–Narasimhan Polygons and Bogomolov Discriminant Expansions

This module develops the foundational stability and discriminant calculus for torsion-free sheaves
and numerical bundle packages on a smooth projective surface polarized by a nef-big class `H`
(`H^2 > 0`) satisfying the algebraic Hodge index condition `B.HasHodgeIndexAt H`, following
Huybrechts–Lehn and Langer.

## Main Definitions

- `AlgebraicGeometry.LangerFrobeniusStability.surfacePolarizedDegree`: the `H`-polarized degree
  `B H c₁` of a Néron–Severi class `c₁`.
- `AlgebraicGeometry.LangerFrobeniusStability.surfacePolarizedSlope`: the polarized slope
  `μ_H(r, c₁) = (B H c₁ : ℚ) / r`.
- `AlgebraicGeometry.LangerFrobeniusStability.hnStepRank`, `hnStepSlope`, `hnMaxSlope`,
  `hnMinSlope`: rank, slope, maximal slope, and minimal slope invariants of a Harder–Narasimhan
  filtration on a modular rank/degree lattice.
- `AlgebraicGeometry.LangerFrobeniusStability.hnPolygon`: the piecewise-linear Harder–Narasimhan
  polygon defined as the lower envelope of supporting affine lines through the filtration steps.
- `AlgebraicGeometry.LangerFrobeniusStability.surfaceBogomolovDisc`: the Bogomolov discriminant
  `Δ_B(r, c₁, c₂) = 2 r c₂ - (r - 1) B c₁ c₁`.
- `AlgebraicGeometry.LangerFrobeniusStability.twistedSurfaceSecondChern` and
  `whitneySecondChern`: numerical Chern-class formulas for line-bundle twists and finite
  filtrations.

## Main Results

- `slopeFunction_seesaw_exactSequence`: convex-combination and trichotomy seesaw identities for
  polarized slopes across short exact sequences.
- `harderNarasimhanFiltration_existsUnique`: existence and uniqueness of the Harder–Narasimhan
  filtration on a modular rank lattice with bounded polarized degree.
- `isHarderNarasimhanFiltration_map_orderIso`, `hn_hom_vanishing_of_minSlope_gt_maxSlope`, and
  `hn_filtration_compatibility`: transport, Hom-vanishing, and filtration functoriality.
- `hnPolygon_concaveOn`, `hnPolygon_at_vertex`, `hnPolygon_linear_on_segment`, and
  `deg_le_hnPolygon`: concavity, exact vertex interpolation, and upper-envelope dominance of the
  Harder–Narasimhan polygon.
- `bogomolovDiscriminant_twistInvariant_hn`: line-bundle twist invariance of the Bogomolov
  discriminant together with the exact Hodge-index orthogonal expansion relating `Δ(E) / r` to
  `∑ Δ(gr_i) / r_i` and the pairwise slope differences `μ_i - μ_j`, plus the Hodge-index and
  Bhatia–Davis lower bounds.
- Concrete non-degenerate witnesses on the hyperbolic lattice `ℤ × ℤ` equipped with
  `LinearMap.BilinForm.polarizedRankTwoForm 1`.

## References

- D. Huybrechts and M. Lehn, *The Geometry of Moduli Spaces of Sheaves*, 2nd ed., Cambridge Univ.
  Press, 2010, Chapters 1 and 3.
- A. Langer, *Semistable sheaves in positive characteristic*, Ann. of Math. (2) 159 (2004),
  251–276.
-/

namespace AlgebraicGeometry.LangerFrobeniusStability

open scoped BigOperators

public section

/-! ### Polarized Surface Degree, Slope, and Seesaw Property -/

section PolarizedSlope

variable {N : Type*} [AddCommGroup N] [Module ℤ N]

/-- The polarized degree `c₁ · H = B(H, c₁)` of a first Chern class `c₁ : N` with respect to an
intersection form `B` and polarization class `H`. -/
def surfacePolarizedDegree (B : LinearMap.BilinForm ℤ N) (H c₁ : N) : ℤ := B H c₁

/-- Definitional unfolding of `surfacePolarizedDegree`. -/
theorem surfacePolarizedDegree_def (B : LinearMap.BilinForm ℤ N) (H c₁ : N) :
    surfacePolarizedDegree B H c₁ = B H c₁ := by rfl

@[simp, grind =] theorem surfacePolarizedDegree_zero (B : LinearMap.BilinForm ℤ N) (H : N) :
    surfacePolarizedDegree B H 0 = 0 := by simp [surfacePolarizedDegree]

@[simp, grind =] theorem surfacePolarizedDegree_add (B : LinearMap.BilinForm ℤ N) (H c₁ c₂ : N) :
    surfacePolarizedDegree B H (c₁ + c₂) =
      surfacePolarizedDegree B H c₁ + surfacePolarizedDegree B H c₂ := by
  simp [surfacePolarizedDegree]

@[simp, grind =] theorem surfacePolarizedDegree_neg (B : LinearMap.BilinForm ℤ N) (H c₁ : N) :
    surfacePolarizedDegree B H (-c₁) = -surfacePolarizedDegree B H c₁ := by
  simp [surfacePolarizedDegree]

@[simp, grind =] theorem surfacePolarizedDegree_sub (B : LinearMap.BilinForm ℤ N) (H c₁ c₂ : N) :
    surfacePolarizedDegree B H (c₁ - c₂) =
      surfacePolarizedDegree B H c₁ - surfacePolarizedDegree B H c₂ := by
  simp [surfacePolarizedDegree]

@[simp, grind =] theorem surfacePolarizedDegree_zsmul (B : LinearMap.BilinForm ℤ N)
    (H c₁ : N) (n : ℤ) :
    surfacePolarizedDegree B H (n • c₁) = n * surfacePolarizedDegree B H c₁ := by
  simp [surfacePolarizedDegree]

@[simp, grind =] theorem surfacePolarizedDegree_nsmul (B : LinearMap.BilinForm ℤ N)
    (H c₁ : N) (n : ℕ) :
    surfacePolarizedDegree B H (n • c₁) = (n : ℤ) * surfacePolarizedDegree B H c₁ := by
  simp [surfacePolarizedDegree]

/-- The polarized slope `μ_H(r, c₁) = (c₁ · H) / r` in `ℚ`. -/
def surfacePolarizedSlope (B : LinearMap.BilinForm ℤ N) (H : N) (r : ℕ) (c₁ : N) : ℚ :=
  (surfacePolarizedDegree B H c₁ : ℚ) / (r : ℚ)

/-- Definitional unfolding of `surfacePolarizedSlope`. -/
theorem surfacePolarizedSlope_def (B : LinearMap.BilinForm ℤ N) (H : N) (r : ℕ) (c₁ : N) :
    surfacePolarizedSlope B H r c₁ = (B H c₁ : ℚ) / (r : ℚ) := by rfl

@[simp, grind =] theorem surfacePolarizedSlope_zero_rank (B : LinearMap.BilinForm ℤ N)
    (H c₁ : N) : surfacePolarizedSlope B H 0 c₁ = 0 := by simp [surfacePolarizedSlope]

@[simp, grind =] theorem surfacePolarizedSlope_zero_class (B : LinearMap.BilinForm ℤ N)
    (H : N) (r : ℕ) : surfacePolarizedSlope B H r 0 = 0 := by simp [surfacePolarizedSlope]

/-- Twisting a rank-`r` class `c₁` by a line bundle `L` shifts its polarized slope by `L · H`. -/
theorem surfacePolarizedSlope_twist (B : LinearMap.BilinForm ℤ N) (H c₁ L : N) {r : ℕ}
    (hr : 0 < r) :
    surfacePolarizedSlope B H r (c₁ + (r : ℤ) • L) =
      surfacePolarizedSlope B H r c₁ + (B H L : ℚ) := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [surfacePolarizedSlope_def, map_add, map_zsmul, zsmul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_natCast]
  field_simp [hr0]

/-- **Seesaw Property for Polarized Slopes on Exact Sequences.**
For an exact sequence with positive ranks `r₁, r₂` (`r = r₁ + r₂`) and additive first Chern
classes `c₁ = c₁' + c₁''`, the middle slope is the rank-weighted convex combination of the outer
slopes, lies between their minimum and maximum, and obeys all three seesaw equivalences (`≤`, `<`,
and `=`). -/
theorem slopeFunction_seesaw_exactSequence (B : LinearMap.BilinForm ℤ N) (H : N)
    {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (c₁' c₁'' : N) :
    let μ₁ := surfacePolarizedSlope B H r₁ c₁'
    let μ₂ := surfacePolarizedSlope B H r₂ c₁''
    let μ := surfacePolarizedSlope B H (r₁ + r₂) (c₁' + c₁'')
    μ = ((r₁ : ℚ) / ((r₁ + r₂ : ℕ) : ℚ)) * μ₁ +
          ((r₂ : ℚ) / ((r₁ + r₂ : ℕ) : ℚ)) * μ₂ ∧
      (μ₁ ≤ μ ↔ μ ≤ μ₂) ∧
      (μ₁ < μ ↔ μ < μ₂) ∧
      (μ₁ = μ ↔ μ = μ₂) ∧
      min μ₁ μ₂ ≤ μ ∧ μ ≤ max μ₁ μ₂ := by
  intro μ₁ μ₂ μ
  have hr₁_pos : (0 : ℚ) < r₁ := Nat.cast_pos.mpr hr₁
  have hr₂_pos : (0 : ℚ) < r₂ := Nat.cast_pos.mpr hr₂
  have hr_pos : (0 : ℚ) < (r₁ + r₂ : ℕ) := Nat.cast_pos.mpr (Nat.add_pos_left hr₁ r₂)
  have hr₁_ne : (r₁ : ℚ) ≠ 0 := hr₁_pos.ne'
  have hr₂_ne : (r₂ : ℚ) ≠ 0 := hr₂_pos.ne'
  have hr_ne : ((r₁ + r₂ : ℕ) : ℚ) ≠ 0 := hr_pos.ne'
  have hconvex :
      μ = ((r₁ : ℚ) / ((r₁ + r₂ : ℕ) : ℚ)) * μ₁ +
            ((r₂ : ℚ) / ((r₁ + r₂ : ℕ) : ℚ)) * μ₂ := by
    simp only [μ, μ₁, μ₂, surfacePolarizedSlope_def, map_add, Int.cast_add]
    field_simp [hr₁_ne, hr₂_ne, hr_ne]
  have hsum : ((r₁ : ℚ) + r₂) * μ = (r₁ : ℚ) * μ₁ + (r₂ : ℚ) * μ₂ := by
    have h1 := congrArg (fun x : ℚ ↦ ((r₁ + r₂ : ℕ) : ℚ) * x) hconvex
    have hcast : ((r₁ + r₂ : ℕ) : ℚ) = (r₁ : ℚ) + r₂ := Nat.cast_add r₁ r₂
    rw [hcast] at h1
    field_simp [hr_ne] at h1
    linarith
  have hdiff : (r₁ : ℚ) * (μ - μ₁) = (r₂ : ℚ) * (μ₂ - μ) := by linarith
  refine ⟨hconvex, ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩, ?_, ?_⟩
  · rcases le_total μ₁ μ₂ with h12 | h21
    · rw [min_eq_left h12]; nlinarith
    · rw [min_eq_right h21]; nlinarith
  · rcases le_total μ₁ μ₂ with h12 | h21
    · rw [max_eq_right h12]; nlinarith
    · rw [max_eq_left h21]; nlinarith

end PolarizedSlope

/-! ### Harder–Narasimhan Filtration: Existence, Uniqueness, Slopes, and Functoriality -/

section HarderNarasimhan

/-- **Existence and Uniqueness of the Polarized Harder–Narasimhan Filtration.**
Given a bounded lattice `L` of saturated subobjects equipped with a modular rank `rk : L → ℕ` and
first Chern class `c₁ : L → N` whose `H`-polarized degree `x ↦ B(H, c₁(x))` is concave and
bounded above on each rank stratum, there exists a unique Harder–Narasimhan filtration
`0 = E_0 ⊂ E_1 ⊂ ⋯ ⊂ E_m = E`. -/
theorem harderNarasimhanFiltration_existsUnique
    {L N : Type*} [Lattice L] [BoundedOrder L] [AddCommGroup N] [Module ℤ N]
    (B : LinearMap.BilinForm ℤ N) (H : N) (rk : L → ℕ) (c₁ : L → N)
    [Order.IsModularRank rk]
    [Order.IsConcaveDegree (fun x : L ↦ surfacePolarizedDegree B H (c₁ x))]
    (hbdd : ∀ r, 1 ≤ r → r ≤ rk ⊤ →
      BddAbove ((fun x : L ↦ surfacePolarizedDegree B H (c₁ x)) '' {x : L | rk x = r})) :
    ∃! f : LTSeries L,
      Order.IsHarderNarasimhanFiltration rk (fun x : L ↦ surfacePolarizedDegree B H (c₁ x)) f :=
  Order.existsUnique_isHarderNarasimhanFiltration_int_of_bddAbove hbdd

/-- The rank `rk(f_{i+1}) - rk(f_i)` of the `i`-th graded piece of a filtration `f`. -/
def hnStepRank {L : Type*} [Preorder L] (rk : L → ℕ) (f : LTSeries L) (i : Fin f.length) : ℕ :=
  rk (f i.succ) - rk (f i.castSucc)

/-- Definitional unfolding of `hnStepRank`. -/
theorem hnStepRank_def {L : Type*} [Preorder L] (rk : L → ℕ) (f : LTSeries L) (i : Fin f.length) :
    hnStepRank rk f i = rk (f i.succ) - rk (f i.castSucc) := by rfl

/-- Every graded piece of a strictly increasing filtration has strictly positive rank. -/
theorem hnStepRank_pos {L : Type*} [Lattice L] [BoundedOrder L] (rk : L → ℕ)
    [Order.IsModularRank rk] (f : LTSeries L) (i : Fin f.length) :
    0 < hnStepRank rk f i := by
  have hlt : f i.castSucc < f i.succ := f.strictMono Fin.castSucc_lt_succ
  exact Nat.sub_pos_of_lt (Order.IsModularRank.strictMono hlt)

private theorem sum_fin_sub_telescope {R : Type*} [AddCommGroup R] :
    ∀ {n : ℕ} (g : Fin (n + 1) → R),
      ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc) =
        g (Fin.last n).castSucc - g 0 := by
      have ih := sum_fin_sub_telescope (fun i : Fin (n + 1) ↦ g i.castSucc)
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using ih
    rw [h1]
    change (g (Fin.last n).castSucc - g 0) + (g (Fin.last (n + 1)) - g (Fin.last n).castSucc) =
      g (Fin.last (n + 1)) - g 0
    abel

/-- The sum of the step ranks along a filtration from `⊥` to `⊤` equals `rk ⊤`. -/
theorem sum_hnStepRank {L : Type*} [Lattice L] [BoundedOrder L] (rk : L → ℕ)
    [Order.IsModularRank rk] {f : LTSeries L} (hbot : f.head = ⊥) (htop : f.last = ⊤) :
    ∑ i : Fin f.length, hnStepRank rk f i = rk ⊤ := by
  have hZ : ((∑ i : Fin f.length, hnStepRank rk f i : ℕ) : ℤ) = (rk ⊤ : ℤ) := by
    rw [Nat.cast_sum]
    have hpt : ∀ i : Fin f.length,
        (hnStepRank rk f i : ℤ) = (rk (f i.succ) : ℤ) - (rk (f i.castSucc) : ℤ) := fun i ↦ by
      have hle : rk (f i.castSucc) ≤ rk (f i.succ) :=
        Order.IsModularRank.monotone (f.strictMono.monotone (Fin.castSucc_le_succ i))
      simp [hnStepRank, Nat.cast_sub hle]
    simp_rw [hpt]
    rw [sum_fin_sub_telescope (fun k ↦ (rk (f k) : ℤ))]
    have h0 : f 0 = ⊥ := hbot
    have hlast : f (Fin.last f.length) = ⊤ := htop
    rw [h0, hlast, Order.IsModularRank.rk_bot (rk := rk), Nat.cast_zero, sub_zero]
  exact Int.ofNat.inj hZ

/-- The rational slope `(deg(f_{i+1}) - deg(f_i)) / (rk(f_{i+1}) - rk(f_i))` of the `i`-th graded
piece of a filtration `f`. -/
def hnStepSlope {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (i : Fin f.length) : ℚ :=
  ((deg (f i.succ) - deg (f i.castSucc) : ℤ) : ℚ) / (hnStepRank rk f i : ℚ)

/-- Definitional unfolding of `hnStepSlope`. -/
theorem hnStepSlope_def {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (i : Fin f.length) :
    hnStepSlope rk deg f i =
      ((deg (f i.succ) - deg (f i.castSucc) : ℤ) : ℚ) /
        ((rk (f i.succ) - rk (f i.castSucc) : ℕ) : ℚ) := by rfl

/-- Relating `hnStepSlope` to `Order.relLatticeSlope`. -/
theorem hnStepSlope_eq_relLatticeSlope {L : Type*} [Lattice L] [BoundedOrder L]
    (rk : L → ℕ) (deg : L → ℤ) [Order.IsModularRank rk] (f : LTSeries L) (i : Fin f.length) :
    hnStepSlope rk deg f i =
      Order.relLatticeSlope rk (fun x ↦ (deg x : ℚ)) (f i.castSucc) (f i.succ) := by
  have hle : rk (f i.castSucc) ≤ rk (f i.succ) :=
    Order.IsModularRank.monotone (f.strictMono.monotone (Fin.castSucc_le_succ i))
  simp only [hnStepSlope_def, Order.relLatticeSlope_def, Int.cast_sub, Nat.cast_sub hle]

/-- Along any Harder–Narasimhan filtration, the graded-piece slopes are strictly decreasing:
`μ_0 > μ_1 > ⋯ > μ_{m-1}`. -/
theorem strictAnti_hnStepSlope {L : Type*} [Lattice L] [BoundedOrder L]
    {rk : L → ℕ} {deg : L → ℤ} [Order.IsModularRank rk] {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f) :
    StrictAnti (hnStepSlope rk deg f) := by
  intro i j hij
  have hdet : 0 < Order.relSlopeDet rk deg (f i.castSucc) (f i.succ)
      (f j.castSucc) (f j.succ) := hf.2.2.2 i j hij
  have hri : rk (f i.castSucc) < rk (f i.succ) :=
    Order.IsModularRank.strictMono (f.strictMono Fin.castSucc_lt_succ)
  have hrj : rk (f j.castSucc) < rk (f j.succ) :=
    Order.IsModularRank.strictMono (f.strictMono Fin.castSucc_lt_succ)
  have hri_pos : (0 : ℚ) < (rk (f i.succ) : ℚ) - (rk (f i.castSucc) : ℚ) := by
    have : (rk (f i.castSucc) : ℚ) < (rk (f i.succ) : ℚ) := Nat.cast_lt.mpr hri
    linarith
  have hrj_pos : (0 : ℚ) < (rk (f j.succ) : ℚ) - (rk (f j.castSucc) : ℚ) := by
    have : (rk (f j.castSucc) : ℚ) < (rk (f j.succ) : ℚ) := Nat.cast_lt.mpr hrj
    linarith
  rw [hnStepSlope_eq_relLatticeSlope, hnStepSlope_eq_relLatticeSlope,
    Order.relLatticeSlope_def, Order.relLatticeSlope_def, div_lt_div_iff₀ hrj_pos hri_pos]
  have hdetQ : (0 : ℚ) < ((Order.relSlopeDet rk deg (f i.castSucc) (f i.succ)
      (f j.castSucc) (f j.succ) : ℤ) : ℚ) := Int.cast_pos.mpr hdet
  simp only [Order.relSlopeDet_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hdetQ
  linarith

/-- Rank-weighted sum of graded-piece slopes along a filtration equals the total degree. -/
theorem sum_hnStepRank_mul_hnStepSlope {L : Type*} [Lattice L] [BoundedOrder L]
    (rk : L → ℕ) (deg : L → ℤ) [Order.IsModularRank rk] [Order.IsConcaveDegree deg]
    {f : LTSeries L} (hbot : f.head = ⊥) (htop : f.last = ⊤) :
    ∑ i : Fin f.length, (hnStepRank rk f i : ℚ) * hnStepSlope rk deg f i = (deg ⊤ : ℚ) := by
  have hterm : ∀ i : Fin f.length,
      (hnStepRank rk f i : ℚ) * hnStepSlope rk deg f i =
        (deg (f i.succ) : ℚ) - (deg (f i.castSucc) : ℚ) := fun i ↦ by
    have hpos : (hnStepRank rk f i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hnStepRank_pos rk f i).ne'
    simp only [hnStepSlope, Int.cast_sub]
    field_simp [hpos]
  simp_rw [hterm]
  rw [sum_fin_sub_telescope (fun k ↦ (deg (f k) : ℚ))]
  have h0 : f 0 = ⊥ := hbot
  have hlast : f (Fin.last f.length) = ⊤ := htop
  rw [h0, hlast, Order.IsConcaveDegree.deg_bot (deg := deg), Int.cast_zero, sub_zero]

/-- Every Harder–Narasimhan filtration of a nontrivial lattice has positive length. -/
theorem hnLength_pos {L : Type*} [PartialOrder L] [BoundedOrder L] [Nontrivial L]
    {rk : L → ℕ} {deg : L → ℤ} {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f) :
    0 < f.length := by
  by_contra h0
  have hlen : f.length = 0 := Nat.eq_zero_of_not_pos h0
  have hbot : f ⟨0, Nat.zero_lt_succ _⟩ = ⊥ := hf.1
  have htop : f ⟨f.length, Nat.lt_succ_self _⟩ = ⊤ := hf.2.1
  have hidx : (⟨0, Nat.zero_lt_succ _⟩ : Fin (f.length + 1)) =
      ⟨f.length, Nat.lt_succ_self _⟩ := Fin.ext hlen.symm
  rw [hidx, htop] at hbot
  exact bot_ne_top hbot.symm

/-- The maximal slope `μ_max = μ_0` of a positive-length filtration `f`. -/
def hnMaxSlope {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (hf : 0 < f.length) : ℚ :=
  hnStepSlope rk deg f ⟨0, hf⟩

/-- Definitional unfolding of `hnMaxSlope`. -/
theorem hnMaxSlope_def {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (hf : 0 < f.length) :
    hnMaxSlope rk deg f hf = hnStepSlope rk deg f ⟨0, hf⟩ := by rfl

/-- The minimal slope `μ_min = μ_{m-1}` of a positive-length filtration `f`. -/
def hnMinSlope {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (hf : 0 < f.length) : ℚ :=
  hnStepSlope rk deg f ⟨f.length - 1, Nat.sub_lt hf Nat.zero_lt_one⟩

/-- Definitional unfolding of `hnMinSlope`. -/
theorem hnMinSlope_def {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (hf : 0 < f.length) :
    hnMinSlope rk deg f hf =
      hnStepSlope rk deg f ⟨f.length - 1, Nat.sub_lt hf Nat.zero_lt_one⟩ := by rfl

/-- Every graded-piece slope of a Harder–Narasimhan filtration lies in `[μ_min, μ_max]`. -/
theorem hnMinSlope_le_hnStepSlope_le_hnMaxSlope {L : Type*} [Lattice L] [BoundedOrder L]
    {rk : L → ℕ} {deg : L → ℤ} [Order.IsModularRank rk] {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f) (hpos : 0 < f.length)
    (i : Fin f.length) :
    hnMinSlope rk deg f hpos ≤ hnStepSlope rk deg f i ∧
      hnStepSlope rk deg f i ≤ hnMaxSlope rk deg f hpos := by
  have hanti := (strictAnti_hnStepSlope hf).antitone
  exact ⟨hanti (show i ≤ ⟨f.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ from
    Nat.le_sub_one_of_lt i.2), hanti (show (⟨0, hpos⟩ : Fin f.length) ≤ i from Nat.zero_le _)⟩

/-- The total slope `μ(⊤) = deg(⊤) / rk(⊤)` lies in `[μ_min, μ_max]`. -/
theorem hnMinSlope_le_totalSlope_le_hnMaxSlope {L : Type*} [Lattice L] [BoundedOrder L]
    [Nontrivial L] {rk : L → ℕ} {deg : L → ℤ} {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f)
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg] :
    let hpos := hnLength_pos hf
    hnMinSlope rk deg f hpos ≤ Order.latticeSlope rk (fun x ↦ (deg x : ℚ)) ⊤ ∧
      Order.latticeSlope rk (fun x ↦ (deg x : ℚ)) ⊤ ≤ hnMaxSlope rk deg f hpos := by
  intro hpos
  have hrk_pos : (0 : ℚ) < (rk ⊤ : ℚ) :=
    Nat.cast_pos.mpr ((Order.IsModularRank.rk_pos_iff (rk := rk)).mpr bot_lt_top)
  have hsum_rk : ∑ i : Fin f.length, (hnStepRank rk f i : ℚ) = (rk ⊤ : ℚ) := by
    exact_mod_cast sum_hnStepRank rk hf.1 hf.2.1
  have hsum_deg := sum_hnStepRank_mul_hnStepSlope rk deg hf.1 hf.2.1
  rw [Order.latticeSlope_def, le_div_iff₀ hrk_pos, div_le_iff₀ hrk_pos]
  constructor
  · calc hnMinSlope rk deg f hpos * (rk ⊤ : ℚ)
        = ∑ i : Fin f.length, (hnStepRank rk f i : ℚ) * hnMinSlope rk deg f hpos := by
            rw [← Finset.sum_mul, hsum_rk, mul_comm]
      _ ≤ ∑ i : Fin f.length, (hnStepRank rk f i : ℚ) * hnStepSlope rk deg f i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (hnMinSlope_le_hnStepSlope_le_hnMaxSlope hf hpos i).1 (Nat.cast_nonneg _)
      _ = (deg ⊤ : ℚ) := hsum_deg
  · calc (deg ⊤ : ℚ)
        = ∑ i : Fin f.length, (hnStepRank rk f i : ℚ) * hnStepSlope rk deg f i := hsum_deg.symm
      _ ≤ ∑ i : Fin f.length, (hnStepRank rk f i : ℚ) * hnMaxSlope rk deg f hpos :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (hnMinSlope_le_hnStepSlope_le_hnMaxSlope hf hpos i).2 (Nat.cast_nonneg _)
      _ = hnMaxSlope rk deg f hpos * (rk ⊤ : ℚ) := by
            rw [← Finset.sum_mul, hsum_rk, mul_comm]

/-- Every nonzero subobject `x > ⊥` has slope bounded above by `μ_max`. -/
theorem latticeSlope_le_hnMaxSlope {L : Type*} [Lattice L] [BoundedOrder L] [Nontrivial L]
    {rk : L → ℕ} {deg : L → ℤ} {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f)
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg]
    {x : L} (hx : ⊥ < x) :
    Order.latticeSlope rk (fun z ↦ (deg z : ℚ)) x ≤ hnMaxSlope rk deg f (hnLength_pos hf) := by
  have hpos := hnLength_pos hf
  have hdet := hf.deg_sub_mul_rk_sub_le ⟨0, hpos⟩ x
  have h0 : f (⟨0, hpos⟩ : Fin f.length).castSucc = ⊥ := hf.1
  rw [h0, Order.IsConcaveDegree.deg_bot (deg := deg), Order.IsModularRank.rk_bot (rk := rk),
    sub_zero, Nat.cast_zero, sub_zero, sub_zero, sub_zero] at hdet
  have hrx_pos : (0 : ℚ) < (rk x : ℚ) :=
    Nat.cast_pos.mpr ((Order.IsModularRank.rk_pos_iff (rk := rk)).mpr hx)
  have hr1_pos : (0 : ℚ) < (hnStepRank rk f ⟨0, hpos⟩ : ℚ) :=
    Nat.cast_pos.mpr (hnStepRank_pos rk f ⟨0, hpos⟩)
  rw [Order.latticeSlope_def, hnMaxSlope_def, hnStepSlope, div_le_div_iff₀ hrx_pos hr1_pos]
  have hdetQ : ((deg x : ℚ) * (rk (f (⟨0, hpos⟩ : Fin f.length).succ) : ℚ)) ≤
      (deg (f (⟨0, hpos⟩ : Fin f.length).succ) : ℚ) * (rk x : ℚ) := by
    exact_mod_cast hdet
  have hstep_rk : (hnStepRank rk f ⟨0, hpos⟩ : ℚ) =
      (rk (f (⟨0, hpos⟩ : Fin f.length).succ) : ℚ) := by
    rw [hnStepRank_def, h0, Order.IsModularRank.rk_bot (rk := rk), Nat.sub_zero]
  rw [hstep_rk, h0, Order.IsConcaveDegree.deg_bot (deg := deg), sub_zero]
  simpa using hdetQ

/-- Every proper quotient `⊤ / x` (`x < ⊤`) has slope bounded below by `μ_min`. -/
theorem hnMinSlope_le_quotientSlope {L : Type*} [Lattice L] [BoundedOrder L] [Nontrivial L]
    {rk : L → ℕ} {deg : L → ℤ} {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f)
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg]
    {x : L} (hx : x < ⊤) :
    hnMinSlope rk deg f (hnLength_pos hf) ≤
      Order.relLatticeSlope rk (fun z ↦ (deg z : ℚ)) x ⊤ := by
  have hpos := hnLength_pos hf
  let lastIdx : Fin f.length := ⟨f.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  have hdet := hf.deg_sub_mul_rk_sub_le lastIdx x
  have hlast : f lastIdx.succ = ⊤ := by
    have hidx : lastIdx.succ = Fin.last f.length := by ext; simp [lastIdx]; omega
    rw [hidx]; exact hf.2.1
  rw [hlast] at hdet
  have hrx_lt : rk x < rk ⊤ := Order.IsModularRank.strictMono hx
  have hrx_pos : (0 : ℚ) < (rk ⊤ : ℚ) - (rk x : ℚ) := by
    have : (rk x : ℚ) < (rk ⊤ : ℚ) := Nat.cast_lt.mpr hrx_lt
    linarith
  have hrk_last : rk (f lastIdx.castSucc) < rk ⊤ := by
    rw [← hlast]; exact Order.IsModularRank.strictMono (f.strictMono Fin.castSucc_lt_succ)
  have hr_last_pos : (0 : ℚ) < (rk ⊤ : ℚ) - (rk (f lastIdx.castSucc) : ℚ) := by
    have : (rk (f lastIdx.castSucc) : ℚ) < (rk ⊤ : ℚ) := Nat.cast_lt.mpr hrk_last
    linarith
  rw [hnMinSlope_def, hnStepSlope_eq_relLatticeSlope, hlast, Order.relLatticeSlope_def,
    Order.relLatticeSlope_def, div_le_div_iff₀ hr_last_pos hrx_pos]
  have hdetQ :
      ((deg x : ℚ) - (deg (f lastIdx.castSucc) : ℚ)) *
          ((rk ⊤ : ℚ) - (rk (f lastIdx.castSucc) : ℚ)) ≤
        ((deg ⊤ : ℚ) - (deg (f lastIdx.castSucc) : ℚ)) *
          ((rk x : ℚ) - (rk (f lastIdx.castSucc) : ℚ)) := by
    exact_mod_cast hdet
  nlinarith

/-- A lattice is semistable if and only if its Harder–Narasimhan filtration has `μ_max = μ_min`. -/
theorem isLatticeSemistable_iff_hnMaxSlope_eq_hnMinSlope
    {L : Type*} [Lattice L] [BoundedOrder L] [Nontrivial L]
    {rk : L → ℕ} {deg : L → ℤ} {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f)
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg] :
    Order.IsLatticeSemistable rk deg ↔
      hnMaxSlope rk deg f (hnLength_pos hf) = hnMinSlope rk deg f (hnLength_pos hf) := by
  have hpos := hnLength_pos hf
  constructor
  · intro hss
    have hlen1 : f.length = 1 := by
      by_contra hne
      have h0_lt : (⟨0, hpos⟩ : Fin f.length) <
          ⟨f.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by
        simp [Fin.lt_def]; omega
      have hstrict : hnMinSlope rk deg f hpos < hnMaxSlope rk deg f hpos :=
        strictAnti_hnStepSlope hf h0_lt
      have h0 : f (⟨0, hpos⟩ : Fin f.length).castSucc = ⊥ := hf.1
      have hbot_lt_1 : ⊥ < f (⟨0, hpos⟩ : Fin f.length).succ := by
        rw [← h0]; exact f.strictMono Fin.castSucc_lt_succ
      have hle_max : hnMaxSlope rk deg f hpos ≤
          Order.latticeSlope rk (fun z ↦ (deg z : ℚ)) ⊤ := by
        have hsd := (Order.isLatticeSemistable_iff_slopeDet.mp hss).2
          (f (⟨0, hpos⟩ : Fin f.length).succ)
        have hrx : (0 : ℚ) < (rk (f (⟨0, hpos⟩ : Fin f.length).succ) : ℚ) :=
          Nat.cast_pos.mpr ((Order.IsModularRank.rk_pos_iff (rk := rk)).mpr hbot_lt_1)
        have hrt : (0 : ℚ) < (rk ⊤ : ℚ) :=
          Nat.cast_pos.mpr ((Order.IsModularRank.rk_pos_iff (rk := rk)).mpr bot_lt_top)
        rw [hnMaxSlope_def, hnStepSlope_def, h0, Order.IsConcaveDegree.deg_bot (deg := deg),
          Order.IsModularRank.rk_bot (rk := rk), sub_zero, Nat.sub_zero,
          Order.latticeSlope_def, div_le_div_iff₀ hrx hrt]
        have hsdQ : (deg (f (⟨0, hpos⟩ : Fin f.length).succ) : ℚ) * (rk ⊤ : ℚ) -
            (deg ⊤ : ℚ) * (rk (f (⟨0, hpos⟩ : Fin f.length).succ) : ℚ) ≤ 0 := by
          exact_mod_cast hsd
        linarith
      have hmax_eq : hnMaxSlope rk deg f hpos = Order.latticeSlope rk (fun z ↦ (deg z : ℚ)) ⊤ :=
        le_antisymm hle_max (hnMinSlope_le_totalSlope_le_hnMaxSlope hf).2
      have hsum_deg := sum_hnStepRank_mul_hnStepSlope rk deg hf.1 hf.2.1
      have hsum_rk : ∑ i : Fin f.length, (hnStepRank rk f i : ℚ) = (rk ⊤ : ℚ) := by
        exact_mod_cast sum_hnStepRank rk hf.1 hf.2.1
      have hlt_sum : ∑ i : Fin f.length, (hnStepRank rk f i : ℚ) * hnStepSlope rk deg f i <
          ∑ i : Fin f.length, (hnStepRank rk f i : ℚ) * hnMaxSlope rk deg f hpos := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_)
          ⟨⟨f.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩, Finset.mem_univ _, ?_⟩
        · exact mul_le_mul_of_nonneg_left
            (hnMinSlope_le_hnStepSlope_le_hnMaxSlope hf hpos i).2 (Nat.cast_nonneg _)
        · exact mul_lt_mul_of_pos_left hstrict (Nat.cast_pos.mpr (hnStepRank_pos rk f _))
      rw [hsum_deg, ← Finset.sum_mul, hsum_rk, hmax_eq, Order.latticeSlope_def] at hlt_sum
      have hrt_ne : (rk ⊤ : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((Order.IsModularRank.rk_pos_iff (rk := rk)).mpr bot_lt_top).ne'
      rw [mul_div_cancel₀ _ hrt_ne] at hlt_sum
      exact lt_irrefl _ hlt_sum
    have hidx : (⟨0, hpos⟩ : Fin f.length) =
        ⟨f.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by ext; omega
    simp only [hnMaxSlope_def, hnMinSlope_def, hidx]
  · intro heq
    have hlen1 : f.length = 1 := by
      by_contra hne
      have h0_lt : (⟨0, hpos⟩ : Fin f.length) <
          ⟨f.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by simp [Fin.lt_def]; omega
      exact absurd heq (strictAnti_hnStepSlope hf h0_lt).ne'
    have h0 : f (⟨0, hpos⟩ : Fin f.length).castSucc = ⊥ := hf.1
    have h1 : f (⟨0, hpos⟩ : Fin f.length).succ = ⊤ := by
      have hidx : (⟨0, hpos⟩ : Fin f.length).succ = Fin.last f.length := by ext; simp; omega
      rw [hidx]; exact hf.2.1
    have hiss := hf.2.2.1 ⟨0, hpos⟩
    rw [h0, h1] at hiss
    exact hiss

/-- **Functoriality (Transport) of Harder–Narasimhan Filtrations.**
An order isomorphism `e : L₁ ≃o L₂` preserving rank and degree transports Harder–Narasimhan
filtrations. -/
theorem isHarderNarasimhanFiltration_map_orderIso
    {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Lattice L₂] [BoundedOrder L₂]
    {rk₁ : L₁ → ℕ} {deg₁ : L₁ → ℤ} {rk₂ : L₂ → ℕ} {deg₂ : L₂ → ℤ}
    (e : L₁ ≃o L₂) (hrk : ∀ x, rk₂ (e x) = rk₁ x) (hdeg : ∀ x, deg₂ (e x) = deg₁ x)
    {f : LTSeries L₁} (hf : Order.IsHarderNarasimhanFiltration rk₁ deg₁ f) :
    Order.IsHarderNarasimhanFiltration rk₂ deg₂ (f.map e e.strictMono) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change e f.head = ⊥; rw [hf.1, map_bot]
  · change e f.last = ⊤; rw [hf.2.1, map_top]
  · intro i
    have hi := hf.2.2.1 i
    rw [Order.isIntervalSemistable_iff] at hi ⊢
    refine ⟨e.strictMono hi.1, fun y hly hry ↦ ?_⟩
    change e (f i.castSucc) ≤ y at hly
    change y ≤ e (f i.succ) at hry
    have hly' : f i.castSucc ≤ e.symm y := by
      have := e.symm.monotone hly; rwa [e.symm_apply_apply] at this
    have hry' : e.symm y ≤ f i.succ := by
      have := e.symm.monotone hry; rwa [e.symm_apply_apply] at this
    have hx := hi.2 (e.symm y) hly' hry'
    have hrky : rk₂ y = rk₁ (e.symm y) := by
      conv_lhs => rw [← e.apply_symm_apply y]
      exact hrk (e.symm y)
    have hdegy : deg₂ y = deg₁ (e.symm y) := by
      conv_lhs => rw [← e.apply_symm_apply y]
      exact hdeg (e.symm y)
    change Order.relSlopeDet rk₂ deg₂ (e (f i.castSucc)) y
        (e (f i.castSucc)) (e (f i.succ)) ≤ 0
    rw [Order.relSlopeDet_def, hrk, hrk, hdeg, hdeg, hrky, hdegy]
    exact hx
  · intro i j hij
    have hdet := hf.2.2.2 i j hij
    change 0 < Order.relSlopeDet rk₂ deg₂ (e (f i.castSucc)) (e (f i.succ))
      (e (f j.castSucc)) (e (f j.succ))
    rw [Order.relSlopeDet_def, hrk, hrk, hrk, hrk, hdeg, hdeg, hdeg, hdeg]
    exact hdet

/-- **Harder–Narasimhan Hom-Vanishing.**
Let `φ : L₁ → L₂` model the image map of a morphism between torsion-free sheaves (for every
`x ∈ L₁` with `⊥ < φ x`, there exists a kernel subobject `k < x` with `rk₁ x - rk₁ k = rk₂ (φ x)`
and `deg₁ x - deg₁ k ≤ deg₂ (φ x)`). If `μ_min(L₁) > μ_max(L₂)`, then `φ ⊤ = ⊥`. -/
theorem hn_hom_vanishing_of_minSlope_gt_maxSlope
    {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Nontrivial L₁]
    [Lattice L₂] [BoundedOrder L₂] [Nontrivial L₂]
    {rk₁ : L₁ → ℕ} {deg₁ : L₁ → ℤ} {rk₂ : L₂ → ℕ} {deg₂ : L₂ → ℤ}
    {f₁ : LTSeries L₁} {f₂ : LTSeries L₂}
    (hf₁ : Order.IsHarderNarasimhanFiltration rk₁ deg₁ f₁)
    (hf₂ : Order.IsHarderNarasimhanFiltration rk₂ deg₂ f₂)
    [Order.IsModularRank rk₁] [Order.IsConcaveDegree deg₁]
    [Order.IsModularRank rk₂] [Order.IsConcaveDegree deg₂]
    (φ : L₁ → L₂)
    (hker : ∀ x : L₁, ⊥ < φ x → ∃ k : L₁, k < x ∧
      rk₁ x - rk₁ k = rk₂ (φ x) ∧ deg₁ x - deg₁ k ≤ deg₂ (φ x))
    (hgt : hnMaxSlope rk₂ deg₂ f₂ (hnLength_pos hf₂) <
      hnMinSlope rk₁ deg₁ f₁ (hnLength_pos hf₁)) :
    φ ⊤ = ⊥ := by
  by_contra hne
  have hpos : ⊥ < φ ⊤ := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨k, hk_lt, hrk_eq, hdeg_le⟩ := hker ⊤ hpos
  have hmin := hnMinSlope_le_quotientSlope hf₁ hk_lt
  have hmax := latticeSlope_le_hnMaxSlope hf₂ hpos
  have hrk_pos : (0 : ℚ) < (rk₂ (φ ⊤) : ℚ) :=
    Nat.cast_pos.mpr ((Order.IsModularRank.rk_pos_iff (rk := rk₂)).mpr hpos)
  have hle_rk : rk₁ k ≤ rk₁ ⊤ := Order.IsModularRank.monotone hk_lt.le
  have hslope_le :
      Order.relLatticeSlope rk₁ (fun z ↦ (deg₁ z : ℚ)) k ⊤ ≤
        Order.latticeSlope rk₂ (fun z ↦ (deg₂ z : ℚ)) (φ ⊤) := by
    rw [Order.relLatticeSlope_def, Order.latticeSlope_def]
    have hden : (rk₁ ⊤ : ℚ) - (rk₁ k : ℚ) = (rk₂ (φ ⊤) : ℚ) := by
      rw [← Nat.cast_sub hle_rk, hrk_eq]
    rw [hden]
    have hnum : (deg₁ ⊤ : ℚ) - (deg₁ k : ℚ) ≤ (deg₂ (φ ⊤) : ℚ) := by exact_mod_cast hdeg_le
    exact div_le_div_of_nonneg_right hnum hrk_pos.le
  linarith

/-- **Harder–Narasimhan Filtration Compatibility.**
Under a slope-nondecreasing image map `φ : L₁ → L₂`, whenever `μ_i(L₁) > μ_j(L₂)`, we have
`φ (f₁ i.succ) ≤ f₂ j.castSucc`. -/
theorem hn_filtration_compatibility
    {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Lattice L₂] [BoundedOrder L₂]
    {rk₁ : L₁ → ℕ} {deg₁ : L₁ → ℤ} {rk₂ : L₂ → ℕ} {deg₂ : L₂ → ℤ}
    {f₁ : LTSeries L₁} {f₂ : LTSeries L₂}
    (hf₁ : Order.IsHarderNarasimhanFiltration rk₁ deg₁ f₁)
    (hf₂ : Order.IsHarderNarasimhanFiltration rk₂ deg₂ f₂)
    [Order.IsModularRank rk₁] [Order.IsConcaveDegree deg₁]
    [Order.IsModularRank rk₂] [Order.IsConcaveDegree deg₂]
    (φ : L₁ → L₂)
    (himg : ∀ (a : L₁) (b : L₂), ¬ φ a ≤ b →
      ∃ k : L₁, k < a ∧
        rk₁ a - rk₁ k = rk₂ (φ a ⊔ b) - rk₂ b ∧
        deg₁ a - deg₁ k ≤ deg₂ (φ a ⊔ b) - deg₂ b)
    (i : Fin f₁.length) (j : Fin f₂.length)
    (hgt : hnStepSlope rk₂ deg₂ f₂ j < hnStepSlope rk₁ deg₁ f₁ i) :
    φ (f₁ i.succ) ≤ f₂ j.castSucc := by
  by_contra hnot
  obtain ⟨k, hk_lt, hrk_eq, hdeg_le⟩ := himg (f₁ i.succ) (f₂ j.castSucc) hnot
  have h1 := hf₁.deg_sub_mul_rk_sub_le i k
  have hrk_i_lt : rk₁ (f₁ i.castSucc) < rk₁ (f₁ i.succ) :=
    Order.IsModularRank.strictMono (f₁.strictMono Fin.castSucc_lt_succ)
  have hrk_k_lt : rk₁ k < rk₁ (f₁ i.succ) := Order.IsModularRank.strictMono hk_lt
  have hri_pos : (0 : ℚ) < (rk₁ (f₁ i.succ) : ℚ) - (rk₁ (f₁ i.castSucc) : ℚ) := by
    have : (rk₁ (f₁ i.castSucc) : ℚ) < (rk₁ (f₁ i.succ) : ℚ) := Nat.cast_lt.mpr hrk_i_lt
    linarith
  have hrk_pos : (0 : ℚ) < (rk₁ (f₁ i.succ) : ℚ) - (rk₁ k : ℚ) := by
    have : (rk₁ k : ℚ) < (rk₁ (f₁ i.succ) : ℚ) := Nat.cast_lt.mpr hrk_k_lt
    linarith
  have hlower : hnStepSlope rk₁ deg₁ f₁ i ≤
      Order.relLatticeSlope rk₁ (fun z ↦ (deg₁ z : ℚ)) k (f₁ i.succ) := by
    rw [hnStepSlope_eq_relLatticeSlope, Order.relLatticeSlope_def, Order.relLatticeSlope_def,
      div_le_div_iff₀ hri_pos hrk_pos]
    have h1Q : ((deg₁ k : ℚ) - (deg₁ (f₁ i.castSucc) : ℚ)) *
        ((rk₁ (f₁ i.succ) : ℚ) - (rk₁ (f₁ i.castSucc) : ℚ)) ≤
        ((deg₁ (f₁ i.succ) : ℚ) - (deg₁ (f₁ i.castSucc) : ℚ)) *
        ((rk₁ k : ℚ) - (rk₁ (f₁ i.castSucc) : ℚ)) := by exact_mod_cast h1
    nlinarith
  have h2 := hf₂.deg_sub_mul_rk_sub_le j (φ (f₁ i.succ) ⊔ f₂ j.castSucc)
  have hsup_gt : f₂ j.castSucc < φ (f₁ i.succ) ⊔ f₂ j.castSucc :=
    lt_of_le_of_ne le_sup_right fun heq ↦ hnot (sup_eq_right.mp heq.symm)
  have hrk_sup_gt : rk₂ (f₂ j.castSucc) < rk₂ (φ (f₁ i.succ) ⊔ f₂ j.castSucc) :=
    Order.IsModularRank.strictMono hsup_gt
  have hrk_j_lt : rk₂ (f₂ j.castSucc) < rk₂ (f₂ j.succ) :=
    Order.IsModularRank.strictMono (f₂.strictMono Fin.castSucc_lt_succ)
  have hrj_pos : (0 : ℚ) < (rk₂ (f₂ j.succ) : ℚ) - (rk₂ (f₂ j.castSucc) : ℚ) := by
    have : (rk₂ (f₂ j.castSucc) : ℚ) < (rk₂ (f₂ j.succ) : ℚ) := Nat.cast_lt.mpr hrk_j_lt
    linarith
  have hrsup_pos : (0 : ℚ) < (rk₂ (φ (f₁ i.succ) ⊔ f₂ j.castSucc) : ℚ) -
      (rk₂ (f₂ j.castSucc) : ℚ) := by
    have : (rk₂ (f₂ j.castSucc) : ℚ) < (rk₂ (φ (f₁ i.succ) ⊔ f₂ j.castSucc) : ℚ) :=
      Nat.cast_lt.mpr hrk_sup_gt
    linarith
  have hupper :
      Order.relLatticeSlope rk₂ (fun z ↦ (deg₂ z : ℚ))
          (f₂ j.castSucc) (φ (f₁ i.succ) ⊔ f₂ j.castSucc) ≤
        hnStepSlope rk₂ deg₂ f₂ j := by
    rw [hnStepSlope_eq_relLatticeSlope, Order.relLatticeSlope_def, Order.relLatticeSlope_def,
      div_le_div_iff₀ hrsup_pos hrj_pos]
    exact_mod_cast h2
  have hmid :
      Order.relLatticeSlope rk₁ (fun z ↦ (deg₁ z : ℚ)) k (f₁ i.succ) ≤
        Order.relLatticeSlope rk₂ (fun z ↦ (deg₂ z : ℚ))
          (f₂ j.castSucc) (φ (f₁ i.succ) ⊔ f₂ j.castSucc) := by
    rw [Order.relLatticeSlope_def, Order.relLatticeSlope_def]
    have hden : (rk₁ (f₁ i.succ) : ℚ) - (rk₁ k : ℚ) =
        (rk₂ (φ (f₁ i.succ) ⊔ f₂ j.castSucc) : ℚ) - (rk₂ (f₂ j.castSucc) : ℚ) := by
      rw [← Nat.cast_sub hrk_k_lt.le, ← Nat.cast_sub hrk_sup_gt.le, hrk_eq]
    rw [hden]
    have hnum : (deg₁ (f₁ i.succ) : ℚ) - (deg₁ k : ℚ) ≤
        (deg₂ (φ (f₁ i.succ) ⊔ f₂ j.castSucc) : ℚ) - (deg₂ (f₂ j.castSucc) : ℚ) := by
      exact_mod_cast hdeg_le
    exact div_le_div_of_nonneg_right hnum hrsup_pos.le
  linarith

end HarderNarasimhan

/-! ### Harder–Narasimhan Polygon, Concavity, and Dominance -/

section HNPolygon

/-- The `i`-th supporting affine line of a filtration `f`, passing through
`(rk(f_i), deg(f_i))` and `(rk(f_{i+1}), deg(f_{i+1}))` with slope `μ_i`. -/
def hnPolygonLine {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (i : Fin f.length) (t : ℚ) : ℚ :=
  (deg (f i.castSucc) : ℚ) + hnStepSlope rk deg f i * (t - (rk (f i.castSucc) : ℚ))

/-- Definitional unfolding of `hnPolygonLine`. -/
theorem hnPolygonLine_def {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (i : Fin f.length) (t : ℚ) :
    hnPolygonLine rk deg f i t =
      (deg (f i.castSucc) : ℚ) + hnStepSlope rk deg f i * (t - (rk (f i.castSucc) : ℚ)) := by rfl

@[simp, grind =] theorem hnPolygonLine_left {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (i : Fin f.length) :
    hnPolygonLine rk deg f i (rk (f i.castSucc) : ℚ) = (deg (f i.castSucc) : ℚ) := by
  simp [hnPolygonLine]

theorem hnPolygonLine_right {L : Type*} [Lattice L] [BoundedOrder L]
    (rk : L → ℕ) (deg : L → ℤ) [Order.IsModularRank rk]
    (f : LTSeries L) (i : Fin f.length) :
    hnPolygonLine rk deg f i (rk (f i.succ) : ℚ) = (deg (f i.succ) : ℚ) := by
  have hle : rk (f i.castSucc) ≤ rk (f i.succ) :=
    Order.IsModularRank.monotone (f.strictMono.monotone (Fin.castSucc_le_succ i))
  have hpos : (hnStepRank rk f i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hnStepRank_pos rk f i).ne'
  rw [hnPolygonLine_def, hnStepSlope, ← Nat.cast_sub hle]
  change (deg (f i.castSucc) : ℚ) + ((deg (f i.succ) - deg (f i.castSucc) : ℤ) : ℚ) /
    (hnStepRank rk f i : ℚ) * (hnStepRank rk f i : ℚ) = (deg (f i.succ) : ℚ)
  rw [div_mul_cancel₀ _ hpos, Int.cast_sub]; ring

/-- The Harder–Narasimhan polygon of a positive-length filtration `f`, defined as the lower
envelope of its supporting affine lines. -/
def hnPolygon {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (hf : 0 < f.length) (t : ℚ) : ℚ :=
  Finset.univ.inf' ⟨⟨0, hf⟩, Finset.mem_univ _⟩ (fun i ↦ hnPolygonLine rk deg f i t)

/-- Definitional unfolding of `hnPolygon`. -/
theorem hnPolygon_def {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (hf : 0 < f.length) (t : ℚ) :
    hnPolygon rk deg f hf t =
      Finset.univ.inf' ⟨⟨0, hf⟩, Finset.mem_univ _⟩ (fun i ↦ hnPolygonLine rk deg f i t) := by rfl

theorem hnPolygon_le_line {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (hf : 0 < f.length) (i : Fin f.length) (t : ℚ) :
    hnPolygon rk deg f hf t ≤ hnPolygonLine rk deg f i t :=
  Finset.inf'_le (fun j ↦ hnPolygonLine rk deg f j t) (Finset.mem_univ i)

theorem le_hnPolygon_iff {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (hf : 0 < f.length) (t y : ℚ) :
    y ≤ hnPolygon rk deg f hf t ↔ ∀ i : Fin f.length, y ≤ hnPolygonLine rk deg f i t := by
  rw [hnPolygon_def]
  exact ⟨fun h i ↦ h.trans (Finset.inf'_le (fun j ↦ hnPolygonLine rk deg f j t)
      (Finset.mem_univ i)), fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i⟩

private theorem concaveOn_affine_rat (a b : ℚ) :
    ConcaveOn ℚ Set.univ (fun t : ℚ ↦ a + b * t) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : a + b * (p * x + q * y) = p * (a + b * x) + q * (a + b * y) := by
    calc a + b * (p * x + q * y) = (p + q) * a + b * (p * x + q * y) := by rw [hpq, one_mul]
      _ = p * (a + b * x) + q * (a + b * y) := by ring
  exact hlin.ge

private theorem concaveOn_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℚ → ℚ) (hg : ∀ i ∈ s, ConcaveOn ℚ Set.univ (g i)) :
    ConcaveOn ℚ Set.univ (fun t ↦ s.inf' hs (fun i ↦ g i t)) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ Finset.le_inf' hs _ fun i hi ↦ ?_⟩
  calc p • s.inf' hs (fun j ↦ g j x) + q • s.inf' hs (fun j ↦ g j y)
      ≤ p • g i x + q • g i y :=
        add_le_add (smul_le_smul_of_nonneg_left (Finset.inf'_le (fun j ↦ g j x) hi) hp)
          (smul_le_smul_of_nonneg_left (Finset.inf'_le (fun j ↦ g j y) hi) hq)
    _ ≤ g i (p • x + q • y) := (hg i hi).2 trivial trivial hp hq hpq

/-- **Concavity of the Harder–Narasimhan Polygon.**
The Harder–Narasimhan polygon is concave on all of `ℚ` (and in particular on `[0, rk ⊤]`). -/
theorem hnPolygon_concaveOn {L : Type*} [Preorder L] (rk : L → ℕ) (deg : L → ℤ)
    (f : LTSeries L) (hf : 0 < f.length) :
    ConcaveOn ℚ Set.univ (hnPolygon rk deg f hf) := by
  refine concaveOn_finset_inf' Finset.univ ⟨⟨0, hf⟩, Finset.mem_univ _⟩
    (fun i t ↦ hnPolygonLine rk deg f i t) fun i _ ↦ ?_
  have hrew : (fun t : ℚ ↦ hnPolygonLine rk deg f i t) =
      fun t : ℚ ↦ ((deg (f i.castSucc) : ℚ) - hnStepSlope rk deg f i * (rk (f i.castSucc) : ℚ)) +
        hnStepSlope rk deg f i * t := by ext t; rw [hnPolygonLine_def]; ring
  rw [hrew]; exact concaveOn_affine_rat _ _

/-- **Upper-Envelope Dominance of the Harder–Narasimhan Polygon.**
For every subobject `x : L`, the point `(rk x, deg x)` lies on or below the Harder–Narasimhan
polygon. -/
theorem deg_le_hnPolygon {L : Type*} [Lattice L] [BoundedOrder L]
    {rk : L → ℕ} {deg : L → ℤ} {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f)
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg] (hpos : 0 < f.length)
    (x : L) :
    (deg x : ℚ) ≤ hnPolygon rk deg f hpos (rk x : ℚ) := by
  rw [le_hnPolygon_iff]
  intro i
  have hdet := hf.deg_sub_mul_rk_sub_le i x
  have hle : rk (f i.castSucc) ≤ rk (f i.succ) :=
    Order.IsModularRank.monotone (f.strictMono.monotone (Fin.castSucc_le_succ i))
  have hr_pos : (0 : ℚ) < (hnStepRank rk f i : ℚ) := Nat.cast_pos.mpr (hnStepRank_pos rk f i)
  have hdetQ :
      ((deg x : ℚ) - (deg (f i.castSucc) : ℚ)) * (hnStepRank rk f i : ℚ) ≤
        ((deg (f i.succ) : ℚ) - (deg (f i.castSucc) : ℚ)) *
          ((rk x : ℚ) - (rk (f i.castSucc) : ℚ)) := by
    have hcast : (hnStepRank rk f i : ℚ) = (rk (f i.succ) : ℚ) - (rk (f i.castSucc) : ℚ) := by
      simp [hnStepRank, Nat.cast_sub hle]
    rw [hcast]
    exact_mod_cast hdet
  rw [hnPolygonLine_def, hnStepSlope, Int.cast_sub]
  have hdiv : (deg x : ℚ) - (deg (f i.castSucc) : ℚ) ≤
      ((deg (f i.succ) : ℚ) - (deg (f i.castSucc) : ℚ)) / (hnStepRank rk f i : ℚ) *
        ((rk x : ℚ) - (rk (f i.castSucc) : ℚ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
    exact hdetQ
  linarith

/-- **Exact Vertex Interpolation of the Harder–Narasimhan Polygon.**
At every filtration step `f k`, the Harder–Narasimhan polygon attains the exact degree
`deg(f k)`. -/
theorem hnPolygon_at_vertex {L : Type*} [Lattice L] [BoundedOrder L]
    {rk : L → ℕ} {deg : L → ℤ} {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f)
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg] (hpos : 0 < f.length)
    (k : Fin (f.length + 1)) :
    hnPolygon rk deg f hpos (rk (f k) : ℚ) = (deg (f k) : ℚ) := by
  apply le_antisymm
  · by_cases hk : k.1 < f.length
    · let idx : Fin f.length := ⟨k.1, hk⟩
      have heq : idx.castSucc = k := Fin.ext rfl
      calc hnPolygon rk deg f hpos (rk (f k) : ℚ)
          ≤ hnPolygonLine rk deg f idx (rk (f k) : ℚ) := hnPolygon_le_line rk deg f hpos idx _
        _ = (deg (f k) : ℚ) := by rw [← heq, hnPolygonLine_left]
    · have hklast : k.1 = f.length := by omega
      let idx : Fin f.length := ⟨f.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
      have heq : idx.succ = k := Fin.ext (by simp [idx]; omega)
      calc hnPolygon rk deg f hpos (rk (f k) : ℚ)
          ≤ hnPolygonLine rk deg f idx (rk (f k) : ℚ) := hnPolygon_le_line rk deg f hpos idx _
        _ = (deg (f k) : ℚ) := by rw [← heq, hnPolygonLine_right]
  · exact deg_le_hnPolygon hf hpos (f k)

/-- **Piecewise Linearity of the Harder–Narasimhan Polygon.**
On each segment `[rk(f_i), rk(f_{i+1})]`, the Harder–Narasimhan polygon coincides with the `i`-th
supporting line `hnPolygonLine rk deg f i`. -/
theorem hnPolygon_linear_on_segment {L : Type*} [Lattice L] [BoundedOrder L]
    {rk : L → ℕ} {deg : L → ℤ} {f : LTSeries L}
    (hf : Order.IsHarderNarasimhanFiltration rk deg f)
    [Order.IsModularRank rk] [Order.IsConcaveDegree deg] (hpos : 0 < f.length)
    (i : Fin f.length) {t : ℚ}
    (htl : (rk (f i.castSucc) : ℚ) ≤ t) (htr : t ≤ (rk (f i.succ) : ℚ)) :
    hnPolygon rk deg f hpos t = hnPolygonLine rk deg f i t := by
  apply le_antisymm (hnPolygon_le_line rk deg f hpos i t)
  set a : ℚ := (rk (f i.castSucc) : ℚ)
  set b : ℚ := (rk (f i.succ) : ℚ)
  have hab : a < b := Nat.cast_lt.mpr
    (Order.IsModularRank.strictMono (f.strictMono Fin.castSucc_lt_succ))
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  set p : ℚ := (b - t) / (b - a)
  set q : ℚ := (t - a) / (b - a)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr htr) hba_pos.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr htl) hba_pos.le
  have hpq : p + q = 1 := by simp only [p, q]; field_simp [hba_pos.ne']; ring
  have ht_eq : p • a + q • b = t := by
    simp only [p, q, smul_eq_mul]; field_simp [hba_pos.ne']; ring
  have hconc := (hnPolygon_concaveOn rk deg f hpos).2 (x := a) trivial (y := b) trivial hp hq hpq
  rw [ht_eq, hnPolygon_at_vertex hf hpos i.castSucc, hnPolygon_at_vertex hf hpos i.succ] at hconc
  have hline_eq : p • (deg (f i.castSucc) : ℚ) + q • (deg (f i.succ) : ℚ) =
      hnPolygonLine rk deg f i t := by
    have hle : rk (f i.castSucc) ≤ rk (f i.succ) :=
      Order.IsModularRank.monotone (f.strictMono.monotone (Fin.castSucc_le_succ i))
    have hba_eq : (hnStepRank rk f i : ℚ) = b - a := by simp [hnStepRank, a, b, Nat.cast_sub hle]
    rw [hnPolygonLine_def, hnStepSlope, hba_eq, Int.cast_sub]
    simp only [p, q, smul_eq_mul]
    field_simp [hba_pos.ne']
    ring
  linarith

end HNPolygon

/-! ### Surface Bogomolov Discriminant, Twist Invariance, and Exact Hodge-Index HN Expansion -/

section BogomolovDiscriminant

private theorem sum_symm_eq_diag_add_two_mul_lt {R : Type*} [CommRing R] {m : ℕ}
    (g : Fin m → Fin m → R) (hg : ∀ i j, g i j = g j i) :
    ∑ i : Fin m, ∑ j : Fin m, g i j =
      (∑ i : Fin m, g i i) + 2 * ∑ i : Fin m, ∑ j : Fin m with i < j, g i j := by
  have hsplit : ∀ i : Fin m,
      ∑ j : Fin m, g i j =
        g i i + (∑ j : Fin m with i < j, g i j) + ∑ j : Fin m with j < i, g i j := by
    intro i
    have hunion :
        (Finset.univ : Finset (Fin m)) =
          insert i ((Finset.univ.filter fun j : Fin m ↦ i < j) ∪
            (Finset.univ.filter fun j : Fin m ↦ j < i)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hdisj :
        Disjoint (Finset.univ.filter fun j : Fin m ↦ i < j)
          (Finset.univ.filter fun j : Fin m ↦ j < i) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
    have hnotmem :
        i ∉ (Finset.univ.filter fun j : Fin m ↦ i < j) ∪
          (Finset.univ.filter fun j : Fin m ↦ j < i) := by simp
    conv_lhs => rw [hunion]
    rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj, add_assoc]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin m, ∑ j : Fin m with j < i, g i j) =
        ∑ i : Fin m, ∑ j : Fin m with i < j, g i j := by
    calc (∑ i : Fin m, ∑ j : Fin m with j < i, g i j)
        = ∑ i : Fin m, ∑ j : Fin m, if j < i then g i j else 0 := by simp_rw [Finset.sum_filter]
      _ = ∑ j : Fin m, ∑ i : Fin m, if j < i then g i j else 0 := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i : Fin m, if j < i then g j i else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> [exact hg i j; rfl]
      _ = ∑ j : Fin m, ∑ i : Fin m with j < i, g j i := by simp_rw [Finset.sum_filter]
  rw [hswap]; ring

variable {N : Type*} [AddCommGroup N] [Module ℤ N]

/-- The Bogomolov discriminant `Δ_B(r, c₁, c₂) = 2 r c₂ - (r - 1) B(c₁, c₁)` for a surface
intersection form `B : LinearMap.BilinForm ℤ N`. -/
def surfaceBogomolovDisc (B : LinearMap.BilinForm ℤ N) (r : ℕ) (c₁ : N) (c₂ : ℤ) : ℤ :=
  2 * (r : ℤ) * c₂ - ((r : ℤ) - 1) * B c₁ c₁

/-- Definitional unfolding of `surfaceBogomolovDisc`. -/
theorem surfaceBogomolovDisc_def (B : LinearMap.BilinForm ℤ N) (r : ℕ) (c₁ : N) (c₂ : ℤ) :
    surfaceBogomolovDisc B r c₁ c₂ = 2 * (r : ℤ) * c₂ - ((r : ℤ) - 1) * B c₁ c₁ := by rfl

@[simp, grind =] theorem surfaceBogomolovDisc_zero (B : LinearMap.BilinForm ℤ N)
    (c₁ : N) (c₂ : ℤ) : surfaceBogomolovDisc B 0 c₁ c₂ = B c₁ c₁ := by simp [surfaceBogomolovDisc]

@[simp, grind =] theorem surfaceBogomolovDisc_one (B : LinearMap.BilinForm ℤ N)
    (c₁ : N) (c₂ : ℤ) : surfaceBogomolovDisc B 1 c₁ c₂ = 2 * c₂ := by simp [surfaceBogomolovDisc]

/-- The second Chern class of a rank-`r` bundle `(r, c₁, c₂)` twisted by a line bundle `L : N`:
`c₂(E ⊗ L) = c₂ + (r - 1) B(c₁, L) + (r (r - 1) / 2) B(L, L)`. -/
def twistedSurfaceSecondChern (B : LinearMap.BilinForm ℤ N) (r : ℕ) (c₁ L : N) (c₂ : ℤ) : ℤ :=
  c₂ + ((r : ℤ) - 1) * B c₁ L + (r : ℤ) * ((r : ℤ) - 1) / 2 * B L L

/-- Definitional unfolding of `twistedSurfaceSecondChern`. -/
theorem twistedSurfaceSecondChern_def (B : LinearMap.BilinForm ℤ N) (r : ℕ) (c₁ L : N) (c₂ : ℤ) :
    twistedSurfaceSecondChern B r c₁ L c₂ =
      c₂ + ((r : ℤ) - 1) * B c₁ L + (r : ℤ) * ((r : ℤ) - 1) / 2 * B L L := by rfl

@[simp, grind =] theorem twistedSurfaceSecondChern_zero (B : LinearMap.BilinForm ℤ N)
    (r : ℕ) (c₁ : N) (c₂ : ℤ) : twistedSurfaceSecondChern B r c₁ 0 c₂ = c₂ := by
  simp [twistedSurfaceSecondChern]

/-- Exact doubling identity eliminating integer division in `twistedSurfaceSecondChern`. -/
theorem two_mul_twistedSurfaceSecondChern (B : LinearMap.BilinForm ℤ N)
    (r : ℕ) (c₁ L : N) (c₂ : ℤ) :
    2 * twistedSurfaceSecondChern B r c₁ L c₂ =
      2 * c₂ + 2 * ((r : ℤ) - 1) * B c₁ L + (r : ℤ) * ((r : ℤ) - 1) * B L L := by
  have heven : (2 : ℤ) ∣ (r : ℤ) * ((r : ℤ) - 1) := by
    rcases Int.even_or_odd (r : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * ((r : ℤ) - 1), by rw [hk]; ring⟩
    · exact ⟨(r : ℤ) * k, by rw [hk]; ring⟩
  rw [twistedSurfaceSecondChern_def]
  have hmul : 2 * ((r : ℤ) * ((r : ℤ) - 1) / 2) = (r : ℤ) * ((r : ℤ) - 1) :=
    Int.mul_ediv_cancel' heven
  calc 2 * (c₂ + ((r : ℤ) - 1) * B c₁ L + (r : ℤ) * ((r : ℤ) - 1) / 2 * B L L)
      = 2 * c₂ + 2 * ((r : ℤ) - 1) * B c₁ L +
          (2 * ((r : ℤ) * ((r : ℤ) - 1) / 2)) * B L L := by ring
    _ = 2 * c₂ + 2 * ((r : ℤ) - 1) * B c₁ L + (r : ℤ) * ((r : ℤ) - 1) * B L L := by rw [hmul]

/-- Line-bundle twist invariance of the surface Bogomolov discriminant. -/
theorem surfaceBogomolovDisc_twist (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm)
    (r : ℕ) (c₁ L : N) (c₂ : ℤ) :
    surfaceBogomolovDisc B r (c₁ + (r : ℤ) • L) (twistedSurfaceSecondChern B r c₁ L c₂) =
      surfaceBogomolovDisc B r c₁ c₂ := by
  have h2 := two_mul_twistedSurfaceSecondChern B r c₁ L c₂
  have hsym : B L c₁ = B c₁ L := hB.eq L c₁
  have hBexp : B (c₁ + (r : ℤ) • L) (c₁ + (r : ℤ) • L) =
      B c₁ c₁ + 2 * (r : ℤ) * B c₁ L + (r : ℤ) ^ 2 * B L L := by
    simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hsym]
    ring
  rw [surfaceBogomolovDisc_def, surfaceBogomolovDisc_def, hBexp]
  have hmul : 2 * (r : ℤ) * twistedSurfaceSecondChern B r c₁ L c₂ =
      (r : ℤ) * (2 * twistedSurfaceSecondChern B r c₁ L c₂) := by ring
  rw [hmul, h2]; ring

/-- The Whitney sum second Chern class of a finite filtration with graded first and second Chern
classes `c₁ : Fin m → N` and `c₂ : Fin m → ℤ`:
`c₂(E) = ∑_i c₂(gr_i) + ∑_{i < j} B(c₁(gr_i), c₁(gr_j))`. -/
def whitneySecondChern (B : LinearMap.BilinForm ℤ N) {m : ℕ}
    (c₁ : Fin m → N) (c₂ : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, c₂ i + ∑ i : Fin m, ∑ j : Fin m with i < j, B (c₁ i) (c₁ j)

/-- Definitional unfolding of `whitneySecondChern`. -/
theorem whitneySecondChern_def (B : LinearMap.BilinForm ℤ N) {m : ℕ}
    (c₁ : Fin m → N) (c₂ : Fin m → ℤ) :
    whitneySecondChern B c₁ c₂ =
      ∑ i : Fin m, c₂ i + ∑ i : Fin m, ∑ j : Fin m with i < j, B (c₁ i) (c₁ j) := by rfl

private theorem bilin_sum_sum (B : LinearMap.BilinForm ℤ N) {m : ℕ} (x : Fin m → N) :
    B (∑ i : Fin m, x i) (∑ j : Fin m, x j) = ∑ i : Fin m, ∑ j : Fin m, B (x i) (x j) := by
  rw [map_sum B x Finset.univ, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ map_sum (B (x i)) x Finset.univ

/-- Symmetric bilinear expansion of `B(∑_i x_i, ∑_j x_j)` into diagonal and strict upper-triangle
terms. -/
theorem bilin_sum_self_eq (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm)
    {m : ℕ} (x : Fin m → N) :
    B (∑ i : Fin m, x i) (∑ i : Fin m, x i) =
      ∑ i : Fin m, B (x i) (x i) +
        2 * ∑ i : Fin m, ∑ j : Fin m with i < j, B (x i) (x j) := by
  rw [bilin_sum_sum]
  exact sum_symm_eq_diag_add_two_mul_lt (fun i j ↦ B (x i) (x j)) fun i j ↦ hB.eq (x i) (x j)

/-- Exact pairwise-variance identity:
`∑_{i < j} r_i r_j (μ_i - μ_j)^2 = R ∑_i r_i (μ_i - μ_avg)^2`
where `R = ∑_i r_i` and `R · μ_avg = ∑_i r_i μ_i`. -/
theorem sum_pairwise_rank_sq_slope_diff {m : ℕ} (r μ : Fin m → ℚ)
    (R μ_avg : ℚ) (hR : R = ∑ i : Fin m, r i)
    (havg : R * μ_avg = ∑ i : Fin m, r i * μ i) :
    ∑ i : Fin m, ∑ j : Fin m with i < j, r i * r j * (μ i - μ j) ^ 2 =
      R * ∑ i : Fin m, r i * (μ i - μ_avg) ^ 2 := by
  have hdouble := sum_symm_eq_diag_add_two_mul_lt
    (fun i j : Fin m ↦ r i * r j * (μ i - μ j) ^ 2) fun i j ↦ by ring
  have hdiag : ∑ i : Fin m, r i * r i * (μ i - μ i) ^ 2 = 0 := by simp
  rw [hdiag, zero_add] at hdouble
  have hexpand :
      ∑ i : Fin m, ∑ j : Fin m, r i * r j * (μ i - μ j) ^ 2 =
        2 * (R * ∑ i : Fin m, r i * μ i ^ 2 - (R * μ_avg) ^ 2) := by
    have h1 : ∀ i j : Fin m,
        r i * r j * (μ i - μ j) ^ 2 =
          r j * (r i * μ i ^ 2) + r i * (r j * μ j ^ 2) - 2 * ((r i * μ i) * (r j * μ j)) := by
      intro i j; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ i : Fin m, ∑ j : Fin m, r j * (r i * μ i ^ 2) =
        R * ∑ i : Fin m, r i * μ i ^ 2 := by
      simp_rw [← Finset.sum_mul, ← hR, ← Finset.mul_sum]
    have hs2 : ∑ i : Fin m, ∑ j : Fin m, r i * (r j * μ j ^ 2) =
        R * ∑ i : Fin m, r i * μ i ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← hR]
    have hs3 : ∑ i : Fin m, ∑ j : Fin m, 2 * ((r i * μ i) * (r j * μ j)) =
        2 * (R * μ_avg) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← havg]; ring
    rw [hs1, hs2, hs3]; ring
  have hrhs :
      R * ∑ i : Fin m, r i * (μ i - μ_avg) ^ 2 =
        R * ∑ i : Fin m, r i * μ i ^ 2 - (R * μ_avg) ^ 2 := by
    have h1 : ∀ i : Fin m,
        r i * (μ i - μ_avg) ^ 2 =
          r i * μ i ^ 2 - 2 * μ_avg * (r i * μ i) + μ_avg ^ 2 * r i := by intro i; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← havg, ← hR]
    ring
  linarith

/-- **Bhatia–Davis Variance Bound for HN Slopes.**
For nonnegative weights `r_i`, total weight `R = ∑ r_i`, average `μ_avg`, and slopes `μ_i` bounded
in `[μ_min, μ_max]`,
`∑_{i < j} r_i r_j (μ_i - μ_j)^2 ≤ R^2 (μ_max - μ_avg) (μ_avg - μ_min)`. -/
theorem sum_pairwise_rank_sq_slope_diff_le_bhatiaDavis {m : ℕ} (r μ : Fin m → ℚ)
    (hr : ∀ i, 0 ≤ r i) (R μ_avg μ_min μ_max : ℚ)
    (hR : R = ∑ i : Fin m, r i) (havg : R * μ_avg = ∑ i : Fin m, r i * μ i)
    (hmin : ∀ i, μ_min ≤ μ i) (hmax : ∀ i, μ i ≤ μ_max) :
    ∑ i : Fin m, ∑ j : Fin m with i < j, r i * r j * (μ i - μ j) ^ 2 ≤
      R ^ 2 * (μ_max - μ_avg) * (μ_avg - μ_min) := by
  rw [sum_pairwise_rank_sq_slope_diff r μ R μ_avg hR havg]
  have hR_nonneg : 0 ≤ R := by rw [hR]; exact Finset.sum_nonneg fun i _ ↦ hr i
  have hnonneg : 0 ≤ ∑ i : Fin m, r i * ((μ_max - μ i) * (μ i - μ_min)) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hr i) (mul_nonneg (sub_nonneg.mpr (hmax i)) (sub_nonneg.mpr (hmin i)))
  have hid :
      ∑ i : Fin m, r i * ((μ_max - μ i) * (μ i - μ_min)) =
        R * ((μ_max - μ_avg) * (μ_avg - μ_min)) - ∑ i : Fin m, r i * (μ i - μ_avg) ^ 2 := by
    have hpt : ∀ i : Fin m,
        r i * ((μ_max - μ i) * (μ i - μ_min)) =
          ((μ_max - μ_avg) * (μ_avg - μ_min)) * r i +
            (μ_max + μ_min - 2 * μ_avg) * (r i * μ i - μ_avg * r i) -
            r i * (μ i - μ_avg) ^ 2 := by intro i; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← havg, ← hR]
    ring
  have hvar : ∑ i : Fin m, r i * (μ i - μ_avg) ^ 2 ≤ R * ((μ_max - μ_avg) * (μ_avg - μ_min)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hvar hR_nonneg
  linarith

/-- Exact rational Bogomolov discriminant identity for a finite filtration:
`Δ(E) / R - ∑ Δ(gr_i) / r_i = -(1 / R) ∑_{i < j} B(v_{ij}, v_{ij}) / (r_i r_j)` where
`v_{ij} = r_j c_{1,i} - r_i c_{1,j}`. -/
theorem surfaceBogomolovDisc_hn_algebraic_identity (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm)
    {m : ℕ} (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) (c₁ : Fin m → N) (c₂ : Fin m → ℤ)
    (hm : 0 < m) :
    let R : ℕ := ∑ i : Fin m, r i
    let C₁ : N := ∑ i : Fin m, c₁ i
    let C₂ : ℤ := whitneySecondChern B c₁ c₂
    (surfaceBogomolovDisc B R C₁ C₂ : ℚ) / (R : ℚ) =
      (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) -
        (1 / (R : ℚ)) *
          ∑ i : Fin m, ∑ j : Fin m with i < j,
            (B ((r j : ℤ) • c₁ i - (r i : ℤ) • c₁ j)
              ((r j : ℤ) • c₁ i - (r i : ℤ) • c₁ j) : ℚ) /
                ((r i : ℚ) * (r j : ℚ)) := by
  intro R C₁ C₂
  have hR_pos : 0 < R := lt_of_lt_of_le (hr ⟨0, hm⟩)
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (r i)) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
  have hR_ne : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
  have hri_ne : ∀ i : Fin m, (r i : ℚ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hr i).ne'
  have hBsumQ : (B C₁ C₁ : ℚ) =
      ∑ i : Fin m, (B (c₁ i) (c₁ i) : ℚ) +
        2 * ∑ i : Fin m, ∑ j : Fin m with i < j, (B (c₁ i) (c₁ j) : ℚ) := by
    exact_mod_cast bilin_sum_self_eq B hB c₁
  have hC₂Q : (C₂ : ℚ) =
      ∑ i : Fin m, (c₂ i : ℚ) +
        ∑ i : Fin m, ∑ j : Fin m with i < j, (B (c₁ i) (c₁ j) : ℚ) := by
    exact_mod_cast whitneySecondChern_def B c₁ c₂
  have hLHS :
      (surfaceBogomolovDisc B R C₁ C₂ : ℚ) / (R : ℚ) =
        2 * ∑ i : Fin m, (c₂ i : ℚ) - ∑ i : Fin m, (B (c₁ i) (c₁ i) : ℚ) +
          (1 / (R : ℚ)) * (B C₁ C₁ : ℚ) := by
    rw [surfaceBogomolovDisc_def]; push_cast; rw [hC₂Q]
    have h1 : (2 * (R : ℚ) * ((∑ i : Fin m, (c₂ i : ℚ)) +
          ∑ i : Fin m, ∑ j : Fin m with i < j, (B (c₁ i) (c₁ j) : ℚ)) -
          ((R : ℚ) - 1) * (B C₁ C₁ : ℚ)) / (R : ℚ) =
        2 * ((∑ i : Fin m, (c₂ i : ℚ)) +
          ∑ i : Fin m, ∑ j : Fin m with i < j, (B (c₁ i) (c₁ j) : ℚ)) -
          (B C₁ C₁ : ℚ) + (1 / (R : ℚ)) * (B C₁ C₁ : ℚ) := by field_simp [hR_ne]; ring
    rw [h1]; linarith [hBsumQ]
  have hsum_disc :
      ∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ) =
        2 * ∑ i : Fin m, (c₂ i : ℚ) - ∑ i : Fin m, (B (c₁ i) (c₁ i) : ℚ) +
          ∑ i : Fin m, (B (c₁ i) (c₁ i) : ℚ) / (r i : ℚ) := by
    have hpt : ∀ i : Fin m,
        (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ) =
          2 * (c₂ i : ℚ) - (B (c₁ i) (c₁ i) : ℚ) + (B (c₁ i) (c₁ i) : ℚ) / (r i : ℚ) := fun i ↦ by
      rw [surfaceBogomolovDisc_def]; push_cast; field_simp [hri_ne i]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpair :
      ∑ i : Fin m, ∑ j : Fin m with i < j,
          (B ((r j : ℤ) • c₁ i - (r i : ℤ) • c₁ j)
            ((r j : ℤ) • c₁ i - (r i : ℤ) • c₁ j) : ℚ) / ((r i : ℚ) * (r j : ℚ)) =
        (R : ℚ) * ∑ i : Fin m, (B (c₁ i) (c₁ i) : ℚ) / (r i : ℚ) - (B C₁ C₁ : ℚ) := by
    let g : Fin m → Fin m → ℚ := fun i j ↦
      (r j : ℚ) * ((B (c₁ i) (c₁ i) : ℚ) / (r i : ℚ)) +
        (r i : ℚ) * ((B (c₁ j) (c₁ j) : ℚ) / (r j : ℚ)) - 2 * (B (c₁ i) (c₁ j) : ℚ)
    have hpt : ∀ i j : Fin m,
        (B ((r j : ℤ) • c₁ i - (r i : ℤ) • c₁ j)
          ((r j : ℤ) • c₁ i - (r i : ℤ) • c₁ j) : ℚ) / ((r i : ℚ) * (r j : ℚ)) = g i j := by
      intro i j
      have hsym : B (c₁ j) (c₁ i) = B (c₁ i) (c₁ j) := hB.eq (c₁ j) (c₁ i)
      simp only [g, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
        hsym, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp [hri_ne i, hri_ne j]; ring
    simp_rw [hpt]
    have hdouble := sum_symm_eq_diag_add_two_mul_lt g fun i j ↦ by
      have hsym : (B (c₁ i) (c₁ j) : ℚ) = (B (c₁ j) (c₁ i) : ℚ) :=
        congrArg Int.cast (hB.eq (c₁ i) (c₁ j))
      simp only [g, hsym]; ring
    have hdiag : ∑ i : Fin m, g i i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp only [g]; field_simp [hri_ne i]; ring
    rw [hdiag, zero_add] at hdouble
    have hfull :
        ∑ i : Fin m, ∑ j : Fin m, g i j =
          2 * ((R : ℚ) * ∑ i : Fin m, (B (c₁ i) (c₁ i) : ℚ) / (r i : ℚ) - (B C₁ C₁ : ℚ)) := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hRQ : (∑ i : Fin m, (r i : ℚ)) = (R : ℚ) := by simp [R]
      have hs1 : ∑ i : Fin m, ∑ j : Fin m, (r j : ℚ) * ((B (c₁ i) (c₁ i) : ℚ) / (r i : ℚ)) =
          (R : ℚ) * ∑ i : Fin m, (B (c₁ i) (c₁ i) : ℚ) / (r i : ℚ) := by
        simp_rw [← Finset.sum_mul, hRQ, ← Finset.mul_sum]
      have hs2 : ∑ i : Fin m, ∑ j : Fin m, (r i : ℚ) * ((B (c₁ j) (c₁ j) : ℚ) / (r j : ℚ)) =
          (R : ℚ) * ∑ i : Fin m, (B (c₁ i) (c₁ i) : ℚ) / (r i : ℚ) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hRQ]
      have hs3 : ∑ i : Fin m, ∑ j : Fin m, 2 * (B (c₁ i) (c₁ j) : ℚ) = 2 * (B C₁ C₁ : ℚ) := by
        have hBCQ : (B C₁ C₁ : ℚ) = ∑ i : Fin m, ∑ j : Fin m, (B (c₁ i) (c₁ j) : ℚ) := by
          exact_mod_cast bilin_sum_sum B c₁
        rw [hBCQ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hs1, hs2, hs3]; ring
    linarith
  rw [hLHS, hsum_disc, hpair]; field_simp [hR_ne]; ring

/-- **Line-Bundle Twist Invariance and Exact Hodge-Index HN Discriminant Expansion.**
Combines exact line-bundle twist invariance of `surfaceBogomolovDisc` with the exact Hodge-index
orthogonal expansion of `Δ(E) / r` along a finite filtration with graded pieces
`(r_i, c_{1,i}, c_{2,i})` and slopes `μ_i = (c_{1,i} · H) / r_i`. -/
theorem bogomolovDiscriminant_twistInvariant_hn (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm)
    (H L : N) (hH : B H H ≠ 0) {m : ℕ} (hm : 0 < m)
    (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) (c₁ : Fin m → N) (c₂ : Fin m → ℤ) :
    let R : ℕ := ∑ i : Fin m, r i
    let C₁ : N := ∑ i : Fin m, c₁ i
    let C₂ : ℤ := whitneySecondChern B c₁ c₂
    let μ : Fin m → ℚ := fun i ↦ surfacePolarizedSlope B H (r i) (c₁ i)
    let v : Fin m → Fin m → N := fun i j ↦ (r j : ℤ) • c₁ i - (r i : ℤ) • c₁ j
    surfaceBogomolovDisc B R (C₁ + (R : ℤ) • L) (twistedSurfaceSecondChern B R C₁ L C₂) =
        surfaceBogomolovDisc B R C₁ C₂ ∧
      (B H H : ℚ) * ((surfaceBogomolovDisc B R C₁ C₂ : ℚ) / (R : ℚ)) =
        (B H H : ℚ) *
            (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) -
          (1 / (R : ℚ)) *
            (∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) * (μ i - μ j) ^ 2) -
          (1 / ((R : ℚ) * (B H H : ℚ))) *
            ∑ i : Fin m, ∑ j : Fin m with i < j,
              (B (B.primitiveProjection H (v i j)) (B.primitiveProjection H (v i j)) : ℚ) /
                ((r i : ℚ) * (r j : ℚ)) := by
  intro R C₁ C₂ μ v
  refine ⟨surfaceBogomolovDisc_twist B hB R C₁ L C₂, ?_⟩
  have hH_ne : (B H H : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hH
  have hri_ne : ∀ i : Fin m, (r i : ℚ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hr i).ne'
  have halg := surfaceBogomolovDisc_hn_algebraic_identity B hB r hr c₁ c₂ hm
  have hterm : ∀ i j : Fin m,
      (B H H : ℚ) * ((B (v i j) (v i j) : ℚ) / ((r i : ℚ) * (r j : ℚ))) =
        (r i : ℚ) * (r j : ℚ) * (μ i - μ j) ^ 2 +
          (1 / (B H H : ℚ)) *
            ((B (B.primitiveProjection H (v i j)) (B.primitiveProjection H (v i j)) : ℚ) /
              ((r i : ℚ) * (r j : ℚ))) := fun i j ↦ by
    have hprojQ :
        (B (B.primitiveProjection H (v i j)) (B.primitiveProjection H (v i j)) : ℚ) =
          (B H H : ℚ) * ((B H H : ℚ) * (B (v i j) (v i j) : ℚ) - (B H (v i j) : ℚ) ^ 2) := by
      exact_mod_cast B.norm_primitiveProjection_eq hB H (v i j)
    have hHv : (B H (v i j) : ℚ) = (r i : ℚ) * (r j : ℚ) * (μ i - μ j) := by
      simp only [v, μ, surfacePolarizedSlope_def, map_sub, map_zsmul, zsmul_eq_mul,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp [hri_ne i, hri_ne j]
    rw [hprojQ, hHv]; field_simp [hH_ne, hri_ne i, hri_ne j]; ring
  have hsum_eq :
      (B H H : ℚ) *
          ∑ i : Fin m, ∑ j : Fin m with i < j, (B (v i j) (v i j) : ℚ) / ((r i : ℚ) * (r j : ℚ)) =
        (∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) * (μ i - μ j) ^ 2) +
          (1 / (B H H : ℚ)) *
            ∑ i : Fin m, ∑ j : Fin m with i < j,
              (B (B.primitiveProjection H (v i j)) (B.primitiveProjection H (v i j)) : ℚ) /
                ((r i : ℚ) * (r j : ℚ)) := by
    rw [Finset.mul_sum]
    calc ∑ i : Fin m, (B H H : ℚ) *
            ∑ j : Fin m with i < j, (B (v i j) (v i j) : ℚ) / ((r i : ℚ) * (r j : ℚ))
        = ∑ i : Fin m, ∑ j : Fin m with i < j,
            (B H H : ℚ) * ((B (v i j) (v i j) : ℚ) / ((r i : ℚ) * (r j : ℚ))) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : Fin m, ∑ j : Fin m with i < j,
            ((r i : ℚ) * (r j : ℚ) * (μ i - μ j) ^ 2 + (1 / (B H H : ℚ)) *
              ((B (B.primitiveProjection H (v i j)) (B.primitiveProjection H (v i j)) : ℚ) /
                ((r i : ℚ) * (r j : ℚ)))) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmul := congrArg (fun x : ℚ ↦ (B H H : ℚ) * x) halg
  calc (B H H : ℚ) * ((surfaceBogomolovDisc B R C₁ C₂ : ℚ) / (R : ℚ))
      = (B H H : ℚ) *
            (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) -
          (1 / (R : ℚ)) * ((B H H : ℚ) *
            ∑ i : Fin m, ∑ j : Fin m with i < j,
              (B (v i j) (v i j) : ℚ) / ((r i : ℚ) * (r j : ℚ))) := by rw [hmul]; ring
    _ = _ := by rw [hsum_eq]; ring

/-- **Hodge-Index Lower Bound for the Bogomolov Discriminant of a Filtration.**
When `B.HasHodgeIndexAt H`, every primitive projection has nonpositive self-pairing, so
`H^2 · Δ(E) / r ≥ H^2 ∑ Δ(gr_i) / r_i - (1 / r) ∑_{i < j} r_i r_j (μ_i - μ_j)^2`. -/
theorem bogomolovDiscriminant_hn_hodgeIndex_ge (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm)
    {H : N} (hH : B.HasHodgeIndexAt H) {m : ℕ} (hm : 0 < m)
    (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) (c₁ : Fin m → N) (c₂ : Fin m → ℤ) :
    let R : ℕ := ∑ i : Fin m, r i
    let C₁ : N := ∑ i : Fin m, c₁ i
    let C₂ : ℤ := whitneySecondChern B c₁ c₂
    let μ : Fin m → ℚ := fun i ↦ surfacePolarizedSlope B H (r i) (c₁ i)
    (B H H : ℚ) *
        (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) -
      (1 / (R : ℚ)) *
        (∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) * (μ i - μ j) ^ 2) ≤
      (B H H : ℚ) * ((surfaceBogomolovDisc B R C₁ C₂ : ℚ) / (R : ℚ)) := by
  intro R C₁ C₂ μ
  have hH_pos : 0 < B H H := hH.self_pos
  have hexp := (bogomolovDiscriminant_twistInvariant_hn B hB H 0 hH_pos.ne' hm r hr c₁ c₂).2
  dsimp only at hexp
  have hnonpos :
      ∑ i : Fin m, ∑ j : Fin m with i < j,
          (B (B.primitiveProjection H ((r j : ℤ) • c₁ i - (r i : ℤ) • c₁ j))
            (B.primitiveProjection H ((r j : ℤ) • c₁ i - (r i : ℤ) • c₁ j)) : ℚ) /
              ((r i : ℚ) * (r j : ℚ)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦
      div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact_mod_cast hH.nonpos_of_mem (B.primitiveProjection_mem_primitiveSubmodule H _)
  have hH_posQ : (0 : ℚ) < (B H H : ℚ) := Int.cast_pos.mpr hH_pos
  have hrem_nonpos := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (1 / ((R : ℚ) * (B H H : ℚ))) by positivity) hnonpos
  linarith

/-- Normalized-slope Hodge-index form (`ν_i = μ_i / H^2`):
`Δ(E) / r ≥ ∑ Δ(gr_i) / r_i - (H^2 / r) ∑_{i < j} r_i r_j (ν_i - ν_j)^2`. -/
theorem bogomolovDiscriminant_hn_normalizedSlope_ge (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm)
    {H : N} (hH : B.HasHodgeIndexAt H) {m : ℕ} (hm : 0 < m)
    (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) (c₁ : Fin m → N) (c₂ : Fin m → ℤ) :
    let R : ℕ := ∑ i : Fin m, r i
    let C₁ : N := ∑ i : Fin m, c₁ i
    let C₂ : ℤ := whitneySecondChern B c₁ c₂
    let ν : Fin m → ℚ := fun i ↦ surfacePolarizedSlope B H (r i) (c₁ i) / (B H H : ℚ)
    (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) -
      ((B H H : ℚ) / (R : ℚ)) *
        (∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) * (ν i - ν j) ^ 2) ≤
      (surfaceBogomolovDisc B R C₁ C₂ : ℚ) / (R : ℚ) := by
  intro R C₁ C₂ ν
  have hH_pos : (0 : ℚ) < (B H H : ℚ) := Int.cast_pos.mpr hH.self_pos
  have hH_ne : (B H H : ℚ) ≠ 0 := hH_pos.ne'
  have hge := bogomolovDiscriminant_hn_hodgeIndex_ge B hB hH hm r hr c₁ c₂
  dsimp only at hge
  have hscale :
      ∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) *
          (surfacePolarizedSlope B H (r i) (c₁ i) - surfacePolarizedSlope B H (r j) (c₁ j)) ^ 2 =
        (B H H : ℚ) ^ 2 *
          ∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) * (ν i - ν j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [ν]; field_simp [hH_ne]
  rw [hscale] at hge
  have hdiv := div_le_div_of_nonneg_right hge hH_pos.le
  rw [mul_div_cancel_left₀ _ hH_ne] at hdiv
  have hrew :
      ((B H H : ℚ) *
          (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) -
        1 / (R : ℚ) * ((B H H : ℚ) ^ 2 *
          ∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) * (ν i - ν j) ^ 2)) /
          (B H H : ℚ) =
        (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) -
          (B H H : ℚ) / (R : ℚ) *
            ∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) * (ν i - ν j) ^ 2 := by
    field_simp [hH_ne]
  rwa [hrew] at hdiv

/-- **Bhatia–Davis Bogomolov Lower Bound for a Filtration.**
If all graded slopes lie in `[μ_min, μ_max]` and `B.HasHodgeIndexAt H`, then
`H^2 · Δ(E) + R^2 (μ_max - μ) (μ - μ_min) ≥ R · H^2 ∑ Δ(gr_i) / r_i`. -/
theorem bogomolovDiscriminant_hn_bhatiaDavis_ge (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm)
    {H : N} (hH : B.HasHodgeIndexAt H) {m : ℕ} (hm : 0 < m)
    (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) (c₁ : Fin m → N) (c₂ : Fin m → ℤ)
    (μ_min μ_max : ℚ)
    (hmin : ∀ i, μ_min ≤ surfacePolarizedSlope B H (r i) (c₁ i))
    (hmax : ∀ i, surfacePolarizedSlope B H (r i) (c₁ i) ≤ μ_max) :
    let R : ℕ := ∑ i : Fin m, r i
    let C₁ : N := ∑ i : Fin m, c₁ i
    let C₂ : ℤ := whitneySecondChern B c₁ c₂
    let μ : ℚ := surfacePolarizedSlope B H R C₁
    (R : ℚ) * (B H H : ℚ) *
        (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) ≤
      (B H H : ℚ) * (surfaceBogomolovDisc B R C₁ C₂ : ℚ) +
        (R : ℚ) ^ 2 * (μ_max - μ) * (μ - μ_min) := by
  intro R C₁ C₂ μ
  have hR_pos : 0 < R := lt_of_lt_of_le (hr ⟨0, hm⟩)
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (r i)) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
  have hR_posQ : (0 : ℚ) < (R : ℚ) := Nat.cast_pos.mpr hR_pos
  have hR_ne : (R : ℚ) ≠ 0 := hR_posQ.ne'
  have hge := bogomolovDiscriminant_hn_hodgeIndex_ge B hB hH hm r hr c₁ c₂
  dsimp only at hge
  have hmul := mul_le_mul_of_nonneg_left hge hR_posQ.le
  have hR_sum : (R : ℚ) = ∑ i : Fin m, (r i : ℚ) := by simp [R]
  have havg : (R : ℚ) * μ = ∑ i : Fin m, (r i : ℚ) * surfacePolarizedSlope B H (r i) (c₁ i) := by
    have hpt : ∀ i : Fin m, (r i : ℚ) * surfacePolarizedSlope B H (r i) (c₁ i) =
        (B H (c₁ i) : ℚ) := fun i ↦ by
      rw [surfacePolarizedSlope_def]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hr i).ne')
    simp_rw [hpt]
    rw [show μ = (B H C₁ : ℚ) / (R : ℚ) from rfl, mul_div_cancel₀ _ hR_ne]
    exact_mod_cast map_sum (B H) c₁ Finset.univ
  have hbd := sum_pairwise_rank_sq_slope_diff_le_bhatiaDavis
    (fun i ↦ (r i : ℚ)) (fun i ↦ surfacePolarizedSlope B H (r i) (c₁ i))
    (fun i ↦ Nat.cast_nonneg _) (R : ℚ) μ μ_min μ_max hR_sum havg hmin hmax
  have hLHS_eq :
      (R : ℚ) * ((B H H : ℚ) * ((surfaceBogomolovDisc B R C₁ C₂ : ℚ) / (R : ℚ))) =
        (B H H : ℚ) * (surfaceBogomolovDisc B R C₁ C₂ : ℚ) := by field_simp [hR_ne]
  have hRHS_eq :
      (R : ℚ) * ((B H H : ℚ) *
          (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) -
        1 / (R : ℚ) * ∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) *
          (surfacePolarizedSlope B H (r i) (c₁ i) - surfacePolarizedSlope B H (r j) (c₁ j)) ^ 2) =
        (R : ℚ) * (B H H : ℚ) *
          (∑ i : Fin m, (surfaceBogomolovDisc B (r i) (c₁ i) (c₂ i) : ℚ) / (r i : ℚ)) -
        ∑ i : Fin m, ∑ j : Fin m with i < j, (r i : ℚ) * (r j : ℚ) *
          (surfacePolarizedSlope B H (r i) (c₁ i) -
            surfacePolarizedSlope B H (r j) (c₁ j)) ^ 2 := by field_simp [hR_ne]
  rw [hLHS_eq, hRHS_eq] at hmul; linarith

end BogomolovDiscriminant

/-! ### Non-Degenerate Polarized Surface Witness -/

section Witnesses

/-- Concrete non-degenerate witness on the hyperbolic Néron–Severi lattice `ℤ × ℤ` equipped with
`B = polarizedRankTwoForm 1` (`H = (1, 0)`, `H^2 = 2`, `B.HasHodgeIndexAt H`), exhibiting a rank-2
filtration with strictly distinct slopes `μ_0 = 2 > μ_1 = 0`, nonzero primitive projection
`(0, -2)`, strict Hodge-index gap, and exact Bogomolov twist invariance. -/
theorem exists_polarizedSurface_hn_bogomolov_witness :
    let B := LinearMap.BilinForm.polarizedRankTwoForm 1
    let H : ℤ × ℤ := (1, 0)
    let c₁ : Fin 2 → ℤ × ℤ := ![((1 : ℤ), (1 : ℤ)), ((0 : ℤ), (0 : ℤ))]
    let c₂ : Fin 2 → ℤ := ![0, 0]
    let r : Fin 2 → ℕ := ![1, 1]
    B.HasHodgeIndexAt H ∧
      surfacePolarizedSlope B H (r 1) (c₁ 1) < surfacePolarizedSlope B H (r 0) (c₁ 0) ∧
      surfaceBogomolovDisc B 2 (c₁ 0 + c₁ 1) (whitneySecondChern B c₁ c₂) = 0 ∧
      surfaceBogomolovDisc B 2 ((c₁ 0 + c₁ 1) + ((2 : ℕ) : ℤ) • H)
        (twistedSurfaceSecondChern B 2 (c₁ 0 + c₁ 1) H (whitneySecondChern B c₁ c₂)) = 0 ∧
      (B H H : ℚ) * (surfaceBogomolovDisc B 2 (c₁ 0 + c₁ 1) (whitneySecondChern B c₁ c₂) : ℚ) >
        2 * (B H H : ℚ) *
            ((surfaceBogomolovDisc B (r 0) (c₁ 0) (c₂ 0) : ℚ) / (r 0 : ℚ) +
              (surfaceBogomolovDisc B (r 1) (c₁ 1) (c₂ 1) : ℚ) / (r 1 : ℚ)) -
          (r 0 : ℚ) * (r 1 : ℚ) *
            (surfacePolarizedSlope B H (r 0) (c₁ 0) -
              surfacePolarizedSlope B H (r 1) (c₁ 1)) ^ 2 := by
  intro B H c₁ c₂ r
  have hH : B.HasHodgeIndexAt H := LinearMap.BilinForm.hasHodgeIndexAt_polarizedRankTwoForm le_rfl
  have hBHH : B H H = 2 := by simp [B, H, LinearMap.BilinForm.polarizedRankTwoForm_apply]
  have hc10 : B H (c₁ 0) = 2 := by simp [B, H, c₁, LinearMap.BilinForm.polarizedRankTwoForm_apply]
  have hc11 : B H (c₁ 1) = 0 := by simp [B, H, c₁, LinearMap.BilinForm.polarizedRankTwoForm_apply]
  have hμ0 : surfacePolarizedSlope B H (r 0) (c₁ 0) = 2 := by
    simp [surfacePolarizedSlope_def, r, hc10]
  have hμ1 : surfacePolarizedSlope B H (r 1) (c₁ 1) = 0 := by
    simp [surfacePolarizedSlope_def, r, hc11]
  have hW : whitneySecondChern B c₁ c₂ = 0 := by
    rw [whitneySecondChern_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hf0 : (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
    have hf1 : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    rw [hf0, hf1]; simp [B, c₁, c₂, LinearMap.BilinForm.polarizedRankTwoForm_apply]
  have hBsum : B (c₁ 0 + c₁ 1) (c₁ 0 + c₁ 1) = 0 := by
    simp [B, c₁, LinearMap.BilinForm.polarizedRankTwoForm_apply]
  have hΔ : surfaceBogomolovDisc B 2 (c₁ 0 + c₁ 1) (whitneySecondChern B c₁ c₂) = 0 := by
    rw [hW, surfaceBogomolovDisc_def, hBsum]; norm_num
  have htwist : surfaceBogomolovDisc B 2 ((c₁ 0 + c₁ 1) + ((2 : ℕ) : ℤ) • H)
      (twistedSurfaceSecondChern B 2 (c₁ 0 + c₁ 1) H (whitneySecondChern B c₁ c₂)) = 0 := by
    rw [surfaceBogomolovDisc_twist B (LinearMap.BilinForm.isSymm_polarizedRankTwoForm 1), hΔ]
  refine ⟨hH, by linarith, hΔ, htwist, ?_⟩
  rw [hΔ, hμ0, hμ1, hBHH]; simp [r, c₂, surfaceBogomolovDisc_def]

end Witnesses
end
end AlgebraicGeometry.LangerFrobeniusStability
