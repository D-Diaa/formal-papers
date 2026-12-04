module

public import PaperLib.Analysis.Approximation.ReluNetwork.CoveringNumber
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TaylorIntegral

import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Multivariate Hölder Spaces, Continuous Extensions, Taylor Remainders, and Composite Classes

This module develops multivariate Hölder spaces on open and closed hyperboxes in `Fin d → ℝ`,
canonical continuous extensions from open boxes to closed boxes, multivariate Taylor remainder
estimates, and hierarchical composite Hölder function classes with intrinsic smoothness and
effective dimension:

1. **Hyperboxes and affine rescaling (`openBox`, `closedBox`, `affineToUnit`, `affineFromUnit`)**:
   topological, convexity, compactness, closure, and `UniqueDiffOn` properties of open and closed
   hyperboxes `(a, b)^d` and `[a, b]^d`, together with affine bijections between `[a, b]^d` and
   `unitCubeSet d = [0, 1]^d`.
2. **Multivariate Hölder balls (`holderOrder`, `IsHolderBall`, `boxExtend`)**:
   smoothness order `holderOrder β = ⌈β⌉₊ - 1`, restriction to open subsets, global Hölder
   continuity with exponent `min β 1` on open hyperboxes, affine rescaling to `(0, 1)^d`,
   canonical continuous extension `boxExtend` to closed hyperboxes preserving pointwise bounds and
   interval images, and multivariate Taylor remainder estimates on `openBox` and `closedBox`.
3. **Composite Hölder classes (`effectiveSmoothness`, `intrinsicIndex`, `intrinsicDim`,
   `intrinsicSmoothness`, `evalCompositeLayers`, `CompositeHolderClass`)**:
   hierarchical layerwise composition of `β_i`-Hölder functions depending on `t_i` variables,
   effective smoothness `β_j * ∏_{l > j} min β_l 1`, bottleneck ratio inequality
   `div_le_intrinsic_ratio`, and identification of `CompositeHolderClass` members on the entire
   closed box `closedBox (d 0) a₀ b₀` with the composition of their `boxExtend` extensions.
4. **Non-vacuity and negative witnesses**:
   explicit non-constant linear witness in `IsHolderBall`, non-constant two-layer witness in
   `CompositeHolderClass`, and negative witnesses failing both predicates.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set
open scoped Topology

namespace ReluNetwork

/-! ### 1. Hyperboxes and Affine Rescaling -/

section Hyperboxes

/-- Open hyperbox `(a, b)^d` in `Fin d → ℝ`. -/
def openBox (d : ℕ) (a b : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioo a b

/-- Definitional expansion of `ReluNetwork.openBox`. -/
theorem openBox_def (d : ℕ) (a b : ℝ) :
    openBox d a b = Set.pi Set.univ fun _ ↦ Set.Ioo a b := by rfl

/-- Membership characterization for `ReluNetwork.openBox`. -/
@[simp, grind =] theorem mem_openBox {d : ℕ} {a b : ℝ} {z : Fin d → ℝ} :
    z ∈ openBox d a b ↔ ∀ i, z i ∈ Set.Ioo a b := by
  rw [openBox_def, Set.mem_pi]; simp only [Set.mem_univ, forall_true_left]

/-- Closed hyperbox `[a, b]^d` in `Fin d → ℝ`. -/
def closedBox (d : ℕ) (a b : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc a b

/-- Definitional expansion of `ReluNetwork.closedBox`. -/
theorem closedBox_def (d : ℕ) (a b : ℝ) :
    closedBox d a b = Set.pi Set.univ fun _ ↦ Set.Icc a b := by rfl

/-- Membership characterization for `ReluNetwork.closedBox`. -/
@[simp, grind =] theorem mem_closedBox {d : ℕ} {a b : ℝ} {z : Fin d → ℝ} :
    z ∈ closedBox d a b ↔ ∀ i, z i ∈ Set.Icc a b := by
  rw [closedBox_def, Set.mem_pi]; simp only [Set.mem_univ, forall_true_left]

/-- The closed hyperbox `[0, 1]^d` coincides with `unitCubeSet d`. -/
@[simp, grind =] theorem closedBox_zero_one_eq_unitCubeSet (d : ℕ) :
    closedBox d 0 1 = unitCubeSet d := by
  rw [closedBox_def, unitCubeSet_def]

/-- The symmetric closed hyperbox `[-R, R]^d` coincides with `boxSet d R`. -/
@[simp, grind =] theorem closedBox_neg_eq_boxSet (d : ℕ) (R : ℝ) :
    closedBox d (-R) R = boxSet d R := by
  rw [closedBox_def, boxSet_def]

/-- Every open hyperbox `(a, b)^d` is contained in `[a, b]^d`. -/
theorem openBox_subset_closedBox (d : ℕ) (a b : ℝ) :
    openBox d a b ⊆ closedBox d a b :=
  fun _ hz ↦ mem_closedBox.mpr fun i ↦ Set.Ioo_subset_Icc_self (mem_openBox.mp hz i)

/-- Every closed hyperbox `[a, b]^d` with `-R ≤ a` and `b ≤ R` lies inside `boxSet d R`. -/
theorem closedBox_subset_boxSet {d : ℕ} {a b R : ℝ} (ha : -R ≤ a) (hb : b ≤ R) :
    closedBox d a b ⊆ boxSet d R := fun _ hz ↦
  mem_boxSet.mpr fun i ↦ ⟨ha.trans (mem_closedBox.mp hz i).1, (mem_closedBox.mp hz i).2.trans hb⟩

/-- Every open hyperbox `(a, b)^d` is open in `Fin d → ℝ`. -/
theorem isOpen_openBox (d : ℕ) (a b : ℝ) : IsOpen (openBox d a b) := by
  rw [openBox_def]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- Every closed hyperbox `[a, b]^d` is closed in `Fin d → ℝ`. -/
theorem isClosed_closedBox (d : ℕ) (a b : ℝ) : IsClosed (closedBox d a b) := by
  rw [closedBox_def]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every closed hyperbox `[a, b]^d` is compact in `Fin d → ℝ`. -/
theorem isCompact_closedBox (d : ℕ) (a b : ℝ) : IsCompact (closedBox d a b) := by
  rw [closedBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every open hyperbox `(a, b)^d` is convex. -/
theorem convex_openBox (d : ℕ) (a b : ℝ) : Convex ℝ (openBox d a b) := by
  rw [openBox_def]; exact convex_pi fun _ _ ↦ convex_Ioo a b

/-- Every closed hyperbox `[a, b]^d` is convex. -/
theorem convex_closedBox (d : ℕ) (a b : ℝ) : Convex ℝ (closedBox d a b) := by
  rw [closedBox_def]; exact convex_pi fun _ _ ↦ convex_Icc a b

/-- When `a < b`, the open hyperbox `(a, b)^d` is nonempty. -/
theorem nonempty_openBox {d : ℕ} {a b : ℝ} (hab : a < b) : (openBox d a b).Nonempty :=
  ⟨fun _ ↦ (a + b) / 2, mem_openBox.mpr fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- When `a < b`, the closure of `(a, b)^d` equals `[a, b]^d`. -/
theorem closure_openBox {d : ℕ} {a b : ℝ} (hab : a < b) :
    closure (openBox d a b) = closedBox d a b := by
  rw [openBox_def, closedBox_def, closure_pi_set]; simp [closure_Ioo hab.ne]

/-- Every open hyperbox `(a, b)^d` has unique derivatives everywhere. -/
theorem uniqueDiffOn_openBox (d : ℕ) (a b : ℝ) : UniqueDiffOn ℝ (openBox d a b) :=
  (isOpen_openBox d a b).uniqueDiffOn

/-- Every closed hyperbox `[a, b]^d` with `a < b` has unique derivatives everywhere. -/
theorem uniqueDiffOn_closedBox (d : ℕ) {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (closedBox d a b) := by
  rw [closedBox_def]; exact UniqueDiffOn.pi fun _ _ ↦ uniqueDiffOn_Icc hab

/-- Affine rescaling from `[a, b]^d` to `[0, 1]^d`. -/
def affineToUnit (d : ℕ) (a b : ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (z i - a) / (b - a)

/-- Definitional expansion of `ReluNetwork.affineToUnit`. -/
theorem affineToUnit_def (d : ℕ) (a b : ℝ) (z : Fin d → ℝ) :
    affineToUnit d a b z = fun i ↦ (z i - a) / (b - a) := by rfl

/-- Coordinate evaluation of `ReluNetwork.affineToUnit`. -/
@[simp, grind =] theorem affineToUnit_apply (d : ℕ) (a b : ℝ) (z : Fin d → ℝ) (i : Fin d) :
    affineToUnit d a b z i = (z i - a) / (b - a) := by rfl

/-- Affine rescaling from `[0, 1]^d` to `[a, b]^d`. -/
def affineFromUnit (d : ℕ) (a b : ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ a + (b - a) * u i

/-- Definitional expansion of `ReluNetwork.affineFromUnit`. -/
theorem affineFromUnit_def (d : ℕ) (a b : ℝ) (u : Fin d → ℝ) :
    affineFromUnit d a b u = fun i ↦ a + (b - a) * u i := by rfl

/-- Coordinate evaluation of `ReluNetwork.affineFromUnit`. -/
@[simp, grind =] theorem affineFromUnit_apply (d : ℕ) (a b : ℝ) (u : Fin d → ℝ) (i : Fin d) :
    affineFromUnit d a b u i = a + (b - a) * u i := by rfl

/-- `affineFromUnit d a b` is the right inverse of `affineToUnit d a b` when `a ≠ b`. -/
theorem affineFromUnit_affineToUnit {d : ℕ} {a b : ℝ} (hab : a ≠ b) (z : Fin d → ℝ) :
    affineFromUnit d a b (affineToUnit d a b z) = z := by
  ext i; have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [affineFromUnit_apply, affineToUnit_apply]; field_simp [hba]; ring

/-- `affineToUnit d a b` is the right inverse of `affineFromUnit d a b` when `a ≠ b`. -/
theorem affineToUnit_affineFromUnit {d : ℕ} {a b : ℝ} (hab : a ≠ b) (u : Fin d → ℝ) :
    affineToUnit d a b (affineFromUnit d a b u) = u := by
  ext i; have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [affineToUnit_apply, affineFromUnit_apply]; field_simp [hba]; ring

/-- `affineToUnit d a b` maps `openBox d a b` into `openBox d 0 1` when `a < b`. -/
theorem mapsTo_affineToUnit_openBox {d : ℕ} {a b : ℝ} (hab : a < b) :
    Set.MapsTo (affineToUnit d a b) (openBox d a b) (openBox d 0 1) := by
  intro z hz; rw [mem_openBox] at hz ⊢; intro i
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_pos (sub_pos.mpr (hz i).1) hba,
    by rw [affineToUnit_apply, div_lt_one hba]; linarith [(hz i).2]⟩

/-- `affineFromUnit d a b` maps `openBox d 0 1` into `openBox d a b` when `a < b`. -/
theorem mapsTo_affineFromUnit_openBox {d : ℕ} {a b : ℝ} (hab : a < b) :
    Set.MapsTo (affineFromUnit d a b) (openBox d 0 1) (openBox d a b) := by
  intro u hu; rw [mem_openBox] at hu ⊢; intro i
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨by simp only [affineFromUnit_apply]; nlinarith [(hu i).1],
    by simp only [affineFromUnit_apply]; nlinarith [(hu i).2]⟩

/-- Preimage of `openBox d a b` under `affineFromUnit d a b` is `openBox d 0 1` when `a < b`. -/
theorem preimage_affineFromUnit_openBox {d : ℕ} {a b : ℝ} (hab : a < b) :
    affineFromUnit d a b ⁻¹' openBox d a b = openBox d 0 1 := by
  ext u
  refine ⟨fun hu ↦ ?_, fun hu ↦ mapsTo_affineFromUnit_openBox hab hu⟩
  simpa [affineToUnit_affineFromUnit hab.ne] using mapsTo_affineToUnit_openBox hab hu

/-- `affineToUnit d a b` maps `closedBox d a b` into `unitCubeSet d` when `a < b`. -/
theorem mapsTo_affineToUnit_closedBox {d : ℕ} {a b : ℝ} (hab : a < b) :
    Set.MapsTo (affineToUnit d a b) (closedBox d a b) (unitCubeSet d) := by
  intro z hz; rw [mem_closedBox] at hz; rw [mem_unitCubeSet]; intro i
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr (hz i).1) hba.le,
    by rw [affineToUnit_apply, div_le_one hba]; linarith [(hz i).2]⟩

/-- `affineFromUnit d a b` maps `unitCubeSet d` into `closedBox d a b` when `a ≤ b`. -/
theorem mapsTo_affineFromUnit_closedBox {d : ℕ} {a b : ℝ} (hab : a ≤ b) :
    Set.MapsTo (affineFromUnit d a b) (unitCubeSet d) (closedBox d a b) := by
  intro u hu; rw [mem_unitCubeSet] at hu; rw [mem_closedBox]; intro i
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  simp only [affineFromUnit_apply]
  exact ⟨by nlinarith [(hu i).1], by nlinarith [(hu i).2]⟩

/-- Exact norm-scaling identity for `affineFromUnit d a b`. -/
theorem norm_affineFromUnit_sub (d : ℕ) (a b : ℝ) (u v : Fin d → ℝ) :
    ‖affineFromUnit d a b u - affineFromUnit d a b v‖ = |b - a| * ‖u - v‖ := by
  have hdiff : affineFromUnit d a b u - affineFromUnit d a b v = (b - a) • (u - v) := by
    ext i; simp [affineFromUnit_apply]; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs]

/-- Norm-scaling identity for `affineFromUnit d a b` when `a ≤ b`. -/
theorem norm_affineFromUnit_sub_of_le {d : ℕ} {a b : ℝ} (hab : a ≤ b) (u v : Fin d → ℝ) :
    ‖affineFromUnit d a b u - affineFromUnit d a b v‖ = (b - a) * ‖u - v‖ := by
  rw [norm_affineFromUnit_sub, abs_of_nonneg (sub_nonneg.mpr hab)]

/-- Norm-scaling upper bound for `affineFromUnit d a b` when `a ≤ b`. -/
theorem norm_affineFromUnit_sub_le {d : ℕ} {a b : ℝ} (hab : a ≤ b) (u v : Fin d → ℝ) :
    ‖affineFromUnit d a b u - affineFromUnit d a b v‖ ≤ (b - a) * ‖u - v‖ :=
  (norm_affineFromUnit_sub_of_le hab u v).le

private def affineFromUnitCAM (d : ℕ) (a b : ℝ) : (Fin d → ℝ) →ᴬ[ℝ] (Fin d → ℝ) where
  toFun := affineFromUnit d a b
  linear := (b - a) • LinearMap.id
  map_vadd' x v := by
    ext i; simp [vadd_eq_add, affineFromUnit_apply]; ring
  cont := continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))

private lemma affineFromUnitCAM_contLinear (d : ℕ) (a b : ℝ) :
    (affineFromUnitCAM d a b).contLinear =
      (b - a) • ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  ext v i; rfl

private lemma norm_affineFromUnitCAM_contLinear_le {d : ℕ} {a b : ℝ} (hab : a ≤ b) :
    ‖(affineFromUnitCAM d a b).contLinear‖ ≤ b - a := by
  rw [affineFromUnitCAM_contLinear]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hab) ContinuousLinearMap.norm_id_le

end Hyperboxes

/-! ### 2. Multivariate Hölder Balls, Continuous Extension, and Taylor Remainder -/

section HolderBalls

/-- Integer derivative order `⌈β⌉₊ - 1` associated with Hölder smoothness `β > 0`. -/
def holderOrder (β : ℝ) : ℕ :=
  Nat.ceil β - 1

/-- Definitional expansion of `ReluNetwork.holderOrder`. -/
theorem holderOrder_def (β : ℝ) : holderOrder β = Nat.ceil β - 1 := by rfl

/-- When `β > 0`, `holderOrder β + 1 = Nat.ceil β`. -/
theorem holderOrder_add_one_eq_ceil {β : ℝ} (hβ : 0 < β) :
    holderOrder β + 1 = Nat.ceil β :=
  Nat.sub_add_cancel (Nat.ceil_pos.mpr hβ)

/-- `holderOrder β ≤ Nat.ceil β`. -/
theorem holderOrder_le_ceil (β : ℝ) : holderOrder β ≤ Nat.ceil β :=
  Nat.sub_le _ _

/-- When `β > 0`, the fractional Hölder exponent `β - holderOrder β` is strictly positive. -/
theorem holderOrder_pos_sub {β : ℝ} (hβ : 0 < β) : 0 < β - (holderOrder β : ℝ) :=
  sub_pos.mpr (Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr hβ) Nat.zero_lt_one))

/-- When `β > 0`, the fractional Hölder exponent `β - holderOrder β` is at most `1`. -/
theorem sub_holderOrder_le_one {β : ℝ} (hβ : 0 < β) : β - (holderOrder β : ℝ) ≤ 1 := by
  have hceil : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
  have heq : (Nat.ceil β : ℝ) = (holderOrder β : ℝ) + 1 := by
    exact_mod_cast (holderOrder_add_one_eq_ceil hβ).symm
  linarith

/-- When `0 < β ≤ 1`, `holderOrder β = 0`. -/
theorem holderOrder_eq_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : holderOrder β = 0 := by
  have hle : Nat.ceil β ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hβ1)
  have hpos : 1 ≤ Nat.ceil β := Nat.ceil_pos.mpr hβ0
  rw [holderOrder_def]; omega

/-- When `1 < β`, `1 ≤ holderOrder β`. -/
theorem one_le_holderOrder {β : ℝ} (hβ : 1 < β) : 1 ≤ holderOrder β := by
  have hceil : 1 < Nat.ceil β := Nat.lt_ceil.mpr (by exact_mod_cast hβ)
  rw [holderOrder_def]; omega

/-- Multivariate Hölder ball of smoothness `β > 0` and radius `K` on `S ⊆ Fin d → ℝ`. -/
def IsHolderBall (d : ℕ) (β K : ℝ) (S : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) : Prop :=
  0 < β ∧
  ContDiffOn ℝ (holderOrder β) f S ∧
  (∀ k ≤ holderOrder β, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ k f S x‖ ≤ K) ∧
  (∀ x ∈ S, ∀ y ∈ S,
    ‖iteratedFDerivWithin ℝ (holderOrder β) f S x -
      iteratedFDerivWithin ℝ (holderOrder β) f S y‖ ≤
      K * ‖x - y‖ ^ (β - (holderOrder β : ℝ)))

/-- Characterization of `ReluNetwork.IsHolderBall`. -/
theorem isHolderBall_iff (d : ℕ) (β K : ℝ) (S : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsHolderBall d β K S f ↔
      0 < β ∧
      ContDiffOn ℝ (holderOrder β) f S ∧
      (∀ k ≤ holderOrder β, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ k f S x‖ ≤ K) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖iteratedFDerivWithin ℝ (holderOrder β) f S x -
          iteratedFDerivWithin ℝ (holderOrder β) f S y‖ ≤
          K * ‖x - y‖ ^ (β - (holderOrder β : ℝ))) :=
  Iff.rfl

/-- Pointwise bound `|f x| ≤ K` on `S` for functions in `IsHolderBall`. -/
theorem IsHolderBall.abs_le {d : ℕ} {β K : ℝ} {S : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K S f) {x : Fin d → ℝ} (hx : x ∈ S) :
    |f x| ≤ K := by
  simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hf.2.2.1 0 (Nat.zero_le _) x hx

/-- Nonnegativity of `K` whenever `S` is nonempty and `IsHolderBall d β K S f` holds. -/
theorem IsHolderBall.nonneg_radius {d : ℕ} {β K : ℝ} {S : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K S f) (hS : S.Nonempty) : 0 ≤ K :=
  let ⟨x, hx⟩ := hS; (abs_nonneg (f x)).trans (hf.abs_le hx)

/-- Monotonicity of `IsHolderBall` with respect to the radius `K`. -/
theorem IsHolderBall.mono_radius {d : ℕ} {β K₁ K₂ : ℝ} {S : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K₁ S f) (hK : K₁ ≤ K₂) :
    IsHolderBall d β K₂ S f :=
  ⟨hf.1, hf.2.1, fun k hk x hx ↦ (hf.2.2.1 k hk x hx).trans hK,
    fun x hx y hy ↦ (hf.2.2.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Restriction of `IsHolderBall` to an open subset `U ⊆ S`. -/
theorem IsHolderBall.mono_open {d : ℕ} {β K : ℝ} {U S : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K S f) (hUS : U ⊆ S) (hU : IsOpen U) :
    IsHolderBall d β K U f := by
  have hcongr : ∀ x ∈ U, ∀ k : ℕ,
      iteratedFDerivWithin ℝ k f U x = iteratedFDerivWithin ℝ k f S x := fun x hx k ↦ by
    refine iteratedFDerivWithin_congr_set ?_ k
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ⟨fun _ ↦ hUS hy, fun _ ↦ hy⟩
  refine ⟨hf.1, hf.2.1.mono hUS, fun k hk x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hcongr x hx k]; exact hf.2.2.1 k hk x (hUS hx)
  · rw [hcongr x hx (holderOrder β), hcongr y hy (holderOrder β)]
    exact hf.2.2.2 x (hUS hx) y (hUS hy)

private lemma norm_iteratedFDerivWithin_zero_sub_eq_abs {d : ℕ} (S : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) :
    ‖iteratedFDerivWithin ℝ 0 f S x - iteratedFDerivWithin ℝ 0 f S y‖ = |f x - f y| := by
  have h1 : iteratedFDerivWithin ℝ 0 f S x - iteratedFDerivWithin ℝ 0 f S y =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ Fin d → ℝ) (f x - f y) := by
    ext v; simp [iteratedFDerivWithin_zero_apply]
  rw [h1, ContinuousMultilinearMap.norm_constOfIsEmpty, Real.norm_eq_abs]

/-- Global `(min β 1)`-Hölder continuity on `openBox d a b` for functions in `IsHolderBall`. -/
theorem IsHolderBall.holder_min_one_openBox {d : ℕ} {β K a b : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K (openBox d a b) f)
    {x y : Fin d → ℝ} (hx : x ∈ openBox d a b) (hy : y ∈ openBox d a b) :
    |f x - f y| ≤ K * ‖x - y‖ ^ min β 1 := by
  by_cases hβ1 : β ≤ 1
  · have hs0 : holderOrder β = 0 := holderOrder_eq_zero hf.1 hβ1
    have hlip := hf.2.2.2 x hx y hy
    rw [hs0] at hlip
    simp only [Nat.cast_zero, sub_zero] at hlip
    rwa [← norm_iteratedFDerivWithin_zero_sub_eq_abs (openBox d a b) f x y, min_eq_left hβ1]
  · have hβgt : 1 < β := lt_of_not_ge hβ1
    have hs1 : 1 ≤ holderOrder β := one_le_holderOrder hβgt
    have hdiff := (hf.2.1.of_le (by exact_mod_cast hs1)).differentiableOn one_ne_zero
    have hbound : ∀ z ∈ openBox d a b, ‖fderivWithin ℝ f (openBox d a b) z‖ ≤ K := fun z hz ↦ by
      rw [← norm_iteratedFDerivWithin_one f (uniqueDiffOn_openBox d a b z hz)]
      exact hf.2.2.1 1 hs1 z hz
    have hmvt := (convex_openBox d a b).norm_image_sub_le_of_norm_fderivWithin_le
      hdiff hbound hy hx
    simpa [Real.norm_eq_abs, min_eq_right hβgt.le] using hmvt

/-- Affine rescaling of a function in `IsHolderBall` from `openBox d a b` to `openBox d 0 1`. -/
theorem IsHolderBall.rescale_to_unit {d : ℕ} {β K a b : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hab : a < b) (hf : IsHolderBall d β K (openBox d a b) f) :
    IsHolderBall d β (K * (max 1 (b - a)) ^ Nat.ceil β) (openBox d 0 1)
      (f ∘ affineFromUnit d a b) := by
  let g := affineFromUnitCAM d a b
  have hpre : g ⁻¹' openBox d a b = openBox d 0 1 := preimage_affineFromUnit_openBox hab
  have hft : HasFTaylorSeriesUpToOn (holderOrder β) (f ∘ g)
      (fun u k ↦ (ftaylorSeriesWithin ℝ f (openBox d a b) (g u) k).compContinuousLinearMap
        fun _ ↦ g.contLinear)
      (openBox d 0 1) := by
    rw [← hpre]
    exact (hf.2.1.ftaylorSeriesWithin (uniqueDiffOn_openBox d a b)).comp_continuousAffineMap g
  have hder : ∀ k ≤ holderOrder β, ∀ u ∈ openBox d 0 1,
      iteratedFDerivWithin ℝ k (f ∘ affineFromUnit d a b) (openBox d 0 1) u =
        (iteratedFDerivWithin ℝ k f (openBox d a b)
          (affineFromUnit d a b u)).compContinuousLinearMap
          fun _ ↦ g.contLinear := fun k hk u hu ↦ by
    have h1 := hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by exact_mod_cast hk)
      (uniqueDiffOn_openBox d 0 1) hu
    have h2 := (hf.2.1.ftaylorSeriesWithin
      (uniqueDiffOn_openBox d a b)).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k)
        (by exact_mod_cast hk) (uniqueDiffOn_openBox d a b) (mapsTo_affineFromUnit_openBox hab hu)
    change iteratedFDerivWithin ℝ k (f ∘ g) (openBox d 0 1) u = _
    have hgu : g u = affineFromUnit d a b u := rfl
    rw [← h1, hgu, h2]
  have hK0 : 0 ≤ K := hf.nonneg_radius (nonempty_openBox hab)
  have hba0 : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hM1 : 1 ≤ max 1 (b - a) := le_max_left _ _
  have hMba : b - a ≤ max 1 (b - a) := le_max_right _ _
  have hlin : ‖g.contLinear‖ ≤ b - a := norm_affineFromUnitCAM_contLinear_le hab.le
  refine ⟨hf.1, hft.contDiffOn, ?_, ?_⟩
  · intro k hk u hu
    rw [hder k hk u hu]
    have hop := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDerivWithin ℝ k f (openBox d a b) (affineFromUnit d a b u))
      (fun _ : Fin k ↦ g.contLinear)
    have hprod : ∏ _ : Fin k, ‖g.contLinear‖ ≤ (b - a) ^ k := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) hlin k
    have hpow : (b - a) ^ k ≤ (max 1 (b - a)) ^ Nat.ceil β :=
      (pow_le_pow_left₀ hba0 hMba k).trans
        (pow_le_pow_right₀ hM1 (hk.trans (holderOrder_le_ceil β)))
    exact hop.trans ((mul_le_mul (hf.2.2.1 k hk _ (mapsTo_affineFromUnit_openBox hab hu)) hprod
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hK0).trans (mul_le_mul_of_nonneg_left hpow hK0))
  · intro u hu v hv
    set s := holderOrder β
    rw [hder s le_rfl u hu, hder s le_rfl v hv]
    have hsub :
        (iteratedFDerivWithin ℝ s f (openBox d a b)
            (affineFromUnit d a b u)).compContinuousLinearMap (fun _ ↦ g.contLinear) -
          (iteratedFDerivWithin ℝ s f (openBox d a b)
            (affineFromUnit d a b v)).compContinuousLinearMap (fun _ ↦ g.contLinear) =
        (iteratedFDerivWithin ℝ s f (openBox d a b) (affineFromUnit d a b u) -
          iteratedFDerivWithin ℝ s f (openBox d a b)
            (affineFromUnit d a b v)).compContinuousLinearMap (fun _ ↦ g.contLinear) := by
      ext w; rfl
    rw [hsub]
    have hop := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDerivWithin ℝ s f (openBox d a b) (affineFromUnit d a b u) -
        iteratedFDerivWithin ℝ s f (openBox d a b) (affineFromUnit d a b v))
      (fun _ : Fin s ↦ g.contLinear)
    have hprod : ∏ _ : Fin s, ‖g.contLinear‖ ≤ (b - a) ^ s := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) hlin s
    have hlip := hf.2.2.2 (affineFromUnit d a b u) (mapsTo_affineFromUnit_openBox hab hu)
      (affineFromUnit d a b v) (mapsTo_affineFromUnit_openBox hab hv)
    have hrpow : ((b - a) * ‖u - v‖) ^ (β - (s : ℝ)) =
        (b - a) ^ (β - (s : ℝ)) * ‖u - v‖ ^ (β - (s : ℝ)) :=
      Real.mul_rpow hba0 (norm_nonneg _)
    have hpow_comb : (b - a) ^ (β - (s : ℝ)) * (b - a) ^ s = (b - a) ^ β := by
      rw [← Real.rpow_natCast (b - a) s, ← Real.rpow_add (sub_pos.mpr hab), sub_add_cancel]
    have hpow_le : (b - a) ^ β ≤ (max 1 (b - a)) ^ Nat.ceil β :=
      (Real.rpow_le_rpow hba0 hMba hf.1.le).trans
        (by simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hM1 (Nat.le_ceil β))
    calc ‖_‖
        ≤ ‖iteratedFDerivWithin ℝ s f (openBox d a b) (affineFromUnit d a b u) -
            iteratedFDerivWithin ℝ s f (openBox d a b) (affineFromUnit d a b v)‖ *
            ∏ _ : Fin s, ‖g.contLinear‖ := hop
      _ ≤ (K * ‖affineFromUnit d a b u - affineFromUnit d a b v‖ ^ (β - (s : ℝ))) *
            (b - a) ^ s :=
          mul_le_mul hlip hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (mul_nonneg hK0 (Real.rpow_nonneg (norm_nonneg _) _))
      _ = K * (b - a) ^ β * ‖u - v‖ ^ (β - (s : ℝ)) := by
          rw [norm_affineFromUnit_sub_of_le hab.le u v, hrpow, ← hpow_comb]; ring
      _ ≤ K * (max 1 (b - a)) ^ Nat.ceil β * ‖u - v‖ ^ (β - (s : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK0)
            (Real.rpow_nonneg (norm_nonneg _) _)

/-- Canonical boundary extension of a function from `openBox d a b` to `closedBox d a b`,
defined at `x` by the filter limit along `𝓝[openBox d a b] x`. -/
def boxExtend (d : ℕ) (a b : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  limUnder (𝓝[openBox d a b] x) f

/-- Definitional expansion of `ReluNetwork.boxExtend`. -/
theorem boxExtend_def (d : ℕ) (a b : ℝ) (f : (Fin d → ℝ) → ℝ) :
    boxExtend d a b f = fun x ↦ limUnder (𝓝[openBox d a b] x) f := by rfl

/-- Pointwise evaluation of `ReluNetwork.boxExtend`. -/
@[simp, grind =] theorem boxExtend_apply (d : ℕ) (a b : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    boxExtend d a b f x = limUnder (𝓝[openBox d a b] x) f := by rfl

private lemma nhdsWithin_openBox_neBot {d : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin d → ℝ} (hx : x ∈ closedBox d a b) :
    (𝓝[openBox d a b] x).NeBot := by
  rw [← closure_openBox hab] at hx
  exact mem_closure_iff_nhdsWithin_neBot.mp hx

/-- Along `𝓝[openBox d a b] x` at any point `x ∈ closedBox d a b`, a function in `IsHolderBall`
converges to `boxExtend d a b f x`. -/
theorem IsHolderBall.tendsto_boxExtend {d : ℕ} {β K a b : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hab : a < b) (hf : IsHolderBall d β K (openBox d a b) f)
    {x : Fin d → ℝ} (hx : x ∈ closedBox d a b) :
    Tendsto f (𝓝[openBox d a b] x) (𝓝 (boxExtend d a b f x)) := by
  have hne : (𝓝[openBox d a b] x).NeBot := nhdsWithin_openBox_neBot hab hx
  have hK0 : 0 ≤ K := hf.nonneg_radius (nonempty_openBox hab)
  set r : ℝ := min β 1
  have hrpos : 0 < r := lt_min hf.1 zero_lt_one
  have hcauchy : Cauchy (Filter.map f (𝓝[openBox d a b] x)) := by
    rw [Metric.cauchy_iff]
    refine ⟨hne.map f, fun ε hε ↦ ?_⟩
    set M : ℝ := K + 1
    have hMpos : 0 < M := by linarith
    set δ : ℝ := (ε / (2 * M)) ^ r⁻¹
    have hδpos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (mul_pos two_pos hMpos)) _
    refine ⟨f '' (Metric.ball x (δ / 2) ∩ openBox d a b), Filter.image_mem_map (inter_mem
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (half_pos hδpos))) self_mem_nhdsWithin), ?_⟩
    rintro y ⟨u, ⟨hu_b, hu_o⟩, rfl⟩ z ⟨v, ⟨hv_b, hv_o⟩, rfl⟩
    have hdist : ‖u - v‖ < δ := by
      rw [← dist_eq_norm]
      exact (dist_triangle_right u v x).trans_lt (by
        have hu' : dist u x < δ / 2 := by simpa [Metric.mem_ball] using hu_b
        have hv' : dist v x < δ / 2 := by simpa [Metric.mem_ball] using hv_b
        linarith)
    have hrpow : ‖u - v‖ ^ r ≤ ε / (2 * M) :=
      (Real.rpow_le_rpow (norm_nonneg _) hdist.le hrpos.le).trans_eq
        (Real.rpow_inv_rpow (div_pos hε (mul_pos two_pos hMpos)).le hrpos.ne')
    rw [Real.dist_eq]
    calc |f u - f v| ≤ K * ‖u - v‖ ^ r := hf.holder_min_one_openBox hu_o hv_o
      _ ≤ M * (ε / (2 * M)) :=
          mul_le_mul (by linarith) hrpow (Real.rpow_nonneg (norm_nonneg _) _) hMpos.le
      _ = ε / 2 := by field_simp [hMpos.ne']
      _ < ε := half_lt_self hε
  obtain ⟨c, hc⟩ := CompleteSpace.complete hcauchy
  change Tendsto f (𝓝[openBox d a b] x) (𝓝 c) at hc
  rwa [show boxExtend d a b f x = c from hc.limUnder_eq]

/-- On `openBox d a b`, `boxExtend d a b f` agrees with `f`. -/
theorem IsHolderBall.boxExtend_eq_of_mem_openBox {d : ℕ} {β K a b : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K (openBox d a b) f)
    {x : Fin d → ℝ} (hx : x ∈ openBox d a b) :
    boxExtend d a b f x = f x := by
  have hcont : ContinuousAt f x :=
    hf.2.1.continuousOn.continuousAt ((isOpen_openBox d a b).mem_nhds hx)
  rw [boxExtend_apply, (isOpen_openBox d a b).nhdsWithin_eq hx]
  exact hcont.tendsto.limUnder_eq

/-- If `f` is already `ContinuousOn` `closedBox d a b`, then `boxExtend d a b f` agrees with `f`
on `closedBox d a b`. -/
theorem boxExtend_eq_of_continuousOn {d : ℕ} {a b : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hab : a < b) (hf_cont : ContinuousOn f (closedBox d a b))
    {x : Fin d → ℝ} (hx : x ∈ closedBox d a b) :
    boxExtend d a b f x = f x := by
  have hne : (𝓝[openBox d a b] x).NeBot := nhdsWithin_openBox_neBot hab hx
  exact ((hf_cont x hx).mono_left (nhdsWithin_mono x (openBox_subset_closedBox d a b))).limUnder_eq

/-- `boxExtend d a b f` preserves the global `(min β 1)`-Hölder bound on `closedBox d a b`. -/
theorem IsHolderBall.abs_boxExtend_sub_le {d : ℕ} {β K a b : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hab : a < b) (hf : IsHolderBall d β K (openBox d a b) f)
    {x y : Fin d → ℝ} (hx : x ∈ closedBox d a b) (hy : y ∈ closedBox d a b) :
    |boxExtend d a b f x - boxExtend d a b f y| ≤ K * ‖x - y‖ ^ min β 1 := by
  have hnx : (𝓝[openBox d a b] x).NeBot := nhdsWithin_openBox_neBot hab hx
  have hny : (𝓝[openBox d a b] y).NeBot := nhdsWithin_openBox_neBot hab hy
  let F := (𝓝[openBox d a b] x) ×ˢ (𝓝[openBox d a b] y)
  have hlhs : Tendsto (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |f p.1 - f p.2|) F
      (𝓝 |boxExtend d a b f x - boxExtend d a b f y|) :=
    (((hf.tendsto_boxExtend hab hx).comp tendsto_fst).sub
      ((hf.tendsto_boxExtend hab hy).comp tendsto_snd)).abs
  have hrhs : Tendsto (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ K * ‖p.1 - p.2‖ ^ min β 1) F
      (𝓝 (K * ‖x - y‖ ^ min β 1)) := by
    refine tendsto_const_nhds.mul ?_
    have hsub : Tendsto (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 - p.2) F (𝓝 (x - y)) :=
      ((tendsto_fst : Tendsto Prod.fst F (𝓝[openBox d a b] x)).mono_right nhdsWithin_le_nhds).sub
        ((tendsto_snd : Tendsto Prod.snd F (𝓝[openBox d a b] y)).mono_right nhdsWithin_le_nhds)
    exact (Real.continuous_rpow_const (le_min hf.1.le zero_le_one)).continuousAt.tendsto.comp
      hsub.norm
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [Filter.prod_mem_prod (s := openBox d a b) (t := openBox d a b)
    self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  exact hf.holder_min_one_openBox hp.1 hp.2

/-- Continuity of `boxExtend d a b f` on `closedBox d a b`. -/
theorem IsHolderBall.continuousOn_boxExtend {d : ℕ} {β K a b : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hab : a < b) (hf : IsHolderBall d β K (openBox d a b) f) :
    ContinuousOn (boxExtend d a b f) (closedBox d a b) := by
  intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
  set r : ℝ := min β 1
  have hrpos : 0 < r := lt_min hf.1 zero_lt_one
  have hK0 : 0 ≤ K := hf.nonneg_radius (nonempty_openBox hab)
  set M : ℝ := K + 1
  have hMpos : 0 < M := by linarith
  refine ⟨(ε / M) ^ r⁻¹, Real.rpow_pos_of_pos (div_pos hε hMpos) _, fun y hy hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist
  have hrpow : ‖y - x‖ ^ r ≤ ε / M :=
    (Real.rpow_le_rpow (norm_nonneg _) hdist.le hrpos.le).trans_eq
      (Real.rpow_inv_rpow (div_pos hε hMpos).le hrpos.ne')
  rw [Real.dist_eq]
  calc |boxExtend d a b f y - boxExtend d a b f x|
      ≤ K * ‖y - x‖ ^ r := hf.abs_boxExtend_sub_le hab hy hx
    _ ≤ K * (ε / M) := mul_le_mul_of_nonneg_left hrpow hK0
    _ < M * (ε / M) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hMpos)
    _ = ε := by field_simp [hMpos.ne']

/-- Pointwise bound `|boxExtend d a b f x| ≤ K` on `closedBox d a b`. -/
theorem IsHolderBall.abs_boxExtend_le {d : ℕ} {β K a b : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hab : a < b) (hf : IsHolderBall d β K (openBox d a b) f)
    {x : Fin d → ℝ} (hx : x ∈ closedBox d a b) :
    |boxExtend d a b f x| ≤ K := by
  have hne : (𝓝[openBox d a b] x).NeBot := nhdsWithin_openBox_neBot hab hx
  exact le_of_tendsto (hf.tendsto_boxExtend hab hx).abs
    (eventually_nhdsWithin_of_forall fun _ hu ↦ hf.abs_le hu)

/-- `boxExtend d a b f` maps `closedBox d a b` into `[a', b']` whenever `f` maps `openBox d a b`
into `(a', b')`. -/
theorem IsHolderBall.boxExtend_mem_Icc {d : ℕ} {β K a b a' b' : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hab : a < b) (hf : IsHolderBall d β K (openBox d a b) f)
    (hmem : ∀ u ∈ openBox d a b, f u ∈ Set.Ioo a' b')
    {x : Fin d → ℝ} (hx : x ∈ closedBox d a b) :
    boxExtend d a b f x ∈ Set.Icc a' b' := by
  have hne : (𝓝[openBox d a b] x).NeBot := nhdsWithin_openBox_neBot hab hx
  exact isClosed_Icc.mem_of_tendsto (hf.tendsto_boxExtend hab hx)
    (eventually_nhdsWithin_of_forall fun u hu ↦ Set.Ioo_subset_Icc_self (hmem u hu))

/-- Bundled properties of the canonical continuous extension `boxExtend d a b f`. -/
theorem IsHolderBall.exists_boxExtend {d : ℕ} {β K a b : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hab : a < b) (hf : IsHolderBall d β K (openBox d a b) f) :
    ContinuousOn (boxExtend d a b f) (closedBox d a b) ∧
    Set.EqOn (boxExtend d a b f) f (openBox d a b) ∧
    (∀ x ∈ closedBox d a b, |boxExtend d a b f x| ≤ K) ∧
    (∀ a' b' : ℝ, a' ≤ b' → (∀ u ∈ openBox d a b, f u ∈ Set.Ioo a' b') →
      ∀ x ∈ closedBox d a b, boxExtend d a b f x ∈ Set.Icc a' b') ∧
    (∀ x ∈ closedBox d a b, ∀ y ∈ closedBox d a b,
      |boxExtend d a b f x - boxExtend d a b f y| ≤ K * ‖x - y‖ ^ min β 1) :=
  ⟨hf.continuousOn_boxExtend hab, fun _ hx ↦ hf.boxExtend_eq_of_mem_openBox hx,
   fun _ hx ↦ hf.abs_boxExtend_le hab hx, fun _ _ _ hmem _ hx ↦ hf.boxExtend_mem_Icc hab hmem hx,
   fun _ hx _ hy ↦ hf.abs_boxExtend_sub_le hab hx hy⟩

private lemma integral_one_sub_pow (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ n = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hsub; rw [hsub, integral_pow]; norm_num

/-- Multivariate Taylor remainder bound on `openBox d a b` for `IsHolderBall`. -/
theorem IsHolderBall.taylor_remainder_openBox {d : ℕ} {β K a b : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderBall d β K (openBox d a b) f)
    {c x : Fin d → ℝ} (hc : c ∈ openBox d a b) (hx : x ∈ openBox d a b) :
    |f x - ∑ k ∈ Finset.range (holderOrder β + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c)| ≤
      ((holderOrder β).factorial : ℝ)⁻¹ * K * ‖x - c‖ ^ β := by
  have hK0 : 0 ≤ K := hf.nonneg_radius ⟨c, hc⟩
  have hα0 : 0 ≤ β - (holderOrder β : ℝ) := (holderOrder_pos_sub hf.1).le
  cases hs : holderOrder β with
  | zero =>
    rw [zero_add, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply]
    have hlip := hf.2.2.2 x hx c hc
    rw [hs] at hlip
    simp only [Nat.cast_zero, sub_zero] at hlip
    rwa [← norm_iteratedFDerivWithin_zero_sub_eq_abs (openBox d a b) f x c]
  | succ s' =>
    let D : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) (fun _ ↦ x - c)
    let D₀ : ℝ := iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ x - c)
    have hcd : ContDiffOn ℝ (s' + 1) f (openBox d a b) := by simpa [hs] using hf.2.1
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, c + t • (x - c) ∈ openBox d a b := fun t ht ↦
      (convex_openBox d a b).add_smul_sub_mem hc hx ht
    have hcont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (s' + 1 : ℕ∞) f (c + t • (x - c)) :=
      fun t ht ↦ by exact_mod_cast hcd.contDiffAt ((isOpen_openBox d a b).mem_nhds (hseg t ht))
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := c) (y := x - c)
      (n := s') (by simpa using hcont)
    rw [add_sub_cancel] at htay
    have hfac : ((s' + 1).factorial : ℝ)⁻¹ = (s'.factorial : ℝ)⁻¹ * ((s' + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    have hlast : ((s' + 1).factorial : ℝ)⁻¹ * D₀ =
        (s'.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ s' * D₀ := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_pow s', hfac, mul_assoc]
    have hint_f : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ s' * D t) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hderiv := (hcont t ht).continuousAt_iteratedFDeriv (k := s' + 1)
        (by exact_mod_cast le_rfl)
      have h1 : ContinuousAt (fun u : ℝ ↦ c + u • (x - c)) t := by fun_prop
      have h2 : ContinuousAt (fun u : ℝ ↦ iteratedFDeriv ℝ (s' + 1) f (c + u • (x - c))) t :=
        ContinuousAt.comp (g := fun y ↦ iteratedFDeriv ℝ (s' + 1) f y)
          (f := fun u : ℝ ↦ c + u • (x - c)) hderiv h1
      have hcomp : ContinuousAt D t :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (s' + 1) ↦ Fin d → ℝ)
          ℝ (fun _ ↦ x - c)).cont.continuousAt.comp h2
      exact ((continuousAt_const.sub continuousAt_id).pow s' |>.mul hcomp).continuousWithinAt
    have hint_c : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ s' * D₀) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow s' |>.mul continuous_const).intervalIntegrable 0 1
    have hdiff : f x - ∑ k ∈ Finset.range (s' + 1 + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c) =
        (s'.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ s' * (D t - D₀) := by
      rw [Finset.sum_range_succ, htay]; simp only [smul_eq_mul]; rw [hlast]
      have hcongr : ∫ t in (0 : ℝ)..1, ((1 - t) ^ s' * D t - (1 - t) ^ s' * D₀) =
          ∫ t in (0 : ℝ)..1, (1 - t) ^ s' * (D t - D₀) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [← hcongr, intervalIntegral.integral_sub hint_f hint_c]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have heq_w : ∀ z ∈ openBox d a b,
        iteratedFDeriv ℝ (s' + 1) f z = iteratedFDerivWithin ℝ (s' + 1) f (openBox d a b) z :=
      fun z hz ↦ (iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_openBox d a b)
        (hcd.contDiffAt ((isOpen_openBox d a b).mem_nhds hz)) hz).symm
    have hα0' : 0 ≤ β - ((s' + 1 : ℕ) : ℝ) := by rw [← hs]; exact hα0
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(1 - t) ^ s' * (D t - D₀)‖ ≤ (1 - t) ^ s' * (K * ‖x - c‖ ^ β) := fun t ht ↦ by
      have h1mt : 0 ≤ (1 - t) ^ s' := pow_nonneg (sub_nonneg.mpr ht.2) _
      rw [norm_mul, Real.norm_of_nonneg h1mt]
      refine mul_le_mul_of_nonneg_left ?_ h1mt
      dsimp only [D, D₀]
      have hop := (iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) -
        iteratedFDeriv ℝ (s' + 1) f c).le_opNorm (fun _ ↦ x - c)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
      have hlip := hf.2.2.2 (c + t • (x - c)) (hseg t ht) c hc
      rw [hs, ← heq_w _ (hseg t ht), ← heq_w c hc] at hlip
      have hdist : ‖(c + t • (x - c)) - c‖ ≤ ‖x - c‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hrpow := Real.rpow_le_rpow (norm_nonneg _) hdist hα0'
      have hcomb : ‖x - c‖ ^ (β - ((s' + 1 : ℕ) : ℝ)) * ‖x - c‖ ^ (s' + 1) = ‖x - c‖ ^ β := by
        by_cases hxc : ‖x - c‖ = 0
        · rw [hxc, Real.zero_rpow hf.1.ne', zero_pow (Nat.succ_ne_zero s'), mul_zero]
        · have hpos : 0 < ‖x - c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxc)
          rw [← Real.rpow_natCast ‖x - c‖ (s' + 1), ← Real.rpow_add hpos, sub_add_cancel]
      change ‖(iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) -
          iteratedFDeriv ℝ (s' + 1) f c) (fun _ ↦ x - c)‖ ≤ _
      calc _ ≤ ‖iteratedFDeriv ℝ (s' + 1) f (c + t • (x - c)) -
            iteratedFDeriv ℝ (s' + 1) f c‖ * ‖x - c‖ ^ (s' + 1) := hop
        _ ≤ (K * ‖(c + t • (x - c)) - c‖ ^ (β - ((s' + 1 : ℕ) : ℝ))) * ‖x - c‖ ^ (s' + 1) :=
            mul_le_mul_of_nonneg_right hlip (pow_nonneg (norm_nonneg _) _)
        _ ≤ (K * ‖x - c‖ ^ (β - ((s' + 1 : ℕ) : ℝ))) * ‖x - c‖ ^ (s' + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hK0)
              (pow_nonneg (norm_nonneg _) _)
        _ = K * ‖x - c‖ ^ β := by rw [mul_assoc, hcomb]
    have hint_diff : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ s' * (D t - D₀)) volume 0 1 := by
      have hcongr : (fun t : ℝ ↦ (1 - t) ^ s' * (D t - D₀)) =
          (fun t : ℝ ↦ (1 - t) ^ s' * D t - (1 - t) ^ s' * D₀) := funext fun t ↦ by ring
      rw [hcongr]; exact hint_f.sub hint_c
    have hint_bound : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ s' * (K * ‖x - c‖ ^ β))
        volume 0 1 :=
      ((continuous_const.sub continuous_id).pow s' |>.mul continuous_const).intervalIntegrable 0 1
    have hnorm_int := (intervalIntegral.norm_integral_le_integral_norm zero_le_one
      (f := fun t : ℝ ↦ (1 - t) ^ s' * (D t - D₀))).trans
      (intervalIntegral.integral_mono_on zero_le_one hint_diff.norm hint_bound hpt)
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_one_sub_pow s'] at hnorm_int
    calc (s'.factorial : ℝ)⁻¹ * |∫ t in (0 : ℝ)..1, (1 - t) ^ s' * (D t - D₀)|
        ≤ (s'.factorial : ℝ)⁻¹ * (((s' + 1 : ℕ) : ℝ)⁻¹ * (K * ‖x - c‖ ^ β)) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((s' + 1).factorial : ℝ)⁻¹ * K * ‖x - c‖ ^ β := by rw [hfac]; ring

/-- Multivariate Taylor remainder bound extended to `closedBox d a b` for `boxExtend d a b f`. -/
theorem IsHolderBall.taylor_remainder_boxExtend {d : ℕ} {β K a b : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hab : a < b) (hf : IsHolderBall d β K (openBox d a b) f)
    {c x : Fin d → ℝ} (hc : c ∈ openBox d a b) (hx : x ∈ closedBox d a b) :
    |boxExtend d a b f x - ∑ k ∈ Finset.range (holderOrder β + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c)| ≤
      ((holderOrder β).factorial : ℝ)⁻¹ * K * ‖x - c‖ ^ β := by
  have hne : (𝓝[openBox d a b] x).NeBot := nhdsWithin_openBox_neBot hab hx
  let P : (Fin d → ℝ) → ℝ := fun u ↦
    ∑ k ∈ Finset.range (holderOrder β + 1),
      (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ u - c)
  have hPcont : Continuous P := by
    change Continuous fun u ↦ ∑ k ∈ Finset.range (holderOrder β + 1),
      (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ u - c)
    induction Finset.range (holderOrder β + 1) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      have hk_cont : Continuous (fun u : Fin d → ℝ ↦
          (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ u - c)) :=
        continuous_const.mul ((iteratedFDeriv ℝ k f c).cont.comp
          (continuous_pi fun _ ↦ continuous_id.sub continuous_const))
      exact hk_cont.add ih
  have hlhs : Tendsto (fun u ↦ |f u - P u|) (𝓝[openBox d a b] x)
      (𝓝 |boxExtend d a b f x - P x|) :=
    ((hf.tendsto_boxExtend hab hx).sub
      (hPcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).abs
  have hrhs : Tendsto (fun u ↦ ((holderOrder β).factorial : ℝ)⁻¹ * K * ‖u - c‖ ^ β)
      (𝓝[openBox d a b] x) (𝓝 (((holderOrder β).factorial : ℝ)⁻¹ * K * ‖x - c‖ ^ β)) := by
    refine tendsto_const_nhds.mul ?_
    have hu : Tendsto (fun u : Fin d → ℝ ↦ u - c) (𝓝[openBox d a b] x) (𝓝 (x - c)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds
    exact (Real.continuous_rpow_const hf.1.le).continuousAt.tendsto.comp hu.norm
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (eventually_nhdsWithin_of_forall fun u hu ↦ hf.taylor_remainder_openBox hc hu)

end HolderBalls

/-! ### 3. Composite Hölder Class and Intrinsic Smoothness -/

section CompositeHolder

/-- Effective smoothness `β_j^* = β_j * ∏_{l > j} min (β_l) 1` of layer `j`. -/
def effectiveSmoothness (q : ℕ) (β : Fin (q + 1) → ℝ) (j : Fin (q + 1)) : ℝ :=
  β j * ∏ l ∈ Finset.Ioi j, min (β l) 1

/-- Definitional expansion of `ReluNetwork.effectiveSmoothness`. -/
theorem effectiveSmoothness_def (q : ℕ) (β : Fin (q + 1) → ℝ) (j : Fin (q + 1)) :
    effectiveSmoothness q β j = β j * ∏ l ∈ Finset.Ioi j, min (β l) 1 := by rfl

/-- Positivity of `effectiveSmoothness` whenever all layer smoothnesses are positive. -/
theorem effectiveSmoothness_pos {q : ℕ} {β : Fin (q + 1) → ℝ} (hβ : ∀ l, 0 < β l)
    (j : Fin (q + 1)) : 0 < effectiveSmoothness q β j :=
  mul_pos (hβ j) (Finset.prod_pos fun l _ ↦ lt_min (hβ l) zero_lt_one)

/-- Bottleneck layer index `i^* : Fin (q + 1)` maximizing `t_i / effectiveSmoothness q β i`. -/
def intrinsicIndex (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) : Fin (q + 1) :=
  Classical.choose (Finset.univ.exists_max_image
    (fun i : Fin (q + 1) ↦ (t i : ℝ) / effectiveSmoothness q β i) Finset.univ_nonempty)

/-- Intrinsic dimension `t_{i^*}` of the bottleneck layer. -/
def intrinsicDim (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) : ℕ :=
  t (intrinsicIndex q t β)

/-- Definitional expansion of `ReluNetwork.intrinsicDim`. -/
theorem intrinsicDim_def (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) :
    intrinsicDim q t β = t (intrinsicIndex q t β) := by rfl

/-- Intrinsic effective smoothness `β_{i^*}^*` of the bottleneck layer. -/
def intrinsicSmoothness (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) : ℝ :=
  effectiveSmoothness q β (intrinsicIndex q t β)

/-- Definitional expansion of `ReluNetwork.intrinsicSmoothness`. -/
theorem intrinsicSmoothness_def (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) :
    intrinsicSmoothness q t β = effectiveSmoothness q β (intrinsicIndex q t β) := by rfl

/-- Positivity of `intrinsicSmoothness` whenever all layer smoothnesses are positive. -/
theorem intrinsicSmoothness_pos {q : ℕ} (t : Fin (q + 1) → ℕ) {β : Fin (q + 1) → ℝ}
    (hβ : ∀ l, 0 < β l) : 0 < intrinsicSmoothness q t β :=
  effectiveSmoothness_pos hβ (intrinsicIndex q t β)

/-- Bottleneck ratio inequality: `(t j : ℝ) / effectiveSmoothness q β j` is bounded above by
`(intrinsicDim q t β : ℝ) / intrinsicSmoothness q t β`. -/
theorem div_le_intrinsic_ratio (q : ℕ) (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ)
    (j : Fin (q + 1)) :
    (t j : ℝ) / effectiveSmoothness q β j ≤
      (intrinsicDim q t β : ℝ) / intrinsicSmoothness q t β :=
  (Classical.choose_spec (Finset.univ.exists_max_image
    (fun i : Fin (q + 1) ↦ (t i : ℝ) / effectiveSmoothness q β i) Finset.univ_nonempty)).2
    j (Finset.mem_univ j)

/-- Reciprocal bottleneck ratio inequality when all `t_i > 0` and `β_i > 0`. -/
theorem intrinsicSmoothness_div_intrinsicDim_le {q : ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} (ht : ∀ i, 0 < t i) (hβ : ∀ i, 0 < β i) (j : Fin (q + 1)) :
    intrinsicSmoothness q t β / (intrinsicDim q t β : ℝ) ≤
      effectiveSmoothness q β j / (t j : ℝ) := by
  have h1 := div_le_intrinsic_ratio q t β j
  have htj : (0 : ℝ) < (t j : ℝ) := by exact_mod_cast ht j
  have hti : (0 : ℝ) < (intrinsicDim q t β : ℝ) := by exact_mod_cast ht (intrinsicIndex q t β)
  have hbj : 0 < effectiveSmoothness q β j := effectiveSmoothness_pos hβ j
  have hbi : 0 < intrinsicSmoothness q t β := intrinsicSmoothness_pos t hβ
  rw [div_le_div_iff₀ hbj hbi] at h1
  rw [div_le_div_iff₀ hti htj]
  linarith

/-- Recursive evaluation of the first `i` layers of a hierarchical composition. -/
def evalCompositeUpTo {q : ℕ} (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ)
    (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
    (i : Fin (q + 2)) (z : Fin (d 0) → ℝ) : Fin (d i) → ℝ :=
  Fin.induction (motive := fun i : Fin (q + 2) ↦ (Fin (d 0) → ℝ) → (Fin (d i) → ℝ))
    (fun z ↦ z)
    (fun i prev z j ↦ hcomp i j fun k ↦ prev z (vars i j k))
    i z

/-- Base evaluation `evalCompositeUpTo` at layer `0` is the identity. -/
@[simp, grind =] theorem evalCompositeUpTo_zero {q : ℕ} (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ)
    (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ)
    (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
    (z : Fin (d 0) → ℝ) :
    evalCompositeUpTo d t hcomp vars 0 z = z := by rfl

/-- Inductive step of `evalCompositeUpTo` at `i.succ`. -/
@[simp, grind =] theorem evalCompositeUpTo_succ {q : ℕ} (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ)
    (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ)
    (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
    (i : Fin (q + 1)) (z : Fin (d 0) → ℝ) (j : Fin (d i.succ)) :
    evalCompositeUpTo d t hcomp vars i.succ z j =
      hcomp i j fun k ↦ evalCompositeUpTo d t hcomp vars i.castSucc z (vars i j k) := by
  dsimp [evalCompositeUpTo]

/-- Full evaluation of all `q + 1` hierarchical composition layers. -/
def evalCompositeLayers {q : ℕ} (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ)
    (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
    (z : Fin (d 0) → ℝ) : Fin (d (Fin.last (q + 1))) → ℝ :=
  evalCompositeUpTo d t hcomp vars (Fin.last (q + 1)) z

/-- Definitional expansion of `ReluNetwork.evalCompositeLayers`. -/
theorem evalCompositeLayers_def {q : ℕ} (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ)
    (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
    (z : Fin (d 0) → ℝ) :
    evalCompositeLayers d t hcomp vars z =
      evalCompositeUpTo d t hcomp vars (Fin.last (q + 1)) z := by rfl

/-- Evaluation of the layerwise `boxExtend`-extended composite representation. -/
def evalCompositeExt {q : ℕ} (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (a b : Fin (q + 2) → ℝ)
    (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ)
    (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
    (z : Fin (d 0) → ℝ) : Fin (d (Fin.last (q + 1))) → ℝ :=
  evalCompositeLayers d t
    (fun i j ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j)) vars z

/-- Definitional expansion of `ReluNetwork.evalCompositeExt`. -/
theorem evalCompositeExt_def {q : ℕ} (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (a b : Fin (q + 2) → ℝ)
    (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ)
    (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
    (z : Fin (d 0) → ℝ) :
    evalCompositeExt d t a b hcomp vars z =
      evalCompositeLayers d t
        (fun i j ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j)) vars z := by rfl

/-- Hierarchical composite Hölder function class `CompositeHolderClass q d t β a₀ b₀ K`. -/
def CompositeHolderClass (q : ℕ) (d : Fin (q + 2) → ℕ) (t : Fin (q + 1) → ℕ)
    (β : Fin (q + 1) → ℝ) (a₀ b₀ K : ℝ) :
    Set ((Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)) :=
  {g | ∃ (a b : Fin (q + 2) → ℝ)
      (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
      (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ),
      a 0 = a₀ ∧ b 0 = b₀ ∧ (∀ i, a i < b i ∧ |a i| ≤ K ∧ |b i| ≤ K) ∧
      (∀ i j, IsHolderBall (t i) (β i) K
        (openBox (t i) (a i.castSucc) (b i.castSucc)) (hcomp i j)) ∧
      (∀ i j, ∀ u ∈ openBox (t i) (a i.castSucc) (b i.castSucc),
        hcomp i j u ∈ Set.Ioo (a i.succ) (b i.succ)) ∧
      ContinuousOn g (closedBox (d 0) a₀ b₀) ∧
      ∀ z ∈ openBox (d 0) a₀ b₀, g z = evalCompositeLayers d t hcomp vars z}

/-- Membership characterization for `ReluNetwork.CompositeHolderClass`. -/
theorem mem_compositeHolderClass_iff (q : ℕ) (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) (a₀ b₀ K : ℝ)
    (g : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)) :
    g ∈ CompositeHolderClass q d t β a₀ b₀ K ↔
      ∃ (a b : Fin (q + 2) → ℝ)
        (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
        (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ),
        a 0 = a₀ ∧ b 0 = b₀ ∧ (∀ i, a i < b i ∧ |a i| ≤ K ∧ |b i| ≤ K) ∧
        (∀ i j, IsHolderBall (t i) (β i) K
          (openBox (t i) (a i.castSucc) (b i.castSucc)) (hcomp i j)) ∧
        (∀ i j, ∀ u ∈ openBox (t i) (a i.castSucc) (b i.castSucc),
          hcomp i j u ∈ Set.Ioo (a i.succ) (b i.succ)) ∧
        ContinuousOn g (closedBox (d 0) a₀ b₀) ∧
        ∀ z ∈ openBox (d 0) a₀ b₀, g z = evalCompositeLayers d t hcomp vars z :=
  Iff.rfl

private lemma evalCompositeUpTo_open_prop {q : ℕ} {d : Fin (q + 2) → ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} {a b : Fin (q + 2) → ℝ} {K : ℝ}
    (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
    {hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ}
    (hh : ∀ i j, IsHolderBall (t i) (β i) K
      (openBox (t i) (a i.castSucc) (b i.castSucc)) (hcomp i j))
    (himg : ∀ i j, ∀ u ∈ openBox (t i) (a i.castSucc) (b i.castSucc),
      hcomp i j u ∈ Set.Ioo (a i.succ) (b i.succ))
    {z : Fin (d 0) → ℝ} (hz : z ∈ openBox (d 0) (a 0) (b 0)) (i : Fin (q + 2)) :
    evalCompositeUpTo d t hcomp vars i z ∈ openBox (d i) (a i) (b i) ∧
      evalCompositeUpTo d t
        (fun i j ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j)) vars i z =
        evalCompositeUpTo d t hcomp vars i z := by
  induction i using Fin.induction with
  | zero => exact ⟨hz, rfl⟩
  | succ i ih =>
    have harg : ∀ j : Fin (d i.succ),
        (fun k ↦ evalCompositeUpTo d t hcomp vars i.castSucc z (vars i j k)) ∈
          openBox (t i) (a i.castSucc) (b i.castSucc) := fun j ↦
      mem_openBox.mpr fun k ↦ mem_openBox.mp ih.1 (vars i j k)
    refine ⟨mem_openBox.mpr fun j ↦ ?_, funext fun j ↦ ?_⟩
    · rw [evalCompositeUpTo_succ]; exact himg i j _ (harg j)
    · rw [evalCompositeUpTo_succ, evalCompositeUpTo_succ]
      have harg_eq :
          (fun k ↦ evalCompositeUpTo d t
            (fun i j ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j))
            vars i.castSucc z (vars i j k)) =
          (fun k ↦ evalCompositeUpTo d t hcomp vars i.castSucc z (vars i j k)) :=
        funext fun k ↦ congrFun ih.2 (vars i j k)
      rw [harg_eq]
      exact (hh i j).boxExtend_eq_of_mem_openBox (harg j)

private lemma evalCompositeUpTo_ext_closed_prop {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {a b : Fin (q + 2) → ℝ} {K : ℝ}
    (hab : ∀ i, a i < b i)
    (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
    {hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ}
    (hh : ∀ i j, IsHolderBall (t i) (β i) K
      (openBox (t i) (a i.castSucc) (b i.castSucc)) (hcomp i j))
    (himg : ∀ i j, ∀ u ∈ openBox (t i) (a i.castSucc) (b i.castSucc),
      hcomp i j u ∈ Set.Ioo (a i.succ) (b i.succ))
    (i : Fin (q + 2)) :
    (∀ z ∈ closedBox (d 0) (a 0) (b 0),
      evalCompositeUpTo d t
        (fun i j ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j)) vars i z ∈
        closedBox (d i) (a i) (b i)) ∧
    ContinuousOn
      (evalCompositeUpTo d t
        (fun i j ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j)) vars i)
      (closedBox (d 0) (a 0) (b 0)) := by
  let hExt := fun i j ↦ boxExtend (t i) (a i.castSucc) (b i.castSucc) (hcomp i j)
  induction i using Fin.induction with
  | zero =>
    refine ⟨fun z hz ↦ hz, ?_⟩
    have h0 : evalCompositeUpTo d t hExt vars 0 = id :=
      funext fun z ↦ evalCompositeUpTo_zero d t hExt vars z
    rw [h0]; exact continuousOn_id
  | succ i ih =>
    have hmap : ∀ j : Fin (d i.succ),
        Set.MapsTo
          (fun z k ↦ evalCompositeUpTo d t hExt vars i.castSucc z (vars i j k))
          (closedBox (d 0) (a 0) (b 0))
          (closedBox (t i) (a i.castSucc) (b i.castSucc)) := fun j z hz ↦
      mem_closedBox.mpr fun k ↦ mem_closedBox.mp (ih.1 z hz) (vars i j k)
    refine ⟨fun z hz ↦ mem_closedBox.mpr fun j ↦ ?_, continuousOn_pi.mpr fun j ↦ ?_⟩
    · rw [evalCompositeUpTo_succ]
      exact (hh i j).boxExtend_mem_Icc (hab i.castSucc) (himg i j) (hmap j hz)
    · have harg_cont : ContinuousOn
          (fun z k ↦ evalCompositeUpTo d t hExt vars i.castSucc z (vars i j k))
          (closedBox (d 0) (a 0) (b 0)) :=
        continuousOn_pi.mpr fun k ↦ (continuousOn_pi.mp ih.2) (vars i j k)
      have hcoord :
          (fun z ↦ evalCompositeUpTo d t hExt vars i.succ z j) =
            fun z ↦ hExt i j (fun k ↦ evalCompositeUpTo d t hExt vars i.castSucc z (vars i j k)) :=
        funext fun z ↦ evalCompositeUpTo_succ d t hExt vars i z j
      rw [hcoord]
      exact ((hh i j).continuousOn_boxExtend (hab i.castSucc)).comp harg_cont (hmap j)

/-- For an explicit witness `(a, b, vars, hcomp)` of `g ∈ CompositeHolderClass`, `g` agrees with
`evalCompositeExt d t a b hcomp vars` on `closedBox (d 0) a₀ b₀`. -/
theorem evalCompositeExt_eq_of_witness {q : ℕ} {d : Fin (q + 2) → ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} {a₀ b₀ K : ℝ}
    {g : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    {a b : Fin (q + 2) → ℝ}
    {vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc)}
    {hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ}
    (ha0 : a 0 = a₀) (hb0 : b 0 = b₀) (hab : ∀ i, a i < b i)
    (hh : ∀ i j, IsHolderBall (t i) (β i) K
      (openBox (t i) (a i.castSucc) (b i.castSucc)) (hcomp i j))
    (himg : ∀ i j, ∀ u ∈ openBox (t i) (a i.castSucc) (b i.castSucc),
      hcomp i j u ∈ Set.Ioo (a i.succ) (b i.succ))
    (hg_cont : ContinuousOn g (closedBox (d 0) a₀ b₀))
    (hg_eq : ∀ z ∈ openBox (d 0) a₀ b₀, g z = evalCompositeLayers d t hcomp vars z) :
    ∀ z ∈ closedBox (d 0) a₀ b₀, g z = evalCompositeExt d t a b hcomp vars z := by
  have hext := evalCompositeUpTo_ext_closed_prop hab vars hh himg (Fin.last (q + 1))
  rw [ha0, hb0] at hext
  have heq_open : Set.EqOn g (evalCompositeExt d t a b hcomp vars) (openBox (d 0) a₀ b₀) := by
    intro z hz
    have hopen := evalCompositeUpTo_open_prop vars hh himg (by rwa [ha0, hb0]) (Fin.last (q + 1))
    rw [hg_eq z hz, evalCompositeExt_def, evalCompositeLayers_def, evalCompositeLayers_def,
      ← hopen.2]
  have hab0 : a₀ < b₀ := by rw [← ha0, ← hb0]; exact hab 0
  intro z hz
  have hne : (𝓝[openBox (d 0) a₀ b₀] z).NeBot := nhdsWithin_openBox_neBot hab0 hz
  have hsub := nhdsWithin_mono z (openBox_subset_closedBox (d 0) a₀ b₀)
  have hg_tend : Tendsto g (𝓝[openBox (d 0) a₀ b₀] z) (𝓝 (g z)) :=
    (hg_cont z hz).mono_left hsub
  have hext_tend : Tendsto (evalCompositeExt d t a b hcomp vars) (𝓝[openBox (d 0) a₀ b₀] z)
      (𝓝 (evalCompositeExt d t a b hcomp vars z)) :=
    (hext.2 z hz).mono_left hsub
  exact tendsto_nhds_unique
    (hg_tend.congr' (eventually_nhdsWithin_of_forall fun _ hu ↦ heq_open hu)) hext_tend

/-- Every `g ∈ CompositeHolderClass q d t β a₀ b₀ K` equals the composition of the `boxExtend`
extensions of its component functions on `closedBox (d 0) a₀ b₀`. -/
theorem evalCompositeExt_eq_of_mem_compositeHolderClass {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {a₀ b₀ K : ℝ}
    {g : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hg : g ∈ CompositeHolderClass q d t β a₀ b₀ K) :
    ∃ (a b : Fin (q + 2) → ℝ)
      (vars : (i : Fin (q + 1)) → Fin (d i.succ) → Fin (t i) → Fin (d i.castSucc))
      (hcomp : (i : Fin (q + 1)) → Fin (d i.succ) → (Fin (t i) → ℝ) → ℝ),
      a 0 = a₀ ∧ b 0 = b₀ ∧ (∀ i, a i < b i ∧ |a i| ≤ K ∧ |b i| ≤ K) ∧
      (∀ i j, IsHolderBall (t i) (β i) K
        (openBox (t i) (a i.castSucc) (b i.castSucc)) (hcomp i j)) ∧
      (∀ i j, ∀ u ∈ openBox (t i) (a i.castSucc) (b i.castSucc),
        hcomp i j u ∈ Set.Ioo (a i.succ) (b i.succ)) ∧
      (∀ z ∈ closedBox (d 0) a₀ b₀, g z = evalCompositeExt d t a b hcomp vars z) := by
  rcases hg with ⟨a, b, vars, hcomp, ha0, hb0, hab_bd, hh, himg, hg_cont, hg_eq⟩
  exact ⟨a, b, vars, hcomp, ha0, hb0, hab_bd, hh, himg,
    evalCompositeExt_eq_of_witness ha0 hb0 (fun i ↦ (hab_bd i).1) hh himg hg_cont hg_eq⟩

/-- Uniform pointwise bound `|g z j| ≤ K` on `closedBox (d 0) a₀ b₀` for every
`g ∈ CompositeHolderClass q d t β a₀ b₀ K`. -/
theorem abs_le_of_mem_compositeHolderClass {q : ℕ} {d : Fin (q + 2) → ℕ}
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {a₀ b₀ K : ℝ}
    {g : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ)}
    (hg : g ∈ CompositeHolderClass q d t β a₀ b₀ K)
    {z : Fin (d 0) → ℝ} (hz : z ∈ closedBox (d 0) a₀ b₀)
    (j : Fin (d (Fin.last (q + 1)))) :
    |g z j| ≤ K := by
  rcases hg with ⟨a, b, vars, hcomp, ha0, hb0, hab_bd, hh, himg, hg_cont, hg_eq⟩
  have hext_eq := evalCompositeExt_eq_of_witness ha0 hb0 (fun i ↦ (hab_bd i).1) hh himg
    hg_cont hg_eq z hz
  have hmem := (evalCompositeUpTo_ext_closed_prop (fun i ↦ (hab_bd i).1) vars hh himg
    (Fin.last (q + 1))).1 z (by rwa [ha0, hb0])
  have hj := mem_closedBox.mp hmem j
  rw [hext_eq, evalCompositeExt_def, evalCompositeLayers_def]
  have haK := (hab_bd (Fin.last (q + 1))).2.1
  have hbK := (hab_bd (Fin.last (q + 1))).2.2
  rw [abs_le] at haK hbK ⊢
  exact ⟨(haK.1).trans hj.1, hj.2.trans hbK.2⟩

end CompositeHolder

/-! ### 4. Non-Vacuity and Negative Witnesses -/

section Witnesses

private lemma isHolderBall_const_add_linear {d : ℕ} (c : ℝ) (L : (Fin d → ℝ) →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 1) (hval : ∀ z ∈ openBox d 0 1, |c + L z| ≤ 1) :
    IsHolderBall d (3 / 2 : ℝ) 1 (openBox d 0 1) (fun z ↦ c + L z) := by
  let f : (Fin d → ℝ) → ℝ := fun z ↦ c + L z
  have hord : holderOrder (3 / 2 : ℝ) = 1 := by
    rw [holderOrder_def]
    have h1 : Nat.ceil (3 / 2 : ℝ) ≤ 2 := Nat.ceil_le.mpr (by norm_num)
    have h2 : 1 < Nat.ceil (3 / 2 : ℝ) := Nat.lt_ceil.mpr (by norm_num)
    omega
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_const.add L.contDiff
  have hderiv1 : ∀ z : Fin d → ℝ, fderiv ℝ f z = L :=
    fun z ↦ (L.hasFDerivAt.const_add c).fderiv
  refine ⟨by norm_num, hf_cd.contDiffOn.of_le le_top, fun k hk x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hord] at hk
    interval_cases k
    · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]; exact hval x hx
    · rw [norm_iteratedFDerivWithin_one f (uniqueDiffOn_openBox d 0 1 x hx),
        fderivWithin_eq_fderiv (uniqueDiffOn_openBox d 0 1 x hx)
          (hf_cd.contDiffAt.differentiableAt (by simp)), hderiv1 x]
      exact hL
  · rw [hord]
    have hdiff0 : iteratedFDerivWithin ℝ 1 f (openBox d 0 1) x -
        iteratedFDerivWithin ℝ 1 f (openBox d 0 1) y = 0 := by
      ext v
      simp only [sub_apply, zero_apply,
        iteratedFDerivWithin_one_apply (uniqueDiffOn_openBox d 0 1 x hx),
        iteratedFDerivWithin_one_apply (uniqueDiffOn_openBox d 0 1 y hy),
        fderivWithin_eq_fderiv (uniqueDiffOn_openBox d 0 1 x hx)
          (hf_cd.contDiffAt.differentiableAt (by simp)),
        fderivWithin_eq_fderiv (uniqueDiffOn_openBox d 0 1 y hy)
          (hf_cd.contDiffAt.differentiableAt (by simp)),
        hderiv1 x, hderiv1 y, sub_self]
    rw [hdiff0, norm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)

/-- Explicit non-constant linear witness in `IsHolderBall 2 (3 / 2) 1 (openBox 2 0 1)`. -/
theorem exists_isHolderBall_linear_witness :
    ∃ f : (Fin 2 → ℝ) → ℝ,
      IsHolderBall 2 (3 / 2 : ℝ) 1 (openBox 2 0 1) f ∧
      ∃ x ∈ openBox 2 0 1, ∃ y ∈ openBox 2 0 1, f x ≠ f y := by
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.proj 0
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun z ↦ ?_
    have h0 : |z 0| ≤ ‖z‖ := norm_le_pi_norm z 0
    simp only [L, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, one_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg z]
  have hval : ∀ z ∈ openBox 2 0 1, |(1 / 4 : ℝ) + L z| ≤ 1 := fun z hz ↦ by
    have hz0 := mem_openBox.mp hz 0
    rw [abs_le]; simp only [L, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    constructor <;> linarith [hz0.1, hz0.2]
  refine ⟨fun z ↦ (1 / 4 : ℝ) + L z, isHolderBall_const_add_linear (1 / 4) L hL hval,
    fun _ ↦ 1 / 4, mem_openBox.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ 3 / 4, mem_openBox.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num [L]

/-- Negative witness failing `IsHolderBall d β K (openBox d 0 1)` for every `d, β, K`. -/
theorem exists_not_isHolderBall_witness (d : ℕ) (β K : ℝ) :
    ∃ f : (Fin d → ℝ) → ℝ, ¬ IsHolderBall d β K (openBox d 0 1) f := by
  refine ⟨fun _ ↦ |K| + 1, fun hf ↦ ?_⟩
  have hbd := hf.abs_le (mem_openBox.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩ :
    (fun _ : Fin d ↦ (1 / 2 : ℝ)) ∈ openBox d 0 1)
  rw [abs_of_nonneg (by positivity)] at hbd
  linarith [le_abs_self K]

/-- Explicit non-constant two-layer witness in `CompositeHolderClass`. -/
theorem exists_mem_compositeHolderClass_witness :
    ∃ g : (Fin 2 → ℝ) → (Fin 1 → ℝ),
      g ∈ CompositeHolderClass 1 ![2, 2, 1] ![1, 2] ![3 / 2, 3 / 2] 0 1 1 ∧
      ∃ x ∈ closedBox 2 0 1, ∃ y ∈ closedBox 2 0 1, g x ≠ g y := by
  let a : Fin 3 → ℝ := ![0, 0, 0]
  let b : Fin 3 → ℝ := ![1, 1, 1]
  let L0 : (Fin 1 → ℝ) →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.proj 0
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (1 / 4 : ℝ) • ContinuousLinearMap.proj 0 + (1 / 4 : ℝ) • ContinuousLinearMap.proj 1
  let h0 : (Fin 1 → ℝ) → ℝ := fun u ↦ (1 / 4 : ℝ) + L0 u
  let h1 : (Fin 2 → ℝ) → ℝ := fun v ↦ (1 / 4 : ℝ) + L1 v
  let vars : (i : Fin 2) → Fin (![2, 2, 1] i.succ) → Fin (![1, 2] i) →
      Fin (![2, 2, 1] i.castSucc) := fun i ↦
    match i with
    | ⟨0, _⟩ => fun j _ ↦ j
    | ⟨1, _⟩ => fun _ k ↦ k
    | ⟨_ + 2, hi⟩ => False.elim (by omega)
  let hcomp : (i : Fin 2) → Fin (![2, 2, 1] i.succ) → (Fin (![1, 2] i) → ℝ) → ℝ := fun i ↦
    match i with
    | ⟨0, _⟩ => fun _ ↦ h0
    | ⟨1, _⟩ => fun _ ↦ h1
    | ⟨_ + 2, hi⟩ => False.elim (by omega)
  let g : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦
    (1 / 4 : ℝ) + (1 / 4 : ℝ) * h0 (fun _ ↦ z 0) + (1 / 4 : ℝ) * h0 (fun _ ↦ z 1)
  have hh0 : IsHolderBall 1 (3 / 2 : ℝ) 1 (openBox 1 0 1) h0 := by
    refine isHolderBall_const_add_linear (1 / 4) L0 ?_ fun u hu ↦ ?_
    · refine L0.opNorm_le_bound zero_le_one fun u ↦ ?_
      have h0le : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
      simp only [L0, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Real.norm_eq_abs, abs_mul, one_mul]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [norm_nonneg u]
    · have hu0 := mem_openBox.mp hu 0
      rw [abs_le]; simp only [L0, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      constructor <;> linarith [hu0.1, hu0.2]
  have hh1 : IsHolderBall 2 (3 / 2 : ℝ) 1 (openBox 2 0 1) h1 := by
    refine isHolderBall_const_add_linear (1 / 4) L1 ?_ fun v hv ↦ ?_
    · refine L1.opNorm_le_bound zero_le_one fun v ↦ ?_
      have h0le : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
      have h1le : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
      simp only [L1, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Real.norm_eq_abs, one_mul]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [norm_nonneg v]
    · have hv0 := mem_openBox.mp hv 0; have hv1 := mem_openBox.mp hv 1
      rw [abs_le]; simp only [L1, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      constructor <;> linarith [hv0.1, hv0.2, hv1.1, hv1.2]
  refine ⟨g, ?_, fun _ ↦ 0, mem_closedBox.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    fun _ ↦ 1, mem_closedBox.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
  · refine ⟨a, b, vars, hcomp, rfl, rfl, fun i ↦ ?_, fun i j ↦ ?_, fun i j u hu ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> norm_num [a, b]
    · fin_cases i <;> dsimp only at j ⊢
      · simpa [a, b, hcomp] using hh0
      · fin_cases j; simpa [a, b, hcomp] using hh1
    · fin_cases i <;> dsimp only at j u hu ⊢
      · let u' : Fin 1 → ℝ := u
        have hu' : u' ∈ openBox 1 0 1 := hu
        have hu0 := mem_openBox.mp hu' 0
        change h0 u' ∈ Set.Ioo 0 1
        exact ⟨by simp only [h0, L0, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
            at *; linarith [hu0.1],
          by simp only [h0, L0, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
            at *; linarith [hu0.2]⟩
      · let u' : Fin 2 → ℝ := u
        have hu' : u' ∈ openBox 2 0 1 := hu
        have hu0 := mem_openBox.mp hu' 0
        have hu1 := mem_openBox.mp hu' 1
        change h1 u' ∈ Set.Ioo 0 1
        exact ⟨by simp only [h1, L1, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
            smul_eq_mul] at *; linarith [hu0.1, hu1.1],
          by simp only [h1, L1, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
            smul_eq_mul] at *; linarith [hu0.2, hu1.2]⟩
    · refine continuousOn_pi.mpr fun _ ↦ ?_
      have hc0 : Continuous (fun z : Fin 2 → ℝ ↦ h0 fun _ ↦ z 0) :=
        continuous_const.add ((continuous_const.mul (continuous_apply 0)).comp' continuous_id)
      have hc1 : Continuous (fun z : Fin 2 → ℝ ↦ h0 fun _ ↦ z 1) :=
        continuous_const.add ((continuous_const.mul (continuous_apply 1)).comp' continuous_id)
      exact ((continuous_const.add (continuous_const.mul hc0)).add
        (continuous_const.mul hc1)).continuousOn
    · intro z _; ext j
      let z' : Fin 2 → ℝ := z
      have heval : evalCompositeLayers ![2, 2, 1] ![1, 2] hcomp vars z j =
          h1 (fun k ↦ h0 (fun _ ↦ z' k)) := by rfl
      change g z' j = evalCompositeLayers ![2, 2, 1] ![1, 2] hcomp vars z j
      rw [heval]
      simp only [g, h1, L1, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
  · intro h; have h0' := congrFun h 0; norm_num [g, h0, L0] at h0'

/-- Negative witness failing `CompositeHolderClass q d t β a₀ b₀ K` whenever `a₀ < b₀` and
the output dimension is positive. -/
theorem exists_not_mem_compositeHolderClass_witness (q : ℕ) (d : Fin (q + 2) → ℕ)
    (t : Fin (q + 1) → ℕ) (β : Fin (q + 1) → ℝ) {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hd : 0 < d (Fin.last (q + 1))) (K : ℝ) :
    ∃ g : (Fin (d 0) → ℝ) → (Fin (d (Fin.last (q + 1))) → ℝ),
      g ∉ CompositeHolderClass q d t β a₀ b₀ K := by
  refine ⟨fun _ _ ↦ |K| + 1, fun hg ↦ ?_⟩
  have hmid : (fun _ : Fin (d 0) ↦ (a₀ + b₀) / 2) ∈ closedBox (d 0) a₀ b₀ :=
    mem_closedBox.mpr fun _ ↦ ⟨by linarith, by linarith⟩
  have hbd := abs_le_of_mem_compositeHolderClass hg hmid ⟨0, hd⟩
  rw [abs_of_nonneg (by positivity)] at hbd
  linarith [le_abs_self K]

end Witnesses

end ReluNetwork
