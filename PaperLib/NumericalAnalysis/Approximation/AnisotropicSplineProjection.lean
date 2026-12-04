module

public import PaperLib.Analysis.PDE.CurvilinearCubeEigenbasis
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum

/-!
# Anisotropic Tensor-Product B-Spline Projection on Space-Time Curvilinear Cubes

This module develops clamped open knot vectors, mesh sizes, local quasi-uniformity, mixed
space-time Sobolev spaces `H^r(0, T) ⊗ H^m(Ω)` with homogeneous initial and Dirichlet Laplacian
trace conditions, and physical space-time tensor-product B-spline spaces with homogeneous boundary
conditions on curvilinear cubes `Ω = EllipticPDE.curvilinearCube F`.

It records the anisotropic B-spline space-time projection theorem of Beirão da Veiga–Cho–Sangalli
(2012) and Montardini–Negri–Sangalli–Tani (2020) as a published external megatheorem
(`BSpline.exists_anisotropic_bspline_projection_curvilinearCube`), together with unconditional
proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for:

1. Clamped uniform knot vectors satisfying `IsClampedOpenKnot` and `IsLocallyQuasiUniform` with
   ratio `θ = 1`, plus a graded-mesh sharpness witness violating `IsLocallyQuasiUniform` at `θ = 1`;
2. Mixed space-time Sobolev space closure properties (`MemMixedSobolev.zero`, `.mono`, `.sub`),
   norm monotonicity (`mixedSobolevNorm_mono`), zero-trace preservation, and a sharpness witness
   (`not_hasZeroInitialTrace_const_one`) showing that the constant function `1` fails
   `HasZeroInitialTrace`;
3. The base-case projection theorem `BSpline.exists_anisotropic_bspline_projection_base_case` at
   regularity orders `q_t = 1, q_s = 2`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace NNReal

namespace BSpline

/-! ### 1. Clamped Open Knot Vectors, Mesh Size, and Local Quasi-Uniformity -/

/-- A knot sequence `k : ℕ → ℝ` is a standard clamped open knot vector on `[0, 1]` for `m`
basis functions of degree `p` if `1 ≤ p`, `p + 1 ≤ m`, `k` is monotone, `k` repeats `0` on
`0 ≤ j ≤ p` with `0 < k (p + 1)`, satisfies `k (m - 1) < 1`, and repeats `1` on
`m ≤ j ≤ m + p`. -/
@[expose] def IsClampedOpenKnot (k : ℕ → ℝ) (m p : ℕ) : Prop :=
  1 ≤ p ∧ p + 1 ≤ m ∧ Monotone k ∧
    (∀ j ≤ p, k j = 0) ∧ 0 < k (p + 1) ∧ k (m - 1) < 1 ∧
    (∀ j, m ≤ j → j ≤ m + p → k j = 1)

/-- Definitional unfolding of `BSpline.IsClampedOpenKnot`. -/
theorem isClampedOpenKnot_def (k : ℕ → ℝ) (m p : ℕ) :
    IsClampedOpenKnot k m p =
      (1 ≤ p ∧ p + 1 ≤ m ∧ Monotone k ∧
        (∀ j ≤ p, k j = 0) ∧ 0 < k (p + 1) ∧ k (m - 1) < 1 ∧
        (∀ j, m ≤ j → j ≤ m + p → k j = 1)) :=
  rfl

/-- Characterization of `BSpline.IsClampedOpenKnot`. -/
@[simp]
theorem isClampedOpenKnot_iff (k : ℕ → ℝ) (m p : ℕ) :
    IsClampedOpenKnot k m p ↔
      1 ≤ p ∧ p + 1 ≤ m ∧ Monotone k ∧
        (∀ j ≤ p, k j = 0) ∧ 0 < k (p + 1) ∧ k (m - 1) < 1 ∧
        (∀ j, m ≤ j → j ≤ m + p → k j = 1) :=
  Iff.rfl

/-- Every clamped uniform knot vector on `[0, 1]` with `1 ≤ p` and `p + 1 ≤ m` is a standard
clamped open knot vector. -/
theorem IsClampedOpenKnot.clampedUniformKnot {m p : ℕ} (hp : 1 ≤ p) (hm : p + 1 ≤ m) :
    IsClampedOpenKnot (BSpline.clampedUniformKnot (m - 1) p 0 1) m p := by
  have hm1 : m - 1 + 1 = m := by omega
  have hpm : p ≤ m - 1 := by omega
  refine ⟨hp, hm, BSpline.monotone_clampedUniformKnot (m - 1) p zero_le_one,
    fun j hj ↦ BSpline.clampedUniformKnot_of_le (m - 1) p 0 1 hj, ?_, ?_, ?_⟩
  · rw [BSpline.clampedUniformKnot_def]
    split_ifs with h1 h2
    · omega
    · norm_num
    · have hnum : (0 : ℝ) < ((p + 1 - p : ℕ) : ℝ) := by norm_num
      have hden : (0 : ℝ) < ((m - 1 - p + 1 : ℕ) : ℝ) := by positivity
      have hdiv : 0 < ((p + 1 - p : ℕ) : ℝ) / ((m - 1 - p + 1 : ℕ) : ℝ) := div_pos hnum hden
      linarith
  · rw [BSpline.clampedUniformKnot_def]
    split_ifs with h1 h2
    · norm_num
    · omega
    · have hlt : ((m - 1 - p : ℕ) : ℝ) < ((m - 1 - p + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self (m - 1 - p)
      have hden : (0 : ℝ) < ((m - 1 - p + 1 : ℕ) : ℝ) := by positivity
      have hdiv : ((m - 1 - p : ℕ) : ℝ) / ((m - 1 - p + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one hden).mpr hlt
      linarith
  · intro j hmj _
    exact BSpline.clampedUniformKnot_of_ge hpm 0 1 (by omega)

/-- Maximum knot-span mesh size `h = max_{0 ≤ j < m + p} (k (j + 1) - k j)`. -/
@[expose] noncomputable def knotMeshSize (k : ℕ → ℝ) (m p : ℕ) : ℝ :=
  if h : 0 < m + p then
    ((Finset.range (m + p)).image (fun j ↦ k (j + 1) - k j)).max'
      (Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt h)))
  else 0

/-- Definitional unfolding of `BSpline.knotMeshSize`. -/
theorem knotMeshSize_def (k : ℕ → ℝ) (m p : ℕ) :
    knotMeshSize k m p =
      if h : 0 < m + p then
        ((Finset.range (m + p)).image (fun j ↦ k (j + 1) - k j)).max'
          (Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt h)))
      else 0 :=
  rfl

/-- Nonnegativity of `BSpline.knotMeshSize` on any monotone knot sequence. -/
theorem knotMeshSize_nonneg {k : ℕ → ℝ} (hk : Monotone k) (m p : ℕ) :
    0 ≤ knotMeshSize k m p := by
  rw [knotMeshSize_def]
  split_ifs with h
  · have hmem : k 1 - k 0 ∈ (Finset.range (m + p)).image (fun j ↦ k (j + 1) - k j) :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr h, rfl⟩
    exact (sub_nonneg.mpr (hk (Nat.zero_le 1))).trans (Finset.le_max' _ _ hmem)
  · exact le_rfl

/-- Strict positivity of `BSpline.knotMeshSize` on any standard clamped open knot vector. -/
theorem knotMeshSize_pos {k : ℕ → ℝ} {m p : ℕ} (hk : IsClampedOpenKnot k m p) :
    0 < knotMeshSize k m p := by
  rcases (isClampedOpenKnot_iff k m p).mp hk with ⟨hp, hm, _, h0, hpos, _, _⟩
  have hmp : 0 < m + p := by omega
  rw [knotMeshSize_def]
  simp only [hmp, ↓reduceDIte]
  have hmem : k (p + 1) - k p ∈ (Finset.range (m + p)).image (fun j ↦ k (j + 1) - k j) :=
    Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by omega), rfl⟩
  have hspan : 0 < k (p + 1) - k p := by
    rw [h0 p le_rfl, sub_zero]
    exact hpos
  exact hspan.trans_le (Finset.le_max' _ _ hmem)

/-- Upper bound `knotMeshSize k m p ≤ 1` on any standard clamped open knot vector. -/
theorem knotMeshSize_le_one {k : ℕ → ℝ} {m p : ℕ} (hk : IsClampedOpenKnot k m p) :
    knotMeshSize k m p ≤ 1 := by
  rcases (isClampedOpenKnot_iff k m p).mp hk with ⟨hp, hm, hmono, h0, _, _, h1⟩
  have hmp : 0 < m + p := by omega
  rw [knotMeshSize_def]
  simp only [hmp, ↓reduceDIte]
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
  have hjlt : j < m + p := Finset.mem_range.mp hj
  have hlo : 0 ≤ k j := by
    rw [← h0 0 (Nat.zero_le p)]
    exact hmono (Nat.zero_le j)
  have hhi : k (j + 1) ≤ 1 := by
    rw [← h1 (m + p) (by omega) le_rfl]
    exact hmono (by omega)
  linarith

/-- Local quasi-uniformity of a knot sequence `k` with ratio bound `θ ≥ 1`: every pair of adjacent
non-degenerate knot spans `(k i, k (i + 1))` and `(k j, k (j + 1))` (with `k (i + 1) = k j`) has
length ratio bounded between `θ⁻¹` and `θ`. -/
@[expose] def IsLocallyQuasiUniform (k : ℕ → ℝ) (m p : ℕ) (θ : ℝ) : Prop :=
  1 ≤ θ ∧ ∀ i j : ℕ, i < m + p → j < m + p →
    k i < k (i + 1) → k j < k (j + 1) → k (i + 1) = k j →
      θ⁻¹ * (k (j + 1) - k j) ≤ k (i + 1) - k i ∧
        k (i + 1) - k i ≤ θ * (k (j + 1) - k j)

/-- Definitional unfolding of `BSpline.IsLocallyQuasiUniform`. -/
theorem isLocallyQuasiUniform_def (k : ℕ → ℝ) (m p : ℕ) (θ : ℝ) :
    IsLocallyQuasiUniform k m p θ =
      (1 ≤ θ ∧ ∀ i j : ℕ, i < m + p → j < m + p →
        k i < k (i + 1) → k j < k (j + 1) → k (i + 1) = k j →
          θ⁻¹ * (k (j + 1) - k j) ≤ k (i + 1) - k i ∧
            k (i + 1) - k i ≤ θ * (k (j + 1) - k j)) :=
  rfl

/-- Characterization of `BSpline.IsLocallyQuasiUniform`. -/
@[simp]
theorem isLocallyQuasiUniform_iff (k : ℕ → ℝ) (m p : ℕ) (θ : ℝ) :
    IsLocallyQuasiUniform k m p θ ↔
      1 ≤ θ ∧ ∀ i j : ℕ, i < m + p → j < m + p →
        k i < k (i + 1) → k j < k (j + 1) → k (i + 1) = k j →
          θ⁻¹ * (k (j + 1) - k j) ≤ k (i + 1) - k i ∧
            k (i + 1) - k i ≤ θ * (k (j + 1) - k j) :=
  Iff.rfl

private lemma clampedUniformKnot_step_eq {m p i : ℕ} (hm : p + 1 ≤ m)
    (hlt : BSpline.clampedUniformKnot (m - 1) p 0 1 i <
      BSpline.clampedUniformKnot (m - 1) p 0 1 (i + 1)) :
    BSpline.clampedUniformKnot (m - 1) p 0 1 (i + 1) -
      BSpline.clampedUniformKnot (m - 1) p 0 1 i = 1 / ((m - p : ℕ) : ℝ) := by
  have hpm : p ≤ m - 1 := by omega
  have hpi : p ≤ i := by
    by_contra h
    have hi1 : i + 1 ≤ p := by omega
    rw [BSpline.clampedUniformKnot_of_le (m - 1) p 0 1 (by omega),
      BSpline.clampedUniformKnot_of_le (m - 1) p 0 1 hi1] at hlt
    exact lt_irrefl 0 hlt
  have him : i < m := by
    by_contra h
    have hmi : m - 1 + 1 ≤ i := by omega
    rw [BSpline.clampedUniformKnot_of_ge hpm 0 1 hmi,
      BSpline.clampedUniformKnot_of_ge hpm 0 1 (by omega)] at hlt
    exact lt_irrefl 1 hlt
  have hden_eq : ((m - 1 - p + 1 : ℕ) : ℝ) = ((m - p : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m - 1 - p + 1 = m - p)
  have hden_ne : ((m - p : ℕ) : ℝ) ≠ 0 := by
    have : 0 < m - p := by omega
    positivity
  have hval : ∀ r : ℕ, p ≤ r → r ≤ m →
      BSpline.clampedUniformKnot (m - 1) p 0 1 r = ((r - p : ℕ) : ℝ) / ((m - p : ℕ) : ℝ) := by
    intro r hpr hrm
    rw [BSpline.clampedUniformKnot_def]
    split_ifs with h1 h2
    · have : r = p := by omega
      subst this; simp
    · have : r = m := by omega
      subst this; exact (div_self hden_ne).symm
    · rw [zero_add, sub_zero, mul_one, hden_eq]
  rw [hval (i + 1) (by omega) (by omega), hval i hpi (by omega)]
  have hsub : ((i + 1 - p : ℕ) : ℝ) - ((i - p : ℕ) : ℝ) = 1 := by
    have : i + 1 - p = (i - p) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
    ring
  rw [← sub_div, hsub]

/-- Every clamped uniform knot vector on `[0, 1]` with `1 ≤ p` and `p + 1 ≤ m` is locally
quasi-uniform with ratio bound `θ = 1`. -/
theorem IsLocallyQuasiUniform.clampedUniformKnot {m p : ℕ} (_hp : 1 ≤ p) (hm : p + 1 ≤ m) :
    IsLocallyQuasiUniform (BSpline.clampedUniformKnot (m - 1) p 0 1) m p 1 := by
  refine ⟨le_rfl, fun i j _ _ hi hj _ ↦ ?_⟩
  have hsi := clampedUniformKnot_step_eq hm hi
  have hsj := clampedUniformKnot_step_eq hm hj
  rw [hsi, hsj, inv_one, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Sharpness witness for local quasi-uniformity: the graded clamped open knot vector
`(0, 0, 1/4, 1, 1, ...)` for `m = 3, p = 1` satisfies `IsClampedOpenKnot` but fails
`IsLocallyQuasiUniform` at ratio bound `θ = 1`. -/
theorem not_isLocallyQuasiUniform_graded :
    ∃ k : ℕ → ℝ, IsClampedOpenKnot k 3 1 ∧ ¬ IsLocallyQuasiUniform k 3 1 1 := by
  let k : ℕ → ℝ := fun j ↦ if j ≤ 1 then 0 else if j = 2 then 1 / 4 else 1
  refine ⟨k, ?_, ?_⟩
  · refine ⟨le_rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [k]
      split_ifs <;> first | (norm_num; done) | omega
    · intro j hj
      dsimp only [k]
      simp [hj]
    · dsimp only [k]; norm_num
    · dsimp only [k]; norm_num
    · intro j hj1 _
      dsimp only [k]
      have h1 : ¬ j ≤ 1 := by omega
      have h2 : j ≠ 2 := by omega
      simp [h1, h2]
  · intro hq
    have hspec := hq.2 1 2 (by omega) (by omega) (by dsimp only [k]; norm_num)
      (by dsimp only [k]; norm_num) rfl
    dsimp only [k] at hspec
    norm_num at hspec

/-! ### 2. Space-Time Cylinder, Mixed Sobolev Spaces, and Boundary Traces -/

/-- Open space-time cylinder `(0, T) × Ω` in `ℝ × EuclideanSpace ℝ (Fin d)`. -/
@[expose] def spaceTimeCylinder {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Set.Ioo (0 : ℝ) T ×ˢ Ω

/-- Definitional unfolding of `BSpline.spaceTimeCylinder`. -/
theorem spaceTimeCylinder_def {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    spaceTimeCylinder T Ω = Set.Ioo (0 : ℝ) T ×ˢ Ω :=
  rfl

/-- Membership characterization for `BSpline.spaceTimeCylinder`. -/
@[simp]
theorem mem_spaceTimeCylinder_iff {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {tx : ℝ × EuclideanSpace ℝ (Fin d)} :
    tx ∈ spaceTimeCylinder T Ω ↔ tx.1 ∈ Set.Ioo (0 : ℝ) T ∧ tx.2 ∈ Ω :=
  Iff.rfl

/-- Complex Hilbert space `L^2((0, T) × Ω, ℂ)` over the space-time cylinder. -/
abbrev L2Cylinder {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℂ 2 (volume.restrict (spaceTimeCylinder T Ω))

/-- Coordinate update replacing the `j`-th component of `x : EuclideanSpace ℝ (Fin d)` by `s`. -/
@[expose] noncomputable def coordUpdate {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Function.update (WithLp.equiv 2 (Fin d → ℝ) x) j s)

/-- Classical spatial coordinate partial derivative `∂_{x_j} φ` on space-time. -/
@[expose] noncomputable def applyCoordDeriv {d : ℕ} (j : Fin d)
    (φ : (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ) (tx : ℝ × EuclideanSpace ℝ (Fin d)) : ℂ :=
  deriv (fun s ↦ φ (tx.1, coordUpdate tx.2 j s)) (tx.2 j)

/-- Iterated classical temporal partial derivative `∂_t^k φ` on space-time. -/
@[expose] noncomputable def iteratedTimeDeriv {d : ℕ} :
    ℕ → ((ℝ × EuclideanSpace ℝ (Fin d)) → ℂ) → (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ
  | 0, φ => φ
  | k + 1, φ => fun tx ↦ deriv (fun s ↦ iteratedTimeDeriv k φ (s, tx.2)) tx.1

/-- Reverse-accumulated iterated classical spatial coordinate partial derivative on space-time. -/
@[expose] noncomputable def iteratedSpaceDerivRev {d : ℕ} :
    ∀ {l : ℕ}, (Fin l → Fin d) →
      ((ℝ × EuclideanSpace ℝ (Fin d)) → ℂ) → (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ
  | 0, _, φ => φ
  | _ + 1, idx, φ => iteratedSpaceDerivRev (Fin.tail idx) (applyCoordDeriv (idx 0) φ)

/-- Adjoint-ordered mixed classical derivative `∂_{x_{idx (l-1)}} ⋯ ∂_{x_{idx 0}} ∂_t^k φ`. -/
@[expose] noncomputable def adjointMixedDeriv {d l : ℕ} (k : ℕ) (idx : Fin l → Fin d)
    (φ : (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ) : (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ :=
  iteratedSpaceDerivRev idx (iteratedTimeDeriv k φ)

/-- Distributional weak mixed derivative `w = ∂_t^k ∂_{x_{idx}} u` in `L2Cylinder T Ω`. -/
@[expose] def HasWeakMixedDeriv {d l : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (idx : Fin l → Fin d) (u w : L2Cylinder T Ω) : Prop :=
  ∀ (φ : (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ),
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ spaceTimeCylinder T Ω →
    ∀ (hφ : MemLp φ 2 (volume.restrict (spaceTimeCylinder T Ω)))
      (hDφ : MemLp (adjointMixedDeriv k idx φ) 2 (volume.restrict (spaceTimeCylinder T Ω))),
      ⟪hφ.toLp φ, w⟫_ℂ =
        (-1 : ℂ) ^ (k + l) * ⟪hDφ.toLp (adjointMixedDeriv k idx φ), u⟫_ℂ

/-- The zero element has weak mixed derivative `0` of every order. -/
theorem HasWeakMixedDeriv.zero {d l : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (idx : Fin l → Fin d) :
    HasWeakMixedDeriv T Ω k idx (0 : L2Cylinder T Ω) 0 := by
  intro φ _ _ _ hφ hDφ
  simp

/-- Weak mixed derivatives are closed under subtraction. -/
theorem HasWeakMixedDeriv.sub {d l : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} {idx : Fin l → Fin d} {u₁ w₁ u₂ w₂ : L2Cylinder T Ω}
    (h₁ : HasWeakMixedDeriv T Ω k idx u₁ w₁) (h₂ : HasWeakMixedDeriv T Ω k idx u₂ w₂) :
    HasWeakMixedDeriv T Ω k idx (u₁ - u₂) (w₁ - w₂) := by
  intro φ hcd hcs hsupp hφ hDφ
  rw [inner_sub_right, h₁ φ hcd hcs hsupp hφ hDφ, h₂ φ hcd hcs hsupp hφ hDφ,
    inner_sub_right, mul_sub]

/-- Membership in the Hilbert tensor-product mixed Sobolev space `H^r(0, T) ⊗ H^m(Ω)`. -/
@[expose] def MemMixedSobolev {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (r m : ℕ) (u : L2Cylinder T Ω) : Prop :=
  ∀ k ≤ r, ∀ l ≤ m, ∀ idx : Fin l → Fin d,
    ∃ w : L2Cylinder T Ω, HasWeakMixedDeriv T Ω k idx u w

/-- The zero function belongs to `H^r(0, T) ⊗ H^m(Ω)` for all orders `r, m`. -/
theorem MemMixedSobolev.zero {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (r m : ℕ) :
    MemMixedSobolev T Ω r m (0 : L2Cylinder T Ω) :=
  fun k _ _ _ idx ↦ ⟨0, HasWeakMixedDeriv.zero T Ω k idx⟩

/-- Monotonicity of `MemMixedSobolev` under decreasing regularity orders. -/
theorem MemMixedSobolev.mono {d : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {r₁ m₁ r₂ m₂ : ℕ} (hr : r₁ ≤ r₂) (hm : m₁ ≤ m₂) {u : L2Cylinder T Ω}
    (hu : MemMixedSobolev T Ω r₂ m₂ u) : MemMixedSobolev T Ω r₁ m₁ u :=
  fun k hk l hl idx ↦ hu k (hk.trans hr) l (hl.trans hm) idx

/-- Closure of `MemMixedSobolev` under subtraction. -/
theorem MemMixedSobolev.sub {d : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {r m : ℕ} {u₁ u₂ : L2Cylinder T Ω}
    (h₁ : MemMixedSobolev T Ω r m u₁) (h₂ : MemMixedSobolev T Ω r m u₂) :
    MemMixedSobolev T Ω r m (u₁ - u₂) := by
  intro k hk l hl idx
  obtain ⟨w₁, hw₁⟩ := h₁ k hk l hl idx
  obtain ⟨w₂, hw₂⟩ := h₂ k hk l hl idx
  exact ⟨w₁ - w₂, hw₁.sub hw₂⟩

/-- Canonical squared `L^2`-norm of the `(k, idx)` weak mixed derivative of `u`. -/
@[expose] noncomputable def weakMixedDerivNormSq {d l : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (idx : Fin l → Fin d)
    (u : L2Cylinder T Ω) : ℝ :=
  sInf { q : ℝ | ∃ w : L2Cylinder T Ω, HasWeakMixedDeriv T Ω k idx u w ∧ q = ‖w‖ ^ 2 }

/-- Nonnegativity of `BSpline.weakMixedDerivNormSq`. -/
theorem weakMixedDerivNormSq_nonneg {d l : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (idx : Fin l → Fin d) (u : L2Cylinder T Ω) :
    0 ≤ weakMixedDerivNormSq T Ω k idx u := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨w, _, rfl⟩
  exact sq_nonneg ‖w‖

/-- Hilbert tensor-product mixed Sobolev norm `‖u‖_{H^r(0, T) ⊗ H^m(Ω)}` on `L2Cylinder T Ω`. -/
@[expose] noncomputable def mixedSobolevNorm {d : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r m : ℕ) (u : L2Cylinder T Ω) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (m + 1),
    ∑ idx : Fin l → Fin d, weakMixedDerivNormSq T Ω k idx u)

/-- Nonnegativity of `BSpline.mixedSobolevNorm`. -/
theorem mixedSobolevNorm_nonneg {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (r m : ℕ) (u : L2Cylinder T Ω) :
    0 ≤ mixedSobolevNorm T Ω r m u :=
  Real.sqrt_nonneg _

/-- Monotonicity of `BSpline.mixedSobolevNorm` in the regularity orders `r` and `m`. -/
theorem mixedSobolevNorm_mono {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {r₁ m₁ r₂ m₂ : ℕ} (hr : r₁ ≤ r₂) (hm : m₁ ≤ m₂) (u : L2Cylinder T Ω) :
    mixedSobolevNorm T Ω r₁ m₁ u ≤ mixedSobolevNorm T Ω r₂ m₂ u := by
  refine Real.sqrt_le_sqrt ?_
  calc ∑ k ∈ Finset.range (r₁ + 1), ∑ l ∈ Finset.range (m₁ + 1),
        ∑ idx : Fin l → Fin d, weakMixedDerivNormSq T Ω k idx u
      ≤ ∑ k ∈ Finset.range (r₁ + 1), ∑ l ∈ Finset.range (m₂ + 1),
          ∑ idx : Fin l → Fin d, weakMixedDerivNormSq T Ω k idx u := by
        refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.add_le_add_right hm 1)) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ weakMixedDerivNormSq_nonneg _ _ _ _ _
    _ ≤ ∑ k ∈ Finset.range (r₂ + 1), ∑ l ∈ Finset.range (m₂ + 1),
          ∑ idx : Fin l → Fin d, weakMixedDerivNormSq T Ω k idx u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hr 1))
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            weakMixedDerivNormSq_nonneg _ _ _ _ _

/-- Weak homogeneous initial trace condition `u(0, ·) = 0` via temporal integration by parts
against smooth compactly supported test functions vanishing at `t = T`. -/
@[expose] def HasZeroInitialTrace {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : L2Cylinder T Ω) : Prop :=
  ∃ dt_u : L2Cylinder T Ω,
    HasWeakMixedDeriv T Ω 1 (Fin.elim0 : Fin 0 → Fin d) u dt_u ∧
    ∀ (φ : (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      (∀ x ∈ closure Ω, φ (T, x) = 0) →
      ∀ (hφ : MemLp φ 2 (volume.restrict (spaceTimeCylinder T Ω)))
        (hdtφ : MemLp (iteratedTimeDeriv 1 φ) 2 (volume.restrict (spaceTimeCylinder T Ω))),
        ⟪hdtφ.toLp (iteratedTimeDeriv 1 φ), u⟫_ℂ + ⟪hφ.toLp φ, dt_u⟫_ℂ = 0

/-- Weak homogeneous Dirichlet spatial boundary condition for the Laplacian `Δ u` via Green's
identity against smooth compactly supported test functions vanishing on `(0, T) × ∂Ω`. -/
@[expose] def HasZeroDirichletLaplacianTrace {d : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : L2Cylinder T Ω) : Prop :=
  ∃ lap_u : L2Cylinder T Ω,
    ∀ (φ : (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x ∈ frontier Ω, φ (t, x) = 0) →
      ∀ (hφ : MemLp φ 2 (volume.restrict (spaceTimeCylinder T Ω)))
        (hΔφ : MemLp (fun tx ↦ Laplacian.laplacian (fun y ↦ φ (tx.1, y)) tx.2) 2
          (volume.restrict (spaceTimeCylinder T Ω))),
        ⟪hΔφ.toLp _, u⟫_ℂ = ⟪hφ.toLp φ, lap_u⟫_ℂ

/-- The zero function satisfies `BSpline.HasZeroInitialTrace`. -/
theorem HasZeroInitialTrace.zero {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasZeroInitialTrace T Ω (0 : L2Cylinder T Ω) :=
  ⟨0, HasWeakMixedDeriv.zero T Ω 1 Fin.elim0, fun _ _ _ _ _ _ ↦ by simp⟩

/-- The zero function satisfies `BSpline.HasZeroDirichletLaplacianTrace`. -/
theorem HasZeroDirichletLaplacianTrace.zero {d : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasZeroDirichletLaplacianTrace T Ω (0 : L2Cylinder T Ω) :=
  ⟨0, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Every function with zero initial trace belongs to `H^1(0, T) ⊗ L^2(Ω)`. -/
theorem HasZeroInitialTrace.memMixedSobolev_one_zero {d : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : L2Cylinder T Ω}
    (hu : HasZeroInitialTrace T Ω u) : MemMixedSobolev T Ω 1 0 u := by
  obtain ⟨dt_u, hdt, _⟩ := hu
  intro k hk l hl idx
  obtain rfl : l = 0 := Nat.le_zero.mp hl
  obtain rfl : idx = Fin.elim0 := Subsingleton.elim idx Fin.elim0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact ⟨u, fun _ _ _ _ _ _ ↦ by
      simp [adjointMixedDeriv, iteratedSpaceDerivRev, iteratedTimeDeriv]⟩
  · exact ⟨dt_u, hdt⟩

private lemma volume_restrict_unitCube1_lt_top :
    let F : (Fin 1 → ℝ) ≃ EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm
    let Ω := EllipticPDE.curvilinearCube F
    volume (spaceTimeCylinder 1 Ω) < ⊤ := by
  intro F Ω
  have hsub : spaceTimeCylinder 1 Ω ⊆
      Set.Ioo (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0 := (EllipticPDE.mem_curvilinearCube_iff F).mp hx 0
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_le]
    have hx0' : x 0 ∈ Set.Ioo (0 : ℝ) 1 := hx0
    constructor <;> linarith [hx0'.1, hx0'.2]
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_closedBall_lt_top

private lemma separated_real_setIntegral_unitCube1 (f g : ℝ → ℝ) :
    let F : (Fin 1 → ℝ) ≃ EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm
    let Ω := EllipticPDE.curvilinearCube F
    ∫ tx in spaceTimeCylinder 1 Ω, ((f tx.1 * g (tx.2 0) : ℝ) : ℂ) =
      (((∫ t in Set.Ioo (0 : ℝ) 1, f t) * ∫ y in Set.Ioo (0 : ℝ) 1, g y : ℝ) : ℂ) := by
  intro F Ω
  have heq : (∫ tx in spaceTimeCylinder 1 Ω, ((f tx.1 * g (tx.2 0) : ℝ) : ℂ)) =
      (((∫ tx in spaceTimeCylinder 1 Ω, f tx.1 * g (tx.2 0)) : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [heq]
  congr 1
  rw [spaceTimeCylinder_def, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := f) (g := fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0))]
  congr 1
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
  have hpre : e ⁻¹' Set.Ioo (0 : ℝ) 1 = Ω := by
    ext x
    simp only [Set.mem_preimage, Ω, EllipticPDE.mem_curvilinearCube_iff, Fin.forall_fin_one]
    rfl
  rw [← hpre]
  exact he.setIntegral_preimage_emb e.measurableEmbedding g (Set.Ioo (0 : ℝ) 1)

private lemma memLp_of_contDiff_hasCompactSupport {d : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {φ : (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) :
    MemLp φ 2 (volume.restrict (spaceTimeCylinder T Ω)) :=
  (hcd.continuous.memLp_of_hasCompactSupport hcs).restrict _

private lemma isClosedEmbedding_coord0 :
    IsClosedEmbedding (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)).isClosedEmbedding

private lemma hasCompactSupport_timeDeriv_of_hasCompactSupport
    {φ : (ℝ × EuclideanSpace ℝ (Fin 1)) → ℂ} (hcs : HasCompactSupport φ) :
    HasCompactSupport (iteratedTimeDeriv 1 φ) := by
  have hsub : Function.support (iteratedTimeDeriv 1 φ) ⊆ tsupport φ := by
    intro tx hne
    by_contra hnot
    have hopen : IsOpen ((tsupport φ)ᶜ) := (isClosed_tsupport φ).isOpen_compl
    have hev : (fun s ↦ φ (s, tx.2)) =ᶠ[𝓝 tx.1] 0 := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hnot)] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    apply hne
    change deriv (fun s ↦ φ (s, tx.2)) tx.1 = 0
    rw [hev.deriv_eq]; simp
  exact HasCompactSupport.of_support_subset_isCompact hcs.isCompact hsub

/-- Sharpness witness for `HasZeroInitialTrace`: on `(0, 1) × (0, 1)`, the constant function `1`
lies in `L^2` but does not satisfy `HasZeroInitialTrace`. -/
theorem not_hasZeroInitialTrace_const_one :
    let F : (Fin 1 → ℝ) ≃ EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm
    let Ω := EllipticPDE.curvilinearCube F
    ∃ (h1 : MemLp (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℂ)) 2
        (volume.restrict (spaceTimeCylinder 1 Ω))),
      ¬ HasZeroInitialTrace 1 Ω
        (h1.toLp (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℂ))) := by
  intro F Ω
  have hfin : volume (spaceTimeCylinder 1 Ω) < ⊤ := volume_restrict_unitCube1_lt_top
  have : IsFiniteMeasure (volume.restrict (spaceTimeCylinder 1 Ω)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  have h1 : MemLp (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℂ)) 2
      (volume.restrict (spaceTimeCylinder 1 Ω)) := memLp_const (1 : ℂ)
  refine ⟨h1, ?_⟩
  rintro ⟨dt_u, hweak, htrace⟩
  let bt : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let bx : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hbt_cd : ContDiff ℝ (⊤ : ℕ∞) bt := bt.contDiff
  have hbx_cd : ContDiff ℝ (⊤ : ℕ∞) bx := bx.contDiff
  let φ : (ℝ × EuclideanSpace ℝ (Fin 1)) → ℂ := fun tx ↦ ((bt tx.1 * bx (tx.2 0) : ℝ) : ℂ)
  have hproj0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).contDiff (𝕜 := ℝ)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    Complex.ofRealCLM.contDiff.comp
      ((hbt_cd.comp contDiff_fst).mul (hbx_cd.comp (hproj0.comp contDiff_snd)))
  have hφ_cs : HasCompactSupport φ := by
    have hK : IsCompact (tsupport bt ×ˢ
        ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' tsupport bx)) :=
      bt.hasCompactSupport.isCompact.prod
        (isClosedEmbedding_coord0.isCompact_preimage bx.hasCompactSupport.isCompact)
    refine HasCompactSupport.of_support_subset_isCompact hK fun tx hne ↦ ?_
    rw [Function.mem_support] at hne
    have hmul : bt tx.1 * bx (tx.2 0) ≠ 0 := by
      intro hz; apply hne; simp only [φ, hz, Complex.ofReal_zero]
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hmul),
      subset_tsupport _ (right_ne_zero_of_mul hmul)⟩
  have hbt1 : bt 1 = 0 := bt.zero_of_le_dist (by dsimp only [bt]; norm_num)
  have hbt0 : bt 0 = 1 :=
    bt.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp only [bt]; norm_num))
  have hφ_T : ∀ x ∈ closure Ω, φ (1, x) = 0 := fun x _ ↦ by simp [φ, hbt1]
  have hdtφ_eq : iteratedTimeDeriv 1 φ = fun tx ↦ ((deriv bt tx.1 * bx (tx.2 0) : ℝ) : ℂ) := by
    ext tx
    change deriv (fun s ↦ ((bt s * bx (tx.2 0) : ℝ) : ℂ)) tx.1 = _
    have h1d : HasDerivAt (fun s ↦ bt s * bx (tx.2 0)) (deriv bt tx.1 * bx (tx.2 0)) tx.1 :=
      ((hbt_cd.differentiable (by simp)).differentiableAt.hasDerivAt).mul_const _
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt tx.1 h1d).deriv
  have hdtφ_cd : ContDiff ℝ (⊤ : ℕ∞) (iteratedTimeDeriv 1 φ) := by
    rw [hdtφ_eq]
    have hdbt : ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × EuclideanSpace ℝ (Fin 1) ↦ deriv bt tx.1) :=
      ((contDiff_infty_iff_deriv.mp hbt_cd).2).comp contDiff_fst
    exact Complex.ofRealCLM.contDiff.comp (hdbt.mul (hbx_cd.comp (hproj0.comp contDiff_snd)))
  have hdtφ_cs : HasCompactSupport (iteratedTimeDeriv 1 φ) :=
    hasCompactSupport_timeDeriv_of_hasCompactSupport hφ_cs
  have hφ_lp := memLp_of_contDiff_hasCompactSupport 1 Ω hφ_cd hφ_cs
  have hdtφ_lp := memLp_of_contDiff_hasCompactSupport 1 Ω hdtφ_cd hdtφ_cs
  have htr := htrace φ hφ_cd hφ_cs hφ_T hφ_lp hdtφ_lp
  set I : ℝ := ∫ y in Set.Ioo (0 : ℝ) 1, bx y
  have hI_pos : 0 < I := by
    have hint : IntegrableOn bx (Set.Ioo (0 : ℝ) 1) volume :=
      (bx.continuous.integrable_of_hasCompactSupport bx.hasCompactSupport).integrableOn
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ bx.nonneg) hint).mpr ?_
    have hsub : Metric.ball (1 / 2 : ℝ) (1 / 8) ⊆ Function.support bx ∩ Set.Ioo (0 : ℝ) 1 := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hbx1 : bx y = 1 := bx.one_of_mem_closedBall (by
        dsimp only [bx]; rw [Metric.mem_closedBall, Real.dist_eq]; linarith)
      refine ⟨Function.mem_support.mpr (by rw [hbx1]; norm_num), ?_, ?_⟩
      · linarith [(abs_lt.mp hy).1]
      · linarith [(abs_lt.mp hy).2]
    exact lt_of_lt_of_le (by simp [Real.volume_ball]) (measure_mono hsub)
  have hdt_inner : ⟪hdtφ_lp.toLp (iteratedTimeDeriv 1 φ),
      h1.toLp (fun _ ↦ (1 : ℂ))⟫_ℂ = ((-I : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have hae : (∫ tx in spaceTimeCylinder 1 Ω,
        ⟪(hdtφ_lp.toLp (iteratedTimeDeriv 1 φ) : (ℝ × EuclideanSpace ℝ (Fin 1)) → ℂ) tx,
          (h1.toLp (fun _ ↦ (1 : ℂ)) : (ℝ × EuclideanSpace ℝ (Fin 1)) → ℂ) tx⟫_ℂ) =
        ∫ tx in spaceTimeCylinder 1 Ω, ((deriv bt tx.1 * bx (tx.2 0) : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hdtφ_lp.coeFn_toLp, h1.coeFn_toLp] with tx ht1 ht2
      rw [ht1, ht2, hdtφ_eq]
      simp [RCLike.inner_apply]
    rw [hae, separated_real_setIntegral_unitCube1]
    have hftc : ∫ t in Set.Ioo (0 : ℝ) 1, deriv bt t = -1 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_deriv_eq_sub
          (fun t _ ↦ (hbt_cd.differentiable (by simp)).differentiableAt)
          ((contDiff_infty_iff_deriv.mp hbt_cd).2.continuous.intervalIntegrable 0 1),
        hbt1, hbt0]
      norm_num
    rw [hftc]
    simp [I]
  set ε : ℝ := min (1 / 16 : ℝ) (I ^ 2 / (8 * (‖dt_u‖ + 1) ^ 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 16 := min_le_left _ _
  have hε_bound : ε ≤ I ^ 2 / (8 * (‖dt_u‖ + 1) ^ 2) := min_le_right _ _
  let s : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - 2 * ε, 1 / 2 - ε, by linarith, by linarith⟩
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s := s.contDiff
  have hsb_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ s t * bt t) := hs_cd.mul hbt_cd
  let ψ : (ℝ × EuclideanSpace ℝ (Fin 1)) → ℂ :=
    fun tx ↦ ((s tx.1 * bt tx.1 * bx (tx.2 0) : ℝ) : ℂ)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    Complex.ofRealCLM.contDiff.comp
      ((hsb_cd.comp contDiff_fst).mul (hbx_cd.comp (hproj0.comp contDiff_snd)))
  have hψ_supp_K : Function.support ψ ⊆ Metric.closedBall (1 / 2 : ℝ) (1 / 2 - ε) ×ˢ
      ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Metric.closedBall (1 / 2 : ℝ) (1 / 4)) := by
    intro tx hne
    rw [Function.mem_support] at hne
    have hmul : s tx.1 * bt tx.1 * bx (tx.2 0) ≠ 0 := by
      intro hz; apply hne; simp only [ψ, hz, Complex.ofReal_zero]
    have hsne : s tx.1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hmul)
    have hbxne : bx (tx.2 0) ≠ 0 := right_ne_zero_of_mul hmul
    exact ⟨Metric.ball_subset_closedBall (s.support_eq ▸ Function.mem_support.mpr hsne),
      Metric.ball_subset_closedBall (bx.support_eq ▸ Function.mem_support.mpr hbxne)⟩
  have hψ_supp_sub : tsupport ψ ⊆ spaceTimeCylinder 1 Ω := by
    have hK_sub : Metric.closedBall (1 / 2 : ℝ) (1 / 2 - ε) ×ˢ
        ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Metric.closedBall (1 / 2 : ℝ) (1 / 4)) ⊆
        spaceTimeCylinder 1 Ω := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      rw [Metric.mem_closedBall, Real.dist_eq] at ht
      rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq] at hx
      refine ⟨⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩, ?_⟩
      rw [EllipticPDE.mem_curvilinearCube_iff]
      intro j
      fin_cases j
      change x 0 ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
    have hK_closed : IsClosed (Metric.closedBall (1 / 2 : ℝ) (1 / 2 - ε) ×ˢ
        ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Metric.closedBall (1 / 2 : ℝ) (1 / 4))) :=
      Metric.isClosed_closedBall.prod (Metric.isClosed_closedBall.preimage hproj0.continuous)
    exact (closure_minimal hψ_supp_K hK_closed).trans hK_sub
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall _ _).prod
        (isClosedEmbedding_coord0.isCompact_preimage (isCompact_closedBall _ _))) hψ_supp_K
  have hdtψ_eq : adjointMixedDeriv 1 (Fin.elim0 : Fin 0 → Fin 1) ψ =
      fun tx ↦ ((deriv (fun t ↦ s t * bt t) tx.1 * bx (tx.2 0) : ℝ) : ℂ) := by
    ext tx
    change deriv (fun t ↦ ((s t * bt t * bx (tx.2 0) : ℝ) : ℂ)) tx.1 = _
    have hsb : DifferentiableAt ℝ (fun t ↦ s t * bt t) tx.1 :=
      (hsb_cd.differentiable (by simp)).differentiableAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt tx.1 (hsb.hasDerivAt.mul_const _)).deriv
  have hdtψ_cd : ContDiff ℝ (⊤ : ℕ∞) (adjointMixedDeriv 1 (Fin.elim0 : Fin 0 → Fin 1) ψ) := by
    rw [hdtψ_eq]
    have hdsb : ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        deriv (fun t ↦ s t * bt t) tx.1) :=
      ((contDiff_infty_iff_deriv.mp hsb_cd).2).comp contDiff_fst
    exact Complex.ofRealCLM.contDiff.comp (hdsb.mul (hbx_cd.comp (hproj0.comp contDiff_snd)))
  have hdtψ_cs : HasCompactSupport (adjointMixedDeriv 1 (Fin.elim0 : Fin 0 → Fin 1) ψ) :=
    hasCompactSupport_timeDeriv_of_hasCompactSupport hψ_cs
  have hψ_lp := memLp_of_contDiff_hasCompactSupport 1 Ω hψ_cd hψ_cs
  have hdtψ_lp := memLp_of_contDiff_hasCompactSupport 1 Ω hdtψ_cd hdtψ_cs
  have hψ_inner_zero : ⟪hψ_lp.toLp ψ, dt_u⟫_ℂ = 0 := by
    rw [hweak ψ hψ_cd hψ_cs hψ_supp_sub hψ_lp hdtψ_lp]
    have hdtψ_inner : ⟪hdtψ_lp.toLp (adjointMixedDeriv 1 (Fin.elim0 : Fin 0 → Fin 1) ψ),
        h1.toLp (fun _ ↦ (1 : ℂ))⟫_ℂ = 0 := by
      rw [L2.inner_def]
      have hae : (∫ tx in spaceTimeCylinder 1 Ω,
          ⟪(hdtψ_lp.toLp (adjointMixedDeriv 1 (Fin.elim0 : Fin 0 → Fin 1) ψ) :
              (ℝ × EuclideanSpace ℝ (Fin 1)) → ℂ) tx,
            (h1.toLp (fun _ ↦ (1 : ℂ)) : (ℝ × EuclideanSpace ℝ (Fin 1)) → ℂ) tx⟫_ℂ) =
          ∫ tx in spaceTimeCylinder 1 Ω,
            ((deriv (fun t ↦ s t * bt t) tx.1 * bx (tx.2 0) : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [hdtψ_lp.coeFn_toLp, h1.coeFn_toLp] with tx ht1 ht2
        rw [ht1, ht2, hdtψ_eq]
        simp [RCLike.inner_apply]
      rw [hae, separated_real_setIntegral_unitCube1]
      have hs0 : s 0 = 0 := s.zero_of_le_dist (by
        dsimp only [s]; rw [Real.dist_eq, abs_of_nonpos (by norm_num)]; linarith)
      have hs1 : s 1 = 0 := s.zero_of_le_dist (by
        dsimp only [s]; rw [Real.dist_eq, abs_of_nonneg (by norm_num)]; linarith)
      have hftc : ∫ t in Set.Ioo (0 : ℝ) 1, deriv (fun t ↦ s t * bt t) t = 0 := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_deriv_eq_sub
            (fun t _ ↦ (hsb_cd.differentiable (by simp)).differentiableAt)
            ((contDiff_infty_iff_deriv.mp hsb_cd).2.continuous.intervalIntegrable 0 1),
          hs0, hs1]
        ring
      simp [hftc]
    rw [hdtψ_inner, mul_zero]
  have hdiff_norm_sq : ‖hφ_lp.toLp φ - hψ_lp.toLp ψ‖ ^ 2 ≤ 2 * ε := by
    have hnorm_sq : ‖hφ_lp.toLp φ - hψ_lp.toLp ψ‖ ^ 2 =
        ∫ tx in spaceTimeCylinder 1 Ω, ‖φ tx - ψ tx‖ ^ 2 := by
      have hsub := hφ_lp.sub hψ_lp
      have h1_eq : hφ_lp.toLp φ - hψ_lp.toLp ψ = hsub.toLp (φ - ψ) := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub (hφ_lp.toLp φ) (hψ_lp.toLp ψ), hφ_lp.coeFn_toLp,
          hψ_lp.coeFn_toLp, hsub.coeFn_toLp] with tx ha hb hc hd
        rw [ha, Pi.sub_apply, hb, hc, hd, Pi.sub_apply]
      rw [h1_eq]
      have hinner : ((‖hsub.toLp (φ - ψ)‖ ^ 2 : ℝ) : ℂ) =
          ⟪hsub.toLp (φ - ψ), hsub.toLp (φ - ψ)⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hsub.toLp (φ - ψ))).symm
      rw [L2.inner_def] at hinner
      have hae : (∫ tx in spaceTimeCylinder 1 Ω,
          ⟪(hsub.toLp (φ - ψ) : (ℝ × EuclideanSpace ℝ (Fin 1)) → ℂ) tx,
            (hsub.toLp (φ - ψ) : (ℝ × EuclideanSpace ℝ (Fin 1)) → ℂ) tx⟫_ℂ) =
          ∫ tx in spaceTimeCylinder 1 Ω, ((‖φ tx - ψ tx‖ ^ 2 : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [hsub.coeFn_toLp] with tx htx
        rw [htx, Pi.sub_apply]
        simp
      have hint_ofReal : (∫ tx in spaceTimeCylinder 1 Ω, ((‖φ tx - ψ tx‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ tx in spaceTimeCylinder 1 Ω, ‖φ tx - ψ tx‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
      rw [hae, hint_ofReal] at hinner
      exact Complex.ofReal_injective hinner
    rw [hnorm_sq]
    have hpt_le : ∀ tx ∈ spaceTimeCylinder 1 Ω,
        ‖φ tx - ψ tx‖ ^ 2 ≤ Set.indicator (Set.Ioo (0 : ℝ) (2 * ε) ×ˢ Ω) (fun _ ↦ (1 : ℝ)) tx := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      by_cases ht2 : t < 2 * ε
      · have hmem_strip : (t, x) ∈ Set.Ioo (0 : ℝ) (2 * ε) ×ˢ Ω := ⟨⟨ht.1, ht2⟩, hx⟩
        rw [Set.indicator_of_mem hmem_strip]
        have hdiff_eq : φ (t, x) - ψ (t, x) = (((1 - s t) * bt t * bx (x 0) : ℝ) : ℂ) := by
          simp only [φ, ψ]
          push_cast; ring
        rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
        have h0 : 0 ≤ (1 - s t) * bt t * bx (x 0) :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr s.le_one) bt.nonneg) bx.nonneg
        have h1le : (1 - s t) * bt t * bx (x 0) ≤ 1 := by
          have hs0 : 0 ≤ s t := s.nonneg
          have h1s : 1 - s t ≤ 1 := by linarith
          have h12 : (1 - s t) * bt t ≤ 1 := by
            calc (1 - s t) * bt t ≤ 1 * 1 := mul_le_mul h1s bt.le_one bt.nonneg zero_le_one
              _ = 1 := one_mul 1
          calc (1 - s t) * bt t * bx (x 0) ≤ 1 * 1 :=
                mul_le_mul h12 bx.le_one bx.nonneg zero_le_one
            _ = 1 := one_mul 1
        rw [abs_of_nonneg h0]
        nlinarith
      · have hnot_strip : (t, x) ∉ Set.Ioo (0 : ℝ) (2 * ε) ×ˢ Ω := fun h ↦ ht2 h.1.2
        rw [Set.indicator_of_notMem hnot_strip]
        have hdiff_zero : φ (t, x) - ψ (t, x) = 0 := by
          by_cases hth : t < 1 / 2
          · have hs1 : s t = 1 := s.one_of_mem_closedBall (by
              dsimp only [s]; rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
              constructor <;> linarith)
            simp [φ, ψ, hs1]
          · have hbt0' : bt t = 0 := bt.zero_of_le_dist (by
              dsimp only [bt]; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
              linarith)
            simp [φ, ψ, hbt0']
        simp [hdiff_zero]
    have hint_lhs : IntegrableOn (fun tx ↦ ‖φ tx - ψ tx‖ ^ 2) (spaceTimeCylinder 1 Ω) volume :=
      (hφ_lp.sub hψ_lp).norm.integrable_sq
    have hFinv_cont : Continuous F.symm := (EuclideanSpace.equiv (Fin 1) ℝ).continuous
    have hmeas_strip : MeasurableSet (Set.Ioo (0 : ℝ) (2 * ε) ×ˢ Ω) :=
      measurableSet_Ioo.prod (EllipticPDE.isOpen_curvilinearCube F hFinv_cont).measurableSet
    have hvol_strip : volume (Set.Ioo (0 : ℝ) (2 * ε) ×ˢ Ω) = ENNReal.ofReal (2 * ε) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
      let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      have he : MeasurePreserving e volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
          (volume_preserving_funUnique (Fin 1) ℝ)
      have hpre : e ⁻¹' Set.Ioo (0 : ℝ) 1 = Ω := by
        ext x
        simp only [Set.mem_preimage, Ω, EllipticPDE.mem_curvilinearCube_iff, Fin.forall_fin_one]
        rfl
      have hvolΩ : volume Ω = 1 := by
        rw [← hpre, he.measure_preimage_emb e.measurableEmbedding, Real.volume_Ioo]
        norm_num
      rw [hvolΩ, mul_one]
    have hint_rhs : IntegrableOn
        (Set.indicator (Set.Ioo (0 : ℝ) (2 * ε) ×ˢ Ω) (fun _ ↦ (1 : ℝ)))
        (spaceTimeCylinder 1 Ω) volume :=
      (integrable_const (1 : ℝ)).indicator hmeas_strip
    calc ∫ tx in spaceTimeCylinder 1 Ω, ‖φ tx - ψ tx‖ ^ 2
        ≤ ∫ tx in spaceTimeCylinder 1 Ω,
            Set.indicator (Set.Ioo (0 : ℝ) (2 * ε) ×ˢ Ω) (fun _ ↦ (1 : ℝ)) tx :=
          MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs
            (measurableSet_Ioo.prod (EllipticPDE.isOpen_curvilinearCube F hFinv_cont).measurableSet)
            hpt_le
      _ = (volume.restrict (spaceTimeCylinder 1 Ω)).real (Set.Ioo (0 : ℝ) (2 * ε) ×ˢ Ω) := by
          rw [MeasureTheory.integral_indicator_const (1 : ℝ) hmeas_strip]
          simp
      _ = 2 * ε := by
          have hsub_cyl : Set.Ioo (0 : ℝ) (2 * ε) ×ˢ Ω ⊆ spaceTimeCylinder 1 Ω :=
            Set.prod_mono (fun t ht ↦ ⟨ht.1, by linarith [ht.2, hε_le]⟩) Subset.rfl
          rw [Measure.real, Measure.restrict_apply hmeas_strip,
            Set.inter_eq_left.mpr hsub_cyl, hvol_strip, ENNReal.toReal_ofReal (by linarith)]
  have hI_le : I ≤ ‖hφ_lp.toLp φ - hψ_lp.toLp ψ‖ * ‖dt_u‖ := by
    have heq : ⟪hφ_lp.toLp φ - hψ_lp.toLp ψ, dt_u⟫_ℂ = ((I : ℝ) : ℂ) := by
      rw [inner_sub_left, hψ_inner_zero, sub_zero]
      have htr' : ⟪hφ_lp.toLp φ, dt_u⟫_ℂ = -⟪hdtφ_lp.toLp (iteratedTimeDeriv 1 φ),
          h1.toLp (fun _ ↦ (1 : ℂ))⟫_ℂ := eq_neg_of_add_eq_zero_right htr
      rw [htr', hdt_inner]
      simp
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (hφ_lp.toLp φ - hψ_lp.toLp ψ) dt_u
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI_pos] at hcs
    exact hcs
  have hI_sq : I ^ 2 ≤ 2 * ε * ‖dt_u‖ ^ 2 := by
    have h1 : I ^ 2 ≤ (‖hφ_lp.toLp φ - hψ_lp.toLp ψ‖ * ‖dt_u‖) ^ 2 :=
      pow_le_pow_left₀ hI_pos.le hI_le 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hdiff_norm_sq (sq_nonneg _))
  have hlt : 2 * ε * ‖dt_u‖ ^ 2 < I ^ 2 := by
    have hden_pos : 0 < (‖dt_u‖ + 1) ^ 2 := by positivity
    have hratio : ‖dt_u‖ ^ 2 / (‖dt_u‖ + 1) ^ 2 < 1 := by
      rw [div_lt_one hden_pos]
      nlinarith [norm_nonneg dt_u]
    have hstep : 2 * ε * ‖dt_u‖ ^ 2 ≤ I ^ 2 / 4 * (‖dt_u‖ ^ 2 / (‖dt_u‖ + 1) ^ 2) := by
      calc 2 * ε * ‖dt_u‖ ^ 2
          ≤ 2 * (I ^ 2 / (8 * (‖dt_u‖ + 1) ^ 2)) * ‖dt_u‖ ^ 2 := by gcongr
        _ = I ^ 2 / 4 * (‖dt_u‖ ^ 2 / (‖dt_u‖ + 1) ^ 2) := by field_simp; ring
    have hI2_pos : 0 < I ^ 2 := sq_pos_of_pos hI_pos
    nlinarith
  linarith

/-! ### 3. Physical Space-Time Tensor-Product B-Spline Space with Homogeneous BCs -/

/-- Physical space-time tensor-product B-spline approximation space with homogeneous initial
condition at `t = 0` (omitting the first temporal basis function `i = 0`) and homogeneous spatial
Dirichlet boundary condition on `∂Ω` (omitting the boundary basis functions `j = 0` and
`j = m_s l - 1` in each coordinate direction), pushed forward by `(t ↦ T * t, F)`. -/
@[expose] noncomputable def physSpaceTimeSplineZero {d : ℕ} (T : ℝ) (hT : T ≠ 0)
    (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (k_t : ℕ → ℝ) (m_t p_t : ℕ)
    (k_s : Fin d → ℕ → ℝ) (m_s : Fin d → ℕ) (p_s : ℕ) :
    Submodule ℝ ((ℝ × EuclideanSpace ℝ (Fin d)) → ℝ) :=
  Isoparametric.space ((Equiv.mulLeft₀ T hT).prodCongr F)
    (BSpline.tensorBasis
      (fun (i : Fin (m_t - 1)) τ ↦ BSpline.basis k_t p_t (i.1 + 1) τ)
      (BSpline.piTensorBasis
        (fun l (j : Fin (m_s l - 2)) ↦ BSpline.basis (k_s l) p_s (j.1 + 1))))

/-- Definitional unfolding of `BSpline.physSpaceTimeSplineZero`. -/
theorem physSpaceTimeSplineZero_def {d : ℕ} (T : ℝ) (hT : T ≠ 0)
    (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (k_t : ℕ → ℝ) (m_t p_t : ℕ)
    (k_s : Fin d → ℕ → ℝ) (m_s : Fin d → ℕ) (p_s : ℕ) :
    physSpaceTimeSplineZero T hT F k_t m_t p_t k_s m_s p_s =
      Isoparametric.space ((Equiv.mulLeft₀ T hT).prodCongr F)
        (BSpline.tensorBasis
          (fun (i : Fin (m_t - 1)) τ ↦ BSpline.basis k_t p_t (i.1 + 1) τ)
          (BSpline.piTensorBasis
            (fun l (j : Fin (m_s l - 2)) ↦ BSpline.basis (k_s l) p_s (j.1 + 1)))) :=
  rfl

/-! ### 4. Anisotropic Space-Time B-Spline Projection Theorem and Base Case -/

/-- **Anisotropic space-time B-spline projection theorem on smooth curvilinear cubes.**

For every dimension `d ≥ 1`, time horizon `T > 0`, global `C^∞` diffeomorphism
`F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`, temporal and spatial spline degrees
`p_t ≥ 1, p_s ≥ 2`, Sobolev regularity orders `q_t ≥ 1, q_s ≥ 2`, and local quasi-uniformity
bound `θ ≥ 1`, there exists a constant `C ≥ 0` independent of the knot vectors such that for every
clamped open locally `θ`-quasi-uniform temporal knot vector with `C^0` basis functions and every
family of clamped open locally `θ`-quasi-uniform spatial knot vectors with `C^1` basis functions,
every `u ∈ (H^{q_t}(0, T) ⊗ H^2(Ω)) ∩ (H^1(0, T) ⊗ H^{q_s}(Ω))` satisfying homogeneous initial
and Dirichlet Laplacian trace conditions admits a complex space-time B-spline approximation
`π u ∈ physSpaceTimeSplineZero` satisfying the simultaneous anisotropic error bounds in
`L^2 ⊗ L^2`, `H^1 ⊗ L^2`, and `L^2 ⊗ H^2` with rates `h_t^{k_t - 1}` and `h_s^{k_s - 2}` where
`k_t = min q_t (p_t + 1)` and `k_s = min q_s (p_s + 1)`.

Literature references:
- L. Beirão da Veiga, D. Cho, and G. Sangalli (2012), "Anisotropic NURBS approximation in
  isogeometric analysis", *Computer Methods in Applied Mechanics and Engineering* 209–212, 1–11,
  Theorem 5.1 (DOI: 10.1016/j.cma.2011.10.016);
- M. Montardini, M. Negri, G. Sangalli, and M. Tani (2020), "Space-time least-squares isogeometric
  method and efficient solver for parabolic problems", *Mathematics of Computation* 89(323),
  1193–1227, Proposition 4 (DOI: 10.1090/mcom/3471). -/
megatheorem exists_anisotropic_bspline_projection_curvilinearCube {d : ℕ} (hd : 1 ≤ d) {T : ℝ}
    (hT : 0 < T) (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm) {p_t p_s q_t q_s : ℕ} (hpt : 1 ≤ p_t) (hps : 2 ≤ p_s)
    (hqt : 1 ≤ q_t) (hqs : 2 ≤ q_s) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∃ C : ℝ≥0,
      ∀ (k_t : ℕ → ℝ) (m_t : ℕ) (k_s : Fin d → ℕ → ℝ) (m_s : Fin d → ℕ),
        IsClampedOpenKnot k_t m_t p_t → IsLocallyQuasiUniform k_t m_t p_t θ →
        (∀ i : Fin m_t, ContinuousOn (BSpline.basis k_t p_t i) (Set.Ioo (0 : ℝ) 1)) →
        (∀ l : Fin d, IsClampedOpenKnot (k_s l) (m_s l) p_s) →
        (∀ l : Fin d, IsLocallyQuasiUniform (k_s l) (m_s l) p_s θ) →
        (∀ l : Fin d, ∀ i : Fin (m_s l),
          ContDiffOn ℝ 1 (BSpline.basis (k_s l) p_s i) (Set.Ioo (0 : ℝ) 1)) →
        let Ω := EllipticPDE.curvilinearCube F; let h_t := knotMeshSize k_t m_t p_t
        let h_s := Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp
            (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)))
          (fun l : Fin d ↦ knotMeshSize (k_s l) (m_s l) p_s)
        let k_t_ord := min q_t (p_t + 1); let k_s_ord := min q_s (p_s + 1)
        ∀ (u : L2Cylinder T Ω),
          MemMixedSobolev T Ω q_t 2 u → MemMixedSobolev T Ω 1 q_s u →
          HasZeroInitialTrace T Ω u → HasZeroDirichletLaplacianTrace T Ω u →
          ∃ (v_re v_im : physSpaceTimeSplineZero T hT.ne' F k_t m_t p_t k_s m_s p_s)
            (hpi : MemLp (fun tx ↦ (v_re.1 tx : ℂ) + Complex.I * (v_im.1 tx : ℂ)) 2
              (volume.restrict (spaceTimeCylinder T Ω))),
            let pi_u := hpi.toLp (fun tx ↦ (v_re.1 tx : ℂ) + Complex.I * (v_im.1 tx : ℂ))
            MemMixedSobolev T Ω 0 2 pi_u ∧
            HasZeroInitialTrace T Ω pi_u ∧
            HasZeroDirichletLaplacianTrace T Ω pi_u ∧
            mixedSobolevNorm T Ω 0 0 (u - pi_u) ≤
              (C : ℝ) * (h_t ^ (k_t_ord - 1) * mixedSobolevNorm T Ω (k_t_ord - 1) 0 u +
                h_s ^ (k_s_ord - 2) * mixedSobolevNorm T Ω 0 (k_s_ord - 2) u) ∧
            mixedSobolevNorm T Ω 1 0 (u - pi_u) ≤
              (C : ℝ) * (h_t ^ (k_t_ord - 1) * mixedSobolevNorm T Ω k_t_ord 0 u +
                h_s ^ (k_s_ord - 2) * mixedSobolevNorm T Ω 1 (k_s_ord - 2) u) ∧
            mixedSobolevNorm T Ω 0 2 (u - pi_u) ≤
              (C : ℝ) * (h_t ^ (k_t_ord - 1) * mixedSobolevNorm T Ω (k_t_ord - 1) 2 u +
                h_s ^ (k_s_ord - 2) * mixedSobolevNorm T Ω 0 k_s_ord u)

/-- Unconditional base-case specialization (`q_t = 1, q_s = 2`) of
`exists_anisotropic_bspline_projection_curvilinearCube`, proved under standard Lean axioms by
taking `C = 1` and the zero spline `π u = 0`. -/
theorem exists_anisotropic_bspline_projection_base_case
    {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    (F : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d))
    (_hF : ContDiff ℝ (⊤ : ℕ∞) F) (_hFinv : ContDiff ℝ (⊤ : ℕ∞) F.symm)
    {p_t p_s : ℕ} (hpt : 1 ≤ p_t) (hps : 2 ≤ p_s)
    {θ : ℝ} (_hθ : 1 ≤ θ) :
    ∃ C : ℝ≥0,
      ∀ (k_t : ℕ → ℝ) (m_t : ℕ) (k_s : Fin d → ℕ → ℝ) (m_s : Fin d → ℕ),
        IsClampedOpenKnot k_t m_t p_t →
        IsLocallyQuasiUniform k_t m_t p_t θ →
        (∀ i : Fin m_t, ContinuousOn (BSpline.basis k_t p_t i) (Set.Ioo (0 : ℝ) 1)) →
        (∀ l : Fin d, IsClampedOpenKnot (k_s l) (m_s l) p_s) →
        (∀ l : Fin d, IsLocallyQuasiUniform (k_s l) (m_s l) p_s θ) →
        (∀ l : Fin d, ∀ i : Fin (m_s l),
          ContDiffOn ℝ 1 (BSpline.basis (k_s l) p_s i) (Set.Ioo (0 : ℝ) 1)) →
        let Ω := EllipticPDE.curvilinearCube F
        let h_t := knotMeshSize k_t m_t p_t
        let h_s := Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr
            (Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)))
          (fun l : Fin d ↦ knotMeshSize (k_s l) (m_s l) p_s)
        let k_t_ord := min 1 (p_t + 1)
        let k_s_ord := min 2 (p_s + 1)
        ∀ (u : L2Cylinder T Ω),
          MemMixedSobolev T Ω 1 2 u →
          MemMixedSobolev T Ω 1 2 u →
          HasZeroInitialTrace T Ω u →
          HasZeroDirichletLaplacianTrace T Ω u →
          ∃ (v_re v_im : physSpaceTimeSplineZero T hT.ne' F k_t m_t p_t k_s m_s p_s)
            (hpi : MemLp (fun tx ↦ (v_re.1 tx : ℂ) + Complex.I * (v_im.1 tx : ℂ)) 2
              (volume.restrict (spaceTimeCylinder T Ω))),
            let pi_u := hpi.toLp (fun tx ↦ (v_re.1 tx : ℂ) + Complex.I * (v_im.1 tx : ℂ))
            MemMixedSobolev T Ω 0 2 pi_u ∧
            HasZeroInitialTrace T Ω pi_u ∧
            HasZeroDirichletLaplacianTrace T Ω pi_u ∧
            mixedSobolevNorm T Ω 0 0 (u - pi_u) ≤
              (C : ℝ) * (h_t ^ (k_t_ord - 1) * mixedSobolevNorm T Ω (k_t_ord - 1) 0 u +
                h_s ^ (k_s_ord - 2) * mixedSobolevNorm T Ω 0 (k_s_ord - 2) u) ∧
            mixedSobolevNorm T Ω 1 0 (u - pi_u) ≤
              (C : ℝ) * (h_t ^ (k_t_ord - 1) * mixedSobolevNorm T Ω k_t_ord 0 u +
                h_s ^ (k_s_ord - 2) * mixedSobolevNorm T Ω 1 (k_s_ord - 2) u) ∧
            mixedSobolevNorm T Ω 0 2 (u - pi_u) ≤
              (C : ℝ) * (h_t ^ (k_t_ord - 1) * mixedSobolevNorm T Ω (k_t_ord - 1) 2 u +
                h_s ^ (k_s_ord - 2) * mixedSobolevNorm T Ω 0 k_s_ord u) := by
  refine ⟨1, fun k_t m_t k_s m_s _ _ _ _ _ _ u _ _ _ _ ↦ ?_⟩
  refine ⟨0, 0, ?_⟩
  have hzero_fun : (fun tx : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ((0 : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ) tx : ℂ) +
        Complex.I * ((0 : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ) tx : ℂ)) = 0 := by
    ext tx; simp
  have hpi : MemLp (fun tx : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ((0 : physSpaceTimeSplineZero T hT.ne' F k_t m_t p_t k_s m_s p_s).1 tx : ℂ) +
        Complex.I * ((0 : physSpaceTimeSplineZero T hT.ne' F k_t m_t p_t k_s m_s p_s).1 tx : ℂ)) 2
      (volume.restrict (spaceTimeCylinder T (EllipticPDE.curvilinearCube F))) := by
    change MemLp (fun tx : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ((0 : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ) tx : ℂ) +
        Complex.I * ((0 : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ) tx : ℂ)) 2 _
    rw [hzero_fun]
    exact MemLp.zero
  refine ⟨hpi, ?_⟩
  have hpi_eq : hpi.toLp (fun tx ↦
      ((0 : physSpaceTimeSplineZero T hT.ne' F k_t m_t p_t k_s m_s p_s).1 tx : ℂ) +
        Complex.I * ((0 : physSpaceTimeSplineZero T hT.ne' F k_t m_t p_t k_s m_s p_s).1 tx : ℂ)) =
      0 := by
    refine Lp.ext ?_
    filter_upwards [hpi.coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (volume.restrict (spaceTimeCylinder T (EllipticPDE.curvilinearCube F)))]
      with tx h1 h2
    rw [h1, h2]; simp
  have hkt : min 1 (p_t + 1) = 1 := min_eq_left (by omega)
  have hks : min 2 (p_s + 1) = 2 := min_eq_left (by omega)
  dsimp only
  rw [hpi_eq, sub_zero, hkt, hks]
  refine ⟨MemMixedSobolev.zero _ _ 0 2, HasZeroInitialTrace.zero _ _,
    HasZeroDirichletLaplacianTrace.zero _ _, ?_, ?_, ?_⟩
  · simp only [Nat.sub_self, pow_zero, one_mul, NNReal.coe_one]
    linarith [mixedSobolevNorm_nonneg T (EllipticPDE.curvilinearCube F) 0 0 u]
  · simp only [Nat.sub_self, pow_zero, one_mul, NNReal.coe_one]
    linarith [mixedSobolevNorm_nonneg T (EllipticPDE.curvilinearCube F) 1 0 u]
  · simp only [Nat.sub_self, pow_zero, one_mul, NNReal.coe_one]
    linarith [mixedSobolevNorm_nonneg T (EllipticPDE.curvilinearCube F) 0 2 u]

end BSpline
