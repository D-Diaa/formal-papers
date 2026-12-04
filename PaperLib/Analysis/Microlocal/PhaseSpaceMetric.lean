module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scale-Dependent Phase-Space Metrics, Thickenings, Lattices, and Rapid Decay

This module develops foundational geometric and analytic tools for semiclassical and microlocal
phase-space analysis: the scale-dependent anisotropic metric $d_R$ on $E \times F$, open
anisotropic phase-space thickenings, scaled integer phase-space lattices in
$\mathbb{R}^d \times \mathbb{R}^d$, and the rapid decay predicate for parameter-dependent
functions.

## Main declarations

- `Microlocal.phaseSpaceDist`, `Microlocal.phaseSpaceDist_eq_zero_iff`,
  `Microlocal.phaseSpaceDist_triangle`, `Microlocal.continuous_phaseSpaceDist`:
  scale-dependent anisotropic metric $d_R((x,\xi),(y,\eta)) = R^{-1/2}\|x-y\| + R^{1/2}\|\xi-\eta\|$
  and its metric and continuity properties.
- `Microlocal.phaseSpaceThickening`, `Microlocal.isOpen_phaseSpaceThickening`,
  `Microlocal.phaseSpaceThickening_phaseSpaceThickening`,
  `Microlocal.le_phaseSpaceDist_of_notMem_phaseSpaceThickening`: open anisotropic thickenings,
  nesting under radius addition, and lower bounds on $d_R$ outside thickenings.
- `Microlocal.phaseSpaceLatticePoint`, `Microlocal.phaseSpaceLattice`,
  `Microlocal.exists_phaseSpaceLatticePoint_dist_le`,
  `Microlocal.finite_phaseSpaceLattice_inter_of_isBounded`: scaled phase-space lattice
  $(r^{1/2}\mathbb{Z}^d) \times (r^{-1/2}\mathbb{Z}^d)$, covering radius $2\sqrt{d}$, and
  local finiteness on bounded sets.
- `Microlocal.IsRapDec`, `Microlocal.isRapDec_add`, `Microlocal.isRapDec_smul`,
  `Microlocal.isRapDec_mul`, `Microlocal.isRapDec_comp_mul_pos`, `Microlocal.isRapDec_exp_neg`:
  rapid polynomial decay at infinity and its closure properties.
-/

public section

namespace Microlocal

/-! ### Scale-dependent phase-space metric -/

section PhaseSpaceMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Scale-dependent anisotropic phase-space metric on $E \times F$ at scale $R > 0$, given by
$d_R((x, \xi), (y, \eta)) = R^{-1/2} \|x - y\| + R^{1/2} \|\xi - \eta\|$. -/
noncomputable def phaseSpaceDist (R : ℝ) (p q : E × F) : ℝ :=
  (Real.sqrt R)⁻¹ * ‖p.1 - q.1‖ + Real.sqrt R * ‖p.2 - q.2‖

/-- Definitional expansion of `phaseSpaceDist`. -/
theorem phaseSpaceDist_def :
    (phaseSpaceDist : ℝ → E × F → E × F → ℝ) = fun R p q ↦
      (Real.sqrt R)⁻¹ * ‖p.1 - q.1‖ + Real.sqrt R * ‖p.2 - q.2‖ := by rfl

/-- Pointwise evaluation of `phaseSpaceDist`. -/
@[grind =]
theorem phaseSpaceDist_apply (R : ℝ) (p q : E × F) :
    phaseSpaceDist R p q = (Real.sqrt R)⁻¹ * ‖p.1 - q.1‖ + Real.sqrt R * ‖p.2 - q.2‖ := by rfl

/-- The scale-dependent phase-space distance is nonnegative for every real scale parameter. -/
theorem phaseSpaceDist_nonneg (R : ℝ) (p q : E × F) : 0 ≤ phaseSpaceDist R p q := by
  rw [phaseSpaceDist_apply]
  positivity

/-- The phase-space distance from a point to itself vanishes. -/
@[simp, grind =]
theorem phaseSpaceDist_self (R : ℝ) (p : E × F) : phaseSpaceDist R p p = 0 := by
  simp [phaseSpaceDist_apply]

/-- Symmetry of the scale-dependent phase-space distance. -/
theorem phaseSpaceDist_comm (R : ℝ) (p q : E × F) :
    phaseSpaceDist R p q = phaseSpaceDist R q p := by
  simp only [phaseSpaceDist_apply, norm_sub_rev]

/-- Triangle inequality for the scale-dependent phase-space distance. -/
theorem phaseSpaceDist_triangle (R : ℝ) (p q r : E × F) :
    phaseSpaceDist R p r ≤ phaseSpaceDist R p q + phaseSpaceDist R q r := by
  simp only [phaseSpaceDist_apply]
  have h1 : (Real.sqrt R)⁻¹ * ‖p.1 - r.1‖ ≤
      (Real.sqrt R)⁻¹ * ‖p.1 - q.1‖ + (Real.sqrt R)⁻¹ * ‖q.1 - r.1‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub p.1 q.1 r.1) (by positivity)
  have h2 : Real.sqrt R * ‖p.2 - r.2‖ ≤
      Real.sqrt R * ‖p.2 - q.2‖ + Real.sqrt R * ‖q.2 - r.2‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub p.2 q.2 r.2) (by positivity)
  linarith

/-- Positive-definiteness of the scale-dependent phase-space distance for positive scale $R$. -/
theorem phaseSpaceDist_eq_zero_iff {R : ℝ} (hR : 0 < R) {p q : E × F} :
    phaseSpaceDist R p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    rw [phaseSpaceDist_apply] at h
    have ha : 0 ≤ (Real.sqrt R)⁻¹ * ‖p.1 - q.1‖ := by positivity
    have hb : 0 ≤ Real.sqrt R * ‖p.2 - q.2‖ := by positivity
    have h1 : (Real.sqrt R)⁻¹ * ‖p.1 - q.1‖ = 0 := by linarith
    have h2 : Real.sqrt R * ‖p.2 - q.2‖ = 0 := by linarith
    have hp1 : p.1 = q.1 := by
      rw [mul_eq_zero] at h1
      rcases h1 with hinv | hn
      · exact False.elim ((inv_pos.mpr hsqrt).ne' hinv)
      · exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    have hp2 : p.2 = q.2 := by
      rw [mul_eq_zero] at h2
      rcases h2 with hsq | hn
      · exact False.elim (hsqrt.ne' hsq)
      · exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    exact Prod.ext hp1 hp2
  · rintro rfl
    exact phaseSpaceDist_self R p

/-- Real-power expression for the scale-dependent phase-space distance at positive scale $R$. -/
theorem phaseSpaceDist_eq_rpow {R : ℝ} (hR : 0 < R) (p q : E × F) :
    phaseSpaceDist R p q =
      R ^ (-(1 / 2 : ℝ)) * ‖p.1 - q.1‖ + R ^ (1 / 2 : ℝ) * ‖p.2 - q.2‖ := by
  rw [phaseSpaceDist_apply, Real.sqrt_eq_rpow, Real.rpow_neg hR.le]

/-- Lower bound on the phase-space distance by its scaled spatial component. -/
theorem inv_sqrt_mul_norm_fst_le_phaseSpaceDist (R : ℝ) (p q : E × F) :
    (Real.sqrt R)⁻¹ * ‖p.1 - q.1‖ ≤ phaseSpaceDist R p q := by
  rw [phaseSpaceDist_apply]
  exact le_add_of_nonneg_right (by positivity)

/-- Lower bound on the phase-space distance by its scaled frequency component. -/
theorem sqrt_mul_norm_snd_le_phaseSpaceDist (R : ℝ) (p q : E × F) :
    Real.sqrt R * ‖p.2 - q.2‖ ≤ phaseSpaceDist R p q := by
  rw [phaseSpaceDist_apply]
  exact le_add_of_nonneg_left (by positivity)

/-- Continuity of the phase-space distance in both arguments for any fixed scale parameter. -/
theorem continuous_phaseSpaceDist (R : ℝ) :
    Continuous (fun x : (E × F) × (E × F) ↦ phaseSpaceDist R x.1 x.2) := by
  simp only [phaseSpaceDist_def]
  exact (continuous_const.mul (continuous_fst.fst.sub continuous_snd.fst).norm).add
    (continuous_const.mul (continuous_fst.snd.sub continuous_snd.snd).norm)

end PhaseSpaceMetric

/-! ### Anisotropic phase-space thickenings -/

section PhaseSpaceThickening

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Anisotropic open phase-space thickening of $Y \subseteq E \times F$ with spatial radius $a$
and frequency radius $b$. -/
def phaseSpaceThickening (a b : ℝ) (Y : Set (E × F)) : Set (E × F) :=
  { q | ∃ p ∈ Y, ‖q.1 - p.1‖ < a ∧ ‖q.2 - p.2‖ < b }

/-- Definitional expansion of `phaseSpaceThickening`. -/
theorem phaseSpaceThickening_def :
    (phaseSpaceThickening : ℝ → ℝ → Set (E × F) → Set (E × F)) =
      fun a b Y ↦ { q | ∃ p ∈ Y, ‖q.1 - p.1‖ < a ∧ ‖q.2 - p.2‖ < b } := by rfl

/-- Membership characterization for `phaseSpaceThickening`. -/
theorem mem_phaseSpaceThickening {a b : ℝ} {Y : Set (E × F)} {q : E × F} :
    q ∈ phaseSpaceThickening a b Y ↔ ∃ p ∈ Y, ‖q.1 - p.1‖ < a ∧ ‖q.2 - p.2‖ < b := Iff.rfl

/-- Every anisotropic phase-space thickening is an open set. -/
theorem isOpen_phaseSpaceThickening (a b : ℝ) (Y : Set (E × F)) :
    IsOpen (phaseSpaceThickening a b Y) := by
  have hEq : phaseSpaceThickening a b Y =
      ⋃ p ∈ Y, { q : E × F | ‖q.1 - p.1‖ < a } ∩ { q : E × F | ‖q.2 - p.2‖ < b } := by
    ext q
    simp only [mem_phaseSpaceThickening, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop]
  rw [hEq]
  refine isOpen_biUnion fun p _ ↦ IsOpen.inter ?_ ?_
  · exact isOpen_Iio.preimage (continuous_fst.sub continuous_const).norm
  · exact isOpen_Iio.preimage (continuous_snd.sub continuous_const).norm

/-- Any set is contained in its anisotropic thickening with strictly positive radii. -/
theorem subset_phaseSpaceThickening {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Y : Set (E × F)) :
    Y ⊆ phaseSpaceThickening a b Y := fun p hp ↦
  ⟨p, hp, by simpa using ha, by simpa using hb⟩

/-- Monotonicity of `phaseSpaceThickening` with respect to the underlying set. -/
theorem phaseSpaceThickening_mono {a b : ℝ} {Y Z : Set (E × F)} (hYZ : Y ⊆ Z) :
    phaseSpaceThickening a b Y ⊆ phaseSpaceThickening a b Z := by
  rintro q ⟨p, hp, h1, h2⟩
  exact ⟨p, hYZ hp, h1, h2⟩

/-- Monotonicity of `phaseSpaceThickening` with respect to the spatial and frequency radii. -/
theorem phaseSpaceThickening_mono_bounds {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (Y : Set (E × F)) : phaseSpaceThickening a₁ b₁ Y ⊆ phaseSpaceThickening a₂ b₂ Y := by
  rintro q ⟨p, hp, h1, h2⟩
  exact ⟨p, hp, lt_of_lt_of_le h1 ha, lt_of_lt_of_le h2 hb⟩

/-- Iterated anisotropic thickenings nest by adding the respective radii. -/
theorem phaseSpaceThickening_phaseSpaceThickening (a₁ a₂ b₁ b₂ : ℝ) (Y : Set (E × F)) :
    phaseSpaceThickening a₁ b₁ (phaseSpaceThickening a₂ b₂ Y) ⊆
      phaseSpaceThickening (a₁ + a₂) (b₁ + b₂) Y := by
  rintro r ⟨q, ⟨p, hp, hq1, hq2⟩, hr1, hr2⟩
  refine ⟨p, hp, ?_, ?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub r.1 q.1 p.1).trans_lt (add_lt_add hr1 hq1)
  · exact (norm_sub_le_norm_sub_add_norm_sub r.2 q.2 p.2).trans_lt (add_lt_add hr2 hq2)

/-- The anisotropic thickening of the empty set is empty. -/
@[simp]
theorem phaseSpaceThickening_empty (a b : ℝ) :
    phaseSpaceThickening a b (∅ : Set (E × F)) = ∅ := by
  ext q
  simp [mem_phaseSpaceThickening]

/-- A point outside the $(R^{1/2} m, R^{-1/2} m)$-thickening of $Y$ is at $d_R$-distance at
least $m$ from every point of $Y$. -/
theorem le_phaseSpaceDist_of_notMem_phaseSpaceThickening {R m : ℝ} (hR : 0 < R) (hm : 0 ≤ m)
    {Y : Set (E × F)} {p q : E × F} (hp : p ∈ Y)
    (hq : q ∉ phaseSpaceThickening (Real.sqrt R * m) ((Real.sqrt R)⁻¹ * m) Y) :
    m ≤ phaseSpaceDist R p q := by
  rcases eq_or_lt_of_le hm with rfl | _
  · exact phaseSpaceDist_nonneg R p q
  · rw [mem_phaseSpaceThickening] at hq
    push Not at hq
    have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    by_cases h1 : ‖q.1 - p.1‖ < Real.sqrt R * m
    · have h2 : (Real.sqrt R)⁻¹ * m ≤ ‖q.2 - p.2‖ := hq p hp h1
      have hle : m ≤ Real.sqrt R * ‖p.2 - q.2‖ := by
        rw [norm_sub_rev]
        calc
          m = Real.sqrt R * ((Real.sqrt R)⁻¹ * m) := by
            rw [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul]
          _ ≤ Real.sqrt R * ‖q.2 - p.2‖ := mul_le_mul_of_nonneg_left h2 hsqrt.le
      exact hle.trans (sqrt_mul_norm_snd_le_phaseSpaceDist R p q)
    · have h1' : Real.sqrt R * m ≤ ‖q.1 - p.1‖ := le_of_not_gt h1
      have hle : m ≤ (Real.sqrt R)⁻¹ * ‖p.1 - q.1‖ := by
        rw [norm_sub_rev]
        calc
          m = (Real.sqrt R)⁻¹ * (Real.sqrt R * m) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsqrt.ne', one_mul]
          _ ≤ (Real.sqrt R)⁻¹ * ‖q.1 - p.1‖ :=
            mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hsqrt.le)
      exact hle.trans (inv_sqrt_mul_norm_fst_le_phaseSpaceDist R p q)

end PhaseSpaceThickening

/-! ### Phase-space lattice -/

section PhaseSpaceLattice

/-- Scaled phase-space lattice point at scale $r > 0$ indexed by integer vectors
$k, l \in \mathbb{Z}^d$, given by $(r^{1/2} k, r^{-1/2} l)$. -/
noncomputable def phaseSpaceLatticePoint (d : ℕ) (r : ℝ) (k l : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt r • TauCeti.latticePoint k, (Real.sqrt r)⁻¹ • TauCeti.latticePoint l)

/-- Definitional expansion of `phaseSpaceLatticePoint`. -/
theorem phaseSpaceLatticePoint_def :
    phaseSpaceLatticePoint = fun (d : ℕ) (r : ℝ) (k l : Fin d → ℤ) ↦
      (Real.sqrt r • TauCeti.latticePoint k, (Real.sqrt r)⁻¹ • TauCeti.latticePoint l) := by rfl

/-- First coordinate component of a scaled phase-space lattice point. -/
@[simp]
theorem phaseSpaceLatticePoint_fst (d : ℕ) (r : ℝ) (k l : Fin d → ℤ) :
    (phaseSpaceLatticePoint d r k l).1 = Real.sqrt r • TauCeti.latticePoint k := by rfl

/-- Second coordinate component of a scaled phase-space lattice point. -/
@[simp]
theorem phaseSpaceLatticePoint_snd (d : ℕ) (r : ℝ) (k l : Fin d → ℤ) :
    (phaseSpaceLatticePoint d r k l).2 = (Real.sqrt r)⁻¹ • TauCeti.latticePoint l := by rfl

/-- Injectivity of the scaled phase-space lattice parametrization for positive scale $r$. -/
theorem phaseSpaceLatticePoint_injective (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Function.Injective
      (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ phaseSpaceLatticePoint d r p.1 p.2) := by
  intro p₁ p₂ hp
  have hsqrt : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hfst : TauCeti.latticePoint p₁.1 = TauCeti.latticePoint p₂.1 := by
    have h1 := congrArg Prod.fst hp
    simp only [phaseSpaceLatticePoint_fst] at h1
    calc
      TauCeti.latticePoint p₁.1 = (Real.sqrt r)⁻¹ • (Real.sqrt r • TauCeti.latticePoint p₁.1) :=
        (inv_smul_smul₀ hsqrt _).symm
      _ = (Real.sqrt r)⁻¹ • (Real.sqrt r • TauCeti.latticePoint p₂.1) := by rw [h1]
      _ = TauCeti.latticePoint p₂.1 := inv_smul_smul₀ hsqrt _
  have hsnd : TauCeti.latticePoint p₁.2 = TauCeti.latticePoint p₂.2 := by
    have h2 := congrArg Prod.snd hp
    simp only [phaseSpaceLatticePoint_snd] at h2
    calc
      TauCeti.latticePoint p₁.2 = Real.sqrt r • ((Real.sqrt r)⁻¹ • TauCeti.latticePoint p₁.2) :=
        (smul_inv_smul₀ hsqrt _).symm
      _ = Real.sqrt r • ((Real.sqrt r)⁻¹ • TauCeti.latticePoint p₂.2) := by rw [h2]
      _ = TauCeti.latticePoint p₂.2 := smul_inv_smul₀ hsqrt _
  have hk : p₁.1 = p₂.1 := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hfst
    simpa [TauCeti.latticePoint_apply] using hi
  have hl : p₁.2 = p₂.2 := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hsnd
    simpa [TauCeti.latticePoint_apply] using hi
  exact Prod.ext hk hl

/-- The scaled phase-space lattice in $\mathbb{R}^d \times \mathbb{R}^d$ at scale $r > 0$,
consisting of all points $(r^{1/2} k, r^{-1/2} l)$ for $k, l \in \mathbb{Z}^d$. -/
noncomputable def phaseSpaceLattice (d : ℕ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Set.range (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ phaseSpaceLatticePoint d r p.1 p.2)

/-- Definitional expansion of `phaseSpaceLattice`. -/
theorem phaseSpaceLattice_def :
    phaseSpaceLattice = fun (d : ℕ) (r : ℝ) ↦
      Set.range (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ phaseSpaceLatticePoint d r p.1 p.2) := by rfl

/-- Membership characterization for `phaseSpaceLattice`. -/
theorem mem_phaseSpaceLattice_iff {d : ℕ} {r : ℝ}
    {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    q ∈ phaseSpaceLattice d r ↔ ∃ k l : Fin d → ℤ, phaseSpaceLatticePoint d r k l = q := by
  rw [phaseSpaceLattice_def]
  exact ⟨fun ⟨⟨k, l⟩, h⟩ ↦ ⟨k, l, h⟩, fun ⟨k, l, h⟩ ↦ ⟨⟨k, l⟩, h⟩⟩

/-- The scaled phase-space lattice is countable. -/
theorem countable_phaseSpaceLattice (d : ℕ) (r : ℝ) : (phaseSpaceLattice d r).Countable := by
  rw [phaseSpaceLattice_def]
  exact Set.countable_range _

private theorem exists_latticePoint_norm_sub_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ∃ j : Fin d → ℤ, ‖y - TauCeti.latticePoint j‖ ≤ Real.sqrt d := by
  have hsum := TauCeti.hasSum_latticeBump_sub y
  have hne : ∃ j : Fin d → ℤ, TauCeti.latticeBump d (y - TauCeti.latticePoint j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 :
        HasSum (fun j : Fin d → ℤ ↦ TauCeti.latticeBump d (y - TauCeti.latticePoint j)) 0 := by
      simp [hall]
    exact one_ne_zero (hsum.unique h0)
  rcases hne with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using
    TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero hj

/-- Every point $(x, \xi)$ in phase space lies within $d_r$-distance $2\sqrt{d}$ of some
scaled phase-space lattice point at positive scale $r$. -/
theorem exists_phaseSpaceLatticePoint_dist_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ k l : Fin d → ℤ,
      phaseSpaceDist r (x, ξ) (phaseSpaceLatticePoint d r k l) ≤ 2 * Real.sqrt d := by
  have hsqrt : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  rcases exists_latticePoint_norm_sub_le ((Real.sqrt r)⁻¹ • x) with ⟨k, hk⟩
  rcases exists_latticePoint_norm_sub_le (Real.sqrt r • ξ) with ⟨l, hl⟩
  refine ⟨k, l, ?_⟩
  rw [phaseSpaceDist_apply, phaseSpaceLatticePoint_fst, phaseSpaceLatticePoint_snd]
  have h1 : (Real.sqrt r)⁻¹ * ‖x - Real.sqrt r • TauCeti.latticePoint k‖ ≤ Real.sqrt d := by
    have hsmul : (Real.sqrt r)⁻¹ • (x - Real.sqrt r • TauCeti.latticePoint k) =
        (Real.sqrt r)⁻¹ • x - TauCeti.latticePoint k := by
      rw [smul_sub, inv_smul_smul₀ hsqrt.ne']
    calc
      (Real.sqrt r)⁻¹ * ‖x - Real.sqrt r • TauCeti.latticePoint k‖
        = ‖(Real.sqrt r)⁻¹ • (x - Real.sqrt r • TauCeti.latticePoint k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le)]
      _ = ‖(Real.sqrt r)⁻¹ • x - TauCeti.latticePoint k‖ := by rw [hsmul]
      _ ≤ Real.sqrt d := hk
  have h2 : Real.sqrt r * ‖ξ - (Real.sqrt r)⁻¹ • TauCeti.latticePoint l‖ ≤ Real.sqrt d := by
    have hsmul : Real.sqrt r • (ξ - (Real.sqrt r)⁻¹ • TauCeti.latticePoint l) =
        Real.sqrt r • ξ - TauCeti.latticePoint l := by
      rw [smul_sub, smul_inv_smul₀ hsqrt.ne']
    calc
      Real.sqrt r * ‖ξ - (Real.sqrt r)⁻¹ • TauCeti.latticePoint l‖
        = ‖Real.sqrt r • (ξ - (Real.sqrt r)⁻¹ • TauCeti.latticePoint l)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hsqrt.le]
      _ = ‖Real.sqrt r • ξ - TauCeti.latticePoint l‖ := by rw [hsmul]
      _ ≤ Real.sqrt d := hl
  linarith

/-- Every point $(x, \xi)$ in phase space lies within $d_r$-distance $2\sqrt{d}$ of an element
of the scaled phase-space lattice at positive scale $r$. -/
theorem exists_mem_phaseSpaceLattice_dist_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ q ∈ phaseSpaceLattice d r, phaseSpaceDist r (x, ξ) q ≤ 2 * Real.sqrt d := by
  rcases exists_phaseSpaceLatticePoint_dist_le hr x ξ with ⟨k, l, hkl⟩
  exact ⟨phaseSpaceLatticePoint d r k l, mem_phaseSpaceLattice_iff.mpr ⟨k, l, rfl⟩, hkl⟩

/-- Any bounded subset of phase space intersects the scaled phase-space lattice in a finite set. -/
theorem finite_phaseSpaceLattice_inter_of_isBounded {d : ℕ} {r : ℝ} (hr : 0 < r)
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) : (phaseSpaceLattice d r ∩ S).Finite := by
  rcases hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) with
    ⟨C, hC⟩
  have hsqrt : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  let M₁ : ℤ := ⌈C / Real.sqrt r⌉
  let M₂ : ℤ := ⌈C * Real.sqrt r⌉
  let box₁ : Set (Fin d → ℤ) := Set.univ.pi fun _ ↦ Set.Icc (-M₁) M₁
  let box₂ : Set (Fin d → ℤ) := Set.univ.pi fun _ ↦ Set.Icc (-M₂) M₂
  have hfin₁ : box₁.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc (-M₁) M₁
  have hfin₂ : box₂.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc (-M₂) M₂
  have hfin : (box₁ ×ˢ box₂).Finite := hfin₁.prod hfin₂
  refine (hfin.image fun p ↦ phaseSpaceLatticePoint d r p.1 p.2).subset ?_
  rintro q ⟨hq_lat, hq_S⟩
  rw [mem_phaseSpaceLattice_iff] at hq_lat
  rcases hq_lat with ⟨k, l, rfl⟩
  have hball : ‖phaseSpaceLatticePoint d r k l‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC hq_S
  have hk_norm : ‖TauCeti.latticePoint k‖ ≤ C / Real.sqrt r := by
    have hfst : ‖Real.sqrt r • TauCeti.latticePoint k‖ ≤ C :=
      (le_max_left _ _).trans hball
    rw [norm_smul, Real.norm_of_nonneg hsqrt.le] at hfst
    exact (le_div_iff₀' hsqrt).mpr hfst
  have hl_norm : ‖TauCeti.latticePoint l‖ ≤ C * Real.sqrt r := by
    have hsnd : ‖(Real.sqrt r)⁻¹ • TauCeti.latticePoint l‖ ≤ C :=
      (le_max_right _ _).trans hball
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le)] at hsnd
    rw [inv_mul_le_iff₀ hsqrt] at hsnd
    simpa [mul_comm] using hsnd
  refine ⟨(k, l), ⟨?_, ?_⟩, rfl⟩
  · intro i _
    have hi : |(k i : ℝ)| ≤ C / Real.sqrt r := by
      have hcoord : ‖TauCeti.latticePoint k i‖ ≤ ‖TauCeti.latticePoint k‖ :=
        PiLp.norm_apply_le _ i
      rw [TauCeti.latticePoint_apply, Real.norm_eq_abs] at hcoord
      exact hcoord.trans hk_norm
    rw [abs_le] at hi
    exact ⟨neg_le.mp (Int.le_ceil_iff.mpr (by push_cast; linarith [hi.1])),
      Int.le_ceil_iff.mpr (by linarith [hi.2])⟩
  · intro i _
    have hi : |(l i : ℝ)| ≤ C * Real.sqrt r := by
      have hcoord : ‖TauCeti.latticePoint l i‖ ≤ ‖TauCeti.latticePoint l‖ :=
        PiLp.norm_apply_le _ i
      rw [TauCeti.latticePoint_apply, Real.norm_eq_abs] at hcoord
      exact hcoord.trans hl_norm
    rw [abs_le] at hi
    exact ⟨neg_le.mp (Int.le_ceil_iff.mpr (by push_cast; linarith [hi.1])),
      Int.le_ceil_iff.mpr (by linarith [hi.2])⟩

end PhaseSpaceLattice

/-! ### Rapid decay predicate -/

section RapidDecay

/-- Rapid polynomial decay predicate at infinity for functions $F \colon \mathbb{R} \to \beta$
into a normed additive commutative group: for every $N \in \mathbb{N}$ there exists $C \ge 1$
such that $\|F(R)\| \le C (1 + R)^{-N}$ for all $R \ge 1$. -/
def IsRapDec {β : Type*} [NormedAddCommGroup β] (F : ℝ → β) : Prop :=
  ∀ N : ℕ, ∃ C ≥ (1 : ℝ), ∀ R ≥ (1 : ℝ), ‖F R‖ ≤ C * ((1 + R) ^ N)⁻¹

/-- Definitional expansion of `IsRapDec`. -/
theorem isRapDec_def {β : Type*} [NormedAddCommGroup β] :
    (IsRapDec : (ℝ → β) → Prop) = fun F ↦
      ∀ N : ℕ, ∃ C ≥ (1 : ℝ), ∀ R ≥ (1 : ℝ), ‖F R‖ ≤ C * ((1 + R) ^ N)⁻¹ := by rfl

/-- Characterization of rapid decay in terms of explicit inverse-polynomial bounds. -/
theorem isRapDec_iff {β : Type*} [NormedAddCommGroup β] (F : ℝ → β) :
    IsRapDec F ↔ ∀ N : ℕ, ∃ C ≥ (1 : ℝ), ∀ R ≥ (1 : ℝ), ‖F R‖ ≤ C * ((1 + R) ^ N)⁻¹ := Iff.rfl

/-- The zero function decays rapidly. -/
theorem isRapDec_zero {β : Type*} [NormedAddCommGroup β] : IsRapDec (0 : ℝ → β) := by
  rw [isRapDec_iff]
  intro N
  refine ⟨1, le_rfl, fun R hR ↦ ?_⟩
  simp only [Pi.zero_apply, norm_zero]
  positivity

/-- Rapid decay is closed under pointwise addition. -/
theorem isRapDec_add {β : Type*} [NormedAddCommGroup β] {F G : ℝ → β}
    (hF : IsRapDec F) (hG : IsRapDec G) : IsRapDec (fun R ↦ F R + G R) := by
  rw [isRapDec_iff] at hF hG ⊢
  intro N
  rcases hF N with ⟨C₁, hC₁, hF₁⟩
  rcases hG N with ⟨C₂, hC₂, hG₁⟩
  refine ⟨C₁ + C₂, by linarith, fun R hR ↦ ?_⟩
  calc
    ‖F R + G R‖ ≤ ‖F R‖ + ‖G R‖ := norm_add_le _ _
    _ ≤ C₁ * ((1 + R) ^ N)⁻¹ + C₂ * ((1 + R) ^ N)⁻¹ := add_le_add (hF₁ R hR) (hG₁ R hR)
    _ = (C₁ + C₂) * ((1 + R) ^ N)⁻¹ := by ring

/-- Rapid decay is closed under scalar multiplication by a fixed scalar. -/
theorem isRapDec_smul {𝕜 β : Type*} [NormedRing 𝕜] [NormedAddCommGroup β] [Module 𝕜 β]
    [IsBoundedSMul 𝕜 β] (c : 𝕜) {F : ℝ → β} (hF : IsRapDec F) :
    IsRapDec (fun R ↦ c • F R) := by
  rw [isRapDec_iff] at hF ⊢
  intro N
  rcases hF N with ⟨C, hC, hFC⟩
  refine ⟨max 1 (‖c‖ * C), le_max_left _ _, fun R hR ↦ ?_⟩
  calc
    ‖c • F R‖ ≤ ‖c‖ * ‖F R‖ := norm_smul_le c (F R)
    _ ≤ ‖c‖ * (C * ((1 + R) ^ N)⁻¹) := mul_le_mul_of_nonneg_left (hFC R hR) (norm_nonneg c)
    _ = (‖c‖ * C) * ((1 + R) ^ N)⁻¹ := by ring
    _ ≤ max 1 (‖c‖ * C) * ((1 + R) ^ N)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Rapid decay is closed under pointwise multiplication in a normed ring. -/
theorem isRapDec_mul {𝕜 : Type*} [NormedRing 𝕜] {f g : ℝ → 𝕜}
    (hf : IsRapDec f) (hg : IsRapDec g) : IsRapDec (fun R ↦ f R * g R) := by
  rw [isRapDec_iff] at hf hg ⊢
  intro N
  rcases hf N with ⟨C₁, hC₁, hf₁⟩
  rcases hg 0 with ⟨C₂, hC₂, hg₀⟩
  refine ⟨C₁ * C₂, by nlinarith, fun R hR ↦ ?_⟩
  have hgR : ‖g R‖ ≤ C₂ := by simpa using hg₀ R hR
  calc
    ‖f R * g R‖ ≤ ‖f R‖ * ‖g R‖ := norm_mul_le _ _
    _ ≤ (C₁ * ((1 + R) ^ N)⁻¹) * C₂ :=
      mul_le_mul (hf₁ R hR) hgR (norm_nonneg _) (by positivity)
    _ = (C₁ * C₂) * ((1 + R) ^ N)⁻¹ := by ring

/-- Dominance principle for rapid decay: if $\|F(R)\| \le \|G(R)\|$ for all $R \ge 1$ and $G$
decays rapidly, then $F$ decays rapidly. -/
theorem isRapDec_of_le {β γ : Type*} [NormedAddCommGroup β] [NormedAddCommGroup γ]
    {F : ℝ → β} {G : ℝ → γ} (hG : IsRapDec G) (hFG : ∀ R ≥ (1 : ℝ), ‖F R‖ ≤ ‖G R‖) :
    IsRapDec F := by
  rw [isRapDec_iff] at hG ⊢
  intro N
  rcases hG N with ⟨C, hC, hGC⟩
  exact ⟨C, hC, fun R hR ↦ (hFG R hR).trans (hGC R hR)⟩

/-- Rescaling $R \mapsto F(a R)$ with $a \ge 1$ preserves rapid decay. -/
theorem isRapDec_comp_mul_pos {β : Type*} [NormedAddCommGroup β] {F : ℝ → β}
    (hF : IsRapDec F) {a : ℝ} (ha : 1 ≤ a) : IsRapDec (fun R ↦ F (a * R)) := by
  rw [isRapDec_iff] at hF ⊢
  intro N
  rcases hF N with ⟨C, hC, hFC⟩
  refine ⟨C, hC, fun R hR ↦ ?_⟩
  have haR : 1 ≤ a * R := by nlinarith
  have h1 : 1 + R ≤ 1 + a * R := by nlinarith
  have hpow : (1 + R) ^ N ≤ (1 + a * R) ^ N := by gcongr
  have hinv : ((1 + a * R) ^ N)⁻¹ ≤ ((1 + R) ^ N)⁻¹ :=
    inv_anti₀ (by positivity) hpow
  exact (hFC (a * R) haR).trans (mul_le_mul_of_nonneg_left hinv (by positivity))

/-- Negative exponentials $R \mapsto e^{-c R}$ with $c > 0$ decay rapidly. -/
theorem isRapDec_exp_neg {c : ℝ} (hc : 0 < c) : IsRapDec (fun R ↦ Real.exp (-c * R)) := by
  rw [isRapDec_iff]
  intro N
  let B : ℝ := (2 ^ N * (Nat.factorial N : ℝ)) / c ^ N
  refine ⟨max 1 B, le_max_left _ _, fun R hR ↦ ?_⟩
  have hpow_exp : (c * R) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (c * R) :=
    Real.pow_div_factorial_le_exp (c * R) (by positivity) N
  have h1R : 1 + R ≤ 2 * R := by linarith
  have h1R_pow : (1 + R) ^ N ≤ (2 * R) ^ N := by gcongr
  have hbound : (1 + R) ^ N * Real.exp (-c * R) ≤ B := by
    have hfac : (0 : ℝ) < (Nat.factorial N : ℝ) := by positivity
    have hcN : (0 : ℝ) < c ^ N := pow_pos hc N
    have hexp_pos : 0 < Real.exp (c * R) := Real.exp_pos _
    have hmul : (1 + R) ^ N ≤ B * Real.exp (c * R) := by
      calc
        (1 + R) ^ N ≤ (2 * R) ^ N := h1R_pow
        _ = (2 ^ N * (Nat.factorial N : ℝ) / c ^ N) * ((c * R) ^ N / (Nat.factorial N : ℝ)) := by
          field_simp [hcN.ne', hfac.ne']
          ring
        _ = B * ((c * R) ^ N / (Nat.factorial N : ℝ)) := rfl
        _ ≤ B * Real.exp (c * R) := mul_le_mul_of_nonneg_left hpow_exp (by positivity)
    rw [show (-c * R) = -(c * R) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ hexp_pos).mpr hmul
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    Real.exp (-c * R) = ((1 + R) ^ N * Real.exp (-c * R)) * ((1 + R) ^ N)⁻¹ := by
      have hpos : (0 : ℝ) < (1 + R) ^ N := by positivity
      field_simp [hpos.ne']
    _ ≤ B * ((1 + R) ^ N)⁻¹ := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ ≤ max 1 B * ((1 + R) ^ N)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end RapidDecay

end Microlocal
