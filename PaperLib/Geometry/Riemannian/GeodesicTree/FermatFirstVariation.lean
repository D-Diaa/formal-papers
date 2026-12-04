module

public import PaperLib.Geometry.Euclidean.FermatTorricelli
public import PaperLib.Geometry.Riemannian.GeodesicTree.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# First Variation and Cosine Comparison Concavity for Space-Form Distance

First-variation calculus of geodesic distance and the Fermat--Torricelli sum objective along
unit-speed geodesic rays, the first-variation converse for local and global minimizers, and strict
concavity of the spherical and hyperbolic cosine comparison defects with supporting linear lower
bounds along geodesic rays (both global for $c \le 0$ / small spherical radius and localized to
open convex spherical balls of radius $<\pi/(2\sqrt{c})$).

## Main declarations

* `PaperLib.SpaceForm.fermatObj`, `PaperLib.SpaceForm.fermatObj_def`,
  `PaperLib.SpaceForm.fermatObj_nonneg`, `PaperLib.SpaceForm.continuous_fermatObj`,
  `PaperLib.SpaceForm.IsFermatPoint`, `PaperLib.SpaceForm.isFermatPoint_iff`,
  `PaperLib.SpaceForm.IsUniqueFermatPoint`, `PaperLib.SpaceForm.isUniqueFermatPoint_iff`,
  `PaperLib.SpaceForm.IsUniqueFermatPoint.isFermatPoint`,
  `PaperLib.SpaceForm.IsUniqueFermatPoint.eq`, `PaperLib.SpaceForm.IsBalancedAt`,
  `PaperLib.SpaceForm.isBalancedAt_iff`, `PaperLib.SpaceForm.IsFermatStationary`,
  `PaperLib.SpaceForm.isFermatStationary_iff`, `PaperLib.SpaceForm.isFermatStationary_iff_sum`,
  `PaperLib.SpaceForm.IsBalancedAt.isFermatStationary`: Fermat objective, global and unique Fermat
  points, balanced configurations, and first-variation stationarity.
* `PaperLib.SpaceForm.hasDerivAt_dist_geodesicRay`,
  `PaperLib.SpaceForm.hasDerivWithinAt_dist_geodesicRay_self`,
  `PaperLib.SpaceForm.hasDerivWithinAt_fermatObj_geodesicRay`,
  `PaperLib.SpaceForm.isFermatStationary_of_isLocalMin`,
  `PaperLib.SpaceForm.isFermatStationary_of_isFermatPoint`,
  `PaperLib.SpaceForm.isBalancedAt_of_isLocalMin`,
  `PaperLib.SpaceForm.isBalancedAt_of_isFermatPoint`: first variation of distance sums along
  geodesic rays and the first-variation converse.
* `PaperLib.SpaceForm.spherical_cosine_defect_pos`,
  `PaperLib.SpaceForm.spherical_cosine_defect_nonneg`,
  `PaperLib.SpaceForm.hyperbolic_cosh_defect_pos`,
  `PaperLib.SpaceForm.hyperbolic_cosh_defect_nonneg`,
  `PaperLib.SpaceForm.dist_geodesicRay_ge_sub_inner`,
  `PaperLib.SpaceForm.dist_geodesicRay_gt_sub_inner`,
  `PaperLib.SpaceForm.dist_geodesicRay_ge_sub_inner_of_sphere_ball`,
  `PaperLib.SpaceForm.dist_geodesicRay_gt_sub_inner_of_sphere_ball`: concavity of spherical and
  hyperbolic cosine comparison defects and supporting linear lower bounds on geodesic distance.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function Metric Set SpaceForm
open scoped RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Fermat Objective, Balancing, and First-Variation Stationarity -/

section Defs

variable {ι : Type*} [Fintype ι] {n : ℕ} {c : ℝ}

/-- The Fermat--Torricelli objective `∑ i, dist x (V i)` associated with a finite family of points
`V : ι → Space n c`. Transparent specialization of
`PaperLib.EuclideanGeometry.fermatObjective`. -/
abbrev fermatObj (V : ι → Space n c) (x : Space n c) : ℝ :=
  PaperLib.EuclideanGeometry.fermatObjective V x

/-- Definitional unfolding of `PaperLib.SpaceForm.fermatObj`. -/
theorem fermatObj_def (V : ι → Space n c) (x : Space n c) :
    fermatObj V x = ∑ i, dist x (V i) :=
  PaperLib.EuclideanGeometry.fermatObjective_def V x

@[simp] theorem fermatObj_const (p x : Space n c) :
    fermatObj (fun _ : ι ↦ p) x = Fintype.card ι * dist x p := by
  simp [fermatObj_def]

@[simp, grind =] theorem fermatObj_empty [IsEmpty ι] (V : ι → Space n c) (x : Space n c) :
    fermatObj V x = 0 := by
  simp [fermatObj_def]

/-- `PaperLib.SpaceForm.fermatObj` is everywhere nonnegative. -/
theorem fermatObj_nonneg (V : ι → Space n c) (x : Space n c) : 0 ≤ fermatObj V x :=
  PaperLib.EuclideanGeometry.fermatObjective_nonneg V x

/-- Continuity of `PaperLib.SpaceForm.fermatObj V`. -/
theorem continuous_fermatObj (V : ι → Space n c) : Continuous (fermatObj V) :=
  PaperLib.EuclideanGeometry.continuous_fermatObjective V

/-- `o : Space n c` is a global Fermat point of `V` if `fermatObj V o ≤ fermatObj V x` for all
`x : Space n c`. Transparent specialization of `PaperLib.EuclideanGeometry.IsFermatPoint`. -/
abbrev IsFermatPoint (V : ι → Space n c) (o : Space n c) : Prop :=
  PaperLib.EuclideanGeometry.IsFermatPoint V o

@[grind =] theorem isFermatPoint_iff {V : ι → Space n c} {o : Space n c} :
    IsFermatPoint V o ↔ ∀ x : Space n c, fermatObj V o ≤ fermatObj V x :=
  PaperLib.EuclideanGeometry.isFermatPoint_iff V o

/-- Every global Fermat point is a local minimizer of `fermatObj V`. -/
theorem IsFermatPoint.isLocalMin {V : ι → Space n c} {o : Space n c} (h : IsFermatPoint V o) :
    IsLocalMin (fermatObj V) o :=
  Filter.Eventually.of_forall (isFermatPoint_iff.mp h)

/-- `o : Space n c` is the unique global Fermat point of `V` if `fermatObj V o < fermatObj V x`
for every `x ≠ o`. -/
def IsUniqueFermatPoint (V : ι → Space n c) (o : Space n c) : Prop :=
  ∀ x : Space n c, x ≠ o → fermatObj V o < fermatObj V x

@[grind =] theorem isUniqueFermatPoint_iff {V : ι → Space n c} {o : Space n c} :
    IsUniqueFermatPoint V o ↔ ∀ x : Space n c, x ≠ o → fermatObj V o < fermatObj V x := by rfl

/-- A unique global Fermat point is in particular a global Fermat point. -/
theorem IsUniqueFermatPoint.isFermatPoint {V : ι → Space n c} {o : Space n c}
    (h : IsUniqueFermatPoint V o) : IsFermatPoint V o :=
  isFermatPoint_iff.mpr fun x ↦ by
    by_cases hxo : x = o
    · subst hxo; exact le_rfl
    · exact (h x hxo).le

/-- Any global Fermat point coincides with a unique global Fermat point. -/
theorem IsUniqueFermatPoint.eq {V : ι → Space n c} {o₁ o₂ : Space n c}
    (h₁ : IsUniqueFermatPoint V o₁) (h₂ : IsFermatPoint V o₂) : o₂ = o₁ := by
  by_contra hne
  exact (h₁ o₂ hne).not_ge (isFermatPoint_iff.mp h₂ o₁)

/-- `o : Space n c` is balanced for `V` if every `V i` is regular relative to `o` (`V i ≠ o`, and
`dist o (V i) < π / √c` when `0 < c`) and the unit directions `Space.unitDir o (V i)` sum to `0`
in `Space.TangentAt o`. -/
def IsBalancedAt (V : ι → Space n c) (o : Space n c) : Prop :=
  (∀ i, V i ≠ o) ∧ (0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c) ∧
    ∑ i, Space.unitDir o (V i) = 0

@[grind =] theorem isBalancedAt_iff {V : ι → Space n c} {o : Space n c} :
    IsBalancedAt V o ↔ (∀ i, V i ≠ o) ∧
      (0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c) ∧
      ∑ i, Space.unitDir o (V i) = 0 := by rfl

/-- `o : Space n c` satisfies the first-variation stationarity condition for `V` if no `V i` is at
the spherical cut locus (`0 < c → dist o (V i) < π / √c`) and the norm of the sum of active unit
directions `{i | V i ≠ o}` is at most the multiplicity `#{i | V i = o}`. -/
def IsFermatStationary (V : ι → Space n c) (o : Space n c) : Prop :=
  have _ : DecidableEq (Space n c) := Classical.decEq _
  (0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c) ∧
    ‖∑ i with V i ≠ o, Space.unitDir o (V i)‖ ≤ (Finset.univ.filter fun i ↦ V i = o).card

@[grind =] theorem isFermatStationary_iff {V : ι → Space n c} {o : Space n c}
    [DecidablePred fun i ↦ V i ≠ o] [DecidablePred fun i ↦ V i = o] :
    IsFermatStationary V o ↔ (0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c) ∧
      ‖∑ i with V i ≠ o, Space.unitDir o (V i)‖ ≤
        (Finset.univ.filter fun i ↦ V i = o).card := by
  dsimp only [IsFermatStationary]
  refine and_congr_right' ?_
  rw [Finset.filter_congr_decidable Finset.univ (fun i ↦ V i ≠ o) _,
    Finset.filter_congr_decidable Finset.univ (fun i ↦ V i = o) _]

/-- Equivalent unfiltered form of `IsFermatStationary`, using `Space.unitDir o o = 0`. -/
theorem isFermatStationary_iff_sum {V : ι → Space n c} {o : Space n c}
    [DecidablePred fun i ↦ V i = o] :
    IsFermatStationary V o ↔ (0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c) ∧
      ‖∑ i, Space.unitDir o (V i)‖ ≤ (Finset.univ.filter fun i ↦ V i = o).card := by
  classical
  rw [isFermatStationary_iff]
  have hsum : (∑ i with V i ≠ o, Space.unitDir o (V i)) = ∑ i, Space.unitDir o (V i) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    rw [Finset.mem_filter] at hi; push Not at hi
    rw [hi (Finset.mem_univ i), Space.unitDir_self]
  rw [hsum]

/-- Every balanced point satisfies the first-variation stationarity condition. -/
theorem IsBalancedAt.isFermatStationary {V : ι → Space n c} {o : Space n c}
    (h : IsBalancedAt V o) : IsFermatStationary V o := by
  classical
  rw [isFermatStationary_iff_sum]
  exact ⟨h.2.1, by rw [h.2.2, norm_zero]; exact Nat.cast_nonneg _⟩

end Defs

/-! ### 2. First Variation Along Geodesic Rays and First-Variation Converse -/

section FirstVariation

variable {n : ℕ} {c : ℝ}

/-- First variation of distance along a unit-speed geodesic ray: for `A ≠ o` (with
`dist o A < π / √c` when `0 < c`), the derivative of `r ↦ dist (Space.geodesicRay o v r) A` at
`r = 0` equals `-⟪Space.unitDir o A, v.1⟫`. -/
theorem hasDerivAt_dist_geodesicRay {o A : Space n c}
    (v : Metric.sphere (0 : Space.TangentAt o) 1) (hA : A ≠ o)
    (hAc : 0 < c → dist o A < Real.pi / Real.sqrt c) :
    HasDerivAt (fun r ↦ dist (Space.geodesicRay o v r) A) (-⟪Space.unitDir o A, v.1⟫) 0 := by
  set t := dist o A
  have ht : 0 < t := dist_pos.mpr hA.symm
  let u : Metric.sphere (0 : Space.TangentAt o) 1 :=
    ⟨Space.unitDir o A, mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hA hAc)⟩
  have hAu : Space.geodesicRay o u t = A := Space.geodesicRay_unitDir_dist hA hAc
  set s := ⟪Space.unitDir o A, v.1⟫
  have hs_cos : Real.cos (InnerProductGeometry.angle (v : Space.TangentAt o) u.1) = s := by
    rw [InnerProductGeometry.angle_comm,
      ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hsc := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    set θ := Real.sqrt (-c) * t
    have hθ : 0 < θ := mul_pos hsc ht
    have hsh : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
    set C : ℝ → ℝ := fun r ↦
      Real.cosh θ * Real.cosh (Real.sqrt (-c) * r) -
        Real.sinh θ * Real.sinh (Real.sqrt (-c) * r) * s
    have hC0 : C 0 = Real.cosh θ := by simp [C]
    have hC0_gt : 1 < C 0 := hC0 ▸ Real.one_lt_cosh.mpr hθ.ne'
    have hC_deriv : HasDerivAt C (-Real.sqrt (-c) * Real.sinh θ * s) 0 := by
      have hd1 : HasDerivAt (fun r ↦ Real.cosh (Real.sqrt (-c) * r)) 0 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt (-c))).cosh)
      have hd2 : HasDerivAt (fun r ↦ Real.sinh (Real.sqrt (-c) * r)) (Real.sqrt (-c)) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt (-c))).sinh)
      exact ((hd1.const_mul (Real.cosh θ)).sub
        ((hd2.const_mul (Real.sinh θ)).mul_const s)).congr_deriv (by ring)
    have hEq : ∀ r, C r = Real.cosh (Real.sqrt (-c) * dist (Space.geodesicRay o v r) A) :=
      fun r ↦ by
        rw [← hAu, Space.cosh_sqrt_neg_mul_dist_geodesicRay hc o v u r t, hs_cos]
        dsimp only [C, θ]; ring
    have hev : (fun r ↦ dist (Space.geodesicRay o v r) A) =ᶠ[𝓝 0]
        fun r ↦ Real.arcosh (C r) / Real.sqrt (-c) := by
      refine Filter.Eventually.of_forall fun r ↦ ?_; dsimp only
      rw [hEq r, Real.arcosh_cosh (mul_nonneg hsc.le dist_nonneg), mul_div_cancel_left₀ _ hsc.ne']
    have harc := ((Real.hasDerivAt_arcosh hC0_gt).comp 0 hC_deriv).div_const (Real.sqrt (-c))
    refine (harc.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hC0, show Real.cosh θ ^ 2 - 1 = Real.sinh θ ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq θ],
      Real.sqrt_sq hsh.le]
    field_simp [hsc.ne', hsh.ne']
  · set q : ℝ → ℝ := fun r ↦ r ^ 2 + t ^ 2 - 2 * r * t * s
    have hq0 : q 0 = t ^ 2 := by simp [q]
    have hq_deriv : HasDerivAt q (-2 * t * s) 0 := by
      have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ))
      have hd2 : HasDerivAt (fun r : ℝ ↦ 2 * r * t * s) (2 * t * s) 0 := by
        simpa [mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (t * s)
      exact ((hd1.add_const (t ^ 2)).sub hd2).congr_deriv (by ring)
    have hEq : (fun r ↦ dist (Space.geodesicRay o v r) A) = fun r ↦ Real.sqrt (q r) := by
      ext r; rw [← hAu, Space.dist_geodesicRay_eq_of_zero rfl o v u r t, hs_cos]
    rw [hEq]
    refine (hq_deriv.sqrt (hq0 ▸ sq_pos_of_pos ht).ne').congr_deriv ?_
    rw [hq0, Real.sqrt_sq ht.le]; field_simp [ht.ne']
  · have hsc := Real.sqrt_pos.mpr hc
    set θ := Real.sqrt c * t
    have hθ0 : 0 < θ := mul_pos hsc ht
    have hθpi : θ < Real.pi := (lt_div_iff₀' hsc).mp (hAc hc)
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    set C : ℝ → ℝ := fun r ↦
      Real.cos θ * Real.cos (Real.sqrt c * r) +
        Real.sin θ * Real.sin (Real.sqrt c * r) * s
    have hC0 : C 0 = Real.cos θ := by simp [C]
    have hC0_gt : -1 < C 0 := hC0 ▸ Real.cos_pi ▸
      Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθpi
    have hC0_lt : C 0 < 1 := hC0 ▸ Real.cos_zero ▸
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
    have hC_deriv : HasDerivAt C (Real.sqrt c * Real.sin θ * s) 0 := by
      have hd1 : HasDerivAt (fun r ↦ Real.cos (Real.sqrt c * r)) 0 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt c)).cos)
      have hd2 : HasDerivAt (fun r ↦ Real.sin (Real.sqrt c * r)) (Real.sqrt c) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt c)).sin)
      exact ((hd1.const_mul (Real.cos θ)).add
        ((hd2.const_mul (Real.sin θ)).mul_const s)).congr_deriv (by ring)
    have hEq : ∀ r, C r = Real.cos (Real.sqrt c * dist (Space.geodesicRay o v r) A) := fun r ↦ by
      rw [← hAu, Space.cos_sqrt_mul_dist_geodesicRay hc o v u r t, hs_cos]
      dsimp only [C, θ]; ring
    have hev : (fun r ↦ dist (Space.geodesicRay o v r) A) =ᶠ[𝓝 0]
        fun r ↦ Real.arccos (C r) / Real.sqrt c := by
      refine Filter.Eventually.of_forall fun r ↦ ?_; dsimp only
      have hle : Real.sqrt c * dist (Space.geodesicRay o v r) A ≤ Real.pi := by
        rw [← (Space.sphereEquiv hc).dist_eq]
        exact (mul_le_mul_of_nonneg_left (SphereSpace.dist_le_pi_div_sqrt hc _ _) hsc.le).trans_eq
          (mul_div_cancel₀ _ hsc.ne')
      rw [hEq r, Real.arccos_cos (mul_nonneg hsc.le dist_nonneg) hle,
        mul_div_cancel_left₀ _ hsc.ne']
    have harc := ((Real.hasDerivAt_arccos hC0_gt.ne' hC0_lt.ne).comp 0 hC_deriv).div_const
      (Real.sqrt c)
    refine (harc.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hC0, show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq hsin.le]
    field_simp [hsc.ne', hsin.ne']

/-- Right-hand derivative of `r ↦ dist (Space.geodesicRay o v r) o` at `r = 0+` equals `1`. -/
theorem hasDerivWithinAt_dist_geodesicRay_self (o : Space n c)
    (v : Metric.sphere (0 : Space.TangentAt o) 1) :
    HasDerivWithinAt (fun r ↦ dist (Space.geodesicRay o v r) o) 1 (Ici 0) 0 := by
  have hev : (fun r ↦ dist (Space.geodesicRay o v r) o) =ᶠ[𝓝[Ici 0] 0] id := by
    by_cases hc : 0 < c
    · have hpos : 0 < Real.pi / Real.sqrt c := div_pos Real.pi_pos (Real.sqrt_pos.mpr hc)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with r hr0 hrpi
      rw [dist_comm, Space.dist_geodesicRay_self o v hr0 (fun _ ↦ le_of_lt hrpi)]; rfl
    · filter_upwards [self_mem_nhdsWithin] with r hr0
      rw [dist_comm, Space.dist_geodesicRay_self o v hr0 (fun h ↦ absurd h hc)]; rfl
  exact (hasDerivWithinAt_id 0 (Ici 0)).congr_of_eventuallyEq hev
    (by rw [Space.geodesicRay_zero, dist_self]; rfl)

/-- Right-hand directional derivative of `fermatObj V` at `o` along `Space.geodesicRay o v`
(`0+`): equals `#{i | V i = o} - ⟪∑ i with V i ≠ o, Space.unitDir o (V i), v.1⟫`. -/
theorem hasDerivWithinAt_fermatObj_geodesicRay {ι : Type*} [Fintype ι]
    (V : ι → Space n c) (o : Space n c) (v : Metric.sphere (0 : Space.TangentAt o) 1)
    (hc : 0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c)
    [DecidablePred fun i ↦ V i ≠ o] [DecidablePred fun i ↦ V i = o] :
    HasDerivWithinAt (fun r ↦ fermatObj V (Space.geodesicRay o v r))
      ((Finset.univ.filter fun i ↦ V i = o).card -
        ⟪∑ i with V i ≠ o, Space.unitDir o (V i), v.1⟫) (Ici 0) 0 := by
  have hterm : ∀ i : ι, HasDerivWithinAt (fun r ↦ dist (Space.geodesicRay o v r) (V i))
      (if V i = o then (1 : ℝ) else -⟪Space.unitDir o (V i), v.1⟫) (Ici 0) 0 := fun i ↦ by
    by_cases hio : V i = o
    · rw [ite_eq_left hio, hio]; exact hasDerivWithinAt_dist_geodesicRay_self o v
    · rw [ite_eq_right hio]
      exact (hasDerivAt_dist_geodesicRay v hio (fun h ↦ hc h i)).hasDerivWithinAt
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  have hfn : (fun r ↦ ∑ i, dist (Space.geodesicRay o v r) (V i)) =
      fun r ↦ fermatObj V (Space.geodesicRay o v r) :=
    funext fun r ↦ (fermatObj_def _ _).symm
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_neg_distrib,
    sum_inner, sub_eq_add_neg]
  congr 3; ext i; simp

private lemma geodesicRay_neg (o : Space n c) (v : Metric.sphere (0 : Space.TangentAt o) 1)
    (r : ℝ) : Space.geodesicRay o v (-r) = Space.geodesicRay o
      ⟨-v.1, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_of_mem_sphere v]⟩ r := by
  cases o with
  | sphere hcs p =>
      apply (Space.sphereEquiv hcs).injective; apply SphereSpace.ext; apply Subtype.ext
      simp [Space.coe_val_geodesicRay_sphere, mul_neg, smul_neg]
  | euclidean hce p =>
      apply (Space.euclideanEquiv hce).injective
      simp [Space.euclideanEquiv_geodesicRay, smul_neg, neg_smul]
  | hyperbolic hch p =>
      apply (Space.hyperbolicEquiv hch).injective; apply HyperbolicSpace.ext
      apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
        Space.coe_toHyperboloid_geodesicRay_hyperbolic,
        Space.coe_toHyperboloid_geodesicRay_hyperbolic]
      simp [mul_neg, smul_neg]

private lemma continuousAt_geodesicRay_zero (o : Space n c)
    (v : Metric.sphere (0 : Space.TangentAt o) 1) : ContinuousAt (Space.geodesicRay o v) 0 := by
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  by_cases hc : 0 < c
  · have hpi : 0 < Real.pi / Real.sqrt c := div_pos Real.pi_pos (Real.sqrt_pos.mpr hc)
    refine ⟨min ε (Real.pi / Real.sqrt c), lt_min hε hpi, fun r hr ↦ ?_⟩
    rw [Real.dist_0_eq_abs] at hr; rw [Space.geodesicRay_zero, dist_comm]
    rcases le_or_gt 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0] at hr
      rw [Space.dist_geodesicRay_self o v hr0 (fun _ ↦ (hr.trans_le (min_le_right _ _)).le)]
      exact hr.trans_le (min_le_left _ _)
    · rw [abs_of_neg hr0] at hr
      rw [show r = -(-r) by ring, geodesicRay_neg, Space.dist_geodesicRay_self o _
        (neg_nonneg.mpr hr0.le) (fun _ ↦ (hr.trans_le (min_le_right _ _)).le)]
      exact hr.trans_le (min_le_left _ _)
  · refine ⟨ε, hε, fun r hr ↦ ?_⟩
    rw [Real.dist_0_eq_abs] at hr; rw [Space.geodesicRay_zero, dist_comm]
    rcases le_or_gt 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0] at hr
      rwa [Space.dist_geodesicRay_self o v hr0 (fun h ↦ absurd h hc)]
    · rw [abs_of_neg hr0] at hr
      rwa [show r = -(-r) by ring, geodesicRay_neg,
        Space.dist_geodesicRay_self o _ (neg_nonneg.mpr hr0.le) (fun h ↦ absurd h hc)]

/-- **First-variation converse (local minimizers)**: if `o` is a local minimizer of `fermatObj V`
with `dist o (V i) < π / √c` whenever `0 < c`, then `IsFermatStationary V o`. -/
theorem isFermatStationary_of_isLocalMin {ι : Type*} [Fintype ι] {V : ι → Space n c}
    {o : Space n c} (hmin : IsLocalMin (fermatObj V) o)
    (hc : 0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c) :
    IsFermatStationary V o := by
  classical
  rw [isFermatStationary_iff]
  refine ⟨hc, ?_⟩
  set W := ∑ i with V i ≠ o, Space.unitDir o (V i)
  set m : ℝ := ((Finset.univ.filter fun i ↦ V i = o).card : ℝ)
  by_cases hW : W = 0
  · rw [hW, norm_zero]; exact Nat.cast_nonneg _
  · have hWn : 0 < ‖W‖ := norm_pos_iff.mpr hW
    let v : Metric.sphere (0 : Space.TangentAt o) 1 := ⟨‖W‖⁻¹ • W, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hWn.le),
        inv_mul_cancel₀ hWn.ne']⟩
    have hloc0 : IsLocalMin (fun r ↦ fermatObj V (Space.geodesicRay o v r)) 0 := by
      have h0 : Space.geodesicRay o v 0 = o := Space.geodesicRay_zero o v
      exact (continuousAt_geodesicRay_zero o v).eventually (h0 ▸ hmin)
    have hder : HasDerivWithinAt (fun r ↦ fermatObj V (Space.geodesicRay o v r))
        (m - ⟪W, v.1⟫) (Ioi 0) 0 :=
      (hasDerivWithinAt_fermatObj_geodesicRay V o v hc).mono Ioi_subset_Ici_self
    have hnonneg : 0 ≤ m - ⟪W, v.1⟫ := by
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hder) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hloc0] with r hr hle
      rw [slope_def_field, sub_zero]
      exact div_nonneg (sub_nonneg.mpr hle) hr.out.le
    have hinner : ⟪W, v.1⟫ = ‖W‖ := by
      change ⟪W, ‖W‖⁻¹ • W⟫ = ‖W‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hWn.ne']
    linarith

/-- **First-variation converse (global Fermat points)**: if `IsFermatPoint V o` and
`0 < c → ∀ i, dist o (V i) < π / √c`, then `IsFermatStationary V o`. -/
theorem isFermatStationary_of_isFermatPoint {ι : Type*} [Fintype ι] {V : ι → Space n c}
    {o : Space n c} (h : IsFermatPoint V o)
    (hc : 0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c) :
    IsFermatStationary V o :=
  isFermatStationary_of_isLocalMin h.isLocalMin hc

/-- If `o` is a local minimizer of `fermatObj V` avoiding all vertices `V i` (`∀ i, V i ≠ o`) and
the spherical cut locus (`0 < c → ∀ i, dist o (V i) < π / √c`), then `IsBalancedAt V o`. -/
theorem isBalancedAt_of_isLocalMin {ι : Type*} [Fintype ι] {V : ι → Space n c} {o : Space n c}
    (hmin : IsLocalMin (fermatObj V) o) (hne : ∀ i, V i ≠ o)
    (hc : 0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c) :
    IsBalancedAt V o := by
  classical
  have hstat := (isFermatStationary_iff_sum.mp (isFermatStationary_of_isLocalMin hmin hc)).2
  have hemp : (Finset.univ.filter fun i ↦ V i = o) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ hne i
  rw [hemp, Finset.card_empty, Nat.cast_zero] at hstat
  exact ⟨hne, hc, norm_le_zero_iff.mp hstat⟩

/-- If `IsFermatPoint V o`, `∀ i, V i ≠ o`, and `0 < c → ∀ i, dist o (V i) < π / √c`, then
`IsBalancedAt V o`. -/
theorem isBalancedAt_of_isFermatPoint {ι : Type*} [Fintype ι] {V : ι → Space n c} {o : Space n c}
    (h : IsFermatPoint V o) (hne : ∀ i, V i ≠ o)
    (hc : 0 < c → ∀ i, dist o (V i) < Real.pi / Real.sqrt c) :
    IsBalancedAt V o :=
  isBalancedAt_of_isLocalMin h.isLocalMin hne hc

end FirstVariation

/-! ### 3. Cosine Comparison Concavity and Supporting Linear Lower Bounds -/

section CosineConcavity

private lemma strictConcaveOn_spherical_defect {θ ρ : ℝ} (hθ : 0 ≤ θ) (hρ : 0 < ρ)
    (hsum : θ + ρ ≤ Real.pi / 2) :
    StrictConcaveOn ℝ (Icc (-1 : ℝ) 1)
      (fun s ↦ Real.cos (θ - s * ρ) - Real.cos θ * Real.cos ρ - s * (Real.sin θ * Real.sin ρ)) := by
  set f := fun s : ℝ ↦
    Real.cos (θ - s * ρ) - Real.cos θ * Real.cos ρ - s * (Real.sin θ * Real.sin ρ)
  have hf1 : ∀ s : ℝ, HasDerivAt f (ρ * Real.sin (θ - s * ρ) - Real.sin θ * Real.sin ρ) s :=
    fun s ↦ by
      have hd1 : HasDerivAt (fun x ↦ θ - x * ρ) (-ρ) s := by
        simpa using ((hasDerivAt_id s).mul_const ρ).const_sub θ
      have hd2 : HasDerivAt (fun x ↦ x * (Real.sin θ * Real.sin ρ))
          (Real.sin θ * Real.sin ρ) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.sin θ * Real.sin ρ)
      exact (((hd1.cos).sub_const (Real.cos θ * Real.cos ρ)).sub hd2).congr_deriv (by ring)
  have hf1_eq : deriv f = fun s ↦ ρ * Real.sin (θ - s * ρ) - Real.sin θ * Real.sin ρ :=
    funext fun s ↦ (hf1 s).deriv
  have hf2 : ∀ s : ℝ, HasDerivAt (deriv f) (-(ρ ^ 2 * Real.cos (θ - s * ρ))) s := fun s ↦ by
    rw [hf1_eq]
    have hd1 : HasDerivAt (fun x ↦ θ - x * ρ) (-ρ) s := by
      simpa using ((hasDerivAt_id s).mul_const ρ).const_sub θ
    exact (((hd1.sin).const_mul ρ).sub_const _).congr_deriv (by ring)
  refine strictConcaveOn_of_deriv2_neg (convex_Icc (-1) 1) (by fun_prop) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  change deriv (deriv f) s < 0
  rw [(hf2 s).deriv, neg_lt_zero]
  have hcos_pos : 0 < Real.cos (θ - s * ρ) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  exact mul_pos (sq_pos_of_pos hρ) hcos_pos

/-- **Spherical cosine defect strict positivity**: for `0 ≤ θ`, `0 < ρ`, `θ + ρ ≤ π / 2`, and
`s ∈ (-1, 1)`, `0 < cos (θ - s * ρ) - cos θ * cos ρ - s * sin θ * sin ρ`. -/
theorem spherical_cosine_defect_pos {θ ρ s : ℝ} (hθ : 0 ≤ θ) (hρ : 0 < ρ)
    (hsum : θ + ρ ≤ Real.pi / 2) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.cos (θ - s * ρ) - Real.cos θ * Real.cos ρ - s * Real.sin θ * Real.sin ρ := by
  have hconc := strictConcaveOn_spherical_defect hθ hρ hsum
  set f := fun x : ℝ ↦
    Real.cos (θ - x * ρ) - Real.cos θ * Real.cos ρ - x * (Real.sin θ * Real.sin ρ)
  have hf_neg : f (-1) = 0 := by
    dsimp only [f]; rw [show θ - (-1) * ρ = θ + ρ by ring, Real.cos_add]; ring
  have hf_pos : f 1 = 0 := by dsimp only [f]; rw [one_mul, Real.cos_sub]; ring
  have hcomb : ((1 - s) / 2) • (-1 : ℝ) + ((1 + s) / 2) • (1 : ℝ) = s := by
    simp only [smul_eq_mul]; ring
  have hlt := hconc.2 (x := -1) (y := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    (by linarith [hs.2] : 0 < (1 - s) / 2) (by linarith [hs.1] : 0 < (1 + s) / 2) (by ring)
  rw [hcomb, hf_neg, hf_pos, smul_zero, smul_zero, add_zero] at hlt
  simpa only [f, mul_assoc] using hlt

/-- **Spherical cosine defect nonnegativity**: for `0 ≤ θ`, `0 < ρ`, `θ + ρ ≤ π / 2`, and
`s ∈ [-1, 1]`, `0 ≤ cos (θ - s * ρ) - cos θ * cos ρ - s * sin θ * sin ρ`. -/
theorem spherical_cosine_defect_nonneg {θ ρ s : ℝ} (hθ : 0 ≤ θ) (hρ : 0 < ρ)
    (hsum : θ + ρ ≤ Real.pi / 2) (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 ≤ Real.cos (θ - s * ρ) - Real.cos θ * Real.cos ρ - s * Real.sin θ * Real.sin ρ := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs1
  · rw [show θ - (-1) * ρ = θ + ρ by ring, Real.cos_add]; exact le_of_eq (by ring)
  · rcases eq_or_lt_of_le hs.2 with rfl | hs2
    · rw [one_mul, Real.cos_sub]; exact le_of_eq (by ring)
    · exact (spherical_cosine_defect_pos hθ hρ hsum ⟨hs1, hs2⟩).le

private lemma strictConcaveOn_hyperbolic_defect {θ ρ : ℝ} (hρ : 0 < ρ) :
    StrictConcaveOn ℝ (Icc (-1 : ℝ) 1)
      (fun s ↦ Real.cosh θ * Real.cosh ρ - s * (Real.sinh θ * Real.sinh ρ) -
        Real.cosh (θ - s * ρ)) := by
  set g := fun s : ℝ ↦
    Real.cosh θ * Real.cosh ρ - s * (Real.sinh θ * Real.sinh ρ) - Real.cosh (θ - s * ρ)
  have hg1 : ∀ s : ℝ, HasDerivAt g (ρ * Real.sinh (θ - s * ρ) - Real.sinh θ * Real.sinh ρ) s :=
    fun s ↦ by
      have hd1 : HasDerivAt (fun x ↦ x * (Real.sinh θ * Real.sinh ρ))
          (Real.sinh θ * Real.sinh ρ) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.sinh θ * Real.sinh ρ)
      have hd2 : HasDerivAt (fun x ↦ θ - x * ρ) (-ρ) s := by
        simpa using ((hasDerivAt_id s).mul_const ρ).const_sub θ
      exact (((hasDerivAt_const s (Real.cosh θ * Real.cosh ρ)).sub hd1).sub hd2.cosh).congr_deriv
        (by ring)
  have hg1_eq : deriv g = fun s ↦ ρ * Real.sinh (θ - s * ρ) - Real.sinh θ * Real.sinh ρ :=
    funext fun s ↦ (hg1 s).deriv
  have hg2 : ∀ s : ℝ, HasDerivAt (deriv g) (-(ρ ^ 2 * Real.cosh (θ - s * ρ))) s := fun s ↦ by
    rw [hg1_eq]
    have hd2 : HasDerivAt (fun x ↦ θ - x * ρ) (-ρ) s := by
      simpa using ((hasDerivAt_id s).mul_const ρ).const_sub θ
    exact (((hd2.sinh).const_mul ρ).sub_const _).congr_deriv (by ring)
  refine strictConcaveOn_of_deriv2_neg (convex_Icc (-1) 1) (by fun_prop) fun s _ ↦ ?_
  change deriv (deriv g) s < 0
  rw [(hg2 s).deriv, neg_lt_zero]
  exact mul_pos (sq_pos_of_pos hρ) (Real.cosh_pos _)

/-- **Hyperbolic cosh defect strict positivity**: for `0 ≤ θ`, `0 < ρ`, and `s ∈ (-1, 1)`,
`0 < cosh θ * cosh ρ - s * sinh θ * sinh ρ - cosh (θ - s * ρ)`. -/
theorem hyperbolic_cosh_defect_pos {θ ρ s : ℝ} (_hθ : 0 ≤ θ) (hρ : 0 < ρ)
    (hs : s ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.cosh θ * Real.cosh ρ - s * Real.sinh θ * Real.sinh ρ - Real.cosh (θ - s * ρ) := by
  have hconc := strictConcaveOn_hyperbolic_defect (θ := θ) hρ
  set g := fun x : ℝ ↦
    Real.cosh θ * Real.cosh ρ - x * (Real.sinh θ * Real.sinh ρ) - Real.cosh (θ - x * ρ)
  have hg_neg : g (-1) = 0 := by
    dsimp only [g]; rw [show θ - (-1) * ρ = θ + ρ by ring, Real.cosh_add]; ring
  have hg_pos : g 1 = 0 := by
    dsimp only [g]; rw [show θ - 1 * ρ = θ - ρ by ring, Real.cosh_sub]; ring
  have hcomb : ((1 - s) / 2) • (-1 : ℝ) + ((1 + s) / 2) • (1 : ℝ) = s := by
    simp only [smul_eq_mul]; ring
  have hlt := hconc.2 (x := -1) (y := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    (by linarith [hs.2] : 0 < (1 - s) / 2) (by linarith [hs.1] : 0 < (1 + s) / 2) (by ring)
  rw [hcomb, hg_neg, hg_pos, smul_zero, smul_zero, add_zero] at hlt
  simpa only [g, mul_assoc] using hlt

/-- **Hyperbolic cosh defect nonnegativity**: for `0 ≤ θ`, `0 < ρ`, and `s ∈ [-1, 1]`,
`0 ≤ cosh θ * cosh ρ - s * sinh θ * sinh ρ - cosh (θ - s * ρ)`. -/
theorem hyperbolic_cosh_defect_nonneg {θ ρ s : ℝ} (hθ : 0 ≤ θ) (hρ : 0 < ρ)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 ≤ Real.cosh θ * Real.cosh ρ - s * Real.sinh θ * Real.sinh ρ - Real.cosh (θ - s * ρ) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs1
  · rw [show θ - (-1) * ρ = θ + ρ by ring, Real.cosh_add]; exact le_of_eq (by ring)
  · rcases eq_or_lt_of_le hs.2 with rfl | hs2
    · rw [show θ - 1 * ρ = θ - ρ by ring, Real.cosh_sub]; exact le_of_eq (by ring)
    · exact (hyperbolic_cosh_defect_pos hθ hρ ⟨hs1, hs2⟩).le

variable {n : ℕ} {c : ℝ}

private lemma inner_unitDir_mem_Icc {o A : Space n c}
    (v : Metric.sphere (0 : Space.TangentAt o) 1) (hA : A ≠ o)
    (hAc : 0 < c → dist o A < Real.pi / Real.sqrt c) :
    ⟪Space.unitDir o A, v.1⟫ ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le]
  simpa [Space.norm_unitDir hA hAc, norm_eq_of_mem_sphere v] using
    abs_real_inner_le_norm (Space.unitDir o A) v.1

private lemma abs_sub_inner_le_dist_geodesicRay {o A : Space n c}
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r) (hA : A ≠ o)
    (hcr : 0 < c → Real.sqrt c * (dist o A + r) ≤ Real.pi / 2) :
    |dist o A - ⟪Space.unitDir o A, v.1⟫ * r| ≤ dist (Space.geodesicRay o v r) A := by
  set t := dist o A; have ht : 0 < t := dist_pos.mpr hA.symm
  have hAc : 0 < c → t < Real.pi / Real.sqrt c := fun hc ↦ by
    have hsc := Real.sqrt_pos.mpr hc
    rw [lt_div_iff₀' hsc]; linarith [hcr hc, mul_pos hsc hr, Real.pi_pos]
  let u : Metric.sphere (0 : Space.TangentAt o) 1 :=
    ⟨Space.unitDir o A, mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hA hAc)⟩
  have hAu : Space.geodesicRay o u t = A := Space.geodesicRay_unitDir_dist hA hAc
  set s := ⟪Space.unitDir o A, v.1⟫
  have hs_mem : s ∈ Icc (-1 : ℝ) 1 := inner_unitDir_mem_Icc v hA hAc
  have hs_cos : Real.cos (InnerProductGeometry.angle (v : Space.TangentAt o) u.1) = s := by
    rw [InnerProductGeometry.angle_comm, ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
      (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hsc := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    set θ := Real.sqrt (-c) * t; set ρ := Real.sqrt (-c) * r
    have hcos := Space.cosh_sqrt_neg_mul_dist_geodesicRay hc o v u r t; rw [hAu, hs_cos] at hcos
    have hdef := hyperbolic_cosh_defect_nonneg (mul_pos hsc ht).le (mul_pos hsc hr) hs_mem
    have h1 := Real.cosh_le_cosh.mp (show Real.cosh |θ - s * ρ| ≤
        Real.cosh (Real.sqrt (-c) * dist (Space.geodesicRay o v r) A) by
      rw [Real.cosh_abs, hcos]; dsimp only [θ, ρ] at hdef ⊢; linarith)
    rw [abs_abs, abs_of_nonneg (mul_nonneg hsc.le dist_nonneg),
      show |θ - s * ρ| = Real.sqrt (-c) * |t - s * r| by
        dsimp only [θ, ρ]; rw [show Real.sqrt (-c) * t - s * (Real.sqrt (-c) * r) =
          Real.sqrt (-c) * (t - s * r) by ring, abs_mul, abs_of_pos hsc]] at h1
    exact (mul_le_mul_iff_right₀ hsc).mp h1
  · rw [← hAu, Space.dist_geodesicRay_eq_of_zero rfl o v u r t, hs_cos]
    have hdiff : (r ^ 2 + t ^ 2 - 2 * r * t * s) - (t - s * r) ^ 2 = (1 - s ^ 2) * r ^ 2 := by
      ring
    have hnonneg_rhs : 0 ≤ (1 - s ^ 2) * r ^ 2 :=
      mul_nonneg (by nlinarith [hs_mem.1, hs_mem.2]) (sq_nonneg r)
    have hsq_nonneg : 0 ≤ r ^ 2 + t ^ 2 - 2 * r * t * s := by linarith [sq_nonneg (t - s * r)]
    refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [sq_abs, Real.sq_sqrt hsq_nonneg]; linarith [hdiff]
  · have hsc := Real.sqrt_pos.mpr hc
    set θ := Real.sqrt c * t; set ρ := Real.sqrt c * r
    have hsum : θ + ρ ≤ Real.pi / 2 := by dsimp only [θ, ρ]; linarith [hcr hc]
    have hcos := Space.cos_sqrt_mul_dist_geodesicRay hc o v u r t; rw [hAu, hs_cos] at hcos
    have hdef := spherical_cosine_defect_nonneg (mul_pos hsc ht).le (mul_pos hsc hr) hsum hs_mem
    have hle_cos : Real.cos (Real.sqrt c * dist (Space.geodesicRay o v r) A) ≤
        Real.cos |θ - s * ρ| := by
      rw [Real.cos_abs, hcos]; dsimp only [θ, ρ] at hdef ⊢; linarith
    have hdist_le : Real.sqrt c * dist (Space.geodesicRay o v r) A ≤ Real.pi := by
      rw [← (Space.sphereEquiv hc).dist_eq]
      exact (mul_le_mul_of_nonneg_left (SphereSpace.dist_le_pi_div_sqrt hc _ _) hsc.le).trans_eq
        (mul_div_cancel₀ _ hsc.ne')
    have habs_le : |θ - s * ρ| ≤ Real.pi := by
      have h1 : -(Real.pi / 2) ≤ θ - s * ρ := by
        nlinarith [hs_mem.1, hs_mem.2, mul_pos hsc ht, mul_pos hsc hr, hsum]
      have h2 : θ - s * ρ ≤ Real.pi / 2 := by
        nlinarith [hs_mem.1, hs_mem.2, mul_pos hsc ht, mul_pos hsc hr, hsum]
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    have h1 := (Real.strictAntiOn_cos.le_iff_ge ⟨mul_nonneg hsc.le dist_nonneg, hdist_le⟩
      ⟨abs_nonneg _, habs_le⟩).mp hle_cos
    rw [show |θ - s * ρ| = Real.sqrt c * |t - s * r| by
      dsimp only [θ, ρ]; rw [show Real.sqrt c * t - s * (Real.sqrt c * r) =
        Real.sqrt c * (t - s * r) by ring, abs_mul, abs_of_pos hsc]] at h1
    exact (mul_le_mul_iff_right₀ hsc).mp h1

/-- **Supporting linear lower bound along geodesic rays**: for `A ≠ o`, `r > 0`, and
`0 < c → √c * (dist o A + r) ≤ π / 2` (automatic for `c ≤ 0`),
`dist o A - ⟪Space.unitDir o A, v.1⟫ * r ≤ dist (Space.geodesicRay o v r) A`. -/
theorem dist_geodesicRay_ge_sub_inner {o A : Space n c}
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r) (hA : A ≠ o)
    (hcr : 0 < c → Real.sqrt c * (dist o A + r) ≤ Real.pi / 2) :
    dist o A - ⟪Space.unitDir o A, v.1⟫ * r ≤ dist (Space.geodesicRay o v r) A :=
  (le_abs_self _).trans (abs_sub_inner_le_dist_geodesicRay v hr hA hcr)

/-- **Strict supporting linear lower bound along geodesic rays**: under the hypotheses of
`dist_geodesicRay_ge_sub_inner`, strict inequality holds whenever `|⟪unitDir o A, v.1⟫| < 1` or
(`⟪unitDir o A, v.1⟫ = 1` and `dist o A < r`). -/
theorem dist_geodesicRay_gt_sub_inner {o A : Space n c}
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r) (hA : A ≠ o)
    (hcr : 0 < c → Real.sqrt c * (dist o A + r) ≤ Real.pi / 2)
    (hstrict : |⟪Space.unitDir o A, v.1⟫| < 1 ∨
      (⟪Space.unitDir o A, v.1⟫ = 1 ∧ dist o A < r)) :
    dist o A - ⟪Space.unitDir o A, v.1⟫ * r < dist (Space.geodesicRay o v r) A := by
  rcases hstrict with habs | ⟨hs1, htr⟩
  · set t := dist o A; have ht : 0 < t := dist_pos.mpr hA.symm
    have hAc : 0 < c → t < Real.pi / Real.sqrt c := fun hc ↦ by
      have hsc := Real.sqrt_pos.mpr hc
      rw [lt_div_iff₀' hsc]; linarith [hcr hc, mul_pos hsc hr, Real.pi_pos]
    let u : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.unitDir o A, mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hA hAc)⟩
    have hAu : Space.geodesicRay o u t = A := Space.geodesicRay_unitDir_dist hA hAc
    set s := ⟪Space.unitDir o A, v.1⟫; have hs_oo : s ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp habs
    have hs_cos : Real.cos (InnerProductGeometry.angle (v : Space.TangentAt o) u.1) = s := by
      rw [InnerProductGeometry.angle_comm, ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)]
    suffices hlt_abs : |t - s * r| < dist (Space.geodesicRay o v r) A from
      (le_abs_self _).trans_lt hlt_abs
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hsc := Real.sqrt_pos.mpr (neg_pos.mpr hc)
      set θ := Real.sqrt (-c) * t; set ρ := Real.sqrt (-c) * r
      have hcos := Space.cosh_sqrt_neg_mul_dist_geodesicRay hc o v u r t; rw [hAu, hs_cos] at hcos
      have hdef := hyperbolic_cosh_defect_pos (mul_pos hsc ht).le (mul_pos hsc hr) hs_oo
      have h1 := Real.cosh_lt_cosh.mp (show Real.cosh |θ - s * ρ| <
          Real.cosh (Real.sqrt (-c) * dist (Space.geodesicRay o v r) A) by
        rw [Real.cosh_abs, hcos]; dsimp only [θ, ρ] at hdef ⊢; linarith)
      rw [abs_abs, abs_of_nonneg (mul_nonneg hsc.le dist_nonneg),
        show |θ - s * ρ| = Real.sqrt (-c) * |t - s * r| by
          dsimp only [θ, ρ]; rw [show Real.sqrt (-c) * t - s * (Real.sqrt (-c) * r) =
            Real.sqrt (-c) * (t - s * r) by ring, abs_mul, abs_of_pos hsc]] at h1
      exact (mul_lt_mul_iff_right₀ hsc).mp h1
    · rw [← hAu, Space.dist_geodesicRay_eq_of_zero rfl o v u r t, hs_cos]
      have hdiff : (r ^ 2 + t ^ 2 - 2 * r * t * s) - (t - s * r) ^ 2 = (1 - s ^ 2) * r ^ 2 := by
        ring
      have hpos_rhs : 0 < (1 - s ^ 2) * r ^ 2 :=
        mul_pos (by nlinarith [hs_oo.1, hs_oo.2]) (sq_pos_of_pos hr)
      have hpos_q : 0 < r ^ 2 + t ^ 2 - 2 * r * t * s := by linarith [sq_nonneg (t - s * r)]
      refine (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [sq_abs, Real.sq_sqrt hpos_q.le]; linarith [hdiff]
    · have hsc := Real.sqrt_pos.mpr hc
      set θ := Real.sqrt c * t; set ρ := Real.sqrt c * r
      have hsum : θ + ρ ≤ Real.pi / 2 := by dsimp only [θ, ρ]; linarith [hcr hc]
      have hcos := Space.cos_sqrt_mul_dist_geodesicRay hc o v u r t; rw [hAu, hs_cos] at hcos
      have hdef := spherical_cosine_defect_pos (mul_pos hsc ht).le (mul_pos hsc hr) hsum hs_oo
      have hlt_c : Real.cos (Real.sqrt c * dist (Space.geodesicRay o v r) A) <
          Real.cos |θ - s * ρ| := by
        rw [Real.cos_abs, hcos]; dsimp only [θ, ρ] at hdef ⊢; linarith
      have hdist_le : Real.sqrt c * dist (Space.geodesicRay o v r) A ≤ Real.pi := by
        rw [← (Space.sphereEquiv hc).dist_eq]
        exact (mul_le_mul_of_nonneg_left (SphereSpace.dist_le_pi_div_sqrt hc _ _) hsc.le).trans_eq
          (mul_div_cancel₀ _ hsc.ne')
      have habs_le : |θ - s * ρ| ≤ Real.pi := by
        have h1 : -(Real.pi / 2) ≤ θ - s * ρ := by
          nlinarith [hs_oo.1, hs_oo.2, mul_pos hsc ht, mul_pos hsc hr, hsum]
        have h2 : θ - s * ρ ≤ Real.pi / 2 := by
          nlinarith [hs_oo.1, hs_oo.2, mul_pos hsc ht, mul_pos hsc hr, hsum]
        rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      have h1 := (Real.strictAntiOn_cos.lt_iff_gt ⟨mul_nonneg hsc.le dist_nonneg, hdist_le⟩
        ⟨abs_nonneg _, habs_le⟩).mp hlt_c
      rw [show |θ - s * ρ| = Real.sqrt c * |t - s * r| by
        dsimp only [θ, ρ]; rw [show Real.sqrt c * t - s * (Real.sqrt c * r) =
          Real.sqrt c * (t - s * r) by ring, abs_mul, abs_of_pos hsc]] at h1
      exact (mul_lt_mul_iff_right₀ hsc).mp h1
  · have hle := abs_sub_inner_le_dist_geodesicRay v hr hA hcr
    rw [hs1, one_mul] at hle ⊢; rw [abs_of_neg (by linarith)] at hle; linarith

private lemma strictConvexOn_spherical_ray_dist {o A : Space n c} (hc : 0 < c)
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r) (hA : A ≠ o)
    (hseg : ∀ τ ∈ Icc 0 r, dist (Space.geodesicRay o v τ) A < Real.pi / (2 * Real.sqrt c))
    (hs_lt : |⟪Space.unitDir o A, v.1⟫| < 1) :
    StrictConvexOn ℝ (Icc 0 r) (fun τ ↦ dist (Space.geodesicRay o v τ) A) := by
  have hsc := Real.sqrt_pos.mpr hc; set t := dist o A; have ht0 : 0 < t := dist_pos.mpr hA.symm
  have ht_lt_half : t < Real.pi / (2 * Real.sqrt c) := by
    simpa [t, dist_comm] using hseg 0 ⟨le_rfl, hr.le⟩
  have hAc : dist o A < Real.pi / Real.sqrt c :=
    ht_lt_half.trans (div_lt_div_of_pos_left Real.pi_pos hsc (by linarith))
  let u : Metric.sphere (0 : Space.TangentAt o) 1 :=
    ⟨Space.unitDir o A, mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hA (fun _ ↦ hAc))⟩
  have hAu : Space.geodesicRay o u t = A := Space.geodesicRay_unitDir_dist hA (fun _ ↦ hAc)
  set s := ⟪Space.unitDir o A, v.1⟫
  have hs_cos : Real.cos (InnerProductGeometry.angle (v : Space.TangentAt o) u.1) = s := by
    rw [InnerProductGeometry.angle_comm, ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
      (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)]
  set θ := Real.sqrt c * t; have hsinθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hsc ht0)
      (by have := (lt_div_iff₀ (mul_pos two_pos hsc)).mp ht_lt_half; linarith [Real.pi_pos])
  set C : ℝ → ℝ := fun τ ↦
    Real.cos θ * Real.cos (Real.sqrt c * τ) + Real.sin θ * Real.sin (Real.sqrt c * τ) * s
  have hC_eq : ∀ τ, C τ = Real.cos (Real.sqrt c * dist (Space.geodesicRay o v τ) A) := fun τ ↦ by
    rw [← hAu, Space.cos_sqrt_mul_dist_geodesicRay hc o v u τ t, hs_cos]; dsimp only [C, θ]; ring
  have hphi_eq : ∀ τ, dist (Space.geodesicRay o v τ) A = Real.arccos (C τ) / Real.sqrt c :=
    fun τ ↦ by
      have hle : Real.sqrt c * dist (Space.geodesicRay o v τ) A ≤ Real.pi := by
        rw [← (Space.sphereEquiv hc).dist_eq]
        exact (mul_le_mul_of_nonneg_left (SphereSpace.dist_le_pi_div_sqrt hc _ _) hsc.le).trans_eq
          (mul_div_cancel₀ _ hsc.ne')
      rw [hC_eq τ, Real.arccos_cos (mul_nonneg hsc.le dist_nonneg) hle,
        mul_div_cancel_left₀ _ hsc.ne']
  set C' : ℝ → ℝ := fun τ ↦
    Real.sqrt c * (-Real.cos θ * Real.sin (Real.sqrt c * τ) +
      Real.sin θ * Real.cos (Real.sqrt c * τ) * s)
  have hC_deriv : ∀ τ, HasDerivAt C (C' τ) τ := fun τ ↦ by
    have hd1 : HasDerivAt (fun x ↦ Real.cos (Real.sqrt c * x))
        (-Real.sin (Real.sqrt c * τ) * Real.sqrt c) τ := by
      simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (Real.sqrt c)).cos)
    have hd2 : HasDerivAt (fun x ↦ Real.sin (Real.sqrt c * x))
        (Real.cos (Real.sqrt c * τ) * Real.sqrt c) τ := by
      simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (Real.sqrt c)).sin)
    exact ((hd1.const_mul (Real.cos θ)).add
      ((hd2.const_mul (Real.sin θ)).mul_const s)).congr_deriv (by dsimp only [C']; ring)
  have hC'_deriv : ∀ τ, HasDerivAt C' (-c * C τ) τ := fun τ ↦ by
    have hd1 : HasDerivAt (fun x ↦ Real.sin (Real.sqrt c * x))
        (Real.cos (Real.sqrt c * τ) * Real.sqrt c) τ := by
      simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (Real.sqrt c)).sin)
    have hd2 : HasDerivAt (fun x ↦ Real.cos (Real.sqrt c * x))
        (-Real.sin (Real.sqrt c * τ) * Real.sqrt c) τ := by
      simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (Real.sqrt c)).cos)
    refine ((((hd1.const_mul (-Real.cos θ)).add
      ((hd2.const_mul (Real.sin θ)).mul_const s))).const_mul (Real.sqrt c)).congr_deriv ?_
    dsimp only [C]; have hsq := Real.sq_sqrt hc.le
    linear_combination -(Real.cos θ * Real.cos (Real.sqrt c * τ) +
      Real.sin θ * Real.sin (Real.sqrt c * τ) * s) * hsq
  have hLagrange : ∀ τ, 1 - C τ ^ 2 - (C' τ / Real.sqrt c) ^ 2 =
      (1 - s ^ 2) * Real.sin θ ^ 2 := fun τ ↦ by
    dsimp only [C, C']; rw [mul_div_cancel_left₀ _ hsc.ne']
    have h1 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have h2 : Real.cos (Real.sqrt c * τ) ^ 2 = 1 - Real.sin (Real.sqrt c * τ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.sqrt c * τ)]
    calc 1 - (Real.cos θ * Real.cos (Real.sqrt c * τ) +
            Real.sin θ * Real.sin (Real.sqrt c * τ) * s) ^ 2 -
          (-Real.cos θ * Real.sin (Real.sqrt c * τ) +
            Real.sin θ * Real.cos (Real.sqrt c * τ) * s) ^ 2
        = 1 - Real.cos θ ^ 2 * (Real.cos (Real.sqrt c * τ) ^ 2 + Real.sin (Real.sqrt c * τ) ^ 2) -
            s ^ 2 * Real.sin θ ^ 2 *
              (Real.cos (Real.sqrt c * τ) ^ 2 + Real.sin (Real.sqrt c * τ) ^ 2) := by ring
      _ = (1 - s ^ 2) * Real.sin θ ^ 2 := by rw [h2, h1]; ring
  have h1mC2_pos : ∀ τ, 0 < 1 - C τ ^ 2 := fun τ ↦ by
    have hs_oo := abs_lt.mp hs_lt
    nlinarith [hLagrange τ, sq_nonneg (C' τ / Real.sqrt c),
      mul_pos (by nlinarith [hs_oo.1, hs_oo.2] : 0 < 1 - s ^ 2) (sq_pos_of_pos hsinθ)]
  have hC_ne : ∀ τ, C τ ≠ -1 ∧ C τ ≠ 1 := fun τ ↦ by
    have hp := h1mC2_pos τ
    exact ⟨fun h ↦ by rw [h] at hp; norm_num at hp, fun h ↦ by rw [h] at hp; norm_num at hp⟩
  set φ : ℝ → ℝ := fun τ ↦ Real.arccos (C τ) / Real.sqrt c
  rw [show (fun τ ↦ dist (Space.geodesicRay o v τ) A) = φ from funext hphi_eq]
  set φ' : ℝ → ℝ := fun τ ↦ -C' τ / (Real.sqrt c * Real.sqrt (1 - C τ ^ 2))
  have hφ1 : ∀ τ, HasDerivAt φ (φ' τ) τ := fun τ ↦ by
    refine (((Real.hasDerivAt_arccos (hC_ne τ).1 (hC_ne τ).2).comp τ
      (hC_deriv τ)).div_const (Real.sqrt c)).congr_deriv ?_
    have hsq_pos := Real.sqrt_pos.mpr (h1mC2_pos τ); dsimp only [φ']
    field_simp [hsc.ne', hsq_pos.ne']
  have hφ1_eq : deriv φ = φ' := funext fun τ ↦ (hφ1 τ).deriv
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 r) (by fun_prop) fun τ hτ ↦ ?_
  have hC_pos : 0 < C τ := by
    rw [hC_eq τ]
    have hmul : Real.sqrt c * dist (Space.geodesicRay o v τ) A < Real.pi / 2 := by
      have := (lt_div_iff₀ (mul_pos two_pos hsc)).mp (hseg τ (interior_subset hτ)); linarith
    have hnn := mul_nonneg hsc.le (dist_nonneg : 0 ≤ dist (Space.geodesicRay o v τ) A)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmul⟩
  have h1mC2 := h1mC2_pos τ; have hsq_pos := Real.sqrt_pos.mpr h1mC2
  have h_one_sub_deriv : HasDerivAt (fun x ↦ 1 - C x ^ 2) (-2 * C τ * C' τ) τ := by
    have hd : HasDerivAt (fun x ↦ C x ^ 2) (2 * C τ * C' τ) τ :=
      ((hasDerivAt_pow 2 (C τ)).comp τ (hC_deriv τ)).congr_deriv (by ring)
    exact (hd.const_sub 1).congr_deriv (by ring)
  have hsqrt_deriv : HasDerivAt (fun x ↦ Real.sqrt (1 - C x ^ 2))
      ((-C τ * C' τ) / Real.sqrt (1 - C τ ^ 2)) τ :=
    (h_one_sub_deriv.sqrt h1mC2.ne').congr_deriv (by field_simp [hsq_pos.ne'])
  have hφ2 : HasDerivAt φ'
      ((c * C τ * (Real.sqrt c * Real.sqrt (1 - C τ ^ 2)) -
        -C' τ * (Real.sqrt c * (-C τ * C' τ / Real.sqrt (1 - C τ ^ 2)))) /
          (Real.sqrt c * Real.sqrt (1 - C τ ^ 2)) ^ 2) τ :=
    ((hC'_deriv τ).neg.congr_deriv (by ring)).div (hsqrt_deriv.const_mul (Real.sqrt c))
      (mul_pos hsc hsq_pos).ne'
  change 0 < deriv (deriv φ) τ; rw [hφ1_eq, hφ2.deriv]
  refine div_pos ?_ (sq_pos_of_pos (mul_pos hsc hsq_pos))
  set valC := C τ; set valC' := C' τ
  have hsimp : c * valC * (Real.sqrt c * Real.sqrt (1 - valC ^ 2)) -
      -valC' * (Real.sqrt c * (-valC * valC' / Real.sqrt (1 - valC ^ 2))) =
      c * Real.sqrt c * valC / Real.sqrt (1 - valC ^ 2) *
        (1 - valC ^ 2 - (valC' / Real.sqrt c) ^ 2) := by
    have hcsq := Real.sq_sqrt hc.le; have h1sq := Real.sq_sqrt h1mC2.le
    field_simp [hsc.ne', hsq_pos.ne']; rw [hcsq, h1sq]
  rw [hsimp, hLagrange τ]
  have hs_oo := abs_lt.mp hs_lt
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs_oo.1, hs_oo.2]
  positivity

private lemma spherical_ball_dist_lt_half {o A : Space n c} (hc : 0 < c)
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r)
    (hseg : ∀ τ ∈ Icc 0 r, dist (Space.geodesicRay o v τ) A < Real.pi / (2 * Real.sqrt c)) :
    dist o A < Real.pi / (2 * Real.sqrt c) ∧ dist o A < Real.pi / Real.sqrt c := by
  have hsc := Real.sqrt_pos.mpr hc
  have ht_lt_half : dist o A < Real.pi / (2 * Real.sqrt c) := by
    simpa [dist_comm] using hseg 0 ⟨le_rfl, hr.le⟩
  exact ⟨ht_lt_half, ht_lt_half.trans (div_lt_div_of_pos_left Real.pi_pos hsc (by linarith))⟩

private lemma spherical_ray_lt_pi_div_sqrt_of_unitDir_eq {o A : Space n c} (hc : 0 < c)
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r) (hA : A ≠ o)
    (hseg : ∀ τ ∈ Icc 0 r, dist (Space.geodesicRay o v τ) A < Real.pi / (2 * Real.sqrt c))
    (hs1 : ⟪Space.unitDir o A, v.1⟫ = 1) : r < Real.pi / Real.sqrt c := by
  have hsc := Real.sqrt_pos.mpr hc
  obtain ⟨ht_lt_half, hAc⟩ := spherical_ball_dist_lt_half hc v hr hseg
  let u : Metric.sphere (0 : Space.TangentAt o) 1 :=
    ⟨Space.unitDir o A, mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hA (fun _ ↦ hAc))⟩
  have hAu : Space.geodesicRay o u (dist o A) = A :=
    Space.geodesicRay_unitDir_dist hA (fun _ ↦ hAc)
  have huv : u = v := Subtype.ext <|
    (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)).mp hs1
  by_contra hge; push Not at hge
  have hbad := hseg (Real.pi / Real.sqrt c) ⟨(div_pos Real.pi_pos hsc).le, hge⟩
  have hcos_pi := Space.cos_sqrt_mul_dist_geodesicRay hc o v u (Real.pi / Real.sqrt c) (dist o A)
  rw [hAu, huv, InnerProductGeometry.angle_self (by
      intro h0; have := norm_eq_of_mem_sphere v; simp [h0] at this),
    Real.cos_zero, mul_one, mul_div_cancel₀ _ hsc.ne', Real.cos_pi, Real.sin_pi,
    zero_mul, add_zero, neg_one_mul] at hcos_pi
  have h1 : Real.sqrt c * dist (Space.geodesicRay o v (Real.pi / Real.sqrt c)) A < Real.pi / 2 := by
    have := (lt_div_iff₀ (mul_pos two_pos hsc)).mp hbad; linarith
  have hnn1 := mul_nonneg hsc.le
    (dist_nonneg : 0 ≤ dist (Space.geodesicRay o v (Real.pi / Real.sqrt c)) A)
  have hpos_lhs : 0 < Real.cos (Real.sqrt c *
      dist (Space.geodesicRay o v (Real.pi / Real.sqrt c)) A) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have h2 : Real.sqrt c * dist o A < Real.pi / 2 := by
    have := (lt_div_iff₀ (mul_pos two_pos hsc)).mp ht_lt_half; linarith
  have hnn2 := mul_nonneg hsc.le (dist_nonneg : 0 ≤ dist o A)
  have hpos_rhs : 0 < Real.cos (Real.sqrt c * dist o A) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  linarith

private lemma dist_geodesicRay_gt_sub_inner_of_sphere_ball_strict {o A : Space n c} (hc : 0 < c)
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r) (hA : A ≠ o)
    (hseg : ∀ τ ∈ Icc 0 r, dist (Space.geodesicRay o v τ) A < Real.pi / (2 * Real.sqrt c))
    (hs_abs : |⟪Space.unitDir o A, v.1⟫| < 1) :
    dist o A - ⟪Space.unitDir o A, v.1⟫ * r < dist (Space.geodesicRay o v r) A := by
  have hAc := (spherical_ball_dist_lt_half hc v hr hseg).2
  have hconv := strictConvexOn_spherical_ray_dist hc v hr hA hseg hs_abs
  have hsl := hconv.lt_slope_of_hasDerivAt ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr
    (hasDerivAt_dist_geodesicRay v hA (fun _ ↦ hAc))
  rw [slope_def_field, sub_zero, Space.geodesicRay_zero, dist_comm o A, lt_div_iff₀ hr] at hsl
  linarith [dist_comm o A]

/-- **Spherical ball supporting linear lower bound**: for `0 < c`, `A ≠ o`, `0 < r`, if
`dist (Space.geodesicRay o v τ) A < π / (2 * √c)` for all `τ ∈ [0, r]`, then
`dist o A - ⟪Space.unitDir o A, v.1⟫ * r ≤ dist (Space.geodesicRay o v r) A`. -/
theorem dist_geodesicRay_ge_sub_inner_of_sphere_ball {o A : Space n c} (hc : 0 < c)
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r) (hA : A ≠ o)
    (hseg : ∀ τ ∈ Icc 0 r, dist (Space.geodesicRay o v τ) A < Real.pi / (2 * Real.sqrt c)) :
    dist o A - ⟪Space.unitDir o A, v.1⟫ * r ≤ dist (Space.geodesicRay o v r) A := by
  have hsc := Real.sqrt_pos.mpr hc
  obtain ⟨ht_lt_half, hAc⟩ := spherical_ball_dist_lt_half hc v hr hseg
  have hs_mem := inner_unitDir_mem_Icc v hA (fun _ ↦ hAc)
  by_cases hs_abs : |⟪Space.unitDir o A, v.1⟫| < 1
  · exact (dist_geodesicRay_gt_sub_inner_of_sphere_ball_strict hc v hr hA hseg hs_abs).le
  · have hs_eq : |⟪Space.unitDir o A, v.1⟫| = 1 :=
      le_antisymm (abs_le.mpr hs_mem) (not_lt.mp hs_abs)
    let u : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.unitDir o A, mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hA (fun _ ↦ hAc))⟩
    have hAu : Space.geodesicRay o u (dist o A) = A :=
      Space.geodesicRay_unitDir_dist hA (fun _ ↦ hAc)
    rcases abs_eq zero_le_one |>.mp hs_eq with hs1 | hs_neg1
    · rw [hs1, one_mul]
      have hr_lt_pi := spherical_ray_lt_pi_div_sqrt_of_unitDir_eq hc v hr hA hseg hs1
      have htri := dist_triangle o (Space.geodesicRay o v r) A
      have hd_ray := Space.dist_geodesicRay_self o v hr.le (fun _ ↦ hr_lt_pi.le)
      linarith
    · rw [hs_neg1, neg_one_mul, sub_neg_eq_add]
      have hcos := Space.cos_sqrt_mul_dist_geodesicRay hc o v u r (dist o A)
      have hs_cos : Real.cos (InnerProductGeometry.angle (v : Space.TangentAt o) u.1) = -1 := by
        rw [InnerProductGeometry.angle_comm,
          ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
            (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)]
        exact hs_neg1
      have hcos_add : Real.cos (Real.sqrt c * dist (Space.geodesicRay o v r) A) =
          Real.cos (Real.sqrt c * r + Real.sqrt c * dist o A) := by
        rw [hAu, hs_cos] at hcos; rw [hcos, Real.cos_add]; ring
      have hsum_lt_half : Real.sqrt c * r + Real.sqrt c * dist o A < Real.pi / 2 := by
        by_contra hge; push Not at hge
        set τ₀ := Real.pi / (2 * Real.sqrt c) - dist o A
        have hτ₀_le : τ₀ ≤ r := by
          dsimp only [τ₀]; rw [sub_le_iff_le_add]
          have h1 : Real.sqrt c * (Real.pi / (2 * Real.sqrt c)) = Real.pi / 2 := by
            field_simp [hsc.ne']
          exact (mul_le_mul_iff_right₀ hsc).mp (by linarith)
        have hbad := hseg τ₀ ⟨(sub_pos.mpr ht_lt_half).le, hτ₀_le⟩
        have hcos0 := Space.cos_sqrt_mul_dist_geodesicRay hc o v u τ₀ (dist o A)
        have hsum0 : Real.sqrt c * τ₀ + Real.sqrt c * dist o A = Real.pi / 2 := by
          dsimp only [τ₀]; field_simp [hsc.ne']; ring
        have hcos0' : Real.cos (Real.sqrt c * dist (Space.geodesicRay o v τ₀) A) = 0 := by
          rw [hAu, hs_cos] at hcos0
          calc Real.cos (Real.sqrt c * dist (Space.geodesicRay o v τ₀) A)
              = Real.cos (Real.sqrt c * τ₀ + Real.sqrt c * dist o A) := by
                rw [hcos0, Real.cos_add]; ring
            _ = 0 := by rw [hsum0, Real.cos_pi_div_two]
        have h1 : Real.sqrt c * dist (Space.geodesicRay o v τ₀) A < Real.pi / 2 := by
          have := (lt_div_iff₀ (mul_pos two_pos hsc)).mp hbad; linarith
        have hnn0 := mul_nonneg hsc.le
          (dist_nonneg : 0 ≤ dist (Space.geodesicRay o v τ₀) A)
        have hpos_lhs : 0 < Real.cos (Real.sqrt c * dist (Space.geodesicRay o v τ₀) A) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
        linarith
      have hdist_sc_le : Real.sqrt c * dist (Space.geodesicRay o v r) A ≤ Real.pi := by
        rw [← (Space.sphereEquiv hc).dist_eq]
        exact (mul_le_mul_of_nonneg_left (SphereSpace.dist_le_pi_div_sqrt hc _ _) hsc.le).trans_eq
          (mul_div_cancel₀ _ hsc.ne')
      have hinj := Real.injOn_cos ⟨mul_nonneg hsc.le dist_nonneg, hdist_sc_le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos_add
      have heq : dist (Space.geodesicRay o v r) A = dist o A + r :=
        mul_left_cancel₀ hsc.ne' (by linarith)
      exact heq.ge

/-- **Strict spherical ball supporting linear lower bound**: under the hypotheses of
`dist_geodesicRay_ge_sub_inner_of_sphere_ball`, strict inequality holds whenever
`|⟪Space.unitDir o A, v.1⟫| < 1` or (`⟪Space.unitDir o A, v.1⟫ = 1` and `dist o A < r`). -/
theorem dist_geodesicRay_gt_sub_inner_of_sphere_ball {o A : Space n c} (hc : 0 < c)
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r) (hA : A ≠ o)
    (hseg : ∀ τ ∈ Icc 0 r, dist (Space.geodesicRay o v τ) A < Real.pi / (2 * Real.sqrt c))
    (hstrict : |⟪Space.unitDir o A, v.1⟫| < 1 ∨
      (⟪Space.unitDir o A, v.1⟫ = 1 ∧ dist o A < r)) :
    dist o A - ⟪Space.unitDir o A, v.1⟫ * r < dist (Space.geodesicRay o v r) A := by
  rcases hstrict with hs_abs | ⟨hs1, htr⟩
  · exact dist_geodesicRay_gt_sub_inner_of_sphere_ball_strict hc v hr hA hseg hs_abs
  · rw [hs1, one_mul]
    have hr_lt_pi := spherical_ray_lt_pi_div_sqrt_of_unitDir_eq hc v hr hA hseg hs1
    have htri := dist_triangle o A (Space.geodesicRay o v r)
    have hd_ray := Space.dist_geodesicRay_self o v hr.le (fun _ ↦ hr_lt_pi.le)
    rw [hd_ray, dist_comm A] at htri; linarith

end CosineConcavity

end PaperLib.SpaceForm

end
