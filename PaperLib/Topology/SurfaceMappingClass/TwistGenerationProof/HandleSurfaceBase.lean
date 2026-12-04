module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.PuncturedSpherePi1

import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Concrete $g$-Handle Surface Model and Path-Connectedness

Constructs the concrete $g$-handle surface `TopologicalSpace.HandleSurface g` as the quotient of
the $2g$-holed Riemann sphere
`handleDomain g := (⋃ k : Fin (2 * g), puncturedSphereOpenDisk k.1)ᶜ ⊆ OnePoint ℂ`
by the orientation-reversing pairwise boundary gluing
`4 * (2 * i) + (1 / 2) * u ~ 4 * (2 * i + 1) - (1 / 2) * star u` (`u : Circle`, `i : Fin g`),
and proves `CompactSpace` and `PathConnectedSpace`.

## Main declarations

- `TopologicalSpace.handleDomain`, `TopologicalSpace.handleComplDisks`,
  `TopologicalSpace.seamLeftPt`, `TopologicalSpace.seamRightPt`,
  `TopologicalSpace.handleGluingRel`, `TopologicalSpace.handleGluingSetoid`,
  `TopologicalSpace.HandleSurface`, `TopologicalSpace.handleQuot`
- `TopologicalSpace.isPathConnected_handleComplDisks`,
  `TopologicalSpace.isPathConnected_handleDomain`,
  `TopologicalSpace.instPathConnectedSpaceHandleSurface`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Domain, Boundary Gluing, and Quotient Surface -/

section Model

/-- The closed $2g$-holed sphere `handleDomain g ⊆ OnePoint ℂ`, obtained by deleting the `2g`
standard open disks of radius `1 / 2` centered at `4 * k`. -/
def handleDomain (g : ℕ) : Set (OnePoint ℂ) :=
  (⋃ k : Fin (2 * g), puncturedSphereOpenDisk k.1)ᶜ

/-- Unfolding lemma for `handleDomain`. -/
theorem handleDomain_def (g : ℕ) :
    handleDomain g = (⋃ k : Fin (2 * g), puncturedSphereOpenDisk k.1)ᶜ := rfl

/-- The open $2g$-holed sphere `handleComplDisks g ⊆ OnePoint ℂ`, obtained by deleting the `2g`
standard closed disks of radius `1 / 2` centered at `4 * k`. -/
def handleComplDisks (g : ℕ) : Set (OnePoint ℂ) :=
  (⋃ k : Fin (2 * g), puncturedSphereDisk k.1)ᶜ

/-- Unfolding lemma for `handleComplDisks`. -/
theorem handleComplDisks_def (g : ℕ) :
    handleComplDisks g = (⋃ k : Fin (2 * g), puncturedSphereDisk k.1)ᶜ := rfl

theorem isClosed_handleDomain (g : ℕ) : IsClosed (handleDomain g) :=
  IsOpen.isClosed_compl (isOpen_iUnion fun k : Fin (2 * g) ↦ isOpen_puncturedSphereOpenDisk k.1)

theorem isCompact_handleDomain (g : ℕ) : IsCompact (handleDomain g) :=
  (isClosed_handleDomain g).isCompact

theorem isOpen_handleComplDisks (g : ℕ) : IsOpen (handleComplDisks g) :=
  (isClosed_iUnion_of_finite fun k : Fin (2 * g) ↦ isClosed_puncturedSphereDisk k.1).isOpen_compl

theorem handleComplDisks_subset_handleDomain (g : ℕ) : handleComplDisks g ⊆ handleDomain g := by
  intro x hx hmem
  rcases mem_iUnion.mp hmem with ⟨k, hk⟩
  exact hx (mem_iUnion.mpr ⟨k, puncturedSphereOpenDisk_subset_disk k.1 hk⟩)

@[simp]
theorem infty_mem_handleComplDisks (g : ℕ) :
    (OnePoint.infty : OnePoint ℂ) ∈ handleComplDisks g := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨k, hk⟩
  exact infty_notMem_puncturedSphereDisk k.1 hk

@[simp]
theorem infty_mem_handleDomain (g : ℕ) :
    (OnePoint.infty : OnePoint ℂ) ∈ handleDomain g :=
  handleComplDisks_subset_handleDomain g (infty_mem_handleComplDisks g)

theorem coe_mem_handleDomain_iff (g : ℕ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ handleDomain g ↔
      ∀ k : Fin (2 * g), (1 / 2 : ℝ) ≤ ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := by
  simp only [handleDomain, mem_compl_iff, mem_iUnion]
  simp only [puncturedSphereOpenDisk_def, mem_image, Metric.mem_ball, Complex.dist_eq,
    OnePoint.coe_eq_coe, exists_eq_right, not_exists, not_lt]

theorem coe_mem_handleComplDisks_iff (g : ℕ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ handleComplDisks g ↔
      ∀ k : Fin (2 * g), (1 / 2 : ℝ) < ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := by
  simp only [handleComplDisks, mem_compl_iff, mem_iUnion]
  simp only [puncturedSphereDisk_def, mem_image, Metric.mem_closedBall, Complex.dist_eq,
    OnePoint.coe_eq_coe, exists_eq_right, not_exists, not_le]

/-- Distance separation `4 ≤ ‖4 * j - 4 * k‖` between distinct disk centers. -/
theorem four_le_norm_center_sub {j k : ℕ} (hjk : j ≠ k) :
    (4 : ℝ) ≤ ‖(4 * (j : ℝ) : ℂ) - (4 * (k : ℝ) : ℂ)‖ := by
  have hre : ‖(4 * (j : ℝ) : ℂ) - (4 * (k : ℝ) : ℂ)‖ = 4 * |(j : ℝ) - k| := by
    rw [show (4 * (j : ℝ) : ℂ) - (4 * (k : ℝ) : ℂ) = ((4 * ((j : ℝ) - k) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hre]
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      rw [abs_of_pos (by linarith)]; linarith
  linarith

/-- If `‖z - 4 * j‖ < r` and `j ≠ k`, then `4 - r < ‖z - 4 * k‖`. -/
theorem sub_lt_norm_of_norm_sub_lt {z : ℂ} {j k : ℕ} {r : ℝ}
    (hjk : j ≠ k) (hz : ‖z - (4 * (j : ℝ) : ℂ)‖ < r) :
    4 - r < ‖z - (4 * (k : ℝ) : ℂ)‖ := by
  have h4 := four_le_norm_center_sub hjk
  have htri : ‖(4 * (j : ℝ) : ℂ) - (4 * (k : ℝ) : ℂ)‖ ≤
      ‖z - (4 * (j : ℝ) : ℂ)‖ + ‖z - (4 * (k : ℝ) : ℂ)‖ := by
    calc ‖(4 * (j : ℝ) : ℂ) - (4 * (k : ℝ) : ℂ)‖
        = ‖(z - (4 * (k : ℝ) : ℂ)) - (z - (4 * (j : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖z - (4 * (k : ℝ) : ℂ)‖ + ‖z - (4 * (j : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖z - (4 * (j : ℝ) : ℂ)‖ + ‖z - (4 * (k : ℝ) : ℂ)‖ := add_comm _ _
  linarith

/-- If `‖z - 4 * j‖ < 1` and `‖z - 4 * k‖ < 1`, then `j = k`. -/
theorem eq_of_norm_sub_lt_one {z : ℂ} {j k : ℕ}
    (hj : ‖z - (4 * (j : ℝ) : ℂ)‖ < 1) (hk : ‖z - (4 * (k : ℝ) : ℂ)‖ < 1) : j = k := by
  by_contra hne
  linarith [sub_lt_norm_of_norm_sub_lt hne hj]

/-- Complex coordinate of the left boundary point `4 * (2 * i) + (1 / 2) * u ∈ ∂D_{2i}`. -/
def seamLeftComplex (i : ℕ) (u : Circle) : ℂ :=
  (4 * ((2 * i : ℕ) : ℝ) : ℂ) + (1 / 2 : ℂ) * (u : ℂ)

theorem seamLeftComplex_def (i : ℕ) (u : Circle) :
    seamLeftComplex i u = (4 * ((2 * i : ℕ) : ℝ) : ℂ) + (1 / 2 : ℂ) * (u : ℂ) := rfl

/-- Complex coordinate of the right boundary point
`4 * (2 * i + 1) - (1 / 2) * star u ∈ ∂D_{2i+1}`. -/
def seamRightComplex (i : ℕ) (u : Circle) : ℂ :=
  (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) - (1 / 2 : ℂ) * star (u : ℂ)

theorem seamRightComplex_def (i : ℕ) (u : Circle) :
    seamRightComplex i u = (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) - (1 / 2 : ℂ) * star (u : ℂ) := rfl

/-- Left boundary point `4 * (2 * i) + (1 / 2) * u ∈ ∂D_{2i}` on `OnePoint ℂ`. -/
def seamLeftPt (i : ℕ) (u : Circle) : OnePoint ℂ :=
  (seamLeftComplex i u : OnePoint ℂ)

theorem seamLeftPt_def (i : ℕ) (u : Circle) :
    seamLeftPt i u = (seamLeftComplex i u : OnePoint ℂ) := rfl

/-- Right boundary point `4 * (2 * i + 1) - (1 / 2) * star u ∈ ∂D_{2i+1}` on `OnePoint ℂ`. -/
def seamRightPt (i : ℕ) (u : Circle) : OnePoint ℂ :=
  (seamRightComplex i u : OnePoint ℂ)

theorem seamRightPt_def (i : ℕ) (u : Circle) :
    seamRightPt i u = (seamRightComplex i u : OnePoint ℂ) := rfl

theorem norm_seamLeft_sub (i : ℕ) (u : Circle) :
    ‖seamLeftComplex i u - (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ = 1 / 2 := by
  unfold seamLeftComplex
  rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]
  norm_num

theorem norm_seamRight_sub (i : ℕ) (u : Circle) :
    ‖seamRightComplex i u - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ = 1 / 2 := by
  unfold seamRightComplex
  rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_star, Circle.norm_coe, mul_one]
  norm_num

theorem seamLeftPt_mem_handleDomain (g : ℕ) (i : Fin g) (u : Circle) :
    seamLeftPt i.1 u ∈ handleDomain g := by
  rw [seamLeftPt, coe_mem_handleDomain_iff]
  intro k
  by_cases hk : k.1 = 2 * i.1
  · rw [hk, norm_seamLeft_sub]
  · have hlt : ‖seamLeftComplex i.1 u - (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
      rw [norm_seamLeft_sub]; norm_num
    linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hk) hlt]

theorem seamRightPt_mem_handleDomain (g : ℕ) (i : Fin g) (u : Circle) :
    seamRightPt i.1 u ∈ handleDomain g := by
  rw [seamRightPt, coe_mem_handleDomain_iff]
  intro k
  by_cases hk : k.1 = 2 * i.1 + 1
  · rw [hk, norm_seamRight_sub]
  · have hlt : ‖seamRightComplex i.1 u - (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
      rw [norm_seamRight_sub]; norm_num
    linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hk) hlt]

theorem seamLeftPt_ne_seamRightPt (i j : ℕ) (u v : Circle) :
    seamLeftPt i u ≠ seamRightPt j v := by
  intro h
  have hc : seamLeftComplex i u = seamRightComplex j v := OnePoint.coe_eq_coe.mp h
  have h1 : ‖seamLeftComplex i u - (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ < 1 := by
    rw [norm_seamLeft_sub]; norm_num
  have h2 : ‖seamLeftComplex i u - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
    rw [hc, norm_seamRight_sub]; norm_num
  have := eq_of_norm_sub_lt_one h1 h2
  omega

theorem seamLeftPt_injective : Function.Injective (fun p : ℕ × Circle ↦ seamLeftPt p.1 p.2) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  have hc : seamLeftComplex i u = seamLeftComplex j v := OnePoint.coe_eq_coe.mp h
  have h1 : ‖seamLeftComplex i u - (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ < 1 := by
    rw [norm_seamLeft_sub]; norm_num
  have h2 : ‖seamLeftComplex i u - (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖ < 1 := by
    rw [hc, norm_seamLeft_sub]; norm_num
  have hij : i = j := by have := eq_of_norm_sub_lt_one h1 h2; omega
  subst hij
  unfold seamLeftComplex at hc
  have huv : (u : ℂ) = (v : ℂ) := by
    have hsub := congrArg (fun z : ℂ ↦ 2 * (z - (4 * ((2 * i : ℕ) : ℝ) : ℂ))) hc
    simpa [mul_sub, mul_add] using hsub
  exact Prod.ext rfl (Subtype.ext huv)

theorem seamRightPt_injective : Function.Injective (fun p : ℕ × Circle ↦ seamRightPt p.1 p.2) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  have hc : seamRightComplex i u = seamRightComplex j v := OnePoint.coe_eq_coe.mp h
  have h1 : ‖seamRightComplex i u - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
    rw [norm_seamRight_sub]; norm_num
  have h2 : ‖seamRightComplex i u - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖ < 1 := by
    rw [hc, norm_seamRight_sub]; norm_num
  have hij : i = j := by have := eq_of_norm_sub_lt_one h1 h2; omega
  subst hij
  unfold seamRightComplex at hc
  have huv : star (u : ℂ) = star (v : ℂ) := by
    have hsub := congrArg (fun z : ℂ ↦ -(2 * (z - (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)))) hc
    simpa [mul_sub, mul_add] using hsub
  exact Prod.ext rfl (Subtype.ext (star_injective huv))

/-- The pairwise boundary-gluing equivalence relation on `handleDomain g`: every equivalence class
is either a singleton (away from the boundary circles) or a glued pair
`{seamLeftPt i u, seamRightPt i u}` (`i : Fin g`, `u : Circle`). -/
def handleGluingRel (g : ℕ) (x y : handleDomain g) : Prop :=
  x = y ∨
    ∃ (i : Fin g) (u : Circle),
      (x.1 = seamLeftPt i.1 u ∧ y.1 = seamRightPt i.1 u) ∨
      (x.1 = seamRightPt i.1 u ∧ y.1 = seamLeftPt i.1 u)

/-- Equivalence proof for `handleGluingRel g`. -/
theorem equivalence_handleGluingRel (g : ℕ) : Equivalence (handleGluingRel g) where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (rfl | ⟨i, u, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, u, Or.inr ⟨hy, hx⟩⟩
    · exact Or.inr ⟨i, u, Or.inl ⟨hy, hx⟩⟩
  trans := by
    rintro x y z (rfl | ⟨i, u, hxy⟩) (rfl | ⟨j, v, hyz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, v, hyz⟩
    · exact Or.inr ⟨i, u, hxy⟩
    · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases hyz with ⟨hy', hz⟩ | ⟨hy', hz⟩
      · exact absurd (hy'.symm.trans hy) (seamLeftPt_ne_seamRightPt j.1 i.1 v u)
      · have hpair : (i.1, u) = (j.1, v) := seamRightPt_injective (hy.symm.trans hy')
        have hij : i.1 = j.1 := congrArg Prod.fst hpair
        have huv : u = v := congrArg Prod.snd hpair
        exact Or.inl (Subtype.ext (hx.trans (by rw [hij, huv, ← hz])))
      · have hpair : (i.1, u) = (j.1, v) := seamLeftPt_injective (hy.symm.trans hy')
        have hij : i.1 = j.1 := congrArg Prod.fst hpair
        have huv : u = v := congrArg Prod.snd hpair
        exact Or.inl (Subtype.ext (hx.trans (by rw [hij, huv, ← hz])))
      · exact absurd (hy.symm.trans hy') (seamLeftPt_ne_seamRightPt i.1 j.1 u v)

/-- The boundary-gluing setoid on `handleDomain g`. -/
def handleGluingSetoid (g : ℕ) : Setoid (handleDomain g) where
  r := handleGluingRel g
  iseqv := equivalence_handleGluingRel g

/-- The concrete closed orientable genus-$g$ handle surface `HandleSurface g`, obtained from the
$2g$-holed sphere `handleDomain g` by gluing `∂D_{2i}` to `∂D_{2i+1}` via `handleGluingSetoid g`. -/
def HandleSurface (g : ℕ) : Type :=
  Quotient (handleGluingSetoid g)

instance instTopologicalSpaceHandleSurface (g : ℕ) : TopologicalSpace (HandleSurface g) :=
  instTopologicalSpaceQuotient

/-- The quotient projection `handleDomain g → HandleSurface g`. -/
def handleQuot (g : ℕ) : handleDomain g → HandleSurface g :=
  Quotient.mk (handleGluingSetoid g)

theorem handleQuot_surjective (g : ℕ) : Function.Surjective (handleQuot g) :=
  Quotient.mk_surjective

theorem isQuotientMap_handleQuot (g : ℕ) : IsQuotientMap (handleQuot g) :=
  isQuotientMap_quotient_mk'

theorem continuous_handleQuot (g : ℕ) : Continuous (handleQuot g) :=
  continuous_quotient_mk'

theorem handleQuot_eq_iff {g : ℕ} {x y : handleDomain g} :
    handleQuot g x = handleQuot g y ↔ handleGluingRel g x y :=
  Quotient.eq'

theorem handleQuot_seam_glue (g : ℕ) (i : Fin g) (u : Circle) :
    handleQuot g ⟨seamLeftPt i.1 u, seamLeftPt_mem_handleDomain g i u⟩ =
      handleQuot g ⟨seamRightPt i.1 u, seamRightPt_mem_handleDomain g i u⟩ :=
  Quotient.sound (Or.inr ⟨i, u, Or.inl ⟨rfl, rfl⟩⟩)

instance instNonemptyHandleSurface (g : ℕ) : Nonempty (HandleSurface g) :=
  ⟨handleQuot g ⟨OnePoint.infty, infty_mem_handleDomain g⟩⟩

instance instCompactSpaceHandleSurface (g : ℕ) : CompactSpace (HandleSurface g) := by
  have : CompactSpace (handleDomain g) := isCompact_iff_compactSpace.mp (isCompact_handleDomain g)
  exact Quotient.compactSpace

/-- Any point of `handleDomain g` glued to a point in `handleComplDisks g` is equal to it. -/
theorem handleGluingRel_eq_of_mem_handleComplDisks {g : ℕ} {x y : handleDomain g}
    (hx : x.1 ∈ handleComplDisks g) (h : handleGluingRel g x y) : x = y := by
  rcases h with rfl | ⟨i, u, ⟨hxL, _⟩ | ⟨hxR, _⟩⟩
  · rfl
  · exfalso
    rw [hxL, seamLeftPt, coe_mem_handleComplDisks_iff] at hx
    have hlt := hx ⟨2 * i.1, by omega⟩
    change (1 / 2 : ℝ) < ‖seamLeftComplex i.1 u - (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ)‖ at hlt
    rw [norm_seamLeft_sub] at hlt; linarith
  · exfalso
    rw [hxR, seamRightPt, coe_mem_handleComplDisks_iff] at hx
    have hlt := hx ⟨2 * i.1 + 1, by omega⟩
    change (1 / 2 : ℝ) < ‖seamRightComplex i.1 u - (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ)‖ at hlt
    rw [norm_seamRight_sub] at hlt; linarith

end Model

/-! ### Section 2: Path-Connectedness of `handleComplDisks`, `handleDomain`, `HandleSurface` -/

section Connectivity

private lemma negTwo_mem_handleComplDisks (g : ℕ) :
    (((-2 : ℂ) : OnePoint ℂ)) ∈ handleComplDisks g := by
  rw [coe_mem_handleComplDisks_iff]; intro k
  have hre := Complex.abs_re_le_norm ((-2 : ℂ) - (4 * (k.1 : ℝ) : ℂ))
  simp only [sub_re, neg_re, re_ofNat, mul_re, ofReal_re, im_ofNat, ofReal_im, mul_zero,
    sub_zero] at hre
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
  rw [abs_of_neg (by linarith)] at hre; linarith

private lemma continuous_complex_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ (⟨f a, g a⟩ : ℂ)) := by
  have h : Continuous (fun a ↦ ((f a : ℝ) : ℂ) + ((g a : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hf).add
      ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  refine h.congr fun a ↦ Complex.ext ?_ ?_ <;> simp

private lemma joinedIn_handleComplDisks_negTwo (g : ℕ) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∈ handleComplDisks g) :
    JoinedIn (handleComplDisks g) ((z : OnePoint ℂ)) (((-2 : ℂ) : OnePoint ℂ)) := by
  have hz' := (coe_mem_handleComplDisks_iff g z).mp hz
  let sgn : ℝ := if 0 ≤ z.im then 1 else -1
  let y_target : ℝ := 2 * sgn
  have h1 : JoinedIn (handleComplDisks g) ((z : OnePoint ℂ))
      (((⟨z.re, y_target⟩ : ℂ) : OnePoint ℂ)) := by
    refine ⟨{ toFun := fun t ↦ (((⟨z.re, (1 - (t : ℝ)) * z.im + (t : ℝ) * y_target⟩ : ℂ) :
                  OnePoint ℂ))
              continuous_toFun := OnePoint.continuous_coe.comp
                (continuous_complex_mk continuous_const (by fun_prop))
              source' := by simp
              target' := by simp }, fun t ↦ ?_⟩
    change (((⟨z.re, (1 - (t : ℝ)) * z.im + (t : ℝ) * y_target⟩ : ℂ) : OnePoint ℂ)) ∈
      handleComplDisks g
    rw [coe_mem_handleComplDisks_iff]; intro k
    have hk := hz' k
    have him : |z.im| ≤ |(1 - (t : ℝ)) * z.im + (t : ℝ) * y_target| ∨
        1 < |(1 - (t : ℝ)) * z.im + (t : ℝ) * y_target| := by
      have ht0 := t.2.1; have ht1 := t.2.2
      dsimp only [y_target, sgn]
      split_ifs with h0
      · by_cases h2 : z.im ≤ 2
        · left; rw [abs_of_nonneg h0, abs_of_nonneg (by nlinarith)]; nlinarith
        · right; rw [abs_of_nonneg (by nlinarith)]; nlinarith
      · push Not at h0
        by_cases h2 : -2 ≤ z.im
        · left; rw [abs_of_neg h0, abs_of_neg (by nlinarith)]; nlinarith
        · right; rw [abs_of_neg (by nlinarith)]; nlinarith
    rcases him with hle | hgt
    · have hnorm_le : ‖z - (4 * (k.1 : ℝ) : ℂ)‖ ≤
          ‖(⟨z.re, (1 - (t : ℝ)) * z.im + (t : ℝ) * y_target⟩ : ℂ) - (4 * (k.1 : ℝ) : ℂ)‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, sub_im, mul_re, re_ofNat, ofReal_re, mul_im, im_ofNat, ofReal_im,
          mul_zero, zero_mul, add_zero, sub_zero]
        have hsq : z.im * z.im ≤ ((1 - (t : ℝ)) * z.im + (t : ℝ) * y_target) *
            ((1 - (t : ℝ)) * z.im + (t : ℝ) * y_target) := by
          nlinarith [sq_abs z.im, sq_abs ((1 - (t : ℝ)) * z.im + (t : ℝ) * y_target),
            abs_nonneg z.im]
        linarith
      linarith
    · have him_le := Complex.abs_im_le_norm
        ((⟨z.re, (1 - (t : ℝ)) * z.im + (t : ℝ) * y_target⟩ : ℂ) - (4 * (k.1 : ℝ) : ℂ))
      simp only [sub_im, mul_im, im_ofNat, ofReal_im, mul_zero, zero_mul, add_zero, sub_zero]
        at him_le
      linarith
  have h2 : JoinedIn (handleComplDisks g) (((⟨z.re, y_target⟩ : ℂ) : OnePoint ℂ))
      (((⟨-2, y_target⟩ : ℂ) : OnePoint ℂ)) := by
    refine ⟨{ toFun := fun t ↦ (((⟨(1 - (t : ℝ)) * z.re + (t : ℝ) * (-2), y_target⟩ : ℂ) :
                  OnePoint ℂ))
              continuous_toFun := OnePoint.continuous_coe.comp
                (continuous_complex_mk (by fun_prop) continuous_const)
              source' := by simp
              target' := by simp }, fun t ↦ ?_⟩
    change (((⟨(1 - (t : ℝ)) * z.re + (t : ℝ) * (-2), y_target⟩ : ℂ) : OnePoint ℂ)) ∈
      handleComplDisks g
    rw [coe_mem_handleComplDisks_iff]; intro k
    have him_le := Complex.abs_im_le_norm
      ((⟨(1 - (t : ℝ)) * z.re + (t : ℝ) * (-2), y_target⟩ : ℂ) - (4 * (k.1 : ℝ) : ℂ))
    simp only [sub_im, mul_im, im_ofNat, ofReal_im, mul_zero, zero_mul, add_zero, sub_zero]
      at him_le
    have hy : |y_target| = 2 := by dsimp only [y_target, sgn]; split_ifs <;> norm_num
    linarith
  have h3 : JoinedIn (handleComplDisks g) (((⟨-2, y_target⟩ : ℂ) : OnePoint ℂ))
      (((-2 : ℂ) : OnePoint ℂ)) := by
    refine ⟨{ toFun := fun t ↦ (((⟨-2, (1 - (t : ℝ)) * y_target⟩ : ℂ) : OnePoint ℂ))
              continuous_toFun := OnePoint.continuous_coe.comp
                (continuous_complex_mk continuous_const (by fun_prop))
              source' := by simp
              target' := by simp [Complex.ext_iff] }, fun t ↦ ?_⟩
    change (((⟨-2, (1 - (t : ℝ)) * y_target⟩ : ℂ) : OnePoint ℂ)) ∈ handleComplDisks g
    rw [coe_mem_handleComplDisks_iff]; intro k
    have hre_le := Complex.abs_re_le_norm
      ((⟨-2, (1 - (t : ℝ)) * y_target⟩ : ℂ) - (4 * (k.1 : ℝ) : ℂ))
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
      at hre_le
    have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
    rw [abs_of_neg (by linarith)] at hre_le; linarith
  exact (h1.trans h2).trans h3

private lemma joinedIn_handleComplDisks_infty_negTwo (g : ℕ) :
    JoinedIn (handleComplDisks g) (OnePoint.infty : OnePoint ℂ) (((-2 : ℂ) : OnePoint ℂ)) := by
  let γ : I → OnePoint ℂ := fun t ↦
    if t = 0 then OnePoint.infty else (((-2 - (1 - (t : ℝ)) / (t : ℝ) : ℝ) : ℂ) : OnePoint ℂ)
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]; intro t₀
    by_cases ht0 : t₀ = 0
    · subst ht0
      rw [ContinuousAt, show γ 0 = OnePoint.infty by simp [γ],
        OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨_, hKcomp⟩
      obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
      let M : ℝ := max R 1
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      have hU : {t : I | (t : ℝ) < 1 / (M + 1)} ∈ 𝓝 (0 : I) :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by
          change (0 : ℝ) < 1 / (M + 1); positivity)
      filter_upwards [hU] with t ht
      change (t : ℝ) < 1 / (M + 1) at ht
      by_cases hteq : t = 0
      · simp [γ, hteq]
      · simp only [γ, hteq, ↓reduceIte, mem_union, mem_image, mem_compl_iff, OnePoint.coe_eq_coe,
          exists_eq_right]
        left; intro hmem
        have hle := mem_closedBall_zero_iff.mp (hR hmem)
        rw [Complex.norm_real, Real.norm_eq_abs] at hle
        have htne : (t : ℝ) ≠ 0 := fun h ↦ hteq (Subtype.ext h)
        have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm htne)
        have hgt : M < (1 - (t : ℝ)) / (t : ℝ) := by
          rw [lt_div_iff₀ htpos]
          have : (t : ℝ) * (M + 1) < 1 := (lt_div_iff₀ (by positivity)).mp ht
          linarith
        rw [abs_of_neg (by linarith)] at hle
        linarith [le_max_left R 1]
    · have ht0' : (t₀ : ℝ) ≠ 0 := fun h ↦ ht0 (Subtype.ext h)
      have hg_cont : ContinuousAt
          (fun t : I ↦ (((-2 - (1 - (t : ℝ)) / (t : ℝ) : ℝ) : ℂ) : OnePoint ℂ)) t₀ :=
        OnePoint.continuous_coe.continuousAt.comp (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.sub ((continuousAt_const.sub continuous_subtype_val.continuousAt).div
            continuous_subtype_val.continuousAt ht0')))
      refine hg_cont.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds ht0) fun t ht ↦ ?_)
      have ht' : t ≠ 0 := ht
      simp [γ, ht']
  refine ⟨{ toFun := γ, continuous_toFun := hγ_cont, source' := by simp [γ],
            target' := by simp [γ] }, fun t ↦ ?_⟩
  change γ t ∈ handleComplDisks g
  by_cases ht0 : t = 0
  · simp [γ, ht0]
  · simp only [γ, ht0, ↓reduceIte, coe_mem_handleComplDisks_iff]; intro k
    have htne : (t : ℝ) ≠ 0 := fun h ↦ ht0 (Subtype.ext h)
    have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm htne)
    have hdiv : 0 ≤ (1 - (t : ℝ)) / (t : ℝ) := div_nonneg (sub_nonneg.mpr t.2.2) htpos.le
    have hre := Complex.abs_re_le_norm
      ((((-2 - (1 - (t : ℝ)) / (t : ℝ) : ℝ) : ℂ)) - (4 * (k.1 : ℝ) : ℂ))
    simp only [sub_re, ofReal_re, mul_re, re_ofNat, im_ofNat, ofReal_im, mul_zero, sub_zero] at hre
    have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
    rw [abs_of_neg (by linarith)] at hre; linarith

theorem isPathConnected_handleComplDisks (g : ℕ) : IsPathConnected (handleComplDisks g) := by
  refine ⟨((-2 : ℂ) : OnePoint ℂ), negTwo_mem_handleComplDisks g, fun x hx ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty => exact (joinedIn_handleComplDisks_infty_negTwo g).symm
  | coe z => exact (joinedIn_handleComplDisks_negTwo g hx).symm

theorem isPathConnected_handleDomain (g : ℕ) : IsPathConnected (handleDomain g) := by
  refine ⟨((-2 : ℂ) : OnePoint ℂ),
    handleComplDisks_subset_handleDomain g (negTwo_mem_handleComplDisks g), fun x hx ↦ ?_⟩
  by_cases hxc : x ∈ handleComplDisks g
  · induction x using OnePoint.rec with
    | infty =>
      exact (joinedIn_handleComplDisks_infty_negTwo g).symm.mono
        (handleComplDisks_subset_handleDomain g)
    | coe z =>
      exact (joinedIn_handleComplDisks_negTwo g hxc).symm.mono
        (handleComplDisks_subset_handleDomain g)
  · induction x using OnePoint.rec with
    | infty => exact absurd (infty_mem_handleComplDisks g) hxc
    | coe z =>
      have hdom := (coe_mem_handleDomain_iff g z).mp hx
      have hnot : ¬ ∀ k : Fin (2 * g), (1 / 2 : ℝ) < ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := by
        rwa [← coe_mem_handleComplDisks_iff]
      push Not at hnot
      obtain ⟨k₀, hk₀⟩ := hnot
      have hnorm : ‖z - (4 * (k₀.1 : ℝ) : ℂ)‖ = 1 / 2 := le_antisymm hk₀ (hdom k₀)
      let w : ℂ := (4 * (k₀.1 : ℝ) : ℂ) + (3 / 2 : ℂ) * (z - (4 * (k₀.1 : ℝ) : ℂ))
      have hw_norm : ‖w - (4 * (k₀.1 : ℝ) : ℂ)‖ = 3 / 4 := by
        dsimp only [w]; rw [add_sub_cancel_left, norm_mul, hnorm]; norm_num
      have hw_mem : (w : OnePoint ℂ) ∈ handleComplDisks g := by
        rw [coe_mem_handleComplDisks_iff]; intro k
        by_cases hk : k.1 = k₀.1
        · rw [hk, hw_norm]; norm_num
        · linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hk)
            (show ‖w - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1 by rw [hw_norm]; norm_num)]
      have hseg : JoinedIn (handleDomain g) (w : OnePoint ℂ) (z : OnePoint ℂ) := by
        refine ⟨{ toFun := fun t ↦ ((((4 * (k₀.1 : ℝ) : ℂ) +
                      ((3 / 2 - (t : ℝ) / 2 : ℝ) : ℂ) * (z - (4 * (k₀.1 : ℝ) : ℂ)) : ℂ) :
                      OnePoint ℂ))
                  continuous_toFun := OnePoint.continuous_coe.comp (by fun_prop)
                  source' := by simp [w]
                  target' := by simp; ring }, fun t ↦ ?_⟩
        change ((((4 * (k₀.1 : ℝ) : ℂ) +
          ((3 / 2 - (t : ℝ) / 2 : ℝ) : ℂ) * (z - (4 * (k₀.1 : ℝ) : ℂ)) : ℂ) : OnePoint ℂ)) ∈
          handleDomain g
        rw [coe_mem_handleDomain_iff]; intro k
        have ht0 := t.2.1; have ht1 := t.2.2
        have hrad : ‖((4 * (k₀.1 : ℝ) : ℂ) + ((3 / 2 - (t : ℝ) / 2 : ℝ) : ℂ) *
            (z - (4 * (k₀.1 : ℝ) : ℂ))) - (4 * (k₀.1 : ℝ) : ℂ)‖ =
            (3 / 2 - (t : ℝ) / 2) * (1 / 2) := by
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), hnorm]
        by_cases hk : k.1 = k₀.1
        · rw [hk, hrad]; linarith
        · linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hk)
            (show ‖_ - (4 * (k₀.1 : ℝ) : ℂ)‖ < 1 by rw [hrad]; linarith)]
      exact (((joinedIn_handleComplDisks_negTwo g hw_mem).symm).mono
        (handleComplDisks_subset_handleDomain g)).trans hseg

instance instPathConnectedSpaceHandleSurface (g : ℕ) : PathConnectedSpace (HandleSurface g) := by
  have hpc : IsPathConnected (Set.univ : Set (handleDomain g)) := by
    have h := isPathConnected_handleDomain g
    refine ⟨⟨_, h.nonempty.some_mem⟩, trivial, fun y _ ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := h.joinedIn _ h.nonempty.some_mem y.1 y.2
    exact ⟨{ toFun := fun t ↦ ⟨γ t, hγ t⟩
             continuous_toFun := γ.continuous.subtype_mk hγ
             source' := Subtype.ext γ.source
             target' := Subtype.ext γ.target }, fun _ ↦ trivial⟩
  refine pathConnectedSpace_iff_univ.mpr ?_
  rw [← (handleQuot_surjective g).range_eq, ← Set.image_univ]
  exact hpc.image (continuous_handleQuot g)

end Connectivity

end TopologicalSpace
