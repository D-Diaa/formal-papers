module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceChartTools
public import PaperLib.Topology.SurfaceMappingClass.SurfaceSphereAvoid
public import PaperLib.Topology.SurfaceMappingClass.PlanarShortcut

import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Shortcutted Chart Jordan Curves and Crosscut Splitting on Surfaces

This module prepares the geometric cut needed to extend a `SurfaceDiskPatch` across a coordinate
chart `φ : V ≃ₜ ball (0 : ℂ) 3`:

1. `isPathConnected_ball_one_sdiff_closedBall_zero`: `ball (1 : ℂ) δ \ closedBall (0 : ℂ) 1` is
   path-connected for `0 < δ < 1` (used for local one-sidedness near boundary edges).
2. `exists_annulus_avoid_finset`: finds a closed annulus `Icc r₁ r₂ ⊆ Ioo 1 2` avoiding any finite
   set of radii.
3. `exists_circle_compl_arcs_of_disjoint_closed_connected`: decomposes the complement of finitely
   many pairwise-disjoint nonempty closed connected subsets of `Circle` (with union neither empty,
   singleton, nor all of `Circle`) into finitely many open simple arcs with distinct endpoints.
4. `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_shortcut_chart_jordan`: constructs a
   shortcutted Jordan curve `J ⊆ ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1` enclosing `closedBall 0 1`
   and refines `P` to `P'` (preserving `P.carrier`) so `P'` has no cell interior crossing `φ⁻¹(J)`
   and `J \ φ(P'.graph.locus ∩ V)` is a finite disjoint union of exterior open arcs.
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 1. Local Exterior Half-Disk Connectivity and Vertex-Avoiding Annuli -/

/-- For `0 < δ < 1`, the exterior lens `ball (1 : ℂ) δ \ closedBall (0 : ℂ) 1` is path-connected. -/
theorem isPathConnected_ball_one_sdiff_closedBall_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsPathConnected (ball (1 : ℂ) δ \ closedBall (0 : ℂ) 1) := by
  let x₀ : ℂ := ((1 + δ / 2 : ℝ) : ℂ)
  have hx₀ : x₀ ∈ ball (1 : ℂ) δ \ closedBall (0 : ℂ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have hsub : x₀ - 1 = ((δ / 2 : ℝ) : ℂ) := by dsimp [x₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ0).le]
      exact half_lt_self hδ0
    · rw [mem_closedBall_zero_iff, not_le, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
  refine ⟨x₀, hx₀, fun z ⟨hzB, hzC⟩ ↦ ?_⟩
  have hzr : 1 < ‖z‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hzC)
  have hz_dist : ‖z - 1‖ < δ := by simpa [mem_ball, dist_eq_norm] using hzB
  have hzr_lt : ‖z‖ < 1 + δ := by
    have htri := norm_add_le (z - 1) 1
    rw [sub_add_cancel, norm_one] at htri; linarith
  have hz_re_pos : 0 < z.re := by
    have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
      have := Complex.abs_re_le_norm (z - 1); simpa using this
    linarith [(abs_le.mp (h1.trans hz_dist.le)).1]
  have hz_arg_abs : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re_pos)
  -- Step 1: Rotate `z` at fixed radius `‖z‖` down to the positive real axis `((‖z‖ : ℝ) : ℂ)`.
  let θ : ℝ := Complex.arg z
  have h1 : JoinedIn (ball (1 : ℂ) δ \ closedBall (0 : ℂ) 1) z ((‖z‖ : ℝ) : ℂ) := by
    refine ⟨{ toFun := fun t ↦ ((‖z‖ : ℝ) : ℂ) * Complex.exp (((1 - t.1) * θ : ℝ) * Complex.I)
              continuous_toFun := continuous_const.mul (Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.comp
                  ((continuous_const.sub continuous_subtype_val).mul continuous_const)).mul
                  continuous_const))
              source' := by
                change ((‖z‖ : ℝ) : ℂ) * Complex.exp (((1 - 0) * θ : ℝ) * Complex.I) = z
                rw [sub_zero, one_mul]; exact Complex.norm_mul_exp_arg_mul_I z
              target' := by
                change ((‖z‖ : ℝ) : ℂ) * Complex.exp (((1 - 1) * θ : ℝ) * Complex.I) = _
                simp }, fun t ↦ ?_⟩
    let α : ℝ := (1 - t.1) * θ
    let w : ℂ := ((‖z‖ : ℝ) : ℂ) * Complex.exp ((α : ℝ) * Complex.I)
    have hwn : ‖w‖ = ‖z‖ := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcos_le : Real.cos θ ≤ Real.cos α := by
      rw [← Real.cos_abs θ, ← Real.cos_abs α]
      have hα_abs : |α| ≤ |θ| := by
        dsimp [α]; rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
        exact mul_le_of_le_one_left (abs_nonneg θ) (by linarith [t.2.1])
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg α, hα_abs.trans (hz_arg_abs.le.trans (by linarith [Real.pi_pos]))⟩
        ⟨abs_nonneg θ, hz_arg_abs.le.trans (by linarith [Real.pi_pos])⟩ hα_abs
    have hw_sq : ‖w - 1‖ ^ 2 ≤ ‖z - 1‖ ^ 2 := by
      have hre_w : w.re = ‖z‖ * Real.cos α := by
        dsimp [w]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          zero_mul, sub_zero]
      have hre_z : z.re = ‖z‖ * Real.cos θ := by
        have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          zero_mul, sub_zero] at h
        exact h.symm
      have hns : ∀ u : ℂ, ‖u - 1‖ ^ 2 = ‖u‖ ^ 2 - 2 * u.re + 1 := fun u ↦ by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        ring
      rw [hns w, hns z, hwn, hre_w, hre_z]
      nlinarith [norm_nonneg z]
    refine ⟨?_, ?_⟩
    · change dist w 1 < δ
      rw [dist_eq_norm]
      have hlt : ‖w - 1‖ ^ 2 < δ ^ 2 := lt_of_le_of_lt hw_sq (by nlinarith [norm_nonneg (z - 1)])
      nlinarith [norm_nonneg (w - 1)]
    · rw [mem_closedBall_zero_iff, not_le]; change 1 < ‖w‖; rw [hwn]; exact hzr
  -- Step 2: Walk radially along the real interval `(1, 1 + δ)` from `‖z‖` to `1 + δ / 2`.
  have h2 : JoinedIn (ball (1 : ℂ) δ \ closedBall (0 : ℂ) 1) ((‖z‖ : ℝ) : ℂ) x₀ := by
    refine ⟨{ toFun := fun t ↦ ((((1 - t.1) * ‖z‖ + t.1 * (1 + δ / 2)) : ℝ) : ℂ)
              continuous_toFun := Complex.continuous_ofReal.comp
                (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                  (continuous_subtype_val.mul continuous_const))
              source' := by simp
              target' := by simp [x₀] }, fun t ↦ ?_⟩
    let s : ℝ := (1 - t.1) * ‖z‖ + t.1 * (1 + δ / 2)
    have hs_gt : 1 < s := by
      dsimp [s]
      have h1 : (1 - t.1) * 1 ≤ (1 - t.1) * ‖z‖ :=
        mul_le_mul_of_nonneg_left hzr.le (sub_nonneg.mpr t.2.2)
      have h2 : t.1 * 1 ≤ t.1 * (1 + δ / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) t.2.1
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · rw [← ht0]; linarith
      · have h2' : t.1 * 1 < t.1 * (1 + δ / 2) := mul_lt_mul_of_pos_left (by linarith) ht0
        linarith
    have hs_lt : s < 1 + δ := by
      dsimp [s]
      have h1 : (1 - t.1) * ‖z‖ ≤ (1 - t.1) * (1 + δ) :=
        mul_le_mul_of_nonneg_left hzr_lt.le (sub_nonneg.mpr t.2.2)
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · rw [← ht0]; linarith
      · have h2' : t.1 * (1 + δ / 2) < t.1 * (1 + δ) :=
          mul_lt_mul_of_pos_left (by linarith) ht0
        linarith
    refine ⟨?_, ?_⟩
    · change dist ((s : ℝ) : ℂ) 1 < δ
      rw [dist_eq_norm, show ((s : ℝ) : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [mem_closedBall_zero_iff, not_le]; change 1 < ‖((s : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hs_gt
  exact (h1.trans h2).symm

/-- Given any finite set of real numbers `F`, there exists a closed annulus `Icc r₁ r₂ ⊆ Ioo 1 2`
with `r₁ < r < r₂` completely disjoint from `F`. -/
theorem exists_annulus_avoid_finset (F : Finset ℝ) :
    ∃ r₁ r r₂ : ℝ, 1 < r₁ ∧ r₁ < r ∧ r < r₂ ∧ r₂ < 2 ∧ ∀ x ∈ F, x ∉ Icc r₁ r₂ := by
  have hinf : (Ioo (1 : ℝ) 2 \ (F : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite (by norm_num : (1 : ℝ) < 2)).sdiff F.finite_toSet).nonempty
  obtain ⟨r, ⟨hr1, hr2⟩, hrF⟩ := hinf
  have hopen : IsOpen (Ioo (1 : ℝ) 2 \ (F : Set ℝ)) :=
    isOpen_Ioo.sdiff F.finite_toSet.isClosed
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen r ⟨⟨hr1, hr2⟩, hrF⟩
  refine ⟨r - ε / 2, r, r + ε / 2, ?_, by linarith, by linarith, ?_, fun x hxF hxI ↦ ?_⟩
  · have hmem : r - ε / 2 ∈ ball r ε := by
      rw [mem_ball, Real.dist_eq, show r - ε / 2 - r = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε_pos)]
      exact half_lt_self hε_pos
    exact (hε_sub hmem).1.1
  · have hmem : r + ε / 2 ∈ ball r ε := by
      rw [mem_ball, Real.dist_eq, show r + ε / 2 - r = ε / 2 by ring,
        abs_of_pos (half_pos hε_pos)]
      exact half_lt_self hε_pos
    exact (hε_sub hmem).1.2
  · have hmem : x ∈ ball r ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    exact (hε_sub hmem).2 hxF

/-! ### 2. Complementary Arcs of Disjoint Closed Connected Subsets of `Circle` -/

/-- Given `N > 0` pairwise-disjoint nonempty closed connected subsets `A : Fin N → Set Circle`
whose union avoids some point `x₀ ∈ Circle` and contains at least two distinct points, the
complement `(⋃ i, A i)ᶜ` decomposes into `N` pairwise-disjoint open simple arcs `β j '' Ioo 0 1`
with distinct endpoints lying in `⋃ i, A i`. -/
theorem exists_circle_compl_arcs_of_disjoint_closed_connected {N : ℕ} (hN : 0 < N)
    (A : Fin N → Set Circle)
    (hA_ne : ∀ i, (A i).Nonempty)
    (hA_cl : ∀ i, IsClosed (A i))
    (hA_conn : ∀ i, IsPreconnected (A i))
    (hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    {x₀ : Circle} (hx₀ : x₀ ∉ ⋃ i, A i)
    (htwo : ∃ p ∈ ⋃ i, A i, ∃ q ∈ ⋃ i, A i, p ≠ q) :
    ∃ (a b : Fin N → Circle) (β : ∀ i : Fin N, Path (a i) (b i)),
      (∀ i, a i ∈ ⋃ j, A j) ∧
      (∀ i, b i ∈ ⋃ j, A j) ∧
      (∀ i, a i ≠ b i) ∧
      (∀ i, Injective (β i)) ∧
      ((⋃ j, A j)ᶜ = ⋃ i : Fin N, β i '' Ioo (0 : I) 1) ∧
      Pairwise (fun i j ↦ Disjoint (β i '' Ioo (0 : I) 1) (β j '' Ioo (0 : I) 1)) := by
  -- Parametrize `Circle \ {x₀}` homeomorphically by `Ioo 0 (2π)` via `θ ↦ x₀ * Circle.exp θ`.
  let g : ℝ → Circle := fun θ ↦ x₀ * Circle.exp θ
  have hg_cont : Continuous g := continuous_const.mul Circle.exp.continuous
  have hg_injOn : InjOn g (Ioo (0 : ℝ) (2 * Real.pi)) := fun θ₁ h₁ θ₂ h₂ hEq ↦ by
    have h1 : Circle.exp θ₁ = Circle.exp θ₂ := mul_left_cancel hEq
    have h2 : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
        show Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) from
          congrArg Subtype.val h1, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2
    have hreal : θ₁ - θ₂ = k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at this
      linarith
    have hlt1 : (k : ℝ) < (1 : ℤ) := by push_cast; nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, Real.pi_pos]
    have hgt1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, Real.pi_pos]
    have hk0 : k = 0 := by
      have h1' : k < 1 := Int.cast_lt.mp hlt1
      have h2' : -1 < k := Int.cast_lt.mp hgt1
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hreal; linarith
  have hg_surj : ∀ z : Circle, z ≠ x₀ → ∃ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), g θ = z := fun z hne ↦ by
    let u : Circle := x₀⁻¹ * z
    have hu_ne : u ≠ 1 := fun h1 ↦ hne (by
      have := congrArg (x₀ * ·) h1; simpa [u] using this)
    let α : ℝ := Complex.arg (u : ℂ)
    have hu_exp : Circle.exp α = u := Subtype.ext (by
      change Complex.exp (α * Complex.I) = (u : ℂ)
      have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
      have hn : ‖(u : ℂ)‖ = 1 := by simp [u]
      rwa [hn, Complex.ofReal_one, one_mul] at h)
    rcases lt_trichotomy α 0 with hlt | heq | hgt
    · refine ⟨α + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg (u : ℂ)], by linarith⟩, ?_⟩
      have hexp : Circle.exp (α + 2 * Real.pi) = Circle.exp α := Subtype.ext (by
        change Complex.exp (((α + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (α * Complex.I)
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.exp_two_pi_mul_I, mul_one])
      simp [g, hexp, hu_exp, u]
    · exfalso; apply hu_ne; rw [← hu_exp, heq]; exact Subtype.ext (by simp)
    · refine ⟨α, ⟨hgt, by linarith [Complex.arg_le_pi (u : ℂ), Real.pi_pos]⟩, ?_⟩
      simp [g, hu_exp, u]
  have hg_period : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ := fun θ ↦ by
    dsimp [g]; congr 1; apply Subtype.ext
    change Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (θ * Complex.I)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one]
  have hg2 : g (2 * Real.pi) = x₀ := by
    have h := hg_period 0
    rw [zero_add] at h
    exact h.trans (by simp [g])
  -- Pull back each `A i` into a closed interval `Icc (l i) (u i) ⊆ Ioo 0 (2π)`.
  let B : Fin N → Set ℝ := fun i ↦ Ioo (0 : ℝ) (2 * Real.pi) ∩ g ⁻¹' A i
  have hB_img : ∀ i, g '' B i = A i := fun i ↦ by
    ext z; constructor
    · rintro ⟨θ, ⟨_, hθ⟩, rfl⟩; exact hθ
    · intro hz
      have hne : z ≠ x₀ := fun hEq ↦ hx₀ (mem_iUnion.mpr ⟨i, hEq ▸ hz⟩)
      obtain ⟨θ, hθ, rfl⟩ := hg_surj z hne
      exact ⟨θ, ⟨hθ, hz⟩, rfl⟩
  have hB_ne : ∀ i, (B i).Nonempty := fun i ↦ by
    obtain ⟨z, hz⟩ := hA_ne i
    obtain ⟨θ, hθ, rfl⟩ := (hB_img i).symm.subset hz
    exact ⟨θ, hθ⟩
  have hB_comp : ∀ i, IsCompact (B i) := fun i ↦ by
    -- `B i` is closed in the compact interval `Icc 0 (2π)`.
    have hclosed : IsClosed (Icc (0 : ℝ) (2 * Real.pi) ∩ g ⁻¹' A i) :=
      isClosed_Icc.inter ((hA_cl i).preimage hg_cont)
    have hEq : B i = Icc (0 : ℝ) (2 * Real.pi) ∩ g ⁻¹' A i := by
      ext θ; constructor
      · rintro ⟨hIoo, hA⟩; exact ⟨Ioo_subset_Icc_self hIoo, hA⟩
      · rintro ⟨⟨h0, h2⟩, hA⟩
        refine ⟨⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h2 ?_⟩, hA⟩
        · rintro rfl; exact hx₀ (mem_iUnion.mpr ⟨i, by simpa [g] using hA⟩)
        · rintro rfl; exact hx₀ (mem_iUnion.mpr ⟨i, hg2 ▸ hA⟩)
    rw [hEq]
    exact isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hB_conn : ∀ i, IsPreconnected (B i) := fun i ↦ by
    -- `g` restricts to an embedding `B i → Circle` since `B i` is compact and `g` is injective.
    have hemb : Topology.IsInducing (fun θ : B i ↦ g θ.1) := by
      have hcomp : CompactSpace (B i) := isCompact_iff_compactSpace.mp (hB_comp i)
      exact (hg_cont.comp continuous_subtype_val).isClosedEmbedding
        (fun θ₁ θ₂ h ↦ Subtype.ext (hg_injOn θ₁.2.1 θ₂.2.1 h)) |>.isInducing
    have hpre_sub : IsPreconnected (univ : Set (B i)) := by
      rw [← hemb.isPreconnected_image (s := univ)]
      have himg : (fun θ : B i ↦ g θ.1) '' univ = A i := by
        rw [← hB_img i]; ext z; simp [mem_image]
      rw [himg]; exact hA_conn i
    have himg2 : (Subtype.val : B i → ℝ) '' univ = B i := by simp
    rw [← himg2]
    exact hpre_sub.image _ continuous_subtype_val.continuousOn
  have hB_Icc : ∀ i, ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u < 2 * Real.pi ∧ B i = Icc l u := fun i ↦ by
    obtain ⟨l, hl_mem, hl_min⟩ := (hB_comp i).exists_isMinOn (hB_ne i) continuousOn_id
    obtain ⟨u, hu_mem, hu_max⟩ := (hB_comp i).exists_isMaxOn (hB_ne i) continuousOn_id
    refine ⟨l, u, hl_mem.1.1, hl_min hu_mem, hu_mem.1.2,
      Subset.antisymm (fun θ hθ ↦ ⟨hl_min hθ, hu_max hθ⟩)
        ((hB_conn i).Icc_subset hl_mem hu_mem)⟩
  choose l₀ u₀ hl₀_pos hl₀_le hu₀_lt hB_eq using hB_Icc
  -- Sort the `N` intervals by left endpoint `l₀`.
  let perm : Equiv.Perm (Fin N) := Tuple.sort l₀
  let l : Fin N → ℝ := l₀ ∘ perm
  let u : Fin N → ℝ := u₀ ∘ perm
  have hl_mono : Monotone l := Tuple.monotone_sort l₀
  have hlu_disj : ∀ i j : Fin N, i < j → u i < l j := fun i j hij ↦ by
    by_contra hnot; push Not at hnot
    have hlj_in_i : l j ∈ B (perm i) := by rw [hB_eq]; exact ⟨hl_mono hij.le, hnot⟩
    have hlj_in_j : l j ∈ B (perm j) := by rw [hB_eq]; exact ⟨le_rfl, hl₀_le (perm j)⟩
    exact disjoint_left.mp (hA_disj (perm.injective.ne hij.ne)) hlj_in_i.2 hlj_in_j.2
  have h0_lt_l : ∀ i, 0 < l i := fun i ↦ hl₀_pos (perm i)
  have hl_le_u : ∀ i, l i ≤ u i := fun i ↦ hl₀_le (perm i)
  have hu_lt_2pi : ∀ i, u i < 2 * Real.pi := fun i ↦ hu₀_lt (perm i)
  have hlast_gt_first : l ⟨0, hN⟩ < u ⟨N - 1, Nat.sub_lt hN one_pos⟩ := by
    by_cases hN1 : N = 1
    · rcases eq_or_lt_of_le (hl_le_u ⟨0, hN⟩) with heq | hlt
      · exfalso
        obtain ⟨p, hp, q, hq, hpq⟩ := htwo
        obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
        obtain ⟨j, hqj⟩ := mem_iUnion.mp hq
        have hi0 : i = perm ⟨0, hN⟩ := Fin.ext (by omega)
        have hj0 : j = perm ⟨0, hN⟩ := Fin.ext (by omega)
        obtain ⟨θ₁, hθ₁, rfl⟩ := (hB_img i).symm.subset hpi
        obtain ⟨θ₂, hθ₂, rfl⟩ := (hB_img j).symm.subset hqj
        rw [hi0, hB_eq] at hθ₁; rw [hj0, hB_eq] at hθ₂
        change θ₁ ∈ Icc (l ⟨0, hN⟩) (u ⟨0, hN⟩) at hθ₁
        change θ₂ ∈ Icc (l ⟨0, hN⟩) (u ⟨0, hN⟩) at hθ₂
        have hEq : θ₁ = θ₂ := by linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, heq]
        exact hpq (congrArg g hEq)
      · have h0eq : (⟨N - 1, Nat.sub_lt hN one_pos⟩ : Fin N) = ⟨0, hN⟩ := Fin.ext (by omega)
        rwa [h0eq]
    · have h0lt : (⟨0, hN⟩ : Fin N) < ⟨N - 1, Nat.sub_lt hN one_pos⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      exact lt_of_le_of_lt (hl_le_u ⟨0, hN⟩) (lt_of_lt_of_le (hlu_disj _ _ h0lt) (hl_le_u _))
  -- Define the `N` complementary open arcs `(u i, nxt i)` where `nxt i = l (i+1)` or `l 0 + 2π`.
  let nxt : Fin N → ℝ := fun i ↦
    if h : i.1 + 1 < N then l ⟨i.1 + 1, h⟩ else l ⟨0, hN⟩ + 2 * Real.pi
  have hu_lt_nxt : ∀ i : Fin N, u i < nxt i := fun i ↦ by
    dsimp [nxt]; split_ifs with h
    · exact hlu_disj i ⟨i.1 + 1, h⟩ (Nat.lt_succ_self i.1)
    · linarith [hu_lt_2pi i, h0_lt_l ⟨0, hN⟩]
  have hnxt_sub_lt : ∀ i : Fin N, nxt i - u i < 2 * Real.pi := fun i ↦ by
    dsimp [nxt]; split_ifs with h
    · linarith [h0_lt_l i, hl_le_u i, hl_le_u ⟨i.1 + 1, h⟩, hu_lt_2pi ⟨i.1 + 1, h⟩]
    · have hi_last : i = ⟨N - 1, Nat.sub_lt hN one_pos⟩ :=
        Fin.ext (by change i.1 = N - 1; have := i.2; omega)
      rw [hi_last]; linarith [hlast_gt_first]
  let a : Fin N → Circle := fun i ↦ g (u i)
  let b : Fin N → Circle := fun i ↦ g (nxt i)
  let β : ∀ i : Fin N, Path (a i) (b i) := fun i ↦
    { toFun := fun t ↦ g ((1 - t.1) * u i + t.1 * nxt i)
      continuous_toFun := hg_cont.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))
      source' := by simp [a]
      target' := by simp [b] }
  have hβ_inj : ∀ i, Injective (β i) := fun i s t hEq ↦ by
    let θ₁ := (1 - s.1) * u i + s.1 * nxt i
    let θ₂ := (1 - t.1) * u i + t.1 * nxt i
    have hdiff_abs : |θ₁ - θ₂| < 2 * Real.pi := by
      have hsub : θ₁ - θ₂ = (s.1 - t.1) * (nxt i - u i) := by dsimp [θ₁, θ₂]; ring
      rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr (hu_lt_nxt i))]
      have hst : |s.1 - t.1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
      have hmul : |s.1 - t.1| * (nxt i - u i) ≤ 1 * (nxt i - u i) :=
        mul_le_mul_of_nonneg_right hst (sub_pos.mpr (hu_lt_nxt i)).le
      linarith [hnxt_sub_lt i]
    have h1 : Circle.exp θ₁ = Circle.exp θ₂ := mul_left_cancel hEq
    have h2 : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
        show Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) from
          congrArg Subtype.val h1, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2
    have hreal : θ₁ - θ₂ = k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at this
      linarith
    have hlt1 : (k : ℝ) < (1 : ℤ) := by
      push_cast; nlinarith [(abs_lt.mp hdiff_abs).2, Real.pi_pos]
    have hgt1 : ((-1 : ℤ) : ℝ) < k := by
      push_cast; nlinarith [(abs_lt.mp hdiff_abs).1, Real.pi_pos]
    have hk0 : k = 0 := by
      have h1' : k < 1 := Int.cast_lt.mp hlt1
      have h2' : -1 < k := Int.cast_lt.mp hgt1
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hreal
    have hsub : (s.1 - t.1) * (nxt i - u i) = 0 := by dsimp [θ₁, θ₂] at hreal; linarith
    have : s.1 - t.1 = 0 := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (hu_lt_nxt i).ne')
    exact Subtype.ext (by linarith)
  have hβ_img : ∀ i : Fin N, β i '' Ioo (0 : I) 1 = g '' Ioo (u i) (nxt i) := fun i ↦ by
    ext z; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h0 : (0 : ℝ) < t.1 := ht0; have h1 : t.1 < 1 := ht1
      refine ⟨(1 - t.1) * u i + t.1 * nxt i,
        ⟨by nlinarith [hu_lt_nxt i], by nlinarith [hu_lt_nxt i]⟩, rfl⟩
    · rintro ⟨θ, ⟨hlo, hhi⟩, rfl⟩
      let t : I := ⟨(θ - u i) / (nxt i - u i),
        div_nonneg (by linarith) (by linarith [hu_lt_nxt i]),
        (div_le_one (by linarith [hu_lt_nxt i])).mpr (by linarith)⟩
      refine ⟨t, ⟨show (0 : ℝ) < t.1 from div_pos (by linarith) (by linarith [hu_lt_nxt i]),
        show t.1 < 1 from (div_lt_one (by linarith [hu_lt_nxt i])).mpr (by linarith)⟩, ?_⟩
      change g ((1 - (θ - u i) / (nxt i - u i)) * u i + ((θ - u i) / (nxt i - u i)) * nxt i) = g θ
      congr 1; field_simp [(sub_pos.mpr (hu_lt_nxt i)).ne']; ring
  -- Helper: classify any `θ ∈ Ioo (u i) (nxt i)` modulo `2π` into `Ioo 0 (2π)` or `{2π}`.
  have hnot_A : ∀ i : Fin N, ∀ θ ∈ Ioo (u i) (nxt i), g θ ∉ ⋃ j, A j := fun i θ ⟨hlo, hhi⟩ hmem ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    let k : Fin N := perm.symm j
    have hpk : perm k = j := perm.apply_symm_apply j
    rw [← hpk] at hj
    dsimp [nxt] at hhi
    split_ifs at hhi with hi
    · have hθ_Ioo : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [h0_lt_l i, hl_le_u i],
          by linarith [hl_le_u ⟨i.1 + 1, hi⟩, hu_lt_2pi ⟨i.1 + 1, hi⟩]⟩
      have hθ_B : θ ∈ Icc (l k) (u k) := by
        have h : θ ∈ B (perm k) := ⟨hθ_Ioo, hj⟩; rwa [hB_eq] at h
      rcases le_or_gt k.1 i.1 with hle | hgt
      · rcases eq_or_lt_of_le hle with hEq | hlt
        · have : k = i := Fin.ext hEq; subst this; linarith [hθ_B.2]
        · have : u k < l i := hlu_disj k i hlt; linarith [hθ_B.2, hl_le_u i]
      · have hge : (⟨i.1 + 1, hi⟩ : Fin N) ≤ k := hgt
        have : l ⟨i.1 + 1, hi⟩ ≤ l k := hl_mono hge
        linarith [hθ_B.1]
    · rcases lt_trichotomy θ (2 * Real.pi) with hlt2 | heq2 | hgt2
      · have hθ_Ioo : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨by linarith [h0_lt_l i, hl_le_u i], hlt2⟩
        have hθ_B : θ ∈ Icc (l k) (u k) := by
          have h : θ ∈ B (perm k) := ⟨hθ_Ioo, hj⟩; rwa [hB_eq] at h
        have hi_last : i = ⟨N - 1, Nat.sub_lt hN one_pos⟩ :=
          Fin.ext (by change i.1 = N - 1; have := i.2; omega)
        rcases eq_or_lt_of_le (show k.1 ≤ i.1 by rw [hi_last]; have := k.2; omega) with hEq | hlt
        · have : k = i := Fin.ext hEq; subst this; linarith [hθ_B.2]
        · have : u k < l i := hlu_disj k i hlt; linarith [hθ_B.2, hl_le_u i]
      · rw [heq2, hg2] at hj; exact hx₀ (mem_iUnion.mpr ⟨perm k, hj⟩)
      · have hθ'_Ioo : θ - 2 * Real.pi ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith, by linarith [hl_le_u ⟨0, hN⟩, hu_lt_2pi ⟨0, hN⟩]⟩
        have hg_eq : g (θ - 2 * Real.pi) = g θ := by
          have h := hg_period (θ - 2 * Real.pi); rw [sub_add_cancel] at h; exact h.symm
        have hθ'_B : θ - 2 * Real.pi ∈ Icc (l k) (u k) := by
          have h : θ - 2 * Real.pi ∈ B (perm k) := ⟨hθ'_Ioo, mem_preimage.mpr (hg_eq.symm ▸ hj)⟩
          rwa [hB_eq] at h
        have hle0 : l ⟨0, hN⟩ ≤ l k := hl_mono (Nat.zero_le k.1)
        linarith [hθ'_B.1]
  refine ⟨a, b, β, ?_, ?_, ?_, hβ_inj, ?_, ?_⟩
  · intro i
    refine mem_iUnion.mpr ⟨perm i, ?_⟩
    rw [← hB_img (perm i)]; exact ⟨u i, hB_eq (perm i) ▸ right_mem_Icc.mpr (hl_le_u i), rfl⟩
  · intro i
    dsimp [b, nxt]; split_ifs with h
    · refine mem_iUnion.mpr ⟨perm ⟨i.1 + 1, h⟩, ?_⟩
      rw [← hB_img]; exact ⟨l ⟨i.1 + 1, h⟩, hB_eq _ ▸ left_mem_Icc.mpr (hl_le_u _), rfl⟩
    · rw [hg_period]
      refine mem_iUnion.mpr ⟨perm ⟨0, hN⟩, ?_⟩
      rw [← hB_img]; exact ⟨l ⟨0, hN⟩, hB_eq _ ▸ left_mem_Icc.mpr (hl_le_u _), rfl⟩
  · intro i hEq
    have h01 : (0 : I) = 1 := hβ_inj i (by rw [(β i).source, (β i).target]; exact hEq)
    have := congrArg Subtype.val h01; norm_num at this
  · ext z; simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hnot
      by_cases hzx₀ : z = x₀
      · subst hzx₀
        let i_last : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
        refine ⟨i_last, ?_⟩
        rw [hβ_img]
        have hnot_lt : ¬ (i_last.1 + 1 < N) := by dsimp [i_last]; omega
        have h2pi_in : 2 * Real.pi ∈ Ioo (u i_last) (nxt i_last) := by
          refine ⟨hu_lt_2pi i_last, ?_⟩
          simp only [nxt, hnot_lt, ↓reduceDIte]; linarith [h0_lt_l ⟨0, hN⟩]
        exact ⟨2 * Real.pi, h2pi_in, hg2⟩
      · obtain ⟨θ, hθ_Ioo, rfl⟩ := hg_surj z hzx₀
        have hθ_not_Icc : ∀ k : Fin N, θ ∉ Icc (l k) (u k) := fun k hmem ↦
          hnot ⟨perm k, (hB_img (perm k)) ▸ ⟨θ, hB_eq (perm k) ▸ hmem, rfl⟩⟩
        by_cases hlt0 : θ < l ⟨0, hN⟩
        · let i_last : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
          refine ⟨i_last, ?_⟩
          rw [hβ_img]
          have hnot_lt : ¬ (i_last.1 + 1 < N) := by dsimp [i_last]; omega
          refine ⟨θ + 2 * Real.pi, ⟨by linarith [hu_lt_2pi i_last, hθ_Ioo.1], ?_⟩, hg_period θ⟩
          simp only [nxt, hnot_lt, ↓reduceDIte]; linarith
        · push Not at hlt0
          let S : Finset (Fin N) := Finset.univ.filter (fun k ↦ l k ≤ θ)
          have hS_ne : S.Nonempty := ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
          let i := S.max' hS_ne
          have hi_le : l i ≤ θ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
          have hu_lt : u i < θ := lt_of_not_ge fun hle ↦ hθ_not_Icc i ⟨hi_le, hle⟩
          refine ⟨i, ?_⟩
          rw [hβ_img]
          refine ⟨θ, ⟨hu_lt, ?_⟩, rfl⟩
          dsimp [nxt]; split_ifs with h
          · by_contra hge; push Not at hge
            have hmem : (⟨i.1 + 1, h⟩ : Fin N) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            have := Finset.le_max' S ⟨i.1 + 1, h⟩ hmem
            change i.1 + 1 ≤ i.1 at this; omega
          · linarith [hθ_Ioo.2, h0_lt_l ⟨0, hN⟩]
    · rintro ⟨i, hz⟩
      rw [hβ_img] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      exact fun h ↦ hnot_A i θ hθ (mem_iUnion.mpr h)
  · intro i j hij
    rw [hβ_img i, hβ_img j, disjoint_left]
    rintro z ⟨θ₁, hθ₁, rfl⟩ ⟨θ₂, hθ₂, hEq⟩
    -- Either both `i, j` are `< N - 1` or one of them is `N - 1`; in either case `θ₁, θ₂` cannot
    -- differ by an integer multiple of `2π`.
    have hnot_eq : ∀ p q : Fin N, p < q →
        ∀ a₁ ∈ Ioo (u p) (nxt p), ∀ a₂ ∈ Ioo (u q) (nxt q), g a₁ ≠ g a₂ := by
      intro p q hpq a₁ ha₁ a₂ ha₂ hga
      have hp_lt : p.1 + 1 < N := lt_of_le_of_lt (Nat.succ_le_of_lt hpq) q.2
      have ha₁_hi : a₁ < l ⟨p.1 + 1, hp_lt⟩ := by
        have := ha₁.2; simp only [nxt, hp_lt, ↓reduceDIte] at this; exact this
      have ha₁_Ioo : a₁ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [h0_lt_l p, hl_le_u p, ha₁.1],
          by linarith [hl_le_u ⟨p.1 + 1, hp_lt⟩, hu_lt_2pi ⟨p.1 + 1, hp_lt⟩]⟩
      have hl_pq : l ⟨p.1 + 1, hp_lt⟩ ≤ l q := hl_mono (Nat.succ_le_of_lt hpq)
      have ha₁_lt_a₂ : a₁ < a₂ := lt_trans ha₁_hi (lt_of_le_of_lt (hl_pq.trans (hl_le_u q)) ha₂.1)
      rcases lt_trichotomy a₂ (2 * Real.pi) with hlt2 | heq2 | hgt2
      · exact ha₁_lt_a₂.ne (hg_injOn ha₁_Ioo ⟨by linarith [ha₁_Ioo.1], hlt2⟩ hga)
      · rw [heq2, hg2] at hga
        have : Circle.exp a₁ = 1 :=
          mul_left_cancel (show x₀ * Circle.exp a₁ = x₀ * 1 by rw [mul_one]; exact hga)
        have hcexp : Complex.exp (a₁ * Complex.I) = 1 := congrArg Subtype.val this
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hcexp
        have hreal : a₁ = k * (2 * Real.pi) := by
          have := congrArg Complex.im hk
          simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_re,
            Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at this
          linarith
        have h1 : (0 : ℝ) < k := by nlinarith [ha₁_Ioo.1, Real.pi_pos]
        have h2 : (k : ℝ) < (1 : ℤ) := by push_cast; nlinarith [ha₁_Ioo.2, Real.pi_pos]
        have hk1 : (1 : ℤ) ≤ k := Int.cast_pos.mp h1
        have hk0 : k < 1 := Int.cast_lt.mp h2
        omega
      · have hq_not : ¬ q.1 + 1 < N := by
          intro hq_lt
          have := ha₂.2; simp only [nxt, hq_lt, ↓reduceDIte] at this
          linarith [hl_le_u ⟨q.1 + 1, hq_lt⟩, hu_lt_2pi ⟨q.1 + 1, hq_lt⟩]
        have ha₂_hi : a₂ < l ⟨0, hN⟩ + 2 * Real.pi := by
          have := ha₂.2; simp only [nxt, hq_not, ↓reduceDIte] at this; exact this
        have ha₂'_Ioo : a₂ - 2 * Real.pi ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith, by linarith [hl_le_u ⟨0, hN⟩, hu_lt_2pi ⟨0, hN⟩]⟩
        have hg_eq : g (a₂ - 2 * Real.pi) = g a₂ := by
          have h := hg_period (a₂ - 2 * Real.pi); rw [sub_add_cancel] at h; exact h.symm
        have hEq' : a₁ = a₂ - 2 * Real.pi := hg_injOn ha₁_Ioo ha₂'_Ioo (hga.trans hg_eq.symm)
        have : l ⟨0, hN⟩ ≤ u p := (hl_mono (Nat.zero_le p.1)).trans (hl_le_u p)
        linarith [ha₁.1, ha₂_hi]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hnot_eq i j hlt θ₁ hθ₁ θ₂ hθ₂ hEq.symm
    · exact hnot_eq j i hgt θ₂ hθ₂ θ₁ hθ₁ hEq

/-! ### 3. Splitting a Patch Along a Crosscut in the Union of Cell Interiors -/

/-- Splitting a `SurfaceDiskPatch` along a simple crosscut whose open interior lies in the union
of cell interiors (automatically selecting the unique cell containing it) and updating the union
of cell interiors by removing `range γ`. -/
theorem SurfaceDiskPatch.exists_split_crosscut_in_union {S : Type*} [TopologicalSpace S]
    [T2Space S] (P : SurfaceDiskPatch S) {a b : S} (haV : a ∈ P.graph.verts)
    (hbV : b ∈ P.graph.verts) (hab : a ≠ b) (γ : Path a b) (hγ_inj : Injective γ)
    (hγ_int : γ '' Ioo (0 : I) 1 ⊆ ⋃ C ∈ P.cells, interior C) :
    ∃ P' : SurfaceDiskPatch S,
      P'.carrier = P.carrier ∧
      P'.graph.locus = P.graph.locus ∪ range γ ∧
      P'.graph.verts = P.graph.verts ∧
      (P'.graph.edges : Set (Set S)) = insert (range γ) (P.graph.edges : Set (Set S)) ∧
      (⋃ C ∈ P'.cells, interior C) = (⋃ C ∈ P.cells, interior C) \ range γ := by
  classical
  let tmid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have htmid : tmid ∈ Ioo (0 : I) 1 :=
    ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  obtain ⟨C, hC, hmidC⟩ := mem_iUnion₂.mp (hγ_int ⟨tmid, htmid, rfl⟩)
  have hγ_sub_C : γ '' Ioo (0 : I) 1 ⊆ interior C := by
    let U₂ : Set S := ⋃ D ∈ P.cells.erase C, interior D
    have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ isOpen_interior
    have hdisj : Disjoint (interior C) U₂ := by
      rw [disjoint_left]; intro x hxC hxU₂
      obtain ⟨D, hD_er, hxD⟩ := mem_iUnion₂.mp hxU₂
      have hDC : D ≠ C := (Finset.mem_erase.mp hD_er).1
      have hD : D ∈ P.cells := (Finset.mem_erase.mp hD_er).2
      obtain ⟨-, -, -, -, -, -, hdC⟩ := P.cell_disk C hC
      exact disjoint_left.mp hdC hxC
        (P.cell_disj C hC D hD hDC.symm ⟨interior_subset hxC, interior_subset hxD⟩)
    have hcov : γ '' Ioo (0 : I) 1 ⊆ interior C ∪ U₂ := by
      intro x hx
      obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp (hγ_int hx)
      by_cases hDC : D = C
      · exact Or.inl (hDC ▸ hxD)
      · exact Or.inr (mem_iUnion₂.mpr ⟨D, Finset.mem_erase.mpr ⟨hDC, hD⟩, hxD⟩)
    have hconn : IsConnected (γ '' Ioo (0 : I) 1) :=
      ⟨⟨γ tmid, ⟨tmid, htmid, rfl⟩⟩, isPreconnected_Ioo.image γ γ.continuous.continuousOn⟩
    by_contra hnot
    obtain ⟨y, hy, hyC⟩ := not_subset.mp hnot
    have hyU₂ : y ∈ U₂ := (hcov hy).resolve_left hyC
    obtain ⟨z, -, hzC, hzU₂⟩ := hconn.isPreconnected (interior C) U₂ isOpen_interior hU₂_open hcov
      ⟨γ tmid, ⟨tmid, htmid, rfl⟩, hmidC⟩ ⟨y, hy, hyU₂⟩
    exact disjoint_left.mp hdisj hzC hzU₂
  obtain ⟨P', C₁, C₂, hverts', hedges', hcells', -, -, -, -, -, hint_split, -, hcar', hloc'⟩ :=
    P.exists_split_crosscut hC haV hbV hab γ hγ_inj hγ_sub_C
  refine ⟨P', hcar', hloc', hverts', hedges', ?_⟩
  have hC₁_mem : C₁ ∈ P'.cells := Finset.mem_coe.mp (hcells'.symm ▸ Or.inl rfl)
  have hC₂_mem : C₂ ∈ P'.cells := Finset.mem_coe.mp (hcells'.symm ▸ Or.inr (Or.inl rfl))
  ext x; simp only [mem_iUnion, mem_sdiff, exists_prop]
  constructor
  · rintro ⟨D, hD, hxD⟩
    have hD' : D = C₁ ∨ D = C₂ ∨ D ∈ P.cells ∧ D ≠ C := by
      have hm : D ∈ (P'.cells : Set (Set S)) := hD
      rw [hcells'] at hm
      rcases hm with rfl | rfl | ⟨hDP, hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hDP, hne⟩)
    rcases hD' with rfl | rfl | ⟨hDP, hne⟩
    · have := hint_split.subset (Or.inl hxD); exact ⟨⟨C, hC, this.1⟩, this.2⟩
    · have := hint_split.subset (Or.inr hxD); exact ⟨⟨C, hC, this.1⟩, this.2⟩
    · refine ⟨⟨D, hDP, hxD⟩, fun hxγ ↦ ?_⟩
      obtain ⟨-, -, -, -, -, -, hdD⟩ := P'.cell_disk D hD
      exact disjoint_left.mp hdD hxD (hloc'.symm ▸ Or.inr hxγ)
  · rintro ⟨⟨D, hD, hxD⟩, hxγ⟩
    by_cases hDC : D = C
    · subst hDC
      rcases hint_split.symm.subset ⟨hxD, hxγ⟩ with h1 | h2
      · exact ⟨C₁, hC₁_mem, h1⟩
      · exact ⟨C₂, hC₂_mem, h2⟩
    · refine ⟨D, ?_, hxD⟩
      exact Finset.mem_coe.mp (hcells'.symm ▸ Or.inr (Or.inr ⟨hD, hDC⟩))

end Homeomorph.MappingClassGroup
