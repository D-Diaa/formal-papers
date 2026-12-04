/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker.BernsteinZelevinskyDistributions
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Equivariant Haar Distributions and Baire Orbit Stratification on `l`-Groups

This module provides the topological and Haar-theoretic tools on locally compact, Hausdorff,
totally disconnected groups (`l`-groups) and homogeneous `l`-spaces used in Bernstein–Zelevinsky
distribution localization:

* `isLocallyClosed_orbit_of_finite_orbits`: any `σ`-compact topological group acting continuously
  on a locally compact Hausdorff space with finitely many orbits has locally closed orbits.
* `isOpenMap_orbit_of_sigmaCompact`: the orbit map `g ↦ g • y₀` of a continuous transitive action
  of a `σ`-compact locally compact Hausdorff group on a locally compact Hausdorff space is open.
* `isOpen_ker_of_continuous_hom`: every continuous homomorphism `H →* ℂˣ` on a nonarchimedean
  locally compact group has an open kernel.
* `twistedHaarDistribution`, `eq_smul_haarIntegral_of_equivariant`: uniqueness of
  left-`(H, χ)`-equivariant distributions on an `l`-group up to scalar multiples.
* `measure_map_involutive_mulEquiv`: invariance of Haar measure under involutive continuous group
  automorphisms.
* `orbitLift`, `vanish_equivariant_of_nontrivial_stab`,
  `vanish_antiInvariant_equivariant_of_fixed_point`: surjective Haar orbit lifting `S(H) ↠ S(Z)`
  and vanishing criteria for equivariant distributions on transitive `l`-spaces.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys **31** (1976), no. 3, 1–68, §§1, 6.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n, K)` where `K` is a local
  field*, in *Lie Groups and their Representations*, Halsted Press, New York, 1975, 95–118.
-/

public section

open Function Filter MeasureTheory
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker

section BaireOrbitAndHaar

/-- **Baire Orbit Stratification Lemma**: if a `σ`-compact topological group `G` acts continuously
on a locally compact Hausdorff space `Z` with finitely many orbits `O i`, then every orbit `O i`
is locally closed in `Z`. -/
theorem isLocallyClosed_orbit_of_finite_orbits {G Z ι : Type*}
    [Group G] [TopologicalSpace G] [SigmaCompactSpace G]
    [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [MulAction G Z] (hsmul : ∀ (g : G), Continuous (fun z : Z ↦ g • z))
    (hact : ∀ (z : Z), Continuous (fun g : G ↦ g • z))
    [Finite ι] (O : ι → Set Z) (hdisj : Pairwise (Disjoint on O))
    (hcover : ⋃ i, O i = Set.univ)
    (horb : ∀ i : ι, ∃ z₀ : Z, O i = Set.range fun g : G ↦ g • z₀) :
    ∀ i : ι, IsLocallyClosed (O i) := by
  classical
  have := Fintype.ofFinite ι
  have hsub : ∀ (n : ℕ) (S : Finset ι), S.card = n →
      IsClosed (⋃ i ∈ S, O i) → ∀ i ∈ S, IsLocallyClosed (O i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard hY_closed i hiS
      let Y : Set Z := ⋃ j ∈ S, O j
      have hY_lc : LocallyCompactSpace Y := hY_closed.locallyCompactSpace
      have hY_ne : Nonempty Y := by
        obtain ⟨z₀, hz₀⟩ := horb i
        exact ⟨⟨z₀, Set.mem_iUnion₂.mpr ⟨i, hiS, hz₀ ▸ ⟨1, one_smul G z₀⟩⟩⟩⟩
      choose zOrb hzOrb using horb
      let cov : {j : ι // j ∈ S} × ℕ → Set Y := fun p ↦
        Subtype.val ⁻¹' ((fun g : G ↦ g • zOrb p.1.1) '' compactCovering G p.2)
      have hcov_closed : ∀ p, IsClosed (cov p) := fun p ↦ by
        have hc : IsCompact ((fun g : G ↦ g • zOrb p.1.1) '' compactCovering G p.2) :=
          (isCompact_compactCovering G p.2).image (hact _)
        exact hc.isClosed.preimage continuous_subtype_val
      have hcov_univ : ⋃ p, cov p = Set.univ := by
        ext y; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_image, Set.mem_univ,
          iff_true, cov]
        obtain ⟨j, hjS, hyj⟩ := Set.mem_iUnion₂.mp y.2
        rw [hzOrb j] at hyj
        obtain ⟨g, hg⟩ := hyj
        have hg_mem : g ∈ ⋃ m : ℕ, compactCovering G m := iUnion_compactCovering G ▸ Set.mem_univ g
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hg_mem
        exact ⟨⟨⟨j, hjS⟩, m⟩, g, hm, hg⟩
      obtain ⟨⟨⟨j₀, hj₀S⟩, m₀⟩, y₀, hy₀_int⟩ :=
        nonempty_interior_of_iUnion_of_closed hcov_closed hcov_univ
      have hO_open_Y : IsOpen {y : Y | y.1 ∈ O j₀} := by
        rw [isOpen_iff_mem_nhds]
        intro y hy
        obtain ⟨V, hV_sub, hV_open, hy₀V⟩ := mem_interior.mp hy₀_int
        have hy₀_mem : y₀.1 ∈ O j₀ := by
          have hy₀_cov := hV_sub hy₀V
          obtain ⟨g, -, hg⟩ := hy₀_cov
          rw [hzOrb j₀, ← hg]; exact ⟨g, rfl⟩
        obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, g₀ • y₀.1 = y.1 := by
          have h1 := hy₀_mem; have h2 := hy
          rw [hzOrb j₀] at h1 h2
          obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
          dsimp only at ha hb
          exact ⟨b * a⁻¹, by rw [← ha, ← mul_smul, inv_mul_cancel_right, hb]⟩
        have hY_inv : ∀ (g : G) {z : Z}, z ∈ Y → g • z ∈ Y := fun g z hz ↦ by
          obtain ⟨k, hkS, hzk⟩ := Set.mem_iUnion₂.mp hz
          refine Set.mem_iUnion₂.mpr ⟨k, hkS, ?_⟩
          rw [hzOrb k] at hzk ⊢
          obtain ⟨a, ha⟩ := hzk
          exact ⟨g * a, by change (g * a) • zOrb k = g • z; rw [← ha, mul_smul]⟩
        let f_g : Y ≃ₜ Y :=
          { toFun := fun w ↦ ⟨g₀ • w.1, hY_inv g₀ w.2⟩
            invFun := fun w ↦ ⟨g₀⁻¹ • w.1, hY_inv g₀⁻¹ w.2⟩
            left_inv := fun w ↦ Subtype.ext (inv_smul_smul g₀ w.1)
            right_inv := fun w ↦ Subtype.ext (smul_inv_smul g₀ w.1)
            continuous_toFun := ((hsmul g₀).comp continuous_subtype_val).subtype_mk _
            continuous_invFun := ((hsmul g₀⁻¹).comp continuous_subtype_val).subtype_mk _ }
        have hmem_img : y ∈ f_g '' V := ⟨y₀, hy₀V, Subtype.ext hg₀⟩
        have himg_open : IsOpen (f_g '' V) := f_g.isOpenMap V hV_open
        refine mem_nhds_iff.mpr ⟨f_g '' V, ?_, himg_open, hmem_img⟩
        rintro _ ⟨w, hwV, rfl⟩
        have hw_cov := hV_sub hwV
        obtain ⟨a, -, ha⟩ := hw_cov
        change g₀ • w.1 ∈ O j₀
        dsimp only at ha
        rw [hzOrb j₀]; exact ⟨g₀ * a, by change (g₀ * a) • zOrb j₀ = g₀ • w.1; rw [← ha, mul_smul]⟩
      by_cases hij : i = j₀
      · subst hij
        obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hO_open_Y
        refine ⟨U, Y, hU_open, hY_closed, ?_⟩
        ext z
        refine ⟨fun hz ↦ ?_, fun ⟨hzU, hzY⟩ ↦ ?_⟩
        · have hzY : z ∈ Y := Set.mem_iUnion₂.mpr ⟨i, hiS, hz⟩
          have hz_pre : (⟨z, hzY⟩ : Y) ∈ Subtype.val ⁻¹' U := hU_eq.symm ▸ hz
          exact ⟨hz_pre, hzY⟩
        · have hz_pre : (⟨z, hzY⟩ : Y) ∈ {y : Y | y.1 ∈ O i} := hU_eq ▸ hzU
          exact hz_pre
      · have hS'_eq : (⋃ k ∈ S.erase j₀, O k) = Y \ O j₀ := by
          ext z; simp only [Set.mem_iUnion, Finset.mem_erase, Set.mem_sdiff, Y]
          refine ⟨fun ⟨k, ⟨hkne, hkS⟩, hzk⟩ ↦ ⟨⟨k, hkS, hzk⟩, fun hzj₀ ↦
              Set.disjoint_left.mp (hdisj hkne) hzk hzj₀⟩,
            fun ⟨⟨k, hkS, hzk⟩, hnz⟩ ↦ ⟨k, ⟨fun heq ↦ hnz (heq ▸ hzk), hkS⟩, hzk⟩⟩
        have hS'_closed_Y : IsClosed (Subtype.val ⁻¹' (Y \ O j₀) : Set Y) := by
          have heq : (Subtype.val ⁻¹' (Y \ O j₀) : Set Y) = {y : Y | y.1 ∈ O j₀}ᶜ := by
            ext y; simp
          rw [heq]; exact hO_open_Y.isClosed_compl
        have hS'_closed : IsClosed (⋃ k ∈ S.erase j₀, O k) := by
          rw [hS'_eq]
          have himg := hY_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hS'_closed_Y
          convert himg using 1
          ext z; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_preimage, Subtype.exists]
          exact ⟨fun ⟨hzY, hnz⟩ ↦ ⟨z, hzY, ⟨hzY, hnz⟩, rfl⟩,
            fun ⟨_, _, ⟨hzY, hnz⟩, rfl⟩ ↦ ⟨hzY, hnz⟩⟩
        have hlt : (S.erase j₀).card < n := by
          rw [Finset.card_erase_of_mem hj₀S, ← hcard]
          exact Nat.pred_lt (Finset.card_ne_zero.mpr ⟨j₀, hj₀S⟩)
        exact ih (S.erase j₀).card hlt (S.erase j₀) rfl hS'_closed i
          (Finset.mem_erase.mpr ⟨hij, hiS⟩)
  intro i
  have huniv : (⋃ j ∈ (Finset.univ : Finset ι), O j) = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using hcover
  exact hsub (Fintype.card ι) Finset.univ rfl (huniv ▸ isClosed_univ) i (Finset.mem_univ i)

/-- **Baire Open Map Theorem for Orbits**: if a `σ`-compact locally compact Hausdorff group `G`
acts continuously and transitively on a locally compact Hausdorff space `Y`, then the orbit map
`g ↦ g • y₀` is an open map. -/
theorem isOpenMap_orbit_of_sigmaCompact {G Y : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MulAction G Y] (hsmul : ∀ (g : G), Continuous (fun y : Y ↦ g • y))
    (hact : ∀ (y : Y), Continuous (fun g : G ↦ g • y))
    (y₀ : Y) (htrans : ∀ y : Y, ∃ g : G, g • y₀ = y) :
    IsOpenMap (fun g : G ↦ g • y₀) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨g₀, hg₀U, rfl⟩
  have hU_nhd : g₀⁻¹ • U ∈ 𝓝 (1 : G) := by
    have h_open : IsOpen (g₀⁻¹ • U) := hU.smul g₀⁻¹
    exact h_open.mem_nhds ⟨g₀, hg₀U, inv_mul_cancel g₀⟩
  obtain ⟨V₀, hV₀_open, h1V₀, hV₀V₀⟩ := exists_open_nhds_one_mul_subset hU_nhd
  let V : Set G := V₀ ∩ V₀⁻¹
  have hV_open : IsOpen V := hV₀_open.inter hV₀_open.inv
  have h1V : (1 : G) ∈ V := ⟨h1V₀, by simpa using h1V₀⟩
  obtain ⟨K, hKc, h1K_int, hKV⟩ := exists_compact_subset hV_open h1V
  have hK_sub : K⁻¹ * K ⊆ g₀⁻¹ • U := fun x hx ↦ by
    rcases Set.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
    have haV : a ∈ V₀ := by simpa using Set.mem_inv.mp (hKV (Set.mem_inv.mp ha)).2
    have hbV : b ∈ V₀ := (hKV hb).1
    exact hV₀V₀ (Set.mul_mem_mul haV hbV)
  have hcov_m : ∀ m : ℕ, ∃ s : Finset G,
      compactCovering G m ⊆ ⋃ g ∈ s, g • interior K := fun m ↦ by
    refine (isCompact_compactCovering G m).elim_finite_subcover (fun g : G ↦ g • interior K)
      (fun g ↦ isOpen_interior.smul g) fun g _ ↦ Set.mem_iUnion.mpr ⟨g, ?_⟩
    exact ⟨1, h1K_int, mul_one g⟩
  choose sFin hsFin using hcov_m
  let P : (Σ m : ℕ, sFin m) → Set Y := fun p ↦ (fun g : G ↦ g • y₀) '' ((p.2 : G) • K)
  have hP_closed : ∀ p, IsClosed (P p) := fun p ↦
    ((hKc.smul (p.2 : G)).image (hact y₀)).isClosed
  have hP_univ : ⋃ p, P p = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P]
    obtain ⟨g, rfl⟩ := htrans z
    have hg : g ∈ ⋃ m : ℕ, compactCovering G m := iUnion_compactCovering G ▸ Set.mem_univ g
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hg
    obtain ⟨g₁, hg₁, hg_in⟩ := Set.mem_iUnion₂.mp (hsFin m hm)
    refine ⟨⟨m, ⟨g₁, hg₁⟩⟩, g, ?_, rfl⟩
    change g ∈ g₁ • K
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hg_in ⊢
    exact interior_subset hg_in
  have hY_ne : Nonempty Y := ⟨y₀⟩
  obtain ⟨p₀, y₁, hy₁_int⟩ := nonempty_interior_of_iUnion_of_closed hP_closed hP_univ
  obtain ⟨W, hWP, hW_open, hy₁W⟩ := mem_interior.mp hy₁_int
  have hy₁_mem : y₁ ∈ P p₀ := hWP hy₁W
  dsimp [P] at hy₁_mem
  obtain ⟨h₁, ⟨k₁, hk₁, rfl⟩, rfl⟩ := hy₁_mem
  let g_shift : G := g₀ * k₁⁻¹ * (p₀.2 : G)⁻¹
  let e_shift : Y ≃ₜ Y :=
    { toFun := fun z ↦ g_shift • z
      invFun := fun z ↦ g_shift⁻¹ • z
      left_inv := inv_smul_smul g_shift
      right_inv := smul_inv_smul g_shift
      continuous_toFun := hsmul g_shift
      continuous_invFun := hsmul g_shift⁻¹ }
  have hg_mem : g₀ • y₀ ∈ e_shift '' W := ⟨((p₀.2 : G) * k₁) • y₀, hy₁W, by
    change g_shift • (((p₀.2 : G) * k₁) • y₀) = g₀ • y₀
    rw [← mul_smul]; congr 1; simp [g_shift, mul_assoc]⟩
  refine mem_nhds_iff.mpr ⟨e_shift '' W, ?_, e_shift.isOpenMap W hW_open, hg_mem⟩
  rintro _ ⟨w, hwW, rfl⟩
  have hwP := hWP hwW
  dsimp [P] at hwP
  obtain ⟨h₂, ⟨k₂, hk₂, rfl⟩, rfl⟩ := hwP
  have hprod : g_shift * ((p₀.2 : G) * k₂) ∈ U := by
    have hmul : k₁⁻¹ * k₂ ∈ K⁻¹ * K := Set.mul_mem_mul (Set.inv_mem_inv.mpr hk₁) hk₂
    have hgu := hK_sub hmul
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_inv] at hgu
    simpa [g_shift, mul_assoc] using hgu
  exact ⟨g_shift * ((p₀.2 : G) * k₂), hprod, mul_smul g_shift ((p₀.2 : G) * k₂) y₀⟩

/-- Any continuous homomorphism `H →* ℂˣ` on a nonarchimedean locally compact group has
an open kernel (containing a compact open subgroup). -/
theorem isOpen_ker_of_continuous_hom {H : Type*} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    (χ : H →* ℂˣ) (hχ : Continuous (fun h : H ↦ (χ h : ℂ))) :
    IsOpen ((χ.ker : Subgroup H) : Set H) := by
  have hpre : (fun h : H ↦ (χ h : ℂ)) ⁻¹' Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (1 : H) := by
    refine hχ.continuousAt.preimage_mem_nhds ?_
    rw [map_one, Units.val_one]; exact Metric.ball_mem_nhds 1 (by norm_num)
  obtain ⟨K₀, -, hK₀_sub⟩ := Representation.exists_compact_openSubgroup_subset hpre
  refine Subgroup.isOpen_of_openSubgroup χ.ker (U := K₀) fun k hk ↦ ?_
  rw [MonoidHom.mem_ker]
  by_contra hk1
  let z : ℂ := (χ k : ℂ)
  have hz_ne : z ≠ 1 := fun hz ↦ hk1 (Units.ext hz)
  have hpow : ∀ (m : ℕ), ‖z ^ m - 1‖ < 1 / 2 := fun m ↦ by
    have hkm : k ^ m ∈ K₀ := K₀.toSubgroup.pow_mem hk m
    have hball := hK₀_sub hkm
    simpa [z, map_pow, Units.val_pow_eq_pow_val, Metric.mem_ball, dist_eq_norm] using hball
  have hpow_inv : ∀ (m : ℕ), ‖(z⁻¹) ^ m - 1‖ < 1 / 2 := fun m ↦ by
    have hkm : (k⁻¹) ^ m ∈ K₀ := K₀.toSubgroup.pow_mem (K₀.toSubgroup.inv_mem hk) m
    have hball := hK₀_sub hkm
    simpa [z, map_inv, map_pow, Units.val_pow_eq_pow_val, Metric.mem_ball, dist_eq_norm]
      using hball
  have hnorm_le : ‖z‖ ≤ 1 := by
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (3 / 2 : ℝ) hgt
    have h1 := norm_sub_norm_le (z ^ m) 1
    rw [norm_pow, norm_one] at h1
    linarith [hpow m]
  have hnorm_inv_le : ‖z⁻¹‖ ≤ 1 := by
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (3 / 2 : ℝ) hgt
    have h1 := norm_sub_norm_le ((z⁻¹) ^ m) 1
    rw [norm_pow, norm_one] at h1
    linarith [hpow_inv m]
  have hnorm_eq : ‖z‖ = 1 := le_antisymm hnorm_le (by
    rw [norm_inv] at hnorm_inv_le
    exact (inv_le_one₀ (norm_pos_iff.mpr (χ k).ne_zero)).mp hnorm_inv_le)
  have hre_lt : z.re < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm_eq
      rw [one_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h
      exact h
    have hre1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
    have hre_eq : z.re = 1 := le_antisymm hre1 hge
    have him_eq : z.im = 0 := by nlinarith [hre_eq, hsq]
    exact hz_ne (Complex.ext hre_eq him_eq)
  have hstep : ∀ n : ℕ, 3 ^ n * (1 - z.re) ≤ 1 - (z ^ (2 ^ n)).re := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      let w : ℂ := z ^ (2 ^ n)
      have hw_norm : ‖w‖ = 1 := by simp [w, norm_pow, hnorm_eq]
      have hw_ball : ‖w - 1‖ < 1 / 2 := hpow (2 ^ n)
      have hw_re_gt : 1 / 2 < w.re := by
        have h1 : 1 - w.re ≤ ‖1 - w‖ := by
          simpa using Complex.re_le_norm (1 - w)
        rw [norm_sub_rev] at h1
        linarith
      have hsq_w : w.re ^ 2 + w.im ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hw_norm
        rw [one_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h
        exact h
      have hw2_re : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
        rw [sq, Complex.mul_re]; linarith [hsq_w]
      have hmul : 1 - (w ^ 2).re = 2 * (1 + w.re) * (1 - w.re) := by linarith [hw2_re]
      have hpow_w : z ^ (2 ^ (n + 1)) = w ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow_w, hmul]
      have hnonneg : 0 ≤ 1 - w.re :=
        le_trans (mul_nonneg (pow_nonneg (by norm_num) n) (sub_pos.mpr hre_lt).le) ih
      calc 3 ^ (n + 1) * (1 - z.re) = 3 * (3 ^ n * (1 - z.re)) := by ring
        _ ≤ 3 * (1 - w.re) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ 2 * (1 + w.re) * (1 - w.re) :=
          mul_le_mul_of_nonneg_right (by linarith [hw_re_gt]) hnonneg
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 2 : ℝ) / (1 - z.re)) (by norm_num : (1 : ℝ) < 3)
  have h1 : 1 / 2 < 3 ^ n * (1 - z.re) :=
    (div_lt_iff₀ (sub_pos.mpr hre_lt)).mp hn
  have h2 : 1 - (z ^ (2 ^ n)).re ≤ ‖1 - z ^ (2 ^ n)‖ := by
    have h := Complex.re_le_norm (1 - z ^ (2 ^ n))
    simpa using h
  rw [norm_sub_rev] at h2
  linarith [hstep n, hpow (2 ^ n)]

private lemma coe_finset_sum_apply {X k ι : Type*} [TopologicalSpace X] [AddCommMonoid k]
    (s : Finset ι) (g : ι → SchwartzBruhat X k) (x : X) :
    (∑ j ∈ s, g j) x = ∑ j ∈ s, g j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SchwartzBruhat.add_apply, ih]

/-- Left-`(H, χ)`-equivariant Haar distribution `f ↦ ∫ h, (χ h : ℂ) * f h ∂μ` on an `l`-group
`H`. -/
@[expose] noncomputable def twistedHaarDistribution (H : Type*) [Group H] [TopologicalSpace H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H] (χ : H →* ℂˣ)
    (hχ : Continuous (fun h : H ↦ (χ h : ℂ)))
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] : Distribution H ℂ where
  toFun f := ∫ h : H, (χ h : ℂ) * f h ∂μ
  map_add' f g := by
    have hf : Integrable (fun h : H ↦ (χ h : ℂ) * f h) μ :=
      (hχ.mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact f.isCompact_tsupport fun x hx ↦
          subset_tsupport _ (right_ne_zero_of_mul hx))
    have hg : Integrable (fun h : H ↦ (χ h : ℂ) * g h) μ :=
      (hχ.mul g.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact g.isCompact_tsupport fun x hx ↦
          subset_tsupport _ (right_ne_zero_of_mul hx))
    simp only [SchwartzBruhat.add_apply, mul_add]
    exact integral_add hf hg
  map_smul' c f := by
    simp only [smul_eq_mul, RingHom.id_apply]
    have heq : (fun h : H ↦ (χ h : ℂ) * (c • f) h) = fun h : H ↦ c • ((χ h : ℂ) * f h) := by
      ext h; simp [SchwartzBruhat.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact integral_smul c (fun h : H ↦ (χ h : ℂ) * f h)

@[simp] lemma twistedHaarDistribution_apply {H : Type*} [Group H] [TopologicalSpace H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H] (χ : H →* ℂˣ)
    (hχ : Continuous (fun h : H ↦ (χ h : ℂ)))
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (f : SchwartzBruhat H ℂ) :
    twistedHaarDistribution H χ hχ μ f = ∫ h : H, (χ h : ℂ) * f h ∂μ := rfl

/-- `twistedHaarDistribution` is left-`(H, χ)`-equivariant. -/
theorem isEquivariant_twistedHaarDistribution {H : Type*} [Group H] [TopologicalSpace H]
    [T2Space H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] (χ : H →* ℂˣ)
    (hχ : Continuous (fun h : H ↦ (χ h : ℂ))) (μ : Measure H) [μ.IsHaarMeasure] :
    Distribution.IsEquivariant H χ (twistedHaarDistribution H χ hχ μ) := by
  intro h f
  rw [twistedHaarDistribution_apply, twistedHaarDistribution_apply]
  have hL : ∫ x : H, (χ x : ℂ) * (Distribution.smulPullback h f) x ∂μ =
      ∫ y : H, (χ (h * y) : ℂ) * f y ∂μ := by
    have hinv := MeasureTheory.integral_mul_left_eq_self
      (fun y : H ↦ (χ (h * y) : ℂ) * f y) h⁻¹ (μ := μ)
    simpa [Distribution.smulPullback_apply, smul_eq_mul, mul_inv_cancel_left] using hinv
  rw [hL]
  simp_rw [map_mul, Units.val_mul, mul_assoc]
  exact integral_const_mul (χ h : ℂ) (fun y : H ↦ (χ y : ℂ) * f y)

/-- **Uniqueness of Equivariant Distributions on an `l`-Group**: every left-`(H, χ)`-equivariant
distribution on a nonarchimedean locally compact Hausdorff group `H` is a scalar multiple of
`twistedHaarDistribution H χ hχ μ`. -/
theorem eq_smul_haarIntegral_of_equivariant {H : Type*} [Group H] [TopologicalSpace H]
    [T2Space H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [MeasurableSpace H] [BorelSpace H]
    (χ : H →* ℂˣ) (hχ : Continuous (fun h : H ↦ (χ h : ℂ)))
    (μ : Measure H) [μ.IsHaarMeasure] (T : Distribution H ℂ)
    (hT : Distribution.IsEquivariant H χ T) :
    ∃ c : ℂ, T = c • twistedHaarDistribution H χ hχ μ := by
  classical
  have hker_open : IsOpen ((χ.ker : Subgroup H) : Set H) := isOpen_ker_of_continuous_hom χ hχ
  obtain ⟨K₀, hK₀c, hK₀_sub⟩ := Representation.exists_compact_openSubgroup_subset
    (hker_open.mem_nhds (χ.ker.one_mem))
  have hratio : ∀ (K : OpenSubgroup H) (hKc : IsCompact (K : Set H)), (K : Set H) ⊆ χ.ker →
      T (SchwartzBruhat.compactOpenIndicator (K : Set H) hKc K.isOpen (1 : ℂ)) /
        ((μ (K : Set H)).toReal : ℂ) =
      T (SchwartzBruhat.compactOpenIndicator (K₀ : Set H) hK₀c K₀.isOpen (1 : ℂ)) /
        ((μ (K₀ : Set H)).toReal : ℂ) := by
    have hsub_le : ∀ (K₁ K₂ : OpenSubgroup H) (hK₁c : IsCompact (K₁ : Set H))
        (hK₂c : IsCompact (K₂ : Set H)), K₁ ≤ K₂ → (K₂ : Set H) ⊆ χ.ker →
        T (SchwartzBruhat.compactOpenIndicator (K₂ : Set H) hK₂c K₂.isOpen (1 : ℂ)) /
          ((μ (K₂ : Set H)).toReal : ℂ) =
        T (SchwartzBruhat.compactOpenIndicator (K₁ : Set H) hK₁c K₁.isOpen (1 : ℂ)) /
          ((μ (K₁ : Set H)).toReal : ℂ) := by
      intro K₁ K₂ hK₁c hK₂c hle hK₂_ker
      let N₁ : Subgroup K₂.toSubgroup := K₁.toSubgroup.subgroupOf K₂.toSubgroup
      have hN₁_open : IsOpen (N₁ : Set K₂.toSubgroup) := K₁.isOpen.preimage continuous_subtype_val
      have hQ_disc : DiscreteTopology (K₂.toSubgroup ⧸ N₁) :=
        QuotientGroup.discreteTopology hN₁_open
      have : CompactSpace K₂.toSubgroup := isCompact_iff_compactSpace.mp hK₂c
      have : CompactSpace (K₂.toSubgroup ⧸ N₁) :=
        ⟨by rw [← QuotientGroup.mk_surjective.range_eq]
            exact isCompact_range QuotientGroup.continuous_mk⟩
      have : Finite (K₂.toSubgroup ⧸ N₁) := finite_of_compact_of_discrete
      let _ : Fintype (K₂.toSubgroup ⧸ N₁) := Fintype.ofFinite _
      let rep : (K₂.toSubgroup ⧸ N₁) → H := fun q ↦ (q.out : H)
      have hpart : SchwartzBruhat.compactOpenIndicator (K₂ : Set H) hK₂c K₂.isOpen (1 : ℂ) =
          ∑ q : K₂.toSubgroup ⧸ N₁, SchwartzBruhat.compactOpenIndicator
            (rep q • (K₁ : Set H)) (hK₁c.smul (rep q)) (K₁.isOpen.smul (rep q)) (1 : ℂ) := by
        refine DFunLike.ext _ _ fun x ↦ ?_
        rw [coe_finset_sum_apply]
        by_cases hx : x ∈ (K₂ : Set H)
        · rw [SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ hx]
          let q₀ : K₂.toSubgroup ⧸ N₁ := QuotientGroup.mk (⟨x, hx⟩ : K₂.toSubgroup)
          have hmem : ∀ q : K₂.toSubgroup ⧸ N₁, x ∈ rep q • (K₁ : Set H) ↔ q = q₀ := fun q ↦ by
            rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
            refine ⟨fun hxq ↦ ?_, fun heq ↦ ?_⟩
            · subst q₀
              have hq_rep : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq q
              rw [← hq_rep, QuotientGroup.eq]
              exact hxq
            · subst heq
              have hq_rep : QuotientGroup.mk q₀.out = q₀ := Quotient.out_eq q₀
              dsimp only [q₀] at hq_rep
              change ((q₀.out)⁻¹ * ⟨x, hx⟩ : K₂.toSubgroup) ∈ N₁
              exact QuotientGroup.eq.mp hq_rep
          symm
          rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
          · exact SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ ((hmem q₀).mpr rfl)
          · exact SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _
              (mt (hmem q).mp hne)
        · rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hx]
          refine (Finset.sum_eq_zero fun q _ ↦
            SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ fun hmem ↦ hx ?_).symm
          obtain ⟨k, hk, rfl⟩ := Set.mem_smul_set.mp hmem
          exact K₂.toSubgroup.mul_mem (Quotient.out q).2 (hle hk)
      have hT_coset : ∀ q : K₂.toSubgroup ⧸ N₁,
          T (SchwartzBruhat.compactOpenIndicator (rep q • (K₁ : Set H))
            (hK₁c.smul (rep q)) (K₁.isOpen.smul (rep q)) (1 : ℂ)) =
          T (SchwartzBruhat.compactOpenIndicator (K₁ : Set H) hK₁c K₁.isOpen (1 : ℂ)) := by
        intro q
        have hsmul : Distribution.smulPullback (rep q)
            (SchwartzBruhat.compactOpenIndicator (K₁ : Set H) hK₁c K₁.isOpen (1 : ℂ)) =
            SchwartzBruhat.compactOpenIndicator (rep q • (K₁ : Set H))
              (hK₁c.smul (rep q)) (K₁.isOpen.smul (rep q)) (1 : ℂ) := by
          refine DFunLike.ext _ _ fun x ↦ ?_
          rw [Distribution.smulPullback_apply]
          by_cases hx : x ∈ rep q • (K₁ : Set H)
          · rw [SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ hx,
              SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _
                (Set.mem_smul_set_iff_inv_smul_mem.mp hx)]
          · rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hx,
              SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _
                (mt Set.mem_smul_set_iff_inv_smul_mem.mpr hx)]
        rw [← hsmul, hT (rep q)]
        have hχ1 : χ (rep q) = 1 := hK₂_ker (Quotient.out q).2
        rw [hχ1, Units.val_one, one_mul]
      have hμ_coset : μ (K₂ : Set H) =
          (Fintype.card (K₂.toSubgroup ⧸ N₁) : ℝ≥0∞) * μ (K₁ : Set H) := by
        have hunion : (K₂ : Set H) = ⋃ q : K₂.toSubgroup ⧸ N₁, rep q • (K₁ : Set H) := by
          ext x
          refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · let q : K₂.toSubgroup ⧸ N₁ := QuotientGroup.mk (⟨x, hx⟩ : K₂.toSubgroup)
            refine Set.mem_iUnion.mpr ⟨q, Set.mem_smul_set_iff_inv_smul_mem.mpr ?_⟩
            have hq_rep : QuotientGroup.mk q.out = q := Quotient.out_eq q
            dsimp only [q] at hq_rep
            change ((q.out)⁻¹ * ⟨x, hx⟩ : K₂.toSubgroup) ∈ N₁
            exact QuotientGroup.eq.mp hq_rep
          · obtain ⟨q, k, hk, rfl⟩ := Set.mem_iUnion.mp hx
            exact K₂.toSubgroup.mul_mem (Quotient.out q).2 (hle hk)
        have hdisj : Pairwise (Disjoint on fun q : K₂.toSubgroup ⧸ N₁ ↦ rep q • (K₁ : Set H)) := by
          intro q₁ q₂ hne
          change Disjoint (rep q₁ • (K₁ : Set H)) (rep q₂ • (K₁ : Set H))
          rw [Set.disjoint_left]
          rintro x hx₁ hx₂
          rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hx₁ hx₂
          have hmem : (rep q₁)⁻¹ * rep q₂ ∈ K₁ := by
            have h1 := K₁.toSubgroup.mul_mem hx₁ (K₁.toSubgroup.inv_mem hx₂)
            simpa [mul_assoc] using h1
          have hmk : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ N₁ := hmem
          have heq := (QuotientGroup.eq.mpr hmk).symm
          have hq₁ : (QuotientGroup.mk (Quotient.out q₁) : K₂.toSubgroup ⧸ N₁) = q₁ :=
            Quotient.out_eq q₁
          have hq₂ : (QuotientGroup.mk (Quotient.out q₂) : K₂.toSubgroup ⧸ N₁) = q₂ :=
            Quotient.out_eq q₂
          rw [hq₁, hq₂] at heq
          exact hne heq.symm
        rw [hunion, measure_iUnion hdisj fun q ↦ (K₁.isOpen.smul (rep q)).measurableSet]
        simp_rw [measure_smul, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hμK₁_pos : 0 < (μ (K₁ : Set H)).toReal :=
        ENNReal.toReal_pos (K₁.isOpen.measure_pos μ ⟨1, K₁.one_mem⟩).ne' hK₁c.measure_lt_top.ne
      have hμ_real : (μ (K₂ : Set H)).toReal =
          (Fintype.card (K₂.toSubgroup ⧸ N₁) : ℝ) * (μ (K₁ : Set H)).toReal := by
        rw [hμ_coset, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rw [hpart, map_sum]
      simp_rw [hT_coset, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hμ_real]
      push_cast
      have hcard_ne : (Fintype.card (K₂.toSubgroup ⧸ N₁) : ℂ) ≠ 0 := by
        have : Nonempty (K₂.toSubgroup ⧸ N₁) := ⟨QuotientGroup.mk 1⟩
        exact_mod_cast Fintype.card_ne_zero
      have hμ1_ne : ((μ (K₁ : Set H)).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμK₁_pos.ne'
      field_simp [hcard_ne, hμ1_ne]
    intro K hKc hK_ker
    let K' := K ⊓ K₀
    have hK'c : IsCompact (K' : Set H) :=
      hKc.of_isClosed_subset K'.isClosed Set.inter_subset_left
    have h1 := hsub_le K' K hK'c hKc inf_le_left hK_ker
    have h2 := hsub_le K' K₀ hK'c hK₀c inf_le_right hK₀_sub
    exact h1.trans h2.symm
  let c : ℂ := T (SchwartzBruhat.compactOpenIndicator (K₀ : Set H) hK₀c K₀.isOpen (1 : ℂ)) /
    ((μ (K₀ : Set H)).toReal : ℂ)
  refine ⟨c, LinearMap.ext fun f ↦ ?_⟩
  have hcover : ∀ x : H, x ∈ Function.support (f : H → ℂ) →
      ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧ (K : Set H) ⊆ χ.ker ∧
        ∀ k ∈ K, f (x * k) = f x := by
    intro x _
    let U : Set H := f ⁻¹' {f x}
    have hU_open : IsOpen U := f.isLocallyConstant {f x}
    have hxU : x ∈ U := rfl
    have hnhd : (x⁻¹ • U) ∩ (χ.ker : Set H) ∈ 𝓝 (1 : H) := Filter.inter_mem
      ((hU_open.smul x⁻¹).mem_nhds (Set.mem_smul_set_iff_inv_smul_mem.mpr (by simpa using hxU)))
      (hker_open.mem_nhds (χ.ker.one_mem))
    obtain ⟨K, hKc, hK_sub⟩ := Representation.exists_compact_openSubgroup_subset hnhd
    refine ⟨K, hKc, hK_sub.trans Set.inter_subset_right, fun k hk ↦ ?_⟩
    have hmem := Set.mem_smul_set_iff_inv_smul_mem.mp (hK_sub hk).1
    rw [smul_eq_mul, inv_inv] at hmem
    exact Set.mem_preimage.mp hmem
  choose K_of _hKc_of _hKker_of hKconst_of using hcover
  obtain ⟨s_x, hs_x⟩ := f.isCompact_support.elim_finite_subcover
    (fun x : Function.support (f : H → ℂ) ↦ (x.1 • (K_of x.1 x.2 : Set H)))
    (fun x ↦ (K_of x.1 x.2).isOpen.smul x.1)
    fun x hx ↦ Set.mem_iUnion.mpr
      ⟨⟨x, hx⟩, Set.mem_smul_set.mpr ⟨1, (K_of x hx).one_mem, mul_one x⟩⟩
  let K : OpenSubgroup H := K₀ ⊓ s_x.inf (fun x ↦ K_of x.1 x.2)
  have hKc : IsCompact (K : Set H) :=
    hK₀c.of_isClosed_subset K.isClosed Set.inter_subset_left
  have hK_ker : (K : Set H) ⊆ χ.ker := Set.inter_subset_left.trans hK₀_sub
  have hf_right : ∀ x : H, ∀ k ∈ K, f (x * k) = f x := by
    intro x k hk
    by_cases hx : x ∈ Function.support (f : H → ℂ)
    · obtain ⟨x₀, hx₀s, hx₀_mem⟩ := Set.mem_iUnion₂.mp (hs_x hx)
      have hKle : K ≤ K_of x₀.1 x₀.2 :=
        inf_le_right.trans (Finset.inf_le hx₀s)
      obtain ⟨k₀, hk₀, rfl⟩ := Set.mem_smul_set.mp hx₀_mem
      have hk1 : k₀ * k ∈ K_of x₀.1 x₀.2 := (K_of x₀.1 x₀.2).toSubgroup.mul_mem hk₀ (hKle hk)
      change f (x₀.1 * k₀ * k) = f (x₀.1 * k₀)
      rw [mul_assoc, hKconst_of x₀.1 x₀.2 _ hk1, hKconst_of x₀.1 x₀.2 _ hk₀]
    · have hxk : x * k ∉ Function.support (f : H → ℂ) := by
        intro hmem
        obtain ⟨x₀, hx₀s, hx₀_mem⟩ := Set.mem_iUnion₂.mp (hs_x hmem)
        have hKle : K ≤ K_of x₀.1 x₀.2 := inf_le_right.trans (Finset.inf_le hx₀s)
        obtain ⟨k₀, hk₀, h_eq⟩ := Set.mem_smul_set.mp hx₀_mem
        have hk' : k₀ * k⁻¹ ∈ K_of x₀.1 x₀.2 :=
          (K_of x₀.1 x₀.2).toSubgroup.mul_mem hk₀ ((K_of x₀.1 x₀.2).toSubgroup.inv_mem (hKle hk))
        have h_eq' : x₀.1 * k₀ = x * k := h_eq
        have hx_eq : x = x₀.1 * (k₀ * k⁻¹) := by rw [← mul_assoc, h_eq', mul_inv_cancel_right]
        have fx_eq : f x = f x₀.1 := by rw [hx_eq]; exact hKconst_of x₀.1 x₀.2 _ hk'
        exact hx (Function.mem_support.mpr (fx_eq ▸ Function.mem_support.mp x₀.2))
      rw [Function.notMem_support.mp hx, Function.notMem_support.mp hxk]
  have hQ_disc : DiscreteTopology (H ⧸ K.toSubgroup) :=
    QuotientGroup.discreteTopology K.isOpen
  have hQ_fin : (QuotientGroup.mk '' Function.support (f : H → ℂ) :
      Set (H ⧸ K.toSubgroup)).Finite :=
    (f.isCompact_support.image QuotientGroup.continuous_mk).finite_of_discrete
  let sQ : Finset (H ⧸ K.toSubgroup) := hQ_fin.toFinset
  let rep : (H ⧸ K.toSubgroup) → H := Quotient.out
  have hf_decomp : f = ∑ q ∈ sQ, f (rep q) • SchwartzBruhat.compactOpenIndicator
      (rep q • (K : Set H)) (hKc.smul (rep q)) (K.isOpen.smul (rep q)) (1 : ℂ) := by
    have hmem_iff : ∀ (z : H) (q : H ⧸ K.toSubgroup),
        z ∈ rep q • (K : Set H) ↔ QuotientGroup.mk z = q := fun z q ↦ by
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
      have hq : QuotientGroup.mk (rep q) = q := Quotient.out_eq q
      refine ⟨fun hx ↦ ?_, fun heq ↦ ?_⟩
      · have hmk := (QuotientGroup.eq (a := rep q) (b := z)).mpr hx
        rw [hq] at hmk
        exact hmk.symm
      · subst heq
        exact QuotientGroup.eq.mp hq
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [coe_finset_sum_apply]
    by_cases hx : x ∈ Function.support (f : H → ℂ)
    · have hq₀ : QuotientGroup.mk x ∈ sQ := by simpa [sQ] using ⟨x, hx, rfl⟩
      rw [Finset.sum_eq_single (QuotientGroup.mk x) (fun q _ hne ↦ ?_) (fun h ↦ absurd hq₀ h)]
      · rw [SchwartzBruhat.smul_apply,
          SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ ((hmem_iff x _).mpr rfl),
          smul_eq_mul, mul_one]
        obtain ⟨k, hk, hxk⟩ := Set.mem_smul_set.mp ((hmem_iff x (QuotientGroup.mk x)).mpr rfl)
        have hx_eq : x = rep (QuotientGroup.mk x) * k := hxk.symm
        conv_lhs => rw [hx_eq, hf_right (rep (QuotientGroup.mk x)) k hk]
      · rw [SchwartzBruhat.smul_apply,
          SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ (mt (hmem_iff x q).mp hne.symm),
          smul_eq_mul, mul_zero]
    · rw [Function.notMem_support.mp hx]
      refine (Finset.sum_eq_zero fun q hq ↦ ?_).symm
      rw [SchwartzBruhat.smul_apply, smul_eq_mul]
      by_cases hxq : x ∈ rep q • (K : Set H)
      · obtain ⟨k, hk, rfl⟩ := Set.mem_smul_set.mp hxq
        have hx' : f (rep q * k) = 0 := by
          rw [← Function.notMem_support]
          simpa [smul_eq_mul] using hx
        rw [hf_right (rep q) k hk] at hx'
        obtain ⟨y, hy, hyq⟩ := hQ_fin.mem_toFinset.mp hq
        have hy_mem : y ∈ rep q • (K : Set H) := (hmem_iff y q).mpr hyq
        obtain ⟨k₁, hk₁, rfl⟩ := Set.mem_smul_set.mp hy_mem
        have hy' : f (rep q * k₁) ≠ 0 := by
          rw [← Function.mem_support]
          simpa [smul_eq_mul] using hy
        rw [hf_right (rep q) k₁ hk₁] at hy'
        exact absurd hx' hy'
      · rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hxq, mul_zero]
  have hterm : ∀ q : H ⧸ K.toSubgroup,
      T (SchwartzBruhat.compactOpenIndicator (rep q • (K : Set H))
        (hKc.smul (rep q)) (K.isOpen.smul (rep q)) (1 : ℂ)) =
      c * twistedHaarDistribution H χ hχ μ
        (SchwartzBruhat.compactOpenIndicator (rep q • (K : Set H))
          (hKc.smul (rep q)) (K.isOpen.smul (rep q)) (1 : ℂ)) := by
    intro q
    have hsmul : Distribution.smulPullback (rep q)
        (SchwartzBruhat.compactOpenIndicator (K : Set H) hKc K.isOpen (1 : ℂ)) =
        SchwartzBruhat.compactOpenIndicator (rep q • (K : Set H))
          (hKc.smul (rep q)) (K.isOpen.smul (rep q)) (1 : ℂ) := by
      refine DFunLike.ext _ _ fun x ↦ ?_
      rw [Distribution.smulPullback_apply]
      by_cases hx : x ∈ rep q • (K : Set H)
      · rw [SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ hx,
          SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _
            (Set.mem_smul_set_iff_inv_smul_mem.mp hx)]
      · rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hx,
          SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _
            (mt Set.mem_smul_set_iff_inv_smul_mem.mpr hx)]
    rw [← hsmul, hT (rep q), (isEquivariant_twistedHaarDistribution χ hχ μ) (rep q)]
    have hT0 : twistedHaarDistribution H χ hχ μ
        (SchwartzBruhat.compactOpenIndicator (K : Set H) hKc K.isOpen (1 : ℂ)) =
        ((μ (K : Set H)).toReal : ℂ) := by
      rw [twistedHaarDistribution_apply]
      have hint : (fun h : H ↦ (χ h : ℂ) *
          SchwartzBruhat.compactOpenIndicator (K : Set H) hKc K.isOpen (1 : ℂ) h) =
          (K : Set H).indicator (fun _ ↦ (1 : ℂ)) := by
        ext h; by_cases hh : h ∈ (K : Set H)
        · simp [hh, SchwartzBruhat.compactOpenIndicator_apply_of_mem,
            show χ h = 1 from hK_ker hh]
        · simp [hh, SchwartzBruhat.compactOpenIndicator_apply_of_notMem]
      rw [hint, integral_indicator K.isOpen.measurableSet, setIntegral_const, Complex.real_smul,
        mul_one, Measure.real_def]
    have hμK_ne : ((μ (K : Set H)).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos (K.isOpen.measure_pos μ ⟨1, K.one_mem⟩).ne' hKc.measure_lt_top.ne).ne'
    have hTK : T (SchwartzBruhat.compactOpenIndicator (K : Set H) hKc K.isOpen (1 : ℂ)) =
        c * ((μ (K : Set H)).toReal : ℂ) :=
      (div_eq_iff hμK_ne).mp (hratio K hKc hK_ker)
    rw [hT0, hTK]; ring
  rw [hf_decomp, map_sum, LinearMap.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hterm q]; ring

/-- Any involutive continuous automorphism `α : G ≃* G` on a second-countable locally compact
Hausdorff group preserves every left Haar measure `μ` on `G`. -/
theorem measure_map_involutive_mulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (α : G ≃* G) (hα_cont : Continuous α) (hα_inv : ∀ g : G, α (α g) = g) :
    Measure.map α μ = μ := by
  have hsurj : Function.Surjective α := α.surjective
  have hprop : Filter.Tendsto α (Filter.cocompact G) (Filter.cocompact G) := by
    rw [(Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact)]
    intro K hK
    refine ⟨α '' K, hK.image hα_cont, fun x hx hmem ↦ hx ⟨α x, hmem, hα_inv x⟩⟩
  have : (Measure.map α μ).IsHaarMeasure :=
    Measure.isHaarMeasure_map μ α.toMonoidHom hα_cont hsurj hprop
  obtain ⟨K₀, hK₀c, h1K₀_int, -⟩ := exists_compact_subset isOpen_univ (Set.mem_univ (1 : G))
  let Kpos : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨K₀, hK₀c⟩, ⟨1, h1K₀_int⟩⟩
  have huniq := Measure.haarMeasure_unique (Measure.map α μ) Kpos
  have huniq_μ := Measure.haarMeasure_unique μ Kpos
  let c : ℝ≥0∞ := (Measure.map α μ) K₀ / μ K₀
  have hc_pos : 0 < μ K₀ :=
    (IsOpen.measure_pos μ isOpen_interior ⟨1, h1K₀_int⟩).trans_le (measure_mono interior_subset)
  have hc_lt : μ K₀ ≠ ⊤ := hK₀c.measure_lt_top.ne
  have hKpos : (Kpos : Set G) = K₀ := rfl
  have hmap_eq : Measure.map α μ = c • μ := by
    calc Measure.map α μ = (Measure.map α μ) Kpos • Measure.haarMeasure Kpos := huniq
      _ = (c * μ K₀) • Measure.haarMeasure Kpos := by
        rw [hKpos]
        dsimp only [c]
        rw [ENNReal.div_mul_cancel hc_pos.ne' hc_lt]
      _ = c • (μ Kpos • Measure.haarMeasure Kpos) := by rw [hKpos, smul_smul]
      _ = c • μ := by rw [← huniq_μ]
  have hmap_sq : Measure.map α (Measure.map α μ) = μ := by
    rw [Measure.map_map hα_cont.measurable hα_cont.measurable]
    have hid : (α ∘ α) = id := funext hα_inv
    rw [hid, Measure.map_id]
  have hc2 : c * c * μ K₀ = 1 * μ K₀ := by
    have h1 := congrArg (fun ν : Measure G ↦ ν K₀) hmap_sq
    rw [hmap_eq, Measure.map_smul, hmap_eq] at h1
    · simpa [smul_smul, mul_assoc] using h1
    · exact hα_cont.aemeasurable
  have hc_sq : c * c = 1 := by
    rw [← ENNReal.mul_left_inj hc_pos.ne' hc_lt]
    exact hc2
  have hc_top : c ≠ ⊤ := fun htop ↦ by simp [htop] at hc_sq
  have hc_eq : c = 1 := by
    have hcoe : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc_top
    have hr : (c.toNNReal : ℝ) * (c.toNNReal : ℝ) = 1 := by
      have hsq : ((c.toNNReal * c.toNNReal : ℝ≥0) : ℝ≥0∞) = 1 := by
        simpa [ENNReal.coe_mul, hcoe] using hc_sq
      exact_mod_cast (ENNReal.coe_eq_one.mp hsq)
    have hcr : (c.toNNReal : ℝ) = 1 := by nlinarith [c.toNNReal.coe_nonneg]
    rw [← hcoe, ENNReal.coe_eq_one]
    exact NNReal.coe_injective hcr
  rw [hmap_eq, hc_eq, one_smul]

/-- Every Schwartz–Bruhat function on a nonarchimedean locally compact Hausdorff group is left-`K`
invariant for some compact open subgroup `K`. -/
lemma exists_compact_openSubgroup_left_invariant {H : Type*} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] (φ : SchwartzBruhat H ℂ) :
    ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧ ∀ k ∈ K, ∀ x : H, φ (k * x) = φ x := by
  obtain ⟨K₀, hK₀c, -⟩ := Representation.exists_compact_openSubgroup_subset
    (isOpen_univ.mem_nhds (Set.mem_univ (1 : H)))
  have hc : ∀ x : Function.support (φ : H → ℂ),
      ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧ ∀ k ∈ K, ∀ y ∈ (K : Set H),
        φ (k * (y * x.1)) = φ (y * x.1) := by
    intro x
    let U : Set H := φ ⁻¹' {φ x.1}
    have hUo : IsOpen U := φ.isLocallyConstant {φ x.1}
    have hxU : x.1 ∈ U := rfl
    have hnhd : (fun p : H × H ↦ p.1 * (p.2 * x.1)) ⁻¹' U ∈ 𝓝 ((1 : H), (1 : H)) :=
      ((continuous_fst.mul (continuous_snd.mul continuous_const)).continuousAt).preimage_mem_nhds
        (hUo.mem_nhds (by simpa using hxU))
    rw [nhds_prod_eq] at hnhd
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.mp hnhd
    obtain ⟨K, hKc, hK_sub⟩ := Representation.exists_compact_openSubgroup_subset
      (Filter.inter_mem hU₁ hU₂)
    refine ⟨K, hKc, fun k hk y hy ↦ ?_⟩
    have h1 : k * (y * x.1) ∈ U := hU₁₂ (Set.mk_mem_prod (hK_sub hk).1 (hK_sub hy).2)
    have h2 : y * x.1 ∈ U := by
      simpa [one_mul] using hU₁₂ (Set.mk_mem_prod (hK_sub K.one_mem).1 (hK_sub hy).2)
    exact (Set.mem_preimage.mp h1).trans (Set.mem_preimage.mp h2).symm
  choose K_of _hKc_of hKconst_of using hc
  obtain ⟨s_x, hs_x⟩ := φ.isCompact_support.elim_finite_subcover
    (fun x : Function.support (φ : H → ℂ) ↦
      (Homeomorph.mulRight x.1) '' (K_of x : Set H))
    (fun x ↦ (Homeomorph.mulRight x.1).isOpenMap _ (K_of x).isOpen)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (1 : H), (K_of ⟨x, hx⟩).one_mem, one_mul x⟩
  let K : OpenSubgroup H := K₀ ⊓ s_x.inf (fun x ↦ K_of x)
  refine ⟨K, hK₀c.of_isClosed_subset K.isClosed Set.inter_subset_left, fun k hk x ↦ ?_⟩
  by_cases hx : x ∈ Function.support (φ : H → ℂ)
  · obtain ⟨x₀, hx₀s, k₀, hk₀, rfl⟩ := Set.mem_iUnion₂.mp (hs_x hx)
    have hKle : K ≤ K_of x₀ := inf_le_right.trans (Finset.inf_le hx₀s)
    exact hKconst_of x₀ k (hKle hk) k₀ hk₀
  · have hkx : k * x ∉ Function.support (φ : H → ℂ) := by
      intro hmem
      obtain ⟨x₀, hx₀s, k₀, hk₀, h_eq⟩ := Set.mem_iUnion₂.mp (hs_x hmem)
      have hKle : K ≤ K_of x₀ := inf_le_right.trans (Finset.inf_le hx₀s)
      have h_eq' : k₀ * x₀.1 = k * x := h_eq
      have hxk_eq : x = (k⁻¹ * k₀) * x₀.1 := by
        calc x = k⁻¹ * (k * x) := (inv_mul_cancel_left k x).symm
          _ = k⁻¹ * (k₀ * x₀.1) := by rw [← h_eq']
          _ = (k⁻¹ * k₀) * x₀.1 := (mul_assoc _ _ _).symm
      have hk' : k⁻¹ * k₀ ∈ K_of x₀ := (K_of x₀).toSubgroup.mul_mem
        ((K_of x₀).toSubgroup.inv_mem (hKle hk)) hk₀
      have h1 := hKconst_of x₀ k (hKle hk) (k⁻¹ * k₀) hk'
      have hmul_eq : k * (k⁻¹ * k₀) * x₀.1 = k₀ * x₀.1 := by
        rw [mul_inv_cancel_left]
      rw [← mul_assoc] at h1
      rw [hmul_eq, ← hxk_eq, h_eq'] at h1
      have hx_ne : φ x ≠ 0 := by
        rw [← h1]
        exact Function.mem_support.mp hmem
      exact hx (Function.mem_support.mpr hx_ne)
    rw [Function.notMem_support.mp hx, Function.notMem_support.mp hkx]

/-- Orbit lifting map `A(φ)(h • z₀) = ∫ s : S, φ (h * s) ∂μ_S` from `SchwartzBruhat H ℂ` to
`SchwartzBruhat Z ℂ` on a homogeneous space `Z = H • z₀`. -/
@[expose] noncomputable def orbitLift {H Z : Type*} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [MulAction H Z] (hsmul : ∀ (g : H), Continuous (fun z : Z ↦ g • z))
    (hact : ∀ (z : Z), Continuous (fun g : H ↦ g • z))
    (z₀ : Z) (htrans : ∀ z : Z, ∃ h : H, h • z₀ = z)
    (μ_S : Measure (MulAction.stabilizer H z₀)) [μ_S.IsHaarMeasure] :
    SchwartzBruhat H ℂ →ₗ[ℂ] SchwartzBruhat Z ℂ where
  toFun φ :=
    { toFun := fun z ↦
        let h := Classical.choose (htrans z)
        ∫ s : MulAction.stabilizer H z₀, φ (h * (s : H)) ∂μ_S
      isLocallyConstant' := by
        rw [IsLocallyConstant.iff_exists_open]
        intro z
        obtain ⟨K, -, hK_inv⟩ := exists_compact_openSubgroup_left_invariant φ
        have hopen : IsOpen ((fun g : H ↦ g • z) '' (K : Set H)) := by
          obtain ⟨h₀, rfl⟩ := htrans z
          have himg : ((fun g : H ↦ g • (h₀ • z₀)) '' (K : Set H)) =
              (fun g : H ↦ g • z₀) '' ((Homeomorph.mulRight h₀) '' (K : Set H)) := by
            ext w; simp only [Set.mem_image]
            exact ⟨fun ⟨k, hk, hw⟩ ↦ ⟨k * h₀, ⟨k, hk, rfl⟩, by rw [← hw, mul_smul]⟩,
              fun ⟨_, ⟨k, hk, hkh⟩, hw⟩ ↦ ⟨k, hk, by
                rw [← hw, ← hkh]
                exact (mul_smul k h₀ z₀).symm⟩⟩
          rw [himg]
          exact isOpenMap_orbit_of_sigmaCompact hsmul hact z₀ htrans _
            ((Homeomorph.mulRight h₀).isOpenMap _ K.isOpen)
        refine ⟨(fun g : H ↦ g • z) '' (K : Set H), hopen, ⟨1, K.one_mem, one_smul H z⟩, ?_⟩
        rintro _ ⟨k, hk, rfl⟩
        dsimp only
        let h1 := Classical.choose (htrans (k • z))
        let h2 := Classical.choose (htrans z)
        have hh1 : h1 • z₀ = k • z := Classical.choose_spec (htrans (k • z))
        have hh2 : h2 • z₀ = z := Classical.choose_spec (htrans z)
        have hstab : (k * h2)⁻¹ * h1 ∈ MulAction.stabilizer H z₀ := by
          change ((k * h2)⁻¹ * h1) • z₀ = z₀
          rw [mul_smul, hh1, ← hh2, ← mul_smul, ← mul_smul, mul_assoc, inv_mul_cancel, one_smul]
        let s₀ : MulAction.stabilizer H z₀ := ⟨(k * h2)⁻¹ * h1, hstab⟩
        have heq_mul : ∀ s : MulAction.stabilizer H z₀,
            h1 * (s : H) = k * (h2 * ((s₀ * s : MulAction.stabilizer H z₀) : H)) := fun s ↦ by
          change h1 * (s : H) = k * (h2 * ((k * h2)⁻¹ * h1 * (s : H)))
          group
        have hstep : ∫ s : MulAction.stabilizer H z₀, φ (h1 * (s : H)) ∂μ_S =
            ∫ s : MulAction.stabilizer H z₀,
              φ (h2 * ((s₀ * s : MulAction.stabilizer H z₀) : H)) ∂μ_S := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [heq_mul s, hK_inv k hk]
        rw [hstep]
        exact MeasureTheory.integral_mul_left_eq_self
          (fun s : MulAction.stabilizer H z₀ ↦ φ (h2 * (s : H))) s₀
      hasCompactSupport' := by
        refine HasCompactSupport.of_support_subset_isCompact
          (φ.isCompact_tsupport.image (hact z₀)) fun z hz ↦ ?_
        dsimp only at hz
        let h := Classical.choose (htrans z)
        have hh : h • z₀ = z := Classical.choose_spec (htrans z)
        have hex : ∃ s : MulAction.stabilizer H z₀, φ (h * (s : H)) ≠ 0 := by
          by_contra h0
          push Not at h0
          have hint0 : ∫ s : MulAction.stabilizer H z₀, φ (h * (s : H)) ∂μ_S = 0 := by
            simp [h0]
          exact hz hint0
        obtain ⟨s, hs⟩ := hex
        refine ⟨h * (s : H), subset_tsupport _ hs, ?_⟩
        change (h * (s : H)) • z₀ = z
        rw [mul_smul, s.2, hh] }
  map_add' φ₁ φ₂ := DFunLike.ext _ _ fun z ↦ by
    dsimp only [SchwartzBruhat.add_apply]
    let h := Classical.choose (htrans z)
    have h_int : ∀ φ : SchwartzBruhat H ℂ,
        Integrable (fun s : MulAction.stabilizer H z₀ ↦ φ (h * (s : H))) μ_S := fun φ ↦ by
      have hcont : Continuous (fun s : MulAction.stabilizer H z₀ ↦ φ (h * (s : H))) :=
        φ.continuous.comp (continuous_const.mul continuous_subtype_val)
      refine hcont.integrable_of_hasCompactSupport ?_
      have hcs : IsCompact ((Subtype.val ⁻¹' ((Homeomorph.mulLeft h) ⁻¹' tsupport (φ : H → ℂ)) :
          Set (MulAction.stabilizer H z₀))) := by
        have hcl : IsClosed ((MulAction.stabilizer H z₀ : Subgroup H) : Set H) :=
          isClosed_eq (hact z₀) continuous_const
        have himg_comp : IsCompact ((Homeomorph.mulLeft h) ⁻¹' tsupport (φ : H → ℂ)) :=
          (Homeomorph.mulLeft h).isClosedEmbedding.isProperMap.isCompact_preimage
            φ.isCompact_tsupport
        exact hcl.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage himg_comp
      exact HasCompactSupport.of_support_subset_isCompact hcs fun s hs ↦
        subset_tsupport _ hs
    exact integral_add (h_int φ₁) (h_int φ₂)
  map_smul' c φ := DFunLike.ext _ _ fun z ↦ by
    dsimp only [SchwartzBruhat.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

lemma orbitLift_apply {H Z : Type*} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [MulAction H Z] (hsmul : ∀ (g : H), Continuous (fun z : Z ↦ g • z))
    (hact : ∀ (z : Z), Continuous (fun g : H ↦ g • z))
    (z₀ : Z) (htrans : ∀ z : Z, ∃ h : H, h • z₀ = z)
    (μ_S : Measure (MulAction.stabilizer H z₀)) [μ_S.IsHaarMeasure]
    (φ : SchwartzBruhat H ℂ) (h : H) :
    orbitLift hsmul hact z₀ htrans μ_S φ (h • z₀) =
      ∫ s : MulAction.stabilizer H z₀, φ (h * (s : H)) ∂μ_S := by
  change ∫ s : MulAction.stabilizer H z₀, φ (Classical.choose (htrans (h • z₀)) * (s : H)) ∂μ_S =
    ∫ s : MulAction.stabilizer H z₀, φ (h * (s : H)) ∂μ_S
  let h₁ := Classical.choose (htrans (h • z₀))
  have hh₁ : h₁ • z₀ = h • z₀ := Classical.choose_spec (htrans (h • z₀))
  have hstab : h⁻¹ * h₁ ∈ MulAction.stabilizer H z₀ := by
    change (h⁻¹ * h₁) • z₀ = z₀; rw [mul_smul, hh₁, inv_smul_smul]
  let s₀ : MulAction.stabilizer H z₀ := ⟨h⁻¹ * h₁, hstab⟩
  have heq : ∀ s : MulAction.stabilizer H z₀,
      Classical.choose (htrans (h • z₀)) * (s : H) =
        h * ((s₀ * s : MulAction.stabilizer H z₀) : H) := fun s ↦ by
    change h₁ * (s : H) = h * (h⁻¹ * h₁ * (s : H)); group
  simp_rw [heq]
  exact MeasureTheory.integral_mul_left_eq_self
    (fun s : MulAction.stabilizer H z₀ ↦ φ (h * (s : H))) s₀

lemma orbitLift_smulPullback {H Z : Type*} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [MulAction H Z] [ContinuousConstSMul H Z]
    (hsmul : ∀ (g : H), Continuous (fun z : Z ↦ g • z))
    (hact : ∀ (z : Z), Continuous (fun g : H ↦ g • z))
    (z₀ : Z) (htrans : ∀ z : Z, ∃ h : H, h • z₀ = z)
    (μ_S : Measure (MulAction.stabilizer H z₀)) [μ_S.IsHaarMeasure]
    (h₀ : H) (φ : SchwartzBruhat H ℂ) :
    orbitLift hsmul hact z₀ htrans μ_S (Distribution.smulPullback h₀ φ) =
      Distribution.smulPullback h₀ (orbitLift hsmul hact z₀ htrans μ_S φ) := by
  refine DFunLike.ext _ _ fun z ↦ ?_
  obtain ⟨h, rfl⟩ := htrans z
  rw [Distribution.smulPullback_apply, orbitLift_apply]
  have hinv : h₀⁻¹ • (h • z₀) = (h₀⁻¹ * h) • z₀ := (mul_smul h₀⁻¹ h z₀).symm
  rw [hinv, orbitLift_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [Distribution.smulPullback_apply, smul_eq_mul, mul_assoc]

lemma orbitLift_surjective {H Z : Type*} [Group H] [TopologicalSpace H]
    [T2Space H] [LocallyCompactSpace H] [ZeroDimensionalSpace H]
    [NonarchimedeanGroup H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [MulAction H Z] (hsmul : ∀ (g : H), Continuous (fun z : Z ↦ g • z))
    (hact : ∀ (z : Z), Continuous (fun g : H ↦ g • z))
    (z₀ : Z) (htrans : ∀ z : Z, ∃ h : H, h • z₀ = z)
    (μ_S : Measure (MulAction.stabilizer H z₀)) [μ_S.IsHaarMeasure] :
    Function.Surjective (orbitLift hsmul hact z₀ htrans μ_S) := by
  classical
  intro f
  let q : H → Z := fun h ↦ h • z₀
  have hq_open : IsOpenMap q := isOpenMap_orbit_of_sigmaCompact hsmul hact z₀ htrans
  have hq_cont : Continuous q := hact z₀
  have hcov_m : ∀ m : ℕ, ∃ (W : Set H), IsCompact W ∧ IsOpen W ∧ compactCovering H m ⊆ W := by
    intro m
    choose U hUc hUo hxU _ using fun x : H ↦
      exists_isCompact_isOpen_mem_subset (X := H) isOpen_univ (Set.mem_univ x)
    obtain ⟨s, hs⟩ := (isCompact_compactCovering H m).elim_finite_subcover U hUo fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, hxU x⟩
    exact ⟨⋃ x ∈ s, U x, s.isCompact_biUnion fun x _ ↦ hUc x, isOpen_biUnion fun x _ ↦ hUo x, hs⟩
  choose W hWc hWo hWcov using hcov_m
  obtain ⟨s_m, hs_m⟩ := f.isCompact_support.elim_finite_subcover (fun m : ℕ ↦ q '' W m)
    (fun m ↦ hq_open _ (hWo m)) fun z _ ↦ by
      obtain ⟨h, rfl⟩ := htrans z
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (iUnion_compactCovering H ▸ Set.mem_univ h)
      exact Set.mem_iUnion.mpr ⟨m, h, hWcov m hm, rfl⟩
  let C : Set H := (⋃ m ∈ s_m, W m) ∩ q ⁻¹' Function.support (f : Z → ℂ)
  have hsupp_open : IsOpen (Function.support (f : Z → ℂ)) := f.isOpen_support
  have hsupp_closed : IsClosed (Function.support (f : Z → ℂ)) := f.isClosed_support
  have hCc : IsCompact C :=
    (s_m.isCompact_biUnion fun m _ ↦ hWc m).inter_right (hsupp_closed.preimage hq_cont)
  have hCo : IsOpen C :=
    (isOpen_biUnion fun m _ ↦ hWo m).inter (hsupp_open.preimage hq_cont)
  let ψ₀ : SchwartzBruhat Z ℂ :=
    orbitLift hsmul hact z₀ htrans μ_S (SchwartzBruhat.compactOpenIndicator C hCc hCo (1 : ℂ))
  have hψ₀_pos : ∀ z ∈ Function.support (f : Z → ℂ),
      ∃ r : ℝ, 0 < r ∧ ψ₀ z = (r : ℂ) := by
    intro z hz
    obtain ⟨m, hm, h, hhW, rfl⟩ := Set.mem_iUnion₂.mp (hs_m hz)
    have hhC : h ∈ C := ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hhW⟩, hz⟩
    let E : Set (MulAction.stabilizer H z₀) := {s | h * (s : H) ∈ C}
    have hEo : IsOpen E := hCo.preimage (continuous_const.mul continuous_subtype_val)
    have hEc : IsCompact E := by
      have hcl : IsClosed ((MulAction.stabilizer H z₀ : Subgroup H) : Set H) :=
        isClosed_eq (hact z₀) continuous_const
      exact hcl.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
        ((Homeomorph.mulLeft h).isClosedEmbedding.isProperMap.isCompact_preimage hCc)
    have h1E : (1 : MulAction.stabilizer H z₀) ∈ E := by simpa [E] using hhC
    have hμE_pos : 0 < (μ_S E).toReal :=
      ENNReal.toReal_pos (hEo.measure_pos μ_S ⟨1, h1E⟩).ne' hEc.measure_lt_top.ne
    refine ⟨(μ_S E).toReal, hμE_pos, ?_⟩
    change orbitLift hsmul hact z₀ htrans μ_S
      (SchwartzBruhat.compactOpenIndicator C hCc hCo (1 : ℂ)) (h • z₀) = _
    rw [orbitLift_apply]
    have hint : (fun s : MulAction.stabilizer H z₀ ↦
        SchwartzBruhat.compactOpenIndicator C hCc hCo (1 : ℂ) (h * (s : H))) =
        E.indicator (fun _ ↦ (1 : ℂ)) := by
      ext s; by_cases hs : s ∈ E
      · rw [SchwartzBruhat.compactOpenIndicator_apply_of_mem hCc hCo (1 : ℂ) hs,
          Set.indicator_of_mem hs]
      · rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem hCc hCo (1 : ℂ) hs,
          Set.indicator_of_notMem hs]
    rw [hint, integral_indicator hEo.measurableSet, setIntegral_const, Complex.real_smul,
      mul_one, Measure.real_def]
  let gFun : Z → ℂ := fun z ↦ if z ∈ Function.support (f : Z → ℂ) then f z / ψ₀ z else 0
  have hgFun_lc : IsLocallyConstant gFun := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z
    by_cases hz : z ∈ Function.support (f : Z → ℂ)
    · refine ⟨Function.support (f : Z → ℂ) ∩ (f ⁻¹' {f z} ∩ ψ₀ ⁻¹' {ψ₀ z}),
        hsupp_open.inter ((f.isLocallyConstant {f z}).inter (ψ₀.isLocallyConstant {ψ₀ z})),
        ⟨hz, rfl, rfl⟩, ?_⟩
      rintro y ⟨hy, hy₁, hy₂⟩
      simp only [gFun, hy, hz, ↓reduceIte]
      rw [Set.mem_preimage.mp hy₁, Set.mem_preimage.mp hy₂]
    · refine ⟨(Function.support (f : Z → ℂ))ᶜ, hsupp_closed.isOpen_compl, hz, ?_⟩
      intro y hy
      have hy' : y ∉ Function.support (f : Z → ℂ) := hy
      simp only [gFun, hy', hz, ↓reduceIte]
  let φ : SchwartzBruhat H ℂ :=
    { toFun := fun h ↦ gFun (q h) * SchwartzBruhat.compactOpenIndicator C hCc hCo (1 : ℂ) h
      isLocallyConstant' := (hgFun_lc.comp_continuous hq_cont).mul
        (SchwartzBruhat.compactOpenIndicator C hCc hCo (1 : ℂ)).isLocallyConstant
      hasCompactSupport' :=
        (SchwartzBruhat.compactOpenIndicator C hCc hCo (1 : ℂ)).hasCompactSupport.mul_left }
  refine ⟨φ, DFunLike.ext _ _ fun z ↦ ?_⟩
  obtain ⟨h, rfl⟩ := htrans z
  rw [orbitLift_apply]
  have heq : (fun s : MulAction.stabilizer H z₀ ↦ φ (h * (s : H))) =
      fun s : MulAction.stabilizer H z₀ ↦ gFun (q h) *
        SchwartzBruhat.compactOpenIndicator C hCc hCo (1 : ℂ) (h * (s : H)) := by
    ext s; change gFun (q (h * (s : H))) * _ = _
    have hs2 : (s : H) • z₀ = z₀ := s.2
    have hq_eq : q (h * (s : H)) = q h := by dsimp only [q]; rw [mul_smul, hs2]
    rw [hq_eq]
  rw [heq, integral_const_mul]
  have hψ_val : ∫ s : MulAction.stabilizer H z₀,
      SchwartzBruhat.compactOpenIndicator C hCc hCo (1 : ℂ) (h * (s : H)) ∂μ_S = ψ₀ (q h) :=
    (orbitLift_apply hsmul hact z₀ htrans μ_S
      (SchwartzBruhat.compactOpenIndicator C hCc hCo (1 : ℂ)) h).symm
  rw [hψ_val]
  by_cases hz : q h ∈ Function.support (f : Z → ℂ)
  · obtain ⟨r, hr_pos, hr_eq⟩ := hψ₀_pos (q h) hz
    have hψ_ne : ψ₀ (q h) ≠ 0 := hr_eq ▸ Complex.ofReal_ne_zero.mpr hr_pos.ne'
    change gFun (q h) * ψ₀ (q h) = f (q h)
    simp only [gFun, hz, ↓reduceIte, div_mul_cancel₀ _ hψ_ne]
  · change gFun (q h) * ψ₀ (q h) = f (q h)
    simp only [gFun, hz, ↓reduceIte, zero_mul]
    exact (Function.notMem_support.mp hz).symm

/-- **Orbitwise Vanishing Criterion I (Nontrivial Stabilizer Character)**: if a unimodular
`σ`-compact nonarchimedean `l`-group `H` acts continuously and transitively on an `l`-space `Z`
with basepoint `z₀`, and the stabilizer `S` contains an element `s₀` with `χ s₀ ≠ 1` preserving
the Haar measure `μ_S` on the right, then every `(H, χ)`-equivariant distribution on `Z` is `0`. -/
theorem vanish_equivariant_of_nontrivial_stab {H Z : Type*} [Group H] [TopologicalSpace H]
    [T2Space H] [LocallyCompactSpace H] [ZeroDimensionalSpace H]
    [NonarchimedeanGroup H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ_H : Measure H) [μ_H.IsHaarMeasure]
    (hμH_right : ∀ h : H, Measure.map (· * h) μ_H = μ_H)
    [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [MulAction H Z] [ContinuousConstSMul H Z]
    (hsmul : ∀ (g : H), Continuous (fun z : Z ↦ g • z))
    (hact : ∀ (z : Z), Continuous (fun g : H ↦ g • z))
    (z₀ : Z) (htrans : ∀ z : Z, ∃ h : H, h • z₀ = z)
    (μ_S : Measure (MulAction.stabilizer H z₀)) [μ_S.IsHaarMeasure]
    (χ : H →* ℂˣ) (hχ : Continuous (fun h : H ↦ (χ h : ℂ)))
    (s₀ : MulAction.stabilizer H z₀) (hs₀_ne : χ (s₀ : H) ≠ 1)
    (hμS_right : Measure.map (· * s₀) μ_S = μ_S)
    (D : Distribution Z ℂ) (hD : Distribution.IsEquivariant H χ D) : D = 0 := by
  let A := orbitLift hsmul hact z₀ htrans μ_S
  let D_H : Distribution H ℂ := D.comp A
  have hD_H : Distribution.IsEquivariant H χ D_H := fun h φ ↦ by
    change D (A (Distribution.smulPullback h φ)) = (χ h : ℂ) * D (A φ)
    rw [orbitLift_smulPullback, hD h (A φ)]
  obtain ⟨c, hc⟩ := eq_smul_haarIntegral_of_equivariant χ hχ μ_H D_H hD_H
  have hc0 : c = 0 := by
    have hker_open : IsOpen ((χ.ker : Subgroup H) : Set H) := isOpen_ker_of_continuous_hom χ hχ
    obtain ⟨K₀, hK₀c, hK₀_sub⟩ := Representation.exists_compact_openSubgroup_subset
      (hker_open.mem_nhds (χ.ker.one_mem))
    let φ : SchwartzBruhat H ℂ :=
      SchwartzBruhat.compactOpenIndicator (K₀ : Set H) hK₀c K₀.isOpen (1 : ℂ)
    let φR : SchwartzBruhat H ℂ :=
      SchwartzBruhat.compHomeomorph (Homeomorph.mulRight (s₀ : H)) φ
    have hA_eq : A φR = A φ := DFunLike.ext _ _ fun z ↦ by
      obtain ⟨h, rfl⟩ := htrans z
      change orbitLift hsmul hact z₀ htrans μ_S φR (h • z₀) =
        orbitLift hsmul hact z₀ htrans μ_S φ (h • z₀)
      rw [orbitLift_apply, orbitLift_apply]
      have hmeas : AEMeasurable (· * s₀ : MulAction.stabilizer H z₀ → _) μ_S :=
        (continuous_id.mul continuous_const).aemeasurable
      have h1 : ∫ s : MulAction.stabilizer H z₀, φR (h * (s : H)) ∂μ_S =
          ∫ s : MulAction.stabilizer H z₀, φ (h * ((s * s₀ : MulAction.stabilizer H z₀) : H))
            ∂μ_S := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        change φ (h * (s : H) * (s₀ : H)) = φ (h * ((s : H) * (s₀ : H)))
        rw [mul_assoc]
      rw [h1]
      have haesm : AEStronglyMeasurable
          (fun s : MulAction.stabilizer H z₀ ↦ φ (h * (s : H))) (Measure.map (· * s₀) μ_S) :=
        (φ.continuous.comp (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable
      have hint := MeasureTheory.integral_map hmeas haesm
      rw [hμS_right] at hint
      exact hint.symm
    have hDR : D_H φR = D_H φ := by change D (A φR) = D (A φ); rw [hA_eq]
    have hT0R : twistedHaarDistribution H χ hχ μ_H φR =
        ((χ (s₀ : H) : ℂ)⁻¹) * twistedHaarDistribution H χ hχ μ_H φ := by
      rw [twistedHaarDistribution_apply, twistedHaarDistribution_apply]
      have hmeas : AEMeasurable (· * (s₀ : H) : H → H) μ_H :=
        (continuous_id.mul continuous_const).aemeasurable
      have h1 : ∫ h : H, (χ h : ℂ) * φR h ∂μ_H =
          ((χ (s₀ : H) : ℂ)⁻¹) * ∫ h : H, (χ (h * (s₀ : H)) : ℂ) * φ (h * (s₀ : H)) ∂μ_H := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
        change (χ h : ℂ) * φ (h * (s₀ : H)) =
          (χ (s₀ : H) : ℂ)⁻¹ * ((χ (h * (s₀ : H)) : ℂ) * φ (h * (s₀ : H)))
        rw [MonoidHom.map_mul χ h (s₀ : H), Units.val_mul]
        calc (χ h : ℂ) * φ (h * (s₀ : H))
            = (χ h : ℂ) * (((χ (s₀ : H) : ℂ)⁻¹ * (χ (s₀ : H) : ℂ)) * φ (h * (s₀ : H))) := by
              rw [inv_mul_cancel₀ (χ (s₀ : H)).ne_zero, one_mul]
          _ = (χ (s₀ : H) : ℂ)⁻¹ * ((χ h : ℂ) * (χ (s₀ : H) : ℂ) * φ (h * (s₀ : H))) := by ring
      rw [h1]
      have haesm : AEStronglyMeasurable (fun y : H ↦ (χ y : ℂ) * φ y)
          (Measure.map (· * (s₀ : H)) μ_H) :=
        (hχ.mul φ.continuous).aestronglyMeasurable
      have hint := MeasureTheory.integral_map hmeas haesm
      rw [hμH_right (s₀ : H)] at hint
      rw [← hint]
    have hceq : c * (((χ (s₀ : H) : ℂ)⁻¹) * twistedHaarDistribution H χ hχ μ_H φ) =
        c * twistedHaarDistribution H χ hχ μ_H φ := by
      have h1 := LinearMap.congr_fun hc φR
      have h2 := LinearMap.congr_fun hc φ
      rw [hDR, h2] at h1
      simpa [hT0R] using h1.symm
    have hT0_pos : twistedHaarDistribution H χ hχ μ_H φ ≠ 0 := by
      rw [twistedHaarDistribution_apply]
      have hint : (fun h : H ↦ (χ h : ℂ) * φ h) = (K₀ : Set H).indicator (fun _ ↦ (1 : ℂ)) := by
        ext h; by_cases hh : h ∈ (K₀ : Set H)
        · simp [φ, hh, show χ h = 1 from hK₀_sub hh]
        · simp [φ, hh]
      rw [hint, integral_indicator K₀.isOpen.measurableSet, setIntegral_const, Complex.real_smul,
        mul_one, Measure.real_def]
      exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
        (K₀.isOpen.measure_pos μ_H ⟨1, K₀.one_mem⟩).ne' hK₀c.measure_lt_top.ne).ne'
    have hne1 : (χ (s₀ : H) : ℂ)⁻¹ - 1 ≠ 0 := fun h0 ↦ hs₀_ne <| Units.ext <| by
      have hinv : (χ (s₀ : H) : ℂ)⁻¹ = 1 := sub_eq_zero.mp h0
      simpa using congrArg Inv.inv hinv
    have hmul0 : c * ((χ (s₀ : H) : ℂ)⁻¹ - 1) * twistedHaarDistribution H χ hχ μ_H φ = 0 := by
      linear_combination hceq
    rcases mul_eq_zero.mp hmul0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with hc0' | hbad
      · exact hc0'
      · exact absurd hbad hne1
    · exact absurd h3 hT0_pos
  refine LinearMap.ext fun f ↦ ?_
  obtain ⟨φ, rfl⟩ := orbitLift_surjective hsmul hact z₀ htrans μ_S f
  change D_H φ = 0
  rw [hc, hc0, zero_smul, LinearMap.zero_apply]

/-- **Orbitwise Vanishing Criterion II (Fixed Basepoint under Involutive Automorphism)**:
if `ι : Z ≃ₜ Z` is a continuous involution fixing `z₀`, normalizing the `H`-action via an
involutive continuous automorphism `α : H ≃* H` preserving `χ`, then every `(H, χ)`-equivariant,
`ι`-anti-invariant distribution on `Z` is `0`. -/
theorem vanish_antiInvariant_equivariant_of_fixed_point {H Z : Type*} [Group H]
    [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H] [ZeroDimensionalSpace H]
    [NonarchimedeanGroup H] [SigmaCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ_H : Measure H) [μ_H.IsHaarMeasure]
    [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
    [MulAction H Z] [ContinuousConstSMul H Z]
    (hsmul : ∀ (g : H), Continuous (fun z : Z ↦ g • z))
    (hact : ∀ (z : Z), Continuous (fun g : H ↦ g • z))
    (z₀ : Z) (htrans : ∀ z : Z, ∃ h : H, h • z₀ = z)
    (μ_S : Measure (MulAction.stabilizer H z₀)) [μ_S.IsHaarMeasure]
    (χ : H →* ℂˣ) (hχ : Continuous (fun h : H ↦ (χ h : ℂ)))
    (ι : Z ≃ₜ Z) (hιz₀ : ι z₀ = z₀)
    (α : H ≃* H) (hα_cont : Continuous α) (hα_inv : ∀ h : H, α (α h) = h)
    (hact_ι : ∀ (h : H) (z : Z), ι (h • z) = α h • ι z) (hχ_α : ∀ h : H, χ (α h) = χ h)
    (D : Distribution Z ℂ) (hD : Distribution.IsEquivariant H χ D)
    (hD_anti : Distribution.pushforward ι D = -D) : D = 0 := by
  let A := orbitLift hsmul hact z₀ htrans μ_S
  let D_H : Distribution H ℂ := D.comp A
  have hD_H : Distribution.IsEquivariant H χ D_H := fun h φ ↦ by
    change D (A (Distribution.smulPullback h φ)) = (χ h : ℂ) * D (A φ)
    rw [orbitLift_smulPullback, hD h (A φ)]
  obtain ⟨c, hc⟩ := eq_smul_haarIntegral_of_equivariant χ hχ μ_H D_H hD_H
  have hα_H : Measure.map α μ_H = μ_H :=
    measure_map_involutive_mulEquiv μ_H α hα_cont hα_inv
  have hαS_mem : ∀ s : MulAction.stabilizer H z₀, α (s : H) ∈ MulAction.stabilizer H z₀ := by
    intro s; change α (s : H) • z₀ = z₀
    have hs2 : (s : H) • z₀ = z₀ := s.2
    calc α (s : H) • z₀ = α (s : H) • ι z₀ := by rw [hιz₀]
      _ = ι ((s : H) • z₀) := (hact_ι (s : H) z₀).symm
      _ = ι z₀ := by rw [hs2]
      _ = z₀ := hιz₀
  let α_S : MulAction.stabilizer H z₀ ≃* MulAction.stabilizer H z₀ :=
    { toFun := fun s ↦ ⟨α (s : H), hαS_mem s⟩
      invFun := fun s ↦ ⟨α (s : H), hαS_mem s⟩
      left_inv := fun s ↦ Subtype.ext (hα_inv (s : H))
      right_inv := fun s ↦ Subtype.ext (hα_inv (s : H))
      map_mul' := fun s₁ s₂ ↦ Subtype.ext (map_mul α (s₁ : H) (s₂ : H)) }
  have hcl : IsClosed ((MulAction.stabilizer H z₀ : Subgroup H) : Set H) :=
    isClosed_eq (hact z₀) continuous_const
  have : LocallyCompactSpace (MulAction.stabilizer H z₀) := hcl.locallyCompactSpace
  have : SecondCountableTopology (MulAction.stabilizer H z₀) :=
    inferInstanceAs (SecondCountableTopology {x : H // x ∈ (MulAction.stabilizer H z₀ : Set H)})
  have hαS_cont : Continuous α_S := (hα_cont.comp continuous_subtype_val).subtype_mk _
  have hα_S : Measure.map α_S μ_S = μ_S :=
    measure_map_involutive_mulEquiv μ_S α_S hαS_cont fun s ↦ Subtype.ext (hα_inv (s : H))
  let αHomeo : H ≃ₜ H :=
    { toFun := α, invFun := α, left_inv := hα_inv, right_inv := hα_inv,
      continuous_toFun := hα_cont, continuous_invFun := hα_cont }
  have hA_comp : ∀ φ : SchwartzBruhat H ℂ,
      A (SchwartzBruhat.compHomeomorph αHomeo φ) = SchwartzBruhat.compHomeomorph ι (A φ) := by
    intro φ
    refine DFunLike.ext _ _ fun z ↦ ?_
    obtain ⟨h, rfl⟩ := htrans z
    rw [SchwartzBruhat.compHomeomorph_apply, hact_ι h z₀, hιz₀]
    change orbitLift hsmul hact z₀ htrans μ_S (SchwartzBruhat.compHomeomorph αHomeo φ) (h • z₀) =
      orbitLift hsmul hact z₀ htrans μ_S φ (α h • z₀)
    rw [orbitLift_apply, orbitLift_apply]
    have h1 : ∫ s : MulAction.stabilizer H z₀,
        SchwartzBruhat.compHomeomorph αHomeo φ (h * (s : H)) ∂μ_S =
        ∫ s : MulAction.stabilizer H z₀, φ (α h * ((α_S s : MulAction.stabilizer H z₀) : H))
          ∂μ_S := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      simp [SchwartzBruhat.compHomeomorph_apply, αHomeo, α_S, map_mul]
    rw [h1]
    have haesm : AEStronglyMeasurable (fun s : MulAction.stabilizer H z₀ ↦ φ (α h * (s : H)))
        (Measure.map α_S μ_S) :=
      (φ.continuous.comp (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable
    have hint := MeasureTheory.integral_map hαS_cont.aemeasurable haesm
    rw [hα_S] at hint
    exact hint.symm
  have hc0 : c = 0 := by
    obtain ⟨K₀, hK₀c, hK₀_sub⟩ := Representation.exists_compact_openSubgroup_subset
      ((isOpen_ker_of_continuous_hom χ hχ).mem_nhds (χ.ker.one_mem))
    let φ : SchwartzBruhat H ℂ :=
      SchwartzBruhat.compactOpenIndicator (K₀ : Set H) hK₀c K₀.isOpen (1 : ℂ)
    have hD_neg : D_H (SchwartzBruhat.compHomeomorph αHomeo φ) = -D_H φ := by
      change D (A (SchwartzBruhat.compHomeomorph αHomeo φ)) = -D (A φ)
      rw [hA_comp]
      exact LinearMap.congr_fun hD_anti (A φ)
    have hT0_eq : twistedHaarDistribution H χ hχ μ_H (SchwartzBruhat.compHomeomorph αHomeo φ) =
        twistedHaarDistribution H χ hχ μ_H φ := by
      rw [twistedHaarDistribution_apply, twistedHaarDistribution_apply]
      have h1 : ∫ h : H, (χ h : ℂ) * SchwartzBruhat.compHomeomorph αHomeo φ h ∂μ_H =
          ∫ h : H, (χ (α h) : ℂ) * φ (α h) ∂μ_H := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
        simp [SchwartzBruhat.compHomeomorph_apply, αHomeo, hχ_α h]
      rw [h1]
      have haesm : AEStronglyMeasurable (fun h : H ↦ (χ h : ℂ) * φ h) (Measure.map α μ_H) :=
        (hχ.mul φ.continuous).aestronglyMeasurable
      have hint := MeasureTheory.integral_map hα_cont.aemeasurable haesm
      rw [hα_H] at hint
      exact hint.symm
    have hT0_ne : twistedHaarDistribution H χ hχ μ_H φ ≠ 0 := by
      rw [twistedHaarDistribution_apply]
      have hint : (fun h : H ↦ (χ h : ℂ) * φ h) = (K₀ : Set H).indicator (fun _ ↦ (1 : ℂ)) := by
        ext h; by_cases hh : h ∈ (K₀ : Set H)
        · simp [φ, hh, show χ h = 1 from hK₀_sub hh]
        · simp [φ, hh]
      rw [hint, integral_indicator K₀.isOpen.measurableSet, setIntegral_const, Complex.real_smul,
        mul_one, Measure.real_def]
      exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
        (K₀.isOpen.measure_pos μ_H ⟨1, K₀.one_mem⟩).ne' hK₀c.measure_lt_top.ne).ne'
    have h1 := LinearMap.congr_fun hc (SchwartzBruhat.compHomeomorph αHomeo φ)
    have h2 := LinearMap.congr_fun hc φ
    rw [hD_neg, h2] at h1
    simp only [LinearMap.smul_apply, smul_eq_mul, hT0_eq] at h1
    have h2c : (2 : ℂ) * c * twistedHaarDistribution H χ hχ μ_H φ = 0 := by
      linear_combination h1.symm
    rcases mul_eq_zero.mp h2c with h2c0 | hbad
    · exact (mul_eq_zero.mp h2c0).resolve_left (by norm_num)
    · exact absurd hbad hT0_ne
  refine LinearMap.ext fun f ↦ ?_
  obtain ⟨φ, rfl⟩ := orbitLift_surjective hsmul hact z₀ htrans μ_S f
  change D_H φ = 0
  rw [hc, hc0, zero_smul, LinearMap.zero_apply]

end BaireOrbitAndHaar

end PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker
