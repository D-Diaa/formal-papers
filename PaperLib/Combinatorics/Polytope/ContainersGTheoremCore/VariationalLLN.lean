module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.DiscreteHeightGluing
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalBadFiber
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalMacroLower
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalUniqueness
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalUpperLLN
public import PaperLib.Combinatorics.Tiling.Lozenge.VariationalPillars
public import Mathlib.Order.Filter.CountablyGenerated

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Unconditional Cohn--Kenyon--Propp Variational Law of Large Numbers for Lozenge Tilings

This module assembles the unconditional Cohn--Kenyon--Propp Variational Law of Large Numbers for
uniform random lozenge tilings strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), combining:

- `exists_unique_lozengeEntropy_maximizer` and `exists_lozengeEntropy_gap_of_dist_ge`
  (`VariationalUniqueness`),
- `exists_interior_connected_dichotomy`, `exists_near_boundary_height_bound`, and
  `eventually_uniform_boundary_of_isCountablyGenerated` (`VariationalUpperLLN`),
- `exists_bad_fiber_exp_upper_bound` (`VariationalBadFiber`), and
- `exists_fiber_partition_exp_lower_bound` (`VariationalMacroLower`).

## Main declarations

- `Combinatorics.LozengeTiling.cohn_kenyon_propp_variational_lln_of_uniformBoundary`: the
  unconditional variational LLN along an arbitrary nontrivial filter `l ≤ atTop` under uniform
  boundary convergence to `variationalMaximizer R h` (with exponential rate `exp (-n² γ / 4)`).
- `Combinatorics.LozengeTiling.cohn_kenyon_propp_variational_lln_unconditional`: the
  unconditional variational LLN along any countably generated nontrivial filter `l ≤ atTop` under
  `ConvergesToContinuumDomain l D h_disc R h` and eventual vertex nonemptiness.
- `Combinatorics.LozengeTiling.cohn_kenyon_propp_variational_lln_atTop`: specialization to
  `l = Filter.atTop`.
- `Combinatorics.LozengeTiling.cohn_kenyon_propp_variational_lln_unitSquare_witness`: concrete
  non-degenerate witness on growing rectangular lozenge domains converging to `(0, 1) ×ˢ (0, 1)`.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set Topology

/-! ### 1. Variational Maximizer Equivalence and Hausdorff Distance Unpacking -/

private lemma variationalMaximizer_spec {R : Set (ℝ × ℝ)} {h : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hsc : SimplyConnectedSpace R) (hne_adm : (admissibleExtensions R h).Nonempty) :
    variationalMaximizer R h ∈ admissibleExtensions R h ∧
      ∀ H ∈ admissibleExtensions R h,
        lozengeEntropy R H ≤ lozengeEntropy R (variationalMaximizer R h) := by
  classical
  have hex : ∃ H_star ∈ admissibleExtensions R h,
      ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_star := by
    obtain ⟨H_star, hmem, hmax, _⟩ :=
      exists_unique_lozengeEntropy_maximizer R h hopen hbdd hne_R hsc hne_adm
    exact ⟨H_star, hmem, hmax⟩
  have heq : variationalMaximizer R h = hex.choose := by
    change (if hmax : ∃ H_star ∈ admissibleExtensions R h,
        ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_star then
      hmax.choose else fun _ ↦ 0) = hex.choose
    exact dite_eq_left hex
  rw [heq]
  exact hex.choose_spec

private lemma boundaryVertices_nonempty_of_vertices_nonempty' {D : LozengeDomain}
    (hne : D.vertices.Nonempty) : D.boundaryVertices.Nonempty := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image D.vertices Prod.fst hne
  refine ⟨v, LozengeDomain.mem_boundaryVertices.mpr ⟨hv, fun hint ↦ ?_⟩⟩
  have hv1 : (v.1 + 1, v.2) ∈ D.vertices :=
    D.subset_vertices_of_mem_white hint.1
      (mem_whiteTriangleVertices.mpr (Or.inr (Or.inr rfl)))
  have hle := hmax (v.1 + 1, v.2) hv1
  dsimp only at hle; omega

private lemma frontier_nonempty_of_open_bounded' {R : Set (ℝ × ℝ)}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty) :
    (frontier R).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclopen : IsClopen R :=
    ⟨by rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset R, hopen⟩
  have huniv : R = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne_R.ne_empty
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  have hmem := hC (huniv.symm ▸ mem_univ (max C 0 + 1, (0 : ℝ)))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
  simp only [Real.norm_eq_abs, abs_zero] at hmem
  have hge : max C 0 + 1 ≤ max |max C 0 + 1| 0 := (le_abs_self _).trans (le_max_left _ _)
  linarith [le_max_left C 0]

private lemma hausdorff_near_both_of_hausdorffDist_lt
    {R : Set (ℝ × ℝ)} (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    {D : LozengeDomain} (hne_bd : D.boundaryVertices.Nonempty) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hhd : Metric.hausdorffDist
      ((fun v : ℤ × ℤ ↦ (n : ℝ)⁻¹ • toShiftedReal v) '' (D.boundaryVertices : Set (ℤ × ℤ)))
      (frontier R) < r) :
    (∀ b ∈ D.boundaryVertices, ∃ w ∈ frontier R,
      Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r) ∧
    (∀ w ∈ frontier R, ∃ b ∈ D.boundaryVertices,
      Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r) := by
  set img : Set (ℝ × ℝ) :=
    (fun v : ℤ × ℤ ↦ (n : ℝ)⁻¹ • toShiftedReal v) '' (D.boundaryVertices : Set (ℤ × ℤ))
  have hfr_ne := frontier_nonempty_of_open_bounded' hopen hbdd hne_R
  have hfr_bdd : Bornology.IsBounded (frontier R) := hbdd.closure.subset frontier_subset_closure
  have himg_ne : img.Nonempty := hne_bd.to_set.image _
  have himg_bdd : Bornology.IsBounded img := (D.boundaryVertices.finite_toSet.image _).isBounded
  have hed_ne : Metric.hausdorffEDist img (frontier R) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded himg_ne hfr_ne himg_bdd hfr_bdd
  have hed_lt : Metric.hausdorffEDist img (frontier R) < ENNReal.ofReal r := by
    rw [Metric.hausdorffDist] at hhd
    rwa [← ENNReal.ofReal_toReal hed_ne, ENNReal.ofReal_lt_ofReal_iff hr]
  refine ⟨fun b hb ↦ ?_, fun w hw ↦ ?_⟩
  · have hmem : (n : ℝ)⁻¹ • toShiftedReal b ∈ img := ⟨b, hb, rfl⟩
    obtain ⟨w, hw, hdw⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hmem hed_lt
    exact ⟨w, hw, by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hdw⟩
  · rw [Metric.hausdorffEDist_comm] at hed_lt
    obtain ⟨x, ⟨b, hb, rfl⟩, hdx⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hw hed_lt
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr, _root_.dist_comm] at hdx
    exact ⟨b, hb, hdx⟩

private lemma triangularRealNorm_smul_nonneg' {c : ℝ} (hc : 0 ≤ c) (u : ℝ × ℝ) :
    triangularRealNorm (c • u) = c * triangularRealNorm u := by
  rw [triangularRealNorm_def, triangularRealNorm_def, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]

private lemma triangularRealNorm_le_two_mul_dist' (u v : ℝ × ℝ) :
    triangularRealNorm (u - v) ≤ 2 * Dist.dist u v := by
  rw [triangularRealNorm_def, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
    Prod.fst_sub, Prod.snd_sub]
  have h1 : |u.1 - v.1| ≤ max |u.1 - v.1| |u.2 - v.2| := le_max_left _ _
  have h2 : |u.2 - v.2| ≤ max |u.1 - v.1| |u.2 - v.2| := le_max_right _ _
  have h3 : |(u.1 - v.1) - (u.2 - v.2)| ≤ |u.1 - v.1| + |u.2 - v.2| := abs_sub _ _
  have hmax : max |u.1 - v.1| |u.2 - v.2| ≤ 2 * max |u.1 - v.1| |u.2 - v.2| := by
    linarith [abs_nonneg (u.1 - v.1)]
  exact max_le hmax (by linarith)

/-! ### 2. Unconditional Cohn--Kenyon--Propp Variational Law of Large Numbers -/

/-- **Unconditional Cohn--Kenyon--Propp Variational Law of Large Numbers (uniform-boundary form)**:
for an arbitrary filter `l ≤ atTop` (not necessarily countably generated), whenever
tileable domains `(D n)` lie in `n • closure R` with boundary converging in Hausdorff distance to
`frontier R` and discrete boundary heights `n⁻¹ h_disc n` converging uniformly on
`(D n).boundaryVertices` to `variationalMaximizer R h`, the uniform random tiling height function
concentrates around `variationalMaximizer R h` with probability tending to `1` along `l`. -/
theorem cohn_kenyon_propp_variational_lln_of_uniformBoundary
    (l : Filter ℕ) (hl : l ≤ atTop)
    (D : ℕ → LozengeDomain) (h_disc : ℕ → (ℤ × ℤ) → ℤ)
    (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hsc : SimplyConnectedSpace R) (hne_adm : (admissibleExtensions R h).Nonempty)
    (hdom : ∀ᶠ n in l, 1 ≤ n ∧ (D n).IsTileable ∧
      (∀ M : DimerCovering (D n), ∃ H : (ℤ × ℤ) → ℤ,
        (D n).IsHeightCompatible M H ∧ ∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
      ∀ v ∈ (D n).vertices, ((n : ℝ)⁻¹ • toShiftedReal v) ∈ closure R)
    (hhaus : Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        ((fun v : ℤ × ℤ ↦ (n : ℝ)⁻¹ • toShiftedReal v) ''
          ((D n).boundaryVertices : Set (ℤ × ℤ)))
        (frontier R)) l (𝓝 0))
    (hunif_bd : ∀ η > 0, ∀ᶠ n in l, ∀ b ∈ (D n).boundaryVertices,
      |(n : ℝ)⁻¹ * (h_disc n b : ℝ) -
        variationalMaximizer R h ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Nat.card {M : DimerCovering (D n) //
          ∃ H : (ℤ × ℤ) → ℤ, (D n).IsHeightCompatible M H ∧
            (∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
            ∃ v ∈ (D n).vertices,
              |(n : ℝ)⁻¹ * (H v : ℝ) -
                variationalMaximizer R h ((n : ℝ)⁻¹ • toShiftedReal v)| > ε} : ℝ) /
        (Fintype.card (DimerCovering (D n)) : ℝ)) l (𝓝 0) := by
  classical
  have : SimplyConnectedSpace R := hsc
  have hconn : IsPreconnected R := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  set H_star := variationalMaximizer R h
  obtain ⟨hstar_mem, hstar_max⟩ := variationalMaximizer_spec hopen hbdd hne_R hsc hne_adm
  obtain ⟨γ, hγ_pos, hgap⟩ := exists_lozengeEntropy_gap_of_dist_ge hopen hbdd hne_R hconn
    hstar_mem hstar_max (show 0 < ε / 4 by positivity)
  obtain ⟨r_K, x₀, r_bd₁, η_bd₁, N₁, hr_K_pos, hr_K_le, hx₀R, hx₀K, hK_comp, hKR, hr_bd₁_pos,
      hη_bd₁_pos, hlower⟩ :=
    exists_fiber_partition_exp_lower_bound hopen hbdd hne_R hconn hstar_mem
      (η := γ / 4) (r_max := ε / 16) (by positivity) (by positivity)
  set K : Set (ℝ × ℝ) := {x ∈ closure R | r_K ≤ Metric.infDist x (frontier R)}
  obtain ⟨U, r_U, hr_U_pos, _, _, hKU, _, _, _, hdich⟩ :=
    exists_interior_connected_dichotomy hopen hbdd hconn hx₀R hK_comp hKR hx₀K
  obtain ⟨r_bd₂, η_bd₂, N₂, hr_bd₂_pos, hη_bd₂_pos, hupper⟩ :=
    exists_bad_fiber_exp_upper_bound hopen hbdd hne_R hconn hx₀R hK_comp hKR hx₀K
      hstar_mem hε hγ_pos hgap
  set r_bd : ℝ := min (min r_bd₁ r_bd₂) (min (r_U / 2) (ε / 16))
  have hr_bd_pos : 0 < r_bd :=
    lt_min (lt_min hr_bd₁_pos hr_bd₂_pos) (lt_min (half_pos hr_U_pos) (by positivity))
  set η_bd : ℝ := min (min η_bd₁ η_bd₂) (ε / 4)
  have hη_bd_pos : 0 < η_bd := lt_min (lt_min hη_bd₁_pos hη_bd₂_pos) (by positivity)
  obtain ⟨N_U, hN_U⟩ := exists_nat_gt (4 / r_U)
  set N_all : ℕ := max (max N₁ N₂) (max N_U 1)
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(((n : ℝ) ^ 2) * (γ / 4)))) l (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ -(((n : ℝ) ^ 2) * (γ / 4))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity : 0 < γ / 4))
    exact (Real.tendsto_exp_atBot.comp h1).mono_left hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  have hev_ge : ∀ᶠ n in l, N_all ≤ n := hl (eventually_ge_atTop N_all)
  have hev_haus : ∀ᶠ n : ℕ in l, Metric.hausdorffDist
      ((fun v : ℤ × ℤ ↦ (n : ℝ)⁻¹ • toShiftedReal v) ''
        ((D n).boundaryVertices : Set (ℤ × ℤ))) (frontier R) < r_bd :=
    hhaus.eventually (Iio_mem_nhds hr_bd_pos)
  filter_upwards [hev_ge, hdom, hev_haus, hunif_bd η_bd hη_bd_pos] with
      n hn_ge ⟨hn1, htil, hcompat, hsub_cl⟩ hhd hbd_err
  have hN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn_ge
  have hN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn_ge
  have hNU : N_U ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge
  have hcard_pos : (0 : ℝ) < (Fintype.card (DimerCovering (D n)) : ℝ) := by
    have : Nonempty (DimerCovering (D n)) := LozengeDomain.isTileable_iff.mp htil
    exact Nat.cast_pos.mpr Fintype.card_pos
  by_cases hv_ne : (D n).vertices.Nonempty
  · have hbd_ne : (D n).boundaryVertices.Nonempty :=
      boundaryVertices_nonempty_of_vertices_nonempty' hv_ne
    obtain ⟨hnear_bd, hnear_fr⟩ :=
      hausdorff_near_both_of_hausdorffDist_lt hopen hbdd hne_R hbd_ne hr_bd_pos hhd
    have h4rn : 4 < r_U * (n : ℝ) := by
      have hgt : 4 / r_U < (n : ℝ) := lt_of_lt_of_le hN_U (Nat.cast_le.mpr hNU)
      have := (div_lt_iff₀ hr_U_pos).mp hgt; linarith
    have hnear_U : ∀ b ∈ (D n).boundaryVertices, ∃ w ∈ frontier R,
        Dist.dist ((n : ℝ)⁻¹ • toShiftedReal b) w < r_U / 2 := fun b hb ↦ by
      obtain ⟨w, hw, hdw⟩ := hnear_bd b hb
      exact ⟨w, hw, lt_of_lt_of_le hdw ((min_le_right _ _).trans (min_le_left _ _))⟩
    set v₀ : ℤ × ℤ := (⌊(n : ℝ) * x₀.1 + 1 / 2⌋, ⌊(n : ℝ) * x₀.2⌋)
    rcases hdich n (D n) h4rn hsub_cl hnear_U with ⟨hv₀_in, _⟩ | ⟨_, hdisj_U⟩
    · -- Interior-filling branch: fiberwise upper bound / lower bound over collar profiles
      let C_n : Finset (ℤ × ℤ) :=
        (D n).vertices.filter fun v ↦ (n : ℝ)⁻¹ • toShiftedReal v ∉ K
      let H_of : DimerCovering (D n) → ((ℤ × ℤ) → ℤ) := fun M ↦ (hcompat M).choose
      have hH_of_compat : ∀ M, (D n).IsHeightCompatible M (H_of M) :=
        fun M ↦ (hcompat M).choose_spec.1
      have hH_of_bd : ∀ M, ∀ b ∈ (D n).boundaryVertices, H_of M b = h_disc n b :=
        fun M ↦ (hcompat M).choose_spec.2
      let collar : DimerCovering (D n) → (C_n → ℤ) := fun M u ↦ H_of M u.1
      let isBad : DimerCovering (D n) → Prop := fun M ↦
        ∃ H : (ℤ × ℤ) → ℤ, (D n).IsHeightCompatible M H ∧
          (∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
          ∃ v ∈ (D n).vertices,
            |(n : ℝ)⁻¹ * (H v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| > ε
      let BadFin : Finset (DimerCovering (D n)) := Finset.univ.filter isBad
      have hBad_card_eq : Nat.card {M : DimerCovering (D n) // isBad M} = BadFin.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfiber_le : ∀ φ ∈ (Finset.univ : Finset (DimerCovering (D n))).image collar,
          ((BadFin.filter fun M ↦ collar M = φ).card : ℝ) ≤
            Real.exp (-(((n : ℝ) ^ 2) * (γ / 4))) *
              (((Finset.univ : Finset (DimerCovering (D n))).filter
                fun M ↦ collar M = φ).card : ℝ) := by
        intro φ hφ
        obtain ⟨M₀, -, rfl⟩ := Finset.mem_image.mp hφ
        set H₀ := H_of M₀
        have hup := hupper n hN₂ (D n) (h_disc n) H₀ hsub_cl
          (fun b hb ↦ by
            obtain ⟨w, hw, hdw⟩ := hnear_bd b hb
            exact ⟨w, hw, lt_of_lt_of_le hdw ((min_le_left _ _).trans (min_le_right _ _))⟩)
          (fun w hw ↦ by
            obtain ⟨b, hb, hdb⟩ := hnear_fr w hw
            exact ⟨b, hb, lt_of_lt_of_le hdb ((min_le_left _ _).trans (min_le_right _ _))⟩)
          (fun b hb ↦ (hbd_err b hb).trans ((min_le_left _ _).trans (min_le_right _ _))) hv₀_in
        have hlo := hlower n hN₁ (D n) (h_disc n) M₀ H₀ (hH_of_compat M₀) (hH_of_bd M₀) hsub_cl
          (fun b hb ↦ by
            obtain ⟨w, hw, hdw⟩ := hnear_bd b hb
            exact ⟨w, hw, lt_of_lt_of_le hdw ((min_le_left _ _).trans (min_le_left _ _))⟩)
          (fun w hw ↦ by
            obtain ⟨b, hb, hdb⟩ := hnear_fr w hw
            exact ⟨b, hb, lt_of_lt_of_le hdb ((min_le_left _ _).trans (min_le_left _ _))⟩)
          (fun b hb ↦ (hbd_err b hb).trans ((min_le_left _ _).trans (min_le_left _ _))) hv₀_in
        have hbad_sub : (BadFin.filter fun M ↦ collar M = collar M₀).card ≤
            Nat.card {M : DimerCovering (D n) //
              ∃ H : (ℤ × ℤ) → ℤ, (D n).IsHeightCompatible M H ∧
                (∀ b ∈ (D n).boundaryVertices, H b = h_disc n b) ∧
                (∀ v ∈ (D n).vertices, (n : ℝ)⁻¹ • toShiftedReal v ∉ K → H v = H₀ v) ∧
                ∃ v ∈ (D n).vertices,
                  |(n : ℝ)⁻¹ * (H v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| > ε} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine Finset.card_le_card fun M hM ↦ ?_
          obtain ⟨hMb, hMcol⟩ := Finset.mem_filter.mp hM
          obtain ⟨H, hHM, hHbd, hHfar⟩ := (Finset.mem_filter.mp hMb).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ M, H, hHM, hHbd, fun v hv hvK ↦ ?_, hHfar⟩
          have heqV := eq_on_vertices_of_isHeightCompatible_of_eq_on_boundary hHM (hH_of_compat M)
            (fun b hb ↦ (hHbd b hb).trans (hH_of_bd M b hb).symm)
          have hcol_v := congrFun hMcol ⟨v, Finset.mem_filter.mpr ⟨hv, hvK⟩⟩
          exact (heqV v hv).trans hcol_v
        have hall_ge : Nat.card {M : DimerCovering (D n) //
              ∃ H : (ℤ × ℤ) → ℤ, (D n).IsHeightCompatible M H ∧
                (∀ b ∈ (D n).boundaryVertices, H b = h_disc n b) ∧
                ∀ v ∈ (D n).vertices, (n : ℝ)⁻¹ • toShiftedReal v ∉ K → H v = H₀ v} ≤
            ((Finset.univ : Finset (DimerCovering (D n))).filter
              fun M ↦ collar M = collar M₀).card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine Finset.card_le_card fun M hM ↦ ?_
          obtain ⟨H, hHM, hHbd, hHcol⟩ := (Finset.mem_filter.mp hM).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ M, funext fun ⟨v, hv⟩ ↦ ?_⟩
          obtain ⟨hvV, hvK⟩ := Finset.mem_filter.mp hv
          have heqV := eq_on_vertices_of_isHeightCompatible_of_eq_on_boundary (hH_of_compat M) hHM
            (fun b hb ↦ (hH_of_bd M b hb).trans (hHbd b hb).symm)
          exact (heqV v hvV).trans (hHcol v hvV hvK)
        have hup' : ((BadFin.filter fun M ↦ collar M = collar M₀).card : ℝ) ≤
            Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - γ / 2)) :=
          (Nat.cast_le.mpr hbad_sub).trans hup
        have hlo' : Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - γ / 4)) ≤
            (((Finset.univ : Finset (DimerCovering (D n))).filter
              fun M ↦ collar M = collar M₀).card : ℝ) :=
          hlo.trans (Nat.cast_le.mpr hall_ge)
        calc ((BadFin.filter fun M ↦ collar M = collar M₀).card : ℝ)
            ≤ Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - γ / 2)) := hup'
          _ = Real.exp (-(((n : ℝ) ^ 2) * (γ / 4))) *
                Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy R H_star - γ / 4)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(((n : ℝ) ^ 2) * (γ / 4))) *
                (((Finset.univ : Finset (DimerCovering (D n))).filter
                  fun M ↦ collar M = collar M₀).card : ℝ) :=
              mul_le_mul_of_nonneg_left hlo' (Real.exp_nonneg _)
      have hsum_bad : (BadFin.card : ℝ) =
          ∑ φ ∈ (Finset.univ : Finset (DimerCovering (D n))).image collar,
            ((BadFin.filter fun M ↦ collar M = φ).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_fiberwise
          (f := collar) (s := BadFin)
          (t := (Finset.univ : Finset (DimerCovering (D n))).image collar)
          (fun M _ ↦ Finset.mem_image_of_mem collar (Finset.mem_univ M))
      have hsum_all : (Fintype.card (DimerCovering (D n)) : ℝ) =
          ∑ φ ∈ (Finset.univ : Finset (DimerCovering (D n))).image collar,
            (((Finset.univ : Finset (DimerCovering (D n))).filter
              fun M ↦ collar M = φ).card : ℝ) := by
        rw [← Finset.card_univ]
        exact_mod_cast Finset.card_eq_sum_card_fiberwise
          (f := collar) (s := (Finset.univ : Finset (DimerCovering (D n))))
          (t := (Finset.univ : Finset (DimerCovering (D n))).image collar)
          (fun M hM ↦ Finset.mem_image_of_mem collar hM)
      have hbad_le_tot : (BadFin.card : ℝ) ≤
          Real.exp (-(((n : ℝ) ^ 2) * (γ / 4))) * (Fintype.card (DimerCovering (D n)) : ℝ) := by
        rw [hsum_bad, hsum_all, Finset.mul_sum]
        exact Finset.sum_le_sum hfiber_le
      rw [hBad_card_eq]
      exact (div_le_iff₀ hcard_pos).mpr hbad_le_tot
    · -- Hollow-shell branch: every vertex lies near `frontier R`, so the bad event is empty
      have hzero : Nat.card {M : DimerCovering (D n) //
          ∃ H : (ℤ × ℤ) → ℤ, (D n).IsHeightCompatible M H ∧
            (∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
            ∃ v ∈ (D n).vertices,
              |(n : ℝ)⁻¹ * (H v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| > ε} = 0 := by
        rw [Nat.card_eq_zero]
        left
        refine ⟨fun ⟨M, H, hHM, hHbd, v, hvV, hfar⟩ ↦ ?_⟩
        have hv_notK : (n : ℝ)⁻¹ • toShiftedReal v ∉ K := fun hvK ↦ hdisj_U v (hKU hvK) hvV
        have hinf_lt : Metric.infDist ((n : ℝ)⁻¹ • toShiftedReal v) (frontier R) < r_K := by
          by_contra hge
          exact hv_notK ⟨hsub_cl v hvV, not_lt.mp hge⟩
        have hfr_ne := frontier_nonempty_of_open_bounded' hopen hbdd hne_R
        obtain ⟨w, hw_fr, hvw⟩ := (Metric.infDist_lt_iff hfr_ne).mp hinf_lt
        obtain ⟨b₀, hb₀, hbw⟩ := hnear_fr w hw_fr
        have hvb₀ : Dist.dist ((n : ℝ)⁻¹ • toShiftedReal v) ((n : ℝ)⁻¹ • toShiftedReal b₀) <
            r_K + r_bd := by
          have := dist_triangle ((n : ℝ)⁻¹ • toShiftedReal v) w ((n : ℝ)⁻¹ • toShiftedReal b₀)
          rw [_root_.dist_comm w] at this; linarith
        have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
        have hdist_vb₀ : (n : ℝ)⁻¹ * (triangularDist v b₀ : ℝ) ≤ 2 * (r_K + r_bd) := by
          rw [triangularDist_cast_eq_triangularRealNorm, ← triangularRealNorm_smul_nonneg' hn_nn,
            smul_sub]
          exact (triangularRealNorm_le_two_mul_dist' _ _).trans (by linarith)
        obtain ⟨b, hb, hHb, hdist_vb⟩ := exists_near_boundary_height_bound
          (isDomainHeight_of_isHeightCompatible hHM) hHbd hb₀ hvV
        have h1 : |(n : ℝ)⁻¹ * (H v : ℝ) - (n : ℝ)⁻¹ * (h_disc n b : ℝ)| ≤ 2 * (r_K + r_bd) := by
          have hcast : |(H v : ℝ) - (h_disc n b : ℝ)| ≤ (triangularDist v b₀ : ℝ) := by
            exact_mod_cast hHb
          calc |(n : ℝ)⁻¹ * (H v : ℝ) - (n : ℝ)⁻¹ * (h_disc n b : ℝ)|
              = (n : ℝ)⁻¹ * |(H v : ℝ) - (h_disc n b : ℝ)| := by
                rw [← mul_sub, abs_mul, abs_of_nonneg hn_nn]
            _ ≤ (n : ℝ)⁻¹ * (triangularDist v b₀ : ℝ) := mul_le_mul_of_nonneg_left hcast hn_nn
            _ ≤ 2 * (r_K + r_bd) := hdist_vb₀
        have h2 : |H_star ((n : ℝ)⁻¹ • toShiftedReal v) -
            H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ 2 * (r_K + r_bd) := by
          have hlip := hstar_mem.1.1 _ (hsub_cl v hvV) _
            (hsub_cl b (LozengeDomain.mem_boundaryVertices.mp hb).1)
          have htn : triangularRealNorm
              ((n : ℝ)⁻¹ • toShiftedReal v - (n : ℝ)⁻¹ • toShiftedReal b) ≤ 2 * (r_K + r_bd) := by
            rw [← smul_sub, triangularRealNorm_smul_nonneg' hn_nn,
              ← triangularDist_cast_eq_triangularRealNorm]
            exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdist_vb) hn_nn).trans hdist_vb₀
          exact hlip.trans htn
        have h3 : |(n : ℝ)⁻¹ * (h_disc n b : ℝ) -
            H_star ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η_bd := hbd_err b hb
        have htri : |(n : ℝ)⁻¹ * (H v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| ≤
            |(n : ℝ)⁻¹ * (H v : ℝ) - (n : ℝ)⁻¹ * (h_disc n b : ℝ)| +
            |(n : ℝ)⁻¹ * (h_disc n b : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| +
            |H_star ((n : ℝ)⁻¹ • toShiftedReal v) - H_star ((n : ℝ)⁻¹ • toShiftedReal b)| := by
          have ha := abs_sub_le ((n : ℝ)⁻¹ * (H v : ℝ)) ((n : ℝ)⁻¹ * (h_disc n b : ℝ))
            (H_star ((n : ℝ)⁻¹ • toShiftedReal v))
          have hb' := abs_sub_le ((n : ℝ)⁻¹ * (h_disc n b : ℝ))
            (H_star ((n : ℝ)⁻¹ • toShiftedReal b)) (H_star ((n : ℝ)⁻¹ • toShiftedReal v))
          rw [abs_sub_comm (H_star ((n : ℝ)⁻¹ • toShiftedReal b))] at hb'
          linarith
        have hrbd_le : r_bd ≤ ε / 16 := (min_le_right _ _).trans (min_le_right _ _)
        have hη_le : η_bd ≤ ε / 4 := min_le_right _ _
        linarith
      rw [hzero, Nat.cast_zero, zero_div]
      exact Real.exp_nonneg _
  · -- Empty domain branch: no vertices, so the bad event is empty
    have hzero : Nat.card {M : DimerCovering (D n) //
        ∃ H : (ℤ × ℤ) → ℤ, (D n).IsHeightCompatible M H ∧
          (∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
          ∃ v ∈ (D n).vertices,
            |(n : ℝ)⁻¹ * (H v : ℝ) - H_star ((n : ℝ)⁻¹ • toShiftedReal v)| > ε} = 0 := by
      rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun ⟨_, _, _, _, v, hv, _⟩ ↦ hv_ne ⟨v, hv⟩⟩
    rw [hzero, Nat.cast_zero, zero_div]
    exact Real.exp_nonneg _

/-- **Unconditional Cohn--Kenyon--Propp Variational Law of Large Numbers**: along any countably
generated filter `l ≤ atTop`, whenever tileable domains `(D n, h_disc n)` with
eventually nonempty vertex sets satisfy `ConvergesToContinuumDomain l D h_disc R h` for a
nonempty bounded simply connected open domain `(R, h)` with `(admissibleExtensions R h).Nonempty`,
the uniform random tiling height function concentrates around `variationalMaximizer R h` strictly
under standard Lean axioms. -/
theorem cohn_kenyon_propp_variational_lln_unconditional
    (l : Filter ℕ) [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (D : ℕ → LozengeDomain) (h_disc : ℕ → (ℤ × ℤ) → ℤ)
    (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hsc : SimplyConnectedSpace R) (hne_adm : (admissibleExtensions R h).Nonempty)
    (hconv : ConvergesToContinuumDomain l D h_disc R h)
    (hne_v : ∀ᶠ n in l, (D n).vertices.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Nat.card {M : DimerCovering (D n) //
          ∃ H : (ℤ × ℤ) → ℤ, (D n).IsHeightCompatible M H ∧
            (∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
            ∃ v ∈ (D n).vertices,
              |(n : ℝ)⁻¹ * (H v : ℝ) -
                variationalMaximizer R h ((n : ℝ)⁻¹ • toShiftedReal v)| > ε} : ℝ) /
        (Fintype.card (DimerCovering (D n)) : ℝ)) l (𝓝 0) := by
  obtain ⟨hdom_full, hhaus, hbdy⟩ := hconv
  have hstar_mem := (variationalMaximizer_spec hopen hbdd hne_R hsc hne_adm).1
  have hdom : ∀ᶠ n in l, 1 ≤ n ∧ (D n).IsTileable ∧
      (∀ M : DimerCovering (D n), ∃ H : (ℤ × ℤ) → ℤ,
        (D n).IsHeightCompatible M H ∧ ∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
      ∀ v ∈ (D n).vertices, ((n : ℝ)⁻¹ • toShiftedReal v) ∈ closure R :=
    hdom_full.mono fun _ ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩
  have hunif : ∀ η > 0, ∀ᶠ n in l, ∀ b ∈ (D n).boundaryVertices,
      |(n : ℝ)⁻¹ * (h_disc n b : ℝ) -
        variationalMaximizer R h ((n : ℝ)⁻¹ • toShiftedReal b)| ≤ η :=
    fun _ hη ↦ eventually_uniform_boundary_of_isCountablyGenerated l hl D h_disc R h
      (variationalMaximizer R h) hopen hbdd hne_R hstar_mem
      (hdom_full.mono fun _ ⟨h1, _, _, _, h5⟩ ↦ ⟨h1, h5⟩)
      (hne_v.mono fun _ hv ↦ boundaryVertices_nonempty_of_vertices_nonempty' hv) hhaus hbdy hη
  exact cohn_kenyon_propp_variational_lln_of_uniformBoundary l hl D h_disc R h
    hopen hbdd hne_R hsc hne_adm hdom hhaus hunif ε hε

/-- **Unconditional Cohn--Kenyon--Propp Variational Law of Large Numbers along `Filter.atTop`**. -/
theorem cohn_kenyon_propp_variational_lln_atTop
    (D : ℕ → LozengeDomain) (h_disc : ℕ → (ℤ × ℤ) → ℤ)
    (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hsc : SimplyConnectedSpace R) (hne_adm : (admissibleExtensions R h).Nonempty)
    (hconv : ConvergesToContinuumDomain atTop D h_disc R h)
    (hne_v : ∀ᶠ n in atTop, (D n).vertices.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Nat.card {M : DimerCovering (D n) //
          ∃ H : (ℤ × ℤ) → ℤ, (D n).IsHeightCompatible M H ∧
            (∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
            ∃ v ∈ (D n).vertices,
              |(n : ℝ)⁻¹ * (H v : ℝ) -
                variationalMaximizer R h ((n : ℝ)⁻¹ • toShiftedReal v)| > ε} : ℝ) /
        (Fintype.card (DimerCovering (D n)) : ℝ)) atTop (𝓝 0) :=
  cohn_kenyon_propp_variational_lln_unconditional atTop le_rfl D h_disc R h
    hopen hbdd hne_R hsc hne_adm hconv hne_v ε hε

/-! ### 3. Concrete Non-Degenerate Witness on Growing Rectangular Lozenge Domains -/

private def typeISquareDomain (n : ℕ) : LozengeDomain where
  whiteTriangles := Finset.Ico (1 : ℤ) (n : ℤ) ×ˢ Finset.Ico (1 : ℤ) ((n : ℤ) + 1)
  blueTriangles := Finset.Ico (1 : ℤ) (n : ℤ) ×ˢ Finset.Ico (0 : ℤ) (n : ℤ)

private lemma mem_vertices_typeISquareDomain {n : ℕ} (hn : 2 ≤ n) {v : ℤ × ℤ} :
    v ∈ (typeISquareDomain n).vertices ↔
      (1 : ℤ) ≤ v.1 ∧ v.1 ≤ (n : ℤ) ∧ (0 : ℤ) ≤ v.2 ∧ v.2 ≤ (n : ℤ) := by
  change v ∈ ((typeISquareDomain n).whiteTriangles.biUnion whiteTriangleVertices ∪
      (typeISquareDomain n).blueTriangles.biUnion blueTriangleVertices) ↔ _
  simp only [typeISquareDomain, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_Ico, mem_whiteTriangleVertices, mem_blueTriangleVertices]
  constructor
  · rintro (⟨⟨x, y⟩, ⟨⟨hx1, hxn⟩, ⟨hy1, hyn⟩⟩, rfl | rfl | rfl⟩ |
        ⟨⟨x, y⟩, ⟨⟨hx1, hxn⟩, ⟨hy0, hyn⟩⟩, rfl | rfl | rfl⟩) <;>
      dsimp only <;> omega
  · rintro ⟨hv1, hvn, hv2, hvn2⟩
    by_cases h1 : v.1 < (n : ℤ)
    · by_cases h2 : (1 : ℤ) ≤ v.2
      · left; exact ⟨v, ⟨⟨hv1, h1⟩, ⟨h2, by omega⟩⟩, Or.inr (Or.inl rfl)⟩
      · right; exact ⟨v, ⟨⟨hv1, h1⟩, ⟨hv2, by omega⟩⟩, Or.inl rfl⟩
    · by_cases h2 : (1 : ℤ) ≤ v.2
      · left; exact ⟨(v.1 - 1, v.2), ⟨⟨by omega, by omega⟩, ⟨h2, by omega⟩⟩,
          Or.inr (Or.inr (Prod.ext (by omega) rfl))⟩
      · right; exact ⟨(v.1 - 1, v.2), ⟨⟨by omega, by omega⟩, ⟨hv2, by omega⟩⟩,
          Or.inr (Or.inl (Prod.ext (by omega) rfl))⟩

private lemma isInteriorVertex_typeISquareDomain {n : ℕ} {v : ℤ × ℤ} :
    (typeISquareDomain n).IsInteriorVertex v ↔
      (2 : ℤ) ≤ v.1 ∧ v.1 ≤ (n : ℤ) - 1 ∧ (1 : ℤ) ≤ v.2 ∧ v.2 ≤ (n : ℤ) - 1 := by
  change (v ∈ (typeISquareDomain n).whiteTriangles ∧
      (v.1, v.2 + 1) ∈ (typeISquareDomain n).whiteTriangles ∧
      (v.1 - 1, v.2) ∈ (typeISquareDomain n).whiteTriangles ∧
      v ∈ (typeISquareDomain n).blueTriangles ∧
      (v.1 - 1, v.2) ∈ (typeISquareDomain n).blueTriangles ∧
      (v.1 - 1, v.2 - 1) ∈ (typeISquareDomain n).blueTriangles) ↔ _
  simp only [typeISquareDomain, Finset.mem_product, Finset.mem_Ico]
  omega

private lemma mem_boundaryVertices_typeISquareDomain {n : ℕ} (hn : 2 ≤ n) {v : ℤ × ℤ} :
    v ∈ (typeISquareDomain n).boundaryVertices ↔
      ((1 : ℤ) ≤ v.1 ∧ v.1 ≤ (n : ℤ) ∧ (0 : ℤ) ≤ v.2 ∧ v.2 ≤ (n : ℤ)) ∧
        (v.1 = 1 ∨ v.1 = (n : ℤ) ∨ v.2 = 0 ∨ v.2 = (n : ℤ)) := by
  rw [LozengeDomain.mem_boundaryVertices, mem_vertices_typeISquareDomain hn,
    isInteriorVertex_typeISquareDomain]
  omega

private lemma dimerCovering_typeISquareDomain_unique {n : ℕ}
    (M : DimerCovering (typeISquareDomain n))
    (w : (typeISquareDomain n).whiteTriangles) : (M.1 w).1 = (w.1.1, w.1.2 - 1) := by
  have haux : ∀ k : ℕ, ∀ w : (typeISquareDomain n).whiteTriangles,
      (((n : ℤ) - w.1.2).toNat + (w.1.1 - 1).toNat) = k →
      (M.1 w).1 = (w.1.1, w.1.2 - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hk
      have hw := w.2
      simp only [typeISquareDomain, Finset.mem_product, Finset.mem_Ico] at hw
      have hmb := (M.1 w).2
      simp only [typeISquareDomain, Finset.mem_product, Finset.mem_Ico] at hmb
      have hadj := M.2 w
      rw [dualAdj_def] at hadj
      rcases hadj with heq | heq | heq
      · exfalso
        have hwn : w.1.2 < (n : ℤ) := by
          have h2 : (M.1 w).1.2 = w.1.2 := congrArg Prod.snd heq
          have hlt : (M.1 w).1.2 < (n : ℤ) := hmb.2.2
          omega
        let w' : (typeISquareDomain n).whiteTriangles :=
          ⟨(w.1.1, w.1.2 + 1), by
            simp only [typeISquareDomain, Finset.mem_product, Finset.mem_Ico]; omega⟩
        have hlt : (((n : ℤ) - w'.1.2).toNat + (w'.1.1 - 1).toNat) < k := by
          dsimp only [w']; omega
        have hw'_eq := ih _ hlt w' rfl
        have hsame : M.1 w = M.1 w' :=
          Subtype.ext (by rw [heq, hw'_eq]; exact Prod.ext rfl (by dsimp [w']; omega))
        have := congrArg (fun x : (typeISquareDomain n).whiteTriangles ↦ x.1.2)
          (M.1.injective hsame)
        dsimp [w'] at this; omega
      · exact heq
      · exfalso
        have hw1 : (2 : ℤ) ≤ w.1.1 := by
          have h1 : (M.1 w).1.1 = w.1.1 - 1 := congrArg Prod.fst heq
          have hge : (1 : ℤ) ≤ (M.1 w).1.1 := hmb.1.1
          omega
        let w' : (typeISquareDomain n).whiteTriangles :=
          ⟨(w.1.1 - 1, w.1.2), by
            simp only [typeISquareDomain, Finset.mem_product, Finset.mem_Ico]; omega⟩
        have hlt : (((n : ℤ) - w'.1.2).toNat + (w'.1.1 - 1).toNat) < k := by
          dsimp only [w']; omega
        have hw'_eq := ih _ hlt w' rfl
        have hsame : M.1 w = M.1 w' := Subtype.ext (by rw [heq, hw'_eq])
        have := congrArg (fun x : (typeISquareDomain n).whiteTriangles ↦ x.1.1)
          (M.1.injective hsame)
        dsimp [w'] at this; omega
  exact haux _ w rfl

private lemma height_eq_of_isHeightCompatible_typeISquareDomain {n : ℕ} (hn : 2 ≤ n)
    {M : DimerCovering (typeISquareDomain n)} {H : (ℤ × ℤ) → ℤ}
    (hH : (typeISquareDomain n).IsHeightCompatible M H)
    {v : ℤ × ℤ} (hv : v ∈ (typeISquareDomain n).vertices) :
    H v = H (1, 0) + (v.1 - 1) := by
  have hloz : ∀ x y : ℤ, (1 : ℤ) ≤ x → x < (n : ℤ) → (1 : ℤ) ≤ y → y ≤ (n : ℤ) →
      H (x, y - 1) = H (x, y) ∧ H (x + 1, y) = H (x, y) + 1 ∧
        H (x + 1, y - 1) = H (x, y) + 1 := by
    intro x y hx1 hxn hy1 hyn
    let w : (typeISquareDomain n).whiteTriangles :=
      ⟨(x, y), by simp only [typeISquareDomain, Finset.mem_product, Finset.mem_Ico]; omega⟩
    have hc := (LozengeDomain.isHeightCompatible_iff.mp hH) w
    rw [dimerCovering_typeISquareDomain_unique M w, isLozengeHeightCompatible_def] at hc
    rcases hc with ⟨h0, _⟩ | ⟨_, h1, h2, h3⟩ | ⟨h0, _⟩
    · have := congrArg Prod.snd h0; dsimp [w] at this; omega
    · exact ⟨h1, h3, h2⟩
    · have := congrArg Prod.fst h0; dsimp [w] at this; omega
  have hv_bd := (mem_vertices_typeISquareDomain hn).mp hv
  have hcol1 : ∀ k : ℕ, (k : ℤ) ≤ (n : ℤ) → H (1, (k : ℤ)) = H (1, 0) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hstep := (hloz 1 ((k : ℤ) + 1) le_rfl (by omega) (by omega) (by omega)).1
      have hprev := ih (by omega)
      simp only [add_sub_cancel_right] at hstep
      push_cast; omega
  have hrow : ∀ j : ℕ, ∀ y : ℤ, (j : ℤ) + 1 ≤ (n : ℤ) → (0 : ℤ) ≤ y → y ≤ (n : ℤ) →
      H ((j : ℤ) + 1, y) = H (1, y) + (j : ℤ) := by
    intro j
    induction j with
    | zero => intro y _ _ _; simp
    | succ j ih =>
      intro y hj hy0 hyn
      have hprev := ih y (by omega) hy0 hyn
      by_cases hy1 : (1 : ℤ) ≤ y
      · have hstep := (hloz ((j : ℤ) + 1) y (by omega) (by omega) hy1 hyn).2.1
        push_cast; rw [show ((j : ℤ) + 1 + 1) = ((j : ℤ) + 1) + 1 by ring]; omega
      · have hy0' : y = 0 := by omega
        subst hy0'
        have h1 := (hloz ((j : ℤ) + 1) 1 (by omega) (by omega) le_rfl (by omega)).1
        have h3 := (hloz ((j : ℤ) + 1) 1 (by omega) (by omega) le_rfl (by omega)).2.2
        simp only [sub_self] at h1 h3
        push_cast; rw [show ((j : ℤ) + 1 + 1) = ((j : ℤ) + 1) + 1 by ring]; omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, v.1 = (j : ℤ) + 1 := ⟨(v.1 - 1).toNat, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, v.2 = (k : ℤ) := ⟨v.2.toNat, by omega⟩
  have h1 := hrow j v.2 (by omega) hv_bd.2.2.1 hv_bd.2.2.2
  have h2 := hcol1 k (by omega)
  rw [← hk] at h2
  rw [show v = (v.1, v.2) from rfl, hj, h1, h2]; ring

private lemma typeISquareDomain_tileable_and_compatible {n : ℕ} (hn : 2 ≤ n) :
    (typeISquareDomain n).IsTileable ∧
      (typeISquareDomain n).IsBoundaryHeightCoherent ∧
      ∀ M : DimerCovering (typeISquareDomain n),
        (typeISquareDomain n).IsHeightCompatible M (fun v ↦ v.1) := by
  let M₀ : DimerCovering (typeISquareDomain n) :=
    ⟨{ toFun := fun w ↦ ⟨(w.1.1, w.1.2 - 1), by
          have hw := w.2
          simp only [typeISquareDomain, Finset.mem_product, Finset.mem_Ico] at hw ⊢; omega⟩
       invFun := fun b ↦ ⟨(b.1.1, b.1.2 + 1), by
          have hb := b.2
          simp only [typeISquareDomain, Finset.mem_product, Finset.mem_Ico] at hb ⊢; omega⟩
       left_inv := fun w ↦ Subtype.ext (Prod.ext rfl (by simp))
       right_inv := fun b ↦ Subtype.ext (Prod.ext rfl (by simp)) },
     fun w ↦ by rw [dualAdj_def]; exact Or.inr (Or.inl rfl)⟩
  have hcomp : ∀ M : DimerCovering (typeISquareDomain n),
      (typeISquareDomain n).IsHeightCompatible M (fun v ↦ v.1) := fun M ↦ by
    rw [LozengeDomain.isHeightCompatible_iff]
    intro w
    rw [dimerCovering_typeISquareDomain_unique M w, isLozengeHeightCompatible_def]
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  refine ⟨⟨M₀⟩, ?_, hcomp⟩
  rw [LozengeDomain.isBoundaryHeightCoherent_iff]
  refine ⟨fun M ↦ ⟨fun v ↦ v.1, hcomp M⟩, fun M₁ M₂ H₁ H₂ h₁ h₂ ↦ ?_⟩
  refine ⟨H₁ (1, 0) - H₂ (1, 0), fun v hv ↦ ?_⟩
  have hvV := (LozengeDomain.mem_boundaryVertices.mp hv).1
  have heq1 := height_eq_of_isHeightCompatible_typeISquareDomain hn h₁ hvV
  have heq2 := height_eq_of_isHeightCompatible_typeISquareDomain hn h₂ hvV
  omega

/-- **Concrete non-degenerate witness of the unconditional Variational LLN**: on the open unit
square `R = (0, 1) ×ˢ (0, 1)` with type-I frozen affine boundary height `h(u) = u.1`, the growing
family of `n × (n - 1)` rectangular lozenge domains `typeISquareDomain n` satisfies every
hypothesis of `ConvergesToContinuumDomain atTop` with nonempty vertices and obeys the variational
LLN along `Filter.atTop` for every `ε > 0`. -/
private theorem cohn_kenyon_propp_variational_lln_unitSquare_witness :
    let R : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    let h : (ℝ × ℝ) → ℝ := fun u ↦ u.1
    ∃ (D : ℕ → LozengeDomain) (h_disc : ℕ → (ℤ × ℤ) → ℤ),
      ConvergesToContinuumDomain atTop D h_disc R h ∧
      (∀ᶠ n in atTop, (D n).vertices.Nonempty) ∧
      ∀ ε > 0, Tendsto (fun n : ℕ ↦
        (Nat.card {M : DimerCovering (D n) //
            ∃ H : (ℤ × ℤ) → ℤ, (D n).IsHeightCompatible M H ∧
              (∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
              ∃ v ∈ (D n).vertices,
                |(n : ℝ)⁻¹ * (H v : ℝ) -
                  variationalMaximizer R h ((n : ℝ)⁻¹ • toShiftedReal v)| > ε} : ℝ) /
          (Fintype.card (DimerCovering (D n)) : ℝ)) atTop (𝓝 0) := by
  intro R h
  refine ⟨typeISquareDomain, fun _ v ↦ v.1, ?_⟩
  have hopen : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hbdd : Bornology.IsBounded R :=
    (Metric.isBounded_Ioo (0 : ℝ) 1).prod (Metric.isBounded_Ioo 0 1)
  have hne_R : R.Nonempty :=
    ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hconv_R : Convex ℝ R := (convex_Ioo (0 : ℝ) 1).prod (convex_Ioo 0 1)
  have : ContractibleSpace R := hconv_R.contractibleSpace hne_R
  have hsc : SimplyConnectedSpace R := inferInstance
  have hcl : closure R = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    dsimp only [R]; rw [closure_prod_eq, closure_Ioo zero_ne_one]
  have hfr : frontier R = {u : ℝ × ℝ | (0 ≤ u.1 ∧ u.1 ≤ 1 ∧ 0 ≤ u.2 ∧ u.2 ≤ 1) ∧
      (u.1 = 0 ∨ u.1 = 1 ∨ u.2 = 0 ∨ u.2 = 1)} := by
    ext ⟨x, y⟩
    rw [frontier, hopen.interior_eq, hcl]
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
      refine ⟨⟨hx0, hx1, hy0, hy1⟩, ?_⟩
      by_contra hnone; push Not at hnone
      exact hnot ⟨⟨lt_of_le_of_ne hx0 (Ne.symm hnone.1), lt_of_le_of_ne hx1 hnone.2.1⟩,
        ⟨lt_of_le_of_ne hy0 (Ne.symm hnone.2.2.1), lt_of_le_of_ne hy1 hnone.2.2.2⟩⟩
    · rintro ⟨⟨hx0, hx1, hy0, hy1⟩, hside⟩
      refine ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, fun ⟨⟨hx0', hx1'⟩, ⟨hy0', hy1'⟩⟩ ↦ ?_⟩
      rcases hside with rfl | rfl | rfl | rfl <;> linarith
  have hne_v : ∀ᶠ n in atTop, (typeISquareDomain n).vertices.Nonempty := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact ⟨(1, 0), (mem_vertices_typeISquareDomain hn).mpr ⟨le_rfl, by omega, le_rfl, by omega⟩⟩
  have hconv : ConvergesToContinuumDomain atTop typeISquareDomain (fun _ v ↦ v.1) R h := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 2] with n hn
      obtain ⟨htil, hcoh, hcomp⟩ := typeISquareDomain_tileable_and_compatible hn
      refine ⟨by omega, htil, hcoh, fun M ↦ ⟨fun v ↦ v.1, hcomp M, fun _ _ ↦ rfl⟩, fun v hv ↦ ?_⟩
      obtain ⟨hv1, hvn, hv2, hvn2⟩ := (mem_vertices_typeISquareDomain hn).mp hv
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [hcl]
      have h1 : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hv1
      have h2 : (v.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hvn
      have h3 : (0 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hv2
      have h4 : (v.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hvn2
      simp only [Set.mem_prod, Set.mem_Icc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        toShiftedReal_fst, toShiftedReal_snd]
      exact ⟨⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) (by linarith),
          (inv_mul_le_iff₀ hn_pos).mpr (by linarith)⟩,
        ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) h3,
          (inv_mul_le_iff₀ hn_pos).mpr (by linarith)⟩⟩
    · have hzero : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
        (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg) ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (fun x hx ↦ ?_) (fun w hw ↦ ?_)
      · rcases hx with ⟨b, hb, rfl⟩
        obtain ⟨⟨hb1, hbn, hb2, hbn2⟩, hside⟩ := (mem_boundaryVertices_typeISquareDomain hn).mp hb
        have h1 : (1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hb1
        have h2 : (b.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
        have h3 : (0 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast hb2
        have h4 : (b.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn2
        have hx0 : 0 ≤ (n : ℝ)⁻¹ * ((b.1 : ℝ) - 1 / 2) :=
          mul_nonneg (inv_nonneg.mpr hn_pos.le) (by linarith)
        have hx1 : (n : ℝ)⁻¹ * ((b.1 : ℝ) - 1 / 2) ≤ 1 :=
          (inv_mul_le_iff₀ hn_pos).mpr (by linarith)
        have hy0 : 0 ≤ (n : ℝ)⁻¹ * (b.2 : ℝ) := mul_nonneg (inv_nonneg.mpr hn_pos.le) h3
        have hy1 : (n : ℝ)⁻¹ * (b.2 : ℝ) ≤ 1 := (inv_mul_le_iff₀ hn_pos).mpr (by linarith)
        rcases hside with h1eq | hneq | h0eq | hn2eq
        · refine ⟨(0, (n : ℝ)⁻¹ * (b.2 : ℝ)), by rw [hfr]; exact ⟨⟨le_rfl, zero_le_one, hy0, hy1⟩,
              Or.inl rfl⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst,
            toShiftedReal_snd, h1eq, Int.cast_one, sub_zero, sub_self, abs_zero]
          have hval : |(n : ℝ)⁻¹ * ((1 : ℝ) - 1 / 2)| ≤ 2 / (n : ℝ) := by
            rw [abs_of_nonneg (by positivity)]; field_simp; linarith
          exact max_le hval (by positivity)
        · refine ⟨(1, (n : ℝ)⁻¹ * (b.2 : ℝ)), by rw [hfr]; exact ⟨⟨zero_le_one, le_rfl, hy0, hy1⟩,
              Or.inr (Or.inl rfl)⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst,
            toShiftedReal_snd, hneq, Int.cast_natCast, sub_self, abs_zero]
          have hval : |(n : ℝ)⁻¹ * ((n : ℝ) - 1 / 2) - 1| ≤ 2 / (n : ℝ) := by
            have : (n : ℝ)⁻¹ * ((n : ℝ) - 1 / 2) - 1 = -(1 / (2 * (n : ℝ))) := by
              field_simp [hn_pos.ne']; ring
            rw [this, abs_neg, abs_of_nonneg (by positivity)]; field_simp; linarith
          exact max_le hval (by positivity)
        · refine ⟨((n : ℝ)⁻¹ * ((b.1 : ℝ) - 1 / 2), 0), by rw [hfr]; exact ⟨⟨hx0, hx1, le_rfl,
              zero_le_one⟩, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst,
            toShiftedReal_snd, h0eq, Int.cast_zero, mul_zero, sub_self, abs_zero, max_self]
          positivity
        · refine ⟨((n : ℝ)⁻¹ * ((b.1 : ℝ) - 1 / 2), 1), by rw [hfr]; exact ⟨⟨hx0, hx1, zero_le_one,
              le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩
          have hmul : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_pos.ne'
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst,
            toShiftedReal_snd, hn2eq, Int.cast_natCast, hmul, sub_self, abs_zero, max_self]
          positivity
      · rw [hfr] at hw
        obtain ⟨⟨hx0, hx1, hy0, hy1⟩, hside⟩ := hw
        let ix : ℤ := min (max 1 ⌊(n : ℝ) * w.1 + 1⌋) (n : ℤ)
        let iy : ℤ := min (max 0 ⌊(n : ℝ) * w.2⌋) (n : ℤ)
        have hix_bd : (1 : ℤ) ≤ ix ∧ ix ≤ (n : ℤ) := ⟨by omega, min_le_right _ _⟩
        have hiy_bd : (0 : ℤ) ≤ iy ∧ iy ≤ (n : ℤ) := ⟨by omega, min_le_right _ _⟩
        have hix_close : |(n : ℝ)⁻¹ * ((ix : ℝ) - 1 / 2) - w.1| ≤ 2 / (n : ℝ) := by
          have hfl1 := Int.floor_le ((n : ℝ) * w.1 + 1)
          have hfl2 := Int.sub_one_lt_floor ((n : ℝ) * w.1 + 1)
          have h1 : (n : ℝ) * w.1 - 1 ≤ (ix : ℝ) := by
            by_cases hle : ⌊(n : ℝ) * w.1 + 1⌋ ≤ (n : ℤ)
            · have hge : ⌊(n : ℝ) * w.1 + 1⌋ ≤ ix := by dsimp only [ix]; omega
              have hge' : (⌊(n : ℝ) * w.1 + 1⌋ : ℝ) ≤ (ix : ℝ) := by exact_mod_cast hge
              linarith
            · have hix_n : ix = (n : ℤ) := by dsimp only [ix]; omega
              rw [hix_n, Int.cast_natCast]; nlinarith
          have h2 : (ix : ℝ) ≤ (n : ℝ) * w.1 + 1 := by
            by_cases hge : (1 : ℤ) ≤ ⌊(n : ℝ) * w.1 + 1⌋
            · have hle : ix ≤ ⌊(n : ℝ) * w.1 + 1⌋ := by dsimp only [ix]; omega
              have hle' : (ix : ℝ) ≤ (⌊(n : ℝ) * w.1 + 1⌋ : ℝ) := by exact_mod_cast hle
              linarith
            · have hix_1 : ix = 1 := by dsimp only [ix]; omega
              rw [hix_1, Int.cast_one]; nlinarith
          have hsub : |(ix : ℝ) - 1 / 2 - (n : ℝ) * w.1| ≤ 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hrew : (n : ℝ)⁻¹ * ((ix : ℝ) - 1 / 2) - w.1 =
              (n : ℝ)⁻¹ * ((ix : ℝ) - 1 / 2 - (n : ℝ) * w.1) := by
            field_simp [hn_pos.ne']
          rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          calc (n : ℝ)⁻¹ * |(ix : ℝ) - 1 / 2 - (n : ℝ) * w.1|
              ≤ (n : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hn_pos.le)
            _ = 2 / (n : ℝ) := by rw [div_eq_mul_inv, mul_comm]
        have hiy_close : |(n : ℝ)⁻¹ * (iy : ℝ) - w.2| ≤ 2 / (n : ℝ) := by
          have hfl1 := Int.floor_le ((n : ℝ) * w.2)
          have hfl2 := Int.sub_one_lt_floor ((n : ℝ) * w.2)
          have h1 : (n : ℝ) * w.2 - 1 ≤ (iy : ℝ) := by
            by_cases hle : ⌊(n : ℝ) * w.2⌋ ≤ (n : ℤ)
            · have hge : ⌊(n : ℝ) * w.2⌋ ≤ iy := by dsimp only [iy]; omega
              have hge' : (⌊(n : ℝ) * w.2⌋ : ℝ) ≤ (iy : ℝ) := by exact_mod_cast hge
              linarith
            · have hiy_n : iy = (n : ℤ) := by dsimp only [iy]; omega
              rw [hiy_n, Int.cast_natCast]; nlinarith
          have h2 : (iy : ℝ) ≤ (n : ℝ) * w.2 + 1 := by
            have hge0 : (0 : ℤ) ≤ ⌊(n : ℝ) * w.2⌋ := Int.floor_nonneg.mpr (by positivity)
            have hle : iy ≤ ⌊(n : ℝ) * w.2⌋ := by dsimp only [iy]; omega
            have hle' : (iy : ℝ) ≤ (⌊(n : ℝ) * w.2⌋ : ℝ) := by exact_mod_cast hle
            linarith
          have hsub : |(iy : ℝ) - (n : ℝ) * w.2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hrew : (n : ℝ)⁻¹ * (iy : ℝ) - w.2 = (n : ℝ)⁻¹ * ((iy : ℝ) - (n : ℝ) * w.2) := by
            field_simp [hn_pos.ne']
          rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          calc (n : ℝ)⁻¹ * |(iy : ℝ) - (n : ℝ) * w.2|
              ≤ (n : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hn_pos.le)
            _ = 2 / (n : ℝ) := by rw [div_eq_mul_inv, mul_comm]
        rcases hside with h1eq | h2eq | h3eq | h4eq
        · refine ⟨(n : ℝ)⁻¹ • toShiftedReal (1, iy),
            ⟨(1, iy), (mem_boundaryVertices_typeISquareDomain hn).mpr
              ⟨⟨le_rfl, by omega, hiy_bd.1, hiy_bd.2⟩, Or.inl rfl⟩, rfl⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst,
            toShiftedReal_snd, h1eq, Int.cast_one, zero_sub, abs_neg]
          refine max_le ?_ (by rwa [abs_sub_comm])
          rw [abs_of_nonneg (by positivity)]; field_simp; linarith
        · refine ⟨(n : ℝ)⁻¹ • toShiftedReal ((n : ℤ), iy),
            ⟨((n : ℤ), iy), (mem_boundaryVertices_typeISquareDomain hn).mpr
              ⟨⟨by omega, le_rfl, hiy_bd.1, hiy_bd.2⟩, Or.inr (Or.inl rfl)⟩, rfl⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst,
            toShiftedReal_snd, h2eq, Int.cast_natCast]
          refine max_le ?_ (by rwa [abs_sub_comm])
          have : 1 - (n : ℝ)⁻¹ * ((n : ℝ) - 1 / 2) = 1 / (2 * (n : ℝ)) := by
            field_simp [hn_pos.ne']; ring
          rw [this, abs_of_nonneg (by positivity)]; field_simp; linarith
        · refine ⟨(n : ℝ)⁻¹ • toShiftedReal (ix, 0),
            ⟨(ix, 0), (mem_boundaryVertices_typeISquareDomain hn).mpr
              ⟨⟨hix_bd.1, hix_bd.2, le_rfl, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩, rfl⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst,
            toShiftedReal_snd, h3eq, Int.cast_zero, mul_zero, sub_self, abs_zero]
          exact max_le (by rwa [abs_sub_comm]) (by positivity)
        · refine ⟨(n : ℝ)⁻¹ • toShiftedReal (ix, (n : ℤ)),
            ⟨(ix, (n : ℤ)), (mem_boundaryVertices_typeISquareDomain hn).mpr
              ⟨⟨hix_bd.1, hix_bd.2, by omega, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩, rfl⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst,
            toShiftedReal_snd, h4eq, Int.cast_natCast, inv_mul_cancel₀ hn_pos.ne', sub_self,
            abs_zero]
          exact max_le (by rwa [abs_sub_comm]) (by positivity)
    · intro v _ v_seq _ hv_tend
      have hfst : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (((v_seq n).1 : ℝ) - 1 / 2)) atTop (𝓝 v.1) := by
        exact (continuous_fst.continuousAt.tendsto.comp hv_tend).congr fun n ↦ by
          simp [Function.comp_apply, toShiftedReal_fst, smul_eq_mul]
      have hhalf : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (1 / 2 : ℝ)
      have hsum := hfst.add hhalf
      rw [add_zero] at hsum
      exact hsum.congr fun n ↦ by ring
  refine ⟨hconv, hne_v, fun ε hε ↦ ?_⟩
  have hne_adm : (admissibleExtensions R h).Nonempty := by
    have hbase := unique_admissible_and_maximizer_unitSquare_typeI 0
    refine ⟨h, ?_⟩
    simpa [R, h] using hbase.1
  exact cohn_kenyon_propp_variational_lln_atTop typeISquareDomain (fun _ v ↦ v.1) R h
    hopen hbdd hne_R hsc hne_adm hconv hne_v ε hε

end PaperLib.Combinatorics.LozengeTiling
