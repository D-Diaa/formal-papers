module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

import PaperLib.GroupTheory.Torsion.DivisibleStructure
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.Corollaries
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.GleasonNorm
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieAlgebra
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# Classification of Compact Abelian Real Lie Groups

Every compact abelian Hausdorff finite-dimensional smooth real Lie group decomposes topologically
and algebraically as the direct product of a finite-dimensional torus `(Fin r → Circle)` and a
finite product of cyclic root-of-unity groups `∀ i : Fin k, rootsOfUnity (p i ^ e i) Circle` (and
hence algebraically `(Fin r → Circle) × ∀ i : Fin k, Multiplicative (ZMod (p i ^ e i))`):

1. **Exponential covering of connected compact abelian Lie groups**: for a commutative group `G`
   equipped with a Gleason–Yamabe `ExpChart G 𝔤`, the quadratic Baker–Campbell–Hausdorff estimate
   forces `exp : 𝔤 → G` to be an open continuous group homomorphism (`exp (A + B) = exp A * exp B`).
   When `G` is connected and compact, `exp` is surjective with discrete kernel lattice `Λ ≤ 𝔤`
   satisfying `IsZLattice ℝ Λ`, identifying `G ≃ₜ* (Fin r → Circle)`.
2. **Open identity-component splitting**: for any compact abelian `IsFiniteDimRealLieGroup G`, the
   identity component `G₀ = Subgroup.connectedComponentOfOne G` is open, compact, connected, and
   isomorphic to `(Fin r → Circle)`. Divisibility of `UnitAddTorus` gives an algebraic retraction
   `G →* G₀` via Baer's criterion (`AddSubgroup.divisibleProdQuotientEquiv`), which is automatically
   continuous at `1` because `G₀` is open, yielding `G ≃ₜ* G₀ × (G ⧸ G₀)` with finite discrete
   component group `G ⧸ G₀`.
3. **Full structure theorems and sharpness witnesses**: combining the torus identification of `G₀`
   with the primary cyclic decomposition of the finite abelian group `G ⧸ G₀` yields both the
   topological group classification
   `TopologicalGroup.exists_continuousMulEquiv_torus_prod_rootsOfUnity_of_compact_abelian` and its
   `ZMod` algebraic form `TopologicalGroup.exists_mulEquiv_torus_prod_zmod_of_compact_abelian`,
   paired with positive and negative sharpness witnesses.

## Main declarations

* `TopologicalGroup.exists_continuousMulEquiv_pi_circle_of_compact_connected_abelian`: every
  compact connected abelian real Lie group is topologically isomorphic (`≃ₜ*`) to `Fin r → Circle`.
* `TopologicalGroup.isFiniteDimRealLieGroup_pi_circle`: `Fin r → Circle` is a Hausdorff smooth real
  Lie group.
* `TopologicalGroup.exists_continuousMulEquiv_torus_prod_rootsOfUnity_of_compact_abelian`: every
  compact abelian real Lie group is topologically isomorphic (`≃ₜ*`) to
  `(Fin r → Circle) × ∀ i : Fin k, rootsOfUnity (p i ^ e i) Circle` with `p i` prime and `1 ≤ e i`.
* `TopologicalGroup.exists_mulEquiv_torus_prod_zmod_of_compact_abelian`: group isomorphism form
  `G ≃* ((Fin r → Circle) × ∀ i : Fin k, Multiplicative (ZMod (p i ^ e i)))`.
* `TopologicalGroup.exists_compact_abelian_lie_torus_cyclic_witness`: non-degenerate mixed witness
  `Circle × circleOrderTwoSubgroup`.
* `TopologicalGroup.not_torus_prod_finite_cantorGroup`: sharpness witness showing `CantorGroup` is
  compact abelian Hausdorff with no isomorphism onto `(Fin r → Circle) × F` for any finite `F`.
-/

public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open Filter Set Topology

universe u

namespace TopologicalGroup

section ConnectedTorus

private lemma expChart_eq_one_of_len_eq_zero {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (chart : ExpChart G 𝔤) {g : G} (hlen : chart.len g = 0) :
    g = 1 := by
  by_contra hne
  have hcompl : ({g}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
    isOpen_compl_singleton.mem_nhds (Ne.symm hne)
  obtain ⟨δ, hδ, hsub⟩ := chart.tendsto_len_nhds_one _ hcompl
  have hg : g ∈ ({g}ᶜ : Set G) := hsub g (hlen ▸ hδ)
  exact hg rfl

private lemma expChart_len_pow_le {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (chart : ExpChart G 𝔤) (g : G) :
    ∀ n : ℕ, chart.len (g ^ n) ≤ (n : ℝ) * chart.len g
  | 0 => by simp [chart.len_one]
  | n + 1 => by
      calc
        chart.len (g ^ (n + 1)) = chart.len (g ^ n * g) := by rw [pow_succ]
        _ ≤ chart.len (g ^ n) + chart.len g := chart.len_mul_le _ _
        _ ≤ (n : ℝ) * chart.len g + chart.len g := by
            linarith [expChart_len_pow_le chart g n]
        _ = ((n + 1 : ℕ) : ℝ) * chart.len g := by push_cast; ring

private lemma expChart_exp_nsmul {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (chart : ExpChart G 𝔤) (X : 𝔤) :
    ∀ n : ℕ, chart.exp ((n : ℝ) • X) = chart.exp X ^ n
  | 0 => by simp [chart.exp_zero]
  | n + 1 => by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + (1 : ℝ) := by push_cast; ring
      rw [hcast, chart.exp_add_smul, expChart_exp_nsmul chart X n, one_smul, pow_succ]

private lemma expChart_exp_add_of_commGroup {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (chart : ExpChart G 𝔤) (A B : 𝔤) :
    chart.exp (A + B) = chart.exp A * chart.exp B := by
  suffices h0 : chart.len (chart.exp A * chart.exp B * (chart.exp (A + B))⁻¹) = 0 by
    have h1 := expChart_eq_one_of_len_eq_zero chart h0
    exact (mul_inv_eq_one.mp h1).symm
  apply le_antisymm _ (chart.len_nonneg _)
  by_contra hpos
  push Not at hpos
  set L := chart.len (chart.exp A * chart.exp B * (chart.exp (A + B))⁻¹)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (‖A‖ / chart.R)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (‖B‖ / chart.R)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (chart.C * ‖A‖ * ‖B‖ / L)
  set n : ℕ := max (max N₁ N₂) (max N₃ 1)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hAn : ((n : ℝ)⁻¹ • A) ∈ Metric.ball (0 : 𝔤) chart.R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hn_pos, inv_mul_eq_div, div_lt_iff₀ hn_pos]
    have hlt : ‖A‖ / chart.R < (n : ℝ) := lt_of_lt_of_le hN₁ (by
      exact_mod_cast le_trans (le_max_left N₁ N₂) (le_max_left _ _))
    linarith [(div_lt_iff₀ chart.hR_pos).mp hlt]
  have hBn : ((n : ℝ)⁻¹ • B) ∈ Metric.ball (0 : 𝔤) chart.R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hn_pos, inv_mul_eq_div, div_lt_iff₀ hn_pos]
    have hlt : ‖B‖ / chart.R < (n : ℝ) := lt_of_lt_of_le hN₂ (by
      exact_mod_cast le_trans (le_max_right N₁ N₂) (le_max_left _ _))
    linarith [(div_lt_iff₀ chart.hR_pos).mp hlt]
  set a := chart.exp ((n : ℝ)⁻¹ • A)
  set b := chart.exp ((n : ℝ)⁻¹ • B)
  set c := chart.exp ((n : ℝ)⁻¹ • A + (n : ℝ)⁻¹ • B)
  have ha_pow : a ^ n = chart.exp A := by
    rw [← expChart_exp_nsmul chart _ n, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hb_pow : b ^ n = chart.exp B := by
    rw [← expChart_exp_nsmul chart _ n, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hc_pow : c ^ n = chart.exp (A + B) := by
    change (chart.exp ((n : ℝ)⁻¹ • A + (n : ℝ)⁻¹ • B)) ^ n = chart.exp (A + B)
    rw [← smul_add, ← expChart_exp_nsmul chart _ n, smul_smul, mul_inv_cancel₀ hn_pos.ne',
      one_smul]
  have hcomm_pow : chart.exp A * chart.exp B * (chart.exp (A + B))⁻¹ = (a * b * c⁻¹) ^ n := by
    rw [← ha_pow, ← hb_pow, ← hc_pow, mul_pow, mul_pow, inv_pow]
  have hbch := chart.bch_quad _ hAn _ hBn
  have hbound : L ≤ chart.C * ‖A‖ * ‖B‖ / (n : ℝ) := by
    calc
      L = chart.len ((a * b * c⁻¹) ^ n) := by rw [← hcomm_pow]
      _ ≤ (n : ℝ) * chart.len (a * b * c⁻¹) := expChart_len_pow_le chart _ n
      _ ≤ (n : ℝ) * (chart.C * ‖(n : ℝ)⁻¹ • A‖ * ‖(n : ℝ)⁻¹ • B‖) :=
          mul_le_mul_of_nonneg_left hbch hn_pos.le
      _ = chart.C * ‖A‖ * ‖B‖ / (n : ℝ) := by
          simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
          field_simp [hn_pos.ne']
  have hgt : chart.C * ‖A‖ * ‖B‖ / L < (n : ℝ) := lt_of_lt_of_le hN₃ (by
    exact_mod_cast le_trans (le_max_left N₃ 1) (le_max_right _ _))
  have hlt : chart.C * ‖A‖ * ‖B‖ / (n : ℝ) < L := by
    rw [div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hpos).mp hgt
    linarith
  linarith

private lemma expChart_isOpenMap_of_commGroup {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (chart : ExpChart G 𝔤) :
    IsOpenMap chart.exp := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨X, hXU, rfl⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU X hXU
  set δ : ℝ := min r chart.R
  have hδ_pos : 0 < δ := lt_min hr_pos chart.hR_pos
  have hδ_le_r : δ ≤ r := min_le_left r chart.R
  let W₀ : Set G := chart.V ∩ chart.log ⁻¹' Metric.ball (0 : 𝔤) δ
  have hW₀_nhds : W₀ ∈ 𝓝 (1 : G) := by
    have hV : chart.V ∈ 𝓝 (1 : G) := chart.isOpen_V.mem_nhds chart.one_mem_V
    have hlog0 : chart.log 1 = 0 := by
      have h0 : (0 : 𝔤) ∈ Metric.ball (0 : 𝔤) chart.R := Metric.mem_ball_self chart.hR_pos
      simpa [chart.exp_zero] using chart.log_exp 0 h0
    have hcont1 : ContinuousWithinAt chart.log chart.V 1 :=
      chart.continuousOn_log 1 chart.one_mem_V
    have hball : Metric.ball (0 : 𝔤) δ ∈ 𝓝 (chart.log 1) := by
      rw [hlog0]; exact Metric.ball_mem_nhds 0 hδ_pos
    obtain ⟨T, hT, hTsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hcont1 hball)
    exact Filter.inter_mem hV
      (Filter.mem_of_superset (Filter.inter_mem hT hV) fun g ⟨hgT, hgV⟩ ↦ hTsub ⟨hgT, hgV⟩)
  have hmul_nhds : (fun g : G ↦ chart.exp X * g) '' W₀ ∈ 𝓝 (chart.exp X) := by
    let hhomeo := Homeomorph.mulLeft (chart.exp X)
    have hopen : IsOpen ((hhomeo : G → G) '' interior W₀) :=
      hhomeo.isOpenMap _ isOpen_interior
    have hmem : chart.exp X ∈ (hhomeo : G → G) '' interior W₀ :=
      ⟨1, mem_interior_iff_mem_nhds.mpr hW₀_nhds, mul_one (chart.exp X)⟩
    exact Filter.mem_of_superset (hopen.mem_nhds hmem)
      (Set.image_mono interior_subset)
  refine Filter.mem_of_superset hmul_nhds ?_
  rintro _ ⟨g, ⟨hgV, hgB⟩, rfl⟩
  have hlog_mem : chart.log g ∈ Metric.ball (0 : 𝔤) δ := hgB
  have hexp_log : chart.exp (chart.log g) = g := chart.exp_log g hgV
  refine ⟨X + chart.log g, ?_, ?_⟩
  · apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [Metric.mem_ball, dist_zero_right] at hlog_mem
    exact lt_of_lt_of_le hlog_mem hδ_le_r
  · rw [expChart_exp_add_of_commGroup chart X (chart.log g), hexp_log]

private lemma not_compact_real_univ : ¬ IsCompact (Set.univ : Set ℝ) := by
  intro hcomp
  have hbdd : Bornology.IsBounded (Set.univ : Set ℝ) := hcomp.isBounded
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℝ)
  have hmem : |M| + 1 ∈ Metric.closedBall (0 : ℝ) M := hM (Set.mem_univ _)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  have hnonneg : 0 ≤ |M| + 1 := by positivity
  rw [abs_of_nonneg hnonneg] at hmem
  linarith [le_abs_self M]

/-- **Connected Compact Abelian Real Lie Group Torus Classification**: every compact connected
abelian Hausdorff finite-dimensional smooth real Lie group is topologically group-isomorphic (`≃ₜ*`)
to a finite-dimensional torus `Fin r → Circle`. -/
theorem exists_continuousMulEquiv_pi_circle_of_compact_connected_abelian (G : Type u)
    [CommGroup G] [TopologicalSpace G] [CompactSpace G] [ConnectedSpace G]
    (hG : IsFiniteDimRealLieGroup G) :
    ∃ r : ℕ, Nonempty (G ≃ₜ* (Fin r → Circle)) := by
  classical
  have _ : T2Space G := hG.t2Space
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : LocallyCompactSpace G := hG.locallyCompactSpace
  obtain ⟨L⟩ := exists_gleasonLength_of_hasNoSmallSubgroups hG.hasNoSmallSubgroups
  obtain ⟨chart⟩ := OneParamSubgroup.exists_expChart_of_gleasonLength L
  set 𝔤 := OneParamSubgroup L
  let expAddHom : 𝔤 →+ Additive G :=
    { toFun := fun X ↦ Additive.ofMul (chart.exp X)
      map_zero' := by change Additive.ofMul (chart.exp 0) = 0; rw [chart.exp_zero]; rfl
      map_add' := fun X Y ↦ by
        change Additive.ofMul (chart.exp (X + Y)) =
          Additive.ofMul (chart.exp X * chart.exp Y)
        rw [expChart_exp_add_of_commGroup chart X Y] }
  have hexp_open : IsOpenMap chart.exp := expChart_isOpenMap_of_commGroup chart
  have hexp_surj : Function.Surjective chart.exp := by
    let Hsub : Subgroup G :=
      { carrier := Set.range chart.exp
        one_mem' := ⟨0, chart.exp_zero⟩
        mul_mem' := by
          rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
          exact ⟨X + Y, expChart_exp_add_of_commGroup chart X Y⟩
        inv_mem' := by
          rintro _ ⟨X, rfl⟩
          refine ⟨-X, ?_⟩
          apply mul_left_cancel (a := chart.exp X)
          rw [← expChart_exp_add_of_commGroup chart X (-X), add_neg_cancel,
            chart.exp_zero, mul_inv_cancel] }
    have hH_open : IsOpen (Hsub : Set G) := by
      have himg := hexp_open Set.univ isOpen_univ
      rwa [Set.image_univ] at himg
    have hclopen : IsClopen (Hsub : Set G) :=
      ⟨Subgroup.isClosed_of_isOpen Hsub hH_open, hH_open⟩
    have hH_univ : (Hsub : Set G) = Set.univ :=
      hclopen.eq_univ ⟨1, Hsub.one_mem⟩
    intro g
    have hg : g ∈ (Hsub : Set G) := hH_univ ▸ Set.mem_univ g
    exact hg
  let Λ_add : AddSubgroup 𝔤 := expAddHom.ker
  let Λ : Submodule ℤ 𝔤 := Λ_add.toIntSubmodule
  have hΛ_mem : ∀ X : 𝔤, X ∈ Λ ↔ chart.exp X = 1 := fun X ↦ by
    change Additive.ofMul (chart.exp X) = 0 ↔ chart.exp X = 1
    exact ofMul_eq_zero
  have hΛ_disc : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨X₀, hX₀⟩
    have hball_open : IsOpen ((Subtype.val : Λ → 𝔤) ⁻¹' Metric.ball X₀ chart.R) :=
      Metric.isOpen_ball.preimage continuous_subtype_val
    suffices hsing : ((Subtype.val : Λ → 𝔤) ⁻¹' Metric.ball X₀ chart.R) = {⟨X₀, hX₀⟩} by
      rwa [← hsing]
    ext ⟨X, hX⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff,
      Subtype.mk.injEq]
    refine ⟨fun hlt ↦ ?_, fun hEq ↦ by subst hEq; simpa using chart.hR_pos⟩
    have hdiff_mem : X - X₀ ∈ Λ := Λ.sub_mem hX hX₀
    have hdiff_ball : X - X₀ ∈ Metric.ball (0 : 𝔤) chart.R := by
      rwa [Metric.mem_ball, dist_zero_right]
    have hexp1 : chart.exp (X - X₀) = 1 := (hΛ_mem _).mp hdiff_mem
    have hlog0 : chart.log 1 = 0 := by
      simpa [chart.exp_zero] using chart.log_exp 0 (Metric.mem_ball_self chart.hR_pos)
    have hzero : X - X₀ = 0 := by
      calc
        X - X₀ = chart.log (chart.exp (X - X₀)) := (chart.log_exp _ hdiff_ball).symm
        _ = chart.log 1 := by rw [hexp1]
        _ = 0 := hlog0
    exact sub_eq_zero.mp hzero
  have hexp_cont : Continuous expAddHom := continuous_ofMul.comp chart.continuous_exp
  have hexp_surj' : Function.Surjective expAddHom := fun y ↦ by
    obtain ⟨X, hX⟩ := hexp_surj (Additive.toMul y)
    exact ⟨X, by change Additive.ofMul (chart.exp X) = y; rw [hX, ofMul_toMul]⟩
  let ofMulHomeo : G ≃ₜ Additive G :=
    { toEquiv := Additive.ofMul
      continuous_toFun := continuous_ofMul
      continuous_invFun := continuous_toMul }
  have hexp_open' : IsOpenMap expAddHom :=
    ofMulHomeo.isOpenMap.comp hexp_open
  let qEquivAdd : (𝔤 ⧸ Λ_add) ≃+ Additive G :=
    QuotientAddGroup.quotientKerEquivOfSurjective expAddHom hexp_surj'
  have hq_cont : Continuous qEquivAdd := Continuous.quotient_lift hexp_cont _
  have hq_open : IsOpenMap qEquivAdd := by
    intro U hU
    have hpre : qEquivAdd '' U = expAddHom '' ((QuotientAddGroup.mk' Λ_add) ⁻¹' U) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨q, hqU, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact ⟨x, hqU, rfl⟩
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨QuotientAddGroup.mk x, hxU, rfl⟩
    rw [hpre]
    exact hexp_open' _ (hU.preimage QuotientAddGroup.continuous_mk)
  let qHomeo : (𝔤 ⧸ Λ_add) ≃ₜ Additive G :=
    qEquivAdd.toEquiv.toHomeomorphOfContinuousOpen hq_cont hq_open
  have _ : CompactSpace (𝔤 ⧸ Λ_add) := qHomeo.symm.compactSpace
  have hspan_top : Submodule.span ℝ (Λ : Set 𝔤) = ⊤ := by
    by_contra hne_top
    set W : Submodule ℝ 𝔤 := Submodule.span ℝ (Λ : Set 𝔤)
    have _ : Nontrivial (𝔤 ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hne_top
    let bQ := Module.finBasis ℝ (𝔤 ⧸ W)
    have hpos_dim : 0 < Module.finrank ℝ (𝔤 ⧸ W) := Module.finrank_pos
    let idx0 : Fin (Module.finrank ℝ (𝔤 ⧸ W)) := ⟨0, hpos_dim⟩
    let φQ : (𝔤 ⧸ W) →ₗ[ℝ] ℝ := bQ.coord idx0
    let πW : 𝔤 →ₗ[ℝ] (𝔤 ⧸ W) := W.mkQ
    have hφπ_cont : Continuous (φQ.comp πW) := (φQ.comp πW).continuous_of_finiteDimensional
    have hker_le : Λ_add ≤ (φQ.comp πW).toAddMonoidHom.ker := by
      intro x hx
      have hxW : x ∈ W := Submodule.subset_span hx
      simp [πW, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hxW]
    let desc : (𝔤 ⧸ Λ_add) →+ ℝ :=
      QuotientAddGroup.lift Λ_add (φQ.comp πW).toAddMonoidHom hker_le
    have hdesc_cont : Continuous desc :=
      Continuous.quotient_lift hφπ_cont _
    have hdesc_surj : Function.Surjective desc := fun r ↦ by
      obtain ⟨x, hx⟩ := W.mkQ_surjective (r • bQ idx0)
      refine ⟨QuotientAddGroup.mk x, ?_⟩
      change φQ (πW x) = r
      rw [show πW x = W.mkQ x from rfl, hx, map_smul, bQ.coord_apply, bQ.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have hcomp_R : IsCompact (Set.univ : Set ℝ) := by
      rw [← Set.image_univ_of_surjective hdesc_surj]
      exact isCompact_univ.image hdesc_cont
    exact not_compact_real_univ hcomp_R
  have _ : IsZLattice ℝ Λ := ⟨hspan_top⟩
  obtain ⟨ι, hfin_ι, _, b, hb_span⟩ := ZLattice.exists_basis_span_eq (K := ℝ) Λ
  set r : ℕ := @Fintype.card ι hfin_ι
  let eFin : ι ≃ Fin r := @Fintype.equivFin ι hfin_ι
  let bFin : Module.Basis (Fin r) ℝ 𝔤 := b.reindex eFin
  have hbFin_range : Set.range bFin = Set.range b := by
    ext x
    simp only [bFin, Module.Basis.coe_reindex, Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨eFin.symm i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨eFin j, by simpa using hj⟩⟩
  have hbFin_span : Submodule.span ℤ (Set.range bFin) = Λ := by
    rw [hbFin_range, hb_span]
  let eL : 𝔤 ≃L[ℝ] (Fin r → ℝ) := bFin.equivFun.toContinuousLinearEquiv
  have heL_apply : ∀ (X : 𝔤) (i : Fin r), eL X i = bFin.equivFun X i := fun _ _ ↦ rfl
  have hmem_Λ_iff : ∀ X : 𝔤, X ∈ Λ_add ↔ ∀ i : Fin r, ∃ z : ℤ, (z : ℝ) = eL X i := by
    intro X
    change X ∈ Λ ↔ _
    rw [← hbFin_span]
    refine ⟨fun hX ↦ ?_, fun hz ↦ ?_⟩
    · induction hX using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨j, rfl⟩ := hy
          intro i
          refine ⟨if j = i then 1 else 0, ?_⟩
          rw [heL_apply, Module.Basis.equivFun_apply, bFin.repr_self, Finsupp.single_apply]
          split_ifs <;> simp
      | zero =>
          intro i
          exact ⟨0, by simp⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
          intro i
          obtain ⟨z₁, hz₁⟩ := ih₁ i
          obtain ⟨z₂, hz₂⟩ := ih₂ i
          exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩
      | smul n x _ ih =>
          intro i
          obtain ⟨z, hz⟩ := ih i
          refine ⟨n * z, ?_⟩
          have hlin : eL (n • x) i = (n : ℝ) * eL x i := by
            rw [← Int.cast_smul_eq_zsmul ℝ n x, map_smul, Pi.smul_apply, smul_eq_mul]
          rw [hlin, ← hz, Int.cast_mul]
    · choose z hz using hz
      have hsum := bFin.sum_equivFun X
      rw [← hsum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hterm : bFin.equivFun X i • bFin i = z i • bFin i := by
        rw [← heL_apply, ← hz i, Int.cast_smul_eq_zsmul]
      rw [hterm]
      exact Submodule.smul_mem _ (z i) (Submodule.subset_span ⟨i, rfl⟩)
  let toTorusHom : 𝔤 →+ UnitAddTorus (Fin r) :=
    { toFun := fun X i ↦ (eL X i : UnitAddCircle)
      map_zero' := by ext i; simp
      map_add' := fun X Y ↦ by
        ext i
        change ((eL (X + Y) i : ℝ) : UnitAddCircle) =
          (eL X i : UnitAddCircle) + (eL Y i : UnitAddCircle)
        rw [map_add, Pi.add_apply, QuotientAddGroup.mk_add] }
  have htoTorus_cont : Continuous toTorusHom :=
    continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp
      ((continuous_apply i).comp eL.continuous)
  have htoTorus_surj : Function.Surjective toTorusHom := fun y ↦ by
    choose t ht using fun i : Fin r ↦ QuotientAddGroup.mk_surjective (y i)
    refine ⟨eL.symm t, ?_⟩
    ext i
    change ((eL (eL.symm t) i : ℝ) : UnitAddCircle) = y i
    rw [eL.apply_symm_apply]
    exact ht i
  have htoTorus_ker : toTorusHom.ker = Λ_add := by
    ext X
    rw [AddMonoidHom.mem_ker, hmem_Λ_iff]
    simp only [funext_iff, Pi.zero_apply]
    refine forall_congr' fun i ↦ ?_
    change ((eL X i : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ ∃ z : ℤ, (z : ℝ) = eL X i
    rw [AddCircle.coe_eq_zero_iff]
    exact exists_congr fun z ↦ by simp [zsmul_eq_mul]
  let kerCongr : (𝔤 ⧸ Λ_add) ≃+ (𝔤 ⧸ toTorusHom.ker) :=
    { toFun := QuotientAddGroup.lift Λ_add (QuotientAddGroup.mk' toTorusHom.ker) fun x hx ↦ by
        rw [AddMonoidHom.mem_ker, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        rwa [htoTorus_ker]
      invFun := QuotientAddGroup.lift toTorusHom.ker (QuotientAddGroup.mk' Λ_add) fun x hx ↦ by
        rw [AddMonoidHom.mem_ker, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        rwa [← htoTorus_ker]
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      map_add' := map_add _ }
  let torusEquivAdd : (𝔤 ⧸ Λ_add) ≃+ UnitAddTorus (Fin r) :=
    kerCongr.trans (QuotientAddGroup.quotientKerEquivOfSurjective toTorusHom htoTorus_surj)
  have htorus_cont : Continuous torusEquivAdd := by
    have h1 : Continuous (QuotientAddGroup.quotientKerEquivOfSurjective
        toTorusHom htoTorus_surj) := Continuous.quotient_lift htoTorus_cont _
    have h2 : Continuous kerCongr := Continuous.quotient_lift QuotientAddGroup.continuous_mk _
    exact h1.comp h2
  let torusHomeo : (𝔤 ⧸ Λ_add) ≃ₜ UnitAddTorus (Fin r) :=
    htorus_cont.homeoOfEquivCompactToT2 (f := torusEquivAdd.toEquiv)
  let addTotalHomeo : Additive G ≃ₜ Additive (Fin r → Circle) :=
    (qHomeo.symm.trans torusHomeo).trans TauCeti.unitAddTorusEquivPiCircle.toHomeomorph
  let addTotalEquiv : Additive G ≃+ Additive (Fin r → Circle) :=
    (qEquivAdd.symm.trans torusEquivAdd).trans TauCeti.unitAddTorusEquivPiCircle.toAddEquiv
  have hcoe_eq : (addTotalHomeo : Additive G → Additive (Fin r → Circle)) = addTotalEquiv := rfl
  have hsymm_eq : (addTotalHomeo.symm : Additive (Fin r → Circle) → Additive G) =
      addTotalEquiv.symm := rfl
  refine ⟨r, ⟨{
    toEquiv := Additive.ofMul.trans (addTotalEquiv.toEquiv.trans Additive.toMul)
    map_mul' := fun x y ↦ by
      change Additive.toMul (addTotalEquiv (Additive.ofMul (x * y))) =
        Additive.toMul (addTotalEquiv (Additive.ofMul x)) *
          Additive.toMul (addTotalEquiv (Additive.ofMul y))
      rw [ofMul_mul, map_add, toMul_add]
    continuous_toFun :=
      continuous_toMul.comp ((hcoe_eq ▸ addTotalHomeo.continuous).comp continuous_ofMul)
    continuous_invFun :=
      continuous_toMul.comp ((hsymm_eq ▸ addTotalHomeo.symm.continuous).comp continuous_ofMul)
  }⟩⟩

end ConnectedTorus

section FullCompactAbelianStructure

private lemma isDivisible_unitAddCircle : PaperLib.AddCommGroup.IsDivisible UnitAddCircle :=
  ⟨fun x n hn ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨((t / (n : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')]⟩

private lemma isDivisible_unitAddTorus (ι : Type*) :
    PaperLib.AddCommGroup.IsDivisible (UnitAddTorus ι) :=
  ⟨fun f n hn ↦ by
    choose g hg using fun i : ι ↦
      isDivisible_unitAddCircle.exists_nsmul_eq (f i) n hn
    exact ⟨g, funext fun i ↦ by rw [Pi.smul_apply, hg i]⟩⟩

/-- Every finite-dimensional torus `Fin r → Circle` is a Hausdorff smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_pi_circle :
    ∀ r : ℕ, IsFiniteDimRealLieGroup (Fin r → Circle)
  | 0 => isFiniteDimRealLieGroup_of_discreteTopology (Fin 0 → Circle)
  | r + 1 => by
      have ih := isFiniteDimRealLieGroup_pi_circle r
      let eProd : (Fin (r + 1) → Circle) ≃ₜ* Circle × (Fin r → Circle) :=
        { toEquiv := (Fin.consEquiv fun _ : Fin (r + 1) ↦ Circle).symm
          map_mul' := fun _ _ ↦ by ext <;> rfl
          continuous_toFun := Continuous.prodMk (continuous_apply 0)
            (continuous_pi fun i ↦ continuous_apply i.succ)
          continuous_invFun := continuous_pi fun j ↦
            Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j }
      have hNSS : HasNoSmallSubgroups (Circle × (Fin r → Circle)) :=
        isFiniteDimRealLieGroup_circle.hasNoSmallSubgroups.prod ih.hasNoSmallSubgroups
      have hLieProd : IsFiniteDimRealLieGroup (Circle × (Fin r → Circle)) :=
        isFiniteDimRealLieGroup_of_hasNoSmallSubgroups hNSS
      exact hLieProd.of_continuousMulEquiv eProd

private noncomputable def zmodToRootsOfUnityCircle {m : ℕ} (hm : 1 ≤ m) :
    Multiplicative (ZMod m) ≃* rootsOfUnity m Circle := by
  have _ : NeZero m := ⟨by omega⟩
  have hT : (1 : ℝ) ≠ 0 := one_ne_zero
  let φ : ZMod m →+ Additive Circle :=
    { toFun := fun a ↦ Additive.ofMul (AddCircle.toCircle (((a.val : ℝ) / (m : ℝ) : ℝ) :
        UnitAddCircle))
      map_zero' := by simp
      map_add' := fun a b ↦ by
        change Additive.ofMul (AddCircle.toCircle (((a + b).val : ℝ) / (m : ℝ) :
          UnitAddCircle)) =
          Additive.ofMul (AddCircle.toCircle ((a.val : ℝ) / (m : ℝ) : UnitAddCircle) *
            AddCircle.toCircle ((b.val : ℝ) / (m : ℝ) : UnitAddCircle))
        rw [← AddCircle.toCircle_add, ← QuotientAddGroup.mk_add]
        apply congrArg (fun u ↦ Additive.ofMul (AddCircle.toCircle u))
        rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
        have hmod : (a + b).val = (a.val + b.val) % m := ZMod.val_add a b
        have hdiv := Nat.div_add_mod (a.val + b.val) m
        set q : ℕ := (a.val + b.val) / m
        refine ⟨-(q : ℤ), ?_⟩
        rw [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]
        have hreal : ((a + b).val : ℝ) + (m : ℝ) * (q : ℝ) = (a.val : ℝ) + (b.val : ℝ) := by
          rw [hmod]
          exact_mod_cast (by omega : (a.val + b.val) % m + m * q = a.val + b.val)
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm0]
        linarith }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have h0 : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have htc : AddCircle.toCircle ((((a - b).val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) = 1 :=
      ofMul_eq_zero.mp h0
    have hmk0 : ((((a - b).val : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) = 0 := by
      have hinj := (AddCircle.homeomorphCircle hT).injective
      apply hinj
      simpa [AddCircle.homeomorphCircle_apply] using htc
    rw [AddCircle.coe_eq_zero_iff] at hmk0
    obtain ⟨z, hz⟩ := hmk0
    rw [zsmul_eq_mul, mul_one] at hz
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlt1 : ((a - b).val : ℝ) / (m : ℝ) < 1 :=
      (div_lt_one hm_pos).mpr (by exact_mod_cast (a - b).val_lt)
    have hnn : (0 : ℝ) ≤ ((a - b).val : ℝ) / (m : ℝ) := by positivity
    rw [← hz] at hlt1 hnn
    have hz0 : z = 0 := by
      have h1 : (0 : ℤ) ≤ z := by exact_mod_cast hnn
      have h2 : z < (1 : ℤ) := by exact_mod_cast hlt1
      omega
    subst hz0
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hval_r : ((a - b).val : ℝ) = 0 := by
      field_simp [hm0] at hz
      push_cast at hz
      linarith
    have hval0 : (a - b).val = 0 := Nat.cast_eq_zero.mp hval_r
    have hab0 : a - b = 0 := (ZMod.val_eq_zero (a - b)).mp hval0
    exact sub_eq_zero.mp hab0
  let ψCircle : Multiplicative (ZMod m) →* Circle :=
    { toFun := fun x ↦ Additive.toMul (φ (Multiplicative.toAdd x))
      map_one' := by change Additive.toMul (φ 0) = 1; rw [map_zero]; rfl
      map_mul' := fun x y ↦ by
        change Additive.toMul (φ (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add, toMul_add] }
  let ψ : Multiplicative (ZMod m) →* Circleˣ := toUnits.toMonoidHom.comp ψCircle
  have hmem_roots : ∀ x : Multiplicative (ZMod m), ψ x ∈ rootsOfUnity m Circle := fun x ↦ by
    rw [mem_rootsOfUnity]
    change ψ x ^ m = 1
    rw [← map_pow]
    have hpow : x ^ m = 1 := by
      change Multiplicative.ofAdd (m • Multiplicative.toAdd x) = 1
      simp
    rw [hpow, map_one]
  let ψSub : Multiplicative (ZMod m) →* rootsOfUnity m Circle :=
    ψ.codRestrict (rootsOfUnity m Circle) hmem_roots
  have hψSub_inj : Function.Injective ψSub := fun x y hxy ↦ by
    have h1 : ψCircle x = ψCircle y :=
      toUnits.injective (congrArg Subtype.val hxy)
    exact Multiplicative.toAdd.injective (hφ_inj (Additive.toMul.injective h1))
  let incl : rootsOfUnity m Circle →* rootsOfUnity m ℂ :=
    { toFun := fun u ↦ ⟨Units.mk0 ((u.1 : Circle) : ℂ) (Circle.coe_ne_zero (u.1 : Circle)), by
        rw [mem_rootsOfUnity]
        ext
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        have hu : (u.1 : Circle) ^ m = 1 :=
          congrArg (fun v : Circleˣ ↦ (v : Circle)) ((mem_rootsOfUnity m u.1).mp u.2)
        exact_mod_cast congrArg (fun c : Circle ↦ (c : ℂ)) hu⟩
      map_one' := by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }
  have hincl_inj : Function.Injective incl := fun u v huv ↦ by
    apply Subtype.ext; apply Units.ext; apply Circle.ext
    exact congrArg (fun w : rootsOfUnity m ℂ ↦ ((w.1 : ℂˣ) : ℂ)) huv
  have _ : Finite (rootsOfUnity m Circle) := Finite.of_injective incl hincl_inj
  have _ : Fintype (rootsOfUnity m Circle) := Fintype.ofFinite _
  have hcard_le : Fintype.card (rootsOfUnity m Circle) ≤ m := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective incl hincl_inj).trans
      (card_rootsOfUnity (R := ℂ) (k := m))
  have hcard_ge : m ≤ Fintype.card (rootsOfUnity m Circle) := by
    have h1 := Fintype.card_le_of_injective ψSub hψSub_inj
    have hcard_dom : Fintype.card (Multiplicative (ZMod m)) = m := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    omega
  have hbij : Function.Bijective ψSub :=
    (Fintype.bijective_iff_injective_and_card ψSub).mpr ⟨hψSub_inj, by
      have hcard_dom : Fintype.card (Multiplicative (ZMod m)) = m := by
        rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      omega⟩
  exact MulEquiv.ofBijective ψSub hbij

/-- **Topological Structure Theorem for Compact Abelian Real Lie Groups**: every compact abelian
Hausdorff finite-dimensional smooth real Lie group `G` is topologically group-isomorphic (`≃ₜ*`) to
`(Fin r → Circle) × ∀ i : Fin k, rootsOfUnity (p i ^ e i) Circle`, where `r : ℕ` is the torus rank
and each `p i ^ e i` (`p i` prime, `1 ≤ e i`) is a prime-power cyclic factor. -/
theorem exists_continuousMulEquiv_torus_prod_rootsOfUnity_of_compact_abelian (G : Type u)
    [CommGroup G] [TopologicalSpace G] [CompactSpace G]
    (hG : IsFiniteDimRealLieGroup G) :
    ∃ (r k : ℕ) (p e : Fin k → ℕ),
      (∀ i : Fin k, (p i).Prime) ∧ (∀ i : Fin k, 1 ≤ e i) ∧
      Nonempty (G ≃ₜ* ((Fin r → Circle) × ∀ i : Fin k, rootsOfUnity (p i ^ e i) Circle)) := by
  classical
  have _ : T2Space G := hG.t2Space
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  let U₀ : OpenSubgroup G := ⟨Subgroup.connectedComponentOfOne G, hG.isOpen_connectedComponent 1⟩
  have hU₀_closed : IsClosed (U₀ : Set G) := U₀.isClosed
  have _ : CompactSpace U₀ := isCompact_iff_compactSpace.mp hU₀_closed.isCompact
  have _ : ConnectedSpace U₀ := Subtype.connectedSpace isConnected_connectedComponent
  have hU₀_lie : IsFiniteDimRealLieGroup U₀ := hG.openSubgroup U₀
  obtain ⟨r, ⟨e₀⟩⟩ := exists_continuousMulEquiv_pi_circle_of_compact_connected_abelian U₀ hU₀_lie
  let addEquivU₀ : Additive U₀ ≃+ UnitAddTorus (Fin r) :=
    { toFun := fun x ↦ TauCeti.unitAddTorusEquivPiCircle.symm
        (Additive.ofMul (e₀ (Additive.toMul x)))
      invFun := fun y ↦ Additive.ofMul
        (e₀.symm (Additive.toMul (TauCeti.unitAddTorusEquivPiCircle y)))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun x y ↦ by
        change TauCeti.unitAddTorusEquivPiCircle.symm
            (Additive.ofMul (e₀ (Additive.toMul x * Additive.toMul y))) = _
        rw [map_mul, ofMul_mul, map_add] }
  let H : AddSubgroup (Additive G) := Subgroup.toAddSubgroup U₀.toSubgroup
  have hH_open : IsOpen (H : Set (Additive G)) := U₀.isOpen
  let equivHU₀ : H ≃+ Additive U₀ :=
    { toFun := fun x ↦ Additive.ofMul (⟨Additive.toMul x.1, x.2⟩ : U₀)
      invFun := fun y ↦ ⟨Additive.ofMul (Additive.toMul y : U₀).1, (Additive.toMul y : U₀).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have _ : PaperLib.AddCommGroup.IsDivisible H :=
    (PaperLib.AddCommGroup.isDivisible_congr (equivHU₀.trans addEquivU₀)).mpr
      (isDivisible_unitAddTorus _)
  let splitAdd : Additive G ≃+ H × (Additive G ⧸ H) := AddSubgroup.divisibleProdQuotientEquiv H
  have hret_cont : Continuous (AddSubgroup.divisibleRetraction H) := by
    apply continuous_of_continuousAt_zero (AddSubgroup.divisibleRetraction H)
    rw [ContinuousAt, Filter.tendsto_def]
    intro W hW
    rw [(AddSubgroup.divisibleRetraction H).map_zero, nhds_induced] at hW
    obtain ⟨W', hW', hW'sub⟩ := Filter.mem_comap.mp hW
    refine Filter.mem_of_superset (Filter.inter_mem hW' (hH_open.mem_nhds H.zero_mem)) ?_
    rintro x ⟨hxW', hxH⟩
    have hval : AddSubgroup.divisibleRetraction H x = (⟨x, hxH⟩ : H) :=
      AddSubgroup.divisibleRetraction_coe H ⟨x, hxH⟩
    rw [Set.mem_preimage, hval]
    exact hW'sub hxW'
  have hsplit_cont : Continuous splitAdd :=
    Continuous.prodMk hret_cont QuotientAddGroup.continuous_mk
  let ofMulHomeoG : G ≃ₜ Additive G :=
    { toEquiv := Additive.ofMul
      continuous_toFun := continuous_ofMul
      continuous_invFun := continuous_toMul }
  have _ : IsTopologicalAddGroup (Additive G) := inferInstance
  have _ : T2Space (Additive G) := ofMulHomeoG.t2Space
  have _ : DiscreteTopology (Additive G ⧸ H) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [isOpen_coinduced]
    have hpre : (QuotientAddGroup.mk : Additive G → Additive G ⧸ H) ⁻¹' {QuotientAddGroup.mk x} =
        (fun y : Additive G ↦ x + y) '' (H : Set (Additive G)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq, Set.mem_image]
      refine ⟨fun h ↦ ⟨-x + y, ?_, by abel⟩, fun ⟨u, hu, hux⟩ ↦ by subst hux; simpa using hu⟩
      have hneg := H.neg_mem h
      simpa [neg_add_eq_sub, sub_eq_add_neg, add_comm, add_left_comm] using hneg
    change IsOpen ((QuotientAddGroup.mk : Additive G → Additive G ⧸ H) ⁻¹' {QuotientAddGroup.mk x})
    rw [hpre]
    exact (Homeomorph.addLeft x).isOpenMap _ hH_open
  have _ : CompactSpace (Additive G ⧸ H) := Quotient.compactSpace
  have _ : Finite (Additive G ⧸ H) := finite_of_compact_of_discrete
  let splitHomeo : Additive G ≃ₜ H × (Additive G ⧸ H) :=
    hsplit_cont.homeoOfEquivCompactToT2 (f := splitAdd.toEquiv)
  obtain ⟨ι, hfin_ι, p0, hp0, e0, ⟨equivAb⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite (Additive G ⧸ H)
  let _ : Fintype ι := hfin_ι
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ 1 ≤ e0 i
  set k : ℕ := S.card
  let eS : Fin k ≃ {i : ι // i ∈ S} := (Finset.equivFin S).symm
  let p : Fin k → ℕ := fun j ↦ p0 (eS j).1
  let e : Fin k → ℕ := fun j ↦ e0 (eS j).1
  have hp_prime : ∀ j : Fin k, (p j).Prime := fun j ↦ hp0 (eS j).1
  have he_pos : ∀ j : Fin k, 1 ≤ e j := fun j ↦ (Finset.mem_filter.mp (eS j).2).2
  have hpow_pos : ∀ j : Fin k, 1 ≤ p j ^ e j := fun j ↦ Nat.one_le_pow (e j) (p j) (hp_prime j).pos
  let evalDS : ∀ i : ι, DirectSum ι (fun i' ↦ ZMod (p0 i' ^ e0 i')) →+ ZMod (p0 i ^ e0 i) :=
    fun i ↦ { toFun := fun x ↦ x i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let dsFilterEquiv : DirectSum ι (fun i ↦ ZMod (p0 i ^ e0 i)) ≃+
      (∀ j : Fin k, ZMod (p j ^ e j)) :=
    { toFun := fun x j ↦ x (eS j).1
      invFun := fun y ↦ ∑ j : Fin k, DirectSum.of (fun i' ↦ ZMod (p0 i' ^ e0 i')) (eS j).1 (y j)
      left_inv := fun x ↦ by
        ext i
        change evalDS i (∑ j : Fin k,
          DirectSum.of (fun i' ↦ ZMod (p0 i' ^ e0 i')) (eS j).1 (x (eS j).1)) = x i
        rw [map_sum]
        by_cases hi : i ∈ S
        · have hex : ∃ j₀ : Fin k, (eS j₀).1 = i :=
            ⟨eS.symm ⟨i, hi⟩, congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)⟩
          clear hi
          rcases hex with ⟨j₀, rfl⟩
          rw [Finset.sum_eq_single j₀]
          · exact DirectSum.of_eq_same _ _
          · intro b _ hbj
            have hne : (eS b).1 ≠ (eS j₀).1 :=
              fun h ↦ hbj (eS.injective (Subtype.ext h))
            exact DirectSum.of_eq_of_ne _ _ _ hne.symm
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ j₀))
        · have hnot : ¬ 1 ≤ e0 i := fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          have he0 : e0 i = 0 := by omega
          have _ : Subsingleton (ZMod (p0 i ^ e0 i)) := by
            rw [he0, pow_zero]
            infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun y ↦ by
        ext j
        change evalDS (eS j).1 (∑ b : Fin k,
          DirectSum.of (fun i' ↦ ZMod (p0 i' ^ e0 i')) (eS b).1 (y b)) = y j
        rw [map_sum, Finset.sum_eq_single j]
        · exact DirectSum.of_eq_same _ _
        · intro b _ hbj
          have hne : (eS b).1 ≠ (eS j).1 :=
            fun h ↦ hbj (eS.injective (Subtype.ext h))
          exact DirectSum.of_eq_of_ne _ _ _ hne.symm
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j))
      map_add' := fun _ _ ↦ by ext j; simp }
  let finAddEquiv : (Additive G ⧸ H) ≃+ (∀ j : Fin k, ZMod (p j ^ e j)) :=
    equivAb.trans dsFilterEquiv
  have hfin_roots : ∀ j : Fin k, Finite (rootsOfUnity (p j ^ e j) Circle) := fun j ↦ by
    have _ : NeZero (p j ^ e j) := ⟨by have := hpow_pos j; omega⟩
    exact Finite.of_equiv _ (zmodToRootsOfUnityCircle (hpow_pos j)).toEquiv
  have _ : Finite (∀ j : Fin k, rootsOfUnity (p j ^ e j) Circle) :=
    @Pi.finite (Fin k) (fun j ↦ rootsOfUnity (p j ^ e j) Circle) _ hfin_roots
  have _ : DiscreteTopology (∀ j : Fin k, rootsOfUnity (p j ^ e j) Circle) :=
    Finite.instDiscreteTopology
  let piMulEquiv : (∀ j : Fin k, Multiplicative (ZMod (p j ^ e j))) ≃*
      (∀ j : Fin k, rootsOfUnity (p j ^ e j) Circle) :=
    MulEquiv.piCongrRight fun j ↦ zmodToRootsOfUnityCircle (hpow_pos j)
  let zmodPiToMulAddEquiv : (∀ j : Fin k, ZMod (p j ^ e j)) ≃+
      Additive (∀ j : Fin k, Multiplicative (ZMod (p j ^ e j))) :=
    { toFun := fun f ↦ Additive.ofMul fun j ↦ Multiplicative.ofAdd (f j)
      invFun := fun g j ↦ Multiplicative.toAdd (Additive.toMul g j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let rootsAddEquiv : (Additive G ⧸ H) ≃+
      Additive (∀ j : Fin k, rootsOfUnity (p j ^ e j) Circle) :=
    (finAddEquiv.trans zmodPiToMulAddEquiv).trans piMulEquiv.toAdditive
  let rootsHomeo : (Additive G ⧸ H) ≃ₜ
      Additive (∀ j : Fin k, rootsOfUnity (p j ^ e j) Circle) :=
    { toEquiv := rootsAddEquiv.toEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let hToTorusEquiv : H ≃+ Additive (Fin r → Circle) :=
    equivHU₀.trans
      { toFun := fun x ↦ Additive.ofMul (e₀ (Additive.toMul x))
        invFun := fun y ↦ Additive.ofMul (e₀.symm (Additive.toMul y))
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp
        map_add' := fun x y ↦ by
          change Additive.ofMul (e₀ (Additive.toMul x * Additive.toMul y)) = _
          rw [map_mul, ofMul_mul] }
  let hToTorusHomeo : H ≃ₜ Additive (Fin r → Circle) :=
    { toEquiv := hToTorusEquiv.toEquiv
      continuous_toFun := continuous_ofMul.comp (e₀.continuous.comp
        (show Continuous (fun x : H ↦ (⟨Additive.toMul x.1, x.2⟩ : U₀)) from
          Continuous.subtype_mk (continuous_toMul.comp continuous_subtype_val) _))
      continuous_invFun := Continuous.subtype_mk
        (continuous_ofMul.comp (continuous_subtype_val.comp
          (e₀.symm.continuous.comp continuous_toMul))) _ }
  let prodHomeo : H × (Additive G ⧸ H) ≃ₜ
      Additive (Fin r → Circle) × Additive (∀ j : Fin k, rootsOfUnity (p j ^ e j) Circle) :=
    hToTorusHomeo.prodCongr rootsHomeo
  let prodAddEquiv : H × (Additive G ⧸ H) ≃+
      Additive (Fin r → Circle) × Additive (∀ j : Fin k, rootsOfUnity (p j ^ e j) Circle) :=
    hToTorusEquiv.prodCongr rootsAddEquiv
  let totalHomeo : Additive G ≃ₜ
      Additive (Fin r → Circle) × Additive (∀ j : Fin k, rootsOfUnity (p j ^ e j) Circle) :=
    splitHomeo.trans prodHomeo
  let totalAddEquiv : Additive G ≃+
      Additive (Fin r → Circle) × Additive (∀ j : Fin k, rootsOfUnity (p j ^ e j) Circle) :=
    splitAdd.trans prodAddEquiv
  have hcoe_tot : (totalHomeo : Additive G → _) = totalAddEquiv := rfl
  have hsymm_tot : (totalHomeo.symm : _ → Additive G) = totalAddEquiv.symm := rfl
  refine ⟨r, k, p, e, hp_prime, he_pos, ⟨{
    toFun := fun g ↦
      let pq := totalAddEquiv (Additive.ofMul g)
      (Additive.toMul pq.1, Additive.toMul pq.2)
    invFun := fun y ↦
      Additive.toMul (totalAddEquiv.symm (Additive.ofMul y.1, Additive.ofMul y.2))
    left_inv := fun g ↦ by simp
    right_inv := fun y ↦ by cases y; simp
    map_mul' := fun g₁ g₂ ↦ by
      dsimp only
      rw [ofMul_mul, map_add]
      ext <;> rfl
    continuous_toFun := by
      have hcont : Continuous totalAddEquiv := hcoe_tot ▸ totalHomeo.continuous
      exact Continuous.prodMk
        (continuous_toMul.comp (continuous_fst.comp (hcont.comp continuous_ofMul)))
        (continuous_toMul.comp (continuous_snd.comp (hcont.comp continuous_ofMul)))
    continuous_invFun := by
      have hcont : Continuous totalAddEquiv.symm := hsymm_tot ▸ totalHomeo.symm.continuous
      exact continuous_toMul.comp (hcont.comp
        (Continuous.prodMk (continuous_ofMul.comp continuous_fst)
          (continuous_ofMul.comp continuous_snd)))
  }⟩⟩

/-- **Algebraic Structure Theorem for Compact Abelian Real Lie Groups**: every compact abelian
Hausdorff finite-dimensional smooth real Lie group `G` is isomorphic as a group (`≃*`) to
`(Fin r → Circle) × ∀ i : Fin k, Multiplicative (ZMod (p i ^ e i))` with `p i` prime and
`1 ≤ e i`. -/
theorem exists_mulEquiv_torus_prod_zmod_of_compact_abelian (G : Type u)
    [CommGroup G] [TopologicalSpace G] [CompactSpace G]
    (hG : IsFiniteDimRealLieGroup G) :
    ∃ (r k : ℕ) (p e : Fin k → ℕ),
      (∀ i : Fin k, (p i).Prime) ∧ (∀ i : Fin k, 1 ≤ e i) ∧
      Nonempty (G ≃* ((Fin r → Circle) × ∀ i : Fin k, Multiplicative (ZMod (p i ^ e i)))) := by
  obtain ⟨r, k, p, e, hp, he, ⟨eTop⟩⟩ :=
    exists_continuousMulEquiv_torus_prod_rootsOfUnity_of_compact_abelian G hG
  have hpow : ∀ i : Fin k, 1 ≤ p i ^ e i := fun i ↦ Nat.one_le_pow (e i) (p i) (hp i).pos
  let finCongr : (∀ i : Fin k, rootsOfUnity (p i ^ e i) Circle) ≃*
      ∀ i : Fin k, Multiplicative (ZMod (p i ^ e i)) :=
    MulEquiv.piCongrRight fun i ↦ (zmodToRootsOfUnityCircle (hpow i)).symm
  exact ⟨r, k, p, e, hp, he, ⟨eTop.toMulEquiv.trans ((MulEquiv.refl _).prodCongr finCongr)⟩⟩

end FullCompactAbelianStructure

section Witnesses

/-- Concrete non-degenerate witness: `Circle × circleOrderTwoSubgroup` is a compact, disconnected,
non-discrete abelian smooth real Lie group. -/
theorem exists_compact_abelian_lie_torus_cyclic_witness :
    CompactSpace (Circle × circleOrderTwoSubgroup) ∧
      IsFiniteDimRealLieGroup (Circle × circleOrderTwoSubgroup) ∧
      ¬ ConnectedSpace (Circle × circleOrderTwoSubgroup) ∧
      ¬ DiscreteTopology (Circle × circleOrderTwoSubgroup) := by
  have hLie₂ : IsFiniteDimRealLieGroup circleOrderTwoSubgroup :=
    isFiniteDimRealLieGroup_of_discreteTopology circleOrderTwoSubgroup
  have hNSS : HasNoSmallSubgroups (Circle × circleOrderTwoSubgroup) :=
    isFiniteDimRealLieGroup_circle.hasNoSmallSubgroups.prod hLie₂.hasNoSmallSubgroups
  refine ⟨inferInstance, isFiniteDimRealLieGroup_of_hasNoSmallSubgroups hNSS, ?_, ?_⟩
  · intro hconn
    have himg : IsConnected (Prod.snd '' (Set.univ : Set (Circle × circleOrderTwoSubgroup))) :=
      isConnected_univ.image Prod.snd continuous_snd.continuousOn
    rw [Set.image_univ_of_surjective Prod.snd_surjective] at himg
    have _ : ConnectedSpace circleOrderTwoSubgroup := connectedSpace_iff_univ.mpr himg
    let ePos : circleOrderTwoSubgroup := ⟨1, by simp⟩
    let eNeg : circleOrderTwoSubgroup := ⟨-1, by simp⟩
    have hclopen : IsClopen ({ePos} : Set circleOrderTwoSubgroup) :=
      ⟨isClosed_discrete _, isOpen_discrete _⟩
    have huniv : ({ePos} : Set circleOrderTwoSubgroup) = Set.univ :=
      hclopen.eq_univ ⟨ePos, rfl⟩
    have h1 : eNeg = ePos := Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ eNeg)
    have hval : (-1 : ℂ) = 1 := congrArg (fun x : circleOrderTwoSubgroup ↦ (x.1 : ℂ)) h1
    norm_num at hval
  · intro hdisc
    have hfin : Finite (Circle × circleOrderTwoSubgroup) := finite_of_compact_of_discrete
    have hfinC : Finite Circle :=
      Finite.of_injective (fun c : Circle ↦ (c, (1 : circleOrderTwoSubgroup)))
        fun _ _ h ↦ (Prod.mk.inj h).1
    set m : ℕ := Nat.card Circle + 1
    have hm1 : 1 ≤ m := by omega
    have _ : NeZero m := ⟨by omega⟩
    let emb : Multiplicative (ZMod m) → Circle :=
      fun x ↦ ((zmodToRootsOfUnityCircle hm1 x).1 : Circle)
    have hemb_inj : Function.Injective emb := fun x y hxy ↦
      (zmodToRootsOfUnityCircle hm1).injective (Subtype.ext (Units.ext hxy))
    have hle : Nat.card (Multiplicative (ZMod m)) ≤ Nat.card Circle :=
      Nat.card_le_card_of_injective emb hemb_inj
    have hcard_m : Nat.card (Multiplicative (ZMod m)) = m := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    omega

/-- Sharpness witness: `CantorGroup = (ℕ → Multiplicative (ZMod 2))` is a compact abelian Hausdorff
topological group, yet admits no topological group isomorphism onto `(Fin r → Circle) × F` for any
`r : ℕ` and any finite discrete topological group `F`. -/
theorem not_torus_prod_finite_cantorGroup :
    CompactSpace CantorGroup ∧ T2Space CantorGroup ∧ IsTopologicalGroup CantorGroup ∧
      ∀ (r : ℕ) (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F],
        IsEmpty (CantorGroup ≃ₜ* ((Fin r → Circle) × F)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun r F _ _ _ _ ↦ ⟨fun e ↦ ?_⟩⟩
  have hLieF : IsFiniteDimRealLieGroup F := isFiniteDimRealLieGroup_of_discreteTopology F
  have hNSS : HasNoSmallSubgroups ((Fin r → Circle) × F) :=
    (isFiniteDimRealLieGroup_pi_circle r).hasNoSmallSubgroups.prod hLieF.hasNoSmallSubgroups
  have hLieProd : IsFiniteDimRealLieGroup ((Fin r → Circle) × F) :=
    isFiniteDimRealLieGroup_of_hasNoSmallSubgroups hNSS
  exact not_isFiniteDimRealLieGroup_cantorGroup (hLieProd.of_continuousMulEquiv e)

end Witnesses

end TopologicalGroup
