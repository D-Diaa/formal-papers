module

public import PaperLib.Geometry.Metric.EquivariantGH.IsomGroup
public import PaperLib.Geometry.Metric.GromovHausdorff.ApproxIsometry
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric

import Mathlib.Analysis.Normed.Group.AddTorsor

/-!
# Equivariant Pointed Gromov–Hausdorff Approximations and Convergence

This module establishes the pointed isometric equivalence between proper pointed Gromov–Hausdorff
limits and pointed metric ultralimits along free ultrafilters on $\mathbb{N}$, equips closed
isometry-subgroup orbit spaces with their canonical `MetricSpace` structure, and develops two-scale
and single-scale equivariant pointed Gromov–Hausdorff approximations (`IsEquivPointedGHApproxAt`,
`IsEquivPointedGHApprox`), the truncated equivariant pointed Gromov–Hausdorff pseudodistance
(`equivPointedGHDist`), equivariant pointed Gromov–Hausdorff convergence
(`TendstoEquivPointedGH`), quantitative composition, and approximate inversion.

## Main declarations

* `IsometryEquiv.instSubgroupIsIsometricSMul`,
  `IsometryEquiv.closedOrbitQuotientMetricSpace`: isometric scalar action of any `Γ : Subgroup
  (X ≃ᵢ X)` on `X` and canonical `MetricSpace` on `MulAction.orbitRel.Quotient Γ X` for closed
  subgroups on proper metric spaces.
* `GromovHausdorff.TendstoPointedGH.exists_ultrafilter_approx_family`,
  `GromovHausdorff.TendstoPointedGH.ultralimitIsometryEquiv`,
  `GromovHausdorff.TendstoPointedGH.ultralimitIsometryEquiv_basepoint`: pointed isometric
  identification $X_\omega \simeqᵢ Y$ between proper pointed Gromov–Hausdorff limits and pointed
  metric ultralimits along free ultrafilters on $\mathbb{N}$.
* `GromovHausdorff.IsEquivPointedGHApproxAt`, `GromovHausdorff.IsEquivPointedGHApprox`,
  `GromovHausdorff.IsMutuallyEquivPointedGHApprox`, `GromovHausdorff.equivPointedGHDist`,
  `GromovHausdorff.TendstoEquivPointedGH`: two-scale and single-scale ($R = 1 / \varepsilon$)
  equivariant pointed Gromov–Hausdorff approximations, truncated pseudodistance, and convergence.
* `GromovHausdorff.IsEquivPointedGHApproxAt.comp`, `GromovHausdorff.IsEquivPointedGHApprox.comp`,
  `GromovHausdorff.IsEquivPointedGHApprox.exists_approx_symm`,
  `GromovHausdorff.equivPointedGHDist_le_three_mul_add`,
  `GromovHausdorff.tendstoEquivPointedGH_iff_tendsto_equivPointedGHDist`: unconditional composition
  with factor $3(\varepsilon_1 + \varepsilon_2)$, approximate inversion with $5\varepsilon$,
  quasi-triangle inequality, and metric characterization of `TendstoEquivPointedGH`.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

/-! ### Orbit Quotient Metric Space for Closed Subgroups of `X ≃ᵢ X` -/

namespace IsometryEquiv

/-- Every subgroup `Γ : Subgroup (X ≃ᵢ X)` acts on `X` by isometries. -/
instance instSubgroupIsIsometricSMul {X : Type*} [PseudoMetricSpace X]
    (Γ : Subgroup (X ≃ᵢ X)) : IsIsometricSMul Γ X where
  isometry_smul g := (g : X ≃ᵢ X).isometry

/-- For any closed subgroup `Γ ≤ (X ≃ᵢ X)` acting on a proper metric space `X`, the orbit space
`MulAction.orbitRel.Quotient Γ X` carries a canonical `MetricSpace` structure with distance
`PaperLib.MulAction.orbitDist Γ`. -/
@[instance_reducible]
noncomputable def closedOrbitQuotientMetricSpace {X : Type*} [MetricSpace X] [ProperSpace X]
    {Γ : Subgroup (X ≃ᵢ X)} (hΓ : IsClosed (Γ : Set (X ≃ᵢ X))) :
    MetricSpace (MulAction.orbitRel.Quotient Γ X) :=
  PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit Γ X
    (fun x ↦ isClosed_orbit_of_isClosed hΓ x)

end IsometryEquiv

namespace GromovHausdorff

/-! ### Pointed Gromov–Hausdorff Limits Agree with Pointed Metric Ultralimits -/

section PointedGHUltralimit

/-- Along any free ultrafilter `ω` on `ℕ`, `TendstoPointedGH X x y₀` produces an eventually valid
family of `(R j, ε j)`-pointed Gromov–Hausdorff approximations `f j : X j → Y` with `R j → ∞` and
`ε j → 0` along `ω`. -/
theorem TendstoPointedGH.exists_ultrafilter_approx_family
    {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] {x : ∀ j, X j}
    {Y : Type*} [PseudoMetricSpace Y] {y₀ : Y} (h : TendstoPointedGH X x y₀)
    {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    ∃ (R ε : ℕ → ℝ) (f : ∀ j, X j → Y),
      (∀ j, 0 < ε j) ∧
      Tendsto R (ω : Filter ℕ) atTop ∧
      Tendsto ε (ω : Filter ℕ) (𝓝 0) ∧
      ∀ᶠ j in (ω : Filter ℕ), IsPointedGHApprox (R j) (ε j) (x j) y₀ (f j) := by
  classical
  have hE : ∀ m : ℕ, 1 ≤ m →
      {j : ℕ | ∃ g : X j → Y, IsPointedGHApprox m (1 / (m : ℝ)) (x j) y₀ g} ∈
        (ω : Filter ℕ) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    exact hω.le_atTop (tendstoPointedGH_iff.mp h m hm_pos (1 / (m : ℝ)) (by positivity))
  let B : ℕ → Set ℕ := fun k ↦
    {j : ℕ | k ≤ j ∧ ∀ m ∈ Finset.Icc 1 k,
      ∃ g : X j → Y, IsPointedGHApprox m (1 / (m : ℝ)) (x j) y₀ g}
  have hB_mem : ∀ k : ℕ, 1 ≤ k → B k ∈ (ω : Filter ℕ) := fun k _ ↦ by
    have hge : {j : ℕ | k ≤ j} ∈ (ω : Filter ℕ) := hω.le_atTop (eventually_ge_atTop k)
    have hall : ∀ᶠ j in (ω : Filter ℕ), ∀ m ∈ Finset.Icc 1 k,
        ∃ g : X j → Y, IsPointedGHApprox m (1 / (m : ℝ)) (x j) y₀ g :=
      (Finset.Icc 1 k).finite_toSet.eventually_all.mpr fun m hm ↦ hE m (Finset.mem_Icc.mp hm).1
    filter_upwards [hge, hall] with j hj₁ hj₂
    exact ⟨hj₁, hj₂⟩
  have hB_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → B k₂ ⊆ B k₁ := fun hk j hj ↦
    ⟨hk.trans hj.1, fun m hm ↦ hj.2 m (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hk⟩)⟩
  let S : ℕ → Finset ℕ := fun j ↦ (Finset.Icc 1 j).filter (fun k ↦ j ∈ B k)
  have hS_ne : ∀ {j : ℕ}, j ∈ B 1 → (S j).Nonempty := fun {j} hj ↦
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hj.1⟩, hj⟩⟩
  let kIdx : ℕ → ℕ := fun j ↦ if hj : j ∈ B 1 then (S j).max' (hS_ne hj) else 1
  have hkIdx_pos : ∀ j : ℕ, 1 ≤ kIdx j := fun j ↦ by
    dsimp only [kIdx]
    split_ifs with hj
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem (S j) (hS_ne hj))).1).1
    · exact le_rfl
  have hkIdx_mem : ∀ {j : ℕ}, j ∈ B 1 → j ∈ B (kIdx j) := fun {j} hj ↦ by
    have hmax := Finset.max'_mem (S j) (hS_ne hj)
    simpa only [kIdx, dite_eq_left hj] using (Finset.mem_filter.mp hmax).2
  have hkIdx_ge : ∀ {K j : ℕ}, 1 ≤ K → j ∈ B K → K ≤ kIdx j := fun {K j} hK hj ↦ by
    have hj1 : j ∈ B 1 := hB_anti hK hj
    have hmem : K ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hK, hj.1⟩, hj⟩
    simpa only [kIdx, dite_eq_left hj1] using Finset.le_max' (S j) K hmem
  have hf_ex : ∀ j : ℕ, ∃ g : X j → Y,
      j ∈ B 1 → IsPointedGHApprox (kIdx j) (1 / (kIdx j : ℝ)) (x j) y₀ g := fun j ↦ by
    by_cases hj : j ∈ B 1
    · obtain ⟨g, hg⟩ := (hkIdx_mem hj).2 (kIdx j) (Finset.mem_Icc.mpr ⟨hkIdx_pos j, le_rfl⟩)
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨fun _ ↦ y₀, fun h ↦ False.elim (hj h)⟩
  choose f hf using hf_ex
  refine ⟨fun j ↦ (kIdx j : ℝ), fun j ↦ 1 / (kIdx j : ℝ), f, fun j ↦ ?_, ?_, ?_, ?_⟩
  · have hk : (0 : ℝ) < kIdx j :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hkIdx_pos j; omega))
    positivity
  · rw [Filter.tendsto_atTop]
    intro C
    obtain ⟨K, hK⟩ := exists_nat_gt (max C 1)
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) < K := (le_max_right C 1).trans_lt hK
      exact_mod_cast this.le
    filter_upwards [hB_mem K hK1] with j hj
    have hle : (K : ℝ) ≤ kIdx j := Nat.cast_le.mpr (hkIdx_ge hK1 hj)
    linarith [le_max_left C 1]
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (max (1 / δ) 1)
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) < K := (le_max_right (1 / δ) 1).trans_lt hK
      exact_mod_cast this.le
    filter_upwards [hB_mem K hK1] with j hj
    have hk_pos : (0 : ℝ) < kIdx j :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hkIdx_pos j; omega))
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hgt : 1 / δ < (kIdx j : ℝ) :=
      ((le_max_left (1 / δ) 1).trans_lt hK).trans_le (Nat.cast_le.mpr (hkIdx_ge hK1 hj))
    exact (div_lt_iff₀ hk_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hgt)
  · filter_upwards [hB_mem 1 le_rfl] with j hj
    exact hf j hj

section ProperTarget

variable {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] {x : ∀ j, X j}
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {y₀ : Y}

/-- Helper producing the limit in `Y` along `ω` of `j ↦ f j (y.1 j)` for an approximation family
`f` with `R → ∞` and `ε → 0`. -/
theorem exists_tendsto_approx_apply {ω : Ultrafilter ℕ} {R ε : ℕ → ℝ} {f : ∀ j, X j → Y}
    (hR_top : Tendsto R (ω : Filter ℕ) atTop) (hε_zero : Tendsto ε (ω : Filter ℕ) (𝓝 0))
    (hf_ev : ∀ᶠ j in (ω : Filter ℕ), IsPointedGHApprox (R j) (ε j) (x j) y₀ (f j))
    (y : Metric.UltralimitBoundedSeq X x ω) :
    ∃ q : Y, Tendsto (fun j ↦ f j (y.1 j)) (ω : Filter ℕ) (𝓝 q) := by
  obtain ⟨M, hM⟩ := y.2
  set Bnd : ℝ := max M 0 + 1
  have hmem : closedBall y₀ Bnd ∈ ω.map (fun j ↦ f j (y.1 j)) := by
    refine mem_map.mpr ?_
    filter_upwards [hf_ev, hM, hR_top.eventually (eventually_ge_atTop (max M 0)),
      hε_zero.eventually (gt_mem_nhds one_pos)] with j hfj hjM hjR hjε
    rw [mem_preimage, mem_closedBall]
    have hy_in : y.1 j ∈ closedBall (x j) (R j) :=
      mem_closedBall.mpr ((hjM.trans (le_max_left M 0)).trans hjR)
    have hx_in : x j ∈ closedBall (x j) (R j) :=
      mem_closedBall_self ((le_max_right M 0).trans hjR)
    have hd := abs_lt.mp ((isPointedGHApprox_iff.mp hfj).2.1 (y.1 j) hy_in (x j) hx_in)
    rw [(isPointedGHApprox_iff.mp hfj).1] at hd
    change ε j < 1 at hjε
    linarith [hjM.trans (le_max_left M 0)]
  obtain ⟨q, -, hq⟩ := (isCompact_closedBall y₀ Bnd).ultrafilter_le_nhds' _ hmem
  exact ⟨q, hq⟩

/-- Pointed isometry `Metric.MetricUltralimit X x ω ≃ᵢ Y` constructed directly from an
`ω`-eventually valid family `(R, ε, f)` of pointed Gromov–Hausdorff approximations. -/
noncomputable def ultralimitIsometryEquivOfFamily {ω : Ultrafilter ℕ} {R ε : ℕ → ℝ}
    {f : ∀ j, X j → Y} (hR_top : Tendsto R (ω : Filter ℕ) atTop)
    (hε_zero : Tendsto ε (ω : Filter ℕ) (𝓝 0))
    (hf_ev : ∀ᶠ j in (ω : Filter ℕ), IsPointedGHApprox (R j) (ε j) (x j) y₀ (f j)) :
    Metric.MetricUltralimit X x ω ≃ᵢ Y := by
  classical
  have hlim_ex : ∀ y : Metric.UltralimitBoundedSeq X x ω,
      ∃ q : Y, Tendsto (fun j ↦ f j (y.1 j)) (ω : Filter ℕ) (𝓝 q) :=
    exists_tendsto_approx_apply hR_top hε_zero hf_ev
  have hdist_preserve : ∀ (y z : Metric.UltralimitBoundedSeq X x ω) {qy qz : Y},
      Tendsto (fun j ↦ f j (y.1 j)) (ω : Filter ℕ) (𝓝 qy) →
      Tendsto (fun j ↦ f j (z.1 j)) (ω : Filter ℕ) (𝓝 qz) →
      dist qy qz = (ω : Filter ℕ).limUnder fun j ↦ dist (y.1 j) (z.1 j) :=
    fun y z {qy qz} hqy hqz ↦ by
      obtain ⟨M₁, hM₁⟩ := y.2
      obtain ⟨M₂, hM₂⟩ := z.2
      have hdiff : Tendsto (fun j ↦ dist (f j (y.1 j)) (f j (z.1 j)) - dist (y.1 j) (z.1 j))
          (ω : Filter ℕ) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [hf_ev, hM₁, hM₂,
          hR_top.eventually (eventually_ge_atTop (max M₁ M₂)),
          hε_zero.eventually (gt_mem_nhds hδ)] with j hfj hj₁ hj₂ hjR hjε
        have hy_in : y.1 j ∈ closedBall (x j) (R j) :=
          mem_closedBall.mpr ((hj₁.trans (le_max_left M₁ M₂)).trans hjR)
        have hz_in : z.1 j ∈ closedBall (x j) (R j) :=
          mem_closedBall.mpr ((hj₂.trans (le_max_right M₁ M₂)).trans hjR)
        rw [Real.dist_eq, sub_zero]
        exact ((isPointedGHApprox_iff.mp hfj).2.1 (y.1 j) hy_in (z.1 j) hz_in).trans hjε
      have hlim_yz := Metric.tendsto_dist_ultralimitBoundedSeq y z
      have hlim_f : Tendsto (fun j ↦ dist (f j (y.1 j)) (f j (z.1 j))) (ω : Filter ℕ)
          (𝓝 ((ω : Filter ℕ).limUnder fun j ↦ dist (y.1 j) (z.1 j))) := by
        simpa using hdiff.add hlim_yz
      exact tendsto_nhds_unique (hqy.dist hqz) hlim_f
  let φ_seq : Metric.UltralimitBoundedSeq X x ω → Y := fun y ↦ (hlim_ex y).choose
  have hφ_lim : ∀ y, Tendsto (fun j ↦ f j (y.1 j)) (ω : Filter ℕ) (𝓝 (φ_seq y)) :=
    fun y ↦ (hlim_ex y).choose_spec
  let Φ : Metric.MetricUltralimit X x ω → Y := Quotient.lift φ_seq fun y z hyz ↦ by
    have hd := hdist_preserve y z (hφ_lim y) (hφ_lim z)
    have h0 : ((ω : Filter ℕ).limUnder fun j ↦ dist (y.1 j) (z.1 j)) = 0 := hyz
    exact dist_eq_zero.mp (hd.trans h0)
  have hΦ_isom : Isometry Φ := Isometry.of_dist_eq fun u v ↦
    Quotient.inductionOn₂ u v fun y z ↦ hdist_preserve y z (hφ_lim y) (hφ_lim z)
  have hΦ_surj : Function.Surjective Φ := fun q ↦ by
    have hlift_ev : ∀ᶠ j in (ω : Filter ℕ),
        ∃ zj ∈ closedBall (x j) (R j), dist (f j zj) q < ε j ∧ dist zj (x j) < dist y₀ q + 2 := by
      filter_upwards [hf_ev, hR_top.eventually (eventually_ge_atTop (dist y₀ q + 1)),
        hε_zero.eventually (gt_mem_nhds one_pos)] with j hfj hjR hjε
      change ε j < 1 at hjε
      exact hfj.exists_lift_of_dist_le hjε.le le_rfl hjR
    have hex_z : ∀ j : ℕ, ∃ zj : X j,
        (∃ w ∈ closedBall (x j) (R j), dist (f j w) q < ε j ∧ dist w (x j) < dist y₀ q + 2) →
          dist (f j zj) q < ε j ∧ dist zj (x j) < dist y₀ q + 2 := fun j ↦ by
      by_cases hj : ∃ w ∈ closedBall (x j) (R j),
          dist (f j w) q < ε j ∧ dist w (x j) < dist y₀ q + 2
      · obtain ⟨w, -, hw1, hw2⟩ := hj
        exact ⟨w, fun _ ↦ ⟨hw1, hw2⟩⟩
      · exact ⟨x j, fun h' ↦ False.elim (hj h')⟩
    choose zj hzj using hex_z
    have hzj_bdd : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ), dist (zj j) (x j) ≤ M := by
      refine ⟨dist y₀ q + 2, ?_⟩
      filter_upwards [hlift_ev] with j hj
      exact (hzj j hj).2.le
    have hq_lim : Tendsto (fun j ↦ f j (zj j)) (ω : Filter ℕ) (𝓝 q) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [hlift_ev, hε_zero.eventually (gt_mem_nhds hδ)] with j hj hjε
      exact ((hzj j hj).1).trans hjε
    exact ⟨Metric.ultralimitMk zj hzj_bdd,
      tendsto_nhds_unique (hφ_lim ⟨zj, hzj_bdd⟩) hq_lim⟩
  exact
    { toEquiv := Equiv.ofBijective Φ ⟨hΦ_isom.injective, hΦ_surj⟩
      isometry_toFun := hΦ_isom }

/-- Along `ω`, `f j (y j)` converges in `Y` to `ultralimitIsometryEquivOfFamily _ _ _ [y]`. -/
theorem tendsto_ultralimitIsometryEquivOfFamily_mk {ω : Ultrafilter ℕ} {R ε : ℕ → ℝ}
    {f : ∀ j, X j → Y} (hR_top : Tendsto R (ω : Filter ℕ) atTop)
    (hε_zero : Tendsto ε (ω : Filter ℕ) (𝓝 0))
    (hf_ev : ∀ᶠ j in (ω : Filter ℕ), IsPointedGHApprox (R j) (ε j) (x j) y₀ (f j))
    (y : ∀ j, X j) (hy : ∃ M : ℝ, ∀ᶠ j in (ω : Filter ℕ), dist (y j) (x j) ≤ M) :
    Tendsto (fun j ↦ f j (y j)) (ω : Filter ℕ)
      (𝓝 (ultralimitIsometryEquivOfFamily hR_top hε_zero hf_ev (Metric.ultralimitMk y hy))) := by
  let ySeq : Metric.UltralimitBoundedSeq X x ω := ⟨y, hy⟩
  change Tendsto (fun j ↦ f j (ySeq.1 j)) (ω : Filter ℕ)
    (𝓝 ((ultralimitIsometryEquivOfFamily hR_top hε_zero hf_ev).toEquiv (Quotient.mk _ ySeq)))
  dsimp only [ultralimitIsometryEquivOfFamily, Equiv.ofBijective_apply, Quotient.lift_mk]
  exact (exists_tendsto_approx_apply hR_top hε_zero hf_ev ySeq).choose_spec

@[simp, grind =]
theorem ultralimitIsometryEquivOfFamily_basepoint {ω : Ultrafilter ℕ} {R ε : ℕ → ℝ}
    {f : ∀ j, X j → Y} (hR_top : Tendsto R (ω : Filter ℕ) atTop)
    (hε_zero : Tendsto ε (ω : Filter ℕ) (𝓝 0))
    (hf_ev : ∀ᶠ j in (ω : Filter ℕ), IsPointedGHApprox (R j) (ε j) (x j) y₀ (f j)) :
    ultralimitIsometryEquivOfFamily hR_top hε_zero hf_ev (Metric.ultralimitBasepoint X x ω) =
      y₀ := by
  have hlim := tendsto_ultralimitIsometryEquivOfFamily_mk hR_top hε_zero hf_ev x
    ⟨0, Eventually.of_forall fun _ ↦ by simp⟩
  have hconst : Tendsto (fun j ↦ f j (x j)) (ω : Filter ℕ) (𝓝 y₀) := by
    refine (tendsto_const_nhds (x := y₀)).congr' ?_
    filter_upwards [hf_ev] with j hfj
    exact (isPointedGHApprox_iff.mp hfj).1.symm
  exact tendsto_nhds_unique hlim hconst

/-- If a sequence of pointed pseudometric spaces `(X j, x j)` converges in `TendstoPointedGH` to a
proper pointed metric space `(Y, y₀)`, then for every free ultrafilter `ω` on `ℕ`, the pointed
metric ultralimit `Metric.MetricUltralimit X x ω` is pointedly isometric to `(Y, y₀)`. -/
noncomputable def TendstoPointedGH.ultralimitIsometryEquiv (h : TendstoPointedGH X x y₀)
    {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    Metric.MetricUltralimit X x ω ≃ᵢ Y :=
  ultralimitIsometryEquivOfFamily
    (h.exists_ultrafilter_approx_family hω).choose_spec.choose_spec.choose_spec.2.1
    (h.exists_ultrafilter_approx_family hω).choose_spec.choose_spec.choose_spec.2.2.1
    (h.exists_ultrafilter_approx_family hω).choose_spec.choose_spec.choose_spec.2.2.2

/-- The canonical pointed isometry `TendstoPointedGH.ultralimitIsometryEquiv` sends
`Metric.ultralimitBasepoint` to `y₀`. -/
@[simp, grind =]
theorem TendstoPointedGH.ultralimitIsometryEquiv_basepoint (h : TendstoPointedGH X x y₀)
    {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    h.ultralimitIsometryEquiv hω (Metric.ultralimitBasepoint X x ω) = y₀ :=
  ultralimitIsometryEquivOfFamily_basepoint _ _ _

end ProperTarget

end PointedGHUltralimit

/-! ### Equivariant Pointed Gromov–Hausdorff Approximations, Distance, and Convergence -/

section EquivGHDefs

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A two-scale **$(R, \varepsilon)$-equivariant pointed Gromov–Hausdorff approximation** from
`(Γ, X, x)` to `(Λ, Y, y)` consists of `0 < ε` and maps `f : X → Y`, `φ : Γ → Λ`, `ψ : Λ → Γ`
(depending only on `closedBall x R`, `{g : Γ | dist (g • x) x ≤ R}`, and
`{h : Λ | dist (h • y) y ≤ R - ε}`) such that:
1. `f` is a pointed `(R, ε)`-Gromov–Hausdorff approximation (`f x = y`, `< ε` distortion on
   `closedBall x R`, and `< ε` surjectivity onto `closedBall y (R - ε)`);
2. for every `g : Γ` with `dist (g • x) x ≤ R` and `z ∈ closedBall x R` with
   `g • z ∈ closedBall x R`, `dist (f (g • z)) (φ g • f z) < ε`;
3. for every `h : Λ` with `dist (h • y) y ≤ R - ε`, one has `dist (ψ h • x) x ≤ R`, and for every
   `z ∈ closedBall x R` with `ψ h • z ∈ closedBall x R`, `dist (f (ψ h • z)) (h • f z) < ε`. -/
def IsEquivPointedGHApproxAt (R ε : ℝ) (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) (f : X → Y) (φ : Γ → Λ) (ψ : Λ → Γ) : Prop :=
  0 < ε ∧
  IsPointedGHApprox R ε x y f ∧
  (∀ g : Γ, dist (g • x) x ≤ R →
    ∀ z ∈ closedBall x R, g • z ∈ closedBall x R → dist (f (g • z)) (φ g • f z) < ε) ∧
  (∀ h : Λ, dist (h • y) y ≤ R - ε →
    dist (ψ h • x) x ≤ R ∧
    ∀ z ∈ closedBall x R, ψ h • z ∈ closedBall x R → dist (f (ψ h • z)) (h • f z) < ε)

/-- Definitional equality for `GromovHausdorff.IsEquivPointedGHApproxAt`. -/
theorem isEquivPointedGHApproxAt_def (R ε : ℝ) (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) (f : X → Y) (φ : Γ → Λ) (ψ : Λ → Γ) :
    IsEquivPointedGHApproxAt R ε Γ x Λ y f φ ψ =
      (0 < ε ∧
        IsPointedGHApprox R ε x y f ∧
        (∀ g : Γ, dist (g • x) x ≤ R →
          ∀ z ∈ closedBall x R, g • z ∈ closedBall x R → dist (f (g • z)) (φ g • f z) < ε) ∧
        (∀ h : Λ, dist (h • y) y ≤ R - ε →
          dist (ψ h • x) x ≤ R ∧
          ∀ z ∈ closedBall x R, ψ h • z ∈ closedBall x R → dist (f (ψ h • z)) (h • f z) < ε)) :=
  rfl

@[simp, grind =]
theorem isEquivPointedGHApproxAt_iff {R ε : ℝ} {Γ : Subgroup (X ≃ᵢ X)} {x : X}
    {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ} :
    IsEquivPointedGHApproxAt R ε Γ x Λ y f φ ψ ↔
      0 < ε ∧
      IsPointedGHApprox R ε x y f ∧
      (∀ g : Γ, dist (g • x) x ≤ R →
        ∀ z ∈ closedBall x R, g • z ∈ closedBall x R → dist (f (g • z)) (φ g • f z) < ε) ∧
      (∀ h : Λ, dist (h • y) y ≤ R - ε →
        dist (ψ h • x) x ≤ R ∧
        ∀ z ∈ closedBall x R, ψ h • z ∈ closedBall x R → dist (f (ψ h • z)) (h • f z) < ε) :=
  Iff.rfl

/-- Single-scale **$\varepsilon$-equivariant pointed Gromov–Hausdorff approximation** at radius
$R = 1 / \varepsilon$, with `0 < ε` guarding `1 / ε`. -/
def IsEquivPointedGHApprox (ε : ℝ) (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) (f : X → Y) (φ : Γ → Λ) (ψ : Λ → Γ) : Prop :=
  IsEquivPointedGHApproxAt (1 / ε) ε Γ x Λ y f φ ψ

/-- Definitional equality for `GromovHausdorff.IsEquivPointedGHApprox`. -/
theorem isEquivPointedGHApprox_def (ε : ℝ) (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) (f : X → Y) (φ : Γ → Λ) (ψ : Λ → Γ) :
    IsEquivPointedGHApprox ε Γ x Λ y f φ ψ =
      IsEquivPointedGHApproxAt (1 / ε) ε Γ x Λ y f φ ψ :=
  rfl

@[simp, grind =]
theorem isEquivPointedGHApprox_iff {ε : ℝ} {Γ : Subgroup (X ≃ᵢ X)} {x : X}
    {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ} :
    IsEquivPointedGHApprox ε Γ x Λ y f φ ψ ↔
      IsEquivPointedGHApproxAt (1 / ε) ε Γ x Λ y f φ ψ :=
  Iff.rfl

theorem IsEquivPointedGHApproxAt.eps_pos {R ε : ℝ} {Γ : Subgroup (X ≃ᵢ X)} {x : X}
    {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ}
    (h : IsEquivPointedGHApproxAt R ε Γ x Λ y f φ ψ) : 0 < ε :=
  h.1

theorem IsEquivPointedGHApproxAt.isPointedGHApprox {R ε : ℝ} {Γ : Subgroup (X ≃ᵢ X)} {x : X}
    {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ}
    (h : IsEquivPointedGHApproxAt R ε Γ x Λ y f φ ψ) : IsPointedGHApprox R ε x y f :=
  h.2.1

theorem isEquivPointedGHApproxAt_id {R ε : ℝ} (hε : 0 < ε) (Γ : Subgroup (X ≃ᵢ X)) (x : X) :
    IsEquivPointedGHApproxAt R ε Γ x Γ x id id id :=
  ⟨hε, isPointedGHApprox_id R hε x, fun _ _ _ _ _ ↦ by simpa using hε,
    fun _ hh ↦ ⟨hh.trans (by linarith), fun _ _ _ ↦ by simpa using hε⟩⟩

theorem isEquivPointedGHApprox_id {ε : ℝ} (hε : 0 < ε) (Γ : Subgroup (X ≃ᵢ X)) (x : X) :
    IsEquivPointedGHApprox ε Γ x Γ x id id id :=
  isEquivPointedGHApproxAt_id hε Γ x

/-- When `2 * R < ε` (in particular for `IsEquivPointedGHApprox ε` whenever `ε > √2`, such as
`ε = 2`), the constant triple `(fun _ ↦ y, 1, 1)` is unconditionally an `(R, ε)`-equivariant
pointed Gromov–Hausdorff approximation. -/
theorem isEquivPointedGHApproxAt_const_of_two_mul_lt {R ε : ℝ} (hε : 0 < ε) (hR : 2 * R < ε)
    (Γ : Subgroup (X ≃ᵢ X)) (x : X) (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    IsEquivPointedGHApproxAt R ε Γ x Λ y (fun _ ↦ y) (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine ⟨hε, isPointedGHApprox_iff.mpr ⟨rfl, fun z₁ hz₁ z₂ hz₂ ↦ ?_, fun w hw ↦ ?_⟩,
    fun _ _ _ _ _ ↦ by simpa using hε, fun h hh ↦ ?_⟩
  · rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    have htri := dist_triangle z₁ x z₂
    rw [dist_comm x z₂] at htri
    linarith [mem_closedBall.mp hz₁, mem_closedBall.mp hz₂]
  · exfalso
    have hw0 : 0 ≤ dist w y := dist_nonneg
    have hR0 : 0 ≤ R := by linarith [mem_closedBall.mp hw]
    linarith [mem_closedBall.mp hw]
  · exfalso
    have hh0 : 0 ≤ dist (h • y) y := dist_nonneg
    have hR0 : 0 ≤ R := by linarith
    linarith

theorem isEquivPointedGHApprox_const_of_gt_sqrt_two {ε : ℝ} (hε_pos : 0 < ε) (hε_sq : 2 < ε ^ 2)
    (Γ : Subgroup (X ≃ᵢ X)) (x : X) (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    IsEquivPointedGHApprox ε Γ x Λ y (fun _ ↦ y) (fun _ ↦ 1) (fun _ ↦ 1) :=
  isEquivPointedGHApproxAt_const_of_two_mul_lt hε_pos
    (by
      rw [mul_one_div, div_lt_iff₀ hε_pos]
      linarith) Γ x Λ y

/-- Any pointed equivariant isometry `F : X ≃ᵢ Y` induces an `(R, ε)`-equivariant pointed
Gromov–Hausdorff approximation for every `R : ℝ` and `ε > 0`. -/
theorem isEquivPointedGHApproxAt_of_isPointedEquivIsometry {R ε : ℝ} (hε : 0 < ε)
    {Γ : Subgroup (X ≃ᵢ X)} {x : X} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} {F : X ≃ᵢ Y}
    (hF : Metric.IsPointedEquivIsometry Γ x Λ y F) :
    IsEquivPointedGHApproxAt R ε Γ x Λ y F hF.2.mulEquiv hF.2.mulEquiv.symm := by
  refine ⟨hε, isPointedGHApprox_iff.mpr ⟨hF.1, fun z₁ _ z₂ _ ↦ by simpa [F.dist_eq] using hε,
      fun w hw ↦ ⟨F.symm w, ?_, by simpa using hε⟩⟩,
    fun g _ z _ _ ↦ ?_, fun h hh ↦ ⟨?_, fun z _ _ ↦ ?_⟩⟩
  · rw [mem_closedBall, ← F.dist_eq, F.apply_symm_apply, hF.1]
    exact (mem_closedBall.mp hw).trans (by linarith)
  · rw [hF.2.mulEquiv_apply_smul, dist_self]
    exact hε
  · have hsmul : F (hF.2.mulEquiv.symm h • x) = h • y := by
      have h1 := hF.2.mulEquiv_apply_smul (hF.2.mulEquiv.symm h) x
      rw [MulEquiv.apply_symm_apply] at h1
      exact h1.symm.trans (congrArg (fun u ↦ h • u) hF.1)
    rw [← F.dist_eq, hsmul, hF.1]
    exact hh.trans (by linarith)
  · have hsmul : F (hF.2.mulEquiv.symm h • z) = h • F z := by
      have h1 := hF.2.mulEquiv_apply_smul (hF.2.mulEquiv.symm h) z
      rw [MulEquiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hsmul, dist_self]
    exact hε

theorem isEquivPointedGHApprox_of_isPointedEquivIsometry {ε : ℝ} (hε : 0 < ε)
    {Γ : Subgroup (X ≃ᵢ X)} {x : X} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} {F : X ≃ᵢ Y}
    (hF : Metric.IsPointedEquivIsometry Γ x Λ y F) :
    IsEquivPointedGHApprox ε Γ x Λ y F hF.2.mulEquiv hF.2.mulEquiv.symm :=
  isEquivPointedGHApproxAt_of_isPointedEquivIsometry hε hF

/-- For trivial subgroups `⊥`, `IsEquivPointedGHApprox ε ⊥ x ⊥ y f φ ψ` reduces identically to
`0 < ε ∧ IsPointedGHApprox (1 / ε) ε x y f`. -/
theorem isEquivPointedGHApprox_bot_iff {ε : ℝ} {x : X} {y : Y} {f : X → Y}
    {φ : (⊥ : Subgroup (X ≃ᵢ X)) → (⊥ : Subgroup (Y ≃ᵢ Y))}
    {ψ : (⊥ : Subgroup (Y ≃ᵢ Y)) → (⊥ : Subgroup (X ≃ᵢ X))} :
    IsEquivPointedGHApprox ε ⊥ x ⊥ y f φ ψ ↔ 0 < ε ∧ IsPointedGHApprox (1 / ε) ε x y f := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hε, hf⟩
    have hg1 : ∀ g : (⊥ : Subgroup (X ≃ᵢ X)), (g : X ≃ᵢ X) = 1 :=
      fun g ↦ Subgroup.mem_bot.mp g.2
    have hh1 : ∀ h : (⊥ : Subgroup (Y ≃ᵢ Y)), (h : Y ≃ᵢ Y) = 1 :=
      fun h ↦ Subgroup.mem_bot.mp h.2
    refine ⟨hε, hf, fun g _ z _ _ ↦ ?_, fun h _ ↦ ⟨?_, fun z _ _ ↦ ?_⟩⟩
    · change dist (f ((g : X ≃ᵢ X) z)) ((φ g : Y ≃ᵢ Y) (f z)) < ε
      rw [hg1 g, hh1 (φ g)]
      simpa using hε
    · change dist ((ψ h : X ≃ᵢ X) x) x ≤ 1 / ε
      rw [hg1 (ψ h)]
      simpa using (one_div_pos.mpr hε).le
    · change dist (f ((ψ h : X ≃ᵢ X) z)) ((h : Y ≃ᵢ Y) (f z)) < ε
      rw [hg1 (ψ h), hh1 h]
      simpa using hε

/-- Mutual $\varepsilon$-equivariant pointed Gromov–Hausdorff approximation between `(Γ, X, x)` and
`(Λ, Y, y)`. -/
def IsMutuallyEquivPointedGHApprox (ε : ℝ) (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) : Prop :=
  (∃ f φ ψ, IsEquivPointedGHApprox ε Γ x Λ y f φ ψ) ∧
  (∃ g φ' ψ', IsEquivPointedGHApprox ε Λ y Γ x g φ' ψ')

theorem IsMutuallyEquivPointedGHApprox.symm {ε : ℝ} {Γ : Subgroup (X ≃ᵢ X)} {x : X}
    {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} (h : IsMutuallyEquivPointedGHApprox ε Γ x Λ y) :
    IsMutuallyEquivPointedGHApprox ε Λ y Γ x :=
  ⟨h.2, h.1⟩

theorem isMutuallyEquivPointedGHApprox_two (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    IsMutuallyEquivPointedGHApprox 2 Γ x Λ y :=
  ⟨⟨_, _, _, isEquivPointedGHApprox_const_of_gt_sqrt_two (by norm_num) (by norm_num) Γ x Λ y⟩,
   ⟨_, _, _, isEquivPointedGHApprox_const_of_gt_sqrt_two (by norm_num) (by norm_num) Λ y Γ x⟩⟩

/-- **Equivariant pointed Gromov–Hausdorff pseudodistance**
`equivPointedGHDist Γ x Λ y ∈ [0, 2]`, defined as the infimum of all `ε` admitting mutual
`ε`-equivariant pointed Gromov–Hausdorff approximations (always nonempty via `ε = 2` and bounded
below by `0`). -/
noncomputable def equivPointedGHDist (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) : ℝ :=
  sInf {ε : ℝ | IsMutuallyEquivPointedGHApprox ε Γ x Λ y}

theorem equivPointedGHDist_def (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    equivPointedGHDist Γ x Λ y = sInf {ε : ℝ | IsMutuallyEquivPointedGHApprox ε Γ x Λ y} :=
  rfl

/-- **Equivariant pointed Gromov–Hausdorff convergence** of `(Γ j, X j, x j)` to `(Λ, Y, y)` along
`atTop`: for every `ε > 0`, eventually along `atTop` there exists an `ε`-equivariant pointed
Gromov–Hausdorff approximation from `(Γ j, X j, x j)` to `(Λ, Y, y)`. -/
def TendstoEquivPointedGH {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ j, PseudoMetricSpace (X j)]
    (Γ : ∀ j, Subgroup (X j ≃ᵢ X j)) (x : ∀ j, X j) (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, ∃ f φ ψ, IsEquivPointedGHApprox ε (Γ j) (x j) Λ y f φ ψ

theorem tendstoEquivPointedGH_def {ι : Type*} [Preorder ι] {X : ι → Type*}
    [∀ j, PseudoMetricSpace (X j)] (Γ : ∀ j, Subgroup (X j ≃ᵢ X j)) (x : ∀ j, X j)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    TendstoEquivPointedGH Γ x Λ y =
      ∀ ε > 0, ∀ᶠ j in atTop, ∃ f φ ψ, IsEquivPointedGHApprox ε (Γ j) (x j) Λ y f φ ψ :=
  rfl

@[simp, grind =]
theorem tendstoEquivPointedGH_iff {ι : Type*} [Preorder ι] {X : ι → Type*}
    [∀ j, PseudoMetricSpace (X j)] {Γ : ∀ j, Subgroup (X j ≃ᵢ X j)} {x : ∀ j, X j}
    {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} :
    TendstoEquivPointedGH Γ x Λ y ↔
      ∀ ε > 0, ∀ᶠ j in atTop, ∃ f φ ψ, IsEquivPointedGHApprox ε (Γ j) (x j) Λ y f φ ψ :=
  Iff.rfl

end EquivGHDefs

/-! ### Monotonicity, Quantitative Composition, and Approximate Inversion -/

section CompositionAndMetric

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Monotonicity of `IsEquivPointedGHApproxAt` in `ε` at fixed radius `R`. -/
theorem IsEquivPointedGHApproxAt.mono_eps {R ε ε' : ℝ} {Γ : Subgroup (X ≃ᵢ X)} {x : X}
    {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ}
    (h : IsEquivPointedGHApproxAt R ε Γ x Λ y f φ ψ) (hε : ε ≤ ε') :
    IsEquivPointedGHApproxAt R ε' Γ x Λ y f φ ψ := by
  obtain ⟨hε_pos, hf, hφ, hψ⟩ := h
  obtain ⟨hfx, hdist, hsurj⟩ := isPointedGHApprox_iff.mp hf
  refine ⟨hε_pos.trans_le hε, isPointedGHApprox_iff.mpr ⟨hfx,
      fun z₁ hz₁ z₂ hz₂ ↦ (hdist z₁ hz₁ z₂ hz₂).trans_le hε, fun w hw ↦ ?_⟩,
    fun g hg z hz hgz ↦ (hφ g hg z hz hgz).trans_le hε,
    fun γ hγ ↦ ⟨(hψ γ (hγ.trans (by linarith))).1,
      fun z hz hψz ↦ ((hψ γ (hγ.trans (by linarith))).2 z hz hψz).trans_le hε⟩⟩
  have hw' : w ∈ closedBall y (R - ε) :=
    mem_closedBall.mpr ((mem_closedBall.mp hw).trans (by linarith))
  obtain ⟨z, hz_mem, hzw⟩ := hsurj w hw'
  exact ⟨z, hz_mem, hzw.trans_le hε⟩

/-- **Two-scale monotonicity**: if `0 ≤ R'`, `R' + ε ≤ R`, and `2 * ε ≤ ε'`, any
`(R, ε)`-equivariant pointed Gromov–Hausdorff approximation induces an `(R', ε')`-equivariant
pointed Gromov–Hausdorff approximation with the same `(f, φ)` and clamped lift `ψ'`. -/
theorem IsEquivPointedGHApproxAt.mono {R R' ε ε' : ℝ} {Γ : Subgroup (X ≃ᵢ X)} {x : X}
    {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ}
    (h : IsEquivPointedGHApproxAt R ε Γ x Λ y f φ ψ) (hR0 : 0 ≤ R') (hR : R' + ε ≤ R)
    (hε : 2 * ε ≤ ε') :
    ∃ ψ' : Λ → Γ, IsEquivPointedGHApproxAt R' ε' Γ x Λ y f φ ψ' := by
  classical
  obtain ⟨hε_pos, hf, hφ, hψ⟩ := h
  obtain ⟨hfx, hdist, hsurj⟩ := isPointedGHApprox_iff.mp hf
  have hR_le : R' ≤ R := by linarith
  have hε_le : ε ≤ ε' := by linarith
  let ψ' : Λ → Γ := fun γ ↦ if dist (ψ γ • x) x ≤ R' then ψ γ else 1
  have hψ'_rad_le : ∀ {γ : Λ}, dist (γ • y) y ≤ R' - ε' → dist (ψ γ • x) x ≤ R' :=
    fun {γ} hγ ↦ by
      have hγR : dist (γ • y) y ≤ R - ε := by linarith
      obtain ⟨hψ_rad, hψ_eqv⟩ := hψ γ hγR
      have hx_mem : x ∈ closedBall x R := mem_closedBall_self (hR0.trans hR_le)
      have hψx_mem : ψ γ • x ∈ closedBall x R := mem_closedBall.mpr hψ_rad
      have heqv := hψ_eqv x hx_mem hψx_mem
      rw [hfx] at heqv
      have hd := abs_lt.mp (hdist (ψ γ • x) hψx_mem x hx_mem)
      rw [hfx] at hd
      have htri := dist_triangle (f (ψ γ • x)) (γ • y) y
      linarith
  refine ⟨ψ', by linarith,
    isPointedGHApprox_iff.mpr ⟨hfx, fun z₁ hz₁ z₂ hz₂ ↦
      (hdist z₁ (closedBall_subset_closedBall hR_le hz₁) z₂
        (closedBall_subset_closedBall hR_le hz₂)).trans_le hε_le, fun w hw ↦ ?_⟩,
    fun g hg z hz hgz ↦ (hφ g (hg.trans hR_le) z (closedBall_subset_closedBall hR_le hz)
      (closedBall_subset_closedBall hR_le hgz)).trans_le hε_le,
    fun γ hγ ↦ ?_⟩
  · have hw_sub : dist w y ≤ R' - ε' := mem_closedBall.mp hw
    obtain ⟨z, hz_R, hzw⟩ := hsurj w (mem_closedBall.mpr (by linarith))
    have hd := abs_lt.mp (hdist z hz_R x (mem_closedBall_self (hR0.trans hR_le)))
    rw [hfx] at hd
    have htri := dist_triangle (f z) w y
    exact ⟨z, mem_closedBall.mpr (by linarith), hzw.trans_le hε_le⟩
  · have hle_R' := hψ'_rad_le hγ
    have heq : ψ' γ = ψ γ := ite_eq_left hle_R'
    rw [heq]
    refine ⟨hle_R', fun z hz hψz ↦ ?_⟩
    exact ((hψ γ (by linarith)).2 z (closedBall_subset_closedBall hR_le hz)
      (closedBall_subset_closedBall hR_le hψz)).trans_le hε_le

/-- **Single-scale monotonicity**: if `2 * ε ≤ ε'`, any `ε`-equivariant pointed Gromov–Hausdorff
approximation yields an `ε'`-equivariant pointed Gromov–Hausdorff approximation. -/
theorem IsEquivPointedGHApprox.mono {ε ε' : ℝ} {Γ : Subgroup (X ≃ᵢ X)} {x : X}
    {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ}
    (h : IsEquivPointedGHApprox ε Γ x Λ y f φ ψ) (hε : 2 * ε ≤ ε') :
    ∃ f' φ' ψ', IsEquivPointedGHApprox ε' Γ x Λ y f' φ' ψ' := by
  have hε_pos : 0 < ε := h.1
  have hε_le : ε ≤ ε' := by linarith
  have hε'_pos : 0 < ε' := hε_pos.trans_le hε_le
  by_cases hgt1 : 1 < ε'
  · obtain ⟨_, hf, hφ, _⟩ := h
    obtain ⟨hfx, hdist, _⟩ := isPointedGHApprox_iff.mp hf
    have hR_le : 1 / ε' ≤ 1 / ε := one_div_le_one_div_of_le hε_pos hε_le
    have hneg : 1 / ε' - ε' < 0 := by
      rw [sub_lt_zero, div_lt_iff₀ hε'_pos]
      nlinarith
    refine ⟨f, φ, fun _ ↦ 1, hε'_pos, isPointedGHApprox_iff.mpr ⟨hfx,
        fun z₁ hz₁ z₂ hz₂ ↦ (hdist z₁ (closedBall_subset_closedBall hR_le hz₁) z₂
          (closedBall_subset_closedBall hR_le hz₂)).trans_le hε_le,
        fun w hw ↦ False.elim (by linarith [dist_nonneg (x := w) (y := y), mem_closedBall.mp hw])⟩,
      fun g hg z hz hgz ↦ (hφ g (hg.trans hR_le) z (closedBall_subset_closedBall hR_le hz)
        (closedBall_subset_closedBall hR_le hgz)).trans_le hε_le,
      fun γ hγ ↦ False.elim (by linarith [dist_nonneg (x := γ • y) (y := y)])⟩
  · push Not at hgt1
    have hgap : 1 / ε' + ε ≤ 1 / ε := by
      have h1 : 1 / ε' ≤ 1 / (2 * ε) := one_div_le_one_div_of_le (by positivity) hε
      have h2 : 1 / (2 * ε) + ε ≤ 1 / ε := by
        have hmul : (1 / (2 * ε) + ε) * (2 * ε) ≤ (1 / ε) * (2 * ε) := by
          have ha : (1 / (2 * ε) + ε) * (2 * ε) = 1 + 2 * ε ^ 2 := by
            field_simp
          have hb : (1 / ε) * (2 * ε) = 2 := by field_simp
          rw [ha, hb]
          have hε_half : ε ≤ 1 / 2 := by linarith
          nlinarith
        exact le_of_mul_le_mul_right hmul (by positivity)
      linarith
    obtain ⟨ψ', hψ'⟩ := IsEquivPointedGHApproxAt.mono h (one_div_pos.mpr hε'_pos).le hgap hε
    exact ⟨f, φ, ψ', hψ'⟩

/-- **Quantitative two-scale composition**: if `(f₁, φ₁, ψ₁)` is an `(R₁, ε₁)`-approximation and
`(f₂, φ₂, ψ₂)` is an `(R₂, ε₂)`-approximation with `0 ≤ R` and
`R + 2 * (ε₁ + ε₂) ≤ min R₁ R₂`, then `(f₂ ∘ f₁, φ₂ ∘ φ₁, ψ₁ ∘ ψ₂)` is an
`(R, 3 * (ε₁ + ε₂))`-equivariant pointed Gromov–Hausdorff approximation. -/
theorem IsEquivPointedGHApproxAt.comp {R R₁ R₂ ε₁ ε₂ : ℝ}
    {Γ₁ : Subgroup (X ≃ᵢ X)} {x₁ : X} {Γ₂ : Subgroup (Y ≃ᵢ Y)} {x₂ : Y}
    {Γ₃ : Subgroup (Z ≃ᵢ Z)} {x₃ : Z}
    {f₁ : X → Y} {φ₁ : Γ₁ → Γ₂} {ψ₁ : Γ₂ → Γ₁}
    {f₂ : Y → Z} {φ₂ : Γ₂ → Γ₃} {ψ₂ : Γ₃ → Γ₂}
    (h₁ : IsEquivPointedGHApproxAt R₁ ε₁ Γ₁ x₁ Γ₂ x₂ f₁ φ₁ ψ₁)
    (h₂ : IsEquivPointedGHApproxAt R₂ ε₂ Γ₂ x₂ Γ₃ x₃ f₂ φ₂ ψ₂)
    (hR0 : 0 ≤ R) (hR : R + 2 * (ε₁ + ε₂) ≤ min R₁ R₂) :
    IsEquivPointedGHApproxAt R (3 * (ε₁ + ε₂)) Γ₁ x₁ Γ₃ x₃ (f₂ ∘ f₁) (φ₂ ∘ φ₁) (ψ₁ ∘ ψ₂) := by
  obtain ⟨hε₁, hf₁, hφ₁, hψ₁⟩ := h₁
  obtain ⟨hε₂, hf₂, hφ₂, hψ₂⟩ := h₂
  obtain ⟨hfx₁, hdist₁, hsurj₁⟩ := isPointedGHApprox_iff.mp hf₁
  obtain ⟨hfx₂, hdist₂, hsurj₂⟩ := isPointedGHApprox_iff.mp hf₂
  have hR₁ : R + 2 * (ε₁ + ε₂) ≤ R₁ := hR.trans (min_le_left R₁ R₂)
  have hR₂ : R + 2 * (ε₁ + ε₂) ≤ R₂ := hR.trans (min_le_right R₁ R₂)
  have hRR₁ : R ≤ R₁ := by linarith
  have hRR₂ : R ≤ R₂ := by linarith
  have hf₁_rad_lt : ∀ {z : X}, z ∈ closedBall x₁ R → dist (f₁ z) x₂ < R + ε₁ := fun {z} hz ↦ by
    have hd := abs_lt.mp (hdist₁ z (closedBall_subset_closedBall hRR₁ hz) x₁
      (mem_closedBall_self (hR0.trans hRR₁)))
    rw [hfx₁] at hd
    linarith [mem_closedBall.mp hz]
  have hf₁_in_R₂ : ∀ {z : X}, z ∈ closedBall x₁ R → f₁ z ∈ closedBall x₂ R₂ :=
    fun {z} hz ↦ mem_closedBall.mpr (by linarith [hf₁_rad_lt hz])
  refine ⟨by positivity, isPointedGHApprox_iff.mpr ⟨by simp [hfx₁, hfx₂],
      fun z₁ hz₁ z₂ hz₂ ↦ ?_, fun w hw ↦ ?_⟩,
    fun g hg z hz hgz ↦ ?_, fun h hh ↦ ?_⟩
  · have hd₁ := abs_lt.mp (hdist₁ z₁ (closedBall_subset_closedBall hRR₁ hz₁) z₂
      (closedBall_subset_closedBall hRR₁ hz₂))
    have hd₂ := abs_lt.mp (hdist₂ (f₁ z₁) (hf₁_in_R₂ hz₁) (f₁ z₂) (hf₁_in_R₂ hz₂))
    rw [abs_lt]
    exact ⟨by dsimp only [Function.comp_apply]; linarith,
      by dsimp only [Function.comp_apply]; linarith⟩
  · have hw_R₂ : w ∈ closedBall x₃ (R₂ - ε₂) :=
      mem_closedBall.mpr (by linarith [mem_closedBall.mp hw])
    obtain ⟨u, hu_R₂, huw⟩ := hsurj₂ w hw_R₂
    have hdu := abs_lt.mp (hdist₂ u hu_R₂ x₂ (mem_closedBall_self (hR0.trans hRR₂)))
    rw [hfx₂] at hdu
    have htri_u := dist_triangle (f₂ u) w x₃
    have hu_R₁ : u ∈ closedBall x₂ (R₁ - ε₁) :=
      mem_closedBall.mpr (by linarith [mem_closedBall.mp hw])
    obtain ⟨z, hz_R₁, hzu⟩ := hsurj₁ u hu_R₁
    have hdz := abs_lt.mp (hdist₁ z hz_R₁ x₁ (mem_closedBall_self (hR0.trans hRR₁)))
    rw [hfx₁] at hdz
    have htri_z := dist_triangle (f₁ z) u x₂
    have hz_R : z ∈ closedBall x₁ R :=
      mem_closedBall.mpr (by linarith [mem_closedBall.mp hw])
    refine ⟨z, hz_R, ?_⟩
    have hdf₂ := abs_lt.mp (hdist₂ (f₁ z) (hf₁_in_R₂ hz_R) u hu_R₂)
    have htri_w := dist_triangle (f₂ (f₁ z)) (f₂ u) w
    dsimp only [Function.comp_apply]
    linarith
  · have hx₁_R : x₁ ∈ closedBall x₁ R := mem_closedBall_self hR0
    have hgx₁_R : g • x₁ ∈ closedBall x₁ R := mem_closedBall.mpr hg
    have heqv_x := hφ₁ g (hg.trans hRR₁) x₁
      (closedBall_subset_closedBall hRR₁ hx₁_R) (closedBall_subset_closedBall hRR₁ hgx₁_R)
    rw [hfx₁] at heqv_x
    have hd_gx := abs_lt.mp (hdist₁ (g • x₁) (closedBall_subset_closedBall hRR₁ hgx₁_R)
      x₁ (closedBall_subset_closedBall hRR₁ hx₁_R))
    rw [hfx₁] at hd_gx
    have htri_φx := dist_triangle (φ₁ g • x₂) (f₁ (g • x₁)) x₂
    rw [dist_comm (φ₁ g • x₂) (f₁ (g • x₁))] at htri_φx
    have hφ₁g_R₂ : dist (φ₁ g • x₂) x₂ ≤ R₂ := by linarith
    have heqv_z := hφ₁ g (hg.trans hRR₁) z
      (closedBall_subset_closedBall hRR₁ hz) (closedBall_subset_closedBall hRR₁ hgz)
    have hf₁gz_R₂ : f₁ (g • z) ∈ closedBall x₂ R₂ := hf₁_in_R₂ hgz
    have htri_φz := dist_triangle (φ₁ g • f₁ z) (f₁ (g • z)) x₂
    rw [dist_comm (φ₁ g • f₁ z) (f₁ (g • z))] at htri_φz
    have hφ₁zf_R₂ : φ₁ g • f₁ z ∈ closedBall x₂ R₂ :=
      mem_closedBall.mpr (by linarith [hf₁_rad_lt hgz])
    have heqv₂ := hφ₂ (φ₁ g) hφ₁g_R₂ (f₁ z) (hf₁_in_R₂ hz) hφ₁zf_R₂
    have hdf₂ := abs_lt.mp (hdist₂ (f₁ (g • z)) hf₁gz_R₂ (φ₁ g • f₁ z) hφ₁zf_R₂)
    have htri_fin := dist_triangle (f₂ (f₁ (g • z))) (f₂ (φ₁ g • f₁ z)) (φ₂ (φ₁ g) • f₂ (f₁ z))
    dsimp only [Function.comp_apply]
    linarith
  · have hh_R₂ : dist (h • x₃) x₃ ≤ R₂ - ε₂ := by linarith
    obtain ⟨hψ₂_rad, hψ₂_eqv⟩ := hψ₂ h hh_R₂
    have hx₂_R₂ : x₂ ∈ closedBall x₂ R₂ := mem_closedBall_self (hR0.trans hRR₂)
    have hψ₂x_R₂ : ψ₂ h • x₂ ∈ closedBall x₂ R₂ := mem_closedBall.mpr hψ₂_rad
    have heqv₂_x := hψ₂_eqv x₂ hx₂_R₂ hψ₂x_R₂
    rw [hfx₂] at heqv₂_x
    have hd₂_x := abs_lt.mp (hdist₂ (ψ₂ h • x₂) hψ₂x_R₂ x₂ hx₂_R₂)
    rw [hfx₂] at hd₂_x
    have htri_ψ₂ := dist_triangle (f₂ (ψ₂ h • x₂)) (h • x₃) x₃
    have hψ₂_R₁ : dist (ψ₂ h • x₂) x₂ ≤ R₁ - ε₁ := by linarith
    obtain ⟨hψ₁_rad, hψ₁_eqv⟩ := hψ₁ (ψ₂ h) hψ₂_R₁
    have hx₁_R₁ : x₁ ∈ closedBall x₁ R₁ := mem_closedBall_self (hR0.trans hRR₁)
    have hψ₁x_R₁ : ψ₁ (ψ₂ h) • x₁ ∈ closedBall x₁ R₁ := mem_closedBall.mpr hψ₁_rad
    have heqv₁_x := hψ₁_eqv x₁ hx₁_R₁ hψ₁x_R₁
    rw [hfx₁] at heqv₁_x
    have hd₁_x := abs_lt.mp (hdist₁ (ψ₁ (ψ₂ h) • x₁) hψ₁x_R₁ x₁ hx₁_R₁)
    rw [hfx₁] at hd₁_x
    have htri_ψ₁ := dist_triangle (f₁ (ψ₁ (ψ₂ h) • x₁)) (ψ₂ h • x₂) x₂
    refine ⟨by dsimp only [Function.comp_apply]; linarith, fun z hz hψz ↦ ?_⟩
    change ψ₁ (ψ₂ h) • z ∈ closedBall x₁ R at hψz
    have heqv₁_z := hψ₁_eqv z (closedBall_subset_closedBall hRR₁ hz)
      (closedBall_subset_closedBall hRR₁ hψz)
    have hf₁ψz_R₂ : f₁ (ψ₁ (ψ₂ h) • z) ∈ closedBall x₂ R₂ := hf₁_in_R₂ hψz
    have htri_ψ₂z := dist_triangle (ψ₂ h • f₁ z) (f₁ (ψ₁ (ψ₂ h) • z)) x₂
    rw [dist_comm (ψ₂ h • f₁ z) (f₁ (ψ₁ (ψ₂ h) • z))] at htri_ψ₂z
    have hψ₂f₁z_R₂ : ψ₂ h • f₁ z ∈ closedBall x₂ R₂ :=
      mem_closedBall.mpr (by linarith [hf₁_rad_lt hψz])
    have heqv₂_z := hψ₂_eqv (f₁ z) (hf₁_in_R₂ hz) hψ₂f₁z_R₂
    have hdf₂ := abs_lt.mp (hdist₂ (f₁ (ψ₁ (ψ₂ h) • z)) hf₁ψz_R₂ (ψ₂ h • f₁ z) hψ₂f₁z_R₂)
    have htri_fin := dist_triangle (f₂ (f₁ (ψ₁ (ψ₂ h) • z))) (f₂ (ψ₂ h • f₁ z)) (h • f₂ (f₁ z))
    dsimp only [Function.comp_apply]
    linarith

/-- **Unconditional single-scale composition**: for all `ε₁, ε₂ > 0`, an `ε₁`-approximation and an
`ε₂`-approximation compose to yield a `3 * (ε₁ + ε₂)`-equivariant pointed Gromov–Hausdorff
approximation. -/
theorem IsEquivPointedGHApprox.comp {ε₁ ε₂ : ℝ}
    {Γ₁ : Subgroup (X ≃ᵢ X)} {x₁ : X} {Γ₂ : Subgroup (Y ≃ᵢ Y)} {x₂ : Y}
    {Γ₃ : Subgroup (Z ≃ᵢ Z)} {x₃ : Z}
    {f₁ : X → Y} {φ₁ : Γ₁ → Γ₂} {ψ₁ : Γ₂ → Γ₁}
    {f₂ : Y → Z} {φ₂ : Γ₂ → Γ₃} {ψ₂ : Γ₃ → Γ₂}
    (h₁ : IsEquivPointedGHApprox ε₁ Γ₁ x₁ Γ₂ x₂ f₁ φ₁ ψ₁)
    (h₂ : IsEquivPointedGHApprox ε₂ Γ₂ x₂ Γ₃ x₃ f₂ φ₂ ψ₂) :
    ∃ f φ ψ, IsEquivPointedGHApprox (3 * (ε₁ + ε₂)) Γ₁ x₁ Γ₃ x₃ f φ ψ := by
  have hε₁ : 0 < ε₁ := h₁.1
  have hε₂ : 0 < ε₂ := h₂.1
  set s := ε₁ + ε₂
  have hs_pos : 0 < s := by positivity
  by_cases hs_half : s ≤ 1 / 2
  · refine ⟨f₂ ∘ f₁, φ₂ ∘ φ₁, ψ₁ ∘ ψ₂,
      IsEquivPointedGHApproxAt.comp h₁ h₂ (by positivity) ?_⟩
    have hsub : 1 / (3 * s) + 2 * s ≤ 1 / s := by
      have hmul : (1 / (3 * s) + 2 * s) * (3 * s) ≤ (1 / s) * (3 * s) := by
        have ha : (1 / (3 * s) + 2 * s) * (3 * s) = 1 + 6 * s ^ 2 := by
          field_simp
          ring
        have hb : (1 / s) * (3 * s) = 3 := by field_simp
        rw [ha, hb]
        nlinarith
      exact le_of_mul_le_mul_right hmul (by positivity)
    refine le_min (hsub.trans ?_) (hsub.trans ?_)
    · exact one_div_le_one_div_of_le hε₁ (by linarith)
    · exact one_div_le_one_div_of_le hε₂ (by linarith)
  · push Not at hs_half
    have hsq : 2 < (3 * s) ^ 2 := by nlinarith
    exact ⟨_, _, _, isEquivPointedGHApprox_const_of_gt_sqrt_two (by positivity) hsq Γ₁ x₁ Γ₃ x₃⟩

/-- Core two-scale approximate-inversion lemma: if `(f, φ, ψ)` is an `(R₀, ε)`-approximation with
`0 ≤ R`, `2 * R + 4 * ε ≤ R₀`, and `4 * ε ≤ η`, there exists an `(R, η)`-approximation in the
reverse direction. -/
theorem IsEquivPointedGHApproxAt.exists_approx_symm {R R₀ ε η : ℝ}
    {Γ : Subgroup (X ≃ᵢ X)} {x : X} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y}
    {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ}
    (h : IsEquivPointedGHApproxAt R₀ ε Γ x Λ y f φ ψ)
    (hR0 : 0 ≤ R) (h2R : 2 * R + 4 * ε ≤ R₀) (hη : 4 * ε ≤ η) :
    ∃ g φ' ψ', IsEquivPointedGHApproxAt R η Λ y Γ x g φ' ψ' := by
  classical
  obtain ⟨hε_pos, hf, hφ, hψ⟩ := h
  obtain ⟨hfx, hdist, hsurj⟩ := isPointedGHApprox_iff.mp hf
  have hR₀_nonneg : 0 ≤ R₀ := by linarith
  have hR_sub : R ≤ R₀ - ε := by linarith
  have hex_g : ∀ w : Y, ∃ z : X,
      (w = y → z = x) ∧
      (w ∈ closedBall y R → z ∈ closedBall x R₀ ∧ dist (f z) w < ε ∧ dist z x < R + 2 * ε) :=
    fun w ↦ by
      by_cases hwy : w = y
      · subst hwy
        exact ⟨x, fun _ ↦ rfl, fun _ ↦ ⟨mem_closedBall_self hR₀_nonneg,
          by simpa [hfx] using hε_pos, by rw [dist_self]; linarith⟩⟩
      · by_cases hwR : w ∈ closedBall y R
        · obtain ⟨z, hz_mem, hzw⟩ := hsurj w (closedBall_subset_closedBall hR_sub hwR)
          have hd := abs_lt.mp (hdist z hz_mem x (mem_closedBall_self hR₀_nonneg))
          rw [hfx] at hd
          have htri := dist_triangle (f z) w y
          exact ⟨z, fun h' ↦ False.elim (hwy h'),
            fun _ ↦ ⟨hz_mem, hzw, by linarith [mem_closedBall.mp hwR]⟩⟩
        · exact ⟨x, fun h' ↦ False.elim (hwy h'), fun h' ↦ False.elim (hwR h')⟩
  choose g hg_base hg_ball using hex_g
  refine ⟨g, ψ, φ, by linarith, isPointedGHApprox_iff.mpr ⟨hg_base y rfl,
      fun w₁ hw₁ w₂ hw₂ ↦ ?_, fun z hz ↦ ?_⟩,
    fun γ hγ w hw hγw ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨hz₁, hgw₁, _⟩ := hg_ball w₁ hw₁
    obtain ⟨hz₂, hgw₂, _⟩ := hg_ball w₂ hw₂
    have hdf := abs_lt.mp (hdist (g w₁) hz₁ (g w₂) hz₂)
    have htri₁ := dist_triangle4 (f (g w₁)) w₁ w₂ (f (g w₂))
    have htri₂ := dist_triangle4 w₁ (f (g w₁)) (f (g w₂)) w₂
    rw [dist_comm w₂ (f (g w₂))] at htri₁
    rw [dist_comm w₁ (f (g w₁))] at htri₂
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hz_mem : z ∈ closedBall x R₀ :=
      mem_closedBall.mpr ((mem_closedBall.mp hz).trans (by linarith))
    have hdfx := abs_lt.mp (hdist z hz_mem x (mem_closedBall_self hR₀_nonneg))
    rw [hfx] at hdfx
    have hfz_R : f z ∈ closedBall y R :=
      mem_closedBall.mpr (by linarith [mem_closedBall.mp hz])
    obtain ⟨hgfz_mem, hgfz_dist, -⟩ := hg_ball (f z) hfz_R
    have hdfz := abs_lt.mp (hdist (g (f z)) hgfz_mem z hz_mem)
    exact ⟨f z, hfz_R, by linarith⟩
  · obtain ⟨hψ_rad, hψ_eqv⟩ := hψ γ (hγ.trans hR_sub)
    obtain ⟨hgw_mem, hgw_dist, hgw_rad⟩ := hg_ball w hw
    obtain ⟨hgγw_mem, hgγw_dist, -⟩ := hg_ball (γ • w) hγw
    have hx_mem : x ∈ closedBall x R₀ := mem_closedBall_self hR₀_nonneg
    have hψx_mem : ψ γ • x ∈ closedBall x R₀ := mem_closedBall.mpr hψ_rad
    have heqv_x := hψ_eqv x hx_mem hψx_mem
    rw [hfx] at heqv_x
    have hd_ψx := abs_lt.mp (hdist (ψ γ • x) hψx_mem x hx_mem)
    rw [hfx] at hd_ψx
    have htri_ψx := dist_triangle (f (ψ γ • x)) (γ • y) y
    have hψx_rad : dist (ψ γ • x) x < R + 2 * ε := by linarith
    have hψgw_mem : ψ γ • g w ∈ closedBall x R₀ := by
      rw [mem_closedBall]
      calc dist (ψ γ • g w) x
          ≤ dist (ψ γ • g w) (ψ γ • x) + dist (ψ γ • x) x := dist_triangle _ _ _
        _ = dist (g w) x + dist (ψ γ • x) x := by rw [dist_smul]
        _ ≤ R₀ := by linarith
    have heqv_w := hψ_eqv (g w) hgw_mem hψgw_mem
    have hdf := abs_lt.mp (hdist (g (γ • w)) hgγw_mem (ψ γ • g w) hψgw_mem)
    have hγ_d : dist (γ • f (g w)) (γ • w) < ε := by simpa only [dist_smul] using hgw_dist
    have htri := dist_triangle4 (f (g (γ • w))) (γ • w) (γ • f (g w)) (f (ψ γ • g w))
    rw [dist_comm (γ • w) (γ • f (g w)), dist_comm (γ • f (g w)) (f (ψ γ • g w))] at htri
    linarith
  · have hk_mem : dist (k • x) x ≤ R₀ := hk.trans (by linarith)
    have hx_mem : x ∈ closedBall x R₀ := mem_closedBall_self hR₀_nonneg
    have hkx_mem : k • x ∈ closedBall x R₀ := mem_closedBall.mpr hk_mem
    have heqv_kx := hφ k hk_mem x hx_mem hkx_mem
    rw [hfx] at heqv_kx
    have hd_kx := abs_lt.mp (hdist (k • x) hkx_mem x hx_mem)
    rw [hfx] at hd_kx
    have htri_φk := dist_triangle (φ k • y) (f (k • x)) y
    rw [dist_comm (φ k • y) (f (k • x))] at htri_φk
    refine ⟨by linarith, fun w hw hφw ↦ ?_⟩
    obtain ⟨hgw_mem, hgw_dist, hgw_rad⟩ := hg_ball w hw
    obtain ⟨hgφw_mem, hgφw_dist, -⟩ := hg_ball (φ k • w) hφw
    have hkgw_mem : k • g w ∈ closedBall x R₀ := by
      rw [mem_closedBall]
      calc dist (k • g w) x ≤ dist (k • g w) (k • x) + dist (k • x) x := dist_triangle _ _ _
        _ = dist (g w) x + dist (k • x) x := by rw [dist_smul]
        _ ≤ R₀ := by linarith
    have heqv_kw := hφ k hk_mem (g w) hgw_mem hkgw_mem
    have hdf := abs_lt.mp (hdist (g (φ k • w)) hgφw_mem (k • g w) hkgw_mem)
    have hφ_d : dist (φ k • f (g w)) (φ k • w) < ε := by simpa only [dist_smul] using hgw_dist
    have htri := dist_triangle4 (f (g (φ k • w))) (φ k • w) (φ k • f (g w)) (f (k • g w))
    rw [dist_comm (φ k • w) (φ k • f (g w)), dist_comm (φ k • f (g w)) (f (k • g w))] at htri
    linarith

/-- **Approximate inversion (`4 * ε` for `ε ≤ 1 / 3`)**: any `ε`-equivariant pointed
Gromov–Hausdorff approximation with `ε ≤ 1 / 3` admits a `4 * ε`-equivariant pointed approximation
in the reverse direction. -/
theorem IsEquivPointedGHApprox.exists_approx_symm_four {ε : ℝ}
    {Γ : Subgroup (X ≃ᵢ X)} {x : X} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y}
    {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ}
    (h : IsEquivPointedGHApprox ε Γ x Λ y f φ ψ) (hε_le : ε ≤ 1 / 3) :
    ∃ g φ' ψ', IsEquivPointedGHApprox (4 * ε) Λ y Γ x g φ' ψ' := by
  have hε_pos : 0 < ε := h.1
  refine IsEquivPointedGHApproxAt.exists_approx_symm h (by positivity) ?_ le_rfl
  have hsq : ε ^ 2 ≤ 1 / 9 := by nlinarith
  have hmul : (2 * (1 / (4 * ε)) + 4 * ε) * (4 * ε) ≤ (1 / ε) * (4 * ε) := by
    have h1 : (2 * (1 / (4 * ε)) + 4 * ε) * (4 * ε) = 2 + 16 * ε ^ 2 := by
      field_simp
      ring
    have h2 : (1 / ε) * (4 * ε) = 4 := by field_simp
    rw [h1, h2]
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- **Unconditional approximate inversion (`5 * ε`)**: for all `ε > 0`, any `ε`-equivariant pointed
Gromov–Hausdorff approximation from `(Γ, X, x)` to `(Λ, Y, y)` yields a `5 * ε`-equivariant pointed
Gromov–Hausdorff approximation from `(Λ, Y, y)` to `(Γ, X, x)`. -/
theorem IsEquivPointedGHApprox.exists_approx_symm {ε : ℝ}
    {Γ : Subgroup (X ≃ᵢ X)} {x : X} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y}
    {f : X → Y} {φ : Γ → Λ} {ψ : Λ → Γ}
    (h : IsEquivPointedGHApprox ε Γ x Λ y f φ ψ) :
    ∃ g φ' ψ', IsEquivPointedGHApprox (5 * ε) Λ y Γ x g φ' ψ' := by
  have hε_pos : 0 < ε := h.1
  by_cases hle : ε ≤ 1 / 3
  · refine IsEquivPointedGHApproxAt.exists_approx_symm h (by positivity) ?_ (by linarith)
    have hsq : ε ^ 2 ≤ 1 / 9 := by nlinarith
    have hmul : (2 * (1 / (5 * ε)) + 4 * ε) * (5 * ε) ≤ (1 / ε) * (5 * ε) := by
      have h1 : (2 * (1 / (5 * ε)) + 4 * ε) * (5 * ε) = 2 + 20 * ε ^ 2 := by
        field_simp
        ring
      have h2 : (1 / ε) * (5 * ε) = 5 := by field_simp
      rw [h1, h2]
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  · push Not at hle
    have hsq : 2 < (5 * ε) ^ 2 := by nlinarith
    exact ⟨_, _, _, isEquivPointedGHApprox_const_of_gt_sqrt_two (by positivity) hsq Λ y Γ x⟩

theorem bddBelow_isMutuallyEquivPointedGHApprox (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    BddBelow {ε : ℝ | IsMutuallyEquivPointedGHApprox ε Γ x Λ y} :=
  ⟨0, fun _ h ↦ let ⟨_, _, _, hf⟩ := h.1; hf.1.le⟩

theorem nonempty_isMutuallyEquivPointedGHApprox (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    {ε : ℝ | IsMutuallyEquivPointedGHApprox ε Γ x Λ y}.Nonempty :=
  ⟨2, isMutuallyEquivPointedGHApprox_two Γ x Λ y⟩

theorem equivPointedGHDist_nonneg (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    0 ≤ equivPointedGHDist Γ x Λ y :=
  le_csInf (nonempty_isMutuallyEquivPointedGHApprox Γ x Λ y)
    fun _ h ↦ let ⟨_, _, _, hf⟩ := h.1; hf.1.le

theorem equivPointedGHDist_le_two (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    equivPointedGHDist Γ x Λ y ≤ 2 :=
  csInf_le (bddBelow_isMutuallyEquivPointedGHApprox Γ x Λ y)
    (isMutuallyEquivPointedGHApprox_two Γ x Λ y)

theorem equivPointedGHDist_le_of_isMutuallyEquivPointedGHApprox {ε : ℝ}
    {Γ : Subgroup (X ≃ᵢ X)} {x : X} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y}
    (h : IsMutuallyEquivPointedGHApprox ε Γ x Λ y) :
    equivPointedGHDist Γ x Λ y ≤ ε :=
  csInf_le (bddBelow_isMutuallyEquivPointedGHApprox Γ x Λ y) h

@[simp, grind =]
theorem equivPointedGHDist_self (Γ : Subgroup (X ≃ᵢ X)) (x : X) :
    equivPointedGHDist Γ x Γ x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (equivPointedGHDist_nonneg Γ x Γ x)
  rw [zero_add]
  exact equivPointedGHDist_le_of_isMutuallyEquivPointedGHApprox
    ⟨⟨_, _, _, isEquivPointedGHApprox_id hε Γ x⟩, ⟨_, _, _, isEquivPointedGHApprox_id hε Γ x⟩⟩

theorem equivPointedGHDist_comm (Γ : Subgroup (X ≃ᵢ X)) (x : X)
    (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    equivPointedGHDist Γ x Λ y = equivPointedGHDist Λ y Γ x := by
  simp_rw [equivPointedGHDist_def]
  congr 1
  ext ε
  exact ⟨IsMutuallyEquivPointedGHApprox.symm, IsMutuallyEquivPointedGHApprox.symm⟩

/-- **3-Quasi-triangle inequality** for `GromovHausdorff.equivPointedGHDist`. -/
theorem equivPointedGHDist_le_three_mul_add (Γ₁ : Subgroup (X ≃ᵢ X)) (x₁ : X)
    (Γ₂ : Subgroup (Y ≃ᵢ Y)) (x₂ : Y) (Γ₃ : Subgroup (Z ≃ᵢ Z)) (x₃ : Z) :
    equivPointedGHDist Γ₁ x₁ Γ₃ x₃ ≤
      3 * (equivPointedGHDist Γ₁ x₁ Γ₂ x₂ + equivPointedGHDist Γ₂ x₂ Γ₃ x₃) := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hδ6 : 0 < δ / 6 := by positivity
  obtain ⟨ε₁, hε₁_mem, hε₁_lt⟩ := (csInf_lt_iff
    (bddBelow_isMutuallyEquivPointedGHApprox Γ₁ x₁ Γ₂ x₂)
    (nonempty_isMutuallyEquivPointedGHApprox Γ₁ x₁ Γ₂ x₂)).mp
    (lt_add_of_pos_right (equivPointedGHDist Γ₁ x₁ Γ₂ x₂) hδ6)
  obtain ⟨ε₂, hε₂_mem, hε₂_lt⟩ := (csInf_lt_iff
    (bddBelow_isMutuallyEquivPointedGHApprox Γ₂ x₂ Γ₃ x₃)
    (nonempty_isMutuallyEquivPointedGHApprox Γ₂ x₂ Γ₃ x₃)).mp
    (lt_add_of_pos_right (equivPointedGHDist Γ₂ x₂ Γ₃ x₃) hδ6)
  obtain ⟨⟨f₁, φ₁, ψ₁, hf₁⟩, ⟨g₁, φ₁', ψ₁', hg₁⟩⟩ := hε₁_mem
  obtain ⟨⟨f₂, φ₂, ψ₂, hf₂⟩, ⟨g₂, φ₂', ψ₂', hg₂⟩⟩ := hε₂_mem
  have hmut : IsMutuallyEquivPointedGHApprox (3 * (ε₁ + ε₂)) Γ₁ x₁ Γ₃ x₃ :=
    ⟨hf₁.comp hf₂, by rw [add_comm]; exact hg₂.comp hg₁⟩
  calc equivPointedGHDist Γ₁ x₁ Γ₃ x₃
      ≤ 3 * (ε₁ + ε₂) := equivPointedGHDist_le_of_isMutuallyEquivPointedGHApprox hmut
    _ ≤ 3 * (equivPointedGHDist Γ₁ x₁ Γ₂ x₂ + equivPointedGHDist Γ₂ x₂ Γ₃ x₃) + δ := by linarith

/-- Equivalence between `TendstoEquivPointedGH` and `Tendsto equivPointedGHDist atTop (𝓝 0)`. -/
theorem tendstoEquivPointedGH_iff_tendsto_equivPointedGHDist {ι : Type*} [Preorder ι]
    {X : ι → Type*} [∀ j, PseudoMetricSpace (X j)] (Γ : ∀ j, Subgroup (X j ≃ᵢ X j))
    (x : ∀ j, X j) (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    TendstoEquivPointedGH Γ x Λ y ↔
      Tendsto (fun j ↦ equivPointedGHDist (Γ j) (x j) Λ y) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h δ hδ
    have h10 : 0 < δ / 10 := by positivity
    filter_upwards [h (δ / 10) h10] with j ⟨f, φ, ψ, hj⟩
    obtain ⟨g, φ', ψ', hsymm⟩ := hj.exists_approx_symm
    obtain ⟨f', φ₂, ψ₂, hfwd⟩ := hj.mono (ε' := 5 * (δ / 10)) (by linarith)
    have hle := equivPointedGHDist_le_of_isMutuallyEquivPointedGHApprox
      ⟨⟨f', φ₂, ψ₂, hfwd⟩, ⟨g, φ', ψ', hsymm⟩⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (equivPointedGHDist_nonneg _ _ _ _)]
    linarith
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (equivPointedGHDist_nonneg _ _ _ _)] at hj
    obtain ⟨η, hη_mem, hη_lt⟩ := (csInf_lt_iff
      (bddBelow_isMutuallyEquivPointedGHApprox (Γ j) (x j) Λ y)
      (nonempty_isMutuallyEquivPointedGHApprox (Γ j) (x j) Λ y)).mp hj
    obtain ⟨f, φ, ψ, hf⟩ := hη_mem.1
    exact hf.mono (by linarith)

/-- Equivalence between `TendstoEquivPointedGH` and two-scale `(R, ε)`-convergence for all
`R, ε > 0`. -/
theorem tendstoEquivPointedGH_iff_forall_twoScale {ι : Type*} [Preorder ι]
    {X : ι → Type*} [∀ j, PseudoMetricSpace (X j)] (Γ : ∀ j, Subgroup (X j ≃ᵢ X j))
    (x : ∀ j, X j) (Λ : Subgroup (Y ≃ᵢ Y)) (y : Y) :
    TendstoEquivPointedGH Γ x Λ y ↔
      ∀ R > 0, ∀ ε > 0, ∀ᶠ j in atTop,
        ∃ f φ ψ, IsEquivPointedGHApproxAt R ε (Γ j) (x j) Λ y f φ ψ := by
  constructor
  · intro h R hR ε hε
    set δ : ℝ := min (ε / 2) (1 / (R + ε / 2))
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    filter_upwards [h δ hδ_pos] with j ⟨f, φ, ψ, hj⟩
    have hδ_half : δ ≤ ε / 2 := min_le_left _ _
    have hδ_le : 2 * δ ≤ ε := by linarith
    have hR_add : R + δ ≤ 1 / δ := by
      have h1 : δ ≤ 1 / (R + ε / 2) := min_le_right _ _
      have h2 : R + ε / 2 ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).mp h1)
      linarith
    obtain ⟨ψ', hψ'⟩ := IsEquivPointedGHApproxAt.mono hj hR.le hR_add hδ_le
    exact ⟨f, φ, ψ', hψ'⟩
  · intro h ε hε
    exact h (1 / ε) (one_div_pos.mpr hε) ε hε

/-- Every equivariant pointed Gromov–Hausdorff limit of a sequence indexed by `ℕ` is in particular
a pointed Gromov–Hausdorff limit of the underlying pointed spaces. -/
theorem TendstoEquivPointedGH.tendstoPointedGH
    {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] {Γ : ∀ j, Subgroup (X j ≃ᵢ X j)}
    {x : ∀ j, X j} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} (h : TendstoEquivPointedGH Γ x Λ y) :
    TendstoPointedGH X x y := by
  rw [tendstoPointedGH_iff]
  intro R hR ε hε
  filter_upwards [(tendstoEquivPointedGH_iff_forall_twoScale Γ x Λ y).mp h R hR ε hε] with
    j ⟨f, _, _, hj⟩
  exact ⟨f, hj.2.1⟩

/-- For trivial subgroups `⊥`, `TendstoEquivPointedGH` for `ℕ`-indexed sequences is equivalent to
`TendstoPointedGH`. -/
theorem tendstoEquivPointedGH_bot_iff
    {X : ℕ → Type*} [∀ j, PseudoMetricSpace (X j)] (x : ∀ j, X j) (y : Y) :
    TendstoEquivPointedGH (fun j ↦ (⊥ : Subgroup (X j ≃ᵢ X j))) x (⊥ : Subgroup (Y ≃ᵢ Y)) y ↔
      TendstoPointedGH X x y := by
  refine ⟨TendstoEquivPointedGH.tendstoPointedGH, fun h ε hε ↦ ?_⟩
  filter_upwards [tendstoPointedGH_iff.mp h (1 / ε) (one_div_pos.mpr hε) ε hε] with j ⟨f, hf⟩
  exact ⟨f, fun _ ↦ 1, fun _ ↦ 1, isEquivPointedGHApprox_bot_iff.mpr ⟨hε, hf⟩⟩

/-- Functoriality of `TendstoEquivPointedGH` along any filter-refining map `k` (in particular, any
strictly increasing subsequence `StrictMono k`). -/
theorem TendstoEquivPointedGH.comp_tendsto {ι κ : Type*} [Preorder ι] [Preorder κ]
    {X : ι → Type*} [∀ j, PseudoMetricSpace (X j)] {Γ : ∀ j, Subgroup (X j ≃ᵢ X j)}
    {x : ∀ j, X j} {Λ : Subgroup (Y ≃ᵢ Y)} {y : Y} (h : TendstoEquivPointedGH Γ x Λ y)
    {k : κ → ι} (hk : Tendsto k atTop atTop) :
    TendstoEquivPointedGH (fun n ↦ Γ (k n)) (fun n ↦ x (k n)) Λ y :=
  fun ε hε ↦ hk.eventually (h ε hε)

end CompositionAndMetric

end GromovHausdorff
