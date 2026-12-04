module

public import PaperLib.Dynamics.Flow.ClosedBall
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.Circle.AddCircle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Circle and Planar Closed-Disk Orbit Dichotomies and Sharpness Witnesses

Building on `PaperLib.Dynamics.Flow.ClosedBall`, this module establishes the complete orbit
dichotomies for continuous $\mathbb{R}$-flows on `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$),
planar Euclidean circles, and planar closed disks, together with planar rotation and hyperbolic
Poincaré-disk Möbius drift flows witnessing both branches and sharpness of the boundary hypothesis:

1. **Orbit dichotomies on `UnitAddCircle` and planar Euclidean circles**:
   on `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$) and on any planar Euclidean circle
   `Metric.sphere x₀ r` ($x_0 \in \mathbb{R}^2$, $r > 0$), either $\mathrm{Fix}(\varphi) =
   \emptyset$ and every point has a positive period $T > 0$ with orbit equal to the whole circle,
   or $\mathrm{Fix}(\varphi) \neq \emptyset$ and every non-stationary point has injective orbit
   map, open orbit, frontier contained in $\mathrm{Fix}(\varphi)$, and no positive period
   (`Flow.unitAddCircle_orbit_dichotomy`, `Flow.euclideanSphereTwo_orbit_dichotomy`).
2. **Planar closed-disk dichotomies and interior stationary points**:
   for $x_0 \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ and $r > 0$, both for
   intrinsic flows on `Metric.closedBall x₀ r` and for ambient flows on
   `EuclideanSpace ℝ (Fin 2)` leaving `Metric.closedBall x₀ r` invariant, the boundary sphere
   satisfies the periodic-vs-stationary dichotomy, and when $S(x_0, r) \cap \mathrm{Fix}(\varphi)
   = \emptyset$ (in particular, whenever some non-stationary boundary point has a positive period
   $T > 0$), there exists an interior stationary point $x_\star \in B(x_0, r) \cap
   \mathrm{Fix}(\varphi)$ (`Flow.planarClosedBall_dichotomy`,
   `Flow.exists_mem_ball_isStationaryPt_planarClosedBall`,
   `Flow.exists_mem_ball_isStationaryPt_planarClosedBall_of_pos_period`,
   `Flow.ambientPlanarClosedBall_dichotomy`,
   `Flow.exists_mem_ball_isStationaryPt_of_isInvariant_planarClosedBall`,
   `Flow.exists_mem_ball_isStationaryPt_of_isInvariant_planarClosedBall_of_pos_period`).
3. **Planar rotation and hyperbolic Poincaré-disk Möbius drift witnesses**:
   * Complex and Euclidean rotation flows (`Flow.complexRotFlow`, `Flow.euclideanRotFlow`)
     preserve $\overline{B}(0, 1)$, have unique stationary point $0 \in B(0, 1)$, and have period
     $2\pi$ on every boundary point $u \in S(0, 1)$.
   * The hyperbolic Poincaré-disk Möbius drift flow
     $M_t(z) = \frac{(\cosh t) z + \sinh t}{(\sinh t) z + \cosh t}$ on $\overline{B}(0, 1)$
     (`Flow.poincareDiskMobiusFlow`, and transported to `EuclideanSpace ℝ (Fin 2)` as
     `Flow.euclideanPoincareDiskMobiusFlow`) has stationary set $\{\pm 1\} \subseteq S(0, 1)$ and
     no interior stationary points in $B(0, 1)$, demonstrating sharpness of the boundary hypothesis
     in the planar closed-disk theorem.

## Main declarations

* `Flow.unitAddCircle_orbit_dichotomy`, `EuclideanSpace.sphereHomeomorphUnitAddCircle`,
  `Flow.euclideanSphereTwo_orbit_dichotomy`: circle orbit dichotomies on `UnitAddCircle` and planar
  Euclidean circles.
* `Flow.planarClosedBall_dichotomy`, `Flow.exists_mem_ball_isStationaryPt_planarClosedBall`,
  `Flow.exists_mem_ball_isStationaryPt_planarClosedBall_of_pos_period`,
  `Flow.ambientPlanarClosedBall_dichotomy`,
  `Flow.exists_mem_ball_isStationaryPt_of_isInvariant_planarClosedBall`,
  `Flow.exists_mem_ball_isStationaryPt_of_isInvariant_planarClosedBall_of_pos_period`:
  intrinsic and ambient planar closed-disk dichotomies and interior stationary-point theorems.
* `Flow.complexRotFlow`, `Flow.euclideanRotFlow`, `Flow.poincareDiskMobiusFlow`,
  `Flow.complexClosedBallHomeomorphEuclidean`, `Flow.complexClosedBallHomeomorphEuclidean_def`,
  `Flow.euclideanPoincareDiskMobiusFlow`:
  planar rotation and Poincaré-disk Möbius drift witnesses.
-/

public section

open Filter Function Metric Set Topology

/-! ### Orbit dichotomies on `UnitAddCircle` and planar Euclidean circles -/

namespace EuclideanSpace

/-- Affine-radial homeomorphism identifying any planar Euclidean circle `Metric.sphere x₀ r`
($x_0 \in \mathbb{R}^2$, $r > 0$) with `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$). -/
@[expose] noncomputable def sphereHomeomorphUnitAddCircle (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) : sphere x₀ r ≃ₜ UnitAddCircle :=
  let scale : sphere x₀ r ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    { toFun := fun u ↦ ⟨r⁻¹ • (u.1 - x₀), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          ← dist_eq_norm, u.2, inv_mul_cancel₀ hr.ne']⟩
      invFun := fun v ↦ ⟨x₀ + r • v.1, by
        rw [mem_sphere, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le,
          mem_sphere_zero_iff_norm.mp v.2, mul_one]⟩
      left_inv := fun u ↦ Subtype.ext <| by simp [smul_inv_smul₀ hr.ne']
      right_inv := fun v ↦ Subtype.ext <| by simp [inv_smul_smul₀ hr.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  scale.trans (TauCeti.EuclideanSpace.sphereHomeomorphCircle.trans
    (AddCircle.homeomorphCircle one_ne_zero).symm)

/-- Definitional equality for `EuclideanSpace.sphereHomeomorphUnitAddCircle`. -/
lemma sphereHomeomorphUnitAddCircle_def (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (u : sphere x₀ r) :
    sphereHomeomorphUnitAddCircle x₀ hr u =
      (AddCircle.homeomorphCircle one_ne_zero).symm
        (TauCeti.EuclideanSpace.sphereHomeomorphCircle
          ⟨r⁻¹ • (u.1 - x₀), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
              ← dist_eq_norm, u.2, inv_mul_cancel₀ hr.ne']⟩) := rfl

end EuclideanSpace

namespace Flow

section CircleDichotomy

private noncomputable def iooHomeomorphReal {a b : ℝ} (hab : a < b) : Ioo a b ≃ₜ ℝ :=
  let hr : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  let e : Ioo a b ≃ₜ Ioo (-1 : ℝ) 1 :=
    { toFun := fun x ↦ ⟨(x.1 - (a + b) / 2) / ((b - a) / 2), by
        rw [mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
        exact ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
      invFun := fun y ↦ ⟨(a + b) / 2 + (b - a) / 2 * y.1, by
        exact ⟨by nlinarith [y.2.1, hab], by nlinarith [y.2.2, hab]⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by field_simp [hr.ne']; ring
      right_inv := fun y ↦ Subtype.ext <| by field_simp [hr.ne']; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  e.trans (orderIsoIooNegOneOne ℝ).toHomeomorph.symm

private lemma punctured_orbit_dichotomy {X : Type*} [TopologicalSpace X] [T2Space X]
    {ϕ : Flow ℝ X} {p₀ : X} (hp₀ : ϕ.IsStationaryPt p₀) (e : ({p₀}ᶜ : Set X) ≃ₜ ℝ)
    {p : X} (hp : ¬ ϕ.IsStationaryPt p) :
    Injective (fun t : ℝ ↦ ϕ t p) ∧ IsOpen (ϕ.orbit p) ∧
      frontier (ϕ.orbit p) ⊆ ϕ.stationarySet ∧ ¬ ∃ T > 0, ϕ T p = p := by
  let S : Set X := {p₀}ᶜ
  have hS_inv : IsInvariant ϕ S := by
    intro t z hz hzp₀
    apply hz
    apply (ϕ.toHomeomorph t).injective
    change ϕ t z = ϕ t p₀
    rw [hzp₀, hp₀ t]
  have hpS : p ∈ S := fun h ↦ hp (mem_singleton_iff.mp h ▸ hp₀)
  let p' : S := ⟨p, hpS⟩
  let ψ : Flow ℝ ℝ := e.conjFlow (ϕ.restrict hS_inv)
  have hnot_stat_p' : ¬ (ϕ.restrict hS_inv).IsStationaryPt p' :=
    fun h ↦ hp ((ϕ.isStationaryPt_restrict_iff hS_inv p').mp h)
  have hnot_stat_ep : ¬ ψ.IsStationaryPt (e p') := fun h ↦
    hnot_stat_p'
      (((isFlowEquivalence_conjFlow e (ϕ.restrict hS_inv)).isStationaryPt_iff p').mpr h)
  obtain ⟨hinj_ψ, hopen_ψ, hfront_ψ, hnoper_ψ⟩ :=
    ψ.injective_and_isOpen_orbit_and_frontier_subset_of_not_isStationaryPt hnot_stat_ep
  have hval_orb : ∀ t : ℝ, e ⟨ϕ t p, hS_inv t hpS⟩ = ψ t (e p') := fun t ↦ by
    change e ((ϕ.restrict hS_inv) t p') = (e.conjFlow (ϕ.restrict hS_inv)) t (e p')
    rw [Homeomorph.conjFlow_apply, e.symm_apply_apply]
  have hinj : Injective (fun t : ℝ ↦ ϕ t p) := fun t₁ t₂ h ↦ by
    apply hinj_ψ
    change ψ t₁ (e p') = ψ t₂ (e p')
    rw [← hval_orb, ← hval_orb]
    exact congrArg e (Subtype.ext h)
  have hnoper : ¬ ∃ T > 0, ϕ T p = p := by
    rintro ⟨T, hTpos, hTp⟩
    refine hnoper_ψ ⟨T, hTpos, ?_⟩
    rw [← hval_orb T]
    exact congrArg e (Subtype.ext hTp)
  have horb_eq : ϕ.orbit p = Subtype.val '' (e.symm '' ψ.orbit (e p')) := by
    ext z
    simp only [mem_orbit_iff, mem_image, Subtype.exists]
    refine ⟨fun ⟨t, htz⟩ ↦ ⟨z, htz ▸ hS_inv t hpS, ⟨ψ t (e p'), ⟨t, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [← hval_orb t, e.symm_apply_apply]
      exact Subtype.ext htz
    · rintro ⟨w, hwS, ⟨_, ⟨t, rfl⟩, hew⟩, rfl⟩
      refine ⟨t, ?_⟩
      have hsub : (⟨w, hwS⟩ : S) = ⟨ϕ t p, hS_inv t hpS⟩ := by
        rw [← hew, ← hval_orb t, e.symm_apply_apply]
      exact congrArg Subtype.val hsub.symm
  have hS_open : IsOpen S := isOpen_compl_singleton
  have hopen : IsOpen (ϕ.orbit p) := by
    rw [horb_eq]
    exact hS_open.isOpenMap_subtype_val _ (e.symm.isOpenMap _ hopen_ψ)
  have hfront : frontier (ϕ.orbit p) ⊆ ϕ.stationarySet := by
    intro y hy
    rw [frontier, hopen.interior_eq] at hy
    by_cases hyp₀ : y = p₀
    · exact hyp₀ ▸ ϕ.mem_stationarySet_iff.mpr hp₀
    · have hyS : y ∈ S := hyp₀
      let y' : S := ⟨y, hyS⟩
      have hey_cl : e y' ∈ closure (ψ.orbit (e p')) := by
        rw [_root_.mem_closure_iff]
        intro V hV heyV
        have hU : IsOpen (Subtype.val '' (e ⁻¹' V)) :=
          hS_open.isOpenMap_subtype_val _ (hV.preimage e.continuous)
        have hyU : y ∈ Subtype.val '' (e ⁻¹' V) := ⟨y', heyV, rfl⟩
        obtain ⟨_, ⟨z', hz'V, rfl⟩, hz_orb⟩ := (_root_.mem_closure_iff.mp hy.1) _ hU hyU
        obtain ⟨t, htz⟩ := (mem_orbit_iff ϕ).mp hz_orb
        have hz_eq : z' = ⟨ϕ t p, hS_inv t hpS⟩ := Subtype.ext htz.symm
        have hmemV : ψ t (e p') ∈ V := by
          rw [← hval_orb t, ← hz_eq]
          exact hz'V
        exact ⟨ψ t (e p'), hmemV, ψ.mem_orbit (e p') t⟩
      have hey_not : e y' ∉ ψ.orbit (e p') := by
        rintro ⟨t, ht⟩
        apply hy.2
        refine ⟨t, ?_⟩
        have h1 : e ⟨ϕ t p, hS_inv t hpS⟩ = e y' := (hval_orb t).trans ht
        exact congrArg Subtype.val (e.injective h1)
      have hey_front : e y' ∈ frontier (ψ.orbit (e p')) := by
        rw [frontier, hopen_ψ.interior_eq]
        exact ⟨hey_cl, hey_not⟩
      have hstat_ey : ψ.IsStationaryPt (e y') := ψ.mem_stationarySet_iff.mp (hfront_ψ hey_front)
      have hstat_y' : (ϕ.restrict hS_inv).IsStationaryPt y' :=
        ((isFlowEquivalence_conjFlow e (ϕ.restrict hS_inv)).isStationaryPt_iff y').mpr hstat_ey
      exact ϕ.mem_stationarySet_iff.mpr ((ϕ.isStationaryPt_restrict_iff hS_inv y').mp hstat_y')
  exact ⟨hinj, hopen, hfront, hnoper⟩

private lemma unitAddCircle_orbit_periodic_of_stationarySet_eq_empty
    {ϕ : Flow ℝ UnitAddCircle} (hempty : ϕ.stationarySet = ∅) (p : UnitAddCircle) :
    (∃ T > 0, ϕ T p = p) ∧ ϕ.orbit p = Set.univ := by
  have hcl_univ : closure (ϕ.orbit p) = Set.univ := by
    by_contra hne_univ
    obtain ⟨q, -, hq_not⟩ := not_subset.mp fun h ↦ hne_univ (Subset.antisymm (subset_univ _) h)
    obtain ⟨a, _, rfl⟩ := AddCircle.eq_coe_Ico q
    let K : Set UnitAddCircle := closure (ϕ.orbit p)
    have hK_inv : IsInvariant ϕ K := (ϕ.isInvariant_orbit p).closure
    have hK_cpt : IsCompact K := isClosed_closure.isCompact
    have instCompactK : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
    have hK_conn : IsPreconnected K := by
      have horb_conn : IsPreconnected (ϕ.orbit p) := by
        rw [ϕ.orbit_eq_range p]
        exact isPreconnected_range (ϕ.continuous continuous_id continuous_const)
      exact horb_conn.closure
    let j : K → {z : UnitAddCircle // z ≠ (a : UnitAddCircle)} :=
      fun u ↦ ⟨u.1, fun hu ↦ hq_not (hu ▸ u.2)⟩
    have hj_emb : IsEmbedding j :=
      IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
        IsEmbedding.subtypeVal
    let e := UnitAddCircle.puncturedHomeomorphIoo a
    let g : K → ℝ := fun u ↦ (e (j u)).1
    have hg_emb : IsEmbedding g :=
      IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hj_emb)
    have hrange_cpt : IsCompact (range g) := isCompact_range hg_emb.continuous
    have instCompactRange : CompactSpace (range g) := isCompact_iff_compactSpace.mp hrange_cpt
    have hrange_conn : IsPreconnected (range g) := by
      rw [← image_univ]
      have instPreconnK : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK_conn
      exact isPreconnected_univ.image g hg_emb.continuous.continuousOn
    have hrange_ne : (range g).Nonempty :=
      ⟨g ⟨p, subset_closure (by simpa using ϕ.mem_orbit p 0)⟩, mem_range_self _⟩
    let eh : K ≃ₜ range g := hg_emb.toHomeomorph
    let ψ : Flow ℝ (range g) := eh.conjFlow (ϕ.restrict hK_inv)
    obtain ⟨y, -, hy_stat⟩ := ψ.exists_mem_isStationaryPt_of_isCompact (K := univ) isCompact_univ
      fun n ↦ by
        let fn : C(range g, range g) := ⟨ψ ((2 : ℝ)⁻¹ ^ n), ψ.continuous_toFun _⟩
        obtain ⟨y, hy⟩ :=
          TauCeti.schauderFixedPoint_compactConvex hrange_cpt hrange_conn.convex hrange_ne fn
        exact ⟨y, mem_univ y, hy⟩
    have hy_stat' : (eh.conjFlow (ϕ.restrict hK_inv)).IsStationaryPt (eh (eh.symm y)) := by
      rw [eh.apply_symm_apply]
      exact hy_stat
    have hstat_K : (ϕ.restrict hK_inv).IsStationaryPt (eh.symm y) :=
      ((isFlowEquivalence_conjFlow eh (ϕ.restrict hK_inv)).isStationaryPt_iff (eh.symm y)).mpr
        hy_stat'
    have hstat_p : ϕ.IsStationaryPt (eh.symm y).1 :=
      (ϕ.isStationaryPt_restrict_iff hK_inv (eh.symm y)).mp hstat_K
    have hmem : (eh.symm y).1 ∈ (∅ : Set UnitAddCircle) :=
      hempty ▸ ϕ.mem_stationarySet_iff.mpr hstat_p
    exact hmem.elim
  have hnot_inj : ¬ Injective (fun t : ℝ ↦ ϕ t p) := by
    intro hinj
    obtain ⟨y₀, _, hy₀⟩ := AddCircle.eq_coe_Ico (ϕ 0 p)
    have hcont_orb : Continuous (fun t : ℝ ↦ ϕ t p) :=
      ϕ.continuous continuous_id continuous_const
    let G := UnitAddCircle.continuousLift hcont_orb y₀ hy₀
    have hGc : Continuous G := UnitAddCircle.continuous_continuousLift hcont_orb y₀ hy₀
    have hG0 : G 0 = y₀ := UnitAddCircle.continuousLift_zero hcont_orb y₀ hy₀
    have hGlift : ∀ t : ℝ, (G t : UnitAddCircle) = ϕ t p :=
      UnitAddCircle.coe_continuousLift hcont_orb y₀ hy₀
    have hG_inj : Injective G := fun t₁ t₂ h ↦ hinj <| by
      change ϕ t₁ p = ϕ t₂ p
      rw [← hGlift t₁, ← hGlift t₂, h]
    have hG_ne_add : ∀ t : ℝ, G t ≠ y₀ + 1 := by
      intro t ht
      have h0t : ϕ t p = ϕ 0 p := by
        rw [← hGlift t, ht, AddCircle.coe_add_period, hy₀]
      have ht0 : t = 0 := hinj h0t
      linarith [ht0 ▸ ht]
    have hG_ne_sub : ∀ t : ℝ, G t ≠ y₀ - 1 := by
      intro t ht
      have h0t : ϕ t p = ϕ 0 p := by
        have hsub : (y₀ - 1 : ℝ) = y₀ + (-1 : ℤ) • (1 : ℝ) := by
          rw [neg_smul, one_smul, sub_eq_add_neg]
        rw [← hGlift t, ht, hsub, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period,
          smul_zero, add_zero, hy₀]
      have ht0 : t = 0 := hinj h0t
      linarith [ht0 ▸ ht]
    have hG_bounds : ∀ t : ℝ, y₀ - 1 < G t ∧ G t < y₀ + 1 := by
      intro t
      have hconn_G : IsPreconnected (range G) := isPreconnected_range hGc
      have h0_mem : y₀ ∈ range G := ⟨0, hG0⟩
      constructor
      · by_contra hle
        push Not at hle
        have hmem : y₀ - 1 ∈ range G :=
          hconn_G.convex.ordConnected.out ⟨t, rfl⟩ h0_mem ⟨hle, by linarith⟩
        obtain ⟨s, hs⟩ := hmem
        exact hG_ne_sub s hs
      · by_contra hge
        push Not at hge
        have hmem : y₀ + 1 ∈ range G :=
          hconn_G.convex.ordConnected.out h0_mem ⟨t, rfl⟩ ⟨by linarith, hge⟩
        obtain ⟨s, hs⟩ := hmem
        exact hG_ne_add s hs
    have hlim : ∃ L : ℝ, Tendsto G atTop (𝓝 L) := by
      rcases hGc.strictMono_of_inj hG_inj with hmono | hanti
      · exact ⟨_, tendsto_atTop_ciSup hmono.monotone
          ⟨y₀ + 1, by rintro _ ⟨t, rfl⟩; exact (hG_bounds t).2.le⟩⟩
      · exact ⟨_, tendsto_atTop_ciInf hanti.antitone
          ⟨y₀ - 1, by rintro _ ⟨t, rfl⟩; exact (hG_bounds t).1.le⟩⟩
    obtain ⟨L, hL⟩ := hlim
    have hlim_circle : Tendsto (fun t : ℝ ↦ ϕ t p) atTop (𝓝 (L : UnitAddCircle)) := by
      have hcomp : (fun t : ℝ ↦ ϕ t p) = (fun x : ℝ ↦ (x : UnitAddCircle)) ∘ G := by
        ext t; exact (hGlift t).symm
      rw [hcomp]
      exact ((AddCircle.continuous_mk' (1 : ℝ)).tendsto L).comp hL
    have hstat_L : ϕ.IsStationaryPt (L : UnitAddCircle) :=
      ϕ.isStationaryPt_of_tendsto_atTop hlim_circle
    have hmem : (L : UnitAddCircle) ∈ (∅ : Set UnitAddCircle) :=
      hempty ▸ ϕ.mem_stationarySet_iff.mpr hstat_L
    exact hmem.elim
  obtain ⟨T, hTpos, hTp⟩ := exists_pos_period_of_not_injective hnot_inj
  have horb_cl : IsClosed (ϕ.orbit p) := ϕ.isClosed_orbit_of_pos_period hTpos hTp
  have horb_univ : ϕ.orbit p = Set.univ := by rwa [← horb_cl.closure_eq]
  exact ⟨⟨T, hTpos, hTp⟩, horb_univ⟩

/-- **Orbit Dichotomy on `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$)**: for every continuous
$\mathbb{R}$-flow $\varphi$ on `UnitAddCircle`, either $\mathrm{Fix}(\varphi) = \emptyset$ and
every point $p$ has a positive period $T > 0$ with $\mathcal{O}_\varphi(p) = \mathbb{R}/\mathbb{Z}$,
or $\mathrm{Fix}(\varphi) \neq \emptyset$ and every non-stationary point $p \notin
\mathrm{Fix}(\varphi)$ has injective orbit map $t \mapsto \varphi_t(p)$, open orbit
$\mathcal{O}_\varphi(p)$, frontier contained in $\mathrm{Fix}(\varphi)$, and no positive period. -/
theorem unitAddCircle_orbit_dichotomy (ϕ : Flow ℝ UnitAddCircle) :
    (ϕ.stationarySet = ∅ ∧ ∀ p : UnitAddCircle, (∃ T > 0, ϕ T p = p) ∧ ϕ.orbit p = Set.univ) ∨
      (ϕ.stationarySet.Nonempty ∧
        ∀ p : UnitAddCircle, ¬ ϕ.IsStationaryPt p →
          Injective (fun t : ℝ ↦ ϕ t p) ∧ IsOpen (ϕ.orbit p) ∧
            frontier (ϕ.orbit p) ⊆ ϕ.stationarySet ∧ ¬ ∃ T > 0, ϕ T p = p) := by
  rcases ϕ.stationarySet.eq_empty_or_nonempty with hempty | ⟨p₀, hp₀⟩
  · exact Or.inl ⟨hempty, unitAddCircle_orbit_periodic_of_stationarySet_eq_empty hempty⟩
  · refine Or.inr ⟨⟨p₀, hp₀⟩, fun p hp ↦ ?_⟩
    obtain ⟨a, _, rfl⟩ := AddCircle.eq_coe_Ico p₀
    let e : ({(a : UnitAddCircle)}ᶜ : Set UnitAddCircle) ≃ₜ ℝ :=
      (UnitAddCircle.puncturedHomeomorphIoo a).trans (iooHomeomorphReal (by linarith))
    exact punctured_orbit_dichotomy (ϕ.mem_stationarySet_iff.mp hp₀) e hp

private lemma circle_homeomorph_orbit_dichotomy {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ UnitAddCircle) (ϕ : Flow ℝ X) :
    (ϕ.stationarySet = ∅ ∧ ∀ p : X, (∃ T > 0, ϕ T p = p) ∧ ϕ.orbit p = Set.univ) ∨
      (ϕ.stationarySet.Nonempty ∧
        ∀ p : X, ¬ ϕ.IsStationaryPt p →
          Injective (fun t : ℝ ↦ ϕ t p) ∧ IsOpen (ϕ.orbit p) ∧
            frontier (ϕ.orbit p) ⊆ ϕ.stationarySet ∧ ¬ ∃ T > 0, ϕ T p = p) := by
  let ψ : Flow ℝ UnitAddCircle := e.conjFlow ϕ
  have hfeq := isFlowEquivalence_conjFlow e ϕ
  have hψ_apply : ∀ (t : ℝ) (p : X), ψ t (e p) = e (ϕ t p) := fun t p ↦ by
    change e.conjFlow ϕ t (e p) = e (ϕ t p)
    rw [Homeomorph.conjFlow_apply, e.symm_apply_apply]
  have horb_img : ∀ p : X, ψ.orbit (e p) = e '' ϕ.orbit p := fun p ↦ by
    ext y
    simp only [mem_orbit_iff, mem_image]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨ϕ t p, ⟨t, rfl⟩, (hψ_apply t p).symm.trans ht⟩, ?_⟩
    rintro ⟨_, ⟨t, rfl⟩, hy⟩
    exact ⟨t, (hψ_apply t p).trans hy⟩
  rcases ψ.unitAddCircle_orbit_dichotomy with ⟨hempty, hper⟩ | ⟨hne, hnonstat⟩
  · refine Or.inl ⟨?_, fun p ↦ ?_⟩
    · apply eq_empty_of_forall_notMem
      intro x hx
      have hmem : e x ∈ ψ.stationarySet := hfeq.image_stationarySet ▸ mem_image_of_mem e hx
      rw [hempty] at hmem
      exact hmem
    · obtain ⟨⟨T, hTpos, hTe⟩, horb_univ⟩ := hper (e p)
      refine ⟨⟨T, hTpos, e.injective ((hψ_apply T p).symm.trans hTe)⟩, ?_⟩
      apply e.injective.image_injective
      rw [← horb_img p, horb_univ, image_univ, e.surjective.range_eq]
  · refine Or.inr ⟨?_, fun p hp ↦ ?_⟩
    · rw [← hfeq.image_stationarySet] at hne
      exact image_nonempty.mp hne
    · have hp_e : ¬ ψ.IsStationaryPt (e p) :=
        fun h ↦ hp ((hfeq.isStationaryPt_iff p).mpr h)
      obtain ⟨hinj_e, hopen_e, hfront_e, hnoper_e⟩ := hnonstat (e p) hp_e
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t₁ t₂ h
        apply hinj_e
        change ψ t₁ (e p) = ψ t₂ (e p)
        rw [hψ_apply, hψ_apply]
        exact congrArg e h
      · have heq_pre : ϕ.orbit p = e ⁻¹' ψ.orbit (e p) := by
          rw [horb_img p, preimage_image_eq _ e.injective]
        rw [heq_pre]
        exact hopen_e.preimage e.continuous
      · intro y hy
        have hey : e y ∈ frontier (ψ.orbit (e p)) := by
          rw [horb_img p, ← e.image_frontier]
          exact mem_image_of_mem e hy
        have hstat_ey : ψ.IsStationaryPt (e y) := ψ.mem_stationarySet_iff.mp (hfront_e hey)
        exact ϕ.mem_stationarySet_iff.mpr ((hfeq.isStationaryPt_iff y).mpr hstat_ey)
      · rintro ⟨T, hTpos, hTp⟩
        exact hnoper_e ⟨T, hTpos, (hψ_apply T p).trans (congrArg e hTp)⟩

/-- **Orbit Dichotomy on Planar Euclidean Circles**: for any $x_0 \in \mathbb{R}^2$, $r > 0$, and
continuous $\mathbb{R}$-flow $\varphi$ on `Metric.sphere x₀ r` in `EuclideanSpace ℝ (Fin 2)`,
either $\mathrm{Fix}(\varphi) = \emptyset$ and every point $p \in S(x_0, r)$ has a positive period
$T > 0$ with $\mathcal{O}_\varphi(p) = S(x_0, r)$, or $\mathrm{Fix}(\varphi) \neq \emptyset$ and
every non-stationary point $p \notin \mathrm{Fix}(\varphi)$ has injective orbit map, open orbit in
$S(x_0, r)$, frontier contained in $\mathrm{Fix}(\varphi)$, and no positive period. -/
theorem euclideanSphereTwo_orbit_dichotomy {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (sphere x₀ r)) :
    (ϕ.stationarySet = ∅ ∧ ∀ p : sphere x₀ r, (∃ T > 0, ϕ T p = p) ∧ ϕ.orbit p = Set.univ) ∨
      (ϕ.stationarySet.Nonempty ∧
        ∀ p : sphere x₀ r, ¬ ϕ.IsStationaryPt p →
          Injective (fun t : ℝ ↦ ϕ t p) ∧ IsOpen (ϕ.orbit p) ∧
            frontier (ϕ.orbit p) ⊆ ϕ.stationarySet ∧ ¬ ∃ T > 0, ϕ T p = p) :=
  circle_homeomorph_orbit_dichotomy (EuclideanSpace.sphereHomeomorphUnitAddCircle x₀ hr) ϕ

end CircleDichotomy

/-! ### Planar closed-disk dichotomies and interior stationary points -/

section PlanarClosedDisk

/-- **Planar Closed-Disk Boundary Dichotomy** (intrinsic flow): for any
$x_0 \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$, $r > 0$, and continuous
$\mathbb{R}$-flow $\varphi$ on `Metric.closedBall x₀ r`, either no boundary point in $S(x_0, r)$ is
stationary and every boundary point $u \in S(x_0, r)$ has a positive period $T > 0$ with
$\mathcal{O}_\varphi(u) = S(x_0, r)$, or $S(x_0, r)$ contains at least one stationary point and no
non-stationary periodic points. -/
theorem planarClosedBall_dichotomy {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) :
    ((∀ u : sphere x₀ r, ¬ ϕ.IsStationaryPt ⟨u.1, sphere_subset_closedBall u.2⟩) ∧
      ∀ u : sphere x₀ r,
        (∃ T > 0, ϕ T ⟨u.1, sphere_subset_closedBall u.2⟩ =
          ⟨u.1, sphere_subset_closedBall u.2⟩) ∧
          Subtype.val '' ϕ.orbit ⟨u.1, sphere_subset_closedBall u.2⟩ = sphere x₀ r) ∨
    ((∃ u : sphere x₀ r, ϕ.IsStationaryPt ⟨u.1, sphere_subset_closedBall u.2⟩) ∧
      ∀ u : sphere x₀ r, ¬ ϕ.IsStationaryPt ⟨u.1, sphere_subset_closedBall u.2⟩ →
        ¬ ∃ T > 0, ϕ T ⟨u.1, sphere_subset_closedBall u.2⟩ =
          ⟨u.1, sphere_subset_closedBall u.2⟩) := by
  let ϕb := boundarySphereFlow hr ϕ
  rcases euclideanSphereTwo_orbit_dichotomy hr ϕb with ⟨hempty, hper⟩ | ⟨⟨u₀, hu₀⟩, hnonstat⟩
  · refine Or.inl ⟨fun u hu ↦ ?_, fun u ↦ ?_⟩
    · have hmem : u ∈ ϕb.stationarySet :=
        ϕb.mem_stationarySet_iff.mpr ((isStationaryPt_boundarySphereFlow_iff hr ϕ u).mpr hu)
      rw [hempty] at hmem
      exact hmem
    · obtain ⟨⟨T, hTpos, hTu⟩, horb⟩ := hper u
      refine ⟨⟨T, hTpos, ?_⟩, ?_⟩
      · have hval : (boundarySphereFlow hr ϕ T u : EuclideanSpace ℝ (Fin 2)) = u.1 :=
          congrArg Subtype.val hTu
        exact Subtype.ext ((coe_boundarySphereFlow_apply hr ϕ T u).symm.trans hval)
      · rw [← orbit_boundarySphereFlow_image_coe hr ϕ u, horb, Subtype.coe_image_univ]
  · refine Or.inr ⟨⟨u₀, (isStationaryPt_boundarySphereFlow_iff hr ϕ u₀).mp hu₀⟩, fun u hu ↦ ?_⟩
    have hu' : ¬ ϕb.IsStationaryPt u :=
      fun h ↦ hu ((isStationaryPt_boundarySphereFlow_iff hr ϕ u).mp h)
    obtain ⟨-, -, -, hnoper⟩ := hnonstat u hu'
    rintro ⟨T, hTpos, hTu⟩
    refine hnoper ⟨T, hTpos, Subtype.ext ?_⟩
    change (boundarySphereFlow hr ϕ T u : EuclideanSpace ℝ (Fin 2)) = u.1
    rw [coe_boundarySphereFlow_apply]
    exact congrArg Subtype.val hTu

/-- **Planar Closed-Disk Interior Stationary-Point Theorem** (intrinsic flow): for any
$x_0 \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$, $r > 0$, and continuous
$\mathbb{R}$-flow $\varphi$ on `Metric.closedBall x₀ r`, if no boundary point in $S(x_0, r)$ is
stationary, then $\varphi$ admits an interior stationary point $u_\star$ with
$(u_\star : \mathbb{R}^2) \in B(x_0, r)$. -/
theorem exists_mem_ball_isStationaryPt_planarClosedBall {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (ϕ : Flow ℝ (closedBall x₀ r))
    (hbdry : ∀ u : sphere x₀ r, ¬ ϕ.IsStationaryPt ⟨u.1, sphere_subset_closedBall u.2⟩) :
    ∃ u : closedBall x₀ r, (u : EuclideanSpace ℝ (Fin 2)) ∈ ball x₀ r ∧ ϕ.IsStationaryPt u := by
  obtain ⟨u, hu_stat⟩ := exists_isStationaryPt_closedBall hr.le ϕ
  refine ⟨u, ?_, hu_stat⟩
  rcases lt_or_eq_of_le (mem_closedBall.mp u.2) with hlt | heq
  · exact mem_ball.mpr hlt
  · exfalso
    exact hbdry ⟨u.1, mem_sphere.mpr heq⟩ hu_stat

/-- **Planar Closed-Disk Interior Stationary Point from a Periodic Boundary Point** (intrinsic
flow): if some non-stationary boundary point $u_0 \in S(x_0, r)$ has a positive period $T > 0$ under
a continuous $\mathbb{R}$-flow $\varphi$ on `Metric.closedBall x₀ r` ($r > 0$), then $\varphi$
admits an interior stationary point in `Metric.ball x₀ r`. -/
theorem exists_mem_ball_isStationaryPt_planarClosedBall_of_pos_period
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (ϕ : Flow ℝ (closedBall x₀ r))
    {u₀ : sphere x₀ r} {T : ℝ} (hTpos : 0 < T)
    (hTu₀ : ϕ T ⟨u₀.1, sphere_subset_closedBall u₀.2⟩ = ⟨u₀.1, sphere_subset_closedBall u₀.2⟩)
    (hnot_stat : ¬ ϕ.IsStationaryPt ⟨u₀.1, sphere_subset_closedBall u₀.2⟩) :
    ∃ u : closedBall x₀ r, (u : EuclideanSpace ℝ (Fin 2)) ∈ ball x₀ r ∧ ϕ.IsStationaryPt u := by
  rcases planarClosedBall_dichotomy hr ϕ with ⟨hno_stat, -⟩ | ⟨-, hnoper⟩
  · exact exists_mem_ball_isStationaryPt_planarClosedBall hr ϕ hno_stat
  · exact (hnoper u₀ hnot_stat ⟨T, hTpos, hTu₀⟩).elim

/-- **Planar Closed-Disk Boundary Dichotomy** (ambient flow leaving $\overline{B}(x_0, r)$
invariant): for any $x_0 \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$, $r > 0$, and
continuous $\mathbb{R}$-flow $\varphi$ on $\mathbb{R}^2$ leaving `Metric.closedBall x₀ r`
invariant, either $S(x_0, r) \cap \mathrm{Fix}(\varphi) = \emptyset$ and every $u \in S(x_0, r)$
has a positive period $T > 0$ with $\mathcal{O}_\varphi(u) = S(x_0, r)$, or
$(S(x_0, r) \cap \mathrm{Fix}(\varphi)).\mathrm{Nonempty}$ and no non-stationary point in
$S(x_0, r)$ has a positive period. -/
theorem ambientPlanarClosedBall_dichotomy {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {ϕ : Flow ℝ (EuclideanSpace ℝ (Fin 2))} (hinv : IsInvariant ϕ (closedBall x₀ r)) :
    (sphere x₀ r ∩ ϕ.stationarySet = ∅ ∧
      ∀ u ∈ sphere x₀ r, (∃ T > 0, ϕ T u = u) ∧ ϕ.orbit u = sphere x₀ r) ∨
    ((sphere x₀ r ∩ ϕ.stationarySet).Nonempty ∧
      ∀ u ∈ sphere x₀ r, ¬ ϕ.IsStationaryPt u → ¬ ∃ T > 0, ϕ T u = u) := by
  let ψ := ϕ.restrict hinv
  have horb_restrict : ∀ (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ sphere x₀ r),
      Subtype.val '' ψ.orbit ⟨u, sphere_subset_closedBall hu⟩ = ϕ.orbit u := by
    intro u hu
    ext y
    simp only [mem_image, mem_orbit_iff, Subtype.exists]
    refine ⟨fun ⟨_, _, ⟨t, htu⟩, rfl⟩ ↦ ⟨t, congrArg Subtype.val htu⟩,
      fun ⟨t, htu⟩ ↦ ⟨ϕ t u, hinv t (sphere_subset_closedBall hu), ⟨t, rfl⟩, htu⟩⟩
  rcases planarClosedBall_dichotomy hr ψ with ⟨hno_stat, hper⟩ | ⟨⟨u₀, hu₀⟩, hnoper⟩
  · refine Or.inl ⟨?_, fun u hu ↦ ?_⟩
    · apply eq_empty_of_forall_notMem
      rintro u ⟨hu_sp, hu_stat⟩
      exact hno_stat ⟨u, hu_sp⟩
        ((ϕ.isStationaryPt_restrict_iff hinv ⟨u, sphere_subset_closedBall hu_sp⟩).mpr hu_stat)
    · obtain ⟨⟨T, hTpos, hTu⟩, horb⟩ := hper ⟨u, hu⟩
      refine ⟨⟨T, hTpos, congrArg Subtype.val hTu⟩, ?_⟩
      rwa [horb_restrict u hu] at horb
  · refine Or.inr ⟨⟨u₀.1, u₀.2, (ϕ.isStationaryPt_restrict_iff hinv _).mp hu₀⟩,
      fun u hu hnot_stat ⟨T, hTpos, hTu⟩ ↦ ?_⟩
    have hnot_stat' : ¬ ψ.IsStationaryPt ⟨u, sphere_subset_closedBall hu⟩ :=
      fun h ↦ hnot_stat ((ϕ.isStationaryPt_restrict_iff hinv _).mp h)
    exact hnoper ⟨u, hu⟩ hnot_stat' ⟨T, hTpos, Subtype.ext hTu⟩

/-- **Planar Closed-Disk Interior Stationary-Point Theorem** (ambient flow leaving
$\overline{B}(x_0, r)$ invariant): if $S(x_0, r) \cap \mathrm{Fix}(\varphi) = \emptyset$, then
there exists an interior stationary point $x_\star \in B(x_0, r) \cap \mathrm{Fix}(\varphi)$. -/
theorem exists_mem_ball_isStationaryPt_of_isInvariant_planarClosedBall
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {ϕ : Flow ℝ (EuclideanSpace ℝ (Fin 2))} (hinv : IsInvariant ϕ (closedBall x₀ r))
    (hbdry : sphere x₀ r ∩ ϕ.stationarySet = ∅) :
    ∃ x ∈ ball x₀ r, ϕ.IsStationaryPt x := by
  let ψ := ϕ.restrict hinv
  have hbdry' : ∀ u : sphere x₀ r, ¬ ψ.IsStationaryPt ⟨u.1, sphere_subset_closedBall u.2⟩ := by
    intro u hu
    have hmem : u.1 ∈ sphere x₀ r ∩ ϕ.stationarySet :=
      ⟨u.2, (ϕ.isStationaryPt_restrict_iff hinv _).mp hu⟩
    rw [hbdry] at hmem
    exact hmem
  obtain ⟨u, hu_ball, hu_stat⟩ := exists_mem_ball_isStationaryPt_planarClosedBall hr ψ hbdry'
  exact ⟨u.1, hu_ball, (ϕ.isStationaryPt_restrict_iff hinv u).mp hu_stat⟩

/-- **Planar Closed-Disk Interior Stationary Point from a Periodic Boundary Point** (ambient flow
leaving $\overline{B}(x_0, r)$ invariant): if some non-stationary boundary point
$u_0 \in S(x_0, r)$ has a positive period $T > 0$, then $\varphi$ admits an interior stationary
point $x_\star \in B(x_0, r)$. -/
theorem exists_mem_ball_isStationaryPt_of_isInvariant_planarClosedBall_of_pos_period
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {ϕ : Flow ℝ (EuclideanSpace ℝ (Fin 2))} (hinv : IsInvariant ϕ (closedBall x₀ r))
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : u₀ ∈ sphere x₀ r) {T : ℝ} (hTpos : 0 < T)
    (hTu₀ : ϕ T u₀ = u₀) (hnot_stat : ¬ ϕ.IsStationaryPt u₀) :
    ∃ x ∈ ball x₀ r, ϕ.IsStationaryPt x := by
  rcases ambientPlanarClosedBall_dichotomy hr hinv with ⟨hempty, -⟩ | ⟨-, hnoper⟩
  · exact exists_mem_ball_isStationaryPt_of_isInvariant_planarClosedBall hr hinv hempty
  · exact (hnoper u₀ hu₀ hnot_stat ⟨T, hTpos, hTu₀⟩).elim

end PlanarClosedDisk

/-! ### Planar rotation and hyperbolic Poincaré-disk Möbius drift witnesses -/

section PlanarWitnesses

/-- The planar unit-speed rotation $\mathbb{R}$-flow $R_t(z) = e^{i t} z$ on $\mathbb{C}$. -/
@[expose] noncomputable def complexRotFlow : Flow ℝ ℂ where
  toFun t z := (Circle.exp t : ℂ) * z
  cont' :=
    (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_fst)).mul continuous_snd
  map_add' t₁ t₂ z := by rw [Circle.exp_add, Circle.coe_mul, mul_assoc]
  map_zero' z := by rw [Circle.exp_zero, Circle.coe_one, one_mul]

/-- Definitional equality for `Flow.complexRotFlow`. -/
lemma complexRotFlow_def :
    complexRotFlow =
      { toFun := fun t z ↦ (Circle.exp t : ℂ) * z
        cont' := (continuous_subtype_val.comp
          (Circle.exp.continuous.comp continuous_fst)).mul continuous_snd
        map_add' := fun t₁ t₂ z ↦ by rw [Circle.exp_add, Circle.coe_mul, mul_assoc]
        map_zero' := fun z ↦ by rw [Circle.exp_zero, Circle.coe_one, one_mul] } := rfl

/-- Pointwise evaluation of `Flow.complexRotFlow`. -/
@[simp, grind =]
lemma complexRotFlow_apply (t : ℝ) (z : ℂ) :
    complexRotFlow t z = (Circle.exp t : ℂ) * z := rfl

/-- The planar rotation flow $R_t(z) = e^{i t} z$ preserves every closed ball
`Metric.closedBall (0 : ℂ) r` centered at the origin (in particular $\overline{B}(0, 1)$). -/
theorem isInvariant_complexRotFlow_closedBall (r : ℝ) :
    IsInvariant complexRotFlow (closedBall (0 : ℂ) r) := by
  intro t z hz
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [complexRotFlow_apply, norm_mul, Circle.norm_coe, one_mul]
  exact hz

/-- The stationary set of `Flow.complexRotFlow` on $\mathbb{C}$ is `{0}`. -/
@[simp]
theorem stationarySet_complexRotFlow :
    complexRotFlow.stationarySet = ({(0 : ℂ)} : Set ℂ) := by
  ext z
  simp only [mem_stationarySet_iff, isStationaryPt_iff, complexRotFlow_apply, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz t ↦ by rw [hz, mul_zero]⟩
  have hpi := hz Real.pi
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul] at hpi
  exact CharZero.eq_neg_self_iff.mp hpi.symm

/-- Every point $z \in \mathbb{C}$ has period $2\pi$ under `Flow.complexRotFlow`. -/
theorem complexRotFlow_two_pi (z : ℂ) :
    complexRotFlow (2 * Real.pi) z = z := by
  rw [complexRotFlow_apply, Circle.exp_two_pi, Circle.coe_one, one_mul]

/-- Every boundary point $u \in S(0, 1) \subseteq \mathbb{C}$ is non-stationary under
`Flow.complexRotFlow`. -/
theorem not_isStationaryPt_complexRotFlow_of_mem_sphere {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    ¬ complexRotFlow.IsStationaryPt u := by
  rw [← mem_stationarySet_iff, stationarySet_complexRotFlow, mem_singleton_iff]
  rintro rfl
  simp at hu

/-- The planar unit-speed rotation $\mathbb{R}$-flow on `EuclideanSpace ℝ (Fin 2)` transported from
`Flow.complexRotFlow` via the standard orthonormal isometry `Complex.orthonormalBasisOneI.repr`. -/
@[expose] noncomputable def euclideanRotFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.conjFlow complexRotFlow

/-- Definitional equality for `Flow.euclideanRotFlow`. -/
lemma euclideanRotFlow_def :
    euclideanRotFlow =
      Complex.orthonormalBasisOneI.repr.toHomeomorph.conjFlow complexRotFlow := rfl

/-- Pointwise evaluation of `Flow.euclideanRotFlow`. -/
@[simp, grind =]
lemma euclideanRotFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanRotFlow t x =
      Complex.orthonormalBasisOneI.repr
        ((Circle.exp t : ℂ) * Complex.orthonormalBasisOneI.repr.symm x) := by
  rw [euclideanRotFlow_def, Homeomorph.conjFlow_apply]
  rfl

/-- `Flow.euclideanRotFlow` leaves the closed unit disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` invariant. -/
theorem isInvariant_euclideanRotFlow_closedBall :
    IsInvariant euclideanRotFlow (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro t x hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [euclideanRotFlow_apply, LinearIsometryEquiv.norm_map, norm_mul, Circle.norm_coe, one_mul,
    LinearIsometryEquiv.norm_map]
  exact hx

/-- The stationary set of `Flow.euclideanRotFlow` on `EuclideanSpace ℝ (Fin 2)` is `{0}`. -/
@[simp]
theorem stationarySet_euclideanRotFlow :
    euclideanRotFlow.stationarySet = ({(0 : EuclideanSpace ℝ (Fin 2))} : Set _) := by
  have heq := (isFlowEquivalence_conjFlow
    Complex.orthonormalBasisOneI.repr.toHomeomorph complexRotFlow).image_stationarySet
  rw [euclideanRotFlow_def, ← heq, stationarySet_complexRotFlow, image_singleton]
  simp

/-- Every point $x \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ has period $2\pi$
under `Flow.euclideanRotFlow`. -/
theorem euclideanRotFlow_two_pi (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanRotFlow (2 * Real.pi) x = x := by
  rw [euclideanRotFlow_def, Homeomorph.conjFlow_apply, complexRotFlow_two_pi,
    Homeomorph.apply_symm_apply]

/-- Every boundary point $u \in S(0, 1)$ in `EuclideanSpace ℝ (Fin 2)` is non-stationary under
`Flow.euclideanRotFlow`. -/
theorem not_isStationaryPt_euclideanRotFlow_of_mem_sphere {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ¬ euclideanRotFlow.IsStationaryPt u := by
  rw [← mem_stationarySet_iff, stationarySet_euclideanRotFlow, mem_singleton_iff]
  rintro rfl
  simp at hu

private lemma poincareMobius_denom_ne_zero (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (Real.sinh t : ℂ) * z + (Real.cosh t : ℂ) ≠ 0 := by
  intro h0
  have heq : (Real.cosh t : ℂ) = -((Real.sinh t : ℂ) * z) := eq_neg_of_add_eq_zero_right h0
  have hnorm := congrArg norm heq
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos t).le, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hle : |Real.sinh t| * ‖z‖ ≤ |Real.sinh t| * 1 :=
    mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  rw [mul_one] at hle
  have hlt : |Real.sinh t| < Real.cosh t :=
    abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith [Real.cosh_sq_sub_sinh_sq t])
      (Real.cosh_pos t).le)
  linarith

/-- The hyperbolic Poincaré-disk Möbius drift $\mathbb{R}$-flow
$M_t(z) = \frac{(\cosh t) z + \sinh t}{(\sinh t) z + \cosh t}$ on
`Metric.closedBall (0 : ℂ) 1`. -/
@[expose] noncomputable def poincareDiskMobiusFlow : Flow ℝ (closedBall (0 : ℂ) 1) :=
  have hden : ∀ (t : ℝ) {z : ℂ}, ‖z‖ ≤ 1 →
      (Real.sinh t : ℂ) * z + (Real.cosh t : ℂ) ≠ 0 := by
    intro t z hz h0
    have heq : (Real.cosh t : ℂ) = -((Real.sinh t : ℂ) * z) := eq_neg_of_add_eq_zero_right h0
    have hnorm := congrArg norm heq
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos t).le, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hle : |Real.sinh t| * ‖z‖ ≤ |Real.sinh t| * 1 :=
      mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    rw [mul_one] at hle
    have hlt : |Real.sinh t| < Real.cosh t :=
      abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith [Real.cosh_sq_sub_sinh_sq t])
        (Real.cosh_pos t).le)
    linarith
  have hnorm : ∀ (t : ℝ) {z : ℂ}, ‖z‖ ≤ 1 →
      ‖((Real.cosh t : ℂ) * z + (Real.sinh t : ℂ)) /
        ((Real.sinh t : ℂ) * z + (Real.cosh t : ℂ))‖ ≤ 1 := by
    intro t z hz
    have hdt : 0 < ‖(Real.sinh t : ℂ) * z + (Real.cosh t : ℂ)‖ :=
      norm_pos_iff.mpr (hden t hz)
    rw [norm_div, div_le_one hdt, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im]
    have hz_sq : z.re * z.re + z.im * z.im ≤ 1 := by
      have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (norm_nonneg z) zero_le_one).mpr hz
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at hsq
    have hhyp : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    nlinarith
  have hcont : Continuous fun p : ℝ × closedBall (0 : ℂ) 1 ↦
      (((Real.cosh p.1 : ℂ) * p.2.1 + (Real.sinh p.1 : ℂ)) /
        ((Real.sinh p.1 : ℂ) * p.2.1 + (Real.cosh p.1 : ℂ))) := by
    have hcosh : Continuous fun p : ℝ × closedBall (0 : ℂ) 1 ↦ (Real.cosh p.1 : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_cosh.comp continuous_fst)
    have hsinh : Continuous fun p : ℝ × closedBall (0 : ℂ) 1 ↦ (Real.sinh p.1 : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sinh.comp continuous_fst)
    have hz : Continuous fun p : ℝ × closedBall (0 : ℂ) 1 ↦ p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact (hcosh.mul hz |>.add hsinh).div (hsinh.mul hz |>.add hcosh) fun p ↦
      hden p.1 (mem_closedBall_zero_iff.mp p.2.2)
  { toFun := fun t z ↦
      ⟨((Real.cosh t : ℂ) * z.1 + (Real.sinh t : ℂ)) /
        ((Real.sinh t : ℂ) * z.1 + (Real.cosh t : ℂ)),
        mem_closedBall_zero_iff.mpr (hnorm t (mem_closedBall_zero_iff.mp z.2))⟩
    cont' := hcont.subtype_mk _
    map_add' := fun s t z ↦ Subtype.ext <| by
      have hz : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
      let f := fun (u : ℝ) (w : ℂ) ↦
        ((Real.cosh u : ℂ) * w + (Real.sinh u : ℂ)) /
          ((Real.sinh u : ℂ) * w + (Real.cosh u : ℂ))
      change f (s + t) z.1 = f s (f t z.1)
      have hdt : (Real.sinh t : ℂ) * z.1 + (Real.cosh t : ℂ) ≠ 0 := hden t hz
      have hds : (Real.sinh s : ℂ) * f t z.1 + (Real.cosh s : ℂ) ≠ 0 := hden s (hnorm t hz)
      have hdst : (Real.sinh (s + t) : ℂ) * z.1 + (Real.cosh (s + t) : ℂ) ≠ 0 := hden (s + t) hz
      dsimp only [f] at hds ⊢
      rw [div_eq_div_iff hdst hds, Real.cosh_add, Real.sinh_add]
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      field_simp [hdt]
      ring
    map_zero' := fun z ↦ Subtype.ext <| by simp }

/-- Complex value of `Flow.poincareDiskMobiusFlow`. -/
@[simp, grind =]
lemma coe_poincareDiskMobiusFlow_apply (t : ℝ) (z : closedBall (0 : ℂ) 1) :
    (poincareDiskMobiusFlow t z : ℂ) =
      ((Real.cosh t : ℂ) * z.1 + (Real.sinh t : ℂ)) /
        ((Real.sinh t : ℂ) * z.1 + (Real.cosh t : ℂ)) := rfl

/-- A point $z \in \overline{B}(0, 1) \subseteq \mathbb{C}$ is stationary under
`Flow.poincareDiskMobiusFlow` if and only if $z = 1$ or $z = -1$. -/
@[grind =]
theorem isStationaryPt_poincareDiskMobiusFlow_iff (z : closedBall (0 : ℂ) 1) :
    poincareDiskMobiusFlow.IsStationaryPt z ↔ (z : ℂ) = 1 ∨ (z : ℂ) = -1 := by
  simp only [isStationaryPt_iff, Subtype.ext_iff, coe_poincareDiskMobiusFlow_apply]
  have hz : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := h 1
    have hden : (Real.sinh 1 : ℂ) * z.1 + (Real.cosh 1 : ℂ) ≠ 0 :=
      poincareMobius_denom_ne_zero 1 hz
    rw [div_eq_iff hden] at h1
    have hsinh : (Real.sinh 1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr one_ne_zero)
    have hsq : (Real.sinh 1 : ℂ) * (z.1 ^ 2 - 1) = 0 := by linear_combination -h1
    have hz2 : z.1 ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hsinh)
    exact sq_eq_one_iff.mp hz2
  · rintro (hval | hval) <;> intro t <;> rw [hval]
    · have hden : (Real.sinh t : ℂ) * 1 + (Real.cosh t : ℂ) ≠ 0 :=
        poincareMobius_denom_ne_zero t (by simp)
      rw [div_eq_iff hden]
      ring
    · have hden : (Real.sinh t : ℂ) * (-1) + (Real.cosh t : ℂ) ≠ 0 :=
        poincareMobius_denom_ne_zero t (by simp)
      rw [div_eq_iff hden]
      ring

/-- The ambient image of the stationary set of `Flow.poincareDiskMobiusFlow` in $\mathbb{C}$ equals
$\{1, -1\} \subseteq S(0, 1)$. -/
theorem stationarySet_poincareDiskMobiusFlow_image_coe :
    Subtype.val '' poincareDiskMobiusFlow.stationarySet = ({(1 : ℂ), (-1 : ℂ)} : Set ℂ) := by
  ext w
  simp only [mem_image, mem_stationarySet_iff, isStationaryPt_poincareDiskMobiusFlow_iff,
    Subtype.exists, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, _, hw, rfl⟩ ↦ hw, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨1, by simp, Or.inl rfl, rfl⟩
  · exact ⟨-1, by simp, Or.inr rfl, rfl⟩

/-- The open unit disk `Metric.ball (0 : ℂ) 1` is disjoint from the stationary set of
`Flow.poincareDiskMobiusFlow`. -/
theorem disjoint_ball_stationarySet_poincareDiskMobiusFlow :
    ball (0 : ℂ) 1 ∩ (Subtype.val '' poincareDiskMobiusFlow.stationarySet) = ∅ := by
  rw [stationarySet_poincareDiskMobiusFlow_image_coe]
  ext w
  simp only [mem_inter_iff, mem_ball_zero_iff, mem_insert_iff, mem_singleton_iff,
    mem_empty_iff_false, iff_false, not_and]
  intro hw h1
  rcases h1 with rfl | rfl <;> norm_num at hw

/-- Isometric homeomorphism identifying `Metric.closedBall (0 : ℂ) 1` with the Euclidean closed unit
disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` via
`Complex.orthonormalBasisOneI.repr`. -/
@[expose] noncomputable def complexClosedBallHomeomorphEuclidean :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.sets <| by
    ext z
    simp

/-- Definitional equality for `Flow.complexClosedBallHomeomorphEuclidean`. -/
lemma complexClosedBallHomeomorphEuclidean_def :
    complexClosedBallHomeomorphEuclidean =
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.sets <| by ext z; simp) := rfl

/-- Ambient value of `Flow.complexClosedBallHomeomorphEuclidean`. -/
@[simp, grind =]
lemma coe_complexClosedBallHomeomorphEuclidean_apply (z : closedBall (0 : ℂ) 1) :
    (complexClosedBallHomeomorphEuclidean z : EuclideanSpace ℝ (Fin 2)) =
      Complex.orthonormalBasisOneI.repr z.1 := rfl

/-- Complex value of the inverse of `Flow.complexClosedBallHomeomorphEuclidean`. -/
@[simp, grind =]
lemma coe_complexClosedBallHomeomorphEuclidean_symm_apply
    (x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (complexClosedBallHomeomorphEuclidean.symm x : ℂ) =
      Complex.orthonormalBasisOneI.repr.symm x.1 := rfl

/-- The hyperbolic Poincaré-disk Möbius drift $\mathbb{R}$-flow transported to the Euclidean closed
unit disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
@[expose] noncomputable def euclideanPoincareDiskMobiusFlow :
    Flow ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  complexClosedBallHomeomorphEuclidean.conjFlow poincareDiskMobiusFlow

/-- Definitional equality for `Flow.euclideanPoincareDiskMobiusFlow`. -/
lemma euclideanPoincareDiskMobiusFlow_def :
    euclideanPoincareDiskMobiusFlow =
      complexClosedBallHomeomorphEuclidean.conjFlow poincareDiskMobiusFlow := rfl

/-- Pointwise evaluation of `Flow.euclideanPoincareDiskMobiusFlow`. -/
@[simp, grind =]
lemma euclideanPoincareDiskMobiusFlow_apply (t : ℝ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    euclideanPoincareDiskMobiusFlow t x =
      complexClosedBallHomeomorphEuclidean
        (poincareDiskMobiusFlow t (complexClosedBallHomeomorphEuclidean.symm x)) := by
  rw [euclideanPoincareDiskMobiusFlow_def, Homeomorph.conjFlow_apply]

/-- The stationary set of `Flow.euclideanPoincareDiskMobiusFlow` on the Euclidean closed unit disk
consists precisely of the two antipodal boundary points `(±1, 0)` in
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem stationarySet_euclideanPoincareDiskMobiusFlow_image_coe :
    Subtype.val '' euclideanPoincareDiskMobiusFlow.stationarySet =
      ({Complex.orthonormalBasisOneI.repr (1 : ℂ),
        Complex.orthonormalBasisOneI.repr (-1 : ℂ)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq := (isFlowEquivalence_conjFlow
    complexClosedBallHomeomorphEuclidean poincareDiskMobiusFlow).image_stationarySet
  rw [euclideanPoincareDiskMobiusFlow_def, ← heq, ← image_comp]
  have hcomp : (Subtype.val ∘ ⇑complexClosedBallHomeomorphEuclidean :
      closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2)) =
      ⇑Complex.orthonormalBasisOneI.repr ∘ Subtype.val := rfl
  rw [hcomp, image_comp, stationarySet_poincareDiskMobiusFlow_image_coe, image_pair]

/-- Sharpness witness for `Flow.exists_mem_ball_isStationaryPt_planarClosedBall`: on the Euclidean
closed unit disk `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`,
`Flow.euclideanPoincareDiskMobiusFlow` admits no interior stationary point in
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem not_exists_mem_ball_isStationaryPt_euclideanPoincareDiskMobiusFlow :
    ¬ ∃ u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (u : EuclideanSpace ℝ (Fin 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        euclideanPoincareDiskMobiusFlow.IsStationaryPt u := by
  rintro ⟨u, hu_ball, hu_stat⟩
  have hmem : (u : EuclideanSpace ℝ (Fin 2)) ∈
      Subtype.val '' euclideanPoincareDiskMobiusFlow.stationarySet :=
    ⟨u, hu_stat, rfl⟩
  rw [stationarySet_euclideanPoincareDiskMobiusFlow_image_coe, mem_insert_iff,
    mem_singleton_iff] at hmem
  rw [mem_ball_zero_iff] at hu_ball
  rcases hmem with h1 | h1 <;> rw [h1, LinearIsometryEquiv.norm_map] at hu_ball <;>
    norm_num at hu_ball

end PlanarWitnesses

end Flow
