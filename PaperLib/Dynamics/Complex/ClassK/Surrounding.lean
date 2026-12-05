module

public import PaperLib.Dynamics.Complex.ClassK
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.FilledHull

import PaperLib.Dynamics.Complex.ClassK.Connectivity
import PaperLib.Dynamics.Complex.RootFinding.ApolloniusJulia
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Spherical Surrounding, Julia Connectivity, and Sullivan Sharpness Foundations

Topological and dynamical surrounding theory on `OnePoint ℂ` under standard Lean axioms
(building on `PaperLib.Dynamics.Complex.ClassK` and
`PaperLib.Dynamics.Complex.ClassK.Connectivity`):

1. **Spherical surrounding (`Dynamics.Surrounds`)**: planar bounded-complement and
   `TauCeti.filledHull` characterizations, plus annular witnesses.
2. **Axis-intersection and Julia-component consequences**: real/imaginary axis intersections and
   equivalence between $\infty$-membership and planar unboundedness of Julia components.
3. **Frontier preconnectedness and Julia connectivity**: frontier connectedness for proper simply
   connected spherical domains and equivalence between connectedness of `Dynamics.sphereJuliaSet`
   and simple connectivity of all Fatou components.
4. **Sullivan base-case and sharpness witnesses**: Fatou periodicity for `Dynamics.sqSphere`,
   eventual periodicity along orbits converging to a periodic Fatou point, and an explicit
   continuous self-map of `OnePoint ℂ` with a wandering Fatou component.

## Main declarations

* `Dynamics.Surrounds`, `Dynamics.surrounds_def`, `Dynamics.surrounds_iff`,
  `Dynamics.Surrounds.notMem`, `Dynamics.Surrounds.infty_notMem_connectedComponentIn`,
  `Dynamics.Surrounds.mono`, `Dynamics.surrounds_iff_isBounded_connectedComponentIn_compl`,
  `Dynamics.surrounds_iff_mem_filledHull_sdiff`, `Dynamics.surrounds_annulus_zero`,
  `Dynamics.not_surrounds_annulus_three`
* `Dynamics.Surrounds.exists_real_mem`, `Dynamics.Surrounds.exists_imag_mem`,
  `Dynamics.infty_mem_connectedComponentIn_sphereJuliaSet_iff`,
  `Dynamics.Surrounds.infty_notMem_connectedComponentIn_sphereJuliaSet`,
  `Dynamics.Surrounds.isBounded_preimage_connectedComponentIn_sphereJuliaSet`
* `Dynamics.isPreconnected_frontier_of_isSimplyConnected_onePoint`,
  `Dynamics.isConnected_frontier_of_isSimplyConnected_onePoint`,
  `Dynamics.isConnected_sphereJuliaSet_iff_forall_isSimplyConnected`
* `Dynamics.sqSphere_forall_fatouComponent_periodic`, `Dynamics.IsClassK.isFatouComponent_image`,
  `Dynamics.exists_isPeriodicFatouComponent_of_tendsto_periodicPt`,
  `Dynamics.IsClassK.exists_isPeriodicFatouComponent_of_tendsto_periodicPt`,
  `Dynamics.exists_continuous_wandering_fatouComponent`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped Manifold OnePoint

section PrivateHelpers

private lemma isPreconnected_univ_onePoint : IsPreconnected (Set.univ : Set (OnePoint ℂ)) := by
  have hfin : (1 : Cardinal) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : Cardinal) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by rwa [← Module.finrank_eq_rank]
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrk 0 zero_le_one)
  simpa [Set.image_univ, riemannSphereEquiv.symm.surjective.range_eq] using
    isPreconnected_univ.image _ riemannSphereEquiv.symm.continuous.continuousOn

private lemma exists_gl2_smul_eq_infty (a : OnePoint ℂ) :
    ∃ g : GL (Fin 2) ℂ, g • a = (∞ : OnePoint ℂ) := by
  by_cases ha_inf : a = (∞ : OnePoint ℂ)
  · exact ⟨1, by simp [ha_inf]⟩
  · obtain ⟨ca, rfl⟩ := OnePoint.ne_infty_iff_exists.mp ha_inf
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -ca
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by simp [M, Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]; simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, M]

private lemma homeomorph_image_compl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (s : Set X) : (h '' s)ᶜ = h '' sᶜ := by
  ext y; simp only [mem_compl_iff, mem_image]
  exact ⟨fun hy ↦ ⟨h.symm y, fun hs ↦ hy ⟨h.symm y, hs, h.apply_symm_apply y⟩,
    h.apply_symm_apply y⟩,
    fun ⟨x, hxs, hxy⟩ ⟨u, hu, huy⟩ ↦ hxs (h.injective (huy.trans hxy.symm) ▸ hu)⟩

private lemma homeomorph_image_frontier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (s : Set X) : h '' frontier s = frontier (h '' s) := by
  change h '' (closure s \ interior s) = closure (h '' s) \ interior (h '' s)
  rw [Set.image_sdiff h.injective, h.image_closure, h.image_interior]

private lemma isPreconnected_preimage_coe_of_image {S : Set ℂ}
    (hS : IsPreconnected (OnePoint.some '' S)) : IsPreconnected S := by
  intro u v hu hv hcov ⟨z₁, hz₁, hzu⟩ ⟨z₂, hz₂, hzv⟩
  obtain ⟨_, ⟨w, hwS, rfl⟩, ⟨w₁, hw₁, hw₁e⟩, ⟨w₂, hw₂, hw₂e⟩⟩ := hS
    (OnePoint.some '' u) (OnePoint.some '' v)
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ hu) (OnePoint.isOpenEmbedding_coe.isOpenMap _ hv)
    (by rintro _ ⟨w, hw, rfl⟩; exact (hcov hw).imp (fun h ↦ ⟨w, h, rfl⟩) fun h ↦ ⟨w, h, rfl⟩)
    ⟨(z₁ : OnePoint ℂ), ⟨z₁, hz₁, rfl⟩, ⟨z₁, hzu, rfl⟩⟩
    ⟨(z₂ : OnePoint ℂ), ⟨z₂, hz₂, rfl⟩, ⟨z₂, hzv, rfl⟩⟩
  exact ⟨w, hwS, OnePoint.coe_injective hw₁e ▸ hw₁, OnePoint.coe_injective hw₂e ▸ hw₂⟩

private lemma isBounded_preimage_of_isClosed_notMem_infty {K : Set (OnePoint ℂ)} (hK : IsClosed K)
    (hinf : (∞ : OnePoint ℂ) ∉ K) : Bornology.IsBounded (OnePoint.some ⁻¹' K) := by
  have hnhds : Kᶜ ∈ 𝓝 (∞ : OnePoint ℂ) := hK.isOpen_compl.mem_nhds hinf
  rw [OnePoint.hasBasis_nhds_infty.mem_iff] at hnhds
  obtain ⟨C, ⟨_, hC_cpt⟩, hC_sub⟩ := hnhds
  exact hC_cpt.isBounded.subset fun z hz ↦ by_contra fun hzC ↦ hC_sub (Or.inl ⟨z, hzC, rfl⟩) hz

private lemma isConnected_exterior_complex {R : ℝ} (hR : 0 ≤ R) :
    IsConnected {w : ℂ | R < ‖w‖} := by
  have hfin : (1 : Cardinal) < (Module.finrank ℝ ℂ : Cardinal) := by
    rw [Complex.finrank_real_complex]; norm_num
  have hrk : (1 : Cardinal) < Module.rank ℝ ℂ := by rwa [← Module.finrank_eq_rank]
  let ψ : ℂ → ℂ := fun z ↦ ((1 + R / ‖z‖ : ℝ) : ℂ) * z
  have hψ : ContinuousOn ψ ({(0 : ℂ)}ᶜ) := fun z hz ↦
    ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add
      (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hz)))).mul
      continuousAt_id).continuousWithinAt
  have him : ψ '' ({(0 : ℂ)}ᶜ) = {w : ℂ | R < ‖w‖} := by
    ext w; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz0, rfl⟩
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + R / ‖z‖)]
      have : (1 + R / ‖z‖) * ‖z‖ = ‖z‖ + R := by field_simp
      linarith
    · intro hw
      have hw0 : 0 < ‖w‖ := lt_of_le_of_lt hR hw
      have hsub : 0 < ‖w‖ - R := sub_pos.mpr hw
      let z : ℂ := (((‖w‖ - R) / ‖w‖ : ℝ) : ℂ) * w
      have hzn : ‖z‖ = ‖w‖ - R := by
        dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
      refine ⟨z, norm_ne_zero_iff.mp (by linarith), ?_⟩
      dsimp [ψ, z]; rw [hzn, ← mul_assoc]
      have hmul : ((1 + R / (‖w‖ - R) : ℝ) : ℂ) * (((‖w‖ - R) / ‖w‖ : ℝ) : ℂ) = 1 := by
        norm_cast; field_simp [hsub.ne']; ring
      rw [hmul, one_mul]
  exact him ▸ (isConnected_compl_singleton_of_one_lt_rank hrk 0).image ψ hψ

private lemma isPreconnected_preimage_of_isOpen_isConnected_infty {W : Set (OnePoint ℂ)}
    (hW : IsOpen W) (hWc : IsConnected W) (hinf : (∞ : OnePoint ℂ) ∈ W) :
    IsPreconnected (OnePoint.some ⁻¹' W) := by
  let V : Set ℂ := OnePoint.some ⁻¹' W
  have hW_nhds : W ∈ 𝓝 (∞ : OnePoint ℂ) := hW.mem_nhds hinf
  rw [OnePoint.hasBasis_nhds_infty.mem_iff] at hW_nhds
  obtain ⟨K, ⟨_, hK_cpt⟩, hK_sub⟩ := hW_nhds
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 0 + 1
  let E_ext : Set ℂ := {z : ℂ | R < ‖z‖}
  have hE_sub : E_ext ⊆ V := fun z hz ↦ hK_sub (Or.inl ⟨z, fun hzK ↦ by
    have hzR₀ : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hzK
    linarith [lt_of_lt_of_le hz hzR₀, le_max_left R₀ 0], rfl⟩)
  have hE_conn : IsConnected E_ext := isConnected_exterior_complex (by positivity)
  have aux : ∀ A B : Set ℂ, IsOpen A → IsOpen B → V ⊆ A ∪ B → (V ∩ B).Nonempty →
      V ∩ (A ∩ B) = ∅ → E_ext ⊆ A → False := by
    intro A B hA hB hcov ⟨b, hbV, hbB⟩ hdisj hEA
    let O₁ : Set (OnePoint ℂ) :=
      OnePoint.some '' (V ∩ A) ∪ (OnePoint.some '' Metric.closedBall (0 : ℂ) R)ᶜ
    let O₂ : Set (OnePoint ℂ) := OnePoint.some '' (V ∩ B)
    have hO₁ : IsOpen O₁ := (OnePoint.isOpenEmbedding_coe.isOpenMap _
      ((hW.preimage OnePoint.continuous_coe).inter hA)).union
      ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hO₂ : IsOpen O₂ := OnePoint.isOpenEmbedding_coe.isOpenMap _
      ((hW.preimage OnePoint.continuous_coe).inter hB)
    have hWcov : W ⊆ O₁ ∪ O₂ := by
      intro x hxW
      induction x using OnePoint.rec with
      | infty => exact Or.inl (Or.inr fun ⟨u, _, hu⟩ ↦ OnePoint.coe_ne_infty u hu)
      | coe z =>
        exact (hcov hxW).imp (fun hzA ↦ Or.inl ⟨z, ⟨hxW, hzA⟩, rfl⟩) fun hzB ↦ ⟨z, ⟨hxW, hzB⟩, rfl⟩
    obtain ⟨_, _, hx1, ⟨z, ⟨hzV, hzB⟩, rfl⟩⟩ := hWc.isPreconnected O₁ O₂ hO₁ hO₂ hWcov
      ⟨∞, hinf, Or.inr fun ⟨u, _, hu⟩ ↦ OnePoint.coe_ne_infty u hu⟩
      ⟨(b : OnePoint ℂ), hbV, ⟨b, ⟨hbV, hbB⟩, rfl⟩⟩
    rcases hx1 with ⟨u, ⟨_, huA⟩, huz⟩ | hnot_cb
    · exact (eq_empty_iff_forall_notMem.mp hdisj) z ⟨hzV, OnePoint.coe_injective huz ▸ huA, hzB⟩
    · have hzE : z ∈ E_ext := by_contra fun hle ↦ hnot_cb
        ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle, rfl⟩
      exact (eq_empty_iff_forall_notMem.mp hdisj) z ⟨hzV, hEA hzE, hzB⟩
  intro A B hA hB hcov hVA hVB; by_contra hne
  have hdisj : V ∩ (A ∩ B) = ∅ := not_nonempty_iff_eq_empty.mp hne
  rcases isPreconnected_iff_subset_of_disjoint.mp hE_conn.isPreconnected A B hA hB
    (hE_sub.trans hcov) (eq_empty_iff_forall_notMem.mpr fun z hz ↦
      (eq_empty_iff_forall_notMem.mp hdisj) z ⟨hE_sub hz.1, hz.2⟩) with hEA | hEB
  · exact aux A B hA hB hcov hVB hdisj hEA
  · exact aux B A hB hA (union_comm A B ▸ hcov) hVA (inter_comm A B ▸ hdisj) hEB

private lemma frontier_eq_image_frontier_preimage {W : Set (OnePoint ℂ)} (hW : IsOpen W)
    (hinf : (∞ : OnePoint ℂ) ∉ frontier W) :
    frontier W = OnePoint.some '' frontier (OnePoint.some ⁻¹' W) := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [hinf]
  | coe z =>
    rw [OnePoint.coe_injective.mem_set_image, hW.frontier_eq,
      (hW.preimage OnePoint.continuous_coe).frontier_eq]
    refine ⟨fun ⟨hz_cl, hzW⟩ ↦ ⟨?_, hzW⟩, fun ⟨hz_cl, hzV⟩ ↦ ⟨?_, hzV⟩⟩
    · rw [_root_.mem_closure_iff] at hz_cl ⊢; intro O hO hzO
      obtain ⟨_, ⟨w, hwO, rfl⟩, hyW⟩ := hz_cl (OnePoint.some '' O)
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO) ⟨z, hzO, rfl⟩
      exact ⟨w, hwO, hyW⟩
    · rw [_root_.mem_closure_iff] at hz_cl ⊢; intro O hO hzO
      obtain ⟨w, hwO, hwV⟩ := hz_cl (OnePoint.some ⁻¹' O)
        (hO.preimage OnePoint.continuous_coe) hzO
      exact ⟨(w : OnePoint ℂ), hwO, hwV⟩

private lemma not_isBounded_connectedComponentIn_of_ray {S : Set ℂ} {p : ℂ} {t₀ : ℝ} {γ : ℝ → ℂ}
    (hγ : Continuous γ) (ht₀ : γ t₀ = p) (hmaps : ∀ t ≥ t₀, γ t ∉ S)
    (hnorm : ∀ t ≥ t₀, |t| ≤ ‖γ t‖) : ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  intro hbdd
  have hsub : γ '' Set.Ici t₀ ⊆ connectedComponentIn Sᶜ p :=
    (isPreconnected_Ici.image γ hγ.continuousOn).subset_connectedComponentIn
      ⟨t₀, Set.mem_Ici.mpr le_rfl, ht₀⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hmaps t ht)
  obtain ⟨R, hR⟩ := (hbdd.subset hsub).subset_closedBall (0 : ℂ)
  let t : ℝ := max R (max t₀ 0) + 1
  have ht_ge : t₀ ≤ t := by dsimp [t]; linarith [le_max_right R (max t₀ 0), le_max_left t₀ 0]
  have ht_pos : 0 ≤ t := by dsimp [t]; linarith [le_max_right R (max t₀ 0), le_max_right t₀ 0]
  have hle : ‖γ t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨t, ht_ge, rfl⟩
  have hge := hnorm t ht_ge; rw [abs_of_nonneg ht_pos] at hge
  dsimp [t] at hge; linarith [le_max_left R (max t₀ 0)]

end PrivateHelpers

/-! ### Section 1: Spherical Surrounding and Planar Bounded-Complement Equivalence -/

section Surrounding

/-- A set $U \subseteq \widehat{\mathbb{C}}$ **surrounds** $p \in \mathbb{C}$ if $p \notin U$ and
$\infty$ lies outside the connected component of $p$ in $U^c$. -/
def Surrounds (U : Set (OnePoint ℂ)) (p : ℂ) : Prop :=
  (p : OnePoint ℂ) ∉ U ∧ (∞ : OnePoint ℂ) ∉ connectedComponentIn Uᶜ (p : OnePoint ℂ)

theorem surrounds_def (U : Set (OnePoint ℂ)) (p : ℂ) :
    Surrounds U p =
      ((p : OnePoint ℂ) ∉ U ∧ (∞ : OnePoint ℂ) ∉ connectedComponentIn Uᶜ (p : OnePoint ℂ)) := rfl

@[simp, grind =]
theorem surrounds_iff {U : Set (OnePoint ℂ)} {p : ℂ} :
    Surrounds U p ↔
      (p : OnePoint ℂ) ∉ U ∧ (∞ : OnePoint ℂ) ∉ connectedComponentIn Uᶜ (p : OnePoint ℂ) :=
  Iff.rfl

/-- If `U` surrounds `p`, then `(p : OnePoint ℂ) ∉ U`. -/
theorem Surrounds.notMem {U : Set (OnePoint ℂ)} {p : ℂ} (h : Surrounds U p) :
    (p : OnePoint ℂ) ∉ U := h.1

/-- If `U` surrounds `p`, then `∞` is outside the connected component of `p` in `Uᶜ`. -/
theorem Surrounds.infty_notMem_connectedComponentIn {U : Set (OnePoint ℂ)} {p : ℂ}
    (h : Surrounds U p) :
    (∞ : OnePoint ℂ) ∉ connectedComponentIn Uᶜ (p : OnePoint ℂ) := h.2

/-- Monotonicity of `Dynamics.Surrounds` under enlarging `U` away from `p`. -/
theorem Surrounds.mono {U V : Set (OnePoint ℂ)} {p : ℂ} (h : Surrounds U p) (hUV : U ⊆ V)
    (hp : (p : OnePoint ℂ) ∉ V) : Surrounds V p :=
  ⟨hp, fun hinf ↦ h.2 (connectedComponentIn_mono _ (compl_subset_compl.mpr hUV) hinf)⟩

/-- **Planar characterization of spherical surrounding**: for open $U \subseteq
\widehat{\mathbb{C}}$ missing $\infty$, `Surrounds U p` holds iff $p \notin U \cap \mathbb{C}$ and
the connected component of $p$ in $\mathbb{C} \setminus (U \cap \mathbb{C})$ is bounded. -/
theorem surrounds_iff_isBounded_connectedComponentIn_compl {U : Set (OnePoint ℂ)} {p : ℂ}
    (hU : IsOpen U) (hinf : (∞ : OnePoint ℂ) ∉ U) :
    Surrounds U p ↔
      p ∉ OnePoint.some ⁻¹' U ∧
        Bornology.IsBounded (connectedComponentIn (OnePoint.some ⁻¹' U)ᶜ p) := by
  let V₀ : Set ℂ := OnePoint.some ⁻¹' U
  have hV₀_open : IsOpen V₀ := hU.preimage OnePoint.continuous_coe
  constructor
  · rintro ⟨hpU, hinf_not⟩; refine ⟨hpU, by_contra fun hunbdd ↦ ?_⟩
    let C : Set ℂ := connectedComponentIn V₀ᶜ p
    have hinf_cl : (∞ : OnePoint ℂ) ∈ closure (OnePoint.some '' C) := by
      rw [mem_closure_iff_nhds]; intro W hW
      rw [OnePoint.hasBasis_nhds_infty.mem_iff] at hW
      obtain ⟨K, ⟨_, hK_cpt⟩, hK_sub⟩ := hW
      obtain ⟨w, hwC, hwK⟩ := Set.not_subset.mp fun hsub ↦ hunbdd (hK_cpt.isBounded.subset hsub)
      exact ⟨(w : OnePoint ℂ), hK_sub (Or.inl ⟨w, hwK, rfl⟩), ⟨w, hwC, rfl⟩⟩
    have hC_sub : OnePoint.some '' C ⊆ Uᶜ := by
      rintro _ ⟨w, hwC, rfl⟩ hwU; exact connectedComponentIn_subset V₀ᶜ p hwC hwU
    have hC_pre : IsPreconnected (insert (∞ : OnePoint ℂ) (OnePoint.some '' C)) :=
      (isPreconnected_connectedComponentIn.image OnePoint.some
        OnePoint.continuous_coe.continuousOn).subset_closure
        (subset_insert (∞ : OnePoint ℂ) _) (insert_subset hinf_cl subset_closure)
    exact hinf_not (hC_pre.subset_connectedComponentIn
      (Or.inr ⟨p, mem_connectedComponentIn hpU, rfl⟩) (insert_subset hinf hC_sub)
      (mem_insert (∞ : OnePoint ℂ) _))
  · rintro ⟨hpV₀, hbdd⟩; refine ⟨hpV₀, fun hinf_mem ↦ ?_⟩
    obtain ⟨W, hW_open, hCW, hW_cpt, hfr_disj⟩ :=
      hV₀_open.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
        (Metric.isCompact_of_isClosed_isBounded hV₀_open.isClosed_compl.connectedComponentIn hbdd)
    let A₁ : Set (OnePoint ℂ) := OnePoint.some '' W
    let A₂ : Set (OnePoint ℂ) := (OnePoint.some '' closure W)ᶜ
    have hcov : Uᶜ ⊆ A₁ ∪ A₂ := fun x hx ↦ by
      induction x using OnePoint.rec with
      | infty => exact Or.inr fun ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
      | coe w =>
        by_cases hwW : w ∈ W
        · exact Or.inl ⟨w, hwW, rfl⟩
        · exact Or.inr fun ⟨u, hu_cl, huw⟩ ↦ disjoint_left.mp hfr_disj
            ⟨OnePoint.coe_injective huw ▸ hu_cl, fun hi ↦ hwW (interior_subset hi)⟩ hx
    obtain ⟨_, _, ⟨w, hwW, rfl⟩, hy2⟩ := isPreconnected_connectedComponentIn A₁ A₂
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ hW_open)
      ((hW_cpt.image OnePoint.continuous_coe).isClosed.isOpen_compl)
      ((connectedComponentIn_subset Uᶜ (p : OnePoint ℂ)).trans hcov)
      ⟨(p : OnePoint ℂ), mem_connectedComponentIn hpV₀,
        ⟨p, hCW (mem_connectedComponentIn hpV₀), rfl⟩⟩
      ⟨∞, hinf_mem, fun ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw⟩
    exact hy2 ⟨w, subset_closure hwW, rfl⟩

/-- **Filled-hull characterization of spherical surrounding** for open $U \subseteq
\widehat{\mathbb{C}}$ missing $\infty$. -/
theorem surrounds_iff_mem_filledHull_sdiff {U : Set (OnePoint ℂ)} {p : ℂ} (hU : IsOpen U)
    (hinf : (∞ : OnePoint ℂ) ∉ U) :
    Surrounds U p ↔ p ∈ TauCeti.filledHull (OnePoint.some ⁻¹' U) \ OnePoint.some ⁻¹' U := by
  rw [surrounds_iff_isBounded_connectedComponentIn_compl hU hinf, Set.mem_sdiff,
    TauCeti.mem_filledHull_iff, and_comm]

private lemma isOpen_and_infty_notMem_annulus :
    IsOpen (OnePoint.some '' {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}) ∧
      (∞ : OnePoint ℂ) ∉ OnePoint.some '' {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} :=
  ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)), fun ⟨z, _, hz⟩ ↦ OnePoint.coe_ne_infty z hz⟩

/-- Positive witness: the open annulus $\{z \in \mathbb{C} \mid 1 < \lVert z \rVert < 2\}$
surrounds `0`. -/
theorem surrounds_annulus_zero :
    Surrounds (OnePoint.some '' {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}) 0 := by
  obtain ⟨hopen, hinf⟩ := isOpen_and_infty_notMem_annulus
  rw [surrounds_iff_isBounded_connectedComponentIn_compl hopen hinf,
    OnePoint.coe_injective.preimage_image]
  refine ⟨by simp, (Metric.isBounded_ball (x := (0 : ℂ)) (r := 3 / 2)).subset ?_⟩
  refine TauCeti.connectedComponentIn_subset_of_frontier_subset
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 3 / 2)) fun z hz ↦ ?_
  have hle : ‖z‖ ≤ 3 / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      Metric.isClosed_closedBall.closure_subset (closure_mono Metric.ball_subset_closedBall hz.1)
  have hge : 3 / 2 ≤ ‖z‖ := not_lt.mp fun hlt ↦ hz.2
    ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := 3 / 2)).interior_eq.symm ▸
      by simpa [Metric.mem_ball, dist_zero_right] using hlt)
  exact ⟨by linarith, by linarith⟩

/-- Negative witness: the open annulus $\{z \in \mathbb{C} \mid 1 < \lVert z \rVert < 2\}$ does not
surround `3`. -/
theorem not_surrounds_annulus_three :
    ¬ Surrounds (OnePoint.some '' {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}) 3 := by
  obtain ⟨hopen, hinf⟩ := isOpen_and_infty_notMem_annulus
  rw [surrounds_iff_isBounded_connectedComponentIn_compl hopen hinf,
    OnePoint.coe_injective.preimage_image]
  rintro ⟨_, hbdd⟩
  refine not_isBounded_connectedComponentIn_of_ray Complex.continuous_ofReal (t₀ := 3)
    (by norm_num) (fun t ht hmem ↦ ?_) (fun t _ ↦ by simp [Complex.norm_real]) hbdd
  have hlt : ‖(t : ℂ)‖ < 2 := hmem.2
  have ht3 : 3 ≤ t := ht
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hlt
  linarith

end Surrounding

/-! ### Section 2: Axis-Intersection and Julia-Component Consequences -/

section AxisAndJuliaConsequences

/-- An open set $U \subseteq \widehat{\mathbb{C}}$ missing $\infty$ that surrounds a real point
$p \in \mathbb{C}$ ($\mathrm{Im}(p) = 0$) intersects the real axis. -/
theorem Surrounds.exists_real_mem {U : Set (OnePoint ℂ)} {p : ℂ} (hU : IsOpen U)
    (hinf : (∞ : OnePoint ℂ) ∉ U) (hS : Surrounds U p) (hp : p.im = 0) :
    ∃ x : ℝ, ((x : ℂ) : OnePoint ℂ) ∈ U := by
  by_contra! hall
  obtain ⟨_, hbdd⟩ := (surrounds_iff_isBounded_connectedComponentIn_compl hU hinf).mp hS
  exact not_isBounded_connectedComponentIn_of_ray Complex.continuous_ofReal (t₀ := p.re)
    (Complex.ext (by simp) (by simp [hp])) (fun x _ ↦ hall x)
    (fun x _ ↦ by simp [Complex.norm_real]) hbdd

/-- An open set $U \subseteq \widehat{\mathbb{C}}$ missing $\infty$ that surrounds a purely
imaginary point $p \in \mathbb{C}$ ($\mathrm{Re}(p) = 0$) intersects the imaginary axis. -/
theorem Surrounds.exists_imag_mem {U : Set (OnePoint ℂ)} {p : ℂ} (hU : IsOpen U)
    (hinf : (∞ : OnePoint ℂ) ∉ U) (hS : Surrounds U p) (hp : p.re = 0) :
    ∃ y : ℝ, (((y : ℂ) * Complex.I) : OnePoint ℂ) ∈ U := by
  by_contra! hall
  obtain ⟨_, hbdd⟩ := (surrounds_iff_isBounded_connectedComponentIn_compl hU hinf).mp hS
  exact not_isBounded_connectedComponentIn_of_ray (Complex.continuous_ofReal.mul continuous_const)
    (t₀ := p.im) (Complex.ext (by simp [hp]) (by simp)) (fun y _ ↦ hall y)
    (fun y _ ↦ by simp [Complex.norm_real]) hbdd

/-- For any $z \in \mathbb{C}$, $\infty$ belongs to the connected component of $z$ in
`Dynamics.sphereJuliaSet E f` iff the planar trace of that Julia component is unbounded. -/
theorem infty_mem_connectedComponentIn_sphereJuliaSet_iff {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {z : ℂ} :
    (∞ : OnePoint ℂ) ∈ connectedComponentIn (sphereJuliaSet E f) (z : OnePoint ℂ) ↔
      ¬ Bornology.IsBounded
        (OnePoint.some ⁻¹' connectedComponentIn (sphereJuliaSet E f) (z : OnePoint ℂ)) := by
  let K : Set (OnePoint ℂ) := connectedComponentIn (sphereJuliaSet E f) (z : OnePoint ℂ)
  refine ⟨fun hinf_K hbdd ↦ ?_, fun hunbdd ↦ by_contra fun hinf_notK ↦ hunbdd
    (isBounded_preimage_of_isClosed_notMem_infty
      (isClosed_sphereJuliaSet E f).connectedComponentIn hinf_notK)⟩
  have hzJ : (z : OnePoint ℂ) ∈ sphereJuliaSet E f :=
    connectedComponentIn_nonempty_iff.mp ⟨∞, hinf_K⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
  let F₁ : Set (OnePoint ℂ) := OnePoint.some '' Metric.closedBall (0 : ℂ) R
  have hcov : K ⊆ F₁ ∪ {(∞ : OnePoint ℂ)} := fun x hx ↦ by
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w => exact Or.inl ⟨w, hR hx, rfl⟩
  obtain ⟨_, _, ⟨w, _, hw⟩, hx2⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    F₁ {(∞ : OnePoint ℂ)}
    (((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed)
    isClosed_singleton hcov ⟨(z : OnePoint ℂ), mem_connectedComponentIn hzJ,
      ⟨z, hR (mem_connectedComponentIn hzJ), rfl⟩⟩ ⟨∞, hinf_K, rfl⟩
  exact OnePoint.coe_ne_infty w (hw.trans hx2)

/-- If $U \subseteq \mathcal{F}(E, f)$ surrounds $p \in \mathbb{C}$, then $\infty$ does not belong
to the connected component of $p$ in $\mathcal{J}(E, f)$. -/
theorem Surrounds.infty_notMem_connectedComponentIn_sphereJuliaSet {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {p : ℂ} (hS : Surrounds U p)
    (hUF : U ⊆ sphereFatouSet E f) :
    (∞ : OnePoint ℂ) ∉ connectedComponentIn (sphereJuliaSet E f) (p : OnePoint ℂ) := fun hinf ↦ by
  rw [← compl_sphereFatouSet] at hinf
  exact hS.2 (connectedComponentIn_mono _ (compl_subset_compl.mpr hUF) hinf)

/-- If $U \subseteq \mathcal{F}(E, f)$ surrounds $p \in \mathbb{C}$, then the planar trace of the
Julia component of $p$ is bounded in $\mathbb{C}$. -/
theorem Surrounds.isBounded_preimage_connectedComponentIn_sphereJuliaSet {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {p : ℂ} (hS : Surrounds U p)
    (hUF : U ⊆ sphereFatouSet E f) :
    Bornology.IsBounded
      (OnePoint.some ⁻¹' connectedComponentIn (sphereJuliaSet E f) (p : OnePoint ℂ)) :=
  by_contra fun hunbdd ↦ hS.infty_notMem_connectedComponentIn_sphereJuliaSet hUF
    (infty_mem_connectedComponentIn_sphereJuliaSet_iff.mpr hunbdd)

end AxisAndJuliaConsequences

/-! ### Section 3: Frontier Preconnectedness and Julia Connectivity Criterion -/

section JuliaConnectivity

/-- **Frontier preconnectedness of simply connected spherical domains**. -/
theorem isPreconnected_frontier_of_isSimplyConnected_onePoint {U : Set (OnePoint ℂ)}
    (hU : IsOpen U) (hUc : IsConnected U) (hproper : U ≠ Set.univ) (hsc : IsSimplyConnected U) :
    IsPreconnected (frontier U) := by
  have hUc_compl : IsConnected Uᶜ := sphereConnectivity_eq_one_iff_isConnected_compl.mp
    ((isSimplyConnected_iff_sphereConnectivity_eq_one hU hUc hproper).mp hsc)
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  obtain ⟨g, hg⟩ := exists_gl2_smul_eq_infty z₀
  let h : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul g
  let W : Set (OnePoint ℂ) := h '' U
  have hW_open : IsOpen W := h.isOpenMap _ hU
  have hinf_W : (∞ : OnePoint ℂ) ∈ W := ⟨z₀, hz₀, hg⟩
  have hWc_pre : IsPreconnected Wᶜ :=
    (homeomorph_image_compl h U).symm ▸ hUc_compl.isPreconnected.image h h.continuous.continuousOn
  have hV_open : IsOpen (OnePoint.some ⁻¹' W) := hW_open.preimage OnePoint.continuous_coe
  have hV_pre : IsPreconnected (OnePoint.some ⁻¹' W) :=
    isPreconnected_preimage_of_isOpen_isConnected_infty hW_open
      (hUc.image h h.continuous.continuousOn) hinf_W
  have hWc_im : Wᶜ = OnePoint.some '' (OnePoint.some ⁻¹' W)ᶜ := by
    ext x; induction x using OnePoint.rec with | infty => simp [hinf_W] | coe z => simp
  have hT_pre : IsPreconnected (OnePoint.some ⁻¹' W)ᶜ :=
    isPreconnected_preimage_coe_of_image (hWc_im ▸ hWc_pre)
  have hT_bdd : Bornology.IsBounded (OnePoint.some ⁻¹' W)ᶜ :=
    isBounded_preimage_of_isClosed_notMem_infty hW_open.isClosed_compl (not_not_intro hinf_W)
  have hSU_compl : (closure (OnePoint.some ⁻¹' W) ∪ (OnePoint.some ⁻¹' W)ᶜ)ᶜ = ∅ :=
    compl_empty_iff.mpr (eq_univ_iff_forall.mpr fun z ↦
      (Classical.em (z ∈ OnePoint.some ⁻¹' W)).imp (fun hz ↦ subset_closure hz) id)
  have hST_pre : IsPreconnected (closure (OnePoint.some ⁻¹' W) ∩ (OnePoint.some ⁻¹' W)ᶜ) :=
    by_contra fun hnot ↦ TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter
      isClosed_closure hV_open.isClosed_compl hV_pre.closure hT_pre
      (hT_bdd.subset inter_subset_right) hnot (hSU_compl ▸ isPreconnected_empty)
  have hfrW_pre : IsPreconnected (frontier W) := by
    rw [frontier_eq_image_frontier_preimage hW_open
      (fun hfr ↦ hfr.2 (hW_open.interior_eq.symm ▸ hinf_W)), hV_open.frontier_eq]
    exact hST_pre.image OnePoint.some OnePoint.continuous_coe.continuousOn
  have hfrU_eq : frontier U = h.symm '' frontier W := by
    rw [homeomorph_image_frontier]; simp [W, ← image_comp]
  exact hfrU_eq ▸ hfrW_pre.image h.symm h.symm.continuous.continuousOn

/-- **Frontier connectedness of simply connected spherical domains**. -/
theorem isConnected_frontier_of_isSimplyConnected_onePoint {U : Set (OnePoint ℂ)}
    (hU : IsOpen U) (hUc : IsConnected U) (hproper : U ≠ Set.univ) (hsc : IsSimplyConnected U) :
    IsConnected (frontier U) := by
  have : PreconnectedSpace (OnePoint ℂ) := ⟨isPreconnected_univ_onePoint⟩
  exact ⟨nonempty_frontier_iff.mpr ⟨hUc.nonempty, hproper⟩,
    isPreconnected_frontier_of_isSimplyConnected_onePoint hU hUc hproper hsc⟩

private lemma isPreconnected_compl_union_of_isSimplyConnected_onePoint {W U : Set (OnePoint ℂ)}
    (hW_open : IsOpen W) (hWc : IsPreconnected Wᶜ) (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_proper : U ≠ Set.univ) (hU_sc : IsSimplyConnected U) (hdisj : Disjoint W U) :
    IsPreconnected (W ∪ U)ᶜ := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · rw [empty_union]
    exact (sphereConnectivity_eq_one_iff_isConnected_compl.mp
      ((isSimplyConnected_iff_sphereConnectivity_eq_one hU_open hU_conn hU_proper).mp
        hU_sc)).isPreconnected
  · obtain ⟨g, hg⟩ := exists_gl2_smul_eq_infty z₀
    let h : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul g
    let W' : Set (OnePoint ℂ) := h '' W
    let U' : Set (OnePoint ℂ) := h '' U
    have hW'_open : IsOpen W' := h.isOpenMap _ hW_open
    have hU'_open : IsOpen U' := h.isOpenMap _ hU_open
    have hinf_W' : (∞ : OnePoint ℂ) ∈ W' := ⟨z₀, hz₀, hg⟩
    have hdisj' : Disjoint W' U' := Set.disjoint_image_of_injective h.injective hdisj
    have hU'_proper : U' ≠ Set.univ := fun huniv ↦
      hdisj'.le_bot ⟨hinf_W', huniv ▸ mem_univ (∞ : OnePoint ℂ)⟩
    have hW'c_pre : IsPreconnected W'ᶜ :=
      (homeomorph_image_compl h W).symm ▸ hWc.image h h.continuous.continuousOn
    let K₁ : Set ℂ := OnePoint.some ⁻¹' W'ᶜ
    let V₂ : Set ℂ := OnePoint.some ⁻¹' U'
    have hW'c_im : W'ᶜ = OnePoint.some '' K₁ := by
      ext x; induction x using OnePoint.rec with | infty => simp [hinf_W'] | coe z => simp [K₁]
    have hK₁_pre : IsPreconnected K₁ := isPreconnected_preimage_coe_of_image (hW'c_im ▸ hW'c_pre)
    have hK₁_bdd : Bornology.IsBounded K₁ :=
      isBounded_preimage_of_isClosed_notMem_infty hW'_open.isClosed_compl (not_not_intro hinf_W')
    have hinf_not_frU' : (∞ : OnePoint ℂ) ∉ frontier U' := fun hfr ↦
      (closure_minimal hdisj'.symm.subset_compl_right hW'_open.isClosed_compl) hfr.1 hinf_W'
    have hV₂_open : IsOpen V₂ := hU'_open.preimage OnePoint.continuous_coe
    have hfrV₂_pre : IsPreconnected (frontier V₂) := isPreconnected_preimage_coe_of_image
      (frontier_eq_image_frontier_preimage hU'_open hinf_not_frU' ▸
        isPreconnected_frontier_of_isSimplyConnected_onePoint hU'_open
          (hU_conn.image h h.continuous.continuousOn) hU'_proper
          (h.isSimplyConnected_image.mpr hU_sc))
    have hKL_univ : (K₁ ∪ V₂ᶜ)ᶜ = ∅ := compl_empty_iff.mpr (eq_univ_iff_forall.mpr fun z ↦
      (Classical.em (z ∈ V₂)).imp (fun hz ↦ disjoint_right.mp hdisj' hz) id)
    have hKL_pre : IsPreconnected (K₁ ∩ V₂ᶜ) := by_contra fun hnot ↦
      TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter
        (hW'_open.preimage OnePoint.continuous_coe).isClosed_compl hV₂_open.isClosed_compl
        hK₁_pre (TauCeti.isPreconnected_compl_of_isPreconnected_frontier hV₂_open hfrV₂_pre)
        (hK₁_bdd.subset inter_subset_left) hnot (hKL_univ ▸ isPreconnected_empty)
    have hWU'_im : (W' ∪ U')ᶜ = OnePoint.some '' (K₁ ∩ V₂ᶜ) := by
      ext x; induction x using OnePoint.rec with | infty => simp [hinf_W'] | coe z => simp [K₁, V₂]
    have hWU_eq : (W ∪ U)ᶜ = h.symm '' (W' ∪ U')ᶜ := by
      rw [← homeomorph_image_compl h.symm, image_union]; simp [W', U', ← image_comp]
    rw [hWU_eq, hWU'_im]
    exact (hKL_pre.image OnePoint.some OnePoint.continuous_coe.continuousOn).image h.symm
      h.symm.continuous.continuousOn

/-- **Julia-set connectivity criterion**: when `Dynamics.sphereJuliaSet E f` is nonempty,
$\mathcal{J}(E, f)$ is connected iff every Fatou component of $(E, f)$ is simply connected. -/
theorem isConnected_sphereJuliaSet_iff_forall_isSimplyConnected {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hJ : (sphereJuliaSet E f).Nonempty) :
    IsConnected (sphereJuliaSet E f) ↔ ∀ U, IsFatouComponent E f U → IsSimplyConnected U := by
  have : PreconnectedSpace (OnePoint ℂ) := ⟨isPreconnected_univ_onePoint⟩
  constructor
  · intro hJ_conn U hU
    have hU_proper : U ≠ Set.univ := fun huniv ↦ by
      obtain ⟨q, hqJ⟩ := hJ; exact hqJ (hU.subset_sphereFatouSet (huniv ▸ mem_univ q))
    rw [isSimplyConnected_iff_sphereConnectivity_eq_one hU.isOpen hU.isConnected hU_proper,
      sphereConnectivity_eq_one_iff_isConnected_compl]
    have hJ_sub : sphereJuliaSet E f ⊆ Uᶜ := fun _ hxJ hxU ↦ hxJ (hU.subset_sphereFatouSet hxU)
    refine ⟨hJ.mono hJ_sub, isPreconnected_closed_iff.mpr fun A B hA hB hcov hUA hUB ↦ ?_⟩
    by_contra hne
    have hdisj : Uᶜ ∩ (A ∩ B) = ∅ := not_nonempty_iff_eq_empty.mp hne
    have aux : ∀ C D : Set (OnePoint ℂ), IsClosed C → IsClosed D → Uᶜ ⊆ C ∪ D →
        (Uᶜ ∩ D).Nonempty → Uᶜ ∩ (C ∩ D) = ∅ → sphereJuliaSet E f ⊆ C → False := by
      intro C D hC hD hCD ⟨b, hbUc, hbD⟩ hCD_disj hJC
      have hbF : b ∈ sphereFatouSet E f := by_contra fun hbJ ↦
        (eq_empty_iff_forall_notMem.mp hCD_disj) b ⟨hbUc, hJC hbJ, hbD⟩
      let V : Set (OnePoint ℂ) := connectedComponentIn (sphereFatouSet E f) b
      have hV : IsFatouComponent E f V := ⟨b, hbF, rfl⟩
      have hVU : Disjoint V U := disjoint_left.mpr fun x hxV hxU ↦ hbUc (by
        obtain ⟨u, _, rfl⟩ := hU
        have hxeq : V = connectedComponentIn (sphereFatouSet E f) u := by
          dsimp [V]; rw [connectedComponentIn_eq hxV, connectedComponentIn_eq hxU]
        exact hxeq ▸ mem_connectedComponentIn hbF)
      have hclV_sub : closure V ⊆ Uᶜ := closure_minimal hVU.subset_compl_right
        hU.isOpen.isClosed_compl
      have hV_proper : V ≠ Set.univ := fun huniv ↦ by
        obtain ⟨q, hqJ⟩ := hJ; exact hqJ (hV.subset_sphereFatouSet (huniv ▸ mem_univ q))
      obtain ⟨q, hq_fr⟩ := nonempty_frontier_iff.mpr ⟨hV.nonempty, hV_proper⟩
      obtain ⟨y, hy_cl, hyCD⟩ := isPreconnected_closed_iff.mp
        hV.isConnected.isPreconnected.closure C D hC hD (hclV_sub.trans hCD)
        ⟨q, hq_fr.1, hJC (hV.frontier_subset_sphereJuliaSet hq_fr)⟩
        ⟨b, subset_closure (mem_connectedComponentIn hbF), hbD⟩
      exact (eq_empty_iff_forall_notMem.mp hCD_disj) y ⟨hclV_sub hy_cl, hyCD⟩
    have hJ_side : sphereJuliaSet E f ⊆ A ∨ sphereJuliaSet E f ⊆ B := by
      by_contra hnot; push Not at hnot
      obtain ⟨a, haJ, haA⟩ := Set.not_subset.mp hnot.1
      obtain ⟨b, hbJ, hbB⟩ := Set.not_subset.mp hnot.2
      obtain ⟨y, hy⟩ := isPreconnected_closed_iff.mp hJ_conn.isPreconnected A B hA hB
        (hJ_sub.trans hcov) ⟨b, hbJ, (hcov (hJ_sub hbJ)).resolve_right hbB⟩
        ⟨a, haJ, (hcov (hJ_sub haJ)).resolve_left haA⟩
      exact (eq_empty_iff_forall_notMem.mp hdisj) y ⟨hJ_sub hy.1, hy.2⟩
    rcases hJ_side with hJA | hJB
    · exact aux A B hA hB hcov hUB hdisj hJA
    · exact aux B A hB hA (union_comm A B ▸ hcov) hUA (inter_comm A B ▸ hdisj) hJB
  · intro hall; refine ⟨hJ, isPreconnected_closed_iff.mpr ?_⟩
    intro C₁ C₂ hC₁ hC₂ hcov h1 h2; by_contra hne
    obtain ⟨x₁, hx₁J, hx₁C₁⟩ := h1; obtain ⟨x₂, hx₂J, hx₂C₂⟩ := h2
    have hdisj : sphereJuliaSet E f ∩ (C₁ ∩ C₂) = ∅ := not_nonempty_iff_eq_empty.mp hne
    obtain ⟨O₁, O₂, hO₁, hO₂, hJ₁O₁, hJ₂O₂, hO₁₂_disj⟩ := normal_separation
      ((isClosed_sphereJuliaSet E f).inter hC₁) ((isClosed_sphereJuliaSet E f).inter hC₂)
      (disjoint_left.mpr fun x hx1 hx2 ↦
        (eq_empty_iff_forall_notMem.mp hdisj) x ⟨hx1.1, hx1.2, hx2.2⟩)
    have hKF : (O₁ ∪ O₂)ᶜ ⊆ sphereFatouSet E f := fun x hxK ↦ by_contra fun hxF ↦
      (hcov hxF).elim (fun h1 ↦ hxK (Or.inl (hJ₁O₁ ⟨hxF, h1⟩)))
        fun h2 ↦ hxK (Or.inr (hJ₂O₂ ⟨hxF, h2⟩))
    let compOf : OnePoint ℂ → Set (OnePoint ℂ) := connectedComponentIn (sphereFatouSet E f)
    obtain ⟨s, hsK, hs_cov⟩ := (hO₁.union hO₂).isClosed_compl.isCompact.elim_nhds_subcover compOf
      fun x hxK ↦ (IsFatouComponent.isOpen ⟨x, hKF hxK, rfl⟩).mem_nhds
        (mem_connectedComponentIn (hKF hxK))
    classical
    let 𝒰 : Finset (Set (OnePoint ℂ)) := s.image compOf
    have h𝒰_fc : ∀ U ∈ 𝒰, IsFatouComponent E f U := fun U hU ↦ by
      obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hU; exact ⟨x, hKF (hsK x hxs), rfl⟩
    have h𝒰_disj : ∀ U₁ ∈ 𝒰, ∀ U₂ ∈ 𝒰, U₁ ≠ U₂ → Disjoint U₁ U₂ := fun U₁ h1 U₂ h2 hne_U ↦ by
      obtain ⟨z₁, _, rfl⟩ := h𝒰_fc U₁ h1; obtain ⟨z₂, _, rfl⟩ := h𝒰_fc U₂ h2
      exact disjoint_left.mpr fun y hy1 hy2 ↦ hne_U
        ((connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm)
    have hunion_info : IsOpen (⋃ U ∈ 𝒰, U) ∧ IsPreconnected (⋃ U ∈ 𝒰, U)ᶜ := by
      revert h𝒰_fc h𝒰_disj
      refine Finset.induction_on 𝒰 (fun _ _ ↦ by simp [isPreconnected_univ_onePoint]) ?_
      intro U₀ S hU₀_notS ih hfc hdisj_all
      obtain ⟨hS_open, hSc_pre⟩ := ih (fun U hU ↦ hfc U (Finset.mem_insert_of_mem hU))
        fun U₁ h1 U₂ h2 hne' ↦ hdisj_all U₁ (Finset.mem_insert_of_mem h1)
          U₂ (Finset.mem_insert_of_mem h2) hne'
      have hU₀_fc : IsFatouComponent E f U₀ := hfc U₀ (Finset.mem_insert_self U₀ S)
      have hU₀_proper : U₀ ≠ Set.univ := fun huniv ↦ by
        obtain ⟨q, hqJ⟩ := hJ; exact hqJ (hU₀_fc.subset_sphereFatouSet (huniv ▸ mem_univ q))
      have hdisj_SU₀ : Disjoint (⋃ U ∈ S, U) U₀ := disjoint_left.mpr fun y hyS hyU₀ ↦ by
        obtain ⟨U, hUS, hyU⟩ := mem_iUnion₂.mp hyS
        exact disjoint_left.mp (hdisj_all U (Finset.mem_insert_of_mem hUS)
          U₀ (Finset.mem_insert_self U₀ S) fun heq ↦ hU₀_notS (heq ▸ hUS)) hyU hyU₀
      rw [Finset.set_biUnion_insert, union_comm U₀]
      exact ⟨hS_open.union hU₀_fc.isOpen,
        isPreconnected_compl_union_of_isSimplyConnected_onePoint hS_open hSc_pre hU₀_fc.isOpen
          hU₀_fc.isConnected hU₀_proper (hall U₀ hU₀_fc) hdisj_SU₀⟩
    let M : Set (OnePoint ℂ) := (⋃ U ∈ 𝒰, U)ᶜ
    have hM_cov : M ⊆ O₁ ∪ O₂ := fun x hxM ↦ by_contra fun hxO ↦ by
      obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs_cov hxO)
      exact hxM (mem_iUnion₂.mpr ⟨compOf y, Finset.mem_image_of_mem compOf hys, hxy⟩)
    have hJM : sphereJuliaSet E f ⊆ M := fun x hxJ hxU ↦ by
      obtain ⟨U, hU𝒰, hx_in⟩ := mem_iUnion₂.mp hxU
      exact hxJ ((h𝒰_fc U hU𝒰).subset_sphereFatouSet hx_in)
    obtain ⟨w, _, hw1, hw2⟩ := hunion_info.2 O₁ O₂ hO₁ hO₂ hM_cov
      ⟨x₁, hJM hx₁J, hJ₁O₁ ⟨hx₁J, hx₁C₁⟩⟩ ⟨x₂, hJM hx₂J, hJ₂O₂ ⟨hx₂J, hx₂C₂⟩⟩
    exact disjoint_left.mp hO₁₂_disj hw1 hw2

end JuliaConnectivity

/-! ### Section 4: Base-Case & Sharpness Witnesses for Sullivan's Theorem -/

section SullivanWitnesses

private noncomputable def invMatGL2 : GL (Fin 2) ℂ :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  Matrix.GeneralLinearGroup.mkOfDetNeZero M (by simp [M, Matrix.det_fin_two])

private noncomputable def invHomeomorphOnePoint : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Homeomorph.smul invMatGL2

private lemma invHomeomorphOnePoint_infty :
    invHomeomorphOnePoint (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  change invMatGL2 • (∞ : OnePoint ℂ) = _
  rw [OnePoint.smul_infty_eq_ite]; simp [invMatGL2, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private lemma invHomeomorphOnePoint_zero :
    invHomeomorphOnePoint ((0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  change invMatGL2 • ((0 : ℂ) : OnePoint ℂ) = _
  rw [OnePoint.smul_some_eq_ite]; simp [invMatGL2, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private lemma invHomeomorphOnePoint_coe_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    invHomeomorphOnePoint (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  change invMatGL2 • (z : OnePoint ℂ) = _
  rw [OnePoint.smul_some_eq_ite]; simp [invMatGL2, Matrix.GeneralLinearGroup.mkOfDetNeZero, hz]

private lemma sqSphere_comp_invHomeomorphOnePoint (x : OnePoint ℂ) :
    sqSphere (invHomeomorphOnePoint x) = invHomeomorphOnePoint (sqSphere x) := by
  induction x using OnePoint.rec with
  | infty => simp [invHomeomorphOnePoint_infty]
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp [invHomeomorphOnePoint_zero]
    · rw [invHomeomorphOnePoint_coe_of_ne_zero hz, sqSphere_coe, sqSphere_coe,
        invHomeomorphOnePoint_coe_of_ne_zero (pow_ne_zero 2 hz), inv_pow]

private lemma image_invHomeomorphOnePoint_unitBall :
    invHomeomorphOnePoint '' (OnePoint.some '' Metric.ball (0 : ℂ) 1) =
      (OnePoint.some '' Metric.closedBall (0 : ℂ) 1)ᶜ := by
  ext x; induction x using OnePoint.rec with
  | infty =>
    simp only [mem_image, mem_compl_iff, OnePoint.coe_ne_infty, and_false, exists_false,
      not_false_eq_true, iff_true]
    exact ⟨((0 : ℂ) : OnePoint ℂ), ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩,
      invHomeomorphOnePoint_zero⟩
  | coe w =>
    simp only [mem_image, mem_compl_iff, OnePoint.coe_injective.mem_set_image]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzw⟩
      by_cases hz0 : z = 0
      · subst hz0; rw [invHomeomorphOnePoint_zero] at hzw
        exact absurd hzw.symm (OnePoint.coe_ne_infty w)
      · rw [invHomeomorphOnePoint_coe_of_ne_zero hz0] at hzw
        rw [Metric.mem_closedBall, dist_zero_right, ← OnePoint.coe_injective hzw, norm_inv]
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact not_le.mpr ((one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      refine ⟨((w⁻¹ : ℂ) : OnePoint ℂ), ⟨w⁻¹, ?_, rfl⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ hw
      · rw [invHomeomorphOnePoint_coe_of_ne_zero (inv_ne_zero hw0), inv_inv]

/-- **Sullivan base case 1 (`Dynamics.sqSphere`)**: every Fatou component of `sqSphere` is
$1$-periodic (`k = 0`, `p = 1`). -/
theorem sqSphere_forall_fatouComponent_periodic :
    ∀ U, IsFatouComponent ∅ sqSphere U →
      IsPeriodicFatouComponent ∅ sqSphere (sqSphere^[0] '' U) 1 := by
  intro U hU
  rw [show sqSphere^[0] '' U = U by simp]
  refine IsInvariantFatouComponent.isPeriodicFatouComponent_one ⟨hU, ?_⟩
  obtain ⟨z, hzF, rfl⟩ := hU
  let B₁ : Set (OnePoint ℂ) := OnePoint.some '' Metric.ball (0 : ℂ) 1
  let B₂ : Set (OnePoint ℂ) := (OnePoint.some '' Metric.closedBall (0 : ℂ) 1)ᶜ
  have hF_eq : sphereFatouSet ∅ sqSphere = B₁ ∪ B₂ := PaperLib.Dynamics.sphereFatouSet_sqSphere
  have hB₁_open : IsOpen B₁ := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hB₂_open : IsOpen B₂ :=
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hdisj : Disjoint B₁ B₂ := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨w, hw, rfl⟩ hx2
    exact hx2 ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
  have hB₁_pre : IsPreconnected B₁ :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image OnePoint.some OnePoint.continuous_coe.continuousOn
  have hB₂_pre : IsPreconnected B₂ := by
    rw [show B₂ = invHomeomorphOnePoint '' B₁ from image_invHomeomorphOnePoint_unitBall.symm]
    exact hB₁_pre.image invHomeomorphOnePoint invHomeomorphOnePoint.continuous.continuousOn
  rcases hF_eq ▸ hzF with hz1 | hz2
  · rw [Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_left_of_subset_union hB₁_open hB₂_open hdisj
        (hF_eq ▸ connectedComponentIn_subset _ _) ⟨z, mem_connectedComponentIn hzF, hz1⟩)
      (hB₁_pre.subset_connectedComponentIn hz1 (hF_eq ▸ subset_union_left))]
    exact isAttractingBasin_sqSphere_unitBall.1.2
  · rw [Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_left_of_subset_union hB₂_open hB₁_open hdisj.symm
        (union_comm B₁ B₂ ▸ hF_eq ▸ connectedComponentIn_subset _ _)
        ⟨z, mem_connectedComponentIn hzF, hz2⟩)
      (hB₂_pre.subset_connectedComponentIn hz2 (hF_eq ▸ subset_union_right))]
    intro x hx
    rw [show B₂ = invHomeomorphOnePoint '' B₁ from image_invHomeomorphOnePoint_unitBall.symm]
      at hx ⊢
    obtain ⟨y, hyB₁, rfl⟩ := hx; rw [sqSphere_comp_invHomeomorphOnePoint]
    exact ⟨sqSphere y, isAttractingBasin_sqSphere_unitBall.1.2 hyB₁, rfl⟩

/-- Every globally holomorphic class-$\mathbb{K}$ map (`IsClassK ∅ f`) maps each Fatou component
onto a Fatou component. -/
theorem IsClassK.isFatouComponent_image {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)}
    (hf : IsClassK ∅ f) (hU : IsFatouComponent ∅ f U) : IsFatouComponent ∅ f (f '' U) := by
  obtain ⟨z₀, hz₀U⟩ := hU.nonempty
  have hf_cont : Continuous f := continuousOn_univ.mp (by simpa using hf.continuousOn)
  have hf_open : IsOpenMap f := fun V hV ↦ hf.isOpen_image hV (by simp)
  have hfz₀F : f z₀ ∈ sphereFatouSet ∅ f :=
    hf.mapsTo_sphereFatouSet (hU.subset_sphereFatouSet hz₀U)
  let W : Set (OnePoint ℂ) := connectedComponentIn (sphereFatouSet ∅ f) (f z₀)
  refine ⟨f z₀, hfz₀F, Subset.antisymm ?_ ?_⟩
  · exact (hU.isConnected.isPreconnected.image f hf_cont.continuousOn).subset_connectedComponentIn
      ⟨z₀, hz₀U, rfl⟩ (image_subset_iff.mpr fun _ hx ↦
        hf.mapsTo_sphereFatouSet (hU.subset_sphereFatouSet hx))
  · have hcl : closure (f '' U) ⊆ f '' closure U ∪ ∅ := by
      rw [union_empty]
      exact closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image hf_cont).isClosed
    have hfr : frontier (f '' U) ⊆ sphereJuliaSet ∅ f := by
      refine (TauCeti.frontier_image_subset_of_closure_subset hf_open hcl).trans ?_
      rw [union_empty]; rintro _ ⟨x, hx_fr, rfl⟩
      exact hf.mapsTo_sphereJuliaSet_inter_compl ⟨hU.frontier_subset_sphereJuliaSet hx_fr, by simp⟩
    have hW_pre : IsPreconnected W := isPreconnected_connectedComponentIn
    by_contra hnot
    obtain ⟨p, hpW, hpfr⟩ := hW_pre.inter_frontier_nonempty (V := f '' U)
      ⟨f z₀, mem_connectedComponentIn hfz₀F, ⟨z₀, hz₀U, rfl⟩⟩ (nonempty_of_not_subset hnot)
    exact hfr hpfr (connectedComponentIn_subset _ _ hpW)

/-- **Sullivan base case 2 (orbits converging to a periodic Fatou point)**. -/
theorem exists_isPeriodicFatouComponent_of_tendsto_periodicPt {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {p : ℕ}
    (hmap : ∀ V, IsFatouComponent E f V → IsFatouComponent E f (f '' V))
    (hU : IsFatouComponent E f U) (hp : 0 < p)
    (horb : ∃ z ∈ U, ∃ ζ ∈ sphereFatouSet E f,
      Function.IsPeriodicPt f p ζ ∧ Tendsto (fun n ↦ f^[n] z) atTop (𝓝 ζ)) :
    ∃ k : ℕ, IsPeriodicFatouComponent E f (f^[k] '' U) p := by
  have hiter_fc : ∀ (n : ℕ) {V : Set (OnePoint ℂ)},
      IsFatouComponent E f V → IsFatouComponent E f (f^[n] '' V) := fun n ↦ by
    induction n with
    | zero => intro V hV; simpa using hV
    | succ n ih => intro V hV; rw [Function.iterate_succ', Set.image_comp]; exact hmap _ (ih hV)
  obtain ⟨z, hzU, ζ, hζF, hper, htend⟩ := horb
  let W : Set (OnePoint ℂ) := connectedComponentIn (sphereFatouSet E f) ζ
  have hW : IsFatouComponent E f W := ⟨ζ, hζF, rfl⟩
  obtain ⟨k, hkW⟩ := (htend.eventually (hW.isOpen.mem_nhds (mem_connectedComponentIn hζF))).exists
  have hkW' : f^[k] z ∈ connectedComponentIn (sphereFatouSet E f) ζ := hkW
  have hUk : IsFatouComponent E f (f^[k] '' U) := hiter_fc k hU
  have hUk_eq_W : f^[k] '' U = W := by
    obtain ⟨w, _, heq⟩ := hUk
    have hmem : f^[k] z ∈ connectedComponentIn (sphereFatouSet E f) w :=
      heq ▸ mem_image_of_mem (f^[k]) hzU
    exact heq.trans ((connectedComponentIn_eq hmem).trans (connectedComponentIn_eq hkW').symm)
  refine ⟨k, hp, hUk, ?_⟩
  rw [hUk_eq_W]
  obtain ⟨w, _, heq⟩ := hiter_fc p hW
  have hζ_in : ζ ∈ connectedComponentIn (sphereFatouSet E f) w :=
    heq ▸ ⟨ζ, mem_connectedComponentIn hζF, hper.eq⟩
  have hWp_eq_W : f^[p] '' W = W := heq.trans (connectedComponentIn_eq hζ_in)
  exact fun x hx ↦ hWp_eq_W ▸ mem_image_of_mem (f^[p]) hx

/-- Specialization of `Dynamics.exists_isPeriodicFatouComponent_of_tendsto_periodicPt` to globally
holomorphic class-$\mathbb{K}$ maps (`IsClassK ∅ f`). -/
theorem IsClassK.exists_isPeriodicFatouComponent_of_tendsto_periodicPt
    {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {p : ℕ} (hf : IsClassK ∅ f)
    (hU : IsFatouComponent ∅ f U) (hp : 0 < p)
    (horb : ∃ z ∈ U, ∃ ζ ∈ sphereFatouSet ∅ f,
      Function.IsPeriodicPt f p ζ ∧ Tendsto (fun n ↦ f^[n] z) atTop (𝓝 ζ)) :
    ∃ k : ℕ, IsPeriodicFatouComponent ∅ f (f^[k] '' U) p :=
  Dynamics.exists_isPeriodicFatouComponent_of_tendsto_periodicPt
    (fun _ ↦ hf.isFatouComponent_image) hU hp horb

/-! #### Explicit Continuous Wandering-Domain Sharpness Construction -/

section WanderingCounterexample

private noncomputable def wanderCenter (k : ℕ) : ℂ := (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ)

private noncomputable def wanderRadius (k : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ (k + 2)

private noncomputable def wanderInner (z : ℂ) : ℂ := (4 : ℂ)⁻¹ * z

private noncomputable def wanderOuter (z : ℂ) : ℂ := ((2 * ‖z‖ : ℝ) : ℂ) * Complex.I

private noncomputable def wanderPiece (k : ℕ) (z : ℂ) : ℂ :=
  (2 - max 1 (‖z - wanderCenter k‖ / wanderRadius k)) • wanderInner z +
    (max 1 (‖z - wanderCenter k‖ / wanderRadius k) - 1) • wanderOuter z

private noncomputable def wanderPlane (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ k : ℕ, z ∈ Metric.ball (wanderCenter k) (2 * wanderRadius k)
    then wanderPiece (Nat.find h) z else wanderOuter z

private noncomputable def wanderSphere : OnePoint ℂ → OnePoint ℂ := onePointExtend wanderPlane

@[simp] private lemma wanderSphere_coe (z : ℂ) :
    wanderSphere (z : OnePoint ℂ) = (wanderPlane z : OnePoint ℂ) := rfl

@[simp] private lemma wanderSphere_infty : wanderSphere ∞ = ∞ := rfl

private lemma wanderRadius_pos (k : ℕ) : 0 < wanderRadius k := by dsimp [wanderRadius]; positivity

private lemma wanderRadius_eq (k : ℕ) : wanderRadius k = (1 / 16 : ℝ) * (4 : ℝ)⁻¹ ^ k := by
  dsimp [wanderRadius]; ring

private lemma bounds_of_mem_closedBall_wander {k : ℕ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (wanderCenter k) (2 * wanderRadius k)) :
    (7 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ k ≤ z.re ∧ z.re ≤ (9 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ k ∧
      |z.im| ≤ (1 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ k ∧
      (7 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ k ≤ ‖z‖ ∧ ‖z‖ ≤ (9 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ k := by
  rw [Metric.mem_closedBall, dist_eq_norm, wanderRadius_eq] at hz
  have hc_re : (wanderCenter k).re = (4 : ℝ)⁻¹ ^ k := Complex.ofReal_re _
  have hc_im : (wanderCenter k).im = 0 := Complex.ofReal_im _
  have hc_norm : ‖wanderCenter k‖ = (4 : ℝ)⁻¹ ^ k := by
    dsimp [wanderCenter]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hre := abs_le.mp ((by simpa [hc_re] using Complex.abs_re_le_norm (z - wanderCenter k) :
    |z.re - (4 : ℝ)⁻¹ ^ k| ≤ ‖z - wanderCenter k‖).trans hz)
  have him : |z.im| ≤ 2 * (1 / 16 * (4 : ℝ)⁻¹ ^ k) :=
    (by simpa [hc_im] using Complex.abs_im_le_norm (z - wanderCenter k) :
      |z.im| ≤ ‖z - wanderCenter k‖).trans hz
  have hlo : ‖wanderCenter k‖ ≤ ‖z‖ + ‖z - wanderCenter k‖ := by
    calc ‖wanderCenter k‖ = ‖z + (wanderCenter k - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖wanderCenter k - z‖ := norm_add_le _ _
      _ = ‖z‖ + ‖z - wanderCenter k‖ := by rw [norm_sub_rev]
  have hhi : ‖z‖ ≤ ‖wanderCenter k‖ + ‖z - wanderCenter k‖ := by
    calc ‖z‖ = ‖wanderCenter k + (z - wanderCenter k)‖ := by ring_nf
      _ ≤ ‖wanderCenter k‖ + ‖z - wanderCenter k‖ := norm_add_le _ _
  rw [hc_norm] at hlo hhi
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma pairwise_disjoint_closedBall_wander :
    Pairwise (Disjoint on fun k : ℕ ↦
      Metric.closedBall (wanderCenter k) (2 * wanderRadius k)) := by
  have aux : ∀ {i j : ℕ}, i < j → Disjoint
      (Metric.closedBall (wanderCenter i) (2 * wanderRadius i))
      (Metric.closedBall (wanderCenter j) (2 * wanderRadius j)) := by
    intro i j hij
    refine disjoint_left.mpr fun z hzi hzj ↦ ?_
    have hi := (bounds_of_mem_closedBall_wander hzi).2.2.2.1
    have hj := (bounds_of_mem_closedBall_wander hzj).2.2.2.2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hpow : (4 : ℝ)⁻¹ ^ (i + d + 1) ≤ (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ i := by
      rw [show (4 : ℝ)⁻¹ ^ (i + d + 1) = (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ i * (4 : ℝ)⁻¹ ^ d by ring]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    have hpos : 0 < (4 : ℝ)⁻¹ ^ i := by positivity
    nlinarith
  exact fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim aux fun hgt ↦ (aux hgt).symm

private lemma wanderPlane_eq_piece_of_mem_ball {k : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball (wanderCenter k) (2 * wanderRadius k)) :
    wanderPlane z = wanderPiece k z := by
  classical
  unfold wanderPlane; split_ifs with hex
  · congr 1; by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_closedBall_wander hne)
      (Metric.ball_subset_closedBall (Nat.find_spec hex)) (Metric.ball_subset_closedBall hz)
  · exact absurd ⟨k, hz⟩ hex

private lemma wanderPlane_eq_outer_of_forall_notMem {z : ℂ}
    (hz : ∀ k : ℕ, z ∉ Metric.ball (wanderCenter k) (2 * wanderRadius k)) :
    wanderPlane z = wanderOuter z := by
  classical
  unfold wanderPlane; split_ifs with hex
  · obtain ⟨k, hk⟩ := hex; exact absurd hk (hz k)
  · rfl

private lemma wanderPiece_eq_outer_of_mem_sphere {k : ℕ} {z : ℂ}
    (hz : z ∈ Metric.sphere (wanderCenter k) (2 * wanderRadius k)) :
    wanderPiece k z = wanderOuter z := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hdiv : ‖z - wanderCenter k‖ / wanderRadius k = 2 := by
    rw [hz]; field_simp [(wanderRadius_pos k).ne']
  unfold wanderPiece; rw [hdiv]; norm_num

private lemma wanderPlane_eq_piece_of_mem_closedBall {k : ℕ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (wanderCenter k) (2 * wanderRadius k)) :
    wanderPlane z = wanderPiece k z := by
  rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hz) with hlt | heq
  · exact wanderPlane_eq_piece_of_mem_ball hlt
  · have hnot : ∀ j : ℕ, z ∉ Metric.ball (wanderCenter j) (2 * wanderRadius j) := fun j hj ↦
      (eq_or_ne j k).elim (fun hjk ↦ (Metric.mem_ball.mp (hjk ▸ hj)).ne heq) fun hjk ↦
        disjoint_left.mp (pairwise_disjoint_closedBall_wander hjk)
          (Metric.ball_subset_closedBall hj) hz
    rw [wanderPlane_eq_outer_of_forall_notMem hnot,
      wanderPiece_eq_outer_of_mem_sphere (Metric.mem_sphere.mpr heq)]

private lemma wanderPlane_eq_inner_of_mem_ball {k : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball (wanderCenter k) (wanderRadius k)) :
    wanderPlane z = wanderInner z := by
  have hz2 : z ∈ Metric.ball (wanderCenter k) (2 * wanderRadius k) :=
    Metric.ball_subset_ball (by linarith [wanderRadius_pos k]) hz
  rw [wanderPlane_eq_piece_of_mem_ball hz2]
  rw [Metric.mem_ball, dist_eq_norm] at hz
  unfold wanderPiece; rw [max_eq_left ((div_le_one (wanderRadius_pos k)).mpr hz.le)]; norm_num

private lemma norm_wanderPlane_le (z : ℂ) : ‖wanderPlane z‖ ≤ 2 * ‖z‖ := by
  have houter : ‖wanderOuter z‖ = 2 * ‖z‖ := by
    unfold wanderOuter
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  by_cases hex : ∃ k : ℕ, z ∈ Metric.ball (wanderCenter k) (2 * wanderRadius k)
  · obtain ⟨k, hk⟩ := hex; rw [wanderPlane_eq_piece_of_mem_ball hk]
    have hkn : ‖z - wanderCenter k‖ ≤ 2 * wanderRadius k := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hk).le
    let s : ℝ := max 1 (‖z - wanderCenter k‖ / wanderRadius k)
    have hs1 : 1 ≤ s := le_max_left _ _
    have hs2 : s ≤ 2 := max_le (by norm_num) ((div_le_iff₀ (wanderRadius_pos k)).mpr hkn)
    have hinner : ‖wanderInner z‖ ≤ 2 * ‖z‖ := by
      unfold wanderInner
      rw [norm_mul, show ‖(4 : ℂ)⁻¹‖ = (1 / 4 : ℝ) by norm_num]; linarith [norm_nonneg z]
    unfold wanderPiece; change ‖(2 - s) • wanderInner z + (s - 1) • wanderOuter z‖ ≤ 2 * ‖z‖
    calc ‖(2 - s) • wanderInner z + (s - 1) • wanderOuter z‖
        ≤ ‖(2 - s) • wanderInner z‖ + ‖(s - 1) • wanderOuter z‖ := norm_add_le _ _
      _ = (2 - s) * ‖wanderInner z‖ + (s - 1) * ‖wanderOuter z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ ≤ (2 - s) * (2 * ‖z‖) + (s - 1) * (2 * ‖z‖) := by rw [houter]; nlinarith
      _ = 2 * ‖z‖ := by ring
  · push Not at hex; rw [wanderPlane_eq_outer_of_forall_notMem hex, houter]

private lemma continuous_wanderPlane : Continuous wanderPlane := by
  classical
  have hc_piece : ∀ k : ℕ, Continuous (wanderPiece k) := fun k ↦ by
    unfold wanderPiece wanderInner wanderOuter; fun_prop (disch := exact (wanderRadius_pos k).ne')
  have hc_outer : Continuous wanderOuter := by unfold wanderOuter; fun_prop
  rw [continuous_iff_continuousAt]; intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / 3, by positivity, fun z hz ↦ ?_⟩
    have h0 : wanderPlane 0 = 0 := by
      rw [wanderPlane_eq_outer_of_forall_notMem]; · simp [wanderOuter]
      intro k hk
      have hb := (bounds_of_mem_closedBall_wander (Metric.ball_subset_closedBall hk)).2.2.2.1
      rw [norm_zero] at hb; linarith [show (0 : ℝ) < (7 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ k by positivity]
    rw [h0, dist_zero_right]; rw [dist_zero_right] at hz; linarith [norm_wanderPlane_le z]
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹) (by norm_num : (4 : ℝ)⁻¹ < 1)).eventually
      (gt_mem_nhds (by positivity : 0 < (‖z₀‖ / 2) * (8 / 9))))
    let O : Set ℂ := {z : ℂ | ‖z₀‖ / 2 < ‖z‖}
    have hO_open : IsOpen O := isOpen_lt continuous_const continuous_norm
    have hz₀O : z₀ ∈ O := half_lt_self (norm_pos_iff.mpr hz₀)
    have hO_miss : ∀ k ≥ N, ∀ z ∈ O,
        z ∉ Metric.closedBall (wanderCenter k) (2 * wanderRadius k) := fun k hk z hzO hzk ↦ by
      have hb := (bounds_of_mem_closedBall_wander hzk).2.2.2.2
      have hkN : (4 : ℝ)⁻¹ ^ k < (‖z₀‖ / 2) * (8 / 9) := hN k hk
      change ‖z₀‖ / 2 < ‖z‖ at hzO; linarith
    by_cases hex : ∃ k < N, z₀ ∈ Metric.closedBall (wanderCenter k) (2 * wanderRadius k)
    · obtain ⟨k₀, _, hzk₀⟩ := hex
      let S : Finset ℕ := (Finset.range N).erase k₀
      let O' : Set ℂ := O \ ⋃ k ∈ S, Metric.closedBall (wanderCenter k) (2 * wanderRadius k)
      have hO'_open : IsOpen O' := hO_open.sdiff
        (S.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall)
      have hz₀O' : z₀ ∈ O' := ⟨hz₀O, fun hmem ↦ by
        obtain ⟨k, hkS, hzk⟩ := mem_iUnion₂.mp hmem
        exact disjoint_left.mp (pairwise_disjoint_closedBall_wander
          (Finset.ne_of_mem_erase hkS)) hzk hzk₀⟩
      have hg_cont : Continuous ((Metric.closedBall (wanderCenter k₀)
          (2 * wanderRadius k₀)).piecewise (wanderPiece k₀) wanderOuter) :=
        (hc_piece k₀).piecewise (fun z hz ↦ wanderPiece_eq_outer_of_mem_sphere
          (Metric.mem_sphere.mpr (le_antisymm (Metric.isClosed_closedBall.closure_subset hz.1)
            (not_lt.mp fun hlt ↦ hz.2 (ball_subset_interior_closedBall hlt))))) hc_outer
      refine hg_cont.continuousAt.congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [hO'_open.mem_nhds hz₀O'] with z hz
      by_cases hzk : z ∈ Metric.closedBall (wanderCenter k₀) (2 * wanderRadius k₀)
      · rw [wanderPlane_eq_piece_of_mem_closedBall hzk, Set.piecewise_eq_of_mem _ _ _ hzk]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hzk]
        refine wanderPlane_eq_outer_of_forall_notMem fun j hj ↦ ?_
        by_cases hjN : N ≤ j
        · exact hO_miss j hjN z hz.1 (Metric.ball_subset_closedBall hj)
        · exact (eq_or_ne j k₀).elim (fun hjk ↦ hzk (Metric.ball_subset_closedBall (hjk ▸ hj)))
            fun hjk ↦ hz.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr
              ⟨hjk, Finset.mem_range.mpr (not_le.mp hjN)⟩, Metric.ball_subset_closedBall hj⟩)
    · push Not at hex
      let O' : Set ℂ :=
        O \ ⋃ k ∈ Finset.range N, Metric.closedBall (wanderCenter k) (2 * wanderRadius k)
      have hO'_open : IsOpen O' := hO_open.sdiff
        ((Finset.range N).finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall)
      have hz₀O' : z₀ ∈ O' := ⟨hz₀O, fun hmem ↦ by
        obtain ⟨k, hkR, hzk⟩ := mem_iUnion₂.mp hmem; exact hex k (Finset.mem_range.mp hkR) hzk⟩
      refine hc_outer.continuousAt.congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [hO'_open.mem_nhds hz₀O'] with z hz
      exact wanderPlane_eq_outer_of_forall_notMem fun j hj ↦
        (le_or_gt N j).elim (fun hjN ↦ hO_miss j hjN z hz.1 (Metric.ball_subset_closedBall hj))
          fun hjlt ↦ hz.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjlt,
            Metric.ball_subset_closedBall hj⟩)

private lemma continuous_wanderSphere : Continuous wanderSphere := by
  rw [continuous_iff_continuousAt]; intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, wanderSphere_infty, tendsto_def]; intro V hV
    rw [OnePoint.hasBasis_nhds_infty.mem_iff] at hV
    obtain ⟨K, ⟨_, hK_cpt⟩, hK_sub⟩ := hV
    obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
    let K' : Set ℂ := Metric.closedBall (0 : ℂ) (max R 2)
    refine mem_map.mpr (Filter.mem_of_superset (OnePoint.hasBasis_nhds_infty.mem_of_mem
      (i := K') ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩) ?_)
    rintro _ (⟨z, hzK', rfl⟩ | rfl)
    · change wanderSphere (z : OnePoint ℂ) ∈ V; rw [wanderSphere_coe]
      have hznorm : max R 2 < ‖z‖ := by
        simpa [K', Metric.mem_closedBall, dist_zero_right] using hzK'
      have hz_miss : ∀ j : ℕ, z ∉ Metric.ball (wanderCenter j) (2 * wanderRadius j) := fun j hj ↦ by
        have hb := (bounds_of_mem_closedBall_wander (Metric.ball_subset_closedBall hj)).2.2.2.2
        have hpow : (4 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith [le_max_right R 2]
      have hwnorm : ‖wanderPlane z‖ = 2 * ‖z‖ := by
        rw [wanderPlane_eq_outer_of_forall_notMem hz_miss]; unfold wanderOuter
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      refine hK_sub (Or.inl ⟨wanderPlane z, fun hwK ↦ ?_, rfl⟩)
      have hwR : ‖wanderPlane z‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hwK
      linarith [le_max_left R 2, le_max_right R 2]
    · change wanderSphere ∞ ∈ V; rw [wanderSphere_infty]; exact hK_sub (Or.inr rfl)
  | coe z₀ =>
    have hev : wanderSphere =ᶠ[𝓝 (z₀ : OnePoint ℂ)]
        (fun u : ℂ ↦ (wanderPlane u : OnePoint ℂ)) ∘ OnePoint.affineChart := by
      filter_upwards [OnePoint.isClosed_infty.isOpen_compl.mem_nhds
        (OnePoint.coe_ne_infty z₀)] with y hy
      induction y using OnePoint.rec with | infty => exact absurd rfl hy | coe u => simp
    exact ((OnePoint.continuous_coe.comp continuous_wanderPlane).continuousAt.comp
      (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (Or.inl rfl) (by simp)).continuousAt).congr hev.symm

private lemma wanderSphere_iterate_coe (n : ℕ) (z : ℂ) :
    wanderSphere^[n] (z : OnePoint ℂ) = (wanderPlane^[n] z : OnePoint ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, wanderSphere_coe, Function.iterate_succ_apply']

private lemma wanderSphere_iterate_infty (n : ℕ) :
    wanderSphere^[n] (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, wanderSphere_infty]

private lemma wanderPlane_iterate_mem_ball {n : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball (wanderCenter 0) (wanderRadius 0)) :
    wanderPlane^[n] z ∈ Metric.ball (wanderCenter n) (wanderRadius n) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply', wanderPlane_eq_inner_of_mem_ball ih,
      Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at ih
    have hc : wanderCenter (n + 1) = (4 : ℂ)⁻¹ * wanderCenter n := by
      dsimp [wanderCenter]; push_cast; ring
    unfold wanderInner
    rw [hc, ← mul_sub, norm_mul, show ‖(4 : ℂ)⁻¹‖ = (1 / 4 : ℝ) by norm_num]
    have hr : wanderRadius (n + 1) = (1 / 4 : ℝ) * wanderRadius n := by dsimp [wanderRadius]; ring
    linarith

private lemma ball_zero_subset_sphereFatouSet_wanderSphere :
    OnePoint.some '' Metric.ball (wanderCenter 0) (wanderRadius 0) ⊆
      sphereFatouSet ∅ wanderSphere := by
  let B : Set (OnePoint ℂ) := OnePoint.some '' Metric.ball (wanderCenter 0) (wanderRadius 0)
  refine subset_sphereFatouSet_of_isNormalIterateOn
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball) ⟨by simp, fun _ ↦ by simp, ?_⟩
  rintro _ ⟨z₀, hz₀, rfl⟩ W hW
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.mp hW
  have hc0 : ContinuousAt (fun z : ℂ ↦ riemannSphereEquiv (z : OnePoint ℂ)) 0 :=
    riemannSphereEquiv.continuous.continuousAt.comp OnePoint.continuous_coe.continuousAt
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hc0 (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹) (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul
    (17 / 16 : ℝ)).eventually (by simpa using gt_mem_nhds hη))
  have hfin : ∀ᶠ x in 𝓝[B] (z₀ : OnePoint ℂ), ∀ m ∈ Finset.range N,
      dist (riemannSphereEquiv (wanderSphere^[m] (z₀ : OnePoint ℂ)))
        (riemannSphereEquiv (wanderSphere^[m] x)) < ε :=
    mem_nhdsWithin_of_mem_nhds ((Filter.eventually_all_finset (Finset.range N)).mpr fun m _ ↦ by
      have hc : ContinuousAt (fun x : OnePoint ℂ ↦
          dist (riemannSphereEquiv (wanderSphere^[m] (z₀ : OnePoint ℂ)))
            (riemannSphereEquiv (wanderSphere^[m] x))) (z₀ : OnePoint ℂ) :=
        continuousAt_const.dist (riemannSphereEquiv.continuous.continuousAt.comp
          (continuous_wanderSphere.iterate m).continuousAt)
      exact (Metric.tendsto_nhds.mp (by simpa using hc.tendsto) ε hε).mono fun x hx ↦ by
        simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hx)
  filter_upwards [hfin, self_mem_nhdsWithin] with x hx_fin hxB n
  refine hεW ?_
  by_cases hn : n < N
  · exact hx_fin n (Finset.mem_range.mpr hn)
  · obtain ⟨z, hz, rfl⟩ := hxB
    have hpt : ∀ w ∈ Metric.ball (wanderCenter 0) (wanderRadius 0),
        dist (riemannSphereEquiv (wanderSphere^[n] (w : OnePoint ℂ)))
          (riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ)) < ε / 2 := fun w hw ↦ by
      rw [wanderSphere_iterate_coe]; refine hη_ball ?_
      have hwn := wanderPlane_iterate_mem_ball (n := n) hw
      rw [Metric.mem_ball, dist_eq_norm, wanderRadius_eq] at hwn
      have hc_norm : ‖wanderCenter n‖ = (4 : ℝ)⁻¹ ^ n := by
        dsimp [wanderCenter]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htri : ‖wanderPlane^[n] w‖ ≤
          ‖wanderCenter n‖ + ‖wanderPlane^[n] w - wanderCenter n‖ := by
        calc ‖wanderPlane^[n] w‖ = ‖wanderCenter n + (wanderPlane^[n] w - wanderCenter n)‖ := by
              ring_nf
          _ ≤ ‖wanderCenter n‖ + ‖wanderPlane^[n] w - wanderCenter n‖ := norm_add_le _ _
      rw [hc_norm] at htri
      have hNn : (17 / 16 : ℝ) * (4 : ℝ)⁻¹ ^ n < η := hN n (not_lt.mp hn)
      rw [dist_zero_right]; linarith
    calc dist (riemannSphereEquiv (wanderSphere^[n] (z₀ : OnePoint ℂ)))
          (riemannSphereEquiv (wanderSphere^[n] (z : OnePoint ℂ)))
        ≤ dist (riemannSphereEquiv (wanderSphere^[n] (z₀ : OnePoint ℂ)))
            (riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ)) +
          dist (riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ))
            (riemannSphereEquiv (wanderSphere^[n] (z : OnePoint ℂ))) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_comm (riemannSphereEquiv ((0 : ℂ) : OnePoint ℂ))]
          exact add_lt_add (hpt z₀ hz₀) (hpt z hz)
      _ = ε := add_halves ε

private lemma tendsto_wanderSphere_infty_of_forall_notMem {w : ℂ} (hw0 : w ≠ 0)
    (hw : ∀ j : ℕ, w ∉ Metric.ball (wanderCenter j) (2 * wanderRadius j)) :
    Tendsto (fun n : ℕ ↦ wanderSphere^[n] (w : OnePoint ℂ)) atTop (𝓝 ∞) := by
  have hiter : ∀ m : ℕ,
      wanderPlane^[m + 1] w = (((2 : ℝ) ^ (m + 1) * ‖w‖ : ℝ) : ℂ) * Complex.I := fun m ↦ by
    induction m with
    | zero => simp [wanderPlane_eq_outer_of_forall_notMem hw, wanderOuter]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, wanderPlane_eq_outer_of_forall_notMem]
      · unfold wanderOuter
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (m + 1) * ‖w‖)]; push_cast; ring
      · intro j hj
        have hb := (bounds_of_mem_closedBall_wander (Metric.ball_subset_closedBall hj)).1
        have hre0 : ((((2 : ℝ) ^ (m + 1) * ‖w‖ : ℝ) : ℂ) * Complex.I).re = 0 := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        linarith [show (0 : ℝ) < (7 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ j by positivity]
  have hnorm_top : Tendsto (fun m : ℕ ↦ ‖wanderPlane^[m + 1] w‖) atTop atTop := by
    have heq : (fun m : ℕ ↦ ‖wanderPlane^[m + 1] w‖) = fun m : ℕ ↦ ‖w‖ * (2 : ℝ) ^ (m + 1) := by
      funext m; rw [hiter m, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; ring
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr hw0)
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
  have h1 : Tendsto (fun m : ℕ ↦ wanderPlane^[m + 1] w) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mp hnorm_top
  have hshift : Tendsto (fun m : ℕ ↦ wanderSphere^[m + 1] (w : OnePoint ℂ)) atTop (𝓝 ∞) := by
    simpa [Function.comp_def, wanderSphere_iterate_coe] using OnePoint.tendsto_coe_infty.comp h1
  exact (tendsto_add_atTop_iff_nat (f := fun n ↦ wanderSphere^[n] (w : OnePoint ℂ)) 1).mp hshift

private lemma wanderPiece_ne_zero_and_notMem_other {k : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball (wanderCenter k) (2 * wanderRadius k)) :
    wanderPiece k z ≠ 0 ∧ ∀ j : ℕ, j ≠ k + 1 →
      wanderPiece k z ∉ Metric.ball (wanderCenter j) (2 * wanderRadius j) := by
  have hb := bounds_of_mem_closedBall_wander (Metric.ball_subset_closedBall hz)
  have hkn : ‖z - wanderCenter k‖ ≤ 2 * wanderRadius k := by
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).le
  let s : ℝ := max 1 (‖z - wanderCenter k‖ / wanderRadius k)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs2 : s ≤ 2 := max_le (by norm_num) ((div_le_iff₀ (wanderRadius_pos k)).mpr hkn)
  have hin_re : (wanderInner z).re = (1 / 4 : ℝ) * z.re := by
    unfold wanderInner; rw [show (4 : ℂ)⁻¹ = ((1 / 4 : ℝ) : ℂ) by norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hin_im : (wanderInner z).im = (1 / 4 : ℝ) * z.im := by
    unfold wanderInner; rw [show (4 : ℂ)⁻¹ = ((1 / 4 : ℝ) : ℂ) by norm_num,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre : (wanderPiece k z).re = (2 - s) * ((1 / 4 : ℝ) * z.re) := by
    unfold wanderPiece wanderOuter
    simp [Complex.add_re, Complex.real_smul, Complex.mul_re, hin_re, s]
  have him : (wanderPiece k z).im = (2 - s) * ((1 / 4 : ℝ) * z.im) + (s - 1) * (2 * ‖z‖) := by
    unfold wanderPiece wanderOuter
    simp [Complex.add_im, Complex.real_smul, Complex.mul_im, hin_im, s]
  have hpos : 0 < (4 : ℝ)⁻¹ ^ k := by positivity
  have hne0 : wanderPiece k z ≠ 0 := by
    rcases le_total s (3 / 2) with hs_lo | hs_hi
    · intro h0; have h0re : (wanderPiece k z).re = 0 := by rw [h0]; simp
      rw [hre] at h0re; nlinarith [hb.1]
    · intro h0; have h0im : (wanderPiece k z).im = 0 := by rw [h0]; simp
      rw [him] at h0im; nlinarith [(abs_le.mp hb.2.2.1).1, hb.2.2.2.1]
  refine ⟨hne0, fun j hj hmem ↦ ?_⟩
  have hbj := bounds_of_mem_closedBall_wander (Metric.ball_subset_closedBall hmem)
  rcases lt_or_gt_of_ne hj with hj_lt | hj_gt
  · have hpow_jk : (4 : ℝ)⁻¹ ^ k ≤ (4 : ℝ)⁻¹ ^ j := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hj_lt); rw [pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    rw [hre] at *; nlinarith [hb.1, hb.2.1, hbj.1]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj_gt
    have hpow_kj : (4 : ℝ)⁻¹ ^ (k + 1 + d + 1) ≤ (1 / 16 : ℝ) * (4 : ℝ)⁻¹ ^ k := by
      rw [show (4 : ℝ)⁻¹ ^ (k + 1 + d + 1) = (1 / 16 : ℝ) * (4 : ℝ)⁻¹ ^ k * (4 : ℝ)⁻¹ ^ d by ring]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    rcases le_total s (3 / 2) with hs_lo | hs_hi
    · rw [hre] at *; nlinarith [hb.1, hbj.2.1]
    · have him_bj := (abs_le.mp hbj.2.2.1).2
      rw [him] at *; nlinarith [(abs_le.mp hb.2.2.1).1, hb.2.2.2.1]

private lemma wanderFatouComponent_iterate_subset :
    let U₀ := connectedComponentIn (sphereFatouSet ∅ wanderSphere) (wanderCenter 0 : OnePoint ℂ)
    IsFatouComponent ∅ wanderSphere U₀ ∧
      ∀ n : ℕ, wanderSphere^[n] '' U₀ ⊆
        OnePoint.some '' Metric.ball (wanderCenter n) (2 * wanderRadius n) := by
  let c₀ : OnePoint ℂ := (wanderCenter 0 : OnePoint ℂ)
  have hc₀F : c₀ ∈ sphereFatouSet ∅ wanderSphere := ball_zero_subset_sphereFatouSet_wanderSphere
    ⟨wanderCenter 0, Metric.mem_ball_self (wanderRadius_pos 0), rfl⟩
  let U₀ : Set (OnePoint ℂ) := connectedComponentIn (sphereFatouSet ∅ wanderSphere) c₀
  have hU₀ : IsFatouComponent ∅ wanderSphere U₀ := ⟨c₀, hc₀F, rfl⟩
  obtain ⟨φ, h, hφ, hcont_h, hconv⟩ :=
    ((isNormalIterateOn_sphereFatouSet ∅ wanderSphere).mono
      hU₀.subset_sphereFatouSet).exists_tendstoLocallyUniformlyOn hU₀.isOpen id
  have hpt_lim : ∀ x ∈ U₀, Tendsto (fun i : ℕ ↦ wanderSphere^[φ i] x) atTop (𝓝 (h x)) :=
    fun x hx ↦ by
      simpa [Function.comp_def] using
        riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp (hconv.tendsto_at hx)
  have hc₀_lim : h c₀ = ((0 : ℂ) : OnePoint ℂ) := by
    have hc_orb : ∀ n : ℕ, wanderPlane^[n] (wanderCenter 0) = wanderCenter n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih,
          wanderPlane_eq_inner_of_mem_ball (Metric.mem_ball_self (wanderRadius_pos n))]
        dsimp [wanderInner, wanderCenter]; push_cast; ring
    have h1 : Tendsto (fun n : ℕ ↦ wanderCenter n) atTop (𝓝 (0 : ℂ)) := by
      simpa [Function.comp_def, wanderCenter] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹) (by positivity) (by norm_num))
    have htend0 : Tendsto (fun n : ℕ ↦ wanderSphere^[n] c₀) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
      simpa [Function.comp_def, c₀, wanderSphere_iterate_coe, hc_orb] using
        OnePoint.continuous_coe.continuousAt.tendsto.comp h1
    exact tendsto_nhds_unique (hpt_lim c₀ (mem_connectedComponentIn hc₀F))
      (htend0.comp hφ.tendsto_atTop)
  let K₂ : Set (OnePoint ℂ) := OnePoint.some '' Metric.closedBall (0 : ℂ) 2
  have hK₂_cl : IsClosed K₂ :=
    ((isCompact_closedBall (0 : ℂ) 2).image OnePoint.continuous_coe).isClosed
  have hh_dichot : ∀ x ∈ U₀, h x ∈ K₂ ∪ {(∞ : OnePoint ℂ)} := fun x hx ↦ by
    induction x using OnePoint.rec with
    | infty =>
      exact Or.inr (tendsto_nhds_unique (hpt_lim ∞ hx) (by simp [wanderSphere_iterate_infty]))
    | coe z =>
      by_cases hall : ∀ m : ℕ, ‖wanderPlane^[m] z‖ ≤ 2
      · refine Or.inl (hK₂_cl.mem_of_tendsto (hpt_lim (z : OnePoint ℂ) hx)
          (Eventually.of_forall fun i ↦ ?_))
        rw [wanderSphere_iterate_coe]
        exact ⟨wanderPlane^[φ i] z,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hall (φ i), rfl⟩
      · push Not at hall; obtain ⟨m, hm⟩ := hall
        let w : ℂ := wanderPlane^[m] z
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hw_miss : ∀ j : ℕ, w ∉ Metric.ball (wanderCenter j) (2 * wanderRadius j) :=
          fun j hj ↦ by
            have hb := (bounds_of_mem_closedBall_wander (Metric.ball_subset_closedBall hj)).2.2.2.2
            have hpow : (4 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            linarith
        have htail : Tendsto (fun n : ℕ ↦ wanderSphere^[n + m] (z : OnePoint ℂ)) atTop (𝓝 ∞) := by
          have heq : (fun n : ℕ ↦ wanderSphere^[n + m] (z : OnePoint ℂ)) =
              fun n : ℕ ↦ wanderSphere^[n] (w : OnePoint ℂ) := by
            funext n; rw [Function.iterate_add_apply, wanderSphere_iterate_coe]
          exact heq ▸ tendsto_wanderSphere_infty_of_forall_notMem hw0 hw_miss
        have hfull : Tendsto (fun n : ℕ ↦ wanderSphere^[n] (z : OnePoint ℂ)) atTop (𝓝 ∞) :=
          (tendsto_add_atTop_iff_nat (f := fun n ↦ wanderSphere^[n] (z : OnePoint ℂ)) m).mp htail
        exact Or.inr (tendsto_nhds_unique (hpt_lim (z : OnePoint ℂ) hx)
          (hfull.comp hφ.tendsto_atTop))
  have hinf_not_im : (∞ : OnePoint ℂ) ∉ h '' U₀ := fun ⟨x, hxU₀, hx_inf⟩ ↦ by
    obtain ⟨_, _, ⟨w, _, hw⟩, hy2⟩ := isPreconnected_closed_iff.mp
      (hU₀.isConnected.image h hcont_h).isPreconnected K₂ {(∞ : OnePoint ℂ)} hK₂_cl
      isClosed_singleton (by rintro _ ⟨u, hu, rfl⟩; exact hh_dichot u hu)
      ⟨((0 : ℂ) : OnePoint ℂ), ⟨c₀, mem_connectedComponentIn hc₀F, hc₀_lim⟩,
        ⟨0, Metric.mem_closedBall_self (by norm_num), rfl⟩⟩
      ⟨∞, ⟨x, hxU₀, hx_inf⟩, rfl⟩
    exact OnePoint.coe_ne_infty w (hw.trans hy2)
  have hU₀_sub : U₀ ⊆ OnePoint.some '' Metric.ball (wanderCenter 0) (2 * wanderRadius 0) := by
    let A₁ : Set (OnePoint ℂ) := OnePoint.some '' Metric.ball (wanderCenter 0) (2 * wanderRadius 0)
    let A₂ : Set (OnePoint ℂ) :=
      (OnePoint.some '' Metric.closedBall (wanderCenter 0) (2 * wanderRadius 0))ᶜ
    have hcov : U₀ ⊆ A₁ ∪ A₂ := fun x hxU₀ ↦ by
      induction x using OnePoint.rec with
      | infty => exact Or.inr fun ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
      | coe z =>
        rcases lt_trichotomy ‖z - wanderCenter 0‖ (2 * wanderRadius 0) with hlt | heq | hgt
        · exact Or.inl ⟨z, by simpa [Metric.mem_ball, dist_eq_norm] using hlt, rfl⟩
        · exfalso
          have hz0 : z ≠ 0 := fun h0 ↦ by
            rw [h0, zero_sub, norm_neg, show ‖wanderCenter 0‖ = 1 by simp [wanderCenter],
              show wanderRadius 0 = 1 / 16 by norm_num [wanderRadius]] at heq; linarith
          have hz_miss : ∀ j : ℕ, z ∉ Metric.ball (wanderCenter j) (2 * wanderRadius j) :=
            fun j hj ↦ (eq_or_ne j 0).elim
              (fun hj0 ↦ by subst hj0; rw [Metric.mem_ball, dist_eq_norm] at hj; linarith)
              fun hj0 ↦ disjoint_left.mp (pairwise_disjoint_closedBall_wander hj0)
                (Metric.ball_subset_closedBall hj)
                (by simpa [Metric.mem_closedBall, dist_eq_norm] using heq.le)
          exact hinf_not_im ⟨(z : OnePoint ℂ), hxU₀, tendsto_nhds_unique
            (hpt_lim (z : OnePoint ℂ) hxU₀)
            ((tendsto_wanderSphere_infty_of_forall_notMem hz0 hz_miss).comp hφ.tendsto_atTop)⟩
        · exact Or.inr fun ⟨u, hu, huz⟩ ↦ by
            rw [OnePoint.coe_injective huz, Metric.mem_closedBall, dist_eq_norm] at hu; linarith
    have hdisj : Disjoint A₁ A₂ := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨w, hw, rfl⟩ hx2; exact hx2 ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
    exact hU₀.isConnected.isPreconnected.subset_left_of_subset_union
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
      (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl) hdisj
      hcov ⟨c₀, mem_connectedComponentIn hc₀F,
        ⟨wanderCenter 0, Metric.mem_ball_self (mul_pos zero_lt_two (wanderRadius_pos 0)), rfl⟩⟩
  refine ⟨hU₀, fun n ↦ ?_⟩
  rintro _ ⟨x, hxU₀, rfl⟩; obtain ⟨z, hz0, rfl⟩ := hU₀_sub hxU₀; rw [wanderSphere_iterate_coe]
  refine ⟨wanderPlane^[n] z, ?_, rfl⟩
  induction n with
  | zero => exact hz0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let u : ℂ := wanderPlane^[n] z
    change wanderPlane u ∈ Metric.ball (wanderCenter (n + 1)) (2 * wanderRadius (n + 1))
    rw [wanderPlane_eq_piece_of_mem_ball ih]; by_contra hnot_in
    obtain ⟨hne0, hmiss_other⟩ := wanderPiece_ne_zero_and_notMem_other ih
    have hmiss_all : ∀ j : ℕ,
        wanderPiece n u ∉ Metric.ball (wanderCenter j) (2 * wanderRadius j) := fun j ↦
      (eq_or_ne j (n + 1)).elim (fun hjn ↦ hjn ▸ hnot_in) (hmiss_other j)
    have htail : Tendsto (fun m : ℕ ↦ wanderSphere^[m + (n + 1)] (z : OnePoint ℂ))
        atTop (𝓝 ∞) := by
      have heq : (fun m : ℕ ↦ wanderSphere^[m + (n + 1)] (z : OnePoint ℂ)) =
          fun m : ℕ ↦ wanderSphere^[m] (wanderPiece n u : OnePoint ℂ) := by
        funext m
        rw [Function.iterate_add_apply, wanderSphere_iterate_coe, Function.iterate_succ_apply']
        change wanderSphere^[m] ((wanderPlane u : ℂ) : OnePoint ℂ) = _
        rw [wanderPlane_eq_piece_of_mem_ball ih]
      exact heq ▸ tendsto_wanderSphere_infty_of_forall_notMem hne0 hmiss_all
    have hfull : Tendsto (fun m : ℕ ↦ wanderSphere^[m] (z : OnePoint ℂ)) atTop (𝓝 ∞) :=
      (tendsto_add_atTop_iff_nat (f := fun m ↦ wanderSphere^[m] (z : OnePoint ℂ))
        (n + 1)).mp htail
    exact hinf_not_im ⟨(z : OnePoint ℂ), hxU₀, tendsto_nhds_unique (hpt_lim (z : OnePoint ℂ) hxU₀)
      (hfull.comp hφ.tendsto_atTop)⟩

end WanderingCounterexample

/-- **Sharpness counterexample for Sullivan's No Wandering Domains Theorem**: there exists a
continuous (non-holomorphic) self-map $F \colon \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$
possessing a Fatou component $U_0$ whose forward images $\{F^{[n]}(U_0)\}_{n \in \mathbb{N}}$ are
pairwise disjoint, so no forward image $F^{[k]}(U_0)$ is periodic for any $k \in \mathbb{N}$ and
$p > 0$. -/
theorem exists_continuous_wandering_fatouComponent :
    ∃ (F : OnePoint ℂ → OnePoint ℂ) (U₀ : Set (OnePoint ℂ)),
      Continuous F ∧ IsFatouComponent ∅ F U₀ ∧
      Pairwise (Disjoint on fun n : ℕ ↦ F^[n] '' U₀) ∧
      ∀ k p : ℕ, 0 < p → ¬ IsPeriodicFatouComponent ∅ F (F^[k] '' U₀) p := by
  obtain ⟨hU₀, hiter_sub⟩ := wanderFatouComponent_iterate_subset
  let U₀ := connectedComponentIn (sphereFatouSet ∅ wanderSphere) (wanderCenter 0 : OnePoint ℂ)
  have hpair_disj : Pairwise (Disjoint on fun n : ℕ ↦ wanderSphere^[n] '' U₀) :=
    fun m n hmn ↦ disjoint_left.mpr fun _ hym hyn ↦ by
      obtain ⟨w₁, hw₁, rfl⟩ := hiter_sub m hym
      obtain ⟨w₂, hw₂, hw₁₂⟩ := hiter_sub n hyn
      exact disjoint_left.mp (pairwise_disjoint_closedBall_wander hmn)
        (Metric.ball_subset_closedBall hw₁)
        (Metric.ball_subset_closedBall (OnePoint.coe_injective hw₁₂ ▸ hw₂))
  refine ⟨wanderSphere, U₀, continuous_wanderSphere, hU₀, hpair_disj, fun k p hp hper ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hU₀.nonempty
  exact disjoint_left.mp (hpair_disj (by omega : p + k ≠ k))
    (Function.iterate_add_apply wanderSphere p k x₀ ▸ ⟨x₀, hx₀, rfl⟩)
    (hper.2.2 ⟨x₀, hx₀, rfl⟩)

end SullivanWitnesses

end Dynamics
