module

public import PaperLib.Geometry.Discrete.Delone.Basic

/-!
# Local Regularity Criterion, Tower Bounds, and Regularity Radius for Delone Sets

Euclidean local-to-global regularity theory for `(r, R)`-Delone sets in `ℝ^d`: `2R`-chain
connectivity, the Dolbilin–Lagarias–Senechal local regularity criterion with global cluster-group
stabilization and rigid extension uniqueness, the subgroup-chain tower bound via `Ω_x(2R)`, the
explicit `O(R d^2 log(R / r))` Dolbilin–Lagarias–Senechal 1998 regularity bound, and the family and
universal regularity radii `ρ̂_d(r, R; ℱ)` and `ρ̂_d(r, R)`.

## Main declarations

- `PaperLib.EuclideanGeometry.IsBondedSet`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.exists_chain_two_mul_R`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.isBondedSet_two_mul_R`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.induction_on_chain_two_mul_R`
- `PaperLib.EuclideanGeometry.IsDeloneSet.image_eq_of_isClusterIsometric_of_stabilization`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.local_regularity_stabilization_and_uniqueness`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.isRegularSystem_iff_local_criterion`
- `PaperLib.EuclideanGeometry.IsDeloneSet.exists_stabilization_le_deloneClusterOmega`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.isRegularSystem_of_isClusterIsometric_tower`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.isRegularSystem_of_isClusterIsometric_of_omega_le`
- `PaperLib.EuclideanGeometry.IsDeloneSet.natCard_deloneClusterGroup_two_mul_R_le`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.deloneClusterOmega_two_mul_R_le`,
  `PaperLib.EuclideanGeometry.IsDeloneSet.isRegularSystem_of_isClusterIsometric_dls98`
- `PaperLib.EuclideanGeometry.familyRegularityRadius`,
  `PaperLib.EuclideanGeometry.regularityRadius`,
  `PaperLib.EuclideanGeometry.familyRegularityRadius_empty`,
  `PaperLib.EuclideanGeometry.familyRegularityRadius_nonneg`,
  `PaperLib.EuclideanGeometry.familyRegularityRadius_le_of_forall`,
  `PaperLib.EuclideanGeometry.isRegularSystem_of_gt_familyRegularityRadius`,
  `PaperLib.EuclideanGeometry.familyRegularityRadius_mono`,
  `PaperLib.EuclideanGeometry.familyRegularityRadius_le_regularityRadius`,
  `PaperLib.EuclideanGeometry.familyRegularityRadius_union_eq_max`,
  `PaperLib.EuclideanGeometry.regularityRadius_le_dls98`,
  `PaperLib.EuclideanGeometry.familyRegularityRadius_le_tower`

## References

- N. P. Dolbilin, J. C. Lagarias, and M. Senechal, *Multiregular Point Systems*, Discrete Comput.
  Geom. 20 (1998), 477–498. DOI: 10.1007/pl00009397.
- N. Dolbilin, A. Garber, E. Schulte, and M. Senechal, *Bounds for the Regularity Radius of Delone
  Sets*, Discrete Comput. Geom. (2024). DOI: 10.1007/s00454-024-00666-6.
-/

public section

namespace PaperLib.EuclideanGeometry

/-! ### `t`-bonded sets and `2R`-chain connectivity of Euclidean Delone sets -/

section ChainConnectivity

/-- A subset `X` of a pseudo-metric space `E` is `t`-bonded if `0 < t` and any two points of `X` are
joined by a finite chain in `X` with consecutive steps of distance at most `t`. -/
def IsBondedSet {E : Type*} [PseudoMetricSpace E] (t : ℝ) (X : Set E) : Prop :=
  0 < t ∧ ∀ x ∈ X, ∀ y ∈ X, ∃ (m : ℕ) (c : Fin (m + 1) → E),
    c 0 = x ∧ c (Fin.last m) = y ∧ (∀ i, c i ∈ X) ∧
    ∀ i : Fin m, dist (c i.castSucc) (c i.succ) ≤ t

theorem isBondedSet_def {E : Type*} [PseudoMetricSpace E] (t : ℝ) (X : Set E) :
    IsBondedSet t X =
      (0 < t ∧ ∀ x ∈ X, ∀ y ∈ X, ∃ (m : ℕ) (c : Fin (m + 1) → E),
        c 0 = x ∧ c (Fin.last m) = y ∧ (∀ i, c i ∈ X) ∧
        ∀ i : Fin m, dist (c i.castSucc) (c i.succ) ≤ t) := by rfl

@[grind =]
theorem isBondedSet_iff {E : Type*} [PseudoMetricSpace E] {t : ℝ} {X : Set E} :
    IsBondedSet t X ↔
      0 < t ∧ ∀ x ∈ X, ∀ y ∈ X, ∃ (m : ℕ) (c : Fin (m + 1) → E),
        c 0 = x ∧ c (Fin.last m) = y ∧ (∀ i, c i ∈ X) ∧
        ∀ i : Fin m, dist (c i.castSucc) (c i.succ) ≤ t := Iff.rfl

/-- Monotonicity of `IsBondedSet` in the step bound `t`. -/
theorem IsBondedSet.mono {E : Type*} [PseudoMetricSpace E] {t₁ t₂ : ℝ} {X : Set E}
    (ht : t₁ ≤ t₂) (h : IsBondedSet t₁ X) : IsBondedSet t₂ X :=
  ⟨h.1.trans_le ht, fun x hx y hy ↦
    let ⟨m, c, hc0, hcl, hcX, hcd⟩ := h.2 x hx y hy
    ⟨m, c, hc0, hcl, hcX, fun i ↦ (hcd i).trans ht⟩⟩

/-- Every `(r, R)`-Delone set `X ⊆ ℝ^d` is `2R`-bonded: any two points `x, y ∈ X` are joined by a
finite chain in `X` with consecutive steps of Euclidean length at most `2 * R`. -/
theorem IsDeloneSet.exists_chain_two_mul_R {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) :
    ∃ (m : ℕ) (c : Fin (m + 1) → EuclideanSpace ℝ (Fin d)),
      c 0 = x ∧ c (Fin.last m) = y ∧ (∀ i, c i ∈ X) ∧
      ∀ i : Fin m, dist (c i.castSucc) (c i.succ) ≤ 2 * R := by
  classical
  have hR : 0 < R := hX.pos_R
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    { z ∈ X | ∃ (m : ℕ) (c : Fin (m + 1) → EuclideanSpace ℝ (Fin d)),
        c 0 = x ∧ c (Fin.last m) = z ∧ (∀ i, c i ∈ X) ∧
        ∀ i : Fin m, dist (c i.castSucc) (c i.succ) ≤ 2 * R }
  have hxA : x ∈ A :=
    ⟨hx, 0, fun _ ↦ x, rfl, rfl, fun _ ↦ hx, fun i ↦ Fin.elim0 i⟩
  have hstep : ∀ {a z : EuclideanSpace ℝ (Fin d)}, a ∈ A → z ∈ X → dist a z ≤ 2 * R → z ∈ A := by
    rintro a z ⟨_, m, c, hc0, hclast, hcX, hcdist⟩ hzX hdist
    refine ⟨hzX, m + 1, Fin.snoc c z, ?_, by simp, ?_, ?_⟩
    · simpa [Fin.snoc] using hc0
    · intro i
      exact Fin.lastCases (by simpa using hzX) (fun j ↦ by simpa using hcX j) i
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hclast]
        exact hdist
      · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hcdist j
  by_contra hyA_not
  have hyA : y ∉ A := fun h ↦ hyA_not h.2
  let S₀ : Set (EuclideanSpace ℝ (Fin d)) := A ∩ Metric.closedBall y (dist x y)
  have hS₀_ne : S₀.Nonempty := ⟨x, hxA, Metric.mem_closedBall.mpr le_rfl⟩
  have hS₀_fin : S₀.Finite :=
    (hX.finite_inter_closedBall y (dist x y)).subset
      fun a ⟨haA, haB⟩ ↦ ⟨haA.1, haB⟩
  obtain ⟨a_star, ha_mem, ha_min⟩ :=
    hS₀_fin.toFinset.exists_min_image (fun a ↦ dist a y)
      (hS₀_fin.toFinset_nonempty.mpr hS₀_ne)
  have ha_S₀ : a_star ∈ S₀ := hS₀_fin.mem_toFinset.mp ha_mem
  have haA : a_star ∈ A := ha_S₀.1
  have ha_le : ∀ a ∈ A, dist a_star y ≤ dist a y := by
    intro a ha
    by_cases hab : dist a y ≤ dist x y
    · exact ha_min a (hS₀_fin.mem_toFinset.mpr ⟨ha, Metric.mem_closedBall.mpr hab⟩)
    · have haxy : dist a_star y ≤ dist x y := Metric.mem_closedBall.mp ha_S₀.2
      linarith
  have hgt : 2 * R < dist a_star y := by
    by_contra! hle
    exact hyA (hstep haA hy hle)
  set D : ℝ := dist a_star y
  have hD_pos : 0 < D := by linarith
  have hsub_ne : y - a_star ≠ 0 := by
    intro h0
    have hd0 : D = 0 := by
      rw [show D = dist a_star y from rfl, dist_comm, dist_eq_norm, h0, norm_zero]
    linarith
  let u : EuclideanSpace ℝ (Fin d) := ‖y - a_star‖⁻¹ • (y - a_star)
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hsub_ne
  have hDu : D • u = y - a_star := by
    have hnorm_D : ‖y - a_star‖ = D := by rw [← dist_eq_norm, dist_comm]
    rw [show u = ‖y - a_star‖⁻¹ • (y - a_star) from rfl, hnorm_D, smul_inv_smul₀ hD_pos.ne']
  obtain ⟨z, hzX, hza_ne, hz_ball⟩ := hX.exists_ne_mem_closedBall_add_smul a_star hu_norm
  set p : EuclideanSpace ℝ (Fin d) := a_star + R • u
  set w₁ : EuclideanSpace ℝ (Fin d) := z - p
  have hw₁_le : ‖w₁‖ ≤ R := by simpa [w₁, p, Metric.mem_closedBall, dist_eq_norm] using hz_ball
  have hRu_norm : ‖R • u‖ = R := by rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hR.le]
  have hzA : z ∈ A := by
    refine hstep haA hzX ?_
    rw [dist_comm, dist_eq_norm]
    have hza_eq : z - a_star = w₁ + R • u := by dsimp only [w₁, p]; abel
    have h1 : ‖w₁ + R • u‖ ≤ ‖w₁‖ + ‖R • u‖ := norm_add_le w₁ (R • u)
    rw [hza_eq]
    linarith
  have hw₁_Ru_pos : 0 < ‖w₁ + R • u‖ ^ 2 := by
    have hza_eq : w₁ + R • u = z - a_star := by dsimp only [w₁, p]; abel
    rw [hza_eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza_ne))
  have hadd_sq := norm_add_sq_real w₁ (R • u)
  rw [inner_smul_right, hRu_norm] at hadd_sq
  have hw₁_sq : ‖w₁‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w₁) hw₁_le 2
  have _hinner_gt : -@inner ℝ _ _ w₁ u < R := by nlinarith
  have hzy_eq : z - y = w₁ - (D - R) • u := by
    rw [sub_smul, hDu]
    simp [w₁, p]
    abel
  have hDR_pos : 0 < D - R := by linarith
  have hDRu_norm : ‖(D - R) • u‖ = D - R := by
    rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hDR_pos.le]
  have hsub_sq := norm_sub_sq_real w₁ ((D - R) • u)
  rw [inner_smul_right, hDRu_norm] at hsub_sq
  have hzy_sq_lt : ‖z - y‖ ^ 2 < D ^ 2 := by
    rw [hzy_eq]
    nlinarith
  have hzy_lt : dist z y < D := by
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (z - y)]
  linarith [ha_le z hzA]

/-- Induction principle along `2R`-chains in a Euclidean `(r, R)`-Delone set `X`. -/
theorem IsDeloneSet.induction_on_chain_two_mul_R {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {P : EuclideanSpace ℝ (Fin d) → Prop} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ X) (hP₀ : P x₀)
    (hstep : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 2 * R → P a → P b) :
    ∀ y ∈ X, P y := by
  intro y hy
  obtain ⟨m, c, hc0, hclast, hcX, hcdist⟩ := hX.exists_chain_two_mul_R hx₀ hy
  have hall : ∀ k : Fin (m + 1), P (c k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact hc0 ▸ hP₀
    | succ j ih => exact hstep (c j.castSucc) (hcX j.castSucc) (c j.succ) (hcX j.succ) (hcdist j) ih
  exact hclast ▸ hall (Fin.last m)

/-- Every `(r, R)`-Delone set `X ⊆ ℝ^d` is `(2 * R)`-bonded. -/
theorem IsDeloneSet.isBondedSet_two_mul_R {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X) :
    IsBondedSet (2 * R) X :=
  ⟨by linarith [hX.pos_R], fun _ hx _ hy ↦ hX.exists_chain_two_mul_R hx hy⟩

end ChainConnectivity

/-! ### Local regularity criterion, global stabilization, and rigid uniqueness -/

section LocalRegularity

private theorem deloneCluster_sub_inter_of_dist_le {E : Type*} [PseudoMetricSpace E]
    {X : Set E} {x x' : E} {ρ₀ R : ℝ} (hdist : dist x x' ≤ 2 * R) :
    deloneCluster X x' ρ₀ =
      deloneCluster X x (ρ₀ + 2 * R) ∩ Metric.closedBall x' ρ₀ := by
  ext z
  simp only [Set.mem_inter_iff, mem_deloneCluster_iff, Metric.mem_closedBall]
  refine ⟨fun ⟨hzX, hzx'⟩ ↦ ⟨⟨hzX, ?_⟩, hzx'⟩, fun ⟨⟨hzX, _⟩, hzx'⟩ ↦ ⟨hzX, hzx'⟩⟩
  linarith [dist_triangle z x' x, dist_comm x x']

private theorem propagate_cluster_isometry_along_chain {d : ℕ} {r R ρ₀ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X) (hρ₀ : 0 < ρ₀)
    (hiso : IsClusterIsometric X (ρ₀ + 2 * R))
    (hstab_all : ∀ x ∈ X, deloneClusterGroup X x ρ₀ = deloneClusterGroup X x (ρ₀ + 2 * R))
    (g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ X) (hga : g a ∈ X)
    (hgCa : g '' deloneCluster X a (ρ₀ + 2 * R) = deloneCluster X (g a) (ρ₀ + 2 * R)) :
    ∀ y ∈ X, g y ∈ X ∧
      g '' deloneCluster X y (ρ₀ + 2 * R) = deloneCluster X (g y) (ρ₀ + 2 * R) := by
  have hle_rad : ρ₀ ≤ ρ₀ + 2 * R := by linarith [hX.pos_R]
  refine hX.induction_on_chain_two_mul_R ha ⟨hga, hgCa⟩ ?_
  intro p _hp q hq hpq ⟨_hgp, hgCp⟩
  have hq_mem : q ∈ deloneCluster X p (ρ₀ + 2 * R) :=
    mem_deloneCluster_iff.mpr ⟨hq, by rw [dist_comm]; linarith [hρ₀]⟩
  have hgq_cl : g q ∈ deloneCluster X (g p) (ρ₀ + 2 * R) := by
    rw [← hgCp]
    exact ⟨q, hq_mem, rfl⟩
  have hgq : g q ∈ X := (mem_deloneCluster_iff.mp hgq_cl).1
  have hgq_C₀ : g '' deloneCluster X q ρ₀ = deloneCluster X (g q) ρ₀ := by
    have hgpq : dist (g p) (g q) ≤ 2 * R := by rwa [g.dist_eq]
    rw [deloneCluster_sub_inter_of_dist_le hpq, deloneCluster_sub_inter_of_dist_le hgpq,
      Set.image_inter g.injective, hgCp, g.image_closedBall]
  obtain ⟨f, hfq, hfC₂⟩ :=
    areEquivalentClusters_iff.mp (isClusterIsometric_iff.mp hiso q hq (g q) hgq)
  have hfC₀ : f '' deloneCluster X q ρ₀ = deloneCluster X (g q) ρ₀ := by
    rw [← deloneCluster_inter_closedBall hle_rad, ← deloneCluster_inter_closedBall hle_rad,
      Set.image_inter f.injective, hfC₂, f.image_closedBall, hfq]
  have hk_mem : f⁻¹ * g ∈ deloneClusterGroup X q ρ₀ := by
    rw [mem_deloneClusterGroup_iff]
    refine ⟨?_, ?_⟩
    · change f.symm (g q) = q
      rw [← hfq, f.symm_apply_apply]
    · change (f.symm ∘ g) '' deloneCluster X q ρ₀ = deloneCluster X q ρ₀
      rw [Set.image_comp, hgq_C₀, ← hfC₀, Set.image_image]
      simp
  rw [hstab_all q hq] at hk_mem
  rcases mem_deloneClusterGroup_iff.mp hk_mem with ⟨_, hk_C₂⟩
  have himg := congrArg (f '' ·) hk_C₂
  change f '' ((f.symm ∘ g) '' deloneCluster X q (ρ₀ + 2 * R)) =
    f '' deloneCluster X q (ρ₀ + 2 * R) at himg
  rw [Set.image_comp, Set.image_image] at himg
  simp only [IsometryEquiv.apply_symm_apply, Set.image_id'] at himg
  exact ⟨hgq, himg.trans hfC₂⟩

private theorem isRegularSystem_and_stabilization_of_local {d : ℕ} {r R ρ₀ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X) (hρ₀ : 0 < ρ₀)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (hiso : IsClusterIsometric X (ρ₀ + 2 * R))
    (hstab : deloneClusterGroup X x₀ ρ₀ = deloneClusterGroup X x₀ (ρ₀ + 2 * R)) :
    IsRegularSystem X ∧
      (∀ x ∈ X, deloneClusterGroup X x ρ₀ = deloneClusterGroup X x (ρ₀ + 2 * R)) ∧
      ∀ x ∈ X, ∀ ρ ≥ ρ₀, deloneClusterGroup X x ρ = deloneClusterGroup X x ρ₀ := by
  have hle_rad : ρ₀ ≤ ρ₀ + 2 * R := by linarith [hX.pos_R]
  have hstab_all : ∀ x ∈ X,
      deloneClusterGroup X x ρ₀ = deloneClusterGroup X x (ρ₀ + 2 * R) := by
    intro x hx
    refine le_antisymm ?_ (deloneClusterGroup_antitone hle_rad)
    obtain ⟨g, hgx, hgC₂⟩ :=
      areEquivalentClusters_iff.mp (isClusterIsometric_iff.mp hiso x₀ hx₀ x hx)
    have hgC₁ : g '' deloneCluster X x₀ ρ₀ = deloneCluster X x ρ₀ := by
      rw [← deloneCluster_inter_closedBall hle_rad, ← deloneCluster_inter_closedBall hle_rad,
        Set.image_inter g.injective, hgC₂, g.image_closedBall, hgx]
    intro h hh
    rcases mem_deloneClusterGroup_iff.mp hh with ⟨hhx, hhC⟩
    have hconj_mem : g⁻¹ * h * g ∈ deloneClusterGroup X x₀ ρ₀ := by
      rw [mem_deloneClusterGroup_iff]
      refine ⟨?_, ?_⟩
      · change g.symm (h (g x₀)) = x₀
        rw [hgx, hhx, ← hgx, g.symm_apply_apply]
      · change (g.symm ∘ h ∘ g) '' deloneCluster X x₀ ρ₀ = deloneCluster X x₀ ρ₀
        rw [Set.image_comp, Set.image_comp, hgC₁, hhC, ← hgC₁, Set.image_image]
        simp
    rw [hstab] at hconj_mem
    rcases mem_deloneClusterGroup_iff.mp hconj_mem with ⟨_, hconj_C₂⟩
    rw [mem_deloneClusterGroup_iff]
    refine ⟨hhx, ?_⟩
    have himg := congrArg (g '' ·) hconj_C₂
    change g '' ((g.symm ∘ h ∘ g) '' deloneCluster X x₀ (ρ₀ + 2 * R)) =
      g '' deloneCluster X x₀ (ρ₀ + 2 * R) at himg
    rw [Set.image_comp, Set.image_comp, hgC₂, Set.image_image] at himg
    simpa using himg
  have hprop_global : ∀ (g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
      {a : EuclideanSpace ℝ (Fin d)}, a ∈ X → g a ∈ X →
      g '' deloneCluster X a (ρ₀ + 2 * R) = deloneCluster X (g a) (ρ₀ + 2 * R) →
      g ∈ deloneSymmetryGroup X := by
    intro g a ha hga hgCa
    have hall := propagate_cluster_isometry_along_chain hX hρ₀ hiso hstab_all g ha hga hgCa
    have hga_inv : (g⁻¹ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) (g a) ∈ X := by
      simpa using ha
    have hinv_Ca : (g⁻¹ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) ''
        deloneCluster X (g a) (ρ₀ + 2 * R) =
        deloneCluster X ((g⁻¹ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) (g a))
          (ρ₀ + 2 * R) := by
      change g.symm '' deloneCluster X (g a) (ρ₀ + 2 * R) =
        deloneCluster X (g.symm (g a)) (ρ₀ + 2 * R)
      rw [g.symm_apply_apply, ← hgCa, Set.image_image]
      simp
    have hall_inv :=
      propagate_cluster_isometry_along_chain hX hρ₀ hiso hstab_all g⁻¹ hga hga_inv hinv_Ca
    rw [mem_deloneSymmetryGroup_iff]
    ext y
    refine ⟨?_, fun hy ↦ ⟨g.symm y, (hall_inv y hy).1, g.apply_symm_apply y⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact (hall z hz).1
  have hreg : IsRegularSystem X := by
    rw [isRegularSystem_iff]
    intro x hx x' hx'
    obtain ⟨g, hgx, hgC₂⟩ :=
      areEquivalentClusters_iff.mp (isClusterIsometric_iff.mp hiso x hx x' hx')
    exact ⟨g, hprop_global g hx (hgx ▸ hx') (hgx ▸ hgC₂), hgx⟩
  have hstab_ge : ∀ x ∈ X, ∀ ρ ≥ ρ₀, deloneClusterGroup X x ρ = deloneClusterGroup X x ρ₀ := by
    intro x hx ρ hρ
    refine le_antisymm (deloneClusterGroup_antitone hρ) ?_
    rw [hstab_all x hx]
    intro g hg
    rcases mem_deloneClusterGroup_iff.mp hg with ⟨hgx, hgC₂⟩
    have hgsym : g ∈ deloneSymmetryGroup X :=
      hprop_global g hx (by rwa [hgx]) (by rwa [hgx])
    rw [mem_deloneClusterGroup_iff]
    exact ⟨hgx, by rw [image_deloneCluster_of_mem_deloneSymmetryGroup hgsym x ρ, hgx]⟩
  exact ⟨hreg, hstab_all, hstab_ge⟩

/-- Global extension and uniqueness from a single `(ρ₀ + 2 * R)`-cluster: if `X ⊆ ℝ^d` is an
`(r, R)`-Delone set satisfying `(ρ₀ + 2 * R)`-cluster isometricity and stabilization at `x₀ ∈ X`
(`0 < ρ₀`), `Y ⊆ ℝ^d` is any `(ρ₀ + 2 * R)`-cluster-isometric subset, and `g : ℝ^d ≃ᵢ ℝ^d` maps `x₀`
into `Y` and `deloneCluster X x₀ (ρ₀ + 2 * R)` onto `deloneCluster Y (g x₀) (ρ₀ + 2 * R)`, then
`g '' X = Y`. -/
theorem IsDeloneSet.image_eq_of_isClusterIsometric_of_stabilization {d : ℕ} {r R ρ₀ : ℝ}
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X) (hρ₀ : 0 < ρ₀)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (hiso : IsClusterIsometric X (ρ₀ + 2 * R))
    (hstab : deloneClusterGroup X x₀ ρ₀ = deloneClusterGroup X x₀ (ρ₀ + 2 * R))
    (hisoY : IsClusterIsometric Y (ρ₀ + 2 * R))
    (g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (hgx₀ : g x₀ ∈ Y)
    (hgcl : g '' deloneCluster X x₀ (ρ₀ + 2 * R) = deloneCluster Y (g x₀) (ρ₀ + 2 * R)) :
    g '' X = Y := by
  have hR : 0 < R := hX.pos_R
  have hle_rad : ρ₀ ≤ ρ₀ + 2 * R := by linarith
  let Z : Set (EuclideanSpace ℝ (Fin d)) := g.symm '' Y
  have hx₀Z : x₀ ∈ Z := ⟨g x₀, hgx₀, g.symm_apply_apply x₀⟩
  have hclZ₀ : deloneCluster Z x₀ (ρ₀ + 2 * R) = deloneCluster X x₀ (ρ₀ + 2 * R) := by
    have himg := congrArg (g.symm '' ·) hgcl
    rw [Set.image_image] at himg
    simp only [IsometryEquiv.symm_apply_apply, Set.image_id'] at himg
    rw [deloneCluster_def Y, Set.image_inter g.symm.injective, g.symm.image_closedBall,
      g.symm_apply_apply] at himg
    rw [deloneCluster_def Z]
    exact himg.symm
  have hclZ₀_ρ₀ : deloneCluster Z x₀ ρ₀ = deloneCluster X x₀ ρ₀ := by
    rw [← deloneCluster_inter_closedBall hle_rad, ← deloneCluster_inter_closedBall hle_rad, hclZ₀]
  have hisoZ : IsClusterIsometric Z (ρ₀ + 2 * R) := hisoY.image_isometryEquiv g.symm
  have hallX : ∀ z ∈ X, z ∈ Z ∧
      deloneCluster Z z (ρ₀ + 2 * R) = deloneCluster X z (ρ₀ + 2 * R) := by
    refine hX.induction_on_chain_two_mul_R hx₀ ⟨hx₀Z, hclZ₀⟩ ?_
    intro a _ha b hb hab ⟨_haZ, hcla⟩
    have hb_in_cl : b ∈ deloneCluster X a (ρ₀ + 2 * R) :=
      mem_deloneCluster_iff.mpr ⟨hb, by rw [dist_comm]; linarith⟩
    have hbZ : b ∈ Z := (mem_deloneCluster_iff.mp (hcla.symm ▸ hb_in_cl)).1
    have hclb_ρ₀ : deloneCluster Z b ρ₀ = deloneCluster X b ρ₀ := by
      rw [deloneCluster_sub_inter_of_dist_le hab, deloneCluster_sub_inter_of_dist_le hab, hcla]
    obtain ⟨fX, hfX_pt, hfX_C₂⟩ :=
      areEquivalentClusters_iff.mp (isClusterIsometric_iff.mp hiso x₀ hx₀ b hb)
    obtain ⟨fZ, hfZ_pt, hfZ_C₂⟩ :=
      areEquivalentClusters_iff.mp (isClusterIsometric_iff.mp hisoZ x₀ hx₀Z b hbZ)
    have hfX_C₀ : fX '' deloneCluster X x₀ ρ₀ = deloneCluster X b ρ₀ := by
      rw [← deloneCluster_inter_closedBall hle_rad, ← deloneCluster_inter_closedBall hle_rad,
        Set.image_inter fX.injective, hfX_C₂, fX.image_closedBall, hfX_pt]
    have hfZ_C₀ : fZ '' deloneCluster Z x₀ ρ₀ = deloneCluster Z b ρ₀ := by
      rw [← deloneCluster_inter_closedBall hle_rad, ← deloneCluster_inter_closedBall hle_rad,
        Set.image_inter fZ.injective, hfZ_C₂, fZ.image_closedBall, hfZ_pt]
    have hk_mem : fX⁻¹ * fZ ∈ deloneClusterGroup X x₀ ρ₀ := by
      rw [mem_deloneClusterGroup_iff]
      refine ⟨by change fX.symm (fZ x₀) = x₀; rw [hfZ_pt, ← hfX_pt, fX.symm_apply_apply], ?_⟩
      change (fX.symm ∘ fZ) '' deloneCluster X x₀ ρ₀ = deloneCluster X x₀ ρ₀
      nth_rw 1 [← hclZ₀_ρ₀]
      rw [Set.image_comp, hfZ_C₀, hclb_ρ₀, ← hfX_C₀, Set.image_image]
      simp
    rw [hstab] at hk_mem
    rcases mem_deloneClusterGroup_iff.mp hk_mem with ⟨_, hk_C₂⟩
    have himg := congrArg (fX '' ·) hk_C₂
    change fX '' ((fX.symm ∘ fZ) '' deloneCluster X x₀ (ρ₀ + 2 * R)) =
      fX '' deloneCluster X x₀ (ρ₀ + 2 * R) at himg
    rw [Set.image_comp, Set.image_image] at himg
    simp only [IsometryEquiv.apply_symm_apply, Set.image_id'] at himg
    rw [hfX_C₂, ← hclZ₀, hfZ_C₂] at himg
    exact ⟨hbZ, himg⟩
  have hZX : Z = X := by
    refine Set.Subset.antisymm (fun w hwZ ↦ ?_) (fun z hzX ↦ (hallX z hzX).1)
    obtain ⟨z, hzX, hzw⟩ := hX.inter_closedBall_nonempty w
    have hw_clZ : w ∈ deloneCluster Z z (ρ₀ + 2 * R) := by
      rw [mem_deloneCluster_iff]
      have hd : dist z w ≤ R := Metric.mem_closedBall.mp hzw
      exact ⟨hwZ, by rw [dist_comm]; linarith⟩
    rw [(hallX z hzX).2] at hw_clZ
    exact (mem_deloneCluster_iff.mp hw_clZ).1
  rw [← hZX]
  ext y
  simp [Z]

/-- Local regularity theorem (with global cluster-group stabilization and uniqueness): if `X` is an
`(r, R)`-Delone set in `ℝ^d`, `0 < ρ₀`, `x₀ ∈ X`, `X` is `(ρ₀ + 2 * R)`-cluster-isometric, and
`deloneClusterGroup X x₀ ρ₀ = deloneClusterGroup X x₀ (ρ₀ + 2 * R)`, then:
1. `X` is a regular system;
2. every `x ∈ X` satisfies `deloneClusterGroup X x ρ₀ = deloneClusterGroup X x (ρ₀ + 2 * R)`;
3. every `x ∈ X` and `ρ ≥ ρ₀` satisfy `deloneClusterGroup X x ρ = deloneClusterGroup X x ρ₀`;
4. any `(r, R)`-Delone set `Y` that is `(ρ₀ + 2 * R)`-cluster-isometric with `x₀ ∈ Y` and
   `deloneCluster Y x₀ (ρ₀ + 2 * R) = deloneCluster X x₀ (ρ₀ + 2 * R)` equals `X`. -/
theorem IsDeloneSet.local_regularity_stabilization_and_uniqueness {d : ℕ} {r R ρ₀ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X) (hρ₀ : 0 < ρ₀)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    (hiso : IsClusterIsometric X (ρ₀ + 2 * R))
    (hstab : deloneClusterGroup X x₀ ρ₀ = deloneClusterGroup X x₀ (ρ₀ + 2 * R)) :
    IsRegularSystem X ∧
      (∀ x ∈ X, deloneClusterGroup X x ρ₀ = deloneClusterGroup X x (ρ₀ + 2 * R)) ∧
      (∀ x ∈ X, ∀ ρ ≥ ρ₀, deloneClusterGroup X x ρ = deloneClusterGroup X x ρ₀) ∧
      ∀ Y : Set (EuclideanSpace ℝ (Fin d)),
        IsDeloneSet r R Y → IsClusterIsometric Y (ρ₀ + 2 * R) → x₀ ∈ Y →
        deloneCluster Y x₀ (ρ₀ + 2 * R) = deloneCluster X x₀ (ρ₀ + 2 * R) → Y = X := by
  obtain ⟨hregX, hstab_all, hstab_ge⟩ :=
    isRegularSystem_and_stabilization_of_local hX hρ₀ hx₀ hiso hstab
  refine ⟨hregX, hstab_all, hstab_ge, fun Y _hY hisoY hx₀Y hcl₀ ↦ ?_⟩
  have heq := hX.image_eq_of_isClusterIsometric_of_stabilization hρ₀ hx₀ hiso hstab hisoY
    (1 : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) hx₀Y
    (by simpa using hcl₀.symm)
  simpa using heq.symm

/-- Subgroup-chain stabilization bound: for any `(r, R)`-Delone set `X ⊆ ℝ^d` and `x ∈ X`, there
exists `k ≤ deloneClusterOmega X x (2 * R)` at which the cluster group stabilizes from radius
`2 * (k + 1) * R` to radius `2 * (k + 1) * R + 2 * R`. -/
theorem IsDeloneSet.exists_stabilization_le_deloneClusterOmega {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ∃ k ≤ deloneClusterOmega X x (2 * R),
      deloneClusterGroup X x (2 * ((k : ℝ) + 1) * R) =
        deloneClusterGroup X x (2 * ((k : ℝ) + 1) * R + 2 * R) := by
  have hR : 0 < R := hX.pos_R
  let ρ : ℕ → ℝ := fun k ↦ 2 * ((k : ℝ) + 1) * R
  have hρ_zero : ρ 0 = 2 * R := by simp [ρ]
  have hρ_succ : ∀ k : ℕ, ρ (k + 1) = ρ k + 2 * R := fun k ↦ by
    simp only [ρ, Nat.cast_add, Nat.cast_one]
    ring
  have hρ_ge : ∀ k : ℕ, 2 * R ≤ ρ k := fun k ↦ by
    have _hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp [ρ]
    nlinarith
  by_contra! hne
  have hdrop : ∀ j : ℕ, j ≤ deloneClusterOmega X x (2 * R) + 1 →
      deloneClusterOmega X x (ρ j) + j ≤ deloneClusterOmega X x (2 * R) := by
    intro j hj
    induction j with
    | zero =>
      rw [hρ_zero, add_zero]
    | succ k ih =>
      have hk_le : k ≤ deloneClusterOmega X x (2 * R) := by omega
      have ihk := ih (by omega)
      have _ : Finite (deloneClusterGroup X x (ρ k)) :=
        hX.finite_deloneClusterGroup_of_two_mul_R_le hx (hρ_ge k)
      have hle_grp : deloneClusterGroup X x (ρ (k + 1)) ≤ deloneClusterGroup X x (ρ k) := by
        rw [hρ_succ]
        exact deloneClusterGroup_antitone (by linarith)
      have hlt_grp : deloneClusterGroup X x (ρ (k + 1)) < deloneClusterGroup X x (ρ k) :=
        lt_of_le_of_ne hle_grp (by rw [hρ_succ]; exact (hne k hk_le).symm)
      have hlt_om : deloneClusterOmega X x (ρ (k + 1)) < deloneClusterOmega X x (ρ k) := by
        rw [deloneClusterOmega_def, deloneClusterOmega_def]
        exact groupPrimeFactorCount_lt_of_lt hlt_grp
      omega
  have habs := hdrop (deloneClusterOmega X x (2 * R) + 1) le_rfl
  omega

/-- Local regularity criterion: an `(r, R)`-Delone set `X ⊆ ℝ^d` is a regular system if and only if
there exist `ρ₀ > 0` and `x₀ ∈ X` such that `X` is `(ρ₀ + 2 * R)`-cluster-isometric and
`deloneClusterGroup X x₀ ρ₀ = deloneClusterGroup X x₀ (ρ₀ + 2 * R)`. -/
theorem IsDeloneSet.isRegularSystem_iff_local_criterion {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X) :
    IsRegularSystem X ↔
      ∃ ρ₀ > 0, ∃ x₀ ∈ X, IsClusterIsometric X (ρ₀ + 2 * R) ∧
        deloneClusterGroup X x₀ ρ₀ = deloneClusterGroup X x₀ (ρ₀ + 2 * R) := by
  refine ⟨fun hreg ↦ ?_, fun ⟨ρ₀, hρ₀, x₀, hx₀, hiso, hstab⟩ ↦
    (hX.local_regularity_stabilization_and_uniqueness hρ₀ hx₀ hiso hstab).1⟩
  obtain ⟨x₀, hx₀⟩ := hX.nonempty
  obtain ⟨k, _, hstab⟩ := hX.exists_stabilization_le_deloneClusterOmega hx₀
  have hR : 0 < R := hX.pos_R
  have hk_pos : 0 < 2 * ((k : ℝ) + 1) * R := by positivity
  exact ⟨2 * ((k : ℝ) + 1) * R, hk_pos, x₀, hx₀, hreg.isClusterIsometric _, hstab⟩

end LocalRegularity

/-! ### Subgroup-chain tower bound and Dolbilin–Lagarias–Senechal 1998 bound -/

section QuantitativeBounds

/-- Tower bound for local regularity: if `X ⊆ ℝ^d` is an `(r, R)`-Delone set, `x ∈ X`, and `X` is
`2 * (Ω_x(2R) + 2) * R`-cluster-isometric, then `X` is a regular system. -/
theorem IsDeloneSet.isRegularSystem_of_isClusterIsometric_tower {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X)
    (hiso : IsClusterIsometric X (2 * ((deloneClusterOmega X x (2 * R) : ℝ) + 2) * R)) :
    IsRegularSystem X := by
  have hR : 0 < R := hX.pos_R
  obtain ⟨k, hk_le, hstab⟩ := hX.exists_stabilization_le_deloneClusterOmega hx
  set ρ₀ : ℝ := 2 * ((k : ℝ) + 1) * R
  have hρ₀ : 0 < ρ₀ := by positivity
  have hk_real : (k : ℝ) ≤ (deloneClusterOmega X x (2 * R) : ℝ) := by exact_mod_cast hk_le
  have hrad_le : ρ₀ + 2 * R ≤ 2 * ((deloneClusterOmega X x (2 * R) : ℝ) + 2) * R := by
    dsimp [ρ₀]
    nlinarith
  exact (hX.local_regularity_stabilization_and_uniqueness hρ₀ hx
    (hiso.of_le hrad_le) hstab).1

/-- Parameterized tower bound: if `(deloneClusterOmega X x (2 * R) : ℝ) ≤ B` and `X` is
`2 * (B + 2) * R`-cluster-isometric, then `X` is a regular system. -/
theorem IsDeloneSet.isRegularSystem_of_isClusterIsometric_of_omega_le {d : ℕ} {r R B : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X)
    (hB : (deloneClusterOmega X x (2 * R) : ℝ) ≤ B)
    (hiso : IsClusterIsometric X (2 * (B + 2) * R)) :
    IsRegularSystem X := by
  have hR : 0 < R := hX.pos_R
  have hle : 2 * ((deloneClusterOmega X x (2 * R) : ℝ) + 2) * R ≤ 2 * (B + 2) * R := by nlinarith
  exact hX.isRegularSystem_of_isClusterIsometric_tower hx (hiso.of_le hle)

/-- Volume-packing and basis-choice upper bound on `|S_x(2R)|` for an `(r, R)`-Delone set `X ⊆ ℝ^d`:
`(Nat.card (deloneClusterGroup X x (2 * R)) : ℝ) ≤ (2 * R / r + 1) ^ (d ^ 2)`. -/
theorem IsDeloneSet.natCard_deloneClusterGroup_two_mul_R_le {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ) ≤ (2 * R / r + 1) ^ (d ^ 2) := by
  have hR : 0 < R := hX.pos_R
  have hcard_pow : Nat.card (deloneClusterGroup X x (2 * R)) ≤
      (deloneCluster X x (2 * R)).ncard ^ d :=
    (hX.natCard_deloneClusterGroup_le_pow hx le_rfl).2
  have hncard_vol : ((deloneCluster X x (2 * R)).ncard : ℝ) ≤ (2 * R / r + 1) ^ d := by
    rw [deloneCluster_def]
    exact (IsSpherePacking.finite_and_ncard_inter_closedBall_le hX.isSpherePacking x
      (by positivity)).2
  calc
    (Nat.card (deloneClusterGroup X x (2 * R)) : ℝ) ≤
        ((deloneCluster X x (2 * R)).ncard : ℝ) ^ d := by exact_mod_cast hcard_pow
    _ ≤ ((2 * R / r + 1) ^ d) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hncard_vol d
    _ = (2 * R / r + 1) ^ (d ^ 2) := by rw [← pow_mul, sq]

/-- Volume-packing and basis-choice upper bound on `Ω_x(2R)` for an `(r, R)`-Delone set `X ⊆ ℝ^d`:
`(deloneClusterOmega X x (2 * R) : ℝ) ≤ d ^ 2 * Real.logb 2 (2 * R / r + 1)`. -/
theorem IsDeloneSet.deloneClusterOmega_two_mul_R_le {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    (deloneClusterOmega X x (2 * R) : ℝ) ≤ (d : ℝ) ^ 2 * Real.logb 2 (2 * R / r + 1) := by
  have _hr : 0 < r := hX.pos_r
  have _hR : 0 < R := hX.pos_R
  let G := deloneClusterGroup X x (2 * R)
  have _ : Finite G := hX.finite_deloneClusterGroup_of_two_mul_R_le hx le_rfl
  have h2pow : 2 ^ groupPrimeFactorCount G ≤ Nat.card G :=
    two_pow_groupPrimeFactorCount_le Nat.card_pos
  have hreal_chain : (2 : ℝ) ^ deloneClusterOmega X x (2 * R) ≤ (2 * R / r + 1) ^ (d ^ 2) := by
    rw [deloneClusterOmega_def]
    exact (show (2 : ℝ) ^ groupPrimeFactorCount G ≤ (Nat.card G : ℝ) by exact_mod_cast h2pow).trans
      (hX.natCard_deloneClusterGroup_two_mul_R_le hx)
  have hlog :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal_chain
  rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_pow, Nat.cast_pow] at hlog

/-- Dolbilin–Lagarias–Senechal 1998 regularity bound: every `(r, R)`-Delone set `X ⊆ ℝ^d` that is
`2 * R * (d ^ 2 + 1) * Real.logb 2 (2 * R / r + 2)`-cluster-isometric is a regular system. -/
theorem IsDeloneSet.isRegularSystem_of_isClusterIsometric_dls98 {d : ℕ} {r R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsDeloneSet r R X)
    (hiso : IsClusterIsometric X (2 * R * ((d : ℝ) ^ 2 + 1) * Real.logb 2 (2 * R / r + 2))) :
    IsRegularSystem X := by
  have hr : 0 < r := hX.pos_r
  have hrR : r ≤ R := hX.le_R
  have hR : 0 < R := hX.pos_R
  obtain ⟨x, hx⟩ := hX.nonempty
  have hΩ := hX.deloneClusterOmega_two_mul_R_le hx
  have hdiv_ge : 2 ≤ 2 * R / r := (le_div_iff₀ hr).mpr (by linarith)
  have hlog_ge_two : (2 : ℝ) ≤ Real.logb 2 (2 * R / r + 2) := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ 2 * R / r + 2 := by norm_num; linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h4
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have hlog_mono : Real.logb 2 (2 * R / r + 1) ≤ Real.logb 2 (2 * R / r + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hd_sq_mono :
      (d : ℝ) ^ 2 * Real.logb 2 (2 * R / r + 1) ≤ (d : ℝ) ^ 2 * Real.logb 2 (2 * R / r + 2) :=
    mul_le_mul_of_nonneg_left hlog_mono (sq_nonneg _)
  have hrad_le :
      2 * ((d : ℝ) ^ 2 * Real.logb 2 (2 * R / r + 1) + 2) * R ≤
        2 * R * ((d : ℝ) ^ 2 + 1) * Real.logb 2 (2 * R / r + 2) := by
    nlinarith
  exact hX.isRegularSystem_of_isClusterIsometric_of_omega_le hx hΩ (hiso.of_le hrad_le)

end QuantitativeBounds

/-! ### Family and universal regularity radii -/

section RegularityRadius

/-- Family regularity radius `ρ̂_d(r, R; ℱ)` for a family `ℱ` of subsets of `ℝ^d`. -/
noncomputable def familyRegularityRadius (d : ℕ) (r R : ℝ)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  sInf { ρ : ℝ | 0 < ρ ∧ ∀ X ∈ ℱ, IsDeloneSet r R X → IsClusterIsometric X ρ → IsRegularSystem X }

theorem familyRegularityRadius_def (d : ℕ) (r R : ℝ)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    familyRegularityRadius d r R ℱ =
      sInf { ρ : ℝ | 0 < ρ ∧
        ∀ X ∈ ℱ, IsDeloneSet r R X → IsClusterIsometric X ρ → IsRegularSystem X } := by rfl

/-- Universal regularity radius `ρ̂_d(r, R)` over all `(r, R)`-Delone sets in `ℝ^d`. -/
noncomputable def regularityRadius (d : ℕ) (r R : ℝ) : ℝ :=
  familyRegularityRadius d r R Set.univ

theorem regularityRadius_def (d : ℕ) (r R : ℝ) :
    regularityRadius d r R = familyRegularityRadius d r R Set.univ := by rfl

private theorem bddBelow_regularityRadiusSet (d : ℕ) (r R : ℝ)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    BddBelow { ρ : ℝ | 0 < ρ ∧
      ∀ X ∈ ℱ, IsDeloneSet r R X → IsClusterIsometric X ρ → IsRegularSystem X } :=
  ⟨0, fun _ hρ ↦ hρ.1.le⟩

private theorem dls98_mem_regularityRadiusSet {d : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    2 * R * ((d : ℝ) ^ 2 + 1) * Real.logb 2 (2 * R / r + 2) ∈
      { ρ : ℝ | 0 < ρ ∧
        ∀ X ∈ ℱ, IsDeloneSet r R X → IsClusterIsometric X ρ → IsRegularSystem X } := by
  have hR : 0 < R := hr.trans_le hrR
  have hdiv : 2 ≤ 2 * R / r := (le_div_iff₀ hr).mpr (by linarith)
  have hlog_pos : 0 < Real.logb 2 (2 * R / r + 2) :=
    Real.logb_pos (by norm_num) (by linarith)
  refine ⟨by positivity, fun X _ hX hiso ↦ hX.isRegularSystem_of_isClusterIsometric_dls98 hiso⟩

/-- The regularity radius of the empty family is `0`. -/
@[simp, grind =]
theorem familyRegularityRadius_empty (d : ℕ) (r R : ℝ) :
    familyRegularityRadius d r R ∅ = 0 := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (Real.sInf_nonneg fun _ hρ ↦ hρ.1.le)
  have hle : familyRegularityRadius d r R ∅ ≤ ε / 2 :=
    csInf_le (bddBelow_regularityRadiusSet d r R ∅)
      ⟨half_pos hε, fun _ hX ↦ hX.elim⟩
  linarith

/-- The family regularity radius is always nonnegative. -/
theorem familyRegularityRadius_nonneg (d : ℕ) (r R : ℝ)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    0 ≤ familyRegularityRadius d r R ℱ :=
  Real.sInf_nonneg fun _ hρ ↦ hρ.1.le

/-- Upper-bound principle for `familyRegularityRadius`. -/
theorem familyRegularityRadius_le_of_forall {d : ℕ} {r R ρ : ℝ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} (hρ : 0 < ρ)
    (h : ∀ X ∈ ℱ, IsDeloneSet r R X → IsClusterIsometric X ρ → IsRegularSystem X) :
    familyRegularityRadius d r R ℱ ≤ ρ :=
  csInf_le (bddBelow_regularityRadiusSet d r R ℱ) ⟨hρ, h⟩

/-- Any radius `ρ > familyRegularityRadius d r R ℱ` forces regularity across `(r, R)`-Delone sets
in `ℱ`. -/
theorem isRegularSystem_of_gt_familyRegularityRadius {d : ℕ} {r R ρ : ℝ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hlt : familyRegularityRadius d r R ℱ < ρ) (hXℱ : X ∈ ℱ)
    (hX : IsDeloneSet r R X) (hiso : IsClusterIsometric X ρ) :
    IsRegularSystem X := by
  obtain ⟨ρ₁, ⟨_, hρ₁⟩, hρ₁_lt⟩ :=
    exists_lt_of_csInf_lt ⟨_, dls98_mem_regularityRadiusSet hX.pos_r hX.le_R ℱ⟩ hlt
  exact hρ₁ X hXℱ hX (hiso.of_le hρ₁_lt.le)

/-- Monotonicity of `familyRegularityRadius` under inclusion of families for `0 < r ≤ R`. -/
theorem familyRegularityRadius_mono {d : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {ℱ₁ ℱ₂ : Set (Set (EuclideanSpace ℝ (Fin d)))} (hℱ : ℱ₁ ⊆ ℱ₂) :
    familyRegularityRadius d r R ℱ₁ ≤ familyRegularityRadius d r R ℱ₂ :=
  csInf_le_csInf (bddBelow_regularityRadiusSet d r R ℱ₁)
    ⟨_, dls98_mem_regularityRadiusSet hr hrR ℱ₂⟩
    fun _ ⟨hρ, hall⟩ ↦ ⟨hρ, fun X hX₁ ↦ hall X (hℱ hX₁)⟩

/-- Every family regularity radius is bounded above by the universal `regularityRadius`. -/
theorem familyRegularityRadius_le_regularityRadius (d : ℕ) (r R : ℝ)
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    familyRegularityRadius d r R ℱ ≤ regularityRadius d r R := by
  by_cases h : 0 < r ∧ r ≤ R
  · exact familyRegularityRadius_mono h.1 h.2 (Set.subset_univ ℱ)
  · refine csInf_le_csInf (bddBelow_regularityRadiusSet d r R ℱ)
      ⟨1, zero_lt_one, fun X _ hX _ ↦ (h ⟨hX.pos_r, hX.le_R⟩).elim⟩
      fun _ ⟨hρ, hall⟩ ↦ ⟨hρ, fun X _ ↦ hall X (Set.mem_univ X)⟩

/-- For `0 < r ≤ R`, the regularity radius of a union of two families equals the maximum of their
regularity radii. -/
theorem familyRegularityRadius_union_eq_max {d : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (ℱ₁ ℱ₂ : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    familyRegularityRadius d r R (ℱ₁ ∪ ℱ₂) =
      max (familyRegularityRadius d r R ℱ₁) (familyRegularityRadius d r R ℱ₂) := by
  refine le_antisymm ?_ (max_le
    (familyRegularityRadius_mono hr hrR Set.subset_union_left)
    (familyRegularityRadius_mono hr hrR Set.subset_union_right))
  apply le_of_forall_pos_lt_add
  intro ε hε
  set m : ℝ := max (familyRegularityRadius d r R ℱ₁) (familyRegularityRadius d r R ℱ₂)
  have hm₁ : familyRegularityRadius d r R ℱ₁ < m + ε / 2 := by
    linarith [le_max_left (familyRegularityRadius d r R ℱ₁) (familyRegularityRadius d r R ℱ₂)]
  have hm₂ : familyRegularityRadius d r R ℱ₂ < m + ε / 2 := by
    linarith [le_max_right (familyRegularityRadius d r R ℱ₁) (familyRegularityRadius d r R ℱ₂)]
  obtain ⟨ρ₁, ⟨hρ₁_pos, hρ₁⟩, hρ₁_lt⟩ :=
    exists_lt_of_csInf_lt ⟨_, dls98_mem_regularityRadiusSet hr hrR ℱ₁⟩ hm₁
  obtain ⟨ρ₂, ⟨_hρ₂_pos, hρ₂⟩, hρ₂_lt⟩ :=
    exists_lt_of_csInf_lt ⟨_, dls98_mem_regularityRadiusSet hr hrR ℱ₂⟩ hm₂
  have hm_pos : 0 < m + ε / 2 := by linarith
  have hle_m : familyRegularityRadius d r R (ℱ₁ ∪ ℱ₂) ≤ m + ε / 2 := by
    refine familyRegularityRadius_le_of_forall hm_pos fun X hXℱ hisoX hcl ↦ ?_
    rcases hXℱ with hX₁ | hX₂
    · exact hρ₁ X hX₁ hisoX (hcl.of_le hρ₁_lt.le)
    · exact hρ₂ X hX₂ hisoX (hcl.of_le hρ₂_lt.le)
  linarith

/-- Explicit Dolbilin–Lagarias–Senechal 1998 upper bound on the universal regularity radius
`regularityRadius d r R`. -/
theorem regularityRadius_le_dls98 {d : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    regularityRadius d r R ≤ 2 * R * ((d : ℝ) ^ 2 + 1) * Real.logb 2 (2 * R / r + 2) := by
  have hmem :=
    dls98_mem_regularityRadiusSet hr hrR (Set.univ : Set (Set (EuclideanSpace ℝ (Fin d))))
  exact familyRegularityRadius_le_of_forall hmem.1 hmem.2

/-- Family tower bound on `familyRegularityRadius`: if `0 < r ≤ R`, `0 ≤ B`, and every `2R`-cluster
isometric `(r, R)`-Delone set in `ℱ` has a point `x` with `Ω_x(2R) ≤ B`, then
`familyRegularityRadius d r R ℱ ≤ 2 * (B + 2) * R`. -/
theorem familyRegularityRadius_le_tower {d : ℕ} {r R B : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hB : 0 ≤ B) {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hΩ : ∀ X ∈ ℱ, IsDeloneSet r R X → IsClusterIsometric X (2 * R) →
      ∃ x ∈ X, (deloneClusterOmega X x (2 * R) : ℝ) ≤ B) :
    familyRegularityRadius d r R ℱ ≤ 2 * (B + 2) * R := by
  have hR : 0 < R := hr.trans_le hrR
  have hrad_pos : 0 < 2 * (B + 2) * R := mul_pos (mul_pos zero_lt_two (by linarith)) hR
  refine familyRegularityRadius_le_of_forall hrad_pos fun X hXℱ hX hiso ↦ ?_
  have hle_2R : 2 * R ≤ 2 * (B + 2) * R := by nlinarith
  obtain ⟨x, hx, hxB⟩ := hΩ X hXℱ hX (hiso.of_le hle_2R)
  exact hX.isRegularSystem_of_isClusterIsometric_of_omega_le hx hxB hiso

end RegularityRadius

end PaperLib.EuclideanGeometry
