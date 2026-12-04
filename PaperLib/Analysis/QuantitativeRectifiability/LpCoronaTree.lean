module

public import PaperLib.Analysis.QuantitativeRectifiability.SymmetryFlatness
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Subspace angle, `coordProj`, and `coronaTop`. -/

@[expose] public section

open Set InnerProductSpace
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {m d : ℕ}

private theorem proj_pyth (V : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (v : EuclideanSpace ℝ (Fin m)) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ V) :
    ‖v - V.starProjection v‖ ^ 2 + ‖V.starProjection v - u‖ ^ 2 = ‖v - u‖ ^ 2 := by
  have h := norm_add_sq_real (v - V.starProjection v) (V.starProjection v - u)
  rw [sub_add_sub_cancel, V.starProjection_inner_eq_zero v _
    (V.sub_mem (V.starProjection_apply_mem v) hu)] at h; linarith

theorem norm_sub_starProjection_le_of_mem (V : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (v : EuclideanSpace ℝ (Fin m)) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ V) :
    ‖v - V.starProjection v‖ ≤ ‖v - u‖ := by
  have h := proj_pyth V v hu
  nlinarith [norm_nonneg (v - V.starProjection v), norm_nonneg (v - u)]

section

variable (V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin m)))

/-- Angle from `V₁` to `V₂`. -/
noncomputable def subspaceAngle : ℝ :=
  sSup {r : ℝ | ∃ v ∈ V₁, ‖v‖ ≤ 1 ∧ r = ‖v - V₂.starProjection v‖}

private theorem ang_le {c : ℝ} (h : ∀ v ∈ V₁, ‖v‖ ≤ 1 → ‖v - V₂.starProjection v‖ ≤ c) :
    subspaceAngle V₁ V₂ ≤ c :=
  csSup_le ⟨0, 0, V₁.zero_mem, by simp, by simp⟩ fun _ ⟨v, hv, hvn, hr⟩ ↦ hr ▸ h v hv hvn

private theorem le_ang {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ V₁) (hn : ‖v‖ ≤ 1) :
    ‖v - V₂.starProjection v‖ ≤ subspaceAngle V₁ V₂ :=
  le_csSup ⟨1, fun _ ⟨w, _, hw, hr⟩ ↦
    hr ▸ (norm_sub_starProjection_le_of_mem V₂ w V₂.zero_mem).trans (by simpa)⟩ ⟨v, hv, hn, rfl⟩

theorem norm_sub_starProjection_le_subspaceAngle {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ V₁) :
    ‖v - V₂.starProjection v‖ ≤ subspaceAngle V₁ V₂ * ‖v‖ := by
  by_cases h0 : v = 0
  · simp [h0]
  · have hp : 0 < ‖v‖ := norm_pos_iff.mpr h0
    have h := le_ang V₁ V₂ (V₁.smul_mem ‖v‖⁻¹ hv) (by simp [norm_smul, h0])
    simpa [← smul_sub, norm_smul, inv_mul_le_iff₀ hp, mul_comm] using h

theorem subspaceAngle_triangle (V₃ : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    subspaceAngle V₁ V₃ ≤ subspaceAngle V₁ V₂ + subspaceAngle V₂ V₃ :=
  ang_le _ _ fun v hv₁ hvn ↦ by
    let w := V₂.starProjection v
    have h := norm_add_le (v - w) (w - V₃.starProjection w); rw [sub_add_sub_cancel] at h
    linarith [le_ang V₁ V₂ hv₁ hvn, norm_sub_starProjection_le_of_mem V₃ v
      (V₃.starProjection_apply_mem w), le_ang V₂ V₃ (V₂.starProjection_apply_mem v)
      ((V₂.norm_starProjection_apply_le v).trans hvn)]

end

theorem subspaceAngle_le_of_bilateralFlat {E : Set (EuclideanSpace ℝ (Fin m))}
    {x_p x_c : EuclideanSpace ℝ (Fin m)} {t_p t_c A ε : ℝ}
    {V_p V_c : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hx_c : x_c ∈ E) (ht_c : 0 < t_c) (ht_eq : t_p = 16 * t_c)
    (hdist_pc : dist x_c x_p < 2 * t_p) (hA : 32 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hflat_p : IsBilateralFlat m d E x_p t_p A ε x_p V_p)
    (hflat_c : IsBilateralFlat m d E x_c t_c A ε x_c V_c) :
    subspaceAngle V_c V_p ≤ 33 * ε :=
  ang_le _ _ fun v hv hvn ↦ by
    let z := t_c • v
    have hzx : dist (x_c + z) x_c ≤ t_c := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_c.le]; nlinarith
    obtain ⟨y, hyE, hdy⟩ := hflat_c.2.2 z (V_c.smul_mem _ hv) (by nlinarith)
    obtain ⟨u₀, hu₀, hdu₀⟩ := hflat_p.2.1 x_c hx_c (by nlinarith)
    obtain ⟨u₁, hu₁, hdu₁⟩ := hflat_p.2.1 y hyE (by
      nlinarith [dist_triangle y x_c x_p, dist_triangle y (x_c + z) x_c, dist_comm y (x_c + z)])
    have h1 := norm_sub_starProjection_le_of_mem V_p z (V_p.sub_mem hu₁ hu₀)
    have h2 : ‖z - (u₁ - u₀)‖ ≤ _ :=
      Eq.trans_le (by congr 1; abel) (norm_add_le (x_c + z - (x_p + u₁)) (x_p + u₀ - x_c))
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ht_c.le] at h1
    simp only [← dist_eq_norm] at h1 h2 ⊢
    nlinarith [dist_triangle (x_c + z) y (x_p + u₁), dist_comm (x_p + u₀) x_c]

section

variable {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))} (hV : Module.finrank ℝ V = d)

/-- Embedding onto `V`. -/
noncomputable def subspaceEmbed : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  V.subtypeₗᵢ.comp ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).repr.symm.toLinearIsometry

theorem subspaceEmbed_mem (w : EuclideanSpace ℝ (Fin d)) : subspaceEmbed hV w ∈ V :=
  (((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).repr.symm w).2

/-- Projection onto `V`. -/
noncomputable def coordProj (x₀ y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).repr (V.orthogonalProjectionOnto (y - x₀))

theorem subspaceEmbed_coordProj (x₀ y : EuclideanSpace ℝ (Fin m)) :
    subspaceEmbed hV (coordProj hV x₀ y) = V.starProjection (y - x₀) := by
  rw [V.starProjection_apply]; simp [subspaceEmbed, coordProj]

@[simp] theorem coordProj_subspaceEmbed (x₀ : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) : coordProj hV x₀ (x₀ + subspaceEmbed hV w) = w :=
  (subspaceEmbed hV).injective <| by
    rw [subspaceEmbed_coordProj, add_sub_cancel_left,
      V.starProjection_eq_self_iff.mpr (subspaceEmbed_mem hV w)]

@[simp] theorem coordProj_self (x₀ : EuclideanSpace ℝ (Fin m)) : coordProj hV x₀ x₀ = 0 := by
  simp [coordProj]

theorem norm_coordProj_sub (x₀ y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ‖coordProj hV x₀ y₁ - coordProj hV x₀ y₂‖ = ‖V.starProjection (y₁ - y₂)‖ := by
  rw [← (subspaceEmbed hV).norm_map, map_sub, subspaceEmbed_coordProj, subspaceEmbed_coordProj,
    ← map_sub]; congr 2; abel

theorem dist_coordProj_le (x₀ y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    dist (coordProj hV x₀ y₁) (coordProj hV x₀ y₂) ≤ dist y₁ y₂ := by
  rw [dist_eq_norm, dist_eq_norm, norm_coordProj_sub]; exact V.norm_starProjection_apply_le _

end

section

variable {V_S V_R : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
  (hS : Module.finrank ℝ V_S = d) (hR : Module.finrank ℝ V_R = d)

/-- Linear transition from `V_R` to `V_S`. -/
noncomputable def transitionLinear : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ V_S).reindex (finCongr hS)).repr.toLinearMap.comp
    (V_S.orthogonalProjectionOnto.toLinearMap.comp (subspaceEmbed hR).toLinearMap)

theorem norm_transitionLinear_eq (w : EuclideanSpace ℝ (Fin d)) :
    ‖transitionLinear hS hR w‖ = ‖V_S.starProjection (subspaceEmbed hR w)‖ := by
  rw [V_S.starProjection_apply]; simp [transitionLinear]

theorem norm_transitionLinear_ge (w : EuclideanSpace ℝ (Fin d)) :
    (1 - subspaceAngle V_R V_S) * ‖w‖ ≤ ‖transitionLinear hS hR w‖ := by
  let v := subspaceEmbed hR w
  have h1 := norm_sub_starProjection_le_subspaceAngle V_R V_S (subspaceEmbed_mem hR w)
  have h2 := norm_add_le (V_S.starProjection v) (v - V_S.starProjection v)
  rw [norm_transitionLinear_eq]; rw [add_sub_cancel] at h2
  rw [(subspaceEmbed hR).norm_map] at h1 h2; linarith

/-- Affine transition from `V_R` to `V_S`. -/
noncomputable def transitionAffine (x_S x_R : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  coordProj hS x_S (x_R + subspaceEmbed hR w)

private theorem ta_add (x_S x_R : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin d)) :
    transitionAffine hS hR x_S x_R w = coordProj hS x_S x_R + transitionLinear hS hR w := by
  simp [transitionAffine, coordProj, transitionLinear, add_sub_right_comm]

theorem exists_lift_coordProj_eq (hang : subspaceAngle V_R V_S < 1)
    (x_S x_R : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d), coordProj hS x_S (x_R + subspaceEmbed hR w) = u := by
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp fun a b hab ↦ by
    have h := norm_transitionLinear_ge hS hR (a - b)
    rw [map_sub, hab, sub_self, norm_zero] at h
    simpa [sub_eq_zero] using (by nlinarith : ‖a - b‖ ≤ 0)) (u - coordProj hS x_S x_R)
  exact ⟨w, (ta_add hS hR x_S x_R w).trans (by rw [hw, add_sub_cancel])⟩

end

theorem volume_image_transitionAffine_le (hd : 1 ≤ d)
    {V_S V_R : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hS : Module.finrank ℝ V_S = d) (hR : Module.finrank ℝ V_R = d)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hgt : η < subspaceAngle V_R V_S)
    (x_S x_R : EuclideanSpace ℝ (Fin m)) (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume (transitionAffine hS hR x_S x_R '' s) ≤
      ENNReal.ofReal (1 - η ^ 2 / 2) * volume s := by
  rw [show transitionAffine hS hR x_S x_R =
      (coordProj hS x_S x_R + ·) ∘ transitionLinear hS hR from funext (ta_add hS hR x_S x_R),
    image_comp, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap]
  gcongr
  obtain ⟨v, hv, hvl, hr⟩ : ∃ v ∈ V_R, ‖v‖ ≤ 1 ∧ η < ‖v - V_S.starProjection v‖ := by
    by_contra h; exact hgt.not_ge (ang_le _ _ fun v hv hvl ↦ by grind)
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hr; linarith
  let v₀ := ‖v‖⁻¹ • v
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀, norm_smul, hvp.ne']
  have hsub : ‖v‖ * ‖v₀ - V_S.starProjection v₀‖ = ‖v - V_S.starProjection v‖ := by
    simp [v₀, ← smul_sub, norm_smul, hvp.ne']
  have hpyth := proj_pyth V_S v₀ V_S.zero_mem; simp only [sub_zero, hv₀] at hpyth
  let f := transitionLinear hS hR
  let u₀ := ‖v‖⁻¹ • coordProj hR 0 v
  have hu₀ : subspaceEmbed hR u₀ = v₀ := by
    simp [u₀, v₀, subspaceEmbed_coordProj, V_R.starProjection_eq_self_iff.mpr hv]
  let i₀ : Fin d := ⟨0, hd⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict fun _ ↦ u₀) :=
    ⟨fun _ ↦ by simpa [hu₀, hv₀] using ((subspaceEmbed hR).norm_map u₀).symm,
      fun ⟨_, rfl⟩ ⟨_, rfl⟩ h ↦ (h rfl).elim⟩
  obtain ⟨e, he⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let b := gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) (f ∘ e)
  rw [show |f.det| = |f.det * b.toBasis.det e| by
      rw [abs_mul, show |b.toBasis.det e| = 1 from b.det_to_matrix_orthonormalBasis e, mul_one],
    ← b.toBasis.det_comp, gramSchmidtOrthonormalBasis_det, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (g := fun i ↦ if i = i₀ then 1 - η ^ 2 / 2 else 1)
    (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq (by simp)
  refine (abs_real_inner_le_norm (b i) (f (e i))).trans ?_
  rw [b.orthonormal.1 i, one_mul, norm_transitionLinear_eq]
  split_ifs with hi
  · rw [hi, he i₀ rfl, hu₀]
    have h2 : η ^ 2 ≤ 1 := by nlinarith
    have h3 : η < ‖v₀ - V_S.starProjection v₀‖ := by nlinarith
    have h4 : η ^ 2 ≤ ‖v₀ - V_S.starProjection v₀‖ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (η ^ 2 / 2), norm_nonneg (V_S.starProjection v₀)]
  · simpa [e.orthonormal.1 i] using V_S.norm_starProjection_apply_le (subspaceEmbed hR (e i))

section

variable {E : Set (EuclideanSpace ℝ (Fin m))} (T : DyadicCubeTree m E)

theorem DyadicCubeTree.anc_comp_eq {k₁ k₂ : ℤ} {a b c : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hk : k₂ = k₁ + a) (hc : c = a + b) : T.anc k₁ a (T.anc k₂ b z) = T.anc k₁ c z := by
  subst hk hc; exact (T.anc_add k₁ a b z).symm

theorem DyadicCubeTree.parent_anc_eq {k₁ k₂ : ℤ} {a b : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hk : k₂ = k₁ + 1) (ha : a = b + 1) : T.parent k₁ (T.anc k₂ b z) = T.anc k₁ a z := by
  subst hk ha; simpa [T.anc_succ k₁ 0, Nat.add_comm] using (T.anc_add k₁ 1 b z).symm

/-- Descendants at depth `n`. -/
noncomputable def DyadicCubeTree.descFinset (k₀ : ℤ) (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin m)) :
    Finset (EuclideanSpace ℝ (Fin m)) :=
  ((T.finite_net_inter_ball (k₀ + n) x₀ (2 * christScale k₀)).subset
    (t := {z | z ∈ T.net (k₀ + n) ∧ T.anc k₀ n z = x₀}) fun z ⟨hz, ha⟩ ↦
      ⟨hz, Metric.mem_ball.mpr (ha ▸ (T.dist_anc_le_const hz).trans_lt
        (by linarith [christScale_pos k₀]))⟩).toFinset

theorem DyadicCubeTree.mem_descFinset {k₀ : ℤ} {n : ℕ} {x₀ z : EuclideanSpace ℝ (Fin m)} :
    z ∈ T.descFinset k₀ n x₀ ↔ z ∈ T.net (k₀ + n) ∧ T.anc k₀ n z = x₀ := by
  simp [DyadicCubeTree.descFinset]

theorem DyadicCubeTree.cube_eq_biUnion_descFinset {k₀ : ℤ} (n : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ T.net k₀) :
    T.cube k₀ x₀ = ⋃ z ∈ T.descFinset k₀ n x₀, T.cube (k₀ + n) z := by
  rw [T.cube_eq_biUnion_desc n hx₀]; ext y; simp [T.mem_descFinset]

end

theorem DyadicCubeTree.sum_measure_subset_descFinset_le {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (T : DyadicCubeTree m E)
    (hE : IsADRegularSetWith d C E) {k₀ : ℤ} (n : ℕ) {x₀ : EuclideanSpace ℝ (Fin m)}
    (hscale : ENNReal.ofReal (10 * christScale k₀) ≤ Metric.ediam E)
    {S : Finset (EuclideanSpace ℝ (Fin m))} (hS : S ⊆ T.descFinset k₀ n x₀)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : ∀ z ∈ S, T.cube (k₀ + n) z ⊆ U) :
    ∑ z ∈ S, μH[d] (T.cube (k₀ + n) z) ≤ μH[d] U := by
  rw [← measure_biUnion_finset₀ (fun z₁ h₁ z₂ h₂ hne ↦ measure_mono_null (fun y hy ↦
      mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨z₁, (T.mem_descFinset.mp (hS h₁)).1,
        mem_iUnion₂.mpr ⟨z₂, ⟨(T.mem_descFinset.mp (hS h₂)).1, hne.symm⟩, hy⟩⟩⟩)
      (T.measure_overlapSet_eq_zero hE hscale))
    fun z _ ↦ (T.measurableSet_cube _ z).nullMeasurableSet]
  exact measure_mono (iUnion₂_subset hU)

section

variable {E : Set (EuclideanSpace ℝ (Fin m))} (T : DyadicCubeTree m E)
  (isGood : ℤ → EuclideanSpace ℝ (Fin m) → Prop)
  (plane : ℤ → EuclideanSpace ℝ (Fin m) → Submodule ℝ (EuclideanSpace ℝ (Fin m)))
  (η : ℝ) (k₀ : ℤ)

/-- Corona top at depth `n`. -/
noncomputable def coronaTop (n : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    Option (ℕ × EuclideanSpace ℝ (Fin m)) :=
  match n with
  | 0 => by classical exact if isGood k₀ z then some (0, z) else none
  | n + 1 => by
    classical
    exact if isGood (k₀ + (n + 1 : ℕ)) z then
      match coronaTop n (T.parent (k₀ + n) z) with
      | none => some (n + 1, z)
      | some (nS, xS) =>
        if subspaceAngle (plane (k₀ + (n + 1 : ℕ)) z) (plane (k₀ + nS) xS) ≤ η then
          some (nS, xS) else some (n + 1, z)
    else none

/-- Stopping cube at depth `n`. -/
def isStoppingCube (n : ℕ) (z : EuclideanSpace ℝ (Fin m)) : Prop :=
  ¬ isGood (k₀ + n) z ∨ coronaTop T isGood plane η k₀ n z = some (n, z)

theorem coronaTop_zero_of_good {z : EuclideanSpace ℝ (Fin m)} (hg : isGood k₀ z) :
    coronaTop T isGood plane η k₀ 0 z = some (0, z) := by rw [coronaTop]; grind

theorem coronaTop_succ_of_good_none (n : ℕ) {z : EuclideanSpace ℝ (Fin m)}
    (hg : isGood (k₀ + (n + 1 : ℕ)) z)
    (hpar : coronaTop T isGood plane η k₀ n (T.parent (k₀ + n) z) = none) :
    coronaTop T isGood plane η k₀ (n + 1) z = some (n + 1, z) := by rw [coronaTop]; grind

theorem coronaTop_succ_of_good_some_le (n nS : ℕ) {z xS : EuclideanSpace ℝ (Fin m)}
    (hg : isGood (k₀ + (n + 1 : ℕ)) z)
    (hpar : coronaTop T isGood plane η k₀ n (T.parent (k₀ + n) z) = some (nS, xS))
    (hang : subspaceAngle (plane (k₀ + (n + 1 : ℕ)) z) (plane (k₀ + nS) xS) ≤ η) :
    coronaTop T isGood plane η k₀ (n + 1) z = some (nS, xS) := by rw [coronaTop]; grind

theorem coronaTop_succ_of_good_some_gt (n nS : ℕ) {z xS : EuclideanSpace ℝ (Fin m)}
    (hg : isGood (k₀ + (n + 1 : ℕ)) z)
    (hpar : coronaTop T isGood plane η k₀ n (T.parent (k₀ + n) z) = some (nS, xS))
    (hang : ¬ subspaceAngle (plane (k₀ + (n + 1 : ℕ)) z) (plane (k₀ + nS) xS) ≤ η) :
    coronaTop T isGood plane η k₀ (n + 1) z = some (n + 1, z) := by rw [coronaTop]; grind

theorem coronaTop_eq_none_iff (n : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    coronaTop T isGood plane η k₀ n z = none ↔ ¬ isGood (k₀ + n) z := by
  cases n with
  | zero => rw [coronaTop]; grind
  | succ n =>
    rw [coronaTop]
    rcases coronaTop T isGood plane η k₀ n (T.parent (k₀ + n) z) with _ | ⟨_, _⟩ <;> grind

theorem coronaTop_isGood_of_eq_some {n nS : ℕ} {z xS : EuclideanSpace ℝ (Fin m)}
    (h : coronaTop T isGood plane η k₀ n z = some (nS, xS)) : isGood (k₀ + n) z := by
  have h1 := coronaTop_eq_none_iff T isGood plane η k₀ n z; grind

private theorem ct_succ_some {n nS : ℕ} {z xS : EuclideanSpace ℝ (Fin m)}
    (h : coronaTop T isGood plane η k₀ (n + 1) z = some (nS, xS)) :
    (nS = n + 1 ∧ xS = z) ∨
      (coronaTop T isGood plane η k₀ n (T.parent (k₀ + n) z) = some (nS, xS) ∧
        subspaceAngle (plane (k₀ + (n + 1 : ℕ)) z) (plane (k₀ + nS) xS) ≤ η) := by
  rw [coronaTop] at h
  rcases hpar : coronaTop T isGood plane η k₀ n (T.parent (k₀ + n) z) with _ | ⟨_, _⟩ <;>
    (rw [hpar] at h; grind)

theorem coronaTop_le_and_anc {n nS : ℕ} {z xS : EuclideanSpace ℝ (Fin m)}
    (h : coronaTop T isGood plane η k₀ n z = some (nS, xS)) :
    nS ≤ n ∧ T.anc (k₀ + nS) (n - nS) z = xS ∧
      coronaTop T isGood plane η k₀ nS xS = some (nS, xS) ∧
      (0 ≤ η → subspaceAngle (plane (k₀ + n) z) (plane (k₀ + nS) xS) ≤ η) := by
  have h0 {V} (hη : 0 ≤ η) : subspaceAngle (m := m) V V ≤ η :=
    ang_le _ _ fun _ hv _ ↦ (norm_sub_starProjection_le_of_mem _ _ hv).trans (by simpa)
  induction n generalizing z with
  | zero =>
    obtain ⟨rfl, rfl⟩ : nS = 0 ∧ xS = z := by rw [coronaTop] at h; grind
    exact ⟨le_rfl, by simp, h, h0⟩
  | succ n ih =>
    rcases ct_succ_some T isGood plane η k₀ h with ⟨rfl, rfl⟩ | ⟨hpar, hang⟩
    · exact ⟨le_rfl, by simp, h, h0⟩
    · obtain ⟨hle, hanc, htop, _⟩ := ih hpar
      refine ⟨by omega, ?_, htop, fun _ ↦ hang⟩
      rw [Nat.succ_sub hle, T.anc_succ, show k₀ + nS + ↑(n - nS) = k₀ + n by omega, hanc]

theorem coronaTop_eq_some_of_between {n nS r : ℕ} {z xS : EuclideanSpace ℝ (Fin m)}
    (h : coronaTop T isGood plane η k₀ n z = some (nS, xS)) (hr1 : nS ≤ r) (hr2 : r ≤ n) :
    coronaTop T isGood plane η k₀ r (T.anc (k₀ + r) (n - r) z) = some (nS, xS) := by
  induction n, hr2 using Nat.le_induction generalizing z with
  | base => simpa using h
  | succ k hle ih =>
    rcases ct_succ_some T isGood plane η k₀ h with ⟨rfl, rfl⟩ | ⟨hpar, _⟩
    · omega
    · rw [Nat.succ_sub hle, T.anc_succ, show k₀ + r + ↑(k - r) = k₀ + k by omega]; exact ih hpar

end

end MeasureTheory
