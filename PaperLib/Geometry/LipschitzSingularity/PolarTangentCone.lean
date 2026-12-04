module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Polar Coordinates, Strict Transforms, and Whitney Tangent Cones

Polar-coordinate geometry and positive (Whitney $C_3$ / Bouligand) tangent cone identities at the
origin of real normed spaces, together with tangent-cone computations for perturbed
weighted-homogeneous orbits on `EuclideanSpace 𝕜 (Fin N)` over any `[RCLike 𝕜]`.

## Main declarations

* `LipschitzSingularity.germLink`, `LipschitzSingularity.polarMap`,
  `LipschitzSingularity.radialCone`, `LipschitzSingularity.polarStrictTransform`,
  `LipschitzSingularity.zeroRadiusLink`: spherical links, polar coordinate map, radial cones,
  polar strict transforms, and zero-radius links `Link₀[X]` with closedness, compactness under
  `[ProperSpace E]`, monotonicity, union compatibility, and `zeroRadiusLink_radialCone`.
* `LipschitzSingularity.posTangentConeAt_zero_mono`,
  `LipschitzSingularity.posTangentConeAt_zero_union`,
  `LipschitzSingularity.mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink`,
  `LipschitzSingularity.posTangentConeAt_zero_sdiff_zero_eq`,
  `LipschitzSingularity.zero_mem_closure_sdiff_iff_zeroRadiusLink_nonempty`,
  `LipschitzSingularity.posTangentConeAt_zero_eq_radialCone_zeroRadiusLink`,
  `LipschitzSingularity.zeroRadiusLink_posTangentConeAt_zero`,
  `LipschitzSingularity.posTangentConeAt_zero_idempotent`,
  `LipschitzSingularity.posTangentConeAt_zero_radialCone`: polar characterization and idempotence
  of `posTangentConeAt X 0`.
* `LipschitzSingularity.weightedScale`, `LipschitzSingularity.coordTruncProj`,
  `LipschitzSingularity.perturbedWeightedOrbit`,
  `LipschitzSingularity.posTangentConeAt_zero_perturbedWeightedOrbit`,
  `LipschitzSingularity.exists_posTangentConeAt_zero_perturbedWeightedOrbit`,
  `LipschitzSingularity.posTangentConeAt_zero_perturbedWeightedOrbit_subset_halfPlane`:
  weighted scaling, coordinate truncation, and exact tangent cones of perturbed
  weighted-homogeneous orbits.
* `LipschitzSingularity.betaHorn`, `LipschitzSingularity.posTangentConeAt_zero_betaHorn`,
  `LipschitzSingularity.unitCone3D`, `LipschitzSingularity.posTangentConeAt_zero_unitCone3D`:
  concrete `EuclideanSpace ℝ (Fin 3)` witnesses (`β`-horns and the standard 3D circular cone).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology NNReal

namespace LipschitzSingularity

/-! ### Links, polar coordinates, radial cones, and strict transforms -/

section GermLink

variable {E : Type*} [NormedAddCommGroup E]

/-- The link of a subset `X ⊆ E` at radius `ε`, given by `X ∩ Metric.sphere 0 ε`. -/
def germLink (X : Set E) (ε : ℝ) : Set E := X ∩ sphere 0 ε

theorem germLink_def (X : Set E) (ε : ℝ) : germLink X ε = X ∩ sphere 0 ε := rfl

@[simp, grind =]
theorem mem_germLink_iff {X : Set E} {ε : ℝ} {x : E} : x ∈ germLink X ε ↔ x ∈ X ∧ ‖x‖ = ε := by
  simp [germLink_def]

/-- Taking links at radius `ε` is monotone in the set `X`. -/
theorem germLink_mono {X Y : Set E} (hXY : X ⊆ Y) (ε : ℝ) : germLink X ε ⊆ germLink Y ε :=
  inter_subset_inter_left _ hXY

end GermLink

section Polar

/-- The polar coordinate map `(s, r) ↦ r • (s : E)` from `Metric.sphere (0 : E) 1 × ℝ` to `E`. -/
def polarMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : sphere (0 : E) 1 × ℝ → E :=
  fun p ↦ p.2 • (p.1 : E)

theorem polarMap_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    polarMap E = fun p ↦ p.2 • (p.1 : E) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
theorem polarMap_apply (p : sphere (0 : E) 1 × ℝ) : polarMap E p = p.2 • (p.1 : E) := rfl

/-- The polar coordinate map is continuous. -/
theorem continuous_polarMap : Continuous (polarMap E) :=
  continuous_snd.smul (continuous_subtype_val.comp continuous_fst)

/-- On non-negative radii, the norm of `polarMap E p` equals the radius `p.2`. -/
theorem norm_polarMap_of_nonneg {p : sphere (0 : E) 1 × ℝ} (hr : 0 ≤ p.2) :
    ‖polarMap E p‖ = p.2 := by
  simp [polarMap_apply, norm_smul, Real.norm_of_nonneg hr, mem_sphere_zero_iff_norm.mp p.1.2]

private lemma norm_inv_smul_mem_sphere {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma polarMap_ne_zero_of_pos {s : sphere (0 : E) 1} {r : ℝ} (hr : 0 < r) :
    polarMap E (s, r) ≠ 0 := fun h ↦ by
  have hnorm : ‖polarMap E (s, r)‖ = r := norm_polarMap_of_nonneg hr.le
  rw [h, norm_zero] at hnorm; exact hr.ne hnorm

/-- The radial cone over a subset `L` of the unit sphere, defined as
`polarMap E '' (L ×ˢ Set.Ici 0)`. -/
def radialCone (L : Set (sphere (0 : E) 1)) : Set E := polarMap E '' (L ×ˢ Ici (0 : ℝ))

theorem radialCone_def (L : Set (sphere (0 : E) 1)) :
    radialCone L = polarMap E '' (L ×ˢ Ici (0 : ℝ)) := rfl

@[simp, grind =]
theorem mem_radialCone_iff {L : Set (sphere (0 : E) 1)} {x : E} :
    x ∈ radialCone L ↔ ∃ s ∈ L, ∃ r : ℝ, 0 ≤ r ∧ r • (s : E) = x :=
  ⟨fun ⟨⟨s, r⟩, ⟨hs, hr⟩, h⟩ ↦ ⟨s, hs, r, hr, h⟩, fun ⟨s, hs, r, hr, h⟩ ↦ ⟨(s, r), ⟨hs, hr⟩, h⟩⟩

/-- The origin belongs to `radialCone L` whenever `L` is nonempty. -/
theorem zero_mem_radialCone {L : Set (sphere (0 : E) 1)} (hL : L.Nonempty) :
    (0 : E) ∈ radialCone L := by
  rcases hL with ⟨s, hs⟩
  exact mem_radialCone_iff.mpr ⟨s, hs, 0, le_rfl, zero_smul ℝ _⟩

/-- Every radial cone is closed under non-negative real scalar multiplication. -/
theorem smul_mem_radialCone {L : Set (sphere (0 : E) 1)} {x : E} {t : ℝ}
    (ht : 0 ≤ t) (hx : x ∈ radialCone L) : t • x ∈ radialCone L := by
  rcases mem_radialCone_iff.mp hx with ⟨s, hs, r, hr, rfl⟩
  exact mem_radialCone_iff.mpr ⟨s, hs, t * r, mul_nonneg ht hr, mul_smul t r _⟩

/-- Positive scalar multiplication preserves membership in `radialCone L`. -/
theorem smul_mem_radialCone_iff {L : Set (sphere (0 : E) 1)} {x : E} {t : ℝ} (ht : 0 < t) :
    t • x ∈ radialCone L ↔ x ∈ radialCone L :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ ht.ne'] using smul_mem_radialCone (inv_nonneg.mpr ht.le) h,
    smul_mem_radialCone ht.le⟩

/-- At any positive radius `ε`, the link of `radialCone L` is the `ε`-scaled copy of `L`. -/
theorem germLink_radialCone {L : Set (sphere (0 : E) 1)} {ε : ℝ} (hε : 0 < ε) :
    germLink (radialCone L) ε = (fun s : sphere (0 : E) 1 ↦ ε • (s : E)) '' L := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨s, hs, h⟩ ↦ h ▸ mem_germLink_iff.mpr
    ⟨mem_radialCone_iff.mpr ⟨s, hs, ε, hε.le, rfl⟩, norm_polarMap_of_nonneg (p := (s, ε)) hε.le⟩⟩
  rcases mem_germLink_iff.mp hx with ⟨hcone, hnorm⟩
  rcases mem_radialCone_iff.mp hcone with ⟨s, hs, r, hr, rfl⟩
  have h1 : ‖r • (s : E)‖ = r := norm_polarMap_of_nonneg (p := (s, r)) hr
  exact ⟨s, hs, by rw [← h1, hnorm]⟩

private lemma radialCone_sdiff_zero_eq (L : Set (sphere (0 : E) 1)) :
    radialCone L \ {0} = polarMap E '' (L ×ˢ Ioi (0 : ℝ)) := by
  ext v
  constructor
  · rintro ⟨hv_cone, hv0⟩
    rcases mem_radialCone_iff.mp hv_cone with ⟨s, hs, r, hr, rfl⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr fun h ↦
      hv0 (by rw [← h, zero_smul]; exact mem_singleton 0)
    exact ⟨(s, r), ⟨hs, hr_pos⟩, rfl⟩
  · rintro ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
    exact ⟨mem_radialCone_iff.mpr ⟨s, hs, r, hr.le, rfl⟩,
      by simpa using polarMap_ne_zero_of_pos (E := E) hr⟩

/-- The radial cone over a closed subset of the unit sphere is closed in `E`. -/
theorem isClosed_radialCone {L : Set (sphere (0 : E) 1)} (hL : IsClosed L) :
    IsClosed (radialCone L) := by
  rw [← isSeqClosed_iff_isClosed]
  intro x y hx hxy
  rcases eq_or_ne y 0 with rfl | hy
  · rcases mem_radialCone_iff.mp (hx 0) with ⟨s₀, hs₀, -, -, -⟩
    exact zero_mem_radialCone ⟨s₀, hs₀⟩
  · choose s hs r hr hsr using fun n ↦ mem_radialCone_iff.mp (hx n)
    have hr_tend : Tendsto r atTop (𝓝 ‖y‖) :=
      hxy.norm.congr fun n ↦ by rw [← hsr n]; exact norm_polarMap_of_nonneg (p := (s n, r n)) (hr n)
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hs_eq : ∀ᶠ n in atTop, (r n)⁻¹ • x n = (s n : E) :=
      (hr_tend.eventually_ne hny).mono fun n hrn ↦ by rw [← hsr n, inv_smul_smul₀ hrn]
    let s₀ : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, norm_inv_smul_mem_sphere hy⟩
    have hs₀ : s₀ ∈ L := hL.mem_of_tendsto
      (tendsto_subtype_rng.mpr (((hr_tend.inv₀ hny).smul hxy).congr' hs_eq))
      (Eventually.of_forall hs)
    exact mem_radialCone_iff.mpr ⟨s₀, hs₀, ‖y‖, norm_nonneg y, smul_inv_smul₀ hny y⟩

/-- The polar strict transform of `X ⊆ E`, defined as the closure in `Metric.sphere (0 : E) 1 × ℝ`
of the positive-radius polar preimage of `X \ {0}`. -/
def polarStrictTransform (X : Set E) : Set (sphere (0 : E) 1 × ℝ) :=
  closure ((polarMap E ⁻¹' (X \ {0})) ∩ (univ ×ˢ Ioi (0 : ℝ)))

theorem polarStrictTransform_def (X : Set E) :
    polarStrictTransform X = closure ((polarMap E ⁻¹' (X \ {0})) ∩ (univ ×ˢ Ioi (0 : ℝ))) := rfl

/-- The polar strict transform is closed in `Metric.sphere (0 : E) 1 × ℝ`. -/
theorem isClosed_polarStrictTransform (X : Set E) : IsClosed (polarStrictTransform X) :=
  isClosed_closure

/-- Taking polar strict transforms is monotone in `X`. -/
theorem polarStrictTransform_mono {X Y : Set E} (hXY : X ⊆ Y) :
    polarStrictTransform X ⊆ polarStrictTransform Y :=
  closure_mono <| inter_subset_inter_left _ <| preimage_mono <| sdiff_subset_sdiff_left hXY

/-- The polar strict transform distributes over finite unions. -/
theorem polarStrictTransform_union (X Y : Set E) :
    polarStrictTransform (X ∪ Y) = polarStrictTransform X ∪ polarStrictTransform Y := by
  simp only [polarStrictTransform_def, union_sdiff_distrib, preimage_union,
    union_inter_distrib_right, closure_union]

/-- The zero-radius link `Link₀[X]` of a subset `X ⊆ E`, consisting of unit directions `s`
such that `(s, 0)` belongs to `polarStrictTransform X`. -/
def zeroRadiusLink (X : Set E) : Set (sphere (0 : E) 1) :=
  {s | (s, (0 : ℝ)) ∈ polarStrictTransform X}

theorem zeroRadiusLink_def (X : Set E) :
    zeroRadiusLink X = {s | (s, (0 : ℝ)) ∈ polarStrictTransform X} := rfl

@[simp, grind =]
theorem mem_zeroRadiusLink_iff {X : Set E} {s : sphere (0 : E) 1} :
    s ∈ zeroRadiusLink X ↔ (s, (0 : ℝ)) ∈ polarStrictTransform X := Iff.rfl

/-- The zero-radius link of any set is closed in the unit sphere. -/
theorem isClosed_zeroRadiusLink (X : Set E) : IsClosed (zeroRadiusLink X) :=
  (isClosed_polarStrictTransform X).preimage (continuous_id.prodMk continuous_const)

/-- In a proper real normed space (in particular, any finite-dimensional real normed space),
the zero-radius link of any set is compact. -/
theorem isCompact_zeroRadiusLink [ProperSpace E] (X : Set E) : IsCompact (zeroRadiusLink X) :=
  (isClosed_zeroRadiusLink X).isCompact

/-- Taking zero-radius links is monotone in `X`. -/
theorem zeroRadiusLink_mono {X Y : Set E} (hXY : X ⊆ Y) : zeroRadiusLink X ⊆ zeroRadiusLink Y :=
  fun _ hs ↦ polarStrictTransform_mono hXY hs

/-- The zero-radius link distributes over finite unions. -/
theorem zeroRadiusLink_union (X Y : Set E) :
    zeroRadiusLink (X ∪ Y) = zeroRadiusLink X ∪ zeroRadiusLink Y := by
  ext s; simp [mem_zeroRadiusLink_iff, polarStrictTransform_union]

/-- The zero-radius link of the radial cone over a closed subset `L` of the unit sphere
is `L` itself. -/
theorem zeroRadiusLink_radialCone {L : Set (sphere (0 : E) 1)} (hL : IsClosed L) :
    zeroRadiusLink (radialCone L) = L := by
  ext s
  constructor
  · intro hs
    rcases mem_closure_iff_seq_limit.mp hs with ⟨p, hp, hpt⟩
    have hps : ∀ n, (p n).1 ∈ L := fun n ↦ by
      have hp_pos : 0 < (p n).2 := (hp n).2.2
      rcases mem_radialCone_iff.mp (hp n).1.1 with ⟨t, ht, ρ, hρ, hρt⟩
      have hρ_eq : ρ = (p n).2 := by
        have h1 : ‖ρ • (t : E)‖ = ρ := norm_polarMap_of_nonneg (p := (t, ρ)) hρ
        rw [← h1, hρt, norm_polarMap_of_nonneg hp_pos.le]
      rw [hρ_eq] at hρt
      have ht_eq : (t : E) = ((p n).1 : E) := smul_right_injective E hp_pos.ne' hρt
      rwa [show (p n).1 = t from Subtype.ext ht_eq.symm]
    exact hL.mem_of_tendsto (continuous_fst.continuousAt.tendsto.comp hpt)
      (Eventually.of_forall hps)
  · intro hs
    refine mem_closure_iff_seq_limit.mpr ⟨fun n ↦ (s, 1 / ((n : ℝ) + 1)), fun n ↦ ?_,
      tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨⟨mem_radialCone_iff.mpr ⟨s, hs, 1 / ((n : ℝ) + 1), hpos.le, rfl⟩,
      polarMap_ne_zero_of_pos hpos⟩, trivial, hpos⟩

end Polar

/-! ### Whitney tangent cone $C_3$ (`posTangentConeAt X 0`) identities -/

section TangentCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotonicity of the positive tangent cone at the origin. -/
theorem posTangentConeAt_zero_mono {X Y : Set E} (hXY : X ⊆ Y) :
    posTangentConeAt X 0 ⊆ posTangentConeAt Y 0 := tangentConeAt_mono hXY

/-- The positive tangent cone at the origin distributes over binary unions. -/
theorem posTangentConeAt_zero_union (X Y : Set E) :
    posTangentConeAt (X ∪ Y) 0 = posTangentConeAt X 0 ∪ posTangentConeAt Y 0 := by
  refine Subset.antisymm ?_
    (union_subset (tangentConeAt_mono subset_union_left) (tangentConeAt_mono subset_union_right))
  intro v hv
  rcases mem_tangentConeAt_iff_exists_seq.mp hv with ⟨c, d, hd₀, hds, hcd⟩
  have hfreq : (∃ᶠ n in atTop, 0 + d n ∈ X) ∨ (∃ᶠ n in atTop, 0 + d n ∈ Y) := by
    by_contra h; push Not at h
    have hbot : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hds, h.1, h.2] with n hXY hnX hnY; exact hXY.elim hnX hnY
    rcases eventually_atTop.mp hbot with ⟨N, hN⟩; exact hN N le_rfl
  exact hfreq.elim (fun hX ↦ Or.inl (mem_tangentConeAt_of_frequently atTop c d hd₀ hX hcd))
    (fun hY ↦ Or.inr (mem_tangentConeAt_of_frequently atTop c d hd₀ hY hcd))

/-- A nonzero vector `v` lies in `posTangentConeAt X 0` if and only if its unit direction
`‖v‖⁻¹ • v` lies in `zeroRadiusLink X`. -/
theorem mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink {X : Set E} {v : E} (hv : v ≠ 0) :
    v ∈ posTangentConeAt X 0 ↔
      (⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩ : sphere (0 : E) 1) ∈
      zeroRadiusLink X := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let s₀ : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_sphere hv⟩
  change v ∈ posTangentConeAt X 0 ↔ s₀ ∈ zeroRadiusLink X
  constructor
  · intro hvX
    rcases mem_tangentConeAt_iff_exists_seq.mp hvX with ⟨c, d, hd₀, hds, hcd⟩
    have hcd_ne : ∀ᶠ n in atTop, c n • d n ≠ 0 := hcd.eventually_ne hv
    have hd_ne : ∀ᶠ n in atTop, d n ≠ 0 := hcd_ne.mono fun n hn hd ↦ hn (by simp [hd])
    have hc_ne : ∀ᶠ n in atTop, (c n : ℝ) ≠ 0 :=
      hcd_ne.mono fun n hn hc ↦ hn (by simp [NNReal.coe_eq_zero.mp hc])
    classical
    let s : ℕ → sphere (0 : E) 1 := fun n ↦
      if h : d n ≠ 0 then ⟨‖d n‖⁻¹ • d n, norm_inv_smul_mem_sphere h⟩ else s₀
    have hs_eq : ∀ᶠ n in atTop, ‖c n • d n‖⁻¹ • (c n • d n) = (s n : E) := by
      filter_upwards [hd_ne, hc_ne] with n hdn hcn
      have hpos : (0 : ℝ) < (c n : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg (c n)) hcn.symm
      have hnorm_cd : ‖c n • d n‖ = (c n : ℝ) * ‖d n‖ := by
        rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (c n))]
      rw [hnorm_cd, NNReal.smul_def, smul_smul, mul_inv, mul_comm (c n : ℝ)⁻¹, mul_assoc,
        inv_mul_cancel₀ hpos.ne', mul_one]; simp [s, hdn]
    have hp_tend : Tendsto (fun n ↦ (s n, ‖d n‖)) atTop (𝓝 (s₀, (0 : ℝ))) :=
      (tendsto_subtype_rng.mpr (((hcd.norm.inv₀ hnv).smul hcd).congr' hs_eq)).prodMk_nhds
        (by simpa using hd₀.norm)
    have hp_mem : ∀ᶠ n in atTop,
        (s n, ‖d n‖) ∈ (polarMap E ⁻¹' (X \ {0})) ∩ (univ ×ˢ Ioi (0 : ℝ)) := by
      filter_upwards [hds, hd_ne] with n hdnX hdn
      have hpol : polarMap E (s n, ‖d n‖) = d n := by
        simp only [polarMap_apply, s, dite_eq_left hdn]
        exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hdn) (d n)
      exact ⟨by rw [mem_preimage, hpol]; exact ⟨by simpa using hdnX, hdn⟩,
        trivial, norm_pos_iff.mpr hdn⟩
    exact mem_closure_of_tendsto hp_tend hp_mem
  · intro hs₀
    rcases mem_closure_iff_seq_limit.mp hs₀ with ⟨p, hp, hpt⟩
    let c : ℕ → ℝ≥0 := fun n ↦ ⟨‖v‖ / (p n).2, div_nonneg (norm_nonneg v) (hp n).2.2.le⟩
    let d : ℕ → E := fun n ↦ polarMap E (p n)
    refine mem_tangentConeAt_of_seq atTop c d ?_
      (Eventually.of_forall fun n ↦ by simpa [d] using (hp n).1.1) ?_
    · have hpol : Tendsto d atTop (𝓝 (polarMap E (s₀, 0))) :=
        continuous_polarMap.continuousAt.tendsto.comp hpt
      simpa only [polarMap_apply, zero_smul] using hpol
    · have hcd_eq : ∀ n, ‖v‖ • ((p n).1 : E) = c n • d n := fun n ↦ by
        rw [NNReal.smul_def]
        change ‖v‖ • ((p n).1 : E) = (‖v‖ / (p n).2) • ((p n).2 • ((p n).1 : E))
        rw [smul_smul, div_mul_cancel₀ _ (hp n).2.2.ne']
      have hs_tend : Tendsto (fun n ↦ ((p n).1 : E)) atTop (𝓝 (s₀ : E)) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hpt
      exact Tendsto.congr hcd_eq
        (by simpa [s₀, smul_inv_smul₀ hnv] using (tendsto_const_nhds (x := ‖v‖)).smul hs_tend)

/-- Away from the origin, `posTangentConeAt X 0` is the positive-radius polar image of
`zeroRadiusLink X`. -/
theorem posTangentConeAt_zero_sdiff_zero_eq (X : Set E) :
    posTangentConeAt X 0 \ {0} = polarMap E '' (zeroRadiusLink X ×ˢ Ioi (0 : ℝ)) := by
  ext v
  constructor
  · rintro ⟨hvX, hv0⟩
    have hv : v ≠ 0 := by simpa using hv0
    let s₀ : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_sphere hv⟩
    exact ⟨(s₀, ‖v‖), ⟨(mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink hv).mp hvX,
      norm_pos_iff.mpr hv⟩, by simp [polarMap_apply, s₀, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv)]⟩
  · rintro ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
    have hv : polarMap E (s, r) ≠ 0 := polarMap_ne_zero_of_pos hr
    refine ⟨(mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink hv).mpr ?_, by simpa using hv⟩
    have hunit : (⟨‖polarMap E (s, r)‖⁻¹ • polarMap E (s, r),
        norm_inv_smul_mem_sphere hv⟩ : sphere (0 : E) 1) = s := by
      ext; change ‖polarMap E (s, r)‖⁻¹ • polarMap E (s, r) = (s : E)
      rw [norm_polarMap_of_nonneg (p := (s, r)) hr.le, polarMap_apply, inv_smul_smul₀ hr.ne']
    rwa [hunit]

/-- In a proper real normed space (in particular, any finite-dimensional real normed space),
`0` is an accumulation point of `X` if and only if `zeroRadiusLink X` is nonempty. -/
theorem zero_mem_closure_sdiff_iff_zeroRadiusLink_nonempty [ProperSpace E] (X : Set E) :
    (0 : E) ∈ closure (X \ {0}) ↔ (zeroRadiusLink X).Nonempty := by
  constructor
  · intro h0
    rcases mem_closure_iff_seq_limit.mp h0 with ⟨x, hx, hxt⟩
    have hx_ne : ∀ n, x n ≠ 0 := fun n ↦ by simpa using (hx n).2
    let s : ℕ → sphere (0 : E) 1 := fun n ↦ ⟨‖x n‖⁻¹ • x n, norm_inv_smul_mem_sphere (hx_ne n)⟩
    rcases isCompact_univ.tendsto_subseq (x := s) (fun _ ↦ trivial) with ⟨s₀, -, φ, hφ, hsφ⟩
    refine ⟨s₀, mem_closure_iff_seq_limit.mpr ⟨fun k ↦ (s (φ k), ‖x (φ k)‖), fun k ↦ ?_,
      hsφ.prodMk_nhds (by simpa using (hxt.comp hφ.tendsto_atTop).norm)⟩⟩
    have hpol : polarMap E (s (φ k), ‖x (φ k)‖) = x (φ k) := by
      simp [polarMap_apply, s, smul_inv_smul₀ (norm_ne_zero_iff.mpr (hx_ne (φ k)))]
    exact ⟨by rw [mem_preimage, hpol]; exact hx (φ k), trivial, norm_pos_iff.mpr (hx_ne (φ k))⟩
  · rintro ⟨s, hs⟩
    rcases mem_closure_iff_seq_limit.mp hs with ⟨p, hp, hpt⟩
    refine mem_closure_iff_seq_limit.mpr ⟨fun n ↦ polarMap E (p n), fun n ↦ (hp n).1, ?_⟩
    have hpol : Tendsto (fun n ↦ polarMap E (p n)) atTop (𝓝 (polarMap E (s, 0))) :=
      continuous_polarMap.continuousAt.tendsto.comp hpt
    simpa only [polarMap_apply, zero_smul] using hpol

/-- If `0` is an accumulation point of `X` in a proper real normed space, then
`posTangentConeAt X 0` is the radial cone over `zeroRadiusLink X`. -/
theorem posTangentConeAt_zero_eq_radialCone_zeroRadiusLink [ProperSpace E] {X : Set E}
    (hX : (0 : E) ∈ closure (X \ {0})) :
    posTangentConeAt X 0 = radialCone (zeroRadiusLink X) := by
  ext v
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨fun _ ↦ zero_mem_radialCone
      ((zero_mem_closure_sdiff_iff_zeroRadiusLink_nonempty X).mp hX),
      fun _ ↦ zero_mem_tangentConeAt (closure_mono sdiff_subset hX)⟩
  · simpa [hv] using congrArg (v ∈ ·) ((posTangentConeAt_zero_sdiff_zero_eq X).trans
      (radialCone_sdiff_zero_eq (zeroRadiusLink X)).symm)

/-- Passing to the positive tangent cone at the origin preserves the zero-radius link. -/
theorem zeroRadiusLink_posTangentConeAt_zero (X : Set E) :
    zeroRadiusLink (posTangentConeAt X 0) = zeroRadiusLink X := by
  have hsdiff : posTangentConeAt X 0 \ {0} = radialCone (zeroRadiusLink X) \ {0} :=
    (posTangentConeAt_zero_sdiff_zero_eq X).trans (radialCone_sdiff_zero_eq (zeroRadiusLink X)).symm
  have hlink : zeroRadiusLink (posTangentConeAt X 0) =
      zeroRadiusLink (radialCone (zeroRadiusLink X)) := by
    ext s; simp only [mem_zeroRadiusLink_iff, polarStrictTransform_def, hsdiff]
  rw [hlink, zeroRadiusLink_radialCone (isClosed_zeroRadiusLink X)]

/-- Taking the positive tangent cone at the origin is idempotent. -/
theorem posTangentConeAt_zero_idempotent (X : Set E) :
    posTangentConeAt (posTangentConeAt X 0) 0 = posTangentConeAt X 0 := by
  ext v
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [zero_mem_tangentConeAt_iff]
    refine ⟨fun h0 ↦ ?_, fun hX ↦ subset_closure (zero_mem_tangentConeAt hX)⟩
    by_contra hX
    have hempty : posTangentConeAt X 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦
      hX (mem_closure_of_nonempty_tangentConeAt ⟨w, hw⟩)
    rw [hempty, closure_empty] at h0; exact h0
  · rw [mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink hv,
      zeroRadiusLink_posTangentConeAt_zero, ← mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink hv]

/-- The positive tangent cone at the origin of the radial cone over a closed subset `L`
of the unit sphere equals `radialCone L` itself. -/
theorem posTangentConeAt_zero_radialCone {L : Set (sphere (0 : E) 1)} (hL : IsClosed L) :
    posTangentConeAt (radialCone L) 0 = radialCone L := by
  ext v
  rcases eq_or_ne v 0 with rfl | hv
  · rw [zero_mem_tangentConeAt_iff, (isClosed_radialCone hL).closure_eq]
  · rw [mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink hv, zeroRadiusLink_radialCone hL]
    refine ⟨fun hs ↦ mem_radialCone_iff.mpr
      ⟨_, hs, ‖v‖, norm_nonneg v, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v⟩, fun hvL ↦ ?_⟩
    rcases mem_radialCone_iff.mp hvL with ⟨s, hs, r, hr, rfl⟩
    have hr_ne : r ≠ 0 := fun h0 ↦ hv (by simp [h0])
    have hsub : (⟨‖r • (s : E)‖⁻¹ • (r • (s : E)), norm_inv_smul_mem_sphere hv⟩ :
        sphere (0 : E) 1) = s := by
      ext; change ‖polarMap E (s, r)‖⁻¹ • (r • (s : E)) = (s : E)
      rw [norm_polarMap_of_nonneg (p := (s, r)) hr, inv_smul_smul₀ hr_ne]
    rwa [hsub]

end TangentCone

/-! ### Weighted scaling, coordinate truncation, and perturbed weighted-homogeneous orbits -/

section WeightedOrbit

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Coordinatewise weighted scaling `(t ^ (ω i)) • x i` on `EuclideanSpace 𝕜 (Fin N)`. -/
noncomputable def weightedScale {N : ℕ} (ω : Fin N → ℝ) (t : ℝ)
    (x : EuclideanSpace 𝕜 (Fin N)) : EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 fun i ↦ (t ^ (ω i) : ℝ) • x i

theorem weightedScale_def {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) (x : EuclideanSpace 𝕜 (Fin N)) :
    weightedScale ω t x = WithLp.toLp 2 fun i ↦ (t ^ (ω i) : ℝ) • x i := rfl

@[simp, grind =]
theorem weightedScale_apply {N : ℕ} (ω : Fin N → ℝ) (t : ℝ) (x : EuclideanSpace 𝕜 (Fin N))
    (i : Fin N) : weightedScale ω t x i = (t ^ (ω i) : ℝ) • x i := rfl

@[simp]
theorem weightedScale_one {N : ℕ} (ω : Fin N → ℝ) (x : EuclideanSpace 𝕜 (Fin N)) :
    weightedScale ω 1 x = x := by ext i; simp [weightedScale_apply]

/-- Weighted scaling is multiplicative in non-negative scaling parameters `s, t`. -/
theorem weightedScale_mul {N : ℕ} (ω : Fin N → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : EuclideanSpace 𝕜 (Fin N)) :
    weightedScale ω (s * t) x = weightedScale ω s (weightedScale ω t x) := by
  ext i; simp [weightedScale_apply, Real.mul_rpow hs ht, mul_smul]

/-- Joint continuity of weighted scaling on positive radii `(0, ∞) × EuclideanSpace 𝕜 (Fin N)`. -/
theorem continuousOn_weightedScale {N : ℕ} (ω : Fin N → ℝ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace 𝕜 (Fin N) ↦ weightedScale ω p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ 𝕜)).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ ContinuousOn.smul ?_ ?_)
  · exact fun p hp ↦ ((Real.continuousAt_rpow_const p.1 (ω i) (Or.inl hp.1.ne')).comp
      continuous_fst.continuousAt).continuousWithinAt
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ 𝕜) i).comp continuous_snd).continuousOn

/-- Coordinate truncation projection keeping coordinates `i < r` and zeroing coordinates
`i ≥ r`. -/
def coordTruncProj {N : ℕ} (r : ℕ) (x : EuclideanSpace 𝕜 (Fin N)) : EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ if (i : ℕ) < r then x i else 0

theorem coordTruncProj_def {N : ℕ} (r : ℕ) (x : EuclideanSpace 𝕜 (Fin N)) :
    coordTruncProj r x = WithLp.toLp 2 fun i : Fin N ↦ if (i : ℕ) < r then x i else 0 := rfl

@[simp, grind =]
theorem coordTruncProj_apply {N : ℕ} (r : ℕ) (x : EuclideanSpace 𝕜 (Fin N)) (i : Fin N) :
    coordTruncProj r x i = if (i : ℕ) < r then x i else 0 := rfl

/-- The coordinate truncation projection is continuous. -/
theorem continuous_coordTruncProj {N : ℕ} (r : ℕ) :
    Continuous (coordTruncProj (𝕜 := 𝕜) (N := N) r) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ 𝕜)).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : (i : ℕ) < r
  · simpa [hi] using PiLp.continuous_apply 2 (fun _ : Fin N ↦ 𝕜) i
  · simpa [hi] using continuous_const

@[simp]
theorem coordTruncProj_idem {N : ℕ} (r : ℕ) (x : EuclideanSpace 𝕜 (Fin N)) :
    coordTruncProj r (coordTruncProj r x) = coordTruncProj r x := by
  ext i; by_cases hi : (i : ℕ) < r <;> simp [coordTruncProj_apply, hi]

@[simp]
theorem coordTruncProj_smul {N : ℕ} (r : ℕ) (c : ℝ) (x : EuclideanSpace 𝕜 (Fin N)) :
    coordTruncProj r (c • x) = c • coordTruncProj r x := by
  ext i; by_cases hi : (i : ℕ) < r <;> simp [coordTruncProj_apply, hi]

/-- Coordinate truncation is non-expansive in the Euclidean norm. -/
theorem norm_coordTruncProj_le {N : ℕ} (r : ℕ) (x : EuclideanSpace 𝕜 (Fin N)) :
    ‖coordTruncProj r x‖ ≤ ‖x‖ := by
  have hsq : ‖coordTruncProj r x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < r <;> simp [coordTruncProj_apply, hi]
  nlinarith [norm_nonneg (coordTruncProj r x), norm_nonneg x]

/-- Perturbed weighted-homogeneous orbit of a set `Z ⊆ EuclideanSpace 𝕜 (Fin N)` over
`(0, ε₀]`, together with the origin `0`. -/
noncomputable def perturbedWeightedOrbit {N : ℕ} (ω : Fin N → ℝ)
    (g : EuclideanSpace 𝕜 (Fin N) → ℝ → EuclideanSpace 𝕜 (Fin N)) (ε₀ : ℝ)
    (Z : Set (EuclideanSpace 𝕜 (Fin N))) : Set (EuclideanSpace 𝕜 (Fin N)) :=
  insert 0 {y | ∃ z ∈ Z, ∃ t ∈ Ioc (0 : ℝ) ε₀, y = weightedScale ω t (z + g z t)}

theorem perturbedWeightedOrbit_def {N : ℕ} (ω : Fin N → ℝ)
    (g : EuclideanSpace 𝕜 (Fin N) → ℝ → EuclideanSpace 𝕜 (Fin N)) (ε₀ : ℝ)
    (Z : Set (EuclideanSpace 𝕜 (Fin N))) :
    perturbedWeightedOrbit ω g ε₀ Z =
      insert 0 {y | ∃ z ∈ Z, ∃ t ∈ Ioc (0 : ℝ) ε₀, y = weightedScale ω t (z + g z t)} := rfl

@[simp, grind =]
theorem mem_perturbedWeightedOrbit_iff {N : ℕ} {ω : Fin N → ℝ}
    {g : EuclideanSpace 𝕜 (Fin N) → ℝ → EuclideanSpace 𝕜 (Fin N)} {ε₀ : ℝ}
    {Z : Set (EuclideanSpace 𝕜 (Fin N))} {y : EuclideanSpace 𝕜 (Fin N)} :
    y ∈ perturbedWeightedOrbit ω g ε₀ Z ↔
      y = 0 ∨ ∃ z ∈ Z, ∃ t ∈ Ioc (0 : ℝ) ε₀, y = weightedScale ω t (z + g z t) := Iff.rfl

private lemma tendsto_euclideanSpace {N : ℕ} {f : ℕ → EuclideanSpace 𝕜 (Fin N)}
    {a : EuclideanSpace 𝕜 (Fin N)}
    (h : ∀ i : Fin N, Tendsto (fun n ↦ f n i) atTop (𝓝 (a i))) : Tendsto f atTop (𝓝 a) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ 𝕜)).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)

private lemma tendsto_rpow_pos_of_tendsto_zero {t : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (ht0 : Tendsto t atTop (𝓝 0)) : Tendsto (fun n ↦ (t n) ^ α) atTop (𝓝 0) := by
  have hlim := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp ht0
  rwa [Real.zero_rpow hα.ne'] at hlim

private lemma tendsto_inv_rpow_weightedScale {N r : ℕ} {ω : Fin N → ℝ}
    {z : ℕ → EuclideanSpace 𝕜 (Fin N)} {z₀ : EuclideanSpace 𝕜 (Fin N)}
    {t : ℕ → ℝ} (hr₀ : 0 < r) (hrN : r ≤ N)
    (hω_eq : ∀ i : Fin N, i.val < r → ω i = ω ⟨0, by omega⟩)
    (hω_gt : ∀ i : Fin N, r ≤ i.val → ω ⟨0, by omega⟩ < ω i)
    (ht_pos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ ((t n) ^ (-ω ⟨0, by omega⟩) : ℝ) • weightedScale ω (t n) (z n))
      atTop (𝓝 (coordTruncProj r z₀)) := by
  set ω₀ : ℝ := ω ⟨0, by omega⟩
  refine tendsto_euclideanSpace fun i ↦ ?_
  have hzi : Tendsto (fun n ↦ z n i) atTop (𝓝 (z₀ i)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ 𝕜) i).continuousAt.tendsto.comp hz
  have hcoord : ∀ n, (((t n) ^ (-ω₀) : ℝ) • weightedScale ω (t n) (z n)) i =
      ((t n) ^ (ω i - ω₀) : ℝ) • z n i := fun n ↦ by
    simp only [PiLp.smul_apply, weightedScale_apply, smul_smul]
    rw [← Real.rpow_add (ht_pos n), neg_add_eq_sub]
  refine Tendsto.congr (fun n ↦ (hcoord n).symm) ?_
  by_cases hi : i.val < r
  · simpa [sub_eq_zero.mpr (hω_eq i hi), coordTruncProj_apply, hi] using hzi
  · have hpow := tendsto_rpow_pos_of_tendsto_zero (sub_pos.mpr (hω_gt i (Nat.le_of_not_lt hi))) ht0
    simpa [coordTruncProj_apply, hi] using hpow.smul hzi

private lemma tendsto_g_zero_of_unif {N : ℕ}
    {g : EuclideanSpace 𝕜 (Fin N) → ℝ → EuclideanSpace 𝕜 (Fin N)}
    {Z : Set (EuclideanSpace 𝕜 (Fin N))}
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Z, ∀ t ∈ Ioo (0 : ℝ) δ, ‖g z t‖ < ε)
    {z : ℕ → EuclideanSpace 𝕜 (Fin N)} {t : ℕ → ℝ}
    (hz : ∀ n, z n ∈ Z) (ht_pos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ g (z n) (t n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases hg ε hε with ⟨δ, hδ, hbound⟩
  rcases (Metric.tendsto_atTop.mp ht0) δ hδ with ⟨M, hM⟩
  refine ⟨M, fun n hn ↦ ?_⟩
  have hdist := hM n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos n)] at hdist
  simpa [dist_zero_right] using hbound (z n) (hz n) (t n) ⟨ht_pos n, hdist⟩

private lemma tendsto_zero_of_weightedScale_tendsto_zero {N : ℕ} {ω : Fin N → ℝ}
    {u : ℕ → EuclideanSpace 𝕜 (Fin N)} {t : ℕ → ℝ} {t₀ c₀ : ℝ}
    (hN : 0 < N) (hω_pos : ∀ i : Fin N, 0 < ω i) (hc₀_pos : 0 < c₀) (hu : ∀ n, c₀ ≤ ‖u n‖)
    (ht_pos : ∀ n, 0 < t n) (ht₀_nonneg : 0 ≤ t₀) (ht : Tendsto t atTop (𝓝 t₀))
    (hd : Tendsto (fun n ↦ weightedScale ω (t n) (u n)) atTop (𝓝 0)) : t₀ = 0 := by
  by_contra ht₀_ne
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (Ne.symm ht₀_ne)
  have hN_nonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, by simp⟩
  let m : ℝ := Finset.univ.inf' hN_nonempty (fun i : Fin N ↦ (t₀ / 2) ^ (ω i))
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ Real.rpow_pos_of_pos (half_pos ht₀_pos) (ω i)
  have hnorm_ge : ∀ᶠ n in atTop, m * c₀ ≤ ‖weightedScale ω (t n) (u n)‖ := by
    filter_upwards [ht.eventually (le_mem_nhds (half_lt_self ht₀_pos))] with n hn
    have hsq : (m * ‖u n‖) ^ 2 ≤ ‖weightedScale ω (t n) (u n)‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpow_ge : m ≤ (t n) ^ (ω i) := (Finset.inf'_le _ (Finset.mem_univ i)).trans
        (Real.rpow_le_rpow (half_pos ht₀_pos).le hn (hω_pos i).le)
      rw [weightedScale_apply, norm_smul, Real.norm_of_nonneg
        (Real.rpow_nonneg (ht_pos n).le _), mul_pow]; gcongr
    have hle1 : m * ‖u n‖ ≤ ‖weightedScale ω (t n) (u n)‖ := by
      nlinarith [norm_nonneg (weightedScale ω (t n) (u n)),
        mul_nonneg hm_pos.le (norm_nonneg (u n))]
    exact (mul_le_mul_of_nonneg_left (hu n) hm_pos.le).trans hle1
  linarith [mul_pos hm_pos hc₀_pos, ge_of_tendsto (by simpa using hd.norm) hnorm_ge]

/-- Exact characterization of the positive tangent cone at the origin of a perturbed
weighted-homogeneous orbit under a uniform positive lower bound `c₀ ≤ ‖z + g z t‖` on
`Z × (0, ε₀]`. The tangent cone consists precisely of all non-negative real multiples of
the leading-weight truncation `coordTruncProj r z` for `z ∈ Z`. -/
theorem posTangentConeAt_zero_perturbedWeightedOrbit {N r : ℕ} {ω : Fin N → ℝ}
    {g : EuclideanSpace 𝕜 (Fin N) → ℝ → EuclideanSpace 𝕜 (Fin N)} {ε₀ : ℝ}
    {Z : Set (EuclideanSpace 𝕜 (Fin N))}
    (hε₀ : 0 < ε₀) (hr₀ : 0 < r) (hrN : r ≤ N) (hω₀ : 0 < ω ⟨0, by omega⟩)
    (hω_eq : ∀ i : Fin N, i.val < r → ω i = ω ⟨0, by omega⟩)
    (hω_gt : ∀ i : Fin N, r ≤ i.val → ω ⟨0, by omega⟩ < ω i)
    (hZ_compact : IsCompact Z) (hZ_nonempty : Z.Nonempty)
    (hZ_proj : ∀ z ∈ Z, coordTruncProj r z ≠ 0)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Z, ∀ t ∈ Ioo (0 : ℝ) δ, ‖g z t‖ < ε)
    (hc₀ : ∃ c₀ > 0, ∀ z ∈ Z, ∀ t ∈ Ioc (0 : ℝ) ε₀, c₀ ≤ ‖z + g z t‖) :
    posTangentConeAt (perturbedWeightedOrbit ω g ε₀ Z) 0 =
      {v | ∃ c : ℝ, 0 ≤ c ∧ ∃ z ∈ Z, v = c • coordTruncProj r z} := by
  set ω₀ : ℝ := ω ⟨0, by omega⟩
  have hω_pos : ∀ i : Fin N, 0 < ω i := fun i ↦ by
    by_cases hi : i.val < r
    · rwa [hω_eq i hi]
    · exact hω₀.trans (hω_gt i (Nat.le_of_not_lt hi))
  ext v
  constructor
  · intro hv
    rcases eq_or_ne v 0 with rfl | hv0
    · rcases hZ_nonempty with ⟨z, hz⟩; exact ⟨0, le_rfl, z, hz, by simp⟩
    · rcases mem_tangentConeAt_iff_exists_seq.mp hv with ⟨a, d, hd₀, hds, had⟩
      have hd_ne : ∀ᶠ n in atTop, d n ≠ 0 :=
        (had.eventually_ne hv0).mono fun n hn h0 ↦ hn (by simp [h0])
      have hmem : ∀ᶠ n in atTop,
          ∃ z ∈ Z, ∃ t ∈ Ioc (0 : ℝ) ε₀, d n = weightedScale ω t (z + g z t) := by
        filter_upwards [hds, hd_ne] with n hdn hdn0
        exact (mem_perturbedWeightedOrbit_iff.mp (by simpa using hdn)).resolve_left hdn0
      rcases eventually_atTop.mp hmem with ⟨M, hM⟩
      choose z hz t ht hd_eq using fun k ↦ hM (k + M) (Nat.le_add_left M k)
      rcases (hZ_compact.prod isCompact_Icc).tendsto_subseq (x := fun k ↦ (z k, t k))
        (fun k ↦ ⟨hz k, (ht k).1.le, (ht k).2⟩) with ⟨⟨z₀, t₀⟩, ⟨hz₀, ht₀_mem⟩, φ, hφ, hpφ⟩
      have hzφ := continuous_fst.continuousAt.tendsto.comp hpφ
      have htφ := continuous_snd.continuousAt.tendsto.comp hpφ
      have hdφ0 : Tendsto (fun k ↦ d (φ k + M)) atTop (𝓝 0) :=
        hd₀.comp ((tendsto_add_atTop_nat M).comp hφ.tendsto_atTop)
      have hadφ := had.comp ((tendsto_add_atTop_nat M).comp hφ.tendsto_atTop)
      rcases hc₀ with ⟨c₀, hc₀_pos, hc₀_le⟩
      have ht₀_zero : t₀ = 0 :=
        tendsto_zero_of_weightedScale_tendsto_zero (by omega) hω_pos hc₀_pos
          (fun k ↦ hc₀_le (z (φ k)) (hz (φ k)) (t (φ k)) (ht (φ k)))
          (fun k ↦ (ht (φ k)).1) ht₀_mem.1 htφ (by simpa only [← hd_eq (φ _)] using hdφ0)
      rw [ht₀_zero] at htφ
      have hzgφ : Tendsto (fun k ↦ z (φ k) + g (z (φ k)) (t (φ k))) atTop (𝓝 z₀) := by
        simpa using hzφ.add
          (tendsto_g_zero_of_unif hg (fun k ↦ hz (φ k)) (fun k ↦ (ht (φ k)).1) htφ)
      let w : ℕ → EuclideanSpace 𝕜 (Fin N) := fun k ↦ ((t (φ k)) ^ (-ω₀) : ℝ) • d (φ k + M)
      have hw_tend : Tendsto w atTop (𝓝 (coordTruncProj r z₀)) := by
        simpa only [w, hd_eq (φ _)] using tendsto_inv_rpow_weightedScale hr₀ hrN hω_eq hω_gt
          (fun k ↦ (ht (φ k)).1) htφ hzgφ
      let s : ℕ → ℝ := fun k ↦ (a (φ k + M) : ℝ) * (t (φ k)) ^ ω₀
      have had_eq : ∀ k, a (φ k + M) • d (φ k + M) = s k • w k := fun k ↦ by
        rw [NNReal.smul_def]; simp only [s, w, smul_smul, mul_assoc]
        rw [← Real.rpow_add (ht (φ k)).1, add_neg_cancel, Real.rpow_zero, mul_one]
      have hnorm_proj_ne : ‖coordTruncProj r z₀‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ_proj z₀ hz₀)
      have hs_eq : ∀ᶠ k in atTop, ‖a (φ k + M) • d (φ k + M)‖ / ‖w k‖ = s k := by
        filter_upwards [hw_tend.norm.eventually_ne hnorm_proj_ne] with k hwk
        rw [had_eq k, norm_smul, Real.norm_of_nonneg
          (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg (ht (φ k)).1.le _)),
          mul_div_cancel_right₀ _ hwk]
      have hv_lim := Tendsto.congr (fun k ↦ (had_eq k).symm)
        (((hadφ.norm.div hw_tend.norm hnorm_proj_ne).congr' hs_eq).smul hw_tend)
      exact ⟨‖v‖ / ‖coordTruncProj r z₀‖, div_nonneg (norm_nonneg v) (norm_nonneg _),
        z₀, hz₀, tendsto_nhds_unique hadφ hv_lim⟩
  · rintro ⟨c, hc, z, hz, rfl⟩
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_smul]
      exact zero_mem_tangentConeAt
        (subset_closure (mem_perturbedWeightedOrbit_iff.mpr (Or.inl rfl)))
    · let t : ℕ → ℝ := fun n ↦ ε₀ / ((n : ℝ) + 1)
      have ht_pos : ∀ n, 0 < t n := fun n ↦ div_pos hε₀ (by positivity)
      have ht0 : Tendsto t atTop (𝓝 0) := by
        simpa [t, div_eq_mul_inv, one_div] using
          (tendsto_const_nhds (x := ε₀)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      have hzg0 : Tendsto (fun n ↦ z + g z (t n)) atTop (𝓝 z) := by
        simpa using tendsto_const_nhds.add (tendsto_g_zero_of_unif hg (fun _ ↦ hz) ht_pos ht0)
      let d : ℕ → EuclideanSpace 𝕜 (Fin N) := fun n ↦ weightedScale ω (t n) (z + g z (t n))
      let a : ℕ → ℝ≥0 := fun n ↦ ⟨c * (t n) ^ (-ω₀),
        mul_nonneg hc_pos.le (Real.rpow_nonneg (ht_pos n).le _)⟩
      have hw_tend : Tendsto (fun n ↦ ((t n) ^ (-ω₀) : ℝ) • d n) atTop
          (𝓝 (coordTruncProj r z)) :=
        tendsto_inv_rpow_weightedScale hr₀ hrN hω_eq hω_gt ht_pos ht0 hzg0
      have hd0 : Tendsto d atTop (𝓝 0) := by
        have h : Tendsto (fun n ↦ ((t n) ^ ω₀ : ℝ) • (((t n) ^ (-ω₀) : ℝ) • d n)) atTop (𝓝 0) := by
          simpa using (tendsto_rpow_pos_of_tendsto_zero hω₀ ht0).smul hw_tend
        exact h.congr fun n ↦ by
          rw [smul_smul, ← Real.rpow_add (ht_pos n), add_neg_cancel, Real.rpow_zero, one_smul]
      have had : Tendsto (fun n ↦ a n • d n) atTop (𝓝 (c • coordTruncProj r z)) :=
        (tendsto_const_nhds.smul hw_tend).congr fun n ↦ by
          rw [NNReal.smul_def]
          change c • (((t n) ^ (-ω₀) : ℝ) • d n) = (c * (t n) ^ (-ω₀)) • d n
          rw [mul_smul]
      exact mem_tangentConeAt_of_seq atTop a d hd0 (Eventually.of_forall fun n ↦ by
        simpa using mem_perturbedWeightedOrbit_iff.mpr (Or.inr ⟨z, hz, t n,
          ⟨ht_pos n, div_le_self hε₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩, rfl⟩)) had

/-- Small-radius germ version of `posTangentConeAt_zero_perturbedWeightedOrbit`: without
requiring an a priori global lower bound on `(0, ε₀]`, the tangent-cone identity holds for
all sufficiently small orbit radii `ε ∈ (0, ε₁]`. -/
theorem exists_posTangentConeAt_zero_perturbedWeightedOrbit {N r : ℕ} {ω : Fin N → ℝ}
    {g : EuclideanSpace 𝕜 (Fin N) → ℝ → EuclideanSpace 𝕜 (Fin N)} {ε₀ : ℝ}
    {Z : Set (EuclideanSpace 𝕜 (Fin N))}
    (hε₀ : 0 < ε₀) (hr₀ : 0 < r) (hrN : r ≤ N) (hω₀ : 0 < ω ⟨0, by omega⟩)
    (hω_eq : ∀ i : Fin N, i.val < r → ω i = ω ⟨0, by omega⟩)
    (hω_gt : ∀ i : Fin N, r ≤ i.val → ω ⟨0, by omega⟩ < ω i)
    (hZ_compact : IsCompact Z) (hZ_nonempty : Z.Nonempty)
    (hZ_proj : ∀ z ∈ Z, coordTruncProj r z ≠ 0)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Z, ∀ t ∈ Ioo (0 : ℝ) δ, ‖g z t‖ < ε) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) ε₀, ∀ ε ∈ Ioc (0 : ℝ) ε₁,
      posTangentConeAt (perturbedWeightedOrbit ω g ε Z) 0 =
        {v | ∃ c : ℝ, 0 ≤ c ∧ ∃ z ∈ Z, v = c • coordTruncProj r z} := by
  rcases hZ_compact.exists_isMinOn hZ_nonempty ((continuous_coordTruncProj r).norm).continuousOn
    with ⟨zmin, hzmin, hmin⟩
  set m : ℝ := ‖coordTruncProj r zmin‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hZ_proj zmin hzmin)
  rcases hg (m / 2) (half_pos hm_pos) with ⟨δ, hδ, hbound⟩
  refine ⟨min ε₀ (δ / 2), ⟨lt_min hε₀ (half_pos hδ), min_le_left _ _⟩, fun ε hε ↦
    posTangentConeAt_zero_perturbedWeightedOrbit hε.1 hr₀ hrN hω₀ hω_eq hω_gt
      hZ_compact hZ_nonempty hZ_proj hg ⟨m / 2, half_pos hm_pos, fun z hz t ht ↦ ?_⟩⟩
  have hg_lt : ‖g z t‖ < m / 2 := hbound z hz t ⟨ht.1,
    lt_of_le_of_lt (ht.2.trans (hε.2.trans (min_le_right _ _))) (half_lt_self hδ)⟩
  have hz_ge : m ≤ ‖z‖ := (hmin hz).trans (norm_coordTruncProj_le r z)
  have htri : ‖z‖ ≤ ‖z + g z t‖ + ‖g z t‖ := by
    simpa [add_neg_cancel_right] using norm_add_le (z + g z t) (-g z t)
  linarith

/-- If every `z ∈ Z` has constant positive real first coordinate `t₀`, then the tangent cone
of `perturbedWeightedOrbit ω g ε₀ Z` at the origin lies in the real half-plane
`{v | 0 ≤ re (v 0) ∧ im (v 0) = 0 ∧ ∀ i ≥ r, v i = 0}`. -/
theorem posTangentConeAt_zero_perturbedWeightedOrbit_subset_halfPlane {N r : ℕ} {ω : Fin N → ℝ}
    {g : EuclideanSpace 𝕜 (Fin N) → ℝ → EuclideanSpace 𝕜 (Fin N)} {ε₀ t₀ : ℝ}
    {Z : Set (EuclideanSpace 𝕜 (Fin N))}
    (hε₀ : 0 < ε₀) (hr₀ : 0 < r) (hrN : r ≤ N) (ht₀ : 0 < t₀) (hω₀ : 0 < ω ⟨0, by omega⟩)
    (hω_eq : ∀ i : Fin N, i.val < r → ω i = ω ⟨0, by omega⟩)
    (hω_gt : ∀ i : Fin N, r ≤ i.val → ω ⟨0, by omega⟩ < ω i)
    (hZ_compact : IsCompact Z) (hZ_nonempty : Z.Nonempty)
    (hZ_first : ∀ z ∈ Z, z ⟨0, by omega⟩ = (t₀ : 𝕜))
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Z, ∀ t ∈ Ioo (0 : ℝ) δ, ‖g z t‖ < ε)
    (hc₀ : ∃ c₀ > 0, ∀ z ∈ Z, ∀ t ∈ Ioc (0 : ℝ) ε₀, c₀ ≤ ‖z + g z t‖)
    {v : EuclideanSpace 𝕜 (Fin N)}
    (hv : v ∈ posTangentConeAt (perturbedWeightedOrbit ω g ε₀ Z) 0) :
    0 ≤ RCLike.re (v ⟨0, by omega⟩) ∧ RCLike.im (v ⟨0, by omega⟩) = 0 ∧
      ∀ i : Fin N, r ≤ i.val → v i = 0 := by
  have hZ_proj : ∀ z ∈ Z, coordTruncProj r z ≠ 0 := fun z hz h0 ↦ by
    have hval := congr_arg (fun x : EuclideanSpace 𝕜 (Fin N) ↦ x ⟨0, by omega⟩) h0
    simp only [coordTruncProj_apply, hr₀, ↓reduceIte, hZ_first z hz, PiLp.zero_apply] at hval
    exact ht₀.ne' (by simpa using congr_arg RCLike.re hval)
  rw [posTangentConeAt_zero_perturbedWeightedOrbit hε₀ hr₀ hrN hω₀ hω_eq hω_gt
    hZ_compact hZ_nonempty hZ_proj hg hc₀] at hv
  rcases hv with ⟨c, hc, z, hz, rfl⟩
  have h0 : (c • coordTruncProj r z) ⟨0, by omega⟩ = ((c * t₀ : ℝ) : 𝕜) := by
    simp [coordTruncProj_apply, hr₀, hZ_first z hz, RCLike.real_smul_eq_coe_mul]
  exact ⟨by rw [h0, RCLike.ofReal_re]; exact mul_nonneg hc ht₀.le,
    by rw [h0, RCLike.ofReal_im], fun i hi ↦ by simp [coordTruncProj_apply, Nat.not_lt.mpr hi]⟩

end WeightedOrbit

/-! ### Concrete `[Nontrivial]` witnesses: `β`-horns and the 3D circular cone -/

section ConcreteWitnesses

/-- The `β`-horn `{p ∈ ℝ³ | p₀² + p₁² = p₂^(2β) ∧ 0 ≤ p₂}` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def betaHorn (β : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 = p 2 ^ (2 * β) ∧ 0 ≤ p 2}

theorem betaHorn_def (β : ℝ) :
    betaHorn β = {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = p 2 ^ (2 * β) ∧ 0 ≤ p 2} :=
  rfl

@[simp, grind =]
theorem mem_betaHorn_iff {β : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ betaHorn β ↔ p 0 ^ 2 + p 1 ^ 2 = p 2 ^ (2 * β) ∧ 0 ≤ p 2 := Iff.rfl

private lemma zeroRadiusLink_betaHorn {β : ℝ} (hβ : 1 < β) :
    zeroRadiusLink (betaHorn β) =
      {⟨WithLp.toLp 2 ![0, 0, 1], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩} := by
  let e₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, 0, 1], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩
  ext s; rw [mem_singleton_iff]
  constructor
  · intro hs
    rcases mem_closure_iff_seq_limit.mp hs with ⟨p, hp, hpt⟩
    let u : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ (p n).1
    let s' : EuclideanSpace ℝ (Fin 3) := s
    have hu_coord : ∀ i : Fin 3, Tendsto (fun n ↦ u n i) atTop (𝓝 (s' i)) := fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
        (continuous_subtype_val.comp continuous_fst)).continuousAt.tendsto.comp hpt
    have hu2_nonneg : ∀ n, 0 ≤ u n 2 := fun n ↦ nonneg_of_mul_nonneg_right
      (by simpa [polarMap_apply, u] using (mem_betaHorn_iff.mp (hp n).1.1).2) (hp n).2.2
    have hs2_nonneg : 0 ≤ s' 2 := ge_of_tendsto (hu_coord 2) (Eventually.of_forall hu2_nonneg)
    have hsq_le : ∀ n, u n 0 ^ 2 + u n 1 ^ 2 ≤ (p n).2 ^ (2 * β - 2) := fun n ↦ by
      have hpos : 0 < (p n).2 := (hp n).2.2
      have hu2_le : u n 2 ≤ 1 := by
        have hle := PiLp.norm_apply_le (u n) 2
        rw [mem_sphere_zero_iff_norm.mp (p n).1.2, Real.norm_eq_abs] at hle
        exact le_of_abs_le hle
      have heq : (p n).2 ^ 2 * (u n 0 ^ 2 + u n 1 ^ 2) = ((p n).2 * u n 2) ^ (2 * β) := by
        have h1 := (mem_betaHorn_iff.mp (hp n).1.1).1
        simp only [polarMap_apply, PiLp.smul_apply, smul_eq_mul] at h1; linarith
      have hdiv : u n 0 ^ 2 + u n 1 ^ 2 ≤ (p n).2 ^ (2 * β) / (p n).2 ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hpos), mul_comm, heq]
        exact Real.rpow_le_rpow (mul_nonneg hpos.le (hu2_nonneg n))
          (mul_le_of_le_one_right hpos.le hu2_le) (by linarith)
      rwa [← Real.rpow_two (p n).2, ← Real.rpow_sub hpos] at hdiv
    have hsq_le0 : s' 0 ^ 2 + s' 1 ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto (((hu_coord 0).pow 2).add ((hu_coord 1).pow 2))
        (tendsto_rpow_pos_of_tendsto_zero (by linarith)
          (continuous_snd.continuousAt.tendsto.comp hpt)) (Eventually.of_forall hsq_le)
    have hs0 : s' 0 = 0 := by nlinarith [sq_nonneg (s' 0), sq_nonneg (s' 1)]
    have hs1 : s' 1 = 0 := by nlinarith [sq_nonneg (s' 0), sq_nonneg (s' 1)]
    have hs_norm_sq : ‖s'‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp s.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hs_norm_sq
    simp only [Real.norm_eq_abs, sq_abs, hs0, hs1, zero_pow two_ne_zero, zero_add] at hs_norm_sq
    have hs2 : s' 2 = 1 := by nlinarith
    ext i; fin_cases i <;> simp [s', hs0, hs1, hs2]
  · rintro rfl
    have he₂_mem : (e₂ : EuclideanSpace ℝ (Fin 3)) ∈ posTangentConeAt (betaHorn β) 0 := by
      let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have ht_pos : ∀ n, 0 < t n := fun n ↦ by positivity
      have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      let d : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ WithLp.toLp 2 ![(t n) ^ β, 0, t n]
      let c : ℕ → ℝ≥0 := fun n ↦ ⟨(n : ℝ) + 1, by positivity⟩
      refine mem_tangentConeAt_of_seq atTop c d (tendsto_euclideanSpace fun i ↦ ?_)
        (Eventually.of_forall fun n ↦ ?_) (tendsto_euclideanSpace fun i ↦ ?_)
      · fin_cases i
        · simpa [d] using tendsto_rpow_pos_of_tendsto_zero (by linarith) ht0
        · simp [d]
        · simpa [d] using ht0
      · rw [zero_add, mem_betaHorn_iff]
        refine ⟨?_, (ht_pos n).le⟩
        change ((t n) ^ β) ^ 2 + 0 ^ 2 = (t n) ^ (2 * β)
        rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_two, ← Real.rpow_mul (ht_pos n).le,
          mul_comm β 2]
      · fin_cases i
        · refine Tendsto.congr (fun n ↦ ?_)
            (by simpa [e₂] using tendsto_rpow_pos_of_tendsto_zero (α := β - 1) (by linarith) ht0)
          rw [NNReal.smul_def]; change (t n) ^ (β - 1) = ((n : ℝ) + 1) * (t n) ^ β
          rw [show (n : ℝ) + 1 = (t n)⁻¹ by simp [t], ← Real.rpow_neg_one (t n),
            ← Real.rpow_add (ht_pos n), neg_add_eq_sub]
        · refine Tendsto.congr (fun n ↦ ?_) (by simpa [e₂] using tendsto_const_nhds)
          rw [NNReal.smul_def]; change (0 : ℝ) = ((n : ℝ) + 1) * 0; ring
        · refine Tendsto.congr (fun n ↦ ?_) (by simpa [e₂] using tendsto_const_nhds)
          rw [NNReal.smul_def]; change (1 : ℝ) = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))
          exact (mul_one_div_cancel (by positivity)).symm
    have he₂_ne : (e₂ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦ by
      have hn : ‖(e₂ : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp e₂.2
      rw [h0, norm_zero] at hn; norm_num at hn
    have hres := (mem_posTangentConeAt_zero_iff_mem_zeroRadiusLink he₂_ne).mp he₂_mem
    have hsub : (⟨‖(e₂ : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (e₂ : EuclideanSpace ℝ (Fin 3)),
        norm_inv_smul_mem_sphere he₂_ne⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = e₂ := by
      ext i; simp [mem_sphere_zero_iff_norm.mp e₂.2]
    rwa [hsub] at hres

/-- For `β > 1`, the positive tangent cone at the origin of the `β`-horn collapses to the
positive `z`-half-line `{p | p₀ = 0 ∧ p₁ = 0 ∧ 0 ≤ p₂}`. -/
theorem posTangentConeAt_zero_betaHorn {β : ℝ} (hβ : 1 < β) :
    posTangentConeAt (betaHorn β) 0 =
      {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ p 1 = 0 ∧ 0 ≤ p 2} := by
  have hlink := zeroRadiusLink_betaHorn hβ
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closure (betaHorn β \ {0}) :=
    (zero_mem_closure_sdiff_iff_zeroRadiusLink_nonempty (betaHorn β)).mpr
      ⟨_, by rw [hlink]; exact mem_singleton _⟩
  rw [posTangentConeAt_zero_eq_radialCone_zeroRadiusLink h0, hlink]
  ext p
  simp only [mem_radialCone_iff, mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
  refine ⟨fun ⟨r, hr, h⟩ ↦ by rw [← h]; simp [hr], fun ⟨hp0, hp1, hp2⟩ ↦ ⟨p 2, hp2, ?_⟩⟩
  ext i; fin_cases i <;> simp [hp0, hp1]

/-- The standard 3D circular cone `{p ∈ ℝ³ | p₀² + p₁² = p₂² ∧ 0 ≤ p₂}` in
`EuclideanSpace ℝ (Fin 3)`. -/
def unitCone3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2 ∧ 0 ≤ p 2}

theorem unitCone3D_def :
    unitCone3D = {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2 ∧ 0 ≤ p 2} := rfl

@[simp, grind =]
theorem mem_unitCone3D_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ unitCone3D ↔ p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2 ∧ 0 ≤ p 2 := Iff.rfl

/-- The standard 3D circular cone coincides with its own positive tangent cone at the origin. -/
theorem posTangentConeAt_zero_unitCone3D : posTangentConeAt unitCone3D 0 = unitCone3D := by
  let L : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {s | (s : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (s : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      (s : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 ∧ 0 ≤ (s : EuclideanSpace ℝ (Fin 3)) 2}
  have hL_closed : IsClosed L := by
    have hcoord : ∀ i : Fin 3, Continuous (fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (s : EuclideanSpace ℝ (Fin 3)) i) := fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val
    exact (isClosed_eq (((hcoord 0).pow 2).add ((hcoord 1).pow 2)) ((hcoord 2).pow 2)).inter
      (isClosed_le continuous_const (hcoord 2))
  have hL_nonempty : L.Nonempty := by
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2]
    have hu_sq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hu_norm : ‖u‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      change Real.sqrt (‖Real.sqrt 2 / 2‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖Real.sqrt 2 / 2‖ ^ 2) = 1
      simp only [Real.norm_eq_abs, sq_abs, hu_sq, zero_pow two_ne_zero, add_zero]; norm_num
    exact ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩,
      by change (Real.sqrt 2 / 2) ^ 2 + 0 ^ 2 = (Real.sqrt 2 / 2) ^ 2 ∧ 0 ≤ Real.sqrt 2 / 2
         exact ⟨by ring, div_nonneg (Real.sqrt_nonneg 2) (by norm_num)⟩⟩
  have hcone_eq : unitCone3D = radialCone L := by
    ext p
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · rcases eq_or_ne p 0 with rfl | hp0
      · exact zero_mem_radialCone hL_nonempty
      · have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
        rcases mem_unitCone3D_iff.mp hp with ⟨heq, hp2⟩
        refine mem_radialCone_iff.mpr ⟨⟨‖p‖⁻¹ • p, norm_inv_smul_mem_sphere hp0⟩,
          ⟨?_, mul_nonneg (inv_nonneg.mpr hnp.le) hp2⟩, ‖p‖, hnp.le, smul_inv_smul₀ hnp.ne' p⟩
        simp only [PiLp.smul_apply, smul_eq_mul]; linear_combination (‖p‖⁻¹) ^ 2 * heq
    · rcases mem_radialCone_iff.mp hp with ⟨s, ⟨heq, hs2⟩, r, hr, rfl⟩
      refine mem_unitCone3D_iff.mpr ⟨?_, mul_nonneg hr hs2⟩
      simp only [PiLp.smul_apply, smul_eq_mul]; linear_combination r ^ 2 * heq
  rw [hcone_eq, posTangentConeAt_zero_radialCone hL_closed]

end ConcreteWitnesses

end LipschitzSingularity
