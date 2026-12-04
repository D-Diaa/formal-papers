/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convex.RegionBetween

/-!
# Affine Sphere–Ball Images and Partial Extrema over Affine Fibres

This module develops four closely related geometric and variational principles in real convex
analysis:

1. **Affine sphere–ball image equality**: if an affine map `L : E →ᵃ[ℝ] F` from a real normed
   space has a nontrivial linear kernel (in particular, whenever
   `Module.finrank ℝ F < Module.finrank ℝ E` in finite dimensions), then the image of every closed
   ball `Metric.closedBall c r` (`0 ≤ r`) coincides with the image of its boundary sphere
   `Metric.sphere c r`. The equal-dimension case shows sharpness of the kernel hypothesis.
2. **Affine-fibre geometry**: for a continuous affine map `h : E →ᵃ[ℝ] F` into a `T₁` space and a
   compact convex set `K ⊆ E`, every fibre `K ∩ h ⁻¹' {a}` over `a ∈ h '' K` is nonempty, compact,
   convex, and preconnected; any function continuous on `K` attains its infimum and supremum on
   every fibre and maps every fibre onto the closed interval between its fibre infimum and fibre
   supremum.
3. **Partial minimization and maximization over affine fibres** (Boyd–Vandenberghe §3.2.5): the
   marginal minimum `a ↦ sInf (f '' (K ∩ h ⁻¹' {a}))` of a continuous convex function `f` over a
   compact convex set `K` is convex on `h '' K`, and dually the marginal maximum
   `a ↦ sSup (g '' (K ∩ h ⁻¹' {a}))` of a continuous concave function `g` is concave on `h '' K`.
4. **Complex plane band convexity**: bridging `TauCeti.Analysis.Convex.RegionBetween`
   (`ConvexOn.convex_closedRegionBetween`) via `Complex.equivRealProdCLM`, the region
   `{z : ℂ | z.re ∈ I ∧ m z.re ≤ z.im ∧ z.im ≤ M z.re}` bounded below by a convex function `m`
   and above by a concave function `M` over `I ⊆ ℝ` is convex in `ℂ`.

## Main declarations

* `AffineMap.image_sphere_eq_image_closedBall_of_exists_linear_eq_zero`: an affine map with a
  nonzero vector in its linear kernel maps `Metric.sphere c r` onto `L '' Metric.closedBall c r`
  for every `0 ≤ r`.
* `AffineMap.image_sphere_eq_image_closedBall_of_finrank_lt`: finite-dimensional rank-drop
  corollary when `Module.finrank ℝ F < Module.finrank ℝ E`.
* `AffineMap.exists_image_sphere_ne_image_closedBall_same_finrank`: sharpness witness in
  `EuclideanSpace ℝ (Fin 2)` showing the kernel / dimension-drop condition cannot be omitted.
* `AffineMap.nonempty_inter_preimage_singleton`, `AffineMap.isCompact_inter_preimage_singleton`,
  `AffineMap.convex_inter_preimage_singleton`,
  `AffineMap.isPreconnected_inter_preimage_singleton`: basic geometric properties of affine fibres
  `K ∩ h ⁻¹' {a}`.
* `AffineMap.isLeast_sInf_image_inter_preimage`,
  `AffineMap.isGreatest_sSup_image_inter_preimage`, `AffineMap.image_inter_preimage_eq_Icc`:
  attainment of fibre extrema and closed-interval image of a fibre under a continuous function.
* `ConvexOn.convexOn_sInf_fibre`, `ConcaveOn.concaveOn_sSup_fibre`: convexity of partial
  minimization and concavity of partial maximization over affine fibres of a compact convex set.
* `ConvexOn.convex_complex_regionBetween`: convexity of the complex band between a convex lower
  boundary and a concave upper boundary.
* `convexOn_sInf_fibre_unitDisk_normSq`, `not_convexOn_sInf_fibre_unitDisk_neg_sq`: non-vacuity
  and sharpness witnesses on the closed unit disk in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Set

section AffineSphereBall

/-- If an affine map `L : E →ᵃ[ℝ] F` from a real normed space has a nonzero vector in its linear
kernel, then for every center `c : E` and radius `r ≥ 0`, the image of `Metric.sphere c r` under
`L` equals the image of `Metric.closedBall c r` under `L`. -/
theorem AffineMap.image_sphere_eq_image_closedBall_of_exists_linear_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ᵃ[ℝ] F) (c : E) {r : ℝ} (hr : 0 ≤ r) (hker : ∃ v : E, v ≠ 0 ∧ L.linear v = 0) :
    L '' Metric.sphere c r = L '' Metric.closedBall c r := by
  refine Subset.antisymm (image_mono Metric.sphere_subset_closedBall) ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv0, hvker⟩ := hker
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hu_le : ‖u - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  let φ : ℝ → ℝ := fun t ↦ ‖(u + t • v) - c‖
  have hφ_cont : Continuous φ :=
    (((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm)
  let T : ℝ := (r + ‖u - c‖) / ‖v‖
  have hT_nonneg : 0 ≤ T := div_nonneg (add_nonneg hr (norm_nonneg _)) hv_pos.le
  have hφ0 : φ 0 ≤ r := by simpa [φ] using hu_le
  have hφT : r ≤ φ T := by
    have htv : T * ‖v‖ = r + ‖u - c‖ := div_mul_cancel₀ _ hv_pos.ne'
    have hnorm : ‖T • v‖ = r + ‖u - c‖ := by
      rw [norm_smul, Real.norm_of_nonneg hT_nonneg, htv]
    have htri : ‖T • v‖ ≤ φ T + ‖u - c‖ := by
      have hdecomp : T • v = ((u + T • v) - c) - (u - c) := by abel
      calc
        ‖T • v‖ = ‖((u + T • v) - c) - (u - c)‖ := congrArg norm hdecomp
        _ ≤ ‖(u + T • v) - c‖ + ‖u - c‖ := norm_sub_le _ _
    linarith
  have hr_mem : r ∈ Icc (φ 0) (φ T) := ⟨hφ0, hφT⟩
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc hT_nonneg hφ_cont.continuousOn hr_mem
  refine ⟨u + t₀ • v, ?_, ?_⟩
  · simpa [Metric.mem_sphere, dist_eq_norm, φ] using ht₀
  · have hadd : u + t₀ • v = (t₀ • v) +ᵥ u := by rw [vadd_eq_add, add_comm]
    rw [hadd, AffineMap.map_vadd, map_smul, hvker, smul_zero, zero_vadd]

/-- If `L : E →ᵃ[ℝ] F` is an affine map into a finite-dimensional real vector space `F` with
`Module.finrank ℝ F < Module.finrank ℝ E` (which in particular forces `0 < Module.finrank ℝ E`, so
`E` is finite-dimensional of strictly larger dimension), then for every center `c : E` and radius
`r ≥ 0`, `L '' Metric.sphere c r = L '' Metric.closedBall c r`. -/
theorem AffineMap.image_sphere_eq_image_closedBall_of_finrank_lt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (L : E →ᵃ[ℝ] F) (c : E) {r : ℝ} (hr : 0 ≤ r)
    (hdim : Module.finrank ℝ F < Module.finrank ℝ E) :
    L '' Metric.sphere c r = L '' Metric.closedBall c r := by
  refine L.image_sphere_eq_image_closedBall_of_exists_linear_eq_zero c hr ?_
  by_contra hno
  push Not at hno
  have hinj : Function.Injective L.linear := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact hno v hv0 hv
  have hle : Module.finrank ℝ E ≤ Module.finrank ℝ F :=
    L.linear.finrank_le_finrank_of_injective hinj
  exact not_lt_of_ge hle hdim

/-- Sharpness witness: without a nontrivial linear kernel (here `finrank E = finrank F = 2`), there
exists an affine map on `EuclideanSpace ℝ (Fin 2)` (namely the identity) whose image of
`Metric.sphere 0 1` differs from its image of `Metric.closedBall 0 1`. -/
theorem AffineMap.exists_image_sphere_ne_image_closedBall_same_finrank :
    ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      L '' Metric.sphere 0 1 ≠ L '' Metric.closedBall 0 1 := by
  refine ⟨AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2)), fun heq ↦ ?_⟩
  have h0_ball :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2)) '' Metric.closedBall 0 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  rw [← heq] at h0_ball
  obtain ⟨x, hx_sph, hx0⟩ := h0_ball
  have hx_eq : x = 0 := hx0
  rw [hx_eq, Metric.mem_sphere, dist_self] at hx_sph
  exact zero_ne_one hx_sph

end AffineSphereBall

section AffineFibreGeometry

section Algebraic

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- If `a` lies in the image of `K` under an affine map `h`, then the fibre `K ∩ h ⁻¹' {a}` is
nonempty. -/
theorem AffineMap.nonempty_inter_preimage_singleton (h : E →ᵃ[ℝ] F) {K : Set E} {a : F}
    (ha : a ∈ h '' K) : (K ∩ h ⁻¹' {a}).Nonempty := by
  obtain ⟨x, hxK, rfl⟩ := ha
  exact ⟨x, hxK, rfl⟩

/-- The fibre `K ∩ h ⁻¹' {a}` of a convex set `K` under an affine map `h` is convex. -/
theorem AffineMap.convex_inter_preimage_singleton (h : E →ᵃ[ℝ] F) {K : Set E} (hK : Convex ℝ K)
    (a : F) : Convex ℝ (K ∩ h ⁻¹' {a}) :=
  hK.inter ((convex_singleton a).affine_preimage h)

/-- The fibre `K ∩ h ⁻¹' {a}` of a convex set `K` under an affine map `h` is preconnected whenever
addition and scalar multiplication on `E` are continuous. -/
theorem AffineMap.isPreconnected_inter_preimage_singleton [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (h : E →ᵃ[ℝ] F) {K : Set E} (hK : Convex ℝ K) (a : F) :
    IsPreconnected (K ∩ h ⁻¹' {a}) :=
  (h.convex_inter_preimage_singleton hK a).isPreconnected

end Algebraic

section Topological

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T1Space F]

/-- The fibre `K ∩ h ⁻¹' {a}` of a compact set `K` under a continuous affine map `h` into a `T₁`
space is compact. -/
theorem AffineMap.isCompact_inter_preimage_singleton {h : E →ᵃ[ℝ] F} (hh : Continuous h)
    {K : Set E} (hKc : IsCompact K) (a : F) : IsCompact (K ∩ h ⁻¹' {a}) :=
  hKc.inter_right (isClosed_singleton.preimage hh)

/-- For a compact set `K`, a continuous affine map `h` into a `T₁` space, a function `f`
continuous on `K`, and `a ∈ h '' K`, the infimum `sInf (f '' (K ∩ h ⁻¹' {a}))` is the least
element of `f '' (K ∩ h ⁻¹' {a})`. -/
theorem AffineMap.isLeast_sInf_image_inter_preimage {h : E →ᵃ[ℝ] F} (hh : Continuous h)
    {K : Set E} (hKc : IsCompact K) {f : E → ℝ} (hf : ContinuousOn f K) {a : F} (ha : a ∈ h '' K) :
    IsLeast (f '' (K ∩ h ⁻¹' {a})) (sInf (f '' (K ∩ h ⁻¹' {a}))) :=
  ((h.isCompact_inter_preimage_singleton hh hKc a).image_of_continuousOn
    (hf.mono inter_subset_left)).isLeast_sInf
    ((h.nonempty_inter_preimage_singleton ha).image f)

/-- For a compact set `K`, a continuous affine map `h` into a `T₁` space, a function `g`
continuous on `K`, and `a ∈ h '' K`, the supremum `sSup (g '' (K ∩ h ⁻¹' {a}))` is the greatest
element of `g '' (K ∩ h ⁻¹' {a})`. -/
theorem AffineMap.isGreatest_sSup_image_inter_preimage {h : E →ᵃ[ℝ] F} (hh : Continuous h)
    {K : Set E} (hKc : IsCompact K) {g : E → ℝ} (hg : ContinuousOn g K) {a : F} (ha : a ∈ h '' K) :
    IsGreatest (g '' (K ∩ h ⁻¹' {a})) (sSup (g '' (K ∩ h ⁻¹' {a}))) :=
  ((h.isCompact_inter_preimage_singleton hh hKc a).image_of_continuousOn
    (hg.mono inter_subset_left)).isGreatest_sSup
    ((h.nonempty_inter_preimage_singleton ha).image g)

/-- For a compact convex set `K` in a real space with continuous addition and scalar
multiplication, a continuous affine map `h` into a `T₁` space, a function `f` continuous on `K`,
and `a ∈ h '' K`, the image of the fibre `K ∩ h ⁻¹' {a}` under `f` equals the closed interval
from its infimum to its supremum. -/
theorem AffineMap.image_inter_preimage_eq_Icc [ContinuousAdd E] [ContinuousSMul ℝ E]
    {h : E →ᵃ[ℝ] F} (hh : Continuous h) {K : Set E} (hKc : IsCompact K) (hK : Convex ℝ K)
    {f : E → ℝ} (hf : ContinuousOn f K) {a : F} (ha : a ∈ h '' K) :
    f '' (K ∩ h ⁻¹' {a}) =
      Icc (sInf (f '' (K ∩ h ⁻¹' {a}))) (sSup (f '' (K ∩ h ⁻¹' {a}))) := by
  have hcomp : IsCompact (f '' (K ∩ h ⁻¹' {a})) :=
    (h.isCompact_inter_preimage_singleton hh hKc a).image_of_continuousOn
      (hf.mono inter_subset_left)
  have hconn : IsConnected (f '' (K ∩ h ⁻¹' {a})) :=
    ⟨(h.nonempty_inter_preimage_singleton ha).image f,
      (h.isPreconnected_inter_preimage_singleton hK a).image f (hf.mono inter_subset_left)⟩
  exact eq_Icc_of_connected_compact hconn hcomp

end Topological

end AffineFibreGeometry

section PartialExtrema

private theorem map_convex_combo {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (h : E →ᵃ[ℝ] F) {x₁ x₂ : E} {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) :
    h (t₁ • x₁ + t₂ • x₂) = t₁ • h x₁ + t₂ • h x₂ := by
  have ht₁ : t₁ = 1 - t₂ := eq_sub_of_add_eq ht
  rw [ht₁, ← AffineMap.lineMap_apply_module, h.apply_lineMap, AffineMap.lineMap_apply_module]

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T1Space F]

/-- **Partial minimization over affine fibres.** If `K` is compact, `h : E →ᵃ[ℝ] F` is a continuous
affine map into a `T₁` space, and `f : E → ℝ` is continuous and convex on `K`, then the marginal
minimum `a ↦ sInf (f '' (K ∩ h ⁻¹' {a}))` is convex on `h '' K`. -/
theorem ConvexOn.convexOn_sInf_fibre {K : Set E} (hKc : IsCompact K)
     {h : E →ᵃ[ℝ] F} (hh : Continuous h) {f : E → ℝ} (hf_cont : ContinuousOn f K)
     (hf_conv : ConvexOn ℝ K f) :
     ConvexOn ℝ (h '' K) (fun a ↦ sInf (f '' (K ∩ h ⁻¹' {a}))) := by
  refine ⟨hf_conv.1.affine_image h, ?_⟩
  intro a₁ ha₁ a₂ ha₂ t₁ t₂ ht₁ ht₂ ht
  obtain ⟨x₁, hx₁, hfx₁⟩ :=
    (h.isLeast_sInf_image_inter_preimage hh hKc hf_cont ha₁).1
  obtain ⟨x₂, hx₂, hfx₂⟩ :=
    (h.isLeast_sInf_image_inter_preimage hh hKc hf_cont ha₂).1
  set x : E := t₁ • x₁ + t₂ • x₂
  have hxK : x ∈ K := hf_conv.1 hx₁.1 hx₂.1 ht₁ ht₂ ht
  have hx_fibre : x ∈ K ∩ h ⁻¹' {t₁ • a₁ + t₂ • a₂} := by
    refine ⟨hxK, ?_⟩
    have ha₁' : h x₁ = a₁ := hx₁.2
    have ha₂' : h x₂ = a₂ := hx₂.2
    simp only [mem_preimage, mem_singleton_iff]
    rw [map_convex_combo h ht, ha₁', ha₂']
  have hmem : t₁ • a₁ + t₂ • a₂ ∈ h '' K := ⟨x, hxK, hx_fibre.2⟩
  have hle : sInf (f '' (K ∩ h ⁻¹' {t₁ • a₁ + t₂ • a₂})) ≤ f x :=
    (h.isLeast_sInf_image_inter_preimage hh hKc hf_cont hmem).2 (mem_image_of_mem f hx_fibre)
  have hconv_x : f x ≤ t₁ • f x₁ + t₂ • f x₂ := hf_conv.2 hx₁.1 hx₂.1 ht₁ ht₂ ht
  simpa only [hfx₁, hfx₂] using hle.trans hconv_x

/-- **Partial maximization over affine fibres.** If `K` is compact, `h : E →ᵃ[ℝ] F` is a continuous
affine map into a `T₁` space, and `g : E → ℝ` is continuous and concave on `K`, then the marginal
maximum `a ↦ sSup (g '' (K ∩ h ⁻¹' {a}))` is concave on `h '' K`. -/
theorem ConcaveOn.concaveOn_sSup_fibre {K : Set E} (hKc : IsCompact K)
     {h : E →ᵃ[ℝ] F} (hh : Continuous h) {g : E → ℝ} (hg_cont : ContinuousOn g K)
     (hg_conc : ConcaveOn ℝ K g) :
     ConcaveOn ℝ (h '' K) (fun a ↦ sSup (g '' (K ∩ h ⁻¹' {a}))) := by
  refine ⟨hg_conc.1.affine_image h, ?_⟩
  intro a₁ ha₁ a₂ ha₂ t₁ t₂ ht₁ ht₂ ht
  obtain ⟨x₁, hx₁, hgx₁⟩ :=
    (h.isGreatest_sSup_image_inter_preimage hh hKc hg_cont ha₁).1
  obtain ⟨x₂, hx₂, hgx₂⟩ :=
    (h.isGreatest_sSup_image_inter_preimage hh hKc hg_cont ha₂).1
  set x : E := t₁ • x₁ + t₂ • x₂
  have hxK : x ∈ K := hg_conc.1 hx₁.1 hx₂.1 ht₁ ht₂ ht
  have hx_fibre : x ∈ K ∩ h ⁻¹' {t₁ • a₁ + t₂ • a₂} := by
    refine ⟨hxK, ?_⟩
    have ha₁' : h x₁ = a₁ := hx₁.2
    have ha₂' : h x₂ = a₂ := hx₂.2
    simp only [mem_preimage, mem_singleton_iff]
    rw [map_convex_combo h ht, ha₁', ha₂']
  have hmem : t₁ • a₁ + t₂ • a₂ ∈ h '' K := ⟨x, hxK, hx_fibre.2⟩
  have hge : g x ≤ sSup (g '' (K ∩ h ⁻¹' {t₁ • a₁ + t₂ • a₂})) :=
    (h.isGreatest_sSup_image_inter_preimage hh hKc hg_cont hmem).2 (mem_image_of_mem g hx_fibre)
  have hconc_x : t₁ • g x₁ + t₂ • g x₂ ≤ g x := hg_conc.2 hx₁.1 hx₂.1 ht₁ ht₂ ht
  simpa only [hgx₁, hgx₂] using hconc_x.trans hge

end PartialExtrema

section ComplexBand

/-- The complex plane band `{z : ℂ | z.re ∈ I ∧ m z.re ≤ z.im ∧ z.im ≤ M z.re}` bounded below by a
convex function `m` and above by a concave function `M` on `I` is convex in `ℂ`. -/
theorem ConvexOn.convex_complex_regionBetween {I : Set ℝ} {m M : ℝ → ℝ} (hm : ConvexOn ℝ I m)
    (hM : ConcaveOn ℝ I M) : Convex ℝ {z : ℂ | z.re ∈ I ∧ m z.re ≤ z.im ∧ z.im ≤ M z.re} := by
  have hband : Convex ℝ (TauCeti.closedRegionBetween m M I) := hm.convex_closedRegionBetween hM
  have hpre :
      {z : ℂ | z.re ∈ I ∧ m z.re ≤ z.im ∧ z.im ≤ M z.re} =
        Complex.equivRealProdCLM.toLinearMap ⁻¹' TauCeti.closedRegionBetween m M I := by
    ext z
    simp [TauCeti.mem_closedRegionBetween, Complex.equivRealProdCLM_apply]
  rw [hpre]
  exact hband.linear_preimage Complex.equivRealProdCLM.toLinearMap

end ComplexBand

section Witnesses

private noncomputable def unitDiskProj : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap.toAffineMap

private theorem unitDiskProj_apply (x : EuclideanSpace ℝ (Fin 2)) : unitDiskProj x = x 0 := rfl

private theorem continuous_unitDiskProj : Continuous unitDiskProj :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous

private theorem mem_closedBall_toLp_fst {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    WithLp.toLp 2 ![a, 0] ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖WithLp.toLp 2 ![a, 0]‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have ha_sq : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, 0])]

private theorem image_unitDiskProj_closedBall :
    unitDiskProj '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = Icc (-1 : ℝ) 1 := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have h0 : |x 0| ≤ 1 := (PiLp.norm_apply_le x 0).trans hx_norm
    exact abs_le.mp h0
  · intro ha
    exact ⟨WithLp.toLp 2 ![a, 0], mem_closedBall_toLp_fst ha, by simp [unitDiskProj_apply]⟩

/-- Positive non-vacuity witness: on the closed unit disk `Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)`, projecting onto the first coordinate and minimizing
`x ↦ x 0 ^ 2 + x 1 ^ 2` over each fibre yields `a ↦ a ^ 2`, which is convex on `[-1, 1]`. -/
theorem convexOn_sInf_fibre_unitDisk_normSq :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let h : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap.toAffineMap
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    (∀ a ∈ Icc (-1 : ℝ) 1, sInf (f '' (K ∩ h ⁻¹' {a})) = a ^ 2) ∧
      ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun a ↦ sInf (f '' (K ∩ h ⁻¹' {a}))) := by
  intro K h f
  have hK_im : h '' K = Icc (-1 : ℝ) 1 := image_unitDiskProj_closedBall
  have hval : ∀ a ∈ Icc (-1 : ℝ) 1, sInf (f '' (K ∩ h ⁻¹' {a})) = a ^ 2 := by
    intro a ha
    have hmem : a ^ 2 ∈ f '' (K ∩ h ⁻¹' {a}) :=
      ⟨WithLp.toLp 2 ![a, 0], ⟨mem_closedBall_toLp_fst ha, by simp [h]⟩, by simp [f]⟩
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨a ^ 2, ?_⟩ hmem
      rintro _ ⟨x, ⟨-, hx_a⟩, rfl⟩
      have hx0 : x 0 = a := hx_a
      dsimp only [f]
      rw [hx0]
      nlinarith [sq_nonneg (x 1)]
    · refine le_csInf ⟨a ^ 2, hmem⟩ ?_
      rintro _ ⟨x, ⟨-, hx_a⟩, rfl⟩
      have hx0 : x 0 = a := hx_a
      dsimp only [f]
      rw [hx0]
      nlinarith [sq_nonneg (x 1)]
  refine ⟨hval, ?_⟩
  have hf_cont : ContinuousOn f K := by
    refine Continuous.continuousOn ?_
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    exact (hc0.pow 2).add (hc1.pow 2)
  have hf_conv : ConvexOn ℝ K f := by
    refine ⟨convex_closedBall 0 1, ?_⟩
    intro x _ y _ t₁ t₂ ht₁ ht₂ ht
    dsimp only [f]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : (t₁ * x 0 + t₂ * y 0) ^ 2 ≤ t₁ * x 0 ^ 2 + t₂ * y 0 ^ 2 := by
      have : t₁ * x 0 ^ 2 + t₂ * y 0 ^ 2 - (t₁ * x 0 + t₂ * y 0) ^ 2 =
          t₁ * t₂ * (x 0 - y 0) ^ 2 := by
        have ht2 : t₂ = 1 - t₁ := by linarith
        rw [ht2]
        ring
      nlinarith [mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg (x 0 - y 0))]
    have h1 : (t₁ * x 1 + t₂ * y 1) ^ 2 ≤ t₁ * x 1 ^ 2 + t₂ * y 1 ^ 2 := by
      have : t₁ * x 1 ^ 2 + t₂ * y 1 ^ 2 - (t₁ * x 1 + t₂ * y 1) ^ 2 =
          t₁ * t₂ * (x 1 - y 1) ^ 2 := by
        have ht2 : t₂ = 1 - t₁ := by linarith
        rw [ht2]
        ring
      nlinarith [mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg (x 1 - y 1))]
    linarith
  rw [← hK_im]
  exact hf_conv.convexOn_sInf_fibre (isCompact_closedBall 0 1) continuous_unitDiskProj hf_cont

/-- Sharpness witness for convexity of `f`: on the closed unit disk `Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)` with first-coordinate projection `h`, the continuous non-convex
function `f x = -(x 0) ^ 2` has fibre minimum `a ↦ -a ^ 2`, which is not convex on `[-1, 1]`. -/
theorem not_convexOn_sInf_fibre_unitDisk_neg_sq :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let h : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap.toAffineMap
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0 ^ 2)
    (∀ a ∈ Icc (-1 : ℝ) 1, sInf (f '' (K ∩ h ⁻¹' {a})) = -a ^ 2) ∧
      ¬ ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun a ↦ sInf (f '' (K ∩ h ⁻¹' {a}))) := by
  intro K h f
  have hval : ∀ a ∈ Icc (-1 : ℝ) 1, sInf (f '' (K ∩ h ⁻¹' {a})) = -a ^ 2 := by
    intro a ha
    have himg : f '' (K ∩ h ⁻¹' {a}) = {-a ^ 2} := by
      ext r
      constructor
      · rintro ⟨x, ⟨-, hx_a⟩, rfl⟩
        have hx0 : x 0 = a := hx_a
        simp [f, hx0]
      · intro hr
        rw [mem_singleton_iff] at hr
        exact ⟨WithLp.toLp 2 ![a, 0], ⟨mem_closedBall_toLp_fst ha, by simp [h]⟩, by simp [f, hr]⟩
    rw [himg, csInf_singleton]
  refine ⟨hval, fun hconv ↦ ?_⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid := hconv.2 hm1 hp1 hhalf hhalf hsum
  dsimp only at hmid
  have h0 : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [h0, hval 0 (by norm_num), hval (-1) hm1, hval 1 hp1] at hmid
  norm_num at hmid

end Witnesses
