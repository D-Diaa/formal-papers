/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.PoincareHopf.DiskIndex
public import PaperLib.Geometry.Manifold.PoincareHopf.Theorem

import Mathlib.Analysis.Complex.Norm
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.Diffeomorph.PointMotion
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence

/-!
# Hopf's Converse and Nowhere-Vanishing Vector Fields on Closed Surfaces

Establishes the converse of the Poincaré–Hopf obstruction for closed smooth boundaryless surfaces
(orientable or non-orientable): a compact connected smooth boundaryless `2`-manifold `M` admits a
continuous nowhere-vanishing tangent vector field if and only if `TauCeti.eulerChar M = 0`. For an
arbitrary (possibly disconnected) compact smooth boundaryless `2`-manifold, a continuous
nowhere-vanishing tangent vector field exists if and only if every connected component has Euler
characteristic `0`.

## Main declarations

- `PaperLib.PoincareHopf.exists_diffeomorph_image_finite_subset_open`: moving any finite subset of
  a connected smooth manifold of dimension `≥ 2` into a given nonempty open set by a diffeomorphism.
- `PaperLib.PoincareHopf.exists_continuous_vectorField_ne_zero_of_eulerChar_eq_zero`: Hopf's
  converse for compact connected smooth boundaryless `2`-manifolds (orientable or non-orientable).
- `PaperLib.PoincareHopf.exists_continuous_vectorField_ne_zero_iff_eulerChar_eq_zero`: equivalence
  between admitting a continuous nowhere-vanishing tangent vector field and `χ(M) = 0` for closed
  connected smooth surfaces.
- `PaperLib.PoincareHopf.exists_continuous_vectorField_ne_zero_iff_forall_connectedComponent`:
  componentwise characterization for arbitrary (possibly disconnected) compact smooth boundaryless
  `2`-manifolds.
-/

public section

noncomputable section

open Bundle Filter Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace PaperLib.PoincareHopf

/-! ### Section 1: Moving finite subsets into an open set (`dim M ≥ 2`) -/

section PointMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- On an open preconnected subset `V` of a smooth boundaryless manifold `M`, any point `x₀ ∈ V`
can be moved to any `y ∈ V` by a global smooth diffeomorphism fixing `Vᶜ` pointwise. -/
private theorem exists_diffeomorph_apply_eq_of_isOpen_isPreconnected {V : Set M} (hV : IsOpen V)
    (hVc : IsPreconnected V) {x₀ y : M} (hx₀ : x₀ ∈ V) (hy : y ∈ V) :
    ∃ Φ : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, Φ x₀ = y ∧ EqOn Φ id Vᶜ := by
  let A : Set M :=
    {z ∈ V | ∃ Φ : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, Φ x₀ = z ∧ EqOn Φ id Vᶜ}
  have hAo : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨hzV, Φ, hΦx₀, hΦc⟩
    obtain ⟨U, hUo, hzU, K, S, f, _, hKV, _, _, hSf, _, hSc⟩ :=
      exists_contMDiff_family_apply_eq (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) le_top hV hzV
    refine ⟨U ∩ V, fun w hw ↦ ⟨hw.2, Φ.trans (S (f w)), ?_, ?_⟩, hUo.inter hV, ⟨hzU, hzV⟩⟩
    · change S (f w) (Φ x₀) = w
      rw [hΦx₀, hSf w hw.1]
    · intro p hp
      change S (f w) (Φ p) = p
      rw [hΦc hp, id_eq]
      exact hSc (f w) fun hpK ↦ hp (hKV hpK)
  have hVAo : IsOpen (V \ A) := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨hzV, hzA⟩
    obtain ⟨U, hUo, hzU, K, S, f, _, hKV, _, _, hSf, _, hSc⟩ :=
      exists_contMDiff_family_apply_eq (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) le_top hV hzV
    refine ⟨U ∩ V, fun w hw ↦ ⟨hw.2, fun ⟨_, Φ, hΦx₀, hΦc⟩ ↦ hzA ⟨hzV, Φ.trans (S (f w)).symm, ?_,
        ?_⟩⟩, hUo.inter hV, ⟨hzU, hzV⟩⟩
    · change (S (f w)).symm (Φ x₀) = z
      have hback : (S (f w)).symm w = z := (S (f w)).symm_apply_eq.2 (hSf w hw.1).symm
      rw [hΦx₀, hback]
    · intro p hp
      change (S (f w)).symm (Φ p) = p
      rw [hΦc hp, id_eq]
      have hfix : S (f w) p = p := hSc (f w) fun hpK ↦ hp (hKV hpK)
      conv_lhs => rw [← hfix]
      exact Diffeomorph.symm_apply_apply (S (f w)) p
  have hsub : V ⊆ A ∪ (V \ A) := fun z hz ↦ by
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · exact Or.inr ⟨hz, hzA⟩
  have hneA : (V ∩ A).Nonempty := ⟨x₀, hx₀, hx₀, Diffeomorph.refl _ _ _, rfl, fun _ _ ↦ rfl⟩
  by_contra hnot
  have hyA : y ∉ A := fun hyA ↦ hnot hyA.2
  obtain ⟨z, _, hzA, hzVA⟩ := hVc A (V \ A) hAo hVAo hsub hneA ⟨y, hy, hy, hyA⟩
  exact hzVA.2 hzA

/-- **Moving a finite set into an open set.** In a connected smooth boundaryless manifold `M` of
dimension at least `2`, for every nonempty open set `U ⊆ M` and finite subset `F ⊆ M`, there exists
a smooth diffeomorphism `Φ` of `M` sending every point of `F` into `U`. -/
theorem exists_diffeomorph_image_finite_subset_open [ConnectedSpace M]
    (hE : 1 < Module.rank ℝ E) {U : Set M} (hU : IsOpen U) (hUne : U.Nonempty) (F : Finset M) :
    ∃ Φ : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, ∀ x ∈ F, Φ x ∈ U := by
  classical
  have hNontriv : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.rank ℝ E = 0 := rank_subsingleton' ℝ E
    rw [h0] at hE
    exact not_lt_of_ge zero_le_one hE
  have hUinf : U.Infinite := by
    let U' : Opens M := ⟨U, hU⟩
    have : Nonempty U' := hUne.to_subtype
    have : Infinite U' := infinite_of_nontrivial_model (E := E) (X := U')
    exact Set.infinite_coe_iff.1 this
  induction F using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨Φ₁, hΦ₁⟩ := ih
    let S : Set M := Φ₁ '' (s : Set M)
    have hSfin : S.Finite := s.finite_toSet.image Φ₁
    have hSconn : IsConnected Sᶜ := isConnected_compl_of_finite_of_one_lt_rank hE hSfin
    have haS : Φ₁ a ∈ Sᶜ := fun ⟨x, hx, hxeq⟩ ↦ ha (Φ₁.injective hxeq ▸ hx)
    obtain ⟨u, huU, huS⟩ := (hUinf.sdiff hSfin).nonempty
    obtain ⟨Ψ, hΨa, hΨfix⟩ := exists_diffeomorph_apply_eq_of_isOpen_isPreconnected (E := E)
      hSfin.isClosed.isOpen_compl hSconn.isPreconnected haS huS
    refine ⟨Φ₁.trans Ψ, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · change Ψ (Φ₁ x) ∈ U; rw [hΨa]; exact huU
    · change Ψ (Φ₁ x) ∈ U
      have hmem : Φ₁ x ∈ (Sᶜ)ᶜ := by rw [compl_compl]; exact mem_image_of_mem Φ₁ hxs
      rw [hΨfix hmem, id_eq]
      exact hΦ₁ x hxs

end PointMotion

/-! ### Section 2: Hopf's converse and characterization for closed smooth 2-manifolds -/

section ClosedSurfaces

/-- Radial retraction `ℂ → ℂ` onto the closed unit disk `Metric.closedBall 0 1`. -/
private def diskRetract (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else (‖z‖⁻¹ : ℝ) • z

private theorem continuous_diskRetract : Continuous diskRetract := by
  have hcl1 : IsClosed {z : ℂ | ‖z‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have hcl2 : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hcont2 : ContinuousOn (fun z : ℂ ↦ (‖z‖⁻¹ : ℝ) • z) {z : ℂ | 1 ≤ ‖z‖} :=
    (continuous_norm.continuousOn.inv₀ fun z hz ↦ by
      have h1 : 1 ≤ ‖z‖ := hz; linarith).smul continuousOn_id
  rw [← continuousOn_univ, ← show {z : ℂ | ‖z‖ ≤ 1} ∪ {z : ℂ | 1 ≤ ‖z‖} = univ
    by ext z; simp [le_total]]
  refine ContinuousOn.union_of_isClosed
    (continuousOn_id.congr fun z hz ↦ by
      have hz' : ‖z‖ ≤ 1 := hz
      simp only [diskRetract, ite_eq_left hz', id_eq])
    (hcont2.congr fun z hz ↦ by
      have h1 : 1 ≤ ‖z‖ := hz
      by_cases hle : ‖z‖ ≤ 1
      · have heq : ‖z‖ = 1 := le_antisymm hle h1
        rw [diskRetract, ite_eq_left hle]; simp [heq]
      · simp only [diskRetract, ite_eq_right hle]) hcl1 hcl2

private theorem norm_diskRetract_le_one (z : ℂ) : ‖diskRetract z‖ ≤ 1 := by
  simp only [diskRetract]
  split_ifs with hle
  · exact hle
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (norm_ne_zero_iff.1 (by linarith)))]

private theorem diskRetract_eq_self {z : ℂ} (hz : ‖z‖ ≤ 1) : diskRetract z = z := by
  simp only [diskRetract, ite_eq_left hz]

/-- Affine rescaling `z ↦ c₀ + R • z` as a `C¹` diffeomorphism of `ℂ`. -/
private def rescaleDiffeo (c₀ : ℂ) {R : ℝ} (hR_pos : 0 < R) :
    ℂ ≃ₘ^(1 : ℕ∞ω)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun z := c₀ + R • z
  invFun y := (R⁻¹ : ℝ) • (y - c₀)
  left_inv z := by
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hR_pos), one_smul]
  right_inv y := by
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hR_pos), one_smul, add_sub_cancel]
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.const_smul R))
  contMDiff_invFun := contMDiff_iff_contDiff.2 ((contDiff_id.sub contDiff_const).const_smul R⁻¹)

/-- The rescaled chart coordinate expression of a vector field `w` extended radially by
`diskRetract` to all of `ℂ`. -/
private def chartLocalField {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (φ : OpenPartialHomeomorph M ℂ) (c₀ : ℂ) {R : ℝ} (hR_pos : 0 < R)
    (w : (x : M) → TangentSpace 𝓘(ℝ, ℂ) x) (z : ℂ) : ℂ :=
  (R⁻¹ : ℝ) • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm (rescaleDiffeo c₀ hR_pos (diskRetract z)))
    (w (φ.symm (rescaleDiffeo c₀ hR_pos (diskRetract z))))

/-- Reading a vector field `w` in a rescaled chart `φ` around `c₀` of radius `R` (extended radially
by `diskRetract`) produces a continuous planar field `chartLocalField φ c₀ hR_pos w` whose zeros
lie in `ball 0 1` and whose local indices sum to the same total as `w`. -/
private theorem chartLocalField_properties
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) 1 M]
    (φ : OpenPartialHomeomorph M ℂ) (hφ_atlas : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 M)
    {c₀ : ℂ} {R : ℝ} (hR_pos : 0 < R) (hclosed_sub : closedBall c₀ R ⊆ φ.target)
    {w : (x : M) → TangentSpace 𝓘(ℝ, ℂ) x} (hw_cont : Continuous fun x ↦ TotalSpace.mk' ℂ x (w x))
    {Zw : Finset M} (hZw : ∀ x : M, x ∈ Zw ↔ w x = 0)
    (hZw_sub : ∀ x ∈ Zw, x ∈ φ.symm '' ball c₀ (R / 2)) :
    ∃ hg : Continuous (chartLocalField φ c₀ hR_pos w),
      let Zg := Zw.image (fun x ↦ (rescaleDiffeo c₀ hR_pos).symm (φ x))
      (∀ z, z ∈ Zg ↔ chartLocalField φ c₀ hR_pos w z = 0) ∧ (∀ z ∈ Zg, ‖z‖ < 1) ∧
      ∑ z ∈ Zg, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
          (v := fun x : ℂ ↦ (chartLocalField φ c₀ hR_pos w x : TangentSpace 𝓘(ℝ, ℂ) x))
          (continuous_totalSpaceMk_model hg) z =
        ∑ x ∈ Zw, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex hw_cont x := by
  classical
  let aff := rescaleDiffeo c₀ hR_pos
  let g := chartLocalField φ c₀ hR_pos w
  let rescaledSymm : ℂ → M := fun z ↦ φ.symm (aff z)
  let toDisk : M → ℂ := fun x ↦ aff.symm (φ x)
  let gLocal : ℂ → ℂ := fun z ↦
    (R⁻¹ : ℝ) • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (rescaledSymm z) (w (rescaledSymm z))
  have haff_mem : ∀ z ∈ closedBall (0 : ℂ) 1, aff z ∈ closedBall c₀ R := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm]
    change ‖c₀ + R • z - c₀‖ ≤ R
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hR_pos)]
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hz
    nlinarith
  have hgLocal_contOn : ContinuousOn gLocal (closedBall 0 1) := by
    have hres_cont : ContinuousOn rescaledSymm (closedBall 0 1) :=
      φ.continuousOn_invFun.comp aff.continuous.continuousOn fun z hz ↦ hclosed_sub (haff_mem z hz)
    have htm : ContinuousOn (tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ)
        (π ℂ (TangentSpace 𝓘(ℝ, ℂ)) ⁻¹' φ.source) := fun p hp ↦
      ((contMDiffAt_of_mem_maximalAtlas hφ_atlas hp).continuousAt_tangentMap
        (x₀ := p) le_rfl).continuousWithinAt
    have htm_snd : ContinuousOn (fun p : TangentBundle 𝓘(ℝ, ℂ) M ↦
        (tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p).2) (π ℂ (TangentSpace 𝓘(ℝ, ℂ)) ⁻¹' φ.source) :=
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous).comp_continuousOn
        htm
    exact continuousOn_const.smul (htm_snd.comp (hw_cont.comp_continuousOn hres_cont)
      fun z hz ↦ φ.map_target (hclosed_sub (haff_mem z hz)))
  have hg_cont : Continuous g :=
    hgLocal_contOn.comp_continuous continuous_diskRetract fun z ↦
      mem_closedBall_zero_iff.2 (norm_diskRetract_le_one z)
  let gVF : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z := fun z ↦ (g z : TangentSpace 𝓘(ℝ, ℂ) z)
  let Zg : Finset ℂ := Zw.image toDisk
  have hmfderiv_inj : ∀ y ∈ φ.target, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y)) := fun y hy ↦ by
    have hld := φ.isLocalDiffeomorphAt_of_mem_maximalAtlas hφ_atlas (φ.map_target hy)
    rw [← hld.mfderivToContinuousLinearEquiv_coe one_ne_zero]
    exact (hld.mfderivToContinuousLinearEquiv one_ne_zero).injective
  have hg_zero_iff : ∀ z : ℂ, g z = 0 ↔ w (rescaledSymm (diskRetract z)) = 0 := fun z ↦ by
    change (R⁻¹ : ℝ) • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (rescaledSymm (diskRetract z))
      (w (rescaledSymm (diskRetract z))) = 0 ↔ _
    rw [smul_eq_zero]
    simp only [inv_eq_zero, ne_of_gt hR_pos, false_or]
    have hmem : aff (diskRetract z) ∈ φ.target :=
      hclosed_sub (haff_mem _ (mem_closedBall_zero_iff.2 (norm_diskRetract_le_one z)))
    exact ⟨fun h ↦ hmfderiv_inj _ hmem (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
  have hZg_ball : ∀ z ∈ Zg, ‖z‖ < 1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y, hy, rfl⟩ := hZw_sub x hx
    have hyt : y ∈ φ.target :=
      hclosed_sub (ball_subset_closedBall (ball_subset_ball (by linarith : R / 2 ≤ R) hy))
    rw [mem_ball, dist_eq_norm] at hy
    change ‖(R⁻¹ : ℝ) • (φ (φ.symm y) - c₀)‖ < 1
    rw [φ.right_inv hyt, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hR_pos))]
    have h1 : R⁻¹ * ‖y - c₀‖ < R⁻¹ * (R / 2) := mul_lt_mul_of_pos_left hy (inv_pos.2 hR_pos)
    have hhalf : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [ne_of_gt hR_pos]
    linarith
  have hZg_eq : ∀ z : ℂ, z ∈ Zg ↔ g z = 0 := fun z ↦ by
    rw [hg_zero_iff]
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      have hret_eq := diskRetract_eq_self
        (le_of_lt (hZg_ball (toDisk x) (Finset.mem_image_of_mem _ hx)))
      obtain ⟨y, hy, rfl⟩ := hZw_sub x hx
      have hyt : y ∈ φ.target :=
        hclosed_sub (ball_subset_closedBall (ball_subset_ball (by linarith : R / 2 ≤ R) hy))
      rw [hret_eq]
      have hres : rescaledSymm (toDisk (φ.symm y)) = φ.symm y := by
        simp only [rescaledSymm, toDisk, φ.right_inv hyt, Diffeomorph.apply_symm_apply]
      rw [hres]; exact (hZw _).1 hx
    · intro hw0
      have hmemZw : rescaledSymm (diskRetract z) ∈ Zw := (hZw _).2 hw0
      obtain ⟨y, hy, hy_eq⟩ := hZw_sub _ hmemZw
      have hyt : y ∈ φ.target :=
        hclosed_sub (ball_subset_closedBall (ball_subset_ball (by linarith : R / 2 ≤ R) hy))
      have hret_t : aff (diskRetract z) ∈ φ.target :=
        hclosed_sub (haff_mem _ (mem_closedBall_zero_iff.2 (norm_diskRetract_le_one z)))
      have heq_y : aff (diskRetract z) = y := φ.symm.injOn hret_t hyt hy_eq.symm
      have hnorm_ret : ‖diskRetract z‖ < 1 / 2 := by
        rw [mem_ball, dist_eq_norm] at hy
        have hsub : R • diskRetract z = y - c₀ := eq_sub_of_add_eq' heq_y
        have h1 : R * ‖diskRetract z‖ < R / 2 := by
          have := congrArg norm hsub
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hR_pos)] at this
          linarith
        nlinarith
      have hz_le : ‖z‖ ≤ 1 := by
        by_contra hgt
        simp only [diskRetract, ite_eq_right hgt, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (norm_ne_zero_iff.1 (by linarith)))] at hnorm_ret
        linarith
      have hret_id := diskRetract_eq_self hz_le
      rw [hret_id] at hmemZw hret_t
      refine Finset.mem_image.2 ⟨rescaledSymm z, hmemZw, ?_⟩
      simp only [toDisk, rescaledSymm, φ.right_inv hret_t, Diffeomorph.symm_apply_apply]
  let Udisk : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  let fDisk : Udisk → M := fun z ↦ rescaledSymm z.1
  have hfDisk_ld : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fDisk :=
    isLocalDiffeomorph_iff.2 fun z ↦
      ((isLocalDiffeomorph_iff.1 (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ))
        (U := Udisk) (n := 1)) z).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
        (isLocalDiffeomorph_iff.1 aff.isLocalDiffeomorph z.1)).comp (K := 𝓘(ℝ, ℂ)) (P := M)
        (φ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hφ_atlas
          (hclosed_sub (haff_mem z.1 (ball_subset_closedBall z.2))))
  have hmfderiv_inv : ∀ y ∈ φ.target, ∀ u : TangentSpace 𝓘(ℝ, ℂ) (φ.symm y),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y) u) = u := by
    intro y hy u
    have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hcomp := (mfderiv_comp (φ.symm y)
      ((contMDiffAt_symm_of_mem_maximalAtlas hφ_atlas (φ.map_source hx)).mdifferentiableAt
        one_ne_zero)
      ((contMDiffAt_of_mem_maximalAtlas hφ_atlas hx).mdifferentiableAt one_ne_zero)).symm.trans
      ((Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hx)
        fun _ hp ↦ φ.left_inv hp).mfderiv_eq.trans mfderiv_id)
    have hstep : ∀ y' : ℂ, y' = φ (φ.symm y) → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y'
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y) u) = u := by
      rintro _ rfl; exact congrArg (fun L ↦ L u) hcomp
    exact hstep y (φ.right_inv hy).symm
  have hpull_eq : pullbackVectorField hfDisk_ld w =
      pullbackVectorField (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (U := Udisk) (n := 1))
        gVF := by
    funext z
    have hg_z : g z.1 = gLocal z.1 :=
      congrArg gLocal (diskRetract_eq_self (le_of_lt (mem_ball_zero_iff.1 z.2)))
    let v0 : TangentSpace 𝓘(ℝ, ℂ) z := (g z.1 : ℂ)
    have hsub_pull : pullbackVectorField
        (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (U := Udisk) (n := 1)) gVF z = v0 := by
      rw [pullbackVectorField_eq_iff, mfderiv_subtype_val]
      exact tangentSpaceOpenEquiv_apply z v0
    rw [hsub_pull, pullbackVectorField_eq_iff]
    have haff_t : aff z.1 ∈ φ.target := hclosed_sub (haff_mem z.1 (ball_subset_closedBall z.2))
    have hcomp1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fDisk z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (aff z.1)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (aff ∘ Subtype.val) z) :=
      mfderiv_comp z
        ((contMDiffAt_symm_of_mem_maximalAtlas hφ_atlas haff_t).mdifferentiableAt one_ne_zero)
        ((aff.contMDiff.mdifferentiable one_ne_zero z.1).comp z
          ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (U := Udisk) (n := 1)).mdifferentiable
            one_ne_zero z))
    have haff_deriv : HasFDerivAt (fun x : ℂ ↦ aff x) (R • ContinuousLinearMap.id ℝ ℂ) z.1 := by
      have h1 : HasFDerivAt (fun x : ℂ ↦ c₀ + R • x)
          ((0 : ℂ →L[ℝ] ℂ) + R • ContinuousLinearMap.id ℝ ℂ) z.1 :=
        (hasFDerivAt_const c₀ z.1).add ((hasFDerivAt_id z.1).const_smul R)
      rw [zero_add] at h1; exact h1
    have hcomp2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (aff ∘ Subtype.val) z v0 = R • g z.1 := by
      rw [mfderiv_comp_subtype_val_apply, haff_deriv.hasMFDerivAt.mfderiv]
      rfl
    rw [hcomp1, ContinuousLinearMap.comp_apply, hcomp2, hg_z]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (aff z.1)
      (R • ((R⁻¹ : ℝ) • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (rescaledSymm z.1) (w (rescaledSymm z.1)))) =
      w (rescaledSymm z.1)
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hR_pos), one_smul]
    exact hmfderiv_inv (aff z.1) haff_t (w (rescaledSymm z.1))
  refine ⟨hg_cont, hZg_eq, hZg_ball, ?_⟩
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    let zU : Udisk := ⟨toDisk x, mem_ball_zero_iff.2
      (hZg_ball (toDisk x) (Finset.mem_image_of_mem _ hx))⟩
    obtain ⟨y, hy, rfl⟩ := hZw_sub x hx
    have hyt : y ∈ φ.target :=
      hclosed_sub (ball_subset_closedBall (ball_subset_ball (by linarith : R / 2 ≤ R) hy))
    have hfDisk_z : fDisk zU = φ.symm y := by
      simp only [fDisk, rescaledSymm, zU, toDisk, φ.right_inv hyt, Diffeomorph.apply_symm_apply]
    have h1 := vectorFieldIndex_pullback (E := ℂ) (n := 1) Complex.finrank_real_complex
      (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (U := Udisk) (n := 1))
      (v := gVF) (continuous_totalSpaceMk_model hg_cont) zU
    have h2 := vectorFieldIndex_pullback (E := ℂ) (n := 1) Complex.finrank_real_complex
      hfDisk_ld hw_cont zU
    rw [hfDisk_z] at h2
    exact h1.symm.trans ((vectorFieldIndex_congr_nhds (z := zU) Complex.finrank_real_complex
      (continuous_pullbackVectorField
        (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (U := Udisk) (n := 1))
        (continuous_totalSpaceMk_model hg_cont))
      (continuous_pullbackVectorField hfDisk_ld hw_cont)
      (Filter.EventuallyEq.of_eq hpull_eq.symm)).trans h2)
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨y₁, hy₁, rfl⟩ := hZw_sub x₁ hx₁
    obtain ⟨y₂, hy₂, rfl⟩ := hZw_sub x₂ hx₂
    have hyt₁ : y₁ ∈ φ.target :=
      hclosed_sub (ball_subset_closedBall (ball_subset_ball (by linarith : R / 2 ≤ R) hy₁))
    have hyt₂ : y₂ ∈ φ.target :=
      hclosed_sub (ball_subset_closedBall (ball_subset_ball (by linarith : R / 2 ≤ R) hy₂))
    have hφeq : φ (φ.symm y₁) = φ (φ.symm y₂) := aff.symm.injective heq
    rw [φ.right_inv hyt₁, φ.right_inv hyt₂] at hφeq
    rw [hφeq]

/-- Gluing a continuous nowhere-vanishing planar extension `gTilde` on `closedBall 0 1` (agreeing
with `chartLocalField φ c₀ hR_pos w` on `sphere 0 1`) back into the chart `φ` produces a global
continuous nowhere-vanishing tangent vector field on `M`. -/
private theorem exists_glued_vectorField_of_disk_extension
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) 1 M]
    (φ : OpenPartialHomeomorph M ℂ) (hφ_atlas : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 M)
    {c₀ : ℂ} {R : ℝ} (hR_pos : 0 < R) (hclosed_sub : closedBall c₀ R ⊆ φ.target)
    {w : (x : M) → TangentSpace 𝓘(ℝ, ℂ) x} (hw_cont : Continuous fun x ↦ TotalSpace.mk' ℂ x (w x))
    (hw_out : ∀ x : M, w x = 0 → x ∈ φ.symm '' ball c₀ (R / 2))
    {gTilde : ℂ → ℂ} (hgTilde_cont : ContinuousOn gTilde (closedBall 0 1))
    (hgTilde_ne : ∀ z ∈ closedBall (0 : ℂ) 1, gTilde z ≠ 0)
    (hgTilde_eq : Set.EqOn gTilde (chartLocalField φ c₀ hR_pos w) (sphere 0 1)) :
    ∃ v : (x : M) → TangentSpace 𝓘(ℝ, ℂ) x,
      (Continuous fun x ↦ TotalSpace.mk' ℂ x (v x)) ∧ ∀ x : M, v x ≠ 0 := by
  classical
  let aff := rescaleDiffeo c₀ hR_pos
  let toDisk : M → ℂ := fun x ↦ aff.symm (φ x)
  have hmfderiv_inv : ∀ y ∈ φ.target, ∀ u : TangentSpace 𝓘(ℝ, ℂ) (φ.symm y),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y) u) = u := by
    intro y hy u
    have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hcomp := (mfderiv_comp (φ.symm y)
      ((contMDiffAt_symm_of_mem_maximalAtlas hφ_atlas (φ.map_source hx)).mdifferentiableAt
        one_ne_zero)
      ((contMDiffAt_of_mem_maximalAtlas hφ_atlas hx).mdifferentiableAt one_ne_zero)).symm.trans
      ((Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hx)
        fun _ hp ↦ φ.left_inv hp).mfderiv_eq.trans mfderiv_id)
    have hstep : ∀ y' : ℂ, y' = φ (φ.symm y) → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y'
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y) u) = u := by
      rintro _ rfl; exact congrArg (fun L ↦ L u) hcomp
    exact hstep y (φ.right_inv hy).symm
  let K : Set M := φ.symm '' closedBall c₀ R
  let v : (x : M) → TangentSpace 𝓘(ℝ, ℂ) x := fun x ↦
    if x ∈ K then mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) (R • gTilde (toDisk x)) else w x
  have hK_sub_src : K ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩; exact φ.map_target (hclosed_sub hy)
  have hK_toDisk : ∀ x ∈ K, toDisk x ∈ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hyc : y ∈ closedBall c₀ R := hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    change ‖(R⁻¹ : ℝ) • (φ (φ.symm y) - c₀)‖ ≤ 1
    rw [φ.right_inv (hclosed_sub hyc), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hR_pos))]
    exact (inv_mul_le_iff₀ hR_pos).2 (by linarith)
  have hv_eq_w_on_sphere : ∀ x ∈ φ.symm '' sphere c₀ R,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) (R • gTilde (toDisk x)) = w x := by
    rintro _ ⟨y, hy, rfl⟩
    have hyt : y ∈ φ.target := hclosed_sub (sphere_subset_closedBall hy)
    rw [mem_sphere, dist_eq_norm] at hy
    have htd_sphere : toDisk (φ.symm y) ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      change ‖(R⁻¹ : ℝ) • (φ (φ.symm y) - c₀)‖ = 1
      rw [φ.right_inv hyt, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hR_pos)), hy,
        inv_mul_cancel₀ (ne_of_gt hR_pos)]
    have hret1 := diskRetract_eq_self (le_of_eq (mem_sphere_zero_iff_norm.1 htd_sphere))
    have hres_eq : rescaleDiffeo c₀ hR_pos (toDisk (φ.symm y)) = y := by
      simp only [toDisk, aff, φ.right_inv hyt, Diffeomorph.apply_symm_apply]
    rw [hgTilde_eq htd_sphere]
    dsimp only [chartLocalField]
    rw [hret1, hres_eq]
    have hsm : R • ((R⁻¹ : ℝ) •
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y) (w (φ.symm y)) : ℂ)) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y) (w (φ.symm y)) : ℂ) := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hR_pos), one_smul]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (φ.symm y))
        (R • ((R⁻¹ : ℝ) • (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm y) (w (φ.symm y)) : ℂ))) =
      w (φ.symm y)
    rw [hsm, φ.right_inv hyt]
    exact hmfderiv_inv y hyt (w (φ.symm y))
  have hv_cont : Continuous fun x ↦ TotalSpace.mk' ℂ x (v x) := by
    let K₂ : Set M := (φ.symm '' ball c₀ R)ᶜ
    have hK_closed : IsClosed K :=
      ((isCompact_closedBall c₀ R).image_of_continuousOn
        (φ.continuousOn_invFun.mono hclosed_sub)).isClosed
    have hK₂_closed : IsClosed K₂ :=
      (φ.symm.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans hclosed_sub)).isClosed_compl
    have hunion : K ∪ K₂ = univ := by
      ext x
      simp only [mem_union, mem_univ, iff_true, K, K₂, mem_compl_iff]
      by_cases hx : x ∈ φ.symm '' ball c₀ R
      · exact Or.inl (image_mono ball_subset_closedBall hx)
      · exact Or.inr hx
    rw [← continuousOn_univ, ← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK_closed hK₂_closed
    · have htm_symm : ContinuousOn (tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm)
          (π ℂ (TangentSpace 𝓘(ℝ, ℂ)) ⁻¹' φ.target) := fun p hp ↦
        ((contMDiffAt_symm_of_mem_maximalAtlas hφ_atlas hp).continuousAt_tangentMap
          (x₀ := p) le_rfl).continuousWithinAt
      have hsec_cont : ContinuousOn (fun x : M ↦
          (TotalSpace.mk' ℂ (φ x) (R • gTilde (toDisk x)) : TangentBundle 𝓘(ℝ, ℂ) ℂ)) K :=
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp_continuousOn <|
          (φ.continuousOn.mono hK_sub_src).prodMk <|
            (hgTilde_cont.comp (aff.symm.continuous.comp_continuousOn
              (φ.continuousOn.mono hK_sub_src)) hK_toDisk).const_smul R
      have hcomp := htm_symm.comp hsec_cont fun x hx ↦ φ.map_source (hK_sub_src hx)
      refine hcomp.congr fun x hx ↦ ?_
      simp only [v, hx, ↓reduceIte, Function.comp_apply, tangentMap]
      exact TotalSpace.ext (φ.left_inv (hK_sub_src hx)).symm HEq.rfl
    · refine hw_cont.continuousOn.congr fun x hx ↦ ?_
      by_cases hxK : x ∈ K
      · obtain ⟨y, hy, rfl⟩ := hxK
        have hy_sph : y ∈ sphere c₀ R := by
          rw [mem_sphere]
          refine le_antisymm (mem_closedBall.1 hy) (le_of_not_gt fun hlt ↦ hx ⟨y, hlt, rfl⟩)
        have hmemK : φ.symm y ∈ K := mem_image_of_mem φ.symm hy
        simp only [v, hmemK, ↓reduceIte]
        exact TotalSpace.ext rfl (heq_of_eq (hv_eq_w_on_sphere _ (mem_image_of_mem φ.symm hy_sph)))
      · simp [v, hxK]
  refine ⟨v, hv_cont, fun x ↦ ?_⟩
  by_cases hxK : x ∈ K
  · simp only [v, hxK, ↓reduceIte]
    have hgt : gTilde (toDisk x) ≠ 0 := hgTilde_ne (toDisk x) (hK_toDisk x hxK)
    have hsm : R • gTilde (toDisk x) ≠ 0 := smul_ne_zero (ne_of_gt hR_pos) hgt
    have hld := φ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hφ_atlas
      (φ.map_source (hK_sub_src hxK))
    intro h0
    let vec : TangentSpace 𝓘(ℝ, ℂ) (φ x) := R • gTilde (toDisk x)
    have h0' : (hld.mfderivToContinuousLinearEquiv one_ne_zero) vec = 0 :=
      (congrArg (fun L ↦ L vec) (hld.mfderivToContinuousLinearEquiv_coe one_ne_zero)).trans h0
    exact hsm ((hld.mfderivToContinuousLinearEquiv one_ne_zero).injective
      (h0'.trans (map_zero _).symm))
  · simp only [v, hxK, ↓reduceIte]
    intro hw0
    exact hxK (image_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith))) (hw_out x hw0))

/-- Abstract planar extension helper: if `g : ℂ → ℂ` is continuous with finite zero set `Z` in
`ball 0 1` whose local indices sum to `0`, then `g` admits a continuous nowhere-vanishing
extension on `closedBall 0 1` agreeing with `g` on `sphere 0 1`. -/
private theorem exists_extension_of_zero_index_sum {g : ℂ → ℂ} (hg : Continuous g) {Z : Finset ℂ}
    (hZ : ∀ z, z ∈ Z ↔ g z = 0) (hZball : ∀ z ∈ Z, ‖z‖ < 1)
    (hsum0 : ∑ z ∈ Z, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hg) z = 0) :
    ∃ gTilde : ℂ → ℂ, ContinuousOn gTilde (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, gTilde z ≠ 0) ∧ EqOn gTilde g (sphere 0 1) := by
  have hg_sphere : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0 := fun z hz h0 ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    linarith [hZball z ((hZ z).2 h0)]
  let u : C(Circle, Circle) :=
    ⟨fun w : Circle ↦ ⟨(‖g w‖⁻¹ : ℝ) • g w, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hg_sphere w w.2))])⟩,
      Continuous.subtype_mk
        (((continuous_norm.comp (hg.comp continuous_subtype_val)).inv₀ fun w ↦
          norm_ne_zero_iff.2 (hg_sphere w.1 w.2)).smul (hg.comp continuous_subtype_val)) _⟩
  have hu : ∀ w : Circle, (u w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w := fun _ ↦ rfl
  have hdeg0 : u.circleDegree = 0 :=
    (circleDegree_eq_sum_vectorFieldIndex hg hZ hZball u hu).trans hsum0
  exact exists_continuousOn_ne_zero_extension_closedBall hg hg_sphere u hu hdeg0

/-- Given a continuous tangent vector field `w` on a `ℂ`-manifold `M` whose finite zero set `Zw`
lies in `φ.symm '' ball c₀ (R / 2)` inside a chart `φ` with `closedBall c₀ R ⊆ φ.target` and has
total index `0`, replace `w` inside `φ.symm '' closedBall c₀ R` to obtain a global continuous
nowhere-vanishing tangent vector field on `M`. -/
private theorem exists_continuous_vectorField_ne_zero_of_zeros_in_chart
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) 1 M]
    (φ : OpenPartialHomeomorph M ℂ) (hφ_atlas : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 M)
    {c₀ : ℂ} {R : ℝ} (hR_pos : 0 < R) (hclosed_sub : closedBall c₀ R ⊆ φ.target)
    {w : (x : M) → TangentSpace 𝓘(ℝ, ℂ) x} (hw_cont : Continuous fun x ↦ TotalSpace.mk' ℂ x (w x))
    {Zw : Finset M} (hZw : ∀ x : M, x ∈ Zw ↔ w x = 0)
    (hZw_sub : ∀ x ∈ Zw, x ∈ φ.symm '' ball c₀ (R / 2))
    (hsum0 : ∑ x ∈ Zw, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex hw_cont x =
      0) :
    ∃ v : (x : M) → TangentSpace 𝓘(ℝ, ℂ) x,
      (Continuous fun x ↦ TotalSpace.mk' ℂ x (v x)) ∧ ∀ x : M, v x ≠ 0 := by
  obtain ⟨hg_cont, hZg_eq, hZg_ball, hsum_eq⟩ :=
    chartLocalField_properties φ hφ_atlas hR_pos hclosed_sub hw_cont hZw hZw_sub
  obtain ⟨gTilde, hgTilde_cont, hgTilde_ne, hgTilde_eq⟩ :=
    exists_extension_of_zero_index_sum hg_cont hZg_eq hZg_ball (hsum_eq.trans hsum0)
  exact exists_glued_vectorField_of_disk_extension φ hφ_atlas hR_pos hclosed_sub hw_cont
    (fun x hx ↦ hZw_sub x ((hZw x).2 hx)) hgTilde_cont hgTilde_ne hgTilde_eq

/-- Auxiliary version of Hopf's converse when the surface `M` is modelled directly on `ℂ`. -/
private theorem exists_continuous_vectorField_ne_zero_of_eulerChar_eq_zero_complex
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (hχ : have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) M
      eulerChar M = 0) :
    ∃ v : (x : M) → TangentSpace 𝓘(ℝ, ℂ) x,
      (Continuous fun x ↦ TotalSpace.mk' ℂ x (v x)) ∧ ∀ x : M, v x ≠ 0 := by
  classical
  dsimp only at hχ
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) M
  obtain ⟨f, hf⟩ := exists_isMorse (I := 𝓘(ℝ, ℂ)) (M := M)
  obtain ⟨X, hX⟩ := hf.exists_isAdaptedPseudoGradient
  have hXcont : Continuous fun x ↦ TotalSpace.mk' ℂ x (X x) := hX.contMDiff.continuous
  have hZfin : {x : M | X x = 0}.Finite := by
    have heq : {x : M | X x = 0} = criticalPoints 𝓘(ℝ, ℂ) f := by
      ext x; rw [mem_ofPred_eq, mem_criticalPoints]; exact hX.eq_zero_iff
    rw [heq]; exact hf.finite_criticalPoints
  obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := M)
  let φ : OpenPartialHomeomorph M ℂ := chartAt ℂ x₀
  have hx₀_src : x₀ ∈ φ.source := mem_chart_source ℂ x₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 φ.open_target (φ x₀) (φ.map_source hx₀_src)
  let R : ℝ := r / 2
  have hR_pos : 0 < R := half_pos hr_pos
  have hclosed_sub : closedBall (φ x₀) R ⊆ φ.target :=
    (closedBall_subset_ball (by change r / 2 < r; linarith)).trans hr_sub
  let Uball : Set M := φ.symm '' ball (φ x₀) (R / 2)
  have hUball_open : IsOpen Uball :=
    φ.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))).trans hclosed_sub)
  have hUball_ne : Uball.Nonempty :=
    ⟨x₀, φ x₀, mem_ball_self (half_pos hR_pos), φ.left_inv hx₀_src⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_image_finite_subset_open hrank hUball_open hUball_ne
    hZfin.toFinset
  let Φsymm1 : M ≃ₘ^(1 : ℕ∞ω)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M :=
    { toFun := Φ.symm
      invFun := Φ
      left_inv := Φ.apply_symm_apply
      right_inv := Φ.symm_apply_apply
      contMDiff_toFun := Φ.symm.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
      contMDiff_invFun := Φ.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)) }
  have hΦsymm_ld : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm := Φsymm1.isLocalDiffeomorph
  let w : (x : M) → TangentSpace 𝓘(ℝ, ℂ) x := pullbackVectorField hΦsymm_ld X
  have hw_cont : Continuous fun x ↦ TotalSpace.mk' ℂ x (w x) :=
    continuous_pullbackVectorField hΦsymm_ld hXcont
  let Zw : Finset M := hZfin.toFinset.image Φ
  have hZw : ∀ x : M, x ∈ Zw ↔ w x = 0 := fun x ↦ by
    simp only [Zw, Finset.mem_image, Finite.mem_toFinset, mem_ofPred_eq, w,
      pullbackVectorField_eq_zero_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, Diffeomorph.symm_apply_apply]; exact hy,
      fun hx ↦ ⟨Φ.symm x, hx, Diffeomorph.apply_symm_apply Φ x⟩⟩
  have hZw_sub : ∀ x ∈ Zw, x ∈ Uball := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact hΦ y hy
  have hZw_fin : {x : M | w x = 0}.Finite := by
    have : {x : M | w x = 0} = (Zw : Set M) := by ext x; simp [hZw]
    rw [this]; exact Zw.finite_toSet
  have hsum0 : ∑ x ∈ Zw, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
      hw_cont x = 0 := by
    have hto : hZw_fin.toFinset = Zw := by ext x; simp [hZw]
    rw [← hto, sum_vectorFieldIndex_eq_eulerChar Complex.finrank_real_complex hw_cont hZw_fin]
    exact hχ
  exact exists_continuous_vectorField_ne_zero_of_zeros_in_chart φ
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) x₀) hR_pos hclosed_sub hw_cont hZw
    hZw_sub hsum0

/-- Auxiliary type synonym used to transport a smooth `2`-manifold from an arbitrary
`2`-dimensional real normed model `E` to `ℂ` without colliding with the original `ChartedSpace`. -/
private def SurfaceTransported (M : Type) : Type := M

private instance {M : Type} [TopologicalSpace M] : TopologicalSpace (SurfaceTransported M) :=
  inferInstanceAs (TopologicalSpace M)

private instance {M : Type} [TopologicalSpace M] [T2Space M] : T2Space (SurfaceTransported M) :=
  inferInstanceAs (T2Space M)

private instance {M : Type} [TopologicalSpace M] [CompactSpace M] :
    CompactSpace (SurfaceTransported M) :=
  inferInstanceAs (CompactSpace M)

private instance {M : Type} [TopologicalSpace M] [ConnectedSpace M] :
    ConnectedSpace (SurfaceTransported M) :=
  inferInstanceAs (ConnectedSpace M)

/-- **Hopf's converse for closed connected smooth surfaces.** Every compact connected smooth
boundaryless `2`-manifold `M` (orientable or non-orientable) with `TauCeti.eulerChar M = 0`
admits a continuous nowhere-vanishing tangent vector field. -/
theorem exists_continuous_vectorField_ne_zero_of_eulerChar_eq_zero {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (hχ : have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
      eulerChar M = 0) :
    ∃ v : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      (Continuous fun x ↦ TotalSpace.mk' E x (v x)) ∧ ∀ x : M, v x ≠ 0 := by
  dsimp only at hχ
  let e : E ≃L[ℝ] ℂ :=
    (LinearEquiv.ofFinrankEq E ℂ
      (hE.trans Complex.finrank_real_complex.symm)).toContinuousLinearEquiv
  let Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℂ)⟯ ℂ := e.toDiffeomorph
  let _ : ChartedSpace ℂ E := Φ.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let _ : ChartedSpace ℂ (SurfaceTransported M) := ChartedSpace.comp ℂ E M
  have _ : IsManifold 𝓘(ℝ, ℂ) ∞ (SurfaceTransported M) := Φ.isManifold_chartedSpaceComp M
  let fDiffeo : M ≃ₘ^(1 : ℕ∞ω)⟮𝓘(ℝ, E), 𝓘(ℝ, ℂ)⟯ SurfaceTransported M :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := fun x ↦ by
        let xC : SurfaceTransported M := x
        rw [contMDiffAt_iff, ModelWithCorners.range_eq_univ]
        refine ⟨continuousAt_id, ?_⟩
        have hev : (extChartAt 𝓘(ℝ, ℂ) xC ∘ (id : M → SurfaceTransported M) ∘
            (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] Φ := by
          filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds
              (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)] with y hy
          change Φ (chartAt E x ((chartAt E x).symm y)) = Φ y
          rw [(chartAt E x).right_inv (by simpa [extChartAt] using hy)]
        have hΦ : ContDiffAt ℝ 1 Φ (extChartAt 𝓘(ℝ, E) x x) :=
          (Φ.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffAt.contDiffAt
        exact (hΦ.contDiffWithinAt (s := univ)).congr_of_eventuallyEq (nhdsWithin_le_nhds hev)
          (by
            change Φ (chartAt E x ((chartAt E x).symm (chartAt E x x))) = Φ (chartAt E x x)
            rw [(chartAt E x).right_inv (mem_chart_target E x)])
      contMDiff_invFun := fun x ↦ by
        let xM : M := x
        rw [contMDiffAt_iff, ModelWithCorners.range_eq_univ]
        refine ⟨continuousAt_id, ?_⟩
        have hev : (extChartAt 𝓘(ℝ, E) xM ∘ (id : SurfaceTransported M → M) ∘
            (extChartAt 𝓘(ℝ, ℂ) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)] Φ.symm := by
          filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) x).mem_nhds
              (mem_extChartAt_target (I := 𝓘(ℝ, ℂ)) x)] with y hy
          change chartAt E xM ((chartAt E xM).symm (Φ.symm y)) = Φ.symm y
          have hy' : Φ.symm y ∈ (chartAt E xM).target := by
            simp only [extChartAt, OpenPartialHomeomorph.extend_target,
              modelWithCornersSelf_coe_symm, preimage_id, ModelWithCorners.range_eq_univ,
              inter_univ] at hy
            change y ∈ ((chartAt E xM).trans Φ.toHomeomorph.toOpenPartialHomeomorph).target at hy
            rw [OpenPartialHomeomorph.trans_target] at hy
            exact hy.2
          exact (chartAt E xM).right_inv hy'
        have hΦ : ContDiffAt ℝ 1 Φ.symm (extChartAt 𝓘(ℝ, ℂ) x x) :=
          (Φ.symm.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffAt.contDiffAt
        exact (hΦ.contDiffWithinAt (s := univ)).congr_of_eventuallyEq (nhdsWithin_le_nhds hev)
          (by
            change chartAt E xM ((chartAt E xM).symm (Φ.symm (Φ (chartAt E xM xM)))) =
              Φ.symm (Φ (chartAt E xM xM))
            rw [Diffeomorph.symm_apply_apply, (chartAt E xM).right_inv (mem_chart_target E xM)]) }
  have hχ' :
      (have : FiniteCWType (SurfaceTransported M) :=
        FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) (SurfaceTransported M)
      eulerChar (SurfaceTransported M) = 0) := by
    dsimp only
    exact hχ
  obtain ⟨vC, hvC_cont, hvC_ne⟩ :=
    exists_continuous_vectorField_ne_zero_of_eulerChar_eq_zero_complex (M := SurfaceTransported M)
      hχ'
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 1 fDiffeo := fDiffeo.isLocalDiffeomorph
  refine ⟨pullbackVectorField hf vC, continuous_pullbackVectorField hf hvC_cont, fun x ↦ ?_⟩
  rw [ne_eq, pullbackVectorField_eq_zero_iff]
  exact hvC_ne x

/-- **Characterization of nowhere-vanishing vector fields on closed connected smooth surfaces.**
A compact connected smooth boundaryless `2`-manifold `M` (orientable or non-orientable) admits a
continuous nowhere-vanishing tangent vector field if and only if `TauCeti.eulerChar M = 0`. -/
theorem exists_continuous_vectorField_ne_zero_iff_eulerChar_eq_zero {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [ConnectedSpace M] :
    (∃ v : (x : M) → TangentSpace 𝓘(ℝ, E) x,
        (Continuous fun x ↦ TotalSpace.mk' E x (v x)) ∧ ∀ x : M, v x ≠ 0) ↔
      have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
      eulerChar M = 0 :=
  ⟨fun ⟨_, hv, hne⟩ ↦ eulerChar_eq_zero_of_forall_ne_zero (n := 1) hE hv hne,
    exists_continuous_vectorField_ne_zero_of_eulerChar_eq_zero hE⟩

/-- **Componentwise characterization for arbitrary closed smooth surfaces.** A compact (possibly
disconnected) smooth boundaryless `2`-manifold `M` admits a continuous nowhere-vanishing tangent
vector field if and only if every connected component of `M` has Euler characteristic `0`. -/
theorem exists_continuous_vectorField_ne_zero_iff_forall_connectedComponent {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] :
    (∃ v : (x : M) → TangentSpace 𝓘(ℝ, E) x,
        (Continuous fun x ↦ TotalSpace.mk' E x (v x)) ∧ ∀ x : M, v x ≠ 0) ↔
      ∀ x : M,
        have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
        let U : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
        have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
        have : FiniteCWType (connectedComponent x) :=
          FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) U
        eulerChar (connectedComponent x) = 0 := by
  classical
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  constructor
  · rintro ⟨v, hv, hne⟩ x
    dsimp only
    let U : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    have hld := isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) (U := U) (n := 1)
    exact eulerChar_eq_zero_of_forall_ne_zero (E := E) (n := 1) (M := U) hE
      (continuous_pullbackVectorField hld hv) fun y ↦ by
        rw [ne_eq, pullbackVectorField_eq_zero_iff]
        exact hne y.1
  · intro hχ
    let rep : ConnectedComponents M → M := fun c ↦ (ConnectedComponents.surjective_coe c).choose
    have hrep : ∀ c, ConnectedComponents.mk (rep c) = c :=
      fun c ↦ (ConnectedComponents.surjective_coe c).choose_spec
    have hmem_rep : ∀ x : M, x ∈ connectedComponent (rep (ConnectedComponents.mk x)) := fun x ↦
      ConnectedComponents.coe_eq_coe'.1 (hrep (ConnectedComponents.mk x)).symm
    let Ucomp : ConnectedComponents M → Opens M :=
      fun c ↦ ⟨connectedComponent (rep c), isOpen_connectedComponent⟩
    have hex : ∀ c : ConnectedComponents M,
        ∃ vc : (y : Ucomp c) → TangentSpace 𝓘(ℝ, E) y,
          (Continuous fun y ↦ TotalSpace.mk' E y (vc y)) ∧ ∀ y, vc y ≠ 0 := by
      intro c
      have : CompactSpace (Ucomp c) :=
        isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
      have : ConnectedSpace (Ucomp c) :=
        isConnected_iff_connectedSpace.1 isConnected_connectedComponent
      exact exists_continuous_vectorField_ne_zero_of_eulerChar_eq_zero hE (hχ (rep c))
    choose vc hvc_cont hvc_ne using hex
    let v : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ucomp (ConnectedComponents.mk x) → M)
        ⟨x, hmem_rep x⟩ (vc (ConnectedComponents.mk x) ⟨x, hmem_rep x⟩)
    have hv_cont : Continuous fun x ↦ TotalSpace.mk' E x (v x) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      let c := ConnectedComponents.mk x₀
      let incl : Ucomp c → M := Subtype.val
      have hld := isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) (U := Ucomp c) (n := 1)
      have hUopen : IsOpen (Ucomp c : Set M) := (Ucomp c).isOpen
      have hx₀U : x₀ ∈ (Ucomp c : Set M) := hmem_rep x₀
      have hcont_on : ContinuousOn (fun x : M ↦
          if h : x ∈ (Ucomp c : Set M) then
            tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) incl (TotalSpace.mk' E ⟨x, h⟩ (vc c ⟨x, h⟩))
          else TotalSpace.mk' E x (v x)) (Ucomp c : Set M) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have htm : Continuous fun y : Ucomp c ↦
            tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) incl (TotalSpace.mk' E y (vc c y)) :=
          (hld.contMDiff.continuous_tangentMap le_rfl).comp (hvc_cont c)
        refine htm.congr fun y ↦ ?_
        have hy : y.1 ∈ (Ucomp c : Set M) := y.2
        dsimp only [Set.domRestrict_apply]
        rw [dite_eq_left hy]
      refine (hcont_on.continuousAt (hUopen.mem_nhds hx₀U)).congr ?_
      filter_upwards [hUopen.mem_nhds hx₀U] with x hx
      have hcx : ConnectedComponents.mk x = c :=
        (ConnectedComponents.coe_eq_coe'.2 hx).trans (hrep c)
      simp only [dite_eq_left hx]
      have hsubst : ∀ c' (hc' : c' = c) (hx' : x ∈ (Ucomp c' : Set M)),
          tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ucomp c → M)
              (TotalSpace.mk' E ⟨x, hx⟩ (vc c ⟨x, hx⟩)) =
            TotalSpace.mk' E x
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ucomp c' → M) ⟨x, hx'⟩ (vc c' ⟨x, hx'⟩)) := by
        rintro _ rfl _; rfl
      exact hsubst (ConnectedComponents.mk x) hcx (hmem_rep x)
    refine ⟨v, hv_cont, fun x ↦ ?_⟩
    have hld := isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E))
      (U := Ucomp (ConnectedComponents.mk x)) (n := 1)
    intro h0
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ucomp (ConnectedComponents.mk x) → M)
      ⟨x, hmem_rep x⟩ (vc (ConnectedComponents.mk x) ⟨x, hmem_rep x⟩) = 0 at h0
    rw [← hld.mfderivToContinuousLinearEquiv_coe one_ne_zero ⟨x, hmem_rep x⟩] at h0
    exact hvc_ne (ConnectedComponents.mk x) ⟨x, hmem_rep x⟩
      ((hld.mfderivToContinuousLinearEquiv one_ne_zero ⟨x, hmem_rep x⟩).injective
        (h0.trans (map_zero _).symm))

end ClosedSurfaces

end PaperLib.PoincareHopf
