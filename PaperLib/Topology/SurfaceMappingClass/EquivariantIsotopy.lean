module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.Topology.Homotopy.AmbientIsotopyConj
public import TauCeti.Topology.Homotopy.Isotopy.Basic

/-!
# Equivariant Ambient Isotopy Engine on the Hyperbolic Plane

This file develops the equivariant ambient isotopy toolkit on `ℍ` needed for Baer's isotopy
theorem and the injectivity of `toOutFundamentalGroup` on closed hyperbolic surfaces:

1. **Group structure of `Γ`-equivariant ambient isotopies**:
   - `IsEquivariantAmbientIsotopy`, `IsEquivariantlyIsotopicToId`, closed under `refl`, `symm`,
     `trans`, `mul`, and conjugation by `Γ`-equivariant self-homeomorphisms of `ℍ`.
2. **Locally-finite pairwise-disjoint closed-cover pasting**:
   - `locallyFiniteClosedAmbientIsotopy` pastes any family of ambient isotopies supported
     inside pairwise disjoint closed sets forming a locally finite family on any topological space.
3. **Equivariant extensions from compact domains and stabilized strips**:
   - `disjointTranslatesEquivariantIsotopy`: extends an isotopy supported on a compact
     set `K ⊆ ℍ` with pairwise disjoint `Γ`-translates to a `Γ`-equivariant ambient isotopy.
   - `stabilizedStripEquivariantIsotopy`: extends a `⟨g⟩`-equivariant isotopy supported
     on a closed `⟨g⟩`-invariant strip `B = ⋃ k : ℤ, (g ^ k) • K₀` (`K₀` compact) with disjoint
     coset translates to a `Γ`-equivariant ambient isotopy.
4. **Geodesic collar reparametrization isotopy**:
   - `stripConvexBlendIsotopy`, `geodesicCollarReparamIsotopy`: explicit ambient isotopy from `id`
     to the Fermi-collar convex-blend reparametrization, fixing the exterior of the `w`-collar
     pointwise and commuting with `g * dilation τ * g⁻¹` at every time `s : I`.
-/

public section

noncomputable section

open Metric Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Group Structure of Equivariant Ambient Isotopies on `ℍ` -/

section GroupStructure

/-- An ambient isotopy `Φ : TauCeti.AmbientIsotopy ℍ` is `Γ`-equivariant if every time slice
commutes with the action of `Γ ≤ PSL(2, ℝ)`. -/
def IsEquivariantAmbientIsotopy (Γ : Subgroup PSL(2, ℝ))
    (Φ : TauCeti.AmbientIsotopy ℍ) : Prop :=
  ∀ (t : I) (γ : Γ) (z : ℍ), Φ.toContinuousMap (t, γ • z) = γ • Φ.toContinuousMap (t, z)

/-- Unfolding lemma for `IsEquivariantAmbientIsotopy`. -/
theorem isEquivariantAmbientIsotopy_def (Γ : Subgroup PSL(2, ℝ))
    (Φ : TauCeti.AmbientIsotopy ℍ) :
    IsEquivariantAmbientIsotopy Γ Φ ↔
      ∀ (t : I) (γ : Γ) (z : ℍ), Φ.toContinuousMap (t, γ • z) = γ • Φ.toContinuousMap (t, z) :=
  Iff.rfl

/-- A self-homeomorphism `f : ℍ ≃ₜ ℍ` is `Γ`-equivariantly isotopic to the identity if it is the
time-`1` map of a `Γ`-equivariant ambient isotopy of `ℍ`. -/
def IsEquivariantlyIsotopicToId (Γ : Subgroup PSL(2, ℝ)) (f : ℍ ≃ₜ ℍ) : Prop :=
  ∃ Φ : TauCeti.AmbientIsotopy ℍ, IsEquivariantAmbientIsotopy Γ Φ ∧ Φ.finalHomeomorph = f

/-- Unfolding lemma for `IsEquivariantlyIsotopicToId`. -/
theorem isEquivariantlyIsotopicToId_def (Γ : Subgroup PSL(2, ℝ)) (f : ℍ ≃ₜ ℍ) :
    IsEquivariantlyIsotopicToId Γ f ↔
      ∃ Φ : TauCeti.AmbientIsotopy ℍ, IsEquivariantAmbientIsotopy Γ Φ ∧ Φ.finalHomeomorph = f :=
  Iff.rfl

/-- The constant ambient isotopy is `Γ`-equivariant. -/
theorem isEquivariantAmbientIsotopy_refl (Γ : Subgroup PSL(2, ℝ)) :
    IsEquivariantAmbientIsotopy Γ (TauCeti.AmbientIsotopy.refl ℍ) :=
  fun _ _ _ ↦ by simp

/-- Composition of `Γ`-equivariant ambient isotopies is `Γ`-equivariant. -/
theorem IsEquivariantAmbientIsotopy.trans {Γ : Subgroup PSL(2, ℝ)}
    {Φ Ψ : TauCeti.AmbientIsotopy ℍ}
    (hΦ : IsEquivariantAmbientIsotopy Γ Φ) (hΨ : IsEquivariantAmbientIsotopy Γ Ψ) :
    IsEquivariantAmbientIsotopy Γ (Φ.trans Ψ) := fun t γ z ↦ by
  rw [TauCeti.AmbientIsotopy.trans_apply, hΦ, hΨ, TauCeti.AmbientIsotopy.trans_apply]

/-- The inverse of a `Γ`-equivariant ambient isotopy is `Γ`-equivariant. -/
theorem IsEquivariantAmbientIsotopy.symm {Γ : Subgroup PSL(2, ℝ)}
    {Φ : TauCeti.AmbientIsotopy ℍ} (hΦ : IsEquivariantAmbientIsotopy Γ Φ) :
    IsEquivariantAmbientIsotopy Γ Φ.symm := fun t γ z ↦ by
  have h : Φ.toContinuousMap (t, γ • Φ.symm.toContinuousMap (t, z)) = γ • z := by
    rw [hΦ, Φ.apply_symm_apply_slice]
  have := congrArg (fun w ↦ Φ.symm.toContinuousMap (t, w)) h
  simpa only [Φ.symm_apply_apply_slice] using this.symm

/-- Conjugating a `Γ`-equivariant ambient isotopy by a `Γ`-equivariant homeomorphism `h : ℍ ≃ₜ ℍ`
preserves `Γ`-equivariance. -/
theorem IsEquivariantAmbientIsotopy.conj {Γ : Subgroup PSL(2, ℝ)}
    {Φ : TauCeti.AmbientIsotopy ℍ} (hΦ : IsEquivariantAmbientIsotopy Γ Φ)
    {h : ℍ ≃ₜ ℍ} (hh : ∀ (γ : Γ) (z : ℍ), h (γ • z) = γ • h z) :
    IsEquivariantAmbientIsotopy Γ (Φ.conj h) := fun t γ z ↦ by
  have hh_symm : h.symm (γ • z) = γ • h.symm z :=
    h.injective (by rw [h.apply_symm_apply, hh, h.apply_symm_apply])
  rw [TauCeti.AmbientIsotopy.conj_apply, hh_symm, hΦ, hh, TauCeti.AmbientIsotopy.conj_apply]

/-- The identity homeomorphism is `Γ`-equivariantly isotopic to the identity. -/
theorem IsEquivariantlyIsotopicToId.refl (Γ : Subgroup PSL(2, ℝ)) :
    IsEquivariantlyIsotopicToId Γ (Homeomorph.refl ℍ) :=
  ⟨TauCeti.AmbientIsotopy.refl ℍ, isEquivariantAmbientIsotopy_refl Γ,
    TauCeti.AmbientIsotopy.finalHomeomorph_refl⟩

/-- `IsEquivariantlyIsotopicToId` is closed under inverse homeomorphisms. -/
theorem IsEquivariantlyIsotopicToId.symm {Γ : Subgroup PSL(2, ℝ)} {f : ℍ ≃ₜ ℍ}
    (hf : IsEquivariantlyIsotopicToId Γ f) : IsEquivariantlyIsotopicToId Γ f.symm := by
  obtain ⟨Φ, hΦ, rfl⟩ := hf
  exact ⟨Φ.symm, hΦ.symm, TauCeti.AmbientIsotopy.finalHomeomorph_symm Φ⟩

/-- `IsEquivariantlyIsotopicToId` is closed under `Homeomorph.trans`. -/
theorem IsEquivariantlyIsotopicToId.trans {Γ : Subgroup PSL(2, ℝ)} {f g : ℍ ≃ₜ ℍ}
    (hf : IsEquivariantlyIsotopicToId Γ f) (hg : IsEquivariantlyIsotopicToId Γ g) :
    IsEquivariantlyIsotopicToId Γ (f.trans g) := by
  obtain ⟨Φ, hΦ, rfl⟩ := hf
  obtain ⟨Ψ, hΨ, rfl⟩ := hg
  exact ⟨Φ.trans Ψ, hΦ.trans hΨ, TauCeti.AmbientIsotopy.finalHomeomorph_trans Φ Ψ⟩

/-- `IsEquivariantlyIsotopicToId` is closed under group multiplication `f * g`. -/
theorem IsEquivariantlyIsotopicToId.mul {Γ : Subgroup PSL(2, ℝ)} {f g : ℍ ≃ₜ ℍ}
    (hf : IsEquivariantlyIsotopicToId Γ f) (hg : IsEquivariantlyIsotopicToId Γ g) :
    IsEquivariantlyIsotopicToId Γ (f * g) :=
  hg.trans hf

/-- `IsEquivariantlyIsotopicToId` is closed under conjugation by any `Γ`-equivariant homeomorphism.
-/
theorem IsEquivariantlyIsotopicToId.conj {Γ : Subgroup PSL(2, ℝ)} {f h : ℍ ≃ₜ ℍ}
    (hf : IsEquivariantlyIsotopicToId Γ f) (hh : ∀ (γ : Γ) (z : ℍ), h (γ • z) = γ • h z) :
    IsEquivariantlyIsotopicToId Γ ((h.symm.trans f).trans h) := by
  obtain ⟨Φ, hΦ, rfl⟩ := hf
  refine ⟨Φ.conj h, hΦ.conj hh, ?_⟩
  ext z
  simp [TauCeti.AmbientIsotopy.finalHomeomorph_conj]

/-- If `f.trans g.symm` and `g` are both `Γ`-equivariantly isotopic to the identity, then so is `f`.
-/
theorem IsEquivariantlyIsotopicToId.of_trans_symm {Γ : Subgroup PSL(2, ℝ)} {f g : ℍ ≃ₜ ℍ}
    (hfg : IsEquivariantlyIsotopicToId Γ (f.trans g.symm))
    (hg : IsEquivariantlyIsotopicToId Γ g) : IsEquivariantlyIsotopicToId Γ f := by
  have h := hfg.trans hg
  rwa [show (f.trans g.symm).trans g = f by ext z; simp] at h

end GroupStructure

/-! ### 2. Locally-Finite Pairwise-Disjoint Closed-Cover Pasting of Ambient Isotopies -/

section LocallyFinitePasting

private lemma symm_fix_of_fix {X : Type*} [TopologicalSpace X] {S : Set X}
    (Φ : TauCeti.AmbientIsotopy X) (hfix : ∀ (t : I) (x : X), x ∉ S → Φ.toContinuousMap (t, x) = x)
    (t : I) {x : X} (hx : x ∉ S) : Φ.symm.toContinuousMap (t, x) = x := by
  have := congrArg (fun y ↦ Φ.symm.toContinuousMap (t, y)) (hfix t x hx)
  simpa only [Φ.symm_apply_apply_slice] using this.symm

private lemma mem_iff_of_fix {X : Type*} [TopologicalSpace X] {S : Set X}
    (Φ : TauCeti.AmbientIsotopy X) (hfix : ∀ (t : I) (x : X), x ∉ S → Φ.toContinuousMap (t, x) = x)
    (t : I) (x : X) : Φ.toContinuousMap (t, x) ∈ S ↔ x ∈ S := by
  constructor
  · intro h; by_contra hx; rw [hfix t x hx] at h; exact hx h
  · intro hx; by_contra h
    have h1 := symm_fix_of_fix Φ hfix t h
    rw [Φ.symm_apply_apply_slice] at h1
    exact h (h1 ▸ hx)

private def pasteFun {X ι : Type*} [TopologicalSpace X] (F : ι → Set X)
    (Φ : ι → TauCeti.AmbientIsotopy X) (p : I × X) : X := by
  classical
  exact if h : ∃ i : ι, p.2 ∈ F i then (Φ h.choose).toContinuousMap p else p.2

private lemma pasteFun_of_mem {X ι : Type*} [TopologicalSpace X] {F : ι → Set X}
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) (Φ : ι → TauCeti.AmbientIsotopy X)
    (t : I) {i : ι} {x : X} (hx : x ∈ F i) :
    pasteFun F Φ (t, x) = (Φ i).toContinuousMap (t, x) := by
  classical
  have hex : ∃ j : ι, x ∈ F j := ⟨i, hx⟩
  rw [pasteFun, dite_eq_left hex]
  have heq : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hx
  rw [heq]

private lemma pasteFun_of_not_mem {X ι : Type*} [TopologicalSpace X] {F : ι → Set X}
    (Φ : ι → TauCeti.AmbientIsotopy X) (t : I) {x : X} (hx : x ∉ ⋃ i, F i) :
    pasteFun F Φ (t, x) = x := by
  classical
  have hne : ¬ ∃ i : ι, x ∈ F i := fun h ↦ hx (Set.mem_iUnion.mpr h)
  rw [pasteFun, dite_eq_right hne]

private lemma continuous_pasteFun {X ι : Type*} [TopologicalSpace X] {F : ι → Set X}
    (hloc : LocallyFinite F) (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) (Φ : ι → TauCeti.AmbientIsotopy X)
    (hfix : ∀ (i : ι) (t : I) (x : X), x ∉ F i → (Φ i).toContinuousMap (t, x) = x) :
    Continuous (pasteFun F Φ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  by_cases hx₀ : ∃ i₀ : ι, x₀ ∈ F i₀
  · obtain ⟨i₀, hi₀⟩ := hx₀
    obtain ⟨V, hV_nhds, hV_fin⟩ := hloc x₀
    let S : Set ι := {i | (F i ∩ V).Nonempty}
    let W : Set X := V ∩ ⋂ (i ∈ S) (_ : i ≠ i₀), (F i)ᶜ
    have hW_nhds : W ∈ 𝓝 x₀ := by
      refine Filter.inter_mem hV_nhds ?_
      refine (Filter.biInter_mem hV_fin).mpr fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        rw [show (⋂ (_ : i ≠ i), (F i)ᶜ) = Set.univ by ext; simp]
        exact Filter.univ_mem
      · rw [show (⋂ (_ : i ≠ i₀), (F i)ᶜ) = (F i)ᶜ by ext; simp [hi]]
        exact (hclosed i).isOpen_compl.mem_nhds fun hx ↦ Set.disjoint_left.mp (hdisj hi) hx hi₀
    have hEq : pasteFun F Φ =ᶠ[𝓝 (t₀, x₀)] (Φ i₀).toContinuousMap := by
      rw [nhds_prod_eq]
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem hW_nhds] with ⟨t, x⟩ ⟨_, hxV, hxRest⟩
      by_cases hxi₀ : x ∈ F i₀
      · exact pasteFun_of_mem hdisj Φ t hxi₀
      · have hnot_any : x ∉ ⋃ i, F i := by
          rw [Set.mem_iUnion]; rintro ⟨i, hxi⟩
          by_cases hi : i = i₀
          · subst hi; exact hxi₀ hxi
          · have hiS : i ∈ S := ⟨x, hxi, hxV⟩
            have := Set.mem_iInter₂.mp hxRest i hiS
            have := Set.mem_iInter.mp this hi
            exact this hxi
        rw [pasteFun_of_not_mem Φ t hnot_any, hfix i₀ t x hxi₀]
    exact ((Φ i₀).continuous.continuousAt).congr hEq.symm
  · have hopen : IsOpen (⋃ i, F i)ᶜ := (hloc.isClosed_iUnion hclosed).isOpen_compl
    have hx₀' : x₀ ∈ (⋃ i, F i)ᶜ := fun h ↦ hx₀ (Set.mem_iUnion.mp h)
    have hEq : pasteFun F Φ =ᶠ[𝓝 (t₀, x₀)] Prod.snd := by
      rw [nhds_prod_eq]
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem (hopen.mem_nhds hx₀')]
        with ⟨t, x⟩ ⟨_, hx⟩
      exact pasteFun_of_not_mem Φ t hx
    exact continuous_snd.continuousAt.congr hEq.symm

/-- **Locally-finite closed-cover pasting of ambient isotopies**: given a locally finite family of
pairwise disjoint closed sets `F i ⊆ X` and ambient isotopies `Φ i` fixing `(F i)ᶜ` pointwise,
there is a global ambient isotopy of `X` agreeing with `Φ i` on each `F i` and equal to the
identity outside `⋃ i, F i`. -/
def locallyFiniteClosedAmbientIsotopy {X ι : Type*} [TopologicalSpace X] {F : ι → Set X}
    (hloc : LocallyFinite F) (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) (Φ : ι → TauCeti.AmbientIsotopy X)
    (hfix : ∀ (i : ι) (t : I) (x : X), x ∉ F i → (Φ i).toContinuousMap (t, x) = x) :
    TauCeti.AmbientIsotopy X := by
  have hfix_symm : ∀ (i : ι) (t : I) (x : X), x ∉ F i → (Φ i).symm.toContinuousMap (t, x) = x :=
    fun i t _ hx ↦ symm_fix_of_fix (Φ i) (hfix i) t hx
  have hcont_fwd := continuous_pasteFun hloc hclosed hdisj Φ hfix
  have hcont_inv := continuous_pasteFun hloc hclosed hdisj (fun i ↦ (Φ i).symm) hfix_symm
  let totalH : (I × X) ≃ₜ (I × X) :=
    { toFun := fun p ↦ (p.1, pasteFun F Φ p)
      invFun := fun p ↦ (p.1, pasteFun F (fun i ↦ (Φ i).symm) p)
      left_inv := fun ⟨t, x⟩ ↦ by
        refine Prod.ext rfl ?_
        dsimp only
        by_cases hx : ∃ i, x ∈ F i
        · obtain ⟨i, hi⟩ := hx
          have him : (Φ i).toContinuousMap (t, x) ∈ F i :=
            (mem_iff_of_fix (Φ i) (hfix i) t x).mpr hi
          rw [pasteFun_of_mem hdisj Φ t hi, pasteFun_of_mem hdisj _ t him,
            (Φ i).symm_apply_apply_slice]
        · have hx' : x ∉ ⋃ i, F i := fun h ↦ hx (Set.mem_iUnion.mp h)
          rw [pasteFun_of_not_mem Φ t hx', pasteFun_of_not_mem _ t hx']
      right_inv := fun ⟨t, x⟩ ↦ by
        refine Prod.ext rfl ?_
        dsimp only
        by_cases hx : ∃ i, x ∈ F i
        · obtain ⟨i, hi⟩ := hx
          have him : (Φ i).symm.toContinuousMap (t, x) ∈ F i :=
            (mem_iff_of_fix (Φ i).symm (hfix_symm i) t x).mpr hi
          rw [pasteFun_of_mem hdisj _ t hi, pasteFun_of_mem hdisj Φ t him,
            (Φ i).apply_symm_apply_slice]
        · have hx' : x ∉ ⋃ i, F i := fun h ↦ hx (Set.mem_iUnion.mp h)
          rw [pasteFun_of_not_mem _ t hx', pasteFun_of_not_mem Φ t hx']
      continuous_toFun := continuous_fst.prodMk hcont_fwd
      continuous_invFun := continuous_fst.prodMk hcont_inv }
  exact
    { toContinuousMap := ⟨pasteFun F Φ, hcont_fwd⟩
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun x ↦ by
        by_cases hx : ∃ i, x ∈ F i
        · obtain ⟨i, hi⟩ := hx
          rw [pasteFun_of_mem hdisj Φ 0 hi, (Φ i).map_zero_left]
        · exact pasteFun_of_not_mem Φ 0 fun h ↦ hx (Set.mem_iUnion.mp h) }

/-- On each `F i`, `locallyFiniteClosedAmbientIsotopy` agrees with `Φ i`. -/
theorem locallyFiniteClosedAmbientIsotopy_apply_of_mem {X ι : Type*} [TopologicalSpace X]
    {F : ι → Set X} (hloc : LocallyFinite F) (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) (Φ : ι → TauCeti.AmbientIsotopy X)
    (hfix : ∀ (i : ι) (t : I) (x : X), x ∉ F i → (Φ i).toContinuousMap (t, x) = x)
    (t : I) {i : ι} {x : X} (hx : x ∈ F i) :
    (locallyFiniteClosedAmbientIsotopy hloc hclosed hdisj Φ hfix).toContinuousMap (t, x) =
      (Φ i).toContinuousMap (t, x) := by
  rw [locallyFiniteClosedAmbientIsotopy]
  exact pasteFun_of_mem hdisj Φ t hx

/-- Outside `⋃ i, F i`, `locallyFiniteClosedAmbientIsotopy` is the identity. -/
theorem locallyFiniteClosedAmbientIsotopy_apply_of_not_mem {X ι : Type*} [TopologicalSpace X]
    {F : ι → Set X} (hloc : LocallyFinite F) (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) (Φ : ι → TauCeti.AmbientIsotopy X)
    (hfix : ∀ (i : ι) (t : I) (x : X), x ∉ F i → (Φ i).toContinuousMap (t, x) = x)
    (t : I) {x : X} (hx : x ∉ ⋃ i, F i) :
    (locallyFiniteClosedAmbientIsotopy hloc hclosed hdisj Φ hfix).toContinuousMap (t, x) =
      x := by
  rw [locallyFiniteClosedAmbientIsotopy]
  exact pasteFun_of_not_mem Φ t hx

end LocallyFinitePasting

/-! ### 3. Equivariant Extensions from Compact Domains and Stabilized Strips -/

section EquivariantExtensions

private lemma locallyCompactSpace_upperHalfPlane : LocallyCompactSpace ℍ :=
  UpperHalfPlane.isOpenEmbedding_coe.locallyCompactSpace

private lemma locallyFinite_smul_compact (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    {K : Set ℍ} (hK : IsCompact K) : LocallyFinite (fun γ : Γ ↦ γ • K) := by
  have := locallyCompactSpace_upperHalfPlane
  intro z
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds z
  refine ⟨V, hV_nhds, ?_⟩
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hV_comp
  refine hfin.subset fun γ hγ ↦ ?_
  simpa only [Set.mem_ofPred_eq, Set.not_disjoint_iff_nonempty_inter, Set.image_smul] using hγ

private lemma pairwise_smul_compact (Γ : Subgroup PSL(2, ℝ)) {K : Set ℍ}
    (hdisj : ∀ γ : Γ, γ ≠ 1 → Disjoint (γ • K) K) :
    Pairwise fun γ₁ γ₂ : Γ ↦ Disjoint (γ₁ • K) (γ₂ • K) := fun γ₁ γ₂ hne ↦ by
  dsimp only
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨w₁, hw₁, rfl⟩ := h1
  obtain ⟨w₂, hw₂, h12⟩ := h2
  have hne' : γ₂⁻¹ * γ₁ ≠ 1 := fun h ↦ hne (eq_of_inv_mul_eq_one h).symm
  exact Set.disjoint_left.mp (hdisj (γ₂⁻¹ * γ₁) hne')
    ⟨w₁, hw₁, by dsimp only at h12 ⊢; rw [mul_smul, ← h12, inv_smul_smul]⟩ hw₂

/-- **Equivariant extension from a compact set with disjoint `Γ`-translates**: given a discrete
subgroup `Γ ≤ PSL(2, ℝ)`, a compact set `K ⊆ ℍ` with `∀ γ ≠ 1, Disjoint (γ • K) K`, and an
ambient isotopy `Φ` fixing `Kᶜ` pointwise, extends `Φ` to a `Γ`-equivariant ambient isotopy
agreeing with `Φ` on `K` and equal to `id` outside `⋃ γ : Γ, γ • K`. -/
def disjointTranslatesEquivariantIsotopy
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] {K : Set ℍ} (hK : IsCompact K)
    (hdisj : ∀ γ : Γ, γ ≠ 1 → Disjoint (γ • K) K) (Φ : TauCeti.AmbientIsotopy ℍ)
    (hfix : ∀ (t : I) (z : ℍ), z ∉ K → Φ.toContinuousMap (t, z) = z) :
    TauCeti.AmbientIsotopy ℍ :=
  locallyFiniteClosedAmbientIsotopy (F := fun γ : Γ ↦ γ • K)
    (locallyFinite_smul_compact Γ hK)
    (fun γ ↦ (hK.image (continuous_const_smul γ)).isClosed)
    (pairwise_smul_compact Γ hdisj)
    (fun γ ↦ Φ.conj (Homeomorph.smul γ))
    (fun γ t z hz ↦ by
      have hz' : γ⁻¹ • z ∉ K := fun h ↦ hz ⟨γ⁻¹ • z, h, smul_inv_smul γ z⟩
      rw [TauCeti.AmbientIsotopy.conj_apply]
      simp only [Homeomorph.smul_apply, Homeomorph.smul_symm_apply]
      rw [hfix t (γ⁻¹ • z) hz', smul_inv_smul])

/-- `disjointTranslatesEquivariantIsotopy` is `Γ`-equivariant. -/
theorem disjointTranslatesEquivariantIsotopy_isEquivariant
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] {K : Set ℍ} (hK : IsCompact K)
    (hdisj : ∀ γ : Γ, γ ≠ 1 → Disjoint (γ • K) K) (Φ : TauCeti.AmbientIsotopy ℍ)
    (hfix : ∀ (t : I) (z : ℍ), z ∉ K → Φ.toContinuousMap (t, z) = z) :
    IsEquivariantAmbientIsotopy Γ
      (disjointTranslatesEquivariantIsotopy Γ hK hdisj Φ hfix) := by
  intro t δ z
  rw [disjointTranslatesEquivariantIsotopy]
  by_cases hz : ∃ γ : Γ, z ∈ γ • K
  · obtain ⟨γ, hγ⟩ := hz
    have hδγ : δ • z ∈ (δ * γ) • K := by
      obtain ⟨w, hw, rfl⟩ := hγ; exact ⟨w, hw, by dsimp only; rw [mul_smul]⟩
    rw [locallyFiniteClosedAmbientIsotopy_apply_of_mem (F := fun γ : Γ ↦ γ • K) _ _ _ _ _ t
        hδγ,
      locallyFiniteClosedAmbientIsotopy_apply_of_mem (F := fun γ : Γ ↦ γ • K) _ _ _ _ _ t hγ,
      TauCeti.AmbientIsotopy.conj_apply, TauCeti.AmbientIsotopy.conj_apply]
    simp only [Homeomorph.smul_apply, Homeomorph.smul_symm_apply]
    rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
  · have hz' : z ∉ ⋃ γ : Γ, γ • K := fun h ↦ hz (Set.mem_iUnion.mp h)
    have hδz' : δ • z ∉ ⋃ γ : Γ, γ • K := by
      rw [Set.mem_iUnion]; rintro ⟨γ, w, hw, h⟩
      exact hz ⟨δ⁻¹ * γ, w, hw, by dsimp only at h ⊢; rw [mul_smul, h, inv_smul_smul]⟩
    rw [locallyFiniteClosedAmbientIsotopy_apply_of_not_mem _ _ _ _ _ t hδz',
      locallyFiniteClosedAmbientIsotopy_apply_of_not_mem _ _ _ _ _ t hz']

/-- On `K`, `disjointTranslatesEquivariantIsotopy` agrees with `Φ`. -/
theorem disjointTranslatesEquivariantIsotopy_apply_mem
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] {K : Set ℍ} (hK : IsCompact K)
    (hdisj : ∀ γ : Γ, γ ≠ 1 → Disjoint (γ • K) K) (Φ : TauCeti.AmbientIsotopy ℍ)
    (hfix : ∀ (t : I) (z : ℍ), z ∉ K → Φ.toContinuousMap (t, z) = z)
    (t : I) {z : ℍ} (hz : z ∈ K) :
    (disjointTranslatesEquivariantIsotopy Γ hK hdisj Φ hfix).toContinuousMap (t, z) =
      Φ.toContinuousMap (t, z) := by
  rw [disjointTranslatesEquivariantIsotopy]
  have h1 : z ∈ (1 : Γ) • K := by simpa using hz
  rw [locallyFiniteClosedAmbientIsotopy_apply_of_mem (F := fun γ : Γ ↦ γ • K) _ _ _ _ _ t h1,
    TauCeti.AmbientIsotopy.conj_apply]
  simp

/-- Outside `⋃ γ : Γ, γ • K`, `disjointTranslatesEquivariantIsotopy` is the identity. -/
theorem disjointTranslatesEquivariantIsotopy_apply_not_mem
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] {K : Set ℍ} (hK : IsCompact K)
    (hdisj : ∀ γ : Γ, γ ≠ 1 → Disjoint (γ • K) K) (Φ : TauCeti.AmbientIsotopy ℍ)
    (hfix : ∀ (t : I) (z : ℍ), z ∉ K → Φ.toContinuousMap (t, z) = z)
    (t : I) {z : ℍ} (hz : z ∉ ⋃ γ : Γ, γ • K) :
    (disjointTranslatesEquivariantIsotopy Γ hK hdisj Φ hfix).toContinuousMap (t, z) =
      z := by
  rw [disjointTranslatesEquivariantIsotopy]
  exact locallyFiniteClosedAmbientIsotopy_apply_of_not_mem _ _ _ _ _ t hz

private lemma zpow_smul_eq_of_cov {Γ : Subgroup PSL(2, ℝ)} (g : Γ) {B K₀ : Set ℍ}
    (hB_cov : B = ⋃ k : ℤ, (g ^ k) • K₀) (k : ℤ) : (g ^ k) • B = B := by
  ext z
  rw [hB_cov]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hw
    obtain ⟨u, hu, rfl⟩ := hm
    exact Set.mem_iUnion.mpr ⟨k + m, u, hu, by dsimp only; rw [zpow_add, mul_smul]⟩
  · intro hz
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hz
    obtain ⟨u, hu, rfl⟩ := hm
    exact ⟨(g ^ (-k + m)) • u, Set.mem_iUnion.mpr ⟨-k + m, u, hu, rfl⟩,
      by dsimp only; rw [← mul_smul, ← zpow_add, add_neg_cancel_left]⟩

private lemma zpow_comm_isotopy {Γ : Subgroup PSL(2, ℝ)} (g : Γ) (Φ : TauCeti.AmbientIsotopy ℍ)
    (hcomm : ∀ (t : I) (z : ℍ), Φ.toContinuousMap (t, g • z) = g • Φ.toContinuousMap (t, z))
    (k : ℤ) (t : I) (z : ℍ) :
    Φ.toContinuousMap (t, (g ^ k) • z) = (g ^ k) • Φ.toContinuousMap (t, z) := by
  have hcomm_inv : ∀ w : ℍ, Φ.toContinuousMap (t, g⁻¹ • w) = g⁻¹ • Φ.toContinuousMap (t, w) :=
    fun w ↦ by
      have h := hcomm t (g⁻¹ • w); rw [smul_inv_smul] at h
      simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) h.symm
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, mul_smul, ih, hcomm, ← mul_smul]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, ih, hcomm_inv, ← mul_smul]

private def cosetStrip (Γ : Subgroup PSL(2, ℝ)) (g : Γ) {B K₀ : Set ℍ}
    (hB_cov : B = ⋃ k : ℤ, (g ^ k) • K₀) : (Γ ⧸ Subgroup.zpowers g) → Set ℍ :=
  Quotient.lift (fun γ : Γ ↦ γ • B) fun γ₁ γ₂ h ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.leftRel_apply).mp h)
    have h1 : γ₂ = γ₁ * g ^ k := by rw [hk, mul_inv_cancel_left]
    change γ₁ • B = γ₂ • B
    rw [h1, mul_smul, zpow_smul_eq_of_cov g hB_cov k]

private lemma ambientIsotopy_ext {X : Type*} [TopologicalSpace X]
    {Φ Ψ : TauCeti.AmbientIsotopy X}
    (h : ∀ p : I × X, Φ.toContinuousMap p = Ψ.toContinuousMap p) : Φ = Ψ := by
  cases Φ with | mk f hf1 hf2 =>
    cases Ψ with | mk g hg1 hg2 =>
      have hfg : f = g := ContinuousMap.ext h
      subst hfg; rfl

private def cosetIsotopy (Γ : Subgroup PSL(2, ℝ)) (g : Γ) (Φ : TauCeti.AmbientIsotopy ℍ)
    (hcomm : ∀ (t : I) (z : ℍ), Φ.toContinuousMap (t, g • z) = g • Φ.toContinuousMap (t, z)) :
    (Γ ⧸ Subgroup.zpowers g) → TauCeti.AmbientIsotopy ℍ :=
  Quotient.lift (fun γ : Γ ↦ Φ.conj (Homeomorph.smul γ)) fun γ₁ γ₂ h ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.leftRel_apply).mp h)
    have h1 : γ₂ = γ₁ * g ^ k := by rw [hk, mul_inv_cancel_left]
    apply ambientIsotopy_ext; rintro ⟨t, z⟩
    rw [TauCeti.AmbientIsotopy.conj_apply, TauCeti.AmbientIsotopy.conj_apply]
    simp only [Homeomorph.smul_apply, Homeomorph.smul_symm_apply]
    rw [h1, mul_inv_rev, mul_smul, mul_smul, ← zpow_neg, zpow_comm_isotopy g Φ hcomm (-k),
      ← mul_smul, ← mul_smul, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

private lemma locallyFinite_cosetStrip (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (g : Γ)
    {B K₀ : Set ℍ} (hK₀ : IsCompact K₀) (hB_cov : B = ⋃ k : ℤ, (g ^ k) • K₀) :
    LocallyFinite (cosetStrip Γ g hB_cov) := by
  have := locallyCompactSpace_upperHalfPlane
  intro z
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds z
  refine ⟨V, hV_nhds, ?_⟩
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK₀ hV_comp
  refine (hfin.image (QuotientGroup.mk : Γ → Γ ⧸ Subgroup.zpowers g)).subset ?_
  intro c hc
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨w, hwB, hwV⟩ := hc
  obtain ⟨u, huB, rfl⟩ := hwB
  rw [hB_cov] at huB
  obtain ⟨k, v, hvK₀, rfl⟩ := Set.mem_iUnion.mp huB
  refine ⟨γ * g ^ k, ?_, ?_⟩
  · exact ⟨(γ * g ^ k) • v, ⟨v, hvK₀, rfl⟩, by dsimp only at hwV; rwa [mul_smul]⟩
  · symm; rw [QuotientGroup.eq]; exact ⟨k, by group⟩

private lemma pairwise_cosetStrip (Γ : Subgroup PSL(2, ℝ)) (g : Γ) {B K₀ : Set ℍ}
    (hB_cov : B = ⋃ k : ℤ, (g ^ k) • K₀)
    (hdisj : ∀ γ : Γ, (γ • B ∩ B).Nonempty → γ ∈ Subgroup.zpowers g) :
    Pairwise fun c₁ c₂ ↦ Disjoint (cosetStrip Γ g hB_cov c₁) (cosetStrip Γ g hB_cov c₂) :=
  fun c₁ c₂ hne ↦ by
    obtain ⟨γ₁, rfl⟩ := QuotientGroup.mk_surjective c₁
    obtain ⟨γ₂, rfl⟩ := QuotientGroup.mk_surjective c₂
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_inter
    obtain ⟨z, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, h12⟩⟩ := Set.nonempty_iff_ne_empty.mpr hne_inter
    have hmem : γ₂⁻¹ * γ₁ ∈ Subgroup.zpowers g :=
      hdisj (γ₂⁻¹ * γ₁)
        ⟨u₂, ⟨u₁, hu₁, by dsimp only at h12 ⊢; rw [mul_smul, ← h12, inv_smul_smul]⟩, hu₂⟩
    exact hne (QuotientGroup.eq.mpr hmem).symm

/-- **Equivariant extension from a stabilized strip with disjoint coset translates**: given a
discrete subgroup `Γ ≤ PSL(2, ℝ)`, `g : Γ`, a closed strip `B = ⋃ k : ℤ, (g ^ k) • K₀` (`K₀`
compact) with pairwise disjoint coset translates (`(γ • B ∩ B).Nonempty → γ ∈ zpowers g`), and a
`⟨g⟩`-equivariant ambient isotopy `Φ` fixing `Bᶜ` pointwise, extends `Φ` to a `Γ`-equivariant
ambient isotopy agreeing with `Φ` on `B` and equal to `id` outside `⋃ γ : Γ, γ • B`. -/
def stabilizedStripEquivariantIsotopy
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (g : Γ) {B K₀ : Set ℍ}
    (hB_closed : IsClosed B) (hK₀ : IsCompact K₀) (hB_cov : B = ⋃ k : ℤ, (g ^ k) • K₀)
    (hdisj : ∀ γ : Γ, (γ • B ∩ B).Nonempty → γ ∈ Subgroup.zpowers g)
    (Φ : TauCeti.AmbientIsotopy ℍ)
    (hcomm : ∀ (t : I) (z : ℍ), Φ.toContinuousMap (t, g • z) = g • Φ.toContinuousMap (t, z))
    (hfix : ∀ (t : I) (z : ℍ), z ∉ B → Φ.toContinuousMap (t, z) = z) :
    TauCeti.AmbientIsotopy ℍ :=
  locallyFiniteClosedAmbientIsotopy (locallyFinite_cosetStrip Γ g hK₀ hB_cov)
    (fun c ↦ by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
      exact (Homeomorph.smul γ).isClosed_image.mpr hB_closed)
    (pairwise_cosetStrip Γ g hB_cov hdisj)
    (cosetIsotopy Γ g Φ hcomm)
    (fun c t z hz ↦ by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
      have hz' : γ⁻¹ • z ∉ B := fun h ↦ hz ⟨γ⁻¹ • z, h, smul_inv_smul γ z⟩
      change (Φ.conj (Homeomorph.smul γ)).toContinuousMap (t, z) = z
      rw [TauCeti.AmbientIsotopy.conj_apply]
      simp only [Homeomorph.smul_apply, Homeomorph.smul_symm_apply]
      rw [hfix t (γ⁻¹ • z) hz', smul_inv_smul])

/-- `stabilizedStripEquivariantIsotopy` is `Γ`-equivariant. -/
theorem stabilizedStripEquivariantIsotopy_isEquivariant
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (g : Γ) {B K₀ : Set ℍ}
    (hB_closed : IsClosed B) (hK₀ : IsCompact K₀) (hB_cov : B = ⋃ k : ℤ, (g ^ k) • K₀)
    (hdisj : ∀ γ : Γ, (γ • B ∩ B).Nonempty → γ ∈ Subgroup.zpowers g)
    (Φ : TauCeti.AmbientIsotopy ℍ)
    (hcomm : ∀ (t : I) (z : ℍ), Φ.toContinuousMap (t, g • z) = g • Φ.toContinuousMap (t, z))
    (hfix : ∀ (t : I) (z : ℍ), z ∉ B → Φ.toContinuousMap (t, z) = z) :
    IsEquivariantAmbientIsotopy Γ
      (stabilizedStripEquivariantIsotopy Γ g hB_closed hK₀ hB_cov hdisj Φ hcomm
        hfix) := by
  intro t δ z
  rw [stabilizedStripEquivariantIsotopy]
  by_cases hz : ∃ γ : Γ, z ∈ γ • B
  · obtain ⟨γ, hγ⟩ := hz
    have hγc : z ∈ cosetStrip Γ g hB_cov (QuotientGroup.mk γ) := hγ
    have hδγc : δ • z ∈ cosetStrip Γ g hB_cov (QuotientGroup.mk (δ * γ)) := by
      obtain ⟨w, hw, rfl⟩ := hγ; exact ⟨w, hw, by dsimp only; rw [mul_smul]⟩
    rw [locallyFiniteClosedAmbientIsotopy_apply_of_mem _ _ _ _ _ t hδγc,
      locallyFiniteClosedAmbientIsotopy_apply_of_mem _ _ _ _ _ t hγc]
    change (Φ.conj (Homeomorph.smul (δ * γ))).toContinuousMap (t, δ • z) =
      δ • (Φ.conj (Homeomorph.smul γ)).toContinuousMap (t, z)
    rw [TauCeti.AmbientIsotopy.conj_apply, TauCeti.AmbientIsotopy.conj_apply]
    simp only [Homeomorph.smul_apply, Homeomorph.smul_symm_apply]
    rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
  · have hz' : z ∉ ⋃ c, cosetStrip Γ g hB_cov c := by
      rw [Set.mem_iUnion]; rintro ⟨c, hc⟩
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
      exact hz ⟨γ, hc⟩
    have hδz' : δ • z ∉ ⋃ c, cosetStrip Γ g hB_cov c := by
      rw [Set.mem_iUnion]; rintro ⟨c, hc⟩
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨w, hw, h⟩ := hc
      exact hz ⟨δ⁻¹ * γ, w, hw, by dsimp only at h ⊢; rw [mul_smul, h, inv_smul_smul]⟩
    rw [locallyFiniteClosedAmbientIsotopy_apply_of_not_mem _ _ _ _ _ t hδz',
      locallyFiniteClosedAmbientIsotopy_apply_of_not_mem _ _ _ _ _ t hz']

/-- On `B`, `stabilizedStripEquivariantIsotopy` agrees with `Φ`. -/
theorem stabilizedStripEquivariantIsotopy_apply_mem
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (g : Γ) {B K₀ : Set ℍ}
    (hB_closed : IsClosed B) (hK₀ : IsCompact K₀) (hB_cov : B = ⋃ k : ℤ, (g ^ k) • K₀)
    (hdisj : ∀ γ : Γ, (γ • B ∩ B).Nonempty → γ ∈ Subgroup.zpowers g)
    (Φ : TauCeti.AmbientIsotopy ℍ)
    (hcomm : ∀ (t : I) (z : ℍ), Φ.toContinuousMap (t, g • z) = g • Φ.toContinuousMap (t, z))
    (hfix : ∀ (t : I) (z : ℍ), z ∉ B → Φ.toContinuousMap (t, z) = z)
    (t : I) {z : ℍ} (hz : z ∈ B) :
    (stabilizedStripEquivariantIsotopy Γ g hB_closed hK₀ hB_cov hdisj Φ hcomm
      hfix).toContinuousMap (t, z) = Φ.toContinuousMap (t, z) := by
  rw [stabilizedStripEquivariantIsotopy]
  have h1 : z ∈ cosetStrip Γ g hB_cov (QuotientGroup.mk (1 : Γ)) := by
    change z ∈ (1 : Γ) • B; simpa using hz
  rw [locallyFiniteClosedAmbientIsotopy_apply_of_mem _ _ _ _ _ t h1]
  change (Φ.conj (Homeomorph.smul (1 : Γ))).toContinuousMap (t, z) = Φ.toContinuousMap (t, z)
  rw [TauCeti.AmbientIsotopy.conj_apply]
  simp

/-- Outside `⋃ γ : Γ, γ • B`, `stabilizedStripEquivariantIsotopy` is the identity. -/
theorem stabilizedStripEquivariantIsotopy_apply_not_mem
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (g : Γ) {B K₀ : Set ℍ}
    (hB_closed : IsClosed B) (hK₀ : IsCompact K₀) (hB_cov : B = ⋃ k : ℤ, (g ^ k) • K₀)
    (hdisj : ∀ γ : Γ, (γ • B ∩ B).Nonempty → γ ∈ Subgroup.zpowers g)
    (Φ : TauCeti.AmbientIsotopy ℍ)
    (hcomm : ∀ (t : I) (z : ℍ), Φ.toContinuousMap (t, g • z) = g • Φ.toContinuousMap (t, z))
    (hfix : ∀ (t : I) (z : ℍ), z ∉ B → Φ.toContinuousMap (t, z) = z)
    (t : I) {z : ℍ} (hz : z ∉ ⋃ γ : Γ, γ • B) :
    (stabilizedStripEquivariantIsotopy Γ g hB_closed hK₀ hB_cov hdisj Φ hcomm
      hfix).toContinuousMap (t, z) = z := by
  rw [stabilizedStripEquivariantIsotopy]
  have hz' : z ∉ ⋃ c, cosetStrip Γ g hB_cov c := by
    rw [Set.mem_iUnion]; rintro ⟨c, hc⟩
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
    exact hz (Set.mem_iUnion.mpr ⟨γ, hc⟩)
  exact locallyFiniteClosedAmbientIsotopy_apply_of_not_mem _ _ _ _ _ t hz'

end EquivariantExtensions

/-! ### 4. Geodesic Collar Reparametrization Ambient Isotopy -/

section CollarReparamIsotopy

/-- **Ambient isotopy for `stripConvexBlend`**: linearly scales the cutoff `χ` by time `s ∈ I`,
giving `(s, (t, r)) ↦ ((1 - s * χ r) * t + (s * χ r) * h t, r)` from `id` to
`stripConvexBlend h hh hB χ hχ_cont hχ_mem`. -/
def stripConvexBlendIsotopy (h : ℝ ≃ₜ ℝ) (hh : StrictMono h) {B : ℝ} (hB : ∀ t, |h t - t| ≤ B)
    (χ : ℝ → ℝ) (hχ_cont : Continuous χ) (hχ_mem : ∀ r, χ r ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.AmbientIsotopy (ℝ × ℝ) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hmul_mem : ∀ (s : I) (r : ℝ), (s : ℝ) * χ r ∈ Set.Icc (0 : ℝ) 1 := fun s r ↦
    ⟨mul_nonneg s.2.1 (hχ_mem r).1,
      (mul_le_mul s.2.2 (hχ_mem r).2 (hχ_mem r).1 zero_le_one).trans_eq (one_mul 1)⟩
  let F : I × (ℝ × ℝ) → ℝ × ℝ := fun q ↦
    ((1 - (q.1 : ℝ) * χ q.2.2) * q.2.1 + ((q.1 : ℝ) * χ q.2.2) * h q.2.1, q.2.2)
  have hF_cont : Continuous F := by
    have hcoeff : Continuous (fun q : I × (ℝ × ℝ) ↦ (q.1 : ℝ) * χ q.2.2) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (hχ_cont.comp (continuous_snd.comp continuous_snd))
    exact (((continuous_const.sub hcoeff).mul (continuous_fst.comp continuous_snd)).add
      (hcoeff.mul (h.continuous.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd)
  let G : I × (ℝ × ℝ) → I × (ℝ × ℝ) := fun q ↦ (q.1, F q)
  have hG_cont : Continuous G := continuous_fst.prodMk hF_cont
  have hF_shift : ∀ q : I × (ℝ × ℝ), |(F q).1 - q.2.1| ≤ B := fun q ↦ by
    have hm := hmul_mem q.1 q.2.2
    rw [show (F q).1 - q.2.1 = ((q.1 : ℝ) * χ q.2.2) * (h q.2.1 - q.2.1) by dsimp [F]; ring,
      abs_mul, abs_of_nonneg hm.1]
    exact (mul_le_mul hm.2 (hB q.2.1) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hG_bij : Function.Bijective G := ⟨fun p q hpq ↦ by
      have hs : p.1 = q.1 := by simpa [G] using congrArg Prod.fst hpq
      have hFp : F p = F q := by simpa [G] using congrArg Prod.snd hpq
      have hr : p.2.2 = q.2.2 := by simpa [F] using congrArg Prod.snd hFp
      have hm := hmul_mem p.1 p.2.2
      have hmono : StrictMono (fun t : ℝ ↦
          (1 - (p.1 : ℝ) * χ p.2.2) * t + ((p.1 : ℝ) * χ p.2.2) * h t) := fun a b hab ↦ by
        rcases hm.1.eq_or_lt with h0 | hpos
        · rw [← h0]; linarith
        · linarith [mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hm.2),
            mul_lt_mul_of_pos_left (hh hab) hpos]
      exact Prod.ext hs (Prod.ext (hmono.injective (by
        simpa only [F, hs, hr] using congrArg Prod.fst hFp)) hr),
    fun ⟨s, u, r⟩ ↦ by
      let g : ℝ → ℝ := fun t ↦ (1 - (s : ℝ) * χ r) * t + ((s : ℝ) * χ r) * h t
      have hg_cont : Continuous g :=
        (continuous_const.mul continuous_id).add (continuous_const.mul h.continuous)
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : u - B ≤ u + B) hg_cont.continuousOn
        ⟨(by have := (abs_le.1 (hF_shift (s, u - B, r))).2
             dsimp [F] at this; dsimp [g]; linarith : g (u - B) ≤ u),
          (by have := (abs_le.1 (hF_shift (s, u + B, r))).1
              dsimp [F] at this; dsimp [g]; linarith : u ≤ g (u + B))⟩
      exact ⟨(s, t, r), Prod.ext rfl (Prod.ext ht rfl)⟩⟩
  let e : (I × (ℝ × ℝ)) ≃ (I × (ℝ × ℝ)) := Equiv.ofBijective G hG_bij
  have hinv_cont : Continuous e.symm := by
    rw [continuous_iff_continuousAt]; rintro ⟨s₀, u₀, r₀⟩
    let K : Set (I × (ℝ × ℝ)) :=
      Set.univ ×ˢ (Set.Icc (u₀ - 1 - B) (u₀ + 1 + B) ×ˢ Set.Icc (r₀ - 1) (r₀ + 1))
    let hK_inst : CompactSpace K := isCompact_iff_compactSpace.1
      (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
    let eK_eq : K ≃ G '' K :=
      { toFun := fun p ↦ ⟨G p.1, p.1, p.2, rfl⟩
        invFun := fun q ↦ ⟨e.symm q.1, by
          obtain ⟨p, hp, hGp⟩ := q.2
          rwa [show e.symm q.1 = p from e.injective ((e.apply_symm_apply q.1).trans hGp.symm)]⟩
        left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.1)
        right_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.1) }
    let hK_homeo : K ≃ₜ G '' K := @Continuous.homeoOfEquivCompactToT2 _ _ _ _ hK_inst _ eK_eq
      ((hG_cont.comp continuous_subtype_val).subtype_mk _)
    let U : Set (I × (ℝ × ℝ)) :=
      Set.univ ×ˢ (Set.Ioo (u₀ - 1) (u₀ + 1) ×ˢ Set.Ioo (r₀ - 1) (r₀ + 1))
    have hU_sub : U ⊆ G '' K := fun q hq ↦ by
      have hGq : G (e.symm q) = q := e.apply_symm_apply q
      have hsh := abs_le.1 (hF_shift (e.symm q))
      have h1 : (F (e.symm q)).1 = q.2.1 := by simpa [G] using congrArg (fun x ↦ x.2.1) hGq
      have h2 : (e.symm q).2.2 = q.2.2 := by simpa [G, F] using congrArg (fun x ↦ x.2.2) hGq
      rw [h1] at hsh
      exact ⟨e.symm q, ⟨trivial, ⟨by linarith [hq.2.1.1, hsh.2], by linarith [hq.2.1.2, hsh.1]⟩,
        ⟨by linarith [hq.2.2.1, h2], by linarith [hq.2.2.2, h2]⟩⟩, hGq⟩
    have hcont_on : ContinuousOn e.symm U := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (hK_homeo.symm.continuous.comp
        (continuous_subtype_val.subtype_mk (fun x : U ↦ hU_sub x.2)))).congr fun _ ↦ rfl
    exact hcont_on.continuousAt ((isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
      ⟨trivial, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  let totalH : (I × (ℝ × ℝ)) ≃ₜ (I × (ℝ × ℝ)) :=
    { toEquiv := e, continuous_toFun := hG_cont, continuous_invFun := hinv_cont }
  exact
    { toContinuousMap := ⟨F, hF_cont⟩
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun ⟨t, r⟩ ↦ by simp [F] }

/-- Pointwise evaluation of `stripConvexBlendIsotopy`. -/
@[simp]
theorem stripConvexBlendIsotopy_apply (h : ℝ ≃ₜ ℝ) (hh : StrictMono h) {B : ℝ}
    (hB : ∀ t, |h t - t| ≤ B) (χ : ℝ → ℝ) (hχ_cont : Continuous χ)
    (hχ_mem : ∀ r, χ r ∈ Set.Icc (0 : ℝ) 1) (s : I) (t r : ℝ) :
    (stripConvexBlendIsotopy h hh hB χ hχ_cont hχ_mem).toContinuousMap (s, (t, r)) =
      ((1 - (s : ℝ) * χ r) * t + ((s : ℝ) * χ r) * h t, r) := by
  rw [stripConvexBlendIsotopy]; rfl

/-- The final homeomorphism of `stripConvexBlendIsotopy` is `stripConvexBlend`. -/
theorem stripConvexBlendIsotopy_finalHomeomorph (h : ℝ ≃ₜ ℝ) (hh : StrictMono h) {B : ℝ}
    (hB : ∀ t, |h t - t| ≤ B) (χ : ℝ → ℝ) (hχ_cont : Continuous χ)
    (hχ_mem : ∀ r, χ r ∈ Set.Icc (0 : ℝ) 1) :
    (stripConvexBlendIsotopy h hh hB χ hχ_cont hχ_mem).finalHomeomorph =
      stripConvexBlend h hh hB χ hχ_cont hχ_mem := by
  ext ⟨t, r⟩ <;> simp [TauCeti.AmbientIsotopy.finalHomeomorph_apply,
    TauCeti.AmbientIsotopy.final_apply, stripConvexBlend_apply]

/-- **Geodesic collar reparametrization ambient isotopy**: explicit ambient isotopy of `ℍ` from
the identity to the Fermi-collar convex-blend reparametrization along `geodesicLine g`, fixing the
exterior of the `w`-collar pointwise and commuting with `g * dilation τ * g⁻¹` at every time
`s : I`. -/
def geodesicCollarReparamIsotopy (g : PSL(2, ℝ)) (w : ℝ) (h : ℝ ≃ₜ ℝ) (hh : StrictMono h)
    {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ) : TauCeti.AmbientIsotopy ℍ :=
  let hB := (exists_bound_sub_of_periodic h.continuous hτ hper).choose_spec
  (stripConvexBlendIsotopy h hh hB (collarCutoff w) (continuous_collarCutoff w)
    (collarCutoff_mem_Icc w)).transport (fermiCoord g)

/-- On Fermi coordinates, the time-`1` homeomorphism of `geodesicCollarReparamIsotopy` is the
convex blend `((1 - collarCutoff w r) * t + collarCutoff w r * h t, r)`. -/
theorem geodesicCollarReparamIsotopy_finalHomeomorph_fermiCoord (g : PSL(2, ℝ)) (w : ℝ)
    (h : ℝ ≃ₜ ℝ) (hh : StrictMono h) {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ)
    (t r : ℝ) :
    (geodesicCollarReparamIsotopy g w h hh hτ hper).finalHomeomorph (fermiCoord g (t, r)) =
      fermiCoord g ((1 - collarCutoff w r) * t + collarCutoff w r * h t, r) := by
  rw [geodesicCollarReparamIsotopy, TauCeti.AmbientIsotopy.finalHomeomorph_transport,
    stripConvexBlendIsotopy_finalHomeomorph]
  simp [Homeomorph.trans_apply, stripConvexBlend_apply]

/-- The time-`1` homeomorphism of `geodesicCollarReparamIsotopy` equals `geodesicLine g (h t)` on
`geodesicLine g t`. -/
theorem geodesicCollarReparamIsotopy_finalHomeomorph_geodesicLine (g : PSL(2, ℝ)) (w : ℝ)
    (h : ℝ ≃ₜ ℝ) (hh : StrictMono h) {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ)
    (t : ℝ) :
    (geodesicCollarReparamIsotopy g w h hh hτ hper).finalHomeomorph (geodesicLine g t) =
      geodesicLine g (h t) := by
  rw [← fermiCoord_zero_snd g t, ← fermiCoord_zero_snd g (h t),
    geodesicCollarReparamIsotopy_finalHomeomorph_fermiCoord]
  simp

/-- Along `geodesicLine g`, `geodesicCollarReparamIsotopy` linearly interpolates `t` to `h t`. -/
theorem geodesicCollarReparamIsotopy_apply_geodesicLine (g : PSL(2, ℝ)) (w : ℝ) (h : ℝ ≃ₜ ℝ)
    (hh : StrictMono h) {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ)
    (s : I) (t : ℝ) :
    (geodesicCollarReparamIsotopy g w h hh hτ hper).toContinuousMap (s, geodesicLine g t) =
      geodesicLine g ((1 - (s : ℝ)) * t + (s : ℝ) * h t) := by
  rw [geodesicCollarReparamIsotopy, TauCeti.AmbientIsotopy.transport_apply,
    ← fermiCoord_zero_snd g t, ← fermiCoord_zero_snd g ((1 - (s : ℝ)) * t + (s : ℝ) * h t),
    Homeomorph.symm_apply_apply, stripConvexBlendIsotopy_apply, collarCutoff_zero, mul_one]

/-- Outside the `w`-collar around `geodesicLine g`, `geodesicCollarReparamIsotopy` fixes every
point at every time `s : I`. -/
theorem geodesicCollarReparamIsotopy_eq_self_of_le_infDist (g : PSL(2, ℝ)) {w : ℝ} (hw : 0 < w)
    (h : ℝ ≃ₜ ℝ) (hh : StrictMono h) {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ)
    (s : I) {z : ℍ} (hz : w ≤ Metric.infDist z (Set.range (geodesicLine g))) :
    (geodesicCollarReparamIsotopy g w h hh hτ hper).toContinuousMap (s, z) = z := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, infDist_fermiCoord_range_geodesicLine] at hz
  rw [geodesicCollarReparamIsotopy, TauCeti.AmbientIsotopy.transport_apply, hp,
    stripConvexBlendIsotopy_apply, collarCutoff_eq_zero_of_le_abs hw hz, mul_zero, sub_zero,
    one_mul, zero_mul, add_zero, hzeq]

/-- At every time `s : I`, `geodesicCollarReparamIsotopy` commutes with the deck translation
`g * dilation τ * g⁻¹`. -/
theorem geodesicCollarReparamIsotopy_smul_conj_dilation (g : PSL(2, ℝ)) (w : ℝ) (h : ℝ ≃ₜ ℝ)
    (hh : StrictMono h) {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ)
    (s : I) (z : ℍ) :
    (geodesicCollarReparamIsotopy g w h hh hτ hper).toContinuousMap
        (s, (g * ↑(dilation τ) * g⁻¹) • z) =
      (g * ↑(dilation τ) * g⁻¹) •
        (geodesicCollarReparamIsotopy g w h hh hτ hper).toContinuousMap (s, z) := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, ← fermiCoord_add_fst, geodesicCollarReparamIsotopy,
    TauCeti.AmbientIsotopy.transport_apply, TauCeti.AmbientIsotopy.transport_apply,
    Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, stripConvexBlendIsotopy_apply,
    stripConvexBlendIsotopy_apply, hper,
    show (1 - (s : ℝ) * collarCutoff w r) * (t + τ) + ((s : ℝ) * collarCutoff w r) * (h t + τ) =
      ((1 - (s : ℝ) * collarCutoff w r) * t + ((s : ℝ) * collarCutoff w r) * h t) + τ by ring,
    fermiCoord_add_fst]

end CollarReparamIsotopy

end TauCeti.UpperHalfPlane

end
