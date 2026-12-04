module

public import PaperLib.Topology.SurfaceMappingClass.DehnTwist
public import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic

import PaperLib.Topology.SurfaceMappingClass.AnnulusIsotopy
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.AnnulusCollarTwist
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollar
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Collar-Uniqueness and Orbit Transport for Geodesic Dehn Twists

Under standard Lean axioms, collar-uniqueness theorems on `TopologicalSpace.HyperbolicSurface g
hg` (`2 ≤ g`):
- `TopologicalSpace.dehnTwist_eq_or_inv_of_core_eq`: any two `IsAnnularCollar ∅` collars whose core
  circles represent the same essential curve class induce equal or inverse Dehn twists.
- `TopologicalSpace.dehnTwist_mem_subgroup_of_orbit`: orbit transport of Dehn twists in any
  subgroup `H ≤ Homeomorph.MappingClassGroup (HyperbolicSurface g hg)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

section CollarUniqueness

/-- Every `IsAnnularCollar ∅ ι` on `HyperbolicSurface g hg` whose core circle represents `α`
induces a Dehn twist equal to `mk (hι₀.twistHomeomorph 1)` or its inverse, for any fixed
geodesic collar `ι₀` centered on `geodesicSet hg α`. -/
private lemma dehnTwist_eq_or_inv_of_core_eq_geodesicCollar {g : ℕ} (hg : 2 ≤ g)
    {α : EssentialCurveClass (HyperbolicSurface g hg)}
    {ι : C(CompactAnnulus, HyperbolicSurface g hg)}
    (hι : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι)
    (hcore_ess : IsEssentialSimpleClosedCurve
      (ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})))
    (hcore_eq : EssentialCurveClass.mk _ hcore_ess = α)
    {δ : ℝ} (hδ : 0 < δ)
    (hφ_oe : Topology.IsOpenEmbedding
      (fun q : Circle × Set.Ioo (-δ) δ ↦
        annularCoverProj hg (geodesicRep hg α).γ (geodesicRep hg α).mem (geodesicRep hg α).ne_one
          ((annularCoverHomeo hg (geodesicRep hg α).γ (geodesicRep hg α).mem
            (geodesicRep hg α).ne_one).symm (q.1, q.2.1))))
    (hφ_core : (fun q : Circle × Set.Ioo (-δ) δ ↦
        annularCoverProj hg (geodesicRep hg α).γ (geodesicRep hg α).mem (geodesicRep hg α).ne_one
          ((annularCoverHomeo hg (geodesicRep hg α).γ (geodesicRep hg α).mem
            (geodesicRep hg α).ne_one).symm (q.1, q.2.1))) ''
        (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}) = geodesicSet hg α) :
    let circEquiv : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
    let ψ : CompactAnnulus → Circle × Set.Ioo (-δ) δ :=
      fun q ↦ (circEquiv q.1, ⟨(2 * q.2.1 - 1) * (δ / 2),
        ⟨by nlinarith [q.2.2.1, q.2.2.2], by nlinarith [q.2.2.1, q.2.2.2]⟩⟩)
    let ι₀ : C(CompactAnnulus, HyperbolicSurface g hg) :=
      ⟨(fun q : Circle × Set.Ioo (-δ) δ ↦
          annularCoverProj hg (geodesicRep hg α).γ (geodesicRep hg α).mem (geodesicRep hg α).ne_one
            ((annularCoverHomeo hg (geodesicRep hg α).γ (geodesicRep hg α).mem
              (geodesicRep hg α).ne_one).symm (q.1, q.2.1))) ∘ ψ,
        hφ_oe.continuous.comp ((circEquiv.continuous.comp continuous_fst).prodMk
          (Continuous.subtype_mk
            (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
              continuous_const).mul continuous_const) _))⟩
    ∀ (hι₀ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₀),
      Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph 1) =
          Homeomorph.MappingClassGroup.mk (hι₀.twistHomeomorph 1) ∨
        Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph 1) =
          (Homeomorph.MappingClassGroup.mk (hι₀.twistHomeomorph 1))⁻¹ := by
  intro circEquiv ψ ι₀ hι₀
  -- Step 1: Move the core of `ι` onto `geodesicSet hg α` via an ambient isotopy `Φ`.
  have hiso : IsAmbientlyIsotopicSet
      (ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})) (geodesicSet hg α) :=
    EssentialCurveClass.mk_eq_mk_iff.mp (hcore_eq.trans (mk_geodesicSet hg α).symm)
  obtain ⟨Φ, hΦ⟩ := hiso
  let ι₁ : C(CompactAnnulus, HyperbolicSurface g hg) :=
    (Φ.finalHomeomorph : C(HyperbolicSurface g hg, HyperbolicSurface g hg)).comp ι
  have hι₁ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₁ :=
    (hι.comp_homeomorph Φ.finalHomeomorph).to_empty
  have hmk_eq₁ : Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph 1) =
      Homeomorph.MappingClassGroup.mk (hι₁.twistHomeomorph 1) := by
    have hconj := hι.conj_twistHomeomorph Φ.finalHomeomorph 1
    have hΦ_one : Homeomorph.MappingClassGroup.mk Φ.finalHomeomorph = 1 :=
      Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr ⟨Φ, rfl⟩
    have hmkc := congrArg Homeomorph.MappingClassGroup.mk hconj
    rw [map_mul, map_mul, map_inv, hΦ_one, one_mul, inv_one, mul_one] at hmkc
    exact hmkc.trans (congrArg Homeomorph.MappingClassGroup.mk
      (IsAnnularCollar.twistHomeomorph_congr_set _ hι₁ 1))
  have hι₁_core : ι₁ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      geodesicSet hg α := by
    change (Φ.finalHomeomorph ∘ ι) '' _ = _; rw [Set.image_comp, hΦ]
  -- Step 2: Shrink `ι₁` radially so its range lies inside `ι₀ '' annulusInterior`.
  have hcore_sub_int : ι₁ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) ⊆
      ι₀ '' annulusInterior := by
    rw [hι₁_core, ← hφ_core]
    rintro _ ⟨⟨u, t⟩, ⟨-, ht0⟩, rfl⟩
    have ht : t.1 = 0 := congrArg Subtype.val ht0
    refine ⟨(circEquiv.symm u, ⟨1 / 2, by norm_num, by norm_num⟩),
      by simp [mem_annulusInterior_iff]; norm_num, ?_⟩
    change annularCoverProj _ _ _ _ ((annularCoverHomeo _ _ _ _).symm
      (circEquiv (circEquiv.symm u), (2 * (1 / 2 : ℝ) - 1) * (δ / 2))) =
      annularCoverProj _ _ _ _ ((annularCoverHomeo _ _ _ _).symm (u, t.1))
    rw [circEquiv.apply_symm_apply, ht]; ring_nf
  have hpre_open : IsOpen (ι₁ ⁻¹' (ι₀ '' annulusInterior)) :=
    hι₀.isOpen_image_annulusInterior.preimage ι₁.continuous
  have htube_sub :
      Set.univ ×ˢ ({⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1)) ⊆
      ι₁ ⁻¹' (ι₀ '' annulusInterior) := fun p hp ↦ hcore_sub_int ⟨p, hp, rfl⟩
  obtain ⟨U, V, hU, hV, hsubU, hhalfV, hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hpre_open htube_sub
  obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.mp hV ⟨1 / 2, by norm_num, by norm_num⟩ (hhalfV rfl)
  let η : ℝ := min (η₀ / 2) (1 / 4)
  have hη : 0 < η := lt_min (half_pos hη₀) (by norm_num)
  have hη_lt : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have ha0 : 0 < 1 / 2 - η := by linarith
  have hab : 1 / 2 - η < 1 / 2 + η := by linarith
  have hb1 : 1 / 2 + η < 1 := by linarith
  let sh : C(CompactAnnulus, CompactAnnulus) := shrinkCollar ha0 hab hb1
  have hsh := isAnnularCollar_shrinkCollar ha0 hab hb1
  let ι₂ : C(CompactAnnulus, HyperbolicSurface g hg) := ι₁.comp sh
  have hι₂ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₂ := by
    refine IsAnnularCollar.of_injective (hι₁.injective.comp hsh.injective) ?_ (Set.disjoint_empty _)
    change IsOpen ((ι₁ ∘ sh) '' annulusInterior)
    rw [Set.image_comp]
    have hsub : sh '' annulusInterior ⊆ annulusInterior := fun p hp ↦ by
      rw [annulusInterior_eq_compl_annulusBoundary]
      exact Set.disjoint_left.mp hsh.disjoint_image_annulusInterior hp
    let ι₁_int : annulusInterior → HyperbolicSurface g hg := fun p ↦ ι₁ p.1
    have hoe_int : Topology.IsOpenEmbedding ι₁_int :=
      Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (ι₁.continuous.comp continuous_subtype_val) (hι₁.injective.comp Subtype.val_injective)
        (fun U hU ↦ by
          have hU_open_A : IsOpen (Subtype.val '' U) :=
            isOpen_annulusInterior.isOpenEmbedding_subtypeVal.isOpenMap U hU
          obtain ⟨W, hW_open, hW_eq⟩ :=
            hι₁.isEmbedding.isInducing.isOpen_iff.mp hU_open_A
          have heq : ι₁_int '' U = W ∩ (ι₁ '' annulusInterior) := by
            ext x; constructor
            · rintro ⟨⟨p, hp⟩, hpU, rfl⟩
              have hpW : p ∈ ι₁ ⁻¹' W := hW_eq ▸ ⟨⟨p, hp⟩, hpU, rfl⟩
              exact ⟨hpW, p, hp, rfl⟩
            · rintro ⟨hxW, p, hp, rfl⟩
              have hpU : p ∈ Subtype.val '' U := hW_eq.symm ▸ hxW
              obtain ⟨⟨q, hq⟩, hqU, hqp⟩ := hpU
              have : q = p := hqp; subst this
              exact ⟨⟨q, hq⟩, hqU, rfl⟩
          rw [heq]; exact hW_open.inter hι₁.isOpen_image_annulusInterior)
    have hpre_open' : IsOpen ((Subtype.val : annulusInterior → CompactAnnulus) ⁻¹'
        (sh '' annulusInterior)) :=
      hsh.isOpen_image_annulusInterior.preimage continuous_subtype_val
    have himg' : ι₁ '' (sh '' annulusInterior) =
        ι₁_int '' ((Subtype.val : annulusInterior → CompactAnnulus) ⁻¹'
          (sh '' annulusInterior)) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hsub hp⟩, hp, rfl⟩
      · rintro ⟨⟨p, _⟩, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    rw [himg']
    exact hoe_int.isOpenMap _ hpre_open'
  have hmk_eq₂ : Homeomorph.MappingClassGroup.mk (hι₁.twistHomeomorph 1) =
      Homeomorph.MappingClassGroup.mk (hι₂.twistHomeomorph 1) := by
    have hrel := dehnTwistClass_shrinkCollar_eq ha0 hab hb1
    rw [IsAnnularCollar.dehnTwistClass_def, annulusTwistHom_ofAdd] at hrel
    have hpush := mk_eq_mk_of_relIsotopic_collar hι₁ hrel.symm
    have heq1 : extendFixingCollar hι₁ (annulusTwist 1) = hι₁.twistHomeomorph 1 := by
      ext x
      by_cases hx : x ∈ Set.range ι₁
      · obtain ⟨p, rfl⟩ := hx
        change Function.extend ι₁ (fun q ↦ ι₁ (annulusTwistHomeo 1 q)) id (ι₁ p) =
          hι₁.twistHomeomorph 1 (ι₁ p)
        rw [hι₁.injective.extend_apply, hι₁.twistHomeomorph_apply_collar]
      · change Function.extend ι₁ (fun q ↦ ι₁ (annulusTwistHomeo 1 q)) id x =
          hι₁.twistHomeomorph 1 x
        rw [Function.extend_apply' _ _ _ hx, hι₁.twistHomeomorph_apply_of_notMem_range 1 hx]; rfl
    have heq2 : extendFixingCollar hι₁ (hsh.relTwist 1) = hι₂.twistHomeomorph 1 := by
      ext x
      by_cases hx : x ∈ Set.range ι₂
      · obtain ⟨p, rfl⟩ := hx
        change Function.extend ι₁ (fun q ↦ ι₁ ((hsh.relTwist 1).1 q)) id (ι₁ (sh p)) =
          hι₂.twistHomeomorph 1 (ι₂ p)
        rw [hι₁.injective.extend_apply, IsAnnularCollar.coe_relTwist,
          hsh.twistHomeomorph_apply_collar, hι₂.twistHomeomorph_apply_collar]; rfl
      · rw [hι₂.twistHomeomorph_apply_of_notMem_range 1 hx]
        by_cases hx₁ : x ∈ Set.range ι₁
        · obtain ⟨q, rfl⟩ := hx₁
          change Function.extend ι₁ (fun r ↦ ι₁ ((hsh.relTwist 1).1 r)) id (ι₁ q) = ι₁ q
          rw [hι₁.injective.extend_apply, IsAnnularCollar.coe_relTwist]
          have hq : q ∉ Set.range sh := fun ⟨p, hp⟩ ↦ hx ⟨p, by change ι₁ (sh p) = ι₁ q; rw [hp]⟩
          rw [hsh.twistHomeomorph_apply_of_notMem_range 1 hq]
        · change Function.extend ι₁ (fun r ↦ ι₁ ((hsh.relTwist 1).1 r)) id x = x
          rw [Function.extend_apply' _ _ _ hx₁]; rfl
    rw [heq1, heq2] at hpush; exact hpush
  -- Step 3: Pull `ι₂` back into `CompactAnnulus` via `ι₀` and classify its twist.
  have hι₂_sub : Set.range ι₂ ⊆ ι₀ '' annulusInterior := by
    rintro _ ⟨p, rfl⟩
    refine hUV ⟨hsubU trivial, hball ?_⟩
    change dist (1 / 2 - η + (1 / 2 + η - (1 / 2 - η)) * p.2.1) (1 / 2) < η₀
    rw [Real.dist_eq]
    have hcalc : 1 / 2 - η + (1 / 2 + η - (1 / 2 - η)) * p.2.1 - 1 / 2 = (2 * p.2.1 - 1) * η := by
      ring
    rw [hcalc, abs_mul, abs_of_pos hη]
    have habs : |2 * p.2.1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
    have hηle : η ≤ η₀ / 2 := min_le_left _ _
    nlinarith
  have hι₂_core : ι₂ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      geodesicSet hg α := by
    rw [← hι₁_core]
    change (ι₁ ∘ sh) '' _ = _
    rw [Set.image_comp]
    congr 1
    ext ⟨θ, s⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨⟨θ', s'⟩, hs', hq⟩
      have hs'' : s'.1 = 1 / 2 := congrArg Subtype.val hs'
      have h2 := congrArg (fun q : CompactAnnulus ↦ q.2.1) hq
      change 1 / 2 - η + (1 / 2 + η - (1 / 2 - η)) * s'.1 = s.1 at h2
      exact Subtype.ext (by rw [hs''] at h2; linarith)
    · intro hs
      refine ⟨(θ, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, Prod.ext rfl (Subtype.ext ?_)⟩
      rw [congrArg Subtype.val hs]; change 1 / 2 - η + (1 / 2 + η - (1 / 2 - η)) * (1 / 2) = 1 / 2
      ring
  let e₀ := hι₀.isEmbedding.toHomeomorph
  let j : C(CompactAnnulus, CompactAnnulus) :=
    ⟨fun p ↦ e₀.symm ⟨ι₂ p, Set.image_subset_range ι₀ annulusInterior (hι₂_sub ⟨p, rfl⟩)⟩,
      e₀.symm.continuous.comp (continuous_induced_rng.mpr ι₂.continuous)⟩
  have hι₀j : ∀ p : CompactAnnulus, ι₀ (j p) = ι₂ p := fun p ↦
    congrArg Subtype.val (e₀.apply_symm_apply ⟨ι₂ p, _⟩)
  have hj_rng : Set.range j ⊆ annulusInterior := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, hqeq⟩ := hι₂_sub ⟨p, rfl⟩
    have : q = j p := hι₀.injective (hqeq.trans (hι₀j p).symm)
    rwa [← this]
  have hj_inj : Function.Injective j := fun a b hab ↦
    hι₂.injective (by rw [← hι₀j a, ← hι₀j b, hab])
  have hj_open : IsOpen (j '' annulusInterior) := by
    have hpre : ι₀ ⁻¹' (ι₂ '' annulusInterior) = j '' annulusInterior := by
      ext q; constructor
      · rintro ⟨p, hp, hpeq⟩
        exact ⟨p, hp, hι₀.injective ((hι₀j p).trans hpeq)⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, (hι₀j p).symm⟩
    rw [← hpre]
    exact hι₂.isOpen_image_annulusInterior.preimage ι₀.continuous
  have hj : IsAnnularCollar annulusBoundary j :=
    IsAnnularCollar.of_injective hj_inj hj_open
      ((Disjoint.mono_left hj_rng (by
        rw [annulusBoundary_eq_compl_annulusInterior]; exact disjoint_compl_right)).mono_left
        (Set.image_subset_range j annulusInterior))
  have hι₀_core : ι₀ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      geodesicSet hg α := by
    rw [← hφ_core]
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨⟨θ, s⟩, hs, rfl⟩
      have hs' : s.1 = 1 / 2 := congrArg Subtype.val hs
      refine ⟨(circEquiv θ, ⟨0, neg_lt_zero.mpr hδ, hδ⟩), rfl, ?_⟩
      change annularCoverProj _ _ _ _ ((annularCoverHomeo _ _ _ _).symm (circEquiv θ, 0)) =
        annularCoverProj _ _ _ _ ((annularCoverHomeo _ _ _ _).symm
          (circEquiv θ, (2 * s.1 - 1) * (δ / 2)))
      rw [hs']; ring_nf
    · rintro ⟨⟨u, t⟩, ht, rfl⟩
      have ht0 : t.1 = 0 := congrArg Subtype.val ht
      refine ⟨(circEquiv.symm u, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
      change annularCoverProj _ _ _ _ ((annularCoverHomeo _ _ _ _).symm
        (circEquiv (circEquiv.symm u), (2 * (1 / 2 : ℝ) - 1) * (δ / 2))) =
        annularCoverProj _ _ _ _ ((annularCoverHomeo _ _ _ _).symm (u, t.1))
      rw [circEquiv.apply_symm_apply, ht0]; ring_nf
  have hj_core : j '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩} := by
    apply hι₀.injective.image_injective
    rw [← Set.image_comp, show ι₀ ∘ j = ι₂ from funext hι₀j, hι₂_core, hι₀_core]
  have hpm := dehnTwistClass_eq_pm_one_of_core_eq_half hj hj_rng hj_core
  have hpush_eq : ∀ k : ℤ,
      hj.dehnTwistClass 1 = annulusTwistHom (Multiplicative.ofAdd k) →
      Homeomorph.MappingClassGroup.mk (hι₂.twistHomeomorph 1) =
        Homeomorph.MappingClassGroup.mk (hι₀.twistHomeomorph k) := by
    intro k hk
    rw [IsAnnularCollar.dehnTwistClass_def, annulusTwistHom_ofAdd] at hk
    have hpush := mk_eq_mk_of_relIsotopic_collar hι₀ hk
    have heq1 : extendFixingCollar hι₀ (hj.relTwist 1) = hι₂.twistHomeomorph 1 := by
      ext x
      by_cases hx : x ∈ Set.range ι₂
      · obtain ⟨p, rfl⟩ := hx
        change Function.extend ι₀ (fun q ↦ ι₀ ((hj.relTwist 1).1 q)) id (ι₂ p) =
          hι₂.twistHomeomorph 1 (ι₂ p)
        rw [← hι₀j p, hι₀.injective.extend_apply, IsAnnularCollar.coe_relTwist,
          hj.twistHomeomorph_apply_collar, hι₀j, hι₀j p, hι₂.twistHomeomorph_apply_collar]
      · rw [hι₂.twistHomeomorph_apply_of_notMem_range 1 hx]
        by_cases hx₀ : x ∈ Set.range ι₀
        · obtain ⟨q, rfl⟩ := hx₀
          change Function.extend ι₀ (fun r ↦ ι₀ ((hj.relTwist 1).1 r)) id (ι₀ q) = ι₀ q
          rw [hι₀.injective.extend_apply, IsAnnularCollar.coe_relTwist]
          have hq : q ∉ Set.range j := fun ⟨p, hp⟩ ↦ hx ⟨p, by rw [← hι₀j p, hp]⟩
          rw [hj.twistHomeomorph_apply_of_notMem_range 1 hq]
        · change Function.extend ι₀ (fun r ↦ ι₀ ((hj.relTwist 1).1 r)) id x = x
          rw [Function.extend_apply' _ _ _ hx₀]; rfl
    have heq2 : extendFixingCollar hι₀ (annulusTwist k) = hι₀.twistHomeomorph k := by
      ext x
      by_cases hx : x ∈ Set.range ι₀
      · obtain ⟨p, rfl⟩ := hx
        change Function.extend ι₀ (fun q ↦ ι₀ (annulusTwistHomeo k q)) id (ι₀ p) =
          hι₀.twistHomeomorph k (ι₀ p)
        rw [hι₀.injective.extend_apply, hι₀.twistHomeomorph_apply_collar]
      · change Function.extend ι₀ (fun q ↦ ι₀ (annulusTwistHomeo k q)) id x =
          hι₀.twistHomeomorph k x
        rw [Function.extend_apply' _ _ _ hx, hι₀.twistHomeomorph_apply_of_notMem_range k hx]; rfl
    rw [heq1, heq2] at hpush
    exact hpush
  rw [hmk_eq₁, hmk_eq₂]
  rcases hpm with h1 | hm1
  · exact Or.inl (hpush_eq 1 h1)
  · right
    rw [hpush_eq (-1) hm1, IsAnnularCollar.twistHomeomorph_neg, map_inv]

/-- **Collar-uniqueness for Dehn twists**: on `HyperbolicSurface g hg` (`2 ≤ g`), any two
admissible annular collars `hι₁, hι₂` whose core circles represent the same essential curve class
`α` induce equal or inverse Dehn twist mapping classes. -/
theorem dehnTwist_eq_or_inv_of_core_eq {g : ℕ} (hg : 2 ≤ g)
    {α : EssentialCurveClass (HyperbolicSurface g hg)}
    {ι₁ ι₂ : C(CompactAnnulus, HyperbolicSurface g hg)}
    (hι₁ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₁)
    (hι₂ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₂)
    (h₁ : IsEssentialSimpleClosedCurve
      (ι₁ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})))
    (h₂ : IsEssentialSimpleClosedCurve
      (ι₂ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})))
    (hα₁ : EssentialCurveClass.mk _ h₁ = α)
    (hα₂ : EssentialCurveClass.mk _ h₂ = α) :
    Homeomorph.MappingClassGroup.mk (hι₁.twistHomeomorph 1) =
        Homeomorph.MappingClassGroup.mk (hι₂.twistHomeomorph 1) ∨
      Homeomorph.MappingClassGroup.mk (hι₁.twistHomeomorph 1) =
        (Homeomorph.MappingClassGroup.mk (hι₂.twistHomeomorph 1))⁻¹ := by
  obtain ⟨δ, hδ, hφ_oe, -, hφ_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg α isClosed_empty (Set.disjoint_empty _)
  let circEquiv : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let ψ : CompactAnnulus → Circle × Set.Ioo (-δ) δ :=
    fun q ↦ (circEquiv q.1, ⟨(2 * q.2.1 - 1) * (δ / 2),
      ⟨by have := q.2.2.1; have := q.2.2.2; nlinarith,
        by have := q.2.2.1; have := q.2.2.2; nlinarith⟩⟩)
  have hψ_cont : Continuous ψ :=
    (circEquiv.continuous.comp continuous_fst).prodMk
      (continuous_induced_rng.mpr
        (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
          continuous_const).mul continuous_const))
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨θ₁, s₁⟩ ⟨θ₂, s₂⟩ h
    have h1 := circEquiv.injective (congrArg Prod.fst h)
    have h2 : (2 * s₁.1 - 1) * (δ / 2) = (2 * s₂.1 - 1) * (δ / 2) :=
      congrArg (fun q : Circle × Set.Ioo (-δ) δ ↦ q.2.1) h
    exact Prod.ext h1 (Subtype.ext (by linarith [mul_right_cancel₀ (half_pos hδ).ne' h2]))
  let ι₀ : C(CompactAnnulus, HyperbolicSurface g hg) :=
    ⟨(fun q : Circle × Set.Ioo (-δ) δ ↦
        annularCoverProj hg (geodesicRep hg α).γ (geodesicRep hg α).mem (geodesicRep hg α).ne_one
          ((annularCoverHomeo hg (geodesicRep hg α).γ (geodesicRep hg α).mem
            (geodesicRep hg α).ne_one).symm (q.1, q.2.1))) ∘ ψ,
      hφ_oe.continuous.comp hψ_cont⟩
  have hι₀_open : IsOpen (ι₀ '' annulusInterior) := by
    have hψ_int : ψ '' annulusInterior =
        Set.univ ×ˢ {t : Set.Ioo (-δ) δ | -(δ / 2) < t.1 ∧ t.1 < δ / 2} := by
      ext ⟨u, t⟩
      simp only [Set.mem_image, mem_annulusInterior_iff, Set.mem_prod, Set.mem_univ,
        Set.mem_ofPred_eq, true_and]
      constructor
      · rintro ⟨⟨θ, s⟩, ⟨hs0, hs1⟩, hq⟩
        have ht : t.1 = (2 * s.1 - 1) * (δ / 2) :=
          (congrArg (fun q : Circle × Set.Ioo (-δ) δ ↦ q.2.1) hq).symm
        rw [ht]; exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨ht1, ht2⟩
        let s_val : ℝ := (t.1 / (δ / 2) + 1) / 2
        have hs0 : 0 < s_val := by
          dsimp [s_val]
          have hlt : -(1 : ℝ) < t.1 / (δ / 2) :=
            (lt_div_iff₀ (half_pos hδ)).mpr (by linarith : (-1) * (δ / 2) < t.1)
          linarith
        have hs1 : s_val < 1 := by
          dsimp [s_val]
          have hlt : t.1 / (δ / 2) < 1 :=
            (div_lt_iff₀ (half_pos hδ)).mpr (by linarith : t.1 < 1 * (δ / 2))
          linarith
        refine ⟨(circEquiv.symm u, ⟨s_val, hs0.le, hs1.le⟩), ⟨hs0, hs1⟩,
          Prod.ext (circEquiv.apply_symm_apply u) (Subtype.ext ?_)⟩
        change (2 * ((t.1 / (δ / 2) + 1) / 2) - 1) * (δ / 2) = t.1
        field_simp [(half_pos hδ).ne']; ring
    have hcomp : (ι₀ : CompactAnnulus → HyperbolicSurface g hg) =
        (fun q : Circle × Set.Ioo (-δ) δ ↦
          annularCoverProj hg (geodesicRep hg α).γ (geodesicRep hg α).mem (geodesicRep hg α).ne_one
            ((annularCoverHomeo hg (geodesicRep hg α).γ (geodesicRep hg α).mem
              (geodesicRep hg α).ne_one).symm (q.1, q.2.1))) ∘ ψ := rfl
    rw [hcomp, Set.image_comp, hψ_int]
    exact hφ_oe.isOpenMap _
      (isOpen_univ.prod ((isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)))
  have hι₀ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₀ :=
    IsAnnularCollar.of_injective (hφ_oe.injective.comp hψ_inj) hι₀_open (Set.disjoint_empty _)
  have hc₁ := dehnTwist_eq_or_inv_of_core_eq_geodesicCollar hg hι₁ h₁ hα₁ hδ hφ_oe hφ_core hι₀
  have hc₂ := dehnTwist_eq_or_inv_of_core_eq_geodesicCollar hg hι₂ h₂ hα₂ hδ hφ_oe hφ_core hι₀
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inr (by rw [h1, h2, inv_inv])
  · exact Or.inr (by rw [h1, h2])
  · exact Or.inl (h1.trans h2.symm)

/-- **Orbit transport of Dehn twists into a subgroup**: if a subgroup `H ≤ MappingClassGroup`
contains some Dehn twist around `α` and an element `h ∈ H`, then `H` contains the Dehn twist of
every admissible annular collar whose core circle represents `h • α`. -/
theorem dehnTwist_mem_subgroup_of_orbit {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (Homeomorph.MappingClassGroup (HyperbolicSurface g hg)))
    {α : EssentialCurveClass (HyperbolicSurface g hg)}
    (hα : ∃ (ι₀ : C(CompactAnnulus, HyperbolicSurface g hg))
      (hι₀ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₀)
      (h₀ : IsEssentialSimpleClosedCurve
        (ι₀ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}))),
      EssentialCurveClass.mk _ h₀ = α ∧
      Homeomorph.MappingClassGroup.mk (hι₀.twistHomeomorph 1) ∈ H)
    {h : Homeomorph.MappingClassGroup (HyperbolicSurface g hg)} (hh : h ∈ H)
    {ι : C(CompactAnnulus, HyperbolicSurface g hg)}
    (hι : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι)
    (hcore : IsEssentialSimpleClosedCurve
      (ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})))
    (hcore_eq : EssentialCurveClass.mk _ hcore = h • α) :
    Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph 1) ∈ H := by
  obtain ⟨ι₀, hι₀, h₀, hα₀, hT₀⟩ := hα
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective _ h
  let ι₁ : C(CompactAnnulus, HyperbolicSurface g hg) :=
    (f : C(HyperbolicSurface g hg, HyperbolicSurface g hg)).comp ι₀
  have hι₁ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₁ :=
    (hι₀.comp_homeomorph f).to_empty
  have h₁_img : ι₁ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      f '' (ι₀ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})) :=
    Set.image_comp f ι₀ _
  have h₁ : IsEssentialSimpleClosedCurve
      (ι₁ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})) :=
    h₁_img ▸ h₀.image f
  have hα₁ : EssentialCurveClass.mk _ h₁ = Homeomorph.MappingClassGroup.mk f • α := by
    rw [← hα₀, EssentialCurveClass.smul_mk, EssentialCurveClass.mk_eq_mk_iff, h₁_img]
    exact IsAmbientlyIsotopicSet.refl _
  have hT₁_mem : Homeomorph.MappingClassGroup.mk (hι₁.twistHomeomorph 1) ∈ H := by
    have hconj := hι₀.conj_twistHomeomorph f 1
    have hmk : Homeomorph.MappingClassGroup.mk (hι₁.twistHomeomorph 1) =
        Homeomorph.MappingClassGroup.mk f *
          Homeomorph.MappingClassGroup.mk (hι₀.twistHomeomorph 1) *
          (Homeomorph.MappingClassGroup.mk f)⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul, hconj]
      exact congrArg Homeomorph.MappingClassGroup.mk
        (IsAnnularCollar.twistHomeomorph_congr_set hι₁ (hι₀.comp_homeomorph f) 1)
    rw [hmk]
    exact H.mul_mem (H.mul_mem hh hT₀) (H.inv_mem hh)
  rcases dehnTwist_eq_or_inv_of_core_eq hg hι hι₁ hcore h₁ hcore_eq hα₁ with heq | hinv
  · exact heq ▸ hT₁_mem
  · exact hinv ▸ H.inv_mem hT₁_mem

end CollarUniqueness

end TopologicalSpace
