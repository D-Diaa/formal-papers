module

public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Veronese Scheme Isomorphisms and Grothendieck's Projectivity Theorem for Finite-Type `Proj`

Gluing the homogeneous-localization equivalences of
`PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Veronese` across standard affine charts
constructs the canonical Veronese scheme isomorphism
`Proj(A^{(d)}) ≅ Proj(A)` over `Spec(A_0)` and `Spec(R)`. Combining this isomorphism with Veronese
degree-one generation proves Grothendieck's projectivity theorem: for any `ℕ`-graded `R`-algebra
`A` finitely generated over `A_0` (without Noetherian or degree-one generation hypotheses), every
graded piece `A_e` is a finitely generated `A_0`-module, `Proj(A)` is projective over `A_0`, and
when `A_0` is module-finite over `R`, `Proj(A)` is projective over `R`.

We also exhibit the un-reindexed quadratic polynomial subalgebra `B = ℚ[X^2] ⊆ ℚ[X]` as a finitely
generated `ℚ`-algebra with `B_1 = 0` (not generated in degree one) whose projective spectrum is
nonempty and projective over `ℚ`, and whose reindexed `2`-nd Veronese algebra is generated in
degree one.

## Main declarations

- `AlgebraicGeometry.Proj.veroneseIso`, `AlgebraicGeometry.Proj.veroneseSubmoduleIso`
- `GradedRing.instGradeZeroModule`, `GradedRing.instGradeZeroIsScalarTower`,
  `AlgebraicGeometry.Proj.finite_grade_of_finiteType`
- `AlgebraicGeometry.Proj.isProjective_toSpecZero`,
  `AlgebraicGeometry.Proj.isProjectiveOver_gradeZero`,
  `AlgebraicGeometry.Proj.isProjective_toSpecCoeff_of_finiteType_gradeZero`,
  `AlgebraicGeometry.Proj.isProjectiveOver_of_finiteType_gradeZero`,
  `AlgebraicGeometry.Proj.isProjective_toSpecCoeff`,
  `AlgebraicGeometry.Proj.isProjectiveOver_coeff`
- `AlgebraicGeometry.Proj.ratEvenPolySubalgebra`, `AlgebraicGeometry.Proj.ratEvenPolyGrading`,
  `AlgebraicGeometry.Proj.adjoin_ratEvenPolyGrading_one_ne_top`,
  `AlgebraicGeometry.Proj.isProjective_toSpecCoeff_ratEvenPolyGrading`,
  `AlgebraicGeometry.Proj.adjoin_veroneseSubmodule_ratEvenPolyGrading_two_one_eq_top`
-/

public section

open CategoryTheory DirectSum HomogeneousLocalization AlgebraicGeometry
open scoped Polynomial

universe u

/-! ### Part 3: Canonical Veronese Isomorphism of Projective Spectra -/
namespace AlgebraicGeometry.Proj
section VeroneseSchemeIso
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (d : ℕ) [NeZero d]
private structure PosElem {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) where
  (deg : ℕ) (pos : 0 < deg) (elem : B) (mem : elem ∈ ℬ deg)

private noncomputable def posElemOpenCover {B τ : Type u} [CommRing B] [SetLike τ B]
    [AddSubgroupClass τ B] (ℬ : ℕ → τ) [GradedRing ℬ] : (Proj ℬ).OpenCover where
  I₀ := PosElem ℬ
  X i := Spec ↧(Away ℬ i.elem)
  f i := awayι ℬ i.elem i.mem i.pos
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]; refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
    obtain ⟨m, hm, f, hf, hfx⟩ := x.exists_le_mem_notMem 1
    refine ⟨⟨m, hm, f, hf⟩, ?_⟩
    change x ∈ (awayι ℬ f hf hm).opensRange; rwa [opensRange_awayι]

private noncomputable def subVeroneseOpenCover : (Proj 𝒜).OpenCover where
  I₀ := PosElem (GradedRing.veroneseGrade 𝒜 d)
  X i := Spec ↧(Away 𝒜 (i.elem : A))
  f i := awayι 𝒜 (i.elem : A) ((GradedRing.mem_veroneseGrade_iff 𝒜).mp i.mem)
    (Nat.mul_pos i.pos (NeZero.pos d))
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]; refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
    obtain ⟨m, hm, f, hf, hfx⟩ := x.exists_le_mem_notMem 1
    have hfd : f ^ d ∈ 𝒜 (m * d) := by
      simpa only [smul_eq_mul, mul_comm d] using SetLike.pow_mem_graded d hf
    refine ⟨⟨m, hm, ⟨f ^ d, GradedRing.mem_veroneseSubring_of_mem_mul 𝒜 hfd⟩,
      (GradedRing.mem_veroneseGrade_iff 𝒜).mpr hfd⟩, ?_⟩
    change x ∈ (awayι 𝒜 (f ^ d) hfd (Nat.mul_pos hm (NeZero.pos d))).opensRange
    rw [opensRange_awayι, basicOpen_pow 𝒜 _ d (NeZero.pos d)]; exact hfx

private lemma veroneseInv_ring_compat {m₁ m₂ : ℕ} {g₁ g₂ : GradedRing.veroneseSubring 𝒜 d}
    (hg₁ : g₁ ∈ GradedRing.veroneseGrade 𝒜 d m₁) (hg₂ : g₂ ∈ GradedRing.veroneseGrade 𝒜 d m₂)
    (x : GradedRing.veroneseSubring 𝒜 d) (hx : x = g₁ * g₂) :
    (awayMap 𝒜 ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg₂)
      (show (x : A) = g₁ * g₂ by rw [hx, Subring.coe_mul])).comp
      (veroneseAwayRingEquiv 𝒜 d g₁ hg₁).toRingHom =
    (veroneseAwayRingEquiv 𝒜 d x (hx ▸ SetLike.mul_mem_graded hg₁ hg₂)).toRingHom.comp
      (awayMap (GradedRing.veroneseGrade 𝒜 d) hg₂ hx) := by
  apply RingHom.ext; intro z
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (GradedRing.veroneseGrade 𝒜 d) hg₁ z
  rw [RingHom.comp_apply, RingHom.comp_apply]
  change awayMap 𝒜 _ _ (veroneseAwayRingEquiv 𝒜 d g₁ hg₁ (Away.mk _ _ k a ha)) =
    veroneseAwayRingEquiv 𝒜 d x (hx ▸ SetLike.mul_mem_graded hg₁ hg₂)
      (awayMap _ _ _ (Away.mk _ _ k a ha))
  rw [veroneseAwayRingEquiv_mk, awayMap_mk, awayMap_mk, veroneseAwayRingEquiv_mk]
  apply HomogeneousLocalization.val_injective (Submonoid.powers (x : A))
  simp only [Away.val_mk, Subring.coe_mul, (GradedRing.veroneseSubring 𝒜 d).coe_pow]

private lemma veroneseHom_chart_compat {m₁ m₂ : ℕ} (hm₁ : 0 < m₁)
    {g₁ g₂ : GradedRing.veroneseSubring 𝒜 d}
    (hg₁ : g₁ ∈ GradedRing.veroneseGrade 𝒜 d m₁) (hg₂ : g₂ ∈ GradedRing.veroneseGrade 𝒜 d m₂)
    (x : GradedRing.veroneseSubring 𝒜 d) (hx : x = g₁ * g₂) :
    Spec.map (CommRingCat.ofHom (awayMap (GradedRing.veroneseGrade 𝒜 d) hg₂ hx)) ≫
      Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g₁ hg₁).symm.toRingHom) ≫
        awayι 𝒜 (g₁ : A) ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg₁)
          (Nat.mul_pos hm₁ (NeZero.pos d)) =
    Spec.map (CommRingCat.ofHom
      (veroneseAwayRingEquiv 𝒜 d x (hx ▸ SetLike.mul_mem_graded hg₁ hg₂)).symm.toRingHom) ≫
      awayι 𝒜 (x : A)
        ((GradedRing.mem_veroneseGrade_iff 𝒜).mp (hx ▸ SetLike.mul_mem_graded hg₁ hg₂))
        (Nat.mul_pos (Nat.add_pos_left hm₁ m₂) (NeZero.pos d)) := by
  have hring : (awayMap (GradedRing.veroneseGrade 𝒜 d) hg₂ hx).comp
      (veroneseAwayRingEquiv 𝒜 d g₁ hg₁).symm.toRingHom =
    (veroneseAwayRingEquiv 𝒜 d x (hx ▸ SetLike.mul_mem_graded hg₁ hg₂)).symm.toRingHom.comp
      (awayMap 𝒜 ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg₂)
        (show (x : A) = g₁ * g₂ by rw [hx, Subring.coe_mul])) := RingHom.ext fun z ↦
    (veroneseAwayRingEquiv 𝒜 d x (hx ▸ SetLike.mul_mem_graded hg₁ hg₂)).injective <| by
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply] using (RingHom.congr_fun
          (veroneseInv_ring_compat 𝒜 d hg₁ hg₂ x hx)
          ((veroneseAwayRingEquiv 𝒜 d g₁ hg₁).symm z)).symm
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hring, CommRingCat.ofHom_comp,
    Spec.map_comp_assoc, SpecMap_awayMap_awayι]
  congr 2; exact (Nat.add_mul m₁ m₂ d).symm

private lemma veroneseInv_chart_compat {m₁ m₂ : ℕ} (hm₁ : 0 < m₁)
    {g₁ g₂ : GradedRing.veroneseSubring 𝒜 d}
    (hg₁ : g₁ ∈ GradedRing.veroneseGrade 𝒜 d m₁) (hg₂ : g₂ ∈ GradedRing.veroneseGrade 𝒜 d m₂)
    (x : GradedRing.veroneseSubring 𝒜 d) (hx : x = g₁ * g₂) :
    Spec.map (CommRingCat.ofHom (awayMap 𝒜 ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg₂)
        (show (x : A) = g₁ * g₂ by rw [hx, Subring.coe_mul]))) ≫
      Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g₁ hg₁).toRingHom) ≫
        awayι (GradedRing.veroneseGrade 𝒜 d) g₁ hg₁ hm₁ =
    Spec.map (CommRingCat.ofHom
      (veroneseAwayRingEquiv 𝒜 d x (hx ▸ SetLike.mul_mem_graded hg₁ hg₂)).toRingHom) ≫
      awayι (GradedRing.veroneseGrade 𝒜 d) x (hx ▸ SetLike.mul_mem_graded hg₁ hg₂)
        (Nat.add_pos_left hm₁ m₂) := by
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, veroneseInv_ring_compat 𝒜 d hg₁ hg₂ x hx,
    CommRingCat.ofHom_comp, Spec.map_comp_assoc, SpecMap_awayMap_awayι]

private noncomputable def veroneseHom : Proj (GradedRing.veroneseGrade 𝒜 d) ⟶ Proj 𝒜 := by
  refine (posElemOpenCover (GradedRing.veroneseGrade 𝒜 d)).glueMorphisms
    (fun i ↦ Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d i.elem i.mem).symm.toRingHom) ≫
      awayι 𝒜 (i.elem : A) ((GradedRing.mem_veroneseGrade_iff 𝒜).mp i.mem)
        (Nat.mul_pos i.pos (NeZero.pos d))) fun ⟨m₁, hm₁, g₁, hg₁⟩ ⟨m₂, hm₂, g₂, hg₂⟩ ↦ ?_
  change Limits.pullback.fst (awayι (GradedRing.veroneseGrade 𝒜 d) g₁ hg₁ hm₁)
      (awayι (GradedRing.veroneseGrade 𝒜 d) g₂ hg₂ hm₂) ≫
      (Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g₁ hg₁).symm.toRingHom) ≫
        awayι 𝒜 (g₁ : A) _ _) =
    Limits.pullback.snd (awayι (GradedRing.veroneseGrade 𝒜 d) g₁ hg₁ hm₁)
      (awayι (GradedRing.veroneseGrade 𝒜 d) g₂ hg₂ hm₂) ≫
      (Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g₂ hg₂).symm.toRingHom) ≫
        awayι 𝒜 (g₂ : A) _ _)
  rw [← cancel_epi (pullbackAwayιIso (GradedRing.veroneseGrade 𝒜 d) hg₁ hm₁ hg₂ hm₂ rfl).inv,
    pullbackAwayιIso_inv_fst_assoc, pullbackAwayιIso_inv_snd_assoc,
    veroneseHom_chart_compat 𝒜 d hm₁ hg₁ hg₂ (g₁ * g₂) rfl,
    veroneseHom_chart_compat 𝒜 d hm₂ hg₂ hg₁ (g₁ * g₂) (mul_comm _ _)]
  congr 2
  · rw [veroneseAwayRingEquiv_congr_deg 𝒜 d (g₁ * g₂)]
  · exact congrArg (· * d) (add_comm m₁ m₂)

private noncomputable def veroneseInv : Proj 𝒜 ⟶ Proj (GradedRing.veroneseGrade 𝒜 d) := by
  refine (subVeroneseOpenCover 𝒜 d).glueMorphisms
    (fun i ↦ Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d i.elem i.mem).toRingHom) ≫
      awayι (GradedRing.veroneseGrade 𝒜 d) i.elem i.mem i.pos)
    fun ⟨m₁, hm₁, g₁, hg₁⟩ ⟨m₂, hm₂, g₂, hg₂⟩ ↦ ?_
  change Limits.pullback.fst (awayι 𝒜 (g₁ : A) _ _) (awayι 𝒜 (g₂ : A) _ _) ≫
      (Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g₁ hg₁).toRingHom) ≫
        awayι (GradedRing.veroneseGrade 𝒜 d) g₁ hg₁ hm₁) =
    Limits.pullback.snd (awayι 𝒜 (g₁ : A) _ _) (awayι 𝒜 (g₂ : A) _ _) ≫
      (Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g₂ hg₂).toRingHom) ≫
        awayι (GradedRing.veroneseGrade 𝒜 d) g₂ hg₂ hm₂)
  rw [← cancel_epi (pullbackAwayιIso 𝒜
    ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg₁) (Nat.mul_pos hm₁ (NeZero.pos d))
    ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg₂) (Nat.mul_pos hm₂ (NeZero.pos d))
    (show ((g₁ * g₂ : GradedRing.veroneseSubring 𝒜 d) : A) = (g₁ : A) * (g₂ : A) from rfl)).inv,
    pullbackAwayιIso_inv_fst_assoc, pullbackAwayιIso_inv_snd_assoc,
    veroneseInv_chart_compat 𝒜 d hm₁ hg₁ hg₂ (g₁ * g₂) rfl,
    veroneseInv_chart_compat 𝒜 d hm₂ hg₂ hg₁ (g₁ * g₂) (mul_comm _ _)]
  congr 2
  · rw [veroneseAwayRingEquiv_congr_deg 𝒜 d (g₁ * g₂)]
  · exact add_comm m₁ m₂

private lemma awayι_comp_veroneseHom {m : ℕ} (hm : 0 < m)
    (g : GradedRing.veroneseSubring 𝒜 d) (hg : g ∈ GradedRing.veroneseGrade 𝒜 d m) :
    awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm ≫ veroneseHom 𝒜 d =
      Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g hg).symm.toRingHom) ≫
        awayι 𝒜 (g : A) ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg)
          (Nat.mul_pos hm (NeZero.pos d)) :=
  (posElemOpenCover (GradedRing.veroneseGrade 𝒜 d)).ι_glueMorphisms _ _ ⟨m, hm, g, hg⟩

private lemma awayι_comp_veroneseInv {m : ℕ} (hm : 0 < m)
    (g : GradedRing.veroneseSubring 𝒜 d) (hg : g ∈ GradedRing.veroneseGrade 𝒜 d m) :
    awayι 𝒜 (g : A) ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg)
        (Nat.mul_pos hm (NeZero.pos d)) ≫ veroneseInv 𝒜 d =
      Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g hg).toRingHom) ≫
        awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm :=
  (subVeroneseOpenCover 𝒜 d).ι_glueMorphisms _ _ ⟨m, hm, g, hg⟩

/-- Canonical Veronese scheme isomorphism `Υ_d : Proj(A^{(d)}) ≅ Proj(A)` (`[NeZero d]`). -/
noncomputable def veroneseIso : Proj (GradedRing.veroneseGrade 𝒜 d) ≅ Proj 𝒜 where
  hom := veroneseHom 𝒜 d
  inv := veroneseInv 𝒜 d
  hom_inv_id := (posElemOpenCover (GradedRing.veroneseGrade 𝒜 d)).hom_ext _ _
    fun ⟨m, hm, g, hg⟩ ↦ by
      change awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm ≫ _ =
        awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm ≫ _
      rw [reassoc_of% (awayι_comp_veroneseHom 𝒜 d hm g hg), awayι_comp_veroneseInv 𝒜 d hm g hg,
        ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, Category.comp_id,
        show (veroneseAwayRingEquiv 𝒜 d g hg).symm.toRingHom.comp
          (veroneseAwayRingEquiv 𝒜 d g hg).toRingHom = RingHom.id _ from
          RingHom.ext (veroneseAwayRingEquiv 𝒜 d g hg).symm_apply_apply,
        CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  inv_hom_id := (subVeroneseOpenCover 𝒜 d).hom_ext _ _ fun ⟨m, hm, g, hg⟩ ↦ by
    change awayι 𝒜 (g : A) _ _ ≫ _ = awayι 𝒜 (g : A) _ _ ≫ _
    rw [reassoc_of% (awayι_comp_veroneseInv 𝒜 d hm g hg), awayι_comp_veroneseHom 𝒜 d hm g hg,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, Category.comp_id,
      show (veroneseAwayRingEquiv 𝒜 d g hg).toRingHom.comp
        (veroneseAwayRingEquiv 𝒜 d g hg).symm.toRingHom = RingHom.id _ from
        RingHom.ext (veroneseAwayRingEquiv 𝒜 d g hg).apply_symm_apply,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- Compatibility of `veroneseIso.hom` with standard Veronese chart immersions `awayι`. -/
@[reassoc (attr := simp)] theorem awayι_veroneseIso_hom {m : ℕ} (hm : 0 < m)
    (g : GradedRing.veroneseSubring 𝒜 d) (hg : g ∈ GradedRing.veroneseGrade 𝒜 d m) :
    awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm ≫ (veroneseIso 𝒜 d).hom =
      Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g hg).symm.toRingHom) ≫
        awayι 𝒜 (g : A) ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg)
          (Nat.mul_pos hm (NeZero.pos d)) := awayι_comp_veroneseHom 𝒜 d hm g hg

/-- Compatibility of `veroneseIso.inv` with standard Veronese chart immersions `awayι`. -/
@[reassoc (attr := simp)] theorem awayι_veroneseIso_inv {m : ℕ} (hm : 0 < m)
    (g : GradedRing.veroneseSubring 𝒜 d) (hg : g ∈ GradedRing.veroneseGrade 𝒜 d m) :
    awayι 𝒜 (g : A) ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg)
        (Nat.mul_pos hm (NeZero.pos d)) ≫ (veroneseIso 𝒜 d).inv =
      Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g hg).toRingHom) ≫
        awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm := awayι_comp_veroneseInv 𝒜 d hm g hg

/-- Underlying point action of `(veroneseIso 𝒜 d).hom` agrees with `veroneseHomeomorph 𝒜 d`. -/
@[simp, grind =] theorem veroneseIso_hom_apply (q : Proj (GradedRing.veroneseGrade 𝒜 d)) :
    (veroneseIso 𝒜 d).hom q = ProjectiveSpectrum.veroneseHomeomorph 𝒜 d q := by
  obtain ⟨m, hm, g, hg, hgq⟩ := q.exists_le_mem_notMem 1
  obtain ⟨z, rfl⟩ : q ∈ (awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm).opensRange := by
    rw [opensRange_awayι]; exact hgq
  apply ProjectiveSpectrum.ext_of_mem_pos; intro n hn s hs
  have hsd : s ^ d ∈ 𝒜 (n * d) := by
    simpa only [smul_eq_mul, mul_comm d] using SetLike.pow_mem_graded d hs
  let sV : GradedRing.veroneseSubring 𝒜 d :=
    ⟨s ^ d, GradedRing.mem_veroneseSubring_of_mem_mul 𝒜 hsd⟩
  have hsV : sV ∈ GradedRing.veroneseGrade 𝒜 d n := (GradedRing.mem_veroneseGrade_iff 𝒜).mpr hsd
  let y : ProjectiveSpectrum 𝒜 :=
    (veroneseIso 𝒜 d).hom (awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm z)
  let qz : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d) :=
    awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm z
  have hpow_lhs : s ∈ y.asHomogeneousIdeal ↔ s ^ d ∈ y.asHomogeneousIdeal :=
    (y.isPrime.pow_mem_iff_mem d (NeZero.pos d)).symm
  change s ∈ y.asHomogeneousIdeal ↔
    s ∈ (ProjectiveSpectrum.veroneseHomeomorph 𝒜 d qz).asHomogeneousIdeal
  rw [hpow_lhs, ProjectiveSpectrum.veroneseHomeomorph_apply,
    ProjectiveSpectrum.mem_veroneseLift_iff_of_mem 𝒜 d qz hs, ← not_iff_not]
  change (awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm ≫ (veroneseIso 𝒜 d).hom) z ∈
      basicOpen 𝒜 (sV : A) ↔
    awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm z ∈ basicOpen (GradedRing.veroneseGrade 𝒜 d) sV
  rw [awayι_veroneseIso_hom 𝒜 d hm g hg]
  have hmem₁ : awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm z ∈
      basicOpen (GradedRing.veroneseGrade 𝒜 d) sV ↔
      z ∈ (PrimeSpectrum.basicOpen (Away.isLocalizationElem hg hsV) :
        (Spec ↧(Away (GradedRing.veroneseGrade 𝒜 d) g)).Opens) := by
    rw [← Scheme.Hom.mem_preimage,
      awayι_preimage_basicOpen (GradedRing.veroneseGrade 𝒜 d) hg hm hsV hn]; rfl
  have hmem₂ : (Spec.map (CommRingCat.ofHom (veroneseAwayRingEquiv 𝒜 d g hg).symm.toRingHom) ≫
      awayι 𝒜 (g : A) ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg)
        (Nat.mul_pos hm (NeZero.pos d))) z ∈ basicOpen 𝒜 (sV : A) ↔
      z ∈ (PrimeSpectrum.basicOpen ((veroneseAwayRingEquiv 𝒜 d g hg).symm
        (Away.isLocalizationElem ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg)
          ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hsV))) :
        (Spec ↧(Away (GradedRing.veroneseGrade 𝒜 d) g)).Opens) := by
    rw [← Scheme.Hom.mem_preimage, Scheme.Hom.comp_preimage,
      awayι_preimage_basicOpen 𝒜 ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg)
        (Nat.mul_pos hm (NeZero.pos d)) ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hsV)
        (Nat.mul_pos hn (NeZero.pos d)), SpecMap_preimage_basicOpen]; rfl
  have helem : (veroneseAwayRingEquiv 𝒜 d g hg).symm
      (Away.isLocalizationElem ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg)
        ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hsV)) = (Away.isLocalizationElem hg hsV) ^ d :=
    (veroneseAwayRingEquiv 𝒜 d g hg).injective <| by
      rw [RingEquiv.apply_symm_apply, map_pow, veroneseAwayRingEquiv_mk]
      apply HomogeneousLocalization.val_injective (Submonoid.powers (g : A))
      rw [Away.val_mk, HomogeneousLocalization.val_pow, Away.val_mk, Localization.mk_pow]
      simp only [(GradedRing.veroneseSubring 𝒜 d).coe_pow, ← pow_mul]
      exact congrArg₂ Localization.mk rfl
        (Subtype.ext (by dsimp only [SubmonoidClass.coe_pow]; rw [← pow_mul, mul_comm n d]))
  rw [hmem₂, hmem₁, helem, PrimeSpectrum.basicOpen_pow _ d (NeZero.pos d)]

/-- Point action of `(veroneseIso 𝒜 d).inv` agrees with `(veroneseHomeomorph 𝒜 d).symm`. -/
@[simp, grind =] theorem veroneseIso_inv_apply (p : Proj 𝒜) :
    (veroneseIso 𝒜 d).inv p = (ProjectiveSpectrum.veroneseHomeomorph 𝒜 d).symm p := by
  apply (ProjectiveSpectrum.veroneseHomeomorph 𝒜 d).injective
  refine (veroneseIso_hom_apply 𝒜 d ((veroneseIso 𝒜 d).inv p)).symm.trans (Eq.trans ?_
    ((ProjectiveSpectrum.veroneseHomeomorph 𝒜 d).apply_symm_apply p).symm)
  change ((veroneseIso 𝒜 d).inv ≫ (veroneseIso 𝒜 d).hom) p = p; rw [Iso.inv_hom_id]; rfl

@[simp] theorem veroneseIso_hom_preimage_basicOpen (m : ℕ) (f : 𝒜 m) :
    (veroneseIso 𝒜 d).hom ⁻¹ᵁ basicOpen 𝒜 (f : A) =
      basicOpen (GradedRing.veroneseGrade 𝒜 d)
        ⟨(f : A) ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 f.2⟩ := by
  refine TopologicalSpace.Opens.ext (Set.ext fun q ↦ ?_)
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, SetLike.mem_coe, mem_basicOpen, mem_basicOpen]
  have h : (veroneseIso 𝒜 d).hom q = ProjectiveSpectrum.veroneseLift 𝒜 d q :=
    (veroneseIso_hom_apply 𝒜 d q).trans (ProjectiveSpectrum.veroneseHomeomorph_apply 𝒜 d q)
  exact not_congr ((Eq.to_iff (congrArg ((f : A) ∈ ·.asHomogeneousIdeal) h)).trans
    (ProjectiveSpectrum.mem_veroneseLift_iff_of_mem 𝒜 d q f.2))

@[simp] theorem veroneseIso_inv_preimage_basicOpen (g : GradedRing.veroneseSubring 𝒜 d) :
    (veroneseIso 𝒜 d).inv ⁻¹ᵁ basicOpen (GradedRing.veroneseGrade 𝒜 d) g =
      basicOpen 𝒜 (g : A) := by
  refine TopologicalSpace.Opens.ext (Set.ext fun p ↦ ?_)
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, SetLike.mem_coe, mem_basicOpen, mem_basicOpen]
  have h : (veroneseIso 𝒜 d).inv p = ProjectiveSpectrum.veroneseContract 𝒜 d p :=
    (veroneseIso_inv_apply 𝒜 d p).trans (ProjectiveSpectrum.veroneseHomeomorph_symm_apply 𝒜 d p)
  exact not_congr ((Eq.to_iff (congrArg (g ∈ ·.asHomogeneousIdeal) h)).trans
    (ProjectiveSpectrum.mem_veroneseContract_iff 𝒜 d p g))

/-- `(veroneseIso 𝒜 d).hom` commutes with `toSpecZero` along `veroneseZeroRingEquiv`. -/
@[reassoc (attr := simp)] theorem veroneseIso_hom_toSpecZero :
    (veroneseIso 𝒜 d).hom ≫ toSpecZero 𝒜 =
      toSpecZero (GradedRing.veroneseGrade 𝒜 d) ≫
        Spec.map (CommRingCat.ofHom (GradedRing.veroneseZeroRingEquiv 𝒜 d).symm.toRingHom) := by
  refine (posElemOpenCover (GradedRing.veroneseGrade 𝒜 d)).hom_ext _ _ fun ⟨m, hm, g, hg⟩ ↦ ?_
  change awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm ≫ _ =
    awayι (GradedRing.veroneseGrade 𝒜 d) g hg hm ≫ _
  rw [awayι_veroneseIso_hom_assoc 𝒜 d hm g hg, awayι_toSpecZero, awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2; apply RingHom.ext; intro r; refine (veroneseAwayRingEquiv 𝒜 d g hg).injective ?_
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply] using (veroneseAwayRingEquiv_fromZeroRingHom 𝒜 d g hg
      ((GradedRing.veroneseZeroRingEquiv 𝒜 d).symm r)).symm
end VeroneseSchemeIso
section VeroneseAlgebraIso
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d : ℕ)
private def veroneseGradeToSubmoduleHom :
    GradedRing.veroneseGrade 𝒜 d →+*ᵍ GradedAlgebra.veroneseSubmodule 𝒜 d :=
  { toFun := fun x ↦ ⟨(x : A), (GradedAlgebra.mem_veroneseSubalgebra_iff 𝒜).mpr
      ((GradedRing.mem_veroneseSubring_iff 𝒜).mp x.2)⟩
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
    map_mem := fun hx ↦ (GradedAlgebra.mem_veroneseSubmodule_iff 𝒜).mpr
      ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hx) }

private def veroneseSubmoduleToGradeHom :
    GradedAlgebra.veroneseSubmodule 𝒜 d →+*ᵍ GradedRing.veroneseGrade 𝒜 d :=
  { toFun := fun x ↦ ⟨(x : A), (GradedRing.mem_veroneseSubring_iff 𝒜).mpr
      ((GradedAlgebra.mem_veroneseSubalgebra_iff 𝒜).mp x.2)⟩
    map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
    map_mem := fun hx ↦ (GradedRing.mem_veroneseGrade_iff 𝒜).mpr
      ((GradedAlgebra.mem_veroneseSubmodule_iff 𝒜).mp hx) }

private lemma veroneseSubmodule_leftInv :
    Function.LeftInverse (veroneseSubmoduleToGradeHom 𝒜 d) (veroneseGradeToSubmoduleHom 𝒜 d) :=
  fun _ ↦ rfl

private lemma veroneseSubmodule_rightInv :
    Function.RightInverse (veroneseSubmoduleToGradeHom 𝒜 d) (veroneseGradeToSubmoduleHom 𝒜 d) :=
  fun _ ↦ rfl
section NeZero
variable [NeZero d]
/-- Canonical `R`-algebraic Veronese scheme isomorphism `Proj(A^{(d)}) ≅ Proj(A)` (`[NeZero d]`). -/
noncomputable def veroneseSubmoduleIso : Proj (GradedAlgebra.veroneseSubmodule 𝒜 d) ≅ Proj 𝒜 :=
  mapIso (veroneseGradeToSubmoduleHom 𝒜 d) (veroneseSubmoduleToGradeHom 𝒜 d)
    (veroneseSubmodule_rightInv 𝒜 d) (veroneseSubmodule_leftInv 𝒜 d) ≪≫ veroneseIso 𝒜 d

/-- `veroneseSubmoduleIso.hom` commutes with `Proj.toSpecZero` via `veroneseZeroAlgEquiv`. -/
@[reassoc (attr := simp)] theorem veroneseSubmoduleIso_hom_toSpecZero :
    (veroneseSubmoduleIso 𝒜 d).hom ≫ toSpecZero 𝒜 =
      toSpecZero (GradedAlgebra.veroneseSubmodule 𝒜 d) ≫
        Spec.map (CommRingCat.ofHom
          (GradedAlgebra.veroneseZeroAlgEquiv 𝒜 d).symm.toRingEquiv.toRingHom) := by
  have hdef : (veroneseSubmoduleIso 𝒜 d).hom =
      (mapIso (veroneseGradeToSubmoduleHom 𝒜 d) (veroneseSubmoduleToGradeHom 𝒜 d)
        (veroneseSubmodule_rightInv 𝒜 d) (veroneseSubmodule_leftInv 𝒜 d)).hom ≫
        (veroneseIso 𝒜 d).hom := rfl
  rw [hdef, Category.assoc, veroneseIso_hom_toSpecZero, mapIso_hom, map_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3; apply RingHom.ext; intro r; apply Subtype.ext; apply Subtype.ext
  simp [veroneseGradeToSubmoduleHom]

/-- `veroneseSubmoduleIso.hom` commutes with `toSpecCoeff`. -/
@[reassoc (attr := simp)] theorem veroneseSubmoduleIso_hom_toSpecCoeff :
    (veroneseSubmoduleIso 𝒜 d).hom ≫ toSpecCoeff 𝒜 =
      toSpecCoeff (GradedAlgebra.veroneseSubmodule 𝒜 d) := by
  rw [toSpecCoeff_def, veroneseSubmoduleIso_hom_toSpecZero_assoc, toSpecCoeff_def,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3; apply RingHom.ext; intro r; apply Subtype.ext; apply Subtype.ext
  simp [Algebra.algebraMap_eq_smul_one]

/-- `veroneseSubmoduleIso.inv` commutes with `toSpecCoeff`. -/
@[reassoc (attr := simp)] theorem veroneseSubmoduleIso_inv_toSpecCoeff :
    (veroneseSubmoduleIso 𝒜 d).inv ≫ toSpecCoeff (GradedAlgebra.veroneseSubmodule 𝒜 d) =
      toSpecCoeff 𝒜 := by rw [Iso.inv_comp_eq, veroneseSubmoduleIso_hom_toSpecCoeff]
end NeZero
end VeroneseAlgebraIso
end AlgebraicGeometry.Proj
/-! ### Part 4: Grothendieck's Projectivity Theorem for Finite-Type Graded Algebras -/
namespace GradedRing
/-- Canonical `𝒜 0`-module structure on each homogeneous component `𝒜 e`. -/
instance instGradeZeroModule {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] (e : ℕ) : Module (𝒜 0) (𝒜 e) where
  smul c x := ⟨(c : A) * (x : A), by simpa only [zero_add] using SetLike.mul_mem_graded c.2 x.2⟩
  one_smul x := Subtype.ext (one_mul (x : A)); mul_smul _ _ _ := Subtype.ext (mul_assoc _ _ _)
  smul_zero _ := Subtype.ext (mul_zero _); smul_add _ _ _ := Subtype.ext (mul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_mul _ _ _); zero_smul _ := Subtype.ext (zero_mul _)

@[simp] theorem coe_gradeZero_smul {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {e : ℕ} (c : 𝒜 0) (x : 𝒜 e) :
    ((c • x : 𝒜 e) : A) = (c : A) * (x : A) := (rfl)

/-- Scalar-tower compatibility `IsScalarTower R (𝒜 0) (𝒜 e)` for an `ℕ`-graded `R`-algebra. -/
instance instGradeZeroIsScalarTower {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] (e : ℕ) : IsScalarTower R (𝒜 0) (𝒜 e) :=
  ⟨fun r c x ↦ Subtype.ext <| by
    change ((r • c : 𝒜 0) : A) * (x : A) = r • ((c : A) * (x : A))
    rw [Submodule.coe_smul, smul_mul_assoc]⟩
end GradedRing
namespace AlgebraicGeometry.Proj
section FiniteTypeProjective
/-- Every grade `𝒜 e` (`e : ℕ`) of an `𝒜 0`-finite-type graded `R`-algebra is `𝒜 0`-finite. -/
theorem finite_grade_of_finiteType {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [Algebra.FiniteType (𝒜 0) A] (e : ℕ) :
    Module.Finite (𝒜 0) (𝒜 e) := by
  classical
  obtain ⟨s, hs, hpos⟩ := TauCeti.GradedAlgebra.exists_finset_adjoin_eq_top_and_mem_grade_ne_zero 𝒜
  choose! deg hdeg0 hdeg using hpos
  let exps : Finset (s → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (e + 1)
  let F (c : exps) : 𝒜 e :=
    if hc : ∑ x : s, c.1 x • deg x = e then
      ⟨∏ x : s, (x : A) ^ c.1 x, hc ▸ SetLike.prod_pow_mem_graded 𝒜
        (fun x : s ↦ deg x) (fun x : s ↦ (x : A)) c.1 fun x _ ↦ hdeg x x.2⟩
    else 0
  refine ⟨⟨exps.attach.image F, le_antisymm le_top fun z htop ↦ ?_⟩⟩
  clear htop; rcases z with ⟨y, hy⟩
  have hy_span : y ∈ Subalgebra.toSubmodule (Algebra.adjoin (𝒜 0) (s : Set A)) := by simp [hs]
  rw [Algebra.adjoin_eq_span] at hy_span
  have hproj : (⟨(decompose 𝒜 y e : A), (decompose 𝒜 y e).2⟩ : 𝒜 e) = ⟨y, hy⟩ :=
    Subtype.ext (decompose_of_mem_same 𝒜 hy)
  rw [← hproj]; clear hy hproj
  induction hy_span using Submodule.span_induction with
  | mem μ hμ =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_multiset_of_mem_closure hμ
    have hprod : l.prod = ∏ x : s, (x : A) ^ l.count (x : A) := by
      rw [Finset.prod_multiset_count_of_subset l s fun x hx ↦ hl x (Multiset.mem_toFinset.mp hx),
        ← Finset.prod_coe_sort]
    have hmem : l.prod ∈ 𝒜 (∑ x : s, l.count (x : A) • deg x) :=
      hprod ▸ SetLike.prod_pow_mem_graded 𝒜 (fun x : s ↦ deg x) (fun x : s ↦ (x : A))
        (fun x : s ↦ l.count (x : A)) fun x _ ↦ hdeg x x.2
    by_cases hsum : ∑ x : s, l.count (x : A) • deg x = e
    · let c0 : s → ℕ := fun x ↦ l.count (x : A)
      have hc0 : c0 ∈ exps := Fintype.mem_piFinset.mpr fun x ↦ Finset.mem_range.mpr <|
        Nat.lt_succ_of_le <| le_trans (by
          simpa using Nat.mul_le_mul_left (c0 x) (Nat.pos_of_ne_zero (hdeg0 x x.2)))
          (hsum ▸ Finset.single_le_sum (fun i _ ↦ Nat.zero_le (c0 i • deg i)) (Finset.mem_univ x))
      have hF : F ⟨c0, hc0⟩ = ⟨(decompose 𝒜 l.prod e : A), (decompose 𝒜 l.prod e).2⟩ :=
        Subtype.ext <| by
          dsimp only [F]; rw [dite_eq_left_of_eq_true (eq_true hsum),
            decompose_of_mem_same 𝒜 (hsum ▸ hmem), hprod]
      exact hF ▸ Submodule.subset_span (Finset.mem_image_of_mem F (Finset.mem_attach _ ⟨c0, hc0⟩))
    · rw [show (⟨(decompose 𝒜 l.prod e : A), _⟩ : 𝒜 e) = 0 from
        Subtype.ext (decompose_of_mem_ne 𝒜 hmem hsum)]; exact zero_mem _
  | zero =>
    rw [show (⟨(decompose 𝒜 (0 : A) e : A), _⟩ : 𝒜 e) = 0 from Subtype.ext (by simp)]
    exact zero_mem _
  | add u v _ _ hu hv =>
    have hadd : (⟨(decompose 𝒜 (u + v) e : A), (decompose 𝒜 (u + v) e).2⟩ : 𝒜 e) =
        ⟨(decompose 𝒜 u e : A), (decompose 𝒜 u e).2⟩ +
          ⟨(decompose 𝒜 v e : A), (decompose 𝒜 v e).2⟩ := Subtype.ext <| by
      rw [← GradedRing.proj_apply, map_add, GradedRing.proj_apply, GradedRing.proj_apply]; rfl
    exact hadd ▸ add_mem hu hv
  | smul c x _ hx =>
    have hsmul : (⟨(decompose 𝒜 (c • x) e : A), (decompose 𝒜 (c • x) e).2⟩ : 𝒜 e) =
        c • ⟨(decompose 𝒜 x e : A), (decompose 𝒜 x e).2⟩ := Subtype.ext <| by
      rw [Algebra.smul_def, SetLike.GradeZero.algebraMap_apply,
        coe_decompose_mul_of_left_mem_zero 𝒜 c.2]; rfl
    exact hsmul ▸ Submodule.smul_mem _ c hx

private lemma pow_grade_subset_adjoin_veroneseOne {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (e : ℕ) :
    ∀ {m : ℕ}, 0 < m → ∀ x : A, x ∈ 𝒜 e ^ m →
      ∃ b : GradedAlgebra.veroneseSubalgebra 𝒜 e,
        (b : A) = x ∧ b ∈ GradedAlgebra.veroneseSubmodule 𝒜 e m ∧
        b ∈ Algebra.adjoin R
          (Set.range fun y : GradedAlgebra.veroneseSubmodule 𝒜 e 1 ↦
            (y : GradedAlgebra.veroneseSubalgebra 𝒜 e)) := by
  intro m hm; induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · intro x hx; rw [pow_one] at hx
      have hx1 : x ∈ 𝒜 (1 * e) := by simpa only [one_mul] using hx
      let b : GradedAlgebra.veroneseSubalgebra 𝒜 e :=
        ⟨x, GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul 𝒜 hx1⟩
      have hb1 : b ∈ GradedAlgebra.veroneseSubmodule 𝒜 e 1 :=
        (GradedAlgebra.mem_veroneseSubmodule_iff 𝒜).mpr hx1
      exact ⟨b, rfl, hb1, Algebra.subset_adjoin ⟨⟨b, hb1⟩, rfl⟩⟩
    · intro x hx; rw [pow_succ'] at hx
      refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_) (fun _ _ ↦ ?_)
      · obtain ⟨bv, rfl, hbv_mem, hbv_adj⟩ := ih (Nat.pos_of_ne_zero hm0) v hv
        have hu1 : u ∈ 𝒜 (1 * e) := by simpa only [one_mul] using hu
        let b1 : GradedAlgebra.veroneseSubalgebra 𝒜 e :=
          ⟨u, GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul 𝒜 hu1⟩
        have hb1 : b1 ∈ GradedAlgebra.veroneseSubmodule 𝒜 e 1 :=
          (GradedAlgebra.mem_veroneseSubmodule_iff 𝒜).mpr hu1
        refine ⟨b1 * bv, rfl, ?_, mul_mem (Algebra.subset_adjoin ⟨⟨b1, hb1⟩, rfl⟩) hbv_adj⟩
        simpa only [add_comm 1 m] using SetLike.mul_mem_graded (i := 1) (j := m) hb1 hbv_mem
      · rintro ⟨b₁, rfl, hb₁_mem, hb₁_adj⟩ ⟨b₂, rfl, hb₂_mem, hb₂_adj⟩
        exact ⟨b₁ + b₂, rfl, add_mem hb₁_mem hb₂_mem, add_mem hb₁_adj hb₂_adj⟩

/-- Grothendieck's projectivity theorem over `R` for `[Algebra.FiniteType (𝒜 0) A]`. -/
theorem isProjective_toSpecCoeff_of_finiteType_gradeZero {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [Algebra.FiniteType (𝒜 0) A]
    [Module.Finite R (𝒜 0)] : IsProjective (toSpecCoeff 𝒜) := by
  obtain ⟨e, he, hpow⟩ := TauCeti.GradedAlgebra.exists_grade_mul_eq_pow 𝒜
  let _ : NeZero e := ⟨he.ne'⟩
  have : Module.Finite (𝒜 0) (𝒜 e) := finite_grade_of_finiteType 𝒜 e
  have : Module.Finite R (𝒜 e) := Module.Finite.trans (𝒜 0) (𝒜 e)
  let ℬ := GradedAlgebra.veroneseSubmodule 𝒜 e
  let φ : 𝒜 e →ₗ[R] ℬ 1 := (GradedAlgebra.veroneseOneLinearEquiv 𝒜 e).symm.toLinearMap
  have hgen : ∀ m, 0 < m → (ℬ m : Set (GradedAlgebra.veroneseSubalgebra 𝒜 e)) ⊆
      Algebra.adjoin R
        (Set.range fun z : 𝒜 e ↦ (φ z : GradedAlgebra.veroneseSubalgebra 𝒜 e)) := by
    intro m hm b hb
    have hbA : (b : A) ∈ 𝒜 e ^ m := by
      rw [← hpow dvd_rfl hm.ne']; exact (GradedAlgebra.mem_veroneseSubmodule_iff 𝒜).mp hb
    obtain ⟨b', hb'_eq, _, hb'_adj⟩ := pow_grade_subset_adjoin_veroneseOne 𝒜 e hm (b : A) hbA
    have hrange : (Set.range fun z : 𝒜 e ↦ (φ z : GradedAlgebra.veroneseSubalgebra 𝒜 e)) =
        Set.range fun y : ℬ 1 ↦ (y : GradedAlgebra.veroneseSubalgebra 𝒜 e) := by
      ext x; exact ⟨by rintro ⟨z, rfl⟩; exact ⟨φ z, rfl⟩, by
        rintro ⟨y, rfl⟩; exact ⟨GradedAlgebra.veroneseOneLinearEquiv 𝒜 e y,
          congrArg Subtype.val ((GradedAlgebra.veroneseOneLinearEquiv 𝒜 e).symm_apply_apply y)⟩⟩
    rw [hrange]; exact Subtype.ext hb'_eq.symm ▸ hb'_adj
  let ιSym : Proj ℬ ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (𝒜 e)) :=
    map (SymmetricAlgebra.gradedLift R ℬ φ)
      (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun m hm ↦
        (hgen m hm).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R ℬ φ))
  have : IsClosedImmersion ιSym := isClosedImmersion_map_gradedLift ℬ hgen
  rw [isProjective_iff_exists_proj_symmetricAlgebra]
  refine ⟨𝒜 e, inferInstance, inferInstance, inferInstance,
    (veroneseSubmoduleIso 𝒜 e).inv ≫ ιSym, inferInstance, ?_⟩
  have hcomp : ιSym ≫ TauCeti.SymmetricAlgebra.projToSpec R (𝒜 e) = toSpecCoeff ℬ := by
    rw [← toSpecCoeff_homogeneousSubmodule]
    exact map_toSpecCoeff _ _ _ fun r ↦
      SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap R ℬ φ r
  rw [Category.assoc, hcomp, veroneseSubmoduleIso_inv_toSpecCoeff]

/-- **Grothendieck's projectivity theorem over `R`** (`Scheme.IsProjectiveOver` form). -/
theorem isProjectiveOver_of_finiteType_gradeZero {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [Algebra.FiniteType (𝒜 0) A]
    [Module.Finite R (𝒜 0)] [(Proj 𝒜).Over (Spec (.of R))]
    (hover : (Proj 𝒜 ↘ Spec (.of R)) = toSpecCoeff 𝒜) : (Proj 𝒜).IsProjectiveOver R := by
  rw [Scheme.isProjectiveOver_iff_isProjective, hover]
  exact isProjective_toSpecCoeff_of_finiteType_gradeZero 𝒜

/-- `Proj.toSpecCoeff 𝒜` is projective for `R`-finite-type `A` with `R`-finite `𝒜 0`. -/
instance isProjective_toSpecCoeff {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [Algebra.FiniteType R A] [Module.Finite R (𝒜 0)] :
    IsProjective (toSpecCoeff 𝒜) := isProjective_toSpecCoeff_of_finiteType_gradeZero 𝒜

/-- `Proj 𝒜` is projective over `R` for `R`-finite-type `A` with `R`-finite `𝒜 0`. -/
theorem isProjectiveOver_coeff {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [Algebra.FiniteType R A] [Module.Finite R (𝒜 0)]
    [(Proj 𝒜).Over (Spec (.of R))] (hover : (Proj 𝒜 ↘ Spec (.of R)) = toSpecCoeff 𝒜) :
    (Proj 𝒜).IsProjectiveOver R := isProjectiveOver_of_finiteType_gradeZero 𝒜 hover

private def gradeOverZero {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (n : ℕ) : Submodule (𝒜 0) A where
  __ := (𝒜 n).toAddSubmonoid
  smul_mem' c {x} hx := by
    change c • x ∈ 𝒜 n; rw [Algebra.smul_def, SetLike.GradeZero.algebraMap_apply]
    simpa only [zero_add] using SetLike.mul_mem_graded c.2 hx

private instance instGradedMonoidGradeOverZero {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    SetLike.GradedMonoid (gradeOverZero 𝒜) :=
  { one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
    mul_mem := fun _ _ _ _ hx hy ↦ SetLike.GradedMul.mul_mem (A := 𝒜) hx hy }

private noncomputable instance instDecompositionGradeOverZero {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    DirectSum.Decomposition (gradeOverZero 𝒜) :=
  ⟨DirectSum.Decomposition.decompose' (ℳ := 𝒜), DirectSum.Decomposition.left_inv (ℳ := 𝒜),
    DirectSum.Decomposition.right_inv (ℳ := 𝒜)⟩

private noncomputable instance instGradedAlgebraGradeOverZero {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    GradedAlgebra (gradeOverZero 𝒜) where

private def gradeToOverZeroHom {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] : 𝒜 →+*ᵍ gradeOverZero 𝒜 :=
  { toFun := id, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_mem := fun hx ↦ hx }

private def overZeroToGradeHom {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] : gradeOverZero 𝒜 →+*ᵍ 𝒜 :=
  { toFun := id, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_mem := fun hx ↦ hx }

private lemma overZero_leftInv {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    Function.LeftInverse (overZeroToGradeHom 𝒜) (gradeToOverZeroHom 𝒜) := fun _ ↦ rfl

/-- Grothendieck's projectivity theorem over `𝒜 0`: `Proj.toSpecZero 𝒜` is projective. -/
instance isProjective_toSpecZero {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [Algebra.FiniteType (𝒜 0) A] :
    IsProjective (toSpecZero 𝒜) := by
  have : Module.Finite (𝒜 0) (gradeOverZero 𝒜 0) :=
    ⟨⟨{(1 : gradeOverZero 𝒜 0)}, le_antisymm le_top fun x _ ↦
      (show x = (⟨(x : A), x.2⟩ : 𝒜 0) • (1 : gradeOverZero 𝒜 0) from
        Subtype.ext (mul_one (x : A)).symm) ▸
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self _))⟩⟩
  have : Algebra.FiniteType (gradeOverZero 𝒜 0) A := by
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := 𝒜 0) (A := A)
    refine ⟨⟨s, le_antisymm le_top fun x htop ↦ ?_⟩⟩; clear htop
    induction (hs ▸ Algebra.mem_top : x ∈ Algebra.adjoin (𝒜 0) (s : Set A)) using
      Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin hy
    | algebraMap c => exact Subalgebra.algebraMap_mem _ (⟨(c : A), c.2⟩ : gradeOverZero 𝒜 0)
    | add _ _ _ _ hu hv => exact add_mem hu hv
    | mul _ _ _ _ hu hv => exact mul_mem hu hv
  have : IsProjective (toSpecCoeff (gradeOverZero 𝒜)) :=
    isProjective_toSpecCoeff_of_finiteType_gradeZero (gradeOverZero 𝒜)
  let j : Proj 𝒜 ⟶ Proj (gradeOverZero 𝒜) :=
    map (overZeroToGradeHom 𝒜)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (overZero_leftInv 𝒜).surjective)
  have : IsClosedImmersion j := isClosedImmersion_map _ _ (overZero_leftInv 𝒜).surjective
  have hfac : j ≫ toSpecCoeff (gradeOverZero 𝒜) = toSpecZero 𝒜 := by
    rw [toSpecCoeff_def, ← Category.assoc, map_toSpecZero, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (overZeroToGradeHom 𝒜).gradedZeroRingHom.comp (algebraMap (𝒜 0) (gradeOverZero 𝒜 0)) =
        RingHom.id (𝒜 0) from RingHom.ext fun _ ↦ Subtype.ext rfl,
      CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  exact hfac ▸ IsProjective.comp_closedImmersion j (toSpecCoeff (gradeOverZero 𝒜))

/-- **Grothendieck's projectivity theorem over `𝒜 0`** (`Scheme.IsProjectiveOver` form). -/
theorem isProjectiveOver_gradeZero {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [Algebra.FiniteType (𝒜 0) A]
    [(Proj 𝒜).Over (Spec (.of (𝒜 0)))]
    (hover : (Proj 𝒜 ↘ Spec (.of (𝒜 0))) = toSpecZero 𝒜) :
    (Proj 𝒜).IsProjectiveOver (𝒜 0) := by
  rw [Scheme.isProjectiveOver_iff_isProjective, hover]; exact isProjective_toSpecZero 𝒜
end FiniteTypeProjective
end AlgebraicGeometry.Proj

/-! ### Separation Witness: Un-reindexed Quadratic Polynomial Subalgebra `ℚ[X^2] ⊆ ℚ[X]` -/

namespace AlgebraicGeometry.Proj
section SeparationWitness
/-- The even-degree polynomial subalgebra `B = ℚ[X^2] = ℚ[X]^{(2)} ⊆ ℚ[X]`. -/
noncomputable def ratEvenPolySubalgebra : Subalgebra ℚ ℚ[X] :=
  GradedAlgebra.veroneseSubalgebra (Polynomial.homogeneousSubmodule ℚ) 2

/-- Definitional expansion of `ratEvenPolySubalgebra`. -/
theorem ratEvenPolySubalgebra_def : ratEvenPolySubalgebra =
    GradedAlgebra.veroneseSubalgebra (Polynomial.homogeneousSubmodule ℚ) 2 := (rfl)

/-- The un-reindexed subspace `ℕ`-grading on `B = ℚ[X^2]` inherited from `ℚ[X]`. -/
noncomputable def ratEvenPolyGrading : ℕ → Submodule ℚ ratEvenPolySubalgebra :=
  ratEvenPolySubalgebra.grading (Polynomial.homogeneousSubmodule ℚ)

/-- Definitional expansion of `ratEvenPolyGrading`. -/
theorem ratEvenPolyGrading_def :
    ratEvenPolyGrading = ratEvenPolySubalgebra.grading (Polynomial.homogeneousSubmodule ℚ) := (rfl)

@[simp, grind =] theorem mem_ratEvenPolyGrading_iff {n : ℕ} {b : ratEvenPolySubalgebra} :
    b ∈ ratEvenPolyGrading n ↔ (b : ℚ[X]) ∈ Polynomial.homogeneousSubmodule ℚ n := by
  rw [ratEvenPolyGrading_def, Subalgebra.mem_grading_iff]

/-- Canonical `ℕ`-graded `ℚ`-algebra instance on `ratEvenPolyGrading`. -/
noncomputable instance instGradedAlgebraRatEvenPolyGrading : GradedAlgebra ratEvenPolyGrading := by
  have hhom : SetLike.IsHomogeneous (Polynomial.homogeneousSubmodule ℚ) ratEvenPolySubalgebra :=
    ratEvenPolySubalgebra_def ▸
      GradedAlgebra.isHomogeneous_veroneseSubalgebra (Polynomial.homogeneousSubmodule ℚ) 2
  rw [ratEvenPolyGrading_def]; exact Subalgebra.gradedAlgebra hhom

/-- Canonical `Spec ℚ`-scheme structure on `Proj ratEvenPolyGrading` via `toSpecCoeff`. -/
noncomputable instance instOverRatEvenPolyGrading :
    (Proj ratEvenPolyGrading).Over (Spec (.of ℚ)) := ⟨toSpecCoeff ratEvenPolyGrading⟩

/-- The generator `X^2` inside `ratEvenPolySubalgebra = ℚ[X^2]`. -/
noncomputable def ratEvenPolyGen : ratEvenPolySubalgebra :=
  ⟨Polynomial.X ^ 2,
    GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul (Polynomial.homogeneousSubmodule ℚ) (n := 1)
      ⟨1, by rw [one_mul, Polynomial.monomial_one_right_eq_X_pow]⟩⟩

@[simp, grind =] theorem coe_ratEvenPolyGen : (ratEvenPolyGen : ℚ[X]) = Polynomial.X ^ 2 := (rfl)

private lemma ratEvenPolyGen_mem_two : ratEvenPolyGen ∈ ratEvenPolyGrading 2 := by
  rw [mem_ratEvenPolyGrading_iff, coe_ratEvenPolyGen]
  exact ⟨1, Polynomial.monomial_one_right_eq_X_pow 2⟩

private lemma mem_adjoin_ratEvenPolyGen (b : ratEvenPolySubalgebra) :
    b ∈ Algebra.adjoin ℚ ({ratEvenPolyGen} : Set ratEvenPolySubalgebra) := by
  let bV : GradedAlgebra.veroneseSubalgebra (Polynomial.homogeneousSubmodule ℚ) 2 := ⟨b.1, b.2⟩
  suffices h : ∀ y : GradedAlgebra.veroneseSubalgebra (Polynomial.homogeneousSubmodule ℚ) 2,
      (⟨y.1, y.2⟩ : ratEvenPolySubalgebra) ∈
        Algebra.adjoin ℚ ({ratEvenPolyGen} : Set ratEvenPolySubalgebra) from h bV
  intro y
  induction y using DirectSum.Decomposition.inductionOn
      (GradedAlgebra.veroneseSubmodule (Polynomial.homogeneousSubmodule ℚ) 2) with
  | zero => exact zero_mem _
  | add u v hu hv => exact add_mem hu hv
  | @homogeneous k z =>
    obtain ⟨r, hr⟩ : (z.1 : ℚ[X]) ∈ Polynomial.homogeneousSubmodule ℚ (k * 2) :=
      (GradedAlgebra.mem_veroneseSubmodule_iff _).mp z.2
    have hz : (⟨(z.1 : ℚ[X]), z.1.2⟩ : ratEvenPolySubalgebra) =
        algebraMap ℚ ratEvenPolySubalgebra r * ratEvenPolyGen ^ k := Subtype.ext <| by
      rw [← hr, Subalgebra.coe_mul, Subalgebra.coe_pow, Algebra.algebraMap_eq_smul_one,
        Subalgebra.coe_smul, OneMemClass.coe_one, Polynomial.smul_eq_C_mul, mul_one,
        coe_ratEvenPolyGen, ← pow_mul, mul_comm 2 k, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hz]
    exact mul_mem (Subalgebra.algebraMap_mem _ r) (pow_mem (Algebra.subset_adjoin rfl) k)

/-- `B = ℚ[X^2]` is a finitely generated `ℚ`-algebra. -/
instance finiteType_ratEvenPolySubalgebra : Algebra.FiniteType ℚ ratEvenPolySubalgebra :=
  ⟨⟨{ratEvenPolyGen}, le_antisymm le_top fun b _ ↦ by
    simpa only [Finset.coe_singleton] using mem_adjoin_ratEvenPolyGen b⟩⟩

/-- `ratEvenPolyGrading 0` is module-finite over `ℚ`. -/
instance finite_ratEvenPolyGrading_zero : Module.Finite ℚ (ratEvenPolyGrading 0) := by
  refine ⟨⟨{(1 : ratEvenPolyGrading 0)}, le_antisymm le_top fun x _ ↦ ?_⟩⟩
  obtain ⟨r, hr⟩ := mem_ratEvenPolyGrading_iff.mp x.2
  have hx : x = r • (1 : ratEvenPolyGrading 0) := by
    apply Subtype.ext; apply Subtype.ext; change (x.1 : ℚ[X]) = r • (1 : ℚ[X])
    rw [← hr, Polynomial.monomial_zero_left, Algebra.smul_def, mul_one]; rfl
  rw [hx]; exact Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_singleton_self _))

/-- The un-reindexed degree-`1` piece `B_1` of `B = ℚ[X^2]` vanishes. -/
@[simp] theorem ratEvenPolyGrading_one_eq_bot : ratEvenPolyGrading 1 = ⊥ := by
  rw [eq_bot_iff]; intro b hb
  obtain ⟨r, hr⟩ := mem_ratEvenPolyGrading_iff.mp hb
  have hbV : (b : ℚ[X]) ∈ GradedAlgebra.veroneseSubalgebra (Polynomial.homogeneousSubmodule ℚ) 2 :=
    ratEvenPolySubalgebra_def ▸ b.2
  have hdec := (GradedAlgebra.mem_veroneseSubalgebra_iff _).mp hbV 1 (by decide : ¬ 2 ∣ 1)
  rw [Polynomial.coe_decompose_homogeneousSubmodule, ← hr, Polynomial.coeff_monomial_same] at hdec
  exact Subtype.ext (hr.symm.trans hdec)

/-- Because `B_1 = 0`, `B = ℚ[X^2]` is NOT generated over `B_0 = ℚ` by `B_1`. -/
theorem adjoin_ratEvenPolyGrading_one_ne_top : Algebra.adjoin (ratEvenPolyGrading 0)
    ((ratEvenPolyGrading 1 : Submodule ℚ ratEvenPolySubalgebra) : Set ratEvenPolySubalgebra) ≠ ⊤ :=
  by
  intro htop
  have hdeg0_all : ∀ x ∈ Algebra.adjoin (ratEvenPolyGrading 0)
      ((⊥ : Submodule ℚ ratEvenPolySubalgebra) : Set ratEvenPolySubalgebra),
      x ∈ ratEvenPolyGrading 0 := fun x hx ↦ by
    induction hx using Algebra.adjoin_induction with
    | mem _ hy => exact (Set.mem_singleton_iff.mp hy).symm ▸ zero_mem _
    | algebraMap c => exact c.2
    | add _ _ _ _ hu hv => exact add_mem hu hv
    | mul _ _ _ _ hu hv => exact SetLike.mul_mem_graded hu hv
  have hmem : ratEvenPolyGen ∈ Algebra.adjoin (ratEvenPolyGrading 0)
      ((ratEvenPolyGrading 1 : Submodule ℚ ratEvenPolySubalgebra) : Set ratEvenPolySubalgebra) :=
    htop ▸ Algebra.mem_top
  rw [ratEvenPolyGrading_one_eq_bot] at hmem
  obtain ⟨r, hr⟩ := mem_ratEvenPolyGrading_iff.mp (hdeg0_all ratEvenPolyGen hmem)
  have hcoeff := congrArg (fun q : ℚ[X] ↦ q.coeff 2) hr; simp [coe_ratEvenPolyGen] at hcoeff

/-- `Proj(B)` for the un-reindexed algebra `B = ℚ[X^2]` is nonempty (witnessed by `(0)`). -/
instance nonempty_proj_ratEvenPolyGrading : Nonempty (Proj ratEvenPolyGrading) := by
  have hprime : (⊥ : Ideal ratEvenPolySubalgebra).IsPrime :=
    ⟨bot_ne_top, fun {x y} hxy ↦ by
      rw [Ideal.mem_bot, mul_eq_zero] at hxy; simpa only [Ideal.mem_bot] using hxy⟩
  refine ⟨⟨⊥, hprime, fun hle ↦ ?_⟩⟩
  have hzero : ratEvenPolyGen = 0 := hle
    (HomogeneousIdeal.mem_irrelevant_of_mem ratEvenPolyGrading (by decide : 0 < 2)
      ratEvenPolyGen_mem_two)
  have hcoeff := congrArg (fun q : ℚ[X] ↦ q.coeff 2) (congrArg Subtype.val hzero)
  simp [coe_ratEvenPolyGen] at hcoeff

/-- Despite `B_1 = 0`, `Proj(B) ⟶ Spec ℚ` is projective by Grothendieck's theorem. -/
instance isProjective_toSpecCoeff_ratEvenPolyGrading :
    IsProjective (toSpecCoeff ratEvenPolyGrading) := isProjective_toSpecCoeff ratEvenPolyGrading

/-- `Proj(B)` is projective over `ℚ`. -/
instance isProjectiveOver_ratEvenPolyGrading : (Proj ratEvenPolyGrading).IsProjectiveOver ℚ :=
  isProjectiveOver_coeff ratEvenPolyGrading rfl

/-- The reindexed `2`-nd Veronese algebra `B^{(2)}` has nontrivial degree-one piece `B_2`. -/
instance nontrivial_veroneseSubmodule_ratEvenPolyGrading_two_one :
    Nontrivial (GradedAlgebra.veroneseSubmodule ratEvenPolyGrading 2 1) := by
  have hmem2 : ratEvenPolyGen ∈ ratEvenPolyGrading (1 * 2) := by
    rw [one_mul]; exact ratEvenPolyGen_mem_two
  let g2 : GradedAlgebra.veroneseSubalgebra ratEvenPolyGrading 2 :=
    ⟨ratEvenPolyGen, GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul ratEvenPolyGrading hmem2⟩
  refine ⟨0, ⟨g2, (GradedAlgebra.mem_veroneseSubmodule_iff _).mpr hmem2⟩, fun h ↦ ?_⟩
  have hcoeff := congrArg (fun q : ℚ[X] ↦ q.coeff 2)
    (congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val h)))
  simp [g2, coe_ratEvenPolyGen] at hcoeff

/-- The reindexed `2`-nd Veronese algebra `B^{(2)}` is generated over `ℚ` by `(B^{(2)})_1`. -/
theorem adjoin_rat_veroneseSubmodule_ratEvenPolyGrading_two_one_eq_top : Algebra.adjoin ℚ
    (GradedAlgebra.veroneseSubmodule ratEvenPolyGrading 2 1 :
      Set (GradedAlgebra.veroneseSubalgebra ratEvenPolyGrading 2)) = ⊤ := by
  have hmem2 : ratEvenPolyGen ∈ ratEvenPolyGrading (1 * 2) :=
    (one_mul 2).symm ▸ ratEvenPolyGen_mem_two
  let g2 : GradedAlgebra.veroneseSubalgebra ratEvenPolyGrading 2 :=
    ⟨ratEvenPolyGen, GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul ratEvenPolyGrading hmem2⟩
  refine le_antisymm le_top fun z _ ↦ ?_
  suffices h : ∀ b : ratEvenPolySubalgebra, ∃ w :
      GradedAlgebra.veroneseSubalgebra ratEvenPolyGrading 2, w ∈ Algebra.adjoin ℚ
        ((GradedAlgebra.veroneseSubmodule ratEvenPolyGrading 2 1 :
          Submodule ℚ (GradedAlgebra.veroneseSubalgebra ratEvenPolyGrading 2)) :
          Set (GradedAlgebra.veroneseSubalgebra ratEvenPolyGrading 2)) ∧ w.1 = b by
    obtain ⟨w, hw, heq⟩ := h z.1; exact Subtype.ext heq ▸ hw
  intro b; induction mem_adjoin_ratEvenPolyGen b using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨g2, Algebra.subset_adjoin ((GradedAlgebra.mem_veroneseSubmodule_iff _).mpr hmem2), rfl⟩
  | algebraMap r => exact ⟨algebraMap ℚ _ r, Subalgebra.algebraMap_mem _ r, rfl⟩
  | add _ _ _ _ hu hv =>
    rcases hu with ⟨wu, hwu, rfl⟩; rcases hv with ⟨wv, hwv, rfl⟩
    exact ⟨wu + wv, add_mem hwu hwv, rfl⟩
  | mul _ _ _ _ hu hv =>
    rcases hu with ⟨wu, hwu, rfl⟩; rcases hv with ⟨wv, hwv, rfl⟩
    exact ⟨wu * wv, mul_mem hwu hwv, rfl⟩

/-- Reindexed `2`-nd Veronese algebra `B^{(2)}` is generated over `(B^{(2)})_0` by `(B^{(2)})_1`. -/
theorem adjoin_veroneseSubmodule_ratEvenPolyGrading_two_one_eq_top :
    Algebra.adjoin (GradedAlgebra.veroneseSubmodule ratEvenPolyGrading 2 0)
      (GradedAlgebra.veroneseSubmodule ratEvenPolyGrading 2 1 :
        Set (GradedAlgebra.veroneseSubalgebra ratEvenPolyGrading 2)) = ⊤ := by
  refine le_antisymm le_top fun z htop ↦ ?_; clear htop
  induction (adjoin_rat_veroneseSubmodule_ratEvenPolyGrading_two_one_eq_top ▸ Algebra.mem_top :
    z ∈ Algebra.adjoin ℚ ((GradedAlgebra.veroneseSubmodule ratEvenPolyGrading 2 1 :
      Submodule ℚ (GradedAlgebra.veroneseSubalgebra ratEvenPolyGrading 2)) : Set _)) using
    Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    exact Subalgebra.algebraMap_mem _
      (algebraMap ℚ (GradedAlgebra.veroneseSubmodule ratEvenPolyGrading 2 0) r)
  | add _ _ _ _ hu hv => exact add_mem hu hv
  | mul _ _ _ _ hu hv => exact mul_mem hu hv
end SeparationWitness
end AlgebraicGeometry.Proj
