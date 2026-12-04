/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Tropical.BerkovichSkeleton
public import PaperLib.AlgebraicGeometry.Tropical.ExtendedFan

/-!
# Global Toric Berkovich Spaces, Kato Stratum Comparisons, and Fan Retractions

Building on `PaperLib.AlgebraicGeometry.Tropical.BerkovichSkeleton` and
`PaperLib.AlgebraicGeometry.Tropical.ExtendedFan`, this module glues affine Berkovich toric
charts across finite toric fans and establishes the global Payne skeleton retraction and Kato
characteristic comparisons. All results are proved under standard Lean axioms.

1. **Kato fan characteristic comparison on affine toric charts**:
   `PaperLib.Toric.monoidAlgTrop_mem_tropConeStratum_iff` and
   `PaperLib.Toric.monoidAlgTrop_mem_tropConeStratum_iff_preimage_supp`, identifying tropical cone
   strata with pullbacks of Zariski prime supports along monomial coordinates.
2. **Open face localization embeddings for Berkovich toric charts**:
   `PaperLib.Toric.faceMonoidAlgHom`, `PaperLib.Toric.faceBerkovichMap`, compatibility with
   `monoidAlgTrop` and `gaussSkeleton`, and open topological embeddings
   `PaperLib.Toric.isOpenEmbedding_faceBerkovichMap_of_inf_ker_eq` and
   `PaperLib.Toric.IsLatticeRational.isOpenEmbedding_faceBerkovichMap`.
3. **Glued Hausdorff Berkovich toric space and global Payne fan retraction**:
   the glued space `PaperLib.Toric.Fan.BerkovichToric`, open chart embeddings
   `PaperLib.Toric.Fan.berkovichChart`, Hausdorff separation
   `PaperLib.Toric.Fan.instT2SpaceBerkovichToric` via cone separation, continuous global
   tropicalization `PaperLib.Toric.Fan.berkovichTropMap`, and the global closed Gauss skeleton
   section `PaperLib.Toric.Fan.berkovichGaussSkeleton`.

## Main definitions

* `PaperLib.Toric.faceMonoidAlgHom`, `PaperLib.Toric.faceBerkovichMap`: contravariant Berkovich
  face localizations between affine toric charts.
* `PaperLib.Toric.Fan.BerkovichChartSigma`, `PaperLib.Toric.Fan.berkovichChartRel`,
  `PaperLib.Toric.Fan.berkovichChartSetoid`, `PaperLib.Toric.Fan.BerkovichToric`,
  `PaperLib.Toric.Fan.berkovichChart`: glued Berkovich toric space and affine chart inclusions.
* `PaperLib.Toric.Fan.berkovichTropMap`, `PaperLib.Toric.Fan.berkovichGaussSkeleton`: global
  tropicalization projection and Payne Gauss skeleton section.

## Main results

* `PaperLib.Toric.monoidAlgTrop_mem_tropConeStratum_iff`,
  `PaperLib.Toric.monoidAlgTrop_mem_tropConeStratum_iff_preimage_supp`: affine Kato fan
  characteristic comparisons.
* `PaperLib.Toric.isOpenEmbedding_faceBerkovichMap_of_inf_ker_eq`,
  `PaperLib.Toric.IsLatticeRational.isOpenEmbedding_faceBerkovichMap`: open topological embeddings
  for face localizations of affine Berkovich toric charts.
* `PaperLib.Toric.Fan.isOpenEmbedding_berkovichChart`,
  `PaperLib.Toric.Fan.isClosed_setOf_berkovichChart_eq`,
  `PaperLib.Toric.Fan.instT2SpaceBerkovichToric`: open chart embeddings, closed overlap loci, and
  Hausdorffness of `BerkovichToric Φ R`.
* `PaperLib.Toric.Fan.berkovichTropMap_berkovichGaussSkeleton`,
  `PaperLib.Toric.Fan.surjective_berkovichTropMap`,
  `PaperLib.Toric.Fan.isClosedEmbedding_berkovichGaussSkeleton`,
  `PaperLib.Toric.Fan.nontrivial_berkovichToric`: global Payne fan retraction and non-vacuity.

## References

* V. G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*,
  Mathematical Surveys and Monographs, vol. 33, American Mathematical Society, 1990 (reprinted
  2012), `doi:10.1090/surv/033`.
* W. Gubler, *A Guide to Tropicalizations*, in *Algebraic and Combinatorial Aspects of Tropical
  Geometry*, Contemp. Math. 589, American Mathematical Society, 2013,
  `doi:10.1090/conm/589/11745`.
* T. Kajiwara, *Tropical toric geometry*, in *Toric Topology*, Contemp. Math. 460, American
  Mathematical Society, 2008, `doi:10.1090/conm/460/09018`.
* S. Payne, *Analytification is the limit of all tropicalizations*, Math. Res. Lett. **16** (2009),
  no. 3, 543–556, `doi:10.4310/mrl.2009.v16.n3.a13`, `arXiv:0805.1916`.

## Tags

Berkovich space, toric variety, tropicalization, Payne skeleton, Kato fan, Hausdorff gluing
-/

public section

open Multiplicative Set Topology

namespace PaperLib.Toric

open TauCeti.Toric

/-! ### 1. Kato Fan Characteristic Comparison on Affine Toric Charts -/

section KatoComparison

variable {R N V : Type*} [CommRing R] [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- Affine chart Kato comparison: `monoidAlgTrop R (dualSemigroup hi σ) v ∈ tropConeStratum hi F`
iff its Kato support equals `faceKatoPoint hi F`. -/
theorem monoidAlgTrop_mem_tropConeStratum_iff (hi : IsIntegralLattice i) (F : σ.Face)
    (v : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi σ))) :
    BerkovichSeminorm.monoidAlgTrop R (dualSemigroup hi σ) v ∈ tropConeStratum hi F ↔
      AffineExtendedTrop.katoSupport (BerkovichSeminorm.monoidAlgTrop R (dualSemigroup hi σ) v) =
        faceKatoPoint hi F :=
  mem_tropConeStratum_iff_katoSupport hi F _

/-- Prime-support pullback form of Kato comparison: `v ∈ M_Berk(R[S_σ])` maps into
`tropConeStratum hi F` iff `v.supp` pulls back along `m ↦ χ^m` to `faceKatoPoint hi F`. -/
theorem monoidAlgTrop_mem_tropConeStratum_iff_preimage_supp (hi : IsIntegralLattice i) (F : σ.Face)
    (v : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi σ))) :
    BerkovichSeminorm.monoidAlgTrop R (dualSemigroup hi σ) v ∈ tropConeStratum hi F ↔
      (AddMonoidAlgebra.of R (dualSemigroup hi σ)) ⁻¹' (v.supp : Set _) =
        (faceKatoPoint hi F : Set (Multiplicative (dualSemigroup hi σ))) := by
  rw [monoidAlgTrop_mem_tropConeStratum_iff, KatoSpectrum.ext_iff, Set.ext_iff]
  exact forall_congr' fun m ↦ by
    rw [BerkovichSeminorm.monoidAlgTrop_def, BerkovichSeminorm.mem_katoSupport_coordTrop_iff]; rfl

end KatoComparison

/-! ### 2. Open Face Localization Embeddings for Berkovich Toric Charts -/

section FaceLocalization

variable {R N V : Type*} [CommRing R] [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ τ υ : PointedCone ℝ V}

variable (R) in
/-- Restriction ring homomorphism `R[S_σ] →+* R[S_τ]` along a face `τ.IsFaceOf σ`. -/
@[expose] noncomputable def faceMonoidAlgHom (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ) :
    AddMonoidAlgebra R (dualSemigroup hi σ) →+* AddMonoidAlgebra R (dualSemigroup hi τ) :=
  AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le))

variable (R) in
/-- Definitional unfolding of `faceMonoidAlgHom`. -/
theorem faceMonoidAlgHom_def (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ) :
    faceMonoidAlgHom R hi hτσ =
      AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le)) :=
  rfl

/-- Evaluation of `faceMonoidAlgHom R hi hτσ` on a single monomial `single m r`. -/
@[simp, grind =] theorem faceMonoidAlgHom_single (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ)
    (m : dualSemigroup hi σ) (r : R) :
    faceMonoidAlgHom R hi hτσ (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single ⟨m.1, dualSemigroup_anti hi hτσ.le m.2⟩ r := by
  rw [faceMonoidAlgHom_def]
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

variable (R) in
/-- Contravariant Berkovich localization map `C(M_Berk(R[S_τ]), M_Berk(R[S_σ]))` along `τ ≼ σ`. -/
@[expose] noncomputable def faceBerkovichMap (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ) :
    C(BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi τ)),
      BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi σ))) where
  toFun w := w.comap (faceMonoidAlgHom R hi hτσ)
  continuous_toFun := BerkovichSeminorm.continuous_comap _

variable (R) in
/-- Definitional unfolding of `faceBerkovichMap`. -/
theorem faceBerkovichMap_def (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ) :
    faceBerkovichMap R hi hτσ =
      ⟨BerkovichSeminorm.comap (faceMonoidAlgHom R hi hτσ),
        BerkovichSeminorm.continuous_comap _⟩ := rfl

/-- Evaluation of `faceBerkovichMap R hi hτσ w` at `f : R[S_σ]`. -/
@[simp, grind =] theorem faceBerkovichMap_apply (hi : IsIntegralLattice i) (hτσ : τ.IsFaceOf σ)
    (w : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi τ)))
    (f : AddMonoidAlgebra R (dualSemigroup hi σ)) :
    faceBerkovichMap R hi hτσ w f = w (faceMonoidAlgHom R hi hτσ f) := rfl

/-- `faceBerkovichMap` along the reflexive face inclusion `σ ≼ σ` is the identity map. -/
@[simp, grind =] theorem faceBerkovichMap_id (hi : IsIntegralLattice i) :
    faceBerkovichMap R hi (PointedCone.IsFaceOf.refl σ) = ContinuousMap.id _ := by
  ext w f
  have hid : AddSubmonoid.inclusion (dualSemigroup_anti hi (PointedCone.IsFaceOf.refl σ).le) =
      AddMonoidHom.id _ := by ext; rfl
  change w (AddMonoidAlgebra.mapDomainRingHom R _ f) = w f; rw [hid]; simp

/-- Functoriality of `faceBerkovichMap` under composition of face inclusions. -/
@[simp, grind =] theorem faceBerkovichMap_comp (hi : IsIntegralLattice i) (hυτ : υ.IsFaceOf τ)
    (hτσ : τ.IsFaceOf σ) :
    (faceBerkovichMap R hi hτσ).comp (faceBerkovichMap R hi hυτ) =
      faceBerkovichMap R hi (hυτ.trans hτσ) := by
  ext w f
  have hcomp : faceMonoidAlgHom R hi (hυτ.trans hτσ) =
      (faceMonoidAlgHom R hi hυτ).comp (faceMonoidAlgHom R hi hτσ) :=
    AddMonoidAlgebra.mapDomainRingHom_comp (R := R)
      (AddSubmonoid.inclusion (dualSemigroup_anti hi hυτ.le))
      (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le))
  change w (faceMonoidAlgHom R hi hυτ (faceMonoidAlgHom R hi hτσ f)) =
    w (faceMonoidAlgHom R hi (hυτ.trans hτσ) f)
  rw [hcomp, RingHom.comp_apply]

/-- Compatibility of `faceBerkovichMap` with `monoidAlgTrop` and `faceExtendedTropMap`. -/
@[simp, grind =] theorem monoidAlgTrop_faceBerkovichMap (hi : IsIntegralLattice i)
    (hτσ : τ.IsFaceOf σ) (w : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi τ))) :
    BerkovichSeminorm.monoidAlgTrop R (dualSemigroup hi σ) (faceBerkovichMap R hi hτσ w) =
      faceExtendedTropMap hi hτσ (BerkovichSeminorm.monoidAlgTrop R (dualSemigroup hi τ) w) :=
  (BerkovichSeminorm.comap_monoidAlgTrop
    (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le)) w).symm

/-- Compatibility of `faceBerkovichMap` with `gaussSkeleton` and `faceExtendedTropMap`. -/
@[simp, grind =] theorem faceBerkovichMap_gaussSkeleton (hi : IsIntegralLattice i)
    (hτσ : τ.IsFaceOf σ) (v₀ : BerkovichSeminorm R) (y : AffineExtendedTrop (dualSemigroup hi τ)) :
    faceBerkovichMap R hi hτσ (BerkovichSeminorm.gaussSkeleton v₀ y) =
      BerkovichSeminorm.gaussSkeleton v₀ (faceExtendedTropMap hi hτσ y) := by
  classical
  ext f
  let inc : dualSemigroup hi σ →+ dualSemigroup hi τ :=
    AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le)
  have hinc := AddSubmonoid.inclusion_injective (dualSemigroup_anti hi hτσ.le)
  have hcoeff : ∀ m, (AddMonoidAlgebra.mapDomain inc f).coeff (inc m) = f.coeff m := fun m ↦ by
    rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hinc]
  change BerkovichSeminorm.monomialGaussFun v₀ y (AddMonoidAlgebra.mapDomain inc f) =
    BerkovichSeminorm.monomialGaussFun v₀ (faceExtendedTropMap hi hτσ y) f
  refine le_antisymm
    ((BerkovichSeminorm.monomialGaussFun_le_iff _ _ _
      (BerkovichSeminorm.monomialGaussFun_nonneg _ _ _)).mpr fun u hu ↦ ?_)
    ((BerkovichSeminorm.monomialGaussFun_le_iff _ _ _
      (BerkovichSeminorm.monomialGaussFun_nonneg _ _ _)).mpr fun m _ ↦ ?_)
  · rw [AddMonoidAlgebra.coeff_mapDomain] at hu
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    have hinc_y : y (inc m) = faceExtendedTropMap hi hτσ y m :=
      (faceExtendedTropMap_apply hi hτσ y m).symm
    rw [hcoeff m, hinc_y]
    exact BerkovichSeminorm.term_le_monomialGaussFun v₀ (faceExtendedTropMap hi hτσ y) f m
  · have hinc_y : y (inc m) = faceExtendedTropMap hi hτσ y m :=
      (faceExtendedTropMap_apply hi hτσ y m).symm
    rw [← hcoeff m, ← hinc_y]
    exact BerkovichSeminorm.term_le_monomialGaussFun v₀ y (AddMonoidAlgebra.mapDomain inc f) (inc m)

private lemma exists_mul_pow_single_eq_faceMonoidAlgHom (hi : IsIntegralLattice i) (hσ : σ.FG)
    (hτσ : τ.IsFaceOf σ) (m₀ : dualSemigroup hi σ)
    (hm₀ : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀.1)) = τ)
    (b : AddMonoidAlgebra R (dualSemigroup hi τ)) :
    ∃ (n : ℕ) (a : AddMonoidAlgebra R (dualSemigroup hi σ)),
      b * faceMonoidAlgHom R hi hτσ (AddMonoidAlgebra.single m₀ 1) ^ n =
        faceMonoidAlgHom R hi hτσ a := by
  refine AddMonoidAlgebra.induction_linear b ⟨0, 0, by simp⟩ ?_ ?_
  · rintro b₁ b₂ ⟨n₁, a₁, h₁⟩ ⟨n₂, a₂, h₂⟩
    refine ⟨n₁ + n₂,
      a₁ * AddMonoidAlgebra.single m₀ 1 ^ n₂ + a₂ * AddMonoidAlgebra.single m₀ 1 ^ n₁, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂, pow_add]; ring
  · intro u r
    have hu_mem : (u : N →+ ℤ) ∈ dualSemigroup hi
        (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀.1))) := hm₀ ▸ u.2
    obtain ⟨k, hk⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ m₀.2 hu_mem
    refine ⟨k, AddMonoidAlgebra.single ⟨(u : N →+ ℤ) + k • m₀.1, hk⟩ r, ?_⟩
    let inc := AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le)
    have hpow : faceMonoidAlgHom R hi hτσ (AddMonoidAlgebra.single m₀ 1) ^ k =
        AddMonoidAlgebra.single (k • inc m₀) 1 := by
      rw [← map_pow]
      change AddMonoidAlgebra.mapDomain inc (AddMonoidAlgebra.single m₀ 1 ^ k) = _
      rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.mapDomain_single, map_nsmul]
    rw [hpow, AddMonoidAlgebra.single_mul_single, mul_one]
    change AddMonoidAlgebra.single (u + k • inc m₀) r =
      AddMonoidAlgebra.mapDomain inc (AddMonoidAlgebra.single ⟨(u : N →+ ℤ) + k • m₀.1, hk⟩ r)
    rw [AddMonoidAlgebra.mapDomain_single]; congr 1

private lemma faceBerkovichMap_comap_inclusion {α β γ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hαβ : α.IsFaceOf β) (hγβ : γ.IsFaceOf β)
    (hγα : dualSemigroup hi γ ≤ dualSemigroup hi α)
    (u : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi α))) :
    faceBerkovichMap R hi hγβ
        (u.comap (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hγα))) =
      faceBerkovichMap R hi hαβ u := by
  ext f
  have hcomp := (AddMonoidAlgebra.mapDomainRingHom_comp (R := R)
    (AddSubmonoid.inclusion hγα) (AddSubmonoid.inclusion (dualSemigroup_anti hi hγβ.le))).symm
  change u ((AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hγα)).comp
    (faceMonoidAlgHom R hi hγβ) f) = u (faceMonoidAlgHom R hi hαβ f)
  rw [faceMonoidAlgHom_def, faceMonoidAlgHom_def, hcomp]
  rfl

/-- Open localization embedding for Berkovich charts: when `τ = σ ⊓ ker m₀` for `m₀ ∈ S_σ` on a
finitely generated cone `σ`, `faceBerkovichMap R hi hτσ` is an open topological embedding onto
`{v | 0 < v (single m₀ 1)}`. -/
theorem isOpenEmbedding_faceBerkovichMap_of_inf_ker_eq (hi : IsIntegralLattice i) (hσ : σ.FG)
    (hτσ : τ.IsFaceOf σ) (m₀ : dualSemigroup hi σ)
    (hm₀ : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀.1)) = τ) :
    IsOpenEmbedding (faceBerkovichMap R hi hτσ) ∧
      Set.range (faceBerkovichMap R hi hτσ) = {v | 0 < v (AddMonoidAlgebra.single m₀ 1)} := by
  -- Step 1: Invert `χ^{m₀}` in `R[S_τ]` and deduce positivity and injectivity.
  let inc := AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le)
  have hinc := AddSubmonoid.inclusion_injective (dualSemigroup_anti hi hτσ.le)
  let φ := faceMonoidAlgHom R hi hτσ
  have hm₀_zero : ∀ v ∈ τ, hi.realCharacter m₀.1 v = 0 := by subst hm₀; exact fun _ hv ↦ hv.2
  let u₀ : dualSemigroup hi τ :=
    ⟨-(m₀ : N →+ ℤ), (mem_dualSemigroup hi _).mpr fun v hv ↦ by simp [hm₀_zero v hv]⟩
  have hinv_tau : inc m₀ + u₀ = 0 := Subtype.ext (add_neg_cancel _)
  let x₀ : AddMonoidAlgebra R (dualSemigroup hi σ) := AddMonoidAlgebra.single m₀ 1
  have hpos : ∀ w, 0 < faceBerkovichMap R hi hτσ w x₀ := fun w ↦ by
    have hmul : φ x₀ * AddMonoidAlgebra.single u₀ 1 = 1 := by
      change AddMonoidAlgebra.mapDomain inc (AddMonoidAlgebra.single m₀ 1) * _ = 1
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, hinv_tau,
        mul_one, AddMonoidAlgebra.one_def]
    have hw1 : w (φ x₀) * w (AddMonoidAlgebra.single u₀ 1) = 1 := by
      rw [← map_mul, hmul, map_one]
    refine lt_of_le_of_ne (w.apply_nonneg (φ x₀)) (Ne.symm fun h0 ↦ (zero_ne_one' ℝ) ?_)
    have h0' : w (φ x₀) = 0 := h0
    rwa [h0', zero_mul] at hw1
  have hinj_φ : Function.Injective φ := AddMonoidAlgebra.mapDomain_injective hinc
  choose n a hba using exists_mul_pow_single_eq_faceMonoidAlgHom (R := R) hi hσ hτσ m₀ hm₀
  have hrec : ∀ w b,
      w b = faceBerkovichMap R hi hτσ w (a b) / (faceBerkovichMap R hi hτσ w x₀) ^ (n b) :=
    fun w b ↦ by
      rw [eq_div_iff (pow_ne_zero _ (hpos w).ne'), faceBerkovichMap_apply, faceBerkovichMap_apply,
        ← w.map_pow, ← map_mul, hba b]
  have hinj : Function.Injective (faceBerkovichMap R hi hτσ) := fun w₁ w₂ hw ↦
    BerkovichSeminorm.ext fun b ↦ by rw [hrec w₁ b, hrec w₂ b, hw]
  -- Step 2: Identify the image as the nonvanishing locus `{v | 0 < v x₀}`.
  have hrange : Set.range (faceBerkovichMap R hi hτσ) = {v | 0 < v x₀} := by
    refine Set.Subset.antisymm (fun _ ⟨w, hw⟩ ↦ hw ▸ hpos w) fun v hv ↦ ?_
    have hv_pos : 0 < v x₀ := hv
    have hwd : ∀ b k c, b * φ x₀ ^ k = φ c → v (a b) / v x₀ ^ n b = v c / v x₀ ^ k :=
      fun b k c hbc ↦ by
        have hv_eq : v (a b * x₀ ^ k) = v (c * x₀ ^ n b) := congrArg v <| hinj_φ <| by
          rw [map_mul, map_pow, ← hba b, map_mul, map_pow, ← hbc]; ring
        simp only [map_mul, v.map_pow] at hv_eq
        rwa [div_eq_div_iff (pow_ne_zero _ hv_pos.ne') (pow_ne_zero _ hv_pos.ne')]
    let f : AddMonoidAlgebra R (dualSemigroup hi τ) → ℝ := fun b ↦ v (a b) / v x₀ ^ n b
    have hf : IsBerkovichSeminorm f := by
      rw [isBerkovichSeminorm_iff]
      refine ⟨by change v (a 0) / v x₀ ^ n 0 = 0; rw [hwd 0 0 0 (by simp)]; simp,
        by change v (a 1) / v x₀ ^ n 1 = 1; rw [hwd 1 0 1 (by simp)]; simp,
        fun b ↦ div_nonneg (v.apply_nonneg _) (pow_nonneg hv_pos.le _),
        fun b ↦ by
          change v (a (-b)) / v x₀ ^ n (-b) = v (a b) / v x₀ ^ n b
          rw [hwd (-b) (n b) (-a b) (by rw [RingHom.map_neg, ← hba b, neg_mul])]; simp [v.map_neg],
        fun b₁ b₂ ↦ ?_, fun b₁ b₂ ↦ ?_⟩
      · change v (a (b₁ + b₂)) / v x₀ ^ n (b₁ + b₂) ≤ max (f b₁) (f b₂)
        rw [hwd (b₁ + b₂) (n b₁ + n b₂) (a b₁ * x₀ ^ n b₂ + a b₂ * x₀ ^ n b₁)
          (by rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hba b₁, ← hba b₂, pow_add]; ring)]
        have hpos12 : 0 < v x₀ ^ (n b₁ + n b₂) := pow_pos hv_pos _
        refine ((div_le_div_of_nonneg_right (v.map_add_le_max _ _) hpos12.le).trans_eq
          (max_div_div_right hpos12.le _ _).symm).trans_eq ?_
        congr 1
        · simp only [f, map_mul, v.map_pow, pow_add]
          exact mul_div_mul_right _ _ (pow_ne_zero _ hv_pos.ne')
        · simp only [f, map_mul, v.map_pow, pow_add, mul_comm (v x₀ ^ n b₁)]
          exact mul_div_mul_right _ _ (pow_ne_zero _ hv_pos.ne')
      · change v (a (b₁ * b₂)) / v x₀ ^ n (b₁ * b₂) = f b₁ * f b₂
        rw [hwd (b₁ * b₂) (n b₁ + n b₂) (a b₁ * a b₂)
          (by rw [map_mul, ← hba b₁, ← hba b₂, pow_add]; ring)]
        simp only [f, map_mul, pow_add]; ring
    refine ⟨BerkovichSeminorm.ofIsBerkovichSeminorm f hf, BerkovichSeminorm.ext fun c ↦ ?_⟩
    change v (a (φ c)) / v x₀ ^ n (φ c) = v c; rw [hwd (φ c) 0 c (by simp)]; simp
  -- Step 3: Deduce topological inducing and openness of the image.
  let toSub : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi τ)) →
      {v : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi σ)) | 0 < v x₀} :=
    fun w ↦ ⟨faceBerkovichMap R hi hτσ w, hpos w⟩
  let retCoe : {v : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi σ)) | 0 < v x₀} →
      (AddMonoidAlgebra R (dualSemigroup hi τ) → ℝ) := fun v b ↦ v.1 (a b) / v.1 x₀ ^ n b
  have hcomp_coe : retCoe ∘ toSub =
      (DFunLike.coe : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup hi τ)) → _) :=
    funext fun w ↦ funext fun b ↦ (hrec w b).symm
  have hind_toSub : Topology.IsInducing toSub :=
    Topology.IsInducing.of_comp (Continuous.subtype_mk (faceBerkovichMap R hi hτσ).continuous _)
      (continuous_pi fun b ↦
        ((BerkovichSeminorm.continuous_eval (a b)).comp continuous_subtype_val).div
          (((BerkovichSeminorm.continuous_eval x₀).comp continuous_subtype_val).pow (n b))
          fun v ↦ pow_ne_zero _ v.2.ne')
      (hcomp_coe.symm ▸ BerkovichSeminorm.isInducing_coe)
  exact ⟨⟨⟨Topology.IsInducing.subtypeVal.comp hind_toSub, hinj⟩,
    hrange ▸ isOpen_lt continuous_const (BerkovichSeminorm.continuous_eval x₀)⟩, hrange⟩

/-- For every face `τ ≼ σ` of a lattice-rational cone `σ`, `faceBerkovichMap R hi hτσ` is an open
topological embedding. -/
theorem IsLatticeRational.isOpenEmbedding_faceBerkovichMap (hi : IsIntegralLattice i)
    (hσ : TauCeti.Toric.IsLatticeRational i σ) (hτσ : τ.IsFaceOf σ) :
    IsOpenEmbedding (faceBerkovichMap R hi hτσ) := by
  obtain ⟨m₀, hm₀, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi hτσ
  exact (isOpenEmbedding_faceBerkovichMap_of_inf_ker_eq hi hσ.fg hτσ ⟨m₀, hm₀⟩ hcut).1

end FaceLocalization

/-! ### 3. Glued Hausdorff Berkovich Toric Space and Global Payne Fan Retraction -/

namespace Fan
section BerkovichToric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable (Φ : TauCeti.Toric.Fan i) (R : Type*) [CommRing R]

/-- Disjoint union `Σ σ : Φ.cones, BerkovichSeminorm (AddMonoidAlgebra R S_σ)` of affine Berkovich
toric charts of a finite fan `Φ`. -/
abbrev BerkovichChartSigma : Type _ :=
  Σ σ : Φ.cones, BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1))

/-- Overlap gluing relation on `BerkovichChartSigma Φ R`: `(σ, v) ~ (τ, w)` iff they come from a
common Berkovich seminorm on `R[S_{σ ⊓ τ}]` along the two face inclusions. -/
@[expose] def berkovichChartRel (p q : BerkovichChartSigma Φ R) : Prop :=
  ∃ u : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice (p.1.1 ⊓ q.1.1))),
    faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_left p.1.2 q.1.2) u = p.2 ∧
      faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_right p.1.2 q.1.2) u = q.2

/-- Explicit existential characterization of the gluing equivalence relation
`PaperLib.Toric.Fan.berkovichChartRel`. -/
@[grind =] theorem berkovichChartRel_iff (σ τ : Φ.cones)
    (v : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1)))
    (w : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice τ.1))) :
    berkovichChartRel Φ R ⟨σ, v⟩ ⟨τ, w⟩ ↔
      ∃ u : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice (σ.1 ⊓ τ.1))),
        faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) u = v ∧
          faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) u = w := Iff.rfl

private lemma comap_inclusion_faceBerkovichMap_eq_self {α β : PointedCone ℝ V}
    {hα : dualSemigroup Φ.lattice α ≤ dualSemigroup Φ.lattice β} {hαβ : α.IsFaceOf β}
    (w : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice β))) :
    faceBerkovichMap R Φ.lattice hαβ
        (w.comap (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hα))) = w := by
  rw [faceBerkovichMap_comap_inclusion Φ.lattice (PointedCone.IsFaceOf.refl β) hαβ hα w,
    faceBerkovichMap_id, ContinuousMap.id_apply]

/-- `PaperLib.Toric.Fan.berkovichChartRel` is an equivalence relation on
`BerkovichChartSigma Φ R`. -/
theorem equivalence_berkovichChartRel : Equivalence (berkovichChartRel Φ R) where
  refl := fun ⟨σ, v⟩ ↦ ⟨v.comap (AddMonoidAlgebra.mapDomainRingHom R
      (AddSubmonoid.inclusion (dualSemigroup_anti Φ.lattice (inf_idem σ.1).ge))),
    comap_inclusion_faceBerkovichMap_eq_self Φ R v,
    comap_inclusion_faceBerkovichMap_eq_self Φ R v⟩
  symm := fun {p q} h ↦ by
    rcases p with ⟨σ, v⟩; rcases q with ⟨τ, w⟩
    obtain ⟨u, hv, hw⟩ := (berkovichChartRel_iff Φ R σ τ v w).mp h
    let hinc : dualSemigroup Φ.lattice (τ.1 ⊓ σ.1) ≤ dualSemigroup Φ.lattice (σ.1 ⊓ τ.1) :=
      dualSemigroup_anti Φ.lattice (inf_comm σ.1 τ.1).le
    refine ⟨u.comap (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hinc)), ?_, ?_⟩
    · rw [← hw]
      exact faceBerkovichMap_comap_inclusion Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2)
        (Φ.inf_isFaceOf_left τ.2 σ.2) hinc u
    · rw [← hv]
      exact faceBerkovichMap_comap_inclusion Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2)
        (Φ.inf_isFaceOf_right τ.2 σ.2) hinc u
  trans := fun {p q r} h₁ h₂ ↦ by
    rcases p with ⟨σ, v⟩; rcases q with ⟨τ, w⟩; rcases r with ⟨ρ, z⟩
    obtain ⟨u₁, hv, hw₁⟩ := (berkovichChartRel_iff Φ R σ τ v w).mp h₁
    obtain ⟨u₂, hw₂, hz⟩ := (berkovichChartRel_iff Φ R τ ρ w z).mp h₂
    -- Step 1: Lift `w` to the triple intersection `η = σ ⊓ τ ⊓ ρ` via summed exposing characters.
    have hw_mem₁ : w ∈ Set.range (faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2)) :=
      ⟨u₁, hw₁⟩
    have hw_mem₂ : w ∈ Set.range (faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_left τ.2 ρ.2)) :=
      ⟨u₂, hw₂⟩
    have hη_τ : (σ.1 ⊓ τ.1 ⊓ ρ.1).IsFaceOf τ.1 :=
      (show (σ.1 ⊓ τ.1) ⊓ (τ.1 ⊓ ρ.1) = σ.1 ⊓ τ.1 ⊓ ρ.1 by ac_rfl) ▸
        (Φ.inf_isFaceOf_right σ.2 τ.2).inf_left (Φ.inf_isFaceOf_left τ.2 ρ.2)
    have hη_mem : w ∈ Set.range (faceBerkovichMap R Φ.lattice hη_τ) := by
      obtain ⟨m₁, hm₁, hcut₁⟩ := (Φ.isToricCone τ.2).rational.exists_mem_dualSemigroup_inf_ker_eq
        Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2)
      obtain ⟨m₂, hm₂, hcut₂⟩ := (Φ.isToricCone τ.2).rational.exists_mem_dualSemigroup_inf_ker_eq
        Φ.lattice (Φ.inf_isFaceOf_left τ.2 ρ.2)
      have hcut12 : τ.1 ⊓ PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter
          (m₁ + m₂))) = σ.1 ⊓ τ.1 ⊓ ρ.1 := by
        rw [map_add, PointedCone.inf_ker_add ((mem_dualSemigroup Φ.lattice m₁).mp hm₁)
          ((mem_dualSemigroup Φ.lattice m₂).mp hm₂), hcut₁, hcut₂]; ac_rfl
      rw [(isOpenEmbedding_faceBerkovichMap_of_inf_ker_eq (R := R) Φ.lattice
        (Φ.isToricCone τ.2).fg _ ⟨m₁, hm₁⟩ hcut₁).2] at hw_mem₁
      rw [(isOpenEmbedding_faceBerkovichMap_of_inf_ker_eq (R := R) Φ.lattice
        (Φ.isToricCone τ.2).fg _ ⟨m₂, hm₂⟩ hcut₂).2] at hw_mem₂
      have hw12 : 0 < w (AddMonoidAlgebra.single
          ⟨m₁ + m₂, (dualSemigroup Φ.lattice τ.1).add_mem hm₁ hm₂⟩ 1) := by
        have hmul : AddMonoidAlgebra.single
            (⟨m₁ + m₂, (dualSemigroup Φ.lattice τ.1).add_mem hm₁ hm₂⟩ :
              dualSemigroup Φ.lattice τ.1) (1 : R) =
            AddMonoidAlgebra.single ⟨m₁, hm₁⟩ 1 * AddMonoidAlgebra.single ⟨m₂, hm₂⟩ 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl
        rw [hmul, map_mul]; exact mul_pos hw_mem₁ hw_mem₂
      exact (isOpenEmbedding_faceBerkovichMap_of_inf_ker_eq (R := R) Φ.lattice
        (Φ.isToricCone τ.2).fg hη_τ
        ⟨m₁ + m₂, (dualSemigroup Φ.lattice τ.1).add_mem hm₁ hm₂⟩ hcut12).2.symm ▸ hw12
    -- Step 2: Match `uη` with `u₁` and `u₂` by injectivity and push forward to `σ ⊓ ρ`.
    obtain ⟨uη, huη⟩ := hη_mem
    have hη_στ : (σ.1 ⊓ τ.1 ⊓ ρ.1).IsFaceOf (σ.1 ⊓ τ.1) :=
      (PointedCone.IsFaceOf.isFaceOf_iff_le hη_τ (Φ.inf_isFaceOf_right σ.2 τ.2)).mpr inf_le_left
    have hη_τρ : (σ.1 ⊓ τ.1 ⊓ ρ.1).IsFaceOf (τ.1 ⊓ ρ.1) :=
      (PointedCone.IsFaceOf.isFaceOf_iff_le hη_τ (Φ.inf_isFaceOf_left τ.2 ρ.2)).mpr
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    have hu₁_eq : faceBerkovichMap R Φ.lattice hη_στ uη = u₁ :=
      (IsLatticeRational.isOpenEmbedding_faceBerkovichMap Φ.lattice
        (Φ.isToricCone τ.2).rational (Φ.inf_isFaceOf_right σ.2 τ.2)).injective <| by
        rw [← ContinuousMap.comp_apply, faceBerkovichMap_comp, huη, ← hw₁]
    have hu₂_eq : faceBerkovichMap R Φ.lattice hη_τρ uη = u₂ :=
      (IsLatticeRational.isOpenEmbedding_faceBerkovichMap Φ.lattice
        (Φ.isToricCone τ.2).rational (Φ.inf_isFaceOf_left τ.2 ρ.2)).injective <| by
        rw [← ContinuousMap.comp_apply, faceBerkovichMap_comp, huη, ← hw₂]
    have hη_σρ : (σ.1 ⊓ τ.1 ⊓ ρ.1).IsFaceOf (σ.1 ⊓ ρ.1) :=
      (PointedCone.IsFaceOf.isFaceOf_iff_le (hη_στ.trans (Φ.inf_isFaceOf_left σ.2 τ.2))
        (Φ.inf_isFaceOf_left σ.2 ρ.2)).mpr (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    exact ⟨faceBerkovichMap R Φ.lattice hη_σρ uη,
      by rw [← ContinuousMap.comp_apply, faceBerkovichMap_comp, ← hv, ← hu₁_eq,
          ← ContinuousMap.comp_apply, faceBerkovichMap_comp],
      by rw [← ContinuousMap.comp_apply, faceBerkovichMap_comp, ← hz, ← hu₂_eq,
          ← ContinuousMap.comp_apply, faceBerkovichMap_comp]⟩

/-- Setoid on `BerkovichChartSigma Φ R` defined by `PaperLib.Toric.Fan.berkovichChartRel`. -/
@[expose] def berkovichChartSetoid : Setoid (BerkovichChartSigma Φ R) :=
  ⟨berkovichChartRel Φ R, equivalence_berkovichChartRel Φ R⟩

/-- The glued Berkovich toric space `M_Berk(X_{Φ, R})` associated to a finite toric fan `Φ` over a
commutative ring `R`. -/
@[expose] def BerkovichToric : Type _ := Quotient (berkovichChartSetoid Φ R)

/-- Quotient topology on `BerkovichToric Φ R` glued from the affine Berkovich charts. -/
noncomputable instance instTopologicalSpaceBerkovichToric :
    TopologicalSpace (BerkovichToric Φ R) := instTopologicalSpaceQuotient

/-- Canonical chart map `ι_σ^Berk : C(M_Berk(R[S_σ]), M_Berk(X_{Φ, R}))` for `σ : Φ.cones`. -/
@[expose] noncomputable def berkovichChart (σ : Φ.cones) :
    C(BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1)),
      BerkovichToric Φ R) where
  toFun v := Quotient.mk (berkovichChartSetoid Φ R) ⟨σ, v⟩
  continuous_toFun := continuous_quotient_mk'.comp continuous_sigmaMk

/-- Definitional unfolding of `PaperLib.Toric.Fan.berkovichChart`. -/
theorem berkovichChart_def (σ : Φ.cones)
    (v : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1))) :
    berkovichChart Φ R σ v = Quotient.mk (berkovichChartSetoid Φ R) ⟨σ, v⟩ := rfl

/-- Every point of `BerkovichToric Φ R` lies in some affine Berkovich chart `berkovichChart Φ R σ`.
-/
theorem exists_berkovichChart_eq (p : BerkovichToric Φ R) :
    ∃ (σ : Φ.cones) (v : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1))),
      berkovichChart Φ R σ v = p :=
  Quotient.inductionOn p fun ⟨σ, v⟩ ↦ ⟨σ, v, rfl⟩

/-- Equality of Berkovich chart images characterized by overlap lift to `M_Berk(R[S_{σ ⊓ τ}])`. -/
@[grind =] theorem berkovichChart_eq_berkovichChart_iff {σ τ : Φ.cones}
    (v : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1)))
    (w : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice τ.1))) :
    berkovichChart Φ R σ v = berkovichChart Φ R τ w ↔
      ∃ u : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice (σ.1 ⊓ τ.1))),
        faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) u = v ∧
          faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) u = w := Quotient.eq

/-- Compatibility of `berkovichChart Φ R` with face localization maps `faceBerkovichMap`. -/
@[simp, grind =] theorem berkovichChart_faceBerkovichMap {τ σ : Φ.cones} (h : τ.1.IsFaceOf σ.1)
    (w : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice τ.1))) :
    berkovichChart Φ R σ (faceBerkovichMap R Φ.lattice h w) = berkovichChart Φ R τ w := by
  rw [berkovichChart_eq_berkovichChart_iff]
  let hinc := dualSemigroup_anti Φ.lattice (inf_eq_right.mpr h.le).ge
  refine ⟨w.comap (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hinc)),
    faceBerkovichMap_comap_inclusion Φ.lattice h (Φ.inf_isFaceOf_left σ.2 τ.2) hinc w,
    comap_inclusion_faceBerkovichMap_eq_self Φ R w⟩

/-- Each affine Berkovich chart map `berkovichChart Φ R σ` is injective. -/
theorem injective_berkovichChart (σ : Φ.cones) :
    Function.Injective (berkovichChart Φ R σ) := by
  intro v w hvw; obtain ⟨u, rfl, rfl⟩ := (berkovichChart_eq_berkovichChart_iff Φ R v w).mp hvw
  rfl

/-- Open-set criterion on `BerkovichToric Φ R` in terms of affine chart preimages. -/
theorem isOpen_berkovichToric_iff (U : Set (BerkovichToric Φ R)) :
    IsOpen U ↔ ∀ σ : Φ.cones, IsOpen (berkovichChart Φ R σ ⁻¹' U) :=
  isOpen_coinduced.trans isOpen_sigma_iff

/-- Every affine Berkovich chart map `berkovichChart Φ R σ` is an open topological embedding. -/
theorem isOpenEmbedding_berkovichChart (σ : Φ.cones) :
    IsOpenEmbedding (berkovichChart Φ R σ) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (berkovichChart Φ R σ).continuous
    (injective_berkovichChart Φ R σ) fun W hW ↦ (isOpen_berkovichToric_iff Φ R _).mpr fun τ ↦ ?_
  have hpre : berkovichChart Φ R τ ⁻¹' (berkovichChart Φ R σ '' W) =
      faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) ''
        (faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) ⁻¹' W) := by
    ext w; simp only [Set.mem_preimage, Set.mem_image, berkovichChart_eq_berkovichChart_iff]
    exact ⟨fun ⟨v, hvW, u, huv, huw⟩ ↦ ⟨u, huv.symm ▸ hvW, huw⟩,
      fun ⟨u, huW, huw⟩ ↦ ⟨_, huW, u, rfl, huw⟩⟩
  rw [hpre]
  exact (IsLatticeRational.isOpenEmbedding_faceBerkovichMap Φ.lattice
    (Φ.isToricCone τ.2).rational (Φ.inf_isFaceOf_right σ.2 τ.2)).isOpenMap _
    (hW.preimage (faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2)).continuous)

/-- Closedness of the Berkovich overlap relation in `M_Berk(R[S_σ]) × M_Berk(R[S_τ])` via cone
separation. -/
theorem isClosed_setOf_berkovichChart_eq (σ τ : Φ.cones) :
    IsClosed {p : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1)) ×
        BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice τ.1)) |
      berkovichChart Φ R σ p.1 = berkovichChart Φ R τ p.2} := by
  -- Step 1: Choose a separating character `m₀ ∈ S_σ ∩ (-S_τ)` cutting out `σ ⊓ τ`.
  obtain ⟨m₀, hm₀, hneg_m₀, hcut_σ, _⟩ := exists_mem_dualSemigroup_neg_mem_dualSemigroup_inf_ker_eq
    Φ.lattice (Φ.isToricCone σ.2).rational (Φ.isToricCone τ.2).rational
    (Φ.inf_isFaceOf_left σ.2 τ.2) (Φ.inf_isFaceOf_right σ.2 τ.2)
  let ms : dualSemigroup Φ.lattice σ.1 := ⟨m₀, hm₀⟩
  let mt : dualSemigroup Φ.lattice τ.1 := ⟨-m₀, hneg_m₀⟩
  let embM_σ := AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup Φ.lattice σ.1).subtype
  let embM_τ := AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup Φ.lattice τ.1).subtype
  let embM_ω := AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup Φ.lattice (σ.1 ⊓ τ.1)).subtype
  have hinj_ω : Function.Injective embM_ω :=
    AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  have hcomm_σ : ∀ x, embM_ω (faceMonoidAlgHom R Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) x) =
      embM_σ x := RingHom.congr_fun (AddMonoidAlgebra.mapDomainRingHom_comp (R := R)
      (dualSemigroup Φ.lattice (σ.1 ⊓ τ.1)).subtype (AddSubmonoid.inclusion _)).symm
  have hcomm_τ : ∀ y, embM_ω (faceMonoidAlgHom R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) y) =
      embM_τ y := RingHom.congr_fun (AddMonoidAlgebra.mapDomainRingHom_comp (R := R)
      (dualSemigroup Φ.lattice (σ.1 ⊓ τ.1)).subtype (AddSubmonoid.inclusion _)).symm
  have hms_M : embM_σ (AddMonoidAlgebra.single ms 1) = AddMonoidAlgebra.single m₀ 1 := by
    simp [embM_σ, ms]
  have hmt_M : embM_τ (AddMonoidAlgebra.single mt 1) = AddMonoidAlgebra.single (-m₀) 1 := by
    simp [embM_τ, mt]
  have hunit_ω : ∀ u, faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) u
      (AddMonoidAlgebra.single ms 1) *
      faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) u
        (AddMonoidAlgebra.single mt 1) = 1 := fun u ↦ by
    rw [faceBerkovichMap_apply, faceBerkovichMap_apply, ← map_mul]
    have hmul : faceMonoidAlgHom R Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2)
        (AddMonoidAlgebra.single ms 1) *
        faceMonoidAlgHom R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2)
          (AddMonoidAlgebra.single mt 1) = 1 := hinj_ω <| by
      rw [map_mul, map_one, hcomm_σ, hcomm_τ, hms_M, hmt_M, AddMonoidAlgebra.single_mul_single,
        add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
    rw [hmul, map_one]
  -- Step 2: Characterize the overlap locus by closed evaluation equations.
  have heq : {p : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1)) ×
        BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice τ.1)) |
      berkovichChart Φ R σ p.1 = berkovichChart Φ R τ p.2} =
      {p | p.1 (AddMonoidAlgebra.single ms 1) * p.2 (AddMonoidAlgebra.single mt 1) = 1} ∩
        ⋂ (f : AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1))
          (g : AddMonoidAlgebra R (dualSemigroup Φ.lattice τ.1)) (r : ℕ)
          (_ : embM_σ f * AddMonoidAlgebra.single (-m₀) 1 ^ r = embM_τ g),
          {p | p.1 f * p.2 (AddMonoidAlgebra.single mt 1) ^ r = p.2 g} := by
    ext ⟨v, w⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      berkovichChart_eq_berkovichChart_iff]
    refine ⟨?_, fun ⟨hunit, hrel⟩ ↦ ?_⟩
    · rintro ⟨u, rfl, rfl⟩
      refine ⟨hunit_ω u, fun f g r hfgr ↦ ?_⟩
      rw [faceBerkovichMap_apply, faceBerkovichMap_apply, faceBerkovichMap_apply, ← u.map_pow,
        ← map_mul, ← map_pow]
      exact congrArg u (hinj_ω (by rwa [map_mul, hcomm_σ, hcomm_τ, hcomm_τ, map_pow, hmt_M]))
    · have hv_pos : 0 < v (AddMonoidAlgebra.single ms 1) :=
        lt_of_le_of_ne (v.apply_nonneg _)
          (Ne.symm fun h0 ↦ zero_ne_one (by rw [h0, zero_mul] at hunit; exact hunit))
      obtain ⟨u, hu_v⟩ : v ∈ Set.range (faceBerkovichMap R Φ.lattice
          (Φ.inf_isFaceOf_left σ.2 τ.2)) := by
        rw [(isOpenEmbedding_faceBerkovichMap_of_inf_ker_eq (R := R) Φ.lattice
          (Φ.isToricCone σ.2).fg (Φ.inf_isFaceOf_left σ.2 τ.2) ms hcut_σ).2]
        exact hv_pos
      refine ⟨u, hu_v, BerkovichSeminorm.ext fun g ↦ ?_⟩
      obtain ⟨r, f, hgf⟩ := exists_mul_pow_single_eq_faceMonoidAlgHom (R := R) Φ.lattice
        (Φ.isToricCone σ.2).fg (Φ.inf_isFaceOf_left σ.2 τ.2) ms hcut_σ
        (faceMonoidAlgHom R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) g)
      have hgf_M : embM_τ g * AddMonoidAlgebra.single m₀ 1 ^ r = embM_σ f := by
        have h1 := congrArg embM_ω hgf
        rwa [map_mul, map_pow embM_ω, hcomm_τ, hcomm_σ, hcomm_σ, hms_M] at h1
      have hfgr : embM_σ f * AddMonoidAlgebra.single (-m₀) 1 ^ r = embM_τ g := by
        rw [← hgf_M, mul_assoc, ← mul_pow, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
          mul_one, ← AddMonoidAlgebra.one_def, one_pow, mul_one]
      have hvw_rel := hrel f g r hfgr
      rw [← hu_v] at hvw_rel hunit
      have hw_eq : w (AddMonoidAlgebra.single mt 1) =
          faceBerkovichMap R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) u
            (AddMonoidAlgebra.single mt 1) :=
        mul_left_cancel₀ (hu_v ▸ hv_pos.ne') (hunit.trans (hunit_ω u).symm)
      have huf : faceMonoidAlgHom R Φ.lattice (Φ.inf_isFaceOf_left σ.2 τ.2) f *
          faceMonoidAlgHom R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2)
            (AddMonoidAlgebra.single mt 1) ^ r =
          faceMonoidAlgHom R Φ.lattice (Φ.inf_isFaceOf_right σ.2 τ.2) g :=
        hinj_ω (by rwa [map_mul, map_pow embM_ω, hcomm_σ, hcomm_τ, hcomm_τ, hmt_M])
      rw [← hvw_rel, hw_eq, faceBerkovichMap_apply, faceBerkovichMap_apply, faceBerkovichMap_apply,
        ← u.map_pow, ← map_mul, huf]
  -- Step 3: Conclude closedness from continuity of evaluation.
  rw [heq]
  exact (isClosed_eq (((BerkovichSeminorm.continuous_eval _).comp continuous_fst).mul
      ((BerkovichSeminorm.continuous_eval _).comp continuous_snd)) continuous_const).inter
    (isClosed_iInter fun f ↦ isClosed_iInter fun g ↦ isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦
      isClosed_eq (((BerkovichSeminorm.continuous_eval f).comp continuous_fst).mul
        (((BerkovichSeminorm.continuous_eval _).comp continuous_snd).pow r))
        ((BerkovichSeminorm.continuous_eval g).comp continuous_snd))

/-- The glued Berkovich toric space `BerkovichToric Φ R` is Hausdorff (`T2Space`). -/
instance instT2SpaceBerkovichToric : T2Space (BerkovichToric Φ R) where
  t2 p q hpq := by
    obtain ⟨σ, v, rfl⟩ := exists_berkovichChart_eq Φ R p
    obtain ⟨τ, w, rfl⟩ := exists_berkovichChart_eq Φ R q
    obtain ⟨U, W, hU, hW, hvU, hwW, hUW⟩ :=
      isOpen_prod_iff.mp (isClosed_setOf_berkovichChart_eq Φ R σ τ).isOpen_compl v w hpq
    refine ⟨berkovichChart Φ R σ '' U, berkovichChart Φ R τ '' W,
      (isOpenEmbedding_berkovichChart Φ R σ).isOpenMap U hU,
      (isOpenEmbedding_berkovichChart Φ R τ).isOpenMap W hW,
      ⟨v, hvU, rfl⟩, ⟨w, hwW, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨v', hv', rfl⟩ ⟨w', hw', hvw'⟩
    have hnot : (v', w') ∈ {r :
        BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1)) ×
          BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice τ.1)) |
      berkovichChart Φ R σ r.1 = berkovichChart Φ R τ r.2}ᶜ := hUW ⟨hv', hw'⟩
    exact hnot hvw'.symm

/-- Global toric Berkovich tropicalization `trop_{R, Φ} : C(M_Berk(X_{Φ, R}), N(Φ))`. -/
@[expose] noncomputable def berkovichTropMap : C(BerkovichToric Φ R, Φ.ExtendedTrop) where
  toFun := Quotient.lift
    (fun p : BerkovichChartSigma Φ R ↦
      Φ.chartι p.1 (BerkovichSeminorm.monoidAlgTrop R (dualSemigroup Φ.lattice p.1.1) p.2))
    fun p q hpq ↦ by
      rcases p with ⟨σ, v⟩; rcases q with ⟨τ, w⟩
      obtain ⟨u, rfl, rfl⟩ := (berkovichChartRel_iff Φ R σ τ v w).mp hpq
      rw [monoidAlgTrop_faceBerkovichMap, monoidAlgTrop_faceBerkovichMap,
        TauCeti.Toric.Fan.chartι_eq_chartι_iff]
      exact ⟨_, rfl, rfl⟩
  continuous_toFun := continuous_coinduced_dom.mpr <| continuous_sigma fun σ ↦
    (Φ.chartι σ).continuous.comp
      (BerkovichSeminorm.monoidAlgTrop R (dualSemigroup Φ.lattice σ.1)).continuous

/-- Definitional unfolding of `PaperLib.Toric.Fan.berkovichTropMap`. -/
theorem berkovichTropMap_def :
    (berkovichTropMap Φ R : BerkovichToric Φ R → Φ.ExtendedTrop) =
      Quotient.lift
        (fun p : BerkovichChartSigma Φ R ↦
          Φ.chartι p.1 (BerkovichSeminorm.monoidAlgTrop R (dualSemigroup Φ.lattice p.1.1) p.2))
        (fun p q hpq ↦ by
          rcases p with ⟨σ, v⟩; rcases q with ⟨τ, w⟩
          obtain ⟨u, rfl, rfl⟩ := (berkovichChartRel_iff Φ R σ τ v w).mp hpq
          rw [monoidAlgTrop_faceBerkovichMap, monoidAlgTrop_faceBerkovichMap,
            TauCeti.Toric.Fan.chartι_eq_chartι_iff]
          exact ⟨_, rfl, rfl⟩) := rfl

/-- Compatibility of `berkovichTropMap Φ R` with the affine Berkovich chart maps
`berkovichChart Φ R σ`. -/
@[simp, grind =] theorem berkovichTropMap_berkovichChart (σ : Φ.cones)
    (v : BerkovichSeminorm (AddMonoidAlgebra R (dualSemigroup Φ.lattice σ.1))) :
    berkovichTropMap Φ R (berkovichChart Φ R σ v) =
      Φ.chartι σ (BerkovichSeminorm.monoidAlgTrop R (dualSemigroup Φ.lattice σ.1) v) := rfl

variable {R} in
/-- Global Payne Gauss skeleton section `σ_{v₀, Φ} : C(N(Φ), M_Berk(X_{Φ, R}))`. -/
@[expose] noncomputable def berkovichGaussSkeleton (v₀ : BerkovichSeminorm R) :
    C(Φ.ExtendedTrop, BerkovichToric Φ R) where
  toFun := Quotient.lift
    (fun p : Φ.ChartSigma ↦ berkovichChart Φ R p.1 (BerkovichSeminorm.gaussSkeleton v₀ p.2))
    fun p q hpq ↦ by
      rcases p with ⟨σ, x⟩; rcases q with ⟨τ, y⟩
      obtain ⟨z, rfl, rfl⟩ := (Φ.chartRel_iff σ τ x y).mp hpq
      rw [← faceBerkovichMap_gaussSkeleton, ← faceBerkovichMap_gaussSkeleton,
        berkovichChart_eq_berkovichChart_iff]
      exact ⟨BerkovichSeminorm.gaussSkeleton v₀ z, rfl, rfl⟩
  continuous_toFun := continuous_coinduced_dom.mpr <| continuous_sigma fun σ ↦
    (berkovichChart Φ R σ).continuous.comp (BerkovichSeminorm.continuous_gaussSkeleton v₀)

variable {R} in
/-- Definitional unfolding of `PaperLib.Toric.Fan.berkovichGaussSkeleton`. -/
theorem berkovichGaussSkeleton_def (v₀ : BerkovichSeminorm R) :
    (berkovichGaussSkeleton Φ v₀ : Φ.ExtendedTrop → BerkovichToric Φ R) =
      Quotient.lift
        (fun p : Φ.ChartSigma ↦ berkovichChart Φ R p.1 (BerkovichSeminorm.gaussSkeleton v₀ p.2))
        (fun p q hpq ↦ by
          rcases p with ⟨σ, x⟩; rcases q with ⟨τ, y⟩
          obtain ⟨z, rfl, rfl⟩ := (Φ.chartRel_iff σ τ x y).mp hpq
          rw [← faceBerkovichMap_gaussSkeleton, ← faceBerkovichMap_gaussSkeleton,
            berkovichChart_eq_berkovichChart_iff]
          exact ⟨BerkovichSeminorm.gaussSkeleton v₀ z, rfl, rfl⟩) := rfl

variable {R} in
/-- Compatibility of `berkovichGaussSkeleton Φ v₀` with the tropical chart maps `Φ.chartι σ`. -/
@[simp, grind =] theorem berkovichGaussSkeleton_chart (v₀ : BerkovichSeminorm R) (σ : Φ.cones)
    (x : AffineExtendedTrop (dualSemigroup Φ.lattice σ.1)) :
    berkovichGaussSkeleton Φ v₀ (Φ.chartι σ x) =
      berkovichChart Φ R σ (BerkovichSeminorm.gaussSkeleton v₀ x) := rfl

variable {R} in
/-- `berkovichGaussSkeleton Φ v₀` is a right inverse (section) to `berkovichTropMap Φ R`. -/
@[simp, grind =] theorem berkovichTropMap_berkovichGaussSkeleton (v₀ : BerkovichSeminorm R)
    (p : Φ.ExtendedTrop) : berkovichTropMap Φ R (berkovichGaussSkeleton Φ v₀ p) = p := by
  obtain ⟨σ, x, rfl⟩ := Φ.exists_chartι_eq p
  rw [berkovichGaussSkeleton_chart, berkovichTropMap_berkovichChart,
    BerkovichSeminorm.monoidAlgTrop_gaussSkeleton]

/-- Global surjectivity of `berkovichTropMap Φ R` whenever `BerkovichSeminorm R` is nonempty. -/
theorem surjective_berkovichTropMap (hR : Nonempty (BerkovichSeminorm R)) :
    Function.Surjective (berkovichTropMap Φ R) := by
  obtain ⟨v₀⟩ := hR
  exact Function.RightInverse.surjective (berkovichTropMap_berkovichGaussSkeleton Φ v₀)

variable {R} in
/-- Global Payne Toric Retraction: `berkovichGaussSkeleton Φ v₀` is a closed embedding. -/
theorem isClosedEmbedding_berkovichGaussSkeleton (v₀ : BerkovichSeminorm R) :
    Topology.IsClosedEmbedding (berkovichGaussSkeleton Φ v₀) :=
  Function.LeftInverse.isClosedEmbedding (berkovichTropMap_berkovichGaussSkeleton Φ v₀)
    (berkovichTropMap Φ R).continuous (berkovichGaussSkeleton Φ v₀).continuous

/-- Non-vacuity witness: `BerkovichToric Φ R` is nontrivial whenever `Φ.ExtendedTrop` is nontrivial
and `BerkovichSeminorm R` is nonempty. -/
theorem nontrivial_berkovichToric [Nontrivial Φ.ExtendedTrop]
    (hR : Nonempty (BerkovichSeminorm R)) : Nontrivial (BerkovichToric Φ R) := by
  obtain ⟨v₀⟩ := hR
  exact (Function.LeftInverse.injective
    (berkovichTropMap_berkovichGaussSkeleton Φ v₀)).nontrivial

end BerkovichToric
end Fan
end PaperLib.Toric
