module

public import TauCeti.AlgebraicGeometry.Blowup.BaseChange

import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Affine Admissible Blowups Turning Birational Morphisms into Open Immersions

Given an injective finite-type homomorphism `φ : B →+* A` of integral domains and nonzero elements
`g₁, …, gₛ ∈ B` such that `Spec A ⟶ Spec B` restricts to an open immersion over each basic open
`D(gₗ)`, we construct a finitely generated ideal `I : Ideal B` containing a power of each `gₗ` such
that the affine blowup comparison `Proj A[(I·A)t] ⟶ Proj B[It]` is an open immersion.

Over each `D(gₗ)`, quasi-compactness of the open range of `Spec A[1/gₗ] ↪ Spec B[1/gₗ]` yields
finitely many nonzero `h_{l,j} ∈ B` and `c_{l,j} ∈ A` with `∑_j h_{l,j} c_{l,j} = gₗ^{kₗ}` and
`gₗ^{Mₗ} h_{l,j} aᵢ ∈ B` for generators `aᵢ` of `A` over `B`. Blowing up the ideal spanned by
`{gₗ^{Mₗ + kₗ}} ∪ {gₗ^{Mₗ} h_{l,j} aᵢ}` avoids `⋃_l D(gₗ)` and turns every affine chart of the
strict transform into an explicit open immersion.

## Main declarations

- `AlgebraicGeometry.NonarchimedeanMongeAmpere.isOpenImmersion_SpecMap_of_finite_away`: finite
  away-localization criterion for `Spec.map ψ` to be an open immersion.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.affineBlowupChartMap`,
  `injective_affineBlowupChartMap`, `affineBlowupι_comp_baseChangeHom_fst`,
  `isOpenImmersion_affineBlowupBaseChangeHom_fst`: affine blowup chart comparison maps.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.exists_ideal_affineBlowup_isOpenImmersion`: affine
  admissible blowup open-immersion theorem.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.NonarchimedeanMongeAmpere

/-! ### Open-immersion criterion for `Spec.map` from a finite basic-open cover -/

/-- If `ψ : R →+* S` induces `IsLocalization.Away (w j) (Localization.Away (ψ (w j)))` for
elements `w j ∈ R` whose images generate the unit ideal of `S`, then `Spec.map ψ` is an open
immersion. -/
theorem isOpenImmersion_SpecMap_of_finite_away {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) {ι : Type*} (w : ι → R)
    (hspan : Ideal.span (Set.range (fun j ↦ ψ (w j))) = ⊤)
    (hloc : ∀ j,
      let _ : Algebra R (Localization.Away (ψ (w j))) :=
        ((algebraMap S (Localization.Away (ψ (w j)))).comp ψ).toAlgebra
      IsLocalization.Away (w j) (Localization.Away (ψ (w j)))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ)) := by
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom ψ)
  refine IsZariskiLocalAtTarget.of_forall_source_exists_preimage f fun x ↦ ?_
  have hex : ∃ j, ψ (w j) ∉ x.asIdeal := by
    by_contra hall
    push Not at hall
    have hle : Ideal.span (Set.range (fun j ↦ ψ (w j))) ≤ x.asIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hall j
    rw [hspan] at hle
    exact x.isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨j, hj⟩ := hex
  let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen (w j)
  have hxU : x ∈ f ⁻¹ᵁ U := by
    change x ∈ f ⁻¹ᵁ PrimeSpectrum.basicOpen (w j)
    rw [SpecMap_preimage_basicOpen]
    exact hj
  refine ⟨U, hxU, ?_⟩
  let gS : Spec (.of (Localization.Away (ψ (w j)))) ⟶ Spec (.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (ψ (w j)))))
  let gR : Spec (.of (Localization.Away (w j))) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (w j))))
  let _ : Algebra R (Localization.Away (ψ (w j))) :=
    ((algebraMap S (Localization.Away (ψ (w j)))).comp ψ).toAlgebra
  have _ : IsLocalization.Away (w j) (Localization.Away (ψ (w j))) := hloc j
  let eAlg : Localization.Away (w j) ≃ₐ[R] Localization.Away (ψ (w j)) :=
    IsLocalization.algEquiv (Submonoid.powers (w j)) _ _
  have hcomp : gS ≫ f = Spec.map eAlg.toRingEquiv.toCommRingCatIso.hom ≫ gR := by
    dsimp only [gS, gR, f]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact (eAlg.commutes r).symm
  have hgS_range : gS.opensRange = f ⁻¹ᵁ U := by
    rw [SpecMap_preimage_basicOpen]
    exact Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of S) (ψ (w j))
  have hgR_range : gR.opensRange = U :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) (w j)
  have hpb : IsPullback (Spec.map eAlg.toRingEquiv.toCommRingCatIso.hom) gS gR f :=
    IsOpenImmersion.isPullback _ _ _ _ hcomp (by rw [hgS_range, hgR_range])
  have hopen_iso : IsOpenImmersion (Spec.map eAlg.toRingEquiv.toCommRingCatIso.hom) :=
    inferInstance
  have hopen_res : IsOpenImmersion (f ∣_ gR.opensRange) := by
    refine (MorphismProperty.arrow_mk_iso_iff @IsOpenImmersion
      (morphismRestrictOpensRange f gR)).mpr ?_
    rw [← hpb.flip.isoPullback_hom_snd] at hopen_iso
    exact (MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion _ _).mp hopen_iso
  rw [← hgR_range, ← morphismRestrict_ι]
  infer_instance

/-! ### Chart-level comparison of affine blowups -/

section AffineBlowupChart

variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]

private noncomputable def awayLiftMap (u : B) :
    Localization.Away u →+* Localization.Away (algebraMap B A u) :=
  IsLocalization.Away.lift u
    (g := (algebraMap A (Localization.Away (algebraMap B A u))).comp (algebraMap B A))
    (by
      simpa only [RingHom.comp_apply] using
        IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (algebraMap B A u)) (algebraMap B A u))

private theorem awayLiftMap_algebraMap (u b : B) :
    awayLiftMap (A := A) u (algebraMap B (Localization.Away u) b) =
      algebraMap A (Localization.Away (algebraMap B A u)) (algebraMap B A b) :=
  IsLocalization.Away.lift_eq u _ b

private theorem awayLiftMap_divBy (u b : B) :
    awayLiftMap (A := A) u (TauCeti.Localization.divBy b u) =
      TauCeti.Localization.divBy (algebraMap B A b) (algebraMap B A u) := by
  let φ := algebraMap B A
  apply (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (φ u)) (φ u)).mul_left_cancel
  calc algebraMap A (Localization.Away (φ u)) (φ u) *
        awayLiftMap (A := A) u (TauCeti.Localization.divBy b u)
      = awayLiftMap (A := A) u
          (algebraMap B (Localization.Away u) u * TauCeti.Localization.divBy b u) := by
        rw [map_mul, awayLiftMap_algebraMap]
    _ = awayLiftMap (A := A) u (algebraMap B (Localization.Away u) b) := by
        rw [TauCeti.Localization.algebraMap_mul_divBy]
    _ = algebraMap A (Localization.Away (φ u)) (φ b) := awayLiftMap_algebraMap u b
    _ = algebraMap A (Localization.Away (φ u)) (φ u) *
          TauCeti.Localization.divBy (φ b) (φ u) := by
        rw [TauCeti.Localization.algebraMap_mul_divBy]

/-- The natural ring homomorphism `B[I/u] →+* A[(I·A)/(φ u)]` induced by `φ = algebraMap B A`
on affine blowup charts. -/
def affineBlowupChartMap (I : Ideal B) (u : B) :
    I.affineBlowup u (Localization.Away u) →+*
      (I.map (algebraMap B A)).affineBlowup (algebraMap B A u)
        (Localization.Away (algebraMap B A u)) :=
  let φ := algebraMap B A
  have hmem : ∀ w ∈ I.affineBlowup u (Localization.Away u),
      awayLiftMap (A := A) u w ∈ (I.map φ).affineBlowup (φ u) (Localization.Away (φ u)) := by
    intro w hw
    rw [Ideal.affineBlowup_def] at hw
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨b, hb, rfl⟩
      rw [awayLiftMap_divBy]
      exact Ideal.divBy_mem_affineBlowup (Ideal.mem_map_of_mem φ hb)
    · intro b
      rw [awayLiftMap_algebraMap]
      exact Subalgebra.algebraMap_mem _ (φ b)
    · intro y z _ _ hy hz
      rw [map_add]
      exact add_mem hy hz
    · intro y z _ _ hy hz
      rw [map_mul]
      exact mul_mem hy hz
  ((awayLiftMap (A := A) u).comp (I.affineBlowup u (Localization.Away u)).val.toRingHom).codRestrict
    ((I.map φ).affineBlowup (φ u) (Localization.Away (φ u))).toSubring
    fun x ↦ hmem x.1 x.2

private theorem coe_affineBlowupChartMap_divBy (I : Ideal B) (u b : B)
    (hb : TauCeti.Localization.divBy b u ∈ I.affineBlowup u (Localization.Away u)) :
    ((affineBlowupChartMap (A := A) I u ⟨TauCeti.Localization.divBy b u, hb⟩ :
      (I.map (algebraMap B A)).affineBlowup (algebraMap B A u)
        (Localization.Away (algebraMap B A u))) : Localization.Away (algebraMap B A u)) =
      TauCeti.Localization.divBy (algebraMap B A b) (algebraMap B A u) :=
  awayLiftMap_divBy u b

private theorem affineBlowupChartMap_algebraMap (I : Ideal B) (u b : B) :
    affineBlowupChartMap (A := A) I u
      (algebraMap B (I.affineBlowup u (Localization.Away u)) b) =
      algebraMap A
        ((I.map (algebraMap B A)).affineBlowup (algebraMap B A u)
          (Localization.Away (algebraMap B A u)))
        (algebraMap B A b) :=
  Subtype.ext (awayLiftMap_algebraMap u b)

/-- For an injective `algebraMap B A` between integral domains and `u ≠ 0`, `affineBlowupChartMap`
is injective. -/
theorem injective_affineBlowupChartMap [IsDomain A]
    (hinj : Function.Injective (algebraMap B A)) (I : Ideal B) {u : B} (hu0 : u ≠ 0) :
    Function.Injective (affineBlowupChartMap (A := A) I u) := by
  intro x y hxy
  have hval : awayLiftMap (A := A) u x.1 = awayLiftMap (A := A) u y.1 :=
    congrArg Subtype.val hxy
  obtain ⟨⟨bx, kx⟩, hbx⟩ := IsLocalization.surj (Submonoid.powers u) x.1
  obtain ⟨⟨by_, ky⟩, hby⟩ := IsLocalization.surj (Submonoid.powers u) y.1
  rcases kx with ⟨_, nx, rfl⟩
  rcases ky with ⟨_, ny, rfl⟩
  apply Subtype.ext
  have hφu : algebraMap B A u ≠ 0 := fun h0 ↦ hu0 (hinj (by simpa using h0))
  have hlocA : Function.Injective (algebraMap A (Localization.Away (algebraMap B A u))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hφu))
  have heq_locA :
      algebraMap A (Localization.Away (algebraMap B A u))
        (algebraMap B A (bx * u ^ ny)) =
      algebraMap A (Localization.Away (algebraMap B A u))
        (algebraMap B A (by_ * u ^ nx)) := by
    have hx' : awayLiftMap (A := A) u x.1 *
        awayLiftMap (A := A) u (algebraMap B (Localization.Away u) (u ^ nx)) =
        awayLiftMap (A := A) u (algebraMap B (Localization.Away u) bx) := by
      rw [← map_mul, hbx]
    have hy' : awayLiftMap (A := A) u y.1 *
        awayLiftMap (A := A) u (algebraMap B (Localization.Away u) (u ^ ny)) =
        awayLiftMap (A := A) u (algebraMap B (Localization.Away u) by_) := by
      rw [← map_mul, hby]
    rw [← awayLiftMap_algebraMap, ← awayLiftMap_algebraMap, map_mul, map_mul, map_mul, map_mul,
      ← hx', ← hy', hval]
    ring
  have heqB : bx * u ^ ny = by_ * u ^ nx := hinj (hlocA heq_locA)
  have hu_unit : IsUnit (algebraMap B (Localization.Away u) u) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u) u
  apply (hu_unit.pow (nx + ny)).mul_right_cancel
  calc x.1 * algebraMap B (Localization.Away u) u ^ (nx + ny)
      = (x.1 * algebraMap B (Localization.Away u) (u ^ nx)) *
          algebraMap B (Localization.Away u) (u ^ ny) := by
        rw [pow_add, map_pow, map_pow]; ring
    _ = algebraMap B (Localization.Away u) (bx * u ^ ny) := by
        rw [hbx, map_mul]
    _ = algebraMap B (Localization.Away u) (by_ * u ^ nx) := by rw [heqB]
    _ = (y.1 * algebraMap B (Localization.Away u) (u ^ ny)) *
          algebraMap B (Localization.Away u) (u ^ nx) := by
        rw [hby, map_mul]
    _ = y.1 * algebraMap B (Localization.Away u) u ^ (nx + ny) := by
        rw [pow_add, map_pow, map_pow]; ring

private theorem baseChangeGradedAlgHom_tmul_monomialDegreeOne (I : Ideal B) {u : B} (hu : u ∈ I) :
    reesAlgebra.baseChangeGradedAlgHom I A (1 ⊗ₜ[B] reesAlgebra.monomialDegreeOne hu) =
      reesAlgebra.monomialDegreeOne (Ideal.mem_map_of_mem (algebraMap B A) hu) := by
  apply Subtype.ext
  rw [reesAlgebra.baseChangeGradedAlgHom_apply, reesAlgebra.coe_baseChangeHom_tmul, one_smul,
    reesAlgebra.coe_monomialDegreeOne, reesAlgebra.coe_monomialDegreeOne, Polynomial.map_monomial]

/-- On the affine chart `D_+(u t)`, the comparison morphism
`Proj A[(I·A)t] ⟶ Proj B[It]` restricts to `Spec.map (affineBlowupChartMap I u)`. -/
theorem affineBlowupι_comp_baseChangeHom_fst (I : Ideal B) {u : B} (hu : u ∈ I) :
    affineBlowupι (Localization.Away (algebraMap B A u))
        (Ideal.mem_map_of_mem (algebraMap B A) hu) ≫
      affineBlowupBaseChangeHom I A ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (affineBlowupChartMap (A := A) I u)) ≫
        affineBlowupι (Localization.Away u) hu := by
  let φ := algebraMap B A
  have hkA : φ u ∈ I.map φ := Ideal.mem_map_of_mem φ hu
  let A' := (I.map φ).affineBlowup (φ u) (Localization.Away (φ u))
  have hLHS : (affineBlowupι (Localization.Away (φ u)) hkA ≫
      affineBlowupBaseChangeHom I A ≫ pullback.fst _ _) ≫
      Proj.toSpecZero (reesAlgebra.grade I) ≫
      Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom =
      Spec.map (CommRingCat.ofHom ((algebraMap A A').comp φ)) := by
    rw [Category.assoc, Category.assoc, ← toSpecCoeff_reesAlgebra, pullback.condition,
      affineBlowupBaseChangeHom_snd_assoc, toSpecCoeff_reesAlgebra, Category.assoc,
      affineBlowupι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hRHS : (Spec.map (CommRingCat.ofHom (affineBlowupChartMap (A := A) I u)) ≫
      affineBlowupι (Localization.Away u) hu) ≫
      Proj.toSpecZero (reesAlgebra.grade I) ≫
      Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom =
      Spec.map (CommRingCat.ofHom ((algebraMap A A').comp φ)) := by
    rw [Category.assoc, affineBlowupι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun b ↦ affineBlowupChartMap_algebraMap (A := A) I u b
  refine projReesAlgebra_hom_ext (hLHS.trans hRHS.symm) ?_
  rw [hLHS, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  have hmap : I.map ((algebraMap A A').comp φ) = Ideal.span {algebraMap A A' (φ u)} := by
    rw [← Ideal.map_map]
    exact Ideal.map_algebraMap_affineBlowup (I := I.map φ) (S := Localization.Away (φ u)) hkA
  rw [CommRingCat.hom_ofHom, hmap, Ideal.map_span, Set.image_singleton]
  have hreg : IsSMulRegular Γ(Spec (.of A'), ⊤)
      ((Scheme.ΓSpecIso (.of A')).inv (algebraMap A A' (φ u))) :=
    (TauCeti.isSMulRegular_map_iff (Scheme.ΓSpecIso (.of A')).symm.commRingCatIsoToRingEquiv _).mpr
      (Ideal.isRegular_algebraMap_affineBlowup (I := I.map φ) (a := φ u)
        (S := Localization.Away (φ u))).isSMulRegular
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_singleton _ fun V ↦
    (isAffineOpen_top (Spec (.of A'))).isSMulRegular_map le_top hreg

/-- If `Spec.map (affineBlowupChartMap I (s k))` is an open immersion for every generator `s k` of
`I`, then `affineBlowupBaseChangeHom I A ≫ pullback.fst` is an open immersion. -/
theorem isOpenImmersion_affineBlowupBaseChangeHom_fst (I : Ideal B) {ι : Type*}
    (s : ι → B) (hs : Ideal.span (Set.range s) = I)
    (hcharts : ∀ k : ι,
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (affineBlowupChartMap (A := A) I (s k))))) :
    IsOpenImmersion (affineBlowupBaseChangeHom I A ≫ pullback.fst _ _) := by
  let φ := algebraMap B A
  let g : Proj (reesAlgebra.grade (I.map φ)) ⟶ Proj (reesAlgebra.grade I) :=
    affineBlowupBaseChangeHom I A ≫ pullback.fst _ _
  have hcov : ⨆ k : ι,
      (affineBlowupι (Localization.Away (s k))
        (hs ▸ Ideal.subset_span (Set.mem_range_self k) : s k ∈ I)).opensRange = ⊤ :=
    iSup_opensRange_affineBlowupι hs
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsOpenImmersion) _ hcov]
  intro k
  have hk : s k ∈ I := hs ▸ Ideal.subset_span (Set.mem_range_self k)
  have hkA : φ (s k) ∈ I.map φ := Ideal.mem_map_of_mem φ hk
  have hcomm := affineBlowupι_comp_baseChangeHom_fst (A := A) I hk
  have hpre : g ⁻¹ᵁ (affineBlowupι (Localization.Away (s k)) hk).opensRange =
      (affineBlowupι (Localization.Away (φ (s k))) hkA).opensRange := by
    rw [opensRange_affineBlowupι, opensRange_affineBlowupι]
    dsimp only [g]
    rw [affineBlowupBaseChangeHom_fst, Scheme.Hom.comp_preimage,
      Proj.baseChangeProjection_preimage_basicOpen, Proj.map_preimage_basicOpen]
    congr 1
    exact baseChangeGradedAlgHom_tmul_monomialDegreeOne (A := A) I hk
  have hpb : IsPullback
      (Spec.map (CommRingCat.ofHom (affineBlowupChartMap (A := A) I (s k))))
      (affineBlowupι (Localization.Away (φ (s k))) hkA)
      (affineBlowupι (Localization.Away (s k)) hk) g :=
    IsOpenImmersion.isPullback _ _ _ _ hcomm hpre
  have hopen := hcharts k
  refine (MorphismProperty.arrow_mk_iso_iff @IsOpenImmersion
    (morphismRestrictOpensRange g (affineBlowupι (Localization.Away (s k)) hk))).mpr ?_
  rw [← hpb.flip.isoPullback_hom_snd] at hopen
  exact (MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion _ _).mp hopen

end AffineBlowupChart

/-! ### The affine `W`-admissible blowup open-immersion theorem -/

section AffineMain

/-- Extracting the finite open-immersion data over a single basic open `D(g)`. -/
private theorem exists_away_openImmersion_data {B A : Type u} [CommRing B] [IsDomain B]
    [CommRing A] [Algebra B A]
    (a : Finset A) (g : B)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B A)) ∣_
      PrimeSpectrum.basicOpen g)) :
    ∃ (t : ℕ) (h : Fin t → B) (c : Fin t → A) (M k : ℕ),
      (∀ j, h j ≠ 0) ∧
      (∀ j, ∀ x ∈ a, ∃ r : B,
        algebraMap B A r = algebraMap B A (g ^ M * h j) * x) ∧
      ∑ j : Fin t, algebraMap B A (h j) * c j = algebraMap B A (g ^ k) := by
  classical
  let φ := algebraMap B A
  let E := Localization.Away g
  let D := Localization.Away (φ g)
  let _ : Algebra E D := (awayLiftMap (A := A) g).toAlgebra
  have hφED : ∀ b : B, algebraMap E D (algebraMap B E b) = algebraMap A D (φ b) :=
    fun b ↦ awayLiftMap_algebraMap (A := A) g b
  let fED : Spec (.of D) ⟶ Spec (.of E) :=
    Spec.map (CommRingCat.ofHom (algebraMap E D))
  have hfED_open : IsOpenImmersion fED := by
    let gB : Spec (.of E) ⟶ Spec (.of B) :=
      Spec.map (CommRingCat.ofHom (algebraMap B E))
    let gA : Spec (.of D) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A D))
    have hcomm : gA ≫ Spec.map (CommRingCat.ofHom φ) = fED ≫ gB := by
      dsimp only [gA, gB, fED]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1; ext b; exact (hφED b).symm
    have hpre : Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ gB.opensRange = gA.opensRange := by
      rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B) g,
        Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) (φ g),
        SpecMap_preimage_basicOpen]
      rfl
    have hpb : IsPullback fED gA gB (Spec.map (CommRingCat.ofHom φ)) :=
      IsOpenImmersion.isPullback _ _ _ _ hcomm hpre
    have hopen' : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ) ∣_ gB.opensRange) := by
      rwa [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B) g]
    have hpb_snd : IsOpenImmersion (pullback.snd (Spec.map (CommRingCat.ofHom φ)) gB) :=
      (MorphismProperty.arrow_mk_iso_iff @IsOpenImmersion
        (morphismRestrictOpensRange (Spec.map (CommRingCat.ofHom φ)) gB)).mp hopen'
    rw [← hpb.flip.isoPullback_hom_snd]
    infer_instance
  -- The range of `fED` is a quasi-compact open of `Spec E`, covered by finitely many `D(e)`.
  have hcomp_range : IsCompact (Set.range fED) := isCompact_range fED.continuous
  have hcov_range : Set.range fED ⊆
      ⋃ (e : { e : E // PrimeSpectrum.basicOpen e ≤ fED.opensRange }),
        (PrimeSpectrum.basicOpen e.1 : Set (PrimeSpectrum E)) := by
    intro y hy
    obtain ⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, hye, heU⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hy
        fED.isOpenEmbedding.isOpen_range
    exact Set.mem_iUnion.mpr ⟨⟨e, heU⟩, hye⟩
  obtain ⟨F, hF⟩ := hcomp_range.elim_finite_subcover
    (fun e : { e : E // PrimeSpectrum.basicOpen e ≤ fED.opensRange } ↦
      (PrimeSpectrum.basicOpen e.1 : Set (PrimeSpectrum E)))
    (fun e ↦ (PrimeSpectrum.basicOpen e.1).isOpen) hcov_range
  -- Clear `g`-denominators of each `e ∈ F` to obtain `h₀ : B` with
  -- `basicOpen (algebraMap B E h₀) = basicOpen e`.
  have hclear : ∀ e ∈ F, ∃ h₀ : B,
      PrimeSpectrum.basicOpen (algebraMap B E h₀) = PrimeSpectrum.basicOpen e.1 := by
    intro e _
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) e.1
    refine ⟨b, ?_⟩
    have hu : IsUnit (algebraMap B E (g ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := E) g).pow n
    have htop : PrimeSpectrum.basicOpen (algebraMap B E (g ^ n)) = ⊤ :=
      top_unique fun p _ hmem ↦ p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
    rw [← hb, PrimeSpectrum.basicOpen_mul, htop, inf_top_eq]
  choose h₀ hh₀ using hclear
  -- Filter out zero `h₀` (whose basicOpen is `⊥`).
  let F' : Finset { e : { e : E // PrimeSpectrum.basicOpen e ≤ fED.opensRange } // e ∈ F } :=
    F.attach.filter (fun e ↦ h₀ e.1 e.2 ≠ 0)
  let eqv := F'.equivFin
  let t := F'.card
  let h1 : Fin t → B := fun j ↦ h₀ (eqv.symm j).1.1 (eqv.symm j).1.2
  have hh1_ne : ∀ j, h1 j ≠ 0 := fun j ↦ (Finset.mem_filter.mp (eqv.symm j).2).2
  have hh1_le : ∀ j, PrimeSpectrum.basicOpen (algebraMap B E (h1 j)) ≤ fED.opensRange := fun j ↦ by
    rw [hh₀]
    exact (eqv.symm j).1.1.2
  -- For each `j`, `fED` is an iso over `D(h1 j)`, so every `x ∈ a` lies in `E[1/(h1 j)]`.
  have hex_pow : ∀ j : Fin t, ∃ m : ℕ, ∀ x ∈ a, ∃ e : E,
      algebraMap E D e = algebraMap A D (φ (h1 j ^ m) * x) := by
    intro j
    have hiso_res : IsIso (fED ∣_ PrimeSpectrum.basicOpen (algebraMap B E (h1 j))) :=
      Scheme.Hom.isIso_morphismRestrict_of_le_opensRange fED (hh1_le j)
    let locE := Localization.Away (algebraMap B E (h1 j))
    let locD := Localization.Away (algebraMap E D (algebraMap B E (h1 j)))
    let φloc : locE →+* locD := awayLiftMap (A := D) (algebraMap B E (h1 j))
    have hφloc_eq : ∀ e : E, φloc (algebraMap E locE e) = algebraMap D locD (algebraMap E D e) :=
      fun e ↦ awayLiftMap_algebraMap (A := D) (algebraMap B E (h1 j)) e
    have hpb : IsPullback (Spec.map (CommRingCat.ofHom φloc))
        (Spec.map (CommRingCat.ofHom (algebraMap D locD)))
        (Spec.map (CommRingCat.ofHom (algebraMap E locE))) fED := by
      refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
      · rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1; ext e
        exact (hφloc_eq e).symm
      · rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of E),
          Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of D),
          SpecMap_preimage_basicOpen]
        rfl
    have _ : IsIso (Scheme.Spec.map (CommRingCat.ofHom φloc).op) := by
      change IsIso (Spec.map (CommRingCat.ofHom φloc))
      have hiso_res' :
          IsIso (fED ∣_ (Spec.map (CommRingCat.ofHom (algebraMap E locE))).opensRange) := by
        rwa [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of E)]
      have hiso_snd : IsIso (pullback.snd fED
          (Spec.map (CommRingCat.ofHom (algebraMap E locE)))) :=
        (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
          (morphismRestrictOpensRange fED _)).mp hiso_res'
      rw [← hpb.flip.isoPullback_hom_snd]
      infer_instance
    have _ : IsIso (CommRingCat.ofHom φloc).op :=
      isIso_of_fully_faithful Scheme.Spec (CommRingCat.ofHom φloc).op
    have _ : IsIso (CommRingCat.ofHom φloc) := isIso_of_op _
    have hsurj : Function.Surjective φloc :=
      (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom φloc)).2
    have hmem : ∀ x ∈ a, ∃ (m : ℕ) (e : E),
        algebraMap E D e = algebraMap A D (φ (h1 j ^ m) * x) := by
      intro x _
      obtain ⟨z, hz⟩ := hsurj (algebraMap D locD (algebraMap A D x))
      obtain ⟨⟨e, ⟨_, m₁, rfl⟩⟩, he⟩ := IsLocalization.surj
        (Submonoid.powers (algebraMap B E (h1 j))) z
      have hz1 : φloc (algebraMap E locE e) =
          algebraMap D locD (algebraMap A D x * (algebraMap E D (algebraMap B E (h1 j))) ^ m₁) := by
        rw [← he, map_mul, hz, map_mul, map_pow, map_pow, map_pow, hφloc_eq]
      have hz2 : algebraMap D locD (algebraMap E D e) =
          algebraMap D locD (algebraMap A D (φ (h1 j ^ m₁) * x)) := by
        rw [← hφloc_eq, hz1]
        congr 1
        rw [hφED, map_mul, map_pow, map_pow, mul_comm]
      obtain ⟨⟨_, m₂, rfl⟩, hm₂⟩ :=
        (IsLocalization.eq_iff_exists
          (Submonoid.powers (algebraMap E D (algebraMap B E (h1 j)))) locD).mp hz2
      refine ⟨m₂ + m₁, (algebraMap B E (h1 j)) ^ m₂ * e, ?_⟩
      have hm₂' : algebraMap E D (algebraMap B E (h1 j)) ^ m₂ * algebraMap E D e =
          algebraMap E D (algebraMap B E (h1 j)) ^ m₂ * algebraMap A D (φ (h1 j ^ m₁) * x) := hm₂
      rw [map_mul, map_pow, hm₂', hφED, pow_add]
      simp only [map_mul, map_pow]
      ring
    choose mx ex hex' using hmem
    let m : ℕ := a.sup (fun x ↦ if hx : x ∈ a then mx x hx else 0)
    refine ⟨m, fun x hx ↦ ?_⟩
    have hle : mx x hx ≤ m := by
      simpa [hx] using Finset.le_sup (f := fun x ↦ if hx : x ∈ a then mx x hx else 0) hx
    refine ⟨(algebraMap B E (h1 j)) ^ (m - mx x hx) * ex x hx, ?_⟩
    rw [map_mul, map_pow, hex' x hx, hφED, ← map_pow, ← map_mul]
    congr 1
    rw [← map_pow, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
  choose m hm using hex_pow
  -- Replace `h1 j` by `h j := h1 j ^ m j` (still nonzero, same basic open!).
  let h : Fin t → B := fun j ↦ h1 j ^ m j
  have hh_ne : ∀ j, h j ≠ 0 := fun j ↦ pow_ne_zero _ (hh1_ne j)
  -- Clear `g`-denominators of `ex` for all `(j, x)` simultaneously!
  have hclear_ex : ∀ (p : Fin t × a), ∃ (M : ℕ) (r : B),
      algebraMap B A r = algebraMap B A (g ^ M * h p.1) * p.2.1 := by
    rintro ⟨j, x, hx⟩
    obtain ⟨e, he⟩ := hm j x hx
    obtain ⟨⟨b, ⟨_, M₁, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) e
    have hloc_eq : algebraMap A D (φ b) =
        algebraMap A D (φ (g ^ M₁ * h j) * x) := by
      calc algebraMap A D (φ b)
          = algebraMap E D (algebraMap B E b) := (hφED b).symm
        _ = algebraMap E D (e * algebraMap B E (g ^ M₁)) := by rw [hb]
        _ = algebraMap E D e * algebraMap A D (φ (g ^ M₁)) := by rw [map_mul, hφED]
        _ = algebraMap A D (φ (h j) * x) * algebraMap A D (φ (g ^ M₁)) := by rw [he]
        _ = algebraMap A D (φ (g ^ M₁ * h j) * x) := by
          rw [← map_mul]
          congr 1
          rw [map_mul]
          ring
    obtain ⟨⟨_, M₂, rfl⟩, hM₂⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (φ g)) D).mp hloc_eq
    refine ⟨M₂ + M₁, g ^ M₂ * b, ?_⟩
    change φ (g ^ M₂ * b) = φ (g ^ (M₂ + M₁) * h j) * x
    have hM₂' : φ g ^ M₂ * φ b = φ g ^ M₂ * (φ (g ^ M₁ * h j) * x) := hM₂
    rw [map_mul, map_pow, hM₂', pow_add]
    simp only [map_mul, map_pow]
    ring
  choose Mp rp hrp using hclear_ex
  let M : ℕ := Finset.univ.sup Mp
  -- Show `Ideal.span (range (fun j ↦ algebraMap A D (φ (h j)))) = ⊤` in `D`.
  have hspanD : Ideal.span (Set.range (fun j : Fin t ↦ algebraMap A D (φ (h j)))) = ⊤ := by
    by_contra hne
    obtain ⟨𝔭, h𝔭max, hle⟩ := Ideal.exists_le_maximal _ hne
    let q : PrimeSpectrum D := ⟨𝔭, h𝔭max.isPrime⟩
    have hq_mem : fED q ∈ Set.range fED := ⟨q, rfl⟩
    obtain ⟨e, heF, hqe⟩ := Set.mem_iUnion₂.mp (hF hq_mem)
    have h0ne : h₀ e heF ≠ 0 := by
      intro h0
      rw [← hh₀ e heF, h0, map_zero, PrimeSpectrum.basicOpen_zero] at hqe
      exact hqe
    let e' : F' := ⟨⟨e, heF⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h0ne⟩⟩
    let j : Fin t := eqv e'
    have hqj : algebraMap A D (φ (h j)) ∉ q.asIdeal := by
      change algebraMap A D (φ (h1 j ^ m j)) ∉ q.asIdeal
      rw [map_pow, map_pow]
      intro hpow
      have hmem1 : algebraMap A D (φ (h1 j)) ∈ q.asIdeal := q.isPrime.mem_of_pow_mem _ hpow
      have hmem2 : algebraMap B E (h1 j) ∈ (fED q).asIdeal := by
        change algebraMap E D (algebraMap B E (h1 j)) ∈ q.asIdeal
        rwa [hφED]
      have h1eq : h1 j = h₀ e heF := by
        dsimp only [h1, j]
        rw [Equiv.symm_apply_apply]
      rw [h1eq] at hmem2
      have hqe' : fED q ∈ PrimeSpectrum.basicOpen (algebraMap B E (h₀ e heF)) := by
        rw [hh₀ e heF]
        exact hqe
      exact hqe' hmem2
    exact hqj (hle (Ideal.subset_span ⟨j, rfl⟩))
  -- Write `1 = ∑ j, algebraMap A D (φ (h j)) * d j` in `D` and clear `φ g`-denominators!
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hspanD
  obtain ⟨d, hd⟩ := hspanD
  have hclear_d : ∀ j : Fin t, ∃ (n : ℕ) (c : A),
      d j * algebraMap A D (φ g ^ n) = algebraMap A D c := fun j ↦ by
    obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers (φ g)) (d j)
    exact ⟨n, c, hc⟩
  choose nd cd hcd using hclear_d
  let k₁ : ℕ := Finset.univ.sup nd
  let c₁ : Fin t → A := fun j ↦ cd j * φ g ^ (k₁ - nd j)
  have hsumD : algebraMap A D (∑ j : Fin t, φ (h j) * c₁ j) =
      algebraMap A D (φ g ^ k₁) := by
    have h1eq : (∑ j : Fin t, d j * algebraMap A D (φ (h j))) * algebraMap A D (φ g ^ k₁) =
        algebraMap A D (φ g ^ k₁) := by
      rw [hd, one_mul]
    rw [← h1eq, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle : nd j ≤ k₁ := Finset.le_sup (f := nd) (Finset.mem_univ j)
    dsimp only [c₁]
    rw [map_mul, map_mul, ← hcd j, map_pow (algebraMap A D) (φ g) (nd j),
      map_pow (algebraMap A D) (φ g) (k₁ - nd j), map_pow (algebraMap A D) (φ g) k₁]
    have hpow : algebraMap A D (φ g) ^ nd j * algebraMap A D (φ g) ^ (k₁ - nd j) =
        algebraMap A D (φ g) ^ k₁ := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [← hpow]
    ring
  obtain ⟨⟨_, k₂, rfl⟩, hk₂⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (φ g)) D).mp hsumD
  refine ⟨t, h, fun j ↦ φ g ^ k₂ * c₁ j, M, k₂ + k₁, hh_ne, fun j x hx ↦ ?_, ?_⟩
  · have hle : Mp (j, (⟨x, hx⟩ : a)) ≤ M :=
      Finset.le_sup (f := Mp) (Finset.mem_univ (j, (⟨x, hx⟩ : a)))
    refine ⟨g ^ (M - Mp (j, ⟨x, hx⟩)) * rp (j, ⟨x, hx⟩), ?_⟩
    rw [map_mul, hrp (j, ⟨x, hx⟩), ← mul_assoc, ← map_mul, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hle, map_mul]
  · change ∑ j : Fin t, φ (h j) * (φ g ^ k₂ * c₁ j) = φ (g ^ (k₂ + k₁))
    have hk₂' : φ g ^ k₂ * ∑ j : Fin t, φ (h j) * c₁ j = φ g ^ k₂ * φ g ^ k₁ := hk₂
    rw [Finset.mul_sum, ← pow_add] at hk₂'
    rw [map_pow, ← hk₂']
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- If `aFin` generates `A` over `B`, then the image of `aFin` generates the affine blowup chart
`A[(I·A)/(φ u)]` over `B[I/u]`. -/
private theorem adjoin_affineBlowup_eq_top {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (I : Ideal B) (u : B) (aFin : Finset A) (ha_gen : Algebra.adjoin B (aFin : Set A) = ⊤) :
    let ψ := affineBlowupChartMap (A := A) I u
    let _ : Algebra (I.affineBlowup u (Localization.Away u))
      ((I.map (algebraMap B A)).affineBlowup (algebraMap B A u)
        (Localization.Away (algebraMap B A u))) := ψ.toAlgebra
    Algebra.adjoin (I.affineBlowup u (Localization.Away u))
      ((algebraMap A ((I.map (algebraMap B A)).affineBlowup (algebraMap B A u)
        (Localization.Away (algebraMap B A u)))) '' (aFin : Set A)) = ⊤ := by
  let φ := algebraMap B A
  let B' := I.affineBlowup u (Localization.Away u)
  let A' := (I.map φ).affineBlowup (φ u) (Localization.Away (φ u))
  let ψ : B' →+* A' := affineBlowupChartMap (A := A) I u
  let _ : Algebra B' A' := ψ.toAlgebra
  rw [eq_top_iff]
  intro z _
  have hA_in : ∀ a : A, algebraMap A A' a ∈
      Algebra.adjoin B' ((algebraMap A A') '' (aFin : Set A)) := by
    intro a
    have ha_top : a ∈ Algebra.adjoin B (aFin : Set A) := ha_gen.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha_top
    · intro x hx
      exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    · intro b
      have hb : algebraMap A A' (φ b) = algebraMap B' A' (algebraMap B B' b) :=
        (affineBlowupChartMap_algebraMap (A := A) I u b).symm
      rw [hb]
      exact Subalgebra.algebraMap_mem _ _
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
  have hdiv_in : ∀ (y : A) (hy : y ∈ I.map φ),
      (⟨TauCeti.Localization.divBy y (φ u), Ideal.divBy_mem_affineBlowup hy⟩ : A') ∈
        Algebra.adjoin B' ((algebraMap A A') '' (aFin : Set A)) := by
    intro y hy
    refine Submodule.span_induction (p := fun y hy ↦
      (⟨TauCeti.Localization.divBy y (φ u), Ideal.divBy_mem_affineBlowup hy⟩ : A') ∈
        Algebra.adjoin B' ((algebraMap A A') '' (aFin : Set A))) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      have heq : (⟨TauCeti.Localization.divBy (φ b) (φ u),
          Ideal.divBy_mem_affineBlowup (Ideal.mem_map_of_mem φ hb)⟩ : A') =
          algebraMap B' A' ⟨TauCeti.Localization.divBy b u, Ideal.divBy_mem_affineBlowup hb⟩ :=
        Subtype.ext (coe_affineBlowupChartMap_divBy (A := A) I u b _).symm
      rw [heq]
      exact Subalgebra.algebraMap_mem _ _
    · have h0 : (⟨TauCeti.Localization.divBy 0 (φ u),
          Ideal.divBy_mem_affineBlowup (zero_mem _)⟩ : A') = 0 :=
        Subtype.ext (TauCeti.Localization.divBy_zero (s := φ u))
      rw [h0]
      exact zero_mem _
    · intro y₁ y₂ hy₁ hy₂ h1 h2
      have hadd : (⟨TauCeti.Localization.divBy (y₁ + y₂) (φ u),
          Ideal.divBy_mem_affineBlowup (add_mem hy₁ hy₂)⟩ : A') =
          ⟨TauCeti.Localization.divBy y₁ (φ u), Ideal.divBy_mem_affineBlowup hy₁⟩ +
          ⟨TauCeti.Localization.divBy y₂ (φ u), Ideal.divBy_mem_affineBlowup hy₂⟩ :=
        Subtype.ext (TauCeti.Localization.divBy_add (s := φ u) (t := y₁) y₂)
      rw [hadd]
      exact add_mem h1 h2
    · intro a y hy hy'
      have hmul : (⟨TauCeti.Localization.divBy (a • y) (φ u),
          Ideal.divBy_mem_affineBlowup (Submodule.smul_mem _ a hy)⟩ : A') =
          algebraMap A A' a *
            ⟨TauCeti.Localization.divBy y (φ u), Ideal.divBy_mem_affineBlowup hy⟩ :=
        Subtype.ext (TauCeti.Localization.divBy_mul (s := φ u) (t := y) a)
      rw [hmul]
      exact mul_mem (hA_in a) hy'
  have hgen : ∀ w ∈ (I.map φ).affineBlowup (φ u) (Localization.Away (φ u)),
      ∃ z' : A', z'.1 = w ∧ z' ∈ Algebra.adjoin B' ((algebraMap A A') '' (aFin : Set A)) := by
    intro w hw
    rw [Ideal.affineBlowup_def] at hw
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨TauCeti.Localization.divBy y (φ u), Ideal.divBy_mem_affineBlowup hy⟩, rfl,
        hdiv_in y hy⟩
    · intro a
      exact ⟨algebraMap A A' a, rfl, hA_in a⟩
    · rintro w₁ w₂ _ _ ⟨z₁, rfl, hz₁⟩ ⟨z₂, rfl, hz₂⟩
      exact ⟨z₁ + z₂, rfl, add_mem hz₁ hz₂⟩
    · rintro w₁ w₂ _ _ ⟨z₁, rfl, hz₁⟩ ⟨z₂, rfl, hz₂⟩
      exact ⟨z₁ * z₂, rfl, mul_mem hz₁ hz₂⟩
  obtain ⟨z', hz'eq, hz'mem⟩ := hgen z.1 z.2
  have hz_eq : z = z' := Subtype.ext hz'eq.symm
  rwa [hz_eq]

/-- Abstract criterion: if an injective ring hom `ψ : R →+* S` satisfies `S = R[T]`, elements
`w : ι → R` generate the unit ideal in `S`, and every `ψ (w j) * t` (`t ∈ T`) lies in `range ψ`,
then `Spec.map ψ` is an open immersion. -/
private theorem isOpenImmersion_SpecMap_of_finite_mul_mem_range {R S : Type u}
    [CommRing R] [CommRing S] (ψ : R →+* S) (hψ_inj : Function.Injective ψ)
    (T : Set S) (hT : let _ : Algebra R S := ψ.toAlgebra; Algebra.adjoin R T = ⊤)
    {ι : Type*} (w : ι → R)
    (hspan : Ideal.span (Set.range (fun j ↦ ψ (w j))) = ⊤)
    (hmul : ∀ j, ∀ t ∈ T, ∃ r : R, ψ (w j) * t = ψ r) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ)) := by
  refine isOpenImmersion_SpecMap_of_finite_away ψ w hspan fun j ↦ ?_
  let _ : Algebra R (Localization.Away (ψ (w j))) :=
    ((algebraMap S (Localization.Away (ψ (w j)))).comp ψ).toAlgebra
  refine
    { map_units := fun ⟨_, n, rfl⟩ ↦ by
        change IsUnit (algebraMap S (Localization.Away (ψ (w j))) (ψ (w j ^ n)))
        rw [map_pow, map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (ψ (w j))) (ψ (w j))).pow n
      surj := fun z ↦ by
        obtain ⟨⟨z', ⟨_, n₀, rfl⟩⟩, hz'⟩ :=
          IsLocalization.surj (Submonoid.powers (ψ (w j))) z
        have hsurjS : ∀ y : S, ∃ (r : R) (n : ℕ), ψ (w j ^ n) * y = ψ r := by
          intro y
          let _ : Algebra R S := ψ.toAlgebra
          have hy : y ∈ Algebra.adjoin R T := hT.symm ▸ Algebra.mem_top
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
          · intro t ht
            obtain ⟨r, hr⟩ := hmul j t ht
            exact ⟨r, 1, by simpa only [pow_one] using hr⟩
          · intro r
            exact ⟨r, 0, by rw [pow_zero, map_one, one_mul]; rfl⟩
          · intro y₁ y₂ _ _ ⟨r₁, n₁, h₁⟩ ⟨r₂, n₂, h₂⟩
            refine ⟨w j ^ n₂ * r₁ + w j ^ n₁ * r₂, n₁ + n₂, ?_⟩
            rw [pow_add, map_mul, mul_add, map_add, map_mul, map_mul, ← h₁, ← h₂]
            ring
          · intro y₁ y₂ _ _ ⟨r₁, n₁, h₁⟩ ⟨r₂, n₂, h₂⟩
            refine ⟨r₁ * r₂, n₁ + n₂, ?_⟩
            rw [pow_add, map_mul, map_mul, ← h₁, ← h₂]
            ring
        obtain ⟨r, n₁, hr⟩ := hsurjS z'
        refine ⟨(r, ⟨w j ^ (n₀ + n₁), n₀ + n₁, rfl⟩), ?_⟩
        change z * algebraMap S _ (ψ (w j ^ (n₀ + n₁))) = algebraMap S _ (ψ r)
        rw [pow_add, map_mul, map_mul, ← mul_assoc, map_pow, hz', ← map_mul, mul_comm, hr]
      exists_of_eq := fun {r₁ r₂} hEq ↦ by
        have hEq' : algebraMap S (Localization.Away (ψ (w j))) (ψ r₁) =
            algebraMap S (Localization.Away (ψ (w j))) (ψ r₂) := hEq
        obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
          (IsLocalization.eq_iff_exists (Submonoid.powers (ψ (w j)))
            (Localization.Away (ψ (w j)))).mp hEq'
        refine ⟨⟨w j ^ n, n, rfl⟩, hψ_inj ?_⟩
        simpa only [map_mul, map_pow] using hn }

/-- **Affine `W`-admissible blowup open-immersion theorem**: given integral domains `B, A` with
`Algebra.FiniteType B A`, an injective `algebraMap B A`, and nonzero elements `g : Fin s → B`
such that `Spec.map (algebraMap B A) ∣_ basicOpen (g l)` is an open immersion for all `l`, there
exists a finitely generated ideal `I : Ideal B` containing a power of each `g l` such that the
affine blowup comparison `Proj A[(I·A)t] ⟶ Proj B[It]` is an open immersion. -/
theorem exists_ideal_affineBlowup_isOpenImmersion {B A : Type u} [CommRing B] [IsDomain B]
    [CommRing A] [IsDomain A] [Algebra B A] [Algebra.FiniteType B A]
    {s : ℕ} (g : Fin s → B) (hg_ne : ∀ l, g l ≠ 0)
    (hinj : Function.Injective (algebraMap B A))
    (hopen : ∀ l, IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B A)) ∣_
      PrimeSpectrum.basicOpen (g l))) :
    ∃ I : Ideal B,
      I.FG ∧
      (∀ l, ∃ N : ℕ, g l ^ N ∈ I) ∧
      IsOpenImmersion (affineBlowupBaseChangeHom I A ≫ pullback.fst _ _) := by
  classical
  let φ := algebraMap B A
  -- Finite generating set of `A` over `B`, extended with `1` and filtered to nonzero elements.
  obtain ⟨S0, hS0⟩ := Algebra.FiniteType.out (R := B) (A := A)
  let aFin : Finset A := (insert (1 : A) S0).filter (· ≠ 0)
  have h1a : (1 : A) ∈ aFin := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, one_ne_zero⟩
  have ha_ne : ∀ x ∈ aFin, x ≠ 0 := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have ha_gen : Algebra.adjoin B (aFin : Set A) = ⊤ := by
    rw [eq_top_iff, ← hS0]
    refine Algebra.adjoin_le fun x hx ↦ ?_
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    · exact Algebra.subset_adjoin (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, hx0⟩)
  -- For each `l : Fin s`, extract the open-immersion data over `D(g l)`.
  have hdata : ∀ l : Fin s,
      ∃ (t : ℕ) (h : Fin t → B) (c : Fin t → A) (M k : ℕ),
        (∀ j, h j ≠ 0) ∧
        (∀ j, ∀ x ∈ aFin, ∃ r : B, φ r = φ (g l ^ M * h j) * x) ∧
        ∑ j : Fin t, φ (h j) * c j = φ (g l ^ k) :=
    fun l ↦ exists_away_openImmersion_data aFin (g l) (hopen l)
  choose t h c M k hh_ne hr hsum using hdata
  choose r hr_eq using fun l j x hx ↦ hr l j x hx
  let Idx := Fin s ⊕ (l : Fin s) × Fin (t l) × aFin
  let gen : Idx → B
    | Sum.inl l => g l ^ (M l + k l)
    | Sum.inr ⟨l, j, x⟩ => r l j x.1 x.2
  have hgen_ne : ∀ idx : Idx, gen idx ≠ 0 := by
    rintro (l | ⟨l, j, x⟩)
    · exact pow_ne_zero _ (hg_ne l)
    · intro h0
      have h0' : r l j x.1 x.2 = 0 := h0
      have hφ0 : φ (r l j x.1 x.2) = 0 := by rw [h0', map_zero]
      rw [hr_eq] at hφ0
      rcases mul_eq_zero.mp hφ0 with hgh | hx0
      · have hgh0 : g l ^ M l * h l j = 0 := hinj (by simpa using hgh)
        rcases mul_eq_zero.mp hgh0 with hg0 | hh0
        · exact pow_ne_zero _ (hg_ne l) hg0
        · exact hh_ne l j hh0
      · exact ha_ne x.1 x.2 hx0
  let I : Ideal B := Ideal.span (Set.range gen)
  have hIFG : I.FG := ⟨Finset.univ.image gen, by simp [I]⟩
  have hg_mem : ∀ l, ∃ N, g l ^ N ∈ I :=
    fun l ↦ ⟨M l + k l, Ideal.subset_span ⟨Sum.inl l, rfl⟩⟩
  refine ⟨I, hIFG, hg_mem, ?_⟩
  refine isOpenImmersion_affineBlowupBaseChangeHom_fst I gen rfl fun idx ↦ ?_
  let u := gen idx
  have hu0 : u ≠ 0 := hgen_ne idx
  let B' := I.affineBlowup u (Localization.Away u)
  let A' := (I.map φ).affineBlowup (φ u) (Localization.Away (φ u))
  let ψ : B' →+* A' := affineBlowupChartMap (A := A) I u
  have hψ_inj : Function.Injective ψ := injective_affineBlowupChartMap hinj I hu0
  have hu_unitA : IsUnit (algebraMap A (Localization.Away (φ u)) (φ u)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (φ u)) (φ u)
  have hA'_top : let _ : Algebra B' A' := ψ.toAlgebra
      Algebra.adjoin B' ((algebraMap A A') '' (aFin : Set A)) = ⊤ :=
    adjoin_affineBlowup_eq_top I u aFin ha_gen
  have hmul_div : ∀ (l : Fin s) (j : Fin (t l)) (x : aFin),
      ψ ⟨TauCeti.Localization.divBy (r l j 1 h1a) u,
          Ideal.divBy_mem_affineBlowup (Ideal.subset_span ⟨Sum.inr ⟨l, j, ⟨1, h1a⟩⟩, rfl⟩)⟩ *
        algebraMap A A' x.1 =
      ψ ⟨TauCeti.Localization.divBy (r l j x.1 x.2) u,
          Ideal.divBy_mem_affineBlowup (Ideal.subset_span ⟨Sum.inr ⟨l, j, x⟩, rfl⟩)⟩ := by
    intro l j x
    apply Subtype.ext
    apply hu_unitA.mul_left_cancel
    change algebraMap A (Localization.Away (φ u)) (φ u) *
      (((ψ ⟨TauCeti.Localization.divBy (r l j 1 h1a) u, _⟩ : A') :
          Localization.Away (φ u)) *
        algebraMap A (Localization.Away (φ u)) x.1) = _
    rw [← mul_assoc, coe_affineBlowupChartMap_divBy, coe_affineBlowupChartMap_divBy,
      TauCeti.Localization.algebraMap_mul_divBy, TauCeti.Localization.algebraMap_mul_divBy,
      ← map_mul, hr_eq, hr_eq, mul_one]
  rcases idx with l | ⟨l, j₀, x₀⟩
  · -- Case B: `u = g l ^ (M l + k l)`.
    let w : Fin (t l) → B' := fun j ↦
      ⟨TauCeti.Localization.divBy (r l j 1 h1a) u,
        Ideal.divBy_mem_affineBlowup (Ideal.subset_span ⟨Sum.inr ⟨l, j, ⟨1, h1a⟩⟩, rfl⟩)⟩
    have hspan_w : Ideal.span (Set.range (fun j : Fin (t l) ↦ ψ (w j))) = ⊤ := by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
      refine ⟨fun j ↦ algebraMap A A' (c l j), ?_⟩
      apply Subtype.ext
      apply hu_unitA.mul_left_cancel
      rw [Subalgebra.coe_one, mul_one]
      change algebraMap A (Localization.Away (φ u)) (φ u) *
        A'.val (∑ j : Fin (t l), algebraMap A A' (c l j) * ψ (w j)) = _
      rw [map_sum, Finset.mul_sum]
      calc ∑ j : Fin (t l),
            algebraMap A (Localization.Away (φ u)) (φ u) *
              A'.val (algebraMap A A' (c l j) * ψ (w j))
          = ∑ j : Fin (t l),
              algebraMap A (Localization.Away (φ u)) (c l j) *
                (algebraMap A (Localization.Away (φ u)) (φ u) *
                  TauCeti.Localization.divBy (φ (r l j 1 h1a)) (φ u)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_algebraMap,
              coe_affineBlowupChartMap_divBy]
            ring
        _ = ∑ j : Fin (t l),
              algebraMap A (Localization.Away (φ u)) (c l j * (φ (g l ^ M l * h l j))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [TauCeti.Localization.algebraMap_mul_divBy, ← map_mul]
            congr 1
            rw [hr_eq l j 1 h1a, mul_one]
        _ = algebraMap A (Localization.Away (φ u))
              (φ (g l ^ M l) * ∑ j : Fin (t l), φ (h l j) * c l j) := by
            rw [← map_sum, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul]; ring
        _ = algebraMap A (Localization.Away (φ u)) (φ u) := by
            rw [hsum l, ← map_mul, ← pow_add]
    refine isOpenImmersion_SpecMap_of_finite_mul_mem_range ψ hψ_inj
      ((algebraMap A A') '' (aFin : Set A)) hA'_top w hspan_w ?_
    rintro j _ ⟨x, hx, rfl⟩
    exact ⟨_, hmul_div l j ⟨x, hx⟩⟩
  · -- Case A: `u = r l j₀ x₀.1 x₀.2`.
    let x : B' := ⟨TauCeti.Localization.divBy (r l j₀ 1 h1a) u,
      Ideal.divBy_mem_affineBlowup (Ideal.subset_span ⟨Sum.inr ⟨l, j₀, ⟨1, h1a⟩⟩, rfl⟩)⟩
    have hx_inv : algebraMap A A' x₀.1 * ψ x = 1 := by
      apply Subtype.ext
      apply hu_unitA.mul_left_cancel
      rw [Subalgebra.coe_one, mul_one]
      change algebraMap A (Localization.Away (φ u)) (φ u) *
        (algebraMap A (Localization.Away (φ u)) x₀.1 *
          ((ψ x : A') : Localization.Away (φ u))) = _
      rw [mul_comm (algebraMap A _ x₀.1), ← mul_assoc, coe_affineBlowupChartMap_divBy,
        TauCeti.Localization.algebraMap_mul_divBy, ← map_mul]
      congr 1
      change φ (r l j₀ 1 h1a) * x₀.1 = φ (r l j₀ x₀.1 x₀.2)
      rw [hr_eq l j₀ 1 h1a, mul_one, hr_eq l j₀ x₀.1 x₀.2]
    have hspan_x : Ideal.span (Set.range (fun _ : Unit ↦ ψ x)) = ⊤ := by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
      exact ⟨fun _ ↦ algebraMap A A' x₀.1, by simpa using hx_inv⟩
    refine isOpenImmersion_SpecMap_of_finite_mul_mem_range ψ hψ_inj
      ((algebraMap A A') '' (aFin : Set A)) hA'_top (fun _ : Unit ↦ x) hspan_x ?_
    rintro _ _ ⟨y, hy, rfl⟩
    exact ⟨_, hmul_div l j₀ ⟨y, hy⟩⟩

end AffineMain

end AlgebraicGeometry.NonarchimedeanMongeAmpere
