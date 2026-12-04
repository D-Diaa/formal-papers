module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Boundary
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
public import TauCeti.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.RingTheory.Ideal.Colon

/-!
# Boundary Factorizations, Affine Rees Charts, and Coordinate-Boundary Extraction

This module formalizes multiplicative boundary factorizations (`BoundaryFactorization`) separating
accumulated effective Cartier exceptional divisors from residual clean ideal sheaves during
principalization and embedded desingularization across schemes (`Scheme.{u}`) and multivariate
polynomial coordinate charts (`MvPolynomial σ K`), following Bierstone–Milman (1997, §4.11–4.14),
Włodarczyk (2005, §3.7), and Kollár (2007, Chapter 3, §3.92–3.96).

## Main declarations

* `AlgebraicGeometry.EmbeddedDesingularization.CleanBoundary.BoundaryFactorization`: scheme-level
  multiplicative decomposition `marked.ideal = monomial * clean` with `monomial` effective Cartier,
  equipped with `trivial`, `ofMul`, `clean_eq_colon`, `blowupTransform`, and
  `blowupTransformOfBirational`.
* `AlgebraicGeometry.EmbeddedDesingularization.CleanBoundary` blowup transform factorizations and
  affine Rees chart bridges: `controlledTransform_mul_boundary`, `markedTransform_mul_boundary`,
  `controlledTransform_mul_of_factorization`, `specIdealSheaf`, `affineBlowupMapEquiv`,
  `specBlowupChartι`, `exists_specBlowupChartι_eq`, `comap_controlledTransform_specBlowupChartι`,
  and `comap_controlledTransform_specBlowupChartι_of_eq_mul`.
* `AlgebraicGeometry.EmbeddedDesingularization.CleanBoundary` coordinate-chart extraction, origin
  order additivity, and pure-monomial reduction at `c = 0`: `coordMonomialIdeal`,
  `IsBoundaryClean`, `coordBoundaryFactorization`, `exists_coordMonomialIdeal_mul_isBoundaryClean`,
  `orderAt_coordMonomialIdeal_mul_originPrime`,
  `BoundaryFactorization.isResolved_clean_one_iff_eq_top`,
  `BoundaryFactorization.ideal_eq_monomial_of_isResolved_clean_one`, and
  `coordMonomialIdeal_mul_eq_self_of_isResolved`.
* `AlgebraicGeometry.EmbeddedDesingularization.CleanBoundary` arithmetic and three-dimensional
  coordinate witnesses: `specIntTwelveFactorization`, `specIntTwelveTwoSixFactorization`,
  `xzBoundaryFactorization`, `isBoundaryClean_xz`, `cuspCylinderFactorization`, and
  `isBoundaryClean_cuspCylinder`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.Localization

namespace AlgebraicGeometry.EmbeddedDesingularization.CleanBoundary

/-! ### 1. Scheme-Level Boundary Factorizations and Blowup Transform Invariance -/

section SchemeBoundary

variable {X : Scheme.{u}}

/-- A *boundary factorization* on `X` decomposes `marked.ideal = monomial * clean`, where `monomial`
is an effective Cartier divisor ideal sheaf and `clean` is the residual clean ideal sheaf. -/
@[ext]
structure BoundaryFactorization (X : Scheme.{u}) where
  /-- The ambient marked ideal `(I, b)` undergoing principalization. -/
  marked : MarkedIdeal X
  /-- The accumulated exceptional divisor ideal sheaf `D_mon`. -/
  monomial : X.IdealSheafData
  /-- The residual non-monomial clean ideal sheaf `I_clean`. -/
  clean : X.IdealSheafData
  /-- The accumulated monomial factor `D_mon` is an effective Cartier divisor on `X`. -/
  isEffectiveCartier_monomial : monomial.IsEffectiveCartier
  /-- Multiplicative boundary factorization `I = D_mon * I_clean`. -/
  ideal_eq_mul : marked.ideal = monomial * clean

namespace BoundaryFactorization

/-- The trivial boundary factorization `(I, b) = ⊤ * I` with empty boundary divisor `D_mon = ⊤`. -/
def trivial (M : MarkedIdeal X) : BoundaryFactorization X where
  marked := M
  monomial := ⊤
  clean := M.ideal
  isEffectiveCartier_monomial := Scheme.IdealSheafData.isEffectiveCartier_top X
  ideal_eq_mul := by rw [← Scheme.IdealSheafData.one_eq_top, one_mul]

/-- Construct a `BoundaryFactorization X` from an effective Cartier `D_mon`, `I_clean`, and `b`. -/
def ofMul (D_mon I_clean : X.IdealSheafData) (b : ℕ)
    (hD : D_mon.IsEffectiveCartier) : BoundaryFactorization X where
  marked := ⟨D_mon * I_clean, b⟩
  monomial := D_mon
  clean := I_clean
  isEffectiveCartier_monomial := hD
  ideal_eq_mul := rfl

@[simp, grind =]
theorem ofMul_marked (D_mon I_clean : X.IdealSheafData) (b : ℕ) (hD : D_mon.IsEffectiveCartier) :
    (ofMul D_mon I_clean b hD).marked = ⟨D_mon * I_clean, b⟩ := rfl

@[simp, grind =]
theorem ofMul_monomial (D_mon I_clean : X.IdealSheafData) (b : ℕ) (hD : D_mon.IsEffectiveCartier) :
    (ofMul D_mon I_clean b hD).monomial = D_mon := rfl

@[simp, grind =]
theorem ofMul_clean (D_mon I_clean : X.IdealSheafData) (b : ℕ) (hD : D_mon.IsEffectiveCartier) :
    (ofMul D_mon I_clean b hD).clean = I_clean := rfl

/-- `F.clean` is uniquely recovered from `F.marked.ideal` and `F.monomial` via colon division. -/
theorem clean_eq_colon (F : BoundaryFactorization X) :
    F.clean = F.marked.ideal.colon F.monomial := by
  rw [F.ideal_eq_mul, F.isEffectiveCartier_monomial.colon_mul_self_left]

end BoundaryFactorization

/-- **Exact controlled-transform factorization** under `totalTransform D_mon ≤ E_C ^ (b - c)` and
`totalTransform I_clean ≤ E_C ^ c` (`c ≤ b`). -/
theorem controlledTransform_mul_boundary {C D_mon I_clean : X.IdealSheafData} {b c : ℕ}
    (hcb : c ≤ b) (hD : C.totalTransform D_mon ≤ C.exceptionalIdealSheaf ^ (b - c))
    (hI : C.totalTransform I_clean ≤ C.exceptionalIdealSheaf ^ c) :
    C.controlledTransform (D_mon * I_clean) b =
      C.controlledTransform D_mon (b - c) * C.controlledTransform I_clean c := by
  have h := C.controlledTransform_mul_of_totalTransform_le hD hI
  rwa [Nat.sub_add_cancel hcb] at h

/-- Marked-transform boundary factorization under `c ≤ b`. -/
theorem markedTransform_mul_boundary {C D_mon I_clean : X.IdealSheafData} {b c : ℕ}
    (hcb : c ≤ b) (hD : C.totalTransform D_mon ≤ C.exceptionalIdealSheaf ^ (b - c))
    (hI : C.totalTransform I_clean ≤ C.exceptionalIdealSheaf ^ c) :
    (⟨D_mon * I_clean, b⟩ : MarkedIdeal X).markedTransform C =
      ⟨C.controlledTransform D_mon (b - c) * C.controlledTransform I_clean c, b⟩ := by
  rw [MarkedIdeal.markedTransform_def]
  exact congrArg (MarkedIdeal.mk · b) (controlledTransform_mul_boundary hcb hD hI)

/-- **General boundary-exponent transform decomposition**: if
`C.totalTransform I_clean = E_C ^ c * I'_clean` and `C.totalTransform D_mon = E_C ^ m * D'_mon`
with `b ≤ m + c`, then
`C.controlledTransform (D_mon * I_clean) b = E_C ^ (m + c - b) * D'_mon * I'_clean`. -/
theorem controlledTransform_mul_of_factorization {C D_mon I_clean : X.IdealSheafData}
    {I'_clean D'_mon : C.blowup.IdealSheafData} {b c m : ℕ} (hb : b ≤ m + c)
    (hI : C.totalTransform I_clean = C.exceptionalIdealSheaf ^ c * I'_clean)
    (hD : C.totalTransform D_mon = C.exceptionalIdealSheaf ^ m * D'_mon) :
    C.controlledTransform (D_mon * I_clean) b =
      C.exceptionalIdealSheaf ^ (m + c - b) * D'_mon * I'_clean := by
  have hpow : C.exceptionalIdealSheaf ^ m * C.exceptionalIdealSheaf ^ c =
      C.exceptionalIdealSheaf ^ b * C.exceptionalIdealSheaf ^ (m + c - b) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hb]
  have htot : C.totalTransform (D_mon * I_clean) =
      C.exceptionalIdealSheaf ^ b *
        (C.exceptionalIdealSheaf ^ (m + c - b) * D'_mon * I'_clean) := by
    rw [Scheme.IdealSheafData.totalTransform_mul, hD, hI]
    calc
      (C.exceptionalIdealSheaf ^ m * D'_mon) * (C.exceptionalIdealSheaf ^ c * I'_clean)
          = (C.exceptionalIdealSheaf ^ m * C.exceptionalIdealSheaf ^ c) *
              (D'_mon * I'_clean) := by simp only [mul_assoc, mul_left_comm D'_mon]
      _ = C.exceptionalIdealSheaf ^ b *
            (C.exceptionalIdealSheaf ^ (m + c - b) * D'_mon * I'_clean) := by
            rw [hpow]
            simp only [mul_assoc]
  rw [Scheme.IdealSheafData.controlledTransform_def, ← Scheme.IdealSheafData.totalTransform_def,
    htot]
  exact (C.isEffectiveCartier_exceptionalIdealSheaf_pow b).colon_mul_self_left _

theorem controlledTransform_monomial_eq_pow_mul {C D_mon : X.IdealSheafData}
    {D'_mon : C.blowup.IdealSheafData} {b c m : ℕ} (hcb : c ≤ b) (hb : b ≤ m + c)
    (hD : C.totalTransform D_mon = C.exceptionalIdealSheaf ^ m * D'_mon) :
    C.controlledTransform D_mon (b - c) = C.exceptionalIdealSheaf ^ (m + c - b) * D'_mon := by
  have hm : b - c + (m + c - b) = m := by omega
  have htot : C.totalTransform D_mon =
      C.exceptionalIdealSheaf ^ (b - c) *
        (C.exceptionalIdealSheaf ^ (m + c - b) * D'_mon) := by
    rw [hD, ← mul_assoc, ← pow_add, hm]
  rw [Scheme.IdealSheafData.controlledTransform_def, ← Scheme.IdealSheafData.totalTransform_def,
    htot]
  exact (C.isEffectiveCartier_exceptionalIdealSheaf_pow (b - c)).colon_mul_self_left _

/-- **Blowup invariance of `BoundaryFactorization`** on `C.blowup`. -/
noncomputable def BoundaryFactorization.blowupTransform (F : BoundaryFactorization X)
    (C : X.IdealSheafData) {I'_clean D'_mon : C.blowup.IdealSheafData} {c m : ℕ}
    (hb : F.marked.mult ≤ m + c)
    (hI : C.totalTransform F.clean = C.exceptionalIdealSheaf ^ c * I'_clean)
    (hD : C.totalTransform F.monomial = C.exceptionalIdealSheaf ^ m * D'_mon)
    (hCart : D'_mon.IsEffectiveCartier) : BoundaryFactorization C.blowup where
  marked := F.marked.markedTransform C
  monomial := C.exceptionalIdealSheaf ^ (m + c - F.marked.mult) * D'_mon
  clean := I'_clean
  isEffectiveCartier_monomial :=
    Scheme.IdealSheafData.mem_effectiveCartierSubmonoid_iff.mp <|
      Submonoid.mul_mem _
        (Scheme.IdealSheafData.mem_effectiveCartierSubmonoid_iff.mpr
          (C.isEffectiveCartier_exceptionalIdealSheaf_pow _))
        (Scheme.IdealSheafData.mem_effectiveCartierSubmonoid_iff.mpr hCart)
  ideal_eq_mul := by
    rw [MarkedIdeal.markedTransform_ideal, F.ideal_eq_mul]
    exact controlledTransform_mul_of_factorization hb hI hD

/-- Birational blowup `BoundaryFactorization` deducing `D'_mon.IsEffectiveCartier` automatically. -/
noncomputable def BoundaryFactorization.blowupTransformOfBirational (F : BoundaryFactorization X)
    (C : X.IdealSheafData) [IsReduced C.blowup] [IsBirational C.blowupToBase]
    {I'_clean D'_mon : C.blowup.IdealSheafData} {c m : ℕ} (hb : F.marked.mult ≤ m + c)
    (hI : C.totalTransform F.clean = C.exceptionalIdealSheaf ^ c * I'_clean)
    (hD : C.totalTransform F.monomial = C.exceptionalIdealSheaf ^ m * D'_mon) :
    BoundaryFactorization C.blowup :=
  have htotCart : (C.totalTransform F.monomial).IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.totalTransform_def]
    exact Scheme.IdealSheafData.isEffectiveCartier_comap_of_isBirational
      F.isEffectiveCartier_monomial C.blowupToBase
  F.blowupTransform C hb hI hD
    (Scheme.IdealSheafData.isEffectiveCartier_of_mul_right (hD ▸ htotCart))

/-- **Clean-multiplicity drop to `c = 0`**: `(⟨F.clean, 1⟩).IsResolved ↔ F.clean = ⊤`. -/
theorem BoundaryFactorization.isResolved_clean_one_iff_eq_top (F : BoundaryFactorization X) :
    (⟨F.clean, 1⟩ : MarkedIdeal X).IsResolved ↔ F.clean = ⊤ := by
  rw [MarkedIdeal.isResolved_iff, MarkedIdeal.singularLocus_one, ← Closeds.coe_bot,
    SetLike.coe_set_eq, ← disjoint_self, Scheme.IdealSheafData.disjoint_support_iff_sup_eq_top,
    sup_idem]

/-- **Pure-monomial reduction at `c = 0`**: when `(⟨F.clean, 1⟩).IsResolved`,
`F.marked.ideal = F.monomial`. -/
theorem BoundaryFactorization.ideal_eq_monomial_of_isResolved_clean_one
    (F : BoundaryFactorization X) (hres : (⟨F.clean, 1⟩ : MarkedIdeal X).IsResolved) :
    F.marked.ideal = F.monomial := by
  rw [F.ideal_eq_mul, F.isResolved_clean_one_iff_eq_top.mp hres, ← Scheme.IdealSheafData.one_eq_top,
    mul_one]

end SchemeBoundary

/-! ### 2. Affine Ideal-Sheaf Bridge and Rees Chart Evaluation of Controlled Transforms -/

section AffineReesBridge

/-- Quasi-coherent ideal sheaf `Ĩ` on `Spec (.of R)` associated to `I : Ideal R`. -/
noncomputable def specIdealSheaf {R : Type u} [CommRing R] (I : Ideal R) :
    (Spec (.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom)

theorem specIdealSheaf_def {R : Type u} [CommRing R] (I : Ideal R) :
    specIdealSheaf I =
      Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom) := rfl

@[simp, grind =]
theorem specIdealSheaf_top {R : Type u} [CommRing R] :
    specIdealSheaf (⊤ : Ideal R) = ⊤ := by
  ext U : 2
  simp [specIdealSheaf_def, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top]

@[simp, grind =]
theorem specIdealSheaf_bot {R : Type u} [CommRing R] :
    specIdealSheaf (⊥ : Ideal R) = ⊥ := by
  rw [specIdealSheaf_def, Ideal.map_bot, Scheme.IdealSheafData.ofIdealTop_eq_bot_iff]

@[simp, grind =]
theorem specIdealSheaf_sup {R : Type u} [CommRing R] (I J : Ideal R) :
    specIdealSheaf (I ⊔ J) = specIdealSheaf I ⊔ specIdealSheaf J := by
  ext U : 2
  simp [specIdealSheaf_def, Scheme.IdealSheafData.ideal_sup, Scheme.IdealSheafData.ofIdealTop_ideal,
    Ideal.map_sup]

@[simp, grind =]
theorem specIdealSheaf_mul {R : Type u} [CommRing R] (I J : Ideal R) :
    specIdealSheaf (I * J) = specIdealSheaf I * specIdealSheaf J := by
  rw [specIdealSheaf_def, specIdealSheaf_def, specIdealSheaf_def, Ideal.map_mul,
    Scheme.IdealSheafData.ofIdealTop_mul]

@[simp, grind =]
theorem specIdealSheaf_pow {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) :
    specIdealSheaf (I ^ n) = specIdealSheaf I ^ n := by
  rw [specIdealSheaf_def, specIdealSheaf_def, Ideal.map_pow, Scheme.IdealSheafData.ofIdealTop_pow]

@[simp, grind =]
theorem specIdealSheaf_le_iff {R : Type u} [CommRing R] {I J : Ideal R} :
    specIdealSheaf I ≤ specIdealSheaf J ↔ I ≤ J := by
  let e : R ≃+* Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have he : (Scheme.ΓSpecIso (.of R)).inv.hom = e.toRingHom := rfl
  rw [specIdealSheaf_def, specIdealSheaf_def, he,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, map_le_map_iff,
    Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective e.toRingHom e.bijective]

@[simp, grind =]
theorem specIdealSheaf_inj {R : Type u} [CommRing R] {I J : Ideal R} :
    specIdealSheaf I = specIdealSheaf J ↔ I = J := by
  rw [le_antisymm_iff, specIdealSheaf_le_iff, specIdealSheaf_le_iff, ← le_antisymm_iff]

@[simp, grind =]
theorem orderAt_specIdealSheaf {R : Type u} [CommRing R] (I : Ideal R) (p : PrimeSpectrum R) :
    (specIdealSheaf I).orderAt (p : Spec (.of R)) = I.orderAt p :=
  Scheme.IdealSheafData.orderAt_ofIdealTop_map_ΓSpecIso_inv (R := .of R) I p

/-- Global sections on `⊤` of `specIdealSheaf C₀` equal `C₀.map (ΓSpecIso (.of R)).inv.hom`. -/
theorem ideal_top_specIdealSheaf_symm {R : Type u} [CommRing R] (C₀ : Ideal R) :
    C₀.map (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom =
      (specIdealSheaf C₀).ideal ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ :=
  (Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _).symm

/-- Any `IsSMulRegular` element `f : R` cuts out an effective Cartier divisor on `Spec (.of R)`. -/
theorem isEffectiveCartier_specIdealSheaf_span_singleton {R : Type u} [CommRing R] {f : R}
    (hf : IsSMulRegular R f) :
    (specIdealSheaf (Ideal.span {f})).IsEffectiveCartier := by
  let e : R ≃+* Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have he : (Scheme.ΓSpecIso (.of R)).inv.hom = e.toRingHom := rfl
  have hreg : IsSMulRegular Γ(Spec (.of R), ⊤) (e f) := fun x y hxy ↦
    e.symm.injective (hf (by simpa [smul_eq_mul, map_mul] using congrArg e.symm hxy))
  rw [specIdealSheaf_def, he, Ideal.map_span, Set.image_singleton]
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_singleton _ fun U ↦
    (isAffineOpen_top (Spec (.of R))).isSMulRegular_map le_top hreg

/-- Ring isomorphism between affine blowup algebras transported along `e : R ≃+* S`. -/
noncomputable def affineBlowupMapEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {C₀ : Ideal R} {J : Ideal S} (hJ : C₀.map e.toRingHom = J) {a : R} {b : S}
    (ha : a ∈ C₀) (hb : e a = b) :
    C₀.affineBlowup a (Localization.Away a) ≃+* J.affineBlowup b (Localization.Away b) := by
  have hbJ : b ∈ J := hJ ▸ hb ▸ Ideal.mem_map_of_mem e.toRingHom ha
  have hsub : (Submonoid.powers a).map e.toMonoidHom = Submonoid.powers b :=
    hb ▸ Submonoid.map_powers e.toMonoidHom a
  let eLoc : Localization.Away a ≃+* Localization.Away b :=
    IsLocalization.ringEquivOfRingEquiv (Localization.Away a) (Localization.Away b) e hsub
  have heLoc (r : R) :
      eLoc (algebraMap R (Localization.Away a) r) = algebraMap S (Localization.Away b) (e r) :=
    IsLocalization.ringEquivOfRingEquiv_eq hsub r
  refine
    { toFun := fun z ↦ ⟨eLoc z.1, ?_⟩
      invFun := fun w ↦ ⟨eLoc.symm w.1, ?_⟩
      left_inv := fun z ↦ Subtype.ext (eLoc.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (eLoc.apply_symm_apply w.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul eLoc x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eLoc x.1 y.1) }
  · obtain ⟨k, y, hy, hzy⟩ := (Ideal.mem_affineBlowup_iff ha).mp z.2
    refine (Ideal.mem_affineBlowup_iff hbJ).mpr ⟨k, e y, ?_, ?_⟩
    · rw [← hJ, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem e.toRingHom hy
    · have h1 := congrArg eLoc hzy
      rwa [map_mul, map_pow, heLoc a, hb, heLoc y] at h1
  · obtain ⟨k, y', hy', hwy⟩ := (Ideal.mem_affineBlowup_iff hbJ).mp w.2
    rw [← hJ, ← Ideal.map_pow] at hy'
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy'
    refine (Ideal.mem_affineBlowup_iff ha).mpr ⟨k, y, hy, ?_⟩
    apply eLoc.injective
    rw [map_mul, map_pow, eLoc.apply_symm_apply, heLoc, hb, hwy]
    exact (heLoc y).symm

theorem affineBlowupMapEquiv_algebraMap {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) {C₀ : Ideal R} {J : Ideal S} (hJ : C₀.map e.toRingHom = J) {a : R} {b : S}
    (ha : a ∈ C₀) (hb : e a = b) (r : R) :
    affineBlowupMapEquiv e hJ ha hb (algebraMap R _ r) = algebraMap S _ (e r) := by
  have hsub : (Submonoid.powers a).map e.toMonoidHom = Submonoid.powers b :=
    hb ▸ Submonoid.map_powers e.toMonoidHom a
  exact Subtype.ext (IsLocalization.ringEquivOfRingEquiv_eq hsub r)

/-- **Canonical affine Rees chart open immersion** `Spec R[C₀/a] ⟶ (specIdealSheaf C₀).blowup`. -/
noncomputable def specBlowupChartι {R : Type u} [CommRing R] (C₀ : Ideal R) {a : R}
    (ha : a ∈ C₀) :
    Spec (.of (C₀.affineBlowup a (Localization.Away a))) ⟶ (specIdealSheaf C₀).blowup :=
  let e := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have hmem : e a ∈ (specIdealSheaf C₀).ideal ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ :=
    ideal_top_specIdealSheaf_symm C₀ ▸ Ideal.mem_map_of_mem e.toRingHom ha
  Spec.map (CommRingCat.ofHom (affineBlowupMapEquiv e (ideal_top_specIdealSheaf_symm C₀) ha
      rfl).symm.toRingHom) ≫
    affineBlowupι (Localization.Away (e a)) hmem ≫
    (specIdealSheaf C₀).blowupChart (isAffineOpen_top (Spec (.of R)))

private lemma isIso_spec_map_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom), ?_, ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_id]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ e.apply_symm_apply x))
  · rw [← Spec.map_comp, ← Spec.map_id]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ e.symm_apply_apply x))

theorem instIsOpenImmersionSpecBlowupChartι {R : Type u} [CommRing R] (C₀ : Ideal R)
    {a : R} (ha : a ∈ C₀) : IsOpenImmersion (specBlowupChartι C₀ ha) := by
  dsimp only [specBlowupChartι]
  have := isIso_spec_map_ringEquiv (affineBlowupMapEquiv
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
    (ideal_top_specIdealSheaf_symm C₀) ha rfl).symm
  infer_instance
attribute [local instance] instIsOpenImmersionSpecBlowupChartι

private lemma chart_comp_blowupToBase {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {R : Type u} [CommRing R] (I : X.IdealSheafData) (e : R ≃+* Γ(X, U)) {C₀ : Ideal R}
    (hI : C₀.map e.toRingHom = I.ideal ⟨U, hU⟩) {f : Spec (.of R) ⟶ X}
    (hfrom : hU.fromSpec = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ f)
    {a : R} (ha : a ∈ C₀) :
    (Spec.map (CommRingCat.ofHom (affineBlowupMapEquiv e hI ha rfl).symm.toRingHom) ≫
      affineBlowupι (Localization.Away (e a)) (hI ▸ Ideal.mem_map_of_mem e.toRingHom ha) ≫
      I.blowupChart hU) ≫ I.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap R (C₀.affineBlowup a (Localization.Away a)))) ≫ f :=
  by
  let hmem : e a ∈ I.ideal ⟨U, hU⟩ := hI ▸ Ideal.mem_map_of_mem e.toRingHom ha
  have h1 := I.blowupChart_blowupToBase hU
  rw [toSpecCoeff_reesAlgebra] at h1
  have h2 := affineBlowupι_toSpecZero (Localization.Away (e a)) hmem
  rw [Category.assoc, Category.assoc, h1,
    ← Category.assoc (affineBlowupι (Localization.Away (e a)) hmem), h2, hfrom,
    ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  refine congrArg (· ≫ f) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)))
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  exact (RingEquiv.symm_apply_eq _).mpr (affineBlowupMapEquiv_algebraMap e hI ha rfl r).symm

private lemma specBlowupChartι_blowupToBase {R : Type u} [CommRing R] (C₀ : Ideal R) {a : R}
    (ha : a ∈ C₀) :
    specBlowupChartι C₀ ha ≫ (specIdealSheaf C₀).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap R (C₀.affineBlowup a (Localization.Away a)))) := by
  have hfrom : (isAffineOpen_top (Spec (.of R))).fromSpec =
      Spec.map (CommRingCat.ofHom
        (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom) ≫ 𝟙 _ := by
    rw [Category.comp_id, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    exact congrArg Spec.map rfl
  exact (chart_comp_blowupToBase (isAffineOpen_top (Spec (.of R))) (specIdealSheaf C₀)
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
    (ideal_top_specIdealSheaf_symm C₀) hfrom ha).trans (Category.comp_id _)

private lemma scheme_id_apply {Y : Scheme.{u}} (y : Y) : (𝟙 Y : Y ⟶ Y) y = y := rfl

private lemma exists_proj_chart_eq {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {ι : Type*} {C₀ : Ideal R} {J : Ideal S} {s : ι → R} (hJ : C₀.map e.toRingHom = J)
    (hs : Ideal.span (Set.range s) = C₀) (y₁ : Proj (reesAlgebra.grade J)) :
    ∃ (i : ι) (p : Spec (.of (C₀.affineBlowup (s i) (Localization.Away (s i))))),
      affineBlowupι (Localization.Away (e (s i)))
        (hJ ▸ Ideal.mem_map_of_mem e.toRingHom
          (hs ▸ Ideal.subset_span (Set.mem_range_self i)))
        (Spec.map (CommRingCat.ofHom (affineBlowupMapEquiv e hJ
          (hs ▸ Ideal.subset_span (Set.mem_range_self i)) rfl).symm.toRingHom) p) = y₁ := by
  have hs' : Ideal.span (Set.range fun i ↦ e (s i)) = J := by
    rw [← hJ, ← hs, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨i, hy₁⟩ := Opens.mem_iSup.mp ((iSup_opensRange_affineBlowupι hs').ge
    (Set.mem_univ y₁))
  obtain ⟨y₂, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy₁
  let ha : s i ∈ C₀ := hs ▸ Ideal.subset_span (Set.mem_range_self i)
  let eB := affineBlowupMapEquiv e hJ ha rfl
  let φ := Spec.map (CommRingCat.ofHom eB.toRingHom)
  have hid : φ ≫ Spec.map (CommRingCat.ofHom eB.symm.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ eB.apply_symm_apply x))
  have happ : Spec.map (CommRingCat.ofHom eB.symm.toRingHom) (φ y₂) = y₂ := by
    rw [← Scheme.Hom.comp_apply, hid]
    exact scheme_id_apply y₂
  refine ⟨i, φ y₂, ?_⟩
  rw [happ]

/-- **Joint surjectivity of affine Rees charts** across a generating family `s` of `C₀`. -/
theorem exists_specBlowupChartι_eq {R : Type u} [CommRing R] {ι : Type*} {C₀ : Ideal R}
    {s : ι → R} (hs : Ideal.span (Set.range s) = C₀) (y : (specIdealSheaf C₀).blowup) :
    ∃ (i : ι) (p : Spec (.of (C₀.affineBlowup (s i) (Localization.Away (s i))))),
      specBlowupChartι C₀ (hs ▸ Ideal.subset_span (Set.mem_range_self i)) p = y := by
  let hU := isAffineOpen_top (Spec (.of R))
  have hy_range : y ∈ ((specIdealSheaf C₀).blowupChart hU).opensRange := by
    rw [Scheme.IdealSheafData.opensRange_blowupChart]
    trivial
  obtain ⟨y₁, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy_range
  obtain ⟨i, p, hp⟩ := exists_proj_chart_eq
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
    (ideal_top_specIdealSheaf_symm C₀) hs y₁
  refine ⟨i, p, ?_⟩
  rw [specBlowupChartι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp]

/-- **Affine Rees chart formula for `controlledTransform`**. -/
theorem comap_controlledTransform_specBlowupChartι {R : Type u} [CommRing R] (C₀ I₀ : Ideal R)
    {a : R} (ha : a ∈ C₀) (b : ℕ) :
    let B := C₀.affineBlowup a (Localization.Away a)
    ((specIdealSheaf C₀).controlledTransform (specIdealSheaf I₀) b).comap
        (specBlowupChartι C₀ ha) =
      specIdealSheaf ((I₀.map (algebraMap R B)).colon
        ((Ideal.span {algebraMap R B a ^ b} : Ideal B) : Set B)) := by
  intro B
  let C := specIdealSheaf C₀
  have : (C.exceptionalIdealSheaf ^ b).sheaf.IsFiniteType :=
    (C.isEffectiveCartier_exceptionalIdealSheaf_pow b).isFiniteType_sheaf
  rw [Scheme.IdealSheafData.controlledTransform_def,
    Scheme.IdealSheafData.comap_colon_of_isOpenImmersion,
    ← Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_pow,
    Scheme.IdealSheafData.exceptionalIdealSheaf_def, ← Scheme.IdealSheafData.comap_comp,
    specBlowupChartι_blowupToBase, specIdealSheaf_def, specIdealSheaf_def,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
    Ideal.map_algebraMap_affineBlowup ha, ← Scheme.IdealSheafData.ofIdealTop_pow,
    ← Ideal.map_pow, Ideal.span_singleton_pow,
    Scheme.IdealSheafData.ofIdealTop_colon_map_ΓSpecIso_inv]
  rfl

/-- **Exact affine Rees chart cancellation** when `I₀ B_a = (a ^ b) * J'`. -/
theorem comap_controlledTransform_specBlowupChartι_of_eq_mul {R : Type u} [CommRing R]
    (C₀ I₀ : Ideal R) {a : R} (ha : a ∈ C₀) (b : ℕ)
    {J' : Ideal (C₀.affineBlowup a (Localization.Away a))}
    (hJ' : I₀.map (algebraMap R (C₀.affineBlowup a (Localization.Away a))) =
      Ideal.span {algebraMap R (C₀.affineBlowup a (Localization.Away a)) a ^ b} * J') :
    ((specIdealSheaf C₀).controlledTransform (specIdealSheaf I₀) b).comap
        (specBlowupChartι C₀ ha) = specIdealSheaf J' := by
  rw [comap_controlledTransform_specBlowupChartι C₀ I₀ ha b, hJ']
  congr 1
  let B := C₀.affineBlowup a (Localization.Away a)
  set u : B := algebraMap R B a ^ b
  have hreg : IsLeftRegular u := (Ideal.isRegular_algebraMap_affineBlowup.pow b).left
  have hmem_mul (z : B) (hz : z ∈ Ideal.span {u} * J') : ∃ j ∈ J', u * j = z := by
    refine Submodule.mul_induction_on' (fun s hs j hj ↦ ?_) (fun x _ y _ ⟨jx, hjx, hux⟩
      ⟨jy, hjy, huy⟩ ↦ ?_) hz
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hs
      exact ⟨r * j, J'.mul_mem_left r hj, by ring⟩
    · exact ⟨jx + jy, J'.add_mem hjx hjy, by rw [mul_add, hux, huy]⟩
  ext x
  rw [Submodule.mem_colon]
  refine ⟨fun hx ↦ ?_, fun hx p hp ↦ ?_⟩
  · have hux : u * x ∈ Ideal.span {u} * J' := by
      have hxu : x • u ∈ Ideal.span {u} * J' := hx u (Ideal.mem_span_singleton_self u)
      rwa [smul_eq_mul, mul_comm x u] at hxu
    obtain ⟨j, hj, huj⟩ := hmem_mul (u * x) hux
    exact hreg huj ▸ hj
  · rw [smul_eq_mul, mul_comm x p]
    exact Ideal.mul_mem_mul hp hx

end AffineReesBridge

/-! ### 3. Coordinate-Chart Extraction, Origin Order Additivity, and Pure-Monomial Reduction -/

section CoordinateCharts

/-- The coordinate-boundary monomial `∏ i ∈ S, X i ^ e i` in `MvPolynomial σ K`. -/
noncomputable def coordMonomial (K : Type u) [CommSemiring K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) : MvPolynomial σ K :=
  ∏ i ∈ S, MvPolynomial.X i ^ e i

theorem coordMonomial_def (K : Type u) [CommSemiring K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) : coordMonomial K S e = ∏ i ∈ S, MvPolynomial.X i ^ e i := rfl

/-- The coordinate-boundary monomial ideal `Ideal.span {∏ i ∈ S, X i ^ e i}`. -/
noncomputable def coordMonomialIdeal (K : Type u) [CommSemiring K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) : Ideal (MvPolynomial σ K) :=
  Ideal.span {coordMonomial K S e}

theorem coordMonomialIdeal_def (K : Type u) [CommSemiring K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) : coordMonomialIdeal K S e = Ideal.span {coordMonomial K S e} := rfl

/-- `I_clean` is *boundary-clean* along `S` if `¬ I_clean ≤ Ideal.span {X i}` for all `i ∈ S`. -/
def IsBoundaryClean {K : Type u} [CommSemiring K] {σ : Type u} (S : Finset σ)
    (I_clean : Ideal (MvPolynomial σ K)) : Prop :=
  ∀ i ∈ S, ¬ I_clean ≤ Ideal.span {MvPolynomial.X i}

/-- Over a field `K`, `specIdealSheaf (coordMonomialIdeal K S e)` is effective Cartier. -/
theorem isEffectiveCartier_coordMonomialIdeal (K : Type u) [Field K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) : (specIdealSheaf (coordMonomialIdeal K S e)).IsEffectiveCartier :=
  isEffectiveCartier_specIdealSheaf_span_singleton
    (IsSMulRegular.of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero (e i) (MvPolynomial.X_ne_zero i)))

/-- Canonical `BoundaryFactorization` on `Spec (.of (MvPolynomial σ K))` for `coordMonomialIdeal`.
-/
noncomputable def coordBoundaryFactorization (K : Type u) [Field K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) (I_clean : Ideal (MvPolynomial σ K)) (b : ℕ) :
    BoundaryFactorization (Spec (.of (MvPolynomial σ K))) :=
  BoundaryFactorization.ofMul
    (specIdealSheaf (coordMonomialIdeal K S e))
    (specIdealSheaf I_clean)
    b
    (isEffectiveCartier_coordMonomialIdeal K S e)

@[simp, grind =]
theorem coordBoundaryFactorization_marked (K : Type u) [Field K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) (I_clean : Ideal (MvPolynomial σ K)) (b : ℕ) :
    (coordBoundaryFactorization K S e I_clean b).marked =
      ⟨specIdealSheaf (coordMonomialIdeal K S e * I_clean), b⟩ := by
  rw [coordBoundaryFactorization, BoundaryFactorization.ofMul_marked, specIdealSheaf_mul]

@[simp, grind =]
theorem coordBoundaryFactorization_monomial (K : Type u) [Field K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) (I_clean : Ideal (MvPolynomial σ K)) (b : ℕ) :
    (coordBoundaryFactorization K S e I_clean b).monomial =
      specIdealSheaf (coordMonomialIdeal K S e) := rfl

@[simp, grind =]
theorem coordBoundaryFactorization_clean (K : Type u) [Field K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) (I_clean : Ideal (MvPolynomial σ K)) (b : ℕ) :
    (coordBoundaryFactorization K S e I_clean b).clean = specIdealSheaf I_clean := rfl

/-- **Canonical boundary extraction on polynomial charts** for any nonzero ideal `I ≠ ⊥`. -/
theorem exists_coordMonomialIdeal_mul_isBoundaryClean (K : Type u) [Field K] {σ : Type u}
    (S : Finset σ) {I : Ideal (MvPolynomial σ K)} (hI : I ≠ ⊥) :
    ∃ (e : σ → ℕ) (I_clean : Ideal (MvPolynomial σ K)),
      IsBoundaryClean S I_clean ∧ I = coordMonomialIdeal K S e * I_clean := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, I, fun _ hi ↦ absurd hi (Finset.notMem_empty _), ?_⟩
    rw [coordMonomialIdeal, coordMonomial, Finset.prod_empty, Ideal.span_singleton_one,
      ← Ideal.one_eq_top, one_mul]
  | insert a S has ih =>
    obtain ⟨e₀, J, hJclean, hIJ⟩ := ih
    have hJne : J ≠ ⊥ := fun hbot ↦ hI (by rw [hIJ, hbot, Submodule.mul_bot])
    obtain ⟨f, hfJ, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJne
    obtain ⟨m, hfm⟩ := MvPolynomial.ne_zero_iff.mp hf0
    have hnot_pow : ¬ J ≤ Ideal.span {MvPolynomial.X a ^ (m a + 1)} := fun hle ↦ by
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (hle hfJ)
      have hcoeff : f.coeff m = 0 := by
        rw [hg, show (MvPolynomial.X a : MvPolynomial σ K) ^ (m a + 1) =
            MvPolynomial.monomial (Finsupp.single a (m a + 1)) 1 by
          rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single', mul_one]]
        rw [MvPolynomial.coeff_monomial_mul']
        split_ifs with hle_m
        · exfalso
          have ha_le := hle_m a
          rw [Finsupp.single_eq_same] at ha_le
          omega
        · rfl
      exact hfm hcoeff
    obtain ⟨k, hJfac, hnot_Xa⟩ := Ideal.exists_eq_span_pow_mul_colon_not_le ⟨m a + 1, hnot_pow⟩
    refine ⟨Function.update e₀ a k, J.colon {MvPolynomial.X a ^ k}, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact hnot_Xa
      · exact fun hle ↦ hJclean i hiS (hJfac.symm ▸ Ideal.mul_le_right.trans hle)
    · have hmon : coordMonomial K (insert a S) (Function.update e₀ a k) =
          coordMonomial K S e₀ * MvPolynomial.X a ^ k := by
        rw [coordMonomial, Finset.prod_insert has, Function.update_self, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun hia ↦ has (hia.symm ▸ hi)
        rw [Function.update_of_ne hne]
      conv_lhs => rw [hIJ, hJfac]
      rw [coordMonomialIdeal, coordMonomialIdeal, hmon, ← Ideal.span_singleton_mul_span_singleton,
        mul_assoc]

/-- The origin maximal ideal `(X_i : i ∈ σ) ∈ Spec (MvPolynomial σ K)` over a field `K`. -/
noncomputable def originPrime (K : Type u) [Field K] (σ : Type u) :
    PrimeSpectrum (MvPolynomial σ K) :=
  ⟨MvPolynomial.idealOfVars σ K, inferInstance⟩

/-- **Exact equality of stalk adic order and Taylor polynomial order at `originPrime K σ`**. -/
theorem orderAt_span_singleton_originPrime (K : Type u) [Field K] {σ : Type u}
    (f : MvPolynomial σ K) :
    (Ideal.span {f}).orderAt (originPrime K σ) = f.orderAt 0 := by
  classical
  let P : Ideal (MvPolynomial σ K) := MvPolynomial.idealOfVars σ K
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  have htay : (n : ℕ∞) ≤ f.orderAt 0 ↔ f ∈ P ^ n := by
    rw [MvPolynomial.le_orderAt_iff, MvPolynomial.taylor_zero,
      MvPolynomial.mem_pow_idealOfVars_iff']
    exact forall_congr' fun _ ↦ imp_congr_left Nat.cast_lt
  rw [Ideal.natCast_le_orderAt_iff, originPrime, ← Localization.AtPrime.map_eq_maximalIdeal,
    ← Ideal.map_pow, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl, htay]
  refine ⟨fun ⟨s, hsP, hsf⟩ ↦ ?_, fun hfn ↦ ⟨1, P.one_notMem, by simpa using hfn⟩⟩
  by_contra hnot
  have hex : ∃ m : ℕ, m < n ∧ ∃ d : σ →₀ ℕ, d.degree = m ∧ f.coeff d ≠ 0 := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff'] at hnot
    push Not at hnot
    obtain ⟨d, hd, hfd⟩ := hnot
    exact ⟨d.degree, hd, d, rfl, hfd⟩
  let m := Nat.find hex
  obtain ⟨hmn, d, hdeg, hfd⟩ := Nat.find_spec hex
  have hfm : f ∈ P ^ m := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro b hb
    by_contra hfb
    exact Nat.find_min hex hb ⟨Nat.lt_trans hb hmn, b, rfl, hfb⟩
  have hs0 : MvPolynomial.constantCoeff s ≠ 0 := by
    intro hs_zero
    have hker : s ∈ RingHom.ker MvPolynomial.constantCoeff := RingHom.mem_ker.mpr hs_zero
    rw [MvPolynomial.ker_constantCoeff] at hker
    exact hsP hker
  have hfs_ne : (s * f).coeff d ≠ 0 := by
    rw [mul_comm s f, MvPolynomial.coeff_mul_of_mem_pow_idealOfVars f hfm s hdeg.le]
    exact mul_ne_zero hfd hs0
  have hd_lt : d.degree < n := hdeg ▸ hmn
  exact hfs_ne ((MvPolynomial.mem_pow_idealOfVars_iff' n (s * f)).mp hsf d hd_lt)

@[simp, grind =]
theorem orderAt_coordMonomialIdeal_originPrime (K : Type u) [Field K] {σ : Type u} (S : Finset σ)
    (e : σ → ℕ) :
    (coordMonomialIdeal K S e).orderAt (originPrime K σ) = ∑ i ∈ S, (e i : ℕ∞) := by
  rw [coordMonomialIdeal, orderAt_span_singleton_originPrime, coordMonomial,
    MvPolynomial.orderAt_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hXi : (MvPolynomial.X i : MvPolynomial σ K).orderAt 0 = 1 := by
    simpa using MvPolynomial.orderAt_X_sub_C (0 : σ → K) i
  rw [MvPolynomial.orderAt_pow, hXi, nsmul_one]

/-- **Exact additivity of local order at `originPrime K σ` for coordinate-boundary factorizations**.
-/
theorem orderAt_coordMonomialIdeal_mul_originPrime (K : Type u) [Field K] {σ : Type u}
    (S : Finset σ) (e : σ → ℕ) (I_clean : Ideal (MvPolynomial σ K)) :
    (coordMonomialIdeal K S e * I_clean).orderAt (originPrime K σ) =
      (∑ i ∈ S, (e i : ℕ∞)) + I_clean.orderAt (originPrime K σ) := by
  have hgen (J : Ideal (MvPolynomial σ K)) :
      J.orderAt (originPrime K σ) = ⨅ g : J, g.1.orderAt 0 := by
    have hspan : Ideal.span (Set.range fun g : J ↦ g.1) = J := by simp [Subtype.range_coe_subtype]
    conv_lhs => rw [← hspan, Ideal.orderAt_span_range]
    exact iInf_congr fun g ↦ orderAt_span_singleton_originPrime K g.1
  let m₀ := coordMonomial K S e
  have hm₀ : m₀.orderAt 0 = ∑ i ∈ S, (e i : ℕ∞) := by
    rw [← orderAt_span_singleton_originPrime K m₀]
    exact orderAt_coordMonomialIdeal_originPrime K S e
  by_cases hbot : I_clean = ⊥
  · subst hbot
    rw [Submodule.mul_bot, Ideal.orderAt_bot]
    simp
  · refine le_antisymm ?_ ?_
    · rw [hgen I_clean]
      obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hfin : (⨅ g : I_clean, g.1.orderAt 0) ≠ ⊤ :=
        ne_top_of_le_ne_top (MvPolynomial.orderAt_eq_top_iff.not.mpr hf0)
          (iInf_le (fun g : I_clean ↦ g.1.orderAt 0) ⟨f, hf⟩)
      lift (⨅ g : I_clean, g.1.orderAt 0) to ℕ using hfin with d hd
      have hex : ∃ g : I_clean, g.1.orderAt 0 = d := by
        by_contra! hall
        have hle : ((d + 1 : ℕ) : ℕ∞) ≤ ⨅ g : I_clean, g.1.orderAt 0 :=
          le_iInf fun g ↦ Order.add_one_le_of_lt
            (lt_of_le_of_ne (hd ▸ iInf_le (fun h : I_clean ↦ h.1.orderAt 0) g) (hall g).symm)
        rw [← hd, Nat.cast_le] at hle
        omega
      obtain ⟨g, hg⟩ := hex
      have hmem : m₀ * g.1 ∈ coordMonomialIdeal K S e * I_clean :=
        Ideal.mul_mem_mul (Ideal.mem_span_singleton_self m₀) g.2
      calc
        (coordMonomialIdeal K S e * I_clean).orderAt (originPrime K σ)
            ≤ (Ideal.span {m₀ * g.1}).orderAt (originPrime K σ) :=
              Ideal.orderAt_anti ((Ideal.span_singleton_le_iff_mem _).mpr hmem) _
        _ = (∑ i ∈ S, (e i : ℕ∞)) + d := by
              rw [orderAt_span_singleton_originPrime, MvPolynomial.orderAt_mul, hm₀, hg]
    · have h1 := (specIdealSheaf (coordMonomialIdeal K S e)).add_orderAt_le_mul
        (specIdealSheaf I_clean) (originPrime K σ : Spec (.of (MvPolynomial σ K)))
      rwa [← specIdealSheaf_mul, orderAt_specIdealSheaf, orderAt_specIdealSheaf,
        orderAt_specIdealSheaf, orderAt_coordMonomialIdeal_originPrime] at h1

theorem instIsRegularSpecMvPolynomial (K : Type u) [Field K] (σ : Type u) [Finite σ] :
    IsRegular (Spec (.of (MvPolynomial σ K))) := by
  have : IsRegularRing (MvPolynomial σ K) := TauCeti.IsRegularRing.of_smooth (R := K)
  exact inferInstance
attribute [local instance] instIsRegularSpecMvPolynomial

theorem coordMonomialIdeal_mul_eq_self_of_isResolved (K : Type u) [Field K] {σ : Type u}
    (S : Finset σ) (e : σ → ℕ) {I_clean : Ideal (MvPolynomial σ K)}
    (hres : (⟨specIdealSheaf I_clean, 1⟩ : MarkedIdeal _).IsResolved) :
    I_clean = ⊤ ∧ coordMonomialIdeal K S e * I_clean = coordMonomialIdeal K S e := by
  let F := coordBoundaryFactorization K S e I_clean 1
  have htop_sh : F.clean = ⊤ := F.isResolved_clean_one_iff_eq_top.mp hres
  have htop : I_clean = ⊤ := specIdealSheaf_inj.mp (htop_sh.trans specIdealSheaf_top.symm)
  refine ⟨htop, ?_⟩
  rw [htop, ← Ideal.one_eq_top, mul_one]

end CoordinateCharts

/-! ### 4. Concrete Arithmetic and Three-Dimensional Coordinate Witnesses -/

section ConcreteWitnesses

/-- Arithmetic `BoundaryFactorization` on `Spec (.of ℤ)` factoring `(12) = (4) * (3)` at `b = 2`. -/
noncomputable def specIntTwelveFactorization : BoundaryFactorization (Spec (.of ℤ)) where
  marked := ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 12, 2⟩
  monomial := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4
  clean := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 3
  isEffectiveCartier_monomial :=
    Scheme.IdealSheafData.isEffectiveCartier_specIntPrincipalIdealSheaf (by decide)
  ideal_eq_mul := by
    rw [Scheme.IdealSheafData.specIntPrincipalIdealSheaf_mul]
    norm_num

@[simp, grind =]
theorem specIntTwelveFactorization_marked :
    specIntTwelveFactorization.marked = ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 12, 2⟩ :=
  rfl

@[simp, grind =]
theorem specIntTwelveFactorization_monomial :
    specIntTwelveFactorization.monomial = Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4 := rfl

@[simp, grind =]
theorem specIntTwelveFactorization_clean :
    specIntTwelveFactorization.clean = Scheme.IdealSheafData.specIntPrincipalIdealSheaf 3 := rfl

theorem mem_singularLocus_specIntTwelve_primeTwo :
    specIntPrimeTwo ∈ specIntTwelveFactorization.marked.singularLocus := by
  have hle : Scheme.IdealSheafData.specIntPrincipalIdealSheaf 12 ≤
      Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4 := by
    rw [show (12 : ℤ) = 4 * 3 by norm_num, ← Scheme.IdealSheafData.specIntPrincipalIdealSheaf_mul]
    exact fun _ ↦ Ideal.mul_le_left
  exact MarkedIdeal.singularLocus_anti_ideal hle 2 MarkedIdeal.mem_singularLocus_specInt_four_two

/-- The prime point `(3) ∈ Spec (.of ℤ)`. -/
def specIntPrimeThree : Spec (.of ℤ) :=
  (⟨Ideal.span {(3 : ℤ)}, (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_three)⟩ : PrimeSpectrum ℤ)

theorem notMem_singularLocus_specIntTwelve_primeThree :
    specIntPrimeThree ∉ specIntTwelveFactorization.marked.singularLocus := by
  rw [specIntTwelveFactorization_marked, MarkedIdeal.mem_singularLocus_iff]
  dsimp only
  intro hle
  let p : PrimeSpectrum ℤ := specIntPrimeThree
  have hp : p.asIdeal = Ideal.span {(3 : ℤ)} := rfl
  have h12 : Scheme.IdealSheafData.specIntPrincipalIdealSheaf 12 =
      specIdealSheaf (Ideal.span {(12 : ℤ)}) := by
    rw [specIdealSheaf_def, Scheme.IdealSheafData.specIntPrincipalIdealSheaf_def, Ideal.map_span,
      Set.image_singleton, map_ofNat]
    rfl
  change (2 : ℕ∞) ≤ (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 12).orderAt
    (p : Spec (.of ℤ)) at hle
  rw [h12, orderAt_specIdealSheaf, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
    Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl] at hle
  obtain ⟨m, hm, hm12⟩ := hle
  rw [hp, Ideal.span_singleton_pow] at hm12
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hm12
  have hm3 : m ∈ p.asIdeal := by
    rw [hp]
    exact Ideal.mem_span_singleton.mpr ⟨k - m, by omega⟩
  exact hm hm3

/-- Arithmetic `BoundaryFactorization` on `Spec (.of ℤ)` factoring `(12) = (2) * (6)` at `b = 2`. -/
noncomputable def specIntTwelveTwoSixFactorization : BoundaryFactorization (Spec (.of ℤ)) where
  marked := ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 12, 2⟩
  monomial := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2
  clean := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 6
  isEffectiveCartier_monomial :=
    Scheme.IdealSheafData.isEffectiveCartier_specIntPrincipalIdealSheaf (by decide)
  ideal_eq_mul := by
    rw [Scheme.IdealSheafData.specIntPrincipalIdealSheaf_mul]
    norm_num

@[simp, grind =]
theorem specIntTwelveTwoSixFactorization_marked :
    specIntTwelveTwoSixFactorization.marked =
      ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 12, 2⟩ := rfl

@[simp, grind =]
theorem specIntTwelveTwoSixFactorization_monomial :
    specIntTwelveTwoSixFactorization.monomial =
      Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2 := rfl

@[simp, grind =]
theorem specIntTwelveTwoSixFactorization_clean :
    specIntTwelveTwoSixFactorization.clean =
      Scheme.IdealSheafData.specIntPrincipalIdealSheaf 6 := rfl

/-- Three-variable rational polynomial ring `ℚ[X₀, X₁, X₂]` for affine space `𝔸³_ℚ`. -/
abbrev Poly3Q : Type := MvPolynomial (Fin 3) ℚ

/-- Boundary factorization on `𝔸³_ℚ` for Kollár's sharpness example `I = ⟨X₀ * X₂⟩` (`b = 2`). -/
noncomputable def xzBoundaryFactorization : BoundaryFactorization (Spec (.of Poly3Q)) :=
  coordBoundaryFactorization ℚ {0} (Finsupp.single 0 1) (Ideal.span {MvPolynomial.X 2}) 2

theorem xzBoundaryFactorization_def :
    xzBoundaryFactorization =
      coordBoundaryFactorization ℚ {0} (Finsupp.single 0 1) (Ideal.span {MvPolynomial.X 2}) 2 := rfl

theorem isBoundaryClean_xz :
    IsBoundaryClean ({0} : Finset (Fin 3)) (Ideal.span {(MvPolynomial.X 2 : Poly3Q)}) := by
  intro i hi hle
  rw [Finset.mem_singleton] at hi
  subst hi
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self _))
  have hev := congrArg (MvPolynomial.eval fun j : Fin 3 ↦ if j = 2 then (1 : ℚ) else 0) hq
  simp at hev

theorem x0_mul_x2_ideal_eq :
    coordMonomialIdeal ℚ ({0} : Finset (Fin 3)) (Finsupp.single 0 1) *
        Ideal.span {(MvPolynomial.X 2 : Poly3Q)} =
      Ideal.span {(MvPolynomial.X 0 : Poly3Q) * MvPolynomial.X 2} := by
  rw [coordMonomialIdeal, coordMonomial, Finset.prod_singleton, Finsupp.single_eq_same, pow_one,
    Ideal.span_singleton_mul_span_singleton]

/-- The cuspidal-cylinder clean generator `X₂^2 - X₁^3` in `ℚ[X₀, X₁, X₂]`. -/
noncomputable def cuspCleanPoly : Poly3Q :=
  MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 3

theorem cuspCleanPoly_def :
    cuspCleanPoly = (MvPolynomial.X 2 : Poly3Q) ^ 2 - MvPolynomial.X 1 ^ 3 := rfl

/-- Boundary factorization on `𝔸³_ℚ` for `I = ⟨X₀ * (X₂^2 - X₁^3)⟩` at `b = 3`. -/
noncomputable def cuspCylinderFactorization : BoundaryFactorization (Spec (.of Poly3Q)) :=
  coordBoundaryFactorization ℚ {0} (Finsupp.single 0 1) (Ideal.span {cuspCleanPoly}) 3

theorem cuspCylinderFactorization_def :
    cuspCylinderFactorization =
      coordBoundaryFactorization ℚ {0} (Finsupp.single 0 1) (Ideal.span {cuspCleanPoly}) 3 := rfl

theorem isBoundaryClean_cuspCylinder :
    IsBoundaryClean ({0} : Finset (Fin 3)) (Ideal.span {cuspCleanPoly}) := by
  intro i hi hle
  rw [Finset.mem_singleton] at hi
  subst hi
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self _))
  have hev := congrArg (MvPolynomial.eval fun j : Fin 3 ↦ if j = 1 then (1 : ℚ) else 0) hq
  simp [cuspCleanPoly] at hev

/-- Each coordinate variable `X i₀` belongs to the origin center `coordCenterIdeal ℚ (le_refl 3)`.
-/
theorem mem_coordCenterIdeal_three (i₀ : Fin 3) :
    (MvPolynomial.X (Fin.castLE (le_refl 3) i₀) : Poly3Q) ∈ coordCenterIdeal ℚ (le_refl 3) := by
  rw [coordCenterIdeal_def]
  exact Ideal.subset_span (Set.mem_range_self i₀)

end ConcreteWitnesses

end AlgebraicGeometry.EmbeddedDesingularization.CleanBoundary
